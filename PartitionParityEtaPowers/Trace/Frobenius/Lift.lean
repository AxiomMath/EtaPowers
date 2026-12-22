/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Completed.Realizes
public import PartitionParityEtaPowers.Trace.Frobenius.Representative
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Int.CharZero
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Defs.Lattice
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Continuous
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Basic
import PartitionParityEtaPowers.Trace.Core.Cyclores
import PartitionParityEtaPowers.Trace.Core.EtaSupport
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Ideal.LiesOver

/-! # Lifting Frobenius to the absolute Galois group -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped NumberField

/-- A Frobenius in the compositum with `ℚ(ζ₂₄)` realizes the cyclotomic residue and the
Frobenius conditions in a finite family of permitted fields. Used in `sec:translation`. -/
private theorem exists_frob_on_finset {p : ℕ} (hp : p.Prime) (hp24 : ¬ p ∣ 24)
    (s : Finset EtaGaloisField) :
    ∃ g : EtaAbsoluteGalois, (cyclores 24 g : ZMod 24) = (p : ZMod 24) ∧
      ∀ K ∈ s, K.IsFrobenius p (K.restrict g) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 24
  let C := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
  let : IsCyclotomicExtension {24} ℚ C := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : FiniteDimensional ℚ C := IsCyclotomicExtension.finiteDimensional {24} ℚ C
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {24} ℚ C
  let fields : s → IntermediateField ℚ (AlgebraicClosure ℚ) := fun K ↦ K.val.E
  let E := C ⊔ ⨆ K, fields K
  let : ∀ K, FiniteDimensional ℚ (fields K) := fun K ↦
    K.val.numberField.to_finiteDimensional
  let : ∀ K, Normal ℚ (fields K) := fun K ↦ K.val.galois.to_normal
  let : FiniteDimensional ℚ (⨆ K, fields K : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  let : NumberField E := { to_finiteDimensional := inferInstance }
  let : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 E) P
    (Ideal.comap_bot_le_of_injective (algebraMap ℤ (𝓞 E)) (algebraMap ℤ (𝓞 E)).injective_int)
  let : Q.IsPrime := hQ
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQP.symm⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (p := p) Q
  let g : EtaAbsoluteGalois := σ.liftNormal (AlgebraicClosure ℚ)
  refine ⟨g, ?_, ?_⟩
  · -- Compute the action on a primitive root in the compositum before taking its exponent.
    have hζC : ζ ∈ C := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
    let z : E := ⟨ζ, (le_sup_left : C ≤ E) hζC⟩
    have hzpow : z ^ 24 = 1 := Subtype.ext hζ.pow_eq_one
    let w : 𝓞 E := ⟨z, IsIntegral.of_pow (by decide : 0 < 24) (hzpow ▸ isIntegral_one)⟩
    have hwpow : w ^ 24 = 1 := Subtype.ext hzpow
    have h24 : (24 : 𝓞 E) ∉ Q := by
      intro h
      apply hp24
      apply Int.natCast_dvd_natCast.mp
      exact (Ideal.algebraMap_mem_iff_dvd_of_liesOver Q (24 : ℤ)).mp (by simpa using h)
    have hpow := hσ.apply_of_pow_eq_one hwpow h24
    rw [Ideal.natCard_quotient_under_of_liesOver (n := p) Q] at hpow
    change σ • w = w ^ p at hpow
    have hact : σ z = z ^ p := calc
      σ z = algebraMap (𝓞 E) E (σ • w) := (NumberField.algebraMap_smul_eq_apply σ w).symm
      _ = algebraMap (𝓞 E) E (w ^ p) := congrArg (algebraMap (𝓞 E) E) hpow
      _ = z ^ p := map_pow (algebraMap (𝓞 E) E) w p
    have hgp : g ζ = ζ ^ p := by
      change g (algebraMap E (AlgebraicClosure ℚ) z) = _
      rw [AlgEquiv.liftNormal_commutes, hact, map_pow]
      rfl
    have hχ : g ζ = ζ ^ (cyclores 24 g : ZMod 24).val :=
      modularCyclotomicCharacter.spec (L := AlgebraicClosure ℚ)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) 24) g.toRingEquiv
        (SetLike.coe_mem hζ.toRootsOfUnity)
    rw [← ZMod.natCast_zmod_val (cyclores 24 g : ZMod 24), ZMod.natCast_eq_natCast_iff]
    simpa only [← hζ.eq_orderOf] using
      (hζ.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mp (hχ.symm.trans hgp)
  · intro K hK
    have hKE : K.E ≤ E := (le_iSup fields ⟨K, hK⟩).trans le_sup_right
    let : Algebra K.E E := (IntermediateField.inclusion hKE).toRingHom.toAlgebra
    let : IsScalarTower ℚ K.E E := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower K.E E (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq' rfl
    have hres : K.restrict g = σ.restrictNormal K.E := by
      change AlgEquiv.restrictNormalHom K.E g = _
      rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply K.E E]
      change (g.restrictNormal E).restrictNormal K.E = _
      rw [AlgEquiv.restrict_liftNormal]
    refine ⟨Q.under (𝓞 K.E), inferInstance,
      (Ideal.under_under (A := ℤ) (B := 𝓞 K.E) Q).trans hQP, ?_⟩
    rw [hres, ← Ideal.isArithFrobAt_ringOfIntegers_rat_iff]
    exact ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mpr hσ).restrictNormal

/-- In the compact cyclotomic fiber, the Frobenius conditions have a common representative
on the absolute Galois group. Used in `sec:translation`. -/
private theorem exists_simultaneous_frob {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) :
    ∃ g : EtaAbsoluteGalois, IsSimultaneousFrob p g := by
  have hp24 : ¬ p ∣ 24 := by
    intro h
    have h' : p ∣ 2 ^ 3 * 3 := h
    rcases hp.dvd_mul.mp h' with h₂ | h₃
    · exact (not_le_of_gt (lt_trans (by decide : 2 < 3) hp₃))
        (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h₂))
    · exact (not_le_of_gt hp₃) (Nat.le_of_dvd (by decide) h₃)
  let a : (ZMod 24)ˣ := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hp24)
  have ha : (a : ZMod 24) = (p : ZMod 24) := ZMod.coe_unitOfCoprime _ _
  let C : Set EtaAbsoluteGalois := cyclores 24 ⁻¹' {a}
  let F (K : EtaGaloisField) : Set EtaAbsoluteGalois := {g | K.IsFrobenius p (K.restrict g)}
  have hC : IsCompact C := (isClosed_singleton.preimage (cyclores_continuous 24)).isCompact
  have hF (K : EtaGaloisField) : IsClosed (F K) := by
    let : DiscreteTopology (K.E ≃ₐ[ℚ] K.E) :=
      krullTopology_discreteTopology_of_finiteDimensional ℚ K.E
    exact (isClosed_discrete {σ | K.IsFrobenius p σ}).preimage
      (InfiniteGalois.restrictNormalHom_continuous K.E)
  obtain ⟨g, hgC, hgF⟩ := hC.inter_iInter_nonempty F hF fun s ↦ by
    obtain ⟨g, hg, hfields⟩ := exists_frob_on_finset hp hp24 s
    exact ⟨g, Units.ext (hg.trans ha.symm), Set.mem_iInter₂.mpr hfields⟩
  exact ⟨g, (congrArg Units.val (show cyclores 24 g = a from hgC)).trans ha,
    Set.mem_iInter.mp hgF⟩

/-- As used in `sec:translation`, every prime greater than three admits a simultaneous
Frobenius representative. At any such representative a realizing trace acts as `T_p`,
and at the primes seven and thirteen the trace equals `X` and `Y`, respectively. -/
@[blueprint "lem_trace_frobenius_lift"]
theorem simultaneous_frobenius_lift (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) :
    (∃ u : EtaAbsoluteGalois, IsSimultaneousFrob p u) ∧
    ∀ (i : MonskyHeckeAction) (c : CmmEtaTrace)
      (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted), TraceRealizes i c t →
      ∀ u : EtaAbsoluteGalois, IsSimultaneousFrob p u →
        (∀ f : etaCoprimeSpan, (i.act (t u) f).val = etaHecke p f.val) ∧
        (p = 7 → t u = algebraMap EtaHeckeR EtaHeckeCompleted etaHeckeX) ∧
        (p = 13 → t u = algebraMap EtaHeckeR EtaHeckeCompleted etaHeckeY) := by
  refine ⟨exists_simultaneous_frob hp hp₃, ?_⟩
  intro i c t hRealizes u hu
  have hAct (f : etaCoprimeSpan) : (i.act (t u) f).val = etaHecke p f.val := by
    obtain ⟨d, hd⟩ := exists_etaCoprimeTrunc_of_mem f.property
    let W := c.window d
    exact (hRealizes u d f ⟨f.val, hd⟩ rfl).trans
      (W.frobenius p hp hp₃ (W.field.restrict u) (hu.2 W.field) ⟨f.val, hd⟩)
  refine ⟨hAct, ?_, ?_⟩
  · intro hp₇
    apply i.faithful
    exact LinearMap.ext fun f ↦ Subtype.ext ((hAct f).trans (hp₇ ▸ (i.act_x f).symm))
  · intro hp₁₃
    apply i.faithful
    exact LinearMap.ext fun f ↦ Subtype.ext ((hAct f).trans (hp₁₃ ▸ (i.act_y f).symm))

end PartitionParityEtaPowers.Trace
