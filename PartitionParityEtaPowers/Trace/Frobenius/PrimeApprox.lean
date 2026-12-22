/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Completed.Realizes
public import PartitionParityEtaPowers.Trace.Core.Cyclores
public import PartitionParityEtaPowers.Trace.Frobenius.Representative
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.SetTheory.Cardinal.Finite
import PartitionParityEtaPowers.Common.FrobeniusCounts
import PartitionParityEtaPowers.Counts
import PartitionParityEtaPowers.Trace.Completed.WindowRestriction
import PartitionParityEtaPowers.Trace.Core.EtaSupport
import PartitionParityEtaPowers.Trace.Frobenius.Lift
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Ideal.LiesOver

/-! # Approximating trace jets by prime traces -/

public section

namespace PartitionParityEtaPowers.Trace

open Filter Inputs
open scoped NumberField Pointwise

/-- A prime greater than three has a representative equal to the specified automorphism,
not merely conjugate to it. Used in the density argument of `sec:translation`. -/
private theorem exists_prime_with_frobenius (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ ∃ Q : Ideal (𝓞 L),
      Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ σ Q := by
  let B : Set (L ≃ₐ[ℚ] L) := {τ | IsConj τ σ}
  have hB (τ : L ≃ₐ[ℚ] L) (hτ : τ ∈ B) (v : L ≃ₐ[ℚ] L) : v * τ * v⁻¹ ∈ B :=
    (isConj_iff.mpr ⟨v, rfl⟩).symm.trans hτ
  let test (p : ℕ) := p.Prime ∧ Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) ∧
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} ∧
      ∃ τ ∈ B, IsArithFrobAt ℤ τ Q
  have hlim := fixedField_frobenius_prime_counts.{_, 0, 0}.2 L B hB
  change Tendsto (fun X : ℝ ↦ (countUpTo test X : ℝ) / (X / Real.log X)) atTop _ at hlim
  let : Nonempty B := ⟨⟨σ, IsConj.refl σ⟩⟩
  have hpos : 0 < (Nat.card B : ℝ) / Nat.card (L ≃ₐ[ℚ] L) :=
    div_pos (by exact_mod_cast (Nat.card_pos (α := B)))
      (by exact_mod_cast (Nat.card_pos (α := L ≃ₐ[ℚ] L)))
  have hlarge := TauCeti.Real.tendsto_div_log_atTop.num hpos hlim
  obtain ⟨X, hX⟩ := (hlarge.eventually_gt_atTop (4 : ℝ)).exists
  have hprime : ∃ p, 3 < p ∧ test p := by
    by_contra hnone
    have hsmall : countUpTo test X ≤ 4 := calc
      _ ≤ (↑(Finset.range 4) : Set ℕ).ncard := by
        apply Set.ncard_le_ncard _ (Finset.range 4).finite_toSet
        intro p hp
        have h : ¬ 3 < p := fun hp₃ ↦ hnone ⟨p, hp₃, hp.2⟩
        exact Finset.mem_range.mpr (by omega)
      _ = 4 := by rw [Set.ncard_coe_finset, Finset.card_range]
    exact (not_lt_of_ge (by exact_mod_cast hsmall : (countUpTo test X : ℝ) ≤ 4)) hX
  obtain ⟨p, hp₃, hp, _, Q, hQ, hQZ, τ, hτ, hFrob⟩ := hprime
  obtain ⟨v, hv⟩ := isConj_iff.mp (show IsConj τ σ from hτ)
  let : Q.IsPrime := hQ
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQZ.symm⟩
  exact ⟨p, hp, hp₃, v • Q, hQ.smul v, (Ideal.over_def (v • Q) _).symm,
    hv ▸ hFrob.conj v⟩

/-- Arithmetic Frobenius raises a primitive twenty-fourth root in the compositum to its
`p`th power. Used in `sec:translation`. -/
private theorem cyclores_eq_of_frobenius {E : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [Normal ℚ E] {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 24) (hζE : ζ ∈ E)
    (g : EtaAbsoluteGalois) {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p)
    (Q : Ideal (𝓞 E)) (hQZ : Q.under ℤ = Ideal.span {(p : ℤ)})
    (hFrob : IsArithFrobAt ℤ (g.restrictNormal E) Q) :
    (p : ZMod 24) = (cyclores 24 g : ZMod 24) := by
  have hp24 : ¬ p ∣ 24 := by
    intro h
    have h' : p ∣ 2 ^ 3 * 3 := h
    rcases hp.dvd_mul.mp h' with h₂ | h₃
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h₂)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h₃
      omega
  let z : E := ⟨ζ, hζE⟩
  have hz : IsPrimitiveRoot z 24 := hζ.of_map_of_injective (f := E.val) E.val.injective
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQZ.symm⟩
  have h24 : (24 : 𝓞 E) ∉ Q := by
    intro h
    exact hp24 (Int.natCast_dvd_natCast.mp
      ((Ideal.algebraMap_mem_iff_dvd_of_liesOver Q (24 : ℤ)).mp (by simpa using h)))
  have hpow := hFrob.apply_of_pow_eq_one hz.toInteger_isPrimitiveRoot.pow_eq_one h24
  rw [Ideal.natCard_quotient_under_of_liesOver (n := p) Q] at hpow
  have hact : g.restrictNormal E z = z ^ p := congrArg (fun w : 𝓞 E ↦ (w : E)) hpow
  have hg : g ζ = ζ ^ p := by
    have h := congrArg (algebraMap E (AlgebraicClosure ℚ)) hact
    rwa [AlgEquiv.restrictNormal_commutes, map_pow] at h
  have hχ : g ζ = ζ ^ (cyclores 24 g : ZMod 24).val :=
    modularCyclotomicCharacter.spec (L := AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) 24) g.toRingEquiv
      (SetLike.coe_mem hζ.toRootsOfUnity)
  rw [← ZMod.natCast_zmod_val (cyclores 24 g : ZMod 24), ZMod.natCast_eq_natCast_iff]
  simpa only [← hζ.eq_orderOf] using
    (hζ.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mp (hg.symm.trans hχ)

/-- The density argument of `sec:translation` matches the cyclotomic residue and any
finite trace jet of an absolute automorphism by a prime greater than three. All simultaneous
Frobenius representatives of that prime give the same jet. -/
@[blueprint "lem_trace_prime_approx"]
theorem trace_prime_approx (i : MonskyHeckeAction) (c : CmmEtaTrace)
    (hDegree : EtaMonskyDegreeBound) (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted)
    (hRealizes : TraceRealizes i c t) (g : EtaAbsoluteGalois) (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p : ZMod 24) = (cyclores 24 g : ZMod 24) ∧
      ∀ u : EtaAbsoluteGalois, IsSimultaneousFrob p u →
        t u - t g ∈ (etaHeckeMaxIdeal ^ n).map (algebraMap EtaHeckeR EtaHeckeCompleted) := by
  obtain ⟨_, ρ, hρ, _, _, hcofinal⟩ := etaHecke_window_restriction i hDegree
  obtain ⟨d, hd⟩ := hcofinal n
  let W := c.window d
  let N := W.field
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 24
  let C := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
  let : IsCyclotomicExtension {24} ℚ C := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : FiniteDimensional ℚ C := IsCyclotomicExtension.finiteDimensional {24} ℚ C
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {24} ℚ C
  let E := N.E ⊔ C
  let : NumberField E := { to_finiteDimensional := inferInstance }
  let : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨p, hp, hp₃, Q, hQ, hQZ, hFrob⟩ := exists_prime_with_frobenius E (g.restrictNormal E)
  have hζE : ζ ∈ E := (le_sup_right : C ≤ E)
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ))
  refine ⟨p, hp, hp₃, cyclores_eq_of_frobenius hζ hζE g hp hp₃ Q hQZ hFrob, ?_⟩
  -- Restrict the chosen Frobenius to the window field. Both trace actions there are `T_p`.
  let : Algebra N.E E := (IntermediateField.inclusion (show N.E ≤ E from le_sup_left)).toAlgebra
  let : IsScalarTower ℚ N.E E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower N.E E (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq' rfl
  let : Q.IsPrime := hQ
  have hFrobN : N.IsFrobenius p (N.restrict g) := by
    refine ⟨Q.under (𝓞 N.E), inferInstance,
      (Ideal.under_under (A := ℤ) (B := 𝓞 N.E) Q).trans hQZ, ?_⟩
    change IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom N.E g) _
    rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply N.E E,
      ← Ideal.isArithFrobAt_ringOfIntegers_rat_iff]
    exact ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ Q).mpr hFrob).restrictNormal
  intro u hu
  have huAct := ((simultaneous_frobenius_lift p hp hp₃).2 i c t hRealizes u hu).1
  have hEq : ρ d (t u) = ρ d (t g) := by
    apply LinearMap.ext
    intro f
    let fW : etaCoprimeSpan := ⟨f.val, etaCoprimeTrunc_le_span d f.property⟩
    apply Subtype.ext
    calc
      (ρ d (t u) f).val = (i.act (t u) fW).val := hρ d (t u) fW f rfl
      _ = etaHecke p f.val := huAct fW
      _ = (W.traceAction g f).val := (W.frobenius p hp hp₃ (N.restrict g) hFrobN f).symm
      _ = (i.act (t g) fW).val := (hRealizes g d fW f rfl).symm
      _ = (ρ d (t g) f).val := (hρ d (t g) fW f rfl).symm
  apply hd
  change ρ d (t u - t g) = 0
  rw [map_sub, hEq, sub_self]

end PartitionParityEtaPowers.Trace
