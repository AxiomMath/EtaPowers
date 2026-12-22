/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Instances.TrivSqZeroExt
public import Mathlib.Topology.Instances.ZMod
public import PartitionParityEtaPowers.Trace.Completed.Realizes
public import PartitionParityEtaPowers.Trace.Core.Cyclores
public import PartitionParityEtaPowers.Trace.Core.ProTwoGroup
public import PartitionParityEtaPowers.Trace.Core.Stabilizer
public import PartitionParityEtaPowers.Trace.Field.ReducedHecke
public import PartitionParityEtaPowers.TraceAlgebra
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Algebra.OpenSubgroup
import PartitionParityEtaPowers.Trace.Completed.Jets
import PartitionParityEtaPowers.Trace.Completed.Lift
import PartitionParityEtaPowers.Trace.Frobenius.Grades
import TauCeti.NumberTheory.RamificationInertia.Tower

/-! # Descent of the completed trace to the pro-two Galois group -/

public section

open scoped MvPowerSeries.WithPiTopology

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped NumberField

private noncomputable abbrev jetIdeal (n : ℕ) : Ideal EtaHeckeCompleted :=
  Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ n)

/-- The coefficient power series ring has characteristic two. Used in `sec:translation`. -/
local instance : CharP EtaHeckeR 2 :=
  charP_of_injective_ringHom (algebraMap (ZMod 2) EtaHeckeR).injective 2

/-- The square-zero extension of the coefficient ring still has characteristic two.
Used in `sec:translation`. -/
local instance : CharP EtaHeckeCompleted 2 :=
  charP_of_injective_ringHom (algebraMap (ZMod 2) EtaHeckeCompleted).injective 2

private noncomputable def reducedTrace (n : ℕ)
    (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted) :
    GroupTrace EtaAbsoluteGalois (ReducedHecke n) where
  toFun g := Ideal.Quotient.mk (jetIdeal n) (t g)
  trace_one := by rw [t.trace_one, map_zero]
  cyclic g h := congrArg _ (t.cyclic g h)
  skein g h := by rw [← map_add, t.skein, map_mul]

private theorem trace_descends {G H A : Type*} [Group G] [Group H] [CommRing A]
    (t : GroupTrace G A) (f : G →* H) (hf : Function.Surjective f)
    (h : f.ker ≤ translationStabilizer t.toFun) :
    ∃ s : GroupTrace H A, ∀ g, s (f g) = t g := by
  classical
  let s : H → A := fun x ↦ t (Classical.choose (hf x))
  have hs (g : G) : s (f g) = t g := by
    let u := Classical.choose (hf (f g))
    have hu : f u = f g := Classical.choose_spec (hf (f g))
    have hmem : u * g⁻¹ ∈ f.ker := by simp [MonoidHom.mem_ker, hu]
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      (mem_translationStabilizer.mp (h hmem) g)
  refine ⟨⟨s, ?_, ?_, ?_⟩, hs⟩
  · rw [← f.map_one, hs, t.trace_one]
  · rintro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← f.map_mul, ← f.map_mul, hs, hs]
    exact t.cyclic x y
  · rintro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← f.map_inv, ← f.map_mul, ← f.map_mul, hs, hs, hs, hs]
    exact t.skein x y

private theorem trace_jet_separates {x y : EtaHeckeCompleted}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (jetIdeal n) x = Ideal.Quotient.mk (jetIdeal n) y) :
    x = y := by
  let : T2Space EtaHeckeCompleted := etaHecke_jets.2.2.1
  by_contra hxy
  have hU : ({x - y}ᶜ : Set EtaHeckeCompleted) ∈ nhds 0 :=
    isOpen_compl_singleton.mem_nhds (by simpa [eq_comm, sub_eq_zero] using hxy)
  obtain ⟨n, _, hn⟩ := etaHecke_jets.2.2.2.1.mem_iff.mp hU
  exact hn (Ideal.Quotient.eq.mp (h n)) rfl

private theorem trace_square (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted)
    (g : EtaAbsoluteGalois) : t (g ^ 2) = t g ^ 2 := by
  simpa only [pow_two, inv_mul_cancel, t.trace_one, add_zero] using t.skein g g

private theorem trace_pow_two_mem (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted)
    (hfst : ∀ g, MvPowerSeries.constantCoeff (t g).fst = 0)
    (g : EtaAbsoluteGalois) (k : ℕ) : t (g ^ (2 ^ (k + 1))) ∈ jetIdeal (2 ^ (k + 1)) := by
  induction k with
  | zero =>
    change t (g ^ 2) ∈ jetIdeal 2
    rw [trace_square]
    have hm : (t g).fst ∈ etaHeckeMaxIdeal := by
      rw [← pow_one etaHeckeMaxIdeal, etaHecke_jets.1]
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a b
      rw [etaHeckeIndex, Finsupp.single_zero, Finsupp.single_zero, add_zero,
        MvPowerSeries.coeff_zero_eq_constantCoeff]
      exact hfst g
    have hsq : t g ^ 2 = algebraMap EtaHeckeR EtaHeckeCompleted ((t g).fst ^ 2) := by
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_pow]
        rfl
      · rw [TrivSqZeroExt.snd_pow, CharTwo.two_nsmul]
        rfl
    rw [hsq]
    exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hm 2)
  | succ k ih =>
    rw [pow_succ (2 : ℕ) (k + 1), pow_mul, trace_square]
    unfold jetIdeal at ih ⊢
    rw [Ideal.map_pow] at ih ⊢
    rw [pow_mul]
    exact Ideal.pow_mem_pow ih 2

private theorem pow_mem_jet_stabilizer (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted)
    (hfst : ∀ g, MvPowerSeries.constantCoeff (t g).fst = 0) (n : ℕ) (u : EtaAbsoluteGalois) :
    u ^ (2 ^ (n + 2)) ∈ translationStabilizer (fun g ↦ Ideal.Quotient.mk (jetIdeal n) (t g)) := by
  rw [mem_translationStabilizer]
  intro v
  rw [Ideal.Quotient.eq, pow_succ (2 : ℕ) (n + 1), pow_mul]
  let w := u ^ (2 ^ (n + 1))
  change t (w ^ 2 * v) - t v ∈ jetIdeal n
  have hs : t (w ^ 2 * v) - t v = t w * t (w * v) := by
    simpa only [pow_two, mul_assoc, inv_mul_cancel_left, sub_eq_add_neg, CharTwo.neg_eq] using
      t.skein w (w * v)
  rw [hs]
  apply Ideal.mul_mem_right
  have hn : n ≤ 2 ^ (n + 1) := (Nat.le_succ n).trans (Nat.lt_two_pow_self (n := n + 1)).le
  exact Ideal.map_mono (Ideal.pow_le_pow_right hn) (trace_pow_two_mem t hfst u n)

private theorem permitted_fixedField (W : EtaGaloisField) (N : Subgroup EtaAbsoluteGalois)
    (hN : IsOpen (N : Set EtaAbsoluteGalois)) [N.Normal] (hW : W.restrict.ker ≤ N) :
    ∃ K : EtaGaloisField, K.E = IntermediateField.fixedField N ∧ K.restrict.ker = N := by
  let F := IntermediateField.fixedField N
  have hClosed : IsClosed (N : Set EtaAbsoluteGalois) := N.isClosed_of_isOpen hN
  have hfix : F.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, hClosed⟩
  have hF : F ≤ W.E := by
    have h := IntermediateField.fixedField_le hW
    rw [EtaGaloisField.restrict, IntermediateField.restrictNormalHom_ker,
      InfiniteGalois.fixedField_fixingSubgroup] at h
    exact h
  have ⟨hfin, hGal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois F).mp
    (by rw [hfix]; exact ⟨hN, inferInstance⟩)
  let : NumberField F := { to_finiteDimensional := hfin }
  let : IsGalois ℚ F := hGal
  let : Algebra F W.E := (IntermediateField.inclusion hF).toRingHom.toAlgebra
  let : IsScalarTower ℚ F W.E := IsScalarTower.of_algebraMap_eq' rfl
  let K : EtaGaloisField :=
    { E := F
      unramified := fun p hp h₃ P _ _ ↦
        TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 W.E)
          (W.unramified p hp h₃) P }
  exact ⟨K, rfl, (IntermediateField.restrictNormalHom_ker F).trans hfix⟩

private theorem cyclores_twentyFour_factors :
    ∃ (K : EtaGaloisField) (_ : Module.finrank ℚ K.E = 2 ^ 3)
      (χ : (K.E ≃ₐ[ℚ] K.E) →* (ZMod 24)ˣ), χ.comp K.restrict = cyclores 24 := by
  classical
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 24
  let F := IntermediateField.adjoin ℚ ({z} : Set (AlgebraicClosure ℚ))
  let : IsCyclotomicExtension {24} ℚ F := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField F := IsCyclotomicExtension.numberField {24} ℚ F
  let : IsGalois ℚ F := IsCyclotomicExtension.isGalois {24} ℚ F
  let K : EtaGaloisField :=
    { E := F
      unramified := by
        intro p hp h₃
        apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
        intro P _ hP
        let : Fact p.Prime := ⟨hp⟩
        let := hP
        apply IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := 24) (p := p)
        intro h
        have h' : p ∣ 2 ^ 3 * 3 := h
        rcases hp.dvd_mul.mp h' with h₂ | h₃'
        · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h₂)
          omega
        · have := Nat.le_of_dvd (by decide : 0 < 3) h₃'
          omega }
  have hdeg : Module.finrank ℚ K.E = 2 ^ 3 :=
    (IsCyclotomicExtension.Rat.finrank 24 F).trans (by decide)
  let zF : F := ⟨z, IntermediateField.subset_adjoin ℚ {z} (Set.mem_singleton z)⟩
  have hzF : IsPrimitiveRoot zF 24 := hz.of_map_of_injective (f := F.val) F.val.injective
  refine ⟨K, hdeg, hzF.autToPow ℚ, ?_⟩
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply ZMod.val_injective 24
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  change z ^ ((hzF.autToPow ℚ (K.restrict g) : (ZMod 24)ˣ) : ZMod 24).val =
    z ^ ((cyclores 24 g : (ZMod 24)ˣ) : ZMod 24).val
  trans g z
  · have h := congrArg F.val (hzF.autToPow_spec ℚ (K.restrict g))
    rw [map_pow] at h
    change _ = algebraMap F (AlgebraicClosure ℚ) (g.restrictNormal F zF) at h
    rwa [AlgEquiv.restrictNormal_commutes] at h
  · exact modularCyclotomicCharacter.spec (L := AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) 24) g.toRingEquiv
      (SetLike.coe_mem hz.toRootsOfUnity)

/-- In `sec:translation`, the trace modulo each power of the maximal ideal cuts out
an open normal subgroup with permitted fixed field of two-power degree. The trace and
cyclotomic character descend continuously, and each descended jet factors through the
Galois group of its fixed field. -/
@[blueprint "lem_trace_protwo"]
theorem trace_protwo (i : MonskyHeckeAction) (c : CmmEtaTrace) (hDegree : EtaMonskyDegreeBound)
    (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted) (hRealizes : TraceRealizes i c t) :
    TauCeti.IsProP 2 TraceProTwo ∧
    ∃ (tΓ : GroupTrace TraceProTwo EtaHeckeCompleted) (χΓ : TraceProTwo →* (ZMod 24)ˣ),
      (∀ g : EtaAbsoluteGalois, tΓ (toProTwo g) = t g) ∧ χΓ.comp toProTwo = cyclores 24 ∧
      Continuous tΓ.toFun ∧ Continuous χΓ ∧
      ∀ n : ℕ,
        let N := translationStabilizer (fun g ↦ (Ideal.Quotient.mk _ (t g) : ReducedHecke n))
        IsOpen (N : Set EtaAbsoluteGalois) ∧ N.Normal ∧
        ∃ K : EtaGaloisField,
          K.E = IntermediateField.fixedField N ∧ K.restrict.ker = N ∧
          (∃ j : ℕ, Module.finrank ℚ K.E = 2 ^ j) ∧
          ∃ (q : TraceProTwo →* (K.E ≃ₐ[ℚ] K.E))
            (s : GroupTrace (K.E ≃ₐ[ℚ] K.E) (ReducedHecke n)),
            q.comp toProTwo = K.restrict ∧ Continuous q ∧
            ∀ g : TraceProTwo, (Ideal.Quotient.mk _ (tΓ g) : ReducedHecke n) = s (q g) := by
  classical
  obtain ⟨hwin, htCont, _⟩ := (etaHecke_trace_lift i c hDegree).2 t hRealizes
  have hfst g := (trace_grades i c hDegree t hRealizes g).2.1
  have hfields (n : ℕ) :
      let N := translationStabilizer (reducedTrace n t).toFun
      IsOpen (N : Set EtaAbsoluteGalois) ∧ N.Normal ∧
      ∃ K : EtaGaloisField, K.E = IntermediateField.fixedField N ∧ K.restrict.ker = N ∧
        ∃ j : ℕ, Module.finrank ℚ K.E = 2 ^ j := by
    let N := translationStabilizer (reducedTrace n t).toFun
    let : N.Normal := translationStabilizer_normal _ (reducedTrace n t).cyclic
    obtain ⟨d, s, hs⟩ := hwin n
    let W := (c.window d).field
    have hW : W.restrict.ker ≤ N := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      change ∀ v, Ideal.Quotient.mk (jetIdeal n) (t (g * v)) = Ideal.Quotient.mk (jetIdeal n) (t v)
      intro v
      rw [hs, hs, map_mul, hg, one_mul]
    have hN : IsOpen (N : Set EtaAbsoluteGalois) := Subgroup.isOpen_mono hW (by
      rw [EtaGaloisField.restrict, IntermediateField.restrictNormalHom_ker]
      exact W.E.fixingSubgroup_isOpen)
    obtain ⟨K, hK, hker⟩ := permitted_fixedField W N hN hW
    have hsurj : Function.Surjective K.restrict := AlgEquiv.restrictNormalHom_surjective _
    let e : EtaAbsoluteGalois ⧸ N ≃* (K.E ≃ₐ[ℚ] K.E) :=
      QuotientGroup.liftEquiv N hsurj hker.symm
    have hP : IsPGroup 2 (EtaAbsoluteGalois ⧸ N) := by
      intro a
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N a
      refine ⟨n + 2, ?_⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).2 (pow_mem_jet_stabilizer t hfst n u)
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨j, hj⟩ := (hP.of_equiv e).exists_card_eq
    rw [IsGalois.card_aut_eq_finrank] at hj
    exact ⟨hN, inferInstance, K, hK, hker, j, hj⟩
  have hstab (n : ℕ) : proTwoKernel ≤ translationStabilizer (reducedTrace n t).toFun := by
    obtain ⟨_, _, K, _, hker, hdeg⟩ := hfields n
    simpa only [hker] using proTwoKernel_le K hdeg
  have htker : toProTwo.ker ≤ translationStabilizer t.toFun := by
    intro g hg
    have hg' : g ∈ proTwoKernel := (QuotientGroup.eq_one_iff g).1 (MonoidHom.mem_ker.mp hg)
    rw [mem_translationStabilizer]
    intro v
    apply trace_jet_separates
    exact fun n ↦ mem_translationStabilizer.mp (hstab n hg') v
  obtain ⟨tΓ, htΓ⟩ := trace_descends t toProTwo toProTwo_surjective htker
  obtain ⟨C, hdegC, χC, hχC⟩ := cyclores_twentyFour_factors
  let qC : TraceProTwo →* (C.E ≃ₐ[ℚ] C.E) :=
    QuotientGroup.lift proTwoKernel C.restrict (proTwoKernel_le C ⟨3, hdegC⟩)
  have hqC : Continuous qC := (continuous_proTwo_iff _).2
    (InfiniteGalois.restrictNormalHom_continuous C.E)
  refine ⟨traceProTwo_isProP, tΓ, χC.comp qC, htΓ, hχC, ?_, ?_, ?_⟩
  · apply (continuous_proTwo_iff _).2
    simpa only [Function.comp_def, htΓ] using htCont
  · exact (continuous_of_discreteTopology (f := χC)).comp hqC
  · intro n
    obtain ⟨hN, hNormal, K, hK, hker, hdeg⟩ := hfields n
    let q : TraceProTwo →* (K.E ≃ₐ[ℚ] K.E) :=
      QuotientGroup.lift proTwoKernel K.restrict (proTwoKernel_le K hdeg)
    have hq : Continuous q := (continuous_proTwo_iff _).2
      (InfiniteGalois.restrictNormalHom_continuous K.E)
    have hf : K.restrict.ker ≤ translationStabilizer (reducedTrace n t).toFun := hker.le
    obtain ⟨s, hs⟩ := trace_descends (reducedTrace n t) K.restrict
      (AlgEquiv.restrictNormalHom_surjective _) hf
    refine ⟨hN, hNormal, K, hK, hker, hdeg, q, s, rfl, hq, ?_⟩
    intro g
    obtain ⟨g, rfl⟩ := toProTwo_surjective g
    change Ideal.Quotient.mk (jetIdeal n) (tΓ (toProTwo g)) = s (K.restrict g)
    rw [htΓ, hs]
    rfl

end PartitionParityEtaPowers.Trace
