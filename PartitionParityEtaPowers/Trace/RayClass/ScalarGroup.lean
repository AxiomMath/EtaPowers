/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Field
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus

import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Trace.Ray.IntegralModel
import PartitionParityEtaPowers.Trace.Ray.Representations
import TauCeti.NumberTheory.NumberField.Global.RayClass.CongruenceQuotient
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue

/-! # The scalar quotient of the ray class group of `ℚ(√-6)` -/

@[expose] public section

noncomputable section

open TauCeti.GlobalNumberFields
open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- The integer `24 L_k` generating the finite ray modulus is nonzero. Used in `thm:law`. -/
instance rayModulus_neZero (k : ℕ) : NeZero (24 * etaL k) :=
  ⟨mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩

/-- The finite modulus `24 L_k 𝓞_K`, with no infinite part. Used in `thm:law`. -/
abbrev rayModulus (k : ℕ) := Inputs.integerRayModulus RayField (24 * etaL k)

/-- The ray class group modulo `24 L_k 𝓞_K`, quotiented by rational principal classes. Used in
`thm:law`. -/
@[blueprint "def_ray_scalar_group"]
abbrev RayScalarGroup (k : ℕ) := Inputs.ScalarRayClassGroup RayField (24 * etaL k)

/-- The nonzero integral ideals prime to the finite ray modulus. Used in `thm:law`. -/
abbrev RayIntegralIdeal (k : ℕ) := integralIdealsPrimeTo (rayModulus k)

/-- The class of an integral ideal in the scalar quotient. Used in `thm:law`. -/
def rayIdealClass (k : ℕ) : RayIntegralIdeal k →* RayScalarGroup k :=
  (QuotientGroup.mk' (Inputs.scalarRayClasses RayField (24 * etaL k))).comp
    (idealClass (rayModulus k))

/-- The ray modulus and the ideal `(6)` have the same prime support. Used in `thm:law`. -/
theorem rayIntegralIdeal_mem_iff (k : ℕ) (I : Ideal (𝓞 RayField)) :
    I ∈ integralIdealsPrimeTo (rayModulus k) ↔
      I ≠ ⊥ ∧ IsCoprime I (Ideal.span {(6 : 𝓞 RayField)}) := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top,
    ← Ideal.isCoprime_iff_sup_eq]
  have hm : (rayModulus k).finitePart =
      Ideal.span {(6 : 𝓞 RayField)} * (Ideal.span {(2 : 𝓞 RayField)}) ^ (k - 1 + 2) := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    change Ideal.span {((24 * etaL k : ℕ) : 𝓞 RayField)} = _
    norm_num [etaL, pow_add, mul_assoc, mul_comm]
  rw [hm]
  refine and_congr_right fun _ ↦ ⟨IsCoprime.of_mul_right_left, fun h ↦ h.mul_right ?_⟩
  exact (h.of_isCoprime_of_dvd_right
    (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨3, by norm_num⟩)).pow_right

private abbrev O := 𝓞 RayField
private abbrev level (k : ℕ) := 24 * etaL k
private abbrev Residue (k : ℕ) := O ⧸ (rayModulus k).finitePart
private abbrev QuadResidue (k : ℕ) :=
  QuadraticAlgebra (ZMod (level k)) (Int.castRingHom _ (-6)) (Int.castRingHom _ 0)

private theorem fundamentalDiscr : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-6 : ℤ) 0) := by
  rw [show QuadraticAlgebra.discr (-6 : ℤ) 0 = 4 * (-6) by norm_num [QuadraticAlgebra.discr_def],
    Int.isFundamentalDiscr_four_mul]
  refine ⟨?_, Or.inl (by norm_num)⟩
  apply Int.squarefree_natAbs.mp
  change Squarefree (2 * 3 : ℕ)
  exact (Nat.squarefree_mul (by decide)).2 ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private def integerCoords : O ≃ₐ[ℤ] QuadraticAlgebra ℤ (-6) 0 :=
  (QuadraticAlgebra.Int.algEquivIntegralClosure fundamentalDiscr).symm

private def reduce (k : ℕ) : O →+* QuadResidue k :=
  (QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod (level k))) (-6) 0).comp
    integerCoords.toRingEquiv.toRingHom

private theorem reduce_re (k : ℕ) (x : O) : (reduce k x).re = ((integerCoords x).re : ZMod _) :=
  rfl

private theorem reduce_im (k : ℕ) (x : O) : (reduce k x).im = ((integerCoords x).im : ZMod _) :=
  rfl

private theorem reduce_surjective (k : ℕ) : Function.Surjective (reduce k) :=
  (QuadraticAlgebra.mapRingHom_surjective (Int.castRingHom (ZMod (level k))) (-6) 0
    ZMod.intCast_surjective).comp integerCoords.surjective

private theorem reduce_ker (k : ℕ) : RingHom.ker (reduce k) = (rayModulus k).finitePart := by
  ext x
  rw [RingHom.mem_ker]
  change reduce k x = 0 ↔ x ∈ Ideal.span {(level k : O)}
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hx
    have h₁ : (((integerCoords x).re : ℤ) : ZMod (level k)) = 0 :=
      (reduce_re k x).symm.trans (congrArg QuadraticAlgebra.re hx)
    have h₂ : (((integerCoords x).im : ℤ) : ZMod (level k)) = 0 :=
      (reduce_im k x).symm.trans (congrArg QuadraticAlgebra.im hx)
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂
    refine ⟨integerCoords.symm ⟨a, b⟩, integerCoords.injective ?_⟩
    rw [map_mul, map_natCast, AlgEquiv.apply_symm_apply]
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      simpa only [mul_zero, zero_mul, add_zero] using ha
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      simpa only [mul_zero, zero_mul, add_zero] using hb
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast]
    have hm : (level k : QuadResidue k) = 0 := by
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, ZMod.natCast_self]
      · rw [QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_zero]
    rw [hm, zero_mul]

private def residueEquiv (k : ℕ) : Residue k ≃+* QuadResidue k :=
  (Ideal.quotEquivOfEq (reduce_ker k).symm).trans
    ((reduce k).quotientKerEquivOfSurjective (reduce_surjective k))

-- The imaginary term contributes only a nilpotent perturbation to the norm modulo
-- the modulus, since its coefficient is six and the modulus is supported at two and three.
private theorem six_nilpotent (k : ℕ) (hk : 3 ≤ k) : IsNilpotent (6 : ZMod (level k)) := by
  refine ⟨k + 2, ?_⟩
  change ((6 : ℕ) : ZMod (level k)) ^ (k + 2) = 0
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have h : level k = 2 ^ (k + 2) * 3 := by
    rw [show k + 2 = k - 1 + 3 by omega]
    simp only [level, etaL, pow_add, Nat.reducePow]
    ring1
  rw [h, show (6 : ℕ) = 2 * 3 by decide, mul_pow]
  exact Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by omega))

private theorem unit_iff_re (k : ℕ) (hk : 3 ≤ k) (x : QuadResidue k) : IsUnit x ↔ IsUnit x.re := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  have hx : x.norm = x.re ^ 2 + 6 * x.im ^ 2 := by
    simp [QuadraticAlgebra.norm_def, sq, mul_assoc, mul_left_comm]
  rw [hx]
  have hn : IsNilpotent (6 * x.im ^ 2) :=
    (Commute.all _ _).isNilpotent_mul_right (six_nilpotent k hk)
  refine ⟨fun hu ↦ (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp ?_,
    fun hu ↦ hn.isUnit_add_left_of_commute (hu.pow 2) (Commute.all _ _)⟩
  simpa only [← sub_eq_add_neg, add_sub_cancel_right] using
    hn.neg.isUnit_add_left_of_commute hu (Commute.all _ _)

private def residueUnitsEquiv (k : ℕ) (hk : 3 ≤ k) :
    (QuadResidue k)ˣ ≃ (ZMod (level k))ˣ × ZMod (level k) :=
  Equiv.ofBijective (fun u : (QuadResidue k)ˣ ↦
    (((unit_iff_re k hk (u : QuadResidue k)).mp u.isUnit).unit, (u : QuadResidue k).im)) <| by
    constructor
    · intro u v h
      apply Units.ext
      apply QuadraticAlgebra.ext
      · simpa only [IsUnit.unit_spec] using congrArg (fun p ↦ (p.1 : ZMod (level k))) h
      · exact congrArg Prod.snd h
    · intro p
      let x : QuadResidue k := ⟨p.1, p.2⟩
      have hx : IsUnit x := (unit_iff_re k hk x).mpr p.1.isUnit
      refine ⟨hx.unit, Prod.ext (Units.ext ?_) ?_⟩
      · simp only [IsUnit.unit_spec, x]
      · simp only [IsUnit.unit_spec, x]

private abbrev Signs (k : ℕ) := (rayModulus k).infinitePart → ℤˣ
private abbrev RayPresentation (k : ℕ) := (Residue k)ˣ × Signs k

private instance signsUnique (k : ℕ) : Unique (Signs k) where
  default := 1
  uniq _ := funext fun p ↦ False.elim (by simpa [rayModulus, Inputs.integerRayModulus] using p.2)

private def includeScalar (k : ℕ) : ZMod (level k) →+* Residue k :=
  (residueEquiv k).symm.toRingHom.comp (algebraMap (ZMod (level k)) (QuadResidue k))

private theorem includeScalar_intCast (k : ℕ) (b : ℤ) :
    includeScalar k b = Ideal.Quotient.mk _ (b : O) := by
  rw [map_intCast, map_intCast]

private def includeScalarUnits (k : ℕ) : (ZMod (level k))ˣ →* RayPresentation k :=
  (MonoidHom.inl _ _).comp (Units.map (includeScalar k).toMonoidHom)

private theorem includeScalarUnits_injective (k : ℕ) :
    Function.Injective (includeScalarUnits k) := by
  intro u v h
  apply Units.ext
  apply QuadraticAlgebra.algebraMap_injective
    (a := Int.castRingHom _ (-6)) (b := Int.castRingHom _ 0)
  apply (residueEquiv k).symm.injective
  exact congrArg (fun p : RayPresentation k ↦ (p.1 : Residue k)) h

private theorem residueHom_integral (k : ℕ) (x : primeToSubgroup (rayModulus k)) (a : O)
    (hx : ((x : RayFieldˣ) : RayField) = a) :
    (residueHom (rayModulus k) x : Residue k) = Ideal.Quotient.mk _ a := by
  rw [coe_residueHom]
  apply residue_eq (b := 1) x (by simp)
  simpa using hx.symm

private theorem scalar_class_eq (k : ℕ) (u : (ZMod (level k))ˣ) (b : ℤ)
    (hu : (u : ZMod (level k)) = b) (I : RayIntegralIdeal k)
    (hI : (I : Ideal O) = Ideal.span {(b : O)}) :
    residueSignRayClass (rayModulus k) (includeScalarUnits k u) = idealClass (rayModulus k) I := by
  obtain ⟨x, hx, hClass⟩ := exists_idealClass_eq_principalRayClass hI
  rw [hClass, ← residueSignRayClass_residueSignHom]
  congr 1
  refine Prod.ext (Units.ext ?_) (Subsingleton.elim _ _)
  rw [residueSignHom_fst]
  change includeScalar k (u : ZMod (level k)) = (residueHom (rayModulus k) x : Residue k)
  rw [hu, includeScalar_intCast, residueHom_integral k x (b : O) hx]

private theorem scalar_coprime_iff (k : ℕ) (b : ℤ) :
    IsUnit (b : ZMod (level k)) ↔ b.natAbs.Coprime (level k) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_nat_coprime]
  exact Iff.rfl

private def rationalIdeal (k : ℕ) (b : ℤ) (hb : b.natAbs.Coprime (level k)) : RayIntegralIdeal k :=
  ⟨Ideal.span {(b : O)}, by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top,
      ← Ideal.isCoprime_iff_sup_eq]
    have hne : b ≠ 0 := by
      intro h
      have h' := hb.coprime_dvd_right (dvd_mul_right 24 (etaL k))
      norm_num [h] at h'
    have hc : IsCoprime b (level k : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hb
    refine ⟨Ideal.span_singleton_eq_bot.not.mpr (Int.cast_ne_zero.mpr hne), ?_⟩
    change IsCoprime (Ideal.span {(b : O)}) (Ideal.span {(level k : O)})
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (by
      simpa using hc.map (Int.castRingHom O))⟩

-- Each scalar unit has an integer representative coprime to the level, and each scalar
-- generator of the ray subgroup comes from such a unit.
private theorem scalar_subgroup (k : ℕ) :
    Inputs.scalarRayClasses RayField (level k) =
      (includeScalarUnits k).range.map (residueSignRayClass (rayModulus k)) := by
  rw [← MonoidHom.range_comp]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨b, I, hb, hI, rfl⟩
    have hu := (scalar_coprime_iff k b).mpr hb
    exact ⟨hu.unit, scalar_class_eq k hu.unit b hu.unit_spec I hI⟩
  · rintro c ⟨u, rfl⟩
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (u : ZMod (level k))
    have hbn : b.natAbs.Coprime (level k) := (scalar_coprime_iff k b).mp (hb ▸ u.isUnit)
    let I := rationalIdeal k b hbn
    apply Subgroup.subset_closure
    exact ⟨b, I, hbn, rfl, scalar_class_eq k u b hb.symm I rfl⟩

private theorem rayClass_ker_le_scalars (k : ℕ) :
    (residueSignRayClass (rayModulus k)).ker ≤ (includeScalarUnits k).range := by
  rw [ker_residueSignRayClass]
  rintro _ ⟨u, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤˣ, (u : O) = ((b : ℤ) : O) := by
    rcases rayIntegralModel.2.2.2.2.2.2 (u : O) |>.mp u.isUnit with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  refine ⟨Units.map (Int.castRingHom (ZMod (level k))).toMonoidHom b,
    Prod.ext (Units.ext ?_) (Subsingleton.elim _ _)⟩
  rw [unitsResidueSignHom_apply, residueSignHom_fst]
  change includeScalar k ((b : ℤ) : ZMod (level k)) =
    (residueHom (rayModulus k) (unitsToPrimeToSubgroup (rayModulus k) u) : Residue k)
  rw [includeScalar_intCast, residueHom_integral k _ (u : O) (by
    rw [coe_unitsToPrimeToSubgroup]
    rfl), hb]

private theorem presentation_card (k : ℕ) (hk : 3 ≤ k) :
    Nat.card (RayPresentation k) = Nat.card (ZMod (level k))ˣ * level k := by
  rw [Nat.card_prod, Nat.card_unique (α := Signs k), mul_one,
    Nat.card_congr (Units.mapEquiv (residueEquiv k).toMulEquiv).toEquiv,
    Nat.card_congr (residueUnitsEquiv k hk), Nat.card_prod,
    Nat.card_eq_fintype_card (α := ZMod (level k)), ZMod.card]

private theorem scalar_index (k : ℕ) (hk : 3 ≤ k) :
    (includeScalarUnits k).range.index = level k := by
  have h := (includeScalarUnits k).range.card_mul_index
  rw [← Nat.card_congr (MonoidHom.ofInjective (includeScalarUnits_injective k)).toEquiv,
    presentation_card k hk] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

/-- The scalar ray quotient has exactly `48 L_k` elements. Used in `cor:exceptionalrange`. -/
@[blueprint "lem_ray_quotient_size"]
theorem rayQuotientSize (k : ℕ) (hk : 3 ≤ k) : Nat.card (RayScalarGroup k) = 48 * etaL k := by
  change (Inputs.scalarRayClasses RayField (level k)).index = _
  rw [scalar_subgroup, Subgroup.index_map, sup_of_le_left (rayClass_ker_le_scalars k),
    scalar_index k hk, range_residueSignRayClass, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (rayClassToClassGroup_surjective _), Subgroup.card_top,
    Nat.card_eq_fintype_card, ← NumberField.classNumber, rayClassAndNorms.1]
  simp only [level]
  ring1

end PartitionParityEtaPowers.Trace
