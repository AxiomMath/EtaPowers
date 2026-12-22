/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Trace.Ray.Coordinate
public import PartitionParityEtaPowers.Trace.Ray.Ideals
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
public import PartitionParityEtaPowers.Trace.RayClass.ScalarGroup
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.NormNum
import PartitionParityEtaPowers.Inputs.Field
import PartitionParityEtaPowers.Trace.Core.Stabilizer
import PartitionParityEtaPowers.Trace.Ray.IntegralModel
import PartitionParityEtaPowers.Trace.Ray.Orbit
import PartitionParityEtaPowers.Trace.Ray.Representations
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-! # Descent of the ordinary class, norm, and coordinate to the scalar quotient -/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors
open TauCeti.GlobalNumberFields

namespace PartitionParityEtaPowers.Trace

/-- The ordinary ideal class of a nonzero integral ideal prime to the ray modulus. Used in
`thm:law`. -/
def rayOrdinaryIdealClass (k : ℕ) (I : RayIntegralIdeal k) : ClassGroup (𝓞 RayField) :=
  ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr
    ((rayIntegralIdeal_mem_iff k I).mp I.property).1⟩

/-- A quotient automorphism is induced by quadratic conjugation if it sends each integral ideal
class to the class of its conjugate ideal. Used in `cor:exceptionalrange`. -/
def IsRayConjugation (k : ℕ) (conj : RayScalarGroup k ≃* RayScalarGroup k) : Prop :=
  ∀ I : RayIntegralIdeal k, ∃ J : RayIntegralIdeal k,
    (J : Ideal (𝓞 RayField)) = rayConj I ∧ rayIdealClass k J = conj (rayIdealClass k I)

private abbrev O := 𝓞 RayField
private abbrev rayLevel (k : ℕ) := 24 * etaL k
private abbrev rayClass (k : ℕ) := idealClass (rayModulus k)
private abbrev rayScalars (k : ℕ) := Inputs.scalarRayClasses RayField (rayLevel k)
private abbrev rayQuot (k : ℕ) := QuotientGroup.mk' (rayScalars k)

private theorem ray_surj (k : ℕ) : Function.Surjective (rayIdealClass k) :=
  (QuotientGroup.mk'_surjective (rayScalars k)).comp (idealClass_surjective (rayModulus k))

private def nonzeroRayIdeal (k : ℕ) : RayIntegralIdeal k →* (Ideal O)⁰ where
  toFun I := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr ((rayIntegralIdeal_mem_iff k I).mp I.2).1⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private def ordinaryOnIdeals (k : ℕ) : RayIntegralIdeal k →* ClassGroup O :=
  ClassGroup.mk0.comp (nonzeroRayIdeal k)

private theorem ordinary_one_iff (k : ℕ) (I : RayIntegralIdeal k) :
    rayOrdinaryIdealClass k I = 1 ↔ (I : Ideal O).IsPrincipal :=
  ClassGroup.mk0_eq_one_iff _

private theorem ray_trivial_generator {k : ℕ} {I : RayIntegralIdeal k}
    (h : rayClass k I = 1) :
    ∃ a : O, a - 1 ∈ (rayModulus k).finitePart ∧ (I : Ideal O) = Ideal.span {a} := by
  obtain ⟨a, ha, _, hI⟩ := (idealClass_eq_one_iff_exists_generator I).mp h
  exact ⟨a, ha, hI⟩

private def ordinaryOnRay (k : ℕ) : RayClassGroup (rayModulus k) →* ClassGroup O :=
  idealClassLift (ordinaryOnIdeals k) fun I hI ↦ by
    obtain ⟨a, _, ha⟩ := ray_trivial_generator hI
    exact (ordinary_one_iff k I).mpr ⟨⟨a, ha⟩⟩

private theorem ordinaryOnRay_ideal (k : ℕ) (I : RayIntegralIdeal k) :
    ordinaryOnRay k (rayClass k I) = rayOrdinaryIdealClass k I :=
  idealClassLift_idealClass _ _ _

private theorem rayScalars_le_ker (k : ℕ) {M : Type*} [Monoid M]
    (f : RayClassGroup (rayModulus k) →* M)
    (hf : ∀ (b : ℤ) (I : RayIntegralIdeal k), b.natAbs.Coprime (rayLevel k) →
      (I : Ideal O) = Ideal.span {(b : O)} → f (rayClass k I) = 1) : rayScalars k ≤ f.ker := by
  apply Subgroup.closure_le _ |>.mpr
  rintro _ ⟨b, I, hb, hI, rfl⟩
  exact MonoidHom.mem_ker.mpr (hf b I hb hI)

private def ordinaryOnScalar (k : ℕ) : RayScalarGroup k →* ClassGroup O :=
  QuotientGroup.lift (rayScalars k) (ordinaryOnRay k) <| rayScalars_le_ker k _ fun b I _ hI ↦ by
    rw [ordinaryOnRay_ideal, ordinary_one_iff]
    exact ⟨⟨(b : O), hI⟩⟩

private theorem ordinaryOnScalar_ideal (k : ℕ) (I : RayIntegralIdeal k) :
    ordinaryOnScalar k (rayIdealClass k I) = rayOrdinaryIdealClass k I :=
  ordinaryOnRay_ideal k I

private theorem rayFundamental : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-6 : ℤ) 0) := by
  rw [show QuadraticAlgebra.discr (-6 : ℤ) 0 = 4 * (-6) by norm_num [QuadraticAlgebra.discr_def],
    Int.isFundamentalDiscr_four_mul]
  refine ⟨Int.squarefree_natAbs.mp ?_, Or.inl (by decide)⟩
  change Squarefree (2 * 3 : ℕ)
  exact (Nat.squarefree_mul (by decide)).2 ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private def rayIntegerCoords : O ≃ₐ[ℤ] QuadraticAlgebra ℤ (-6) 0 :=
  (QuadraticAlgebra.Int.algEquivIntegralClosure rayFundamental).symm

private theorem coords_omega : rayIntegerCoords integralOmega = QuadraticAlgebra.omega := by
  apply rayIntegerCoords.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  symm
  apply NumberField.RingOfIntegers.ext
  exact QuadraticAlgebra.Int.coe_algEquivIntegralClosure_omega rayFundamental

private theorem ray_norm_formula (a : O) :
    (Ideal.absNorm (Ideal.span {a}) : ℤ) =
      (rayIntegerCoords a).re ^ 2 + 6 * (rayIntegerCoords a).im ^ 2 := by
  have h : Algebra.norm ℤ a = (rayIntegerCoords a).re ^ 2 + 6 * (rayIntegerCoords a).im ^ 2 := by
    rw [← Algebra.norm_eq_of_algEquiv rayIntegerCoords, Algebra.norm_quadraticAlgebra_apply]
    simp [QuadraticAlgebra.norm_def, pow_two, mul_assoc]
  rw [Ideal.absNorm_span_singleton, h, Int.natAbs_of_nonneg (by positivity)]

private abbrev QuadMod (N : ℕ) :=
  QuadraticAlgebra (ZMod N) (Int.castRingHom (ZMod N) (-6)) (Int.castRingHom (ZMod N) 0)

private def reduceCoords (N : ℕ) : O →+* QuadMod N :=
  (QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod N)) (-6) 0).comp
    rayIntegerCoords.toRingEquiv.toRingHom

private theorem reduceCoords_re (N : ℕ) (a : O) :
    (reduceCoords N a).re = ((rayIntegerCoords a).re : ZMod N) := rfl

private theorem reduceCoords_im (N : ℕ) (a : O) :
    (reduceCoords N a).im = ((rayIntegerCoords a).im : ZMod N) := rfl

/-- An integral ray-congruent generator has coordinates `(1, 0)` modulo any divisor of the level.
Used in `thm:law`. -/
private theorem reduceCoords_one {k N : ℕ} (hN : N ∣ rayLevel k) {a : O}
    (ha : a - 1 ∈ (rayModulus k).finitePart) : reduceCoords N a = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one (reduceCoords N), ← map_sub]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
  rw [hb, map_mul, map_natCast]
  have hz : (rayLevel k : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hN
  have hz' : (rayLevel k : QuadMod N) = 0 := QuadraticAlgebra.ext hz rfl
  rw [hz', zero_mul]

private theorem ray_trivial_norm {k : ℕ} {I : RayIntegralIdeal k} (h : rayClass k I = 1) :
    ((I : Ideal O).absNorm : ZMod 24) = 1 := by
  obtain ⟨a, ha, hI⟩ := ray_trivial_generator h
  have hred := reduceCoords_one (N := 24) (dvd_mul_right _ _) ha
  have hre : ((rayIntegerCoords a).re : ZMod 24) = 1 := congrArg QuadraticAlgebra.re hred
  have him : ((rayIntegerCoords a).im : ZMod 24) = 0 := congrArg QuadraticAlgebra.im hred
  rw [hI, ← Int.cast_natCast, ray_norm_formula, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_pow, hre, him]
  norm_num

private def normOnIdeals (k : ℕ) : RayIntegralIdeal k →* ZMod 24 where
  toFun I := ((I : Ideal O).absNorm : ZMod 24)
  map_one' := by simp
  map_mul' I J := by simp [Submonoid.coe_mul]

private def normOnRay (k : ℕ) : RayClassGroup (rayModulus k) →* ZMod 24 :=
  idealClassLift (normOnIdeals k) fun _ hI ↦ ray_trivial_norm hI

private theorem normOnRay_ideal (k : ℕ) (I : RayIntegralIdeal k) :
    normOnRay k (rayClass k I) = ((I : Ideal O).absNorm : ZMod 24) :=
  idealClassLift_idealClass _ _ _

private theorem ray_coprime_scalar {k N : ℕ} (hN : N ∣ rayLevel k) {b : ℤ}
    (hb : b.natAbs.Coprime (rayLevel k)) : IsCoprime b (N : ℤ) := by
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hb.coprime_dvd_right hN)

private theorem ray_scalar_norm {k : ℕ} {b : ℤ} (hb : b.natAbs.Coprime (rayLevel k)) :
    (Ideal.absNorm (Ideal.span {(b : O)}) : ZMod 24) = 1 := by
  rw [← Int.cast_natCast, ray_norm_formula, map_intCast]
  change (((b ^ 2 + 6 * (0 : ℤ) ^ 2 : ℤ) : ZMod 24)) = 1
  let u := ZMod.unitOfIsCoprime b (ray_coprime_scalar (dvd_mul_right 24 (etaL k)) hb)
  have hsq : ∀ u : (ZMod 24)ˣ, (u : ZMod 24) ^ 2 = 1 := by decide
  simpa only [u, ZMod.coe_unitOfIsCoprime, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero, Int.cast_pow] using hsq u

private def normOnScalar (k : ℕ) : RayScalarGroup k →* (ZMod 24)ˣ :=
  (QuotientGroup.lift (rayScalars k) (normOnRay k) <|
    rayScalars_le_ker k _ fun b I hb hI ↦ by
      rw [normOnRay_ideal, hI]
      exact ray_scalar_norm hb).toHomUnits

private theorem normOnScalar_ideal (k : ℕ) (I : RayIntegralIdeal k) :
    (normOnScalar k (rayIdealClass k I) : ZMod 24) = ((I : Ideal O).absNorm : ZMod 24) :=
  normOnRay_ideal k I

private abbrev intConj : O ≃+* O :=
  (NumberField.RingOfIntegers.mapAlgEquiv rayConjugation).toRingEquiv

private theorem intConj_involutive (a : O) : intConj (intConj a) = a := by
  apply NumberField.RingOfIntegers.coe_injective
  change star (star (a : RayField)) = a
  exact star_star _

private theorem idealConj_involutive (I : Ideal O) : rayConj (rayConj I) = I := by
  unfold rayConj
  rw [Ideal.map_map]
  have he : intConj.toRingHom.comp intConj.toRingHom = RingHom.id O :=
    RingHom.ext intConj_involutive
  rw [he, Ideal.map_id]

private theorem intConj_span_nat (n : ℕ) :
    rayConj (Ideal.span {(n : O)}) = Ideal.span {(n : O)} := by
  simp [rayConj, Ideal.map_span]

private theorem idealConj_mem (k : ℕ) (I : RayIntegralIdeal k) :
    rayConj I ∈ integralIdealsPrimeTo (rayModulus k) := by
  rw [rayIntegralIdeal_mem_iff, Ideal.isCoprime_iff_sup_eq]
  obtain ⟨hI, hc⟩ := (rayIntegralIdeal_mem_iff k I).mp I.2
  constructor
  · exact (Ideal.map_eq_bot_iff_of_injective intConj.injective).not.mpr hI
  · have h := congrArg rayConj (Ideal.isCoprime_iff_sup_eq.mp hc)
    simp only [rayConj, Ideal.map_sup, Ideal.map_top] at h
    change rayConj I ⊔ rayConj (Ideal.span {(6 : O)}) = ⊤ at h
    have h6 : rayConj (Ideal.span {(6 : O)}) = Ideal.span {(6 : O)} := by
      simpa only [Nat.cast_ofNat] using intConj_span_nat 6
    rwa [h6] at h

private def conjOnIdeals (k : ℕ) : RayIntegralIdeal k →* RayIntegralIdeal k where
  toFun I := ⟨rayConj I, idealConj_mem k I⟩
  map_one' := Subtype.ext (by
    change rayConj (1 : Ideal O) = 1
    rw [Ideal.one_eq_top]
    exact Ideal.map_top _)
  map_mul' x y := Subtype.ext (Ideal.map_mul _ x.val y.val)

private theorem conjOnIdeals_involutive (k : ℕ) (I : RayIntegralIdeal k) :
    conjOnIdeals k (conjOnIdeals k I) = I := Subtype.ext (idealConj_involutive I)

private def conjOnRay (k : ℕ) : RayClassGroup (rayModulus k) →* RayClassGroup (rayModulus k) :=
  idealClassLift ((rayClass k).comp (conjOnIdeals k)) fun I hI ↦ by
    obtain ⟨a, ha, hIa⟩ := ray_trivial_generator hI
    apply (idealClass_eq_one_iff_exists_generator (conjOnIdeals k I)).mpr
    refine ⟨intConj a, ?_, by simp [Inputs.integerRayModulus], ?_⟩
    · have h := Ideal.mem_map_of_mem intConj.toRingHom ha
      change intConj.toRingHom (a - 1) ∈ rayConj (Ideal.span {(rayLevel k : O)}) at h
      rwa [intConj_span_nat, map_sub, map_one] at h
    · change rayConj I = _
      rw [hIa]
      simp [rayConj, Ideal.map_span]

private theorem conjOnRay_ideal (k : ℕ) (I : RayIntegralIdeal k) :
    conjOnRay k (rayClass k I) = rayClass k (conjOnIdeals k I) :=
  idealClassLift_idealClass _ _ _

private def conjOnScalarHom (k : ℕ) : RayScalarGroup k →* RayScalarGroup k :=
  QuotientGroup.lift (rayScalars k) ((rayQuot k).comp (conjOnRay k)) <|
    rayScalars_le_ker k _ fun b I hb hI ↦ by
      change rayQuot k (conjOnRay k (rayClass k I)) = 1
      rw [conjOnRay_ideal]
      apply (QuotientGroup.eq_one_iff _).mpr
      apply Subgroup.subset_closure
      refine ⟨b, conjOnIdeals k I, hb, ?_, rfl⟩
      change rayConj I = _
      rw [hI]
      simp [rayConj, Ideal.map_span]

private theorem conjOnScalarHom_ideal (k : ℕ) (I : RayIntegralIdeal k) :
    conjOnScalarHom k (rayIdealClass k I) = rayIdealClass k (conjOnIdeals k I) :=
  congrArg (rayQuot k) (conjOnRay_ideal k I)

private def conjOnScalar (k : ℕ) : RayScalarGroup k ≃* RayScalarGroup k := by
  have hinv : Function.Involutive (conjOnScalarHom k) := by
    intro c
    obtain ⟨I, rfl⟩ := ray_surj k c
    rw [conjOnScalarHom_ideal, conjOnScalarHom_ideal, conjOnIdeals_involutive]
  exact MulEquiv.ofBijective (conjOnScalarHom k) hinv.bijective

private theorem conjOnScalar_ideal (k : ℕ) (I : RayIntegralIdeal k) :
    conjOnScalar k (rayIdealClass k I) = rayIdealClass k (conjOnIdeals k I) :=
  conjOnScalarHom_ideal k I

private theorem classConj_eq_self (c : ClassGroup O) : ClassGroup.mulEquiv intConj c = c := by
  classical
  have hcard : Nat.card (ClassGroup O) = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact rayClassAndNorms.1
  obtain ⟨x, y, hxy, h⟩ := Nat.card_eq_two_iff.mp hcard
  have hmem (a : ClassGroup O) : a = x ∨ a = y := by
    have : a ∈ ({x, y} : Set (ClassGroup O)) := h.symm ▸ Set.mem_univ a
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  by_cases hc : c = 1
  · rw [hc, map_one]
  have hne : ClassGroup.mulEquiv intConj c ≠ 1 := fun he ↦
    hc ((ClassGroup.mulEquiv intConj).injective (he.trans (map_one _).symm))
  rcases hmem 1 with hx | hy
  · exact ((hmem _).resolve_left fun he ↦ hne (he.trans hx.symm)).trans
      ((hmem c).resolve_left fun he ↦ hc (he.trans hx.symm)).symm
  · exact ((hmem _).resolve_right fun he ↦ hne (he.trans hy.symm)).trans
      ((hmem c).resolve_right fun he ↦ hc (he.trans hy.symm)).symm

private theorem conjOnScalar_ordinary (k : ℕ) (c : RayScalarGroup k) :
    ordinaryOnScalar k (conjOnScalar k c) = ordinaryOnScalar k c := by
  obtain ⟨I, rfl⟩ := ray_surj k c
  rw [conjOnScalar_ideal, ordinaryOnScalar_ideal, ordinaryOnScalar_ideal]
  exact (ClassGroup.mulEquiv_mk0 intConj (nonzeroRayIdeal k I)).symm.trans (classConj_eq_self _)

private theorem conjOnScalar_norm (k : ℕ) (c : RayScalarGroup k) :
    normOnScalar k (conjOnScalar k c) = normOnScalar k c := by
  obtain ⟨I, rfl⟩ := ray_surj k c
  apply Units.ext
  rw [conjOnScalar_ideal, normOnScalar_ideal, normOnScalar_ideal]
  exact congrArg (fun n : ℕ ↦ (n : ZMod 24)) (Ideal.absNorm_map_of_ringEquiv intConj I)

private theorem ray_domain {k : ℕ} (I : RayIntegralIdeal k)
    (h : rayOrdinaryIdealClass k I ≠ 1) : RayCoordinateDomain I := by
  obtain ⟨hI, hc⟩ := (rayIntegralIdeal_mem_iff k I).mp I.2
  exact ⟨hI, hc, fun hp ↦ h ((ordinary_one_iff k I).mpr hp)⟩

private theorem ray_has_generator {I : Ideal O} (h : RayCoordinateDomain I) :
    ∃ n v : ℤ, rayNormGenerator I n v :=
  ((rayClassAndNorms.2.2 I h.1 h.2.1).2 h.2.2).1

private theorem coords_generator (n v : ℤ) :
    rayIntegerCoords (rayNormElement n v) = ⟨2 * n, v⟩ := by
  simp only [rayNormElement, map_add, map_mul, map_ofNat, map_intCast, coords_omega]
  apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

/-- Reduction modulo `4 L_k` retains the first coefficient modulo `2 L_k` after division by two.
A common scalar on the two coordinates cancels in their ratio. Used in `thm:law`. -/
private theorem rayZ_eq_of_scaled_generators {k : ℕ} (hk : 3 ≤ k) {I J : Ideal O}
    (hI : RayCoordinateDomain I) (hJ : RayCoordinateDomain J) {n v n' v' : ℤ}
    (hi : rayNormGenerator I n v) (hj : rayNormGenerator J n' v') (b : ℤ)
    (h : reduceCoords (4 * etaL k) ((b : O) * rayNormElement n v) =
      reduceCoords (4 * etaL k) (rayNormElement n' v')) : rayZ k I = rayZ k J := by
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [reduceCoords_re, reduceCoords_im, map_mul, map_intCast, coords_generator,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, zero_mul, mul_zero, add_zero] at hre him
  have hn : ((b * n : ℤ) : ZMod (2 * etaL k)) = (n' : ZMod (2 * etaL k)) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    apply Int.ModEq.mul_left_cancel' (c := 2) (by decide)
    have h' := (ZMod.intCast_eq_intCast_iff (b * (2 * n)) (2 * n') (4 * etaL k)).mp
      (by simpa only [Int.cast_mul] using hre)
    have hM : ((4 * etaL k : ℕ) : ℤ) = 2 * ((2 * etaL k : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hM, mul_left_comm b] at h'
    exact h'
  have hv : ((b * v : ℤ) : ZMod (2 * etaL k)) = (v' : ZMod (2 * etaL k)) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    have hD : ((2 * etaL k : ℕ) : ℤ) ∣ ((4 * etaL k : ℕ) : ℤ) := by
      exact_mod_cast (show 2 * etaL k ∣ 4 * etaL k from ⟨2, by ring⟩)
    apply Int.ModEq.of_dvd hD
    exact (ZMod.intCast_eq_intCast_iff (b * v) v' _).mp (by simpa only [Int.cast_mul] using him)
  let m := 2 * etaL k
  obtain ⟨hu, hzi, _⟩ := ((rayCoordinateOrbit k hk).1 I hI).2.2.2.2 n v hi
  obtain ⟨hu', hzj, _⟩ := ((rayCoordinateOrbit k hk).1 J hJ).2.2.2.2 n' v' hj
  have hcross : (n : ZMod m) * (v' : ZMod m) = (n' : ZMod m) * (v : ZMod m) := by
    rw [← hn, ← hv, Int.cast_mul, Int.cast_mul]
    ring
  rw [hzi, hzj]
  change (n : ZMod m) * (v : ZMod m)⁻¹ = (n' : ZMod m) * (v' : ZMod m)⁻¹
  calc
    _ = ((n : ZMod m) * (v' : ZMod m)) * ((v : ZMod m)⁻¹ * (v' : ZMod m)⁻¹) := by
      rw [show (n : ZMod m) * (v' : ZMod m) * ((v : ZMod m)⁻¹ * (v' : ZMod m)⁻¹) =
          ((n : ZMod m) * (v : ZMod m)⁻¹) * ((v' : ZMod m) * (v' : ZMod m)⁻¹) by ring,
        ZMod.mul_inv_of_unit _ hu', mul_one]
    _ = ((n' : ZMod m) * (v : ZMod m)) * ((v : ZMod m)⁻¹ * (v' : ZMod m)⁻¹) := by
      rw [hcross]
    _ = _ := by
      rw [show (n' : ZMod m) * (v : ZMod m) * ((v : ZMod m)⁻¹ * (v' : ZMod m)⁻¹) =
          ((n' : ZMod m) * (v' : ZMod m)⁻¹) * ((v : ZMod m) * (v : ZMod m)⁻¹) by ring,
        ZMod.mul_inv_of_unit _ hu, mul_one]

private theorem z_eq_of_rayClass_eq {k : ℕ} (hk : 3 ≤ k) {I J : RayIntegralIdeal k}
    (hIJ : rayClass k I = rayClass k J)
    (hI : RayCoordinateDomain I) (hJ : RayCoordinateDomain J) : rayZ k I = rayZ k J := by
  -- Clear the denominator with a common inverse-class ideal. The two resulting principal
  -- ideals have integral generators congruent to one, so no local division is needed.
  obtain ⟨D, hD⟩ := exists_idealClass_mul_eq_one J
  obtain ⟨α, hα, hαD⟩ := ray_trivial_generator (I := I * D) (by rw [map_mul, hIJ, hD])
  obtain ⟨β, hβ, hβD⟩ := ray_trivial_generator (I := J * D) (by rw [map_mul, hD])
  obtain ⟨n, v, hi⟩ := ray_has_generator hI
  obtain ⟨n', v', hj⟩ := ray_has_generator hJ
  have hSpan : Ideal.span {rayNormElement n v * β} = Ideal.span {rayNormElement n' v' * α} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← hi, ← hj, ← hαD, ← hβD, Submonoid.coe_mul, Submonoid.coe_mul]
    ac_rfl
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hSpan
  let m := 4 * etaL k
  have hm : m ∣ rayLevel k := ⟨6, by dsimp [m]; ring⟩
  have h := congrArg (reduceCoords m) hu
  rw [map_mul, map_mul, map_mul, reduceCoords_one hm hα, reduceCoords_one hm hβ,
    mul_one, mul_one] at h
  have hunit (b : ℤ) (hb : (u : O) = (b : O)) : rayZ k I = rayZ k J := by
    apply rayZ_eq_of_scaled_generators hk hI hJ hi hj b
    rw [mul_comm (b : O), map_mul, ← hb]
    exact h
  rcases (rayIntegralModel.2.2.2.2.2.2 (u : O)).mp u.isUnit with hu' | hu'
  · exact hunit 1 (by simpa only [Int.cast_one])
  · exact hunit (-1) (by simpa only [Int.cast_neg, Int.cast_one])

private theorem z_eq_of_scalar_mul {k : ℕ} (hk : 3 ≤ k) {I S : RayIntegralIdeal k} {b : ℤ}
    (hS : (S : Ideal O) = Ideal.span {(b : O)})
    (hI : RayCoordinateDomain I) (hSI : RayCoordinateDomain (↑(S * I))) :
    rayZ k I = rayZ k (↑(S * I)) := by
  obtain ⟨n, v, hi⟩ := ray_has_generator hI
  have hscale : (b : O) * rayNormElement n v = rayNormElement (b * n) (b * v) := by
    simp only [rayNormElement, Int.cast_mul]
    ring
  have hSIgen : rayNormGenerator (↑(S * I)) (b * n) (b * v) := by
    rw [rayNormGenerator, ← hscale, ← Ideal.span_singleton_mul_span_singleton, ← hi, ← hS,
      Submonoid.coe_mul]
    ac_rfl
  exact rayZ_eq_of_scaled_generators hk hI hSI hi hSIgen b (congrArg _ hscale)

private def coordOnRay (k : ℕ) (c : RayClassGroup (rayModulus k)) : ZMod (2 * etaL k) := by
  classical
  exact if ordinaryOnRay k c = 1 then 0 else
    rayZ k (Classical.choose (idealClass_surjective (rayModulus k) c) : RayIntegralIdeal k)

open Classical in
private theorem coordOnRay_ideal {k : ℕ} (hk : 3 ≤ k) (I : RayIntegralIdeal k) :
    coordOnRay k (rayClass k I) = if rayOrdinaryIdealClass k I = 1 then 0 else rayZ k I := by
  classical
  unfold coordOnRay
  rw [ordinaryOnRay_ideal]
  split_ifs with hI
  · rfl
  let J := Classical.choose (idealClass_surjective (rayModulus k) (rayClass k I))
  have hJ : rayClass k J = rayClass k I := Classical.choose_spec
    (idealClass_surjective (rayModulus k) (rayClass k I))
  have hOrd : rayOrdinaryIdealClass k J = rayOrdinaryIdealClass k I := by
    rw [← ordinaryOnRay_ideal, ← ordinaryOnRay_ideal, hJ]
  exact z_eq_of_rayClass_eq hk hJ (ray_domain J (hOrd.trans_ne hI)) (ray_domain I hI)

private theorem rayScalars_stabilize_coord (k : ℕ) (hk : 3 ≤ k) :
    rayScalars k ≤ translationStabilizer (coordOnRay k) := by
  apply Subgroup.closure_le _ |>.mpr
  rintro _ ⟨b, S, _, hS, rfl⟩
  change ∀ c, coordOnRay k (rayClass k S * c) = coordOnRay k c
  intro c
  obtain ⟨I, rfl⟩ := idealClass_surjective (rayModulus k) c
  have hS' : rayOrdinaryIdealClass k S = 1 := (ordinary_one_iff k S).mpr ⟨⟨_, hS⟩⟩
  have hOrd : rayOrdinaryIdealClass k (S * I) = rayOrdinaryIdealClass k I := by
    change ordinaryOnIdeals k (S * I) = ordinaryOnIdeals k I
    rw [map_mul, show ordinaryOnIdeals k S = 1 from hS', one_mul]
  rw [← map_mul, coordOnRay_ideal hk, coordOnRay_ideal hk, hOrd]
  split_ifs with hI
  · rfl
  exact (z_eq_of_scalar_mul hk hS (ray_domain I hI)
    (ray_domain (S * I) (hOrd.trans_ne hI))).symm

private def coordOnScalar (k : ℕ) (hk : 3 ≤ k) : RayScalarGroup k → ZMod (2 * etaL k) :=
  Quotient.lift (coordOnRay k) fun x y h ↦ by
    have hmem := rayScalars_stabilize_coord k hk (QuotientGroup.leftRel_apply.mp h)
    have he : x⁻¹ * y * x = y := by rw [mul_comm _ x, mul_inv_cancel_left]
    simpa only [he] using (mem_translationStabilizer.mp hmem x).symm

private theorem coordOnScalar_ideal {k : ℕ} (hk : 3 ≤ k) (I : RayIntegralIdeal k)
    (hI : ordinaryOnScalar k (rayIdealClass k I) ≠ 1) :
    coordOnScalar k hk (rayIdealClass k I) = rayZ k I := by
  change coordOnRay k (rayClass k I) = rayZ k I
  rw [coordOnRay_ideal hk, ite_eq_right ((ordinaryOnScalar_ideal k I).symm.trans_ne hI)]

/-- Every scalar ray class has an integral representative prime to six. Ordinary class and norm
descend as homomorphisms, the coordinate descends on the nonprincipal classes, and quadratic
conjugation preserves the first two invariants and negates the coordinate. Used in `thm:law`. -/
@[blueprint "lem_ray_scalar_descent"]
theorem rayScalarDescent (k : ℕ) (hk : 3 ≤ k) :
    ∃ (ordinaryClass : RayScalarGroup k →* ClassGroup (𝓞 RayField))
      (norm : RayScalarGroup k →* (ZMod 24)ˣ)
      (z : {c : RayScalarGroup k // ordinaryClass c ≠ 1} → ZMod (2 * etaL k))
      (conj : RayScalarGroup k ≃* RayScalarGroup k),
      Function.Surjective (rayIdealClass k) ∧
      (∀ I : RayIntegralIdeal k, ordinaryClass (rayIdealClass k I) = rayOrdinaryIdealClass k I ∧
        (norm (rayIdealClass k I) : ZMod 24) = ((I : Ideal (𝓞 RayField)).absNorm : ZMod 24)) ∧
      (∀ (I : RayIntegralIdeal k) (h : ordinaryClass (rayIdealClass k I) ≠ 1),
        z ⟨rayIdealClass k I, h⟩ = rayZ k I) ∧
      IsRayConjugation k conj ∧
      ∃ hc : ∀ c, ordinaryClass (conj c) = ordinaryClass c,
        (∀ c, norm (conj c) = norm c) ∧
          ∀ c : {c : RayScalarGroup k // ordinaryClass c ≠ 1},
            z ⟨conj c, (hc c).trans_ne c.property⟩ = -z c := by
  refine ⟨ordinaryOnScalar k, normOnScalar k, fun c ↦ coordOnScalar k hk c,
    conjOnScalar k, ray_surj k, fun I ↦ ⟨ordinaryOnScalar_ideal k I, normOnScalar_ideal k I⟩,
    coordOnScalar_ideal hk, fun I ↦ ⟨conjOnIdeals k I, rfl, (conjOnScalar_ideal k I).symm⟩,
    conjOnScalar_ordinary k, conjOnScalar_norm k, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨I, rfl⟩ := ray_surj k c
  change coordOnScalar k hk (conjOnScalar k (rayIdealClass k I)) =
    -coordOnScalar k hk (rayIdealClass k I)
  rw [conjOnScalar_ideal, coordOnScalar_ideal hk, coordOnScalar_ideal hk I hc]
  · exact ((rayCoordinateOrbit k hk).1 I
      (ray_domain I ((ordinaryOnScalar_ideal k I).symm.trans_ne hc))).1
  · rw [← conjOnScalar_ideal, conjOnScalar_ordinary]
    exact hc

end PartitionParityEtaPowers.Trace
