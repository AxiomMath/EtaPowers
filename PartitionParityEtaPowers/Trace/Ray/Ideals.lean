/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Span
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Order.Atoms
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.LegendreSymbol
import PartitionParityEtaPowers.Trace.Ray.IntegralModel

/-!
# Prime ideals in the quadratic ray field

The primes at two and three, the two primes at seven, and the splitting criterion.
-/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- The ideal `(p, ω)`; for `p = 2, 3` it is the unique prime above `p`. Used in `thm:law`. -/
@[blueprint "def_ray_p_ideal"]
def rayP (p : ℕ) : Ideal (𝓞 RayField) :=
  Ideal.span {(p : 𝓞 RayField), integralOmega}

/-- The ideal `(1 + εω)`; the two signs give the primes above seven. Used in `eq:ideal`. -/
@[blueprint "def_ray_q_ideal"]
def rayQ (ε : ℤ) : Ideal (𝓞 RayField) :=
  Ideal.span {1 + (ε : 𝓞 RayField) * integralOmega}

/-- Conjugation on the quadratic field, sending `ω` to `-ω`. Used in `thm:law`. -/
def rayConjugation : RayField ≃ₐ[ℚ] RayField := QuadraticAlgebra.starAlgEquiv

/-- The image of an ideal under quadratic conjugation. Used in `thm:law`. -/
def rayConj (I : Ideal (𝓞 RayField)) : Ideal (𝓞 RayField) :=
  I.map (NumberField.RingOfIntegers.mapAlgEquiv rayConjugation).toRingEquiv.toRingHom

/-- A prime ideal above the integer prime `(p)`. Used in `thm:law`. -/
def rayIsPrimeAbove (p : ℕ) (I : Ideal (𝓞 RayField)) : Prop :=
  I.IsPrime ∧ I.LiesOver (Ideal.span {(p : ℤ)})

local notation "𝒪" => 𝓞 RayField
local notation "ω₀" => integralOmega

/-- The ring of integers of `ℚ(√-6)` is infinite by the inclusion of `ℤ`. Used in `thm:law`. -/
local instance : Infinite 𝒪 := Infinite.of_injective (Int.cast : ℤ → 𝒪) Int.cast_injective

private theorem ray_omega_mul : ω₀ * ω₀ = (-6 : 𝒪) := by
  apply NumberField.RingOfIntegers.ext
  change (QuadraticAlgebra.omega : RayField) * QuadraticAlgebra.omega = (-6 : RayField)
  ext <;> norm_num [QuadraticAlgebra.omega_mul_omega_eq_mk]

private def rayPair (a b : ℤ) : 𝒪 := (a : 𝒪) + (b : 𝒪) * ω₀

private noncomputable def integralLift : QuadraticAlgebra ℤ (-6) 0 →ₐ[ℤ] 𝒪 :=
  QuadraticAlgebra.lift ⟨ω₀, by simpa [Algebra.smul_def] using ray_omega_mul⟩

private theorem integralLift_pair (a b : ℤ) : integralLift ⟨a, b⟩ = rayPair a b := by
  rw [integralLift, QuadraticAlgebra.lift_apply_apply]
  simp [Algebra.smul_def, rayPair]

private theorem integralLift_bijective : Function.Bijective integralLift := by
  obtain ⟨b, hb₀, hb₁⟩ := rayIntegralModel.2.2.2.1
  have hrepr (v : Fin 2 → ℤ) : b.equivFun.symm v = rayPair (v 0) (v 1) := by
    simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, hb₀, hb₁, Algebra.smul_def, rayPair]
  constructor
  · intro ⟨a, c⟩ ⟨a', c'⟩ h
    rw [integralLift_pair, integralLift_pair] at h
    have hv : (![a, c] : Fin 2 → ℤ) = ![a', c'] :=
      b.equivFun.symm.injective (by
        simpa only [hrepr, Matrix.cons_val_zero, Matrix.cons_val_one] using h)
    exact QuadraticAlgebra.ext (congrFun hv 0) (congrFun hv 1)
  · intro x
    refine ⟨⟨b.equivFun x 0, b.equivFun x 1⟩, ?_⟩
    rw [integralLift_pair, ← hrepr, LinearEquiv.symm_apply_apply]

private noncomputable def rayRingModel : QuadraticAlgebra ℤ (-6) 0 ≃ₐ[ℤ] 𝒪 :=
  AlgEquiv.ofBijective integralLift integralLift_bijective

private theorem rayRingModel_pair (a b : ℤ) : rayRingModel ⟨a, b⟩ = rayPair a b :=
  integralLift_pair a b

private theorem exists_rayPair (x : 𝒪) : ∃ a b : ℤ, x = rayPair a b := by
  obtain ⟨⟨a, b⟩, h⟩ := rayRingModel.surjective x
  exact ⟨a, b, h.symm.trans (rayRingModel_pair a b)⟩

/-- A homomorphism out of `𝒪` obtained by sending `ω` to a specified square root of `-6`. Used in
`thm:law`. -/
private noncomputable def rayLift {S : Type*} [Ring S] (r : S) (hr : r * r = -6) : 𝒪 →+* S :=
  ((QuadraticAlgebra.lift ⟨r, by simpa [Algebra.smul_def] using hr⟩ :
    QuadraticAlgebra ℤ (-6) 0 →ₐ[ℤ] S).toRingHom).comp rayRingModel.symm.toRingEquiv.toRingHom

private theorem rayLift_pair {S : Type*} [Ring S] (r : S) (hr : r * r = -6) (a b : ℤ) :
    rayLift r hr (rayPair a b) = (a : S) + (b : S) * r := by
  rw [← rayRingModel_pair, rayLift, RingHom.comp_apply]
  change (QuadraticAlgebra.lift _ : QuadraticAlgebra ℤ (-6) 0 →ₐ[ℤ] S)
      (rayRingModel.symm (rayRingModel ⟨a, b⟩)) = _
  rw [AlgEquiv.symm_apply_apply, QuadraticAlgebra.lift_apply_apply]
  simp [Algebra.smul_def]

private abbrev RayMod (p : ℕ) := QuadraticAlgebra (ZMod p) (-6) 0

private theorem rayMod_omega_mul (p : ℕ) :
    (QuadraticAlgebra.omega : RayMod p) * QuadraticAlgebra.omega = -6 := by
  ext <;> simp [QuadraticAlgebra.omega_mul_omega_eq_mk]

private noncomputable def rayReduce (p : ℕ) : 𝒪 →+* RayMod p :=
  rayLift QuadraticAlgebra.omega (rayMod_omega_mul p)

private theorem rayReduce_pair (p : ℕ) (a b : ℤ) :
    rayReduce p (rayPair a b) = ⟨(a : ZMod p), (b : ZMod p)⟩ := by
  rw [rayReduce, rayLift_pair]
  ext <;> simp

private theorem rayReduce_surjective (p : ℕ) : Function.Surjective (rayReduce p) := by
  intro ⟨a, b⟩
  obtain ⟨u, hu⟩ := ZMod.intCast_rightInverse.surjective a
  obtain ⟨v, hv⟩ := ZMod.intCast_rightInverse.surjective b
  exact ⟨rayPair u v, by rw [rayReduce_pair, hu, hv]⟩

private theorem rayReduce_ker (p : ℕ) : RingHom.ker (rayReduce p) = Ideal.span {(p : 𝒪)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, b, rfl⟩ := exists_rayPair x
    have h := RingHom.mem_ker.mp hx
    rw [rayReduce_pair] at h
    have ha : (a : ZMod p) = 0 := congrArg QuadraticAlgebra.re h
    have hb : (b : ZMod p) = 0 := congrArg QuadraticAlgebra.im h
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 ha
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 hb
    exact Ideal.mem_span_singleton.mpr ⟨rayPair u v,
      by simp [rayPair, hu, hv, mul_add, mul_assoc]⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    apply RingHom.mem_ker.mpr
    rw [map_natCast]
    ext <;> simp

private theorem primeAbove_of_mem {p : ℕ} [Fact p.Prime] {I : Ideal 𝒪}
    (hI : I.IsPrime) (hp : (p : 𝒪) ∈ I) : rayIsPrimeAbove p I := by
  let : I.IsPrime := hI
  have hle : Ideal.span {(p : ℤ)} ≤ I.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem]
    change algebraMap ℤ 𝒪 (p : ℤ) ∈ I
    simpa using hp
  have hproper : I.under ℤ ≠ ⊤ := (Ideal.IsPrime.comap (algebraMap ℤ 𝒪)).ne_top
  exact ⟨hI, ⟨((Int.ideal_span_isMaximal_of_prime p).out.le_iff_eq hproper |>.mp hle).symm⟩⟩

private theorem natCast_mem_of_primeAbove {p : ℕ} {I : Ideal 𝒪}
    (hI : rayIsPrimeAbove p I) : (p : 𝒪) ∈ I := by
  let : I.LiesOver (Ideal.span {(p : ℤ)}) := hI.2
  simpa using (Ideal.mem_of_liesOver (P := I) (p := Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton (p : ℤ)))

private noncomputable def rayEval {p : ℕ} (r : ZMod p) (hr : r * r = -6) : 𝒪 →+* ZMod p :=
  rayLift r hr

private theorem rayEval_pair {p : ℕ} (r : ZMod p) (hr : r * r = -6) (a b : ℤ) :
    rayEval r hr (rayPair a b) = (a : ZMod p) + (b : ZMod p) * r :=
  rayLift_pair r hr a b

private theorem rayEval_surjective {p : ℕ} (r : ZMod p) (hr : r * r = -6) :
    Function.Surjective (rayEval r hr) := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_rightInverse.surjective x
  exact ⟨(a : 𝒪), by simpa only [map_intCast] using ha⟩

private theorem rayEval_primeAbove {p : ℕ} [Fact p.Prime] (r : ZMod p) (hr : r * r = -6) :
    rayIsPrimeAbove p (RingHom.ker (rayEval r hr)) :=
  primeAbove_of_mem (RingHom.ker_isPrime (rayEval r hr)) (RingHom.mem_ker.mpr (by simp))

private theorem rayEval_absNorm {p : ℕ} (r : ZMod p) (hr : r * r = -6) :
    (RingHom.ker (rayEval r hr)).absNorm = p := by
  rw [Ideal.absNorm_eq_natCard, Nat.card_congr
    ((rayEval r hr).quotientKerEquivOfSurjective (rayEval_surjective r hr)).toEquiv, Nat.card_zmod]

private theorem ray_inert {p : ℕ} [Fact p.Prime] (h : ¬ IsSquare (-6 : ZMod p)) :
    rayIsPrimeAbove p (Ideal.span {(p : 𝒪)}) ∧ (Ideal.span {(p : 𝒪)}).absNorm = p ^ 2 := by
  let : Fact (∀ r : ZMod p, r ^ 2 ≠ -6 + 0 * r) := ⟨fun r hr ↦ h ⟨r, by
    simpa only [pow_two, zero_mul, add_zero] using hr.symm⟩⟩
  let : Field (RayMod p) := inferInstanceAs (Field (QuadraticAlgebra (ZMod p) (-6) 0))
  have hpr : (RingHom.ker (rayReduce p)).IsPrime := RingHom.ker_isPrime (rayReduce p)
  rw [rayReduce_ker] at hpr
  refine ⟨primeAbove_of_mem hpr (Ideal.mem_span_singleton_self _), ?_⟩
  rw [← rayReduce_ker, Ideal.absNorm_eq_natCard,
    Nat.card_congr ((rayReduce p).quotientKerEquivOfSurjective (rayReduce_surjective p)).toEquiv,
    Nat.card_congr (QuadraticAlgebra.equivProd (-6 : ZMod p) 0), Nat.card_prod, Nat.card_zmod,
    pow_two]

private theorem rayEval_ker_zero {p : ℕ} (h : (0 : ZMod p) * 0 = -6) :
    RingHom.ker (rayEval 0 h) = rayP p := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, b, rfl⟩ := exists_rayPair x
    have ha := RingHom.mem_ker.mp hx
    rw [rayEval_pair, mul_zero, add_zero] at ha
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    apply (rayP p).add_mem
    · rw [hu, Int.cast_mul, Int.cast_natCast]
      exact (rayP p).mul_mem_right _ (Ideal.subset_span (by simp))
    · exact (rayP p).mul_mem_left _ (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact RingHom.mem_ker.mpr (by simp)
    · apply RingHom.mem_ker.mpr
      simpa [rayPair] using rayEval_pair 0 h 0 1

private theorem rayP_square {p : ℕ} (hp : p = 2 ∨ p = 3) :
    rayP p ^ 2 = Ideal.span {(p : 𝒪)} := by
  rw [pow_two, rayP, Ideal.span_pair_mul_span_pair, ray_omega_mul]
  let I : Ideal 𝒪 := Ideal.span {(p : 𝒪)}
  let J : Ideal 𝒪 := Ideal.span {(p : 𝒪) * p, (p : 𝒪) * ω₀, ω₀ * p, -6}
  change J = I
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hm : (p : 𝒪) ∈ I := Ideal.mem_span_singleton_self _
    rcases hx with rfl | rfl | rfl | rfl
    · exact I.mul_mem_left _ hm
    · exact I.mul_mem_right _ hm
    · exact I.mul_mem_left _ hm
    · apply Ideal.mem_span_singleton.mpr
      rcases hp with rfl | rfl
      · exact ⟨-3, by norm_num⟩
      · exact ⟨-2, by norm_num⟩
  · change Ideal.span {(p : 𝒪)} ≤ J
    rw [Ideal.span_singleton_le_iff_mem]
    have hm : (p : 𝒪) * p ∈ J := Ideal.subset_span (by simp)
    have h6 : (-6 : 𝒪) ∈ J := Ideal.subset_span (by simp)
    rcases hp with rfl | rfl
    · have h := J.neg_mem (J.add_mem hm h6)
      norm_num at h ⊢
      exact h
    · have h := J.add_mem hm h6
      norm_num at h ⊢
      exact h

private theorem rayP_two_mul_three : rayP 2 * rayP 3 = Ideal.span {ω₀} := by
  rw [rayP, rayP, Ideal.span_pair_mul_span_pair]
  let I : Ideal 𝒪 := Ideal.span {ω₀}
  let J : Ideal 𝒪 := Ideal.span {(2 : 𝒪) * 3, 2 * ω₀, ω₀ * 3, ω₀ * ω₀}
  change J = I
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hm : ω₀ ∈ I := Ideal.mem_span_singleton_self _
    rcases hx with rfl | rfl | rfl | rfl
    · have h := I.neg_mem (I.mul_mem_left ω₀ hm)
      rw [ray_omega_mul] at h
      norm_num at h ⊢
      exact h
    · exact I.mul_mem_left _ hm
    · exact I.mul_mem_right _ hm
    · exact I.mul_mem_left _ hm
  · change Ideal.span {ω₀} ≤ J
    rw [Ideal.span_singleton_le_iff_mem]
    have h₂ : (2 : 𝒪) * ω₀ ∈ J := Ideal.subset_span (by simp)
    have h₃ : ω₀ * (3 : 𝒪) ∈ J := Ideal.subset_span (by simp)
    have h := J.sub_mem h₃ h₂
    rwa [mul_comm ω₀, ← sub_mul, show (3 : 𝒪) - 2 = 1 by norm_num, one_mul] at h

private theorem ray_ramified {p : ℕ} (hp : p = 2 ∨ p = 3) :
    rayIsPrimeAbove p (rayP p) ∧ (rayP p).absNorm = p ∧
      rayP p ^ 2 = Ideal.span {(p : 𝒪)} ∧
      ∀ I : Ideal 𝒪, rayIsPrimeAbove p I → I = rayP p := by
  let : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  have hz : (0 : ZMod p) * 0 = -6 := by rcases hp with rfl | rfl <;> decide
  have hker := rayEval_ker_zero hz
  have hmax := RingHom.ker_isMaximal_of_surjective (rayEval 0 hz) (rayEval_surjective 0 hz)
  rw [hker] at hmax
  refine ⟨hker ▸ rayEval_primeAbove 0 hz, hker ▸ rayEval_absNorm 0 hz, rayP_square hp, ?_⟩
  intro I hI
  have hm := natCast_mem_of_primeAbove hI
  have hω : ω₀ ∈ I := by
    apply (hI.1.pow_mem_iff_mem 2 (by decide)).mp
    rw [pow_two, ray_omega_mul]
    rcases hp with rfl | rfl
    · have hg := I.mul_mem_left (-3) hm
      norm_num at hg ⊢
      exact hg
    · have hg := I.mul_mem_left (-2) hm
      norm_num at hg ⊢
      exact hg
  refine (hmax.out.le_iff_eq hI.1.ne_top).mp (Ideal.span_le.mpr ?_)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> assumption

private def rayIntConj : 𝒪 ≃+* 𝒪 :=
  (NumberField.RingOfIntegers.mapAlgEquiv rayConjugation).toRingEquiv

private theorem rayIntConj_omega : rayIntConj ω₀ = -ω₀ := by
  apply NumberField.RingOfIntegers.ext
  change rayConjugation QuadraticAlgebra.omega = -(QuadraticAlgebra.omega : RayField)
  ext <;> simp [rayConjugation, QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.re_star]

private theorem rayEval_conj {p : ℕ} (r : ZMod p) (hr : r * r = -6) (hs : -r * -r = -6) :
    rayConj (RingHom.ker (rayEval r hr)) = RingHom.ker (rayEval (-r) hs) := by
  have he (x : 𝒪) : rayEval (-r) hs (rayIntConj x) = rayEval r hr x := by
    obtain ⟨a, b, rfl⟩ := exists_rayPair x
    have hp : rayIntConj (rayPair a b) = rayPair a (-b) := by
      simp [rayPair, rayIntConj_omega, mul_neg, neg_mul]
    rw [hp, rayEval_pair, rayEval_pair, Int.cast_neg, neg_mul_neg]
  ext y
  change y ∈ Ideal.map rayIntConj.toRingHom _ ↔ _
  rw [Ideal.mem_map_iff_of_surjective (f := rayIntConj.toRingHom) rayIntConj.surjective,
    RingHom.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (he x).trans (RingHom.mem_ker.mp hx)
  · intro hy
    obtain ⟨x, rfl⟩ := rayIntConj.surjective y
    exact ⟨x, RingHom.mem_ker.mpr ((he x).symm.trans hy), rfl⟩

private theorem rayEval_ker_ne {p : ℕ} (r s : ZMod p) (hr : r * r = -6) (hs : s * s = -6)
    (hne : r ≠ s) : RingHom.ker (rayEval r hr) ≠ RingHom.ker (rayEval s hs) := by
  obtain ⟨a, ha⟩ := ZMod.intCast_rightInverse.surjective r
  have hmem : rayPair (-a) 1 ∈ RingHom.ker (rayEval r hr) := RingHom.mem_ker.mpr (by
    rw [rayEval_pair, Int.cast_neg, ha, Int.cast_one, one_mul, neg_add_cancel])
  intro he
  rw [he, RingHom.mem_ker, rayEval_pair, Int.cast_neg, ha, Int.cast_one, one_mul] at hmem
  exact hne (neg_add_eq_zero.mp hmem)

/-- Evaluation at distinct roots gives comaximal kernels whose intersection is the reduction
kernel. Used in `thm:law`. -/
private theorem rayEval_ker_mul {p : ℕ} [Fact p.Prime] (r s : ZMod p)
    (hr : r * r = -6) (hs : s * s = -6) (hne : r ≠ s) :
    RingHom.ker (rayEval r hr) * RingHom.ker (rayEval s hs) = Ideal.span {(p : 𝒪)} := by
  let : (RingHom.ker (rayEval r hr)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (rayEval r hr) (rayEval_surjective r hr)
  let : (RingHom.ker (rayEval s hs)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (rayEval s hs) (rayEval_surjective s hs)
  rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal (rayEval_ker_ne r s hr hs hne))]
  apply le_antisymm
  · intro x hx
    obtain ⟨a, b, rfl⟩ := exists_rayPair x
    obtain ⟨h₁, h₂⟩ := Ideal.mem_inf.mp hx
    rw [RingHom.mem_ker, rayEval_pair] at h₁ h₂
    have hm : (b : ZMod p) * (r - s) = 0 := by linear_combination h₁ - h₂
    have hb : (b : ZMod p) = 0 := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne)
    have ha : (a : ZMod p) = 0 := by simpa only [hb, zero_mul, add_zero] using h₁
    rw [← rayReduce_ker, RingHom.mem_ker, rayReduce_pair, ha, hb]
    rfl
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_inf]
    exact ⟨RingHom.mem_ker.mpr (by simp), RingHom.mem_ker.mpr (by simp)⟩

private theorem zmod_natCast_ne_zero_of_lt {p a : ℕ} (ha : 0 < a) (hp : a < p) :
    (a : ZMod p) ≠ 0 := fun h ↦ hp.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp h))

private theorem ray_split {p : ℕ} [Fact p.Prime] (hp : 3 < p) (h : IsSquare (-6 : ZMod p)) :
    ∃ I : Ideal 𝒪, rayIsPrimeAbove p I ∧ rayIsPrimeAbove p (rayConj I) ∧ I ≠ rayConj I ∧
      I.absNorm = p ∧ (rayConj I).absNorm = p ∧ I * rayConj I = Ideal.span {(p : 𝒪)} := by
  obtain ⟨r, hr⟩ := h
  have hs : -r * -r = -6 := (neg_mul_neg r r).trans hr.symm
  have htwo : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by decide) (by omega)
  have hthree : (3 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 3) (by decide) hp
  have hsix : (-6 : ZMod p) ≠ 0 := by
    rw [show (-6 : ZMod p) = -(2 * 3) by norm_num, neg_ne_zero]
    exact mul_ne_zero htwo hthree
  have hrne : r ≠ 0 := by
    rintro rfl
    exact hsix (by simpa only [zero_mul] using hr)
  have hne : r ≠ -r := fun he ↦ (mul_ne_zero htwo hrne) (by linear_combination he)
  refine ⟨RingHom.ker (rayEval r hr.symm), ?_⟩
  rw [rayEval_conj r hr.symm hs]
  exact ⟨rayEval_primeAbove r hr.symm, rayEval_primeAbove (-r) hs,
    rayEval_ker_ne r (-r) hr.symm hs hne, rayEval_absNorm r hr.symm,
    rayEval_absNorm (-r) hs, rayEval_ker_mul r (-r) hr.symm hs hne⟩

private theorem isSquare_neg_six_of_mod (p : ℕ) (hp : p.Prime) (h : p % 24 = 11) :
    IsSquare (-6 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h₂ : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr
    (Or.inr (by omega))
  have hleg : legendreSym 3 p = -1 := by
    rw [legendreSym.mod, show (p : ℤ) % ((3 : ℕ) : ℤ) = 2 by omega]
    norm_num
  have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3)
    (by omega) (by decide)
  have h₃ : IsSquare (3 : ZMod p) := by
    rw [hleg, Nat.cast_ofNat] at hrec
    have hthree : legendreSym p 3 = 1 := neg_injective hrec.symm
    have hne : ((3 : ℤ) : ZMod p) ≠ 0 := by
      simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
        zmod_natCast_ne_zero_of_lt (a := 3) (by decide) (by omega : 3 < p)
    simpa only [Int.cast_ofNat] using (legendreSym.eq_one_iff p hne).mp hthree
  simpa only [show (-6 : ZMod p) = -2 * 3 by norm_num] using h₂.mul h₃

private theorem rayQ_absNorm (e : ℤ) (he : e = 1 ∨ e = -1) : (rayQ e).absNorm = 7 := by
  have hn : ((rayQ e).absNorm : ℤ) = 1 ^ 2 + 6 * e ^ 2 := by
    simpa only [rayQ, Int.cast_one] using rayIntegralModel.2.2.2.2.2.1 1 e (Or.inl one_ne_zero)
  rw [show (1 : ℤ) ^ 2 + 6 * e ^ 2 = 7 by rcases he with rfl | rfl <;> norm_num] at hn
  exact_mod_cast hn

private theorem rayQ_eq_ker (e : ℤ) (he : e = 1 ∨ e = -1) (r : ZMod 7) (hr : r * r = -6)
    (hroot : (1 : ZMod 7) + (e : ZMod 7) * r = 0) : rayQ e = RingHom.ker (rayEval r hr) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn := rayQ_absNorm e he
  have hpr : (rayQ e).IsPrime := by
    apply Ideal.isPrime_of_irreducible_absNorm
    rw [hn]
    exact (Nat.irreducible_iff_nat_prime 7).mpr (by decide)
  have hne : rayQ e ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (by rw [hn]; decide)
  have hmax := hpr.isMaximal hne
  have hle : rayQ e ≤ RingHom.ker (rayEval r hr) := by
    rw [rayQ, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simpa [rayPair, rayEval_pair, hroot] using rayEval_pair r hr 1 e
  have hproper :=
    (RingHom.ker_isMaximal_of_surjective (rayEval r hr) (rayEval_surjective r hr)).ne_top
  exact ((hmax.out.le_iff_eq hproper).mp hle).symm

private theorem ray_split_seven :
    rayIsPrimeAbove 7 (rayQ 1) ∧ rayIsPrimeAbove 7 (rayQ (-1)) ∧
    rayQ 1 ≠ rayQ (-1) ∧ rayConj (rayQ 1) = rayQ (-1) ∧
    (rayQ 1).absNorm = 7 ∧ (rayQ (-1)).absNorm = 7 ∧
    rayQ 1 * rayQ (-1) = Ideal.span {(7 : 𝒪)} := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm : (-1 : ZMod 7) * -1 = -6 := by decide
  have hp : (1 : ZMod 7) * 1 = -6 := by decide
  have hQ₁ := rayQ_eq_ker 1 (Or.inl rfl) (-1) hm (by decide)
  have hQ₂ := rayQ_eq_ker (-1) (Or.inr rfl) 1 hp (by decide)
  have hc : rayConj (RingHom.ker (rayEval (-1 : ZMod 7) hm)) = RingHom.ker (rayEval 1 hp) := by
    simpa only [neg_neg] using rayEval_conj (-1 : ZMod 7) hm (by decide)
  rw [hQ₁, hQ₂]
  exact ⟨rayEval_primeAbove (-1) hm, rayEval_primeAbove 1 hp,
    rayEval_ker_ne (-1) 1 hm hp (by decide), hc, rayEval_absNorm (-1) hm,
    rayEval_absNorm 1 hp, rayEval_ker_mul (-1) 1 hm hp (by decide)⟩

/-- The ramified, split, and inert factorizations of rational primes in `RayField`. Used in
`thm:law`. -/
@[blueprint "lem_ray_quadratic_prime_factorization"]
theorem rayPrimeFactorization :
    (∀ p : ℕ, p = 2 ∨ p = 3 → rayIsPrimeAbove p (rayP p) ∧ (rayP p).absNorm = p ∧
      rayP p ^ 2 = Ideal.span {(p : 𝓞 RayField)} ∧
      ∀ I : Ideal (𝓞 RayField), rayIsPrimeAbove p I → I = rayP p) ∧
    rayP 2 * rayP 3 = Ideal.span {integralOmega} ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      (IsSquare (-6 : ZMod p) → ∃ I : Ideal (𝓞 RayField),
        rayIsPrimeAbove p I ∧ rayIsPrimeAbove p (rayConj I) ∧ I ≠ rayConj I ∧
        I.absNorm = p ∧ (rayConj I).absNorm = p ∧
        I * rayConj I = Ideal.span {(p : 𝓞 RayField)}) ∧
      (¬ IsSquare (-6 : ZMod p) →
        rayIsPrimeAbove p (Ideal.span {(p : 𝓞 RayField)}) ∧
        (Ideal.span {(p : 𝓞 RayField)}).absNorm = p ^ 2)) ∧
    (∀ p : ℕ, p.Prime → p % 24 = 11 → IsSquare (-6 : ZMod p)) ∧
    (rayIsPrimeAbove 7 (rayQ 1) ∧ rayIsPrimeAbove 7 (rayQ (-1)) ∧
      rayQ 1 ≠ rayQ (-1) ∧ rayConj (rayQ 1) = rayQ (-1) ∧
      (rayQ 1).absNorm = 7 ∧ (rayQ (-1)).absNorm = 7 ∧
      rayQ 1 * rayQ (-1) = Ideal.span {(7 : 𝓞 RayField)}) := by
  refine ⟨fun _ hp ↦ ray_ramified hp, rayP_two_mul_three, ?_,
    isSquare_neg_six_of_mod, ray_split_seven⟩
  intro p hp hp₃
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨ray_split hp₃, ray_inert⟩

end PartitionParityEtaPowers.Trace
