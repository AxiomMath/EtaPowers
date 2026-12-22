/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Function.Iterate
public import PartitionParityEtaPowers.Trace.Ray.Coordinate
public import PartitionParityEtaPowers.Trace.Ray.Step
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Trace.Ray.Ideals
import PartitionParityEtaPowers.Trace.Ray.IntegralModel
import PartitionParityEtaPowers.Trace.Ray.QuadraticField
import PartitionParityEtaPowers.Trace.Ray.Representations

/-!
# The dyadic orbit in the quadratic ray law

Well-definedness, ideal multiplication, and the cycle parametrizing the even residues.
-/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

private abbrev Residue (k : ℕ) := ZMod (2 * etaL k)

private lemma length_pos (k : ℕ) : 0 < etaL k := pow_pos (by decide) _

/-- The even-orbit length parameter `L_k = 2 ^ (k - 1)` is nonzero. Used in `thm:law`. -/
local instance (k : ℕ) : NeZero (etaL k) := ⟨(length_pos k).ne'⟩

private lemma modulus_eq (k : ℕ) (hk : 3 ≤ k) : 2 * etaL k = 2 ^ k := by
  conv_rhs => rw [show k = k - 1 + 1 by omega, pow_succ']
  rfl

private def redTwo (k : ℕ) : Residue k →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 (etaL k)) (ZMod 2)

private lemma redTwo_val {k : ℕ} (z : Residue k) : redTwo k z = (z.val : ZMod 2) := by
  rw [← map_natCast (redTwo k), ZMod.natCast_zmod_val]

private lemma even_val_iff {k : ℕ} (z : Residue k) : Even z.val ↔ redTwo k z = 0 := by
  rw [redTwo_val, ZMod.natCast_eq_zero_iff_even]

private lemma unit_of_redTwo_one {k : ℕ} (hk : 3 ≤ k) {z : Residue k}
    (hz : redTwo k z = 1) : IsUnit z := by
  rw [redTwo_val, ZMod.natCast_eq_one_iff_odd] at hz
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
  exact (congrArg (Nat.Coprime z.val) (modulus_eq k hk)).mpr
    (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hz))

private lemma mul_inv_eq_iff {m : ℕ} {x u y : ZMod m} (hu : IsUnit u) :
    x * u⁻¹ = y ↔ x = y * u := by
  constructor
  · intro h
    rw [← h, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
  · intro h
    rw [h, mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one]

private lemma frac_eq_iff {m : ℕ} {a b c d : ZMod m} (hb : IsUnit b) (hd : IsUnit d) :
    a * b⁻¹ = c * d⁻¹ ↔ a * d = c * b := by
  rw [mul_inv_eq_iff hb, mul_right_comm c, eq_comm, mul_inv_eq_iff hd, eq_comm]

private def fractional {m : ℕ} (a b z : ZMod m) : ZMod m :=
  (a * z - 3 * b) * (a + 2 * b * z)⁻¹

private lemma den_unit {k : ℕ} (hk : 3 ≤ k) {a : Residue k} (ha : redTwo k a = 1)
    (b z : Residue k) : IsUnit (a + 2 * b * z) := by
  apply unit_of_redTwo_one hk
  simp [ha, map_ofNat, show (2 : ZMod 2) = 0 by decide]

private lemma fractional_ratio {m : ℕ} {a b x y z : ZMod m} (hy : IsUnit y)
    (hden : IsUnit (a + 2 * b * z)) (hx : x = z * y) :
    (a * x - 3 * b * y) * (a * y + 2 * b * x)⁻¹ = fractional a b z := by
  have h : a * y + 2 * b * x = (a + 2 * b * z) * y := by rw [hx]; ring
  have hunit : IsUnit (a * y + 2 * b * x) := h ▸ hden.mul hy
  unfold fractional
  apply (frac_eq_iff hunit hden).2
  rw [hx]
  ring

private lemma fractional_comp {k : ℕ} (hk : 3 ≤ k) {a b c d : Residue k}
    (ha : redTwo k a = 1) (hc : redTwo k c = 1) (z : Residue k) :
    fractional a b (fractional c d z) = fractional (a * c - 6 * b * d) (a * d + b * c) z := by
  let x := c * z - 3 * d
  let y := c + 2 * d * z
  have hy : IsUnit y := den_unit hk hc _ _
  have hx : x = fractional c d z * y := (mul_inv_eq_iff hy).mp rfl
  rw [← fractional_ratio hy (den_unit hk ha _ _) hx]
  unfold fractional
  congr 1
  · dsimp only [x, y]
    ring
  · congr 1
    dsimp only [x, y]
    ring

private lemma fractional_sub {k : ℕ} (hk : 3 ≤ k) {a : Residue k} (ha : redTwo k a = 1)
    (b z : Residue k) :
    fractional a b z - z = (-b * (3 + 2 * z ^ 2)) * (a + 2 * b * z)⁻¹ := by
  have hden := den_unit hk ha b z
  have hnum : (a * z - 3 * b) = fractional a b z * (a + 2 * b * z) :=
    (mul_inv_eq_iff hden).mp rfl
  symm
  apply (mul_inv_eq_iff hden).2
  rw [sub_mul, ← hnum]
  ring

private lemma step_fractional (k : ℕ) (z : Residue k) : rayStep k z = fractional 1 1 z := by
  simp [rayStep, fractional]

private lemma inv_fractional (k : ℕ) (z : Residue k) :
    rayStepInv k z = fractional 1 (-1) z := by
  simp [rayStepInv, fractional, sub_eq_add_neg, mul_neg, neg_mul]

private lemma step_inverses (k : ℕ) (hk : 3 ≤ k) :
    Function.LeftInverse (rayStepInv k) (rayStep k) ∧
      Function.RightInverse (rayStepInv k) (rayStep k) := by
  have hscalar (z : Residue k) : fractional 7 0 z = z := by
    have hu : IsUnit (7 : Residue k) := unit_of_redTwo_one hk (by
      rw [map_ofNat]
      decide)
    simpa only [fractional, mul_zero, zero_mul, sub_zero, add_zero] using
      (mul_inv_eq_iff (x := (7 : Residue k) * z) (y := z) hu).2 (mul_comm _ _)
  constructor
  · intro z
    rw [inv_fractional, step_fractional, fractional_comp hk (map_one _) (map_one _)]
    convert hscalar z using 2 <;> ring
  · intro z
    rw [step_fractional, inv_fractional, fractional_comp hk (map_one _) (map_one _)]
    convert hscalar z using 2 <;> ring

private lemma step_neg (k : ℕ) (z : Residue k) : rayStep k (-z) = -rayStepInv k z := by
  rw [rayStep, rayStepInv, ← neg_mul]
  congr 1
  · ring
  · congr 1
    ring

private lemma red_inv_one {k : ℕ} (hk : 3 ≤ k) {a : Residue k} (ha : redTwo k a = 1) :
    redTwo k a⁻¹ = 1 := by
  have h := congrArg (redTwo k) (ZMod.mul_inv_of_unit _ (unit_of_redTwo_one hk ha))
  simpa only [map_mul, ha, one_mul, map_one] using h

private lemma red_step {k : ℕ} (hk : 3 ≤ k) (z : Residue k) :
    redTwo k (rayStep k z) = redTwo k z + 1 := by
  have h : redTwo k (1 + 2 * z) = 1 := by simp [map_ofNat, show (2 : ZMod 2) = 0 by decide]
  rw [rayStep, map_mul, red_inv_one hk h, mul_one, map_sub, map_ofNat, sub_eq_add_neg]
  rw [show -(3 : ZMod 2) = 1 by decide]

private lemma half_mul {k : ℕ} {z : Residue k} (hz : redTwo k z = 1) :
    (etaL k : Residue k) * z = (etaL k : Residue k) := by
  rw [redTwo_val, ZMod.natCast_eq_one_iff_odd] at hz
  obtain ⟨u, hu⟩ := hz
  have hzero : (2 : Residue k) * (etaL k : Residue k) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2 * etaL k)
  calc
    _ = (etaL k : Residue k) * (z.val : Residue k) := by rw [ZMod.natCast_zmod_val]
    _ = (2 * (etaL k : Residue k)) * (u : Residue k) + (etaL k : Residue k) := by
      rw [hu, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    _ = _ := by rw [hzero, zero_mul, zero_add]

-- The coefficients of `(1 + ω) ^ (2 ^ s)`, obtained by squaring at each step.
private def dyadicCoeffs : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | s + 1 => let (a, b) := dyadicCoeffs s; (a * a - 6 * b * b, 2 * a * b)

private lemma dyadic_odd (s : ℕ) : Odd (dyadicCoeffs s).1 ∧
    ∃ u : ℤ, Odd u ∧ (dyadicCoeffs s).2 = 2 ^ s * u := by
  induction s with
  | zero => exact ⟨odd_one, 1, odd_one, rfl⟩
  | succ s ih =>
    obtain ⟨ha, u, hu, hb⟩ := ih
    have ha' := ZMod.intCast_eq_one_iff_odd.mpr ha
    constructor
    · apply ZMod.intCast_eq_one_iff_odd.mp
      change ((dyadicCoeffs s).1 * (dyadicCoeffs s).1 - 6 * (dyadicCoeffs s).2 *
        (dyadicCoeffs s).2 : ℤ) = (1 : ZMod 2)
      simp [ha', show (6 : ZMod 2) = 0 by decide]
    · refine ⟨(dyadicCoeffs s).1 * u, ha.mul hu, ?_⟩
      change 2 * (dyadicCoeffs s).1 * (dyadicCoeffs s).2 = _
      rw [hb, pow_succ]
      ring

private lemma dyadic_step (k : ℕ) (hk : 3 ≤ k) (s : ℕ) (z : Residue k) :
    ((rayStep k)^[2 ^ s]) z =
      fractional ((dyadicCoeffs s).1 : Residue k) ((dyadicCoeffs s).2 : Residue k) z := by
  induction s generalizing z with
  | zero => simpa [dyadicCoeffs] using step_fractional k z
  | succ s ih =>
    have ha : redTwo k ((dyadicCoeffs s).1 : Residue k) = 1 := by
      rw [map_intCast, ZMod.intCast_eq_one_iff_odd]
      exact (dyadic_odd s).1
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply, ih, ih, fractional_comp hk ha ha]
    change fractional _ _ z = fractional
      (((dyadicCoeffs s).1 * (dyadicCoeffs s).1 - 6 * (dyadicCoeffs s).2 *
        (dyadicCoeffs s).2 : ℤ) : Residue k)
      ((2 * (dyadicCoeffs s).1 * (dyadicCoeffs s).2 : ℤ) : Residue k) z
    push_cast
    congr 1
    ring

private lemma dyadic_period (k : ℕ) (hk : 3 ≤ k) (z : Residue k) :
    ((rayStep k)^[2 * etaL k]) z = z := by
  calc
    _ = ((rayStep k)^[2 ^ k]) z := congrArg (fun n ↦ ((rayStep k)^[n]) z) (modulus_eq k hk)
    _ = z := ?_
  rw [dyadic_step k hk]
  obtain ⟨ha, u, _, hb⟩ := dyadic_odd k
  have hz : (2 : Residue k) ^ k = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, modulus_eq k hk] using
      ZMod.natCast_self (2 * etaL k)
  have hB : ((dyadicCoeffs k).2 : Residue k) = 0 := by
    rw [hb, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hz, zero_mul]
  have hA : IsUnit ((dyadicCoeffs k).1 : Residue k) :=
    unit_of_redTwo_one hk (by simpa only [map_intCast] using ha.intCast_zmod_two)
  rw [hB]
  simpa only [fractional, mul_zero, zero_mul, sub_zero, add_zero] using
    (mul_inv_eq_iff hA).2 (mul_comm ((dyadicCoeffs k).1 : Residue k) z)

private lemma dyadic_half_period (k : ℕ) (hk : 3 ≤ k) (z : Residue k) :
    ((rayStep k)^[etaL k]) z - z = (etaL k : Residue k) := by
  have h : ((rayStep k)^[etaL k]) z = fractional
      ((dyadicCoeffs (k - 1)).1 : Residue k) ((dyadicCoeffs (k - 1)).2 : Residue k) z :=
    dyadic_step k hk (k - 1) z
  obtain ⟨ha, u, hu, hb⟩ := dyadic_odd (k - 1)
  have hB : ((dyadicCoeffs (k - 1)).2 : Residue k) = (etaL k : Residue k) := by
    rw [hb, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    simpa only [etaL, Nat.cast_pow, Nat.cast_ofNat] using
      (half_mul (k := k) (z := (u : Residue k)) (by
        simpa only [map_intCast] using hu.intCast_zmod_two))
  have hA : redTwo k ((dyadicCoeffs (k - 1)).1 : Residue k) = 1 := by
    simpa only [map_intCast] using ha.intCast_zmod_two
  rw [h, fractional_sub hk hA, hB]
  rw [show -(etaL k : Residue k) * (3 + 2 * z ^ 2) *
      (((dyadicCoeffs (k - 1)).1 : Residue k) + 2 * (etaL k : Residue k) * z)⁻¹ =
      (etaL k : Residue k) * (-(3 + 2 * z ^ 2) *
      (((dyadicCoeffs (k - 1)).1 : Residue k) + 2 * (etaL k : Residue k) * z)⁻¹) by ring]
  apply half_mul
  have hden : redTwo k
      (((dyadicCoeffs (k - 1)).1 : Residue k) + 2 * (etaL k : Residue k) * z) = 1 := by
    simp [hA, map_ofNat, show (2 : ZMod 2) = 0 by decide]
  simp [map_ofNat, red_inv_one hk hden, show (2 : ZMod 2) = 0 by decide,
    show (3 : ZMod 2) = 1 by decide, show -(1 : ZMod 2) = 1 by decide]

private lemma half_ne_zero (k : ℕ) : (etaL k : Residue k) ≠ 0 := by
  intro h
  have hlt : etaL k < 2 * etaL k := by have := length_pos k; omega
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at he
  exact (length_pos k).ne' he

private lemma step_minimal_period (k : ℕ) (hk : 3 ≤ k) (z : Residue k) :
    Function.minimalPeriod (rayStep k) z = 2 * etaL k := by
  have hper : Function.IsPeriodicPt (rayStep k) (2 * etaL k) z := dyadic_period k hk z
  have hn : ¬ Function.minimalPeriod (rayStep k) z ∣ 2 ^ (k - 1) := by
    intro hd
    have he : ((rayStep k)^[etaL k]) z = z := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hd
    exact half_ne_zero k (by simpa only [he, sub_self] using (dyadic_half_period k hk z).symm)
  have hm : 2 * etaL k = 2 ^ (k - 1 + 1) := by rw [pow_succ']; rfl
  have hd := hper.minimalPeriod_dvd.trans (dvd_of_eq hm)
  exact (Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two hn hd).trans hm.symm

private lemma step_no_short_period (k : ℕ) (hk : 3 ≤ k) (z : Residue k) (m : ℕ)
    (hm : 0 < m) (hlt : m < 2 * etaL k) : ((rayStep k)^[m]) z ≠ z := by
  intro h
  have hp : Function.IsPeriodicPt (rayStep k) m z := h
  have hd : 2 * etaL k ∣ m := (step_minimal_period k hk z) ▸ hp.minimalPeriod_dvd
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hm hd)

private lemma even_iterate (k : ℕ) (hk : 3 ≤ k) (m : ℕ) :
    Even (((rayStep k)^[m]) 0).val ↔ Even m := by
  have h (n : ℕ) : redTwo k (((rayStep k)^[n]) 0) = (n : ZMod 2) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', red_step hk, ih, Nat.cast_succ]
  rw [even_val_iff, h, ZMod.natCast_eq_zero_iff_even]

private lemma iterate_inj (k : ℕ) (hk : 3 ≤ k) {m n : ℕ}
    (hm : m < 2 * etaL k) (hn : n < 2 * etaL k)
    (he : ((rayStep k)^[m]) 0 = ((rayStep k)^[n]) 0) : m = n := by
  have hinj := (step_inverses k hk).1.injective
  have compare (a b : ℕ) (hab : a ≤ b) (hb : b < 2 * etaL k)
      (h : ((rayStep k)^[a]) 0 = ((rayStep k)^[b]) 0) : a = b := by
    by_contra hne
    have hadd : ((rayStep k)^[(b - a) + a]) 0 = ((rayStep k)^[a]) 0 := by
      rw [Nat.sub_add_cancel hab, h]
    have hfix := (Function.iterate_add_eq_iterate hinj).mp hadd
    exact step_no_short_period k hk 0 (b - a) (by omega) (by omega) hfix
  rcases le_total m n with hmn | hnm
  · exact compare m n hmn hn he
  · exact (compare n m hnm hm he.symm).symm

private lemma orbit_bijective (k : ℕ) (hk : 3 ≤ k) :
    Set.BijOn (rayOrbit k) Set.univ {z | Even z.val} := by
  refine ⟨?_, ?_, ?_⟩
  · intro h _
    exact (even_iterate k hk _).mpr (even_two_mul h.val)
  · intro x _ y _ h
    have e := iterate_inj k hk (m := 2 * x.val) (n := 2 * y.val)
      (by have := ZMod.val_lt x; omega) (by have := ZMod.val_lt y; omega) h
    exact ZMod.val_injective _ (by omega)
  · intro z hz
    let f : Residue k → Residue k := fun x ↦ ((rayStep k)^[x.val]) 0
    have hf : Function.Injective f := fun x y he ↦
      ZMod.val_injective _ (iterate_inj k hk (ZMod.val_lt x) (ZMod.val_lt y) he)
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hf z
    have hev : Even a.val := (even_iterate k hk _).mp (ha ▸ hz : Even (f a).val)
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp hev
    have hlt : u < etaL k := by have := ZMod.val_lt a; omega
    refine ⟨(u : ZMod (etaL k)), Set.mem_univ _, ?_⟩
    rw [rayOrbit, ZMod.val_natCast_of_lt hlt, ← hu]
    exact ha

private lemma orbit_neg (k : ℕ) (hk : 3 ≤ k) (h : ZMod (etaL k)) :
    rayOrbit k (-h) = -rayOrbit k h := by
  have hinv := (step_inverses k hk).1
  have hundo (z : Residue k) : rayStep k (-rayStep k z) = -z := by rw [step_neg, hinv z]
  have hreflect (n : ℕ) (z : Residue k) :
      ((rayStep k)^[n]) (-((rayStep k)^[n]) z) = -z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (rayStep k) n z, Function.iterate_succ_apply, hundo, ih]
  by_cases hz : h = 0
  · simp [hz, rayOrbit]
  have hadd : 2 * h.val + 2 * (-h).val = 2 * etaL k := by
    rw [ZMod.neg_val, ite_eq_right hz]
    have := ZMod.val_lt h
    omega
  apply hinv.injective.iterate (2 * h.val)
  simp only [rayOrbit]
  rw [← Function.iterate_add_apply, hadd, dyadic_period k hk, hreflect, neg_zero]

private lemma orbit_half (k : ℕ) (hk : 3 ≤ k) :
    rayOrbit k ((etaL k / 2 : ℕ) : ZMod (etaL k)) = (etaL k : Residue k) := by
  have hlt : etaL k / 2 < etaL k := by have := length_pos k; omega
  have hev : Even (etaL k) := by
    unfold etaL
    rw [show k - 1 = k - 2 + 1 by omega, pow_succ']
    exact even_two_mul _
  rw [rayOrbit, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hev.two_dvd]
  simpa only [sub_zero] using dyadic_half_period k hk 0

private lemma coe_norm_element (n v : ℤ) :
    (rayNormElement n v : RayField) = ⟨2 * (n : ℚ), (v : ℚ)⟩ := by
  change algebraMap (𝓞 RayField) RayField (rayNormElement n v) = _
  rw [rayNormElement, map_add, map_mul, map_mul, map_ofNat, map_intCast, map_intCast]
  change 2 * (n : RayField) + (v : RayField) * QuadraticAlgebra.omega = _
  ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

private lemma norm_element_inj {n v n' v' : ℤ} (h : rayNormElement n v = rayNormElement n' v') :
    n = n' ∧ v = v' := by
  have he := congrArg (fun x : 𝓞 RayField ↦ (x : RayField)) h
  rw [coe_norm_element, coe_norm_element] at he
  have h₁ : (2 : ℚ) * n = 2 * n' := congrArg QuadraticAlgebra.re he
  have h₂ : (v : ℚ) = (v' : ℚ) := congrArg QuadraticAlgebra.im he
  exact ⟨Int.cast_injective (mul_left_cancel₀ (by decide) h₁), Int.cast_injective h₂⟩

private lemma norm_element_neg (n v : ℤ) : rayNormElement (-n) (-v) = -rayNormElement n v := by
  unfold rayNormElement
  push_cast
  ring

private lemma unit_int_of_odd (k : ℕ) (hk : 3 ≤ k) {v : ℤ} (hv : Odd v) :
    IsUnit (v : Residue k) :=
  unit_of_redTwo_one hk (by simpa only [map_intCast] using hv.intCast_zmod_two)

private lemma rayZ_generator (k : ℕ) (hk : 3 ≤ k) {I : Ideal (𝓞 RayField)} {n v : ℤ}
    (hg : rayNormGenerator I n v) (hv : Odd v) :
    rayZ k I = (n : Residue k) * (v : Residue k)⁻¹ := by
  classical
  have hex : ∃ nv : ℤ × ℤ, rayNormGenerator I nv.1 nv.2 ∧ Odd nv.2 := ⟨(n, v), hg, hv⟩
  rw [rayZ, dite_eq_left hex]
  let p := Classical.choose hex
  change (p.1 : Residue k) * (p.2 : Residue k)⁻¹ = _
  have hp : rayNormGenerator I p.1 p.2 := (Classical.choose_spec hex).1
  have hpodd : Odd p.2 := (Classical.choose_spec hex).2
  unfold rayNormGenerator at hg hp
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hp.symm.trans hg)
  obtain ⟨_, _, _, _, _, _, units⟩ := rayIntegralModel
  rcases (units _).mp u.isUnit with hu₁ | hu₁
  · have he := norm_element_inj (by simpa only [hu₁, mul_one] using hu)
    rw [he.1, he.2]
  · have he : rayNormElement (-p.1) (-p.2) = rayNormElement n v := by
      rw [norm_element_neg]
      simpa only [hu₁, mul_neg_one] using hu
    obtain ⟨hn, hv'⟩ := norm_element_inj he
    rw [← hn, ← hv', Int.cast_neg, Int.cast_neg]
    have hup := unit_int_of_odd k hk hpodd
    apply (frac_eq_iff hup hup.neg).2
    ring

private def integralConj : (𝓞 RayField) ≃+* (𝓞 RayField) :=
  (NumberField.RingOfIntegers.mapAlgEquiv rayConjugation).toRingEquiv

private lemma conj_omega : integralConj integralOmega = -integralOmega := by
  apply NumberField.RingOfIntegers.ext
  change rayConjugation QuadraticAlgebra.omega = -(QuadraticAlgebra.omega : RayField)
  ext <;> simp [rayConjugation, QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.re_star]

private lemma conj_rayP : Ideal.map integralConj.toRingHom (rayP 2) = rayP 2 := by
  rw [rayP, Ideal.map_span, Set.image_pair]
  change Ideal.span {integralConj (2 : 𝓞 RayField), integralConj integralOmega} =
    Ideal.span {(2 : 𝓞 RayField), integralOmega}
  rw [map_ofNat, conj_omega, Set.pair_comm, Ideal.span_insert_neg, Set.pair_comm]

private lemma conj_generator {I : Ideal (𝓞 RayField)} {n v : ℤ} (hg : rayNormGenerator I n v) :
    rayNormGenerator (rayConj I) n (-v) := by
  have he : integralConj (rayNormElement n v) = rayNormElement n (-v) := by
    simp [rayNormElement, conj_omega, map_ofNat, mul_neg, neg_mul]
  change rayP 2 * Ideal.map integralConj.toRingHom I = Ideal.span {rayNormElement n (-v)}
  rw [← conj_rayP, ← Ideal.map_mul, hg, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x ↦ Ideal.span {x}) he

private lemma norm_element_mul (A B n v : ℤ) :
    rayNormElement n v * ((A : 𝓞 RayField) + (B : 𝓞 RayField) * integralOmega) =
      rayNormElement (A * n - 3 * B * v) (A * v + 2 * B * n) := by
  have hw : integralOmega ^ 2 = (-6 : 𝓞 RayField) := by
    apply NumberField.RingOfIntegers.ext
    change (QuadraticAlgebra.omega : RayField) ^ 2 = (-6 : RayField)
    ext <;> norm_num [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
  unfold rayNormElement
  push_cast
  linear_combination ((v : 𝓞 RayField) * (B : 𝓞 RayField)) * hw

private lemma rayZ_mul_Q (k : ℕ) (hk : 3 ≤ k) {I : Ideal (𝓞 RayField)} {n v : ℤ}
    (hg : rayNormGenerator I n v) (hv : Odd v) (e : ℤ) :
    rayZ k (I * rayQ e) = fractional 1 (e : Residue k) (rayZ k I) := by
  have hgen : rayNormGenerator (I * rayQ e) (n - 3 * e * v) (v + 2 * e * n) := by
    rw [rayNormGenerator, ← mul_assoc, hg, rayQ, Ideal.span_singleton_mul_span_singleton]
    refine congrArg (fun x ↦ Ideal.span {x}) ?_
    simpa only [Int.cast_one, one_mul] using norm_element_mul 1 e n v
  have hodd : Odd (v + 2 * e * n) := by
    rw [mul_assoc]
    exact hv.add_even (even_two_mul _)
  have hunit := unit_int_of_odd k hk hv
  have hnum : (n : Residue k) = rayZ k I * (v : Residue k) :=
    (mul_inv_eq_iff hunit).mp (rayZ_generator k hk hg hv).symm
  rw [rayZ_generator k hk hgen hodd]
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add, one_mul] using
    fractional_ratio hunit (den_unit hk (map_one _) (e : Residue k) (rayZ k I)) hnum

private lemma rayZ_half_iff (k : ℕ) (hk : 3 ≤ k) {I : Ideal (𝓞 RayField)} {n v : ℤ}
    (hg : rayNormGenerator I n v) (hv : Odd v) :
    rayZ k I = (etaL k : Residue k) ↔ ∃ u : ℤ, Odd u ∧ n = (etaL k : ℤ) * u := by
  have hlt : etaL k < 2 * etaL k := by have := length_pos k; omega
  have hv' : redTwo k (v : Residue k) = 1 := by simpa only [map_intCast] using hv.intCast_zmod_two
  rw [rayZ_generator k hk hg hv, mul_inv_eq_iff (unit_int_of_odd k hk hv), half_mul hv',
    ZMod.intCast_eq_iff, ZMod.val_natCast_of_lt hlt]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨2 * a + 1, odd_two_mul_add_one a, ?_⟩
    rw [ha, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rintro ⟨u, ⟨a, rfl⟩, ha⟩
    refine ⟨a, ?_⟩
    rw [ha, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- The generator formula for the ideal coordinate and the complete orbit of the step
in the proof of `thm:law`. -/
@[blueprint "lem_ray_coordinate_orbit"]
theorem rayCoordinateOrbit (k : ℕ) (hk : 3 ≤ k) :
    (∀ I : Ideal (𝓞 RayField), RayCoordinateDomain I →
      rayZ k (rayConj I) = -rayZ k I ∧
      (Even (rayZ k I).val ↔ I.absNorm % 24 = 11) ∧
      rayZ k (I * rayQ 1) = rayStep k (rayZ k I) ∧
      rayZ k (I * rayQ (-1)) = rayStepInv k (rayZ k I) ∧
      ∀ n v : ℤ, rayNormGenerator I n v →
        IsUnit (v : ZMod (2 * etaL k)) ∧
        rayZ k I = (n : ZMod (2 * etaL k)) * (v : ZMod (2 * etaL k))⁻¹ ∧
        (rayZ k I = (etaL k : ZMod (2 * etaL k)) ↔
          ∃ u : ℤ, Odd u ∧ n = (etaL k : ℤ) * u)) ∧
    Function.LeftInverse (rayStepInv k) (rayStep k) ∧
    Function.RightInverse (rayStepInv k) (rayStep k) ∧
    (∀ z : ZMod (2 * etaL k), IsUnit (1 + 2 * z) ∧
      (Even (rayStep k z).val ↔ ¬ Even z.val) ∧
      ((rayStep k)^[2 * etaL k]) z = z ∧
      ∀ m : ℕ, 0 < m → m < 2 * etaL k → ((rayStep k)^[m]) z ≠ z) ∧
    Set.BijOn (rayOrbit k) Set.univ {z | Even z.val} ∧
    (∀ h : ZMod (etaL k), rayOrbit k (-h) = -rayOrbit k h) ∧
    rayOrbit k ((etaL k / 2 : ℕ) : ZMod (etaL k)) = (etaL k : ZMod (2 * etaL k)) := by
  obtain ⟨hleft, hright⟩ := step_inverses k hk
  refine ⟨?_, hleft, hright, ?_, orbit_bijective k hk, orbit_neg k hk, orbit_half k hk⟩
  · rintro I ⟨hI, hcop, hnon⟩
    obtain ⟨⟨n, v, hg⟩, hgens⟩ := (rayClassAndNorms.2.2 I hI hcop).2 hnon
    obtain ⟨_, hv, _, hEven, hOdd, _⟩ := hgens n v hg
    have hunit := unit_int_of_odd k hk hv
    have hz := rayZ_generator k hk hg hv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [rayZ_generator k hk (conj_generator hg) hv.neg, hz, Int.cast_neg, ← neg_mul]
      apply (frac_eq_iff hunit.neg hunit).2
      ring
    · have hnum : (n : Residue k) = rayZ k I * (v : Residue k) := (mul_inv_eq_iff hunit).mp hz.symm
      have hred : (n : ZMod 2) = redTwo k (rayZ k I) := by
        have h := congrArg (redTwo k) hnum
        simpa only [map_intCast, map_mul, hv.intCast_zmod_two, mul_one] using h
      rw [even_val_iff, ← hred, ZMod.intCast_eq_zero_iff_even]
      refine ⟨hEven, fun hnorm ↦ ?_⟩
      rcases Int.even_or_odd n with he | ho
      · exact he
      · have := hOdd ho
        omega
    · rw [rayZ_mul_Q k hk hg hv, step_fractional, Int.cast_one]
    · rw [rayZ_mul_Q k hk hg hv, inv_fractional, Int.cast_neg, Int.cast_one]
    · intro a b hab
      obtain ⟨_, hb, _, _, _, _⟩ := hgens a b hab
      exact ⟨unit_int_of_odd k hk hb, rayZ_generator k hk hab hb, rayZ_half_iff k hk hab hb⟩
  · intro z
    refine ⟨?_, ?_, dyadic_period k hk z, step_no_short_period k hk z⟩
    · simpa only [mul_one] using den_unit hk (map_one _) (1 : Residue k) z
    · simp only [even_val_iff, red_step hk]
      exact (show ∀ a : ZMod 2, a + 1 = 0 ↔ a ≠ 0 by decide) _

end PartitionParityEtaPowers.Trace
