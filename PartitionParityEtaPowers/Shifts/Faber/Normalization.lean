/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import PartitionParityEtaPowers.Shifts.EtaProfile
import PartitionParityEtaPowers.Shifts.Faber.Kernel

/-! # Faber normalization and symmetry in characteristic two -/

public section

namespace PartitionParityEtaPowers.Shifts

open PowerSeries FaberKernel

noncomputable section

private abbrev F := ZMod 2
private abbrev L := LaurentSeries F
private abbrev Transfer := PowerSeries L

private theorem charTwo_of_map {R : Type*} [Ring R] [Nontrivial R] (f : F →+* R) :
    CharP R 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [map_natCast, map_zero] using
      congrArg f (show ((2 : ℕ) : F) = 0 from CharTwo.two_eq_zero))

private theorem charTwo_L : CharP L 2 := charTwo_of_map (algebraMap F L)
private theorem charTwo_transfer : CharP Transfer 2 := charTwo_of_map (C.comp (algebraMap F L))

attribute [local instance] charTwo_L charTwo_transfer

private abbrev etaL : L := (etaSeries : L)

private theorem etaL_ne_zero : etaL ≠ 0 := by
  intro h
  have h₁ : etaL.coeff 1 = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]
    simpa [etaCoeff] using (etaCoeff_profile 1).1
  rw [h, HahnSeries.coeff_zero] at h₁
  exact zero_ne_one h₁

private theorem etaCoeff_zero_of_lt {j n : ℕ} (hn : n < j) : etaCoeff j n = 0 := by
  by_contra h
  exact (not_le_of_gt hn) ((etaCoeff_profile j).2 n h).1

private theorem eta_const : coeff 0 etaSeries = 0 := by
  simpa [etaCoeff] using etaCoeff_zero_of_lt (j := 1) (n := 0) (by decide)

/-- Group by `x`-degree and regard each `q`-series as a Laurent series. Used in `eq:fabercoeff`. -/
private abbrev embed : Series →+* Transfer := map (HahnSeries.ofPowerSeries ℤ F)

private abbrev qL : L := ((X : PowerSeries F) : L)

private def outerEtaL : Transfer := map (algebraMap F L) etaSeries

private theorem embed_outerEta : embed outerEta = outerEtaL := by
  apply PowerSeries.ext
  intro n
  simp only [embed, outerEta, outerEtaL, coeff_map]
  rw [HahnSeries.algebraMap_apply']
  rfl

/-- The geometric series with `x^n`-coefficient `q⁻ⁿ`. Used in `eq:fabercoeff`. -/
private def geometricPole : Transfer := mk fun n ↦ HahnSeries.single (-(n : ℤ)) 1

private theorem mul_geometricPole : (C qL + X) * geometricPole = C qL := by
  apply PowerSeries.ext
  intro n
  rw [add_mul, map_add, coeff_C_mul]
  cases n with
  | zero => simp [geometricPole, PowerSeries.coeff_C]
  | succ n =>
    simp only [coeff_succ_X_mul, geometricPole, coeff_mk, PowerSeries.coeff_C, Nat.succ_ne_zero,
      ite_false, PowerSeries.coe_X, HahnSeries.single_mul_single, mul_one]
    rw [show (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega, CharTwo.add_self_eq_zero]

private theorem mapped_mul_dividedDifference : (C qL + X) * embed dividedDifference =
    C etaL + outerEtaL := by
  simpa only [map_mul, map_add, map_C, map_X, innerX, embed_outerEta] using
    congrArg embed mul_dividedDifference

private theorem mapped_mul_correction : (C etaL + outerEtaL) * embed correction =
    C etaL + C qL * embed dividedDifference := by
  simpa only [map_mul, map_add, map_C, innerX, embed_outerEta] using
    congrArg embed mul_correction

private theorem kernel_eq_eta : (C etaL + outerEtaL) * (geometricPole + embed correction) =
    C etaL := by
  have hJ : (C etaL + outerEtaL) * geometricPole = C qL * embed dividedDifference := by
    rw [← mapped_mul_dividedDifference]
    calc
      ((C qL + X) * embed dividedDifference) * geometricPole =
          ((C qL + X) * geometricPole) * embed dividedDifference := by ac_rfl
      _ = _ := by rw [mul_geometricPole]
  rw [mul_add, hJ, mapped_mul_correction]
  rw [add_comm (C etaL), CharTwo.add_cancel_left]

private def geomBase : Transfer := outerEtaL * C etaL⁻¹

private theorem coeff_geomBase_pow (n j : ℕ) :
    coeff n (geomBase ^ j) = algebraMap F L (etaCoeff j n) * etaL⁻¹ ^ j := by
  simp only [geomBase, outerEtaL, mul_pow, ← map_pow, PowerSeries.coeff_mul_C, coeff_map, etaCoeff]

/-- The series of powers of `C(x)/C(q)`, with each sum cut off at its coefficient degree.
Used in `eq:fabercoeff`. -/
private def geomSeries : Transfer := mk fun n ↦ ∑ j ∈ Finset.range (n + 1), coeff n (geomBase ^ j)

private theorem geomSeries_truncate {k n : ℕ} (hkn : k ≤ n) :
    coeff k geomSeries = coeff k (∑ j ∈ Finset.range (n + 1), geomBase ^ j) := by
  simp only [geomSeries, coeff_mk, map_sum]
  apply Finset.sum_subset
  · exact Finset.range_mono (Nat.succ_le_succ hkn)
  · intro j _ hj
    have hkj : k < j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    simp [coeff_geomBase_pow, etaCoeff_zero_of_lt hkj]

private theorem geomSeries_mul : (1 + geomBase) * geomSeries = (1 : Transfer) := by
  apply PowerSeries.ext
  intro n
  have htrunc : coeff n ((1 + geomBase) * geomSeries) =
      coeff n ((1 + geomBase) * ∑ j ∈ Finset.range (n + 1), geomBase ^ j) := by
    simp only [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p.1 + p.2 = n := by simpa using hp
    rw [geomSeries_truncate (k := p.2) (n := n) (by omega)]
  rw [htrunc]
  have hgeom := mul_neg_geom_sum geomBase (n + 1)
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add] at hgeom
  rw [hgeom, map_add, coeff_geomBase_pow, etaCoeff_zero_of_lt (Nat.lt_succ_self n)]
  simp

private theorem geomSeries_eq_kernel : geomSeries = geometricPole + embed correction := by
  have hmul : C etaL * (1 + geomBase) = C etaL + outerEtaL := by
    rw [mul_add, mul_one, geomBase]
    congr 1
    calc
      C etaL * (outerEtaL * C etaL⁻¹) = outerEtaL * (C etaL * C etaL⁻¹) := by ac_rfl
      _ = outerEtaL := by rw [← map_mul, mul_inv_cancel₀ etaL_ne_zero, map_one, mul_one]
  have hG : (C etaL + outerEtaL) * geomSeries = C etaL := by
    rw [← hmul, mul_assoc, geomSeries_mul, mul_one]
  have hUnit : IsUnit (C etaL + outerEtaL) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [map_add, PowerSeries.coeff_zero_C, outerEtaL, coeff_map, eta_const, map_zero, add_zero]
    exact isUnit_iff_ne_zero.mpr etaL_ne_zero
  exact hUnit.mul_left_cancel (hG.trans kernel_eq_eta.symm)

private abbrev evalF (P : Polynomial F) : L := P.eval₂ (algebraMap F L) etaL⁻¹

private theorem coeff_geomSeries_eq_eval {d : ℕ} (hd : 0 < d) :
    coeff d geomSeries = evalF (faberPolynomial d) := by
  simp only [geomSeries, coeff_mk]
  have hI : Finset.Ico 1 d.succ = Finset.Icc 1 d := by
    ext j
    simp
  rw [Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ d), pow_zero,
    PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hd), zero_add, hI]
  simp only [evalF, faberPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    coeff_geomBase_pow]

/-- The prescribed Faber evaluation is a single pole plus the corresponding column of `R`.
Used in `eq:fabercoeff`. -/
private theorem faber_eval_kernel {d : ℕ} (hd : 0 < d) :
    evalF (faberPolynomial d) = HahnSeries.single (-(d : ℤ)) 1 +
      ((coeff d correction : PowerSeries F) : L) := by
  rw [← coeff_geomSeries_eq_eval hd, geomSeries_eq_kernel, map_add]
  simp only [geometricPole, coeff_mk, embed, coeff_map]

private theorem faber_nonpositive {d : ℕ} (hd : 0 < d) (t : ℤ) (ht : t ≤ 0) :
    (evalF (faberPolynomial d)).coeff t = if t = -(d : ℤ) then 1 else 0 := by
  rw [faber_eval_kernel hd, HahnSeries.coeff_add, HahnSeries.coeff_single]
  by_cases h : t < 0
  · simp [PowerSeries.coeff_coe, h]
  · have ht0 : t = 0 := by omega
    subst t
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]
    simp [show coeff 0 (coeff d correction) = 0 from entry_zero_correction d]

private theorem faber_positive {d s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    faberCoeff d (s : ℤ) = entry s d correction := by
  change (evalF (faberPolynomial d)).coeff (s : ℤ) = _
  rw [faber_eval_kernel hd, HahnSeries.coeff_add,
    HahnSeries.coeff_single_of_ne (show (s : ℤ) ≠ -(d : ℤ) by omega),
    LaurentSeries.coeff_coe_powerSeries, zero_add]

private theorem etaL_pow_coeff_zero (k : ℕ) : (etaL ^ k).coeff 0 = etaCoeff k 0 := by
  change ((HahnSeries.ofPowerSeries ℤ F etaSeries) ^ k).coeff ((0 : ℕ) : ℤ) = etaCoeff k 0
  rw [← map_pow]
  exact LaurentSeries.coeff_coe_powerSeries (etaSeries ^ k) 0

/-- Clearing poles by `C^m` leaves only the coefficient of `T^m` at `q`-degree zero.
Used in `eq:fabercoeff`. -/
private theorem cleared_eval_coeff (P : Polynomial F) :
    (etaL ^ P.natDegree * evalF P).coeff 0 = P.leadingCoeff := by
  rw [evalF, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  change HahnSeries.coeff.addMonoidHom 0 (∑ j ∈ Finset.range (P.natDegree + 1),
    etaL ^ P.natDegree * (algebraMap F L (P.coeff j) * etaL⁻¹ ^ j)) = P.leadingCoeff
  rw [map_sum, Finset.sum_eq_single P.natDegree]
  · rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ etaL_ne_zero, one_pow, mul_one,
      HahnSeries.coeff.addMonoidHom_apply, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_same]
    rfl
  · intro j hj hjne
    have hjlt : j < P.natDegree := by
      have := Finset.mem_range.mp hj
      omega
    have hp : etaL ^ P.natDegree * etaL⁻¹ ^ j = etaL ^ (P.natDegree - j) := by
      calc
        etaL ^ P.natDegree * etaL⁻¹ ^ j = (etaL ^ (P.natDegree - j) * etaL ^ j) * etaL⁻¹ ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjlt.le]
        _ = etaL ^ (P.natDegree - j) := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ etaL_ne_zero, one_pow, mul_one]
    rw [mul_left_comm, hp, HahnSeries.coeff.addMonoidHom_apply, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, etaL_pow_coeff_zero,
      etaCoeff_zero_of_lt (show 0 < P.natDegree - j by omega), mul_zero]
  · simp

private theorem poly_eq_zero_of_nonpositive (P : Polynomial F)
    (h : ∀ t : ℤ, t ≤ 0 → (evalF P).coeff t = 0) : P = 0 := by
  have hP : (1 : WithTop ℤ) ≤ (evalF P).orderTop := by
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro t ht
    have hlt : t < 1 := by exact_mod_cast ht
    exact h t (by omega)
  have hEta : (0 : WithTop ℤ) ≤ (etaL ^ P.natDegree).orderTop := by
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro t ht
    have hlt : t < 0 := by exact_mod_cast ht
    change ((HahnSeries.ofPowerSeries ℤ F etaSeries) ^ P.natDegree).coeff t = 0
    rw [← map_pow]
    rw [PowerSeries.coeff_coe, ite_eq_left hlt]
  have hzero : (etaL ^ P.natDegree * evalF P).coeff 0 = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [HahnSeries.orderTop_mul]
    calc
      (0 : WithTop ℤ) < 0 + 1 := by decide
      _ ≤ _ := add_le_add hEta hP
  exact Polynomial.leadingCoeff_eq_zero.mp ((cleared_eval_coeff P).symm.trans hzero)

/-- For a positive index, the prescribed Faber polynomial is the unique polynomial whose
nonpositive coefficients after evaluation at `C⁻¹` consist of a single pole of coefficient one.
The positive coefficients are symmetric in the two indices (`eq:fabercoeff`). -/
@[blueprint "lem_faber_normalization"]
theorem faberNormalization (d : ℕ) (hd : 0 < d) :
    (∀ P : Polynomial (ZMod 2),
      (∀ t : ℤ, t ≤ 0 →
        (P.eval₂ (algebraMap (ZMod 2) (LaurentSeries (ZMod 2)))
          ((etaSeries : LaurentSeries (ZMod 2))⁻¹)).coeff t =
          if t = -(d : ℤ) then 1 else 0) ↔ P = faberPolynomial d) ∧
    (∀ s : ℕ, 0 < s → faberCoeff d (s : ℤ) = faberCoeff s (d : ℤ)) := by
  constructor
  · intro P
    change (∀ t : ℤ, t ≤ 0 → (evalF P).coeff t = if t = -(d : ℤ) then 1 else 0) ↔ _
    constructor
    · intro h
      apply sub_eq_zero.mp
      apply poly_eq_zero_of_nonpositive
      intro t ht
      simp only [evalF, Polynomial.eval₂_sub, HahnSeries.coeff_sub]
      exact sub_eq_zero.mpr ((h t ht).trans (faber_nonpositive hd t ht).symm)
    · rintro rfl
      exact faber_nonpositive hd
  · intro s hs
    rw [faber_positive hd hs, faber_positive hs hd, entry_correction_symm]

end

end PartitionParityEtaPowers.Shifts
