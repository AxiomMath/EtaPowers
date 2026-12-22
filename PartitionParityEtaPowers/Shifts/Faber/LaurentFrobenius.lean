/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Frobenius on signed Laurent coefficients -/

public section

namespace PartitionParityEtaPowers.Shifts

/-- The power series coefficient formula viewed at a signed Laurent index.
Used in `eq:basicdil`. -/
private theorem coeff_coe_powerSeries_pow_char_pow {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (k : ℕ) (H : PowerSeries R) (s : ℤ) :
    ((H : LaurentSeries R) ^ (p ^ k)).coeff s =
      if ((p ^ k : ℕ) : ℤ) ∣ s then
        (H : LaurentSeries R).coeff (s / ((p ^ k : ℕ) : ℤ)) ^ (p ^ k)
      else 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hB : p ^ k ≠ 0 := pow_ne_zero k hp
  rw [← PowerSeries.coe_pow]
  by_cases hs : s < 0
  · have hdiv : s / ((p ^ k : ℕ) : ℤ) < 0 :=
      Int.ediv_neg_of_neg_of_pos hs (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hB))
    simp only [PowerSeries.coeff_coe, hs, hdiv, ite_true, zero_pow hB, ite_self]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = (n : ℤ) :=
      ⟨s.toNat, (Int.toNat_of_nonneg (le_of_not_gt hs)).symm⟩
    simp only [← Int.natCast_ediv, Int.natCast_dvd_natCast, LaurentSeries.coeff_coe_powerSeries,
      ← PowerSeries.map_iterateFrobenius_expand p hp H k, PowerSeries.coeff_map,
      PowerSeries.coeff_expand, iterateFrobenius_def]
    split_ifs
    · rfl
    · exact zero_pow hB

/-- Iterated Frobenius multiplies all Laurent exponents by `p ^ k` and raises the
corresponding coefficients to that power, including at negative exponents (`sec:faber`). -/
@[blueprint "lem_laurent_frobenius"]
theorem laurentCoeff_pow_char_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (k : ℕ) (F : LaurentSeries R) (t : ℤ) :
    (F ^ (p ^ k)).coeff t =
      if ((p ^ k : ℕ) : ℤ) ∣ t then F.coeff (t / ((p ^ k : ℕ) : ℤ)) ^ (p ^ k) else 0 := by
  have hB : ((p ^ k : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  have hpow : F ^ (p ^ k) =
      HahnSeries.single (((p ^ k : ℕ) : ℤ) * F.order) 1 *
        (F.powerSeriesPart : LaurentSeries R) ^ (p ^ k) := by
    conv_lhs =>
      rw [← F.single_order_mul_powerSeriesPart, mul_pow, HahnSeries.single_pow,
        Int.nsmul_eq_mul, one_pow]
  have hcoeff (r : ℤ) : (F.powerSeriesPart : LaurentSeries R).coeff (r - F.order) = F.coeff r := by
    simpa only [HahnSeries.coeff_single_mul, one_mul] using
      congrArg (fun G : LaurentSeries R => G.coeff r) F.single_order_mul_powerSeriesPart
  have hshift : ((p ^ k : ℕ) : ℤ) ∣ t - ((p ^ k : ℕ) : ℤ) * F.order ↔
      ((p ^ k : ℕ) : ℤ) ∣ t :=
    dvd_sub_left ⟨F.order, rfl⟩
  rw [hpow, HahnSeries.coeff_single_mul, one_mul, coeff_coe_powerSeries_pow_char_pow p k]
  simp only [hshift, Int.sub_mul_ediv_left t F.order hB, hcoeff]

end PartitionParityEtaPowers.Shifts
