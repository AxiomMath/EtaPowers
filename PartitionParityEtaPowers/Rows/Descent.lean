/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.Monoid
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Divisors
public import PartitionParityEtaPowers.ShiftObjects

/-! # Divisor descent to a specified prime row -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

/-- Partition the common divisors by their part supported on the fixed seed, without
excluding inputs divisible by the row prime (`lem:manyinputs`). -/
@[blueprint "lem_rows_descent"]
theorem shiftDivisorSum_descent (F : Finset ℕ) (a ℓ r w : ℕ)
    (ha : 0 < a) (hr : 0 < r) (hw : 0 < w) (hℓ : ℓ.Prime) (hℓar : ¬ ℓ ∣ a * r)
    (hrw : r.Coprime w) :
    shiftDivisorSum F (a * ℓ * r) w = ∑ e ∈ (a.gcd w).divisors,
      shiftDivisorSum F ℓ ((a / e * r * (w / e) : ℕ) : ℤ) := by
  have hℓar' := hℓ.coprime_iff_not_dvd.mpr hℓar
  have hℓa := hℓar'.of_dvd_right (Nat.dvd_mul_right a r)
  have hcop : (a.gcd w).Coprime (ℓ.gcd w) :=
    (hℓa.symm.of_dvd_left (Nat.gcd_dvd_left a w)).of_dvd_right (Nat.gcd_dvd_left ℓ w)
  -- Drop the coprime auxiliary factor and split the common divisors.
  have hdrop : (a * ℓ * r).gcd w = (a * ℓ).gcd w := by
    apply Nat.dvd_antisymm
    · have hd := Nat.gcd_dvd_right (a * ℓ * r) w
      exact Nat.dvd_gcd ((hrw.symm.of_dvd_left hd).dvd_mul_right.mp
        (Nat.gcd_dvd_left _ _)) hd
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_mul_right _ _))
        (Nat.gcd_dvd_right _ _)
  have hsplit : (a * ℓ).gcd w = a.gcd w * ℓ.gcd w := by
    apply Nat.dvd_antisymm
    · simpa only [gcd_eq_nat_gcd, Nat.gcd_comm w] using gcd_mul_dvd_mul_gcd w a ℓ
    · exact Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  simp only [shiftDivisorSum, shiftCommonDivisors, Int.natAbs_natCast]
  rw [hdrop, hsplit, hcop.divisors_mul, Finset.sum_map]
  refine (Finset.sum_attach _ (fun p : ℕ × ℕ ↦
    delta F (shiftDivisorArgument (a * ℓ * r) w (p.1 * p.2)))).trans ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hed := (Nat.mem_divisors.mp he).1
  have hea := hed.trans (Nat.gcd_dvd_left a w)
  have hew := hed.trans (Nat.gcd_dvd_right a w)
  -- Dividing out `e` does not change whether the row prime divides the input.
  have het : ℓ ∣ a / e * r * (w / e) ↔ ℓ ∣ w := by
    have hc : ℓ.Coprime (a / e * r) := hℓar'.of_dvd_right
      (Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd hea) r)
    rw [hc.dvd_mul_left, ← (hℓa.of_dvd_right hea).dvd_mul_right, Nat.div_mul_cancel hew]
  have hgcd : ℓ.gcd (a / e * r * (w / e)) = ℓ.gcd w := by
    by_cases h : ℓ ∣ w
    · rw [Nat.gcd_eq_left (het.mpr h), Nat.gcd_eq_left h]
    · exact (hℓ.coprime_iff_not_dvd.mpr (fun ht ↦ h (het.mp ht))).trans
        (Eq.symm (hℓ.coprime_iff_not_dvd.mpr h))
  rw [hgcd]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg (delta F) ?_
  have hmul {n : ℕ} (h : e ∣ n) : ((n / e : ℕ) : ℤ) * (e : ℤ) = (n : ℤ) := by
    simpa only [Int.natCast_mul] using congrArg (fun j : ℕ ↦ (j : ℤ)) (Nat.div_mul_cancel h)
  have hesq : e ^ 2 ∣ a * r * w := by
    rw [Nat.pow_two]
    exact Nat.mul_dvd_mul (hea.trans (Nat.dvd_mul_right a r)) hew
  have he0 : 0 < (e : ℤ)^2 := by
    rw [← Int.natCast_pow, Int.natCast_pos]
    exact Nat.pos_of_dvd_of_pos hesq (Nat.mul_pos (Nat.mul_pos ha hr) hw)
  have hnum : (a : ℤ) * (ℓ : ℤ) * (r : ℤ) * (w : ℤ) =
      (e : ℤ)^2 * ((ℓ : ℤ) * (((a / e : ℕ) : ℤ) * (r : ℤ) * ((w / e : ℕ) : ℤ))) := by
    rw [← hmul hea, ← hmul hew, pow_two]
    ac_rfl
  simp only [shiftDivisorArgument, Int.natCast_mul, Int.mul_pow]
  rw [hnum, Int.mul_ediv_mul_of_pos _ _ he0]

end PartitionParityEtaPowers.Rows
