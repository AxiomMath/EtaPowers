/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Shifts.Modular.PartitionInverse

/-! # Euler's identity and the signed partition coefficients -/

public section

namespace PartitionParityEtaPowers.Shifts

private theorem coprime_six_natAbs (u : ℤ) :
    u.natAbs.Coprime 6 ↔ u % 6 = 1 ∨ u % 6 = 5 := by
  change u.gcd 6 = 1 ↔ _
  rw [← Int.gcd_emod]
  have hlo := Int.emod_nonneg u (by decide : (6 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos u (by decide : 0 < (6 : ℤ))
  interval_cases u % 6 <;> decide

private theorem pentagonal_square (k : ℤ) :
    (24 : ℤ) * (pentagonal k : ℤ) + 1 = (6 * k - 1) ^ 2 := by
  calc
    (24 : ℤ) * (pentagonal k : ℤ) + 1 = 12 * (2 * (pentagonal k : ℤ)) + 1 := by ring
    _ = _ := by rw [two_mul_natCast_pentagonal]; ring

/-- The dilated and shifted pentagonal exponents are exactly the squares selected by `etaSeries`.
Used in `sec:faber`. -/
private theorem pentagonal_square_iff (n : ℕ) :
    (∃ k : ℤ, 24 * pentagonal k + 1 = n) ↔ n.sqrt ^ 2 = n ∧ n.sqrt.Coprime 6 := by
  constructor
  · rintro ⟨k, rfl⟩
    have hsq : (6 * k - 1).natAbs ^ 2 = 24 * pentagonal k + 1 := by
      rw [← Int.natAbs_pow, ← pentagonal_square]
      norm_cast
    rw [← hsq, Nat.sqrt_eq']
    exact ⟨rfl, (coprime_six_natAbs _).2 (Or.inr (by omega))⟩
  · rintro ⟨hsq, hc⟩
    have hr : (n.sqrt : ℤ) % 6 = 1 ∨ (n.sqrt : ℤ) % 6 = 5 :=
      (coprime_six_natAbs _).mp (by simpa using hc)
    suffices ∃ k : ℤ, (6 * k - 1) ^ 2 = (n.sqrt : ℤ) ^ 2 by
      obtain ⟨k, hk⟩ := this
      refine ⟨k, ?_⟩
      have he := (pentagonal_square k).trans hk
      rw [← Int.natCast_pow, hsq] at he
      exact_mod_cast he
    rcases hr with h | h
    · refine ⟨(1 - (n.sqrt : ℤ)) / 6, ?_⟩
      rw [show 6 * ((1 - (n.sqrt : ℤ)) / 6) - 1 = -(n.sqrt : ℤ) by omega, neg_sq]
    · refine ⟨(1 + (n.sqrt : ℤ)) / 6, ?_⟩
      rw [show 6 * ((1 + (n.sqrt : ℤ)) / 6) - 1 = (n.sqrt : ℤ) by omega]

open Classical in
private theorem coeff_reduced_pentagonal (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ).map (Int.castRingHom (ZMod 2))) =
      if n ∈ Set.range pentagonal then 1 else 0 := by
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · rw [ite_eq_left hn]
    obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, map_pow]
    simp [CharTwo.neg_one_eq_one]
  · rw [ite_eq_right hn, PowerSeries.coeff_pentagonalSeries_eq_zero _ hn, map_zero]

private theorem eta_eq_dilated_euler :
    etaSeries = PowerSeries.X *
      ((PowerSeries.pentagonalSeries ℤ).map (Int.castRingHom (ZMod 2))).expand 24 (by decide) := by
  classical
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [etaSeries]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand, coeff_reduced_pentagonal]
    simp only [etaSeries, PowerSeries.coeff_mk]
    by_cases hd : 24 ∣ n
    · rw [ite_eq_left hd]
      have hindex : (∃ k : ℤ, 24 * pentagonal k + 1 = n + 1) ↔
          n / 24 ∈ Set.range pentagonal := by
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k, by omega⟩
        · rintro ⟨k, hk⟩
          exact ⟨k, by omega⟩
      exact if_congr ((pentagonal_square_iff _).symm.trans hindex) rfl rfl
    · have hindex : ¬ ∃ k : ℤ, 24 * pentagonal k + 1 = n + 1 := by
        rintro ⟨k, hk⟩
        omega
      rw [ite_eq_right hd, ite_eq_right (mt (pentagonal_square_iff _).mpr hindex)]

/-- The eta series is the reduction of the Euler series dilated by twenty-four and shifted
by one. Its Laurent inverse has the signed partition coefficients (`sec:faber`). -/
@[blueprint "lem_eta_partition_inverse"]
theorem etaPartitionInverse :
    etaSeries = PowerSeries.X *
      ((PowerSeries.pentagonalSeries ℤ).map (Int.castRingHom (ZMod 2))).expand 24 (by decide) ∧
      ∀ t : ℤ, ((etaSeries : LaurentSeries (ZMod 2))⁻¹).coeff t = partCoeff t := by
  refine ⟨eta_eq_dilated_euler, ?_⟩
  let U := PowerSeries.pentagonalSeries ℤ
  let P := PowerSeries.mk (fun n ↦ (partitionNumber n : ℤ))
  have hU : PowerSeries.constantCoeff U = (1 : ℤˣ) := by
    have hzero : pentagonal 0 = 0 := by simp [pentagonal_def]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← hzero]
    simp [U]
  have hUP : U * P = 1 := by
    change U * PowerSeries.mk (fun n ↦ (partitionNumber n : ℤ)) = 1
    rw [← shiftsPartitionInverse]
    exact PowerSeries.mul_invOfUnit U 1 hU
  let expand24 := PowerSeries.expand (R := ZMod 2) 24 (by decide)
  let reduce := PowerSeries.map (Int.castRingHom (ZMod 2))
  let Ud := expand24 (reduce U)
  let Pd := expand24 (reduce P)
  have hd : Ud * Pd = 1 := by
    simp only [Ud, Pd, ← map_mul, hUP, map_one]
  have hdL : (Ud : LaurentSeries (ZMod 2)) * (Pd : LaurentSeries (ZMod 2)) = 1 := by
    rw [← PowerSeries.coe_mul, hd, PowerSeries.coe_one]
  let Q : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
  have hX : ((PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) * Q = 1 := by
    simp [Q, HahnSeries.single_mul_single]
  have hinv : (etaSeries : LaurentSeries (ZMod 2))⁻¹ = Q * (Pd : LaurentSeries (ZMod 2)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [eta_eq_dilated_euler, PowerSeries.coe_mul]
    change _ * (Ud : LaurentSeries (ZMod 2)) * (Q * (Pd : LaurentSeries (ZMod 2))) = 1
    rw [mul_mul_mul_comm, hX, hdL, mul_one]
  intro t
  rw [hinv]
  change (HahnSeries.single (-1) 1 * (Pd : LaurentSeries (ZMod 2))).coeff t = _
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe]
  by_cases ht : -1 ≤ t
  · rw [ite_eq_right (show ¬ t + 1 < 0 by omega)]
    dsimp only [Pd, expand24]
    rw [PowerSeries.coeff_expand]
    have hdiv : 24 ∣ (t + 1).natAbs ↔ (24 : ℤ) ∣ t + 1 := Int.natCast_dvd.symm
    have hindex : (t + 1).natAbs / 24 = ((t + 1) / 24).toNat := by omega
    simp only [partCoeff, hdiv, ht, true_and, hindex, reduce, P, PowerSeries.coeff_map,
      PowerSeries.coeff_mk, Int.coe_castRingHom, Int.cast_natCast]
  · simp [partCoeff, ht, show t + 1 < 0 by omega]

end PartitionParityEtaPowers.Shifts
