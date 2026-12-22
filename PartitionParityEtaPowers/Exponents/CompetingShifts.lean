/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination

/-! # Bound the competing positive roots using divisor pairs -/

public section

namespace PartitionParityEtaPowers.Exponents

/-- Bound the competing positive roots using divisor pairs (`lem:grid`). -/
@[blueprint "lem_competing_shifts"]
theorem competingShifts (B : ℕ) (hB : 0 < B) (t t' : ℤ) (ht : t ≠ t') :
    {u : ℕ | 0 < u ∧ ∃ v : ℕ, (B : ℤ) * t + (u : ℤ) ^ 2 = B * t' + (v : ℤ) ^ 2}.ncard ≤
      (B * (t' - t).natAbs).divisors.card := by
  let S : Set ℕ := {u | 0 < u ∧ ∃ v : ℕ,
    (B : ℤ) * t + (u : ℤ) ^ 2 = B * t' + (v : ℤ) ^ 2}
  let N := B * (t' - t).natAbs
  change S.ncard ≤ N.divisors.card
  have hN : N ≠ 0 := mul_ne_zero_iff.mpr ⟨hB.ne', Int.natAbs_sub_ne_zero_iff.mpr ht.symm⟩
  let v (u : S) : ℕ := u.property.2.choose
  let d (u : S) : ℤ := (u.val : ℤ) - v u
  let s (u : S) : ℕ := u.val + v u
  have hmul (u : S) : d u * (s u : ℤ) = (B : ℤ) * (t' - t) := by
    simp only [d, s, Int.natCast_add]
    linear_combination u.property.2.choose_spec
  have habs (u : S) : (d u).natAbs * s u = N := by
    simpa [Int.natAbs_mul, N] using congrArg Int.natAbs (hmul u)
  let f (u : S) : N.divisors :=
    ⟨(d u).natAbs, Nat.mem_divisors.mpr ⟨⟨s u, (habs u).symm⟩, hN⟩⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_finsetCard]
  apply Nat.card_le_card_of_injective f
  intro u w h
  have hdabs : (d u).natAbs = (d w).natAbs := congrArg Subtype.val h
  have hdne : (d u).natAbs ≠ 0 := by
    intro hzero
    exact hN (by simpa [hzero] using (habs u).symm)
  -- The common divisor determines the sum, which in turn determines the signed difference.
  have hsum : s u = s w := by
    apply mul_left_cancel₀ hdne
    rw [habs u, hdabs, habs w]
  have hsne : (s w : ℤ) ≠ 0 := by
    have hw : 0 < w.val := w.property.1
    dsimp only [s]
    omega
  have hd : d u = d w := by
    apply mul_right_cancel₀ hsne
    calc
      d u * (s w : ℤ) = d u * (s u : ℤ) := by rw [hsum]
      _ = d w * (s w : ℤ) := (hmul u).trans (hmul w).symm
  apply Subtype.ext
  dsimp only [s] at hsum
  dsimp only [d] at hd
  omega

end PartitionParityEtaPowers.Exponents
