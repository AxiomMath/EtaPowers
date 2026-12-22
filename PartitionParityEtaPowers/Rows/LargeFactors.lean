/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic

/-! # Large prime divisors of a bounded integer -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows


/-- Recover a divisor in the auxiliary-prime interval with bounded multiplicity
(`lem:manyinputs`). -/
@[blueprint "lem_rows_large_factors"]
theorem card_large_primeFactors_le {n : ℕ} (hn : 0 < n) {V : ℝ} (hV : 1 < V) :
    ((n.primeFactors.filter fun p : ℕ ↦ V ≤ (p : ℝ)).card : ℝ) ≤ Real.log n / Real.log V := by
  let s := n.primeFactors.filter fun p : ℕ ↦ V ≤ (p : ℝ)
  have hs : ∏ p ∈ s, p ≤ n :=
    Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset s n.primeFactors id
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  have hp : V ^ s.card ≤ (n : ℝ) := calc
    V ^ s.card = ∏ _ ∈ s, V := by simp
    _ ≤ ∏ p ∈ s, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ hV.le.trans' zero_le_one)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    _ ≤ (n : ℝ) := by simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hs
  have hv : 0 < V := zero_lt_one.trans hV
  apply (le_div_iff₀ (Real.log_pos hV)).mpr
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hv s.card) hp

end PartitionParityEtaPowers.Rows
