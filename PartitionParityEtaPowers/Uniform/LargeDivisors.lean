/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! # Large prime factors of a small integer -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers

/-- `prop:count`: a positive integer below the next power cannot have too many large primes. -/
@[blueprint "lem_uniform_large_divisors"]
theorem card_large_primeFactors_le {n k : ℕ} {Y : ℝ} (hn : 0 < n) (hY : 1 < Y)
    (hsize : (n : ℝ) < Y ^ (k + 1)) :
    (n.primeFactors.filter (fun p : ℕ ↦ Y ≤ (p : ℝ))).card ≤ k := by
  let s := n.primeFactors.filter (fun p : ℕ ↦ Y ≤ (p : ℝ))
  have hdvd : (∏ p ∈ s, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset s n.primeFactors id
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have hprod : Y ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans hY.le)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  rw [← Nat.cast_prod] at hprod
  have hle : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (n : ℝ) := Nat.mono_cast (Nat.le_of_dvd hn hdvd)
  exact Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ hY).mp ((hprod.trans hle).trans_lt hsize))

end PartitionParityEtaPowers
