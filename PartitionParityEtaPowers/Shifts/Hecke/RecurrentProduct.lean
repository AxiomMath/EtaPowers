/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Range
import Lean.Elab.Tactic.Omega.Frontend
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Init
import Mathlib.Order.Defs.LinearOrder

/-! # The product rule for a second-order recurrence -/

public section

namespace PartitionParityEtaPowers.Shifts

/-- The product rule for a sequence with initial terms `1`, `X` and the given
second-order recurrence, in a ring not assumed commutative. Used in `eq:heckeprod`. -/
@[blueprint "lem_recurrent_product"]
theorem recurrent_product {R : Type*} [Ring R] (X : R) (E : ℕ → R)
    (h₀ : E 0 = 1) (h₁ : E 1 = X) (hrec : ∀ i : ℕ, 1 ≤ i → X * E i = E (i + 1) + E (i - 1))
    (a b : ℕ) :
    E a * E b = ∑ i ∈ Finset.range (min a b + 1), E (a + b - 2 * i) := by
  have step (n : ℕ) : E (n + 2) = X * E (n + 1) - E n := by
    have h := hrec (n + 1) (by omega)
    rw [show n + 1 - 1 = n by omega] at h
    exact eq_sub_of_add_eq h.symm
  -- Anything commuting with `X` commutes with each term of the recurrence.
  have commute_of_commute_X (z : R) (hz : Commute z X) (n : ℕ) : Commute z (E n) := by
    induction n using Nat.twoStepInduction with
    | zero =>
      rw [h₀]
      exact Commute.one_right z
    | one => rwa [h₁]
    | more n ih₀ ih₁ =>
      rw [step n]
      exact (hz.mul_right ih₁).sub_right ih₀
  have commute_terms (c d : ℕ) : Commute (E c) (E d) :=
    commute_of_commute_X (E c) (commute_of_commute_X X (Commute.refl X) c).symm d
  let S (c d : ℕ) := ∑ i ∈ Finset.range (d + 1), E (c + d - 2 * i)
  have ordered (c : ℕ) : ∀ d ≤ c, E d * E c = S c d := by
    intro d
    induction d using Nat.twoStepInduction with
    | zero => simp [S, h₀]
    | one =>
      intro hc
      simp only [S, h₁, Finset.sum_range_succ _ 1, Finset.sum_range_one, Nat.mul_zero,
        Nat.sub_zero, Nat.mul_one]
      rw [hrec c hc, show c + 1 - 2 = c - 1 by omega]
    | more n ih₀ ih₁ =>
      intro hc
      have expand : X * S c (n + 1) =
          (∑ i ∈ Finset.range (n + 2), E (c + (n + 2) - 2 * i)) +
          (∑ i ∈ Finset.range (n + 2), E (c + n - 2 * i)) := by
        dsimp only [S]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [hrec _ (by omega),
          show c + (n + 1) - 2 * i + 1 = c + (n + 2) - 2 * i by omega,
          show c + (n + 1) - 2 * i - 1 = c + n - 2 * i by omega]
      calc
        E (n + 2) * E c = X * (E (n + 1) * E c) - E n * E c := by
          rw [step n, sub_mul, mul_assoc]
        _ = X * S c (n + 1) - S c n := by rw [ih₁ (by omega), ih₀ (by omega)]
        _ = S c (n + 2) := by
          -- The lower-index sum cancels except for its last term.
          rw [expand, Finset.sum_range_succ (fun i => E (c + n - 2 * i)) (n + 1)]
          change (_ + (S c n + E (c + n - 2 * (n + 1)))) - S c n = _
          rw [← add_assoc, add_right_comm _ (S c n), add_sub_cancel_right,
            show c + n - 2 * (n + 1) = c + (n + 2) - 2 * (n + 2) by omega]
          exact (Finset.sum_range_succ (fun i => E (c + (n + 2) - 2 * i)) (n + 2)).symm
  rcases le_total b a with h | h
  · rw [min_eq_right h, (commute_terms a b).eq]
    exact ordered a b h
  · rw [min_eq_left h, Nat.add_comm a b]
    exact ordered b a h

end PartitionParityEtaPowers.Shifts
