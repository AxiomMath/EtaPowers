/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Orthogonality of real binary signs -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Trace

/-- The uniform mean of the sign of a binary functional is the indicator that it is zero.
This cancellation is used in the proof of `cor:cosetlaw`. -/
@[blueprint "lem_trace_binary_sign_orthogonality"]
theorem binarySign_orthogonality {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    [Fintype D] (ℓ : Module.Dual (ZMod 2) D) : by
    classical
    exact (∑ z : D, (-1 : ℝ) ^ (ℓ z).val) / (Fintype.card D : ℝ) =
      if ℓ = 0 then 1 else 0 := by
  classical
  by_cases h : ℓ = 0
  · subst ℓ
    simp [Fintype.card_ne_zero]
  · rw [ite_eq_right h]
    obtain ⟨a, ha⟩ : ∃ a, ℓ a ≠ 0 := by
      by_contra! hall
      exact h (LinearMap.ext hall)
    have ha' : ℓ a = 1 := by
      generalize ℓ a = y at ha ⊢
      fin_cases y <;> first | rfl | contradiction
    let s : D → ℝ := fun z ↦ (-1 : ℝ) ^ (ℓ z).val
    have hs (z : D) : s (z + a) = -s z := by
      simp only [s, map_add, ha']
      generalize ℓ z = y
      fin_cases y
      · change (-1 : ℝ) ^ 1 = -(-1 : ℝ) ^ 0
        norm_num
      · change (-1 : ℝ) ^ 0 = -(-1 : ℝ) ^ 1
        norm_num
    have he := Equiv.sum_comp (Equiv.addRight a) s
    change ∑ z : D, s (z + a) = ∑ z : D, s z at he
    simp only [hs, Finset.sum_neg_distrib] at he
    have hz : ∑ z : D, s z = 0 := by linarith
    exact div_eq_zero_iff.mpr (Or.inl hz)

end PartitionParityEtaPowers.Trace
