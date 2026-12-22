/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dividing two relative estimates -/

public section

namespace PartitionParityEtaPowers.Trace

/-- Relative errors in two counts bound the relative error in their ratio when the
denominator error is at most one half, as used to normalize the samples in `prop:transfer`. -/
@[blueprint "lem_field_relative_ratio"]
theorem relative_ratio {x y α β J d₁ d₀ : ℝ} (hJ : 0 < J) (hβ : 0 < β)
    (hα : 0 ≤ α) (hd₁ : 0 ≤ d₁) (hd₀ : 0 ≤ d₀) (hd : d₀ ≤ 1 / 2)
    (hx : |x - α * J| ≤ α * J * d₁) (hy : |y - β * J| ≤ β * J * d₀) :
    0 < y ∧ |x / y - α / β| ≤ 2 * (d₁ + d₀) * (α / β) := by
  have hden : β * J / 2 ≤ y := by
    linarith [(abs_le.mp hy).1, mul_le_mul_of_nonneg_left hd (mul_nonneg hβ.le hJ.le)]
  have hy' : 0 < y := lt_of_lt_of_le (div_pos (mul_pos hβ hJ) (by norm_num)) hden
  refine ⟨hy', ?_⟩
  have hnum : |β * x - α * y| ≤ β * (α * J * d₁) + α * (β * J * d₀) := calc
    _ = |β * (x - α * J) - α * (y - β * J)| := by congr 1; ring
    _ ≤ |β * (x - α * J)| + |α * (y - β * J)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg hα]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hβ.le) (mul_le_mul_of_nonneg_left hy hα)
  rw [show x / y - α / β = (β * x - α * y) / (β * y) by field_simp,
    abs_div, abs_of_pos (mul_pos hβ hy'), div_le_iff₀ (mul_pos hβ hy')]
  apply hnum.trans
  rw [show 2 * (d₁ + d₀) * (α / β) * (β * y) = 2 * (d₁ + d₀) * α * y by
    field_simp]
  have hpos : 0 ≤ 2 * (d₁ + d₀) * α := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hden hpos]

end PartitionParityEtaPowers.Trace
