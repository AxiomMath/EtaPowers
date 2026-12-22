/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two elementary bounds for the gain function `E(y) = -log (1 - y)`

Section 10.5 of the manuscript measures an initial proportion of an interval on the
logarithmic scale through `E(y) = -log (1 - y)`.  Two inequalities are needed.

The first, `logGain_mul_le`, replaces the comparison of power series
`E(cy) ≤ cy + c²(E(y) - y)` for `0 ≤ c ≤ 1`.  The second, `pade_le_logGain`, is the
Padé bound `E(y) ≥ 2y/(2 - y)`, which expresses that `E(y)/y` is the average of the convex
function `1/(1 - s)` over `[0, y]`.  Both are proved by differentiating once.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Real Set

/-- The gain function `E(y) = -log (1 - y)` of §10.5. -/
@[blueprint "def_log_gain"]
noncomputable def logGain (y : ℝ) : ℝ := -Real.log (1 - y)

theorem logGain_zero : logGain 0 = 0 := by simp [logGain]

theorem hasDerivAt_logGain {y : ℝ} (hy : y < 1) : HasDerivAt logGain (1 - y)⁻¹ y := by
  have h1 : (1 : ℝ) - y ≠ 0 := by linarith
  have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have h : HasDerivAt (fun z : ℝ ↦ Real.log (1 - z)) ((1 - y)⁻¹ * (-1)) y :=
    (Real.hasDerivAt_log h1).comp y hsub
  have h2 := h.neg
  rw [show -((1 - y)⁻¹ * (-1)) = (1 - y)⁻¹ by ring] at h2
  exact h2

theorem continuousAt_logGain {y : ℝ} (hy : y < 1) : ContinuousAt logGain y := by
  have h1 : (1 : ℝ) - y ≠ 0 := by linarith
  exact (hasDerivAt_logGain hy).continuousAt

theorem logGain_nonneg {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) : 0 ≤ logGain y := by
  have h : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  simpa [logGain] using h

/-- A one-variable criterion: a function vanishing at `0` with nonnegative derivative on
`(0, 1)` is nonnegative on `[0, 1)`. -/
private theorem nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hc : ContinuousOn f (Ico 0 1))
    (hf : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f' y) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1) : 0 ≤ f d := by
  have hmono : MonotoneOn f (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ico 0 1) hc ?_ ?_
    · intro x hx
      rw [interior_Ico] at hx ⊢
      exact (hf x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact hpos x hx
  have h := hmono ⟨le_refl (0 : ℝ), one_pos⟩ ⟨hd, hd'⟩ hd
  rwa [h0] at h

/-- `E(y) ≥ 2y/(2 - y)`: since `E(y)/y` is the average of the convex function `1/(1 - s)`
over `[0, y]`, it is at least the value `1/(1 - y/2)` at the midpoint.  Used in §10.5. -/
@[blueprint "lem_pade_le_log_gain"]
theorem pade_le_logGain {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1) : 2 * d / (2 - d) ≤ logGain d := by
  set f : ℝ → ℝ := fun y ↦ logGain y - 2 * y / (2 - y) with hfdef
  set f' : ℝ → ℝ := fun y ↦ (1 - y)⁻¹ - 4 / (2 - y) ^ 2 with hf'def
  have hden : ∀ y : ℝ, y < 1 → (2 : ℝ) - y ≠ 0 := fun y hy ↦ by intro h; linarith
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' y) y := by
    intro y hy
    have h2 : (2 : ℝ) - y ≠ 0 := hden y hy.2
    have hnum : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have hdenom : HasDerivAt (fun z : ℝ ↦ 2 - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub 2
    have hquot := hnum.div hdenom h2
    have hval : (2 * (2 - y) - 2 * y * (-1)) / (2 - y) ^ 2 = 4 / (2 - y) ^ 2 := by
      congr 1; ring
    rw [hval] at hquot
    exact (hasDerivAt_logGain hy.2).sub hquot
  have hcont : ContinuousOn f (Ico 0 1) := by
    intro y hy
    have hy1 : y < 1 := hy.2
    have h2 : (2 : ℝ) - y ≠ 0 := hden y hy1
    exact ((continuousAt_logGain hy1).sub
      (((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) h2))).continuousWithinAt
  have hpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f' y := by
    intro y hy
    have h1 : (0 : ℝ) < 1 - y := by linarith [hy.2]
    have h2 : (0 : ℝ) < 2 - y := by linarith [hy.2]
    simp only [hf'def]
    rw [sub_nonneg, div_le_iff₀ (by positivity : (0 : ℝ) < (2 - y) ^ 2), inv_eq_one_div,
      div_mul_eq_mul_div, le_div_iff₀ h1]
    nlinarith [sq_nonneg y]
  have h := nonneg_of_deriv (f := f) (f' := f') (by simp [hfdef, logGain_zero]) hcont hderiv hpos
    hd hd'
  simpa [hfdef, sub_nonneg] using h

/-- `E(cy) ≤ cy + c²(E(y) - y)` for `0 ≤ c ≤ 1`: the comparison of the power series of `E`
term by term.  Used in §10.5. -/
@[blueprint "lem_log_gain_mul_le"]
theorem logGain_mul_le {c d : ℝ} (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d < 1) :
    logGain (c * d) ≤ c * d + c ^ 2 * (logGain d - d) := by
  set f : ℝ → ℝ := fun y ↦ c * y + c ^ 2 * (logGain y - y) - logGain (c * y) with hfdef
  set f' : ℝ → ℝ := fun y ↦ c + c ^ 2 * ((1 - y)⁻¹ - 1) - c * (1 - c * y)⁻¹ with hf'def
  have hcy : ∀ y : ℝ, 0 ≤ y → y < 1 → c * y < 1 := by
    intro y hy hy'
    calc c * y ≤ 1 * y := mul_le_mul_of_nonneg_right hc' hy
      _ = y := one_mul y
      _ < 1 := hy'
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' y) y := by
    intro y hy
    have hin : HasDerivAt (fun z : ℝ ↦ c * z) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    have h2 : HasDerivAt (fun z : ℝ ↦ logGain (c * z)) ((1 - c * y)⁻¹ * c) y :=
      (hasDerivAt_logGain (hcy y hy.1.le hy.2)).comp y hin
    have h1 : HasDerivAt (fun z : ℝ ↦ c * z + c ^ 2 * (logGain z - z))
        (c + c ^ 2 * ((1 - y)⁻¹ - 1)) y :=
      hin.add (((hasDerivAt_logGain hy.2).sub (hasDerivAt_id y)).const_mul (c ^ 2))
    have h := h1.sub h2
    simp only [hf'def]
    convert h using 1
    ring
  have hcont : ContinuousOn f (Ico 0 1) := by
    intro y hy
    have hy1 : y < 1 := hy.2
    refine (((continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul ((continuousAt_logGain hy1).sub continuousAt_id))).sub
      ?_).continuousWithinAt
    exact (continuousAt_logGain (hcy y hy.1 hy1)).comp (continuousAt_const.mul continuousAt_id)
  have hpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f' y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy.1
    have h1 : (0 : ℝ) < 1 - y := by linarith [hy.2]
    have h2 : (0 : ℝ) < 1 - c * y := by linarith [hcy y hy.1.le hy.2]
    simp only [hf'def]
    have key : c + c ^ 2 * ((1 - y)⁻¹ - 1) - c * (1 - c * y)⁻¹
        = c ^ 2 * y ^ 2 * (1 - c) / ((1 - y) * (1 - c * y)) := by
      field_simp
      ring
    rw [key]
    have : 0 ≤ c ^ 2 * y ^ 2 * (1 - c) :=
      mul_nonneg (by positivity) (by linarith)
    positivity
  have h := nonneg_of_deriv (f := f) (f' := f') (by simp [hfdef, logGain_zero]) hcont hderiv hpos
    hd hd'
  simp only [hfdef, sub_nonneg] at h
  linarith


/-- `y ≤ E(y)`, the crudest form of the gain. -/
theorem self_le_logGain {d : ℝ} (hd' : d < 1) : d ≤ logGain d := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - d by linarith)
  rw [logGain]
  linarith

/-- `E(cy) ≤ c E(y)` for `0 ≤ c ≤ 1`: the proportion on the scale of `t` is at least the
proportion on the scale of the dilation.  Used in `eq:tail3`. -/
@[blueprint "lem_log_gain_mul_le_mul"]
theorem logGain_mul_le_mul {c d : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d < 1) :
    logGain (c * d) ≤ c * logGain d := by
  have h1 := logGain_mul_le hc' hd hd'
  have h2 := self_le_logGain hd'
  nlinarith [mul_nonneg hc (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c) (by linarith :
    (0 : ℝ) ≤ logGain d - d))]

end PartitionParityEtaPowers.Exponents
