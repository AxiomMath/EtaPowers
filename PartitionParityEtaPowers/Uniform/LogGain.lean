/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF

/-! # Inversion of the logarithmic shift count -/

public section

namespace PartitionParityEtaPowers

open Filter Real

/-- `th:comparison`: absorb the deletion error before rescaling the real cutoff. -/
@[blueprint "lem_uniform_log_gain"]
theorem uniformBound_of_logShift (H : ℝ → ℕ) {b B L κ : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hL : 0 < L) (hκ : 0 < κ) (h : ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∃ a : ℝ, 1 ≤ a ∧ κ * Real.log Y / 4 ≤ a ∧
      b * Y ^ 2 / (Real.log Y) ^ 2 ≤ B * (Real.sqrt Y * Real.log (Real.log Y) /
        (Real.sqrt a * Real.log Y) * H (L * Y ^ 2) + Y ^ (3 / 2 : ℝ) / Real.sqrt a)) :
    UniformBound H := by
  let c := b * √κ / (4 * B * L ^ (3 / 4 : ℝ))
  have hsmall : ∀ᶠ Y : ℝ in atTop, (log Y) ^ 2 ≤ b / (2 * B) * √Y := by
    have ho := isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (1 / 2 : ℝ))
    filter_upwards [ho.bound (show 0 < b / (2 * B) by positivity)] with Y hY
    simpa only [rpow_ofNat, ← sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sqrt_nonneg _)] using hY
  have hlarge : ∀ᶠ Y : ℝ in atTop, c * uniformScale (L * Y ^ 2) ≤ H (L * Y ^ 2) := by
    filter_upwards [eventually_atTop.2 h, eventually_gt_atTop (exp 1),
      eventually_ge_atTop (1 / L), hsmall] with Y hcount hY hLY hsmallY
    obtain ⟨a, ha, hκa, hcount⟩ := hcount
    have hYpos : 0 < Y := (exp_pos _).trans hY
    have hlog : 1 < log Y := (lt_log_iff_exp_lt hYpos).2 hY
    have hlogpos : 0 < log Y := zero_lt_one.trans hlog
    have hloglog : 0 < log (log Y) := log_pos hlog
    have hapos : 0 < a := zero_lt_one.trans_le ha
    have hpow : Y ^ (3 / 2 : ℝ) * √Y = Y ^ 2 := by
      rw [sqrt_eq_rpow, ← rpow_add hYpos]
      norm_num
    -- The error consumes at most half of the lower bound.
    have herr : B * (Y ^ (3 / 2 : ℝ) / √a) ≤ b * Y ^ 2 / (log Y) ^ 2 / 2 := calc
      _ ≤ B * Y ^ (3 / 2 : ℝ) := by
        have hs : 1 ≤ √a := by simpa only [sqrt_one] using sqrt_le_sqrt ha
        exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hs) hB.le
      _ ≤ _ := by
        rw [div_div, le_div_iff₀ (by positivity)]
        calc
          B * Y ^ (3 / 2 : ℝ) * ((log Y) ^ 2 * 2) =
              (log Y) ^ 2 * (2 * B * Y ^ (3 / 2 : ℝ)) := by ring
          _ ≤ (b / (2 * B) * √Y) * (2 * B * Y ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hsmallY (by positivity)
          _ = b * Y ^ 2 := by
            rw [← hpow]
            field_simp
    have hmain : b * Y ^ 2 / (log Y) ^ 2 / 2 ≤
        B * (√Y * log (log Y) / (√a * log Y) * H (L * Y ^ 2)) := by
      rw [mul_add] at hcount
      linarith only [hcount, herr]
    have hinvert : b * Y ^ (3 / 2 : ℝ) * √a / (2 * B * log Y * log (log Y)) ≤
        (H (L * Y ^ 2) : ℝ) := by
      calc
        _ = (b * Y ^ 2 / (log Y) ^ 2 / 2) / (B * (√Y * log (log Y) / (√a * log Y))) := by
          rw [← hpow]
          field_simp
        _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using hmain)
    have hshift : √κ * √(log Y) / 2 ≤ √a := by
      have hfour : √(4 : ℝ) = 2 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)
      simpa only [sqrt_div (show 0 ≤ κ * log Y by positivity), sqrt_mul hκ.le, hfour]
        using sqrt_le_sqrt hκa
    have hgain : b * √κ * Y ^ (3 / 2 : ℝ) / (4 * B * (√(log Y) * log (log Y))) ≤
        (H (L * Y ^ 2) : ℝ) := by
      calc
        _ = b * Y ^ (3 / 2 : ℝ) * (√κ * √(log Y) / 2) / (2 * B * log Y * log (log Y)) := by
          rw [show 2 * B * log Y * log (log Y) = 2 * B * (√(log Y)) ^ 2 * log (log Y) by
            rw [sq_sqrt hlogpos.le]]
          field_simp
          ring
        _ ≤ _ := (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hshift (by positivity)) (by positivity)).trans hinvert
    -- Compare the log factors at the two cutoffs and rescale the power exactly.
    have hle : Y ≤ L * Y ^ 2 := by
      have hLY' : 1 ≤ L * Y := by simpa only [mul_comm] using (div_le_iff₀ hL).1 hLY
      simpa only [one_mul, pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hLY' hYpos.le
    have hlogle := log_le_log hYpos hle
    have hloglogle := log_le_log hlogpos hlogle
    have hdenom := mul_le_mul (sqrt_le_sqrt hlogle) hloglogle hloglog.le (sqrt_nonneg _)
    have hrescale : (L * Y ^ 2) ^ (3 / 4 : ℝ) = L ^ (3 / 4 : ℝ) * Y ^ (3 / 2 : ℝ) := by
      rw [mul_rpow hL.le (sq_nonneg Y), ← rpow_natCast Y 2, ← rpow_mul hYpos.le]
      norm_num
    have hlogLarge := hlogpos.trans_le hlogle
    have hloglogLarge := hloglog.trans_le hloglogle
    dsimp [c, uniformScale]
    rw [hrescale]
    calc
      _ = b * √κ * Y ^ (3 / 2 : ℝ) /
          (4 * B * (√(log (L * Y ^ 2)) * log (log (L * Y ^ 2)))) := by
        field_simp
      _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hdenom (by positivity))).trans hgain
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlarge
  -- Invert the cutoff for every sufficiently large real X.
  refine ⟨c, by dsimp [c]; positivity, L * (max T 0) ^ 2, ?_⟩
  intro X hX
  have hXpos : 0 ≤ X := (show 0 ≤ L * (max T 0) ^ 2 by positivity).trans hX
  have hsq : (max T 0) ^ 2 ≤ X / L := (le_div_iff₀ hL).2 (by simpa only [mul_comm] using hX)
  have hY : T ≤ √(X / L) := (le_max_left T 0).trans (by
    simpa only [sqrt_sq (le_max_right T 0)] using sqrt_le_sqrt hsq)
  have heq : L * √(X / L) ^ 2 = X := by
    rw [sq_sqrt (div_nonneg hXpos hL.le)]
    field_simp
  simpa only [heq] using hT _ hY

end PartitionParityEtaPowers
