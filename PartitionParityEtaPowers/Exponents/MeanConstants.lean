/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PartitionParityEtaPowers.Exponents

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.Ring.RingNF

/-! # Numerical estimates for the lower mean bounds -/

public section

open MeasureTheory

namespace PartitionParityEtaPowers.Exponents

/-- The strict decimal lower bound in `th:means`, certified by rational bounds on the radicals. -/
theorem minimumMeanGain_numeric :
    0.79059 < Real.sqrt (5 / 8) + generalDensityBound *
      (goldenExponent + 5 / (8 * goldenExponent) - 2 * Real.sqrt (5 / 8)) := by
  have ha₁ : 0.7905694 < Real.sqrt (5 / 8) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ha₂ : Real.sqrt (5 / 8) < 0.7905695 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hR₁ : 0.8090169 < goldenExponent := by
    have h : 2.2360676 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    unfold goldenExponent
    linarith
  have hR₂ : goldenExponent < 0.8090171 := by
    have h : Real.sqrt 5 < 2.2360684 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    unfold goldenExponent
    linarith
  have hRpos : 0 < goldenExponent := by linarith
  have hden : 0 < goldenExponent * (2 * goldenExponent - 1 / 2) :=
    mul_pos hRpos (by linarith)
  have hdensity : generalDensityBound =
      (goldenExponent - 3 / 4) / (goldenExponent * (2 * goldenExponent - 1 / 2)) := by
    have h : 1 + 2 * goldenExponent * intervalProportion = 2 * goldenExponent - 1 / 2 := by
      unfold intervalProportion
      field_simp [hRpos.ne']
      ring
    rw [generalDensityBound, h, intervalProportion, div_div]
  have hd : 0.065 < generalDensityBound := by
    rw [hdensity]
    calc
      _ < (0.0590169 : ℝ) / (0.8090171 * (2 * 0.8090171 - 1 / 2)) := by norm_num
      _ ≤ 0.0590169 / (goldenExponent * (2 * goldenExponent - 1 / 2)) :=
        div_le_div_of_nonneg_left (by norm_num) hden
          (mul_le_mul hR₂.le (by linarith) (by linarith) (by norm_num))
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hden.le
  have hdiv : (5 : ℝ) / (8 * 0.8090171) ≤ 5 / (8 * goldenExponent) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hRpos)
      (mul_le_mul_of_nonneg_left hR₂.le (by norm_num))
  have hgain : 0.0004 < goldenExponent + 5 / (8 * goldenExponent) - 2 * Real.sqrt (5 / 8) := by
    calc
      _ < (0.8090169 : ℝ) + 5 / (8 * 0.8090171) - 2 * 0.7905695 := by norm_num
      _ ≤ _ := by linarith
  calc
    _ < (0.7905694 : ℝ) + 0.065 * 0.0004 := by norm_num
    _ ≤ _ := add_le_add ha₁.le (mul_le_mul hd.le hgain.le (by norm_num) (by linarith))

/-- Right-endpoint rectangle bounds for the four adjacent intervals in `th:means`. -/
theorem antitone_tailIntegral_ge (G : ℝ → ℝ) (hG : Antitone G)
    (h₁ : 1 / 3 ≤ G 0.8026) (h₂ : 1 / 4 ≤ G 0.8046)
    (h₃ : 1 / 5 ≤ G 0.8058) (h₄ : 1 / 6 ≤ G 0.8065) :
    0.00209 ≤ ∫ z in (0.7989 : ℝ)..0.8065, G z := by
  have hint (a b : ℝ) : IntervalIntegrable G volume a b := hG.intervalIntegrable
  have hrectangle {a b c : ℝ} (hab : a ≤ b) (hc : c ≤ G b) :
      (b - a) * c ≤ ∫ z in a..b, G z := by
    calc
      _ = ∫ _ in a..b, c := by simp [intervalIntegral.integral_const]
      _ ≤ _ := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b)
        (fun _ hz ↦ hc.trans (hG hz.2))
  have h₁' := hrectangle (a := 0.7989) (by norm_num) h₁
  have h₂' := hrectangle (a := 0.8026) (by norm_num) h₂
  have h₃' := hrectangle (a := 0.8046) (by norm_num) h₃
  have h₄' := hrectangle (a := 0.8058) (by norm_num) h₄
  calc
    _ = (0.8026 - 0.7989) * (1 / 3) + (0.8046 - 0.8026) * (1 / 4) +
        (0.8058 - 0.8046) * (1 / 5) + (0.8065 - 0.8058) * (1 / 6) := by norm_num
    _ ≤ (∫ z in (0.7989 : ℝ)..0.8026, G z) + (∫ z in (0.8026 : ℝ)..0.8046, G z) +
        (∫ z in (0.8046 : ℝ)..0.8058, G z) + (∫ z in (0.8058 : ℝ)..0.8065, G z) :=
      add_le_add (add_le_add (add_le_add h₁' h₂') h₃') h₄'
    _ = _ := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hint 0.7989 0.8026) (hint 0.8026 0.8046),
        intervalIntegral.integral_add_adjacent_intervals (hint 0.7989 0.8046) (hint 0.8046 0.8058),
        intervalIntegral.integral_add_adjacent_intervals (hint 0.7989 0.8058) (hint 0.8058 0.8065)]

/-- The baseline plus the weighted contribution of the four rectangles in `th:means`. -/
theorem refinedMean_constant : (0.7989 : ℝ) + (17 / 27) * 0.00209 = 2160583 / 2700000 := by
  norm_num

end PartitionParityEtaPowers.Exponents
