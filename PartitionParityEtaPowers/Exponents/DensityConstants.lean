/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import PartitionParityEtaPowers.Exponents

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Values of the density function of `th:density`

The exponent `ρ` enters `densityFn` through `betaRho`, and the manuscript quotes the four
values recorded here: the limit `(23 - 8√5)/33` at the golden exponent, which is the
constant of `th:dilation` (1.3), and the values at `4/5`, `0.79` and `0.809`.
-/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers

open Real

/-- Rational bounds for `√5`, used in each constant evaluation. -/
private theorem sqrt_five_bounds : 2.2360679 < √5 ∧ √5 < 2.2360681 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private theorem sqrt_five_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- At the golden exponent the proportion is `1 - R`, the intercept of the interval lemma
(the second intercept of Figure 2). -/
@[blueprint "lem_beta_golden"]
theorem betaRho_goldenExponent : betaRho goldenExponent = 1 - goldenExponent := by
  obtain ⟨hlo, _⟩ := sqrt_five_bounds
  have hs := sqrt_five_sq
  have hR : goldenExponent = (1 + √5) / 4 := rfl
  have hden : (4 * goldenExponent - 2) * (4 * goldenExponent - 3) = 7 - 3 * √5 := by
    rw [hR]; linear_combination hs
  have hnum : 8 * goldenExponent ^ 2 - 20 * goldenExponent + 11 = 9 - 4 * √5 := by
    rw [hR]; linear_combination (1 / 2 : ℝ) * hs
  have hdpos : (0 : ℝ) < 7 - 3 * √5 := by linarith
  have hquot : (8 * goldenExponent ^ 2 - 20 * goldenExponent + 11) /
      ((4 * goldenExponent - 2) * (4 * goldenExponent - 3)) = 1 - goldenExponent := by
    rw [hnum, hden, div_eq_iff hdpos.ne', hR]
    linear_combination (-3 / 4 : ℝ) * hs
  rw [betaRho, hquot, min_eq_right (by rw [hR]; linarith)]

/-- The value of `densityFn` at the golden exponent, which is the constant of
`th:dilation` (1.3).  The second covering of `prop:cover` is the operative one. -/
@[blueprint "lem_density_golden"]
theorem densityFn_goldenExponent : densityFn goldenExponent = (23 - 8 * √5) / 33 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hs := sqrt_five_sq
  have hR : goldenExponent = (1 + √5) / 4 := rfl
  have hbeta := betaRho_goldenExponent
  -- The first covering contracts: `Ψβ ≤ 1`, so `coverD2` takes its first branch.
  have hPsiBeta : 2 * goldenExponent * (1 - goldenExponent) = (√5 - 1) / 4 := by
    rw [hR]; linear_combination (-1 / 8 : ℝ) * hs
  have hle1 : 2 * goldenExponent * betaRho goldenExponent ≤ 1 := by
    rw [hbeta, hPsiBeta]; linarith
  have hsq : 2 * goldenExponent * (1 - goldenExponent) ^ 2 = (√5 - 2) / 4 := by
    rw [hR]; linear_combination ((√5 - 5) / 32 : ℝ) * hs
  have hden : 3 - 2 * goldenExponent - 2 * goldenExponent * (1 - goldenExponent) ^ 2
      = (12 - 3 * √5) / 4 := by rw [hsq, hR]; ring
  have hnum : (3 - 2 * goldenExponent) * (1 - goldenExponent)
      - 2 * goldenExponent * (1 - goldenExponent) ^ 2 = (12 - 5 * √5) / 4 := by
    rw [hsq, hR]; linear_combination (1 / 8 : ℝ) * hs
  have hdpos : (0 : ℝ) < (12 - 3 * √5) / 4 := by linarith
  have hd2 : coverD2 (3 - 2 * goldenExponent) (2 * goldenExponent) (betaRho goldenExponent)
      = (23 - 8 * √5) / 33 := by
    rw [coverD2, if_pos hle1, hbeta, hnum, hden,
      div_eq_div_iff hdpos.ne' (by norm_num : (33 : ℝ) ≠ 0)]
    linear_combination (-6 : ℝ) * hs
  -- The first covering gives the smaller constant, so the maximum is the second.
  have hfirst : betaRho goldenExponent / (1 + 2 * goldenExponent * betaRho goldenExponent)
      = (3 - √5) / (3 + √5) := by
    rw [hbeta, hPsiBeta, show 1 - goldenExponent = (3 - √5) / 4 by rw [hR]; ring,
      div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [densityFn, hd2, hfirst, max_eq_right]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 + √5)]
  nlinarith [hs, hlo]

/-- `d(4/5) = 3/10`, the value quoted in `th:density`.  Here `β = 1/2` and the second
covering wins. -/
@[blueprint "lem_density_four_fifths"]
theorem densityFn_four_fifths : densityFn (4 / 5) = 3 / 10 := by
  have hbeta : betaRho (4 / 5 : ℝ) = 1 / 2 := by rw [betaRho]; norm_num
  rw [densityFn, hbeta, coverD2, if_pos (by norm_num)]
  norm_num

/-- `d(0.79) = 50/129`, the value quoted in `th:density`.  Here `β = 1`, the second covering
is unavailable, and the first covering gives the constant. -/
@[blueprint "lem_density_seventy_nine"]
theorem densityFn_seventy_nine : densityFn 0.79 = 50 / 129 := by
  have hbeta : betaRho (0.79 : ℝ) = 1 := by
    rw [betaRho, min_eq_left (by rw [le_div_iff₀ (by norm_num)]; norm_num)]
  rw [densityFn, hbeta, coverD2, if_neg (by norm_num)]
  norm_num

/-- `d(0.809) > 0.1552`, the bound quoted in `th:density`. -/
@[blueprint "lem_density_point_eight_zero_nine"]
theorem densityFn_point_eight_zero_nine : 0.1552 < densityFn 0.809 := by
  have hbeta : betaRho (0.809 : ℝ) = 6981 / 36462 := by
    rw [betaRho, min_eq_right (by norm_num)]; norm_num
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [hbeta, coverD2, if_pos (by norm_num)]
  norm_num

end PartitionParityEtaPowers
