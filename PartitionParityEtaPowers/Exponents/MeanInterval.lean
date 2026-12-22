/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import PartitionParityEtaPowers.Exponents.MinimizerWindows

/-!
# The interval lemma on the double-logarithmic scale

`lem:interval` bounds `log H(Z^w)` from below across a whole interval of exponents `w`.
On the scale of `t`, where the cutoff is `exp (exp t)`, this becomes a lower bound for the
rate at every point of an interval to the right of `t`, which is the form `eq:mean-interval`
used in the proof of `th:means`.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Filter MeasureTheory Real Set
open scoped Topology

/-- `eq:mean-interval`: if the rate at `t` falls below `ρ`, then there is a single cutoff
`u` in `[3 - 2ρ, 2ρ]` from which the rate stays above `1/2 + g_ρ(u)/w` across the whole
interval `u ≤ w ≤ 2ρ` of dilations. -/
@[blueprint "lem_mean_interval"]
theorem meanInterval (hc : CrudeCountBound smallerCount) {ρ C₃ : ℝ} (hC₃ : 0 < C₃)
    (hρ : 3 / 4 < ρ) (hρ' : ρ < 1) (hint : IntervalCountBound ρ C₃ smallerCount)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, minimumRate t < ρ - ε →
      ∃ u ∈ Icc (3 - 2 * ρ) (2 * ρ), ∀ w ∈ Icc u (2 * ρ),
        1 / 2 + gridHeight ρ u / w - ε ≤ minimumRate (t + Real.log w) := by
  obtain ⟨Z₀, hZ₀, hmain⟩ := hint
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (eventual_count_pos hc)
  filter_upwards [cutoff_tendsto.eventually (eventually_ge_atTop (max Z₀ X₁)),
    eventually_ge_atTop (20 * C₃ / ε), eventually_ge_atTop (8 * C₃ / ε),
    eventually_gt_atTop (0 : ℝ)] with t hX h20 h8 htpos hlt
  have hXpos : (0 : ℝ) < exp (exp t) := exp_pos _
  have hX1 : (1 : ℝ) < exp (exp t) := Real.one_lt_exp_iff.mpr (exp_pos t)
  have hlogX : Real.log (exp (exp t)) = exp t := Real.log_exp _
  have hlogXpos : 0 < Real.log (exp (exp t)) := by rw [hlogX]; exact exp_pos t
  have hloglogX : Real.log (Real.log (exp (exp t))) = t := by rw [hlogX, Real.log_exp]
  have hposX : 0 < smallerCount (exp (exp t)) := hX₁ _ ((le_max_right Z₀ X₁).trans hX)
  -- The rate at `t` is below `ρ - ε`, so the count is below the threshold of `lem:interval`.
  have hη : 20 * (C₃ / Real.log (Real.log (exp (exp t)))) ≤ ε := by
    rw [hloglogX, show 20 * (C₃ / t) = 20 * C₃ / t by ring, div_le_iff₀ htpos]
    linarith [(div_le_iff₀ hε).mp h20]
  have hcount : (smallerCount (exp (exp t)) : ℝ) <
      exp (exp t) ^ (ρ - 20 * (C₃ / Real.log (Real.log (exp (exp t))))) := by
    rw [← Real.log_lt_log_iff (by exact_mod_cast hposX) (Real.rpow_pos_of_pos hXpos _),
      Real.log_rpow hXpos]
    have hrate : Real.log (smallerCount (exp (exp t)) : ℝ) / Real.log (exp (exp t)) < ρ - ε := by
      simpa [minimumRate_eq_exponentAt hposX, exponentAt] using hlt
    have := (div_lt_iff₀ hlogXpos).mp hrate
    nlinarith [hlogXpos]
  obtain ⟨u, hu, hbound⟩ := hmain _ ((le_max_left Z₀ X₁).trans hX) hcount
  refine ⟨u, hu, fun w hw ↦ ?_⟩
  have hu1 : 1 < u := by linarith [hu.1]
  have hw1 : 1 < w := lt_of_lt_of_le hu1 hw.1
  have hwpos : 0 < w := by linarith
  -- The dilated cutoff is the cutoff at the translated time.
  have hcut : exp (exp (t + Real.log w)) = exp (exp t) ^ w := by
    rw [Real.rpow_def_of_pos hXpos, hlogX, Real.exp_add, Real.exp_log hwpos, mul_comm]
  have hXw : exp (exp t) ≤ exp (exp t) ^ w := by
    calc exp (exp t) = exp (exp t) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_left_iff hX1 |>.mpr hw1.le
  have hposXw : 0 < smallerCount (exp (exp (t + Real.log w))) := by
    rw [hcut]
    exact hX₁ _ (((le_max_right Z₀ X₁).trans hX).trans hXw)
  have hlogXw : Real.log (exp (exp t) ^ w) = w * Real.log (exp (exp t)) :=
    Real.log_rpow hXpos w
  have hrate : minimumRate (t + Real.log w) =
      Real.log (smallerCount (exp (exp t) ^ w) : ℝ) / (w * Real.log (exp (exp t))) := by
    rw [minimumRate_eq_exponentAt hposXw, exponentAt, hcut, hlogXw]
  rw [hrate, le_div_iff₀ (by positivity)]
  have hkey := hbound w hw
  have hηpos : 0 < C₃ / Real.log (Real.log (exp (exp t))) := by
    rw [hloglogX]; positivity
  have hη8 : 8 * (C₃ / Real.log (Real.log (exp (exp t)))) ≤ ε := by
    rw [hloglogX, show 8 * (C₃ / t) = 8 * C₃ / t by ring, div_le_iff₀ htpos]
    linarith [(div_le_iff₀ hε).mp h8]
  have hgoal : (1 / 2 + gridHeight ρ u / w - ε) * (w * Real.log (exp (exp t))) ≤
      (w / 2 + gridHeight ρ u - 8 * (C₃ / Real.log (Real.log (exp (exp t))))) *
        Real.log (exp (exp t)) := by
    have hfac : (1 / 2 + gridHeight ρ u / w - ε) * w ≤
        w / 2 + gridHeight ρ u - 8 * (C₃ / Real.log (Real.log (exp (exp t)))) := by
      have hdiv : gridHeight ρ u / w * w = gridHeight ρ u := div_mul_cancel₀ _ hwpos.ne'
      nlinarith [hη8, hw1]
    calc (1 / 2 + gridHeight ρ u / w - ε) * (w * Real.log (exp (exp t)))
        = ((1 / 2 + gridHeight ρ u / w - ε) * w) * Real.log (exp (exp t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfac hlogXpos.le
  exact hgoal.trans hkey

end PartitionParityEtaPowers.Exponents
