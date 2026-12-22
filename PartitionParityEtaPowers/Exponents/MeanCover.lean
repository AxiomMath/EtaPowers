/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Exponents.MeanProportion
public import PartitionParityEtaPowers.Exponents.MeanTails
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PartitionParityEtaPowers.Exponents.DistributionTests
import PartitionParityEtaPowers.Exponents.GridTailTests
import PartitionParityEtaPowers.Exponents.LogPade
import PartitionParityEtaPowers.Exponents.MeanInterval
import PartitionParityEtaPowers.Exponents.MinimizerWindows

/-!
# The three tail inequalities of §10.5

`MeanIntervalAt x uL` is the form of `lem:interval` used in §10.5: whenever the rate at `t`
falls below `x`, the interval of dilations starts at some `u ≥ uL` and the rate stays above
`1/2 + g_x(u)/w` across `[u, 2x]`.  For `L = 1` the bound `uL = 3 - 2x` is immediate from
`eq:mean-interval`; for `L < 1` the hypothesis `Λ ≤ L` sharpens it to
`uL = (1 - x)/(2(L - 3/4))`, which is `meanIntervalAt_of_upperExponent_le`.

From it the section derives three inequalities for the tail `G(z) = ν[z, ∞)` of a weak
occupation limit: `eq:tail1` from the occupation test at the single translate `log 2x`, and
`eq:tail2` and `eq:tail3` by running `lem:cover` against the initial segment of the interval
of dilations on which the bound stays above the level in question.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Filter MeasureTheory Real Set
open scoped Topology BoundedContinuousFunction

/-- The form of `lem:interval` used in §10.5, with `uL` a lower bound for the left endpoint
of the interval of dilations. -/
@[blueprint "def_mean_interval_at"]
def MeanIntervalAt (x uL : ℝ) : Prop :=
  ∀ ξ > (0 : ℝ), ∀ᶠ t : ℝ in atTop, minimumRate t < x - ξ →
    ∃ u, max (3 - 2 * x) (uL - ξ) ≤ u ∧ u ≤ 2 * x ∧
      ∀ w ∈ Icc u (2 * x), 1 / 2 + gridHeight x u / w - ξ ≤ minimumRate (t + Real.log w)

/-- An upper limit `Λ ≤ L` for the rate holds eventually, up to any slack. -/
theorem eventually_minimumRate_lt {L ε : ℝ} (hε : 0 < ε)
    (hL : upperExponent smallerCount ≤ L) : ∀ᶠ t in atTop, minimumRate t < L + ε := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (exponentAt smallerCount) :=
    ⟨1, (eventually_gt_atTop (1 : ℝ)).mono fun _ h ↦ (exponentAt_smallerCount_bounds h).2⟩
  have hlim : limsup (exponentAt smallerCount) atTop < L + ε := by
    have : upperExponent smallerCount = limsup (exponentAt smallerCount) atTop := rfl
    rw [this] at hL
    linarith
  filter_upwards [cutoff_tendsto.eventually (eventually_lt_of_limsup_lt hlim hb)] with t ht
  rwa [minimumRate_eq_cutoff]

/-- Shrinking the slack in the denominator costs at most the slack itself. -/
private theorem pade_shift {c A ε δ : ℝ} (hc : 0 < c) (hA : 0 < A) (hδ : 0 < δ)
    (hbnd : c * δ ≤ ε * A ^ 2) : c / (2 * A) - c / (2 * (A + 2 * δ)) ≤ ε := by
  have hB : 0 < A + 2 * δ := by linarith
  have hAne : A ≠ 0 := hA.ne'
  have hBne : A + 2 * δ ≠ 0 := hB.ne'
  have hεpos : 0 < ε := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 0 < c * δ := mul_pos hc hδ
    have h2 : 0 ≤ -ε * A ^ 2 := mul_nonneg (neg_nonneg.mpr hcon) (sq_nonneg A)
    nlinarith
  have heq : c / (2 * A) - c / (2 * (A + 2 * δ)) = c * δ / (A * (A + 2 * δ)) := by
    field_simp
    ring
  rw [heq, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hεpos.le hA.le) hδ.le]

/-- For `L = 1` the interval lemma already starts at `3 - 2x`. -/
@[blueprint "lem_mean_interval_at_base"]
theorem meanIntervalAt_base (hc : CrudeCountBound smallerCount) {x C₃ : ℝ} (hC₃ : 0 < C₃)
    (hx : 3 / 4 < x) (hx' : x < 1) (hint : IntervalCountBound x C₃ smallerCount) :
    MeanIntervalAt x (3 - 2 * x) := by
  intro ξ hξ
  filter_upwards [meanInterval hc hC₃ hx hx' hint hξ] with t ht hlt
  obtain ⟨u, hu, hbound⟩ := ht hlt
  exact ⟨u, max_le hu.1 (by linarith [hu.1]), hu.2, hbound⟩

/-- For `L < 1` the upper limit `Λ ≤ L` pushes the left endpoint of the interval of
dilations out to `(1 - x)/(2(L - 3/4))`. -/
@[blueprint "lem_mean_interval_at_lambda"]
theorem meanIntervalAt_of_upperExponent_le (hc : CrudeCountBound smallerCount)
    {x C₃ L : ℝ} (hC₃ : 0 < C₃) (hx : 3 / 4 < x) (hx' : x < 1)
    (hint : IntervalCountBound x C₃ smallerCount)
    (hL : 3 / 4 < L) (hLle : upperExponent smallerCount ≤ L) :
    MeanIntervalAt x ((1 - x) / (2 * (L - 3 / 4))) := by
  intro ξ hξ
  have hA : 0 < L - 3 / 4 := by linarith
  have hxpos : 0 < 1 - x := by linarith
  set ξ' := min ξ (ξ * (L - 3 / 4) ^ 2 / (1 - x)) with hξ'def
  have hξ' : 0 < ξ' := lt_min hξ (by positivity)
  have hξ'ξ : ξ' ≤ ξ := min_le_left _ _
  have hbnd : (1 - x) * ξ' ≤ ξ * (L - 3 / 4) ^ 2 := by
    have h := min_le_right ξ (ξ * (L - 3 / 4) ^ 2 / (1 - x))
    rw [← hξ'def] at h
    calc (1 - x) * ξ' ≤ (1 - x) * (ξ * (L - 3 / 4) ^ 2 / (1 - x)) :=
          mul_le_mul_of_nonneg_left h hxpos.le
      _ = ξ * (L - 3 / 4) ^ 2 := by field_simp
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_minimumRate_lt hξ' hLle)
  filter_upwards [meanInterval hc hC₃ hx hx' hint hξ', eventually_ge_atTop M] with t ht htM hlt
  obtain ⟨u, hu, hbound⟩ := ht (lt_of_lt_of_le hlt (by linarith))
  have hu1 : 1 < u := by linarith [hu.1]
  have hupos : 0 < u := by linarith
  have hw := hbound u ⟨le_rfl, hu.2⟩
  have hid : 1 / 2 + gridHeight x u / u = 3 / 4 + (1 - x) / (2 * u) := by
    unfold gridHeight
    field_simp
    ring
  rw [hid] at hw
  have hupper : minimumRate (t + Real.log u) < L + ξ' :=
    hM _ (by linarith [Real.log_nonneg hu1.le])
  have hkey : (1 - x) / (2 * u) < L - 3 / 4 + 2 * ξ' := by linarith
  have hB : (0 : ℝ) < L - 3 / 4 + 2 * ξ' := by linarith
  have hstep1 : (1 - x) / (2 * (L - 3 / 4 + 2 * ξ')) < u := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * u)] at hkey
    linarith
  have hstep2 : (1 - x) / (2 * (L - 3 / 4)) - (1 - x) / (2 * (L - 3 / 4 + 2 * ξ')) ≤ ξ :=
    pade_shift hxpos hA hξ' hbnd
  refine ⟨u, max_le hu.1 (by linarith), hu.2, fun w hw' ↦ ?_⟩
  linarith [hbound w hw']

section Cover

variable {x uL : ℝ}

/-- `log (2x) - log u = E(d)` with `d = 1 - u/(2x)`. -/
private theorem log_sub_log_eq_logGain {u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    Real.log (2 * x) - Real.log u = logGain (coverDepth x u) := by
  rw [logGain, coverDepth, show (1 : ℝ) - (1 - u / (2 * x)) = u / (2 * x) by ring,
    Real.log_div hu.ne' (by positivity)]
  ring

/-- `1 - (1 - Π) d = (u + Π(2x - u))/(2x)`: the right endpoint of the initial segment. -/
private theorem one_sub_mul_coverDepth (hx : x ≠ 0) (u P : ℝ) :
    1 - (1 - P) * coverDepth x u = (u + P * (2 * x - u)) / (2 * x) := by
  have hxne : x ≠ 0 := hx
  rw [coverDepth]
  field_simp [hxne]
  ring

/-- The measure of the part of `[t + log u, t + log 2x]` on which the rate stays above a
level, bounded below by the length of the initial segment supplied by the interval lemma. -/
private theorem measureReal_initial_segment {t u W B : ℝ} (hu : 0 < u) (hW : u ≤ W)
    (hW2 : W ≤ 2 * x)
    (hseg : ∀ w ∈ Icc u W, B ≤ minimumRate (t + Real.log w)) :
    Real.log W - Real.log u ≤
      volume.real (minimumRate ⁻¹' Ici B ∩ Icc (t + Real.log u) (t + Real.log (2 * x))) := by
  have hWpos : 0 < W := lt_of_lt_of_le hu hW
  have hlogW : Real.log u ≤ Real.log W := Real.log_le_log hu hW
  have hlog2 : Real.log W ≤ Real.log (2 * x) := Real.log_le_log hWpos hW2
  have hsub : Icc (t + Real.log u) (t + Real.log W) ⊆
      minimumRate ⁻¹' Ici B ∩ Icc (t + Real.log u) (t + Real.log (2 * x)) := by
    intro s hs
    have hw'pos : 0 < Real.exp (s - t) := Real.exp_pos _
    have hst : s = t + Real.log (Real.exp (s - t)) := by rw [Real.log_exp]; ring
    have hw'1 : u ≤ Real.exp (s - t) := by
      rw [← Real.exp_log hu]
      exact Real.exp_le_exp.mpr (by linarith [hs.1])
    have hw'2 : Real.exp (s - t) ≤ W := by
      rw [← Real.exp_log hWpos]
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    refine ⟨?_, hs.1, by linarith [hs.2]⟩
    have := hseg _ ⟨hw'1, hw'2⟩
    rw [← hst] at this
    exact mem_Ici.mpr this
  have hfin : volume (minimumRate ⁻¹' Ici B ∩ Icc (t + Real.log u) (t + Real.log (2 * x)))
      ≠ ⊤ := ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono inter_subset_right)
  have hmono := measureReal_mono hsub hfin
  have hvol : volume.real (Icc (t + Real.log u) (t + Real.log W))
      = Real.log W - Real.log u := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rwa [hvol] at hmono

/-- The covering hypothesis of `translateCoverTest` at the level `x - ξ`, produced from the
interval lemma.  This is the geometric content of `eq:tail2`. -/
private theorem cover_level_self (hx : 3 / 4 < x) (hx' : x < 1)
    (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2) (hR : 4 * x ^ 2 - 2 * x - 1 ≤ 0)
    {ξ : ℝ} (hξ : 0 < ξ) (hξL : ξ < uL) (hmi : MeanIntervalAt x uL) :
    ∀ᶠ t in atTop, minimumRate t < x - ξ →
      x - ξ ≤ minimumRate (t + Real.log (2 * x)) ∨
        ∃ w ∈ Ico t (t + Real.log (2 * x)),
          kappaTwo x (uL - ξ) * (t + Real.log (2 * x) - w) ≤
            volume.real (minimumRate ⁻¹' Ici (x - ξ) ∩ Icc w (t + Real.log (2 * x))) := by
  have hx0 : (0 : ℝ) < x := by linarith
  filter_upwards [hmi ξ hξ] with t ht hlt
  obtain ⟨u, hu, hu2, hbound⟩ := ht hlt
  have hu3 : 3 - 2 * x ≤ u := le_trans (le_max_left _ _) hu
  have huL' : uL - ξ ≤ u := le_trans (le_max_right _ _) hu
  have hu1 : 1 < u := by linarith
  have hupos : 0 < u := by linarith
  rcases eq_or_lt_of_le hu2 with heq | hlt2
  · left
    subst heq
    have hw := hbound (2 * x) ⟨le_rfl, le_rfl⟩
    have hgx : gridHeight x (2 * x) = 1 / 2 := by unfold gridHeight; ring
    rw [hgx] at hw
    have hb : x - 1 / 2 ≤ 1 / 2 / (2 * x) := by
      have hR' : 4 * x ^ 2 - 2 * x - 1 ≤ 0 := hR
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hR']
    linarith
  · right
    have hPpos : 0 ≤ kappaOne x u := kappaOne_nonneg hx.le (by linarith) hA hlt2
    have hP1 : kappaOne x u ≤ 1 := kappaOne_le_one
    set W := u + kappaOne x u * (2 * x - u) with hWdef
    have hWu : u ≤ W := by nlinarith
    have hW2 : W ≤ 2 * x := by nlinarith
    have hWpos : 0 < W := by linarith
    refine ⟨t + Real.log u, ⟨by linarith [Real.log_nonneg hu1.le],
      by linarith [Real.log_lt_log hupos hlt2]⟩, ?_⟩
    have hseg : ∀ w ∈ Icc u W, x - ξ ≤ minimumRate (t + Real.log w) := by
      intro w hw
      have hwpos : 0 < w := lt_of_lt_of_le hupos hw.1
      have hb := hbound w ⟨hw.1, le_trans hw.2 hW2⟩
      have hge := le_half_add_gridHeight_div (x := x) (u := u) (w := w)
        (by linarith) hlt2 hwpos (by rw [← hWdef]; exact hw.2)
      linarith
    have hmeas := measureReal_initial_segment (x := x) (t := t) hupos hWu hW2 hseg
    have hgain1 : Real.log (2 * x) - Real.log u = logGain (coverDepth x u) :=
      log_sub_log_eq_logGain hx0 hupos
    have hgain2 : Real.log (2 * x) - Real.log W
        = logGain ((1 - kappaOne x u) * coverDepth x u) := by
      rw [logGain, one_sub_mul_coverDepth hx0.ne' u (kappaOne x u), ← hWdef,
        Real.log_div hWpos.ne' (by positivity)]
      ring
    have hmain := kappaTwo_logGain_le (x := x) (u₀ := uL - ξ) (u := u) hx.le (by linarith) hx0
      hA (by linarith) huL' hlt2
    have harg : t + Real.log (2 * x) - (t + Real.log u) = logGain (coverDepth x u) := by
      rw [← hgain1]; ring
    rw [harg]
    linarith [hmeas, hmain, hgain1, hgain2]

/-- The covering hypothesis at the level `B_0(x) - ξ`: the geometric content of
`eq:tail3`.  Here the initial proportion is `1 - x`. -/
private theorem cover_level_meanB (hx : 3 / 4 < x) (hx' : x < 1)
    {ξ : ℝ} (hξ : 0 < ξ) (hmi : MeanIntervalAt x uL) :
    ∀ᶠ t in atTop, minimumRate t < x - ξ →
      meanB₀ x - ξ ≤ minimumRate (t + Real.log (2 * x)) ∨
        ∃ w ∈ Ico t (t + Real.log (2 * x)),
          (1 - x) * (t + Real.log (2 * x) - w) ≤
            volume.real (minimumRate ⁻¹' Ici (meanB₀ x - ξ) ∩ Icc w (t + Real.log (2 * x))) := by
  have hx0 : (0 : ℝ) < x := by linarith
  filter_upwards [hmi ξ hξ] with t ht hlt
  obtain ⟨u, hu, hu2, hbound⟩ := ht hlt
  have hu3 : 3 - 2 * x ≤ u := le_trans (le_max_left _ _) hu
  have hu1 : 1 < u := by linarith
  have hupos : 0 < u := by linarith
  rcases eq_or_lt_of_le hu2 with heq | hlt2
  · left
    subst heq
    have hw := hbound (2 * x) ⟨le_rfl, le_rfl⟩
    have hgx : gridHeight x (2 * x) = 1 / 2 := by unfold gridHeight; ring
    rw [hgx] at hw
    have hb : meanB₀ x = 1 / 2 + 1 / 2 / (2 * x) := by
      unfold meanB₀
      ring
    linarith [hb ▸ hw]
  · right
    set W := u + (1 - x) * (2 * x - u) with hWdef
    have hWu : u ≤ W := by nlinarith
    have hW2 : W ≤ 2 * x := by nlinarith
    have hWpos : 0 < W := by linarith
    have hWval : W = gridHeight x u * (4 * x) := by
      rw [hWdef]; unfold gridHeight; ring
    refine ⟨t + Real.log u, ⟨by linarith [Real.log_nonneg hu1.le],
      by linarith [Real.log_lt_log hupos hlt2]⟩, ?_⟩
    have hseg : ∀ w ∈ Icc u W, meanB₀ x - ξ ≤ minimumRate (t + Real.log w) := by
      intro w hw
      have hwpos : 0 < w := lt_of_lt_of_le hupos hw.1
      have hb := hbound w ⟨hw.1, le_trans hw.2 hW2⟩
      have hge : meanB₀ x ≤ 1 / 2 + gridHeight x u / w := by
        unfold meanB₀
        rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) hwpos]
        rw [hWval] at hw
        linarith [hw.2]
      linarith
    have hmeas := measureReal_initial_segment (x := x) (t := t) hupos hWu hW2 hseg
    have hd0 : 0 < coverDepth x u := coverDepth_pos hx0 hlt2
    have hd1 : coverDepth x u < 1 := coverDepth_lt_one hx0 hupos
    have hgain1 : Real.log (2 * x) - Real.log u = logGain (coverDepth x u) :=
      log_sub_log_eq_logGain hx0 hupos
    have hWfrac : (1 : ℝ) - x * coverDepth x u = W / (2 * x) := by
      rw [hWdef, coverDepth]
      field_simp
      ring
    have hgain2 : Real.log (2 * x) - Real.log W = logGain (x * coverDepth x u) := by
      rw [logGain, hWfrac, Real.log_div hWpos.ne' (by positivity)]
      ring
    have hmul := logGain_mul_le_mul (c := x) (d := coverDepth x u) hx0.le (by linarith)
      hd0.le hd1
    have harg : t + Real.log (2 * x) - (t + Real.log u) = logGain (coverDepth x u) := by
      rw [← hgain1]; ring
    rw [harg]
    linarith [hmeas, hgain1, hgain2, hmul]

end Cover


section Transfer

private theorem log_natCast_le {m n : ℕ} (h : m ≤ n) :
    Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simpa using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

/-- The interval bound passes to any larger count: a smaller count at `Z` makes the
hypothesis easier and a larger count at `Z^w` makes the conclusion easier. -/
@[blueprint "lem_interval_count_bound_mono"]
theorem IntervalCountBound.mono {ρ C₃ : ℝ} {H G : ℝ → ℕ}
    (hle : ∀ X ≥ (1 : ℝ), H X ≤ G X) (hρ : 0 < 3 - 2 * ρ)
    (h : IntervalCountBound ρ C₃ H) : IntervalCountBound ρ C₃ G := by
  obtain ⟨Z₀, hZ₀, hmain⟩ := h
  refine ⟨Z₀, hZ₀, fun Z hZ hsmall ↦ ?_⟩
  have hZ1 : (1 : ℝ) < Z := lt_of_lt_of_le hZ₀ hZ
  have hHZ : (H Z : ℝ) ≤ (G Z : ℝ) := by exact_mod_cast hle Z hZ1.le
  obtain ⟨u₀, hu₀, hbound⟩ := hmain Z hZ (lt_of_le_of_lt hHZ hsmall)
  refine ⟨u₀, hu₀, fun w hw ↦ le_trans (hbound w hw) ?_⟩
  have hw0 : (0 : ℝ) < w := lt_of_lt_of_le (by linarith [hu₀.1]) hw.1
  have hZw : (1 : ℝ) ≤ Z ^ w := Real.one_le_rpow hZ1.le hw0.le
  exact log_natCast_le (hle (Z ^ w) hZw)

end Transfer

section Support

/-- Below `3/4` the crude count bound forces the lower limiting exponent up. -/
@[blueprint "lem_lower_exponent_ge"]
theorem le_lowerExponent_of_crude (hc : CrudeCountBound smallerCount) :
    3 / 4 ≤ lowerExponent smallerCount := by
  have hhi : ∀ᶠ X in atTop, exponentAt smallerCount X ≤ 1 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ h ↦ (exponentAt_smallerCount_bounds h).2
  by_contra hcon
  rw [not_le] at hcon
  have ha : (lowerExponent smallerCount + 3 / 4) / 2 < 3 / 4 := by linarith
  have hlo := (eventual_exponentAt_gt_of_crude hc ha).mono fun _ h ↦ h.le
  have h := le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hhi) hlo
  have h' : (lowerExponent smallerCount + 3 / 4) / 2 ≤ lowerExponent smallerCount := h
  linarith

/-- The smaller count has upper limiting exponent at most one. -/
@[blueprint "lem_upper_exponent_le_one"]
theorem upperExponent_smallerCount_le_one : upperExponent smallerCount ≤ 1 := by
  have hhi : ∀ᶠ X in atTop, exponentAt smallerCount X ≤ 1 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ h ↦ (exponentAt_smallerCount_bounds h).2
  have hlo : ∀ᶠ X in atTop, (0 : ℝ) ≤ exponentAt smallerCount X :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ h ↦ (exponentAt_smallerCount_bounds h).1
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo) hhi

/-- The support of a weak occupation limit of the minimum rate lies between the limiting
exponents of the smaller count. -/
@[blueprint "lem_occupation_support_exponents"]
theorem occupation_support_Icc {ν : Measure ℝ}
    (hsupport : ν (Icc (liminf minimumRate atTop) (limsup minimumRate atTop))ᶜ = 0)
    {a b : ℝ} (ha : a ≤ lowerExponent smallerCount) (hb : upperExponent smallerCount ≤ b) :
    ν (Icc a b)ᶜ = 0 := by
  have hmap : map minimumRate atTop = map (exponentAt smallerCount) atTop := by
    have heq : minimumRate = (exponentAt smallerCount ∘ Real.exp) ∘ Real.exp :=
      funext minimumRate_eq_cutoff
    rw [heq, ← Filter.map_map, Real.map_exp_atTop, ← Filter.map_map, Real.map_exp_atTop]
  change ν (Icc (map minimumRate atTop).limsInf (map minimumRate atTop).limsSup)ᶜ = 0 at hsupport
  rw [hmap] at hsupport
  exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc ha hb)) hsupport

end Support

section Tails

variable {x uL : ℝ}

/-- The complementary tail of a probability measure. -/
private theorem measureReal_Iio_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℝ) :
    ν.real (Iio z) = 1 - ν.real (Ici z) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici]
  simp

/-- `eq:tail1`: `1 - G(x) ≤ G(B_1 x)`, where `B_1 x = 1/2 + g_x(u_L)/(2x)`. -/
@[blueprint "lem_mean_tail_one_from_interval"]
theorem meanTail_one (hx : 3 / 4 < x) (hx' : x < 1) (hmi : MeanIntervalAt x uL)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (htest : ∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ ξ > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∃ i, b i - ξ ≤ minimumRate (t + a i)) →
        1 ≤ ∑ i : Fin k, ν.real (Ici (b i))) :
    1 ≤ ν.real (Ici x) + ν.real (Ici (1 / 2 + gridHeight x uL / (2 * x))) := by
  refine meanTailOne ν htest ?_
  intro ξ hξ
  filter_upwards [hmi (ξ / 2) (by linarith)] with t ht
  by_cases hle : x - ξ ≤ minimumRate t
  · exact Or.inl hle
  · right
    rw [not_le] at hle
    obtain ⟨u, hu, hu2, hbound⟩ := ht (by linarith)
    have hugeL : uL - ξ / 2 ≤ u := le_trans (le_max_right _ _) hu
    have hxpos : (0 : ℝ) < 2 * x := by linarith
    have hw := hbound (2 * x) ⟨hu2, le_rfl⟩
    have h1 : gridHeight x uL - gridHeight x u ≤ ξ / 8 := by
      unfold gridHeight
      linarith
    have h2 : ξ / 8 / (2 * x) ≤ ξ / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hdd : (gridHeight x uL - gridHeight x u) / (2 * x) ≤ ξ / 2 :=
      le_trans (by gcongr) h2
    rw [sub_div] at hdd
    linarith

/-- `eq:tail2`: `κ₂(x, u_L) (1 - G(x)) ≤ G(x)`. -/
@[blueprint "lem_mean_tail_two"]
theorem meanTail_two (hx : 3 / 4 < x) (hx' : x < 1) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (hR : 4 * x ^ 2 - 2 * x - 1 ≤ 0) (huL : 0 < uL) (huL2 : uL < 2 * x)
    (hmi : MeanIntervalAt x uL)
    (T : ℕ → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hT : Tendsto T atTop atTop)
    (hT₁ : ∀ n, 1 < T n)
    (hweak : ∀ φ : ℝ →ᵇ ℝ, Tendsto
        (fun n ↦ (∫ t in (1 : ℝ)..T n, φ (minimumRate t)) / (T n - 1)) atTop (𝓝 (∫ s, φ s ∂ν))) :
    kappaTwo x uL * (1 - ν.real (Ici x)) ≤ ν.real (Ici x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog2x : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hκ0 : 0 < kappaTwo x uL := kappaTwo_pos hx hA huL2 huL.le
  have hmain : ∀ ξ ∈ Ioo (0 : ℝ) uL,
      1 - ν.real (Ici (x - ξ)) ≤ ν.real (Ici (x - ξ)) / kappaTwo x (uL - ξ) := by
    intro ξ hξ
    obtain ⟨hξ0, hξL⟩ := hξ
    have hκpos : 0 < kappaTwo x (uL - ξ) := kappaTwo_pos hx hA (by linarith) (by linarith)
    have hκle : kappaTwo x (uL - ξ) ≤ 1 := kappaTwo_le_one hx hA (by linarith) (by linarith)
    have h := translateCoverTest minimumRate minimumRate_measurable.aemeasurable T ν hT hT₁
      hweak hκpos hκle hlog2x (cover_level_self hx hx' hA hR hξ0 hξL hmi)
    rwa [measureReal_Iio_eq] at h
  have hsub : Tendsto (fun ξ : ℝ ↦ uL - ξ) (𝓝[>] (0 : ℝ)) (𝓝 uL) := by
    have h : Tendsto (fun ξ : ℝ ↦ uL - ξ) (𝓝 (0 : ℝ)) (𝓝 (uL - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlimL : Tendsto (fun ξ : ℝ ↦ 1 - ν.real (Ici (x - ξ))) (𝓝[>] 0)
      (𝓝 (1 - ν.real (Ici x))) := tendsto_const_nhds.sub (tendsto_closed_tail ν x)
  have hlimR : Tendsto (fun ξ : ℝ ↦ ν.real (Ici (x - ξ)) / kappaTwo x (uL - ξ)) (𝓝[>] 0)
      (𝓝 (ν.real (Ici x) / kappaTwo x uL)) :=
    (tendsto_closed_tail ν x).div
      ((continuousAt_kappaTwo (by linarith) (by linarith)).tendsto.comp hsub) hκ0.ne'
  have hle := le_of_tendsto_of_tendsto hlimL hlimR
    (by filter_upwards [Ioo_mem_nhdsGT huL] with ξ hξ using hmain ξ hξ)
  rw [le_div_iff₀ hκ0] at hle
  linarith

/-- `eq:tail3`: `(1 - x)(1 - G(x)) ≤ G(B_0 x)`. -/
@[blueprint "lem_mean_tail_three"]
theorem meanTail_three (hx : 3 / 4 < x) (hx' : x < 1) (hmi : MeanIntervalAt x uL)
    (T : ℕ → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hT : Tendsto T atTop atTop)
    (hT₁ : ∀ n, 1 < T n)
    (hweak : ∀ φ : ℝ →ᵇ ℝ, Tendsto
        (fun n ↦ (∫ t in (1 : ℝ)..T n, φ (minimumRate t)) / (T n - 1)) atTop (𝓝 (∫ s, φ s ∂ν))) :
    (1 - x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici (meanB₀ x)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog2x : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hκ0 : (0 : ℝ) < 1 - x := by linarith
  have hmain : ∀ ξ ∈ Ioi (0 : ℝ),
      1 - ν.real (Ici (x - ξ)) ≤ ν.real (Ici (meanB₀ x - ξ)) / (1 - x) := by
    intro ξ hξ
    have h := translateCoverTest minimumRate minimumRate_measurable.aemeasurable T ν hT hT₁
      hweak hκ0 (by linarith) hlog2x (cover_level_meanB hx hx' hξ hmi)
    rwa [measureReal_Iio_eq] at h
  have hlimL : Tendsto (fun ξ : ℝ ↦ 1 - ν.real (Ici (x - ξ))) (𝓝[>] 0)
      (𝓝 (1 - ν.real (Ici x))) := tendsto_const_nhds.sub (tendsto_closed_tail ν x)
  have hlimR : Tendsto (fun ξ : ℝ ↦ ν.real (Ici (meanB₀ x - ξ)) / (1 - x)) (𝓝[>] 0)
      (𝓝 (ν.real (Ici (meanB₀ x)) / (1 - x))) :=
    (tendsto_closed_tail ν (meanB₀ x)).div tendsto_const_nhds hκ0.ne'
  have hle := le_of_tendsto_of_tendsto hlimL hlimR
    (by filter_upwards [self_mem_nhdsWithin] with ξ hξ using hmain ξ hξ)
  rw [le_div_iff₀ hκ0] at hle
  linarith

end Tails

end PartitionParityEtaPowers.Exponents
