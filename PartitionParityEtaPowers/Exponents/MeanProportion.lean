/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Topology.Order.Lattice
public import PartitionParityEtaPowers.Exponents.LogPade
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The proportion of an interval of dilations that stays above a level

Fix `x` and a lower bound `u_*` for the left endpoint `u` of the interval of dilations
supplied by `lem:interval`.  Section 10.5 of the manuscript measures the proportion of
`[u, 2x]` on which the resulting lower bound stays above `x`, first on the scale of the
dilation and then on the scale of `t`.

On the scale of the dilation the proportion is `kappaOne x u`: the computation of
Section 9 shows that `1/2 + g_x(u)/w ≥ x` exactly for `w ≤ u + kappaRaw x u * (2 x - u)`,
by `kappaRaw_endpoint` below.  On the scale of `t` the proportion is
`1 - E((1 - Π) d) / E(d)` with `d = coverDepth x u` and `Π = kappaOne x u`, and the main
result `kappaTwo_logGain_le` bounds this below by `kappaTwo x u_*`, a quantity that no
longer refers to `u`.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Real Set

/-- The base proportion `κ₀(x) = (4x - 3)/(4x - 2)` of §10.5. -/
@[blueprint "def_kappa_zero"]
noncomputable def kappaZero (x : ℝ) : ℝ := (4 * x - 3) / (4 * x - 2)

/-- The relative depth `D(x, u) = 1 - u/(2x)` of the interval of dilations. -/
@[blueprint "def_cover_depth"]
noncomputable def coverDepth (x u : ℝ) : ℝ := 1 - u / (2 * x)

/-- The proportion on the scale of the dilation, before truncation at `1`. -/
@[blueprint "def_kappa_raw"]
noncomputable def kappaRaw (x u : ℝ) : ℝ :=
  kappaZero x + (2 + 4 * x - 8 * x ^ 2) / ((4 * x - 2) * (2 * x - u))

/-- `κ₁(x, u) = min {1, κ₀(x) + (2 + 4x - 8x²)/((4x - 2)(2x - u))}`. -/
@[blueprint "def_kappa_one"]
noncomputable def kappaOne (x u : ℝ) : ℝ := min 1 (kappaRaw x u)

/-- `κ₂(x, u)`, the proportion on the scale of `t`. -/
@[blueprint "def_kappa_two"]
noncomputable def kappaTwo (x u : ℝ) : ℝ :=
  kappaOne x u +
    min ((kappaOne x u - kappaZero x) * (1 - kappaOne x u * coverDepth x u / 2))
      (kappaOne x u * (1 - kappaOne x u) * coverDepth x u / 2)

section Basic

variable {x u u₀ : ℝ}

theorem coverDepth_eq (hx : x ≠ 0) : coverDepth x u = (2 * x - u) / (2 * x) := by
  unfold coverDepth; field_simp

theorem coverDepth_pos (hx : 0 < x) (hu : u < 2 * x) : 0 < coverDepth x u := by
  rw [coverDepth_eq hx.ne']
  exact div_pos (by linarith) (by linarith)

theorem coverDepth_lt_one (hx : 0 < x) (hu : 0 < u) : coverDepth x u < 1 := by
  unfold coverDepth
  have : 0 < u / (2 * x) := div_pos hu (by linarith)
  linarith

theorem coverDepth_le_one (hx : 0 < x) (hu : 0 ≤ u) : coverDepth x u ≤ 1 := by
  unfold coverDepth
  have : 0 ≤ u / (2 * x) := div_nonneg hu (by linarith)
  linarith

theorem coverDepth_mono (hx : 0 < x) (h : u₀ ≤ u) : coverDepth x u ≤ coverDepth x u₀ := by
  unfold coverDepth
  exact sub_le_sub_left (div_le_div_of_nonneg_right h (by linarith)) 1

theorem kappaZero_nonneg (hx : 3 / 4 ≤ x) : 0 ≤ kappaZero x :=
  div_nonneg (by linarith) (by linarith)

theorem kappaZero_lt_one (hx : 1 / 2 < x) : kappaZero x < 1 := by
  rw [kappaZero, div_lt_one (by linarith)]
  linarith

/-- The excess of the raw proportion over `κ₀` scales inversely with the depth. -/
theorem kappaRaw_sub_mul_coverDepth (hx : 1 / 2 < x) (hu : u < 2 * x) (hu₀ : u₀ < 2 * x) :
    (kappaRaw x u - kappaZero x) * coverDepth x u
      = (kappaRaw x u₀ - kappaZero x) * coverDepth x u₀ := by
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  have h1 : (4 : ℝ) * x - 2 ≠ 0 := by intro h; nlinarith
  have h2 : (2 : ℝ) * x - u ≠ 0 := by intro h; linarith
  have h3 : (2 : ℝ) * x - u₀ ≠ 0 := by intro h; linarith
  unfold kappaRaw coverDepth
  field_simp
  ring

theorem kappaZero_le_kappaRaw (hx : 1 / 2 < x) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (hu : u < 2 * x) : kappaZero x ≤ kappaRaw x u := by
  have : 0 ≤ (2 + 4 * x - 8 * x ^ 2) / ((4 * x - 2) * (2 * x - u)) :=
    div_nonneg hA (by nlinarith)
  unfold kappaRaw
  linarith

theorem kappaZero_le_kappaOne (hx : 1 / 2 < x) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (hu : u < 2 * x) : kappaZero x ≤ kappaOne x u :=
  le_min (kappaZero_lt_one hx).le (kappaZero_le_kappaRaw hx hA hu)

theorem kappaOne_nonneg (hx : 3 / 4 ≤ x) (hx' : 1 / 2 < x) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (hu : u < 2 * x) : 0 ≤ kappaOne x u :=
  (kappaZero_nonneg hx).trans (kappaZero_le_kappaOne hx' hA hu)

theorem kappaOne_le_one : kappaOne x u ≤ 1 := min_le_left _ _

/-- The raw proportion is monotone in the left endpoint. -/
theorem kappaRaw_mono (hx : 1 / 2 < x) (hx0 : 0 < x) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (huu : u₀ ≤ u) (hu : u < 2 * x) : kappaRaw x u₀ ≤ kappaRaw x u := by
  have hu₀' : u₀ < 2 * x := lt_of_le_of_lt huu hu
  have hd : 0 < coverDepth x u := coverDepth_pos hx0 hu
  have hD : coverDepth x u ≤ coverDepth x u₀ := coverDepth_mono hx0 huu
  have hkey := kappaRaw_sub_mul_coverDepth (x := x) (u := u) (u₀ := u₀) hx hu hu₀'
  have h0 : 0 ≤ kappaRaw x u₀ - kappaZero x :=
    sub_nonneg.mpr (kappaZero_le_kappaRaw hx hA hu₀')
  nlinarith [hkey, mul_nonneg h0 (sub_nonneg.mpr hD)]

theorem kappaOne_mono (hx : 1 / 2 < x) (hx0 : 0 < x) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (huu : u₀ ≤ u) (hu : u < 2 * x) : kappaOne x u₀ ≤ kappaOne x u :=
  min_le_min le_rfl (kappaRaw_mono hx hx0 hA huu hu)

/-- `1/2 + g_x(w)/w ≥ x` holds exactly up to the right endpoint
`u + kappaRaw x u * (2 x - u)` of the interval of §9. -/
@[blueprint "lem_kappa_raw_endpoint"]
theorem kappaRaw_endpoint (hx : 1 / 2 < x) (hu : u < 2 * x) :
    (u + kappaRaw x u * (2 * x - u)) * (x - 1 / 2) = gridHeight x u := by
  have h1 : (4 : ℝ) * x - 2 ≠ 0 := by intro h; nlinarith
  have h1' : -2 + x * 4 ≠ 0 := by intro h; nlinarith
  have h2 : (2 : ℝ) * x - u ≠ 0 := by intro h; linarith
  have hsplit : (2 + 4 * x - 8 * x ^ 2) / ((4 * x - 2) * (2 * x - u)) * (2 * x - u)
      = (2 + 4 * x - 8 * x ^ 2) / (4 * x - 2) := by
    rw [div_mul_eq_mul_div, mul_comm ((4 : ℝ) * x - 2) (2 * x - u), ← div_div,
      mul_div_assoc, div_self h2, mul_one]
  have hval : kappaRaw x u * (2 * x - u)
      = (4 * x - 3) / (4 * x - 2) * (2 * x - u) + (2 + 4 * x - 8 * x ^ 2) / (4 * x - 2) := by
    rw [kappaRaw, kappaZero, add_mul, hsplit]
  rw [hval, gridHeight]
  field_simp [h1, h1']
  ring

/-- The lower bound of `eq:mean-interval` stays above `x` throughout the initial segment
`[u, u + κ₁(x, u) (2x - u)]` of the interval of dilations. -/
theorem le_half_add_gridHeight_div {w : ℝ} (hx : 1 / 2 < x) (hu : u < 2 * x) (hw : 0 < w)
    (hwle : w ≤ u + kappaOne x u * (2 * x - u)) : x ≤ 1 / 2 + gridHeight x u / w := by
  have hgap : (0 : ℝ) < 2 * x - u := by linarith
  have hmin : kappaOne x u ≤ kappaRaw x u := min_le_right _ _
  have hmono : kappaOne x u * (2 * x - u) ≤ kappaRaw x u * (2 * x - u) :=
    mul_le_mul_of_nonneg_right hmin hgap.le
  have hkey : (x - 1 / 2) * w ≤ gridHeight x u := by
    rw [← kappaRaw_endpoint hx hu]
    have hw' : w ≤ u + kappaRaw x u * (2 * x - u) := by linarith
    calc (x - 1 / 2) * w = w * (x - 1 / 2) := mul_comm _ _
      _ ≤ (u + kappaRaw x u * (2 * x - u)) * (x - 1 / 2) :=
          mul_le_mul_of_nonneg_right hw' (by linarith)
  have hfin := (le_div_iff₀ hw).mpr hkey
  linarith

end Basic

/-- The algebraic core of `Π' ≥ κ₂`, with every quantity abstracted.  `P` plays the role of
the proportion `Π = κ₁(x, u)` at the actual left endpoint and `k₁` that of `κ₁(x, u_*)`. -/
private theorem kappa_algebra {k₀ k₁ P d D : ℝ}
    (hk₀0 : 0 ≤ k₀) (hk₁k₀ : k₀ ≤ k₁) (hk₁1 : k₁ ≤ 1) (hP1 : P ≤ 1) (hk₁P : k₁ ≤ P)
    (hd : 0 < d) (hdD : d ≤ D) (hD1 : D ≤ 1)
    (hscale : P < 1 → (P - k₀) * d = (k₁ - k₀) * D) :
    k₁ + min ((k₁ - k₀) * (1 - k₁ * D / 2)) (k₁ * (1 - k₁) * D / 2)
      ≤ P + P * (1 - P) * d / 2 := by
  have hk₁0 : 0 ≤ k₁ := hk₀0.trans hk₁k₀
  have hD0 : 0 < D := hd.trans_le hdD
  have hA' : 0 ≤ k₁ - k₀ := sub_nonneg.mpr hk₁k₀
  have hDd : 0 ≤ D - d := sub_nonneg.mpr hdD
  set T₁ := (k₁ - k₀) * (1 - k₁ * D / 2) with hT₁def
  set T₂ := k₁ * (1 - k₁) * D / 2 with hT₂def
  rcases eq_or_lt_of_le hP1 with hPeq | hPlt
  · -- `Π = 1`: the second quantity alone gives `κ₂ ≤ 1`.
    have hk₁D : k₁ * D / 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk₁1) (sub_nonneg.mpr hD1)]
    have h2 : T₂ ≤ 1 - k₁ := by
      rw [hT₂def, show k₁ * (1 - k₁) * D / 2 = (1 - k₁) * (k₁ * D / 2) by ring]
      calc (1 - k₁) * (k₁ * D / 2) ≤ (1 - k₁) * 1 :=
            mul_le_mul_of_nonneg_left hk₁D (by linarith)
        _ = 1 - k₁ := mul_one _
    calc k₁ + min T₁ T₂ ≤ k₁ + T₂ := by linarith [min_le_right T₁ T₂]
      _ ≤ 1 := by linarith
      _ = P + P * (1 - P) * d / 2 := by rw [← hPeq]; ring
  · -- `Π < 1`: the exact scaling relation `(Π - κ₀) d = (κ₁ - κ₀) D` is available.
    have hsc := hscale hPlt
    have hfrac : (D - d) / D ≤ (D - d) / d := by
      rw [div_le_div_iff₀ hD0 hd]
      nlinarith
    have h1dD : (1 : ℝ) - d / D = (D - d) / D := by field_simp
    have heqP : P - k₁ = (k₁ - k₀) * ((D - d) / d) := by
      field_simp
      linear_combination hsc
    have hstep : (k₁ - k₀) * (1 - d / D) ≤ P - k₁ := by
      rw [heqP, h1dD]
      exact mul_le_mul_of_nonneg_left hfrac hA'
    have hfac : 0 ≤ 1 - k₁ * D / 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk₁1) (sub_nonneg.mpr hD1)]
    have hfac' : 1 - k₁ * D / 2 ≤ 1 - k₁ * d / 2 := by nlinarith
    have hconv : min T₁ T₂ ≤ (1 - d / D) * T₁ + d / D * T₂ := by
      have hl0 : 0 ≤ d / D := (div_pos hd hD0).le
      have hl1 : d / D ≤ 1 := (div_le_one hD0).mpr hdD
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left T₁ T₂) (by linarith : (0 : ℝ) ≤ 1 - d / D),
        mul_le_mul_of_nonneg_left (min_le_right T₁ T₂) hl0]
    have hT₁bd : (1 - d / D) * T₁ ≤ (P - k₁) * (1 - k₁ * d / 2) := by
      rw [hT₁def]
      calc (1 - d / D) * ((k₁ - k₀) * (1 - k₁ * D / 2))
          = (k₁ - k₀) * (1 - d / D) * (1 - k₁ * D / 2) := by ring
        _ ≤ (P - k₁) * (1 - k₁ * D / 2) := mul_le_mul_of_nonneg_right hstep hfac
        _ ≤ (P - k₁) * (1 - k₁ * d / 2) :=
            mul_le_mul_of_nonneg_left hfac' (by linarith)
    have hT₂bd : d / D * T₂ = k₁ * (1 - k₁) * d / 2 := by
      rw [hT₂def]; field_simp
    have hmain : (P - k₁) * (1 - k₁ * d / 2) + k₁ * (1 - k₁) * d / 2
        ≤ P + P * (1 - P) * d / 2 - k₁ := by
      nlinarith [mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hk₁P)) (sub_nonneg.mpr hP1)]
    linarith [hconv, hT₁bd, hT₂bd, hmain]

/-- The key algebraic inequality behind `Π' ≥ κ₂`: the proportion on the scale of `t` is at
least `Π + Π(1 - Π) d / 2`, and that quantity dominates `κ₂(x, u_*)`. -/
@[blueprint "lem_kappa_two_le_gain"]
theorem kappaTwo_le_gain {x u₀ u : ℝ} (hx : 3 / 4 ≤ x) (hx' : 1 / 2 < x) (hx0 : 0 < x)
    (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2) (hu₀ : 0 < u₀) (huu : u₀ ≤ u) (hu : u < 2 * x) :
    kappaTwo x u₀ ≤ kappaOne x u + kappaOne x u * (1 - kappaOne x u) * coverDepth x u / 2 := by
  have hu₀' : u₀ < 2 * x := lt_of_le_of_lt huu hu
  refine kappa_algebra (k₀ := kappaZero x) (k₁ := kappaOne x u₀) (P := kappaOne x u)
    (d := coverDepth x u) (D := coverDepth x u₀) (kappaZero_nonneg hx)
    (kappaZero_le_kappaOne hx' hA hu₀') kappaOne_le_one kappaOne_le_one
    (kappaOne_mono hx' hx0 hA huu hu) (coverDepth_pos hx0 hu) (coverDepth_mono hx0 huu)
    (coverDepth_le_one hx0 hu₀.le) ?_
  intro hPlt
  have hrlt : kappaRaw x u < 1 := by
    by_contra hc
    rw [not_lt] at hc
    rw [kappaOne, min_eq_left hc] at hPlt
    exact lt_irrefl 1 hPlt
  have hr₀lt : kappaRaw x u₀ < 1 :=
    lt_of_le_of_lt (kappaRaw_mono hx' hx0 hA huu hu) hrlt
  rw [kappaOne, min_eq_right hrlt.le, kappaOne, min_eq_right hr₀lt.le]
  exact kappaRaw_sub_mul_coverDepth hx' hu hu₀'

/-- `Π' ≥ κ₂(x, u_*)`: the proportion of `[t + log u, t + log 2x]` on which the lower bound
stays above `x` is at least `κ₂(x, u_*)`.  Used in `eq:tail2`. -/
@[blueprint "lem_kappa_two_logGain_le"]
theorem kappaTwo_logGain_le {x u₀ u : ℝ} (hx : 3 / 4 ≤ x) (hx' : 1 / 2 < x) (hx0 : 0 < x)
    (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2) (hu₀ : 0 < u₀) (huu : u₀ ≤ u) (hu : u < 2 * x) :
    kappaTwo x u₀ * logGain (coverDepth x u)
      ≤ logGain (coverDepth x u) - logGain ((1 - kappaOne x u) * coverDepth x u) := by
  have hd : 0 < coverDepth x u := coverDepth_pos hx0 hu
  have hd1 : coverDepth x u < 1 := coverDepth_lt_one hx0 (lt_of_lt_of_le hu₀ huu)
  have hP0 : 0 ≤ kappaOne x u := kappaOne_nonneg hx hx' hA hu
  have hP1 : kappaOne x u ≤ 1 := kappaOne_le_one
  have hpadeE := pade_le_logGain hd.le hd1
  have hE : 0 < logGain (coverDepth x u) := by
    have h2 : 0 < 2 * coverDepth x u / (2 - coverDepth x u) :=
      div_pos (by linarith) (by linarith)
    linarith
  have hseries := logGain_mul_le (c := 1 - kappaOne x u) (d := coverDepth x u)
    (by linarith) hd.le hd1
  have hpade : coverDepth x u ≤ (1 - coverDepth x u / 2) * logGain (coverDepth x u) := by
    rw [div_le_iff₀ (show (0 : ℝ) < 2 - coverDepth x u by linarith)] at hpadeE
    nlinarith
  have halg := kappaTwo_le_gain hx hx' hx0 hA hu₀ huu hu
  have hkey : kappaOne x u * (1 - kappaOne x u) * coverDepth x u
      ≤ kappaOne x u * (1 - kappaOne x u)
        * ((1 - coverDepth x u / 2) * logGain (coverDepth x u)) :=
    mul_le_mul_of_nonneg_left hpade (mul_nonneg hP0 (by linarith))
  have step1 : kappaTwo x u₀ * logGain (coverDepth x u)
      ≤ (kappaOne x u + kappaOne x u * (1 - kappaOne x u) * coverDepth x u / 2)
        * logGain (coverDepth x u) := mul_le_mul_of_nonneg_right halg hE.le
  have step2 : (kappaOne x u + kappaOne x u * (1 - kappaOne x u) * coverDepth x u / 2)
      * logGain (coverDepth x u)
      ≤ logGain (coverDepth x u) - ((1 - kappaOne x u) * coverDepth x u
        + (1 - kappaOne x u) ^ 2 * (logGain (coverDepth x u) - coverDepth x u)) := by
    nlinarith [hkey]
  linarith [step1, step2, hseries]


/-- The proportions are continuous in the lower bound for the left endpoint, which lets the
parameter of `eq:tail2` decrease to zero. -/
theorem continuousAt_kappaTwo {x u : ℝ} (hx : 1 / 2 < x) (hu : u ≠ 2 * x) :
    ContinuousAt (fun v ↦ kappaTwo x v) u := by
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  have h1 : (4 : ℝ) * x - 2 ≠ 0 := by intro h; nlinarith
  have hne : (4 * x - 2) * (2 * x - u) ≠ 0 :=
    mul_ne_zero h1 (fun h ↦ hu (by linarith))
  have hraw : ContinuousAt (fun v ↦ kappaRaw x v) u := by
    unfold kappaRaw
    exact continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) hne)
  have hdepth : ContinuousAt (fun v ↦ coverDepth x v) u := by
    unfold coverDepth
    exact continuousAt_const.sub (continuousAt_id.div continuousAt_const
      (by simpa using mul_ne_zero two_ne_zero hx0))
  have hone : ContinuousAt (fun v ↦ kappaOne x v) u := continuousAt_const.min hraw
  unfold kappaTwo
  exact hone.add (((hone.sub continuousAt_const).mul
      (continuousAt_const.sub ((hone.mul hdepth).div continuousAt_const two_ne_zero))).min
    (((hone.mul (continuousAt_const.sub hone)).mul hdepth).div continuousAt_const two_ne_zero))


theorem kappaZero_pos {x : ℝ} (hx : 3 / 4 < x) : 0 < kappaZero x :=
  div_pos (by linarith) (by linarith)

theorem kappaOne_le_kappaTwo {x u : ℝ} (hx : 3 / 4 < x) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (hu : u < 2 * x) (hu0 : 0 ≤ u) : kappaOne x u ≤ kappaTwo x u := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hD0 : 0 ≤ coverDepth x u := (coverDepth_pos hx0 hu).le
  have hD1 : coverDepth x u ≤ 1 := coverDepth_le_one hx0 hu0
  have hk₀ : kappaZero x ≤ kappaOne x u := kappaZero_le_kappaOne (by linarith) hA hu
  have hk₀0 : 0 ≤ kappaZero x := (kappaZero_pos hx).le
  have hk1 : kappaOne x u ≤ 1 := kappaOne_le_one
  have hT₁ : 0 ≤ (kappaOne x u - kappaZero x) * (1 - kappaOne x u * coverDepth x u / 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hT₂ : 0 ≤ kappaOne x u * (1 - kappaOne x u) * coverDepth x u / 2 := by
    have : 0 ≤ kappaOne x u := by linarith
    positivity
  unfold kappaTwo
  linarith [le_min hT₁ hT₂]

theorem kappaTwo_pos {x u : ℝ} (hx : 3 / 4 < x) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (hu : u < 2 * x) (hu0 : 0 ≤ u) : 0 < kappaTwo x u :=
  lt_of_lt_of_le (lt_of_lt_of_le (kappaZero_pos hx) (kappaZero_le_kappaOne (by linarith) hA hu))
    (kappaOne_le_kappaTwo hx hA hu hu0)

theorem kappaTwo_le_one {x u : ℝ} (hx : 3 / 4 < x) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (hu : u < 2 * x) (hu0 : 0 ≤ u) : kappaTwo x u ≤ 1 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hD0 : 0 ≤ coverDepth x u := (coverDepth_pos hx0 hu).le
  have hD1 : coverDepth x u ≤ 1 := coverDepth_le_one hx0 hu0
  have hk1 : kappaOne x u ≤ 1 := kappaOne_le_one
  have hk0 : 0 ≤ kappaOne x u := kappaOne_nonneg hx.le (by linarith) hA hu
  have hT₂ : kappaOne x u * (1 - kappaOne x u) * coverDepth x u / 2 ≤ 1 - kappaOne x u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hD1)]
  unfold kappaTwo
  linarith [min_le_right ((kappaOne x u - kappaZero x) * (1 - kappaOne x u * coverDepth x u / 2))
    (kappaOne x u * (1 - kappaOne x u) * coverDepth x u / 2)]

end PartitionParityEtaPowers.Exponents
