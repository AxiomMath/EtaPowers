/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents.MeanIntegral
public import PartitionParityEtaPowers.Exponents.MeanProportion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The cell bounds of §10.5

On a cell `[lo, hi]` of the final subdivision every ingredient of the integrand of
`eq:mean-star` is monotone, so replacing each by its value at the worse endpoint gives a
constant lower bound `cellLower p q lo hi` for the integrand throughout the cell.  The two
steps are

* `cellKappaTwoLo_le`: the proportion `κ₂` at `x` with the dilation `u_L(x) = p - q x` is at
  least the cell constant `cellKappaTwoLo p q lo hi`, because `κ₀`, `F_L`, `2x - u_L(x)` and
  the depth `D_L` are all nondecreasing;
* `cellLower_le`: the integrand `Υ_x(G(x))` of `eq:mean-star` is at least the smaller of its
  two vertex values, because it is convex and nondecreasing in `y` past `1/2`.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Set

/-- The dilation `u_L(x) = p - q x` at which `eq:tail2` is applied. -/
@[blueprint "def_mean_dil"]
noncomputable def meanDil (p q x : ℝ) : ℝ := p - q * x

/-- The cell lower bound for `κ₁`. -/
@[blueprint "def_cell_kappa_one_lo"]
noncomputable def cellKappaOneLo (p q lo hi : ℝ) : ℝ :=
  max (kappaZero lo)
    (1 - 2 * meanRoot p q hi / ((2 * lo - meanDil p q lo) * (lo - 1 / 2)))

/-- The cell upper bound for `κ₁`. -/
@[blueprint "def_cell_kappa_one_hi"]
noncomputable def cellKappaOneHi (p q lo hi : ℝ) : ℝ :=
  min 1 (1 - 2 * meanRoot p q lo / ((2 * hi - meanDil p q hi) * (hi - 1 / 2)))

/-- The cell lower bound for `κ₂`. -/
@[blueprint "def_cell_kappa_two_lo"]
noncomputable def cellKappaTwoLo (p q lo hi : ℝ) : ℝ :=
  cellKappaOneLo p q lo hi +
    min (max (cellKappaOneLo p q lo hi - kappaZero hi) 0 *
          (1 - cellKappaOneHi p q lo hi * coverDepth hi (meanDil p q hi) / 2))
      (cellKappaOneLo p q lo hi * (1 - cellKappaOneHi p q lo hi) *
        coverDepth lo (meanDil p q lo) / 2)

/-- The cell lower bound for the tail `G`. -/
@[blueprint "def_cell_gain"]
noncomputable def cellGain (p q lo hi : ℝ) : ℝ :=
  cellKappaTwoLo p q lo hi / (1 + cellKappaTwoLo p q lo hi)

/-- The cell lower bound for the integrand of `eq:mean-star`. -/
@[blueprint "def_cell_lower"]
noncomputable def cellLower (p q lo hi : ℝ) : ℝ :=
  min ((meanW (meanShift q) (meanWeight p) lo + meanCap (meanShift q) (meanWeight p) hi) / 2)
    (meanW (meanShift q) (meanWeight p) lo * cellGain p q lo hi
      + meanCap (meanShift q) (meanWeight p) hi * (1 - cellGain p q lo hi))

section Root

variable {p q : ℝ}

/-- The positive root `x_L` of `F_L`. -/
@[blueprint "def_mean_root_point"]
noncomputable def meanRootPoint (p q : ℝ) : ℝ :=
  (meanShift q + Real.sqrt (meanShift q ^ 2 + 4 * meanWeight p)) / 2

theorem meanRootPoint_pos (hc : 0 < meanWeight p) : 0 < meanRootPoint p q := by
  have hD : (0 : ℝ) < meanShift q ^ 2 + 4 * meanWeight p := by nlinarith [sq_nonneg (meanShift q)]
  have hs : Real.sqrt (meanShift q ^ 2 + 4 * meanWeight p) ^ 2
      = meanShift q ^ 2 + 4 * meanWeight p := Real.sq_sqrt hD.le
  have hs0 : 0 ≤ Real.sqrt (meanShift q ^ 2 + 4 * meanWeight p) := Real.sqrt_nonneg _
  unfold meanRootPoint
  nlinarith

@[blueprint "lem_mean_root_point"]
theorem meanRoot_meanRootPoint (hc : 0 < meanWeight p) : meanRoot p q (meanRootPoint p q) = 0 := by
  have hD : (0 : ℝ) < meanShift q ^ 2 + 4 * meanWeight p := by nlinarith [sq_nonneg (meanShift q)]
  have hs : Real.sqrt (meanShift q ^ 2 + 4 * meanWeight p) ^ 2
      = meanShift q ^ 2 + 4 * meanWeight p := Real.sq_sqrt hD.le
  unfold meanRoot meanRootPoint
  nlinarith

theorem meanWeight_eq_meanRootPoint (hc : 0 < meanWeight p) :
    meanWeight p = meanRootPoint p q * (meanRootPoint p q - meanShift q) := by
  have h := meanRoot_meanRootPoint (p := p) (q := q) hc
  unfold meanRoot at h
  nlinarith

theorem le_meanRootPoint (hc : 0 < meanWeight p) {a : ℝ}
    (hb : meanShift q ≤ 0) (hF : meanRoot p q a ≤ 0) : a ≤ meanRootPoint p q := by
  by_contra hcon
  rw [not_le] at hcon
  have h0 := meanRootPoint_pos (p := p) (q := q) hc
  have h := meanRoot_meanRootPoint (p := p) (q := q) hc
  unfold meanRoot at h hF
  nlinarith

theorem meanRootPoint_le (hc : 0 < meanWeight p) {a : ℝ} (ha : 0 ≤ a)
    (hb : meanShift q ≤ 0) (hF : 0 ≤ meanRoot p q a) : meanRootPoint p q ≤ a := by
  by_contra hcon
  rw [not_le] at hcon
  have h0 := meanRootPoint_pos (p := p) (q := q) hc
  have h := meanRoot_meanRootPoint (p := p) (q := q) hc
  unfold meanRoot at h hF
  nlinarith

end Root

section Monotone

variable {p q x y : ℝ}

theorem kappaZero_mono (hx : 1 / 2 < x) (hxy : x ≤ y) : kappaZero x ≤ kappaZero y := by
  unfold kappaZero
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem coverDepth_meanDil_eq (hz : x ≠ 0) :
    coverDepth x (meanDil p q x) = 1 + q / 2 - p / (2 * x) := by
  unfold coverDepth meanDil
  field_simp
  ring

theorem coverDepth_meanDil_mono (hp : 0 ≤ p) (hx : 0 < x) (hxy : x ≤ y) :
    coverDepth x (meanDil p q x) ≤ coverDepth y (meanDil p q y) := by
  have hy : (0 : ℝ) < y := lt_of_lt_of_le hx hxy
  rw [coverDepth_meanDil_eq hx.ne', coverDepth_meanDil_eq hy.ne']
  have h : p / (2 * y) ≤ p / (2 * x) := by gcongr
  linarith

theorem meanRoot_mono (hb : meanShift q ≤ 2 * x) (hxy : x ≤ y) :
    meanRoot p q x ≤ meanRoot p q y := by
  unfold meanRoot
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
    (show (0 : ℝ) ≤ y + x - meanShift q by linarith)]

/-- The rewriting of `κ₁` used in §10.5: `κ₁ = 1 - 2F_L/((2x - u_L)(x - 1/2))`. -/
@[blueprint "lem_kappa_raw_root"]
theorem kappaRaw_meanDil_eq (hx : 1 / 2 < x) (hu : meanDil p q x < 2 * x) :
    kappaRaw x (meanDil p q x)
      = 1 - 2 * meanRoot p q x / ((2 * x - meanDil p q x) * (x - 1 / 2)) := by
  unfold meanDil at hu ⊢
  unfold kappaRaw kappaZero
  have hC : (0 : ℝ) < x - 1 / 2 := by linarith
  have hB : (0 : ℝ) < 2 * x - (p - q * x) := by linarith
  have hkey : (2 : ℝ) + 4 * x - 8 * x ^ 2
      = 2 * x - (p - q * x) - 8 * meanRoot p q x := by
    unfold meanRoot meanShift meanWeight
    ring
  have hA : (4 : ℝ) * x - 2 = 4 * (x - 1 / 2) := by ring
  have hx3 : (4 : ℝ) * x - 3 = 4 * (x - 1 / 2) - 1 := by ring
  rw [hkey, hA, hx3]
  set B := 2 * x - (p - q * x) with hBdef
  set C := x - (1 : ℝ) / 2 with hCdef
  set F := meanRoot p q x with hFdef
  have hBne : B ≠ 0 := ne_of_gt hB
  have hCne : C ≠ 0 := ne_of_gt hC
  field_simp
  ring

end Monotone

section Algebra

/-- The cell comparison for `κ₂`, as pure algebra. -/
private theorem kappaTwo_cell_algebra {k1 k1lo k1hi k0 k0hi D Dlo Dhi : ℝ}
    (hk1lo : k1lo ≤ k1) (hk1hi : k1 ≤ k1hi) (hk1lo0 : 0 ≤ k1lo) (hk1hi1 : k1hi ≤ 1)
    (hk0 : k0 ≤ k0hi) (hk0L : k0 ≤ k1)
    (hDlo : Dlo ≤ D) (hDhi : D ≤ Dhi) (hDlo0 : 0 ≤ Dlo) (hDhi1 : Dhi ≤ 1) :
    k1lo + min (max (k1lo - k0hi) 0 * (1 - k1hi * Dhi / 2)) (k1lo * (1 - k1hi) * Dlo / 2)
      ≤ k1 + min ((k1 - k0) * (1 - k1 * D / 2)) (k1 * (1 - k1) * D / 2) := by
  have hk10 : 0 ≤ k1 := le_trans hk1lo0 hk1lo
  have hk1hi0 : 0 ≤ k1hi := le_trans hk10 hk1hi
  have hD0 : 0 ≤ D := le_trans hDlo0 hDlo
  have hprod : k1 * D ≤ k1hi * Dhi := mul_le_mul hk1hi hDhi hD0 hk1hi0
  have hprod1 : k1hi * Dhi ≤ 1 := by nlinarith
  have h1 : max (k1lo - k0hi) 0 * (1 - k1hi * Dhi / 2) ≤ (k1 - k0) * (1 - k1 * D / 2) := by
    refine mul_le_mul (max_le (by linarith) (by linarith)) (by linarith) (by linarith)
      (by linarith)
  have h2 : k1lo * (1 - k1hi) * Dlo / 2 ≤ k1 * (1 - k1) * D / 2 := by
    have ha : k1lo * (1 - k1hi) ≤ k1 * (1 - k1) :=
      mul_le_mul hk1lo (by linarith) (by linarith) hk10
    have hb : 0 ≤ k1lo * (1 - k1hi) := mul_nonneg hk1lo0 (by linarith)
    nlinarith
  linarith [min_le_min h1 h2]

/-- The integrand of `eq:mean-star` is at least the smaller of its two vertex values. -/
@[blueprint "lem_upsilon_lower"]
theorem upsilon_lower {W om Om Wlo Omhi y g : ℝ}
    (hWmono : Wlo ≤ W) (hOmmono : Omhi ≤ Om) (hslope : Om ≤ W + 2 * om)
    (hg0 : 0 ≤ g) (hg : g ≤ y) (hy1 : y ≤ 1) :
    min ((Wlo + Omhi) / 2) (Wlo * g + Omhi * (1 - g))
      ≤ W * y + om * max (2 * y - 1) 0 + Om * (1 - y) := by
  have hy0 : 0 ≤ y := le_trans hg0 hg
  rcases le_total y (1 / 2) with hy | hy
  · rw [max_eq_right (by linarith)]
    have h1 : Wlo * y + Omhi * (1 - y) ≤ W * y + om * 0 + Om * (1 - y) := by
      nlinarith
    refine le_trans ?_ h1
    rcases le_total Omhi Wlo with h | h
    · exact le_trans (min_le_right _ _) (by nlinarith)
    · exact le_trans (min_le_left _ _) (by nlinarith)
  · rw [max_eq_left (by linarith)]
    exact le_trans (min_le_left _ _) (by nlinarith)

end Algebra

section Weights

variable {b c xL x y : ℝ}

/-- `W_L` is nondecreasing to the right of `b`. -/
theorem meanW_mono (hc : 0 ≤ c) (hb : b ≤ 0) (hx : 0 < x) (hxy : x ≤ y) :
    meanW b c x ≤ meanW b c y := by
  have hxb : (0 : ℝ) < x - b := by linarith
  have hyb : (0 : ℝ) < y - b := by linarith
  have hsq : (x - b) ^ 2 ≤ (y - b) ^ 2 := by nlinarith
  have h : c / (y - b) ^ 2 ≤ c / (x - b) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hyb 2) (pow_pos hxb 2)]
    exact mul_le_mul_of_nonneg_left hsq hc
  unfold meanW meanOmega
  linarith

/-- `Ω_L` is nonincreasing on `(0, 1]`. -/
theorem meanCap_antitone (hc : 0 ≤ c) (hb : b ≤ 0) (hroot : c = xL * (xL - b)) (hxL : 0 < xL)
    (hxLB : xL ≤ meanB₀ y) (hx : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    meanCap b c y ≤ meanCap b c x := by
  have hy : (0 : ℝ) < y := lt_of_lt_of_le hx hxy
  have hB0y : (0 : ℝ) < meanB₀ y := by
    unfold meanB₀
    have : (0 : ℝ) < 1 / (4 * y) := by positivity
    linarith
  have hB0 : meanB₀ y ≤ meanB₀ x := by
    unfold meanB₀
    have h : (1 : ℝ) / (4 * y) ≤ 1 / (4 * x) := by gcongr
    linarith
  have hW : meanW b c (meanB₀ y) ≤ meanW b c (meanB₀ x) := meanW_mono hc hb hB0y hB0
  have hW0 : 0 ≤ meanW b c (meanB₀ y) := meanW_nonneg hb hroot hxL hxLB
  have hfr : (1 - y) / (4 * y ^ 2) ≤ (1 - x) / (4 * x ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hx.le hy.le, mul_nonneg (sub_nonneg.mpr hy1) hx.le]
  have hfr0 : (0 : ℝ) ≤ (1 - y) / (4 * y ^ 2) := div_nonneg (by linarith) (by positivity)
  unfold meanCap
  exact mul_le_mul hW hfr hfr0 (le_trans hW0 hW)

/-- The slope of the integrand past `1/2` is nonnegative. -/
theorem meanCap_le_slope (hc : 0 < c) (hb : b ≤ 0) (hroot : c = xL * (xL - b)) (hxL : 0 < xL)
    (hxLx : xL ≤ x) (hx : 3 / 4 ≤ x) (hx1 : x ≤ 1) (hslope : (1 - b) ^ 2 ≤ 18 * c) :
    meanCap b c x ≤ meanW b c x + 2 * meanOmega b c x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hW0 : 0 ≤ meanW b c x := meanW_nonneg hb hroot hxL hxLx
  have h2 : (0 : ℝ) ≤ (1 - x) / (4 * x ^ 2) := div_nonneg (by linarith) (by positivity)
  have hcap : meanCap b c x ≤ (1 - x) / (4 * x ^ 2) := by
    unfold meanCap
    nlinarith [meanW_le_one hc.le b (meanB₀ x)]
  have hcap2 : (1 - x) / (4 * x ^ 2) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hxb : (0 : ℝ) < x - b := by linarith
  have hsq : (x - b) ^ 2 ≤ (1 - b) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (show (0 : ℝ) ≤ 1 + x - 2 * b by linarith)]
  have h1 : c / (1 - b) ^ 2 ≤ c / (x - b) ^ 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (pow_pos hxb 2)]
    exact mul_le_mul_of_nonneg_left hsq hc.le
  have h3 : (1 : ℝ) / 18 ≤ c / (1 - b) ^ 2 := by
    rw [le_div_iff₀ (by nlinarith)]
    linarith
  unfold meanOmega
  linarith

end Weights

section Cell

variable {p q lo hi x : ℝ}

/-- On a cell the proportion `κ₂` at the dilation `u_L(x)` is at least the cell constant. -/
@[blueprint "lem_cell_kappa_two"]
theorem cellKappaTwoLo_le (hlo : 3 / 4 < lo) (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : meanShift q ≤ 2 * lo)
    (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2) (hFlo : 0 ≤ meanRoot p q lo)
    (huhi : 0 ≤ meanDil p q hi) (hule : meanDil p q lo < 2 * lo) :
    cellKappaTwoLo p q lo hi ≤ kappaTwo x (meanDil p q x) := by
  have hlo0 : (0 : ℝ) < lo := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hhi0 : (0 : ℝ) < hi := by linarith
  have humono1 : meanDil p q x ≤ meanDil p q lo := by
    unfold meanDil
    nlinarith
  have humono2 : meanDil p q hi ≤ meanDil p q x := by
    unfold meanDil
    nlinarith
  have hux : meanDil p q x < 2 * x := by linarith
  have huhi' : meanDil p q hi < 2 * hi := by linarith
  -- the three denominators
  have hdlo : (0 : ℝ) < (2 * lo - meanDil p q lo) * (lo - 1 / 2) :=
    mul_pos (by linarith) (by linarith)
  have hdx : (0 : ℝ) < (2 * x - meanDil p q x) * (x - 1 / 2) :=
    mul_pos (by linarith) (by linarith)
  have hdhi : (0 : ℝ) < (2 * hi - meanDil p q hi) * (hi - 1 / 2) :=
    mul_pos (by linarith) (by linarith)
  have hden1 : (2 * lo - meanDil p q lo) * (lo - 1 / 2)
      ≤ (2 * x - meanDil p q x) * (x - 1 / 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hden2 : (2 * x - meanDil p q x) * (x - 1 / 2)
      ≤ (2 * hi - meanDil p q hi) * (hi - 1 / 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  -- `F_L` is nondecreasing and nonnegative
  have hFx : meanRoot p q lo ≤ meanRoot p q x := meanRoot_mono (by linarith) hx1
  have hFhi : meanRoot p q x ≤ meanRoot p q hi := meanRoot_mono (by linarith) hx2
  -- the two bounds for the correction fraction
  have hfrac1 : 2 * meanRoot p q x / ((2 * x - meanDil p q x) * (x - 1 / 2))
      ≤ 2 * meanRoot p q hi / ((2 * lo - meanDil p q lo) * (lo - 1 / 2)) := by
    rw [div_le_div_iff₀ hdx hdlo]
    have ha : 2 * meanRoot p q x * ((2 * lo - meanDil p q lo) * (lo - 1 / 2))
        ≤ 2 * meanRoot p q hi * ((2 * lo - meanDil p q lo) * (lo - 1 / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hdlo.le
    have hbb : 2 * meanRoot p q hi * ((2 * lo - meanDil p q lo) * (lo - 1 / 2))
        ≤ 2 * meanRoot p q hi * ((2 * x - meanDil p q x) * (x - 1 / 2)) :=
      mul_le_mul_of_nonneg_left hden1 (by linarith)
    linarith
  have hfrac2 : 2 * meanRoot p q lo / ((2 * hi - meanDil p q hi) * (hi - 1 / 2))
      ≤ 2 * meanRoot p q x / ((2 * x - meanDil p q x) * (x - 1 / 2)) := by
    rw [div_le_div_iff₀ hdhi hdx]
    have ha : 2 * meanRoot p q lo * ((2 * x - meanDil p q x) * (x - 1 / 2))
        ≤ 2 * meanRoot p q x * ((2 * x - meanDil p q x) * (x - 1 / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hdx.le
    have hbb : 2 * meanRoot p q x * ((2 * x - meanDil p q x) * (x - 1 / 2))
        ≤ 2 * meanRoot p q x * ((2 * hi - meanDil p q hi) * (hi - 1 / 2)) :=
      mul_le_mul_of_nonneg_left hden2 (by linarith)
    linarith
  have hfrac0 : (0 : ℝ) ≤ 2 * meanRoot p q hi / ((2 * lo - meanDil p q lo) * (lo - 1 / 2)) :=
    div_nonneg (by linarith) hdlo.le
  have hraw : kappaRaw x (meanDil p q x)
      = 1 - 2 * meanRoot p q x / ((2 * x - meanDil p q x) * (x - 1 / 2)) :=
    kappaRaw_meanDil_eq (by linarith) hux
  -- the two bounds for `κ₁`
  have hk1lo : cellKappaOneLo p q lo hi ≤ kappaOne x (meanDil p q x) := by
    unfold cellKappaOneLo kappaOne
    refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
    · exact le_trans (kappaZero_mono (by linarith) hx1) (kappaZero_lt_one (by linarith)).le
    · exact le_trans (kappaZero_mono (by linarith) hx1)
        (kappaZero_le_kappaRaw (by linarith) hA hux)
    · linarith
    · rw [hraw]
      linarith
  have hk1hi : kappaOne x (meanDil p q x) ≤ cellKappaOneHi p q lo hi := by
    unfold cellKappaOneHi kappaOne
    refine le_min (min_le_left _ _) ?_
    refine le_trans (min_le_right _ _) ?_
    rw [hraw]
    linarith
  -- the remaining comparisons
  have hk0 : kappaZero x ≤ kappaZero hi := kappaZero_mono (by linarith) hx2
  have hk0L : kappaZero x ≤ kappaOne x (meanDil p q x) :=
    kappaZero_le_kappaOne (by linarith) hA hux
  have hDlo : coverDepth lo (meanDil p q lo) ≤ coverDepth x (meanDil p q x) :=
    coverDepth_meanDil_mono hp hlo0 hx1
  have hDhi : coverDepth x (meanDil p q x) ≤ coverDepth hi (meanDil p q hi) :=
    coverDepth_meanDil_mono hp hx0 hx2
  have hDlo0 : 0 ≤ coverDepth lo (meanDil p q lo) := (coverDepth_pos hlo0 hule).le
  have hDhi1 : coverDepth hi (meanDil p q hi) ≤ 1 := coverDepth_le_one hhi0 huhi
  have hk1lo0 : 0 ≤ cellKappaOneLo p q lo hi :=
    le_trans (kappaZero_nonneg (by linarith)) (le_max_left _ _)
  have hk1hi1 : cellKappaOneHi p q lo hi ≤ 1 := min_le_left _ _
  unfold cellKappaTwoLo kappaTwo
  exact kappaTwo_cell_algebra hk1lo hk1hi hk1lo0 hk1hi1 hk0 hk0L hDlo hDhi hDlo0 hDhi1

theorem cellKappaOneLo_nonneg (hlo : 3 / 4 ≤ lo) : 0 ≤ cellKappaOneLo p q lo hi :=
  le_trans (kappaZero_nonneg hlo) (le_max_left _ _)

theorem cellKappaOneHi_le_one : cellKappaOneHi p q lo hi ≤ 1 := min_le_left _ _

theorem cellKappaTwoLo_nonneg (hlo : 3 / 4 ≤ lo) (hlo0 : 0 < lo) (hlohi : lo ≤ hi)
    (hq : 0 ≤ q) (hule : meanDil p q lo < 2 * lo) (huhi : 0 ≤ meanDil p q hi) :
    0 ≤ cellKappaTwoLo p q lo hi := by
  have hhi0 : (0 : ℝ) < hi := lt_of_lt_of_le hlo0 hlohi
  have humono : meanDil p q hi ≤ meanDil p q lo := by
    unfold meanDil
    nlinarith
  have huhi' : meanDil p q hi < 2 * hi := by linarith
  have h1 := cellKappaOneLo_nonneg (p := p) (q := q) (hi := hi) hlo
  have h2 : cellKappaOneHi p q lo hi ≤ 1 := cellKappaOneHi_le_one
  have hDlo : 0 ≤ coverDepth lo (meanDil p q lo) := (coverDepth_pos hlo0 hule).le
  have hDhi0 : 0 ≤ coverDepth hi (meanDil p q hi) := (coverDepth_pos hhi0 huhi').le
  have hDhi1 : coverDepth hi (meanDil p q hi) ≤ 1 := coverDepth_le_one hhi0 huhi
  have ht1 : 0 ≤ max (cellKappaOneLo p q lo hi - kappaZero hi) 0 *
      (1 - cellKappaOneHi p q lo hi * coverDepth hi (meanDil p q hi) / 2) := by
    refine mul_nonneg (le_max_right _ _) ?_
    nlinarith [mul_nonneg hDhi0 (sub_nonneg.mpr h2)]
  have ht2 : 0 ≤ cellKappaOneLo p q lo hi * (1 - cellKappaOneHi p q lo hi) *
      coverDepth lo (meanDil p q lo) / 2 := by
    have := mul_nonneg (mul_nonneg h1 (sub_nonneg.mpr h2)) hDlo
    linarith
  unfold cellKappaTwoLo
  linarith [le_min ht1 ht2]

theorem cellGain_nonneg (h0 : 0 ≤ cellKappaTwoLo p q lo hi) : 0 ≤ cellGain p q lo hi :=
  div_nonneg h0 (by linarith)

/-- The cell constant for the tail is a lower bound for the tail, by `eq:tail2`. -/
@[blueprint "lem_cell_gain"]
theorem cellGain_le_of_tail {κ y : ℝ} (hκ : cellKappaTwoLo p q lo hi ≤ κ)
    (h0 : 0 ≤ cellKappaTwoLo p q lo hi) (htail : κ * (1 - y) ≤ y) (hy1 : y ≤ 1) :
    cellGain p q lo hi ≤ y := by
  unfold cellGain
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hκ (sub_nonneg.mpr hy1)]

/-- The integrand of `eq:mean-star` is at least the cell constant throughout the cell. -/
@[blueprint "lem_cell_lower"]
theorem cellLower_le {G : ℝ → ℝ}
    (hWmono : meanW (meanShift q) (meanWeight p) lo ≤ meanW (meanShift q) (meanWeight p) x)
    (hCapmono : meanCap (meanShift q) (meanWeight p) hi
      ≤ meanCap (meanShift q) (meanWeight p) x)
    (hslope : meanCap (meanShift q) (meanWeight p) x
      ≤ meanW (meanShift q) (meanWeight p) x + 2 * meanOmega (meanShift q) (meanWeight p) x)
    (hg0 : 0 ≤ cellGain p q lo hi) (hg : cellGain p q lo hi ≤ G x) (hG1 : G x ≤ 1) :
    cellLower p q lo hi ≤ meanIntegrand (meanShift q) (meanWeight p) G x
      + meanCap (meanShift q) (meanWeight p) x * (1 - G x) := by
  unfold cellLower meanIntegrand
  exact upsilon_lower hWmono hCapmono hslope hg0 hg hG1

/-- The integrand of `eq:mean-star` is at least the cell constant throughout the cell,
with all the monotonicity discharged from the geometry of the cell. -/
@[blueprint "lem_integrand_cell_lower"]
theorem integrand_cell_lower {xL : ℝ} {G : ℝ → ℝ}
    (hc : 0 < meanWeight p) (hb : meanShift q ≤ 0)
    (hroot : meanWeight p = xL * (xL - meanShift q)) (hxL : 0 < xL)
    (hslope18 : (1 - meanShift q) ^ 2 ≤ 18 * meanWeight p)
    (hxLlo : xL ≤ lo) (hB0hi : xL ≤ meanB₀ hi)
    (hlo : 3 / 4 < lo) (hx1 : lo ≤ x) (hx2 : x ≤ hi) (hhi : hi < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hA : 0 ≤ 2 + 4 * x - 8 * x ^ 2)
    (hFlo : 0 ≤ meanRoot p q lo)
    (hule : meanDil p q lo < 2 * lo) (huhi : 0 ≤ meanDil p q hi)
    (htail2 : kappaTwo x (meanDil p q x) * (1 - G x) ≤ G x) (hG1 : G x ≤ 1) :
    cellLower p q lo hi ≤ meanIntegrand (meanShift q) (meanWeight p) G x
      + meanCap (meanShift q) (meanWeight p) x * (1 - G x) := by
  have hlo0 : (0 : ℝ) < lo := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hB0x : xL ≤ meanB₀ x := by
    refine le_trans hB0hi ?_
    unfold meanB₀
    have h : (1 : ℝ) / (4 * hi) ≤ 1 / (4 * x) := by gcongr
    linarith
  have hWmono : meanW (meanShift q) (meanWeight p) lo ≤ meanW (meanShift q) (meanWeight p) x :=
    meanW_mono hc.le hb hlo0 hx1
  have hCapmono : meanCap (meanShift q) (meanWeight p) hi
      ≤ meanCap (meanShift q) (meanWeight p) x :=
    meanCap_antitone hc.le hb hroot hxL hB0hi hx0 hx2 (by linarith)
  have hslope : meanCap (meanShift q) (meanWeight p) x
      ≤ meanW (meanShift q) (meanWeight p) x + 2 * meanOmega (meanShift q) (meanWeight p) x :=
    meanCap_le_slope hc hb hroot hxL (le_trans hxLlo hx1) (by linarith) (by linarith) hslope18
  have hk2 : cellKappaTwoLo p q lo hi ≤ kappaTwo x (meanDil p q x) :=
    cellKappaTwoLo_le hlo hx1 hx2 hp hq (by linarith) hA hFlo huhi hule
  have hk2nn : 0 ≤ cellKappaTwoLo p q lo hi :=
    cellKappaTwoLo_nonneg hlo.le hlo0 (le_trans hx1 hx2) hq hule huhi
  exact cellLower_le hWmono hCapmono hslope (cellGain_nonneg hk2nn)
    (cellGain_le_of_tail hk2 hk2nn htail2 hG1) hG1

end Cell

end PartitionParityEtaPowers.Exponents
