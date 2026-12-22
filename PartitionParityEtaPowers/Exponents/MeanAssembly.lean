/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents.MeanQuadrature

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Assembling the mean bound of §10.5

`meanQuadratureBound` puts `eq:mean-star`, the cell bounds and the exact-arithmetic
evaluation together: the mean of a weak occupation limit is at least `a_L + Q/scale`,
where `a_L` is a rational lower bound for the base point and `Q` is the integer the
kernel computes from the cell data.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open MeasureTheory Set

/-- The bound of §10.5 for the mean of a weak occupation limit. -/
@[blueprint "lem_mean_quadrature_bound"]
theorem meanQuadratureBound {p q aL xL R mL : ℝ} {bL cL pF qF : Frac}
    {x0 step xend scale : ℤ} (N : ℕ) (Q : ℤ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsum : cellUnitSum bL cL pF qF x0 step xend scale N 0 = Q)
    (hbF : FOK bL (meanShift q)) (hcF : FOK cL (meanWeight p))
    (hpF : FOK pF p) (hqF : FOK qF q)
    (hstep : 0 ≤ step) (hx0xe : x0 ≤ xend) (hend : xend ≤ x0 + step * N) (hscale : 0 < scale)
    (hb : meanShift q ≤ 0) (hc : 0 < meanWeight p) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hxL : 0 < xL) (hroot : meanWeight p = xL * (xL - meanShift q))
    (hslope18 : (1 - meanShift q) ^ 2 ≤ 18 * meanWeight p)
    (haL : aL ≤ xL) (hxLx0 : xL ≤ (x0 : ℝ) / 1000000)
    (hlo34 : 3 / 4 < (x0 : ℝ) / 1000000) (hxe : (xend : ℝ) / 1000000 ≤ R) (hR1 : R < 1)
    (hule : meanDil p q ((x0 : ℝ) / 1000000) < 2 * ((x0 : ℝ) / 1000000))
    (huhi : 0 ≤ meanDil p q ((xend : ℝ) / 1000000))
    (hFx0 : 0 ≤ meanRoot p q ((x0 : ℝ) / 1000000))
    (hmL : 0 < mL) (hmLxL : mL < xL) (hxLR : xL < R)
    (hsupp : ν (Icc mL 1)ᶜ = 0)
    (hB1R : R ≤ meanLine (meanShift q) (meanWeight p) mL)
    (hB1one : meanLine (meanShift q) (meanWeight p) mL ≤ 1)
    (hB0one : meanB₀ xL ≤ 1) (hB0R : meanB₀ R = R)
    (htail1 : ∀ x ∈ Ioo mL xL, 1 - ν.real (Ici x)
      ≤ ν.real (Ici (meanLine (meanShift q) (meanWeight p) x)))
    (htail2 : ∀ x ∈ Icc ((x0 : ℝ) / 1000000) ((xend : ℝ) / 1000000),
      kappaTwo x (meanDil p q x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici x))
    (htail3 : ∀ x ∈ Icc xL R, (1 - x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici (meanB₀ x)))
    (hA : ∀ x ∈ Icc ((x0 : ℝ) / 1000000) ((xend : ℝ) / 1000000),
      0 ≤ 2 + 4 * x - 8 * x ^ 2) :
    aL + (Q : ℝ) / (scale : ℝ) ≤ ∫ s, s ∂ν := by
  set G : ℝ → ℝ := fun z ↦ ν.real (Ici z) with hGdef
  set Φ : ℝ → ℝ := fun x ↦ meanIntegrand (meanShift q) (meanWeight p) G x
    + meanCap (meanShift q) (meanWeight p) x * (1 - G x) with hΦdef
  have hanti : Antitone G := fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)
  have hG0 : ∀ z, 0 ≤ G z := fun _ ↦ measureReal_nonneg
  have hunivone : ν.real univ = 1 := by simp [Measure.real]
  have hG1 : ∀ z, G z ≤ 1 := by
    intro z
    have h := measureReal_mono (μ := ν) (subset_univ (Ici z)) (measure_ne_top ν _)
    rwa [hunivone] at h
  have hx0R : (0 : ℝ) < (x0 : ℝ) / 1000000 := by linarith
  have hx0xeR : (x0 : ℝ) / 1000000 ≤ (xend : ℝ) / 1000000 := by
    have h : ((x0 : ℤ) : ℝ) ≤ ((xend : ℤ) : ℝ) := by exact_mod_cast hx0xe
    gcongr
  have hxeR : (0 : ℝ) < (xend : ℝ) / 1000000 := lt_of_lt_of_le hx0R hx0xeR
  have hRpos : (0 : ℝ) < R := lt_trans hxL hxLR
  -- `B₀` of anything at most `R` is at least `R`
  have hB0ge : ∀ z : ℝ, 0 < z → z ≤ R → xL ≤ meanB₀ z := by
    intro z hz hzR
    have h := meanB₀_antitone hz hzR
    rw [hB0R] at h
    linarith
  -- integrability
  have hint : ∀ u v : ℝ, 0 < u → 0 < v → IntervalIntegrable Φ volume u v := by
    intro u v hu hv
    exact integrand_intervalIntegrable hb hanti hu hv
  -- the integrand is nonnegative on `[x_L, R]`
  have hnn : ∀ z : ℝ, xL ≤ z → z ≤ R → 0 ≤ Φ z := by
    intro z hz hzR
    exact integrand_nonneg hc.le hb hroot hxL hz
      (hB0ge z (lt_of_lt_of_le hxL hz) hzR) (by linarith) (hG0 z) (hG1 z)
  -- `eq:mean-star`
  have hstar : xL + ∫ x in xL..R, Φ x ≤ ∫ s, s ∂ν :=
    meanStar ν hb hc hxL hroot hmL hmLxL hxLR hR1 hsupp hB1R hB1one hB0one hB0R htail1 htail3
  -- the cell bounds
  have hcell : ∀ i < N, ∀ x ∈ Icc (gridR x0 step xend i) (gridR x0 step xend (i + 1)),
      cellLower p q (gridR x0 step xend i) (gridR x0 step xend (i + 1)) ≤ Φ x := by
    intro i _ x hx
    have hlo : 3 / 4 < gridR x0 step xend i := lt_of_lt_of_le hlo34 (le_gridR hstep hx0xe i)
    have hmono : gridR x0 step xend i ≤ gridR x0 step xend (i + 1) := gridR_mono hstep i
    have hhiR : gridR x0 step xend (i + 1) ≤ (xend : ℝ) / 1000000 := gridR_le (i + 1)
    have hhi1 : gridR x0 step xend (i + 1) < 1 := by linarith
    have hlo0 : (0 : ℝ) < gridR x0 step xend i := by linarith
    have hxLlo : xL ≤ gridR x0 step xend i := le_trans hxLx0 (le_gridR hstep hx0xe i)
    have hB0hi : xL ≤ meanB₀ (gridR x0 step xend (i + 1)) :=
      hB0ge _ (by linarith) (by linarith)
    have hFlo : 0 ≤ meanRoot p q (gridR x0 step xend i) :=
      le_trans hFx0 (meanRoot_mono (by linarith) (le_gridR hstep hx0xe i))
    have hulei : meanDil p q (gridR x0 step xend i) < 2 * gridR x0 step xend i := by
      have h1 : meanDil p q (gridR x0 step xend i) ≤ meanDil p q ((x0 : ℝ) / 1000000) := by
        unfold meanDil
        nlinarith [le_gridR hstep hx0xe i]
      nlinarith [le_gridR hstep hx0xe i]
    have huhii : 0 ≤ meanDil p q (gridR x0 step xend (i + 1)) := by
      have h1 : meanDil p q ((xend : ℝ) / 1000000)
          ≤ meanDil p q (gridR x0 step xend (i + 1)) := by
        unfold meanDil
        nlinarith
      linarith
    have hxmem : x ∈ Icc ((x0 : ℝ) / 1000000) ((xend : ℝ) / 1000000) :=
      ⟨le_trans (le_gridR hstep hx0xe i) hx.1, le_trans hx.2 hhiR⟩
    exact integrand_cell_lower hc hb hroot hxL hslope18 hxLlo hB0hi hlo hx.1 hx.2 hhi1 hp hq
      (hA x hxmem) hFlo hulei huhii (htail2 x hxmem) (hG1 x)
  -- the quadrature bound
  have hquad : (Q : ℝ) / (scale : ℝ)
      ≤ ∫ x in ((x0 : ℝ) / 1000000)..((xend : ℝ) / 1000000), Φ x :=
    quadrature_le N Q hsum hstep hx0xe hend hscale hbF hcF hpF hqF hlo34 (by linarith)
      hb hq hule huhi (fun i j ↦ hint _ _ (by
        have := le_gridR hstep hx0xe i; linarith) (by
        have := le_gridR hstep hx0xe j; linarith)) hcell
  -- the dropped end pieces are nonnegative
  have hA1 : (0 : ℝ) ≤ ∫ x in xL..((x0 : ℝ) / 1000000), Φ x :=
    intervalIntegral.integral_nonneg hxLx0 (fun z hz ↦ hnn z hz.1 (by linarith [hz.2]))
  have hA2 : (0 : ℝ) ≤ ∫ x in ((xend : ℝ) / 1000000)..R, Φ x :=
    intervalIntegral.integral_nonneg hxe (fun z hz ↦ hnn z (by linarith [hz.1]) hz.2)
  have hsplit1 : (∫ x in xL..((x0 : ℝ) / 1000000), Φ x)
      + (∫ x in ((x0 : ℝ) / 1000000)..((xend : ℝ) / 1000000), Φ x)
      = ∫ x in xL..((xend : ℝ) / 1000000), Φ x :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _ hxL hx0R) (hint _ _ hx0R hxeR)
  have hsplit2 : (∫ x in xL..((xend : ℝ) / 1000000), Φ x)
      + (∫ x in ((xend : ℝ) / 1000000)..R, Φ x) = ∫ x in xL..R, Φ x :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _ hxL hxeR) (hint _ _ hxeR hRpos)
  linarith

end PartitionParityEtaPowers.Exponents
