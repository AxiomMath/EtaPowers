/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PartitionParityEtaPowers.Exponents.MeanTails

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The integral bound `eq:mean-star`

Write `G(z) = ν[z, ∞)` for the tail of a weak occupation limit supported on `[m_L, 1]`.
The mean of `ν` is `∫₀¹ G`, and §10.5 bounds that integral below by `x_L` plus an integral
over `[x_L, R]` of `Υ_x(G(x))`, where

* `meanOmega b c z = c/(z - b)²` is the Jacobian `ω_L` of the substitution `z = B_1(x)`;
* `meanW b c = 1 - meanOmega b c` is the weight `W_L` left after that substitution;
* `meanCap b c x = W_L(B_0 x)(1 - x)/(4x²)` is the weight `Ω_L` left after `z = B_0(x)`.

The deficit `∫_{m_L}^{x_L}(1 - G)` is moved above `x_L` by `eq:tail1` and the substitution
`z = B_1(x)`, using the identity `G - ω_L min{G, 1-G} = W_L G + ω_L (2G - 1)_+`; the second
substitution `z = B_0(x)` turns the mass on `[R, B_0(x_L)]` into the term `Ω_L(1 - G)` by
`eq:tail3`.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Filter MeasureTheory Set

/-- The Jacobian `ω_L(z) = c/(z - b)²` of the substitution `z = B_1(x)`. -/
@[blueprint "def_mean_omega"]
noncomputable def meanOmega (b c z : ℝ) : ℝ := c / (z - b) ^ 2

/-- The weight `W_L = 1 - ω_L`. -/
@[blueprint "def_mean_weight_W"]
noncomputable def meanW (b c z : ℝ) : ℝ := 1 - meanOmega b c z

/-- The fixed-point map `B_1(x) = b + c/x` of `eq:tail1`. -/
@[blueprint "def_mean_line"]
noncomputable def meanLine (b c x : ℝ) : ℝ := b + c / x

/-- The weight `Ω_L(x) = W_L(B_0 x)(1 - x)/(4x²)`. -/
@[blueprint "def_mean_cap"]
noncomputable def meanCap (b c x : ℝ) : ℝ := meanW b c (meanB₀ x) * ((1 - x) / (4 * x ^ 2))

/-- The integrand `W_L G + ω_L (2G - 1)_+` left on `[x_L, B_1(m_L)]`. -/
@[blueprint "def_mean_integrand"]
noncomputable def meanIntegrand (b c : ℝ) (G : ℝ → ℝ) (z : ℝ) : ℝ :=
  meanW b c z * G z + meanOmega b c z * max (2 * G z - 1) 0

section Basic

variable {b c xL z : ℝ}

theorem meanOmega_nonneg (hc : 0 ≤ c) (b z : ℝ) : 0 ≤ meanOmega b c z :=
  div_nonneg hc (sq_nonneg _)

theorem meanW_le_one (hc : 0 ≤ c) (b z : ℝ) : meanW b c z ≤ 1 := by
  unfold meanW
  linarith [meanOmega_nonneg hc b z]

/-- Above the base point `x_L` the weight `W_L` is nonnegative. -/
theorem meanW_nonneg (hb : b ≤ 0) (hroot : c = xL * (xL - b)) (hxL : 0 < xL) (hz : xL ≤ z) :
    0 ≤ meanW b c z := by
  have h1 : 0 < xL - b := by linarith
  have h2 : xL - b ≤ z - b := by linarith
  have h3 : c ≤ (z - b) ^ 2 := by nlinarith
  unfold meanW meanOmega
  rw [sub_nonneg, div_le_one (by nlinarith)]
  exact h3

theorem meanOmega_meanLine {x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) :
    meanOmega b c (meanLine b c x) = x ^ 2 / c := by
  unfold meanOmega meanLine
  rw [show b + c / x - b = c / x by ring, div_pow]
  field_simp

/-- The identity `G - ω_L min{G, 1-G} = W_L G + ω_L (2G - 1)_+`. -/
@[blueprint "lem_mean_integrand_eq"]
theorem meanIntegrand_eq (b c : ℝ) (G : ℝ → ℝ) (z : ℝ) :
    meanIntegrand b c G z = G z - meanOmega b c z * min (G z) (1 - G z) := by
  unfold meanIntegrand meanW
  rcases le_total (G z) (1 - G z) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

theorem hasDerivAt_meanLine {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (meanLine b c) (-(c / x ^ 2)) x := by
  have h : HasDerivAt (fun y : ℝ ↦ b + c * y⁻¹) (c * -(x ^ 2)⁻¹) x :=
    ((hasDerivAt_inv hx).const_mul c).const_add b
  have heq : (fun y : ℝ ↦ b + c * y⁻¹) = meanLine b c := by
    funext y
    unfold meanLine
    rw [div_eq_mul_inv]
  rw [heq] at h
  convert h using 1
  ring

theorem hasDerivAt_meanB₀ {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt meanB₀ (-(1 / (4 * x ^ 2))) x := by
  have h : HasDerivAt (fun y : ℝ ↦ 1 / 2 + (4 : ℝ)⁻¹ * y⁻¹) ((4 : ℝ)⁻¹ * -(x ^ 2)⁻¹) x :=
    ((hasDerivAt_inv hx).const_mul (4 : ℝ)⁻¹).const_add (1 / 2)
  have heq : (fun y : ℝ ↦ 1 / 2 + (4 : ℝ)⁻¹ * y⁻¹) = meanB₀ := by
    funext y
    simp only [meanB₀, one_div, mul_inv]
  rw [heq] at h
  convert h using 1
  ring

theorem continuousOn_meanOmega (hb : b ≤ 0) {s : Set ℝ} (hs : ∀ w ∈ s, 0 < w) :
    ContinuousOn (meanOmega b c) s := by
  unfold meanOmega
  refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) ?_
  intro w hw
  exact pow_ne_zero 2 (ne_of_gt (show (0 : ℝ) < w - b by linarith [hs w hw]))

theorem continuousOn_meanW (hb : b ≤ 0) {s : Set ℝ} (hs : ∀ w ∈ s, 0 < w) :
    ContinuousOn (meanW b c) s := continuousOn_const.sub (continuousOn_meanOmega hb hs)

theorem meanB₀_antitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : meanB₀ v ≤ meanB₀ u := by
  unfold meanB₀
  have h : (1 : ℝ) / (4 * v) ≤ 1 / (4 * u) := by gcongr
  linarith

theorem continuousOn_meanB₀ {s : Set ℝ} (hs : ∀ w ∈ s, 0 < w) : ContinuousOn meanB₀ s := by
  unfold meanB₀
  refine continuousOn_const.add (continuousOn_const.div
    (continuousOn_const.mul continuousOn_id) (fun w hw ↦ ?_))
  have hw0 : (0 : ℝ) < w := hs w hw
  change (4 : ℝ) * w ≠ 0
  exact ne_of_gt (by linarith)

theorem continuousOn_meanCap (hb : b ≤ 0) {s : Set ℝ} (hs : ∀ w ∈ s, 0 < w) :
    ContinuousOn (meanCap b c) s := by
  have hmaps : MapsTo meanB₀ s (Ioi (0 : ℝ)) := by
    intro w hw
    have hw0 : (0 : ℝ) < w := hs w hw
    have h1 : (0 : ℝ) < 1 / (4 * w) := by positivity
    unfold meanB₀
    exact lt_of_lt_of_le (by linarith : (0:ℝ) < 1 / 2 + 1 / (4 * w)) le_rfl
  unfold meanCap
  refine ((continuousOn_meanW hb (fun w hw ↦ hw)).comp (continuousOn_meanB₀ hs) hmaps).mul
    (((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.mul (continuousOn_id.pow 2))) ?_)
  intro w hw
  have hw0 : (0 : ℝ) < w := hs w hw
  change (4 : ℝ) * w ^ 2 ≠ 0
  exact ne_of_gt (by nlinarith)

theorem meanCap_nonneg (hb : b ≤ 0) (hroot : c = xL * (xL - b)) (hxL : 0 < xL)
    (hB0 : xL ≤ meanB₀ z) (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ meanCap b c z := by
  unfold meanCap
  exact mul_nonneg (meanW_nonneg hb hroot hxL hB0)
    (div_nonneg (by linarith) (by positivity))

/-- The integrand of `eq:mean-star` is nonnegative above the base point. -/
@[blueprint "lem_integrand_nonneg"]
theorem integrand_nonneg {G : ℝ → ℝ} (hc : 0 ≤ c) (hb : b ≤ 0) (hroot : c = xL * (xL - b))
    (hxL : 0 < xL) (hxLz : xL ≤ z) (hB0 : xL ≤ meanB₀ z) (hz1 : z ≤ 1)
    (hG0 : 0 ≤ G z) (hG1 : G z ≤ 1) :
    0 ≤ meanIntegrand b c G z + meanCap b c z * (1 - G z) := by
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le hxL hxLz
  have hW : 0 ≤ meanW b c z := meanW_nonneg hb hroot hxL hxLz
  have hom : 0 ≤ meanOmega b c z := meanOmega_nonneg hc b z
  have hmax : 0 ≤ max (2 * G z - 1) 0 := le_max_right _ _
  have hCap : 0 ≤ meanCap b c z := meanCap_nonneg hb hroot hxL hB0 hz0 hz1
  unfold meanIntegrand
  have h1 := mul_nonneg hW hG0
  have h2 := mul_nonneg hom hmax
  have h3 := mul_nonneg hCap (sub_nonneg.mpr hG1)
  linarith

/-- The integrand of `eq:mean-star` is interval integrable away from the origin. -/
@[blueprint "lem_integrand_integrable"]
theorem integrand_intervalIntegrable {G : ℝ → ℝ} (hb : b ≤ 0) (hanti : Antitone G)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun z ↦ meanIntegrand b c G z + meanCap b c z * (1 - G z))
      volume u v := by
  have hpos : ∀ w ∈ uIcc u v, (0 : ℝ) < w := fun w hw ↦
    lt_of_lt_of_le (lt_inf_iff.mpr ⟨hu, hv⟩) hw.1
  have hG : IntervalIntegrable G volume u v := hanti.intervalIntegrable
  have hm : AntitoneOn (fun z ↦ max (2 * G z - 1) 0) (uIcc u v) := by
    intro z₁ _ z₂ _ h
    exact max_le_max (by linarith [hanti h]) le_rfl
  have h1 : IntervalIntegrable (meanIntegrand b c G) volume u v := by
    have heq : meanIntegrand b c G
        = fun z ↦ meanW b c z * G z + meanOmega b c z * max (2 * G z - 1) 0 := rfl
    rw [heq]
    exact (hG.continuousOn_mul (continuousOn_meanW hb hpos)).add
      ((hm.intervalIntegrable (μ := volume)).continuousOn_mul
        (continuousOn_meanOmega (c := c) hb hpos))
  exact h1.add ((intervalIntegrable_const.sub hG).continuousOn_mul (continuousOn_meanCap hb hpos))

end Basic

section Star

variable {b c mL xL R : ℝ}

/-- `eq:mean-star`: the mean of a weak limit is at least `x_L` plus the integral of
`Υ_x(G(x))` over `[x_L, R]`. -/
@[blueprint "lem_mean_star"]
theorem meanStar (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hb : b ≤ 0) (hc : 0 < c) (hxL : 0 < xL) (hroot : c = xL * (xL - b))
    (hmL : 0 < mL) (hmLxL : mL < xL) (hxLR : xL < R) (hR1 : R < 1)
    (hsupp : ν (Icc mL 1)ᶜ = 0)
    (hB1R : R ≤ meanLine b c mL) (hB1one : meanLine b c mL ≤ 1)
    (hB0one : meanB₀ xL ≤ 1) (hB0R : meanB₀ R = R)
    (htail1 : ∀ x ∈ Ioo mL xL, 1 - ν.real (Ici x) ≤ ν.real (Ici (meanLine b c x)))
    (htail3 : ∀ x ∈ Icc xL R, (1 - x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici (meanB₀ x))) :
    xL + ∫ x in xL..R, (meanIntegrand b c (fun z ↦ ν.real (Ici z)) x
      + meanCap b c x * (1 - ν.real (Ici x))) ≤ ∫ s, s ∂ν := by
  set G : ℝ → ℝ := fun z ↦ ν.real (Ici z) with hGdef
  set g : ℝ → ℝ := fun z ↦ G z - meanIntegrand b c G z with hgdef
  have hanti : Antitone G := fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)
  have hG0 : ∀ z, 0 ≤ G z := fun _ ↦ measureReal_nonneg
  have hunivone : ν.real univ = 1 := by simp [Measure.real]
  have hG1 : ∀ z, G z ≤ 1 := by
    intro z
    have h := measureReal_mono (μ := ν) (subset_univ (Ici z)) (measure_ne_top ν _)
    rwa [hunivone] at h
  have hGint : ∀ p q : ℝ, IntervalIntegrable G volume p q := fun _ _ ↦ hanti.intervalIntegrable
  have hcne : c ≠ 0 := hc.ne'
  have hxLne : xL ≠ 0 := hxL.ne'
  -- the layer cake identity
  have hs : ∀ᵐ s ∂ν, s ∈ Icc mL 1 := mem_ae_iff.mpr hsupp
  have hi : Integrable (fun s ↦ s - mL) ν := Integrable.of_bound
    ((continuous_id.sub continuous_const).aestronglyMeasurable) (1 - mL) (by
      filter_upwards [hs] with s hs'
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs'.1)] using
        sub_le_sub_right hs'.2 mL)
  have hid : Integrable (fun s : ℝ ↦ s) ν := by
    have hi' : Integrable (fun s : ℝ ↦ (s - mL) + mL) ν := hi.add (integrable_const mL)
    simpa only [sub_add_cancel] using hi'
  have hmean : (∫ s, s ∂ν) - mL = ∫ x in mL..1, G x := by
    have hcl := hi.integral_eq_integral_Ioc_meas_le
      (hs.mono fun s h ↦ sub_nonneg.mpr h.1) (hs.mono fun s h ↦ sub_le_sub_right h.2 mL)
    rw [integral_sub hid (integrable_const mL)] at hcl
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hcl
    have hsets (d : ℝ) : {s : ℝ | d ≤ s - mL} = Ici (mL + d) := by
      ext s
      change d ≤ s - mL ↔ mL + d ≤ s
      constructor <;> intro h <;> linarith
    simp only [hsets] at hcl
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1 - mL)] at hcl
    change (∫ s, s ∂ν) - mL = ∫ x in (0 : ℝ)..1 - mL, G (mL + x) at hcl
    simpa only [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel] using hcl
  -- monotonicity of the two Möbius maps on the positive axis
  have hB1anti : ∀ {p q : ℝ}, 0 < p → p ≤ q → meanLine b c q ≤ meanLine b c p := by
    intro p q hp hpq
    have hcq : c / q ≤ c / p := by
      have := hc.le
      gcongr
    unfold meanLine
    linarith
  have hB0anti : ∀ {p q : ℝ}, 0 < p → p ≤ q → meanB₀ q ≤ meanB₀ p := by
    intro p q hp hpq
    have h1 : (1 : ℝ) / (4 * q) ≤ 1 / (4 * p) := by gcongr
    unfold meanB₀
    linarith
  have hB0pos : ∀ {p : ℝ}, 0 < p → 0 < meanB₀ p := by
    intro p hp
    unfold meanB₀
    have : (0 : ℝ) < 1 / (4 * p) := by positivity
    linarith
  -- the base point is the fixed point of `B₁`
  have hB1xL : meanLine b c xL = xL := by
    unfold meanLine
    rw [hroot, mul_div_cancel_left₀ (xL - b) hxLne]
    ring
  -- positions of the five subdivision points
  have hRpos : (0 : ℝ) < R := lt_trans hxL hxLR
  have hB1mLpos : (0 : ℝ) < meanLine b c mL := lt_of_lt_of_le hRpos hB1R
  have hB0xLpos : (0 : ℝ) < meanB₀ xL := hB0pos hxL
  have hRB0 : R ≤ meanB₀ xL := by
    rw [← hB0R]
    exact hB0anti hxL hxLR.le
  -- integrability of the three integrands on intervals of positive numbers
  have hposU : ∀ {p q : ℝ}, 0 < p → 0 < q → ∀ w ∈ uIcc p q, (0 : ℝ) < w := by
    intro p q hp hq w hw
    exact lt_of_lt_of_le (lt_inf_iff.mpr ⟨hp, hq⟩) hw.1
  have hWGint : ∀ {p q : ℝ}, 0 < p → 0 < q →
      IntervalIntegrable (fun z ↦ meanW b c z * G z) volume p q := by
    intro p q hp hq
    exact (hGint p q).continuousOn_mul (continuousOn_meanW hb (hposU hp hq))
  have hMIint : ∀ {p q : ℝ}, 0 < p → 0 < q →
      IntervalIntegrable (meanIntegrand b c G) volume p q := by
    intro p q hp hq
    have hm : AntitoneOn (fun z ↦ max (2 * G z - 1) 0) (uIcc p q) := by
      intro z₁ _ z₂ _ h
      exact max_le_max (by linarith [hanti h]) le_rfl
    have h2 := (hm.intervalIntegrable (μ := volume)).continuousOn_mul
      (continuousOn_meanOmega (c := c) hb (hposU hp hq))
    have heq : meanIntegrand b c G
        = fun z ↦ meanW b c z * G z + meanOmega b c z * max (2 * G z - 1) 0 := rfl
    rw [heq]
    exact ((hGint p q).continuousOn_mul (continuousOn_meanW hb (hposU hp hq))).add h2
  have hgint : ∀ {p q : ℝ}, 0 < p → 0 < q → IntervalIntegrable g volume p q := by
    intro p q hp hq
    simpa only [hgdef] using (hGint p q).sub (hMIint hp hq)
  -- the first substitution `z = B₁(x)`
  have hcontf : ContinuousOn (meanLine b c) (uIcc mL xL) := by
    rw [uIcc_of_le hmLxL.le]
    unfold meanLine
    exact continuousOn_const.add (continuousOn_const.div continuousOn_id
      (fun w hw ↦ ne_of_gt (lt_of_lt_of_le hmL hw.1)))
  have hderiv : ∀ x ∈ Ioo (min mL xL) (max mL xL),
      HasDerivAt (meanLine b c) (-(c / x ^ 2)) x := by
    intro x hx
    rw [min_eq_left hmLxL.le, max_eq_right hmLxL.le] at hx
    exact hasDerivAt_meanLine (ne_of_gt (lt_trans hmL hx.1))
  have hnonpos : ∀ x ∈ Ioo (min mL xL) (max mL xL), -(c / x ^ 2) ≤ 0 := by
    intro x hx
    rw [min_eq_left hmLxL.le, max_eq_right hmLxL.le] at hx
    have hx0 : 0 < x := lt_trans hmL hx.1
    have : 0 < c / x ^ 2 := div_pos hc (by positivity)
    linarith
  have hcov : (∫ x in mL..xL, (g ∘ meanLine b c) x * -(c / x ^ 2))
      = ∫ u in (meanLine b c mL)..(meanLine b c xL), g u :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hcontf hderiv hnonpos
  have hsubint0 : IntervalIntegrable (fun x ↦ (g ∘ meanLine b c) x * -(c / x ^ 2))
      volume mL xL := by
    rw [intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos hcontf hderiv hnonpos,
      hB1xL]
    exact hgint hB1mLpos hxL
  have hsubint : IntervalIntegrable (fun x ↦ (g ∘ meanLine b c) x * (c / x ^ 2))
      volume mL xL := by
    have h : (fun x : ℝ ↦ (g ∘ meanLine b c) x * (c / x ^ 2))
        = fun x : ℝ ↦ -((g ∘ meanLine b c) x * -(c / x ^ 2)) := by
      funext x
      ring
    rw [h]
    exact hsubint0.neg
  have hA2 : (∫ x in mL..xL, (g ∘ meanLine b c) x * (c / x ^ 2))
      = ∫ u in xL..(meanLine b c mL), g u := by
    have h1 : (∫ x in mL..xL, (g ∘ meanLine b c) x * (c / x ^ 2))
        = -∫ x in mL..xL, (g ∘ meanLine b c) x * -(c / x ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext x
      ring
    rw [h1, hcov, hB1xL,
      show (∫ u in (meanLine b c mL)..xL, g u) = -∫ u in xL..(meanLine b c mL), g u from
        intervalIntegral.integral_symm _ _]
    ring
  -- `eq:tail1` pointwise, after the substitution
  have hmonoB1 : ∀ x ∈ Ioo mL xL, x ≤ meanLine b c x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hmL hx.1
    have hxne0 : x ≠ 0 := hx0.ne'
    have hF : x ^ 2 - b * x - c < 0 := by
      have hfac : x ^ 2 - b * x - c = (x - xL) * (x - b + xL) := by
        rw [hroot]; ring
      rw [hfac]
      exact mul_neg_of_neg_of_pos (by linarith [hx.2]) (by linarith)
    rw [← sub_nonneg, show meanLine b c x - x = (c - x ^ 2 + b * x) / x from by
      unfold meanLine; field_simp; ring]
    exact div_nonneg (by linarith) hx0.le
  have hptA : ∀ x ∈ Ioo mL xL, 1 - G x ≤ (g ∘ meanLine b c) x * (c / x ^ 2) := by
    intro x hx
    have hx0 : 0 < x := lt_trans hmL hx.1
    have hxne0 : x ≠ 0 := hx0.ne'
    have hkey : (g ∘ meanLine b c) x * (c / x ^ 2)
        = min (G (meanLine b c x)) (1 - G (meanLine b c x)) := by
      have h1 : g (meanLine b c x)
          = meanOmega b c (meanLine b c x)
            * min (G (meanLine b c x)) (1 - G (meanLine b c x)) := by
        simp only [hgdef, meanIntegrand_eq]
        ring
      simp only [Function.comp_apply, h1, meanOmega_meanLine hcne hxne0]
      field_simp
    rw [hkey]
    refine le_min (htail1 x hx) ?_
    have := hanti (hmonoB1 x hx)
    linarith
  have hA3 : (∫ x in mL..xL, (1 - G x)) ≤ ∫ u in xL..(meanLine b c mL), g u := by
    rw [← hA2]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hmLxL.le
      (intervalIntegrable_const.sub (hGint mL xL)) hsubint hptA
  -- the second substitution `z = B₀(x)`
  have hcontf0 : ContinuousOn meanB₀ (uIcc R xL) := by
    rw [uIcc_of_ge hxLR.le]
    unfold meanB₀
    refine continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.mul continuousOn_id) (fun w hw ↦ ?_))
    have : (0 : ℝ) < w := lt_of_lt_of_le hxL hw.1
    exact ne_of_gt (by linarith)
  have hderiv0 : ∀ x ∈ Ioo (min R xL) (max R xL),
      HasDerivAt meanB₀ (-(1 / (4 * x ^ 2))) x := by
    intro x hx
    rw [min_eq_right hxLR.le, max_eq_left hxLR.le] at hx
    exact hasDerivAt_meanB₀ (ne_of_gt (lt_trans hxL hx.1))
  have hnonpos0 : ∀ x ∈ Ioo (min R xL) (max R xL), -(1 / (4 * x ^ 2)) ≤ 0 := by
    intro x hx
    rw [min_eq_right hxLR.le, max_eq_left hxLR.le] at hx
    have hx0 : 0 < x := lt_trans hxL hx.1
    have : (0 : ℝ) < 1 / (4 * x ^ 2) := by positivity
    linarith
  have hD0 : (∫ x in xL..R, meanW b c (meanB₀ x) * G (meanB₀ x) * (1 / (4 * x ^ 2)))
      = ∫ z in R..(meanB₀ xL), meanW b c z * G z := by
    have h1 : (∫ x in R..xL, ((fun z ↦ meanW b c z * G z) ∘ meanB₀) x * -(1 / (4 * x ^ 2)))
        = ∫ u in (meanB₀ R)..(meanB₀ xL), meanW b c u * G u :=
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hcontf0 hderiv0 hnonpos0
    rw [hB0R] at h1
    rw [← h1, show (∫ x in R..xL, ((fun z ↦ meanW b c z * G z) ∘ meanB₀) x * -(1 / (4 * x ^ 2)))
        = -∫ x in R..xL, meanW b c (meanB₀ x) * G (meanB₀ x) * (1 / (4 * x ^ 2)) from by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext x
      simp only [Function.comp_apply]
      ring,
      show (∫ x in R..xL, meanW b c (meanB₀ x) * G (meanB₀ x) * (1 / (4 * x ^ 2)))
        = -∫ x in xL..R, meanW b c (meanB₀ x) * G (meanB₀ x) * (1 / (4 * x ^ 2)) from
          intervalIntegral.integral_symm _ _]
    ring
  -- integrability of the two integrands on `[x_L, R]`
  have hmapsB0 : MapsTo meanB₀ (uIcc xL R) (Ioi (0 : ℝ)) := by
    intro w hw
    exact hB0pos (hposU hxL hRpos w hw)
  have hcontB0 : ContinuousOn meanB₀ (uIcc xL R) := by
    unfold meanB₀
    refine continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.mul continuousOn_id) (fun w hw ↦ ?_))
    have : (0 : ℝ) < w := hposU hxL hRpos w hw
    exact ne_of_gt (by linarith)
  have hcontWB0 : ContinuousOn (fun x ↦ meanW b c (meanB₀ x)) (uIcc xL R) :=
    (continuousOn_meanW hb (fun w hw ↦ hw)).comp hcontB0 hmapsB0
  have hcontinv : ContinuousOn (fun x : ℝ ↦ 1 / (4 * x ^ 2)) (uIcc xL R) := by
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) (fun w hw ↦ ?_)
    have : (0 : ℝ) < w := hposU hxL hRpos w hw
    positivity
  have hcapcont : ContinuousOn (meanCap b c) (uIcc xL R) := by
    unfold meanCap
    refine hcontWB0.mul (((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.mul (continuousOn_id.pow 2))) ?_)
    intro w hw
    have hpw : (0 : ℝ) < w := hposU hxL hRpos w hw
    change (4 : ℝ) * w ^ 2 ≠ 0
    exact ne_of_gt (by nlinarith)
  have hcapint : IntervalIntegrable (fun x ↦ meanCap b c x * (1 - G x)) volume xL R :=
    (intervalIntegrable_const.sub (hGint xL R)).continuousOn_mul hcapcont
  have hGB0mono : MonotoneOn (fun x ↦ G (meanB₀ x)) (uIcc xL R) := by
    intro z₁ h₁ z₂ _ h
    exact hanti (hB0anti (hposU hxL hRpos z₁ h₁) h)
  have hD1int : IntervalIntegrable
      (fun x ↦ meanW b c (meanB₀ x) * G (meanB₀ x) * (1 / (4 * x ^ 2))) volume xL R :=
    ((hGB0mono.intervalIntegrable (μ := volume)).continuousOn_mul
      hcontWB0).mul_continuousOn hcontinv
  have hptD : ∀ x ∈ Icc xL R, meanCap b c x * (1 - G x)
      ≤ meanW b c (meanB₀ x) * G (meanB₀ x) * (1 / (4 * x ^ 2)) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hxL hx.1
    have hxne : x ≠ 0 := hx0.ne'
    have hB0x : xL ≤ meanB₀ x := by
      have h1 : meanB₀ R ≤ meanB₀ x := hB0anti hx0 hx.2
      rw [hB0R] at h1
      linarith
    have hW0 : 0 ≤ meanW b c (meanB₀ x) := meanW_nonneg hb hroot hxL hB0x
    have key : meanW b c (meanB₀ x) * ((1 - x) * (1 - G x))
        ≤ meanW b c (meanB₀ x) * G (meanB₀ x) :=
      mul_le_mul_of_nonneg_left (htail3 x hx) hW0
    have hinv : (0 : ℝ) < (4 * x ^ 2)⁻¹ := by positivity
    calc meanCap b c x * (1 - G x)
        = meanW b c (meanB₀ x) * ((1 - x) * (1 - G x)) * (4 * x ^ 2)⁻¹ := by
          unfold meanCap
          field_simp
      _ ≤ meanW b c (meanB₀ x) * G (meanB₀ x) * (4 * x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right key hinv.le
      _ = meanW b c (meanB₀ x) * G (meanB₀ x) * (1 / (4 * x ^ 2)) := by rw [one_div]
  have hD : (∫ x in xL..R, meanCap b c x * (1 - G x))
      ≤ ∫ z in R..(meanB₀ xL), meanW b c z * G z := by
    rw [← hD0]
    exact intervalIntegral.integral_mono_on hxLR.le hcapint hD1int hptD
  -- the remaining splittings and pointwise bounds
  have hconst : (∫ _x in mL..xL, (1 : ℝ)) = xL - mL := by simp
  have hdef : (∫ x in mL..xL, G x) = (xL - mL) - ∫ x in mL..xL, (1 - G x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hGint mL xL), hconst]
    ring
  have hsplit1 : (∫ x in mL..xL, G x) + ((∫ x in xL..(meanLine b c mL), G x)
      + ∫ x in (meanLine b c mL)..1, G x) = ∫ x in mL..1, G x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hGint _ _) (hGint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hGint _ _) (hGint _ _)]
  have hgsplit : (∫ u in xL..(meanLine b c mL), g u)
      = (∫ u in xL..(meanLine b c mL), G u)
        - ∫ u in xL..(meanLine b c mL), meanIntegrand b c G u := by
    simp only [hgdef]
    exact intervalIntegral.integral_sub (hGint _ _) (hMIint hxL hB1mLpos)
  have hMIsplit : (∫ z in xL..R, meanIntegrand b c G z)
      + (∫ z in R..(meanLine b c mL), meanIntegrand b c G z)
      = ∫ z in xL..(meanLine b c mL), meanIntegrand b c G z :=
    intervalIntegral.integral_add_adjacent_intervals (hMIint hxL hRpos)
      (hMIint hRpos hB1mLpos)
  have hWG1 : (∫ z in R..(meanLine b c mL), meanW b c z * G z)
      ≤ ∫ z in R..(meanLine b c mL), meanIntegrand b c G z :=
    intervalIntegral.integral_mono_on hB1R (hWGint hRpos hB1mLpos) (hMIint hRpos hB1mLpos)
      (fun z _ ↦ by
        have h1 := meanOmega_nonneg hc.le b z
        have h2 : (0 : ℝ) ≤ max (2 * G z - 1) 0 := le_max_right _ _
        have h3 : 0 ≤ meanOmega b c z * max (2 * G z - 1) 0 := mul_nonneg h1 h2
        unfold meanIntegrand
        linarith)
  have hWG2 : (∫ z in (meanLine b c mL)..1, meanW b c z * G z)
      ≤ ∫ z in (meanLine b c mL)..1, G z :=
    intervalIntegral.integral_mono_on hB1one (hWGint hB1mLpos one_pos) (hGint _ _)
      (fun z _ ↦ by
        have h1 := meanW_le_one hc.le b z
        have h2 := hG0 z
        nlinarith)
  have hWGadd : (∫ z in R..(meanLine b c mL), meanW b c z * G z)
      + (∫ z in (meanLine b c mL)..1, meanW b c z * G z) = ∫ z in R..1, meanW b c z * G z :=
    intervalIntegral.integral_add_adjacent_intervals (hWGint hRpos hB1mLpos)
      (hWGint hB1mLpos one_pos)
  have hWGsplit : (∫ z in R..(meanB₀ xL), meanW b c z * G z)
      + (∫ z in (meanB₀ xL)..1, meanW b c z * G z) = ∫ z in R..1, meanW b c z * G z :=
    intervalIntegral.integral_add_adjacent_intervals (hWGint hRpos hB0xLpos)
      (hWGint hB0xLpos one_pos)
  have hWGtail : (0 : ℝ) ≤ ∫ z in (meanB₀ xL)..1, meanW b c z * G z :=
    intervalIntegral.integral_nonneg hB0one (fun z hz ↦
      mul_nonneg (meanW_nonneg hb hroot hxL (le_trans (le_trans hxLR.le hRB0) hz.1)) (hG0 z))
  have hsum : (∫ x in xL..R, (meanIntegrand b c G x + meanCap b c x * (1 - G x)))
      = (∫ x in xL..R, meanIntegrand b c G x) + ∫ x in xL..R, meanCap b c x * (1 - G x) :=
    intervalIntegral.integral_add (hMIint hxL hRpos) hcapint
  rw [hsum]
  linarith [hmean, hsplit1, hdef, hA3, hgsplit, hMIsplit, hWG1, hWG2, hWGadd, hWGsplit,
    hWGtail, hD]

end Star

end PartitionParityEtaPowers.Exponents
