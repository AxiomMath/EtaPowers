/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower length density survives the second logarithmic substitution -/

public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

private theorem integral_indicator_one {B : Set ℝ} (hB : MeasurableSet B) {a b : ℝ}
    (hab : a ≤ b) : (∫ t in a..b, B.indicator (fun _ ↦ (1 : ℝ)) t) = volume.real (B ∩ Icc a b) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, setIntegral_indicator hB,
    setIntegral_one_eq_measureReal, inter_comm]

/-- Partial summation in the variable `t`: the integrated initial mass is no greater
than the occupation time. The boundary term on the upper endpoint is nonnegative.
Used in `sec:mean`. -/
private theorem partialSummation {B : Set ℝ} (hB : MeasurableSet B) (T : ℝ) (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..T, (∫ v in (1 : ℝ)..t, B.indicator exp v) * exp (-t)) ≤
      volume.real (B ∩ Icc 1 T) := by
  classical
  let A := fun t : ℝ ↦ ∫ v in (1 : ℝ)..t, B.indicator exp v
  have hint {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
      IntervalIntegrable (B.indicator g) volume a b :=
    ((hg.continuousOn.integrableOn_compact isCompact_uIcc).indicator hB).intervalIntegrable
  have hi := hint continuous_exp 1 T
  have hA : AbsolutelyContinuousOnInterval A 1 T :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hneg : ContDiff ℝ 1 (fun x : ℝ ↦ exp (-x)) := contDiff_exp.comp contDiff_neg
  have hn := hneg.contDiffOn.absolutelyContinuousOnInterval (a := (1 : ℝ)) (b := T)
  have hder (x : ℝ) : deriv (fun y : ℝ ↦ exp (-y)) x = -exp (-x) := by
    simpa [Function.comp_def] using ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).deriv
  have hsum := hA.integral_deriv_mul_eq_sub hn
  have heq : (∫ t in (1 : ℝ)..T,
      deriv A t * exp (-t) + A t * deriv (fun y : ℝ ↦ exp (-y)) t) =
      ∫ t in (1 : ℝ)..T, B.indicator (fun _ ↦ (1 : ℝ)) t - A t * exp (-t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx hmem
    rw [(hx (uIoc_subset_uIcc hmem) 1 left_mem_uIcc).deriv, hder]
    by_cases h : x ∈ B <;> simp [indicator, h, Real.exp_neg, sub_eq_add_neg]
  have hi₁ := hint (continuous_const (y := (1 : ℝ))) 1 T
  have hiA : IntervalIntegrable (fun t ↦ A t * exp (-t)) volume 1 T :=
    (hA.continuousOn.mul hneg.continuous.continuousOn).intervalIntegrable
  rw [heq, intervalIntegral.integral_sub hi₁ hiA] at hsum
  rw [integral_indicator_one hB hT] at hsum
  have hAT : 0 ≤ A T := intervalIntegral.integral_nonneg hT fun x _ ↦
    indicator_nonneg (fun _ _ ↦ (exp_pos _).le) x
  have hA₁ : A 1 = 0 := by simp [A]
  rw [hA₁, zero_mul, sub_zero] at hsum
  linarith [mul_nonneg hAT (exp_pos (-T)).le]

/-- Lower length density survives the second logarithmic substitution (`sec:mean`). -/
@[blueprint "lem_density_second_log"]
theorem densitySecondLog (G : Set ℝ) (hG : NullMeasurableSet G volume)
    (d : ℝ)
    (hd : d ≤ liminf (fun S ↦ volume.real (G ∩ Icc (Real.exp 1) S) / S) atTop) :
    d ≤ liminf (fun T ↦ volume.real {t ∈ Icc (1 : ℝ) T | Real.exp t ∈ G} / T) atTop := by
  classical
  obtain ⟨E, hEG, hE, hae⟩ := hG.exists_measurable_subset_ae_eq
  let B := exp ⁻¹' E
  have hB : MeasurableSet B := hE.preimage measurable_exp
  let F := fun t : ℝ ↦ (∫ v in (1 : ℝ)..t, B.indicator exp v) * exp (-t)
  have hF {t : ℝ} (ht : 1 ≤ t) : F t = volume.real (G ∩ Icc (exp 1) (exp t)) / exp t := by
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 1) (b := t)
      (g := E.indicator (fun _ ↦ (1 : ℝ))) continuous_exp.continuousOn (fun x _ ↦ hasDerivAt_exp x)
      (fun x _ ↦ (exp_pos x).le)
    have hfun : (fun x : ℝ ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ∘ exp) x * exp x) =
        B.indicator exp := by
      ext x
      by_cases hx : exp x ∈ E <;> simp [indicator, B, hx]
    rw [hfun, integral_indicator_one hE (exp_le_exp.mpr ht)] at h
    dsimp only [F]
    have hrefl : Icc (exp 1) (exp t) =ᵐ[volume] Icc (exp 1) (exp t) :=
      Eventually.of_forall (fun _ ↦ Iff.rfl)
    rw [h, measureReal_congr (hae.inter hrefl), exp_neg, div_eq_mul_inv]
  let f := fun T : ℝ ↦ volume.real {t ∈ Icc (1 : ℝ) T | exp t ∈ G} / T
  have hhi : ∀ᶠ T : ℝ in atTop, f T ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    apply (div_le_one (zero_lt_one.trans_le hT)).mpr
    exact (measureReal_mono (s₁ := {t ∈ Icc (1 : ℝ) T | exp t ∈ G})
      (s₂ := Icc 1 T) (fun _ hx ↦ hx.1) measure_Icc_lt_top.ne).trans
      (by rw [volume_real_Icc_of_le hT]; linarith)
  have hlo : ∀ᶠ T : ℝ in atTop, 0 ≤ f T := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact div_nonneg measureReal_nonneg (zero_le_one.trans hT)
  apply (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _ hhi)
    (isBoundedUnder_of_eventually_ge hlo)).mpr
  intro z hz
  obtain ⟨y, hzy, hyd⟩ := exists_between hz
  have hh : ∀ᶠ S : ℝ in atTop, y < volume.real (G ∩ Icc (exp 1) S) / S :=
    eventually_lt_of_lt_liminf (hyd.trans_le hd)
      (isBoundedUnder_of_eventually_ge ((eventually_gt_atTop (0 : ℝ)).mono
        fun _ hS ↦ div_nonneg measureReal_nonneg hS.le))
  have hev : ∀ᶠ t : ℝ in atTop, y ≤ F t := by
    filter_upwards [tendsto_exp_atTop.eventually hh, eventually_ge_atTop (1 : ℝ)] with t ht ht'
    rw [hF ht']
    exact ht.le
  obtain ⟨s, hs⟩ := eventually_atTop.mp hev
  let s₀ := max 1 s
  have hs₀ : 1 ≤ s₀ := le_max_left _ _
  have hlim : Tendsto (fun T : ℝ ↦ y - y * s₀ / T) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).sub (tendsto_id.const_div_atTop (y * s₀))
  filter_upwards [hlim.eventually_const_lt hzy, eventually_ge_atTop s₀] with T hzT hT
  have hT₀ : 0 < T := zero_lt_one.trans_le (hs₀.trans hT)
  have hi (a b : ℝ) : IntervalIntegrable (B.indicator exp) volume a b :=
    ((continuous_exp.continuousOn.integrableOn_compact isCompact_uIcc).indicator hB)
      |>.intervalIntegrable
  have hiF (a b : ℝ) : IntervalIntegrable F volume a b := by
    have hcont : Continuous (fun t : ℝ ↦ ∫ v in (1 : ℝ)..t, B.indicator exp v) :=
      intervalIntegral.continuous_primitive hi 1
    exact (hcont.mul (continuous_exp.comp continuous_neg)).intervalIntegrable _ _
  have h₁ : 0 ≤ ∫ t in (1 : ℝ)..s₀, F t := intervalIntegral.integral_nonneg hs₀
    (fun t ht ↦ by rw [hF ht.1]; positivity)
  have h₂ : y * (T - s₀) ≤ ∫ t in s₀..T, F t := by
    calc
      _ = ∫ _ in s₀..T, y := by simp [mul_comm]
      _ ≤ _ := intervalIntegral.integral_mono_on hT intervalIntegrable_const (hiF _ _)
        (fun t ht ↦ hs t ((le_max_right _ _).trans ht.1))
  have hmass := partialSummation hB T (hs₀.trans hT)
  change (∫ t in (1 : ℝ)..T, F t) ≤ _ at hmass
  rw [← intervalIntegral.integral_add_adjacent_intervals (hiF 1 s₀) (hiF s₀ T)] at hmass
  refine hzT.trans_le ((le_div_iff₀ hT₀).mpr ?_)
  calc
    _ = y * (T - s₀) := by field_simp
    _ ≤ volume.real (B ∩ Icc 1 T) := by linarith
    _ ≤ _ := measureReal_mono (s₂ := {t ∈ Icc (1 : ℝ) T | exp t ∈ G})
      (fun x hx ↦ ⟨hx.2, hEG hx.1⟩)
      (measure_ne_top_of_subset (fun _ hx ↦ hx.1 : {t ∈ Icc (1 : ℝ) T | exp t ∈ G} ⊆ Icc 1 T)
        measure_Icc_lt_top.ne)

end PartitionParityEtaPowers.Exponents
