/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup
import PartitionParityEtaPowers.Exponents.DistributionTests
import PartitionParityEtaPowers.Exponents.MinimizerWindows

/-! # Reflected tails imply the even lower mean -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

private theorem parityRate_zero_measurable : Measurable (parityRate 0) := by
  have hcount : Monotone (fun X : ℝ ↦ (partCount 0 X : ℝ)) :=
    fun _ _ h ↦ Nat.cast_le.mpr (partCount_monotone 0 h)
  have heq (t : ℝ) : parityRate 0 t = log (partCount 0 (exp (exp t))) / exp t := by
    simp only [parityRate, exponentAt, log_exp]
  simp only [funext heq]
  exact (measurable_log.comp (hcount.measurable.comp (measurable_exp.comp measurable_exp))).div
    measurable_exp

private theorem parityRate_zero_nonneg (t : ℝ) : 0 ≤ parityRate 0 t := by
  simp only [parityRate, exponentAt, log_exp]
  exact div_nonneg (log_natCast_nonneg _) (exp_pos _).le

private theorem parityRate_zero_le (t : ℝ) : parityRate 0 t ≤ 1 + log 2 / exp t := by
  let X := exp (exp t)
  have hX : 1 ≤ X := one_le_exp (exp_pos _).le
  have hn : partCount 0 X ≤ ⌊X⌋₊ + 1 := by
    rw [← partCount_sum_floor (zero_le_one.trans hX)]
    exact Nat.le_add_right _ _
  have hc : (partCount 0 X : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by exact_mod_cast hn
  have hcount : (partCount 0 X : ℝ) ≤ 2 * X := by
    linarith [Nat.floor_le (zero_le_one.trans hX)]
  have hlog : log (partCount 0 X) ≤ log (2 * X) := by
    by_cases h : partCount 0 X = 0
    · simp only [h, Nat.cast_zero, log_zero]
      exact log_nonneg (by linarith)
    · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) hcount
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (exp_ne_zero _),
    show log X = exp t from log_exp _] at hlog
  change log (partCount 0 X) / log X ≤ 1 + log 2 / exp t
  rw [show log X = exp t from log_exp _]
  calc
    _ ≤ (log 2 + exp t) / exp t := div_le_div_of_nonneg_right hlog (exp_pos t).le
    _ = _ := by rw [add_div, div_self (exp_ne_zero t), add_comm]

private theorem parityRate_zero_le_two {t : ℝ} (ht : 0 ≤ t) : parityRate 0 t ≤ 2 := by
  have hlog := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hdiv := (div_le_one (exp_pos t)).2 (by linarith [one_le_exp ht] : log 2 ≤ exp t)
  linarith [parityRate_zero_le t]

private theorem parityRate_zero_liminf (hc : CrudeCountBound smallerCount) :
    3 / 4 ≤ liminf (parityRate 0) atTop :=
  (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le atTop
      ((eventually_ge_atTop 0).mono fun _ ht ↦ parityRate_zero_le_two ht))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall parityRate_zero_nonneg))).2 fun _ ha ↦
      (eventual_minimumRate_gt_of_crude hc ha).mono fun _ ht ↦ ht.trans_le (min_le_left _ _)

private theorem parityRate_zero_limsup : limsup (parityRate 0) atTop ≤ 1 := by
  have h : Tendsto (fun t : ℝ ↦ 1 + log 2 / exp t) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_exp_atTop.const_div_atTop (log 2))
  rw [← h.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall parityRate_zero_le)
    (isCoboundedUnder_le_of_le atTop parityRate_zero_nonneg) h.isBoundedUnder_le

/-- Comparing strict deficit tails to closed surplus tails compares their means, even with atoms.
Used in `eq:mean1`. -/
private theorem mean_ge_of_reflected_tails (ν : Measure ℝ) [IsProbabilityMeasure ν] (R : ℝ)
    (hi : Integrable (fun s : ℝ ↦ s) ν)
    (h : ∀ x > 0, ν (Iio (R - x)) ≤ ν (Ici (R + x))) : R ≤ ∫ s, s ∂ν := by
  let D (s : ℝ) := max (R - s) 0
  let P (s : ℝ) := max (s - R) 0
  have hD : Integrable D ν := ((integrable_const R).sub hi).pos_part
  have hP : Integrable P ν := (hi.sub (integrable_const R)).pos_part
  have hD₀ : 0 ≤ᵐ[ν] D := Eventually.of_forall fun _ ↦ le_max_right _ _
  have hP₀ : 0 ≤ᵐ[ν] P := Eventually.of_forall fun _ ↦ le_max_right _ _
  have hint : (∫ s, D s ∂ν) ≤ ∫ s, P s ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae hD₀ hD.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hP₀ hP.aestronglyMeasurable]
    apply ENNReal.toReal_mono hP.lintegral_lt_top.ne
    rw [lintegral_eq_lintegral_meas_lt ν hD₀ hD.aemeasurable,
      lintegral_eq_lintegral_meas_le ν hP₀ hP.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x (hx : 0 < x)
    have hDset : {s | x < D s} = Iio (R - x) := by
      ext s
      simp only [mem_ofPred_eq, D, lt_max_iff, hx.not_gt, or_false, mem_Iio]
      constructor <;> intro hs <;> linarith
    have hPset : {s | x ≤ P s} = Ici (R + x) := by
      ext s
      simp only [mem_ofPred_eq, P, le_max_iff, hx.not_ge, or_false, mem_Ici]
      constructor <;> intro hs <;> linarith
    rw [hDset, hPset]
    exact h x hx
  have heq (s : ℝ) : P s - D s = s - R := by
    rcases le_total R s with hs | hs
    · simp only [P, D, max_eq_left (sub_nonneg.mpr hs), max_eq_right (sub_nonpos.mpr hs), sub_zero]
    · simp only [P, D, max_eq_right (sub_nonpos.mpr hs), max_eq_left (sub_nonneg.mpr hs)]
      ring
  have hsub : 0 ≤ ∫ s, (s - R) ∂ν := by
    rw [← integral_congr_ae (Eventually.of_forall heq), integral_sub hP hD]
    exact sub_nonneg.mpr hint
  rw [integral_sub hi (integrable_const R), integral_const] at hsub
  simpa using hsub

/-- Reflected tails imply the even lower mean (`sec:mean`). -/
@[blueprint "lem_even_reflection"]
theorem evenReflection (hc : CrudeCountBound smallerCount)
    (heven : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
      ∀ᶠ t : ℝ in atTop, parityRate 0 t < ρ - ε →
        1 / 2 + 1 / (4 * ρ) - ξ ≤ parityRate 0 (t + Real.log (2 * ρ))) :
    goldenExponent ≤ lowerMean (parityRate 0) := by
  have hb : ∃ C : ℝ, ∀ t ≥ (1 : ℝ), |parityRate 0 t| ≤ C := by
    refine ⟨2, fun t ht ↦ ?_⟩
    rw [abs_of_nonneg (parityRate_zero_nonneg t)]
    exact parityRate_zero_le_two (zero_le_one.trans ht)
  obtain ⟨hex, htests⟩ := distributionTests (parityRate 0)
    parityRate_zero_measurable.aemeasurable hb
  obtain ⟨T, ν, hν, hT, hT₁, hconv, hsupp, hmean⟩ := hex
  have hs : ν (Icc (3 / 4) 1)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr
      (Icc_subset_Icc (parityRate_zero_liminf hc) parityRate_zero_limsup)) hsupp
  have hνae : ∀ᵐ s ∂ν, s ∈ Icc (3 / 4) 1 := by
    rw [ae_iff]
    exact hs
  have hνi : Integrable (fun s : ℝ ↦ s) ν :=
    Integrable.of_mem_Icc (3 / 4) 1 measurable_id.aemeasurable hνae
  rw [← hmean]
  apply mean_ge_of_reflected_tails ν goldenExponent hνi
  intro x hx
  let R := goldenExponent
  change ν (Iio (R - x)) ≤ ν (Ici (R + x))
  by_cases hxl : R - x ≤ 3 / 4
  · rw [measure_mono_null _ hs]
    · exact bot_le
    · exact fun s h₁ h₂ ↦ (lt_of_lt_of_le h₁ hxl).not_ge h₂.1
  have hRlo : 3 / 4 < R := by
    have h := lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 5)
    dsimp [R, goldenExponent]
    linarith
  have hRhi : R < 5 / 6 := by
    have h := sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < (7 / 3) ^ 2)
    rw [sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)] at h
    dsimp [R, goldenExponent]
    linarith
  have hRquad : 4 * R ^ 2 - 2 * R = 1 := by
    dsimp [R, goldenExponent]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  let u := R + x
  have hu : 3 / 4 < u := by dsimp [u]; linarith
  have hu₁ : u < 1 := by dsimp [u]; linarith [lt_of_not_ge hxl]
  -- Clearing the positive denominator reduces the reflection bound to `x * (4 * x + 2) ≥ 0`.
  have hreflect : R - x ≤ 1 / 2 + 1 / (4 * u) := by
    have hprod := mul_nonneg hx.le (show 0 ≤ 4 * x + 2 by positivity)
    have h := (le_div_iff₀ (show 0 < 4 * u by positivity)).mpr
      (show (R - x - 1 / 2) * (4 * u) ≤ 1 by dsimp [u]; nlinarith only [hRquad, hprod])
    linarith
  have hsum := (htests T ν hν hT hT₁ hconv).2 2 ![0, log (2 * u)] ![u, R - x] (by
    intro ξ hξ
    filter_upwards [heven u hu hu₁ ξ ξ hξ hξ] with t ht
    by_cases h : u - ξ ≤ parityRate 0 t
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using (sub_le_sub_right hreflect ξ).trans (ht (lt_of_not_ge h))⟩)
  have htail : 1 ≤ ν.real (Ici u) + ν.real (Ici (R - x)) := by
    simpa [Fin.sum_univ_two] using hsum
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
  change ν.real (Iio (R - x)) ≤ ν.real (Ici u)
  rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
  linarith

end PartitionParityEtaPowers.Exponents
