/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Order.OrderClosed
import PartitionParityEtaPowers.Counts
import PartitionParityEtaPowers.Exponents.DensitySecondLog
import PartitionParityEtaPowers.Exponents.MinimizerWindows
import PartitionParityEtaPowers.Exponents.WeightedWindow

/-! # Density gain in the lower mean of the minimum rate -/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

private abbrev meanCutoff (t : ℝ) : ℝ := exp (exp t)
private abbrev meanBase : ℝ := 3 / 4
private abbrev meanWidth : ℝ := log (10 / 9)
private abbrev meanLevel (ε t : ℝ) : ℝ := log (minimumRate t / meanBase) + ε

private lemma meanBase_pos : 0 < meanBase := by norm_num [meanBase]
private lemma meanWidth_pos : 0 < meanWidth := Real.log_pos (by norm_num)

private lemma monotone_log_nat : Monotone (fun n : ℕ ↦ log (n : ℝ)) := by
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · simp [hn]
    · simpa using Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) (Nat.cast_le.mpr hmn)

private lemma minimumRate_eq_log_count (t : ℝ) :
    minimumRate t = log (smallerCount (meanCutoff t)) / exp t := by
  simp only [minimumRate, parityRate, exponentAt, log_exp, smallerCount]
  rw [monotone_log_nat.map_min, min_div_div_right (exp_pos t).le]

private lemma monotone_smallerCount_cast : Monotone (fun X ↦ (smallerCount X : ℝ)) :=
  fun _ _ h ↦ Nat.cast_le.mpr (min_le_min (partCount_monotone 0 h) (partCount_monotone 1 h))

private lemma measurable_minimumRate : Measurable minimumRate := by
  simp only [funext minimumRate_eq_log_count]
  exact (measurable_log.comp (monotone_smallerCount_cast.measurable.comp
    (measurable_exp.comp measurable_exp))).div measurable_exp

private lemma minimumRate_nonneg (t : ℝ) : 0 ≤ minimumRate t := by
  rw [minimumRate_eq_log_count]
  exact div_nonneg (by simpa using monotone_log_nat (Nat.zero_le (smallerCount (meanCutoff t))))
    (exp_pos t).le

private lemma minimumRate_le (t : ℝ) : minimumRate t ≤ 1 + log 2 / exp t := by
  have hx : 1 ≤ meanCutoff t := one_le_exp (exp_pos t).le
  have hcount : (smallerCount (meanCutoff t) : ℝ) ≤ 2 * meanCutoff t := by
    have hsum := partCount_sum_floor (exp_pos (exp t)).le
    have hle : smallerCount (meanCutoff t) ≤ ⌊meanCutoff t⌋₊ + 1 := by
      rw [← hsum]
      exact (min_le_left _ _).trans (Nat.le_add_right _ _)
    have hle' : (smallerCount (meanCutoff t) : ℝ) ≤ (⌊meanCutoff t⌋₊ : ℝ) + 1 := by
      exact_mod_cast hle
    linarith [Nat.floor_le (exp_pos (exp t)).le]
  rw [minimumRate_eq_log_count]
  have hlog : log (smallerCount (meanCutoff t)) ≤ log (2 * meanCutoff t) := by
    by_cases h : smallerCount (meanCutoff t) = 0
    · simp only [h, Nat.cast_zero, log_zero]
      exact log_nonneg (by linarith)
    · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) hcount
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (exp_ne_zero _), log_exp] at hlog
  exact (div_le_div_of_nonneg_right hlog (exp_pos t).le).trans_eq (by
    rw [add_div, div_self (exp_ne_zero t), add_comm])

private lemma log_two_pos : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma minimumRate_pos_lower {t : ℝ} (ht : 0 < minimumRate t) :
    log 2 / exp t ≤ minimumRate t := by
  rw [minimumRate_eq_log_count] at ht ⊢
  have hn : 2 ≤ smallerCount (meanCutoff t) := by
    by_contra! h
    have hs : smallerCount (meanCutoff t) = 0 ∨ smallerCount (meanCutoff t) = 1 := by omega
    rcases hs with hs | hs <;> simp [hs] at ht
  exact div_le_div_of_nonneg_right (monotone_log_nat hn) (exp_pos t).le

private lemma minimumRate_le_two {t : ℝ} (ht : 0 ≤ t) : minimumRate t ≤ 2 := by
  refine (minimumRate_le t).trans ?_
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hd : log (2 : ℝ) / exp t ≤ 1 := (div_le_one (exp_pos t)).mpr (by
    linarith [one_le_exp ht])
  linarith

private lemma intervalIntegrable_of_abs_le {f : ℝ → ℝ} (hf : Measurable f) (a b M : ℝ)
    (hM : ∀ t ∈ uIcc a b, |f t| ≤ M) : IntervalIntegrable f volume a b := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (uIcc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hi : IntegrableOn f (uIcc a b) volume := by
    refine Integrable.mono' hconst hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with t ht
    simpa only [Real.norm_eq_abs] using hM t ht
  exact hi.intervalIntegrable

private lemma minimumRate_bound_on_uIcc (a b : ℝ) {t : ℝ} (ht : t ∈ uIcc a b) :
    minimumRate t ≤ 1 + log 2 / exp (min a b) :=
  (minimumRate_le t).trans (add_le_add_right (div_le_div_of_nonneg_left log_two_pos.le
    (exp_pos _) (exp_le_exp.mpr ht.1)) 1)

private lemma minimumRate_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable minimumRate volume a b := by
  refine intervalIntegrable_of_abs_le measurable_minimumRate a b (1 + log 2 / exp (min a b))
    fun t ht ↦ ?_
  rw [abs_of_nonneg (minimumRate_nonneg t)]
  exact minimumRate_bound_on_uIcc a b ht

/-- The only exceptional values of `log` on a compact time interval come from zero rates.
Used in `eq:mean1`. -/
private lemma log_rate_div_bounded (q : ℝ) (hq : 0 < q) (a b : ℝ) :
    ∃ M : ℝ, ∀ t ∈ uIcc a b, |log (minimumRate t / q)| ≤ M := by
  let L := log 2 / exp (max a b) / q
  let U := (1 + log 2 / exp (min a b)) / q
  refine ⟨|log L| + |log U|, fun t ht ↦ ?_⟩
  rcases (minimumRate_nonneg t).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_div, log_zero, abs_zero]
    positivity
  · have h₁ : log L ≤ log (minimumRate t / q) := by
      refine log_le_log (by positivity [log_two_pos]) (div_le_div_of_nonneg_right ?_ hq.le)
      exact (div_le_div_of_nonneg_left log_two_pos.le (exp_pos _) (exp_le_exp.mpr ht.2)).trans
        (minimumRate_pos_lower hpos)
    have h₂ := log_le_log (div_pos hpos hq)
      (div_le_div_of_nonneg_right (minimumRate_bound_on_uIcc a b ht) hq.le : minimumRate t / q ≤ U)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (log L), abs_nonneg (log U)],
      by linarith [le_abs_self (log U), abs_nonneg (log L)]⟩

private lemma log_rate_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (log ∘ minimumRate) volume a b := by
  obtain ⟨M, hM⟩ := log_rate_div_bounded 1 zero_lt_one a b
  exact intervalIntegrable_of_abs_le (measurable_log.comp measurable_minimumRate) a b M
    (by simpa [Function.comp_def] using hM)

private lemma measurable_meanLevel (ε : ℝ) : Measurable (meanLevel ε) :=
  (measurable_log.comp (measurable_minimumRate.div_const _)).add_const _

private lemma meanLevel_bounded (ε a b : ℝ) :
    ∃ M : ℝ, ∀ t ∈ uIcc a b, |meanLevel ε t| ≤ M := by
  obtain ⟨M, hM⟩ := log_rate_div_bounded meanBase meanBase_pos a b
  exact ⟨M + |ε|, fun t ht ↦ (abs_add_le _ _).trans (add_le_add_left (hM t ht) _)⟩

private abbrev meanTransform (useExp : Bool) (x : ℝ) : ℝ := if useExp then exp x else x
private abbrev gainWeight (useExp : Bool) (z : ℝ) : ℝ :=
  (if useExp then exp z else 1) - (if useExp then exp (meanWidth - z) else 1)
private abbrev reservedGain (useExp : Bool) (z : ℝ) : ℝ :=
  ∫ v in (meanWidth / 2)..z, gainWeight useExp v

private lemma meanTransform_intervalIntegrable (ε : ℝ) (useExp : Bool) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ meanTransform useExp (meanLevel ε t)) volume a b := by
  obtain ⟨M, hM⟩ := meanLevel_bounded ε a b
  cases useExp
  · exact intervalIntegrable_of_abs_le (measurable_meanLevel ε) a b M hM
  · exact intervalIntegrable_of_abs_le (measurable_exp.comp (measurable_meanLevel ε)) a b (exp M)
      fun t ht ↦ by simpa only [Function.comp_apply, abs_of_nonneg (exp_pos _).le] using
        exp_le_exp.mpr ((le_abs_self _).trans (hM t ht))

private lemma continuous_gainWeight (useExp : Bool) : Continuous (gainWeight useExp) := by
  cases useExp
  · change Continuous (fun _ : ℝ ↦ (1 : ℝ) - 1)
    exact continuous_const
  · exact continuous_exp.sub (continuous_exp.comp (continuous_const.sub continuous_id))

private lemma gainWeight_nonneg (useExp : Bool) {z : ℝ} (hz : meanWidth / 2 ≤ z) :
    0 ≤ gainWeight useExp z := by
  cases useExp
  · simp [gainWeight]
  · exact sub_nonneg.mpr (exp_le_exp.mpr (by linarith))

private lemma reservedGain_nonneg (useExp : Bool) {z : ℝ} (hz : meanWidth / 2 ≤ z) :
    0 ≤ reservedGain useExp z :=
  intervalIntegral.integral_nonneg hz fun _ hv ↦ gainWeight_nonneg useExp hv.1

private lemma reserve_tail_mass (useExp : Bool) {z : ℝ} (hz : z ∈ Icc (meanWidth / 2) meanWidth)
    {G : ℝ → ℝ} (hG : Antitone G) (hG0 : ∀ v, 0 ≤ G v) :
    reservedGain useExp z * G z ≤ ∫ v in (meanWidth / 2)..meanWidth, gainWeight useExp v * G v := by
  have hi (a b : ℝ) : IntervalIntegrable (fun v ↦ gainWeight useExp v * G v) volume a b :=
    hG.intervalIntegrable.continuousOn_mul (continuous_gainWeight useExp).continuousOn
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ z) (hi z _)]
  have h₁ : (∫ v in (meanWidth / 2)..z, gainWeight useExp v * G z) ≤
      ∫ v in (meanWidth / 2)..z, gainWeight useExp v * G v :=
    intervalIntegral.integral_mono_on hz.1
      (((continuous_gainWeight useExp).mul continuous_const).intervalIntegrable _ z) (hi _ z)
      (fun v hv ↦ mul_le_mul_of_nonneg_left (hG hv.2) (gainWeight_nonneg useExp hv.1))
  have h₂ := intervalIntegral.integral_nonneg (μ := volume) hz.2
    (fun v hv ↦ mul_nonneg (gainWeight_nonneg useExp (hz.1.trans hv.1)) (hG0 v))
  linarith

private lemma tailMass_indicator {B : Set ℝ} (hB : MeasurableSet B) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, B.indicator (fun _ ↦ (1 : ℝ)) t) = volume.real (Icc a b ∩ B) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, setIntegral_indicator hB,
    setIntegral_one_eq_measureReal, inter_comm]

private lemma tailMass_indicator_open {B : Set ℝ} (hB : MeasurableSet B) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, B.indicator (fun _ ↦ (1 : ℝ)) t) = volume.real (Ioo a b ∩ B) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, setIntegral_indicator hB,
    setIntegral_one_eq_measureReal, inter_comm]

private lemma sum_fin_adjacent_sub {n : ℕ} (p : Fin (n + 2) → ℝ) :
    (∑ i : Fin (n + 1), (p i.succ - p i.castSucc)) = p (Fin.last (n + 1)) - p 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ p, Fin.sum_univ_castSucc p]

private lemma sum_fin_adjacent_integrals {n : ℕ} (p : Fin (n + 2) → ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∑ i : Fin (n + 1), ∫ t in p i.castSucc..p i.succ, f t) =
      ∫ t in p 0..p (Fin.last (n + 1)), f t := by
  have hprim (a b : ℝ) :
      (∫ t in a..b, f t) = (∫ t in (0 : ℝ)..b, f t) - ∫ t in (0 : ℝ)..a, f t :=
    eq_sub_of_add_eq (by
      rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (hf 0 a) (hf a b)])
  simp_rw [hprim (p _)]
  exact sum_fin_adjacent_sub (fun i ↦ ∫ t in (0 : ℝ)..p i, f t)

private abbrev EvenMeanRateTest : Prop := ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
  ∀ᶠ t : ℝ in atTop, parityRate 0 t < ρ - ε →
    1 / 2 + 1 / (4 * ρ) - ξ ≤ parityRate 0 (t + log (2 * ρ))

private abbrev OddMeanRateTest : Prop := ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
  ∀ᶠ t : ℝ in atTop, parityRate 1 t < ρ - ε →
    5 / (8 * ρ) - ξ ≤ parityRate 1 (t + log (2 * ρ))

/-- Add the window estimates, charging the exceptional first interval only once.
Used in `eq:mean-weight`. -/
private lemma sum_minimizer_windows (hc : CrudeCountBound smallerCount)
    (heven : EvenMeanRateTest) (hodd : OddMeanRateTest) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδb : δ < meanWidth / 2) (useExp : Bool) {z : ℝ} (hz : z ∈ Icc (meanWidth / 2) meanWidth) :
    ∃ S C : ℝ, ∀ T ≥ S,
      (meanTransform useExp (meanWidth / 2) - 2 * δ) * (T - S) +
        reservedGain useExp z * volume.real {t ∈ Icc S T | z ≤ meanLevel ε t} - C ≤
          ∫ t in S..T, meanTransform useExp (meanLevel ε t) := by
  classical
  obtain ⟨S, hF0, hpart⟩ := (minimizerWindows hc heven hodd).1 ε δ hε hδ hδb
  obtain ⟨C, hC, hwin⟩ := weightedWindow
  refine ⟨S, C, fun T hT ↦ ?_⟩
  obtain ⟨n, p, _, hp, hp₀, hpT, hrule⟩ := hpart T hT
  let F := meanLevel ε
  let B := {t | z ≤ F t}
  have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_meanLevel ε)
  let K := reservedGain useExp z
  let slope := meanTransform useExp (meanWidth / 2) - 2 * δ
  let err (i : Fin (n + 1)) := if i = 0 then C else 0
  have hones (i : Fin (n + 1)) :
      slope * (p i.succ - p i.castSucc) +
        K * (∫ t in p i.castSucc..p i.succ, B.indicator (fun _ ↦ (1 : ℝ)) t) - err i ≤
      ∫ t in p i.castSucc..p i.succ, meanTransform useExp (F t) := by
    have hp_le : p i.castSucc ≤ p i.succ := hp (show (i : ℕ) ≤ (i : ℕ) + 1 from Nat.le_succ _)
    by_cases hpos : p i.castSucc < p i.succ
    · let u := p i.castSucc
      let v := p i.succ
      let A := v - u
      let G (w : ℝ) := volume.real {t ∈ Ioo u v | w ≤ F t}
      have hG : Antitone G := fun w w' hww' ↦ measureReal_mono
        (fun _ ht ↦ ⟨ht.1, hww'.trans ht.2⟩)
        (measure_ne_top_of_subset (fun _ ht ↦ ht.1) measure_Ioo_lt_top.ne)
      have hA : 0 < A := sub_pos.mpr hpos
      have huv : u + A = v := by simp [A]
      obtain ⟨M, hM⟩ := meanLevel_bounded ε u v
      have hFb : ∃ M : ℝ, ∀ t ∈ Ioo u (u + A), 0 ≤ F t ∧ F t ≤ M := by
        rw [huv]
        refine ⟨M, fun t ht ↦ ⟨hF0 t ?_, (le_abs_self _).trans (hM t ?_)⟩⟩
        · exact (hp₀ ▸ hp (Fin.zero_le i.castSucc)).trans ht.1.le
        · exact Icc_subset_uIcc (Ioo_subset_Icc_self ht)
      have hr := (hrule i).2.1
      have hrule' : ∀ w ∈ Icc δ (meanWidth / 2), ∀ t ∈ Ioo u (u + A),
          t + log (3 / 2) + w ∈ Ioo u (u + A) → F t < w →
          meanWidth - w ≤ F (t + log (3 / 2) + w) := by
        simpa only [huv] using hr
      have h := hwin F u A δ useExp hA hδ hδb
        (measurable_meanLevel ε).aemeasurable hFb hrule'
      simp only [huv] at h
      have htail := reserve_tail_mass useExp hz hG (fun _ ↦ measureReal_nonneg)
      rw [tailMass_indicator_open hB hp_le]
      change slope * A + K * G z - err i ≤ ∫ t in u..v, meanTransform useExp (F t)
      by_cases hi : i = 0
      · have h' := h.2
        change A * meanTransform useExp (meanWidth / 2) - 2 * δ * A +
          (∫ w in (meanWidth / 2)..meanWidth, gainWeight useExp w * G w) - C ≤ _ at h'
        simp only [err, hi, ite_true]
        dsimp only [slope, K]
        linarith
      · have h' := h.1 (fun y hy ↦ (hrule i).2.2 hi y hy.1.le)
        change A * meanTransform useExp (meanWidth / 2) - 2 * δ * A +
          (∫ w in (meanWidth / 2)..meanWidth, gainWeight useExp w * G w) ≤ _ at h'
        simp only [err, hi, ite_false, sub_zero]
        dsimp only [slope, K]
        linarith
    · have heq := le_antisymm hp_le (le_of_not_gt hpos)
      rw [← heq]
      simpa using (show 0 ≤ err i by by_cases hi : i = 0 <;> simp [err, hi, hC])
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hones i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hwidth := sum_fin_adjacent_sub p
  rw [Finset.sum_sub_distrib, hp₀, hpT] at hwidth
  have htotal : (∑ i : Fin (n + 1), ∫ t in p i.castSucc..p i.succ, meanTransform useExp (F t)) =
      ∫ t in S..T, meanTransform useExp (F t) := by
    rw [sum_fin_adjacent_integrals p (meanTransform_intervalIntegrable ε useExp), hp₀, hpT]
  have hBi (a b : ℝ) : IntervalIntegrable (B.indicator (fun _ ↦ (1 : ℝ))) volume a b :=
    intervalIntegrable_of_abs_le (measurable_const.indicator hB) a b 1 (fun t _ ↦ by
      by_cases ht : t ∈ B <;> simp [ht])
  rw [hwidth, htotal, sum_fin_adjacent_integrals p hBi, hp₀, hpT, tailMass_indicator hB hT,
    show (∑ i : Fin (n + 1), err i) = C by simp [err]] at hsum
  exact hsum

private abbrev densityLevel : ℝ := log (goldenExponent / meanBase)

private lemma goldenExponent_pos : 0 < goldenExponent := by unfold goldenExponent; positivity

private lemma densityLevel_exp : exp densityLevel = goldenExponent / meanBase :=
  exp_log (div_pos goldenExponent_pos meanBase_pos)

/-- Under the first log substitution, logarithmic mass is ordinary length. Used in `eq:mean1`. -/
private lemma logMass_eq_length (E : Set ℝ) (hE : MeasurableSet E) (a b : ℝ) :
    (∫ x in E ∩ Icc (exp a) (exp b), x⁻¹) = volume.real (exp ⁻¹' E ∩ Icc a b) := by
  let S := exp ⁻¹' E ∩ Icc a b
  have hS : MeasurableSet S := (hE.preimage measurable_exp).inter measurableSet_Icc
  have himg : E ∩ Icc (exp a) (exp b) = exp '' S := by
    ext x
    constructor
    · rintro ⟨hx, hax, hxb⟩
      have hxpos := (exp_pos a).trans_le hax
      refine ⟨log x, ⟨?_, ?_, ?_⟩, exp_log hxpos⟩
      · simpa only [mem_preimage, exp_log hxpos] using hx
      · exact (le_log_iff_exp_le hxpos).mpr hax
      · exact (log_le_iff_le_exp hxpos).mpr hxb
    · rintro ⟨s, ⟨he, ha, hb⟩, rfl⟩
      exact ⟨he, exp_le_exp.mpr ha, exp_le_exp.mpr hb⟩
  rw [himg, integral_image_eq_integral_abs_deriv_smul hS
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn]
  simp [Real.exp_pos, abs_of_pos, smul_eq_mul, S]

private lemma lowerLogDensity_eq_length (E : Set ℝ) (hE : MeasurableSet E) :
    lowerLogDensity E = liminf (fun S ↦ volume.real (exp ⁻¹' E ∩ Icc (exp 1) S) / S) atTop := by
  let f (T : ℝ) := (∫ X in E ∩ Icc (exp (exp 1)) T, X⁻¹) / log T
  change liminf f atTop = _
  rw [show liminf f atTop = liminf (f ∘ exp) atTop by
    rw [Filter.liminf_comp, map_exp_atTop]]
  exact congrArg (fun g ↦ liminf g atTop) (funext fun S ↦ by
    simp only [Function.comp_apply, f, log_exp, logMass_eq_length E hE])

private lemma threshold_exponent {c t : ℝ}
    (ht : goldenThreshold c (meanCutoff t) ≤ smallerCount (meanCutoff t)) :
    goldenExponent - c / t ≤ minimumRate t := by
  have hX := exp_pos (exp t)
  have hth : 0 < goldenThreshold c (meanCutoff t) := rpow_pos_of_pos hX _
  have hcnt : 0 < smallerCount (meanCutoff t) := by exact_mod_cast hth.trans_le ht
  have h := log_le_log hth ht
  rw [goldenThreshold, log_rpow hX, log_exp, log_exp] at h
  rw [minimumRate_eq_exponentAt hcnt, exponentAt, log_exp]
  exact (le_div_iff₀ (exp_pos t)).mpr h

private lemma eventually_densityLevel_of_threshold (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, goldenThreshold c (meanCutoff t) ≤ smallerCount (meanCutoff t) →
      densityLevel ≤ meanLevel ε t := by
  have hnear : goldenExponent * exp (-ε) < goldenExponent := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (exp_lt_one_iff.mpr (neg_neg_of_pos hε)) goldenExponent_pos
  have hlim : Tendsto (fun t : ℝ ↦ goldenExponent - c / t) atTop (𝓝 goldenExponent) := by
    simpa using (tendsto_const_nhds (x := goldenExponent)).sub (tendsto_id.const_div_atTop c)
  filter_upwards [hlim.eventually_const_lt hnear] with t ht hth
  have hrate := ht.trans_le (threshold_exponent hth)
  have hr : 0 < minimumRate t := (mul_pos goldenExponent_pos (exp_pos _)).trans hrate
  have h : densityLevel - ε ≤ log (minimumRate t / meanBase) :=
    (le_log_iff_exp_le (div_pos hr meanBase_pos)).mpr (by
      rw [sub_eq_add_neg, exp_add, densityLevel_exp]
      exact (le_div_iff₀ meanBase_pos).mpr (by
        calc
          _ = goldenExponent * exp (-ε) := by field_simp
          _ ≤ minimumRate t := hrate.le))
  change densityLevel ≤ log (minimumRate t / meanBase) + ε
  linarith

/-- Any lower density strictly below `generalDensityBound` gives a linear lower bound on the
length of the retained tail, with an error from the fixed initial interval only.
Used in `eq:mean1`. -/
private lemma eventual_density_tail (hd : DilationBoundsWith generalDensityBound smallerCount) {ε y : ℝ}
    (hε : 0 < ε) (hy : y < generalDensityBound) (S : ℝ) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      y * T - C ≤ volume.real {t ∈ Icc S T | densityLevel ≤ meanLevel ε t} := by
  obtain ⟨_, c, _, _, hden⟩ := hd
  let E := {X : ℝ | exp (exp 1) ≤ X ∧ goldenThreshold c X ≤ (smallerCount X : ℝ)}
  let G := exp ⁻¹' E
  have hth : Measurable (goldenThreshold c) := measurable_id.pow
    (measurable_const.sub (measurable_const.div (measurable_log.comp measurable_log)))
  have hE : MeasurableSet E := measurableSet_Ici.inter
    (measurableSet_le hth monotone_smallerCount_cast.measurable)
  have hG : MeasurableSet G := hE.preimage measurable_exp
  rw [show lowerLogDensity E = _ from lowerLogDensity_eq_length E hE] at hden
  have hden' := densitySecondLog G hG.nullMeasurableSet generalDensityBound hden
  have hmore := eventually_lt_of_lt_liminf (hy.trans_le hden')
    (isBoundedUnder_of_eventually_ge ((eventually_gt_atTop (0 : ℝ)).mono
      fun _ hT ↦ div_nonneg measureReal_nonneg hT.le))
  obtain ⟨W, hW⟩ := eventually_atTop.mp (eventually_densityLevel_of_threshold c hε)
  let W₀ := max 1 (max S W)
  refine ⟨volume.real (Icc 1 W₀), ?_⟩
  filter_upwards [hmore, eventually_gt_atTop (0 : ℝ)] with T hT hTpos
  let B := {t ∈ Icc S T | densityLevel ≤ meanLevel ε t}
  have hsubset : {t ∈ Icc (1 : ℝ) T | exp t ∈ G} ⊆ Icc 1 W₀ ∪ B := by
    intro t ht
    by_cases htw : t ≤ W₀
    · exact Or.inl ⟨ht.1.1, htw⟩
    · have hge := (le_of_not_ge htw : W₀ ≤ t)
      exact Or.inr ⟨⟨(le_max_left S W |>.trans (le_max_right 1 (max S W))).trans hge, ht.1.2⟩,
        hW t ((le_max_right S W |>.trans (le_max_right 1 (max S W))).trans hge) ht.2.2⟩
  have hfinite : volume (Icc 1 W₀ ∪ B) ≠ ⊤ := by
    refine measure_ne_top_of_subset (s := Icc (min 1 S) (max W₀ T)) ?_
      (measure_Icc_lt_top (μ := volume)).ne
    rintro t (ht | ht)
    · exact ⟨(min_le_left _ _).trans ht.1, ht.2.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans ht.1.1, ht.1.2.trans (le_max_right _ _)⟩
  have hlen := (lt_div_iff₀ hTpos).mp hT
  have hsum := (measureReal_mono hsubset hfinite).trans (measureReal_union_le (Icc 1 W₀) B)
  change y * T - volume.real (Icc 1 W₀) ≤ volume.real B
  linarith

/-- Changing the integrand by an eventual affine identity only alters the fixed endpoint error.
Used in `eq:mean-weight`. -/
private lemma eventual_affine_integral_transfer {F f : ℝ → ℝ} {S m K q D : ℝ}
    (hF : ∀ a b, IntervalIntegrable F volume a b) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hq : 0 ≤ q) (hrel : ∀ᶠ t in atTop, f t = q * F t + D)
    (hlower : ∀ᶠ T in atTop, m * T - K ≤ ∫ t in S..T, F t) :
    ∃ K' : ℝ, ∀ᶠ T in atTop, (q * m + D) * T - K' ≤ ∫ t in (1 : ℝ)..T, f t := by
  obtain ⟨W, hW⟩ := eventually_atTop.mp hrel
  let W₀ := max W (max 1 S)
  refine ⟨q * (K + ∫ t in S..W₀, F t) + D * W₀ - (∫ t in (1 : ℝ)..W₀, f t), ?_⟩
  filter_upwards [hlower, eventually_ge_atTop W₀] with T hT hWT
  have hId : (∫ t in W₀..T, f t) = ∫ t in W₀..T, q * F t + D := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hWT]
    exact fun t ht ↦ hW t ((le_max_left W (max 1 S)).trans ht.1)
  rw [intervalIntegral.integral_add ((hF W₀ T).const_mul q) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hId
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF S W₀) (hF W₀ T)] at hT
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 1 W₀) (hf W₀ T), hId]
  have hqT := mul_le_mul_of_nonneg_left hT hq
  linarith

private lemma le_lowerMean_of_eventually_affine {f : ℝ → ℝ} {m K M : ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (hupper : ∀ t ≥ 1, f t ≤ M)
    (hlower : ∀ᶠ T in atTop, m * T - K ≤ ∫ t in (1 : ℝ)..T, f t) : m ≤ lowerMean f := by
  let avg (T : ℝ) := (∫ t in (1 : ℝ)..T, f t) / T
  have hu : ∀ᶠ T in atTop, avg T ≤ max M 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hpos := zero_lt_one.trans_le hT
    apply (div_le_iff₀ hpos).mpr
    have hi := intervalIntegral.integral_mono_on hT (hf 1 T) intervalIntegrable_const
      (fun t ht ↦ (hupper t ht.1).trans (le_max_left M 0))
    refine hi.trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [le_max_right M 0]
  change m ≤ liminf avg atTop
  apply le_of_forall_lt
  intro v hv
  obtain ⟨w, hvw, hwm⟩ := exists_between hv
  refine hvw.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hu) ?_)
  have hlim : Tendsto (fun T : ℝ ↦ m - K / T) atTop (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).sub (tendsto_id.const_div_atTop K)
  filter_upwards [hlower, hlim.eventually_const_lt hwm, eventually_gt_atTop (0 : ℝ)]
    with T hT hwT hpos
  refine hwT.le.trans ((le_div_iff₀ hpos).mpr ?_)
  calc
    _ = m * T - K := by field_simp
    _ ≤ _ := hT

private lemma eventually_log_rate_identity (hc : CrudeCountBound smallerCount) (ε : ℝ) :
    ∀ᶠ t in atTop, (log ∘ minimumRate) t = 1 * meanLevel ε t + (log meanBase - ε) := by
  filter_upwards [eventual_minimumRate_gt_of_crude hc (by norm_num : (0 : ℝ) < 3 / 4)] with t ht
  simp only [Function.comp_apply, one_mul, meanLevel, log_div ht.ne' meanBase_pos.ne']
  ring

private lemma eventually_exp_rate_identity (hc : CrudeCountBound smallerCount) (ε : ℝ) :
    ∀ᶠ t in atTop, minimumRate t = (meanBase * exp (-ε)) * exp (meanLevel ε t) + 0 := by
  filter_upwards [eventual_minimumRate_gt_of_crude hc (by norm_num : (0 : ℝ) < 3 / 4)] with t ht
  rw [meanLevel, exp_add, exp_log (div_pos ht meanBase_pos), exp_neg, add_zero]
  field_simp

private lemma mean_log_approx (hc : CrudeCountBound smallerCount) (heven : EvenMeanRateTest)
    (hodd : OddMeanRateTest) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδb : δ < meanWidth / 2) :
    log meanBase + meanWidth / 2 - ε - 2 * δ ≤ lowerMean (log ∘ minimumRate) := by
  obtain ⟨S, C, h⟩ := sum_minimizer_windows hc heven hodd hε hδ hδb false
    (z := meanWidth / 2) ⟨le_rfl, by linarith [meanWidth_pos]⟩
  have hbound : ∀ᶠ T in atTop,
      (meanWidth / 2 - 2 * δ) * T - ((meanWidth / 2 - 2 * δ) * S + C) ≤
        ∫ t in S..T, meanLevel ε t := by
    filter_upwards [eventually_ge_atTop S] with T hT
    specialize h T hT
    simp only [meanTransform, Bool.false_eq_true, ite_false, reservedGain,
      intervalIntegral.integral_same, zero_mul, add_zero] at h
    linarith
  obtain ⟨D, hD⟩ := eventual_affine_integral_transfer (meanTransform_intervalIntegrable ε false)
    log_rate_intervalIntegrable zero_le_one (eventually_log_rate_identity hc ε) hbound
  have hup (t : ℝ) (ht : 1 ≤ t) : (log ∘ minimumRate) t ≤ 2 := by
    rcases (minimumRate_nonneg t).eq_or_lt with hz | htpos
    · simp [Function.comp_apply, ← hz]
    · have hle := Real.log_le_sub_one_of_pos htpos
      have ht₂ := minimumRate_le_two (zero_le_one.trans ht)
      change log (minimumRate t) ≤ 2
      linarith
  convert le_lowerMean_of_eventually_affine log_rate_intervalIntegrable hup hD using 1
  ring

private lemma mean_exp_approx (hc : CrudeCountBound smallerCount) (hd : DilationBoundsWith generalDensityBound smallerCount)
    (heven : EvenMeanRateTest) (hodd : OddMeanRateTest)
    (hz : densityLevel ∈ Icc (meanWidth / 2) meanWidth) {ε δ y : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδb : δ < meanWidth / 2) (hy : y < generalDensityBound) :
    meanBase * exp (-ε) * (exp (meanWidth / 2) - 2 * δ + y * reservedGain true densityLevel) ≤
      lowerMean minimumRate := by
  obtain ⟨S, C, h⟩ := sum_minimizer_windows hc heven hodd hε hδ hδb true hz
  obtain ⟨C', htail⟩ := eventual_density_tail hd hε hy S
  let K := reservedGain true densityLevel
  let m := exp (meanWidth / 2) - 2 * δ
  have hbound : ∀ᶠ T in atTop,
      (m + y * K) * T - (m * S + K * C' + C) ≤ ∫ t in S..T, exp (meanLevel ε t) := by
    filter_upwards [eventually_ge_atTop S, htail] with T hT hTtail
    have h₁ := h T hT
    change m * (T - S) + K * volume.real {t ∈ Icc S T | densityLevel ≤ meanLevel ε t} - C ≤
      ∫ t in S..T, exp (meanLevel ε t) at h₁
    have h₂ := mul_le_mul_of_nonneg_left hTtail (reservedGain_nonneg true hz.1)
    change K * (y * T - C') ≤ _ at h₂
    linarith
  obtain ⟨D, hD⟩ := eventual_affine_integral_transfer (meanTransform_intervalIntegrable ε true)
    minimumRate_intervalIntegrable (mul_nonneg meanBase_pos.le (exp_pos _).le)
    (eventually_exp_rate_identity hc ε) hbound
  have hup (t : ℝ) (ht : 1 ≤ t) := minimumRate_le_two (zero_le_one.trans ht)
  simpa only [add_zero, K, m] using
    le_lowerMean_of_eventually_affine minimumRate_intervalIntegrable hup hD

private lemma base_exp_half_width : meanBase * exp (meanWidth / 2) = sqrt (5 / 8) := by
  have hexp : exp (meanWidth / 2) ^ 2 = 10 / 9 := by
    rw [pow_two, ← exp_add, show meanWidth / 2 + meanWidth / 2 = meanWidth by ring]
    exact exp_log (by norm_num)
  have hsquare : (meanBase * exp (meanWidth / 2)) ^ 2 = 5 / 8 := by
    rw [mul_pow, hexp]
    norm_num [meanBase]
  rw [← hsquare, Real.sqrt_sq (mul_nonneg meanBase_pos.le (exp_pos _).le)]

private lemma densityLevel_mem : densityLevel ∈ Icc (meanWidth / 2) meanWidth := by
  have h₂ : (2 : ℝ) < sqrt 5 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₇ : sqrt (5 : ℝ) < 7 / 3 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hR : sqrt (5 / 8) < goldenExponent := by
    refine (sqrt_lt' goldenExponent_pos).mpr ?_
    unfold goldenExponent
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hR' : goldenExponent < 5 / 6 := by unfold goldenExponent; linarith
  constructor
  · apply exp_le_exp.mp
    rw [densityLevel_exp, le_div_iff₀ meanBase_pos, mul_comm, base_exp_half_width]
    exact hR.le
  · apply exp_le_exp.mp
    rw [densityLevel_exp, show exp meanWidth = 10 / 9 from exp_log (by norm_num),
      div_le_iff₀ meanBase_pos]
    norm_num [meanBase]
    exact hR'.le

private lemma reservedGain_eval (z : ℝ) : reservedGain true z =
    exp z + exp (meanWidth - z) - 2 * exp (meanWidth / 2) := by
  have h : (∫ v in (meanWidth / 2)..z, gainWeight true v) =
      (exp z + exp (meanWidth - z)) - (exp (meanWidth / 2) + exp (meanWidth - meanWidth / 2)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro v _
      have hinner : HasDerivAt (fun x : ℝ ↦ meanWidth - x) (-1) v := by
        exact (hasDerivAt_id v).const_sub meanWidth
      have hout := (hasDerivAt_exp (meanWidth - v)).comp v hinner
      simpa [gainWeight, Function.comp_def, sub_eq_add_neg] using (hasDerivAt_exp v).fun_add hout
    · exact (continuous_gainWeight true).intervalIntegrable _ _
  change (∫ v in (meanWidth / 2)..z, gainWeight true v) = _
  rw [h, show meanWidth - meanWidth / 2 = meanWidth / 2 by ring]
  ring

private lemma meanBase_mul_reservedGain : meanBase * reservedGain true densityLevel =
    goldenExponent + 5 / (8 * goldenExponent) - 2 * sqrt (5 / 8) := by
  rw [reservedGain_eval, exp_sub, densityLevel_exp,
    show exp meanWidth = 10 / 9 from exp_log (by norm_num)]
  calc
    _ = goldenExponent + 5 / (8 * goldenExponent) - 2 * (meanBase * exp (meanWidth / 2)) := by
      field_simp [meanBase_pos.ne', goldenExponent_pos.ne']
      ring_nf
    _ = _ := by rw [base_exp_half_width]

/-- Density gain in the lower mean of the minimum rate (`sec:mean`). -/
@[blueprint "lem_minimum_mean_gain"]
theorem minimumMeanGain (hc : CrudeCountBound smallerCount) (hd : DilationBoundsWith generalDensityBound smallerCount)
    (heven : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
      ∀ᶠ t : ℝ in atTop, parityRate 0 t < ρ - ε →
        1 / 2 + 1 / (4 * ρ) - ξ ≤ parityRate 0 (t + Real.log (2 * ρ)))
    (hodd : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
      ∀ᶠ t : ℝ in atTop, parityRate 1 t < ρ - ε →
        5 / (8 * ρ) - ξ ≤ parityRate 1 (t + Real.log (2 * ρ))) :
    let a := Real.sqrt (5 / 8)
    Real.log a ≤ lowerMean (Real.log ∘ minimumRate) ∧
      a + generalDensityBound * (goldenExponent + 5 / (8 * goldenExponent) - 2 * a) ≤
        lowerMean minimumRate := by
  dsimp only
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (meanWidth / 2) := by
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < meanWidth / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [meanWidth_pos]))
    exact hpos.and hlt
  constructor
  · let f (ε : ℝ) := log meanBase + meanWidth / 2 - ε - 2 * ε
    have hcont : Continuous f :=
      (continuous_const.sub continuous_id).sub (continuous_const.mul continuous_id)
    have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hcont.continuousAt.continuousWithinAt
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), f ε ≤ lowerMean (log ∘ minimumRate) :=
      hsmall.mono fun _ hε ↦ mean_log_approx hc heven hodd hε.1 hε.1 hε.2
    calc
      _ = f 0 := by
        rw [← base_exp_half_width, log_mul meanBase_pos.ne' (exp_ne_zero _), log_exp]
        simp [f]
      _ ≤ _ := le_of_tendsto hlim hbound
  · let K := reservedGain true densityLevel
    let f (ε : ℝ) := meanBase * exp (-ε) *
      (exp (meanWidth / 2) - 2 * ε + (generalDensityBound - ε) * K)
    have hcont : Continuous f :=
      (continuous_const.mul (continuous_exp.comp continuous_neg)).mul
        ((continuous_const.sub (continuous_const.mul continuous_id)).add
          ((continuous_const.sub continuous_id).mul continuous_const))
    have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hcont.continuousAt.continuousWithinAt
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), f ε ≤ lowerMean minimumRate :=
      hsmall.mono fun ε hε ↦ mean_exp_approx hc hd heven hodd densityLevel_mem hε.1 hε.1 hε.2
        (sub_lt_self generalDensityBound hε.1 : generalDensityBound - ε < generalDensityBound)
    calc
      _ = meanBase * exp (meanWidth / 2) + generalDensityBound * (meanBase * K) := by
        rw [base_exp_half_width, meanBase_mul_reservedGain]
      _ = f 0 := by
        simp only [f, neg_zero, exp_zero, mul_one, mul_zero, sub_zero]
        ring
      _ ≤ _ := le_of_tendsto hlim hbound

end PartitionParityEtaPowers.Exponents
