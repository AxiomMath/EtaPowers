/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.RingNF

/-! # Reflected and excess tails on an interval of one minimizing parity -/

public section

open MeasureTheory Set intervalIntegral

namespace PartitionParityEtaPowers.Exponents

private noncomputable abbrev windowL : ℝ := Real.log (3 / 2)
private noncomputable abbrev windowB : ℝ := Real.log (10 / 9)
private noncomputable abbrev windowH : ℝ := Real.log (4 / 3)

private noncomputable def windowPhi (e : Bool) (x : ℝ) : ℝ := if e then Real.exp x else x
private noncomputable def windowWeight (e : Bool) (x : ℝ) : ℝ := if e then Real.exp x else 1

private theorem windowPhi_mono (e : Bool) : Monotone (windowPhi e) := by
  cases e
  · exact monotone_id
  · exact Real.exp_monotone

private theorem windowWeight_mono (e : Bool) : Monotone (windowWeight e) := by
  cases e
  · exact monotone_const
  · exact Real.exp_monotone

private theorem windowWeight_pos (e : Bool) (x : ℝ) : 0 < windowWeight e x := by
  cases e <;> simp [windowWeight, Real.exp_pos]

private theorem windowWeight_one_le (e : Bool) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ windowWeight e x := by
  cases e <;> simp [windowWeight, Real.one_le_exp_iff, hx]

private theorem continuous_windowPhi (e : Bool) : Continuous (windowPhi e) := by
  cases e
  · exact continuous_id
  · exact Real.continuous_exp

private theorem continuous_windowWeight (e : Bool) : Continuous (windowWeight e) := by
  cases e
  · exact continuous_const
  · exact Real.continuous_exp

private theorem integral_windowWeight (e : Bool) (u v : ℝ) :
    (∫ z in u..v, windowWeight e z) = windowPhi e v - windowPhi e u := by
  cases e <;> simp [windowWeight, windowPhi, integral_exp]

private theorem windowL_bounds : (2 / 5 : ℝ) < windowL ∧ windowL < 41 / 100 := by
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le (x := (1 / 5 : ℝ)) (by norm_num) 3))
  norm_num [Finset.sum_range_succ] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem windowB_bounds : (1 / 10 : ℝ) < windowB ∧ windowB < 11 / 100 := by
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le (x := (1 / 19 : ℝ)) (by norm_num) 3))
  norm_num [Finset.sum_range_succ] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem windowH_bounds : (7 / 25 : ℝ) < windowH ∧ windowH < 3 / 10 := by
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le (x := (1 / 7 : ℝ)) (by norm_num) 3))
  norm_num [Finset.sum_range_succ] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem windowExp_bounds :
    (1053 / 1000 : ℝ) < Real.exp (windowB / 2) ∧ Real.exp (windowB / 2) < 211 / 200 := by
  have he : Real.exp windowB = 10 / 9 := Real.exp_log (by norm_num)
  have hsq : Real.exp (windowB / 2) ^ 2 = 10 / 9 := by
    rw [pow_two, ← Real.exp_add, show windowB / 2 + windowB / 2 = windowB by ring, he]
  have hp := Real.exp_pos (windowB / 2)
  constructor
  · by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1053 / 1000 + Real.exp (windowB / 2)
      by positivity)
    nlinarith
  · by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.exp (windowB / 2) + 211 / 200
      by positivity)
    nlinarith

private theorem windowPhi_half_sub (e : Bool) :
    windowPhi e (windowB / 2) - windowPhi e 0 ≤ 11 / 200 := by
  cases e
  · simp only [windowPhi, Bool.false_eq_true, ite_false, sub_zero]
    linarith [windowB_bounds.2]
  · simp only [windowPhi, ite_true, Real.exp_zero]
    linarith [windowExp_bounds.2]

private theorem windowPhi_high_sub (e : Bool) :
    windowPhi e windowB - windowPhi e (windowB / 2) ≤ 3 / 50 := by
  cases e
  · simp only [windowPhi, Bool.false_eq_true, ite_false]
    linarith [windowB_bounds.2]
  · simp only [windowPhi, ite_true, Real.exp_log (by norm_num : (0 : ℝ) < 10 / 9)]
    linarith [windowExp_bounds.1]

private theorem windowPhi_low_sub (e : Bool) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ windowB / 2) :
    windowPhi e δ - windowPhi e 0 ≤ 2 * δ := by
  rw [← integral_windowWeight]
  calc
    (∫ z in 0..δ, windowWeight e z) ≤ ∫ _ in 0..δ, (2 : ℝ) := by
      apply integral_mono_on hδ ((continuous_windowWeight e).intervalIntegrable _ _)
        intervalIntegrable_const
      intro z hz
      refine (windowWeight_mono e (hz.2.trans hδ')).trans ?_
      cases e <;> simp [windowWeight]
      linarith [windowExp_bounds.2]
    _ = 2 * δ := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private def windowLevel (F : ℝ → ℝ) (t₀ A z : ℝ) : Set ℝ :=
  {t ∈ Ioo t₀ (t₀ + A) | z ≤ F t}

private noncomputable def windowTail (F : ℝ → ℝ) (t₀ A z : ℝ) : ℝ :=
  volume.real (windowLevel F t₀ A z)

private theorem windowLevel_subset (F : ℝ → ℝ) (t₀ A z : ℝ) :
    windowLevel F t₀ A z ⊆ Ioo t₀ (t₀ + A) := fun _ h ↦ h.1

private theorem volume_ne_top_of_window {s : Set ℝ} {u v : ℝ} (h : s ⊆ Ioo u v) :
    volume s ≠ ⊤ := ((measure_mono h).trans_lt measure_Ioo_lt_top).ne

private theorem volumeReal_window (u v : ℝ) (h : u ≤ v) : volume.real (Ioo u v) = v - u := by
  rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

private theorem windowTail_nonneg (F : ℝ → ℝ) (t₀ A z : ℝ) : 0 ≤ windowTail F t₀ A z :=
  ENNReal.toReal_nonneg

private theorem windowTail_le (F : ℝ → ℝ) (t₀ A z : ℝ) (hA : 0 ≤ A) :
    windowTail F t₀ A z ≤ A := by
  unfold windowTail
  have h := measureReal_mono (μ := volume) (windowLevel_subset F t₀ A z) measure_Ioo_lt_top.ne
  rwa [volumeReal_window _ _ (by linarith), add_sub_cancel_left] at h

private theorem antitone_windowTail (F : ℝ → ℝ) (t₀ A : ℝ) : Antitone (windowTail F t₀ A) := by
  intro z w hw
  exact measureReal_mono (fun _ ht ↦ ⟨ht.1, hw.trans ht.2⟩)
    (volume_ne_top_of_window (windowLevel_subset F t₀ A z))

/-- A measurable weight bounded by its monotone endpoint values can be multiplied
by a bounded tail on any compact interval. Used in `eq:mean-weight`. -/
private theorem intervalIntegrable_weight_tail {G : ℝ → ℝ} {A : ℝ} (hG : Measurable G)
    (hn : ∀ z, 0 ≤ G z) (hA : ∀ z, G z ≤ A) (e : Bool) (u v : ℝ) (huv : u ≤ v) :
    IntervalIntegrable (fun z ↦ windowWeight e z * G z) volume u v := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
  apply Integrable.of_mem_Icc 0 (windowWeight e v * A)
    (((continuous_windowWeight e).measurable.mul hG).aemeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc u v) measurableSet_Ioc] with z hz
  exact ⟨mul_nonneg (windowWeight_pos e z).le (hn z),
    mul_le_mul (windowWeight_mono e hz.2) (hA z) (hn z) (windowWeight_pos e v).le⟩

/-- The layer-cake identity restricted to a finite band of thresholds gives a
lower bound, since every layer with positive threshold has nonnegative weight.
Used in `eq:mean-weight`. -/
private theorem window_layer_lower {F : ℝ → ℝ} {t₀ A u v : ℝ} (e : Bool)
    (hA : 0 < A) (hu : 0 ≤ u) (huv : u ≤ v)
    (hm : AEMeasurable F (volume.restrict (Ioo t₀ (t₀ + A))))
    (hbd : ∃ M : ℝ, ∀ t ∈ Ioo t₀ (t₀ + A), 0 ≤ F t ∧ F t ≤ M) :
    A * windowPhi e 0 + (∫ z in u..v, windowWeight e z * windowTail F t₀ A z) ≤
      ∫ t in t₀..(t₀ + A), windowPhi e (F t) := by
  let I := Ioo t₀ (t₀ + A)
  let μ := volume.restrict I
  let G := windowTail F t₀ A
  have hG := (antitone_windowTail F t₀ A).measurable
  have hJ := intervalIntegrable_weight_tail hG (windowTail_nonneg F t₀ A)
    (fun z ↦ windowTail_le F t₀ A z hA.le) e u v huv
  obtain ⟨M, hM⟩ := hbd
  have hmem : ∀ᵐ t ∂μ, t ∈ I := ae_restrict_mem measurableSet_Ioo
  have hn : ∀ᵐ t ∂μ, 0 ≤ F t := hmem.mono (fun t ht ↦ (hM t ht).1)
  have hfi : Integrable (fun t ↦ windowPhi e (F t)) μ := by
    apply Integrable.of_mem_Icc (windowPhi e 0) (windowPhi e M)
      ((continuous_windowPhi e).measurable.comp_aemeasurable hm)
    filter_upwards [hmem] with t ht
    exact ⟨windowPhi_mono e (hM t ht).1, windowPhi_mono e (hM t ht).2⟩
  have hdiff : Integrable (fun t ↦ windowPhi e (F t) - windowPhi e 0) μ :=
    hfi.sub (integrable_const _)
  have hdiffn : ∀ᵐ t ∂μ, 0 ≤ windowPhi e (F t) - windowPhi e 0 :=
    hn.mono (fun _ ht ↦ sub_nonneg.mpr (windowPhi_mono e ht))
  have hsub : (∫ z in u..v, windowWeight e z * G z) ≤
      ∫ t, (windowPhi e (F t) - windowPhi e 0) ∂μ := by
    rw [integral_of_le huv]
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hdiffn)).mp
    rw [ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hJ)
      (Filter.Eventually.of_forall fun z ↦ mul_nonneg (windowWeight_pos e z).le
        (windowTail_nonneg F t₀ A z)), ofReal_integral_eq_lintegral_ofReal hdiff hdiffn]
    have hlayer := lintegral_comp_eq_lintegral_meas_le_mul μ hn hm
      (fun t _ ↦ (continuous_windowWeight e).intervalIntegrable (a := 0) (b := t))
      (Filter.Eventually.of_forall fun z ↦ (windowWeight_pos e z).le)
    simp only [integral_windowWeight] at hlayer
    rw [hlayer]
    calc
      _ = ∫⁻ z in Ioc u v, μ {t | z ≤ F t} * ENNReal.ofReal (windowWeight e z) := by
        congr 1
        funext z
        rw [Measure.restrict_apply' (s := I) measurableSet_Ioo]
        have hset : {t | z ≤ F t} ∩ I = windowLevel F t₀ A z := Set.inter_comm _ _
        rw [hset, ENNReal.ofReal_mul (windowWeight_pos e z).le]
        unfold windowTail
        rw [measureReal_def,
          ENNReal.ofReal_toReal (volume_ne_top_of_window (windowLevel_subset F t₀ A z)), mul_comm]
      _ ≤ _ := lintegral_mono_set (fun _ hz ↦ hu.trans_lt hz.1)
  rw [integral_sub hfi (integrable_const _), MeasureTheory.integral_const, smul_eq_mul] at hsub
  have hvol : μ.real univ = A := by
    rw [show μ.real univ = volume.real I by simp [μ, measureReal_restrict_apply' (μ := volume)
      (s := I) measurableSet_Ioo], volumeReal_window _ _ (by linarith), add_sub_cancel_left]
  rw [hvol] at hsub
  rw [integral_of_le (by linarith : t₀ ≤ t₀ + A), integral_Ioc_eq_integral_Ioo]
  change _ ≤ ∫ t, windowPhi e (F t) ∂μ
  linarith

/-- Translate the low part of the window forward by `l + w`. The initial segment
of length `E` can be counted in the high part without overlapping the translate.
Used in `eq:mean-window`. -/
private theorem window_tail_pair {F : ℝ → ℝ} {t₀ A w E : ℝ}
    (hm : AEMeasurable F (volume.restrict (Ioo t₀ (t₀ + A))))
    (hd : 0 ≤ windowL + w) (hdA : windowL + w ≤ A) (hE : 0 ≤ E) (hEd : E ≤ windowL + w)
    (hstep : ∀ t ∈ Ioo t₀ (t₀ + A), t + windowL + w ∈ Ioo t₀ (t₀ + A) →
      F t < w → windowB - w ≤ F (t + windowL + w))
    (hstart : ∀ y ∈ Ioo (0 : ℝ) E, windowB - w ≤ F (t₀ + y)) :
    A - (windowL + w) + E ≤ windowTail F t₀ A w + windowTail F t₀ A (windowB - w) := by
  let d := windowL + w
  let I := Ioo t₀ (t₀ + A)
  let P := Ioo t₀ (t₀ + A - d)
  let S := windowLevel F t₀ A w
  let Q := (fun t : ℝ ↦ t + -d) ⁻¹' (P \ S)
  let R := Ioo t₀ (t₀ + E)
  have hnm : NullMeasurableSet S volume := by
    have hs := (nullMeasurableSet_restrict (μ := volume) (s := I)
      measurableSet_Ioo.nullMeasurableSet).mp
      (hm.nullMeasurableSet_preimage (s := Ici w) measurableSet_Ici)
    change NullMeasurableSet (I ∩ F ⁻¹' Ici w) volume
    rwa [inter_comm] at hs
  have hP : volume.real P = A - d := by
    rw [volumeReal_window _ _ (by dsimp [d]; linarith)]
    ring
  have hcut := measureReal_inter_add_sdiff₀ (s := P) hnm measure_Ioo_lt_top.ne
  have hQ : volume.real Q = volume.real (P \ S) :=
    congrArg ENNReal.toReal (measure_preimage_add_right volume (-d) (P \ S))
  have hPcap : volume.real (P ∩ S) ≤ volume.real S :=
    measureReal_mono inter_subset_right (volume_ne_top_of_window (windowLevel_subset F t₀ A w))
  have hQsub : Q ⊆ windowLevel F t₀ A (windowB - w) := by
    intro t ht
    change t + -d ∈ P \ S at ht
    have ht' : t + -d ∈ I := ⟨ht.1.1, by have := ht.1.2; dsimp [I, P] at *; linarith⟩
    have htI : t ∈ I := by
      have h₁ := ht.1.1
      have h₂ := ht.1.2
      dsimp [I, P, d] at *
      exact ⟨by linarith, by linarith⟩
    refine ⟨htI, ?_⟩
    have he : t + -d + windowL + w = t := by dsimp [d]; ring
    have hlow : F (t + -d) < w := lt_of_not_ge (fun h ↦ ht.2 ⟨ht', h⟩)
    have hti : t + -d + windowL + w ∈ I := by rwa [he]
    simpa only [he] using hstep (t + -d) ht' hti hlow
  have hRsub : R ⊆ windowLevel F t₀ A (windowB - w) := by
    intro t ht
    have h₁ := ht.1
    have h₂ := ht.2
    change t₀ < t at h₁
    change t < t₀ + E at h₂
    have htI : t ∈ I := ⟨h₁, h₂.trans_le (add_le_add_right (hEd.trans hdA) t₀)⟩
    have hy : t - t₀ ∈ Ioo (0 : ℝ) E := ⟨by linarith, by linarith⟩
    exact ⟨htI, by simpa only [add_sub_cancel] using hstart (t - t₀) hy⟩
  have hdis : R ∩ Q = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨hr, hq⟩
    have h₁ : t < t₀ + E := hr.2
    have h₂ : t₀ < t + -d := hq.1.1
    dsimp [d] at h₂
    linarith
  have hcap := measureReal_union_add_inter₀' (μ := volume) (s := R) (t := Q)
    measurableSet_Ioo.nullMeasurableSet measure_Ioo_lt_top.ne
    (volume_ne_top_of_window (hQsub.trans (windowLevel_subset F t₀ A _)))
  have hvolR : volume.real R = E := by
    rw [volumeReal_window _ _ (by linarith), add_sub_cancel_left]
  have hbound := measureReal_mono (union_subset hRsub hQsub)
    (volume_ne_top_of_window (windowLevel_subset F t₀ A (windowB - w)))
  rw [hdis, measureReal_empty, add_zero, hvolR, hQ] at hcap
  rw [hP] at hcut
  change _ ≤ volume.real S + volume.real (windowLevel F t₀ A (windowB - w))
  linarith

/-- The initial lower bound guarantees that every initial segment of length `K`
is in the superlevel set at height `z` when `K ≤ H - z`. Used in `eq:mean-window`. -/
private theorem window_tail_initial {F : ℝ → ℝ} {t₀ A z K : ℝ}
    (hin : ∀ y ∈ Ioo (0 : ℝ) A, windowH - y ≤ F (t₀ + y))
    (hK : 0 ≤ K) (hKA : K ≤ A) (hKz : K ≤ windowH - z) : K ≤ windowTail F t₀ A z := by
  have hs : Ioo t₀ (t₀ + K) ⊆ windowLevel F t₀ A z := by
    intro t ht
    have hy : t - t₀ ∈ Ioo (0 : ℝ) A := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hl := hin (t - t₀) hy
    rw [add_sub_cancel] at hl
    exact ⟨⟨ht.1, by linarith [ht.2]⟩, by linarith [ht.2]⟩
  have h := measureReal_mono hs (volume_ne_top_of_window (windowLevel_subset F t₀ A z))
  rwa [volumeReal_window _ _ (by linarith), add_sub_cancel_left] at h

private noncomputable def windowReserve (e : Bool) (G : ℝ → ℝ) : ℝ :=
  ∫ z in (windowB / 2)..windowB, (windowWeight e z - windowWeight e (windowB - z)) * G z

/-- Pair the part of the high tail carrying the reflected low weight with the
low tail, retaining the difference of weights as a separate term. Used in `eq:mean-weight`. -/
private theorem window_pair_integral {G : ℝ → ℝ} {A δ K : ℝ} (e : Bool)
    (hG : Measurable G) (hGn : ∀ z, 0 ≤ G z) (hGA : ∀ z, G z ≤ A)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ windowB / 2)
    (hPair : ∀ w ∈ Icc δ (windowB / 2), K ≤ G w + G (windowB - w)) :
    K * (windowPhi e (windowB / 2) - windowPhi e δ) + windowReserve e G ≤
      ∫ z in δ..windowB, windowWeight e z * G z := by
  let m := windowB / 2
  let f := fun z ↦ windowWeight e z * G z
  let g := fun z ↦ windowWeight e z * G (windowB - z)
  have hb : m ≤ windowB := by dsimp [m]; linarith [windowB_bounds.1]
  have hf u v huv : IntervalIntegrable f volume u v :=
    intervalIntegrable_weight_tail hG hGn hGA e u v huv
  have hg u v huv : IntervalIntegrable g volume u v := intervalIntegrable_weight_tail
    (hG.comp (measurable_const.sub measurable_id)) (fun _ ↦ hGn _) (fun _ ↦ hGA _) e u v huv
  have hzero : windowB - windowB = 0 := sub_self _
  have hmid : windowB - m = m := by dsimp [m]; ring
  have hrev : (∫ z in m..windowB, windowWeight e (windowB - z) * G z) = ∫ z in 0..m, g z := by
    calc
      _ = ∫ z in m..windowB, g (windowB - z) := by
        apply integral_congr
        intro z _
        simp [g]
      _ = _ := by rw [integral_comp_sub_left, hzero, hmid]
  have hri : IntervalIntegrable (fun z ↦ windowWeight e (windowB - z) * G z) volume m windowB := by
    have h := (hg 0 m (hδ.trans hδ')).symm.comp_sub_left windowB
    simpa only [hmid, sub_zero, g, sub_sub_cancel] using h
  have hres : windowReserve e G = (∫ z in m..windowB, f z) - ∫ z in 0..m, g z := by
    unfold windowReserve
    simp_rw [sub_mul]
    rw [integral_sub (hf _ _ hb) hri, hrev]
  have hpair_int : (∫ z in δ..m, K * windowWeight e z) ≤ ∫ z in δ..m, f z + g z := by
    apply integral_mono_on hδ' ((continuous_windowWeight e).intervalIntegrable δ m |>.const_mul K)
      ((hf _ _ hδ').add (hg _ _ hδ'))
    intro z hz
    exact (mul_le_mul_of_nonneg_right (hPair z hz) (windowWeight_pos e z).le).trans_eq (by
      dsimp [f, g]
      ring)
  rw [intervalIntegral.integral_const_mul, integral_windowWeight,
    integral_add (hf _ _ hδ') (hg _ _ hδ')] at hpair_int
  have hfadd := integral_add_adjacent_intervals (hf _ _ hδ') (hf _ _ hb)
  have hgadd := integral_add_adjacent_intervals (hg _ _ hδ) (hg _ _ hδ')
  have hgnon : 0 ≤ ∫ z in 0..δ, g z :=
    integral_nonneg_of_forall hδ (fun z ↦ mul_nonneg (windowWeight_pos e z).le (hGn _))
  change _ ≤ ∫ z in δ..windowB, f z
  rw [hres]
  linarith

/-- The reserved term is largest when the entire window is above every threshold.
Used in `eq:mean-weight`. -/
private theorem window_reserve_le {G : ℝ → ℝ} {A : ℝ} (e : Bool)
    (hG : Measurable G) (hGn : ∀ z, 0 ≤ G z) (hGA : ∀ z, G z ≤ A) :
    windowReserve e G ≤ A *
      (windowPhi e windowB - 2 * windowPhi e (windowB / 2) + windowPhi e 0) := by
  let m := windowB / 2
  let f := windowWeight e
  have hb : m ≤ windowB := by dsimp [m]; linarith [windowB_bounds.1]
  have hh : 0 ≤ m := by dsimp [m]; linarith [windowB_bounds.1]
  have hmid : windowB - m = m := by dsimp [m]; ring
  have hrf : Continuous (fun z ↦ f (windowB - z)) :=
    (continuous_windowWeight e).comp (continuous_const.sub continuous_id)
  have hif := (continuous_windowWeight e).intervalIntegrable (μ := volume) m windowB
  have hir := hrf.intervalIntegrable (μ := volume) m windowB
  have hit := intervalIntegrable_weight_tail hG hGn hGA e _ _ hb
  have hgref : Measurable (fun z ↦ G (windowB - z)) :=
    hG.comp (measurable_const.sub measurable_id)
  have hrt := (intervalIntegrable_weight_tail hgref (fun _ ↦ hGn _) (fun _ ↦ hGA _) e 0 m hh).symm
    |>.comp_sub_left windowB
  have hrt' : IntervalIntegrable (fun z ↦ f (windowB - z) * G z) volume m windowB := by
    simpa only [hmid, sub_zero, sub_sub_cancel] using hrt
  calc
    windowReserve e G ≤ ∫ z in m..windowB, (f z - f (windowB - z)) * A := by
      unfold windowReserve
      refine integral_mono_on hb ?_ ((hif.sub hir).mul_const A) ?_
      · simp_rw [sub_mul]
        exact hit.sub hrt'
      · intro z hz
        exact mul_le_mul_of_nonneg_left (hGA z) (sub_nonneg.mpr (windowWeight_mono e (by
          have hz' : windowB / 2 ≤ z := hz.1
          linarith)))
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_sub hif hir]
      rw [show (∫ z in m..windowB, f (windowB - z)) = ∫ z in 0..m, f z by
        rw [integral_comp_sub_left, sub_self, hmid]]
      change ((∫ z in m..windowB, windowWeight e z) - (∫ z in 0..m, windowWeight e z)) * A = _
      rw [integral_windowWeight, integral_windowWeight]
      dsimp [m]
      ring

private theorem window_integral_linear (H u : ℝ) :
    (∫ z in u..H, H - z) = (H - u) ^ 2 / 2 := by
  have h : IntervalIntegrable (fun z : ℝ ↦ z) volume u H :=
    continuous_id.intervalIntegrable u H
  rw [integral_sub intervalIntegrable_const h, intervalIntegral.integral_const, integral_id,
    smul_eq_mul]
  ring

/-- Reflected and excess tails on an interval of one minimizing parity (`sec:mean`). -/
@[blueprint "lem_weighted_window"]
theorem weightedWindow :
    ∃ C ≥ (0 : ℝ), ∀ (F : ℝ → ℝ) (t₀ A δ : ℝ) (useExp : Bool),
      let I := Ioo t₀ (t₀ + A)
      let G := fun z ↦ volume.real {t ∈ I | z ≤ F t}
      let Φ := fun y : ℝ ↦ if useExp then Real.exp y else y
      let weight := fun y : ℝ ↦ if useExp then Real.exp y else 1
      let l := Real.log (3 / 2)
      let b := Real.log (10 / 9)
      let estimate := A * Φ (b / 2) - 2 * δ * A +
        ∫ z in (b / 2)..b, (weight z - weight (b - z)) * G z
      0 < A → 0 < δ → δ < b / 2 → AEMeasurable F (volume.restrict I) →
      (∃ M : ℝ, ∀ t ∈ I, 0 ≤ F t ∧ F t ≤ M) →
      (∀ w ∈ Icc δ (b / 2), ∀ t ∈ I, t + l + w ∈ I → F t < w → b - w ≤ F (t + l + w)) →
      ((∀ y ∈ Ioo (0 : ℝ) A, Real.log (4 / 3) - y ≤ F (t₀ + y)) →
        estimate ≤ ∫ t in t₀..(t₀ + A), Φ (F t)) ∧
      estimate - C ≤ ∫ t in t₀..(t₀ + A), Φ (F t) := by
  refine ⟨1, by norm_num, ?_⟩
  intro F t₀ A δ e
  dsimp only
  intro hA hδ hδ' hm hbd hstep
  let G := windowTail F t₀ A
  let P := windowPhi e
  let W := windowWeight e
  let m := windowB / 2
  let T := windowL + m
  let R := windowReserve e G
  let J := ∫ t in t₀..(t₀ + A), P (F t)
  let E := A * P m - 2 * δ * A + R
  change ((∀ y ∈ Ioo (0 : ℝ) A, windowH - y ≤ F (t₀ + y)) → E ≤ J) ∧ E - 1 ≤ J
  have hG := (antitone_windowTail F t₀ A).measurable
  have hGn : ∀ z, 0 ≤ G z := windowTail_nonneg F t₀ A
  have hGA : ∀ z, G z ≤ A := fun z ↦ windowTail_le F t₀ A z hA.le
  have hl := windowL_bounds
  have hb := windowB_bounds
  have hh := windowH_bounds
  have hmb : m ≤ windowB := by dsimp [m]; linarith
  have hbH : windowB ≤ windowH := by linarith
  have hHT : windowH ≤ T := by dsimp [T, m]; linarith
  have hT : 0 < T := by dsimp [T, m]; linarith
  have hTmax : T ≤ 93 / 200 := by dsimp [T, m]; linarith
  have hδm : δ ≤ m := hδ'.le
  have hδb : δ ≤ windowB := hδm.trans hmb
  have hInt u v huv : IntervalIntegrable (fun z ↦ W z * G z) volume u v :=
    intervalIntegrable_weight_tail hG hGn hGA e u v huv
  have hLayer {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      A * P 0 + (∫ z in u..v, W z * G z) ≤ J :=
    window_layer_lower e hA hu huv hm hbd
  have hPair {K : ℝ} (h : ∀ w ∈ Icc δ m, K ≤ G w + G (windowB - w)) :
      K * (P m - P δ) + R ≤ ∫ z in δ..windowB, W z * G z :=
    window_pair_integral e hG hGn hGA hδ.le hδm h
  have hR : R ≤ A * (P windowB - 2 * P m + P 0) := window_reserve_le e hG hGn hGA
  have hupper : E ≤ A * P 0 + (3 / 50) * A := by
    have hhigh : P windowB - P m ≤ 3 / 50 := windowPhi_high_sub e
    have hs := mul_le_mul_of_nonneg_right hhigh hA.le
    have hn := mul_nonneg hδ.le hA.le
    dsimp only [E]
    nlinarith only [hR, hs, hn]
  have hδcost : A * (P δ - P 0) ≤ A * (2 * δ) :=
    mul_le_mul_of_nonneg_left (windowPhi_low_sub e hδ.le hδm) hA.le
  have hhalf : P m - P δ ≤ 11 / 200 :=
    (sub_le_sub_left (windowPhi_mono e hδ.le) _).trans (windowPhi_half_sub e)
  have hhalfn : 0 ≤ P m - P δ := sub_nonneg.mpr (windowPhi_mono e hδm)
  by_cases hlong : T ≤ A
  · have htrans (w : ℝ) (hw : w ∈ Icc δ m) {K : ℝ} (hK : 0 ≤ K)
        (hKw : K ≤ windowL + w)
        (hstart : ∀ y ∈ Ioo (0 : ℝ) K, windowB - w ≤ F (t₀ + y)) :
        A - (windowL + w) + K ≤ G w + G (windowB - w) := by
      have hwpos := hδ.trans_le hw.1
      exact window_tail_pair hm (by linarith) ((add_le_add_right hw.2 windowL).trans hlong)
        hK hKw (hstep w hw) hstart
    constructor
    · intro hin
      have hpair := hPair (K := A - (windowL + windowB - windowH)) (fun w hw ↦ by
        have hwpos := hδ.trans_le hw.1
        have hp := htrans w hw (K := windowH - windowB + w) (by linarith) (by linarith)
          (fun y hy ↦ by
            have hyA : y ∈ Ioo 0 A := ⟨hy.1, by linarith [hy.2, hw.2]⟩
            exact (by linarith [hy.2] : windowB - w ≤ windowH - y).trans (hin y hyA))
        linarith)
      have htail : (windowH - windowB) ^ 2 / 2 ≤ ∫ z in windowB..windowH, W z * G z := by
        rw [← window_integral_linear]
        apply integral_mono_on hbH ((continuous_const.sub continuous_id).intervalIntegrable _ _)
          (hInt _ _ hbH)
        intro z hz
        have hn : 0 ≤ windowH - z := sub_nonneg.mpr hz.2
        have hK : windowH - z ≤ A := by linarith [hz.1]
        exact (window_tail_initial hin hn hK le_rfl).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (windowWeight_one_le e (by linarith [hz.1])) (hGn z))
      have htotal := hLayer hδ.le (hδb.trans hbH)
      rw [← integral_add_adjacent_intervals (hInt _ _ hδb) (hInt _ _ hbH)] at htotal
      -- The initial tail beyond `b` pays the loss from translating the window.
      have hcost : (windowL + windowB - windowH) * (P m - P δ) ≤ (windowH - windowB) ^ 2 / 2 := by
        have hc := mul_le_mul (show windowL + windowB - windowH ≤ 6 / 25 by linarith)
          hhalf hhalfn (by norm_num : (0 : ℝ) ≤ 6 / 25)
        have ht := mul_nonneg (show 0 ≤ windowH - windowB - 17 / 100 by linarith)
          (show 0 ≤ windowH - windowB + 17 / 100 by linarith)
        nlinarith only [hc, ht]
      dsimp only [E]
      nlinarith only [hpair, htail, htotal, hcost, hδcost]
    · have hpair := hPair (K := A - (windowL + windowB)) (fun w hw ↦ by
        have hwpos := hδ.trans_le hw.1
        have hp := htrans w hw (K := 0) le_rfl (by linarith)
          (by intro y hy; exact (not_lt_of_ge hy.1.le hy.2).elim)
        have hwb : w ≤ windowB := hw.2.trans hmb
        linarith)
      have htotal := hLayer hδ.le hδb
      have hcost : (windowL + windowB) * (P m - P δ) ≤ 1 := by
        have hc := mul_le_mul (show windowL + windowB ≤ 13 / 25 by linarith)
          hhalf hhalfn (by norm_num : (0 : ℝ) ≤ 13 / 25)
        linarith
      dsimp only [E]
      nlinarith only [hpair, htotal, hcost, hδcost]
  · have hshort := le_of_not_ge hlong
    have hbase : A * P 0 ≤ J := by simpa only [integral_same, add_zero] using hLayer le_rfl le_rfl
    constructor
    · intro hin
      -- Compress the initial tail profile at length `T` to the shorter window.
      let q := A / T
      have hq : 0 ≤ q := div_nonneg hA.le hT.le
      have hq' : q ≤ 1 := (div_le_iff₀ hT).mpr (by simpa using hshort)
      have hqT : q * T = A := div_mul_cancel₀ _ hT.ne'
      have hb0 : 0 ≤ windowH := by linarith
      have hlin : q * (windowH ^ 2 / 2) ≤ ∫ z in 0..windowH, W z * G z := by
        have heq : (∫ z in 0..windowH, q * (windowH - z)) = q * (windowH ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, window_integral_linear, sub_zero]
        rw [← heq]
        apply integral_mono_on hb0
          (((continuous_const.sub continuous_id).intervalIntegrable _ _).const_mul q) (hInt _ _ hb0)
        intro z hz
        have hn := sub_nonneg.mpr hz.2
        have hKA : q * (windowH - z) ≤ A := by
          rw [← hqT]
          exact mul_le_mul_of_nonneg_left (by linarith [hz.1]) hq
        have hKz : q * (windowH - z) ≤ windowH - z := by
          simpa using mul_le_mul_of_nonneg_right hq' hn
        exact (window_tail_initial hin (mul_nonneg hq hn) hKA hKz).trans (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (windowWeight_one_le e hz.1) (hGn z))
      have hmean : (3 / 50) * A ≤ q * (windowH ^ 2 / 2) := calc
        (3 / 50) * A = q * ((3 / 50) * T) := by rw [← hqT]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hq
          nlinarith [sq_nonneg (windowH - 7 / 25)]
      exact hupper.trans (by linarith only [hLayer le_rfl hb0, hlin, hmean])
    · have hs : (3 / 50) * A ≤ 1 := by linarith
      linarith only [hbase, hupper, hs]

end PartitionParityEtaPowers.Exponents
