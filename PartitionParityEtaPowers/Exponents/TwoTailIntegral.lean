/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Two shifted tail constraints leave a separate middle contribution -/

public section

open MeasureTheory Set

namespace PartitionParityEtaPowers.Exponents

/-- Two shifted tail constraints leave a separate middle contribution (`sec:mean`). -/
@[blueprint "lem_two_tail_integral"]
theorem twoTailIntegral (ν : Measure ℝ) [IsProbabilityMeasure ν] (a A J k : ℝ)
    (hsupp : ∃ U : ℝ, ν (Icc a U)ᶜ = 0) (ha : a ≤ A) (hJ : A < J) (hk : 1 < k)
    (h₁ : ∀ d ∈ Icc (0 : ℝ) (A - a), 1 - ν.real (Ici (A - d)) ≤ ν.real (Ici (A + k * d)))
    (h₂ : ∀ d ∈ Icc (0 : ℝ) (A - a), 1 - ν.real (Ici (A - d)) ≤ 2 * ν.real (Ici (J + d))) :
    A + 2 * (k - 1) / (2 * k - 1) * (∫ w in A..J, ν.real (Ici w)) ≤ ∫ s, s ∂ν := by
  obtain ⟨U₀, hU₀⟩ := hsupp
  let D := A - a
  have hD : 0 ≤ D := sub_nonneg.mpr ha
  have hk₀ : 0 < k := zero_lt_one.trans hk
  let U := max U₀ (max (A + k * D) (J + D))
  have hUb : A + k * D ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hUc : J + D ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have haU : a ≤ U := by linarith
  have hs₀ : ∀ᵐ s ∂ν, s ∈ Icc a U₀ := mem_ae_iff.mpr hU₀
  have hs : ∀ᵐ s ∂ν, s ∈ Icc a U := hs₀.mono fun _ hs ↦ ⟨hs.1, hs.2.trans (le_max_left _ _)⟩
  let G := fun w ↦ ν.real (Ici w)
  have hanti : Antitone G := fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)
  have hGa (w v : ℝ) : IntervalIntegrable G volume w v := hanti.intervalIntegrable
  have hGpos (x : ℝ) : 0 ≤ G x := measureReal_nonneg
  have hi : Integrable (fun s ↦ s - a) ν := Integrable.of_bound
    ((continuous_id.sub continuous_const).aestronglyMeasurable) (U - a) (by
      filter_upwards [hs] with s hs
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] using
        sub_le_sub_right hs.2 a)
  have hid : Integrable (fun s : ℝ ↦ s) ν := by
    have hi' : Integrable (fun s : ℝ ↦ (s - a) + a) ν := hi.add (integrable_const a)
    simpa only [sub_add_cancel] using hi'
  have hmean : (∫ s, s ∂ν) - a = ∫ x in a..U, G x := by
    have hc := hi.integral_eq_integral_Ioc_meas_le
      (hs.mono fun s h ↦ sub_nonneg.mpr h.1)
      (hs.mono fun s h ↦ sub_le_sub_right h.2 a)
    rw [integral_sub hid (integrable_const a)] at hc
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hc
    have hsets (d : ℝ) : {s : ℝ | d ≤ s - a} = Ici (a + d) := by
      ext s; change d ≤ s - a ↔ a + d ≤ s; constructor <;> intro h <;> linarith
    simp only [hsets] at hc
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr haU)] at hc
    change (∫ s, s ∂ν) - a = ∫ x in (0 : ℝ)..U - a, G (a + x) at hc
    simpa only [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel] using hc
  let M := ∫ x in (0 : ℝ)..D, 1 - G (A - x)
  let P := ∫ x in A..U, G x
  let E := ∫ x in A..J, G x
  have href : Monotone (fun x ↦ G (A - x)) := fun _ _ h ↦ hanti (sub_le_sub_left h _)
  have hleft : IntervalIntegrable (fun x ↦ 1 - G (A - x)) volume 0 D :=
    intervalIntegrable_const.sub href.intervalIntegrable
  have hM : M = D - ∫ x in a..A, G x := by
    have hsub : (∫ x in (0 : ℝ)..D, G (A - x)) = ∫ x in a..A, G x := by
      have h := intervalIntegral.integral_comp_add_mul (f := G) (a := 0) (b := D)
        (show (-1 : ℝ) ≠ 0 by norm_num) A
      simp only [neg_one_mul, ← sub_eq_add_neg, sub_zero] at h
      norm_num only [inv_neg, inv_one, neg_one_smul, D, sub_sub_cancel] at h
      rwa [intervalIntegral.integral_symm A a]
    dsimp only [M]
    rw [intervalIntegral.integral_sub intervalIntegrable_const href.intervalIntegrable, hsub]
    simp
  have h₁' : M ≤ k⁻¹ * P := by
    have hAk : Antitone (fun x ↦ G (A + k * x)) := hanti.comp_monotone
      (fun _ _ h ↦ add_le_add_right (mul_le_mul_of_nonneg_left h hk₀.le) _)
    have hi := intervalIntegral.integral_mono_on hD hleft hAk.intervalIntegrable h₁
    rw [intervalIntegral.integral_comp_add_mul G hk₀.ne' A, mul_zero, add_zero, smul_eq_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl
      (by nlinarith) hUb (.of_forall hGpos) (hGa _ _)) (inv_nonneg.mpr hk₀.le))
  have h₂' : M ≤ 2 * (P - E) := by
    have hJ' : Antitone (fun x ↦ G (J + x)) :=
      hanti.comp_monotone (fun _ _ h ↦ add_le_add_right h _)
    have hi := intervalIntegral.integral_mono_on hD hleft (hJ'.intervalIntegrable.const_mul 2) h₂
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left,
      add_zero] at hi
    have hb : (∫ w in J..(J + D), G w) ≤ ∫ w in J..U, G w :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith) hUc (.of_forall hGpos) (hGa _ _)
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hGa A J) (hGa J U)
    dsimp only [E, P]
    linarith
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hGa a A) (hGa A U)
  have hid' : (∫ x, x ∂ν) = A + P - M := by dsimp only [P]; rw [hM]; dsimp only [D]; linarith
  change A + 2 * (k - 1) / (2 * k - 1) * E ≤ ∫ s, s ∂ν
  rw [hid']
  have h₁k : k * M ≤ P := by
    have h := mul_le_mul_of_nonneg_left h₁' hk₀.le
    rwa [← mul_assoc, mul_inv_cancel₀ hk₀.ne', one_mul] at h
  have h₂k := mul_le_mul_of_nonneg_left h₂' (sub_nonneg.mpr hk.le)
  have hres : 2 * (k - 1) * E ≤ (P - M) * (2 * k - 1) := by nlinarith
  have := (div_le_iff₀ (show 0 < 2 * k - 1 by linarith)).mpr hres
  rw [div_mul_eq_mul_div]
  linarith

end PartitionParityEtaPowers.Exponents
