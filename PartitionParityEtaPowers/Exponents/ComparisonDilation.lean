/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Exponents.GoldenPersistence
import PartitionParityEtaPowers.Exponents.IntervalFrequency
import PartitionParityEtaPowers.Exponents.VariableScaleLimits
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects

/-! # From the scarcity alternative to dilation bounds -/

public section

namespace PartitionParityEtaPowers

open Filter MeasureTheory Real Set
open scoped Topology

/-- Logarithmic mass becomes the ordinary length of the corresponding log interval.
Used in `sec:frequency`. -/
theorem logMass_eq_length (E : Set ℝ) (hE : MeasurableSet E) (a b : ℝ) :
    (∫ x in E ∩ Icc (exp a) (exp b), x⁻¹) = volume.real (exp ⁻¹' E ∩ Icc a b) := by
  let S := exp ⁻¹' E ∩ Icc a b
  have hS : MeasurableSet S := (hE.preimage measurable_exp).inter measurableSet_Icc
  have himg : E ∩ Icc (exp a) (exp b) = exp '' S := by
    ext x
    constructor
    · rintro ⟨hx, hax, hxb⟩
      have hxpos := (exp_pos a).trans_le hax
      refine ⟨log x, ⟨?_, ?_, ?_⟩, exp_log hxpos⟩
      · simpa [mem_preimage, exp_log hxpos] using hx
      · exact (le_log_iff_exp_le hxpos).mpr hax
      · exact (log_le_iff_le_exp hxpos).mpr hxb
    · rintro ⟨s, ⟨he, ha, hb⟩, rfl⟩
      exact ⟨he, exp_le_exp.mpr ha, exp_le_exp.mpr hb⟩
  rw [himg, integral_image_eq_integral_abs_deriv_smul hS
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) (exp_injective.injOn)]
  simp [Real.exp_pos, abs_of_pos, smul_eq_mul, S]

/-- A lower length bound with a fixed endpoint error gives a lower logarithmic density.
Used in `sec:frequency`. -/
private theorem density_of_log_length (E : Set ℝ) (hE : MeasurableSet E) (d K : ℝ)
    (hd : ∀ᶠ U : ℝ in atTop,
      d * (U - K) ≤ volume.real (exp ⁻¹' E ∩ Icc (exp 1) U)) :
    d ≤ lowerLogDensity E := by
  let f := fun U ↦ volume.real (exp ⁻¹' E ∩ Icc (exp 1) U) / U
  have heq : (fun T ↦ (∫ x in E ∩ Icc (exp (exp 1)) T, x⁻¹) / log T) =ᶠ[atTop]
      fun T ↦ f (log T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [exp_log hT, f] using
      congrArg (· / log T) (logMass_eq_length E hE (exp 1) (log T))
  rw [lowerLogDensity, Filter.liminf_congr heq]
  have hhi : ∀ᶠ U : ℝ in atTop, f U ≤ 1 := by
    filter_upwards [eventually_ge_atTop (exp 1)] with U hU
    apply (div_le_one ((exp_pos 1).trans_le hU)).mpr
    calc
      _ ≤ volume.real (Icc (exp 1) U) := measureReal_mono inter_subset_right measure_Icc_lt_top.ne
      _ ≤ U := by rw [volume_real_Icc_of_le hU]; linarith [exp_pos 1]
  have hlo : ∀ᶠ U : ℝ in atTop, 0 ≤ f U := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    exact div_nonneg measureReal_nonneg hU.le
  apply (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _ (tendsto_log_atTop.eventually hhi))
    (isBoundedUnder_of_eventually_ge (tendsto_log_atTop.eventually hlo))).mpr
  intro y hy
  refine tendsto_log_atTop.eventually (p := fun U ↦ y < f U) ?_
  have hlim : Tendsto (fun U : ℝ ↦ d * (1 - K / U)) atTop (𝓝 d) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.const_div_atTop K)).const_mul d
  filter_upwards [hd, hlim.eventually_const_lt hy, eventually_gt_atTop (0 : ℝ)] with U hU hyU hpos
  refine hyU.trans_le ((le_div_iff₀ hpos).mpr ?_)
  calc
    _ = d * (U - K) := by field_simp
    _ ≤ _ := hU

/-- Abstract passage from the estimates of `cor:crude` and `prop:alternative` to the three
qualitative conclusions of `th:local`. The count varies in the real cutoff, and no effective
prime distribution estimate is required. -/
@[blueprint "lem_dilation_from_alternative"]
theorem dilationBounds_of_alternative (H : ℝ → ℕ) (hmono : Monotone H)
    (hle : ∀ X ≥ (1 : ℝ), (H X : ℝ) ≤ X) (hcrude : CrudeCountBound H)
    (halt : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 → AlternativeCountBound ρ H) :
    DilationBoundsWith generalDensityBound H := by
  have hr₁ : 3 / 4 < goldenExponent := by
    unfold goldenExponent
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sqrt_nonneg (5 : ℝ)]
  have hr₂ : goldenExponent < 5 / 6 := by
    unfold goldenExponent
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hq : 1 < 2 * goldenExponent := by linarith
  have hm : 0 < intervalProportion := div_pos (sub_pos.mpr hr₁) (by linarith)
  have hm' : intervalProportion < 1 := by
    unfold intervalProportion
    apply (div_lt_one (by linarith : 0 < goldenExponent)).mpr
    linarith
  have hlimits := Exponents.variableScaleLimits H ((eventually_ge_atTop 1).mono hle)
    hcrude (fun ρ hlo hhi ↦ halt ρ hlo (hhi.trans hr₂))
  obtain ⟨c, hc, L, hL, hp⟩ := Exponents.goldenPersistence H hmono (halt _ hr₁ hr₂)
  let E := {X : ℝ | exp (exp 1) ≤ X ∧ goldenThreshold c X ≤ (H X : ℝ)}
  let G := exp ⁻¹' E
  have hcount : Monotone (fun X ↦ (H X : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr (hmono h)
  have hth : Measurable (goldenThreshold c) := measurable_id.pow
    (measurable_const.sub (measurable_const.div (measurable_log.comp measurable_log)))
  have hE : MeasurableSet E := measurableSet_Ici.inter (measurableSet_le hth hcount.measurable)
  have hG : MeasurableSet G := hE.preimage measurable_exp
  have hposL := (exp_pos 1).trans_le hL
  have hwin (s : ℝ) (hs : L ≤ s) (hbad : s ∉ G) :
      ∃ u ∈ Icc s (2 * goldenExponent * s),
        Icc u (u + intervalProportion * (2 * goldenExponent * s - u)) ⊆ G := by
    rcases hp s hs with h | ⟨u, hu, h⟩
    · exact False.elim (hbad ⟨exp_le_exp.mpr (hL.trans hs), h⟩)
    · exact ⟨u, hu, fun v hv ↦ ⟨exp_le_exp.mpr (hL.trans (hs.trans (hu.1.trans hv.1))), h v hv⟩⟩
  refine ⟨hlimits.2.2.2, c, hc, ⟨exp L, fun Z hZ ↦ ?_⟩, ?_⟩
  · have hZpos := (exp_pos L).trans_le hZ
    have hs : L ≤ log Z := (le_log_iff_exp_le hZpos).mpr hZ
    have hrs : Z ≤ Z ^ (2 * goldenExponent) :=
      Real.self_le_rpow_of_one_le (by linarith [Real.one_lt_exp_iff.mpr hposL]) hq.le
    by_cases hg : log Z ∈ G
    · exact ⟨Z, ⟨le_rfl, hrs⟩, by simpa [G, E, exp_log hZpos] using hg.2⟩
    · obtain ⟨u, hu, hgood⟩ := hwin _ hs hg
      have huG := hgood (left_mem_Icc.mpr (le_add_of_nonneg_right
        (mul_nonneg hm.le (sub_nonneg.mpr hu.2))))
      refine ⟨exp u, ⟨(log_le_iff_le_exp hZpos).mp hu.1, ?_⟩, huG.2⟩
      rw [rpow_def_of_pos hZpos, mul_comm]
      exact exp_le_exp.mpr hu.2
  · apply density_of_log_length E hE generalDensityBound (2 * goldenExponent * L)
    filter_upwards [eventually_gt_atTop (2 * goldenExponent * L)] with U hU
    have hqpos : 0 < 2 * goldenExponent := by linarith
    have hLU : L < U / (2 * goldenExponent) := (lt_div_iff₀ hqpos).mpr (by linarith)
    have h := Exponents.intervalFrequency G hG.nullMeasurableSet (2 * goldenExponent)
      intervalProportion L hq hm hm' hposL hwin _ hLU
    have heq : 2 * goldenExponent * (U / (2 * goldenExponent)) = U := by field_simp
    rw [heq] at h
    calc
      _ = (intervalProportion / (1 + 2 * goldenExponent * intervalProportion)) *
          (2 * goldenExponent) * (U / (2 * goldenExponent) - L) := by
          unfold generalDensityBound
          rw [mul_assoc _ (2 * goldenExponent), mul_sub (2 * goldenExponent), heq]
      _ ≤ volume.real (G ∩ Icc L U) := h
      _ ≤ _ := measureReal_mono (inter_subset_inter_right _ (Icc_subset_Icc_left hL))
        (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)

end PartitionParityEtaPowers
