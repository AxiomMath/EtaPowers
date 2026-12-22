/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Filter.IsBounded

/-! # Monotonicity of lower logarithmic density -/

public section

open Filter MeasureTheory Real Set

namespace PartitionParityEtaPowers

/-- Lower logarithmic density, as used in `cor:patterns`, preserves inclusion. -/
@[blueprint "lem_uniform_density_mono"]
theorem lowerLogDensity_mono : Monotone lowerLogDensity := by
  intro E F hEF
  let a : ℝ := exp (exp 1)
  have ha : 0 < a := exp_pos _
  have ha' : 1 < a := one_lt_exp_iff.mpr (exp_pos _)
  let I (T : ℝ) := Icc a T
  let J (s : Set ℝ) (T : ℝ) := ∫ x in s ∩ I T, x⁻¹
  have integrable (T : ℝ) : IntegrableOn (fun x : ℝ ↦ x⁻¹) (I T) :=
    ((continuousOn_id (s := Icc a T)).inv₀ fun _ hx ↦ (ha.trans_le hx.1).ne').integrableOn_Icc
  have pos (T : ℝ) : 0 ≤ᵐ[volume.restrict (I T)] fun x : ℝ ↦ x⁻¹ :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx ↦ inv_nonneg.mpr (ha.le.trans hx.1)
  have pos' (s : Set ℝ) (T : ℝ) : 0 ≤ᵐ[volume.restrict (s ∩ I T)] fun x : ℝ ↦ x⁻¹ :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (pos T)
  have hmono (T : ℝ) : J E T ≤ J F T :=
    setIntegral_mono_set ((integrable T).mono_set inter_subset_right) (pos' F T)
      (.of_forall fun _ hx ↦ ⟨hEF hx.1, hx.2⟩)
  have hupper (T : ℝ) (hT : a ≤ T) : J F T ≤ log T := by
    calc
      J F T ≤ ∫ x in Icc a T, x⁻¹ := setIntegral_mono_set (integrable T) (pos T)
        (.of_forall fun _ hx ↦ hx.2)
      _ = log (T / a) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
        exact integral_inv_of_pos ha (ha.trans_le hT)
      _ ≤ log T := by
        rw [log_div (ha.trans_le hT).ne' ha.ne']
        exact sub_le_self _ (log_nonneg ha'.le)
  change liminf (fun T ↦ J E T / log T) atTop ≤ liminf (fun T ↦ J F T / log T) atTop
  apply liminf_le_liminf
  · filter_upwards [eventually_ge_atTop a] with T hT
    exact div_le_div_of_nonneg_right (hmono T) (log_nonneg (ha'.le.trans hT))
  · refine ⟨0, ?_⟩
    change ∀ᶠ T in atTop, 0 ≤ J E T / log T
    filter_upwards [eventually_ge_atTop a] with T hT
    exact div_nonneg (setIntegral_nonneg_of_ae_restrict (pos' E T)) (log_nonneg (ha'.le.trans hT))
  · apply isCoboundedUnder_ge_of_eventually_le atTop (x := 1)
    filter_upwards [eventually_ge_atTop a] with T hT
    exact (div_le_one (log_pos (ha'.trans_le hT))).mpr (hupper T hT)

end PartitionParityEtaPowers
