/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Set.Image
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.OrderClosed
import PartitionParityEtaPowers.Exponents.EndpointCover

/-! # Length frequency from persistent subintervals -/

public section

open MeasureTheory Set

namespace PartitionParityEtaPowers.Exponents

/-- Length frequency from persistent subintervals (`sec:frequency`). -/
@[blueprint "lem_interval_frequency"]
theorem intervalFrequency (G : Set ℝ) (hG : NullMeasurableSet G volume) (q m L : ℝ)
    (hq : 1 < q) (hm : 0 < m) (hm' : m < 1) (hL : 0 < L)
    (hwin : ∀ s ≥ L, s ∉ G → ∃ u ∈ Icc s (q * s), Icc u (u + m * (q * s - u)) ⊆ G)
    (T : ℝ) (hT : L < T) :
    m / (1 + q * m) * q * (T - L) ≤ volume.real (G ∩ Icc L (q * T)) := by
  let E := G ∩ Icc L (q * T)
  let F := Icc L T \ G
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hE : NullMeasurableSet E volume := hG.inter nullMeasurableSet_Icc
  have hEbd : Bornology.IsBounded E := (Metric.isBounded_Icc L (q * T)).subset inter_subset_right
  have hIccfin (a b : ℝ) : volume (Icc a b) ≠ ⊤ := by simp [Real.volume_Icc]
  have hEfin : volume E ≠ ⊤ := measure_ne_top_of_subset inter_subset_right (hIccfin L (q * T))
  have hscale : volume.real ((q * ·) '' F) = q * volume.real F := by
    have hpreimage : (q * ·) '' F = (q⁻¹ * ·) ⁻¹' F := by
      apply congrFun (image_eq_preimage_of_inverse (g := (q⁻¹ * ·)) ?_ ?_) F
      · intro x
        simp [hqpos.ne']
      · intro x
        simp [hqpos.ne']
    simp only [measureReal_def, hpreimage, Real.volume_preimage_mul_left (inv_ne_zero hqpos.ne'),
      inv_inv, abs_of_pos hqpos, ENNReal.toReal_mul, ENNReal.toReal_ofReal hqpos.le]
  have hscaled (β : ℝ) (hβ : 0 < β) (hβm : β < m) : q * volume.real F ≤ volume.real E / β := by
    have himage : (q * ·) '' F ⊆ E ∪ {v | ∃ u < v, β * (v - u) < volume.real (E ∩ Icc u v)} := by
      rintro v ⟨s, ⟨hs, hsG⟩, rfl⟩
      obtain ⟨u, hu, hkeep⟩ := hwin s hs.1 hsG
      have hqT : q * s ≤ q * T := mul_le_mul_of_nonneg_left hs.2 hqpos.le
      rcases hu.2.eq_or_lt with heq | hlt
      · -- A degenerate window still puts its endpoint in E.
        refine Or.inl ⟨hkeep ?_, (hs.1.trans hu.1).trans hu.2, hqT⟩
        simp [heq]
      · refine Or.inr ⟨u, hlt, ?_⟩
        have hend : u + m * (q * s - u) ≤ q * s := by
          linarith only [mul_le_mul_of_nonneg_right hm'.le (sub_nonneg.mpr hlt.le)]
        have hsub : Icc u (u + m * (q * s - u)) ⊆ E ∩ Icc u (q * s) := by
          intro x hx
          have hxu := hx.2.trans hend
          exact ⟨⟨hkeep hx, hs.1.trans (hu.1.trans hx.1), hxu.trans hqT⟩, hx.1, hxu⟩
        have hle := measureReal_mono hsub (measure_ne_top_of_subset inter_subset_left hEfin)
        have hstart : u ≤ u + m * (q * s - u) :=
          le_add_of_nonneg_right (mul_nonneg hm.le (sub_nonneg.mpr hlt.le))
        rw [Real.volume_real_Icc_of_le hstart, add_sub_cancel_left] at hle
        exact (mul_lt_mul_of_pos_right hβm (sub_pos.mpr hlt)).trans_le hle
    -- This uses outer monotonicity; the covering set need not be shown measurable.
    have houter := (measure_mono (μ := volume) himage).trans (endpointCover E hE hEbd β hβ
      (hβm.trans hm'))
    rw [← hscale]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top houter
    rw [ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hβ.le)] at hreal
    exact hreal
  have hlim : (q * volume.real F) * m ≤ volume.real E := by
    have hcont : Continuous (fun β : ℝ ↦ (q * volume.real F) * β) :=
      continuous_const.mul continuous_id
    refine le_of_tendsto (hcont.continuousWithinAt (s := Iio m) (x := m)).tendsto ?_
    filter_upwards [Ioo_mem_nhdsLT hm] with β hβ
    exact (le_div_iff₀ hβ.1).mp (hscaled β hβ.1 hβ.2)
  have hadd : volume.real (G ∩ Icc L T) + volume.real F = T - L := by
    simpa only [inter_comm (Icc L T) G, Real.volume_real_Icc_of_le hT.le] using
      measureReal_inter_add_sdiff₀ (s := Icc L T) hG (hIccfin L T)
  have hTq : T ≤ q * T := le_mul_of_one_le_left (hL.trans hT).le hq.le
  have hmono : volume.real (G ∩ Icc L T) ≤ volume.real E :=
    measureReal_mono (inter_subset_inter_right G (Icc_subset_Icc_right hTq)) hEfin
  calc
    m / (1 + q * m) * q * (T - L) = q * m * (T - L) / (1 + q * m) := by ring
    _ ≤ volume.real E := (div_le_iff₀ (by positivity)).2 <| calc
      q * m * (T - L) = q * m * volume.real (G ∩ Icc L T) + (q * volume.real F) * m := by
        rw [← hadd]
        ring
      _ ≤ q * m * volume.real E + volume.real E :=
        add_le_add (mul_le_mul_of_nonneg_left hmono (mul_nonneg hqpos.le hm.le)) hlim
      _ = _ := by ring

end PartitionParityEtaPowers.Exponents
