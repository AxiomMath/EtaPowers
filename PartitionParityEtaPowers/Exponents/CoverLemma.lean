/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRight
import PartitionParityEtaPowers.Exponents.EndpointCover

/-!
# The covering lemma

`lem:cover`.  The rising-sun argument of `endpointCover` is stated with a strict density
inequality and `β < 1`; the manuscript states it with a weak inequality and allows `β = 1`.
Letting the parameter of `endpointCover` increase to `β` supplies the stronger form.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

/-- `lem:cover`: let `E` be bounded and measurable and let `0 < β ≤ 1`.  If every point of
`Y` either lies in `E` or is the right endpoint of an interval on which `E` has density at
least `β`, then the outer measure of `Y` is at most `|E| / β`. -/
@[blueprint "lem_cover"]
theorem cover_measure_le (E : Set ℝ) (hE : NullMeasurableSet E volume)
    (hbd : Bornology.IsBounded E) (Y : Set ℝ) (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hY : ∀ y ∈ Y, y ∈ E ∨ ∃ w < y, β * (y - w) ≤ volume.real (E ∩ Icc w y)) :
    volume Y ≤ ENNReal.ofReal (volume.real E / β) := by
  -- For every smaller parameter the hypothesis becomes the strict one of `endpointCover`.
  have key : ∀ b ∈ Ioo 0 β, volume Y ≤ ENNReal.ofReal (volume.real E / b) := by
    intro b hb
    refine (measure_mono ?_).trans (endpointCover E hE hbd b hb.1 (hb.2.trans_le hβ'))
    intro y hy
    rcases hY y hy with h | ⟨w, hw, hge⟩
    · exact Or.inl h
    · refine Or.inr ⟨w, hw, lt_of_lt_of_le ?_ hge⟩
      exact mul_lt_mul_of_pos_right hb.2 (sub_pos.mpr hw)
  -- Let the parameter increase to `β`.
  have hcont : ContinuousAt (fun b : ℝ ↦ ENNReal.ofReal (volume.real E / b)) β :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div continuousAt_id hβ.ne')
  have htend : Tendsto (fun b : ℝ ↦ ENNReal.ofReal (volume.real E / b)) (nhdsWithin β (Iio β))
      (nhds (ENNReal.ofReal (volume.real E / β))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hβ] with b hb using key b hb

end PartitionParityEtaPowers.Exponents
