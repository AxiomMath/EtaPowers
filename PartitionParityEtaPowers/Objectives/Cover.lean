/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import PartitionParityEtaPowers.Exponents
import PartitionParityEtaPowers.Exponents.CoverLemma
import PartitionParityEtaPowers.Exponents.CoverMass
import PartitionParityEtaPowers.Exponents.DoubleCover

/-!
# Cover

The statements of manuscript results `lem:cover` and `prop:cover`.
-/

public section

open Filter MeasureTheory Set

namespace PartitionParityEtaPowers

/-- `lem:cover`: let `E` be bounded and measurable and let `0 < β ≤ 1`.  If every point of
`Y` either lies in `E` or admits some `w < y` on which `E` fills at least the proportion
`β` of `[w, y]`, then the outer measure of `Y` is at most `|E| / β`. -/
@[blueprint "lem_cover_objective"]
theorem cover_outerMeasure_le (E : Set ℝ) (hE : MeasurableSet E)
    (hbd : Bornology.IsBounded E) (Y : Set ℝ) (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hY : ∀ y ∈ Y, y ∈ E ∨ ∃ w < y, β * (y - w) ≤ volume.real (E ∩ Icc w y)) :
    volume Y ≤ ENNReal.ofReal (volume.real E / β) :=
  Exponents.cover_measure_le E hE.nullMeasurableSet hbd Y β hβ hβ' hY

/-- `prop:cover`: a window of density at least `β` below every large real outside `E`
forces the lower density of `E` to be at least `β/(1+Ψβ)` and at least `d₂(ψ,Ψ,β)`. -/
@[blueprint "prop_cover_objective"]
theorem cover_liminf_density (E : Set ℝ) (hE : MeasurableSet E)
    (ψ Ψ β : ℝ) (hψ : 1 ≤ ψ) (hψΨ : ψ < Ψ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (L₀ : ℝ) (hwin : ∀ s ≥ L₀, s ∉ E → ∃ u ∈ Icc ψ Ψ,
      (u = Ψ ∧ Ψ * s ∈ E) ∨
      (u < Ψ ∧ β * (Ψ - u) * s ≤ volume.real (E ∩ Icc (u * s) (Ψ * s)))) :
    max (β / (1 + Ψ * β)) (coverD2 ψ Ψ β) ≤
      liminf (fun T : ℝ ↦ volume.real (E ∩ Icc (Real.exp 1) T) / T) atTop := by
  -- Raising the threshold only strengthens the hypothesis, so we may assume `L₀ ≥ e`.
  have hwin' : ∀ s ≥ max L₀ (Real.exp 1), s ∉ E → ∃ u ∈ Icc ψ Ψ,
      (u = Ψ ∧ Ψ * s ∈ E) ∨
      (u < Ψ ∧ β * (Ψ - u) * s ≤ volume.real (E ∩ Icc (u * s) (Ψ * s))) :=
    fun s hs ↦ hwin s (le_trans (le_max_left _ _) hs)
  have hmain := Exponents.cover_density hE.nullMeasurableSet hψ hψΨ hβ hβ'
    (le_max_right L₀ (Real.exp 1)) hwin'
  simpa only [Exponents.coverMass_def] using hmain

end PartitionParityEtaPowers
