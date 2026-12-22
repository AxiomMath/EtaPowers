/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Data.Set.Image
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The measured quantity of `prop:cover`

`coverMass E T` is the quantity written `M(T) = |E ∩ [e,T]|` in the proof of `prop:cover`.
This file records the additivity, monotonicity and scaling facts that the two coverings
need.
-/

@[expose] public section

open MeasureTheory Set

namespace PartitionParityEtaPowers.Exponents

/-- `M(T) = |E ∩ [e,T]|` of `prop:cover`. -/
@[blueprint "def_cover_mass"]
noncomputable def coverMass (E : Set ℝ) (T : ℝ) : ℝ :=
  volume.real (E ∩ Icc (Real.exp 1) T)

variable {E : Set ℝ}

theorem coverMass_def (E : Set ℝ) (T : ℝ) :
    coverMass E T = volume.real (E ∩ Icc (Real.exp 1) T) := rfl

theorem coverMass_nonneg (T : ℝ) : 0 ≤ coverMass E T := measureReal_nonneg

private theorem inter_Icc_ne_top (a b : ℝ) : volume (E ∩ Icc a b) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Icc])

/-- `M` is monotone, since the intervals increase. -/
theorem coverMass_mono : Monotone (coverMass E) := fun _ _ h ↦
  measureReal_mono (inter_subset_inter_right E (Icc_subset_Icc_right h)) (inter_Icc_ne_top _ _)

/-- `M(T)` never exceeds `T`. -/
theorem coverMass_le {T : ℝ} (hT : Real.exp 1 ≤ T) : coverMass E T ≤ T := by
  calc coverMass E T ≤ volume.real (Icc (Real.exp 1) T) :=
        measureReal_mono inter_subset_right measure_Icc_lt_top.ne
    _ ≤ T := by
        rw [Real.volume_real_Icc_of_le hT]
        linarith [Real.exp_pos 1]

/-- Splitting the mass at an intermediate cutoff.  The two pieces overlap in a single
point, which is null. -/
theorem coverMass_inter_Icc (hE : NullMeasurableSet E volume) {a b : ℝ}
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    volume.real (E ∩ Icc a b) = coverMass E b - coverMass E a := by
  have hIocTop : volume (E ∩ Ioc a b) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Ioc])
  have hsplit : E ∩ Icc (Real.exp 1) b
      = (E ∩ Icc (Real.exp 1) a) ∪ (E ∩ Ioc a b) := by
    ext x
    constructor
    · rintro ⟨hx, h1, h2⟩
      rcases le_or_gt x a with h | h
      · exact Or.inl ⟨hx, h1, h⟩
      · exact Or.inr ⟨hx, h, h2⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, h1, h2.trans hab⟩
      · exact ⟨hx, ha.trans h1.le, h2⟩
  have hdisj : Disjoint (E ∩ Icc (Real.exp 1) a) (E ∩ Ioc a b) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, h2⟩ ⟨_, h3, _⟩
    exact absurd h3 (not_lt.mpr h2)
  have hadd : coverMass E b = coverMass E a + volume.real (E ∩ Ioc a b) := by
    rw [coverMass, coverMass, hsplit,
      measureReal_union₀ (hE.inter nullMeasurableSet_Ioc) hdisj.aedisjoint
        (inter_Icc_ne_top (Real.exp 1) a) hIocTop]
  -- `Icc` and `Ioc` differ by the single point `a`.
  have hae : E ∩ Ioc a b =ᵐ[volume] E ∩ Icc a b := by
    filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := a) (b := b)] with x hx
    simp only [Set.mem_inter_iff]
    exact and_congr_right fun _ ↦ hx
  rw [← measureReal_congr hae, hadd]
  ring

end PartitionParityEtaPowers.Exponents
