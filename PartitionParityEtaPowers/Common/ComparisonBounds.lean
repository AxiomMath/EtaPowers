/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Interval.Set.Nat
import PartitionParityEtaPowers.Common.CountMonotone

/-! # Elementary bounds for both types of comparison minima -/

public section

namespace PartitionParityEtaPowers

/-- The minimum cannot decrease, and it counts only positive indices (`prop:alternative`). -/
@[blueprint "lem_comparison_count_bounds"]
theorem comparisonCount_monotone_and_le :
    (∀ C : LocalData, Monotone C.count ∧ ∀ X ≥ (0 : ℝ), (C.count X : ℝ) ≤ X) ∧
      ∀ {ι : Sort*} [Nonempty ι] (Cs : ι → ComparisonData),
        Monotone (familyCount Cs) ∧ ∀ X ≥ (0 : ℝ), (familyCount Cs X : ℝ) ≤ X := by
  have localBounds (C : LocalData) :
      Monotone C.count ∧ ∀ X ≥ (0 : ℝ), (C.count X : ℝ) ≤ X := by
    constructor
    · exact fun _ _ h ↦ min_le_min (monotone_countUpTo _ h) (monotone_countUpTo _ h)
    · intro X hX
      have h₁ : C.parityCount 0 X ≤ (Set.Ioc 0 ⌊X⌋₊).ncard := by
        apply Set.ncard_le_ncard _ (Set.finite_Ioc ..)
        exact fun _ hn ↦ ⟨hn.2.1.1, Nat.le_floor hn.1⟩
      have h₂ : C.count X ≤ ⌊X⌋₊ := (min_le_left ..).trans (by simpa using h₁)
      exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le hX)
  refine ⟨localBounds, ?_⟩
  intro ι hι Cs
  refine ⟨fun _ _ h ↦ ciInf_mono (OrderBot.bddBelow _) (fun i ↦ (localBounds _).1 h), ?_⟩
  intro X hX
  let i := Classical.choice hι
  have h : familyCount Cs X ≤ (Cs i).unrestricted.count X := ciInf_le (OrderBot.bddBelow _) i
  exact (Nat.cast_le.mpr h).trans ((localBounds _).2 _ hX)

end PartitionParityEtaPowers
