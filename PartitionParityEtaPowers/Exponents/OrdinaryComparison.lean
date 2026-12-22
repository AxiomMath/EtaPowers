/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts

/-! # Unrestricted singleton comparison that counts the positive partition indices -/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

/-- Unrestricted singleton comparison that counts the positive partition indices (`th:dilation`). -/
@[blueprint "def_ordinary_comparison"]
def ordinaryComparison : LocalData :=
  ComparisonData.unrestricted
    { g := 1
      F := {1}
      unit_grade := by decide
      nonempty := Finset.singleton_nonempty _
      valid := by simp [Nat.ModEq] }

/-- The unrestricted singleton comparison has the single multiplier `1`, so it is one
square class and the revised constant of `th:comparison` applies to it. -/
@[blueprint "lem_ordinary_square_class"]
theorem ordinaryComparison_squareClass : ordinaryComparison.toComparisonData.SquareClass := by
  intro m hm n hn
  simp only [ordinaryComparison, ComparisonData.unrestricted, Finset.mem_singleton] at hm hn
  exact ⟨1, 1, one_pos, one_pos, by rw [hm, hn]⟩

end PartitionParityEtaPowers.Exponents
