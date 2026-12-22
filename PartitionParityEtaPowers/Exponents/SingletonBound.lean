/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
import PartitionParityEtaPowers.Exponents.OrdinaryComparison
import PartitionParityEtaPowers.Exponents.OrdinaryDomination

/-! # An unrestricted comparison dominated by the ordinary partition count -/

public section

namespace PartitionParityEtaPowers

/-- A fixed comparison transfers the uniform lower estimate to `N` in `th:comparison`. -/
@[blueprint "lem_unrestricted_count_below_partition"]
theorem exists_comparison_count_le_smallerCount :
    ∃ C : ComparisonData, ∀ X ≥ (1 : ℝ), C.unrestricted.count X ≤ smallerCount X :=
  ⟨Exponents.ordinaryComparison.toComparisonData, Exponents.ordinaryDomination.2.2.1⟩

end PartitionParityEtaPowers
