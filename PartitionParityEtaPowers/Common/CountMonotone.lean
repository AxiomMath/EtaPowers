/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Order.Floor.Semiring
public import PartitionParityEtaPowers.Counts
import Mathlib.Order.Interval.Set.Nat

/-! # Cutoff monotonicity -/

public section

namespace PartitionParityEtaPowers

/-- Increasing a cutoff includes the old set of counted indices in the new one (`lem:dom`). -/
@[blueprint "lem_count_up_to_mono"]
theorem monotone_countUpTo {R : Type*} [Semiring R] [PartialOrder R] [FloorSemiring R]
    (P : ℕ → Prop) : Monotone (countUpTo P : R → ℕ) := by
  intro X Y hXY
  unfold countUpTo
  refine Set.ncard_le_ncard (fun _ hn ↦ ⟨hn.1.trans hXY, hn.2⟩) ?_
  exact (Set.finite_Iic ⌊Y⌋₊).subset fun _ hn ↦ Nat.le_floor hn.1

end PartitionParityEtaPowers
