/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Data.Nat.ModEq
import PartitionParityEtaPowers.Reduction.ComparisonGrade

/-! # Squares of units modulo twenty-four -/

public section

namespace PartitionParityEtaPowers.Shifts

/-- The square of an integer prime to six has grade one (`sec:faber`). -/
theorem sq_modEq_one_of_coprime_six (u : ℕ) (hu : u.Coprime 6) : u ^ 2 ≡ 1 [MOD 24] := by
  simpa only [pow_two] using Reduction.mul_self_modEq_one hu

end PartitionParityEtaPowers.Shifts
