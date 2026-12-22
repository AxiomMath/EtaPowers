/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finsupp.Single
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
import PartitionParityEtaPowers.Counts
import PartitionParityEtaPowers.Objectives.FaberCoefficients

/-! # Empty-support normalization for the ordinary partition function -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows


/-- The ordinary specialization has just one shift and the matrix has no primitive
modification; the signed divisor sum is the Faber coefficient (`sec:seed`). -/
@[blueprint "lem_rows_ordinary"]
theorem ordinary_normalization :
    heckeTensorCoeff {1} ∅ = Finsupp.single (1, 1) 1 ∧ shiftSet {1} ∅ = {1} ∧
      (∀ L d s : ℕ, shiftSum {1} ∅ L d s = shiftMatrix L d s) ∧
      (Inputs.LevelNineModularity → Inputs.UnramifiedWeightZeroHecke →
        ∀ d : ℕ, 0 < d → d.Coprime 6 → ∀ t : ℤ, shiftDivisorSum {1} d t = faberCoeff d t) := by
  classical
  have hW : heckeTensorCoeff {1} ∅ = Finsupp.single (1, 1) 1 := by
    simp [heckeTensorCoeff, heckeTensorMul]
  refine ⟨hW, ?_, ?_, ?_⟩
  · simp [shiftSet, Finset.filter_singleton]
  · intro L d s
    simp [shiftSum, hW]
  · intro hm hh d hd hd₆ t
    rw [faberCoeff_eq_sum_partCoeff hm hh d hd hd₆]
    simp [shiftDivisorSum, delta]

end PartitionParityEtaPowers.Rows
