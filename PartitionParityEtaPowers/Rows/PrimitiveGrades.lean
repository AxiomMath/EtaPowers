/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
import PartitionParityEtaPowers.Rows.Ordinary
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveTensorSupport

/-! # Support of the primitive tensor in both cases of the row argument -/

public section

namespace PartitionParityEtaPowers.Rows

/-- The two row-admissible cases have nonzero primitive tensors with unit support
in the same two grades (`sec:seed`). -/
@[blueprint "lem_rows_primitive_grades"]
theorem graded_primitive (D : LocalData) (K : ℝ) (hD : D.RowAdmissible K) :
    heckeTensorCoeff D.F D.S ≠ 0 ∧ ∀ p ∈ (heckeTensorCoeff D.F D.S).support,
      p.1.Coprime 6 ∧ p.2.Coprime 6 ∧ p.1 ≡ D.g [MOD 24] ∧ p.2 ≡ D.g [MOD 24] := by
  rcases hD with hr | ho
  · obtain ⟨hsupp, _, _, hne⟩ := primitiveTensor_support_lexMax D hr.1
    refine ⟨hne, fun p hp ↦ ?_⟩
    obtain ⟨_, _, _, _, h₁, h₂⟩ := hsupp p hp
    have hu {n : ℕ} (h : n ≡ D.g [MOD 24]) : n.Coprime 6 :=
      ((h.of_dvd (by decide : 6 ∣ 24)).gcd_eq).trans D.unit_grade
    exact ⟨hu h₁, hu h₂, h₁, h₂⟩
  · rw [ho.1, ho.2.1, ordinary_normalization.1]
    refine ⟨by simp, fun p hp ↦ ?_⟩
    obtain rfl : p = (1, 1) := (Finsupp.mem_support_single ..).mp hp |>.1
    have hgrade := (D.valid 1 (by simp [ho.2.1])).2
    exact ⟨by decide, by decide, hgrade, hgrade⟩

end PartitionParityEtaPowers.Rows
