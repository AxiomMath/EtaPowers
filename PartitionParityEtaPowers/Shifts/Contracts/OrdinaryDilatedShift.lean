/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import PartitionParityEtaPowers.Shifts.Contracts.OrdinaryShift
import PartitionParityEtaPowers.Shifts.Faber.Dilate

/-! # The dilated ordinary shift identity -/

public section

namespace PartitionParityEtaPowers

/-- The ordinary dilation with a power of two, retaining the polar term
(`eq:basicdil`). The first row has undilated index `ℓ`. -/
@[blueprint "lem_ordinary_dilated_shift"]
theorem ordinaryDilatedShiftIdentity (ℓ s B : ℕ) (hℓ : 0 < ℓ) (hs : 0 < s)
    (hB : ∃ k : ℕ, B = 2 ^ k) :
    (∑ u ∈ dilatedShiftRoots B s 1, faberCoeff ℓ (((s - u ^ 2) / B : ℕ) : ℤ)) +
      (∑ v ∈ squareShiftRoots 1 (B * ℓ) 1, faberCoeff s ((B : ℤ) * ℓ - (v : ℤ) ^ 2)) =
        shiftPolar 1 s (B * ℓ) := by
  have hpos : 0 < B := by obtain ⟨k, rfl⟩ := hB; exact pow_pos (by decide) _
  have hfirst : (∑ u ∈ dilatedShiftRoots B s 1, faberCoeff ℓ (((s - u ^ 2) / B : ℕ) : ℤ)) =
      ∑ u ∈ squareShiftRoots 1 s 1, faberCoeff (B * ℓ) ((s : ℤ) - (u : ℤ) ^ 2) := by
    rw [dilatedShiftRoots, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    have hle : u ^ 2 ≤ s := Nat.le_of_lt (by simpa using (Finset.mem_filter.mp hu).2.2)
    rw [(Shifts.faberDilate ℓ B hℓ hB).2, ← Nat.cast_pow, ← Int.natCast_sub hle]
    simp only [Int.natCast_dvd_natCast, Int.natCast_ediv]
  rw [hfirst]
  have hOrd := ordinaryShiftIdentity (B * ℓ) s 1 (Nat.mul_pos hpos hℓ) hs ⟨0, rfl⟩
  have he : Finset.Ioo (0 : ℕ) 1 = ∅ := by decide
  simpa [shiftMatrix, he, shiftPolar, Nat.add_comm (B * ℓ) s] using hOrd

end PartitionParityEtaPowers
