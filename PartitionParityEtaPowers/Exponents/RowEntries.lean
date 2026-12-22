/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.ShiftObjects

/-! # Ordinary entries of the specified residue and parity -/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

/-- Ordinary entries of the specified residue and parity (`lem:grid`). -/
@[blueprint "def_ordinary_row_entries"]
noncomputable def ordinaryRowEntries (ℓ : ℕ) (j : ZMod 2) (U : ℝ) : ℕ :=
  countUpTo (fun t ↦ 0 < t ∧ t ≡ 19 [MOD 24] ∧ faberCoeff ℓ t = j) U

end PartitionParityEtaPowers.Exponents
