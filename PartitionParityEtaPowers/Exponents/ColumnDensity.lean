/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Local proportion of removed residues for one column -/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

/-- Local proportion of removed residues for one column (`lem:mean-sieve`). -/
@[blueprint "def_column_density"]
noncomputable def columnDensity (B ℓ t : ℕ) (y : ℝ) (q : ℤ) : ℝ := by
  classical
  let p := q.toNat
  by_cases hp : 5 ≤ p ∧ p.Prime
  · letI : NeZero p := ⟨Nat.ne_zero_of_lt hp.1⟩
    exact if (p : ℝ) < y ∨ IsSquare ((B : ZMod p) * ℓ) then
      ((Finset.univ.filter fun u : ZMod p ↦ u ^ 2 = -(B * (t : ZMod p))).card : ℝ) / p
    else 0
  · exact 0

end PartitionParityEtaPowers.Exponents
