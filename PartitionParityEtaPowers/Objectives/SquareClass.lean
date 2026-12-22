/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.ShiftObjects

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

/-!
# Square class

The statement of manuscript result `lem:squareclass`: if the multipliers of a comparison
have rational squares as quotients, every shift in `J_F` has the same squarefree part.
-/

public section

open Finset

namespace PartitionParityEtaPowers

/-- Every member of `shiftSet F S` is `b * h ^ 2` for some `b ∈ F` and some divisor `h`
of `M = ∏ S`. -/
theorem exists_eq_mul_sq_of_mem_shiftSet {F S : Finset ℕ} {j : ℕ} (hj : j ∈ shiftSet F S) :
    ∃ b ∈ F, ∃ h ∈ (S.prod id).divisors, j = b * h ^ 2 := by
  have hmem := Finset.mem_filter.mp hj |>.1
  simp only [Finset.mem_biUnion, Finset.mem_image] at hmem
  obtain ⟨h, hh, b, hb, rfl⟩ := hmem
  exact ⟨b, hb, h, hh, rfl⟩

/-- `lem:squareclass`: if the multipliers share a squarefree part, so do the shifts.
Multiplying by `h ^ 2` does not change a squarefree part, and the shift set consists of such
multiples of members of `F`. -/
@[blueprint "lem_squareclass_objective"]
theorem shiftSet_hasCommonSquarefreePart {F S : Finset ℕ}
    (hF : HasCommonSquarefreePart F) :
    HasCommonSquarefreePart (shiftSet F S) := by
  intro j hj k hk
  obtain ⟨m, hm, h, hhdiv, rfl⟩ := exists_eq_mul_sq_of_mem_shiftSet hj
  obtain ⟨n, hn, g, hgdiv, rfl⟩ := exists_eq_mul_sq_of_mem_shiftSet hk
  have hhpos : 0 < h := Nat.pos_of_mem_divisors hhdiv
  have hgpos : 0 < g := Nat.pos_of_mem_divisors hgdiv
  obtain ⟨a, b, ha, hb, hab⟩ := hF m hm n hn
  refine ⟨a * g, b * h, by positivity, by positivity, ?_⟩
  calc m * h ^ 2 * (a * g) ^ 2 = m * a ^ 2 * (h ^ 2 * g ^ 2) := by ring
    _ = n * b ^ 2 * (h ^ 2 * g ^ 2) := by rw [hab]
    _ = n * g ^ 2 * (b * h) ^ 2 := by ring

end PartitionParityEtaPowers
