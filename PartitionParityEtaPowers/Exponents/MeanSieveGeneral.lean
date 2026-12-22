/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# The restricted mean sieve contains the unrestricted one

The revised `lem:mean-sieve` is stated for restricted data.  This file checks that it
specializes to the previous statement: with `Jset = {1}`, `M = 1` and `κ = 1` the shift is
`J = 1`, the class modulo `6JM` is the class `1` modulo `6`, and the column `(Bt+u²)/J` is
`Bt+u²`.  The generalization is therefore faithful, and the previously verified case is the
one the unrestricted data use.
-/

public section

namespace PartitionParityEtaPowers

/-- The shift bound of the trivial shift set is `1`. -/
theorem sup_singleton_one : (({1} : Finset ℕ)).sup id = 1 := by simp

/-- For the trivial shift set the column condition is the previous one. -/
@[blueprint "lem_mean_sieve_column_trivial"]
theorem meanSieveColumnOn_singleton (Z θ : ℝ) (B ℓ d : ℕ) :
    MeanSieveColumnOn Z θ {1} B ℓ d ↔ MeanSieveColumn Z θ B ℓ d := by
  constructor
  · rintro ⟨hsmall, hcop⟩
    refine ⟨hsmall, fun v hv hv6 hvlt ↦ ?_⟩
    have := hcop 1 (Finset.mem_singleton_self 1) v hv hv6 (by simpa using hvlt)
    simpa using this
  · rintro ⟨hsmall, hcop⟩
    refine ⟨hsmall, fun j hj v hv hv6 hvlt ↦ ?_⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    have := hcop v hv hv6 (by simpa using hvlt)
    simpa using this

/-- The restricted survivor count specializes to the previous one. -/
@[blueprint "lem_mean_sieve_count_trivial"]
theorem meanSieveCountOn_singleton (Z θ U : ℝ) (B ℓ t : ℕ) :
    meanSieveCountOn Z θ U {1} 1 1 B ℓ t = meanSieveCount Z θ U B ℓ t := by
  unfold meanSieveCountOn meanSieveCount
  simp only [sup_singleton_one, Nat.div_one, meanSieveColumnOn_singleton, Nat.mul_one]

end PartitionParityEtaPowers
