/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import PartitionParityEtaPowers.Exponents.SieveCandidates
public import PartitionParityEtaPowers.Exponents.SieveCandidatesOn
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import PartitionParityEtaPowers.Counts

/-! # Finite survivor parameters for the mean sieve -/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Finset

/-- The finite parameter set whose cardinality is the mean-sieve survivor count.
Used in `lem:mean-sieve`. -/
noncomputable def survivorParameters (Z θ U : ℝ) (B ℓ t : ℕ) : Finset ℕ := by
  classical
  exact (sieveCandidates (Real.sqrt (B * U))).filter fun u ↦
    MeanSieveColumn Z θ B ℓ (B * t + u ^ 2)

/-- Counting the finite survivor parameters gives the mean-sieve count.
Used in `lem:mean-sieve`. -/
theorem card_survivorParameters (Z θ U : ℝ) (B ℓ t : ℕ) :
    (survivorParameters Z θ U B ℓ t).card = meanSieveCount Z θ U B ℓ t := by
  classical
  rw [meanSieveCount, countUpTo, ← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext u
  let W := Real.sqrt ((B : ℝ) * U)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  change u ∈ ((sieveCandidates W).filter _) ↔ _
  simp only [sieveCandidates, mem_filter, mem_Icc, Nat.le_floor_iff (by positivity : 0 ≤ W / 2),
    Set.mem_ofPred_eq]
  constructor
  · tauto
  · intro h
    have hu : 0 < (u : ℝ) := (by linarith : 0 ≤ W / 3).trans_lt h.2.2.1
    have hn : 1 ≤ u := Nat.cast_pos.mp hu
    tauto

/-- The finite parameter set whose cardinality is the restricted mean-sieve survivor count.
Used in `lem:mean-sieve`. -/
noncomputable def survivorParametersOn (Z θ U : ℝ) (Jset : Finset ℕ) (M κ B ℓ t : ℕ) :
    Finset ℕ := by
  classical
  exact (sieveCandidatesOn (Real.sqrt ((B : ℝ) * U)) (6 * Jset.sup id * M) κ).filter fun u ↦
    MeanSieveColumnOn Z θ Jset B ℓ ((B * t + u ^ 2) / Jset.sup id)

/-- Counting the restricted survivor parameters gives the restricted mean-sieve count.
Used in `lem:mean-sieve`. -/
theorem card_survivorParametersOn (Z θ U : ℝ) (Jset : Finset ℕ) (M κ B ℓ t : ℕ) :
    (survivorParametersOn Z θ U Jset M κ B ℓ t).card
      = meanSieveCountOn Z θ U Jset M κ B ℓ t := by
  classical
  rw [meanSieveCountOn, countUpTo, ← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext u
  have hW : (0 : ℝ) ≤ Real.sqrt ((B : ℝ) * U) := Real.sqrt_nonneg _
  change u ∈ ((sieveCandidatesOn _ _ _).filter _) ↔ _
  simp only [mem_filter, mem_sieveCandidatesOn_iff hW, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hmod, hlo, hhi⟩, hcol⟩
    exact ⟨hhi.le, hmod, hlo, hhi, hcol⟩
  · rintro ⟨_, hmod, hlo, hhi, hcol⟩
    exact ⟨⟨hmod, hlo, hhi⟩, hcol⟩

end PartitionParityEtaPowers.Exponents
