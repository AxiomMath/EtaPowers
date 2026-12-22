/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import PartitionParityEtaPowers.Eta

/-! # Exact multiplicities for independent finite samples -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Trace

/-- Pair multiplicities in a product sample are the products of the marginal multiplicities.
These counts apply to the independent evaluations in `cor:cosetlaw`. -/
@[blueprint "lem_trace_exact_pair_multiplicities"]
theorem exactPair_multiplicities {α β Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (S : Finset α) (T : Finset β) (f : α → Ω) (g : β → Λ)
    (E : Finset (Ω × Λ)) (Φ : Ω × Λ → ℝ) : by
    classical
    let c := fun u ↦ (S.filter fun s ↦ f s = u).card
    let d := fun v ↦ (T.filter fun t ↦ g t = v).card
    exact ((S ×ˢ T).filter (fun p ↦ (f p.1, g p.2) ∈ E)).card =
        ∑ v ∈ E, c v.1 * d v.2 ∧
      (∑ p ∈ S ×ˢ T, Φ (f p.1, g p.2)) = ∑ v : Ω × Λ, c v.1 * d v.2 * Φ v ∧
      (∀ u : Ω, ∀ v : Λ,
        etaSampleProb (S ×ˢ T) (fun p ↦ f p.1 = u ∧ g p.2 = v) =
          etaSampleProb S (fun s ↦ f s = u) * etaSampleProb T (fun t ↦ g t = v)) := by
  classical
  dsimp only
  let π : α × β → Ω × Λ := fun p ↦ (f p.1, g p.2)
  have hfiber (v : Ω × Λ) : ((S ×ˢ T).filter fun p ↦ π p = v).card =
      (S.filter fun s ↦ f s = v.1).card * (T.filter fun t ↦ g t = v.2).card := by
    simp only [π, Prod.ext_iff]
    rw [Finset.filter_product (fun s ↦ f s = v.1) (fun t ↦ g t = v.2), Finset.card_product]
  constructor
  · exact (Finset.sum_card_fiberwise_eq_card_filter (S ×ˢ T) E π).symm.trans
      (Finset.sum_congr rfl fun v _ ↦ hfiber v)
  constructor
  · have h := (Finset.sum_fiberwise' (S ×ˢ T) π Φ).symm
    simp only [Finset.sum_const, nsmul_eq_mul, hfiber, Nat.cast_mul] at h
    exact h
  · intro u v
    simp only [etaSampleProb,
      Finset.card_product, Nat.cast_mul]
    rw [← mul_div_mul_comm]
    congr 1
    rw [← Nat.cast_mul, ← Finset.card_product]
    congr 2
    ext p
    simp [and_and_and_comm]

end PartitionParityEtaPowers.Trace
