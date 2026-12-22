/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Prod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import PartitionParityEtaPowers.Trace.Core.EtaSupport

/-! # Binary indexing of the Monsky monomials -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped BigOperators

private lemma spread_eq_sum (r : ℕ) :
    etaBitSpread r = ∑ i ∈ r.bitIndices.toFinset, 4 ^ i :=
  (List.sum_toFinset _ Nat.bitIndices_nodup).symm

/-- Interleave the bits of two indices by using even positions for the first and odd positions
for the second. The inverse separates positions by parity. Used in `lem:kerthirteen`. -/
private noncomputable def interleave : (ℕ × ℕ) ≃ ℕ :=
  (Finset.equivBitIndices.prodCongr Finset.equivBitIndices).trans <|
    Finset.sumEquiv.toEquiv.symm.trans <|
      Equiv.natSumNatEquivNat.finsetCongr.trans Finset.equivBitIndices.symm

private lemma interleave_eq (rs : ℕ × ℕ) :
    interleave rs = etaBitSpread rs.1 + 2 * etaBitSpread rs.2 := by
  have heven (i : ℕ) : (2 : ℕ) ^ (2 * i) = 4 ^ i := pow_mul _ _ _
  have hodd (i : ℕ) : (2 : ℕ) ^ (2 * i + 1) = 2 * 4 ^ i := by
    rw [pow_succ', heven]
  simp only [interleave, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply',
    Finset.equivBitIndices_apply, ← OrderIso.toEquiv_symm, OrderIso.coe_toEquiv,
    Finset.sumEquiv_symm_apply,
    Equiv.finsetCongr_apply, Finset.equivBitIndices_symm_apply, Finset.sum_map, Finset.sum_disjSum,
    Equiv.toEmbedding_apply, Equiv.natSumNatEquivNat_apply, Sum.elim_inl, Sum.elim_inr,
    heven, hodd, spread_eq_sum, Finset.mul_sum]

private lemma sum_pow_mod (a : ℕ) (s : Finset ℕ) (ha : 1 < a) :
    (∑ i ∈ s, a ^ i) % a = if 0 ∈ s then 1 else 0 := by
  have h : (∑ i ∈ s, a ^ i) ≡ (if 0 ∈ s then a ^ 0 else 0) [MOD a] := by
    apply Nat.sum_modEq_ite
    intro i _ hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp [Nat.ModEq, pow_succ]
  by_cases h0 : 0 ∈ s <;> simpa [Nat.ModEq, h0, Nat.mod_eq_of_lt ha] using h

private lemma spread_mod (r : ℕ) : etaBitSpread r % 4 = r % 2 := by
  rw [spread_eq_sum, sum_pow_mod 4 _ (by decide)]
  simpa only [Finset.sum_toFinset_bitIndices_two_pow] using
    (sum_pow_mod 2 r.bitIndices.toFinset (by decide)).symm

private lemma bits_all_ones (b : ℕ) : (2 ^ b - 1).bitIndices.toFinset = Finset.range b := by
  have h : ∑ i ∈ Finset.range b, (2 : ℕ) ^ i = 2 ^ b - 1 := by
    simpa using Nat.geomSum_eq (m := 2) (by decide) b
  rw [← h, Finset.toFinset_bitIndices_sum_two_pow]

private lemma spread_ge (b r : ℕ) (hr : 2 ^ b ≤ r) : 4 ^ b ≤ etaBitSpread r := by
  obtain ⟨i, hi, hbi⟩ : ∃ i ∈ r.bitIndices.toFinset, b ≤ i := by
    by_contra! h
    have hlt := Nat.geomSum_lt (m := 2) (by decide) h
    rw [Finset.sum_toFinset_bitIndices_two_pow] at hlt
    exact (not_lt_of_ge hr) hlt
  rw [spread_eq_sum]
  exact (Nat.pow_le_pow_right (by decide) hbi).trans
    (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ (4 : ℕ) ^ i) hi)

/-- Binary interleaving gives the monomial basis, its grades, and the cutoff estimates
used in the proof of `lem:kerthirteen`. -/
@[blueprint "lem_trace_monsky_interleave"]
theorem etaMonskyMonomial_basis :
    (∃ B : Module.Basis (ℕ × ℕ) (ZMod 2) etaW5,
      ∀ rs : ℕ × ℕ, (B rs).val = etaMonskyMonomial rs.1 rs.2) ∧
    (∀ j : ℕ, j % 6 = 5 → ∃! rs : ℕ × ℕ,
      5 + 6 * etaBitSpread rs.1 + 12 * etaBitSpread rs.2 = j) ∧
    (∀ r s : ℕ, (5 + 6 * etaBitSpread r + 12 * etaBitSpread s) % 24 =
      5 + 6 * (r % 2) + 12 * (s % 2)) ∧
    (∀ b : ℕ, etaMonskyMonomial (2 ^ b - 1) 0 = etaSeries ^ (2 * 4 ^ b + 3)) ∧
    (∀ b r : ℕ, 2 ^ b ≤ r → 4 ^ b ≤ etaBitSpread r) := by
  have hexp (rs : ℕ × ℕ) :
      5 + 6 * etaBitSpread rs.1 + 12 * etaBitSpread rs.2 = 6 * interleave rs + 5 := by
    rw [interleave_eq]
    omega
  refine ⟨?_, ?_, ?_, ?_, spread_ge⟩
  · have hli : LinearIndependent (ZMod 2) (fun m : ℕ ↦ etaSeries ^ (6 * m + 5)) :=
      eta_support.2.1.comp _ (fun m n h ↦ by omega)
    let B : Module.Basis ℕ (ZMod 2) etaW5 := Module.Basis.span hli
    refine ⟨B.reindex interleave.symm, fun rs ↦ ?_⟩
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    change ((Module.Basis.span hli) (interleave rs) : EtaForm) = _
    rw [Module.Basis.coe_span_apply, etaMonskyMonomial, hexp rs]
  · intro j hj
    refine ⟨interleave.symm (j / 6), ?_, ?_⟩
    · simpa only [hexp, Equiv.apply_symm_apply] using (show 6 * (j / 6) + 5 = j by omega)
    · intro rs hrs
      have h : 6 * interleave rs + 5 = j := by simpa only [hexp] using hrs
      apply interleave.injective
      rw [Equiv.apply_symm_apply]
      omega
  · intro r s
    have hr := spread_mod r
    have hs := spread_mod s
    omega
  · intro b
    have h : (∑ i ∈ Finset.range b, (4 : ℕ) ^ i) * 3 + 1 = 4 ^ b :=
      geom_sum_mul_add (3 : ℕ) b
    rw [etaMonskyMonomial, show etaBitSpread 0 = 0 from rfl]
    congr 1
    rw [spread_eq_sum, bits_all_ones]
    omega

end PartitionParityEtaPowers.Trace
