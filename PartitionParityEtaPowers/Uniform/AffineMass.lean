/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Heavy points span a binary affine space -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers

/-- The finite-dimensional mass lemma behind `cor:patterns`, including dimension zero. -/
@[blueprint "lem_uniform_affine_mass"]
theorem exists_affineIndependent_of_fiberMass {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (H : ℝ) (htot : H ≤ ∑ v, w v)
    (hfiber : ∀ ℓ : Module.Dual (ZMod 2) V, ℓ ≠ 0 → ∀ i, H ≤ ∑ v with ℓ v = i, w v) :
    ∃ v : Fin (Module.finrank (ZMod 2) V + 1) → V, AffineIndependent (ZMod 2) v ∧
      ∀ i, H / Fintype.card V ≤ w (v i) := by
  classical
  let S : Set V := {v | H / Fintype.card V ≤ w v}
  have hlight (s : Finset V) (hs : s.Nonempty)
      (hlt : ∀ v ∈ s, w v < H / Fintype.card V) : ∑ v ∈ s, w v < H := by
    obtain ⟨u, hu⟩ := hs
    have hpos : 0 < H / (Fintype.card V : ℝ) := (hw u).trans_lt (hlt u hu)
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc
      ∑ v ∈ s, w v < ∑ _v ∈ s, H / (Fintype.card V : ℝ) :=
        Finset.sum_lt_sum_of_nonempty ⟨u, hu⟩ hlt
      _ = (s.card : ℝ) * (H / Fintype.card V) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * (H / Fintype.card V) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.card_le_univ) hpos.le
      _ = H := by rw [mul_comm, div_mul_cancel₀ H hcard]
  -- The total mass provides a heavy point even when there are no nonzero functionals.
  have hS : S.Nonempty := by
    by_contra hs
    exact (hlight Finset.univ Finset.univ_nonempty
      (fun v _ => lt_of_not_ge fun hv => hs ⟨v, hv⟩)).not_ge htot
  have hspan : affineSpan (ZMod 2) S = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty (ZMod 2) V V hS]
    by_contra hproper
    obtain ⟨v₀, hv₀⟩ := hS
    obtain ⟨ℓ, hℓ, hker⟩ :=
      (vectorSpan (ZMod 2) S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hproper)
    have hconst (v : V) (hv : v ∈ S) : ℓ v = ℓ v₀ := by
      have hmem : v - v₀ ∈ vectorSpan (ZMod 2) S := vsub_mem_vectorSpan (ZMod 2) hv hv₀
      exact sub_eq_zero.mp (by simpa only [map_sub] using LinearMap.mem_ker.mp (hker hmem))
    obtain ⟨i, hi⟩ := exists_ne (ℓ v₀)
    obtain ⟨u, hu⟩ := LinearMap.surjective hℓ i
    have hne : (Finset.univ.filter fun v => ℓ v = i).Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    refine (hlight _ hne (fun v hv => lt_of_not_ge ?_)).not_ge (hfiber ℓ hℓ i)
    intro hv'
    exact hi ((Finset.mem_filter.mp hv).2.symm.trans (hconst v hv'))
  obtain ⟨T, hTS, b, hb⟩ := AffineBasis.exists_affine_subbasis hspan
  let := Fintype.ofFinite T
  let e := (Fintype.equivFinOfCardEq b.card_eq_finrank_add_one).symm
  refine ⟨b ∘ e, (affineIndependent_equiv (k := ZMod 2) e).2 b.ind, ?_⟩
  intro i
  change b (e i) ∈ S
  rw [hb]
  exact hTS (e i).property

end PartitionParityEtaPowers
