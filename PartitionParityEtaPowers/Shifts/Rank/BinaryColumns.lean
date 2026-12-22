/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-! # Detecting independent columns over the binary field -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Shifts

/-- If every nonempty subset of the selected binary columns has nonzero sum,
the rank of the matrix is at least the number of selected columns (`lem:rank`). -/
@[blueprint "lem_rank_binary_columns"]
theorem rank_binary_columns {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : Matrix ι κ (ZMod 2)) (S : Finset κ)
    (hS : ∀ I : Finset κ, I ⊆ S → I.Nonempty → ∑ j ∈ I, A.col j ≠ 0) :
    S.card ≤ A.rank := by
  classical
  have hind : LinearIndepOn (ZMod 2) A.col (S : Set κ) := by
    apply linearIndepOn_finset_iff.mpr
    intro c hc j hj
    by_contra hj0
    let I := S.filter fun k ↦ c k ≠ 0
    have hsum : ∑ k ∈ I, A.col k = ∑ k ∈ S, c k • A.col k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : c k = 0
      · simp [hk]
      · have hk1 : c k = 1 := Fin.eq_one_of_ne_zero (c k) hk
        simp [hk1]
    exact hS I (Finset.filter_subset _ _) ⟨j, Finset.mem_filter.mpr ⟨hj, hj0⟩⟩
      (hsum.trans hc)
  let v : S → ι → ZMod 2 := fun j ↦ A.col j
  have hspan : Submodule.span (ZMod 2) (Set.range v) ≤
      Submodule.span (ZMod 2) (Set.range A.col) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨j.1, rfl⟩
  let : FiniteDimensional (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.col)) :=
    FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range A.col)
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) :=
      (finrank_span_eq_card (show LinearIndependent (ZMod 2) v from hind)).symm
    _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.col)) :=
      Submodule.finrank_mono hspan
    _ = A.rank := (Matrix.rank_eq_finrank_span_cols A).symm

end PartitionParityEtaPowers.Shifts
