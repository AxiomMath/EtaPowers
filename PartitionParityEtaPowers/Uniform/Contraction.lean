/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi

/-! # Matrix rank under independent linear sampling -/

public section

namespace PartitionParityEtaPowers

/-- The rank step of `th:comparison`: testing a finite-rank map on two independent lists. -/
@[blueprint "lem_uniform_contraction"]
theorem sampled_rank_le_finrank_range {K A B ι κ : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [Finite ι] [Fintype κ] (T : A →ₗ[K] B) [FiniteDimensional K T.range]
    (u : ι → A) (v : κ → Module.Dual K B) :
    (Matrix.of fun i j ↦ v j (T (u i))).rank ≤ Module.finrank K T.range := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let M : Matrix ι κ K := Matrix.of fun i j ↦ v j (T (u i))
  let sample : (ι → K) →ₗ[K] T.range :=
    Fintype.linearCombination K fun i ↦ T.rangeRestrict (u i)
  let test : T.range →ₗ[K] (κ → K) := LinearMap.pi fun j ↦ (v j).comp T.range.subtype
  have hfactor : M.transpose.mulVecLin = test.comp sample := by
    apply LinearMap.pi_ext
    intro i a
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, LinearMap.comp_apply, sample,
      Fintype.linearCombination_apply_single, LinearMap.map_smul]
    funext j
    change v j (T (u i)) * a = a * v j (T (u i))
    exact mul_comm _ _
  calc
    M.rank = M.transpose.rank := (Matrix.rank_transpose M).symm
    _ = Module.finrank K M.transpose.mulVecLin.range := by
      rw [Matrix.range_mulVecLin, Matrix.rank_eq_finrank_span_cols]
    _ = Module.finrank K (test.comp sample).range := by rw [hfactor]
    _ ≤ Module.finrank K test.range :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range sample test)
    _ ≤ Module.finrank K T.range := LinearMap.finrank_range_le test

end PartitionParityEtaPowers
