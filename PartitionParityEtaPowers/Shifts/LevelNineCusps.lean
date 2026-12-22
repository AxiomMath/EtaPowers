/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Inputs.Modular
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Four representatives for the cusps of level nine

The cusp-orbit classification at level nine reduces to the lower row of a matrix modulo nine.
We check this finite congruence and produce the element of `Γ₀(9)` taking a representative to
any specified cusp, in the action on `OnePoint ℝ` used by `Inputs.LevelNineCuspCover`.
-/

public section

namespace PartitionParityEtaPowers.Shifts

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup OnePoint
open scoped MatrixGroups

private def thirdRep : SL(2, ℤ) := ⟨!![1, 0; 3, 1], by decide⟩

private def twoThirdsRep : SL(2, ℤ) := ⟨!![2, 1; 3, 2], by decide⟩

private theorem lowerLeft_test (g R : SL(2, ℤ)) (k : ℤ)
    (h : (g 1 0 : ZMod 9) * (R 1 1 : ℤ) - ((g 1 1 : ℤ) + (g 1 0 : ZMod 9) * k) *
      (R 1 0 : ℤ) = 0) : g * T ^ k * R⁻¹ ∈ Gamma0 9 := by
  rw [Gamma0_mem]
  simp [coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, coe_T_zpow]
  linear_combination h

private theorem mapped_entry (R : SL(2, ℤ)) (i j : Fin 2) :
    ((mapGL ℝ R : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (R i j : ℤ) := rfl

private theorem representative_exists (g : SL(2, ℤ)) : ∃ (R : SL(2, ℤ)) (k : ℤ),
    (R = 1 ∨ R = S ∨ R = thirdRep ∨ R = twoThirdsRep) ∧ g * T ^ k * R⁻¹ ∈ Gamma0 9 := by
  have residues : ∀ c d : ZMod 9, c = 0 ∨ (∃ k : ZMod 9, d + c * k = 0) ∨
      c - 3 * d = 0 ∨ 2 * c - 3 * d = 0 := by decide
  rcases residues (g 1 0) (g 1 1) with h | ⟨k, hk⟩ | h | h
  · exact ⟨1, 0, Or.inl rfl, lowerLeft_test _ _ _ (by simpa using h)⟩
  · exact ⟨S, k.val, Or.inr (Or.inl rfl), lowerLeft_test _ _ _ (by simp [coe_S, hk])⟩
  · exact ⟨thirdRep, 0, Or.inr (Or.inr (Or.inl rfl)),
      lowerLeft_test _ _ _ (by simpa [thirdRep, mul_comm] using h)⟩
  · exact ⟨twoThirdsRep, 0, Or.inr (Or.inr (Or.inr rfl)),
      lowerLeft_test _ _ _ (by simpa [twoThirdsRep, mul_comm] using h)⟩

/-- For `lem:coeff`, the representatives at level nine cover every cusp of the congruence group. -/
@[blueprint "lem_level_nine_cusp_cover"]
theorem levelNineCuspCover : Inputs.LevelNineCuspCover := by
  intro c hc
  obtain ⟨g, rfl⟩ := isCusp_SL2Z_iff'.mp
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)
  obtain ⟨R, k, hR, hΓ⟩ := representative_exists g
  refine ⟨mapGL ℝ (g * T ^ k * R⁻¹), ⟨_, hΓ, rfl⟩, mapGL ℝ R • ∞, ?_, ?_⟩
  · rw [smul_infty_eq_ite, mapped_entry, mapped_entry]
    rcases hR with rfl | rfl | rfl | rfl <;> norm_num [thirdRep, twoThirdsRep, coe_S]
  · have hk : mapGL ℝ (T ^ k) • (∞ : OnePoint ℝ) = ∞ := by
      rw [smul_infty_eq_self_iff, mapped_entry]
      simp [coe_T_zpow]
    simp only [map_mul, mul_smul, map_inv, inv_smul_smul, hk]

end PartitionParityEtaPowers.Shifts
