/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PartitionParityEtaPowers.Inputs.Modular
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic

/-! # Level of a rational translate -/

public section

open scoped MatrixGroups UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane

/-- The real determinant-one matrix that translates by `r`. Used in `eq:rankwitness`. -/
private noncomputable def rankTranslationMatrix (r : ℝ) : SL(2, ℝ) :=
  ⟨!![1, r; 0, 1], by simp [Matrix.det_fin_two]⟩

private theorem rankTranslationMatrix_smul (r : ℝ) (z : ℍ) :
    rankTranslationMatrix r • z = ofComplex ((z : ℂ) + (r : ℂ)) := by
  apply UpperHalfPlane.ext
  have hz : 0 < ((z : ℂ) + (r : ℂ)).im := by simpa using z.im_pos
  rw [coe_specialLinearGroup_apply, ofComplex_apply_of_im_pos hz]
  change ((1 : ℂ) * z + r) / ((0 : ℂ) * z + 1) = (z : ℂ) + r
  simp

private theorem rank_map_real_smul (γ : SL(2, ℤ)) (z : ℍ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ • z = γ • z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  rfl

/-- Translation by `j/m` of a weight-zero `Γ₀(N)`-invariant function is
invariant under `Γ₁(N m²)`. Used in `eq:rankwitness`. -/
@[blueprint "lem_rank_translate_invariant"]
theorem rank_translate_invariant (N m : ℕ) (hN : 0 < N) (hm : 0 < m)
    (f : ℍ → ℂ) (hf : Inputs.IsWeightZeroInvariant (Gamma0 N) f) (j : ℤ) :
    Inputs.IsWeightZeroInvariant (Gamma1 (N * m ^ 2))
      (fun z ↦ f (UpperHalfPlane.ofComplex ((z : ℂ) + (j : ℂ) / (m : ℂ)))) := by
  intro γ hγ z
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem _ _).mp hγ
  let : NeZero (N * m ^ 2) := ⟨(Nat.mul_pos hN (pow_pos hm _)).ne'⟩
  have hcdiv : ((N * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_iff (N * m ^ 2) (γ 1 0) 0).mp hc
    exact ⟨k, by simpa using hk⟩
  have hdadiv : ((N * m ^ 2 : ℕ) : ℤ) ∣ γ 1 1 - γ 0 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, hd, ha, sub_self]
  obtain ⟨u, hu⟩ : (m : ℤ) ^ 2 ∣ γ 1 0 :=
    dvd_trans ⟨N, by push_cast; ring⟩ hcdiv
  obtain ⟨v, hv⟩ : (m : ℤ) ∣ γ 1 1 - γ 0 0 :=
    dvd_trans ⟨(N : ℤ) * m, by push_cast; ring⟩ hdadiv
  have huR : (γ 1 0 : ℝ) = (m : ℝ) ^ 2 * u := by exact_mod_cast hu
  have hvR : (γ 1 1 : ℝ) = (m : ℝ) * v + (γ 0 0 : ℝ) :=
    sub_eq_iff_eq_add.mp (by exact_mod_cast hv)
  let r : ℝ := (j : ℝ) / (m : ℝ)
  let U := rankTranslationMatrix r
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    !![γ 0 0 + m * u * j, γ 0 1 + v * j - u * j ^ 2;
       γ 1 0, γ 1 1 - m * u * j]
  let γR := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hconj : B.map (Int.castRingHom ℝ) = (↑(U * γR * U⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    dsimp only [γR]
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [B, U, rankTranslationMatrix, r, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
        Fin.sum_univ_two, Matrix.map_apply, huR, hvR] <;>
      field_simp [hmR] <;> ring
  have hBdet : B.det = 1 := by
    have h : ((B.det : ℤ) : ℝ) = 1 := by
      change (Int.castRingHom ℝ) B.det = 1
      rw [RingHom.map_det, show (Int.castRingHom ℝ).mapMatrix B = B.map (Int.castRingHom ℝ) by rfl,
        hconj]
      exact (U * γR * U⁻¹).property
    exact_mod_cast h
  let τ : SL(2, ℤ) := ⟨B, hBdet⟩
  have hτ : τ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change (γ 1 0 : ZMod N) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact dvd_trans ⟨(m : ℤ) ^ 2, by push_cast; rfl⟩ hcdiv
  have hτR : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) τ = U * γR * U⁻¹ := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    exact hconj
  have hU (w : ℍ) : U • w = ofComplex ((w : ℂ) + (j : ℂ) / (m : ℂ)) := by
    simpa only [U, r, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast] using
      rankTranslationMatrix_smul r w
  change f (ofComplex (((γ • z : ℍ) : ℂ) + (j : ℂ) / (m : ℂ))) =
    f (ofComplex ((z : ℂ) + (j : ℂ) / (m : ℂ)))
  rw [← hU, ← hU]
  have haction : τ • (U • z) = U • (γ • z) := by
    rw [← rank_map_real_smul τ, ← rank_map_real_smul γ z, hτR, mul_smul, inv_smul_smul, mul_smul]
  rw [← haction]
  exact hf τ hτ (U • z)

end PartitionParityEtaPowers.Shifts
