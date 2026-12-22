/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PartitionParityEtaPowers.Inputs.Modular

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Shifts.Rank.Triangularize

/-! # Growth under rational pullback -/

public section

open scoped MatrixGroups UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open Function.Periodic (qParam qParam_ne_zero norm_qParam norm_qParam_lt_one)
open Matrix (GeneralLinearGroup SpecialLinearGroup)

/-- Pullback by an integral fractional-linear matrix of positive determinant
increases the bound on the growth exponent by at most its determinant. Used in `lem:rank`. -/
@[blueprint "lem_rank_rational_pullback_growth"]
theorem rank_rational_pullback_growth (f : ℍ → ℂ)
    (hf : Inputs.IsWeightZeroInvariant (⊤ : Subgroup SL(2, ℤ)) f)
    (C Y ν : ℝ) (hC : 0 < C) (hY : 0 < Y) (hν : 0 ≤ ν)
    (hGrowth : ∀ z : ℍ, Y ≤ z.im →
      ‖f z‖ ≤ C * Real.rpow ‖Function.Periodic.qParam 1 (z : ℂ)‖ (-ν))
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB : 0 < B.det) :
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (B.map fun x ↦ (x : ℝ))
      (by rw [← Int.cast_det]; exact Int.cast_ne_zero.mpr (ne_of_gt hB))
    ∃ Y_B : ℝ, 0 < Y_B ∧ ∀ z : ℍ, Y_B ≤ z.im →
      ‖f (g • z)‖ ≤ C * Real.rpow ‖Function.Periodic.qParam 1 (z : ℂ)‖ (-ν * (B.det : ℝ)) := by
  intro g
  obtain ⟨V, a, b, d, ha, hd, htri, hratio⟩ := rank_triangularize B hB
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let r : ℝ := (a : ℝ) / (d : ℝ)
  have hr : 0 < r := div_pos ha' hd'
  let A : GL (Fin 2) ℝ := SpecialLinearGroup.mapGL ℝ V * g
  have hmat : (A : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := by
    change (SpecialLinearGroup.mapGL ℝ V * g).val = _
    rw [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix]
    change V.val.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = _
    rw [← Matrix.map_mul, htri]
  have hdet : A.det.val = (a : ℝ) * (d : ℝ) := by
    rw [GeneralLinearGroup.val_det_apply, hmat]
    change ((!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℤ).map fun x ↦ (x : ℝ)).det = _
    rw [← Int.cast_det, Matrix.det_fin_two_of]
    simp
  have hden (z : ℍ) : UpperHalfPlane.denom A z = ((d : ℝ) : ℂ) := by
    change ((A.val 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.val 1 1 : ℝ) : ℂ) = _
    rw [hmat]
    simp [Matrix.map_apply]
  -- For the triangular matrix the denominator is constant, so height scales by `a / d`.
  have him (z : ℍ) : (A • z).im = r * z.im := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hdet, abs_of_pos (mul_pos ha' hd'),
      hden, Complex.normSq_ofReal]
    dsimp only [r]
    field_simp [hd'.ne']
  refine ⟨Y / r, div_pos hY hr, fun z hz ↦ ?_⟩
  have hfA : f (A • z) = f (g • z) := by
    change f ((SpecialLinearGroup.mapGL ℝ V * g) • z) = _
    rw [mul_smul]
    exact hf V (by simp) (g • z)
  have hzA : Y ≤ (A • z).im := by
    rw [him, mul_comm r]
    exact (div_le_iff₀ hr).mp hz
  have hq : ‖qParam 1 ((A • z : ℍ) : ℂ)‖ = Real.rpow ‖qParam 1 (z : ℂ)‖ r := by
    simp only [norm_qParam, div_one]
    change Real.exp (-2 * Real.pi * (A • z).im) = Real.exp (-2 * Real.pi * z.im) ^ r
    rw [him, ← Real.exp_mul]
    congr 1
    ring
  rw [← hfA]
  calc
    _ ≤ C * Real.rpow ‖qParam 1 ((A • z : ℍ) : ℂ)‖ (-ν) := hGrowth (A • z) hzA
    _ = C * Real.rpow ‖qParam 1 (z : ℂ)‖ (-ν * r) := by
      simp only [hq, Real.rpow_eq_pow]
      rw [← Real.rpow_mul (norm_nonneg _), mul_comm r (-ν)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (qParam_ne_zero _))
        (norm_qParam_lt_one one_pos z.im_pos).le
        (mul_le_mul_of_nonpos_left hratio (neg_nonpos.mpr hν))

end PartitionParityEtaPowers.Shifts
