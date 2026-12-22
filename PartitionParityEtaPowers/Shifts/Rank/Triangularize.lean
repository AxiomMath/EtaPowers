/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic

/-! # Triangularizing an integral matrix of positive determinant -/

public section

open scoped MatrixGroups

namespace PartitionParityEtaPowers.Shifts

/-- A determinant-one integral row operation makes the matrix upper triangular
with positive diagonal entries whose ratio is at most the determinant. Used in `lem:rank`. -/
@[blueprint "lem_rank_triangularize"]
theorem rank_triangularize (B : Matrix (Fin 2) (Fin 2) ℤ) (hB : 0 < B.det) :
    ∃ (V : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧
      V.val * B = !![a, b; 0, d] ∧ (a : ℝ) / (d : ℝ) ≤ (B.det : ℝ) := by
  let x := B 0 0
  let y := B 1 0
  let g : ℤ := Int.gcd x y
  -- Use divisibility witnesses for the two exact quotients by the gcd.
  obtain ⟨x', hx⟩ : g ∣ x := Int.gcd_dvd_left x y
  obtain ⟨y', hy⟩ : g ∣ y := Int.gcd_dvd_right x y
  have hg : 0 < g := by
    have hnonneg : 0 ≤ g := Int.natCast_nonneg _
    by_contra! h
    have hg0 : g = 0 := le_antisymm h hnonneg
    have hx0 : B 0 0 = 0 := by change x = 0; simp [hx, hg0]
    have hy0 : B 1 0 = 0 := by change y = 0; simp [hy, hg0]
    rw [Matrix.det_fin_two, hx0, hy0, zero_mul, mul_zero, sub_self] at hB
    exact (lt_irrefl 0) hB
  let u := Int.gcdA x y
  let v := Int.gcdB x y
  have hbezout : u * x + v * y = g := by
    simpa only [u, v, g, mul_comm] using (Int.gcd_eq_gcd_ab x y).symm
  have hnormalized : u * x' + v * y' = 1 := by
    apply mul_left_cancel₀ hg.ne'
    calc
      g * (u * x' + v * y') = u * x + v * y := by rw [hx, hy]; ring
      _ = g * 1 := by rw [hbezout, mul_one]
  let V : SL(2, ℤ) := ⟨!![u, v; -y', x'], by
    rw [Matrix.det_fin_two_of]
    simpa only [mul_neg, sub_neg_eq_add] using hnormalized⟩
  have h00 : (V.val * B) 0 0 = g := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact hbezout
  have h10 : (V.val * B) 1 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change -y' * x + x' * y = 0
    rw [hx, hy]
    ring
  let b := (V.val * B) 0 1
  let d := (V.val * B) 1 1
  have htri : V.val * B = !![g, b; 0, d] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · rfl
    · exact h10
    · rfl
  have hgd : g * d = B.det := calc
    g * d = (!![g, b; 0, d] : Matrix (Fin 2) (Fin 2) ℤ).det := by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    _ = (V.val * B).det := congrArg Matrix.det htri.symm
    _ = B.det := by rw [Matrix.det_mul, V.prop, one_mul]
  have hd : 0 < d := pos_of_mul_pos_right (hgd.symm ▸ hB) hg.le
  refine ⟨V, g, b, d, hg, hd, htri, ?_⟩
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have hgdR : (g : ℝ) * (d : ℝ) = (B.det : ℝ) := by exact_mod_cast hgd
  have hBR : 0 ≤ (B.det : ℝ) := by exact_mod_cast hB.le
  calc
    (g : ℝ) / (d : ℝ) = (B.det : ℝ) / (d : ℝ) ^ 2 := by
      rw [← hgdR, pow_two, div_mul_eq_div_div, mul_div_cancel_right₀ _ hdR.ne']
    _ ≤ (B.det : ℝ) := div_le_self hBR (one_le_pow₀ hd1)

end PartitionParityEtaPowers.Shifts
