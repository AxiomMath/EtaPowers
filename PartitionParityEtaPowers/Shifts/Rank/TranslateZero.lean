/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PartitionParityEtaPowers.Inputs.Modular
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.Basic

/-! # Changing the variable for a translate at zero -/

public section

open scoped MatrixGroups UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open CongruenceSubgroup UpperHalfPlane

/-- For a function fixed by `Γ₀(N)` and the Fricke involution, the translate by
`j/m = a/v` at the cusp zero is an affine pullback with scale `1/(N v²)`.
Used in `eq:rankwitness`. -/
@[blueprint "lem_rank_translate_zero"]
theorem rank_translate_zero (N m : ℕ) (hN : 0 < N) (hm : 0 < m) (hNm : N.Coprime m)
    (f : ℍ → ℂ) (hf : Inputs.IsWeightZeroInvariant (Gamma0 N) f)
    (hFricke : Inputs.frickePullback N f = f)
    (j a v : ℤ) (_hj : 0 ≤ j) (_hjm : j < (m : ℤ)) (hv : 0 < v) (hav : a.gcd v = 1)
    (hEq : (j : ℚ) / (m : ℚ) = (a : ℚ) / (v : ℚ)) :
    ∃ b' : ℤ, ∀ z : ℍ,
      f (UpperHalfPlane.ofComplex ((j : ℂ) / (m : ℂ) - 1 / (z : ℂ))) =
        f (UpperHalfPlane.ofComplex
          (((z : ℂ) + (N : ℂ) * (b' : ℂ) * (v : ℂ)) / ((N : ℂ) * (v : ℂ) ^ 2))) := by
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv.ne'
  have hcross : j * v = a * (m : ℤ) := by
    exact_mod_cast (div_eq_div_iff hmq hvq).mp hEq
  have hva : IsCoprime v a := (Int.isCoprime_iff_gcd_eq_one.mpr hav).symm
  have hvm : v ∣ (m : ℤ) := hva.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left v j)
  have hvN : IsCoprime v (N : ℤ) := hNm.isCoprime.symm.of_isCoprime_of_dvd_left hvm
  obtain ⟨A, B, hAB⟩ := hvN.mul_right hva
  let b' : ℤ := -B
  let c : ℤ := (N : ℤ) * b'
  have hdet : A * v - c * a = 1 := by
    dsimp only [c, b']
    linear_combination hAB
  -- Use the inverse of the determinant-one matrix with columns `(A, c)` and `(a, v)`.
  let γ : SL(2, ℤ) := ⟨!![v, -a; -c, A], by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet⟩
  have hγ : γ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change ((-c : ℤ) : ZMod N) = 0
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨-b', ?_⟩
    dsimp only [c]
    ring
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hvC : (v : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hv.ne'
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have heq : (j : ℂ) / (m : ℂ) = (a : ℂ) / (v : ℂ) :=
    (div_eq_div_iff hmC hvC).mpr (by exact_mod_cast hcross)
  refine ⟨b', fun z ↦ ?_⟩
  rw [heq]
  let w := ofComplex ((a : ℂ) / (v : ℂ) - 1 / (z : ℂ))
  have hw : (w : ℂ) = (a : ℂ) / (v : ℂ) - 1 / (z : ℂ) := by
    have hp : 0 < ((a : ℂ) / (v : ℂ) - 1 / (z : ℂ)).im := by
      simpa only [sub_eq_add_neg, Complex.add_im, Complex.div_intCast_im, Complex.intCast_im,
        zero_div, zero_add, one_div, inv_neg] using z.im_inv_neg_coe_pos
    exact congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hp)
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  let x := (z : ℂ) + (c : ℂ) * (v : ℂ)
  have hx : x ≠ 0 := by
    have hp : 0 < x.im := by
      simpa only [x, Complex.add_im, Complex.mul_im, Complex.intCast_im, mul_zero, zero_mul,
        add_zero] using z.coe_im_pos
    intro h
    exact hp.ne' (by rw [h, Complex.zero_im])
  have hdetC : (A : ℂ) * (v : ℂ) - (c : ℂ) * (a : ℂ) = 1 := by exact_mod_cast hdet
  have hnum : (v : ℂ) * (w : ℂ) - (a : ℂ) = -(v : ℂ) / (z : ℂ) := by
    rw [hw]
    field_simp [hz, hvC]
    ring
  have hden : -(c : ℂ) * (w : ℂ) + (A : ℂ) = x / ((v : ℂ) * (z : ℂ)) := by
    have hA : (A : ℂ) = (1 + (c : ℂ) * (a : ℂ)) / (v : ℂ) :=
      (eq_div_iff hvC).mpr (by linear_combination hdetC)
    rw [hw, hA]
    dsimp only [x]
    field_simp [hz, hvC]
    ring
  have haction : (↑(γ • w) : ℂ) = -(v : ℂ) ^ 2 / x := by
    have hformula : (↑(γ • w) : ℂ) =
        ((v : ℂ) * (w : ℂ) - (a : ℂ)) / (-(c : ℂ) * (w : ℂ) + (A : ℂ)) := by
      rw [coe_specialLinearGroup_apply]
      simp [γ, sub_eq_add_neg]
    rw [hformula, hnum, hden]
    field_simp [hx, hvC, hz]
  calc
    f w = f (γ • w) := (hf γ hγ w).symm
    _ = f (ofComplex (-1 / ((N : ℂ) * (↑(γ • w) : ℂ)))) := (congrFun hFricke (γ • w)).symm
    _ = f (ofComplex (x / ((N : ℂ) * (v : ℂ) ^ 2))) := by
      rw [haction]
      congr 2
      field_simp [hNC, hvC, hx]
    _ = _ := by simp only [x, c, Int.cast_mul, Int.cast_natCast]

end PartitionParityEtaPowers.Shifts
