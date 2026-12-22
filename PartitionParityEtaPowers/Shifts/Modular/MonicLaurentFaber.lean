/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.LaurentSeries
public import PartitionParityEtaPowers.Shifts.Modular.IntegralFaberPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Init
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Uniqueness of Faber normalization -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Shifts

open Polynomial

/-- A power of a series with bottom term `q⁻¹` has bottom term `q⁻ᵐ`. Used in `lem:coeff`. -/
private theorem simplePole_pow_coeff {R : Type*} [CommRing R] [Nontrivial R]
    (B : LaurentSeries R) (hPole : B.coeff (-1) = 1)
    (hLower : ∀ t : ℤ, t < -1 → B.coeff t = 0) (m : ℕ) :
    (B ^ m).coeff (-(m : ℤ)) = 1 ∧ ∀ t : ℤ, t < -(m : ℤ) → (B ^ m).coeff t = 0 := by
  have hB : B.coeff (-1) ≠ 0 := hPole ▸ one_ne_zero
  have hne : B ≠ 0 := by
    rintro rfl
    exact hB rfl
  have ho : B.order = -1 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hB)
    ((HahnSeries.le_order_iff_forall hne).2 hLower)
  have hl : B.leadingCoeff = 1 := by rwa [HahnSeries.leadingCoeff_eq, ho]
  have hpow (n : ℕ) : (B ^ n).order = -(n : ℤ) ∧ (B ^ n).leadingCoeff = 1 := by
    induction n with
    | zero =>
      simp only [pow_zero, Int.natCast_zero, neg_zero, HahnSeries.leadingCoeff_one, and_true]
      simp
    | succ n ih =>
      have hprod : (B ^ n).leadingCoeff * B.leadingCoeff ≠ 0 := by
        rw [ih.2, hl, mul_one]
        exact one_ne_zero
      rw [pow_succ]
      refine ⟨?_, ?_⟩
      · rw [HahnSeries.order_mul_of_ne_zero hprod, ih.1, ho]
        omega
      · rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_mul_of_ne_zero hprod,
          HahnSeries.coeff_mul_order_add_order, ih.2, hl, mul_one]
  refine ⟨?_, fun t ht ↦ HahnSeries.coeff_eq_zero_of_lt_order ((hpow m).1.symm ▸ ht)⟩
  rw [← (hpow m).1, ← HahnSeries.leadingCoeff_eq]
  exact (hpow m).2

/-- Multiplication by a constant Laurent series scales each coefficient. Used in `lem:coeff`. -/
private theorem coeff_algebraMap_mul {R : Type*} [CommRing R]
    (a : R) (S : LaurentSeries R) (t : ℤ) :
    ((algebraMap R (LaurentSeries R)) a * S).coeff t = a * S.coeff t := by
  change (((PowerSeries.C a : PowerSeries R) : LaurentSeries R) * S).coeff t = _
  rw [PowerSeries.coe_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

/-- For a Laurent series with bottom term `q⁻¹`, the recursion gives the unique polynomial
whose evaluated nonpositive part is `q⁻ᵐ` (`lem:coeff`). -/
@[blueprint "lem_monic_laurent_faber"]
theorem monicLaurentFaber {R : Type*} [CommRing R] [Nontrivial R]
    (B : LaurentSeries R) (hPole : B.coeff (-1) = 1)
    (hLower : ∀ t : ℤ, t < -1 → B.coeff t = 0) (m : ℕ) :
    let F := integralFaberPolynomial B m
    let Normalized := fun J : Polynomial R ↦ ∀ t : ℤ, t ≤ 0 →
      (J.eval₂ (algebraMap R (LaurentSeries R)) B).coeff t = if t = -(m : ℤ) then 1 else 0
    F.IsMonicOfDegree m ∧ Normalized F ∧ ∀ J : Polynomial R, Normalized J → J = F := by
  dsimp only
  have hpow := simplePole_pow_coeff B hPole hLower
  have hF (k : ℕ) : (integralFaberPolynomial B k).IsMonicOfDegree k ∧
      ∀ t : ℤ, t ≤ 0 → ((integralFaberPolynomial B k).eval₂
        (algebraMap R (LaurentSeries R)) B).coeff t = if t = -(k : ℤ) then 1 else 0 := by
    induction k using Nat.case_strong_induction_on with
    | zero =>
      rw [integralFaberPolynomial]
      refine ⟨?_, fun t _ ↦ ?_⟩
      · simpa only [pow_zero] using (isMonicOfDegree_X_pow (R := R) 0)
      · by_cases h : t = 0 <;> simp [HahnSeries.coeff_one, h]
    | succ n ih =>
      rw [integralFaberPolynomial]
      refine ⟨?_, ?_⟩
      · apply (isMonicOfDegree_X_pow (R := R) (n + 1)).sub
        apply Nat.lt_succ_of_le
        refine natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [(ih j.val (Nat.le_of_lt_succ j.isLt)).1.natDegree_eq]
        exact Nat.le_of_lt_succ j.isLt
      · intro t ht
        have hcoeff (j : Fin (n + 1)) := (ih j.val (Nat.le_of_lt_succ j.isLt)).2 t ht
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_finsetSum, HahnSeries.coeff_sub,
          HahnSeries.coeff_sum]
        simp only [eval₂_mul, eval₂_C, coeff_algebraMap_mul, hcoeff]
        by_cases ht' : t ≤ -((n + 1 : ℕ) : ℤ)
        · have hzero : (∑ j : Fin (n + 1), (B ^ (n + 1)).coeff (-(j.val : ℤ)) *
              (if t = -(j.val : ℤ) then 1 else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            have hj : t ≠ -(j.val : ℤ) := by have := j.isLt; omega
            rw [ite_eq_right hj, mul_zero]
          rw [hzero, sub_zero]
          split_ifs with he
          · rw [he]
            exact (hpow (n + 1)).1
          · exact (hpow (n + 1)).2 t (lt_of_le_of_ne ht' he)
        · let j : Fin (n + 1) := ⟨(-t).toNat, by omega⟩
          have hj : t = -(j.val : ℤ) := by dsimp [j]; omega
          rw [Fintype.sum_eq_single j, ite_eq_left hj, mul_one, ← hj, sub_self,
            ite_eq_right (by omega)]
          intro i hi
          have hij : t ≠ -(i.val : ℤ) := by
            intro he
            apply hi
            apply Fin.ext
            omega
          rw [ite_eq_right hij, mul_zero]
  refine ⟨(hF m).1, (hF m).2, ?_⟩
  intro J hJ
  let P := J - integralFaberPolynomial B m
  have hzero (t : ℤ) (ht : t ≤ 0) :
      (P.eval₂ (algebraMap R (LaurentSeries R)) B).coeff t = 0 := by
    dsimp only [P]
    rw [eval₂_sub, HahnSeries.coeff_sub, hJ t ht, (hF m).2 t ht, sub_self]
  apply sub_eq_zero.mp
  change P = 0
  by_contra hP
  have htop : (P.eval₂ (algebraMap R (LaurentSeries R)) B).coeff (-(P.natDegree : ℤ)) =
      P.leadingCoeff := by
    rw [eval₂_eq_sum_range, HahnSeries.coeff_sum, Finset.sum_range_succ]
    simp only [coeff_algebraMap_mul, (hpow P.natDegree).1, mul_one, coeff_natDegree]
    have hzero' : (∑ i ∈ Finset.range P.natDegree,
        P.coeff i * (B ^ i).coeff (-(P.natDegree : ℤ))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [(hpow i).2 _ (by omega), mul_zero]
    rw [hzero', zero_add]
  exact leadingCoeff_ne_zero.mpr hP (htop.symm.trans (hzero _ (by omega)))

end PartitionParityEtaPowers.Shifts
