/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import PartitionParityEtaPowers.Eta
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Inverse
import PartitionParityEtaPowers.Shifts.EtaProfile

/-! # The symmetric Faber kernel

The two-variable correction to the Laurent geometric kernel is an ordinary power series in
both variables. We build it in the iterated power series ring and use coefficient transposition.
-/

public section

namespace PartitionParityEtaPowers.Shifts.FaberKernel

open PowerSeries

noncomputable section

/-- Bivariate series with `q` as the inner variable and `x` as the outer variable.
Used in `eq:fabercoeff`. -/
abbrev Series := PowerSeries (PowerSeries (ZMod 2))

/-- The coefficient of `q^i x^j`. Used in `eq:fabercoeff`. -/
abbrev entry (i j : ℕ) (A : Series) : ZMod 2 := coeff i (coeff j A)

/-- The inner variable `q` in the iterated ring. Used in `eq:fabercoeff`. -/
@[expose] def innerX : Series := C X

/-- The eta series in the outer variable `x`. Used in `eq:fabercoeff`. -/
@[expose] def outerEta : Series := map C etaSeries

/-- The symmetric divided difference of the two eta series. Used in `eq:fabercoeff`. -/
def dividedDifference : Series := mk fun j ↦ mk fun i ↦ PowerSeries.coeff (i + j + 1) etaSeries

private def parityTail : Series := mk fun j ↦ mk fun i ↦
  if i % 2 = 0 ∧ j % 2 = 0 then PowerSeries.coeff (i + j + 3) etaSeries else 0

private theorem eta_even (n : ℕ) (hn : n % 2 = 0) : coeff n etaSeries = 0 := by
  by_contra h
  have hn24 : n % 24 = 1 := (etaCoeff_profile 1).2 n (by simpa [etaCoeff] using h) |>.2
  omega

private theorem eta_one : coeff 1 etaSeries = 1 := by
  simpa [etaCoeff] using (etaCoeff_profile 1).1

@[local simp] private theorem entry_add (i j : ℕ) (A B : Series) :
    entry i j (A + B) = entry i j A + entry i j B := by simp [entry]

@[local simp] private theorem entry_mk (i j : ℕ) (f : ℕ → ℕ → ZMod 2) :
    entry i j (mk fun b ↦ mk (f b)) = f j i := by simp [entry]

@[local simp] private theorem entry_C (i j : ℕ) (a : PowerSeries (ZMod 2)) :
    entry i j (C a) = if j = 0 then coeff i a else 0 := by
  by_cases h : j = 0 <;> simp [entry, PowerSeries.coeff_C, h]

@[local simp] private theorem entry_outerEta (i j : ℕ) :
    entry i j outerEta = if i = 0 then coeff j etaSeries else 0 := by
  simp [entry, outerEta, PowerSeries.coeff_C]

@[local simp] private theorem inner_zero (A : Series) (j : ℕ) :
    entry 0 j (innerX * A) = 0 := by
  simp [entry, innerX, PowerSeries.coeff_C_mul]

@[local simp] private theorem inner_succ (A : Series) (i j : ℕ) :
    entry (i + 1) j (innerX * A) = entry i j A := by
  simp [entry, innerX, PowerSeries.coeff_C_mul]

@[local simp] private theorem outer_zero (A : Series) (i : ℕ) :
    entry i 0 (X * A) = 0 := by simp [entry]

@[local simp] private theorem outer_succ (A : Series) (i j : ℕ) :
    entry i (j + 1) (X * A) = entry i j A := by simp [entry]

private theorem series_ext {A B : Series} (h : ∀ i j, entry i j A = entry i j B) : A = B :=
  PowerSeries.ext fun j ↦ PowerSeries.ext fun i ↦ h i j

/-- `(q + x) D = C(q) + C(x)`. Used in `eq:fabercoeff`. -/
theorem mul_dividedDifference : (innerX + X) * dividedDifference = C etaSeries + outerEta := by
  apply series_ext
  intro i j
  rw [add_mul]
  cases i <;> cases j <;>
    simp [dividedDifference, eta_even, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      CharTwo.add_self_eq_zero]

private theorem mul_parityTail_entry (i j : ℕ) :
    entry i j ((innerX + X) * parityTail) = coeff (i + j + 2) etaSeries := by
  rw [add_mul, entry_add]
  cases i with
  | zero =>
    cases j with
    | zero => simp [eta_even]
    | succ j =>
      simp only [inner_zero, outer_succ, zero_add, parityTail, entry_mk, Nat.reduceMod,
        true_and]
      split_ifs with hj
      · rfl
      · apply (eta_even _ (by omega)).symm
  | succ i =>
    cases j with
    | zero =>
      simp only [inner_succ, outer_zero, add_zero, parityTail, entry_mk, Nat.reduceMod,
        and_true]
      split_ifs with hi
      · rfl
      · apply (eta_even _ (by omega)).symm
    | succ j =>
      have hi' : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
      have hj' : (j + 1) % 2 = 0 ↔ ¬ j % 2 = 0 := by omega
      simp only [inner_succ, outer_succ, parityTail, entry_mk, hi', hj']
      by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;> simp only [hi, hj,
        not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false,
        add_zero, zero_add]
      · apply (eta_even _ (by omega)).symm
      · rw [show i + (j + 1) + 3 = i + 1 + (j + 1) + 2 by omega]
      · rw [show i + 1 + j + 3 = i + 1 + (j + 1) + 2 by omega]
      · apply (eta_even _ (by omega)).symm

private theorem eta_add_mul_dividedDifference :
    C etaSeries + innerX * dividedDifference = innerX * (X * ((innerX + X) * parityTail)) := by
  apply series_ext
  intro i j
  cases i <;> cases j <;>
    simp [dividedDifference, mul_parityTail_entry, eta_even, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, CharTwo.add_self_eq_zero]

private def transpose : Series →+* Series where
  toFun A := mk fun j ↦ mk fun i ↦ entry j i A
  map_zero' := series_ext fun i j ↦ by simp [entry]
  map_one' := series_ext fun i j ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [entry, PowerSeries.coeff_one, hi, hj]
  map_add' A B := series_ext fun i j ↦ by simp
  map_mul' A B := series_ext fun i j ↦ by
    simp only [entry, coeff_mk, PowerSeries.coeff_mul, map_sum]
    rw [Finset.sum_comm]

@[local simp] private theorem entry_transpose (i j : ℕ) (A : Series) :
    entry i j (transpose A) = entry j i A := by simp [transpose]

private theorem transpose_innerX : transpose innerX = X := by
  apply series_ext
  intro i j
  by_cases hi : i = 0 <;> by_cases hj : j = 1 <;>
    simp [innerX, PowerSeries.coeff_X, PowerSeries.coeff_one, hi, hj, entry]

private theorem transpose_outerX : transpose X = innerX := by
  apply series_ext
  intro i j
  rw [entry_transpose]
  simpa only [transpose_innerX] using entry_transpose j i innerX

private theorem transpose_D : transpose dividedDifference = dividedDifference := by
  apply series_ext
  intro i j
  simp [dividedDifference, Nat.add_comm j i]

private theorem transpose_E : transpose parityTail = parityTail := by
  apply series_ext
  intro i j
  simp [parityTail, Nat.add_comm j i, and_comm]

private theorem dividedDifference_unit : IsUnit dividedDifference := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have h : entry 0 0 dividedDifference = 1 := by simp [dividedDifference, eta_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
  change IsUnit (entry 0 0 dividedDifference)
  rw [h]
  exact isUnit_one

private def inverseD : Series := ↑(dividedDifference_unit.unit⁻¹)

private theorem mul_inverseD : dividedDifference * inverseD = 1 := by
  unfold inverseD
  calc
    dividedDifference * ↑(dividedDifference_unit.unit⁻¹) =
        ↑dividedDifference_unit.unit * ↑(dividedDifference_unit.unit⁻¹) := by
      rw [dividedDifference_unit.unit_spec]
    _ = 1 := Units.mul_inv _

private theorem transpose_inverseD : transpose inverseD = inverseD := by
  have h := congrArg transpose mul_inverseD
  rw [map_mul, map_one, transpose_D] at h
  calc
    transpose inverseD = (dividedDifference * inverseD) * transpose inverseD := by
      rw [mul_inverseD, one_mul]
    _ = (dividedDifference * transpose inverseD) * inverseD := by ac_rfl
    _ = inverseD := by rw [h, one_mul]

/-- The correction `R = q x E D⁻¹` to the Laurent geometric kernel. Used in `eq:fabercoeff`. -/
def correction : Series := innerX * (X * (parityTail * inverseD))

/-- `(C(q) + C(x)) R = C(q) + q D`. Used in `eq:fabercoeff`. -/
theorem mul_correction : (C etaSeries + outerEta) * correction =
    C etaSeries + innerX * dividedDifference := by
  rw [← mul_dividedDifference, eta_add_mul_dividedDifference, correction]
  calc
    ((innerX + X) * dividedDifference) * (innerX * (X * (parityTail * inverseD))) =
        (dividedDifference * inverseD) * (innerX * (X * ((innerX + X) * parityTail))) := by ac_rfl
    _ = _ := by rw [mul_inverseD, one_mul]

/-- The correction has no constant term in `q` for any `x`-degree. Used in `eq:fabercoeff`. -/
theorem entry_zero_correction (j : ℕ) : entry 0 j correction = 0 := inner_zero _ _

/-- The correction is symmetric under exchange of the variables. Used in `eq:fabercoeff`. -/
theorem entry_correction_symm (i j : ℕ) : entry i j correction = entry j i correction := by
  have h : transpose correction = correction := by
    unfold correction
    rw [map_mul, map_mul, map_mul, transpose_innerX, transpose_outerX, transpose_E,
      transpose_inverseD]
    ac_rfl
  rw [← entry_transpose i j, h]

end

end PartitionParityEtaPowers.Shifts.FaberKernel
