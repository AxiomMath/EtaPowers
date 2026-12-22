/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Basic
public import PartitionParityEtaPowers.Shifts.Primitive.PrimeOperators

import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Boundary terms of the local exponent commutator -/

public section

namespace PartitionParityEtaPowers.Shifts

private theorem basis_neg (j : ℤ) (hj : j < 0) : E[j] = 0 := by
  simp [signedPrimeBasis, hj.not_ge]

private theorem basis_nat (j : ℕ) : E[(j : ℤ)] = Finsupp.single j 1 := by
  simp [signedPrimeBasis]

private theorem shift_on_basis (j : ℤ) (hj : 0 ≤ j) :
    primeExponentShift E[j] = E[j + 2] + E[j - 2] + (if j = 0 then E[0] else 0) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) := ⟨j.toNat, (Int.toNat_of_nonneg hj).symm⟩
  rw [basis_nat, primeExponentShift, Finsupp.linearCombination_single, one_smul]
  simp only [Int.natCast_eq_zero]

private theorem slice_on_basis (j : ℤ) (t l : ℕ) :
    primeExponentSlice t l E[j] =
      if (t : ℤ) ≤ j ∧ j % 2 = (t : ℤ) % 2 then E[j - t + l] else 0 := by
  by_cases hj : 0 ≤ j
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) :=
      ⟨j.toNat, (Int.toNat_of_nonneg hj).symm⟩
    rw [basis_nat, primeExponentSlice, Finsupp.linearCombination_single, one_smul]
    have hpar : (n : ℤ) % 2 = (t : ℤ) % 2 ↔ n ≡ t [MOD 2] := Int.natCast_modEq_iff
    have hle : (t : ℤ) ≤ (n : ℤ) ↔ t ≤ n := by omega
    simp only [hle, hpar]
  · rw [basis_neg j (by omega), map_zero, ite_eq_right (by omega)]

private theorem shift_slice_on_basis (j : ℤ) (t l : ℕ) :
    primeExponentShift (primeExponentSlice t l E[j]) =
      if (t : ℤ) ≤ j ∧ j % 2 = (t : ℤ) % 2 then
        E[j - t + l + 2] + E[j - t + l - 2] + (if j - t + l = 0 then E[0] else 0)
      else 0 := by
  rw [slice_on_basis]
  by_cases h : (t : ℤ) ≤ j ∧ j % 2 = (t : ℤ) % 2
  · simp only [h]
    exact shift_on_basis (j - t + l) (by have := h.1; omega)
  · simp only [h, ite_false, map_zero]

private theorem cancel_boundary (a b c d : ℕ →₀ ZMod 2) :
    (a + b + c) + (a + d) = d + b + c := by
  calc
    _ = (a + a) + (d + b + c) := by ac_rfl
    _ = _ := by rw [ZModModule.add_self, zero_add]

/-- The shift and slice cancel in the interior. The three boundary cases give
respectively the bottom of a nonzero slice, zero on the odd projection, and
an extra term at exponent zero for the even slice (`eq:primcoeff`). -/
@[blueprint "lem_primitive_prime_commutator"]
theorem primeExponent_commutator (i t l : ℕ) :
    let D := primeExponentSlice t l
    let lhs := (primeExponentShift.comp D + D.comp primeExponentShift) E[(i : ℤ)]
    (1 ≤ t → l = 0 →
      lhs = ((if i = t then (1 : ZMod 2) else 0) + (if i + 2 = t then 1 else 0)) • E[0]) ∧
    (t = 1 → l = 1 → lhs = 0) ∧
    (t = 0 → lhs = if i = 0 then
      E[(l : ℤ)] + E[(l : ℤ) - 2] + (if l = 0 then E[0] else 0) else 0) := by
  dsimp only
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  simp only [shift_slice_on_basis, shift_on_basis (i : ℤ) (Int.natCast_nonneg i)]
  simp only [map_add, apply_ite (⇑(primeExponentSlice t l)), slice_on_basis, map_zero]
  have hup : (i : ℤ) + 2 - (t : ℤ) + (l : ℤ) = (i : ℤ) - t + l + 2 := by omega
  have hdown : (i : ℤ) - 2 - (t : ℤ) + (l : ℤ) = (i : ℤ) - t + l - 2 := by omega
  simp only [hup, hdown]
  refine ⟨?_, ?_, ?_⟩
  · intro ht hl
    subst l
    simp only [Nat.cast_zero, add_zero]
    by_cases hpar : (i : ℤ) % 2 = (t : ℤ) % 2
    · rcases lt_trichotomy i t with hi | rfl | hi
      · by_cases hb : i + 2 = t
        · have hidx : (i : ℤ) - (t : ℤ) + 2 = 0 := by omega
          simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self, hidx, zero_add,
            add_zero, one_smul]
        · simp (disch := omega) only [ite_eq_right, ite_self, add_zero, zero_smul]
      · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, le_refl, and_true,
          sub_self, zero_add, zero_sub, basis_neg, add_zero, one_smul]
        calc
          _ = (E[(2 : ℤ)] + E[2]) + E[0] := by ac_rfl
          _ = _ := by rw [ZModModule.add_self, zero_add]
      · simp (disch := omega) only [ite_eq_left, ite_eq_right, zero_smul, ZModModule.add_self]
    · simp (disch := omega) only [ite_eq_right, ite_self, add_zero, zero_smul]
  · rintro rfl rfl
    simp only [Nat.cast_one, sub_add_cancel]
    by_cases hpar : (i : ℤ) % 2 = 1
    · by_cases hi : i < 2
      · simp (disch := omega) only [ite_eq_left, ite_eq_right, basis_neg, add_zero,
          ZModModule.add_self]
      · simp (disch := omega) only [ite_eq_left, ite_eq_right, add_zero, ZModModule.add_self]
    · simp (disch := omega) only [ite_eq_right, ite_self, add_zero]
  · rintro rfl
    simp only [Nat.cast_zero, sub_zero, zero_add]
    by_cases hi : i = 0
    · subst i
      simp [cancel_boundary]
    · by_cases hpar : (i : ℤ) % 2 = 0
      · simp (disch := omega) only [ite_eq_left, ite_eq_right, add_zero, ZModModule.add_self]
      · simp (disch := omega) only [ite_eq_right, add_zero]

end PartitionParityEtaPowers.Shifts
