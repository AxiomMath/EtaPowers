/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PartitionParityEtaPowers.Exponents.ColumnDensity
public import PartitionParityEtaPowers.ShiftObjects

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The common squarefree part of the shifts

The revised `lem:mean-sieve` assumes that all members of `𝒥_F` have the same squarefree
part `c`.  Two facts are needed from that assumption.

First, a squarefree representative exists: `exists_common_squarefree_part` produces a
squarefree `c` dividing one member, with every member a square multiple of `c`.

Second, the column density does not distinguish the members: `columnDensity` depends on its
multiplier only through the square class of `B` times that multiplier, so at every prime
away from the fixed cofactors the density for `j` equals the density for `c`.  This is why
one application of the dimension estimate serves the whole family.
-/

public section

open Finset

namespace PartitionParityEtaPowers.Exponents

/-- A squarefree representative of the common square class. -/
@[blueprint "lem_common_squarefree_part"]
theorem exists_common_squarefree_part {s : Finset ℕ} {j₀ : ℕ} (hj₀ : j₀ ∈ s)
    (hpos : 0 < j₀) (hs : HasCommonSquarefreePart s) :
    ∃ c : ℕ, 0 < c ∧ Squarefree c ∧ c ∣ j₀ ∧
      ∀ j ∈ s, ∃ α β : ℕ, 0 < α ∧ 0 < β ∧ j * α ^ 2 = c * β ^ 2 := by
  obtain ⟨b, c, hbc, hcsf⟩ := exists_sq_mul_squarefree j₀
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp at hbc; omega
    · exact h
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hbc; omega
    · exact h
  refine ⟨c, hcpos, hcsf, ⟨b ^ 2, by rw [← hbc]; ring⟩, fun j hj ↦ ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hs j hj j₀ hj₀
  exact ⟨α, b * β, hα, by positivity, by rw [hαβ, ← hbc]; ring⟩

private theorem isSquare_mul_sq_iff {p : ℕ} [Fact p.Prime] {x s : ZMod p} (hs : s ≠ 0) :
    IsSquare (x * s ^ 2) ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / s, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, hr⟩
    exact ⟨r * s, by rw [hr]; ring⟩

/-- Away from the cofactors, a square multiple does not change the square class. -/
theorem isSquare_congr_of_sq_eq {p : ℕ} (hp : p.Prime) {A j c α β : ℕ}
    (hjc : j * α ^ 2 = c * β ^ 2) (hα : ¬ p ∣ α) (hβ : ¬ p ∣ β) :
    IsSquare ((A : ZMod p) * j) ↔ IsSquare ((A : ZMod p) * c) := by
  have : Fact p.Prime := ⟨hp⟩
  have hαu : ((α : ZMod p)) ≠ 0 := fun h ↦ hα ((ZMod.natCast_eq_zero_iff α p).mp h)
  have hβu : ((β : ZMod p)) ≠ 0 := fun h ↦ hβ ((ZMod.natCast_eq_zero_iff β p).mp h)
  have hcast : ((j : ZMod p)) * (α : ZMod p) ^ 2 = (c : ZMod p) * (β : ZMod p) ^ 2 := by
    have h : ((j * α ^ 2 : ℕ) : ZMod p) = ((c * β ^ 2 : ℕ) : ZMod p) := by rw [hjc]
    push_cast at h
    exact h
  have hkey : (A : ZMod p) * j * (α : ZMod p) ^ 2 = (A : ZMod p) * c * (β : ZMod p) ^ 2 := by
    linear_combination (A : ZMod p) * hcast
  have hcj : (A : ZMod p) * c = (A : ZMod p) * j * ((α : ZMod p) / (β : ZMod p)) ^ 2 := by
    field_simp
    first
      | linear_combination hkey
      | linear_combination -hkey
  rw [hcj, isSquare_mul_sq_iff (div_ne_zero hαu hβu)]

/-- The column density is the same for two multipliers in one square class. -/
@[blueprint "lem_column_density_square_class"]
theorem columnDensity_congr_of_sq_eq {B t j c α β : ℕ} {y : ℝ} {p : ℕ} (hp : p.Prime)
    (hjc : j * α ^ 2 = c * β ^ 2) (hα : ¬ p ∣ α) (hβ : ¬ p ∣ β) :
    columnDensity B j t y (p : ℤ) = columnDensity B c t y (p : ℤ) := by
  classical
  by_cases h₅ : 5 ≤ p
  · have hiff := isSquare_congr_of_sq_eq (A := B) hp hjc hα hβ
    simp only [columnDensity, Int.toNat_natCast,
      dite_eq_left (show 5 ≤ p ∧ p.Prime from ⟨h₅, hp⟩)]
    by_cases hy : (p : ℝ) < y
    · simp only [ite_eq_left (Or.inl hy : (p : ℝ) < y ∨ IsSquare ((B : ZMod p) * j)),
        ite_eq_left (Or.inl hy : (p : ℝ) < y ∨ IsSquare ((B : ZMod p) * c))]
    · by_cases hsq : IsSquare ((B : ZMod p) * j)
      · simp only [ite_eq_left (Or.inr hsq : (p : ℝ) < y ∨ IsSquare ((B : ZMod p) * j)),
          ite_eq_left (Or.inr (hiff.mp hsq) : (p : ℝ) < y ∨ IsSquare ((B : ZMod p) * c))]
      · have hneg : ¬ ((p : ℝ) < y ∨ IsSquare ((B : ZMod p) * j)) := by tauto
        have hneg' : ¬ ((p : ℝ) < y ∨ IsSquare ((B : ZMod p) * c)) := by
          rintro (h | h)
          · exact hy h
          · exact hsq (hiff.mpr h)
        simp only [ite_eq_right hneg, ite_eq_right hneg']
  · simp [columnDensity, h₅]

/-- Multiplying both multipliers by the row prime preserves the square class. -/
theorem columnDensity_congr_of_sq_eq_mul {B t j c α β ℓ : ℕ} {y : ℝ} {p : ℕ} (hp : p.Prime)
    (hjc : j * α ^ 2 = c * β ^ 2) (hα : ¬ p ∣ α) (hβ : ¬ p ∣ β) :
    columnDensity B (j * ℓ) t y (p : ℤ) = columnDensity B (c * ℓ) t y (p : ℤ) :=
  columnDensity_congr_of_sq_eq hp (by rw [mul_right_comm, hjc, mul_right_comm]) hα hβ

end PartitionParityEtaPowers.Exponents
