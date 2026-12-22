/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.Eta
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic
import PartitionParityEtaPowers.Reduction.ComparisonGrade

/-! # Support and leading terms of the eta powers -/

public section

namespace PartitionParityEtaPowers.Shifts

private theorem etaSeries_support (n : ℕ) (hn : PowerSeries.coeff n etaSeries ≠ 0) :
    1 ≤ n ∧ n ≡ 1 [MOD 24] := by
  have h : n.sqrt ^ 2 = n ∧ n.sqrt.Coprime 6 := by
    by_contra h
    simp [etaSeries, h] at hn
  have hpos : n ≠ 0 := by
    rintro rfl
    simp [etaSeries] at hn
  exact ⟨Nat.one_le_iff_ne_zero.mpr hpos, h.1 ▸ (by
    simpa only [pow_two] using Reduction.mul_self_modEq_one h.2)⟩

private theorem etaCoeff_succ_eq_sum (j n : ℕ) :
    etaCoeff (j + 1) n = ∑ v ∈ Finset.antidiagonal n,
      etaCoeff j v.1 * PowerSeries.coeff v.2 etaSeries := by
  simp only [etaCoeff, pow_succ, PowerSeries.coeff_mul]

/-- Each power has leading coefficient one and support in its single grade (`sec:faber`). -/
@[blueprint "lem_eta_profile"]
theorem etaCoeff_profile (j : ℕ) : etaCoeff j j = 1 ∧
    ∀ n : ℕ, etaCoeff j n ≠ 0 → j ≤ n ∧ n ≡ j [MOD 24] := by
  induction j with
  | zero =>
    constructor
    · simp [etaCoeff]
    · intro n hn
      by_cases h : n = 0
      · exact h ▸ ⟨le_rfl, Nat.ModEq.refl _⟩
      · simp [etaCoeff, PowerSeries.coeff_one, h] at hn
  | succ j ih =>
    obtain ⟨hlead, hsupp⟩ := ih
    constructor
    · rw [etaCoeff_succ_eq_sum, Finset.sum_eq_single (j, 1)]
      · simp [hlead, etaSeries]
      · rintro ⟨a, b⟩ hab hne
        have hab' : a + b = j + 1 := by simpa using hab
        by_contra h
        have ha := (hsupp a (left_ne_zero_of_mul h)).1
        have hb := (etaSeries_support b (right_ne_zero_of_mul h)).1
        exact hne (Prod.ext (by omega) (by omega))
      · simp
    · intro n hn
      rw [etaCoeff_succ_eq_sum] at hn
      obtain ⟨⟨a, b⟩, hab, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      have hab' : a + b = n := by simpa using hab
      obtain ⟨ha, ha'⟩ := hsupp a (left_ne_zero_of_mul h)
      obtain ⟨hb, hb'⟩ := etaSeries_support b (right_ne_zero_of_mul h)
      exact hab' ▸ ⟨Nat.add_le_add ha hb, ha'.add hb'⟩

end PartitionParityEtaPowers.Shifts
