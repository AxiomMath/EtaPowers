/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! # Counting a residue in a real interval -/

public section

namespace PartitionParityEtaPowers.Shifts

/-- A closed nonnegative interval contains at least its length divided by the
positive modulus, minus one, members of a prescribed natural residue class. Used in `lem:rank`. -/
@[blueprint "lem_rank_progression_count"]
theorem rank_progression_count (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (r P : ℕ) (hP : 0 < P) :
    (y - x) / (P : ℝ) - 1 ≤
      (((Finset.Icc (Nat.ceil x) (Nat.floor y)).filter fun s ↦ s ≡ r [MOD P]).card : ℝ) := by
  let x' : ℝ := (x - (r : ℝ)) / (P : ℝ)
  let y' : ℝ := (y - (r : ℝ)) / (P : ℝ)
  let a : ℤ := ⌊x'⌋
  let b : ℤ := ⌊y'⌋
  have hPℝ : 0 < (P : ℝ) := by exact_mod_cast hP
  have hPℤ : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have hab : a ≤ b := Int.floor_le_floor (by dsimp [x', y']; gcongr)
  let s (k : ℤ) : ℤ := (r : ℤ) + (P : ℤ) * k
  let f (k : ℤ) : ℕ := (s k).toNat
  have hbounds (k : ℤ) (hk : k ∈ Finset.Ioc a b) : x < (s k : ℝ) ∧ (s k : ℝ) ≤ y := by
    obtain ⟨hka, hkb⟩ := Finset.mem_Ioc.mp hk
    have hl : x' < (k : ℝ) := Int.floor_lt.mp hka
    have hu : (k : ℝ) ≤ y' := Int.le_floor.mp hkb
    have hl' := (div_lt_iff₀ hPℝ).mp hl
    have hu' := (le_div_iff₀ hPℝ).mp hu
    push_cast [s]
    constructor <;> linarith only [hl', hu']
  have hcast (k : ℤ) (hk : k ∈ Finset.Ioc a b) : (f k : ℤ) = s k :=
    Int.toNat_of_nonneg (by exact_mod_cast hx.trans (hbounds k hk).1.le)
  -- Index a subset of the desired residue class by the integers in `(a, b]`.
  have hcard : (Finset.Ioc a b).card ≤
      ((Finset.Icc (Nat.ceil x) (Nat.floor y)).filter fun s ↦ s ≡ r [MOD P]).card := by
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      have hreal : (f k : ℝ) = (s k : ℝ) := by exact_mod_cast hcast k hk
      obtain ⟨hl, hu⟩ := hbounds k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩, ?_⟩
      · rw [hreal]
        exact hl.le
      · rwa [hreal]
      · apply Int.natCast_modEq_iff.mp
        rw [hcast k hk, Int.modEq_iff_dvd]
        exact ⟨-k, by dsimp [s]; ring⟩
    · intro k hk l hl hkl
      have heq : s k = s l := by rw [← hcast k hk, ← hcast l hl, hkl]
      exact mul_left_cancel₀ hPℤ (add_left_cancel heq)
  have hcard_eq : ((Finset.Ioc a b).card : ℝ) = (b : ℝ) - (a : ℝ) := by
    exact_mod_cast Int.card_Ioc_of_le a b hab
  have ha : (a : ℝ) ≤ x' := Int.floor_le x'
  have hb : y' < (b : ℝ) + 1 := Int.lt_floor_add_one y'
  calc
    (y - x) / (P : ℝ) - 1 = y' - x' - 1 := by dsimp [x', y']; ring
    _ ≤ (b : ℝ) - (a : ℝ) := by linarith only [ha, hb]
    _ = ((Finset.Ioc a b).card : ℝ) := hcard_eq.symm
    _ ≤ _ := by exact_mod_cast hcard

end PartitionParityEtaPowers.Shifts
