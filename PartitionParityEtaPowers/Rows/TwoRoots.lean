/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Odd square roots at powers of two -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows


private lemma odd_root_mod_half (k : ℕ) {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (hd : (2 : ℤ) ^ (k + 1) ∣ u ^ 2 - v ^ 2) :
    u ≡ v [ZMOD (2 : ℤ) ^ k] ∨ u ≡ -v [ZMOD (2 : ℤ) ^ k] := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  obtain ⟨w, hw⟩ := hd
  rw [pow_succ (2 : ℤ) k] at hw
  have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  by_cases h : (2 : ℤ) ∣ x - y
  · have hn : ¬(2 : ℤ) ∣ x + y + 1 := by omega
    have hmul : (2 : ℤ) ^ k ∣ (x + y + 1) * (u - v) := by
      refine ⟨w, ?_⟩
      rw [hx, hy] at hw ⊢
      linarith only [show 2 * ((x + y + 1) * (2*x+1 - (2*y+1))) =
        (2*x+1)^2 - (2*y+1)^2 by ring, hw]
    exact Or.inl (Int.modEq_of_dvd (hp.pow_dvd_of_dvd_mul_left k hn hmul)).symm
  · have hmul : (2 : ℤ) ^ k ∣ (x - y) * (u + v) := by
      refine ⟨w, ?_⟩
      rw [hx, hy] at hw ⊢
      linarith only [show 2 * ((x-y) * ((2*x+1) + (2*y+1))) =
        (2*x+1)^2 - (2*y+1)^2 by ring, hw]
    apply Or.inr
    apply Int.ModEq.symm
    apply Int.modEq_of_dvd
    simpa only [sub_neg_eq_add] using hp.pow_dvd_of_dvd_mul_left k h hmul

private lemma eq_mod_or_add {d v : ℕ} (hd : 0 < d) (hv : v < 2 * d) :
    v = v % d ∨ v = v % d + d := by
  have h := Nat.mod_add_div v d
  have hq : v / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr hv
  have : v / d = 0 ∨ v / d = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hq)
  rcases this with q | q <;> simp [q] at h <;> omega

/-- At most four odd classes contribute to one right-hand congruence in `prop:alternative`. -/
@[blueprint "lem_rows_two_roots"]
theorem card_odd_square_roots_le (k : ℕ) (hk : 3 ≤ k) (m : ℤ) :
    ((Finset.range (2 ^ k)).filter fun v : ℕ ↦
      Odd v ∧ (2 : ℤ) ^ k ∣ (v : ℤ) ^ 2 - m).card ≤ 4 := by
  classical
  cases k with
  | zero => omega
  | succ k =>
    let d := 2 ^ k
    let S := (Finset.range (2 ^ (k + 1))).filter fun v : ℕ ↦
      Odd v ∧ (2 : ℤ) ^ (k + 1) ∣ (v : ℤ) ^ 2 - m
    change S.card ≤ 4
    obtain he | ⟨w, hw⟩ := S.eq_empty_or_nonempty
    · simp [he]
    have hw' := (Finset.mem_filter.mp hw).2
    let a := w % d
    let b := ((-(w : ℤ)) % (d : ℤ)).toNat
    suffices hs : S ⊆ {a, a + d, b, b + d} from
      (Finset.card_le_card hs).trans Finset.card_le_four
    intro v hv
    obtain ⟨hvb, hvodd, hvm⟩ := Finset.mem_filter.mp hv
    have hvd : v < 2 * d := by simpa [d, pow_succ, Nat.mul_comm] using Finset.mem_range.mp hvb
    have hd : 0 < d := Nat.pow_pos (by decide : 0 < 2)
    have hdiv : (2 : ℤ) ^ (k + 1) ∣ (v : ℤ) ^ 2 - (w : ℤ) ^ 2 := by
      convert Int.dvd_sub hvm hw'.2 using 1
      ring
    have hm := odd_root_mod_half k (u := v) (v := w) (by exact_mod_cast hvodd)
      (by exact_mod_cast hw'.1) hdiv
    have had : v % d = a ∨ v % d = b := by
      rcases hm with hm | hm
      · left
        exact (Int.natCast_modEq_iff.mp (by exact_mod_cast hm : (v : ℤ) ≡ w [ZMOD (d : ℤ)]))
      · right
        have h : (v : ℤ) % (d : ℤ) = (-(w : ℤ)) % (d : ℤ) := by simpa [Int.ModEq, d] using hm
        exact congrArg Int.toNat h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases eq_mod_or_add hd hvd with h | h <;> rcases had with h' | h' <;> omega

end PartitionParityEtaPowers.Rows
