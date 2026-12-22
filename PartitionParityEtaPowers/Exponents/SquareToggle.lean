/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.Squarefree

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

/-!
# Toggling a squarefree multiplier

`eq:mean-dimension` removes, for each exceptional squarefree value, the square classes that
it and its translate occupy.  For unrestricted data the translate is by the row prime, and
`if ℓ ∣ h then h / ℓ else ℓ * h` is the involution that realizes it.  The restricted sieve
of the revised `lem:mean-sieve` translates instead by `c·ℓ`, where `c` is the common
squarefree part of the shifts, so the multiplier is no longer prime.

`squareToggle m h = m * h / gcd m h ^ 2` is the squarefree part of `m * h`.  For squarefree
`m` it is an involution on squarefree numbers, and it carries the square class of `t` to that
of `m * t`.  For prime `m` it is the previous map.
-/

public section

namespace PartitionParityEtaPowers.Exponents

/-- The squarefree part of `m * h`, for squarefree `m` and `h`. -/
@[blueprint "def_square_toggle"]
def squareToggle (m h : ℕ) : ℕ := m * h / Nat.gcd m h ^ 2

variable {m h : ℕ}

/-- Writing `m = a·g` and `h = b·g` with `g = gcd m h`, the three factors are pairwise
coprime when `m` and `h` are squarefree. -/
private theorem toggle_cofactors (hm : Squarefree m) (hh : Squarefree h) :
    0 < Nat.gcd m h ∧ m / Nat.gcd m h * Nat.gcd m h = m ∧
      h / Nat.gcd m h * Nat.gcd m h = h ∧
      Nat.Coprime (m / Nat.gcd m h) (h / Nat.gcd m h) ∧
      Nat.Coprime (m / Nat.gcd m h) (Nat.gcd m h) ∧
      Nat.Coprime (h / Nat.gcd m h) (Nat.gcd m h) := by
  have hg : 0 < Nat.gcd m h :=
    Nat.pos_of_ne_zero fun hz ↦ hm.ne_zero (Nat.eq_zero_of_gcd_eq_zero_left hz)
  have hmg : m / Nat.gcd m h * Nat.gcd m h = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m h)
  have hhg : h / Nat.gcd m h * Nat.gcd m h = h := Nat.div_mul_cancel (Nat.gcd_dvd_right m h)
  refine ⟨hg, hmg, hhg, Nat.coprime_div_gcd_div_gcd hg, ?_, ?_⟩
  · exact (Nat.squarefree_mul_iff.mp (by rw [hmg]; exact hm)).1
  · exact (Nat.squarefree_mul_iff.mp (by rw [hhg]; exact hh)).1

/-- `squareToggle` is the product of the two cofactors of the gcd. -/
theorem squareToggle_eq_mul_div (hm : m ≠ 0) :
    squareToggle m h = m / Nat.gcd m h * (h / Nat.gcd m h) := by
  rw [squareToggle, Nat.div_mul_div_comm (Nat.gcd_dvd_left m h) (Nat.gcd_dvd_right m h), sq]

/-- For squarefree `m` and `h`, `squareToggle m h` is squarefree. -/
@[blueprint "lem_square_toggle_squarefree"]
theorem squareToggle_squarefree (hm : Squarefree m) (hh : Squarefree h) :
    Squarefree (squareToggle m h) := by
  obtain ⟨_, _, _, hab, _, _⟩ := toggle_cofactors hm hh
  rw [squareToggle_eq_mul_div hm.ne_zero]
  exact Nat.squarefree_mul_iff.mpr ⟨hab,
    hm.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m h)),
    hh.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m h))⟩

/-- Toggling twice returns the original value. -/
@[blueprint "lem_square_toggle_involutive"]
theorem squareToggle_squareToggle (hm : Squarefree m) (hh : Squarefree h) :
    squareToggle m (squareToggle m h) = h := by
  obtain ⟨hg, hmg, hhg, hab, hag, hbg⟩ := toggle_cofactors hm hh
  set g := Nat.gcd m h with hgdef
  set a := m / g with hadef
  set b := h / g with hbdef
  have ha : 0 < a := Nat.pos_of_ne_zero fun hz ↦ hm.ne_zero (by rw [← hmg, hz, zero_mul])
  have hinner : squareToggle m h = a * b := squareToggle_eq_mul_div hm.ne_zero
  -- `gcd (a·g) (a·b) = a·gcd g b = a`, because `g` and `b` are coprime.
  have hgcd : Nat.gcd m (a * b) = a := by
    nth_rewrite 1 [← hmg]
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hbg.symm, mul_one]
  have hma : m / a = g := Nat.div_eq_of_eq_mul_right ha hmg.symm
  have hdiv : a * b / a = b := Nat.div_eq_of_eq_mul_right ha rfl
  rw [hinner, squareToggle_eq_mul_div hm.ne_zero, hgcd, hma, hdiv, mul_comm]
  exact hhg

/-- Toggling carries the square class of `t` to that of `m * t`. -/
@[blueprint "lem_square_toggle_class"]
theorem exists_sq_mul_squareToggle (hm : Squarefree m) (hh : Squarefree h) {q t : ℕ}
    (ht : q ^ 2 * h = t) :
    ∃ r : ℕ, r ^ 2 * squareToggle m h = m * t := by
  obtain ⟨hg, hmg, hhg, _, _, _⟩ := toggle_cofactors hm hh
  refine ⟨q * Nat.gcd m h, ?_⟩
  rw [squareToggle_eq_mul_div hm.ne_zero, ← ht]
  calc (q * Nat.gcd m h) ^ 2 * (m / Nat.gcd m h * (h / Nat.gcd m h))
      = (m / Nat.gcd m h * Nat.gcd m h) * (q ^ 2 * (h / Nat.gcd m h * Nat.gcd m h)) := by ring
    _ = m * (q ^ 2 * h) := by rw [hmg, hhg]

/-- For a prime multiplier `squareToggle` is the previous map. -/
@[blueprint "lem_square_toggle_prime"]
theorem squareToggle_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℕ) :
    squareToggle ℓ h = if ℓ ∣ h then h / ℓ else ℓ * h := by
  by_cases hdiv : ℓ ∣ h
  · rw [if_pos hdiv, squareToggle, Nat.gcd_eq_left hdiv, sq,
      Nat.mul_div_mul_left _ _ hℓ.pos]
  · rw [if_neg hdiv, squareToggle, Nat.Coprime.gcd_eq_one (hℓ.coprime_iff_not_dvd.mpr hdiv),
      one_pow, Nat.div_one]

end PartitionParityEtaPowers.Exponents
