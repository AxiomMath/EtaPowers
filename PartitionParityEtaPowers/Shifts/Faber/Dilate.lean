/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LaurentSeries
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Shifts.Faber.LaurentFrobenius
import PartitionParityEtaPowers.Shifts.Faber.Normalization

/-! # Dilation of Faber polynomials -/

public section

namespace PartitionParityEtaPowers.Shifts

/-- Multiplying the Faber index by a power of two raises the polynomial to that power and
rescales its signed coefficient indices, as used in `eq:basicdil`. -/
@[blueprint "lem_faber_dilate"]
theorem faberDilate (ℓ B : ℕ) (hℓ : 0 < ℓ) (hB : ∃ k : ℕ, B = 2 ^ k) :
    faberPolynomial (B * ℓ) = faberPolynomial ℓ ^ B ∧
    ∀ t : ℤ, faberCoeff (B * ℓ) t =
      if (B : ℤ) ∣ t then faberCoeff ℓ (t / (B : ℤ)) else 0 := by
  have hpos : 0 < B := by obtain ⟨k, rfl⟩ := hB; exact pow_pos (by decide) _
  have hpos' : 0 < (B : ℤ) := by exact_mod_cast hpos
  let F := ZMod 2
  let K := (etaSeries : LaurentSeries (ZMod 2))⁻¹
  let P := faberPolynomial ℓ
  have hcoeff (t : ℤ) : ((P ^ B).eval₂ (algebraMap F (LaurentSeries F)) K).coeff t =
      if (B : ℤ) ∣ t then faberCoeff ℓ (t / (B : ℤ)) else 0 := by
    obtain ⟨k, rfl⟩ := hB
    rw [Polynomial.eval₂_pow, laurentCoeff_pow_char_pow 2 k, ZMod.pow_card_pow]
    rfl
  have he : P ^ B = faberPolynomial (B * ℓ) := by
    apply ((faberNormalization _ (Nat.mul_pos hpos hℓ)).1 _).mp
    intro t ht
    rw [hcoeff t]
    have hpol := ((faberNormalization ℓ hℓ).1 _).mpr rfl
    by_cases hd : (B : ℤ) ∣ t
    · obtain ⟨a, rfl⟩ := hd
      have ha := nonpos_of_mul_nonpos_right ht hpos'
      change _ = if (B : ℤ) * a = -((B * ℓ : ℕ) : ℤ) then 1 else 0
      simp only [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hpos'.ne',
        faberCoeff, hpol _ ha, Nat.cast_mul, ← mul_neg, mul_right_inj' hpos'.ne']
    · have hn : t ≠ -((B * ℓ : ℕ) : ℤ) := fun h ↦ hd ⟨-(ℓ : ℤ), by simp [h]⟩
      rw [ite_eq_right hd, ite_eq_right hn]
  refine ⟨he.symm, fun t ↦ ?_⟩
  unfold faberCoeff
  rw [← he]
  exact hcoeff t

end PartitionParityEtaPowers.Shifts
