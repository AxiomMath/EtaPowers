/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Set.Insert
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
public import PartitionParityEtaPowers.Inputs.Modular

/-! # Rational denominators in the cusp coefficient ring -/

public section

namespace PartitionParityEtaPowers.Shifts

/-- A rational element of the cusp coefficient ring at positive level `N` has
reduced denominator dividing a power of `N`. Used in `eq:rankwitness`. -/
@[blueprint "lem_rank_cusp_ring_denominator"]
theorem rank_cusp_ring_denominator (N : ℕ) (hN : 0 < N) (a b : ℤ) (hb : 0 < b)
    (hab : a.gcd b = 1) (hmem : (a : ℂ) / (b : ℂ) ∈ Inputs.cuspCoefficientRing N) :
    ∃ e : ℕ, b ∣ (N : ℤ) ^ e := by
  have hNℂ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
  have hζpow : ζ ^ N = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, ← mul_div_assoc, mul_comm (N : ℂ),
      mul_div_cancel_right₀ _ hNℂ, Complex.exp_two_pi_mul_I]
  have hζ : IsIntegral ℤ ζ := IsIntegral.of_pow hN (by rw [hζpow]; exact isIntegral_one)
  let S : Subring ℂ := Subring.closure {ζ}
  have hζmem : ζ ∈ S := Subring.subset_closure (Set.mem_singleton ζ)
  -- Clearing a power of `N` sends each generator into `ℤ[ζ]`.
  let T : Subring ℂ :=
    { carrier := {x | ∃ e : ℕ, (N : ℂ) ^ e * x ∈ S}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro x ⟨e, he⟩
        exact ⟨e, by simpa only [mul_neg] using S.neg_mem he⟩
      add_mem' := by
        rintro x y ⟨e, he⟩ ⟨f, hf⟩
        refine ⟨e + f, ?_⟩
        convert S.add_mem (S.mul_mem (pow_mem (natCast_mem S N) f) he)
          (S.mul_mem (pow_mem (natCast_mem S N) e) hf) using 1
        rw [pow_add]
        ring
      mul_mem' := by
        rintro x y ⟨e, he⟩ ⟨f, hf⟩
        exact ⟨e + f, by rw [pow_add, mul_mul_mul_comm]; exact S.mul_mem he hf⟩ }
  have hle : Inputs.cuspCoefficientRing N ≤ T := by
    apply Subring.closure_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hNℂ]; exact S.one_mem⟩
    · exact ⟨0, by simpa only [pow_zero, one_mul] using hζmem⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, (N : ℂ) ^ e * ((a : ℂ) / (b : ℂ)) ∈ S := hle hmem
  have hint : IsIntegral ℤ ((N : ℂ) ^ e * ((a : ℂ) / (b : ℂ))) :=
    IsIntegral.of_mem_closure' {ζ} (by simpa using hζ) _ he
  have hrat : (N : ℂ) ^ e * ((a : ℂ) / (b : ℂ)) ∈ Set.range (Rat.cast : ℚ → ℂ) := by
    refine ⟨(N : ℚ) ^ e * ((a : ℚ) / (b : ℚ)), ?_⟩
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_intCast]
  obtain ⟨k, hk⟩ := hint.mem_range_ratCast_iff.mp hrat
  have hbℂ : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← mul_div_assoc, eq_div_iff hbℂ, mul_comm (k : ℂ)] at hk
  have hdvd : b ∣ (N : ℤ) ^ e * a := ⟨k, by exact_mod_cast hk.symm⟩
  exact ⟨e, Int.dvd_of_dvd_mul_left_of_gcd_one hdvd (by rwa [Int.gcd_comm])⟩

end PartitionParityEtaPowers.Shifts
