/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.PrimeCounting
public import PartitionParityEtaPowers.Inputs.Effective
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-! # Imprimitive character product at a negative discriminant -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers

open TauCeti.Multiquadratic

/-- Removing square factors from `-4b` leaves a negative fundamental discriminant.
Used in `lem:scaled`. -/
private theorem exists_negative_fundamentalDiscr_mul_sq {b : ℕ} (hb : 0 < b) :
    ∃ (d : ℤ) (m : ℕ), d < 0 ∧ Int.IsFundamentalDiscr d ∧
      -(4 * (b : ℤ)) = d * (m : ℤ) ^ 2 := by
  obtain ⟨r, s, hr, -, hrs, hsq⟩ := Nat.sq_mul_squarefree_of_pos hb
  have hsq' : Squarefree (-(r : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hsq)
  have hrs' : (s : ℤ) ^ 2 * (r : ℤ) = (b : ℤ) := by exact_mod_cast hrs
  have hr' : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  by_cases hmod : (-(r : ℤ)) % 4 = 1
  · refine ⟨-(r : ℤ), 2 * s, by omega,
      Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hmod, hsq'⟩), ?_⟩
    rw [← hrs', Nat.cast_mul, Nat.cast_ofNat]
    ring
  · have h4 : (-(r : ℤ)) % 4 ≠ 0 := by
      have hn := Int.squarefree_iff_prime_sq_not_dvd.mp hsq' 2 Nat.prime_two
      norm_num at hn
      omega
    refine ⟨4 * (-(r : ℤ)), s, by omega,
      Int.isFundamentalDiscr_four_mul.mpr ⟨hsq', by omega⟩, ?_⟩
    rw [← hrs']
    ring

/-- `lem:scaled`: remove goodness from the *product* input using the quadratic zero-free input. -/
@[blueprint "lem_uniform_character_product"]
theorem uniformQuadraticCharacterProduct_bound
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ T ≥ T₀, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ T →
      (∏ p ∈ (Nat.primesLE ⌊T ^ (1 / 4 : ℝ)⌋₊).filter (fun p ↦ 2 < p),
        (1 - (jacobiSym (-(4 * (b : ℤ))) p : ℝ) / p)) ≤ C * Real.log (Real.log T) := by
  obtain ⟨C, T₀, hC, hT₀, hProduct⟩ := hGoodDiscriminantEulerProduct
  refine ⟨C, T₀, hC, by linarith, ?_⟩
  intro T hT b hb hbT
  obtain ⟨d, m, hdneg, hd, hbm⟩ := exists_negative_fundamentalDiscr_mul_sq hb
  have : NeZero d.natAbs := ⟨by omega⟩
  let χ := fundamentalDiscriminantCharCast ℂ d hd
  refine hProduct T b hT hb hbT d m χ hd hbm ?_ ?_
  · intro p hp
    change fundamentalDiscriminantCharCast ℂ d hd _ = _
    rw [fundamentalDiscriminantCharCast_apply]
    by_cases h2 : p = 2
    · subst p
      rw [ite_eq_left rfl]
      simpa only [Nat.cast_ofNat] using
        congrArg (fun z : ℤ ↦ (z : ℂ)) (fundamentalDiscriminantChar_two hd)
    · rw [ite_eq_right h2]
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ℂ))
        (fundamentalDiscriminantChar_natCast_eq_jacobiSym hd (hp.odd_of_ne_two h2))
  · intro z hz _
    have hχ : χ ≠ 1 := fun h ↦ (show d ≠ 1 by omega)
      ((fundamentalDiscriminantCharCast_eq_one_iff hd).mp h)
    exact hQuadraticLFunctionZeroFree _ χ (fundamentalDiscriminantCharCast_isQuadratic hd)
      hχ z ((by norm_num : (31 / 32 : ℝ) < 99 / 100).trans hz)

end PartitionParityEtaPowers
