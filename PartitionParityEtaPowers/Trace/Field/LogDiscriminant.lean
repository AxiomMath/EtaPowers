/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Squarefree
import PartitionParityEtaPowers.Trace.Field.GaloisDiscrDvd
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Unramified.Locus

/-! # The discriminant in a fixed finite ramification support -/

public section

open scoped BigOperators NumberField

namespace PartitionParityEtaPowers.Trace

/-- The prime exponent and logarithmic bounds on the absolute discriminant for fixed finite
ramification support, as used in `prop:transfer` and `cor:exceptionalrange`. -/
@[blueprint "lem_field_log_discriminant"]
theorem log_discriminant_le {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hunramified : ∀ p : ℕ, p.Prime → p ∉ S →
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)})) :
    let n := Module.finrank ℚ E
    (∀ p : ℕ, p.Prime →
      padicValNat p (NumberField.discr E).natAbs ≤ n * (1 + padicValNat p n)) ∧
    Real.log ((NumberField.discr E).natAbs : ℝ) ≤
      (n : ℝ) * ((∑ p ∈ S, Real.log (p : ℝ)) + Real.log (n : ℝ)) := by
  let n := Module.finrank ℚ E
  let r := ∏ p ∈ S, p
  have hn : n ≠ 0 := (Module.finrank_pos (R := ℚ) (M := E)).ne'
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).ne_zero
  have hD : (NumberField.discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E)
  have hd : (NumberField.discr E).natAbs ∣ (n * r) ^ n := galois_discr_dvd S hS hunramified
  have hsf : Squarefree r := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (hS p hp) (hS q hq)).mpr hpq)) (fun p hp ↦ (hS p hp).squarefree)
  constructor
  · intro p hp
    have h := (Nat.factorization_le_iff_dvd hD (pow_ne_zero _ (mul_ne_zero hn hr))).mpr hd p
    rw [Nat.factorization_pow, Nat.factorization_mul hn hr, Finsupp.smul_apply,
      Finsupp.add_apply, nsmul_eq_mul] at h
    rw [Nat.padicValNat_def, Nat.padicValNat_def, ← Nat.factorization_def _ hp,
      ← Nat.factorization_def _ hp]
    refine h.trans (Nat.mul_le_mul_left n ?_)
    change n.factorization p + r.factorization p ≤ 1 + n.factorization p
    have := hsf.natFactorization_le_one p
    omega
  · have hle := Nat.le_of_dvd (Nat.pow_pos (Nat.mul_pos (Nat.pos_of_ne_zero hn)
      (Nat.pos_of_ne_zero hr))) hd
    calc
      Real.log ((NumberField.discr E).natAbs : ℝ) ≤ Real.log (((n * r) ^ n : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD) (by exact_mod_cast hle)
      _ = _ := by
        push_cast
        rw [Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hr)]
        simp only [r, Nat.cast_prod]
        rw [Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (hS p hp).ne_zero), add_comm]

end PartitionParityEtaPowers.Trace
