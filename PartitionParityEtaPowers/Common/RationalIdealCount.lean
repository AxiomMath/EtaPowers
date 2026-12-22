/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PartitionParityEtaPowers.Counts
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting prime ideals over the rationals -/

public section

open scoped NumberField

namespace PartitionParityEtaPowers

private theorem rational_absNorm_span_natCast (n : ℕ) :
    (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem exists_prime_span_eq (I : Ideal (𝓞 ℚ)) (hI : I ≠ ⊥) (hPrime : I.IsPrime) :
    ∃ p : ℕ, p.Prime ∧ I = Ideal.span {(p : 𝓞 ℚ)} := by
  let e := Rat.ringOfIntegersEquiv
  let _ : I.IsPrime := hPrime
  obtain h | ⟨p, hp, h⟩ := Ideal.isPrime_int_iff.mp (Ideal.map_isPrime_of_equiv e (I := I))
  · exact (hI ((Ideal.map_eq_bot_iff_of_injective e.injective).mp h)).elim
  · refine ⟨p, hp, ?_⟩
    change I.map (e : 𝓞 ℚ →+* ℤ) = _ at h
    rw [← Ideal.map_of_equiv (I := I) e, h, Ideal.map_span, Set.image_singleton, map_natCast]

/-- Counting nonzero prime ideals of `𝓞 ℚ` satisfying `P` by absolute norm is the same as
counting the corresponding rational primes below the same inclusive cutoff.
Used in `lem:manyinputs`. -/
theorem rationalPrimeIdealCount_eq (P : Ideal (𝓞 ℚ) → Prop)
    (hP : ∀ I, P I → I ≠ ⊥ ∧ I.IsPrime) (X : ℝ) :
    Nat.card {I : Ideal (𝓞 ℚ) // P I ∧ (I.absNorm : ℝ) ≤ X} =
      countUpTo (fun p : ℕ ↦ p.Prime ∧ P (Ideal.span {(p : 𝓞 ℚ)})) X := by
  rw [countUpTo, ← Nat.card_coe_set_eq]
  let f (p : {p : ℕ // (p : ℝ) ≤ X ∧ p.Prime ∧ P (Ideal.span {(p : 𝓞 ℚ)})}) :
      {I : Ideal (𝓞 ℚ) // P I ∧ (I.absNorm : ℝ) ≤ X} :=
    ⟨_, p.property.2.2, by simpa only [rational_absNorm_span_natCast] using p.property.1⟩
  refine (Nat.card_eq_of_bijective f ⟨?_, ?_⟩).symm
  · intro p q hpq
    apply Subtype.ext
    simpa only [f, rational_absNorm_span_natCast] using
      congrArg (fun I : {I : Ideal (𝓞 ℚ) // P I ∧ (I.absNorm : ℝ) ≤ X} ↦ I.val.absNorm) hpq
  · rintro ⟨I, hPI, hIX⟩
    obtain ⟨p, hp, rfl⟩ := exists_prime_span_eq I (hP I hPI).1 (hP I hPI).2
    exact ⟨⟨p, by simpa only [rational_absNorm_span_natCast] using hIX, hp, hPI⟩, rfl⟩

end PartitionParityEtaPowers
