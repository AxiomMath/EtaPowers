/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.Inputs.Field
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Image
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite

/-! # Rational primes and arithmetic Frobenius

The identification `𝓞 ℚ ≃+* ℤ` transports lying over and unramifiedness, and gives
identical residue-ring exponents in the two arithmetic Frobenius congruences.
-/

open scoped NumberField

namespace PartitionParityEtaPowers

private theorem rat_algebraMap_eq (A : Type*) [CommRing A] [Algebra (𝓞 ℚ) A] :
    algebraMap (𝓞 ℚ) A = (algebraMap ℤ A).comp Rat.ringOfIntegersEquiv.toRingHom := by
  ext x : 1
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  change algebraMap (𝓞 ℚ) A (Rat.ringOfIntegersEquiv.symm n) =
    algebraMap ℤ A (Rat.ringOfIntegersEquiv (Rat.ringOfIntegersEquiv.symm n))
  rw [RingEquiv.apply_symm_apply]
  calc
    _ = algebraMap (𝓞 ℚ) A (n : 𝓞 ℚ) :=
      congrArg (algebraMap (𝓞 ℚ) A) (map_intCast Rat.ringOfIntegersEquiv.symm n)
    _ = (n : A) := map_intCast (algebraMap (𝓞 ℚ) A) n
    _ = _ := (map_intCast (algebraMap ℤ A) n).symm

variable {L : Type*} [Field L] [NumberField L]

private theorem under_rat_eq_comap (P : Ideal (𝓞 L)) :
    P.under (𝓞 ℚ) = (P.under ℤ).comap Rat.ringOfIntegersEquiv := by
  ext x
  change algebraMap (𝓞 ℚ) (𝓞 L) x ∈ P ↔
    algebraMap ℤ (𝓞 L) (Rat.ringOfIntegersEquiv x) ∈ P
  simp only [rat_algebraMap_eq, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]

private theorem map_span_natCast_int (p : ℕ) :
    (Ideal.span {(p : ℤ)}).map Rat.ringOfIntegersEquiv.symm = Ideal.span {(p : 𝓞 ℚ)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem under_rat_span_iff (p : ℕ) (P : Ideal (𝓞 L)) :
    P.under (𝓞 ℚ) = Ideal.span {(p : 𝓞 ℚ)} ↔ P.under ℤ = Ideal.span {(p : ℤ)} := by
  rw [under_rat_eq_comap, ← map_span_natCast_int, Ideal.map_symm]
  exact Rat.ringOfIntegersEquiv.idealComapOrderIso.injective.eq_iff

private theorem isUnramifiedIn_rat_iff (p : ℕ) :
    Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : 𝓞 ℚ)}) ↔
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) := by
  let : Algebra (𝓞 ℚ) ℤ := Rat.ringOfIntegersEquiv.toRingHom.toAlgebra
  let : IsScalarTower (𝓞 ℚ) ℤ (𝓞 L) := IsScalarTower.of_algebraMap_eq' (rat_algebraMap_eq _)
  constructor
  · intro h P hP hOver
    have hUnder := ((Ideal.liesOver_iff P _).mp hOver).symm
    have : Algebra.IsUnramifiedAt (𝓞 ℚ) P :=
      h P hP ⟨((under_rat_span_iff p P).mpr hUnder).symm⟩
    exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 ℚ) P
  · intro h P hP hOver
    have hUnder := ((Ideal.liesOver_iff P _).mp hOver).symm
    have : Algebra.IsUnramifiedAt ℤ P :=
      h P hP ⟨((under_rat_span_iff p P).mp hUnder).symm⟩
    exact Algebra.IsUnramifiedAt.of_restrictScalars ℤ P

private theorem isArithFrobAt_rat_iff (σ : L ≃ₐ[ℚ] L) (P : Ideal (𝓞 L)) :
    (NumberField.RingOfIntegers.mapAlgHom σ).IsArithFrobAt P ↔ IsArithFrobAt ℤ σ P := by
  have hmap : (P.under (𝓞 ℚ)).map Rat.ringOfIntegersEquiv = P.under ℤ := by
    rw [under_rat_eq_comap, Ideal.map_comap_eq_self_of_equiv]
  have hcard := Nat.card_congr ((P.under (𝓞 ℚ)).quotientEquiv (P.under ℤ)
    Rat.ringOfIntegersEquiv hmap.symm).toEquiv
  change (∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) ∈ P) ↔
    ∀ x : 𝓞 L, σ • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P
  rw [hcard]

/-- The Frobenius condition at the prime ideal `(p)` of `𝓞 ℚ` is the rational-prime
condition using `ℤ` as the base ring. Used in `sec:seed`. -/
public theorem isUnramifiedFrobeniusIn_rat_iff (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (B : Set (L ≃ₐ[ℚ] L)) (p : ℕ) (hp : p.Prime) :
    Inputs.IsUnramifiedFrobeniusIn ℚ L B (Ideal.span {(p : 𝓞 ℚ)}) ↔
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) ∧
        ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧
          ∃ σ ∈ B, IsArithFrobAt ℤ σ P := by
  have hne : (Ideal.span {(p : 𝓞 ℚ)}) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hprime : (Ideal.span {(p : 𝓞 ℚ)}).IsPrime := by
    have : (Ideal.span {(p : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
    rw [← map_span_natCast_int]
    exact Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv.symm
  rw [Inputs.IsUnramifiedFrobeniusIn, iff_true_intro hne, iff_true_intro hprime, true_and, true_and]
  simp only [isUnramifiedIn_rat_iff, under_rat_span_iff, isArithFrobAt_rat_iff]

end PartitionParityEtaPowers
