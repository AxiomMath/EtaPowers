/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Analytic inputs for the effective uniform bound

These propositions are literature inputs for `sec:prime` and `sec:log`. They do not
assume any of the manuscript's transfer, sieve, or partition-counting results.
-/

@[expose] public section

open scoped BigOperators NumberField

namespace PartitionParityEtaPowers.Inputs

/-- Frei–Sofos–Widmer, Theorem 1.1, combined with Cureton–Thorner, Theorem 1.1
(`prop:transfer`, `cor:exceptionalrange`). The dyadic count is over nonzero unramified
prime ideals with arithmetic Frobenius in a conjugation-invariant set `S`. The error
is proportional to the relative size of `S`, with one constant for all extensions. -/
@[blueprint "thm_ext_effective_chebotarev_31_over_32"]
def EffectiveChebotarev31Over32 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L] [IsGalois K L] (S : Set (L ≃ₐ[K] L)),
      (∀ σ ∈ S, ∀ τ : L ≃ₐ[K] L, τ * σ * τ⁻¹ ∈ S) →
      ∀ (Y : ℝ), 2 < Y →
        let β : ℝ := (Nat.card S : ℝ) / Nat.card (L ≃ₐ[K] L)
        let N := Nat.card {P : Ideal (𝓞 K) //
          P ≠ ⊥ ∧ P.IsPrime ∧ Y ≤ (P.absNorm : ℝ) ∧ (P.absNorm : ℝ) ≤ 2 * Y ∧
          Algebra.IsUnramifiedIn (𝓞 L) P ∧
          ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.under (𝓞 K) = P ∧
            ∃ σ ∈ S, (NumberField.RingOfIntegers.mapAlgHom σ).IsArithFrobAt Q}
        |(N : ℝ) - β * (∫ t in Y..(2 * Y), (Real.log t)⁻¹)| ≤
          C * β * Y ^ (31 / 32 : ℝ) *
            (Real.log ((NumberField.discr L).natAbs : ℝ) +
              (Module.finrank ℚ L : ℝ) * Real.log Y)

/-- The nonprincipal quadratic Dirichlet case of Cureton–Thorner, Corollary 1.2.
This supplies the goodness condition used in `lem:scaled`. -/
@[blueprint "thm_ext_quadratic_l_function_zero_free_31_over_32"]
def QuadraticLFunctionZeroFree31Over32 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsQuadratic → χ ≠ 1 →
    ∀ s : ℂ, (31 / 32 : ℝ) < s.re → χ.LFunction s ≠ 0

/-- Bellaïche–Green–Soundararajan, Lemma 7 (`lem:scaled`). For `-4a = d * m²` with
fundamental discriminant `d`, the premise identifies `χ` with the Kronecker character
of `d` at every prime, including `2`. Goodness is nonvanishing in `Re(s) > 99/100`
up to height `|d|`. The product uses the imprimitive symbol of `-4a`; its factor at
`2` is one and is omitted. -/
@[blueprint "thm_ext_good_discriminant_euler_product"]
def GoodDiscriminantEulerProduct : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧
    ∀ (X : ℝ) (a : ℕ), X₀ ≤ X → 0 < a → (a : ℝ) ≤ X →
      ∀ (d : ℤ) [NeZero d.natAbs] (m : ℕ) (χ : DirichletCharacter ℂ d.natAbs),
        Int.IsFundamentalDiscr d → -(4 * (a : ℤ)) = d * (m : ℤ) ^ 2 →
        (∀ p : ℕ, p.Prime → χ (p : ZMod d.natAbs) =
          if p = 2 then (ZMod.χ₈ (d : ZMod 8) : ℂ) else (jacobiSym d p : ℂ)) →
        (∀ s : ℂ, (99 / 100 : ℝ) < s.re → |s.im| ≤ (d.natAbs : ℝ) → χ.LFunction s ≠ 0) →
        (∏ p ∈ (Nat.primesLE ⌊X ^ (1 / 4 : ℝ)⌋₊).filter (fun p ↦ 2 < p),
          (1 - (jacobiSym (-(4 * (a : ℤ))) p : ℝ) / (p : ℝ))) ≤ C * Real.log (Real.log X)

end PartitionParityEtaPowers.Inputs
