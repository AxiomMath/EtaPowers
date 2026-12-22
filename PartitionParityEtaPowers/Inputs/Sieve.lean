/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Divisors

/-!
# Analytic and sieve literature inputs

These propositions state external estimates used in the row and dilation-grid arguments.
They do not assume any partition-specific counting, distribution, or isolation step.

Mertens' estimates are not assumptions: use
`Chebyshev.abs_sum_primesLE_filter_gt_log_div_sub_log_div_le` from
`TauCeti.NumberTheory.Chebyshev.Mertens`, and
`TauCeti.isBigO_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant` and
`TauCeti.exists_pos_prod_primesLE_one_sub_inv_bounds` from `TauCeti.NumberTheory.Mertens`.
For the prime number theorem in progressions, use `Nat.isEquivalent_card_prime_modEq` from
`Mathlib.NumberTheory.LSeries.WeakPNT`. Proofs that use these results can import the corresponding
modules directly.
-/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Inputs

/-- Pólya–Vinogradov on an integer interval for a nonprincipal character of modulus `q ≥ 2`
(Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 12.5; manuscript `lem:manyinputs`). -/
@[blueprint "thm_ext_polya_vinogradov"]
def PolyaVinogradov : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ), 2 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ a b : ℤ,
      ‖∑ n ∈ Finset.Ioc a b, χ (n : ZMod q)‖ ≤ C * Real.sqrt q * Real.log q

/-- Wigert's divisor bound in its usual upper-bound form (Tenenbaum, *Introduction to Analytic and
Probabilistic Number Theory*, 3rd ed., §I.5.2; manuscript `prop:alternative` and `lem:grid`). -/
@[blueprint "thm_ext_divisor_log_log_bound"]
def DivisorLogLogBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    (n.divisors.card : ℝ) ≤ Real.exp (C * Real.log n / Real.log (Real.log n))

/-- The second derivative test for exponential sums (Iwaniec–Kowalski, Corollary 8.13;
manuscript `lem:grid`, even case). Absolute second derivatives allow either sign, by conjugation. -/
@[blueprint "thm_ext_second_derivative_exp_sum"]
def SecondDerivativeExpSum : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℝ → ℝ) (a b δ η : ℝ), 1 ≤ b - a → 0 < δ →
      ContDiffOn ℝ 2 f (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b,
        δ ≤ |iteratedDerivWithin 2 f (Set.Icc a b) x| ∧
        |iteratedDerivWithin 2 f (Set.Icc a b) x| ≤ η * δ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, (Real.fourierChar (f n) : ℂ)‖ ≤
        C * (η * (b - a) * Real.sqrt δ + (Real.sqrt δ)⁻¹)

/-- The Erdős–Turán discrepancy inequality, in counting form for a half-open subinterval of
`[0, 1)` (Erdős–Turán, *On a problem in the theory of uniform distribution*, I, Theorem III;
manuscript `lem:grid`, even case). The same phase may occur at several indices in `I`. -/
@[blueprint "thm_ext_erdos_turan_discrepancy"]
def ErdosTuranDiscrepancy : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} (I : Finset ι) (x : ι → ℝ) (H : ℕ) (a b : ℝ),
      1 ≤ H → 0 ≤ a → a ≤ b → b ≤ 1 →
      |((I.filter fun i ↦ Int.fract (x i) ∈ Set.Ico a b).card : ℝ) - I.card * (b - a)| ≤
        C * ((I.card : ℝ) / (H + 1 : ℕ) +
          ∑ h ∈ Finset.Icc 1 H, ‖∑ i ∈ I, (Real.fourierChar (h * x i) : ℂ)‖ / h)

/-- Product of the members of `P` strictly below `z`; sieve applications take `P` prime.
Used in `lem:mean-sieve`. -/
@[blueprint "def_sieve_prime_product"]
def sievePrimeProduct (P : Finset ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ P.filter (fun p : ℕ ↦ (p : ℝ) < z), p

/-- Product of `1 - g p` over the members of `P` in `[w, z)`. Used in `lem:mean-sieve`. -/
@[blueprint "def_sieve_local_product"]
def sieveLocalProduct (P : Finset ℕ) (g : ℕ → ℝ) (w z : ℝ) : ℝ :=
  ∏ p ∈ P.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)

/-- The interval product condition of dimension `κ` with constant `K` (Matomäki, §2).
Used in `lem:mean-sieve`. -/
@[blueprint "def_has_sieve_dimension"]
def HasSieveDimension (P : Finset ℕ) (g : ℕ → ℝ) (κ K : ℝ) : Prop :=
  ∀ w z : ℝ, 2 ≤ w → w < z →
    (sieveLocalProduct P g w z)⁻¹ ≤ (Real.log z / Real.log w) ^ κ * (1 + K / Real.log w)

/-- Number of elements of `A` coprime to the product of the members of `P` below `z`.
Used in `lem:mean-sieve`. -/
@[blueprint "def_sifted_card"]
def siftedCard (A P : Finset ℕ) (z : ℝ) : ℕ :=
  (A.filter fun n ↦ n.Coprime (sievePrimeProduct P z)).card

/-- Absolute remainders for divisors of the sieve product below `Q` (Matomäki, Lemma 2).
These moduli are squarefree when `P` consists of primes. Used in `lem:mean-sieve`. -/
@[blueprint "def_sieve_remainder_sum"]
def sieveRemainderSum (A P : Finset ℕ) (g : ℕ → ℝ) (X Q z : ℝ) : ℝ :=
  ∑ d ∈ (sievePrimeProduct P z).divisors.filter (fun d : ℕ ↦ (d : ℝ) < Q),
    |((A.filter fun n ↦ d ∣ n).card : ℝ) - X * (∏ p ∈ d.primeFactors, g p)|

/-- The Rosser–Iwaniec linear upper sieve at `s = log Q / log z = 2`, with a bounded main-term
coefficient and an absolute sum of remainders (Matomäki, Lemma 2; manuscript `lem:grid`). -/
@[blueprint "thm_ext_matomaki_linear_upper_sieve"]
def MatomakiLinearUpperSieve : Prop :=
  ∀ K : ℝ, 2 ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ z₀ : ℝ, 2 ≤ z₀ ∧
    ∀ (A P : Finset ℕ) (g : ℕ → ℝ) (X z : ℝ), 1 < X → z₀ ≤ z →
      (∀ p ∈ P, p.Prime ∧ 0 < g p ∧ g p < 1) → HasSieveDimension P g 1 K →
      (siftedCard A P z : ℝ) ≤
        C * (X * sieveLocalProduct P g 2 z + sieveRemainderSum A P g X (z ^ 2) z)

/-- The Rosser–Iwaniec half-dimensional lower sieve at `s = log Q / log z = 9/8`, where the
lower sieve function is positive (Matomäki, Lemma 2 and the formula following it; manuscript
`lem:mean-sieve`). Both the positive main-term coefficient and the remainder coefficient are
uniform for a fixed bound `K` in the dimension condition. -/
@[blueprint "thm_ext_matomaki_half_dimensional_lower_sieve"]
def MatomakiHalfDimensionalLowerSieve : Prop :=
  ∀ K : ℝ, 2 ≤ K → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ z₀ : ℝ, 2 ≤ z₀ ∧
    ∀ (A P : Finset ℕ) (g : ℕ → ℝ) (X z : ℝ), 1 < X → z₀ ≤ z →
      (∀ p ∈ P, p.Prime ∧ 0 < g p ∧ g p < 1) → HasSieveDimension P g (1 / 2) K →
      c * X * sieveLocalProduct P g 2 z - C * sieveRemainderSum A P g X (z ^ (9 / 8 : ℝ)) z ≤
        (siftedCard A P z : ℝ)

end PartitionParityEtaPowers.Inputs
