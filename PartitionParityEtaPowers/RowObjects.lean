/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.ShiftObjects

/-!
# Row primes and counts at fixed scales

The two prime sets used to supply inputs are selected from one Frobenius class,
with different local sign conditions. The sieve for the ordinary partition
function can use all primes in the specified grade.
-/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers

/-- The data permitted in `lem:manyinputs`: restricted data with a fixed scale
factor `K ≥ 1`, or the ordinary partition data with `K = 1`. -/
@[blueprint "def_row_admissible"]
def LocalData.RowAdmissible (D : LocalData) (K : ℝ) : Prop :=
  (D.Restricted ∧ 1 ≤ K) ∨ (D.S = ∅ ∧ D.F = {1} ∧ K = 1)

/-- The allowed positive row indices in `lem:manyinputs`. -/
def RowInputIndex (D : LocalData) (t : ℕ) : Prop :=
  0 < t ∧ t ≡ 19 [MOD 24] ∧ ∀ p ∈ D.S, chi p (-(t : ℤ)) = 1

/-- The number `B_ℓ(U)` of inputs of a row in `lem:manyinputs`. In the ordinary
case the divisor sum equals the Faber coefficient by `lem:coeff`. -/
@[blueprint "def_row_input_count"]
def rowInputCount (D : LocalData) (ℓ : ℕ) (U : ℝ) : ℕ :=
  countUpTo (fun t ↦ RowInputIndex D t ∧ shiftDivisorSum D.F ℓ t = 1) U

/-- Prime scale `P` in `lem:manyinputs`, `lem:grid`, and `lem:mean-sieve`. -/
def rowPrimeScale (Z x : ℝ) : ℝ := Z ^ x

/-- Input cutoff `S` in `lem:manyinputs`; use `K = 1` for the ordinary rows. -/
def rowInputScale (K Z x : ℝ) : ℝ := Z / (4 * K * rowPrimeScale Z x)

/-- The primes in the closed dyadic interval satisfying a given selection condition.
Used in `sec:seed`. -/
def dyadicPrimes (A : ℕ → Prop) (V : ℝ) : Finset ℕ := by
  classical
  exact (shiftIntervalPrimes V).filter A

/-- Uniform comparison of a selected prime set's dyadic count with `V / log V`.
Used in `sec:seed`. -/
@[blueprint "def_has_dyadic_prime_supply"]
def HasDyadicPrimeSupply (A : ℕ → Prop) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ V₀ > (1 : ℝ), ∀ V ≥ V₀,
    c * V / Real.log V ≤ (dyadicPrimes A V).card ∧
    ((dyadicPrimes A V).card : ℝ) ≤ C * V / Real.log V

/-- The fixed Galois extension and reference prime for the two prime sets of
`lem:manyinputs`. The prime `alpha` has grade `5g` and does not divide the local modulus. -/
@[blueprint "def_row_prime_class"]
structure RowPrimeClass (D : LocalData) where
  /-- The number field determining the prime sets. See `sec:seed`. -/
  E : Type
  /-- Field structure of the extension. See `sec:seed`. -/
  [field : Field E]
  /-- The extension is finite over the rationals. See `sec:seed`. -/
  [numberField : NumberField E]
  /-- The extension is Galois. See `sec:seed`. -/
  [galois : IsGalois ℚ E]
  /-- The field is unramified at every rational prime greater than three. See `sec:seed`. -/
  unramified : ∀ p : ℕ, p.Prime → 3 < p →
    Algebra.IsUnramifiedIn (NumberField.RingOfIntegers E) (Ideal.span {(p : ℤ)})
  /-- Fixed power of four bounding the eta powers. See `sec:seed`. -/
  L : ℕ
  /-- The scale is at least 16. See `sec:seed`. -/
  large_scale : 16 ≤ L
  /-- The scale is a power of four. See `sec:seed`. -/
  power_scale : IsPowerOfFour L
  /-- Reference prime. See `sec:seed`. -/
  alpha : ℕ
  /-- The reference prime is greater than three. See `sec:seed`. -/
  alpha_prime : alpha.Prime ∧ 3 < alpha
  /-- Grade of the reference prime. See `sec:seed`. -/
  alpha_grade : alpha ≡ 5 * D.g [MOD 24]
  /-- The reference prime does not divide the local modulus. See `sec:seed`. -/
  alpha_unit : ¬ alpha ∣ D.M

attribute [instance] RowPrimeClass.field RowPrimeClass.numberField RowPrimeClass.galois

/-- Belonging to the Frobenius class of the reference prime, expressed using primes
of the ring of integers and conjugate arithmetic Frobenius automorphisms. Used in `sec:seed`. -/
@[blueprint "def_row_same_frobenius"]
def RowPrimeClass.SameFrobenius {D : LocalData} (R : RowPrimeClass D) (p : ℕ) : Prop :=
  let O := NumberField.RingOfIntegers R.E
  ∃ (P Q : Ideal O) (f g : O ≃ₐ[ℤ] O),
    P.IsPrime ∧ Q.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧
    Q.under ℤ = Ideal.span {(R.alpha : ℤ)} ∧
    f.toAlgHom.IsArithFrobAt P ∧ g.toAlgHom.IsArithFrobAt Q ∧ IsConj f g

/-- The Frobenius class determines the grade and agrees with `T_alpha` on the
eta powers in the fixed Hecke space, as in the prime selection for `lem:manyinputs`. -/
@[blueprint "def_row_matches_hecke"]
def RowPrimeClass.MatchesHecke {D : LocalData} (R : RowPrimeClass D) : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → R.SameFrobenius p →
    p ≡ R.alpha [MOD 24] ∧
    ∀ j : ℕ, 0 < j → j < R.L → j.Coprime 6 →
      etaHecke p (etaSeries ^ j) = etaHecke R.alpha (etaSeries ^ j)

/-- Both fixed seeds from the construction of the two prime sets in `lem:manyinputs`,
at the grades and residues obtained by applying `lem:rank`. -/
@[blueprint "def_row_has_seeds"]
def RowPrimeClass.HasSeeds {D : LocalData} (R : RowPrimeClass D) : Prop :=
  let T : HeckeTensor := Finsupp.single (R.alpha, R.alpha) 1
  ∀ i : Fin 2,
    let Ti := if i.val = 0 then T else heckeTensorMul T T
    let h := D.g * R.alpha ^ (i.val + 1)
    ∃ d ∈ shiftIndices R.L (5 * h) D.M 1, ∃ s ∈ shiftIndices R.L (11 * h) D.M 1,
      heckeShiftEntry (heckeTensorMul Ti (heckeTensorCoeff D.F D.S)) R.L d s = 1

/-- The local condition selecting `𝒫` in `lem:manyinputs`. The `dyadicPrimes`
restriction supplies primality. -/
@[blueprint "def_row_prime"]
def RowPrimeClass.RowPrime {D : LocalData} (R : RowPrimeClass D) (p : ℕ) : Prop :=
  3 < p ∧ R.SameFrobenius p ∧ ∀ q ∈ D.S, chi q p = D.sigma q

/-- The local condition selecting `𝒬` in `lem:manyinputs`. The `dyadicPrimes`
restriction supplies primality. -/
@[blueprint "def_aux_prime"]
def RowPrimeClass.SquareClassPrime {D : LocalData} (R : RowPrimeClass D) (p : ℕ) : Prop :=
  3 < p ∧ R.SameFrobenius p ∧ ∀ q ∈ D.S, chi q p = 1

/-- The crude lower bound for a counting function in `cor:crude`. -/
@[blueprint "def_crude_bound"]
def CrudeCountBound (H : ℝ → ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
    c * Z ^ (3 / 4 : ℝ) / (Real.log Z) ^ 4 ≤ (H Z : ℝ)

/-- The two alternatives of `prop:alternative` for a counting function.
The logarithmic branch explicitly requires a nonzero count. -/
@[blueprint "def_alternative_bound"]
def AlternativeCountBound (ρ : ℝ) (H : ℝ → ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ Z₀ > Real.exp 1, ∀ Z ≥ Z₀,
    Z ^ (ρ - C / Real.log (Real.log Z)) ≤ (H Z : ℝ) ∨
    ∃ t ∈ Set.Icc (1 : ℝ) (2 * ρ), 0 < H (Z ^ t) ∧
      3 * t / 4 + (1 - ρ) / 2 - C / Real.log (Real.log Z) ≤
        Real.log (H (Z ^ t) : ℝ) / Real.log Z

/-- The row primes of `lem:grid` and `lem:mean-sieve` before Frobenius selection
in the odd case. -/
def ordinaryRowPrimes (Z x : ℝ) : Finset ℕ :=
  dyadicPrimes (fun ℓ ↦ ℓ ≡ 5 [MOD 24]) (rowPrimeScale Z x)

/-- The affine height `g_ρ(v)` used in `lem:grid`. -/
def gridHeight (ρ v : ℝ) : ℝ := (v + 2 - 2 * ρ) / 4

/-- The conclusion of `lem:interval`: a single cutoff `u₀` from which the lower bound on
`log H(Z^w)` rises with slope `1/2` across the whole interval `[u₀, 2ρ]`, rather than
staying flat as monotonicity alone would give. -/
@[blueprint "def_interval_count_bound"]
def IntervalCountBound (ρ C₃ : ℝ) (H : ℝ → ℕ) : Prop :=
  ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
    let η := C₃ / Real.log (Real.log Z)
    (H Z : ℝ) < Z ^ (ρ - 20 * η) →
      ∃ u₀ ∈ Set.Icc (3 - 2 * ρ) (2 * ρ), ∀ w ∈ Set.Icc u₀ (2 * ρ),
        (w / 2 + gridHeight ρ u₀ - 8 * η) * Real.log Z ≤ Real.log (H (Z ^ w) : ℝ)

/-- Height of the `i`th odd output in `lem:grid`, with zero-based indices. -/
@[blueprint "def_grid_odd_height"]
def gridOddHeight {m : ℕ} (ρ : ℝ) (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  if i.val = 0 then 5 / 4 - ρ
  else gridHeight ρ (v ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩)

/-- The input indices `t` eligible for the sieve of `lem:mean-sieve`. -/
def meanSieveInputs (U : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊U / 4⌋₊).filter fun t ↦ t ≡ 19 [MOD 24]

/-- The column `d` has no prime factor below `Z^θ` and is coprime to every
positive difference on the opposite list in `lem:mean-sieve`. -/
@[blueprint "def_mean_sieve_column"]
def MeanSieveColumn (Z θ : ℝ) (B ℓ d : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ d → Z ^ θ ≤ (p : ℝ)) ∧
  ∀ v : ℕ, 0 < v → v.Coprime 6 → v ^ 2 < B * ℓ → d.Coprime (B * ℓ - v ^ 2)

/-- Count of sieve survivors for the chosen row and input in `lem:mean-sieve`. -/
@[blueprint "def_mean_sieve_count"]
def meanSieveCount (Z θ U : ℝ) (B ℓ t : ℕ) : ℕ :=
  let W := Real.sqrt ((B : ℝ) * U)
  countUpTo (fun u ↦ u ≡ 1 [MOD 6] ∧ W / 3 < (u : ℝ) ∧ (u : ℝ) < W / 2 ∧
    MeanSieveColumn Z θ B ℓ (B * t + u ^ 2)) (W / 2)

/-- The column condition of the revised `lem:mean-sieve`, for restricted data.  The column
`d` has no prime factor below `Z^θ` and is coprime to every positive `j·Bℓ − v²` with `j` a
shift of the data.  `MeanSieveColumn` is the case `Jset = {1}`. -/
@[blueprint "def_mean_sieve_column_restricted"]
def MeanSieveColumnOn (Z θ : ℝ) (Jset : Finset ℕ) (B ℓ d : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ d → Z ^ θ ≤ (p : ℝ)) ∧
  ∀ j ∈ Jset, ∀ v : ℕ, 0 < v → v.Coprime 6 → v ^ 2 < j * B * ℓ →
    d.Coprime (j * B * ℓ - v ^ 2)

/-- The admissible residue classes `κ` modulo `6JM` of the revised `lem:mean-sieve`: every
`u ≡ κ` is `1` modulo `6`, has `J ∣ Bt+u²`, and gives a column prime to `6M`. -/
@[blueprint "def_mean_sieve_class"]
def MeanSieveClass (J M B t κ : ℕ) : Prop :=
  ∀ u : ℕ, u ≡ κ [MOD 6 * J * M] →
    u ≡ 1 [MOD 6] ∧ J ∣ B * t + u ^ 2 ∧ ((B * t + u ^ 2) / J).Coprime (6 * M)

/-- Count of sieve survivors for restricted data: the column is `(Bt+u²)/J` and `u` runs
over one class modulo `6JM`.  `meanSieveCount` is the case `Jset = {1}`, `M = 1`, `κ = 1`. -/
@[blueprint "def_mean_sieve_count_restricted"]
def meanSieveCountOn (Z θ U : ℝ) (Jset : Finset ℕ) (M κ B ℓ t : ℕ) : ℕ :=
  let J := Jset.sup id
  let W := Real.sqrt ((B : ℝ) * U)
  countUpTo (fun u ↦ u ≡ κ [MOD 6 * J * M] ∧ W / 3 < (u : ℝ) ∧ (u : ℝ) < W / 2 ∧
    MeanSieveColumnOn Z θ Jset B ℓ ((B * t + u ^ 2) / J)) (W / 2)

end PartitionParityEtaPowers
