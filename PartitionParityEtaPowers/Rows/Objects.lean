/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects

/-! # Finite configurations in the row and column counts -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows


/-- Ordered pairs of row primes with their auxiliary primes, after both sign tests
in `lem:manyinputs`. The two first coordinates are rows, the last two auxiliaries. -/
@[blueprint "def_rows_tuples"]
def tuples (A T J : Finset ℕ) (a b : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := by
  classical
  exact ((A ×ˢ A) ×ˢ (T ×ˢ T)).filter fun z ↦
    z.2.1 ≠ z.2.2 ∧ ∀ j ∈ J, chi z.2.1 (j * b * z.1.2 * z.2.2 : ℕ) = -1 ∧
      chi z.2.2 (j * a * z.1.1 * z.2.1 : ℕ) = -1

/-- Possible outputs of one tuple when either list of the shift identity
is used in `lem:manyinputs`. -/
@[blueprint "def_rows_hit"]
def Hits (z : (ℕ × ℕ) × (ℕ × ℕ)) (k t L a b : ℕ) (J : Finset ℕ) : Prop :=
  let side (l l' r r' A B : ℕ) : Prop := k = l ∧ ∃ j ∈ J, ∃ u > 0, ∃ e : ℕ,
    0 < e ∧ e ∣ A ∧ L * u ^ 2 < j * B * l' * r' ∧
    e ∣ j * B * l' * r' - L * u ^ 2 ∧ t = A / e * r * ((j * B * l' * r' - L * u ^ 2) / e)
  side z.1.1 z.1.2 z.2.1 z.2.2 a b ∨ side z.1.2 z.1.1 z.2.2 z.2.1 b a

/-- Every-subset estimate of `lem:manyinputs`, with the row exponent fixed. -/
@[blueprint "def_rows_uniform_at"]
def UniformAt (D : LocalData) (K : ℝ) (R : RowPrimeClass D) (x : ℝ) : Prop :=
  ∀ κ C₂ : ℝ, 0 < κ → 0 < C₂ → ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
    ∀ δ : ℝ, (Real.log Z) ^ (-C₂) ≤ δ → δ ≤ 1 →
      ∀ A : Finset ℕ, A ⊆ dyadicPrimes R.RowPrime (rowPrimeScale Z x) →
        κ * rowPrimeScale Z x / Real.log Z ≤ (A.card : ℝ) →
          c * (δ * Z) ^ (3 / 4 : ℝ) / (Real.log Z) ^ 4 ≤
            ((∑ ℓ ∈ A, rowInputCount D ℓ (δ * rowInputScale K Z x) : ℕ) : ℝ)

/-- On the cutoffs used in `lem:manyinputs`, the single factor `(δ Z)^(3/4)`
can equivalently be written as the product of the two powers. -/
theorem uniformAt_iff_factored (D : LocalData) (K : ℝ) (R : RowPrimeClass D) (x : ℝ) :
    UniformAt D K R x ↔
      ∀ κ C₂ : ℝ, 0 < κ → 0 < C₂ → ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
        ∀ δ : ℝ, (Real.log Z) ^ (-C₂) ≤ δ → δ ≤ 1 →
          ∀ A : Finset ℕ, A ⊆ dyadicPrimes R.RowPrime (rowPrimeScale Z x) →
            κ * rowPrimeScale Z x / Real.log Z ≤ (A.card : ℝ) →
              c * δ ^ (3 / 4 : ℝ) * Z ^ (3 / 4 : ℝ) / (Real.log Z) ^ 4 ≤
                ((∑ ℓ ∈ A, rowInputCount D ℓ (δ * rowInputScale K Z x) : ℕ) : ℝ) := by
  constructor <;> intro h κ C₂ hκ hC₂
  all_goals
    obtain ⟨c, hc, Z₀, hz, H⟩ := h κ C₂ hκ hC₂
    refine ⟨c, hc, Z₀, hz, ?_⟩
    intro Z hZ δ hδ hδ' A hA hA'
    have hZ' : 1 < Z := hz.trans_le hZ
    have hδ₀ : 0 ≤ δ := (Real.rpow_nonneg (Real.log_pos hZ').le _).trans hδ
    simpa only [Real.mul_rpow hδ₀ (zero_le_one.trans hZ'.le), mul_assoc] using
      H Z hZ δ hδ hδ' A hA hA'

/-- Common cutoff and height inequalities used in `prop:alternative`. The coefficient
in the bound for the number of rows is supplied before the cutoff. -/
@[blueprint "def_rows_plateau"]
def Plateau (D : LocalData) (K : ℝ) (R : RowPrimeClass D) (x Z η c U h : ℝ)
    (A : Finset ℕ) : Prop :=
  A ⊆ dyadicPrimes R.RowPrime (rowPrimeScale Z x) ∧
    c * η ^ 2 * rowPrimeScale Z x / Real.log Z ≤ (A.card : ℝ) ∧
    rowInputScale K Z x * (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ) ≤ U ∧ U ≤ rowInputScale K Z x ∧
    3 / 4 - x - 2 * η ≤ h ∧ h ≤ 1 / 2 - 10 * η ∧
    ∀ ℓ ∈ A, Z ^ (h - η) ≤ (rowInputCount D ℓ (U / 4) : ℝ) ∧
      (rowInputCount D ℓ U : ℝ) ≤ Z ^ (h + η)

/-- Columns carrying an admissible argument on the opposite list, with the common divisor
of the two factors restricted to `Es`.  `prop:alternative` must retain every divisor, since
a divisor `e` moves the argument from `Z^v` to `Z^v/e²`; the sieved columns of
`lem:interval` have no common divisor at all, so there `Es` is `{1}`. -/
@[blueprint "def_rows_forced_on"]
def forcedOn (D : LocalData) (A : Finset ℕ) (B : ℕ) (U : ℝ) (Es : ℕ → Prop) :
    Finset (ℕ × ℕ) := by
  classical
  let cut := B * U / (2 * shiftBound D.F D.S)
  exact (A ×ˢ Finset.Icc 1 ⌊cut⌋₊).filter fun ls ↦ (ls.2 : ℝ) < cut ∧
    ∃ j ∈ shiftSet D.F D.S, ∃ v ∈ squareShiftRoots 1 (j * B * ls.1) D.M,
      let m := j * B * ls.1 - v ^ 2
      ∃ e ∈ (ls.2.gcd m).divisors, Es e ∧
        let n := ls.2 * m / e ^ 2
        D.Admissible n ∧ delta D.F n = 1

theorem mem_forcedOn {D : LocalData} {A : Finset ℕ} {B : ℕ} {U : ℝ} {Es : ℕ → Prop}
    {ls : ℕ × ℕ} :
    ls ∈ forcedOn D A B U Es ↔
      ((ls.1 ∈ A ∧ 1 ≤ ls.2 ∧ ls.2 ≤ ⌊(B : ℝ) * U / (2 * shiftBound D.F D.S)⌋₊) ∧
        (ls.2 : ℝ) < (B : ℝ) * U / (2 * shiftBound D.F D.S) ∧
        ∃ j ∈ shiftSet D.F D.S, ∃ v ∈ squareShiftRoots 1 (j * B * ls.1) D.M,
          ∃ e ∈ (ls.2.gcd (j * B * ls.1 - v ^ 2)).divisors, Es e ∧
            D.Admissible (ls.2 * (j * B * ls.1 - v ^ 2) / e ^ 2) ∧
            delta D.F ((ls.2 * (j * B * ls.1 - v ^ 2) / e ^ 2 : ℕ) : ℤ) = 1) := by
  classical
  simp only [forcedOn, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

/-- Columns carrying an admissible argument on the opposite list in `prop:alternative`.
The bound on `s` uses the largest shift, and no common divisor is excluded. -/
@[blueprint "def_rows_forced"]
def forced (D : LocalData) (A : Finset ℕ) (B : ℕ) (U : ℝ) : Finset (ℕ × ℕ) :=
  forcedOn D A B U fun _ ↦ True

/-- The sieved columns of `lem:interval`: the two factors are coprime, so the divisor sum
defining `H_F(s,m)` has the single term `Δ_F(sm)`. -/
@[blueprint "def_rows_forced_coprime"]
def forcedCoprime (D : LocalData) (A : Finset ℕ) (B : ℕ) (U : ℝ) : Finset (ℕ × ℕ) :=
  forcedOn D A B U fun e ↦ e = 1

/-- The forced columns grow with the row set. -/
@[blueprint "lem_rows_forced_on_mono"]
theorem forcedOn_subset_of_subset {D : LocalData} {A A' : Finset ℕ} {B : ℕ} {U : ℝ}
    (Es : ℕ → Prop) [DecidablePred Es] (hA : A' ⊆ A) :
    forcedOn D A' B U Es ⊆ forcedOn D A B U Es := by
  classical
  intro ls hls
  rw [mem_forcedOn] at hls ⊢
  exact ⟨⟨hA hls.1.1, hls.1.2⟩, hls.2⟩

theorem forcedCoprime_subset_forced (D : LocalData) (A : Finset ℕ) (B : ℕ) (U : ℝ) :
    forcedCoprime D A B U ⊆ forced D A B U := by
  intro ls hls
  obtain ⟨hmem, hcut, j, hj, v, hv, e, he, _, hadm, hpar⟩ := mem_forcedOn.mp hls
  exact mem_forcedOn.mpr ⟨hmem, hcut, j, hj, v, hv, e, he, trivial, hadm, hpar⟩

end PartitionParityEtaPowers.Rows
