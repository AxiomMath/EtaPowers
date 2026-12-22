/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.SetNotation

/-!
# Partition counts and their local variants

The partition and comparison counts specialize the generic counting function to real cutoffs.
The ordinary counts include zero, whereas the comparison counts start at the first positive
integer of the specified residue class.
-/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers

/-- The number of partitions of `n`, including the empty partition when `n = 0`
(`th:dilation`). -/
@[blueprint "def_partition_number"]
def partitionNumber (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Number of natural numbers satisfying `P` up to the inclusive cutoff `X` (`th:comparison`). -/
@[blueprint "def_count_up_to"]
def countUpTo {R : Type*} [Semiring R] [PartialOrder R] [FloorSemiring R]
    (P : ℕ → Prop) (X : R) : ℕ :=
  {n : ℕ | (n : R) ≤ X ∧ P n}.ncard

/-- Count of one parity of partition numbers, starting with `p(0)` (`th:dilation`). -/
@[blueprint "def_part_count"]
def partCount (j : ZMod 2) : ℝ → ℕ := countUpTo fun n ↦ (partitionNumber n : ZMod 2) = j

/-- Smaller of the two partition parity counts at the *same* cutoff (`th:dilation`). -/
@[blueprint "def_smaller_count"]
def smallerCount (X : ℝ) : ℕ := min (partCount 0 X) (partCount 1 X)

/-- The parity coefficient at an integer index of the reciprocal eta series; the pole at
`-1` has coefficient one (`lem:dom`, `lem:coeff`). -/
@[blueprint "def_part_coeff"]
def partCoeff (n : ℤ) : ZMod 2 :=
  if -1 ≤ n ∧ 24 ∣ n + 1 then (partitionNumber ((n + 1) / 24).toNat : ZMod 2) else 0

/-- Sum modulo two for a finite set of multipliers (`lem:dom`). -/
@[blueprint "def_delta"]
def delta (F : Finset ℕ) (n : ℤ) : ZMod 2 := ∑ m ∈ F, partCoeff (m * n)

/-- The quadratic symbol in the paper's argument order. At odd primes the Jacobi symbol
is the Legendre symbol (`th:local`). -/
abbrev chi (p : ℕ) (a : ℤ) : ℤ := jacobiSym a p

/-- Multipliers for one comparison (`th:comparison`): a nonempty set of positive
integers, all in the same unit class modulo 24. -/
@[blueprint "def_comparison_data"]
structure ComparisonData where
  /-- Common grade modulo 24. See `sec:reduce`. -/
  g : ℕ
  /-- Multipliers in the comparison. See `sec:reduce`. -/
  F : Finset ℕ
  /-- The common grade is a unit. See `sec:reduce`. -/
  unit_grade : g.Coprime 6
  /-- There is at least one multiplier. See `sec:reduce`. -/
  nonempty : F.Nonempty
  /-- Every multiplier is positive and has the specified grade. See `sec:reduce`. -/
  valid : ∀ m ∈ F, 0 < m ∧ m ≡ g [MOD 24]

/-- The multipliers of a comparison pairwise have rational-square quotients, equivalently
they all share one squarefree part.  This is the hypothesis under which `th:comparison`
gives the full conclusions of `th:dilation` and `th:density` (`lem:squareclass`). -/
@[blueprint "def_square_class"]
def ComparisonData.SquareClass (C : ComparisonData) : Prop :=
  ∀ m ∈ C.F, ∀ n ∈ C.F, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m * a ^ 2 = n * b ^ 2

/-- Local comparison data, including the sign compatibility at valuation zero (`th:local`). -/
@[blueprint "def_local_data"]
structure LocalData extends ComparisonData where
  /-- Primes at which restrictions are imposed. See `th:local`. -/
  S : Finset ℕ
  /-- Prescribed valuations; entries outside `S` are ignored. See `th:local`. -/
  k : ℕ → ℕ
  /-- Prescribed quadratic signs; entries outside `S` are ignored. See `th:local`. -/
  sigma : ℕ → ℤ
  /-- Only primes greater than three are allowed. See `th:local`. -/
  primes : ∀ p ∈ S, p.Prime ∧ 3 < p
  /-- Each prescribed sign is plus or minus one. See `th:local`. -/
  signs : ∀ p ∈ S, sigma p = 1 ∨ sigma p = -1
  /-- Unit multipliers have the opposite sign when the valuation is zero. See `th:local`. -/
  compatible : ∀ p ∈ S, k p = 0 → ∀ m ∈ F, ¬ p ∣ m → chi p m = -sigma p

/-- No restrictions at finite primes (`th:comparison`). -/
def ComparisonData.unrestricted (C : ComparisonData) : LocalData where
  toComparisonData := C
  S := ∅
  k := 0
  sigma := 0
  primes := by simp
  signs := by simp
  compatible := by simp

/-- Admissible positive indices in the specified grade, with the required valuations and
quadratic signs of the negative unit parts (`th:local`). -/
@[blueprint "def_admissible"]
def LocalData.Admissible (C : LocalData) (n : ℕ) : Prop :=
  0 < n ∧ 24 ∣ n + C.g ∧ ∀ p ∈ C.S,
    n.factorization p = C.k p ∧ chi p (-(↑(n / p ^ C.k p) : ℤ)) = C.sigma p

/-- One parity of the local comparison (`th:local`). -/
@[blueprint "def_local_parity"]
def LocalData.parityCount (C : LocalData) (i : ZMod 2) : ℝ → ℕ :=
  countUpTo fun n ↦ C.Admissible n ∧ delta C.F n = i

/-- Smaller of the two comparison counts (`th:local`). -/
@[blueprint "def_local_count"]
def LocalData.count (C : LocalData) (X : ℝ) : ℕ :=
  min (C.parityCount 0 X) (C.parityCount 1 X)

/-- The odd comparison count used after reduction to restricted data (`lem:dom`). -/
abbrev LocalData.oddCount (C : LocalData) : ℝ → ℕ := C.parityCount 1

/-- Restricted data have nonempty prime support, zero valuations, and no multiplier
with a prime divisor outside that support (`lem:dom`). -/
@[blueprint "def_restricted"]
def LocalData.Restricted (C : LocalData) : Prop :=
  C.S.Nonempty ∧ (∀ p ∈ C.S, C.k p = 0) ∧ ∀ m ∈ C.F, m.primeFactors ⊆ C.S

/-- Squarefree modulus of a local comparison (`th:primshift`). -/
@[blueprint "def_modulus"]
def LocalData.M (D : LocalData) : ℕ := D.S.prod id

/-- Simultaneous minimum over a nonempty family of unrestricted comparisons
(`th:comparison`). -/
@[blueprint "def_family_count"]
def familyCount {ι : Sort*} [Nonempty ι] (Cs : ι → ComparisonData) (X : ℝ) : ℕ :=
  ⨅ i, (Cs i).unrestricted.count X

end PartitionParityEtaPowers
