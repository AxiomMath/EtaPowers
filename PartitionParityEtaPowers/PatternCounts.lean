/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import PartitionParityEtaPowers.Counts

/-!
# Parity patterns and primes represented by shifted squares

The final counting arguments use the number of occurrences of a vector, rather than the
number of occurrences of any one of its coordinates.
-/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers

/-- Count primes, not representations, in the dyadic interval (`lem:scaled`). -/
@[blueprint "def_square_prime_count"]
def shiftedSquarePrimeCount (D b c : ℕ) (Y : ℝ) : ℕ :=
  {r : ℕ | r.Prime ∧ Y ≤ r ∧ (r : ℝ) ≤ 2 * Y ∧ ∃ u : ℕ, 0 < u ∧ D * r = b + c ^ 2 * u ^ 2}.ncard

/-- Parity vector of a family of multipliers at a signed index (`cor:patterns`). -/
@[blueprint "def_parity_vector"]
def parityVector {ι : Sort*} (m : ι → ℕ) (n : ℤ) : ι → ZMod 2 :=
  fun i ↦ partCoeff ((m i : ℤ) * n)

/-- Number of occurrences of a vector in the permitted residue class (`cor:patterns`). -/
@[blueprint "def_pattern_count"]
def patternCount {d : ℕ} (g : ℕ) (m : Fin d → ℕ) (v : Fin d → ZMod 2) : ℝ → ℕ :=
  countUpTo fun n ↦ 0 < n ∧ 24 ∣ n + g ∧ parityVector m n = v

/-- There are `d + 1` affinely independent patterns that each occur at least `w` times
at the given cutoff (`cor:patterns`). -/
@[blueprint "def_frequent_patterns"]
def HasFrequentPatterns {d : ℕ} (g : ℕ) (m : Fin d → ℕ) (X w : ℝ) : Prop :=
  ∃ v : Fin (d + 1) → Fin d → ZMod 2, AffineIndependent (ZMod 2) v ∧
    ∀ i, w ≤ patternCount g m (v i) X

end PartitionParityEtaPowers
