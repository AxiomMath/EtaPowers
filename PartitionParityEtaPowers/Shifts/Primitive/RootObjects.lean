/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-! # Prime-supported parts and signed square-shift roots -/

@[expose] public section

namespace PartitionParityEtaPowers.Shifts

/-- The prime powers of the absolute value of a signed index at the primes in `S`.
The value at zero is one. Used in `eq:primshift`. -/
@[blueprint "def_primitive_supported_part"]
def primitiveSupportedPart (S : Finset ℕ) (t : ℤ) : ℕ :=
  ∏ p ∈ S, p ^ t.natAbs.factorization p

/-- Roots prime to six for which the square shift is bounded and the nonzero signed
difference is a multiple of `N`. The range is empty at zero shift. Used in `eq:primshift`. -/
@[blueprint "def_primitive_bounded_roots"]
def boundedShiftRoots (A N x X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun y ↦
    let t := (x : ℤ) - (A : ℤ) * (y : ℤ) ^ 2
    0 < A ∧ y.Coprime 6 ∧ A * y ^ 2 ≤ X ∧ t ≠ 0 ∧ (N : ℤ) ∣ t

end PartitionParityEtaPowers.Shifts
