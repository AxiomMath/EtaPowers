/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.LaurentSeries

/-! # Faber polynomial recursion -/

@[expose] public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Shifts

/-- The Faber recursion subtracts lower indexed polynomials with multipliers read from the
nonpositive coefficients of a power of the given Laurent series (`lem:coeff`). -/
@[blueprint "def_integral_faber_polynomial"]
noncomputable def integralFaberPolynomial {R : Type*} [CommRing R]
    (B : LaurentSeries R) : ℕ → Polynomial R
  | 0 => 1
  | n + 1 => Polynomial.X ^ (n + 1) - ∑ j : Fin (n + 1),
      Polynomial.C ((B ^ (n + 1)).coeff (-(j.val : ℤ))) * integralFaberPolynomial B j.val
termination_by n => n
decreasing_by exact j.isLt

end PartitionParityEtaPowers.Shifts
