/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # Analytic meaning of integral Laurent expansions -/

@[expose] public section

open scoped UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

/-- The integral Laurent series `A` represents `f` in the width-one cusp parameter on the
whole punctured unit disk. Its support is bounded below by the Laurent series type; the
analytic assertion requires absolute summability and identifies the sum at each point.
Used in `lem:coeff`. -/
def HasIntegralLaurentExpansion (f : ℍ → ℂ) (A : LaurentSeries ℤ) : Prop :=
  ∀ z : ℍ,
    let term := fun t : ℤ ↦ (A.coeff t : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ t
    Summable (fun t ↦ ‖term t‖) ∧ HasSum term (f z)

end PartitionParityEtaPowers.Shifts
