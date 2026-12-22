/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! # Squarefree local root multiplicities -/

@[expose] public section

open scoped BigOperators

namespace PartitionParityEtaPowers

/-- Product of local root multiplicities for the odd squarefree moduli in `lem:scaled`. -/
@[blueprint "def_uniform_roots"]
def scaledRootNumber (b d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, (1 + jacobiSym (-(4 * (b : ℤ))) p).natAbs

end PartitionParityEtaPowers
