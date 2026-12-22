/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/-! # The level-one quotient -/

@[expose] public section

open scoped UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

/-- The quotient of the cube of the normalized Eisenstein series of weight four
by the classical discriminant. Used in `lem:rank`. -/
@[blueprint "def_rank_j_invariant"]
noncomputable def rankJInvariant (z : ℍ) : ℂ :=
  ModularForm.E₄ z ^ 3 / ModularForm.discriminant z

end PartitionParityEtaPowers.Shifts
