/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Range

/-! # Projection by rational translations -/

@[expose] public section

open scoped BigOperators UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

/-- At positive modulus `m`, the average of the translates by `j/m`, weighted
by the additive character with signed index `-b`. The sum is empty at `m = 0`.
Used in `eq:rankwitness`. -/
@[blueprint "def_rank_residue_projection"]
noncomputable def rankResidueProjection (m : ℕ) (b : ℤ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (j : ℂ) / (m : ℂ))) *
      f (UpperHalfPlane.ofComplex ((z : ℂ) + (j : ℂ) / (m : ℂ)))

end PartitionParityEtaPowers.Shifts
