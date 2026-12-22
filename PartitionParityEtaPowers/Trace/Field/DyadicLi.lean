/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The dyadic logarithmic integral -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- The integral of `1 / log t` over `[Y, 2 * Y]`, used for the main term in
`eq:chebeffective`. -/
@[blueprint "def_field_dyadic_li"]
noncomputable def dyadicLi (Y : ℝ) : ℝ :=
  ∫ t in Y..(2 * Y), (Real.log t)⁻¹

end PartitionParityEtaPowers.Trace
