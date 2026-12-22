/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Integral Laurent series for the level-nine quotient -/

@[expose] public section

namespace PartitionParityEtaPowers.Shifts

/-- The integral Laurent series of `H₉` at infinity, formed from the Euler product and the
weight-four Eisenstein coefficients (`lem:coeff`). -/
@[blueprint "def_level_nine_series"]
noncomputable def levelNineSeries : LaurentSeries ℤ :=
  let E : PowerSeries ℤ := PowerSeries.mk fun n ↦
    if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)
  let U : PowerSeries ℤ := PowerSeries.pentagonalSeries ℤ
  let V := PowerSeries.invOfUnit (U.expand 3 (by decide)) 1
  HahnSeries.single (-1 : ℤ) 1 *
    algebraMap (PowerSeries ℤ) (LaurentSeries ℤ) (E.expand 3 (by decide) * V ^ 8)

end PartitionParityEtaPowers.Shifts
