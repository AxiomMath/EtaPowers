/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Tendsto
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The formal and analytic Euler product -/

public section

open scoped BigOperators Topology

namespace PartitionParityEtaPowers.Shifts

/-- The coefficients of the finite Euler products stabilize to the integral pentagonal series,
whose analytic evaluation is the Euler product on the unit disk (`sec:faber`). -/
@[blueprint "lem_shifts_euler_product"]
theorem shiftsEulerProduct :
    let U := PowerSeries.pentagonalSeries ℤ
    PowerSeries.constantCoeff U = 1 ∧
      (∀ n : ℕ, ∀ᶠ k : ℕ in Filter.atTop,
        PowerSeries.coeff n (∏ r ∈ Finset.range k, (1 - PowerSeries.X ^ (r + 1))) =
          PowerSeries.coeff n U) ∧
      ∀ x : ℂ, ‖x‖ < 1 →
        let factor := fun r : ℕ ↦ 1 - x ^ (r + 1)
        let term := fun n : ℕ ↦ ↑(PowerSeries.coeff n U) * x ^ n
        HasProd factor (∏' r, factor r) ∧
          Summable (fun n ↦ ‖term n‖) ∧ HasSum term (∏' r, factor r) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hzero : pentagonal 0 = 0 := by simp [pentagonal_def]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← hzero,
      PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · intro n
    exact Filter.tendsto_finset_range.eventually
      (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ n)
  · intro x hx
    have hcoeff (n : ℕ) :
        (↑(PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ)) : ℂ) =
          PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ) ∧
        ‖PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ)‖ ≤ 1 := by
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hn
        simp [Int.coe_negOnePow]
      · simp [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn]
    have hcast (n : ℕ) := (hcoeff n).1
    refine ⟨?_, ?_, ?_⟩
    · simpa only [eulerFunction_eq_tprod hx] using hasProd_eulerFunction hx
    · refine (summable_norm_geometric_of_norm_lt_one hx).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [hcast, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff n).2
    · simpa only [hcast, eulerFunction_eq_tprod hx] using hasSum_eulerFunction_pentagonalSeries hx

end PartitionParityEtaPowers.Shifts
