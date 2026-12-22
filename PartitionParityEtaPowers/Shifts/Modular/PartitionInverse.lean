/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PartitionParityEtaPowers.Counts

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.Finset.Range
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Tendsto
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff
import PartitionParityEtaPowers.Shifts.Modular.EulerProduct

/-! # The partition series as a formal inverse -/

public section

namespace PartitionParityEtaPowers.Shifts

open Filter PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology Topology

/-- The inverse of the integral Euler series has the partition numbers as its coefficients
(`sec:faber`). -/
@[blueprint "lem_shifts_partition_inverse"]
theorem shiftsPartitionInverse :
    PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ) 1 =
      PowerSeries.mk (fun n ↦ (partitionNumber n : ℤ)) := by
  let U := pentagonalSeries ℤ
  let P := PowerSeries.mk fun n ↦ (partitionNumber n : ℤ)
  let E (i : ℕ) : PowerSeries ℤ := 1 - X ^ (i + 1)
  let G (i : ℕ) : PowerSeries ℤ := ∑' j : ℕ, X ^ ((i + 1) * j)
  have hP : Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ)) = P := by
    ext n
    simp [P, Nat.Partition.coeff_genFun, partitionNumber]
  have hG : HasProd G P := by
    rw [← hP]
    refine (Nat.Partition.hasProd_genFun (fun _ _ ↦ (1 : ℤ))).congr_fun fun i ↦ ?_
    have hsum : Summable (fun j : ℕ ↦ (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) := by
      simpa only [PowerSeries.smul_eq_C_mul, map_one, one_mul] using
        Nat.Partition.summable_genFun_term (fun _ _ ↦ (1 : ℤ)) i
    dsimp only [G]
    rw [tsum_eq_zero_add' hsum]
    simp only [Nat.mul_zero, pow_zero, PowerSeries.smul_eq_C_mul, map_one, one_mul]
  have hcancel (i : ℕ) : E i * G i = 1 := by
    simp only [E, G, pow_mul]
    exact PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero (by
      simp [pow_succ])
  -- In the coefficientwise topology both sequences of partial products converge.
  have hU : Tendsto (fun k : ℕ ↦ ∏ i ∈ Finset.range k, E i) atTop (𝓝 U) := by
    refine (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).2 fun n ↦ ?_
    exact tendsto_nhds_of_eventually_eq (shiftsEulerProduct.2.1 n)
  have hP' : Tendsto (fun k : ℕ ↦ ∏ i ∈ Finset.range k, G i) atTop (𝓝 P) :=
    (show Tendsto (fun s : Finset ℕ ↦ ∏ i ∈ s, G i) atTop (𝓝 P) from hG).comp
      tendsto_finset_range
  have hUP : U * P = 1 := by
    refine tendsto_nhds_unique_of_forall (hU.mul hP') tendsto_const_nhds fun k ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hcancel i
  change invOfUnit U 1 = P
  calc
    invOfUnit U 1 = invOfUnit U 1 * (U * P) := by rw [hUP, mul_one]
    _ = P := by rw [← mul_assoc, invOfUnit_mul U 1 shiftsEulerProduct.1, one_mul]

end PartitionParityEtaPowers.Shifts
