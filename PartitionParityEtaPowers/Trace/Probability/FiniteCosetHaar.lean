/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Haar probability on a finite coset -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PartitionParityEtaPowers.Trace

/-- Normalized counting Haar measure on `H` translated to `gH`, used for finite samples
of the coset distribution in `cor:cosetlaw`. -/
@[blueprint "def_trace_finite_coset_haar"]
noncomputable def finiteCosetHaar {G : Type*} [Group G] [Finite G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (H : Subgroup G) (g : G) : Measure G :=
  Measure.map (fun h : H ↦ g * (h : G)) ((Nat.card H : ℝ≥0∞)⁻¹ • Measure.count)

end PartitionParityEtaPowers.Trace
