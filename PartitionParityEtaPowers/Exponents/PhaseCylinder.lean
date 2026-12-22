/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-! # Binary observations of the eight-fold circle map -/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

/-- Binary observations of the eight-fold circle map (`lem:grid`). -/
@[blueprint "def_phase_cylinder"]
def phaseCylinder {k : ℕ} (a : Fin k → Bool) : Set ℝ :=
  {s ∈ Set.Ico 0 1 | ∀ i : Fin k, (a i = true ↔
    Int.fract ((8 : ℝ) ^ (i : ℕ) * s) ∈ Set.Ico (1 / 6) (5 / 6))}

end PartitionParityEtaPowers.Exponents
