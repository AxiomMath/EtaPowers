/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # Local Laurent expansions at infinity -/

@[expose] public section

open scoped UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

/-- An expansion of `f` in `q_w` on some punctured disk around the cusp, with
coefficients indexed by signed integers and bounded below in support. Used in `lem:rank`. -/
@[blueprint "def_rank_laurent_expansion"]
def HasNearLaurentExpansion (w : ℝ) (f : ℍ → ℂ) (A : ℤ → ℂ) : Prop :=
  0 < w ∧ ∃ (a : ℤ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
    (∀ t < a, A t = 0) ∧
    Summable (fun n : ℕ ↦ ‖A (a + (n : ℤ))‖ * ρ ^ (a + (n : ℤ))) ∧
    ∀ z : ℍ, ‖Function.Periodic.qParam w (z : ℂ)‖ < ρ →
      HasSum (fun n : ℕ ↦ A (a + (n : ℤ)) *
        Function.Periodic.qParam w (z : ℂ) ^ (a + (n : ℤ))) (f z)

end PartitionParityEtaPowers.Shifts
