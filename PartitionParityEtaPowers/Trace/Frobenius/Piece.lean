/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import PartitionParityEtaPowers.Inputs.Hecke

/-! # Coefficient grades in the completed Hecke algebra -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

open Inputs

/-- The coefficient grade from `eq:grades` in `sec:translation`. In the basis
`(1, Z_λ)` the coordinates of `a` are `a.fst - λ * a.snd` and `a.snd`.
At exponents `(i,j)` the first coordinate has multiplier `7^i * 13^j` and the
second has multiplier `5 * 7^i * 13^j`. Only coefficients of grade `b` may be nonzero. -/
@[blueprint "def_trace_piece"]
def tracePiece (l : EtaHeckeR) (b : (ZMod 24)ˣ) : Submodule (ZMod 2) EtaHeckeCompleted where
  carrier := {a | ∀ n : Fin 2 →₀ ℕ,
    ((7 : ZMod 24) ^ n 0 * 13 ^ n 1 ≠ (b : ZMod 24) →
      MvPowerSeries.coeff n (a.fst - l * a.snd) = 0) ∧
    ((5 : ZMod 24) * 7 ^ n 0 * 13 ^ n 1 ≠ (b : ZMod 24) →
      MvPowerSeries.coeff n a.snd = 0)}
  zero_mem' := by simp
  add_mem' ha hb := by
    intro n
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, mul_add,
        add_sub_add_comm, map_add, (ha n).1 h, (hb n).1 h, add_zero]
    · simp only [TrivSqZeroExt.snd_add, map_add, (ha n).2 h, (hb n).2 h, add_zero]
  smul_mem' r a ha := by
    intro n
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change MvPowerSeries.coeff n (r • a.fst - l * (r • a.snd)) = 0
      rw [mul_smul_comm, ← smul_sub, map_smul, (ha n).1 h, smul_zero]
    · change MvPowerSeries.coeff n (r • a.snd) = 0
      rw [map_smul, (ha n).2 h, smul_zero]

end PartitionParityEtaPowers.Trace
