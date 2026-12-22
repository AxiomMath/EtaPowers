/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Nat.Prime.Defs
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Core.EtaSupport

/-! # Hecke action on a bounded grade -/

public section

namespace PartitionParityEtaPowers.Trace

/-- The Hecke action preserves the cutoff and multiplies the grade, as used in
`lem:kerthirteen`. -/
@[blueprint "lem_trace_hecke_cutoff"]
theorem etaHecke_map_trunc_le (hDegree : Inputs.EtaMonskyDegreeBound)
    (p A b : ℕ) (hp : p.Prime) (hp₃ : 3 < p) (hb : b.Coprime 6) :
    (etaTrunc A b).map (etaHecke p) ≤ etaTrunc A (p * b % 24) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, hj₀, hjb⟩, rfl⟩
  change etaHecke p (etaSeries ^ (j : ℕ)) ∈ etaTrunc A (p * b % 24)
  have hc : j.val.Coprime 6 := (mod24_coprime j.val).mp (hjb ▸ hb)
  have hgrade : p * j.val % 24 = p * b % 24 := by
    rw [← hjb, Nat.mul_mod_mod]
  have ht := hDegree p j.val hp hp₃ hc
  rw [hgrade] at ht
  refine Submodule.span_mono ?_ ht
  rintro _ ⟨⟨u, hu, hur⟩, rfl⟩
  exact ⟨⟨⟨u.val, lt_of_lt_of_le u.isLt j.isLt⟩, hu, hur⟩, rfl⟩

end PartitionParityEtaPowers.Trace
