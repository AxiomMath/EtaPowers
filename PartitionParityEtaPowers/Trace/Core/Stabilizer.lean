/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Translation stabilizers of class functions -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

variable {G A : Type*} [Group G]

/-- The subgroup of left translations preserving `s` at every argument.
Used for the reduced trace in `sec:translation`. -/
@[blueprint "def_trace_stabilizer"]
def translationStabilizer (s : G → A) : Subgroup G where
  carrier := {u | ∀ v, s (u * v) = s v}
  one_mem' v := by rw [one_mul]
  mul_mem' hu hv w := by rw [mul_assoc, hu, hv]
  inv_mem' {u} hu v := by
    simpa only [mul_inv_cancel_left] using (hu (u⁻¹ * v)).symm

/-- A group element belongs to the stabilizer exactly when left translation preserves every
value of `s`. Used in `sec:translation`. -/
@[simp]
theorem mem_translationStabilizer {s : G → A} {u : G} :
    u ∈ translationStabilizer s ↔ ∀ v, s (u * v) = s v :=
  Iff.rfl

/-- The translation stabilizer of a cyclic class function is normal. Used in `sec:translation`. -/
theorem translationStabilizer_normal (s : G → A) (hs : ∀ u v, s (u * v) = s (v * u)) :
    (translationStabilizer s).Normal where
  conj_mem u hu w := by
    rw [mem_translationStabilizer] at hu ⊢
    intro v
    calc
      s (w * u * w⁻¹ * v) = s (w * (u * (w⁻¹ * v))) := by simp only [mul_assoc]
      _ = s (u * (w⁻¹ * v) * w) := hs _ _
      _ = s (w⁻¹ * v * w) := by rw [mul_assoc, hu]
      _ = s v := by rw [mul_assoc, hs w⁻¹, mul_inv_cancel_right]

end PartitionParityEtaPowers.Trace
