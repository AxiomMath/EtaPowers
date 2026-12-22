/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Inputs.Effective
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Logic.Small.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import PartitionParityEtaPowers.Trace.Field.DyadicFrobeniusCount
import PartitionParityEtaPowers.Trace.Field.DyadicTransport

/-! # Isomorphism invariance of the effective Chebotarev input -/

public section

namespace PartitionParityEtaPowers.Trace

/-- All number fields have countable underlying sets. Transporting a Galois extension and its
Frobenius subset to equivalent small models allows the effective estimate in `prop:transfer`
to be used independently of the universe levels at which it was supplied. -/
@[blueprint "lem_field_effective_resize"]
theorem effectiveChebotarev_resize.{u, v, w, z} : Inputs.EffectiveChebotarev31Over32.{u, v} →
    Inputs.EffectiveChebotarev31Over32.{w, z} := by
  classical
  rintro ⟨C, hC, h⟩
  refine ⟨C, hC, ?_⟩
  intro F L _ _ _ _ _ _ D hD Y hY
  have : Small.{u} F := small_of_injective (Module.finBasis ℚ F).equivFun.injective
  have : Small.{v} L := small_of_injective (Module.finBasis ℚ L).equivFun.injective
  let F' := Shrink.{u} F
  let L' := Shrink.{v} L
  let e : F ≃+* F' := (Shrink.ringEquiv F).symm
  let f : L ≃+* L' := (Shrink.ringEquiv L).symm
  let : NumberField F' := NumberField.of_ringEquiv F F' e
  let : NumberField L' := NumberField.of_ringEquiv L L' f
  let : Algebra F' L' := ((f.toRingHom.comp (algebraMap F L)).comp e.symm.toRingHom).toAlgebra
  have hf (x : F) : f (algebraMap F L x) = algebraMap F' L' (e x) := by
    change _ = f (algebraMap F L (e.symm (e x)))
    rw [e.symm_apply_apply]
  have : IsGalois F' L' := IsGalois.of_equiv_equiv (f := e) (g := f)
    (RingHom.ext fun x ↦ (hf x).symm)
  obtain ⟨i, hi⟩ := dyadicFrobeniusCount_tower_transport e f hf
  have hD' : ∀ σ ∈ i '' D, ∀ τ : L' ≃ₐ[F'] L', τ * σ * τ⁻¹ ∈ i '' D := by
    rintro _ ⟨σ, hσ, rfl⟩ τ
    obtain ⟨τ, rfl⟩ := i.surjective τ
    exact ⟨τ * σ * τ⁻¹, hD σ hσ τ, by simp⟩
  have htest := h F' L' (i '' D) hD' Y hY
  dsimp only at htest ⊢
  rw [← dyadicFrobeniusCount_eq F' L', ← hi D Y,
    Nat.card_image_of_injective i.injective D, ← Nat.card_congr i.toEquiv,
    ← NumberField.discr_eq_discr_of_ringEquiv L f] at htest
  let eqRat : L ≃ₐ[ℚ] L' := AlgEquiv.ofRingEquiv (f := f) (by simp)
  rw [← eqRat.toLinearEquiv.finrank_eq] at htest
  rwa [← dyadicFrobeniusCount_eq F L]

end PartitionParityEtaPowers.Trace
