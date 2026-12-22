/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.SetTheory.Cardinal.Finite
public import PartitionParityEtaPowers.Inputs.Field

/-! # The dyadic Frobenius count -/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- The count in `eq:chebeffective`: unramified nonzero prime ideals of norm in `[Y, 2Y]`
whose arithmetic Frobenius has a representative in `D`. -/
@[blueprint "def_field_dyadic_frobenius_count"]
noncomputable def dyadicFrobeniusCount (F E : Type*) [Field F] [Field E] [NumberField F]
    [NumberField E] [Algebra F E] (D : Set (E ≃ₐ[F] E)) (Y : ℝ) : ℕ :=
  Nat.card {P : Ideal (𝓞 F) //
    Inputs.IsUnramifiedFrobeniusIn F E D P ∧ Y ≤ (P.absNorm : ℝ) ∧ (P.absNorm : ℝ) ≤ 2 * Y}

/-- The dyadic count agrees with the prime-ideal count in the effective input used for
`prop:transfer`. -/
theorem dyadicFrobeniusCount_eq (F E : Type*) [Field F] [Field E] [NumberField F]
    [NumberField E] [Algebra F E] (D : Set (E ≃ₐ[F] E)) (Y : ℝ) :
    dyadicFrobeniusCount F E D Y = Nat.card {P : Ideal (𝓞 F) //
      P ≠ ⊥ ∧ P.IsPrime ∧ Y ≤ (P.absNorm : ℝ) ∧ (P.absNorm : ℝ) ≤ 2 * Y ∧
      Algebra.IsUnramifiedIn (𝓞 E) P ∧ ∃ Q : Ideal (𝓞 E), Q.IsPrime ∧ Q.under (𝓞 F) = P ∧
        ∃ σ ∈ D, (NumberField.RingOfIntegers.mapAlgHom σ).IsArithFrobAt Q} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro P
  unfold Inputs.IsUnramifiedFrobeniusIn
  tauto

end PartitionParityEtaPowers.Trace
