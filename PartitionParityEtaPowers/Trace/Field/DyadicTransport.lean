/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Trace.Field.DyadicFrobeniusCount
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite
import PartitionParityEtaPowers.Inputs.Field
import PartitionParityEtaPowers.Trace.RayClass.Transport

/-! # Transport of dyadic Frobenius counts under field isomorphisms -/

public section

open NumberField
open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- The prime-ideal count in `prop:transfer` is intrinsic to a number-field extension.
Both the base and upper field may be replaced by compatible isomorphic models. -/
@[blueprint "lem_field_dyadic_tower_transport"]
theorem dyadicFrobeniusCount_tower_transport {F L F' L' : Type*}
    [Field F] [Field L] [Field F'] [Field L'] [NumberField F] [NumberField L]
    [NumberField F'] [NumberField L'] [Algebra F L] [Algebra F' L']
    (e : F ≃+* F') (f : L ≃+* L') (hf : ∀ x : F, f (algebraMap F L x) = algebraMap F' L' (e x)) :
    ∃ i : (L ≃ₐ[F] L) ≃* (L' ≃ₐ[F'] L'),
      ∀ (D : Set (L ≃ₐ[F] L)) (Y : ℝ),
        dyadicFrobeniusCount F L D Y = dyadicFrobeniusCount F' L' (i '' D) Y := by
  let i := rayAutEquiv e f hf
  let eO := RingOfIntegers.mapRingEquiv e
  let fO := RingOfIntegers.mapRingEquiv f
  let j := eO.idealComapOrderIso.symm
  let k := fO.idealComapOrderIso.symm
  refine ⟨i, fun D Y ↦ Nat.card_congr (j.toEquiv.subtypeEquiv ?_)⟩
  intro P
  have hnorm : (j P).absNorm = P.absNorm := by
    rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr (Ideal.quotientEquiv P (j P) eO rfl).symm.toEquiv
  change Inputs.IsUnramifiedFrobeniusIn F L D P ∧ _ ↔
    Inputs.IsUnramifiedFrobeniusIn F' L' (i '' D) (j P) ∧ Y ≤ (j P).absNorm ∧
      ((j P).absNorm : ℝ) ≤ 2 * Y
  rw [hnorm]
  apply and_congr_left
  intro _
  unfold Inputs.IsUnramifiedFrobeniusIn
  have hb : j P ≠ ⊥ ↔ P ≠ ⊥ := by rw [← j.map_bot, j.injective.ne_iff]
  rw [hb, and_congr_right_iff]
  intro hP
  change P.IsPrime ∧ _ ↔ (P.map eO).IsPrime ∧ _
  rw [rayInt_map_prime_iff]
  apply and_congr_right
  intro _
  refine and_congr (rayInt_map_unramified_iff e f hf P hP).symm ?_
  rw [k.surjective.exists]
  refine exists_congr fun Q ↦ ?_
  change Q.IsPrime ∧ _ ↔ (Q.map fO).IsPrime ∧ _
  rw [rayInt_map_prime_iff]
  apply and_congr_right
  intro _
  have hu : (k Q).under (𝓞 F') = j (Q.under (𝓞 F)) := rayInt_map_under e f hf Q
  rw [hu]
  change Q.under (𝓞 F) = P ∧ _ ↔ j (Q.under (𝓞 F)) = j P ∧ _
  rw [j.injective.eq_iff]
  apply and_congr_right
  intro _
  -- Transport the existential witness itself; the test set need not be conjugation-stable.
  rw [i.surjective.exists]
  refine exists_congr fun σ ↦ ?_
  exact and_congr i.injective.mem_set_image.symm (rayInt_map_frob_iff e f hf Q σ).symm

end PartitionParityEtaPowers.Trace
