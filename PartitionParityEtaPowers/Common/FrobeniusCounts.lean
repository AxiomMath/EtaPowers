/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Field
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Conj
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Monoid
import PartitionParityEtaPowers.Common.FrobeniusClassCount
import PartitionParityEtaPowers.Common.RationalFrobenius
import PartitionParityEtaPowers.Common.RationalIdealCount
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount

/-! # Qualitative prime counts in a fixed Galois extension -/

public section

open Filter NumberField.Chebotarev
open scoped NumberField Topology

namespace PartitionParityEtaPowers

private theorem card_eq_sum_class_cards {G : Type*} [Group G] [Finite G] (B : Set G)
    (hB : ∀ σ ∈ B, ∀ τ : G, τ * σ * τ⁻¹ ∈ B) :
    Nat.card B = ∑ C ∈ (ConjClasses.mk '' B).toFinite.toFinset, Nat.card C.carrier := by
  classical
  let T := (ConjClasses.mk '' B).toFinite.toFinset
  have hpre : ConjClasses.mk ⁻¹' (T : Set (ConjClasses G)) = B := by
    ext g
    change (ConjClasses.mk g ∈ (ConjClasses.mk '' B).toFinite.toFinset) ↔ g ∈ B
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨s, hs, hsg⟩
      obtain ⟨t, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hsg)
      exact hB s hs t
    · exact fun hg ↦ ⟨g, hg, rfl⟩
  calc
    Nat.card B = Nat.card (ConjClasses.mk ⁻¹' (T : Set (ConjClasses G))) := by rw [hpre]
    _ = ∑ C ∈ T, Nat.card {g : G // ConjClasses.mk g = C} :=
      Finset.card_preimage_eq_sum_card_image_eq fun _ _ ↦ Set.toFinite _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
        ConjClasses.mem_carrier_iff_mk_eq.symm)

private theorem fixedFieldChebotarev : Inputs.FixedFieldChebotarev := by
  intro K L _ _ _ _ _ _ B hB
  classical
  rw [card_eq_sum_class_cards B hB]
  simpa only [frobeniusPrimeIdealCount_eq_sum, Nat.cast_sum, Finset.sum_div] using
    tendsto_finsetSum (ConjClasses.mk '' B).toFinite.toFinset
      (fun C _ ↦ tendsto_frobeniusPrimeCount K L C)

/-- Fixed-field prime-ideal and rational-prime counts used in `lem:manyinputs`, `thm:toggle`
and `thm:law`. The limit is for a fixed conjugation-stable union, with no field-uniform error. -/
@[blueprint "thm_fixed_field_prime_counts"]
theorem fixedField_frobenius_prime_counts :
    Inputs.FixedFieldChebotarev ∧
      ∀ (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] (B : Set (L ≃ₐ[ℚ] L)),
        (∀ σ ∈ B, ∀ τ : L ≃ₐ[ℚ] L, τ * σ * τ⁻¹ ∈ B) →
        Tendsto (fun X : ℝ ↦
          (countUpTo (fun p ↦ p.Prime ∧
            Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) ∧
            ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧
              ∃ σ ∈ B, IsArithFrobAt ℤ σ P) X : ℝ) / (X / Real.log X)) atTop
          (𝓝 ((Nat.card B : ℝ) / Nat.card (L ≃ₐ[ℚ] L))) := by
  refine ⟨fixedFieldChebotarev, ?_⟩
  intro L _ _ _ B hB
  refine (fixedFieldChebotarev ℚ L B hB).congr fun X ↦ ?_
  apply congrArg (fun n : ℕ ↦ (n : ℝ) / (X / Real.log X))
  rw [Inputs.frobeniusPrimeIdealCount, rationalPrimeIdealCount_eq _ (fun _ h ↦ ⟨h.1, h.2.1⟩)]
  congr 1
  funext p
  exact propext (and_congr_right fun hp ↦ isUnramifiedFrobeniusIn_rat_iff L B p hp)

end PartitionParityEtaPowers
