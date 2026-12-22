/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Algebra.Algebra.Tower
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.SetTheory.Cardinal.Finite

/-! # Composita with disjoint ramification support -/

public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- Galois number fields with disjoint finite ramification are linearly disjoint over `ℚ`,
and restriction identifies the compositum group with the product. Used in `prop:transfer`. -/
@[blueprint "lem_field_disjoint_compositum"]
theorem disjoint_compositum {E : Type*} [Field E] [NumberField E]
    (F₁ F₂ : IntermediateField ℚ E) [IsGalois ℚ F₁] [IsGalois ℚ F₂]
    (h : ∀ p : ℕ, p.Prime →
      Algebra.IsUnramifiedIn (𝓞 F₁) (Ideal.span {(p : ℤ)}) ∨
      Algebra.IsUnramifiedIn (𝓞 F₂) (Ideal.span {(p : ℤ)})) :
    F₁ ⊓ F₂ = ⊥ ∧ F₁.LinearDisjoint F₂ ∧
      Function.Bijective (IntermediateField.restrictNormalHomSupProd F₁ F₂) := by
  have unramified_below {F L : IntermediateField ℚ E} (hFL : F ≤ L) (q : Ideal ℤ)
      (hL : Algebra.IsUnramifiedIn (𝓞 L) q) : Algebra.IsUnramifiedIn (𝓞 F) q := by
    let : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
    have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro P hP hPq
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) P
    have hQq : Q.val.LiesOver q := Ideal.LiesOver.trans Q.val P q
    have hdvd := Ideal.ramificationIdx_below_dvd (R := ℤ) P Q.val
    rw [hL.ramificationIdx_eq_one hQq] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hInf : F₁ ⊓ F₂ = ⊥ := by
    apply IntermediateField.finrank_eq_one_iff.mp
    by_contra hn
    obtain ⟨p, hp, hRam⟩ := NumberField.exists_not_isUnramifiedIn
      (𝒪 := 𝓞 (F₁ ⊓ F₂ : IntermediateField ℚ E)) hn
    rcases h p hp with h₁ | h₂
    · exact hRam (unramified_below inf_le_left _ h₁)
    · exact hRam (unramified_below inf_le_right _ h₂)
  have hDisj := IntermediateField.LinearDisjoint.of_inf_eq_bot hInf
  have : IsGalois ℚ (F₁ ⊔ F₂ : IntermediateField ℚ E) := ⟨⟩
  refine ⟨hInf, hDisj, (Nat.bijective_iff_injective_and_card _).mpr
    ⟨IntermediateField.restrictNormalHomSupProd_injective F₁ F₂, ?_⟩⟩
  rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank, hDisj.finrank_sup]

end PartitionParityEtaPowers.Trace
