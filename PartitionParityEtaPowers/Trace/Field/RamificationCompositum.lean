/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Unramified.Locus

/-! # Finite ramification in subfields and composita -/

public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

private theorem card_inertia_eq_ramificationIdx {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (q : Ideal ℤ) [q.IsMaximal] (P : Ideal (𝓞 K))
    [P.IsPrime] [P.LiesOver q] :
    Nat.card (P.inertia (K ≃ₐ[ℚ] K)) = P.ramificationIdx ℤ := by
  exact (Ideal.card_inertia_eq_ramificationIdxIn (G := K ≃ₐ[ℚ] K) q P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx q P (K ≃ₐ[ℚ] K))

private theorem restrictNormalHom_eq_one_of_unramified {F K : Type*}
    [Field F] [Field K] [NumberField F] [NumberField K] [IsGalois ℚ F]
    [Algebra F K] [IsScalarTower ℚ F K] (q : Ideal ℤ) [q.IsMaximal]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver q] (hF : Algebra.IsUnramifiedIn (𝓞 F) q)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ∈ P.inertia (K ≃ₐ[ℚ] K)) :
    AlgEquiv.restrictNormalHom F σ = 1 := by
  let Q := P.under (𝓞 F)
  have : Q.IsPrime := inferInstanceAs (P.under (𝓞 F)).IsPrime
  have hQq : Q.LiesOver q :=
    ⟨(P.over_def q).trans (Ideal.under_under (A := ℤ) (B := 𝓞 F) P).symm⟩
  have hc : Nat.card (Q.inertia (F ≃ₐ[ℚ] F)) = 1 :=
    (card_inertia_eq_ramificationIdx q Q).trans (hF.ramificationIdx_eq_one hQq)
  have hbot : Q.inertia (F ≃ₐ[ℚ] F) = ⊥ := Subgroup.eq_bot_of_card_eq _ hc
  have hmem : AlgEquiv.restrictNormalHom F σ ∈ Q.inertia (F ≃ₐ[ℚ] F) := by
    rw [Ideal.mem_inertia] at hσ ⊢
    intro x
    change algebraMap (𝓞 F) (𝓞 K) (AlgEquiv.restrictNormalHom F σ • x - x) ∈ P
    rw [map_sub]
    have heq : algebraMap (𝓞 F) (𝓞 K) (AlgEquiv.restrictNormalHom F σ • x) =
        σ • algebraMap (𝓞 F) (𝓞 K) x := by
      apply NumberField.RingOfIntegers.ext
      exact AlgEquiv.restrictNormal_commutes σ F (x : F)
    rw [heq]
    exact hσ _
  rwa [hbot, Subgroup.mem_bot] at hmem

/-- Unramifiedness descends to subfields and is preserved in Galois composita,
as used when constructing the fields for `prop:transfer`. -/
@[blueprint "lem_field_ramification_compositum"]
theorem ramification_subfield_and_compositum {E : Type*} [Field E] [NumberField E]
    {p : ℕ} (hp : p.Prime) :
    (∀ F : IntermediateField ℚ E,
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) →
      Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)})) ∧
    ∀ (F₁ F₂ : IntermediateField ℚ E) [IsGalois ℚ F₁] [IsGalois ℚ F₂],
      IsGalois ℚ (F₁ ⊔ F₂ : IntermediateField ℚ E) ∧
      (Algebra.IsUnramifiedIn (𝓞 F₁) (Ideal.span {(p : ℤ)}) →
        Algebra.IsUnramifiedIn (𝓞 F₂) (Ideal.span {(p : ℤ)}) →
        Algebra.IsUnramifiedIn (𝓞 (F₁ ⊔ F₂ : IntermediateField ℚ E))
          (Ideal.span {(p : ℤ)})) := by
  have : Fact p.Prime := ⟨hp⟩
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : q.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  constructor
  · intro F hE
    change Algebra.IsUnramifiedIn (𝓞 F) q
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro P hP hPq
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 E) P
    have : Q.val.IsPrime := Q.property.1
    have : Q.val.LiesOver P := Q.property.2
    have hQq : Q.val.LiesOver q := Ideal.LiesOver.trans Q.val P q
    have hdvd := Ideal.ramificationIdx_below_dvd (R := ℤ) P Q.val
    rw [hE.ramificationIdx_eq_one hQq] at hdvd
    exact Nat.dvd_one.mp hdvd
  · intro F₁ F₂ hG₁ hG₂
    let K := F₁ ⊔ F₂
    have hK : IsGalois ℚ (F₁ ⊔ F₂ : IntermediateField ℚ E) := by constructor
    refine ⟨hK, ?_⟩
    intro hF₁ hF₂
    change Algebra.IsUnramifiedIn (𝓞 K) q
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro P hP hPq
    rw [← card_inertia_eq_ramificationIdx q P]
    apply (Subgroup.eq_bot_iff_card _).mp
    apply le_antisymm _ bot_le
    intro σ hσ
    rw [Subgroup.mem_bot]
    apply IntermediateField.restrictNormalHomSupProd_injective F₁ F₂
    rw [map_one]
    let : Algebra F₁ K := (IntermediateField.inclusion le_sup_left).toAlgebra
    let : Algebra F₂ K := (IntermediateField.inclusion le_sup_right).toAlgebra
    change (AlgEquiv.restrictNormalHom F₁ σ, AlgEquiv.restrictNormalHom F₂ σ) = (1, 1)
    exact Prod.ext (restrictNormalHom_eq_one_of_unramified q P hF₁ hσ)
      (restrictNormalHom_eq_one_of_unramified q P hF₂ hσ)

end PartitionParityEtaPowers.Trace
