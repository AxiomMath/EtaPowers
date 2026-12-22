/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.Inputs.Field
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import PartitionParityEtaPowers.Common.RationalFrobenius

/-! # Cyclotomic arithmetic Frobenius over the rationals -/

public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

private theorem ratIdeal_eq_span_of_prime_absNorm {I : Ideal (𝓞 ℚ)} {p : ℕ}
    (hp : p.Prime) (hIp : I.absNorm = p) : I = Ideal.span {(p : 𝓞 ℚ)} := by
  have h := Ideal.span_singleton_absNorm (I := I) (hIp.symm ▸ hp)
  have he : algebraMap ℤ (𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm.toRingHom := Subsingleton.elim _ _
  rw [hIp, he] at h
  have hm := congrArg (Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom) h
  have hmap : Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom
      (Ideal.comap Rat.ringOfIntegersEquiv.symm.toRingHom I) = I :=
    Ideal.map_comap_eq_self_of_equiv Rat.ringOfIntegersEquiv.symm I
  rw [Ideal.map_span, Set.image_singleton, map_natCast, hmap] at hm
  exact hm.symm

private theorem ringOfIntegers_finite_quotient_of_under_span {E : Type*} [Field E] [NumberField E]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 E)} (hP : P.under ℤ = Ideal.span {(p : ℤ)}) :
    Finite (𝓞 E ⧸ P) := by
  apply Ring.HasFiniteQuotients.finiteQuotient
  intro h
  have hm : (p : ℤ) ∈ P.under ℤ := hP ▸ Ideal.subset_span (Set.mem_singleton _)
  change algebraMap ℤ (𝓞 E) (p : ℤ) ∈ P at hm
  rw [map_natCast, h, Ideal.mem_bot] at hm
  exact hp.ne_zero (Nat.cast_eq_zero.mp hm)

private theorem arithFrob_eq_at_unramified_rat_prime {E : Type*} [Field E] [NumberField E]
    [IsGalois ℚ E] {p : ℕ} {P : Ideal (𝓞 E)} [P.IsPrime]
    (hp : Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}))
    (hP : P.under ℤ = Ideal.span {(p : ℤ)}) {σ τ : E ≃ₐ[ℚ] E}
    (hσ : IsArithFrobAt ℤ σ P) (hτ : IsArithFrobAt ℤ τ P) : σ = τ := by
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hP.symm⟩
  let : Algebra.IsUnramifiedAt ℤ P := hp P inferInstance inferInstance
  have h : MulSemiringAction.toAlgHom ℤ (𝓞 E) σ = MulSemiringAction.toAlgHom ℤ (𝓞 E) τ :=
    AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ (Ideal.primeCompl_le_nonZeroDivisors P)
  have hE : σ.toRingEquiv.toRingHom = τ.toRingEquiv.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 E)
    intro x
    exact congrArg (fun z : 𝓞 E ↦ (z : E)) (DFunLike.congr_fun h x)
  apply AlgEquiv.ext
  intro x
  have hx := DFunLike.congr_fun hE x
  exact hx

/-- Cyclotomic degree, ramification, and arithmetic Frobenius, with the rational-prime
interpretation of the count over `ℚ` used in `prop:transfer`. -/
@[blueprint "lem_field_cyclotomic"]
theorem field_cyclotomic (m : ℕ) [NeZero m] {E : Type*} [Field E] [NumberField E]
    [IsGalois ℚ E] (C : IntermediateField ℚ E) [IsCyclotomicExtension {m} ℚ C] :
    letI : IsGalois ℚ C := IsCyclotomicExtension.isGalois {m} ℚ C
    IsGalois ℚ C ∧ Module.finrank ℚ C = m.totient ∧
      (∀ (ζ : C), IsPrimitiveRoot ζ m → ∀ σ : C ≃ₐ[ℚ] C,
        σ ζ = ζ ^ (IsCyclotomicExtension.Rat.galEquivZMod m C σ : ZMod m).val) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ m →
        Algebra.IsUnramifiedIn (𝓞 C) (Ideal.span {(p : ℤ)})) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ m →
        Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) →
        ∀ (P : Ideal (𝓞 E)) (σ : E ≃ₐ[ℚ] E), P.IsPrime →
          P.under ℤ = Ideal.span {(p : ℤ)} → IsArithFrobAt ℤ σ P →
          (IsCyclotomicExtension.Rat.galEquivZMod m C
            (AlgEquiv.restrictNormalHom C σ) : ZMod m) = p) ∧
      (∀ p : ℕ, p.Prime →
        (Ideal.span {(p : 𝓞 ℚ)}).absNorm = p ∧
        (∀ I : Ideal (𝓞 ℚ), I.IsPrime → I.absNorm = p → I = Ideal.span {(p : 𝓞 ℚ)}) ∧
        ∀ D : Set (E ≃ₐ[ℚ] E), (∀ σ ∈ D, ∀ τ : E ≃ₐ[ℚ] E, τ * σ * τ⁻¹ ∈ D) →
          (Inputs.IsUnramifiedFrobeniusIn ℚ E D (Ideal.span {(p : 𝓞 ℚ)}) ↔
            Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) ∧
            ∃ (P : Ideal (𝓞 E)) (σ : E ≃ₐ[ℚ] E), P.IsPrime ∧
              P.under ℤ = Ideal.span {(p : ℤ)} ∧ σ ∈ D ∧ IsArithFrobAt ℤ σ P) ∧
          (∀ (P Q : Ideal (𝓞 E)) (σ τ : E ≃ₐ[ℚ] E),
            Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) →
            P.IsPrime → Q.IsPrime → P.under ℤ = Ideal.span {(p : ℤ)} →
            Q.under ℤ = Ideal.span {(p : ℤ)} → IsArithFrobAt ℤ σ P → IsArithFrobAt ℤ τ Q →
            (σ ∈ D ↔ τ ∈ D))) := by
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {m} ℚ C
  let : NumberField C := IsCyclotomicExtension.numberField {m} ℚ C
  have hpower (ζ : C) (hζ : IsPrimitiveRoot ζ m) (σ : C ≃ₐ[ℚ] C) :
      σ ζ = ζ ^ (IsCyclotomicExtension.Rat.galEquivZMod m C σ : ZMod m).val := by
    have h := IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq m C σ
      hζ.toInteger_isPrimitiveRoot.pow_eq_one
    exact congrArg (fun z : 𝓞 C ↦ (z : C)) h
  refine ⟨inferInstance, IsCyclotomicExtension.Rat.finrank m C, hpower, ?_, ?_, ?_⟩
  · intro p hp hpm
    apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
    intro P _ hP
    let : Fact p.Prime := ⟨hp⟩
    let := hP
    exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := m) (p := p) C P hpm
  · intro p _ hpm _ P σ _ hP hσ
    let ζ := IsCyclotomicExtension.zeta m ℚ C
    have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ C
    have hz : IsPrimitiveRoot (algebraMap C E ζ) m := hζ.map_of_injective (algebraMap C E).injective
    have hm : (m : 𝓞 E) ∉ P := by
      have h : (m : ℤ) ∉ P.under ℤ := by
        rw [hP, Ideal.mem_span_singleton]
        exact fun h ↦ hpm (by simpa using Int.natCast_dvd.mp h)
      change algebraMap ℤ (𝓞 E) (m : ℤ) ∉ P at h
      simpa only [map_natCast] using h
    have hζFrob := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ
      hz.toInteger_isPrimitiveRoot.pow_eq_one hm
    have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by rw [hP, Int.card_ideal_quot]
    rw [hcard] at hζFrob
    have hrestrict : σ.restrictNormal C ζ = ζ ^ p := by
      apply (algebraMap C E).injective
      rw [AlgEquiv.restrictNormal_commutes, map_pow]
      exact congrArg (fun z : 𝓞 E ↦ (z : E)) hζFrob
    apply ZMod.val_injective m
    apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    calc
      _ = σ.restrictNormal C ζ := (hpower ζ hζ (σ.restrictNormal C)).symm
      _ = ζ ^ p := hrestrict
      _ = ζ ^ (p : ZMod m).val := by
        rw [ZMod.val_natCast, ← IsPrimitiveRoot.iff_orderOf.mp hζ, pow_mod_orderOf]
  · intro p hp
    refine ⟨?_, fun I _ hIp ↦ ratIdeal_eq_span_of_prime_absNorm hp hIp, ?_⟩
    · rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]
    · intro D hD
      refine ⟨?_, ?_⟩
      · rw [isUnramifiedFrobeniusIn_rat_iff E D p hp]
        constructor
        · rintro ⟨h, P, hP, hPZ, σ, hσD, hσ⟩
          exact ⟨h, P, σ, hP, hPZ, hσD, hσ⟩
        · rintro ⟨h, P, σ, hP, hPZ, hσD, hσ⟩
          exact ⟨h, P, hP, hPZ, σ, hσD, hσ⟩
      · intro P Q σ τ hur hP hQ hPZ hQZ hσ hτ
        let : P.IsPrime := hP
        let : Q.IsPrime := hQ
        let : Finite (𝓞 E ⧸ P) := ringOfIntegers_finite_quotient_of_under_span hp hPZ
        let : Finite (𝓞 E ⧸ Q) := ringOfIntegers_finite_quotient_of_under_span hp hQZ
        have hs : σ = arithFrobAt ℤ (E ≃ₐ[ℚ] E) P :=
          arithFrob_eq_at_unramified_rat_prime hur hPZ hσ
            (IsArithFrobAt.arithFrobAt ℤ (E ≃ₐ[ℚ] E) P)
        have ht : τ = arithFrobAt ℤ (E ≃ₐ[ℚ] E) Q :=
          arithFrob_eq_at_unramified_rat_prime hur hQZ hτ
            (IsArithFrobAt.arithFrobAt ℤ (E ≃ₐ[ℚ] E) Q)
        have hc : IsConj σ τ := by
          rw [hs, ht]
          exact isConj_arithFrobAt ℤ (E ≃ₐ[ℚ] E) P Q (hPZ.trans hQZ.symm)
        constructor
        · intro h
          obtain ⟨u, rfl⟩ := isConj_iff.mp hc
          exact hD σ h u
        · intro h
          obtain ⟨u, rfl⟩ := isConj_iff.mp hc.symm
          exact hD τ h u

end PartitionParityEtaPowers.Trace
