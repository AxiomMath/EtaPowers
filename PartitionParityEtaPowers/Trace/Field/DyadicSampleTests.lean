/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Field.DyadicFrobeniusCount
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.SetTheory.Cardinal.Finite
import PartitionParityEtaPowers.Common.RationalFrobenius
import PartitionParityEtaPowers.Common.RationalIdealCount
import PartitionParityEtaPowers.Counts
import PartitionParityEtaPowers.Trace.Field.Cyclotomic
import PartitionParityEtaPowers.Trace.Field.CyclotomicConditioning
import PartitionParityEtaPowers.Trace.Probability.CosetHaarRefinement
import PartitionParityEtaPowers.Trace.Probability.FiniteCosetHaar
import PartitionParityEtaPowers.Trace.Probability.FixedChebotarevPushforward
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-! # Exact Frobenius tests for rational-prime samples with two residue conditions -/

public section

open Filter MeasureTheory
open scoped Topology NumberField

namespace PartitionParityEtaPowers.Trace

private def RatFrob {L : Type*} [Field L] [Algebra ℚ L] (p : ℕ) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ σ P

private lemma exists_ratFrob (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime) : ∃ σ : L ≃ₐ[ℚ] L, RatFrob p σ := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨P, hP, hPI⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 L) I (Ideal.comap_bot_le_of_injective _ Int.cast_injective)
  have hpP : (p : 𝓞 L) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := hPI ▸ Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 L) (p : ℤ) ∈ P at h
    simpa only [map_natCast] using h
  have hne : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpP)
  let : P.IsPrime := hP
  let : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hne
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) P
  exact ⟨σ, P, hP, hPI, hσ⟩

private lemma ratFrob_restrict {N L : Type*} [Field N] [Field L]
    [Algebra ℚ N] [Algebra ℚ L] [Algebra N L] [IsScalarTower ℚ N L] [Normal ℚ N]
    {p : ℕ} {σ : L ≃ₐ[ℚ] L} (hσ : RatFrob p σ) : RatFrob p (σ.restrictNormal N) := by
  obtain ⟨P, hP, hPZ, hσ⟩ := hσ
  let : P.IsPrime := hP
  refine ⟨P.under (𝓞 N), inferInstance,
    (Ideal.under_under (A := ℤ) (B := 𝓞 N) P).trans hPZ, ?_⟩
  rw [← Ideal.isArithFrobAt_ringOfIntegers_rat_iff]
  exact ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ P).mpr hσ).restrictNormal

private lemma grade_val_iff (p : ℕ) (b : (ZMod 24)ˣ) :
    (p : ZMod 24) = (b : ZMod 24) ↔ p % 24 = (b : ZMod 24).val := by
  rw [← (ZMod.val_injective 24).eq_iff, ZMod.val_natCast]

private lemma conj_preserves_char {G H : Type*} [Group G] [CommGroup H]
    (χ : G →* H) (σ τ : G) : χ (τ * σ * τ⁻¹) = χ σ := by
  simp only [map_mul, map_inv]
  rw [mul_right_comm, mul_inv_cancel, one_mul]

open scoped Classical in
private lemma dyadic_count_as_prime_filter (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] (D : Set (L ≃ₐ[ℚ] L)) (Y : ℝ) (hY : 0 ≤ Y) :
    dyadicFrobeniusCount ℚ L D Y = ((Finset.range (⌊2 * Y⌋₊ + 1)).filter fun p : ℕ ↦
      p.Prime ∧ Y ≤ (p : ℝ) ∧ Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) ∧
        ∃ σ ∈ D, RatFrob p σ).card := by
  let Q (I : Ideal (𝓞 ℚ)) := Inputs.IsUnramifiedFrobeniusIn ℚ L D I ∧ Y ≤ (I.absNorm : ℝ)
  conv_lhs => simp only [dyadicFrobeniusCount, ← and_assoc]
  change Nat.card {I : Ideal (𝓞 ℚ) // Q I ∧ (I.absNorm : ℝ) ≤ 2 * Y} = _
  rw [rationalPrimeIdealCount_eq Q (fun _ h ↦ ⟨h.1.1, h.1.2.1⟩), countUpTo,
    ← Set.ncard_coe_finset]
  congr 1
  ext p
  have hupper : 0 ≤ 2 * Y := mul_nonneg (Nat.ofNat_nonneg 2) hY
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Nat.le_floor_iff hupper]
  refine and_congr_right fun _ ↦ and_congr_right fun hp ↦ ?_
  have hnorm : (Ideal.span {(p : 𝓞 ℚ)}).absNorm = p := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]
  dsimp only [Q]
  rw [isUnramifiedFrobeniusIn_rat_iff L D p hp, hnorm]
  constructor
  · rintro ⟨⟨hu, P, hP, hPZ, σ, hσD, hσ⟩, hlow⟩
    exact ⟨hlow, hu, σ, hσD, P, hP, hPZ, hσ⟩
  · rintro ⟨hlow, hu, σ, hσD, P, hP, hPZ, hσ⟩
    exact ⟨⟨hu, P, hP, hPZ, σ, hσD, hσ⟩, hlow⟩

private lemma sample_prob_congr {s t : Finset ℕ} {P Q : ℕ → Prop}
    (hs : ∀ p, p ∈ s ↔ p ∈ t) (hP : ∀ p ∈ t, P p ↔ Q p) :
    etaSampleProb s P = etaSampleProb t Q := by
  classical
  rw [Finset.ext hs]
  unfold etaSampleProb
  rw [Finset.filter_congr hP]

private lemma grade_sample_limit {Ω : Type*} [Finite Ω] (K : Inputs.EtaGaloisField)
    (χ : (K.E ≃ₐ[ℚ] K.E) →* (ZMod 24)ˣ) (a : K.E ≃ₐ[ℚ] K.E) (b : (ZMod 24)ˣ)
    (ha : χ a = b) (Φ : (K.E ≃ₐ[ℚ] K.E) → Ω) (u : ℕ → Ω)
    (hclass : ∀ σ τ, Φ (τ * σ * τ⁻¹) = Φ σ)
    (heval : ∀ p : ℕ, p.Prime → 3 < p → ∀ σ, K.IsFrobenius p σ → Φ σ = u p)
    (hgrade : ∀ p : ℕ, p.Prime → 3 < p → ∀ σ, K.IsFrobenius p σ →
      (χ σ = b ↔ p % 24 = (b : ZMod 24).val)) (A : Set Ω) :
    let G : Set (K.E ≃ₐ[ℚ] K.E) := {σ | χ σ = b}
    Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X (b : ZMod 24).val) (fun p ↦ u p ∈ A))
      atTop (𝓝 ((Nat.card ↥(G ∩ Φ ⁻¹' A) : ℝ) / Nat.card G)) := by
  classical
  intro G
  let : MeasurableSpace (K.E ≃ₐ[ℚ] K.E) := ⊤
  let : MeasurableSpace Ω := ⊤
  have hG (σ : K.E ≃ₐ[ℚ] K.E) : a⁻¹ * σ ∈ χ.ker ↔ χ σ = b := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_eq_one, eq_comm]
  have hcentral (σ τ : K.E ≃ₐ[ℚ] K.E) : a⁻¹ * σ ∈ χ.ker → a⁻¹ * (τ * σ * τ⁻¹) ∈ χ.ker := by
    simp only [hG, conj_preserves_char, imp_self]
  let exceptional : Finset ℕ := {2, 3}
  have hgt {p : ℕ} (hp : p.Prime) (he : p ∉ exceptional) : 3 < p := by
    have := hp.two_le
    simp only [exceptional, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    omega
  have htest {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (E : Set Ω) :
      (∃ σ : K.E ≃ₐ[ℚ] K.E, a⁻¹ * σ ∈ χ.ker ∧ K.IsFrobenius p σ ∧ Φ σ ∈ E) ↔
        p % 24 = (b : ZMod 24).val ∧ u p ∈ E := by
    constructor
    · rintro ⟨σ, hcos, hf, he⟩
      exact ⟨(hgrade p hp hp₃ σ hf).mp ((hG σ).mp hcos), heval p hp hp₃ σ hf ▸ he⟩
    · rintro ⟨h, he⟩
      obtain ⟨σ, hf⟩ := exists_ratFrob K.E p hp
      exact ⟨σ, (hG σ).mpr ((hgrade p hp hp₃ σ hf).mpr h), hf, (heval p hp hp₃ σ hf).symm ▸ he⟩
  have hlim := (fixedChebotarev_pushforward K.E χ.ker a hcentral Φ hclass A exceptional
    (fun p ↦ p % 24 = (b : ZMod 24).val) u).2
  have hmeasure := (finiteCosetHaar_refinement.{0, _, 0} χ.ker a).2.2.2.1 Φ A
  have hGeq : {σ : K.E ≃ₐ[ℚ] K.E | a⁻¹ * σ ∈ χ.ker} = G := Set.ext hG
  rw [hmeasure, hGeq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hlim
  apply hlim.congr'
  refine Eventually.of_forall fun X ↦ sample_prob_congr ?_ ?_
  · intro p
    simp only [etaPrimesUpTo, Finset.mem_filter]
    refine and_congr_right fun _ ↦ and_congr_right fun hp ↦ ?_
    by_cases he : p ∈ exceptional
    · simp [he]
    rw [ite_eq_right he, and_iff_right (K.unramified p hp (hgt hp he))]
    simpa only [Inputs.EtaGaloisField.IsFrobenius, Set.mem_univ, and_true] using
      htest hp (hgt hp he) Set.univ
  · intro p hp
    obtain ⟨hprime, hres⟩ := (Finset.mem_filter.mp hp).2
    by_cases he : p ∈ exceptional
    · simp [he]
    rw [ite_eq_right he]
    exact (htest hprime (hgt hprime he) A).trans (and_iff_right hres)

/-- Encode both an event and its sampling denominator by fixed conjugacy-stable tests. The
ratio of their sizes is the prime limit *without* the extra restriction modulo `M`;
no effective estimate is used here (`prop:transfer`). -/
@[blueprint "lem_field_dyadic_sample_tests"]
theorem exists_dyadic_sample_tests {Ω : Type*} [Finite Ω] (K : Inputs.EtaGaloisField)
    (C : IntermediateField ℚ K.E) [IsCyclotomicExtension {24} ℚ C]
    (Φ : (K.E ≃ₐ[ℚ] K.E) → Ω) (u : ℕ → Ω) (hclass : ∀ σ τ, Φ (τ * σ * τ⁻¹) = Φ σ)
    (heval : ∀ p : ℕ, p.Prime → 3 < p → ∀ σ, K.IsFrobenius p σ → Φ σ = u p)
    (b : (ZMod 24)ˣ) (M : ℕ) [NeZero M] (hM : M.Coprime 6) (B : Finset (ZMod M)ˣ)
    (hB : B.Nonempty) (A : Set Ω) : by
    classical
    let br := (b : ZMod 24).val
    exact ∃ (J : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField J),
      IsGalois ℚ J ∧ Module.finrank ℚ J ≤ Module.finrank ℚ K.E * M.totient ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ 6 * M → Algebra.IsUnramifiedIn (𝓞 J) (Ideal.span {(p : ℤ)})) ∧
      ∃ D₀ D₁ : Set (J ≃ₐ[ℚ] J), D₁ ⊆ D₀ ∧ D₀.Nonempty ∧
        (∀ σ ∈ D₀, ∀ τ : J ≃ₐ[ℚ] J, τ * σ * τ⁻¹ ∈ D₀) ∧
        (∀ σ ∈ D₁, ∀ τ : J ≃ₐ[ℚ] J, τ * σ * τ⁻¹ ∈ D₁) ∧
        (∀ Y : ℝ, 6 * (M : ℝ) < Y →
          dyadicFrobeniusCount ℚ J D₀ Y = (etaPrimeSample Y br M B).card ∧
          dyadicFrobeniusCount ℚ J D₁ Y = ((etaPrimeSample Y br M B).filter fun p ↦ u p ∈ A).card) ∧
        Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X br) fun p ↦ u p ∈ A) atTop
          (𝓝 ((Nat.card D₁ : ℝ) / Nat.card D₀)) := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) M
  let Cₘ := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
  let : IsCyclotomicExtension {M} ℚ Cₘ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField Cₘ := IsCyclotomicExtension.numberField {M} ℚ Cₘ
  let : IsGalois ℚ Cₘ := IsCyclotomicExtension.isGalois {M} ℚ Cₘ
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {24} ℚ C
  let J := K.E ⊔ Cₘ
  let : NumberField J := { to_finiteDimensional := inferInstance }
  let : IsGalois ℚ J := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hdeg : Module.finrank ℚ J ≤ Module.finrank ℚ K.E * M.totient := by
    rw [← IsCyclotomicExtension.Rat.finrank M Cₘ]
    exact IntermediateField.finrank_sup_le K.E Cₘ
  obtain ⟨hunram, e, _, hcond⟩ := cyclotomic_conditioning K C M hM Cₘ
  let r := IntermediateField.restrictNormalHomSupProd K.E Cₘ
  let : Algebra K.E J := (IntermediateField.inclusion (show K.E ≤ J from le_sup_left)).toAlgebra
  let : IsScalarTower ℚ K.E J := IsScalarTower.of_algebraMap_eq' rfl
  let χ : (K.E ≃ₐ[ℚ] K.E) →* (ZMod 24)ˣ :=
    (IsCyclotomicExtension.Rat.galEquivZMod 24 C).toMonoidHom.comp (AlgEquiv.restrictNormalHom C)
  let G : Set (K.E ≃ₐ[ℚ] K.E) := {σ | χ σ = b}
  let D := G ∩ Φ ⁻¹' A
  let D₀ := e ⁻¹' (G ×ˢ (B : Set (ZMod M)ˣ))
  let D₁ := e ⁻¹' (D ×ˢ (B : Set (ZMod M)ˣ))
  have hχ : Function.Surjective χ := (IsCyclotomicExtension.Rat.galEquivZMod 24 C).surjective.comp
    (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := ↥C) K.E)
  obtain ⟨a, ha⟩ := hχ b
  have hGclass (σ : K.E ≃ₐ[ℚ] K.E) (hσ : σ ∈ G) (τ : K.E ≃ₐ[ℚ] K.E) :
      τ * σ * τ⁻¹ ∈ G := (conj_preserves_char χ σ τ).trans hσ
  have hDclass (σ : K.E ≃ₐ[ℚ] K.E) (hσ : σ ∈ D) (τ : K.E ≃ₐ[ℚ] K.E) :
      τ * σ * τ⁻¹ ∈ D := by
    refine ⟨hGclass σ hσ.1 τ, ?_⟩
    change Φ (τ * σ * τ⁻¹) ∈ A
    rw [hclass]
    exact hσ.2
  have hStable (S : Set (K.E ≃ₐ[ℚ] K.E))
      (hS : ∀ σ ∈ S, ∀ τ : K.E ≃ₐ[ℚ] K.E, τ * σ * τ⁻¹ ∈ S)
      (σ : J ≃ₐ[ℚ] J) (hσ : σ ∈ e ⁻¹' (S ×ˢ (B : Set (ZMod M)ˣ))) (τ : J ≃ₐ[ℚ] J) :
      τ * σ * τ⁻¹ ∈ e ⁻¹' (S ×ˢ (B : Set (ZMod M)ˣ)) := by
    change e (τ * σ * τ⁻¹) ∈ S ×ˢ (B : Set (ZMod M)ˣ)
    rw [map_mul, map_mul, map_inv]
    change (e τ).1 * (e σ).1 * (e τ).1⁻¹ ∈ S ∧
      (e τ).2 * (e σ).2 * (e τ).2⁻¹ ∈ (B : Set (ZMod M)ˣ)
    refine ⟨hS _ hσ.1 _, ?_⟩
    rw [mul_right_comm, mul_inv_cancel, one_mul]
    exact hσ.2
  have hB' : (B : Set (ZMod M)ˣ).Nonempty := hB
  have h₀ : D₀.Nonempty := by
    obtain ⟨t, ht⟩ := hB'
    refine ⟨e.symm (a, t), ?_⟩
    change e (e.symm (a, t)) ∈ G ×ˢ (B : Set (ZMod M)ˣ)
    rw [e.apply_symm_apply]
    exact ⟨ha, ht⟩
  have hgrade (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) (σ : K.E ≃ₐ[ℚ] K.E)
      (hf : K.IsFrobenius p σ) : χ σ = b ↔ p % 24 = (b : ZMod 24).val := by
    have hp₂₄ : ¬ p ∣ 24 := by
      intro h
      have h' : p ∣ 2 ^ 3 * 3 := h
      rcases hp.dvd_mul.mp h' with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) h
        omega
    obtain ⟨P, hP, hPZ, hσ⟩ := hf
    have h : (χ σ : ZMod 24) = p := (field_cyclotomic 24 C).2.2.2.2.1 p hp hp₂₄
      (K.unramified p hp hp₃) P σ hP hPZ hσ
    rw [← Units.val_inj, h, grade_val_iff]
  have hcount (S : Set (K.E ≃ₐ[ℚ] K.E)) (hSG : S ⊆ G)
      (hS : ∀ σ ∈ S, ∀ τ : K.E ≃ₐ[ℚ] K.E, τ * σ * τ⁻¹ ∈ S)
      (T : ℕ → Prop) (hT : ∀ p : ℕ, p.Prime → 3 < p → ∀ σ ∈ G, K.IsFrobenius p σ →
        (σ ∈ S ↔ T p)) (Y : ℝ) (hY : 6 * (M : ℝ) < Y) :
      dyadicFrobeniusCount ℚ J (e ⁻¹' (S ×ˢ (B : Set (ZMod M)ˣ))) Y =
        ((etaPrimeSample Y (b : ZMod 24).val M B).filter T).card := by
    have hY₀ : 0 ≤ Y := (mul_nonneg (Nat.ofNat_nonneg 6) (Nat.cast_nonneg _)).trans hY.le
    have hlarge (p : ℕ) (hl : Y ≤ (p : ℝ)) : 3 < p ∧ ¬ p ∣ 6 * M := by
      have h : 6 * M < p := by exact_mod_cast hY.trans_le hl
      have := NeZero.pos M
      exact ⟨by omega, fun hd ↦ (not_le_of_gt h) (Nat.le_of_dvd (by omega) hd)⟩
    have htest := (hcond b (B : Set (ZMod M)ˣ) hB' S hSG hS).2
    rw [dyadic_count_as_prime_filter J _ Y hY₀]
    congr 1
    ext p
    simp only [etaPrimeSample, etaPrimesInInterval, etaPrimesUpTo, Finset.mem_filter]
    constructor
    · rintro ⟨hup, hp, hlow, _, σ, hσD, P, hP, hPZ, hσ⟩
      obtain ⟨hp₃, hpₙ⟩ := hlarge p hlow
      obtain ⟨hb, ⟨t, ht, htp⟩, hσS⟩ := (htest p hp hpₙ P σ hP hPZ hσ).mp hσD
      have hσK : K.IsFrobenius p (r σ).1 :=
        ratFrob_restrict (show RatFrob p σ from ⟨P, hP, hPZ, hσ⟩)
      exact ⟨⟨⟨⟨hup, hp, (grade_val_iff p b).mp hb⟩, hlow⟩, ⟨t, ht, htp.symm⟩⟩,
        (hT p hp hp₃ _ (hSG hσS) hσK).mp hσS⟩
    · rintro ⟨⟨⟨⟨hup, hp, hb⟩, hlow⟩, ⟨t, ht, htp⟩⟩, hTp⟩
      obtain ⟨hp₃, hpₙ⟩ := hlarge p hlow
      obtain ⟨σ, P, hP, hPZ, hσ⟩ := exists_ratFrob J p hp
      have hσK : K.IsFrobenius p (r σ).1 :=
        ratFrob_restrict (show RatFrob p σ from ⟨P, hP, hPZ, hσ⟩)
      have hσG : (r σ).1 ∈ G := (hgrade p hp hp₃ _ hσK).mpr hb
      have hσS := (hT p hp hp₃ _ hσG hσK).mpr hTp
      have hσD := (htest p hp hpₙ P σ hP hPZ hσ).mpr
        ⟨(grade_val_iff p b).mpr hb, ⟨t, ht, htp.symm⟩, hσS⟩
      exact ⟨hup, hp, hlow, hunram p hp hpₙ, σ, hσD, P, hP, hPZ, hσ⟩
  have hcart (S : Set (K.E ≃ₐ[ℚ] K.E)) :
      Nat.card (e ⁻¹' (S ×ˢ (B : Set (ZMod M)ˣ))) = Nat.card (S ×ˢ (B : Set (ZMod M)ˣ)) := by
    apply Nat.card_preimage_of_injective e.injective
    rw [e.surjective.range_eq]
    exact Set.subset_univ _
  have hratio : (Nat.card D₁ : ℝ) / Nat.card D₀ = (Nat.card D : ℝ) / Nat.card G := by
    change (Nat.card (e ⁻¹' (D ×ˢ (B : Set (ZMod M)ˣ))) : ℝ) /
      Nat.card (e ⁻¹' (G ×ˢ (B : Set (ZMod M)ˣ))) = _
    rw [hcart, hcart]
    exact (hcond b (B : Set (ZMod M)ˣ) hB' D Set.inter_subset_left hDclass).1
  refine ⟨J, inferInstance, inferInstance, hdeg, hunram, D₀, D₁, ?_, h₀,
    hStable G hGclass, hStable D hDclass, ?_, ?_⟩
  · intro σ hσ
    exact ⟨hσ.1.1, hσ.2⟩
  · intro Y hY
    constructor
    · simpa only [Finset.filter_true] using
        hcount G (Set.Subset.refl G) hGclass (fun _ ↦ True)
          (fun _ _ _ _ hσ _ ↦ iff_true_intro hσ) Y hY
    · exact hcount D Set.inter_subset_left hDclass (fun p ↦ u p ∈ A)
        (fun p hp hp₃ σ hσ hf ↦ by
          change (σ ∈ G ∧ Φ σ ∈ A) ↔ u p ∈ A
          rw [and_iff_right hσ, heval p hp hp₃ σ hf]) Y hY
  · rw [hratio]
    exact grade_sample_limit K χ a b ha Φ u hclass heval hgrade A

end PartitionParityEtaPowers.Trace
