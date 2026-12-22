/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.SetTheory.Cardinal.Finite
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import PartitionParityEtaPowers.Trace.Field.Cyclotomic
import PartitionParityEtaPowers.Trace.Field.DisjointCompositum
import PartitionParityEtaPowers.Trace.Field.RamificationCompositum
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Unramified.AlgEquiv

/-! # Prescribing a coprime cyclotomic congruence -/

public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

private lemma unramified_via_algEquiv {L L' : Type*} [Field L] [Field L']
    [Algebra ℚ L] [Algebra ℚ L'] (e : L ≃ₐ[ℚ] L') {q : Ideal ℤ}
    (h : Algebra.IsUnramifiedIn (𝓞 L) q) : Algebra.IsUnramifiedIn (𝓞 L') q := by
  intro P hP hPq
  let e' := (NumberField.RingOfIntegers.mapAlgEquiv e).restrictScalars ℤ
  let Q := P.comap e'.toRingHom
  let : Q.IsPrime := Ideal.IsPrime.comap _
  have hQq : Q.LiesOver q := by
    constructor
    change q = (P.comap e'.toRingHom).comap (algebraMap ℤ (𝓞 L))
    have hc : e'.toRingEquiv.toRingHom.comp (algebraMap ℤ (𝓞 L)) =
        algebraMap ℤ (𝓞 L') := RingHom.ext e'.commutes
    rw [Ideal.comap_comap, hc]
    exact P.over_def q
  exact (e'.isUnramifiedAt_iff_of_eq_comap (q := P) (p := Q) rfl).mp (h Q inferInstance hQq)

private lemma gt_three_of_prime_not_dvd_six {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ 6) : 3 < p := by
  by_contra hn
  have := hp.two_le
  have h₂₃ : p = 2 ∨ p = 3 := by omega
  exact h (by rcases h₂₃ with rfl | rfl <;> decide)

private lemma prime_not_dvd_twentyfour_of_gt_three {p : ℕ} (hp : p.Prime) (h₃ : 3 < p) :
    ¬ p ∣ 24 := by
  intro hd
  have hd' : p ∣ 2 ^ 3 * 3 := hd
  rcases hp.dvd_mul.mp hd' with hd₂ | hd₃
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd₂)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) hd₃
    omega

private lemma galEquivZMod_of_compatible (m : ℕ) [NeZero m] {L L' : Type*}
    [Field L] [Field L'] [NumberField L] [NumberField L']
    [IsCyclotomicExtension {m} ℚ L] [IsCyclotomicExtension {m} ℚ L']
    (e : L ≃ₐ[ℚ] L') (σ : L ≃ₐ[ℚ] L) (σ' : L' ≃ₐ[ℚ] L')
    (h : ∀ x, e (σ x) = σ' (e x)) :
    (IsCyclotomicExtension.Rat.galEquivZMod m L σ : ZMod m) =
      (IsCyclotomicExtension.Rat.galEquivZMod m L' σ' : ZMod m) := by
  let ζ := IsCyclotomicExtension.zeta m ℚ L
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ L
  have hζ' : IsPrimitiveRoot (e ζ) m := hζ.map_of_injective e.injective
  apply ZMod.val_injective m
  apply hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← map_pow e ζ, ← IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m L σ hζ.pow_eq_one,
    h, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m L' σ' hζ'.pow_eq_one]

private lemma product_count_ratio {α β : Type*} [Finite α] [Finite β]
    (D G : Set α) (B : Set β) (hG : G.Nonempty) (hB : B.Nonempty) :
    (Nat.card (D ×ˢ B) : ℝ) / Nat.card (G ×ˢ B) = (Nat.card D : ℝ) / Nat.card G := by
  have hG₀ : (Nat.card G : ℝ) ≠ 0 := by
    exact_mod_cast ((Set.natCard_pos (Set.toFinite G)).mpr hG).ne'
  have hB₀ : (Nat.card B : ℝ) ≠ 0 := by
    exact_mod_cast ((Set.natCard_pos (Set.toFinite B)).mpr hB).ne'
  have hcart (S : Set α) : Nat.card (S ×ˢ B) = Nat.card S * Nat.card B := by
    simp only [Nat.card_coe_set_eq, Set.ncard_prod]
  rw [hcart D, hcart G, Nat.cast_mul, Nat.cast_mul]
  apply (div_eq_div_iff (mul_ne_zero hG₀ hB₀) hG₀).mpr
  rw [mul_assoc, mul_comm (Nat.card B : ℝ) (Nat.card G : ℝ)]

/-- In the compositum, restriction to the two factors is a
product. The relative sizes of the tests in a grade are unchanged by the modulus,
as used in `prop:transfer`. -/
@[blueprint "lem_field_cyclotomic_conditioning"]
theorem cyclotomic_conditioning (F : Inputs.EtaGaloisField)
    (C₂₄ : IntermediateField ℚ F.E) [IsCyclotomicExtension {24} ℚ C₂₄]
    (M : ℕ) [NeZero M] (hM : M.Coprime 6)
    (C : IntermediateField ℚ (AlgebraicClosure ℚ)) [IsCyclotomicExtension {M} ℚ C] :
    letI : NumberField C := IsCyclotomicExtension.numberField {M} ℚ C
    letI : IsGalois ℚ C := IsCyclotomicExtension.isGalois {M} ℚ C
    letI : IsGalois ℚ C₂₄ := IsCyclotomicExtension.isGalois {24} ℚ C₂₄
    let K := F.E ⊔ C
    (∀ p : ℕ, p.Prime → ¬p ∣ 6 * M →
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})) ∧
    ∃ e : (K ≃ₐ[ℚ] K) ≃* (F.E ≃ₐ[ℚ] F.E) × (ZMod M)ˣ,
      (∀ σ, e σ = ((IntermediateField.restrictNormalHomSupProd F.E C σ).1,
        IsCyclotomicExtension.Rat.galEquivZMod M C
          (IntermediateField.restrictNormalHomSupProd F.E C σ).2)) ∧
      ∀ (b : (ZMod 24)ˣ) (B : Set (ZMod M)ˣ), B.Nonempty →
        let G_b : Set (F.E ≃ₐ[ℚ] F.E) := {σ |
          IsCyclotomicExtension.Rat.galEquivZMod 24 C₂₄
            (AlgEquiv.restrictNormalHom C₂₄ σ) = b}
        ∀ (D : Set (F.E ≃ₐ[ℚ] F.E)), D ⊆ G_b →
          (∀ σ ∈ D, ∀ τ : F.E ≃ₐ[ℚ] F.E, τ * σ * τ⁻¹ ∈ D) →
          (Nat.card (D ×ˢ B) : ℝ) / Nat.card (G_b ×ˢ B) = (Nat.card D : ℝ) / Nat.card G_b ∧
          ∀ (p : ℕ), p.Prime → ¬p ∣ 6 * M →
            ∀ (P : Ideal (𝓞 K)) (σ : K ≃ₐ[ℚ] K), P.IsPrime →
              P.under ℤ = Ideal.span {(p : ℤ)} → IsArithFrobAt ℤ σ P →
              (e σ ∈ D ×ˢ B ↔ (p : ZMod 24) = b ∧
                (∃ r ∈ B, (r : ZMod M) = p) ∧
                (IntermediateField.restrictNormalHomSupProd F.E C σ).1 ∈ D) := by
  classical
  intro K
  let : NumberField C := IsCyclotomicExtension.numberField {M} ℚ C
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {M} ℚ C
  let : IsGalois ℚ C₂₄ := IsCyclotomicExtension.isGalois {24} ℚ C₂₄
  let : NumberField K := { to_finiteDimensional := inferInstance }
  let : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hFK : F.E ≤ K := le_sup_left
  have hCK : C ≤ K := le_sup_right
  let F' := IntermediateField.restrict hFK
  let C' := IntermediateField.restrict hCK
  let eF : F.E ≃ₐ[ℚ] F' := IntermediateField.restrictAlgEquiv hFK
  let eC : C ≃ₐ[ℚ] C' := IntermediateField.restrictAlgEquiv hCK
  let : IsGalois ℚ F' := IsGalois.of_algEquiv eF
  let : IsCyclotomicExtension {M} ℚ C' := IsCyclotomicExtension.equiv {M} ℚ C eC
  let : IsGalois ℚ C' := IsCyclotomicExtension.isGalois {M} ℚ C'
  obtain ⟨_, _, _, hCUnram, hCFrob, _⟩ := field_cyclotomic M C'
  have hFUnram (p : ℕ) (hp : p.Prime) (hp₆ : ¬ p ∣ 6) :
      Algebra.IsUnramifiedIn (𝓞 F') (Ideal.span {(p : ℤ)}) :=
    unramified_via_algEquiv eF (F.unramified p hp (gt_three_of_prime_not_dvd_six hp hp₆))
  have htop : F' ⊔ C' = ⊤ := by
    apply IntermediateField.lift_injective K
    simp only [IntermediateField.lift_sup, IntermediateField.lift_top, F', C',
      IntermediateField.lift_restrict, K]
  have hUnram (p : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ 6 * M) :
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
    have h₆ : ¬ p ∣ 6 := fun h ↦ hpn (dvd_mul_of_dvd_left h M)
    have hₘ : ¬ p ∣ M := fun h ↦ hpn (dvd_mul_of_dvd_right h 6)
    have h := ((ramification_subfield_and_compositum (E := K) hp).2 F' C').2
      (hFUnram p hp h₆) (hCUnram p hp hₘ)
    rw [htop] at h
    exact unramified_via_algEquiv IntermediateField.topEquiv h
  have hinf' := (disjoint_compositum F' C' (fun p hp ↦ by
    by_cases h : p ∣ 6
    · right
      apply hCUnram p hp
      intro hd
      have hg := Nat.dvd_gcd hd h
      change M.gcd 6 = 1 at hM
      exact hp.not_dvd_one (hM ▸ hg)
    · exact Or.inl (hFUnram p hp h))).1
  have hinf : F.E ⊓ C = ⊥ := by
    have h := congrArg (IntermediateField.lift (F := K)) hinf'
    simpa only [IntermediateField.lift_inf, IntermediateField.lift_bot, F', C',
      IntermediateField.lift_restrict] using h
  have hdisj := IntermediateField.LinearDisjoint.of_inf_eq_bot hinf
  let res := IntermediateField.restrictNormalHomSupProd F.E C
  have hres : Function.Bijective res := by
    refine (Nat.bijective_iff_injective_and_card res).mpr
      ⟨IntermediateField.restrictNormalHomSupProd_injective F.E C, ?_⟩
    change Nat.card (K ≃ₐ[ℚ] K) = Nat.card ((F.E ≃ₐ[ℚ] F.E) × (C ≃ₐ[ℚ] C))
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank]
    exact hdisj.finrank_sup
  let e := (MulEquiv.ofBijective res hres).trans
    ((MulEquiv.refl _).prodCongr (IsCyclotomicExtension.Rat.galEquivZMod M C))
  refine ⟨hUnram, e, fun _ ↦ rfl, ?_⟩
  intro b B hB G_b D hD _
  have hG : G_b.Nonempty := by
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := ↥C₂₄) F.E
      ((IsCyclotomicExtension.Rat.galEquivZMod 24 C₂₄).symm b)
    exact ⟨σ, (congrArg (IsCyclotomicExtension.Rat.galEquivZMod 24 C₂₄) hσ).trans
      ((IsCyclotomicExtension.Rat.galEquivZMod 24 C₂₄).apply_symm_apply b)⟩
  refine ⟨product_count_ratio D G_b B hG hB, ?_⟩
  intro p hp hpn P σ hP hPZ hσ
  have hp₆ : ¬ p ∣ 6 := fun h ↦ hpn (dvd_mul_of_dvd_left h M)
  have hpₘ : ¬ p ∣ M := fun h ↦ hpn (dvd_mul_of_dvd_right h 6)
  have hp₃ := gt_three_of_prime_not_dvd_six hp hp₆
  let : P.IsPrime := hP
  let : Algebra F.E K := (IntermediateField.inclusion hFK).toAlgebra
  let : IsScalarTower ℚ F.E K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra C K := (IntermediateField.inclusion hCK).toAlgebra
  let : IsScalarTower ℚ C K := IsScalarTower.of_algebraMap_eq' rfl
  let Q := P.under (𝓞 F.E)
  have hQ : Q.IsPrime := inferInstanceAs (P.under (𝓞 F.E)).IsPrime
  have hQZ : Q.under ℤ = Ideal.span {(p : ℤ)} :=
    (Ideal.under_under (A := ℤ) (B := 𝓞 F.E) P).trans hPZ
  have hσF : IsArithFrobAt ℤ (res σ).1 Q := by
    change IsArithFrobAt ℤ (σ.restrictNormal F.E) Q
    rw [← Ideal.isArithFrobAt_ringOfIntegers_rat_iff]
    exact ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ P).mpr hσ).restrictNormal
  have h24 := (field_cyclotomic 24 C₂₄).2.2.2.2.1 p hp
    (prime_not_dvd_twentyfour_of_gt_three hp hp₃) (F.unramified p hp hp₃) Q (res σ).1 hQ hQZ hσF
  have hm : (IsCyclotomicExtension.Rat.galEquivZMod M C (res σ).2 : ZMod M) = p := by
    -- The cyclotomic exponent agrees on the original modulus field and its copy inside `K`.
    refine (galEquivZMod_of_compatible M eC (res σ).2 (σ.restrictNormal C') ?_).trans
      (hCFrob p hp hpₘ (hUnram p hp hpn) P σ hP hPZ hσ)
    intro x
    apply (algebraMap C' K).injective
    rw [AlgEquiv.restrictNormal_commutes σ C' (eC x)]
    change algebraMap C K (σ.restrictNormal C x) = σ (algebraMap C K x)
    exact AlgEquiv.restrictNormal_commutes σ C x
  change ((res σ).1 ∈ D ∧ IsCyclotomicExtension.Rat.galEquivZMod M C (res σ).2 ∈ B) ↔ _
  constructor
  · rintro ⟨hσD, hσB⟩
    have h := congrArg Units.val (show
      IsCyclotomicExtension.Rat.galEquivZMod 24 C₂₄ (AlgEquiv.restrictNormalHom C₂₄ (res σ).1) = b
      from hD hσD)
    exact ⟨h24.symm.trans h, ⟨_, hσB, hm⟩, hσD⟩
  · rintro ⟨_, ⟨r, hr, hrp⟩, hσD⟩
    have he : IsCyclotomicExtension.Rat.galEquivZMod M C (res σ).2 = r :=
      Units.ext (hm.trans hrp.symm)
    exact ⟨hσD, he.symm ▸ hr⟩

end PartitionParityEtaPowers.Trace
