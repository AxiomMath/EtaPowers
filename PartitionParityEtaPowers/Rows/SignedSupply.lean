/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Unramified.Locus
import PartitionParityEtaPowers.Common.RationalFrobenius
import PartitionParityEtaPowers.Inputs.Field
import PartitionParityEtaPowers.Rows.DyadicClass
import TauCeti.NumberTheory.Chebotarev.Crossing.CompositumFrobenius
import TauCeti.NumberTheory.Chebotarev.Crossing.CompositumRamification
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-! # Qualitative dyadic supply in a fixed Frobenius class -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open scoped NumberField
open Filter IsDedekindDomain NumberField NumberField.Chebotarev TauCeti

private theorem prime_dvd_modulus_iff (D : LocalData) {p : ℕ} (hp : p.Prime) :
    p ∣ D.M ↔ p ∈ D.S := by
  rw [LocalData.M, (Nat.prime_iff.mp hp).dvd_finsetProd_iff]
  exact ⟨fun ⟨q, hq, hd⟩ ↦ (Nat.prime_dvd_prime_iff_eq hp (D.primes q hq).1).mp hd ▸ hq,
    fun h ↦ ⟨p, h, dvd_rfl⟩⟩

private theorem modulus_pos (D : LocalData) : 0 < D.M :=
  Finset.prod_pos fun q hq ↦ (D.primes q hq).1.pos

private theorem discr_coprime_modulus {D : LocalData} (R : RowPrimeClass D) :
    (discr R.E).natAbs.Coprime D.M := by
  apply Nat.coprime_comm.mp (Nat.coprime_of_dvd ?_)
  intro p hp hpM
  have hlarge := (D.primes p ((prime_dvd_modulus_iff D hp).mp hpM)).2
  exact fun hd ↦ ((not_dvd_discr_iff_isUnramifiedIn (K := R.E) (𝒪 := 𝓞 R.E)
    (Nat.prime_iff_prime_int.mp hp)).mpr (R.unramified p hp hlarge)) (Int.natCast_dvd.mpr hd)

private theorem modulus_dvd (D : LocalData) (q : D.S) : (q : ℕ) ∣ D.M :=
  Finset.dvd_prod_of_mem id q.property

private def residueSigns (D : LocalData) (a : ZMod D.M) (q : D.S) : ℤ :=
  letI : Fact (q : ℕ).Prime := ⟨(D.primes q q.property).1⟩
  quadraticChar (ZMod (q : ℕ))
    (ZMod.castHom (modulus_dvd D q) (ZMod (q : ℕ)) a)

private theorem residueSigns_natCast (D : LocalData) (p : ℕ) (q : D.S) :
    residueSigns D p q = chi q p := by
  have : Fact (q : ℕ).Prime := ⟨(D.primes q q.property).1⟩
  rw [residueSigns, map_natCast, chi, ← jacobiSym.legendreSym.to_jacobiSym]
  simp [legendreSym]

-- The product CRT applies to the empty family too, when the modulus is one.
private theorem exists_signed_unit (D : LocalData) (ε : ℕ → ℤ)
    (hε : ∀ q ∈ D.S, ε q = 1 ∨ ε q = -1) :
    ∃ a : (ZMod D.M)ˣ, ∀ q : D.S, residueSigns D a q = ε q := by
  classical
  have (q : D.S) : Fact (q : ℕ).Prime := ⟨(D.primes q q.property).1⟩
  have hex (q : D.S) : ∃ a : ZMod (q : ℕ), IsUnit a ∧
      quadraticChar (ZMod (q : ℕ)) a = ε q := by
    rcases hε q q.property with h | h
    · exact ⟨1, isUnit_one, by rw [h, map_one]⟩
    · obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod (q : ℕ)) (by
        rw [ZMod.ringChar_zmod_n]
        have := (D.primes q q.property).2
        omega)
      refine ⟨a, IsUnit.mk0 a (fun he ↦ ha ⟨0, by simp [he]⟩), ?_⟩
      exact (quadraticChar_neg_one_iff_not_isSquare.mpr ha).trans h.symm
  choose b hbUnit hbSign using hex
  let f : D.S → ℕ := Subtype.val
  have hprod : (∏ q, f q) = D.M := Finset.prod_coe_sort D.S id
  have hcop : Pairwise (Function.onFun Nat.Coprime f) := by
    intro i j hij
    exact ((D.primes i i.property).1.coprime_iff_not_dvd).2 fun h ↦ hij (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq (D.primes i i.property).1 (D.primes j j.property).1).mp h))
  let e := (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi f hcop)
  have he (a : ZMod D.M) (q : D.S) : e a q =
      ZMod.castHom (modulus_dvd D q) (ZMod (q : ℕ)) a := by
    unfold e
    rw [RingEquiv.trans_apply, ZMod.prodEquivPi_apply]
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    rw [ZMod.ringEquivCongr_intCast, map_intCast, map_intCast]
  have hu : IsUnit (e.symm b) := (Pi.isUnit_iff.mpr hbUnit).map e.symm.toMonoidHom
  refine ⟨hu.unit, fun q ↦ ?_⟩
  rw [IsUnit.unit_spec, residueSigns, ← he, e.apply_symm_apply]
  exact hbSign q

-- Restriction to the ring of integers preserves conjugation. The inverse extends an
-- automorphism to the fraction field and is used to lift integral Frobenius witnesses.
private def integerAut (E : Type*) [Field E] [CharZero E] : (E ≃ₐ[ℚ] E) →* (𝓞 E ≃ₐ[ℤ] 𝓞 E) where
  toFun σ := (RingOfIntegers.mapAlgEquiv σ).restrictScalars ℤ
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem integerAut_apply_coe {E : Type*} [Field E] [CharZero E] (σ : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    algebraMap (𝓞 E) E (integerAut E σ x) = σ (algebraMap (𝓞 E) E x) := rfl

private theorem integerAut_injective (E : Type*) [Field E] [NumberField E] :
    Function.Injective (integerAut E) := by
  intro σ τ h
  have he : σ.toRingHom = τ.toRingHom := IsFractionRing.ringHom_ext (A := 𝓞 E) fun x ↦ by
    change σ (algebraMap (𝓞 E) E x) = τ (algebraMap (𝓞 E) E x)
    rw [← integerAut_apply_coe, h, integerAut_apply_coe]
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun he x

private theorem integerAut_surjective (E : Type*) [Field E] [NumberField E] :
    Function.Surjective (integerAut E) := by
  intro f
  let g : E ≃+* E := IsFractionRing.ringEquivOfRingEquiv f.toRingEquiv
  refine ⟨g.toRatAlgEquiv, AlgEquiv.ext fun x ↦ IsFractionRing.injective (𝓞 E) E ?_⟩
  rw [integerAut_apply_coe]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap f.toRingEquiv x

private theorem integerAut_frobenius_iff {E : Type*} [Field E] [NumberField E]
    (σ : E ≃ₐ[ℚ] E) (P : Ideal (𝓞 E)) :
    (integerAut E σ).toAlgHom.IsArithFrobAt P ↔ IsArithFrobAt (𝓞 ℚ) σ P :=
  (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ P).symm

private abbrev RatPrime := HeightOneSpectrum (𝓞 ℚ)

private abbrev rationalPrime (v : RatPrime) : ℕ := Ideal.absNorm v.asIdeal

private theorem rationalPrime_prime (v : RatPrime) : (rationalPrime v).Prime := by
  rw [rationalPrime, Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact Rat.HeightOneSpectrum.prime_natGenerator v

private theorem liesOver_rationalPrime_iff {E : Type*} [Field E] [CharZero E] (v : RatPrime)
    (P : Ideal (𝓞 E)) :
    P.LiesOver v.asIdeal ↔ P.under ℤ = Ideal.span {(rationalPrime v : ℤ)} := by
  refine ⟨fun h ↦ (Ideal.liesOver_iff _ _).mp (Rat.HeightOneSpectrum.liesOver_span_absNorm v P)
    |>.symm, fun h ↦ ?_⟩
  rw [Ideal.liesOver_iff, Ideal.under_ringOfIntegers_rat_eq_map, h, Ideal.map_span,
    Set.image_singleton, map_natCast, Rat.RingOfIntegers.ideal_span_absNorm_eq_self]

private theorem row_unramified {D : LocalData} (R : RowPrimeClass D) (v : RatPrime)
    (hv : 3 < rationalPrime v) (P : Ideal (𝓞 R.E)) [P.IsPrime] [P.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) P := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hmax : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (p := v.asIdeal) (P := P)
  have : Algebra.IsUnramifiedAt ℤ P :=
    Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain.mp
      (R.unramified (rationalPrime v) (rationalPrime_prime v) hv) P hmax
      ((Ideal.liesOver_iff _ _).mpr ((liesOver_rationalPrime_iff v P).mp inferInstance).symm)
  exact Algebra.IsUnramifiedAt.of_restrictScalars ℤ (A := 𝓞 ℚ) P

private theorem sameFrobenius_iff_mem {D : LocalData} (R : RowPrimeClass D)
    {v w : RatPrime} (hw : rationalPrime w = R.alpha) (hv : 3 < rationalPrime v)
    (σ : R.E ≃ₐ[ℚ] R.E) (hσ : w ∈ frobeniusPrimeSet ℚ R.E (ConjClasses.mk σ)) :
    R.SameFrobenius (rationalPrime v) ↔ v ∈ frobeniusPrimeSet ℚ R.E (ConjClasses.mk σ) := by
  have hwlarge : 3 < rationalPrime w := hw ▸ R.alpha_prime.2
  constructor
  · rintro ⟨P, Q, f, g, hP, hQ, hPv, hQw, hf, hg, hc⟩
    obtain ⟨φ, rfl⟩ := integerAut_surjective R.E f
    obtain ⟨ψ, rfl⟩ := integerAut_surjective R.E g
    have hcl : ConjClasses.mk φ = ConjClasses.mk ψ := by
      obtain ⟨z, hz⟩ := isConj_iff.mp hc
      obtain ⟨η, rfl⟩ := integerAut_surjective R.E z
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨η,
        integerAut_injective R.E (by simpa only [map_mul, map_inv] using hz)⟩)
    have : P.LiesOver v.asIdeal := (liesOver_rationalPrime_iff v P).mpr hPv
    have : Q.LiesOver w.asIdeal := (liesOver_rationalPrime_iff w Q).mpr (hw.symm ▸ hQw)
    have hwψ := mem_frobeniusPrimeSet_mk_of_isArithFrobAt (row_unramified R w hwlarge) Q
      ((integerAut_frobenius_iff ψ Q).mp hg)
    obtain ⟨huw, hψ⟩ := mem_frobeniusPrimeSet_iff.mp hwψ
    have hclass := hcl.trans (hψ.symm.trans
      ((mem_frobeniusPrimeSet_iff_artinSymbol_eq huw _).mp hσ))
    rw [← hclass]
    exact mem_frobeniusPrimeSet_mk_of_isArithFrobAt (row_unramified R v hv) P
      ((integerAut_frobenius_iff φ P).mp hf)
  · intro h
    obtain ⟨P, hP⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h
    obtain ⟨Q, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hσ
    have := P.property.2
    have := Q.property.2
    exact ⟨P.1, Q.1, integerAut R.E σ, integerAut R.E σ, P.property.1, Q.property.1,
      (liesOver_rationalPrime_iff v _).mp inferInstance,
      hw ▸ (liesOver_rationalPrime_iff w _).mp inferInstance,
      (integerAut_frobenius_iff σ _).mpr hP, (integerAut_frobenius_iff σ _).mpr hQ,
      IsConj.refl _⟩

/-- Independently prescribed quadratic signs in a fixed unramified Frobenius class
in `sec:seed`. Only fixed-field Chebotarev is needed. -/
@[blueprint "lem_rows_signed_supply"]
theorem signed_dyadic_prime_supply {D : LocalData} (R : RowPrimeClass D) (ε : ℕ → ℤ)
    (hε : ∀ q ∈ D.S, ε q = 1 ∨ ε q = -1) :
    HasDyadicPrimeSupply fun p ↦ 3 < p ∧ R.SameFrobenius p ∧ ∀ q ∈ D.S, chi q p = ε q := by
  classical
  have : NeZero D.M := ⟨(modulus_pos D).ne'⟩
  let F := CyclotomicField D.M R.E
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension
    ℚ R.E F {D.M}
  have hζ := IsCyclotomicExtension.zeta_spec D.M R.E F
  have hcop := discr_coprime_modulus R
  obtain ⟨w, hw⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq R.alpha_prime.1
  change rationalPrime w = R.alpha at hw
  have hwlarge : 3 < rationalPrime w := by rw [hw]; exact R.alpha_prime.2
  obtain ⟨σ, hσclass⟩ := ConjClasses.exists_rep (artinSymbol w.asIdeal (row_unramified R w hwlarge))
  have hσ : w ∈ frobeniusPrimeSet ℚ R.E (ConjClasses.mk σ) :=
    hσclass.symm ▸ mem_frobeniusPrimeSet_artinSymbol (row_unramified R w hwlarge)
  -- The qualifying units index the classes with the chosen first Frobenius coordinate.
  let U : Finset (ZMod D.M)ˣ := Finset.univ.filter fun a ↦ ∀ q : D.S, residueSigns D a q = ε q
  have hU : U.Nonempty := by
    obtain ⟨a, ha⟩ := exists_signed_unit D ε hε
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let ρ (a : (ZMod D.M)ˣ) : F ≃ₐ[ℚ] F :=
    (IsCyclotomicExtension.galEquivProd ℚ R.E F D.M hcop hζ).symm (σ, a)
  let C (a : (ZMod D.M)ˣ) := ConjClasses.mk (ρ a)
  let B : Set (F ≃ₐ[ℚ] F) := {g | ∃ a ∈ U, ConjClasses.mk g = C a}
  have hB : B.Nonempty := by
    obtain ⟨a, ha⟩ := hU
    exact ⟨ρ a, a, ha, rfl⟩
  have hconj : ∀ g ∈ B, ∀ τ : F ≃ₐ[ℚ] F, τ * g * τ⁻¹ ∈ B := by
    rintro g ⟨a, ha, hg⟩ τ
    have h : ConjClasses.mk g = ConjClasses.mk (τ * g * τ⁻¹) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨τ, rfl⟩)
    exact ⟨a, ha, h.symm.trans hg⟩
  refine dyadic_supply_of_class F B hB hconj _ ?_
  filter_upwards [eventually_ge_atTop (max 4 (D.M + 1))] with p hp₀ hp
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  change rationalPrime v = p at hv
  subst p
  have hlarge : 3 < rationalPrime v := lt_of_lt_of_le (by decide : 3 < 4)
    ((le_max_left ..).trans hp₀)
  have hMlt : D.M < rationalPrime v :=
    (Nat.lt_succ_self _).trans_le ((le_max_right ..).trans hp₀)
  have hM : ¬ rationalPrime v ∣ D.M := fun h ↦ hMlt.not_ge (Nat.le_of_dvd (modulus_pos D) h)
  have hnot : (D.M : 𝓞 ℚ) ∉ v.asIdeal := fun h ↦
    hM ((Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mp h)
  have hur : ∀ (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
    rw [← not_not (a := ∀ (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q), ← mem_ramifiedPrimes_iff v,
      notMem_ramifiedPrimes_iff_of_natCast_notMem (L := R.E) D.M hnot,
      mem_ramifiedPrimes_iff v, not_not]
    exact row_unramified R v hlarge
  have hfib (a : (ZMod D.M)ˣ) : v ∈ frobeniusPrimeSet ℚ F (C a) ↔
      R.SameFrobenius (rationalPrime v) ∧ (a : ZMod D.M) = (rationalPrime v : ZMod D.M) := by
    dsimp only [C, ρ]
    rw [mem_frobeniusPrimeSet_galEquivProd_symm_iff hcop hnot hur hζ,
      sameFrobenius_iff_mem R hw hlarge σ hσ]
  have hclasses : (∃ a ∈ U, v ∈ frobeniusPrimeSet ℚ F (C a)) ↔
      Inputs.IsUnramifiedFrobeniusIn ℚ F B v.asIdeal := by
    constructor
    · rintro ⟨a, ha, hmem⟩
      obtain ⟨P, hP⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk (σ := ρ a) hmem
      have : P.val.LiesOver v.asIdeal := P.property.2
      exact ⟨v.ne_bot, v.isPrime, fun Q _ _ ↦ hur Q, P.val, P.property.1,
        (Ideal.over_def P.val v.asIdeal).symm, ρ a, ⟨a, ha, rfl⟩, hP⟩
    · rintro ⟨_, _, _, P, _, hP, g, ⟨a, ha, hg⟩, hfrob⟩
      have : P.LiesOver v.asIdeal := ⟨hP.symm⟩
      exact ⟨a, ha, hg ▸ mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur P (σ := g) hfrob⟩
  rw [← isUnramifiedFrobeniusIn_rat_iff F B _ hp,
    Rat.RingOfIntegers.ideal_span_absNorm_eq_self, ← hclasses]
  symm
  constructor
  · rintro ⟨a, ha, hv⟩
    obtain ⟨hrow, hval⟩ := (hfib a).mp hv
    refine ⟨hlarge, hrow, fun q hq ↦ ?_⟩
    have hsign := (Finset.mem_filter.mp ha).2 ⟨q, hq⟩
    rwa [hval, residueSigns_natCast] at hsign
  · rintro ⟨_, hp, hsign⟩
    let a := ZMod.unitOfCoprime (rationalPrime v)
      ((rationalPrime_prime v).coprime_iff_not_dvd.mpr hM)
    have hval : (a : ZMod D.M) = (rationalPrime v : ZMod D.M) := ZMod.coe_unitOfCoprime _ _
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q ↦ ?_⟩, (hfib a).mpr ⟨hp, hval⟩⟩
    rw [hval, residueSigns_natCast]
    exact hsign q q.property

end PartitionParityEtaPowers.Rows
