/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.Inputs.Field
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Logic.Small.Basic
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import PartitionParityEtaPowers.Trace.RayClass.Transport
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus

/-! # Reciprocity and uniqueness for a quotient of a ray class group -/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

open IntermediateField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

private theorem rayQuotientField_exists (K : Type) [Field K] [NumberField K]
    (m : Modulus K) (H : Subgroup (RayClassGroup m)) :
    ∃ E : IntermediateField K (SeparableClosure K), Inputs.IsRayClassQuotientField K m H E := by
  let L := rayClassField m
  let a := rayClassArtinEquiv m
  let S := H.map a.toMonoidHom
  let : IsMulCommutative (L ≃ₐ[K] L) := ⟨⟨TauCeti.algEquiv_commute_of_isAbelianGalois⟩⟩
  let F := fixedField S
  let E := lift F
  let e := liftAlgEquiv F
  let : Algebra E L := (inclusion (lift_le F)).toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : NumberField E := NumberField.of_tower K L E
  let : IsGalois K E := IsGalois.of_algEquiv e
  let : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E L
  let artin : RayClassGroup m ⧸ H ≃* (E ≃ₐ[K] E) :=
    (QuotientGroup.congr H S a rfl).trans
      ((IsGalois.normalAutEquivQuotient S).trans (AlgEquiv.autCongr e))
  have ha (c : RayClassGroup m) :
      artin (QuotientGroup.mk' H c) = (a c).restrictNormal E := by
    change AlgEquiv.autCongr e ((a c).restrictNormal F) = (a c).restrictNormal E
    apply AlgEquiv.ext
    intro x
    apply (algebraMap E L).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact (a c).restrictNormal_commutes F (e.symm x)
  refine ⟨E, inferInstance, inferInstance, artin, fun P _ ↦ ⟨?_, ?_⟩⟩
  · have hE : IsAdmissibleModulus K E m := (isAdmissibleModulus_rayClassField m).tower_bot
    intro Q hQ hQP
    exact hE.isUnramifiedAt_of_integralIdealsPrimeTo P Q
  · intro Q hQ hQP
    obtain ⟨R, -, hR, hRQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q
      (⊥ : Ideal (𝓞 L)) (by simp)
    let : R.LiesOver (P : Ideal (𝓞 K)) := ⟨by rw [← Ideal.under_under (B := 𝓞 E), hRQ, hQP]⟩
    have hRArtin : IsArithFrobAt (𝓞 K) (a (idealClass m P)) R := by
      rw [rayClassArtinEquiv_apply]
      exact isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField m) P R
    rw [ha]
    change IsArithFrobAt (𝓞 K) ((a (idealClass m P)).restrictNormal E) Q
    rw [← hRQ]
    exact hRArtin.restrictNormal

private theorem rayRestrict_eq_artin {K B T : Type} [Field K] [NumberField K] [Field B]
    [NumberField B] [Field T] [Algebra K B] [Algebra K T] [Algebra B T] [IsScalarTower K B T]
    [IsGalois K B] (m : Modulus K) (H : Subgroup (RayClassGroup m))
    (artin : RayClassGroup m ⧸ H ≃* (B ≃ₐ[K] B)) (P : integralIdealsPrimeTo m)
    (hP : Algebra.IsUnramifiedIn (𝓞 B) (P : Ideal (𝓞 K)))
    (hArtin : ∀ R : Ideal (𝓞 B), R.IsPrime → R.under (𝓞 K) = (P : Ideal (𝓞 K)) →
      AlgHom.IsArithFrobAt
        (NumberField.RingOfIntegers.mapAlgHom (artin (QuotientGroup.mk' H (idealClass m P)))) R)
    (Q : Ideal (𝓞 T)) [Q.IsPrime] (hQ : Q.under (𝓞 K) = (P : Ideal (𝓞 K)))
    (σ : T ≃ₐ[K] T) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    σ.restrictNormal B = artin (QuotientGroup.mk' H (idealClass m P)) := by
  let R := Q.under (𝓞 B)
  have hRP : R.under (𝓞 K) = (P : Ideal (𝓞 K)) :=
    (Ideal.under_under (A := 𝓞 K) (B := 𝓞 B) Q).trans hQ
  let : R.LiesOver (P : Ideal (𝓞 K)) := ⟨hRP.symm⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) R := hP R inferInstance inferInstance
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt (hσ.restrictNormal (M := B))
    (hArtin R inferInstance hRP)

private theorem rayQuotientField_unique {K : Type} [Field K] [NumberField K]
    (m : Modulus K) (H : Subgroup (RayClassGroup m))
    {B C : IntermediateField K (SeparableClosure K)}
    (hB : Inputs.IsRayClassQuotientField K m H B)
    (hC : Inputs.IsRayClassQuotientField K m H C) : B = C := by
  classical
  obtain ⟨hBn, hBg, aB, haB⟩ := hB
  obtain ⟨hCn, hCg, aC, haC⟩ := hC
  let T := B ⊔ C
  have : NumberField T := NumberField.of_module_finite K T
  have : IsGalois K T := ⟨⟩
  let : Algebra B T := (inclusion (show B ≤ T from le_sup_left)).toAlgebra
  let : Algebra C T := (inclusion (show C ≤ T from le_sup_right)).toAlgebra
  have : IsScalarTower K B T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K C T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower B T (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower C T (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- Realize each restriction to the compositum as Frobenius away from the modulus.
  -- The common quotient class then detects whether it fixes either candidate field.
  have hfix (s : SeparableClosure K ≃ₐ[K] SeparableClosure K) :
      s ∈ B.fixingSubgroup ↔ s ∈ C.fixingSubgroup := by
    let σ := s.restrictNormal T
    have hi := NumberField.Chebotarev.infinite_frobeniusPrimeSet K T (ConjClasses.mk σ)
    obtain ⟨p, hp, hpm⟩ := (hi.sdiff m.support.finite_toSet).nonempty
    let P : integralIdealsPrimeTo m := ⟨p.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
      (Modulus.isCoprimeTo_iff.mpr ⟨p.ne_bot, fun v hv hd ↦ hpm (by
        have hvp := (p.isPrime.isMaximal p.ne_bot).eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hd)
        exact (IsDedekindDomain.HeightOneSpectrum.ext hvp).symm ▸ hv)⟩)⟩
    obtain ⟨Q, hQ⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hp
    have hQP : Q.1.under (𝓞 K) = (P : Ideal (𝓞 K)) := (Ideal.over_def Q.1 p.asIdeal).symm
    have hBr := haB P p.isPrime
    have hCr := haC P p.isPrime
    have hb := rayRestrict_eq_artin m H aB P hBr.1 hBr.2 Q.1 hQP σ hQ
    have hc := rayRestrict_eq_artin m H aC P hCr.1 hCr.2 Q.1 hQP σ hQ
    rw [B.mem_fixingSubgroup_iff, C.mem_fixingSubgroup_iff,
      ← AlgEquiv.restrictNormal_eq_one_iff, ← AlgEquiv.restrictNormal_eq_one_iff]
    change AlgEquiv.restrictNormalHom B s = 1 ↔ AlgEquiv.restrictNormalHom C s = 1
    rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply B T,
      IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply C T]
    change σ.restrictNormal B = 1 ↔ σ.restrictNormal C = 1
    rw [hb, hc, ← (aB.map_one), ← (aC.map_one), aB.injective.eq_iff, aC.injective.eq_iff]
  have hsub : B.fixingSubgroup = C.fixingSubgroup := Subgroup.ext hfix
  simpa only [InfiniteGalois.fixedField_fixingSubgroup] using congrArg fixedField hsub

private theorem rayQuotientReciprocity_small : Inputs.RayClassQuotientReciprocity.{0} := by
  intro K _ _ m H
  obtain ⟨E, hE⟩ := rayQuotientField_exists K m H
  exact ⟨E, hE, fun _ h ↦ rayQuotientField_unique m H h hE⟩

/-- Existence and uniqueness of the field realizing a ray class quotient by its prime Artin law.
Used in `thm:law`. -/
@[blueprint "lem_ray_quotient_reciprocity"]
theorem rayQuotientReciprocity : Inputs.RayClassQuotientReciprocity := by
  intro K _ _ m H
  -- Tau Ceti constructs the ray class field in universe zero. Work there using a finite
  -- rational basis, then transport the field and its prime Artin law back along the isomorphism.
  have : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let K₀ := Shrink.{0} K
  let e : K ≃+* K₀ := (Shrink.ringEquiv K).symm
  let : NumberField K₀ := NumberField.of_ringEquiv K K₀ e
  have : Module.IsTorsionFree K₀ (SeparableClosure K₀) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (algebraMap K₀ (SeparableClosure K₀)).injective
  have : IsAlgClosure K (SeparableClosure K) := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure K₀ (SeparableClosure K₀) := ⟨inferInstance, inferInstance⟩
  exact rayClassQuotientOfEquiv e (IsAlgClosure.equivOfEquiv _ _ e)
    (IsAlgClosure.equivOfEquiv_algebraMap _ _ e) m H
    (rayQuotientReciprocity_small K₀ (mapRayModulus e m) (H.map (mapRayClassEquiv e m).toMonoidHom))

end PartitionParityEtaPowers.Trace
