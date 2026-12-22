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
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
public import PartitionParityEtaPowers.Trace.RayClass.ScalarGroup

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.SetTheory.Cardinal.Finite
import PartitionParityEtaPowers.Trace.Ray.Ideals
import PartitionParityEtaPowers.Trace.Ray.IntegralModel
import PartitionParityEtaPowers.Trace.RayClass.Descent
import PartitionParityEtaPowers.Trace.RayClass.QuotientReciprocity
import PartitionParityEtaPowers.Trace.RayClass.Transport

/-! # The finite field governing the exceptional coefficients -/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- The prime Artin law for the scalar quotient: at every prime of the base away from the ray
modulus, the extension is unramified and the class maps to arithmetic Frobenius at every prime
above it. Used in `thm:law`. -/
def RayArtinLaw (k : ℕ) (B : Type*) [Field B] [NumberField B] [Algebra RayField B]
    (artin : RayScalarGroup k ≃* (B ≃ₐ[RayField] B)) : Prop :=
  ∀ P : RayIntegralIdeal k, (P : Ideal (𝓞 RayField)).IsPrime →
    Algebra.IsUnramifiedIn (𝓞 B) (P : Ideal (𝓞 RayField)) ∧
      ∀ Q : Ideal (𝓞 B), Q.IsPrime → Q.under (𝓞 RayField) = (P : Ideal (𝓞 RayField)) →
        (NumberField.RingOfIntegers.mapAlgHom (artin (rayIdealClass k P))).IsArithFrobAt Q

private abbrev Ω := SeparableClosure RayField

/-- The quadratic base field `ℚ(√-6)` is Galois over `ℚ`. Used in `cor:exceptionalrange`. -/
local instance : IsGalois ℚ RayField := rayIntegralModel.1

private lemma rayAut_cases (e : RayField ≃ₐ[ℚ] RayField) :
    e = AlgEquiv.refl ∨ e = rayConjugation := by
  have hω : (QuadraticAlgebra.omega : RayField) ^ 2 = (-6 : RayField) := by
    ext <;> simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
  have he : e QuadraticAlgebra.omega ^ 2 = (QuadraticAlgebra.omega : RayField) ^ 2 := by
    rw [← map_pow, hω, map_neg, map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact Or.inl (AlgEquiv.coe_toAlgHom_injective (QuadraticAlgebra.algHom_ext he))
  · apply Or.inr
    apply AlgEquiv.coe_toAlgHom_injective
    apply QuadraticAlgebra.algHom_ext
    change e QuadraticAlgebra.omega = rayConjugation QuadraticAlgebra.omega
    rw [he]
    ext <;> simp [rayConjugation, QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.re_star]

private lemma ray_conj_involutive (P : Ideal (𝓞 RayField)) : rayConj (rayConj P) = P := by
  let c := NumberField.RingOfIntegers.mapRingEquiv rayConjugation.toRingEquiv
  have hc : c.toRingHom.comp c.toRingHom = RingHom.id (𝓞 RayField) := by
    apply RingHom.ext
    intro x
    apply NumberField.RingOfIntegers.ext
    change rayConjugation (rayConjugation (x : RayField)) = (x : RayField)
    simp [rayConjugation]
  change (P.map c.toRingHom).map c.toRingHom = P
  rw [Ideal.map_map, hc, Ideal.map_id]

/-- The quotient automorphism for a base automorphism sends each prime-to-modulus ideal class to
the class of its image ideal. Used in `cor:exceptionalrange`. -/
private lemma scalarTransport (k : ℕ) (hk : 3 ≤ k) (e : RayField ≃ₐ[ℚ] RayField) :
    ∃ c : RayScalarGroup k ≃* RayScalarGroup k,
      ∀ P' : RayIntegralIdeal k, ∃ P : RayIntegralIdeal k,
        (P : Ideal (𝓞 RayField)).map (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv) =
          (P' : Ideal (𝓞 RayField)) ∧ c (rayIdealClass k P) = rayIdealClass k P' := by
  rcases rayAut_cases e with he | he
  · refine ⟨MulEquiv.refl _, fun P ↦ ⟨P, ?_, rfl⟩⟩
    have hid : (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv).toRingHom =
        RingHom.id (𝓞 RayField) := by
      rw [he]
      exact RingHom.ext fun _ ↦ rfl
    change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv).toRingHom P.val = P.val
    rw [hid, Ideal.map_id]
  · obtain ⟨_, _, _, c, _, _, _, hc, _⟩ := rayScalarDescent k hk
    refine ⟨c, fun P' ↦ ?_⟩
    obtain ⟨P, hP, _⟩ := hc P'
    obtain ⟨J, hJ, hj⟩ := hc P
    have hJP : J = P' := Subtype.ext
      (hJ.trans ((congrArg rayConj hP).trans (ray_conj_involutive P')))
    refine ⟨P, ?_, ?_⟩
    · rw [he]
      exact hJ.symm.trans (congrArg Subtype.val hJP)
    · exact hj.symm.trans (congrArg (rayIdealClass k) hJP)

private lemma rayArtinLaw_transport (k : ℕ) {B C : Type*} [Field B] [Field C]
    [NumberField B] [NumberField C] [Algebra RayField B] [Algebra RayField C]
    (e : RayField ≃+* RayField) (f : B ≃+* C)
    (hf : ∀ x : RayField, f (algebraMap RayField B x) = algebraMap RayField C (e x))
    (c : RayScalarGroup k ≃* RayScalarGroup k)
    (hc : ∀ P' : RayIntegralIdeal k, ∃ P : RayIntegralIdeal k,
      (P : Ideal (𝓞 RayField)).map (NumberField.RingOfIntegers.mapRingEquiv e) =
        (P' : Ideal (𝓞 RayField)) ∧ c (rayIdealClass k P) = rayIdealClass k P')
    (a : RayScalarGroup k ≃* (B ≃ₐ[RayField] B)) (ha : RayArtinLaw k B a) :
    RayArtinLaw k C ((c.symm.trans a).trans (rayAutEquiv e f hf)) := by
  let eO := NumberField.RingOfIntegers.mapRingEquiv e
  let fO := NumberField.RingOfIntegers.mapRingEquiv f
  intro P' hP'
  obtain ⟨P, hPmap, hclass⟩ := hc P'
  have hP : (P : Ideal (𝓞 RayField)).IsPrime :=
    (rayInt_map_prime_iff eO P).mp (hPmap.symm ▸ hP')
  obtain ⟨hu, haP⟩ := ha P hP
  have hPne : (P : Ideal (𝓞 RayField)) ≠ ⊥ := (rayIntegralIdeal_mem_iff k P).mp P.property |>.1
  refine ⟨?_, ?_⟩
  · rw [← hPmap]
    exact (rayInt_map_unramified_iff e f hf P hPne).mpr hu
  · intro Q' hQ' hQ'P
    obtain ⟨Q, rfl⟩ := fO.idealComapOrderIso.symm.surjective Q'
    have hQ : Q.IsPrime := (rayInt_map_prime_iff fO Q).mp hQ'
    have hQP : Q.under (𝓞 RayField) = P.val := by
      apply eO.idealComapOrderIso.symm.injective
      change (Q.under (𝓞 RayField)).map eO = P.val.map eO
      exact (rayInt_map_under e f hf Q).symm.trans (hQ'P.trans hPmap.symm)
    simp only [MulEquiv.trans_apply, ← hclass, MulEquiv.symm_apply_apply]
    exact (rayInt_map_frob_iff e f hf Q _).mpr (haP Q hQ hQP)

private noncomputable def rayImage (B : IntermediateField RayField Ω) (s : Ω ≃ₐ[ℚ] Ω) :
    IntermediateField RayField Ω :=
  (B.toSubfield.comap s.symm.toRingEquiv).toIntermediateField fun x ↦ by
    change s.symm (algebraMap RayField Ω x) ∈ B
    rw [← AlgEquiv.restrictNormal_commutes]
    exact B.algebraMap_mem _

private noncomputable def rayImageEquiv (B : IntermediateField RayField Ω)
    (s : Ω ≃ₐ[ℚ] Ω) : B ≃+* rayImage B s where
  toFun x := ⟨s x, by
    change s.symm (s (x : Ω)) ∈ B
    rw [s.symm_apply_apply]
    exact x.property⟩
  invFun y := ⟨s.symm y, y.property⟩
  left_inv x := Subtype.ext (s.symm_apply_apply x)
  right_inv y := Subtype.ext (s.apply_symm_apply y)
  map_mul' x y := Subtype.ext (s.map_mul x y)
  map_add' x y := Subtype.ext (s.map_add x y)

private lemma rayImage_realizes {k : ℕ} (hk : 3 ≤ k)
    (B : IntermediateField RayField Ω) [NumberField B] [IsGalois RayField B]
    (s : Ω ≃ₐ[ℚ] Ω) (a : RayScalarGroup k ≃* (B ≃ₐ[RayField] B)) (ha : RayArtinLaw k B a) :
    Inputs.IsRayClassQuotientField RayField (rayModulus k)
      (Inputs.scalarRayClasses RayField (24 * etaL k)) (rayImage B s) := by
  let C := rayImage B s
  let e := s.restrictNormal RayField
  let f := rayImageEquiv B s
  have hf (x : RayField) : f (algebraMap RayField B x) = algebraMap RayField C (e x) :=
    Subtype.ext (s.restrictNormal_commutes RayField x).symm
  have hcomp : (algebraMap RayField C).comp (e.toRingEquiv : RayField →+* RayField) =
      (f : B →+* C).comp (algebraMap RayField B) := RingHom.ext fun x ↦ (hf x).symm
  let : NumberField C := NumberField.of_ringEquiv B C f
  obtain ⟨c, hc⟩ := scalarTransport k hk e
  exact ⟨inferInstance, IsGalois.of_equiv_equiv hcomp,
    (c.symm.trans a).trans (rayAutEquiv e.toRingEquiv f hf),
    rayArtinLaw_transport k e.toRingEquiv f hf c hc a ha⟩

private lemma ray_normal_over_rat {k : ℕ} (hk : 3 ≤ k)
    (B : IntermediateField RayField Ω) [NumberField B] [IsGalois RayField B]
    (a : RayScalarGroup k ≃* (B ≃ₐ[RayField] B)) (ha : RayArtinLaw k B a)
    (hunique : ∀ C : IntermediateField RayField Ω,
      Inputs.IsRayClassQuotientField RayField (rayModulus k)
        (Inputs.scalarRayClasses RayField (24 * etaL k)) C → C = B) : Normal ℚ B := by
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ RayField Ω
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  have : Normal ℚ Ω := IsAlgClosure.normal ℚ Ω
  apply IntermediateField.restrictScalars_normal.mp
  apply IntermediateField.normal_iff_forall_map_eq'.mpr
  intro s
  have hC : rayImage B s = B := hunique _ (rayImage_realizes hk B s a ha)
  calc
    (B.restrictScalars ℚ).map s.toAlgHom = (rayImage B s).restrictScalars ℚ := by
      ext x
      rw [IntermediateField.mem_map]
      change (∃ y : Ω, y ∈ B ∧ s y = x) ↔ s.symm x ∈ B
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [AlgEquiv.symm_apply_apply] using hy
      · intro hx
        exact ⟨s.symm x, hx, s.apply_symm_apply x⟩
    _ = B.restrictScalars ℚ := by rw [hC]

private lemma ray_unramified_over_rat {k : ℕ} {B : Type*} [Field B] [NumberField B]
    [Algebra RayField B] (a : RayScalarGroup k ≃* (B ≃ₐ[RayField] B))
    (ha : RayArtinLaw k B a) (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (hp₃ : p ≠ 3) :
    Algebra.IsUnramifiedIn (𝓞 B) (Ideal.span {(p : ℤ)}) := by
  let pZ := Ideal.span {(p : ℤ)}
  have hp24 : ¬ p ∣ 24 := by
    intro h
    have h' : p ∣ (2 ^ 3 * 3 : ℕ) := h
    rcases hp.dvd_mul.mp h' with h | h
    · exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact hp₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hK : Algebra.IsUnramifiedIn (𝓞 RayField) pZ := by
    apply (NumberField.not_dvd_discr_iff_isUnramifiedIn RayField (𝓞 RayField) hpZ).mp
    rw [rayIntegralModel.2.2.2.2.1]
    intro h
    exact hp24 (by exact_mod_cast (dvd_neg.mp h : (p : ℤ) ∣ 24))
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro Q hQ hQp
  let P := Q.under (𝓞 RayField)
  let : Q.LiesOver P := Ideal.over_under Q
  let : P.IsPrime := inferInstance
  have hPp : P.LiesOver pZ := ⟨by rw [Ideal.under_under]; exact Ideal.over_def Q pZ⟩
  have hp_mem : (p : 𝓞 RayField) ∈ P := by
    simpa using (Ideal.mem_of_liesOver P pZ (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  have hP_ne : P ≠ ⊥ := by
    intro h
    exact hp.ne_zero (by simpa [h] using hp_mem)
  have hpc : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (fun h ↦ hp24 (h.trans (by decide)))
  have hc : IsCoprime (p : 𝓞 RayField) 6 := by
    simpa using hpc.isCoprime.map (Int.castRingHom (𝓞 RayField))
  have hP₆ : IsCoprime P (Ideal.span {(6 : 𝓞 RayField)}) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    apply top_unique
    rw [← (Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc]
    exact sup_le_sup_right ((Ideal.span_singleton_le_iff_mem P).mpr hp_mem) _
  let PR : RayIntegralIdeal k := ⟨P, (rayIntegralIdeal_mem_iff k P).mpr ⟨hP_ne, hP₆⟩⟩
  have hu := (ha PR inferInstance).1
  rw [Ideal.ramificationIdx_tower (R := ℤ) P Q,
    hK.ramificationIdx_eq_one hPp, hu.ramificationIdx_eq_one (Ideal.over_under Q), mul_one]

/-- The scalar quotient is realized by a Galois extension of `ℚ` of degree `96 L_k`, unramified
outside `2, 3`, with the prime Artin law over `RayField`. Used in `thm:law` and
`cor:exceptionalrange`. -/
@[blueprint "lem_ray_governing_field"]
theorem rayGoverningField (k : ℕ) (hk : 3 ≤ k) :
    ∃ (B : IntermediateField RayField (SeparableClosure RayField)) (hB : NumberField B),
      letI : NumberField B := hB
      IsGalois ℚ B ∧ Module.finrank ℚ B = 96 * etaL k ∧
        (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 →
          Algebra.IsUnramifiedIn (𝓞 B) (Ideal.span {(p : ℤ)})) ∧
        IsGalois RayField B ∧ ∃ artin : RayScalarGroup k ≃* (B ≃ₐ[RayField] B),
          RayArtinLaw k B artin := by
  obtain ⟨B, hReal, hunique⟩ := rayQuotientReciprocity RayField (rayModulus k)
    (Inputs.scalarRayClasses RayField (24 * etaL k))
  obtain ⟨hB, hBK, a, ha⟩ := hReal
  let : NumberField B := hB
  let : IsGalois RayField B := hBK
  have hdeg : Module.finrank RayField B = 48 * etaL k := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr a.toEquiv]
    exact rayQuotientSize k hk
  have hdegree : Module.finrank ℚ B = 96 * etaL k := by
    rw [← Module.finrank_mul_finrank ℚ RayField B, rayIntegralModel.2.1, hdeg]
    omega
  have hnorm : Normal ℚ B := ray_normal_over_rat hk B a ha hunique
  exact ⟨B, hB, isGalois_iff.mpr ⟨inferInstance, hnorm⟩, hdegree,
    ray_unramified_over_rat a ha, hBK, a, ha⟩

end PartitionParityEtaPowers.Trace
