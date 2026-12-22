/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import PartitionParityEtaPowers.Inputs.Field
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
import TauCeti.RingTheory.DedekindDomain.Ideal.Congruence

/-! # Transport of ray classes along a number field isomorphism -/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors

namespace PartitionParityEtaPowers.Trace

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The modulus transported along an isomorphism of number fields. Used in
`cor:exceptionalrange`. -/
def mapRayModulus (e : K ≃+* L) (m : Modulus K) : Modulus L where
  finitePart := m.finitePart.map (RingOfIntegers.mapRingEquiv e)
  finitePart_ne_bot :=
    (Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv e).injective).not.mpr
      m.finitePart_ne_bot
  infinitePart := m.infinitePart.map (InfinitePlace.realEquivOfRingEquiv e).toEmbedding

private theorem mapRayModulus_coprime_iff (e : K ≃+* L) (m : Modulus K) (I : Ideal (𝓞 K)) :
    I.map (RingOfIntegers.mapRingEquiv e) ∈ integralIdealsPrimeTo (mapRayModulus e m) ↔
      I ∈ integralIdealsPrimeTo m := by
  simp only [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
  let f := (RingOfIntegers.mapRingEquiv e).idealComapOrderIso.symm
  change f I ≠ ⊥ ∧ f I ⊔ f m.finitePart = ⊤ ↔ I ≠ ⊥ ∧ I ⊔ m.finitePart = ⊤
  simp only [← f.map_bot, ← f.map_top, ← f.map_sup, f.injective.eq_iff, ne_eq]

private def mapRayIntegralIdeal (e : K ≃+* L) (m : Modulus K) :
    integralIdealsPrimeTo m ≃* integralIdealsPrimeTo (mapRayModulus e m) := by
  let f := (RingOfIntegers.mapRingEquiv e).idealComapOrderIso.symm
  let g : integralIdealsPrimeTo m →* integralIdealsPrimeTo (mapRayModulus e m) := by
    refine { toFun := fun I ↦ ⟨f I.val, (mapRayModulus_coprime_iff e m I.val).mpr I.property⟩
             map_one' := ?_, map_mul' := ?_ }
    · apply Subtype.ext
      change f (1 : Ideal (𝓞 K)) = (1 : Ideal (𝓞 L))
      simpa only [Ideal.one_eq_top] using f.map_top
    · intro I J
      apply Subtype.ext
      change Ideal.map (RingOfIntegers.mapRingEquiv e) (I.val * J.val) = _
      exact Ideal.map_mul _ _ _
  refine MulEquiv.ofBijective g ⟨fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)), ?_⟩
  intro I
  obtain ⟨J, hJ⟩ := f.surjective I.val
  have hJM : J.map (RingOfIntegers.mapRingEquiv e) ∈ integralIdealsPrimeTo (mapRayModulus e m) :=
    show f J ∈ integralIdealsPrimeTo (mapRayModulus e m) from hJ ▸ I.property
  exact ⟨⟨J, (mapRayModulus_coprime_iff e m J).mp hJM⟩, Subtype.ext hJ⟩

private theorem idealClass_eq_one_iff_integral (m : Modulus K) (I : integralIdealsPrimeTo m) :
    idealClass m I = 1 ↔ ∃ a : 𝓞 K, (I : Ideal (𝓞 K)) = Ideal.span {a} ∧
      a - 1 ∈ m.finitePart ∧
      ∀ w ∈ m.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.2 (a : K) := by
  rw [idealClass_eq_one_iff]
  constructor
  · rintro ⟨x, hx, hI⟩
    have hxI : (x : K) ∈ ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [hI]
      exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨a, -, ha⟩ := (FractionalIdeal.mem_coeIdeal _).mp hxI
    have ha' : (x : K) = algebraMap (𝓞 K) K a := ha.symm
    refine ⟨a, FractionalIdeal.coeIdeal_injective (K := K) ?_, ?_, ?_⟩
    · change ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = (Ideal.span {a} : Ideal (𝓞 K))
      rwa [FractionalIdeal.coeIdeal_span_singleton, ← ha']
    · exact (Ideal.mem_congruenceSubgroup_iff_sub_one_mem ha').mp
        (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp hx).1
    · intro w hw
      change 0 < InfinitePlace.embedding_of_isReal w.2 (algebraMap (𝓞 K) K a)
      rw [← ha']
      exact (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp hx).2 w hw
  · rintro ⟨a, hI, ha, hw⟩
    have hane : a ≠ 0 := by
      intro h
      exact ((Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp
        I.property)).1 (by simpa [h] using hI))
    let x := Units.mk0 (algebraMap (𝓞 K) K a)
      (fun h ↦ hane (IsFractionRing.injective (𝓞 K) K (h.trans (map_zero _).symm)))
    have hx : (x : K) = algebraMap (𝓞 K) K a := rfl
    exact ⟨x, isCongrOne_iff_mem_congruenceSubgroup_and_pos.mpr
      ⟨(Ideal.mem_congruenceSubgroup_iff_sub_one_mem hx).mpr ha, hw⟩,
      by rw [hx, ← FractionalIdeal.coeIdeal_span_singleton, hI]⟩

private theorem mapRayIntegralIdeal_class_eq_one_iff (e : K ≃+* L) (m : Modulus K)
    (I : integralIdealsPrimeTo m) :
    idealClass (mapRayModulus e m) (mapRayIntegralIdeal e m I) = 1 ↔ idealClass m I = 1 := by
  let f := RingOfIntegers.mapRingEquiv e
  rw [idealClass_eq_one_iff_integral, idealClass_eq_one_iff_integral, f.surjective.exists]
  refine exists_congr fun a ↦ ?_
  change Ideal.map f I.val = _ ∧ f a - 1 ∈ Ideal.map f m.finitePart ∧ _ ↔ _
  have hspan : (Ideal.span {a}).map f = Ideal.span {f a} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← hspan, ← RingEquiv.idealComapOrderIso_symm_apply,
    ← RingEquiv.idealComapOrderIso_symm_apply, f.idealComapOrderIso.symm.injective.eq_iff,
    ← map_one f, ← map_sub, Ideal.mem_map_iff_of_surjective f f.surjective]
  simp only [f.injective.eq_iff, exists_eq_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  let er := InfinitePlace.realEquivOfRingEquiv e
  change (∀ w ∈ m.infinitePart.map er.toEmbedding,
    0 < InfinitePlace.embedding_of_isReal w.2 (e (a : K))) ↔ _
  have hpos (w : {w : InfinitePlace K // w.IsReal}) :
      InfinitePlace.embedding_of_isReal (er w).2 (e (a : K)) =
        InfinitePlace.embedding_of_isReal w.2 (a : K) := by
    simp only [er, InfinitePlace.coe_realEquivOfRingEquiv,
      InfinitePlace.embedding_of_isReal_equivOfRingEquiv, RingHom.comp_apply]
    rw [show (e.symm : L →+* K) (e (a : K)) = (a : K) from e.symm_apply_apply _]
  constructor
  · intro h w hw
    rw [← hpos w]
    exact h (er w) (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact (hpos v).symm ▸ h v hv

private def mapRayClassHom (e : K ≃+* L) (m : Modulus K) :
    RayClassGroup m →* RayClassGroup (mapRayModulus e m) :=
  idealClassLift ((idealClass _).comp (mapRayIntegralIdeal e m).toMonoidHom)
    (fun I ↦ (mapRayIntegralIdeal_class_eq_one_iff e m I).mpr)

private theorem mapRayClassHom_idealClass (e : K ≃+* L) (m : Modulus K)
    (I : integralIdealsPrimeTo m) :
    mapRayClassHom e m (idealClass m I) = idealClass _ (mapRayIntegralIdeal e m I) :=
  idealClassLift_idealClass _ _ I

/-- A number field isomorphism transports the ray class group at any modulus. Used in
`cor:exceptionalrange`. -/
def mapRayClassEquiv (e : K ≃+* L) (m : Modulus K) :
    RayClassGroup m ≃* RayClassGroup (mapRayModulus e m) := by
  refine MulEquiv.ofBijective (mapRayClassHom e m) ⟨?_, ?_⟩
  · refine (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr ?_)
    intro c hc
    rw [Subgroup.mem_bot]
    obtain ⟨I, rfl⟩ := idealClass_surjective m c
    change mapRayClassHom e m (idealClass m I) = 1 at hc
    rw [mapRayClassHom_idealClass] at hc
    exact (mapRayIntegralIdeal_class_eq_one_iff e m I).mp hc
  · exact idealClassLift_surjective _
      ((idealClass_surjective _).comp (mapRayIntegralIdeal e m).surjective)

private theorem mapRayClassEquiv_idealClass (e : K ≃+* L) (m : Modulus K)
    (I : integralIdealsPrimeTo m) :
    mapRayClassEquiv e m (idealClass m I) = idealClass _ (mapRayIntegralIdeal e m I) :=
  idealClassLift_idealClass _ _ I

section AlgebraTransport

variable {B C : Type*} [Field B] [Field C] [Algebra K B] [Algebra L C]
  (e : K ≃+* L) (f : B ≃+* C)
  (hf : ∀ x : K, f (algebraMap K B x) = algebraMap L C (e x))

omit [NumberField K] [NumberField L] in
include hf in
private theorem rayTransport_symm_commutes (y : L) :
    f.symm (algebraMap L C y) = algebraMap K B (e.symm y) := by
  apply f.injective
  rw [f.apply_symm_apply, hf, e.apply_symm_apply]

include hf in
private def rayTransportAut (σ : B ≃ₐ[K] B) : C ≃ₐ[L] C where
  toRingEquiv := f.symm.trans (σ.toRingEquiv.trans f)
  commutes' y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    change f (σ (f.symm (algebraMap L C (e x)))) = algebraMap L C (e x)
    rw [← hf, f.symm_apply_apply, σ.commutes]

include hf in
/-- Conjugation by a field isomorphism identifies the automorphism groups of the two extensions.
Used in `cor:exceptionalrange`. -/
def rayAutEquiv : (B ≃ₐ[K] B) ≃* (C ≃ₐ[L] C) where
  toFun := rayTransportAut e f hf
  invFun := rayTransportAut e.symm f.symm (rayTransport_symm_commutes e f hf)
  left_inv σ := AlgEquiv.ext fun x ↦ by
    change f.symm (f (σ (f.symm (f x)))) = σ x
    simp
  right_inv σ := AlgEquiv.ext fun y ↦ by
    change f (f.symm (σ (f (f.symm y)))) = σ y
    simp
  map_mul' σ τ := AlgEquiv.ext fun y ↦ by
    change f (σ (τ (f.symm y))) = f (σ (f.symm (f (τ (f.symm y)))))
    rw [f.symm_apply_apply]

local notation "e𝓞" => RingOfIntegers.mapRingEquiv e
local notation "f𝓞" => RingOfIntegers.mapRingEquiv f

omit [NumberField K] [NumberField L] in
include hf in
private theorem rayInt_commutes (a : 𝓞 K) :
    f𝓞 (algebraMap (𝓞 K) (𝓞 B) a) = algebraMap (𝓞 L) (𝓞 C) (e𝓞 a) :=
  RingOfIntegers.ext (hf (a : K))

private theorem rayInt_map_mem {R S : Type*} [CommRing R] [CommRing S]
    (g : R ≃+* S) (I : Ideal R) (a : R) : g a ∈ I.map g ↔ a ∈ I := by
  change g a ∈ I.map (g : R →+* S) ↔ a ∈ I
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap]
  change g.symm (g a) ∈ I ↔ a ∈ I
  rw [g.symm_apply_apply]

omit [NumberField K] [NumberField L] in
include hf in
/-- Under an isomorphism of number-field extensions, ideal transport commutes with contraction.
Used in `cor:exceptionalrange`. -/
theorem rayInt_map_under (Q : Ideal (𝓞 B)) :
    (Q.map f𝓞).under (𝓞 L) = (Q.under (𝓞 K)).map e𝓞 := by
  ext y
  obtain ⟨x, rfl⟩ := (e𝓞).surjective y
  rw [rayInt_map_mem, Ideal.mem_under, ← rayInt_commutes e f hf, rayInt_map_mem]
  rfl

/-- A ring equivalence preserves and reflects primality of ideals. Used in
`cor:exceptionalrange`. -/
theorem rayInt_map_prime_iff {R S : Type*} [CommRing R] [CommRing S]
    (g : R ≃+* S) (I : Ideal R) : (I.map g).IsPrime ↔ I.IsPrime := by
  constructor
  · intro h
    have heq : (I.map g).comap (g : R →+* S) = I := g.idealComapOrderIso.apply_symm_apply I
    exact heq ▸ h.comap (g : R →+* S)
  · intro h
    change (I.map (g : R →+* S)).IsPrime
    rw [Ideal.map_comap_of_equiv]
    exact h.comap (g.symm : S →+* R)

include hf in
/-- Unramifiedness at a nonzero prime ideal is invariant under a compatible isomorphism. Used in
`cor:exceptionalrange`. -/
theorem rayInt_map_unramified_iff [NumberField B] [NumberField C] (P : Ideal (𝓞 K))
    (hP : P ≠ ⊥) :
    Algebra.IsUnramifiedIn (𝓞 C) (P.map e𝓞) ↔ Algebra.IsUnramifiedIn (𝓞 B) P := by
  have hmap : (algebraMap (𝓞 L) (𝓞 C)).comp (e𝓞 : 𝓞 K →+* 𝓞 L) =
      (f𝓞 : 𝓞 B →+* 𝓞 C).comp (algebraMap (𝓞 K) (𝓞 B)) :=
    RingHom.ext fun x ↦ (rayInt_commutes e f hf x).symm
  have hram (Q : Ideal (𝓞 B)) :
      Ideal.ramificationIdx' (P.map e𝓞) (Q.map f𝓞) = Ideal.ramificationIdx' P Q := by
    unfold Ideal.ramificationIdx'
    congr 1
    ext n
    change (P.map (e𝓞 : 𝓞 K →+* 𝓞 L)).map (algebraMap (𝓞 L) (𝓞 C)) ≤
      (Q.map (f𝓞 : 𝓞 B →+* 𝓞 C)) ^ n ↔ _
    rw [Ideal.map_map, hmap, ← Ideal.map_map, ← Ideal.map_pow]
    let j := (f𝓞).idealComapOrderIso.symm
    change j (P.map (algebraMap (𝓞 K) (𝓞 B))) ≤ j (Q ^ n) ↔ _
    exact j.le_iff_le
  have hpmap : P.map e𝓞 ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (e𝓞).injective).not.mpr hP
  have hlies (Q : Ideal (𝓞 B)) : (Q.map f𝓞).LiesOver (P.map e𝓞) ↔ Q.LiesOver P := by
    rw [Ideal.liesOver_iff, Ideal.liesOver_iff, rayInt_map_under e f hf]
    exact (e𝓞).idealComapOrderIso.symm.injective.eq_iff
  have hr (Q : Ideal (𝓞 B)) [Q.IsPrime] [Q.LiesOver P] :
      (Q.map f𝓞).ramificationIdx (𝓞 L) = Q.ramificationIdx (𝓞 K) := by
    have : (Q.map f𝓞).IsPrime := (rayInt_map_prime_iff f𝓞 Q).mpr inferInstance
    have : (Q.map f𝓞).LiesOver (P.map e𝓞) := (hlies Q).mpr inferInstance
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (P.map e𝓞) (Q.map f𝓞) hpmap,
      ← Ideal.ramificationIdx'_eq_ramificationIdx P Q hP, hram]
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one,
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · intro h Q _ hQ
    have : (Q.map f𝓞).IsPrime := (rayInt_map_prime_iff f𝓞 Q).mpr inferInstance
    exact (hr Q).symm.trans (h (Q.map f𝓞) ((hlies Q).mpr hQ))
  · intro h Q' hQ' hQ'P
    obtain ⟨Q, rfl⟩ := (RingEquiv.idealComapOrderIso f𝓞).symm.surjective Q'
    have : Q.IsPrime := (rayInt_map_prime_iff f𝓞 Q).mp hQ'
    have : Q.LiesOver P := (hlies Q).mp hQ'P
    exact (hr Q).trans (h Q inferInstance)

omit [NumberField K] [NumberField L] in
include hf in
/-- Transport of arithmetic Frobenius preserves its congruence at the image prime. Used in
`cor:exceptionalrange`. -/
theorem rayInt_map_frob_iff (Q : Ideal (𝓞 B)) (σ : B ≃ₐ[K] B) :
    (RingOfIntegers.mapAlgHom (rayAutEquiv e f hf σ)).IsArithFrobAt (Q.map f𝓞) ↔
      (RingOfIntegers.mapAlgHom σ).IsArithFrobAt Q := by
  have hn : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Nat.card (𝓞 L ⧸ (Q.under (𝓞 K)).map e𝓞) :=
    Nat.card_congr (Ideal.quotientEquiv (Q.under (𝓞 K))
      ((Q.under (𝓞 K)).map (e𝓞 : 𝓞 K →+* 𝓞 L)) e𝓞 rfl).toEquiv
  unfold AlgHom.IsArithFrobAt
  rw [(f𝓞).surjective.forall, rayInt_map_under e f hf, ← hn]
  refine forall_congr' fun x ↦ ?_
  have hσ : RingOfIntegers.mapAlgHom (rayAutEquiv e f hf σ) (f𝓞 x) =
      f𝓞 (RingOfIntegers.mapAlgHom σ x) := by
    apply RingOfIntegers.ext
    change f (σ (f.symm (f (x : B)))) = f (σ (x : B))
    rw [f.symm_apply_apply]
  rw [hσ, ← map_pow, ← map_sub, rayInt_map_mem]

end AlgebraTransport

private def RayPrimeLaw (m : Modulus K) (H : Subgroup (RayClassGroup m))
    (B : Type*) [Field B] [Algebra K B]
    (artin : RayClassGroup m ⧸ H ≃* (B ≃ₐ[K] B)) : Prop :=
  ∀ P : integralIdealsPrimeTo m, (P : Ideal (𝓞 K)).IsPrime →
    Algebra.IsUnramifiedIn (𝓞 B) (P : Ideal (𝓞 K)) ∧
    ∀ Q : Ideal (𝓞 B), Q.IsPrime → Q.under (𝓞 K) = (P : Ideal (𝓞 K)) →
      (RingOfIntegers.mapAlgHom (artin (QuotientGroup.mk' H (idealClass m P)))).IsArithFrobAt Q

private theorem mapRayIntegralIdeal_coe (e : K ≃+* L) (m : Modulus K)
    (P : integralIdealsPrimeTo m) :
    (mapRayIntegralIdeal e m P : Ideal (𝓞 L)) =
      (P : Ideal (𝓞 K)).map (RingOfIntegers.mapRingEquiv e) :=
  rfl

private theorem rayPrimeLaw_transport_iff {B C : Type*} [Field B] [Field C]
    [NumberField B] [NumberField C] [Algebra K B] [Algebra L C]
    (e : K ≃+* L) (f : B ≃+* C) (h : ∀ x : K, f (algebraMap K B x) = algebraMap L C (e x))
    (m : Modulus K) (H : Subgroup (RayClassGroup m))
    (artin : RayClassGroup m ⧸ H ≃* (B ≃ₐ[K] B)) :
    let H' := H.map (mapRayClassEquiv e m).toMonoidHom
    let q := QuotientGroup.congr H H' (mapRayClassEquiv e m) rfl
    RayPrimeLaw m H B artin ↔
      RayPrimeLaw (mapRayModulus e m) H' C ((q.symm.trans artin).trans (rayAutEquiv e f h)) := by
  let H' := H.map (mapRayClassEquiv e m).toMonoidHom
  let q := QuotientGroup.congr H H' (mapRayClassEquiv e m) rfl
  let f𝓞 := RingOfIntegers.mapRingEquiv f
  let e𝓞 := RingOfIntegers.mapRingEquiv e
  change RayPrimeLaw m H B artin ↔
    RayPrimeLaw (mapRayModulus e m) H' C ((q.symm.trans artin).trans (rayAutEquiv e f h))
  unfold RayPrimeLaw
  rw [(mapRayIntegralIdeal e m).surjective.forall]
  refine forall_congr' fun P ↦ ?_
  simp only [mapRayIntegralIdeal_coe, rayInt_map_prime_iff]
  apply imp_congr_right
  intro _
  have hP : (P : Ideal (𝓞 K)) ≠ ⊥ :=
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp P.property)).1
  refine and_congr (rayInt_map_unramified_iff e f h P hP).symm ?_
  rw [(RingEquiv.idealComapOrderIso f𝓞).symm.surjective.forall]
  refine forall_congr' fun Q ↦ ?_
  simp only [RingEquiv.idealComapOrderIso_symm_apply, rayInt_map_prime_iff]
  apply imp_congr_right
  intro _
  have hunder : (Q.map f𝓞).under (𝓞 L) = (Q.under (𝓞 K)).map e𝓞 :=
    rayInt_map_under e f h Q
  rw [hunder]
  change (Q.under (𝓞 K) = (P : Ideal (𝓞 K)) → _) ↔
    (e𝓞.idealComapOrderIso.symm (Q.under (𝓞 K)) = e𝓞.idealComapOrderIso.symm P.val → _)
  rw [e𝓞.idealComapOrderIso.symm.injective.eq_iff]
  refine imp_congr_right fun _ ↦ ?_
  have hq : q (QuotientGroup.mk' H (idealClass m P)) =
      QuotientGroup.mk' H' (idealClass _ (mapRayIntegralIdeal e m P)) := by
    change QuotientGroup.mk' H' (mapRayClassEquiv e m (idealClass m P)) = _
    rw [mapRayClassEquiv_idealClass]
  simp only [MulEquiv.trans_apply, ← hq, MulEquiv.symm_apply_apply]
  exact (rayInt_map_frob_iff e f h Q _).symm

section FieldTransport

variable {S T : Type*} [Field S] [Field T] [Algebra K S] [Algebra L T]
  (e : K ≃+* L) (f : S ≃+* T) (h : ∀ x : K, f (algebraMap K S x) = algebraMap L T (e x))

include h in
private def mapRayField (B : IntermediateField K S) : IntermediateField L T :=
  (B.toSubfield.comap f.symm).toIntermediateField fun y ↦ by
    change f.symm (algebraMap L T y) ∈ B
    rw [rayTransport_symm_commutes e f h]
    exact B.algebraMap_mem _

include h in
private def mapRayFieldRingEquiv (B : IntermediateField K S) : B ≃+* mapRayField e f h B where
  toFun x := ⟨f x, by
    change f.symm (f (x : S)) ∈ B
    simpa only [f.symm_apply_apply] using x.property⟩
  invFun y := ⟨f.symm y, y.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv y := Subtype.ext (f.apply_symm_apply y)
  map_mul' x y := Subtype.ext (f.map_mul x y)
  map_add' x y := Subtype.ext (f.map_add x y)

omit [NumberField K] [NumberField L] in
include h in
private theorem mapRayFieldRingEquiv_commutes (B : IntermediateField K S) (x : K) :
    mapRayFieldRingEquiv e f h B (algebraMap K B x) = algebraMap L (mapRayField e f h B) (e x) :=
  Subtype.ext (h x)

include h in
private def mapRayFieldEquiv : IntermediateField K S ≃ IntermediateField L T where
  toFun := mapRayField e f h
  invFun := mapRayField e.symm f.symm (rayTransport_symm_commutes e f h)
  left_inv B := SetLike.ext fun x ↦ by
    change f.symm (f x) ∈ B ↔ x ∈ B
    rw [f.symm_apply_apply]
  right_inv C := SetLike.ext fun y ↦ by
    change f (f.symm y) ∈ C ↔ y ∈ C
    rw [f.apply_symm_apply]

end FieldTransport

private theorem rayFieldRealization_iff (e : K ≃+* L)
    (f : SeparableClosure K ≃+* SeparableClosure L)
    (h : ∀ x : K, f (algebraMap K (SeparableClosure K) x) = algebraMap L (SeparableClosure L) (e x))
    (m : Modulus K) (H : Subgroup (RayClassGroup m))
    (B : IntermediateField K (SeparableClosure K)) :
    Inputs.IsRayClassQuotientField K m H B ↔
      Inputs.IsRayClassQuotientField L (mapRayModulus e m)
        (H.map (mapRayClassEquiv e m).toMonoidHom) (mapRayFieldEquiv e f h B) := by
  let C := mapRayField e f h B
  let g : B ≃+* C := mapRayFieldRingEquiv e f h B
  have hg := mapRayFieldRingEquiv_commutes e f h B
  let H' := H.map (mapRayClassEquiv e m).toMonoidHom
  let q := QuotientGroup.congr H H' (mapRayClassEquiv e m) rfl
  let : Group (C ≃ₐ[L] C) := AlgEquiv.aut
  let a : (B ≃ₐ[K] B) ≃* (C ≃ₐ[L] C) := rayAutEquiv e g hg
  have hcomp : (algebraMap L C).comp (e : K →+* L) = (g : B →+* C).comp (algebraMap K B) :=
    RingHom.ext fun x ↦ (hg x).symm
  have hcomp' : (algebraMap K B).comp (e.symm : L →+* K) =
      (g.symm : C →+* B).comp (algebraMap L C) :=
    RingHom.ext fun y ↦ (rayTransport_symm_commutes e g hg y).symm
  change Inputs.IsRayClassQuotientField K m H B ↔
    Inputs.IsRayClassQuotientField L (mapRayModulus e m) H' C
  constructor
  · rintro ⟨hB, hBG, artin, hArtin⟩
    let : NumberField C := NumberField.of_ringEquiv B C g
    exact ⟨inferInstance, IsGalois.of_equiv_equiv hcomp,
      (q.symm.trans artin).trans a, (rayPrimeLaw_transport_iff e g hg m H artin).mp hArtin⟩
  · rintro ⟨hC, hCG, artin, hArtin⟩
    let : NumberField B := NumberField.of_ringEquiv C B g.symm
    let artinB : RayClassGroup m ⧸ H ≃* (B ≃ₐ[K] B) := (q.trans artin).trans a.symm
    refine ⟨inferInstance, IsGalois.of_equiv_equiv hcomp', artinB, ?_⟩
    apply (rayPrimeLaw_transport_iff e g hg m H artinB).mpr
    have hEq : (q.symm.trans artinB).trans a = artin := by
      apply MulEquiv.ext
      intro c
      simp [artinB]
    change RayPrimeLaw (mapRayModulus e m) H' C ((q.symm.trans artinB).trans a)
    rw [hEq]
    exact hArtin

/-- An isomorphism of base fields and a compatible isomorphism of separable closures transport a
ray quotient field and its prime Artin law. Used in `thm:law`. -/
theorem rayClassQuotientOfEquiv (e : K ≃+* L) (f : SeparableClosure K ≃+* SeparableClosure L)
    (h : ∀ x : K, f (algebraMap K (SeparableClosure K) x) = algebraMap L (SeparableClosure L) (e x))
    (m : Modulus K) (H : Subgroup (RayClassGroup m))
    (hex : ∃! C : IntermediateField L (SeparableClosure L),
      Inputs.IsRayClassQuotientField L (mapRayModulus e m)
        (H.map (mapRayClassEquiv e m).toMonoidHom) C) :
    ∃! B : IntermediateField K (SeparableClosure K), Inputs.IsRayClassQuotientField K m H B := by
  obtain ⟨C, hC, huni⟩ := hex
  obtain ⟨B, rfl⟩ := (mapRayFieldEquiv e f h).surjective C
  exact ⟨B, (rayFieldRealization_iff e f h m H B).mpr hC, fun D hD ↦
    (mapRayFieldEquiv e f h).injective (huni _ ((rayFieldRealization_iff e f h m H D).mp hD))⟩

end PartitionParityEtaPowers.Trace
