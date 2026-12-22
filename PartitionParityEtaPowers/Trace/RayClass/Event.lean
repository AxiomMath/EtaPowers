/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Trace.Ray.Coordinate
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
public import PartitionParityEtaPowers.Trace.Ray.Step
public import PartitionParityEtaPowers.Trace.RayClass.Descent
public import PartitionParityEtaPowers.Trace.RayClass.ScalarGroup
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import PartitionParityEtaPowers.Trace.Kernel.CyclicSpan
import PartitionParityEtaPowers.Trace.Ray.Ideals
import PartitionParityEtaPowers.Trace.Ray.Orbit
import PartitionParityEtaPowers.Trace.Ray.Representations

/-! # The exceptional event as a subset of the scalar quotient -/

@[expose] public section

noncomputable section

open scoped BigOperators NumberField nonZeroDivisors

namespace PartitionParityEtaPowers.Trace

/-- The exceptional event test on an integral representative prime to the ray modulus. Used in
`thm:law`. -/
def RayEventRepresentative (k : ℕ) (E : Set (Fin (etaL k / 2) → ZMod 2))
    (I : RayIntegralIdeal k) : Prop :=
  ¬ (I : Ideal (𝓞 RayField)).IsPrincipal ∧ (I : Ideal (𝓞 RayField)).absNorm % 24 = 11 ∧
    ∃ h : ZMod (etaL k), rayOrbit k h = rayZ k I ∧ (fun j ↦ etaCyclicValue k j.val h) ∈ E

/-- Scalar ray classes with a nonprincipal integral representative prime to six, of norm `11`
modulo `24`, whose even-orbit coordinate gives an exceptional vector in `E`. Used in `thm:law`. -/
@[blueprint "def_ray_event_classes"]
def rayEventClasses (k : ℕ) (E : Set (Fin (etaL k / 2) → ZMod 2)) : Set (RayScalarGroup k) :=
  {c | ∃ I : RayIntegralIdeal k, rayIdealClass k I = c ∧ RayEventRepresentative k E I}

private lemma ray_event_ideal_mem (k : ℕ) (I : Ideal (𝓞 RayField))
    (hn : I.absNorm ≠ 0) (hcop : I.absNorm.Coprime 6) :
    I ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo (rayModulus k) := by
  refine (rayIntegralIdeal_mem_iff k I).mpr ⟨fun h ↦ hn (Ideal.absNorm_eq_zero_iff.mpr h), ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.absNorm_eq_one_iff]
  refine Nat.dvd_one.mp ?_
  have h₁ := Ideal.absNorm_dvd_absNorm_of_le
    (le_sup_left : I ≤ I ⊔ Ideal.span {(6 : 𝓞 RayField)})
  have h₂ := Ideal.absNorm_dvd_absNorm_of_le
    (le_sup_right : Ideal.span {(6 : 𝓞 RayField)} ≤ I ⊔ Ideal.span {(6 : 𝓞 RayField)})
  rw [← Nat.cast_ofNat (R := 𝓞 RayField) (n := 6), Ideal.absNorm_span_natCast] at h₂
  exact (hcop.pow_right _).gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂

private lemma ray_event_step (k : ℕ) (hk : 3 ≤ k) (h : ZMod (etaL k)) :
    rayStep k (rayStep k (rayOrbit k h)) = rayOrbit k (h + 1) := by
  let : NeZero (etaL k) := ⟨pow_ne_zero _ (by decide)⟩
  have hp : Function.IsPeriodicPt (rayStep k) (2 * etaL k) 0 :=
    ((rayCoordinateOrbit k hk).2.2.2.1 0).2.2.1
  have hv : (h + 1).val = (h.val + 1) % etaL k := by
    rw [← ZMod.val_natCast (etaL k) (h.val + 1), Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  unfold rayOrbit
  rw [hv, ← Nat.mul_mod_mul_left, hp.iterate_mod_apply,
    show 2 * (h.val + 1) = 2 + 2 * h.val by omega, Function.iterate_add_apply]
  rfl

private lemma ray_event_values_neg (k : ℕ) (h : ZMod (etaL k)) :
    (fun j : Fin (etaL k / 2) ↦ etaCyclicValue k j.val (-h)) =
      fun j ↦ etaCyclicValue k j.val h := by
  funext j
  have hspan := (etaCyclicValue_linearIndependent_and_span k).2
  have hj : etaCyclicValue k j.val ∈ Submodule.span (ZMod 2)
      (Set.range fun i : Fin (etaL k / 2) ↦ etaCyclicValue k i.val) :=
    Submodule.subset_span (Set.mem_range_self j)
  change etaCyclicValue k j.val ∈ ((Submodule.span (ZMod 2)
    (Set.range fun i : Fin (etaL k / 2) ↦ etaCyclicValue k i.val)) :
    Set (ZMod (etaL k) → ZMod 2)) at hj
  rw [hspan] at hj
  exact hj.2 h

/-- A preimage has cardinality equal to the cardinality of the target set times the common fiber
size. Used in `thm:law`. -/
private lemma ray_card_preimage {A B : Type*} [Finite A] [Finite B] (f : A → B) (m : ℕ)
    (hf : ∀ b, Nat.card (f ⁻¹' {b}) = m) (s : Set B) :
    Nat.card (f ⁻¹' s) = Nat.card s * m := by
  classical
  let t := (Set.toFinite s).toFinset
  have ht : (t : Set B) = s := Set.Finite.coe_toFinset _
  rw [← ht, Finset.card_preimage_eq_sum_card_image_eq (fun _ _ ↦ Set.toFinite _)]
  have hf' (b : B) : Nat.card {a : A // f a = b} = m := hf b
  simp [hf']

/-- The cyclic probability is the proportion of residues passing the event test. Used in
`thm:law`. -/
private lemma ray_cyclic_prob_residues (k : ℕ) (E : Set (Fin (etaL k / 2) → ZMod 2)) :
    etaCyclicProb k E =
      (Nat.card {h : ZMod (etaL k) | (fun j ↦ etaCyclicValue k j.val h) ∈ E} : ℝ) / etaL k := by
  classical
  let : NeZero (etaL k) := ⟨pow_ne_zero _ (by decide)⟩
  let s := (Finset.range (etaL k)).filter (fun h : ℕ ↦
    (fun j ↦ etaCyclicValue k j.val (h : ZMod (etaL k))) ∈ E)
  let e : {h : ZMod (etaL k) | (fun j ↦ etaCyclicValue k j.val h) ∈ E} ≃ s :=
    { toFun := fun h ↦ ⟨h.val.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt h.val), by
          rw [ZMod.natCast_zmod_val]
          exact h.property⟩⟩
      invFun := fun h ↦ ⟨(h.val : ZMod (etaL k)), (Finset.mem_filter.mp h.property).2⟩
      left_inv := fun h ↦ Subtype.ext (ZMod.natCast_zmod_val h.val)
      right_inv := fun h ↦ Subtype.ext
        (ZMod.val_cast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp h.property).1)) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (s.card : ℝ) / (Finset.range (etaL k)).card = _
  rw [Finset.card_range]

/-- The event test is independent of the integral representative, is invariant under conjugation,
and has mass `ν_k(E)/4` in the scalar ray quotient. Used in `thm:law`. -/
@[blueprint "lem_ray_event_mass"]
theorem rayEventMass (k : ℕ) (hk : 3 ≤ k) (E : Set (Fin (etaL k / 2) → ZMod 2)) :
    (∀ I : RayIntegralIdeal k, rayIdealClass k I ∈ rayEventClasses k E ↔
      RayEventRepresentative k E I) ∧
    (∀ conj : RayScalarGroup k ≃* RayScalarGroup k, IsRayConjugation k conj →
      ∀ c, conj c ∈ rayEventClasses k E ↔ c ∈ rayEventClasses k E) ∧
    (Nat.card (rayEventClasses k E) : ℝ) / Nat.card (RayScalarGroup k) = etaCyclicProb k E / 4 := by
  classical
  let G := RayScalarGroup k
  let L := etaL k
  let : NeZero L := ⟨pow_ne_zero _ (by decide)⟩
  obtain ⟨ord, norm, z, conj₀, hsurj, hmaps, hcoord, hconj₀, hc, hcn, hcz⟩ :=
    rayScalarDescent k hk
  let W : Set (ZMod L) := {h | (fun j ↦ etaCyclicValue k j.val h) ∈ E}
  let D (c : G) : Prop := ∃ hc' : ord c ≠ 1, (norm c : ZMod 24) = 11 ∧
    ∃ h ∈ W, rayOrbit k h = z ⟨c, hc'⟩
  have hpOrd (I : RayIntegralIdeal k) :
      ord (rayIdealClass k I) = 1 ↔ (I : Ideal (𝓞 RayField)).IsPrincipal := by
    rw [(hmaps I).1, rayOrdinaryIdealClass]
    exact ClassGroup.mk0_eq_one_iff _
  have hnorm (I : RayIntegralIdeal k) (r : ℕ) (hr : r < 24) :
      (norm (rayIdealClass k I) : ZMod 24) = (r : ZMod 24) ↔
        (I : Ideal (𝓞 RayField)).absNorm % 24 = r := by
    rw [(hmaps I).2, ZMod.natCast_eq_natCast_iff]
    change _ % 24 = r % 24 ↔ _
    rw [Nat.mod_eq_of_lt hr]
  have hrep (I : RayIntegralIdeal k) : RayEventRepresentative k E I ↔ D (rayIdealClass k I) := by
    constructor
    · rintro ⟨hp, hn, h, hh, he⟩
      have hp' := (hpOrd I).not.mpr hp
      exact ⟨hp', (hnorm I 11 (by decide)).mpr hn, h, he, hh.trans (hcoord I hp').symm⟩
    · rintro ⟨hp, hn, h, he, hh⟩
      exact ⟨(hpOrd I).not.mp hp, (hnorm I 11 (by decide)).mp hn, h,
        hh.trans (hcoord I hp), he⟩
  have hmem (c : G) : c ∈ rayEventClasses k E ↔ D c := by
    constructor
    · rintro ⟨I, rfl, hI⟩
      exact (hrep I).mp hI
    · intro hd
      obtain ⟨I, rfl⟩ := hsurj c
      exact ⟨I, rfl, (hrep I).mpr hd⟩
  refine ⟨fun I ↦ (hmem _).trans (hrep I).symm, ?_, ?_⟩
  · intro conj hconj c
    have heq : conj = conj₀ := by
      ext x
      obtain ⟨I, rfl⟩ := hsurj x
      obtain ⟨J, hJ, hJc⟩ := hconj I
      obtain ⟨J₀, hJ₀, hJ₀c⟩ := hconj₀ I
      rw [← hJc, ← hJ₀c, show J = J₀ from Subtype.ext (hJ.trans hJ₀.symm)]
    rw [heq, hmem, hmem]
    have hneg := (rayCoordinateOrbit k hk).2.2.2.2.2.1
    constructor
    · rintro ⟨hp, hn, h, he, hh⟩
      have hp' : ord c ≠ 1 := (hc c).symm.trans_ne hp
      have hzc : z ⟨conj₀ c, hp⟩ = -z ⟨c, hp'⟩ := hcz ⟨c, hp'⟩
      refine ⟨hp', by simpa only [hcn] using hn, -h, ?_, ?_⟩
      · change (fun j ↦ etaCyclicValue k j.val (-h)) ∈ E
        rw [ray_event_values_neg]
        exact he
      · rw [hneg, hh, hzc, neg_neg]
    · rintro ⟨hp, hn, h, he, hh⟩
      refine ⟨(hc c).trans_ne hp, by simpa only [hcn] using hn, -h, ?_, ?_⟩
      · change (fun j ↦ etaCyclicValue k j.val (-h)) ∈ E
        rw [ray_event_values_neg]
        exact he
      · rw [hneg, hh, hcz (⟨c, hp⟩ : {x : G // ord x ≠ 1})]
  -- The norm determines the ordinary class, so its four fibers are the four joint fibers.
  let C := {c : G | (norm c : ZMod 24) = 11}
  have hprimeToSix (I : RayIntegralIdeal k) : RayCoordinateDomain I ↔
      ¬ (I : Ideal (𝓞 RayField)).IsPrincipal := by
    obtain ⟨h₀, h₆⟩ := (rayIntegralIdeal_mem_iff k I).mp I.property
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨h₀, h₆, h⟩⟩
  have hcases (I : RayIntegralIdeal k) :=
    rayClassAndNorms.2.2 I ((rayIntegralIdeal_mem_iff k I).mp I.property).1
      ((rayIntegralIdeal_mem_iff k I).mp I.property).2
  have hnon (c : C) : ord c.val ≠ 1 := by
    obtain ⟨I, hI⟩ := hsurj c.val
    intro hp
    have h11 : (norm (rayIdealClass k I) : ZMod 24) = 11 := hI ▸ c.property
    have hres := (hnorm I 11 (by decide)).mp h11
    have hpr := (hpOrd I).mp (hI ▸ hp)
    rcases (hcases I).1 hpr with h | h <;> omega
  have hnorms (c : G) : (norm c : ZMod 24) = 1 ∨ (norm c : ZMod 24) = 7 ∨
      (norm c : ZMod 24) = 11 ∨ (norm c : ZMod 24) = 5 := by
    obtain ⟨I, rfl⟩ := hsurj c
    by_cases hp : (I : Ideal (𝓞 RayField)).IsPrincipal
    · rcases (hcases I).1 hp with h | h
      · exact .inl ((hnorm I 1 (by decide)).mpr h)
      · exact .inr (.inl ((hnorm I 7 (by decide)).mpr h))
    · obtain ⟨⟨a, b, hab⟩, hprops⟩ := (hcases I).2 hp
      obtain ⟨_, _, _, he, ho, _⟩ := hprops a b hab
      rcases Int.even_or_odd a with ha | ha
      · exact .inr (.inr (.inl ((hnorm I 11 (by decide)).mpr (he ha))))
      · exact .inr (.inr (.inr ((hnorm I 5 (by decide)).mpr (ho ha))))
  obtain ⟨_, _, hsplit, hmod11, _, _, _, _, h7, _, _⟩ := rayPrimeFactorization
  let Q : RayIntegralIdeal k := ⟨rayQ 1, ray_event_ideal_mem k _ (by simp [h7])
    (by rw [h7]; decide)⟩
  obtain ⟨P, _, _, _, h11, _, _⟩ := (hsplit 11 (by decide) (by decide)).1
    (hmod11 11 (by decide) (by decide))
  let P' : RayIntegralIdeal k := ⟨P, ray_event_ideal_mem k _ (by simp [h11]) (by rw [h11]; decide)⟩
  have h7N : (norm (rayIdealClass k Q) : ZMod 24) = 7 := (hnorm Q 7 (by decide)).mpr
    (by change (rayQ 1).absNorm % 24 = 7; rw [h7])
  have h11N : (norm (rayIdealClass k P') : ZMod 24) = 11 := (hnorm P' 11 (by decide)).mpr
    (by change P.absNorm % 24 = 11; rw [h11])
  let c11 : C := ⟨rayIdealClass k P', h11N⟩
  have hnormCard : Nat.card norm.range = 4 := by
    let s : Finset (ZMod 24) := {1, 7, 11, 5}
    let f : norm.range → ZMod 24 := fun a ↦ (a.val : ZMod 24)
    have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Units.ext h)
    have hrange : Set.range f = (s : Set (ZMod 24)) := by
      ext x
      constructor
      · rintro ⟨⟨u, c, rfl⟩, rfl⟩
        simpa only [s, f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hnorms c
      · intro hx
        have hx' : x = 1 ∨ x = 7 ∨ x = 11 ∨ x = 5 := by simpa [s] using hx
        have helem (c : G) : (norm c : ZMod 24) ∈ Set.range f :=
          ⟨⟨norm c, ⟨c, rfl⟩⟩, rfl⟩
        rcases hx' with rfl | rfl | rfl | rfl
        · simpa using helem 1
        · exact h7N ▸ helem (rayIdealClass k Q)
        · exact h11N ▸ helem (rayIdealClass k P')
        · have h := helem (rayIdealClass k Q * rayIdealClass k P')
          rw [map_mul, Units.val_mul, h7N, h11N] at h
          exact h
    rw [← Nat.card_range_of_injective hf, hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  let f := norm.rangeRestrict
  have hC : C = f ⁻¹' {f c11.val} := by
    ext c
    change (norm c : ZMod 24) = 11 ↔ f c = f c11.val
    rw [← h11N]
    exact ⟨fun h ↦ Subtype.ext (Units.ext h), fun h ↦ congrArg (fun x ↦ (x.val : ZMod 24)) h⟩
  have hCcard : Nat.card G = Nat.card C * 4 := by
    rw [hC, Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective norm.rangeRestrict_surjective _),
      ← hnormCard]
    exact (Subgroup.card_ker_mul_card_of_surjective norm.rangeRestrict_surjective).symm
  -- Enumerate the even-orbit coordinates in the norm-eleven fiber.
  have horb := (rayCoordinateOrbit k hk).2.2.2.2.1
  have hEven (c : C) : Even (z ⟨c.val, hnon c⟩).val := by
    obtain ⟨I, hI⟩ := hsurj c.val
    have hp : ord (rayIdealClass k I) ≠ 1 := hI ▸ hnon c
    have hz : z ⟨c.val, hnon c⟩ = rayZ k I := by simpa only [hI] using hcoord I hp
    have hN := (hnorm I 11 (by decide)).mp (hI ▸ c.property)
    rw [hz]
    exact ((rayCoordinateOrbit k hk).1 I ((hprimeToSix I).mpr ((hpOrd I).not.mp hp))).2.1.mpr hN
  let coord (c : C) : ZMod L := (horb.surjOn (hEven c)).choose
  have hOrbit (c : C) : rayOrbit k (coord c) = z ⟨c.val, hnon c⟩ :=
    (horb.surjOn (hEven c)).choose_spec.2
  have hinj : Function.Injective (rayOrbit k) := fun _ _ h ↦ horb.injOn (Set.mem_univ _)
    (Set.mem_univ _) h
  -- Multiplication by the class of `Q₁²` advances the coordinate by one.
  let t := rayIdealClass k Q ^ 2
  have ht : norm t = 1 := by
    apply Units.ext
    rw [show t = rayIdealClass k Q ^ 2 from rfl, map_pow, Units.val_pow_eq_pow_val, h7N]
    decide
  let shift : Equiv.Perm C := (Equiv.mulRight t).subtypePerm (fun c ↦ by
    change (norm (c * t) : ZMod 24) = 11 ↔ (norm c : ZMod 24) = 11
    rw [map_mul, ht, mul_one])
  have hshift (c : C) : coord (shift c) = coord c + 1 := by
    obtain ⟨I, hI⟩ := hsurj c.val
    have hQord : ord (rayIdealClass k Q) = 1 := (hpOrd Q).mpr (by
      change (rayQ 1).IsPrincipal
      unfold rayQ
      infer_instance)
    have hIord : ord (rayIdealClass k I) ≠ 1 := hI ▸ hnon c
    have hIQord : ord (rayIdealClass k (I * Q)) ≠ 1 := by
      rw [map_mul, map_mul, hQord, mul_one]
      exact hIord
    have hIQQ : rayIdealClass k (I * Q * Q) = (shift c).val := by
      change rayIdealClass k (I * Q * Q) = c.val * (rayIdealClass k Q ^ 2)
      rw [map_mul, map_mul, hI, pow_two, mul_assoc]
    have hIQQord : ord (rayIdealClass k (I * Q * Q)) ≠ 1 := hIQQ ▸ hnon (shift c)
    have hz₁ : z ⟨c.val, hnon c⟩ = rayZ k I := by simpa only [hI] using hcoord I hIord
    have hz₂ : z ⟨(shift c).val, hnon (shift c)⟩ = rayZ k (I * Q * Q : RayIntegralIdeal k) := by
      simpa only [hIQQ] using hcoord (I * Q * Q) hIQQord
    have hstep₁ := ((rayCoordinateOrbit k hk).1 I
      ((hprimeToSix I).mpr ((hpOrd I).not.mp hIord))).2.2.1
    have hstep₂ := ((rayCoordinateOrbit k hk).1 (I * Q : RayIntegralIdeal k)
      ((hprimeToSix (I * Q)).mpr ((hpOrd (I * Q)).not.mp hIQord))).2.2.1
    apply hinj
    rw [hOrbit, hz₂, ← ray_event_step k hk (coord c), hOrbit, hz₁]
    change rayZ k (((I : Ideal (𝓞 RayField)) * rayQ 1) * rayQ 1) = _
    rw [← hstep₁]
    exact hstep₂
  have hpow (n : ℕ) (c : C) : coord ((shift ^ n) c) = coord c + (n : ZMod L) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hshift, ih, Nat.cast_succ, add_assoc]
  let m := Nat.card (coord ⁻¹' ({0} : Set (ZMod L)))
  have hcount (h : ZMod L) : Nat.card (coord ⁻¹' {h}) = m := by
    symm
    apply Nat.card_congr
    refine (shift ^ h.val).subtypeEquiv fun c ↦ ?_
    change coord c = 0 ↔ coord ((shift ^ h.val) c) = h
    rw [hpow, ZMod.natCast_zmod_val, add_eq_right]
  have hcLen : Nat.card C = L * m := by
    have h := ray_card_preimage coord m hcount Set.univ
    simpa only [Set.preimage_univ, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card (α := ZMod L), ZMod.card] using h
  have hm : m ≠ 0 := by
    have : Nonempty C := ⟨c11⟩
    intro h
    rw [h, mul_zero] at hcLen
    exact (Nat.card_pos (α := C)).ne' hcLen
  have hCevent (c : C) : c.val ∈ rayEventClasses k E ↔ coord c ∈ W := by
    rw [hmem]
    constructor
    · rintro ⟨hp, _, h, he, hh⟩
      have heq : h = coord c := hinj (hh.trans (hOrbit c).symm)
      rwa [heq] at he
    · intro he
      exact ⟨hnon c, c.property, coord c, he, hOrbit c⟩
  have hsub : rayEventClasses k E ⊆ C := fun c hc' ↦ ((hmem c).mp hc').2.1
  let e : rayEventClasses k E ≃ coord ⁻¹' W :=
    { toFun := fun c ↦ ⟨⟨c.val, hsub c.property⟩, (hCevent _).mp c.property⟩
      invFun := fun c ↦ ⟨c.val.val, (hCevent c.val).mpr c.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, ray_card_preimage coord m hcount W, hCcard, hcLen, ray_cyclic_prob_residues]
  change ((Nat.card W * m : ℕ) : ℝ) / ((L * m * 4 : ℕ) : ℝ) =
    ((Nat.card W : ℝ) / (L : ℝ)) / 4
  push_cast
  field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm]

end PartitionParityEtaPowers.Trace
