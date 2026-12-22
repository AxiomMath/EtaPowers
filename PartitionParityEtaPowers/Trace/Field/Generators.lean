/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Unramified.Locus

import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Trace.Field.FiniteBurnside
import PartitionParityEtaPowers.Trace.Field.RamificationCompositum

/-! # Galois generators from ramification support -/

public section

open scoped BigOperators NumberField

namespace PartitionParityEtaPowers.Trace

open IntermediateField

private theorem quadratic_squarefree_generator {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ (d : ℤ) (x : K), Squarefree d ∧ x ^ 2 = (d : K) ∧ adjoin ℚ {x} = ⊤ := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hdeg⟩
  have hc : Nat.card (K ≃ₐ[ℚ] K) = 2 := (IsGalois.card_aut_eq_finrank ℚ K).trans hdeg
  obtain ⟨τ, hτ, huniq⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[ℚ] K)).mp hc
  have hτ₂ : τ * τ = 1 := by
    by_contra h
    exact hτ (mul_left_cancel ((huniq _ h).trans (mul_one τ).symm))
  obtain ⟨z, hz⟩ : ∃ z : K, z ≠ τ z := by
    by_contra! h
    exact hτ (AlgEquiv.ext fun z ↦ (h z).symm)
  let a := z - τ z
  have ha : a ≠ 0 := sub_ne_zero.mpr hz
  have hneg : τ a = -a := by
    have hzz : τ (τ z) = z := congrArg (fun g : K ≃ₐ[ℚ] K ↦ g z) hτ₂
    change τ (z - τ z) = -(z - τ z)
    rw [map_sub, hzz, neg_sub]
  obtain ⟨c, hc⟩ : ∃ c : ℚ, algebraMap ℚ K c = a ^ 2 := by
    apply IntermediateField.mem_bot.mp
    rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
    intro σ _
    by_cases hσ : σ = 1
    · simp [hσ]
    · rw [huniq σ hσ, map_pow, hneg]
      simp
  obtain ⟨r, d, hrs, hd⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ c
  have hr : r ≠ 0 := by
    intro h
    have hc₀ : c = 0 := by simpa [h] using hrs.symm
    exact (pow_ne_zero 2 ha) (by rw [← hc, hc₀, map_zero])
  let b := algebraMap ℚ K r
  have hb : b ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hr
  let x := a / b
  have hx : x ≠ 0 := div_ne_zero ha hb
  have hxs : x ^ 2 = (d : K) := by
    have he : a ^ 2 = b ^ 2 * (d : K) := by
      rw [← hc, ← hrs, map_mul, map_pow]
      simp [b]
    change (a / b) ^ 2 = (d : K)
    rw [div_pow, he, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]
  have hτx : τ x = -x := by
    change τ (a / b) = -(a / b)
    rw [map_div₀, hneg, τ.commutes r, neg_div]
  have hnrat : x ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩
    have hfix : τ x = x := by rw [← hq, τ.commutes]
    have hzero : x + x = 0 := add_eq_zero_iff_eq_neg.mpr (hfix.symm.trans hτx)
    rw [← two_mul] at hzero
    exact hx ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)
  have hle : 2 ≤ Module.finrank ℚ (adjoin ℚ ({x} : Set K)) := by
    have hi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    rw [adjoin.finrank hi]
    exact (minpoly.two_le_natDegree_iff hi).mpr hnrat
  refine ⟨d, x, hd, hxs, IntermediateField.eq_of_le_of_finrank_le le_top ?_⟩
  rwa [IntermediateField.finrank_top', hdeg]

private theorem prime_of_squarefree_radicand_ramifies {K : Type*} [Field K] [NumberField K]
    {d : ℤ} (hd : Squarefree d) {x : K} (hx : x ^ 2 = (d : K))
    {p : ℕ} (hp : p.Prime) (hpd : (p : ℤ) ∣ d) :
    ¬Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
  intro hu
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : Fact p.Prime := ⟨hp⟩
  have : q.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S := 𝓞 K) q
  have hP : P.val.IsPrime := P.property.1
  have hPq : P.val.LiesOver q := P.property.2
  have hmap : q.map (algebraMap ℤ (𝓞 K)) ≤ P.val :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (P.val.over_def q))
  have hgen : (p : ℤ) ∈ q := Ideal.subset_span (Set.mem_singleton _)
  have hpP : (p : 𝓞 K) ∈ P.val := by
    simpa using hmap (Ideal.mem_map_of_mem (algebraMap ℤ (𝓞 K)) hgen)
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (n := 2) (by decide) (hx ▸ isIntegral_intCast d)
  let a : 𝓞 K := ⟨x, hi⟩
  have ha : a ^ 2 = (d : 𝓞 K) := NumberField.RingOfIntegers.ext hx
  obtain ⟨b, hb⟩ := hpd
  have hdP : (d : 𝓞 K) ∈ P.val := by
    rw [hb, Int.cast_mul, Int.cast_natCast]
    exact P.val.mul_mem_right _ hpP
  have haP : a ∈ P.val := hP.mem_of_pow_mem 2 (ha.symm ▸ hdP)
  have hdP₂ : (d : 𝓞 K) ∈ P.val ^ 2 := ha ▸ Ideal.pow_mem_pow haP 2
  have hcop : IsCoprime (p : ℤ) b := by
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    intro hpb
    apply (Int.squarefree_iff_prime_sq_not_dvd.mp hd) p hp
    simpa [pow_two, hb] using mul_dvd_mul_left (p : ℤ) hpb
  obtain ⟨u, v, huv⟩ := hcop
  have hlin : (p : ℤ) = u * (p : ℤ) ^ 2 + v * d := by
    calc
      (p : ℤ) = (u * (p : ℤ) + v * b) * (p : ℤ) := by rw [huv, one_mul]
      _ = _ := by rw [hb]; ring
  have hlin' : (p : 𝓞 K) = (u : 𝓞 K) * (p : 𝓞 K) ^ 2 + (v : 𝓞 K) * (d : 𝓞 K) := by
    simpa only [map_add, map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast] using
      congrArg (Int.castRingHom (𝓞 K)) hlin
  have hpP₂ : (p : 𝓞 K) ∈ P.val ^ 2 := by
    rw [hlin']
    exact (P.val ^ 2).add_mem ((P.val ^ 2).mul_mem_left _ (Ideal.pow_mem_pow hpP 2))
      ((P.val ^ 2).mul_mem_left _ hdP₂)
  have hmap₂ : q.map (algebraMap ℤ (𝓞 K)) ≤ P.val ^ 2 := by
    change (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≤ P.val ^ 2
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa using hpP₂))
  apply (Ideal.ramificationIdx'_ne_one_iff hmap).mpr hmap₂
  have hq₀ : q ≠ ⊥ := by simpa [q, Ideal.span_singleton_eq_bot] using hp.ne_zero
  rw [Ideal.ramificationIdx'_eq_ramificationIdx q P.val hq₀]
  exact hu.ramificationIdx_eq_one hPq

private theorem finrank_adjoin_square_root_le {K : Type*} [Field K] [Algebra ℚ K]
    {x : K} {d : ℚ} (hx : x ^ 2 = algebraMap ℚ K d) :
    Module.finrank ℚ (adjoin ℚ ({x} : Set K)) ≤ 2 := by
  have hi : IsIntegral ℚ x := IsIntegral.of_pow (n := 2) (by decide)
    (hx ▸ isIntegral_algebraMap)
  rw [adjoin.finrank hi]
  have hm := minpoly.min ℚ x (Polynomial.monic_X_pow_sub_C d (by decide : (2 : ℕ) ≠ 0))
    (show Polynomial.aeval x (Polynomial.X ^ 2 - Polynomial.C d) = 0 by simp [hx])
  rw [Polynomial.degree_X_pow_sub_C (by decide) d] at hm
  exact Polynomial.natDegree_le_of_degree_le hm

private theorem finrank_adjoin_prime_roots_le {K : Type*} [Field K] [Algebra ℚ K]
    (root : ℕ → K) (S : Finset ℕ) (hroot : ∀ p ∈ S, root p ^ 2 = (p : K)) :
    Module.finrank ℚ (adjoin ℚ (root '' (S : Set ℕ))) ≤ 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, adjoin_empty, IntermediateField.finrank_bot]
    simp
  | @insert p S hp ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, adjoin_union,
      Finset.card_insert_of_notMem hp, pow_succ']
    have hsq := hroot p (Finset.mem_insert_self p S)
    exact (IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul (finrank_adjoin_square_root_le (d := (p : ℚ)) (by simpa using hsq))
        (ih fun q hq ↦ hroot q (Finset.mem_insert_of_mem hq)))

private theorem squarefree_root_mem {K : Type*} [Field K] [Algebra ℚ K]
    (L : IntermediateField ℚ K) (S : Finset ℕ) (u : K) (hu : u ^ 2 = -1) (huL : u ∈ L)
    (root : ℕ → K) (hroot : ∀ p ∈ S, root p ^ 2 = (p : K))
    (hrootL : ∀ p ∈ S, root p ∈ L)
    {d : ℤ} (hd : Squarefree d) (hs : d.natAbs.primeFactors ⊆ S)
    {x : K} (hx : x ^ 2 = (d : K)) : x ∈ L := by
  let b := ∏ p ∈ d.natAbs.primeFactors, root p
  have hb : b ∈ L := prod_mem fun p hp ↦ hrootL p (hs hp)
  have hb₂ : b ^ 2 = (d.natAbs : K) := by
    calc
      b ^ 2 = ∏ p ∈ d.natAbs.primeFactors, root p ^ 2 := by simp [b, Finset.prod_pow]
      _ = ∏ p ∈ d.natAbs.primeFactors, (p : K) := Finset.prod_congr rfl (fun p hp ↦ hroot p (hs hp))
      _ = (d.natAbs : K) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hd)]
  obtain he | he := Int.natAbs_eq d
  · have hex : x ^ 2 = b ^ 2 := by
      rw [hx, hb₂]
      simpa only [Int.cast_natCast] using congrArg (fun a : ℤ ↦ (a : K)) he
    rcases eq_or_eq_neg_of_sq_eq_sq x b hex with h | h
    · exact h.symm ▸ hb
    · exact h.symm ▸ L.neg_mem hb
  · have hex : x ^ 2 = (u * b) ^ 2 := by
      rw [hx, mul_pow, hu, hb₂, neg_one_mul]
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun a : ℤ ↦ (a : K)) he
    have hb' := L.mul_mem huL hb
    rcases eq_or_eq_neg_of_sq_eq_sq x (u * b) hex with h | h
    · exact h.symm ▸ hb'
    · exact h.symm ▸ L.neg_mem hb'

private theorem card_quadratic_characters_quotient_le {N : Type*} [Field N] [NumberField N]
    [IsGalois ℚ N] (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hunramified : ∀ p : ℕ, p.Prime → p ∉ S →
      Algebra.IsUnramifiedIn (𝓞 N) (Ideal.span {(p : ℤ)}))
    (D : Subgroup (N ≃ₐ[ℚ] N))
    (hD : (⨅ χ : (N ≃ₐ[ℚ] N) →* Multiplicative (ZMod 2), χ.ker) ≤ D) :
    Nat.card ((N ≃ₐ[ℚ] N) ⧸ D) ≤ 2 ^ (1 + S.card) := by
  classical
  let G := N ≃ₐ[ℚ] N
  let Q := fixedField D
  let K := AlgebraicClosure ℚ
  let j : N →ₐ[ℚ] K := IsAlgClosed.lift
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by decide)
  have he (p : ℕ) : ∃ x : K, p.Prime → x ^ 2 = (p : K) := by
    by_cases hp : p.Prime
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) (n := 2) (by decide)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  choose root hprimeRoot using he
  have hroot (p : ℕ) (hp : p ∈ S) : root p ^ 2 = (p : K) := hprimeRoot p (hS p hp)
  let L := adjoin ℚ ({u} ∪ root '' (S : Set ℕ))
  have hL : Module.finrank ℚ L ≤ 2 ^ (1 + S.card) := by
    rw [show L = adjoin ℚ {u} ⊔ adjoin ℚ (root '' (S : Set ℕ)) from adjoin_union ℚ,
      add_comm 1 S.card, pow_succ']
    exact (IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul (finrank_adjoin_square_root_le (d := (-1 : ℚ)) (by simpa using hu))
        (finrank_adjoin_prime_roots_le root S hroot))
  let : Finite ({u} ∪ root '' (S : Set ℕ) : Set K) :=
    ((Set.finite_singleton u).union (S.finite_toSet.image root)).to_subtype
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have hcontain : Q.map j ≤ L := by
    apply IntermediateField.map_le_iff_le_comap.mpr
    apply IsGalois.fixedField_le_iff_fixingSubgroup_le.mpr
    refine le_trans (le_iInf fun χ ↦ ?_) hD
    by_cases hχ : ∃ g, χ g ≠ 1
    · obtain ⟨g, hg⟩ := hχ
      have htwo : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by
        decide
      have hsurj : Function.Surjective χ := by
        intro x
        rcases htwo x with h | h
        · exact ⟨1, χ.map_one.trans h.symm⟩
        · exact ⟨g, ((htwo (χ g)).resolve_left hg).trans h.symm⟩
      let F := fixedField χ.ker
      have hdeg : Module.finrank ℚ F = 2 := by
        change Module.finrank ℚ (fixedField χ.ker) = 2
        rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField,
          Subgroup.index,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hsurj).toEquiv,
          Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
      obtain ⟨d, x, hd, hx, hgen⟩ := quadratic_squarefree_generator hdeg
      have hs : d.natAbs.primeFactors ⊆ S := by
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        by_contra hmem
        have hdvd : (p : ℤ) ∣ d := Int.dvd_natAbs.mp
          (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp))
        exact prime_of_squarefree_radicand_ramifies hd hx hp' hdvd
          ((ramification_subfield_and_compositum hp').1 F (hunramified p hp' hmem))
      have hxL : j (x : N) ∈ L := by
        have hx' : (j (x : N)) ^ 2 = (d : K) := by
          rw [← map_pow, ← IntermediateField.coe_pow, hx]
          simp
        exact squarefree_root_mem L S u hu
          (subset_adjoin ℚ _ (Set.mem_union_left _ (Set.mem_singleton u))) root hroot
          (fun p hp ↦ subset_adjoin ℚ _ (Set.mem_union_right _ ⟨p, hp, rfl⟩)) hd hs hx'
      have hF : F ≤ L.comap j := by
        have hFgen : adjoin ℚ ({(x : N)} : Set N) = F := by
          rw [← IntermediateField.lift_adjoin_simple ℚ F x, hgen, IntermediateField.lift_top]
        rw [← hFgen]
        exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxL)
      exact IsGalois.fixedField_le_iff_fixingSubgroup_le.mp hF
    · intro g _
      exact not_not.mp (fun hg ↦ hχ ⟨g, hg⟩)
  have hdim : Module.finrank ℚ Q ≤ 2 ^ (1 + S.card) := by
    rw [(IntermediateField.equivMap Q j).toLinearEquiv.finrank_eq]
    exact (IntermediateField.finrank_le_of_le_right hcontain).trans hL
  have hcard : Nat.card (G ⧸ D) = Module.finrank ℚ Q := by
    change Nat.card (G ⧸ D) = Module.finrank ℚ (fixedField D)
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField,
      Subgroup.index]
  exact hcard.trans_le hdim

/-- The Galois group of a finite 2-extension unramified outside `Σ` needs at most
`1 + Σ.card` generators. The case `Σ = {2, 3}` gives the bound used in `prop:transfer`. -/
@[blueprint "lem_field_generators_away_s"]
theorem generators_away_s {N : Type*} [Field N] [NumberField N] [IsGalois ℚ N]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hdegree : ∃ j : ℕ, Module.finrank ℚ N = 2 ^ j)
    (hunramified : ∀ p : ℕ, p.Prime → p ∉ S →
      Algebra.IsUnramifiedIn (𝓞 N) (Ideal.span {(p : ℤ)})) :
    ∃ g : Fin (1 + S.card) → (N ≃ₐ[ℚ] N), Subgroup.closure (Set.range g) = ⊤ := by
  classical
  let G := N ≃ₐ[ℚ] N
  let D := quadraticCharacterKernel G
  obtain ⟨k, hk⟩ := hdegree
  have hG : IsPGroup 2 G := IsPGroup.of_card ((IsGalois.card_aut_eq_finrank ℚ N).trans hk)
  obtain ⟨V, hAdd, hModule, e, hLift⟩ := finite_burnside hG
  let : AddCommGroup V := hAdd
  let : Module (ZMod 2) V := hModule
  have : Finite V := Finite.of_equiv (G ⧸ D) (e.toEquiv.trans Multiplicative.toAdd)
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) V
  -- Coordinates in the elementary abelian quotient are quadratic characters of `G`.
  have hD : (⨅ χ : G →* Multiplicative (ZMod 2), χ.ker) ≤ D := by
    intro w hw
    apply (QuotientGroup.eq_one_iff (N := D) w).mp
    change QuotientGroup.mk' D w = 1
    apply e.injective
    rw [map_one]
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (e (QuotientGroup.mk' D w)) = 0
    apply b.forall_coord_eq_zero_iff.mp
    intro a
    let χ := ((b.coord a).toAddMonoidHom.toMultiplicative.comp e.toMonoidHom).comp
      (QuotientGroup.mk' D)
    have hχ : χ w = 1 := MonoidHom.mem_ker.mp ((iInf_le (fun ψ ↦ ψ.ker) χ) hw)
    exact congrArg Multiplicative.toAdd hχ
  have hc := card_quadratic_characters_quotient_le S hS hunramified D hD
  have hcard : Nat.card (G ⧸ D) = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd),
      Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]
  change Nat.card (G ⧸ D) ≤ 2 ^ (1 + S.card) at hc
  rw [hcard] at hc
  have hdim : Module.finrank (ZMod 2) V ≤ 1 + S.card :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  have hsurj (a : Fin (Module.finrank (ZMod 2) V)) :
      ∃ g : G, e (QuotientGroup.mk' D g) = Multiplicative.ofAdd (b a) :=
    (e.surjective.comp (QuotientGroup.mk'_surjective D)) _
  choose g hg using hsurj
  have hgen' : Subgroup.closure
      (Set.range fun a : ULift (Fin (Module.finrank (ZMod 2) V)) ↦ g a.down) = ⊤ := by
    refine hLift (b.reindex Equiv.ulift.symm) (fun a ↦ g a.down) ?_
    intro a
    simpa [Module.Basis.reindex_apply] using hg a.down
  have hgen : Subgroup.closure (Set.range g) = ⊤ := by
    apply top_unique
    rw [← hgen']
    apply Subgroup.closure_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨a.down, rfl⟩
  let padded (a : Fin (1 + S.card)) : G :=
    if ha : a.val < Module.finrank (ZMod 2) V then g ⟨a.val, ha⟩ else 1
  have hsub : Set.range g ⊆ Set.range padded := by
    rintro _ ⟨a, rfl⟩
    exact ⟨Fin.castLE hdim a, dite_eq_left a.isLt⟩
  refine ⟨padded, top_unique ?_⟩
  rw [← hgen]
  exact Subgroup.closure_mono hsub

end PartitionParityEtaPowers.Trace
