/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Field
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
public import PartitionParityEtaPowers.Trace.RayClass.Event
public import PartitionParityEtaPowers.Trace.RayClass.GoverningField
public import PartitionParityEtaPowers.Trace.RayClass.ScalarGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.SetTheory.Cardinal.Finite
import PartitionParityEtaPowers.Trace.Ray.Coordinate
import PartitionParityEtaPowers.Trace.Ray.Hecke
import PartitionParityEtaPowers.Trace.Ray.Ideals
import PartitionParityEtaPowers.Trace.Ray.Orbit
import PartitionParityEtaPowers.Trace.Ray.Representations
import PartitionParityEtaPowers.Trace.Ray.Step
import TauCeti.NumberTheory.NumberField.Frobenius

/-! # From the ideal Frobenius law to the exceptional prime law -/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

private abbrev O := 𝓞 RayField

private lemma exists_prime_below {P : Ideal O} (hP : P.IsPrime) (h₀ : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ rayIsPrimeAbove p P := by
  have h : (P.under ℤ).IsPrime := hP.comap (algebraMap ℤ O)
  obtain ⟨p, hp, he⟩ := (Ideal.isPrime_int_iff.mp h).resolve_left (Ideal.under_ne_bot ℤ h₀)
  exact ⟨p, hp, hP, ⟨he.symm⟩⟩

private lemma principal_le_of_above {p : ℕ} {P : Ideal O} (hP : rayIsPrimeAbove p P) :
    Ideal.span {(p : O)} ≤ P := by
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))

private lemma prime_to_six_of_above {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) {P : Ideal O}
    (hP : rayIsPrimeAbove p P) : rayPrimeToSix P := by
  have hc : p.Coprime 6 := by
    rw [hp.coprime_iff_not_dvd, show (6 : ℕ) = 2 * 3 by decide]
    intro h
    rcases hp.dvd_mul.mp h with h₂ | h₃
    · exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h₂)
    · exact (not_le_of_gt hp₃) (Nat.le_of_dvd (by decide) h₃)
  have h : IsCoprime (p : O) 6 := by
    simpa using hc.isCoprime.map (Int.castRingHom O)
  rw [rayPrimeToSix, Ideal.isCoprime_iff_sup_eq]
  apply top_unique
  rw [← (Ideal.sup_eq_top_iff_isCoprime _ _).mpr h]
  exact sup_le_sup_right (principal_le_of_above hP) _

private lemma two_primes_above {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p)
    (hsplit : IsSquare (-6 : ZMod p)) :
    ∃ A D : Ideal O, rayIsPrimeAbove p A ∧ rayIsPrimeAbove p D ∧ A ≠ D ∧
      A.absNorm = p ∧ D.absNorm = p ∧ ∀ P, rayIsPrimeAbove p P → P = A ∨ P = D := by
  obtain ⟨A, hA, hD, hne, hNA, hND, hmul⟩ := (rayPrimeFactorization.2.2.1 p hp hp₃).1 hsplit
  refine ⟨A, rayConj A, hA, hD, hne, hNA, hND, fun P hP ↦ ?_⟩
  have hle : A * rayConj A ≤ P := hmul ▸ principal_le_of_above hP
  have maximal {J : Ideal O} (hJ : rayIsPrimeAbove p J) (hN : J.absNorm = p) : J.IsMaximal :=
    hJ.1.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp (hN.trans_ne hp.ne_zero))
  rcases hP.1.mul_le.mp hle with ha | hd
  · exact Or.inl ((maximal hA hNA).eq_of_le hP.1.ne_top ha).symm
  · exact Or.inr ((maximal hD hND).eq_of_le hP.1.ne_top hd).symm

private lemma frobenius_iff_class {k : ℕ} {B : Type*} [Field B] [NumberField B]
    [Algebra RayField B] {artin : RayScalarGroup k ≃* (B ≃ₐ[RayField] B)}
    (hArtin : RayArtinLaw k B artin) (D : Set (RayScalarGroup k)) (P : RayIntegralIdeal k)
    (hP : (P : Ideal O).IsPrime) :
    Inputs.IsUnramifiedFrobeniusIn RayField B (artin '' D) P ↔ rayIdealClass k P ∈ D := by
  obtain ⟨hUn, hFrob⟩ := hArtin P hP
  constructor
  · rintro ⟨_, _, _, Q, hQ, hunder, σ, ⟨c, hc, rfl⟩, hcFrob⟩
    let : Q.IsPrime := hQ
    let : Q.LiesOver (P : Ideal O) := ⟨hunder.symm⟩
    let : Algebra.IsUnramifiedAt O Q := hUn Q inferInstance inferInstance
    have h := NumberField.isArithFrobAt_eq_of_isUnramifiedAt hcFrob (hFrob Q hQ hunder)
    exact artin.injective h ▸ hc
  · intro hPclass
    let : (P : Ideal O).IsPrime := hP
    obtain ⟨Q, _, hQ, hunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (P : Ideal O)
      (⊥ : Ideal (𝓞 B)) (by simp)
    exact ⟨((rayIntegralIdeal_mem_iff k P).mp P.property).1, hP, hUn, Q, hQ, hunder,
      artin (rayIdealClass k P), Set.mem_image_of_mem artin hPclass, hFrob Q hQ hunder⟩

private lemma exceptional_eval_of_orbit (hCube : Inputs.EtaJacobiCube) {k p : ℕ}
    (hk : 3 ≤ k) (hp : p.Prime) (hmod : p % 24 = 11) {P : Ideal O} (hP : rayIsPrimeAbove p P)
    {h : ZMod (etaL k)} (hh : rayOrbit k h = rayZ k P) :
    etaExceptionalEval k p = fun j ↦ etaCyclicValue k j.val h :=
  funext fun j ↦ rayHeckeCyclic hCube k hk p hp hmod P hP h hh j

/-- In the proof of `thm:law`, the Frobenius event on a bounded set of norms above three
counts exactly two prime ideals per rational prime of grade `11` whose exceptional evaluation
belongs to `E`. -/
@[blueprint "lem_ray_ideal_to_prime"]
theorem rayIdealToPrime (hCube : Inputs.EtaJacobiCube) (k : ℕ) (hk : 3 ≤ k)
    (B : Type*) [Field B] [NumberField B] [Algebra RayField B] [IsGalois RayField B]
    (artin : RayScalarGroup k ≃* (B ≃ₐ[RayField] B)) (hArtin : RayArtinLaw k B artin)
    (E : Set (Fin (etaL k / 2) → ZMod 2)) (W : Set ℝ) (hW : BddAbove W)
    (hW₃ : W ⊆ Set.Ioi 3) :
    Nat.card {P : Ideal (𝓞 RayField) // (P.absNorm : ℝ) ∈ W ∧
      Inputs.IsUnramifiedFrobeniusIn RayField B (artin '' rayEventClasses k E) P} =
    2 * Nat.card {p : ℕ // (p : ℝ) ∈ W ∧ p.Prime ∧ p % 24 = 11 ∧ etaExceptionalEval k p ∈ E} := by
  classical
  let CountedIdeal := {P : Ideal O // (P.absNorm : ℝ) ∈ W ∧
    Inputs.IsUnramifiedFrobeniusIn RayField B (artin '' rayEventClasses k E) P}
  let CountedPrime := {p : ℕ // (p : ℝ) ∈ W ∧ p.Prime ∧ p % 24 = 11 ∧ etaExceptionalEval k p ∈ E}
  have ideal_data (P : CountedIdeal) : rayIsPrimeAbove P.val.absNorm P.val ∧
      P.val.absNorm.Prime ∧ P.val.absNorm % 24 = 11 ∧ etaExceptionalEval k P.val.absNorm ∈ E := by
    have hnorm : (3 : ℝ) < (P.val.absNorm : ℝ) := hW₃ P.property.1
    have hnorm' : 3 < P.val.absNorm := by exact_mod_cast hnorm
    have hF := P.property.2
    have h₀ : P.val ≠ ⊥ := hF.1
    have hP : P.val.IsPrime := hF.2.1
    obtain ⟨p, hp, habove⟩ := exists_prime_below hP h₀
    have hp₃ : 3 < p := by
      by_contra h
      have := hp.two_le
      have hp₂₃ : p = 2 ∨ p = 3 := by omega
      obtain ⟨_, hN, _, hunique⟩ := rayPrimeFactorization.1 p hp₂₃
      rw [hunique _ habove, hN] at hnorm'
      omega
    let I : RayIntegralIdeal k := ⟨P.val, (rayIntegralIdeal_mem_iff k _).mpr
      ⟨h₀, prime_to_six_of_above hp hp₃ habove⟩⟩
    have hmem := (frobenius_iff_class hArtin (rayEventClasses k E) I hP).mp hF
    obtain ⟨hnon, hmod, h, hh, he⟩ := ((rayEventMass k hk E).1 I).mp hmem
    have hsplit : IsSquare (-6 : ZMod p) := by
      by_contra hinert
      obtain ⟨hJ, hNJ⟩ := (rayPrimeFactorization.2.2.1 p hp hp₃).2 hinert
      have hmax := hJ.1.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp
        (hNJ.trans_ne (pow_ne_zero _ hp.ne_zero)))
      have hEq := hmax.eq_of_le hP.ne_top (principal_le_of_above habove)
      apply hnon
      change P.val.IsPrincipal
      rw [← hEq]
      infer_instance
    obtain ⟨A, D, _, _, _, hA, hD, htwo⟩ := two_primes_above hp hp₃ hsplit
    have hN : P.val.absNorm = p := (htwo P.val habove).elim (· ▸ hA) (· ▸ hD)
    have hm : p % 24 = 11 := hN ▸ hmod
    rw [hN]
    exact ⟨habove, hp, hm, (exceptional_eval_of_orbit hCube hk hp hm habove hh).symm ▸ he⟩
  let f (P : CountedIdeal) : CountedPrime := ⟨P.val.absNorm, P.property.1, (ideal_data P).2⟩
  have counts_prime_above (p : CountedPrime) (P : Ideal O) (hP : rayIsPrimeAbove p.val P)
      (hN : P.absNorm = p.val) : (P.absNorm : ℝ) ∈ W ∧
        Inputs.IsUnramifiedFrobeniusIn RayField B (artin '' rayEventClasses k E) P := by
    obtain ⟨hpW, hp, hmod, hEval⟩ := p.property
    have hp₃R : (3 : ℝ) < (p.val : ℝ) := hW₃ hpW
    have hp₃ : 3 < p.val := by exact_mod_cast hp₃R
    have h₀ : P ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (hN.trans_ne hp.ne_zero)
    have hcop := prime_to_six_of_above hp hp₃ hP
    have hmodP : P.absNorm % 24 = 11 := by rw [hN, hmod]
    have hnon : ¬ P.IsPrincipal := by
      intro hPr
      have h := (rayClassAndNorms.2.2 P h₀ hcop).1 hPr
      omega
    let I : RayIntegralIdeal k := ⟨P, (rayIntegralIdeal_mem_iff k P).mpr ⟨h₀, hcop⟩⟩
    obtain ⟨hcoord, _, _, _, hbij, _, _⟩ := rayCoordinateOrbit k hk
    have hev : Even (rayZ k P).val := (hcoord P ⟨h₀, hcop, hnon⟩).2.1.mpr hmodP
    obtain ⟨h, _, hh⟩ := hbij.surjOn hev
    have hrep : RayEventRepresentative k E I :=
      ⟨hnon, hmodP, h, hh, exceptional_eval_of_orbit hCube hk hp hmod hP hh ▸ hEval⟩
    exact ⟨by rwa [hN], (frobenius_iff_class hArtin (rayEventClasses k E) I hP.1).mpr
      (((rayEventMass k hk E).1 I).mpr hrep)⟩
  -- The fiber over a counted rational prime consists of its two distinct split primes.
  have fiber_card (p : CountedPrime) : Nat.card {P : CountedIdeal // f P = p} = 2 := by
    have hp := p.property.2.1
    have hR : (3 : ℝ) < (p.val : ℝ) := hW₃ p.property.1
    have hp₃ : 3 < p.val := by exact_mod_cast hR
    obtain ⟨A, D, hA, hD, hne, hNA, hND, htwo⟩ := two_primes_above hp hp₃
      (rayPrimeFactorization.2.2.2.1 p.val hp p.property.2.2.1)
    let PA : CountedIdeal := ⟨A, counts_prime_above p A hA hNA⟩
    let PD : CountedIdeal := ⟨D, counts_prime_above p D hD hND⟩
    let a : {P : CountedIdeal // f P = p} := ⟨PA, Subtype.ext hNA⟩
    let d : {P : CountedIdeal // f P = p} := ⟨PD, Subtype.ext hND⟩
    refine Nat.card_eq_two_iff.mpr ⟨a, d, fun h ↦ hne (congrArg (fun x ↦ x.val.val) h),
      Set.eq_univ_of_forall ?_⟩
    intro X
    have h := (ideal_data X.val).1
    change rayIsPrimeAbove (f X.val).val X.val.val at h
    rw [X.property] at h
    rcases htwo _ h with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext (Subtype.ext h)))
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext h)))
  have : Finite CountedPrime := by
    obtain ⟨b, hb⟩ := hW
    obtain ⟨n, hn⟩ := exists_nat_ge b
    let g (p : CountedPrime) : Fin (n + 1) :=
      ⟨p.val, Nat.lt_succ_of_le (Nat.cast_le.mp ((hb p.property.1).trans hn))⟩
    exact Finite.of_injective g fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  let : Fintype CountedPrime := Fintype.ofFinite _
  let _ (p : CountedPrime) : Finite {P : CountedIdeal // f P = p} :=
    Nat.finite_of_card_ne_zero (by rw [fiber_card]; decide)
  change Nat.card CountedIdeal = 2 * Nat.card CountedPrime
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [fiber_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

end PartitionParityEtaPowers.Trace
