/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Trace.Ray.Ideals
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
public import PartitionParityEtaPowers.Trace.Ray.Representations
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Trace.Ray.IntegralModel

/-! # Oriented ideals and the norm form in `sec:law` -/

public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

local notation "O" => 𝓞 RayField

private lemma natCast_mem_above {p : ℕ} {P : Ideal O} (hP : rayIsPrimeAbove p P) :
    (p : O) ∈ P := by
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))

/-- A prime above a split rational prime must be one of the two specified factors. Used in
`eq:ideal`. -/
private lemma above_eq_of_split {p : ℕ} {A B P : Ideal O} (hp : p ≠ 0)
    (hA : A.IsPrime) (hB : B.IsPrime) (hNA : A.absNorm = p) (hNB : B.absNorm = p)
    (hAB : A * B = Ideal.span {(p : O)}) (hP : rayIsPrimeAbove p P) : P = A ∨ P = B := by
  have hle : A * B ≤ P := by
    rw [hAB, Ideal.span_singleton_le_iff_mem]
    exact natCast_mem_above hP
  rcases hP.1.mul_le.mp hle with h | h
  · let : A.IsPrime := hA
    have hmax : A.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
      (Ideal.absNorm_eq_zero_iff.not.mp (hNA.trans_ne hp)) hA
    exact Or.inl (hmax.eq_of_le hP.1.ne_top h).symm
  · let : B.IsPrime := hB
    have hmax : B.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
      (Ideal.absNorm_eq_zero_iff.not.mp (hNB.trans_ne hp)) hB
    exact Or.inr (hmax.eq_of_le hP.1.ne_top h).symm

private def integralConj : O ≃+* O :=
  (NumberField.RingOfIntegers.mapAlgEquiv rayConjugation).toRingEquiv

private lemma integralConj_involutive (x : O) : integralConj (integralConj x) = x := by
  apply NumberField.RingOfIntegers.ext
  change rayConjugation (rayConjugation (x : RayField)) = (x : RayField)
  simp [rayConjugation]

private lemma conj_conj (P : Ideal O) : rayConj (rayConj P) = P := by
  change (P.map integralConj.toRingHom).map integralConj.toRingHom = P
  rw [Ideal.map_map, show integralConj.toRingHom.comp integralConj.toRingHom = RingHom.id O from
    RingHom.ext integralConj_involutive, Ideal.map_id]

private lemma conj_mul (I J : Ideal O) : rayConj (I * J) = rayConj I * rayConj J :=
  Ideal.map_mul _ _ _

private lemma conj_pow (I : Ideal O) (b : ℕ) : rayConj (I ^ b) = rayConj I ^ b :=
  Ideal.map_pow _ _ _

private lemma integralConj_omega : integralConj integralOmega = -integralOmega := by
  apply NumberField.RingOfIntegers.ext
  change rayConjugation QuadraticAlgebra.omega = -(QuadraticAlgebra.omega : RayField)
  ext <;> simp [rayConjugation, QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.re_star]

private lemma conj_ramified : rayConj (rayP 2) = rayP 2 := by
  change Ideal.map integralConj.toRingHom (Ideal.span {(2 : O), integralOmega}) =
    Ideal.span {(2 : O), integralOmega}
  have he : integralConj.toRingHom integralOmega = -integralOmega := integralConj_omega
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_ofNat, he]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.subset_def]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.subset_def]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · change integralOmega ∈ (Ideal.span {(2 : O), -integralOmega} : Ideal O)
      simpa only [neg_neg] using Submodule.neg_mem _ (Ideal.subset_span (by simp :
        -integralOmega ∈ ({(2 : O), -integralOmega} : Set O)))

private abbrev normSpan (n v : ℤ) : Ideal O := Ideal.span {rayNormElement n v}

private lemma conj_normSpan (n v : ℤ) : rayConj (normSpan n v) = normSpan n (-v) := by
  change Ideal.map integralConj.toRingHom (Ideal.span {rayNormElement n v}) = _
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {integralConj (rayNormElement n v)} = Ideal.span {rayNormElement n (-v)}
  simp only [rayNormElement, map_add, map_mul, map_ofNat, map_intCast, integralConj_omega,
    Int.cast_neg, mul_neg, neg_mul]

private lemma normSpan_neg (n v : ℤ) : normSpan (-n) (-v) = normSpan n v := by
  have h : rayNormElement (-n) (-v) = -rayNormElement n v := by
    simp [rayNormElement, mul_neg, neg_mul, add_comm]
  change Ideal.span {rayNormElement (-n) (-v)} = _
  rw [h, Ideal.span_singleton_neg]

private lemma normSpan_eq_or_conj {n v n' v' : ℤ} (hn : |n| = |n'|) (hv : |v| = |v'|) :
    normSpan n v = normSpan n' v' ∨ normSpan n v = rayConj (normSpan n' v') := by
  rcases abs_eq_abs.mp hn with h | h <;> rcases abs_eq_abs.mp hv with k | k <;> rw [h, k]
  · exact Or.inl rfl
  · exact Or.inr (conj_normSpan _ _).symm
  · right
    rw [conj_normSpan, ← normSpan_neg n' (-v'), neg_neg]
  · exact Or.inl (normSpan_neg _ _)

/-- The split factorization at a prime of grade eleven, with either prime as first factor. Used in
`eq:ideal`. -/
private lemma oriented_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11)
    {P : Ideal O} (hP : rayIsPrimeAbove ℓ P) :
    rayIsPrimeAbove ℓ (rayConj P) ∧ P ≠ rayConj P ∧ P.absNorm = ℓ ∧
      (rayConj P).absNorm = ℓ ∧ P * rayConj P = Ideal.span {(ℓ : O)} := by
  obtain ⟨A, hA, hAc, hne, hNA, hNAc, hprod⟩ :=
    (rayPrimeFactorization.2.2.1 ℓ hℓ (by omega)).1 (rayPrimeFactorization.2.2.2.1 ℓ hℓ hmod)
  rcases above_eq_of_split hℓ.ne_zero hA.1 hAc.1 hNA hNAc hprod hP with rfl | rfl
  · exact ⟨hAc, hne, hNA, hNAc, hprod⟩
  · simpa only [conj_conj] using
      (show _ ∧ rayConj A ≠ A ∧ _ ∧ _ ∧ rayConj A * A = _ from
        ⟨hA, hne.symm, hNAc, hNA, by rwa [mul_comm]⟩)

private lemma primeToSix_of_above {p : ℕ} {P : Ideal O} (hP : rayIsPrimeAbove p P)
    (hp : p.Coprime 6) : rayPrimeToSix P := by
  have hc : IsCoprime (p : O) 6 := by
    simpa using hp.isCoprime.map (Int.castRingHom O)
  rw [rayPrimeToSix, Ideal.isCoprime_iff_sup_eq]
  apply top_unique
  rw [← (Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc]
  exact sup_le_sup_right ((Ideal.span_singleton_le_iff_mem _).mpr (natCast_mem_above hP)) _

private lemma pow_seven_residue {ℓ : ℕ} (hmod : ℓ % 24 = 11) (i : ℕ) :
    (7 ^ i * ℓ) % 24 = 11 ∨ (7 ^ i * ℓ) % 24 = 5 := by
  induction i with
  | zero => simp [hmod]
  | succ i ih =>
    rw [pow_succ', mul_assoc, Nat.mul_mod 7 (7 ^ i * ℓ)]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Each allocation has a generator after multiplication by the ramified ideal above two. Used in
`eq:ideal`. -/
private lemma allocation_generator {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11)
    {P : Ideal O} (hP : rayIsPrimeAbove ℓ P) (i : ℕ) (b : Fin (i + 1)) :
    let I := P * rayQ 1 ^ b.val * rayQ (-1) ^ (i - b.val)
    (∃ n v : ℤ, rayNormGenerator I n v) ∧
    ∀ n v : ℤ, rayNormGenerator I n v →
      n ≠ 0 ∧ v ≠ 0 ∧ 2 * n ^ 2 + 3 * v ^ 2 = (7 : ℤ) ^ i * (ℓ : ℤ) ∧
      ∀ x y : ℤ, rayNormGenerator I x y → (x = n ∧ y = v) ∨ (x = -n ∧ y = -v) := by
  let I := P * rayQ 1 ^ b.val * rayQ (-1) ^ (i - b.val)
  obtain ⟨hQ₁, hQ₂, _, _, hN₁, hN₂, _⟩ := rayPrimeFactorization.2.2.2.2
  have hNP := (oriented_prime hℓ hmod hP).2.2.1
  have hNorm : I.absNorm = 7 ^ i * ℓ := by
    have hb : b.val + (i - b.val) = i := by have := b.isLt; omega
    simp only [I, map_mul, map_pow, hN₁, hN₂, hNP]
    rw [mul_assoc, ← pow_add, hb, mul_comm]
  have hne : I ≠ ⊥ := by
    apply Ideal.absNorm_eq_zero_iff.not.mp
    rw [hNorm]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hℓ.ne_zero
  have hP₆ : ℓ.Coprime 6 :=
    hℓ.coprime_iff_not_dvd.mpr (fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega)
  have hcQ₁ : rayPrimeToSix (rayQ 1 ^ b.val) := (primeToSix_of_above hQ₁ (by decide)).pow_left
  have hcQ₂ : rayPrimeToSix (rayQ (-1) ^ (i - b.val)) :=
    (primeToSix_of_above hQ₂ (by decide)).pow_left
  have hc : rayPrimeToSix I := ((primeToSix_of_above hP hP₆).mul_left hcQ₁).mul_left hcQ₂
  have hnon : ¬ I.IsPrincipal := by
    intro h
    have hp := (rayClassAndNorms.2.2 I hne hc).1 h
    rw [hNorm] at hp
    rcases hp with hp | hp <;> rcases pow_seven_residue hmod i with hr | hr <;> omega
  obtain ⟨hgen, hinfo⟩ := (rayClassAndNorms.2.2 I hne hc).2 hnon
  refine ⟨hgen, fun n v hnv ↦ ?_⟩
  obtain ⟨h, hv, hn, _, _, huniq⟩ := hinfo n v hnv
  rw [hNorm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact ⟨fun hn₀ ↦ hn (hn₀ ▸ dvd_zero _), fun hv₀ ↦ by simp [hv₀] at hv, h.symm, huniq⟩

private lemma exists_above_dvd {p : ℕ} (hp : p.Prime) {I : Ideal O} (hI : p ∣ I.absNorm) :
    ∃ P : Ideal O, rayIsPrimeAbove p P ∧ P ∣ I := by
  obtain ⟨P, hP, hover, hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hI
  exact ⟨P, ⟨hP.isPrime, ⟨hover.symm⟩⟩, hd⟩

private lemma absNorm_factor_of_mul {I J T : Ideal O} {p u : ℕ}
    (hp : p ≠ 0) (hI : I.absNorm = p * u) (hJ : J.absNorm = p) (h : I = J * T) :
    T.absNorm = u := by
  have he := congrArg (fun A : Ideal O ↦ A.absNorm) h
  change I.absNorm = (J * T).absNorm at he
  rw [hI, map_mul, hJ] at he
  exact mul_left_cancel₀ hp he.symm

private lemma remove_split_factor {I A B : Ideal O} {p u : ℕ} (hp : p.Prime)
    (hI : I.absNorm = p * u) (hA : A.IsPrime) (hB : B.IsPrime)
    (hNA : A.absNorm = p) (hNB : B.absNorm = p) (hAB : A * B = Ideal.span {(p : O)}) :
    ∃ T : Ideal O, T.absNorm = u ∧ (I = A * T ∨ I = B * T) := by
  obtain ⟨P, hP, T, hT⟩ := exists_above_dvd hp (show p ∣ I.absNorm from ⟨u, hI⟩)
  rcases above_eq_of_split hp.ne_zero hA hB hNA hNB hAB hP with rfl | rfl
  · exact ⟨T, absNorm_factor_of_mul hp.ne_zero hI hNA hT, Or.inl hT⟩
  · exact ⟨T, absNorm_factor_of_mul hp.ne_zero hI hNB hT, Or.inr hT⟩

/-- An ideal of norm `7 ^ i` is a product of powers of the two primes at seven, with exponents
summing to `i`. Used in `eq:ideal`. -/
private lemma factor_norm_pow_seven (i : ℕ) {I : Ideal O} (hI : I.absNorm = 7 ^ i) :
    ∃ a b : ℕ, a + b = i ∧ I = rayQ 1 ^ a * rayQ (-1) ^ b := by
  induction i generalizing I with
  | zero =>
    refine ⟨0, 0, rfl, ?_⟩
    rw [pow_zero] at hI
    rw [pow_zero, pow_zero, one_mul, Ideal.one_eq_top]
    exact Ideal.absNorm_eq_one_iff.mp hI
  | succ i ih =>
    obtain ⟨hA, hB, _, _, hNA, hNB, hAB⟩ := rayPrimeFactorization.2.2.2.2
    obtain ⟨T, hT, h | h⟩ := remove_split_factor (by decide) (by rwa [← pow_succ'])
      hA.1 hB.1 hNA hNB hAB
    · obtain ⟨a, b, hab, he⟩ := ih hT
      refine ⟨a + 1, b, by omega, ?_⟩
      rw [h, he, pow_succ', mul_assoc]
    · obtain ⟨a, b, hab, he⟩ := ih hT
      refine ⟨a, b + 1, by omega, ?_⟩
      rw [h, he, pow_succ']
      exact mul_left_comm _ _ _

private lemma normSpan_absNorm {n v : ℤ} (hn : n ≠ 0) :
    ((normSpan n v).absNorm : ℤ) = 2 * (2 * n ^ 2 + 3 * v ^ 2) := by
  have h := rayIntegralModel.2.2.2.2.2.1 (2 * n) v (Or.inl (mul_ne_zero two_ne_zero hn))
  have he : rayNormElement n v = ((2 * n : ℤ) : O) + (v : O) * integralOmega := by
    simp [rayNormElement, Int.cast_mul]
  change ((Ideal.span {rayNormElement n v} : Ideal O).absNorm : ℤ) = _
  rw [he, h]
  ring

/-- A positive representation has either the chosen factor above `ℓ` or its conjugate. Used in
`eq:ideal`. -/
private lemma factor_normSpan {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11)
    {P : Ideal O} (hP : rayIsPrimeAbove ℓ P) {i : ℕ} {n v : ℤ} (hn : n ≠ 0)
    (hnv : 2 * n ^ 2 + 3 * v ^ 2 = (7 : ℤ) ^ i * (ℓ : ℤ)) :
    ∃ a b : ℕ, a + b = i ∧
      (normSpan n v = rayP 2 * (P * (rayQ 1 ^ a * rayQ (-1) ^ b)) ∨
       normSpan n v = rayP 2 * (rayConj P * (rayQ 1 ^ a * rayQ (-1) ^ b))) := by
  have hNI : (normSpan n v).absNorm = 2 * (7 ^ i * ℓ) := by
    exact_mod_cast ((normSpan_absNorm hn).trans (congrArg (fun x : ℤ ↦ 2 * x) hnv))
  obtain ⟨A, hA, J, hJ⟩ := exists_above_dvd (p := 2) Nat.prime_two ⟨7 ^ i * ℓ, hNI⟩
  obtain ⟨_, hN₂, _, hA₂⟩ := rayPrimeFactorization.1 2 (Or.inl rfl)
  rw [hA₂ A hA] at hJ
  have hNJ := absNorm_factor_of_mul (by decide) hNI hN₂ hJ
  obtain ⟨hPc, _, hNP, hNPc, hprod⟩ := oriented_prime hℓ hmod hP
  obtain ⟨T, hNT, h | h⟩ := remove_split_factor hℓ (by rwa [mul_comm ℓ])
    hP.1 hPc.1 hNP hNPc hprod
  · obtain ⟨a, b, hab, he⟩ := factor_norm_pow_seven i hNT
    exact ⟨a, b, hab, Or.inl (by rw [hJ, h, he])⟩
  · obtain ⟨a, b, hab, he⟩ := factor_norm_pow_seven i hNT
    exact ⟨a, b, hab, Or.inr (by rw [hJ, h, he])⟩

private lemma nonzero_of_norm {J : Ideal O} {m : ℕ} (hJ : J.absNorm = m) (hm : m ≠ 0) :
    J ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (hJ.trans_ne hm)

private lemma pow_pair_inj {A B : Ideal O} (hA : Prime A) (hB : Prime B) (hne : A ≠ B)
    {a b c d : ℕ} (h : A ^ a * B ^ b = A ^ c * B ^ d) : a = c := by
  classical
  have hc (s t : ℕ) :
      (UniqueFactorizationMonoid.normalizedFactors (A ^ s * B ^ t)).count A = s := by
    rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hA.ne_zero)
      (pow_ne_zero _ hB.ne_zero), hA.irreducible.normalizedFactors_pow,
      hB.irreducible.normalizedFactors_pow]
    simp [Multiset.mem_replicate, hne]
  rw [← hc a b, h, hc]

/-- A product oriented at `P` is not divisible by the other prime over `ℓ`. Used in `eq:ideal`. -/
private lemma conjugate_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11)
    {P : Ideal O} (hP : rayIsPrimeAbove ℓ P) (a b : ℕ) :
    ¬ rayConj P ∣ rayP 2 * (P * (rayQ 1 ^ a * rayQ (-1) ^ b)) := by
  obtain ⟨hPc, hne, hNP, hNPc, _⟩ := oriented_prime hℓ hmod hP
  obtain ⟨_, hN₂, _, _⟩ := rayPrimeFactorization.1 2 (Or.inl rfl)
  obtain ⟨_, _, _, _, hN₁, hNminus, _⟩ := rayPrimeFactorization.2.2.2.2
  have small_not_le {J : Ideal O} {p : ℕ} (hJ : J.absNorm = p) (hp : 0 < p) (hlt : p < ℓ) :
      ¬ J ≤ rayConj P := by
    intro h
    have hd := Ideal.absNorm_dvd_absNorm_of_le h
    rw [hJ, hNPc] at hd
    exact (not_lt_of_ge (Nat.le_of_dvd hp hd)) hlt
  intro hd
  rcases hPc.1.mul_le.mp (Ideal.dvd_iff_le.mp hd) with h₂ | hJ
  · exact small_not_le hN₂ (by decide) (by omega) h₂
  rcases hPc.1.mul_le.mp hJ with hP' | hQ
  · let : P.IsPrime := hP.1
    have hmax := Ring.DimensionLEOne.maximalOfPrime (nonzero_of_norm hNP hℓ.ne_zero) hP.1
    exact hne (hmax.eq_of_le hPc.1.ne_top hP')
  let : (rayConj P).IsPrime := hPc.1
  rcases hPc.1.mul_le.mp hQ with hQ | hQ
  · exact small_not_le hN₁ (by decide) (by omega) (Ideal.IsPrime.le_of_pow_le hQ)
  · exact small_not_le hNminus (by decide) (by omega) (Ideal.IsPrime.le_of_pow_le hQ)

private lemma conj_dvd_of_dvd {I J : Ideal O} (h : I ∣ J) : rayConj I ∣ rayConj J := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨rayConj T, conj_mul I T⟩

/-- Orienting the prime above `ℓ` gives exactly one positive representation for each allocation
of the `i` factors at seven. Used in `eq:ideal`. -/
@[blueprint "lem_ray_norm_representations"]
theorem rayNormRepresentations (ℓ : ℕ) (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11)
    (P : Ideal (𝓞 RayField)) (hP : rayIsPrimeAbove ℓ P) (i : ℕ) :
    ∃ e : Fin (i + 1) ≃ {nv : ℤ × ℤ //
      0 < nv.1 ∧ 0 < nv.2 ∧ 2 * nv.1 ^ 2 + 3 * nv.2 ^ 2 = (7 : ℤ) ^ i * (ℓ : ℤ)},
      ∀ b : Fin (i + 1), ∃ n v : ℤ,
        rayNormGenerator (P * rayQ 1 ^ b.val * rayQ (-1) ^ (i - b.val)) n v ∧
        (e b).val = (|n|, |v|) := by
  classical
  choose n v hgen using fun b ↦ (allocation_generator hℓ hmod hP i b).1
  have hdata (b : Fin (i + 1)) := (allocation_generator hℓ hmod hP i b).2 _ _ (hgen b)
  let F (b : Fin (i + 1)) : {nv : ℤ × ℤ //
      0 < nv.1 ∧ 0 < nv.2 ∧ 2 * nv.1 ^ 2 + 3 * nv.2 ^ 2 = (7 : ℤ) ^ i * (ℓ : ℤ)} :=
    ⟨(|n b|, |v b|), abs_pos.mpr (hdata b).1, abs_pos.mpr (hdata b).2.1,
      by simpa only [sq_abs] using (hdata b).2.2.1⟩
  have hOutput (b : Fin (i + 1)) {x y : ℤ}
      (hxy : rayNormGenerator (P * rayQ 1 ^ b.val * rayQ (-1) ^ (i - b.val)) x y) :
      (F b).val = (|x|, |y|) := by
    change (|n b|, |v b|) = (|x|, |y|)
    rcases (hdata b).2.2.2 x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
  have hForm (b : Fin (i + 1)) :
      normSpan (n b) (v b) = rayP 2 * (P * (rayQ 1 ^ b.val * rayQ (-1) ^ (i - b.val))) := by
    have h : normSpan (n b) (v b) = rayP 2 * (P * rayQ 1 ^ b.val * rayQ (-1) ^ (i - b.val)) :=
      Eq.symm (hgen b)
    simpa only [mul_assoc] using h
  obtain ⟨hQ₁, hQ₂, hne, hQ, hN₁, hN₂, _⟩ := rayPrimeFactorization.2.2.2.2
  have hInj : Function.Injective F := by
    intro a b h
    have hn := congrArg (fun t ↦ (t.1 : ℤ × ℤ).1) h
    have hv := congrArg (fun t ↦ (t.1 : ℤ × ℤ).2) h
    rcases normSpan_eq_or_conj hn hv with he | hc
    · rw [hForm, hForm] at he
      have hN₂' := (rayPrimeFactorization.1 2 (Or.inl rfl)).2.1
      have hNP := (oriented_prime hℓ hmod hP).2.2.1
      have hh := mul_left_cancel₀ (nonzero_of_norm hN₂' (by decide)) he
      have hh := mul_left_cancel₀ (nonzero_of_norm hNP hℓ.ne_zero) hh
      exact Fin.ext (pow_pair_inj ((Ideal.prime_iff_isPrime (nonzero_of_norm hN₁ (by decide))).mpr
        hQ₁.1) ((Ideal.prime_iff_isPrime (nonzero_of_norm hN₂ (by decide))).mpr hQ₂.1) hne hh)
    · have hd : P ∣ normSpan (n b) (v b) := by
        rw [hForm]
        exact (dvd_mul_right P _).trans (dvd_mul_left _ _)
      have hd' := conj_dvd_of_dvd hd
      rw [← hc, hForm] at hd'
      exact False.elim (conjugate_not_dvd hℓ hmod hP _ _ hd')
  have hSurj : Function.Surjective F := by
    rintro ⟨⟨x, y⟩, hx, hy, hxy⟩
    obtain ⟨a, b, hab, he | he⟩ := factor_normSpan hℓ hmod hP (ne_of_gt hx) hxy
    · let j : Fin (i + 1) := ⟨a, by omega⟩
      refine ⟨j, Subtype.ext ?_⟩
      have h : rayNormGenerator (P * rayQ 1 ^ j.val * rayQ (-1) ^ (i - j.val)) x y := by
        change rayP 2 * (P * rayQ 1 ^ a * rayQ (-1) ^ (i - a)) = normSpan x y
        rw [show i - a = b by omega, mul_assoc P, ← he]
      simpa only [abs_of_pos hx, abs_of_pos hy] using hOutput j h
    · let j : Fin (i + 1) := ⟨b, by omega⟩
      refine ⟨j, Subtype.ext ?_⟩
      have hQ' : rayConj (rayQ (-1)) = rayQ 1 := by rw [← hQ, conj_conj]
      have h : rayNormGenerator (P * rayQ 1 ^ j.val * rayQ (-1) ^ (i - j.val)) x (-y) := by
        change rayP 2 * (P * rayQ 1 ^ b * rayQ (-1) ^ (i - b)) = normSpan x (-y)
        rw [← conj_normSpan, he, conj_mul, conj_mul, conj_mul, conj_pow, conj_pow,
          conj_ramified, conj_conj, hQ, hQ', show i - b = a by omega, mul_assoc P,
          mul_comm (rayQ (-1) ^ a) (rayQ 1 ^ b)]
      simpa only [abs_neg, abs_of_pos hx, abs_of_pos hy] using hOutput j h
  exact ⟨Equiv.ofBijective F ⟨hInj, hSurj⟩, fun b ↦ ⟨n b, v b, hgen b, rfl⟩⟩

end PartitionParityEtaPowers.Trace
