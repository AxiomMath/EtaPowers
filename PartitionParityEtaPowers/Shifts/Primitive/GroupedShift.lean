/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finsupp.Defs
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Shifts.Primitive.RootObjects
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.PowerSeries.Basic
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Objectives.FaberCoefficients
import PartitionParityEtaPowers.Shifts.Contracts.EtaHeckeComp
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveTensorSupport
import PartitionParityEtaPowers.Shifts.Primitive.ArgumentsPole
import PartitionParityEtaPowers.Shifts.Primitive.DivisorSplit
import PartitionParityEtaPowers.Shifts.Primitive.GroupCoeff
import PartitionParityEtaPowers.Shifts.Primitive.RootReduction

/-! # The grouped primitive square-shift list -/

public section

namespace PartitionParityEtaPowers.Shifts

private def signedDifference (A r c y : ℕ) : ℤ := (c : ℤ) * r - (A : ℤ) * (y : ℤ) ^ 2

private def heights (j c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 c).filter fun h ↦ c = j * h ^ 2

private noncomputable def reducedRoots (S : Finset ℕ) (A N r R j : ℕ) : Finset ℕ := by
  classical
  exact (boundedShiftRoots A N (j * r) (j * R)).filter fun u ↦
    ∀ p ∈ S, p ^ 2 ∣ j → ¬ p ∣ u

private noncomputable def groupedColumns (D : LocalData) : Finset ℕ :=
  shiftSet D.F D.S ∪ (heckeTensorCoeff D.F D.S).support.biUnion fun ac ↦ ac.2.divisors

private theorem supported_coprime {D : LocalData} {a b : ℕ} (ha : 0 < a)
    (haS : a.primeFactors ⊆ D.S) (hb : ∀ p ∈ D.S, ¬ p ∣ b) : a.Coprime b :=
  Nat.coprime_of_dvd fun p hp hpa ↦ hb p (haS (hp.mem_primeFactors hpa ha.ne'))

private theorem local_not_dvd_six {D : LocalData} {p : ℕ} (hp : p ∈ D.S) : ¬ p ∣ 6 := by
  obtain ⟨hp', hp3⟩ := D.primes p hp
  intro h
  rcases hp'.dvd_mul.mp (show p ∣ 2 * 3 from h) with h₂ | h₃
  · exact (not_le_of_gt ((by decide : 2 < 3).trans hp3)) (Nat.le_of_dvd (by decide) h₂)
  · exact (not_le_of_gt hp3) (Nat.le_of_dvd (by decide) h₃)

private theorem local_not_dvd_of_chi_one {D : LocalData} {p n : ℕ} (hp : p ∈ D.S)
    (hn : chi p n = 1) : ¬ p ∣ n := by
  have hp' := (D.primes p hp).1
  have : NeZero p := ⟨hp'.ne_zero⟩
  have hc : n.Coprime p := by
    by_contra h
    have hz : chi p n = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
      simpa only [Int.gcd_natCast_natCast, Nat.Coprime] using h)
    exact one_ne_zero (hn.symm.trans hz)
  exact hp'.coprime_iff_not_dvd.mp hc.symm

private theorem shiftSet_spec {D : LocalData} {j : ℕ} (hj : j ∈ shiftSet D.F D.S) :
    0 < j ∧ j.primeFactors ⊆ D.S ∧ D.M ∣ j :=
  ⟨(Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1,
    (Finset.mem_filter.mp hj).2.2.2.1⟩

private theorem mem_bounded_iff {A N r R c y : ℕ} (hA : 0 < A) :
    y ∈ boundedShiftRoots A N (c * r) (c * R) ↔
      0 < y ∧ y.Coprime 6 ∧ A * y ^ 2 ≤ c * R ∧ signedDifference A r c y ≠ 0 ∧
        (N : ℤ) ∣ signedDifference A r c y := by
  simp only [boundedShiftRoots, Finset.mem_filter, Finset.mem_Icc, Nat.cast_mul, signedDifference]
  constructor
  · rintro ⟨⟨hy, _⟩, _, hcop, hb, hm, hN⟩
    exact ⟨hy, hcop, hb, hm, hN⟩
  · rintro ⟨hy, hcop, hb, hm, hN⟩
    have hy' : y ≤ A * y ^ 2 := by
      rw [pow_two]
      exact (Nat.le_mul_of_pos_right y hy).trans (Nat.le_mul_of_pos_left _ hA)
    exact ⟨⟨hy, hy'.trans hb⟩, hA, hcop, hb, hm, hN⟩

private theorem mem_square_roots_iff {A x M u : ℕ} (hA : 0 < A) :
    u ∈ squareShiftRoots A x M ↔ 0 < u ∧ u.Coprime (6 * M) ∧ A * u ^ 2 < x := by
  simp only [squareShiftRoots, Finset.mem_filter, Finset.mem_Icc, Nat.le_sqrt',
    Nat.le_div_iff_mul_le hA]
  constructor
  · rintro ⟨⟨hu, _⟩, hc, hb⟩
    exact ⟨hu, hc, hb⟩
  · rintro ⟨hu, hc, hb⟩
    exact ⟨⟨hu, mul_comm A (u ^ 2) ▸ hb.le⟩, hc, hb⟩

private theorem scaled_difference {A r c j h u : ℕ} (hc : c = j * h ^ 2) :
    signedDifference A r c (h * u) = (h : ℤ) ^ 2 * signedDifference A r j u := by
  simp only [hc, signedDifference, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_sub]
  congr 1 <;> ac_rfl

private theorem bounded_scale_iff {A N r R c j h u : ℕ} (hA : 0 < A) (hh : 0 < h)
    (hc : c = j * h ^ 2) (hh6 : h.Coprime 6) (hhN : h.Coprime N) :
    h * u ∈ boundedShiftRoots A N (c * r) (c * R) ↔
      u ∈ boundedShiftRoots A N (j * r) (j * R) := by
  rw [mem_bounded_iff hA, mem_bounded_iff hA, scaled_difference hc]
  have hb : A * (h * u) ^ 2 ≤ c * R ↔ A * u ^ 2 ≤ j * R := by
    rw [hc, mul_pow, show A * (h ^ 2 * u ^ 2) = (A * u ^ 2) * h ^ 2 by ac_rfl,
      show j * h ^ 2 * R = (j * R) * h ^ 2 by ac_rfl, mul_le_mul_iff_left₀ (pow_pos hh 2)]
  have hdiv : (N : ℤ) ∣ (h : ℤ) ^ 2 * signedDifference A r j u ↔
      (N : ℤ) ∣ signedDifference A r j u := by
    simp only [Int.natCast_dvd, Int.natAbs_mul, ← Nat.cast_pow, Int.natAbs_natCast]
    exact (hhN.pow_left 2).symm.dvd_mul_left
  have hh' : (h : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hh.ne'
  have hpos : 0 < h * u ↔ 0 < u := by
    simp [Nat.pos_iff_ne_zero, hh.ne']
  have hpow : (h : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ hh'
  have hcop : (h * u).Coprime 6 ↔ u.Coprime 6 :=
    ⟨fun hh' ↦ (Nat.coprime_mul_iff_left.mp hh').2, fun hu ↦ hh6.mul_left hu⟩
  have hne : (h : ℤ) ^ 2 * signedDifference A r j u ≠ 0 ↔ signedDifference A r j u ≠ 0 :=
    ⟨right_ne_zero_of_mul, mul_ne_zero hpow⟩
  simp only [hpos, hcop, hb, hne, hdiv]

private theorem reduced_height_data {D : LocalData} {c j h : ℕ} (hc : 0 < c)
    (hcS : c.primeFactors ⊆ D.S) (heq : c = j * h ^ 2) :
    j.primeFactors ⊆ D.S ∧ h.primeFactors ⊆ D.S := by
  refine ⟨(Nat.primeFactors_mono ?_ hc.ne').trans hcS, (Nat.primeFactors_mono ?_ hc.ne').trans hcS⟩
  · exact ⟨h ^ 2, heq⟩
  · exact ⟨j * h, by rw [heq, pow_two]; ac_rfl⟩

private theorem groupedColumns_spec {D : LocalData} (hD : D.Restricted) {j : ℕ}
    (hj : j ∈ groupedColumns D) : 0 < j ∧ j.primeFactors ⊆ D.S := by
  rcases Finset.mem_union.mp hj with hj | hj
  · exact ⟨(shiftSet_spec hj).1, (shiftSet_spec hj).2.1⟩
  · obtain ⟨ac, hac, hj⟩ := Finset.mem_biUnion.mp hj
    have hs := (primitiveTensor_support_lexMax D hD).1 ac hac
    exact ⟨Nat.pos_of_mem_divisors hj, (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hj)
      hs.2.1.ne').trans hs.2.2.2.1⟩

/-- Index the bounded list by its reduced columns and roots, preserving multiplicity.
Used in `eq:primshift`. -/
private theorem sum_regrouped (D : LocalData) (hD : D.Restricted) (A N r R : ℕ)
    (hA : 0 < A) (hNunit : ∀ p ∈ D.S, ¬ p ∣ N) (f : (ℕ × ℕ) → ℤ → ZMod 2) :
    let W := heckeTensorCoeff D.F D.S
    (∑ ac ∈ W.support, ∑ y ∈ boundedShiftRoots A N (ac.2 * r) (ac.2 * R),
      f ac (signedDifference A r ac.2 y / (N : ℤ))) =
    ∑ j ∈ groupedColumns D, ∑ u ∈ reducedRoots D.S A N r R j,
      ∑ ac ∈ W.support, ∑ h ∈ heights j ac.2,
        f ac ((h : ℤ) ^ 2 * (signedDifference A r j u / (N : ℤ))) := by
  intro W
  classical
  have hS (p : ℕ) (hp : p ∈ D.S) := (D.primes p hp).1
  have hsupp := (primitiveTensor_support_lexMax D hD).1
  have hscale {ac : ℕ × ℕ} (hac : ac ∈ W.support) {j h u : ℕ} (hh : 0 < h)
      (heq : ac.2 = j * h ^ 2) :
      h * u ∈ boundedShiftRoots A N (ac.2 * r) (ac.2 * R) ↔
        u ∈ boundedShiftRoots A N (j * r) (j * R) := by
    have hc := hsupp ac hac
    have hhS := (reduced_height_data hc.2.1 hc.2.2.2.1 heq).2
    exact bounded_scale_iff hA hh heq (supported_coprime hh hhS fun _ ↦ local_not_dvd_six)
      (supported_coprime hh hhS hNunit)
  simp_rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij
    (fun (x : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ × ℕ, ℕ) ↦
      (⟨x.2.2.1, x.2.2.2 * x.2.1⟩ : Σ _ : ℕ × ℕ, ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨j, u, ac, h⟩ hx
    simp only [Finset.mem_sigma, reducedRoots, heights, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    obtain ⟨_, hu, hac, ⟨hh, _⟩, heq⟩ := hx
    exact ⟨hac, (hscale hac hh heq).2 hu.1⟩
  · rintro ⟨j, u, ac, h⟩ hx ⟨j', u', ac', h'⟩ hx' heq
    have hacEq : ac = ac' := congrArg Sigma.fst heq
    subst ac'
    have hyEq : h * u = h' * u' := congrArg (fun x : Σ _ : ℕ × ℕ, ℕ ↦ x.2) heq
    simp only [Finset.mem_coe, Finset.mem_sigma, reducedRoots, heights, Finset.mem_filter,
      Finset.mem_Icc] at hx hx'
    obtain ⟨hj, ⟨hu, hred⟩, hac, ⟨hh, _⟩, hcEq⟩ := hx
    obtain ⟨hj', ⟨hu', hred'⟩, _, ⟨hh', _⟩, hcEq'⟩ := hx'
    have hc := hsupp ac hac
    have huy := (mem_bounded_iff hA).1 ((hscale hac hh hcEq).2 hu)
    obtain ⟨z, _, huniq⟩ := primitiveRoot_reduction D.S hS ac.2 (h * u)
      hc.2.1 huy.1 hc.2.2.2.1
    have h1 := huniq (j, u, h) ⟨(groupedColumns_spec hD hj).1, ((mem_bounded_iff hA).1 hu).1,
      hh, hcEq, rfl, hred⟩
    have h2 := huniq (j', u', h') ⟨(groupedColumns_spec hD hj').1, ((mem_bounded_iff hA).1 hu').1,
      hh', hcEq', hyEq, hred'⟩
    have he : (j, u, h) = (j', u', h') := h1.trans h2.symm
    have he' : j = j' ∧ u = u' ∧ h = h' := by simpa only [Prod.mk.injEq] using he
    obtain ⟨rfl, rfl, rfl⟩ := he'
    rfl
  · rintro ⟨ac, y⟩ hy
    obtain ⟨hac, hy⟩ := Finset.mem_sigma.mp hy
    have hc := hsupp ac hac
    obtain ⟨⟨j, u, h⟩, ⟨hj, _, hh, hcEq, hyEq, hred⟩, _⟩ := primitiveRoot_reduction D.S hS
      ac.2 y hc.2.1 ((mem_bounded_iff hA).1 hy).1 hc.2.2.2.1
    have hjdiv : j ∣ ac.2 := ⟨h ^ 2, hcEq⟩
    have hhdiv : h ∣ ac.2 := ⟨j * h, by rw [hcEq, pow_two]; ac_rfl⟩
    have hcol : j ∈ groupedColumns D := Finset.mem_union_right _ <|
      Finset.mem_biUnion.mpr ⟨ac, hac, Nat.mem_divisors.mpr ⟨hjdiv, hc.2.1.ne'⟩⟩
    have hu := (hscale hac hh hcEq).1 (hyEq ▸ hy)
    refine ⟨⟨j, u, ac, h⟩, ?_, by simp only [hyEq]⟩
    exact Finset.mem_sigma.mpr ⟨hcol, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨hu, hred⟩, Finset.mem_sigma.mpr
        ⟨hac, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh, Nat.le_of_dvd hc.2.1 hhdiv⟩, hcEq⟩⟩⟩⟩
  · rintro ⟨j, u, ac, h⟩ hx
    simp only [Finset.mem_sigma, reducedRoots, heights, Finset.mem_filter] at hx
    obtain ⟨_, ⟨hu, _⟩, _, _, heq⟩ := hx
    rw [scaled_difference heq, Int.mul_ediv_assoc _ ((mem_bounded_iff hA).1 hu).2.2.2.2]

private theorem supportedPart_dvd (S : Finset ℕ) {t : ℤ} (ht : t ≠ 0) :
    (primitiveSupportedPart S t : ℤ) ∣ t := by
  apply Int.natCast_dvd.mpr
  unfold primitiveSupportedPart
  refine (Finset.prod_dvd_prod_of_subset S (S ∪ t.natAbs.primeFactors) _
    Finset.subset_union_left).trans (dvd_of_eq ?_)
  rw [← Finsupp.prod_of_support_subset t.natAbs.factorization
    (by rw [Nat.support_factorization]; exact Finset.subset_union_right) (· ^ ·)
    (fun p _ ↦ pow_zero p), Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr ht)]

private theorem supportedPart_pos_coprime (D : LocalData) (m : ℤ) :
    0 < primitiveSupportedPart D.S m ∧ (primitiveSupportedPart D.S m).Coprime 6 := by
  unfold primitiveSupportedPart
  exact ⟨Finset.prod_pos (fun p hp ↦ pow_pos (D.primes p hp).1.pos _),
    Nat.Coprime.prod_left (fun p hp ↦
      ((D.primes p hp).1.coprime_iff_not_dvd.mpr (local_not_dvd_six hp)).pow_left _)⟩

private theorem supportedPart_mul_unit (D : LocalData) {N : ℕ} {t : ℤ} (hN : 0 < N)
    (ht : t ≠ 0) (hNunit : ∀ p ∈ D.S, ¬ p ∣ N) :
    primitiveSupportedPart D.S ((N : ℤ) * t) = primitiveSupportedPart D.S t := by
  simp only [primitiveSupportedPart, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.factorization_mul hN.ne' (Int.natAbs_ne_zero.mpr ht)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hNunit p hp), zero_add]

private theorem faber_scale_sum
    (hMod : Inputs.LevelNineModularity)
    (hHecke : Inputs.UnramifiedWeightZeroHecke)
    (D : LocalData) {a h d : ℕ} (ha : 0 < a) (hh : 0 < h) (hd : D.ShiftIndex d)
    (haS : a.primeFactors ⊆ D.S) (hhS : h.primeFactors ⊆ D.S)
    {t t₀ : ℤ} (ht : t ≠ 0) (ht₀ : t = (primitiveSupportedPart D.S t : ℤ) * t₀) :
    let b := h ^ 2 * primitiveSupportedPart D.S t
    faberCoeff (a * d) ((h : ℤ) ^ 2 * t) =
      ∑ e₀ ∈ shiftCommonDivisors d t₀, ∑ e₁ ∈ shiftCommonDivisors a (b : ℤ),
        partCoeff (shiftDivisorArgument a (b : ℤ) e₁ * shiftDivisorArgument d t₀ e₀) := by
  intro b
  have ha6 := supported_coprime ha haS (fun _ ↦ local_not_dvd_six)
  have hd6 : d.Coprime 6 := (Nat.coprime_mul_iff_right.mp hd.2.1).1
  have hdS (p : ℕ) (hp : p ∈ D.S) : d.Coprime p :=
    (Nat.coprime_mul_iff_right.mp hd.2.1).2.of_dvd_right (Finset.dvd_prod_of_mem id hp)
  obtain ⟨hbij, harg⟩ := primitiveDivisor_split D.S (fun p hp ↦ (D.primes p hp).1)
    a h d ha hh hd.1 t t₀ ht ht₀ haS hhS hdS
  have hb : (b : ℤ) = (h : ℤ) ^ 2 * (primitiveSupportedPart D.S t : ℤ) := by
    simp only [b, Nat.cast_mul, Nat.cast_pow]
  rw [faberCoeff_eq_sum_partCoeff hMod hHecke _ (Nat.mul_pos ha hd.1) (ha6.mul_left hd6), hb]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun e : ℕ × ℕ ↦ e.1 * e.2) ?_ ?_ ?_ ?_
  · exact fun e he ↦ hbij.1 (Finset.mem_product.mp he)
  · exact fun x hx y hy ↦ hbij.2.1 (Finset.mem_product.mp hx) (Finset.mem_product.mp hy)
  · intro e he
    obtain ⟨x, hx, hxe⟩ := hbij.2.2 he
    exact ⟨x, Finset.mem_product.mpr hx, hxe⟩
  · intro e he
    obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp he
    rw [harg e.1 h₀ e.2 h₁]

private theorem coeff_one_hecke (a : ℕ) (n : ℤ) :
    PowerSeries.coeff 1 (etaHecke a (PowerSeries.mk fun k : ℕ ↦ partCoeff ((k : ℤ) * n))) =
      partCoeff ((a : ℤ) * n) := by
  simp [etaHecke]

private theorem coeff_one_hecke_comp {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ha6 : a.Coprime 6) (hb6 : b.Coprime 6) (n : ℤ) :
    PowerSeries.coeff 1 ((etaHecke a).comp (etaHecke b)
      (PowerSeries.mk fun k : ℕ ↦ partCoeff ((k : ℤ) * n))) =
    ∑ e ∈ shiftCommonDivisors a (b : ℤ), partCoeff (shiftDivisorArgument a (b : ℤ) e * n) := by
  rw [(etaHecke_comp_divisorSum a b ha hb ha6 hb6).1]
  simp only [LinearMap.sum_apply, map_sum, coeff_one_hecke, shiftCommonDivisors, Int.natAbs_natCast,
    shiftDivisorArgument, Int.natCast_ediv, Nat.cast_mul, Nat.cast_pow]

/-- Take the coefficient of index one after evaluating the operator identity.
Used in `eq:primshift`. -/
private theorem evaluate_group (D : LocalData) (j u z : ℕ)
    (h : let W := heckeTensorCoeff D.F D.S
      (∑ ac ∈ W.support, ∑ h ∈ heights j ac.2, W ac • (etaHecke ac.1).comp (etaHecke (h ^ 2 * z))) =
        (if j ∈ shiftSet D.F D.S ∧ u.Coprime D.M then ∑ b ∈ D.F, etaHecke b else 0))
    (hc : ∀ ac ∈ (heckeTensorCoeff D.F D.S).support, ∀ h ∈ heights j ac.2,
      0 < ac.1 ∧ 0 < h ^ 2 * z ∧ ac.1.Coprime 6 ∧ (h ^ 2 * z).Coprime 6) (n : ℤ) :
    let W := heckeTensorCoeff D.F D.S
    (∑ ac ∈ W.support, ∑ h ∈ heights j ac.2, W ac *
        ∑ e ∈ shiftCommonDivisors ac.1 (↑(h ^ 2 * z : ℕ) : ℤ),
          partCoeff (shiftDivisorArgument ac.1 (↑(h ^ 2 * z : ℕ) : ℤ) e * n)) =
      if j ∈ shiftSet D.F D.S ∧ u.Coprime D.M then delta D.F n else 0 := by
  intro W
  let g : EtaForm := PowerSeries.mk fun k : ℕ ↦ partCoeff ((k : ℤ) * n)
  have he := congrArg (fun L : EtaForm →ₗ[ZMod 2] EtaForm ↦ PowerSeries.coeff 1 (L g)) h
  have hl : (∑ ac ∈ W.support, ∑ h ∈ heights j ac.2,
      PowerSeries.coeff 1 ((W ac • (etaHecke ac.1).comp (etaHecke (h ^ 2 * z))) g)) =
      (∑ ac ∈ W.support, ∑ h ∈ heights j ac.2, W ac *
        ∑ e ∈ shiftCommonDivisors ac.1 (↑(h ^ 2 * z : ℕ) : ℤ),
          partCoeff (shiftDivisorArgument ac.1 (↑(h ^ 2 * z : ℕ) : ℤ) e * n)) := by
    apply Finset.sum_congr rfl
    intro ac hac
    apply Finset.sum_congr rfl
    intro h hh
    obtain ⟨ha, hb, ha6, hb6⟩ := hc ac hac h hh
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
    exact congrArg (W ac * ·) (coeff_one_hecke_comp ha hb ha6 hb6 n)
  simp only [LinearMap.sum_apply, map_sum] at he
  rw [← hl, he]
  split_ifs
  · simp only [LinearMap.sum_apply, map_sum, g, coeff_one_hecke, delta]
  · simp only [LinearMap.zero_apply, map_zero]

private noncomputable def groupValue (D : LocalData) (d j : ℕ) (t : ℤ) : ZMod 2 :=
  let W := heckeTensorCoeff D.F D.S
  ∑ ac ∈ W.support, ∑ h ∈ heights j ac.2, W ac * faberCoeff (ac.1 * d) ((h : ℤ) ^ 2 * t)

private theorem divided_difference_mul {N : ℕ} {m : ℤ} (hmN : (N : ℤ) ∣ m) :
    (N : ℤ) * (m / (N : ℤ)) = m := by
  rw [mul_comm, Int.ediv_mul_cancel hmN]

private theorem divided_difference_ne_zero {N : ℕ} {m : ℤ} (hmN : (N : ℤ) ∣ m) (hm : m ≠ 0) :
    m / (N : ℤ) ≠ 0 := by
  intro h
  exact hm (by simpa only [h, mul_zero] using (divided_difference_mul hmN).symm)

private theorem divided_difference_pos_iff {N : ℕ} {m : ℤ} (hN : 0 < N) (hmN : (N : ℤ) ∣ m) :
    0 < m / (N : ℤ) ↔ 0 < m := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  nth_rw 2 [← divided_difference_mul hmN]
  exact (mul_pos_iff_of_pos_left hN').symm

/-- Evaluate one reduced group, either as a primitive divisor sum or as zero.
Used in `eq:primshift`. -/
private theorem groupValue_eq
    (hMod : Inputs.LevelNineModularity) (hHecke : Inputs.UnramifiedWeightZeroHecke)
    (D : LocalData) (hD : D.Restricted) (d : ℕ) (hd : D.ShiftIndex d)
    {A N r R j u : ℕ} (hA : 0 < A) (hN : 0 < N)
    (hlocal : ∀ p ∈ D.S, chi p A = 1 ∧ chi p N = 1 ∧ chi p r = D.sigma p)
    (hj : j ∈ groupedColumns D) (hu : u ∈ reducedRoots D.S A N r R j) :
    let t := signedDifference A r j u / (N : ℤ)
    groupValue D d j t =
        (if j ∈ shiftSet D.F D.S ∧ u.Coprime D.M then shiftDivisorSum D.F d t else 0) ∧
      (j ∈ shiftSet D.F D.S → u.Coprime D.M → ∀ p ∈ D.S, chi p (-t) = 1) := by
  intro t
  let m := signedDifference A r j u
  let z := primitiveSupportedPart D.S m
  let t₀ := t / (z : ℤ)
  obtain ⟨hu', hred⟩ := Finset.mem_filter.mp hu
  obtain ⟨_, _, _, hm, hmN⟩ := (mem_bounded_iff hA).mp hu'
  have hmEq : (N : ℤ) * t = m := divided_difference_mul hmN
  have ht := divided_difference_ne_zero hmN hm
  have hz : 0 < z := (supportedPart_pos_coprime D m).1
  have hz6 : z.Coprime 6 := (supportedPart_pos_coprime D m).2
  have hzt : z = primitiveSupportedPart D.S t := by
    change primitiveSupportedPart D.S m = _
    rw [← hmEq, supportedPart_mul_unit D hN ht (fun p hp ↦
      local_not_dvd_of_chi_one hp (hlocal p hp).2.1)]
  have ht₀ : t = (primitiveSupportedPart D.S t : ℤ) * t₀ := by
    rw [← hzt]
    exact (divided_difference_mul (hzt ▸ supportedPart_dvd D.S ht)).symm
  obtain ⟨hgroup, hsign⟩ := primitiveGroup_coeff D hD A r j u
    (groupedColumns_spec hD hj).1 (groupedColumns_spec hD hj).2
    (fun p hp ↦ ⟨(hlocal p hp).2.2, (hlocal p hp).1, hred p hp⟩) m z hm hz rfl rfl
  let W := heckeTensorCoeff D.F D.S
  have hparts {ac : ℕ × ℕ} (hac : ac ∈ W.support) {h : ℕ} (hh : h ∈ heights j ac.2) :
      0 < ac.1 ∧ ac.1.primeFactors ⊆ D.S ∧ 0 < h ∧ h.primeFactors ⊆ D.S := by
    have hc := (primitiveTensor_support_lexMax D hD).1 ac hac
    obtain ⟨hh', he⟩ := Finset.mem_filter.mp hh
    exact ⟨hc.1, hc.2.2.1, (Finset.mem_Icc.mp hh').1,
      (reduced_height_data hc.2.1 hc.2.2.2.1 he).2⟩
  constructor
  · let g (ac : ℕ × ℕ) (h e₀ : ℕ) := W ac *
      ∑ e₁ ∈ shiftCommonDivisors ac.1 (↑(h ^ 2 * z : ℕ) : ℤ),
        partCoeff (shiftDivisorArgument ac.1 (↑(h ^ 2 * z : ℕ) : ℤ) e₁ *
          shiftDivisorArgument d t₀ e₀)
    have hcoeff : ∀ ac ∈ W.support, ∀ h ∈ heights j ac.2,
        0 < ac.1 ∧ 0 < h ^ 2 * z ∧ ac.1.Coprime 6 ∧ (h ^ 2 * z).Coprime 6 := by
      intro ac hac h hh
      obtain ⟨ha, haS, hh', hhS⟩ := hparts hac hh
      have ha6 := supported_coprime ha haS (fun _ ↦ local_not_dvd_six)
      have hh6 := supported_coprime hh' hhS (fun _ ↦ local_not_dvd_six)
      exact ⟨ha, mul_pos (pow_pos hh' _) hz, ha6, (hh6.pow_left 2).mul_left hz6⟩
    calc
      groupValue D d j t = ∑ ac ∈ W.support, ∑ h ∈ heights j ac.2,
          ∑ e₀ ∈ shiftCommonDivisors d t₀, g ac h e₀ := by
        unfold groupValue
        apply Finset.sum_congr rfl
        intro ac hac
        apply Finset.sum_congr rfl
        intro h hh
        obtain ⟨ha, haS, hh', hhS⟩ := hparts hac hh
        simp only [g]
        rw [faber_scale_sum hMod hHecke D ha hh' hd haS hhS ht ht₀, ← hzt, Finset.mul_sum]
      _ = ∑ ac ∈ W.support, ∑ e₀ ∈ shiftCommonDivisors d t₀,
          ∑ h ∈ heights j ac.2, g ac h e₀ :=
        Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ = ∑ e₀ ∈ shiftCommonDivisors d t₀, ∑ ac ∈ W.support,
          ∑ h ∈ heights j ac.2, g ac h e₀ := Finset.sum_comm
      _ = ∑ e₀ ∈ shiftCommonDivisors d t₀,
          if j ∈ shiftSet D.F D.S ∧ u.Coprime D.M then delta D.F (shiftDivisorArgument d t₀ e₀)
          else 0 := Finset.sum_congr rfl (fun e₀ _ ↦
            evaluate_group D j u z hgroup hcoeff (shiftDivisorArgument d t₀ e₀))
      _ = _ := by
        by_cases h : j ∈ shiftSet D.F D.S ∧ u.Coprime D.M
        · have hz₁ := (hsign (shiftSet_spec h.1).2.2 h.2).1
          have ht₀' : t₀ = t := by simp [t₀, hz₁]
          simp [h, ht₀', shiftDivisorSum]
        · simp [h]
  · intro hj' huM p hp
    have hs := (hsign (shiftSet_spec hj').2.2 huM).2 p hp
    have hneg : -m = (N : ℤ) * (-t) := by rw [← hmEq, mul_neg]
    have hs' : chi p (-m) = chi p N * chi p (-t) := by
      rw [hneg]
      exact jacobiSym.mul_left _ _ _
    rw [(hlocal p hp).2.1, one_mul] at hs'
    exact hs'.symm.trans hs

private def positiveRoots (D : LocalData) (A N r j : ℕ) : Finset ℕ :=
  (squareShiftRoots A (j * r) D.M).filter fun u ↦ (N : ℤ) ∣ signedDifference A r j u

private theorem positiveRoots_iff {D : LocalData} {A N r R j u : ℕ}
    (hA : 0 < A) (hN : 0 < N) (hrR : r ≤ R) :
    u ∈ positiveRoots D A N r j ↔ u ∈ reducedRoots D.S A N r R j ∧ u.Coprime D.M ∧
      0 < signedDifference A r j u / (N : ℤ) := by
  have hdiff : 0 < signedDifference A r j u ↔ A * u ^ 2 < j * r := by
    simp only [signedDifference, sub_pos, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_lt]
  constructor
  · intro hu
    obtain ⟨hu, hmN⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu, hcop, hlt⟩ := (mem_square_roots_iff hA).mp hu
    obtain ⟨hu6, huM⟩ := Nat.coprime_mul_iff_right.mp hcop
    have hm := hdiff.mpr hlt
    refine ⟨Finset.mem_filter.mpr ⟨(mem_bounded_iff hA).mpr ⟨hu, hu6, ?_, hm.ne', hmN⟩, ?_⟩,
      huM, (divided_difference_pos_iff hN hmN).mpr hm⟩
    · exact hlt.le.trans (Nat.mul_le_mul_left j hrR)
    · intro p hp _
      exact (D.primes p hp).1.coprime_iff_not_dvd.mp
        (huM.of_dvd_right (Finset.dvd_prod_of_mem id hp)).symm
  · rintro ⟨hu, huM, hpos⟩
    obtain ⟨hu', hred⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu, hu6, _, _, hmN⟩ := (mem_bounded_iff hA).mp hu'
    exact Finset.mem_filter.mpr ⟨(mem_square_roots_iff hA).mpr ⟨hu, hu6.mul_right huM,
      hdiff.mp ((divided_difference_pos_iff hN hmN).mp hpos)⟩, hmN⟩

/-- The weighted signed shift list reduces to positive primitive shifts, all
satisfying the local argument conditions. Used in `eq:primshift`. -/
@[blueprint "lem_primitive_grouped_shift"]
theorem primitiveGrouped_shift
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (D : LocalData) (hD : D.Restricted) (d : ℕ) (hd : D.ShiftIndex d)
    (A N r R : ℕ) (hA : 0 < A) (hN : 0 < N) (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (hlocal : ∀ p ∈ D.S, chi p A = 1 ∧ chi p N = 1 ∧ chi p r = D.sigma p) :
    let W := heckeTensorCoeff D.F D.S
    let t (c y : ℕ) : ℤ := (c : ℤ) * r - (A : ℤ) * (y : ℤ) ^ 2
    let roots (j : ℕ) := (squareShiftRoots A (j * r) D.M).filter (fun u ↦ (N : ℤ) ∣ t j u)
    (∑ ac ∈ W.support, W ac * ∑ y ∈ boundedShiftRoots A N (ac.2 * r) (ac.2 * R),
      faberCoeff (ac.1 * d) (t ac.2 y / (N : ℤ))) =
      (∑ j ∈ shiftSet D.F D.S, ∑ u ∈ roots j, shiftDivisorSum D.F d (t j u / (N : ℤ))) ∧
    ∀ j ∈ shiftSet D.F D.S, ∀ u ∈ roots j,
      0 < t j u / (N : ℤ) ∧ D.ShiftArguments d (t j u / (N : ℤ)) := by
  obtain ⟨r', rfl⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨R', rfl⟩ : ∃ k : ℕ, R = k + 1 := ⟨R - 1, by omega⟩
  intro W t roots
  have hNunit (p : ℕ) (hp : p ∈ D.S) : ¬p ∣ N :=
    local_not_dvd_of_chi_one hp (hlocal p hp).2.1
  have hgroup {j u : ℕ} (hj : j ∈ groupedColumns D)
      (hu : u ∈ reducedRoots D.S A N (r' + 1) (R' + 1) j) :=
    groupValue_eq hLevelNineModularity hUnramifiedWeightZeroHecke D hD d hd hA hN hlocal hj hu
  have hcol {j : ℕ} (hj : j ∈ shiftSet D.F D.S) : j ∈ groupedColumns D :=
    Finset.mem_union_left _ hj
  have hroots {j u : ℕ} : u ∈ roots j ↔ u ∈ reducedRoots D.S A N (r' + 1) (R' + 1) j ∧
      u.Coprime D.M ∧ 0 < t j u / (N : ℤ) := positiveRoots_iff hA hN hrR
  have hk0 : ∃ p ∈ D.S, D.k p = 0 := by
    obtain ⟨p, hp⟩ := hD.1
    exact ⟨p, hp, hD.2.1 p hp⟩
  constructor
  · simp_rw [Finset.mul_sum]
    refine (sum_regrouped D hD A N (r' + 1) (R' + 1) hA hNunit
      (fun ac m ↦ W ac * faberCoeff (ac.1 * d) m)).trans ?_
    change (∑ j ∈ groupedColumns D, ∑ u ∈ reducedRoots D.S A N (r' + 1) (R' + 1) j,
      groupValue D d j (t j u / (N : ℤ))) = _
    calc
      _ = ∑ j ∈ groupedColumns D,
          if j ∈ shiftSet D.F D.S then ∑ u ∈ roots j, shiftDivisorSum D.F d (t j u / (N : ℤ))
          else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hj' : j ∈ shiftSet D.F D.S
        · rw [ite_eq_left hj']
          calc
            _ = ∑ u ∈ reducedRoots D.S A N (r' + 1) (R' + 1) j,
                if u ∈ roots j then shiftDivisorSum D.F d (t j u / (N : ℤ)) else 0 := by
              apply Finset.sum_congr rfl
              intro u hu
              obtain ⟨hval, hsign⟩ := hgroup hj hu
              by_cases hr' : u ∈ roots j
              · rw [ite_eq_left hr']
                rw [ite_eq_left ⟨hj', (hroots.mp hr').2.1⟩] at hval
                exact hval
              · rw [ite_eq_right hr']
                by_cases huM : u.Coprime D.M
                · have ht' : ¬0 < t j u / (N : ℤ) := fun h ↦ hr' (hroots.mpr ⟨hu, huM, h⟩)
                  obtain ⟨_, _, _, hm, hmN⟩ := (mem_bounded_iff hA).mp (Finset.mem_filter.mp hu).1
                  have ht₀ := divided_difference_ne_zero hmN hm
                  have hneg : t j u / (N : ℤ) < 0 := lt_of_le_of_ne (le_of_not_gt ht') ht₀
                  have hz := (primitiveArguments_pole D d _ hd (hsign hj' huM)).2 hneg hk0
                  rw [ite_eq_left ⟨hj', huM⟩] at hval
                  exact hval.trans hz
                · rw [ite_eq_right (fun h ↦ huM h.2)] at hval
                  exact hval
            _ = _ := by
              rw [← Finset.sum_filter]
              have he : (reducedRoots D.S A N (r' + 1) (R' + 1) j).filter (· ∈ roots j) =
                  roots j := by
                ext u
                rw [Finset.mem_filter]
                exact and_iff_right_of_imp (fun h ↦ (hroots.mp h).1)
              rw [he]
        · rw [ite_eq_right hj', Finset.sum_eq_zero]
          intro u hu
          have hval := (hgroup hj hu).1
          rw [ite_eq_right (fun h ↦ hj' h.1)] at hval
          exact hval
      _ = _ := by
        rw [← Finset.sum_filter]
        have he : (groupedColumns D).filter (· ∈ shiftSet D.F D.S) = shiftSet D.F D.S := by
          ext j
          rw [Finset.mem_filter]
          exact and_iff_right_of_imp hcol
        rw [he]
  · intro j hj u hu
    obtain ⟨hred, huM, hpos⟩ := hroots.mp hu
    exact ⟨hpos, (primitiveArguments_pole D d _ hd ((hgroup (hcol hj) hred).2 hj huM)).1⟩

end PartitionParityEtaPowers.Shifts
