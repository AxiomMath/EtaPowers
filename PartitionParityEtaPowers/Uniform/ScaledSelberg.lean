/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import PartitionParityEtaPowers.Uniform.RootNumber

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SelbergSieve
import PartitionParityEtaPowers.Uniform.ScaledCRT
import TauCeti.NumberTheory.Chebyshev.Mertens
import TauCeti.NumberTheory.SelbergSieve

/-! # Upper sieve for dilated translates of squares -/

public section

open Finset Nat ArithmeticFunction BoundingSieve
open scoped BigOperators ArithmeticFunction.Moebius

namespace PartitionParityEtaPowers

private theorem scaledRootNumber_prime_le_two (b : ℕ) {p : ℕ} (hp : p.Prime) :
    scaledRootNumber b p ≤ 2 := by
  rw [scaledRootNumber, hp.primeFactors, prod_singleton]
  rcases jacobiSym.trichotomy (-(4 * (b : ℤ))) p with h | h | h <;> norm_num [h]

private noncomputable def scaledDensity (b : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p ↦ (scaledRootNumber b p : ℝ) / p)

private theorem scaledDensity_apply (b : ℕ) {d : ℕ} (hd : Squarefree d) :
    scaledDensity b d = (scaledRootNumber b d : ℝ) / d := by
  rw [scaledDensity, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,
    Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd, scaledRootNumber]
  congr 1
  apply congrArg (fun n : ℕ ↦ (n : ℝ))
  exact prod_congr rfl fun p hp ↦ by
    rw [scaledRootNumber, (Nat.prime_of_mem_primeFactors hp).primeFactors, prod_singleton]

private theorem scaledRootNumber_le_self (b : ℕ) {d : ℕ} (hd : Squarefree d)
    (hodd : ∀ p ∈ d.primeFactors, 2 < p) : scaledRootNumber b d ≤ d := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  rw [scaledRootNumber]
  apply Finset.prod_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h := scaledRootNumber_prime_le_two b hpp
  rw [scaledRootNumber, hpp.primeFactors, prod_singleton] at h
  exact h.trans (hodd p hp).le

private theorem squarefree_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (P.prod id) := by
  change Squarefree (∏ p ∈ P, p)
  simpa only [Nat.primeFactors_prod hP] using Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)

private theorem scaledDensity_prime_lt_one (b : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    scaledDensity b p < 1 := by
  rw [scaledDensity_apply b hp.squarefree, div_lt_one (by exact_mod_cast hp.pos)]
  exact_mod_cast (scaledRootNumber_prime_le_two b hp).trans_lt hp2

private theorem sum_scaled_values (I : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ I.image f, ((I.filter (fun u ↦ f u = n)).card : ℝ) * w n =
      ∑ u ∈ I, w (f u) := by
  rw [← sum_fiberwise_of_maps_to (fun u hu ↦ mem_image_of_mem f hu) (fun u ↦ w (f u))]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_congr rfl (fun u hu ↦ show w (f u) = w n by rw [(mem_filter.mp hu).2])]
  simp

private theorem sum_scaled_values_filter (I : Finset ℕ) (f : ℕ → ℕ) (A : ℕ → Prop)
    [DecidablePred A] :
    ∑ n ∈ I.image f, (if A n then ((I.filter (fun u ↦ f u = n)).card : ℝ) else 0) =
      ((I.filter (fun u ↦ A (f u))).card : ℝ) := by
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    using sum_scaled_values I f (fun n ↦ if A n then 1 else 0)

/-- The multiplicity of a value is its fibre size in the interval being sifted.
Used in `lem:scaled`. -/
private noncomputable def scaledBoundingSieve (P : Finset ℕ) (b c U : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < scaledRootNumber b p) : BoundingSieve where
  support := (Icc 1 U).image (fun u ↦ b + c ^ 2 * u ^ 2)
  prodPrimes := P.prod id
  prodPrimes_squarefree := squarefree_prod_primes fun p hp ↦ (hP p hp).1
  weights := fun n ↦ ((Icc 1 U).filter (fun u ↦ b + c ^ 2 * u ^ 2 = n)).card
  weights_nonneg := fun _ ↦ Nat.cast_nonneg _
  totalMass := U
  nu := scaledDensity b
  nu_mult := IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp hd
    have hm : p ∈ P := by
      rw [← Nat.primeFactors_prod (fun p hp ↦ (hP p hp).1)]
      exact (Nat.mem_primeFactors_of_ne_zero
        (squarefree_prod_primes (fun p hp ↦ (hP p hp).1)).ne_zero).mpr ⟨hp, hd⟩
    rw [scaledDensity_apply b hp.squarefree]
    exact div_pos (Nat.cast_pos.mpr (hP p hm).2.2) (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hd
    have hm : p ∈ P := by
      rw [← Nat.primeFactors_prod (fun p hp ↦ (hP p hp).1)]
      exact (Nat.mem_primeFactors_of_ne_zero
        (squarefree_prod_primes (fun p hp ↦ (hP p hp).1)).ne_zero).mpr ⟨hp, hd⟩
    exact scaledDensity_prime_lt_one b hp (hP p hm).2.1

private theorem scaledBoundingSieve_siftedSum (P : Finset ℕ) (b c U : ℕ) (hP) :
    (scaledBoundingSieve P b c U hP).siftedSum =
      (((Icc 1 U).filter (fun u ↦ (b + c ^ 2 * u ^ 2).Coprime (P.prod id))).card : ℝ) := by
  calc
    _ = (((Icc 1 U).filter (fun u ↦ (P.prod id).Coprime (b + c ^ 2 * u ^ 2))).card : ℝ) :=
      sum_scaled_values_filter (Icc 1 U) (fun u ↦ b + c ^ 2 * u ^ 2)
        (fun n ↦ (P.prod id).Coprime n)
    _ = _ := by
      rw [show (Icc 1 U).filter (fun u ↦ (P.prod id).Coprime (b + c ^ 2 * u ^ 2)) =
        (Icc 1 U).filter (fun u ↦ (b + c ^ 2 * u ^ 2).Coprime (P.prod id)) from
        filter_congr (fun _ _ ↦ Nat.coprime_comm)]

private theorem coprime_two_mul_of_odd_prime {p c : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hc : ¬ p ∣ c) : p.Coprime (2 * c) :=
  hp.coprime_iff_not_dvd.mpr fun h ↦
    (hp.dvd_mul.mp h).elim (fun h ↦ not_le_of_gt hp2 (Nat.le_of_dvd (by decide) h)) hc

private theorem scaledBoundingSieve_rem_le {P : Finset ℕ} {b c U : ℕ} {hP}
    (hc : ∀ p ∈ P, ¬ p ∣ c) {d : ℕ} (hd : d ∣ P.prod id) :
    |(scaledBoundingSieve P b c U hP).rem d| ≤ (d : ℝ) := by
  let s := scaledBoundingSieve P b c U hP
  have hsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hd
  have hsub : d.primeFactors ⊆ P := by
    rw [← Nat.primeFactors_prod (fun p hp ↦ (hP p hp).1)]
    exact Nat.primeFactors_mono hd s.prodPrimes_ne_zero
  have hcop : d.Coprime (2 * c) := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Nat.Coprime.prod_left fun p hp ↦
      coprime_two_mul_of_odd_prime (hP p (hsub hp)).1 (hP p (hsub hp)).2.1 (hc p (hsub hp))
  have hsum : s.multSum d =
      (((Icc 1 U).filter (fun u ↦ d ∣ b + c ^ 2 * u ^ 2)).card : ℝ) := by
    exact sum_scaled_values_filter (Icc 1 U) (fun u ↦ b + c ^ 2 * u ^ 2) (d ∣ ·)
  change |s.rem d| ≤ _
  rw [BoundingSieve.rem, hsum, show s.nu d = scaledDensity b d from rfl,
    scaledDensity_apply b hsq, show s.totalMass = (U : ℝ) from rfl, mul_comm _ (U : ℝ),
    ← mul_div_assoc]
  exact (scaledRootCount_error_le b c U d (Nat.pos_of_ne_zero hsq.ne_zero) hsq hcop).trans
    (by exact_mod_cast scaledRootNumber_le_self b hsq (fun p hp ↦ (hP p (hsub hp)).2.1))

private theorem sum_divisors_coprime_mul {d e : ℕ} (h : d.Coprime e) (f : ℕ → ℝ) :
    ∑ n ∈ (d * e).divisors, f n = ∑ i ∈ d.divisors, ∑ j ∈ e.divisors, f (i * j) := by
  rw [h.divisors_mul, sum_map]
  exact (sum_attach _ (fun p : ℕ × ℕ ↦ f (p.1 * p.2))).trans
    (sum_product' _ _ (fun i j ↦ f (i * j)))

/-- In the divisor product for `d * e`, the multiples of `d` are exactly the pairs `(d,j)`.
Used in `lem:scaled`. -/
private theorem sum_selbergTerms_multiples {s : BoundingSieve} {d e : ℕ}
    (hde : d * e = s.prodPrimes) (F : ℕ → Prop) [DecidablePred F] :
    (∑ n ∈ s.prodPrimes.divisors, if d ∣ n ∧ F n then s.selbergTerms n else 0) =
      s.selbergTerms d * ∑ j ∈ e.divisors, if F (d * j) then s.selbergTerms j else 0 := by
  have hs : Squarefree (d * e) := hde ▸ s.prodPrimes_squarefree
  have hc := Nat.coprime_of_squarefree_mul hs
  rw [← hde, sum_divisors_coprime_mul hc, sum_eq_single d, mul_sum]
  · refine sum_congr rfl fun j hj ↦ ?_
    simp only [dvd_mul_right, true_and, mul_ite, mul_zero,
      s.selbergTerms_isMultiplicative.map_mul_of_coprime
        (hc.coprime_dvd_right (dvd_of_mem_divisors hj))]
  · intro i hi hid
    refine sum_eq_zero fun j hj ↦ ite_eq_right ?_
    exact fun h ↦ hid (dvd_antisymm (dvd_of_mem_divisors hi)
      ((hc.coprime_dvd_right (dvd_of_mem_divisors hj)).dvd_of_dvd_mul_right h.1))
  · exact fun h ↦ False.elim (h (mem_divisors.mpr ⟨dvd_rfl,
      (Squarefree.squarefree_of_dvd (dvd_mul_right d e) hs).ne_zero⟩))

/-- Expanding the numerator over pairs of divisors of `d` and of its complement shows that
it is bounded by the cutoff sum: replacing `d` by any of its divisors keeps each term in range.
Used in `lem:scaled`. -/
private theorem abs_selbergWeights_le_one (s : BoundingSieve) {y : ℝ} (hy : 1 ≤ y)
    {d : ℕ} (hd : d ∣ s.prodPrimes) : |s.selbergWeights y d| ≤ 1 := by
  obtain ⟨e, he⟩ := hd
  have hde : d * e = s.prodPrimes := he.symm
  have hd : d ∣ s.prodPrimes := ⟨e, he⟩
  have hE : e ∣ s.prodPrimes := hde ▸ dvd_mul_left e d
  have hc := s.prodPrimes_squarefree
  rw [← hde] at hc
  have hcop := Nat.coprime_of_squarefree_mul hc
  have hsumD : (s.nu d)⁻¹ * s.selbergTerms d = ∑ i ∈ d.divisors, s.selbergTerms i := by
    rw [mul_comm, ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd,
      ← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd]
  have hnum : (s.nu d)⁻¹ * (∑ n ∈ s.prodPrimes.divisors,
      if d ∣ n ∧ (n : ℝ) ≤ y then s.selbergTerms n else 0) ≤ s.truncatedSelbergSum y := by
    rw [sum_selbergTerms_multiples hde (fun n ↦ (n : ℝ) ≤ y), ← mul_assoc, hsumD,
      sum_mul, s.truncatedSelbergSum_def y, ← hde, sum_divisors_coprime_mul hcop]
    refine sum_le_sum fun i hi ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hi' := dvd_of_mem_divisors hi
    have hj' := dvd_of_mem_divisors hj
    rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
      ((hcop.coprime_dvd_left hi').coprime_dvd_right hj')]
    by_cases h : ((d * j : ℕ) : ℝ) ≤ y
    · have hij : ((i * j : ℕ) : ℝ) ≤ y :=
        (Nat.cast_le.mpr (Nat.mul_le_mul_right j (Nat.le_of_dvd
          (Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hd).ne_zero) hi'))).trans h
      rw [ite_eq_left h, ite_eq_left hij]
    · rw [ite_eq_right h, mul_zero]
      split_ifs
      · exact mul_nonneg (s.selbergTerms_pos (hi'.trans hd)).le
          (s.selbergTerms_pos (hj'.trans hE)).le
      · rfl
  have hG := s.truncatedSelbergSum_pos hy
  have hsum₀ : 0 ≤ ∑ n ∈ s.prodPrimes.divisors,
      if d ∣ n ∧ (n : ℝ) ≤ y then s.selbergTerms n else 0 := by
    refine sum_nonneg fun n hn ↦ ?_
    split_ifs
    · exact (s.selbergTerms_pos (dvd_of_mem_divisors hn)).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)
  rw [s.selbergWeights_def y, ite_eq_left hd, abs_mul, abs_mul, abs_mul, hmu, mul_one,
    abs_of_nonneg (inv_nonneg.mpr (s.nu_pos_of_dvd_prodPrimes hd).le),
    abs_of_nonneg (inv_nonneg.mpr hG.le), abs_of_nonneg hsum₀,
    mul_right_comm, ← div_eq_mul_inv]
  exact (div_le_one hG).mpr hnum

private theorem selbergTerms_at_prime {s : BoundingSieve} {p : ℕ} (hp : p.Prime) :
    s.selbergTerms p = s.nu p / (1 - s.nu p) := by
  rw [s.selbergTerms_apply, hp.primeFactors, prod_singleton, div_eq_mul_inv]

private theorem sum_selbergTerms_multiples_prime (s : BoundingSieve) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ s.prodPrimes) :
    (∑ n ∈ s.prodPrimes.divisors, if p ∣ n then s.selbergTerms n else 0) =
      s.nu p * ∑ n ∈ s.prodPrimes.divisors, s.selbergTerms n := by
  obtain ⟨e, he⟩ := hd
  have hde : p * e = s.prodPrimes := he.symm
  have hcop := Nat.coprime_of_squarefree_mul
    (show Squarefree (p * e) from hde ▸ s.prodPrimes_squarefree)
  have hsum := sum_selbergTerms_multiples hde (fun _ ↦ True)
  simp only [and_true, ite_true] at hsum
  rw [hsum]
  have hfull : (∑ n ∈ s.prodPrimes.divisors, s.selbergTerms n) =
      (1 + s.selbergTerms p) * ∑ j ∈ e.divisors, s.selbergTerms j := by
    rw [← hde, sum_divisors_coprime_mul hcop, hp.divisors,
      sum_insert (by simp [hp.ne_one.symm]), sum_singleton, add_mul, one_mul]
    simp only [one_mul]
    rw [mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj ↦
      s.selbergTerms_isMultiplicative.map_mul_of_coprime
        (hcop.coprime_dvd_right (dvd_of_mem_divisors hj)))
  rw [hfull, ← mul_assoc]
  congr 1
  rw [selbergTerms_at_prime hp]
  have h1 := (sub_pos.mpr (s.nu_lt_one_of_prime p hp ⟨e, he⟩)).ne'
  field_simp
  ring

private theorem sum_selbergTerms_log (s : BoundingSieve) :
    ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log d =
      (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) *
        (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d) := by
  classical
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        ∑ p ∈ s.prodPrimes.primeFactors, if p ∣ d then s.selbergTerms d * Real.log p else 0 := by
      refine sum_congr rfl fun d hd ↦ ?_
      have hsq := s.squarefree_of_mem_divisors_prodPrimes hd
      have hps : s.prodPrimes.primeFactors.filter (· ∣ d) = d.primeFactors := by
        ext p
        simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero hsq.ne_zero,
          Nat.mem_primeFactors_of_ne_zero s.prodPrimes_ne_zero]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (dvd_of_mem_divisors hd)⟩, h.2⟩⟩
      rw [← sum_filter, hps, ← mul_sum]
      congr 1
      rw [← Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr
        (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hsq]
    _ = _ := by
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun p hp ↦ ?_
      calc
        _ = (∑ d ∈ s.prodPrimes.divisors, if p ∣ d then s.selbergTerms d else 0) * Real.log p := by
          rw [sum_mul]
          exact sum_congr rfl fun d _ ↦ by split_ifs <;> simp
        _ = _ := by
          rw [sum_selbergTerms_multiples_prime s (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)]
          ring

/-- The logarithmic moment bounds the mass above `z ^ 4` by three quarters of the full sum.
Used in `lem:scaled`. -/
private theorem truncatedSelbergSum_inv_le (s : BoundingSieve) {z : ℝ} (hz : 1 < z)
    (hm : ∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p ≤ 3 * Real.log z) :
    (s.truncatedSelbergSum (z ^ 4))⁻¹ ≤
      4 * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) := by
  classical
  let T := ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d
  let G := s.truncatedSelbergSum (z ^ 4)
  have hG : 0 < G := s.truncatedSelbergSum_pos (one_le_pow₀ hz.le)
  have hT : 0 ≤ T := sum_nonneg fun d hd ↦ (s.selbergTerms_pos (dvd_of_mem_divisors hd)).le
  have hlog := Real.log_pos hz
  have htail : (T - G) * (4 * Real.log z) ≤
      ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log d := by
    change ((∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d) -
      s.truncatedSelbergSum (z ^ 4)) * (4 * Real.log z) ≤ _
    rw [s.truncatedSelbergSum_def, ← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun d hd ↦ ?_
    have hg := (s.selbergTerms_pos (dvd_of_mem_divisors hd)).le
    split_ifs with h
    · rw [sub_self, zero_mul]
      exact mul_nonneg hg (Real.log_nonneg (by exact_mod_cast pos_of_mem_divisors hd))
    · rw [sub_zero]
      apply mul_le_mul_of_nonneg_left _ hg
      have h' := Real.log_le_log (pow_pos (zero_lt_one.trans hz) 4) (le_of_not_ge h)
      rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have hbound : T ≤ 4 * G := by
    have hmoment := (sum_selbergTerms_log s).le.trans (mul_le_mul_of_nonneg_right hm hT)
    have h' := htail.trans hmoment
    apply le_of_mul_le_mul_right _ hlog
    linarith only [h']
  have hprod : T = (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p))⁻¹ := by
    dsimp [T]
    rw [← s.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree
      s.prodPrimes_squarefree, ← Finset.prod_inv_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    rw [selbergTerms_at_prime (Nat.prime_of_mem_primeFactors hp)]
    have h1 := (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).ne'
    field_simp
    ring
  have hprod₀ : 0 < ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) :=
    prod_pos fun p hp ↦ sub_pos.mpr (s.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  rw [hprod] at hbound
  rw [inv_eq_one_div] at hbound ⊢
  apply (div_le_iff₀ hG).mpr
  have h := (div_le_iff₀ hprod₀).mp hbound
  simpa only [mul_assoc, mul_comm G] using h

/-- Charge each remainder to the ordered pairs of indices whose lcm gives that remainder.
Used in `lem:scaled`. -/
private theorem errSum_scaled_le (s : BoundingSieve) {y : ℝ} (hy : 1 ≤ y)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.errSum (lambdaSquared (s.selbergWeights y)) ≤ y ^ 4 := by
  classical
  let D := s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y)
  let w := s.selbergWeights y
  have hcoeff (n : ℕ) (hn : n ∈ s.prodPrimes.divisors) :
      |lambdaSquared w n| ≤
        ∑ a ∈ D, ∑ b ∈ D, if n = a.lcm b then (1 : ℝ) else 0 := by
    let Dn := n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y)
    have hsub : Dn ⊆ D := fun d hd ↦ mem_filter.mpr
      ⟨Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero (dvd_of_mem_divisors hn)
        (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
    have hc : lambdaSquared w n = ∑ a ∈ Dn, ∑ b ∈ Dn,
        if n = a.lcm b then w a * w b else 0 := by
      rw [lambdaSquared, show Dn = n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y) from rfl,
        sum_filter]
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases ha : (a : ℝ) ≤ y
      · rw [ite_eq_left ha, sum_filter]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases hb : (b : ℝ) ≤ y
        · rw [ite_eq_left hb]
        · simp [w, hb, s.selbergWeights_eq_zero_of_lt y b (lt_of_not_ge hb)]
      · simp [w, ha, s.selbergWeights_eq_zero_of_lt y a (lt_of_not_ge ha)]
    rw [hc]
    calc
      _ ≤ ∑ a ∈ Dn, ∑ b ∈ Dn, if n = a.lcm b then (1 : ℝ) else 0 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb ↦ ?_)
        split_ifs
        · rw [abs_mul, ← mul_one (1 : ℝ)]
          exact mul_le_mul (abs_selbergWeights_le_one s hy (dvd_of_mem_divisors (mem_filter.mp
            (hsub ha)).1)) (abs_selbergWeights_le_one s hy (dvd_of_mem_divisors (mem_filter.mp
            (hsub hb)).1)) (abs_nonneg _) zero_le_one
        · simp
      _ ≤ _ := by
        calc
          _ ≤ ∑ a ∈ D, ∑ b ∈ Dn, if n = a.lcm b then (1 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ ↦ sum_nonneg fun b _ ↦ by positivity)
          _ ≤ _ := sum_le_sum fun a _ ↦
            sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ by positivity
  have hlcm {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) : a.lcm b ∣ s.prodPrimes :=
    Nat.lcm_dvd (dvd_of_mem_divisors (mem_filter.mp ha).1)
      (dvd_of_mem_divisors (mem_filter.mp hb).1)
  have hD : (D.card : ℝ) ≤ y := by
    have hsub : D ⊆ Icc 1 ⌊y⌋₊ := fun d hd ↦ mem_Icc.mpr
      ⟨pos_of_mem_divisors (mem_filter.mp hd).1,
        (Nat.le_floor_iff (zero_le_one.trans hy)).mpr (mem_filter.mp hd).2⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (zero_le_one.trans hy))
  calc
    _ ≤ ∑ n ∈ s.prodPrimes.divisors, ∑ a ∈ D, ∑ b ∈ D,
        if n = a.lcm b then |s.rem n| else 0 := by
      unfold BoundingSieve.errSum
      refine sum_le_sum fun n hn ↦
        (mul_le_mul_of_nonneg_right (hcoeff n hn) (abs_nonneg _)).trans ?_
      simp only [sum_mul, ite_mul, one_mul, zero_mul, le_refl]
    _ = ∑ a ∈ D, ∑ b ∈ D, |s.rem (a.lcm b)| := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun b hb ↦ ?_
      have hmem := mem_divisors.mpr ⟨hlcm ha hb, s.prodPrimes_ne_zero⟩
      rw [sum_eq_single_of_mem (a.lcm b) hmem (fun n _ hn ↦ ite_eq_right hn), ite_eq_left rfl]
    _ ≤ ∑ _a ∈ D, ∑ _b ∈ D, y ^ 2 := by
      refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ (hrem _ (hlcm ha hb)).trans ?_
      have hab : (a.lcm b : ℝ) ≤ (a : ℝ) * b := by
        exact_mod_cast Nat.lcm_le_mul (pos_of_mem_divisors (mem_filter.mp ha).1)
          (pos_of_mem_divisors (mem_filter.mp hb).1)
      rw [sq]
      exact hab.trans (mul_le_mul (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (Nat.cast_nonneg b) (zero_le_one.trans hy))
    _ ≤ y ^ 4 := by
      simp only [sum_const, nsmul_eq_mul]
      calc
        (D.card : ℝ) * (D.card * y ^ 2) ≤ y * (y * y ^ 2) := by gcongr
        _ = _ := by ring

private theorem not_dvd_scaled_of_rootNumber_zero {b c U p u : ℕ} (hu : u ∈ Icc 1 U)
    (hp : p.Prime) (hp2 : 2 < p) (hc : ¬ p ∣ c) (hv : scaledRootNumber b p = 0) :
    ¬ p ∣ b + c ^ 2 * u ^ 2 := by
  have hz := scaledRootCount_error_le b c U p hp.pos hp.squarefree
    (coprime_two_mul_of_odd_prime hp hp2 hc)
  have hzero : ((Icc 1 U).filter (fun u ↦ p ∣ b + c ^ 2 * u ^ 2)).card = 0 := by
    exact_mod_cast (show (((Icc 1 U).filter (fun u ↦ p ∣ b + c ^ 2 * u ^ 2)).card : ℝ) = 0 by
      simpa [hv] using hz)
  exact fun h ↦ (notMem_empty u) (card_eq_zero.mp hzero ▸ mem_filter.mpr ⟨hu, h⟩)

/-- `lem:scaled`: the finite upper sieve with a uniform polynomial remainder. -/
@[blueprint "lem_uniform_selberg"]
theorem scaledSiftedCount_upper_bound :
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ z ≥ z₀, ∀ (P : Finset ℕ) (b c U : ℕ),
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ (p : ℝ) < z ∧ ¬ p ∣ c) →
      (((Finset.Icc 1 U).filter (fun u ↦ (b + c ^ 2 * u ^ 2).Coprime (P.prod id))).card : ℝ) ≤
        4 * U * (∏ p ∈ P, (1 - (scaledRootNumber b p : ℝ) / p)) + z ^ 16 := by
  classical
  let B := Real.log 4 + 4
  refine ⟨max 2 (Real.exp (2 * B)), le_max_left _ _, ?_⟩
  intro z hz P b c U hP
  have hz2 : (2 : ℝ) ≤ z := (le_max_left _ _).trans hz
  have hz1 : 1 < z := lt_of_lt_of_le (by norm_num) hz2
  have hB : 2 * B ≤ Real.log z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((le_max_right _ _).trans hz)
  let P' := P.filter (fun p ↦ 0 < scaledRootNumber b p)
  have hP' (p : ℕ) (hp : p ∈ P') : p.Prime ∧ 2 < p ∧ 0 < scaledRootNumber b p :=
    ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩
  let s := scaledBoundingSieve P' b c U hP'
  have hprimeFactors : s.prodPrimes.primeFactors = P' :=
    Nat.primeFactors_prod fun p hp ↦ (hP' p hp).1
  have hcount :
      ((Icc 1 U).filter (fun u ↦ (b + c ^ 2 * u ^ 2).Coprime (P.prod id))) =
        (Icc 1 U).filter (fun u ↦ (b + c ^ 2 * u ^ 2).Coprime (P'.prod id)) := by
    apply filter_congr
    intro u hu
    simp only [Nat.coprime_prod_right_iff, id_eq]
    constructor
    · exact fun h p hp ↦ h p (mem_filter.mp hp).1
    · intro h p hp
      by_cases hv : 0 < scaledRootNumber b p
      · exact h p (mem_filter.mpr ⟨hp, hv⟩)
      · exact ((hP p hp).1.coprime_iff_not_dvd.mpr
          (not_dvd_scaled_of_rootNumber_zero hu (hP p hp).1 (hP p hp).2.1
            (hP p hp).2.2.2 (Nat.eq_zero_of_not_pos hv))).symm
  have hproduct : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) =
      ∏ p ∈ P, (1 - (scaledRootNumber b p : ℝ) / p) := by
    rw [hprimeFactors]
    calc
      _ = ∏ p ∈ P', (1 - (scaledRootNumber b p : ℝ) / p) := by
        refine prod_congr rfl fun p hp ↦ ?_
        rw [show s.nu p = scaledDensity b p from rfl, scaledDensity_apply b (hP' p hp).1.squarefree]
      _ = _ := by
        rw [show P' = P.filter (fun p ↦ 0 < scaledRootNumber b p) from rfl, prod_filter]
        refine prod_congr rfl fun p _ ↦ ?_
        split_ifs with h
        · rfl
        · simp [Nat.eq_zero_of_not_pos h]
  have hmean : ∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p ≤ 3 * Real.log z := by
    rw [hprimeFactors]
    have hsub : P' ⊆ Nat.primesLE ⌊z⌋₊ := fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff (zero_le_one.trans hz1.le)).mpr (hP p (mem_filter.mp hp).1).2.2.1.le,
        (hP' p hp).1⟩
    calc
      _ ≤ ∑ p ∈ P', 2 * (Real.log p / p) := by
        refine sum_le_sum fun p hp ↦ ?_
        have hpp := (hP' p hp).1
        rw [show s.nu p = scaledDensity b p from rfl, scaledDensity_apply b hpp.squarefree]
        calc
          _ ≤ (2 / (p : ℝ)) * Real.log p :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (by exact_mod_cast scaledRootNumber_prime_le_two b hpp) (Nat.cast_nonneg p))
              (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
          _ = _ := by ring
      _ = 2 * ∑ p ∈ P', Real.log p / p := by rw [mul_sum]
      _ ≤ 2 * ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / p := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
            (Nat.cast_nonneg p)
      _ ≤ 3 * Real.log z := by linarith only [Chebyshev.sum_primesLE_log_div_le hz1.le, hB]
  have hmain := (truncatedSelbergSum_inv_le s hz1 hmean).trans_eq (congrArg (4 * ·) hproduct)
  have herr : s.errSum (lambdaSquared (s.selbergWeights (z ^ 4))) ≤ z ^ 16 := by
    rw [show z ^ 16 = (z ^ 4) ^ 4 by ring]
    exact errSum_scaled_le s (one_le_pow₀ hz1.le) fun d hd ↦
      scaledBoundingSieve_rem_le (fun p hp ↦ (hP p (mem_filter.mp hp).1).2.2.2) hd
  rw [hcount, ← scaledBoundingSieve_siftedSum P' b c U hP']
  refine (s.siftedSum_le_totalMass_div_truncatedSelbergSum_add_errSum
    (one_le_pow₀ hz1.le : 1 ≤ z ^ 4)).trans (add_le_add ?_ herr)
  change (U : ℝ) / _ ≤ _
  rw [div_eq_mul_inv, mul_comm (4 : ℝ) (U : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg U)

end PartitionParityEtaPowers
