/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import PartitionParityEtaPowers.Inputs.Sieve
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import PartitionParityEtaPowers.Exponents.SmallPrimeBlocks

/-! # The two-stage lower sieve used in the mean sieve -/

public section

open Filter Finset
open scoped BigOperators

namespace PartitionParityEtaPowers.Exponents

private def density (g : ℕ → ℝ) (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, g p

private def coprimePart (A : Finset ℕ) (s : ℕ) : Finset ℕ := A.filter (fun n ↦ n.Coprime s)

private theorem primeProduct_ne_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (P.prod id) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp ↦ (hP p hp).ne_zero)

private theorem primeFactors_prod_id (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (P.prod id).primeFactors = P := Nat.primeFactors_prod hP

private theorem primeProduct_squarefree (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (P.prod id) := by
  have h := Nat.squarefree_prod_primeFactors (P.prod id)
  rwa [primeFactors_prod_id P hP] at h

private theorem density_bounds {P : Finset ℕ} {g : ℕ → ℝ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) (hm : m ∣ P.prod id) :
    0 ≤ density g m ∧ density g m ≤ 1 := by
  have hs : m.primeFactors ⊆ P := by
    simpa only [primeFactors_prod_id P hP] using
      Nat.primeFactors_mono hm (primeProduct_ne_zero P hP)
  exact ⟨prod_nonneg (fun p hp ↦ (hg p (hs hp)).1),
    prod_le_one₀ (fun p hp ↦ (hg p (hs hp)).1) (fun p hp ↦ (hg p (hs hp)).2)⟩

private theorem coprime_primeProducts {P₀ P : Finset ℕ} (hdis : Disjoint P₀ P)
    (hP : ∀ p ∈ P, p.Prime) (hP₀ : ∀ p ∈ P₀, p.Prime) : (P.prod id).Coprime (P₀.prod id) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  rw [id_eq, (hP p hp).coprime_iff_not_dvd]
  intro hd
  have hf : p ∈ (P₀.prod id).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hP p hp, hd, primeProduct_ne_zero P₀ hP₀⟩
  rw [primeFactors_prod_id P₀ hP₀] at hf
  exact disjoint_left.mp hdis hf hp

private def natInt : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩

private theorem count_map_natInt (A : Finset ℕ) (q : ℤ → Prop) [DecidablePred q] :
    ((A.map natInt).filter q).card = (A.filter (fun n : ℕ ↦ q (n : ℤ))).card := by
  rw [filter_map, card_map]
  rfl

/-- Transfer the CRT hypothesis to the integer version of the small-prime theorem, with
remainder coefficient `C₀ * 2 ^ m.primeFactors.card` for the fixed medium modulus `m`.
Used in `eq:mean-small`. -/
private theorem stageOne {c C θ Z : ℝ} (A : Finset ℕ) (g : ℕ → ℝ) (P : Finset ℕ) (C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hP : ∀ p ∈ P, p.Prime ∧ 0 < g p ∧ g p < 1)
    (hsmall : ∀ (B : Finset ℤ) (N : ℝ) (f : ℕ → ℝ) (m : ℤ) (gₘ Eₘ : ℝ),
      let P₀ := (Nat.primesBelow ⌈Z ^ θ⌉₊).filter (fun p ↦ 5 ≤ p)
      let V₀ := ∏ p ∈ P₀, (1 - f p)
      0 ≤ N → 0 ≤ gₘ → 0 ≤ Eₘ → (∀ p ∈ P₀, 0 ≤ f p ∧ f p ≤ 2 / p) →
      m.natAbs.Coprime (P₀.prod id) →
      (∀ a ∈ (P₀.prod id).divisors,
        |((B.filter (fun d ↦ m * (a : ℤ) ∣ d)).card : ℝ) - N * gₘ * density f a| ≤
          Eₘ * 2 ^ a.primeFactors.card) →
      c / (Real.log Z) ^ 2 ≤ V₀ ∧
      |((B.filter (fun d ↦ m ∣ d ∧ d.natAbs.Coprime (P₀.prod id))).card : ℝ) - N * gₘ * V₀| ≤
        C * (N * gₘ * V₀ * Real.exp (-c / θ) + Eₘ * Z ^ (1 / 16 : ℝ) * Real.log Z)) :
    let P₀ := (Nat.primesBelow ⌈Z ^ θ⌉₊).filter (fun p ↦ 5 ≤ p)
    let V₀ := ∏ p ∈ P₀, (1 - g p)
    let A₀ := coprimePart A (P₀.prod id)
    Disjoint P₀ P → (∀ p ∈ P₀, 0 ≤ g p ∧ g p ≤ 2 / p) →
    (∀ n ∈ ((P₀.prod id) * (P.prod id)).divisors,
      |((A.filter (fun d ↦ n ∣ d)).card : ℝ) - A.card * density g n| ≤
        C₀ * 2 ^ n.primeFactors.card) →
    c / (Real.log Z) ^ 2 ≤ V₀ ∧
    ∀ m ∈ (P.prod id).divisors,
      |((A₀.filter (fun d ↦ m ∣ d)).card : ℝ) - A.card * V₀ * density g m| ≤
        (C * Real.exp (-c / θ)) * (A.card * V₀) * density g m +
          (C * C₀ * Z ^ (1 / 16 : ℝ) * Real.log Z) * 2 ^ m.primeFactors.card := by
  intro P₀ V₀ A₀ hdis hg₀ hcounts
  have hprime p (hp : p ∈ P) := (hP p hp).1
  have hprime₀ p (hp : p ∈ P₀) := (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
  have hne := primeProduct_ne_zero P hprime
  have hne₀ := primeProduct_ne_zero P₀ hprime₀
  have hcop := coprime_primeProducts hdis hprime hprime₀
  have step (m : ℕ) (hm : m ∈ (P.prod id).divisors) :
      c / (Real.log Z) ^ 2 ≤ V₀ ∧
      |((A₀.filter (fun d ↦ m ∣ d)).card : ℝ) - A.card * V₀ * density g m| ≤
        (C * Real.exp (-c / θ)) * (A.card * V₀) * density g m +
          (C * C₀ * Z ^ (1 / 16 : ℝ) * Real.log Z) * 2 ^ m.primeFactors.card := by
    have hm' := (Nat.mem_divisors.mp hm).1
    have hCm : m.Coprime (P₀.prod id) := hcop.of_dvd_left hm'
    have hmod (a : ℕ) (ha : a ∈ (P₀.prod id).divisors) :
        |(((A.map natInt).filter (fun d ↦ (m : ℤ) * (a : ℤ) ∣ d)).card : ℝ) -
          A.card * density g m * density g a| ≤
            (C₀ * 2 ^ m.primeFactors.card) * 2 ^ a.primeFactors.card := by
      have ha' := (Nat.mem_divisors.mp ha).1
      have hma : m * a ∈ ((P₀.prod id) * (P.prod id)).divisors :=
        Nat.mem_divisors.mpr
          ⟨by simpa only [mul_comm] using mul_dvd_mul hm' ha', mul_ne_zero hne₀ hne⟩
      have hmf := Nat.primeFactors_mono hm' hne
      have haf := Nat.primeFactors_mono ha' hne₀
      rw [primeFactors_prod_id P hprime] at hmf
      rw [primeFactors_prod_id P₀ hprime₀] at haf
      have hd : Disjoint m.primeFactors a.primeFactors := hdis.symm.mono hmf haf
      have hh := hcounts (m * a) hma
      unfold density at hh ⊢
      rw [(hCm.of_dvd_right ha').primeFactors_mul, prod_union hd, card_union_of_disjoint hd,
        pow_add] at hh
      rw [count_map_natInt]
      simp only [← Nat.cast_mul, Int.natCast_dvd_natCast]
      simpa only [mul_assoc] using hh
    have hb := hsmall (A.map natInt) A.card g (m : ℤ) (density g m) (C₀ * 2 ^ m.primeFactors.card)
      (by positivity)
      (density_bounds hprime (fun p hp ↦ ⟨(hP p hp).2.1.le, (hP p hp).2.2.le⟩) hm').1
      (by positivity) hg₀ (by simpa using hCm) hmod
    refine ⟨hb.1, ?_⟩
    have h := hb.2
    rw [count_map_natInt] at h
    simp only [Int.natCast_dvd_natCast, Int.natAbs_natCast] at h
    have heq : A.filter (fun d ↦ m ∣ d ∧ d.Coprime (P₀.prod id)) = A₀.filter (fun d ↦ m ∣ d) := by
      ext d
      simp [A₀, coprimePart, and_left_comm, and_comm]
    rw [heq] at h
    dsimp [V₀, P₀]
    convert h using 1 <;> ring
  have h1 : 1 ∈ (P.prod id).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hne⟩
  exact ⟨(step 1 h1).1, fun m hm ↦ (step m hm).2⟩

/-- The sum of squarefree densities is the Euler product with factors `1 + g p`.
Used in `lem:mean-sieve`. -/
private theorem density_sum_eq (P : Finset ℕ) (g : ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ m ∈ (P.prod id).divisors, density g m = ∏ p ∈ P, (1 + g p) := by
  rw [prod_one_add]
  symm
  refine sum_bij (fun s _ ↦ s.prod id) ?_ ?_ ?_ ?_
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hs),
      primeProduct_ne_zero P hP⟩
  · intro s hs t ht heq
    have he := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_id s (fun p hp ↦ hP p (mem_powerset.mp hs hp)),
      primeFactors_prod_id t (fun p hp ↦ hP p (mem_powerset.mp ht hp))] at he
  · intro m hm
    have hm' := (Nat.mem_divisors.mp hm).1
    have hsf : Squarefree m := (primeProduct_squarefree P hP).squarefree_of_dvd hm'
    refine ⟨m.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsf⟩
    simpa only [primeFactors_prod_id P hP] using
      Nat.primeFactors_mono hm' (primeProduct_ne_zero P hP)
  · intro s hs
    simp only [density, primeFactors_prod_id s (fun p hp ↦ hP p (mem_powerset.mp hs hp))]

private theorem density_sum_le (P : Finset ℕ) (g : ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (S : Finset ℕ) (hS : S ⊆ (P.prod id).divisors) :
    ∑ m ∈ S, density g m ≤ (∏ p ∈ P, (1 - g p))⁻¹ := by
  calc
    _ ≤ ∑ m ∈ (P.prod id).divisors, density g m := sum_le_sum_of_subset_of_nonneg hS
      (fun m hm _ ↦ (density_bounds hP (fun p hp ↦ ⟨(hg p hp).1, (hg p hp).2.le⟩)
        (Nat.mem_divisors.mp hm).1).1)
    _ = _ := density_sum_eq P g hP
    _ ≤ _ := by
      have hpos : 0 < ∏ p ∈ P, (1 - g p) := prod_pos (fun p hp ↦ sub_pos.mpr (hg p hp).2)
      rw [← one_div, le_div_iff₀ hpos, ← prod_mul_distrib]
      apply prod_le_one₀
      · exact fun p hp ↦ mul_nonneg (by linarith [(hg p hp).1]) (by linarith [(hg p hp).2])
      · intro p _
        nlinarith [sq_nonneg (g p)]

private theorem divisor_sum_upper (Q : ℝ) (hQ : 1 ≤ Q) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ Q) :
    ∑ n ∈ S, (2 : ℝ) ^ n.primeFactors.card ≤ Q * (1 + Real.log Q) := by
  have hsub : S ⊆ Icc 1 ⌊Q⌋₊ := fun n hn ↦ mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩
  have hsum : ∑ n ∈ Icc 1 ⌊Q⌋₊, n.divisors.card = ∑ n ∈ Icc 1 ⌊Q⌋₊, ⌊Q⌋₊ / n := by
    have heq : Ioc 0 ⌊Q⌋₊ = Icc 1 ⌊Q⌋₊ := by ext n; simp; omega
    simpa only [heq, ArithmeticFunction.sigma_zero_apply] using
      ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div ⌊Q⌋₊
  have hH : ∑ n ∈ Icc 1 ⌊Q⌋₊, (n : ℝ)⁻¹ ≤ 1 + Real.log Q := by
    have h := harmonic_floor_le_one_add_log Q hQ
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simpa using h
  calc
    _ ≤ ∑ n ∈ S, (n.divisors.card : ℝ) := by
      apply sum_le_sum
      intro n hn
      norm_cast
      rw [Nat.card_divisors (hS n hn).1.ne', ← prod_const]
      apply Finset.prod_le_prod
      intro p hp
      have hh : n.factorization p ≠ 0 := by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      omega
    _ ≤ ∑ n ∈ Icc 1 ⌊Q⌋₊, (n.divisors.card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ n ∈ Icc 1 ⌊Q⌋₊, ((⌊Q⌋₊ / n : ℕ) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ n ∈ Icc 1 ⌊Q⌋₊, Q * (n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n _
      exact (Nat.cast_div_le (α := ℝ)).trans (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ Q)) (by positivity))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hH (by linarith)

private theorem choose_small_cutoff {c τ ε : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ θ > (0 : ℝ), θ < τ ∧ Real.exp (-c / θ) ≤ ε * θ := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (-1)).bound hε
  obtain ⟨t, ht₁, ht₂⟩ := ((eventually_gt_atTop (1 / τ)).and h).exists
  have ht : 0 < t := (by positivity : 0 < 1 / τ).trans ht₁
  refine ⟨t⁻¹, inv_pos.mpr ht, ?_, ?_⟩
  · rw [← one_div, div_lt_iff₀ ht]
    linarith [(div_lt_iff₀ hτ).mp ht₁]
  · simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_neg_one,
      abs_of_pos ht, div_inv_eq_mul] using ht₂

/-- The exponent gap `1 / 12 - 1 / 16 = 1 / 48` absorbs the two logarithms in the
remainder sum and the two logarithms in the small-prime product bound. Used in `lem:mean-sieve`. -/
private theorem eventually_power_slack {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, Z ^ (1 / 16 : ℝ) * (Real.log Z) ^ (4 : ℕ) ≤ ε * Z ^ (1 / 12 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 1 / 48) (by norm_num)).bound hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with Z hZ h
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  have h4 : Real.log Z ^ (4 : ℝ) = Real.log Z ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (Real.log Z) 4
  have hh : Real.log Z ^ (4 : ℕ) ≤ ε * Z ^ (1 / 48 : ℝ) := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, h4, abs_of_nonneg (Real.rpow_nonneg hZ₀.le _)] using h)
  calc
    _ ≤ Z ^ (1 / 16 : ℝ) * (ε * Z ^ (1 / 48 : ℝ)) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hZ₀.le _)
    _ = ε * (Z ^ (1 / 16 : ℝ) * Z ^ (1 / 48 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hZ₀]; norm_num

/-- Sum the transferred remainders using the density and divisor moments.
Used in `lem:mean-sieve`. -/
private theorem stageTwoRemainder (A₀ P : Finset ℕ) (g : ℕ → ℝ) (T δ F Q : ℝ)
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (hQ : 1 ≤ Q)
    (hP : ∀ p ∈ P, p.Prime ∧ 0 < g p ∧ g p < 1)
    (hcounts : ∀ m ∈ (P.prod id).divisors,
      |((A₀.filter (fun d ↦ m ∣ d)).card : ℝ) - T * density g m| ≤
        δ * T * density g m + F * 2 ^ m.primeFactors.card) :
    let V := ∏ p ∈ P, (1 - g p)
    |(A₀.card : ℝ) - T| ≤ δ * T + F ∧
    ∑ m ∈ (P.prod id).divisors.filter (fun m : ℕ ↦ (m : ℝ) < Q),
      |((A₀.filter (fun d ↦ m ∣ d)).card : ℝ) - A₀.card * density g m| ≤
        (2 * δ * T) * V⁻¹ + (2 * F) * (Q * (1 + Real.log Q)) := by
  intro V
  have hprime p (hp : p ∈ P) := (hP p hp).1
  have hg p (hp : p ∈ P) : 0 ≤ g p ∧ g p < 1 := ⟨(hP p hp).2.1.le, (hP p hp).2.2⟩
  have h1 : |(A₀.card : ℝ) - T| ≤ δ * T + F := by
    have h := hcounts 1 (Nat.mem_divisors.mpr ⟨one_dvd _, primeProduct_ne_zero P hprime⟩)
    simpa [density] using h
  refine ⟨h1, ?_⟩
  let S := (P.prod id).divisors.filter (fun m : ℕ ↦ (m : ℝ) < Q)
  change ∑ m ∈ S, _ ≤ _
  have hsub : S ⊆ (P.prod id).divisors := filter_subset _ _
  calc
    _ ≤ ∑ m ∈ S, ((2 * δ * T) * density g m + (2 * F) * 2 ^ m.primeFactors.card) := by
      apply sum_le_sum
      intro m hm
      have hgm := density_bounds hprime (fun p hp ↦ ⟨(hg p hp).1, (hg p hp).2.le⟩)
        (Nat.mem_divisors.mp (hsub hm)).1
      have hgm' : density g m ≤ (2 : ℝ) ^ m.primeFactors.card :=
        hgm.2.trans (one_le_pow₀ (by norm_num) : 1 ≤ (2 : ℝ) ^ m.primeFactors.card)
      calc
        _ ≤ |((A₀.filter (fun d ↦ m ∣ d)).card : ℝ) - T * density g m| +
            |(A₀.card : ℝ) - T| * density g m := by
          have h := abs_add_le (((A₀.filter (fun d ↦ m ∣ d)).card : ℝ) - T * density g m)
            ((T - A₀.card) * density g m)
          rw [abs_mul, abs_sub_comm T (A₀.card : ℝ), abs_of_nonneg hgm.1] at h
          convert h using 1
          congr 1
          ring
        _ ≤ (δ * T * density g m + F * 2 ^ m.primeFactors.card) +
            (δ * T + F) * density g m := add_le_add (hcounts m (hsub hm))
              (mul_le_mul_of_nonneg_right h1 hgm.1)
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hgm' hF]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (density_sum_le P g hprime hg S hsub) (by positivity))
        (mul_le_mul_of_nonneg_left (divisor_sum_upper Q hQ S (fun m hm ↦
          ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primeProduct_ne_zero P hprime)
            (Nat.mem_divisors.mp (hsub hm)).1), (mem_filter.mp hm).2.le⟩)) (by positivity))

/-- Two-stage lower sieve for the generic counting step of `lem:mean-sieve`.
First remove all small primes `5 ≤ p < Z ^ θ`, then the supplied medium primes in `[Z ^ θ, z)`.
The combined squarefree counting hypothesis suffices with level `z ^ (9 / 8)` and sample size at
least `z ^ (9 / 8) * Z ^ (1 / 12)`. The choice of `θ` is uniform in the sample and the densities. -/
theorem twoStageLowerSieve (hSieve : Inputs.MatomakiHalfDimensionalLowerSieve)
    {K C₀ cV : ℝ} (hK : 2 ≤ K) (hC₀ : 0 < C₀) (hcV : 0 < cV) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (1 / 10), ∃ c > (0 : ℝ),
      ∀ᶠ Z : ℝ in atTop, ∀ (z : ℝ) (A P : Finset ℕ) (g : ℕ → ℝ),
        let y := Z ^ θ
        let P₀ := (Nat.primesBelow ⌈y⌉₊).filter (fun p ↦ 5 ≤ p)
        y < z → z ≤ Z → (∀ p ∈ P, y ≤ (p : ℝ) ∧ (p : ℝ) < z) →
        (∀ p ∈ P, p.Prime ∧ 0 < g p ∧ g p < 1) → Inputs.HasSieveDimension P g (1 / 2) K →
        (∀ p ∈ P₀, 0 ≤ g p ∧ g p ≤ 2 / p) → cV * Real.sqrt θ ≤ ∏ p ∈ P, (1 - g p) →
        z ^ (9 / 8 : ℝ) * Z ^ (1 / 12 : ℝ) ≤ (A.card : ℝ) →
        (∀ n ∈ ((P₀.prod id) * (P.prod id)).divisors,
          |((A.filter (fun d ↦ n ∣ d)).card : ℝ) - A.card * ∏ p ∈ n.primeFactors, g p| ≤
            C₀ * 2 ^ n.primeFactors.card) →
        c * (A.card : ℝ) / (Real.log Z) ^ 2 ≤
          (Inputs.siftedCard (A.filter (fun n ↦ n.Coprime (P₀.prod id))) P z : ℝ) := by
  obtain ⟨b, hb, C, hC, θ₀, hθ₀, hBlocks⟩ := smallPrimeBlocks
  obtain ⟨α, β, hα, hβ, z₀, hz₀, hLower⟩ := hSieve K hK
  let ε := min (1 / (4 * C)) (α * cV ^ 2 / (16 * β * C))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨θ, hθ, hθτ, hcut⟩ :=
    choose_small_cutoff (τ := min θ₀ (1 / 10)) hb (lt_min hθ₀ (by norm_num)) hε
  have hθ₁₀ : θ < 1 / 10 := hθτ.trans_le (min_le_right _ _)
  let L := cV * Real.sqrt θ
  let δ := C * Real.exp (-b / θ)
  let D := C * C₀ + 1
  let η := min (1 / (4 * D)) (α * L / (48 * β * D))
  have hL : 0 < L := by dsimp [L]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hθ_le : θ ≤ 1 := by linarith only [hθ₁₀]
  have hδ₄ : δ ≤ 1 / 4 := calc
    δ ≤ C * (ε * θ) := mul_le_mul_of_nonneg_left hcut hC.le
    _ ≤ C * ((1 / (4 * C)) * 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul (min_le_left _ _) hθ_le hθ.le (by positivity)) hC.le
    _ = _ := by field_simp
  have hδrel : 2 * β * δ ≤ α * L ^ 2 / 8 := calc
    _ ≤ (2 * β * C) * (ε * θ) := by
      have hh := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2 * β * C by positivity)
      dsimp [δ]
      linarith only [hh]
    _ ≤ (2 * β * C) * ((α * cV ^ 2 / (16 * β * C)) * θ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hθ.le)
        (by positivity)
    _ = _ := by
      dsimp [L]
      rw [mul_pow, Real.sq_sqrt hθ.le]
      field_simp
      ring
  have hBlocks' := hBlocks θ hθ (hθτ.trans_le (min_le_left _ _))
  have hylarge := (tendsto_rpow_atTop hθ).eventually_ge_atTop z₀
  refine ⟨θ, ⟨hθ, hθ₁₀⟩, α * b * L / 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), hBlocks', hylarge,
    eventually_power_slack (mul_pos hη hb)] with Z hZ hsmall hy₀ hslack
  intro z A P g y P₀ hyz hzZ hRange hP hDim hg₀ hV hN hcounts
  let V₀ := ∏ p ∈ P₀, (1 - g p)
  let V := ∏ p ∈ P, (1 - g p)
  let Q := z ^ (9 / 8 : ℝ)
  let A₀ := coprimePart A (P₀.prod id)
  let T := (A.card : ℝ) * V₀
  let F := D * Z ^ (1 / 16 : ℝ) * Real.log Z
  have hZ₁ : 1 < Z := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hZ
  have hlogZ : 1 ≤ Real.log Z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hZ
  have hlogZ₀ : 0 < Real.log Z := by linarith
  have hz₂ : 2 ≤ z := hz₀.trans (hy₀.trans hyz.le)
  have hz₁ : 1 ≤ z := (by norm_num : (1 : ℝ) ≤ 2).trans hz₂
  have hQ : 1 ≤ Q := Real.one_le_rpow hz₁ (by norm_num)
  have hV' : 0 < V := hL.trans_le hV
  have hdis : Disjoint P₀ P := by
    refine disjoint_left.mpr (fun p hp₀ hp ↦ ?_)
    have hlt := (Nat.mem_primesBelow.mp (mem_filter.mp hp₀).1).1
    rw [Nat.lt_ceil] at hlt
    exact hlt.not_ge (hRange p hp).1
  obtain ⟨hV₀, hStage₀⟩ := stageOne A g P C₀ hC₀.le hP hsmall hdis hg₀ hcounts
  have hV₀' : b / (Real.log Z) ^ 2 ≤ V₀ := hV₀
  have hT : 0 ≤ T :=
    mul_nonneg (by positivity) ((by positivity : 0 ≤ b / (Real.log Z) ^ 2).trans hV₀')
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hF₁ : 1 ≤ F := by
    calc
      1 = (1 : ℝ) * 1 * 1 := by norm_num
      _ ≤ F := mul_le_mul (mul_le_mul (by dsimp [D]; linarith only [mul_pos hC hC₀])
        (Real.one_le_rpow hZ₁.le (by norm_num)) zero_le_one hD.le) hlogZ zero_le_one (by positivity)
  have hStage (m : ℕ) (hm : m ∈ (P.prod id).divisors) :
      |((A₀.filter (fun d ↦ m ∣ d)).card : ℝ) - T * density g m| ≤
        δ * T * density g m + F * 2 ^ m.primeFactors.card := by
    have hF' : C * C₀ * Z ^ (1 / 16 : ℝ) * Real.log Z ≤ F := by
      have hh : C * C₀ ≤ D := le_add_of_nonneg_right zero_le_one
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) hlogZ₀.le
    exact (hStage₀ m hm).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hF' (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m.primeFactors.card)))
  have hT_scaled : b * A.card ≤ T * (Real.log Z) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hlogZ₀)).mp hV₀')
      (show (0 : ℝ) ≤ A.card by positivity)
    dsimp [T]
    linarith only [h]
  have hBudget : Z ^ (1 / 16 : ℝ) * Q * (Real.log Z) ^ 2 ≤ η * T := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hlogZ₀)).mp
    calc
      _ = Q * (Z ^ (1 / 16 : ℝ) * (Real.log Z) ^ (4 : ℕ)) := by ring
      _ ≤ Q * ((η * b) * Z ^ (1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hslack (by linarith)
      _ = η * (b * (Q * Z ^ (1 / 12 : ℝ))) := by ring
      _ ≤ η * (b * A.card) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN hb.le) hη.le
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hT_scaled hη.le
        linarith only [hh]
  have hF_small : F ≤ T / 4 := calc
    F ≤ D * (Z ^ (1 / 16 : ℝ) * Q * (Real.log Z) ^ 2) := by
      have hlogSq : Real.log Z ≤ (Real.log Z) ^ 2 := by
        simpa only [pow_two] using le_mul_of_one_le_left hlogZ₀.le hlogZ
      have hh : Real.log Z ≤ Q * (Real.log Z) ^ 2 :=
        hlogSq.trans (le_mul_of_one_le_left (sq_nonneg _) hQ)
      have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ D * Z ^ (1 / 16 : ℝ) by positivity)
      dsimp [F]
      linarith only [he]
    _ ≤ D * (η * T) := mul_le_mul_of_nonneg_left hBudget hD.le
    _ ≤ D * ((1 / (4 * D)) * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hT) hD.le
    _ = _ := by field_simp
  obtain ⟨hX, hR⟩ := stageTwoRemainder A₀ P g T δ F Q hT hδ hF hQ hP hStage
  have hX_lower : T / 2 ≤ (A₀.card : ℝ) := by
    linarith only [(abs_le.mp hX).1, hF_small, mul_le_mul_of_nonneg_right hδ₄ hT]
  have hX_pos : 1 < (A₀.card : ℝ) := by linarith only [hF₁, hF_small, hX_lower]
  have hcutP : P.filter (fun p : ℕ ↦ (p : ℝ) < z) = P :=
    filter_true_of_mem (fun p hp ↦ (hRange p hp).2)
  have hcutV : P.filter (fun p : ℕ ↦ (2 : ℝ) ≤ p ∧ (p : ℝ) < z) = P :=
    filter_true_of_mem (fun p hp ↦ ⟨(hz₀.trans hy₀).trans (hRange p hp).1, (hRange p hp).2⟩)
  have hS := hLower A₀ P g A₀.card z hX_pos (hy₀.trans hyz.le) hP hDim
  change α * (A₀.card : ℝ) * Inputs.sieveLocalProduct P g 2 z -
    β * Inputs.sieveRemainderSum A₀ P g A₀.card Q z ≤ (Inputs.siftedCard A₀ P z : ℝ) at hS
  rw [Inputs.sieveLocalProduct, hcutV, Inputs.sieveRemainderSum, Inputs.sievePrimeProduct,
    hcutP] at hS
  have hlogQ : 1 + Real.log Q ≤ 3 * Real.log Z := by
    dsimp [Q]
    rw [Real.log_rpow (zero_lt_one.trans_le hz₁)]
    linarith only [Real.log_le_log (zero_lt_one.trans_le hz₁) hzZ, hlogZ]
  have hRrel : β * ((2 * δ * T) * V⁻¹) ≤ α * T * V / 8 := calc
    _ = (2 * β * δ) * (T * V⁻¹) := by ring
    _ ≤ (α * L ^ 2 / 8) * (T * V⁻¹) := mul_le_mul_of_nonneg_right hδrel (by positivity)
    _ ≤ (α * V ^ 2 / 8) * (T * V⁻¹) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hV 2) hα.le)
          (by norm_num)) (by positivity)
    _ = _ := by field_simp [hV'.ne']
  have hRabs : β * ((2 * F) * (Q * (1 + Real.log Q))) ≤ α * T * V / 8 := calc
    _ ≤ β * ((2 * F) * (Q * (3 * Real.log Z))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlogQ (zero_le_one.trans hQ)) (by positivity)) hβ.le
    _ = (6 * β * D) * (Z ^ (1 / 16 : ℝ) * Q * (Real.log Z) ^ 2) := by dsimp [F]; ring
    _ ≤ (6 * β * D) * (η * T) := mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ ≤ (6 * β * D) * ((α * L / (48 * β * D)) * T) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hT)
        (by positivity)
    _ = α * T * L / 8 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (mul_nonneg hα.le hT))
      (by norm_num)
  have hS' : α * T * V / 4 ≤ (Inputs.siftedCard A₀ P z : ℝ) := by
    have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_lower hα.le) hV'.le
    have herr := mul_le_mul_of_nonneg_left hR hβ.le
    change α * (A₀.card : ℝ) * V - β * (∑ m ∈ (P.prod id).divisors.filter (fun m : ℕ ↦ (m : ℝ) < Q),
      |((A₀.filter (fun d ↦ m ∣ d)).card : ℝ) - A₀.card * density g m|) ≤ _ at hS
    linarith only [hS, hmain, herr, hRrel, hRabs]
  calc
    _ = (α * L / 4) * (A.card * (b / (Real.log Z) ^ 2)) := by ring
    _ ≤ (α * L / 4) * T :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV₀' (by positivity)) (by positivity)
    _ ≤ α * T * V / 4 := by
      have hh := mul_le_mul_of_nonneg_left hV (show 0 ≤ α * T / 4 by positivity)
      linarith only [hh]
    _ ≤ _ := hS'

end PartitionParityEtaPowers.Exponents
