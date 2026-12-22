/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PartitionParityEtaPowers.Exponents.SquareclassGram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # Simultaneous cancellation outside few square classes -/

public section

open Filter

namespace PartitionParityEtaPowers.Exponents

/-- The positive odd squarefree numerators up to the height limit. Used in `eq:mean-dimension`. -/
private noncomputable def middleClasses (Z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Z⌋₊).filter fun h ↦ Odd h ∧ Squarefree h

/-- The character sum on a finite set of primes. Used in `eq:mean-dimension`. -/
private noncomputable def middleSum (s : Finset ℕ) (σ : ℤ) (h : ℕ) : ℝ :=
  ∑ p ∈ s, (jacobiSym (σ * h) p : ℝ) * (Real.log p / p)

private lemma abs_jacobi_real_le_one (a : ℤ) (p : ℕ) : |(jacobiSym a p : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy a p with he | he | he <;> simp [he]

private lemma middleWeight_le {T Z : ℝ} {p : ℕ} (hT : 1 ≤ T)
    (hpT : T ≤ (p : ℝ)) (hpZ : (p : ℝ) ≤ Z) :
    0 ≤ Real.log p / p ∧ Real.log p / p ≤ Real.log Z / T := by
  have hp : 0 < (p : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < T) hpT
  have hZ : 0 ≤ Real.log Z := Real.log_nonneg (hT.trans (hpT.trans hpZ))
  refine ⟨div_nonneg (Real.log_nonneg (hT.trans hpT)) hp.le, ?_⟩
  calc
    _ ≤ Real.log Z / p := div_le_div_of_nonneg_right (Real.log_le_log hp hpZ) hp.le
    _ ≤ _ := div_le_div_of_nonneg_left hZ (by positivity) hpT

/-- Unique factorization bounds each product fiber of ordered prime tuples by `k!`.
Used in `eq:mean-dimension`. -/
private lemma primeTupleFiber_card {k : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    ((Fintype.piFinset (fun _ : Fin k ↦ s)).filter
      (fun f ↦ ∏ i, f i = n)).card ≤ k.factorial := by
  classical
  let u := (Fintype.piFinset (fun _ : Fin k ↦ s)).filter (fun f ↦ ∏ i, f i = n)
  change u.card ≤ _
  by_cases hu : u.Nonempty
  · have hp (f : Fin k → ℕ) (hf : f ∈ u) : (List.ofFn f).Perm n.primeFactorsList := by
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hf
      exact Nat.primeFactorsList_unique (List.prod_ofFn.trans hn)
        (List.forall_mem_ofFn_iff.mpr fun i ↦ hs _ (Fintype.mem_piFinset.mp hm i))
    obtain ⟨f, hf⟩ := hu
    have hlen : n.primeFactorsList.length = k := (hp f hf).length_eq.symm.trans List.length_ofFn
    calc
      u.card ≤ n.primeFactorsList.permutations.toFinset.card :=
        Finset.card_le_card_of_injOn List.ofFn
          (fun f hf ↦ List.mem_toFinset.mpr (List.mem_permutations.mpr (hp f hf)))
          List.ofFn_injective.injOn
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = k.factorial := by rw [List.length_permutations, hlen]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hu]

private lemma jacobi_tupleProd {k : ℕ} (a : ℤ) (f : Fin k → ℕ) (hf : ∀ i, f i ≠ 0) :
    (jacobiSym a (∏ i, f i) : ℝ) = ∏ i, (jacobiSym a (f i) : ℝ) := by
  rw [← List.prod_ofFn, jacobiSym.list_prod_right (List.forall_mem_ofFn_iff.mpr hf)]
  rw [List.map_ofFn, List.prod_ofFn, Int.cast_prod]
  rfl

/-- The high moment on a dyadic block. The Gram bound applies to every odd product, so tuples
with repeated primes can be included in the same coefficient estimate.
Used in `eq:mean-dimension`. -/
private lemma middleMoment {Z T : ℝ} (hZ : 1 ≤ Z) (hT : 3 ≤ T) (k : ℕ)
    (hTk : Z ^ 3 ≤ T ^ k) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) < 2 * T ∧ (p : ℝ) ≤ Z)
    (σ : ℤ) :
    (∑ h ∈ middleClasses Z, middleSum s σ h ^ (k * 2)) ≤
      (17 * (2 : ℝ) ^ (k * 2) * (k.factorial : ℝ) ^ 2) * (Real.log Z) ^ (k * 2) := by
  classical
  let L := Real.log Z
  let N := (2 * T) ^ k
  let U := Fintype.piFinset (fun _ : Fin k ↦ s)
  let g (f : Fin k → ℕ) := ∏ i, f i
  let V := Finset.Icc 1 ⌊N⌋₊
  let F (n : ℕ) := U.filter (fun f ↦ g f = n)
  let v (f : Fin k → ℕ) := (jacobiSym σ (g f) : ℝ) * ∏ i, Real.log (f i) / f i
  let a (n : ℕ) := ∑ f ∈ F n, v f
  have hL : 0 ≤ L := Real.log_nonneg hZ
  have hN : 1 ≤ N := one_le_pow₀ (by linarith)
  have hN' : Z ^ 3 ≤ N := hTk.trans (by dsimp [N]; gcongr; linarith)
  have hprime (f : Fin k → ℕ) (hf : f ∈ U) (i : Fin k) := hs _ (Fintype.mem_piFinset.mp hf i)
  have hsupport (f : Fin k → ℕ) (hf : f ∈ U) : 0 < g f ∧ Odd (g f) ∧ (g f : ℝ) ≤ N := by
    refine ⟨Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hprime f hf i).1.ne_zero),
      ?_, ?_⟩
    · dsimp [g]
      rw [← List.prod_ofFn]
      apply List.prod_induction Odd (fun _ _ h₁ h₂ ↦ h₁.mul h₂) (by decide)
      refine List.forall_mem_ofFn_iff.mpr fun i ↦ (hprime f hf i).1.odd_of_ne_two ?_
      intro he
      have h := (hprime f hf i).2.1
      rw [he] at h
      norm_num at h
      linarith
    · simp only [g, Nat.cast_prod, N]
      calc
        (∏ i : Fin k, (f i : ℝ)) ≤ ∏ _i : Fin k, (2 * T) :=
          Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ (hprime f hf i).2.2.1.le)
        _ = _ := by simp
  have hmap (f : Fin k → ℕ) (hf : f ∈ U) : g f ∈ V.filter Odd := by
    obtain ⟨hp, ho, hn⟩ := hsupport f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp, Nat.le_floor hn⟩, ho⟩
  have ha (n : ℕ) (hne : a n ≠ 0) : 0 < n ∧ Odd n ∧ (n : ℝ) ≤ N := by
    have hn : (F n).Nonempty := by
      by_contra! h
      exact hne (by simp [a, h])
    obtain ⟨f, hf⟩ := hn
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hf
    simpa only [he] using hsupport f hm
  have hexpand (h : ℕ) : (∑ n ∈ V.filter Odd, a n * (jacobiSym h n : ℝ)) = middleSum s σ h ^ k := by
    calc
      _ = ∑ n ∈ V.filter Odd, ∑ f ∈ F n, v f * (jacobiSym h (g f) : ℝ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show a n = ∑ f ∈ F n, v f from rfl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
      _ = ∑ f ∈ U, v f * (jacobiSym h (g f) : ℝ) := Finset.sum_fiberwise_of_maps_to hmap _
      _ = ∑ f ∈ U, ∏ i : Fin k, (jacobiSym (σ * h) (f i) : ℝ) * (Real.log (f i) / f i) := by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hne (i : Fin k) : f i ≠ 0 := (hprime f hf i).1.ne_zero
        rw [show (∏ i : Fin k, (jacobiSym (σ * h) (f i) : ℝ) * (Real.log (f i) / f i)) =
          (∏ i : Fin k, (jacobiSym (σ * h) (f i) : ℝ)) * (∏ i : Fin k, Real.log (f i) / f i)
          from Finset.prod_mul_distrib]
        rw [← jacobi_tupleProd _ _ hne, ← show g f = ∏ i, f i from rfl, jacobiSym.mul_left,
          Int.cast_mul]
        dsimp only [v]
        ring
      _ = ∏ _i : Fin k, middleSum s σ h :=
        Finset.sum_prod_piFinset s (fun (_ : Fin k) p ↦
          (jacobiSym (σ * h) p : ℝ) * (Real.log p / p))
      _ = _ := by simp
  have hv (f : Fin k → ℕ) (hf : f ∈ U) : |v f| ≤ (L / T) ^ k := by
    have hweight (i : Fin k) := middleWeight_le (by linarith : 1 ≤ T)
      (hprime f hf i).2.1 (hprime f hf i).2.2.2
    have hprod : 0 ≤ ∏ i : Fin k, Real.log (f i) / f i := Finset.prod_nonneg fun i _ ↦ (hweight i).1
    rw [show v f = _ from rfl, abs_mul, abs_of_nonneg hprod]
    calc
      _ ≤ 1 * (∏ i : Fin k, Real.log (f i) / f i) :=
        mul_le_mul_of_nonneg_right (abs_jacobi_real_le_one σ (g f)) hprod
      _ ≤ ∏ _i : Fin k, L / T := by
        rw [one_mul]
        exact Finset.prod_le_prod₀ (fun i _ ↦ (hweight i).1) (fun i _ ↦ (hweight i).2)
      _ = _ := by simp only [Finset.prod_const, Finset.card_fin]
  have hac (n : ℕ) : |a n| ≤ (k.factorial : ℝ) * (L / T) ^ k := calc
    _ ≤ ∑ f ∈ F n, |v f| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _f ∈ F n, (L / T) ^ k := Finset.sum_le_sum fun f hf ↦ hv f (Finset.mem_filter.mp hf).1
    _ = ((F n).card : ℝ) * (L / T) ^ k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (primeTupleFiber_card (fun p hp ↦ (hs p hp).1) n)) (by positivity)
  have hacsq : (∑ n ∈ V, a n ^ 2) ≤ N * ((k.factorial : ℝ) * (L / T) ^ k) ^ 2 := calc
    _ = ∑ n ∈ V, |a n| ^ 2 := by simp
    _ ≤ ∑ _n ∈ V, ((k.factorial : ℝ) * (L / T) ^ k) ^ 2 :=
      Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hac n) _
    _ = (⌊N⌋₊ : ℝ) * ((k.factorial : ℝ) * (L / T) ^ k) ^ 2 := by simp [V, Nat.card_Icc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg _)
  have hgram := squareclassGram Z N hZ hN a ha
  change (∑ h ∈ middleClasses Z, |∑ n ∈ V.filter Odd, a n * (jacobiSym h n : ℝ)| ^ 2) ≤
    (N + 16 * Z ^ 3) * ∑ n ∈ V, a n ^ 2 at hgram
  simp only [hexpand, sq_abs, ← pow_mul] at hgram
  calc
    _ ≤ (N + 16 * Z ^ 3) * ∑ n ∈ V, a n ^ 2 := hgram
    _ ≤ (17 * N) * (N * ((k.factorial : ℝ) * (L / T) ^ k) ^ 2) := by
      exact mul_le_mul (by linarith) hacsq (Finset.sum_nonneg fun n _ ↦ sq_nonneg _) (by positivity)
    _ = _ := by
      dsimp only [N, L]
      rw [mul_pow (2 : ℝ) T, div_pow, pow_mul (2 : ℝ), pow_mul (Real.log Z)]
      field_simp

/-- The exceptional numerators for one fixed prime set and one sign.
Used in `eq:mean-dimension`. -/
private noncomputable def middleExceptional (Z : ℝ) (s : Finset ℕ) (σ : ℤ) : Finset ℕ :=
  (middleClasses Z).filter fun h ↦ 1 / (Real.log Z) ^ 2 < |middleSum s σ h|

/-- A large sum makes a definite contribution to the high moment. Used in `eq:mean-dimension`. -/
private lemma middleExceptional_card {Z T : ℝ} (hZ : 1 < Z) (hT : 3 ≤ T) (k : ℕ)
    (hTk : Z ^ 3 ≤ T ^ k) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) < 2 * T ∧ (p : ℝ) ≤ Z)
    (σ : ℤ) :
    ((middleExceptional Z s σ).card : ℝ) ≤
      (17 * (2 : ℝ) ^ (k * 2) * (k.factorial : ℝ) ^ 2) * (Real.log Z) ^ (k * 6) := by
  let L := Real.log Z
  let D := 17 * (2 : ℝ) ^ (k * 2) * (k.factorial : ℝ) ^ 2
  let E := middleExceptional Z s σ
  have hL : 0 < L := Real.log_pos hZ
  have hpow (h : ℕ) : |middleSum s σ h| ^ (k * 2) = middleSum s σ h ^ (k * 2) := by
    rw [Nat.mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
  have hcount : (E.card : ℝ) * (1 / L ^ 2) ^ (k * 2) ≤ D * L ^ (k * 2) := calc
    _ = ∑ _h ∈ E, (1 / L ^ 2) ^ (k * 2) := by simp
    _ ≤ ∑ h ∈ E, middleSum s σ h ^ (k * 2) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      rw [← hpow h]
      exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hh).2.le _
    _ ≤ ∑ h ∈ middleClasses Z, middleSum s σ h ^ (k * 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun h _ _ ↦
        by rw [pow_mul]; positivity)
    _ ≤ _ := middleMoment hZ.le hT k hTk s hs σ
  rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm 2 (k * 2), ← mul_div_assoc, mul_one] at hcount
  calc
    (E.card : ℝ) ≤ (D * L ^ (k * 2)) * L ^ (k * 2 * 2) :=
      (div_le_iff₀ (by positivity)).mp hcount
    _ = D * L ^ (k * 6) := by rw [mul_assoc, ← pow_add]; congr 2; omega

/-- Primes of the half-open interval `[a,b)`, additionally restricted to lie below `Z`.
Used in `eq:mean-dimension`. -/
private noncomputable def middlePrimes (Z a b : ℝ) : Finset ℕ :=
  (Nat.primesBelow ⌈Z⌉₊).filter fun p ↦ a ≤ (p : ℝ) ∧ (p : ℝ) < b

private lemma mem_middlePrimes {Z a b : ℝ} {p : ℕ} :
    p ∈ middlePrimes Z a b ↔ p.Prime ∧ (p : ℝ) < Z ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b := by
  simp only [middlePrimes, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

private lemma middlePrimes_empty {Z a b : ℝ} (h : b ≤ a) : middlePrimes Z a b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨_, _, ha, hb⟩ := mem_middlePrimes.mp hp
  exact (hb.trans_le h).not_ge ha

private lemma middleSum_interval_add {Z a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (σ : ℤ) (h : ℕ) :
    middleSum (middlePrimes Z a b) σ h + middleSum (middlePrimes Z b c) σ h =
      middleSum (middlePrimes Z a c) σ h := by
  simp only [middleSum, middlePrimes, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases ha : a ≤ (p : ℝ)
  · by_cases hb : (p : ℝ) < b
    · simp [ha, hb, hb.trans_le hbc, hb.not_ge]
    · simp [ha, hb, le_of_not_gt hb]
  · have hb : ¬ b ≤ (p : ℝ) := fun hp ↦ ha (hab.trans hp)
    simp [ha, hb]

/-- A short interval contains at most its length plus one integers. Used in `eq:mean-dimension`. -/
private lemma middlePrimes_card {Z a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((middlePrimes Z a b).card : ℝ) ≤ b - a + 1 := by
  have hsub : middlePrimes Z a b ⊆ Finset.Ico ⌈a⌉₊ ⌈b⌉₊ := by
    intro p hp
    obtain ⟨_, _, hpa, hpb⟩ := mem_middlePrimes.mp hp
    exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hpa, Nat.lt_ceil.mpr hpb⟩
  calc
    _ ≤ ((Finset.Ico ⌈a⌉₊ ⌈b⌉₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌈b⌉₊ : ℝ) - (⌈a⌉₊ : ℝ) := by rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono hab)]
    _ ≤ _ := by linarith [Nat.le_ceil a, Nat.ceil_lt_add_one (ha.trans hab)]

private lemma middleSum_short {Z T a b : ℝ} (hZ : 1 ≤ Z) (hT : 1 ≤ T)
    (hTa : T ≤ a) (hab : a ≤ b) (σ : ℤ) (h : ℕ) :
    |middleSum (middlePrimes Z a b) σ h| ≤ (b - a + 1) * (Real.log Z / T) := calc
  _ ≤ ∑ p ∈ middlePrimes Z a b, |(jacobiSym (σ * h) p : ℝ) * (Real.log p / p)| :=
    Finset.abs_sum_le_sum_abs ..
  _ ≤ ∑ _p ∈ middlePrimes Z a b, Real.log Z / T := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨_, hpZ, hap, _⟩ := mem_middlePrimes.mp hp
    obtain ⟨h₁, h₂⟩ := middleWeight_le hT (hTa.trans hap) hpZ.le
    rw [abs_mul, abs_of_nonneg h₁]
    calc
      _ ≤ 1 * (Real.log p / p) := mul_le_mul_of_nonneg_right (abs_jacobi_real_le_one _ _) h₁
      _ ≤ _ := by simpa only [one_mul] using h₂
  _ = ((middlePrimes Z a b).card : ℝ) * (Real.log Z / T) := by simp
  _ ≤ _ := mul_le_mul_of_nonneg_right (middlePrimes_card (by linarith) hab)
    (div_nonneg (Real.log_nonneg hZ) (by linarith))

/-- The mesh endpoints of a dyadic block starting at `T`. Used in `eq:mean-dimension`. -/
private noncomputable def middleMesh (T : ℝ) (M i : ℕ) : ℝ := T + i * (T / M)

private lemma middleMesh_le {T : ℝ} (hT : 0 ≤ T) {M i : ℕ} (hM : 0 < M) (hi : i ≤ M) :
    T ≤ middleMesh T M i ∧ middleMesh T M i ≤ 2 * T := by
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hi' : (i : ℝ) ≤ M := Nat.cast_le.mpr hi
  have he : (M : ℝ) * (T / M) = T := mul_div_cancel₀ _ hM'.ne'
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hh := mul_le_mul_of_nonneg_right hi' (show 0 ≤ T / (M : ℝ) by positivity)
    dsimp [middleMesh]
    linarith

/-- Each prefix of a block differs from a tested mesh prefix by at most one partial cell.
Used in `eq:mean-dimension`. -/
private lemma middleSum_mesh_prefix {Z T x : ℝ} {M : ℕ} (hZ : 1 ≤ Z) (hL : 1 ≤ Real.log Z)
    (hT : (Real.log Z) ^ 5 ≤ T) (hM : (Real.log Z) ^ 5 ≤ (M : ℝ)) (hx : x ≤ 2 * T)
    (σ : ℤ) (h : ℕ)
    (hgood : ∀ i ≤ M, |middleSum (middlePrimes Z T (middleMesh T M i)) σ h| ≤
      1 / (Real.log Z) ^ 2) :
    |middleSum (middlePrimes Z T x) σ h| ≤ 3 / (Real.log Z) ^ 2 := by
  let L := Real.log Z
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L ^ 5 := one_le_pow₀ hL
  have hT₁ : 1 ≤ T := hL₁.trans hT
  have hM₀ : 0 < (M : ℝ) := zero_lt_one.trans_le (hL₁.trans hM)
  by_cases hTx : T ≤ x
  · let δ := T / (M : ℝ)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have he : (M : ℝ) * δ = T := mul_div_cancel₀ _ hM₀.ne'
    let y := (x - T) / δ
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hTx) hδ.le
    have hyM : y ≤ M := (div_le_iff₀ hδ).mpr (by linarith)
    let i := ⌊y⌋₊
    have hi : i ≤ M := Nat.floor_le_of_le hyM
    have hix : middleMesh T M i ≤ x := by
      have h := (le_div_iff₀ hδ).mp (Nat.floor_le hy)
      change T + i * δ ≤ x
      linarith
    have hdx : x - middleMesh T M i ≤ δ := by
      have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one y)
      change x - (T + i * δ) ≤ δ
      linarith
    have hTi := (middleMesh_le (zero_le_one.trans hT₁) (Nat.cast_pos.mp hM₀) hi).1
    have hrem := middleSum_short hZ hT₁ hTi hix σ h
    have hrem' : |middleSum (middlePrimes Z (middleMesh T M i) x) σ h| ≤ 2 / L ^ 4 := calc
      _ ≤ (δ + 1) * (L / T) := hrem.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = L / M + L / T := by dsimp [δ]; field_simp
      _ ≤ L / L ^ 5 + L / L ^ 5 :=
        add_le_add (div_le_div_of_nonneg_left hL₀.le (by positivity) hM)
          (div_le_div_of_nonneg_left hL₀.le (by positivity) hT)
      _ = 2 / L ^ 4 := by field_simp; ring
    rw [← middleSum_interval_add hTi hix σ h]
    calc
      _ ≤ _ + _ := abs_add_le ..
      _ ≤ 1 / L ^ 2 + 2 / L ^ 4 := add_le_add (hgood i hi) hrem'
      _ ≤ 3 / L ^ 2 := by
        have hl : 2 / L ^ 4 ≤ 2 / L ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hL (by decide))
        have hh := add_le_add_left hl (1 / L ^ 2)
        rw [← add_div] at hh
        norm_num at hh ⊢
        simpa only [add_comm] using hh
  · simp only [middlePrimes_empty (le_of_not_ge hTx), middleSum, Finset.sum_empty, abs_zero]
    positivity

/-- A prefix is the sum of its restrictions to consecutive dyadic blocks.
Used in `eq:mean-dimension`. -/
private lemma middleSum_dyadic {Z T x : ℝ} (hT : 0 ≤ T)
    (J : ℕ) (σ : ℤ) (h : ℕ) :
    middleSum (middlePrimes Z T (min x (T * 2 ^ J))) σ h =
      ∑ j ∈ Finset.range J,
        middleSum (middlePrimes Z (T * 2 ^ j) (min x (2 * (T * 2 ^ j)))) σ h := by
  induction J with
  | zero => simp [middlePrimes_empty (min_le_right _ _), middleSum]
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]
    have he : T * (2 ^ J * 2) = 2 * (T * 2 ^ J) := by ring
    rw [he]
    have hle : T * 2 ^ J ≤ 2 * (T * 2 ^ J) := by
      have hh : 0 ≤ T * (2 : ℝ) ^ J := by positivity
      linarith
    by_cases hj : x ≤ T * 2 ^ J
    · rw [min_eq_left hj, min_eq_left (hj.trans hle), middlePrimes_empty hj]
      simp [middleSum]
    · have hj' := le_of_not_ge hj
      rw [min_eq_right hj']
      exact (middleSum_interval_add (le_mul_of_one_le_right hT (one_le_pow₀ (by norm_num)))
        (le_min hj' hle) σ h).symm

/-- Simultaneous cancellation outside few square classes (`lem:mean-sieve`). -/
@[blueprint "lem_middle_character_exceptions"]
theorem middleCharacterExceptions (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C > (0 : ℝ), ∃ A : ℕ, ∀ᶠ Z : ℝ in atTop, ∃ E : Finset ℕ,
      (∀ h ∈ E, 0 < h ∧ (h : ℝ) ≤ Z ∧ Odd h ∧ Squarefree h) ∧
      (E.card : ℝ) ≤ C * (Real.log Z) ^ A ∧
      ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Z → Odd h → Squarefree h → h ∉ E →
        ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ w w' : ℝ, Z ^ θ ≤ w → w ≤ w' → w' ≤ Z →
          |∑ p ∈ (Nat.primesBelow ⌈w'⌉₊).filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
            (jacobiSym (σ * h) p : ℝ) * Real.log p / p| ≤ 1 := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / θ)
  have hk' : (3 : ℝ) ≤ θ * (k : ℝ) := by
    have := (div_lt_iff₀ hθ).mp hk
    linarith [mul_comm θ (k : ℝ)]
  let D := 17 * (2 : ℝ) ^ (k * 2) * (k.factorial : ℝ) ^ 2
  let b := (Real.log 2)⁻¹ + 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨6 * b * D, by dsimp [D]; positivity, k * 6 + 6, ?_⟩
  have hlogs : ∀ᶠ Z : ℝ in atTop, 6 * b + 3 ≤ Real.log Z :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) hθ).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlogs, hgrowth] with Z hZ hLbig hgrowthZ
  let L := Real.log Z
  let T₀ := Z ^ θ
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL5 : L ^ 5 ≤ T₀ := by
    change ‖L ^ (5 : ℝ)‖ ≤ 1 * ‖T₀‖ at hgrowthZ
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, one_mul, abs_of_nonneg (pow_nonneg hLp.le _),
      abs_of_nonneg (show 0 ≤ T₀ by dsimp [T₀]; positivity)] using hgrowthZ
  have hT₀ : 3 ≤ T₀ := calc
    3 ≤ L := by dsimp [L]; linarith
    _ ≤ L ^ 5 := by simpa only [pow_one] using (pow_le_pow_right₀ hL (by decide : 1 ≤ 5))
    _ ≤ _ := hL5
  have hZ' : 1 < Z := by
    have hTZ : T₀ ≤ Z := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ hθ'.le
    linarith
  let J := ⌈L / Real.log 2⌉₊ + 1
  let M := ⌈L ^ 5⌉₊
  let T (j : ℕ) := T₀ * (2 : ℝ) ^ j
  have hT₀T (j : ℕ) : T₀ ≤ T j := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  have hTk (j : ℕ) : Z ^ 3 ≤ (T j) ^ k := calc
    _ = Z ^ (3 : ℝ) := (Real.rpow_natCast Z 3).symm
    _ ≤ Z ^ (θ * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hZ hk'
    _ = T₀ ^ k := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (by linarith) (hT₀T j) _
  have hJ : (J : ℝ) ≤ b * L := calc
    _ ≤ L / Real.log 2 + 2 := by
      dsimp [J]
      push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ L / Real.log 2 by positivity)]
    _ ≤ L / Real.log 2 + 2 * L := by linarith
    _ = _ := by dsimp [b]; ring
  have hZJ : Z ≤ T J := by
    have hJbig : L / Real.log 2 < (J : ℝ) := by
      dsimp [J]
      push_cast
      linarith [Nat.le_ceil (L / Real.log 2)]
    exact (Real.lt_pow_of_log_lt (by norm_num) ((div_lt_iff₀ hlog2).mp hJbig)).le.trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have hM : L ^ 5 ≤ (M : ℝ) := Nat.le_ceil _
  have hM₀ : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < L ^ 5) hM)
  have hMcard : (M : ℝ) + 1 ≤ 3 * L ^ 5 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ 5 by positivity)
    linarith [one_le_pow₀ hL (n := 5)]
  let signs : Finset ℤ := {1, -1}
  let I := signs ×ˢ (Finset.range J ×ˢ Finset.range (M + 1))
  let G (u : ℤ × ℕ × ℕ) :=
    middleExceptional Z (middlePrimes Z (T u.2.1) (middleMesh (T u.2.1) M u.2.2)) u.1
  let E := I.biUnion G
  have hG (u : ℤ × ℕ × ℕ) (hu : u ∈ I) : ((G u).card : ℝ) ≤ D * L ^ (k * 6) := by
    have hi : u.2.2 ≤ M := Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2)
    have hTu : 3 ≤ T u.2.1 := hT₀.trans (hT₀T _)
    have hmesh := middleMesh_le (by linarith : 0 ≤ T u.2.1) hM₀ hi
    apply middleExceptional_card hZ' hTu k (hTk _)
    intro p hp
    obtain ⟨hp', hZp, hp₁, hp₂⟩ := mem_middlePrimes.mp hp
    exact ⟨hp', hp₁, hp₂.trans_le hmesh.2, hZp.le⟩
  have hI : (I.card : ℝ) ≤ 6 * b * L ^ 6 := calc
    _ = (signs.card : ℝ) * ((J : ℝ) * ((M : ℝ) + 1)) := by
      simp [I, Finset.card_product]
    _ ≤ 2 * ((b * L) * (3 * L ^ 5)) := by
      have hs : (signs.card : ℝ) ≤ 2 := Nat.cast_le.mpr Finset.card_le_two
      gcongr
    _ = _ := by ring
  refine ⟨E, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨hh', ho, hsq⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
    obtain ⟨hh₀, hhz⟩ := Finset.mem_Icc.mp hh'
    exact ⟨hh₀, (Nat.le_floor_iff (by linarith)).mp hhz, ho, hsq⟩
  · calc
      (E.card : ℝ) ≤ ∑ u ∈ I, ((G u).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := I) (t := G))
      _ ≤ ∑ _u ∈ I, D * L ^ (k * 6) := Finset.sum_le_sum hG
      _ = (I.card : ℝ) * (D * L ^ (k * 6)) := by simp
      _ ≤ (6 * b * L ^ 6) * (D * L ^ (k * 6)) := by gcongr
      _ = (6 * b * D) * L ^ (k * 6 + 6) := by rw [pow_add]; ring
  · intro h hh₀ hhZ hodd hsq hnot σ hσ w w' hw hww' hw'Z
    have hclass : h ∈ middleClasses Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh₀, Nat.le_floor hhZ⟩, hodd, hsq⟩
    have hs : σ ∈ signs := by simpa [signs] using hσ
    have hgood (j : ℕ) (hj : j < J) (i : ℕ) (hi : i ≤ M) :
        |middleSum (middlePrimes Z (T j) (middleMesh (T j) M i)) σ h| ≤ 1 / L ^ 2 := by
      by_contra! hh
      apply hnot
      refine Finset.mem_biUnion.mpr ⟨(σ, j, i), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hs, Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩⟩
      · exact Finset.mem_filter.mpr ⟨hclass, hh⟩
    have hprefix (x : ℝ) (hxZ : x ≤ Z) :
        |middleSum (middlePrimes Z T₀ x) σ h| ≤ (J : ℝ) * (3 / L ^ 2) := by
      have hh := middleSum_dyadic (Z := Z) (x := x) (by positivity : 0 ≤ T₀) J σ h
      rw [min_eq_left (hxZ.trans hZJ)] at hh
      rw [hh]
      calc
        _ ≤ ∑ j ∈ Finset.range J,
            |middleSum (middlePrimes Z (T j) (min x (2 * T j))) σ h| :=
          Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _j ∈ Finset.range J, 3 / L ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact middleSum_mesh_prefix hZ hL (hL5.trans (hT₀T j)) hM (min_le_right _ _) σ h
            (hgood j (Finset.mem_range.mp hj))
        _ = _ := by simp
    have hhalf : (J : ℝ) * (3 / L ^ 2) ≤ 1 / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      have hbL : 6 * b ≤ L := by dsimp [L]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hbL hLp.le]
    have hset : ((Nat.primesBelow ⌈w'⌉₊).filter fun p : ℕ ↦ w ≤ (p : ℝ)) =
        middlePrimes Z w w' := by
      ext p
      simp only [mem_middlePrimes, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
      exact ⟨fun ⟨⟨hpw', hp⟩, hpw⟩ ↦ ⟨hp, hpw'.trans_le hw'Z, hpw, hpw'⟩,
        fun ⟨hp, _, hpw, hpw'⟩ ↦ ⟨⟨hpw', hp⟩, hpw⟩⟩
    rw [hset]
    simp_rw [mul_div_assoc]
    change |middleSum (middlePrimes Z w w') σ h| ≤ 1
    have he := middleSum_interval_add (Z := Z) hw hww' σ h
    rw [show middleSum (middlePrimes Z w w') σ h =
      middleSum (middlePrimes Z T₀ w') σ h - middleSum (middlePrimes Z T₀ w) σ h by
      linarith only [he]]
    exact (abs_sub ..).trans (by
      linarith [(hprefix w' hw'Z).trans hhalf, (hprefix w (hww'.trans hw'Z)).trans hhalf])

end PartitionParityEtaPowers.Exponents
