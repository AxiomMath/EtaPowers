/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Init
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.RingNF

/-! # A mean-square estimate over odd squarefree numerators -/

public section

namespace PartitionParityEtaPowers.Exponents

/-- The Jacobi symbol in the denominator variable, extended by zero at even integers.
Used in `eq:mean-dimension`. -/
private def squareclassChar (h n : ℕ) : ℝ :=
  if Odd n then (jacobiSym h n : ℝ) else 0

private lemma abs_squareclassChar_le_one (h n : ℕ) : |squareclassChar h n| ≤ 1 := by
  unfold squareclassChar
  split_ifs with hn
  · rcases jacobiSym.trichotomy h n with h | h | h <;> simp [h]
  · simp

private lemma squareclassChar_mod (h n : ℕ) :
    squareclassChar h (n % (4 * h)) = squareclassChar h n := by
  have hodd : Odd (n % (4 * h)) ↔ Odd n := by
    simp only [Nat.odd_iff, Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * h from ⟨2 * h, by omega⟩)]
  by_cases hn : Odd n
  · simpa [squareclassChar, hodd, hn] using
      congrArg (fun x : ℤ ↦ (x : ℝ)) (jacobiSym.mod_right' h hn).symm
  · simp [squareclassChar, hodd, hn]

private lemma squareclassChar_mul_right (h : ℕ) {u : ℕ} (hu : Odd u) (n : ℕ) :
    squareclassChar h (u * n) = squareclassChar h u * squareclassChar h n := by
  by_cases hn : Odd n
  · have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    simp [squareclassChar, hu, hn, hu.mul hn, jacobiSym.mul_right' _ hu0 hn0]
  · simp [squareclassChar, Nat.odd_mul, hn]

private lemma squareclassChar_mul_left (h k n : ℕ) :
    squareclassChar (h * k) n = squareclassChar h n * squareclassChar k n := by
  by_cases hn : Odd n <;> simp [squareclassChar, hn, jacobiSym.mul_left]

private lemma jacobiSym_nat_congr {u v k : ℕ} (huv : u ≡ v [MOD k]) :
    jacobiSym (u : ℤ) k = jacobiSym (v : ℤ) k := by
  rw [jacobiSym.mod_left (u : ℤ), jacobiSym.mod_left (v : ℤ),
    ← Int.natCast_mod, ← Int.natCast_mod, show u % k = v % k from huv]

/-- Prescribe a nonsquare at one prime divisor and the residue one at the other factors.
Used in `eq:mean-dimension`. -/
private lemma exists_squareclass_flip_of_prime {h k p : ℕ} (hh : Odd h) (hk : Odd k)
    (sh : Squarefree h) (hp : p.Prime) (hph : p ∣ h) (hpk : ¬p ∣ k) :
    ∃ u : ℕ, Odd u ∧ Nat.Coprime (4 * (h * k)) u ∧ squareclassChar (h * k) u = -1 := by
  obtain ⟨l, rfl⟩ := hph
  have hl : l ≠ 0 := by rintro rfl; simp at hh
  have hcp := Nat.coprime_of_squarefree_mul sh
  have hp2 : p ≠ 2 := hh.ne_two_of_dvd_nat (dvd_mul_right p l)
  have hc2 : p.Coprime 2 := (hp.odd_of_ne_two hp2).coprime_two_right
  have hc4 : p.Coprime 4 := hc2.mul_right hc2
  have hco : p.Coprime (4 * l * k) :=
    (hc4.mul_right hcp).mul_right (hp.coprime_iff_not_dvd.mpr hpk)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by
    rwa [ZMod.ringChar_zmod_n])
  obtain ⟨u, hur, hu1⟩ := Nat.chineseRemainder hco r.val 1
  have hucast : (u : ZMod p) = r :=
    ((ZMod.natCast_eq_natCast_iff u r.val p).mpr hur).trans (ZMod.natCast_zmod_val r)
  have hjp : jacobiSym (u : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p, legendreSym, Int.cast_natCast, hucast]
    exact hr
  have hcp' : u.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hz : (u : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff u p).mpr hd
    rw [← hucast, hz, quadraticChar_zero] at hr
    exact (by decide : (0 : ℤ) ≠ -1) hr
  have hu4 : u % 4 = 1 := hu1.of_dvd ⟨l * k, by ac_rfl⟩
  have hu : Odd u := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hu4)
  have hjl : jacobiSym (u : ℤ) l = 1 :=
    (jacobiSym_nat_congr (hu1.of_dvd ⟨4 * k, by ac_rfl⟩)).trans (jacobiSym.one_left l)
  have hjk : jacobiSym (u : ℤ) k = 1 :=
    (jacobiSym_nat_congr (hu1.of_dvd (dvd_mul_left k (4 * l)))).trans (jacobiSym.one_left k)
  refine ⟨u, hu, ?_, ?_⟩
  · have hcl : u.Coprime (4 * l * k) := Nat.coprime_of_mul_modEq_one 1 (by simpa using hu1)
    have heq : 4 * (p * l * k) = p * (4 * l * k) := by ac_rfl
    rw [heq]
    exact (hcp'.mul_right hcl).symm
  · rw [squareclassChar_mul_left]
    simp only [squareclassChar, hu, ite_true]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hh hu4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hk hu4,
      jacobiSym.mul_right' _ hp.ne_zero hl, hjp, hjl, hjk]
    norm_num

private lemma exists_squareclass_flip {h k : ℕ} (hh : Odd h) (hk : Odd k)
    (sh : Squarefree h) (sk : Squarefree k) (hne : h ≠ k) :
    ∃ u : ℕ, Odd u ∧ Nat.Coprime (4 * (h * k)) u ∧ squareclassChar (h * k) u = -1 := by
  have hdiff : ∃ p, (p ∈ h.primeFactors ∧ p ∉ k.primeFactors) ∨
      (p ∈ k.primeFactors ∧ p ∉ h.primeFactors) := by
    by_contra! hc
    apply hne
    have heq : h.primeFactors = k.primeFactors := Finset.ext fun p ↦ ⟨(hc p).1, (hc p).2⟩
    rw [← Nat.prod_primeFactors_of_squarefree sh, heq, Nat.prod_primeFactors_of_squarefree sk]
  have hpndvd {x p : ℕ} (hx : Odd x) (hp : p.Prime) (hnm : p ∉ x.primeFactors) : ¬p ∣ x :=
    fun hd ↦ hnm (hp.mem_primeFactors hd (by rintro rfl; simp at hx))
  obtain ⟨p, ⟨hp, hnp⟩ | ⟨hp, hnp⟩⟩ := hdiff
  · exact exists_squareclass_flip_of_prime hh hk sh (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) (hpndvd hk (Nat.prime_of_mem_primeFactors hp) hnp)
  · simpa only [mul_comm k h] using
      exists_squareclass_flip_of_prime hk hh sk (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) (hpndvd hh (Nat.prime_of_mem_primeFactors hp) hnp)

/-- A coprime multiplier permutes the complete period and negates each summand.
Used in `eq:mean-dimension`. -/
private lemma sum_range_eq_zero_of_flip {f : ℕ → ℝ} {d u : ℕ} (hd : 0 < d)
    (hperiod : ∀ n, f (n % d) = f n) (hcop : Nat.Coprime d u)
    (hflip : ∀ n, f (u * n) = -f n) : ∑ n ∈ Finset.range d, f n = 0 := by
  let g (n : ℕ) := (u * n) % d
  have hmaps : Set.MapsTo g (Finset.range d : Set ℕ) (Finset.range d : Set ℕ) :=
    fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd)
  have hinj : Set.InjOn g (Finset.range d : Set ℕ) := by
    intro n hn m hm hnm
    have heq : n ≡ m [MOD d] := Nat.ModEq.cancel_left_of_coprime hcop hnm
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hn),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hm)] using heq
  have heq : (∑ n ∈ Finset.range d, -f n) = ∑ n ∈ Finset.range d, f n :=
    Finset.sum_nbij g hmaps hinj (Finset.surjOn_of_injOn_of_card_le g hmaps hinj le_rfl)
      (fun n _ ↦ by simp [g, hperiod, hflip])
  rw [Finset.sum_neg_distrib] at heq
  exact eq_zero_of_neg_eq heq

/-- After discarding full periods, only a remainder of length less than `d` contributes.
Used in `eq:mean-dimension`. -/
private lemma abs_sum_range_le_of_period {f : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    (hmod : ∀ n, f (n % d) = f n) (hzero : ∑ n ∈ Finset.range d, f n = 0)
    (hbound : ∀ n, |f n| ≤ 1) (K : ℕ) : |∑ n ∈ Finset.range K, f n| ≤ d := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases hK : K < d
    · calc
        _ ≤ ∑ n ∈ Finset.range K, |f n| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _n ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hbound n
        _ = (K : ℝ) := by simp
        _ ≤ d := by exact_mod_cast hK.le
    · have hdK := Nat.le_of_not_gt hK
      rw [← Finset.sum_range_add_sum_Ico f hdK, hzero, zero_add, Finset.sum_Ico_eq_sum_range]
      have hshift (n : ℕ) : f (d + n) = f n := by
        rw [← hmod (d + n), Nat.add_mod_left, hmod]
      simpa only [hshift] using ih (K - d) (by omega)

private lemma squareclass_offDiagonal {h k : ℕ} (hh : Odd h) (hk : Odd k)
    (sh : Squarefree h) (sk : Squarefree k) (hne : h ≠ k) (K : ℕ) :
    |∑ n ∈ Finset.Icc 1 K, squareclassChar h n * squareclassChar k n| ≤ (4 * (h * k) : ℕ) := by
  obtain ⟨u, hu, hc, hflip⟩ := exists_squareclass_flip hh hk sh sk hne
  have hd : 0 < 4 * (h * k) := by
    have hh0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at hh)
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    exact Nat.mul_pos (by decide) (Nat.mul_pos hh0 hk0)
  have hzero := sum_range_eq_zero_of_flip hd (squareclassChar_mod (h * k)) hc (fun n ↦ by
    rw [squareclassChar_mul_right _ hu, hflip, neg_one_mul])
  have hsum := abs_sum_range_le_of_period hd (squareclassChar_mod (h * k)) hzero
    (abs_squareclassChar_le_one (h * k)) (K + 1)
  have hIco : Finset.Ico 1 K.succ = Finset.Icc 1 K := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K), hIco,
    show squareclassChar (h * k) 0 = 0 by simp [squareclassChar], zero_add] at hsum
  simpa only [squareclassChar_mul_left] using hsum

/-- A mean-square estimate over odd squarefree numerators (`lem:mean-sieve`). -/
@[blueprint "lem_squareclass_gram"]
theorem squareclassGram (Z N : ℝ) (hZ : 1 ≤ Z) (hN : 1 ≤ N) (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, a n ≠ 0 → 0 < n ∧ Odd n ∧ (n : ℝ) ≤ N) :
    (∑ h ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun h ↦ Odd h ∧ Squarefree h),
      |∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter Odd, a n * (jacobiSym h n : ℝ)| ^ 2) ≤
      (N + 16 * Z ^ 3) * ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, a n ^ 2 := by
  let H := (Finset.Icc 1 ⌊Z⌋₊).filter (fun h ↦ Odd h ∧ Squarefree h)
  let T := Finset.Icc 1 ⌊N⌋₊
  let G (h k : ℕ) := ∑ n ∈ T, squareclassChar h n * squareclassChar k n
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hcard : (H.card : ℝ) ≤ Z := by
    calc
      _ ≤ ((Finset.Icc 1 ⌊Z⌋₊).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le ..)
      _ = (⌊Z⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Z := Nat.floor_le hZ0
  have hclass (h : ℕ) (hh : h ∈ H) : Odd h ∧ Squarefree h ∧ (h : ℝ) ≤ Z := by
    obtain ⟨hm, ho, hs⟩ := Finset.mem_filter.mp hh
    exact ⟨ho, hs, (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le hZ0)⟩
  have hdiag (h : ℕ) : G h h ≤ N := by
    calc
      _ ≤ ∑ _n ∈ T, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦
        abs_le_one_iff_mul_self_le_one.mp (abs_squareclassChar_le_one h n)
      _ = (⌊N⌋₊ : ℝ) := by simp [T, Nat.card_Icc]
      _ ≤ N := Nat.floor_le hN0
  have hoff (h k : ℕ) (hh : h ∈ H) (hk : k ∈ H) (hne : h ≠ k) : |G h k| ≤ 16 * Z ^ 2 := by
    obtain ⟨hho, hhs, hhz⟩ := hclass h hh
    obtain ⟨hko, hks, hkz⟩ := hclass k hk
    calc
      _ ≤ ((4 * (h * k) : ℕ) : ℝ) := squareclass_offDiagonal hho hko hhs hks hne _
      _ ≤ 4 * Z ^ 2 := by
        simp only [Nat.cast_mul, Nat.cast_ofNat, pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hhz hkz (Nat.cast_nonneg k) hZ0) (by norm_num)
      _ ≤ 16 * Z ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg Z)
  -- Expand the quadratic form and separate its diagonal from the character correlations.
  have hform (b : ℕ → ℝ) :
      (∑ n ∈ T, (∑ h ∈ H, b h * squareclassChar h n) ^ 2) ≤
        (N + 16 * Z ^ 3) * ∑ h ∈ H, b h ^ 2 := by
    have hterm (h k : ℕ) (hh : h ∈ H) (hk : k ∈ H) :
        b h * b k * G h k ≤ (if k = h then N * b h ^ 2 else 0) +
          (16 * Z ^ 2) * (|b h| * |b k|) := by
      by_cases heq : k = h
      · subst k
        simp only [ite_true]
        calc
          _ ≤ N * b h ^ 2 := by
            rw [← pow_two, mul_comm N]
            exact mul_le_mul_of_nonneg_left (hdiag h) (sq_nonneg (b h))
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · calc
          _ ≤ |b h * b k * G h k| := le_abs_self _
          _ = (|b h| * |b k|) * |G h k| := by simp only [abs_mul]
          _ ≤ (|b h| * |b k|) * (16 * Z ^ 2) :=
            mul_le_mul_of_nonneg_left (hoff h k hh hk (Ne.symm heq)) (by positivity)
          _ = _ := by simp [heq, mul_comm]
    have habs : (∑ h ∈ H, |b h|) ^ 2 ≤ Z * ∑ h ∈ H, b h ^ 2 := by
      calc
        _ ≤ (H.card : ℝ) * ∑ h ∈ H, b h ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq H (fun _ ↦ (1 : ℝ)) (fun h ↦ |b h|)
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun h _ ↦ sq_nonneg (b h))
    have hdiagSum : (∑ h ∈ H, ∑ k ∈ H, if k = h then N * b h ^ 2 else 0) =
        N * ∑ h ∈ H, b h ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h hh ↦ by simp [hh]
    calc
      _ = ∑ n ∈ T, ∑ h ∈ H, ∑ k ∈ H, b h * b k * (squareclassChar h n * squareclassChar k n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ h ∈ H, ∑ k ∈ H, b h * b k * G h k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [G, Finset.mul_sum]
      _ ≤ ∑ h ∈ H, ∑ k ∈ H, ((if k = h then N * b h ^ 2 else 0) +
          (16 * Z ^ 2) * (|b h| * |b k|)) :=
        Finset.sum_le_sum fun h hh ↦ Finset.sum_le_sum fun k hk ↦ hterm h k hh hk
      _ = N * (∑ h ∈ H, b h ^ 2) + (16 * Z ^ 2) * (∑ h ∈ H, |b h|) ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [hdiagSum]
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        congr 1
        exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_comm |b h| |b k|]
      _ ≤ N * (∑ h ∈ H, b h ^ 2) + (16 * Z ^ 2) * (Z * ∑ h ∈ H, b h ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left habs (by positivity))
      _ = _ := by ring
  -- Apply the quadratic-form estimate to the vector of character sums and use duality.
  let b (h : ℕ) := ∑ n ∈ T, a n * squareclassChar h n
  have hb (h : ℕ) : (∑ n ∈ T.filter Odd, a n * (jacobiSym h n : ℝ)) = b h := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hzero : a n = 0
    · simp [hzero]
    · simp [squareclassChar, (ha n hzero).2.1]
  let L := ∑ h ∈ H, b h ^ 2
  let A := ∑ n ∈ T, a n ^ 2
  have heval : (∑ n ∈ T, a n * ∑ h ∈ H, b h * squareclassChar h n) = L := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [pow_two, show b h * b h = b h * ∑ n ∈ T, a n * squareclassChar h n from rfl,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq T a (fun n ↦ ∑ h ∈ H, b h * squareclassChar h n)
  rw [heval] at hCS
  have hA : 0 ≤ A := Finset.sum_nonneg fun n _ ↦ sq_nonneg (a n)
  have hL : 0 ≤ L := Finset.sum_nonneg fun h _ ↦ sq_nonneg (b h)
  change (∑ h ∈ H, |∑ n ∈ T.filter Odd, a n * (jacobiSym h n : ℝ)| ^ 2) ≤ _
  simp only [hb, sq_abs]
  change L ≤ (N + 16 * Z ^ 3) * A
  rcases hL.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · refine le_of_mul_le_mul_right ?_ hpos
    calc
      L * L = L ^ 2 := (pow_two L).symm
      _ ≤ A * ((N + 16 * Z ^ 3) * L) := hCS.trans (mul_le_mul_of_nonneg_left (hform b) hA)
      _ = _ := by ring

end PartitionParityEtaPowers.Exponents
