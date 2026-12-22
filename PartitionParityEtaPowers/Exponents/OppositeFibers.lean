/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Basic
import PartitionParityEtaPowers.Rows.TwoRoots

/-! # Multiplicity of factorizations on the opposite square-shift list -/

public section

namespace PartitionParityEtaPowers.Exponents

/-- Every rough divisor is the product of a sublist of the large prime factors.
Used in `eq:grid-odd`. -/
private theorem roughDivisorCover {K θ Z : ℝ} {m : ℕ} (hθ : 0 < θ) (hZ : 2 ≤ Z)
    (hm : m ≠ 0) (hmZ : (m : ℝ) ≤ Z ^ K) :
    ∃ D : Finset ℕ, (D.card : ℝ) ≤ (2 : ℝ) ^ (K / θ) ∧
      ∀ d : ℕ, d ≠ 0 → d ∣ m → (∀ p : ℕ, p.Prime → p ∣ d → Z ^ θ ≤ (p : ℝ)) →
        d ∈ D := by
  let large := fun p : ℕ => decide (Z ^ θ ≤ (p : ℝ))
  let L := m.primeFactorsList.filter large
  let D := (L.sublists.map List.prod).toFinset
  have hprod : L.prod ≤ m := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
    rw [← Nat.prod_primeFactorsList hm]
    exact (List.filter_sublist (p := large) (l := m.primeFactorsList)).prod_dvd_prod
  have hpow : Z ^ (θ * (L.length : ℝ)) ≤ Z ^ K := calc
    _ = (Z ^ θ) ^ L.length := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    _ ≤ (L.prod : ℝ) := by
      have hconst : (L.map fun _ => Z ^ θ).prod = (Z ^ θ) ^ L.length := by
        rw [List.prod_eq_pow_length _ (Z ^ θ) (by simp), List.length_map]
      rw [← hconst, Nat.cast_list_prod]
      exact List.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
        (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
    _ ≤ (m : ℝ) := by exact_mod_cast hprod
    _ ≤ Z ^ K := hmZ
  have hlen : (L.length : ℝ) ≤ K / θ := by
    have h := (Real.rpow_le_rpow_left_iff (by linarith : 1 < Z)).mp hpow
    exact (le_div_iff₀ hθ).mpr (by simpa only [mul_comm] using h)
  have hD : D.card ≤ 2 ^ L.length := by
    simpa only [D, List.length_map, List.length_sublists] using
      (List.toFinset_card_le (l := L.sublists.map List.prod))
  refine ⟨D, ?_, ?_⟩
  · calc
      (D.card : ℝ) ≤ (2 : ℝ) ^ L.length := by exact_mod_cast hD
      _ = (2 : ℝ) ^ (L.length : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (K / θ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlen
  · intro d hd hdm hrough
    have hsub := (Nat.primeFactorsList_sublist_of_dvd hdm hm).filter large
    have hall : d.primeFactorsList.filter large = d.primeFactorsList := by
      apply List.filter_eq_self.mpr
      intro p hp
      exact decide_eq_true (hrough p (Nat.prime_of_mem_primeFactorsList hp)
        (Nat.dvd_of_mem_primeFactorsList hp))
    rw [hall] at hsub
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨d.primeFactorsList, List.mem_sublists.mpr hsub, Nat.prod_primeFactorsList hd⟩)

/-- Cover the residues of the odd roots using the common square-root bound. For moduli
below eight the entire range has at most four elements. Used in `eq:grid-odd`. -/
private theorem opposite_residue_cover {B : ℕ} (hB : ∃ k : ℕ, B = 2 ^ k) (c : ℕ) :
    ∃ R : Finset ℕ, R.card ≤ 4 ∧
      ∀ v l : ℕ, Odd v → v ^ 2 + c = B * l → v % B ∈ R := by
  obtain ⟨k, rfl⟩ := hB
  have hmem (v : ℕ) : v % 2 ^ k ∈ Finset.range (2 ^ k) :=
    Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  by_cases hk : 3 ≤ k
  · refine ⟨_, Rows.card_odd_square_roots_le k hk (-(c : ℤ)), ?_⟩
    intro v l hv he
    have htwo : 2 ∣ (2 : ℕ) ^ k := dvd_pow_self 2 (by omega)
    have hodd : Odd (v % 2 ^ k) := by
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ htwo]
      exact Nat.odd_iff.mp hv
    have hzero : v ^ 2 + c ≡ 0 [MOD 2 ^ k] := Nat.modEq_zero_iff_dvd.mpr ⟨l, he⟩
    have hmod := ((Nat.mod_modEq v (2 ^ k)).pow 2).add_right c
    have hdiv := Nat.modEq_zero_iff_dvd.mp (hmod.trans hzero)
    refine Finset.mem_filter.mpr ⟨hmem v, hodd, ?_⟩
    rw [sub_neg_eq_add]
    exact_mod_cast hdiv
  · refine ⟨Finset.range (2 ^ k), ?_, fun v _ _ _ => hmem v⟩
    rw [Finset.card_range]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2)

/-- Within one divisor fiber a square root is identified by its residue and quotient, and the
linear equation then identifies the corresponding length. Used in `eq:grid-odd`. -/
private theorem oppositeFiber_ncard {B c N : ℕ} (hB : 0 < B) (hpow : ∃ k : ℕ, B = 2 ^ k)
    (d : ℕ) (s : Set (ℕ × ℕ × ℕ))
    (hs : ∀ q ∈ s, q.1 = d ∧ Odd q.2.1 ∧ q.2.1 ^ 2 + c = B * q.2.2 ∧ q.2.1 / B < N) :
    s.ncard ≤ 4 * N := by
  obtain ⟨R, hR, hroot⟩ := opposite_residue_cover hpow c
  let U := R ×ˢ Finset.range N
  have hcard : s.ncard ≤ U.card := by
    rw [← Set.ncard_coe_finset U]
    refine Set.ncard_le_ncard_of_injOn (fun q => (q.2.1 % B, q.2.1 / B)) ?_ ?_
      U.finite_toSet
    · intro q hq
      obtain ⟨_, ho, he, hl⟩ := hs q hq
      exact Finset.mem_product.mpr ⟨hroot _ _ ho he, Finset.mem_range.mpr hl⟩
    · intro q hq p hp heq
      have hmod : q.2.1 % B = p.2.1 % B := congrArg Prod.fst heq
      have hdiv : q.2.1 / B = p.2.1 / B := congrArg Prod.snd heq
      have hv : q.2.1 = p.2.1 := by
        rw [← Nat.mod_add_div q.2.1 B, ← Nat.mod_add_div p.2.1 B, hmod, hdiv]
      have hlen : q.2.2 = p.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hB
        rw [← (hs q hq).2.2.1, ← (hs p hp).2.2.1, hv]
      exact Prod.ext ((hs q hq).1.trans (hs p hp).1.symm) (Prod.ext hv hlen)
  exact hcard.trans (by simpa [U, Finset.card_product] using Nat.mul_le_mul_right N hR)

/-- Multiplicity of factorizations on the opposite square-shift list (`lem:grid`). -/
@[blueprint "lem_opposite_fibers"]
theorem oppositeFibers (K θ : ℝ) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ C > (0 : ℝ), ∀ (Z P : ℝ) (B n : ℕ), 2 ≤ Z → 1 ≤ B → (B : ℝ) ≤ P →
      (∃ k : ℕ, B = 2 ^ k) → 0 < n → (24 * (n : ℝ) - 1) ≤ Z ^ K →
      (({q : ℕ × ℕ × ℕ | 0 < q.1 ∧ 0 < q.2.1 ∧ Odd q.2.1 ∧
        P ≤ (q.2.2 : ℝ) ∧ (q.2.2 : ℝ) ≤ 2 * P ∧ q.2.1 ^ 2 < B * q.2.2 ∧
        24 * n - 1 = q.1 * (B * q.2.2 - q.2.1 ^ 2) ∧
        ∀ p : ℕ, p.Prime → p ∣ q.1 → Z ^ θ ≤ (p : ℝ)}).ncard : ℝ) ≤ C * Real.sqrt (P / B) := by
  have hC : 1 ≤ (2 : ℝ) ^ (K / θ) := Real.one_le_rpow (by norm_num) (div_pos hK hθ).le
  refine ⟨12 * (2 : ℝ) ^ (K / θ), by linarith, ?_⟩
  intro Z P B n hZ hB hBP hpow hn hnZ
  have hB₀ : 0 < B := hB
  have hBℝ : 0 < (B : ℝ) := by exact_mod_cast hB₀
  have hP : 0 < P := hBℝ.trans_le hBP
  let m : ℕ := 24 * n - 1
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hmZ : (m : ℝ) ≤ Z ^ K := by
    have h : 1 ≤ 24 * n := by omega
    simpa only [m, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hnZ
  obtain ⟨D, hD, hrough⟩ := roughDivisorCover hθ hZ hm hmZ
  let S : Set (ℕ × ℕ × ℕ) := {q | 0 < q.1 ∧ 0 < q.2.1 ∧ Odd q.2.1 ∧
    P ≤ (q.2.2 : ℝ) ∧ (q.2.2 : ℝ) ≤ 2 * P ∧ q.2.1 ^ 2 < B * q.2.2 ∧
    m = q.1 * (B * q.2.2 - q.2.1 ^ 2) ∧
    ∀ p : ℕ, p.Prime → p ∣ q.1 → Z ^ θ ≤ (p : ℝ)}
  let F (d : ℕ) := {q ∈ S | q.1 = d}
  have hcover : S = ⋃ d ∈ D, F d := by
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · intro hq
      have hq' := hq
      obtain ⟨hd, _, _, _, _, _, he, hr⟩ := hq'
      exact ⟨q.1, hrough _ hd.ne' ⟨_, he⟩ hr, hq, rfl⟩
    · rintro ⟨d, _, hq, _⟩
      exact hq
  let T := Real.sqrt (P / B)
  have hT : 1 ≤ T := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((le_div_iff₀ hBℝ).mpr (by simpa using hBP) :
      1 ≤ P / (B : ℝ))
  let N := ⌊2 * T⌋₊ + 1
  have hvbound (q : ℕ × ℕ × ℕ) (hq : q ∈ S) : q.2.1 / B < N := by
    obtain ⟨_, _, _, _, hl, hv, _, _⟩ := hq
    have hvsq : (q.2.1 : ℝ) ^ 2 < (B : ℝ) * (q.2.2 : ℝ) := by exact_mod_cast hv
    have hsquare : T ^ 2 * (B : ℝ) = P := by
      dsimp [T]
      rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hBℝ.ne']
    have hsqrt : Real.sqrt (2 * B * P) ≤ 2 * B * T := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc
        2 * (B : ℝ) * P ≤ 4 * B * P := by gcongr; norm_num
        _ = (2 * B * T) ^ 2 := by rw [← hsquare]; ring
    have hvsq' : (q.2.1 : ℝ) ^ 2 < 2 * B * P := calc
      _ < (B : ℝ) * (q.2.2 : ℝ) := hvsq
      _ ≤ B * (2 * P) := mul_le_mul_of_nonneg_left hl hBℝ.le
      _ = 2 * B * P := by ring
    have hvreal : (q.2.1 : ℝ) < 2 * B * T := (Real.lt_sqrt_of_sq_lt hvsq').trans_le hsqrt
    have hdreal : ((q.2.1 / B : ℕ) : ℝ) * B ≤ (q.2.1 : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self q.2.1 B
    have hdlt : ((q.2.1 / B : ℕ) : ℝ) * B < (2 * T) * B :=
      hdreal.trans_lt (by simpa only [mul_right_comm] using hvreal)
    exact Nat.lt_succ_of_le (Nat.le_floor (lt_of_mul_lt_mul_right hdlt hBℝ.le).le)
  have hfiber (d : ℕ) : (F d).ncard ≤ 4 * N := by
    apply oppositeFiber_ncard hB₀ hpow d (F d) (c := m / d)
    rintro q ⟨hq, hd⟩
    have hv' := hvbound q hq
    obtain ⟨hpos, _, hodd, _, _, hv, he, _⟩ := hq
    refine ⟨hd, hodd, ?_, hv'⟩
    rw [he, ← hd, Nat.mul_div_right _ hpos]
    omega
  have hcount : S.ncard ≤ D.card * (4 * N) := calc
    S.ncard ≤ ∑ d ∈ D, (F d).ncard := hcover ▸ Finset.set_ncard_biUnion_le D F
    _ ≤ D.card * (4 * N) := by simpa using Finset.sum_le_sum (fun d (_ : d ∈ D) => hfiber d)
  have hN : (N : ℝ) ≤ 3 * T := by
    have hfloor := Nat.floor_le (show 0 ≤ (2 : ℝ) * T by positivity)
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  change (S.ncard : ℝ) ≤ _
  calc
    (S.ncard : ℝ) ≤ (D.card : ℝ) * (4 * (N : ℝ)) := by exact_mod_cast hcount
    _ ≤ (2 : ℝ) ^ (K / θ) * (4 * (3 * T)) := by gcongr
    _ = 12 * (2 : ℝ) ^ (K / θ) * Real.sqrt (P / B) := by dsimp [T]; ring

end PartitionParityEtaPowers.Exponents
