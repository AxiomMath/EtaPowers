/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.NumberTheory.PrimeCounting
public import PartitionParityEtaPowers.Exponents.ColumnDensity
import PartitionParityEtaPowers.Exponents.SquareToggle
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import PartitionParityEtaPowers.Exponents.MiddleCharacterExceptions
import PartitionParityEtaPowers.ShiftObjects
import TauCeti.NumberTheory.Mertens

/-! # Half dimension for nonexceptional quadratic columns -/

public section

open Filter Finset
open scoped Asymptotics

noncomputable section

namespace PartitionParityEtaPowers.Exponents

private def primeBand (u v : ℝ) : Finset ℕ :=
  (Nat.primesBelow ⌈v⌉₊).filter fun p : ℕ ↦ u ≤ (p : ℝ)

private theorem mem_primeBand {p : ℕ} {u v : ℝ} :
    p ∈ primeBand u v ↔ p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < v := by
  simp only [primeBand, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

private theorem sum_primeBand_eq_range (f : ℕ → ℝ) (u v : ℝ) :
    ∑ p ∈ primeBand u v, f p =
      ∑ i ∈ range (⌈v⌉₊ - ⌈u⌉₊), if (⌈u⌉₊ + i).Prime then f (⌈u⌉₊ + i) else 0 := by
  rw [show primeBand u v = (Ico ⌈u⌉₊ ⌈v⌉₊).filter Nat.Prime by
    ext p; simp only [mem_primeBand, mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    exact and_comm,
    sum_filter, sum_Ico_eq_sum_range]

/-- Passing from the logarithmically weighted character sums to reciprocal prime sums.
Used in `eq:mean-dimension`. -/
private theorem sum_primeBand_div_le (a : ℕ → ℝ) {u v : ℝ} (hu : 1 < u) (huv : u ≤ v)
    (hs : ∀ w ∈ Set.Icc u v, ∑ p ∈ primeBand u w, a p * Real.log p / p ≤ 1) :
    ∑ p ∈ primeBand u v, a p / p ≤ (Real.log u)⁻¹ := by
  classical
  let m := ⌈u⌉₊
  let n := ⌈v⌉₊ - m
  let c (i : ℕ) : ℝ :=
    if (m + i).Prime then a (m + i) * Real.log ((m + i : ℕ) : ℝ) / ((m + i : ℕ) : ℝ) else 0
  let f (i : ℕ) : ℝ := (Real.log ((m + i : ℕ) : ℝ))⁻¹
  have hmu (i : ℕ) : u ≤ (↑(m + i) : ℝ) := Nat.ceil_le.mp (by omega)
  have hlog (i : ℕ) : 0 < Real.log ((m + i : ℕ) : ℝ) := Real.log_pos (hu.trans_le (hmu i))
  have hanti : Antitone f := by
    intro i j hij
    dsimp [f]
    exact inv_anti₀ (hlog i) (Real.log_le_log (by linarith [hmu i])
      (by exact_mod_cast Nat.add_le_add_left hij m))
  have hsum : ∑ p ∈ primeBand u v, a p / p = ∑ i ∈ range n, c i * f i := by
    rw [sum_primeBand_eq_range]
    apply sum_congr rfl
    intro i _
    change (if (m + i).Prime then a (m + i) / (↑(m + i) : ℝ) else 0) = c i * f i
    dsimp only [c, f]
    split_ifs
    · have hne : (↑(m + i) : ℝ) ≠ 0 := by linarith [hmu i]
      field_simp [(hlog i).ne', hne]
      rw [mul_div_cancel_right₀ _ (hlog i).ne']
    · simp
  rw [hsum]
  by_cases hn : n = 0
  · simp [hn, (Real.log_pos hu).le]
  let d (i : ℕ) : ℝ := if i = 0 then 1 else 0
  have hd (k : ℕ) (hk : k ≠ 0) : ∑ i ∈ range k, d i = 1 := by
    rw [sum_eq_single 0]
    · simp [d]
    · intro i _ hi; simp [d, hi]
    · simp [hk]
  have hprefix (k : ℕ) (hk : k ≤ n) : ∑ i ∈ range k, c i ≤ ∑ i ∈ range k, d i := by
    by_cases hk₀ : k = 0
    · simp [hk₀]
    rw [hd k hk₀]
    let w := min v (↑(m + k) : ℝ)
    have hw : w ∈ Set.Icc u v := ⟨le_min huv (hmu k), min_le_left _ _⟩
    have hmw : ⌈w⌉₊ = m + k := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (min_le_right _ _)
      · have hm : m ≤ ⌈v⌉₊ := Nat.ceil_mono huv
        have hmk : m + k ≤ ⌈v⌉₊ := by dsimp [n] at hk; omega
        by_cases hv : v ≤ (↑(m + k) : ℝ)
        · simpa only [w, min_eq_left hv] using hmk
        · dsimp only [w]
          rw [min_eq_right (le_of_not_ge hv), Nat.ceil_natCast]
    have hh := hs w hw
    rw [sum_primeBand_eq_range, hmw, show m + k - ⌈u⌉₊ = k by dsimp [m]; omega] at hh
    simpa only [c] using hh
  calc
    ∑ i ∈ range n, c i * f i ≤ ∑ i ∈ range n, d i * f i :=
      sum_mul_le_sum_mul_of_sum_range_le hprefix (fun i ↦ (inv_pos.mpr (hlog i)).le)
        (hanti.antitoneOn _)
    _ = f 0 := by
      rw [sum_eq_single 0]
      · simp [d]
      · intro i _ hi; simp [d, hi]
      · simp [hn]
    _ ≤ (Real.log u)⁻¹ :=
      inv_anti₀ (Real.log_pos hu) (Real.log_le_log (by linarith) (hmu 0))

/-- The upper side of Mertens' prime reciprocal estimate with half-open endpoints.
Used in `eq:mean-dimension`. -/
private theorem exists_primeBand_mertens : ∃ L ≥ (5 : ℝ), ∃ D > (0 : ℝ),
    ∀ u v : ℝ, L ≤ u → u ≤ v →
      ∑ p ∈ primeBand u v, (p : ℝ)⁻¹ ≤ Real.log (Real.log v / Real.log u) + D / Real.log u := by
  classical
  let P (s : ℝ) := Nat.primesLE ⌊s⌋₊
  let A (s : ℝ) := ∑ p ∈ P s, (p : ℝ)⁻¹
  obtain ⟨C, hC⟩ :=
    TauCeti.isBigO_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant.exists_pos
  obtain ⟨L, hL⟩ := eventually_atTop.mp hC.2.bound
  refine ⟨max 5 L, le_max_left .., 2 * C + 1, by linarith [hC.1], ?_⟩
  intro u v hu huv
  have hu₅ : 5 ≤ u := (le_max_left 5 L).trans hu
  have hu₁ : 1 < u := by linarith
  have hv₁ := hu₁.trans_le huv
  have hlu := Real.log_pos hu₁
  have hlv := Real.log_pos hv₁
  have hlog := Real.log_le_log (by linarith) huv
  have hmono : (Real.log v)⁻¹ ≤ (Real.log u)⁻¹ := inv_anti₀ hlu hlog
  have hest (s : ℝ) (hs : u ≤ s) :
      |A s - Real.log (Real.log s) - TauCeti.meisselMertensConstant| ≤ C * (Real.log s)⁻¹ := by
    have hpos := Real.log_pos (hu₁.trans_le hs)
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), A, P] using
      hL s ((le_max_right 5 L).trans (hu.trans hs))
  have hmem {p : ℕ} {s : ℝ} (hs : 0 ≤ s) : p ∈ P s ↔ (p : ℝ) ≤ s ∧ p.Prime := by
    simp [P, Nat.mem_primesLE, Nat.le_floor_iff hs]
  have hsub : P u ⊆ P v := fun p hp ↦ (hmem (by linarith)).mpr
    ⟨((hmem (by linarith)).mp hp).1.trans huv, ((hmem (by linarith)).mp hp).2⟩
  have hstrict : ∑ p ∈ (primeBand u v).filter (fun p : ℕ ↦ u < (p : ℝ)), (p : ℝ)⁻¹
      ≤ A v - A u := by
    dsimp only [A]
    rw [← sum_sdiff_eq_sub hsub]
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ by positivity)
    intro p hp
    obtain ⟨hp, hpu⟩ := mem_filter.mp hp
    obtain ⟨hp, _, hpv⟩ := mem_primeBand.mp hp
    exact mem_sdiff.mpr ⟨(hmem (by linarith)).mpr ⟨hpv.le, hp⟩,
      fun h ↦ hpu.not_ge ((hmem (by linarith)).mp h).1⟩
  have hweak : ∑ p ∈ (primeBand u v).filter (fun p : ℕ ↦ ¬u < (p : ℝ)), (p : ℝ)⁻¹ ≤ u⁻¹ := by
    let s := (primeBand u v).filter (fun p : ℕ ↦ ¬u < (p : ℝ))
    have heq (p : ℕ) (hp : p ∈ s) : (p : ℝ) = u :=
      le_antisymm (le_of_not_gt (mem_filter.mp hp).2) (mem_primeBand.mp (mem_filter.mp hp).1).2.1
    have hcard : s.card ≤ 1 := card_le_one.mpr fun p hp q hq ↦ by
      exact_mod_cast (heq p hp).trans (heq q hq).symm
    calc
      ∑ p ∈ s, (p : ℝ)⁻¹ = ∑ _p ∈ s, u⁻¹ := sum_congr rfl fun p hp ↦ by rw [heq p hp]
      _ ≤ u⁻¹ := by
        simpa using mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hcard)
          (by positivity : 0 ≤ u⁻¹)
  rw [← sum_filter_add_sum_filter_not (primeBand u v) (fun p : ℕ ↦ u < (p : ℝ))]
  rw [Real.log_div hlv.ne' hlu.ne']
  have hcu := (abs_le.mp (hest u le_rfl)).1
  have hcv := (abs_le.mp (hest v huv)).2
  have hCpos := hC.1
  have hCu := mul_le_mul_of_nonneg_left hmono hCpos.le
  have hinu : u⁻¹ ≤ (Real.log u)⁻¹ :=
    inv_anti₀ hlu ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  rw [div_eq_mul_inv, add_mul, mul_assoc, one_mul]
  linarith

private def charValue (a : ℤ) (p : ℕ) : ℝ := (jacobiSym a p : ℝ)

private theorem charValue_bounds (a : ℤ) {p : ℕ} (hp : p.Prime) :
    -1 ≤ charValue a p ∧ charValue a p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases ha : (a : ZMod p) = 0
  · have h := (legendreSym.eq_zero_iff p a).mpr ha
    simp [charValue, ← jacobiSym.legendreSym.to_jacobiSym, h]
  · rcases legendreSym.eq_one_or_neg_one p ha with h | h <;>
      simp [charValue, ← jacobiSym.legendreSym.to_jacobiSym, h]

private theorem charValue_mul (a b : ℤ) (p : ℕ) :
    charValue (a * b) p = charValue a p * charValue b p := by
  simp [charValue, jacobiSym.mul_left]

private theorem charValue_squarefree {p n q h : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (heq : q ^ 2 * h = n) : charValue (-(n : ℤ)) p = charValue (-(h : ℤ)) p := by
  let : Fact p.Prime := ⟨hp⟩
  have hq : ¬ p ∣ q := fun hq ↦ hn (heq ▸ dvd_mul_of_dvd_left (dvd_pow hq (by decide)) h)
  have hq' : ((q : ℤ) : ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff q p).not.mpr hq
  have hq₂ : charValue ((q : ℤ) ^ 2) p = 1 := by
    simp [charValue, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.sq_one' p hq']
  have heq' : ((q : ℤ) ^ 2) * (-(h : ℤ)) = -(n : ℤ) := by
    rw [mul_neg]
    congr 1
    exact_mod_cast heq
  rw [← heq', charValue_mul, hq₂, one_mul]

private theorem charValue_power_four {B p : ℕ} (hB : IsPowerOfFour B) (hp : Odd p) :
    charValue B p = 1 := by
  obtain ⟨k, rfl⟩ := hB
  induction k with
  | zero => simp [charValue]
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, charValue_mul, ih, one_mul]
    simp [charValue, jacobiSym.at_four hp]

open Classical in
private theorem density_mul_prime (B ℓ t : ℕ) (y : ℝ) {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) :
    columnDensity B ℓ t y p * p =
      if (p : ℝ) < y ∨ IsSquare ((B : ZMod p) * ℓ)
        then 1 + charValue ((B : ℤ) * (-(t : ℤ))) p else 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hp₂ : p ≠ 2 := by omega
  have hp₀ : (p : ℝ) ≠ 0 := by positivity
  have hroots := legendreSym.card_sqrts p hp₂ ((B : ℤ) * (-(t : ℤ)))
  have heq : {x : ZMod p | x ^ 2 = (((B : ℤ) * (-(t : ℤ)) : ℤ) : ZMod p)}.toFinset =
      univ.filter (fun x : ZMod p ↦ x ^ 2 = -(B * (t : ZMod p))) := by
    ext x
    simp [mul_neg]
  rw [heq, jacobiSym.legendreSym.to_jacobiSym] at hroots
  simp only [columnDensity, Int.toNat_natCast, dite_eq_left (show 5 ≤ p ∧ p.Prime from ⟨hp₅, hp⟩)]
  split_ifs
  · rw [div_mul_cancel₀ _ hp₀, charValue, add_comm]
    exact_mod_cast hroots
  · simp

private theorem density_bounds (B ℓ t : ℕ) (y : ℝ) {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) :
    0 ≤ columnDensity B ℓ t y p ∧ columnDensity B ℓ t y p ≤ 2 / p := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  classical
  rw [← mul_nonneg_iff_left_nonneg_of_pos hp₀, le_div_iff₀ hp₀, density_mul_prime B ℓ t y hp hp₅]
  split_ifs
  · obtain ⟨hl, hu⟩ := charValue_bounds ((B : ℤ) * (-(t : ℤ))) hp
    constructor <;> linarith
  · norm_num

private theorem density_formula {B ℓ t p : ℕ} {y : ℝ} (hB : IsPowerOfFour B)
    (hp : p.Prime) (hp₅ : 5 ≤ p) (hyp : y ≤ (p : ℝ)) (ht : ¬p ∣ ℓ * t) :
    columnDensity B ℓ t y p * p =
      (1 + charValue ℓ p + charValue (-(t : ℤ)) p + charValue (-((ℓ * t : ℕ) : ℤ)) p) / 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hp₂ : p ≠ 2 := by omega
  have hcharB := charValue_power_four hB (hp.odd_of_ne_two hp₂)
  have hℓ : (ℓ : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ℓ p).not.mpr
    (fun h ↦ ht (hp.dvd_mul.mpr (Or.inl h)))
  have hB₀ : (B : ZMod p) ≠ 0 := by
    intro h
    have hzero := (legendreSym.eq_zero_iff p B).mpr (by simpa using h)
    rw [jacobiSym.legendreSym.to_jacobiSym] at hzero
    simp [charValue, hzero] at hcharB
  have hsquare : IsSquare ((B : ZMod p) * ℓ) ↔ charValue ℓ p = 1 := by
    have hnonzero : (((B : ℤ) * ℓ : ℤ) : ZMod p) ≠ 0 := by simpa using mul_ne_zero hB₀ hℓ
    have h := (legendreSym.eq_one_iff p hnonzero).symm
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mul_left] at h
    have hB₁ : jacobiSym B p = 1 := by
      dsimp only [charValue] at hcharB
      exact_mod_cast hcharB
    simpa [charValue, hB₁] using h
  have hℓval : charValue ℓ p = 1 ∨ charValue ℓ p = -1 := by
    have h := legendreSym.eq_one_or_neg_one p (a := ℓ) (by simpa using hℓ)
    rw [jacobiSym.legendreSym.to_jacobiSym] at h
    rcases h with h | h <;> simp [charValue, h]
  have hmul : charValue (-((ℓ * t : ℕ) : ℤ)) p = charValue ℓ p * charValue (-(t : ℤ)) p := by
    rw [Nat.cast_mul, ← mul_neg, charValue_mul]
  rw [density_mul_prime B ℓ t y hp hp₅, charValue_mul, hcharB, one_mul, hmul]
  simp only [or_iff_right hyp.not_gt, hsquare]
  rcases hℓval with h | h
  · rw [h, ite_eq_left rfl]; ring
  · rw [h, ite_eq_right (by norm_num)]; ring

/-- The total reciprocal weight of prime divisors in the band is small.
Used in `eq:mean-dimension`. -/
private theorem sum_bad_prime_inv_le {N : ℕ} {u v Z y : ℝ} (hN : 0 < N) (hNZ : (N : ℝ) ≤ Z)
    (hu : 1 < u) (hy : 0 < y) (hyu : y ≤ u) (hlogZ : Real.log Z ≤ y) :
    ∑ p ∈ (primeBand u v).filter (fun p ↦ p ∣ N), (p : ℝ)⁻¹ ≤ (Real.log u)⁻¹ := by
  let F := (primeBand u v).filter (fun p ↦ p ∣ N)
  have hsub : F ⊆ N.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨(mem_primeBand.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, hN.ne'⟩
  have hlog : ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log Z := by
    rw [← Real.log_prod (fun p hp ↦ by have := (Nat.mem_primeFactors.mp hp).1.pos; positivity),
      ← Nat.cast_prod]
    apply Real.log_le_log _
      ((Nat.cast_le.mpr (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))).trans hNZ)
    exact Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.pos)
  have hlogu := Real.log_pos hu
  calc
    ∑ p ∈ F, (p : ℝ)⁻¹ ≤ ∑ p ∈ F, Real.log p * (y * Real.log u)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hpu := (mem_primeBand.mp (mem_filter.mp hp).1).2.1
      have hp₀ : 0 < (p : ℝ) := by linarith
      rw [← div_eq_mul_inv, inv_eq_one_div]
      apply (div_le_div_iff₀ hp₀ (mul_pos hy hlogu)).mpr
      simpa only [one_mul, mul_comm (Real.log p)] using
        mul_le_mul (hyu.trans hpu) (Real.log_le_log (by linarith) hpu) hlogu.le hp₀.le
    _ ≤ ∑ p ∈ N.primeFactors, Real.log p * (y * Real.log u)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp₂ := (Nat.mem_primeFactors.mp hp).1.two_le
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))) (by positivity)
    _ ≤ (Real.log u)⁻¹ := by
      rw [← sum_mul]
      calc
        _ ≤ y * (y * Real.log u)⁻¹ :=
          mul_le_mul_of_nonneg_right (hlog.trans hlogZ) (by positivity)
        _ = _ := by rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hy.ne', mul_one]

private theorem sum_density_le {B ℓ t h q h' q' : ℕ} {u v y Z D : ℝ}
    (hB : IsPowerOfFour B) (ht : 0 < ℓ * t) (htZ : ((ℓ * t : ℕ) : ℝ) ≤ Z)
    (hh : q ^ 2 * h = t) (hh' : q' ^ 2 * h' = ℓ * t)
    (hy : 5 ≤ y) (hyu : y ≤ u) (hlogZ : Real.log Z ≤ y)
    (hM : ∑ p ∈ primeBand u v, (p : ℝ)⁻¹ ≤ Real.log (Real.log v / Real.log u) + D / Real.log u)
    (hc₁ : ∑ p ∈ primeBand u v, charValue ℓ p / p ≤ (Real.log u)⁻¹)
    (hc₂ : ∑ p ∈ primeBand u v, charValue (-(h : ℤ)) p / p ≤ (Real.log u)⁻¹)
    (hc₃ : ∑ p ∈ primeBand u v, charValue (-(h' : ℤ)) p / p ≤ (Real.log u)⁻¹) :
    ∑ p ∈ primeBand u v, columnDensity B ℓ t y p ≤
      Real.log (Real.log v / Real.log u) / 2 + (D / 2 + 5) / Real.log u := by
  classical
  let g (p : ℕ) := columnDensity B ℓ t y p
  let a₁ (p : ℕ) := charValue ℓ p
  let a₂ (p : ℕ) := charValue (-(h : ℤ)) p
  let a₃ (p : ℕ) := charValue (-(h' : ℤ)) p
  let bad (p : ℕ) : ℝ := if p ∣ ℓ * t then (p : ℝ)⁻¹ else 0
  have hb : ∑ p ∈ primeBand u v, bad p ≤ (Real.log u)⁻¹ := by
    dsimp only [bad]
    rw [← sum_filter]
    exact sum_bad_prime_inv_le ht htZ (by linarith) (by linarith) hyu hlogZ
  have hterm (p : ℕ) (hp : p ∈ primeBand u v) :
      g p ≤ (((p : ℝ)⁻¹ + a₁ p / p + a₂ p / p + a₃ p / p) / 2) + 3 * bad p := by
    obtain ⟨hp, hpu, _⟩ := mem_primeBand.mp hp
    have hp₅ : 5 ≤ p := by exact_mod_cast (hy.trans (hyu.trans hpu) : (5 : ℝ) ≤ p)
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    by_cases hpbad : p ∣ ℓ * t
    · have h₂ := (density_bounds B ℓ t y hp hp₅).2
      have low (a : ℤ) : -(p : ℝ)⁻¹ ≤ charValue a p / p := by
        simpa only [neg_div, one_div] using
          div_le_div_of_nonneg_right (charValue_bounds a hp).1 hp₀.le
      dsimp only [bad, a₁, a₂, a₃]
      rw [ite_eq_left hpbad]
      rw [div_eq_mul_inv] at h₂
      linarith [low ℓ, low (-(h : ℤ)), low (-(h' : ℤ))]
    · have he := density_formula hB hp hp₅ (hyu.trans hpu) hpbad
      have hpbad' : ¬p ∣ t := fun hd ↦ hpbad (hp.dvd_mul.mpr (Or.inr hd))
      rw [charValue_squarefree hp hpbad' hh, charValue_squarefree hp hpbad hh'] at he
      have he' := (eq_div_iff hp₀.ne').mpr he
      dsimp only [g, bad, a₁, a₂, a₃]
      rw [he', ite_eq_right hpbad, mul_zero, add_zero]
      ring_nf
      rfl
  calc
    ∑ p ∈ primeBand u v, g p ≤ ∑ p ∈ primeBand u v,
        ((((p : ℝ)⁻¹ + a₁ p / p + a₂ p / p + a₃ p / p) / 2) + 3 * bad p) :=
      sum_le_sum hterm
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
      have hpos : 0 ≤ (Real.log u)⁻¹ := (inv_pos.mpr (Real.log_pos (by linarith))).le
      rw [show (D / 2 + 5) / Real.log u = (D / Real.log u) / 2 + 5 * (Real.log u)⁻¹ by ring]
      linarith

/-- The square-class translate by a squarefree multiplier.  For a prime this is
`if ℓ ∣ h then h / ℓ else ℓ * h`; the restricted sieve of the revised `lem:mean-sieve`
needs it for the multiplier `c·ℓ`, which is squarefree but not prime. -/
private abbrev togglePrime (m h : ℕ) : ℕ := squareToggle m h

/-- A squarefree multiplier is removed from a squarefree factor on multiplication, and
otherwise is inserted.  Used in `eq:mean-dimension`. -/
private theorem togglePrime_spec {m h q t : ℕ} (hm : Squarefree m) (hh : Squarefree h)
    (ht : q ^ 2 * h = t) : Squarefree (togglePrime m h) ∧
      togglePrime m (togglePrime m h) = h ∧
      ∃ r : ℕ, r ^ 2 * togglePrime m h = m * t :=
  ⟨squareToggle_squarefree hm hh, squareToggle_squareToggle hm hh,
    exists_sq_mul_squareToggle hm hh ht⟩

/-- Remove at most two square-class fibers per exceptional squarefree value.
Used in `eq:mean-dimension`. -/
private theorem squareClassExceptions (E I : Finset ℕ) (S : ℝ) (hS : 0 ≤ S) {ℓ : ℕ}
    (hℓ : Squarefree ℓ) : ∃ F ⊆ I, (F.card : ℝ) ≤ 2 * E.card * Real.sqrt S ∧
      ∀ t ∈ I, t ∉ F → 0 < t → (t : ℝ) ≤ S →
        ∃ h q h' q' : ℕ, Squarefree h ∧ Squarefree h' ∧ h ∉ E ∧ h' ∉ E ∧
          q ^ 2 * h = t ∧ q' ^ 2 * h' = ℓ * t := by
  let H := E ∪ E.image (togglePrime ℓ)
  let Q := Icc 1 ⌊Real.sqrt S⌋₊
  let F := I ∩ ((H ×ˢ Q).image fun a : ℕ × ℕ ↦ a.2 ^ 2 * a.1)
  have hH : H.card ≤ 2 * E.card := by
    calc
      H.card ≤ E.card + (E.image (togglePrime ℓ)).card := card_union_le ..
      _ ≤ 2 * E.card := by linarith [card_image_le (s := E) (f := togglePrime ℓ)]
  have hQ : (Q.card : ℝ) ≤ Real.sqrt S := by
    simpa [Q, Nat.card_Icc] using Nat.floor_le (Real.sqrt_nonneg S)
  refine ⟨F, inter_subset_left, ?_, ?_⟩
  · calc
      (F.card : ℝ) ≤ ((H ×ˢ Q).card : ℝ) := by
        exact_mod_cast (card_le_card inter_subset_right).trans card_image_le
      _ ≤ 2 * (E.card : ℝ) * Real.sqrt S := by
        rw [card_product, Nat.cast_mul]
        exact mul_le_mul (by exact_mod_cast hH) hQ (by positivity) (by positivity)
  · intro t htI htF ht hts
    obtain ⟨h, q, hh₀, hq₀, hq, hh⟩ := Nat.sq_mul_squarefree_of_pos ht
    obtain ⟨hs, hinv, q', hq'⟩ := togglePrime_spec hℓ hh hq
    have hqS : q ∈ Q := by
      refine mem_Icc.mpr ⟨hq₀, Nat.le_floor ?_⟩
      have hle : (q : ℝ) ^ 2 ≤ S := by
        apply le_trans _ hts
        exact_mod_cast (Nat.le_mul_of_pos_right (q ^ 2) hh₀).trans_eq hq
      exact (Real.le_sqrt (by positivity) hS).mpr hle
    have hnot : h ∉ H := by
      intro hm
      exact htF (mem_inter.mpr ⟨htI, mem_image.mpr ⟨(h, q), mem_product.mpr ⟨hm, hqS⟩, hq⟩⟩)
    refine ⟨h, q, togglePrime ℓ h, q', hh, hs, fun he ↦ hnot (mem_union_left _ he), ?_, hq, hq'⟩
    intro he
    exact hnot (mem_union_right _ (mem_image.mpr ⟨_, he, hinv⟩))

private theorem sum_inv_sq_le {u v : ℝ} (hu : 1 < u) :
    ∑ p ∈ primeBand u v, ((p : ℝ)⁻¹) ^ 2 ≤ 2 * (Real.log u)⁻¹ := by
  let a := ⌈u⌉₊
  let b := ⌈v⌉₊
  have hau : u ≤ (a : ℝ) := Nat.le_ceil u
  have ha : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ a by linarith)
  have hpa (p : ℕ) (hp : p ∈ Ico a b) : (1 : ℝ) ≤ p :=
    by exact_mod_cast ha.trans (mem_Ico.mp hp).1
  calc
    ∑ p ∈ primeBand u v, ((p : ℝ)⁻¹) ^ 2 ≤ ∑ p ∈ Ico a b, ((p : ℝ)⁻¹) ^ 2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ sq_nonneg _)
      intro p hp
      exact mem_Ico.mpr
        ⟨Nat.ceil_le.mpr (mem_primeBand.mp hp).2.1, Nat.lt_ceil.mpr (mem_primeBand.mp hp).2.2⟩
    _ ≤ ∑ p ∈ Ico a b, 2 * ((p : ℝ)⁻¹ - ((p : ℝ) + 1)⁻¹) := by
      apply sum_le_sum
      intro p hp
      have h₁ := hpa p hp
      have h₀ : 0 < (p : ℝ) := by linarith
      have h₂ : 0 < (p : ℝ) + 1 := by positivity
      field_simp [h₀.ne', h₂.ne']
      nlinarith
    _ = 2 * ((a : ℝ)⁻¹ - ((a + (b - a) : ℕ) : ℝ)⁻¹) := by
      rw [← mul_sum, sum_Ico_eq_sum_range]
      have heq (i : ℕ) : (↑(a + i) : ℝ) + 1 = ↑(a + (i + 1) : ℕ) := by
        simp [Nat.cast_add, add_assoc]
      simp_rw [heq]
      simpa only [add_zero] using congrArg (fun z : ℝ ↦ 2 * z)
        (sum_range_sub' (fun i : ℕ ↦ ((a + i : ℕ) : ℝ)⁻¹) (b - a))
    _ ≤ 2 * (Real.log u)⁻¹ := by
      have hlog := Real.log_pos hu
      have hle : Real.log u ≤ (a : ℝ) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hinv := inv_anti₀ hlog hle
      have hn : 0 ≤ (((a + (b - a) : ℕ) : ℝ))⁻¹ := by positivity
      linarith

private theorem neg_log_one_sub_le {s : ℝ} (hs : s ≤ 1 / 2) :
    -Real.log (1 - s) ≤ s + 2 * s ^ 2 := by
  have hpos : 0 < 1 - s := by linarith
  have hlo := Real.one_sub_inv_le_log_of_pos hpos
  have hrat : (1 - s)⁻¹ - 1 ≤ s + 2 * s ^ 2 := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1 - 2 * s by linarith)]
  linarith

private theorem exp_le_one_add_twice {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1) :
    Real.exp s ≤ 1 + 2 * s := by
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hs₀]))).2
  nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hs)]

/-- Control the inverse product by summing the logarithms of its positive local factors.
Used in `eq:mean-dimension`. -/
private theorem primeBand_inv_prod_le (g : ℕ → ℝ) {u v D : ℝ}
    (hu : 5 ≤ u) (huv : u ≤ v) (hD : 0 ≤ D) (hDu : D + 16 ≤ Real.log u)
    (hg : ∀ p ∈ primeBand u v, 0 ≤ g p ∧ g p ≤ 2 / p)
    (hS : ∑ p ∈ primeBand u v, g p ≤
      Real.log (Real.log v / Real.log u) / 2 + D / Real.log u) :
    (∏ p ∈ primeBand u v, (1 - g p))⁻¹ ≤
      (Real.log v / Real.log u) ^ (1 / 2 : ℝ) * (1 + 2 * (D + 16) / Real.log u) := by
  have hpos (p : ℕ) (hp : p ∈ primeBand u v) : (5 : ℝ) ≤ p := hu.trans (mem_primeBand.mp hp).2.1
  have hhalf (p : ℕ) (hp : p ∈ primeBand u v) : g p ≤ 1 / 2 := by
    refine (hg p hp).2.trans ((div_le_iff₀ ?_).mpr ?_) <;> linarith [hpos p hp]
  have hfactor (p : ℕ) (hp : p ∈ primeBand u v) : 0 < 1 - g p := by linarith [hhalf p hp]
  have hSumLog : ∑ p ∈ primeBand u v, -Real.log (1 - g p) ≤
      Real.log (Real.log v / Real.log u) / 2 + (D + 16) / Real.log u := by
    calc
      ∑ p ∈ primeBand u v, -Real.log (1 - g p) ≤
          ∑ p ∈ primeBand u v, (g p + 8 * ((p : ℝ)⁻¹) ^ 2) := by
        apply sum_le_sum
        intro p hp
        have h₂ := (hg p hp).2
        rw [div_eq_mul_inv] at h₂
        have hsq := pow_le_pow_left₀ (hg p hp).1 h₂ 2
        linarith [neg_log_one_sub_le (hhalf p hp),
          show (2 * (p : ℝ)⁻¹) ^ 2 = 4 * ((p : ℝ)⁻¹) ^ 2 by ring]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, add_div]
        simp only [div_eq_mul_inv] at hS ⊢
        linarith [sum_inv_sq_le (v := v) (show 1 < u by linarith)]
  have hu₁ : 1 < u := by linarith
  have hlogu := Real.log_pos hu₁
  have hlogv := Real.log_pos (hu₁.trans_le huv)
  have hprod := prod_pos hfactor
  have h := Real.exp_le_exp.mpr hSumLog
  rw [sum_neg_distrib, ← Real.log_prod (fun p hp ↦ (hfactor p hp).ne'), ← Real.log_inv,
    Real.exp_log (inv_pos.mpr hprod), Real.exp_add] at h
  rw [Real.rpow_def_of_pos (div_pos hlogv hlogu)]
  rw [show Real.log (Real.log v / Real.log u) / 2 =
    Real.log (Real.log v / Real.log u) * (1 / 2 : ℝ) by ring] at h
  have hsmall : (D + 16) / Real.log u ≤ 1 := (div_le_one hlogu).mpr hDu
  have hexp := exp_le_one_add_twice (div_nonneg (by linarith) hlogu.le) hsmall
  exact h.trans (mul_le_mul_of_nonneg_left (hexp.trans_eq (by ring)) (Real.exp_pos _).le)

private theorem sieve_band_product (g : ℕ → ℝ) {y z : ℝ}
    (hg : ∀ p ∈ primeBand y z, 0 ≤ g p) (w w' : ℝ) :
    Inputs.sieveLocalProduct ((primeBand y z).filter (fun p ↦ 0 < g p)) g w w' =
      ∏ p ∈ primeBand (max y w) (min z w'), (1 - g p) := by
  classical
  unfold Inputs.sieveLocalProduct
  have heq : ((primeBand y z).filter (fun p ↦ 0 < g p)).filter
      (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < w') =
      (primeBand (max y w) (min z w')).filter (fun p ↦ 0 < g p) := by
    ext p
    simp only [mem_filter, mem_primeBand, max_le_iff, lt_min_iff]
    tauto
  rw [heq, prod_filter]
  apply prod_congr rfl
  intro p hp
  have h := mem_primeBand.mp hp
  have hp' := mem_primeBand.mpr ⟨h.1, (le_max_left ..).trans h.2.1, h.2.2.trans_le (min_le_left ..)⟩
  by_cases hgp : 0 < g p
  · rw [ite_eq_left hgp]
  · have hz : g p = 0 := (le_of_not_gt hgp).antisymm (hg p hp')
    simp [hz]

private theorem band_has_dimension (g : ℕ → ℝ) {y z D : ℝ}
    (hy : 5 ≤ y) (hD : 0 ≤ D) (hDy : D + 16 ≤ Real.log y)
    (hg : ∀ p ∈ primeBand y z, 0 ≤ g p ∧ g p ≤ 2 / p)
    (hS : ∀ u v : ℝ, y ≤ u → u ≤ v → v ≤ z → ∑ p ∈ primeBand u v, g p ≤
      Real.log (Real.log v / Real.log u) / 2 + D / Real.log u) :
    Inputs.HasSieveDimension ((primeBand y z).filter fun p ↦ 0 < g p) g (1 / 2) (2 * (D + 16)) := by
  intro w w' hw hw'
  rw [sieve_band_product g (fun p hp ↦ (hg p hp).1)]
  let u := max y w
  let v := min z w'
  have hwu : w ≤ u := le_max_right ..
  have hvw : v ≤ w' := min_le_right ..
  have hyu : y ≤ u := le_max_left ..
  have hu : 5 ≤ u := hy.trans hyu
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlogw' : 0 < Real.log w' := Real.log_pos (by linarith)
  have hDpos : 0 ≤ 2 * (D + 16) := by linarith
  by_cases huv : u ≤ v
  · have hsub : primeBand u v ⊆ primeBand y z := by
      intro p hp
      obtain ⟨hp, hpu, hpv⟩ := mem_primeBand.mp hp
      exact mem_primeBand.mpr ⟨hp, hyu.trans hpu, hpv.trans_le (min_le_left ..)⟩
    refine (primeBand_inv_prod_le g hu huv hD
      (hDy.trans (Real.log_le_log (by linarith) hyu)) (fun p hp ↦ hg p (hsub hp))
      (hS u v hyu huv (min_le_left ..))).trans ?_
    apply mul_le_mul
    · rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (div_le_div₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) hvw) hlogw (Real.log_le_log (by linarith) hwu))
    · exact add_le_add_right (div_le_div_of_nonneg_left hDpos hlogw
        (Real.log_le_log (by linarith) hwu)) 1
    · exact add_nonneg zero_le_one (div_nonneg hDpos hlogu.le)
    · positivity
  · have hempty : primeBand u v = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦
      huv ((mem_primeBand.mp hp).2.1.trans (mem_primeBand.mp hp).2.2.le)
    change (∏ p ∈ primeBand u v, (1 - g p))⁻¹ ≤ _
    rw [hempty, prod_empty, inv_one, ← Real.sqrt_eq_rpow]
    have hone : 1 ≤ Real.log w' / Real.log w :=
      (le_div_iff₀ hlogw).mpr (by simpa using Real.log_le_log (by linarith) hw'.le)
    calc
      1 = Real.sqrt 1 * 1 := by simp
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hone) (by linarith [div_nonneg hDpos hlogw.le])
        zero_le_one (Real.sqrt_nonneg _)

/-- Half dimension for nonexceptional quadratic columns (`lem:mean-sieve`). -/
@[blueprint "lem_column_dimension"]
theorem columnDimensionOn :
    ∃ K ≥ (2 : ℝ), ∃ c > (0 : ℝ),
      ∀ (w : ℕ), 0 < w → Odd w → Squarefree w → ∀ θ : ℝ, 0 < θ → θ < 1 / 10 →
      ∃ C > (0 : ℝ), ∃ A : ℕ, ∀ x : ℝ, 1 / 4 < x → x < 1 / 3 →
        ∀ Kd : ℝ, (w : ℝ) ≤ Kd → ∀ᶠ Z : ℝ in atTop,
        ∀ z : ℝ, Z ^ θ < z → z ≤ Z → ∀ B : ℕ, IsPowerOfFour B →
          let S := rowInputScale Kd Z x
          let rows := shiftIntervalPrimes (rowPrimeScale Z x)
          let inputs := meanSieveInputs (4 * S)
          ∃ E ⊆ rows, (E.card : ℝ) ≤ C * (Real.log Z) ^ A ∧
            ∀ ℓ ∈ rows, ℓ ∉ E → ∃ F ⊆ inputs,
              (F.card : ℝ) ≤ C * Real.sqrt S * (Real.log Z) ^ A ∧
              ∀ t ∈ inputs, t ∉ F →
                let g := fun p : ℕ ↦ columnDensity B (w * ℓ) t (Z ^ θ) p
                let P := (Nat.primesBelow ⌈z⌉₊).filter
                  (fun p : ℕ ↦ Z ^ θ ≤ (p : ℝ) ∧ 0 < g p)
                Inputs.HasSieveDimension P g (1 / 2) K ∧
                  c * Real.sqrt θ ≤ Inputs.sieveLocalProduct P g 2 z := by
  classical
  obtain ⟨L, hL, M, hM, hMertens⟩ := exists_primeBand_mertens
  let D := M / 2 + 5
  let K := 2 * (D + 16)
  have hD : 0 ≤ D := by dsimp only [D]; linarith
  have hK : 2 ≤ K := by dsimp only [K]; linarith
  refine ⟨K, hK, 1 / 2, by norm_num, ?_⟩
  intro w hw hwodd hwsf θ hθ hθ'
  obtain ⟨C, hC, A, hE⟩ := middleCharacterExceptions θ hθ (by linarith)
  refine ⟨2 * C, by positivity, A, ?_⟩
  intro x hx₁ _
  intro Kd hKd
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  have hKdpos : (0 : ℝ) < Kd := lt_of_lt_of_le hwpos hKd
  have hwLarge : ∀ᶠ Z : ℝ in atTop, (w : ℝ) < Z ^ x :=
    (tendsto_rpow_atTop (by linarith : (0:ℝ) < x)).eventually_gt_atTop _
  have h2Large : ∀ᶠ Z : ℝ in atTop, (2 : ℝ) < Z ^ x :=
    (tendsto_rpow_atTop (by linarith : (0:ℝ) < x)).eventually_gt_atTop _
  have hyLarge : ∀ᶠ Z : ℝ in atTop, max L (Real.exp K) ≤ Z ^ θ :=
    (tendsto_rpow_atTop hθ).eventually_ge_atTop _
  have hlogLarge : ∀ᶠ Z : ℝ in atTop, Real.log Z ≤ Z ^ θ := by
    filter_upwards [(isLittleO_log_rpow_atTop hθ).bound (show 0 < (1 : ℝ) by norm_num),
      eventually_ge_atTop (1 : ℝ)] with Z h hZ
    have hZpos : 0 < Z := by linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hZ),
      abs_of_pos (Real.rpow_pos_of_pos hZpos θ), one_mul] using h
  filter_upwards [hE, hyLarge, hlogLarge, hwLarge, h2Large, eventually_ge_atTop (2 : ℝ)]
    with Z hE hyLarge hlogZ hwR h2R hZ
  intro z hyz hz B hB
  obtain ⟨X, _, hX, hgood⟩ := hE
  let y := Z ^ θ
  let R := rowPrimeScale Z x
  let S := rowInputScale Kd Z x
  let rows := shiftIntervalPrimes (rowPrimeScale Z x)
  let I := meanSieveInputs (4 * S)
  let E := rows.filter (fun l ↦ w * l ∈ X)
  have hZpos : 0 < Z := by linarith
  have hR : 0 < R := Real.rpow_pos_of_pos hZpos x
  have hS : 0 ≤ S := by simp only [S, rowInputScale]; positivity
  have hLy : L ≤ y := (le_max_left ..).trans hyLarge
  have hy : 5 ≤ y := hL.trans hLy
  have hKlog : K ≤ Real.log y := by
    rw [← Real.log_exp K]
    exact Real.log_le_log (Real.exp_pos K) ((le_max_right ..).trans hyLarge)
  have hDlog : D + 16 ≤ Real.log y := by dsimp only [K] at hKlog; linarith
  have hlogpow : 0 ≤ (Real.log Z) ^ A := pow_nonneg (Real.log_nonneg (by linarith)) _
  have hbound : (X.card : ℝ) ≤ 2 * C * (Real.log Z) ^ A :=
    hX.trans (mul_le_mul_of_nonneg_right (by linarith) hlogpow)
  have hEcard : (E.card : ℝ) ≤ X.card := by
    refine Nat.cast_le.mpr (card_le_card_of_injOn (fun l ↦ w * l) ?_ ?_)
    · exact fun l hl ↦ (mem_filter.mp hl).2
    · exact fun a _ b _ hab ↦ Nat.eq_of_mul_eq_mul_left hw hab
  refine ⟨E, filter_subset _ _, hEcard.trans hbound, ?_⟩
  intro ℓ hℓr hℓE
  have hmX : w * ℓ ∉ X := fun h ↦ hℓE (mem_filter.mpr ⟨hℓr, h⟩)
  have hrow := hℓr
  simp only [shiftIntervalPrimes, mem_filter, mem_Icc] at hrow
  obtain ⟨⟨hℓL, hℓU⟩, hℓ⟩ := hrow
  have hℓodd : Odd ℓ := hℓ.odd_of_ne_two (by
    have : (2 : ℝ) < ℓ := h2R.trans_le ((Nat.le_ceil R).trans (Nat.cast_le.mpr hℓL))
    exact_mod_cast this.ne')
  have hmodd : Odd (w * ℓ) := hwodd.mul hℓodd
  have hℓR : (ℓ : ℝ) ≤ 2 * R :=
    (Nat.cast_le.mpr hℓU).trans (Nat.floor_le (by positivity))
  have hRℓ : (R : ℝ) ≤ ℓ := (Nat.le_ceil R).trans (Nat.cast_le.mpr hℓL)
  have hwℓ : w < ℓ := by exact_mod_cast lt_of_lt_of_le hwR hRℓ
  have hcop : Nat.Coprime w ℓ :=
    (hℓ.coprime_iff_not_dvd.mpr (fun hd ↦ absurd (Nat.le_of_dvd hw hd) (not_le.mpr hwℓ))).symm
  have hmsf : Squarefree (w * ℓ) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, hwsf, hℓ.squarefree⟩
  have hmpos : 0 < w * ℓ := Nat.mul_pos hw hℓ.pos
  -- For a surviving row, discard inputs in the exceptional square classes before and after
  -- multiplication by the row prime.
  obtain ⟨F, hFI, hFcard, hF⟩ := squareClassExceptions X I S hS hmsf
  refine ⟨F, hFI, hFcard.trans ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hX (Real.sqrt_nonneg S)
    linarith
  intro t htI htF
  have htI' := htI
  simp only [meanSieveInputs, mem_filter, mem_Icc] at htI'
  obtain ⟨⟨ht₀, ht₁⟩, htmod⟩ := htI'
  have ht : 0 < t := ht₀
  have htS : (t : ℝ) ≤ S := by
    have heq : (4 * S) / 4 = S := by ring
    rw [heq] at ht₁
    exact (Nat.cast_le.mpr ht₁).trans (Nat.floor_le hS)
  have htodd : Odd t := by
    change t % 24 = 19 at htmod
    exact Nat.odd_iff.mpr (by omega)
  have hmt₀ : 0 < w * ℓ * t := Nat.mul_pos hmpos ht
  have hmtZ : ((w * ℓ * t : ℕ) : ℝ) ≤ Z := by
    push_cast
    calc
      (w : ℝ) * ℓ * t ≤ ((w : ℝ) * (2 * R)) * S :=
        mul_le_mul (mul_le_mul_of_nonneg_left hℓR hwpos.le) htS (by positivity) (by positivity)
      _ = (w : ℝ) * Z / (2 * Kd) := by
        have hRne : rowPrimeScale Z x ≠ 0 := by
          have hpos : (0 : ℝ) < rowPrimeScale Z x := hR
          exact hpos.ne'
        simp only [S, R, rowInputScale]
        field_simp
        ring
      _ ≤ Z / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hKd) hZpos.le]
      _ ≤ Z := by linarith
  have hmZ : ((w * ℓ : ℕ) : ℝ) ≤ Z :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right (w * ℓ) ht)).trans hmtZ
  have htZ : (t : ℝ) ≤ Z := (Nat.cast_le.mpr (Nat.le_mul_of_pos_left t hmpos)).trans hmtZ
  obtain ⟨h, q, h', q', hh, hh', hhX, hh'X, hqt, hqℓt⟩ := hF t htI htF ht htS
  have hhd : h ∣ t := ⟨q ^ 2, by rw [mul_comm, hqt]⟩
  have hh'd : h' ∣ w * ℓ * t := ⟨q' ^ 2, by rw [mul_comm (b := q' ^ 2), hqℓt]⟩
  have hhpos : 0 < h := Nat.pos_of_ne_zero hh.ne_zero
  have hh'pos : 0 < h' := Nat.pos_of_ne_zero hh'.ne_zero
  have hhZ : (h : ℝ) ≤ Z := (Nat.cast_le.mpr (Nat.le_of_dvd ht hhd)).trans htZ
  have hh'Z : (h' : ℝ) ≤ Z := (Nat.cast_le.mpr (Nat.le_of_dvd hmt₀ hh'd)).trans hmtZ
  have hchars {k : ℕ} (hk : 0 < k) (hkZ : (k : ℝ) ≤ Z) (hkodd : Odd k) (hks : Squarefree k)
      (hkX : k ∉ X) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {u v : ℝ}
      (hyu : y ≤ u) (huv : u ≤ v) (hv : v ≤ z) :
      ∑ p ∈ primeBand u v, charValue (σ * k) p / p ≤ (Real.log u)⁻¹ := by
    apply sum_primeBand_div_le _ (by linarith [hy.trans hyu]) huv
    intro w hw
    exact (le_abs_self _).trans
      (hgood k hk hkZ hkodd hks hkX σ hσ u w hyu hw.1 (hw.2.trans (hv.trans hz)))
  let g (p : ℕ) := columnDensity B (w * ℓ) t y p
  let P := (primeBand y z).filter (fun p ↦ 0 < g p)
  have hg (p : ℕ) (hp : p ∈ primeBand y z) : 0 ≤ g p ∧ g p ≤ 2 / p :=
    density_bounds B (w * ℓ) t y (mem_primeBand.mp hp).1
      (by exact_mod_cast (hy.trans (mem_primeBand.mp hp).2.1 : (5 : ℝ) ≤ p))
  have hsum (u v : ℝ) (hyu : y ≤ u) (huv : u ≤ v) (hv : v ≤ z) :
      ∑ p ∈ primeBand u v, g p ≤ Real.log (Real.log v / Real.log u) / 2 + D / Real.log u := by
    apply sum_density_le hB hmt₀ hmtZ hqt hqℓt hy hyu hlogZ (hMertens u v (hLy.trans hyu) huv)
    · simpa only [one_mul] using hchars hmpos hmZ hmodd hmsf hmX 1 (Or.inl rfl) hyu huv hv
    · simpa only [neg_one_mul] using
        hchars hhpos hhZ (htodd.of_dvd_nat hhd) hh hhX (-1) (Or.inr rfl) hyu huv hv
    · simpa only [neg_one_mul] using
        hchars hh'pos hh'Z ((hmodd.mul htodd).of_dvd_nat hh'd) hh' hh'X (-1) (Or.inr rfl) hyu huv hv
  let P' := (Nat.primesBelow ⌈z⌉₊).filter (fun p : ℕ ↦ y ≤ (p : ℝ) ∧ 0 < g p)
  have hP : P' = P := by
    ext p
    simp only [P', P, primeBand, mem_filter, and_assoc]
  change Inputs.HasSieveDimension P' g (1 / 2) K ∧
    1 / 2 * Real.sqrt θ ≤ Inputs.sieveLocalProduct P' g 2 z
  rw [hP]
  refine ⟨band_has_dimension g hy hD hDlog hg hsum, ?_⟩
  rw [sieve_band_product g (fun p hp ↦ (hg p hp).1), max_eq_left (by linarith), min_self]
  have hpos : 0 < ∏ p ∈ primeBand y z, (1 - g p) := by
    apply prod_pos
    intro p hp
    have hp₅ := hy.trans (mem_primeBand.mp hp).2.1
    have hb : g p ≤ 1 / 2 := (hg p hp).2.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    linarith
  have hUpper := primeBand_inv_prod_le g hy hyz.le hD hDlog hg (hsum y z le_rfl hyz.le le_rfl)
  have hlogy := Real.log_pos (show 1 < y by linarith)
  have hratio : Real.log z / Real.log y ≤ θ⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hlogy hθ, one_mul]
    change Real.log z * θ ≤ Real.log (Z ^ θ)
    rw [Real.log_rpow hZpos, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hyz]) hz) hθ.le
  have hsqrt : Real.sqrt (Real.log z / Real.log y) ≤ (Real.sqrt θ)⁻¹ := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt hratio
  have hfactor : 1 + K / Real.log y ≤ 2 := by linarith [(div_le_one hlogy).mpr hKlog]
  have hinv : (∏ p ∈ primeBand y z, (1 - g p))⁻¹ ≤ 2 / Real.sqrt θ := by
    rw [← Real.sqrt_eq_rpow] at hUpper
    exact hUpper.trans (by
      rw [show (2 : ℝ) / Real.sqrt θ = (Real.sqrt θ)⁻¹ * 2 by ring]
      exact mul_le_mul hsqrt hfactor (by positivity) (by positivity))
  have hmul := (le_div_iff₀ (Real.sqrt_pos.mpr hθ)).mp hinv
  have hmul' := (div_le_iff₀ hpos).mp (show Real.sqrt θ / (∏ p ∈ primeBand y z, (1 - g p)) ≤ 2 by
    simpa only [div_eq_mul_inv, mul_comm (Real.sqrt θ)] using hmul)
  linarith

/-- The unrestricted dimension estimate, the case `w = 1` of `columnDimensionOn`.  This is
the form `lem:mean-sieve` used before the revision. -/
theorem columnDimension :
    ∃ K ≥ (2 : ℝ), ∃ c > (0 : ℝ), ∀ θ : ℝ, 0 < θ → θ < 1 / 10 →
      ∃ C > (0 : ℝ), ∃ A : ℕ, ∀ x : ℝ, 1 / 4 < x → x < 1 / 3 → ∀ᶠ Z : ℝ in atTop,
        ∀ z : ℝ, Z ^ θ < z → z ≤ Z → ∀ B : ℕ, IsPowerOfFour B →
          let S := rowInputScale 1 Z x
          let rows := shiftIntervalPrimes (rowPrimeScale Z x)
          let inputs := meanSieveInputs (4 * S)
          ∃ E ⊆ rows, (E.card : ℝ) ≤ C * (Real.log Z) ^ A ∧
            ∀ ℓ ∈ rows, ℓ ∉ E → ∃ F ⊆ inputs,
              (F.card : ℝ) ≤ C * Real.sqrt S * (Real.log Z) ^ A ∧
              ∀ t ∈ inputs, t ∉ F →
                let g := fun p : ℕ ↦ columnDensity B ℓ t (Z ^ θ) p
                let P := (Nat.primesBelow ⌈z⌉₊).filter
                  (fun p : ℕ ↦ Z ^ θ ≤ (p : ℝ) ∧ 0 < g p)
                Inputs.HasSieveDimension P g (1 / 2) K ∧
                  c * Real.sqrt θ ≤ Inputs.sieveLocalProduct P g 2 z := by
  obtain ⟨K, hK, c, hc, hmain⟩ := columnDimensionOn
  replace hmain := hmain 1 one_pos odd_one squarefree_one
  refine ⟨K, hK, c, hc, fun θ hθ hθ' ↦ ?_⟩
  obtain ⟨C, hC, A, hmain⟩ := hmain θ hθ hθ'
  refine ⟨C, hC, A, fun x hx hx' ↦ ?_⟩
  filter_upwards [hmain x hx hx' 1 (by norm_num)] with Z hZ
  simpa only [Nat.cast_one, one_mul] using hZ

end PartitionParityEtaPowers.Exponents
