/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Log
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Exponents.PhaseCylinder
import PartitionParityEtaPowers.Exponents.PhaseCylinders
import PartitionParityEtaPowers.ShiftObjects
import TauCeti.NumberTheory.Mertens

/-! # A power of four with many primes of each length parity -/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

open Real

private noncomputable abbrev progression (P d : ℝ) : Finset ℤ := Icc ⌈P / d⌉ ⌊2 * (P / d)⌋

/-- Second derivative in the progression parameter. Used in `eq:grid-even`. -/
private theorem sqrtPhase_second (A c : ℝ) (hA : 0 < A) {x : ℝ} (hx : x ∈ Set.Icc A (2 * A)) :
    iteratedDerivWithin 2 (fun w : ℝ ↦ c * w ^ (1 / 2 : ℝ)) (Set.Icc A (2 * A)) x =
      -c / (4 * (x * √x)) := by
  have hxpos := hA.trans_le hx.1
  have hdiff : ContDiffAt ℝ 2 (fun w : ℝ ↦ w ^ (1 / 2 : ℝ)) x :=
    contDiffAt_rpow_const (Or.inl hxpos.ne')
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    (contDiffAt_const.mul hdiff) hx, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
    iter_deriv_rpow_const]
  have hpow : x ^ (1 / 2 - (2 : ℕ) : ℝ) = (x * √x)⁻¹ := by
    rw [show (1 / 2 - (2 : ℕ) : ℝ) = -(1 + 1 / 2) by norm_num,
      rpow_neg hxpos.le, rpow_add hxpos, rpow_one, ← sqrt_eq_rpow]
  rw [hpow]
  norm_num [descPochhammer]
  ring

/-- The harmonic-weighted exponential sum is `O_b(√P)` for each frequency.
Used in `eq:grid-even`. -/
private theorem progression_exp_bound (hSecond : Inputs.SecondDerivativeExpSum)
    {b : ℝ} (hb : 0 < b) :
    ∃ K > (0 : ℝ), ∀ (P B d h : ℝ), 0 < P → b * P ≤ B → B ≤ P → 1 ≤ d → d ≤ P → 1 ≤ h →
      ‖∑ n ∈ progression P d, (fourierChar (h * (√(B * (d * (n : ℝ))) / 6)) : ℂ)‖ / h ≤
        K * √P := by
  obtain ⟨C, hC, htest⟩ := hSecond
  let v₀ := √b / 96
  have hv₀ : 0 < v₀ := by dsimp [v₀]; positivity
  refine ⟨C * (4 + (√v₀)⁻¹), by positivity, ?_⟩
  intro P B d h hP hBlo hBhi hd hdP hh
  let A := P / d
  let c := h * √(B * d) / 6
  let v := √(B / P) / 96
  let r := d * √h / √P
  let δ := v * r ^ 2
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  have hhpos : 0 < h := zero_lt_one.trans_le hh
  have hB : 0 < B := (mul_pos hb hP).trans_le hBlo
  have hA : 0 < A := div_pos hP hdpos
  have hA1 : 1 ≤ A := (le_div_iff₀ hdpos).2 (by simpa)
  have hc : 0 < c := by dsimp [c]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hvlo : v₀ ≤ v := div_le_div_of_nonneg_right
    (sqrt_le_sqrt ((le_div_iff₀ hP).2 hBlo)) (by norm_num)
  have hvhi : v ≤ 1 := by
    have h := sqrt_le_sqrt ((div_le_one hP).2 hBhi)
    rw [sqrt_one] at h
    dsimp [v]
    linarith
  have hc_eq : c / (4 * (A * √A)) = 4 * δ := by
    have hs : √(B * d) = √(B / P) * (d * √A) := by
      have he : B * d = (B / P) * (d ^ 2 * A) := by
        dsimp [A]
        field_simp
      rw [he, sqrt_mul (by positivity), sqrt_mul (sq_nonneg d), sqrt_sq hdpos.le]
    dsimp [c, δ, v, r]
    rw [hs, div_pow, mul_pow, sq_sqrt hhpos.le, sq_sqrt hP.le]
    have hAd : A * d = P := div_mul_cancel₀ P hdpos.ne'
    field_simp [hA.ne', (sqrt_pos.2 hA).ne', hP.ne']
    nlinarith only [hAd]
  have hcd : ContDiffOn ℝ 2 (fun w : ℝ ↦ c * w ^ (1 / 2 : ℝ)) (Set.Icc A (2 * A)) := by
    intro x hx
    have hdif : ContDiffAt ℝ 2 (fun w : ℝ ↦ w ^ (1 / 2 : ℝ)) x :=
      contDiffAt_rpow_const (Or.inl (hA.trans_le hx.1).ne')
    exact (contDiffAt_const.mul hdif).contDiffWithinAt
  have hsqrtδ : √δ = √v * r := by rw [show δ = v * r ^ 2 from rfl, sqrt_mul hv.le, sqrt_sq hr.le]
  have hder x (hx : x ∈ Set.Icc A (2 * A)) :
      δ ≤ |iteratedDerivWithin 2 (fun w : ℝ ↦ c * w ^ (1 / 2 : ℝ)) (Set.Icc A (2 * A)) x| ∧
      |iteratedDerivWithin 2 (fun w : ℝ ↦ c * w ^ (1 / 2 : ℝ)) (Set.Icc A (2 * A)) x| ≤ 4 * δ := by
    have hxpos := hA.trans_le hx.1
    have hsx : √x ≤ 2 * √A := by
      calc
        √x ≤ √(4 * A) := sqrt_le_sqrt (hx.2.trans (by linarith))
        _ = 2 * √A := by rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    have hlo : A * √A ≤ x * √x := mul_le_mul hx.1 (sqrt_le_sqrt hx.1) (sqrt_nonneg _) hxpos.le
    have hhi : x * √x ≤ 4 * (A * √A) := by
      calc
        _ ≤ (2 * A) * (2 * √A) := mul_le_mul hx.2 hsx (sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    rw [sqrtPhase_second A c hA hx, neg_div, abs_neg, abs_of_pos (by positivity : 0 < c / _)]
    constructor
    · calc
        δ = (4 * δ) / 4 := by ring
        _ = c / (4 * (4 * (A * √A))) := by rw [← hc_eq]; ring
        _ ≤ _ := div_le_div_of_nonneg_left hc.le (by positivity)
          (mul_le_mul_of_nonneg_left hhi (by norm_num))
    · rw [← hc_eq]
      exact div_le_div_of_nonneg_left hc.le (by positivity)
        (mul_le_mul_of_nonneg_left hlo (by norm_num))
  have ht := htest (fun w : ℝ ↦ c * w ^ (1 / 2 : ℝ)) A (2 * A) δ 4 (by linarith) hδ hcd hder
  have heq : (∑ n ∈ progression P d, (fourierChar (h * (√(B * (d * (n : ℝ))) / 6)) : ℂ)) =
      ∑ n ∈ progression P d, (fourierChar (c * (n : ℝ) ^ (1 / 2 : ℝ)) : ℂ) := by
    apply sum_congr rfl
    intro n hn
    congr 2
    rw [← sqrt_eq_rpow, ← mul_assoc, sqrt_mul (by positivity : 0 ≤ B * d)]
    dsimp [c]
    ring
  rw [heq]
  apply (div_le_iff₀ hhpos).2
  refine ht.trans ?_
  have hsqrtH : 1 ≤ √h := by simpa using sqrt_le_sqrt hh
  have hsqrtH' : √h ≤ h := by
    have hmul := mul_le_mul_of_nonneg_right hsqrtH (sqrt_nonneg h)
    rwa [one_mul, ← sq, sq_sqrt hhpos.le] at hmul
  have huv : √v ≤ 1 := by simpa using sqrt_le_sqrt hvhi
  have hmain : 4 * (2 * A - A) * √δ ≤ 4 * √P * h := by
    calc
      _ ≤ 4 * A * r := by
        rw [show 2 * A - A = A by ring, hsqrtδ]
        gcongr
        simpa using mul_le_mul_of_nonneg_right huv hr.le
      _ = 4 * √P * √h := by
        dsimp [A, r]
        field_simp [hdpos.ne', (sqrt_pos.2 hP).ne']
        exact (sq_sqrt hP.le).symm
      _ ≤ _ := by gcongr
  have hinv : (√δ)⁻¹ ≤ (√v₀)⁻¹ * √P * h := by
    have hfac : √v₀ ≤ √v * (d * √h) := by
      calc
        _ ≤ √v := sqrt_le_sqrt hvlo
        _ ≤ _ := le_mul_of_one_le_right (sqrt_nonneg _) (by
          simpa using mul_le_mul hd hsqrtH (by norm_num) hdpos.le)
    calc
      _ = √P / (√v * (d * √h)) := by rw [hsqrtδ]; dsimp [r]; field_simp
      _ ≤ √P / √v₀ := div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.2 hv₀) hfac
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_comm (√P)]
        exact le_mul_of_one_le_right (by positivity) hh
  calc
    _ ≤ C * (4 * √P * h + (√v₀)⁻¹ * √P * h) :=
      mul_le_mul_of_nonneg_left (add_le_add hmain hinv) hC.le
    _ = _ := by ring

private noncomputable abbrev rows (P : ℝ) := dyadicPrimes (fun p ↦ p ≡ 5 [MOD 24]) P

private theorem mem_rows {P : ℝ} (hP : 0 ≤ P) {p : ℕ} :
    p ∈ rows P ↔ p.Prime ∧ p ≡ 5 [MOD 24] ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := by
  simp only [rows, dyadicPrimes, shiftIntervalPrimes, mem_filter, Finset.mem_Icc,
    Nat.ceil_le, Nat.le_floor_iff (by positivity : 0 ≤ 2 * P)]
  tauto

/-- The fixed residue class supplies a positive proportion of `P / log P` rows.
Used in `eq:grid-even`. -/
private theorem rows_lower : ∀ᶠ P : ℝ in atTop, P / (32 * log P) ≤ ((rows P).card : ℝ) := by
  classical
  let s (X : ℝ) := (Finset.Ioc 0 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ 5 [MOD 24])
  let f (X : ℝ) := ∑ p ∈ s X, log p
  have hf : Tendsto (fun X : ℝ ↦ f X / X) atTop (𝓝 (1 / 8 : ℝ)) := by
    have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (a := 5) (q := 24) (by decide)
    have htot : Nat.totient 24 = 8 := by decide
    rw [htot] at h
    simpa [f, s, one_div] using h
  have htwo : Tendsto (fun P : ℝ ↦ 2 * P) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hf.eventually_lt_const (by norm_num :
    (1 / 8 : ℝ) < 7 / 48), (hf.comp htwo).eventually_const_lt (by norm_num :
    (5 / 48 : ℝ) < 1 / 8)] with P hP hhi hlo
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hlog : 0 < log P := log_pos (one_lt_two.trans_le hP)
  have hss : s P ⊆ s (2 * P) := by
    intro p hp
    simp only [s, mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by linarith))⟩, hp.2⟩
  have hsub : s (2 * P) \ s P ⊆ rows P := by
    intro p hp
    rw [mem_rows hPpos.le]
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    simp only [s, mem_filter, Finset.mem_Ioc] at h₁ h₂
    refine ⟨h₁.2.1, h₁.2.2, le_of_not_ge (fun hp' ↦ h₂ ⟨⟨h₁.1.1,
      (Nat.le_floor_iff hPpos.le).2 hp'⟩, h₁.2⟩), (Nat.le_floor_iff (by positivity)).1 h₁.1.2⟩
  have hsum : f (2 * P) - f P ≤ ∑ p ∈ rows P, log p := by
    rw [show f (2 * P) - f P = ∑ p ∈ s (2 * P) \ s P, log p by
      have h := sum_sdiff (f := fun p : ℕ ↦ log p) hss
      dsimp [f]
      linarith only [h]]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ ↦ log_nonneg (by
      exact_mod_cast ((mem_rows hPpos.le).1 hp).1.one_lt.le))
  have hlog₂ : log (2 * P) ≤ 2 * log P := by
    rw [log_mul (by norm_num) hPpos.ne']
    linarith [log_le_log zero_lt_two hP]
  have hsumhi : ∑ p ∈ rows P, log p ≤ ((rows P).card : ℝ) * (2 * log P) := by
    simpa using sum_le_sum (s := rows P) (g := fun _ ↦ 2 * log P) fun p hp ↦
      (log_le_log (by exact_mod_cast ((mem_rows hPpos.le).1 hp).1.pos)
        ((mem_rows hPpos.le).1 hp).2.2.2).trans hlog₂
  have h₁ := (div_lt_iff₀ hPpos).1 hhi
  change 5 / 48 < f (2 * P) / (2 * P) at hlo
  have h₂ := (lt_div_iff₀ (show 0 < 2 * P by positivity)).1 hlo
  apply (div_le_iff₀ (show 0 < 32 * log P by positivity)).2
  linarith only [h₁, h₂, hsum, hsumhi]

/-- The geometric list of candidate scales can be fitted below any sufficiently large cutoff.
Used in `eq:grid-even`. -/
private theorem base_scale (n : ℕ) : ∀ᶠ P : ℝ in atTop,
    ∃ B : ℕ, IsPowerOfFour B ∧ (1 / (4 * (64 : ℝ) ^ n)) * P ≤ B ∧
      (B : ℝ) ≤ P / (64 : ℝ) ^ n := by
  filter_upwards [eventually_ge_atTop ((64 : ℝ) ^ n)] with P hP
  let x := P / (64 : ℝ) ^ n
  have hx : 1 ≤ x := (le_div_iff₀ (by positivity)).2 (by simpa)
  let l := Int.log 4 x
  have hl : 0 ≤ l := (Int.zpow_le_iff_le_log (by decide : 1 < (4 : ℕ))
    (zero_lt_one.trans_le hx)).1 (by simpa using hx)
  refine ⟨4 ^ l.toNat, ⟨_, rfl⟩, ?_, ?_⟩
  · have h := Int.lt_zpow_succ_log_self (R := ℝ) (by decide : 1 < (4 : ℕ)) x
    change x < (4 : ℝ) ^ (l + 1) at h
    rw [zpow_add_one₀ (by norm_num), ← Int.toNat_of_nonneg hl, zpow_natCast] at h
    push_cast
    apply le_of_lt
    dsimp [x] at h
    have h64 : 0 < (64 : ℝ) ^ n := by positivity
    rw [one_div_mul_eq_div]
    apply (div_lt_iff₀ (show 0 < 4 * (64 : ℝ) ^ n by positivity)).2
    nlinarith only [(div_lt_iff₀ h64).1 h]
  · have h := Int.zpow_log_le_self (R := ℝ) (by decide : 1 < (4 : ℕ))
      (zero_lt_one.trans_le hx)
    change (4 : ℝ) ^ l ≤ x at h
    rw [← Int.toNat_of_nonneg hl, zpow_natCast] at h
    simpa [x] using h

private noncomputable def phaseCandidates (P B : ℝ) (E : Set ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc ⌈P⌉₊ ⌊2 * P⌋₊).filter (fun y ↦ Int.fract (√(B * (y : ℝ)) / 6) ∈ E)

private theorem mem_phaseCandidates {P B : ℝ} {E : Set ℝ} {y : ℕ} (hP : 0 ≤ P) :
    y ∈ phaseCandidates P B E ↔ P ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * P ∧
      Int.fract (√(B * (y : ℝ)) / 6) ∈ E := by
  simp only [phaseCandidates, mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (by positivity : 0 ≤ 2 * P), and_assoc]

private theorem mem_progression {P d : ℝ} {n : ℤ} :
    n ∈ progression P d ↔ P / d ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (P / d) := by
  simp only [progression, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- Count the members of the progression by the integer parameter. Used in `eq:grid-even`. -/
private theorem phaseCandidates_dvd_card {P B : ℝ} {E : Set ℝ} (hP : 0 < P)
    {d : ℕ} (hd : 0 < d) :
    letI := Classical.propDecidable
    ((phaseCandidates P B E).filter (fun y ↦ d ∣ y)).card =
      ((progression P d).filter
        (fun n : ℤ ↦ Int.fract (√(B * ((d : ℝ) * (n : ℝ))) / 6) ∈ E)).card := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  symm
  apply card_bij (fun (n : ℤ) _ ↦ d * n.toNat)
  · intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    have h := mem_progression.mp hn
    have hn₀ : 0 ≤ n := by exact_mod_cast (div_pos hP hd').le.trans h.1
    have hc : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn₀
    rw [filter_congr_decidable]
    refine mem_filter.mpr ⟨(mem_phaseCandidates hP.le).2 ⟨?_, ?_, ?_⟩, dvd_mul_right _ _⟩
    · simpa only [Nat.cast_mul, hc, mul_comm (d : ℝ)] using (div_le_iff₀ hd').1 h.1
    · rw [Nat.cast_mul, hc, mul_comm (d : ℝ), ← le_div_iff₀ hd']
      simpa only [mul_div_assoc] using h.2
    · simpa only [Nat.cast_mul, hc] using hp
  · intro n hn n' hn' he
    have hpos (w : ℤ) (hw : w ∈ progression P d) : 0 ≤ w := by
      exact_mod_cast (div_pos hP hd').le.trans (mem_progression.mp hw).1
    have h := Nat.eq_of_mul_eq_mul_left hd he
    have h₁ := hpos n (mem_filter.mp hn).1
    have h₂ := hpos n' (mem_filter.mp hn').1
    omega
  · intro y hy
    rw [filter_congr_decidable] at hy
    obtain ⟨hy, w, rfl⟩ := mem_filter.mp hy
    obtain ⟨hl, hu, hp⟩ := (mem_phaseCandidates hP.le).mp hy
    refine ⟨(w : ℤ), mem_filter.mpr ⟨mem_progression.mpr ⟨?_, ?_⟩, ?_⟩, by simp⟩
    · exact (div_le_iff₀ hd').2 (by simpa [mul_comm] using hl)
    · rw [← mul_div_assoc]
      exact (le_div_iff₀ hd').2 (by simpa [mul_comm] using hu)
    · simpa only [Nat.cast_mul, Int.cast_natCast] using hp

private theorem progression_card_estimate {P d : ℝ} (hd : 0 < d) (hPd : d ≤ P) :
    |((progression P d).card : ℝ) - P / d| ≤ 1 := by
  let A := P / d
  have hA : 1 ≤ A := (le_div_iff₀ hd).2 (by simpa)
  have h₁ := Int.le_ceil A
  have h₂ := Int.ceil_lt_add_one A
  have h₃ := Int.floor_le (2 * A)
  have h₄ := Int.lt_floor_add_one (2 * A)
  have hle : ⌈A⌉ ≤ ⌊2 * A⌋ + 1 := by exact_mod_cast (show (⌈A⌉ : ℝ) ≤ ⌊2 * A⌋ + 1 by linarith)
  have hcard : ((progression P d).card : ℝ) = (⌊2 * A⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈A⌉ ⌊2 * A⌋ hle
  rw [hcard, abs_le]
  change -(1 : ℝ) ≤ (⌊2 * A⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) - A ∧ _
  constructor <;> linarith

private theorem interval_discrepancy (hSecond : Inputs.SecondDerivativeExpSum)
    (hET : Inputs.ErdosTuranDiscrepancy) {b : ℝ} (hb : 0 < b) :
    ∃ K > (0 : ℝ), ∀ (P B : ℝ) (d : ℕ) (a z : ℝ),
      1 ≤ P → b * P ≤ B → B ≤ P → 1 ≤ d → (d : ℝ) ≤ P → 0 ≤ a → a ≤ z → z ≤ 1 →
      letI := Classical.propDecidable
      |(((phaseCandidates P B (Set.Ico a z)).filter (fun y ↦ d ∣ y)).card : ℝ) -
        (z - a) * P / d| ≤ K * P ^ (3 / 4 : ℝ) := by
  classical
  obtain ⟨C, hC, htest⟩ := progression_exp_bound hSecond hb
  obtain ⟨D, hD, hbound⟩ := hET
  refine ⟨D * (2 + C) + 1, by positivity, ?_⟩
  intro P B d a z hP hBlo hBhi hd hdP ha haz hz
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hdℝ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := zero_lt_one.trans_le hdℝ
  let I := progression P d
  let H := ⌊P ^ (1 / 4 : ℝ)⌋₊
  have hH₁ : 1 ≤ H := Nat.le_floor (by simpa using
    (Real.one_le_rpow hP (by norm_num : (0 : ℝ) ≤ 1 / 4)))
  have hHlo : P ^ (1 / 4 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hHhi : (H : ℝ) ≤ P ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hPow : P ^ (1 / 4 : ℝ) * P ^ (3 / 4 : ℝ) = P := by
    rw [← rpow_add hPpos, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, rpow_one]
  have hPow₁ : 1 ≤ P ^ (3 / 4 : ℝ) := one_le_rpow hP (by norm_num)
  have hcard := progression_card_estimate hdpos hdP
  have hcard' : (I.card : ℝ) ≤ 2 * P := by
    linarith [(abs_le.mp hcard).2, (div_le_iff₀ hdpos).2
      (show P ≤ P * d by exact le_mul_of_one_le_right hPpos.le hdℝ)]
  have hmain : (I.card : ℝ) / (H + 1 : ℕ) ≤ 2 * P ^ (3 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ 2 * P := hcard'
      _ = (2 * P ^ (3 / 4 : ℝ)) * P ^ (1 / 4 : ℝ) := by linear_combination -2 * hPow
      _ ≤ _ := by gcongr
  let x (n : ℤ) := √(B * ((d : ℝ) * (n : ℝ))) / 6
  have herr : (∑ h ∈ Finset.Icc 1 H, ‖∑ n ∈ I, (fourierChar (h * x n) : ℂ)‖ / h) ≤
      C * P ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ ∑ _h ∈ Finset.Icc 1 H, C * √P := by
        apply sum_le_sum
        intro h hh
        exact htest P B d h hPpos hBlo hBhi hdℝ hdP (by exact_mod_cast (Finset.mem_Icc.mp hh).1)
      _ = (H : ℝ) * (C * √P) := by simp [Nat.card_Icc]
      _ ≤ P ^ (1 / 4 : ℝ) * (C * √P) := by gcongr
      _ = _ := by
        rw [sqrt_eq_rpow, mul_comm (P ^ (1 / 4 : ℝ)), mul_assoc, ← rpow_add hPpos]
        norm_num
  have hET' := hbound I x H a z hH₁ ha haz hz
  rw [phaseCandidates_dvd_card hPpos (show 0 < d by omega)]
  rw [filter_congr_decidable]
  change |((I.filter fun n ↦ Int.fract (x n) ∈ Set.Ico a z).card : ℝ) - (z - a) * P / d| ≤ _
  have hdiff : |I.card * (z - a) - (z - a) * P / d| ≤ P ^ (3 / 4 : ℝ) := by
    rw [mul_div_assoc, mul_comm (z - a), ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr haz)]
    exact (mul_le_mul (show |(I.card : ℝ) - P / d| ≤ 1 from hcard) (by linarith : z - a ≤ 1)
      (sub_nonneg.mpr haz) zero_le_one).trans (by simpa using hPow₁)
  calc
    _ ≤ |((I.filter fun i ↦ Int.fract (x i) ∈ Set.Ico a z).card : ℝ) - I.card * (z - a)| +
        |I.card * (z - a) - (z - a) * P / d| := abs_sub_le _ _ _
    _ ≤ D * (2 * P ^ (3 / 4 : ℝ) + C * P ^ (3 / 4 : ℝ)) + P ^ (3 / 4 : ℝ) :=
      add_le_add (hET'.trans (mul_le_mul_of_nonneg_left (add_le_add hmain herr) hD.le)) hdiff
    _ = _ := by ring

private noncomputable abbrev sievePrimes (z : ℝ) := Nat.primesBelow ⌈z⌉₊
private noncomputable abbrev density (p : ℕ) : ℝ := (p : ℝ)⁻¹
private noncomputable abbrev mertensProd (z : ℝ) : ℝ :=
  ∏ p ∈ sievePrimes z, (1 - density p)⁻¹

private theorem mem_sievePrimes {p : ℕ} {z : ℝ} : p ∈ sievePrimes z ↔ (p : ℝ) < z ∧ p.Prime := by
  rw [sievePrimes, Nat.mem_primesBelow, Nat.lt_ceil]

private theorem prime_factor_bounds {p : ℕ} (hp : p.Prime) :
    0 < density p ∧ density p < 1 ∧ 1 ≤ (1 - density p)⁻¹ := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < density p := inv_pos.mpr (zero_lt_one.trans hp')
  have hlt : density p < 1 := inv_lt_one_of_one_lt₀ hp'
  exact ⟨hpos, hlt, one_le_inv₀ (sub_pos.mpr hlt) |>.2 (by linarith)⟩

private theorem mertensProd_ge_one (z : ℝ) : 1 ≤ mertensProd z :=
  one_le_prod₀ fun _ hp ↦ (prime_factor_bounds (mem_sievePrimes.mp hp).2).2.2

/-- Mertens's bounded-error estimate is unchanged by using strict cutoffs.
Used in `eq:grid-even`. -/
private theorem mertensProd_approx : ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ x ≥ (2 : ℝ),
    a * log x ≤ mertensProd x + D ∧ mertensProd x ≤ a * log x + D := by
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_prod_primesLE_one_sub_inv_inv_sub_exp_mul_log_le
  let a := exp eulerMascheroniConstant
  let D := |C| + a * log 4 + 1
  have ha : 0 < a := exp_pos _
  have hlog₄ : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨a, D, ha, hD, fun x hx ↦ ⟨?_, ?_⟩⟩
  · by_cases hx₄ : 4 ≤ x
    · have hx₂ : 2 ≤ x / 2 := by linarith
      have h := (abs_le.mp (hC (x / 2) hx₂)).1
      change -C ≤ _ - a * log (x / 2) at h
      have hprod : (∏ p ∈ Nat.primesLE ⌊x / 2⌋₊, (1 - density p)⁻¹) ≤ mertensProd x := by
        apply prod_le_prod_of_subset_of_one_le₀
        · intro p hp
          have hp' := Nat.mem_primesLE.mp hp
          have hpx := (Nat.le_floor_iff (by positivity : 0 ≤ x / 2)).1 hp'.1
          exact mem_sievePrimes.mpr ⟨hpx.trans_lt (by linarith), hp'.2⟩
        · intro p hp
          exact zero_le_one.trans (prime_factor_bounds (Nat.prime_of_mem_primesLE hp)).2.2
        · intro p hp _
          exact (prime_factor_bounds (mem_sievePrimes.mp hp).2).2.2
      rw [log_div (by positivity) (by norm_num)] at h
      have hl : a * log 2 ≤ a * log 4 :=
        mul_le_mul_of_nonneg_left (log_le_log zero_lt_two (by norm_num)) ha.le
      dsimp [D]
      linarith only [h, hprod, hl, le_abs_self C]
    · have hl := mul_le_mul_of_nonneg_left (log_le_log (by positivity : 0 < x)
        (le_of_not_ge hx₄)) ha.le
      dsimp [D]
      linarith only [hl, mertensProd_ge_one x, abs_nonneg C]
  · have hxpos : 0 < x := by linarith
    have hprod : mertensProd x ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - density p)⁻¹ := by
      apply prod_le_prod_of_subset_of_one_le₀
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (mem_sievePrimes.mp hp).1.le,
          (mem_sievePrimes.mp hp).2⟩
      · intro p hp
        exact zero_le_one.trans (prime_factor_bounds (mem_sievePrimes.mp hp).2).2.2
      · intro p hp _
        exact (prime_factor_bounds (Nat.prime_of_mem_primesLE hp)).2.2
    have h := (abs_le.mp (hC x hx)).2
    change _ - a * log x ≤ C at h
    dsimp [D]
    linarith only [hprod, h, le_abs_self C, mul_nonneg ha.le hlog₄]

/-- The dimension-one hypothesis is uniform in the finite set of sieving primes.
Used in `eq:grid-even`. -/
private theorem linear_sieve_products : ∃ K M : ℝ, 2 ≤ K ∧ 0 < M ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Inputs.HasSieveDimension S density 1 K) ∧
    (∀ z ≥ 2, Inputs.sieveLocalProduct (sievePrimes z) density 2 z ≤ M / log z) := by
  obtain ⟨a, D, ha, hD, happrox⟩ := mertensProd_approx
  let M := (1 + D) / a
  have hM : 0 < M := by dsimp [M]; positivity
  let K := max 2 (2 * D * M)
  have hlower (x : ℝ) (hx : 2 ≤ x) : log x ≤ M * mertensProd x := by
    rw [show M * mertensProd x = ((1 + D) * mertensProd x) / a by dsimp [M]; ring]
    apply (le_div_iff₀ ha).2
    linarith only [(happrox x hx).1, mul_le_mul_of_nonneg_left (mertensProd_ge_one x) hD.le]
  refine ⟨K, M, le_max_left _ _, hM, ?_, ?_⟩
  · intro S hS w z hw hwz
    have hlogw := log_pos (one_lt_two.trans_le hw)
    have hlogz := log_pos (one_lt_two.trans (hw.trans_lt hwz))
    have hmpos : 0 < mertensProd w := zero_lt_one.trans_le (mertensProd_ge_one _)
    let V := (sievePrimes z).filter (fun p : ℕ ↦ ¬ (p : ℝ) < w)
    have hpart : (sievePrimes z).filter (fun p : ℕ ↦ (p : ℝ) < w) = sievePrimes w := by
      ext p
      simp only [mem_filter, mem_sievePrimes]
      constructor
      · rintro ⟨⟨_, hp⟩, hlt⟩; exact ⟨hlt, hp⟩
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hlt.trans hwz, hp⟩, hlt⟩
    have hV : (∏ p ∈ V, (1 - density p)⁻¹) = mertensProd z / mertensProd w := by
      have he := prod_filter_mul_prod_filter_not (sievePrimes z) (fun p : ℕ ↦ (p : ℝ) < w)
        (fun p ↦ (1 - density p)⁻¹)
      rw [hpart] at he
      exact (eq_div_iff hmpos.ne').2 (by simpa [V, mul_comm] using he)
    have hsub : S.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) ⊆ V := by
      intro p hp
      obtain ⟨hpS, hpw, hpz⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_sievePrimes.mpr ⟨hpz, hS p hpS⟩, not_lt_of_ge hpw⟩
    rw [Inputs.sieveLocalProduct, ← prod_inv_distrib, rpow_one]
    refine (prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_).trans (hV.le.trans ?_)
    · intro p hp
      exact zero_le_one.trans (prime_factor_bounds (hS _ (mem_filter.mp hp).1)).2.2
    · intro p hp _
      exact (prime_factor_bounds (mem_sievePrimes.mp (mem_filter.mp hp).1).2).2.2
    have hr : 1 ≤ log z / log w := (one_le_div hlogw).2
      (log_le_log (by linarith) hwz.le)
    have hratio : (log z / log w) * (a * log w) = a * log z := by field_simp
    have htop : mertensProd z ≤ (log z / log w) * (mertensProd w + 2 * D) := by
      have h₁ := mul_le_mul_of_nonneg_left (happrox w hw).1 (by positivity : 0 ≤ log z / log w)
      have h₂ := mul_le_mul_of_nonneg_left hr hD.le
      rw [hratio] at h₁
      linarith only [h₁, h₂, (happrox z (hw.trans hwz.le)).2]
    have her : 2 * D / mertensProd w ≤ K / log w := by
      apply (le_div_iff₀ hlogw).2
      rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]
      calc
        _ ≤ (2 * D) * (M * mertensProd w) := mul_le_mul_of_nonneg_left (hlower w hw) (by positivity)
        _ = (2 * D * M) * mertensProd w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hmpos.le
    calc
      _ ≤ (log z / log w) * (1 + 2 * D / mertensProd w) := by
        apply (div_le_iff₀ hmpos).2
        convert htop using 1
        field_simp
      _ ≤ _ := by gcongr
  · intro z hz
    have hfilter : (sievePrimes z).filter (fun p : ℕ ↦ 2 ≤ (p : ℝ) ∧ (p : ℝ) < z) =
        sievePrimes z := by
      apply filter_eq_self.mpr
      intro p hp
      have h := mem_sievePrimes.mp hp
      exact ⟨by exact_mod_cast h.2.two_le, h.1⟩
    rw [Inputs.sieveLocalProduct, hfilter, ← inv_inv (∏ p ∈ sievePrimes z, (1 - density p)),
      ← prod_inv_distrib]
    have hp : 0 < mertensProd z := zero_lt_one.trans_le (mertensProd_ge_one _)
    have hlog : 0 < log z := log_pos (one_lt_two.trans_le hz)
    rw [inv_eq_one_div, div_le_div_iff₀ hp hlog, one_mul]
    exact hlower z hz

private theorem cylinder_intervals {n : ℕ} (a : Fin (n + 1) → Bool) :
    ∃ I : Finset (ℝ × ℝ), I.card ≤ 6 * 8 ^ n ∧
      (∀ v ∈ I, 0 ≤ v.1 ∧ v.1 < v.2 ∧ v.2 ≤ 1) ∧
      (↑I : Set (ℝ × ℝ)).PairwiseDisjoint (fun v ↦ Set.Ico v.1 v.2) ∧
      phaseCylinder a = ⋃ v ∈ (I : Set (ℝ × ℝ)), Set.Ico v.1 v.2 ∧
      volume.real (phaseCylinder a) = ∑ v ∈ I, (v.2 - v.1) := by
  obtain ⟨⟨I, hcard, hlen, hdis, heq⟩, _, _⟩ := phaseCylinders (n + 1) (by omega) a
  have hdis' : (↑I : Set (ℝ × ℝ)).PairwiseDisjoint (fun v ↦ Set.Ico v.1 v.2) :=
    fun _ h₁ _ h₂ hne ↦ hdis _ h₁ _ h₂ hne
  have hI (v : ℝ × ℝ) (hv : v ∈ I) : Set.Ico v.1 v.2 ⊆ Set.Ico 0 1 := by
    intro x hx
    have h : x ∈ phaseCylinder a := heq.symm ▸ mem_iUnion₂.mpr ⟨v, hv, hx⟩
    exact h.1
  refine ⟨I, by simpa using hcard, ?_, hdis', heq, ?_⟩
  · intro v hv
    have hleft := hI v hv ⟨le_rfl, hlen v hv⟩
    refine ⟨hleft.1, hlen v hv, le_of_not_gt fun h ↦ ?_⟩
    exact (lt_irrefl 1) (hI v hv ⟨hleft.2.le, h⟩).2
  · rw [heq]
    refine (measureReal_biUnion_finset (μ := volume) (s := I) (f := fun v ↦ Set.Ico v.1 v.2)
      hdis' (fun _ _ ↦ measurableSet_Ico) (fun v _ ↦ by simp [Real.volume_Ico])).trans ?_
    exact sum_congr rfl fun v hv ↦ Real.volume_real_Ico_of_le (hlen v hv).le

private theorem cylinder_empty_or_pos {n : ℕ} (a : Fin (n + 1) → Bool) :
    phaseCylinder a = ∅ ∨ 0 < volume.real (phaseCylinder a) := by
  obtain ⟨I, _, hlen, _, heq, hvol⟩ := cylinder_intervals a
  rcases I.eq_empty_or_nonempty with hI | hI
  · exact Or.inl (by simp [heq, hI])
  · exact Or.inr (hvol.symm ▸ sum_pos (fun _ hv ↦ sub_pos.mpr (hlen _ hv).2.1) hI)

private theorem cylinder_discrepancy (hSecond : Inputs.SecondDerivativeExpSum)
    (hET : Inputs.ErdosTuranDiscrepancy) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ D > (0 : ℝ), ∀ (P B : ℝ) (d : ℕ) (a : Fin (n + 1) → Bool),
      1 ≤ P → b * P ≤ B → B ≤ P → 1 ≤ d → (d : ℝ) ≤ P →
      letI := Classical.propDecidable
      |(((phaseCandidates P B (phaseCylinder a)).filter (fun y ↦ d ∣ y)).card : ℝ) -
        volume.real (phaseCylinder a) * P / d| ≤ D * P ^ (3 / 4 : ℝ) := by
  classical
  obtain ⟨C, hC, hbound⟩ := interval_discrepancy hSecond hET hb
  refine ⟨(6 * (8 : ℝ) ^ n) * C, by positivity, ?_⟩
  intro P B d a hP hBlo hBhi hd hdP
  obtain ⟨I, hcard, hlen, hdis, hEq, hvol⟩ := cylinder_intervals a
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  let F (v : ℝ × ℝ) := (phaseCandidates P B (Set.Ico v.1 v.2)).filter fun y ↦ d ∣ y
  have he : (phaseCandidates P B (phaseCylinder a)).filter (fun y ↦ d ∣ y) = I.biUnion F := by
    ext y
    rw [Finset.mem_biUnion, mem_filter, mem_phaseCandidates hP₀]
    constructor
    · rintro ⟨⟨hlo, hhi, hG⟩, hdvd⟩
      rw [hEq] at hG
      obtain ⟨v, hv, hphase⟩ := mem_iUnion₂.mp hG
      exact ⟨v, hv, mem_filter.mpr ⟨(mem_phaseCandidates hP₀).2 ⟨hlo, hhi, hphase⟩, hdvd⟩⟩
    · rintro ⟨v, hv, hp⟩
      obtain ⟨hp, hdvd⟩ := mem_filter.mp hp
      obtain ⟨hlo, hhi, hphase⟩ := (mem_phaseCandidates hP₀).1 hp
      exact ⟨⟨hlo, hhi, hEq.symm ▸ mem_iUnion₂.mpr ⟨v, hv, hphase⟩⟩, hdvd⟩
  have hDis : (I : Set (ℝ × ℝ)).PairwiseDisjoint F := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have get (u : ℝ × ℝ) (hu : p ∈ F u) : Int.fract (√(B * (p : ℝ)) / 6) ∈ Set.Ico u.1 u.2 := by
      have hp : p ∈ phaseCandidates P B (Set.Ico u.1 u.2) := filter_subset _ _ hu
      exact ((mem_phaseCandidates hP₀).1 hp).2.2
    exact Set.disjoint_left.mp (hdis hv hw hne) (get _ hp) (get _ hp')
  rw [filter_congr_decidable, he, card_biUnion hDis, Nat.cast_sum, hvol,
    sum_mul, sum_div, ← sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ I, |((F v).card : ℝ) - (v.2 - v.1) * P / d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ I, C * P ^ (3 / 4 : ℝ) := by
      apply sum_le_sum
      intro v hv
      have h := hbound P B d v.1 v.2 hP hBlo hBhi hd hdP
        (hlen v hv).1 (hlen v hv).2.1.le (hlen v hv).2.2
      rw [filter_congr_decidable] at h
      exact h
    _ = (I.card : ℝ) * (C * P ^ (3 / 4 : ℝ)) := by simp
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard

private noncomputable def rowPhase (P B : ℝ) (E : Set ℝ) : Finset ℕ := by
  classical
  exact (rows P).filter (fun p ↦ Int.fract (√(B * (p : ℝ)) / 6) ∈ E)

private theorem sievePrimeProduct_eq (z : ℝ) :
    Inputs.sievePrimeProduct (sievePrimes z) z = ∏ p ∈ sievePrimes z, p := by
  rw [Inputs.sievePrimeProduct, filter_eq_self.mpr (fun _ hp ↦ (mem_sievePrimes.mp hp).1)]

private theorem phase_survivors {P B z : ℝ} {E : Set ℝ} (hP : 0 ≤ P) (hz : z ≤ P) :
    (rowPhase P B E).card ≤ Inputs.siftedCard (phaseCandidates P B E) (sievePrimes z) z := by
  classical
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hphase⟩ := mem_filter.mp (show p ∈ (rows P).filter _ from hp)
  obtain ⟨hpp, _, hlo, hhi⟩ := (mem_rows hP).mp hp
  rw [mem_filter]
  refine ⟨(mem_phaseCandidates hP).2 ⟨hlo, hhi, hphase⟩, ?_⟩
  rw [sievePrimeProduct_eq]
  refine Nat.Coprime.prod_right fun q hq ↦ hpp.coprime_iff_not_dvd.2 fun h ↦ ?_
  have hlt : (q : ℝ) < p := (mem_sievePrimes.mp hq).1.trans_le (hz.trans hlo)
  exact (not_le_of_gt (show q < p by exact_mod_cast hlt))
    (Nat.le_of_dvd (mem_sievePrimes.mp hq).2.pos h)

private theorem sieveRemainder_bound {P B D : ℝ} {E : Set ℝ} (hP : 1 ≤ P) (hD : 0 ≤ D)
    (hrem : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ P →
      letI := Classical.propDecidable
      |(((phaseCandidates P B E).filter (fun y ↦ d ∣ y)).card : ℝ) -
        volume.real E * P / d| ≤ D * P ^ (3 / 4 : ℝ)) :
    Inputs.sieveRemainderSum (phaseCandidates P B E) (sievePrimes (P ^ (1 / 20 : ℝ))) density
      (volume.real E * P) ((P ^ (1 / 20 : ℝ)) ^ 2) (P ^ (1 / 20 : ℝ)) ≤
        2 * D * P ^ (17 / 20 : ℝ) := by
  classical
  let z := P ^ (1 / 20 : ℝ)
  let Q := (Inputs.sievePrimeProduct (sievePrimes z) z).divisors.filter
    (fun d : ℕ ↦ (d : ℝ) < z ^ 2)
  have hz₂ : z ^ 2 = P ^ (1 / 10 : ℝ) := by
    dsimp [z]
    rw [← rpow_natCast, ← rpow_mul (zero_le_one.trans hP)]
    norm_num
  have hQcard : (Q.card : ℝ) ≤ 2 * z ^ 2 := by
    have hQsub : Q ⊆ range ⌈z ^ 2⌉₊ := fun d hd ↦ mem_range.mpr
      (Nat.lt_ceil.mpr (mem_filter.mp hd).2)
    have hcard : Q.card ≤ ⌈z ^ 2⌉₊ := by simpa using Finset.card_le_card hQsub
    have hcard' : (Q.card : ℝ) ≤ ⌈z ^ 2⌉₊ := by exact_mod_cast hcard
    have hzge : 1 ≤ z ^ 2 := by rw [hz₂]; exact one_le_rpow hP (by norm_num)
    linarith [Nat.ceil_lt_add_one (sq_nonneg z)]
  have hsf : Squarefree (Inputs.sievePrimeProduct (sievePrimes z) z) := by
    rw [sievePrimeProduct_eq]
    have hp := Nat.primeFactors_prod (s := sievePrimes z) (fun _ h ↦ (mem_sievePrimes.mp h).2)
    simpa only [hp] using Nat.squarefree_prod_primeFactors (∏ p ∈ sievePrimes z, p)
  change (∑ d ∈ Q, |(((phaseCandidates P B E).filter _).card : ℝ) - _|) ≤ _
  calc
    _ ≤ ∑ _d ∈ Q, D * P ^ (3 / 4 : ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdiv, hlt⟩ := mem_filter.mp hd
      have hdf := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hdiv) hsf
      have hdc : (d : ℝ) ≤ P := by
        have hzle : z ^ 2 ≤ P := by
          rw [hz₂]
          exact (rpow_le_rpow_of_exponent_le hP (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq
            (rpow_one P)
        exact hlt.le.trans hzle
      have hprod : (∏ p ∈ d.primeFactors, density p) = (d : ℝ)⁻¹ := by
        change (∏ p ∈ d.primeFactors, ((p : ℝ)⁻¹)) = (d : ℝ)⁻¹
        rw [prod_inv_distrib (f := fun p : ℕ ↦ (p : ℝ)), ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hdf]
      rw [hprod, ← div_eq_mul_inv]
      have h := hrem d (Nat.pos_of_mem_divisors hdiv) hdc
      rw [filter_congr_decidable] at h
      exact h
    _ = (Q.card : ℝ) * (D * P ^ (3 / 4 : ℝ)) := by simp
    _ ≤ (2 * z ^ 2) * (D * P ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hQcard (by positivity)
    _ = _ := by
      rw [hz₂, show (2 * P ^ (1 / 10 : ℝ)) * (D * P ^ (3 / 4 : ℝ)) =
        2 * D * (P ^ (1 / 10 : ℝ) * P ^ (3 / 4 : ℝ)) by ring,
        ← rpow_add (zero_lt_one.trans_le hP)]
      norm_num

/-- The constant of the main term is independent of the word length. Used in `eq:grid-even`. -/
private theorem phase_prime_upper (hSecond : Inputs.SecondDerivativeExpSum)
    (hET : Inputs.ErdosTuranDiscrepancy) (hSieve : Inputs.MatomakiLinearUpperSieve) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (b : ℝ), 0 < b → ∀ᶠ P : ℝ in atTop,
      ∀ (B : ℝ), b * P ≤ B → B ≤ P → ∀ a : Fin (n + 1) → Bool,
        ((rowPhase P B (phaseCylinder a)).card : ℝ) ≤
          C * volume.real (phaseCylinder a) * P / log P + P / (128 * log P) := by
  obtain ⟨K, M, hK, hM, hdim, hprod⟩ := linear_sieve_products
  obtain ⟨C, hC, z₀, hz₀, hsieve⟩ := hSieve K hK
  refine ⟨20 * C * M, by positivity, fun n b hb ↦ ?_⟩
  obtain ⟨D, hD, hdisc⟩ := cylinder_discrepancy hSecond hET n hb
  have hword : ∀ᶠ P : ℝ in atTop, ∀ a : Fin (n + 1) → Bool,
      phaseCylinder a = ∅ ∨ 1 < volume.real (phaseCylinder a) * P := by
    refine eventually_all.2 fun a ↦ ?_
    rcases cylinder_empty_or_pos a with h | h
    · exact Eventually.of_forall fun _ ↦ Or.inl h
    · filter_upwards [eventually_gt_atTop (1 / volume.real (phaseCylinder a))] with P hP
      exact Or.inr ((div_lt_iff₀ h).1 hP |>.trans_eq (mul_comm _ _))
  have hlog : ∀ᶠ P : ℝ in atTop, log P ≤ (1 / (128 * (C * (2 * D)))) * P ^ (3 / 20 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (r := (3 / 20 : ℝ)) (by norm_num)).def
      (show (0 : ℝ) < 1 / (128 * (C * (2 * D))) by positivity)
    filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with P hP hP₂
    have hnonneg : 0 ≤ P ^ (3 / 20 : ℝ) := rpow_nonneg (by linarith) _
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hP)
  have hzEv := (tendsto_rpow_atTop (y := (1 / 20 : ℝ)) (by norm_num)).eventually_ge_atTop z₀
  filter_upwards [eventually_ge_atTop (2 : ℝ), hword, hlog, hzEv] with P hP hword hlog hz
  intro B hBlo hBhi a
  let E := phaseCylinder a
  have hPpos : 0 < P := by linarith
  have hP₁ : 1 ≤ P := by linarith
  have hlogpos : 0 < log P := log_pos (by linarith)
  rcases hword a with hE | hX
  · have he : rowPhase P B E = ∅ := by simp [rowPhase, E, hE]
    rw [show phaseCylinder a = E from rfl, he, Finset.card_empty, Nat.cast_zero]
    positivity
  let z := P ^ (1 / 20 : ℝ)
  let X := volume.real E * P
  let A := phaseCandidates P B E
  have hzle : z ≤ P := by
    exact (rpow_le_rpow_of_exponent_le hP₁ (by norm_num : (1 / 20 : ℝ) ≤ 1)).trans_eq (rpow_one P)
  have hpg p (hp : p ∈ sievePrimes z) := (mem_sievePrimes.mp hp).2
  have hrs := sieveRemainder_bound (E := E) hP₁ hD.le
    (fun d hd hdP ↦ hdisc P B d a hP₁ hBlo hBhi hd hdP)
  have hupper := hsieve A (sievePrimes z) density X z hX hz
    (fun p hp ↦ let ⟨hpos, hlt, _⟩ := prime_factor_bounds (hpg p hp); ⟨hpg p hp, hpos, hlt⟩)
    (hdim _ hpg)
  have hV : Inputs.sieveLocalProduct (sievePrimes z) density 2 z ≤ 20 * M / log P := by
    refine (hprod z (hz₀.trans hz)).trans_eq ?_
    dsimp [z]
    rw [log_rpow hPpos]
    ring
  have herr : C * (2 * D * P ^ (17 / 20 : ℝ)) ≤ P / (128 * log P) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 128 * (C * (2 * D)) * P ^ (17 / 20 : ℝ) by
      positivity)
    have hP' : P ^ (17 / 20 : ℝ) * P ^ (3 / 20 : ℝ) = P := by
      rw [← rpow_add hPpos, show (17 / 20 + 3 / 20 : ℝ) = 1 by norm_num, rpow_one]
    calc
      _ ≤ (128 * (C * (2 * D)) * P ^ (17 / 20 : ℝ)) *
          ((1 / (128 * (C * (2 * D)))) * P ^ (3 / 20 : ℝ)) := by convert h using 1; ring
      _ = _ := by field_simp; nlinarith only [hP']
  calc
    _ ≤ (Inputs.siftedCard A (sievePrimes z) z : ℝ) := by
      exact_mod_cast phase_survivors (B := B) (E := E) hPpos.le hzle
    _ ≤ _ := hupper
    _ ≤ C * (X * (20 * M / log P) + 2 * D * P ^ (17 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hV (by dsimp [X]; positivity)) hrs) hC.le
    _ ≤ _ := by
      rw [mul_add]
      convert add_le_add (le_refl (C * (X * (20 * M / log P)))) herr using 1
      dsimp [X, E]
      ring

/-- A power of four with many primes of each length parity (`lem:grid`). -/
@[blueprint "lem_balanced_lengths"]
theorem balancedLengths
    (hSecond : Inputs.SecondDerivativeExpSum) (hET : Inputs.ErdosTuranDiscrepancy)
    (hSieve : Inputs.MatomakiLinearUpperSieve) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∀ᶠ P : ℝ in atTop,
      ∃ B : ℕ, IsPowerOfFour B ∧ c' * P ≤ B ∧ (B : ℝ) ≤ P ∧
        ∀ j : ZMod 2, c * P / Real.log P ≤
          (((dyadicPrimes (fun ℓ ↦ ℓ ≡ 5 [MOD 24]) P).filter fun ℓ ↦
            ((squareShiftRoots 1 (B * ℓ) 1).card : ZMod 2) = j).card : ℝ) := by
  classical
  obtain ⟨C, hC, hprime⟩ := phase_prime_upper hSecond hET hSieve
  have hdec : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num)).mono_right nhdsWithin_le_nhds
  obtain ⟨n, hn⟩ := (hdec.eventually_lt_const (show 0 < 1 / (128 * C) by positivity)).exists
  have hn' : C * (3 / 4 : ℝ) ^ n < 1 / 128 := by
    have h := (lt_div_iff₀ (show 0 < 128 * C by positivity)).1 hn
    nlinarith only [h]
  let b := 1 / (4 * (64 : ℝ) ^ n)
  let c := 1 / (64 * ((n : ℝ) + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, b, hb, ?_⟩
  filter_upwards [hprime n b hb, base_scale n, rows_lower, eventually_ge_atTop (2 : ℝ)]
    with P hprime hbase hrows hP
  obtain ⟨B, ⟨t, rfl⟩, hBlo, hBhi⟩ := hbase
  let B₀ : ℕ := 4 ^ t
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hBs : IsSquare B₀ := ⟨2 ^ t, by dsimp [B₀]; rw [← mul_pow]; norm_num⟩
  let S := rows P
  let B (i : Fin (n + 1)) : ℕ := 64 ^ i.val * B₀
  let parity (i : Fin (n + 1)) (p : ℕ) : ZMod 2 := (squareShiftRoots 1 (B i * p) 1).card
  let cut := (S.card : ℝ) / (2 * ((n : ℝ) + 1))
  have hlog : 0 < log P := log_pos (by linarith)
  have hPpos : 0 < P := by linarith
  have hBhi' : (B₀ : ℝ) ≤ P := hBhi.trans (div_le_self hPpos.le (one_le_pow₀ (by norm_num)))
  have hhalf (a : Fin (n + 1) → Bool) :
      ((rowPhase P B₀ (phaseCylinder a)).card : ℝ) ≤ (S.card : ℝ) / 2 := by
    have hlen : volume.real (phaseCylinder a) ≤ (3 / 4 : ℝ) ^ n := by
      simpa using (phaseCylinders (n + 1) (by omega) a).2.1
    have h₁ := hprime B₀ hBlo hBhi' a
    have h₂ : C * volume.real (phaseCylinder a) ≤ 1 / 128 :=
      (mul_le_mul_of_nonneg_left hlen hC.le).trans hn'.le
    have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hPpos.le) hlog.le
    have h₄ : P / (64 * log P) ≤ (S.card : ℝ) / 2 := by
      convert div_le_div_of_nonneg_right hrows (by norm_num : (0 : ℝ) ≤ 2) using 1
      ring
    calc
      _ ≤ 1 / 128 * P / log P + P / (128 * log P) := h₁.trans (add_le_add_left h₃ _)
      _ = P / (64 * log P) := by ring
      _ ≤ _ := h₄
  have hbalanced : ∃ i : Fin (n + 1), ∀ j : ZMod 2,
      cut ≤ ((S.filter fun p ↦ parity i p = j).card : ℝ) := by
    by_contra! h
    choose j hj using h
    let bad (i : Fin (n + 1)) := S.filter fun p ↦ parity i p = j i
    let U := (univ : Finset (Fin (n + 1))).biUnion bad
    let a (i : Fin (n + 1)) := decide (j i = 0)
    have hU : U ⊆ S := fun p hp ↦ by
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      exact filter_subset _ _ hpi
    have hUcard : (U.card : ℝ) < (S.card : ℝ) / 2 := by
      calc
        _ ≤ ∑ i : Fin (n + 1), ((bad i).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ < ∑ _i : Fin (n + 1), cut := sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ hj i)
        _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
                    Nat.cast_one]; dsimp [cut]; field_simp
    have hsub : S \ U ⊆ rowPhase P B₀ (phaseCylinder a) := by
      intro p hp
      obtain ⟨hpS, hpU⟩ := mem_sdiff.mp hp
      have hpprime := ((mem_rows hPpos.le).1 hpS).1
      have hpnot (i : Fin (n + 1)) : parity i p ≠ j i := fun hi ↦
        hpU (Finset.mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hpS, hi⟩⟩)
      have hpbit (x y : ZMod 2) (hxy : x ≠ y) : y = 0 ↔ x = 1 :=
        (show ∀ x y : ZMod 2, x ≠ y → (y = 0 ↔ x = 1) by decide) x y hxy
      have hphase := (phaseCylinders (n + 1) (by omega) a).2.2 B₀ p hB₀ hBs hpprime
      change p ∈ (rows P).filter _
      refine mem_filter.mpr ⟨hpS, ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun i ↦ ?_⟩⟩
      exact (show a i = true ↔ j i = 0 by simp [a]).trans ((hpbit _ _ (hpnot i)).trans
        (ZMod.natCast_eq_one_iff_odd.trans (hphase i)))
    have hcard := card_sdiff_add_card_eq_card hU
    have hcard' : ((S \ U).card : ℝ) + U.card = S.card := by exact_mod_cast hcard
    have hle : ((S \ U).card : ℝ) ≤ ((rowPhase P B₀ (phaseCylinder a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith only [hUcard, hcard', hle, hhalf a]
  obtain ⟨i, hi⟩ := hbalanced
  refine ⟨B i, ⟨3 * i.val + t, ?_⟩, ?_, ?_, ?_⟩
  · dsimp [B, B₀]
    rw [pow_add, pow_mul]
    norm_num
  · exact hBlo.trans (by
      dsimp [B]
      push_cast
      have hpow : 1 ≤ (64 : ℝ) ^ i.val := one_le_pow₀ (by norm_num)
      simpa [B₀] using le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (B₀ : ℝ)) hpow)
  · have hpow : (64 : ℝ) ^ i.val ≤ (64 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) (Nat.le_of_lt_succ i.isLt)
    calc
      (B i : ℝ) = (64 : ℝ) ^ i.val * (B₀ : ℝ) := by dsimp [B]; push_cast; rfl
      _ ≤ (64 : ℝ) ^ n * (P / (64 : ℝ) ^ n) := mul_le_mul hpow hBhi (by positivity) (by positivity)
      _ = P := mul_div_cancel₀ _ (by positivity)
  · intro j
    refine le_trans ?_ (hi j)
    have h := div_le_div_of_nonneg_right hrows (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)
    convert h using 1
    dsimp [c]
    field_simp
    norm_num

end PartitionParityEtaPowers.Exponents
