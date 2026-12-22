/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.Rows.Objects
public import PartitionParityEtaPowers.ShiftObjects

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Rows.Discrepancy
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveShiftSetMax

/-! # Uniform sign tests in two independent auxiliary primes -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

private theorem mem_dyadic_bounds {F : ℕ → Prop} {V : ℝ} {n : ℕ}
    (hn : n ∈ dyadicPrimes F V) : n.Prime ∧ V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V ∧ F n := by
  classical
  obtain ⟨hi, hF⟩ := Finset.mem_filter.mp
    (show n ∈ (shiftIntervalPrimes V).filter F from hn)
  obtain ⟨hi', hp⟩ := Finset.mem_filter.mp hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi'
  exact ⟨hp, Nat.ceil_le.mp hlo, (Nat.le_floor_iff' hp.ne_zero).mp hhi, hF⟩

private theorem chi_sign_of_not_dvd {r n : ℕ} (hr : r.Prime) (hn : ¬ r ∣ n) :
    chi r n = 1 ∨ chi r n = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  simpa only [Int.gcd_def, Int.natAbs_natCast] using (hr.coprime_iff_not_dvd.mpr hn).symm

/-- Reciprocity makes the sign independent of the choice of primitive shift.
Used in `lem:manyinputs`. -/
private theorem uniform_shift_sign (D : LocalData) {K : ℝ} (hD : D.RowAdmissible K)
    {r : ℕ} (hr : Odd r) (hsq : ∀ q ∈ D.S, chi q r = 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ j ∈ shiftSet D.F D.S, chi r j = s := by
  rcases hD with ⟨hrest, _⟩ | ⟨hS, hF, _⟩
  · let s : ℤ := if D.g % 4 = 3 ∧ r % 4 = 3 then -1 else 1
    refine ⟨s, ?_, ?_⟩
    · dsimp [s]
      split <;> simp
    intro j hj
    have hjg := ((primitiveShiftSet_max D hrest).2 j hj).2
    have h4 : j % 4 = D.g % 4 := hjg.of_dvd (by decide : 4 ∣ 24)
    have h2 : j % 2 = D.g % 2 := hjg.of_dvd (by decide : 2 ∣ 24)
    have hgodd : Odd D.g := (D.unit_grade.coprime_dvd_right (by decide : 2 ∣ 6)).odd_of_right
    have hjodd : j % 2 = 1 := h2.trans (Nat.odd_iff.mp hgodd)
    have hsupp : 0 < j ∧ j.primeFactors ⊆ D.S := by
      unfold shiftSet at hj
      exact ⟨(Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩
    have hrev : jacobiSym (r : ℤ) j = 1 := by
      rw [← Nat.prod_primeFactorsList hsupp.1.ne', jacobiSym.list_prod_right
        (fun q hq ↦ (Nat.prime_of_mem_primeFactorsList hq).ne_zero)]
      apply List.prod_eq_one
      intro v hv
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
      exact hsq q (hsupp.2 (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq))
    change jacobiSym (j : ℤ) r = s
    rw [← jacobiSym.quadratic_reciprocity_if hjodd (Nat.odd_iff.mp hr), hrev, h4]
  · have hJ : shiftSet D.F D.S = {1} := by
      classical
      simp [hS, hF, shiftSet, Finset.filter_singleton]
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [hJ]
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact jacobiSym.one_left r

/-- For fixed distinct auxiliary primes, one specified row sign passes the entire test.
Used in `lem:manyinputs`. -/
private theorem prescribed_row_sign {r r' b : ℕ} {J : Finset ℕ}
    (hr : r.Prime) (hr' : r'.Prime) (hne : r ≠ r') (hb : 0 < b) (hbr : b < r)
    (hJ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ j ∈ J, chi r j = s) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ l : ℕ, chi r l = s → ∀ j ∈ J,
      chi r (j * b * l * r' : ℕ) = -1 := by
  obtain ⟨s, hs, hjs⟩ := hJ
  have hbs := chi_sign_of_not_dvd hr (fun h ↦ (not_le_of_gt hbr) (Nat.le_of_dvd hb h))
  have hrs := chi_sign_of_not_dvd hr (fun h ↦ hne ((hr'.dvd_iff_eq hr.ne_one).mp h).symm)
  let t := -(s * chi r b * chi r r')
  refine ⟨t, ?_, ?_⟩
  · rcases hs with h | h <;> rcases hbs with h₁ | h₁ <;> rcases hrs with h₂ | h₂ <;>
      norm_num [t, h, h₁, h₂]
  · intro l hl j hj
    simp only [chi] at hjs hl hbs hrs ⊢
    simp only [Nat.cast_mul, jacobiSym.mul_left, hjs j hj, hl, t, chi]
    rcases hs with h | h <;> rcases hbs with h₁ | h₁ <;> rcases hrs with h₂ | h₂ <;>
      norm_num [h, h₁, h₂]

/-- A discrepancy of at most half the cardinality leaves a quarter of each sign.
Used in `lem:manyinputs`. -/
private theorem balanced_filter_card (A : Finset ℕ) (f : ℕ → ℤ)
    (hf : ∀ n ∈ A, f n = 1 ∨ f n = -1)
    (h : |∑ n ∈ A, (f n : ℝ)| ≤ (A.card : ℝ) / 2) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (A.card : ℝ) / 4 ≤ ((A.filter fun n ↦ f n = s).card : ℝ) := by
  have hsum : (∑ n ∈ A, ((1 : ℝ) + (s : ℝ) * (f n : ℝ))) =
      2 * ((A.filter fun n ↦ f n = s).card : ℝ) := by
    calc
      _ = ∑ n ∈ A, 2 * (if f n = s then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rcases hs with h₁ | h₁ <;> rcases hf n hn with h₂ | h₂ <;> norm_num [h₁, h₂]
      _ = _ := by rw [← Finset.mul_sum, Finset.natCast_card_filter]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  rcases hs with rfl | rfl <;> norm_num at hsum <;> linarith

/-- Count the two independent row choices in each ordered auxiliary-prime fibre.
Used in `lem:manyinputs`. -/
private theorem tuple_card_of_balanced (A T G J : Finset ℕ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hGT : G ⊆ T)
    (hG : ∀ r ∈ G, r.Prime ∧ a < r ∧ b < r)
    (hJ : ∀ r ∈ G, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ j ∈ J, chi r j = s)
    (hbal : ∀ r ∈ G, ∀ s : ℤ, s = 1 ∨ s = -1 →
      (A.card : ℝ) / 4 ≤ ((A.filter fun n : ℕ ↦ chi r n = s).card : ℝ)) :
    ((A.card : ℝ) / 4) ^ 2 * (G.offDiag.card : ℝ) ≤ (tuples A T J a b).card := by
  classical
  let E := tuples A T J a b
  let fiber (p : ℕ × ℕ) := E.filter fun z ↦ z.2 = p
  have hfiber (p : ℕ × ℕ) (hp : p ∈ G.offDiag) :
      ((A.card : ℝ) / 4) ^ 2 ≤ ((fiber p).card : ℝ) := by
    obtain ⟨hr, hr', hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨s', hs', htest'⟩ := prescribed_row_sign (hG _ hr).1 (hG _ hr').1 hne hb
      (hG _ hr).2.2 (hJ _ hr)
    obtain ⟨s, hs, htest⟩ := prescribed_row_sign (hG _ hr').1 (hG _ hr).1 hne.symm ha
      (hG _ hr').2.1 (hJ _ hr')
    let U := A.filter fun n : ℕ ↦ chi p.2 n = s
    let V := A.filter fun n : ℕ ↦ chi p.1 n = s'
    let e : (ℕ × ℕ) ↪ ((ℕ × ℕ) × (ℕ × ℕ)) := ⟨fun q ↦ (q, p), fun _ _ h ↦
      congrArg Prod.fst h⟩
    have hsub : (U ×ˢ V).map e ⊆ fiber p := by
      intro z hz
      obtain ⟨⟨l, l'⟩, hll', rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hl, hl'⟩ := Finset.mem_product.mp hll'
      obtain ⟨hlA, hlS⟩ := Finset.mem_filter.mp hl
      obtain ⟨hl'A, hl'S⟩ := Finset.mem_filter.mp hl'
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hlA, hl'A⟩,
          Finset.mem_product.mpr ⟨hGT hr, hGT hr'⟩⟩
      · exact ⟨hne, fun j hj ↦ ⟨htest' l' hl'S j hj, htest l hlS j hj⟩⟩
    calc
      _ = ((A.card : ℝ) / 4) * ((A.card : ℝ) / 4) := pow_two _
      _ ≤ (U.card : ℝ) * (V.card : ℝ) := mul_le_mul (hbal _ hr' s hs) (hbal _ hr s' hs')
        (by positivity) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_product] at hc
        exact_mod_cast hc
  have hsum := Finset.sum_card_fiberwise_eq_card_filter E G.offDiag Prod.snd
  have hsum' : (∑ p ∈ G.offDiag, ((fiber p).card : ℝ)) ≤ (E.card : ℝ) := by
    have h := hsum.trans_le (Finset.card_filter_le _ _)
    exact_mod_cast h
  calc
    _ = ∑ _p ∈ G.offDiag, ((A.card : ℝ) / 4) ^ 2 := by simp [mul_comm]
    _ ≤ _ := (Finset.sum_le_sum hfiber).trans hsum'

private theorem log_rpow_eventually_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (v : ℝ) :
    ∀ᶠ Z : ℝ in Filter.atTop, Real.log Z ^ v ≤ c * Z ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop v hs).def hc,
    Filter.eventually_ge_atTop (1 : ℝ)] with Z hZ h₁
  have hlog := Real.log_nonneg h₁
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ Z) _)] using hZ

/-- The two power gaps absorb all logarithms, uniformly down to the smallest cutoff.
Used in `lem:manyinputs`. -/
private theorem auxiliary_scale_bounds {x c₀ C₂ B ε : ℝ} (hx : 1 / 4 < x) (hx' : x < 1 / 2)
    (hc₀ : 0 < c₀) (hC₂ : 0 < C₂) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ Z : ℝ in Filter.atTop, 1 ≤ Real.log Z ∧ ∀ δ : ℝ,
      Real.log Z ^ (-C₂) ≤ δ → δ ≤ 1 →
      let Q := c₀ * Real.sqrt (δ * Z) / rowPrimeScale Z x
      B * Real.log Z ^ 3 ≤ Q ∧ Q * Real.log Z ^ 4 ≤ ε * rowPrimeScale Z x := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
    log_rpow_eventually_le (sub_pos.mpr hx') (div_pos hc₀ hB) (3 + C₂),
    log_rpow_eventually_le (by linarith : 0 < 2 * x - 1 / 2) (div_pos hε hc₀) 4]
      with Z hZ hlo hhi
  have hZpos := (Real.exp_pos 1).trans_le hZ
  let L := Real.log Z
  have hL₁ : 1 ≤ L := (Real.le_log_iff_exp_le hZpos).2 hZ
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hZx : 0 < Z ^ x := Real.rpow_pos_of_pos hZpos _
  refine ⟨hL₁, fun δ hδ hδ' ↦ ?_⟩
  let Q := c₀ * Real.sqrt (δ * Z) / Z ^ x
  change B * L ^ 3 ≤ Q ∧ Q * L ^ 4 ≤ ε * Z ^ x
  have hlower : c₀ * Z ^ (1 / 2 - x) / L ^ (C₂ / 2) ≤ Q := by
    calc
      _ = c₀ * Real.sqrt (L ^ (-C₂) * Z) / Z ^ x := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hL.le _) Z, Real.sqrt_eq_rpow (L ^ (-C₂)),
          ← Real.rpow_mul hL.le, show -C₂ * (1 / 2) = -(C₂ / 2) by ring,
          Real.rpow_neg hL.le, Real.sqrt_eq_rpow Z, Real.rpow_sub hZpos]
        ring
      _ ≤ Q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hδ hZpos.le)) hc₀.le) hZx.le
  have hupper : Q ≤ c₀ * Z ^ (1 / 2 - x) := by
    calc
      Q ≤ c₀ * Real.sqrt Z / Z ^ x := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by simpa using mul_le_mul_of_nonneg_right hδ' hZpos.le)) hc₀.le) hZx.le
      _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_sub hZpos, mul_div_assoc]
  constructor
  · refine le_trans ((le_div_iff₀ (Real.rpow_pos_of_pos hL _)).2 ?_) hlower
    have hlo' : L ^ ((3 : ℝ) + C₂ / 2) ≤ c₀ / B * Z ^ (1 / 2 - x) :=
      (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith only [hC₂])).trans hlo
    rw [Real.rpow_add hL, ← Nat.cast_ofNat (R := ℝ) (n := 3), Real.rpow_natCast] at hlo'
    calc
      _ = B * (L ^ 3 * L ^ (C₂ / 2)) := by ring
      _ ≤ B * (c₀ / B * Z ^ (1 / 2 - x)) := mul_le_mul_of_nonneg_left hlo' hB.le
      _ = _ := by field_simp
  · change L ^ (4 : ℝ) ≤ ε / c₀ * Z ^ (2 * x - 1 / 2) at hhi
    rw [← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_natCast] at hhi
    calc
      _ ≤ (c₀ * Z ^ (1 / 2 - x)) * L ^ 4 := mul_le_mul_of_nonneg_right hupper (by positivity)
      _ ≤ (c₀ * Z ^ (1 / 2 - x)) * (ε / c₀ * Z ^ (2 * x - 1 / 2)) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = ε * (Z ^ (1 / 2 - x) * Z ^ (2 * x - 1 / 2)) := by field_simp
      _ = _ := by rw [← Real.rpow_add hZpos, show (1 / 2 - x) + (2 * x - 1 / 2) = x by ring]

private theorem discrepancy_le_of_scale_bounds {C t κ ε I L P Q S : ℝ}
    (hC : 0 < C) (ht : 0 < t) (hκ : 0 < κ) (hL : 0 < L)
    (hP : 0 < P) (hQ : 0 < Q) (hI : κ * P / L ≤ I)
    (hsmall : 2 * C * ε ≤ κ * t ^ 2) (hlo : L ^ 3 ≤ ε * Q) (hhi : Q * L ^ 4 ≤ ε * P)
    (hlog : Real.log (2 * Q) ≤ L) (hS : 0 ≤ S)
    (hsq : S ^ 2 ≤ C * I * (P * Q + Q ^ 3 * Real.log (2 * Q))) :
    S ≤ t * I * (Q / L) := by
  have hIpos : 0 < I := (by positivity : 0 < κ * P / L).trans_le hI
  have hI' : κ * P ≤ I * L := (div_le_iff₀ hL).mp hI
  have hQlog : (Q ^ 3 * Real.log (2 * Q)) * L ^ 3 ≤ Q ^ 2 * (Q * L ^ 4) := by
    calc
      _ ≤ (Q ^ 3 * L) * L ^ 3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
      _ = _ := by ring
  have hnorm : (P * Q + Q ^ 3 * Real.log (2 * Q)) * L ^ 3 ≤ 2 * ε * P * Q ^ 2 := by
    calc
      _ = (P * Q) * L ^ 3 + (Q ^ 3 * Real.log (2 * Q)) * L ^ 3 := add_mul ..
      _ ≤ (P * Q) * (ε * Q) + Q ^ 2 * (ε * P) := add_le_add
        (mul_le_mul_of_nonneg_left hlo (by positivity))
        (hQlog.trans (mul_le_mul_of_nonneg_left hhi (by positivity)))
      _ = _ := by ring
  have hCnorm : C * (P * Q + Q ^ 3 * Real.log (2 * Q)) ≤ I * (t * Q / L) ^ 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < κ * L ^ 3 by positivity)
    calc
      _ = (C * κ) * ((P * Q + Q ^ 3 * Real.log (2 * Q)) * L ^ 3) := by ring
      _ ≤ (C * κ) * (2 * ε * P * Q ^ 2) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (2 * C * ε) * (κ * P) * Q ^ 2 := by ring
      _ ≤ (κ * t ^ 2) * (I * L) * Q ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul hsmall hI' (by positivity) (by positivity)) (by positivity)
      _ = _ := by field_simp
  apply (sq_le_sq₀ hS (by positivity)).mp
  calc
    _ ≤ C * I * (P * Q + Q ^ 3 * Real.log (2 * Q)) := hsq
    _ = I * (C * (P * Q + Q ^ 3 * Real.log (2 * Q))) := by ring
    _ ≤ I * (I * (t * Q / L) ^ 2) := mul_le_mul_of_nonneg_left hCnorm hIpos.le
    _ = _ := by ring

/-- Each bad auxiliary costs at least half the number of rows in the absolute sum.
Used in `lem:manyinputs`. -/
private theorem balanced_auxiliary_count (T : Finset ℕ) (f : ℕ → ℝ) {I W c : ℝ}
    (hI : 0 < I) (hT : c * W ≤ (T.card : ℝ))
    (hs : (∑ r ∈ T, |f r|) ≤ c / 4 * I * W) :
    c / 2 * W ≤ ((T.filter fun r ↦ |f r| ≤ I / 2).card : ℝ) := by
  classical
  let G := T.filter fun r ↦ |f r| ≤ I / 2
  let B := T.filter fun r ↦ ¬ |f r| ≤ I / 2
  have hB : (B.card : ℝ) ≤ c / 2 * W := by
    apply le_of_mul_le_mul_right _ (half_pos hI)
    calc
      _ = ∑ _r ∈ B, I / 2 := by simp [mul_comm]
      _ ≤ ∑ r ∈ B, |f r| := Finset.sum_le_sum fun r hr ↦
        le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hr).2)
      _ ≤ ∑ r ∈ T, |f r| := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun r _ _ ↦ abs_nonneg (f r))
      _ ≤ c / 4 * I * W := hs
      _ = _ := by ring
  have hsum : (G.card : ℝ) + (B.card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T) (fun r ↦ |f r| ≤ I / 2))
  change c / 2 * W ≤ (G.card : ℝ)
  linarith

private theorem offDiag_card_lower (G : Finset ℕ) {u : ℝ} (hu : 2 ≤ u) (hG : u ≤ G.card) :
    u ^ 2 / 2 ≤ (G.offDiag.card : ℝ) := by
  have h₀ : 0 ≤ (G.card : ℝ) := Nat.cast_nonneg _
  have h₂ : 2 ≤ (G.card : ℝ) := hu.trans hG
  calc
    _ ≤ (G.card : ℝ) ^ 2 / 2 := div_le_div_of_nonneg_right
      ((sq_le_sq₀ (by linarith) h₀).2 hG) (by norm_num)
    _ ≤ (G.card : ℝ) ^ 2 - (G.card : ℝ) := by
      nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₂)]
    _ = _ := by rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, pow_two]

/-- Even after restricting to any permitted subset of rows, many tuples satisfy both
quadratic sign tests at every shift (`lem:manyinputs`). -/
@[blueprint "lem_rows_tuple_supply"]
theorem tuple_supply (hpv : Inputs.PolyaVinogradov) (D : LocalData) (K : ℝ)
    (hD : D.RowAdmissible K) (R : RowPrimeClass D) (hR : HasDyadicPrimeSupply R.SquareClassPrime)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x c₀ κ C₂ : ℝ)
    (hx : 1 / 4 < x) (hx' : x < 1 / 2) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hC₂ : 0 < C₂) :
    ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, ∀ δ : ℝ,
      (Real.log Z) ^ (-C₂) ≤ δ → δ ≤ 1 →
      let P := rowPrimeScale Z x
      let Q := c₀ * Real.sqrt (δ * Z) / P
      ∀ A : Finset ℕ, A ⊆ dyadicPrimes R.RowPrime P → κ * P / Real.log Z ≤ (A.card : ℝ) →
        c * (δ * Z) / (Real.log Z) ^ 4 ≤
          ((tuples A (dyadicPrimes R.SquareClassPrime Q) (shiftSet D.F D.S) a b).card : ℝ) := by
  classical
  obtain ⟨C, hC, hdisc⟩ := quadratic_discrepancy_sq_le hpv
  obtain ⟨cT, hcT, _, _, V₀, hV₀, hsup⟩ := hR
  let ε := min (1 / 4) (κ * (cT / 4) ^ 2 / (2 * C))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1 / 4 := min_le_left _ _
  have hε₂ : 2 * C * ε ≤ κ * (cT / 4) ^ 2 := by
    have h : ε * (2 * C) ≤ κ * (cT / 4) ^ 2 :=
      (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (min_le_right _ _)
    simpa only [mul_comm ε] using h
  let B := max (2 + V₀ + (a : ℝ) + b) (max (1 / ε) (4 / cT))
  have hBV : 2 + V₀ + (a : ℝ) + b ≤ B := le_max_left _ _
  have hBε : 1 / ε ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBc : 4 / cT ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 < B := (by positivity : 0 < 4 / cT).trans_le hBc
  obtain ⟨Z₁, hZ₁⟩ := Filter.eventually_atTop.mp
    (auxiliary_scale_bounds hx hx' hc₀ hC₂ hB hε)
  let c := (κ / 4) ^ 2 * (cT / 2) ^ 2 / 2 * c₀ ^ 2
  refine ⟨c, by dsimp [c]; positivity, max Z₁ 2, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  intro Z hZ δ hδ hδ' P Q A hA hI
  let L := Real.log Z
  let W := Q / L
  let I := (A.card : ℝ)
  let T := dyadicPrimes R.SquareClassPrime Q
  have hZ₂ : (2 : ℝ) ≤ Z := (le_max_right _ _).trans hZ
  have hZpos : 0 < Z := by linarith
  obtain ⟨hL₁, hscale⟩ := hZ₁ Z ((le_max_left _ _).trans hZ)
  obtain ⟨hlo, hhi⟩ := hscale δ hδ hδ'
  change 1 ≤ L at hL₁
  change B * L ^ 3 ≤ Q at hlo
  change Q * L ^ 4 ≤ ε * P at hhi
  have hL : 0 < L := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hZpos _
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL₁ (by decide)
  have hBQ : B ≤ Q := calc
    B = B * 1 := (mul_one _).symm
    _ ≤ B * L ^ 3 := mul_le_mul_of_nonneg_left (hL₁.trans hL3) hB.le
    _ ≤ _ := hlo
  have hVQ : 2 + V₀ + (a : ℝ) + b ≤ Q := hBV.trans hBQ
  have ha₀ : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hb₀ : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hQ2 : 2 ≤ Q := by linarith only [hVQ, hV₀, ha₀, hb₀]
  have hQ : 0 < Q := by linarith
  have hIpos : 0 < I := (by positivity : 0 < κ * P / L).trans_le hI
  have hsep : 2 * Q < P := by
    have h := calc
      Q = Q * 1 := (mul_one _).symm
      _ ≤ Q * L ^ 4 := mul_le_mul_of_nonneg_left
        (hL₁.trans (le_self_pow₀ hL₁ (by decide))) hQ.le
      _ ≤ ε * P := hhi
      _ ≤ (1 / 4) * P := mul_le_mul_of_nonneg_right hε₁ hP.le
    linarith only [h, hP]
  have hP2 : 2 ≤ P := by linarith only [hQ2, hsep]
  have hPZ : P ≤ Z := by
    change Z ^ x ≤ Z
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ Z by linarith only [hZ₂]) (show x ≤ 1 by linarith only [hx'])
  have hlogQ : Real.log (2 * Q) ≤ L := Real.log_le_log (by positivity) (hsep.le.trans hPZ)
  have hT (r : ℕ) (hr : r ∈ T) := mem_dyadic_bounds hr
  have hA' (l : ℕ) (hl : l ∈ A) := mem_dyadic_bounds (hA hl)
  have hTodd (r : ℕ) (hr : r ∈ T) : Odd r := (hT r hr).1.odd_of_ne_two
    (by have := (hT r hr).2.2.2.1; omega)
  let f (r : ℕ) : ℝ := ∑ l ∈ A, (chi r l : ℝ)
  have hsq := hdisc P Q hP2 hQ2 A T
    (fun l hl ↦ ⟨(hA' l hl).1.pos, (hA' l hl).2.2.1⟩)
    (fun r hr ↦ ⟨(hT r hr).1, hTodd r hr, (hT r hr).2.1, (hT r hr).2.2.1⟩)
  have hlow : L ^ 3 ≤ ε * Q := calc
    _ = ε * ((1 / ε) * L ^ 3) := by field_simp
    _ ≤ ε * Q := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hBε (by positivity)).trans hlo) hε.le
  have hsum : (∑ r ∈ T, |f r|) ≤ (cT / 4) * I * W :=
    discrepancy_le_of_scale_bounds hC (by positivity) hκ hL hP hQ hI hε₂ hlow hhi hlogQ
      (Finset.sum_nonneg fun r _ ↦ abs_nonneg (f r)) hsq
  have hTcard : cT * W ≤ T.card := by
    have hlogQ' : Real.log Q ≤ L :=
      (Real.log_le_log hQ (by linarith only [hQ])).trans hlogQ
    calc
      _ = cT * Q / L := by dsimp [W]; ring
      _ ≤ cT * Q / Real.log Q := div_le_div_of_nonneg_left (by positivity)
        (Real.log_pos (by linarith only [hQ2])) hlogQ'
      _ ≤ _ := (hsup Q (by linarith only [hVQ, ha₀, hb₀])).1
  let G := T.filter fun r ↦ |f r| ≤ I / 2
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGcard : cT / 2 * W ≤ G.card := balanced_auxiliary_count T f hIpos hTcard hsum
  have hWlarge : 2 ≤ cT / 2 * W := by
    change 2 ≤ cT / 2 * (Q / L)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).2
    have h : (4 / cT) * L ≤ Q := calc
      _ ≤ B * L := mul_le_mul_of_nonneg_right hBc hL.le
      _ ≤ B * L ^ 3 := mul_le_mul_of_nonneg_left hL3 hB.le
      _ ≤ _ := hlo
    calc
      _ = (cT / 2) * ((4 / cT) * L) := by
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hbal (r : ℕ) (hr : r ∈ G) (s : ℤ) (hs : s = 1 ∨ s = -1) :
      I / 4 ≤ ((A.filter fun n : ℕ ↦ chi r n = s).card : ℝ) := by
    refine balanced_filter_card A (fun n ↦ chi r n) (fun l hl ↦ ?_) (Finset.mem_filter.mp hr).2 hs
    refine chi_sign_of_not_dvd (hT r (hGT hr)).1 (fun hd ↦ ?_)
    have heq : l = r := ((hA' l hl).1.dvd_iff_eq (hT r (hGT hr)).1.ne_one).mp hd
    exact hsep.not_ge ((hA' l hl).2.1.trans (by simpa only [heq] using (hT r (hGT hr)).2.2.1))
  have hg (r : ℕ) (hr : r ∈ G) : r.Prime ∧ a < r ∧ b < r := by
    obtain ⟨hp, hQr, _, _⟩ := hT r (hGT hr)
    refine ⟨hp, ?_, ?_⟩
    · exact_mod_cast (show (a : ℝ) < (r : ℝ) by linarith only [hVQ, hQr, hV₀, hb₀])
    · exact_mod_cast (show (b : ℝ) < (r : ℝ) by linarith only [hVQ, hQr, hV₀, ha₀])
  have hJ (r : ℕ) (hr : r ∈ G) := by
    have hsq : R.SquareClassPrime r := (hT r (hGT hr)).2.2.2
    exact uniform_shift_sign D hD (hTodd r (hGT hr)) hsq.2.2
  have htuples := tuple_card_of_balanced A T G (shiftSet D.F D.S) ha hb hGT hg hJ hbal
  have hδpos : 0 < δ := (Real.rpow_pos_of_pos hL _).trans_le hδ
  have hPQ : (P * Q) ^ 2 = c₀ ^ 2 * (δ * Z) := by
    have h : P * Q = c₀ * Real.sqrt (δ * Z) := by dsimp only [Q]; field_simp
    rw [h, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    c * (δ * Z) / L ^ 4 = ((κ * P / L) / 4) ^ 2 * ((cT / 2 * W) ^ 2 / 2) := by
      dsimp only [c, W]
      rw [show (κ / 4) ^ 2 * (cT / 2) ^ 2 / 2 * c₀ ^ 2 * (δ * Z) =
        (κ / 4) ^ 2 * (cT / 2) ^ 2 / 2 * (P * Q) ^ 2 by rw [hPQ]; ring]
      ring
    _ ≤ (I / 4) ^ 2 * (G.offDiag.card : ℝ) := mul_le_mul
      ((sq_le_sq₀ (by positivity) (by positivity)).2 (div_le_div_of_nonneg_right hI (by norm_num)))
      (offDiag_card_lower G hWlarge hGcard) (by positivity) (by positivity)
    _ ≤ _ := htuples

end PartitionParityEtaPowers.Rows
