/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Rows.LargeFactors
import PartitionParityEtaPowers.ShiftObjects

/-! # Sum of the inputs before dilation -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

/-- A finite representative of the set in `countUpTo`. Used in `eq:upperfixed`. -/
private def upperArguments (f : ℕ → Prop) (Y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊Y⌋₊ + 1)).filter f

private theorem mem_upperArguments {f : ℕ → Prop} {Y : ℝ} (hY : 0 ≤ Y) {n : ℕ} :
    n ∈ upperArguments f Y ↔ (n : ℝ) ≤ Y ∧ f n := by
  classical
  simp [upperArguments, Nat.le_floor_iff hY]

private theorem card_upperArguments (f : ℕ → Prop) {Y : ℝ} (hY : 0 ≤ Y) :
    (upperArguments f Y).card = countUpTo f Y := by
  rw [← Set.ncard_coe_finset, countUpTo]
  congr 1
  ext n
  exact mem_upperArguments hY

private theorem upper_row_data {D : LocalData} {R : RowPrimeClass D} {P : ℝ} {ℓ : ℕ}
    (hℓ : ℓ ∈ dyadicPrimes R.RowPrime P) :
    ℓ.Prime ∧ P ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ 2 * P ∧ R.RowPrime ℓ := by
  classical
  obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hℓ
  obtain ⟨hbox, hp⟩ := Finset.mem_filter.mp hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hbox
  exact ⟨hp, Nat.ceil_le.mp hlo, (Nat.le_floor_iff' hp.ne_zero).mp hhi, hr⟩

/-- Without a common divisor, the nonzero row entry is the odd count's indicator.
Used in `eq:upperfixed`. -/
private theorem upper_odd_argument {D : LocalData} (hD : D.Restricted) {R : RowPrimeClass D}
    (hR : R.MatchesHecke) {ℓ t : ℕ} (hp : ℓ.Prime) (hℓ : R.RowPrime ℓ)
    (ht : RowInputIndex D t) (hnd : ¬ℓ ∣ t) (hshift : shiftDivisorSum D.F ℓ (t : ℤ) = 1) :
    D.Admissible (ℓ * t) ∧ delta D.F ((ℓ * t : ℕ) : ℤ) = 1 := by
  have hcop : ℓ.Coprime t := hp.coprime_iff_not_dvd.mpr hnd
  have hdiv : shiftCommonDivisors ℓ (t : ℤ) = {1} := by
    simp [shiftCommonDivisors, hcop.gcd_eq_one]
  refine ⟨⟨Nat.mul_pos hp.pos ht.1, ?_, ?_⟩, ?_⟩
  · have hgrade := (hR ℓ hp hℓ.1 hℓ.2.1).1.trans R.alpha_grade
    have hzero : (5 * D.g) * 19 + D.g ≡ 0 [MOD 24] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨4 * D.g, by ring⟩
    exact Nat.modEq_zero_iff_dvd.mp (((hgrade.mul ht.2.1).add_right D.g).trans hzero)
  · intro p hpS
    have hp' := (D.primes p hpS).1
    have : NeZero p := ⟨hp'.ne_zero⟩
    have hsign : chi p (-((ℓ * t : ℕ) : ℤ)) = D.sigma p := by
      have he : -((ℓ * t : ℕ) : ℤ) = (ℓ : ℤ) * -(t : ℤ) := by push_cast; ring
      change jacobiSym (-((ℓ * t : ℕ) : ℤ)) p = D.sigma p
      rw [he, jacobiSym.mul_left]
      change chi p ℓ * chi p (-(t : ℤ)) = D.sigma p
      rw [hℓ.2.2 p hpS, ht.2.2 p hpS, mul_one]
    have hgc : (-((ℓ * t : ℕ) : ℤ)).gcd p = 1 := by
      by_contra hn
      have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hn
      change chi p (-((ℓ * t : ℕ) : ℤ)) = 0 at hz
      rw [hsign] at hz
      rcases D.signs p hpS with hs | hs <;> simp [hs] at hz
    have hc : (ℓ * t).Coprime p := by
      simpa only [Nat.Coprime, Int.gcd, Int.natAbs_neg, Int.natAbs_natCast] using hgc
    rw [hD.2.1 p hpS, pow_zero, Nat.div_one]
    exact ⟨Nat.factorization_eq_zero_of_not_dvd (hp'.coprime_iff_not_dvd.mp hc.symm), hsign⟩
  · simpa [shiftDivisorSum, hdiv, shiftDivisorArgument, Nat.cast_mul] using hshift

/-- Divide positive multiples by their common factor to count the exceptional inputs.
Used in `eq:upperfixed`. -/
private theorem upper_multiples_le (B : Finset ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) {S : ℝ}
    (hS : 0 ≤ S) (hB : ∀ t ∈ B, 0 < t ∧ (t : ℝ) ≤ S ∧ ℓ ∣ t) :
    (B.card : ℝ) ≤ S / ℓ := by
  have hℓr : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hcard : B.card ≤ (Finset.Ioc 0 ⌊S / (ℓ : ℝ)⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun t => t / ℓ)
    · intro t ht
      obtain ⟨ht₀, htS, hdiv⟩ := hB t ht
      have hpos : 0 < t / ℓ := Nat.div_pos (Nat.le_of_dvd ht₀ hdiv) hℓ
      have hle : ((t / ℓ : ℕ) : ℝ) ≤ S / ℓ :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right htS hℓr.le)
      exact Finset.mem_Ioc.mpr ⟨hpos, Nat.le_floor hle⟩
    · intro t ht u hu he
      simpa only [Nat.div_mul_cancel (hB t ht).2.2, Nat.div_mul_cancel (hB u hu).2.2] using
        congrArg (fun k : ℕ => k * ℓ) he
  have hh : B.card ≤ ⌊S / (ℓ : ℝ)⌋₊ := by simpa using hcard
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (div_nonneg hS hℓr.le))

/-- The total number of row inputs is bounded by the restricted odd count and an
error for inputs divisible by the row prime (`sec:inputs`). -/
@[blueprint "lem_rows_upper"]
theorem row_input_sum_le (D : LocalData) (hD : D.Restricted) (K : ℝ) (hK : 1 ≤ K)
    (R : RowPrimeClass D) (hR : R.MatchesHecke) (x : ℝ) (hx : 0 < x) :
    ∃ C > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
      ((∑ ℓ ∈ dyadicPrimes R.RowPrime (rowPrimeScale Z x),
        rowInputCount D ℓ (rowInputScale K Z x) : ℕ) : ℝ) ≤
          C * ((D.oddCount (Z / K) : ℝ) + rowInputScale K Z x) := by
  classical
  have hx' : 0 < 1 / x := one_div_pos.mpr hx
  refine ⟨1 / x + 2, by positivity, 2, by norm_num, ?_⟩
  intro Z hZ
  let P := rowPrimeScale Z x
  let S := rowInputScale K Z x
  let Y := Z / K
  let T := dyadicPrimes R.RowPrime P
  have hZ₁ : 1 < Z := (by norm_num : (1 : ℝ) < 2).trans_le hZ
  have hZ₀ : 0 < Z := zero_lt_one.trans hZ₁
  have hP : 1 < P := Real.one_lt_rpow hZ₁ hx
  have hP₀ : 0 < P := zero_lt_one.trans hP
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hS : 0 ≤ S := div_nonneg hZ₀.le (by positivity)
  have hY : 0 ≤ Y := div_nonneg hZ₀.le hK₀.le
  have hYS : 2 * P * S ≤ Y := by
    have he : 2 * P * S = Z / (2 * K) := by
      change 2 * P * (Z / (4 * K * P)) = Z / (2 * K)
      field_simp
      ring
    rw [he]
    exact div_le_div_of_nonneg_left hZ₀.le hK₀ (by linarith)
  let I (ℓ : ℕ) := upperArguments (fun t => RowInputIndex D t ∧ shiftDivisorSum D.F ℓ t = 1) S
  let Prim (ℓ : ℕ) := (I ℓ).filter fun t => ¬ℓ ∣ t
  let Mult (ℓ : ℕ) := (I ℓ).filter fun t => ℓ ∣ t
  let O := upperArguments (fun n => D.Admissible n ∧ delta D.F n = 1) Y
  let W (n : ℕ) := n.primeFactors.filter fun p : ℕ => P ≤ (p : ℝ)
  have hrow (ℓ : ℕ) (hℓ : ℓ ∈ T) := upper_row_data (D := D) hℓ
  have hO : O.card = D.oddCount Y := card_upperArguments _ hY
  -- Code the primitive pairs by the odd argument and its large prime divisor.
  have hprimNat : (T.sigma Prim).card ≤ (O.sigma W).card := by
    apply Finset.card_le_card_of_injOn (fun a : Σ _ : ℕ, ℕ =>
      (⟨a.1 * a.2, a.1⟩ : Σ _ : ℕ, ℕ))
    · rintro ⟨ℓ, t⟩ ha
      obtain ⟨hℓ, ht⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hti, hnd⟩ := Finset.mem_filter.mp ht
      obtain ⟨htS, hti, hshift⟩ := (mem_upperArguments hS).mp hti
      obtain ⟨hp, hℓlo, hℓhi, hℓR⟩ := hrow ℓ hℓ
      have hn : 0 < ℓ * t := Nat.mul_pos hp.pos hti.1
      have hnY : ((ℓ * t : ℕ) : ℝ) ≤ Y := by
        rw [Nat.cast_mul]
        exact (mul_le_mul hℓhi htS (Nat.cast_nonneg _) (by positivity)).trans hYS
      exact Finset.mem_sigma.mpr ⟨(mem_upperArguments hY).mpr
        ⟨hnY, upper_odd_argument hD hR hp hℓR hti hnd hshift⟩,
        Finset.mem_filter.mpr ⟨hp.mem_primeFactors (dvd_mul_right _ _) hn.ne', hℓlo⟩⟩
    · rintro ⟨ℓ, t⟩ ha ⟨ℓ', t'⟩ _ he
      have hl : ℓ = ℓ' := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
      subst ℓ'
      have hp := (hrow ℓ (Finset.mem_sigma.mp ha).1).1
      have ht : t = t' := mul_left_cancel₀ hp.ne_zero (congrArg Sigma.fst he)
      subst t'
      rfl
  have hprim : (∑ ℓ ∈ T, ((Prim ℓ).card : ℝ)) ≤ (1 / x) * D.oddCount Y := by
    simp only [Finset.card_sigma] at hprimNat
    calc
      _ ≤ ∑ n ∈ O, ((W n).card : ℝ) := by exact_mod_cast hprimNat
      _ ≤ ∑ _n ∈ O, (1 / x) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hnY, hnD, _⟩ := (mem_upperArguments hY).mp hn
        have hnZ : (n : ℝ) ≤ Z := hnY.trans (div_le_self hZ₀.le hK)
        have hlogP : Real.log P = x * Real.log Z := Real.log_rpow hZ₀ x
        calc
          _ ≤ Real.log n / Real.log P := card_large_primeFactors_le hnD.1 hP
          _ ≤ Real.log Z / Real.log P := div_le_div_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos.mpr hnD.1) hnZ) (Real.log_pos hP).le
          _ = _ := by rw [hlogP]; field_simp [(Real.log_pos hZ₁).ne']
      _ = _ := by simp [hO, mul_comm]
  -- At most `S / P` positive multiples occur in each selected row.
  have hTcard : (T.card : ℝ) ≤ 2 * P := by
    have hs : T ⊆ Finset.Ioc 0 ⌊2 * P⌋₊ := fun ℓ hℓ =>
      Finset.mem_Ioc.mpr ⟨(hrow ℓ hℓ).1.pos, Nat.le_floor (hrow ℓ hℓ).2.2.1⟩
    have hc : T.card ≤ ⌊2 * P⌋₊ := by simpa using Finset.card_le_card hs
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hmult : (∑ ℓ ∈ T, ((Mult ℓ).card : ℝ)) ≤ 2 * S := by
    calc
      _ ≤ ∑ _ℓ ∈ T, S / P := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hh := upper_multiples_le (Mult ℓ) (hrow ℓ hℓ).1.pos hS (fun t ht => by
          obtain ⟨htI, hdiv⟩ := Finset.mem_filter.mp ht
          obtain ⟨htS, htRow, _⟩ := (mem_upperArguments hS).mp htI
          exact ⟨htRow.1, htS, hdiv⟩)
        exact hh.trans (div_le_div_of_nonneg_left hS hP₀ (hrow ℓ hℓ).2.1)
      _ = (T.card : ℝ) * (S / P) := by simp
      _ ≤ (2 * P) * (S / P) := mul_le_mul_of_nonneg_right hTcard (div_nonneg hS hP₀.le)
      _ = _ := by field_simp
  have hcount (ℓ : ℕ) : rowInputCount D ℓ S = (Prim ℓ).card + (Mult ℓ).card := by
    rw [rowInputCount, ← card_upperArguments _ hS]
    have hc := Finset.card_filter_add_card_filter_not (s := I ℓ) (fun t : ℕ => ℓ ∣ t)
    simpa [Prim, Mult, I, add_comm] using hc.symm
  change ((∑ ℓ ∈ T, rowInputCount D ℓ S : ℕ) : ℝ) ≤ (1 / x + 2) * (D.oddCount Y + S)
  simp only [Nat.cast_sum, hcount, Nat.cast_add, Finset.sum_add_distrib]
  calc
    _ ≤ (1 / x) * (D.oddCount Y : ℝ) + 2 * S := add_le_add hprim hmult
    _ ≤ _ := by
      have h : 0 ≤ 2 * (D.oddCount Y : ℝ) + (1 / x) * S := by positivity
      linarith only [h]

end PartitionParityEtaPowers.Rows
