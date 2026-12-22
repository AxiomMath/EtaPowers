/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents.OrdinaryComparison
public import PartitionParityEtaPowers.Exponents.RowEntries
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.RingNF
import PartitionParityEtaPowers.Objectives.FaberCoefficients
import PartitionParityEtaPowers.Rows.LargeFactors

/-! # Scarce entries before the ordinary dilation -/

public section

open Filter

namespace PartitionParityEtaPowers.Exponents

private theorem ordinaryRowPrimes_spec {Z x : ℝ} {ℓ : ℕ} (hℓ : ℓ ∈ ordinaryRowPrimes Z x) :
    ℓ.Prime ∧ ℓ ≡ 5 [MOD 24] ∧ rowPrimeScale Z x ≤ (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ 2 * rowPrimeScale Z x := by
  classical
  simp only [ordinaryRowPrimes, dyadicPrimes, shiftIntervalPrimes, Finset.mem_filter,
    Finset.mem_Icc] at hℓ
  exact ⟨hℓ.1.2, hℓ.2, Nat.ceil_le.mp hℓ.1.1.1,
    (Nat.le_floor_iff' hℓ.1.2.ne_zero).mp hℓ.1.1.2⟩

private theorem coprime_six_of_grade_five {ℓ : ℕ} (hp : ℓ.Prime) (hg : ℓ ≡ 5 [MOD 24]) :
    ℓ.Coprime 6 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hmod : ℓ % 24 = 5 := hg
  have : ℓ = 5 := by omega
  subst ℓ
  exact (by decide : ¬5 ∣ 6) hd

private theorem entry_grade_iff {ℓ t : ℕ} (hg : ℓ ≡ 5 [MOD 24]) :
    24 ∣ ℓ * t + 1 ↔ t ≡ 19 [MOD 24] := by
  have hmod : ℓ * t % 24 = 5 * t % 24 := hg.mul (Nat.ModEq.refl t)
  rw [← Nat.modEq_zero_iff_dvd]
  change (ℓ * t + 1) % 24 = 0 ↔ t % 24 = 19
  rw [Nat.add_mod (ℓ * t) 1, hmod]
  omega

private theorem partCoeff_natCast (m : ℕ) :
    partCoeff (m : ℤ) = if 24 ∣ m + 1 then (partitionNumber ((m + 1) / 24) : ZMod 2) else 0 := by
  have hd : (24 : ℤ) ∣ (m : ℤ) + 1 ↔ 24 ∣ m + 1 := by norm_cast
  have hdiv : (((m : ℤ) + 1) / 24).toNat = (m + 1) / 24 := by omega
  simp [partCoeff, show (-1 : ℤ) ≤ (m : ℤ) by omega, hd, hdiv]

private theorem rowCoeff_support {ℓ t : ℕ} (hp : ℓ.Prime) (hg : ℓ ≡ 5 [MOD 24])
    (hformula : faberCoeff ℓ t = ∑ e ∈ shiftCommonDivisors ℓ t,
      partCoeff (shiftDivisorArgument ℓ t e)) (ht : ¬t ≡ 19 [MOD 24]) :
    faberCoeff ℓ t = 0 := by
  rw [hformula]
  apply Finset.sum_eq_zero
  intro e he
  rw [shiftCommonDivisors, Int.natAbs_natCast, Nat.mem_divisors] at he
  rcases hp.eq_one_or_self_of_dvd e (he.1.trans (Nat.gcd_dvd_left ℓ t)) with heq | heq
  · subst e
    have harg : shiftDivisorArgument ℓ t 1 = (↑(ℓ * t) : ℤ) := by simp [shiftDivisorArgument]
    rw [harg, partCoeff_natCast]
    simp [mt (entry_grade_iff hg).mp ht]
  · subst e
    obtain ⟨k, rfl⟩ := he.1.trans (Nat.gcd_dvd_right ℓ t)
    have harg : shiftDivisorArgument ℓ (↑(ℓ * k) : ℤ) ℓ = (k : ℤ) := by
      simp only [shiftDivisorArgument, Nat.cast_mul]
      rw [show (ℓ : ℤ) * (ℓ * k) = (k : ℤ) * (ℓ : ℤ) ^ 2 by ring,
        mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
    have hnd : ¬24 ∣ k + 1 := by
      intro hk
      apply ht
      have hk' : k ≡ 23 [MOD 24] := by
        have hkmod : (k + 1) % 24 = 0 := hk.modEq_zero_nat
        change k % 24 = 23
        omega
      exact (hg.mul hk').trans (by decide : 5 * 23 ≡ 19 [MOD 24])
    rw [harg, partCoeff_natCast]
    simp [hnd]

private theorem rowCoeff_of_not_dvd {ℓ t : ℕ} (hp : ℓ.Prime) (hg : ℓ ≡ 5 [MOD 24])
    (hformula : faberCoeff ℓ t = ∑ e ∈ shiftCommonDivisors ℓ t,
      partCoeff (shiftDivisorArgument ℓ t e)) (ht : t ≡ 19 [MOD 24]) (hnd : ¬ℓ ∣ t) :
    faberCoeff ℓ t = (partitionNumber ((ℓ * t + 1) / 24) : ZMod 2) := by
  rw [hformula, shiftCommonDivisors, Int.natAbs_natCast,
    (hp.coprime_iff_not_dvd.mpr hnd).gcd_eq_one, Nat.divisors_one, Finset.sum_singleton]
  have harg : shiftDivisorArgument ℓ t 1 = (↑(ℓ * t) : ℤ) := by simp [shiftDivisorArgument]
  rw [harg, partCoeff_natCast]
  simp [(entry_grade_iff hg).mpr ht]

private noncomputable def boundedIndices (X : ℝ) (Q : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.Iic ⌊X⌋₊).filter Q

private theorem mem_boundedIndices {X : ℝ} (hX : 0 ≤ X) {Q : ℕ → Prop} {n : ℕ} :
    n ∈ boundedIndices X Q ↔ (n : ℝ) ≤ X ∧ Q n := by
  classical
  simp [boundedIndices, Nat.le_floor_iff hX]

private theorem countUpTo_eq_card_boundedIndices {X : ℝ} (hX : 0 ≤ X) (Q : ℕ → Prop) :
    countUpTo Q X = (boundedIndices X Q).card := by
  rw [← Set.ncard_coe_finset]
  unfold countUpTo
  congr 1
  ext n
  exact (mem_boundedIndices hX).symm

private theorem card_divisible_inputs {s : Finset ℕ} {ℓ : ℕ} (hℓ : 0 < ℓ) {S : ℝ}
    (hS : 0 ≤ S) (hs : ∀ t ∈ s, 0 < t ∧ (t : ℝ) ≤ S ∧ ℓ ∣ t) :
    (s.card : ℝ) ≤ S / ℓ := by
  have hmul {t : ℕ} (ht : t ∈ s) : t / ℓ * ℓ = t := Nat.div_mul_cancel (hs t ht).2.2
  have hcard : s.card ≤ (Finset.Icc 1 ⌊S / (ℓ : ℝ)⌋₊).card := by
    apply Finset.card_le_card_of_injOn (· / ℓ)
    · intro t ht
      obtain ⟨htpos, htle, htdvd⟩ := hs t ht
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd htpos htdvd) hℓ, Nat.le_floor ?_⟩
      apply (le_div_iff₀ (show 0 < (ℓ : ℝ) by exact_mod_cast hℓ)).mpr
      simpa only [← Nat.cast_mul, hmul ht] using htle
    · intro t ht u hu heq
      rw [← hmul ht, ← hmul hu]
      exact congrArg (· * ℓ) heq
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (div_nonneg hS (Nat.cast_nonneg _)))

/-- Scarce entries before the ordinary dilation (`lem:grid`). -/
@[blueprint "lem_entry_scarcity"]
theorem entryScarcity
    (hMod : Inputs.LevelNineModularity)
    (hHecke : Inputs.UnramifiedWeightZeroHecke)
    (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ∃ C > (0 : ℝ), ∀ᶠ Z in atTop,
      let S := rowInputScale 1 Z x
      (∀ j : ZMod 2, (∑ ℓ ∈ ordinaryRowPrimes Z x, (ordinaryRowEntries ℓ j S : ℝ)) ≤
        C * ((partCount j Z : ℝ) + S)) ∧
      ∀ ℓ ∈ ordinaryRowPrimes Z x,
        (∀ t : ℕ, 0 < t → ¬t ≡ 19 [MOD 24] → faberCoeff ℓ t = 0) ∧
        ∀ U ≤ S, ordinaryRowEntries ℓ 1 U = rowInputCount ordinaryComparison ℓ U := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / x)
  have hK₂ : (2 : ℝ) ≤ K := by
    have h₁ : (1 : ℝ) < K := ((lt_div_iff₀ hx).mpr (by simpa using hx')).trans hK
    have h₂ : 1 < K := by exact_mod_cast h₁
    exact_mod_cast (show 2 ≤ K from h₂)
  refine ⟨(K : ℝ), (by norm_num : 0 < (2 : ℝ)).trans_le hK₂, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Z hZ
  have hFormula (ℓ : ℕ) (hℓ : ℓ ∈ ordinaryRowPrimes Z x) (t : ℕ) :
      faberCoeff ℓ t = ∑ e ∈ shiftCommonDivisors ℓ t, partCoeff (shiftDivisorArgument ℓ t e) := by
    obtain ⟨hp, hg, _, _⟩ := ordinaryRowPrimes_spec hℓ
    exact faberCoeff_eq_sum_partCoeff hMod hHecke ℓ hp.pos
      (coprime_six_of_grade_five hp hg) t
  dsimp only
  refine ⟨?_, ?_⟩
  · intro j
    let P := rowPrimeScale Z x
    let S := Z / (4 * P)
    let R := ordinaryRowPrimes Z x
    have hZ₁ : 1 < Z := by linarith only [hZ]
    have hZpos : 0 < Z := zero_lt_one.trans hZ₁
    have hP₁ : 1 < P := Real.one_lt_rpow hZ₁ hx
    have hP : 0 < P := zero_lt_one.trans hP₁
    have hLogRatio : Real.log Z / Real.log P = 1 / x := by
      rw [show Real.log P = x * Real.log Z from Real.log_rpow hZpos x, mul_comm x,
        ← div_div, div_self (Real.log_pos hZ₁).ne']
    have hS : 0 ≤ S := div_nonneg hZpos.le (by positivity)
    have hPS : P * S = Z / 4 := by
      dsimp only [S]
      rw [← div_div, mul_div_cancel₀ _ hP.ne']
    simp only [rowInputScale, mul_one]
    change (∑ ℓ ∈ R, (ordinaryRowEntries ℓ j S : ℝ)) ≤ K * ((partCount j Z : ℝ) + S)
    let E (ℓ : ℕ) := boundedIndices S (fun t ↦ 0 < t ∧ t ≡ 19 [MOD 24] ∧ faberCoeff ℓ t = j)
    let G (ℓ : ℕ) := (E ℓ).filter (fun t ↦ ¬ℓ ∣ t)
    let B (ℓ : ℕ) := (E ℓ).filter (fun t ↦ ℓ ∣ t)
    have hSplit (ℓ : ℕ) : (ordinaryRowEntries ℓ j S : ℝ) = (G ℓ).card + (B ℓ).card := by
      rw [ordinaryRowEntries, countUpTo_eq_card_boundedIndices hS]
      change ((E ℓ).card : ℝ) = (G ℓ).card + (B ℓ).card
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := E ℓ) (ℓ ∣ ·)).symm.trans
        (add_comm (B ℓ).card (G ℓ).card)
    -- In a fixed row, divide each exceptional input by its row prime.
    have hRows : (R.card : ℝ) ≤ 2 * P := by
      have hsub : R ⊆ Finset.Icc 1 ⌊2 * P⌋₊ := by
        intro ℓ hℓ
        obtain ⟨hp, _, _, hle⟩ := ordinaryRowPrimes_spec hℓ
        exact Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_floor hle⟩
      have hcard := Finset.card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
      exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    have hBad : (∑ ℓ ∈ R, ((B ℓ).card : ℝ)) ≤ 2 * S := calc
      _ ≤ ∑ ℓ ∈ R, S / P := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨hp, _, hPℓ, _⟩ := ordinaryRowPrimes_spec hℓ
        refine (card_divisible_inputs hp.pos hS ?_).trans (div_le_div_of_nonneg_left hS hP hPℓ)
        intro t ht
        obtain ⟨he, hdvd⟩ := Finset.mem_filter.mp ht
        obtain ⟨hle, htpos, _, _⟩ := (mem_boundedIndices hS).mp he
        exact ⟨htpos, hle, hdvd⟩
      _ = (R.card : ℝ) * (S / P) := by simp
      _ ≤ (2 * P) * (S / P) := mul_le_mul_of_nonneg_right hRows (div_nonneg hS hP.le)
      _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ hP.ne']
    -- All other inputs give partition indices; their fibers inject into large prime divisors.
    let idx (p : Sigma (fun _ : ℕ ↦ ℕ)) := (p.1 * p.2 + 1) / 24
    have hData {p : Sigma (fun _ : ℕ ↦ ℕ)} (hp : p ∈ R.sigma G) :
        p.1 ∈ R ∧ (p.2 : ℝ) ≤ S ∧ 0 < p.2 ∧ p.2 ≡ 19 [MOD 24] ∧
          faberCoeff p.1 p.2 = j ∧ ¬p.1 ∣ p.2 := by
      obtain ⟨hl, ht⟩ := Finset.mem_sigma.mp hp
      obtain ⟨he, hnd⟩ := Finset.mem_filter.mp ht
      obtain ⟨hle, htpos, htgrade, htparity⟩ := (mem_boundedIndices hS).mp he
      exact ⟨hl, hle, htpos, htgrade, htparity, hnd⟩
    have hIndex {p : Sigma (fun _ : ℕ ↦ ℕ)} (hp : p ∈ R.sigma G) :
        24 * idx p = p.1 * p.2 + 1 := by
      have hg := (ordinaryRowPrimes_spec (hData hp).1).2.1
      have hd := (entry_grade_iff hg).mpr (hData hp).2.2.2.1
      exact (mul_comm _ _).trans (Nat.div_mul_cancel hd)
    have hProduct {p : Sigma (fun _ : ℕ ↦ ℕ)} (hp : p ∈ R.sigma G) :
        (↑(p.1 * p.2) : ℝ) ≤ Z / 2 := by
      rw [Nat.cast_mul]
      calc
        _ ≤ (2 * P) * S := mul_le_mul (ordinaryRowPrimes_spec (hData hp).1).2.2.2
          (hData hp).2.1 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by linarith only [hPS]
    have hGoodNat : (R.sigma G).card ≤ K * partCount j Z := by
      let T := boundedIndices Z (fun n ↦ (partitionNumber n : ZMod 2) = j)
      have hmap : (R.sigma G).image idx ⊆ T := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hl, _, _, ht, hj, hnd⟩ := hData hp
        obtain ⟨hprime, hg, _, _⟩ := ordinaryRowPrimes_spec hl
        apply (mem_boundedIndices hZpos.le).mpr
        refine ⟨?_, (rowCoeff_of_not_dvd hprime hg (hFormula _ hl _) ht hnd).symm.trans hj⟩
        have heq : 24 * (idx p : ℝ) = (↑(p.1 * p.2) : ℝ) + 1 := by exact_mod_cast hIndex hp
        linarith only [heq, hProduct hp, hZ]
      rw [partCount, countUpTo_eq_card_boundedIndices hZpos.le]
      refine (Finset.card_le_mul_card_image (R.sigma G) K (f := idx) ?_).trans
        (Nat.mul_le_mul_left _ (Finset.card_le_card hmap))
      · intro n hn
        obtain ⟨p, hp, hpn⟩ := Finset.mem_image.mp hn
        let F := (R.sigma G).filter (fun a ↦ idx a = n)
        let m := 24 * n - 1
        let D := m.primeFactors.filter (fun ℓ : ℕ ↦ P ≤ (ℓ : ℝ))
        have hval {a : Sigma (fun _ : ℕ ↦ ℕ)} (ha : a ∈ F) : a.1 * a.2 = m := by
          obtain ⟨haG, haidx⟩ := Finset.mem_filter.mp ha
          have heq := hIndex haG
          rw [haidx] at heq
          dsimp only [m]
          omega
        have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hp, hpn⟩
        have hm : 0 < m := by
          rw [← hval hpF]
          exact Nat.mul_pos (ordinaryRowPrimes_spec (hData hp).1).1.pos (hData hp).2.2.1
        have hmZ : (m : ℝ) ≤ Z := by
          rw [← hval hpF]
          linarith only [hProduct hp, hZpos]
        have hcard : F.card ≤ D.card := by
          apply Finset.card_le_card_of_injOn Sigma.fst
          · intro a ha
            obtain ⟨hprime, _, hPa, _⟩ :=
              ordinaryRowPrimes_spec (hData (Finset.mem_filter.mp ha).1).1
            exact Finset.mem_filter.mpr
              ⟨hprime.mem_primeFactors ⟨a.2, (hval ha).symm⟩ hm.ne', hPa⟩
          · intro a ha b hb hab
            have hmul := (hval ha).trans (hval hb).symm
            have hprime := (ordinaryRowPrimes_spec (hData (Finset.mem_filter.mp ha).1).1).1
            have hsnd : a.2 = b.2 :=
              Nat.eq_of_mul_eq_mul_left hprime.pos (by simpa only [← hab] using hmul)
            exact Sigma.ext hab (heq_of_eq hsnd)
        have hbound : (D.card : ℝ) ≤ 1 / x := calc
          _ ≤ Real.log (m : ℝ) / Real.log P := Rows.card_large_primeFactors_le hm hP₁
          _ ≤ Real.log Z / Real.log P := div_le_div_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos'.mpr hm) hmZ) (Real.log_pos hP₁).le
          _ = _ := hLogRatio
        exact hcard.trans (Nat.cast_le.mp (hbound.trans hK.le))
    have hGood : (∑ ℓ ∈ R, ((G ℓ).card : ℝ)) ≤ (K : ℝ) * partCount j Z := by
      exact_mod_cast (by rwa [Finset.card_sigma] at hGoodNat :
        (∑ ℓ ∈ R, (G ℓ).card) ≤ K * partCount j Z)
    simp only [hSplit, Finset.sum_add_distrib]
    calc
      _ ≤ (K : ℝ) * partCount j Z + 2 * S := add_le_add hGood hBad
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hK₂ hS)
  · intro ℓ hℓ
    obtain ⟨hp, hg, _, _⟩ := ordinaryRowPrimes_spec hℓ
    refine ⟨fun t _ ht ↦ rowCoeff_support hp hg (hFormula ℓ hℓ t) ht, ?_⟩
    intro U _
    unfold ordinaryRowEntries rowInputCount
    apply congrArg (fun Q : ℕ → Prop ↦ countUpTo Q U)
    funext t
    have hsum : shiftDivisorSum ordinaryComparison.F ℓ t = faberCoeff ℓ t := by
      simpa [shiftDivisorSum, ordinaryComparison, ComparisonData.unrestricted, delta] using
        (hFormula ℓ hℓ t).symm
    rw [hsum]
    simp [RowInputIndex, ordinaryComparison, ComparisonData.unrestricted, and_assoc]

end PartitionParityEtaPowers.Exponents
