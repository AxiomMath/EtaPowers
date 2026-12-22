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
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.Rows.Objects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Objectives.MeanSieve
import PartitionParityEtaPowers.Objectives.PrimitiveShifts
import PartitionParityEtaPowers.Reduction.ComparisonGrade
import PartitionParityEtaPowers.Rows.Conic
import PartitionParityEtaPowers.Rows.DivisorAllowance
import PartitionParityEtaPowers.Rows.Progression
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveShiftSetMax

/-! # Distinct forced columns on a common plateau -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open scoped BigOperators

/-! ### Row grades and the zero right-hand side of the collision equation -/

private def rowInputs (D : LocalData) (l : ℕ) (U : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊U⌋₊ + 1)).filter fun t ↦
    RowInputIndex D t ∧ shiftDivisorSum D.F l t = 1

private theorem mem_rowInputs {D : LocalData} {l t : ℕ} {U : ℝ} (hU : 0 ≤ U) :
    t ∈ rowInputs D l U ↔
      (t : ℝ) ≤ U ∧ RowInputIndex D t ∧ shiftDivisorSum D.F l t = 1 := by
  classical
  simp [rowInputs, Nat.le_floor_iff hU]

private theorem card_rowInputs (D : LocalData) (l : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    (rowInputs D l U).card = rowInputCount D l U := by
  rw [rowInputCount, countUpTo, ← Set.ncard_coe_finset]
  congr 1
  ext t
  exact mem_rowInputs hU

private theorem coprime_of_chi_ne_zero {p t : ℕ} (hp : p.Prime)
    (h : chi p (t : ℤ) ≠ 0) : t.Coprime p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa [Nat.Coprime, Int.gcd_natCast_natCast] using
    (mt jacobiSym.eq_zero_iff_not_coprime.mpr h : ¬((t : ℤ).gcd p ≠ 1))

private theorem not_dvd_of_input {D : LocalData} {p t : ℕ} (hp : p ∈ D.S)
    (ht : RowInputIndex D t) : ¬p ∣ t := by
  have pp := (D.primes p hp).1
  have : NeZero p := ⟨pp.ne_zero⟩
  have h : (-(t : ℤ)).gcd p = 1 := by
    by_contra h
    have hz : chi p (-(t : ℤ)) = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr h
    rw [ht.2.2 p hp] at hz
    norm_num at hz
  exact pp.coprime_iff_not_dvd.mp (by simpa [Nat.Coprime, Nat.gcd_comm] using h)

private theorem shift_mem_data {D : LocalData} {j : ℕ} (hj : j ∈ shiftSet D.F D.S) :
    0 < j ∧ j.primeFactors ⊆ D.S ∧ D.M ∣ j := by
  classical
  simp only [shiftSet, Finset.mem_filter] at hj
  exact ⟨hj.2.1, hj.2.2.1, hj.2.2.2.1⟩

private theorem rowPrime_data {D : LocalData} {R : RowPrimeClass D} (hR : R.MatchesHecke)
    {P : ℝ} {l : ℕ} (hl : l ∈ dyadicPrimes R.RowPrime P) :
    D.ShiftIndex l ∧ l ≡ 5 * D.g [MOD 24] := by
  classical
  have h := Finset.mem_filter.mp (by simpa only [dyadicPrimes] using hl)
  obtain ⟨hlt, hfrob, hsign⟩ := h.2
  have hprime := (Finset.mem_filter.mp (by simpa only [shiftIntervalPrimes] using h.1)).2
  refine ⟨⟨hprime.pos, Nat.Coprime.mul_right ?_ ?_, hsign⟩,
    (hR l hprime hlt hfrob).1.trans R.alpha_grade⟩
  · exact hprime.coprime_iff_not_dvd.mpr fun hd ↦ by
      rcases hprime.dvd_mul.mp (show l ∣ 2 * 3 from hd) with h2 | h3
      · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide) h2).trans (by decide))
      · exact (not_le_of_gt hlt) (Nat.le_of_dvd (by decide) h3)
  · exact Nat.Coprime.prod_right fun p hp ↦ coprime_of_chi_ne_zero (D.primes p hp).1
      (by
        change chi p (l : ℤ) ≠ 0
        rw [hsign p hp]
        rcases D.signs p hp with h | h <;> simp [h])

private theorem unit_sq_grade {a : ℕ} (ha : a.Coprime 6) : (a : ZMod 24) ^ 2 = 1 := by
  simpa only [pow_two, Nat.cast_mul, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff ..).mpr (Reduction.mul_self_modEq_one ha)

private theorem exists_odd_argument {D : LocalData} {l t : ℕ} (hl : 0 < l) (ht : 0 < t)
    (h : shiftDivisorSum D.F l (t : ℤ) ≠ 0) :
    ∃ e ∈ (l.gcd t).divisors, ∃ n : ℕ, 0 < n ∧ l * t = e ^ 2 * n ∧
      shiftDivisorArgument l (t : ℤ) e = (n : ℤ) ∧ delta D.F n = 1 := by
  obtain ⟨e, he, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hem : e ∈ (l.gcd t).divisors := by simpa [shiftCommonDivisors] using he
  have hed := Nat.dvd_of_mem_divisors hem
  have hep := Nat.pos_of_mem_divisors hem
  have hd : e ^ 2 ∣ l * t := by
    rw [pow_two]
    exact Nat.mul_dvd_mul (hed.trans (Nat.gcd_dvd_left _ _)) (hed.trans (Nat.gcd_dvd_right _ _))
  let n := l * t / e ^ 2
  have hmul : e ^ 2 * n = l * t := Nat.mul_div_cancel' hd
  have hn : 0 < n := by
    by_contra! h0
    have : n = 0 := Nat.le_zero.mp h0
    simp [this, hl.ne', ht.ne'] at hmul
  have harg : shiftDivisorArgument l (t : ℤ) e = (n : ℤ) := by
    simp only [shiftDivisorArgument, n, Int.natCast_div, Nat.cast_mul, Nat.cast_pow]
  refine ⟨e, hem, n, hn, hmul.symm, harg, ?_⟩
  rw [harg] at he'
  exact Fin.eq_one_of_ne_zero _ he'

private theorem input_grade {D : LocalData} {l t : ℕ} (hl : D.ShiftIndex l)
    (hg : l ≡ 5 * D.g [MOD 24]) (ht : 0 < t) (hargs : D.ShiftArguments l (t : ℤ))
    (h : shiftDivisorSum D.F l (t : ℤ) ≠ 0) : t ≡ 19 [MOD 24] := by
  obtain ⟨e, he, n, _, hmul, hn, hn'⟩ := exists_odd_argument hl.1 ht h
  have he6 : e.Coprime 6 := (hl.2.1.coprime_dvd_right (dvd_mul_right 6 D.M)).coprime_dvd_left
    ((Nat.dvd_of_mem_divisors he).trans (Nat.gcd_dvd_left _ _))
  have hng := (hargs e (by simpa [shiftCommonDivisors] using he)).2.2
    (by rw [hn, hn']; exact one_ne_zero)
  rw [hn] at hng
  have hz : ((n : ZMod 24) + D.g) = 0 := by
    have hh : 24 ∣ n + D.g := by exact_mod_cast hng
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (n + D.g) 24).mpr hh
  have hm := congrArg (fun k : ℕ ↦ (k : ZMod 24)) hmul
  push_cast at hm
  rw [unit_sq_grade he6, one_mul, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hg] at hm
  push_cast at hm
  have h5 : (5 : ZMod 24) * (D.g : ZMod 24) * (t : ZMod 24) = -(D.g : ZMod 24) :=
    hm.trans (eq_neg_of_add_eq_zero_left hz)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change (t : ZMod 24) = 19
  calc
    (t : ZMod 24) = (5 : ZMod 24) ^ 2 * (D.g : ZMod 24) ^ 2 * t := by
      rw [unit_sq_grade D.unit_grade, show (5 : ZMod 24) ^ 2 = 1 by decide, one_mul, one_mul]
    _ = 5 * (D.g : ZMod 24) * (5 * (D.g : ZMod 24) * t) := by ring
    _ = -(5 * (D.g : ZMod 24) ^ 2) := by rw [h5]; ring
    _ = 19 := by rw [unit_sq_grade D.unit_grade]; decide

private theorem no_zero_collision {D : LocalData} {j J t t' : ℕ}
    (hj : j ∈ shiftSet D.F D.S) (hJ : J ∈ shiftSet D.F D.S)
    (ht : RowInputIndex D t) (ht' : RowInputIndex D t')
    (h : J * t' = j * t) : j = J ∧ t' = t := by
  obtain ⟨hj0, hjs, _⟩ := shift_mem_data hj
  obtain ⟨hJ0, hJs, _⟩ := shift_mem_data hJ
  have he : j = J := by
    refine Nat.eq_of_factorization_eq' hj0.ne' hJ0.ne' (Finsupp.ext fun p ↦ ?_)
    by_cases hp : p ∈ D.S
    · have hh := congrArg (fun n : ℕ ↦ n.factorization p) h
      simpa [Nat.factorization_mul hJ0.ne' ht'.1.ne', Nat.factorization_mul hj0.ne' ht.1.ne',
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_input hp ht),
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_input hp ht')] using hh.symm
    · have hz (k : ℕ) (hk : k.primeFactors ⊆ D.S) : k.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact fun hs ↦ hp (hk hs))
      rw [hz j hjs, hz J hJs]
  exact ⟨he, Nat.eq_of_mul_eq_mul_left hJ0 (by simpa only [he] using h)⟩

/-! ### Candidate and excluded roots -/

private def column (D : LocalData) (B t u : ℕ) : ℕ :=
  (B * t + u ^ 2) / shiftBound D.F D.S

private def columnRoots (D : LocalData) (B t : ℕ) (W : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊W⌋₊ + 1)).filter fun u ↦ 0 < u ∧
    W / 3 < (u : ℝ) ∧ (u : ℝ) < W / 2 ∧ u.Coprime (6 * D.M) ∧
    shiftBound D.F D.S ∣ B * t + u ^ 2 ∧ D.ShiftIndex (column D B t u)

private theorem card_columnRoots {D : LocalData} (hD : D.Restricted) {B t : ℕ}
    (hB : IsPowerOfFour B) (hB' : 16 ≤ B) (ht : RowInputIndex D t) {W : ℝ}
    (hW : 24 * (6 * (shiftBound D.F D.S : ℝ) * D.M) ≤ W) :
    W / (12 * (6 * (shiftBound D.F D.S : ℝ) * D.M)) ≤ (columnRoots D B t W).card := by
  classical
  let J := shiftBound D.F D.S
  let q := 6 * J * D.M
  have hJ : 0 < J := (shift_mem_data (primitiveShiftSet_max D hD).1).1
  have hM : 0 < D.M := Finset.prod_pos fun p hp ↦ (D.primes p hp).1.pos
  have hq : 0 < q := by dsimp [q]; positivity
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hwq : 24 * (q : ℝ) ≤ W := by simpa [q, J] using hW
  have hw : 0 < W := lt_of_lt_of_le (show 0 < 24 * (q : ℝ) by positivity) hwq
  obtain ⟨a, ha⟩ := exists_column_progression D hD B t hB hB' ht
  let L := ⌊W / (3 * (q : ℝ))⌋₊ + 1
  let H := ⌊W / (2 * (q : ℝ))⌋₊
  let f (k : ℕ) := a % q + q * k
  have hfloorL : (L : ℝ) ≤ W / (3 * (q : ℝ)) + 1 := by
    dsimp [L]
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (show 0 ≤ W / (3 * (q : ℝ)) by positivity)) _
  have hfloorH : W / (2 * (q : ℝ)) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLH : W / (12 * (q : ℝ)) ≤ (H : ℝ) - L := by
    have h1 : 2 ≤ W / (12 * (q : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hc : W / (2 * (q : ℝ)) - W / (3 * (q : ℝ)) = 2 * (W / (12 * (q : ℝ))) := by
      field_simp
      ring
    linarith
  have hLH' : L ≤ H := by
    have hw' : 0 ≤ W / (12 * (q : ℝ)) := by positivity
    exact_mod_cast (show (L : ℝ) ≤ H by linarith only [hLH, hw'])
  have hcount : (Finset.Ico L H).card ≤ (columnRoots D B t W).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro k hk
      obtain ⟨hkl, hkh⟩ := Finset.mem_Ico.mp hk
      have hlow : W / (3 * (q : ℝ)) < (k : ℝ) :=
        (show W / (3 * (q : ℝ)) < (L : ℝ) by
          simpa only [L, Nat.cast_add, Nat.cast_one] using
            Nat.lt_floor_add_one (W / (3 * (q : ℝ)))).trans_le (by exact_mod_cast hkl)
      have hhigh : (k : ℝ) + 1 ≤ W / (2 * (q : ℝ)) :=
        (by exact_mod_cast hkh : (k : ℝ) + 1 ≤ H).trans (Nat.floor_le (by positivity))
      have ham : (a % q : ℕ) < q := Nat.mod_lt a hq
      have hf : (f k : ℝ) = (a % q : ℕ) + (q : ℝ) * k := by simp [f]
      have hflo : W / 3 < (f k : ℝ) := by
        have hh := (div_lt_iff₀ (show 0 < 3 * (q : ℝ) by positivity)).mp hlow
        rw [hf]
        nlinarith only [hh, Nat.cast_nonneg (α := ℝ) (a % q)]
      have hfhi : (f k : ℝ) < W / 2 := by
        have hh := (le_div_iff₀ (show 0 < 2 * (q : ℝ) by positivity)).mp hhigh
        have hham : (↑(a % q) : ℝ) < q := by exact_mod_cast ham
        rw [hf]
        nlinarith only [hh, hham]
      have hfpos : 0 < f k := by exact_mod_cast (show 0 < (f k : ℝ) by linarith)
      have hfmod : f k ≡ a [MOD q] := by simp [f, Nat.ModEq, Nat.add_mod]
      obtain ⟨hf6, hfM, hfdvd, hfidx⟩ := ha (f k) hfpos hfmod
      have hf6' : (f k).Coprime 6 := by
        rw [Nat.Coprime, hf6.gcd_eq]; decide
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hw.le).mpr ?_)),
        hfpos, hflo, hfhi, hf6'.mul_right hfM, hfdvd, hfidx⟩
      linarith
    · intro k _ m _ he
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  have hcount' : ((H - L : ℕ) : ℝ) ≤ (columnRoots D B t W).card := by exact_mod_cast (by
    simpa only [Nat.card_Ico] using hcount)
  have h := hLH.trans (by simpa only [Nat.cast_sub hLH'] using hcount')
  simpa only [q, J, Nat.cast_mul, Nat.cast_ofNat] using h

private def collisionRhs (B j J t t' : ℕ) : ℤ := (B : ℤ) * ((J : ℤ) * t' - (j : ℤ) * t)

private def excluded (V : Finset ℕ) (W : ℝ) (j J : ℕ) (N : ℤ) : Finset ℕ := by
  classical
  exact V.filter fun u ↦ N ≠ 0 ∧ ∃ v : ℕ, (v : ℝ) ≤ W ∧
    (j : ℤ) * u ^ 2 - (J : ℤ) * v ^ 2 = N

private theorem card_excluded_le {V : Finset ℕ} {W : ℝ} (hW : 0 ≤ W)
    (hV : ∀ u ∈ V, (u : ℝ) ≤ W) (j J : ℕ) (N : ℤ) :
    (excluded V W j J N).card ≤
      {uv : ℕ × ℕ | (uv.1 : ℝ) ≤ W ∧ (uv.2 : ℝ) ≤ W ∧
        (j : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 = N}.ncard := by
  classical
  let cover := Finset.range (⌊W⌋₊ + 1)
  let bounds := (cover ×ˢ cover).filter fun uv ↦
    (j : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 = N
  have hb : (↑bounds : Set (ℕ × ℕ)) = {uv | (uv.1 : ℝ) ≤ W ∧ (uv.2 : ℝ) ≤ W ∧
      (j : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 = N} := by
    ext uv
    simp [bounds, cover, Nat.le_floor_iff hW, and_assoc]
  rw [← hb, Set.ncard_coe_finset]
  have hv (u : ℕ) (hu : u ∈ excluded V W j J N) := (Finset.mem_filter.mp hu).2.2
  let f (u : ℕ) : ℕ × ℕ := (u, if hu : u ∈ excluded V W j J N then (hv u hu).choose else 0)
  refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h ↦ congrArg Prod.fst h)
  intro u hu
  rw [hb]
  have hu' : u ∈ excluded V W j J N := hu
  simpa only [Set.mem_ofPred_eq, f, dite_eq_left hu'] using
    And.intro (hV u (Finset.mem_filter.mp hu').1) (hv u hu').choose_spec

private def survivors (D : LocalData) (l B t : ℕ) (U : ℝ) : Finset ℕ := by
  classical
  let J := shiftBound D.F D.S
  let W := Real.sqrt ((B : ℝ) * U)
  let V := columnRoots D B t W
  exact V \ ((shiftSet D.F D.S ×ˢ rowInputs D l U).biUnion fun jt ↦
    excluded V W jt.1 J (collisionRhs B jt.1 J t jt.2))

private theorem dilated_root_equation {B j s v M : ℕ}
    (hv : v ∈ dilatedShiftRoots B (j * s) M) :
    let t := (j * s - v ^ 2) / B
    0 < t ∧ v.Coprime (6 * M) ∧ B * t + v ^ 2 = j * s := by
  classical
  obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hv
  have ⟨hc, hl⟩ := (Finset.mem_filter.mp hr).2
  simp only [one_mul] at hl
  have he := Nat.mul_div_cancel' hd
  refine ⟨?_, hc, ?_⟩
  · by_contra! hn
    rw [Nat.le_zero.mp hn, mul_zero] at he
    omega
  · rw [he]; omega

private theorem square_shift_sign {D : LocalData} {B j s v t : ℕ}
    (hB : IsPowerOfFour B) (hj : j ∈ shiftSet D.F D.S) (hv : v.Coprime (6 * D.M))
    (h : B * t + v ^ 2 = j * s) (p : ℕ) (hp : p ∈ D.S) : chi p (-(t : ℤ)) = 1 := by
  have hpM : p ∣ D.M := Finset.dvd_prod_of_mem id hp
  have hpj := hpM.trans (shift_mem_data hj).2.2
  have hgcd : (v : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hv.coprime_dvd_right (hpM.trans (dvd_mul_left D.M 6))
  have hp' := D.primes p hp
  have hodd : Odd p := hp'.1.odd_of_ne_two (by omega)
  obtain ⟨k, rfl⟩ := hB
  have hb : jacobiSym ((4 : ℤ) ^ k) p = 1 := by
    simp [jacobiSym.pow_left, jacobiSym.at_four hodd]
  have hmod : (-(4 : ℤ) ^ k * (t : ℤ)) ≡ (v : ℤ) ^ 2 [ZMOD (p : ℤ)] := by
    apply Int.modEq_of_dvd
    have h' : (4 : ℤ) ^ k * t + (v : ℤ) ^ 2 = (j : ℤ) * s := by exact_mod_cast h
    have hd : (p : ℤ) ∣ (j : ℤ) * s := (Int.natCast_dvd_natCast.mpr hpj).trans (dvd_mul_right _ _)
    convert hd using 1
    linarith only [h']
  have he := jacobiSym.mod_left' hmod
  rw [neg_mul, ← mul_neg, jacobiSym.mul_left, hb, one_mul, jacobiSym.sq_one' hgcd] at he
  exact he

private theorem survivor_top {D : LocalData} {l B t u : ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hB : 0 < B) (hJ : 0 < shiftBound D.F D.S)
    (ht : t ∈ rowInputs D l (U / 4)) (hu : u ∈ survivors D l B t U) :
    let J := shiftBound D.F D.S
    let s := column D B t u
    D.ShiftIndex s ∧ (s : ℝ) < B * U / (2 * J) ∧ J * s = B * t + u ^ 2 ∧
      u ∈ dilatedShiftRoots B (J * s) D.M ∧
      shiftDivisorSum D.F l (((J * s - u ^ 2) / B : ℕ) : ℤ) = 1 := by
  classical
  dsimp only
  let J := shiftBound D.F D.S
  let s := column D B t u
  let W := Real.sqrt ((B : ℝ) * U)
  obtain ⟨htle, htpos, htval⟩ := (mem_rowInputs (by positivity)).mp ht
  have huv : u ∈ columnRoots D B t W := (Finset.mem_sdiff.mp hu).1
  obtain ⟨hu0, _, huhi, huc, hd, hs⟩ := (Finset.mem_filter.mp huv).2
  have heq : J * s = B * t + u ^ 2 := Nat.mul_div_cancel' hd
  have hW : W ^ 2 = (B : ℝ) * U := Real.sq_sqrt (by positivity)
  have hu2 : (u : ℝ) ^ 2 < (B : ℝ) * U / 4 := by
    have hw : 0 ≤ W := Real.sqrt_nonneg _
    nlinarith only [hW, mul_pos (sub_pos.mpr huhi) (show 0 < W / 2 + u by positivity)]
  have hsc : (s : ℝ) < B * U / (2 * J) := by
    have heq' : (J : ℝ) * s = (B : ℝ) * t + (u : ℝ) ^ 2 := by exact_mod_cast heq
    apply (lt_div_iff₀ (show 0 < 2 * (J : ℝ) by positivity)).mpr
    linarith only [heq', hu2, mul_le_mul_of_nonneg_left htle (Nat.cast_nonneg B)]
  have huLt : u ^ 2 < J * s := by
    rw [heq]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos hB htpos.1)
  have hdiv : J * s - u ^ 2 = B * t := by rw [heq, Nat.add_sub_cancel]
  have hum : u ∈ dilatedShiftRoots B (J * s) D.M := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu0, ?_⟩, huc, by simpa using huLt⟩,
      by rw [hdiv]; exact dvd_mul_right _ _⟩
    simpa only [Nat.div_one] using Nat.le_sqrt'.mpr huLt.le
  exact ⟨hs, hsc, heq, hum, by rw [hdiv, Nat.mul_div_cancel_left _ hB]; exact htval⟩

private theorem survivor_unique {D : LocalData} (hD : D.Restricted)
    {l B t u : ℕ} {U : ℝ} (hl : D.ShiftIndex l) (hlg : l ≡ 5 * D.g [MOD 24])
    (hU : 0 ≤ U) (hB : IsPowerOfFour B) (hB0 : 0 < B)
    (ht : t ∈ rowInputs D l (U / 4)) (hu : u ∈ survivors D l B t U)
    {j v : ℕ} (hj : j ∈ shiftSet D.F D.S)
    (hv : v ∈ dilatedShiftRoots B (j * column D B t u) D.M)
    (ha : D.ShiftArguments l (((j * column D B t u - v ^ 2) / B : ℕ) : ℤ))
    (hne : shiftDivisorSum D.F l (((j * column D B t u - v ^ 2) / B : ℕ) : ℤ) ≠ 0) :
    j = shiftBound D.F D.S ∧ v = u := by
  classical
  let J := shiftBound D.F D.S
  let s := column D B t u
  let t' := (j * s - v ^ 2) / B
  let W := Real.sqrt ((B : ℝ) * U)
  obtain ⟨hJm, hmax⟩ := primitiveShiftSet_max D hD
  have hJ : 0 < J := (shift_mem_data hJm).1
  obtain ⟨_, hsc, hEq, _, _⟩ := survivor_top hU hB0 hJ ht hu
  obtain ⟨ht'0, hvc, hvEq⟩ := dilated_root_equation hv
  have hEq' : (B : ℝ) * t' + (v : ℝ) ^ 2 = (j : ℝ) * s := by exact_mod_cast hvEq
  have hB0' : 0 < (B : ℝ) := by exact_mod_cast hB0
  have hjs : (j : ℝ) * s < (B : ℝ) * U := calc
    (j : ℝ) * s ≤ (J : ℝ) * s := mul_le_mul_of_nonneg_right (by exact_mod_cast (hmax j hj).1)
      (Nat.cast_nonneg s)
    _ < (B : ℝ) * U / 2 := by
      have hh := (lt_div_iff₀ (show 0 < 2 * (J : ℝ) by positivity)).mp hsc
      linarith only [hh]
    _ ≤ (B : ℝ) * U := by nlinarith only [mul_nonneg hB0'.le hU]
  have ht'le : (t' : ℝ) ≤ U := by
    apply le_of_mul_le_mul_left (a := (B : ℝ)) _ hB0'
    linarith only [hjs, hEq', sq_nonneg (v : ℝ)]
  have hvle : (v : ℝ) ≤ W := by
    apply (Real.le_sqrt (Nat.cast_nonneg v) (by positivity)).mpr
    linarith only [hjs, hEq', mul_nonneg hB0'.le (Nat.cast_nonneg (α := ℝ) t')]
  have ht'idx : RowInputIndex D t' := ⟨ht'0, input_grade hl hlg ht'0 ha hne,
    fun p hp ↦ square_shift_sign hB hj hvc hvEq p hp⟩
  have ht'm : t' ∈ rowInputs D l U := (mem_rowInputs hU).mpr
    ⟨ht'le, ht'idx, Fin.eq_one_of_ne_zero _ hne⟩
  have hconic : (j : ℤ) * u ^ 2 - (J : ℤ) * v ^ 2 = collisionRhs B j J t t' := by
    have h1 : (J : ℤ) * s = (B : ℤ) * t + (u : ℤ) ^ 2 := by exact_mod_cast hEq
    have h2 : (B : ℤ) * t' + (v : ℤ) ^ 2 = (j : ℤ) * s := by exact_mod_cast hvEq
    dsimp [collisionRhs]
    linear_combination -(J : ℤ) * h2 - (j : ℤ) * h1
  have hu' := Finset.mem_sdiff.mp hu
  have hz : collisionRhs B j J t t' = 0 := by
    by_contra hh
    exact hu'.2 (Finset.mem_biUnion.mpr ⟨(j, t'), Finset.mem_product.mpr ⟨hj, ht'm⟩,
      Finset.mem_filter.mpr ⟨hu'.1, hh, v, hvle, hconic⟩⟩)
  have hprod : J * t' = j * t := by
    have hBz : (B : ℤ) ≠ 0 := by exact_mod_cast hB0.ne'
    have hh := (mul_eq_zero.mp hz).resolve_left hBz
    exact_mod_cast (sub_eq_zero.mp hh)
  have htidx := ((mem_rowInputs (by positivity)).mp ht).2.1
  obtain ⟨hjEq, htEq⟩ := no_zero_collision hj hJm htidx ht'idx hprod
  refine ⟨hjEq, ?_⟩
  change B * t' + v ^ 2 = j * s at hvEq
  rw [hjEq, htEq] at hvEq
  change J * s = B * t + u ^ 2 at hEq
  have he : v ^ 2 = u ^ 2 := Nat.add_left_cancel (hvEq.trans hEq)
  exact (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)) he

private theorem card_survivors {D : LocalData} (hD : D.Restricted) {l B t : ℕ} {U L : ℝ}
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hB : IsPowerOfFour B) (hB' : 16 ≤ B) (ht : RowInputIndex D t)
    (hW : 24 * (6 * (shiftBound D.F D.S : ℝ) * D.M) ≤ Real.sqrt ((B : ℝ) * U))
    (hsmall : (shiftSet D.F D.S).card * (rowInputCount D l U : ℝ) * L ≤
      Real.sqrt ((B : ℝ) * U) / (24 * (6 * (shiftBound D.F D.S : ℝ) * D.M)))
    (hconic : ∀ j ∈ shiftSet D.F D.S, ∀ t' ∈ rowInputs D l U,
      let J := shiftBound D.F D.S
      let N := collisionRhs B j J t t'
      let W := Real.sqrt ((B : ℝ) * U)
      N ≠ 0 → (({uv : ℕ × ℕ | (uv.1 : ℝ) ≤ W ∧ (uv.2 : ℝ) ≤ W ∧
        (j : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 = N}.ncard : ℕ) : ℝ) ≤ L) :
    Real.sqrt ((B : ℝ) * U) / (24 * (6 * (shiftBound D.F D.S : ℝ) * D.M)) ≤
      (survivors D l B t U).card := by
  classical
  let J := shiftBound D.F D.S
  let W := Real.sqrt ((B : ℝ) * U)
  let V := columnRoots D B t W
  let T := shiftSet D.F D.S ×ˢ rowInputs D l U
  let bad (jt : ℕ × ℕ) := excluded V W jt.1 J (collisionRhs B jt.1 J t jt.2)
  have hV (u : ℕ) (hu : u ∈ V) : (u : ℝ) ≤ W := by
    have hh := (Finset.mem_filter.mp hu).2.2.2.1
    linarith only [hh, Real.sqrt_nonneg ((B : ℝ) * U)]
  have hb (jt : ℕ × ℕ) (hjt : jt ∈ T) : ((bad jt).card : ℝ) ≤ L := by
    obtain ⟨hj, ht'⟩ := Finset.mem_product.mp hjt
    by_cases hN : collisionRhs B jt.1 J t jt.2 = 0
    · simpa [bad, excluded, hN] using hL
    · have hle : ((bad jt).card : ℝ) ≤
          (({uv : ℕ × ℕ | (uv.1 : ℝ) ≤ W ∧ (uv.2 : ℝ) ≤ W ∧
            (jt.1 : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 =
              collisionRhs B jt.1 J t jt.2}.ncard : ℕ) : ℝ) := by
        exact_mod_cast card_excluded_le (Real.sqrt_nonneg _) hV jt.1 J
          (collisionRhs B jt.1 J t jt.2)
      exact hle.trans (hconic jt.1 hj jt.2 ht' hN)
  have hbad : ((T.biUnion bad).card : ℝ) ≤ (T.card : ℝ) * L := by
    have hh : ((T.biUnion bad).card : ℝ) ≤ ∑ jt ∈ T, ((bad jt).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : (T.biUnion bad).card ≤ ∑ jt ∈ T, (bad jt).card)
    exact hh.trans (by simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul T _ L hb)
  have hcard : ((V ∩ T.biUnion bad).card : ℝ) + (survivors D l B t U).card = V.card := by
    exact_mod_cast Finset.card_inter_add_card_sdiff V (T.biUnion bad)
  have hi : ((V ∩ T.biUnion bad).card : ℝ) ≤ (T.biUnion bad).card := by
    exact_mod_cast Finset.card_le_card
      (Finset.inter_subset_right : V ∩ T.biUnion bad ⊆ T.biUnion bad)
  have hV' := card_columnRoots hD hB hB' ht hW
  have hp : ((T.card : ℝ) * L) = (shiftSet D.F D.S).card * (rowInputCount D l U : ℝ) * L := by
    simp only [T, Finset.card_product, card_rowInputs D l hU, Nat.cast_mul]
  rw [hp] at hbad
  let q := 6 * (J : ℝ) * D.M
  change W / (12 * q) ≤ (V.card : ℝ) at hV'
  change W / (24 * q) ≤ _
  have hscale : W / (12 * q) = 2 * (W / (24 * q)) := by
    rw [show 24 * q = 2 * (12 * q) by ring, div_mul_eq_div_div_swap, div_eq_mul_inv]
    ring
  rw [hscale] at hV'
  change _ ≤ W / (24 * q) at hsmall
  linarith only [hsmall, hbad, hi, hcard, hV']

/-! ### Sieved columns

`prop:alternative` keeps every common divisor, because a common divisor can move the
argument down.  Sieving the columns as in `lem:mean-sieve` makes every common divisor one,
which is what lets a single choice of inputs serve a whole interval of dilations. -/

/-- For restricted data the largest shift is the shift bound. -/
private theorem sup_shiftSet_eq_shiftBound {D : LocalData} (hD : D.Restricted) :
    (shiftSet D.F D.S).sup id = shiftBound D.F D.S :=
  le_antisymm (Finset.sup_le fun j hj ↦ ((primitiveShiftSet_max D hD).2 j hj).1)
    (Finset.le_sup (f := id) (primitiveShiftSet_max D hD).1)

/-- The column roots whose column passes the sieve of `lem:mean-sieve`. -/
private def sievedRoots (D : LocalData) (Z θ : ℝ) (l B t : ℕ) (U : ℝ) : Finset ℕ := by
  classical
  exact (columnRoots D B t (Real.sqrt ((B : ℝ) * U))).filter fun u ↦
    MeanSieveColumnOn Z θ (shiftSet D.F D.S) B l (column D B t u)

/-- The survivors whose column passes the sieve: the columns of `lem:interval`. -/
private def sieved (D : LocalData) (Z θ : ℝ) (l B t : ℕ) (U : ℝ) : Finset ℕ := by
  classical
  exact (survivors D l B t U).filter fun u ↦
    MeanSieveColumnOn Z θ (shiftSet D.F D.S) B l (column D B t u)

private theorem sieved_subset_survivors (D : LocalData) (Z θ : ℝ) (l B t : ℕ) (U : ℝ) :
    sieved D Z θ l B t U ⊆ survivors D l B t U := by
  classical
  exact Finset.filter_subset _ _

/-- A sieved column is prime to the opposite factor, so the divisor sum of `th:primshift`
has the single term at `e = 1`. -/
private theorem sieved_divisor_eq_one {D : LocalData} {Z θ : ℝ} {l B t u : ℕ} {U : ℝ}
    (hu : u ∈ sieved D Z θ l B t U) {j : ℕ} (hj : j ∈ shiftSet D.F D.S) {v : ℕ}
    (hv : v ∈ squareShiftRoots 1 (j * B * l) D.M) {e : ℕ}
    (he : e ∈ ((column D B t u).gcd (j * B * l - v ^ 2)).divisors) : e = 1 := by
  classical
  have hcol : MeanSieveColumnOn Z θ (shiftSet D.F D.S) B l (column D B t u) :=
    (Finset.mem_filter.mp hu).2
  have hv' := hv
  simp only [squareShiftRoots, Finset.mem_filter, Finset.mem_Icc, one_mul] at hv'
  have hcop := hcol.2 j hj v hv'.1.1 (hv'.2.1.coprime_dvd_right (dvd_mul_right 6 D.M)) hv'.2.2
  rw [show (column D B t u).gcd (j * B * l - v ^ 2) = 1 from hcop] at he
  exact Nat.dvd_one.mp (Nat.dvd_of_mem_divisors he)

/-- Every value the sieve counts is a sieved column root, once the residue class is the one
supplied by `exists_column_progression`. -/
private theorem meanSieveCountOn_le_card_sievedRoots {D : LocalData} (hD : D.Restricted)
    {B t l κ : ℕ} {U Z θ : ℝ} (hU : 0 < U) (hB : 0 < B)
    (hκ : ∀ u : ℕ, 0 < u → u ≡ κ [MOD 6 * shiftBound D.F D.S * D.M] →
      u ≡ 1 [MOD 6] ∧ u.Coprime D.M ∧ shiftBound D.F D.S ∣ B * t + u ^ 2 ∧
        D.ShiftIndex ((B * t + u ^ 2) / shiftBound D.F D.S)) :
    meanSieveCountOn Z θ U (shiftSet D.F D.S) D.M κ B l t
      ≤ (sievedRoots D Z θ l B t U).card := by
  classical
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hW : 0 < Real.sqrt ((B : ℝ) * U) := Real.sqrt_pos.mpr (by positivity)
  rw [← Set.ncard_coe_finset (sievedRoots D Z θ l B t U)]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  intro u hu
  obtain ⟨huW, hmodu, hlo, hhi, hcol⟩ := hu
  rw [sup_shiftSet_eq_shiftBound hD] at hmodu hcol
  have hupos : 0 < u := by
    by_contra hc
    have : u = 0 := by omega
    rw [this] at hlo
    simp only [Nat.cast_zero] at hlo
    linarith only [hlo, hW]
  obtain ⟨h6, hM, hdvd, hidx⟩ := hκ u hupos hmodu
  have h6' : u.Coprime 6 := by rw [Nat.Coprime, h6.gcd_eq]; decide
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, hcol⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_floor_iff hW.le).mpr ?_)), hupos, hlo, hhi, h6'.mul_right hM, hdvd, hidx⟩
  linarith only [hhi, hW]

/-- The sieved analogue of `card_survivors`: the sieve supplies the columns and the
competing inputs remove at most the collision allowance. -/
private theorem card_sieved {D : LocalData} (hD : D.Restricted) {l B t : ℕ} {U L cs : ℝ}
    (hU : 0 < U) (hB : IsPowerOfFour B) (hB' : 16 ≤ B)
    {Z θ : ℝ} {κ : ℕ}
    (hκ : ∀ u : ℕ, 0 < u → u ≡ κ [MOD 6 * shiftBound D.F D.S * D.M] →
      u ≡ 1 [MOD 6] ∧ u.Coprime D.M ∧ shiftBound D.F D.S ∣ B * t + u ^ 2 ∧
        D.ShiftIndex ((B * t + u ^ 2) / shiftBound D.F D.S))
    (hcount : cs ≤ (meanSieveCountOn Z θ U (shiftSet D.F D.S) D.M κ B l t : ℝ))
    (hL : 0 ≤ L)
    (hconic : ∀ j ∈ shiftSet D.F D.S, ∀ t' ∈ rowInputs D l U,
      let J := shiftBound D.F D.S
      let N := collisionRhs B j J t t'
      let W := Real.sqrt ((B : ℝ) * U)
      N ≠ 0 → (({uv : ℕ × ℕ | (uv.1 : ℝ) ≤ W ∧ (uv.2 : ℝ) ≤ W ∧
        (j : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 = N}.ncard : ℕ) : ℝ) ≤ L) :
    cs - (shiftSet D.F D.S).card * (rowInputCount D l U : ℝ) * L
      ≤ ((sieved D Z θ l B t U).card : ℝ) := by
  classical
  let J := shiftBound D.F D.S
  let W := Real.sqrt ((B : ℝ) * U)
  let V := columnRoots D B t W
  let T := shiftSet D.F D.S ×ˢ rowInputs D l U
  let bad (jt : ℕ × ℕ) := excluded V W jt.1 J (collisionRhs B jt.1 J t jt.2)
  have hV (u : ℕ) (hu : u ∈ V) : (u : ℝ) ≤ W := by
    have hh := (Finset.mem_filter.mp hu).2.2.2.1
    linarith only [hh, Real.sqrt_nonneg ((B : ℝ) * U)]
  have hb (jt : ℕ × ℕ) (hjt : jt ∈ T) : ((bad jt).card : ℝ) ≤ L := by
    obtain ⟨hj, ht'⟩ := Finset.mem_product.mp hjt
    by_cases hN : collisionRhs B jt.1 J t jt.2 = 0
    · simpa [bad, excluded, hN] using hL
    · have hle : ((bad jt).card : ℝ) ≤
          (({uv : ℕ × ℕ | (uv.1 : ℝ) ≤ W ∧ (uv.2 : ℝ) ≤ W ∧
            (jt.1 : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 =
              collisionRhs B jt.1 J t jt.2}.ncard : ℕ) : ℝ) := by
        exact_mod_cast card_excluded_le (Real.sqrt_nonneg _) hV jt.1 J
          (collisionRhs B jt.1 J t jt.2)
      exact hle.trans (hconic jt.1 hj jt.2 ht' hN)
  have hbad : ((T.biUnion bad).card : ℝ) ≤
      (shiftSet D.F D.S).card * (rowInputCount D l U : ℝ) * L := by
    have hh : ((T.biUnion bad).card : ℝ) ≤ ∑ jt ∈ T, ((bad jt).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : (T.biUnion bad).card ≤ ∑ jt ∈ T, (bad jt).card)
    calc ((T.biUnion bad).card : ℝ) ≤ ∑ jt ∈ T, ((bad jt).card : ℝ) := hh
      _ ≤ (T.card : ℝ) * L := by
          simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul T _ L hb
      _ = _ := by simp only [T, Finset.card_product, card_rowInputs D l hU.le, Nat.cast_mul]
  have hsub : sievedRoots D Z θ l B t U \ T.biUnion bad ⊆ sieved D Z θ l B t U := by
    intro u hu
    obtain ⟨hur, hub⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨huV, hucol⟩ := Finset.mem_filter.mp hur
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huV, hub⟩, hucol⟩
  have hsplit : ((sievedRoots D Z θ l B t U).card : ℝ) ≤
      (sieved D Z θ l B t U).card + (T.biUnion bad).card := by
    have h := Finset.card_le_card_sdiff_add_card
      (s := sievedRoots D Z θ l B t U) (t := T.biUnion bad)
    exact_mod_cast h.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)
  have hcs : cs ≤ ((sievedRoots D Z θ l B t U).card : ℝ) :=
    hcount.trans (by
      exact_mod_cast meanSieveCountOn_le_card_sievedRoots hD hU (by omega : 0 < B) hκ)
  linarith only [hcs, hsplit, hbad]

/-! ### Distinct survivors give admissible columns -/

private theorem survivor_forced (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke)
    {D : LocalData} (hD : D.Restricted)
    {A : Finset ℕ} {l B t u : ℕ} {U : ℝ} (hlA : l ∈ A)
    (hl : D.ShiftIndex l) (hlg : l ≡ 5 * D.g [MOD 24])
    (hU : 0 ≤ U) (hB : IsPowerOfFour B) (hB0 : 0 < B)
    (ht : t ∈ rowInputs D l (U / 4)) (hu : u ∈ survivors D l B t U)
    (Es : ℕ → Prop)
    (hEs : ∀ j ∈ shiftSet D.F D.S, ∀ v ∈ squareShiftRoots 1 (j * B * l) D.M,
      ∀ e ∈ ((column D B t u).gcd (j * B * l - v ^ 2)).divisors, Es e) :
    (l, column D B t u) ∈ forcedOn D A B U Es := by
  classical
  let J := shiftBound D.F D.S
  let s := column D B t u
  have hJm := (primitiveShiftSet_max D hD).1
  obtain ⟨hs, hsU, _, hum, huval⟩ := survivor_top hU hB0 (shift_mem_data hJm).1 ht hu
  obtain ⟨heq, hargs⟩ := (primitiveShift_identities hmod hhecke D hD).2 l s hl hs B hB
  have huniq (j : ℕ) (hj : j ∈ shiftSet D.F D.S) (v : ℕ) (hv : v ∈ dilatedShiftRoots B (j * s) D.M)
      (hv' : shiftDivisorSum D.F l (((j * s - v ^ 2) / B : ℕ) : ℤ) ≠ 0) : j = J ∧ v = u :=
    survivor_unique hD hl hlg hU hB hB0 ht hu hj hv ((hargs j hj).1 v hv) hv'
  have hleft : (∑ j ∈ shiftSet D.F D.S, ∑ v ∈ dilatedShiftRoots B (j * s) D.M,
      shiftDivisorSum D.F l (((j * s - v ^ 2) / B : ℕ) : ℤ)) = 1 := by
    rw [Finset.sum_eq_single_of_mem J hJm]
    · rw [Finset.sum_eq_single_of_mem u hum]
      · exact huval
      · intro v hv hvu
        by_contra h
        exact hvu (huniq J hJm v hv h).2
    · intro j hj hjJ
      apply Finset.sum_eq_zero
      intro v hv
      by_contra h
      exact hjJ (huniq j hj v hv h).1
  have nz : (∑ j ∈ shiftSet D.F D.S, ∑ v ∈ squareShiftRoots 1 (j * B * l) D.M,
      shiftDivisorSum D.F s (j * B * l - v ^ 2)) ≠ 0 := by
    rw [← heq, hleft]
    exact one_ne_zero
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨v, hv, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjne
  let m := j * B * l - v ^ 2
  have hvlt : v ^ 2 < j * B * l := by simpa using (Finset.mem_filter.mp hv).2.2
  have hm : 0 < m := Nat.sub_pos_of_lt hvlt
  have hmz : (m : ℤ) = (j : ℤ) * B * l - (v : ℤ) ^ 2 := by
    simp only [m, Nat.cast_sub hvlt.le, Nat.cast_mul, Nat.cast_pow]
  have hvne' : shiftDivisorSum D.F s (m : ℤ) ≠ 0 := by simpa only [hmz] using hvne
  obtain ⟨e, he, n, hn, hsm, harg, hd⟩ := exists_odd_argument hs.1 hm hvne'
  have ha : D.ShiftArguments s (m : ℤ) := by simpa only [hmz] using (hargs j hj).2 v hv
  obtain ⟨hc, hsign, hgrade⟩ := ha e (by simpa [shiftCommonDivisors] using he)
  rw [harg, Int.natAbs_natCast] at hc
  rw [harg] at hsign hgrade
  have hgrade' : 24 ∣ n + D.g := by exact_mod_cast hgrade (hd.trans_ne one_ne_zero)
  have hn' : D.Admissible n := ⟨hn, hgrade', fun p hp ↦ by
    rw [hD.2.1 p hp, pow_zero, Nat.div_one]
    have hcp := hc.coprime_dvd_right (Finset.dvd_prod_of_mem id hp : p ∣ D.M)
    exact ⟨Nat.factorization_eq_zero_of_not_dvd ((D.primes p hp).1.coprime_iff_not_dvd.mp hcp.symm),
      hsign p hp⟩⟩
  have hepos := Nat.pos_of_mem_divisors he
  have hq : s * m / e ^ 2 = n := by rw [hsm, Nat.mul_div_cancel_left _ (pow_pos hepos _)]
  have hcut : 0 ≤ (B : ℝ) * U / (2 * (J : ℝ)) := (Nat.cast_nonneg s).trans hsU.le
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨hlA, Finset.mem_Icc.mpr ⟨hs.1,
    (Nat.le_floor_iff hcut).mpr hsU.le⟩⟩, hsU, j, hj, v, hv, e, he,
    hEs j hj v hv e he, ?_⟩
  change D.Admissible (s * m / e ^ 2) ∧ delta D.F ↑(s * m / e ^ 2) = 1
  rw [hq]
  exact ⟨hn', hd⟩

private theorem count_survivors (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke)
    {D : LocalData} (hD : D.Restricted)
    {A : Finset ℕ} {B : ℕ} {U a Y : ℝ} (hU : 0 ≤ U) (hB : IsPowerOfFour B) (hB0 : 0 < B)
    (ha : 0 ≤ a)
    (hrows : ∀ l ∈ A, D.ShiftIndex l ∧ l ≡ 5 * D.g [MOD 24])
    (T : ℕ → Finset ℕ) (hT : ∀ l ∈ A, T l ⊆ rowInputs D l (U / 4))
    (hinputs : ∀ l ∈ A, Y ≤ ((T l).card : ℝ))
    (G : ℕ → ℕ → Finset ℕ)
    (hG : ∀ l ∈ A, ∀ t ∈ T l, G l t ⊆ survivors D l B t U)
    (hroots : ∀ l ∈ A, ∀ t ∈ T l, a ≤ (G l t).card)
    (Es : ℕ → Prop)
    (hEs : ∀ l ∈ A, ∀ t ∈ T l, ∀ u ∈ G l t,
      ∀ j ∈ shiftSet D.F D.S, ∀ v ∈ squareShiftRoots 1 (j * B * l) D.M,
        ∀ e ∈ ((column D B t u).gcd (j * B * l - v ^ 2)).divisors, Es e) :
    (A.card : ℝ) * Y * a ≤ (forcedOn D A B U Es).card := by
  classical
  let S := A.sigma fun l ↦ (T l).sigma fun t ↦ G l t
  let f : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ × ℕ := fun ⟨l, t, u⟩ ↦ (l, column D B t u)
  have hcard : S.card ≤ (forcedOn D A B U Es).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨l, t, u⟩ hz
      obtain ⟨hlA, htu⟩ := Finset.mem_sigma.mp hz
      obtain ⟨ht, hu⟩ := Finset.mem_sigma.mp htu
      exact survivor_forced hmod hhecke hD hlA (hrows l hlA).1 (hrows l hlA).2 hU hB hB0
        (hT l hlA ht) (hG l hlA t ht hu) Es (hEs l hlA t ht u hu)
    · rintro ⟨l, t, u⟩ hz ⟨l', t', u'⟩ hz' heq
      have hll : l = l' := congrArg Prod.fst heq
      subst l'
      have hss : column D B t u = column D B t' u' := congrArg Prod.snd heq
      obtain ⟨hlA, htu⟩ := Finset.mem_sigma.mp hz
      obtain ⟨ht, hu⟩ := Finset.mem_sigma.mp htu
      obtain ⟨ht', hu'⟩ := Finset.mem_sigma.mp (Finset.mem_sigma.mp hz').2
      let J := shiftBound D.F D.S
      have hJm := (primitiveShiftSet_max D hD).1
      have hJ := (shift_mem_data hJm).1
      obtain ⟨hs, _, hEq, _, _⟩ := survivor_top hU hB0 hJ (hT l hlA ht) (hG l hlA t ht hu)
      obtain ⟨_, _, hEq', hv, hvval⟩ :=
        survivor_top hU hB0 hJ (hT l hlA ht') (hG l hlA t' ht' hu')
      rw [← hss] at hv hvval hEq'
      obtain ⟨hl, hlg⟩ := hrows l hlA
      have hargs := ((primitiveShift_identities hmod hhecke D hD).2 l (column D B t u)
        hl hs B hB).2
      have huu : u' = u := (survivor_unique hD hl hlg hU hB hB0 (hT l hlA ht)
        (hG l hlA t ht hu) hJm hv
        ((hargs J hJm).1 u' hv) (hvval.trans_ne one_ne_zero)).2
      change J * column D B t u = B * t + u ^ 2 at hEq
      change J * column D B t u = B * t' + u' ^ 2 at hEq'
      rw [huu] at hEq'
      have htt : t = t' := Nat.eq_of_mul_eq_mul_left hB0
        (Nat.add_right_cancel (hEq.symm.trans hEq'))
      subst u'
      subst t'
      rfl
  refine le_trans ?_ (show (S.card : ℝ) ≤ _ by exact_mod_cast hcard)
  rw [mul_assoc]
  have hle (l : ℕ) (hl : l ∈ A) : Y * a ≤
      ((((T l).sigma fun t ↦ G l t).card : ℕ) : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      Y * a ≤ (T l).card * a := mul_le_mul_of_nonneg_right (hinputs l hl) ha
      _ ≤ ∑ t ∈ T l, ((G l t).card : ℝ) := by
        simpa only [nsmul_eq_mul] using Finset.card_nsmul_le_sum _ _ a (hroots l hl)
  simpa only [S, Finset.card_sigma, Nat.cast_sum, nsmul_eq_mul] using
    Finset.card_nsmul_le_sum A (fun l ↦ ((((T l).sigma fun t ↦
      G l t).card : ℕ) : ℝ)) (Y * a) hle

/-! ### Uniform estimates at the plateau scale -/

private theorem collision_bound (hdiv : Inputs.DivisorLogLogBound) {D : LocalData}
    (hD : D.Restricted) :
    ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀, ∀ᶠ Z : ℝ in Filter.atTop,
      ∀ (B j t t' : ℕ) (U : ℝ), j ∈ shiftSet D.F D.S → 0 ≤ U → (B : ℝ) * U ≤ Z →
        (t : ℝ) ≤ U → (t' : ℝ) ≤ U →
        let J := shiftBound D.F D.S
        let W := Real.sqrt ((B : ℝ) * U)
        let N := collisionRhs B j J t t'
        2 ≤ W → N ≠ 0 →
        (({uv : ℕ × ℕ | (uv.1 : ℝ) ≤ W ∧ (uv.2 : ℝ) ≤ W ∧
          (j : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 = N}.ncard : ℕ) : ℝ) ≤
            Z ^ (C / Real.log (Real.log Z)) := by
  classical
  let J := shiftBound D.F D.S
  let F := shiftSet D.F D.S
  obtain ⟨hJm, hmax⟩ := primitiveShiftSet_max D hD
  have hJ := (shift_mem_data hJm).1
  choose c hc hconic using fun (j : ℕ) (hj : j ∈ F) ↦
    card_conic_le j J (shift_mem_data hj).1 hJ
  let c' := 1 + ∑ j ∈ F.attach, c j j.2
  have hc' : 0 < c' := by
    have h : 0 ≤ ∑ j ∈ F.attach, c j j.2 :=
      Finset.sum_nonneg (fun j _ ↦ (hc j j.2).le)
    dsimp only [c']; linarith
  have hc'j (j : ℕ) (hj : j ∈ F) : c j hj ≤ c' := by
    have h := Finset.single_le_sum (s := F.attach) (f := fun j : {j // j ∈ F} ↦ c j.1 j.2)
      (fun j _ ↦ (hc j.1 j.2).le) (Finset.mem_attach F ⟨j, hj⟩)
    dsimp only [c']; linarith
  obtain ⟨C₀, hC₀, hallow⟩ := divisor_allowance hdiv (by norm_num : 0 < (4 : ℝ)) hc'
    (by norm_num : 0 < (1 : ℝ))
  refine ⟨C₀, hC₀, fun C hC ↦ ?_⟩
  obtain ⟨Z₀, _, hZ₀⟩ := hallow C hC
  filter_upwards [Filter.eventually_ge_atTop Z₀, Filter.eventually_ge_atTop (1 : ℝ),
    Filter.eventually_ge_atTop (2 * (J : ℝ) ^ 2)] with Z hZ hZ1 hZZ
  intro B j t t' U hj hU hBU ht ht'
  dsimp only
  intro hW hN
  -- The two positive summands of the signed conic argument are bounded by `J U`.
  let N := collisionRhs B j J t t'
  let W := Real.sqrt ((B : ℝ) * U)
  have hWZ : W ≤ Z := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨zero_le_one.trans hZ1, ?_⟩
    nlinarith only [hBU, mul_nonneg (sub_nonneg.mpr hZ1) (zero_le_one.trans hZ1)]
  have hN1 : 1 ≤ ((j : ℤ) * N).natAbs := by
    have hj' : (j : ℤ) ≠ 0 := by exact_mod_cast (shift_mem_data hj).1.ne'
    exact Nat.pos_of_ne_zero (by simpa using mul_ne_zero hj' hN)
  have hjle : (j : ℝ) ≤ J := by exact_mod_cast (hmax j hj).1
  have h1 : (J : ℝ) * t' ≤ (J : ℝ) * U := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg J)
  have h2 : (j : ℝ) * t ≤ (J : ℝ) * U :=
    mul_le_mul hjle ht (Nat.cast_nonneg t) (Nat.cast_nonneg J)
  have hN4 : (((j : ℤ) * N).natAbs : ℝ) ≤ Z ^ (4 : ℝ) := calc
    _ = (j : ℝ) * (B : ℝ) * |(J : ℝ) * t' - (j : ℝ) * t| := by
      simp [N, collisionRhs, Nat.cast_natAbs, Int.cast_abs, abs_mul,
        abs_of_nonneg, mul_assoc, Nat.cast_nonneg]
    _ ≤ (j : ℝ) * (B : ℝ) * (2 * (J : ℝ) * U) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      linarith only [h1, h2]
    _ ≤ (J : ℝ) * (B : ℝ) * (2 * (J : ℝ) * U) := by gcongr
    _ = (2 * (J : ℝ) ^ 2) * ((B : ℝ) * U) := by ring
    _ ≤ Z * Z := mul_le_mul hZZ hBU (by positivity) (by positivity)
    _ ≤ Z ^ (4 : ℝ) := by
      rw [← sq, Real.rpow_ofNat]
      exact pow_le_pow_right₀ hZ1 (by decide : (2 : ℕ) ≤ 4)
  have hlog := Real.log_le_log (show 0 < W by linarith) hWZ
  have hlog0 : 0 ≤ Real.log W := Real.log_nonneg (by linarith)
  refine (hconic j hj N hN W hW).trans ?_
  calc
    _ ≤ c' * (1 + Real.log Z) * (↑(((j : ℤ) * N).natAbs.divisors.card) : ℝ) := by
      rw [mul_right_comm c']
      gcongr
      exact hc'j j hj
    _ ≤ _ := by simpa only [Real.rpow_one] using hZ₀ Z hZ _ hN1 hN4

theorem pow_four_floor {X : ℝ} (hX : 16 ≤ X) :
    ∃ B : ℕ, IsPowerOfFour B ∧ 16 ≤ B ∧ (B : ℝ) ≤ X ∧ X < 4 * (B : ℝ) := by
  let k := Nat.log 4 ⌊X⌋₊
  have hx : 0 ≤ X := by linarith
  have h16 : 4 ^ (2 : ℕ) ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; exact hX)
  have h16' : 16 ≤ 4 ^ k := pow_le_pow_right₀ (by decide : 1 ≤ (4 : ℕ))
    (Nat.le_log_of_pow_le (by decide) h16)
  have hfloor : ⌊X⌋₊ ≠ 0 := by omega
  have hle : (↑(4 ^ k : ℕ) : ℝ) ≤ X := (Nat.le_floor_iff hx).mp (Nat.pow_log_le_self 4 hfloor)
  refine ⟨4 ^ k, ⟨k, rfl⟩, h16', hle, ?_⟩
  have h := (Nat.floor_lt hx).mp (Nat.lt_pow_succ_log_self (by decide : 1 < (4 : ℕ)) ⌊X⌋₊)
  change X < (↑(4 ^ (k + 1) : ℕ) : ℝ) at h
  simpa only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h

private theorem eventual_log_budget {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧ 1 ≤ Real.log (Real.log Z) ∧
      Real.exp (a * Real.log (Real.log Z)) ≤ Z ^ (C / Real.log (Real.log Z) / 2) := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).def
    (show 0 < C / (2 * a) by positivity)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually hsmall] with Z hZ hy hh
  have hZ0 := zero_lt_one.trans hZ
  have hlog := Real.log_pos hZ
  let y := Real.log (Real.log Z)
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hsq : y ^ 2 ≤ C / (2 * a) * Real.log Z := by
    simpa only [id_eq, Real.norm_eq_abs, y, abs_of_nonneg (sq_nonneg (Real.log (Real.log Z))),
      abs_of_pos hlog] using hh
  have hsq' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * a by positivity)
  rw [← mul_assoc, mul_div_cancel₀ _ (show (2 * a : ℝ) ≠ 0 by positivity)] at hsq'
  refine ⟨hZ, hy, ?_⟩
  rw [Real.rpow_def_of_pos hZ0]
  apply Real.exp_le_exp.mpr
  have hm : a * y ≤ C * Real.log Z / (2 * y) := by
    apply (le_div_iff₀ (show 0 < 2 * y by positivity)).mpr
    nlinarith only [hsq']
  convert hm using 1
  change Real.log Z * (C / y / 2) = C * Real.log Z / (2 * y)
  ring

private theorem plateau_log_losses {K C L Z : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hL : 0 < L)
    (hZ : 1 < Z) (hy : 1 ≤ Real.log (Real.log Z))
    (hbudget : Real.exp ((3 + 2 * Real.log 4 + |Real.log (16 * K)| + |Real.log L|) *
        Real.log (Real.log Z)) ≤ Z ^ (C / Real.log (Real.log Z) / 2)) :
    let η := C / Real.log (Real.log Z)
    let r := (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ)
    0 < η ∧ 16 * K ≤ r * Z ^ η ∧ Real.log Z ≤ η ^ 2 * Z ^ η ∧ L ≤ Z ^ (η / 2) := by
  let y := Real.log (Real.log Z)
  let η := C / y
  let r := (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ)
  let a := 3 + 2 * Real.log 4 + |Real.log (16 * K)| + |Real.log L|
  have hZ1 := hZ.le
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hη : 0 < η := div_pos (zero_lt_one.trans_le hC) hy0
  have he : Real.exp (a * y) ≤ Z ^ (η / 2) := hbudget
  have heη : Real.exp (a * y) ≤ Z ^ η :=
    he.trans (Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith))
  have h4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have hK0 := zero_lt_one.trans_le hK
  have hr0 : 0 < r := by positivity
  have hinv : 1 / η ≤ y := by
    rw [show 1 / η = y / C by dsimp [η]; field_simp]
    exact div_le_self hy0.le hC
  have hceil : (⌈1 / η⌉ : ℝ) ≤ 2 * y := by linarith only [Int.ceil_lt_add_one (1 / η), hinv, hy]
  have hlr : -Real.log r ≤ 2 * Real.log 4 * y := by
    rw [show Real.log r = -(⌈1 / η⌉ : ℝ) * Real.log 4 by simp [r, Real.log_zpow]]
    nlinarith only [mul_le_mul_of_nonneg_right hceil h4]
  have ha (b : ℝ) (hb : b ≤ a) : Real.exp (b * y) ≤ Real.exp (a * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hy0.le)
  refine ⟨hη, ?_, ?_, ?_⟩
  · change 16 * K ≤ r * Z ^ η
    rw [mul_comm r]
    apply (div_le_iff₀ hr0).mp
    have heq : Real.exp (Real.log (16 * K) - Real.log r) = (16 * K) / r := by
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hr0]
    rw [← heq]
    refine (Real.exp_le_exp.mpr ?_).trans
      (le_trans (ha (2 * Real.log 4 + |Real.log (16 * K)|) ?_) heη)
    · have hh := mul_le_mul_of_nonneg_left hy (abs_nonneg (Real.log (16 * K)))
      linarith only [hh, le_abs_self (Real.log (16 * K)), hlr, show
        (2 * Real.log 4 + |Real.log (16 * K)|) * y =
          2 * Real.log 4 * y + |Real.log (16 * K)| * y by ring]
    · dsimp [a]; linarith [abs_nonneg (Real.log L)]
  · change Real.log Z ≤ η ^ 2 * Z ^ η
    rw [mul_comm (η ^ 2)]
    apply (div_le_iff₀ (sq_pos_of_pos hη)).mp
    have hlog_pos := Real.log_pos hZ
    have hlog : Real.exp y = Real.log Z := Real.exp_log hlog_pos
    have hyexp : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
    calc
      Real.log Z / η ^ 2 = Real.log Z * (1 / η) ^ 2 := by ring
      _ ≤ Real.exp y * (Real.exp y) ^ 2 := by
        rw [hlog]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (hinv.trans (hyexp.trans_eq hlog)) _) hlog_pos.le
      _ = Real.exp (3 * y) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num; ring
      _ ≤ Z ^ η := by
        have h3 : 3 ≤ a := by
          dsimp only [a]
          linarith [abs_nonneg (Real.log (16 * K)), abs_nonneg (Real.log L)]
        exact (ha _ h3).trans heη
  · rw [← Real.exp_log hL]
    refine (Real.exp_le_exp.mpr ?_).trans ((ha |Real.log L| ?_).trans he)
    · refine (le_abs_self _).trans ?_
      simpa using mul_le_mul_of_nonneg_left hy (abs_nonneg (Real.log L))
    · dsimp [a]; linarith [abs_nonneg (Real.log (16 * K))]

/-- With the chosen power-of-four dilation, each early input in a plateau supplies
many distinct columns without competitors (`prop:alternative`). -/
@[blueprint "lem_rows_isolate"]
theorem isolate_plateau (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke) (hdiv : Inputs.DivisorLogLogBound)
    (D : LocalData) (hD : D.Restricted) (K : ℝ) (hK : 1 ≤ K)
    (R : RowPrimeClass D) (hR : R.MatchesHecke) (x : ℝ) (hx : 1 / 4 < x) (hx' : x < 1 / 3) :
    ∃ C₀ > (0 : ℝ), ∀ C₃ ≥ C₀, ∀ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
      let η := C₃ / Real.log (Real.log Z)
      ∀ U h A, Plateau D K R x Z η c U h A →
        let b := 2 * h - 1 + x + 6 * η
        let P := rowPrimeScale Z x
        1 / 2 - x ≤ b ∧ b ≤ x ∧
          (∃ B : ℕ, IsPowerOfFour B ∧ (B : ℝ) ≤ Z ^ b ∧
            Z ^ b < 4 * (B : ℝ) ∧ 16 ≤ B ∧ (B : ℝ) ≤ P) ∧
          ∀ B : ℕ, IsPowerOfFour B → 16 ≤ B → Z ^ b < 4 * (B : ℝ) → (B : ℝ) ≤ P →
            c' * P * Real.sqrt (B * rowInputScale K Z x) * Z ^ (h - 3 * η) ≤
              ((forced D A B U).card : ℝ) := by
  classical
  let J := shiftBound D.F D.S
  let F := shiftSet D.F D.S
  let Q : ℝ := 24 * (6 * (J : ℝ) * D.M)
  let L := Q * (F.card + 1 : ℝ)
  have hJ := (shift_mem_data (primitiveShiftSet_max D hD).1).1
  have hM : 0 < D.M := Finset.prod_pos fun p hp ↦ (D.primes p hp).1.pos
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨C₀, hC₀, hconics⟩ := collision_bound hdiv hD
  refine ⟨max 1 C₀, by positivity, fun C hC c hc ↦ ?_⟩
  have hC1 : 1 ≤ C := (le_max_left _ _).trans hC
  have hK0 := zero_lt_one.trans_le hK
  let a := 3 + 2 * Real.log 4 + |Real.log (16 * K)| + |Real.log L|
  have ha : 0 < a := by
    have h4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp only [a]
    linarith [abs_nonneg (Real.log (16 * K)), abs_nonneg (Real.log L)]
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (eventual_log_budget (zero_lt_one.trans_le hC1) ha)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (hconics C ((le_max_right _ _).trans hC))
  obtain ⟨T₃, hT₃⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - x by linarith)).eventually_ge_atTop 16)
  obtain ⟨T₄, hT₄⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).eventually_ge_atTop (max Q 2))
  refine ⟨c / Q, div_pos hc hQ, max 2 (max (max T₁ T₂) (max T₃ T₄)), by simp, ?_⟩
  intro Z hZth
  have hZt := (le_max_right _ _).trans hZth
  obtain ⟨hZ, hy, hbudget⟩ := hT₁ Z ((le_max_left _ _).trans ((le_max_left _ _).trans hZt))
  have hconic := hT₂ Z ((le_max_right _ _).trans ((le_max_left _ _).trans hZt))
  have h16 := hT₃ Z ((le_max_left _ _).trans ((le_max_right _ _).trans hZt))
  have hlarge := hT₄ Z ((le_max_right _ _).trans ((le_max_right _ _).trans hZt))
  let η := C / Real.log (Real.log Z)
  let r := (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ)
  let E := Z ^ η
  have hZ0 := zero_lt_one.trans hZ
  have hZ1 := hZ.le
  obtain ⟨hη, hKr, hlogs, hLp⟩ := plateau_log_losses hK hC1 hL hZ hy hbudget
  change 0 < η at hη
  change 16 * K ≤ r * E at hKr
  change Real.log Z ≤ η ^ 2 * E at hlogs
  change L ≤ Z ^ (η / 2) at hLp
  have hE : 1 ≤ E := Real.one_le_rpow hZ1 hη.le
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hr : 0 < r := by dsimp only [r]; positivity
  have hlog := Real.log_pos hZ
  dsimp only
  intro U h A hplateau
  let b := 2 * h - 1 + x + 6 * η
  let P := rowPrimeScale Z x
  let S := rowInputScale K Z x
  have hP : 0 < P := Real.rpow_pos_of_pos hZ0 _
  have hS : 0 < S := by dsimp [S, rowInputScale]; positivity
  obtain ⟨hrows, hA, hUlo, hUhi, hhlo, hhhi, hhc⟩ := hplateau
  change 3 / 4 - x - 2 * η ≤ h at hhlo
  change h ≤ 1 / 2 - 10 * η at hhhi
  have hblo : 1 / 2 - x ≤ b := by dsimp only [b]; linarith
  have hbhi : b ≤ x := by dsimp only [b]; linarith
  have hZb16 : (16 : ℝ) ≤ Z ^ b :=
    h16.trans (Real.rpow_le_rpow_of_exponent_le hZ1 hblo)
  refine ⟨hblo, hbhi, ?_, ?_⟩
  · obtain ⟨B, hB, hB16, hBhi, hBlo⟩ := pow_four_floor hZb16
    exact ⟨B, hB, hBhi, hBlo, hB16, hBhi.trans (Real.rpow_le_rpow_of_exponent_le hZ1 hbhi)⟩
  intro B hB hB16 hBlo hBP
  have hB0 : 0 < B := by omega
  have hB0r : 0 < (B : ℝ) := by exact_mod_cast hB0
  have hU0 : 0 < U := (mul_pos hS hr).trans_le hUlo
  have hPS : P * S = Z / (4 * K) := by
    change P * (Z / (4 * K * P)) = Z / (4 * K)
    field_simp
  have hBU : (B : ℝ) * U ≤ Z := calc
    _ ≤ P * S := mul_le_mul hBP hUhi hU0.le hP.le
    _ = Z / (4 * K) := hPS
    _ ≤ Z := div_le_self hZ0.le (by linarith)
  let W := Real.sqrt ((B : ℝ) * U)
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hW2 : W ^ 2 = (B : ℝ) * U := Real.sq_sqrt (by positivity)
  have hbs : Z ^ (2 * h + 6 * η) ≤ 16 * K * ((B : ℝ) * S) := calc
    _ = Z ^ b * (Z / P) := by
      change Z ^ (2 * h + 6 * η) = Z ^ b * (Z / Z ^ x)
      rw [show Z / Z ^ x = Z ^ (1 - x) by simpa only [Real.rpow_one] using
        (Real.rpow_sub hZ0 (1 : ℝ) x).symm, ← Real.rpow_add hZ0]
      congr 1
      dsimp [b]; ring
    _ ≤ (4 * (B : ℝ)) * (Z / P) := mul_le_mul_of_nonneg_right hBlo.le (by positivity)
    _ = _ := by
      change _ = 16 * K * ((B : ℝ) * (Z / (4 * K * P)))
      field_simp
      ring
  have hbs' : Z ^ (2 * h + 6 * η) ≤ ((B : ℝ) * U) * E := calc
    _ ≤ 16 * K * ((B : ℝ) * S) := hbs
    _ ≤ (r * E) * ((B : ℝ) * S) := mul_le_mul_of_nonneg_right hKr (by positivity)
    _ = (B : ℝ) * (S * r) * E := by ring
    _ ≤ _ := by gcongr
  have hWlow : Z ^ (h + 5 * η / 2) ≤ W := by
    apply (Real.le_sqrt (Real.rpow_nonneg hZ0.le _) (by positivity)).mpr
    rw [← Real.rpow_natCast (Z ^ (h + 5 * η / 2)) 2, ← Real.rpow_mul hZ0.le]
    apply le_of_mul_le_mul_right (a := E) _ hE0
    change Z ^ ((h + 5 * η / 2) * (2 : ℝ)) * Z ^ η ≤ (B : ℝ) * U * E
    rw [← Real.rpow_add hZ0, show (h + 5 * η / 2) * 2 + η = 2 * h + 6 * η by ring]
    exact hbs'
  have hWL : max Q 2 ≤ W := hlarge.trans
    ((Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)).trans hWlow)
  have hWQ := (le_max_left Q (2 : ℝ)).trans hWL
  have hWleast := (le_max_right Q (2 : ℝ)).trans hWL
  have hWlarge : L * Z ^ (h + 2 * η) ≤ W := calc
    _ ≤ Z ^ (η / 2) * Z ^ (h + 2 * η) := mul_le_mul_of_nonneg_right hLp (by positivity)
    _ = Z ^ (h + 5 * η / 2) := by rw [← Real.rpow_add hZ0]; congr 1; ring
    _ ≤ W := hWlow
  have hroots (l : ℕ) (hl : l ∈ A) (t : ℕ) (ht : t ∈ rowInputs D l (U / 4)) :
      W / Q ≤ (survivors D l B t U).card := by
    obtain ⟨htU, htIdx, _⟩ := (mem_rowInputs (by positivity)).mp ht
    apply card_survivors hD hU0.le (show 0 ≤ E by positivity) hB hB16 htIdx hWQ
    · apply (le_div_iff₀ hQ).mpr
      have huc : (rowInputCount D l U : ℝ) ≤ Z ^ (h + η) := (hhc l hl).2
      calc
        _ ≤ (F.card : ℝ) * Z ^ (h + η) * E * Q := by gcongr
        _ = (Q * (F.card : ℝ)) * (Z ^ (h + η) * E) := by ring
        _ ≤ L * Z ^ (h + 2 * η) := by
          rw [show Z ^ (h + η) * E = Z ^ (h + 2 * η) by
            dsimp only [E]; rw [← Real.rpow_add hZ0]; congr 1; ring]
          gcongr
          dsimp only [L]; linarith
        _ ≤ W := hWlarge
    · intro j hj t' ht'
      have ht'le := ((mem_rowInputs hU0.le).mp ht').1
      exact hconic B j t t' U hj hU0.le hBU (htU.trans (by linarith)) ht'le hWleast
  have hforced := count_survivors hmod hhecke hD hU0.le hB hB0
    (show 0 ≤ W / Q by positivity) (fun l hl ↦ rowPrime_data hR (hrows hl))
    (fun l ↦ rowInputs D l (U / 4)) (fun _ _ ↦ Finset.Subset.rfl)
    (fun l hl ↦ by
      rw [card_rowInputs D l (by positivity)]
      exact (hhc l hl).1)
    (fun l t ↦ survivors D l B t U)
    (fun _ _ _ _ ↦ Finset.Subset.rfl) hroots (fun _ ↦ True) (by intros; trivial)
  have hWratio : Real.sqrt ((B : ℝ) * S) ≤ W * E := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hW2]
    have hEr : 1 ≤ r * E := le_trans (by linarith) hKr
    calc
      (B : ℝ) * S ≤ (B : ℝ) * S * (r * E) := le_mul_of_one_le_right (by positivity) hEr
      _ = (B : ℝ) * (S * r) * E := by ring
      _ ≤ (B : ℝ) * U * E := by gcongr
      _ ≤ (B : ℝ) * U * E ^ 2 := by gcongr; nlinarith only [mul_nonneg hE0.le (sub_nonneg.mpr hE)]
  have hAr : c * P ≤ (A.card : ℝ) * E := calc
    _ = (c * P / Real.log Z) * Real.log Z := (div_mul_cancel₀ _ hlog.ne').symm
    _ ≤ (c * P / Real.log Z) * (η ^ 2 * E) := mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = (c * η ^ 2 * P / Real.log Z) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hE0.le
  apply le_trans _ hforced
  change c / Q * P * Real.sqrt ((B : ℝ) * S) * Z ^ (h - 3 * η) ≤
    (A.card : ℝ) * Z ^ (h - η) * (W / Q)
  apply le_of_mul_le_mul_right (a := E * E) _ (by positivity)
  have hEcancel : Z ^ (h - 3 * η) * (E * E) = Z ^ (h - η) := by
    dsimp only [E]
    rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]; congr 1; ring
  calc
    _ = (c * P) * (Real.sqrt ((B : ℝ) * S) / Q) * Z ^ (h - η) := by
      rw [← hEcancel]; ring
    _ ≤ ((A.card : ℝ) * E) * (W * E / Q) * Z ^ (h - η) := by gcongr
    _ = _ := by ring


-- The plateau is carried through the sieve, two exceptional sets and the covering bound
-- in one proof; the elaboration is long but each step is cheap.
set_option maxHeartbeats 4000000 in
/-- The sieved analogue of `isolate_plateau`: with the columns of the revised
`lem:mean-sieve` in place of all survivors, every forced column has common divisor one,
so the covering bound of `lem:rows-forced-coprime-upper` has only its leading term.  This
is what lets a single choice of inputs serve a whole interval of dilations in
`lem:interval`. -/
@[blueprint "lem_rows_isolate"]
theorem isolate_plateau_sieved (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke) (hdiv : Inputs.DivisorLogLogBound)
    (hsieveInput : Inputs.MatomakiHalfDimensionalLowerSieve)
    (D : LocalData) (hD : D.Restricted) (hShift : ∀ p ∈ D.S, 5 ≤ p)
    (hsqfree : HasCommonSquarefreePart (shiftSet D.F D.S))
    (K : ℝ) (hK : 1 ≤ K) (hJK : (((shiftSet D.F D.S).sup id : ℕ) : ℝ) ≤ K)
    (R : RowPrimeClass D) (hR : R.MatchesHecke) (x : ℝ) (hx : 1 / 4 < x) (hx' : x < 1 / 3) :
    ∃ C₀ > (0 : ℝ), ∀ C₃ ≥ C₀, ∀ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
      let η := C₃ / Real.log (Real.log Z)
      ∀ U h A, Plateau D K R x Z η c U h A →
        let b := 2 * h - 1 + x + 6 * η
        let P := rowPrimeScale Z x
        1 / 2 - x ≤ b ∧ b ≤ x ∧
          (∃ B : ℕ, IsPowerOfFour B ∧ (B : ℝ) ≤ Z ^ b ∧
            Z ^ b < 4 * (B : ℝ) ∧ 16 ≤ B ∧ (B : ℝ) ≤ P) ∧
          ∀ B : ℕ, IsPowerOfFour B → 16 ≤ B → Z ^ b < 4 * (B : ℝ) → (B : ℝ) ≤ P →
            c' * P * Real.sqrt (B * rowInputScale K Z x) * Z ^ (h - 3 * η) ≤
              ((forcedCoprime D A B U).card : ℝ) := by
  classical
  let J := shiftBound D.F D.S
  let F := shiftSet D.F D.S
  let Q : ℝ := 24 * (6 * (J : ℝ) * D.M)
  let L := Q * (F.card + 1 : ℝ)
  have hJ := (shift_mem_data (primitiveShiftSet_max D hD).1).1
  have hM : 0 < D.M := Finset.prod_pos fun p hp ↦ (D.primes p hp).1.pos
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨C₀, hC₀, hconics⟩ := collision_bound hdiv hD
  obtain ⟨θ, hθ, hms⟩ := exists_meanSieve_exceptional_sets_on hsieveInput
  refine ⟨max 1 C₀, by positivity, fun C hC c hc ↦ ?_⟩
  have hC1 : 1 ≤ C := (le_max_left _ _).trans hC
  have hK0 := zero_lt_one.trans_le hK
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let C₄ := Real.log 4 / C + 1
  have hC₄ : 0 < C₄ := by dsimp only [C₄]; positivity
  obtain ⟨cms, hcms, Cms, hCms, Ams, Zms, hZms, hmsAt⟩ :=
    hms D.F D.S hShift hsqfree K x hJK hK hx hx' C₄ hC₄
  let a := 3 + 2 * Real.log 4 + |Real.log (16 * K)| + |Real.log L|
  have ha : 0 < a := by
    have h4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp only [a]
    linarith [abs_nonneg (Real.log (16 * K)), abs_nonneg (Real.log L)]
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (eventual_log_budget (zero_lt_one.trans_le hC1) ha)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (hconics C ((le_max_right _ _).trans hC))
  obtain ⟨T₃, hT₃⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - x by linarith)).eventually_ge_atTop 16)
  obtain ⟨T₄, hT₄⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).eventually_ge_atTop (max Q 2))
  obtain ⟨T₅, hT₅⟩ := Filter.eventually_atTop.mp
    (eventual_log_budget (zero_lt_one.trans_le hC1)
      (show (0 : ℝ) < ((Ams + 6 : ℕ) : ℝ) by positivity))
  obtain ⟨T₆, hT₆⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop
      (max 4 (max (8 * Q / cms) (max (2 * Cms / (c * C ^ 2))
        (max (2 * Cms) (2 * ((F.card : ℝ) + 1) / cms))))))
  obtain ⟨T₇, hT₇⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (72 * C))
  refine ⟨c / Q, div_pos hc hQ,
    max 2 (max (max (max T₁ T₂) (max T₃ T₄)) (max (max T₅ T₆) (max T₇ Zms))),
    by simp, ?_⟩
  intro Z hZth
  have hZtt := (le_max_right _ _).trans hZth
  have hZt := (le_max_left _ _).trans hZtt
  have hZs := (le_max_right _ _).trans hZtt
  obtain ⟨hZ, hy, hbudget⟩ := hT₁ Z ((le_max_left _ _).trans ((le_max_left _ _).trans hZt))
  have hconic := hT₂ Z ((le_max_right _ _).trans ((le_max_left _ _).trans hZt))
  have h16 := hT₃ Z ((le_max_left _ _).trans ((le_max_right _ _).trans hZt))
  have hlarge := hT₄ Z ((le_max_right _ _).trans ((le_max_right _ _).trans hZt))
  obtain ⟨-, -, hbud2⟩ := hT₅ Z ((le_max_left _ _).trans ((le_max_left _ _).trans hZs))
  have hconst := hT₆ Z ((le_max_right _ _).trans ((le_max_left _ _).trans hZs))
  have hloglog := hT₇ Z ((le_max_left _ _).trans ((le_max_right _ _).trans hZs))
  have hZmsle : Zms ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZs)
  let η := C / Real.log (Real.log Z)
  let r := (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ)
  let E := Z ^ η
  have hZ0 := zero_lt_one.trans hZ
  have hZ1 := hZ.le
  obtain ⟨hη, hKr, hlogs, hLp⟩ := plateau_log_losses hK hC1 hL hZ hy hbudget
  change 0 < η at hη
  change 16 * K ≤ r * E at hKr
  change Real.log Z ≤ η ^ 2 * E at hlogs
  change L ≤ Z ^ (η / 2) at hLp
  have hE : 1 ≤ E := Real.one_le_rpow hZ1 hη.le
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hr : 0 < r := by dsimp only [r]; positivity
  have hlog := Real.log_pos hZ
  dsimp only
  intro U h A hplateau
  let b := 2 * h - 1 + x + 6 * η
  let P := rowPrimeScale Z x
  let S := rowInputScale K Z x
  have hP : 0 < P := Real.rpow_pos_of_pos hZ0 _
  have hS : 0 < S := by dsimp [S, rowInputScale]; positivity
  obtain ⟨hrows, hA, hUlo, hUhi, hhlo, hhhi, hhc⟩ := hplateau
  change 3 / 4 - x - 2 * η ≤ h at hhlo
  change h ≤ 1 / 2 - 10 * η at hhhi
  have hblo : 1 / 2 - x ≤ b := by dsimp only [b]; linarith
  have hbhi : b ≤ x := by dsimp only [b]; linarith
  have hZb16 : (16 : ℝ) ≤ Z ^ b :=
    h16.trans (Real.rpow_le_rpow_of_exponent_le hZ1 hblo)
  refine ⟨hblo, hbhi, ?_, ?_⟩
  · obtain ⟨B, hB, hB16, hBhi, hBlo⟩ := pow_four_floor hZb16
    exact ⟨B, hB, hBhi, hBlo, hB16, hBhi.trans (Real.rpow_le_rpow_of_exponent_le hZ1 hbhi)⟩
  intro B hB hB16 hBlo hBP
  have hB0 : 0 < B := by omega
  have hB0r : 0 < (B : ℝ) := by exact_mod_cast hB0
  have hU0 : 0 < U := (mul_pos hS hr).trans_le hUlo
  have hPS : P * S = Z / (4 * K) := by
    change P * (Z / (4 * K * P)) = Z / (4 * K)
    field_simp
  have hBU : (B : ℝ) * U ≤ Z := calc
    _ ≤ P * S := mul_le_mul hBP hUhi hU0.le hP.le
    _ = Z / (4 * K) := hPS
    _ ≤ Z := div_le_self hZ0.le (by linarith)
  let W := Real.sqrt ((B : ℝ) * U)
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hW2 : W ^ 2 = (B : ℝ) * U := Real.sq_sqrt (by positivity)
  have hbs : Z ^ (2 * h + 6 * η) ≤ 16 * K * ((B : ℝ) * S) := calc
    _ = Z ^ b * (Z / P) := by
      change Z ^ (2 * h + 6 * η) = Z ^ b * (Z / Z ^ x)
      rw [show Z / Z ^ x = Z ^ (1 - x) by simpa only [Real.rpow_one] using
        (Real.rpow_sub hZ0 (1 : ℝ) x).symm, ← Real.rpow_add hZ0]
      congr 1
      dsimp [b]; ring
    _ ≤ (4 * (B : ℝ)) * (Z / P) := mul_le_mul_of_nonneg_right hBlo.le (by positivity)
    _ = _ := by
      change _ = 16 * K * ((B : ℝ) * (Z / (4 * K * P)))
      field_simp
      ring
  have hbs' : Z ^ (2 * h + 6 * η) ≤ ((B : ℝ) * U) * E := calc
    _ ≤ 16 * K * ((B : ℝ) * S) := hbs
    _ ≤ (r * E) * ((B : ℝ) * S) := mul_le_mul_of_nonneg_right hKr (by positivity)
    _ = (B : ℝ) * (S * r) * E := by ring
    _ ≤ _ := by gcongr
  have hWlow : Z ^ (h + 5 * η / 2) ≤ W := by
    apply (Real.le_sqrt (Real.rpow_nonneg hZ0.le _) (by positivity)).mpr
    rw [← Real.rpow_natCast (Z ^ (h + 5 * η / 2)) 2, ← Real.rpow_mul hZ0.le]
    apply le_of_mul_le_mul_right (a := E) _ hE0
    change Z ^ ((h + 5 * η / 2) * (2 : ℝ)) * Z ^ η ≤ (B : ℝ) * U * E
    rw [← Real.rpow_add hZ0, show (h + 5 * η / 2) * 2 + η = 2 * h + 6 * η by ring]
    exact hbs'
  have hWL : max Q 2 ≤ W := hlarge.trans
    ((Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)).trans hWlow)
  have hWQ := (le_max_left Q (2 : ℝ)).trans hWL
  have hWleast := (le_max_right Q (2 : ℝ)).trans hWL
  have hWlarge : L * Z ^ (h + 2 * η) ≤ W := calc
    _ ≤ Z ^ (η / 2) * Z ^ (h + 2 * η) := mul_le_mul_of_nonneg_right hLp (by positivity)
    _ = Z ^ (h + 5 * η / 2) := by rw [← Real.rpow_add hZ0]; congr 1; ring
    _ ≤ W := hWlow
  -- the plateau's scales lie in the sieve window of the revised `lem:mean-sieve`
  have hy0 : 0 < Real.log (Real.log Z) := zero_lt_one.trans_le hy
  have hlogZ4 : (4 : ℝ) ≤ Real.log Z := (le_max_left _ _).trans hconst
  have hlogZ1 : (1 : ℝ) ≤ Real.log Z := by linarith only [hlogZ4]
  have hyZ : Real.log (Real.log Z) ≤ Real.log Z := Real.log_le_self (by linarith only [hlogZ1])
  have hηpos : 0 < η := hη
  simp only [Function.comp_apply] at hloglog
  have hη72 : η ≤ 1 / 72 := by
    change C / Real.log (Real.log Z) ≤ 1 / 72
    rw [div_le_div_iff₀ hy0 (by norm_num : (0:ℝ) < 72)]
    linarith only [hloglog]
  have hbudpow : ∀ n : ℕ, n ≤ Ams + 6 → (Real.log Z) ^ n ≤ Z ^ (η / 2) := by
    intro n hn
    calc (Real.log Z) ^ n ≤ (Real.log Z) ^ (Ams + 6) := pow_le_pow_right₀ hlogZ1 hn
      _ = Real.exp (((Ams + 6 : ℕ) : ℝ) * Real.log (Real.log Z)) := by
          rw [← Real.rpow_natCast (Real.log Z) (Ams + 6),
            Real.rpow_def_of_pos (by linarith only [hlogZ1]), mul_comm]
      _ ≤ Z ^ (η / 2) := hbud2
  have hceil1 : ((⌈1 / η⌉ : ℤ) : ℝ) ≤ Real.log (Real.log Z) / C + 1 := by
    have h1 : (1 : ℝ) / η = Real.log (Real.log Z) / C := by
      change 1 / (C / Real.log (Real.log Z)) = _
      field_simp
    refine le_of_lt ?_
    calc ((⌈1 / η⌉ : ℤ) : ℝ) < 1 / η + 1 := Int.ceil_lt_add_one _
      _ = Real.log (Real.log Z) / C + 1 := by rw [h1]
  have hfour : (4 : ℝ) ^ (⌈1 / η⌉ : ℤ) ≤ (Real.log Z) ^ C₄ := by
    rw [show (4 : ℝ) ^ (⌈1 / η⌉ : ℤ) = (4 : ℝ) ^ (((⌈1 / η⌉ : ℤ) : ℝ)) from
      (Real.rpow_intCast 4 _).symm]
    calc (4 : ℝ) ^ (((⌈1 / η⌉ : ℤ) : ℝ))
        ≤ (4 : ℝ) ^ (Real.log (Real.log Z) / C + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil1
      _ = 4 * (Real.log Z) ^ (Real.log 4 / C) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
          congr 1
          rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4),
            Real.rpow_def_of_pos (by linarith only [hlogZ1] : (0:ℝ) < Real.log Z)]
          congr 1
          field_simp
      _ ≤ (Real.log Z) ^ (Real.log 4 / C) * Real.log Z := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hlogZ4
            (Real.rpow_nonneg (by linarith only [hlogZ1]) _)
      _ = (Real.log Z) ^ C₄ := by
          rw [show C₄ = Real.log 4 / C + 1 from rfl,
            Real.rpow_add (by linarith only [hlogZ1]), Real.rpow_one]
  have hUwin : rowInputScale K Z x / (Real.log Z) ^ C₄ ≤ U := by
    refine le_trans ?_ hUlo
    have hLP : (0:ℝ) < (Real.log Z) ^ C₄ :=
      Real.rpow_pos_of_pos (by linarith only [hlogZ1]) _
    rw [div_le_iff₀ hLP]
    have h4pos : (0:ℝ) < (4:ℝ) ^ (⌈1 / η⌉ : ℤ) := by positivity
    have hr' : (1:ℝ) ≤ (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ) * (Real.log Z) ^ C₄ := by
      rw [zpow_neg, inv_mul_eq_div, le_div_iff₀ h4pos, one_mul]
      exact hfour
    calc rowInputScale K Z x = rowInputScale K Z x * 1 := (mul_one _).symm
      _ ≤ rowInputScale K Z x * ((4 : ℝ) ^ (-⌈1 / η⌉ : ℤ) * (Real.log Z) ^ C₄) :=
          mul_le_mul_of_nonneg_left hr' hS.le
      _ = rowInputScale K Z x * (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ) * (Real.log Z) ^ C₄ := by ring
  have hBwin : Z ^ (1 / 2 - x) / 4 ≤ (B : ℝ) := by
    have h1 : Z ^ (1 / 2 - x) ≤ Z ^ b := Real.rpow_le_rpow_of_exponent_le hZ1 hblo
    linarith only [h1, hBlo]
  have hBtop : (B : ℝ) ≤ Z ^ x := hBP
  obtain ⟨badRows, hbrSub, hbrCard, hgoodRow⟩ :=
    hmsAt Z hZmsle U B hUwin hUhi hBwin hBtop hB
  -- discard the exceptional rows
  set A' := A \ badRows with hA'def
  have hA'sub : A' ⊆ A := Finset.sdiff_subset
  have hA'card : (A.card : ℝ) / 2 ≤ (A'.card : ℝ) := by
    have hsplit : (A.card : ℝ) ≤ (A'.card : ℝ) + (badRows.card : ℝ) := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card (s := A) (t := badRows)
    have hbr : (badRows.card : ℝ) ≤ (A.card : ℝ) / 2 := by
      refine hbrCard.trans (le_trans ?_ (by linarith only [hA] :
        c * η ^ 2 * P / Real.log Z / 2 ≤ (A.card : ℝ) / 2))
      rw [div_div, le_div_iff₀ (by positivity : (0:ℝ) < Real.log Z * 2)]
      have hηsq : C ^ 2 / (Real.log Z) ^ 2 ≤ η ^ 2 := by
        rw [show η ^ 2 = C ^ 2 / (Real.log (Real.log Z)) ^ 2 by
          change (C / Real.log (Real.log Z)) ^ 2 = _
          rw [div_pow]]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hy0.le hyZ 2)
      have hstep : Cms * (Real.log Z) ^ Ams * (Real.log Z * 2) * (Real.log Z) ^ 2
          ≤ c * C ^ 2 * P := by
        have hc2 : 2 * Cms / (c * C ^ 2) ≤ Real.log Z :=
          (le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hconst))
        have hcc : (0:ℝ) < c * C ^ 2 := by positivity
        have hkey : Cms * 2 * (Real.log Z) ^ (Ams + 3) ≤ c * C ^ 2 * Z ^ (η / 2) := by
          calc Cms * 2 * (Real.log Z) ^ (Ams + 3)
              = (2 * Cms / (c * C ^ 2)) * (c * C ^ 2) * (Real.log Z) ^ (Ams + 3) := by
                field_simp
            _ ≤ Real.log Z * (c * C ^ 2) * (Real.log Z) ^ (Ams + 3) := by gcongr
            _ = c * C ^ 2 * (Real.log Z) ^ (Ams + 4) := by ring
            _ ≤ c * C ^ 2 * Z ^ (η / 2) :=
                mul_le_mul_of_nonneg_left (hbudpow (Ams + 4) (by omega)) hcc.le
        have hZx : Z ^ (η / 2) ≤ P := by
          change _ ≤ rowPrimeScale Z x
          unfold rowPrimeScale
          exact Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith only [hη72, hx, hηpos])
        calc Cms * (Real.log Z) ^ Ams * (Real.log Z * 2) * (Real.log Z) ^ 2
            = Cms * 2 * (Real.log Z) ^ (Ams + 3) := by ring
          _ ≤ c * C ^ 2 * Z ^ (η / 2) := hkey
          _ ≤ c * C ^ 2 * P := mul_le_mul_of_nonneg_left hZx hcc.le
      have hL2 : (0:ℝ) < (Real.log Z) ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ hL2
      refine hstep.trans ?_
      rw [show c * C ^ 2 * P
          = c * (C ^ 2 / (Real.log Z) ^ 2) * P * (Real.log Z) ^ 2 by field_simp]
      gcongr
    linarith only [hsplit, hbr]
  have hA'rows : ∀ l ∈ A', D.ShiftIndex l ∧ l ≡ 5 * D.g [MOD 24] :=
    fun l hl ↦ rowPrime_data hR (hrows (hA'sub hl))
  have hgoodIn : ∀ l ∈ A', ∃ G : Finset ℕ, G ⊆ meanSieveInputs U ∧
      ((G.card : ℝ) ≤ Cms * Real.sqrt (rowInputScale K Z x) * (Real.log Z) ^ Ams) ∧
      ∀ t ∈ meanSieveInputs U, t ∉ G → ∀ κ : ℕ,
        MeanSieveClass ((shiftSet D.F D.S).sup id) D.M B t κ →
          cms * Real.sqrt ((B : ℝ) * U) / (Real.log Z) ^ 2 ≤
            (meanSieveCountOn Z θ U (shiftSet D.F D.S) D.M κ B l t : ℝ) := by
    intro l hl
    have hlmem : l ∈ shiftIntervalPrimes (rowPrimeScale Z x) := by
      have hh := hrows (hA'sub hl)
      simp only [dyadicPrimes, Finset.mem_filter] at hh
      exact hh.1
    exact hgoodRow l hlmem (Finset.mem_sdiff.mp hl).2 (hA'rows l hl).1.2.1
  let badIn : ℕ → Finset ℕ := fun l ↦ if hl : l ∈ A' then (hgoodIn l hl).choose else ∅
  let T : ℕ → Finset ℕ := fun l ↦ rowInputs D l (U / 4) \ badIn l
  have hbadIn : ∀ l, ∀ hl : l ∈ A',
      (((badIn l).card : ℝ) ≤ Cms * Real.sqrt (rowInputScale K Z x) * (Real.log Z) ^ Ams) ∧
      ∀ t ∈ meanSieveInputs U, t ∉ badIn l → ∀ κ : ℕ,
        MeanSieveClass ((shiftSet D.F D.S).sup id) D.M B t κ →
          cms * Real.sqrt ((B : ℝ) * U) / (Real.log Z) ^ 2 ≤
            (meanSieveCountOn Z θ U (shiftSet D.F D.S) D.M κ B l t : ℝ) := by
    intro l hl
    have hspec := (hgoodIn l hl).choose_spec
    have he : badIn l = (hgoodIn l hl).choose := dif_pos hl
    rw [he]
    exact ⟨hspec.2.1, hspec.2.2⟩
  have hS2 : Real.sqrt (rowInputScale K Z x) ≤ Z ^ ((1 - x) / 2) := by
    rw [show Z ^ ((1 - x) / 2) = Real.sqrt (Z ^ (1 - x)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0.le]
      congr 1
      ring]
    refine Real.sqrt_le_sqrt ?_
    change Z / (4 * K * rowPrimeScale Z x) ≤ Z ^ (1 - x)
    rw [show Z ^ (1 - x) = Z / Z ^ x by rw [Real.rpow_sub hZ0, Real.rpow_one]]
    refine div_le_div_of_nonneg_left hZ0.le hP ?_
    change rowPrimeScale Z x ≤ 4 * K * rowPrimeScale Z x
    nlinarith only [hP, hK]
  have hgapx : (1 : ℝ) / 24 ≤ h - η - (1 - x) / 2 := by
    linarith only [hhlo, hη72, hx', hηpos]
  have hinputs : ∀ l ∈ A', Z ^ (h - η) / 2 ≤ ((T l).card : ℝ) := by
    intro l hl
    have hlo : Z ^ (h - η) ≤ (rowInputCount D l (U / 4) : ℝ) := (hhc l (hA'sub hl)).1
    have hsplit : ((rowInputs D l (U / 4)).card : ℝ)
        ≤ ((T l).card : ℝ) + ((badIn l).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card
        (s := rowInputs D l (U / 4)) (t := badIn l)
    rw [card_rowInputs D l (by positivity : (0:ℝ) ≤ U / 4)] at hsplit
    have hsmall : ((badIn l).card : ℝ) ≤ Z ^ (h - η) / 2 := by
      refine (hbadIn l hl).1.trans ?_
      have hkey : 2 * Cms * (Real.log Z) ^ Ams ≤ Z ^ (1 / 24 : ℝ) := by
        have hc2 : 2 * Cms ≤ Real.log Z :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hconst)))
        calc 2 * Cms * (Real.log Z) ^ Ams ≤ Real.log Z * (Real.log Z) ^ Ams := by gcongr
          _ = (Real.log Z) ^ (Ams + 1) := by ring
          _ ≤ Z ^ (η / 2) := hbudpow (Ams + 1) (by omega)
          _ ≤ Z ^ (1 / 24 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith only [hη72, hηpos])
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      calc Cms * Real.sqrt (rowInputScale K Z x) * (Real.log Z) ^ Ams * 2
          = 2 * Cms * (Real.log Z) ^ Ams * Real.sqrt (rowInputScale K Z x) := by ring
        _ ≤ Z ^ (1 / 24 : ℝ) * Z ^ ((1 - x) / 2) :=
            mul_le_mul hkey hS2 (Real.sqrt_nonneg _) (Real.rpow_nonneg hZ0.le _)
        _ = Z ^ (1 / 24 + (1 - x) / 2 : ℝ) := (Real.rpow_add hZ0 _ _).symm
        _ ≤ Z ^ (h - η) := Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith only [hgapx])
    linarith only [hlo, hsplit, hsmall]
  have hκex : ∀ t : ℕ, RowInputIndex D t → ∃ κ : ℕ, 0 < κ ∧
      (∀ u : ℕ, 0 < u → u ≡ κ [MOD 6 * shiftBound D.F D.S * D.M] →
        u ≡ 1 [MOD 6] ∧ u.Coprime D.M ∧ shiftBound D.F D.S ∣ B * t + u ^ 2 ∧
          D.ShiftIndex ((B * t + u ^ 2) / shiftBound D.F D.S)) := by
    intro t ht
    obtain ⟨κ₀, hκ₀⟩ := exists_column_progression D hD B t hB hB16 ht
    refine ⟨κ₀ + 6 * shiftBound D.F D.S * D.M, by positivity, fun u hu hmod ↦ ?_⟩
    exact hκ₀ u hu (hmod.trans ((Nat.modEq_iff_dvd'
      (Nat.le_add_right κ₀ (6 * shiftBound D.F D.S * D.M))).mpr ⟨1, by omega⟩).symm)
  have hroots : ∀ l ∈ A', ∀ t ∈ T l,
      cms * W / (Real.log Z) ^ 2 / 2 ≤ ((sieved D Z θ l B t U).card : ℝ) := by
    intro l hl t ht
    have htIn : t ∈ rowInputs D l (U / 4) := (Finset.mem_sdiff.mp ht).1
    have htBad : t ∉ badIn l := (Finset.mem_sdiff.mp ht).2
    obtain ⟨htU, htIdx, htdiv⟩ := (mem_rowInputs (by positivity : (0:ℝ) ≤ U / 4)).mp htIn
    obtain ⟨κ, hκpos, hκ⟩ := hκex t htIdx
    have hclass : MeanSieveClass ((shiftSet D.F D.S).sup id) D.M B t κ := by
      intro u hmod
      rw [sup_shiftSet_eq_shiftBound hD] at hmod ⊢
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · exfalso
        obtain ⟨hk1, -, -, -⟩ := hκ κ hκpos (Nat.ModEq.refl κ)
        have hdvd : 6 * shiftBound D.F D.S * D.M ∣ κ :=
          (Nat.modEq_zero_iff_dvd).mp hmod.symm
        have h6 : (6 : ℕ) ∣ κ := dvd_trans ⟨shiftBound D.F D.S * D.M, by ring⟩ hdvd
        change κ % 6 = 1 % 6 at hk1
        omega
      · obtain ⟨h1, -, h3, h4⟩ := hκ u hu hmod
        exact ⟨h1, h3, h4.2.1⟩
    have htMS : t ∈ meanSieveInputs U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htIdx.1, ?_⟩, htIdx.2.1⟩
      exact (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ U / 4)).mpr htU
    have hcount := (hbadIn l hl).2 t htMS htBad κ hclass
    have hconic2 : ∀ j ∈ shiftSet D.F D.S, ∀ t' ∈ rowInputs D l U,
        collisionRhs B j (shiftBound D.F D.S) t t' ≠ 0 →
          (({uv : ℕ × ℕ | (uv.1 : ℝ) ≤ Real.sqrt ((B : ℝ) * U) ∧
            (uv.2 : ℝ) ≤ Real.sqrt ((B : ℝ) * U) ∧
            (j : ℤ) * uv.1 ^ 2 - (shiftBound D.F D.S : ℤ) * uv.2 ^ 2 =
              collisionRhs B j (shiftBound D.F D.S) t t'}.ncard : ℕ) : ℝ) ≤ E := by
      intro j hj t' ht'
      have ht'le := ((mem_rowInputs hU0.le).mp ht').1
      exact hconic B j t t' U hj hU0.le hBU
        (htU.trans (by linarith only [hU0] : U / 4 ≤ U)) ht'le hWleast
    have hsv := card_sieved hD hU0 hB hB16 hκ hcount hE0.le hconic2
    rw [show Real.sqrt ((B : ℝ) * U) = W from rfl] at hsv
    have hloss : (shiftSet D.F D.S).card * (rowInputCount D l U : ℝ) * E
        ≤ cms * W / (Real.log Z) ^ 2 / 2 := by
      have hcount' : (rowInputCount D l U : ℝ) ≤ Z ^ (h + η) := (hhc l (hA'sub hl)).2
      have hFle : ((shiftSet D.F D.S).card : ℝ) ≤ (F.card : ℝ) + 1 := by
        change ((F.card : ℝ)) ≤ (F.card : ℝ) + 1
        linarith only []
      have hkey : 2 * ((F.card : ℝ) + 1) * (Real.log Z) ^ 2 ≤ cms * Z ^ (η / 2) := by
        have hc2 : 2 * ((F.card : ℝ) + 1) / cms ≤ Real.log Z :=
          (le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans hconst)))
        calc 2 * ((F.card : ℝ) + 1) * (Real.log Z) ^ 2
            = (2 * ((F.card : ℝ) + 1) / cms) * cms * (Real.log Z) ^ 2 := by field_simp
          _ ≤ Real.log Z * cms * (Real.log Z) ^ 2 := by gcongr
          _ = cms * (Real.log Z) ^ 3 := by ring
          _ ≤ cms * Z ^ (η / 2) := mul_le_mul_of_nonneg_left (hbudpow 3 (by omega)) hcms.le
      have hsplitZ : Z ^ (h + 5 * η / 2) = Z ^ (h + η) * E * Z ^ (η / 2) := by
        dsimp only [E]
        rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
        congr 1
        ring
      calc (shiftSet D.F D.S).card * (rowInputCount D l U : ℝ) * E
          ≤ ((F.card : ℝ) + 1) * Z ^ (h + η) * E :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hFle hcount' (Nat.cast_nonneg _) (by positivity)) hE0.le
        _ = (Z ^ (h + η) * E) * ((F.card : ℝ) + 1) := by ring
        _ ≤ (Z ^ (h + η) * E) * (cms * Z ^ (η / 2) / (2 * (Real.log Z) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (Real.log Z) ^ 2)]
            nlinarith only [hkey]
        _ = cms * (Z ^ (h + η) * E * Z ^ (η / 2)) / (2 * (Real.log Z) ^ 2) := by ring
        _ = cms * Z ^ (h + 5 * η / 2) / (2 * (Real.log Z) ^ 2) := by rw [hsplitZ]
        _ ≤ cms * W / (2 * (Real.log Z) ^ 2) := by gcongr
        _ = cms * W / (Real.log Z) ^ 2 / 2 := by ring
    linarith only [hsv, hloss]
  have hforced := count_survivors hmod hhecke hD hU0.le hB hB0
    (show (0:ℝ) ≤ cms * W / (Real.log Z) ^ 2 / 2 by positivity)
    (fun l hl ↦ hA'rows l hl)
    T (fun _ _ ↦ Finset.sdiff_subset) hinputs
    (fun l t ↦ sieved D Z θ l B t U)
    (fun l _ t _ ↦ sieved_subset_survivors D Z θ l B t U) hroots
    (fun e ↦ e = 1) (fun _ _ _ _ u hu j hj v hv e he ↦ sieved_divisor_eq_one hu hj hv he)
  have hmono : ((forcedOn D A' B U (fun e ↦ e = 1)).card : ℝ)
      ≤ ((forcedCoprime D A B U).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (forcedOn_subset_of_subset _ hA'sub))
  have hchain : (A'.card : ℝ) * (Z ^ (h - η) / 2) * (cms * W / (Real.log Z) ^ 2 / 2)
      ≤ ((forcedCoprime D A B U).card : ℝ) := le_trans (by exact_mod_cast hforced) hmono
  -- the sieve costs a square root of the plateau's budget
  have hEsq : Real.sqrt E = Z ^ (η / 2) := by
    dsimp only [E]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0.le]
    congr 1
    ring
  have hWratio : Real.sqrt ((B : ℝ) * S) ≤ W * Real.sqrt E := by
    have hEr : (1:ℝ) ≤ (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ) * E := le_trans (by linarith only [hK]) hKr
    rw [show W * Real.sqrt E = Real.sqrt ((B : ℝ) * U * E) from
      (Real.sqrt_mul (by positivity) E).symm]
    refine Real.sqrt_le_sqrt ?_
    calc (B:ℝ) * S ≤ (B:ℝ) * S * ((4 : ℝ) ^ (-⌈1 / η⌉ : ℤ) * E) :=
          le_mul_of_one_le_right (by positivity) hEr
      _ = (B:ℝ) * (S * (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ)) * E := by ring
      _ ≤ (B:ℝ) * U * E := by gcongr
  have hAr : c * P ≤ (A.card : ℝ) * E := calc
    _ = (c * P / Real.log Z) * Real.log Z := (div_mul_cancel₀ _ (by linarith only [hlogZ1])).symm
    _ ≤ (c * P / Real.log Z) * (η ^ 2 * E) := mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = (c * η ^ 2 * P / Real.log Z) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hE0.le
  have hQ1 : (1:ℝ) ≤ Q := by
    have hJ1 : (1:ℝ) ≤ (shiftBound D.F D.S : ℝ) := by exact_mod_cast hJ
    have hM1 : (1:ℝ) ≤ (D.M : ℝ) := by exact_mod_cast hM
    dsimp only [Q]
    nlinarith only [hJ1, hM1]
  have hsqE : 8 * (Real.log Z) ^ 2 ≤ cms * Q * Z ^ (η / 2) := by
    have hc2 : 8 * Q / cms ≤ Real.log Z :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hconst)
    have h8 : 8 / cms ≤ Real.log Z := le_trans (by
      rw [div_le_div_iff₀ hcms hcms]
      nlinarith only [hQ1, hcms]) hc2
    calc 8 * (Real.log Z) ^ 2 = (8 / cms) * cms * (Real.log Z) ^ 2 := by field_simp
      _ ≤ Real.log Z * cms * (Real.log Z) ^ 2 := by gcongr
      _ = cms * (Real.log Z) ^ 3 := by ring
      _ ≤ cms * Z ^ (η / 2) := mul_le_mul_of_nonneg_left (hbudpow 3 (by omega)) hcms.le
      _ ≤ cms * Q * Z ^ (η / 2) := by
          have : (0:ℝ) ≤ cms * Z ^ (η / 2) := by positivity
          nlinarith only [hQ1, this, hcms, Real.rpow_nonneg hZ0.le (η / 2)]
  have hfinal : c / Q * P * Real.sqrt ((B : ℝ) * S) * Z ^ (h - 3 * η)
      ≤ (A.card : ℝ) / 2 * (Z ^ (h - η) / 2) * (cms * W / (Real.log Z) ^ 2 / 2) := by
    have hrw : (A.card : ℝ) / 2 * (Z ^ (h - η) / 2) * (cms * W / (Real.log Z) ^ 2 / 2)
        = (A.card : ℝ) * W * Z ^ (h - η) * cms / (8 * (Real.log Z) ^ 2) := by
      field_simp
      ring
    rw [hrw, le_div_iff₀ (by positivity : (0:ℝ) < 8 * (Real.log Z) ^ 2)]
    calc c / Q * P * Real.sqrt ((B : ℝ) * S) * Z ^ (h - 3 * η) * (8 * (Real.log Z) ^ 2)
        = (c * P) * Real.sqrt ((B : ℝ) * S) * Z ^ (h - 3 * η) * (8 * (Real.log Z) ^ 2) / Q := by
          field_simp
      _ ≤ ((A.card : ℝ) * E) * (W * Real.sqrt E) * Z ^ (h - 3 * η) *
            (8 * (Real.log Z) ^ 2) / Q := by
          gcongr
      _ = ((A.card : ℝ) * W) * (E * Real.sqrt E * Z ^ (h - 3 * η)) *
            (8 * (Real.log Z) ^ 2) / Q := by ring
      _ = ((A.card : ℝ) * W) * Z ^ (h - 3 * η / 2) * (8 * (Real.log Z) ^ 2) / Q := by
          rw [show E * Real.sqrt E * Z ^ (h - 3 * η) = Z ^ (h - 3 * η / 2) by
            rw [hEsq]
            dsimp only [E]
            rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
            congr 1
            ring]
      _ ≤ ((A.card : ℝ) * W) * Z ^ (h - 3 * η / 2) * (cms * Q * Z ^ (η / 2)) / Q := by
          gcongr
      _ = ((A.card : ℝ) * W) * (Z ^ (h - 3 * η / 2) * Z ^ (η / 2)) * cms * (Q / Q) := by ring
      _ = (A.card : ℝ) * W * Z ^ (h - η) * cms := by
          have hz : Z ^ (h - 3 * η / 2) * Z ^ (η / 2) = Z ^ (h - η) := by
            rw [← Real.rpow_add hZ0]
            congr 1
            ring
          rw [hz, div_self (by linarith only [hQ1] : Q ≠ 0)]
          ring
  refine le_trans hfinal (le_trans ?_ hchain)
  gcongr

end PartitionParityEtaPowers.Rows
