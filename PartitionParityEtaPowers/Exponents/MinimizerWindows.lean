/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import PartitionParityEtaPowers.Common.CountMonotone
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects

/-! # A finite partition retaining minimizers through ties -/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

abbrev cutoff (t : ℝ) : ℝ := exp (exp t)

private abbrev cutoffTime (n : ℕ) : ℝ := log (log (n : ℝ))

private theorem cutoffTime_spec {n : ℕ} (hn : 1 < n) : cutoff (cutoffTime n) = n := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  simp [cutoff, cutoffTime, exp_log (log_pos hn'), exp_log (zero_lt_one.trans hn')]

theorem cutoff_strictMono : StrictMono cutoff := exp_strictMono.comp exp_strictMono

theorem cutoff_tendsto : Tendsto cutoff atTop atTop :=
  tendsto_exp_atTop.comp tendsto_exp_atTop

private theorem partCount_eq_floorCount (j : ZMod 2) {X : ℝ} (hX : 0 ≤ X) :
    partCount j X = partCount j (⌊X⌋₊ : ℕ) := by
  unfold partCount countUpTo
  congr 1
  ext n
  simp only [mem_ofPred_eq, Nat.cast_le, Nat.le_floor_iff hX]

/-- Increasing an integer cutoff by one increments just the count of its new parity.
Used in `eq:mean-pair`. -/
theorem partCount_succ (j : ZMod 2) (n : ℕ) :
    partCount j ((n + 1 : ℕ) : ℝ) = partCount j n +
      if (partitionNumber (n + 1) : ZMod 2) = j then 1 else 0 := by
  let P := fun k : ℕ ↦ (partitionNumber k : ZMod 2) = j
  let s := {k : ℕ | k ≤ n ∧ P k}
  let s' := {k : ℕ | k ≤ n + 1 ∧ P k}
  change {k : ℕ | (k : ℝ) ≤ ↑(n + 1 : ℕ) ∧ P k}.ncard =
    {k : ℕ | (k : ℝ) ≤ (n : ℝ) ∧ P k}.ncard + if P (n + 1) then 1 else 0
  simp only [Nat.cast_le]
  change s'.ncard = s.ncard + if P (n + 1) then 1 else 0
  by_cases h : P (n + 1)
  · have hs : s' = insert (n + 1) s := by
      ext k
      change (k ≤ n + 1 ∧ P k) ↔ k = n + 1 ∨ (k ≤ n ∧ P k)
      constructor
      · rintro ⟨hk, hPk⟩
        by_cases e : k = n + 1
        · exact Or.inl e
        · exact Or.inr ⟨by omega, hPk⟩
      · rintro (rfl | ⟨hk, hPk⟩)
        · exact ⟨le_rfl, h⟩
        · exact ⟨by omega, hPk⟩
    have hnot : n + 1 ∉ s := fun hk ↦ (Nat.not_succ_le_self n) hk.1
    have hfinite : s.Finite := (finite_Iic n).subset fun _ hk ↦ hk.1
    rw [hs, ite_eq_left h, ncard_insert_of_notMem hnot hfinite]
  · have hs : s' = s := by
      ext k
      change (k ≤ n + 1 ∧ P k) ↔ k ≤ n ∧ P k
      constructor
      · rintro ⟨hk, hPk⟩
        have hk' : k ≠ n + 1 := fun e ↦ h (e ▸ hPk)
        exact ⟨by omega, hPk⟩
      · exact fun hk ↦ ⟨hk.1.trans (Nat.le_succ n), hk.2⟩
    rw [hs, ite_eq_right h, Nat.add_zero]

private theorem parity_cases (j : ZMod 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two ordinary counts together count every index, including zero. Used in `eq:mean-pair`. -/
theorem partCount_sum_floor {X : ℝ} (hX : 0 ≤ X) :
    partCount 0 X + partCount 1 X = ⌊X⌋₊ + 1 := by
  rw [partCount_eq_floorCount 0 hX, partCount_eq_floorCount 1 hX]
  generalize ⌊X⌋₊ = n
  induction n with
  | zero =>
    have h (j : ZMod 2) :
        partCount j (0 : ℝ) = if (partitionNumber 0 : ZMod 2) = j then 1 else 0 := by
      unfold partCount countUpTo
      by_cases hP : (partitionNumber 0 : ZMod 2) = j
      · have hs : {k : ℕ | (k : ℝ) ≤ 0 ∧ (partitionNumber k : ZMod 2) = j} = {0} := by
          ext k
          simp only [mem_ofPred_eq, mem_singleton_iff, ← Nat.cast_zero (R := ℝ), Nat.cast_le,
            Nat.le_zero]
          exact ⟨And.left, fun e ↦ ⟨e, e ▸ hP⟩⟩
        rw [hs, ncard_singleton, ite_eq_left hP]
      · have hs : {k : ℕ | (k : ℝ) ≤ 0 ∧ (partitionNumber k : ZMod 2) = j} = ∅ := by
          ext k
          simp only [mem_ofPred_eq, mem_empty_iff_false, ← Nat.cast_zero (R := ℝ), Nat.cast_le,
            Nat.le_zero, iff_false]
          exact fun ⟨e, hk⟩ ↦ hP (e ▸ hk)
        rw [hs, ncard_empty, ite_eq_right hP]
    simp only [Nat.cast_zero, h]
    rcases parity_cases (partitionNumber 0 : ZMod 2) with hP | hP <;>
      simp [hP, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  | succ n ih =>
    rw [partCount_succ, partCount_succ]
    rcases parity_cases (partitionNumber (n + 1) : ZMod 2) with hP | hP <;>
      simp only [hP, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
        ite_false, ite_true, Nat.add_zero] <;> omega

/-- Ordinary parity counts are monotone in the real cutoff. Used in `sec:mean`. -/
theorem partCount_monotone (j : ZMod 2) : Monotone (partCount j) :=
  monotone_countUpTo _

/-- The smaller ordinary parity count is monotone in the real cutoff. Used in `sec:mean`. -/
theorem smallerCount_monotone : Monotone smallerCount :=
  fun _ _ h ↦ min_le_min (partCount_monotone 0 h) (partCount_monotone 1 h)

private theorem exponentAt_mono_count {H K : ℝ → ℕ} {x : ℝ} (hx : 1 < x)
    (hH : H x ≤ K x) (hpos : 0 < H x) : exponentAt H x ≤ exponentAt K x :=
  div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hpos) (Nat.cast_le.mpr hH))
    (log_pos hx).le

/-- With positive counts the minimum of the logarithmic rates is the rate of the minimum.
Used in `sec:mean`. -/
theorem minimumRate_eq_exponentAt {t : ℝ} (ht : 0 < smallerCount (exp (exp t))) :
    minimumRate t = exponentAt smallerCount (exp (exp t)) := by
  by_cases h : partCount 0 (cutoff t) ≤ partCount 1 (cutoff t)
  · have he : smallerCount (cutoff t) = partCount 0 (cutoff t) := min_eq_left h
    rw [he] at ht
    have hrate := exponentAt_mono_count (one_lt_exp_iff.mpr (exp_pos t)) h ht
    calc
      minimumRate t = parityRate 0 t := min_eq_left hrate
      _ = exponentAt smallerCount (cutoff t) := by simp only [parityRate, exponentAt, he]
  · have h' := le_of_not_ge h
    have he : smallerCount (cutoff t) = partCount 1 (cutoff t) := min_eq_right h'
    rw [he] at ht
    have hrate := exponentAt_mono_count (one_lt_exp_iff.mpr (exp_pos t)) h' ht
    calc
      minimumRate t = parityRate 1 t := min_eq_right hrate
      _ = exponentAt smallerCount (cutoff t) := by simp only [parityRate, exponentAt, he]

private theorem rate_decay {H : ℝ → ℕ} (hH : Monotone H) {t y : ℝ} (hy : 0 ≤ y)
    (hpos : 0 < H (cutoff t)) :
    exp (-y) * exponentAt H (cutoff t) ≤ exponentAt H (cutoff (t + y)) := by
  have hcount := hH (cutoff_strictMono.monotone (show t ≤ t + y by linarith))
  have hm := log_le_log (by exact_mod_cast hpos) (Nat.cast_le.mpr hcount)
  have hlog (u : ℝ) : log (cutoff u) = exp u := log_exp _
  rw [exponentAt, exponentAt, hlog, hlog, exp_add, exp_neg, inv_mul_eq_div, div_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

private theorem parityRate_decay (j : ZMod 2) {t y : ℝ} (hy : 0 ≤ y)
    (hpos : 0 < smallerCount (cutoff t)) :
    exp (-y) * parityRate j t ≤ parityRate j (t + y) := by
  apply rate_decay (partCount_monotone j) hy
  rcases parity_cases j with rfl | rfl
  · exact hpos.trans_le (min_le_left _ _)
  · exact hpos.trans_le (min_le_right _ _)

theorem eventual_count_pos {H : ℝ → ℕ} (hc : CrudeCountBound H) :
    ∀ᶠ X in atTop, 0 < H X := by
  obtain ⟨c, hc, Z₀, hZ₀, hbound⟩ := hc
  filter_upwards [eventually_ge_atTop Z₀] with X hX
  have hx : 0 < X := by linarith
  have hlog := log_pos (hZ₀.trans_le hX)
  exact_mod_cast (show 0 < (H X : ℝ) from
    (show 0 < c * X ^ (3 / 4 : ℝ) / (log X) ^ 4 by positivity).trans_le (hbound X hX))

/-- The crude lower bound loses no fixed amount in the eventual cutoff exponent.
Used in `sec:mean`. -/
theorem eventual_exponentAt_gt_of_crude {H : ℝ → ℕ} (hc : CrudeCountBound H) {a : ℝ}
    (ha : a < 3 / 4) : ∀ᶠ X in atTop, a < exponentAt H X := by
  obtain ⟨c, hc, Z₀, hZ₀, hbound⟩ := hc
  have hloglog : Tendsto (fun X : ℝ ↦ log (log X) / log X) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hlim : Tendsto (fun X : ℝ ↦ 3 / 4 + (log c / log X - 4 * (log (log X) / log X)))
      atTop (𝓝 (3 / 4)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_log_atTop.const_div_atTop (log c)).sub (hloglog.const_mul 4))
  filter_upwards [eventually_ge_atTop Z₀, hlim.eventually_const_lt ha] with X hX hnear
  have hx : 0 < X := by linarith
  have hlog := log_pos (hZ₀.trans_le hX)
  have h := log_le_log (by positivity : 0 < c * X ^ (3 / 4 : ℝ) / (log X) ^ 4) (hbound X hX)
  rw [log_div (by positivity) (by positivity), log_mul hc.ne' (by positivity),
    log_rpow hx, log_pow] at h
  refine hnear.trans_le ((le_div_iff₀ hlog).mpr ?_)
  calc
    _ = log c + (3 / 4 : ℝ) * log X - 4 * log (log X) := by field_simp; ring
    _ ≤ _ := h

/-- On the double-logarithmic time scale the same crude estimate bounds the minimum rate.
Used in `sec:mean`. -/
theorem eventual_minimumRate_gt_of_crude (hc : CrudeCountBound smallerCount) {a : ℝ}
    (ha : a < 3 / 4) : ∀ᶠ t in atTop, a < minimumRate t := by
  filter_upwards [cutoff_tendsto.eventually (eventual_count_pos hc),
    cutoff_tendsto.eventually (eventual_exponentAt_gt_of_crude hc ha)] with t hpos hrate
  exact (minimumRate_eq_exponentAt hpos).symm ▸ hrate

-- At a tied integer cutoff, keep the parity chosen at the preceding cutoff.
private def selectedParity : ℕ → ZMod 2
  | 0 => if partCount 0 0 ≤ partCount 1 0 then 0 else 1
  | n + 1 =>
    if partCount 0 ((n + 1 : ℕ) : ℝ) < partCount 1 ((n + 1 : ℕ) : ℝ) then 0
    else if partCount 1 ((n + 1 : ℕ) : ℝ) < partCount 0 ((n + 1 : ℕ) : ℝ) then 1
    else selectedParity n

private theorem selectedParity_count (n : ℕ) :
    smallerCount n = partCount (selectedParity n) n := by
  cases n with
  | zero =>
    simp only [selectedParity, Nat.cast_zero, smallerCount]
    split_ifs with h
    · exact min_eq_left h
    · exact min_eq_right (le_of_not_ge h)
  | succ n =>
    simp only [selectedParity, smallerCount]
    split_ifs with h₀ h₁
    · exact min_eq_left h₀.le
    · exact min_eq_right h₁.le
    · rcases parity_cases (selectedParity n) with hp | hp
      · rw [hp, min_eq_left (le_of_not_gt h₁)]
      · rw [hp, min_eq_right (le_of_not_gt h₀)]

private def switchesAt (n : ℕ) : Prop :=
  1 < n + 1 ∧ selectedParity (n + 1) ≠ selectedParity n

-- At a switch the preceding counts must be equal, since only one of them can grow by one.
private theorem switch_count {n : ℕ} (hn : switchesAt n) :
    2 * smallerCount ((n + 1 : ℕ) : ℝ) = n + 1 := by
  have hswitch := hn.2
  have hs := selectedParity_count n
  have hsum := partCount_sum_floor (X := (n : ℝ)) (by positivity)
  rw [Nat.floor_natCast] at hsum
  have h₀ := partCount_succ 0 n
  have h₁ := partCount_succ 1 n
  simp only [selectedParity] at hswitch
  split_ifs at hswitch with ha hb
  · have hp := (parity_cases (selectedParity n)).resolve_left (Ne.symm hswitch)
    rw [hp, smallerCount] at hs
    rw [smallerCount, min_eq_left ha.le]
    have hle : partCount 1 n ≤ partCount 0 n := hs ▸ min_le_left _ _
    split_ifs at h₀ h₁ <;> omega
  · have hp := (parity_cases (selectedParity n)).resolve_right (Ne.symm hswitch)
    rw [hp, smallerCount] at hs
    rw [smallerCount, min_eq_right hb.le]
    have hle : partCount 0 n ≤ partCount 1 n := hs ▸ min_le_right _ _
    split_ifs at h₀ h₁ <;> omega
  · exact (hswitch rfl).elim

private theorem selectedParity_at_cutoff {t : ℝ} (ht : 0 < smallerCount (cutoff t)) :
    minimumRate t = parityRate (selectedParity ⌊cutoff t⌋₊) t := by
  rw [minimumRate_eq_exponentAt ht]
  have he : smallerCount (cutoff t) = partCount (selectedParity ⌊cutoff t⌋₊) (cutoff t) := by
    unfold smallerCount
    rw [partCount_eq_floorCount 0 (exp_pos _).le, partCount_eq_floorCount 1 (exp_pos _).le,
      ← smallerCount, selectedParity_count, ← partCount_eq_floorCount _ (exp_pos _).le]
  simp only [parityRate, exponentAt, he]

private theorem selectedParity_stable {u v : ℝ} (huv : u ≤ v)
    (h : ∀ n, switchesAt n → cutoffTime (n + 1) ∉ Ioc u v) :
    selectedParity ⌊cutoff v⌋₊ = selectedParity ⌊cutoff u⌋₊ := by
  have hfloor : ⌊cutoff u⌋₊ ≤ ⌊cutoff v⌋₊ := Nat.floor_mono (cutoff_strictMono.monotone huv)
  have hbounded (k : ℕ) (huk : ⌊cutoff u⌋₊ ≤ k) (hkv : k ≤ ⌊cutoff v⌋₊) :
      selectedParity k = selectedParity ⌊cutoff u⌋₊ := by
    induction k, huk using Nat.le_induction with
    | base => rfl
    | succ k huk ih =>
      refine (not_ne_iff.mp (fun hne ↦ ?_)).trans (ih (by omega))
      have hxlow : cutoff u < (↑(k + 1 : ℕ) : ℝ) := lt_of_not_ge fun hle ↦
        (show ¬k + 1 ≤ ⌊cutoff u⌋₊ by omega) (Nat.le_floor hle)
      have hxhigh : (↑(k + 1 : ℕ) : ℝ) ≤ cutoff v :=
        (Nat.cast_le.mpr hkv).trans (Nat.floor_le (exp_pos _).le)
      have hk : 1 < k + 1 := by
        exact_mod_cast (one_lt_exp_iff.mpr (exp_pos u)).trans hxlow
      apply h k ⟨hk, hne⟩
      rw [mem_Ioc, ← cutoff_strictMono.lt_iff_lt, ← cutoff_strictMono.le_iff_le, cutoffTime_spec hk]
      exact ⟨hxlow, hxhigh⟩
  exact hbounded _ hfloor le_rfl

private theorem eventually_switch_rate {a : ℝ} (ha : a < 1) :
    ∀ᶠ t in atTop, ∀ n, switchesAt n → cutoffTime (n + 1) = t → a < minimumRate t := by
  have hlim : Tendsto (fun X : ℝ ↦ 1 - log 4 / log X) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_log_atTop.const_div_atTop (log 4))
  filter_upwards [cutoff_tendsto.eventually (hlim.eventually_const_lt ha)] with t hlt n hn ht
  have hx : cutoff t = ((n + 1 : ℕ) : ℝ) := ht ▸ cutoffTime_spec hn.1
  have hcount : cutoff t / 4 ≤ (smallerCount (cutoff t) : ℝ) := by
    have h := switch_count hn
    have h' : (2 : ℝ) * smallerCount (cutoff t) = cutoff t := by
      rw [hx]
      exact_mod_cast h
    linarith
  have hcount_pos : 0 < smallerCount (cutoff t) := by
    exact_mod_cast ((show 0 < cutoff t / 4 by positivity).trans_le hcount)
  rw [minimumRate_eq_exponentAt hcount_pos]
  refine hlt.trans_le ((le_div_iff₀ (log_pos (one_lt_exp_iff.mpr (exp_pos t)))).mpr ?_)
  have hlog := log_le_log (show 0 < cutoff t / 4 by positivity) hcount
  rw [log_div (exp_pos _).ne' (by norm_num)] at hlog
  calc
    _ = log (cutoff t) - log 4 := by field_simp [((log_pos (one_lt_exp_iff.mpr (exp_pos t)))).ne']
    _ ≤ _ := hlog

private theorem eventually_constant_minimizer (hc : CrudeCountBound smallerCount)
    (h : upperExponent smallerCount < 1) :
    ∃ j : ZMod 2, ∀ᶠ t in atTop, minimumRate t = parityRate j t := by
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have hbounded : IsBoundedUnder (· ≤ ·) atTop (exponentAt smallerCount) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventual_count_pos hc] with X hX hp
    have hfloor : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hsum := partCount_sum_floor (X := X) (by linarith)
    have hmin : smallerCount X ≤ ⌊X⌋₊ := by
      have h₀ : smallerCount X ≤ partCount 0 X := min_le_left _ _
      have h₁ : smallerCount X ≤ partCount 1 X := min_le_right _ _
      omega
    apply (div_le_one (log_pos (by linarith : 1 < X))).mpr
    exact log_le_log (by exact_mod_cast hp)
      ((Nat.cast_le.mpr hmin).trans (Nat.floor_le (by linarith)))
  have hr := eventually_lt_of_limsup_lt ha hbounded
  obtain ⟨u, hu⟩ := eventually_atTop.mp
    ((eventually_switch_rate ha').and (cutoff_tendsto.eventually (hr.and (eventual_count_pos hc))))
  refine ⟨selectedParity ⌊cutoff u⌋₊, (eventually_ge_atTop u).mono fun t ht ↦ ?_⟩
  rw [selectedParity_at_cutoff (hu t ht).2.2,
    selectedParity_stable ht (fun n hn hmem ↦ ?_)]
  have hbase := hu (cutoffTime (n + 1)) hmem.1.le
  exact ((hbase.1 n hn rfl).trans_eq (minimumRate_eq_exponentAt hbase.2.2)).not_gt hbase.2.1

-- Use only genuine switches as internal partition points, not all integer cutoffs.
private theorem partition_at_switches {A T : ℝ} (hAT : A ≤ T) :
    ∃ n : ℕ, ∃ p : Fin (n + 2) → ℝ,
      Monotone p ∧ p 0 = A ∧ p (Fin.last (n + 1)) = T ∧
      ∀ i : Fin (n + 1),
        (∀ t ∈ Ioo (p i.castSucc) (p i.succ),
          selectedParity ⌊cutoff t⌋₊ = selectedParity ⌊cutoff (p i.castSucc)⌋₊) ∧
        (i ≠ 0 → ∃ k, switchesAt k ∧ cutoffTime (k + 1) = p i.castSucc) := by
  classical
  rcases hAT.eq_or_lt with rfl | hAT
  · refine ⟨0, fun _ ↦ A, monotone_const, rfl, rfl, fun i ↦ ⟨?_, ?_⟩⟩
    · exact fun _ h ↦ (h.1.not_ge h.2.le).elim
    · exact fun hi ↦ (hi (Fin.ext (by have := i.isLt; omega))).elim
  let loc (n : ℕ) := cutoffTime (n + 1)
  let core := (Finset.range (⌊cutoff T⌋₊ + 1)).filter fun k ↦ switchesAt k ∧ loc k ∈ Ioo A T
  let S := insert A (insert T (core.image loc))
  have hA : A ∈ S := Finset.mem_insert_self _ _
  have hT : T ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmem {t : ℝ} (ht : t ∈ S) : t = A ∨ t = T ∨ ∃ k ∈ core, loc k = t := by
    simpa only [S, Finset.mem_insert, Finset.mem_image] using ht
  have hclosed {t : ℝ} (ht : t ∈ S) : t ∈ Icc A T := by
    rcases hmem ht with rfl | rfl | ⟨k, hk, rfl⟩
    · exact ⟨le_rfl, hAT.le⟩
    · exact ⟨hAT.le, le_rfl⟩
    · exact Ioo_subset_Icc_self (Finset.mem_filter.mp hk).2.2
  have hswitch_mem {k : ℕ} (hk : switchesAt k) (hloc : loc k ∈ Ioo A T) : loc k ∈ S := by
    have hle : (↑(k + 1 : ℕ) : ℝ) ≤ cutoff T :=
      (cutoffTime_spec hk.1).symm.trans_le (cutoff_strictMono.monotone hloc.2.le)
    have hbound := Nat.le_floor hle
    have hcore : k ∈ core := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hloc⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hcore))
  have hsize : 2 ≤ S.card := by
    have h : ({A, T} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hA
      · exact hT
    simpa [hAT.ne] using Finset.card_le_card h
  let n := S.card - 2
  have hn : S.card = n + 2 := by dsimp [n]; omega
  let e := S.orderIsoOfFin hn
  let p (k : Fin (n + 2)) : ℝ := (e k : ℝ)
  have hp : StrictMono p := fun _ _ h ↦ e.strictMono h
  have hp_mem (k) : p k ∈ S := (e k).2
  have hsurj {x : ℝ} (hx : x ∈ S) : ∃ k, p k = x := by
    obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hp₀ : p 0 = A := by
    obtain ⟨k, hk⟩ := hsurj hA
    exact ((hclosed (hp_mem 0)).1).antisymm' (hk ▸ hp.monotone (Fin.zero_le k))
  have hpT : p (Fin.last (n + 1)) = T := by
    obtain ⟨k, hk⟩ := hsurj hT
    exact (hclosed (hp_mem _)).2.antisymm (hk ▸ hp.monotone (Fin.le_last k))
  refine ⟨n, p, hp.monotone, hp₀, hpT, fun i ↦ ⟨?_, ?_⟩⟩
  · intro t ht
    apply selectedParity_stable ht.1.le
    intro k hk hloc
    have hloc' : loc k ∈ Ioo A T :=
      ⟨(hclosed (hp_mem i.castSucc)).1.trans_lt hloc.1,
        (hloc.2.trans_lt ht.2).trans_le (hclosed (hp_mem i.succ)).2⟩
    obtain ⟨j, hj⟩ := hsurj (hswitch_mem hk hloc')
    have h₁ : i.castSucc < j := hp.lt_iff_lt.mp (hj ▸ hloc.1)
    have h₂ : j < i.succ := hp.lt_iff_lt.mp (hj ▸ hloc.2.trans_lt ht.2)
    have hj₁ : (i : ℕ) < (j : ℕ) := h₁
    have hj₂ : (j : ℕ) < (i : ℕ) + 1 := h₂
    omega
  · intro hi
    rcases hmem (hp_mem i.castSucc) with h | h | ⟨k, hk, h⟩
    · have hi' : i.castSucc = 0 := hp.injective (h.trans hp₀.symm)
      exact (hi (Fin.ext (congrArg (fun k : Fin (n + 2) ↦ k.val) hi'))).elim
    · have hi' : i.castSucc = Fin.last (n + 1) := hp.injective (h.trans hpT.symm)
      have hval := congrArg Fin.val hi'
      change (i : ℕ) = n + 1 at hval
      omega
    · exact ⟨k, (Finset.mem_filter.mp hk).2.1, h⟩

private abbrev windowOffset : ℝ := log (3 / 2)

private abbrev windowWidth : ℝ := log (10 / 9)

private abbrev windowLevel (ε t : ℝ) : ℝ := log (minimumRate t / (3 / 4)) + ε

private def RateTest : Prop :=
  ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 → ∀ η ξ : ℝ, 0 < η → 0 < ξ →
    ∀ᶠ t : ℝ in atTop, ∀ j : ZMod 2, parityRate j t < ρ - η →
      5 / (8 * ρ) - ξ ≤ parityRate j (t + log (2 * ρ))

private theorem le_windowLevel_of_exp_le {ε t a : ℝ}
    (h : (3 / 4) * exp (a - ε) ≤ minimumRate t) : a ≤ windowLevel ε t := by
  have hpos : 0 < minimumRate t := (by positivity : 0 < (3 / 4) * exp (a - ε)).trans_le h
  have hr := (le_log_iff_exp_le (by positivity : 0 < minimumRate t / (3 / 4))).mpr
    ((le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 4)).mpr (by rwa [mul_comm]))
  dsimp [windowLevel]
  linarith

-- Fix a test scale just below the shifting parameter and use monotonicity to transport its output.
private theorem eventually_window_rule_near (hc : CrudeCountBound smallerCount) (hscale : RateTest)
    {ε v : ℝ} (hε : 0 < ε) (hv : v ∈ Ioo 0 (windowWidth / 2)) :
    ∀ᶠ t in atTop, ∀ w ∈ Ioo v (v + ε / 2), ∀ j : ZMod 2,
      minimumRate t = parityRate j t →
      minimumRate (t + windowOffset + w) = parityRate j (t + windowOffset + w) →
      windowLevel ε t < w → windowWidth - w ≤ windowLevel ε (t + windowOffset + w) := by
  let ρ := (3 / 4 : ℝ) * exp v
  have hρ : 3 / 4 < ρ := by dsimp [ρ]; linarith [one_lt_exp_iff.mpr hv.1]
  have hρ₀ : 0 < ρ := by linarith
  have hρ₁ : ρ < 5 / 6 := by
    have hb : 0 < windowWidth := log_pos (by norm_num)
    have hvb : v < windowWidth := by linarith [hv.2]
    have := (lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10 / 9)).mp hvb
    dsimp [ρ]
    linarith
  let η := ρ - (3 / 4) * exp (v - ε / 2)
  let B := 5 / (8 * ρ)
  let ξ := B - B * exp (-ε / 2)
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hη : 0 < η := by
    dsimp [η, ρ]
    linarith [exp_lt_exp.mpr (by linarith : v - ε / 2 < v)]
  have hξ : 0 < ξ := by
    apply sub_pos.mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left (exp_lt_one_iff.mpr (by linarith)) hBpos
  have hshift : log (2 * ρ) = windowOffset + v := by
    rw [show 2 * ρ = (3 / 2) * exp v by dsimp [ρ]; ring,
      log_mul (by norm_num) (exp_pos v).ne', log_exp]
  have hB : B = (3 / 4) * exp (windowWidth - v) := by
    rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 10 / 9)]
    dsimp [B, ρ]
    field_simp
    ring
  filter_upwards [hscale ρ hρ hρ₁ η ξ hη hξ,
    eventual_minimumRate_gt_of_crude hc (by norm_num : (0 : ℝ) < 3 / 4),
    cutoff_tendsto.eventually (eventual_count_pos hc)] with t htest hrpos hcpos w hw j h₁ h₂ hsmall
  have hsmall' : parityRate j t < ρ - η := by
    rw [← h₁, show ρ - η = (3 / 4) * exp (v - ε / 2) by dsimp [η]; ring]
    have hlog : log (minimumRate t / (3 / 4)) < v - ε / 2 := by
      dsimp [windowLevel] at hsmall
      linarith [hw.2]
    simpa only [mul_comm (exp _)] using
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3 / 4)).mp
        ((log_lt_iff_lt_exp (by positivity)).mp hlog)
  have hrate : B * exp (-ε / 2) ≤ parityRate j (t + windowOffset + v) := by
    have h := htest j hsmall'
    rwa [show 5 / (8 * ρ) - ξ = B * exp (-ε / 2) by dsimp only [ξ]; change B - (B - _) = _; ring,
      hshift, ← add_assoc] at h
  have hvpos : 0 < smallerCount (cutoff (t + windowOffset + v)) := by
    have hl : 0 < windowOffset := log_pos (by norm_num)
    exact hcpos.trans_le (smallerCount_monotone (cutoff_strictMono.monotone
      (show t ≤ t + windowOffset + v by linarith [hv.1])))
  have hdecay := parityRate_decay j (sub_nonneg.mpr hw.1.le) hvpos
  rw [show t + windowOffset + v + (w - v) = t + windowOffset + w by ring, ← h₂] at hdecay
  apply le_windowLevel_of_exp_le
  calc
    _ ≤ (3 / 4) * exp (windowWidth - w - ε / 2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = exp (-(w - v)) * (B * exp (-ε / 2)) := by
      rw [hB]
      calc
        _ = (3 / 4) * (exp (-(w - v)) * (exp (windowWidth - v) * exp (-ε / 2))) := by
          rw [← exp_add, ← exp_add]
          congr 2
          ring
        _ = _ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrate (exp_pos _).le).trans hdecay

-- A finite subcover lets a single eventual time work for the entire compact parameter interval.
private theorem eventually_uniform_window_rule (hc : CrudeCountBound smallerCount)
    (hscale : RateTest) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ w ∈ Icc δ (windowWidth / 2), ∀ j : ZMod 2,
      minimumRate t = parityRate j t →
      minimumRate (t + windowOffset + w) = parityRate j (t + windowOffset + w) →
      windowLevel ε t < w → windowWidth - w ≤ windowLevel ε (t + windowOffset + w) := by
  let U (v : Ioo 0 (windowWidth / 2)) : Set ℝ := Ioo (v : ℝ) ((v : ℝ) + ε / 2)
  have hcover : Icc δ (windowWidth / 2) ⊆ ⋃ v, U v := by
    intro w hw
    have h₀ : max 0 (w - ε / 2) < w := max_lt (hδ.trans_le hw.1) (by linarith)
    obtain ⟨v, hv₀, hv₁⟩ := exists_between h₀
    have hv : v ∈ Ioo 0 (windowWidth / 2) := ⟨(le_max_left _ _).trans_lt hv₀, hv₁.trans_le hw.2⟩
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, hv₁, by linarith [lt_of_le_of_lt (le_max_right _ _) hv₀]⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ ↦ isOpen_Ioo) hcover
  have h := (eventually_all_finset s).mpr (fun v _ ↦ eventually_window_rule_near hc hscale hε v.2)
  filter_upwards [h] with t ht w hw
  obtain ⟨v, hv⟩ := mem_iUnion.mp (hs hw)
  obtain ⟨hvs, hvw⟩ := mem_iUnion.mp hv
  exact ht v hvs w hvw

private theorem eventually_window_nonneg (hc : CrudeCountBound smallerCount) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, 0 ≤ windowLevel ε t := by
  have htest : (3 / 4 : ℝ) * exp (0 - ε) < 3 / 4 := by
    linarith [exp_lt_one_iff.mpr (show 0 - ε < 0 by linarith)]
  exact (eventual_minimumRate_gt_of_crude hc htest).mono fun _ ht ↦ le_windowLevel_of_exp_le ht.le

private theorem eventually_window_penalty (hc : CrudeCountBound smallerCount) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ n, switchesAt n → cutoffTime (n + 1) = t →
      ∀ y ≥ 0, log (4 / 3) - y ≤ windowLevel ε (t + y) := by
  have htest : exp (-ε) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hε)
  filter_upwards [eventually_switch_rate htest, cutoff_tendsto.eventually (eventual_count_pos hc)]
    with t hswitch ht n hn hloc y hy
  have hpos : 0 < smallerCount (cutoff (t + y)) :=
    ht.trans_le (smallerCount_monotone (cutoff_strictMono.monotone (by linarith)))
  have hdecay := rate_decay smallerCount_monotone hy ht
  rw [← minimumRate_eq_exponentAt ht, ← minimumRate_eq_exponentAt hpos] at hdecay
  apply le_windowLevel_of_exp_le
  calc
    _ = exp (-y) * exp (-ε) := by
      rw [exp_sub, exp_sub, exp_log (by norm_num : (0 : ℝ) < 4 / 3), exp_neg, exp_neg]
      field_simp
    _ ≤ minimumRate (t + y) :=
      (mul_le_mul_of_nonneg_left (hswitch n hn hloc).le (exp_pos _).le).trans hdecay

/-- A finite partition retaining minimizers through ties (`sec:mean`). -/
@[blueprint "lem_minimizer_windows"]
theorem minimizerWindows (hc : CrudeCountBound smallerCount)
    (heven : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
      ∀ᶠ t : ℝ in atTop, parityRate 0 t < ρ - ε →
        1 / 2 + 1 / (4 * ρ) - ξ ≤ parityRate 0 (t + Real.log (2 * ρ)))
    (hodd : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
      ∀ᶠ t : ℝ in atTop, parityRate 1 t < ρ - ε →
        5 / (8 * ρ) - ξ ≤ parityRate 1 (t + Real.log (2 * ρ))) :
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < Real.log (10 / 9) / 2 →
      let F := fun t ↦ Real.log (minimumRate t / (3 / 4)) + ε
      let l := Real.log (3 / 2)
      let b := Real.log (10 / 9)
      ∃ T₀ : ℝ, (∀ t ≥ T₀, 0 ≤ F t) ∧
        ∀ T ≥ T₀, ∃ n : ℕ, ∃ p : Fin (n + 2) → ℝ, ∃ j : Fin (n + 1) → ZMod 2,
          Monotone p ∧ p 0 = T₀ ∧ p (Fin.last (n + 1)) = T ∧
          ∀ i : Fin (n + 1),
            let I := Set.Ioo (p i.castSucc) (p i.succ)
            (∀ t ∈ I, minimumRate t = parityRate (j i) t) ∧
            (∀ w ∈ Set.Icc δ (b / 2), ∀ t ∈ I, t + l + w ∈ I →
              F t < w → b - w ≤ F (t + l + w)) ∧
            (i ≠ 0 → ∀ y ≥ 0, Real.log (4 / 3) - y ≤ F (p i.castSucc + y))) ∧
    (upperExponent smallerCount < 1 →
      ∃ j : ZMod 2, ∀ᶠ t in atTop, minimumRate t = parityRate j t) := by
  have hscale : RateTest := by
    intro ρ hρ hρ' η ξ hη hξ
    have hρ₀ : 0 < ρ := by linarith
    have hρ₁ : ρ < 1 := by linarith
    have hle : (5 : ℝ) / (8 * ρ) ≤ 1 / 2 + 1 / (4 * ρ) := by
      field_simp [hρ₀]
      linarith
    filter_upwards [heven ρ hρ hρ₁ η ξ hη hξ, hodd ρ hρ hρ' η ξ hη hξ] with t he ho j hj
    rcases parity_cases j with rfl | rfl
    · exact (sub_le_sub_right hle ξ).trans (he hj)
    · exact ho hj
  refine ⟨?_, eventually_constant_minimizer hc⟩
  intro ε δ hε hδ _
  have hevent := (eventually_window_nonneg hc hε).and
    ((cutoff_tendsto.eventually (eventual_count_pos hc)).and
      ((eventually_uniform_window_rule hc hscale hε hδ).and (eventually_window_penalty hc hε)))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hevent
  refine ⟨T₀, fun t ht ↦ (hT₀ t ht).1, fun T hT ↦ ?_⟩
  obtain ⟨n, p, hp, hp₀, hpT, hpartition⟩ := partition_at_switches hT
  let j (i : Fin (n + 1)) := selectedParity ⌊cutoff (p i.castSucc)⌋₊
  refine ⟨n, p, j, hp, hp₀, hpT, fun i ↦ ?_⟩
  have hleft : T₀ ≤ p i.castSucc := hp₀ ▸ hp (Fin.zero_le _)
  have hmin (t) (ht : t ∈ Ioo (p i.castSucc) (p i.succ)) : minimumRate t = parityRate (j i) t := by
    rw [selectedParity_at_cutoff (hT₀ t (hleft.trans ht.1.le)).2.1, (hpartition i).1 t ht]
  refine ⟨hmin, ?_, ?_⟩
  · intro w hw t ht hshift
    exact (hT₀ t (hleft.trans ht.1.le)).2.2.1 w hw (j i) (hmin t ht) (hmin _ hshift)
  · intro hi
    obtain ⟨k, hk, hloc⟩ := (hpartition i).2 hi
    exact (hT₀ _ hleft).2.2.2 k hk hloc

end PartitionParityEtaPowers.Exponents
