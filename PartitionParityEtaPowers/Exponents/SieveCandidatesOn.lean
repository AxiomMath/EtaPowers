/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents.SieveCandidates

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Core

/-!
# Candidates in a general progression

`sieveCandidates` runs over `u ≡ 1` modulo `6`.  The restricted sieve of the revised
`lem:mean-sieve` runs over one class `κ` modulo `6JM`, so the progression has a general
step.  The count is `W/(6·step) + O(1)`; `card_Ico_residue_discrepancy` already holds for
every modulus, so the bound follows from the length of `(W/3, W/2)`.
-/

public section

open Filter Finset

namespace PartitionParityEtaPowers.Exponents

/-- Every candidate lies in the open interval. -/
theorem sieveCandidatesOn_mem {W : ℝ} {step κ u : ℕ} (hW : 0 ≤ W)
    (hu : u ∈ sieveCandidatesOn W step κ) :
    W / 3 < u ∧ (u : ℝ) < W / 2 ∧ (u : ZMod step) = (κ : ZMod step) := by
  obtain ⟨hmem, hres⟩ := mem_filter.mp hu
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hmem
  refine ⟨?_, ?_, hres⟩
  · exact (Nat.lt_floor_add_one (W / 3)).trans_le (by exact_mod_cast hlo)
  · have h1 : (u : ℝ) ≤ (⌈W / 2⌉₊ : ℝ) - 1 := by
      have : u + 1 ≤ ⌈W / 2⌉₊ := hhi
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this
      linarith
    have h2 : (⌈W / 2⌉₊ : ℝ) - 1 < W / 2 := by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ W / 2 by linarith)
      linarith
    linarith

/-- The progression supplies at least `W / (50 * step)` candidates once `W` is large
compared with the step. -/
@[blueprint "lem_sieve_candidates_on_card"]
theorem sieveCandidatesOn_card_ge {W : ℝ} {step κ : ℕ} (hstep : 0 < step)
    (hW : 150 * step ≤ W) : W / (50 * step) ≤ (sieveCandidatesOn W step κ).card := by
  haveI : NeZero step := ⟨hstep.ne'⟩
  have hstepR : (1 : ℝ) ≤ step := by exact_mod_cast hstep
  have hWpos : (0 : ℝ) < W := lt_of_lt_of_le (by positivity) hW
  set a := ⌊W / 3⌋₊ + 1 with ha
  set b := ⌈W / 2⌉₊ with hb
  -- The interval is long: `b - a ≥ W/6 - 2`.
  have hlen : W / 6 - 2 ≤ ((Finset.Ico a b).card : ℝ) := by
    rw [Nat.card_Ico]
    have haR : (a : ℝ) ≤ W / 3 + 1 := by
      rw [ha]; push_cast; linarith [Nat.floor_le (show (0:ℝ) ≤ W / 3 by linarith)]
    have hbR : W / 2 ≤ (b : ℝ) := by rw [hb]; exact Nat.le_ceil _
    have hab : a ≤ b := by
      by_contra hcon
      push_neg at hcon
      have : (b : ℝ) < a := by exact_mod_cast hcon
      linarith
    have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by
      push_cast [Nat.cast_sub hab]; ring
    rw [hsub]
    linarith
  -- The residue class takes its share up to one.
  have hdisc := card_Ico_residue_discrepancy (m := step) a b (κ : ZMod step)
  have hshare : ((Finset.Ico a b).card : ℝ) / step - 1 ≤
      (((Finset.Ico a b).filter (fun h : ℕ ↦ (h : ZMod step) = (κ : ZMod step))).card : ℝ) := by
    have := abs_le.mp hdisc
    linarith [this.1]
  have hstep0 : (0 : ℝ) < step := by linarith
  have hmono : (W / 6 - 2) / step ≤ ((Finset.Ico a b).card : ℝ) / step :=
    div_le_div_of_nonneg_right hlen hstep0.le
  have hfinal : W / (50 * step) ≤ (W / 6 - 2) / step - 1 := by
    have h1 : W / (50 * (step : ℝ)) = W / 50 / step := (div_div W 50 step).symm
    have h2 : (W / 6 - 2) / (step : ℝ) - 1 = (W / 6 - 2 - step) / step := by
      field_simp
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by nlinarith [hW, hstepR]) hstep0.le
  calc W / (50 * step) ≤ (W / 6 - 2) / step - 1 := hfinal
    _ ≤ ((Finset.Ico a b).card : ℝ) / step - 1 := by linarith
    _ ≤ _ := hshare

/-- Membership in the restricted progression. -/
theorem mem_sieveCandidatesOn_iff {W : ℝ} {step κ u : ℕ} (hW : 0 ≤ W) :
    u ∈ sieveCandidatesOn W step κ ↔
      (u ≡ κ [MOD step] ∧ W / 3 < (u : ℝ) ∧ (u : ℝ) < W / 2) := by
  constructor
  · intro hu
    obtain ⟨h1, h2, h3⟩ := sieveCandidatesOn_mem hW hu
    exact ⟨(ZMod.natCast_eq_natCast_iff u κ step).mp h3, h1, h2⟩
  · rintro ⟨hmod, hlo, hhi⟩
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,
      (ZMod.natCast_eq_natCast_iff u κ step).mpr hmod⟩
    · have hlt : (⌊W / 3⌋₊ : ℝ) < u :=
        lt_of_le_of_lt (Nat.floor_le (by linarith)) hlo
      have : ⌊W / 3⌋₊ < u := by exact_mod_cast hlt
      omega
    · have hlt : (u : ℝ) < (⌈W / 2⌉₊ : ℝ) := lt_of_lt_of_le hhi (Nat.le_ceil _)
      exact_mod_cast hlt

/-- Every candidate is at most the scale. -/
theorem sieveCandidatesOn_le {W : ℝ} {step κ : ℕ} (hW : 0 ≤ W) :
    ∀ u ∈ sieveCandidatesOn W step κ, (u : ℝ) ≤ W := by
  intro u hu
  have h := (sieveCandidatesOn_mem hW hu).2.1
  linarith

end PartitionParityEtaPowers.Exponents
