/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Set.Defs
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.Ring.RingNF

/-! # Preservation of a surplus up to the indicated fraction of the remaining scale -/

public section

namespace PartitionParityEtaPowers.Exponents

/-- Persistence through a fraction of the remaining logarithmic scale (`sec:frequency`). -/
@[blueprint "lem_golden_persistence"]
theorem goldenPersistence (H : ℝ → ℕ) (hmono : Monotone H)
    (halt : AlternativeCountBound goldenExponent H) :
    ∃ c > (0 : ℝ), ∃ L ≥ Real.exp 1, ∀ s ≥ L,
      goldenThreshold c (Real.exp s) ≤ (H (Real.exp s) : ℝ) ∨
        ∃ u ∈ Set.Icc s (2 * goldenExponent * s),
          ∀ q ∈ Set.Icc u (u + intervalProportion * (2 * goldenExponent * s - u)),
            goldenThreshold c (Real.exp q) ≤ (H (Real.exp q) : ℝ) := by
  obtain ⟨C, hC, Z₀, hZ₀, hAlt⟩ := halt
  refine ⟨C, hC, max (Real.exp 1) (Real.log Z₀), le_max_left _ _, ?_⟩
  intro s hs
  have hs₀ : Real.exp 1 ≤ s := (le_max_left _ _).trans hs
  have hspos : 0 < s := (Real.exp_pos 1).trans_le hs₀
  have hcut : Z₀ ≤ Real.exp s :=
    (Real.log_le_iff_le_exp ((Real.exp_pos 1).trans hZ₀)).mp ((le_max_right _ _).trans hs)
  rcases hAlt (Real.exp s) hcut with h | ⟨t, ht, hpos, hlog⟩
  · exact Or.inl h
  let u := t * s
  let v := 2 * goldenExponent * s
  have hexp : (Real.exp s) ^ t = Real.exp u := by
    rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp, mul_comm s t]
  rw [hexp] at hpos
  rw [hexp, Real.log_exp] at hlog
  have hsu : s ≤ u := by simpa [u] using mul_le_mul_of_nonneg_right ht.1 hspos.le
  have huv : u ≤ v := mul_le_mul_of_nonneg_right ht.2 hspos.le
  refine Or.inr ⟨u, ⟨hsu, huv⟩, ?_⟩
  intro q hq
  have hsq := hsu.trans hq.1
  have hq₀ := hs₀.trans hsq
  have hqpos := hspos.trans_le hsq
  have hlogs : 0 < Real.log s := zero_lt_one.trans_le ((Real.le_log_iff_exp_le hspos).mpr hs₀)
  have hlogq : 0 < Real.log q := zero_lt_one.trans_le ((Real.le_log_iff_exp_le hqpos).mpr hq₀)
  -- The permitted logarithmic loss increases with the scale.
  have hloss : s / Real.log s ≤ q / Real.log q := by
    have hanti := Real.log_div_self_antitoneOn hs₀ hq₀ hsq
    apply (div_le_div_iff₀ hlogs hlogq).mpr
    simpa only [mul_comm] using (div_le_div_iff₀ hqpos hspos).mp hanti
  have hR : 0 < goldenExponent := by
    unfold goldenExponent
    linarith only [Real.sqrt_nonneg (5 : ℝ)]
  have hidentity : (goldenExponent - 3 / 4) * (2 * goldenExponent) = (1 - goldenExponent) / 2 := by
    unfold goldenExponent
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hsurplus : goldenExponent * u + (goldenExponent - 3 / 4) * (v - u) -
      C * (s / Real.log s) ≤ Real.log (H (Real.exp u) : ℝ) := by
    calc
      _ = (3 * t / 4 + (1 - goldenExponent) / 2 - C / Real.log s) * s := by
        dsimp only [u, v]
        linear_combination s * hidentity
      _ ≤ _ := (le_div_iff₀ hspos).mp hlog
  have hRq : goldenExponent * q ≤ goldenExponent * u + (goldenExponent - 3 / 4) * (v - u) := by
    calc
      _ ≤ goldenExponent * (u + intervalProportion * (v - u)) :=
        mul_le_mul_of_nonneg_left hq.2 hR.le
      _ = _ := by
        rw [mul_add, ← mul_assoc goldenExponent intervalProportion, intervalProportion,
          mul_div_cancel₀ _ hR.ne']
  have hHle : H (Real.exp u) ≤ H (Real.exp q) := hmono (Real.exp_le_exp_of_le hq.1)
  have hHq : 0 < (H (Real.exp q) : ℝ) := Nat.cast_pos'.mpr (hpos.trans_le hHle)
  unfold goldenThreshold
  rw [Real.rpow_le_iff_le_log (Real.exp_pos q) hHq, Real.log_exp]
  calc
    (goldenExponent - C / Real.log q) * q = goldenExponent * q - C * (q / Real.log q) := by ring
    _ ≤ Real.log (H (Real.exp u) : ℝ) :=
      (sub_le_sub hRq (mul_le_mul_of_nonneg_left hloss hC.le)).trans hsurplus
    _ ≤ _ := Real.log_le_log (Nat.cast_pos'.mpr hpos) (Nat.cast_le.mpr hHle)

end PartitionParityEtaPowers.Exponents
