/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.OrderClosed
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects

/-! # Bound the two limiting exponents from the variable-scale alternative -/

public section

open Filter Real
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

/-- The logarithmic loss in the crude estimate does not affect the eventual exponent.
Used in `eq:lim`. -/
private theorem eventually_lt_exponentAt_of_crude {H : ℝ → ℕ} (hcrude : CrudeCountBound H)
    {a : ℝ} (ha : a < 3 / 4) : ∀ᶠ X in atTop, a < exponentAt H X := by
  obtain ⟨c, hc, Z₀, hZ₀, hbound⟩ := hcrude
  have hloglog : Tendsto (fun X : ℝ ↦ log (log X) / log X) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hlimit : Tendsto (fun X : ℝ ↦ 3 / 4 + (log c / log X - 4 * (log (log X) / log X)))
      atTop (𝓝 (3 / 4)) := by
    have hconst := tendsto_log_atTop.const_div_atTop (log c)
    simpa using tendsto_const_nhds.add (hconst.sub (hloglog.const_mul 4))
  filter_upwards [eventually_ge_atTop Z₀, hlimit.eventually_const_lt ha] with X hX hnear
  have hXpos : 0 < X := by linarith
  have hlog : 0 < log X := log_pos (hZ₀.trans_le hX)
  have hpow := rpow_pos_of_pos hXpos (3 / 4 : ℝ)
  have hpos : 0 < c * X ^ (3 / 4 : ℝ) / (log X) ^ 4 := by positivity
  have hlogle := log_le_log hpos (hbound X hX)
  rw [log_div (mul_ne_zero hc.ne' hpow.ne') (pow_ne_zero 4 hlog.ne'),
    log_mul hc.ne' hpow.ne', log_rpow hXpos, log_pow] at hlogle
  refine hnear.trans_le ((le_div_iff₀ hlog).2 ?_)
  calc
    _ = log c + (3 / 4 : ℝ) * log X - 4 * log (log X) := by field_simp; ring
    _ ≤ _ := hlogle

/-- At cutoffs below an intermediate exponent, the alternative forces frequent high exponents
at dilated cutoffs. Used in `eq:lim`. -/
private theorem upperExponent_of_alternative {H : ℝ → ℕ}
    (hlower : ∀ᶠ X in atTop, 0 ≤ exponentAt H X) (hupper : ∀ᶠ X in atTop, exponentAt H X ≤ 1)
    {ρ : ℝ} (hρpos : 0 < ρ) (hρ₁ : ρ < 1) (hLρ : lowerExponent H < ρ)
    (halt : AlternativeCountBound ρ H) : 1 / 2 + 1 / (4 * ρ) ≤ upperExponent H := by
  let a := (ρ + lowerExponent H) / 2
  have hLa : lowerExponent H < a := by dsimp [a]; linarith
  have haρ : a < ρ := by dsimp [a]; linarith
  have hsmall : ∃ᶠ Z in atTop, exponentAt H Z < a := by
    change ¬ (∀ᶠ Z in atTop, ¬ exponentAt H Z < a)
    simp only [not_lt]
    intro ha
    exact hLa.not_ge (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hupper) ha)
  obtain ⟨C, hC, Z₀, hZ₀, hbound⟩ := halt
  have herror : Tendsto (fun Z : ℝ ↦ C / log (log Z)) atTop (𝓝 0) :=
    (tendsto_log_atTop.comp tendsto_log_atTop).const_div_atTop C
  refine (le_limsup_iff (isCoboundedUnder_le_of_eventually_le atTop hlower)
    (isBoundedUnder_of_eventually_le hupper)).2 ?_
  intro y hy
  have hε : 0 < min (ρ - a) (1 / 2 + 1 / (4 * ρ) - y) := lt_min (sub_pos.mpr haρ) (sub_pos.mpr hy)
  refine frequently_atTop.2 fun X ↦ ?_
  obtain ⟨Z, hXZ, haZ, hZ, hE⟩ := Frequently.forall_exists_of_atTop
    (hsmall.and_eventually ((eventually_ge_atTop Z₀).and (herror.eventually_lt_const hε))) X
  have hZe := hZ₀.trans_le hZ
  have hZ₁ : 1 < Z := (one_lt_exp_iff.mpr zero_lt_one).trans hZe
  have hZpos := zero_lt_one.trans hZ₁
  have hlogZ : 1 < log Z := by simpa only [log_exp] using log_lt_log (exp_pos 1) hZe
  have hlogpos := zero_lt_one.trans hlogZ
  rcases hbound Z hZ with hfirst | ⟨t, ht, -, hsecond⟩
  · have hfirst' : ρ - C / log (log Z) ≤ exponentAt H Z :=
      (le_div_iff₀ hlogpos).2 (le_log_of_rpow_le hZpos hfirst)
    linarith [hE.trans_le (min_le_left _ _)]
  · have htpos : 0 < t := zero_lt_one.trans_le ht.1
    have hZt : Z ≤ Z ^ t := by
      calc
        Z = Z ^ (1 : ℝ) := (rpow_one Z).symm
        _ ≤ _ := rpow_le_rpow_of_exponent_le hZ₁.le ht.1
    have hmain : (1 - ρ) / (4 * ρ) * t ≤ (1 - ρ) / 2 := by
      calc
        _ ≤ (1 - ρ) / (4 * ρ) * (2 * ρ) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = _ := by field_simp; ring
    have herr : C / log (log Z) ≤ C / log (log Z) * t := by
      simpa using mul_le_mul_of_nonneg_left ht.1 (div_nonneg hC.le (log_pos hlogZ).le)
    have hscale : 3 / 4 + (1 - ρ) / (4 * ρ) - C / log (log Z) ≤ exponentAt H (Z ^ t) := by
      rw [exponentAt, log_rpow hZpos, mul_comm t, ← div_div (log (H (Z ^ t) : ℝ)) (log Z) t]
      apply (le_div_iff₀ htpos).2
      linarith only [hmain, herr, hsecond]
    have hbase : 3 / 4 + (1 - ρ) / (4 * ρ) = 1 / 2 + 1 / (4 * ρ) := by field_simp; ring
    rw [hbase] at hscale
    have hy' : y < 1 / 2 + 1 / (4 * ρ) - C / log (log Z) := by
      linarith only [hE.trans_le (min_le_right _ _)]
    exact ⟨Z ^ t, hXZ.trans hZt, hy'.trans_le hscale⟩

/-- Bound the two limiting exponents from the variable-scale alternative (`sec:frequency`). -/
@[blueprint "lem_variable_scale_limits"]
theorem variableScaleLimits (H : ℝ → ℕ) (hle : ∀ᶠ X in Filter.atTop, (H X : ℝ) ≤ X)
    (hcrude : CrudeCountBound H)
    (halt : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < goldenExponent → AlternativeCountBound ρ H) :
    3 / 4 ≤ lowerExponent H ∧ lowerExponent H ≤ upperExponent H ∧ upperExponent H ≤ 1 ∧
      1 / 2 + 1 / (4 * lowerExponent H) ≤ upperExponent H := by
  have hlower : ∀ᶠ X in atTop, 0 ≤ exponentAt H X :=
    (eventually_lt_exponentAt_of_crude hcrude (by norm_num)).mono fun _ h ↦ h.le
  have hupper : ∀ᶠ X in atTop, exponentAt H X ≤ 1 := by
    filter_upwards [hle, eventually_ge_atTop (2 : ℝ)] with X hX h2
    have hlog : 0 < log X := log_pos (by linarith)
    by_cases hzero : H X = 0
    · simp [exponentAt, hzero]
    · have hpos : 0 < (H X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
      exact (div_le_one hlog).2 (log_le_log hpos hX)
  have hL : 3 / 4 ≤ lowerExponent H :=
    (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le atTop hupper)
      (isBoundedUnder_of_eventually_ge hlower)).2 fun _ ha ↦
        eventually_lt_exponentAt_of_crude hcrude ha
  have hLU : lowerExponent H ≤ upperExponent H :=
    liminf_le_limsup (isBoundedUnder_of_eventually_le hupper)
      (isBoundedUnder_of_eventually_ge hlower)
  refine ⟨hL, hLU, limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlower) hupper, ?_⟩
  have hsqrtlo : (2 : ℝ) < √5 := lt_sqrt_of_sq_lt (by norm_num)
  have hsqrthi : √(5 : ℝ) < 7 / 3 := by
    have h := sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < (7 / 3) ^ 2)
    rwa [sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)] at h
  have hRlo : 3 / 4 < goldenExponent := by unfold goldenExponent; linarith
  have hRhi : goldenExponent < 5 / 6 := by unfold goldenExponent; linarith
  have hRpos : 0 < goldenExponent := by linarith
  have hLpos : 0 < lowerExponent H := by linarith
  by_cases hRL : goldenExponent ≤ lowerExponent H
  · have hgold : 4 * goldenExponent ^ 2 - 2 * goldenExponent = 1 := by
      unfold goldenExponent
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hrecip : 1 / (4 * goldenExponent) = goldenExponent - 1 / 2 := by
      apply (div_eq_iff (by positivity)).2
      nlinarith only [hgold]
    calc
      _ ≤ 1 / 2 + 1 / (4 * goldenExponent) := by
        gcongr
      _ = goldenExponent := by linarith
      _ ≤ upperExponent H := hRL.trans hLU
  · have hLR := lt_of_not_ge hRL
    -- Take ρ down to the lower exponent from strictly above.
    have hcont : ContinuousAt (fun ρ : ℝ ↦ 1 / 2 + 1 / (4 * ρ)) (lowerExponent H) :=
      continuousAt_const.add (continuousAt_const.div (continuousAt_id.const_mul 4) (by positivity))
    by_contra! h
    obtain ⟨ρ, hLρ, hρR, hρup⟩ :=
      ((eventually_lt_nhds hLR).and (hcont.tendsto.eventually_const_lt h)).exists_gt
    have hρ : 3 / 4 < ρ := hL.trans_lt hLρ
    exact hρup.not_ge (upperExponent_of_alternative hlower hupper (by linarith)
      (by linarith) hLρ (halt ρ hρ hρR))

end PartitionParityEtaPowers.Exponents
