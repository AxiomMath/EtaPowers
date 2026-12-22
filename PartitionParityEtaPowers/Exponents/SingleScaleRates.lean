/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-! # One-scale translations for the even and odd rates -/

public section

open Filter Real
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

/-- A small rate gives the input count bound, including when the count vanishes.
Used in `eq:mean-rule`. -/
private theorem count_lt_rpow_of_parityRate_lt {j : ZMod 2} {t a : ℝ}
    (h : parityRate j t < a) :
    (partCount j (exp (exp t)) : ℝ) < exp (exp t) ^ a := by
  have hlog : 0 < log (exp (exp t)) := by simpa only [log_exp] using exp_pos t
  exact lt_rpow_of_log_lt (exp_pos _) ((div_lt_iff₀ hlog).mp h)

/-- A translation in the double-logarithmic parameter raises the cutoff to a power.
Used in `eq:mean-rule`. -/
private theorem parityRate_shift (j : ZMod 2) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    parityRate j (t + log s) = exponentAt (partCount j) (exp (exp t) ^ s) := by
  unfold parityRate
  rw [exp_add, exp_log hs, exp_mul]

/-- One-scale translations for the even and odd rates (`sec:mean`). -/
@[blueprint "lem_single_scale_rates"]
theorem singleScaleRates
    (hEven : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, (partCount 0 Z : ℝ) < Z ^ (ρ - ε) →
        c * Z ^ (ρ + 1 / 2) / (Real.log Z) ^ 2 ≤ (partCount 0 (Z ^ (2 * ρ)) : ℝ))
    (hOdd : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 →
      ∀ {m : ℕ} (v : Fin (m + 1) → ℝ), StrictMono v → 3 - 2 * ρ ≤ v 0 →
        v (Fin.last m) = 2 * ρ → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
          ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, (partCount 1 Z : ℝ) < Z ^ (ρ - ε) →
            ∃ i : Fin (m + 1),
              Z ^ (v i / 2 + gridOddHeight ρ v i - ξ) ≤ (partCount 1 (Z ^ v i) : ℝ)) :
    (∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
      ∀ᶠ t : ℝ in atTop, parityRate 0 t < ρ - ε →
        1 / 2 + 1 / (4 * ρ) - ξ ≤ parityRate 0 (t + Real.log (2 * ρ))) ∧
    (∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
      ∀ᶠ t : ℝ in atTop, parityRate 1 t < ρ - ε →
        5 / (8 * ρ) - ξ ≤ parityRate 1 (t + Real.log (2 * ρ))) := by
  have hZtop : Tendsto (fun t : ℝ ↦ exp (exp t)) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_exp_atTop
  constructor
  · intro ρ hρ hρ' ε ξ hε hξ
    obtain ⟨c, hc, Z₀, hZ₀, hgrid⟩ := hEven ρ hρ hρ' ε hε
    have hs : 0 < 2 * ρ := by linarith
    have hloglog : Tendsto (fun Z : ℝ ↦ log (log Z) / log Z) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
    have hlimit : Tendsto (fun Z : ℝ ↦ 2 * (log (log Z) / log Z) - log c / log Z) atTop (𝓝 0) := by
      simpa using (hloglog.const_mul 2).sub (tendsto_log_atTop.const_div_atTop (log c))
    filter_upwards [hZtop.eventually_ge_atTop Z₀,
      hZtop.eventually (hlimit.eventually_lt_const (mul_pos hs hξ))] with t ht hloss
    intro hrate
    let Z := exp (exp t)
    have hZ : 0 < Z := exp_pos _
    have hlogZ : 0 < log Z := log_pos (hZ₀.trans_le ht)
    have hbound := hgrid Z ht (count_lt_rpow_of_parityRate_lt hrate)
    have hpow := rpow_pos_of_pos hZ (ρ + 1 / 2)
    have hlog := log_le_log (show 0 < c * Z ^ (ρ + 1 / 2) / log Z ^ 2 by positivity) hbound
    rw [log_div (mul_ne_zero hc.ne' hpow.ne') (pow_ne_zero 2 hlogZ.ne'),
      log_mul hc.ne' hpow.ne', log_rpow hZ, log_pow] at hlog
    have hloss' : 2 * log (log Z) - log c < 2 * ρ * ξ * log Z := by
      apply (div_lt_iff₀ hlogZ).mp
      rw [sub_div, mul_div_assoc]
      exact hloss
    rw [parityRate_shift 0 t hs, exponentAt, log_rpow hZ]
    apply (le_div_iff₀ (mul_pos hs hlogZ)).mpr
    calc
      _ = (ρ + 1 / 2 - 2 * ρ * ξ) * log Z := by
        have hρne : ρ ≠ 0 := by linarith
        field_simp
        ring
      _ ≤ _ := by linarith only [hloss', hlog]
  · intro ρ hρ hρ' ε ξ hε hξ
    have hs : 0 < 2 * ρ := by linarith
    -- The singleton grid has its only output at scale `2 * ρ`.
    let v : Fin 1 → ℝ := fun _ ↦ 2 * ρ
    have hv : StrictMono v := by
      intro i k hik
      rw [Fin.eq_zero i, Fin.eq_zero k] at hik
      exact (lt_irrefl _ hik).elim
    obtain ⟨Z₀, hZ₀, hgrid⟩ :=
      hOdd ρ hρ hρ' (m := 0) v hv (by dsimp [v]; linarith) rfl ε (2 * ρ * ξ) hε (mul_pos hs hξ)
    filter_upwards [hZtop.eventually_ge_atTop Z₀] with t ht
    intro hrate
    let Z := exp (exp t)
    have hZ : 0 < Z := exp_pos _
    have hlogZ : 0 < log Z := log_pos (hZ₀.trans_le ht)
    obtain ⟨i, hi⟩ := hgrid Z ht (count_lt_rpow_of_parityRate_lt hrate)
    have hheight : v i / 2 + gridOddHeight ρ v i - 2 * ρ * ξ = 5 / 4 - 2 * ρ * ξ := by
      rw [Fin.eq_zero i]
      simp only [v, gridOddHeight, Fin.val_zero, ite_true]
      ring
    rw [hheight] at hi
    change Z ^ (5 / 4 - 2 * ρ * ξ) ≤ (partCount 1 (Z ^ (2 * ρ)) : ℝ) at hi
    rw [parityRate_shift 1 t hs, exponentAt, log_rpow hZ]
    apply (le_div_iff₀ (mul_pos hs hlogZ)).mpr
    calc
      _ = (5 / 4 - 2 * ρ * ξ) * log Z := by
        have hρne : ρ ≠ 0 := by linarith
        field_simp
        ring
      _ ≤ _ := (rpow_le_iff_le_log hZ ((rpow_pos_of_pos hZ _).trans_le hi)).mp hi

end PartitionParityEtaPowers.Exponents
