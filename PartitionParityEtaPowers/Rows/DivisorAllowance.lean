/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import PartitionParityEtaPowers.Inputs.Sieve

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform loss for bounded integer arguments -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

/-- Above `exp 1`, the derivative of `x / log x` is positive. Used in `prop:alternative`. -/
private theorem strictMonoOn_div_log :
    StrictMonoOn (fun x : ℝ ↦ x / Real.log x) (Set.Ioi (Real.exp 1)) := by
  have hpos {x : ℝ} (hx : x ∈ Set.Ioi (Real.exp 1)) : 0 < x :=
    (Real.exp_pos 1).trans hx
  have hlog {x : ℝ} (hx : x ∈ Set.Ioi (Real.exp 1)) : 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt (hpos hx)).2 hx
  have hderiv (x : ℝ) (hx : x ∈ Set.Ioi (Real.exp 1)) :
      HasDerivAt (fun t : ℝ ↦ t / Real.log t)
        ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) x :=
    (hasDerivAt_id x).fun_div (Real.hasDerivAt_log (hpos hx).ne')
      (zero_lt_one.trans (hlog hx)).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact (hderiv x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    rw [(hderiv x hx).deriv, one_mul, mul_inv_cancel₀ (hpos hx).ne']
    exact div_pos (sub_pos.mpr (hlog hx)) (pow_pos (zero_lt_one.trans (hlog hx)) 2)

/-- A fixed logarithmic factor times a divisor count at a polynomially bounded argument
fits in the allowance used in `prop:alternative`. -/
@[blueprint "lem_rows_divisor_allowance"]
theorem divisor_allowance (hdiv : Inputs.DivisorLogLogBound) {A c d : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hd : 0 < d) :
    ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀, ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, ∀ n : ℕ,
      1 ≤ n → (n : ℝ) ≤ Z ^ A →
        c * (1 + Real.log Z) ^ d * n.divisors.card ≤ Z ^ (C / Real.log (Real.log Z)) := by
  obtain ⟨K, hK, hwigert⟩ := hdiv
  let e := Real.exp 1
  let B := |Real.log c| + 2 * d + e
  have he : 0 < e := Real.exp_pos 1
  have hB : 0 < B := by dsimp [B]; positivity
  have he2 : 2 ≤ e := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have he3 : 3 ≤ Real.exp e := by linarith only [he2, Real.add_one_le_exp e]
  -- The polynomial in `log x` is negligible compared to `x = log Z`.
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).def (show 0 < 1 / B by positivity))
  let T := max R (max e (Real.exp (-2 * Real.log A)))
  have heT : e ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 0 < T := he.trans_le heT
  refine ⟨2 * K * A + 1, by positivity, fun C hC ↦ ⟨Real.exp T, ?_, ?_⟩⟩
  · simpa using Real.exp_lt_exp.mpr hT
  intro Z hZ n hn hnZ
  have hZpos : 0 < Z := (Real.exp_pos T).trans_le hZ
  let x := Real.log Z
  let y := Real.log x
  have hxT : T ≤ x := (Real.le_log_iff_exp_le hZpos).2 hZ
  have hxe : e ≤ x := heT.trans hxT
  have hx : 0 < x := he.trans_le hxe
  have hy1 : 1 ≤ y := (Real.le_log_iff_exp_le hx).2 hxe
  have hy : 0 < y := zero_lt_one.trans_le hy1
  have hys : -2 * Real.log A ≤ y := (Real.le_log_iff_exp_le hx).2
    ((le_max_right e _).trans ((le_max_right R _).trans hxT))
  have hAx : y / 2 ≤ Real.log (A * x) := by
    rw [Real.log_mul hA.ne' hx.ne']
    linarith only [hys]
  have hgrowth : y ^ 2 ≤ 1 / B * x := by
    have h := hR x ((le_max_left R _).trans hxT)
    change ‖y ^ (2 : ℕ)‖ ≤ 1 / B * ‖x‖ at h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y), abs_of_pos hx] using h
  have hBy : B * y ≤ x / y := by
    apply (le_div_iff₀ hy).2
    calc
      B * y * y = y ^ 2 * B := by ring
      _ ≤ (1 / B * x) * B := mul_le_mul_of_nonneg_right hgrowth hB.le
      _ = x := by field_simp
  have hlog1 : Real.log (1 + x) ≤ 2 * y := calc
    _ ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith only [he2, hxe])
    _ = Real.log 2 + y := Real.log_mul (by norm_num) hx.ne'
    _ ≤ _ := by
      have h : Real.log 2 ≤ y := Real.log_le_log (by norm_num) (he2.trans hxe)
      linarith only [h]
  have hfactor : Real.log c + d * Real.log (1 + x) + e ≤ x / y := calc
    _ ≤ |Real.log c| + d * (2 * y) + e :=
      add_le_add (add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left hlog1 hd.le)) le_rfl
    _ ≤ B * y := by
      dsimp only [B]
      nlinarith only [mul_nonneg (abs_nonneg (Real.log c)) (sub_nonneg.mpr hy1),
        mul_nonneg he.le (sub_nonneg.mpr hy1)]
    _ ≤ _ := hBy
  -- Apply Wigert on the increasing part of `x / log x`; below it use `τ(n) ≤ n`.
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hcard : (n.divisors.card : ℝ) ≤ Real.exp (e + (2 * K * A) * x / y) := by
    by_cases hlarge : Real.exp e < (n : ℝ)
    · have hn3 : 3 ≤ n := by exact_mod_cast (he3.trans hlarge.le)
      have hln : e < Real.log n := (Real.lt_log_iff_exp_lt hnpos).2 hlarge
      have hlnAx : Real.log n ≤ A * x := by
        have h := Real.log_le_log hnpos hnZ
        rwa [Real.log_rpow hZpos] at h
      have hmono : Real.log n / Real.log (Real.log n) ≤ A * x / Real.log (A * x) :=
        strictMonoOn_div_log.monotoneOn hln (hln.trans_le hlnAx) hlnAx
      apply (hwigert n hn3).trans (Real.exp_le_exp.mpr ?_)
      calc
        K * Real.log n / Real.log (Real.log n) ≤ K * (A * x / Real.log (A * x)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hmono hK.le
        _ ≤ K * (A * x / (y / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
            (by positivity) hAx) hK.le
        _ = (2 * K * A) * x / y := by field_simp
        _ ≤ e + (2 * K * A) * x / y := le_add_of_nonneg_left he.le
    · calc
        (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
        _ ≤ Real.exp e := le_of_not_gt hlarge
        _ ≤ _ := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  calc
    c * (1 + Real.log Z) ^ d * (n.divisors.card : ℝ) ≤
        c * (1 + x) ^ d * Real.exp (e + (2 * K * A) * x / y) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = Real.exp ((Real.log c + d * Real.log (1 + x) + e) + (2 * K * A) * x / y) := by
      have hcp : c * (1 + x) ^ d = Real.exp (Real.log c + d * Real.log (1 + x)) := by
        rw [Real.exp_add, Real.exp_log hc, Real.rpow_def_of_pos (show 0 < 1 + x by positivity),
          mul_comm d (Real.log (1 + x))]
      rw [hcp, ← Real.exp_add, ← add_assoc]
    _ ≤ Real.exp (x / y + (2 * K * A) * x / y) :=
      Real.exp_le_exp.mpr (add_le_add hfactor le_rfl)
    _ = Real.exp ((2 * K * A + 1) * x / y) := by congr 1; ring
    _ ≤ Real.exp (C * x / y) := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx.le) hy.le)
    _ = Z ^ (C / Real.log (Real.log Z)) := by
      rw [Real.rpow_def_of_pos hZpos]
      change Real.exp (C * x / y) = Real.exp (x * (C / y))
      congr 1
      ring

end PartitionParityEtaPowers.Rows
