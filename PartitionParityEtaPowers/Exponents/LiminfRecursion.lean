/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic

/-!
# The fixed-point step of `prop:cover`

Both coverings of `prop:cover` end in a linear inequality relating a counting function at
`T` to its value at a contracted argument `T / k`.  The lemma here converts such a
recursion into an inequality for the lower mean `δ = liminf M T / T`, which `prop:cover`
then solves for `δ`.
-/

public section

open Filter Set
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

/-- Division by a constant larger than one is still cofinal. -/
private theorem tendsto_div_const_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun T : ℝ ↦ T / k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b * k, fun _ hT ↦ (le_div_iff₀ hk).mpr hT⟩

/-- The normalized quotients are eventually nonnegative and bounded by one, so the lower
mean is a genuine nonnegative real number. -/
theorem liminf_quotient_nonneg {M : ℝ → ℝ} (hM0 : ∀ᶠ T : ℝ in atTop, 0 ≤ M T)
    (hMT : ∀ᶠ T : ℝ in atTop, M T ≤ T) :
    0 ≤ liminf (fun T : ℝ ↦ M T / T) atTop := by
  have hlo : ∀ᶠ T : ℝ in atTop, 0 ≤ M T / T := by
    filter_upwards [hM0, eventually_gt_atTop (0 : ℝ)] with T h hT using div_nonneg h hT.le
  have hhi : ∀ᶠ T : ℝ in atTop, M T / T ≤ 1 := by
    filter_upwards [hMT, eventually_gt_atTop (0 : ℝ)] with T h hT using (div_le_one hT).mpr h
  exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hhi) hlo

/-- From a linear recursion with a contracted argument to the fixed-point inequality for the
lower mean.  Used three times in `prop:cover`. -/
@[blueprint "lem_liminf_recursion"]
theorem liminf_recursion {M : ℝ → ℝ} (hM0 : ∀ᶠ T : ℝ in atTop, 0 ≤ M T)
    (hMT : ∀ᶠ T : ℝ in atTop, M T ≤ T) (a b k C : ℝ) (hb : 0 ≤ b) (hk : 1 < k)
    (hrec : ∀ᶠ T : ℝ in atTop, a * T + b * M (T / k) - C ≤ M T) :
    a + b / k * liminf (fun T : ℝ ↦ M T / T) atTop ≤ liminf (fun T : ℝ ↦ M T / T) atTop := by
  set δ := liminf (fun T : ℝ ↦ M T / T) atTop with hδdef
  have hkpos : 0 < k := zero_lt_one.trans hk
  have hlo : ∀ᶠ T : ℝ in atTop, 0 ≤ M T / T := by
    filter_upwards [hM0, eventually_gt_atTop (0 : ℝ)] with T h hT using div_nonneg h hT.le
  have hhi : ∀ᶠ T : ℝ in atTop, M T / T ≤ 1 := by
    filter_upwards [hMT, eventually_gt_atTop (0 : ℝ)] with T h hT using (div_le_one hT).mpr h
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun T : ℝ ↦ M T / T) :=
    isCoboundedUnder_ge_of_eventually_le _ hhi
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun T : ℝ ↦ M T / T) :=
    isBoundedUnder_of_eventually_ge hlo
  -- It is enough to beat every real strictly below the target; interpose a midpoint so
  -- that the eventual bound, which loses `C / T`, still gives a strict inequality.
  refine le_of_forall_lt fun c₀ hc₀ ↦ ?_
  obtain ⟨c, hc₀c, hc⟩ := exists_between hc₀
  refine lt_of_lt_of_le hc₀c ?_
  -- Weaken `δ` by an `ε` small enough that the target still exceeds `c`.
  obtain ⟨ε, hε, hcε⟩ : ∃ ε : ℝ, 0 < ε ∧ c < a + b / k * (δ - ε) := by
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · refine ⟨1, one_pos, ?_⟩
      rw [← hb0] at hc ⊢
      simpa using hc
    · have hbk : 0 < b / k := div_pos hbpos hkpos
      refine ⟨(a + b / k * δ - c) / (2 * (b / k)),
        div_pos (by linarith) (by linarith), ?_⟩
      have hcancel : b / k * ((a + b / k * δ - c) / (2 * (b / k)))
          = (a + b / k * δ - c) / 2 := by
        field_simp
      rw [mul_sub, hcancel]
      linarith
  -- Beneath the lower mean the quotient is eventually large, also at `T / k`.
  have hbig : ∀ᶠ T : ℝ in atTop, δ - ε ≤ M T / T := by
    rcases lt_or_ge (δ - ε) δ with h | h
    · exact (eventually_lt_of_lt_liminf h hbdd).mono fun _ hx ↦ hx.le
    · exact hlo.mono fun _ hT ↦ le_trans (by linarith) hT
  have hbigk : ∀ᶠ T : ℝ in atTop, (δ - ε) * (T / k) ≤ M (T / k) := by
    filter_upwards [(tendsto_div_const_atTop hkpos).eventually hbig,
      eventually_gt_atTop (0 : ℝ)] with T hT hTpos
    exact (le_div_iff₀ (div_pos hTpos hkpos)).mp hT
  -- The fixed additive error is negligible on the scale of `T`.
  have hCtend : Tendsto (fun T : ℝ ↦ C / T) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_id
  have herr : ∀ᶠ T : ℝ in atTop, C / T < a + b / k * (δ - ε) - c :=
    hCtend.eventually_lt_const (by linarith)
  refine le_liminf_of_le hcobdd ?_
  filter_upwards [hrec, hbigk, herr, eventually_gt_atTop (0 : ℝ)] with T hT hTk hTe hTpos
  rw [le_div_iff₀ hTpos]
  have hstep : a * T + b * ((δ - ε) * (T / k)) - C ≤ M T := by
    have := mul_le_mul_of_nonneg_left hTk hb
    linarith
  have hbk : b * ((δ - ε) * (T / k)) = b / k * (δ - ε) * T := by
    field_simp
  have hCT : C < (a + b / k * (δ - ε) - c) * T := (div_lt_iff₀ hTpos).mp hTe
  rw [hbk] at hstep
  rw [show a * T + b / k * (δ - ε) * T = (a + b / k * (δ - ε)) * T from by ring] at hstep
  rw [show (a + b / k * (δ - ε) - c) * T = (a + b / k * (δ - ε)) * T - c * T from by ring] at hCT
  linarith

end PartitionParityEtaPowers.Exponents
