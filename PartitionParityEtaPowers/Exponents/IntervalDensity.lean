/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Exponents.ComparisonDilation
import PartitionParityEtaPowers.Exponents.CoverMass
import PartitionParityEtaPowers.Exponents.DensityConstants
import PartitionParityEtaPowers.Exponents.DoubleCover

/-!
# From an interval of dilations to a lower logarithmic density

The arithmetic behind `th:density`.  Two ingredients are separated here from the
measure-theoretic covering of `prop:cover`:

* the identification of the lower logarithmic density of a set of cutoffs with the lower
  density of its logarithmic image, which is what `prop:cover` bounds;
* the proportion `betaRho ρ`, which is exactly the worst case of the proportion
  `(w₁ - u) / (2ρ - u)` that `lem:interval` guarantees, and the continuity of `densityFn`
  that lets the loss `c / log log X` be removed from the exponent.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace PartitionParityEtaPowers

namespace Exponents

/-- A liminf along a pushed-forward filter is the liminf of the composite. -/
theorem liminf_map_eq {α β γ : Type*} [ConditionallyCompleteLattice α] (u : β → α)
    (m : γ → β) (l : Filter γ) : liminf u (Filter.map m l) = liminf (u ∘ m) l := by
  simp only [Filter.liminf, Filter.limsInf, Filter.eventually_map, Function.comp_def]

/-- The lower logarithmic density of a set of cutoffs is the lower density of its image
under `log`.  This is the form in which `prop:cover` supplies it. -/
theorem lowerLogDensity_eq_liminf (E : Set ℝ) (hE : MeasurableSet E) :
    lowerLogDensity E =
      liminf (fun T : ℝ ↦ volume.real (exp ⁻¹' E ∩ Icc (exp 1) T) / T) atTop := by
  set f : ℝ → ℝ := fun U ↦ volume.real (exp ⁻¹' E ∩ Icc (exp 1) U) / U with hf
  have heq : (fun T : ℝ ↦ (∫ x in E ∩ Icc (exp (exp 1)) T, x⁻¹) / log T)
      =ᶠ[atTop] fun T ↦ f (log T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [exp_log hT, hf] using
      congrArg (· / log T) (logMass_eq_length E hE (exp 1) (log T))
  rw [lowerLogDensity, Filter.liminf_congr heq]
  conv_lhs => rw [← Real.map_exp_atTop]
  rw [liminf_map_eq]
  simp only [Function.comp_def, Real.log_exp]

/-- At the golden exponent the quadratic `8ρ² - 20ρ + 11` is `9 - 4√5`, which is positive;
below it the quadratic is larger. -/
theorem betaRho_num_pos {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) :
    0 < 8 * ρ ^ 2 - 20 * ρ + 11 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h5lo : 2 < √5 := by nlinarith [sqrt_nonneg (5 : ℝ), h5]
  have h5hi : √5 < 2.24 := by nlinarith [sqrt_nonneg (5 : ℝ), h5]
  have hRv : goldenExponent = (1 + √5) / 4 := rfl
  rw [hRv] at hρ'
  nlinarith [hρ, hρ', h5lo, h5hi]

/-- `4ρ² - 2ρ - 1` vanishes at the golden exponent and is negative below it. -/
theorem quad_nonpos {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) :
    4 * ρ ^ 2 - 2 * ρ - 1 ≤ 0 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h5lo : 2 < √5 := by nlinarith [sqrt_nonneg (5 : ℝ), h5]
  have hRv : goldenExponent = (1 + √5) / 4 := rfl
  rw [hRv] at hρ'
  nlinarith [hρ, hρ', h5lo, h5]

/-- `betaRho` is positive on the range of `th:density`. -/
theorem betaRho_pos {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) : 0 < betaRho ρ := by
  unfold betaRho
  refine lt_min one_pos (div_pos (betaRho_num_pos hρ hρ') ?_)
  have h1 : 0 < 4 * ρ - 2 := by linarith
  have h2 : 0 < 4 * ρ - 3 := by linarith
  positivity

/-- `betaRho` is at most one. -/
theorem betaRho_le_one (ρ : ℝ) : betaRho ρ ≤ 1 := min_le_left _ _

/-- The proportion of `[u, 2ρ]` on which `lem:interval` guarantees the exponent `ρ` is at
least `betaRho ρ`.  Here `w₁ = g_ρ(u) / (ρ - 1/2)` is the largest dilation at which the
bound of `lem:interval` still reaches `ρ`, and the inequality is an equality exactly at
`u = 3 - 2ρ`, the left end of the range of `u`. -/
theorem betaRho_mul_le {ρ u : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent)
    (hu : 3 - 2 * ρ ≤ u) (hu' : u < 2 * ρ) :
    betaRho ρ * (2 * ρ - u) ≤ min (gridHeight ρ u / (ρ - 1 / 2)) (2 * ρ) - u := by
  have h1 : 0 < 4 * ρ - 2 := by linarith
  have h2 : 0 < 4 * ρ - 3 := by linarith
  have hq := quad_nonpos hρ hρ'
  have hgap : 0 < 2 * ρ - u := by linarith
  -- the second expression beats the proportion only when it is the smaller one
  rcases le_total (gridHeight ρ u / (ρ - 1 / 2)) (2 * ρ) with hmin | hmin
  · rw [min_eq_left hmin]
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hgap.le) ?_
    have hw : gridHeight ρ u / (ρ - 1 / 2) - u = (2 - 2 * ρ - u * (4 * ρ - 3)) / (4 * ρ - 2) := by
      have hne2 : (4 * ρ - 2) ≠ 0 := by linarith
      have hid : gridHeight ρ u / (ρ - 1 / 2) = (u + 2 - 2 * ρ) / (4 * ρ - 2) := by
        unfold gridHeight
        rw [div_div]
        congr 1
        ring
      rw [hid, div_sub' hne2]
      congr 1
      ring
    rw [hw, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h1]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (neg_nonneg.mpr hq)) h1.le,
      hu, hq, h1, h2]
  · rw [min_eq_right hmin]
    calc betaRho ρ * (2 * ρ - u) ≤ 1 * (2 * ρ - u) :=
          mul_le_mul_of_nonneg_right (betaRho_le_one ρ) hgap.le
      _ = 2 * ρ - u := one_mul _

/-- The first covering constant of `prop:cover` at `ψ = 3 - 2ρ`, `Ψ = 2ρ`, `β = βρ`. -/
noncomputable def coverFirst (ρ : ℝ) : ℝ := betaRho ρ / (1 + 2 * ρ * betaRho ρ)

/-- The `Ψβ ≤ 1` branch of `d₂` at these parameters. -/
noncomputable def coverSecondLow (ρ : ℝ) : ℝ :=
  ((3 - 2 * ρ) * betaRho ρ - 2 * ρ * betaRho ρ ^ 2) / (3 - 2 * ρ - 2 * ρ * betaRho ρ ^ 2)

/-- The `Ψβ ≥ 1` branch of `d₂` at these parameters. -/
noncomputable def coverSecondHigh (ρ : ℝ) : ℝ := (3 - 2 * ρ - 1) / ((3 - 2 * ρ) * (2 * ρ) - 1)

theorem densityFn_eq (ρ : ℝ) : densityFn ρ =
    max (coverFirst ρ)
      (if 2 * ρ * betaRho ρ ≤ 1 then coverSecondLow ρ else coverSecondHigh ρ) := rfl

theorem goldenExponent_lt_one : goldenExponent < 1 := by
  unfold goldenExponent
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sqrt_nonneg (5 : ℝ)]

/-- The denominator of the `Ψβ ≤ 1` branch is positive wherever that branch is used. -/
theorem coverSecondLow_den_pos {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent)
    (hβ : 2 * ρ * betaRho ρ ≤ 1) : 0 < 3 - 2 * ρ - 2 * ρ * betaRho ρ ^ 2 := by
  have hb0 : 0 < betaRho ρ := betaRho_pos hρ hρ'
  have hb1 : betaRho ρ ≤ 1 := betaRho_le_one ρ
  have hρ1 : ρ < 1 := hρ'.trans_lt goldenExponent_lt_one
  have hsplit : 2 * ρ * betaRho ρ ^ 2 = 2 * ρ * betaRho ρ * betaRho ρ := by ring
  nlinarith [hβ, hb0, hb1, hρ, hρ1, hsplit]

/-- The denominator of the `Ψβ ≥ 1` branch is positive on the whole range. -/
theorem coverSecondHigh_den_pos {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) :
    0 < (3 - 2 * ρ) * (2 * ρ) - 1 := by
  have hρ1 : ρ < 1 := hρ'.trans_lt goldenExponent_lt_one
  nlinarith [hρ, hρ1]

/-- At the crossing `2ρβ = 1` the two branches of `d₂` agree. -/
theorem coverSecond_eq_of_eq_one {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent)
    (hβ : 2 * ρ * betaRho ρ = 1) : coverSecondLow ρ = coverSecondHigh ρ := by
  have hden := coverSecondLow_den_pos hρ hρ' hβ.le
  have hden' := coverSecondHigh_den_pos hρ hρ'
  have hb0 : 0 < betaRho ρ := betaRho_pos hρ hρ'
  unfold coverSecondLow coverSecondHigh
  rw [div_eq_div_iff (ne_of_gt hden) (ne_of_gt hden')]
  have hsq : 2 * ρ * betaRho ρ ^ 2 = betaRho ρ := by
    have : 2 * ρ * betaRho ρ ^ 2 = 2 * ρ * betaRho ρ * betaRho ρ := by ring
    rw [this, hβ, one_mul]
  rw [hsq]
  have hΨ : 2 * ρ = 1 / betaRho ρ := by
    field_simp
    linarith [hβ]
  rw [hΨ]
  field_simp

theorem continuousAt_betaRho {ρ : ℝ} (hρ : 3 / 4 < ρ) : ContinuousAt betaRho ρ := by
  have h1 : (0 : ℝ) < 4 * ρ - 2 := by linarith
  have h2 : (0 : ℝ) < 4 * ρ - 3 := by linarith
  unfold betaRho
  have hq : ContinuousAt
      (fun r : ℝ ↦ (8 * r ^ 2 - 20 * r + 11) / ((4 * r - 2) * (4 * r - 3))) ρ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (ne_of_gt (mul_pos h1 h2))
  exact (continuousAt_const (x := ρ) (y := (1 : ℝ))).inf hq

theorem continuousAt_coverFirst {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) :
    ContinuousAt coverFirst ρ := by
  have hb := continuousAt_betaRho hρ
  have hb0 : 0 < betaRho ρ := betaRho_pos hρ hρ'
  unfold coverFirst
  refine ContinuousAt.div hb ?_ ?_
  · exact continuousAt_const.add (((continuousAt_const.mul continuousAt_id).mul hb))
  · have : 0 < 1 + 2 * ρ * betaRho ρ := by nlinarith [hρ, hb0]
    exact ne_of_gt this

theorem continuousAt_coverSecondLow {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent)
    (hβ : 2 * ρ * betaRho ρ ≤ 1) : ContinuousAt coverSecondLow ρ := by
  have hb := continuousAt_betaRho hρ
  unfold coverSecondLow
  refine ContinuousAt.div ?_ ?_ (ne_of_gt (coverSecondLow_den_pos hρ hρ' hβ))
  · exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul hb).sub
      ((continuousAt_const.mul continuousAt_id).mul (hb.pow 2))
  · exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub
      ((continuousAt_const.mul continuousAt_id).mul (hb.pow 2))

theorem continuousAt_coverSecondHigh {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) :
    ContinuousAt coverSecondHigh ρ := by
  unfold coverSecondHigh
  refine ContinuousAt.div (by fun_prop) (by fun_prop)
    (ne_of_gt (coverSecondHigh_den_pos hρ hρ'))

/-- `densityFn` is continuous on the range of `th:density`.  This is what lets the loss
`c / log log X` be taken out of the exponent at the end of the proof. -/
theorem continuousAt_densityFn {ρ : ℝ} (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) :
    ContinuousAt densityFn ρ := by
  have hbc := continuousAt_betaRho hρ
  have hprod : ContinuousAt (fun r : ℝ ↦ 2 * r * betaRho r) ρ :=
    (continuousAt_const.mul continuousAt_id).mul hbc
  have hsnd : ContinuousAt
      (fun r : ℝ ↦ if 2 * r * betaRho r ≤ 1 then coverSecondLow r else coverSecondHigh r) ρ := by
    rcases lt_trichotomy (2 * ρ * betaRho ρ) 1 with hlt | heq | hgt
    · have hev : ∀ᶠ r in nhds ρ, 2 * r * betaRho r ≤ 1 := by
        filter_upwards [hprod.eventually_lt_const hlt] with r hr using hr.le
      refine (continuousAt_coverSecondLow hρ hρ' hlt.le).congr ?_
      filter_upwards [hev] with r hr
      simp only [if_pos hr]
    · -- the two branches agree at the crossing point
      have hA := continuousAt_coverSecondLow hρ hρ' heq.le
      have hB := continuousAt_coverSecondHigh hρ hρ'
      have hval := coverSecond_eq_of_eq_one hρ hρ' heq
      have hgoal : (if 2 * ρ * betaRho ρ ≤ 1 then coverSecondLow ρ else coverSecondHigh ρ)
          = coverSecondLow ρ := if_pos heq.le
      rw [ContinuousAt, hgoal]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun r ↦ min (coverSecondLow r) (coverSecondHigh r))
        (h := fun r ↦ max (coverSecondLow r) (coverSecondHigh r)) ?_ ?_ ?_ ?_
      · have hmin : Tendsto (fun r ↦ min (coverSecondLow r) (coverSecondHigh r)) (nhds ρ)
            (nhds (min (coverSecondLow ρ) (coverSecondHigh ρ))) := hA.inf hB
        simpa only [min_eq_left hval.le] using hmin
      · have hmax : Tendsto (fun r ↦ max (coverSecondLow r) (coverSecondHigh r)) (nhds ρ)
            (nhds (max (coverSecondLow ρ) (coverSecondHigh ρ))) := hA.sup hB
        simpa only [max_eq_left hval.ge] using hmax
      · intro r
        by_cases hr : 2 * r * betaRho r ≤ 1
        · simp only [if_pos hr]; exact min_le_left _ _
        · simp only [if_neg hr]; exact min_le_right _ _
      · intro r
        by_cases hr : 2 * r * betaRho r ≤ 1
        · simp only [if_pos hr]; exact le_max_left _ _
        · simp only [if_neg hr]; exact le_max_right _ _
    · have hev : ∀ᶠ r in nhds ρ, ¬(2 * r * betaRho r ≤ 1) := by
        filter_upwards [hprod.eventually_const_lt hgt] with r hr using not_le.mpr hr
      refine (continuousAt_coverSecondHigh hρ hρ').congr ?_
      filter_upwards [hev] with r hr
      simp only [if_neg hr]
  have hd : densityFn = fun r : ℝ ↦ max (coverFirst r)
      (if 2 * r * betaRho r ≤ 1 then coverSecondLow r else coverSecondHigh r) :=
    funext densityFn_eq
  rw [hd]
  exact (continuousAt_coverFirst hρ hρ').sup hsnd

/-- The cutoffs at which `H` reaches the exponent `ρ`, with the log-log loss of `C`. -/
def largeSet (ρ C : ℝ) (H : ℝ → ℕ) : Set ℝ :=
  {X | Real.exp (Real.exp 1) ≤ X ∧ X ^ (ρ - C / Real.log (Real.log X)) ≤ (H X : ℝ)}

theorem measurableSet_largeSet (ρ C : ℝ) {H : ℝ → ℕ} (hmono : Monotone H) :
    MeasurableSet (largeSet ρ C H) := by
  have hcount : Monotone (fun X ↦ (H X : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr (hmono h)
  have hth : Measurable (fun X : ℝ ↦ X ^ (ρ - C / Real.log (Real.log X))) :=
    measurable_id.pow (measurable_const.sub
      (measurable_const.div (measurable_log.comp measurable_log)))
  exact measurableSet_Ici.inter (measurableSet_le hth hcount.measurable)

set_option maxHeartbeats 1600000 in
/-- `th:density`, in the form the covering of `prop:cover` delivers it.  The interval bound
of `lem:interval` is used at the exponent `ρ`, while the set whose density is bounded is the
set of cutoffs reaching the possibly smaller exponent `τ`, with the loss `C / log log X`.
Two cases matter: `τ = ρ` with `C ≥ 20 C₃`, which is the density assertion of (1.3), and
`τ < ρ` with `C = 0`, which is `th:density` itself.  The hypothesis `hgap` is what both have
in common: at large cutoffs the slack `(ρ - τ) log s + C` covers the loss `20 C₃` of
`lem:interval`, and `8 C₃` fits inside `(ρ - τ) log s + C log s / (log 2 + log s)`.

The window of `prop:cover` is the interval of dilations of `lem:interval`, cut off at the
largest dilation `w₁` whose guaranteed exponent still reaches `ρ`; the proportion it fills
is at least `betaRho ρ` by `betaRho_mul_le`. -/
theorem densityFn_le_lowerLogDensity {ρ τ C₃ C : ℝ} {H : ℝ → ℕ} (hmono : Monotone H)
    (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) (hC₃ : 0 < C₃) (hC : 0 ≤ C) (hτ : τ ≤ ρ)
    (hgap : ∀ᶠ s : ℝ in atTop,
      20 * C₃ ≤ (ρ - τ) * Real.log s + C ∧
      8 * C₃ * (Real.log 2 + Real.log s) ≤
        (ρ - τ) * Real.log s * (Real.log 2 + Real.log s) + C * Real.log s)
    (hint : IntervalCountBound ρ C₃ H) :
    densityFn ρ ≤ lowerLogDensity (largeSet τ C H) := by
  classical
  obtain ⟨Z₀, hZ₀, hmain⟩ := hint
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hgap
  have hρ1 : ρ < 1 := hρ'.trans_lt goldenExponent_lt_one
  have hE : MeasurableSet (largeSet τ C H) := measurableSet_largeSet τ C hmono
  have hG : MeasurableSet (Real.exp ⁻¹' largeSet τ C H) := hE.preimage measurable_exp
  have hdfn : densityFn ρ = max (betaRho ρ / (1 + 2 * ρ * betaRho ρ))
      (coverD2 (3 - 2 * ρ) (2 * ρ) (betaRho ρ)) := rfl
  rw [lowerLogDensity_eq_liminf _ hE, hdfn]
  set L₀ := max (Real.exp 1) (max (Real.log Z₀) (max (Real.exp (32 * C₃)) L₁)) with hL₀
  have hwin : ∀ s ≥ L₀, s ∉ Real.exp ⁻¹' largeSet τ C H →
      ∃ u ∈ Icc (3 - 2 * ρ) (2 * ρ),
        (u = 2 * ρ ∧ 2 * ρ * s ∈ Real.exp ⁻¹' largeSet τ C H) ∨
        (u < 2 * ρ ∧ betaRho ρ * (2 * ρ - u) * s ≤
          volume.real (Real.exp ⁻¹' largeSet τ C H ∩ Icc (u * s) (2 * ρ * s))) := by
    intro s hs hbad
    have hs1 : Real.exp 1 ≤ s := le_trans (le_max_left _ _) hs
    have hrest := le_trans (le_max_right (Real.exp 1) _) hs
    simp only [max_le_iff] at hrest
    obtain ⟨hsZ₀, hs32, hsL₁⟩ := hrest
    obtain ⟨hA, hB⟩ := hL₁ s hsL₁
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hs2 : (2 : ℝ) ≤ s := h2e.trans hs1
    have hspos : (0 : ℝ) < s := by linarith
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogs : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs2
    have hlogspos : (0 : ℝ) < Real.log s := lt_of_lt_of_le hlog2pos hlogs
    have hden : (0 : ℝ) < Real.log 2 + Real.log s := by linarith
    have hZpos : (0 : ℝ) < Real.exp s := Real.exp_pos s
    have hZ1 : (1 : ℝ) ≤ Real.exp s := Real.one_le_exp hspos.le
    have hlogZ : Real.log (Real.exp s) = s := Real.log_exp s
    have hZZ₀ : Z₀ ≤ Real.exp s := by
      calc Z₀ = Real.exp (Real.log Z₀) := (Real.exp_log (by linarith : (0 : ℝ) < Z₀)).symm
        _ ≤ Real.exp s := Real.exp_le_exp.mpr hsZ₀
    have hlogs32 : 32 * C₃ ≤ Real.log s := (Real.le_log_iff_exp_le hspos).mpr hs32
    have hηpos : 0 < C₃ / Real.log s := div_pos hC₃ hlogspos
    have hηsmall : 8 * (C₃ / Real.log s) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hlogspos]
      linarith
    -- the count is small at `Z`, so `lem:interval` applies
    have hsmall : (H (Real.exp s) : ℝ)
        < Real.exp s ^ (ρ - 20 * (C₃ / Real.log (Real.log (Real.exp s)))) := by
      have hb : (H (Real.exp s) : ℝ) < Real.exp s ^ (τ - C / Real.log s) := by
        by_contra hcon
        push Not at hcon
        refine hbad ⟨Real.exp_le_exp.mpr hs1, ?_⟩
        simpa only [hlogZ] using hcon
      refine lt_of_lt_of_le hb (Real.rpow_le_rpow_of_exponent_le hZ1 ?_)
      have hstep : 20 * C₃ / Real.log s - C / Real.log s ≤ ρ - τ := by
        rw [div_sub_div_same, div_le_iff₀ hlogspos]
        linarith
      rw [hlogZ, show 20 * (C₃ / Real.log s) = 20 * C₃ / Real.log s by ring]
      linarith
    obtain ⟨u₀, hu₀mem, hu₀⟩ := hmain (Real.exp s) hZZ₀ hsmall
    obtain ⟨hu₀lo, hu₀hi⟩ := hu₀mem
    have hu₀1 : (1 : ℝ) < u₀ := by linarith
    have hgpos : 0 < gridHeight ρ u₀ := by
      unfold gridHeight
      linarith
    -- each dilation up to `w₁` is a good cutoff
    have hgood : ∀ w : ℝ, u₀ ≤ w → w ≤ 2 * ρ →
        w ≤ gridHeight ρ u₀ / (ρ - 1 / 2) → w * s ∈ Real.exp ⁻¹' largeSet τ C H := by
      intro w hw hw2 hw1
      have hw1' : (1 : ℝ) < w := lt_of_lt_of_le hu₀1 hw
      have hwpos : (0 : ℝ) < w := by linarith
      have hws : (0 : ℝ) < w * s := by positivity
      have hlogws : Real.log (w * s) ≤ Real.log 2 + Real.log s := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log hws (by nlinarith)
      have hlogwspos : (0 : ℝ) < Real.log (w * s) := by
        refine Real.log_pos ?_
        nlinarith
      have hrho : ρ * w ≤ w / 2 + gridHeight ρ u₀ := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < ρ - 1 / 2)] at hw1
        linarith
      -- the loss of `lem:interval` fits inside the slack
      have hfirst : 8 * C₃ / Real.log s ≤ ρ - τ + C / (Real.log 2 + Real.log s) := by
        rw [div_le_iff₀ hlogspos]
        have hexp : (ρ - τ + C / (Real.log 2 + Real.log s)) * Real.log s
            = ((ρ - τ) * Real.log s * (Real.log 2 + Real.log s) + C * Real.log s)
              / (Real.log 2 + Real.log s) := by
          field_simp
        rw [hexp, le_div_iff₀ hden]
        linarith
      have hsecond : ρ - τ + C / (Real.log 2 + Real.log s)
          ≤ (ρ - τ) * w + C * w / Real.log (w * s) := by
        have h1 : ρ - τ ≤ (ρ - τ) * w := by nlinarith
        have h2 : C / (Real.log 2 + Real.log s) ≤ C * w / Real.log (w * s) := by
          have hstep : C / (Real.log 2 + Real.log s) ≤ C / Real.log (w * s) :=
            div_le_div_of_nonneg_left hC hlogwspos hlogws
          have hnum : C ≤ C * w := by nlinarith
          have hstep2 : C / Real.log (w * s) ≤ C * w / Real.log (w * s) := by gcongr
          linarith
        linarith
      have hloss : 8 * (C₃ / Real.log s) ≤ (ρ - τ) * w + C * w / Real.log (w * s) := by
        rw [show 8 * (C₃ / Real.log s) = 8 * C₃ / Real.log s by ring]
        linarith
      have hid : (ρ - τ) * w = ρ * w - τ * w := by ring
      have hkey : w * s * (τ - C / Real.log (w * s))
          ≤ (w / 2 + gridHeight ρ u₀ - 8 * (C₃ / Real.log s)) * s := by
        have hexp : τ * w - C * w / Real.log (w * s)
            ≤ w / 2 + gridHeight ρ u₀ - 8 * (C₃ / Real.log s) := by linarith
        calc w * s * (τ - C / Real.log (w * s))
            = (τ * w - C * w / Real.log (w * s)) * s := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hexp hspos.le
      -- the bound of `lem:interval` at this dilation
      have hbound := hu₀ w ⟨hw, hw2⟩
      rw [hlogZ] at hbound
      have hpowZ : (Real.exp s) ^ w = Real.exp (w * s) := by
        rw [Real.rpow_def_of_pos hZpos, hlogZ, mul_comm]
      rw [hpowZ] at hbound
      have hposH : (0 : ℝ) < (H (Real.exp (w * s)) : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hzero : (H (Real.exp (w * s)) : ℝ) = 0 := le_antisymm hcon (Nat.cast_nonneg _)
        rw [hzero, Real.log_zero] at hbound
        nlinarith [hηsmall, hgpos, hw1', hspos]
      have hws1 : Real.exp 1 ≤ w * s := by
        calc Real.exp 1 ≤ s := hs1
          _ = 1 * s := (one_mul s).symm
          _ ≤ w * s := mul_le_mul_of_nonneg_right hw1'.le hspos.le
      refine ⟨Real.exp_le_exp.mpr hws1, ?_⟩
      rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      refine le_trans (Real.exp_le_exp.mpr (hkey.trans hbound)) ?_
      rw [Real.exp_log hposH]
    -- assemble the window
    rcases eq_or_lt_of_le hu₀hi with heq | hlt
    · refine ⟨2 * ρ, ⟨by linarith, le_rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
      refine hgood (2 * ρ) hu₀hi le_rfl ?_
      rw [heq, le_div_iff₀ (by linarith : (0 : ℝ) < ρ - 1 / 2)]
      have hq := quad_nonpos hρ hρ'
      unfold gridHeight
      nlinarith [hq]
    · refine ⟨u₀, ⟨hu₀lo, hu₀hi⟩, Or.inr ⟨hlt, ?_⟩⟩
      set m := min (gridHeight ρ u₀ / (ρ - 1 / 2)) (2 * ρ) with hm
      have hprop := betaRho_mul_le hρ hρ' hu₀lo hlt
      have hmu : u₀ ≤ m := by
        have hb := betaRho_pos hρ hρ'
        have hpos : 0 < betaRho ρ * (2 * ρ - u₀) := mul_pos hb (by linarith)
        linarith
      have hm2 : m ≤ 2 * ρ := min_le_right _ _
      have hsub : Icc (u₀ * s) (m * s) ⊆
          Real.exp ⁻¹' largeSet τ C H ∩ Icc (u₀ * s) (2 * ρ * s) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        have hw : u₀ ≤ x / s := (le_div_iff₀ hspos).mpr hx1
        have hw' : x / s ≤ m := (div_le_iff₀ hspos).mpr hx2
        have hxs : x = x / s * s := by field_simp
        refine ⟨?_, hx1, le_trans hx2 (mul_le_mul_of_nonneg_right hm2 hspos.le)⟩
        rw [hxs]
        exact hgood (x / s) hw (hw'.trans hm2) (hw'.trans (min_le_left _ _))
      calc betaRho ρ * (2 * ρ - u₀) * s ≤ (m - u₀) * s :=
            mul_le_mul_of_nonneg_right hprop hspos.le
        _ = volume.real (Icc (u₀ * s) (m * s)) := by
            rw [volume_real_Icc_of_le (mul_le_mul_of_nonneg_right hmu hspos.le)]
            ring
        _ ≤ _ := measureReal_mono hsub
            (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  have hcov := cover_density hG.nullMeasurableSet (psi := 3 - 2 * ρ) (Psi := 2 * ρ)
    (beta := betaRho ρ) (by linarith) (by linarith) (betaRho_pos hρ hρ') (betaRho_le_one ρ)
    (le_max_left _ _) hwin
  simpa only [coverMass_def] using hcov

theorem three_quarters_lt_goldenExponent : 3 / 4 < goldenExponent := by
  unfold goldenExponent
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sqrt_nonneg (5 : ℝ)]

theorem goldenExponent_lt_five_sixths : goldenExponent < 5 / 6 := by
  unfold goldenExponent
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sqrt_nonneg (5 : ℝ)]

/-- The density assertion of the revised (1.3): the exponent is the golden one itself and
the loss `C / log log X` absorbs the loss of `lem:interval`. -/
theorem densityFn_le_lowerLogDensity_loss {ρ C₃ C : ℝ} {H : ℝ → ℕ} (hmono : Monotone H)
    (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) (hC₃ : 0 < C₃) (hC : 20 * C₃ ≤ C)
    (hint : IntervalCountBound ρ C₃ H) :
    densityFn ρ ≤ lowerLogDensity (largeSet ρ C H) := by
  refine densityFn_le_lowerLogDensity hmono hρ hρ' hC₃ (by linarith) le_rfl ?_ hint
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2)] with s hs
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : (0 : ℝ) ≤ Real.log s := by linarith
  refine ⟨by simp only [sub_self, zero_mul, zero_add]; linarith, ?_⟩
  have h1 : 8 * C₃ * Real.log 2 ≤ 8 * C₃ * Real.log s :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : 20 * C₃ * Real.log s ≤ C * Real.log s := mul_le_mul_of_nonneg_right hC hlogs
  nlinarith [h1, h2, hC₃, hlogs]

/-- `th:density` for one exponent: the interval bound at a strictly larger exponent. -/
theorem densityFn_le_lowerLogDensity_strict {ρ τ C₃ : ℝ} {H : ℝ → ℕ} (hmono : Monotone H)
    (hρ : 3 / 4 < ρ) (hρ' : ρ ≤ goldenExponent) (hC₃ : 0 < C₃) (hτ : τ < ρ)
    (hint : IntervalCountBound ρ C₃ H) :
    densityFn ρ ≤ lowerLogDensity (largeSet τ 0 H) := by
  refine densityFn_le_lowerLogDensity hmono hρ hρ' hC₃ le_rfl hτ.le ?_ hint
  have hgt : (0 : ℝ) < ρ - τ := by linarith
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (20 * C₃ / (ρ - τ)),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2)] with s hs h2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < Real.log 2 + Real.log s := by linarith
  have h20 : 20 * C₃ ≤ (ρ - τ) * Real.log s := by
    rw [← div_le_iff₀' hgt]
    exact hs
  refine ⟨by linarith, ?_⟩
  have hstep : 8 * C₃ * (Real.log 2 + Real.log s)
      ≤ (ρ - τ) * Real.log s * (Real.log 2 + Real.log s) :=
    mul_le_mul_of_nonneg_right (by linarith) hden.le
  linarith

/-- `th:density`: if `lem:interval` holds at every exponent up to the golden one, the
cutoffs reaching a fixed exponent below it have lower logarithmic density `d(ρ)`. -/
theorem densityBounds_of_interval {H : ℝ → ℕ} (hmono : Monotone H)
    (hint : ∀ ρ : ℝ, 3 / 4 < ρ → ρ ≤ goldenExponent →
      ∃ C₃ > (0 : ℝ), IntervalCountBound ρ C₃ H) :
    DensityBounds H := by
  intro τ hτ hτ'
  have hset : {X : ℝ | Real.exp (Real.exp 1) ≤ X ∧ X ^ τ ≤ (H X : ℝ)} = largeSet τ 0 H := by
    unfold largeSet
    simp only [zero_div, sub_zero]
  rw [hset]
  have hall : ∀ ρ ∈ Ioc τ goldenExponent,
      densityFn ρ ≤ lowerLogDensity (largeSet τ 0 H) := by
    rintro ρ ⟨hlo, hhi⟩
    obtain ⟨C₃, hC₃, hb⟩ := hint ρ (hτ.trans hlo) hhi
    exact densityFn_le_lowerLogDensity_strict hmono (hτ.trans hlo) hhi hC₃ hlo hb
  refine le_of_tendsto
    ((continuousAt_densityFn hτ hτ'.le).continuousWithinAt (s := Ioi τ)) ?_
  filter_upwards [Ioc_mem_nhdsGT hτ'] with ρ hρ
  exact hall ρ hρ

/-- The density assertion of the revised (1.3). -/
theorem densityBound_le_lowerLogDensity {C₃ C : ℝ} {H : ℝ → ℕ} (hmono : Monotone H)
    (hC₃ : 0 < C₃) (hC : 20 * C₃ ≤ C)
    (hint : IntervalCountBound goldenExponent C₃ H) :
    densityBound ≤ lowerLogDensity
      {X | Real.exp (Real.exp 1) ≤ X ∧ goldenThreshold C X ≤ (H X : ℝ)} := by
  have hset : {X : ℝ | Real.exp (Real.exp 1) ≤ X ∧ goldenThreshold C X ≤ (H X : ℝ)}
      = largeSet goldenExponent C H := rfl
  have hval : densityBound = densityFn goldenExponent := by
    rw [densityFn_goldenExponent]
    rfl
  rw [hset, hval]
  exact densityFn_le_lowerLogDensity_loss hmono three_quarters_lt_goldenExponent le_rfl hC₃ hC hint

/-- Raising the loss constant only weakens the threshold. -/
theorem goldenThreshold_mono {c c' X : ℝ} (hc : c ≤ c') (hX : Real.exp (Real.exp 1) ≤ X) :
    goldenThreshold c' X ≤ goldenThreshold c X := by
  have hX1 : (1 : ℝ) ≤ X := le_trans (Real.one_le_exp (Real.exp_pos 1).le) hX
  have hlogX : Real.exp 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hX
  have hll : (1 : ℝ) ≤ Real.log (Real.log X) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hlogX)]
    exact hlogX
  unfold goldenThreshold
  refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
  have hdiv : c / Real.log (Real.log X) ≤ c' / Real.log (Real.log X) := by
    gcongr
  linarith

/-- The three conclusions of the revised (1.3) and of `th:density`, for a count that
satisfies both `prop:alternative` and `lem:interval`. -/
theorem dilationBounds_of_interval (H : ℝ → ℕ) (hmono : Monotone H)
    (hle : ∀ X ≥ (1 : ℝ), (H X : ℝ) ≤ X) (hcrude : CrudeCountBound H)
    (halt : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 → AlternativeCountBound ρ H)
    (hint : ∀ ρ : ℝ, 3 / 4 < ρ → ρ ≤ goldenExponent →
      ∃ C₃ > (0 : ℝ), IntervalCountBound ρ C₃ H) :
    DilationBounds H ∧ DensityBounds H := by
  obtain ⟨hlim, c₀, hc₀, hiv, -⟩ := dilationBounds_of_alternative H hmono hle hcrude halt
  obtain ⟨C₃, hC₃, hintR⟩ := hint goldenExponent three_quarters_lt_goldenExponent le_rfl
  obtain ⟨Z₀, hZ₀⟩ := hiv
  refine ⟨⟨hlim, max c₀ (20 * C₃), lt_of_lt_of_le hc₀ (le_max_left _ _), ?_, ?_⟩,
    densityBounds_of_interval hmono hint⟩
  · refine ⟨max Z₀ (Real.exp (Real.exp 1)), fun Z hZ ↦ ?_⟩
    obtain ⟨X, hXmem, hX⟩ := hZ₀ Z (le_trans (le_max_left _ _) hZ)
    refine ⟨X, hXmem, le_trans ?_ hX⟩
    exact goldenThreshold_mono (le_max_left _ _)
      (le_trans (le_trans (le_max_right _ _) hZ) hXmem.1)
  · exact densityBound_le_lowerLogDensity hmono hC₃ (le_max_right _ _) hintR

end Exponents

end PartitionParityEtaPowers
