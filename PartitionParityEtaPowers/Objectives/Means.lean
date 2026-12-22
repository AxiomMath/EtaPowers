/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import PartitionParityEtaPowers.Exponents.DistributionTests
import PartitionParityEtaPowers.Exponents.EvenReflection
import PartitionParityEtaPowers.Exponents.GridTailTests
import PartitionParityEtaPowers.Exponents.MeanConstants
import PartitionParityEtaPowers.Exponents.MinimumMeanGain
import PartitionParityEtaPowers.Exponents.MinimizerWindows
import PartitionParityEtaPowers.Exponents.OrdinaryComparison
import PartitionParityEtaPowers.Exponents.OrdinaryDomination
import PartitionParityEtaPowers.Exponents.SingleScaleRates
import PartitionParityEtaPowers.Exponents.TwoTailIntegral
import PartitionParityEtaPowers.Objectives.CrudeBound
import PartitionParityEtaPowers.Objectives.Dilation
import PartitionParityEtaPowers.Common.ComparisonBounds
import PartitionParityEtaPowers.Exponents.MeanCover
import PartitionParityEtaPowers.Exponents.MeanNumeric
import PartitionParityEtaPowers.Objectives.Domination
import PartitionParityEtaPowers.Objectives.Grid
import PartitionParityEtaPowers.Objectives.IntervalDensity
import PartitionParityEtaPowers.RowObjects

/-!
# Means

The statement of manuscript result `th:means`.
-/

public section

namespace PartitionParityEtaPowers

open Exponents MeasureTheory Real Set

private theorem minimumRate_measurable : Measurable minimumRate := by
  have h (j : ZMod 2) : Measurable (parityRate j) := by
    have hcount : Monotone (fun X : ℝ ↦ (partCount j X : ℝ)) :=
      fun _ _ hXY ↦ Nat.cast_le.mpr (partCount_monotone j hXY)
    change Measurable (fun t : ℝ ↦ log (partCount j (exp (exp t))) / log (exp (exp t)))
    simp only [log_exp]
    exact (measurable_log.comp (hcount.measurable.comp (measurable_exp.comp measurable_exp))).div
      measurable_exp
  exact (h 0).min (h 1)

/-- The smaller count is at most half the total, so its rate lies in `[0, 1]`.
Used in `th:means`. -/
private theorem abs_minimumRate_le_one (t : ℝ) : |minimumRate t| ≤ 1 := by
  let X := exp (exp t)
  have hX : 1 < X := one_lt_exp_iff.mpr (exp_pos t)
  have hX₀ : 0 ≤ X := zero_le_one.trans hX.le
  have hn (j : ZMod 2) : 0 ≤ parityRate j t := by
    change 0 ≤ log (partCount j X) / log X
    exact div_nonneg (log_natCast_nonneg _) (log_pos hX).le
  rw [abs_of_nonneg (show 0 ≤ minimumRate t from le_min (hn 0) (hn 1))]
  have hhalf : smallerCount X + smallerCount X ≤ ⌊X⌋₊ + 1 := by
    rw [← partCount_sum_floor hX₀]
    exact add_le_add (min_le_left _ _) (min_le_right _ _)
  have hhalf' : (smallerCount X : ℝ) + (smallerCount X : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by
    exact_mod_cast hhalf
  have hcount : (smallerCount X : ℝ) ≤ X := by
    linarith only [hhalf', Nat.floor_le hX₀, hX]
  have hupper (j : ZMod 2) (hj : (partCount j X : ℝ) ≤ X) : parityRate j t ≤ 1 := by
    change log (partCount j X) / log X ≤ 1
    by_cases hz : partCount j X = 0
    · simp [hz]
    · exact (div_le_one (log_pos hX)).mpr
        (log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) hj)
  by_cases h : partCount 0 X ≤ partCount 1 X
  · change (↑(min (partCount 0 X) (partCount 1 X)) : ℝ) ≤ X at hcount
    rw [min_eq_left h] at hcount
    exact (min_le_left _ _).trans (hupper 0 hcount)
  · change (↑(min (partCount 0 X) (partCount 1 X)) : ℝ) ≤ X at hcount
    rw [min_eq_right (le_of_not_ge h)] at hcount
    exact (min_le_right _ _).trans (hupper 1 hcount)

/-- The conclusions of `th:means` with the constants of the previous version of the
manuscript.  The revised §10.3 sharpens `0.79059` to `0.790739` and `2160583/2700000` to
`0.800657`, and adds the dichotomy at `0.8173`; see `lowerMean_parityRate_bounds`. -/
@[blueprint "thm_means_previous"]
theorem lowerMean_parityRate_boundsPrevious
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hSecondDerivativeExpSum : Inputs.SecondDerivativeExpSum)
    (hErdosTuranDiscrepancy : Inputs.ErdosTuranDiscrepancy)
    (hLinearUpperSieve : Inputs.MatomakiLinearUpperSieve)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    Real.log (Real.sqrt (5 / 8)) ≤ lowerMean (Real.log ∘ minimumRate) ∧
    0.79059 < lowerMean minimumRate ∧
    goldenExponent ≤ lowerMean (parityRate 0) ∧
    (upperExponent smallerCount ≤ 49 / 60 → 2160583 / 2700000 ≤ lowerMean minimumRate) := by
  have hcrude : CrudeCountBound ordinaryComparison.count :=
    (comparison_crudeCountBound hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov).2 ordinaryComparison
  obtain ⟨_, _, _, hcrudeTransfer, _, _⟩ := ordinaryDomination
  have hc := hcrudeTransfer hcrude
  have hd := smallerCount_dilationBoundsGeneral hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
    hPolyaVinogradov hDivisorLogLogBound
  obtain ⟨hEven, hOdd⟩ := scarceParity_grid_lower_bounds hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound hSecondDerivativeExpSum hErdosTuranDiscrepancy
    hLinearUpperSieve hHalfDimensionalLowerSieve
  obtain ⟨heven, hodd⟩ := singleScaleRates hEven hOdd
  obtain ⟨hlog, hmin⟩ := minimumMeanGain hc hd heven hodd
  refine ⟨hlog, minimumMeanGain_numeric.trans_le hmin, evenReflection hc heven, ?_⟩
  intro hL
  obtain ⟨T, ν, hν, hT, hT₁, hweak, _, hmean⟩ :=
    (distributionTests minimumRate minimumRate_measurable.aemeasurable
      ⟨1, fun t _ ↦ abs_minimumRate_le_one t⟩).1
  let : IsProbabilityMeasure ν := hν
  obtain ⟨hsupp, htails, h₁, h₂, h₃, h₄⟩ := gridTailTests hc hd hEven hOdd hL T ν hT hT₁ hweak
  have hanti : Antitone (fun z : ℝ ↦ ν.real (Ici z)) :=
    fun _ _ hz ↦ measureReal_mono (Ici_subset_Ici.mpr hz)
  have hint := antitone_tailIntegral_ge _ hanti h₁ h₂ h₃ h₄
  have hbound := twoTailIntegral ν (15 / 19) 0.7989 0.8065 (37 / 20)
    ⟨49 / 60, hsupp⟩ (by norm_num) (by norm_num) (by norm_num)
    (fun d hd ↦ (htails d hd).1) (fun d hd ↦ (htails d hd).2)
  rw [show 2 * ((37 / 20 : ℝ) - 1) / (2 * (37 / 20) - 1) = 17 / 27 by norm_num, hmean] at hbound
  calc
    _ = (0.7989 : ℝ) + (17 / 27) * 0.00209 := refinedMean_constant.symm
    _ ≤ _ := (add_le_add_right (mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 17 / 27))
      0.7989).trans hbound

/-- `th:means`: lower means of the logarithm, the minimum, and the even exponent, with the
additional conclusions when the upper exponent of the minimum is at most `49/60` and at
most `0.8173`.

The first conclusion and the mean `av(r_0) ≥ R` are unchanged from the previous version of
the manuscript, and come from `minimumMeanGain` and `evenReflection`.  The three constants
on the mean of the minimum are the revised ones.  Each comes from the rewritten §10.3: the
interval lemma supplies `MeanIntervalAt x (u_L x)` at every exponent between `3/4` and the
golden point, that gives the three tail inequalities `eq:tail1`-`eq:tail3`, and
`meanQuadratureBound` turns them into a lower bound for the mean by way of the exact
arithmetic of §10.5.  The support of the weak occupation limit is located by the lower
limiting exponent, which the crude count bound puts at `3/4` and the dilation bound raises
to `1/(4L-2)` under the hypothesis on the upper exponent. -/
@[blueprint "thm_means"]
theorem lowerMean_parityRate_bounds
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hSecondDerivativeExpSum : Inputs.SecondDerivativeExpSum)
    (hErdosTuranDiscrepancy : Inputs.ErdosTuranDiscrepancy)
    (hLinearUpperSieve : Inputs.MatomakiLinearUpperSieve)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    Real.log (Real.sqrt (5 / 8)) ≤ lowerMean (Real.log ∘ minimumRate) ∧
    0.790739 < lowerMean minimumRate ∧
    goldenExponent ≤ lowerMean (parityRate 0) ∧
    (upperExponent smallerCount ≤ 49 / 60 → 0.800657 < lowerMean minimumRate) ∧
    (upperExponent smallerCount ≤ 0.8173 → 4 / 5 < lowerMean minimumRate)  := by
  have hcrude : CrudeCountBound ordinaryComparison.count :=
    (comparison_crudeCountBound hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov).2 ordinaryComparison
  obtain ⟨_, _, hcmpLe, hcrudeTransfer, _, _⟩ := ordinaryDomination
  have hc := hcrudeTransfer hcrude
  have hd := smallerCount_dilationBoundsGeneral hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
    hPolyaVinogradov hDivisorLogLogBound
  obtain ⟨hEven, hOdd⟩ := scarceParity_grid_lower_bounds hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound hSecondDerivativeExpSum hErdosTuranDiscrepancy
    hLinearUpperSieve hHalfDimensionalLowerSieve
  obtain ⟨heven, hodd⟩ := singleScaleRates hEven hOdd
  obtain ⟨hlog, _⟩ := minimumMeanGain hc hd heven hodd
  -- the golden point
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5n : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hgolden : goldenExponent = (1 + Real.sqrt 5) / 4 := rfl
  have hgoldenHi : (0.809016 : ℝ) ≤ goldenExponent := by rw [hgolden]; nlinarith
  have hgoldenLo : goldenExponent < 1 := by rw [hgolden]; nlinarith
  -- `lem:interval` for the smaller count
  have hintBound : ∀ ρ : ℝ, 3 / 4 < ρ → ρ ≤ goldenExponent →
      ∃ C₃ > (0 : ℝ), IntervalCountBound ρ C₃ smallerCount := by
    obtain ⟨D, hD, hsqD, K, hK, hdomK⟩ := exists_restricted_oddCount_le.1 ordinaryComparison
    obtain ⟨hmono, _⟩ := comparisonCount_monotone_and_le.{0}.1 ordinaryComparison
    intro ρ h1 h2
    obtain ⟨C₃, hC₃, hb⟩ := exists_intervalCountBound_of_domination hLevelNineModularity
      hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo
      hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound
      hHalfDimensionalLowerSieve ordinaryComparison.count hmono
      ⟨D, hD, hsqD ordinaryComparison_squareClass, K, hK, hdomK⟩ ρ h1 h2
    exact ⟨C₃, hC₃, IntervalCountBound.mono hcmpLe (by linarith) hb⟩
  -- a weak occupation limit
  obtain ⟨T, ν, hν, hT, hT₁, hweak, hsupport, hmean⟩ :=
    (distributionTests minimumRate minimumRate_measurable.aemeasurable
      ⟨1, fun t _ ↦ abs_minimumRate_le_one t⟩).1
  let : IsProbabilityMeasure ν := hν
  obtain ⟨_, htest⟩ := (distributionTests minimumRate minimumRate_measurable.aemeasurable
    ⟨1, fun t _ ↦ abs_minimumRate_le_one t⟩).2 T ν hν hT hT₁ hweak
  have hLowerPos : 0 < lowerExponent smallerCount :=
    lt_of_lt_of_le (by norm_num) (le_lowerExponent_of_crude hc)
  -- the three tail inequalities, at the dilation `u_L`
  have key : ∀ p q : ℝ,
      (∀ x : ℝ, 3 / 4 < x → x < 1 → x ≤ goldenExponent → MeanIntervalAt x (meanDil p q x)) →
      (∀ x : ℝ, 3 / 4 < x → x < 1 → x ≤ goldenExponent →
          1 - ν.real (Ici x) ≤ ν.real (Ici (meanLine (meanShift q) (meanWeight p) x))) ∧
        (∀ x : ℝ, 3 / 4 < x → x < 1 → x ≤ goldenExponent → 0 < meanDil p q x →
          meanDil p q x < 2 * x → 0 ≤ 2 + 4 * x - 8 * x ^ 2 → 4 * x ^ 2 - 2 * x - 1 ≤ 0 →
          kappaTwo x (meanDil p q x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici x)) ∧
        (∀ x : ℝ, 3 / 4 < x → x < 1 → x ≤ goldenExponent →
          (1 - x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici (meanB₀ x))) := by
    intro p q hmi
    refine ⟨?_, ?_, ?_⟩
    · intro x h1 h2 h3
      have h := meanTail_one h1 h2 (hmi x h1 h2 h3) ν htest
      rw [show meanDil p q x = p - q * x from rfl,
        meanB₁_eq_half_add_gridHeight p q x (ne_of_gt (by linarith : (0 : ℝ) < x))] at h
      have heq : meanLine (meanShift q) (meanWeight p) x = meanB₁ p q x := rfl
      rw [heq]
      linarith
    · intro x h1 h2 h3 hu hu2 hA hR
      exact meanTail_two h1 h2 hA hR hu hu2 (hmi x h1 h2 h3) T ν hT hT₁ hweak
    · intro x h1 h2 h3
      exact meanTail_three h1 h2 (hmi x h1 h2 h3) T ν hT hT₁ hweak
  refine ⟨hlog, ?_, evenReflection hc heven, ?_, ?_⟩
  · -- `L = 1`
    have hmi : ∀ x : ℝ, 3 / 4 < x → x < 1 → x ≤ goldenExponent →
        MeanIntervalAt x (meanDil 3 2 x) := by
      intro x h1 h2 h3
      obtain ⟨C₃, hC₃, hint⟩ := hintBound x h1 h3
      exact meanIntervalAt_base hc hC₃ h1 h2 hint
    obtain ⟨k1, k2, k3⟩ := key 3 2 hmi
    have hcw : (0 : ℝ) < meanWeight 3 := by unfold meanWeight; norm_num
    have hbs : meanShift 2 ≤ (0 : ℝ) := by unfold meanShift; norm_num
    have hlo : (3 / 4 : ℝ) < meanRootPoint 3 2 := by
      have h : (0.79 : ℝ) ≤ meanRootPoint 3 2 :=
        le_meanRootPoint hcw hbs (a := 0.79)
          (by unfold meanRoot meanShift meanWeight; norm_num)
      linarith
    have hhi : meanRootPoint 3 2 ≤ 0.8 :=
      meanRootPoint_le hcw (by norm_num) hbs (a := 0.8)
        (by unfold meanRoot meanShift meanWeight; norm_num)
    rw [← hmean]
    refine meanBoundOne ν
      (occupation_support_Icc hsupport (le_lowerExponent_of_crude hc)
        upperExponent_smallerCount_le_one)
      (fun x hx ↦ k1 x hx.1 (by linarith [hx.2]) (by linarith [hx.2]))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine k2 x (by linarith [hx.1]) (by linarith [hx.2]) (le_trans hx.2 hgoldenHi)
        (by unfold meanDil; linarith [hx.2]) (by unfold meanDil; linarith [hx.1])
        (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2])
    · refine k3 x (lt_of_lt_of_le hlo hx.1) ?_ (by rw [hgolden]; exact hx.2)
      rw [hgolden] at hgoldenLo
      linarith [hx.2]
  · -- `Λ ≤ 49/60`
    intro hL
    have hmi : ∀ x : ℝ, 3 / 4 < x → x < 1 → x ≤ goldenExponent →
        MeanIntervalAt x (meanDil (15 / 2) (15 / 2) x) := by
      intro x h1 h2 h3
      obtain ⟨C₃, hC₃, hint⟩ := hintBound x h1 h3
      have h := meanIntervalAt_of_upperExponent_le hc hC₃ h1 h2 hint (by norm_num) hL
      have he : (1 - x) / (2 * ((49 : ℝ) / 60 - 3 / 4)) = meanDil (15 / 2) (15 / 2) x := by
        unfold meanDil
        rw [show (2 : ℝ) * ((49 : ℝ) / 60 - 3 / 4) = 2 / 15 by norm_num]
        field_simp
      rwa [he] at h
    obtain ⟨k1, k2, k3⟩ := key (15 / 2) (15 / 2) hmi
    have hcw : (0 : ℝ) < meanWeight (15 / 2) := by unfold meanWeight; norm_num
    have hbs : meanShift (15 / 2) ≤ (0 : ℝ) := by unfold meanShift; norm_num
    have hlo : (3 / 4 : ℝ) < meanRootPoint (15 / 2) (15 / 2) := by
      have h : (0.79 : ℝ) ≤ meanRootPoint (15 / 2) (15 / 2) :=
        le_meanRootPoint hcw hbs (a := 0.79)
          (by unfold meanRoot meanShift meanWeight; norm_num)
      linarith
    have hhi : meanRootPoint (15 / 2) (15 / 2) ≤ 0.8 :=
      meanRootPoint_le hcw (by norm_num) hbs (a := 0.8)
        (by unfold meanRoot meanShift meanWeight; norm_num)
    have hLower : (15 / 19 : ℝ) ≤ lowerExponent smallerCount := by
      have hm := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hLowerPos)).mp
        (show 1 / (4 * lowerExponent smallerCount) ≤ (49 / 60 : ℝ) - 1 / 2 by
          linarith only [hd.1, hL])
      linarith only [hm]
    rw [← hmean]
    refine meanBoundFiftyNine ν
      (occupation_support_Icc hsupport hLower upperExponent_smallerCount_le_one)
      (fun x hx ↦ k1 x (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.2]))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine k2 x (by linarith [hx.1]) (by linarith [hx.2]) (le_trans hx.2 hgoldenHi)
        (by unfold meanDil; linarith [hx.2]) (by unfold meanDil; linarith [hx.1])
        (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2])
    · refine k3 x (lt_of_lt_of_le hlo hx.1) ?_ (by rw [hgolden]; exact hx.2)
      rw [hgolden] at hgoldenLo
      linarith [hx.2]
  · -- `Λ ≤ 0.8173`
    intro hL
    have hmi : ∀ x : ℝ, 3 / 4 < x → x < 1 → x ≤ goldenExponent →
        MeanIntervalAt x (meanDil (5000 / 673) (5000 / 673) x) := by
      intro x h1 h2 h3
      obtain ⟨C₃, hC₃, hint⟩ := hintBound x h1 h3
      have h := meanIntervalAt_of_upperExponent_le hc hC₃ h1 h2 hint (by norm_num) hL
      have he : (1 - x) / (2 * ((0.8173 : ℝ) - 3 / 4)) = meanDil (5000 / 673) (5000 / 673) x := by
        unfold meanDil
        rw [show (2 : ℝ) * ((0.8173 : ℝ) - 3 / 4) = 673 / 5000 by norm_num]
        field_simp
      rwa [he] at h
    obtain ⟨k1, k2, k3⟩ := key (5000 / 673) (5000 / 673) hmi
    have hcw : (0 : ℝ) < meanWeight (5000 / 673) := by unfold meanWeight; norm_num
    have hbs : meanShift (5000 / 673) ≤ (0 : ℝ) := by unfold meanShift; norm_num
    have hlo : (3 / 4 : ℝ) < meanRootPoint (5000 / 673) (5000 / 673) := by
      have h : (0.79 : ℝ) ≤ meanRootPoint (5000 / 673) (5000 / 673) :=
        le_meanRootPoint hcw hbs (a := 0.79)
          (by unfold meanRoot meanShift meanWeight; norm_num)
      linarith
    have hhi : meanRootPoint (5000 / 673) (5000 / 673) ≤ 0.8 :=
      meanRootPoint_le hcw (by norm_num) hbs (a := 0.8)
        (by unfold meanRoot meanShift meanWeight; norm_num)
    have hLower : (2500 / 3173 : ℝ) ≤ lowerExponent smallerCount := by
      have hm := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hLowerPos)).mp
        (show 1 / (4 * lowerExponent smallerCount) ≤ (0.8173 : ℝ) - 1 / 2 by
          linarith only [hd.1, hL])
      linarith only [hm]
    rw [← hmean]
    refine meanBoundEightOne ν
      (occupation_support_Icc hsupport hLower upperExponent_smallerCount_le_one)
      (fun x hx ↦ k1 x (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.2]))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine k2 x (by linarith [hx.1]) (by linarith [hx.2]) (le_trans hx.2 hgoldenHi)
        (by unfold meanDil; linarith [hx.2]) (by unfold meanDil; linarith [hx.1])
        (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2])
    · refine k3 x (lt_of_lt_of_le hlo hx.1) ?_ (by rw [hgolden]; exact hx.2)
      rw [hgolden] at hgoldenLo
      linarith [hx.2]

end PartitionParityEtaPowers
