/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.PatternCounts
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Objectives.Comparison
import PartitionParityEtaPowers.Uniform.PatternDensity
import PartitionParityEtaPowers.Uniform.PatternFamily

import PartitionParityEtaPowers.Objectives.IntervalDensity

/-!
# Patterns

The statement of manuscript result `cor:patterns`.
-/

public section

namespace PartitionParityEtaPowers

/-- `cor:patterns`: affinely independent frequent vectors, both uniformly and on the
set of cutoffs with the prescribed lower logarithmic density. -/
@[blueprint "thm_patterns"]
theorem hasFrequentPatterns_uniform_and_density
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32)
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve)
    {d : ℕ} (g : ℕ) (hg : g.Coprime 6) (m : Fin d → ℕ)
    (hm : Function.Injective m) (hmg : ∀ i, 0 < m i ∧ m i ≡ g [MOD 24]) :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ X₀ : ℝ, ∀ X ≥ X₀, HasFrequentPatterns g m X (c₀ * uniformScale X)) ∧
    (∃ c : ℝ, 0 < c ∧ generalDensityBound ≤ lowerLogDensity
      {X | Real.exp (Real.exp 1) ≤ X ∧ HasFrequentPatterns g m X (goldenThreshold c X)}) ∧
    ((∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m i * a ^ 2 = m j * b ^ 2) →
      ∃ c : ℝ, 0 < c ∧ densityBound ≤ lowerLogDensity
        {X | Real.exp (Real.exp 1) ≤ X ∧ HasFrequentPatterns g m X (goldenThreshold c X)}) := by
  -- The square-class clause: the family of `cor:patterns` is one square class, so the
  -- revised constant of `th:comparison` applies to it.
  have hsqclause : (∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m i * a ^ 2 = m j * b ^ 2) →
      ∃ c : ℝ, 0 < c ∧ densityBound ≤ lowerLogDensity
        {X | Real.exp (Real.exp 1) ≤ X ∧ HasFrequentPatterns g m X (goldenThreshold c X)} := by
    intro hsq
    obtain ⟨n, Cs, hsqCs, hCs⟩ := exists_familyCount_frequentPatterns g hg m hm hmg
    obtain ⟨c, hc, -, hdens⟩ := ((comparison_dilationBoundsAndDensity hLevelNineModularity
      hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo
      hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound
      hHalfDimensionalLowerSieve).2 Cs (hsqCs hsq)).1.2
    exact hasFrequentPatterns_density_of_family g m Cs hCs hc hdens
  refine ⟨?_, hasFrequentPatterns_density hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
    hPolyaVinogradov hDivisorLogLogBound g hg m hm hmg, hsqclause⟩
  obtain ⟨n, Cs, -, hCs⟩ := exists_familyCount_frequentPatterns g hg m hm hmg
  obtain ⟨b, hb, X₀, hbound⟩ := ((comparison_uniformBound_and_dilationBounds hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound hMonskyHeckeAction hMonskyAdaptedBasis
    hCmmFiveCoefficients hEffectiveChebotarev hQuadraticLFunctionZeroFree
    hGoodDiscriminantEulerProduct hHalfDimensionalLowerSieve).2.2 Cs).1
  refine ⟨b / (2 : ℝ) ^ d, by positivity, X₀, fun X hX ↦ ?_⟩
  obtain ⟨v, hv, hmass⟩ := hCs X
  refine ⟨v, hv, fun i ↦ ?_⟩
  calc
    b / (2 : ℝ) ^ d * uniformScale X = b * uniformScale X / (2 : ℝ) ^ d := by ring
    _ ≤ familyCount Cs X / (2 : ℝ) ^ d := div_le_div_of_nonneg_right (hbound X hX) (by positivity)
    _ ≤ _ := hmass i

end PartitionParityEtaPowers
