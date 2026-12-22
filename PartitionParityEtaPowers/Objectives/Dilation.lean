/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import PartitionParityEtaPowers.Common.ComparisonBounds
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
import PartitionParityEtaPowers.Exponents.ComparisonDilation
import PartitionParityEtaPowers.Exponents.OrdinaryComparison
import PartitionParityEtaPowers.Exponents.OrdinaryDomination
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.Inputs.Sieve
import PartitionParityEtaPowers.Objectives.Alternative
import PartitionParityEtaPowers.Objectives.CrudeBound
import PartitionParityEtaPowers.RowObjects

import PartitionParityEtaPowers.Objectives.IntervalDensity

/-!
# Dilation

The statement of manuscript result `th:dilation`.
-/

public section

namespace PartitionParityEtaPowers

open Exponents (ordinaryComparison ordinaryComparison_squareClass ordinaryDomination)

/-- The conclusions of `th:dilation` with the density constant `generalDensityBound`, which
is the constant `d_*` of the previous version of the manuscript.  This is what the argument
of §8 through `prop:alternative` and monotonicity yields; the revised (1.3) asks for the
larger constant `densityBound`, see `smallerCount_dilationBounds`. -/
@[blueprint "thm_dilation_general"]
theorem smallerCount_dilationBoundsGeneral
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound) : DilationBoundsWith generalDensityBound smallerCount := by
  have hcrude : CrudeCountBound ordinaryComparison.count :=
    (comparison_crudeCountBound hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov).2 ordinaryComparison
  have halt (ρ : ℝ) (hlo : 3 / 4 < ρ) (hhi : ρ < 5 / 6) :
      AlternativeCountBound ρ ordinaryComparison.count :=
    (comparison_alternativeCountBound hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov hDivisorLogLogBound ρ hlo hhi).2 ordinaryComparison
  obtain ⟨hmono, hle⟩ := comparisonCount_monotone_and_le.{0}.1 ordinaryComparison
  obtain ⟨_, _, _, _, htransfer, _⟩ := ordinaryDomination
  exact htransfer _ hcrude (dilationBounds_of_alternative ordinaryComparison.count hmono
    (fun X hX ↦ hle X (zero_le_one.trans hX)) hcrude halt)

/-- `th:dilation`: limiting exponents, a good cutoff in each power interval, and lower
logarithmic density of the good cutoffs.

The first two conclusions, and the third with the weaker constant `generalDensityBound`,
are proved in `smallerCount_dilationBoundsGeneral`.  The revised constant of (1.3),
`densityBound = (23 - 8√5)/33`, is **not** yet formalized: reaching it replaces the
proportion `intervalProportion = (R - 3/4)/R` by `betaRho goldenExponent = 1 - R`, which
comes from `lem:interval` (the interval lemma of §9.4, resting on the generalized
`lem:mean-sieve`), and then applies the second covering of `prop:cover` rather than
monotonicity.  `Exponents.cover_measure_le` (`lem:cover`), `Exponents.liminf_recursion`
and `betaRho_goldenExponent`/`densityFn_goldenExponent` are in place; `lem:interval` and
the measure-theoretic half of `prop:cover` are not.  See `DEPARTURES.md`. -/
@[blueprint "thm_dilation"]
theorem smallerCount_dilationBounds
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    DilationBounds smallerCount := by
  have hcrude : CrudeCountBound ordinaryComparison.count :=
    (comparison_crudeCountBound hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov).2 ordinaryComparison
  obtain ⟨_, _, _, _, htransfer, _⟩ := ordinaryDomination
  exact htransfer _ hcrude ((comparison_dilationBoundsAndDensity hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo
    hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound
    hHalfDimensionalLowerSieve).1 ordinaryComparison ordinaryComparison_squareClass).1

end PartitionParityEtaPowers
