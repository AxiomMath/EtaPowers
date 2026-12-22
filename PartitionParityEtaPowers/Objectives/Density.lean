/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
import PartitionParityEtaPowers.Common.CountMonotone
import PartitionParityEtaPowers.Exponents.DensityConstants
import PartitionParityEtaPowers.Exponents.OrdinaryComparison
import PartitionParityEtaPowers.Exponents.OrdinaryDomination
import PartitionParityEtaPowers.Objectives.Dilation
import PartitionParityEtaPowers.Objectives.IntervalDensity

/-!
# Density

The statement of manuscript result `th:density`, new in the revised manuscript.
-/

public section

namespace PartitionParityEtaPowers

open Exponents (ordinaryComparison ordinaryComparison_squareClass ordinaryDomination)

/-- `th:density`: for every `3/4 < ρ < R` the set of cutoffs at which the smaller count
reaches the exponent `ρ` has lower logarithmic density at least `densityFn ρ`.

Not yet formalized.  The proof applies the second covering of `prop:cover` with
`ψ = 3 - 2ρ`, `Ψ = 2ρ` and `β = betaRho ρ`, the proportion supplied by `lem:interval`
(§9.4).  The arithmetic of the constants is already verified: `betaRho_goldenExponent`,
`densityFn_goldenExponent`, `densityFn_four_fifths`, `densityFn_seventy_nine` and
`densityFn_point_eight_zero_nine` establish every value the manuscript quotes, and
`Exponents.cover_measure_le` (`lem:cover`) and `Exponents.liminf_recursion` are in place.
What is missing is `lem:interval` and the measure-theoretic half of `prop:cover`.
See `DEPARTURES.md`. -/
@[blueprint "thm_density"]
theorem smallerCount_densityBounds
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    DensityBounds smallerCount := by
  obtain ⟨hmono, -, hle, -, -, -⟩ := ordinaryDomination
  refine densityBounds_of_le hmono ?_ (fun X hX ↦ hle X hX)
    ((comparison_dilationBoundsAndDensity hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov hDivisorLogLogBound
      hHalfDimensionalLowerSieve).1 ordinaryComparison ordinaryComparison_squareClass).2
  exact fun _ _ h ↦ min_le_min (monotone_countUpTo _ h) (monotone_countUpTo _ h)

end PartitionParityEtaPowers
