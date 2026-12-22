/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
import PartitionParityEtaPowers.Objectives.Domination
import PartitionParityEtaPowers.Objectives.IntervalDensity
import PartitionParityEtaPowers.Uniform.Dominated
import PartitionParityEtaPowers.Uniform.Qualitative

/-!
# Local

The statement of manuscript result `th:local`.
-/

public section

namespace PartitionParityEtaPowers

/-- `th:local`: the local valuations, unit-part signs, and compatibility for multipliers
are specified by `C`; both uniform and dilation bounds hold for the local count. -/
@[blueprint "thm_local"]
theorem local_uniformBound_and_dilationBounds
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
    (C : LocalData) : UniformBound C.count ∧
      DilationBoundsWith generalDensityBound C.count ∧
      (C.toComparisonData.SquareClass → DilationBounds C.count ∧ DensityBounds C.count) := by
  obtain ⟨D, hD, -, K, hK, hdom⟩ := exists_restricted_oddCount_le.1 C
  exact ⟨uniformBound_of_restricted_domination hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
    hMonskyHeckeAction hMonskyAdaptedBasis hCmmFiveCoefficients hEffectiveChebotarev
    hQuadraticLFunctionZeroFree hGoodDiscriminantEulerProduct D hD C.count K hK hdom,
    (comparison_dilationBounds hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov hDivisorLogLogBound).1 C,
    (comparison_dilationBoundsAndDensity hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov hDivisorLogLogBound hHalfDimensionalLowerSieve).1 C⟩

end PartitionParityEtaPowers
