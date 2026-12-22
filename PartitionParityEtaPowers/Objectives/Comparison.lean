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
import PartitionParityEtaPowers.Exponents.SingletonBound
import PartitionParityEtaPowers.Objectives.Domination
import PartitionParityEtaPowers.Objectives.IntervalDensity
import PartitionParityEtaPowers.Objectives.Local
import PartitionParityEtaPowers.Uniform.Dominated
import PartitionParityEtaPowers.Uniform.Qualitative

/-!
# Comparison

The statement of manuscript result `th:comparison`.
-/

public section

namespace PartitionParityEtaPowers

/-- `th:comparison`: the uniform bound for ordinary partitions; the bound and all three
dilation conclusions for any one comparison and for the minimum of any fixed nonempty family. -/
@[blueprint "thm_comparison"]
theorem comparison_uniformBound_and_dilationBounds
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
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    UniformBound smallerCount ∧
    (∀ C : ComparisonData,
      UniformBound C.unrestricted.count ∧
      DilationBoundsWith generalDensityBound C.unrestricted.count ∧
      (C.SquareClass → DilationBounds C.unrestricted.count ∧
        DensityBounds C.unrestricted.count)) ∧
    ∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData),
      UniformBound (familyCount Cs) ∧
      DilationBoundsWith generalDensityBound (familyCount Cs) ∧
      ((∀ i, (Cs i).SquareClass) → DilationBounds (familyCount Cs) ∧
        DensityBounds (familyCount Cs)) := by
  have hlocal := local_uniformBound_and_dilationBounds hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound hMonskyHeckeAction hMonskyAdaptedBasis
    hCmmFiveCoefficients hEffectiveChebotarev hQuadraticLFunctionZeroFree
    hGoodDiscriminantEulerProduct hHalfDimensionalLowerSieve
  refine ⟨?_, fun C ↦ hlocal C.unrestricted, ?_⟩
  · obtain ⟨C, hC⟩ := exists_comparison_count_le_smallerCount
    obtain ⟨c, hc, X₀, hX₀⟩ := (hlocal C.unrestricted).1
    refine ⟨c, hc, max X₀ 1, fun X hX ↦ (hX₀ X ((le_max_left _ _).trans hX)).trans ?_⟩
    exact Nat.cast_le.mpr (hC X ((le_max_right _ _).trans hX))
  · intro d Cs
    obtain ⟨D, hD, -, K, hK, hdom⟩ := exists_restricted_oddCount_le.2 Cs
    exact ⟨uniformBound_of_restricted_domination hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hMonskyHeckeAction hMonskyAdaptedBasis hCmmFiveCoefficients hEffectiveChebotarev
      hQuadraticLFunctionZeroFree hGoodDiscriminantEulerProduct D hD (familyCount Cs) K hK hdom,
      (comparison_dilationBounds hLevelNineModularity hUnramifiedWeightZeroHecke
        hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
        hPolyaVinogradov hDivisorLogLogBound).2 Cs,
      (comparison_dilationBoundsAndDensity hLevelNineModularity hUnramifiedWeightZeroHecke
        hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
        hPolyaVinogradov hDivisorLogLogBound hHalfDimensionalLowerSieve).2 Cs⟩

end PartitionParityEtaPowers
