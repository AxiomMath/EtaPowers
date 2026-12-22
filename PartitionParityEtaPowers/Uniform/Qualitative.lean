/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Sieve
import PartitionParityEtaPowers.Common.ComparisonBounds
import PartitionParityEtaPowers.Exponents.ComparisonDilation
import PartitionParityEtaPowers.Objectives.Alternative
import PartitionParityEtaPowers.Objectives.CrudeBound

/-! # Separate qualitative bounds for comparison counts -/

public section

namespace PartitionParityEtaPowers

/-- `th:local` and `th:comparison`: dilation and lower density without growing-degree inputs. -/
@[blueprint "lem_uniform_qualitative"]
theorem comparison_dilationBounds
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound) :
    (∀ C : LocalData, DilationBoundsWith generalDensityBound C.count) ∧
      ∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData), DilationBoundsWith generalDensityBound (familyCount Cs) := by
  obtain ⟨hcf, hcl⟩ := comparison_crudeCountBound hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov
  have halt := comparison_alternativeCountBound hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound
  constructor
  · intro C
    obtain ⟨hmono, hle⟩ := comparisonCount_monotone_and_le.{0}.1 C
    exact dilationBounds_of_alternative _ hmono (fun X hX ↦ hle X (zero_le_one.trans hX))
      (hcl C) fun ρ h₁ h₂ ↦ (halt ρ h₁ h₂).2 C
  · intro d Cs
    obtain ⟨hmono, hle⟩ := comparisonCount_monotone_and_le.2 Cs
    exact dilationBounds_of_alternative _ hmono (fun X hX ↦ hle X (zero_le_one.trans hX))
      (hcf Cs) fun ρ h₁ h₂ ↦ (halt ρ h₁ h₂).1 Cs

end PartitionParityEtaPowers
