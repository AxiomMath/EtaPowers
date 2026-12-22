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
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PartitionParityEtaPowers.Exponents.IntervalDensity
import PartitionParityEtaPowers.Objectives.Interval
import PartitionParityEtaPowers.Common.ComparisonBounds
import PartitionParityEtaPowers.Common.CountMonotone
import PartitionParityEtaPowers.Exponents.OrdinaryDomination
import PartitionParityEtaPowers.Objectives.Alternative
import PartitionParityEtaPowers.Objectives.CrudeBound
import PartitionParityEtaPowers.Objectives.Domination
import PartitionParityEtaPowers.Objectives.SquareClass
import PartitionParityEtaPowers.Uniform.Qualitative

/-!
# The interval lemma for a dominating comparison

`lem:interval` is stated for one restricted comparison whose shifts share a squarefree part.
The counts of `th:comparison` and `th:local` are reached through `lem:dom`, which produces
such a comparison from any comparison whose multipliers share a squarefree part
(`lem:squareclass`).  This is the bridge, and `th:density` and the revised (1.3) follow.
-/

public section

namespace PartitionParityEtaPowers

open Exponents

/-- `lem:interval` for a count dominated by a restricted comparison in one square class. -/
theorem exists_intervalCountBound_of_domination
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve)
    (H : ℝ → ℕ) (hmono : Monotone H)
    (hdom : ∃ D : LocalData, D.Restricted ∧ HasCommonSquarefreePart D.F ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) :
    ∀ ρ : ℝ, 3 / 4 < ρ → ρ ≤ goldenExponent → ∃ C₃ > (0 : ℝ), IntervalCountBound ρ C₃ H := by
  rintro ρ hρ hρ'
  obtain ⟨D, hD, hsq, K, hK, hdd⟩ := hdom
  have hShift : ∀ p ∈ D.S, 5 ≤ p := by
    intro p hp
    obtain ⟨hprime, h3⟩ := D.primes p hp
    by_contra hcon
    push Not at hcon
    have hp4 : p = 4 := by omega
    rw [hp4] at hprime
    exact (by decide : ¬ Nat.Prime 4) hprime
  set J := (((shiftSet D.F D.S).sup id : ℕ) : ℝ) with hJ
  set K' := max K J with hK'def
  have hK' : (1 : ℝ) ≤ K' := le_trans hK (le_max_left _ _)
  have hKK : K ≤ K' := le_max_left _ _
  have hJK : J ≤ K' := le_max_right _ _
  have hdd' : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K' * H (K' * Y) := by
    intro Y hY
    refine le_trans (hdd Y hY) ?_
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have hmo : (H (K * Y) : ℝ) ≤ (H (K' * Y) : ℝ) :=
      Nat.cast_le.mpr (hmono (mul_le_mul_of_nonneg_right hKK hY0))
    exact mul_le_mul hKK hmo (Nat.cast_nonneg _) (by linarith)
  exact exists_intervalCountBound hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
    hPolyaVinogradov hDivisorLogLogBound hHalfDimensionalLowerSieve D hD hShift
    (shiftSet_hasCommonSquarefreePart hsq) K' hK' hJK H hmono hdd' ρ hρ
    (lt_of_le_of_lt hρ' goldenExponent_lt_five_sixths)

/-- The revised (1.3) and `th:density` for a count dominated by a restricted comparison in
one square class. -/
theorem dilationBounds_and_densityBounds_of_domination
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve)
    (H : ℝ → ℕ) (hmono : Monotone H) (hle : ∀ X ≥ (1 : ℝ), (H X : ℝ) ≤ X)
    (hcrude : CrudeCountBound H)
    (halt : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 → AlternativeCountBound ρ H)
    (hdom : ∃ D : LocalData, D.Restricted ∧ HasCommonSquarefreePart D.F ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) :
    DilationBounds H ∧ DensityBounds H :=
  dilationBounds_of_interval H hmono hle hcrude halt
    (exists_intervalCountBound_of_domination hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov hDivisorLogLogBound hHalfDimensionalLowerSieve H hmono hdom)

/-- A lower density of good cutoffs passes to any larger count. -/
theorem densityBounds_of_le {H G : ℝ → ℕ} (hH : Monotone H) (hG : Monotone G)
    (hle : ∀ X ≥ (1 : ℝ), H X ≤ G X) (h : DensityBounds H) : DensityBounds G := by
  intro ρ hρ hρ'
  have hset (F : ℝ → ℕ) : {X : ℝ | Real.exp (Real.exp 1) ≤ X ∧ X ^ ρ ≤ (F X : ℝ)} =
      largeSet ρ 0 F := by
    unfold largeSet
    simp only [zero_div, sub_zero]
  have hone : (1 : ℝ) ≤ Real.exp (Real.exp 1) :=
    Real.one_le_exp (Real.exp_pos 1).le
  refine (h ρ hρ hρ').trans (lowerLogDensity_le ?_ ?_ fun X hX ↦ ⟨hX.1, hX.2.trans ?_⟩)
  · rw [hset H]; exact measurableSet_largeSet ρ 0 hH
  · rw [hset G]; exact measurableSet_largeSet ρ 0 hG
  · exact Nat.cast_le.mpr (hle X (hone.trans hX.1))

/-- The revised (1.3) and `th:density` for every count of `th:comparison` and `th:local`
whose multipliers share a squarefree part. -/
theorem comparison_dilationBoundsAndDensity
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    (∀ C : LocalData, C.toComparisonData.SquareClass →
        DilationBounds C.count ∧ DensityBounds C.count) ∧
      ∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData), (∀ i, (Cs i).SquareClass) →
        DilationBounds (familyCount Cs) ∧ DensityBounds (familyCount Cs) := by
  obtain ⟨hcf, hcl⟩ := comparison_crudeCountBound hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov
  have halt := comparison_alternativeCountBound hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound
  constructor
  · intro C hSC
    obtain ⟨hmono, hle⟩ := comparisonCount_monotone_and_le.{0}.1 C
    obtain ⟨D, hD, hsqD, K, hK, hdom⟩ := exists_restricted_oddCount_le.1 C
    exact dilationBounds_and_densityBounds_of_domination hLevelNineModularity
      hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo
      hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound
      hHalfDimensionalLowerSieve C.count hmono (fun X hX ↦ hle X (zero_le_one.trans hX))
      (hcl C) (fun ρ h₁ h₂ ↦ (halt ρ h₁ h₂).2 C) ⟨D, hD, hsqD hSC, K, hK, hdom⟩
  · intro d Cs hSC
    obtain ⟨hmono, hle⟩ := comparisonCount_monotone_and_le.2 Cs
    obtain ⟨D, hD, hsqD, K, hK, hdom⟩ := exists_restricted_oddCount_le.2 Cs
    exact dilationBounds_and_densityBounds_of_domination hLevelNineModularity
      hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo
      hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound
      hHalfDimensionalLowerSieve (familyCount Cs) hmono (fun X hX ↦ hle X (zero_le_one.trans hX))
      (hcf Cs) (fun ρ h₁ h₂ ↦ (halt ρ h₁ h₂).1 Cs) ⟨D, hD, hsqD hSC, K, hK, hdom⟩

end PartitionParityEtaPowers
