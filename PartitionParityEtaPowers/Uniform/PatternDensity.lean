/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.PatternCounts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Sieve
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PartitionParityEtaPowers.Uniform.DensityMono
import PartitionParityEtaPowers.Uniform.PatternFamily
import PartitionParityEtaPowers.Uniform.Qualitative

/-! # Affine patterns on a positive-density set -/

public section

namespace PartitionParityEtaPowers

open Real

private theorem goldenThreshold_add_log_le {X N : ℝ} (c : ℝ) (hX : exp (exp 1) ≤ X)
    (hN : 1 ≤ N) : goldenThreshold (c + log N) X ≤ goldenThreshold c X / N := by
  have hx : 0 < X := (exp_pos _).trans_le hX
  have h₁ : exp 1 ≤ log X := (le_log_iff_exp_le hx).mpr hX
  have hx' : 0 < log X := (exp_pos _).trans_le h₁
  have h₂ : 1 ≤ log (log X) := (le_log_iff_exp_le hx').mpr h₁
  have hll : 0 < log (log X) := by linarith
  have hlog := mul_le_mul_of_nonneg_left (log_le_self hx'.le) (log_nonneg hN)
  have hNp : 0 < N := zero_lt_one.trans_le hN
  unfold goldenThreshold
  rw [le_div_iff₀ hNp, ← log_le_log_iff (mul_pos (rpow_pos_of_pos hx _) hNp) (rpow_pos_of_pos hx _),
    log_mul (rpow_pos_of_pos hx _).ne' hNp.ne', log_rpow hx, log_rpow hx]
  apply (mul_le_mul_iff_of_pos_right hll).mp
  field_simp
  linarith

/-- A lower density of good cutoffs for the family count gives one for the affine patterns,
at any density constant. -/
@[blueprint "lem_uniform_pattern_density_family"]
theorem hasFrequentPatterns_density_of_family {d n : ℕ} (g : ℕ) (m : Fin d → ℕ)
    (Cs : Fin (n + 1) → ComparisonData)
    (hCs : ∀ X : ℝ, HasFrequentPatterns g m X ((familyCount Cs X : ℝ) / (2 : ℝ) ^ d))
    {d₀ c : ℝ} (hc : 0 < c)
    (hdens : d₀ ≤ lowerLogDensity {X | exp (exp 1) ≤ X ∧
      goldenThreshold c X ≤ familyCount Cs X}) :
    ∃ c : ℝ, 0 < c ∧ d₀ ≤ lowerLogDensity
      {X | exp (exp 1) ≤ X ∧ HasFrequentPatterns g m X (goldenThreshold c X)} := by
  have hN : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  refine ⟨c + log ((2 : ℝ) ^ d), add_pos_of_pos_of_nonneg hc (log_nonneg hN),
    hdens.trans (lowerLogDensity_mono ?_)⟩
  intro X hX
  obtain ⟨v, hv, hvw⟩ := hCs X
  refine ⟨hX.1, v, hv, fun i ↦ ?_⟩
  exact (goldenThreshold_add_log_le c hX.1 hN).trans
    ((div_le_div_of_nonneg_right hX.2 (by positivity)).trans (hvw i))

/-- The density conclusion of `cor:patterns`, independent of the effective uniform bound. -/
@[blueprint "lem_uniform_pattern_density"]
theorem hasFrequentPatterns_density
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    {d : ℕ} (g : ℕ) (hg : g.Coprime 6) (m : Fin d → ℕ)
    (hm : Function.Injective m) (hmg : ∀ i, 0 < m i ∧ m i ≡ g [MOD 24]) :
    ∃ c : ℝ, 0 < c ∧ generalDensityBound ≤ lowerLogDensity
      {X | Real.exp (Real.exp 1) ≤ X ∧ HasFrequentPatterns g m X (goldenThreshold c X)} := by
  obtain ⟨n, Cs, -, hCs⟩ := exists_familyCount_frequentPatterns g hg m hm hmg
  have hqual := (comparison_dilationBounds hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound).2 Cs
  obtain ⟨c, hc, _, hdens⟩ := hqual.2
  exact hasFrequentPatterns_density_of_family g m Cs hCs hc hdens

end PartitionParityEtaPowers
