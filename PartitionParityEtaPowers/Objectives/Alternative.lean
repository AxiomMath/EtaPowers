/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Filter
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Common.ComparisonBounds
import PartitionParityEtaPowers.Objectives.Domination
import PartitionParityEtaPowers.Objectives.RowInputs
import PartitionParityEtaPowers.Rows.Extract
import PartitionParityEtaPowers.Rows.ForcedUpper
import PartitionParityEtaPowers.Rows.Isolate
import PartitionParityEtaPowers.Rows.Objects
import PartitionParityEtaPowers.Rows.Plateau
import PartitionParityEtaPowers.ShiftObjects

/-!
# Alternative

The statement of manuscript result `prop:alternative`.
-/

public section

namespace PartitionParityEtaPowers

/-- Transfer a restricted row estimate and a comparison bound to the scarcity alternative.
Used in `prop:alternative`. -/
private theorem alternativeCountBound_of_rows
    (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke) (hdiv : Inputs.DivisorLogLogBound)
    (D : LocalData) (hD : D.Restricted) (K : ℝ) (hK : 1 ≤ K)
    (R : RowPrimeClass D) (hR : R.MatchesHecke) (hsupply : HasDyadicPrimeSupply R.RowPrime)
    (ρ : ℝ) (hρ₁ : 3 / 4 < ρ) (hρ₂ : ρ < 5 / 6)
    (hu : Rows.UniformAt D K R (ρ - 1 / 2)) (H : ℝ → ℕ) (hm : Monotone H)
    (hlin : ∀ Y ≥ (1 : ℝ), (H Y : ℝ) ≤ Y)
    (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) :
    AlternativeCountBound ρ H := by
  let x := ρ - 1 / 2
  have hx₁ : 1 / 4 < x := by dsimp [x]; linarith only [hρ₁]
  have hx₂ : x < 1 / 3 := by dsimp [x]; linarith only [hρ₂]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨Ci, hCi, hisolate⟩ := Rows.isolate_plateau hmod hhecke hdiv D hD K hK R hR x hx₁ hx₂
  obtain ⟨Cu, _, hforced⟩ := Rows.forced_card_le hdiv D hD K x hK
    (by linarith only [hx₁]) (by linarith only [hx₂]) H hdom
  let C₃ := max Ci Cu
  have hC₃ : 0 < C₃ := hCi.trans_le (le_max_left _ _)
  obtain ⟨cp, hcp, Zp, _, hplateau⟩ := Rows.exists_plateau D hD K hK R hR hsupply
    ρ C₃ hρ₁ hρ₂ hC₃ hu H hdom
  obtain ⟨ci, hci, Zi, _, hiso⟩ := hisolate C₃ (le_max_left _ _) cp hcp
  obtain ⟨cu, hcu, Zu, _, hup⟩ := hforced C₃ (le_max_right _ _)
  let c := ci / (4 * Real.sqrt (4 * K) * cu)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨Ze, _, hextract⟩ := Rows.extract_output H hm hlin ρ C₃ c hρ₁ hρ₂ hC₃ hc
  let Z₀ := max (Real.exp 1 + 1) (max Zp (max Zi (max Zu Ze)))
  unfold AlternativeCountBound
  refine ⟨20 * C₃, by positivity, Z₀, ?_, ?_⟩
  · exact (lt_add_one _).trans_le (le_max_left _ _)
  intro Z hZ
  have hZexp : Real.exp 1 < Z := (lt_add_one _).trans_le ((le_max_left _ _).trans hZ)
  have hZpos : 0 < Z := (Real.exp_pos _).trans hZexp
  have hZ₁ : 1 ≤ Z := (Real.one_le_exp zero_le_one).trans hZexp.le
  have hlogZ : 1 < Real.log Z := (Real.lt_log_iff_exp_lt hZpos).mpr hZexp
  have hZall : max Zp (max Zi (max Zu Ze)) ≤ Z := (le_max_right _ _).trans hZ
  simp only [max_le_iff] at hZall
  obtain ⟨hZp, hZi, hZu, hZe⟩ := hZall
  let η := C₃ / Real.log (Real.log Z)
  have hη : 0 < η := div_pos hC₃ (Real.log_pos hlogZ)
  by_cases hlarge : Z ^ (ρ - 20 * η) ≤ (H Z : ℝ)
  · exact Or.inl (by simpa only [η, mul_div_assoc] using hlarge)
  have hsmall := lt_of_not_ge hlarge
  have hscarce : (H Z : ℝ) < Z ^ ρ := hsmall.trans_le
    (Real.rpow_le_rpow_of_exponent_le hZ₁ (by linarith only [hη]))
  obtain ⟨U, h, A, hplateau'⟩ := hplateau Z hZp hsmall
  let b := 2 * h - 1 + x + 6 * η
  let X := Z ^ (1 + 2 * b)
  let P := rowPrimeScale Z x
  let S := rowInputScale K Z x
  obtain ⟨hb₁, hb₂, ⟨B, hpow, hBZ, hZB, hB, hBP⟩, hbound⟩ := hiso Z hZi U h A hplateau'
  have hlower := hbound B hpow hB hZB hBP
  have hb : 0 ≤ b := by change 1 / 2 - x ≤ b at hb₁; linarith only [hb₁, hx₂]
  have hBnat : 0 < B := (by decide : 0 < 16).trans_le hB
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast hBnat
  have hPpos : 0 < P := hBpos.trans_le hBP
  have hSpos : 0 < S := div_pos hZpos (by positivity : 0 < 4 * K * P)
  obtain ⟨hA, _, hUlo, hUhi, hh, _, _⟩ := hplateau'
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity :
    0 < S * (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ)) hUlo
  have hAprimes : A ⊆ shiftIntervalPrimes P := by
    classical
    exact hA.trans (Finset.filter_subset _ _)
  have hupper := hup Z hZu U b hUpos hUhi hb hb₂ B hpow hB hBZ A hAprimes
  -- The lower and upper column counts have the same square-root factor after rescaling.
  have hsqrtX : Real.sqrt X = Real.sqrt Z * Z ^ b := by
    dsimp only [X]
    rw [Real.sqrt_eq_rpow (Z ^ (1 + 2 * b)), ← Real.rpow_mul hZpos.le,
      show (1 + 2 * b) * (1 / 2) = 1 / 2 + b by ring, Real.rpow_add hZpos, ← Real.sqrt_eq_rpow]
  have hscale : P * Real.sqrt ((B : ℝ) * S) =
      Real.sqrt (P / (B : ℝ)) * ((B : ℝ) * Real.sqrt Z / Real.sqrt (4 * K)) := calc
    _ = Real.sqrt (P * P * ((B : ℝ) * S)) := by
      rw [Real.sqrt_mul (mul_nonneg hPpos.le hPpos.le), Real.sqrt_mul_self hPpos.le]
    _ = Real.sqrt (P / (B : ℝ) * ((B : ℝ) * (B : ℝ) * (Z / (4 * K)))) := by
      congr 1
      change P * P * ((B : ℝ) * (Z / (4 * K * P))) = _
      field_simp
    _ = _ := by
      rw [Real.sqrt_mul (div_nonneg hPpos.le hBpos.le),
        Real.sqrt_mul (mul_nonneg hBpos.le hBpos.le), Real.sqrt_mul_self hBpos.le,
        Real.sqrt_div hZpos.le]
      ring
  let q := Real.sqrt (P / (B : ℝ))
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hPpos hBpos)
  have hBquarter : Z ^ b / 4 < (B : ℝ) := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 4)).2
    simpa only [mul_comm] using (show Z ^ b < 4 * (B : ℝ) from hZB)
  have hscaleLower : q * (Real.sqrt X / (4 * Real.sqrt (4 * K))) ≤ P * Real.sqrt (B * S) := by
    rw [hsqrtX, hscale]
    apply mul_le_mul_of_nonneg_left _ hq.le
    calc
      _ = (Z ^ b / 4) * Real.sqrt Z / Real.sqrt (4 * K) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBquarter.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hpowη : Z ^ (h - 3 * η) = Z ^ η * Z ^ (h - 4 * η) := by
    rw [← Real.rpow_add hZpos]
    congr 1
    ring
  have hsum : c * Real.sqrt X * Z ^ (h - 4 * η) ≤
      ∑ e ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (H (X / (e : ℝ) ^ 2) : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < cu * Z ^ η * q by positivity)
    calc
      _ = ci * (q * (Real.sqrt X / (4 * Real.sqrt (4 * K)))) * Z ^ (h - 3 * η) := by
        rw [hpowη]
        dsimp only [c]
        field_simp
      _ ≤ ci * (P * Real.sqrt (B * S)) * Z ^ (h - 3 * η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscaleLower hci.le) (by positivity)
      _ = ci * P * Real.sqrt (B * S) * Z ^ (h - 3 * η) := by ring
      _ ≤ _ := hlower.trans hupper
  obtain ⟨t, ht, htpos, htbound⟩ := hextract Z hZe hscarce h hh hb hb₂ hsum
  refine Or.inr ⟨t, ht, htpos, ?_⟩
  calc
    _ = 3 * t / 4 + (1 - ρ) / 2 - 20 * η := by dsimp only [η]; ring
    _ ≤ _ := by linarith only [htbound, hη]

/-- `prop:alternative`: a comparison count that is small at the starting scale
is large at an argument with exponent between `1` and `2ρ`. -/
@[blueprint "prop_alternative"]
theorem comparison_alternativeCountBound
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (ρ : ℝ) (hρ₁ : 3 / 4 < ρ) (hρ₂ : ρ < 5 / 6) :
    (∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData),
      AlternativeCountBound ρ (familyCount Cs)) ∧
    (∀ D : LocalData, AlternativeCountBound ρ D.count) := by
  have transfer (H : ℝ → ℕ)
      (hcount : Monotone H ∧ ∀ Y ≥ (0 : ℝ), (H Y : ℝ) ≤ Y)
      (hdom : ∃ D : LocalData, D.Restricted ∧ ∃ K : ℝ, 1 ≤ K ∧
        ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) :
      AlternativeCountBound ρ H := by
    obtain ⟨D, hD, K, hK, hcomparison⟩ := hdom
    obtain ⟨R, _, hR, hrow, _, hfactored⟩ := exists_rowPrimeClass_with_input_lower_bound
      hLevelNineModularity hUnramifiedWeightZeroHecke hGammaOneIntegralTransport
      hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov D K (Or.inl ⟨hD, hK⟩)
    have hu : Rows.UniformAt D K R (ρ - 1 / 2) :=
      (Rows.uniformAt_iff_factored D K R _).mpr
        (hfactored _ (by linarith only [hρ₁]) (by linarith only [hρ₂]))
    exact alternativeCountBound_of_rows hLevelNineModularity hUnramifiedWeightZeroHecke
      hDivisorLogLogBound D hD K hK R hR hrow ρ hρ₁ hρ₂ hu H hcount.1
      (fun Y hY => hcount.2 Y (zero_le_one.trans hY)) hcomparison
  obtain ⟨hlocal, hfamily⟩ := comparisonCount_monotone_and_le.{1}
  constructor
  · intro d Cs
    obtain ⟨D, hD, -, hrest⟩ := exists_restricted_oddCount_le.2 Cs
    exact transfer (familyCount Cs) (hfamily Cs) ⟨D, hD, hrest⟩
  · intro D
    obtain ⟨D', hD', -, hrest⟩ := exists_restricted_oddCount_le.1 D
    exact transfer D.count (hlocal D) ⟨D', hD', hrest⟩

end PartitionParityEtaPowers
