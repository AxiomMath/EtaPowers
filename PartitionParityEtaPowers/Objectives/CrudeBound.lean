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
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Objectives.Domination
import PartitionParityEtaPowers.Objectives.RowInputs
import PartitionParityEtaPowers.Rows.Objects
import PartitionParityEtaPowers.Rows.Upper

/-!
# Crude Bound

The statement of manuscript result `cor:crude`.
-/

public section

namespace PartitionParityEtaPowers

/-- At row exponent `1/3`, the cutoff error in the row upper bound is negligible
compared to the uniform input lower bound, so domination transfers it to `H`.
Used in `cor:crude`. -/
private theorem crudeCountBound_of_rows (D : LocalData) (hD : D.Restricted)
    (K : ℝ) (hK : 1 ≤ K) (R : RowPrimeClass D) (hR : R.MatchesHecke)
    (hsupply : HasDyadicPrimeSupply R.RowPrime) (hu : Rows.UniformAt D K R (1 / 3))
    (H : ℝ → ℕ) (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) :
    CrudeCountBound H := by
  have hx : (0 : ℝ) < 1 / 3 := by norm_num
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨κ, hκ, _, _, V₀, _, hprime⟩ := hsupply
  obtain ⟨c, hc, ZU, _, hU⟩ := hu κ 1 hκ one_pos
  obtain ⟨C, hC, ZB, _, hB⟩ := Rows.row_input_sum_le D hD K hK R hR (1 / 3) hx
  let c' := c / (2 * C * K)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : 0 < (1 / 12 : ℝ))).def
    (show 0 < 2 * c / C by positivity)
  have hevent : ∀ᶠ Z : ℝ in Filter.atTop,
      c' * Z ^ (3 / 4 : ℝ) / Real.log Z ^ 4 ≤ (H Z : ℝ) := by
    filter_upwards [hsmall, Filter.eventually_ge_atTop (Real.exp 1),
      Filter.eventually_ge_atTop K, Filter.eventually_ge_atTop ZU,
      Filter.eventually_ge_atTop ZB, (tendsto_rpow_atTop hx).eventually_ge_atTop V₀]
      with Z hlogpow hZexp hZK hZU hZB hV₀
    let L := Real.log Z
    let P := rowPrimeScale Z (1 / 3)
    let S := rowInputScale K Z (1 / 3)
    let A := dyadicPrimes R.RowPrime P
    have hZpos : 0 < Z := (Real.exp_pos 1).trans_le hZexp
    have hL₁ : 1 ≤ L := (Real.le_log_iff_exp_le hZpos).mpr hZexp
    have hL : 0 < L := zero_lt_one.trans_le hL₁
    have hP : 0 < P := Real.rpow_pos_of_pos hZpos _
    have hlogP : Real.log P = (1 / 3 : ℝ) * L := Real.log_rpow hZpos _
    have hA : κ * P / L ≤ (A.card : ℝ) := by
      refine (div_le_div_of_nonneg_left (mul_nonneg hκ.le hP.le) ?_ ?_).trans
        (hprime P hV₀).1
      · rw [hlogP]
        positivity
      · rw [hlogP]
        linarith only [hL]
    have hδ : L ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by norm_num)
    let total : ℝ := ((∑ ℓ ∈ A, rowInputCount D ℓ S : ℕ) : ℝ)
    have hlower : c * Z ^ (3 / 4 : ℝ) / L ^ 4 ≤ total := by
      simpa only [one_mul] using hU Z hZU 1 hδ le_rfl A (fun _ h ↦ h) hA
    have hdomZ : (D.oddCount (Z / K) : ℝ) ≤ K * H Z := by
      have h := hdom (Z / K) ((le_div_iff₀ hKpos).mpr (by simpa only [one_mul] using hZK))
      rwa [mul_div_cancel₀ Z hKpos.ne'] at h
    have hupper : total ≤ C * (K * (H Z : ℝ) + S) :=
      (hB Z hZB).trans (mul_le_mul_of_nonneg_left (add_le_add hdomZ le_rfl) hC.le)
    -- The fourth power of the logarithm is absorbed by the power gap `1/12`.
    have hlogpow' : L ^ 4 ≤ (2 * c / C) * Z ^ (1 / 12 : ℝ) := by
      change ‖L ^ (4 : ℝ)‖ ≤ (2 * c / C) * ‖Z ^ (1 / 12 : ℝ)‖ at hlogpow
      rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hL.le 4),
        Real.norm_of_nonneg (Real.rpow_nonneg hZpos.le _)] at hlogpow
    have hS_eq : S = Z ^ (2 / 3 : ℝ) / (4 * K) := by
      dsimp [S, rowInputScale, rowPrimeScale]
      rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, Real.rpow_sub hZpos, Real.rpow_one]
      ring
    have hS_le : S ≤ Z ^ (2 / 3 : ℝ) / 4 := by
      rw [hS_eq]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hZpos.le _) (by norm_num) (by linarith)
    have herror : C * S ≤ c / 2 * Z ^ (3 / 4 : ℝ) / L ^ 4 := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ (C * (Z ^ (2 / 3 : ℝ) / 4)) * ((2 * c / C) * Z ^ (1 / 12 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS_le hC.le) hlogpow'
            (by positivity) (by positivity)
        _ = c / 2 * (Z ^ (2 / 3 : ℝ) * Z ^ (1 / 12 : ℝ)) := by field_simp; ring
        _ = _ := by rw [← Real.rpow_add hZpos, show (2 / 3 : ℝ) + 1 / 12 = 3 / 4 by norm_num]
    have hhalf : c / 2 * Z ^ (3 / 4 : ℝ) / L ^ 4 ≤ C * (K * (H Z : ℝ)) := calc
      _ = c * Z ^ (3 / 4 : ℝ) / L ^ 4 - c / 2 * Z ^ (3 / 4 : ℝ) / L ^ 4 := by ring
      _ ≤ C * (K * (H Z : ℝ) + S) - C * S := sub_le_sub (hlower.trans hupper) herror
      _ = _ := by ring
    calc
      c' * Z ^ (3 / 4 : ℝ) / L ^ 4 = (c / 2 * Z ^ (3 / 4 : ℝ) / L ^ 4) / (C * K) := by
        dsimp [c']
        field_simp
      _ ≤ (H Z : ℝ) := (div_le_iff₀ (mul_pos hC hKpos)).mpr
        (by simpa only [mul_comm (H Z : ℝ) (C * K), mul_assoc] using hhalf)
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hevent
  exact ⟨c', by dsimp [c']; positivity, max Z₀ 2, (by norm_num : (1 : ℝ) < 2).trans_le
    (le_max_right _ _), fun Z hZ ↦ hZ₀ Z ((le_max_left _ _).trans hZ)⟩

/-- `cor:crude`: the same crude bound holds for a fixed simultaneous family
and for every fixed local comparison. -/
@[blueprint "thm_crude"]
theorem comparison_crudeCountBound
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov) :
    (∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData), CrudeCountBound (familyCount Cs)) ∧
    (∀ D : LocalData, CrudeCountBound D.count) := by
  have transfer (H : ℝ → ℕ) (D : LocalData) (hD : D.Restricted) (K : ℝ) (hK : 1 ≤ K)
      (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) : CrudeCountBound H := by
    obtain ⟨R, _, hR, hsupply, _, hU⟩ := exists_rowPrimeClass_with_input_lower_bound
      hLevelNineModularity hUnramifiedWeightZeroHecke hGammaOneIntegralTransport
      hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov
      D K (Or.inl ⟨hD, hK⟩)
    have hu : Rows.UniformAt D K R (1 / 3) :=
      (Rows.uniformAt_iff_factored D K R (1 / 3)).mpr (hU (1 / 3) (by norm_num) (by norm_num))
    exact crudeCountBound_of_rows D hD K hK R hR hsupply hu H hdom
  constructor
  · intro d Cs
    obtain ⟨D, hD, -, K, hK, hdom⟩ := exists_restricted_oddCount_le.2 Cs
    exact transfer (familyCount Cs) D hD K hK hdom
  · intro C
    obtain ⟨D, hD, -, K, hK, hdom⟩ := exists_restricted_oddCount_le.1 C
    exact transfer C.count D hD K hK hdom

end PartitionParityEtaPowers
