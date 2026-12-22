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
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Objectives.ShiftPairCount
import PartitionParityEtaPowers.ShiftObjects
import PartitionParityEtaPowers.Uniform.LogGain
import PartitionParityEtaPowers.Uniform.PairSupply

/-! # Strong uniform bound for a dominated count -/

public section

namespace PartitionParityEtaPowers

open Filter Real

/-- `th:local` and `th:comparison`: the uniform clause from a single restricted domination. -/
@[blueprint "lem_uniform_dominated"]
theorem uniformBound_of_restricted_domination
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32)
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (D : LocalData) (hD : D.Restricted) (H : ℝ → ℕ) (K : ℝ) (hK : 1 ≤ K)
    (hdom : ∀ X ≥ (1 : ℝ), (D.oddCount X : ℝ) ≤ K * H (K * X)) : UniformBound H := by
  obtain ⟨t, ht, htcop, κ, b, Y₁, hκ, hb, -, k₀, -, hlower⟩ :=
    exists_uniform_shiftPairCount_lower_bound hLevelNineModularity hGammaOneIntegralTransport
      hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace hMonskyHeckeAction
      hMonskyAdaptedBasis hCmmFiveCoefficients hEffectiveChebotarev D hD
  obtain ⟨C, hC, Y₂, hupper⟩ := shiftPairCount_le_oddCount_bound hLevelNineModularity
    hUnramifiedWeightZeroHecke hQuadraticLFunctionZeroFree
    hGoodDiscriminantEulerProduct D hD t t ht ht htcop htcop (1 / 2) (by norm_num) (by norm_num)
  let C₁ : ℝ := 4 * (t : ℝ) * t * shiftBound D.F D.S
  have hJ : 0 < shiftBound D.F D.S := by
    obtain ⟨m, hm⟩ := D.nonempty
    have hsup : 0 < D.F.sup id := (D.valid m hm).1.trans_le (Finset.le_sup (f := id) hm)
    have hprod : 0 < D.S.prod id :=
      Finset.prod_pos fun p hp ↦ (by decide : 0 < 3).trans (D.primes p hp).2
    unfold shiftBound
    positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let L := K * C₁
  refine uniformBound_of_logShift H hb (mul_pos hKpos hC) (show 0 < L from mul_pos hKpos hC₁)
    hκ (eventually_atTop.mp ?_)
  have hlarge : ∀ᶠ Y : ℝ in atTop, (4 : ℝ) ^ k₀ ≤ κ * log Y :=
    ((tendsto_const_mul_atTop_of_pos hκ).2 tendsto_log_atTop).eventually_ge_atTop _
  have hcap : ∀ᶠ Y : ℝ in atTop, κ * log Y ≤ Y ^ (1 / 2 : ℝ) := by
    have ho := isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))
    filter_upwards [ho.bound (inv_pos.mpr hκ), eventually_ge_atTop (1 : ℝ)] with Y hY hY₁
    apply (le_inv_mul_iff₀ hκ).mp
    simpa only [Real.norm_of_nonneg (log_nonneg hY₁),
      Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hY₁) _)] using hY
  filter_upwards [eventually_ge_atTop Y₁, eventually_ge_atTop Y₂,
    eventually_ge_atTop (exp 1), eventually_ge_atTop (1 / C₁), hlarge, hcap] with
    Y hY₁ hY₂ hYlog hYdiv hYpow hYcap
  -- The integer logarithm picks the largest power of four below the logarithmic cutoff.
  let x := κ * log Y
  have hx : 0 < x := (by positivity : 0 < (4 : ℝ) ^ k₀).trans_le hYpow
  have hklog : (k₀ : ℤ) ≤ Int.log 4 x := (Int.zpow_le_iff_le_log (by decide) hx).mp (by
    simpa only [Nat.cast_ofNat, zpow_natCast] using hYpow)
  let k := (Int.log 4 x).toNat
  have hkcast : (k : ℤ) = Int.log 4 x := Int.toNat_of_nonneg (by omega)
  have hk₀ : k₀ ≤ k := by omega
  have hk : (4 : ℝ) ^ k ≤ x := by
    simpa only [← hkcast, Nat.cast_ofNat, zpow_natCast] using
      Int.zpow_log_le_self (by decide : 1 < (4 : ℕ)) hx
  have hkmax : x < (4 : ℝ) ^ k * 4 := by
    simpa only [← hkcast, Nat.cast_ofNat, zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0),
      zpow_natCast] using Int.lt_zpow_succ_log_self (by decide : 1 < (4 : ℕ)) x
  let a : ℕ := 4 ^ k
  have hacast : (a : ℝ) = (4 : ℝ) ^ k := by simp [a]
  have hacap : (a : ℝ) ≤ Y ^ (1 - 1 / 2 : ℝ) := by
    rw [hacast, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact hk.trans hYcap
  -- The domination applies at the first cutoff and sends the comparison count to `L * Y²`.
  have hYone : 1 ≤ Y := (one_lt_exp_iff.mpr one_pos).le.trans hYlog
  have hlog : 1 ≤ log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hYlog
  have hcut : 1 ≤ C₁ * Y ^ 2 := calc
    1 ≤ C₁ * Y := by simpa only [mul_comm] using (div_le_iff₀ hC₁).mp hYdiv
    _ ≤ C₁ * Y ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hYone
  let g := √Y * log (log Y) / (√(a : ℝ) * log Y)
  let e := Y ^ (3 / 2 : ℝ) / √(a : ℝ)
  have hg : 0 ≤ g := by
    have hloglog : 0 ≤ log (log Y) := log_nonneg hlog
    have hlog₀ : 0 ≤ log Y := zero_le_one.trans hlog
    dsimp [g]
    positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  refine ⟨(a : ℝ), hacast ▸ one_le_pow₀ (by norm_num), ?_, ?_⟩
  · rw [hacast, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact hkmax.le
  · calc
      _ ≤ (shiftPairCount D a t t Y : ℝ) := hlower Y hY₁ k hk₀ hk
      _ ≤ C * (g * D.oddCount (C₁ * Y ^ 2) + e) := hupper Y hY₂ a ⟨k, rfl⟩ hacap
      _ ≤ C * (g * (K * H (K * (C₁ * Y ^ 2))) + K * e) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hdom _ hcut) hg)
            (le_mul_of_one_le_left he hK)) hC.le
      _ = _ := by
        change _ = K * C * (g * H ((K * C₁) * Y ^ 2) + e)
        rw [← mul_assoc K C₁]
        ring

end PartitionParityEtaPowers
