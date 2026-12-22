/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Counts
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Objectives.CosetLaw
import PartitionParityEtaPowers.Objectives.Transfer
import PartitionParityEtaPowers.Uniform.Samples
import PartitionParityEtaPowers.Uniform.SmallTensor

/-! # Uniformly many ordered prime pairs -/

public section

open scoped BigOperators TensorProduct

namespace PartitionParityEtaPowers

private theorem trunc_le_grade (a b : ℕ) : etaTrunc a b ≤ etaGrade b := by
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨j.val.val, j.property.2⟩, rfl⟩

private theorem sample_prime_grade_interval {Y : ℝ} {b M p : ℕ} {B : Finset (ZMod M)ˣ}
    (hb : b < 24) (hp : p ∈ etaPrimeSample Y b M B) :
    p.Prime ∧ p ≡ b [MOD 24] ∧ p ∈ shiftIntervalPrimes Y := by
  unfold etaPrimeSample etaPrimesInInterval etaPrimesUpTo at hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨⟨⟨hrange, hprime, hgrade⟩, hlower⟩, _⟩ := hp
  refine ⟨hprime, hgrade.trans (Nat.mod_eq_of_lt hb).symm, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨Nat.ceil_le.mpr hlower, Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange)⟩, hprime⟩

private theorem tensor_one_mass {U V : Submodule (ZMod 2) EtaForm}
    [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) V]
    (hU : HasEtaHaarLaw 5 U) (hV : HasEtaHaarLaw 11 V) (A : U ⊗[ZMod 2] V) :
    let E : Set (Module.Dual (ZMod 2) U × Module.Dual (ZMod 2) V) :=
      {pq | TensorProduct.dualDistrib (ZMod 2) U V (pq.1 ⊗ₜ[ZMod 2] pq.2) A = 1}
    etaHaarProductMean U V (fun ψ φ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ψ, φ)) =
      (1 - etaHaarProductMean U V (etaTensorSign A)) / 2 := by
  have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  intro E
  classical
  have hsign (ψ : Module.Dual (ZMod 2) U) (φ : Module.Dual (ZMod 2) V) :
      etaTensorSign A ψ φ = 1 - 2 * E.indicator (fun _ ↦ (1 : ℝ)) (ψ, φ) := by
    rcases hbit (TensorProduct.dualDistrib (ZMod 2) U V (ψ ⊗ₜ[ZMod 2] φ) A) with h | h <;>
      norm_num [etaTensorSign, E, Set.indicator_apply, h]
  have hnormal : etaHaarProductMean U V (fun _ _ ↦ 1) = 1 := by
    simp only [etaHaarProductMean, mul_one, ← Finset.mul_sum, hV.2, hU.2]
  have hmul (x y z : ℝ) : x * y * (1 - 2 * z) = x * y - 2 * (x * y * z) := by ring1
  have hmean : etaHaarProductMean U V (etaTensorSign A) =
      etaHaarProductMean U V (fun _ _ ↦ 1) -
        2 * etaHaarProductMean U V (fun ψ φ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ψ, φ)) := by
    simp only [etaHaarProductMean, hsign, hmul, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hmean, hnormal]
  ring1

/-- `th:comparison`: a degree-uniform nonzero pair count for every eligible large power of four. -/
@[blueprint "lem_uniform_pair_supply"]
theorem exists_uniform_shiftPairCount_lower_bound
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32)
    (D : LocalData) (hD : D.Restricted) :
    ∃ t : ℕ, 0 < t ∧ t.Coprime (6 * D.M) ∧ ∃ κ c Y₀ : ℝ, 0 < κ ∧ 0 < c ∧ 0 < Y₀ ∧
      ∃ k₀ : ℕ, 3 ≤ k₀ ∧ ∀ Y ≥ Y₀, ∀ k ≥ k₀, (4 : ℝ) ^ k ≤ κ * Real.log Y →
        c * Y ^ 2 / (Real.log Y) ^ 2 ≤ (shiftPairCount D (4 ^ k) t t Y : ℝ) := by
  classical
  obtain ⟨t, ht, htg, htM, B, hB, b, Yₛ, hb, hYₛ, hsamples⟩ := exists_uniform_primeSamples D hD
  obtain ⟨α, hα, kₛ, htensor⟩ := exists_smallTensor_highRank hLevelNineModularity
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound D hD t ht htg htM
  have hM : D.M.Coprime 6 := by
    refine Nat.Coprime.prod_left fun p hp ↦ ?_
    obtain ⟨hpp, hp3⟩ := D.primes p hp
    exact (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hpp).mul_right
      (Nat.coprime_of_lt_prime (by decide : 3 ≠ 0) hp3 hpp)
  obtain ⟨κ, hκ, htransfer⟩ := etaPrimeSample_relative_error_le hMonskyHeckeAction
    hMonskyAdaptedBasis hCmmEtaTrace hMonskyDegreeBound hEffectiveChebotarev
  obtain ⟨Yₜ, hYₜ, htransfer⟩ := htransfer D.M hM (1 / 2) (by norm_num)
  refine ⟨t, ht, htM, κ, b ^ 2 / 8, max Yₛ Yₜ, hκ, div_pos (pow_pos hb 2) (by norm_num),
    hYₛ.trans_le (le_max_left _ _), max 3 kₛ, le_max_left _ _, ?_⟩
  intro Y hY k hk hbudget
  have hY₂ : 2 ≤ Y := hYₜ.trans ((le_max_right _ _).trans hY)
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith only [hY₂])
  let a : ℕ := 4 ^ k
  let U := etaTrunc a 5
  let V := etaTrunc a 11
  obtain ⟨A, hrank, hpair⟩ := htensor k ((le_max_right _ _).trans hk)
  let E : Set (Module.Dual (ZMod 2) U × Module.Dual (ZMod 2) V) :=
    {pq | TensorProduct.dualDistrib (ZMod 2) U V (pq.1 ⊗ₜ[ZMod 2] pq.2) A = 1}
  let m := etaHaarProductMean U V (fun ψ φ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ψ, φ))
  let P₅ := etaPrimeSample Y 5 D.M B
  let P₁₁ := etaPrimeSample Y 11 D.M B
  have habudget : (a : ℝ) ≤ κ * Real.log Y := by simpa [a] using hbudget
  obtain ⟨hP₅, hP₁₁, htransfer⟩ := htransfer Y ((le_max_right _ _).trans hY) B B hB hB
  obtain ⟨hU, hV, hrelative⟩ := htransfer k ((le_max_left _ _).trans hk) habudget
  have hsign := (etaHaar_cosetLaw_and_tensor_bound hMonskyHeckeAction hMonskyAdaptedBasis
    hCmmFiveCoefficients hCmmEtaTrace hMonskyDegreeBound).2 U V
      (trunc_le_grade a 5) (trunc_le_grade a 11) A
  -- A positive integral rank already makes the absolute sign mean at most one half.
  have hapos : 0 < (a : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : 0 < (4 : ℕ)) k)
  have hrankpos : 0 < etaXYTensorRank A := Nat.cast_pos.mp ((mul_pos hα hapos).trans_le hrank)
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ etaXYTensorRank A :=
    le_self_pow₀ (by norm_num) hrankpos.ne'
  have hsign' : etaHaarProductMean U V (etaTensorSign A) ≤ (2 : ℝ)⁻¹ :=
    (le_abs_self _).trans (hsign.trans (inv_anti₀ (by norm_num) hpow))
  have hmass : m = (1 - etaHaarProductMean U V (etaTensorSign A)) / 2 := tensor_one_mass hU hV A
  have hm : (1 / 4 : ℝ) ≤ m := by linarith only [hmass, hsign']
  let eventAt (pq : ℕ × ℕ) : Prop := (etaEval U pq.1, etaEval V pq.2) ∈ E
  have hprob : (1 / 8 : ℝ) ≤ etaSampleProb (P₅ ×ˢ P₁₁) eventAt := by
    have herr := (abs_le.mp (hrelative E)).1
    change -(1 / 2 * m) ≤ etaSampleProb (P₅ ×ˢ P₁₁) eventAt - m at herr
    linarith only [herr, hm]
  let good := @Finset.filter _ eventAt (Classical.decPred eventAt) (P₅ ×ˢ P₁₁)
  have hden : 0 < ((P₅ ×ˢ P₁₁).card : ℝ) :=
    Nat.cast_pos.mpr (hP₅.product hP₁₁).card_pos
  change (1 / 8 : ℝ) ≤ (good.card : ℝ) / ((P₅ ×ˢ P₁₁).card : ℝ) at hprob
  have hnum : (1 / 8 : ℝ) * ((P₅.card : ℝ) * P₁₁.card) ≤ good.card := by
    simpa only [Finset.card_product, Nat.cast_mul] using (le_div_iff₀ hden).mp hprob
  obtain ⟨hsize₅, hsample₅⟩ := hsamples Y ((le_max_left _ _).trans hY) 5 (by simp)
  obtain ⟨hsize₁₁, hsample₁₁⟩ := hsamples Y ((le_max_left _ _).trans hY) 11 (by simp)
  have hcount : good.card ≤ shiftPairCount D a t t Y := by
    apply Finset.card_le_card
    intro pq hpq
    obtain ⟨hpqₘ, hE⟩ :=
      (@Finset.mem_filter _ eventAt (Classical.decPred eventAt) _ _).mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqₘ
    obtain ⟨hpP, hp₅, hpI⟩ := sample_prime_grade_interval (by decide : 5 < 24) hp
    obtain ⟨hqP, hq₁₁, hqI⟩ := sample_prime_grade_interval (by decide : 11 < 24) hq
    obtain ⟨hpavoid, hpsigns⟩ := hsample₅ _ hp
    obtain ⟨hqavoid, hqsigns⟩ := hsample₁₁ _ hq
    have heval := hpair pq.1 pq.2 hpP hqP hp₅ hq₁₁ hpavoid hqavoid
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpI, hqI⟩,
      fun p hpS ↦ ⟨hpsigns p hpS, hqsigns p hpS⟩, heval.symm.trans hE⟩
  have hbY : 0 ≤ b * Y / Real.log Y := div_nonneg (mul_nonneg hb.le (by linarith)) hlog.le
  calc
    b ^ 2 / 8 * Y ^ 2 / Real.log Y ^ 2 = (1 / 8 : ℝ) * (b * Y / Real.log Y) ^ 2 := by
      rw [div_pow, mul_pow]
      ring1
    _ ≤ (1 / 8 : ℝ) * ((P₅.card : ℝ) * P₁₁.card) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hsize₅ hsize₁₁ hbY (Nat.cast_nonneg _)) (by norm_num)
    _ ≤ (good.card : ℝ) := hnum
    _ ≤ (shiftPairCount D a t t Y : ℝ) := Nat.cast_le.mpr hcount

end PartitionParityEtaPowers
