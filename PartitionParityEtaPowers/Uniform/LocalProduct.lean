/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Uniform.RootNumber
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PartitionParityEtaPowers.Uniform.CharacterProduct
import TauCeti.NumberTheory.Mertens

/-! # Local sieve product at a fixed positive power -/

public section

open Finset
open scoped BigOperators

namespace PartitionParityEtaPowers

private noncomputable def mertensFactor (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

private noncomputable def shiftFactor (b p : ℕ) : ℝ := 1 - (jacobiSym (-(4 * (b : ℤ))) p : ℝ) / p

private theorem mertensFactor_nonneg (p : ℕ) : 0 ≤ mertensFactor p :=
  sub_nonneg.mpr (Nat.cast_inv_le_one p)

private theorem mertensFactor_le_one (p : ℕ) : mertensFactor p ≤ 1 :=
  sub_le_self _ (by positivity)

private theorem mertensFactor_le_shiftFactor (b p : ℕ) : mertensFactor p ≤ shiftFactor b p := by
  have hχ : (jacobiSym (-(4 * (b : ℤ))) p : ℝ) ≤ 1 := by
    rcases jacobiSym.trichotomy (-(4 * (b : ℤ))) p with h | h | h <;> norm_num [h]
  have hd := div_le_div_of_nonneg_right hχ (Nat.cast_nonneg (α := ℝ) p)
  exact sub_le_sub_left (by simpa only [one_div] using hd) _

private theorem shiftFactor_nonneg (b p : ℕ) : 0 ≤ shiftFactor b p :=
  (mertensFactor_nonneg p).trans (mertensFactor_le_shiftFactor b p)

/-- The relative correction between the actual sieve factor and the two Euler factors is
bounded above by `1 + 2 / p²`. Used in `lem:scaled`. -/
private theorem localFactor_le (b : ℕ) {p : ℕ} (hp : p.Prime) :
    1 - (scaledRootNumber b p : ℝ) / p ≤
      mertensFactor p * shiftFactor b p * (1 + 2 * ((p : ℝ)⁻¹) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let t : ℝ := (p : ℝ)⁻¹
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  have ht3 : 0 ≤ t ^ 2 * (1 - 2 * t ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hcorr : 1 ≤ 1 + 2 * t ^ 2 := le_add_of_nonneg_right (by positivity)
  rw [scaledRootNumber, hp.primeFactors, prod_singleton]
  rcases jacobiSym.trichotomy (-(4 * (b : ℤ))) p with h | h | h <;>
    norm_num [mertensFactor, shiftFactor, h, div_eq_mul_inv] <;> rw [← inv_pow]
  · change 1 ≤ (1 - t) * (1 + 2 * t ^ 2) + t
    linarith only [le_mul_of_one_le_right (sub_nonneg.mpr (by linarith : t ≤ 1)) hcorr]
  · change 1 ≤ (1 - t) * (1 - t) * (1 + 2 * t ^ 2) + 2 * t
    have h₁ : 1 - 2 * t ≤ (1 - t) * (1 - t) := by nlinarith [sq_nonneg t]
    have h₂ := le_mul_of_one_le_right (mul_self_nonneg (1 - t)) hcorr
    linarith only [h₁, h₂]
  · change 1 ≤ (1 - t) * (1 + t) * (1 + 2 * t ^ 2)
    nlinarith only [ht3]

private theorem exists_prod_localFactor_le :
    ∃ R : ℝ, 0 < R ∧ ∀ (b : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, (1 - (scaledRootNumber b p : ℝ) / p)) ≤
        R * (∏ p ∈ S, mertensFactor p) * (∏ p ∈ S, shiftFactor b p) := by
  let e : ℕ → ℝ := fun p ↦ 2 * ((p : ℝ)⁻¹) ^ 2
  have he : Summable e := by
    simpa only [e, inv_pow] using
      ((Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left (2 : ℝ))
  refine ⟨Real.exp (∑' p, e p), Real.exp_pos _, fun b S hS ↦ ?_⟩
  calc
    _ ≤ ∏ p ∈ S, mertensFactor p * shiftFactor b p * Real.exp (e p) := by
      apply prod_le_prod₀
      · intro p hp
        have hroot : scaledRootNumber b p ≤ 2 := by
          rw [scaledRootNumber, (hS p hp).primeFactors, prod_singleton]
          rcases jacobiSym.trichotomy (-(4 * (b : ℤ))) p with h | h | h <;> norm_num [h]
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
        have hp0 : (0 : ℝ) < p := by linarith
        exact sub_nonneg.mpr ((div_le_one hp0).mpr ((Nat.cast_le.mpr hroot).trans hp2))
      · intro p hp
        exact (localFactor_le b (hS p hp)).trans (mul_le_mul_of_nonneg_left
          (by simpa only [add_comm] using Real.add_one_le_exp (e p))
          (mul_nonneg (mertensFactor_nonneg p) (shiftFactor_nonneg b p)))
    _ = (∏ p ∈ S, mertensFactor p) * (∏ p ∈ S, shiftFactor b p) *
          Real.exp (∑ p ∈ S, e p) := by rw [prod_mul_distrib, prod_mul_distrib, Real.exp_sum]
    _ ≤ (∏ p ∈ S, mertensFactor p) * (∏ p ∈ S, shiftFactor b p) * Real.exp (∑' p, e p) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (he.sum_le_tsum S (fun _ _ ↦ by positivity)))
        (mul_nonneg (prod_nonneg fun p _ ↦ mertensFactor_nonneg p)
          (prod_nonneg fun p _ ↦ shiftFactor_nonneg b p))
    _ = _ := by ring

/-- `lem:scaled`: upper bound the actual sieve factors, uniformly in the imprimitive shift. -/
@[blueprint "lem_uniform_local_product"]
theorem scaledLocalProduct_upper_bound
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (D : ℕ) (hD : 0 < D) (C₀ η : ℝ) (hC : 0 < C₀) (hη : 0 < η) (hη' : η < 1 / 4) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ C₀ * Y →
      (∏ p ∈ (Nat.primesBelow ⌈Y ^ η⌉₊).filter (fun p ↦ ¬ p ∣ 2 * D),
        (1 - (scaledRootNumber b p : ℝ) / p)) ≤ C * Real.log (Real.log Y) / Real.log Y := by
  obtain ⟨L, hL, hLower⟩ := TauCeti.exists_pos_div_log_le_prod_primesLE_filter_notMem_one_sub_inv
  obtain ⟨_, U, _, hU, hUpper⟩ :=
    TauCeti.exists_pos_prod_primesLE_filter_notMem_one_sub_inv_bounds (2 * D).primeFactors
  obtain ⟨K, T₀, hK, _, hCharacter⟩ :=
    uniformQuadraticCharacterProduct_bound hQuadraticLFunctionZeroFree hGoodDiscriminantEulerProduct
  obtain ⟨R, hR, hCorrection⟩ := exists_prod_localFactor_le
  let M := max 2 C₀
  let A := U / (η / 2)
  let B := L / (1 / 2)
  let H := A * (2 * K) / B
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hM : (2 : ℝ) ≤ M := le_max_left _ _
  have hMpos : 0 < M := hC.trans_le (le_max_right _ _)
  let Y₀ := max (max T₀ M) (max (Real.exp 2) (Real.exp (Real.log 2 / (η / 2))))
  have hY₀ : Real.exp 2 ≤ Y₀ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨R * A * H, Y₀, by positivity, (Real.exp_pos _).trans_le hY₀, ?_⟩
  intro Y hY b hb hbY
  let T := M * Y
  let w := T ^ (1 / 4 : ℝ)
  have hYpos : 0 < Y := (Real.exp_pos _).trans_le (hY₀.trans hY)
  have hlogY : 2 ≤ Real.log Y := (Real.le_log_iff_exp_le hYpos).2 (hY₀.trans hY)
  have hYone : 1 < Y := (Real.log_pos_iff hYpos.le).mp (by linarith)
  have hYT : Y ≤ T := le_mul_of_one_le_left hYpos.le (by linarith)
  have hTpos : 0 < T := hYpos.trans_le hYT
  have hlogT := Real.log_le_log hYpos hYT
  have hMY : M ≤ Y := ((le_max_right T₀ M).trans (le_max_left _ _)).trans hY
  have hlogTupper : Real.log T ≤ 2 * Real.log Y := by
    change Real.log (M * Y) ≤ _
    rw [Real.log_mul hMpos.ne' hYpos.ne']
    linarith [Real.log_le_log hMpos hMY]
  have hloglogY : 0 < Real.log (Real.log Y) := Real.log_pos (by linarith)
  have hloglogT : Real.log (Real.log T) ≤ 2 * Real.log (Real.log Y) := by
    have h := Real.log_le_log (by linarith : 0 < Real.log T) hlogTupper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : Real.log Y ≠ 0)] at h
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hlogY]
  have hz₂ : 2 ≤ Y ^ (η / 2) := by
    have h := (Real.le_log_iff_exp_le hYpos).2
      (((le_max_right (Real.exp 2) _).trans (le_max_right _ _)).trans hY)
    exact Real.le_rpow_of_log_le hYpos
      (by simpa only [mul_comm] using (div_le_iff₀ (half_pos hη)).mp h)
  have hzw : Y ^ η ≤ w :=
    (Real.rpow_le_rpow_of_exponent_le hYone.le hη'.le).trans
      (Real.rpow_le_rpow hYpos.le hYT (by norm_num))
  have hw₂ : 2 ≤ w := hz₂.trans
    ((Real.rpow_le_rpow_of_exponent_le hYone.le (by linarith : η / 2 ≤ η)).trans hzw)
  let S := (Nat.primesBelow ⌈Y ^ η⌉₊).filter (fun p ↦ ¬ p ∣ 2 * D)
  let Q := (Nat.primesLE ⌊w⌋₊).filter (fun p ↦ 2 < p)
  have hSprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
  have hSQ : S ⊆ Q := by
    intro p hp
    have hpp := hSprime p hp
    obtain ⟨hcut, hnD⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hpp⟩, ?_⟩
    · exact Nat.le_floor ((Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hcut)).le.trans hzw)
    · exact lt_of_le_of_ne hpp.two_le (by rintro rfl; exact hnD (dvd_mul_right 2 D))
  -- For the strict cutoff use a smaller inclusive cutoff; its logarithm is half as large.
  have hAS : (∏ p ∈ S, mertensFactor p) ≤ A / Real.log Y := by
    have hsub : (Nat.primesLE ⌊Y ^ (η / 2)⌋₊).filter (fun p ↦ p ∉ (2 * D).primeFactors) ⊆ S := by
      intro p hp
      obtain ⟨hp, hnD⟩ := mem_filter.mp hp
      obtain ⟨hcut, hpp⟩ := Nat.mem_primesLE.mp hp
      refine mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_, hpp⟩, ?_⟩
      · exact Nat.lt_ceil.mpr ((Nat.le_floor_iff (by positivity)).mp hcut |>.trans_lt
          (Real.rpow_lt_rpow_of_exponent_lt hYone (by linarith)))
      · exact fun hdvd ↦ hnD (hpp.mem_primeFactors hdvd (by positivity))
    refine (prod_le_prod_of_subset_of_le_one₀ hsub (fun p _ ↦ mertensFactor_nonneg p)
      (fun p _ _ ↦ mertensFactor_le_one p)).trans ?_
    have h := (hUpper (Y ^ (η / 2)) hz₂).2
    rw [Real.log_rpow hYpos] at h
    simpa only [mertensFactor, A, div_div] using h
  have hAQ : B / Real.log Y ≤ ∏ p ∈ Q, mertensFactor p := by
    have hwlog : 0 < Real.log w := Real.log_pos (one_lt_two.trans_le hw₂)
    have hwlog' : Real.log w ≤ (1 / 2) * Real.log Y := by
      change Real.log (T ^ (1 / 4 : ℝ)) ≤ _
      rw [Real.log_rpow hTpos]
      linarith
    have hsub : Q ⊆ (Nat.primesLE ⌊w⌋₊).filter (fun p ↦ p ∉ (∅ : Finset ℕ)) := by
      intro p hp
      simpa using (mem_filter.mp hp).1
    calc
      B / Real.log Y = L / ((1 / 2) * Real.log Y) := div_div ..
      _ ≤ L / Real.log w := div_le_div_of_nonneg_left hL.le hwlog hwlog'
      _ ≤ ∏ p ∈ (Nat.primesLE ⌊w⌋₊).filter (fun p ↦ p ∉ (∅ : Finset ℕ)), mertensFactor p :=
        hLower ∅ w hw₂
      _ ≤ _ := prod_le_prod_of_subset_of_le_one₀ hsub (fun p _ ↦ mertensFactor_nonneg p)
        (fun p _ _ ↦ mertensFactor_le_one p)
  have hCQ : (∏ p ∈ Q, shiftFactor b p) ≤ (2 * K) * Real.log (Real.log Y) := by
    have hT₀ : T₀ ≤ T := (((le_max_left T₀ M).trans (le_max_left _ _)).trans hY).trans hYT
    have hbT : (b : ℝ) ≤ T := hbY.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hYpos.le)
    exact (hCharacter T hT₀ b hb hbT).trans (by linarith [mul_le_mul_of_nonneg_left hloglogT hK.le])
  -- Charge the missing primes to the ratio of the two Mertens products.
  have hm : (∏ p ∈ Q, mertensFactor p) * (∏ p ∈ S, shiftFactor b p) ≤
      (∏ p ∈ S, mertensFactor p) * (∏ p ∈ Q, shiftFactor b p) := by
    have h := prod_le_prod₀ (s := Q \ S) (fun p _ ↦ mertensFactor_nonneg p)
      (fun p _ ↦ mertensFactor_le_shiftFactor b p)
    rw [← prod_sdiff hSQ (f := mertensFactor), ← prod_sdiff hSQ (f := shiftFactor b)]
    calc
      _ = (∏ p ∈ S, mertensFactor p) * (∏ p ∈ S, shiftFactor b p) *
          (∏ p ∈ Q \ S, mertensFactor p) := by ring
      _ ≤ (∏ p ∈ S, mertensFactor p) * (∏ p ∈ S, shiftFactor b p) *
          (∏ p ∈ Q \ S, shiftFactor b p) := by
        exact mul_le_mul_of_nonneg_left h (mul_nonneg (prod_nonneg fun p _ ↦ mertensFactor_nonneg p)
          (prod_nonneg fun p _ ↦ shiftFactor_nonneg b p))
      _ = _ := by ring
  have hCSpos : 0 ≤ ∏ p ∈ S, shiftFactor b p := prod_nonneg fun p _ ↦ shiftFactor_nonneg b p
  have hCS : (∏ p ∈ S, shiftFactor b p) ≤ H * Real.log (Real.log Y) := by
    have ht : 0 < Real.log Y := by linarith
    have h := (mul_le_mul_of_nonneg_right hAQ hCSpos).trans (hm.trans
      (mul_le_mul hAS hCQ (prod_nonneg fun p _ ↦ shiftFactor_nonneg b p) (by positivity)))
    calc
      _ ≤ (A / Real.log Y * ((2 * K) * Real.log (Real.log Y))) / (B / Real.log Y) :=
        (le_div_iff₀' (by positivity)).mpr h
      _ = _ := by
        dsimp only [H]
        field_simp [ht.ne', hB.ne']
  calc
    _ ≤ R * (∏ p ∈ S, mertensFactor p) * (∏ p ∈ S, shiftFactor b p) := hCorrection b S hSprime
    _ ≤ R * (A / Real.log Y) * (H * Real.log (Real.log Y)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAS hR.le) hCS hCSpos (by positivity)
    _ = _ := by ring

end PartitionParityEtaPowers
