/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Defs
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.PatternCounts

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Uniform.LocalProduct
import PartitionParityEtaPowers.Uniform.RootNumber
import PartitionParityEtaPowers.Uniform.ScaledSelberg

/-!
# Scaled Count

The statement of manuscript result `lem:scaled`.
-/

public section

namespace PartitionParityEtaPowers

open Filter
open scoped BigOperators

/-- Each counted prime determines a distinct witness in the sifted interval (`lem:scaled`). -/
private theorem shiftedSquarePrimeCount_le_sifted (D b c : ℕ) (hD : 0 < D) (hc : 0 < c)
    (Y : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < Y ∧ ¬ p ∣ D) :
    shiftedSquarePrimeCount D b c Y ≤
      ((Finset.Icc 1 ⌊Real.sqrt (2 * (D : ℝ) * Y) / (c : ℝ)⌋₊).filter
        (fun u ↦ (b + c ^ 2 * u ^ 2).Coprime (P.prod id))).card := by
  classical
  let R : Set ℕ := {r | r.Prime ∧ Y ≤ r ∧ (r : ℝ) ≤ 2 * Y ∧
    ∃ u : ℕ, 0 < u ∧ D * r = b + c ^ 2 * u ^ 2}
  let S := (Finset.Icc 1 ⌊Real.sqrt (2 * (D : ℝ) * Y) / (c : ℝ)⌋₊).filter
    (fun u ↦ (b + c ^ 2 * u ^ 2).Coprime (P.prod id))
  have hrepr (r : ℕ) (hr : r ∈ R) : ∃ u : ℕ, 0 < u ∧ D * r = b + c ^ 2 * u ^ 2 := hr.2.2.2
  let f (r : ℕ) : ℕ := if hr : r ∈ R then (hrepr r hr).choose else 0
  have hf (r : ℕ) (hr : r ∈ R) : 0 < f r ∧ D * r = b + c ^ 2 * (f r) ^ 2 := by
    simpa only [f, dite_eq_left hr] using (hrepr r hr).choose_spec
  change R.ncard ≤ S.card
  rw [← Set.ncard_coe_finset S]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ S.finite_toSet
  · intro r hr
    have heq : (D : ℝ) * r = b + (c : ℝ) ^ 2 * (f r : ℝ) ^ 2 := by
      exact_mod_cast (hf r hr).2
    have hs : ((c : ℝ) * (f r : ℝ)) ^ 2 ≤ 2 * (D : ℝ) * Y := by
      calc
        _ ≤ (D : ℝ) * r := by
          rw [mul_pow]
          linarith only [heq, Nat.cast_nonneg (α := ℝ) b]
        _ ≤ (D : ℝ) * (2 * Y) := mul_le_mul_of_nonneg_left hr.2.2.1 (Nat.cast_nonneg D)
        _ = _ := by ring
    have hu : (f r : ℝ) ≤ Real.sqrt (2 * (D : ℝ) * Y) / (c : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hc : 0 < (c : ℝ)), mul_comm]
      exact Real.le_sqrt_of_sq_le hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hf r hr).1, Nat.le_floor hu⟩, ?_⟩
    rw [← (hf r hr).2]
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpp, hpY, hpD⟩ := hP p hp
    have hpr : ¬ p ∣ r := by
      intro h
      have heq := (Nat.prime_dvd_prime_iff_eq hpp hr.1).mp h
      exact (hpY.trans_le hr.2.1).ne (by exact_mod_cast heq)
    exact (hpp.coprime_iff_not_dvd.mpr (hpp.not_dvd_mul hpD hpr)).symm
  · intro r hr s hs hrs
    apply mul_left_cancel₀ hD.ne'
    rw [(hf r hr).2, (hf s hs).2, hrs]

/-- `lem:scaled`: a translated square representation of a prime in a dyadic interval.
The upper bound is uniform in the shift and the power of two. -/
@[blueprint "lem_scaled"]
theorem shiftedSquarePrimeCount_upper_bound
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (D : ℕ) (hD : 0 < D) (C₀ δ : ℝ) (hC₀ : 0 < C₀) (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ b k : ℕ, 1 ≤ b → (b : ℝ) ≤ C₀ * Y →
      (2 : ℝ) ^ k ≤ Y ^ ((1 - δ) / 2) →
      (shiftedSquarePrimeCount D b (2 ^ k) Y : ℝ) ≤
        C * (Real.sqrt Y * Real.log (Real.log Y) / (2 ^ k * Real.log Y)) := by
  let η : ℝ := δ / 100
  let ε : ℝ := δ / 2 - 16 * η
  have hη : 0 < η := by dsimp [η]; linarith [hδ.1]
  have hη' : η < 1 / 4 := by dsimp [η]; linarith [hδ.2]
  have hε : 0 < ε := by dsimp [ε, η]; linarith [hδ.1]
  obtain ⟨B, Y₁, hB, _, hLocal⟩ := scaledLocalProduct_upper_bound
    hQuadraticLFunctionZeroFree hGoodDiscriminantEulerProduct D hD C₀ η hC₀ hη hη'
  obtain ⟨z₀, _, hSelberg⟩ := scaledSiftedCount_upper_bound
  have hCut : ∀ᶠ Y : ℝ in atTop,
      Y₁ ≤ Y ∧ 1 < Y ∧ z₀ ≤ Y ^ η ∧ 1 ≤ Real.log (Real.log Y) ∧
        ‖Real.log Y‖ ≤ ‖Y ^ ε‖ := by
    filter_upwards [eventually_ge_atTop Y₁, eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop hη).eventually_ge_atTop z₀,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1 : ℝ),
      (isLittleO_log_rpow_atTop hε).eventuallyLE] with Y hY₁ hY hz hloglog hlog
    exact ⟨hY₁, hY, hz, hloglog, hlog⟩
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hCut
  let A : ℝ := Real.sqrt (2 * (D : ℝ))
  refine ⟨4 * A * B + 1, by dsimp [A]; positivity, Y₀, ?_⟩
  intro Y hY b k hb hbY hk
  obtain ⟨hY₁, hYone, hz₀, hloglog, hlogpow⟩ := hY₀ Y hY
  have hYpos : 0 < Y := zero_lt_one.trans hYone
  have hlog : 0 < Real.log Y := Real.log_pos hYone
  let c : ℕ := 2 ^ k
  have hc : 0 < c := by dsimp [c]; positivity
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hcCast : (c : ℝ) = (2 : ℝ) ^ k := by simp [c]
  let z : ℝ := Y ^ η
  let P := (Nat.primesBelow ⌈z⌉₊).filter (fun p ↦ ¬ p ∣ 2 * D)
  let U := ⌊Real.sqrt (2 * (D : ℝ) * Y) / (c : ℝ)⌋₊
  let L := Real.log (Real.log Y) / Real.log Y
  let M := Real.sqrt Y / (c : ℝ)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p ∧ (p : ℝ) < z ∧ ¬ p ∣ 2 * D := by
    obtain ⟨hpCut, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpLt, hpPrime⟩ := Nat.mem_primesBelow.mp hpCut
    have hp₂ : 2 < p := lt_of_le_of_ne hpPrime.two_le fun h ↦
      hpD (h ▸ (dvd_mul_right 2 D))
    exact ⟨hpPrime, hp₂, Nat.lt_ceil.mp hpLt, hpD⟩
  have hzY : z < Y := Real.rpow_lt_self_of_one_lt hYone (by linarith)
  have hcount := shiftedSquarePrimeCount_le_sifted D b c hD hc Y P (fun p hp ↦ by
    obtain ⟨hpp, _, hpz, hpD⟩ := hP p hp
    exact ⟨hpp, hpz.trans hzY, fun hd ↦ hpD (dvd_mul_of_dvd_right hd 2)⟩)
  have hsieve := hSelberg z hz₀ P b c U (fun p hp ↦ by
    obtain ⟨hpp, hp₂, hpz, _⟩ := hP p hp
    refine ⟨hpp, hp₂, hpz, fun h ↦ ?_⟩
    exact hp₂.not_ge (Nat.le_of_dvd (by decide : 0 < 2) (hpp.dvd_of_dvd_pow h)))
  have hprod : (∏ p ∈ P, (1 - (scaledRootNumber b p : ℝ) / p)) ≤ B * L := by
    simpa only [L, mul_div_assoc] using hLocal Y hY₁ b hb hbY
  have hU : (U : ℝ) ≤ A * M := by
    dsimp only [U, A, M]
    rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity)]
    exact Nat.floor_le (by positivity)
  have hM : 0 ≤ M := div_nonneg (Real.sqrt_nonneg Y) hcR.le
  have hL : 0 ≤ L := div_nonneg (zero_le_one.trans hloglog) hlog.le
  have hscale : Y ^ (δ / 2) ≤ M := by
    apply (le_div_iff₀ hcR).mpr
    calc
      _ ≤ Y ^ (δ / 2) * Y ^ ((1 - δ) / 2) :=
        mul_le_mul_of_nonneg_left (hcCast ▸ hk) (Real.rpow_nonneg hYpos.le _)
      _ = Real.sqrt Y := by
        rw [← Real.rpow_add hYpos, Real.sqrt_eq_rpow]
        congr 1
        ring
  -- The power saving in the sieve error absorbs the factor of `log Y`.
  have herr : z ^ 16 ≤ M * L := by
    have hlog' : Real.log Y ≤ Y ^ ε := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hlog.le,
        abs_of_nonneg (Real.rpow_nonneg hYpos.le _)] using hlogpow
    calc
      z ^ 16 ≤ M / Real.log Y := by
        apply (le_div_iff₀ hlog).mpr
        calc
          _ ≤ z ^ 16 * Y ^ ε := mul_le_mul_of_nonneg_left hlog' (by positivity)
          _ = Y ^ (δ / 2) := by
            dsimp only [z]
            rw [← Real.rpow_mul_natCast hYpos.le, ← Real.rpow_add hYpos]
            congr 1
            norm_num [ε]
            ring
          _ ≤ M := hscale
      _ = M * (1 / Real.log Y) := by ring
      _ ≤ M * L := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hloglog hlog.le) hM
  calc
    (shiftedSquarePrimeCount D b c Y : ℝ) ≤
        4 * U * (∏ p ∈ P, (1 - (scaledRootNumber b p : ℝ) / p)) + z ^ 16 :=
      (Nat.cast_le.mpr hcount).trans hsieve
    _ ≤ 4 * U * (B * L) + M * L :=
      add_le_add (mul_le_mul_of_nonneg_left hprod (by positivity)) herr
    _ ≤ 4 * (A * M) * (B * L) + M * L := by gcongr
    _ = (4 * A * B + 1) * (M * L) := by ring
    _ = _ := by simp only [M, L, div_mul_div_comm, hcCast]

end PartitionParityEtaPowers
