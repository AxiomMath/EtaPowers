/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Trace.Field.DyadicFrobeniusCount
public import PartitionParityEtaPowers.Trace.Field.DyadicLi
import PartitionParityEtaPowers.Trace.Field.EffectiveResize
import PartitionParityEtaPowers.Trace.Field.LogDiscriminant
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-! # A relative dyadic Frobenius estimate -/

public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- A lower bound for the dyadic logarithmic integral used to obtain the relative
error estimate in `prop:transfer`. -/
lemma le_twice_dyadicLi_mul_log {Y : ℝ} (hY : 2 ≤ Y) : Y ≤ 2 * dyadicLi Y * Real.log Y := by
  have h₀ : 0 < Y := by linarith
  have h₂ := TauCeti.Real.le_integral_inv_log_pow 1 (show 1 < Y by linarith)
    (show Y ≤ 2 * Y by linarith)
  have h : Y / Real.log (2 * Y) ≤ dyadicLi Y := by
    simpa only [pow_one, two_mul, add_sub_cancel_left, dyadicLi] using h₂
  have h₃ := Real.log_pos (show 1 < 2 * Y by linarith)
  have h₄ := (div_le_iff₀ h₃).mp h
  have hposJ : 0 ≤ dyadicLi Y := (div_nonneg h₀.le h₃.le).trans h
  rw [Real.log_mul (by norm_num) h₀.ne'] at h₄
  nlinarith only [h₄, mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hY) hposJ]

universe u v w z

/-- The effective Chebotarev estimate used in `prop:transfer`, with relative error
controlled by the absolute degree and a constant depending only on ramification support. -/
@[blueprint "lem_field_effective_relative"]
theorem effective_relative (hChebotarev : Inputs.EffectiveChebotarev31Over32.{w, z})
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) (E : Type v) [Field F] [Field E] [NumberField F] [NumberField E]
      [Algebra F E] [IsScalarTower ℚ F E] [IsGalois F E] [IsGalois ℚ E],
        (∀ p : ℕ, p.Prime → p ∉ S →
          Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)})) →
        ∀ (Y : ℝ), 3 ≤ Y → (Module.finrank ℚ E : ℝ) ≤ Y →
        ∀ (D : Set (E ≃ₐ[F] E)), (∀ σ ∈ D, ∀ τ : E ≃ₐ[F] E, τ * σ * τ⁻¹ ∈ D) →
          let β : ℝ := (Nat.card D : ℝ) / Nat.card (E ≃ₐ[F] E)
          |(dyadicFrobeniusCount F E D Y : ℝ) - β * dyadicLi Y| ≤
            c * β * dyadicLi Y * (Module.finrank ℚ E : ℝ) *
              Y ^ (-(1 / 32 : ℝ)) * Real.log Y ^ 2 := by
  classical
  obtain ⟨C, hC, hc⟩ := effectiveChebotarev_resize.{w, z, u, v} hChebotarev
  let K := ∑ p ∈ S, Real.log (p : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun p hp ↦
    Real.log_nonneg (by exact_mod_cast (hS p hp).one_le)
  let A := K / Real.log 2 + 2
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * C * A, by positivity, ?_⟩
  intro F E _ _ _ _ _ _ _ _ hram Y hY hdeg D hD
  let n := Module.finrank ℚ E
  let β : ℝ := (Nat.card D : ℝ) / Nat.card (E ≃ₐ[F] E)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hposY : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E))
  have hdisc := (log_discriminant_le (E := E) S hS hram).2
  change Real.log _ ≤ (n : ℝ) * (K + Real.log (n : ℝ)) at hdisc
  have hK' : K ≤ (K / Real.log 2) * Real.log Y := by
    calc K = (K / Real.log 2) * Real.log 2 := (div_mul_cancel₀ K h₂.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith))
           (div_nonneg hK h₂.le)
  have hnn : Real.log (n : ℝ) ≤ Real.log Y := Real.log_le_log hn hdeg
  have hmain : Real.log ((NumberField.discr E).natAbs : ℝ) + (n : ℝ) * Real.log Y ≤
      n * (A * Real.log Y) := by
    dsimp [A]
    nlinarith only [hdisc, mul_le_mul_of_nonneg_left hK' hn.le,
      mul_le_mul_of_nonneg_left hnn hn.le]
  have hcount := hc F E D hD Y (by linarith)
  change |(dyadicFrobeniusCount F E D Y : ℝ) - β * dyadicLi Y| ≤ _
  rw [dyadicFrobeniusCount_eq]
  apply hcount.trans
  have hpow : Y ^ (31 / 32 : ℝ) = Y * Y ^ (-(1 / 32) : ℝ) := by
    calc
      _ = Y ^ ((1 : ℝ) + -(1 / 32)) := by norm_num
      _ = _ := by rw [Real.rpow_add hposY, Real.rpow_one]
  rw [hpow]
  calc
    _ ≤ C * β * (Y * Y ^ (-(1 / 32) : ℝ)) * (n * (A * Real.log Y)) := by gcongr
    _ ≤ C * β * ((2 * dyadicLi Y * Real.log Y) * Y ^ (-(1 / 32) : ℝ)) * (n * (A * Real.log Y)) := by
      gcongr
      exact le_twice_dyadicLi_mul_log (by linarith)
    _ = _ := by ring

end PartitionParityEtaPowers.Trace
