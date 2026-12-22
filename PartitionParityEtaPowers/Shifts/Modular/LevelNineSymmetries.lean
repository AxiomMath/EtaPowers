/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.Periodic
public import PartitionParityEtaPowers.Inputs.Modular
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.SlashInvariantForms
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PartitionParityEtaPowers.Shifts.Modular.IntegralLaurentExpansion
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFourier
import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries

/-! # Transformation laws for the level-nine quotient -/

public section

open scoped MatrixGroups UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open Complex Function.Periodic UpperHalfPlane

private theorem sqrt_pow_eight (x : ℂ) : Complex.sqrt x ^ 8 = x ^ 4 := by
  rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul]
  congr 1
  simpa only [Complex.sqrt, one_div] using Complex.cpow_ofNat_inv_pow x 2

private theorem eta_inversion_pow_eight (w : ℍ) :
    ModularForm.eta (-1 / (w : ℂ)) ^ 8 = (w : ℂ) ^ 4 * ModularForm.eta w ^ 8 := by
  have h : ModularForm.eta (-1 / (w : ℂ)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (w : ℂ) * ModularForm.eta w) := by
    simpa only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using
      ModularForm.eta_comp_eq_csqrt_I_inv w.2
  simp only [h, mul_pow, inv_pow, sqrt_pow_eight, I_pow_four, inv_one, one_mul]

private theorem E4_modular_S (w : ℍ) :
    ModularForm.E₄ (ModularGroup.S • w) = (w : ℂ) ^ 4 * ModularForm.E₄ w := by
  have hS : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S ∈ 𝒮ℒ := ⟨_, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hS w
  change ModularForm.E₄ (ModularGroup.S • w) =
    denom ModularGroup.S w ^ (4 : ℤ) * ModularForm.E₄ w at h
  simpa only [ModularGroup.denom_S, zpow_ofNat] using h

private theorem coe_modular_S (w : ℍ) : (↑(ModularGroup.S • w) : ℂ) = -1 / (w : ℂ) := by
  simp only [modular_S_smul, coe_mk, inv_neg, neg_div, one_div]

private theorem hNine_fricke : Inputs.frickePullback 9 Inputs.hNine = Inputs.hNine := by
  funext z
  let w : ℍ := ⟨3 * (z : ℂ), by simp [Complex.mul_im, z.im_pos]⟩
  let v : ℍ := ⟨9 * (z : ℂ), by simp [Complex.mul_im, z.im_pos]⟩
  have hv : ((ofComplex (-1 / (9 * (z : ℂ))) : ℍ) : ℂ) = -1 / (9 * (z : ℂ)) := by
    change ((ofComplex (-1 / (v : ℂ)) : ℍ) : ℂ) = -1 / (v : ℂ)
    rw [← coe_modular_S v, ofComplex_apply]
  have hw : ofComplex (-1 / (w : ℂ)) = ModularGroup.S • w := by
    rw [← coe_modular_S w, ofComplex_apply]
  have hscale : (3 : ℂ) * (-1 / (9 * (z : ℂ))) = -1 / (w : ℂ) := by
    change (3 : ℂ) * (-1 / (9 * (z : ℂ))) = -1 / (3 * (z : ℂ))
    field_simp [z.ne_zero]
    ring
  simp only [Inputs.frickePullback, Inputs.hNine, Nat.cast_ofNat, hv, hscale, hw]
  change ModularForm.E₄ (ModularGroup.S • w) / ModularForm.eta (-1 / (w : ℂ)) ^ 8 =
    ModularForm.E₄ (ofComplex (w : ℂ)) / ModularForm.eta w ^ 8
  rw [ofComplex_apply, E4_modular_S, eta_inversion_pow_eight]
  field_simp [w.ne_zero, ModularForm.eta_ne_zero w.2]

private theorem qParam_one_add (x y : ℂ) : qParam 1 (x + y) = qParam 1 x * qParam 1 y := by
  simp only [qParam, Complex.ofReal_one, div_one, mul_add, Complex.exp_add]

private theorem qParam_one_third_zpow {t : ℤ} (ht : t ≡ -1 [ZMOD 3]) :
    qParam 1 (1 / 3) ^ t = qParam 1 (-1 / 3) := by
  have hpow : qParam 1 (1 / 3) ^ t = qParam 1 ((t : ℂ) / 3) := by
    simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_int_mul]
    congr 1
    ring
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ht.symm
  have ht' : t = -1 + 3 * k := by omega
  have hcast : (t : ℂ) / 3 = -1 / 3 + (k : ℂ) := by
    rw [ht']
    push_cast
    ring
  have hk' : qParam 1 (k : ℂ) = 1 := by
    simp only [qParam, Complex.ofReal_one, div_one, mul_comm _ (k : ℂ),
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hpow, hcast, qParam_one_add, hk', mul_one]

private theorem hNine_translate_third (z : ℍ) :
    Inputs.hNine (ofComplex ((z : ℂ) + 1 / 3)) = qParam 1 (-1 / 3) * Inputs.hNine z := by
  let w := ofComplex ((z : ℂ) + 1 / 3)
  have hw₀ : 0 < ((z : ℂ) + 1 / 3).im := by
    simpa [Complex.add_im, Complex.div_im] using z.im_pos
  have hw : (w : ℂ) = (z : ℂ) + 1 / 3 := by
    change ((ofComplex ((z : ℂ) + 1 / 3) : ℍ) : ℂ) = _
    rw [ofComplex_apply_of_im_pos hw₀, coe_mk]
  obtain ⟨_, hsum, _, hsupp⟩ := levelNineFourier
  refine ((hsum w).2).unique (((hsum z).2.mul_left (qParam 1 (-1 / 3))).congr_fun fun t ↦ ?_)
  change (levelNineSeries.coeff t : ℂ) * qParam 1 (w : ℂ) ^ t =
    qParam 1 (-1 / 3) * ((levelNineSeries.coeff t : ℂ) * qParam 1 (z : ℂ) ^ t)
  by_cases ht₀ : levelNineSeries.coeff t = 0
  · simp [ht₀]
  · have ht : t ≡ -1 [ZMOD 3] := by
      by_cases ht : t = -1
      · rw [ht]
      · exact (hsupp t ht ht₀).2
    rw [hw, qParam_one_add, mul_zpow, qParam_one_third_zpow ht]
    ac_rfl

/-- The level-nine quotient is Fricke invariant and transforms by a primitive cube root
under translation by one-third (`lem:coeff`). -/
@[blueprint "lem_level_nine_symmetries"]
theorem levelNineSymmetries :
    Inputs.frickePullback 9 Inputs.hNine = Inputs.hNine ∧
      ∀ z : ℍ,
        Inputs.hNine (UpperHalfPlane.ofComplex ((z : ℂ) + 1 / 3)) =
          Function.Periodic.qParam 1 (-1 / 3) * Inputs.hNine z :=
  ⟨hNine_fricke, hNine_translate_third⟩

end PartitionParityEtaPowers.Shifts
