/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Shifts.Rank.JInvariant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.SlashInvariantForms
import Mathlib.Topology.Order.OrderClosed
import PartitionParityEtaPowers.Shifts.Rank.DiscriminantExpansion

/-! # Growth and invariance of the level-one quotient -/

public section

open scoped Manifold MatrixGroups Topology UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open CongruenceSubgroup Filter Function.Periodic ModularForm UpperHalfPlane

/-- The level-one quotient is holomorphic, invariant, and grows at most as the
inverse cusp parameter. At `3z` it equals the cube of the level-nine function.
Used in `lem:rank`. -/
@[blueprint "lem_rank_j_invariant"]
theorem rank_j_invariant :
    MDiff rankJInvariant ∧
      Inputs.IsWeightZeroInvariant (⊤ : Subgroup SL(2, ℤ)) rankJInvariant ∧
      (∃ C Y : ℝ, 0 < C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im →
        ‖rankJInvariant z‖ ≤ C * ‖Function.Periodic.qParam 1 (z : ℂ)‖⁻¹) ∧
      ∀ z : ℍ, Inputs.hNine z ^ 3 = rankJInvariant (UpperHalfPlane.ofComplex (3 * (z : ℂ))) := by
  obtain ⟨⟨F, hF⟩, hΔne, a, ha, ha₀, ha₁⟩ := rank_discriminant_expansion
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hΔ : MDiff discriminant := hF ▸ ModularFormClass.holo F
    intro z
    exact ((ModularFormClass.holo E₄ z).pow 3).div (hΔ z) (hΔne z)
  · intro γ _ z
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    have hE : E₄ (γ • z) = denom (γ : GL (Fin 2) ℝ) z ^ (4 : ℤ) * E₄ z :=
      SlashInvariantForm.slash_action_eqn'' E₄ hγ z
    have hΔ : discriminant (γ • z) = denom (γ : GL (Fin 2) ℝ) z ^ (12 : ℤ) * discriminant z := by
      simpa only [hF] using SlashInvariantForm.slash_action_eqn_SL'' F (mem_Gamma_one γ) z
    simp only [rankJInvariant, hE, hΔ, zpow_ofNat, mul_pow, ← pow_mul]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ z))
  · have hE : Tendsto (fun z : ℍ ↦ E₄ z) atImInfty (𝓝 1) :=
      EisensteinSeries.tendsto_E_atImInfty (k := 4) (by decide) (by decide)
    have hper : (1 : ℝ) ∈ (Gamma 1 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [Gamma_one_coe_eq_SL]
      exact one_mem_strictPeriods_SL
    let g := cuspFunction 1 (F : ℍ → ℂ)
    have hg₀ : g 0 = 0 := by
      simpa [g, hF, qExpansion_coeff, ha₀] using ha 0
    have hg₁ : deriv g 0 = 1 := by
      simpa [g, hF, qExpansion_coeff, iteratedDeriv_one, ha₁] using ha 1
    have hdiff : DifferentiableAt ℂ g 0 :=
      ModularFormClass.differentiableAt_cuspFunction F zero_lt_one hper (by simp)
    have hderiv : HasDerivAt g 1 0 := hg₁ ▸ hdiff.hasDerivAt
    have hq : Tendsto (fun z : ℍ ↦ qParam 1 (z : ℂ)) atImInfty (𝓝[≠] 0) :=
      (Function.Periodic.qParam_tendsto zero_lt_one).comp tendsto_coe_atImInfty
    have hgq (z : ℍ) : g (qParam 1 (z : ℂ)) = discriminant z :=
      (SlashInvariantFormClass.eq_cuspFunction F z hper one_ne_zero).trans (congrFun hF z)
    -- The first Taylor coefficient is the limit of the discriminant divided by `q`.
    have hΔq : Tendsto (fun z : ℍ ↦ discriminant z / qParam 1 (z : ℂ)) atImInfty (𝓝 1) := by
      simpa only [Function.comp_def, zero_add, hg₀, sub_zero, smul_eq_mul, hgq,
        div_eq_mul_inv, mul_comm] using hderiv.tendsto_slope_zero.comp hq
    have hEbound : ∀ᶠ z : ℍ in atImInfty, ‖E₄ z‖ ≤ 2 :=
      Tendsto.eventually_le_const (by norm_num : (1 : ℝ) < 2)
        (by simpa only [norm_one] using hE.norm)
    have hΔbound : ∀ᶠ z : ℍ in atImInfty, 1 / 2 ≤ ‖discriminant z / qParam 1 (z : ℂ)‖ :=
      Tendsto.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)
        (by simpa only [norm_one] using hΔq.norm)
    obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (hEbound.and hΔbound)
    refine ⟨16, max Y 1, by norm_num, zero_lt_one.trans_le (le_max_right _ _), fun z hz ↦ ?_⟩
    obtain ⟨hEz, hΔz⟩ := hY z ((le_max_left _ _).trans hz)
    let q := qParam 1 (z : ℂ)
    have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr (qParam_ne_zero z)
    have hle : ‖q‖ / 2 ≤ ‖discriminant z‖ := by
      rw [norm_div, le_div_iff₀ hqpos] at hΔz
      linarith
    calc
      ‖rankJInvariant z‖ = ‖E₄ z‖ ^ 3 / ‖discriminant z‖ := by
        rw [rankJInvariant, norm_div, norm_pow]
      _ ≤ (2 : ℝ) ^ 3 / (‖q‖ / 2) := by gcongr
      _ = 16 * ‖q‖⁻¹ := by ring
  · intro z
    have hz : 0 < (3 * (z : ℂ)).im := by
      norm_num [Complex.mul_im]
      positivity
    have hcoe : (UpperHalfPlane.ofComplex (3 * (z : ℂ)) : ℂ) = 3 * (z : ℂ) := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.coe_mk]
    rw [Inputs.hNine, rankJInvariant, div_pow, ← pow_mul, discriminant, hcoe]

end PartitionParityEtaPowers.Shifts
