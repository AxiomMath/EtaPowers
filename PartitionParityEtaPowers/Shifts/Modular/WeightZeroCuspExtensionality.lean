/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import PartitionParityEtaPowers.Inputs.Modular
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.SlashActions

/-! # Weight-zero vanishing from cusp representatives -/

public section

open scoped Manifold MatrixGroups ModularForm Topology UpperHalfPlane
open Matrix.SpecialLinearGroup UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

/-- A holomorphic invariant function that is bounded at a covering set of cusp representatives
and tends to zero at infinity vanishes identically (`lem:coeff`). -/
@[blueprint "lem_weight_zero_cusp_extensionality"]
theorem weightZeroCuspExtensionality (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (S : Set SL(2, ℤ))
    (hCover : ∀ c : OnePoint ℝ, IsCusp c (Γ : Subgroup (GL (Fin 2) ℝ)) →
      ∃ γ ∈ Γ, ∃ R ∈ S, c = mapGL ℝ (γ * R) • OnePoint.infty)
    (D : ℍ → ℂ) (hD : MDiff D) (hInv : Inputs.IsWeightZeroInvariant Γ D)
    (hBound : ∀ R ∈ S, IsBoundedAtImInfty (fun z ↦ D (R • z)))
    (hZero : Filter.Tendsto D atImInfty (𝓝 0)) : D = 0 := by
  let F : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0 := {
    toFun := D
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      funext z
      change (D ∣[(0 : ℤ)] γ) z = D z
      simpa only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one] using hInv γ hγ z
    holo' := hD
    bdd_at_cusps' := by
      intro c hc
      obtain ⟨γ, hγ, R, hR, hcR⟩ := hCover c hc
      have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
      refine (OnePoint.isBoundedAt_iff_exists_SL2Z hc').2 ⟨γ * R, hcR.symm, ?_⟩
      simpa only [ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one, mul_smul, hInv γ hγ]
        using hBound R hR }
  obtain ⟨v, hv⟩ := F.eq_const_of_weight_zero
  change D = Function.const ℍ v at hv
  have h : Filter.Tendsto D atImInfty (𝓝 v) := by rw [hv]; exact tendsto_const_nhds
  rw [hv, tendsto_nhds_unique h hZero]
  rfl

end PartitionParityEtaPowers.Shifts
