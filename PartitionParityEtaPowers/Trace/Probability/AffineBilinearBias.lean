/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import PartitionParityEtaPowers.Trace.Probability.BinarySignOrthogonality

/-! # Bias of an affine bilinear sign -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Trace

private def affineSign (z : ZMod 2) : ℝ := (-1 : ℝ) ^ z.val

private theorem affineSign_add (a b : ZMod 2) :
    affineSign (a + b) = affineSign a * affineSign b := by
  simp only [affineSign, ZMod.val_add, ← pow_add]
  exact (neg_one_pow_eq_pow_mod_two (a.val + b.val)).symm

private theorem sum_affineSign {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    [Fintype D] (ℓ : Module.Dual (ZMod 2) D) : by
  classical
  exact ∑ z : D, affineSign (ℓ z) = if ℓ = 0 then (Fintype.card D : ℝ) else 0 := by
  classical
  have hD : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := (div_eq_iff hD).mp (binarySign_orthogonality ℓ)
  change (∑ z : D, affineSign (ℓ z)) = _ at h
  rw [h]
  split <;> simp

/-- An affine bilinear sign has mean zero or absolute mean `2⁻ʳ`, where `r` is the rank
of the bilinear part. This is the affine estimate used in `cor:cosetlaw`. -/
@[blueprint "lem_trace_affine_bilinear_bias"]
theorem affineBilinear_bias {D₁ D₂ : Type*} [AddCommGroup D₁] [AddCommGroup D₂]
    [Module (ZMod 2) D₁] [Module (ZMod 2) D₂] [Fintype D₁] [Fintype D₂]
    (B : D₁ →ₗ[ZMod 2] Module.Dual (ZMod 2) D₂)
    (ℓ₁ : Module.Dual (ZMod 2) D₁) (ℓ₂ : Module.Dual (ZMod 2) D₂) (c : ZMod 2) :
    let m := (∑ x : D₁, ∑ y : D₂, (-1 : ℝ) ^ (B x y + ℓ₁ x + ℓ₂ y + c).val) /
      ((Fintype.card D₁ : ℝ) * Fintype.card D₂)
    let bias := ((2 : ℝ) ^ Module.finrank (ZMod 2) B.range)⁻¹
    m = 0 ∨ m = bias ∨ m = -bias := by
  classical
  intro m bias
  let s : D₁ → ℝ := fun x ↦ affineSign (ℓ₁ x + c)
  have h₂ : (Fintype.card D₂ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hinner (x : D₁) :
      (∑ y : D₂, (-1 : ℝ) ^ (B x y + ℓ₁ x + ℓ₂ y + c).val) =
        if B x = ℓ₂ then s x * (Fintype.card D₂ : ℝ) else 0 := by
    calc
      (∑ y : D₂, (-1 : ℝ) ^ (B x y + ℓ₁ x + ℓ₂ y + c).val) =
          ∑ y : D₂, s x * affineSign ((B x + ℓ₂) y) := by
        apply Finset.sum_congr rfl
        intro y _
        change affineSign (B x y + ℓ₁ x + ℓ₂ y + c) = _
        rw [show B x y + ℓ₁ x + ℓ₂ y + c = (ℓ₁ x + c) + (B x + ℓ₂) y by
          simp only [LinearMap.add_apply]
          ac_rfl, affineSign_add]
      _ = _ := by
        have he : B x + ℓ₂ = 0 ↔ B x = ℓ₂ := by
          rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
        rw [← Finset.mul_sum, sum_affineSign, he]
        split <;> simp
  have hm : m = (∑ x : D₁ with B x = ℓ₂, s x) / (Fintype.card D₁ : ℝ) := by
    dsimp only [m]
    simp_rw [hinner]
    rw [← Finset.sum_filter, ← Finset.sum_mul, mul_div_mul_right _ _ h₂]
  by_cases he : ∃ x, B x = ℓ₂
  · obtain ⟨x₀, hx₀⟩ := he
    let e : B.ker ≃ {x : D₁ // B x = ℓ₂} :=
      { toFun := fun z ↦ ⟨x₀ + z.val, by
          rw [map_add, hx₀, LinearMap.mem_ker.mp z.property, add_zero]⟩
        invFun := fun x ↦ ⟨x.val - x₀, LinearMap.mem_ker.mpr (by
          rw [map_sub, x.property, hx₀, sub_self])⟩
        left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left x₀ z.val)
        right_inv := fun x ↦ Subtype.ext ((add_comm _ _).trans (sub_add_cancel x.val x₀)) }
    let L : Module.Dual (ZMod 2) B.ker := ℓ₁.comp B.ker.subtype
    have hsum : (∑ x : D₁ with B x = ℓ₂, s x) = s x₀ * ∑ z : B.ker, affineSign (L z) := by
      rw [Finset.sum_subtype (p := fun x ↦ B x = ℓ₂) _ (by simp) s,
        ← e.sum_comp (fun x ↦ s x.val), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change affineSign (ℓ₁ (x₀ + z.val) + c) =
        affineSign (ℓ₁ x₀ + c) * affineSign (ℓ₁ z.val)
      rw [map_add, add_right_comm, affineSign_add]
    rw [hm, hsum, sum_affineSign]
    by_cases hL : L = 0
    · rw [ite_eq_left hL, mul_div_assoc]
      have hsize : (Fintype.card D₁ : ℝ) =
          (2 : ℝ) ^ Module.finrank (ZMod 2) B.range * (Fintype.card B.ker : ℝ) := by
        exact_mod_cast (show Fintype.card D₁ =
          2 ^ Module.finrank (ZMod 2) B.range * Fintype.card B.ker from by
            let : Module.Finite (ZMod 2) D₁ := Module.Finite.of_finite
            rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D₁),
              Module.card_eq_pow_finrank (K := ZMod 2) (V := B.ker), ZMod.card,
              ← pow_add, B.finrank_range_add_finrank_ker])
      have hker : (Fintype.card B.ker : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [hsize, div_mul_cancel_right₀ hker]
      change s x₀ * bias = 0 ∨ s x₀ * bias = bias ∨ s x₀ * bias = -bias
      have hsign : s x₀ = 1 ∨ s x₀ = -1 := by
        change affineSign (ℓ₁ x₀ + c) = 1 ∨ affineSign (ℓ₁ x₀ + c) = -1
        generalize ℓ₁ x₀ + c = z
        fin_cases z
        · left
          exact pow_zero _
        · right
          exact pow_one _
      rcases hsign with h | h
      · exact Or.inr (Or.inl (by rw [h, one_mul]))
      · exact Or.inr (Or.inr (by rw [h, neg_one_mul]))
    · exact Or.inl (by simp [hL])
  · left
    rw [hm]
    have hnone (x : D₁) : B x ≠ ℓ₂ := fun h ↦ he ⟨x, h⟩
    simp [hnone]

end PartitionParityEtaPowers.Trace
