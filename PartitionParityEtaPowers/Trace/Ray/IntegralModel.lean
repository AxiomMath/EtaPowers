/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.Linarith

/-!
# The integral model of the quadratic ray field

The integral basis of `ℚ(√-6)`, its discriminant, the principal ideal norm formula, and its units.
-/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

private theorem rayQuadDiscr : QuadraticAlgebra.discr (-6 : ℤ) 0 = -24 := by
  norm_num [QuadraticAlgebra.discr_def]

private theorem rayFundamentalDiscr :
    Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-6 : ℤ) 0) := by
  rw [rayQuadDiscr, show (-24 : ℤ) = 4 * (-6) by norm_num, Int.isFundamentalDiscr_four_mul]
  refine ⟨?_, Or.inl (by norm_num)⟩
  rw [← Int.squarefree_natAbs]
  change Squarefree (6 : ℕ)
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hp₂ := hp.two_le
  have hp₆ := Nat.le_of_dvd (by decide : 0 < (6 : ℕ)) hd
  have hp_eq : p = 2 := by
    by_contra h
    have hp₃ : 3 ≤ p := by omega
    have hp₉ : 9 ≤ p * p := Nat.mul_le_mul hp₃ hp₃
    omega
  subst p
  norm_num at hd

private noncomputable def rayIntegralEquiv : QuadraticAlgebra ℤ (-6) 0 ≃ₐ[ℤ] 𝓞 RayField :=
  QuadraticAlgebra.Int.algEquivIntegralClosure rayFundamentalDiscr

private theorem rayIntegralEquiv_omega :
    rayIntegralEquiv (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-6) 0) = integralOmega := by
  apply NumberField.RingOfIntegers.ext
  exact QuadraticAlgebra.Int.coe_algEquivIntegralClosure_omega rayFundamentalDiscr

private theorem rayQuadNorm (A B : ℤ) :
    QuadraticAlgebra.norm (⟨A, B⟩ : QuadraticAlgebra ℤ (-6) 0) = A ^ 2 + 6 * B ^ 2 := by
  norm_num [QuadraticAlgebra.norm_def, pow_two, mul_assoc]

/-- The integral basis, discriminant, principal ideal norm and units of `ℚ(√-6)`. Used in
`thm:law`. -/
@[blueprint "lem_ray_integral_model"]
theorem rayIntegralModel :
    IsGalois ℚ RayField ∧ Module.finrank ℚ RayField = 2 ∧ IsEmpty (RayField →+* ℝ) ∧
    (∃ b : Module.Basis (Fin 2) ℤ (𝓞 RayField), b 0 = 1 ∧ b 1 = integralOmega) ∧
    NumberField.discr RayField = -24 ∧
    (∀ A B : ℤ, A ≠ 0 ∨ B ≠ 0 →
      (Ideal.absNorm (Ideal.span {(A : 𝓞 RayField) + (B : 𝓞 RayField) * integralOmega}) : ℤ) =
        A ^ 2 + 6 * B ^ 2) ∧
    (∀ u : 𝓞 RayField, IsUnit u ↔ u = 1 ∨ u = -1) := by
  let b := QuadraticAlgebra.basis (-6 : ℤ) 0
  let e := rayIntegralEquiv
  refine ⟨inferInstance, QuadraticAlgebra.finrank_eq_two (-6 : ℚ) 0, ?_,
    ⟨b.map e.toLinearEquiv, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun σ ↦ ?_⟩
    have hω : (QuadraticAlgebra.omega : RayField) ^ 2 = (-6 : RayField) := by
      ext <;> norm_num [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    have hσ : σ (QuadraticAlgebra.omega : RayField) ^ 2 = -6 := by
      simpa only [map_pow, map_neg, map_ofNat] using congrArg σ hω
    nlinarith [sq_nonneg (σ (QuadraticAlgebra.omega : RayField))]
  · simp [b, e]
  · simpa [b, e] using rayIntegralEquiv_omega
  · calc
      NumberField.discr RayField = Algebra.discr ℤ (b.map e.toLinearEquiv) :=
        (NumberField.discr_eq_discr RayField _).symm
      _ = Algebra.discr ℤ b := (Algebra.discr_eq_discr_of_algEquiv b e).symm
      _ = QuadraticAlgebra.discr (-6 : ℤ) 0 := Algebra.discr_quadraticAlgebra
      _ = -24 := rayQuadDiscr
  · intro A B _
    let x : QuadraticAlgebra ℤ (-6) 0 := ⟨A, B⟩
    have hx : x = (A : QuadraticAlgebra ℤ (-6) 0) + (B : QuadraticAlgebra ℤ (-6) 0) *
        QuadraticAlgebra.omega := by
      ext <;> simp [x]
    have he : e x = (A : 𝓞 RayField) + (B : 𝓞 RayField) * integralOmega := by
      simp [hx, e, rayIntegralEquiv_omega]
    rw [← he, Ideal.absNorm_span_singleton, Algebra.norm_eq_of_algEquiv e,
      Algebra.norm_quadraticAlgebra_apply, rayQuadNorm, Int.natAbs_of_nonneg]
    exact add_nonneg (sq_nonneg A) (mul_nonneg (by norm_num) (sq_nonneg B))
  · intro u
    refine ⟨fun hu ↦ ?_, ?_⟩
    · obtain ⟨⟨A, B⟩, rfl⟩ := e.surjective u
      let x : QuadraticAlgebra ℤ (-6) 0 := ⟨A, B⟩
      have hunit : IsUnit x := by simpa using hu.map e.symm
      have hnorm : A ^ 2 + 6 * B ^ 2 = 1 := by
        have h := Int.isUnit_eq_one_or (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hunit)
        rw [rayQuadNorm] at h
        exact h.resolve_right (by nlinarith [sq_nonneg A, sq_nonneg B])
      have hB : B = 0 := by
        by_contra h
        have hpos : 0 < B ^ 2 := sq_pos_of_ne_zero h
        have hone : 1 ≤ B ^ 2 := by omega
        nlinarith [sq_nonneg A]
      have hA : A = 1 ∨ A = -1 := sq_eq_one_iff.mp (by simpa [hB] using hnorm)
      have hx : x = 1 ∨ x = -1 := by
        rcases hA with hA | hA
        · left
          ext <;> simp [x, hA, hB, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
        · right
          ext <;> simp [x, hA, hB, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      change e x = 1 ∨ e x = -1
      rcases hx with hx | hx <;> simp [hx]
    · rintro (rfl | rfl) <;> simp

end PartitionParityEtaPowers.Trace
