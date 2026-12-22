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
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import PartitionParityEtaPowers.Trace.Probability.BinarySignOrthogonality

/-! # Fourier support and uniform weights on restriction fibers -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Trace

private def signBit (x : ZMod 2) : ℝ := (-1 : ℝ) ^ x.val

private lemma signBit_add (x y : ZMod 2) : signBit (x + y) = signBit x * signBit y := by
  fin_cases x <;> fin_cases y
  · change (-1 : ℝ) ^ 0 = (-1 : ℝ) ^ 0 * (-1 : ℝ) ^ 0
    norm_num
  · change (-1 : ℝ) ^ 1 = (-1 : ℝ) ^ 0 * (-1 : ℝ) ^ 1
    norm_num
  · change (-1 : ℝ) ^ 1 = (-1 : ℝ) ^ 1 * (-1 : ℝ) ^ 0
    norm_num
  · change (-1 : ℝ) ^ 0 = (-1 : ℝ) ^ 1 * (-1 : ℝ) ^ 1
    norm_num

private lemma binary_dual_add_eq_zero {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    (ψ ℓ : Module.Dual (ZMod 2) D) : ψ + ℓ = 0 ↔ ψ = ℓ := by
  rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]

/-- The unnormalized character orthogonality identity used in Fourier inversion for
`cor:cosetlaw`. -/
private lemma sum_signBit_mul {D : Type*} [AddCommGroup D] [Module (ZMod 2) D] [Fintype D]
    (ψ ℓ : Module.Dual (ZMod 2) D) : by
    classical
    exact ∑ z : D, signBit (ψ z) * signBit (ℓ z) =
      if ψ = ℓ then (Fintype.card D : ℝ) else 0 := by
  classical
  have hD : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := (div_eq_iff hD).mp (binarySign_orthogonality (ψ + ℓ))
  simp only [binary_dual_add_eq_zero] at h
  calc
    ∑ z : D, signBit (ψ z) * signBit (ℓ z) = ∑ z : D, signBit ((ψ + ℓ) z) := by
      simp only [LinearMap.add_apply, signBit_add]
    _ = (if ψ = ℓ then 1 else 0) * (Fintype.card D : ℝ) := h
    _ = _ := by split <;> simp

/-- Fourier support in `K` makes the weights constant on restriction fibers, each of size
`2 ^ (dim D - dim K)`. This gives the conditional uniformity in `cor:cosetlaw`. -/
@[blueprint "lem_trace_fourier_restriction_uniform"]
theorem fourier_restriction_uniform {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    [FiniteDimensional (ZMod 2) D] (K : Submodule (ZMod 2) D)
    (w : Module.Dual (ZMod 2) D → ℝ) : by
    classical
    letI : Finite (Module.Dual (ZMod 2) D) := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite (Module.Dual (ZMod 2) D)
    let r := K.dualRestrict
    exact (∀ z : D, z ∉ K → ∑ ℓ : Module.Dual (ZMod 2) D, w ℓ * (-1 : ℝ) ^ (ℓ z).val = 0) →
      ∀ ρ : Module.Dual (ZMod 2) K,
        let extensions := Finset.univ.filter fun ℓ ↦ r ℓ = ρ
        extensions.card = 2 ^ (Module.finrank (ZMod 2) D - Module.finrank (ZMod 2) K) ∧
          ∀ ℓ ∈ extensions, w ℓ = (∑ ℓ' ∈ extensions, w ℓ') / (extensions.card : ℝ) := by
  classical
  let Dual := Module.Dual (ZMod 2) D
  let : Finite Dual := Module.finite_of_finite (ZMod 2)
  let : Fintype Dual := Fintype.ofFinite Dual
  let : Finite D := Module.finite_of_finite (ZMod 2)
  let : Fintype D := Fintype.ofFinite D
  intro r hw ρ extensions
  have mem_extension (ℓ : Dual) : ℓ ∈ extensions ↔ r ℓ = ρ := by simp [extensions]
  -- Translate the kernel of restriction by an extension of `ρ`.
  let ψ₀ := Subspace.dualLift K ρ
  have hψ₀ : r ψ₀ = ρ := Subspace.dualRestrict_leftInverse K ρ
  let e : LinearMap.ker r ≃ ↥extensions :=
    { toFun := fun χ ↦ ⟨χ.val + ψ₀, (mem_extension _).mpr (by
        rw [map_add, LinearMap.mem_ker.mp χ.property, hψ₀, zero_add])⟩
      invFun := fun χ ↦ ⟨χ.val - ψ₀, LinearMap.mem_ker.mpr (by
        rw [map_sub, (mem_extension _).mp χ.property, hψ₀, sub_self])⟩
      left_inv := fun χ ↦ Subtype.ext (add_sub_cancel_right χ.val ψ₀)
      right_inv := fun χ ↦ Subtype.ext (sub_add_cancel χ.val ψ₀) }
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker r) =
      Module.finrank (ZMod 2) D - Module.finrank (ZMod 2) K := by
    change Module.finrank (ZMod 2) (LinearMap.ker K.dualRestrict) = _
    rw [Submodule.dualRestrict_ker_eq_dualAnnihilator]
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq K
    omega
  have hcard : extensions.card = 2 ^ (Module.finrank (ZMod 2) D - Module.finrank (ZMod 2) K) := by
    calc
      extensions.card = Fintype.card ↥extensions := (Fintype.card_coe _).symm
      _ = Nat.card ↥extensions := Fintype.card_eq_nat_card
      _ = Nat.card (LinearMap.ker r) := Nat.card_congr e.symm
      _ = _ := by rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hdim]
  -- Invert the binary Fourier transform, leaving the common normalization on the right.
  let T (z : D) := ∑ ℓ : Dual, w ℓ * signBit (ℓ z)
  have hinversion (ψ : Dual) : ∑ z : D, signBit (ψ z) * T z = (Fintype.card D : ℝ) * w ψ := by
    calc
      ∑ z : D, signBit (ψ z) * T z =
          ∑ z : D, ∑ ℓ : Dual, w ℓ * (signBit (ψ z) * signBit (ℓ z)) := by
        simp only [T, Finset.mul_sum, mul_left_comm]
      _ = ∑ ℓ : Dual, w ℓ * (∑ z : D, signBit (ψ z) * signBit (ℓ z)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = (Fintype.card D : ℝ) * w ψ := by
        simp only [sum_signBit_mul]
        rw [Finset.sum_eq_single ψ]
        · simp [mul_comm]
        · intro ℓ _ hℓ
          simp [Ne.symm hℓ]
        · simp
  have hD : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hconstant {ψ ℓ : Dual} (h : r ψ = r ℓ) : w ψ = w ℓ := by
    apply mul_left_cancel₀ hD
    rw [← hinversion ψ, ← hinversion ℓ]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z ∈ K
    · have heval : ψ z = ℓ z := congrArg (fun φ : Module.Dual (ZMod 2) K ↦ φ ⟨z, hz⟩) h
      rw [heval]
    · have hT : T z = 0 := hw z hz
      rw [hT, mul_zero, mul_zero]
  refine ⟨hcard, fun ℓ hℓ ↦ ?_⟩
  have hsize : (extensions.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨ℓ, hℓ⟩
  have hsum : ∑ ℓ' ∈ extensions, w ℓ' = (extensions.card : ℝ) * w ℓ := by
    rw [Finset.sum_eq_card_nsmul (fun ℓ' hℓ' ↦
      hconstant (((mem_extension ℓ').mp hℓ').trans ((mem_extension ℓ).mp hℓ).symm))]
    exact nsmul_eq_mul _ _
  rw [hsum, mul_comm, mul_div_cancel_right₀ _ hsize]

end PartitionParityEtaPowers.Trace
