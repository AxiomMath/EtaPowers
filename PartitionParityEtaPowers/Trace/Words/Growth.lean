/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NoncommRing
import PartitionParityEtaPowers.Trace.Words.CH
import PartitionParityEtaPowers.Trace.Words.Filtration

/-!
# Increasing the exponents of a word

Multiplying two opposite conjugates advances a leading exponent by two.
-/

public section

namespace PartitionParityEtaPowers.Trace

private theorem wordIdeal_mul_mem {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (E : Subalgebra R S) (I J : Ideal R) {a b : S}
    (ha : a ∈ I • E.toSubmodule) (hb : b ∈ J • E.toSubmodule) :
    a * b ∈ (I * J) • E.toSubmodule := by
  refine Submodule.smul_induction_on ha (p := fun v ↦ v * b ∈ (I * J) • E.toSubmodule) ?_ ?_
  · intro u hu v hv
    refine Submodule.smul_induction_on hb
      (p := fun w ↦ (u • v) * w ∈ (I * J) • E.toSubmodule) ?_ ?_
    · intro u' hu' v' hv'
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hu hu') (E.mul_mem hv hv')
    · intro v₁ v₂ h₁ h₂
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
  · intro v₁ v₂ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂

/-- The induction step for `lem:words`: multiplying the conjugates of `U` by `H` and `H⁻¹`
raises `r` by two, and using `G` and `G⁻¹` raises `s` by two. Both products remain words of
character value one with difference from one in `(xy)E`. -/
@[blueprint "lem_trace_word_growth"]
theorem word_double_conjugation {Γ B R A : Type*}
    [Group Γ] [CommGroup B] [CommRing R] [CommRing A] [Algebra R A] [CharP A 2]
    (t : GroupTrace Γ A) (χ : Γ →* B) (H G : Γ) (x y : R)
    (htH : t H = algebraMap R A x) (htG : t G = algebraMap R A y)
    (htHG : ∃ c : R, t (H * G) = algebraMap R A (x * y * c))
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (U : Γ) (hU : U ∈ Subgroup.closure ({H, G} : Set Γ)) (hχ : χ U = 1) :
    let E := (t.wordAlgebra R H G).toSubmodule
    let m : Ideal R := Ideal.span {x, y}
    let D := t.groupImage H * t.groupImage G + t.groupImage G * t.groupImage H
    let V (W : Γ) := (W * U * W⁻¹) * (W⁻¹ * U * W)
    t.groupImage U + 1 ∈ (Ideal.span {x * y} : Ideal R) • E →
    (t.groupImage U + 1) - (x ^ r * y ^ s) • D ∈ m ^ (r + s + 2) • E →
    (V H ∈ Subgroup.closure ({H, G} : Set Γ) ∧ χ (V H) = 1 ∧
      t.groupImage (V H) + 1 ∈ (Ideal.span {x * y} : Ideal R) • E ∧
      (t.groupImage (V H) + 1) - (x ^ (r + 2) * y ^ s) • D ∈ m ^ (r + 2 + s + 2) • E) ∧
    (V G ∈ Subgroup.closure ({H, G} : Set Γ) ∧ χ (V G) = 1 ∧
      t.groupImage (V G) + 1 ∈ (Ideal.span {x * y} : Ideal R) • E ∧
      (t.groupImage (V G) + 1) - (x ^ r * y ^ (s + 2)) • D ∈ m ^ (r + (s + 2) + 2) • E) := by
  intro E m D V hxy hErr
  let S := t.wordAlgebra R H G
  let J : Ideal R := Ideal.span {x * y}
  let n := r + s + 1
  let c := x ^ r * y ^ s
  let b := t.groupImage U + 1
  let err := b - c • D
  obtain ⟨hword, hD, hbracket⟩ := word_algebra_filtration t H G x y htH htG htHG
  have hx : x ∈ m := Ideal.subset_span (by simp)
  have hy : y ∈ m := Ideal.subset_span (by simp)
  have hneg (z : t.TraceAlgebra) : -z = z := by
    rw [← one_smul A z, ← neg_smul, CharTwo.neg_eq]
  have hdouble (z : t.TraceAlgebra) : z + z = 0 := by
    simpa only [hneg] using add_neg_cancel z
  have hsplit : b = c • D + err := by
    change b = c • D + (b - c • D)
    rw [add_comm (c • D), sub_add_cancel]
  have herr : err ∈ m ^ (n + 1) • E := hErr
  have hb : b ∈ m ^ n • E := by
    have hc : c ∈ m ^ (r + s) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) (Ideal.pow_mem_pow hy _)
    have hlead : c • D ∈ m ^ n • E := by
      rw [show n = r + s + 1 from rfl, pow_succ, Submodule.mul_smul]
      exact Submodule.smul_mem_smul hc hD
    rw [hsplit]
    exact Submodule.add_mem _ hlead
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n)) herr)
  have hxy' : b ∈ J • E := hxy
  have hstep (W : Γ) (a : R) (hW : W = H ∨ W = G) (hWa : t W = algebraMap R A a) (ha : a ∈ m) :
      V W ∈ Subgroup.closure ({H, G} : Set Γ) ∧ χ (V W) = 1 ∧
      t.groupImage (V W) + 1 ∈ J • E ∧
      (t.groupImage (V W) + 1) - (a ^ 2 * c) • D ∈ m ^ (n + 3) • E := by
    let P := t.groupImage W
    let Q := t.groupImage W⁻¹
    let b₁ := P * b * Q
    let b₂ := Q * b * P
    have hWmem : W ∈ Subgroup.closure ({H, G} : Set Γ) := by
      apply Subgroup.subset_closure
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hW
    have hWinv := (Subgroup.closure ({H, G} : Set Γ)).inv_mem hWmem
    have hP : P ∈ E := hword W hWmem
    have hQ : Q ∈ E := hword W⁻¹ hWinv
    have hconj (I : Ideal R) (hz : b ∈ I • E) : b₁ ∈ I • E ∧ b₂ ∈ I • E := by
      have hP' : P ∈ (1 : Ideal R) • E := by simpa only [one_smul] using hP
      have hQ' : Q ∈ (1 : Ideal R) • E := by simpa only [one_smul] using hQ
      have hbP : P * b ∈ I • E := by
        simpa only [one_mul] using wordIdeal_mul_mem S 1 I hP' hz
      have hbQ : Q * b ∈ I • E := by
        simpa only [one_mul] using wordIdeal_mul_mem S 1 I hQ' hz
      exact ⟨by simpa only [mul_one] using wordIdeal_mul_mem S I 1 hbP hQ',
        by simpa only [mul_one] using wordIdeal_mul_mem S I 1 hbQ hP'⟩
    have hPQ : P * Q = 1 := by simp [P, Q, ← map_mul]
    have hQP : Q * P = 1 := by simp [P, Q, ← map_mul]
    have hV : t.groupImage (V W) + 1 = b₁ + b₂ + b₁ * b₂ := by
      have h₁ : t.groupImage (W * U * W⁻¹) = b₁ + 1 := by
        change _ = P * (t.groupImage U + 1) * Q + 1
        simp only [map_mul, mul_add, add_mul, mul_one, hPQ, add_assoc, hdouble, add_zero]
        rfl
      have h₂ : t.groupImage (W⁻¹ * U * W) = b₂ + 1 := by
        change _ = Q * (t.groupImage U + 1) * P + 1
        simp only [map_mul, mul_add, add_mul, mul_one, hQP, add_assoc, hdouble, add_zero]
        rfl
      change t.groupImage ((W * U * W⁻¹) * (W⁻¹ * U * W)) + 1 = _
      rw [map_mul, h₁, h₂]
      calc
        _ = (b₁ + b₂ + b₁ * b₂) + (1 + 1) := by noncomm_ring
        _ = _ := by rw [hdouble, add_zero]
    refine ⟨(Subgroup.closure _).mul_mem
      ((Subgroup.closure _).mul_mem ((Subgroup.closure _).mul_mem hWmem hU) hWinv)
      ((Subgroup.closure _).mul_mem ((Subgroup.closure _).mul_mem hWinv hU) hWmem),
      by simp [V, hχ], ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := hconj J hxy'
      rw [hV]
      exact Submodule.add_mem _ (Submodule.add_mem _ h₁ h₂)
        (Submodule.smul_mono_left Ideal.mul_le_left (wordIdeal_mul_mem S J J h₁ h₂))
    · have hsum : b₁ + b₂ = a • (P * b + b * P) := by
        have hinv : Q = P + a • (1 : t.TraceAlgebra) := by
          have h := (trace_algebra_relations t).1 W
          rw [hWa, IsScalarTower.algebraMap_smul] at h
          simpa only [P, Q, sub_eq_add_neg, hneg, add_comm] using eq_sub_of_add_eq' h
        calc
          b₁ + b₂ = a • (P * b + b * P) + (P * b * P + P * b * P) := by
            change (P * b * Q) + (Q * b * P) = _
            rw [hinv]
            simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_add]
            ac_rfl
          _ = _ := by rw [hdouble, add_zero]
      have hDcomm : P * D + D * P = a • D := by
        simpa only [P, hWa, IsScalarTower.algebraMap_smul] using (hbracket W hW).1
      have hlead : P * (c • D) + (c • D) * P = (c * a) • D := by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hDcomm, smul_smul]
      have hsum' : b₁ + b₂ = (a ^ 2 * c) • D + a • (P * err + err * P) := by
        rw [hsum]
        calc
          _ = a • (P * (c • D) + (c • D) * P) + a • (P * err + err * P) := by
            rw [hsplit]
            simp only [mul_add, add_mul, smul_add]
            ac_rfl
          _ = _ := by
            rw [hlead, smul_smul, pow_two, show a * (c * a) = a * a * c by ac_rfl]
      have hrem : a • (P * err + err * P) ∈ m ^ (n + 3) • E := by
        rw [show n + 3 = n + 1 + 1 + 1 from rfl, pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul ha ((hbracket W hW).2 (n + 1) err herr)
      obtain ⟨h₁, h₂⟩ := hconj (m ^ n) hb
      have hprod : b₁ * b₂ ∈ m ^ (n + 3) • E := by
        have hle : n + 3 ≤ n + n := by dsimp [n]; omega
        apply Submodule.smul_mono_left (Ideal.pow_le_pow_right hle)
        rw [pow_add]
        exact wordIdeal_mul_mem S _ _ h₁ h₂
      rw [hV, hsum']
      convert Submodule.add_mem _ hrem hprod using 1
      noncomm_ring
  have hcx : x ^ 2 * c = x ^ (r + 2) * y ^ s := by
    rw [pow_add]
    dsimp [c]
    ac_rfl
  have hcy : y ^ 2 * c = x ^ r * y ^ (s + 2) := by
    rw [pow_add]
    dsimp [c]
    ac_rfl
  have hnx : n + 3 = r + 2 + s + 2 := by dsimp [n]; omega
  have hny : n + 3 = r + (s + 2) + 2 := by dsimp [n]; omega
  exact ⟨by simpa only [hcx, hnx] using hstep H x (Or.inl rfl) htH hx,
    by simpa only [hcy, hny] using hstep G y (Or.inr rfl) htG hy⟩

end PartitionParityEtaPowers.Trace
