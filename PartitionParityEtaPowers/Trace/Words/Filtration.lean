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
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import PartitionParityEtaPowers.Trace.Words.CH

/-!
# The filtration on the word algebra

Bracket operations with the two generators raise the ideal filtration.
-/

public section

namespace PartitionParityEtaPowers.Trace

private theorem ideal_smul_mul_closed {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (E : Subalgebra R S) (m : Ideal R) {a b : S} (ha : a ∈ m • E.toSubmodule) (hb : b ∈ E) :
    a * b ∈ m • E.toSubmodule ∧ b * a ∈ m • E.toSubmodule := by
  refine Submodule.smul_induction_on ha
    (p := fun z ↦ z * b ∈ m • E.toSubmodule ∧ b * z ∈ m • E.toSubmodule) ?_ ?_
  · intro r hr z hz
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨Submodule.smul_mem_smul hr (E.mul_mem hz hb),
      Submodule.smul_mem_smul hr (E.mul_mem hb hz)⟩
  · rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    rw [add_mul, mul_add]
    exact ⟨Submodule.add_mem _ hu hv, Submodule.add_mem _ hu' hv'⟩

-- The Leibniz identity lets us check commutativity with `w` modulo `m • E` on the
-- generators, without constructing the quotient. The commutator is then `R`-linear.
private theorem commutator_mem_succ {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (m : Ideal R) (s : Set S) (w : S)
    (hgen : ∀ z ∈ s, w * z - z * w ∈ m • (Algebra.adjoin R s).toSubmodule)
    (j : ℕ) (B : S) (hB : B ∈ m ^ j • (Algebra.adjoin R s).toSubmodule) :
    w * B - B * w ∈ m ^ (j + 1) • (Algebra.adjoin R s).toSubmodule := by
  let E := Algebra.adjoin R s
  have hbase (z : S) (hz : z ∈ E) : w * z - z * w ∈ m • E.toSubmodule := by
    refine Algebra.adjoin_induction (p := fun z _ ↦ w * z - z * w ∈ m • E.toSubmodule)
      hgen ?_ ?_ ?_ hz
    · intro r
      rw [Algebra.commutes r w, sub_self]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ ha hb
    · intro a b ha hb ha' hb'
      rw [show w * (a * b) - (a * b) * w = (w * a - a * w) * b + a * (w * b - b * w) by
        noncomm_ring]
      exact Submodule.add_mem _ (ideal_smul_mul_closed E m ha' hb).1
        (ideal_smul_mul_closed E m hb' ha).2
  refine Submodule.smul_induction_on hB
    (p := fun z ↦ w * z - z * w ∈ m ^ (j + 1) • E.toSubmodule) ?_ ?_
  · intro r hr z hz
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, pow_succ, Submodule.mul_smul]
    exact Submodule.smul_mem_smul hr (hbase z hz)
  · intro a b ha hb
    rw [mul_add, add_mul, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb

private theorem bracket_double {A S : Type*} [CommRing A] [Ring S] [Algebra A S]
    (hdouble : ∀ z : S, z + z = 0) (p q : S) (a : A) (hp : p * p = 1 + a • p) :
    p * (p * q + q * p) + (p * q + q * p) * p = a • (p * q + q * p) := by
  calc
    _ = (p * p) * q + q * (p * p) + (p * q * p + p * q * p) := by noncomm_ring
    _ = (p * p) * q + q * (p * p) := by rw [hdouble, add_zero]
    _ = a • (p * q + q * p) + (q + q) := by
      rw [hp]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
      abel
    _ = _ := by rw [hdouble, add_zero]

/-- The filtration used in `lem:words`: word images lie in `E`, the bracket `D` lies in
`m • E`, and bracketing with either generator acts on `D` by its trace and raises the
filtration of every element by one. -/
@[blueprint "lem_trace_word_filtration"]
theorem word_algebra_filtration {Γ R A : Type*}
    [Group Γ] [CommRing R] [CommRing A] [Algebra R A] [CharP A 2]
    (t : GroupTrace Γ A) (H G : Γ) (x y : R)
    (htH : t H = algebraMap R A x) (htG : t G = algebraMap R A y)
    (htHG : ∃ c : R, t (H * G) = algebraMap R A (x * y * c)) :
    let E := (t.wordAlgebra R H G).toSubmodule
    let m : Ideal R := Ideal.span {x, y}
    let D := t.groupImage H * t.groupImage G + t.groupImage G * t.groupImage H
    (∀ U ∈ Subgroup.closure ({H, G} : Set Γ), t.groupImage U ∈ E) ∧
    D ∈ m • E ∧
    (∀ W : Γ, W = H ∨ W = G →
      t.groupImage W * D + D * t.groupImage W = t W • D ∧
      ∀ (j : ℕ) (B : t.TraceAlgebra), B ∈ m ^ j • E →
        t.groupImage W * B + B * t.groupImage W ∈ m ^ (j + 1) • E) := by
  intro E m D
  let P := t.groupImage H
  let Q := t.groupImage G
  let S := t.wordAlgebra R H G
  have hP : P ∈ S := Algebra.subset_adjoin (by simp [P])
  have hQ : Q ∈ S := Algebra.subset_adjoin (by simp [Q])
  have hx : x ∈ m := Ideal.subset_span (by simp)
  have hy : y ∈ m := Ideal.subset_span (by simp)
  have hneg (z : t.TraceAlgebra) : -z = z := by
    rw [← one_smul A z, ← neg_smul, CharTwo.neg_eq]
  have hdouble (z : t.TraceAlgebra) : z + z = 0 := by
    simpa only [hneg] using add_neg_cancel z
  obtain ⟨hrel, hpol, _⟩ := trace_algebra_relations t
  have hinv (a : Γ) : t.groupImage a⁻¹ = t.groupImage a + t a • (1 : t.TraceAlgebra) := by
    simpa only [sub_eq_add_neg, hneg, add_comm] using eq_sub_of_add_eq' (hrel a)
  have hsq (a : Γ) : t.groupImage a * t.groupImage a = 1 + t a • t.groupImage a := by
    have h := congrArg (fun z ↦ z * t.groupImage a) (hrel a)
    simp only [add_mul, ← map_mul (t.groupImage) a⁻¹ a, inv_mul_cancel, map_one,
      smul_mul_assoc, one_mul] at h
    simpa only [sub_eq_add_neg, hneg, add_comm] using eq_sub_of_add_eq h
  have hinvH : t.groupImage H⁻¹ ∈ S := by
    rw [hinv, htH, IsScalarTower.algebraMap_smul]
    exact S.add_mem hP (S.smul_mem (S.one_mem) x)
  have hinvG : t.groupImage G⁻¹ ∈ S := by
    rw [hinv, htG, IsScalarTower.algebraMap_smul]
    exact S.add_mem hQ (S.smul_mem (S.one_mem) y)
  have hD : D ∈ m • E := by
    obtain ⟨c, hc⟩ := htHG
    have hxy : x * y ∈ m := m.mul_mem_right y hx
    have hcoeff : x * y * c + x * y ∈ m := m.add_mem (m.mul_mem_right c hxy) hxy
    have hdecomp : D = x • Q + y • P + (x * y * c + x * y) • (1 : t.TraceAlgebra) := by
      calc
        D = t H • Q + t G • P + (t (H * G) + t H * t G) • (1 : t.TraceAlgebra) := hpol H G
        _ = _ := by
          rw [htH, htG, hc, ← map_mul (algebraMap R A), ← map_add (algebraMap R A)]
          simp only [IsScalarTower.algebraMap_smul]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem_smul hx hQ) (Submodule.smul_mem_smul hy hP))
      (Submodule.smul_mem_smul hcoeff S.one_mem)
  refine ⟨?_, hD, ?_⟩
  · intro U hU
    refine Subgroup.closure_induction'' (p := fun a _ ↦ t.groupImage a ∈ S) ?_ ?_ ?_ ?_ hU
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hP
      · rwa [Set.mem_singleton_iff.mp ha]
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hinvH
      · rwa [Set.mem_singleton_iff.mp ha]
    · rw [map_one]
      exact S.one_mem
    · intro a b _ _ ha hb
      rw [map_mul]
      exact S.mul_mem ha hb
  · intro W hW
    have hDQ : Q * P + P * Q = D := add_comm _ _
    constructor
    · rcases hW with hW | hW <;> rw [hW]
      · exact bracket_double hdouble P Q (t H) (hsq H)
      · simpa only [hDQ] using bracket_double hdouble Q P (t G) (hsq G)
    · intro j B hB
      have hgen : ∀ z ∈ ({P, Q} : Set t.TraceAlgebra),
          t.groupImage W * z - z * t.groupImage W ∈ m • E := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hW with hW | hW <;> rw [hW]
        · rcases hz with rfl | rfl
          · change P * P - P * P ∈ m • E
            rw [sub_self]
            exact Submodule.zero_mem _
          · rw [sub_eq_add_neg, hneg]
            exact hD
        · rcases hz with rfl | rfl
          · change Q * P - P * Q ∈ m • E
            rwa [sub_eq_add_neg, hneg, hDQ]
          · change Q * Q - Q * Q ∈ m • E
            rw [sub_self]
            exact Submodule.zero_mem _
      have hstep : t.groupImage W * B - B * t.groupImage W ∈ m ^ (j + 1) • E :=
        commutator_mem_succ m {P, Q} (t.groupImage W) hgen j B hB
      rwa [sub_eq_add_neg, hneg] at hstep

end PartitionParityEtaPowers.Trace
