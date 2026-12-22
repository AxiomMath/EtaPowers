/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.CharP.Defs
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Trace relations for group images

The quadratic trace relation and its polarization in the ordinary trace algebra.
-/

public section

open scoped MonoidAlgebra

namespace PartitionParityEtaPowers.Trace

/-- The trace identities used in `lem:words`: the inverse relation and its polarization
hold in the trace algebra, and the descended trace recovers the trace on group elements. -/
@[blueprint "lem_trace_ch"]
theorem trace_algebra_relations {Γ A : Type*} [Group Γ] [CommRing A] [CharP A 2]
    (t : GroupTrace Γ A) :
    (∀ a : Γ, t.groupImage a + t.groupImage a⁻¹ = t a • (1 : t.TraceAlgebra)) ∧
    (∀ a b : Γ, t.groupImage a * t.groupImage b + t.groupImage b * t.groupImage a =
      t a • t.groupImage b + t b • t.groupImage a +
        (t (a * b) + t a * t b) • (1 : t.TraceAlgebra)) ∧
    (∀ a : Γ, t.quotientTrace (t.groupImage a) = t a) := by
  have htrace (g : Γ) : t.linearTrace (MonoidAlgebra.of A Γ g) = t g := by
    change Finsupp.linearCombination A t.toFun (Finsupp.single g 1) = t g
    rw [Finsupp.linearCombination_single, one_smul]
  have hquad (a : Γ) :
      t.groupImage a + t.groupImage a⁻¹ = t a • (1 : t.TraceAlgebra) := by
    let b : A[Γ] := MonoidAlgebra.of A Γ a + MonoidAlgebra.of A Γ a⁻¹ - t a • 1
    have hb : b ∈ t.traceRadical := by
      change ∀ d : A[Γ], t.linearTrace (b * d) = 0
      intro d
      induction d using MonoidAlgebra.induction_on with
      | of g =>
        simp only [b, sub_mul, add_mul, smul_mul_assoc, one_mul,
          ← map_mul (MonoidAlgebra.of A Γ), map_sub, map_add, map_smul, htrace, smul_eq_mul,
          t.skein, sub_self]
      | add d e hd he => simp only [mul_add, map_add, hd, he, add_zero]
      | smul r d hd => simp only [mul_smul_comm, map_smul, hd, smul_zero]
    let q := Ideal.Quotient.mkₐ A t.traceRadical
    have hq : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    apply sub_eq_zero.mp
    change q (MonoidAlgebra.of A Γ a) + q (MonoidAlgebra.of A Γ a⁻¹) - t a • 1 = 0
    simpa only [b, map_sub, map_add, map_smul, map_one] using hq
  -- Additive negation is trivial by scalar multiplication, even if the quotient is zero.
  have hneg (z : t.TraceAlgebra) : -z = z := by
    rw [← one_smul A z, ← neg_smul, CharTwo.neg_eq]
  have hinv (a : Γ) : t.groupImage a⁻¹ = t.groupImage a + t a • (1 : t.TraceAlgebra) := by
    simpa only [sub_eq_add_neg, hneg, add_comm] using eq_sub_of_add_eq' (hquad a)
  refine ⟨hquad, ?_, ?_⟩
  · intro a b
    have h := hquad (a * b)
    rw [mul_inv_rev, map_mul, map_mul, hinv b, hinv a] at h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul] at h
    have hsum :
        (t.groupImage a * t.groupImage b + t.groupImage b * t.groupImage a) +
          (t b • t.groupImage a + t a • t.groupImage b + (t a * t b) • (1 : t.TraceAlgebra)) =
          t (a * b) • (1 : t.TraceAlgebra) := by
      simpa only [add_assoc] using h
    rw [eq_sub_of_add_eq hsum, sub_eq_add_neg, hneg, add_smul,
      add_left_comm (t (a * b) • (1 : t.TraceAlgebra)),
      add_comm (t b • t.groupImage a) (t a • t.groupImage b)]
  · intro a
    change t.linearTrace (MonoidAlgebra.of A Γ a) = t a
    exact htrace a

end PartitionParityEtaPowers.Trace
