/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finset.Lattice.Fold
public import PartitionParityEtaPowers.Counts
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-! # Counting by a finite collection of dilations -/

public section

namespace PartitionParityEtaPowers

/-- A positive multiplier is recoverable up to its finitely many choices (`lem:dom`). -/
@[blueprint "lem_finite_multipliers"]
theorem countUpTo_le_card_mul_countUpTo (P Q : ℕ → Prop) (V : Finset ℕ)
    (h : ∀ n, P n → ∃ v ∈ V, 0 < v ∧ Q (v * n)) (X : ℝ) (hX : 0 ≤ X) :
    countUpTo P X ≤ V.card * countUpTo Q ((↑(V.sup id : ℕ) : ℝ) * X) := by
  classical
  let Y : ℝ := (↑(V.sup id) : ℝ) * X
  let S : Set ℕ := {n | (n : ℝ) ≤ X ∧ P n}
  let T : Set ℕ := {n | (n : ℝ) ≤ Y ∧ Q n}
  change S.ncard ≤ V.card * T.ncard
  obtain ⟨N, hN⟩ := exists_nat_ge Y
  have hT : T.Finite := (Set.finite_Iic N).subset fun n hn ↦ Nat.cast_le.mp (hn.1.trans hN)
  choose v hV hv hQ using h
  let F (n : ℕ) : ℕ × ℕ := if hn : P n then (v n hn, v n hn * n) else (0, 0)
  have hmaps : Set.MapsTo F S ((V : Set ℕ) ×ˢ T) := by
    intro n hn
    have hp : P n := hn.2
    simp only [F, dite_eq_left hp, Set.mem_prod, Finset.mem_coe]
    refine ⟨hV n hp, ?_, hQ n hp⟩
    push_cast
    calc
      (v n hp : ℝ) * n ≤ (v n hp : ℝ) * X := mul_le_mul_of_nonneg_left hn.1 (Nat.cast_nonneg _)
      _ ≤ Y := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.le_sup (f := id) (hV n hp))) hX
  have hinj : Set.InjOn F S := by
    intro n hn m hm heq
    have hp : P n := hn.2
    have hq : P m := hm.2
    simp only [F, dite_eq_left hp, dite_eq_left hq, Prod.mk.injEq] at heq
    exact Nat.eq_of_mul_eq_mul_left (hv n hp) (by simpa only [← heq.1] using heq.2)
  simpa only [Set.ncard_prod, Set.ncard_coe_finset] using
    Set.ncard_le_ncard_of_injOn F hmaps hinj (V.finite_toSet.prod hT)

end PartitionParityEtaPowers
