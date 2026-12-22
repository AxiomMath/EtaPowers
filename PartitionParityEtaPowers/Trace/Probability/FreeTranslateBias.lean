/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Logic.Equiv.Prod
import PartitionParityEtaPowers.Trace.Probability.AffineBilinearBias

/-! # Bilinear bias for weights invariant under translations -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Trace

/-- For translation-invariant weights, the absolute bilinear sign mean is at most the
reciprocal of the restricted image size. This gives the bias bound in `cor:cosetlaw`. -/
@[blueprint "lem_trace_free_translate_bias"]
theorem freeTranslate_bias {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod 2) X] [Module (ZMod 2) Y] [Fintype X] [Fintype Y]
    (J : Submodule (ZMod 2) X) (K : Submodule (ZMod 2) Y) (w : X → ℝ) (v : Y → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y) (hw' : ∑ x, w x = 1) (hv' : ∑ y, v y = 1)
    (hwJ : ∀ (x : X) (u : J), w (x + u) = w x) (hvK : ∀ (y : Y) (z : K), v (y + z) = v y)
    (B : X →ₗ[ZMod 2] Module.Dual (ZMod 2) Y) :
    |∑ x : X, ∑ y : Y, w x * v y * (-1 : ℝ) ^ (B x y).val| ≤
      ((2 : ℝ) ^ Module.finrank (ZMod 2) (K.dualRestrict.comp (B.domRestrict J)).range)⁻¹ := by
  classical
  let weight (p : X × Y) : ℝ := w p.1 * v p.2
  let sign (p : X × Y) (q : J × K) : ℝ := (-1 : ℝ) ^ (B (p.1 + q.1) (p.2 + q.2)).val
  let mean := ∑ p : X × Y, weight p * (-1 : ℝ) ^ (B p.1 p.2).val
  let count := (Fintype.card (J × K) : ℝ)
  let avg (p : X × Y) := (∑ q : J × K, sign p q) / count
  let A := K.dualRestrict.comp (B.domRestrict J)
  let bias := ((2 : ℝ) ^ Module.finrank (ZMod 2) A.range)⁻¹
  have hcount : count ≠ 0 := by
    dsimp only [count]
    exact_mod_cast Fintype.card_ne_zero
  -- Every translation of the pairing has the same weighted mean.
  have htranslate (q : J × K) : ∑ p : X × Y, weight p * sign p q = mean := by
    let e := (Equiv.addRight (q.1 : X)).prodCongr (Equiv.addRight (q.2 : Y))
    calc
      _ = ∑ p : X × Y, weight (e p) * (-1 : ℝ) ^ (B (e p).1 (e p).2).val := by
        apply Finset.sum_congr rfl
        intro p _
        change (w p.1 * v p.2) * sign p q = (w (p.1 + q.1) * v (p.2 + q.2)) * sign p q
        rw [hwJ, hvK]
      _ = mean := e.sum_comp (fun p ↦ weight p * (-1 : ℝ) ^ (B p.1 p.2).val)
  have hmean : ∑ p : X × Y, weight p * avg p = mean := by
    calc
      _ = (∑ p : X × Y, ∑ q : J × K, weight p * sign p q) / count := by
        simp_rw [avg, ← mul_div_assoc, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      _ = mean := by
        rw [Finset.sum_comm]
        simp only [htranslate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change count * mean / count = mean
        rw [mul_comm, mul_div_cancel_right₀ _ hcount]
  -- The direction variables see the restricted bilinear form and two linear terms.
  have habs (p : X × Y) : |avg p| ≤ bias := by
    let ℓ₁ : Module.Dual (ZMod 2) J := (B.flip p.2).domRestrict J
    let ℓ₂ : Module.Dual (ZMod 2) K := (B p.1).domRestrict K
    have havg : avg p = (∑ u : J, ∑ z : K, (-1 : ℝ) ^
        (A u z + ℓ₁ u + ℓ₂ z + B p.1 p.2).val) / ((Fintype.card J : ℝ) * Fintype.card K) := by
      dsimp only [avg, count]
      rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro z _
      change (-1 : ℝ) ^ (B (p.1 + u) (p.2 + z)).val =
        (-1 : ℝ) ^ (B u z + B u p.2 + B p.1 z + B p.1 p.2).val
      simp only [map_add, LinearMap.add_apply]
      ac_rfl
    have ha := affineBilinear_bias A ℓ₁ ℓ₂ (B p.1 p.2)
    have hb : 0 ≤ bias := inv_nonneg.mpr (pow_nonneg zero_le_two _)
    rw [havg]
    rcases ha with h | h | h
    · rw [h, abs_zero]
      exact hb
    · rw [h, abs_of_nonneg hb]
    · rw [h, abs_neg, abs_of_nonneg hb]
  rw [← Fintype.sum_prod_type (fun p : X × Y ↦ weight p * (-1 : ℝ) ^ (B p.1 p.2).val)]
  change |mean| ≤ bias
  rw [← hmean]
  calc
    _ ≤ ∑ p : X × Y, |weight p * avg p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : X × Y, weight p * bias := by
      apply Finset.sum_le_sum
      intro p _
      have hp : 0 ≤ weight p := mul_nonneg (hw p.1) (hv p.2)
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (habs p) hp
    _ = bias := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      change (∑ x : X, ∑ y : Y, w x * v y) * bias = bias
      rw [← Fintype.sum_mul_sum w v, hw', hv', mul_one, one_mul]

end PartitionParityEtaPowers.Trace
