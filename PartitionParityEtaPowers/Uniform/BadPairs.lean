/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF
import PartitionParityEtaPowers.Uniform.LargeDivisors

/-! # Deleting pairs whose first prime cancels -/

public section

namespace PartitionParityEtaPowers

open Classical in
/-- `prop:count`: uniform deletion bound in one orientation, with no sign restrictions needed. -/
@[blueprint "lem_uniform_bad_pairs"]
theorem card_canceling_primePairs_le (s : ℕ) (hs : 0 < s) (I : Finset ℕ) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∀ c : ℕ, 0 < c →
      (((shiftIntervalPrimes Y ×ˢ shiftIntervalPrimes Y).filter (fun pq ↦
        ∃ j ∈ I, ∃ u w : ℕ, 0 < u ∧ 0 < w ∧
          j * s * pq.2 = w + c ^ 2 * u ^ 2 ∧ pq.1 ∣ w)).card : ℝ) ≤
          C * Y ^ (3 / 2 : ℝ) / c := by
  classical
  let H : ℕ := I.sup id + 1
  let A : ℝ := 2 * H * s
  have hH : 0 < H := Nat.succ_pos _
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * ((I.card : ℝ) + 1) * Real.sqrt A, A + 1, by positivity, by positivity, ?_⟩
  intro Y hY c hc
  have hY₁ : 1 < Y := by linarith
  have hYpos : 0 < Y := zero_lt_one.trans hY₁
  have hAY : A < Y := by linarith
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  let P := shiftIntervalPrimes Y
  let U : ℝ := Real.sqrt (A * Y) / c
  let roots := Finset.Icc 1 ⌊U⌋₊
  let triples := P ×ˢ (I ×ˢ roots)
  let value (t : ℕ × ℕ × ℕ) := t.2.1 * s * t.1 - c ^ 2 * t.2.2 ^ 2
  let valid := triples.filter fun t ↦ 0 < value t
  let fibre (t : ℕ × ℕ × ℕ) :=
    ((value t).primeFactors.filter (fun p : ℕ ↦ Y ≤ (p : ℝ))).image fun p ↦ (p, t.1)
  let bad := (P ×ˢ P).filter (fun pq ↦ ∃ j ∈ I, ∃ u w : ℕ, 0 < u ∧ 0 < w ∧
    j * s * pq.2 = w + c ^ 2 * u ^ 2 ∧ pq.1 ∣ w)
  change (bad.card : ℝ) ≤ _
  have hmem {q : ℕ} (hq : q ∈ P) : q.Prime ∧ Y ≤ (q : ℝ) ∧ q ≤ ⌊2 * Y⌋₊ := by
    obtain ⟨hq', hprime⟩ := Finset.mem_filter.mp hq
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hq'
    exact ⟨hprime, Nat.ceil_le.mp hl, hr⟩
  have hsize (q : ℕ) (hq : q ∈ P) (j : ℕ) (hj : j ∈ I) :
      (j : ℝ) * s * q ≤ A * Y := by
    have hjmax : j ≤ I.sup id := Finset.sup_le_iff.mp (le_rfl : I.sup id ≤ I.sup id) j hj
    have hjH : (j : ℝ) ≤ H := by exact_mod_cast hjmax.trans (Nat.le_succ _)
    have hqR : (q : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (hmem hq).2.2).trans (Nat.floor_le (by positivity))
    calc
      (j : ℝ) * s * q ≤ ((H : ℝ) * s) * (2 * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hjH (by positivity)) hqR
          (by positivity) (by positivity)
      _ = A * Y := by dsimp [A]; ring
  -- Each bad pair is covered by a triple consisting of its second prime, shift and root.
  have hcover : bad ⊆ valid.biUnion fibre := by
    intro pq hpq
    obtain ⟨hpq, j, hj, u, w, hu, hw, heq, hdvd⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    have heqR : (j : ℝ) * s * pq.2 = (w : ℝ) + (c : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
      exact_mod_cast heq
    have huU : (u : ℝ) ≤ U := by
      apply (le_div_iff₀ hcR).mpr
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      calc
        ((u : ℝ) * c) ^ 2 = (c : ℝ) ^ 2 * (u : ℝ) ^ 2 := by ring
        _ ≤ (j : ℝ) * s * pq.2 := heqR.symm ▸ le_add_of_nonneg_left (by positivity)
        _ ≤ A * Y := hsize pq.2 hq j hj
    have hvalue : value (pq.2, j, u) = w := by simp [value, heq]
    refine Finset.mem_biUnion.mpr ⟨(pq.2, j, u), ?_, ?_⟩
    · have huRoots : u ∈ roots := Finset.mem_Icc.mpr ⟨hu, Nat.le_floor huU⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hq, Finset.mem_product.mpr ⟨hj, huRoots⟩⟩, hvalue.symm ▸ hw⟩
    · refine Finset.mem_image.mpr ⟨pq.1, Finset.mem_filter.mpr ⟨?_, (hmem hp).2.1⟩, rfl⟩
      rw [hvalue]
      exact (hmem hp).1.mem_primeFactors hdvd hw.ne'
  -- The positive remainder determined by a triple is below Y², so it has at most one large prime.
  have hfibre (t : ℕ × ℕ × ℕ) (ht : t ∈ valid) : (fibre t).card ≤ 1 := by
    obtain ⟨ht', htpos⟩ := Finset.mem_filter.mp ht
    obtain ⟨hq, hjU⟩ := Finset.mem_product.mp ht'
    have hj := (Finset.mem_product.mp hjU).1
    have hv : (value t : ℝ) ≤ (t.2.1 : ℝ) * s * t.1 := by
      exact_mod_cast (Nat.sub_le (t.2.1 * s * t.1) (c ^ 2 * t.2.2 ^ 2))
    have hvY : (value t : ℝ) < Y ^ ((1 : ℕ) + 1) := calc
      (value t : ℝ) ≤ A * Y := hv.trans (hsize t.1 hq t.2.1 hj)
      _ < Y * Y := mul_lt_mul_of_pos_right hAY hYpos
      _ = Y ^ ((1 : ℕ) + 1) := (pow_two Y).symm
    exact Finset.card_image_le.trans (card_large_primeFactors_le htpos hY₁ hvY)
  have hcount : bad.card ≤ triples.card := calc
    bad.card ≤ (valid.biUnion fibre).card := Finset.card_le_card hcover
    _ ≤ valid.card := by simpa using Finset.card_biUnion_le_card_mul valid fibre 1 hfibre
    _ ≤ triples.card := Finset.card_filter_le _ _
  have hP : (P.card : ℝ) ≤ 2 * Y := by
    have hsub : P ⊆ Finset.Icc 1 ⌊2 * Y⌋₊ := by
      intro q hq
      exact Finset.mem_Icc.mpr ⟨(hmem hq).1.pos, (hmem hq).2.2⟩
    have hcard : P.card ≤ ⌊2 * Y⌋₊ := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
  have hroots : (roots.card : ℝ) ≤ U := by
    simpa [roots, Nat.card_Icc] using Nat.floor_le (show 0 ≤ U by dsimp [U]; positivity)
  calc
    (bad.card : ℝ) ≤ (P.card : ℝ) * ((I.card : ℝ) * roots.card) := by
      simpa only [triples, Finset.card_product, Nat.cast_mul] using (Nat.cast_le.mpr hcount :
        (bad.card : ℝ) ≤ triples.card)
    _ ≤ (2 * Y) * (((I.card : ℝ) + 1) * U) :=
      mul_le_mul hP (mul_le_mul (by linarith) hroots (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = 2 * ((I.card : ℝ) + 1) * Real.sqrt A * Y ^ (3 / 2 : ℝ) / c := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hYpos, Real.rpow_one]
      dsimp [U]
      rw [Real.sqrt_mul hA.le, Real.sqrt_eq_rpow Y]
      ring

end PartitionParityEtaPowers
