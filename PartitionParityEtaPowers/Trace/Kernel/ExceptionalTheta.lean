/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Theta coefficients of the exceptional powers -/

public section

namespace PartitionParityEtaPowers.Trace

open scoped BigOperators

open scoped Classical in
private lemma coeff_etaSeries_twoPow (d i : ℕ) :
    PowerSeries.coeff i (etaSeries ^ (2 ^ d)) =
      if ∃ u : ℕ, u.Coprime 6 ∧ 2 ^ d * u ^ 2 = i then 1 else 0 := by
  classical
  rw [← PowerSeries.map_iterateFrobenius_expand (hp := (by decide : (2 : ℕ) ≠ 0)),
    PowerSeries.coeff_map, iterateFrobenius_def, ZMod.pow_card_pow]
  by_cases hi : (2 : ℕ) ^ d ∣ i
  · obtain ⟨m, rfl⟩ := hi
    rw [PowerSeries.coeff_expand_mul, etaSeries, PowerSeries.coeff_mk]
    have hs : m.sqrt ^ 2 = m ∧ m.sqrt.Coprime 6 ↔
        ∃ u : ℕ, u.Coprime 6 ∧ 2 ^ d * u ^ 2 = 2 ^ d * m := by
      constructor
      · rintro ⟨hm, hc⟩
        exact ⟨m.sqrt, hc, congrArg (fun x : ℕ ↦ 2 ^ d * x) hm⟩
      · rintro ⟨u, hu, he⟩
        have he' : u ^ 2 = m := mul_left_cancel₀ (pow_ne_zero d (by decide)) he
        rw [← he', Nat.sqrt_eq']
        exact ⟨rfl, hu⟩
    simp only [hs]
  · rw [PowerSeries.coeff_expand, ite_eq_right hi, ite_eq_right]
    rintro ⟨u, _, rfl⟩
    exact hi ⟨u ^ 2, rfl⟩

/-- The Frobenius theta coefficient formula used in `eq:thetaker` and `lem:kerthirteen`. -/
@[blueprint "lem_trace_exceptional_theta"]
theorem etaCoeff_twoPow_add_three (hJacobi : Inputs.EtaJacobiCube) (d n : ℕ) :
    etaCoeff (2 ^ d + 3) n =
      (((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter fun uv : ℕ × ℕ ↦
        uv.1.Coprime 6 ∧ Odd uv.2 ∧ 2 ^ d * uv.1 ^ 2 + 3 * uv.2 ^ 2 = n).card := by
  classical
  let A (i : ℕ) := ∃ u : ℕ, u.Coprime 6 ∧ 2 ^ d * u ^ 2 = i
  let B (j : ℕ) := ∃ v : ℕ, Odd v ∧ j = 3 * v ^ 2
  have hleft (i : ℕ) : PowerSeries.coeff i (etaSeries ^ (2 ^ d)) = if A i then 1 else 0 :=
    coeff_etaSeries_twoPow d i
  have hright (j : ℕ) : PowerSeries.coeff j (etaSeries ^ 3) = if B j then 1 else 0 := by
    unfold Inputs.EtaJacobiCube at hJacobi
    rw [hJacobi, PowerSeries.coeff_mk]
  rw [etaCoeff, pow_add, PowerSeries.coeff_mul]
  calc
    _ = ∑ ij ∈ Finset.antidiagonal n, if A ij.1 ∧ B ij.2 then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro ij _
      rw [hleft, hright]
      by_cases ha : A ij.1 <;> by_cases hb : B ij.2 <;> simp [ha, hb]
    _ = ((Finset.antidiagonal n).filter fun ij ↦ A ij.1 ∧ B ij.2).card := Finset.sum_boole _ _
    _ = _ := by
      congr 1
      symm
      refine Finset.card_bij (fun uv _ ↦ (2 ^ d * uv.1 ^ 2, 3 * uv.2 ^ 2)) ?_ ?_ ?_
      · intro uv huv
        obtain ⟨_, hu, hv, hn⟩ := Finset.mem_filter.mp huv
        exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hn,
          ⟨uv.1, hu, rfl⟩, ⟨uv.2, hv, rfl⟩⟩
      · intro x _ y _ h
        have square_injective {a u v : ℕ} (ha : a ≠ 0) (he : a * u ^ 2 = a * v ^ 2) : u = v := by
          simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt (mul_left_cancel₀ ha he)
        exact Prod.ext (square_injective (pow_ne_zero d (by decide)) (congrArg Prod.fst h))
          (square_injective (by decide) (congrArg Prod.snd h))
      · intro ij hij
        obtain ⟨hij, ⟨u, hu, he₁⟩, ⟨v, hv, he₂⟩⟩ := Finset.mem_filter.mp hij
        have hn : 2 ^ d * u ^ 2 + 3 * v ^ 2 = n := by
          rw [he₁, ← he₂]
          exact Finset.mem_antidiagonal.mp hij
        have hu₀ : 0 < u := by
          apply Nat.pos_of_ne_zero
          rintro rfl
          exact (show ¬ (0 : ℕ).Coprime 6 from by decide) hu
        have hv₀ : 0 < v := by
          obtain ⟨j, hj⟩ := hv
          omega
        have hu_le : u ≤ 2 ^ d * u ^ 2 := by
          rw [pow_two]
          exact (Nat.le_mul_of_pos_right u hu₀).trans
            (Nat.le_mul_of_pos_left _ (pow_pos (show 0 < (2 : ℕ) by decide) d))
        have hv_le : v ≤ 3 * v ^ 2 := by
          rw [pow_two]
          exact (Nat.le_mul_of_pos_right v hv₀).trans
            (Nat.le_mul_of_pos_left _ (show 0 < (3 : ℕ) by decide))
        have hmem : (u, v) ∈ (Finset.Icc 1 n).product (Finset.Icc 1 n) :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu₀, by omega⟩,
            Finset.mem_Icc.mpr ⟨hv₀, by omega⟩⟩
        exact ⟨(u, v), Finset.mem_filter.mpr ⟨hmem, hu, hv, hn⟩, Prod.ext he₁ he₂.symm⟩

end PartitionParityEtaPowers.Trace
