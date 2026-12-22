/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finset.Prod
public import Mathlib.NumberTheory.Divisors
public import PartitionParityEtaPowers.PatternCounts
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Uniform.Recovery
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Defs
import PartitionParityEtaPowers.Uniform.LargeDivisors

/-! # Bounding the multiplicity of a recoverable argument -/

public section

namespace PartitionParityEtaPowers

private theorem mem_shiftIntervalPrimes_iff {Y : ℝ} {p : ℕ} (hY : 0 ≤ Y) :
    p ∈ shiftIntervalPrimes Y ↔ p.Prime ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y := by
  rw [shiftIntervalPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (mul_nonneg zero_le_two hY)]
  exact ⟨fun ⟨⟨hl, hu⟩, hp⟩ ↦ ⟨hp, hl, hu⟩, fun ⟨hp, hl, hu⟩ ↦ ⟨⟨hl, hu⟩, hp⟩⟩

open Classical in
/-- `prop:count`: the fibre over one argument, counting ordered prime pairs in one orientation. -/
@[blueprint "lem_uniform_good_fibre"]
theorem card_recoverable_primePairs_le {d s c n H : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hc : 0 < c) (hn : 0 < n) (I : Finset ℕ) (hI : I ⊆ Finset.Icc 1 H)
    {Y L : ℝ} (hY : 1 < Y) (hsize : (n : ℝ) < Y ^ 3) (hL : 0 ≤ L)
    (hπ : ∀ j ∈ I, ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ 2 * H * s * Y →
      (shiftedSquarePrimeCount (j * s) w c Y : ℝ) ≤ L) :
    (((shiftIntervalPrimes Y ×ˢ shiftIntervalPrimes Y).filter (fun pq ↦
      ∃ j ∈ I, RecoverableShift d s c j n pq.1 pq.2)).card : ℝ) ≤
        2 * (d.divisors.card : ℝ) * I.card * L := by
  let P := n.primeFactors.filter (fun p : ℕ ↦ Y ≤ (p : ℝ))
  have hP : P.card ≤ 2 := card_large_primeFactors_le (k := 2) hn hY hsize
  -- Index the fibres by the recovered prime, the divisor, and the multiplier.
  let T := (P ×ˢ d.divisors) ×ˢ I
  let W (pe : ℕ × ℕ) := n * pe.2 ^ 2 / (d * pe.1)
  let Q (j w : ℕ) := (shiftIntervalPrimes Y).filter fun q ↦
    ∃ u : ℕ, 0 < u ∧ j * s * q = w + c ^ 2 * u ^ 2
  let F (t : (ℕ × ℕ) × ℕ) :=
    if n * t.1.2 ^ 2 = d * t.1.1 * W t.1 ∧ 1 ≤ W t.1 ∧ (W t.1 : ℝ) ≤ 2 * H * s * Y then
      ({t.1.1} : Finset ℕ) ×ˢ Q t.2 (W t.1)
    else ∅
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY.le
  have hQ (j w : ℕ) : (Q j w).card = shiftedSquarePrimeCount (j * s) w c Y := by
    have hset : (Q j w : Set ℕ) = {r : ℕ | r.Prime ∧ Y ≤ r ∧ (r : ℝ) ≤ 2 * Y ∧
        ∃ u : ℕ, 0 < u ∧ (j * s) * r = w + c ^ 2 * u ^ 2} := by
      ext r
      simp only [Q, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq,
        mem_shiftIntervalPrimes_iff hY₀, and_assoc]
    rw [shiftedSquarePrimeCount, ← hset, Set.ncard_coe_finset]
  have hF (t : (ℕ × ℕ) × ℕ) (ht : t ∈ T) : ((F t).card : ℝ) ≤ L := by
    have hj : t.2 ∈ I := (Finset.mem_product.mp ht).2
    dsimp only [F]
    split
    · rename_i hw
      simpa only [Finset.card_product, Finset.card_singleton, one_mul, hQ] using
        hπ t.2 hj (W t.1) hw.2.1 hw.2.2
    · simpa using hL
  let A := (shiftIntervalPrimes Y ×ˢ shiftIntervalPrimes Y).filter fun pq ↦
    ∃ j ∈ I, RecoverableShift d s c j n pq.1 pq.2
  have hcover : A ⊆ T.biUnion F := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hpq, j, hj, hrec⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨hprime, hpY, _⟩ := (mem_shiftIntervalPrimes_iff hY₀).mp hp
    have hqY := ((mem_shiftIntervalPrimes_iff hY₀).mp hq).2.2
    obtain ⟨w, e, u, hw, _, hu, hshift, hnot, he, heq⟩ := hrec
    -- The first prime cannot divide the common divisor, so it divides the argument instead.
    have hpe : ¬p ∣ e := fun h ↦ hnot (h.trans (he.trans (Nat.gcd_dvd_right _ _)))
    have hed : e ∣ d := ((hprime.coprime_iff_not_dvd.mpr hpe).symm.dvd_mul_right).mp
      (he.trans (Nat.gcd_dvd_left _ _))
    have hpn : p ∣ n := by
      have hprod : p ∣ n * e ^ 2 := by
        rw [heq, mul_comm d p, mul_assoc]
        exact dvd_mul_right p _
      exact (hprime.dvd_mul.mp hprod).resolve_right fun h ↦ hpe (hprime.dvd_of_dvd_pow h)
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hprime.mem_primeFactors hpn hn.ne', hpY⟩
    have heD : e ∈ d.divisors := Nat.mem_divisors.mpr ⟨hed, hd.ne'⟩
    have hW : W (p, e) = w := by
      change n * e ^ 2 / (d * p) = w
      rw [heq, mul_div_cancel_left₀ _ (Nat.mul_pos hd hprime.pos).ne']
    have hjH : (j : ℝ) ≤ H := Nat.cast_le.mpr (Finset.mem_Icc.mp (hI hj)).2
    have hwlt : w < j * s * q := by
      rw [hshift]
      exact lt_add_of_pos_right _ (Nat.mul_pos (pow_pos hc _) (pow_pos hu _))
    have hs₀ : 0 ≤ (s : ℝ) := (Nat.cast_pos.mpr hs).le
    have hwY : (w : ℝ) ≤ 2 * H * s * Y := calc
      (w : ℝ) ≤ (j : ℝ) * s * q := by exact_mod_cast hwlt.le
      _ ≤ (H : ℝ) * s * (2 * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hjH hs₀) hqY
          (Nat.cast_nonneg q) (mul_nonneg (Nat.cast_nonneg H) hs₀)
      _ = _ := by ac_rfl
    refine Finset.mem_biUnion.mpr ⟨((p, e), j),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hpP, heD⟩, hj⟩, ?_⟩
    change (p, q) ∈ if n * e ^ 2 = d * p * W (p, e) ∧
        1 ≤ W (p, e) ∧ (W (p, e) : ℝ) ≤ 2 * H * s * Y then
      ({p} : Finset ℕ) ×ˢ Q j (W (p, e)) else ∅
    rw [hW, ite_eq_left ⟨heq, hw, hwY⟩]
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_filter.mpr ⟨hq, u, hu, hshift⟩⟩
  calc
    (A.card : ℝ) ≤ ((T.biUnion F).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ t ∈ T, ((F t).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, L := Finset.sum_le_sum hF
    _ = (T.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      dsimp only [T]
      rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
      have hP' : (P.card : ℝ) ≤ 2 := by exact_mod_cast hP
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hP' (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hL

end PartitionParityEtaPowers
