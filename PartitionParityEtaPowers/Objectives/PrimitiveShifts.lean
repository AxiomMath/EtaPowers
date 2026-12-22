/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Order.Interval.Finset.Nat
import PartitionParityEtaPowers.Shifts.Contracts.OrdinaryDilatedShift
import PartitionParityEtaPowers.Shifts.Contracts.OrdinaryShift
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveTensorSupport
import PartitionParityEtaPowers.Shifts.Faber.Dilate
import PartitionParityEtaPowers.Shifts.Faber.Normalization
import PartitionParityEtaPowers.Shifts.Primitive.GroupedShift
import PartitionParityEtaPowers.Shifts.Primitive.RootObjects

/-!
# Primitive Shifts

The statement of manuscript result `th:primshift`.
-/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers

open Shifts

noncomputable section

private abbrev swapIndex : ℕ × ℕ → ℕ × ℕ := Prod.swap

private theorem swapIndex_injective : Function.Injective swapIndex :=
  (show Function.Involutive swapIndex from Prod.swap_swap).injective

/-- Swapping the two basis indices exchanges the two divisor choices in the product.
Used in `eq:primtensor`. -/
private theorem swap_tensor_mul (V W : HeckeTensor) :
    (heckeTensorMul V W).mapDomain swapIndex =
      heckeTensorMul (V.mapDomain swapIndex) (W.mapDomain swapIndex) := by
  unfold heckeTensorMul
  simp only [Finsupp.mapDomain_sum, Finsupp.sum_mapDomain_index_inj swapIndex_injective]
  apply Finsupp.sum_congr
  intro ac _
  apply Finsupp.sum_congr
  intro bd _
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Prod.fst_swap, Prod.snd_swap,
    Prod.swap_prod_mk]
  exact Finset.sum_comm

/-- Complementing the subset of primes and interchanging the input multipliers
fix the primitive tensor under swap. Used in `eq:primtensor`. -/
private theorem swap_primitiveTensor (F S : Finset ℕ) :
    (heckeTensorCoeff F S).mapDomain swapIndex = heckeTensorCoeff F S := by
  rw [heckeTensorCoeff, swap_tensor_mul]
  congr 1
  · simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Prod.swap_prod_mk]
    have hmem (U : Finset ℕ) (_ : U ∈ S.powerset) : S \ U ∈ S.powerset :=
      Finset.mem_powerset.mpr Finset.sdiff_subset
    have hcancel (U : Finset ℕ) (hU : U ∈ S.powerset) : S \ (S \ U) = U :=
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)
    refine Finset.sum_nbij' (S \ ·) (S \ ·) hmem hmem hcancel hcancel ?_
    intro U hU
    rw [hcancel U hU]
  · simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Prod.swap_prod_mk]
    exact Finset.sum_comm

private theorem weighted_swap (D : LocalData) (f : ℕ → ℕ → ZMod 2) :
    let W := heckeTensorCoeff D.F D.S
    (∑ ac ∈ W.support, W ac * f ac.2 ac.1) = ∑ ac ∈ W.support, W ac * f ac.1 ac.2 := by
  intro W
  calc
    _ = (W.mapDomain swapIndex).sum (fun ac w ↦ w * f ac.1 ac.2) :=
      (Finsupp.sum_mapDomain_index_inj swapIndex_injective).symm
    _ = _ := by
      rw [swap_primitiveTensor D.F D.S]
      rfl

private def signedDiff (A x y : ℕ) : ℤ := (x : ℤ) - (A : ℤ) * (y : ℤ) ^ 2

private theorem signedDiff_cast (A x y : ℕ) :
    signedDiff A x y = (x : ℤ) - ((A * y ^ 2 : ℕ) : ℤ) := by
  simp only [signedDiff, Nat.cast_mul, Nat.cast_pow]

private theorem mem_bounded {A N x X y : ℕ} (hA : 0 < A) :
    y ∈ boundedShiftRoots A N x X ↔
      0 < y ∧ y.Coprime 6 ∧ A * y ^ 2 ≤ X ∧ signedDiff A x y ≠ 0 ∧
        (N : ℤ) ∣ signedDiff A x y := by
  simp only [boundedShiftRoots, Finset.mem_filter, Finset.mem_Icc, signedDiff]
  constructor
  · rintro ⟨⟨hy, _⟩, _, hcop, hb, hm, hN⟩
    exact ⟨hy, hcop, hb, hm, hN⟩
  · rintro ⟨hy, hcop, hb, hm, hN⟩
    have hy' : y ≤ A * y ^ 2 := by
      rw [pow_two]
      exact (Nat.le_mul_of_pos_right y hy).trans (Nat.le_mul_of_pos_left _ hA)
    exact ⟨⟨hy, hy'.trans hb⟩, hA, hcop, hb, hm, hN⟩

private theorem mem_positive {A x M y : ℕ} (hA : 0 < A) :
    y ∈ squareShiftRoots A x M ↔ 0 < y ∧ y.Coprime (6 * M) ∧ A * y ^ 2 < x := by
  simp only [squareShiftRoots, Finset.mem_filter, Finset.mem_Icc, Nat.le_sqrt',
    Nat.le_div_iff_mul_le hA]
  constructor
  · rintro ⟨⟨hy, _⟩, hc, hb⟩
    exact ⟨hy, hc, hb⟩
  · rintro ⟨hy, hc, hb⟩
    exact ⟨⟨hy, mul_comm A (y ^ 2) ▸ hb.le⟩, hc, hb⟩

private theorem mem_bounded_one {A x X y : ℕ} (hA : 0 < A) :
    y ∈ boundedShiftRoots A 1 x X ↔
      0 < y ∧ y.Coprime 6 ∧ A * y ^ 2 ≤ X ∧ A * y ^ 2 ≠ x := by
  rw [mem_bounded hA, signedDiff_cast]
  simp only [Nat.cast_one, one_dvd, and_true]
  have hne : (x : ℤ) - ((A * y ^ 2 : ℕ) : ℤ) ≠ 0 ↔ A * y ^ 2 ≠ x := by omega
  rw [hne]

private theorem bounded_positive_filter {A x X : ℕ} (hA : 0 < A) (hx : x ≤ X) :
    (boundedShiftRoots A 1 x X).filter (fun y ↦ A * y ^ 2 < x) = squareShiftRoots A x 1 := by
  ext y
  rw [Finset.mem_filter, mem_bounded_one hA, mem_positive hA, mul_one]
  constructor
  · rintro ⟨⟨hy, hc, _, _⟩, hl⟩
    exact ⟨hy, hc, hl⟩
  · rintro ⟨hy, hc, hl⟩
    exact ⟨⟨hy, hc, hl.le.trans hx, hl.ne⟩, hl⟩

private theorem bounded_eq_positive {A x : ℕ} (hA : 0 < A) :
    boundedShiftRoots A 1 x x = squareShiftRoots A x 1 := by
  ext y
  rw [mem_bounded_one hA, mem_positive hA, mul_one, ← lt_iff_le_and_ne]

private theorem faber_nonpositive {d : ℕ} (hd : 0 < d) {t : ℤ} (ht : t ≤ 0) :
    faberCoeff d t = if t = -(d : ℤ) then 1 else 0 :=
  ((Shifts.faberNormalization d hd).1 (faberPolynomial d)).mpr rfl t ht

private theorem pole_root {A x y : ℕ} (hA : 0 < A) (h : x = A * y ^ 2) :
    (x / A).sqrt = y := by
  rw [h, Nat.mul_div_cancel_left _ hA, Nat.sqrt_eq']

/-- The bounded list contains exactly the positive roots and the possible pole
as contributing terms. Used in `eq:primshift`. -/
private theorem signed_list_split {A d x X : ℕ} (hA : 0 < A) (hd : 0 < d) (hX : d + x ≤ X) :
    (∑ y ∈ boundedShiftRoots A 1 x X, faberCoeff d (signedDiff A x y)) =
      (∑ y ∈ squareShiftRoots A x 1, faberCoeff d (signedDiff A x y)) + shiftPolar A d x := by
  let T := boundedShiftRoots A 1 x X
  have hsplit : (∑ y ∈ T, faberCoeff d (signedDiff A x y)) = (∑ y ∈ T,
      ((if A * y ^ 2 < x then faberCoeff d (signedDiff A x y) else 0) +
      (if d + x = A * y ^ 2 then 1 else 0))) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : A * y ^ 2 < x
    · rw [ite_eq_left hy, ite_eq_right (show d + x ≠ A * y ^ 2 by omega), add_zero]
    · have ht : signedDiff A x y ≤ 0 := by rw [signedDiff_cast]; omega
      have hp : signedDiff A x y = -(d : ℤ) ↔ d + x = A * y ^ 2 := by
        rw [signedDiff_cast]; omega
      rw [ite_eq_right hy, zero_add, faber_nonpositive hd ht]
      simp only [hp]
  have hpole : (∑ y ∈ T, if d + x = A * y ^ 2 then (1 : ZMod 2) else 0) = shiftPolar A d x := by
    let w := ((d + x) / A).sqrt
    change _ = if 0 < w ∧ w.Coprime 6 ∧ d + x = A * w ^ 2 then 1 else 0
    by_cases hw : 0 < w ∧ w.Coprime 6 ∧ d + x = A * w ^ 2
    · have hm : w ∈ T := (mem_bounded_one hA).mpr ⟨hw.1, hw.2.1, by omega, by omega⟩
      rw [ite_eq_left hw, Finset.sum_eq_single_of_mem w hm, ite_eq_left hw.2.2]
      intro y _ hy
      exact ite_eq_right (fun he ↦ hy (pole_root hA he).symm)
    · rw [ite_eq_right hw]
      apply Finset.sum_eq_zero
      intro y hy
      obtain ⟨hy₁, hy₂, _, _⟩ := (mem_bounded_one hA).mp hy
      apply ite_eq_right
      intro he
      have hwy : w = y := pole_root hA he
      exact hw (hwy ▸ ⟨hy₁, hy₂, he⟩)
  rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
    bounded_positive_filter hA (show x ≤ X by omega), hpole]

private def boundedList (A N d x X : ℕ) : ZMod 2 :=
  ∑ y ∈ boundedShiftRoots A N x X, faberCoeff d (signedDiff A x y / (N : ℤ))

private def weightedList (D : LocalData) (d A N r R : ℕ) : ZMod 2 :=
  let W := heckeTensorCoeff D.F D.S
  ∑ ac ∈ W.support, W ac * boundedList A N (ac.1 * d) (ac.2 * r) (ac.2 * R)

private theorem widened_bound {a c d s P : ℕ} (hc : 0 < c) (haP : a ≤ P) :
    a * d + c * s ≤ c * (s + P * d) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm (a * d)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right d
    (haP.trans (Nat.le_mul_of_pos_left P hc))) _

private theorem ordinary_pair {A d s X : ℕ} (hA : 0 < A) (hd : 0 < d) (hs : 0 < s)
    (hpow : ∃ k : ℕ, A = 2 ^ k) (hX : d + s ≤ X) :
    boundedList A 1 d s X + boundedList A 1 s d d = shiftMatrix A d s := by
  simp only [boundedList, Nat.cast_one, Int.ediv_one]
  rw [signed_list_split hA hd hX, bounded_eq_positive hA]
  have ho := ordinaryShiftIdentity d s A hd hs hpow
  calc
    _ = ((∑ u ∈ squareShiftRoots A s 1, faberCoeff d (signedDiff A s u)) +
        (∑ v ∈ squareShiftRoots A d 1, faberCoeff s (signedDiff A d v))) +
        shiftPolar A d s := by ac_rfl
    _ = _ := by
      rw [show (∑ u ∈ squareShiftRoots A s 1, faberCoeff d (signedDiff A s u)) +
        (∑ v ∈ squareShiftRoots A d 1, faberCoeff s (signedDiff A d v)) = _ from ho,
        add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem signedDiff_div_dilated {B x M u : ℕ} (hu : u ∈ dilatedShiftRoots B x M) :
    signedDiff 1 x u / (B : ℤ) = (((x - u ^ 2) / B : ℕ) : ℤ) := by
  have hle : u ^ 2 ≤ x := by
    have h := (mem_positive Nat.one_pos).mp (Finset.mem_filter.mp hu).1
    simpa only [one_mul] using h.2.2.le
  rw [signedDiff_cast, one_mul, ← Int.natCast_sub hle, Int.natCast_ediv]

/-- Dilate the Faber index on the entire signed list. The filtration is by
integer divisibility, including for the negative coefficient at the pole. Used in `eq:primdil`. -/
private theorem signed_dilate_list {d B x X : ℕ} (hd : 0 < d) (hB : ∃ k : ℕ, B = 2 ^ k) :
    boundedList 1 1 (B * d) x X = boundedList 1 B d x X := by
  have hfilter : (boundedShiftRoots 1 1 x X).filter (fun u ↦ (B : ℤ) ∣ signedDiff 1 x u) =
      boundedShiftRoots 1 B x X := by
    ext u
    simp only [boundedShiftRoots, Finset.mem_filter, signedDiff, Nat.cast_one, one_dvd, and_true]
    tauto
  simp only [boundedList, Nat.cast_one, Int.ediv_one, (Shifts.faberDilate d B hd hB).2,
    ← Finset.sum_filter, hfilter]

private theorem positive_dilate_list {d B x : ℕ} (hd : 0 < d) (hB : ∃ k : ℕ, B = 2 ^ k) :
    (∑ u ∈ squareShiftRoots 1 x 1, faberCoeff (B * d) (signedDiff 1 x u)) =
      ∑ u ∈ dilatedShiftRoots B x 1, faberCoeff d (((x - u ^ 2) / B : ℕ) : ℤ) := by
  rw [dilatedShiftRoots, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  have hle : u ^ 2 ≤ x := by simpa only [one_mul] using ((mem_positive Nat.one_pos).mp hu).2.2.le
  rw [(Shifts.faberDilate d B hd hB).2, signedDiff_cast, one_mul, ← Int.natCast_sub hle]
  simp only [Int.natCast_dvd_natCast, Int.natCast_ediv]

private theorem dilated_pair {d s B X : ℕ} (hd : 0 < d) (hs : 0 < s) (hB : 0 < B)
    (hpow : ∃ k : ℕ, B = 2 ^ k) (hX : B * d + s ≤ X) :
    boundedList 1 B d s X + boundedList 1 1 s (B * d) (B * d) = 0 := by
  rw [← signed_dilate_list hd hpow]
  simp only [boundedList, Nat.cast_one, Int.ediv_one]
  rw [signed_list_split Nat.one_pos (mul_pos hB hd) hX, bounded_eq_positive Nat.one_pos,
    positive_dilate_list hd hpow]
  calc
    _ = ((∑ u ∈ dilatedShiftRoots B s 1, faberCoeff d (((s - u ^ 2) / B : ℕ) : ℤ)) +
        (∑ v ∈ squareShiftRoots 1 (B * d) 1, faberCoeff s (signedDiff 1 (B * d) v))) +
        shiftPolar 1 (B * d) s := by ac_rfl
    _ = _ := by
      rw [show (∑ u ∈ dilatedShiftRoots B s 1, faberCoeff d (((s - u ^ 2) / B : ℕ) : ℤ)) +
        (∑ v ∈ squareShiftRoots 1 (B * d) 1, faberCoeff s (signedDiff 1 (B * d) v)) = _ from
          by simpa only [signedDiff, Nat.cast_one, Nat.cast_mul, one_mul] using
            ordinaryDilatedShiftIdentity d s B hd hs hpow]
      simp only [shiftPolar, Nat.add_comm (B * d) s, CharTwo.add_self_eq_zero]

private theorem weighted_add_swap (D : LocalData) (f g : ℕ → ℕ → ZMod 2) :
    let W := heckeTensorCoeff D.F D.S
    (∑ ac ∈ W.support, W ac * (f ac.1 ac.2 + g ac.2 ac.1)) =
      (∑ ac ∈ W.support, W ac * f ac.1 ac.2) + (∑ ac ∈ W.support, W ac * g ac.1 ac.2) := by
  intro W
  simp only [mul_add, Finset.sum_add_distrib]
  rw [weighted_swap D g]

private theorem weighted_ordinary (D : LocalData) (hD : D.Restricted) {A d s P : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hA : 0 < A) (hpow : ∃ k : ℕ, A = 2 ^ k)
    (hP : ∀ ac ∈ (heckeTensorCoeff D.F D.S).support, ac.1 ≤ P) :
    shiftSum D.F D.S A d s = weightedList D d A 1 s (s + P * d) + weightedList D s A 1 d d := by
  let W := heckeTensorCoeff D.F D.S
  calc
    _ = ∑ ac ∈ W.support, W ac * (boundedList A 1 (ac.1 * d) (ac.2 * s) (ac.2 * (s + P * d)) +
        boundedList A 1 (ac.2 * s) (ac.1 * d) (ac.1 * d)) := by
      unfold shiftSum
      apply Finset.sum_congr rfl
      intro ac hac
      have h := (primitiveTensor_support_lexMax D hD).1 ac hac
      rw [ordinary_pair hA (mul_pos h.1 hd) (mul_pos h.2.1 hs) hpow
        (widened_bound h.2.1 (hP ac hac))]
    _ = _ := weighted_add_swap D
      (fun a c ↦ boundedList A 1 (a * d) (c * s) (c * (s + P * d)))
      (fun c a ↦ boundedList A 1 (c * s) (a * d) (a * d))

private theorem weighted_dilated (D : LocalData) (hD : D.Restricted) {B d s P : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hB : 0 < B) (hpow : ∃ k : ℕ, B = 2 ^ k)
    (hP : ∀ ac ∈ (heckeTensorCoeff D.F D.S).support, ac.1 ≤ P) :
    weightedList D d 1 B s (s + B * P * d) = weightedList D s 1 1 (B * d) (B * d) := by
  apply CharTwo.add_eq_zero.mp
  let W := heckeTensorCoeff D.F D.S
  let f (a c : ℕ) := boundedList 1 B (a * d) (c * s) (c * (s + B * P * d))
  let g (c a : ℕ) := boundedList 1 1 (c * s) (a * (B * d)) (a * (B * d))
  change (∑ ac ∈ W.support, W ac * f ac.1 ac.2) + (∑ ac ∈ W.support, W ac * g ac.1 ac.2) = 0
  rw [← weighted_add_swap D f g]
  apply Finset.sum_eq_zero
  intro ac hac
  have h := (primitiveTensor_support_lexMax D hD).1 ac hac
  have hcut : B * (ac.1 * d) + ac.2 * s ≤ ac.2 * (s + B * P * d) := by
    calc
      _ = ac.1 * (B * d) + ac.2 * s := by ac_rfl
      _ ≤ ac.2 * (s + P * (B * d)) := widened_bound h.2.1 (hP ac hac)
      _ = _ := by ac_rfl
  simp only [f, g, mul_left_comm ac.1 B d,
    dilated_pair (mul_pos h.1 hd) (mul_pos h.2.1 hs) hB hpow hcut, mul_zero]

private theorem powerOfFour_spec (D : LocalData) {B : ℕ} (hB : IsPowerOfFour B) :
    0 < B ∧ (∃ k : ℕ, B = 2 ^ k) ∧ ∀ p ∈ D.S, chi p B = 1 := by
  obtain ⟨k, rfl⟩ := hB
  refine ⟨pow_pos (by decide) _, ⟨2 * k, by rw [pow_mul]; rfl⟩, ?_⟩
  intro p hp
  have hp' := D.primes p hp
  have hodd : Odd p := hp'.1.odd_of_ne_two (by omega)
  change jacobiSym ((4 ^ k : ℕ) : ℤ) p = 1
  rw [Nat.cast_pow]
  change jacobiSym (4 ^ k) p = 1
  rw [jacobiSym.pow_left, jacobiSym.at_four hodd, one_pow]

private theorem grouped_undilated
    (hMod : Inputs.LevelNineModularity) (hHecke : Inputs.UnramifiedWeightZeroHecke)
    (D : LocalData) (hD : D.Restricted) {d A r R : ℕ} (hd : D.ShiftIndex d)
    (hA : 0 < A) (hr : 0 < r) (hrR : r ≤ R)
    (hlocal : ∀ p ∈ D.S, chi p A = 1 ∧ chi p r = D.sigma p) :
    weightedList D d A 1 r R =
      (∑ j ∈ shiftSet D.F D.S, ∑ u ∈ squareShiftRoots A (j * r) D.M,
        shiftDivisorSum D.F d (signedDiff A (j * r) u)) ∧
    ∀ j ∈ shiftSet D.F D.S, ∀ u ∈ squareShiftRoots A (j * r) D.M,
      D.ShiftArguments d (signedDiff A (j * r) u) := by
  obtain ⟨hsum, hargs⟩ := Shifts.primitiveGrouped_shift hMod hHecke D hD d hd A 1 r R hA
    Nat.one_pos hr (hr.trans_le hrR) hrR (fun p hp ↦
      ⟨(hlocal p hp).1, jacobiSym.one_left p, (hlocal p hp).2⟩)
  simp only [Nat.cast_one, one_dvd, Finset.filter_true, Int.ediv_one] at hsum hargs
  refine ⟨?_, ?_⟩
  · simpa only [weightedList, boundedList, signedDiff, Nat.cast_mul, Nat.cast_one, Int.ediv_one]
      using hsum
  · intro j hj u hu
    simpa only [signedDiff, Nat.cast_mul] using (hargs j hj u hu).2

private theorem dilated_roots_filter (B x M : ℕ) :
    (squareShiftRoots 1 x M).filter (fun u ↦ (B : ℤ) ∣ signedDiff 1 x u) =
      dilatedShiftRoots B x M := by
  ext u
  simp only [dilatedShiftRoots, Finset.mem_filter]
  refine and_congr_right fun hu ↦ ?_
  have hle : u ^ 2 ≤ x := by simpa only [one_mul] using ((mem_positive Nat.one_pos).mp hu).2.2.le
  rw [signedDiff_cast, one_mul, ← Int.natCast_sub hle, Int.natCast_dvd_natCast]

private theorem grouped_dilated
    (hMod : Inputs.LevelNineModularity) (hHecke : Inputs.UnramifiedWeightZeroHecke)
    (D : LocalData) (hD : D.Restricted) {d B r R : ℕ} (hd : D.ShiftIndex d)
    (hB : 0 < B) (hr : 0 < r) (hrR : r ≤ R)
    (hlocal : ∀ p ∈ D.S, chi p B = 1 ∧ chi p r = D.sigma p) :
    weightedList D d 1 B r R =
      (∑ j ∈ shiftSet D.F D.S, ∑ u ∈ dilatedShiftRoots B (j * r) D.M,
        shiftDivisorSum D.F d ((((j * r - u ^ 2) / B) : ℕ) : ℤ)) ∧
    ∀ j ∈ shiftSet D.F D.S, ∀ u ∈ dilatedShiftRoots B (j * r) D.M,
      D.ShiftArguments d ((((j * r - u ^ 2) / B) : ℕ) : ℤ) := by
  have h : weightedList D d 1 B r R =
      (∑ j ∈ shiftSet D.F D.S,
        ∑ u ∈ (squareShiftRoots 1 (j * r) D.M).filter (fun u ↦ (B : ℤ) ∣ signedDiff 1 (j * r) u),
          shiftDivisorSum D.F d (signedDiff 1 (j * r) u / (B : ℤ))) ∧
      ∀ j ∈ shiftSet D.F D.S,
        ∀ u ∈ (squareShiftRoots 1 (j * r) D.M).filter (fun u ↦ (B : ℤ) ∣ signedDiff 1 (j * r) u),
          0 < signedDiff 1 (j * r) u / (B : ℤ) ∧
          D.ShiftArguments d (signedDiff 1 (j * r) u / (B : ℤ)) := by
    simpa only [weightedList, boundedList, signedDiff, Nat.cast_mul] using
      (Shifts.primitiveGrouped_shift hMod hHecke D hD d hd 1 B r R Nat.one_pos
        hB hr (hr.trans_le hrR) hrR (fun p hp ↦
          ⟨jacobiSym.one_left p, (hlocal p hp).1, (hlocal p hp).2⟩))
  simp only [dilated_roots_filter] at h
  constructor
  · rw [h.1]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u hu
    rw [signedDiff_div_dilated hu]
  · intro j hj u hu
    rw [← signedDiff_div_dilated hu]
    exact (h.2 j hj u hu).2

/-- The two primitive shift identities for restricted comparisons, with the unit,
quadratic-sign and grade assertions for all the resulting partition arguments
(`th:primshift`). -/
@[blueprint "thm_primshift"]
theorem primitiveShift_identities
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (D : LocalData) (hD : D.Restricted) :
    (∀ d s : ℕ, D.ShiftIndex d → D.ShiftIndex s →
      ∀ L : ℕ, IsPowerOfFour L →
        (shiftSum D.F D.S L d s =
          (∑ j ∈ shiftSet D.F D.S, ∑ u ∈ squareShiftRoots L (j * s) D.M,
            shiftDivisorSum D.F d (j * s - L * u^2)) +
          (∑ j ∈ shiftSet D.F D.S, ∑ v ∈ squareShiftRoots L (j * d) D.M,
            shiftDivisorSum D.F s (j * d - L * v^2))) ∧
        (∀ j ∈ shiftSet D.F D.S,
          (∀ u ∈ squareShiftRoots L (j * s) D.M,
            D.ShiftArguments d (j * s - L * u^2)) ∧
          (∀ v ∈ squareShiftRoots L (j * d) D.M,
            D.ShiftArguments s (j * d - L * v^2)))) ∧
    (∀ ℓ s : ℕ, D.ShiftIndex ℓ → D.ShiftIndex s →
      ∀ B : ℕ, IsPowerOfFour B →
        ((∑ j ∈ shiftSet D.F D.S, ∑ u ∈ dilatedShiftRoots B (j * s) D.M,
            shiftDivisorSum D.F ℓ (((j * s - u^2) / B : ℕ) : ℤ)) =
          (∑ j ∈ shiftSet D.F D.S, ∑ v ∈ squareShiftRoots 1 (j * B * ℓ) D.M,
            shiftDivisorSum D.F s (j * B * ℓ - v^2))) ∧
        (∀ j ∈ shiftSet D.F D.S,
          (∀ u ∈ dilatedShiftRoots B (j * s) D.M,
            D.ShiftArguments ℓ (((j * s - u^2) / B : ℕ) : ℤ)) ∧
          (∀ v ∈ squareShiftRoots 1 (j * B * ℓ) D.M,
            D.ShiftArguments s (j * B * ℓ - v^2)))) := by
  let W := heckeTensorCoeff D.F D.S
  let P := W.support.sup Prod.fst + 1
  have hP (ac : ℕ × ℕ) (hac : ac ∈ W.support) : ac.1 ≤ P :=
    (Finset.le_sup (f := Prod.fst) hac).trans (Nat.le_succ _)
  constructor
  · intro d s hd hs L hL
    obtain ⟨hLpos, hLpow, hLchi⟩ := powerOfFour_spec D hL
    obtain ⟨hsum, harg₁⟩ := grouped_undilated hLevelNineModularity hUnramifiedWeightZeroHecke
      D hD hd hLpos hs.1 (show s ≤ s + P * d by omega) (fun p hp ↦ ⟨hLchi p hp, hs.2.2 p hp⟩)
    obtain ⟨dsum, harg₂⟩ := grouped_undilated hLevelNineModularity hUnramifiedWeightZeroHecke
      D hD hs hLpos hd.1 le_rfl (fun p hp ↦ ⟨hLchi p hp, hd.2.2 p hp⟩)
    constructor
    · have he := (weighted_ordinary D hD hd.1 hs.1 hLpos hLpow hP).trans
        (congrArg₂ (· + ·) hsum dsum)
      simpa only [signedDiff, Nat.cast_mul] using he
    · intro j hj
      exact ⟨fun u hu ↦ by simpa only [signedDiff, Nat.cast_mul] using harg₁ j hj u hu,
        fun v hv ↦ by simpa only [signedDiff, Nat.cast_mul] using harg₂ j hj v hv⟩
  · intro ℓ s hℓ hs B hB
    obtain ⟨hBpos, hBpow, hBchi⟩ := powerOfFour_spec D hB
    have hcenter (p : ℕ) (hp : p ∈ D.S) : chi p (↑(B * ℓ : ℕ) : ℤ) = D.sigma p := by
      rw [Nat.cast_mul]
      change jacobiSym ((B : ℤ) * ℓ) p = _
      rw [jacobiSym.mul_left, show jacobiSym (B : ℤ) p = 1 from hBchi p hp, one_mul]
      exact hℓ.2.2 p hp
    obtain ⟨hsum, harg₁⟩ := grouped_dilated hLevelNineModularity hUnramifiedWeightZeroHecke
      D hD hℓ hBpos hs.1 (show s ≤ s + B * P * ℓ by omega)
      (fun p hp ↦ ⟨hBchi p hp, hs.2.2 p hp⟩)
    obtain ⟨dsum, harg₂⟩ := grouped_undilated hLevelNineModularity hUnramifiedWeightZeroHecke
      D hD hs Nat.one_pos (mul_pos hBpos hℓ.1) le_rfl
      (fun p hp ↦ ⟨jacobiSym.one_left p, hcenter p hp⟩)
    constructor
    · have he := hsum.symm.trans ((weighted_dilated D hD hℓ.1 hs.1 hBpos hBpow hP).trans dsum)
      simpa only [signedDiff, Nat.cast_mul, Nat.cast_one, one_mul, mul_assoc] using he
    · intro j hj
      refine ⟨harg₁ j hj, ?_⟩
      intro v hv
      have hv' : v ∈ squareShiftRoots 1 (j * (B * ℓ)) D.M := by simpa only [mul_assoc] using hv
      simpa only [signedDiff, Nat.cast_mul, Nat.cast_one, one_mul, mul_assoc] using harg₂ j hj v hv'

end

end PartitionParityEtaPowers
