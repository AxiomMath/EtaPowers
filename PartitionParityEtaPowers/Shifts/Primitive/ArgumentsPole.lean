/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.ShiftObjects

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import PartitionParityEtaPowers.Reduction.ComparisonGrade

/-! # Argument conditions and elimination of negative primitive shifts -/

public section

namespace PartitionParityEtaPowers.Shifts

private theorem commonDivisor_exact {d e : ℕ} {t : ℤ} (he : e ∈ shiftCommonDivisors d t) :
    e ∣ d ∧ shiftDivisorArgument d t e * (e : ℤ) ^ 2 = (d : ℤ) * t := by
  have hg : e ∣ d.gcd t.natAbs := Nat.dvd_of_mem_divisors he
  have hd := hg.trans (Nat.gcd_dvd_left d t.natAbs)
  have ht : (e : ℤ) ∣ t := Int.natCast_dvd.mpr (hg.trans (Nat.gcd_dvd_right d t.natAbs))
  refine ⟨hd, Int.ediv_mul_cancel ?_⟩
  rw [pow_two]
  exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hd) ht

private theorem partCoeff_support {n : ℤ} (hn : partCoeff n ≠ 0) :
    -1 ≤ n ∧ (24 : ℤ) ∣ n + 1 := by
  by_contra h
  exact hn (by simp [partCoeff, h])

private theorem delta_dvd_grade (C : ComparisonData) {n : ℤ} (hn : delta C.F n ≠ 0) :
    (24 : ℤ) ∣ n + (C.g : ℤ) := by
  obtain ⟨b, hb, hbn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hbgrade : (b : ℤ) ≡ (C.g : ℤ) [ZMOD 24] := Int.natCast_modEq_iff.mpr (C.valid b hb).2
  have hgg : (C.g : ℤ) * (C.g : ℤ) ≡ 1 [ZMOD 24] := by
    exact_mod_cast Reduction.mul_self_modEq_one C.unit_grade
  have hbn' : (b : ℤ) * n ≡ -1 [ZMOD 24] := by
    have h := (partCoeff_support hbn).2
    rw [Int.modEq_iff_dvd]
    omega
  have hgn := (hbgrade.symm.mul (Int.ModEq.refl n)).trans hbn'
  have hgrade : n ≡ -(C.g : ℤ) [ZMOD 24] := calc
    n ≡ ((C.g : ℤ) * (C.g : ℤ)) * n [ZMOD 24] := by
      simpa only [one_mul] using hgg.symm.mul (Int.ModEq.refl n)
    _ ≡ -(C.g : ℤ) [ZMOD 24] := by
      simpa only [mul_assoc, mul_neg, mul_one] using hgn.mul_left (C.g : ℤ)
  have h := Int.modEq_iff_dvd.mp hgrade
  omega

/-- A difference with positive quadratic signs yields the prescribed argument
conditions. A negative difference contributes nothing if a local valuation is zero
(`th:primshift`). -/
@[blueprint "lem_primitive_arguments_pole"]
theorem primitiveArguments_pole (D : LocalData) (d : ℕ) (t : ℤ)
    (hd : D.ShiftIndex d) (ht : ∀ p ∈ D.S, chi p (-t) = 1) :
    D.ShiftArguments d t ∧
      (t < 0 → (∃ p ∈ D.S, D.k p = 0) → shiftDivisorSum D.F d t = 0) := by
  have hargs : D.ShiftArguments d t := by
    intro e he
    let n := shiftDivisorArgument d t e
    change n.natAbs.Coprime D.M ∧ (∀ p ∈ D.S, chi p (-n) = D.sigma p) ∧
      (delta D.F n ≠ 0 → (24 : ℤ) ∣ n + (D.g : ℤ))
    obtain ⟨hed, hq⟩ := commonDivisor_exact he
    have hsign (p : ℕ) (hp : p ∈ D.S) : chi p (-n) = D.sigma p := by
      have hpM : p ∣ D.M := Finset.dvd_prod_of_mem id hp
      have hecop := (hd.2.1.of_dvd_right (hpM.trans (dvd_mul_left D.M 6))).of_dvd_left hed
      have he2 : chi p ((e : ℤ) ^ 2) = 1 :=
        jacobiSym.sq_one' (by simpa only [Int.gcd_natCast_natCast] using hecop)
      have hq' : (-n) * (e : ℤ) ^ 2 = (d : ℤ) * (-t) := by rw [neg_mul, hq, mul_neg]
      have hmul (a b : ℤ) : chi p (a * b) = chi p a * chi p b := jacobiSym.mul_left a b p
      calc
        chi p (-n) = chi p ((-n) * (e : ℤ) ^ 2) := by rw [hmul, he2, mul_one]
        _ = chi p ((d : ℤ) * (-t)) := congrArg (chi p) hq'
        _ = D.sigma p := by rw [hmul, hd.2.2 p hp, ht p hp, mul_one]
    refine ⟨?_, hsign, delta_dvd_grade D.toComparisonData⟩
    apply Nat.Coprime.prod_right
    intro p hp
    change n.natAbs.Coprime p
    have hnz : chi p (-n) ≠ 0 := by
      rw [hsign p hp]
      rcases D.signs p hp with h | h <;> simp [h]
    by_contra hc
    apply hnz
    exact jacobiSym.eq_zero_iff.mpr ⟨(D.primes p hp).1.ne_zero, by
      simpa only [Int.gcd_eq_natAbs, Int.natAbs_neg, Int.natAbs_natCast, Nat.Coprime] using hc⟩
  refine ⟨hargs, ?_⟩
  rintro htneg ⟨p, hp, hk⟩
  unfold shiftDivisorSum
  apply Finset.sum_eq_zero
  intro e he
  let n := shiftDivisorArgument d t e
  change delta D.F n = 0
  have hnneg : n < 0 := by
    by_contra! hn
    have hq : n * (e : ℤ) ^ 2 = (d : ℤ) * t := (commonDivisor_exact he).2
    have hneg := mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hd.1) htneg
    exact hneg.not_ge (hq ▸ mul_nonneg hn (sq_nonneg _))
  unfold delta
  apply Finset.sum_eq_zero
  intro b hb
  by_contra hbpart
  have hbpos : 0 < (b : ℤ) := Int.natCast_pos.mpr (D.valid b hb).1
  have hbn : (b : ℤ) * n = -1 := by
    have hge := (partCoeff_support hbpart).1
    have hlt := mul_neg_of_pos_of_neg hbpos hnneg
    omega
  have hb1 : b = 1 := by
    have hle := le_mul_of_one_le_right hbpos.le (show 1 ≤ -n by omega)
    rw [mul_neg, hbn, neg_neg] at hle
    omega
  subst b
  have hn1 : n = -1 := by simpa only [Nat.cast_one, one_mul] using hbn
  have hone : chi p 1 = 1 := jacobiSym.one_left p
  have hsign : chi p (-n) = D.sigma p := (hargs e he).2.1 p hp
  rw [hn1, neg_neg, hone] at hsign
  have hpndvd : ¬p ∣ 1 := fun h ↦ (D.primes p hp).1.ne_one (Nat.dvd_one.mp h)
  have hcompat : chi p 1 = -D.sigma p := D.compatible p hp hk 1 hb hpndvd
  rw [hone] at hcompat
  omega

end PartitionParityEtaPowers.Shifts
