/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Uniform.Recovery
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Init
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.GCongr.Core
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Objectives.PrimitiveShifts
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveShiftSetMax

/-! # Extracting an oriented witness from a contributing pair -/

@[expose] public section

namespace PartitionParityEtaPowers.Uniform

/-- In the given orientation a pair either cancels its first prime, or has a recoverable
witness at an argument counted by `D.oddCount X` (`prop:count`). -/
def PairWitness (D : LocalData) (c d s : ℕ) (X : ℝ) (p q : ℕ) : Prop :=
  (∃ j ∈ shiftSet D.F D.S, ∃ u w : ℕ, 0 < u ∧ 0 < w ∧
    j * s * q = w + c ^ 2 * u ^ 2 ∧ p ∣ w) ∨
  ∃ n : ℕ, (n : ℝ) ≤ X ∧ D.Admissible n ∧ delta D.F n = 1 ∧
    ∃ j ∈ shiftSet D.F D.S, RecoverableShift d s c j n p q

private theorem intervalPrime_data {D : LocalData} {Y : ℝ} {p : ℕ}
    (hY : 6 * (D.M : ℝ) < Y) (hp : p ∈ shiftIntervalPrimes Y) :
    p.Prime ∧ p.Coprime (6 * D.M) ∧ (p : ℝ) ≤ 2 * Y := by
  obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hpI
  have hMp : 6 * D.M < p := by
    exact_mod_cast hY.trans_le (Nat.ceil_le.mp hlo)
  have hM : 0 < D.M := Finset.prod_pos fun r hr ↦ (D.primes r hr).1.pos
  exact ⟨hprime, hprime.coprime_iff_not_dvd.mpr (fun h ↦
    hMp.not_ge (Nat.le_of_dvd (mul_pos (by decide) hM) h)),
    (Nat.le_floor_iff' hprime.ne_zero).mp hhi⟩

private theorem pairWitness_of_sum_ne_zero {D : LocalData} (hD : D.Restricted)
    {c d s p q : ℕ} {Y : ℝ} (hdp : 0 < d * p) (hpY : (p : ℝ) ≤ 2 * Y)
    (hqY : (q : ℝ) ≤ 2 * Y)
    (hargs : ∀ j ∈ shiftSet D.F D.S, ∀ u ∈ squareShiftRoots (c ^ 2) (j * (s * q)) D.M,
      D.ShiftArguments (d * p) ((j : ℤ) * (↑(s * q) : ℤ) - (↑(c ^ 2 : ℕ) : ℤ) * (u : ℤ) ^ 2))
    (hsum : (∑ j ∈ shiftSet D.F D.S, ∑ u ∈ squareShiftRoots (c ^ 2) (j * (s * q)) D.M,
      shiftDivisorSum D.F (d * p)
        ((j : ℤ) * (↑(s * q) : ℤ) - (↑(c ^ 2 : ℕ) : ℤ) * (u : ℤ) ^ 2)) ≠ 0) :
    PairWitness D c d s (4 * (d : ℝ) * s * shiftBound D.F D.S * Y ^ 2) p q := by
  obtain ⟨j, hj, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨u, hu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hu₀ : 0 < u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
  have hlt := (Finset.mem_filter.mp hu).2.2
  let w := j * (s * q) - c ^ 2 * u ^ 2
  have hw : 0 < w := Nat.sub_pos_of_lt hlt
  have hw_eq : j * s * q = w + c ^ 2 * u ^ 2 := by
    rw [mul_assoc, Nat.sub_add_cancel hlt.le]
  have hw_cast : (w : ℤ) =
      (j : ℤ) * (↑(s * q) : ℤ) - (↑(c ^ 2 : ℕ) : ℤ) * (u : ℤ) ^ 2 := by
    simp only [w, Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_pow]
  rw [← hw_cast] at hterm
  obtain ⟨e, he, hdelta⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  have he_mem : e ∈ ((d * p).gcd w).divisors := by simpa [shiftCommonDivisors] using he
  have he₀ := Nat.pos_of_mem_divisors he_mem
  have he_dvd := Nat.dvd_of_mem_divisors he_mem
  have hdiv : e ^ 2 ∣ d * p * w := by
    rw [pow_two]
    exact Nat.mul_dvd_mul (he_dvd.trans (Nat.gcd_dvd_left _ _))
      (he_dvd.trans (Nat.gcd_dvd_right _ _))
  let n := d * p * w / e ^ 2
  have hmul : n * e ^ 2 = d * p * w := Nat.div_mul_cancel hdiv
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦
    (mul_pos hdp hw).ne' (by simpa [h] using hmul.symm)
  have hn_cast : shiftDivisorArgument (d * p) (w : ℤ) e = (n : ℤ) := by
    simp only [shiftDivisorArgument, n, Int.natCast_div, Nat.cast_mul, Nat.cast_pow]
  have hdelta_ne : delta D.F (n : ℤ) ≠ 0 := hn_cast ▸ hdelta
  have hdelta_one : delta D.F (n : ℤ) = 1 := Fin.eq_one_of_ne_zero _ hdelta_ne
  have harg : D.ShiftArguments (d * p) (w : ℤ) := hw_cast.symm ▸ hargs j hj u hu
  obtain ⟨hcop, hsign, hgrade⟩ := harg e he
  rw [hn_cast, Int.natAbs_natCast] at hcop
  rw [hn_cast] at hsign hgrade
  have hn_adm : D.Admissible n := by
    refine ⟨hn, ?_, fun r hr ↦ ?_⟩
    · exact_mod_cast hgrade hdelta_ne
    · rw [hD.2.1 r hr, pow_zero, Nat.div_one]
      have hnr := hcop.coprime_dvd_right (Finset.dvd_prod_of_mem id hr : r ∣ D.M)
      exact ⟨Nat.factorization_eq_zero_of_not_dvd
        ((D.primes r hr).1.coprime_iff_not_dvd.mp hnr.symm), hsign r hr⟩
  have hjJ : (j : ℝ) ≤ shiftBound D.F D.S :=
    Nat.cast_le.mpr ((primitiveShiftSet_max D hD).2 j hj).1
  have hn_le : (n : ℝ) ≤ 4 * (d : ℝ) * s * shiftBound D.F D.S * Y ^ 2 := calc
    (n : ℝ) ≤ (d : ℝ) * p * (j * (s * q)) := by
      exact_mod_cast (Nat.div_le_self (d * p * w) (e ^ 2)).trans
        (Nat.mul_le_mul_left (d * p) (Nat.sub_le (j * (s * q)) (c ^ 2 * u ^ 2)))
    _ ≤ (d : ℝ) * (2 * Y) * (shiftBound D.F D.S * ((s : ℝ) * (2 * Y))) := by
      have hY₂ := (Nat.cast_nonneg p).trans hpY
      gcongr
    _ = _ := by ring
  by_cases hpw : p ∣ w
  · exact Or.inl ⟨j, hj, u, w, hu₀, hw, hw_eq, hpw⟩
  · exact Or.inr
      ⟨n, hn_le, hn_adm, hdelta_one, j, hj, w, e, u, hw, he₀, hu₀, hw_eq, hpw, he_dvd, hmul⟩

/-- A pair contributing to `shiftPairCount` has a bad or recoverable witness in one of its
orientations (`prop:count`). -/
theorem pairWitness_or_swap (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke) {D : LocalData} (hD : D.Restricted)
    {c d s p q : ℕ} {Y : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hdM : d.Coprime (6 * D.M)) (hsM : s.Coprime (6 * D.M))
    (hc : IsPowerOfFour (c ^ 2)) (hY : 6 * (D.M : ℝ) < Y)
    (hp : p ∈ shiftIntervalPrimes Y) (hq : q ∈ shiftIntervalPrimes Y)
    (hsign : ∀ r ∈ D.S, chi r (d * p) = D.sigma r ∧ chi r (s * q) = D.sigma r)
    (hsum : shiftSum D.F D.S (c ^ 2) (d * p) (s * q) = 1) :
    let X : ℝ := 4 * d * s * shiftBound D.F D.S * Y ^ 2
    PairWitness D c d s X p q ∨ PairWitness D c s d X q p := by
  obtain ⟨hpprime, hpM, hpY⟩ := intervalPrime_data hY hp
  obtain ⟨hqprime, hqM, hqY⟩ := intervalPrime_data hY hq
  have hdp : D.ShiftIndex (d * p) :=
    ⟨mul_pos hd hpprime.pos, hdM.mul_left hpM, fun r hr ↦ (hsign r hr).1⟩
  have hsq : D.ShiftIndex (s * q) :=
    ⟨mul_pos hs hqprime.pos, hsM.mul_left hqM, fun r hr ↦ (hsign r hr).2⟩
  obtain ⟨heq, hargs⟩ := (primitiveShift_identities hmod hhecke D hD).1 _ _ hdp hsq _ hc
  rw [heq] at hsum
  have nonzero {a b : ZMod 2} (h : a + b = 1) : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · rw [ha, zero_add] at h
      exact Or.inr (h.trans_ne one_ne_zero)
    · exact Or.inl ha
  rcases nonzero hsum with h | h
  · exact Or.inl (pairWitness_of_sum_ne_zero hD hdp.1 hpY hqY (fun j hj ↦ (hargs j hj).1) h)
  · apply Or.inr
    rw [show (4 * (d : ℝ) * s * shiftBound D.F D.S * Y ^ 2) =
      4 * (s : ℝ) * d * shiftBound D.F D.S * Y ^ 2 by ring]
    exact pairWitness_of_sum_ne_zero hD hsq.1 hqY hpY (fun j hj ↦ (hargs j hj).2) h

end PartitionParityEtaPowers.Uniform
