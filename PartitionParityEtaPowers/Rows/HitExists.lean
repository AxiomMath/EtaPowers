/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.Rows.Objects
public import PartitionParityEtaPowers.ShiftObjects
import Lean.Elab.Tactic.Omega.Frontend
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.GCongr.Core
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Objectives.PrimitiveShifts
import PartitionParityEtaPowers.Rows.Descent
import PartitionParityEtaPowers.Reduction.ComparisonGrade
import PartitionParityEtaPowers.Rows.Ordinary
import PartitionParityEtaPowers.Shifts.Contracts.OrdinaryShift
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveShiftSetMax

/-! # An input from either list of a surviving tuple -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

private theorem prime_of_dyadic {C : ℕ → Prop} {X : ℝ} {p : ℕ} (hX : 0 ≤ X)
    (hp : p ∈ dyadicPrimes C X) : p.Prime ∧ X ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * X ∧ C p := by
  classical
  simp only [dyadicPrimes, shiftIntervalPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨hp.1.2, Nat.ceil_le.mp hp.1.1.1,
    (Nat.le_floor_iff (mul_nonneg (by norm_num) hX)).mp hp.1.1.2, hp.2⟩

private theorem local_dvd_modulus {D : LocalData} {p : ℕ} (hp : p ∈ D.S) : p ∣ D.M :=
  Finset.dvd_prod_of_mem id hp

private theorem chi_one_of_seed {D : LocalData} {a p : ℕ} (ha : a ≡ 1 [MOD D.M])
    (hp : p ∈ D.S) : chi p (a : ℤ) = 1 := by
  have h : (a : ℤ) ≡ (1 : ℕ) [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr
    (ha.of_dvd (local_dvd_modulus hp))
  exact (jacobiSym.mod_left' h).trans (jacobiSym.one_left p)

private theorem coprime_of_chi_nonzero {p n : ℕ} (hp : p.Prime) (h : chi p (n : ℤ) ≠ 0) :
    n.Coprime p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hc : (n : ℤ).gcd p = 1 := not_not.mp (mt jacobiSym.eq_zero_iff_not_coprime.mpr h)
  simpa [Nat.Coprime, Int.gcd] using hc

private theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : p.Coprime 6 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h) with h₂ | h₃
  · have := Nat.le_of_dvd (by decide : 0 < 2) h₂
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h₃
    omega

private theorem shift_index_of_product {D : LocalData} {a l r : ℕ}
    (ha : 0 < a) (ha6 : a.Coprime 6) (haM : a ≡ 1 [MOD D.M])
    (hl : l.Prime) (hl3 : 3 < l) (hr : r.Prime) (hr3 : 3 < r)
    (hls : ∀ p ∈ D.S, chi p (l : ℤ) = D.sigma p)
    (hrs : ∀ p ∈ D.S, chi p (r : ℤ) = 1) : D.ShiftIndex (a * l * r) := by
  have hsign (p : ℕ) (hp : p ∈ D.S) : chi p (↑(a * l * r) : ℤ) = D.sigma p := by
    simp only [Nat.cast_mul, jacobiSym.mul_left, chi_one_of_seed haM hp, hls p hp, hrs p hp,
      one_mul, mul_one]
  refine ⟨mul_pos (mul_pos ha hl.pos) hr.pos, Nat.Coprime.mul_right ?_ ?_, hsign⟩
  · exact (ha6.mul_left (prime_coprime_six hl hl3)).mul_left (prime_coprime_six hr hr3)
  · exact Nat.Coprime.prod_right fun p hp ↦ coprime_of_chi_nonzero (D.primes p hp).1 (by
      change chi p (↑(a * l * r) : ℤ) ≠ 0
      rw [hsign p hp]
      rcases D.signs p hp with h | h <;> simp [h])

private theorem chi_four_pow {L p : ℕ} (hL : IsPowerOfFour L) (hp : Odd p) :
    chi p (L : ℤ) = 1 := by
  obtain ⟨k, rfl⟩ := hL
  change jacobiSym (↑(4 ^ k : ℕ) : ℤ) p = 1
  rw [Nat.cast_pow, Nat.cast_ofNat, jacobiSym.pow_left, jacobiSym.at_four hp, one_pow]

private theorem chi_not_neg_one_of_square {L p : ℕ} {x u : ℤ} (hL : IsPowerOfFour L)
    (hp : Odd p) (h : x ≡ (L : ℤ) * u ^ 2 [ZMOD (p : ℤ)]) : chi p x ≠ -1 := by
  simp only [chi, jacobiSym.mod_left' h, jacobiSym.mul_left, chi_four_pow hL hp,
    one_mul, jacobiSym.pow_left]
  exact ne_of_gt ((by decide : (-1 : ℤ) < 0).trans_le (sq_nonneg _))

private theorem polar_eq_zero {L d s r : ℕ} (hL : IsPowerOfFour L) (hr : Odd r)
    (hrd : r ∣ d) (hs : chi r (s : ℤ) = -1) : shiftPolar L d s = 0 := by
  simp only [shiftPolar]
  split
  · rename_i h
    have he : d + s = L * ((d + s) / L).sqrt ^ 2 := h.2.2
    have hd : d ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr hrd
    have hx : s ≡ L * ((d + s) / L).sqrt ^ 2 [MOD r] := by
      have hadd := hd.add_right s
      rw [he, zero_add] at hadd
      exact hadd.symm
    have hx' : (s : ℤ) ≡ (L : ℤ) * (((d + s) / L).sqrt : ℤ)^2 [ZMOD (r : ℤ)] := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using Int.natCast_modEq_iff.mpr hx
    exact (chi_not_neg_one_of_square hL hr hx' hs).elim
  · rfl

private def hit_list (D : LocalData) (L d s : ℕ) : ZMod 2 :=
  ∑ j ∈ shiftSet D.F D.S, ∑ u ∈ squareShiftRoots L (j * s) D.M,
    shiftDivisorSum D.F d (j * s - L * u ^ 2)

private theorem shiftSum_eq_hit_lists (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke)
    {D : LocalData} {K : ℝ} (hD : D.RowAdmissible K) {L d s r : ℕ} (hL : IsPowerOfFour L)
    (hd : D.ShiftIndex d) (hs : D.ShiftIndex s) (hr : Odd r) (hrd : r ∣ d)
    (hsign : ∀ j ∈ shiftSet D.F D.S, chi r (↑(j * s) : ℤ) = -1) :
    shiftSum D.F D.S L d s = hit_list D L d s + hit_list D L s d := by
  rcases hD with ⟨hD, _⟩ | ⟨hS, hF, _⟩
  · exact ((primitiveShift_identities hmod hhecke D hD).1 d s hd hs L hL).1
  · obtain ⟨_, hJ, hsum, hcoeff⟩ := ordinary_normalization
    have hL' : ∃ k : ℕ, L = 2 ^ k := by
      obtain ⟨k, hk⟩ := hL
      exact ⟨2 * k, hk.trans (by rw [pow_mul]; rfl)⟩
    have hz : chi r (s : ℤ) = -1 := by
      have hj : (1 : ℕ) ∈ shiftSet D.F D.S := by simp [hS, hF, hJ]
      simpa only [one_mul] using hsign 1 hj
    have h := ordinaryShiftIdentity d s L hd.1 hs.1 hL'
    rw [polar_eq_zero hL hr hrd hz, add_zero] at h
    have he (x : ℕ) (hx : D.ShiftIndex x) (t : ℤ) :
        shiftDivisorSum {1} x t = faberCoeff x t :=
      hcoeff hmod hhecke x hx.1 (hx.2.1.of_dvd_right (Nat.dvd_mul_right 6 D.M)) t
    simpa only [hit_list, hF, hS, hsum, hJ, LocalData.M, Finset.prod_empty,
      Finset.sum_singleton, Nat.cast_one, one_mul, he d hd, he s hs] using h.symm

private theorem exists_in_hit_list {D : LocalData} {L d s : ℕ}
    (h : hit_list D L d s ≠ 0) : ∃ j ∈ shiftSet D.F D.S, ∃ u > 0,
      u.Coprime (6 * D.M) ∧ L * u ^ 2 < j * s ∧
      shiftDivisorSum D.F d (↑(j * s - L * u ^ 2 : ℕ) : ℤ) = 1 := by
  classical
  obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u, hu, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [squareShiftRoots, Finset.mem_filter, Finset.mem_Icc] at hu
  have he : (↑(j * s - L * u ^ 2 : ℕ) : ℤ) = (j : ℤ) * s - L * (u : ℤ) ^ 2 := by
    rw [Int.natCast_sub hu.2.2.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  refine ⟨j, hj, u, hu.1.1, hu.2.1, hu.2.2, ?_⟩
  rw [he]
  exact Fin.eq_one_of_ne_zero _ hn

private theorem shift_le_bound {D : LocalData} {K : ℝ} (hD : D.RowAdmissible K) {j : ℕ}
    (hj : j ∈ shiftSet D.F D.S) : j ≤ shiftBound D.F D.S := by
  rcases hD with ⟨hD, _⟩ | ⟨hS, hF, _⟩
  · exact ((primitiveShiftSet_max D hD).2 j hj).1
  · have h : j = 1 := by simpa [hS, hF, ordinary_normalization.2.1] using hj
    simp [h, hS, hF, shiftBound]

private theorem unit_sq_mod24 {n : ℕ} (hn : n.Coprime 6) : (n : ZMod 24) ^ 2 = 1 := by
  simpa only [pow_two, Nat.cast_mul, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff ..).mpr (Reduction.mul_self_modEq_one hn)

private theorem hit_input_grade {D : LocalData} {l t : ℕ} (hl : l.Coprime 6)
    (hlg : l ≡ 5 * D.g [MOD 24]) (h : shiftDivisorSum D.F l (t : ℤ) ≠ 0) :
    t ≡ 19 [MOD 24] := by
  obtain ⟨f, hf, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hf' : f ∈ (l.gcd t).divisors := by simpa [shiftCommonDivisors] using hf
  have hfd := Nat.dvd_of_mem_divisors hf'
  have hfl := hfd.trans (Nat.gcd_dvd_left l t)
  have hft := hfd.trans (Nat.gcd_dvd_right l t)
  have hdiv : f ^ 2 ∣ l * t := by
    simpa only [pow_two] using Nat.mul_dvd_mul hfl hft
  let n := l * t / f ^ 2
  have harg : shiftDivisorArgument l (t : ℤ) f = (n : ℤ) := by
    simp only [n, shiftDivisorArgument, Int.natCast_div, Nat.cast_mul, Nat.cast_pow]
  have hcoeff : 24 ∣ (m : ℤ) * (n : ℤ) + 1 := by
    by_contra hh
    exact h (by simp [harg, partCoeff, hh])
  have hmod : (-1 : ℤ) ≡ (m : ℤ) * n [ZMOD 24] :=
    Int.modEq_iff_dvd.mpr (by simpa only [sub_neg_eq_add] using hcoeff)
  have hn : (m : ZMod 24) * (n : ZMod 24) = -1 := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff _ _ 24).mpr hmod.symm
  have hm' := (ZMod.natCast_eq_natCast_iff _ _ 24).mpr (D.valid m hm).2
  have hl' : (l : ZMod 24) = 5 * (D.g : ZMod 24) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ 24).mpr hlg
  have hmul := congrArg (fun v : ℕ ↦ (v : ZMod 24)) (Nat.div_mul_cancel hdiv)
  simp only [Nat.cast_mul, Nat.cast_pow, unit_sq_mod24 (hl.of_dvd_left hfl), mul_one] at hmul
  change (n : ZMod 24) = (l : ZMod 24) * t at hmul
  rw [hm', hmul, hl'] at hn
  have h5 : (5 : ZMod 24) * t = -1 := calc
    _ = 5 * (D.g : ZMod 24) ^ 2 * t := by rw [unit_sq_mod24 D.unit_grade, mul_one]
    _ = (D.g : ZMod 24) * (5 * D.g * t) := by ring
    _ = -1 := hn
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change (t : ZMod 24) = 19
  calc
    _ = 5 * (5 * (t : ZMod 24)) := by
      rw [← mul_assoc, show (5 : ZMod 24) * 5 = 1 by decide, one_mul]
    _ = 19 := by rw [h5]; decide

private theorem hit_input_signs {D : LocalData} {L a r t e j s u : ℕ}
    (hL : IsPowerOfFour L) (ha : a ≡ 1 [MOD D.M]) (hr : ∀ p ∈ D.S, chi p (r : ℤ) = 1)
    (hj : j ∈ shiftSet D.F D.S) (hu : u.Coprime (6 * D.M)) (hs : L * u ^ 2 ≤ j * s)
    (he : e ∣ a) (ht : e ^ 2 * t = a * r * (j * s - L * u ^ 2)) :
    ∀ p ∈ D.S, chi p (-(t : ℤ)) = 1 := by
  classical
  intro p hp
  have hpp := (D.primes p hp).1
  have hpo := hpp.odd_of_ne_two (by have := (D.primes p hp).2; omega)
  have hpM := local_dvd_modulus hp
  have hjM : D.M ∣ j := by
    simp only [shiftSet, Finset.mem_filter] at hj
    exact hj.2.2.2.1
  have hpu := hu.of_dvd_right (hpM.trans (Nat.dvd_mul_left D.M 6))
  have hpe : e.Coprime p :=
    (coprime_of_chi_nonzero hpp (by rw [chi_one_of_seed ha hp]; exact one_ne_zero)).of_dvd_left he
  have hjz : (↑(j * s) : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr
    (Nat.modEq_zero_iff_dvd.mpr ((hpM.trans hjM).trans (Nat.dvd_mul_right j s)))
  have hw : -(↑(j * s - L * u ^ 2 : ℕ) : ℤ) ≡ (L : ℤ) * (u : ℤ)^2 [ZMOD (p : ℤ)] := by
    rw [Int.natCast_sub hs, neg_sub, Nat.cast_mul, Nat.cast_pow]
    simpa only [sub_zero] using (Int.ModEq.refl ((L : ℤ) * (u : ℤ)^2)).sub hjz
  have hχw : chi p (-(↑(j * s - L * u ^ 2 : ℕ) : ℤ)) = 1 := by
    have hgu : (u : ℤ).gcd p = 1 := by simpa [Nat.Coprime, Int.gcd] using hpu
    simp only [chi, jacobiSym.mod_left' hw, jacobiSym.mul_left, chi_four_pow hL hpo,
      jacobiSym.sq_one' hgu, mul_one]
  have ht' : (e : ℤ)^2 * -(t : ℤ) = (a : ℤ) * r * -(↑(j * s - L * u ^ 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, mul_neg] using congrArg (fun v : ℕ ↦ -(v : ℤ)) ht
  have hge : (e : ℤ).gcd p = 1 := by simpa [Nat.Coprime, Int.gcd] using hpe
  simpa only [chi, jacobiSym.mul_left, jacobiSym.sq_one' hge, chi_one_of_seed ha hp,
    hr p hp, hχw, one_mul, mul_one] using congrArg (chi p) ht'

private theorem hit_from_one_list {D : LocalData} {K P Q : ℝ} {L a b l l' r r' : ℕ}
    (hD : D.RowAdmissible K) (hL : IsPowerOfFour L) (ha : 0 < a) (haM : a ≡ 1 [MOD D.M])
    (hl : l.Prime) (hl6 : l.Coprime 6) (hlg : l ≡ 5 * D.g [MOD 24]) (hr : r.Prime) (hr3 : 3 < r)
    (hrs : ∀ p ∈ D.S, chi p (r : ℤ) = 1) (haQ : (a : ℝ) < Q) (hPQ : 2 * Q < P)
    (hlP : P ≤ (l : ℝ)) (hl'P : (l' : ℝ) ≤ 2 * P) (hrQ : (r : ℝ) ≤ 2 * Q)
    (hr'Q : (r' : ℝ) ≤ 2 * Q)
    (hsign : ∀ j ∈ shiftSet D.F D.S, chi r (↑(j * (b * l' * r')) : ℤ) = -1)
    (hlist : hit_list D L (a * l * r) (b * l' * r') ≠ 0) :
    ∃ t : ℕ, RowInputIndex D t ∧ shiftDivisorSum D.F l t = 1 ∧
      (t : ℝ) ≤ 8 * (a : ℝ) * b * shiftBound D.F D.S * P * Q ^ 2 ∧
      Hits ((l, l'), (r, r')) l t L a b (shiftSet D.F D.S) := by
  obtain ⟨j, hj, u, hu, huM, hus, hsum⟩ := exists_in_hit_list hlist
  let s := b * l' * r'
  let w := j * s - L * u ^ 2
  have hw0 : 0 < w := Nat.sub_pos_of_lt hus
  have hw : L * u ^ 2 + w = j * s := Nat.add_sub_of_le hus.le
  have hrw : r.Coprime w := by
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have hmod : j * s ≡ L * u ^ 2 [MOD r] := by
      rw [← hw]
      simpa only [add_zero] using
        (Nat.ModEq.refl (L * u ^ 2)).add (Nat.modEq_zero_iff_dvd.mpr h)
    have hmod' : (↑(j * s) : ℤ) ≡ (L : ℤ) * (u : ℤ)^2 [ZMOD (r : ℤ)] := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using Int.natCast_modEq_iff.mpr hmod
    exact chi_not_neg_one_of_square hL (hr.odd_of_ne_two (by omega)) hmod' (hsign j hj)
  have hQ0 : 0 ≤ Q := (Nat.cast_nonneg a).trans haQ.le
  have hP0 : 0 ≤ P := (mul_nonneg (by norm_num) hQ0).trans hPQ.le
  have hlar : ¬ l ∣ a * r := by
    have hQa : Q ≤ 2 * Q := by linarith
    have hal : a < l := by exact_mod_cast (haQ.trans_le hQa).trans (hPQ.trans_le hlP)
    have hrl : r < l := by exact_mod_cast hrQ.trans_lt (hPQ.trans_le hlP)
    intro h
    rcases hl.dvd_mul.mp h with h | h
    · exact hal.not_ge (Nat.le_of_dvd ha h)
    · exact hrl.not_ge (Nat.le_of_dvd hr.pos h)
  rw [shiftDivisorSum_descent D.F a l r w ha hr.pos hw0 hl hlar hrw] at hsum
  obtain ⟨e, he, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero)
  have he0 := Nat.pos_of_mem_divisors he
  have hed := Nat.dvd_of_mem_divisors he
  have hea := hed.trans (Nat.gcd_dvd_left a w)
  have hew := hed.trans (Nat.gcd_dvd_right a w)
  let t := a / e * r * (w / e)
  have ht1 : shiftDivisorSum D.F l (t : ℤ) = 1 := Fin.eq_one_of_ne_zero _ ht
  have ht0 : 0 < t :=
    mul_pos (mul_pos (Nat.div_pos (Nat.le_of_dvd ha hea) he0) hr.pos)
      (Nat.div_pos (Nat.le_of_dvd hw0 hew) he0)
  have hte : e ^ 2 * t = a * r * w := calc
    _ = (a / e * e) * r * (w / e * e) := by dsimp [t]; ring
    _ = _ := by rw [Nat.div_mul_cancel hea, Nat.div_mul_cancel hew]
  have hjJ : (j : ℝ) ≤ shiftBound D.F D.S := by exact_mod_cast shift_le_bound hD hj
  have hwle : (w : ℝ) ≤ (shiftBound D.F D.S : ℝ) * b * (2 * P) * (2 * Q) := calc
    _ ≤ (j : ℝ) * b * l' * r' := by
      have h : w ≤ j * b * l' * r' := by
        simpa only [w, s, mul_assoc] using Nat.sub_le (j * s) (L * u ^ 2)
      exact_mod_cast h
    _ ≤ _ := by gcongr
  have htle : (t : ℝ) ≤ 8 * (a : ℝ) * b * shiftBound D.F D.S * P * Q ^ 2 := calc
    _ ≤ (a : ℝ) * r * w := by
      have h : t ≤ a * r * w := by
        dsimp [t]
        gcongr <;> apply Nat.div_le_self
      exact_mod_cast h
    _ ≤ (a : ℝ) * (2 * Q) * ((shiftBound D.F D.S : ℝ) * b * (2 * P) * (2 * Q)) := by gcongr
    _ = _ := by ring
  refine ⟨t, ⟨ht0, hit_input_grade hl6 hlg (ht1 ▸ one_ne_zero), ?_⟩, ht1, htle, Or.inl ?_⟩
  · exact hit_input_signs hL haM hrs hj huM hus.le hea hte
  · exact ⟨rfl, j, hj, u, hu, e, he0, hea, by simpa only [s, mul_assoc] using hus,
      by simpa only [w, s, mul_assoc] using hew, by simp only [t, w, s, mul_assoc]⟩

/-- A selected nonzero entry gives an input in one of the specified rows, with the
auxiliary prime still dividing that input (`lem:manyinputs`). -/
@[blueprint "lem_rows_hit_exists"]
theorem exists_hit (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke) (D : LocalData) (K : ℝ) (hD : D.RowAdmissible K)
    (R : RowPrimeClass D) (hR : R.MatchesHecke) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (haM : a ≡ 1 [MOD D.M]) (hbM : b ≡ 1 [MOD D.M]) (ha6 : a.Coprime 6) (hb6 : b.Coprime 6)
    (P Q : ℝ) (hPQ : 2 * Q < P) (hQ : max (max (a : ℝ) b) 3 < Q)
    (A T : Finset ℕ) (hA : A ⊆ dyadicPrimes R.RowPrime P)
    (hT : T ⊆ dyadicPrimes R.SquareClassPrime Q) (z : (ℕ × ℕ) × (ℕ × ℕ))
    (hz : z ∈ tuples A T (shiftSet D.F D.S) a b)
    (hentry : shiftSum D.F D.S R.L (a * z.1.1 * z.2.1) (b * z.1.2 * z.2.2) = 1) :
    ∃ k ∈ A, ∃ t : ℕ, RowInputIndex D t ∧ shiftDivisorSum D.F k t = 1 ∧
      (t : ℝ) ≤ 8 * (a : ℝ) * b * shiftBound D.F D.S * P * Q ^ 2 ∧
      Hits z k t R.L a b (shiftSet D.F D.S) := by
  classical
  rcases z with ⟨⟨l, l'⟩, ⟨r, r'⟩⟩
  simp only [tuples, Finset.mem_filter, Finset.mem_product] at hz
  obtain ⟨⟨⟨hlA, hl'A⟩, hrT, hr'T⟩, _, hsign⟩ := hz
  have haQ := ((le_max_left (a : ℝ) b).trans (le_max_left _ (3 : ℝ))).trans_lt hQ
  have hbQ := ((le_max_right (a : ℝ) b).trans (le_max_left _ (3 : ℝ))).trans_lt hQ
  have hQ0 : 0 ≤ Q := (Nat.cast_nonneg a).trans haQ.le
  have hP0 : 0 ≤ P := (mul_nonneg (by norm_num) hQ0).trans hPQ.le
  obtain ⟨hl, hlP, hlu, hl3, hlf, hls⟩ := prime_of_dyadic hP0 (hA hlA)
  obtain ⟨hl', hl'P, hl'u, hl'3, hl'f, hl's⟩ := prime_of_dyadic hP0 (hA hl'A)
  obtain ⟨hr, _, hru, hr3, _, hrs⟩ := prime_of_dyadic hQ0 (hT hrT)
  obtain ⟨hr', _, hr'u, hr'3, _, hr's⟩ := prime_of_dyadic hQ0 (hT hr'T)
  let d := a * l * r
  let s := b * l' * r'
  have hd := shift_index_of_product ha ha6 haM hl hl3 hr hr3 hls hrs
  have hs := shift_index_of_product hb hb6 hbM hl' hl'3 hr' hr'3 hl's hr's
  have hsign₁ (j : ℕ) (hj : j ∈ shiftSet D.F D.S) : chi r (↑(j * s) : ℤ) = -1 := by
    simpa only [s, mul_assoc] using (hsign j hj).1
  have hsign₂ (j : ℕ) (hj : j ∈ shiftSet D.F D.S) : chi r' (↑(j * d) : ℤ) = -1 := by
    simpa only [d, mul_assoc] using (hsign j hj).2
  change shiftSum D.F D.S R.L d s = 1 at hentry
  rw [shiftSum_eq_hit_lists hmod hhecke hD R.power_scale hd hs
    (hr.odd_of_ne_two (by omega)) (Nat.dvd_mul_left r (a * l)) hsign₁] at hentry
  by_cases h : hit_list D R.L d s = 0
  · rw [h, zero_add] at hentry
    obtain ⟨t, ht, ht1, htle, hhit⟩ := hit_from_one_list hD R.power_scale hb hbM hl'
      (prime_coprime_six hl' hl'3) ((hR l' hl' hl'3 hl'f).1.trans R.alpha_grade)
      hr' hr'3 hr's hbQ hPQ hl'P hlu hr'u hru hsign₂ (hentry ▸ one_ne_zero)
    refine ⟨l', hl'A, t, ht, ht1, ?_, hhit.symm⟩
    calc
      (t : ℝ) ≤ 8 * (b : ℝ) * a * shiftBound D.F D.S * P * Q ^ 2 := htle
      _ = _ := by ring
  · obtain ⟨t, ht, ht1, htle, hhit⟩ := hit_from_one_list hD R.power_scale ha haM hl
      (prime_coprime_six hl hl3) ((hR l hl hl3 hlf).1.trans R.alpha_grade)
      hr hr3 hrs haQ hPQ hlP hl'u hru hr'u hsign₁ h
    exact ⟨l, hlA, t, ht, ht1, htle, hhit⟩

end PartitionParityEtaPowers.Rows
