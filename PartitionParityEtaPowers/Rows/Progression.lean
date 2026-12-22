/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Pow
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveShiftSetMax

/-! # A residue class yielding the prescribed column signs -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

private theorem chi_eq_quadraticChar {p : ℕ} [Fact p.Prime] (a : ℤ) :
    chi p a = quadraticChar (ZMod p) (a : ZMod p) := by
  rw [chi, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]

private theorem chi_eq_of_modEq {p a b : ℕ} [Fact p.Prime] (h : a ≡ b [MOD p]) :
    chi p (a : ℤ) = chi p (b : ℤ) := by
  rw [chi_eq_quadraticChar, chi_eq_quadraticChar, Int.cast_natCast, Int.cast_natCast,
    (ZMod.natCast_eq_natCast_iff a b p).mpr h]

private theorem two_ne_zero_zmod {p : ℕ} (hp : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

/-- Lift a unit square root, with the constant term allowed to be signed.
Used in `prop:alternative`. -/
private theorem lift_square_congruence {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (c : ℤ) (v : ℕ) (hv : (v : ZMod p) ≠ 0)
    (hroot : (p : ℤ) ∣ (v : ℤ) ^ 2 + c) (n : ℕ) :
    ∃ u : ℕ, u ≡ v [MOD p] ∧ (p : ℤ) ^ n ∣ (u : ℤ) ^ 2 + c := by
  induction n with
  | zero => exact ⟨v, Nat.ModEq.refl _, by simp⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨v, Nat.ModEq.refl _, by simpa using hroot⟩
    obtain ⟨u, huv, q, hq⟩ := ih
    have hu : (u : ZMod p) ≠ 0 := by
      rwa [(ZMod.natCast_eq_natCast_iff u v p).mpr huv]
    have hpz : (p : ZMod p) ^ n = 0 := by rw [ZMod.natCast_self, zero_pow hn]
    let k : ZMod p := -(q : ZMod p) / (2 * (u : ZMod p))
    have hk : k * (2 * (u : ZMod p)) = -(q : ZMod p) :=
      div_mul_cancel₀ _ (mul_ne_zero (two_ne_zero_zmod hp) hu)
    let w := u + k.val * p ^ n
    have hw : w ≡ u [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff w u p).mp
      simp only [w, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hpz, mul_zero, add_zero]
    have hqk : (p : ℤ) ∣ q + 2 * (u : ℤ) * (k.val : ℤ) + (p : ℤ) ^ n * (k.val : ℤ) ^ 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val, hpz, zero_mul, add_zero]
      rw [mul_comm (2 * (u : ZMod p)) k, hk, add_neg_cancel]
    have hdiff : (w : ℤ) ^ 2 + c =
        (p : ℤ) ^ n * (q + 2 * (u : ℤ) * (k.val : ℤ) + (p : ℤ) ^ n * (k.val : ℤ) ^ 2) := by
      simp only [w, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      linear_combination hq
    refine ⟨w, hw.trans huv, ?_⟩
    rw [hdiff, pow_succ]
    exact Int.mul_dvd_mul dvd_rfl hqk

private theorem exists_sign_residue {p : ℕ} [Fact p.Prime] (hp : 3 < p) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : ∃ y : ℕ, chi p (y : ℤ) = ε := by
  obtain ⟨z, hz⟩ : ∃ z : ZMod p, quadraticChar (ZMod p) z = ε := by
    rcases hε with rfl | rfl
    · exact ⟨1, map_one _⟩
    · apply quadraticChar_exists_neg_one
      rw [ZMod.ringChar_zmod_n]
      omega
  refine ⟨z.val, ?_⟩
  simpa only [chi_eq_quadraticChar, Int.cast_natCast, ZMod.natCast_zmod_val] using hz

private theorem pow_four_grade {k : ℕ} (hk : 2 ≤ k) : (4 : ℕ) ^ k ≡ 16 [MOD 24] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.add_succ, pow_succ]
    exact (ih.mul_right 4).trans (by decide)

private theorem square_grade {u : ℕ} (hu : u ≡ 1 [MOD 6]) : u ^ 2 ≡ 1 [MOD 24] := by
  have htest : ∀ x : Fin 24, x.val % 6 = 1 → x.val ^ 2 ≡ 1 [MOD 24] := by decide
  have hm : (u % 24) % 6 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 24)]
    exact hu
  exact ((Nat.mod_modEq u 24).symm.pow 2).trans (htest ⟨_, Nat.mod_lt _ (by decide)⟩ hm)

/-- Tune the last digit of each lifted square root to prescribe the local
sign of the quotient in `prop:alternative`. -/
@[blueprint "lem_rows_progression"]
theorem exists_column_progression (D : LocalData) (hD : D.Restricted) (B t : ℕ)
    (hB : IsPowerOfFour B) (hB₀ : 16 ≤ B) (ht : RowInputIndex D t) :
    let J := shiftBound D.F D.S
    ∃ a : ℕ, ∀ u : ℕ, 0 < u → u ≡ a [MOD 6 * J * D.M] →
      u ≡ 1 [MOD 6] ∧ u.Coprime D.M ∧ J ∣ B * t + u ^ 2 ∧
        D.ShiftIndex ((B * t + u ^ 2) / J) := by
  classical
  intro J
  obtain ⟨k, rfl⟩ := hB
  have hk : 2 ≤ k := by
    by_contra! h
    have h' : k = 0 ∨ k = 1 := by omega
    rcases h' with rfl | rfl <;> norm_num at hB₀
  have hJmem : J ∈ shiftSet D.F D.S := (primitiveShiftSet_max D hD).1
  simp only [shiftSet, Finset.mem_filter] at hJmem
  obtain ⟨hJ, hJS, hMJ, _⟩ := hJmem.2
  have hpM (p : ℕ) (hp : p ∈ D.S) : p ∣ D.M := Finset.dvd_prod_of_mem id hp
  have hpJ (p : ℕ) (hp : p ∈ D.S) : p ∣ J := (hpM p hp).trans hMJ
  have hJS' : J.primeFactors = D.S := by
    apply Finset.Subset.antisymm hJS
    exact fun p hp ↦ (D.primes p hp).1.mem_primeFactors (hpJ p hp) hJ.ne'
  let m (p : ℕ) := p ^ (J.factorization p + 1)
  have hprod : ∏ p ∈ D.S, m p = J * D.M := by
    simp only [m, pow_succ, Finset.prod_mul_distrib, LocalData.M, id_eq]
    rw [← hJS', ← Nat.prod_primeFactors_pow_factorization hJ.ne']
  have hpw : Set.Pairwise (↑D.S : Set ℕ) (fun p q ↦ (m p).Coprime (m q)) := by
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (D.primes p hp).1 (D.primes q hq).1 hpq
  have hpwm (p : ℕ) (hp : p ∈ D.S) : m p ∣ J * D.M :=
    hprod ▸ Finset.dvd_prod_of_mem m hp
  have hpm (p : ℕ) : p ∣ m p := by
    simp only [m, pow_succ]
    exact Nat.dvd_mul_left _ _
  have hzn : ∀ p ∈ D.S, ∃ y : ℕ, chi p (y : ℤ) = D.sigma p := by
    intro p hp
    let : Fact p.Prime := ⟨(D.primes p hp).1⟩
    exact exists_sign_residue (D.primes p hp).2 (D.signs p hp)
  choose! y hy using hzn
  -- First choose a single target for the quotient, with the prescribed local signs.
  have hpp : Set.Pairwise (↑D.S : Set ℕ) Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (D.primes p hp).1 (D.primes q hq).1).mpr hpq
  obtain ⟨Y, hY⟩ := Nat.chineseRemainderOfFinset y id D.S
    (fun p hp ↦ (D.primes p hp).1.ne_zero) hpp
  let c : ℤ := ((4 ^ k : ℕ) : ℤ) * t - (J : ℤ) * Y
  -- Prescribing `J * Y` leaves the lifts up to `p ^ v_p(J)` unchanged, and sets
  -- the final digit so the quotient is `Y` modulo `p`.
  have hroots : ∀ p ∈ D.S, ∃ r : ℕ, ¬ p ∣ r ∧ r ^ 2 + 4 ^ k * t ≡ J * Y [MOD m p] := by
    intro p hp
    let : Fact p.Prime := ⟨(D.primes p hp).1⟩
    have hp₃ := (D.primes p hp).2
    have htχ : quadraticChar (ZMod p) (-(t : ZMod p)) = 1 := by
      simpa only [chi_eq_quadraticChar, Int.cast_neg, Int.cast_natCast] using ht.2.2 p hp
    have ht₀ : -(t : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, quadraticChar_zero] at htχ
      exact zero_ne_one htχ
    obtain ⟨x, hx⟩ := (quadraticChar_one_iff_isSquare ht₀).mp htχ
    have hx₀ : x ≠ 0 := by
      intro hz
      exact ht₀ (by rw [hx, hz, zero_mul])
    let z : ZMod p := 2 ^ k * x
    have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ (two_ne_zero_zmod hp₃)) hx₀
    have hzsq : z ^ 2 = (4 : ZMod p) ^ k * -(t : ZMod p) := by
      have hfour : (2 : ZMod p) ^ 2 = 4 := by norm_num
      dsimp only [z]
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, hfour, pow_two x, ← hx]
    have hstart : (p : ℤ) ∣ (z.val : ℤ) ^ 2 + c := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [c, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat, Int.cast_ofNat]
      rw [hzsq, (ZMod.natCast_eq_zero_iff J p).mpr (hpJ p hp), zero_mul, sub_zero,
        mul_neg, neg_add_cancel]
    obtain ⟨r, hrv, hr⟩ := lift_square_congruence hp₃ c z.val
      (by simpa only [ZMod.natCast_zmod_val] using hz) hstart (J.factorization p + 1)
    refine ⟨r, ?_, ?_⟩
    · intro hd
      apply hz
      rw [← ZMod.natCast_zmod_val z, ← (ZMod.natCast_eq_natCast_iff r z.val p).mpr hrv]
      exact (ZMod.natCast_eq_zero_iff r p).mpr hd
    · apply Nat.ModEq.symm
      apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      simpa only [m, c, Int.natCast_add, Int.natCast_sub, Int.natCast_mul, Int.natCast_pow,
        add_sub_assoc] using hr
  choose! r hr using hroots
  obtain ⟨a₀, ha₀⟩ := Nat.chineseRemainderOfFinset r m D.S
    (fun p hp ↦ pow_ne_zero _ (D.primes p hp).1.ne_zero) hpw
  have h6 : Nat.Coprime 6 (J * D.M) := by
    rw [← hprod]
    apply Nat.Coprime.prod_right
    intro p hp
    have hp₃ := (D.primes p hp).2
    have h2p := (Nat.coprime_primes Nat.prime_two (D.primes p hp).1).mpr (by omega)
    have h3p := (Nat.coprime_primes Nat.prime_three (D.primes p hp).1).mpr (by omega)
    exact (h2p.mul_left h3p).pow_right _
  obtain ⟨a, ha6, ha⟩ := Nat.chineseRemainder h6 1 a₀
  refine ⟨a, fun u hu hua ↦ ?_⟩
  have hu6 := (hua.of_dvd ((Nat.dvd_mul_right 6 J).trans (Nat.dvd_mul_right _ _))).trans ha6
  have hum : u ≡ a₀ [MOD J * D.M] :=
    (hua.of_dvd (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_left _ _)).trans ha
  have hur (p : ℕ) (hp : p ∈ D.S) : u ≡ r p [MOD m p] :=
    (hum.of_dvd (hpwm p hp)).trans (ha₀ p hp)
  have huM : u.Coprime D.M := by
    apply Nat.Coprime.prod_right
    intro p hp
    refine ((D.primes p hp).1.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    apply (hr p hp).1
    exact Nat.modEq_zero_iff_dvd.mp
      (((hur p hp).of_dvd (hpm p)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hN : u ^ 2 + 4 ^ k * t ≡ J * Y [MOD J * D.M] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [Int.natCast_dvd, ← hprod]
    refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hpq ↦
      Nat.coprime_iff_isRelPrime.mp (hpw hp hq hpq)) (fun p hp ↦ ?_)
    exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp
      ((((hur p hp).pow 2).add_right _).trans (hr p hp).2))
  rw [Nat.add_comm] at hN
  have hd : J ∣ 4 ^ k * t + u ^ 2 := Nat.modEq_zero_iff_dvd.mp
    ((hN.of_dvd (Nat.dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)))
  refine ⟨hu6, huM, hd, ?_⟩
  let s := (4 ^ k * t + u ^ 2) / J
  have hs : J * s = 4 ^ k * t + u ^ 2 := Nat.mul_div_cancel' hd
  have hsY : s ≡ Y [MOD D.M] := Nat.ModEq.mul_left_cancel' hJ.ne' (by rw [hs]; exact hN)
  have hsign (p : ℕ) (hp : p ∈ D.S) : chi p (s : ℤ) = D.sigma p := by
    let : Fact p.Prime := ⟨(D.primes p hp).1⟩
    exact (chi_eq_of_modEq ((hsY.of_dvd (hpM p hp)).trans (hY p hp))).trans (hy p hp)
  have hsM : s.Coprime D.M := by
    apply Nat.Coprime.prod_right
    intro p hp
    let : Fact p.Prime := ⟨(D.primes p hp).1⟩
    refine ((D.primes p hp).1.coprime_iff_not_dvd.mpr ?_).symm
    intro hd'
    have hsign' := hsign p hp
    rw [chi_eq_quadraticChar, Int.cast_natCast, (ZMod.natCast_eq_zero_iff s p).mpr hd',
      quadraticChar_zero] at hsign'
    rcases D.signs p hp with h | h <;> omega
  have hgrade : J * s ≡ 17 [MOD 24] := by
    rw [hs]
    exact (((pow_four_grade hk).mul ht.2.1).add (square_grade hu6)).trans (by decide)
  have hs6 : s.Coprime 6 := by
    have hs6' : (J * s).Coprime 6 := Nat.coprime_of_mul_modEq_one 5
      (((hgrade.of_dvd (by decide : 6 ∣ 24)).mul_right 5).trans (by decide))
    exact hs6'.of_dvd_left (Nat.dvd_mul_left _ _)
  have hN₀ : 0 < 4 ^ k * t + u ^ 2 := Nat.add_pos_right _ (Nat.pow_pos hu)
  exact ⟨Nat.div_pos (Nat.le_of_dvd hN₀ hd) hJ, hs6.mul_right hsM, hsign⟩

end PartitionParityEtaPowers.Rows
