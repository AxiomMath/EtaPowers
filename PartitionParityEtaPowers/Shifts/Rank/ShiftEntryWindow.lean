/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Int.ModEq
public import PartitionParityEtaPowers.ShiftObjects

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Shifts.EtaProfile
import PartitionParityEtaPowers.Shifts.Faber.LaurentFrobenius
import PartitionParityEtaPowers.Shifts.Faber.Normalization

/-! # Shift entries in a short column window -/

public section

namespace PartitionParityEtaPowers.Shifts

open scoped BigOperators

noncomputable section

private abbrev F := ZMod 2
private abbrev LS := LaurentSeries F
private abbrev etaL : LS := (etaSeries : LS)
private abbrev faberEval (n : ℕ) : LS :=
  (faberPolynomial n).eval₂ (algebraMap F LS) etaL⁻¹

private theorem etaCoeff_zero_below {j n : ℕ} (h : n < j) : etaCoeff j n = 0 :=
  by_contra fun hn ↦ (not_le_of_gt h) ((etaCoeff_profile j).2 n hn).1

private theorem etaL_pow_coeff (j n : ℕ) : (etaL ^ j).coeff (n : ℤ) = etaCoeff j n := by
  rw [← PowerSeries.coe_pow, LaurentSeries.coeff_coe_powerSeries]
  rfl

private theorem etaL_coeff_one : etaL.coeff 1 = 1 := by
  simpa only [pow_one, Nat.cast_one] using (etaL_pow_coeff 1 1).trans (etaCoeff_profile 1).1

private theorem etaL_ne_zero : etaL ≠ 0 := by
  intro h
  have hc := etaL_coeff_one
  rw [h, HahnSeries.coeff_zero] at hc
  exact zero_ne_one hc

private theorem etaL_support {t : ℤ} (h : etaL.coeff t ≠ 0) :
    1 ≤ t ∧ t ≡ 1 [ZMOD 24] := by
  have ht : 0 ≤ t := by
    by_contra! hn
    exact h (by simp [PowerSeries.coeff_coe, hn])
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = ↑n := ⟨t.toNat, (Int.toNat_of_nonneg ht).symm⟩
  have hc : etaCoeff 1 n ≠ 0 := by simpa only [pow_one, ← etaL_pow_coeff] using h
  obtain ⟨hn, hm⟩ := (etaCoeff_profile 1).2 n hc
  change n % 24 = 1 % 24 at hm
  change 1 ≤ (n : ℤ) ∧ (n : ℤ) % 24 = 1 % 24
  omega

private theorem faberEval_sum (n : ℕ) :
    faberEval n = ∑ j ∈ Finset.Icc 1 n, algebraMap F LS (etaCoeff j n) * etaL⁻¹ ^ j := by
  simp only [faberEval, faberPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

private theorem coeff_algebraMap_mul (a : F) (x : LS) (t : ℤ) :
    (algebraMap F LS a * x).coeff t = a * x.coeff t := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]

private theorem etaL_pow_mul_inv_pow {L j : ℕ} (hj : j ≤ L) :
    etaL ^ L * etaL⁻¹ ^ j = etaL ^ (L - j) := by
  calc
    etaL ^ L * etaL⁻¹ ^ j = etaL ^ (L - j) * (etaL ^ j * etaL⁻¹ ^ j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ = etaL ^ (L - j) := by rw [← mul_pow, mul_inv_cancel₀ etaL_ne_zero, one_pow, mul_one]

private theorem shiftMatrix_eq_coeff {L r n : ℕ} (hn : n < L) :
    shiftMatrix L r n = (etaL ^ L * faberEval n).coeff (r : ℤ) := by
  calc
    shiftMatrix L r n = ∑ j ∈ Finset.Ioo 0 L, etaCoeff j n * etaCoeff (L - j) r := by
      unfold shiftMatrix
      refine Finset.sum_bij (fun j _ ↦ L - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ioo] at hj ⊢
        omega
      · intro i hi j hj h
        rw [Finset.mem_Ioo] at hi hj
        omega
      · intro j hj
        have hj' := Finset.mem_Ioo.mp hj
        exact ⟨L - j, Finset.mem_Ioo.mpr (by omega), by omega⟩
      · intro j hj
        rw [Nat.sub_sub_self (Finset.mem_Ioo.mp hj).2.le, mul_comm]
    _ = ∑ j ∈ Finset.Icc 1 n, etaCoeff j n * etaCoeff (L - j) r := by
      symm
      apply Finset.sum_subset
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_Ioo.mpr (by omega)
      · intro j hj hj'
        rw [Finset.mem_Ioo] at hj
        rw [Finset.mem_Icc] at hj'
        rw [etaCoeff_zero_below (show n < j by omega), zero_mul]
    _ = (etaL ^ L * faberEval n).coeff (r : ℤ) := by
      rw [faberEval_sum, Finset.mul_sum]
      change _ = HahnSeries.coeff.addMonoidHom (r : ℤ) (∑ j ∈ Finset.Icc 1 n, _)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [HahnSeries.coeff.addMonoidHom_apply, mul_left_comm, etaL_pow_mul_inv_pow,
        coeff_algebraMap_mul, etaL_pow_coeff]
      exact ((Finset.mem_Icc.mp hj).2.trans hn.le)

private theorem faberEval_order (n : ℕ) :
    ((-(n : ℤ)) : WithTop ℤ) ≤ (faberEval n).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro t ht
  have ht' : t < -(n : ℤ) := by exact_mod_cast ht
  by_cases hn : n = 0
  · subst n
    simp [faberEval, faberPolynomial]
  · have hnorm := ((faberNormalization n (Nat.pos_of_ne_zero hn)).1 (faberPolynomial n)).mpr rfl
    exact (hnorm t (by omega)).trans (ite_eq_right ht'.ne)

private theorem etaL_pow_tail_order (k : ℕ) :
    ((25 * ((2 ^ k : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (etaL ^ (2 ^ k : ℕ) - HahnSeries.single ((2 ^ k : ℕ) : ℤ) 1).orderTop := by
  let B : ℕ := 2 ^ k
  have hB : 0 < B := pow_pos (by decide) k
  have hB' : 0 < (B : ℤ) := by exact_mod_cast hB
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro t ht
  have ht' : t < 25 * (B : ℤ) := by exact_mod_cast ht
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change (etaL ^ (2 ^ k : ℕ) - HahnSeries.single (B : ℤ) 1).coeff t = 0
  rw [HahnSeries.coeff_sub, laurentCoeff_pow_char_pow 2 k]
  change (if (B : ℤ) ∣ t then etaL.coeff (t / (B : ℤ)) ^ B else 0) - _ = 0
  by_cases he : t = (B : ℤ)
  · subst t
    have hdiv := EuclideanDomain.div_self hB'.ne'
    simp [hdiv, etaL_coeff_one]
  · rw [HahnSeries.coeff_single_of_ne he, sub_zero]
    split_ifs with hd
    · have hm := Int.ediv_mul_cancel hd
      have hsmall : t / (B : ℤ) < 25 := by
        by_contra! h
        have hb := mul_le_mul_of_nonneg_right h hB'.le
        omega
      have hne : t / (B : ℤ) ≠ 1 := by
        intro hh
        rw [hh, one_mul] at hm
        exact he hm.symm
      have hzero : etaL.coeff (t / (B : ℤ)) = 0 := by
        by_contra hz
        obtain ⟨ha, hg⟩ := etaL_support hz
        change (t / (B : ℤ)) % 24 = 1 % 24 at hg
        omega
      rw [hzero, zero_pow hB.ne']
    · rfl

-- Separate the initial `q` from the eta series and collect the exponents divided by 24.
private def etaUnit : PowerSeries F :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (24 * n + 1) etaSeries

private abbrev expand24 : PowerSeries F →ₐ[F] PowerSeries F := PowerSeries.expand 24 (by decide)

private abbrev expand24L : PowerSeries F →+* LS :=
  (HahnSeries.ofPowerSeries ℤ F).comp expand24.toRingHom

private theorem etaSeries_eq_X_mul : etaSeries = PowerSeries.X * expand24 etaUnit := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have h := etaCoeff_zero_below (j := 1) (n := 0) (by decide)
    simpa [etaCoeff, PowerSeries.coeff_zero_eq_constantCoeff] using h
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    by_cases hd : 24 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [PowerSeries.coeff_expand_mul, etaUnit, PowerSeries.coeff_mk]
    · rw [PowerSeries.coeff_expand, ite_eq_right hd]
      by_contra h
      have h' : etaCoeff 1 (n + 1) ≠ 0 := by simpa [etaCoeff] using h
      have hg := ((etaCoeff_profile 1).2 (n + 1) h').2
      change (n + 1) % 24 = 1 % 24 at hg
      omega

private theorem etaUnit_constant : PowerSeries.constantCoeff etaUnit = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, etaUnit, PowerSeries.coeff_mk]
  simpa [etaCoeff] using (etaCoeff_profile 1).1

private theorem etaL_inv : etaL⁻¹ = HahnSeries.single (-1 : ℤ) 1 *
    expand24L (PowerSeries.invOfUnit etaUnit 1) := by
  have he : etaL = HahnSeries.single (1 : ℤ) 1 * expand24L etaUnit := by
    calc
      etaL = ((PowerSeries.X * expand24 etaUnit : PowerSeries F) : LS) := by
        exact congrArg (fun x : PowerSeries F ↦ (x : LS)) etaSeries_eq_X_mul
      _ = _ := by rw [PowerSeries.coe_mul, PowerSeries.coe_X]; rfl
  apply inv_eq_of_mul_eq_one_right
  calc
    etaL * (HahnSeries.single (-1 : ℤ) 1 * expand24L (PowerSeries.invOfUnit etaUnit 1)) =
        (HahnSeries.single (1 : ℤ) 1 * HahnSeries.single (-1 : ℤ) 1) *
          expand24L (etaUnit * PowerSeries.invOfUnit etaUnit 1) := by
      rw [he, map_mul]
      ac_rfl
    _ = 1 := by
      rw [PowerSeries.mul_invOfUnit _ _ etaUnit_constant, map_one expand24L, mul_one,
        HahnSeries.single_mul_single]
      simp [HahnSeries.single_zero_one]

private theorem expand24L_coeff_dvd {U : PowerSeries F} {t : ℤ}
    (h : (expand24L U).coeff t ≠ 0) : (24 : ℤ) ∣ t := by
  change ((expand24 U : PowerSeries F) : LS).coeff t ≠ 0 at h
  rw [PowerSeries.coeff_coe] at h
  split_ifs at h with ht
  · exact (h rfl).elim
  · rw [PowerSeries.coeff_expand] at h
    exact Int.natCast_dvd.mpr (by by_contra hn; simp [hn] at h)

private theorem etaL_inv_pow_grade {j : ℕ} {t : ℤ} (h : (etaL⁻¹ ^ j).coeff t ≠ 0) :
    t ≡ -(j : ℤ) [ZMOD 24] := by
  rw [etaL_inv, mul_pow, HahnSeries.single_pow, ← map_pow, one_pow,
    HahnSeries.coeff_single_mul, one_mul, Int.nsmul_eq_mul, mul_neg, mul_one] at h
  have hd := expand24L_coeff_dvd h
  change t % 24 = (-(j : ℤ)) % 24
  omega

/-- The shift entry vanishes below the sum-of-indices threshold, agrees with a
shifted Faber coefficient in the short window, and the Faber coefficient is
supported in a single grade (`eq:shift`, `lem:rank`). -/
@[blueprint "lem_rank_shift_entry_window"]
theorem rank_shift_entry_window :
    (∀ L r n : ℕ, r + n < L → shiftMatrix L r n = 0) ∧
      (∀ L r n k : ℕ, L = 2 ^ k → n < L → r + n < 25 * L →
        shiftMatrix L r n = faberCoeff n ((r : ℤ) - (L : ℤ))) ∧
      ∀ (n : ℕ) (t : ℤ), faberCoeff n t ≠ 0 → t ≡ -(n : ℤ) [ZMOD 24] := by
  refine ⟨?_, ?_, ?_⟩
  · intro L r n h
    unfold shiftMatrix
    apply Finset.sum_eq_zero
    intro j hj
    by_contra hj'
    have hr := ((etaCoeff_profile j).2 r (left_ne_zero_of_mul hj')).1
    have hn := ((etaCoeff_profile (L - j)).2 n (right_ne_zero_of_mul hj')).1
    have hjL := (Finset.mem_Ioo.mp hj).2
    omega
  · intro L r n k hL hn hr
    subst L
    let L := 2 ^ k
    let qL : LS := HahnSeries.single (L : ℤ) 1
    have hzero : ((etaL ^ L - qL) * faberEval n).coeff (r : ℤ) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [HahnSeries.orderTop_mul]
      calc
        ((r : ℤ) : WithTop ℤ) < ((25 * (L : ℤ) - (n : ℤ) : ℤ) : WithTop ℤ) := by
          have hr' : (r : ℤ) + (n : ℤ) < 25 * (L : ℤ) := by exact_mod_cast hr
          exact_mod_cast (show (r : ℤ) < 25 * (L : ℤ) - (n : ℤ) by omega)
        _ = (↑(25 * (L : ℤ)) : WithTop ℤ) + (↑(-(n : ℤ)) : WithTop ℤ) := by
          rw [← WithTop.coe_add, sub_eq_add_neg]
        _ ≤ _ := add_le_add (etaL_pow_tail_order k) (faberEval_order n)
    change shiftMatrix L r n = (faberEval n).coeff ((r : ℤ) - (L : ℤ))
    rw [shiftMatrix_eq_coeff hn, ← sub_add_cancel (etaL ^ L) qL, add_mul,
      HahnSeries.coeff_add, hzero, zero_add]
    rw [show qL = HahnSeries.single (L : ℤ) 1 by rfl, HahnSeries.coeff_single_mul, one_mul]
  · intro n t h
    change (faberEval n).coeff t ≠ 0 at h
    rw [faberEval_sum] at h
    change HahnSeries.coeff.addMonoidHom t (∑ j ∈ Finset.Icc 1 n, _) ≠ 0 at h
    rw [map_sum] at h
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [HahnSeries.coeff.addMonoidHom_apply, coeff_algebraMap_mul] at hj
    have hn := ((etaCoeff_profile j).2 n (left_ne_zero_of_mul hj)).2
    have ht := etaL_inv_pow_grade (right_ne_zero_of_mul hj)
    change n % 24 = j % 24 at hn
    change t % 24 = (-(j : ℤ)) % 24 at ht
    change t % 24 = (-(n : ℤ)) % 24
    omega

end

end PartitionParityEtaPowers.Shifts
