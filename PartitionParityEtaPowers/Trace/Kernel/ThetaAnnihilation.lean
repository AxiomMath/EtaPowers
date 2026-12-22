/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Trace.Kernel.ExceptionalTheta
import PartitionParityEtaPowers.Trace.Kernel.MonskyInterleave

/-! # Hecke annihilation of the exceptional theta series -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped BigOperators

private def thetaNorm (b : ℕ) (uv : ℕ × ℕ) : ℕ :=
  2 * (2 ^ b * uv.1) ^ 2 + 3 * uv.2 ^ 2

private noncomputable def thetaPairs (b n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter fun uv ↦
    uv.1.Coprime 6 ∧ Odd uv.2 ∧ thetaNorm b uv = n

private theorem mem_thetaPairs {b n : ℕ} {uv : ℕ × ℕ} :
    uv ∈ thetaPairs b n ↔
      0 < uv.1 ∧ 0 < uv.2 ∧ uv.1.Coprime 6 ∧ Odd uv.2 ∧ thetaNorm b uv = n := by
  rw [thetaPairs, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, h⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
    exact ⟨(Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hv).1, h⟩
  · rintro ⟨hu, hv, h⟩
    have hpow : 0 < (2 : ℕ) ^ b := pow_pos (by decide) b
    have hu' : uv.1 ≤ 2 * (2 ^ b * uv.1) ^ 2 := by
      rw [pow_two]
      exact (Nat.le_mul_of_pos_left _ hpow).trans
        ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hpow hu)).trans
          (Nat.le_mul_of_pos_left _ (by decide)))
    have hv' : uv.2 ≤ 3 * uv.2 ^ 2 := by
      rw [pow_two]
      exact (Nat.le_mul_of_pos_right _ hv).trans (Nat.le_mul_of_pos_left _ (by decide))
    have hn := h.2.2
    unfold thetaNorm at hn
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hu, by omega⟩, Finset.mem_Icc.mpr ⟨hv, by omega⟩⟩, h⟩

private theorem coeff_thetaPairs (hJacobi : EtaJacobiCube) (b n : ℕ) :
    PowerSeries.coeff n (etaMonskyMonomial (2 ^ b - 1) 0) = ((thetaPairs b n).card : ZMod 2) := by
  classical
  have hexp : (2 : ℕ) ^ (2 * b + 1) = 2 * 4 ^ b := by
    rw [pow_add, pow_mul, pow_one, Nat.mul_comm]
    rfl
  rw [etaMonskyMonomial_basis.2.2.2.1 b, ← hexp]
  change etaCoeff _ _ = _
  rw [etaCoeff_twoPow_add_three hJacobi]
  congr 2
  apply Finset.filter_congr
  intro uv _
  have heq : (2 : ℕ) ^ (2 * b + 1) * uv.1 ^ 2 = 2 * (2 ^ b * uv.1) ^ 2 := by
    rw [hexp, mul_pow, ← pow_mul, Nat.mul_comm b 2, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide,
      mul_assoc]
  rw [thetaNorm, heq]

-- A nonsplit prime dividing the represented index divides both coordinates.
private theorem dvd_theta_coordinates {p b n : ℕ} (hp : p.Prime) (hp₃ : 3 < p)
    (hns : ¬ IsSquare (-6 : ZMod p)) (uv : ℕ × ℕ) (h : thetaNorm b uv = p * n) :
    p ∣ uv.1 ∧ p ∣ uv.2 := by
  let : Fact p.Prime := ⟨hp⟩
  have small_ne_zero {a : ℕ} (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
    intro ha₀
    exact (not_le_of_gt hap) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp ha₀))
  have h2 : (2 : ZMod p) ≠ 0 := small_ne_zero (a := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := small_ne_zero (a := 3) (by decide) hp₃
  let x : ZMod p := 2 ^ b * uv.1
  let y : ZMod p := 3 * uv.2
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) h
  simp only [thetaNorm, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_self, zero_mul] at hcast
  change 2 * x ^ 2 + 3 * (uv.2 : ZMod p) ^ 2 = 0 at hcast
  have hs : y ^ 2 = -6 * x ^ 2 := by
    dsimp only [y]
    linear_combination 3 * hcast
  have hx : x = 0 := by
    by_contra hn
    apply hns
    refine (isSquare_iff_exists_sq _).mpr ⟨y / x, ?_⟩
    rw [div_pow, hs, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have hy : y = 0 := by
    have hz : y * y = 0 := by
      simpa only [hx, zero_pow (by decide : 2 ≠ 0), mul_zero, pow_two] using hs
    exact (mul_eq_zero.mp hz).elim id id
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ h2)),
    (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hy).resolve_left h3)⟩

private theorem thetaNorm_scale (p b : ℕ) (uv : ℕ × ℕ) :
    thetaNorm b (p * uv.1, p * uv.2) = p * (p * thetaNorm b uv) := by
  simp only [thetaNorm]
  ring

private theorem theta_unscale {p b n : ℕ} (hp : p.Prime) (hp₃ : 3 < p)
    (hns : ¬ IsSquare (-6 : ZMod p)) {uv : ℕ × ℕ} (huv : uv ∈ thetaPairs b (p * n)) :
    ∃ w : ℕ × ℕ, uv = (p * w.1, p * w.2) ∧ w ∈ thetaPairs b (n / p) ∧ p ∣ n := by
  obtain ⟨hu, hv, hcop, hodd, hnorm⟩ := mem_thetaPairs.mp huv
  obtain ⟨⟨u, hdu⟩, ⟨v, hdv⟩⟩ := dvd_theta_coordinates hp hp₃ hns uv hnorm
  have hpair : uv = (p * u, p * v) := Prod.ext hdu hdv
  rw [hpair, thetaNorm_scale p b (u, v)] at hnorm
  have hn : p * thetaNorm b (u, v) = n := mul_left_cancel₀ hp.ne_zero hnorm
  refine ⟨(u, v), hpair, mem_thetaPairs.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨_, hn.symm⟩⟩
  · rw [hdu] at hu
    exact pos_of_mul_pos_right hu (Nat.zero_le _)
  · rw [hdv] at hv
    exact pos_of_mul_pos_right hv (Nat.zero_le _)
  · exact Nat.Coprime.of_dvd_left (by rw [hdu]; exact dvd_mul_left u p) hcop
  · rw [hdv, Nat.odd_mul] at hodd
    exact hodd.2
  · rw [← hn, Nat.mul_div_cancel_left _ hp.pos]

-- Multiplication by `p` on both coordinates gives the bijection of representations.
private theorem theta_card_mul {p b n : ℕ} (hp : p.Prime) (hp₃ : 3 < p)
    (hns : ¬ IsSquare (-6 : ZMod p)) (hd : p ∣ n) :
    (thetaPairs b (p * n)).card = (thetaPairs b (n / p)).card := by
  classical
  have hp₆ : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
    have h' : p ∣ 2 * 3 := h
    rcases hp.dvd_mul.mp h' with h | h
    · exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h)
    · exact (not_le_of_gt hp₃) (Nat.le_of_dvd (by decide) h)
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hp.pos]
  symm
  refine Finset.card_bij (fun uv _ ↦ (p * uv.1, p * uv.2)) ?_ ?_ ?_
  · intro uv huv
    obtain ⟨hu, hv, hcop, hodd, hnorm⟩ := mem_thetaPairs.mp huv
    exact mem_thetaPairs.mpr ⟨Nat.mul_pos hp.pos hu, Nat.mul_pos hp.pos hv,
      hp₆.mul_left hcop, hpOdd.mul hodd, by rw [thetaNorm_scale, hnorm]⟩
  · intro uv _ w _ h
    exact Prod.ext (mul_left_cancel₀ hp.ne_zero (congrArg Prod.fst h))
      (mul_left_cancel₀ hp.ne_zero (congrArg Prod.snd h))
  · intro uv huv
    obtain ⟨w, hw, hmem, _⟩ := theta_unscale hp hp₃ hns huv
    rw [Nat.mul_div_cancel_left _ hp.pos] at hmem
    exact ⟨w, hmem, hw.symm⟩

private theorem hecke_theta_zero (hJacobi : EtaJacobiCube) {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p)
    (hns : ¬ IsSquare (-6 : ZMod p)) (b : ℕ) :
    etaHecke p (etaMonskyMonomial (2 ^ b - 1) 0) = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [etaHecke, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, map_zero]
  by_cases hd : p ∣ n
  · rw [Nat.gcd_eq_left_iff_dvd.mpr hd, hp.divisors,
      Finset.sum_pair (show 1 ≠ p by omega)]
    have hdiv : p * n / p ^ 2 = n / p := by
      obtain ⟨k, rfl⟩ := hd
      rw [show p * (p * k) = p ^ 2 * k by ring, Nat.mul_div_cancel_left _ (pow_pos hp.pos _),
        Nat.mul_div_cancel_left _ hp.pos]
    simp only [one_pow, Nat.div_one, hdiv, coeff_thetaPairs hJacobi,
      theta_card_mul hp hp₃ hns hd, CharTwo.add_self_eq_zero]
  · have hempty : thetaPairs b (p * n) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro uv huv
      obtain ⟨_, _, _, h⟩ := theta_unscale hp hp₃ hns huv
      exact hd h
    have hgcd : Nat.gcd p n = 1 := hp.coprime_iff_not_dvd.mpr hd
    simp [hgcd, coeff_thetaPairs hJacobi, hempty]

/-- The theta monomials in `eq:thetaker` are killed at nonsplit primes, in particular at
thirteen as used in `lem:kerthirteen`. -/
@[blueprint "lem_trace_theta_annihilation"]
theorem etaHecke_monskyMonomial_twoPow_sub_one_eq_zero (hJacobi : EtaJacobiCube) :
    (∀ p b : ℕ, p.Prime → 3 < p → ¬ IsSquare (-6 : ZMod p) →
      etaHecke p (etaMonskyMonomial (2 ^ b - 1) 0) = 0) ∧
    (∀ b : ℕ, etaHecke 13 (etaMonskyMonomial (2 ^ b - 1) 0) = 0) := by
  refine ⟨fun p b hp hp₃ hns ↦ hecke_theta_zero hJacobi hp hp₃ hns b, ?_⟩
  have hns : ¬ IsSquare (-6 : ZMod 13) := by
    rw [isSquare_iff_exists_sq]
    decide
  exact fun b ↦ hecke_theta_zero hJacobi (by decide) (by decide) hns b

end PartitionParityEtaPowers.Trace
