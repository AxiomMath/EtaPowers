/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Function
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Shifts.Primitive.RootObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Order.Preorder.Finsupp
import Mathlib.Tactic.Ring.Basic

/-! # Splitting signed shift divisors at the local primes -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers.Shifts

private theorem supportedPart_factorization (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (t : ℤ) (p : ℕ) : (primitiveSupportedPart S t).factorization p =
      if p ∈ S then t.natAbs.factorization p else 0 := by
  rw [primitiveSupportedPart, Nat.factorization_prod_apply
    (fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero)]
  calc
    _ = ∑ q ∈ S, if q = p then t.natAbs.factorization q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hS q hq).factorization_pow, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' _ _ _

private theorem factorization_eq_zero_of_not_mem {S : Finset ℕ} {n p : ℕ}
    (hn : n.primeFactors ⊆ S) (hp : p ∉ S) : n.factorization p = 0 := by
  apply Finsupp.notMem_support_iff.mp
  rw [Nat.support_factorization]
  exact fun h ↦ hp (hn h)

private theorem coprime_divisor_product {m n : ℕ} (h : m.Coprime n) :
    Set.BijOn (fun e : ℕ × ℕ ↦ e.1 * e.2)
      ((m.divisors : Set ℕ) ×ˢ (n.divisors : Set ℕ)) ((m * n).divisors : Set ℕ) := by
  rw [← Finset.coe_product]
  refine ⟨?_, h.mul_injOn_divisors, ?_⟩
  · intro e he
    change e.1 * e.2 ∈ (m * n).divisors
    rw [h.divisors_mul, Finset.mem_map]
    exact ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
  · intro v hv
    change v ∈ (m * n).divisors at hv
    rw [h.divisors_mul, Finset.mem_map] at hv
    obtain ⟨e, _, rfl⟩ := hv
    exact ⟨e, e.property, rfl⟩

private theorem divisorArgument_mul_sq {d e : ℕ} {t : ℤ} (he : e ∈ shiftCommonDivisors d t) :
    shiftDivisorArgument d t e * (e : ℤ) ^ 2 = (d : ℤ) * t := by
  have hg : e ∣ d.gcd t.natAbs := Nat.dvd_of_mem_divisors he
  have hd : (e : ℤ) ∣ (d : ℤ) := (hg.trans (Nat.gcd_dvd_left ..)).natCast
  have ht : (e : ℤ) ∣ t := Int.natCast_dvd.mpr (hg.trans (Nat.gcd_dvd_right ..))
  exact Int.ediv_mul_cancel (by rw [pow_two]; exact mul_dvd_mul hd ht)

/-- Multiplication merges the two disjoint parts of each common divisor, and the
signed argument factors into the arguments contributed by those parts. Used in `eq:primshift`. -/
@[blueprint "lem_primitive_divisor_split"]
theorem primitiveDivisor_split (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a h d : ℕ) (ha : 0 < a) (hh : 0 < h) (hd : 0 < d) (t t₀ : ℤ) (ht : t ≠ 0)
    (ht₀ : t = (primitiveSupportedPart S t : ℤ) * t₀)
    (haS : a.primeFactors ⊆ S) (hhS : h.primeFactors ⊆ S)
    (hdS : ∀ p ∈ S, d.Coprime p) :
    let t₁ : ℤ := (h : ℤ) ^ 2 * (primitiveSupportedPart S t : ℤ)
    let E₀ := shiftCommonDivisors d t₀
    let E₁ := shiftCommonDivisors a t₁
    Set.BijOn (fun e : ℕ × ℕ ↦ e.1 * e.2) ((E₀ : Set ℕ) ×ˢ (E₁ : Set ℕ))
      (shiftCommonDivisors (a * d) ((h : ℤ) ^ 2 * t) : Set ℕ) ∧
    ∀ e₀ ∈ E₀, ∀ e₁ ∈ E₁,
      shiftDivisorArgument (a * d) ((h : ℤ) ^ 2 * t) (e₀ * e₁) =
        shiftDivisorArgument a t₁ e₁ * shiftDivisorArgument d t₀ e₀ := by
  intro t₁ E₀ E₁
  let P := primitiveSupportedPart S t
  let b := t₁.natAbs
  let u := t₀.natAbs
  have hP : P ≠ 0 := (Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _).ne'
  have hu : u ≠ 0 := Int.natAbs_ne_zero.mpr fun hz ↦ ht (ht₀.trans (by rw [hz, mul_zero]))
  have hb : b = h ^ 2 * P := by
    simp only [b, t₁, P, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hb₀ : b ≠ 0 := hb ▸ mul_ne_zero (pow_ne_zero _ hh.ne') hP
  have hsplit : t.natAbs = P * u := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs ht₀
  have hscaled : (h : ℤ) ^ 2 * t = t₁ * t₀ := by
    rw [ht₀, mul_assoc]
  have hscaledAbs : ((h : ℤ) ^ 2 * t).natAbs = b * u := by
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs hscaled
  have hu_on (p : ℕ) (hp : p ∈ S) : u.factorization p = 0 := by
    have he := supportedPart_factorization S hS t p
    rw [ite_eq_left hp, hsplit, Nat.factorization_mul hP hu, Finsupp.add_apply] at he
    exact Nat.add_left_cancel (show P.factorization p + u.factorization p =
      P.factorization p + 0 from he.symm)
  have hd_on (p : ℕ) (hp : p ∈ S) : d.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ((hS p hp).coprime_iff_not_dvd.mp (hdS p hp).symm)
  have hb_off (p : ℕ) (hp : p ∉ S) : b.factorization p = 0 := by
    rw [hb, Nat.factorization_mul (pow_ne_zero _ hh.ne') hP, Nat.factorization_pow]
    simp [P, supportedPart_factorization S hS t p, hp, factorization_eq_zero_of_not_mem hhS hp]
  -- The gcd takes its exponents from the local pair on `S` and the other pair off `S`.
  have hgcd : (a * d).gcd (b * u) = d.gcd u * a.gcd b := by
    apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hd)).ne'
      (mul_ne_zero (Nat.gcd_pos_of_pos_left _ hd).ne' (Nat.gcd_pos_of_pos_left _ ha).ne')
    intro p
    simp only [Nat.factorization_gcd (mul_ne_zero ha.ne' hd.ne') (mul_ne_zero hb₀ hu),
      Nat.factorization_mul (Nat.gcd_pos_of_pos_left _ hd).ne' (Nat.gcd_pos_of_pos_left _ ha).ne',
      Nat.factorization_gcd hd.ne' hu, Nat.factorization_gcd ha.ne' hb₀,
      Nat.factorization_mul ha.ne' hd.ne', Nat.factorization_mul hb₀ hu,
      Finsupp.add_apply, Finsupp.inf_apply]
    by_cases hp : p ∈ S
    · simp [hd_on p hp, hu_on p hp]
    · simp [factorization_eq_zero_of_not_mem haS hp, hb_off p hp]
  have hda : d.Coprime a := by
    apply (Nat.disjoint_primeFactors hd.ne' ha.ne').mp
    refine Finset.disjoint_left.mpr fun p hpd hpa ↦ ?_
    have hp := haS hpa
    exact ((hS p hp).coprime_iff_not_dvd.mp (hdS p hp).symm) (Nat.dvd_of_mem_primeFactors hpd)
  have hcop : (d.gcd u).Coprime (a.gcd b) :=
    (hda.of_dvd_left (Nat.gcd_dvd_left ..)).of_dvd_right (Nat.gcd_dvd_left ..)
  have hbij : Set.BijOn (fun e : ℕ × ℕ ↦ e.1 * e.2) ((E₀ : Set ℕ) ×ˢ (E₁ : Set ℕ))
      (shiftCommonDivisors (a * d) ((h : ℤ) ^ 2 * t) : Set ℕ) := by
    simpa only [E₀, E₁, shiftCommonDivisors, hscaledAbs, hgcd] using coprime_divisor_product hcop
  refine ⟨hbij, fun e₀ he₀ e₁ he₁ ↦ ?_⟩
  have he : e₀ * e₁ ∈ shiftCommonDivisors (a * d) ((h : ℤ) ^ 2 * t) :=
    hbij.mapsTo (show (e₀, e₁) ∈ (E₀ : Set ℕ) ×ˢ (E₁ : Set ℕ) from ⟨he₀, he₁⟩)
  have he₀₁ : ((e₀ * e₁ : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
  apply mul_right_cancel₀ (pow_ne_zero 2 he₀₁)
  rw [divisorArgument_mul_sq he]
  calc
    ((a * d : ℕ) : ℤ) * ((h : ℤ) ^ 2 * t) = ((a : ℤ) * t₁) * ((d : ℤ) * t₀) := by
      rw [hscaled, Nat.cast_mul]
      ring
    _ = _ := by
      rw [← divisorArgument_mul_sq (show e₁ ∈ shiftCommonDivisors a t₁ from he₁),
        ← divisorArgument_mul_sq (show e₀ ∈ shiftCommonDivisors d t₀ from he₀), Nat.cast_mul]
      ring

end PartitionParityEtaPowers.Shifts
