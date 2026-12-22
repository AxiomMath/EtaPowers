/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Nat.Prime.Defs
public import PartitionParityEtaPowers.Eta
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-! # The Hecke recurrence at prime powers -/

public section

namespace PartitionParityEtaPowers.Shifts

open scoped BigOperators

/-- Downsampling: the coefficient at `n` reads the original coefficient at `p * n`.
Used in `eq:heckeprod`. -/
private noncomputable def heckeU (p : ℕ) : Module.End (ZMod 2) EtaForm where
  toFun f := PowerSeries.mk fun n ↦ PowerSeries.coeff (p * n) f
  map_add' f g := by
    apply PowerSeries.ext
    intro n
    simp
  map_smul' a f := by
    apply PowerSeries.ext
    intro n
    simp

/-- Substitution of `q ^ p` for `q`. Used in `eq:heckeprod`. -/
private noncomputable def heckeV (p : ℕ) (hp : p ≠ 0) : Module.End (ZMod 2) EtaForm :=
  (PowerSeries.expand p hp).toLinearMap

private theorem coeff_heckeU (p n : ℕ) (f : EtaForm) :
    PowerSeries.coeff n (heckeU p f) = PowerSeries.coeff (p * n) f := by
  simp [heckeU]

private theorem coeff_heckeU_pow (p k : ℕ) (f : EtaForm) (n : ℕ) :
    PowerSeries.coeff n ((heckeU p ^ k) f) = PowerSeries.coeff (p ^ k * n) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, coeff_heckeU, ih, pow_succ, mul_assoc]

private theorem heckeV_pow (p : ℕ) (hp : p ≠ 0) (k : ℕ) :
    heckeV p hp ^ k = heckeV (p ^ k) (pow_ne_zero k hp) := by
  induction k with
  | zero =>
    ext f n
    simp [heckeV]
  | succ k ih =>
    apply LinearMap.ext
    intro f
    rw [pow_succ', mul_apply_eq_comp, ih]
    simpa only [heckeV, AlgHom.toLinearMap_apply, pow_succ'] using
      (PowerSeries.expand_mul p hp (p ^ k) (pow_ne_zero k hp) f).symm

private theorem heckeU_mul_heckeV (p : ℕ) (hp : p ≠ 0) : heckeU p * heckeV p hp = 1 := by
  ext f n
  rw [mul_apply_eq_comp, coeff_heckeU, one_apply_eq_self]
  exact PowerSeries.coeff_expand_mul p hp f n

private theorem etaHecke_prime_pow_as_sum (p : ℕ) (hp : p.Prime) (r : ℕ) :
    etaHecke (p ^ r) =
      ∑ i ∈ Finset.range (r + 1), heckeV p hp.ne_zero ^ i * heckeU p ^ (r - i) := by
  ext f n
  -- The gcd is nonzero because `p ^ r` is nonzero; this includes `n = 0`.
  have hdivisors : ((p ^ r).gcd n).divisors = (p ^ r).divisors.filter (· ∣ n) := by
    ext e
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hp.ne_zero]
  change PowerSeries.coeff n (PowerSeries.mk fun m ↦
    ∑ e ∈ ((p ^ r).gcd m).divisors, PowerSeries.coeff (p ^ r * m / e ^ 2) f) = _
  rw [PowerSeries.coeff_mk, hdivisors, Finset.sum_filter, Nat.sum_divisors_prime_pow hp]
  simp only [LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [heckeV_pow, heckeV, AlgHom.toLinearMap_apply, PowerSeries.coeff_expand, coeff_heckeU_pow]
  by_cases h : p ^ i ∣ n
  · simp only [ite_eq_left h]
    apply congrArg (fun j ↦ PowerSeries.coeff j f)
    have hi' : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    calc
      p ^ r * n / (p ^ i) ^ 2 =
          (p ^ (r - i) * p ^ i) * (n / p ^ i * p ^ i) / (p ^ i) ^ 2 := by
            rw [Nat.pow_sub_mul_pow p hi', Nat.div_mul_cancel h]
      _ = (p ^ (r - i) * (n / p ^ i)) * (p ^ i) ^ 2 / (p ^ i) ^ 2 := by
            rw [pow_two (p ^ i)]
            congr 1
            ac_rfl
      _ = _ := Nat.mul_div_cancel _ (pow_pos (pow_pos hp.pos i) 2)
  · simp [h]

/-- The recurrence for the sums of words `V ^ i * U ^ (r - i)` when `U * V = 1`.
Used in `eq:heckeprod`. -/
private theorem downsample_sum_recurrence {R : Type*} [Semiring R]
    (U V : R) (hUV : U * V = 1) (k : ℕ) :
    (U + V) * (∑ i ∈ Finset.range (k + 1 + 1), V ^ i * U ^ (k + 1 - i)) =
      (∑ i ∈ Finset.range (k + 1 + 1 + 1), V ^ i * U ^ (k + 1 + 1 - i)) +
        ∑ i ∈ Finset.range (k + 1), V ^ i * U ^ (k - i) := by
  have hU : U * (∑ i ∈ Finset.range (k + 1 + 1), V ^ i * U ^ (k + 1 - i)) =
      (∑ i ∈ Finset.range (k + 1), V ^ i * U ^ (k - i)) + U ^ (k + 1 + 1) := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, ← pow_succ' U]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.add_sub_add_right, pow_succ' V, ← mul_assoc, hUV, one_mul]
  have hV : V * (∑ i ∈ Finset.range (k + 1 + 1), V ^ i * U ^ (k + 1 - i)) =
      ∑ i ∈ Finset.range (k + 1 + 1), V ^ (i + 1) * U ^ (k + 1 + 1 - (i + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_sub_add_right, pow_succ' V, mul_assoc]
  rw [add_mul, hU, hV,
    Finset.sum_range_succ' (fun i ↦ V ^ i * U ^ (k + 1 + 1 - i)) (k + 1 + 1)]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  ac_rfl

/-- Composing with the coefficient Hecke operator at a prime gives the sum
of the operators at the next and preceding powers. Used in `eq:heckeprod`. -/
@[blueprint "lem_hecke_prime_recurrence"]
theorem etaHecke_prime_recurrence (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) :
    etaHecke p * etaHecke (p ^ r) = etaHecke (p ^ (r + 1)) + etaHecke (p ^ (r - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hprime : etaHecke p = heckeU p + heckeV p hp.ne_zero := by
    simpa [Finset.sum_range_succ, add_comm] using etaHecke_prime_pow_as_sum p hp 1
  simpa only [hprime, etaHecke_prime_pow_as_sum p hp, Nat.succ_sub_one] using
    downsample_sum_recurrence (heckeU p) (heckeV p hp.ne_zero) (heckeU_mul_heckeV p hp.ne_zero) k

end PartitionParityEtaPowers.Shifts
