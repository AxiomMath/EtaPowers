/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.NumberTheory.Divisors
public import PartitionParityEtaPowers.Eta

import Lean.Elab.Tactic.Omega.Frontend
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import PartitionParityEtaPowers.Shifts.Hecke.CoprimeComp
import PartitionParityEtaPowers.Shifts.Hecke.PrimeRecurrence
import PartitionParityEtaPowers.Shifts.Hecke.RecurrentProduct

/-! # Composition of the coefficient Hecke operators -/

public section

namespace PartitionParityEtaPowers

open scoped BigOperators

open Shifts (etaHecke_coprime_comp etaHecke_prime_recurrence recurrent_product)

private theorem hecke_one : etaHecke 1 = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ PowerSeries.ext fun n ↦ ?_
  simp [etaHecke]

private noncomputable def heckeDivisorSum (a b : ℕ) : EtaForm →ₗ[ZMod 2] EtaForm :=
  ∑ e ∈ (a.gcd b).divisors, etaHecke (a * b / e ^ 2)

private theorem hecke_primePow_product {p : ℕ} (hp : p.Prime) (r s : ℕ) :
    etaHecke (p ^ r) * etaHecke (p ^ s) = heckeDivisorSum (p ^ r) (p ^ s) := by
  have hprod := recurrent_product (etaHecke p) (fun i ↦ etaHecke (p ^ i))
    (by simpa only [pow_zero, Module.End.one_eq_id] using hecke_one) (by rw [pow_one])
    (fun i hi ↦ etaHecke_prime_recurrence p i hp hi) r s
  have hgcd : (p ^ r).gcd (p ^ s) = p ^ min r s := by
    rcases le_total r s with h | h
    · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)]
    · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]
  rw [hprod, heckeDivisorSum, hgcd, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ min r s := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hir := hi'.trans (min_le_left r s)
  have his := hi'.trans (min_le_right r s)
  congr 1
  rw [← pow_add, ← pow_mul]
  symm
  apply Nat.div_eq_of_eq_mul_left (Nat.pow_pos hp.pos)
  rw [← pow_add, show r + s - 2 * i + i * 2 = r + s by omega]

private theorem hecke_sum_coprime_divisors {M : Type*} [AddCommMonoid M]
    {m n : ℕ} (h : m.Coprime n) (F : ℕ → M) :
    ∑ e ∈ (m * n).divisors, F e = ∑ d ∈ m.divisors, ∑ e ∈ n.divisors, F (d * e) := by
  rw [h.divisors_mul, Finset.sum_map]
  exact (Finset.sum_attach _ (fun p : ℕ × ℕ ↦ F (p.1 * p.2))).trans
    (Finset.sum_product' m.divisors n.divisors fun d e ↦ F (d * e))

private theorem hecke_divisor_square {a b e : ℕ} (h : e ∈ (a.gcd b).divisors) :
    e ^ 2 ∣ a * b := by
  have hd := Nat.dvd_of_mem_divisors h
  simpa only [pow_two] using Nat.mul_dvd_mul (hd.trans (Nat.gcd_dvd_left a b))
    (hd.trans (Nat.gcd_dvd_right a b))

private theorem hecke_product_coprime_blocks {x y a₁ b₁ a₂ b₂ : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x.Coprime y)
    (ha₁ : a₁ ∣ x) (hb₁ : b₁ ∣ x) (ha₂ : a₂ ∣ y) (hb₂ : b₂ ∣ y)
    (h₁ : etaHecke a₁ * etaHecke b₁ = heckeDivisorSum a₁ b₁)
    (h₂ : etaHecke a₂ * etaHecke b₂ = heckeDivisorSum a₂ b₂) :
    etaHecke (a₁ * a₂) * etaHecke (b₁ * b₂) = heckeDivisorSum (a₁ * a₂) (b₁ * b₂) := by
  have cop {u v : ℕ} (hu : u ∣ x) (hv : v ∣ y) : u.Coprime v :=
    (hxy.coprime_dvd_left hu).coprime_dvd_right hv
  have ha₁pos := Nat.pos_of_dvd_of_pos ha₁ hx
  have hb₁pos := Nat.pos_of_dvd_of_pos hb₁ hx
  have ha₂pos := Nat.pos_of_dvd_of_pos ha₂ hy
  have hb₂pos := Nat.pos_of_dvd_of_pos hb₂ hy
  have hc : Commute (etaHecke a₂) (etaHecke b₁) := by
    change etaHecke a₂ * etaHecke b₁ = etaHecke b₁ * etaHecke a₂
    rw [etaHecke_coprime_comp _ _ ha₂pos hb₁pos (cop hb₁ ha₂).symm,
      etaHecke_coprime_comp _ _ hb₁pos ha₂pos (cop hb₁ ha₂), Nat.mul_comm a₂ b₁]
  rw [← etaHecke_coprime_comp _ _ ha₁pos ha₂pos (cop ha₁ ha₂),
    ← etaHecke_coprime_comp _ _ hb₁pos hb₂pos (cop hb₁ hb₂), hc.mul_mul_mul_comm, h₁, h₂]
  -- A common divisor splits uniquely into one divisor from each block.
  have hgcd : (a₁ * a₂).gcd (b₁ * b₂) = (a₁.gcd b₁) * (a₂.gcd b₂) := by
    rw [(cop ha₁ ha₂).mul_gcd, (cop ha₁ hb₂).symm.gcd_mul_right_cancel_right,
      (cop hb₁ ha₂).gcd_mul_left_cancel_right]
  unfold heckeDivisorSum
  rw [hgcd, hecke_sum_coprime_divisors (cop ((Nat.gcd_dvd_left _ _).trans ha₁)
    ((Nat.gcd_dvd_left _ _).trans ha₂)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hesq := hecke_divisor_square he
  have hfsq := hecke_divisor_square hf
  have hepos := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos ha₁pos hb₁pos) hesq)
    (Nat.pow_pos (Nat.pos_of_mem_divisors he))
  have hfpos := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos ha₂pos hb₂pos) hfsq)
    (Nat.pow_pos (Nat.pos_of_mem_divisors hf))
  have hedvd : a₁ * b₁ / e ^ 2 ∣ x ^ 2 :=
    (Nat.div_dvd_of_dvd hesq).trans (by simpa only [pow_two] using Nat.mul_dvd_mul ha₁ hb₁)
  have hfdvd : a₂ * b₂ / f ^ 2 ∣ y ^ 2 :=
    (Nat.div_dvd_of_dvd hfsq).trans (by simpa only [pow_two] using Nat.mul_dvd_mul ha₂ hb₂)
  have hxy₂ : (x ^ 2).Coprime (y ^ 2) := (hxy.pow_left 2).pow_right 2
  have hef := (hxy₂.coprime_dvd_left hedvd).coprime_dvd_right hfdvd
  rw [etaHecke_coprime_comp _ _ hepos hfpos hef,
    show a₁ * a₂ * (b₁ * b₂) = a₁ * b₁ * (a₂ * b₂) by ac_rfl, mul_pow,
    Nat.mul_div_mul_comm hesq hfsq]

private theorem hecke_product_of_dvd (n : ℕ) :
    0 < n → n.Coprime 6 → ∀ {a b : ℕ},
      a ∣ n → b ∣ n → etaHecke a * etaHecke b = heckeDivisorSum a b := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    intro _ _ a b ha hb
    obtain ⟨r, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 ha
    obtain ⟨s, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 hb
    exact hecke_primePow_product hp r s
  | coprime x y hx hy hxy ihx ihy =>
    intro _ h6 a b ha hb
    -- Split each index into the parts supported on the two coprime blocks.
    have ha₁ : a.gcd x ∣ x := Nat.gcd_dvd_right _ _
    have hb₁ : b.gcd x ∣ x := Nat.gcd_dvd_right _ _
    have ha₂ : a.gcd y ∣ y := Nat.gcd_dvd_right _ _
    have hb₂ : b.gcd y ∣ y := Nat.gcd_dvd_right _ _
    have hx' : 0 < x := by omega
    have hy' : 0 < y := by omega
    have ha' := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hxy).2 ha
    have hb' := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hxy).2 hb
    have hx6 := h6.coprime_dvd_left (Nat.dvd_mul_right x y)
    have hy6 := h6.coprime_dvd_left (Nat.dvd_mul_left y x)
    simpa only [ha', hb'] using hecke_product_coprime_blocks hx' hy' hxy ha₁ hb₁ ha₂ hb₂
      (ihx hx' hx6 ha₁ hb₁) (ihy hy' hy6 ha₂ hb₂)

/-- The divisor multiplication rule on power-series operators, including the
identity at index one (`eq:heckeprod`). -/
@[blueprint "lem_eta_hecke_comp"]
theorem etaHecke_comp_divisorSum (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ha6 : a.Coprime 6) (hb6 : b.Coprime 6) :
    (etaHecke a).comp (etaHecke b) =
      (∑ e ∈ (a.gcd b).divisors, etaHecke (a * b / e ^ 2)) ∧
      etaHecke 1 = LinearMap.id := by
  refine ⟨?_, hecke_one⟩
  exact hecke_product_of_dvd (a * b) (Nat.mul_pos ha hb) (ha6.mul_left hb6)
    (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)

end PartitionParityEtaPowers
