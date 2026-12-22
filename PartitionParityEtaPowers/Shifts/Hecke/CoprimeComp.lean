/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.LinearMap.End
public import PartitionParityEtaPowers.Eta
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Hecke composition at coprime indices -/

public section

namespace PartitionParityEtaPowers.Shifts

private theorem coeff_etaHecke (a n : ℕ) (φ : EtaForm) :
    PowerSeries.coeff n (etaHecke a φ) =
      ∑ e ∈ (a.gcd n).divisors, PowerSeries.coeff (a * n / e ^ 2) φ := by
  simp only [etaHecke, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]

private theorem sum_divisors_mul_coprime {M : Type*} [AddCommMonoid M] {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) (F : ℕ → M) :
    ∑ d ∈ (m * n).divisors, F d = ∑ e ∈ m.divisors, ∑ f ∈ n.divisors, F (e * f) := by
  rw [← Finset.sum_product' _ _ (fun e f ↦ F (e * f))]
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * p.2) ?_ h.mul_injOn_divisors ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hp₁) (Nat.dvd_of_mem_divisors hp₂),
        Nat.mul_ne_zero hm hn⟩
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors (show d ∈ (m * n).divisors from hd)
    refine ⟨(d.gcd m, d.gcd n), ?_, (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr hdvd⟩
    exact Finset.mk_mem_product (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm⟩)
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, hn⟩)

private theorem hecke_coprime_index {a b n e : ℕ} (hab : a.Coprime b)
    (he : e ∈ (a.gcd n).divisors) :
    b.gcd (a * n / e ^ 2) = b.gcd n ∧
      ∀ f : ℕ, b * (a * n / e ^ 2) / f ^ 2 = a * b * n / (e * f) ^ 2 := by
  have hd := Nat.dvd_of_mem_divisors he
  have hea := hd.trans (Nat.gcd_dvd_left a n)
  have hen := hd.trans (Nat.gcd_dvd_right a n)
  have heb : e.Coprime b := hab.coprime_dvd_left hea
  have hsq : e ^ 2 ∣ a * n := by
    simpa only [pow_two] using Nat.mul_dvd_mul hea hen
  obtain ⟨A, hA⟩ := hea
  obtain ⟨N, hN⟩ := hen
  have hnum : a * n = A * N * e ^ 2 := by
    rw [hA, hN, pow_two]
    ac_rfl
  have hindex := Nat.div_eq_of_eq_mul_left (Nat.pow_pos (Nat.pos_of_mem_divisors he)) hnum
  refine ⟨?_, fun f ↦ ?_⟩
  · have hAb : A.Coprime b := hab.coprime_dvd_left (hA.symm ▸ Nat.dvd_mul_left A e)
    rw [hindex, hN, hAb.gcd_mul_left_cancel_right, heb.gcd_mul_left_cancel_right]
  · rw [← Nat.mul_div_assoc b hsq, Nat.div_div_eq_div_mul, mul_pow]
    congr 1
    ac_rfl

/-- At positive coprime indices, composition of the coefficient Hecke operators
is the operator at the product index. Used in `eq:heckeprod`. -/
@[blueprint "lem_hecke_coprime_comp"]
theorem etaHecke_coprime_comp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    etaHecke a * etaHecke b = etaHecke (a * b) := by
  refine LinearMap.ext fun φ ↦ PowerSeries.ext fun n ↦ ?_
  simp only [IsMulApplyEqComp.mul_apply_eq_comp, coeff_etaHecke]
  have hcop : (a.gcd n).Coprime (b.gcd n) := by
    simpa only [Nat.gcd_comm n] using hab.gcd_both n n
  rw [hab.mul_gcd n, sum_divisors_mul_coprime (Nat.gcd_pos_of_pos_left n ha).ne'
    (Nat.gcd_pos_of_pos_left n hb).ne' hcop]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨hgcd, hindex⟩ := hecke_coprime_index hab he
  simp only [hgcd, hindex]

end PartitionParityEtaPowers.Shifts
