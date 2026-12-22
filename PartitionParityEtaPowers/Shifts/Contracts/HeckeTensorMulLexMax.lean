/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.NumberTheory.Divisors

/-! # The leading support pair in a product of Hecke tensors -/

public section

namespace PartitionParityEtaPowers

private def heckeMulIndex (p q : ℕ × ℕ) (e f : ℕ) : ℕ × ℕ :=
  (p.1 * q.1 / e ^ 2, p.2 * q.2 / f ^ 2)

private theorem heckeTensorMul_apply_sum (V W : HeckeTensor) (r : ℕ × ℕ) :
    heckeTensorMul V W r =
      ∑ p ∈ V.support, ∑ q ∈ W.support,
        ∑ e ∈ (p.1.gcd q.1).divisors, ∑ f ∈ (p.2.gcd q.2).divisors,
          Finsupp.single (heckeMulIndex p q e f) (V p * W q) r := by
  simp only [heckeTensorMul, Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, heckeMulIndex]

private theorem mem_support_heckeTensorMul {V W : HeckeTensor} {r : ℕ × ℕ}
    (hr : r ∈ (heckeTensorMul V W).support) :
    ∃ p ∈ V.support, ∃ q ∈ W.support, ∃ e ∈ (p.1.gcd q.1).divisors,
      ∃ f ∈ (p.2.gcd q.2).divisors, heckeMulIndex p q e f = r := by
  have h := Finsupp.mem_support_iff.mp hr
  rw [heckeTensorMul_apply_sum] at h
  obtain ⟨p, hp, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨q, hq, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨e, he, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨f, hf, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p, hp, q, hq, e, he, f, hf, (Finsupp.single_apply_ne_zero.mp h).1.symm⟩

private theorem mul_div_sq_bound {i k a b e : ℕ}
    (hi : 0 < i) (hk : 0 < k) (he : 0 < e) (hia : i ≤ a) (hkb : k ≤ b) :
    i * k / e ^ 2 ≤ a * b ∧ (i * k / e ^ 2 = a * b → i = a ∧ k = b ∧ e = 1) := by
  have hdiv := Nat.div_le_self (i * k) (e ^ 2)
  have hmul := Nat.mul_le_mul hia hkb
  refine ⟨hdiv.trans hmul, fun h ↦ ?_⟩
  have heq : i * k = a * b := le_antisymm hmul (h.symm.le.trans hdiv)
  refine ⟨le_antisymm hia (le_of_not_gt fun hlt ↦ ?_),
    le_antisymm hkb (le_of_not_gt fun hlt ↦ ?_), ?_⟩
  · exact ((Nat.mul_lt_mul_of_pos_right hlt hk).trans_le (Nat.mul_le_mul_left a hkb)).ne heq
  · exact ((Nat.mul_lt_mul_of_pos_left hlt hi).trans_le (Nat.mul_le_mul_right b hia)).ne heq
  · by_contra hne
    have he' : 1 < e := lt_of_le_of_ne (Nat.succ_le_of_lt he) fun h ↦ hne h.symm
    have he₂ : 1 < e ^ 2 := one_lt_pow₀ he' (by decide)
    exact (Nat.div_lt_self (Nat.mul_pos hi hk) he₂).ne (h.trans heq.symm)

private theorem heckeMulIndex_lex_bound {p q ac bd : ℕ × ℕ} {e f : ℕ}
    (hp : 0 < p.1 ∧ 0 < p.2) (hq : 0 < q.1 ∧ 0 < q.2) (he : 0 < e) (hf : 0 < f)
    (hpac : toLex p ≤ toLex ac) (hqbd : toLex q ≤ toLex bd) :
    let top := (ac.1 * bd.1, ac.2 * bd.2)
    toLex (heckeMulIndex p q e f) ≤ toLex top ∧
      (heckeMulIndex p q e f = top → p = ac ∧ q = bd ∧ e = 1 ∧ f = 1) := by
  rw [Prod.Lex.toLex_le_toLex'] at hpac hqbd
  obtain ⟨hle, heq⟩ := mul_div_sq_bound hp.1 hq.1 he hpac.1 hqbd.1
  refine ⟨Prod.Lex.toLex_le_toLex'.mpr ⟨hle, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨hp₁, hq₁, _⟩ := heq h
    exact (mul_div_sq_bound hp.2 hq.2 hf (hpac.2 hp₁) (hqbd.2 hq₁)).1
  · obtain ⟨hp₁, hq₁, he'⟩ := heq (congrArg Prod.fst h)
    obtain ⟨hp₂, hq₂, hf'⟩ :=
      (mul_div_sq_bound hp.2 hq.2 hf (hpac.2 hp₁) (hqbd.2 hq₁)).2 (congrArg Prod.snd h)
    exact ⟨Prod.ext hp₁ hp₂, Prod.ext hq₁ hq₂, he', hf'⟩

/-- In the formal multiplication of `eq:heckeprod`, the leading support pair of
positive-index tensors is the coordinatewise product of their leading pairs. -/
@[blueprint "lem_hecke_tensor_mul_lex_max"]
theorem heckeTensorMul_lexMax (V W : HeckeTensor) (ac bd : ℕ × ℕ)
    (hV : ∀ p ∈ V.support, 0 < p.1 ∧ 0 < p.2) (hW : ∀ p ∈ W.support, 0 < p.1 ∧ 0 < p.2)
    (hac : ac ∈ V.support) (hbd : bd ∈ W.support)
    (hmaxV : ∀ p ∈ V.support, toLex p ≤ toLex ac)
    (hmaxW : ∀ p ∈ W.support, toLex p ≤ toLex bd) :
    let top := (ac.1 * bd.1, ac.2 * bd.2)
    heckeTensorMul V W top = 1 ∧
      ∀ p ∈ (heckeTensorMul V W).support, toLex p ≤ toLex top := by
  intro top
  have hterm (p : ℕ × ℕ) (hp : p ∈ V.support) (q : ℕ × ℕ) (hq : q ∈ W.support)
      (e : ℕ) (he : e ∈ (p.1.gcd q.1).divisors) (f : ℕ) (hf : f ∈ (p.2.gcd q.2).divisors) :=
    heckeMulIndex_lex_bound (hV p hp) (hW q hq) (Nat.pos_of_mem_divisors he)
      (Nat.pos_of_mem_divisors hf) (hmaxV p hp) (hmaxW q hq)
  constructor
  · have he₁ : 1 ∈ (ac.1.gcd bd.1).divisors :=
      Nat.one_mem_divisors.mpr (Nat.gcd_pos_of_pos_left _ (hV ac hac).1).ne'
    have hf₁ : 1 ∈ (ac.2.gcd bd.2).divisors :=
      Nat.one_mem_divisors.mpr (Nat.gcd_pos_of_pos_left _ (hV ac hac).2).ne'
    have hv : V ac = 1 := Fin.eq_one_of_ne_zero (V ac) (Finsupp.mem_support_iff.mp hac)
    have hw : W bd = 1 := Fin.eq_one_of_ne_zero (W bd) (Finsupp.mem_support_iff.mp hbd)
    -- Only the two leading pairs and the divisors `1, 1` contribute at `top`.
    rw [heckeTensorMul_apply_sum, Finset.sum_eq_single_of_mem ac hac]
    · rw [Finset.sum_eq_single_of_mem bd hbd]
      · rw [Finset.sum_eq_single_of_mem 1 he₁]
        · rw [Finset.sum_eq_single_of_mem 1 hf₁]
          · simp [top, heckeMulIndex, hv, hw]
          · intro f hf hne
            exact Finsupp.single_eq_of_ne' fun h ↦ hne ((hterm ac hac bd hbd 1 he₁ f hf).2 h).2.2.2
        · intro e he hne
          exact Finset.sum_eq_zero fun f hf ↦
            Finsupp.single_eq_of_ne' fun h ↦ hne ((hterm ac hac bd hbd e he f hf).2 h).2.2.1
      · intro q hq hne
        exact Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun f hf ↦
          Finsupp.single_eq_of_ne' fun h ↦ hne ((hterm ac hac q hq e he f hf).2 h).2.1
    · intro p hp hne
      exact Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun e he ↦
        Finset.sum_eq_zero fun f hf ↦
          Finsupp.single_eq_of_ne' fun h ↦ hne ((hterm p hp q hq e he f hf).2 h).1
  · intro r hr
    obtain ⟨p, hp, q, hq, e, he, f, hf, rfl⟩ := mem_support_heckeTensorMul hr
    exact (hterm p hp q hq e he f hf).1

end PartitionParityEtaPowers
