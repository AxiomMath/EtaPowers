/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.Shifts.Contracts.TensorAction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.NumberTheory.Divisors
import PartitionParityEtaPowers.Shifts.Contracts.EtaHeckeComp

/-! # Replacing one or two prime operators on pairs of eta powers -/

public section

namespace PartitionParityEtaPowers.Rows

private theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) : p.Coprime 6 :=
  (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) ((by decide : 2 < 3).trans hp₃) hp).mul_right
    (Nat.coprime_of_lt_prime (by decide : 3 ≠ 0) hp₃ hp)

/-- The degree and grade bound both keep the Hecke image in the coprime window.
Used in `sec:seed`. -/
private theorem hecke_preserves_coprime_window (hmonsky : Inputs.EtaMonskyDegreeBound)
    {L p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) :
    (Inputs.etaCoprimeTrunc L).map (etaHecke p) ≤ Inputs.etaCoprimeTrunc L := by
  rw [Inputs.etaCoprimeTrunc, Submodule.map_span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.span_mono ?_ (hmonsky p j.val.val hp hp₃ j.property)
  rintro _ ⟨k, rfl⟩
  have hgrade : k.val.val ≡ p * j.val.val [MOD 24] := k.property.2
  have hmod : k.val.val % 6 = (p * j.val.val) % 6 := hgrade.of_dvd (by decide)
  have hk₆ : k.val.val.Coprime 6 := by
    rw [← ZMod.coprime_mod_iff_coprime k.val.val 6, hmod, ZMod.coprime_mod_iff_coprime]
    exact (prime_coprime_six hp hp₃).mul_left j.property
  exact ⟨⟨⟨k.val.val, (Nat.le_of_lt_succ k.val.isLt).trans_lt j.val.isLt⟩, hk₆⟩, rfl⟩

private theorem hecke_eq_on_window {D : LocalData} {R : RowPrimeClass D} (hR : R.MatchesHecke)
    {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (hpR : R.SameFrobenius p) {x : EtaForm}
    (hx : x ∈ Inputs.etaCoprimeTrunc R.L) : etaHecke p x = etaHecke R.alpha x := by
  refine LinearMap.eqOn_span ?_ hx
  rintro _ ⟨j, rfl⟩
  have hj₀ : 0 < j.val.val := Nat.pos_of_ne_zero fun h ↦
    (by decide : ¬ Nat.Coprime 0 6) (h ▸ j.property)
  exact (hR p hp hp₃ hpR).2 j.val.val hj₀ j.val.isLt j.property

private theorem hecke_two_primes_on_power (hmonsky : Inputs.EtaMonskyDegreeBound)
    {D : LocalData} {R : RowPrimeClass D} (hR : R.MatchesHecke) {p p' j : ℕ}
    (hp : p.Prime) (hp₃ : 3 < p) (hpR : R.SameFrobenius p)
    (hp' : p'.Prime) (hp'₃ : 3 < p') (hp'R : R.SameFrobenius p') (hne : p' ≠ p)
    (hj₀ : 0 < j) (hj : j < R.L) (hj₆ : j.Coprime 6) :
    etaHecke (p * p') (etaSeries ^ j) = etaHecke R.alpha (etaHecke R.alpha (etaSeries ^ j)) := by
  have hcop := (Nat.coprime_primes hp hp').2 hne.symm
  have hcomp : (etaHecke p).comp (etaHecke p') = etaHecke (p * p') := by
    simpa only [hcop.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton, one_pow, Nat.div_one] using
      (etaHecke_comp_divisorSum p p' hp.pos hp'.pos
        (prime_coprime_six hp hp₃) (prime_coprime_six hp' hp'₃)).1
  have hmem : etaSeries ^ j ∈ Inputs.etaCoprimeTrunc R.L :=
    Submodule.subset_span ⟨⟨⟨j, hj⟩, hj₆⟩, rfl⟩
  have hstable : etaHecke R.alpha (etaSeries ^ j) ∈ Inputs.etaCoprimeTrunc R.L :=
    hecke_preserves_coprime_window hmonsky R.alpha_prime.1 R.alpha_prime.2
      (Submodule.mem_map_of_mem hmem)
  calc
    _ = etaHecke p (etaHecke p' (etaSeries ^ j)) := by rw [← hcomp, LinearMap.comp_apply]
    _ = etaHecke p (etaHecke R.alpha (etaSeries ^ j)) :=
      congrArg (etaHecke p) ((hR p' hp' hp'₃ hp'R).2 j hj₀ hj hj₆)
    _ = _ := hecke_eq_on_window hR hp hp₃ hpR hstable

/-- Matching at prime generators allows independent replacements in one or two prime
operators on each axis of the restricted tensor (`sec:seed`). -/
@[blueprint "lem_rows_window_pair"]
theorem matching_window_pair (hmonsky : Inputs.EtaMonskyDegreeBound) {D : LocalData}
    (R : RowPrimeClass D) (hR : R.MatchesHecke) (I : Finset ℕ)
    (hI : ∀ j ∈ I, 0 < j ∧ j < R.L ∧ j.Coprime 6 ∧ (R.L - j).Coprime 6)
    (p q : ℕ) (hp : p.Prime) (hp₃ : 3 < p) (hpR : R.SameFrobenius p)
    (hq : q.Prime) (hq₃ : 3 < q) (hqR : R.SameFrobenius q) :
    let X := etaShiftTensor R.L I
    let T := TensorProduct.map (etaHecke R.alpha) (etaHecke R.alpha)
    (TensorProduct.map (etaHecke p) (etaHecke q)) X = T X ∧
    ∀ p' q' : ℕ, p'.Prime → 3 < p' → R.SameFrobenius p' →
      q'.Prime → 3 < q' → R.SameFrobenius q' → p' ≠ p → q' ≠ q →
      (TensorProduct.map (etaHecke (p * p')) (etaHecke (q * q'))) X = T (T X) := by
  dsimp only
  constructor
  · simp only [etaShiftTensor, map_sum, TensorProduct.map_tmul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj₀, hjL, hj₆, hLj₆⟩ := hI j hj
    rw [(hR p hp hp₃ hpR).2 j hj₀ hjL hj₆,
      (hR q hq hq₃ hqR).2 (R.L - j) (Nat.sub_pos_of_lt hjL)
        (Nat.sub_lt (hj₀.trans hjL) hj₀) hLj₆]
  · intro p' q' hp' hp'₃ hp'R hq' hq'₃ hq'R hpp' hqq'
    simp only [etaShiftTensor, map_sum, TensorProduct.map_tmul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj₀, hjL, hj₆, hLj₆⟩ := hI j hj
    rw [hecke_two_primes_on_power hmonsky hR hp hp₃ hpR hp' hp'₃ hp'R hpp' hj₀ hjL hj₆,
      hecke_two_primes_on_power hmonsky hR hq hq₃ hqR hq' hq'₃ hq'R hqq'
        (Nat.sub_pos_of_lt hjL) (Nat.sub_lt (hj₀.trans hjL) hj₀) hLj₆]

end PartitionParityEtaPowers.Rows
