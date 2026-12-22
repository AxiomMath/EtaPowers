/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import PartitionParityEtaPowers.Shifts.SquareMod

/-! # The largest primitive shift -/

public section

namespace PartitionParityEtaPowers

/-- For restricted data, the largest primitive shift is `J = M² max F`, and all
shifts have the comparison grade (`eq:primj`). -/
@[blueprint "lem_primitive_shift_set_max"]
theorem primitiveShiftSet_max (D : LocalData) (hD : D.Restricted) :
    shiftBound D.F D.S ∈ shiftSet D.F D.S ∧
      ∀ j ∈ shiftSet D.F D.S, j ≤ shiftBound D.F D.S ∧ j ≡ D.g [MOD 24] := by
  let M := D.M
  let B := D.F.sup id
  let J := shiftBound D.F D.S
  have hJ : J = B * M ^ 2 := Nat.mul_comm _ _
  have hB : B ∈ D.F := by
    dsimp only [B]
    rw [← Finset.sup'_eq_sup D.nonempty, ← Finset.max'_eq_sup']
    exact Finset.max'_mem _ _
  have hBpos : 0 < B := (D.valid B hB).1
  have hb_le {b : ℕ} (hb : b ∈ D.F) : b ≤ B := Finset.le_sup (f := id) hb
  have hMpos : 0 < M := Finset.prod_pos fun p hp ↦ (D.primes p hp).1.pos
  have hMsq : 0 < M ^ 2 := pow_pos hMpos _
  have hMmem : M ∈ (D.S.prod id).divisors := Nat.mem_divisors_self M hMpos.ne'
  have hsquare := Nat.pow_left_strictMono (by decide : 2 ≠ 0)
  change J ∈ shiftSet D.F D.S ∧ ∀ j ∈ shiftSet D.F D.S, j ≤ J ∧ j ≡ D.g [MOD 24]
  constructor
  · unfold shiftSet
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨M, hMmem, Finset.mem_image.mpr ⟨B, hB, hJ.symm⟩⟩
    · rw [hJ]
      exact Nat.mul_pos hBpos hMsq
    · have hMfac : M.primeFactors = D.S := Nat.primeFactors_prod fun p hp ↦ (D.primes p hp).1
      rw [hJ, Nat.primeFactors_mul hBpos.ne' hMsq.ne', Nat.primeFactors_pow _ (by decide), hMfac]
      exact Finset.union_subset (hD.2.2 B hB) Finset.Subset.rfl
    · rw [hJ, pow_two, ← Nat.mul_assoc]
      exact dvd_mul_left _ _
    · rw [Finset.sum_eq_single_of_mem M hMmem]
      · rw [hJ, mul_div_cancel_right₀ _ hMsq.ne']
        exact ite_eq_left ⟨dvd_mul_left _ _, hB⟩
      · intro h hh hne
        refine ite_eq_right ?_
        rintro ⟨hdvd, hb⟩
        -- A proper divisor of `M` cannot reach `J`, even with the largest multiplier.
        have hlt : h < M := lt_of_le_of_ne (Nat.divisor_le hh) hne
        have hprod : J / h ^ 2 * h ^ 2 < J := calc
          J / h ^ 2 * h ^ 2 ≤ B * h ^ 2 := Nat.mul_le_mul_right _ (hb_le hb)
          _ < B * M ^ 2 := Nat.mul_lt_mul_of_pos_left (hsquare hlt) hBpos
          _ = J := hJ.symm
        exact hprod.ne (Nat.div_mul_cancel hdvd)
  · intro j hj
    unfold shiftSet at hj
    obtain ⟨h, hh, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hj).1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    constructor
    · rw [hJ]
      exact Nat.mul_le_mul (hb_le hb) (hsquare.monotone (Nat.divisor_le hh))
    · have hMcoprime : M.Coprime 6 := by
        refine Nat.Coprime.prod_left fun p hp ↦ ?_
        obtain ⟨hprime, hpgt⟩ := D.primes p hp
        refine hprime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        rcases hprime.dvd_mul.mp (show p ∣ 2 * 3 from hdvd) with htwo | hthree
        · exact hpgt.not_ge ((Nat.le_of_dvd (by decide) htwo).trans (by decide))
        · exact hpgt.not_ge (Nat.le_of_dvd (by decide) hthree)
      have hcoprime := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors hh) hMcoprime
      calc
        b * h ^ 2 ≡ b * 1 [MOD 24] := (Shifts.sq_modEq_one_of_coprime_six h hcoprime).mul_left b
        _ ≡ D.g [MOD 24] := by simpa only [Nat.mul_one] using (D.valid b hb).2

end PartitionParityEtaPowers
