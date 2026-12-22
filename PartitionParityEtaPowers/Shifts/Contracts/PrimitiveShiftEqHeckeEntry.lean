/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Divisors
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveTensorSupport

/-! # Identification of the primitive shift sum with a Hecke matrix entry -/

public section

namespace PartitionParityEtaPowers

/-- For positive indices prime to the local modulus, the primitive shift sum is
exactly the corresponding entry of the Hecke action, without any residue sign
hypotheses (`th:primshift`). -/
@[blueprint "lem_primitive_shift_eq_hecke_entry"]
theorem shiftSum_eq_heckeShiftEntry_of_coprime (D : LocalData) (hD : D.Restricted)
    (L d s : ℕ) (hd : 0 < d) (hs : 0 < s) (hds : (d * s).Coprime D.M) :
    shiftSum D.F D.S L d s = heckeShiftEntry (heckeTensorCoeff D.F D.S) L d s := by
  have hdivisors {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (hS : n.primeFactors ⊆ D.S)
      (htds : t ∣ d * s) : (n.gcd t).divisors = {1} := by
    have hgcd : n.gcd t = 1 := by
      apply Nat.coprime_of_dvd
      intro p hp hpn hpt
      have hpS := hS (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩)
      have hpM : p ∣ D.M := Finset.dvd_prod_of_mem id hpS
      exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (hpt.trans htds) hds) hpM
    ext e
    rw [Nat.mem_divisors, Finset.mem_singleton,
      and_iff_left (Nat.gcd_pos_of_pos_right n ht).ne', hgcd, Nat.dvd_one]
  have hsupport := (primitiveTensor_support_lexMax D hD).1
  simp only [shiftSum, heckeShiftEntry, Finsupp.sum]
  refine Finset.sum_congr rfl fun ac hac ↦ ?_
  obtain ⟨ha, hc, haS, hcS, _, _⟩ := hsupport ac hac
  rw [hdivisors ha hd haS (dvd_mul_right d s), hdivisors hc hs hcS (dvd_mul_left s d)]
  simp only [Finset.sum_singleton, one_pow, Nat.div_one]

end PartitionParityEtaPowers
