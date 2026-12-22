/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Order.Preorder.Finsupp

/-! # Reduction by a common square -/

public section

namespace PartitionParityEtaPowers.Shifts

private theorem prime_power_product_val (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (k : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ k q).factorization p = if p ∈ S then k p else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero)]
  calc
    _ = ∑ q ∈ S, if q = p then k q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hS q hq).factorization_pow, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' _ _ _

private theorem square_val (h p : ℕ) : (h ^ 2).factorization p = 2 * h.factorization p := by
  rw [Nat.factorization_pow, two_nsmul, Finsupp.add_apply, two_mul]

private theorem column_val {c j h : ℕ} (hj : j ≠ 0) (hh : h ≠ 0) (hc : c = j * h ^ 2)
    (p : ℕ) : c.factorization p = j.factorization p + 2 * h.factorization p := by
  rw [hc, Nat.factorization_mul hj (pow_ne_zero _ hh), Finsupp.add_apply, square_val]

/-- At a local prime, the absence of a further common square exactly determines the height.
Used in `eq:primshift`. -/
private theorem reduced_at_prime_iff {c y j u h p : ℕ} (hp : p.Prime)
    (hj : j ≠ 0) (hu : u ≠ 0) (hh : h ≠ 0) (hc : c = j * h ^ 2) (hy : y = h * u) :
    (p ^ 2 ∣ j → ¬p ∣ u) ↔ h.factorization p = min (y.factorization p) (c.factorization p / 2) := by
  have hc' := column_val hj hh hc p
  have hy' : y.factorization p = h.factorization p + u.factorization p := by
    rw [hy, Nat.factorization_mul hh hu, Finsupp.add_apply]
  rw [hp.pow_dvd_iff_le_factorization hj, hp.dvd_iff_one_le_factorization hu]
  constructor
  · intro hred
    have hle : h.factorization p ≤ min (y.factorization p) (c.factorization p / 2) :=
      le_min (by omega) (by omega)
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hylt := hlt.trans_le (min_le_left (y.factorization p) (c.factorization p / 2))
    have hclt := hlt.trans_le (min_le_right (y.factorization p) (c.factorization p / 2))
    exact hred (by omega) (by omega)
  · intro hmin hj' hu'
    have hylt : h.factorization p < y.factorization p := by omega
    have hclt : h.factorization p < c.factorization p / 2 := by omega
    exact (not_lt_of_ge hmin.ge) (lt_min hylt hclt)

/-- Factor the unique common square out of the column and the root, leaving no
prime whose square divides the reduced column and which divides the reduced root.
Used in `eq:primshift`. -/
@[blueprint "lem_primitive_root_reduction"]
theorem primitiveRoot_reduction (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (c y : ℕ) (hc : 0 < c) (hy : 0 < y) (hcS : c.primeFactors ⊆ S) :
    ∃! r : ℕ × ℕ × ℕ,
      0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2 ∧
        c = r.1 * r.2.2 ^ 2 ∧ y = r.2.2 * r.2.1 ∧
        ∀ p ∈ S, p ^ 2 ∣ r.1 → ¬ p ∣ r.2.1 := by
  let k (p : ℕ) := min (y.factorization p) (c.factorization p / 2)
  let h := ∏ p ∈ S, p ^ k p
  have hh : 0 < h := Finset.prod_pos (fun p hp ↦ pow_pos (hS p hp).pos _)
  have hval (p : ℕ) : h.factorization p = if p ∈ S then k p else 0 :=
    prime_power_product_val S hS k p
  have hdiv_c : h ^ 2 ∣ c := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hh.ne') hc.ne').mp <| by
    intro p
    rw [square_val, hval]
    split_ifs
    · have hk : k p ≤ c.factorization p / 2 := min_le_right _ _
      omega
    · simp
  have hdiv_y : h ∣ y := (Nat.factorization_le_iff_dvd hh.ne' hy.ne').mp <| by
    intro p
    rw [hval]
    split_ifs
    · exact min_le_left _ _
    · exact Nat.zero_le _
  obtain ⟨j, hcj⟩ := hdiv_c
  obtain ⟨u, hyu⟩ := hdiv_y
  have hcj' : c = j * h ^ 2 := hcj.trans (mul_comm _ _)
  have hj : 0 < j := Nat.pos_of_ne_zero (fun hj ↦ hc.ne' (by simpa [hj] using hcj))
  have hu : 0 < u := Nat.pos_of_ne_zero (fun hu ↦ hy.ne' (by simpa [hu] using hyu))
  refine ⟨(j, u, h), ⟨hj, hu, hh, hcj', hyu, ?_⟩, ?_⟩
  · intro p hp
    exact (reduced_at_prime_iff (hS p hp) hj.ne' hu.ne' hh.ne' hcj' hyu).mpr
      ((hval p).trans (ite_eq_left hp))
  · rintro ⟨j', u', h'⟩ ⟨hj', hu', hh', hc', hy', hred⟩
    have he : h' = h := by
      apply Nat.eq_of_factorization_eq hh'.ne' hh.ne'
      intro p
      rw [hval]
      by_cases hp : p ∈ S
      · rw [ite_eq_left hp]
        exact (reduced_at_prime_iff (hS p hp) hj'.ne' hu'.ne' hh'.ne' hc' hy').mp (hred p hp)
      · rw [ite_eq_right hp]
        have hcp : c.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          rw [Nat.support_factorization]
          exact fun hcp ↦ hp (hcS hcp)
        have hp' := column_val hj'.ne' hh'.ne' hc' p
        omega
    subst h'
    have hj_eq : j' = j := (mul_left_inj' (pow_ne_zero _ hh.ne')).mp (hc'.symm.trans hcj')
    have hu_eq : u' = u := (mul_right_inj' hh.ne').mp (hy'.symm.trans hyu)
    rw [hj_eq, hu_eq]

end PartitionParityEtaPowers.Shifts
