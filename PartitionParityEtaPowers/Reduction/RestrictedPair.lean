/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import PartitionParityEtaPowers.Reduction.ComparisonGrade

/-! # Reduction of local data to zero valuations -/

public section

namespace PartitionParityEtaPowers

open Reduction (mul_self_modEq_one dvd_mul_add_of_grade)

private theorem prime_coprime_six {p : ℕ} (hp : p.Prime) : p.Coprime 6 ↔ 3 < p := by
  constructor
  · intro h
    have h₂ : p ≠ 2 := fun he ↦ (by decide : ¬ Nat.Coprime 2 6) (he ▸ h)
    have h₃ : p ≠ 3 := fun he ↦ (by decide : ¬ Nat.Coprime 3 6) (he ▸ h)
    have := hp.two_le
    omega
  · intro h
    refine hp.coprime_iff_not_dvd.2 fun hd ↦ ?_
    change p ∣ 2 * 3 at hd
    rcases hp.dvd_mul.mp hd with h₂ | h₃
    · exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h₂)
    · exact (not_le_of_gt h) (Nat.le_of_dvd (by decide) h₃)

private theorem factorization_prod_prime_powers {T : Finset ℕ} {e : ℕ → ℕ}
    (hT : ∀ p ∈ T, p.Prime) (p : ℕ) :
    (∏ q ∈ T, q ^ e q).factorization p = if p ∈ T then e p else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq ↦ pow_ne_zero _ (hT q hq).ne_zero)]
  rw [Finset.sum_congr rfl (g := fun q ↦ if q = p then e q else 0) (by
    intro q hq
    rw [(hT q hq).factorization_pow, Finsupp.single_apply])]
  by_cases hp : p ∈ T
  · rw [ite_eq_left hp, Finset.sum_eq_single_of_mem p hp]
    · simp
    · intro q _ hqp
      simp [hqp]
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun q hq ↦ ite_eq_right (show q ≠ p from fun he ↦ hp (he ▸ hq))

private theorem coprime_factorization_quotient {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (a / p ^ a.factorization p).Coprime p := by
  have hd : p ^ a.factorization p ∣ a :=
    (hp.pow_dvd_iff_le_factorization ha.ne').2 le_rfl
  have hquot : a / p ^ a.factorization p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd ha hd) (pow_pos hp.pos _)).ne'
  have hf : (a / p ^ a.factorization p).factorization p = 0 := by
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_pow_self hp, tsub_self]
  refine (hp.coprime_iff_not_dvd.2 fun h ↦ ?_).symm
  have hle := (hp.pow_dvd_iff_le_factorization (k := 1) hquot).1 (by simpa using h)
  omega

private theorem chi_mul (p : ℕ) (x y : ℤ) : chi p (x * y) = chi p x * chi p y :=
  jacobiSym.mul_left x y p

private theorem delta_image_mul (F : Finset ℕ) {a : ℕ} (ha : 0 < a) (n : ℤ) :
    delta (F.image (fun m ↦ a * m)) n = delta F ((a : ℤ) * n) := by
  unfold delta
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left ha h)]
  simp only [Nat.cast_mul, mul_left_comm, mul_assoc]

/-- A restricted comparison is a sum at two admissible dilates of the old index (`lem:dom`). -/
@[blueprint "lem_restricted_pair"]
theorem LocalData.exists_restricted_pair (C : LocalData) :
    ∃ D : LocalData, D.Restricted ∧
      (HasCommonSquarefreePart C.F → HasCommonSquarefreePart D.F) ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      ∀ n : ℕ, D.Admissible n → C.Admissible (a * n) ∧ C.Admissible (b * n) ∧
        delta D.F n = delta C.F ((a : ℤ) * n) + delta C.F ((b : ℤ) * n) := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max 3 ((C.F ∪ C.S).sup id) + 1)
  have hq₃ : 3 < q := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hq
  have hq_large {m : ℕ} (hm : m ∈ C.F ∪ C.S) : m < q :=
    lt_of_lt_of_le (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hm).trans
      (le_max_right _ _))) hq
  let T := insert q (C.S ∪ C.F.biUnion Nat.primeFactors)
  have hST : C.S ⊆ T := fun p hp ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
  have hFT {m : ℕ} (hm : m ∈ C.F) : m.primeFactors ⊆ T :=
    fun p hp ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨m, hm, hp⟩))
  have hT : ∀ p ∈ T, p.Prime ∧ 3 < p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hprime, hq₃⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · exact C.primes p hp
    obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
    have hm_grade := (C.valid m hm).2
    have hm_square := (hm_grade.mul hm_grade).trans (mul_self_modEq_one C.unit_grade)
    have hm_cop : m.Coprime 6 := (Nat.coprime_of_mul_modEq_one m hm_square).of_dvd_right
      (by decide : 6 ∣ 24)
    exact ⟨Nat.prime_of_mem_primeFactors hpm, (prime_coprime_six
      (Nat.prime_of_mem_primeFactors hpm)).mp (hm_cop.of_dvd_left
        (Nat.dvd_of_mem_primeFactors hpm))⟩
  -- Put the prescribed valuations into `a`, including one factor at each new prime.
  let e (p : ℕ) := if p ∈ C.S then C.k p else 1
  let a := ∏ p ∈ T, p ^ e p
  let b := q ^ 2 * a
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (hT p hp).1.ne_zero
  have ha : 0 < a := Nat.pos_of_ne_zero ha0
  have hq2 : 0 < q ^ 2 := pow_pos hprime.pos _
  have hb : 0 < b := Nat.mul_pos hq2 ha
  have haf (p : ℕ) : a.factorization p = if p ∈ T then e p else 0 :=
    factorization_prod_prime_powers (fun p hp ↦ (hT p hp).1) p
  have hak {p : ℕ} (hp : p ∈ C.S) : a.factorization p = C.k p := by
    rw [haf, ite_eq_left (hST hp), show e p = C.k p from ite_eq_left hp]
  have had {p : ℕ} (hp : p ∈ C.S) : p ^ C.k p ∣ a :=
    ((C.primes p hp).1.pow_dvd_iff_le_factorization ha0).2 (hak hp).ge
  have hac : a.Coprime 6 := Nat.Coprime.prod_left fun p hp ↦
    ((prime_coprime_six (hT p hp).1).2 (hT p hp).2).pow_left _
  have hqsq : q ^ 2 ≡ 1 [MOD 24] := by
    simpa only [pow_two] using mul_self_modEq_one ((prime_coprime_six hprime).2 hq₃)
  have hba : b ≡ a [MOD 24] := by
    simpa only [one_mul] using hqsq.mul (Nat.ModEq.refl a)
  have hq_ndvd {p : ℕ} (hp : p ∈ C.S) : ¬p ∣ q ^ 2 := fun hd ↦
    (hq_large (Finset.mem_union_right _ hp)).ne (Nat.prime_eq_prime_of_dvd_pow
      (C.primes p hp).1 hprime hd)
  have hq_chi {p : ℕ} (hp : p ∈ C.S) : chi p ((q ^ 2 : ℕ) : ℤ) = 1 := by
    have hcop : p.Coprime q := (C.primes p hp).1.coprime_iff_not_dvd.mpr fun hd ↦
      hq_ndvd hp (dvd_pow hd (by decide))
    rw [Nat.cast_pow]
    exact jacobiSym.sq_one' hcop.symm
  let u (p : ℕ) := chi p (a / p ^ C.k p : ℕ)
  let sig (p : ℕ) := if p ∈ C.S then u p * C.sigma p else 1
  have hu {p : ℕ} (hp : p ∈ C.S) : (a / p ^ C.k p).Coprime p := by
    rw [← hak hp]
    exact coprime_factorization_quotient (C.primes p hp).1 ha
  have hzero {p : ℕ} (hp : p ∈ T) (ha_ndvd : ¬p ∣ a) : p ∈ C.S ∧ C.k p = 0 := by
    have he : e p = 0 := by
      simpa only [haf, ite_eq_left hp] using Nat.factorization_eq_zero_of_not_dvd ha_ndvd
    have hpS : p ∈ C.S := by
      by_contra hpS
      simp [e, hpS] at he
    exact ⟨hpS, by simpa only [e, ite_eq_left hpS] using he⟩
  have hcomp {p m : ℕ} (hp : p ∈ T) (hm : m ∈ C.F) (hd : ¬p ∣ a * m) :
      chi p ((a * m : ℕ) : ℤ) = -sig p := by
    obtain ⟨hpS, hk⟩ := hzero hp (fun h ↦ hd (dvd_mul_of_dvd_left h m))
    have hm_ndvd : ¬p ∣ m := fun h ↦ hd (dvd_mul_of_dvd_right h a)
    simp only [sig, ite_eq_left hpS, u, hk, pow_zero, Nat.div_one, Nat.cast_mul,
      chi_mul, C.compatible p hpS hk m hm hm_ndvd, mul_neg]
  let A := C.F.image (fun m ↦ a * m)
  let B := C.F.image (fun m ↦ b * m)
  let D : LocalData :=
    { g := a * C.g
      F := A ∪ B
      unit_grade := hac.mul_left C.unit_grade
      nonempty := by
        obtain ⟨m, hm⟩ := C.nonempty
        exact ⟨a * m, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)⟩
      valid := by
        intro m hm
        rcases Finset.mem_union.mp hm with hm | hm
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
          exact ⟨Nat.mul_pos ha (C.valid v hv).1, (C.valid v hv).2.mul_left a⟩
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
          exact ⟨Nat.mul_pos hb (C.valid v hv).1, hba.mul (C.valid v hv).2⟩
      S := T
      k := 0
      sigma := sig
      primes := hT
      signs := by
        intro p _
        by_cases hp : p ∈ C.S
        · have hsign : u p = 1 ∨ u p = -1 := jacobiSym.eq_one_or_neg_one (hu hp)
          rw [show sig p = u p * C.sigma p from ite_eq_left hp]
          rcases hsign with h | h <;> rcases C.signs p hp with h' | h' <;> simp [h, h']
        · exact Or.inl (ite_eq_right hp)
      compatible := by
        intro p hp _ m hm hd
        rcases Finset.mem_union.mp hm with hm | hm
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
          exact hcomp hp hv hd
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
          change ¬ p ∣ q ^ 2 * a * v at hd
          rw [mul_assoc] at hd
          have hd' : ¬p ∣ a * v := fun h ↦ hd (dvd_mul_of_dvd_right h _)
          have hpS := (hzero hp (fun h ↦ hd' (dvd_mul_of_dvd_left h v))).1
          change chi p ((q ^ 2 * a * v : ℕ) : ℤ) = -sig p
          rw [mul_assoc, Nat.cast_mul, chi_mul, hq_chi hpS, one_mul]
          exact hcomp hp hv hd' }
  have haT : a.primeFactors ⊆ T := by
    intro p hp
    by_contra h
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, haf, ite_eq_right h] at hp
    exact hp rfl
  have hbT : b.primeFactors ⊆ T := by
    intro p hp
    change p ∈ (q ^ 2 * a).primeFactors at hp
    rw [Nat.primeFactors_mul hq2.ne' ha0, Finset.mem_union] at hp
    rcases hp with hp | hp
    · have he := Nat.prime_eq_prime_of_dvd_pow (Nat.prime_of_mem_primeFactors hp) hprime
        (Nat.dvd_of_mem_primeFactors hp)
      exact he ▸ Finset.mem_insert_self _ _
    · exact haT hp
  have hrestrict : D.Restricted := by
    refine ⟨⟨q, Finset.mem_insert_self _ _⟩, fun _ _ ↦ rfl, ?_⟩
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
      rw [Nat.primeFactors_mul ha0 (C.valid v hv).1.ne']
      exact Finset.union_subset haT (hFT hv)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
      rw [Nat.primeFactors_mul hb.ne' (C.valid v hv).1.ne']
      exact Finset.union_subset hbT (hFT hv)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun m hm hm' ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hm'
    have hwpos := (C.valid w hw).1
    have he : a * (q ^ 2 * w) = a * v := by
      simpa only [b, mul_comm (q ^ 2) a, mul_assoc] using heq
    have hle : q ≤ q ^ 2 * w := calc
      q = q * (1 * 1) := by simp
      _ ≤ q * (q * w) := Nat.mul_le_mul_left q (Nat.mul_le_mul hprime.pos hwpos)
      _ = q ^ 2 * w := by rw [pow_two, mul_assoc]
    exact (hq_large (Finset.mem_union_left _ hv)).not_ge
      ((Nat.eq_of_mul_eq_mul_left ha he) ▸ hle)
  -- Multiplying every member of `C.F` by `a`, and then some of them by the square `q ^ 2`,
  -- does not change the squarefree part, so the square class is inherited.
  have hsquare : HasCommonSquarefreePart C.F → HasCommonSquarefreePart D.F := by
    intro hC
    have hmemF : ∀ m ∈ D.F, ∃ v ∈ C.F, m = a * v ∨ m = q ^ 2 * a * v := by
      intro m hm
      rcases Finset.mem_union.mp hm with hm | hm
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨v, hv, Or.inl rfl⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨v, hv, Or.inr (by simp [b, mul_comm (q ^ 2) a, mul_assoc])⟩
    intro m hm n hn
    obtain ⟨v, hv, hmv⟩ := hmemF m hm
    obtain ⟨w, hw, hnw⟩ := hmemF n hn
    obtain ⟨α, β, hα, hβ, hvw⟩ := hC v hv w hw
    have hqpos := hprime.pos
    rcases hmv with rfl | rfl <;> rcases hnw with rfl | rfl
    · exact ⟨α, β, hα, hβ, by
        calc a * v * α ^ 2 = a * (v * α ^ 2) := by ring
          _ = a * (w * β ^ 2) := by rw [hvw]
          _ = a * w * β ^ 2 := by ring⟩
    · exact ⟨α * q, β, Nat.mul_pos hα hqpos, hβ, by
        calc a * v * (α * q) ^ 2 = q ^ 2 * a * (v * α ^ 2) := by ring
          _ = q ^ 2 * a * (w * β ^ 2) := by rw [hvw]
          _ = q ^ 2 * a * w * β ^ 2 := by ring⟩
    · exact ⟨α, β * q, hα, Nat.mul_pos hβ hqpos, by
        calc q ^ 2 * a * v * α ^ 2 = q ^ 2 * (a * (v * α ^ 2)) := by ring
          _ = q ^ 2 * (a * (w * β ^ 2)) := by rw [hvw]
          _ = a * w * (β * q) ^ 2 := by ring⟩
    · exact ⟨α, β, hα, hβ, by
        calc q ^ 2 * a * v * α ^ 2 = q ^ 2 * a * (v * α ^ 2) := by ring
          _ = q ^ 2 * a * (w * β ^ 2) := by rw [hvw]
          _ = q ^ 2 * a * w * β ^ 2 := by ring⟩
  refine ⟨D, hrestrict, hsquare, a, b, ha, hb, ?_⟩
  intro n hn
  have han : C.Admissible (a * n) := by
    have hag : a * (a * C.g) ≡ C.g [MOD 24] := by
      simpa only [mul_assoc, one_mul] using (mul_self_modEq_one hac).mul (Nat.ModEq.refl C.g)
    refine ⟨Nat.mul_pos ha hn.1, dvd_mul_add_of_grade hn.2.1 hag, ?_⟩
    intro p hp
    have hnloc := hn.2.2 p (hST hp)
    have hnval : n.factorization p = 0 := hnloc.1
    have hnsig : chi p (-(n : ℤ)) = u p * C.sigma p := by
      simpa only [D, Pi.zero_apply, pow_zero, Nat.div_one, sig, ite_eq_left hp] using hnloc.2
    refine ⟨by rw [Nat.factorization_mul ha0 hn.1.ne', Finsupp.add_apply, hak hp, hnval, add_zero],
      ?_⟩
    have hdiv : a * n / p ^ C.k p = a / p ^ C.k p * n := by
      rw [mul_comm a n, Nat.mul_div_assoc _ (had hp), mul_comm n]
    rw [hdiv, Nat.cast_mul, ← mul_neg, chi_mul, hnsig, ← mul_assoc]
    change u p * u p * C.sigma p = C.sigma p
    rw [← pow_two, show u p ^ 2 = 1 from jacobiSym.sq_one (hu hp), one_mul]
  have hbn : C.Admissible (b * n) := by
    change C.Admissible ((q ^ 2 * a) * n)
    rw [mul_assoc]
    have hqg : q ^ 2 * C.g ≡ C.g [MOD 24] := by
      simpa only [one_mul] using hqsq.mul (Nat.ModEq.refl C.g)
    refine ⟨Nat.mul_pos hq2 han.1, dvd_mul_add_of_grade han.2.1 hqg, ?_⟩
    intro p hp
    obtain ⟨hval, hsign⟩ := han.2.2 p hp
    refine ⟨by rw [Nat.factorization_mul hq2.ne' han.1.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hq_ndvd hp), zero_add, hval], ?_⟩
    have hd := ((C.primes p hp).1.pow_dvd_iff_le_factorization han.1.ne').2 hval.ge
    simpa only [Nat.mul_div_assoc _ hd, Nat.cast_mul, ← mul_neg, chi_mul, hq_chi hp, one_mul]
      using hsign
  refine ⟨han, hbn, ?_⟩
  change delta (A ∪ B) n = _
  rw [show delta (A ∪ B) n = delta A n + delta B n from Finset.sum_union hdisj,
    delta_image_mul _ ha, delta_image_mul _ hb]

end PartitionParityEtaPowers
