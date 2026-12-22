/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Prod.Lex.Basic
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import PartitionParityEtaPowers.Shifts.Contracts.HeckeTensorMulLexMax
import PartitionParityEtaPowers.Shifts.SquareMod

/-! # Support of the primitive Hecke tensor -/

public section

namespace PartitionParityEtaPowers

private theorem mem_support_sum_single_of_unique {ι : Type*} {s : Finset ι}
    {i : ι} (hi : i ∈ s) (f : ι → ℕ × ℕ)
    (h : ∀ j ∈ s, j ≠ i → f j ≠ f i) :
    f i ∈ (∑ j ∈ s, (Finsupp.single (f j) 1 : HeckeTensor)).support := by
  rw [Finsupp.mem_support_iff]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · exact fun j hj hji ↦ Finsupp.single_eq_of_ne' (h j hj hji)

private theorem subsetProduct_pos (D : LocalData) {U : Finset ℕ} (hU : U ⊆ D.S) :
    0 < U.prod id :=
  Finset.prod_pos fun p hp ↦ (D.primes p (hU hp)).1.pos

private theorem subsetProduct_sq_lt (D : LocalData) {U : Finset ℕ} (hU : U ⊆ D.S)
    (hne : U ≠ D.S) : U.prod id ^ 2 < D.M ^ 2 := by
  obtain ⟨p, hp⟩ := Finset.sdiff_nonempty.mpr (fun h ↦ hne (Finset.Subset.antisymm hU h))
  have hp_prod : p ≤ (D.S \ U).prod id :=
    Nat.le_of_dvd (subsetProduct_pos D Finset.sdiff_subset) (Finset.dvd_prod_of_mem id hp)
  have hprod : 1 < (D.S \ U).prod id :=
    ((D.primes p (Finset.mem_sdiff.mp hp).1).1.one_lt).trans_le hp_prod
  apply Nat.pow_left_strictMono (by decide : (2 : ℕ) ≠ 0)
  change U.prod id < D.S.prod id
  rw [← Finset.prod_sdiff hU (f := id)]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hprod (subsetProduct_pos D hU)

private theorem primitiveTensor_coordinate {D : LocalData} (hD : D.Restricted)
    {U : Finset ℕ} (hU : U ⊆ D.S) {b : ℕ} (hb : b ∈ D.F) {e : ℕ}
    (he : e ∈ ((U.prod id ^ 2).gcd b).divisors) :
    let a := U.prod id ^ 2 * b / e ^ 2
    0 < a ∧ a.primeFactors ⊆ D.S ∧ a ≡ D.g [MOD 24] := by
  intro a
  have he₁ := (Nat.dvd_of_mem_divisors he).trans (Nat.gcd_dvd_left _ _)
  have he₂ := (Nat.dvd_of_mem_divisors he).trans (Nat.gcd_dvd_right _ _)
  have he_sq : e ^ 2 ∣ U.prod id ^ 2 * b := by
    simpa only [pow_two] using Nat.mul_dvd_mul he₁ he₂
  have ha_exact : a * e ^ 2 = U.prod id ^ 2 * b := Nat.div_mul_cancel he_sq
  have hU_pos := subsetProduct_pos D hU
  have hb_pos := (D.valid b hb).1
  have ha_pos : 0 < a := Nat.div_pos
    (Nat.le_of_dvd (Nat.mul_pos (pow_pos hU_pos _) hb_pos) he_sq)
    (pow_pos (Nat.pos_of_mem_divisors he) _)
  refine ⟨ha_pos, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpp, hpa, _⟩ := Nat.mem_primeFactors.mp hp
    have hpdvd : p ∣ U.prod id ^ 2 * b := ha_exact ▸ dvd_mul_of_dvd_left hpa (e ^ 2)
    rcases hpp.dvd_mul.mp hpdvd with h | h
    · have hmem : p ∈ (∏ q ∈ U, q).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_of_dvd_pow h, hU_pos.ne'⟩
      rw [Nat.primeFactors_prod (fun q hq ↦ (D.primes q (hU hq)).1)] at hmem
      exact hU hmem
    · exact hD.2.2 b hb (Nat.mem_primeFactors.mpr ⟨hpp, h, hb_pos.ne'⟩)
  · have hU₆ : (U.prod id).Coprime 6 := by
      apply Nat.Coprime.prod_left
      intro p hp
      obtain ⟨hpp, hp₃⟩ := D.primes p (hU hp)
      refine hpp.coprime_iff_not_dvd.mpr fun h ↦ ?_
      rcases hpp.dvd_mul.mp (show p ∣ 2 * 3 from h) with h₂ | h₃
      · exact (not_le_of_gt ((by decide : 2 < 3).trans hp₃)) (Nat.le_of_dvd (by decide) h₂)
      · exact (not_le_of_gt hp₃) (Nat.le_of_dvd (by decide) h₃)
    have he₆ : e.Coprime 6 := Nat.Coprime.of_dvd_left he₁ (hU₆.pow_left 2)
    calc
      a ≡ a * e ^ 2 [MOD 24] := by
        simpa only [mul_one] using (Shifts.sq_modEq_one_of_coprime_six e he₆).symm.mul_left a
      _ = U.prod id ^ 2 * b := ha_exact
      _ ≡ b [MOD 24] := by
        simpa only [one_mul] using (Shifts.sq_modEq_one_of_coprime_six _ hU₆).mul_right b
      _ ≡ D.g [MOD 24] := (D.valid b hb).2

/-- For restricted data the primitive tensor has positive, locally supported indices
of grade `g`. Its largest lexicographic index is `(J, max F)` with coefficient one
(`eq:primtensor`). -/
@[blueprint "lem_primitive_tensor_support"]
theorem primitiveTensor_support_lexMax (D : LocalData) (hD : D.Restricted) :
    let W := heckeTensorCoeff D.F D.S
    let top := (shiftBound D.F D.S, D.F.sup id)
    (∀ ac ∈ W.support, 0 < ac.1 ∧ 0 < ac.2 ∧
      ac.1.primeFactors ⊆ D.S ∧ ac.2.primeFactors ⊆ D.S ∧
      ac.1 ≡ D.g [MOD 24] ∧ ac.2 ≡ D.g [MOD 24]) ∧
      (∀ ac ∈ W.support, toLex ac ≤ toLex top) ∧ W top = 1 ∧ W ≠ 0 := by
  intro tensor top
  let index (U : Finset ℕ) : ℕ × ℕ := (U.prod id ^ 2, (D.S \ U).prod id ^ 2)
  let V : HeckeTensor := ∑ U ∈ D.S.powerset, Finsupp.single (index U) 1
  let W : HeckeTensor := ∑ bc ∈ D.F ×ˢ D.F, Finsupp.single bc 1
  have htensor : tensor = heckeTensorMul V W := by
    simp only [tensor, heckeTensorCoeff, V, index, W, Finset.sum_product]
  have hV {ac : ℕ × ℕ} (hac : ac ∈ V.support) :
      ∃ U ⊆ D.S, ac = index U := by
    obtain ⟨U, hU, h⟩ := Finsupp.mem_support_finsetSum ac hac
    exact ⟨U, Finset.mem_powerset.mp hU, ((Finsupp.mem_support_single _ _ _).mp h).1⟩
  have hW {bc : ℕ × ℕ} (hbc : bc ∈ W.support) : bc.1 ∈ D.F ∧ bc.2 ∈ D.F := by
    obtain ⟨k, hk, h⟩ := Finsupp.mem_support_finsetSum bc hbc
    have hbc' := ((Finsupp.mem_support_single _ _ _).mp h).1
    rw [hbc']
    exact Finset.mem_product.mp hk
  have hV_pos (ac : ℕ × ℕ) (hac : ac ∈ V.support) : 0 < ac.1 ∧ 0 < ac.2 := by
    obtain ⟨U, hU, rfl⟩ := hV hac
    exact ⟨pow_pos (subsetProduct_pos D hU) _,
      pow_pos (subsetProduct_pos D Finset.sdiff_subset) _⟩
  have hW_pos (bc : ℕ × ℕ) (hbc : bc ∈ W.support) : 0 < bc.1 ∧ 0 < bc.2 :=
    ⟨(D.valid _ (hW hbc).1).1, (D.valid _ (hW hbc).2).1⟩
  have hV_top : index D.S = (D.M ^ 2, 1) := by simp [index, LocalData.M]
  have hV_top_mem : (D.M ^ 2, 1) ∈ V.support := by
    rw [← hV_top]
    refine mem_support_sum_single_of_unique (Finset.mem_powerset.mpr Finset.Subset.rfl) index
      fun U hU hne heq ↦ ?_
    exact (subsetProduct_sq_lt D (Finset.mem_powerset.mp hU) hne).ne (congrArg Prod.fst heq)
  have hV_max (ac : ℕ × ℕ) (hac : ac ∈ V.support) : toLex ac ≤ toLex (D.M ^ 2, 1) := by
    obtain ⟨U, hU, rfl⟩ := hV hac
    by_cases heq : U = D.S
    · rw [heq, hV_top]
    · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (subsetProduct_sq_lt D hU heq)))
  let b := D.F.sup id
  have hb : b ∈ D.F := by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' (H := D.nonempty) id
    rw [Finset.sup'_eq_sup D.nonempty id, id_eq] at heq
    change D.F.sup id ∈ D.F
    rwa [heq]
  have hW_top_mem : (b, b) ∈ W.support :=
    mem_support_sum_single_of_unique (Finset.mem_product.mpr ⟨hb, hb⟩) id
      (fun _ _ hne ↦ hne)
  have hW_max (bc : ℕ × ℕ) (hbc : bc ∈ W.support) : toLex bc ≤ toLex (b, b) :=
    Prod.Lex.toLex_le_toLex'.mpr ⟨Finset.le_sup (f := id) (hW hbc).1,
      fun _ ↦ Finset.le_sup (f := id) (hW hbc).2⟩
  have htop : top = (D.M ^ 2 * b, 1 * b) := by simp [top, shiftBound, LocalData.M, b]
  have hlead := heckeTensorMul_lexMax V W (D.M ^ 2, 1) (b, b)
    hV_pos hW_pos hV_top_mem hW_top_mem hV_max hW_max
  rw [htensor, htop]
  refine ⟨?_, hlead.2, hlead.1, ?_⟩
  · intro ac hac
    simp only [heckeTensorMul, Finsupp.sum] at hac
    obtain ⟨p, hp, hac⟩ := Finsupp.mem_support_finsetSum ac hac
    obtain ⟨q, hq, hac⟩ := Finsupp.mem_support_finsetSum ac hac
    obtain ⟨e, he, hac⟩ := Finsupp.mem_support_finsetSum ac hac
    obtain ⟨f, hf, hac⟩ := Finsupp.mem_support_finsetSum ac hac
    obtain ⟨U, hU, rfl⟩ := hV hp
    obtain ⟨hb₁, hb₂⟩ := hW hq
    rcases ((Finsupp.mem_support_single _ _ _).mp hac).1 with rfl
    obtain ⟨ha₁, hp₁, hg₁⟩ := primitiveTensor_coordinate hD hU hb₁ he
    obtain ⟨ha₂, hp₂, hg₂⟩ := primitiveTensor_coordinate hD Finset.sdiff_subset hb₂ hf
    exact ⟨ha₁, ha₂, hp₁, hp₂, hg₁, hg₂⟩
  · intro h
    simpa [h] using hlead.1

end PartitionParityEtaPowers
