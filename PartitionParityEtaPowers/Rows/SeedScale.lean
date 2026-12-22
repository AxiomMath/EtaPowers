/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import PartitionParityEtaPowers.Objectives.ShiftRank
import PartitionParityEtaPowers.Rows.PrimitiveGrades
import PartitionParityEtaPowers.Rows.TensorGrade
import PartitionParityEtaPowers.Shifts.Contracts.HeckeTensorMulLexMax

/-! # A common rank cutoff for both seeds -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

private def Graded (V : HeckeTensor) (g : ℕ) : Prop :=
  ∀ p ∈ V.support, p.1.Coprime 6 ∧ p.2.Coprime 6 ∧ p.1 ≡ g [MOD 24] ∧ p.2 ≡ g [MOD 24]

private theorem pos_of_coprime_six {n : ℕ} (h : n.Coprime 6) : 0 < n := by
  by_contra! hn
  have := Nat.eq_zero_of_le_zero hn
  simp_all

private lemma graded_mul {V W : HeckeTensor} {a b : ℕ} (hV : V ≠ 0) (hW : W ≠ 0)
    (hgV : Graded V a) (hgW : Graded W b) :
    heckeTensorMul V W ≠ 0 ∧ Graded (heckeTensorMul V W) (a * b) := by
  classical
  refine ⟨?_, tensor_grade_mul V W a b a b hgV hgW⟩
  obtain ⟨v, hv, hv'⟩ := V.support.exists_max_image toLex (Finsupp.support_nonempty_iff.mpr hV)
  obtain ⟨w, hw, hw'⟩ := W.support.exists_max_image toLex (Finsupp.support_nonempty_iff.mpr hW)
  have hm := heckeTensorMul_lexMax V W v w
    (fun p hp ↦ ⟨pos_of_coprime_six (hgV p hp).1, pos_of_coprime_six (hgV p hp).2.1⟩)
    (fun p hp ↦ ⟨pos_of_coprime_six (hgW p hp).1, pos_of_coprime_six (hgW p hp).2.1⟩)
    hv hw hv' hw'
  intro hz
  simpa [hz] using hm.1

private lemma nonzero_rank_entry {V : HeckeTensor} {L h M : ℕ}
    (hr : 0 < (heckeShiftMatrix V L h h M 1 1).rank) :
    ∃ d ∈ shiftIndices L (5 * h) M 1, ∃ s ∈ shiftIndices L (11 * h) M 1,
      heckeShiftEntry V L d s = 1 := by
  classical
  by_contra! he
  have hz : heckeShiftMatrix V L h h M 1 1 = 0 := by
    ext d s
    exact (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ (he d d.property s s.property)
  simp [hz] at hr

/-- The seed entries exist with a single prime and power of four, before introducing
any row or auxiliary prime sets (`sec:seed`). -/
@[blueprint "lem_rows_seed_scale"]
theorem exists_seed_scale (hmod : Inputs.LevelNineModularity)
    (htr : Inputs.GammaOneIntegralTransport) (hst : Inputs.GammaOneSturmModTwo)
    (D : LocalData) (K : ℝ) (hD : D.RowAdmissible K) :
    ∃ α L : ℕ, α.Prime ∧ 3 < α ∧ α ≡ 5 * D.g [MOD 24] ∧ ¬ α ∣ D.M ∧ 16 ≤ L ∧
      IsPowerOfFour L ∧
      let T : HeckeTensor := Finsupp.single (α, α) 1
      ∀ i : Fin 2,
        let Ti := if i.val = 0 then T else heckeTensorMul T T
        let h := D.g * α ^ (i.val + 1)
        ∃ d ∈ shiftIndices L (5 * h) D.M 1, ∃ s ∈ shiftIndices L (11 * h) D.M 1,
          heckeShiftEntry (heckeTensorMul Ti (heckeTensorCoeff D.F D.S)) L d s = 1 := by
  classical
  have hM : 0 < D.M := Finset.prod_pos fun p hp ↦ (D.primes p hp).1.pos
  have hu : (5 * D.g).Coprime 24 :=
    (by decide : Nat.Coprime 5 24).mul_left ((D.unit_grade.pow_right 3).coprime_dvd_right
      (by decide : 24 ∣ 6 ^ 3))
  obtain ⟨α, hαb, hα, hag⟩ := Filter.frequently_atTop.mp
    (Nat.frequently_atTop_prime_and_modEq (by decide : 24 ≠ 0) hu) (max 4 (D.M + 1))
  have hαM : ¬α ∣ D.M := fun h ↦ (by omega : D.M < α).not_ge (Nat.le_of_dvd hM h)
  have hα6 : α.Coprime 6 := (hag.of_dvd (by decide : 6 ∣ 24)).gcd_eq.trans
    (hu.coprime_dvd_right (by decide : 6 ∣ 24))
  have hM6 : D.M.Coprime 6 := Nat.coprime_prod_left_iff.mpr fun p hp ↦
    (D.primes p hp).1.coprime_iff_not_dvd.mpr <| by
      intro h
      rcases (D.primes p hp).1.dvd_mul.mp (show p ∣ 2 * 3 from h) with h | h <;>
        have := Nat.le_of_dvd (by decide) h <;> have := (D.primes p hp).2 <;> omega
  let T : HeckeTensor := Finsupp.single (α, α) 1
  have hT : T ≠ 0 := by simp [T]
  have hgT : Graded T α := by
    intro p hp
    obtain rfl : p = (α, α) := (Finsupp.mem_support_single ..).mp hp |>.1
    exact ⟨hα6, hα6, rfl, rfl⟩
  obtain ⟨hW, hgW⟩ := graded_primitive D K hD
  let V (i : Fin 2) := heckeTensorMul (if i.val = 0 then T else heckeTensorMul T T)
    (heckeTensorCoeff D.F D.S)
  let g (i : Fin 2) := D.g * α ^ (i.val + 1)
  have hg (i : Fin 2) : V i ≠ 0 ∧ Graded (V i) (g i) := by
    fin_cases i
    · simpa [V, g, mul_comm α D.g] using graded_mul hT hW hgT hgW
    · obtain ⟨hp, hgp⟩ := graded_mul hT hT hgT hgT
      simpa [V, g, pow_two, mul_comm (α * α) D.g] using graded_mul hp hW hgp hgW
  have hr (i : Fin 2) := heckeShiftMatrix_rank_lower_bound hmod htr hst (V i) (hg i).1
    (g i) (g i) (hg i).2 D.M 1 1 hM hM6 (by simp) (by simp)
  choose c hc n hn using hr
  let k := 16 + n 0 + n 1
  let L := 4 ^ k
  have hL : k ≤ L := (Nat.lt_pow_self (n := k) (by decide : 1 < 4)).le
  have hlarge : 16 ≤ L := (by dsimp [k]; omega : 16 ≤ k).trans hL
  have hfour : IsPowerOfFour L := ⟨k, rfl⟩
  refine ⟨α, L, hα, by omega, hag, hαM, hlarge, hfour, ?_⟩
  dsimp only
  intro i
  have hni : n i ≤ k := by fin_cases i <;> dsimp [k] <;> omega
  have hpos := lt_of_lt_of_le (mul_pos (hc i) (by exact_mod_cast (by omega : 0 < L)))
    (hn i L (hni.trans hL) hfour)
  apply nonzero_rank_entry (V := V i) (h := g i)
  exact_mod_cast hpos

end PartitionParityEtaPowers.Rows
