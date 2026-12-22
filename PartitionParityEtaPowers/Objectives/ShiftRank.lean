/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Reduction.ComparisonGrade
import PartitionParityEtaPowers.Shifts.Rank.BinaryColumns
import PartitionParityEtaPowers.Shifts.Rank.FilteredOddWitness
import PartitionParityEtaPowers.Shifts.Rank.ProgressionCount
import PartitionParityEtaPowers.Shifts.Rank.ShiftEntryWindow

/-!
# Shift Rank

The statement of manuscript result `lem:rank`.
-/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers

open CongruenceSubgroup Shifts

private theorem rank_coprime24 {n : ℕ} (hn : n.Coprime 6) : n.Coprime 24 :=
  ((Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) hn).pow_right 3).mul_right
    (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) hn)

-- Combine the auxiliary primes into one product, all with prescribed residue one.
private theorem rank_column_progression (T : Finset (ℕ × ℕ)) (M s₀ h₂ ℓ : ℕ)
    (hM : 0 < M) (hM6 : M.Coprime 6) (hs₀ : s₀.Coprime M)
    (hℓ : ℓ.Prime) (hℓ6 : 6 < ℓ) (hMℓ : M < ℓ)
    (hT : ∀ ac ∈ T, ac.2.Coprime 6 ∧ ac.2 < ℓ) :
    ∃ P r : ℕ, 0 < P ∧ ∀ s : ℕ, s ≡ r [MOD P] →
      s ≡ 11 * h₂ [MOD 24] ∧ s ≡ s₀ [MOD M] ∧ s ≡ 1 [MOD ℓ] ∧
        ∀ ac ∈ T, ac.2.Coprime s := by
  let S := (T.biUnion fun ac ↦ ac.2.primeFactors).filter fun p ↦ ¬p ∣ M
  have hS {p : ℕ} (hp : p ∈ S) : p.Prime ∧ p.Coprime 6 ∧ p < ℓ ∧ p.Coprime M := by
    obtain ⟨hmem, hnM⟩ := Finset.mem_filter.mp hp
    obtain ⟨ac, hac, hp'⟩ := Finset.mem_biUnion.mp hmem
    have hprime := Nat.prime_of_mem_primeFactors hp'
    exact ⟨hprime, Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp') (hT ac hac).1,
      (Nat.le_of_mem_primeFactors hp').trans_lt (hT ac hac).2,
      hprime.coprime_iff_not_dvd.mpr hnM⟩
  let R := S.prod id
  have hRpos : 0 < R := Finset.prod_pos fun p hp ↦ (hS hp).1.pos
  have hR6 : R.Coprime 6 := Nat.Coprime.prod_left fun _ hp ↦ (hS hp).2.1
  have hRM : R.Coprime M := Nat.Coprime.prod_left fun _ hp ↦ (hS hp).2.2.2
  have hℓM := Nat.coprime_of_lt_prime hM.ne' hMℓ hℓ
  have hℓ24 := rank_coprime24 (Nat.coprime_of_lt_prime (by decide) hℓ6 hℓ)
  have hcop := (rank_coprime24 hM6).symm
  obtain ⟨r₁, hr₁24, hr₁M⟩ := Nat.chineseRemainder hcop (11 * h₂) s₀
  have hcop' : (24 * M).Coprime (R * ℓ) :=
    ((rank_coprime24 hR6).symm.mul_left hRM.symm).mul_right (hℓ24.symm.mul_left hℓM.symm)
  obtain ⟨r, hrLeft, hrRight⟩ := Nat.chineseRemainder hcop' r₁ 1
  refine ⟨(24 * M) * (R * ℓ), r, by positivity, fun s hs ↦ ?_⟩
  have hsLeft := (hs.of_dvd (dvd_mul_right (24 * M) (R * ℓ))).trans hrLeft
  have hsRight := (hs.of_dvd (dvd_mul_left (R * ℓ) (24 * M))).trans hrRight
  have hsM := (hsLeft.of_dvd (dvd_mul_left M 24)).trans hr₁M
  refine ⟨(hsLeft.of_dvd (dvd_mul_right 24 M)).trans hr₁24, hsM,
    hsRight.of_dvd (dvd_mul_left ℓ R), fun ac hac ↦ ?_⟩
  refine Nat.coprime_of_dvd fun p hp hpc hps ↦ ?_
  by_cases hpM : p ∣ M
  · have hp₀ := (hsM.dvd_iff hpM).mp hps
    have hpcop := Nat.Coprime.of_dvd_right hpM hs₀
    exact (hp.coprime_iff_not_dvd.mp hpcop.symm) hp₀
  · have hpos : ac.2 ≠ 0 := by
      intro h
      simpa [h] using (hT ac hac).1
    have hpS : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨ac, hac, Nat.mem_primeFactors.mpr ⟨hp, hpc, hpos⟩⟩, hpM⟩
    have hpR : p ∣ R := Finset.dvd_prod_of_mem id hpS
    exact hp.not_dvd_one ((hsRight.dvd_iff (hpR.trans (dvd_mul_right R ℓ))).mp hps)

private theorem rank_avoid_poles (E : Finset ℕ) {N ℓ : ℕ} (hN : 0 < N) (hℓ : 0 < ℓ)
    (hcop : N.Coprime ℓ) (hcard : E.card < ℓ) (a : ℤ) :
    ∃ b : ℤ, b ≡ a [ZMOD (N : ℤ)] ∧ ∀ c ∈ E, ¬ (-(c : ℤ) ≡ b [ZMOD (ℓ : ℤ)]) := by
  let : NeZero ℓ := ⟨hℓ.ne'⟩
  let : NeZero N := ⟨hN.ne'⟩
  let bad := E.image fun c : ℕ ↦ -(c : ZMod ℓ)
  have hbad : bad.card < Fintype.card (ZMod ℓ) := by
    rw [ZMod.card]
    exact Finset.card_image_le.trans_lt hcard
  obtain ⟨x, hx⟩ : ∃ x : ZMod ℓ, x ∉ bad := by
    by_contra! h
    exact hbad.not_ge (by rw [Finset.eq_univ_of_forall h, Finset.card_univ])
  obtain ⟨b, hbN, hbℓ⟩ := Nat.chineseRemainder hcop (a : ZMod N).val x.val
  have hval : (((a : ZMod N).val : ℕ) : ℤ) ≡ a [ZMOD (N : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp
  refine ⟨b, (Int.natCast_modEq_iff.mpr hbN).trans hval, fun c hc h ↦ ?_⟩
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h.trans (Int.natCast_modEq_iff.mpr hbℓ))
  apply hx
  refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
  simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] using he

private theorem rank_pow_four_grade {L : ℕ} (hL : 16 ≤ L) (hp : IsPowerOfFour L) :
    L ≡ 16 [MOD 24] := by
  obtain ⟨k, rfl⟩ := hp
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hL
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hL hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.add_succ, pow_succ]
    exact (ih.mul_right 4).trans (by decide)

private theorem rank_row_divisor_bound {a D e d L t : ℕ} {θ : ℝ}
    (hD : 0 < D) (ha : a ≤ D) (he : 0 < e) (hne : a ≠ D ∨ e ≠ 1)
    (hθ₁ : ((D : ℝ) - 1) / D ≤ θ) (hθ₂ : 1 / 4 ≤ θ)
    (hd : D * d = L + t) :
    ((a * d / e ^ 2 : ℕ) : ℝ) ≤ θ * ((L : ℝ) + t) := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  have hθ : 0 ≤ θ := by linarith
  have hscale : (a : ℝ) ≤ θ * D * (e : ℝ) ^ 2 := by
    rcases hne with ha' | he'
    · have haR : (a : ℝ) + 1 ≤ D := by exact_mod_cast (show a + 1 ≤ D by omega)
      have hmul := (div_le_iff₀ hDR).mp hθ₁
      have heR' : (1 : ℝ) ≤ e := by exact_mod_cast he
      have hpow : (1 : ℝ) ≤ (e : ℝ) ^ 2 := by nlinarith [sq_nonneg ((e : ℝ) - 1)]
      calc
        (a : ℝ) ≤ θ * D := by linarith
        _ = θ * D * 1 := (mul_one _).symm
        _ ≤ θ * D * (e : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
    · have heR' : (2 : ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e by omega)
      have hpow : (4 : ℝ) ≤ (e : ℝ) ^ 2 := by nlinarith
      have hfour : (D : ℝ) ≤ θ * D * 4 := by nlinarith [mul_nonneg hDR.le (sub_nonneg.mpr hθ₂)]
      calc
        (a : ℝ) ≤ D := by exact_mod_cast ha
        _ ≤ θ * D * 4 := hfour
        _ ≤ θ * D * (e : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hdR : (D : ℝ) * (d : ℝ) = (L : ℝ) + (t : ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ (pow_pos heR 2)
  calc
    ((a * d / e ^ 2 : ℕ) : ℝ) * (e : ℝ) ^ 2 ≤ (a : ℝ) * d := by
      exact_mod_cast Nat.div_mul_le_self (a * d) (e ^ 2)
    _ ≤ θ * D * (e : ℝ) ^ 2 * d := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)
    _ = θ * ((L : ℝ) + t) * (e : ℝ) ^ 2 := by rw [← hdR]; ring

private theorem rank_hecke_entry_top (V : HeckeTensor) {D d s L t k : ℕ} (hD : 0 < D)
    (hL : L = 2 ^ k) (hd : D * d = L + t)
    (hcop : ∀ ac ∈ V.support, ac.2.Coprime s)
    (hvanish : ∀ ac ∈ V.support, ∀ e ∈ (ac.1.gcd d).divisors,
      ac.1 ≠ D ∨ e ≠ 1 → ac.1 * d / e ^ 2 + ac.2 * s < L)
    (hwin : ∀ ac ∈ V.support, ac.2 * s < L ∧ L + t + ac.2 * s < 25 * L) :
    heckeShiftEntry V L d s =
      ∑ c ∈ ((V.support.filter fun ac ↦ ac.1 = D).image Prod.snd),
        faberCoeff (c * s) (t : ℤ) := by
  classical
  have hsum : heckeShiftEntry V L d s =
      ∑ ac ∈ V.support, if ac.1 = D then faberCoeff (ac.2 * s) (t : ℤ) else 0 := by
    unfold heckeShiftEntry Finsupp.sum
    refine Finset.sum_congr rfl fun ac hac ↦ ?_
    have hv : V ac = 1 := Fin.eq_one_of_ne_zero (V ac) (Finsupp.mem_support_iff.mp hac)
    dsimp only
    rw [hv, one_mul, show ac.2.gcd s = 1 from hcop ac hac, Nat.divisors_one]
    simp only [Finset.sum_singleton, one_pow, Nat.div_one]
    by_cases ha : ac.1 = D
    · rw [ite_eq_left ha, Finset.sum_eq_single_of_mem 1]
      · simp only [one_pow, Nat.div_one, ha, hd]
        have h := rank_shift_entry_window.2.1 L (L + t) (ac.2 * s) k hL
          (hwin ac hac).1 (hwin ac hac).2
        simpa only [Nat.cast_add, add_sub_cancel_left] using h
      · rw [Nat.mem_divisors, ha]
        exact ⟨one_dvd _, (Nat.gcd_pos_of_pos_left _ hD).ne'⟩
      · exact fun e he he₁ ↦ rank_shift_entry_window.1 _ _ _ (hvanish ac hac e he (.inr he₁))
    · rw [ite_eq_right ha]
      exact Finset.sum_eq_zero fun e he ↦ rank_shift_entry_window.1 _ _ _
        (hvanish ac hac e he (.inl ha))
  rw [hsum, ← Finset.sum_filter, Finset.sum_image]
  intro ac hac bc hbc h
  exact Prod.ext ((Finset.mem_filter.mp hac).2.trans (Finset.mem_filter.mp hbc).2.symm) h

/-- A nonzero tensor of fixed row and column grades has rank bounded below by a
positive constant times `L` on the prescribed residue classes (`lem:rank`). -/
@[blueprint "thm_rank"]
theorem heckeShiftMatrix_rank_lower_bound
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (V : HeckeTensor) (hV : V ≠ 0) (h₁ h₂ : ℕ)
    (hgrades : ∀ ac ∈ V.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6 ∧
      ac.1 ≡ h₁ [MOD 24] ∧ ac.2 ≡ h₂ [MOD 24])
    (M r₀ s₀ : ℕ) (hM : 0 < M) (hM6 : M.Coprime 6)
    (hr₀ : r₀.Coprime M) (hs₀ : s₀.Coprime M) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsPowerOfFour L →
      c * (L : ℝ) ≤ ((heckeShiftMatrix V L h₁ h₂ M r₀ s₀).rank : ℝ) := by
  classical
  have hT := Finsupp.support_nonempty_iff.mpr hV
  let D := (V.support.image Prod.fst).max' (hT.image _)
  let C := (V.support.image Prod.snd).max' (hT.image _)
  let E := (V.support.filter fun ac ↦ ac.1 = D).image Prod.snd
  have hDmax {ac : ℕ × ℕ} (hac : ac ∈ V.support) : ac.1 ≤ D :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hac)
  have hCmax {ac : ℕ × ℕ} (hac : ac ∈ V.support) : ac.2 ≤ C :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hac)
  have hDans : D ∈ V.support.image Prod.fst := Finset.max'_mem _ _
  obtain ⟨ac₀, hac₀, hDa⟩ := Finset.mem_image.mp hDans
  have hD6 : D.Coprime 6 := hDa ▸ (hgrades ac₀ hac₀).1
  have hDgrade : D ≡ h₁ [MOD 24] := hDa ▸ (hgrades ac₀ hac₀).2.2.1
  have hD : 0 < D := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hD6
  have hcpos {ac : ℕ × ℕ} (hac : ac ∈ V.support) : 0 < ac.2 :=
    Nat.pos_of_ne_zero fun h ↦ by simpa [h] using (hgrades ac hac).2.1
  have hC : 0 < C := (hcpos hac₀).trans_le (hCmax hac₀)
  have hE : E.Nonempty := ⟨ac₀.2, Finset.mem_image.mpr
    ⟨ac₀, Finset.mem_filter.mpr ⟨hac₀, hDa⟩, rfl⟩⟩
  have hEmem {c : ℕ} (hc : c ∈ E) : (D, c) ∈ V.support := by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hab, ha⟩ := Finset.mem_filter.mp hab
    exact ha ▸ hab
  obtain ⟨ℓ, hℓlarge, hℓ⟩ := Nat.exists_infinite_primes (6 * M + D + C + E.card + 1)
  have hℓ6 : 6 < ℓ := by omega
  have hMℓ : M < ℓ := by omega
  have hDℓ : D < ℓ := by omega
  have hCℓ : C < ℓ := by omega
  have hEℓ : E.card < ℓ := by omega
  have hDMℓ : (D * M).Coprime ℓ :=
    (Nat.coprime_of_lt_prime hD.ne' hDℓ hℓ).symm.mul_left
      (Nat.coprime_of_lt_prime hM.ne' hMℓ hℓ).symm
  let m := D * M * ℓ
  have hm : 0 < m := by have := hℓ.pos; positivity
  have hm6 : m.Coprime 6 := (hD6.mul_left hM6).mul_left
    (Nat.coprime_of_lt_prime (by decide) hℓ6 hℓ)
  let I := (Gamma1 (9 * m ^ 2)).index
  let : NeZero (9 * m ^ 2) := ⟨(by positivity : 0 < 9 * m ^ 2).ne'⟩
  have hI : 0 < (I : ℝ) := by
    exact_mod_cast (Subgroup.index_pos : 0 < (Gamma1 (9 * m ^ 2)).index)
  let B₁ : ℝ := 2 * (C : ℝ)
  let B₀ : ℝ := B₁ * (m : ℝ) ^ 2 * (1 + (I : ℝ))
  let θ : ℝ := max (((D : ℝ) - 1) / (D : ℝ)) (1 / 4)
  have hθ₁ : ((D : ℝ) - 1) / D ≤ θ := le_max_left _ _
  have hθ₂ : 1 / 4 ≤ θ := le_max_right _ _
  have hθ₀ : 0 ≤ θ := by linarith
  have hθ : θ < 1 := by
    refine max_lt ?_ (by norm_num)
    exact (div_lt_one (by exact_mod_cast hD)).mpr (sub_lt_self _ zero_lt_one)
  have hB₁ : 0 < B₁ := by dsimp [B₁]; positivity
  have hB₀ : 0 < B₀ := mul_pos (mul_pos hB₁ (by positivity)) (add_pos zero_lt_one hI)
  let ε := min 1 ((1 - θ) / (2 * (B₀ + B₁)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hθ) (by positivity))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hε₂ : (B₀ + B₁) * ε ≤ (1 - θ) / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (B₀ + B₁))).mp (min_le_right 1 _ :
      ε ≤ (1 - θ) / (2 * (B₀ + B₁)))
    nlinarith only [h]
  obtain ⟨P, r, hP, hProg⟩ := rank_column_progression V.support M s₀ h₂ ℓ hM hM6 hs₀
    hℓ hℓ6 hMℓ (fun ac hac ↦ ⟨(hgrades ac hac).2.1, (hCmax hac).trans_lt hCℓ⟩)
  have hPR : 0 < (P : ℝ) := by exact_mod_cast hP
  let L₀ := max 16 (Nat.ceil (2 * (P : ℝ) / ε))
  refine ⟨ε / (2 * (P : ℝ)), by positivity, L₀, fun L hL hp ↦ ?_⟩
  have hL₁₆ : 16 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hLpow : ∃ k : ℕ, L = 2 ^ k := by
    obtain ⟨k, rfl⟩ := hp
    exact ⟨2 * k, by rw [pow_mul]; rfl⟩
  let x := ε * (L : ℝ)
  have hx : 0 < x := mul_pos hε hLpos
  have hxL : x ≤ L := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hε₁ hLpos.le
  have hxP : 2 * (P : ℝ) ≤ x := by
    have hceil : Nat.ceil (2 * (P : ℝ) / ε) ≤ L := (le_max_right _ _).trans hL
    have h := (div_le_iff₀ hε).mp (Nat.ceil_le.mp hceil)
    simpa only [x, mul_comm] using h
  have hcut : (B₀ + B₁) * x ≤ (1 - θ) / 2 * (L : ℝ) := by
    simpa only [x, mul_assoc] using mul_le_mul_of_nonneg_right hε₂ hLpos.le
  let S₀ := (Finset.Icc (Nat.ceil x) (Nat.floor (2 * x))).filter fun s ↦ s ≡ r [MOD P]
  have hSbounds {s : ℕ} (hs : s ∈ S₀) : x ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * x := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
    exact ⟨Nat.ceil_le.mp hlo, (Nat.le_floor_iff (by positivity)).mp hhi⟩
  have hSpos {s : ℕ} (hs : s ∈ S₀) : 0 < s := by exact_mod_cast hx.trans_le (hSbounds hs).1
  have hSprog {s : ℕ} (hs : s ∈ S₀) := hProg s (Finset.mem_filter.mp hs).2
  have hcsBound {c s : ℕ} (hc : c ≤ C) (hs : s ∈ S₀) : (c : ℝ) * (s : ℝ) ≤ B₁ * x := by
    calc
      (c : ℝ) * (s : ℝ) ≤ (C : ℝ) * (2 * x) :=
        mul_le_mul (by exact_mod_cast hc) (hSbounds hs).2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = B₁ * x := by dsimp [B₁]; ring
  have hScols {s : ℕ} (hs : s ∈ S₀) : s ∈ shiftIndices L (11 * h₂) M s₀ := by
    have hhi : s ≤ 2 * L := by
      have h := (hSbounds hs).2.trans (mul_le_mul_of_nonneg_left hxL (by norm_num))
      exact_mod_cast h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hSpos hs, hhi⟩, (hSprog hs).1,
      (hSprog hs).2.1⟩
  let κ := ↥(shiftIndices L (11 * h₂) M s₀)
  let j : S₀ ↪ κ := ⟨fun s ↦ ⟨s.1, hScols s.2⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun s : κ ↦ (s : ℕ)) h)⟩
  let S := S₀.attach.map j
  have hCount : ε / (2 * (P : ℝ)) * (L : ℝ) ≤ (S.card : ℝ) := by
    have hcount := rank_progression_count x (2 * x) hx.le (by linarith) r P hP
    have htwo : 2 ≤ x / (P : ℝ) := (le_div_iff₀ hPR).mpr hxP
    dsimp only [S]
    rw [Finset.card_map, Finset.card_attach]
    calc
      ε / (2 * (P : ℝ)) * (L : ℝ) = x / (P : ℝ) / 2 := by dsimp [x]; ring
      _ ≤ (2 * x - x) / (P : ℝ) - 1 := by rw [show 2 * x - x = x by ring]; linarith
      _ ≤ (S₀.card : ℝ) := hcount
  -- Each nonempty subset of the progression admits a row detecting its column sum.
  have hDetect (J : Finset ℕ) (hJ : J ⊆ S₀) (hJne : J.Nonempty) :
      ∃ d ∈ shiftIndices L (5 * h₁) M r₀, d.Coprime M ∧ ∑ s ∈ J, heckeShiftEntry V L d s = 1 := by
    let A := (J ×ˢ E).image fun p : ℕ × ℕ ↦ p.2 * p.1
    have hA : A.Nonempty := (hJne.product hE).image _
    have hmulInj : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 * p.1) (↑(J ×ˢ E) : Set (ℕ × ℕ)) := by
      intro p hp q hq hpq
      dsimp only at hpq
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
      have hcdiv : p.2 ∣ q.2 := ((hSprog (hJ hq₁)).2.2.2 _ (hEmem hp₂)).dvd_mul_right.mp
        (hpq ▸ dvd_mul_right p.2 p.1)
      have hcdiv' : q.2 ∣ p.2 := ((hSprog (hJ hp₁)).2.2.2 _ (hEmem hq₂)).dvd_mul_right.mp
        (hpq.symm ▸ dvd_mul_right q.2 q.1)
      have hc := Nat.dvd_antisymm hcdiv hcdiv'
      exact Prod.ext (mul_left_cancel₀ (hcpos (hEmem hp₂)).ne' (by rwa [← hc] at hpq)) hc
    have hApos (n : ℕ) (hn : n ∈ A) : 0 < n := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hs, hc⟩ := Finset.mem_product.mp hp
      exact Nat.mul_pos (hcpos (ac := (D, p.2)) (hEmem hc)) (hSpos (hJ hs))
    have hAmax : (A.max' hA : ℝ) ≤ B₁ * x := by
      obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp (Finset.max'_mem A hA)
      obtain ⟨hs, hc⟩ := Finset.mem_product.mp hp
      rw [← hp', Nat.cast_mul]
      exact hcsBound (hCmax (ac := (D, p.2)) (hEmem hc)) (hJ hs)
    obtain ⟨b, hbDM, hbℓ⟩ := rank_avoid_poles E (mul_pos hD hM) hℓ.pos hDMℓ hEℓ
      ((D : ℤ) * r₀ - L)
    have hPole (n : ℕ) (hn : n ∈ A) : ¬ (-(n : ℤ) ≡ b [ZMOD (m : ℤ)]) := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hs, hc⟩ := Finset.mem_product.mp hp
      intro h
      have h' : -((p.2 : ℤ) * (p.1 : ℤ)) ≡ b [ZMOD (ℓ : ℤ)] := by
        exact Int.ModEq.of_mul_left (↑(D * M) : ℤ) (by simpa only [m, Nat.cast_mul] using h)
      have hsℓ : (p.1 : ℤ) ≡ 1 [ZMOD (ℓ : ℤ)] := Int.natCast_modEq_iff.mpr (hSprog (hJ hs)).2.2.1
      have hcℓ := (hsℓ.mul_left (p.2 : ℤ)).neg
      rw [mul_one] at hcℓ
      exact hbℓ p.2 hc (hcℓ.symm.trans h')
    obtain ⟨t, ht, htmod, htSturm, htOdd⟩ := rank_filtered_odd_witness hLevelNineModularity
      hGammaOneIntegralTransport hGammaOneSturmModTwo m hm hm6 b A hA hApos hPole
    have htR : (t : ℝ) ≤ B₀ * x := by
      have ht₀ : t ≤ m ^ 2 * A.max' hA * I := (Nat.le_add_right ..).trans htSturm
      calc
        (t : ℝ) ≤ (m : ℝ) ^ 2 * (A.max' hA : ℝ) * (I : ℝ) := by exact_mod_cast ht₀
        _ ≤ (m : ℝ) ^ 2 * (B₁ * x) * (I : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAmax (by positivity))
            (Nat.cast_nonneg _)
        _ ≤ (m : ℝ) ^ 2 * (B₁ * x) * (1 + (I : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
        _ = B₀ * x := by dsimp [B₀]; ring
    have htTotal : (t : ℝ) + B₁ * x ≤ (1 - θ) / 2 * (L : ℝ) := by linarith only [htR, hcut]
    have htSmall : (t : ℝ) + B₁ * x ≤ (L : ℝ) / 2 := by
      nlinarith only [htTotal, mul_nonneg hθ₀ hLpos.le]
    have hvSmall : θ * ((L : ℝ) + t) + B₁ * x < L := by
      have hθt : θ * (t : ℝ) ≤ t := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ.le (Nat.cast_nonneg t)
      nlinarith only [htTotal, hθt, mul_pos (sub_pos.mpr hθ) hLpos]
    have htDM : (t : ℤ) ≡ (D : ℤ) * r₀ - L [ZMOD (↑(D * M) : ℤ)] :=
      (Int.ModEq.of_mul_right (ℓ : ℤ) (by simpa only [m, Nat.cast_mul] using htmod)).trans hbDM
    have hLt : L + t ≡ D * r₀ [MOD D * M] := by
      apply Int.natCast_modEq_iff.mp
      rw [Nat.cast_add, Nat.cast_mul D r₀, show (D : ℤ) * r₀ = (L : ℤ) + ((D : ℤ) * r₀ - L) by ring]
      exact (Int.ModEq.refl (L : ℤ)).add htDM
    have hdiv : D ∣ L + t := (hLt.dvd_iff (dvd_mul_right D M)).mpr (dvd_mul_right D r₀)
    let d := (L + t) / D
    have hd : D * d = L + t := Nat.mul_div_cancel' hdiv
    have hdM : d ≡ r₀ [MOD M] := Nat.ModEq.mul_left_cancel' hD.ne' (hd ▸ hLt)
    have htgrade : (t : ℤ) ≡ -11 [ZMOD 24] := by
      obtain ⟨n, hn, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show (∑ n ∈ A, faberCoeff n (t : ℤ)) ≠ 0 by rw [htOdd]; exact one_ne_zero)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hs, hc⟩ := Finset.mem_product.mp hp
      have hc₂ := (hgrades (D, p.2) (hEmem hc)).2.2.2
      have hcs : p.2 * p.1 ≡ 11 [MOD 24] := calc
        p.2 * p.1 ≡ p.2 * (11 * h₂) [MOD 24] := (hSprog (hJ hs)).1.mul_left _
        _ = 11 * (p.2 * h₂) := by ring
        _ ≡ 11 * (p.2 * p.2) [MOD 24] := (hc₂.symm.mul_left _).mul_left _
        _ ≡ 11 * 1 [MOD 24] := (Reduction.mul_self_modEq_one
          (hgrades (D, p.2) (hEmem hc)).2.1).mul_left _
        _ = 11 := mul_one _
      exact (rank_shift_entry_window.2.2 _ _ hnz).trans (Int.natCast_modEq_iff.mpr hcs).neg
    have hDd5 : D * d ≡ 5 [MOD 24] := by
      rw [hd]
      apply Int.natCast_modEq_iff.mp
      rw [Nat.cast_add, show ((5 : ℕ) : ℤ) = 16 + -11 by decide]
      exact (Int.natCast_modEq_iff.mpr (rank_pow_four_grade hL₁₆ hp)).add htgrade
    have hdGrade : d ≡ 5 * h₁ [MOD 24] := calc
      d = 1 * d := (one_mul _).symm
      _ ≡ (D * D) * d [MOD 24] := (Reduction.mul_self_modEq_one hD6).symm.mul_right _
      _ = D * (D * d) := mul_assoc _ _ _
      _ ≡ D * 5 [MOD 24] := hDd5.mul_left _
      _ = 5 * D := mul_comm _ _
      _ ≡ 5 * h₁ [MOD 24] := hDgrade.mul_left _
    have hdpos : 0 < d := by
      refine Nat.pos_of_ne_zero fun hd₀ ↦ ?_
      rw [hd₀, mul_zero] at hd
      omega
    have hdLe : d ≤ 2 * L := by
      have h : (L : ℝ) + (t : ℝ) ≤ 2 * (L : ℝ) := by
        nlinarith only [htSmall, hLpos, show 0 ≤ B₁ * x by positivity]
      exact (Nat.div_le_self _ _).trans (by exact_mod_cast h)
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdLe⟩, hdGrade, hdM⟩,
      hdM.gcd_eq.trans hr₀, ?_⟩
    have hEntry (s : ℕ) (hs : s ∈ J) : heckeShiftEntry V L d s =
        ∑ c ∈ E, faberCoeff (c * s) (t : ℤ) := by
      obtain ⟨k, hk⟩ := hLpow
      refine rank_hecke_entry_top V hD hk hd (hSprog (hJ hs)).2.2.2 ?_ ?_
      · intro ac hac e he hne
        have hsmall := rank_row_divisor_bound hD (hDmax hac) (Nat.pos_of_mem_divisors he)
          hne hθ₁ hθ₂ hd
        have hreal : (↑(ac.1 * d / e ^ 2) : ℝ) + (ac.2 : ℝ) * s < L :=
          (add_le_add hsmall (hcsBound (hCmax hac) (hJ hs))).trans_lt hvSmall
        exact_mod_cast hreal
      · intro ac hac
        have hcsb := hcsBound (hCmax hac) (hJ hs)
        constructor
        · exact_mod_cast (show (ac.2 : ℝ) * s < (L : ℝ) by linarith [hcsb, htSmall, hLpos])
        · exact_mod_cast (show (L : ℝ) + t + (ac.2 : ℝ) * s < 25 * (L : ℝ) by linarith)
    rw [show (∑ s ∈ J, heckeShiftEntry V L d s) = ∑ s ∈ J, ∑ c ∈ E, faberCoeff (c * s) (t : ℤ)
      from Finset.sum_congr rfl hEntry]
    rwa [Finset.sum_image hmulInj, Finset.sum_product] at htOdd
  have hRank : S.card ≤ (heckeShiftMatrix V L h₁ h₂ M r₀ s₀).rank := by
    apply rank_binary_columns _ S
    intro I hIS hI hzero
    let emb : κ ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    let J := I.map emb
    have hJ : J ⊆ S₀ := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨s', _, rfl⟩ := Finset.mem_map.mp (hIS hc)
      exact s'.2
    obtain ⟨d, hd, _, hOne⟩ := hDetect J hJ (hI.map (f := emb))
    have hZero := congrFun hzero ⟨d, hd⟩
    change (∑ s ∈ I, fun row : ↥(shiftIndices L (5 * h₁) M r₀) ↦
      heckeShiftEntry V L row.val s.val) ⟨d, hd⟩ = 0 at hZero
    rw [Finset.sum_apply] at hZero
    dsimp only [J] at hOne
    rw [Finset.sum_map] at hOne
    exact one_ne_zero (hOne.symm.trans hZero)
  exact hCount.trans (by exact_mod_cast hRank)

end PartitionParityEtaPowers
