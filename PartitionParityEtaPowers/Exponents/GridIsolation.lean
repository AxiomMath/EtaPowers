/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
public import PartitionParityEtaPowers.Exponents.RowEntries
public import PartitionParityEtaPowers.Exponents.SurvivorParameters
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import PartitionParityEtaPowers.Exponents.CompetingShifts

/-!
# Deleting competing inputs

The ordinary odd grid isolates each nonzero input among finitely many competitors. Signed
competitor indices allow inclusion of the polar index in the same deletion count.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Finset

/-- A parameter for the input `t` which is not also a parameter for any distinct
input in `T`. A negative index in `T` may represent the pole (`lem:grid`). -/
noncomputable def isolatedCandidates (C : Finset ℕ) (B : ℕ) (t : ℤ) (T : Finset ℤ) : Finset ℕ := by
  classical
  exact C.filter fun u ↦ ∀ t' ∈ T, t' ≠ t →
    ∀ v : ℕ, (B : ℤ) * t + (u : ℤ) ^ 2 ≠ B * t' + (v : ℤ) ^ 2

/-- Union bound for deleting all collisions, including those with a signed pole (`lem:grid`). -/
theorem lost_candidates_le (C : Finset ℕ) (hC : ∀ u ∈ C, 0 < u) (B : ℕ) (hB : 0 < B)
    (t : ℤ) (T : Finset ℤ) (M : ℕ)
    (hM : ∀ t' ∈ T, t' ≠ t → (B * (t' - t).natAbs).divisors.card ≤ M) :
    C.card ≤ (isolatedCandidates C B t T).card + T.card * M := by
  classical
  let S (r : ℤ) : Set ℕ := {u | 0 < u ∧ ∃ v : ℕ,
    (B : ℤ) * t + (u : ℤ) ^ 2 = B * r + (v : ℤ) ^ 2}
  let bad (r : ℤ) := C.filter fun u ↦ u ∈ S r
  have hsfinite (r : ℤ) (hr : r ≠ t) : (S r).Finite := by
    apply (Set.finite_Iic (B * (r - t).natAbs)).subset
    rintro u ⟨hu, v, hv⟩
    have he : ((u : ℤ) - v) * (u + (v : ℤ)) = (B : ℤ) * (r - t) := by linear_combination hv
    have habs : ((u : ℤ) - v).natAbs * (u + v) = B * (r - t).natAbs := by
      have hs : (u : ℤ) + v = ((u + v : ℕ) : ℤ) := (Int.natCast_add _ _).symm
      simpa only [hs, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he
    have hn : B * (r - t).natAbs ≠ 0 :=
      mul_ne_zero hB.ne' (Int.natAbs_sub_ne_zero_iff.mpr hr)
    have ha : 0 < ((u : ℤ) - v).natAbs := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh, zero_mul] at habs
      exact hn habs.symm
    calc
      u ≤ u + v := Nat.le_add_right _ _
      _ ≤ ((u : ℤ) - v).natAbs * (u + v) := Nat.le_mul_of_pos_left _ ha
      _ = _ := habs
  have hbad (r : ℤ) (hr : r ∈ T.erase t) : (bad r).card ≤ M := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hr
    calc
      (bad r).card ≤ (S r).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun u hu ↦ (mem_filter.mp hu).2) (hsfinite r hne)
      _ ≤ _ := (competingShifts B hB t r hne.symm).trans (hM r hmem hne)
  have hcov : C ⊆ isolatedCandidates C B t T ∪ (T.erase t).biUnion bad := by
    intro u hu
    by_cases hiso : ∀ r ∈ T, r ≠ t → ∀ v : ℕ, (B : ℤ) * t + (u : ℤ) ^ 2 ≠ B * r + (v : ℤ) ^ 2
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hu, hiso⟩))
    · push Not at hiso
      obtain ⟨r, hr, hne, v, hv⟩ := hiso
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨r, mem_erase.mpr ⟨hne, hr⟩,
        mem_filter.mpr ⟨hu, hC _ hu, v, hv⟩⟩))
  calc
    C.card ≤ _ := card_le_card hcov
    _ ≤ _ := card_union_le _ _
    _ ≤ (isolatedCandidates C B t T).card + ∑ r ∈ T.erase t, (bad r).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ (isolatedCandidates C B t T).card + ∑ _ ∈ T.erase t, M :=
      Nat.add_le_add_left (sum_le_sum hbad) _
    _ ≤ _ := by
      simpa using Nat.mul_le_mul_right M (show (T.erase t).card ≤ T.card from card_erase_le)

/-- Positive entries equal to one in the allowed grade of an ordinary row (`lem:grid`). -/
noncomputable def oddInputs (ℓ : ℕ) (U : ℝ) : Finset ℕ :=
  (meanSieveInputs (4 * U)).filter fun t ↦ faberCoeff ℓ t = 1

theorem mem_oddInputs (ℓ t : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    t ∈ oddInputs ℓ U ↔ 0 < t ∧ (t : ℝ) ≤ U ∧ t ≡ 19 [MOD 24] ∧ faberCoeff ℓ t = 1 := by
  simp only [oddInputs, meanSieveInputs, mem_filter, mem_Icc,
    mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Nat.le_floor_iff hU]
  tauto

theorem card_oddInputs (ℓ : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    (oddInputs ℓ U).card = ordinaryRowEntries ℓ 1 U := by
  unfold ordinaryRowEntries countUpTo
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext t
  change (t ∈ oddInputs ℓ U) ↔ _
  rw [mem_oddInputs ℓ t hU]
  simp only [Set.mem_ofPred_eq]
  tauto

/-- An input competes with all positive nonzero entries, and also with the polar index.
Used in `eq:grid-odd`. -/
noncomputable def rowCompetitors (ℓ : ℕ) (U : ℝ) : Finset ℤ :=
  insert (-(ℓ : ℤ)) ((oddInputs ℓ U).image Nat.cast)

/-- Local outcome of deleting competitors for one input. The surviving parameter gives a
single contribution on the first list, no pole, and a rough, coprime column (`lem:grid`). -/
theorem isolatedInput_spec {Z θ U : ℝ} {B ℓ t u : ℕ} (hU : 0 < U) (hB : 0 < B)
    (hℓ : 0 < ℓ) (ht : t ∈ oddInputs ℓ (U / 4))
    (hsupport : ∀ r : ℕ, 0 < r → ¬r ≡ 19 [MOD 24] → faberCoeff ℓ r = 0)
    (hu : u ∈ isolatedCandidates (survivorParameters Z θ U B ℓ t) B t (rowCompetitors ℓ U)) :
    let d := B * t + u ^ 2
    (d : ℝ) < B * U / 2 ∧ MeanSieveColumn Z θ B ℓ d ∧ shiftPolar 1 d (B * ℓ) = 0 ∧
      u ∈ dilatedShiftRoots B d 1 ∧
      ∀ v ∈ dilatedShiftRoots B d 1, v ≠ u → faberCoeff ℓ (((d - v ^ 2) / B : ℕ) : ℤ) = 0 := by
  classical
  let d := B * t + u ^ 2
  let W := Real.sqrt (B * U)
  have ht' := (mem_oddInputs ℓ t (by positivity : 0 ≤ U / 4)).mp ht
  obtain ⟨hu', hiso⟩ := mem_filter.mp hu
  obtain ⟨hu₀, hcol⟩ := mem_filter.mp hu'
  obtain ⟨huI, hu6, -, huW⟩ := mem_filter.mp hu₀
  have hu1 : 1 ≤ u := (mem_Icc.mp huI).1
  have hC : u.Coprime 6 := hu6.gcd_eq.trans (by decide)
  have huW' : (u : ℝ) < W / 2 := huW
  have hW := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg B) hU.le)
  have hsq' : (u : ℝ) ^ 2 < B * U / 4 := by
    have hWpos : 0 < W := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hB) hU)
    have h := sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) u] : -(W / 2) < (u : ℝ)) huW'
    dsimp only [W] at h
    nlinarith
  have hsize : (d : ℝ) < B * U / 2 := by
    have hb := mul_le_mul_of_nonneg_left ht'.2.1 (Nat.cast_nonneg B)
    dsimp only [d]; push_cast; nlinarith
  have hlt : u ^ 2 < d := Nat.lt_add_of_pos_left (Nat.mul_pos hB ht'.1)
  have hur : u ∈ dilatedShiftRoots B d 1 := by
    simp only [dilatedShiftRoots, squareShiftRoots, Nat.div_one, mul_one, one_mul, mem_filter,
      mem_Icc, Nat.le_sqrt']
    exact ⟨⟨⟨hu1, hlt.le⟩, hC, hlt⟩, by simp [d]⟩
  have hpol : shiftPolar 1 d (B * ℓ) = 0 := by
    dsimp only [shiftPolar]
    split_ifs with h
    · let v := ((d + B * ℓ) / 1).sqrt
      exfalso
      apply hiso (-(ℓ : ℤ)) (mem_insert_self _ _) (by omega) v
      have hv : d + B * ℓ = v ^ 2 := by simpa only [one_mul] using h.2.2
      have hh : (↑d : ℤ) + (B : ℤ) * ℓ = (v : ℤ) ^ 2 := by exact_mod_cast hv
      dsimp [d] at hh
      linarith
    · rfl
  refine ⟨hsize, hcol, hpol, hur, ?_⟩
  intro v hv hvu
  obtain ⟨hvr, hdiv⟩ := mem_filter.mp hv
  have hvlt : v ^ 2 < d := by
    simpa only [one_mul] using (mem_filter.mp hvr).2.2
  let r := (d - v ^ 2) / B
  have hr : B * r = d - v ^ 2 := by rw [mul_comm]; exact Nat.div_mul_cancel hdiv
  have hd' : B * r + v ^ 2 = d := by omega
  have hr0 : 0 < r := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hr
    omega
  have hrU : (r : ℝ) ≤ U := by
    have hb : (B : ℝ) * r ≤ d := by exact_mod_cast (show B * r ≤ d by omega)
    have := (le_of_lt hsize).trans (show (B : ℝ) * U / 2 ≤ B * U by
      linarith [mul_nonneg (Nat.cast_nonneg B) hU.le])
    exact le_of_mul_le_mul_left (hb.trans this) (Nat.cast_pos.mpr hB)
  change faberCoeff ℓ (r : ℤ) = 0
  by_contra hne
  have hgrade : r ≡ 19 [MOD 24] := by_contra fun hg ↦ hne (hsupport _ hr0 hg)
  have hone : faberCoeff ℓ (r : ℤ) = 1 := by
    have hcases (j : ZMod 2) : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (hcases _).resolve_left hne
  have hmem := (mem_oddInputs ℓ r hU.le).mpr ⟨hr0, hrU, hgrade, hone⟩
  have hrt : r ≠ t := by
    intro heq
    rw [heq] at hd'
    have hs : v ^ 2 = u ^ 2 := Nat.add_left_cancel hd'
    exact hvu (by nlinarith)
  apply hiso r (mem_insert_of_mem (mem_image.mpr ⟨r, hmem, rfl⟩)) (by exact_mod_cast hrt) v
  exact_mod_cast hd'.symm

end PartitionParityEtaPowers.Exponents
