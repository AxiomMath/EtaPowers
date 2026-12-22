/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Choose
public import PartitionParityEtaPowers.Inputs.Modular
import PartitionParityEtaPowers.Shifts.Rank.LaurentCalculus
public import PartitionParityEtaPowers.Shifts.Rank.LaurentExpansion
public import PartitionParityEtaPowers.Shifts.Rank.ResidueProjection
import PartitionParityEtaPowers.Shifts.Rank.TranslateZero

/-! # The unique leading pole term at zero -/

public section

open scoped BigOperators UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open CongruenceSubgroup

/-- At the cusp zero the residue projection has a unique leading contribution,
from the untranslated summand. Its pole order in the width-`N m²` parameter is
`n m²` and its coefficient is the original leading coefficient divided by `m`.
Used in `eq:rankwitness`. -/
@[blueprint "lem_rank_unique_pole_zero"]
theorem rank_unique_pole_zero (N m : ℕ) (hN : 0 < N) (hm : 0 < m) (hNm : N.Coprime m)
    (b : ℤ) (f : ℍ → ℂ) (hf : Inputs.IsWeightZeroInvariant (Gamma0 N) f)
    (hFricke : Inputs.frickePullback N f = f) (A : ℤ → ℂ) (hA : HasNearLaurentExpansion 1 f A)
    (n : ℕ) (hn : 0 < n) (hLead : A (-(n : ℤ)) ≠ 0) (hBelow : ∀ t < -(n : ℤ), A t = 0) :
    ∃ B : ℤ → ℂ,
      HasNearLaurentExpansion ((N : ℝ) * (m : ℝ) ^ 2)
        (fun z ↦ rankResidueProjection m b f (UpperHalfPlane.ofComplex (-1 / (z : ℂ)))) B ∧
      B (-(n : ℤ) * (m : ℤ) ^ 2) = A (-(n : ℤ)) / (m : ℂ) ∧
      ∀ t < -(n : ℤ) * (m : ℤ) ^ 2, B t = 0 := by
  classical
  let u : ℤ := -(n : ℤ)
  let T : ℤ := u * (m : ℤ) ^ 2
  let W : ℝ := (N : ℝ) * (m : ℝ) ^ 2
  have hu : u < 0 := by dsimp [u]; exact neg_neg_of_pos (by exact_mod_cast hn)
  have hW : 0 < W := by dsimp [W]; positivity
  let g (j : ℕ) (z : ℍ) := f (UpperHalfPlane.ofComplex ((j : ℂ) / (m : ℂ) - 1 / (z : ℂ)))
  have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
      ∃ C : ℤ → ℂ, HasNearLaurentExpansion W (g j) C ∧
        (∀ t < T, C t = 0) ∧ C T = if j = 0 then A u else 0 := by
    have hjm : j < m := Finset.mem_range.mp hj
    -- Use the reduced fraction `a/v` for the translation `j/m`.
    let r : ℚ := (j : ℚ) / (m : ℚ)
    let v := r.den
    have hv : 0 < v := r.pos
    have hvm : v ∣ m := by
      have hdvd := Rat.den_dvd (j : ℤ) (m : ℤ)
      rw [← Rat.intCast_div_eq_divInt] at hdvd
      have h : (v : ℤ) ∣ (m : ℤ) := by simpa [v, r] using hdvd
      exact_mod_cast h
    obtain ⟨k, hmk⟩ := hvm
    have hk : 0 < k := by
      by_contra! hk
      simp [Nat.eq_zero_of_le_zero hk] at hmk
      omega
    have hkm : k ≤ m := calc
      k = 1 * k := (one_mul k).symm
      _ ≤ v * k := Nat.mul_le_mul_right k hv
      _ = m := hmk.symm
    have hred : r.num.gcd (v : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp r.isCoprime_num_den
    have hfrac : ((j : ℤ) : ℚ) / (m : ℚ) = (r.num : ℚ) / ((v : ℤ) : ℚ) := by
      simpa [r, v] using r.num_div_den.symm
    obtain ⟨b', htranslate⟩ := rank_translate_zero N m hN hm hNm f hf hFricke
      (j : ℤ) r.num (v : ℤ) (by positivity) (by exact_mod_cast hjm)
      (by exact_mod_cast hv) hred hfrac
    let α : ℝ := 1 / ((N : ℝ) * (v : ℝ) ^ 2)
    let β : ℝ := (b' : ℝ) / (v : ℝ)
    let d : ℕ := k ^ 2
    have hα : 0 < α := by dsimp [α]; positivity
    have hd : 0 < d := pow_pos hk _
    have hscale : α * W = (d : ℝ) * 1 := by
      have hcast : (m : ℝ) = (v : ℝ) * (k : ℝ) := by exact_mod_cast hmk
      dsimp only [α, W, d]
      rw [hcast]
      push_cast
      field_simp
    obtain ⟨C, hC, hcoeff, hzero⟩ := (rank_laurent_calculus.{0} 1 one_pos).2.2.2.2
      f A hA α β W d hα hW hd hscale
    have hg : g j = fun z : ℍ ↦ f (UpperHalfPlane.ofComplex ((α : ℂ) * (z : ℂ) + (β : ℂ))) := by
      funext z
      have heq : (α : ℂ) * (z : ℂ) + (β : ℂ) =
          ((z : ℂ) + (N : ℂ) * (b' : ℂ) * (v : ℂ)) / ((N : ℂ) * (v : ℂ) ^ 2) := by
        have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        have hv₀ : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
        dsimp only [α, β]
        push_cast
        field_simp
      exact (htranslate z).trans (congrArg (fun x ↦ f (UpperHalfPlane.ofComplex x)) heq.symm)
    rw [← hg] at hC
    have hbelow (t : ℤ) (ht : t < (d : ℤ) * u) : C t = 0 := by
      by_cases hdt : (d : ℤ) ∣ t
      · obtain ⟨s, rfl⟩ := hdt
        have hs : s < u := lt_of_mul_lt_mul_left ht (by positivity)
        rw [hcoeff, hBelow s hs, zero_mul]
      · exact hzero t hdt
    have hdle : (d : ℤ) ≤ (m : ℤ) ^ 2 := by
      have hkmℤ : (k : ℤ) ≤ (m : ℤ) := by exact_mod_cast hkm
      dsimp only [d]
      push_cast
      gcongr
    have hTle : T ≤ (d : ℤ) * u := by
      dsimp only [T]
      rw [mul_comm (d : ℤ)]
      exact mul_le_mul_of_nonpos_left hdle hu.le
    refine ⟨C, hC, fun t ht ↦ hbelow t (ht.trans_le hTle), ?_⟩
    by_cases hj₀ : j = 0
    · have hv₁ : v = 1 := by simp [v, r, hj₀]
      have hkEq : k = m := by simpa only [hv₁, one_mul] using hmk.symm
      have hindex : T = (d : ℤ) * u := by simp [T, d, hkEq, mul_comm]
      have hphase : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (u : ℂ) / 1) = 1 := by
        have hβ : β = (b' : ℝ) := by simp [β, hv₁]
        rw [hβ, Complex.ofReal_intCast, div_one, ← Complex.exp_int_mul_two_pi_mul_I (b' * u)]
        congr 1
        push_cast
        ring
      rw [ite_eq_left hj₀, hindex, hcoeff]
      simp only [Complex.ofReal_one, hphase, mul_one]
    · have hv₁ : 1 < v := by
        suffices v ≠ 1 by omega
        intro h
        have hdvd := (Rat.den_div_natCast_eq_one_iff j m hm.ne').mp h
        exact (not_le_of_gt hjm) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj₀) hdvd)
      -- A nontrivial reduced denominator shortens the pole order strictly.
      have hkm' : k < m := calc
        k = 1 * k := (one_mul k).symm
        _ < v * k := Nat.mul_lt_mul_of_pos_right hv₁ hk
        _ = m := hmk.symm
      have hdlt : (d : ℤ) < (m : ℤ) ^ 2 := by
        have hkmℤ : (k : ℤ) < (m : ℤ) := by exact_mod_cast hkm'
        dsimp only [d]
        push_cast
        gcongr
      rw [ite_eq_right hj₀]
      apply hbelow
      dsimp only [T]
      rw [mul_comm (d : ℤ)]
      exact mul_lt_mul_of_neg_left hdlt hu
  choose! C hC hCbelow hCleads using hterm
  let c (j : ℕ) := (m : ℂ)⁻¹ *
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (j : ℂ) / (m : ℂ)))
  let B (t : ℤ) := ∑ j ∈ Finset.range m, c j * C j t
  have hLeading : B T = A u / (m : ℂ) ∧ B T ≠ 0 := by
    have hcoeff : B T = A u / (m : ℂ) := by
      dsimp only [B]
      have hzero : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
      rw [Finset.sum_eq_single_of_mem 0 hzero]
      · simp [c, hCleads 0 hzero, div_eq_mul_inv, mul_comm]
      · intro j hj hj₀
        simp [hCleads j hj, hj₀]
    exact ⟨hcoeff, hcoeff ▸ div_ne_zero hLead (by exact_mod_cast hm.ne')⟩
  refine ⟨B, ?_, hLeading.1, ?_⟩
  · have hsum := (rank_laurent_calculus W hW).2.1 ℕ (Finset.range m) c g C hC
    convert hsum using 1
    funext z
    have hz : 0 < ((-1 : ℂ) / (z : ℂ)).im := by
      simpa only [inv_neg, one_div, neg_div] using z.im_inv_neg_coe_pos
    rw [rankResidueProjection, UpperHalfPlane.ofComplex_apply_of_im_pos hz, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    simp only [c, g, mul_assoc, sub_eq_add_neg, neg_div, add_comm]
  · intro t ht
    exact Finset.sum_eq_zero (fun j hj ↦ by simp [hCbelow j hj t ht])

end PartitionParityEtaPowers.Shifts
