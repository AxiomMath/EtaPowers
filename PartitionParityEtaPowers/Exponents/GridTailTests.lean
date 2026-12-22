/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Map
import Mathlib.Order.Fin.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Exponents.DistributionTests
import PartitionParityEtaPowers.Exponents.MinimizerWindows
import PartitionParityEtaPowers.Exponents.RaisedFirstHeight
import PartitionParityEtaPowers.Exponents.SingleScaleRates

/-! # Tail bounds and four intermediate tests under a small upper limit -/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators BoundedContinuousFunction

namespace PartitionParityEtaPowers.Exponents

/-- With `log 0 = 0`, the logarithm is monotone on natural counts, including zero.
Used in `sec:mean`. -/
private theorem log_nat_mono : Monotone (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  intro a b hab
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    · simpa only [Nat.cast_zero, Real.log_zero] using
        Real.log_nonneg (show (1 : ℝ) ≤ b by exact_mod_cast Nat.pos_of_ne_zero hb)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hab)

/-- The smaller count's cutoff exponent is the minimum rate after reparametrization.
Used in `sec:mean`. -/
theorem minimumRate_eq_cutoff (t : ℝ) :
    minimumRate t = exponentAt smallerCount (Real.exp (Real.exp t)) := by
  have hm : Monotone (fun n : ℕ ↦ Real.log (n : ℝ) / Real.exp t) :=
    fun _ _ h ↦ div_le_div_of_nonneg_right (log_nat_mono h) (Real.exp_pos t).le
  simp only [minimumRate, parityRate, exponentAt, smallerCount, Real.log_exp]
  exact hm.map_min.symm

/-- The smaller parity count is at most half the total number of indices up to the cutoff.
Used in `sec:mean`. -/
theorem exponentAt_smallerCount_bounds {X : ℝ} (hX : 1 < X) :
    0 ≤ exponentAt smallerCount X ∧ exponentAt smallerCount X ≤ 1 := by
  have hX₀ : 0 ≤ X := by linarith
  have hsum := partCount_sum_floor hX₀
  have hN : (smallerCount X : ℝ) ≤ X := by
    have hraw : smallerCount X + smallerCount X ≤ ⌊X⌋₊ + 1 := by
      rw [← hsum]
      exact add_le_add (min_le_left _ _) (min_le_right _ _)
    have hcast : (smallerCount X : ℝ) + (smallerCount X : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by
      exact_mod_cast hraw
    linarith only [hcast, Nat.floor_le hX₀, hX]
  by_cases hzero : smallerCount X = 0
  · simp [exponentAt, hzero]
  · have hpos : (1 : ℝ) ≤ smallerCount X := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hlog := Real.log_pos hX
    exact ⟨div_nonneg (Real.log_nonneg hpos) hlog.le,
      (div_le_one hlog).2 (Real.log_le_log (by linarith) hN)⟩

theorem minimumRate_measurable : Measurable minimumRate := by
  have hm : Monotone smallerCount := fun _ _ h ↦
    min_le_min (partCount_monotone 0 h) (partCount_monotone 1 h)
  have hnum : Monotone (fun t : ℝ ↦ Real.log (smallerCount (Real.exp (Real.exp t)) : ℝ)) :=
    log_nat_mono.comp (hm.comp (Real.exp_strictMono.comp Real.exp_strictMono).monotone)
  simp only [funext minimumRate_eq_cutoff, exponentAt, Real.log_exp]
  exact hnum.measurable.div Real.continuous_exp.measurable

private noncomputable abbrev firstScale (ρ : ℝ) : ℝ := 15 / 2 * (1 - ρ)

/-- The recurrence before clipping the last output at `2 * w`. Used in `eq:mean-curve`. -/
private noncomputable def gridStep (w v : ℝ) : ℝ := (v + 2 - 2 * w) / (4 * w - 2)

/-- Take the given number of recurrence steps and shorten the final step to `2 * w`.
Used in `eq:mean-curve`. -/
private noncomputable def intermediateGrid (w : ℝ) (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i.val = m then 2 * w else (gridStep w)^[i.val + 1] (firstScale w)

private theorem even_level_of_mul {ρ z : ℝ} (hρ : 0 < ρ)
    (h : (z - 1 / 2) * (4 * ρ) ≤ 1) : z ≤ 1 / 2 + 1 / (4 * ρ) := by
  have := (le_div_iff₀ (show 0 < 4 * ρ by positivity)).2 h
  linarith

/-- Tail bounds and four intermediate tests under a small upper limit (`sec:mean`). -/
@[blueprint "lem_grid_tail_tests"]
theorem gridTailTests (hc : CrudeCountBound smallerCount)
    (hd : DilationBoundsWith generalDensityBound smallerCount)
    (hEven : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, (partCount 0 Z : ℝ) < Z ^ (ρ - ε) →
        c * Z ^ (ρ + 1 / 2) / (Real.log Z) ^ 2 ≤ (partCount 0 (Z ^ (2 * ρ)) : ℝ))
    (hOdd : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 →
      ∀ {m : ℕ} (v : Fin (m + 1) → ℝ), StrictMono v → 3 - 2 * ρ ≤ v 0 →
        v (Fin.last m) = 2 * ρ → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
          ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, (partCount 1 Z : ℝ) < Z ^ (ρ - ε) →
            ∃ i : Fin (m + 1),
              Z ^ (v i / 2 + gridOddHeight ρ v i - ξ) ≤ (partCount 1 (Z ^ v i) : ℝ))
    (hL : upperExponent smallerCount ≤ 49 / 60) (T : ℕ → ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hT : Tendsto T atTop atTop) (hT' : ∀ n, 1 < T n)
    (hweak : ∀ φ : ℝ →ᵇ ℝ, Tendsto
          (fun n ↦ (∫ t in (1 : ℝ)..T n, φ (minimumRate t)) / (T n - 1)) atTop (𝓝 (∫ s, φ s ∂ν))) :
    let G := fun w ↦ ν.real (Ici w)
    let A : ℝ := 0.7989
    let J : ℝ := 0.8065
    ν (Icc (15 / 19) (49 / 60))ᶜ = 0 ∧
      (∀ d ∈ Icc (0 : ℝ) (A - 15 / 19),
        1 - G (A - d) ≤ G (A + 37 / 20 * d) ∧ 1 - G (A - d) ≤ 2 * G (J + d)) ∧
      1 / 3 ≤ G 0.8026 ∧ 1 / 4 ≤ G 0.8046 ∧ 1 / 5 ≤ G 0.8058 ∧ 1 / 6 ≤ G 0.8065 := by
  let G := fun w ↦ ν.real (Ici w)
  let A : ℝ := 0.7989
  let J : ℝ := 0.8065
  have hb : ∃ C : ℝ, ∀ t ≥ (1 : ℝ), |minimumRate t| ≤ C := by
    refine ⟨1, fun t _ ↦ ?_⟩
    rw [minimumRate_eq_cutoff]
    obtain ⟨hlo, hhi⟩ := exponentAt_smallerCount_bounds (Real.one_lt_exp_iff.mpr (Real.exp_pos t))
    rwa [abs_of_nonneg hlo]
  obtain ⟨hsupport, htests⟩ :=
    (distributionTests minimumRate minimumRate_measurable.aemeasurable hb).2
      T ν inferInstance hT hT' hweak
  have hLowerPos : 0 < lowerExponent smallerCount := by
    have hhi : ∀ᶠ X in atTop, exponentAt smallerCount X ≤ 1 :=
      (eventually_gt_atTop (1 : ℝ)).mono fun _ h ↦ (exponentAt_smallerCount_bounds h).2
    have hlo := (eventual_exponentAt_gt_of_crude hc (show (1 / 2 : ℝ) < 3 / 4 by norm_num)).mono
      fun _ h ↦ h.le
    exact (show (0 : ℝ) < 1 / 2 by norm_num).trans_le
      (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hhi) hlo)
  have hLower : (15 / 19 : ℝ) ≤ lowerExponent smallerCount := by
    have hm := (div_le_iff₀ (mul_pos (by norm_num) hLowerPos)).mp
      (show 1 / (4 * lowerExponent smallerCount) ≤ (49 / 60 : ℝ) - 1 / 2 by
        linarith only [hd.1, hL])
    linarith only [hm]
  have hmap : map minimumRate atTop = map (exponentAt smallerCount) atTop := by
    have heq : minimumRate = (exponentAt smallerCount ∘ Real.exp) ∘ Real.exp :=
      funext minimumRate_eq_cutoff
    rw [heq, ← Filter.map_map, Real.map_exp_atTop, ← Filter.map_map, Real.map_exp_atTop]
  have hsup' : ν (Icc (15 / 19) (49 / 60))ᶜ = 0 := by
    change ν (Icc (map minimumRate atTop).limsInf (map minimumRate atTop).limsSup)ᶜ = 0 at hsupport
    rw [hmap] at hsupport
    exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc hLower hL)) hsupport
  obtain ⟨heven, hodd⟩ := singleScaleRates hEven hOdd
  obtain ⟨j, hj⟩ := (minimizerWindows hc heven hodd).2 (hL.trans_lt (by norm_num))
  have hjcases : j = 0 ∨ j = 1 := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- Include the unshifted input in the list of tests. The other levels can all be lowered to `z`.
  have hgrid {ρ z : ℝ} (hρ : 15 / 19 ≤ ρ) (hρ' : ρ ≤ 49 / 60) {m : ℕ}
      (v : Fin (m + 1) → ℝ) (hv : StrictMono v) (hs : firstScale ρ ≤ v 0)
      (hend : v (Fin.last m) = 2 * ρ) (he : z ≤ 1 / 2 + 1 / (4 * ρ))
      (hfirst : (z - 1 / 2) * v 0 ≤ gridHeight ρ (firstScale ρ))
      (hstep : ∀ i : Fin m, (z - 1 / 2) * v i.succ ≤ gridHeight ρ (v i.castSucc)) :
      1 ≤ G ρ + ((m + 1 : ℕ) : ℝ) * G z := by
    have hvpos (i : Fin (m + 1)) : 0 < v i := by
      have hp : 0 < firstScale ρ := by dsimp [firstScale]; linarith only [hρ']
      exact hp.trans_le (hs.trans (hv.monotone (Fin.zero_le i)))
    have hlevels (i : Fin (m + 1)) :
        z ≤ 1 / 2 +
          (if i = 0 then gridHeight ρ (firstScale ρ) else gridOddHeight ρ v i) / v i := by
      have hmul : (z - 1 / 2) * v i ≤
          (if i = 0 then gridHeight ρ (firstScale ρ) else gridOddHeight ρ v i) := by
        refine Fin.cases ?_ (fun k ↦ ?_) i
        · simpa using hfirst
        · have hk : (⟨(k.succ : ℕ) - 1, (Nat.sub_le _ _).trans_lt k.succ.isLt⟩ :
                Fin (m + 1)) = k.castSucc := by
            apply Fin.ext
            simp
          rw [ite_eq_right (Fin.succ_ne_zero k), gridOddHeight, ite_eq_right (by simp), hk]
          exact hstep k
      have := (le_div_iff₀ (hvpos i)).mpr hmul
      linarith
    have hsum := htests (m + 2) (Fin.cons 0 fun i ↦ Real.log (v i))
      (Fin.cons ρ fun _ ↦ z) (by
        intro ξ hξ
        filter_upwards [raisedFirstHeight hEven hOdd j hj hL ρ hρ hρ' v hv hs hend ξ hξ]
          with t ht
        by_cases hin : ρ - ξ ≤ minimumRate t
        · exact ⟨0, by simpa using hin⟩
        · obtain h | h := hjcases
          · refine ⟨(Fin.last m).succ, ?_⟩
            simpa [hend] using (sub_le_sub_right he ξ).trans ((ht (lt_of_not_ge hin)).1 h)
          · obtain ⟨i, hi⟩ := (ht (lt_of_not_ge hin)).2 h
            exact ⟨i.succ, by simpa using (sub_le_sub_right (hlevels i) ξ).trans hi⟩)
    rw [Fin.sum_univ_succ] at hsum
    simpa [nsmul_eq_mul, G] using hsum
  have hone {ρ z : ℝ} (hρ : 15 / 19 ≤ ρ) (hρ' : ρ ≤ 49 / 60)
      (hz : (z - 1 / 2) * (2 * ρ) ≤ gridHeight ρ (firstScale ρ)) : 1 - G ρ ≤ G z := by
    have hmul : (z - 1 / 2) * (4 * ρ) ≤ 1 := calc
      _ = 2 * ((z - 1 / 2) * (2 * ρ)) := by ring
      _ ≤ 2 * gridHeight ρ (firstScale ρ) := by linarith only [hz]
      _ ≤ 1 := by dsimp [gridHeight, firstScale]; linarith only [hρ]
    have h := hgrid hρ hρ' (fun _ : Fin (0 + 1) ↦ 2 * ρ)
      (fun i j hij ↦ (hij.ne (Subsingleton.elim (α := Fin 1) i j)).elim)
      (by dsimp [firstScale]; linarith only [hρ]) rfl
      (even_level_of_mul (by linarith only [hρ]) hmul) hz (fun i ↦ i.elim0)
    norm_num at h
    linarith only [h]
  refine ⟨hsup', ?_, ?_⟩
  · intro d hd
    let ρ := A - d
    let z := J + d
    have hd₀ : 0 ≤ d := hd.1
    have hd₁ : d ≤ A - 15 / 19 := hd.2
    have hdsmall : d < (0.01 : ℝ) := by dsimp [A] at hd₁; linarith only [hd₁]
    have hρ : 15 / 19 ≤ ρ := by dsimp [ρ]; linarith only [hd₁]
    have hρ' : ρ ≤ 49 / 60 := by dsimp [ρ, A]; linarith only [hd₀]
    refine ⟨hone hρ hρ' ?_, ?_⟩
    · -- Clear the positive denominator of the singleton output level and expand in `d`.
      dsimp [ρ, A, gridHeight, firstScale]
      nlinarith only [hd₀, sq_nonneg d]
    · have hzpos : 0 < z - 1 / 2 := by dsimp [z, J]; linarith only [hd₀]
      have hzL : z ≤ (49 / 60 : ℝ) := by
        dsimp [z, J]
        dsimp [A] at hd₁
        linarith only [hd₁]
      let u := gridHeight ρ (firstScale ρ) / (z - 1 / 2)
      have hzu : (z - 1 / 2) * u = gridHeight ρ (firstScale ρ) := by
        dsimp only [u]
        rw [mul_comm, div_mul_cancel₀ _ hzpos.ne']
      have hsu : firstScale ρ ≤ u := by
        apply (le_div_iff₀ hzpos).2
        calc
          _ ≤ firstScale ρ * (49 / 60 - 1 / 2) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hzL _) (by
              dsimp [firstScale]; linarith only [hρ'])
          _ = gridHeight ρ (firstScale ρ) := by unfold firstScale gridHeight; ring
      by_cases hu : 2 * ρ ≤ u
      · have h := hone hρ hρ' (z := z) (by
          calc
            _ ≤ (z - 1 / 2) * u := mul_le_mul_of_nonneg_left hu hzpos.le
            _ = _ := hzu)
        have hG : 0 ≤ G z := measureReal_nonneg
        change 1 - G ρ ≤ 2 * G z
        linarith only [h, hG]
      · have hlast : (z - 1 / 2) * (2 * ρ) ≤ gridHeight ρ u := by
          apply le_of_mul_le_mul_right _ hzpos
          rw [show gridHeight ρ u * (z - 1 / 2) =
              (gridHeight ρ (firstScale ρ) + (2 - 2 * ρ) * (z - 1 / 2)) / 4 by
            calc
              _ = ((z - 1 / 2) * u + (2 - 2 * ρ) * (z - 1 / 2)) / 4 := by
                unfold gridHeight; ring
              _ = _ := by rw [hzu]]
          -- After clearing denominators, the cubic has positive coefficients.
          dsimp [gridHeight, firstScale, ρ, z, A, J]
          nlinarith only [hd₀, sq_nonneg d, pow_nonneg hd₀ 3]
        have he : z ≤ 1 / 2 + 1 / (4 * ρ) := by
          apply even_level_of_mul (by linarith only [hρ])
          dsimp [ρ, z, A, J]
          nlinarith only [hdsmall, sq_nonneg d]
        have h := hgrid hρ hρ' (![u, 2 * ρ] : Fin 2 → ℝ)
          (by
            refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
            rw [Fin.eq_zero i]
            exact lt_of_not_ge hu)
          hsu rfl he hzu.le (fun i ↦ by rw [Fin.eq_zero i]; exact hlast)
        norm_num at h
        change 1 - G ρ ≤ 2 * G z
        linarith only [h]
  · -- Each finite grid follows the rational recurrence, with its last entry clipped.
    have hfixed :
        (1 ≤ G 0.8026 + ((1 + 1 : ℕ) : ℝ) * G 0.8026) ∧
        (1 ≤ G 0.8046 + ((2 + 1 : ℕ) : ℝ) * G 0.8046) ∧
        (1 ≤ G 0.8058 + ((3 + 1 : ℕ) : ℝ) * G 0.8058) ∧
        (1 ≤ G 0.8065 + ((4 + 1 : ℕ) : ℝ) * G 0.8065) := by
      refine ⟨hgrid ?_ ?_ (intermediateGrid 0.8026 1) ?_ ?_ ?_ ?_ ?_ ?_,
        hgrid ?_ ?_ (intermediateGrid 0.8046 2) ?_ ?_ ?_ ?_ ?_ ?_,
        hgrid ?_ ?_ (intermediateGrid 0.8058 3) ?_ ?_ ?_ ?_ ?_ ?_,
        hgrid ?_ ?_ (intermediateGrid 0.8065 4) ?_ ?_ ?_ ?_ ?_ ?_⟩
      all_goals
        first
        | (apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;>
            norm_num [intermediateGrid, gridStep, firstScale, gridHeight,
              Function.iterate_succ_apply'])
        | (intro i; fin_cases i <;>
            norm_num [intermediateGrid, gridStep, firstScale, gridHeight,
              Function.iterate_succ_apply'])
        | norm_num [intermediateGrid, gridStep, firstScale, gridHeight,
            Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3, h4⟩ := hfixed
    norm_num at h1 h2 h3 h4
    exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3],
      by linarith only [h4]⟩

end PartitionParityEtaPowers.Exponents
