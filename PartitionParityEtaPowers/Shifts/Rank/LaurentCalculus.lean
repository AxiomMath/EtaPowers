/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Logic.Function.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Separation.Hausdorff
public import PartitionParityEtaPowers.Shifts.Rank.LaurentExpansion

/-! # Calculus of local Laurent expansions -/

public section

open scoped BigOperators ENNReal Manifold NNReal Topology UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open Filter Function.Periodic UpperHalfPlane

private theorem not_mem_range_add_nat {a t : ℤ}
    (h : t ∉ Set.range (fun n : ℕ ↦ a + (n : ℤ))) : t < a := by
  by_contra! hta
  refine h ⟨(t - a).toNat, ?_⟩
  change a + ((t - a).toNat : ℤ) = t
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hta)]
  omega

private theorem add_nat_injective (a : ℤ) :
    Function.Injective (fun n : ℕ ↦ a + (n : ℤ)) := by
  intro m n h
  dsimp at h
  omega

-- Zero coefficients below the lower bound allow the sums to be indexed by all of `ℤ`.
private theorem nearLaurent_iff_int {w : ℝ} {f : ℍ → ℂ} {A : ℤ → ℂ} :
    HasNearLaurentExpansion w f A ↔
      0 < w ∧ ∃ (a : ℤ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
        (∀ t < a, A t = 0) ∧ Summable (fun t : ℤ ↦ ‖A t‖ * ρ ^ t) ∧
        ∀ z : ℍ, ‖qParam w (z : ℂ)‖ < ρ →
          HasSum (fun t : ℤ ↦ A t * qParam w (z : ℂ) ^ t) (f z) := by
  have hsum {a : ℤ} (hA : ∀ t < a, A t = 0) (z : ℍ) :=
    (add_nat_injective a).hasSum_iff (f := fun t : ℤ ↦ A t * qParam w (z : ℂ) ^ t)
      (a := f z) (fun t ht ↦ by simp [hA t (not_mem_range_add_nat ht)])
  have hsummable {a : ℤ} (hA : ∀ t < a, A t = 0) (ρ : ℝ) :=
    (add_nat_injective a).summable_iff (f := fun t : ℤ ↦ ‖A t‖ * ρ ^ t)
      (fun t ht ↦ by simp [hA t (not_mem_range_add_nat ht)])
  constructor
  · rintro ⟨hw, a, ρ, hρ, hρ₁, hA, hs, hf⟩
    exact ⟨hw, a, ρ, hρ, hρ₁, hA, (hsummable hA ρ).mp hs,
      fun z hz ↦ (hsum hA z).mp (hf z hz)⟩
  · rintro ⟨hw, a, ρ, hρ, hρ₁, hA, hs, hf⟩
    exact ⟨hw, a, ρ, hρ, hρ₁, hA, (hsummable hA ρ).mpr hs,
      fun z hz ↦ (hsum hA z).mpr (hf z hz)⟩

-- The factor depending on `a` allows for negative exponents when the radius shrinks.
private theorem norm_mul_zpow_le {a t : ℤ} {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hat : a ≤ t) (x : ℂ) :
    ‖x‖ * r ^ t ≤ (r ^ a / ρ ^ a) * (‖x‖ * ρ ^ t) := by
  have hρ := hr.trans_le hrρ
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = a + (n : ℤ) :=
    ⟨(t - a).toNat, by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hat)]; omega⟩
  rw [zpow_add₀ hr.ne', zpow_add₀ hρ.ne', zpow_natCast, zpow_natCast]
  calc
    ‖x‖ * (r ^ a * r ^ n) ≤ ‖x‖ * (r ^ a * ρ ^ n) := by gcongr
    _ = r ^ a / ρ ^ a * (‖x‖ * (ρ ^ a * ρ ^ n)) := by
      rw [div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ hρ.ne')]
      ring

private theorem summable_at_smaller_radius {A : ℤ → ℂ} {a : ℤ} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r ≤ ρ) (hA : ∀ t < a, A t = 0)
    (h : Summable (fun t : ℤ ↦ ‖A t‖ * ρ ^ t)) :
    Summable (fun t : ℤ ↦ ‖A t‖ * r ^ t) := by
  apply (h.mul_left (r ^ a / ρ ^ a)).of_nonneg_of_le (fun t ↦ by positivity)
  intro t
  by_cases ht : t < a
  · simp [hA t ht]
  · exact norm_mul_zpow_le hr hrρ (le_of_not_gt ht) (A t)

private theorem nearLaurent_zero (w : ℝ) (hw : 0 < w) :
    HasNearLaurentExpansion w (fun _ ↦ 0) (fun _ ↦ 0) := by
  exact ⟨hw, 0, 1 / 2, by norm_num, by norm_num, by simp, by simp, by simp⟩

private theorem nearLaurent_smul {w : ℝ} {f : ℍ → ℂ} {A : ℤ → ℂ}
    (h : HasNearLaurentExpansion w f A) (c : ℂ) :
    HasNearLaurentExpansion w (fun z ↦ c * f z) (fun t ↦ c * A t) := by
  obtain ⟨hw, a, ρ, hρ, hρ₁, hA, hs, hf⟩ := h
  refine ⟨hw, a, ρ, hρ, hρ₁, fun t ht ↦ by simp [hA t ht], ?_, ?_⟩
  · simpa only [norm_mul, mul_assoc] using hs.mul_left ‖c‖
  · intro z hz
    simpa only [mul_assoc] using (hf z hz).mul_left c

private theorem nearLaurent_add {w : ℝ} {f g : ℍ → ℂ} {A B : ℤ → ℂ}
    (hA : HasNearLaurentExpansion w f A) (hB : HasNearLaurentExpansion w g B) :
    HasNearLaurentExpansion w (fun z ↦ f z + g z) (fun t ↦ A t + B t) := by
  obtain ⟨hw, a, R, hR, hR₁, hA, hsA, hf⟩ := nearLaurent_iff_int.mp hA
  obtain ⟨_, b, S, hS, _, hB, hsB, hg⟩ := nearLaurent_iff_int.mp hB
  let ρ := min R S
  have hρ : 0 < ρ := lt_min hR hS
  have hρR : ρ ≤ R := min_le_left R S
  have hρS : ρ ≤ S := min_le_right R S
  refine nearLaurent_iff_int.mpr ⟨hw, min a b, ρ, hρ, hρR.trans_lt hR₁, ?_, ?_, ?_⟩
  · intro t ht
    simp [hA t (ht.trans_le (min_le_left _ _)), hB t (ht.trans_le (min_le_right _ _))]
  · refine ((summable_at_smaller_radius hρ hρR hA hsA).add
      (summable_at_smaller_radius hρ hρS hB hsB)).of_nonneg_of_le (fun t ↦ by positivity) ?_
    intro t
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  · intro z hz
    simpa only [add_mul] using (hf z (hz.trans_le hρR)).add (hg z (hz.trans_le hρS))

private theorem nearLaurent_sum {w : ℝ} (hw : 0 < w) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (f : ι → ℍ → ℂ) (A : ι → ℤ → ℂ)
    (h : ∀ i ∈ s, HasNearLaurentExpansion w (f i) (A i)) :
    HasNearLaurentExpansion w (fun z ↦ ∑ i ∈ s, c i * f i z)
      (fun t ↦ ∑ i ∈ s, c i * A i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nearLaurent_zero w hw
  | insert i s hi ih =>
    rw [show (fun z ↦ ∑ j ∈ insert i s, c j * f j z) =
        (fun z ↦ c i * f i z + ∑ j ∈ s, c j * f j z) by simp [Finset.sum_insert, hi],
      show (fun t ↦ ∑ j ∈ insert i s, c j * A j t) =
        (fun t ↦ c i * A i t + ∑ j ∈ s, c j * A j t) by simp [Finset.sum_insert, hi]]
    exact nearLaurent_add (nearLaurent_smul (h i (Finset.mem_insert_self _ _)) (c i))
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

private def cauchyReindex : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private theorem summable_cauchy_fiber {A B : ℤ → ℂ} {a b : ℤ}
    (hA : ∀ t < a, A t = 0) (hB : ∀ t < b, B t = 0) (t : ℤ) :
    Summable (fun r : ℤ ↦ A r * B (t - r)) := by
  apply summable_of_hasFiniteSupport
  refine (Finset.finite_toSet (Finset.Icc a (t - b))).subset ?_
  intro r hr
  rw [Finset.mem_coe, Finset.mem_Icc]
  have h := Function.mem_support.mp hr
  constructor
  · by_contra! hr'
    exact h (by simp [hA r hr'])
  · by_contra! hr'
    exact h (by simp [hB (t - r) (by omega)])

-- Index the absolutely convergent double series by the sum of the two exponents.
private theorem hasSum_cauchy {A B : ℤ → ℂ} {a b : ℤ} (ha : ∀ t < a, A t = 0)
    (hb : ∀ t < b, B t = 0) {x u v : ℂ} (hx : x ≠ 0)
    (hA : Summable (fun t : ℤ ↦ ‖A t * x ^ t‖))
    (hB : Summable (fun t : ℤ ↦ ‖B t * x ^ t‖))
    (hu : HasSum (fun t : ℤ ↦ A t * x ^ t) u) (hv : HasSum (fun t : ℤ ↦ B t * x ^ t) v) :
    Summable (fun t : ℤ ↦ ‖(∑' r : ℤ, A r * B (t - r)) * x ^ t‖) ∧
      HasSum (fun t : ℤ ↦ (∑' r : ℤ, A r * B (t - r)) * x ^ t) (u * v) := by
  let F : ℤ × ℤ → ℂ := fun p ↦ A p.1 * x ^ p.1 * (B p.2 * x ^ p.2)
  let C := F ∘ cauchyReindex
  have hF : Summable (fun p ↦ ‖F p‖) := hA.mul_norm hB
  have hC : Summable (fun p ↦ ‖C p‖) := hF.comp_injective cauchyReindex.injective
  have hrow (t : ℤ) : Summable (fun r : ℤ ↦ ‖C (t, r)‖) :=
    hC.comp_injective (fun _ _ h ↦ congrArg Prod.snd h)
  have hcoeff (t : ℤ) : (∑' r : ℤ, C (t, r)) = (∑' r : ℤ, A r * B (t - r)) * x ^ t := by
    rw [← (summable_cauchy_fiber ha hb t).tsum_mul_right]
    apply tsum_congr
    intro r
    have hpow : x ^ t = x ^ r * x ^ (t - r) := by rw [← zpow_add₀ hx, add_sub_cancel]
    change A r * x ^ r * (B (t - r) * x ^ (t - r)) = _
    rw [hpow]
    ring
  refine ⟨?_, ?_⟩
  · have h := (hC.hasSum.prod_fiberwise (fun t ↦ (hrow t).hasSum)).summable
    refine h.of_nonneg_of_le (fun t ↦ norm_nonneg _) (fun t ↦ ?_)
    rw [← hcoeff]
    exact norm_tsum_le_tsum_norm (hrow t)
  · have hprod : HasSum F (u * v) := by
      rw [hu.mul_eq hv hF.of_norm.hasSum]
      exact hF.of_norm.hasSum
    convert (cauchyReindex.hasSum_iff.mpr hprod).prod_fiberwise
      (fun t ↦ (hrow t).of_norm.hasSum) using 1
    funext t
    exact (hcoeff t).symm

private theorem nearLaurent_mul {w : ℝ} {f g : ℍ → ℂ} {A B : ℤ → ℂ}
    (hA : HasNearLaurentExpansion w f A) (hB : HasNearLaurentExpansion w g B) :
    HasNearLaurentExpansion w (fun z ↦ f z * g z) (fun t ↦ ∑' r : ℤ, A r * B (t - r)) := by
  obtain ⟨hw, a, R, hR, hR₁, ha, hsA, hf⟩ := nearLaurent_iff_int.mp hA
  obtain ⟨_, b, S, hS, _, hb, hsB, hg⟩ := nearLaurent_iff_int.mp hB
  let ρ := min R S
  have hρ : 0 < ρ := lt_min hR hS
  have hρR : ρ ≤ R := min_le_left R S
  have hρS : ρ ≤ S := min_le_right R S
  have summableA (x : ℂ) (hx : x ≠ 0) (hxρ : ‖x‖ ≤ ρ) :
      Summable (fun t : ℤ ↦ ‖A t * x ^ t‖) := by
    simpa only [norm_mul, norm_zpow] using
      summable_at_smaller_radius (norm_pos_iff.mpr hx) (hxρ.trans hρR) ha hsA
  have summableB (x : ℂ) (hx : x ≠ 0) (hxρ : ‖x‖ ≤ ρ) :
      Summable (fun t : ℤ ↦ ‖B t * x ^ t‖) := by
    simpa only [norm_mul, norm_zpow] using
      summable_at_smaller_radius (norm_pos_iff.mpr hx) (hxρ.trans hρS) hb hsB
  refine nearLaurent_iff_int.mpr ⟨hw, a + b, ρ, hρ, hρR.trans_lt hR₁, ?_, ?_, ?_⟩
  · intro t ht
    suffices (fun r : ℤ ↦ A r * B (t - r)) = fun _ ↦ 0 by rw [this, tsum_zero]
    funext r
    by_cases hr : r < a
    · simp [ha r hr]
    · simp [hb (t - r) (by omega)]
  · have hx : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have h₁ := summableA ρ hx hn.le
    have h₂ := summableB ρ hx hn.le
    simpa only [norm_mul, norm_zpow, hn] using
      (hasSum_cauchy ha hb hx h₁ h₂ h₁.of_norm.hasSum h₂.of_norm.hasSum).1
  · intro z hz
    exact (hasSum_cauchy ha hb (qParam_ne_zero z) (summableA _ (qParam_ne_zero z) hz.le)
      (summableB _ (qParam_ne_zero z) hz.le) (hf z (hz.trans_le hρR)) (hg z (hz.trans_le hρS))).2

private theorem eventually_norm_lt {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ q : ℂ in 𝓝 0, ‖q‖ < ρ := by
  exact Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, fun {q} hq ↦ by rwa [dist_zero_right] at hq⟩

private theorem nearLaurent_unique {w : ℝ} {f : ℍ → ℂ} {A B : ℤ → ℂ}
    (hA : HasNearLaurentExpansion w f A) (hB : HasNearLaurentExpansion w f B) : A = B := by
  classical
  let D : ℤ → ℂ := fun t ↦ A t - B t
  have hD : HasNearLaurentExpansion w (fun _ ↦ 0) D := by
    simpa [D, sub_eq_add_neg] using nearLaurent_add hA (nearLaurent_smul hB (-1))
  obtain ⟨hw, a, ρ, hρ, hρ₁, ha, hnorm, hsum⟩ := nearLaurent_iff_int.mp hD
  by_contra hab
  have hne : ∃ n : ℕ, D (a + (n : ℤ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hab
    have hDt : D t ≠ 0 := sub_ne_zero.mpr ht
    have hta : a ≤ t := le_of_not_gt (fun h ↦ hDt (ha t h))
    exact ⟨(t - a).toNat, by
      rwa [Int.toNat_of_nonneg (sub_nonneg.mpr hta), add_sub_cancel]⟩
  let u := a + (Nat.find hne : ℤ)
  have hu : D u ≠ 0 := Nat.find_spec hne
  have hbelow (t : ℤ) (ht : t < u) : D t = 0 := by
    by_cases hta : t < a
    · exact ha t hta
    · let n := (t - a).toNat
      have hn : a + (n : ℤ) = t := by
        dsimp [n]
        rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
      by_contra h
      have hmin := Nat.find_min' hne (show D (a + (n : ℤ)) ≠ 0 by rwa [hn])
      dsimp [u] at ht
      omega
  -- Divide by the least nonzero power. The remaining power series converges
  -- at zero, where its value is precisely the coefficient at `u`.
  let c : ℕ → ℂ := fun n ↦ D (u + (n : ℤ))
  let P : FormalMultilinearSeries ℂ ℂ ℂ := .ofScalars ℂ c
  let r : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hrad : (r : ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_summable_norm
    simp only [P, FormalMultilinearSeries.ofScalars_norm]
    have hs : Summable (fun n : ℕ ↦ ‖D (u + (n : ℤ))‖ * ρ ^ (u + (n : ℤ))) :=
      hnorm.comp_injective (add_nat_injective u)
    convert hs.mul_right (ρ ^ u)⁻¹ using 1
    funext n
    change ‖c n‖ * ρ ^ n = ‖c n‖ * ρ ^ (u + (n : ℤ)) * (ρ ^ u)⁻¹
    rw [zpow_add₀ hρ.ne', zpow_natCast, mul_assoc, mul_right_comm (ρ ^ u),
      mul_inv_cancel₀ (zpow_ne_zero _ hρ.ne'), one_mul]
  have hP : ContinuousAt P.sum 0 :=
    (P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hρ) hrad)).analyticAt.continuousAt
  have heq : P.sum =ᶠ[𝓝[≠] (0 : ℂ)] (0 : ℂ → ℂ) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_norm_lt hρ),
      eventually_mem_nhdsWithin] with q hq hq₀
    have hq₀ : q ≠ 0 := hq₀
    let z : ℍ := ⟨invQParam w q, im_invQParam_pos_of_norm_lt_one hw (hq.trans hρ₁) hq₀⟩
    have hz : qParam w (z : ℂ) = q := qParam_right_inv hw.ne' hq₀
    have hs := hsum z (by rwa [hz])
    rw [hz] at hs
    have hs' := ((add_nat_injective u).hasSum_iff
      (f := fun t : ℤ ↦ D t * q ^ t) (fun t ht ↦ by
        simp [hbelow t (not_mem_range_add_nat ht)])).mpr hs
    have hm := hs'.mul_right (q ^ u)⁻¹
    change (FormalMultilinearSeries.ofScalarsSum c) q = 0
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    convert hm.tsum_eq using 1
    · apply tsum_congr
      intro n
      change c n * q ^ n = c n * q ^ (u + (n : ℤ)) * (q ^ u)⁻¹
      rw [zpow_add₀ hq₀, zpow_natCast, mul_assoc, mul_right_comm (q ^ u),
        mul_inv_cancel₀ (zpow_ne_zero _ hq₀), one_mul]
    · simp
  have h0 := ((hP.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp heq).eq_of_nhds
  change FormalMultilinearSeries.ofScalarsSum c (0 : ℂ) = 0 at h0
  rw [FormalMultilinearSeries.ofScalarsSum_zero, smul_eq_mul, mul_one] at h0
  exact hu (by simpa [c] using h0)

private theorem nearLaurent_taylor {w : ℝ} {f : ℍ → ℂ} {A : ℤ → ℂ}
    (h : HasNearLaurentExpansion w f A) (hf : MDiff f)
    (hper : Function.Periodic (f ∘ ofComplex) (w : ℂ)) (hA : ∀ t < 0, A t = 0) :
    IsBoundedAtImInfty f ∧ ∀ n : ℕ, (qExpansion w f).coeff n = A (n : ℤ) := by
  obtain ⟨hw, _, ρ, hρ, _, _, hnorm, hsum⟩ := nearLaurent_iff_int.mp h
  have hbdd : IsBoundedAtImInfty f := by
    have he : {z : ℍ | ‖qParam w (z : ℂ)‖ < ρ} ∈ atImInfty :=
      (qParam_tendsto_atImInfty hw).eventually (eventually_norm_lt hρ)
    obtain ⟨y, hy⟩ := (atImInfty_mem _).mp he
    refine isBoundedAtImInfty_iff.mpr ⟨∑' t : ℤ, ‖A t‖ * ρ ^ t, y, fun z hz ↦ ?_⟩
    have hq : ‖qParam w (z : ℂ)‖ < ρ := hy z hz
    refine (hsum z hq).norm_le_of_bounded hnorm.hasSum (fun t ↦ ?_)
    rw [norm_mul, norm_zpow]
    by_cases ht : t < 0
    · simp [hA t ht]
    · rw [← Int.toNat_of_nonneg (le_of_not_gt ht), zpow_natCast, zpow_natCast]
      gcongr
  refine ⟨hbdd, fun n ↦ ?_⟩
  let B : ℤ → ℂ := fun t ↦ if 0 ≤ t then (qExpansion w f).coeff t.toNat else 0
  have hB : HasNearLaurentExpansion w f B := by
    refine ⟨hw, 0, 1 / 2, by norm_num, by norm_num, fun t ht ↦ ite_eq_right (not_le.mpr ht), ?_, ?_⟩
    · let fc : C(ℍ, ℂ) := ⟨f, hf.continuous⟩
      have hr : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < (qExpansionFormalMultilinearSeries w fc).radius :=
        lt_of_lt_of_le (by norm_num) (qExpansionFormalMultilinearSeries_radius fc hw hper hf hbdd)
      simpa [B, fc, zpow_natCast, qExpansionFormalMultilinearSeries_apply_norm] using
        (qExpansionFormalMultilinearSeries w fc).summable_norm_mul_pow hr
    · intro z _
      simpa [B, zpow_natCast, smul_eq_mul] using hasSum_qExpansion hw hper hf hbdd z
  simpa [B] using congrFun (nearLaurent_unique hB h) (n : ℤ)

private theorem nearLaurent_affine {w : ℝ} {f : ℍ → ℂ} {A : ℤ → ℂ}
    (h : HasNearLaurentExpansion w f A) (α β W : ℝ) (d : ℕ)
    (hα : 0 < α) (hW : 0 < W) (hd : 0 < d) (he : α * W = (d : ℝ) * w) :
    ∃ B : ℤ → ℂ,
      HasNearLaurentExpansion W (fun z ↦ f (ofComplex ((α : ℂ) * (z : ℂ) + (β : ℂ)))) B ∧
      (∀ t : ℤ, B ((d : ℤ) * t) = A t *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (t : ℂ) / (w : ℂ))) ∧
      ∀ t : ℤ, ¬ (d : ℤ) ∣ t → B t = 0 := by
  obtain ⟨hw, a, ρ, hρ, hρ₁, ha, hnorm, hsum⟩ := nearLaurent_iff_int.mp h
  let E := qParam w (β : ℂ)
  have hE : ‖E‖ = 1 := by simp [E, norm_qParam]
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let e : ℤ → ℤ := fun t ↦ (d : ℤ) * t
  have hinj : Function.Injective e := fun _ _ h ↦ mul_left_cancel₀ hdZ.ne' h
  let B : ℤ → ℂ := Function.extend e (fun t ↦ A t * E ^ t) 0
  have hB (t : ℤ) : B (e t) = A t * E ^ t := hinj.extend_apply _ _ t
  have hB₀ (t : ℤ) (ht : t ∉ Set.range e) : B t = 0 := Function.extend_apply' _ _ t ht
  let r : ℝ := ρ ^ (1 / (d : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hρ _
  have hr₁ : r < 1 := Real.rpow_lt_one hρ.le hρ₁ (by positivity)
  have hp : r ^ d = ρ := by
    rw [← Real.rpow_mul_natCast hρ.le, one_div_mul_cancel hdR.ne', Real.rpow_one]
  have hscale : (α : ℂ) / (w : ℂ) = (d : ℂ) / (W : ℂ) := by
    apply (div_eq_div_iff (by exact_mod_cast hw.ne') (by exact_mod_cast hW.ne')).mpr
    exact_mod_cast he
  have hq (z : ℍ) : qParam w (ofComplex ((α : ℂ) * (z : ℂ) + (β : ℂ)) : ℂ) =
      E * qParam W (z : ℂ) ^ d := by
    have him : 0 < ((α : ℂ) * (z : ℂ) + (β : ℂ)).im := by
      simpa [Complex.add_im, Complex.mul_im] using mul_pos hα z.im_pos
    rw [ofComplex_apply_of_im_pos him]
    change qParam w ((α : ℂ) * (z : ℂ) + (β : ℂ)) = E * qParam W (z : ℂ) ^ d
    dsimp only [E, qParam]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    calc
      _ = 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) / (w : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * ((α : ℂ) / (w : ℂ)) := by ring
      _ = _ := by rw [hscale]; ring
  refine ⟨B, nearLaurent_iff_int.mpr ⟨hW, e a, r, hr, hr₁, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    by_cases ht' : t ∈ Set.range e
    · obtain ⟨s, rfl⟩ := ht'
      exact (hB s).trans (by
        rw [ha s (lt_of_mul_lt_mul_left ht hdZ.le), zero_mul])
    · exact hB₀ t ht'
  · refine (hinj.summable_iff (f := fun t : ℤ ↦ ‖B t‖ * r ^ t)
      (fun t ht ↦ by simp [hB₀ t ht])).mp ?_
    convert hnorm using 1
    funext t
    change ‖B (e t)‖ * r ^ ((d : ℤ) * t) = _
    rw [hB, norm_mul, norm_zpow, hE, one_zpow, mul_one, zpow_mul, zpow_natCast, hp]
  · intro z hz
    have hqρ : ‖qParam w (ofComplex ((α : ℂ) * (z : ℂ) + (β : ℂ)) : ℂ)‖ < ρ := by
      rw [hq, norm_mul, hE, one_mul, norm_pow, ← hp]
      gcongr
    refine (hinj.hasSum_iff (f := fun t : ℤ ↦ B t * qParam W (z : ℂ) ^ t)
      (fun t ht ↦ by simp [hB₀ t ht])).mp ?_
    have hs := hsum _ hqρ
    rw [hq] at hs
    convert hs using 1
    funext t
    change B (e t) * qParam W (z : ℂ) ^ ((d : ℤ) * t) = _
    rw [hB, zpow_mul, zpow_natCast, mul_zpow, mul_assoc]
  · intro t
    change B (e t) = _
    rw [hB]
    dsimp only [E, qParam]
    rw [← Complex.exp_int_mul]
    congr 2
    ring
  · exact fun t ht ↦ hB₀ t (fun ⟨s, hs⟩ ↦ ht ⟨s, hs.symm⟩)

/-- Local Laurent expansions are unique, commute with finite linear combinations
and Cauchy products, give the Taylor coefficients when the negative terms vanish,
and transform by dilating the index and multiplying by a phase under affine
changes of the upper-half-plane variable. Used in `lem:rank`. -/
@[blueprint "lem_rank_laurent_calculus"]
theorem rank_laurent_calculus (w : ℝ) (hw : 0 < w) :
    (∀ (f : ℍ → ℂ) (A B : ℤ → ℂ),
      HasNearLaurentExpansion w f A → HasNearLaurentExpansion w f B → A = B) ∧
    (∀ (ι : Type*) (s : Finset ι) (c : ι → ℂ) (f : ι → ℍ → ℂ) (A : ι → ℤ → ℂ),
      (∀ i ∈ s, HasNearLaurentExpansion w (f i) (A i)) →
      HasNearLaurentExpansion w (fun z ↦ ∑ i ∈ s, c i * f i z)
        (fun t ↦ ∑ i ∈ s, c i * A i t)) ∧
    (∀ (f g : ℍ → ℂ) (A B : ℤ → ℂ),
      HasNearLaurentExpansion w f A → HasNearLaurentExpansion w g B →
      HasNearLaurentExpansion w (fun z ↦ f z * g z)
        (fun t ↦ ∑' r : ℤ, A r * B (t - r))) ∧
    (∀ (f : ℍ → ℂ) (A : ℤ → ℂ),
      HasNearLaurentExpansion w f A → MDiff f →
      Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (w : ℂ) →
      (∀ t < 0, A t = 0) →
      UpperHalfPlane.IsBoundedAtImInfty f ∧
        ∀ n : ℕ, (UpperHalfPlane.qExpansion w f).coeff n = A (n : ℤ)) ∧
    (∀ (f : ℍ → ℂ) (A : ℤ → ℂ), HasNearLaurentExpansion w f A →
      ∀ (α β W : ℝ) (d : ℕ), 0 < α → 0 < W → 0 < d → α * W = (d : ℝ) * w →
      ∃ B : ℤ → ℂ,
        HasNearLaurentExpansion W
          (fun z ↦ f (UpperHalfPlane.ofComplex ((α : ℂ) * (z : ℂ) + (β : ℂ)))) B ∧
        (∀ t : ℤ, B ((d : ℤ) * t) = A t *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (t : ℂ) / (w : ℂ))) ∧
        ∀ t : ℤ, ¬ (d : ℤ) ∣ t → B t = 0) := by
  exact ⟨fun _ _ _ ↦ nearLaurent_unique, fun _ ↦ nearLaurent_sum hw,
    fun _ _ _ _ ↦ nearLaurent_mul, fun _ _ ↦ nearLaurent_taylor, fun _ _ ↦ nearLaurent_affine⟩

end PartitionParityEtaPowers.Shifts
