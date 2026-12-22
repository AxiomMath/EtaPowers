/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import PartitionParityEtaPowers.Exponents

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import PartitionParityEtaPowers.Exponents.CoverLemma

/-! # Occupation limits for a bounded rate and finitely many fixed translates -/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

namespace PartitionParityEtaPowers.Exponents

/-- The pushforward of normalized length on `(1, T]`. Used in `sec:mean`. -/
private noncomputable def occupation {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {T : ℝ} (hT : 1 < T) : ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal (T - 1))⁻¹ • (volume.restrict (Ioc 1 T)).map f, ⟨by
    rw [smul_apply, Measure.map_apply_of_aemeasurable hf.restrict MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top⟩⟩

private theorem occupation_apply {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {T : ℝ} (hT : 1 < T) {U : Set ℝ} (hU : MeasurableSet U) :
    (occupation hf hT : Measure ℝ) U =
      (ENNReal.ofReal (T - 1))⁻¹ * volume (f ⁻¹' U ∩ Ioc 1 T) := by
  rw [occupation, ProbabilityMeasure.coe_mk, smul_apply,
    Measure.map_apply_of_aemeasurable hf.restrict hU, Measure.restrict_apply' measurableSet_Ioc]
  rfl

private theorem occupation_real {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {T : ℝ} (hT : 1 < T) {U : Set ℝ} (hU : MeasurableSet U) :
    (occupation hf hT : Measure ℝ).real U = volume.real (f ⁻¹' U ∩ Ioc 1 T) / (T - 1) := by
  rw [Measure.real, occupation_apply hf hT hU, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hT).le, div_eq_mul_inv, mul_comm]
  rfl

private theorem integral_occupation {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {T : ℝ} (hT : 1 < T) (φ : ℝ →ᵇ ℝ) :
    ∫ s, φ s ∂(occupation hf hT : Measure ℝ) = (∫ t in (1 : ℝ)..T, φ (f t)) / (T - 1) := by
  have hφ : AEStronglyMeasurable φ ((volume.restrict (Ioc 1 T)).map f) :=
    φ.continuous.measurable.aestronglyMeasurable
  rw [occupation, ProbabilityMeasure.coe_mk, integral_smul_measure, integral_map hf.restrict hφ,
    intervalIntegral.integral_of_le hT.le, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hT).le, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- An open set eventually avoided by the rate has zero mass in a weak occupation limit.
Used in `sec:mean`. -/
private theorem occupation_open_null {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hT₁ : ∀ n, 1 < T n) {ν : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun n ↦ occupation hf (hT₁ n)) atTop (𝓝 ν))
    {U : Set ℝ} (hU : IsOpen U) (havoid : ∀ᶠ t in atTop, f t ∉ U) : (ν : Measure ℝ) U = 0 := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 havoid
  have hbound (n : ℕ) : f ⁻¹' U ∩ Ioc 1 (T n) ⊆ Ioc 1 (max A 1) := by
    rintro t ⟨ht, ht'⟩
    exact ⟨ht'.1, le_of_lt (lt_of_not_ge (fun h ↦ hA t ((le_max_left A 1).trans h) ht))⟩
  have hle (n : ℕ) : (occupation hf (hT₁ n) : Measure ℝ) U ≤
      ENNReal.ofReal ((max A 1 - 1) / (T n - 1)) := by
    rw [occupation_apply hf (hT₁ n) hU.measurableSet]
    calc
      _ ≤ (ENNReal.ofReal (T n - 1))⁻¹ * volume (Ioc 1 (max A 1)) :=
        mul_le_mul_of_nonneg_left (measure_mono (hbound n)) bot_le
      _ = _ := by
        rw [Real.volume_Ioc, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr
          (hT₁ n)).le), ENNReal.ofReal_inv_of_pos (sub_pos.mpr (hT₁ n))]
  have hD : Tendsto (fun n ↦ T n - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hT
  have hzero : Tendsto (fun n ↦ ENNReal.ofReal ((max A 1 - 1) / (T n - 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hD.const_div_atTop (max A 1 - 1))
  exact le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hU).trans
    ((liminf_le_liminf (Eventually.of_forall hle)).trans hzero.liminf_eq.le)) bot_le

private theorem occupation_support {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {C : ℝ} (hb : ∀ t ≥ (1 : ℝ), |f t| ≤ C)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hT₁ : ∀ n, 1 < T n) {ν : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun n ↦ occupation hf (hT₁ n)) atTop (𝓝 ν)) :
    (ν : Measure ℝ) (Icc (liminf f atTop) (limsup f atTop))ᶜ = 0 := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨-C, (eventually_ge_atTop 1).mono fun t ht ↦ (abs_le.mp (hb t ht)).1⟩
  have hhi : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨C, (eventually_ge_atTop 1).mono fun t ht ↦ (abs_le.mp (hb t ht)).2⟩
  apply measure_mono_null _ (Measure.measure_compl_support (μ := (ν : Measure ℝ)))
  intro x hx
  rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · obtain ⟨y, hxy, hy⟩ := exists_between hx
    apply Measure.subset_compl_support_of_isOpen isOpen_Iio _ hxy
    exact occupation_open_null hf hT hT₁ hw isOpen_Iio
      ((eventually_lt_of_lt_liminf hy hlo).mono fun _ ht ↦ not_lt_of_ge ht.le)
  · obtain ⟨y, hy, hyx⟩ := exists_between hx
    apply Measure.subset_compl_support_of_isOpen isOpen_Ioi _ hyx
    exact occupation_open_null hf hT hT₁ hw isOpen_Ioi
      ((eventually_lt_of_limsup_lt hy hhi).mono fun _ ht ↦ not_lt_of_ge ht.le)

/-- One can realize the lower mean along a sequence with normalized interval length.
Used in `sec:mean`. -/
private theorem exists_occupation_mean {f : ℝ → ℝ} {C : ℝ}
    (hb : ∀ t ≥ (1 : ℝ), |f t| ≤ C) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n, 1 < T n) ∧
      Tendsto (fun n ↦ (∫ t in (1 : ℝ)..T n, f t) / (T n - 1)) atTop (𝓝 (lowerMean f)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 1 le_rfl)
  let g (t : ℝ) := (∫ x in (1 : ℝ)..t, f x) / t
  have hg : ∀ᶠ t in atTop, |g t| ≤ C := (eventually_ge_atTop 1).mono fun t ht ↦ by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 1) (b := t)
      (fun x hx ↦ by
        rw [uIoc_of_le ht] at hx
        simpa only [Real.norm_eq_abs] using hb x hx.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hn
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    rw [show g t = _ by rfl, abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀]
    linarith
  have hg₁ : IsBoundedUnder (· ≥ ·) atTop g := ⟨-C, hg.mono fun _ hx ↦ (abs_le.mp hx).1⟩
  have hg₂ : IsBoundedUnder (· ≤ ·) atTop g := ⟨C, hg.mono fun _ hx ↦ (abs_le.mp hx).2⟩
  obtain ⟨S, hSg, hS⟩ := exists_seq_tendsto_liminf (u := g) hg₂.isCoboundedUnder_ge hg₁
  let T (n : ℕ) := max 2 (S n)
  have heq : S =ᶠ[atTop] T := (hS.eventually_ge_atTop 2).mono fun n hn ↦ (max_eq_right hn).symm
  have hT := hS.congr' heq
  have hT₁ (n : ℕ) : 1 < T n := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨T, hT, hT₁, ?_⟩
  have hTg : Tendsto (fun n ↦ g (T n)) atTop (𝓝 (lowerMean f)) :=
    hSg.congr' (heq.mono fun _ hn ↦ congrArg g hn)
  have hD : Tendsto (fun n ↦ T n - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hT
  have hratio : Tendsto (fun n ↦ 1 + 1 / (T n - 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hD.const_div_atTop 1)
  convert hTg.mul hratio using 1
  · ext n
    have hn := hT₁ n
    dsimp [g]
    field_simp
    ring
  · simp

private theorem occupation_compact_limit {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {C : ℝ} (hb : ∀ t ≥ (1 : ℝ), |f t| ≤ C) :
    ∃ (T : ℕ → ℝ) (ν : ProbabilityMeasure ℝ) (hT₁ : ∀ n, 1 < T n),
      Tendsto T atTop atTop ∧ Tendsto (fun n ↦ occupation hf (hT₁ n)) atTop (𝓝 ν) ∧
      (∫ s, s ∂(ν : Measure ℝ)) = lowerMean f := by
  obtain ⟨S, hS, hS₁, hmean⟩ := exists_occupation_mean hb
  have hK : IsCompact {μ : ProbabilityMeasure ℝ | μ (Icc (-C) C)ᶜ = 0} := by
    simpa using (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ ↦ 0) (K := fun _ ↦ Icc (-C) C) tendsto_const_nhds (fun _ ↦ isCompact_Icc)
      (Or.inl inferInstance))
  have hKocc (n : ℕ) :
      occupation hf (hS₁ n) ∈ {μ : ProbabilityMeasure ℝ | μ (Icc (-C) C)ᶜ = 0} := by
    change ((occupation hf (hS₁ n) : Measure ℝ) (Icc (-C) C)ᶜ).toNNReal = 0
    have hempty : f ⁻¹' (Icc (-C) C)ᶜ ∩ Ioc 1 (S n) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro t ⟨ht, ht'⟩
      exact ht (abs_le.mp (hb t ht'.1.le))
    rw [occupation_apply hf (hS₁ n) isClosed_Icc.isOpen_compl.measurableSet, hempty, measure_empty,
      mul_zero, ENNReal.toNNReal_zero]
  obtain ⟨ν, hνK, j, hj, hw⟩ := hK.tendsto_subseq hKocc
  refine ⟨S ∘ j, ν, fun n ↦ hS₁ (j n), hS.comp hj.tendsto_atTop, hw, ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 1 le_rfl)
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ max (-C) (min C x))
    (continuous_const.max (continuous_const.min continuous_id)) C fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclip {x : ℝ} (hx : x ∈ Icc (-C) C) : φ x = x := by
    change max (-C) (min C x) = x
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hνK' : (ν : Measure ℝ) (Icc (-C) C)ᶜ = 0 := by
    change ((ν : Measure ℝ) (Icc (-C) C)ᶜ).toNNReal = 0 at hνK
    rw [← ENNReal.coe_toNNReal (measure_ne_top _ _), hνK, ENNReal.coe_zero]
  have hνae : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc (-C) C := by
    rw [ae_iff]
    exact hνK'
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
  have hrew (n : ℕ) : (∫ x, φ x ∂(occupation hf (hS₁ (j n)) : Measure ℝ)) =
      (∫ t in (1 : ℝ)..S (j n), f t) / (S (j n) - 1) := by
    rw [integral_occupation, intervalIntegral.integral_of_le (hS₁ (j n)).le,
      intervalIntegral.integral_of_le (hS₁ (j n)).le]
    congr 1
    apply integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    exact hclip (abs_le.mp (hb t ht.1.le))
  rw [← integral_congr_ae (hνae.mono fun _ hx ↦ hclip hx)]
  exact tendsto_nhds_unique (htest.congr fun n ↦ hrew n) (hmean.comp hj.tendsto_atTop)

/-- Trim a fixed length from the ends so every translate lies inside the occupation interval.
Used in `sec:mean`. -/
private theorem shifted_cover_length {f : ℝ → ℝ} {k : ℕ} (a b : Fin k → ℝ)
    {A M T : ℝ} (hM : 1 ≤ M) (hA : ∀ i, |a i| ≤ A) (hMT : M + A ≤ T - A)
    (hcover : ∀ t ≥ M, ∃ i, b i ≤ f (t + a i)) (hA₀ : 0 ≤ A) :
    T - A - (M + A) ≤ ∑ i : Fin k, volume.real (f ⁻¹' Ici (b i) ∩ Ioc 1 T) := by
  let I := Ioc (M + A) (T - A)
  let E (i : Fin k) := (fun t ↦ f (t + a i)) ⁻¹' Ici (b i)
  have hsubset : I ⊆ ⋃ i, E i := by
    intro t ht
    obtain ⟨i, hi⟩ := hcover t (by linarith [ht.1])
    exact mem_iUnion.2 ⟨i, hi⟩
  have htotal : (volume.restrict I).real univ = T - A - (M + A) := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact Real.volume_real_Ioc_of_le hMT
  rw [← htotal]
  calc
    _ = (volume.restrict I).real (⋃ i, E i) := by
      rw [Measure.real, Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Measure.restrict_apply' (show MeasurableSet I from measurableSet_Ioc),
        inter_eq_right.mpr hsubset]
    _ ≤ ∑ i, (volume.restrict I).real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
      let U := f ⁻¹' Ici (b i) ∩ Ioc 1 T
      have htrans : E i ∩ I ⊆ (fun t ↦ t + a i) ⁻¹' U := by
        rintro t ⟨ht, ht'⟩
        exact ⟨ht, by
          have hlo := (abs_le.mp (hA i)).1
          have hhi := (abs_le.mp (hA i)).2
          exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩
      have hshift := measure_preimage_add_right (volume : Measure ℝ) (a i) U
      rw [Measure.real, Measure.restrict_apply' (show MeasurableSet I from measurableSet_Ioc)]
      change volume.real (E i ∩ I) ≤ volume.real U
      have hfin : volume ((fun t ↦ t + a i) ⁻¹' U) ≠ ⊤ := by
        rw [hshift]
        exact ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono inter_subset_right)
      exact (measureReal_mono htrans hfin).trans_eq (congrArg ENNReal.toReal hshift)

private theorem occupation_shifted_cover {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hT₁ : ∀ n, 1 < T n) {ν : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun n ↦ occupation hf (hT₁ n)) atTop (𝓝 ν))
    {k : ℕ} (a b : Fin k → ℝ) (hcover : ∀ᶠ t in atTop, ∃ i, b i ≤ f (t + a i)) :
    1 ≤ ∑ i : Fin k, (ν : Measure ℝ).real (Ici (b i)) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hcover
  let M := max 1 M₀
  let A := ∑ i, |a i|
  have hM : 1 ≤ M := le_max_left ..
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ abs_nonneg (a i)
  have hA (i : Fin k) : |a i| ≤ A :=
    Finset.single_le_sum (f := fun j ↦ |a j|) (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)
  let length (n : ℕ) := (T n - A - (M + A)) / (T n - 1)
  have hlength : Tendsto length atTop (𝓝 1) := by
    have hD : Tendsto (fun n ↦ T n - 1) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hT
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hD.const_div_atTop (1 - A - (M + A)))
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    dsimp [length]
    have hn := hT₁ n
    field_simp
    ring
  have hsum : ∀ᶠ n in atTop,
      length n ≤ ∑ i : Fin k, (occupation hf (hT₁ n) : Measure ℝ).real (Ici (b i)) :=
    (hT.eventually_ge_atTop (M + A + A)).mono fun n hn ↦ by
      simp only [length, occupation_real hf (hT₁ n) measurableSet_Ici, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (shifted_cover_length a b hM hA (by linarith)
          (fun t ht ↦ hM₀ t ((le_max_right 1 M₀).trans ht)) hA₀) (sub_pos.mpr (hT₁ n)).le
  have hclosed (i : Fin k) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, (occupation hf (hT₁ n) : Measure ℝ).real (Ici (b i)) ≤
        (ν : Measure ℝ).real (Ici (b i)) + ε := by
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw
      (F := Ici (b i)) isClosed_Ici
    have hlt : (ν : Measure ℝ) (Ici (b i)) <
        ENNReal.ofReal ((ν : Measure ℝ).real (Ici (b i)) + ε) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 (lt_add_of_pos_right _ hε)
    exact (eventually_lt_of_limsup_lt (hlim.trans_lt hlt)).mono fun _ hn ↦
      (ENNReal.toReal_lt_of_lt_ofReal hn).le
  have hεsum {ε : ℝ} (hε : 0 < ε) :
      1 ≤ ∑ i : Fin k, ((ν : Measure ℝ).real (Ici (b i)) + ε) := by
    refine le_of_tendsto hlength (hsum.mp ((eventually_all.2 fun i ↦ hclosed i ε hε).mono ?_))
    exact fun n hn h ↦ h.trans (Finset.sum_le_sum fun i _ ↦ hn i)
  have hlim : Tendsto (fun ε : ℝ ↦ ∑ i : Fin k, ((ν : Measure ℝ).real (Ici (b i)) + ε))
      (𝓝[>] 0) (𝓝 (∑ i : Fin k, (ν : Measure ℝ).real (Ici (b i)))) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [add_zero] using tendsto_const_nhds.add hid
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun _ h ↦ hεsum h)

/-- Decreasing closed tails retain their mass at the endpoint, including atoms.
Used in `sec:mean`. -/
theorem tendsto_closed_tail (ν : Measure ℝ) [IsFiniteMeasure ν] (b : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ν.real (Ici (b - ξ))) (𝓝[>] 0) (𝓝 (ν.real (Ici b))) := by
  have heq : (⋂ ξ > (0 : ℝ), Ici (b - ξ)) = Ici b := by
    ext x
    simp only [mem_iInter, mem_Ici]
    constructor
    · intro h
      by_contra! hlt
      have := h ((b - x) / 2) (by linarith)
      linarith
    · intro h ξ hξ
      linarith
  have hlim := tendsto_measure_biInter_gt (μ := ν) (a := (0 : ℝ))
    (s := fun ξ ↦ Ici (b - ξ)) (fun _ _ ↦ measurableSet_Ici.nullMeasurableSet)
    (fun _ _ _ hij ↦ Ici_subset_Ici.mpr (sub_le_sub_left hij _))
    ⟨1, zero_lt_one, measure_ne_top _ _⟩
  rw [heq] at hlim
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim

/-- Occupation limits for a bounded rate and finitely many fixed translates (`sec:mean`). -/
@[blueprint "lem_distribution_tests"]
theorem distributionTests (f : ℝ → ℝ) (hf : AEMeasurable f volume)
    (hb : ∃ C : ℝ, ∀ t ≥ (1 : ℝ), |f t| ≤ C) :
    (∃ (T : ℕ → ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν ∧ Tendsto T atTop atTop ∧
      (∀ n, 1 < T n) ∧
      (∀ φ : ℝ →ᵇ ℝ, Tendsto
          (fun n ↦ (∫ t in (1 : ℝ)..T n, φ (f t)) / (T n - 1)) atTop (𝓝 (∫ s, φ s ∂ν))) ∧
      ν (Icc (liminf f atTop) (limsup f atTop))ᶜ = 0 ∧ (∫ s, s ∂ν) = lowerMean f) ∧
    ∀ (T : ℕ → ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν → Tendsto T atTop atTop →
      (∀ n, 1 < T n) →
      (∀ φ : ℝ →ᵇ ℝ, Tendsto
          (fun n ↦ (∫ t in (1 : ℝ)..T n, φ (f t)) / (T n - 1)) atTop (𝓝 (∫ s, φ s ∂ν))) →
      ν (Icc (liminf f atTop) (limsup f atTop))ᶜ = 0 ∧
        ∀ (k : ℕ) (a b : Fin k → ℝ),
          (∀ ξ > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∃ i, b i - ξ ≤ f (t + a i)) →
            1 ≤ ∑ i : Fin k, ν.real (Ici (b i)) := by
  obtain ⟨C, hC⟩ := hb
  constructor
  · obtain ⟨T, ν, hT₁, hT, hw, hmean⟩ := occupation_compact_limit hf hC
    refine ⟨T, ν, inferInstance, hT, hT₁, ?_, occupation_support hf hC hT hT₁ hw, hmean⟩
    intro φ
    simpa only [integral_occupation hf (hT₁ _) φ] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ)
  · intro T ν hν hT hT₁ htests
    let ν' : ProbabilityMeasure ℝ := ⟨ν, hν⟩
    have hw : Tendsto (fun n ↦ occupation hf (hT₁ n)) atTop (𝓝 ν') :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ ↦ by
        simp only [integral_occupation hf (hT₁ _) φ]
        exact htests φ
    refine ⟨occupation_support hf hC hT hT₁ hw, ?_⟩
    intro k a b hcover
    have hlim : Tendsto (fun ξ : ℝ ↦ ∑ i : Fin k, ν.real (Ici (b i - ξ))) (𝓝[>] 0)
        (𝓝 (∑ i : Fin k, ν.real (Ici (b i)))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_closed_tail ν (b i)
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ξ hξ ↦
      occupation_shifted_cover hf hT hT₁ hw a (fun i ↦ b i - ξ) (hcover ξ hξ))


/-- Splitting off an initial segment of the occupation interval costs its length. -/
private theorem measureReal_split_left (S : Set ℝ) {M T : ℝ} (hM : 1 ≤ M) :
    volume.real (S ∩ Ioc 1 T) ≤ volume.real (S ∩ Ioc M T) + (M - 1) := by
  have hsub : S ∩ Ioc 1 T ⊆ (S ∩ Ioc M T) ∪ Ioc 1 M := by
    rintro t ⟨hS, h1, h2⟩
    by_cases hlt : M < t
    · exact Or.inl ⟨hS, hlt, h2⟩
    · exact Or.inr ⟨h1, le_of_not_gt hlt⟩
  have hfin : volume (S ∩ Ioc M T) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono inter_subset_right)
  have hle : volume (S ∩ Ioc 1 T) ≤ volume (S ∩ Ioc M T) + ENNReal.ofReal (M - 1) :=
    calc volume (S ∩ Ioc 1 T) ≤ volume ((S ∩ Ioc M T) ∪ Ioc 1 M) := measure_mono hsub
      _ ≤ volume (S ∩ Ioc M T) + volume (Ioc 1 M) := measure_union_le _ _
      _ = volume (S ∩ Ioc M T) + ENNReal.ofReal (M - 1) := by rw [Real.volume_Ioc]
  have hsum : volume (S ∩ Ioc M T) + ENNReal.ofReal (M - 1) ≠ ⊤ := by
    simp [hfin, ENNReal.add_eq_top]
  have := ENNReal.toReal_mono hsum hle
  rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ M - 1)] at this

/-- Extending the occupation interval to the right by a fixed amount costs that amount. -/
private theorem measureReal_split_right (S : Set ℝ) {M T a : ℝ} (hM : 1 < M) (ha : 0 ≤ a) :
    volume.real (S ∩ Icc M (T + a)) ≤ volume.real (S ∩ Ioc 1 T) + a := by
  have hsub : S ∩ Icc M (T + a) ⊆ (S ∩ Ioc 1 T) ∪ Ioc T (T + a) := by
    rintro t ⟨hS, h1, h2⟩
    by_cases hlt : T < t
    · exact Or.inr ⟨hlt, h2⟩
    · exact Or.inl ⟨hS, by linarith, le_of_not_gt hlt⟩
  have hfin : volume (S ∩ Ioc 1 T) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono inter_subset_right)
  have hle : volume (S ∩ Icc M (T + a)) ≤ volume (S ∩ Ioc 1 T) + ENNReal.ofReal a :=
    calc volume (S ∩ Icc M (T + a)) ≤ volume ((S ∩ Ioc 1 T) ∪ Ioc T (T + a)) := measure_mono hsub
      _ ≤ volume (S ∩ Ioc 1 T) + volume (Ioc T (T + a)) := measure_union_le _ _
      _ = volume (S ∩ Ioc 1 T) + ENNReal.ofReal a := by rw [Real.volume_Ioc, add_sub_cancel_left]
  have hsum : volume (S ∩ Ioc 1 T) + ENNReal.ofReal a ≠ ⊤ := by
    simp [hfin, ENNReal.add_eq_top]
  have := ENNReal.toReal_mono hsum hle
  rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha] at this

/-- The covering test for a single fixed translate.  If almost every large `t` below the
level `x` either lands above the level `B` after the translation by `a`, or else is such
that `t + a` is the right endpoint of an interval on which `{f ≥ B}` has density at least
`κ`, then `lem:cover` bounds the lower tail of a weak occupation limit by the upper one.
Used in `eq:tail2` and `eq:tail3`. -/
private theorem occupation_translate_cover {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hT₁ : ∀ n, 1 < T n) {ν : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun n ↦ occupation hf (hT₁ n)) atTop (𝓝 ν))
    {x B κ a : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1) (ha : 0 < a)
    (hcover : ∀ᶠ t in atTop, f t < x →
      B ≤ f (t + a) ∨ ∃ w ∈ Ico t (t + a),
        κ * (t + a - w) ≤ volume.real (f ⁻¹' Ici B ∩ Icc w (t + a))) :
    (ν : Measure ℝ).real (Iio x) ≤ (ν : Measure ℝ).real (Ici B) / κ := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hcover
  set M := max 2 M₀ with hMdef
  have hM2 : (2 : ℝ) ≤ M := le_max_left _ _
  have hMM₀ : M₀ ≤ M := le_max_right _ _
  have hEnull : NullMeasurableSet (f ⁻¹' Ici B) volume :=
    hf.nullMeasurableSet_preimage measurableSet_Ici
  -- The covering lemma applied on the window `[M, T n + a]`.
  have hkey : ∀ n, M ≤ T n → volume.real (f ⁻¹' Iio x ∩ Ioc M (T n))
      ≤ volume.real (f ⁻¹' Ici B ∩ Icc M (T n + a)) / κ := by
    intro n hMT
    set E := f ⁻¹' Ici B ∩ Icc M (T n + a) with hEdef
    set Y := (fun t ↦ t + a) '' (f ⁻¹' Iio x ∩ Ioc M (T n)) with hYdef
    have hE : NullMeasurableSet E volume := hEnull.inter nullMeasurableSet_Icc
    have hbd : Bornology.IsBounded E :=
      (Metric.isBounded_Icc M (T n + a)).subset inter_subset_right
    have hY : ∀ y ∈ Y, y ∈ E ∨ ∃ w < y, κ * (y - w) ≤ volume.real (E ∩ Icc w y) := by
      rintro y ⟨t, ⟨hft, ht⟩, rfl⟩
      rcases hM₀ t (hMM₀.trans ht.1.le) hft with hin | ⟨w, hw', hge⟩
      · exact Or.inl ⟨hin, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      · refine Or.inr ⟨w, hw'.2, ?_⟩
        have hwin : Icc w (t + a) ⊆ Icc M (T n + a) :=
          Icc_subset_Icc (le_trans ht.1.le hw'.1) (by linarith [ht.2])
        have hsub : E ∩ Icc w (t + a) = f ⁻¹' Ici B ∩ Icc w (t + a) := by
          rw [hEdef, inter_assoc, inter_eq_right.mpr hwin]
        rw [hsub]
        exact hge
    have hcov := cover_measure_le E hE hbd Y κ hκ hκ' hY
    have hYvol : volume Y = volume (f ⁻¹' Iio x ∩ Ioc M (T n)) := by
      rw [hYdef, Set.image_add_right]
      exact measure_preimage_add_right volume (-a) _
    rw [hYvol] at hcov
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcov
  -- Transfer to the normalized occupation measures.
  have hocc : ∀ n, M + a ≤ T n →
      (occupation hf (hT₁ n) : Measure ℝ).real (Iio x) ≤
        (occupation hf (hT₁ n) : Measure ℝ).real (Ici B) / κ
          + a / (κ * (T n - 1)) + (M - 1) / (T n - 1) := by
    intro n hMT
    have hTn : (0 : ℝ) < T n - 1 := sub_pos.mpr (hT₁ n)
    have h1 := measureReal_split_left (f ⁻¹' Iio x) (T := T n) (le_trans one_le_two hM2)
    have h2 := measureReal_split_right (f ⁻¹' Ici B) (T := T n) (a := a)
      (lt_of_lt_of_le one_lt_two hM2) ha.le
    have h3 := hkey n (by linarith)
    have hchain : volume.real (f ⁻¹' Iio x ∩ Ioc 1 (T n))
        ≤ (volume.real (f ⁻¹' Ici B ∩ Ioc 1 (T n)) + a) / κ + (M - 1) := by
      have hdiv : volume.real (f ⁻¹' Ici B ∩ Icc M (T n + a)) / κ
          ≤ (volume.real (f ⁻¹' Ici B ∩ Ioc 1 (T n)) + a) / κ := by gcongr
      linarith
    rw [occupation_real hf (hT₁ n) measurableSet_Iio,
      occupation_real hf (hT₁ n) measurableSet_Ici]
    rw [div_le_iff₀ hTn]
    have hexp : ((volume.real (f ⁻¹' Ici B ∩ Ioc 1 (T n)) / (T n - 1) / κ
        + a / (κ * (T n - 1)) + (M - 1) / (T n - 1))) * (T n - 1)
        = (volume.real (f ⁻¹' Ici B ∩ Ioc 1 (T n)) + a) / κ + (M - 1) := by
      field_simp
    rw [hexp]
    exact hchain
  -- Let `ε` decrease to zero.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hclosed : ∀ᶠ n in atTop, (occupation hf (hT₁ n) : Measure ℝ).real (Ici B) ≤
      (ν : Measure ℝ).real (Ici B) + κ * ε / 4 := by
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw
      (F := Ici B) isClosed_Ici
    have hlt : (ν : Measure ℝ) (Ici B) <
        ENNReal.ofReal ((ν : Measure ℝ).real (Ici B) + κ * ε / 4) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 (by
        have heq : ((ν : Measure ℝ) (Ici B)).toReal = (ν : Measure ℝ).real (Ici B) := rfl
        rw [heq]
        have : 0 < κ * ε / 4 := by positivity
        linarith)
    exact (eventually_lt_of_limsup_lt (hlim.trans_lt hlt)).mono fun _ hn ↦
      (ENNReal.toReal_lt_of_lt_ofReal hn).le
  have hopen : ∀ᶠ n in atTop, (ν : Measure ℝ).real (Iio x) - ε / 4 ≤
      (occupation hf (hT₁ n) : Measure ℝ).real (Iio x) := by
    rcases le_or_gt ((ν : Measure ℝ).real (Iio x) - ε / 4) 0 with hneg | hpos
    · exact Eventually.of_forall fun n ↦ hneg.trans measureReal_nonneg
    · have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw
        (G := Iio x) isOpen_Iio
      have hlt : ENNReal.ofReal ((ν : Measure ℝ).real (Iio x) - ε / 4)
          < (ν : Measure ℝ) (Iio x) := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal hpos.le (measure_ne_top _ _)]
        have heq : ((ν : Measure ℝ) (Iio x)).toReal = (ν : Measure ℝ).real (Iio x) := rfl
        rw [heq]
        linarith
      exact (eventually_lt_of_lt_liminf (hlt.trans_le hlim)).mono fun n hn ↦
        le_of_lt ((ENNReal.ofReal_lt_iff_lt_toReal hpos.le (measure_ne_top _ _)).mp hn)
  have hsmall : ∀ᶠ n in atTop, a / (κ * (T n - 1)) ≤ ε / 4 ∧ (M - 1) / (T n - 1) ≤ ε / 4 := by
    filter_upwards [hT.eventually_ge_atTop (1 + max (4 * a / (κ * ε)) (4 * (M - 1) / ε))] with n hn
    have hTn : (0 : ℝ) < T n - 1 := sub_pos.mpr (hT₁ n)
    have hb1 : 4 * a / (κ * ε) ≤ T n - 1 := by
      have := le_max_left (4 * a / (κ * ε)) (4 * (M - 1) / ε)
      linarith
    have hb2 : 4 * (M - 1) / ε ≤ T n - 1 := by
      have := le_max_right (4 * a / (κ * ε)) (4 * (M - 1) / ε)
      linarith
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < κ * ε)] at hb1
      nlinarith
    · rw [div_le_div_iff₀ hTn (by norm_num : (0 : ℝ) < 4)]
      rw [div_le_iff₀ hε] at hb2
      nlinarith
  obtain ⟨n, hn⟩ := ((hclosed.and hopen).and (hsmall.and
    (hT.eventually_ge_atTop (M + a)))).exists
  obtain ⟨⟨hc, ho⟩, ⟨hs1, hs2⟩, hMT⟩ := hn
  have hmain := hocc n hMT
  have hdiv : (occupation hf (hT₁ n) : Measure ℝ).real (Ici B) / κ ≤
      ((ν : Measure ℝ).real (Ici B) + κ * ε / 4) / κ := by gcongr
  have hexp : ((ν : Measure ℝ).real (Ici B) + κ * ε / 4) / κ
      = (ν : Measure ℝ).real (Ici B) / κ + ε / 4 := by
    field_simp
  rw [hexp] at hdiv
  linarith

/-- The covering test of `lem:cover`, for an arbitrary weak occupation limit.  Used in
`eq:tail2` and `eq:tail3` of §10.5. -/
@[blueprint "lem_translate_cover_test"]
theorem translateCoverTest (f : ℝ → ℝ) (hf : AEMeasurable f volume)
    (T : ℕ → ℝ) (ν : Measure ℝ) [hν : IsProbabilityMeasure ν] (hT : Tendsto T atTop atTop)
    (hT₁ : ∀ n, 1 < T n)
    (hweak : ∀ φ : ℝ →ᵇ ℝ, Tendsto
        (fun n ↦ (∫ t in (1 : ℝ)..T n, φ (f t)) / (T n - 1)) atTop (𝓝 (∫ s, φ s ∂ν)))
    {x B κ a : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1) (ha : 0 < a)
    (hcover : ∀ᶠ t in atTop, f t < x →
      B ≤ f (t + a) ∨ ∃ w ∈ Ico t (t + a),
        κ * (t + a - w) ≤ volume.real (f ⁻¹' Ici B ∩ Icc w (t + a))) :
    ν.real (Iio x) ≤ ν.real (Ici B) / κ := by
  let ν' : ProbabilityMeasure ℝ := ⟨ν, hν⟩
  have hw : Tendsto (fun n ↦ occupation hf (hT₁ n)) atTop (𝓝 ν') :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ ↦ by
      simp only [integral_occupation hf (hT₁ _) φ]
      exact hweak φ
  exact occupation_translate_cover hf hT hT₁ hw hκ hκ' ha hcover

end PartitionParityEtaPowers.Exponents
