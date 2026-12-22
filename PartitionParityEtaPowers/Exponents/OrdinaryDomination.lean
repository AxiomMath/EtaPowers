/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Init
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import PartitionParityEtaPowers.Common.ComparisonBounds
import PartitionParityEtaPowers.Common.CountMonotone
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Exponents.OrdinaryComparison
public import PartitionParityEtaPowers.RowObjects

/-! # Transfer from the unrestricted singleton to the ordinary counts -/

public section

namespace PartitionParityEtaPowers.Exponents

open Filter MeasureTheory Real Set
open scoped Topology

/-- The index map `m ↦ (m + 1) / 24` embeds each singleton parity class into the
corresponding ordinary parity class without increasing the cutoff. Used in `th:dilation`. -/
private theorem ordinaryParity_le (j : ZMod 2) (X : ℝ) :
    ordinaryComparison.parityCount j X ≤ partCount j X := by
  have hfinite : {n : ℕ | (n : ℝ) ≤ X ∧ (partitionNumber n : ZMod 2) = j}.Finite :=
    (finite_Iic ⌊X⌋₊).subset fun _ hn ↦ Nat.le_floor hn.1
  apply ncard_le_ncard_of_injOn (fun m : ℕ ↦ (m + 1) / 24) _ _ hfinite
  · rintro m ⟨hmX, ⟨hm, hd, _⟩, hp⟩
    change 24 ∣ m + 1 at hd
    change delta {1} (m : ℤ) = j at hp
    have hle : (m + 1) / 24 ≤ m := by omega
    have hd' : (24 : ℤ) ∣ (m : ℤ) + 1 := by exact_mod_cast hd
    have hindex : ((m : ℤ) + 1) / 24 = (↑((m + 1) / 24) : ℤ) := by
      rw [Int.natCast_div, Nat.cast_add, Nat.cast_one]
      rfl
    refine ⟨(Nat.cast_le.mpr hle : (((m + 1) / 24 : ℕ) : ℝ) ≤ m).trans hmX, ?_⟩
    have hvalid : (-1 : ℤ) ≤ m ∧ (24 : ℤ) ∣ (m : ℤ) + 1 := ⟨by omega, hd'⟩
    simp only [delta, Finset.sum_singleton, Nat.cast_one, one_mul, partCoeff,
      ite_eq_left hvalid] at hp
    rwa [hindex, Int.toNat_natCast] at hp
  · rintro m ⟨_, ⟨_, hm, _⟩, _⟩ n ⟨_, ⟨_, hn, _⟩, _⟩ heq
    change 24 ∣ m + 1 at hm
    change 24 ∣ n + 1 at hn
    change (m + 1) / 24 = (n + 1) / 24 at heq
    omega

/-- Inclusion preserves the lower logarithmic density of measurable cutoff sets.
Used in `th:dilation`. -/
theorem lowerLogDensity_le {E F : Set ℝ} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hEF : E ⊆ F) : lowerLogDensity E ≤ lowerLogDensity F := by
  let a := exp (exp 1)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (exp_pos _)
  let mass (S : Set ℝ) (T : ℝ) := (∫ X in S ∩ Icc a T, X⁻¹) / log T
  have hcompare {S U : Set ℝ} (hU : MeasurableSet U) (hSU : S ⊆ U) {T : ℝ} (hT : a ≤ T) :
      mass S T ≤ mass U T := by
    have hcont : ContinuousOn (fun X : ℝ ↦ X⁻¹) (Icc a T) :=
      continuousOn_id.inv₀ fun X hX ↦ (show 0 < X by linarith [hX.1]).ne'
    have hint : IntegrableOn (fun X : ℝ ↦ X⁻¹) (Icc a T) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hcont.intervalIntegrable_of_Icc hT)
    apply div_le_div_of_nonneg_right _ (log_pos (ha.trans_le hT)).le
    apply setIntegral_mono_set (hint.mono_set inter_subset_right)
    · exact ae_restrict_of_forall_mem (hU.inter measurableSet_Icc) fun X hX ↦
        inv_nonneg.mpr (by linarith [hX.2.1])
    · exact Eventually.of_forall fun _ hX ↦ ⟨hSU hX.1, hX.2⟩
  have hlow : ∀ᶠ T in atTop, 0 ≤ mass E T := by
    filter_upwards [eventually_ge_atTop a] with T hT
    exact div_nonneg (setIntegral_nonneg (hE.inter measurableSet_Icc)
      fun X hX ↦ inv_nonneg.mpr (by linarith [hX.2.1])) (log_pos (ha.trans_le hT)).le
  have hhigh : ∀ᶠ T in atTop, mass F T ≤ 1 := by
    filter_upwards [eventually_ge_atTop a] with T hT
    refine (hcompare MeasurableSet.univ (subset_univ F) hT).trans ?_
    have ha₀ : 0 < a := zero_lt_one.trans ha
    have hT₀ := ha₀.trans_le hT
    unfold mass
    rw [univ_inter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
      integral_inv_of_pos ha₀ hT₀, log_div hT₀.ne' ha₀.ne']
    exact (div_le_one (log_pos (ha.trans_le hT))).mpr (sub_le_self _ (log_pos ha).le)
  exact liminf_le_liminf
    ((eventually_ge_atTop a).mono fun _ hT ↦ hcompare hF hEF hT)
    (isBoundedUnder_of_eventually_ge hlow) (isCoboundedUnder_ge_of_eventually_le _ hhigh)

private theorem thresholdSet_measurable {H : ℝ → ℕ} (hH : Monotone H) (c : ℝ) :
    MeasurableSet {X | exp (exp 1) ≤ X ∧ goldenThreshold c X ≤ H X} := by
  have hcount : Monotone (fun X ↦ (H X : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr (hH h)
  have hthreshold : Measurable (goldenThreshold c) :=
    measurable_id.pow
      (measurable_const.sub (measurable_const.div (measurable_log.comp measurable_log)))
  exact measurableSet_Ici.inter (measurableSet_le hthreshold hcount.measurable)

/-- Under eventual domination and a polynomial upper bound, the crude estimate keeps the
lower exponents in the positive range where the reciprocal term is decreasing. Used in `eq:lim`. -/
private theorem transferExponentInequality {H K : ℝ → ℕ} (hcrude : CrudeCountBound H)
    (hHK : ∀ᶠ X in atTop, H X ≤ K X) (hK : ∀ᶠ X in atTop, (K X : ℝ) ≤ X ^ 2)
    (hineq : 1 / 2 + 1 / (4 * lowerExponent H) ≤ upperExponent H) :
    1 / 2 + 1 / (4 * lowerExponent K) ≤ upperExponent K := by
  obtain ⟨c, hc, Z₀, hZ₀, hcrude⟩ := hcrude
  have hpos : ∀ᶠ X in atTop, 0 < (H X : ℝ) := by
    filter_upwards [eventually_ge_atTop Z₀] with X hX
    have hX₀ : 0 < X := by linarith
    have hlog := log_pos (hZ₀.trans_le hX)
    exact (show 0 < c * X ^ (3 / 4 : ℝ) / log X ^ 4 by positivity).trans_le (hcrude X hX)
  have hExp : ∀ᶠ X in atTop, 0 ≤ exponentAt H X ∧ exponentAt H X ≤ exponentAt K X ∧
      exponentAt K X ≤ 2 := by
    filter_upwards [hpos, hHK, hK, eventually_ge_atTop Z₀] with X hHX hHKX hKX hX
    have hlog := log_pos (hZ₀.trans_le hX)
    have hHX₁ : (1 : ℝ) ≤ H X := by exact_mod_cast hHX
    have hHKX' : (H X : ℝ) ≤ K X := Nat.cast_le.mpr hHKX
    exact ⟨div_nonneg (log_nonneg hHX₁) hlog.le,
      div_le_div_of_nonneg_right (log_le_log hHX hHKX') hlog.le,
      (div_le_iff₀ hlog).mpr ((le_pow_iff_log_le (hHX.trans_le hHKX')
        (by linarith : 0 < X)).mp hKX)⟩
  have hlo := hExp.mono fun _ h ↦ h.1
  have hmid := hExp.mono fun _ h ↦ h.2.1
  have hhi := hExp.mono fun _ h ↦ h.2.2
  have hl : lowerExponent H ≤ lowerExponent K :=
    liminf_le_liminf hmid (isBoundedUnder_of_eventually_ge hlo)
      (isCoboundedUnder_ge_of_eventually_le _ hhi)
  have hu : upperExponent H ≤ upperExponent K :=
    limsup_le_limsup hmid (isCoboundedUnder_le_of_eventually_le _ hlo)
      (isBoundedUnder_of_eventually_le hhi)
  have hloglog : Tendsto (fun X : ℝ ↦ log (log X) / log X) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_atTop
    simpa [Function.comp_def] using h
  have hlim : Tendsto (fun X : ℝ ↦ 3 / 4 + (log c / log X - 4 * (log (log X) / log X)))
      atTop (𝓝 (3 / 4)) := by
    simpa using (tendsto_const_nhds (x := (3 / 4 : ℝ))).add
      ((tendsto_log_atTop.const_div_atTop (log c)).sub (hloglog.const_mul 4))
  have hmodel : ∀ᶠ X in atTop,
      3 / 4 + (log c / log X - 4 * (log (log X) / log X)) ≤ exponentAt H X := by
    filter_upwards [eventually_ge_atTop Z₀] with X hX
    have hX₀ : 0 < X := by linarith
    have hlog := log_pos (hZ₀.trans_le hX)
    have h := log_le_log (by positivity : 0 < c * X ^ (3 / 4 : ℝ) / log X ^ 4) (hcrude X hX)
    rw [log_div (by positivity) (by positivity), log_mul hc.ne' (by positivity),
      log_rpow hX₀, log_pow] at h
    apply (le_div_iff₀ hlog).mpr
    calc
      (3 / 4 + (log c / log X - 4 * (log (log X) / log X))) * log X =
          log c + 3 / 4 * log X - (4 : ℕ) * log (log X) := by field_simp; ring
      _ ≤ _ := h
  have hlower : 3 / 4 ≤ lowerExponent H := by
    apply (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _
      (hExp.mono fun _ h ↦ h.2.1.trans h.2.2)) (isBoundedUnder_of_eventually_ge hlo)).mpr
    intro y hy
    filter_upwards [hlim.eventually_const_lt hy, hmodel] with X h₁ h₂ using h₁.trans_le h₂
  have hH₀ : 0 < lowerExponent H := lt_of_lt_of_le (by norm_num) hlower
  have hanti := one_div_le_one_div_of_le (mul_pos (by norm_num : (0 : ℝ) < 4) hH₀)
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 4))
  exact (add_le_add_right hanti _).trans (hineq.trans hu)

/-- Transfer from the unrestricted singleton to the ordinary counts (`th:dilation`). -/
@[blueprint "lem_ordinary_domination"]
theorem ordinaryDomination :
    Monotone ordinaryComparison.count ∧
    (∀ X ≥ (1 : ℝ), (ordinaryComparison.count X : ℝ) ≤ X) ∧
    (∀ X ≥ (1 : ℝ), ordinaryComparison.count X ≤ smallerCount X) ∧
    (CrudeCountBound ordinaryComparison.count → CrudeCountBound smallerCount) ∧
    (∀ d : ℝ, CrudeCountBound ordinaryComparison.count →
      DilationBoundsWith d ordinaryComparison.count → DilationBoundsWith d smallerCount) ∧
    (∀ d : ℝ, ∀ c > (0 : ℝ),
      (∃ Z₀ : ℝ, ∀ Z ≥ Z₀, ∃ X ∈ Set.Icc Z (Z ^ (2 * goldenExponent)),
        goldenThreshold c X ≤ ordinaryComparison.count X) →
      d ≤ lowerLogDensity {X | Real.exp (Real.exp 1) ≤ X ∧
        goldenThreshold c X ≤ ordinaryComparison.count X} →
      (∃ Z₀ : ℝ, ∀ Z ≥ Z₀, ∃ X ∈ Set.Icc Z (Z ^ (2 * goldenExponent)),
        goldenThreshold c X ≤ smallerCount X) ∧
      d ≤ lowerLogDensity {X | Real.exp (Real.exp 1) ≤ X ∧
        goldenThreshold c X ≤ smallerCount X}) := by
  obtain ⟨hmon, hbound⟩ := comparisonCount_monotone_and_le.{0}.1 ordinaryComparison
  have hmon' : Monotone smallerCount :=
    fun _ _ hXY ↦ min_le_min (monotone_countUpTo _ hXY) (monotone_countUpTo _ hXY)
  have hle (X : ℝ) : ordinaryComparison.count X ≤ smallerCount X :=
    min_le_min (ordinaryParity_le 0 X) (ordinaryParity_le 1 X)
  have hcrudeTransfer (h : CrudeCountBound ordinaryComparison.count) :
      CrudeCountBound smallerCount := by
    obtain ⟨c, hc, Z₀, hZ₀, hbound⟩ := h
    exact ⟨c, hc, Z₀, hZ₀, fun X hX ↦ (hbound X hX).trans (Nat.cast_le.mpr (hle X))⟩
  have hwitness (d c : ℝ)
      (hinterval : ∃ Z₀ : ℝ, ∀ Z ≥ Z₀, ∃ X ∈ Icc Z (Z ^ (2 * goldenExponent)),
        goldenThreshold c X ≤ ordinaryComparison.count X)
      (hdensity : d ≤ lowerLogDensity {X | exp (exp 1) ≤ X ∧
        goldenThreshold c X ≤ ordinaryComparison.count X}) :
      (∃ Z₀ : ℝ, ∀ Z ≥ Z₀, ∃ X ∈ Icc Z (Z ^ (2 * goldenExponent)),
        goldenThreshold c X ≤ smallerCount X) ∧
      d ≤ lowerLogDensity {X | exp (exp 1) ≤ X ∧
        goldenThreshold c X ≤ smallerCount X} := by
    constructor
    · obtain ⟨Z₀, hZ₀⟩ := hinterval
      refine ⟨Z₀, fun Z hZ ↦ ?_⟩
      obtain ⟨X, hX, hthreshold⟩ := hZ₀ Z hZ
      exact ⟨X, hX, hthreshold.trans (Nat.cast_le.mpr (hle X))⟩
    · refine hdensity.trans (lowerLogDensity_le (thresholdSet_measurable hmon c)
        (thresholdSet_measurable hmon' c) ?_)
      exact fun X hX ↦ ⟨hX.1, hX.2.trans (Nat.cast_le.mpr (hle X))⟩
  refine ⟨hmon, fun X hX ↦ hbound X (zero_le_one.trans hX), fun X _ ↦ hle X,
    hcrudeTransfer, ?_, fun d c _ ↦ hwitness d c⟩
  rintro d hcrude ⟨hineq, c, hc, hinterval, hdensity⟩
  have hupper : ∀ᶠ X in atTop, (smallerCount X : ℝ) ≤ X ^ 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hpart : partCount 0 X ≤ ⌊X⌋₊ + 1 := by
      rw [← ncard_Iic_nat]
      exact ncard_le_ncard (fun _ hn ↦ Nat.le_floor hn.1) (finite_Iic _)
    have hcount : smallerCount X ≤ ⌊X⌋₊ + 1 := (min_le_left _ _).trans hpart
    have hX₀ : 0 ≤ X := by linarith
    calc
      (smallerCount X : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by exact_mod_cast hcount
      _ ≤ X + 1 := add_le_add_left (Nat.floor_le hX₀) _
      _ ≤ X ^ 2 := by nlinarith [mul_nonneg hX₀ (show 0 ≤ X - 2 by linarith)]
  exact ⟨transferExponentInequality hcrude (Eventually.of_forall hle) hupper hineq,
    c, hc, hwitness d c hinterval hdensity⟩

end PartitionParityEtaPowers.Exponents
