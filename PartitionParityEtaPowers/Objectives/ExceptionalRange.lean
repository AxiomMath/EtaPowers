/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Basic
import PartitionParityEtaPowers.Inputs.Field
import PartitionParityEtaPowers.Trace.Field.DyadicFrobeniusCount
import PartitionParityEtaPowers.Trace.Field.DyadicLi
import PartitionParityEtaPowers.Trace.Field.EffectiveRelative
import PartitionParityEtaPowers.Trace.Field.RelativeRatio
import PartitionParityEtaPowers.Trace.Ray.QuadraticField
import PartitionParityEtaPowers.Trace.RayClass.Event
import PartitionParityEtaPowers.Trace.RayClass.GoverningField
import PartitionParityEtaPowers.Trace.RayClass.PrimeLaw
import PartitionParityEtaPowers.Trace.RayClass.ScalarGroup

/-!
# Exceptional Range

The statement of manuscript result `cor:exceptionalrange`.
-/

public section

open Filter
open scoped NumberField Topology

namespace PartitionParityEtaPowers

open Trace

open Classical in
/-- `cor:exceptionalrange`: the dyadic ideal count is twice the event count on rational primes,
with both endpoints included. -/
private theorem exceptionalRange_dyadic_count (hCube : Inputs.EtaJacobiCube) (k : ℕ) (hk : 3 ≤ k)
    (B : IntermediateField RayField (SeparableClosure RayField)) [NumberField B]
    [IsGalois RayField B] (artin : RayScalarGroup k ≃* (B ≃ₐ[RayField] B))
    (hArtin : RayArtinLaw k B artin) (E : Set (Fin (etaL k / 2) → ZMod 2))
    (Y : ℝ) (hY : 3 < Y) :
    dyadicFrobeniusCount RayField B (artin '' rayEventClasses k E) Y =
      2 * ((etaPrimesInInterval Y 11).filter fun p ↦ etaExceptionalEval k p ∈ E).card := by
  let W := Set.Icc Y (2 * Y)
  let D := artin '' rayEventClasses k E
  have htwice := rayIdealToPrime hCube k hk B artin hArtin E W
    ⟨2 * Y, fun _ h ↦ h.2⟩ (fun _ h ↦ hY.trans_le h.1)
  have hideal : dyadicFrobeniusCount RayField B D Y = Nat.card {P : Ideal (𝓞 RayField) //
      (P.absNorm : ℝ) ∈ W ∧ Inputs.IsUnramifiedFrobeniusIn RayField B D P} := by
    unfold dyadicFrobeniusCount
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_comm)
  rw [hideal, htwice]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  have hupper : 0 ≤ 2 * Y := by linarith
  simp only [W, etaPrimesInInterval, etaPrimesUpTo, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Nat.le_floor_iff hupper, Set.mem_Icc]
  tauto

/-- `cor:exceptionalrange`: the power-saving factor, before multiplying by the field degree. -/
private noncomputable def exceptionalRangeScale (a Y : ℝ) : ℝ :=
  Y ^ (-a) * Real.log Y ^ 2

/-- `cor:exceptionalrange`: every positive power saving dominates the squared logarithm. -/
private theorem exceptionalRange_scale_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (exceptionalRangeScale a) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 ha).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  rw [exceptionalRangeScale, Real.rpow_neg hY, Real.rpow_two, div_eq_mul_inv, mul_comm]

/-- `cor:exceptionalrange`: the window size `4^k` has square root `2L_k`. -/
private theorem exceptionalRange_sqrt (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt (↑(4 ^ k : ℕ) : ℝ) = 2 * (etaL k : ℝ) := by
  have htwo : 2 * etaL k = 2 ^ k := by
    rw [etaL, mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  have hsq : 4 ^ k = (2 * etaL k) ^ 2 := by
    rw [htwo, show (4 : ℕ) = 2 ^ 2 by decide, pow_right_comm]
  rw [hsq, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_sq (by positivity)]

/-- `cor:exceptionalrange`: in the main range the absolute degree of the governing field
is at most the dyadic cutoff. -/
private theorem exceptionalRange_degree {k : ℕ} (hk : 3 ≤ k) {Y : ℝ} (hY : 2304 ≤ Y)
    (ha : (↑(4 ^ k : ℕ) : ℝ) ≤ Y ^ (1 / 16 : ℝ)) : 96 * (etaL k : ℝ) ≤ Y := by
  have hY₀ : 0 ≤ Y := by linarith
  have hL := Real.sqrt_le_sqrt ha
  rw [exceptionalRange_sqrt k (by omega), Real.sqrt_eq_rpow, ← Real.rpow_mul hY₀,
    show (1 / 16 : ℝ) * (1 / 2) = 1 / 32 by norm_num] at hL
  have hpow : Y ^ (1 / 32 : ℝ) ≤ Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt : 48 ≤ Real.sqrt Y := by
    have ht := Real.sqrt_le_sqrt hY
    rwa [show (2304 : ℝ) = 48 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at ht
  calc
    _ = 48 * (2 * (etaL k : ℝ)) := by ring
    _ ≤ 48 * Real.sqrt Y := mul_le_mul_of_nonneg_left (hL.trans hpow) (by norm_num)
    _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    _ = Y := Real.mul_self_sqrt hY₀

open Classical in
/-- `cor:exceptionalrange`: effective Chebotarev over the quadratic base, expressed as an
estimate for twice the rational-prime count. -/
private theorem exceptionalRange_count_bound (hCube : Inputs.EtaJacobiCube)
    (hInput : Inputs.EffectiveChebotarev31Over32) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 3 ≤ k → ∀ (Y : ℝ), 3 < Y → 96 * (etaL k : ℝ) ≤ Y →
      ∀ E : Set (Fin (etaL k / 2) → ZMod 2),
        |2 * (((etaPrimesInInterval Y 11).filter fun p ↦ etaExceptionalEval k p ∈ E).card : ℝ) -
            etaCyclicProb k E / 4 * dyadicLi Y| ≤
          etaCyclicProb k E / 4 * dyadicLi Y *
            (c * (96 * (etaL k : ℝ)) * exceptionalRangeScale (1 / 32) Y) := by
  obtain ⟨c, hc, bound⟩ := effective_relative hInput ({2, 3} : Finset ℕ) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three)
  refine ⟨c, hc, ?_⟩
  intro k hk Y hY hdY E
  obtain ⟨B, hB, hg⟩ := rayGoverningField k hk
  let : NumberField B := hB
  obtain ⟨hBQ, hdeg, hram, hBK, a, hArtin⟩ := hg
  let D := a '' rayEventClasses k E
  have hdegR : (Module.finrank ℚ B : ℝ) = 96 * (etaL k : ℝ) := by exact_mod_cast hdeg
  have hcomm (σ τ : B ≃ₐ[RayField] B) : σ * τ = τ * σ := by
    obtain ⟨x, rfl⟩ := a.surjective σ
    obtain ⟨y, rfl⟩ := a.surjective τ
    simpa only [map_mul] using congrArg a (mul_comm x y)
  have hbound := bound RayField B (by
    intro p hp hpS
    exact hram p hp (fun h ↦ hpS (by simp [h])) (fun h ↦ hpS (by simp [h])))
    Y hY.le (hdegR.trans_le hdY) D (by
      intro σ hσ τ
      rwa [hcomm τ σ, mul_assoc, mul_inv_cancel, mul_one])
  have hmass : (Nat.card D : ℝ) / Nat.card (B ≃ₐ[RayField] B) = etaCyclicProb k E / 4 := by
    dsimp only [D]
    rw [Nat.card_image_of_injective a.injective, ← Nat.card_congr a.toEquiv]
    exact (rayEventMass k hk E).2.2
  rw [hmass, hdegR, exceptionalRange_dyadic_count hCube k hk B a hArtin E Y hY,
    Nat.cast_mul, Nat.cast_ofNat] at hbound
  convert hbound using 1
  unfold exceptionalRangeScale
  ring

/-- `cor:exceptionalrange`: the logarithmic integral on the dyadic interval is positive
at the cutoffs used for the ratio. -/
private theorem exceptionalRange_li_pos {Y : ℝ} (hY : 3 < Y) : 0 < dyadicLi Y := by
  by_contra! hbad
  have h := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) hbad)
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y))
  linarith [le_twice_dyadicLi_mul_log (show 2 ≤ Y by linarith)]

/-- `cor:exceptionalrange`: the cyclic law has uniform relative error
`O(√a Y^(-1/32) (log Y)^2)` up to `a ≤ Y^(1/16)`, tending uniformly to zero below
`Y^(1/16-ε)` for every fixed positive `ε`. -/
@[blueprint "thm_exceptionalrange"]
theorem etaExceptionalError_bounds
    (hJacobiCube : Inputs.EtaJacobiCube)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32) :
    (∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
      (etaPrimesInInterval Y 11).Nonempty ∧ ∀ k : ℕ, 3 ≤ k →
      let a : ℝ := ↑(4 ^ k : ℕ)
      a ≤ Y ^ (1 / 16 : ℝ) →
      ∀ E : Set (Fin (etaL k / 2) → ZMod 2), 0 < etaCyclicProb k E →
        etaExceptionalError k Y E ≤
          C * Real.sqrt a * Y ^ (-(1 / 32) : ℝ) * Real.log Y ^ 2 * etaCyclicProb k E) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
      ∀ k : ℕ, 3 ≤ k → (↑(4 ^ k : ℕ) : ℝ) ≤ Y ^ (1 / 16 - ε) →
      ∀ E : Set (Fin (etaL k / 2) → ZMod 2), 0 < etaCyclicProb k E →
        etaExceptionalError k Y E ≤ δ * etaCyclicProb k E) := by
  classical
  obtain ⟨c, hc, countBound⟩ := exceptionalRange_count_bound hJacobiCube hEffectiveChebotarev
  let d₀ (Y : ℝ) := c * 384 * exceptionalRangeScale (1 / 32) Y
  have hd₀ : Tendsto d₀ atTop (𝓝 0) := by
    simpa only [d₀, mul_zero] using
      (tendsto_const_nhds (x := c * 384)).mul
        (exceptionalRange_scale_tendsto_zero (a := 1 / 32) (by norm_num))
  obtain ⟨Yb, hYb⟩ := eventually_atTop.mp (hd₀.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))
  let Y₀ := max 2304 Yb
  have hY₀ : 2 ≤ Y₀ := (by norm_num : (2 : ℝ) ≤ 2304).trans (le_max_left _ _)
  let C := 192 * c
  have hC : 0 < C := by dsimp [C]; positivity
  have hfirst : ∀ Y ≥ Y₀, (etaPrimesInInterval Y 11).Nonempty ∧ ∀ k : ℕ, 3 ≤ k →
      (↑(4 ^ k : ℕ) : ℝ) ≤ Y ^ (1 / 16 : ℝ) →
      ∀ E : Set (Fin (etaL k / 2) → ZMod 2), 0 < etaCyclicProb k E →
        etaExceptionalError k Y E ≤
          C * Real.sqrt (↑(4 ^ k : ℕ) : ℝ) * Y ^ (-(1 / 32) : ℝ) * Real.log Y ^ 2 *
            etaCyclicProb k E := by
    intro Y hY
    have hYlarge : 2304 ≤ Y := (le_max_left _ _).trans hY
    have hY₃ : 3 < Y := by linarith
    have hJ := exceptionalRange_li_pos hY₃
    have hsmall : d₀ Y ≤ 1 / 2 := (hYb Y ((le_max_right _ _).trans hY)).le
    have hd₀pos : 0 ≤ d₀ Y := by unfold d₀ exceptionalRangeScale; positivity
    let n₀ := (etaPrimesInInterval Y 11).card
    -- The denominator uses the fixed ray field at k = 3, regardless of the numerator range.
    have hden := countBound 3 (by decide) Y hY₃ (by norm_num [etaL]; linarith) Set.univ
    have hfull : etaCyclicProb 3 Set.univ = 1 := by
      simp only [etaCyclicProb, etaSampleProb, Set.mem_univ, Finset.filter_true, Finset.card_range]
      norm_num [etaL]
    rw [hfull] at hden
    simp only [Set.mem_univ, Finset.filter_true] at hden
    have hden' : |2 * (n₀ : ℝ) - 1 / 4 * dyadicLi Y| ≤ 1 / 4 * dyadicLi Y * d₀ Y := by
      simpa only [n₀, d₀, show etaL 3 = 4 by decide, Nat.cast_ofNat,
        show (96 : ℝ) * 4 = 384 by norm_num] using hden
    have hpositive : 0 < 2 * (n₀ : ℝ) :=
      (relative_ratio (x := 0) (α := 0) (d₁ := 0) hJ (by norm_num) le_rfl le_rfl hd₀pos hsmall
        (by simp) hden').1
    have hcard : 0 < n₀ := by exact_mod_cast (show (0 : ℝ) < n₀ by linarith)
    refine ⟨Finset.card_pos.mp hcard, ?_⟩
    intro k hk ha E hE
    let ν := etaCyclicProb k E
    let n₁ := ((etaPrimesInInterval Y 11).filter fun p ↦ etaExceptionalEval k p ∈ E).card
    let g := exceptionalRangeScale (1 / 32) Y
    let d₁ := c * (96 * (etaL k : ℝ)) * g
    have hg : 0 ≤ g := by unfold g exceptionalRangeScale; positivity
    have hd₁ : 0 ≤ d₁ := by dsimp [d₁]; positivity
    have hnum : |2 * (n₁ : ℝ) - ν / 4 * dyadicLi Y| ≤ ν / 4 * dyadicLi Y * d₁ :=
      countBound k hk Y hY₃ (exceptionalRange_degree hk hYlarge ha) E
    have hnurel := (relative_ratio hJ (by norm_num) (div_nonneg hE.le (by norm_num)) hd₁ hd₀pos
      hsmall hnum hden').2
    rw [show (2 * (n₁ : ℝ)) / (2 * (n₀ : ℝ)) = (n₁ : ℝ) / n₀ by field_simp,
      show (ν / 4) / (1 / 4) = ν by ring] at hnurel
    change |(n₁ : ℝ) / n₀ - ν| ≤ _
    apply hnurel.trans
    have hL : (4 : ℝ) ≤ etaL k := by
      exact_mod_cast (show 4 ≤ etaL k by
        change (2 ^ 2 : ℕ) ≤ 2 ^ (k - 1)
        exact Nat.pow_le_pow_right (by decide) (by omega))
    have hscale : 2 * (d₁ + d₀ Y) ≤ C * Real.sqrt (↑(4 ^ k : ℕ) : ℝ) * g := by
      rw [exceptionalRange_sqrt k (by omega)]
      dsimp only [C, d₁, d₀, g]
      nlinarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ c * g by positivity)]
    simpa only [g, exceptionalRangeScale, mul_assoc] using
      mul_le_mul_of_nonneg_right hscale hE.le
  refine ⟨⟨C, hC, Y₀, hY₀, hfirst⟩, ?_⟩
  intro ε δ hε hδ
  have htail : Tendsto (fun Y ↦ C * exceptionalRangeScale (ε / 2) Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (exceptionalRange_scale_tendsto_zero (a := ε / 2) (by linarith))
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds hδ))
  refine ⟨max Y₀ Y₁, hY₀.trans (le_max_left _ _), ?_⟩
  intro Y hY k hk ha E hE
  have hYY₀ : Y₀ ≤ Y := (le_max_left _ _).trans hY
  have hY₂ : 2 ≤ Y := hY₀.trans hYY₀
  have hYpos : 0 < Y := by linarith
  have haMain : (↑(4 ^ k : ℕ) : ℝ) ≤ Y ^ (1 / 16 : ℝ) :=
    ha.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hpow : Real.sqrt (↑(4 ^ k : ℕ) : ℝ) * Y ^ (-(1 / 32) : ℝ) ≤ Y ^ (-(ε / 2)) := by
    calc
      _ ≤ Real.sqrt (Y ^ (1 / 16 - ε)) * Y ^ (-(1 / 32) : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
        congr 1
        ring
  calc
    etaExceptionalError k Y E ≤
        C * Real.sqrt (↑(4 ^ k : ℕ) : ℝ) * Y ^ (-(1 / 32) : ℝ) * Real.log Y ^ 2 *
          etaCyclicProb k E := (hfirst Y hYY₀).2 k hk haMain E hE
    _ ≤ C * exceptionalRangeScale (ε / 2) Y * etaCyclicProb k E := by
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le)
        (sq_nonneg (Real.log Y))
      simpa only [exceptionalRangeScale, mul_assoc] using mul_le_mul_of_nonneg_right hp hE.le
    _ ≤ δ * etaCyclicProb k E :=
      mul_le_mul_of_nonneg_right (hY₁ Y ((le_max_right _ _).trans hY)).le hE.le

end PartitionParityEtaPowers
