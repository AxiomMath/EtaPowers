/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Fixed
import Mathlib.Order.Filter.AtTopBot.Monoid
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Ideal.Over
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import PartitionParityEtaPowers.Common.FrobeniusCounts
import PartitionParityEtaPowers.Counts
import PartitionParityEtaPowers.ShiftObjects

/-! # Positive dyadic supply of a fixed Frobenius event -/

public section

open Filter
open scoped NumberField Topology

namespace PartitionParityEtaPowers.Rows

/-- Doubling the cutoff asymptotically doubles its prime-count normalization.
Used in `sec:seed`. -/
private theorem tendsto_dyadic_ratio :
    Tendsto (fun x : ℝ ↦ (2 * x / Real.log (2 * x)) / (x / Real.log x)) atTop (𝓝 2) := by
  have h := Real.tendsto_log_atTop.const_div_atTop (Real.log 2)
  have h' : Tendsto (fun x : ℝ ↦ 2 / (1 + Real.log 2 / Real.log x)) atTop (𝓝 2) := by
    simpa [Pi.div_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).div (h.const_add 1) (by norm_num)
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hl' := Real.log_pos (show 1 < 2 * x by linarith)
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hl' ⊢
  field_simp
  ring

/-- Passing from a fixed nonempty conjugation-stable event to the closed dyadic prime
sample in `sec:seed` costs at most one endpoint. -/
@[blueprint "lem_rows_dyadic_class_supply"]
theorem dyadic_supply_of_class (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (B : Set (E ≃ₐ[ℚ] E)) (hB : B.Nonempty) (hconj : ∀ σ ∈ B, ∀ τ, τ * σ * τ⁻¹ ∈ B)
    (A : ℕ → Prop) (he : ∀ᶠ p : ℕ in atTop, p.Prime → (A p ↔
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) ∧
        ∃ P : Ideal (𝓞 E), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧
          ∃ σ ∈ B, IsArithFrobAt ℤ σ P)) : HasDyadicPrimeSupply A := by
  classical
  let S (p : ℕ) : Prop := Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) ∧
    ∃ P : Ideal (𝓞 E), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧
      ∃ σ ∈ B, IsArithFrobAt ℤ σ P
  let d := (Nat.card B : ℝ) / Nat.card (E ≃ₐ[ℚ] E)
  have : Nonempty B := hB.to_subtype
  have hcB : 0 < Nat.card B := Nat.card_pos
  have hcG : 0 < Nat.card (E ≃ₐ[ℚ] E) := Nat.card_pos
  have hd : 0 < d := div_pos (by exact_mod_cast hcB) (by exact_mod_cast hcG)
  let cutoff (x : ℝ) := (Finset.Iic ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ S p
  let scale (x : ℝ) := x / Real.log x
  have hmem {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
      p ∈ cutoff x ↔ (p : ℝ) ≤ x ∧ p.Prime ∧ S p := by
    simp only [cutoff, Finset.mem_filter, Finset.mem_Iic, Nat.le_floor_iff hx]
  have hcard {x : ℝ} (hx : 0 ≤ x) : (cutoff x).card = countUpTo (fun p ↦ p.Prime ∧ S p) x := by
    rw [countUpTo, ← Set.ncard_coe_finset]
    congr 1
    ext p
    exact hmem hx p
  have hlim : Tendsto (fun x ↦ ((cutoff x).card : ℝ) / scale x) atTop (𝓝 d) := by
    -- The universes of the unused prime-ideal clause are immaterial here.
    apply (fixedField_frobenius_prime_counts.{_, 0, 0}.2 E B hconj).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [hcard hx]
  let gap (x : ℝ) := cutoff (2 * x) \ cutoff x
  have hgap : Tendsto (fun x ↦ ((gap x).card : ℝ) / scale x) atTop (𝓝 d) := by
    have hdouble : Tendsto (fun x : ℝ ↦ 2 * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have hdiff := ((hlim.comp hdouble).mul tendsto_dyadic_ratio).sub hlim
    rw [show d * 2 - d = d by ring] at hdiff
    apply hdiff.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    have hl' := Real.log_pos (show 1 < 2 * x by linarith)
    have hsub : cutoff x ⊆ cutoff (2 * x) := by
      intro p hp
      obtain ⟨hpx, hp, hS⟩ := (hmem hx₀.le p).mp hp
      exact (hmem (by positivity : 0 ≤ 2 * x) p).mpr ⟨hpx.trans (by linarith), hp, hS⟩
    dsimp [gap, scale]
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    field_simp
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp he
  have hcmp (x : ℝ) (hx : 1 < x) (hnx : (n₀ : ℝ) ≤ x) :
      (gap x).card ≤ (dyadicPrimes A x).card ∧
        (dyadicPrimes A x).card ≤ (gap x).card + 1 := by
    have hx₀ : 0 ≤ x := by linarith
    have hx₂ : 0 ≤ 2 * x := by positivity
    have hagree {p : ℕ} (hxp : x ≤ (p : ℝ)) (hp : p.Prime) : A p ↔ S p :=
      hn₀ p (by exact_mod_cast hnx.trans hxp) hp
    have hclosed (p : ℕ) : p ∈ dyadicPrimes A x ↔
        x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime ∧ A p := by
      simp only [dyadicPrimes, shiftIntervalPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
        Nat.le_floor_iff hx₂, and_assoc]
    have hopen (p : ℕ) : p ∈ gap x ↔ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime ∧ S p := by
      dsimp [gap]
      rw [Finset.mem_sdiff, hmem hx₂, hmem hx₀]
      exact ⟨fun ⟨⟨hhi, hp, hS⟩, hn⟩ ↦ ⟨lt_of_not_ge (fun h ↦ hn ⟨h, hp, hS⟩), hhi, hp, hS⟩,
        fun ⟨hlo, hhi, hp, hS⟩ ↦ ⟨⟨hhi, hp, hS⟩, fun h ↦ hlo.not_ge h.1⟩⟩
    have hsub : gap x ⊆ dyadicPrimes A x := by
      intro p hp
      obtain ⟨hlo, hhi, hp, hS⟩ := (hopen p).mp hp
      exact (hclosed p).mpr ⟨hlo.le, hhi, hp, (hagree hlo.le hp).mpr hS⟩
    -- The set difference between the closed and half-open counts contains only the lower endpoint.
    have hend {p : ℕ} (hp : p ∈ dyadicPrimes A x \ gap x) : (p : ℝ) = x := by
      obtain ⟨hp, hnot⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hlo, hhi, hp, hA⟩ := (hclosed p).mp hp
      exact (hlo.antisymm (le_of_not_gt fun hlt ↦
        hnot ((hopen p).mpr ⟨hlt, hhi, hp, (hagree hlo hp).mp hA⟩))).symm
    have hle : (dyadicPrimes A x \ gap x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      exact_mod_cast (hend hp).trans (hend hq).symm
    refine ⟨Finset.card_le_card hsub, ?_⟩
    rw [← Finset.card_sdiff_add_card_eq_card hsub]
    omega
  have hend : Tendsto (fun x : ℝ ↦ 1 / scale x) atTop (𝓝 0) := by
    simpa only [scale, one_div_div, one_mul, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hclosed : Tendsto (fun x ↦ ((dyadicPrimes A x).card : ℝ) / scale x) atTop (𝓝 d) := by
    have hupper : Tendsto (fun x ↦ ((gap x).card + 1 : ℝ) / scale x) atTop (𝓝 d) := by
      simpa only [add_div, add_zero] using hgap.add hend
    apply hgap.squeeze' hupper
    · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (n₀ : ℝ)] with x hx hnx
      have hl := Real.log_pos hx
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hcmp x hx hnx).1) (by positivity)
    · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (n₀ : ℝ)] with x hx hnx
      have hl := Real.log_pos hx
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hcmp x hx hnx).2) (by positivity)
  have hev : ∀ᶠ x : ℝ in atTop, 1 < x ∧ d / 2 < (dyadicPrimes A x).card / scale x ∧
      (dyadicPrimes A x).card / scale x < 2 * d := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hclosed.eventually_const_lt (show d / 2 < d by linarith),
      hclosed.eventually_lt_const (show d < 2 * d by linarith)] with x hx hlo hhi
    exact ⟨hx, hlo, hhi⟩
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨d / 2, by positivity, 2 * d, by positivity, max 2 X, by norm_num, ?_⟩
  intro x hx
  obtain ⟨hx₁, hlo, hhi⟩ := hX x ((le_max_right _ _).trans hx)
  have hlog := Real.log_pos hx₁
  have hscale : 0 < scale x := by dsimp [scale]; positivity
  rw [mul_div_assoc, mul_div_assoc]
  exact ⟨((lt_div_iff₀ hscale).mp hlo).le, ((div_lt_iff₀ hscale).mp hhi).le⟩

end PartitionParityEtaPowers.Rows
