/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Trace.Probability.FiniteCosetHaar
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import PartitionParityEtaPowers.Common.FrobeniusCounts
import PartitionParityEtaPowers.Trace.Probability.CosetHaarRefinement
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-! # Fixed-field Chebotarev as a coset Haar pushforward -/

public section

open Filter MeasureTheory
open scoped NumberField Topology

namespace PartitionParityEtaPowers.Trace

private lemma card_filter_le_add_exc {A : Type*} (s e : Finset A) (P Q : A → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, a ∉ e → P a → Q a) :
    (s.filter P).card ≤ (s.filter Q).card + e.card := by
  classical
  refine (Finset.card_le_card (t := s.filter Q ∪ e) ?_).trans (Finset.card_union_le _ _)
  intro a ha
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp ha
  by_cases he : a ∈ e
  · exact Finset.mem_union_right _ he
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h a he hp⟩)

private lemma floor_filter_limit (P Q : ℕ → Prop) [DecidablePred Q]
    (e : Finset ℕ) (he : ∀ p, p ∉ e → (P p ↔ Q p)) {c : ℝ}
    (hc : Tendsto (fun X : ℝ ↦ (countUpTo P X : ℝ) / (X / Real.log X)) atTop (𝓝 c)) :
    Tendsto (fun X : ℝ ↦ (((Finset.range (⌊X⌋₊ + 1)).filter Q).card : ℝ) / (X / Real.log X))
      atTop (𝓝 c) := by
  classical
  have hp (X : ℝ) (hX : 0 ≤ X) : countUpTo P X = ((Finset.range (⌊X⌋₊ + 1)).filter P).card := by
    rw [countUpTo, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [Nat.le_floor_iff hX]
  have hlim : Tendsto (fun X : ℝ ↦ (e.card : ℝ) / (X / Real.log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop TauCeti.Real.tendsto_div_log_atTop
  have hlo := hc.sub hlim
  have hhi := hc.add hlim
  simp only [sub_zero, add_zero] at hlo hhi
  have hpos' := TauCeti.Real.tendsto_div_log_atTop.eventually_gt_atTop 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop (0 : ℝ), hpos']
      with X hX hpos
    rw [← sub_div, hp X hX]
    apply div_le_div_of_nonneg_right _ hpos.le
    have hh := card_filter_le_add_exc (Finset.range (⌊X⌋₊ + 1)) e P Q fun n hn ↦ (he n hn).mp
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hh)
  · filter_upwards [eventually_ge_atTop (0 : ℝ), hpos'] with X hX hpos
    rw [← add_div, hp X hX]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact_mod_cast card_filter_le_add_exc (Finset.range (⌊X⌋₊ + 1)) e Q P fun n hn ↦ (he n hn).mpr

/-- Sampling a class function of arithmetic Frobenius in a conjugation-stable coset tends
to its coset Haar law, as used in `cor:cosetlaw`. On the fixed exceptional primes, `keep`
and `value` can override sample membership and the evaluated value, respectively. -/
@[blueprint "lem_trace_fixed_chebotarev_pushforward"]
theorem fixedChebotarev_pushforward (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L)
    (hcoset : ∀ σ τ : L ≃ₐ[ℚ] L, a⁻¹ * σ ∈ H → a⁻¹ * (τ * σ * τ⁻¹) ∈ H)
    {Ω : Type*} [Finite Ω] (F : (L ≃ₐ[ℚ] L) → Ω)
    (hF : ∀ σ τ : L ≃ₐ[ℚ] L, F (τ * σ * τ⁻¹) = F σ)
    (E : Set Ω) (exceptional : Finset ℕ) (keep : ℕ → Prop) (value : ℕ → Ω) : by
    classical
    letI : MeasurableSpace (L ≃ₐ[ℚ] L) := ⊤
    letI : MeasurableSpace Ω := ⊤
    let frob (p : ℕ) (σ : L ≃ₐ[ℚ] L) :=
      ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ σ P
    let sample (X : ℝ) : Finset ℕ := (Finset.range (⌊X⌋₊ + 1)).filter fun p ↦
      p.Prime ∧ (if p ∈ exceptional then keep p else
        Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) ∧
          ∃ σ : L ≃ₐ[ℚ] L, a⁻¹ * σ ∈ H ∧ frob p σ)
    let event (p : ℕ) := if p ∈ exceptional then value p ∈ E else
      ∃ σ : L ≃ₐ[ℚ] L, a⁻¹ * σ ∈ H ∧ frob p σ ∧ F σ ∈ E
    exact (∀ᶠ X : ℝ in atTop, (sample X).Nonempty) ∧
      Tendsto (fun X : ℝ ↦ etaSampleProb (sample X) event) atTop
        (𝓝 ((Measure.map F (finiteCosetHaar H a)) E).toReal) := by
  classical
  let : MeasurableSpace (L ≃ₐ[ℚ] L) := ⊤
  let : MeasurableSpace Ω := ⊤
  let C : Set (L ≃ₐ[ℚ] L) := {σ | a⁻¹ * σ ∈ H}
  let B : Set (L ≃ₐ[ℚ] L) := C ∩ F ⁻¹' E
  let frob (p : ℕ) (σ : L ≃ₐ[ℚ] L) := ∃ P : Ideal (𝓞 L), P.IsPrime ∧
    P.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ σ P
  let U (p : ℕ) := Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})
  let test (D : Set (L ≃ₐ[ℚ] L)) (p : ℕ) := p.Prime ∧ U p ∧ ∃ σ ∈ D, frob p σ
  let Q (p : ℕ) := p.Prime ∧ (if p ∈ exceptional then keep p else U p ∧ ∃ σ ∈ C, frob p σ)
  let event (p : ℕ) := if p ∈ exceptional then value p ∈ E else ∃ σ ∈ C, frob p σ ∧ F σ ∈ E
  let s (X : ℝ) := (Finset.range (⌊X⌋₊ + 1)).filter Q
  change (∀ᶠ X in atTop, (s X).Nonempty) ∧ Tendsto (fun X ↦ etaSampleProb (s X) event) _ _
  have hC := fixedField_frobenius_prime_counts.{_, 0, 0}.2 L C (fun σ hσ τ ↦ hcoset σ τ hσ)
  have hB := fixedField_frobenius_prime_counts.{_, 0, 0}.2 L B (by
    intro σ hσ τ
    refine ⟨hcoset σ τ hσ.1, ?_⟩
    change F (τ * σ * τ⁻¹) ∈ E
    exact hF σ τ ▸ hσ.2)
  have htest (D : Set (L ≃ₐ[ℚ] L)) : test D = fun p ↦ p.Prime ∧ U p ∧
      ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧
        ∃ σ ∈ D, IsArithFrobAt ℤ σ P := by
    funext p
    simp only [test, frob]
    apply propext
    constructor
    · rintro ⟨hp, hu, σ, hs, P, hP, hℤ, hσ⟩
      exact ⟨hp, hu, P, hP, hℤ, σ, hs, hσ⟩
    · rintro ⟨hp, hu, P, hP, hℤ, σ, hs, hσ⟩
      exact ⟨hp, hu, σ, hs, P, hP, hℤ, hσ⟩
  rw [← htest C] at hC
  rw [← htest B] at hB
  let denom := fun X : ℝ ↦ X / Real.log X
  have hd : Tendsto (fun X ↦ ((s X).card : ℝ) / denom X) atTop
      (𝓝 ((Nat.card C : ℝ) / Nat.card (L ≃ₐ[ℚ] L))) :=
    floor_filter_limit (test C) Q exceptional (fun _ hp ↦ by simp [test, Q, hp]) hC
  have hn₁ := floor_filter_limit (test B) (fun p ↦ Q p ∧ event p) exceptional (by
    intro p hp
    simp only [test, Q, event, ite_eq_right hp]
    constructor
    · rintro ⟨h₁, h₂, σ, ⟨hσ, hσ'⟩, h₃⟩
      exact ⟨⟨h₁, h₂, σ, hσ, h₃⟩, σ, hσ, h₃, hσ'⟩
    · rintro ⟨⟨h₁, h₂, _⟩, σ, hσ, hfrob, hσ'⟩
      exact ⟨h₁, h₂, σ, ⟨hσ, hσ'⟩, hfrob⟩) hB
  have hn : Tendsto (fun X ↦ (((s X).filter event).card : ℝ) / denom X) atTop
      (𝓝 ((Nat.card B : ℝ) / Nat.card (L ≃ₐ[ℚ] L))) := by
    simpa only [s, Finset.filter_filter] using hn₁
  have : Nonempty C := ⟨a, by simp [C]⟩
  have hgal : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (Nat.card_pos (α := L ≃ₐ[ℚ] L))
  have hpos : 0 < (Nat.card C : ℝ) / Nat.card (L ≃ₐ[ℚ] L) :=
    div_pos (by exact_mod_cast (Nat.card_pos (α := C))) hgal
  have hnorm := TauCeti.Real.tendsto_div_log_atTop.eventually_gt_atTop 0
  constructor
  · filter_upwards [hd.eventually (lt_mem_nhds hpos)] with X hX
    by_contra he
    simp [Finset.not_nonempty_iff_eq_empty.mp he] at hX
  · have hlim := hn.div hd hpos.ne'
    rw [div_div_div_cancel_right₀ hgal.ne'] at hlim
    have hmeasure := (finiteCosetHaar_refinement.{_, _, 0} H a).2.2.2.1 F E
    rw [hmeasure, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    change Tendsto _ _ (𝓝 ((Nat.card B : ℝ) / Nat.card C))
    apply hlim.congr'
    filter_upwards [hnorm] with X hX
    simp only [Pi.div_apply, etaSampleProb, denom]
    rw [div_div_div_cancel_right₀ hX.ne']
    congr 3
    ext p
    simp

end PartitionParityEtaPowers.Trace
