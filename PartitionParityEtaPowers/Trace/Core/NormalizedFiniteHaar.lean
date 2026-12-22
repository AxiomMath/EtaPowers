/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import PartitionParityEtaPowers.Trace.Probability.FiniteCosetHaar

/-! # Haar probability on a finite discrete group -/

public section

open MeasureTheory
open scoped ENNReal

namespace PartitionParityEtaPowers.Trace

/-- The measure translated in the construction of `cor:cosetlaw` is the unique normalized
Haar measure on the finite group, not a measure defined via prime frequencies. -/
@[blueprint "lem_trace_normalized_finite_haar"]
theorem normalizedCount_haar {G : Type*} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] :
    let m : Measure G := (Nat.card G : ℝ≥0∞)⁻¹ • Measure.count
    m.IsHaarMeasure ∧ IsProbabilityMeasure m ∧
      ∀ μ : Measure G, μ.IsHaarMeasure → IsProbabilityMeasure μ → μ = m := by
  dsimp only
  let c := (Nat.card G : ℝ≥0∞)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc' : c ≠ ∞ := ENNReal.natCast_ne_top _
  have htotal : Measure.count (Set.univ : Set G) = c := by simp [c, ENat.card_eq_coe_natCard]
  have : (Measure.count : Measure G).IsHaarMeasure :=
    { open_pos := fun U _ hU ↦ Measure.count_ne_zero hU }
  refine ⟨Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr hc')
    (ENNReal.inv_ne_top.mpr hc), ⟨?_⟩, ?_⟩
  · rw [smul_apply, htotal]
    exact ENNReal.inv_mul_cancel hc hc'
  · intro μ _ _
    have hμ : μ = μ {(1 : G)} • (Measure.count : Measure G) := by
      apply Measure.ext_of_singleton
      intro x
      simp [smul_apply]
    have hvol := congrArg (fun ν : Measure G ↦ ν Set.univ) hμ
    change μ Set.univ = _ at hvol
    rw [MeasureTheory.measure_univ, smul_apply, htotal, smul_eq_mul] at hvol
    have hv : μ {(1 : G)} = c⁻¹ := by
      calc
        μ {(1 : G)} = (μ {(1 : G)} * c) * c⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hc hc', mul_one]
        _ = c⁻¹ := by rw [← hvol, one_mul]
    rwa [hv] at hμ

/-- Translating *any* normalized Haar measure on the subgroup gives the coset law used in
`cor:cosetlaw`; in particular the prime-frequency comparison does not choose its Haar measure. -/
theorem map_finite_haar_eq_coset {G : Type*} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (g : G)
    (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    Measure.map (fun h : H ↦ g * (h : G)) μ = finiteCosetHaar H g := by
  rw [(normalizedCount_haar (G := H)).2.2 μ inferInstance inferInstance]
  rfl

end PartitionParityEtaPowers.Trace
