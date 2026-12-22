/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Map
public import PartitionParityEtaPowers.Trace.Probability.FiniteCosetHaar
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Basic.ENNReal.Inv
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Order
import PartitionParityEtaPowers.Trace.Core.NormalizedFiniteHaar

/-! # Invariance and refinement of finite coset measures -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PartitionParityEtaPowers.Trace

/-- Coset Haar mass is the fraction of coset elements in the event, the count used for
finite windows in `cor:cosetlaw`. -/
private theorem finiteCosetHaar_apply {G : Type*} [Group G] [Finite G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (H : Subgroup G) (g : G) (S : Set G) :
    finiteCosetHaar H g S = (({x : G | g⁻¹ * x ∈ H} ∩ S).ncard : ℝ≥0∞) /
      ({x : G | g⁻¹ * x ∈ H}.ncard : ℝ≥0∞) := by
  let C : Set G := {x | g⁻¹ * x ∈ H}
  let f : H → G := fun h ↦ g * (h : G)
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (mul_left_cancel h)
  have hpre (E : Set G) : (f ⁻¹' E).ncard = (C ∩ E).ncard := by
    have hsub : C ∩ E ⊆ Set.range f := fun x hx ↦
      ⟨⟨g⁻¹ * x, hx.1⟩, mul_inv_cancel_left g x⟩
    have heq : f ⁻¹' (C ∩ E) = f ⁻¹' E := by ext h; simp [C, f]
    rw [← heq]
    exact Set.ncard_preimage_of_injective_subset_range hf hsub
  have hc : Nat.card H = C.ncard := by simpa using hpre Set.univ
  change (Measure.map f ((Nat.card H : ℝ≥0∞)⁻¹ • Measure.count)) S =
    ((C ∩ S).ncard : ℝ≥0∞) / (C.ncard : ℝ≥0∞)
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, smul_apply,
    smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _), ← Set.ncard_eq_toFinset_card,
    hpre, hc, ENNReal.div_eq_inv_mul]

/-- A surjective homomorphism multiplies preimage counts by the kernel size. This is used
when refining finite cosets for `cor:cosetlaw`. -/
private theorem ncard_preimage_eq_mul_card_ker {G G' : Type*} [Group G] [Group G']
    [Finite G] [Finite G'] (q : G' →* G) (hq : Function.Surjective q) (S : Set G) :
    (q ⁻¹' S).ncard = Nat.card q.ker * S.ncard := by
  classical
  let s := (Set.toFinite S).toFinset
  have hs : (s : Set G) = S := Set.Finite.coe_toFinset _
  have hker (b : G) : Nat.card {a : G' // q a = b} = Nat.card q.ker :=
    Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hq b)
  calc
    (q ⁻¹' S).ncard = Nat.card (q ⁻¹' (s : Set G)) := by rw [hs, Nat.card_coe_set_eq]
    _ = ∑ b ∈ s, Nat.card {a : G' // q a = b} :=
      Finset.card_preimage_eq_sum_card_image_eq (fun b _ ↦ Set.toFinite _)
    _ = s.card * Nat.card q.ker := by simp [hker]
    _ = Nat.card q.ker * S.ncard := by rw [← Set.ncard_coe_finset, hs, Nat.mul_comm]

/-- Finite coset Haar probability is invariant under subgroup translations and compatible
with refinement by surjective homomorphisms, as needed in `cor:cosetlaw`. -/
@[blueprint "lem_trace_coset_haar_refinement"]
theorem finiteCosetHaar_refinement {G : Type*} [Group G] [Finite G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (H : Subgroup G) (g : G) :
    (∀ g' : G, g⁻¹ * g' ∈ H → finiteCosetHaar H g' = finiteCosetHaar H g) ∧
    finiteCosetHaar H g Set.univ = 1 ∧
    (∀ h : H, Measure.map (fun x : G ↦ x * (h : G)) (finiteCosetHaar H g) =
      finiteCosetHaar H g) ∧
    (∀ {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
      (F : G → Ω) (E : Set Ω),
      Measure.map F (finiteCosetHaar H g) E =
        (({x : G | g⁻¹ * x ∈ H} ∩ F ⁻¹' E).ncard : ℝ≥0∞) /
          ({x : G | g⁻¹ * x ∈ H}.ncard : ℝ≥0∞)) ∧
    (∀ {G' : Type*} [Group G'] [Finite G'] [MeasurableSpace G'] [DiscreteMeasurableSpace G']
      (q : G' →* G), Function.Surjective q →
      (∀ S : Set G, S ⊆ {x : G | g⁻¹ * x ∈ H} →
        (q ⁻¹' S).ncard = Nat.card q.ker * S.ncard) ∧
      ∀ g' : G', q g' = g →
        Measure.map q (finiteCosetHaar (H.comap q) g') = finiteCosetHaar H g) := by
  let C : Set G := {x | g⁻¹ * x ∈ H}
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g' hg'
    have hc : {x : G | g'⁻¹ * x ∈ H} = C := by
      ext x
      have hmul : g'⁻¹ * x = (g⁻¹ * g')⁻¹ * (g⁻¹ * x) := by simp [mul_assoc]
      change g'⁻¹ * x ∈ H ↔ g⁻¹ * x ∈ H
      rw [hmul, H.mul_mem_cancel_left (H.inv_mem hg')]
    apply Measure.ext
    intro E _
    rw [finiteCosetHaar_apply, finiteCosetHaar_apply, hc]
  · let : TopologicalSpace H := ⊥
    have : DiscreteTopology H := discreteTopology_bot H
    have : IsProbabilityMeasure ((Nat.card H : ℝ≥0∞)⁻¹ • (Measure.count : Measure H)) :=
      (normalizedCount_haar (G := H)).2.1
    rw [finiteCosetHaar, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  · intro h
    apply Measure.ext
    intro E hE
    let r : G ≃ G := Equiv.mulRight (h : G)
    have hpre : C ∩ r ⁻¹' E = r ⁻¹' (C ∩ E) := by
      ext x
      have hx : g⁻¹ * (x * (h : G)) ∈ H ↔ g⁻¹ * x ∈ H := by
        rw [← mul_assoc, H.mul_mem_cancel_right h.property]
      change (g⁻¹ * x ∈ H ∧ x * (h : G) ∈ E) ↔
        (g⁻¹ * (x * (h : G)) ∈ H ∧ x * (h : G) ∈ E)
      rw [hx]
    have hcard : (r ⁻¹' (C ∩ E)).ncard = (C ∩ E).ncard :=
      Set.ncard_preimage_of_injective_subset_range r.injective
        (by rw [r.surjective.range_eq]; exact Set.subset_univ _)
    rw [Measure.map_apply Measurable.of_discrete hE, finiteCosetHaar_apply, finiteCosetHaar_apply]
    change ((C ∩ r ⁻¹' E).ncard : ℝ≥0∞) / (C.ncard : ℝ≥0∞) =
      ((C ∩ E).ncard : ℝ≥0∞) / (C.ncard : ℝ≥0∞)
    rw [hpre, hcard]
  · intro Ω _ _ _ F E
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, finiteCosetHaar_apply]
  · intro G' _ _ _ _ q hq
    have hcount := ncard_preimage_eq_mul_card_ker q hq
    refine ⟨fun S _ ↦ hcount S, ?_⟩
    intro g' hg'
    have hc : {x : G' | g'⁻¹ * x ∈ H.comap q} = q ⁻¹' C := by ext x; simp [C, hg']
    apply Measure.ext
    intro E hE
    rw [Measure.map_apply Measurable.of_discrete hE, finiteCosetHaar_apply, finiteCosetHaar_apply]
    change (({x : G' | g'⁻¹ * x ∈ H.comap q} ∩ q ⁻¹' E).ncard : ℝ≥0∞) /
      ({x : G' | g'⁻¹ * x ∈ H.comap q}.ncard : ℝ≥0∞) =
      ((C ∩ E).ncard : ℝ≥0∞) / (C.ncard : ℝ≥0∞)
    rw [hc, ← Set.preimage_inter, hcount (C ∩ E), hcount C, Nat.cast_mul, Nat.cast_mul]
    exact ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (ENNReal.natCast_ne_top _)

end PartitionParityEtaPowers.Trace
