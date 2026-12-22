/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Instances.TrivSqZeroExt
public import Mathlib.Topology.Instances.ZMod
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Completed.Realizes
public import PartitionParityEtaPowers.Trace.Field.ReducedHecke
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Continuous
import Mathlib.Topology.Neighborhoods
import PartitionParityEtaPowers.Trace.Completed.Jets
import PartitionParityEtaPowers.Trace.Completed.WindowRestriction
import PartitionParityEtaPowers.Trace.Core.EtaSupport

/-! # Lifting the compatible family of Hecke traces -/

public section

open Filter
open scoped MvPowerSeries.WithPiTopology Topology

namespace PartitionParityEtaPowers.Trace

open Inputs

private noncomputable abbrev traceJetIdeal (n : ℕ) : Ideal EtaHeckeCompleted :=
  Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ n)

private theorem groupTrace_eq_of_toFun_eq {G A : Type*} [Group G] [CommRing A]
    {t u : GroupTrace G A} (h : t.toFun = u.toFun) : t = u := by
  cases t
  cases u
  cases h
  rfl

/-- The finite traces in `sec:translation` have a unique completed realization. Every fixed
reduction is determined by restriction to one window field. The completed trace is continuous
from the Krull topology to the coefficient (equivalently, adic) topology. -/
@[blueprint "lem_trace_lift"]
theorem etaHecke_trace_lift (i : MonskyHeckeAction) (c : CmmEtaTrace)
    (hDegree : EtaMonskyDegreeBound) :
    (∃! t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted, TraceRealizes i c t) ∧
    ∀ t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted, TraceRealizes i c t →
      (∀ n : ℕ, ∃ d : ℕ, ∃ tr : ((c.window d).field.E ≃ₐ[ℚ] (c.window d).field.E) → ReducedHecke n,
        ∀ g : EtaAbsoluteGalois, Ideal.Quotient.mk _ (t g) = tr ((c.window d).field.restrict g)) ∧
      Continuous t.toFun ∧
      @Continuous _ _ (krullTopology ℚ (AlgebraicClosure ℚ))
        (Ideal.adicTopology (Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) etaHeckeMaxIdeal))
        t.toFun := by
  classical
  obtain ⟨_, ρ, hρ, hRange, hSmall, hCofinal⟩ := etaHecke_window_restriction i hDegree
  have hinj {x y : EtaHeckeCompleted} (h : ∀ d, ρ d x = ρ d y) : x = y := by
    apply i.faithful
    apply LinearMap.ext
    intro f
    obtain ⟨d, hd⟩ := exists_etaCoprimeTrunc_of_mem f.property
    apply Subtype.ext
    rw [← hρ d x f ⟨f.val, hd⟩ rfl, ← hρ d y f ⟨f.val, hd⟩ rfl, h d]
  have hsurj (d : ℕ) (σ : (c.window d).field.E ≃ₐ[ℚ] (c.window d).field.E) :
      ∃ x : EtaHeckeCompleted, ρ d x = (c.window d).act ((c.window d).trace σ) := by
    have h : (c.window d).act ((c.window d).trace σ) ∈ (c.window d).act.range := ⟨_, rfl⟩
    rwa [(c.window d).range_act, ← hRange d] at h
  have hchoose (g : EtaAbsoluteGalois) :
      ∃ x : EtaHeckeCompleted, ∀ d, ρ d x = (c.window d).traceAction g := by
    let U (d : ℕ) : Set EtaHeckeCompleted := {x | ρ d x = (c.window d).traceAction g}
    have hU_nonempty (d : ℕ) : (U d).Nonempty := hsurj d ((c.window d).field.restrict g)
    have hU_anti : Antitone U := by
      intro d e hde x hx
      change ρ e x = (c.window e).traceAction g at hx
      change ρ d x = (c.window d).traceAction g
      apply LinearMap.ext
      intro f'
      let f : etaCoprimeSpan := ⟨f'.val, etaCoprimeTrunc_le_span d f'.property⟩
      let f'' : etaCoprimeTrunc e := ⟨f'.val, etaCoprimeTrunc_mono hde f'.property⟩
      apply Subtype.ext
      calc
        _ = (i.act x f).val := hρ d x f f' rfl
        _ = (ρ e x f'').val := (hρ e x f f'' rfl).symm
        _ = ((c.window e).traceAction g f'').val := by rw [hx]
        _ = _ := (c.compatible d e g f'.val f'.property f''.property).symm
    have hU_closed (d : ℕ) : IsClosed (U d) := by
      obtain ⟨x, hx⟩ := hU_nonempty d
      change ρ d x = (c.window d).traceAction g at hx
      let J := RingHom.ker (ρ d).toRingHom
      have hU : U d = (fun y : EtaHeckeCompleted ↦ y - x) ⁻¹' (J : Set EtaHeckeCompleted) := by
        ext y
        change ρ d y = (c.window d).traceAction g ↔ ρ d (y - x) = 0
        rw [map_sub, sub_eq_zero, hx]
      obtain ⟨n, hn⟩ := hSmall d
      have hnh : (J : Set EtaHeckeCompleted) ∈ 𝓝 (0 : EtaHeckeCompleted) :=
        etaHecke_jets.2.2.2.1.mem_iff.mpr ⟨n, trivial, hn⟩
      have hJ : IsClosed (J : Set EtaHeckeCompleted) :=
        J.toAddSubgroup.isClosed_of_isOpen (J.toAddSubgroup.isOpen_of_mem_nhds hnh)
      rw [hU]
      exact hJ.preimage (continuous_id.sub continuous_const)
    let : CompactSpace EtaHeckeCompleted := etaHecke_jets.2.1
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed U
      hU_anti.directed_ge hU_nonempty (fun d ↦ (hU_closed d).isCompact) hU_closed
    exact ⟨x, Set.mem_iInter.mp hx⟩
  choose s hs using hchoose
  let t₀ : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted :=
    { toFun := s
      trace_one := by
        apply hinj
        intro d
        rw [map_zero, hs]
        simp [CmmTraceWindow.traceAction, (c.window d).trace.trace_one]
      cyclic := by
        intro g h
        apply hinj
        intro d
        simp only [hs, CmmTraceWindow.traceAction, map_mul, (c.window d).trace.cyclic]
      skein := by
        intro g h
        apply hinj
        intro d
        simp only [map_add, map_mul, hs, CmmTraceWindow.traceAction, map_inv]
        rw [← map_add, ← map_mul (c.window d).act, (c.window d).trace.skein] }
  have hreal₀ : TraceRealizes i c t₀ := by
    intro g d f f' hff'
    rw [← hρ d (t₀ g) f f' hff']
    exact congrArg (fun a : Module.End (ZMod 2) (etaCoprimeTrunc d) ↦ (a f').val) (hs g d)
  have hreal (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted) (ht : TraceRealizes i c t)
      (g : EtaAbsoluteGalois) (d : ℕ) : ρ d (t g) = (c.window d).traceAction g := by
    apply LinearMap.ext
    intro f'
    let f : etaCoprimeSpan := ⟨f'.val, etaCoprimeTrunc_le_span d f'.property⟩
    exact Subtype.ext ((hρ d (t g) f f' rfl).trans (ht g d f f' rfl))
  refine ⟨⟨t₀, hreal₀, ?_⟩, ?_⟩
  · intro t ht
    exact groupTrace_eq_of_toFun_eq (funext fun g ↦
      hinj fun d ↦ (hreal t ht g d).trans (hs g d).symm)
  · intro t ht
    have hfactor (n : ℕ) : ∃ d : ℕ,
        ∃ tr : ((c.window d).field.E ≃ₐ[ℚ] (c.window d).field.E) → ReducedHecke n,
          ∀ g : EtaAbsoluteGalois,
            Ideal.Quotient.mk _ (t g) = tr ((c.window d).field.restrict g) := by
      obtain ⟨d, hd⟩ := hCofinal n
      choose x hx using hsurj d
      refine ⟨d, fun σ ↦ Ideal.Quotient.mk (traceJetIdeal n) (x σ), fun g ↦ ?_⟩
      apply Ideal.Quotient.eq.mpr
      apply hd
      rw [RingHom.mem_ker]
      change ρ d (t g - x ((c.window d).field.restrict g)) = 0
      rw [map_sub, hx, hreal t ht g d, CmmTraceWindow.traceAction, sub_self]
    have hnear (n : ℕ) (g : EtaAbsoluteGalois) :
        ∀ᶠ u in 𝓝 g, t u - t g ∈ traceJetIdeal n := by
      obtain ⟨d, tr, htr⟩ := hfactor n
      let K := (c.window d).field
      have hK : Continuous (K.restrict : EtaAbsoluteGalois → (K.E ≃ₐ[ℚ] K.E)) :=
        InfiniteGalois.restrictNormalHom_continuous K.E
      have hEq : ∀ᶠ u in 𝓝 g, K.restrict u = K.restrict g :=
        hK.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds (isOpen_discrete _)
          (Set.mem_singleton (K.restrict g)))
      filter_upwards [hEq] with u hu
      apply Ideal.Quotient.eq.mp
      rw [htr, htr, hu]
    refine ⟨hfactor, ?_, ?_⟩
    · apply continuous_iff_continuousAt.mpr
      intro g
      have hz : Tendsto (fun u ↦ t u - t g) (𝓝 g) (𝓝 (0 : EtaHeckeCompleted)) :=
        etaHecke_jets.2.2.2.1.tendsto_right_iff.mpr fun n _ ↦ hnear n g
      have hc : Tendsto (fun _ : EtaAbsoluteGalois ↦ t g) (𝓝 g) (𝓝 (t g)) := tendsto_const_nhds
      change Tendsto t.toFun (𝓝 g) (𝓝 (t g))
      simpa only [sub_add_cancel, zero_add] using hz.add hc
    · let I := Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) etaHeckeMaxIdeal
      let : TopologicalSpace EtaHeckeCompleted := I.adicTopology
      apply continuous_iff_continuousAt.mpr
      intro g
      apply (I.hasBasis_nhds_adic (t g)).tendsto_right_iff.mpr
      intro n _
      filter_upwards [hnear n g] with u hu
      refine ⟨t u - t g, ?_, ?_⟩
      · change t u - t g ∈
          (Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) etaHeckeMaxIdeal) ^ n
        rw [← Ideal.map_pow]
        exact hu
      · change t g + (t u - t g) = t u
        rw [add_comm, sub_add_cancel]

end PartitionParityEtaPowers.Trace
