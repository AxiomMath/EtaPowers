/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.Group.Quotient
public import PartitionParityEtaPowers.Inputs.Hecke
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import Mathlib.Algebra.Group.Pi.Hom
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.PGroup
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-! # The pro-two Galois quotient outside six -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- The common restriction kernel of the two-power extensions unramified outside `2,3`.
Used in `sec:translation`. -/
noncomputable def proTwoKernel : Subgroup Inputs.EtaAbsoluteGalois :=
  ⨅ K : {K : Inputs.EtaGaloisField // ∃ j : ℕ, Module.finrank ℚ K.E = 2 ^ j},
    K.val.restrict.ker

/-- The intersection of the restriction kernels is normal. Used in `sec:translation`. -/
instance : proTwoKernel.Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ inferInstance

/-- The maximal pro-two Galois quotient unramified outside six, endowed with the quotient
of the Krull topology. Used in `sec:translation`. -/
@[blueprint "def_trace_protwo_group"]
abbrev TraceProTwo := Inputs.EtaAbsoluteGalois ⧸ proTwoKernel

/-- The canonical map from the absolute Galois group to `TraceProTwo`.
Used in `sec:translation`. -/
noncomputable def toProTwo : Inputs.EtaAbsoluteGalois →* TraceProTwo :=
  QuotientGroup.mk' proTwoKernel

/-- Every element of `TraceProTwo` lifts to an absolute automorphism. Used in `sec:translation`. -/
theorem toProTwo_surjective : Function.Surjective toProTwo :=
  QuotientGroup.mk'_surjective proTwoKernel

/-- A function on `TraceProTwo` is continuous exactly when its pullback is continuous.
Used in `sec:translation`. -/
theorem continuous_proTwo_iff {A : Type*} [TopologicalSpace A] (f : TraceProTwo → A) :
    Continuous f ↔ Continuous (f ∘ toProTwo) :=
  (QuotientGroup.isQuotientMap_mk proTwoKernel).continuous_iff

private abbrev TwoField :=
  {K : Inputs.EtaGaloisField // ∃ j : ℕ, Module.finrank ℚ K.E = 2 ^ j}

/-- The common kernel is contained in each permitted two-power restriction kernel.
Used in `sec:translation`. -/
theorem proTwoKernel_le (K : Inputs.EtaGaloisField)
    (hK : ∃ j : ℕ, Module.finrank ℚ K.E = 2 ^ j) : proTwoKernel ≤ K.restrict.ker := by
  exact iInf_le (fun L : TwoField ↦ L.val.restrict.ker) ⟨K, hK⟩

private abbrev TwoFieldAut (K : TwoField) := K.val.E ≃ₐ[ℚ] K.val.E

private noncomputable def allRestrictions : Inputs.EtaAbsoluteGalois →* ∀ K, TwoFieldAut K :=
  MonoidHom.pi fun K ↦ K.val.restrict

private theorem allRestrictions_ker : proTwoKernel = allRestrictions.ker := by
  ext g
  simp only [proTwoKernel, Subgroup.mem_iInf, MonoidHom.mem_ker]
  exact ⟨fun h ↦ funext h, fun h K ↦ congrFun h K⟩

private noncomputable def diagonal : TraceProTwo →* ∀ K, TwoFieldAut K :=
  QuotientGroup.lift proTwoKernel allRestrictions allRestrictions_ker.le

private theorem diagonal_closedEmbedding : Topology.IsClosedEmbedding diagonal := by
  apply Continuous.isClosedEmbedding
  · apply (continuous_proTwo_iff _).2
    change Continuous allRestrictions
    exact continuous_pi fun K ↦ InfiniteGalois.restrictNormalHom_continuous K.val.E
  · exact (QuotientGroup.injective_lift_iff _ _ _).2 allRestrictions_ker

/-- The Galois quotient `TraceProTwo` is compact. Used in `sec:translation`. -/
instance : CompactSpace TraceProTwo := inferInstanceAs <| CompactSpace (_ ⧸ proTwoKernel)

/-- The quotient topology on `TraceProTwo` is Hausdorff. Used in `sec:translation`. -/
instance : T2Space TraceProTwo :=
  T2Space.of_injective_continuous diagonal_closedEmbedding.injective
    diagonal_closedEmbedding.continuous

/-- The quotient topology on `TraceProTwo` is totally disconnected. Used in `sec:translation`. -/
instance : TotallyDisconnectedSpace TraceProTwo :=
  diagonal_closedEmbedding.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- Every continuous finite quotient of `TraceProTwo` is a two-group.
The pro-two property is used in `sec:translation`. -/
theorem traceProTwo_isProP : TauCeti.IsProP 2 TraceProTwo := by
  have hprod : TauCeti.IsProP 2 (∀ K, TwoFieldAut K) := TauCeti.IsProP.pi fun K ↦ by
    obtain ⟨j, hj⟩ := K.property
    have hc : Nat.card (TwoFieldAut K) = 2 ^ j := (IsGalois.card_aut_eq_finrank ℚ K.val.E).trans hj
    exact (IsPGroup.of_card hc).isProP
  let e : TraceProTwo ≃* diagonal.range := MulEquiv.ofBijective diagonal.rangeRestrict
    ⟨fun _ _ h ↦ diagonal_closedEmbedding.injective (congrArg Subtype.val h),
      diagonal.rangeRestrict_surjective⟩
  refine (hprod.subgroup diagonal.range).of_surjective e.symm.toMonoidHom ?_ e.symm.surjective
  apply diagonal_closedEmbedding.isEmbedding.continuous_iff.mpr
  convert continuous_subtype_val using 1
  funext x
  exact congrArg Subtype.val (e.apply_symm_apply x)

end PartitionParityEtaPowers.Trace
