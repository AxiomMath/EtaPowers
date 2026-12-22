/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-! # A one-sided weak length bound including the degenerate endpoints -/

public section

open MeasureTheory Set

namespace PartitionParityEtaPowers.Exponents

/-- The component containing a point of a bounded open set is an open interval whose
endpoints are outside the set. Used in `sec:frequency`. -/
private theorem component_interval {A : Set ℝ} (hA : IsOpen A) {L R : ℝ}
    (hAB : A ⊆ Icc L R) {x : ℝ} (hx : x ∈ A) :
    ∃ a b : ℝ, a < b ∧ connectedComponentIn A x = Ioo a b ∧ a ∉ A ∧ b ∉ A := by
  let C := connectedComponentIn A x
  have hCA : C ⊆ A := connectedComponentIn_subset A x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hC : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hlo : BddBelow C := ⟨L, fun _ hy => (hAB (hCA hy)).1⟩
  have hhi : BddAbove C := ⟨R, fun _ hy => (hAB (hCA hy)).2⟩
  let a := sInf C
  let b := sSup C
  have hEq : C = Ioo a b := by
    refine subset_antisymm ?_ (hC.Ioo_csInf_csSup_subset hlo hhi)
    calc
      C = interior C := (hA.connectedComponentIn (x := x)).interior_eq.symm
      _ ⊆ interior (Icc a b) := interior_mono fun _ hy => ⟨csInf_le hlo hy, le_csSup hhi hy⟩
      _ = Ioo a b := interior_Icc
  have hxI : x ∈ Ioo a b := hEq ▸ hxC
  have hab : a < b := hxI.1.trans hxI.2
  have hpre : IsPreconnected (closure C ∩ A) :=
    hC.isPreconnected.subset_closure (subset_inter subset_closure hCA) inter_subset_left
  have hclosed : closure C ∩ A ⊆ C :=
    hpre.subset_connectedComponentIn ⟨subset_closure hxC, hx⟩ inter_subset_right
  have hcl : closure C = Icc a b := by rw [hEq, closure_Ioo hab.ne]
  refine ⟨a, b, hab, hEq, ?_, ?_⟩
  · intro ha
    exact (show a ∉ Ioo a b from left_notMem_Ioo) <|
      hEq ▸ hclosed ⟨hcl.symm ▸ left_mem_Icc.mpr hab.le, ha⟩
  · intro hb
    exact (show b ∉ Ioo a b from right_notMem_Ioo) <|
      hEq ▸ hclosed ⟨hcl.symm ▸ right_mem_Icc.mpr hab.le, hb⟩

/-- A component of the strict increase set starts and ends at the same height.
Used in `sec:frequency`. -/
private theorem eq_at_increase_endpoints {D : ℝ → ℝ} (hD : Continuous D) {a b : ℝ}
    (hab : a < b) (ha : ∀ u < a, D a ≤ D u) (hb : ∀ u < b, D b ≤ D u)
    (hI : ∀ v ∈ Ioo a b, ∃ u < v, D u < D v) : D b = D a := by
  refine le_antisymm (hb a hab) ?_
  have hsub : Ioo a b ⊆ {v | D a ≤ D v} := by
    intro v hv
    have haI : a ∈ Icc a v := left_mem_Icc.mpr hv.1.le
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, haI⟩ hD.continuousOn
    rcases hz.1.eq_or_lt with heq | hlt
    · subst z
      exact hmin (right_mem_Icc.mpr hv.1.le)
    · obtain ⟨u, huz, hu⟩ := hI z ⟨hlt, hz.2.trans_lt hv.2⟩
      by_cases hua : u < a
      · exact ((not_lt_of_ge ((hmin haI).trans (ha u hua))) hu).elim
      · exact ((not_lt_of_ge (hmin ⟨le_of_not_gt hua, huz.le.trans hz.2⟩)) hu).elim
  have hclosed := closure_minimal hsub (isClosed_le continuous_const hD)
  rw [closure_Ioo hab.ne] at hclosed
  exact hclosed (right_mem_Icc.mpr hab.le)

/-- Bounded open sets lie in their own one-sided strict increase set; each component of
that set contains a fraction `β` of its length in the original open set.
Used in `sec:frequency`. -/
private theorem open_endpoint_cover {O : Set ℝ} (hO : IsOpen O) {L R : ℝ}
    (hOR : O ⊆ Icc L R) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ A : Set ℝ, O ⊆ A ∧
      {v | ∃ u < v, β * (v - u) < volume.real (O ∩ Icc u v)} ⊆ A ∧
      volume A * ENNReal.ofReal β ≤ volume O := by
  classical
  have hfin (s : Set ℝ) (hs : s ⊆ O) : volume s ≠ ⊤ :=
    measure_ne_top_of_subset (hs.trans hOR) (by simp [Real.volume_Icc])
  let F (v : ℝ) := volume.real (O ∩ Iic v)
  let D (v : ℝ) := F v - β * v
  have hFdiff {u v : ℝ} (huv : u ≤ v) :
      F v - F u = volume.real (O ∩ Ioc u v) := by
    have hadd := measureReal_inter_add_sdiff (μ := volume) (s := O ∩ Iic v) (t := Iic u)
      measurableSet_Iic (hfin _ inter_subset_left)
    have hi : (O ∩ Iic v) ∩ Iic u = O ∩ Iic u := by
      rw [inter_assoc, inter_eq_right.mpr (Iic_subset_Iic.mpr huv)]
    have hd : (O ∩ Iic v) \ Iic u = O ∩ Ioc u v := by
      ext t
      simp [not_le, and_assoc, and_left_comm, and_comm]
    rw [hi, hd] at hadd
    dsimp [F]
    linarith
  have hF : LipschitzWith 1 F := LipschitzWith.of_le_add fun x y => by
    rw [Real.dist_eq]
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hm := measureReal_mono (μ := volume) (inter_subset_right : O ∩ Ioc y x ⊆ Ioc y x)
        (by simp [Real.volume_Ioc])
      rw [Real.volume_real_Ioc_of_le hyx] at hm
      linarith [hFdiff hyx]
    · have hn : 0 ≤ volume.real (O ∩ Ioc x y) := measureReal_nonneg
      linarith [hFdiff hxy, abs_nonneg (x - y)]
  have hD : Continuous D := hF.continuous.sub (continuous_const.mul continuous_id)
  have hDdiff {u v : ℝ} (huv : u ≤ v) :
      D v - D u = volume.real (O ∩ Ioc u v) - β * (v - u) := by
    dsimp [D]
    linarith [hFdiff huv]
  let A : Set ℝ := {v | ∃ u < v, D u < D v}
  have hA : IsOpen A := by
    have heq : A = ⋃ u, Ioi u ∩ {v | D u < D v} := by
      ext v
      simp [A]
    rw [heq]
    exact isOpen_iUnion fun u => isOpen_Ioi.inter (isOpen_lt continuous_const hD)
  have hOA : O ⊆ A := by
    intro v hv
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hv)
    obtain ⟨u, hlu, huv⟩ := exists_between hlr.1
    have heq : O ∩ Ioc u v = Ioc u v := inter_eq_right.mpr fun _ ht =>
      hsub ⟨hlu.trans ht.1, ht.2.trans_lt hlr.2⟩
    have hstep := hDdiff huv.le
    rw [heq, Real.volume_real_Ioc_of_le huv.le] at hstep
    exact ⟨u, huv, by linarith [mul_pos (sub_pos.mpr hβ') (sub_pos.mpr huv)]⟩
  have hlevel : {v | ∃ u < v, β * (v - u) < volume.real (O ∩ Icc u v)} ⊆ A := by
    rintro v ⟨u, huv, hlt⟩
    have hae : O ∩ Ioc u v =ᵐ[volume] O ∩ Icc u v :=
      ae_eq_set_inter Filter.EventuallyEqSet.rfl Ioc_ae_eq_Icc
    rw [← measureReal_congr hae] at hlt
    exact ⟨u, huv, by linarith [hDdiff huv.le]⟩
  refine ⟨A, hOA, hlevel, ?_⟩
  have hAB : A ⊆ Icc L (R + volume.real O / β) := by
    rintro v ⟨u, huv, huvD⟩
    have hlt : β * (v - u) < volume.real (O ∩ Ioc u v) := by
      linarith [hDdiff huv.le]
    have hpos : 0 < volume.real (O ∩ Ioc u v) :=
      (mul_pos hβ (sub_pos.mpr huv)).trans hlt
    obtain ⟨t, htO, htI⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
    have hm := measureReal_mono (μ := volume) (inter_subset_left : O ∩ Ioc u v ⊆ O)
      (hfin O Subset.rfl)
    have hquot : v - R ≤ volume.real O / β := (le_div_iff₀ hβ).2 <| calc
      (v - R) * β ≤ (v - u) * β :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left (htI.1.le.trans (hOR htO).2) v) hβ.le
      _ ≤ volume.real O := by linarith
    exact ⟨(hOR htO).1.trans htI.2, by linarith⟩
  -- Index by distinct components, rather than by the points that generate them.
  let S := range fun x : A => connectedComponentIn A (x : ℝ)
  let C (s : S) : Set ℝ := s.1
  have hrepr (s : S) : ∃ x : A, C s = connectedComponentIn A (x : ℝ) := by
    obtain ⟨x, hx⟩ := s.2
    exact ⟨x, hx.symm⟩
  have hpair : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    obtain ⟨x, hx⟩ := hrepr i
    obtain ⟨y, hy⟩ := hrepr j
    rw [hx, hy, Set.disjoint_left]
    intro z hz hz'
    exact hij (Subtype.ext (hx.trans <|
      (connectedComponentIn_eq hz).trans ((connectedComponentIn_eq hz').symm.trans hy.symm)))
  have hCo (i : S) : IsOpen (C i) := by
    obtain ⟨x, hx⟩ := hrepr i
    exact hx ▸ hA.connectedComponentIn
  have hne (i : S) : (C i).Nonempty := by
    obtain ⟨x, hx⟩ := hrepr i
    rw [hx]
    exact ⟨x, mem_connectedComponentIn x.2⟩
  have : Countable S := hpair.countable_of_isOpen_disjoint hCo hne
  have hUnion : (⋃ i : S, C i) = A := by
    refine subset_antisymm (iUnion_subset fun i => ?_) ?_
    · obtain ⟨x, hx⟩ := hrepr i
      rw [hx]
      exact connectedComponentIn_subset A x
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨_, ⟨⟨x, hx⟩, rfl⟩⟩, mem_connectedComponentIn hx⟩
  have hproportion (i : S) : volume (C i) * ENNReal.ofReal β = volume (O ∩ C i) := by
    obtain ⟨x, hx⟩ := hrepr i
    obtain ⟨a, b, hab, hEq, ha, hb⟩ := component_interval hA hAB x.2
    have hC : C i = Ioo a b := hx.trans hEq
    have hends : D b = D a := eq_at_increase_endpoints hD hab
      (fun u hu => le_of_not_gt fun h => ha ⟨u, hu, h⟩)
      (fun u hu => le_of_not_gt fun h => hb ⟨u, hu, h⟩)
      (fun v hv => connectedComponentIn_subset A (x : ℝ) (hEq.symm ▸ hv))
    have hlen : volume.real (O ∩ Ioo a b) = β * (b - a) := by
      have hae : O ∩ Ioo a b =ᵐ[volume] O ∩ Ioc a b :=
        ae_eq_set_inter Filter.EventuallyEqSet.rfl Ioo_ae_eq_Ioc
      rw [measureReal_congr hae]
      linarith [hDdiff hab.le]
    rw [hC, Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab.le), mul_comm,
      ← hlen, ofReal_measureReal (hfin _ inter_subset_left)]
  calc
    volume A * ENNReal.ofReal β = (∑' i : S, volume (C i)) * ENNReal.ofReal β := by
      rw [← measure_iUnion hpair (fun i => (hCo i).measurableSet), hUnion]
    _ = ∑' i : S, volume (O ∩ C i) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr hproportion
    _ = volume (⋃ i : S, O ∩ C i) := by
      symm
      exact measure_iUnion (fun i j hij =>
        (hpair hij).mono inter_subset_right inter_subset_right)
        (fun i => hO.measurableSet.inter (hCo i).measurableSet)
    _ ≤ volume O := measure_mono (iUnion_subset fun _ => inter_subset_left)

/-- A one-sided weak length bound including the degenerate endpoints (`sec:frequency`). -/
@[blueprint "lem_endpoint_cover"]
theorem endpointCover (E : Set ℝ) (hE : NullMeasurableSet E volume) (hbd : Bornology.IsBounded E)
    (β : ℝ) (hβ : 0 < β) (hβ' : β < 1) :
    volume (E ∪ {v | ∃ u < v, β * (v - u) < volume.real (E ∩ Icc u v)}) ≤
      ENNReal.ofReal (volume.real E / β) := by
  let L := sInf E - 1
  let R := sSup E + 1
  have hband : E ⊆ Ioo L R := by
    intro x hx
    have hx' := hbd.subset_Icc_sInf_sSup hx
    exact ⟨by dsimp [L]; linarith [hx'.1], by dsimp [R]; linarith [hx'.2]⟩
  have hfin : volume E ≠ ⊤ :=
    measure_ne_top_of_subset hband (by simp [Real.volume_Ioo])
  rw [ENNReal.ofReal_div_of_pos hβ, ofReal_measureReal hfin,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hβ).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨M, hEM, hM, hME⟩ := hE.exists_measurable_superset_ae_eq
  have hlt : volume M < volume E + ε := by
    rw [measure_congr hME]
    exact ENNReal.lt_add_right hfin (by exact_mod_cast hε.ne')
  obtain ⟨U, hMU, hU, hUvol⟩ := Measure.OuterRegular.outerRegular hM _ hlt
  have hEU : E ⊆ U := hEM.trans hMU
  -- Truncation preserves the inclusion of `E` and gives bounded open approximants.
  let O := U ∩ Ioo L R
  have hEO : E ⊆ O := subset_inter hEU hband
  obtain ⟨A, hOA, hlevel, hbound⟩ :=
    open_endpoint_cover (hU.inter isOpen_Ioo)
      (show O ⊆ Icc L R from inter_subset_right.trans Ioo_subset_Icc_self) hβ hβ'
  have hEA : E ∪ {v | ∃ u < v, β * (v - u) < volume.real (E ∩ Icc u v)} ⊆ A := by
    refine union_subset (hEO.trans hOA) ?_
    rintro v ⟨u, huv, hlt⟩
    exact hlevel ⟨u, huv, hlt.trans_le (measureReal_mono (inter_subset_inter_left _ hEO)
      (measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Icc])))⟩
  exact (mul_le_mul' (measure_mono hEA) le_rfl).trans
    (hbound.trans ((measure_mono (inter_subset_left : O ⊆ U)).trans hUvol.le))

end PartitionParityEtaPowers.Exponents
