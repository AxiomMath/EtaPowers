/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.TrivSqZeroExt
public import Mathlib.Topology.Instances.ZMod
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Field.ReducedHecke

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Pi
import Mathlib.Order.SupIndep
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

/-! # Coefficient jets of the completed Hecke algebra -/

@[expose] public section

noncomputable section

open scoped MvPowerSeries.WithPiTopology Topology

namespace PartitionParityEtaPowers.Trace

open Inputs

/-- The multidegree of `X^a Y^b`, used for the coefficient jets in `prop:transfer`. -/
def etaHeckeIndex (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

/-- The coordinate on `1` (`e = 0`) or `Z_λ` (`e = 1`) in the basis `(1, Z_λ)`.
Used to express `eq:grades`. -/
def etaHeckeCoordinate (l : EtaHeckeR) (e : Fin 2) : EtaHeckeCompleted →ₗ[EtaHeckeR] EtaHeckeR :=
  if e = 0 then (TrivSqZeroExt.fstHom EtaHeckeR EtaHeckeR EtaHeckeR).toLinearMap -
    l • TrivSqZeroExt.sndHom EtaHeckeR EtaHeckeR
  else TrivSqZeroExt.sndHom EtaHeckeR EtaHeckeR

/-- The coefficient of `X^a Y^b` in the `e`-th component in the basis `(1, Z_λ)`.
Used for the coefficient jets in `prop:transfer`. -/
def etaHeckeCoeff (l : EtaHeckeR) (e : Fin 2) (a b : ℕ) : EtaHeckeCompleted →ₗ[ZMod 2] ZMod 2 :=
  (MvPowerSeries.coeff (etaHeckeIndex a b)).comp ((etaHeckeCoordinate l e).restrictScalars (ZMod 2))

/-- One of the eight subspaces selected by component and the two exponent parities.
Used to express `eq:grades`. -/
def etaHeckeParitySubspace (l : EtaHeckeR) (s : Fin 2 × Fin 2 × Fin 2) :
    Submodule (ZMod 2) EtaHeckeCompleted where
  carrier := {x | ∀ (e : Fin 2) (a b : ℕ), (e, Fin.ofNat 2 a, Fin.ofNat 2 b) ≠ s →
    etaHeckeCoeff l e a b x = 0}
  zero_mem' := by intro e a b _; exact map_zero _
  add_mem' := by
    intro x y hx hy e a b hs
    change etaHeckeCoeff l e a b (x + y) = 0
    rw [map_add, hx e a b hs, hy e a b hs, add_zero]
  smul_mem' := by
    intro r x hx e a b hs
    change etaHeckeCoeff l e a b (r • x) = 0
    rw [map_smul, hx e a b hs, smul_zero]

private theorem index_fst (a b : ℕ) : etaHeckeIndex a b 0 = a := by
  simp [etaHeckeIndex]

private theorem index_snd (a b : ℕ) : etaHeckeIndex a b 1 = b := by
  simp [etaHeckeIndex]

private theorem index_eta (m : Fin 2 →₀ ℕ) : etaHeckeIndex (m 0) (m 1) = m := by
  ext j
  fin_cases j
  · exact index_fst _ _
  · exact index_snd _ _

private theorem degree_index (a b : ℕ) : (etaHeckeIndex a b).degree = a + b := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, index_fst, index_snd]

private theorem maxIdeal_eq_span_range : etaHeckeMaxIdeal =
    Ideal.span (Set.range (MvPowerSeries.X (σ := Fin 2) (R := ZMod 2))) := by
  change Ideal.span ({etaHeckeX, etaHeckeY} : Set EtaHeckeR) = _
  apply congrArg Ideal.span
  ext r
  constructor
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [etaHeckeX, etaHeckeY]

-- Transport the ideal power to the polynomial ring's adic completion. The kernel of
-- evaluation at level `d` is the extended ideal power, not just its closure.
private theorem mem_maxIdeal_pow_iff_degree (d : ℕ) (r : EtaHeckeR) :
    r ∈ etaHeckeMaxIdeal ^ d ↔ ∀ m : Fin 2 →₀ ℕ, m.degree < d → MvPowerSeries.coeff m r = 0 := by
  let P := MvPolynomial (Fin 2) (ZMod 2)
  let I : Ideal P := MvPolynomial.idealOfVars (Fin 2) (ZMod 2)
  let E := MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) (ZMod 2)
  have hmap : Ideal.map E.toRingEquiv etaHeckeMaxIdeal =
      I.map (algebraMap P (AdicCompletion I P)) := by
    rw [maxIdeal_eq_span_range]
    change Ideal.map E.toRingEquiv (Ideal.span (Set.range _)) =
      Ideal.map _ (Ideal.span (Set.range (MvPolynomial.X (σ := Fin 2) (R := ZMod 2))))
    simp_rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext j
    simp [E, ← MvPolynomial.coe_X, MvPowerSeries.toAdicCompletion_coe]
    rfl
  rw [← Ideal.apply_mem_of_equiv_iff (f := E.toRingEquiv), Ideal.map_pow, hmap, ← Ideal.map_pow]
  change E r ∈ (Ideal.map _ (I ^ d)).restrictScalars P ↔ _
  rw [← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.fg_idealOfVars _ _), LinearMap.mem_ker]
  change (MvPowerSeries.toAdicCompletion (Fin 2) (ZMod 2) r).val d = 0 ↔ _
  rw [MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.smul_eq_mul, Ideal.mul_top, MvPolynomial.mem_pow_idealOfVars_iff']
  exact forall_congr' fun m ↦ forall_congr' fun hm ↦ by rw [MvPowerSeries.coeff_truncTotal _ hm]

private theorem mem_maxIdeal_pow_iff (d : ℕ) (r : EtaHeckeR) :
    r ∈ etaHeckeMaxIdeal ^ d ↔
      ∀ a b : ℕ, a + b < d → MvPowerSeries.coeff (etaHeckeIndex a b) r = 0 := by
  rw [mem_maxIdeal_pow_iff_degree]
  constructor
  · intro h a b hab
    exact h _ (by rwa [degree_index])
  · intro h m hm
    rw [← index_eta m] at hm ⊢
    exact h _ _ (by simpa only [degree_index, index_fst, index_snd] using hm)

private theorem mem_extended_ideal_iff (I : Ideal EtaHeckeR) (x : EtaHeckeCompleted) :
    x ∈ Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) I ↔ x.fst ∈ I ∧ x.snd ∈ I := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ y.fst ∈ I ∧ y.snd ∈ I) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨hr, I.zero_mem⟩
    · exact ⟨I.zero_mem, I.zero_mem⟩
    · rintro y z _ _ ⟨hy, hy'⟩ ⟨hz, hz'⟩
      exact ⟨I.add_mem hy hz, I.add_mem hy' hz'⟩
    · rintro z y _ ⟨hy, hy'⟩
      change (z * y).fst ∈ I ∧ (z * y).snd ∈ I
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
      exact ⟨I.mul_mem_left _ hy, I.add_mem (I.mul_mem_left _ hy') (I.mul_mem_right _ hy)⟩
  · rintro ⟨hf, hs⟩
    have hf' := Ideal.mem_map_of_mem (algebraMap EtaHeckeR EtaHeckeCompleted) hf
    have hs' := Ideal.mem_map_of_mem (algebraMap EtaHeckeR EtaHeckeCompleted) hs
    rw [TrivSqZeroExt.algebraMap_eq_inl] at hf' hs'
    have h := Ideal.mul_mem_left _ (TrivSqZeroExt.inr (1 : EtaHeckeR)) hs'
    rw [mul_comm, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one] at h
    simpa only [TrivSqZeroExt.inl_fst_add_inr_snd_eq] using Ideal.add_mem _ hf' h

private theorem coordinate_zero (l : EtaHeckeR) (x : EtaHeckeCompleted) :
    etaHeckeCoordinate l 0 x = x.fst - l * x.snd := by
  simp [etaHeckeCoordinate, smul_eq_mul]

private theorem coordinate_one (l : EtaHeckeR) (x : EtaHeckeCompleted) :
    etaHeckeCoordinate l 1 x = x.snd := by
  simp [etaHeckeCoordinate]

private theorem mem_extended_pow_iff (l : EtaHeckeR) (d : ℕ) (x : EtaHeckeCompleted) :
    x ∈ Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ d) ↔
      ∀ (e : Fin 2) (a b : ℕ), a + b < d → etaHeckeCoeff l e a b x = 0 := by
  let I := etaHeckeMaxIdeal ^ d
  have hc : (x.fst ∈ I ∧ x.snd ∈ I) ↔ ∀ e : Fin 2, etaHeckeCoordinate l e x ∈ I := by
    constructor
    · rintro ⟨hf, hs⟩ e
      fin_cases e
      · change etaHeckeCoordinate l 0 x ∈ I
        rw [coordinate_zero]
        exact I.sub_mem hf (I.mul_mem_left _ hs)
      · change etaHeckeCoordinate l 1 x ∈ I
        rwa [coordinate_one]
    · intro h
      have h0 := h 0
      have h1 := h 1
      rw [coordinate_zero] at h0
      rw [coordinate_one] at h1
      exact ⟨by simpa only [sub_add_cancel] using I.add_mem h0 (I.mul_mem_left l h1), h1⟩
  rw [mem_extended_ideal_iff, hc]
  simp only [I, mem_maxIdeal_pow_iff, etaHeckeCoeff, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]

private def ofCoeffs (l : EtaHeckeR) (c : Fin 2 → ℕ → ℕ → ZMod 2) : EtaHeckeCompleted :=
  let u : EtaHeckeR := fun m ↦ c 0 (m 0) (m 1)
  let v : EtaHeckeR := fun m ↦ c 1 (m 0) (m 1)
  (u + l * v, v)

private theorem coeff_ofCoeffs (l : EtaHeckeR) (c : Fin 2 → ℕ → ℕ → ZMod 2)
    (e : Fin 2) (a b : ℕ) : etaHeckeCoeff l e a b (ofCoeffs l c) = c e a b := by
  let u : EtaHeckeR := fun m ↦ c 0 (m 0) (m 1)
  let v : EtaHeckeR := fun m ↦ c 1 (m 0) (m 1)
  change MvPowerSeries.coeff _ (etaHeckeCoordinate l e (ofCoeffs l c)) = _
  fin_cases e
  · change MvPowerSeries.coeff _ (etaHeckeCoordinate l 0 (ofCoeffs l c)) = c 0 a b
    rw [coordinate_zero]
    change MvPowerSeries.coeff (etaHeckeIndex a b) (u + l * v - l * v) = c 0 a b
    rw [add_sub_cancel_right]
    change c 0 (etaHeckeIndex a b 0) (etaHeckeIndex a b 1) = c 0 a b
    rw [index_fst, index_snd]
  · change MvPowerSeries.coeff _ (etaHeckeCoordinate l 1 (ofCoeffs l c)) = c 1 a b
    rw [coordinate_one]
    change c 1 (etaHeckeIndex a b 0) (etaHeckeIndex a b 1) = c 1 a b
    rw [index_fst, index_snd]

private theorem eq_of_coeff_eq (l : EtaHeckeR) {x y : EtaHeckeCompleted}
    (h : ∀ (e : Fin 2) (a b : ℕ), etaHeckeCoeff l e a b x = etaHeckeCoeff l e a b y) : x = y := by
  have he (e : Fin 2) : etaHeckeCoordinate l e x = etaHeckeCoordinate l e y := by
    apply MvPowerSeries.ext
    intro m
    rw [← index_eta m]
    exact h e (m 0) (m 1)
  have h0 := he 0
  have h1 := he 1
  simp only [coordinate_zero] at h0
  simp only [coordinate_one] at h1
  apply TrivSqZeroExt.ext _ h1
  rw [h1] at h0
  simpa only [sub_add_cancel] using congrArg (fun r ↦ r + l * y.snd) h0

private theorem heckeR_nhds_basis : (𝓝 (0 : EtaHeckeR)).HasBasis (fun _ : ℕ ↦ True)
    (fun d ↦ ((etaHeckeMaxIdeal ^ d : Ideal EtaHeckeR) : Set EtaHeckeR)) := by
  change (@nhds ((Fin 2 →₀ ℕ) → ZMod 2) inferInstance 0).HasBasis _ _
  rw [nhds_pi]
  simp_rw [nhds_discrete]
  refine (Filter.hasBasis_pi_pure (0 : (Fin 2 →₀ ℕ) → ZMod 2)).to_hasBasis ?_ ?_
  · intro s hs
    let t := hs.toFinset
    refine ⟨t.sup Finsupp.degree + 1, trivial, ?_⟩
    intro r hr m hm
    have hdeg : m.degree ≤ t.sup Finsupp.degree := Finset.le_sup (hs.mem_toFinset.mpr hm)
    exact (mem_maxIdeal_pow_iff_degree _ _).mp hr m (Nat.lt_succ_of_le hdeg)
  · intro d _
    refine ⟨{m | m.degree < d}, Finsupp.finite_of_degree_lt d, ?_⟩
    intro r hr
    exact (mem_maxIdeal_pow_iff_degree _ _).mpr hr

private theorem hecke_nhds_basis : (𝓝 (0 : EtaHeckeCompleted)).HasBasis (fun _ : ℕ ↦ True)
    (fun d ↦ (Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ d) :
      Set EtaHeckeCompleted)) := by
  rw [TrivSqZeroExt.nhds_def, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
  refine heckeR_nhds_basis.prod_self.congr (fun _ ↦ Iff.rfl) fun d _ ↦ ?_
  exact Set.ext fun x ↦ (mem_extended_ideal_iff (etaHeckeMaxIdeal ^ d) x).symm

private theorem hecke_compact : CompactSpace EtaHeckeCompleted := by
  change CompactSpace (((Fin 2 →₀ ℕ) → ZMod 2) × ((Fin 2 →₀ ℕ) → ZMod 2))
  infer_instance

private abbrev JetIndex (d : ℕ) := {p : ℕ × ℕ // p.1 + p.2 < d}

private def jetIndexEquiv (d : ℕ) : JetIndex d ≃ Σ k : Fin d, Fin (k.val + 1) where
  toFun p := ⟨⟨p.val.1 + p.val.2, p.property⟩, ⟨p.val.1, by
    change p.val.1 < p.val.1 + p.val.2 + 1
    omega⟩⟩
  invFun k := ⟨(k.2.val, k.1.val - k.2.val), by
    have := k.1.isLt
    have := k.2.isLt
    omega⟩
  left_inv p := by
    apply Subtype.ext
    change (p.val.1, p.val.1 + p.val.2 - p.val.1) = p.val
    simp
  right_inv k := by
    have hk : k.2.val + (k.1.val - k.2.val) = k.1.val := by have := k.2.isLt; omega
    refine Sigma.ext ?_ ?_
    · exact Fin.ext (by exact hk)
    · exact (Fin.heq_ext_iff (by exact congrArg (· + 1) hk)).mpr rfl

private theorem jetIndex_card (d : ℕ) : 2 * Nat.card (JetIndex d) = d * (d + 1) := by
  rw [Nat.card_congr (jetIndexEquiv d), Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k + 1)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring1

private theorem jets_quotient (l : EtaHeckeR) (d : ℕ) :
    (∃ jet : ReducedHecke d ≃ (Fin 2 → JetIndex d → ZMod 2),
      ∀ (x : EtaHeckeCompleted) (e : Fin 2) (p : JetIndex d),
        jet (Ideal.Quotient.mk _ x) e p = etaHeckeCoeff l e p.val.1 p.val.2 x) ∧
    Nat.card (ReducedHecke d) = 2 ^ (d * (d + 1)) := by
  let J := Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ d)
  have heq (x y : EtaHeckeCompleted) : x - y ∈ J ↔
      ∀ (e : Fin 2) (p : JetIndex d),
        etaHeckeCoeff l e p.val.1 p.val.2 x = etaHeckeCoeff l e p.val.1 p.val.2 y := by
    rw [mem_extended_pow_iff l]
    simp only [map_sub, sub_eq_zero]
    exact ⟨fun h e p ↦ h e _ _ p.property, fun h e a b hab ↦ h e ⟨(a, b), hab⟩⟩
  let F : ReducedHecke d → Fin 2 → JetIndex d → ZMod 2 :=
    Quotient.lift (s := J.quotientRel) (fun x e p ↦ etaHeckeCoeff l e p.val.1 p.val.2 x)
      (fun x y h ↦ funext fun e ↦ funext fun p ↦
        (heq x y).mp ((Submodule.quotientRel_def J).mp h) e p)
  have hF (x : EtaHeckeCompleted) (e : Fin 2) (p : JetIndex d) :
      F (Ideal.Quotient.mk J x) e p = etaHeckeCoeff l e p.val.1 p.val.2 x := rfl
  have inj : Function.Injective F := by
    intro q q' h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q'
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mpr
    exact (heq x y).mpr fun e p ↦ by
      rw [← hF, ← hF, h]
  have surj : Function.Surjective F := by
    intro c
    let full : Fin 2 → ℕ → ℕ → ZMod 2 := fun e a b ↦
      if h : a + b < d then c e ⟨(a, b), h⟩ else 0
    refine ⟨Ideal.Quotient.mk J (ofCoeffs l full), ?_⟩
    funext e p
    rw [hF, coeff_ofCoeffs]
    exact dite_eq_left p.property
  let E := Equiv.ofBijective F ⟨inj, surj⟩
  refine ⟨⟨E, hF⟩, ?_⟩
  let : Finite (JetIndex d) := Finite.of_equiv _ (jetIndexEquiv d).symm
  rw [Nat.card_congr E, Nat.card_fun, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, ← pow_mul, mul_comm, jetIndex_card]

private theorem continuous_heckeCoeff (l : EtaHeckeR) (e : Fin 2) (a b : ℕ) :
    Continuous (etaHeckeCoeff l e a b) := by
  have hc : Continuous (etaHeckeCoordinate l e) := by
    fin_cases e
    · change Continuous (etaHeckeCoordinate l 0)
      simp only [show (etaHeckeCoordinate l 0 : EtaHeckeCompleted → EtaHeckeR) =
          fun x ↦ x.fst - l * x.snd from funext (coordinate_zero l)]
      exact TrivSqZeroExt.continuous_fst.sub (continuous_const.mul TrivSqZeroExt.continuous_snd)
    · change Continuous (etaHeckeCoordinate l 1)
      simp only [show (etaHeckeCoordinate l 1 : EtaHeckeCompleted → EtaHeckeR) =
          TrivSqZeroExt.snd from funext (coordinate_one l)]
      exact TrivSqZeroExt.continuous_snd
  exact (MvPowerSeries.WithPiTopology.continuous_coeff _ _).comp hc

private theorem heckeParity_closed (l : EtaHeckeR) (s : Fin 2 × Fin 2 × Fin 2) :
    IsClosed (etaHeckeParitySubspace l s : Set EtaHeckeCompleted) := by
  let S (e : Fin 2) (a b : ℕ) := {x | etaHeckeCoeff l e a b x = 0}
  have hc (e a b) : IsClosed (S e a b) :=
    isClosed_eq (continuous_heckeCoeff l e a b) continuous_const
  have hclosed : IsClosed (⋂ e : Fin 2, ⋂ a : ℕ, ⋂ b : ℕ,
      ⋂ (_ : (e, Fin.ofNat 2 a, Fin.ofNat 2 b) ≠ s), S e a b) :=
    isClosed_iInter fun e ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_iInter fun _ ↦ hc e a b
  convert hclosed using 1
  ext x
  change (∀ (e : Fin 2) (a b : ℕ), (e, Fin.ofNat 2 a, Fin.ofNat 2 b) ≠ s →
    etaHeckeCoeff l e a b x = 0) ↔ _
  simp [S]

private theorem heckeParity_internal (l : EtaHeckeR) :
    DirectSum.IsInternal (etaHeckeParitySubspace l) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro s
    rw [Submodule.disjoint_def]
    intro x hx hy
    apply eq_of_coeff_eq l
    intro e a b
    rw [map_zero]
    by_cases he : (e, Fin.ofNat 2 a, Fin.ofNat 2 b) = s
    · have hk : (⨆ t, ⨆ (_ : t ≠ s), etaHeckeParitySubspace l t) ≤
          LinearMap.ker (etaHeckeCoeff l e a b) := by
        refine iSup_le fun t ↦ iSup_le fun ht y hy' ↦ ?_
        exact hy' e a b (he.trans_ne ht.symm)
      exact hk hy
    · exact hx e a b he
  · refine top_unique fun x _ ↦ ?_
    let part (s : Fin 2 × Fin 2 × Fin 2) := ofCoeffs l fun e a b ↦
      if (e, Fin.ofNat 2 a, Fin.ofNat 2 b) = s then etaHeckeCoeff l e a b x else 0
    have hsum : ∑ s, part s = x := by
      apply eq_of_coeff_eq l
      intro e a b
      simp [part, map_sum, coeff_ofCoeffs]
    rw [← hsum]
    apply Submodule.sum_mem
    intro s _
    apply le_iSup (etaHeckeParitySubspace l) s
    intro e a b he
    unfold part
    rw [coeff_ofCoeffs]
    exact ite_eq_right he

/-- The total-degree jets in `prop:transfer` detect the ideal powers and describe the
finite quotients and the topology. The eight parity subspaces underlying `eq:grades` are
closed and form an internal direct sum. -/
@[blueprint "lem_trace_jets"]
theorem etaHecke_jets :
    (∀ (d : ℕ) (r : EtaHeckeR), r ∈ etaHeckeMaxIdeal ^ d ↔
      ∀ a b : ℕ, a + b < d → MvPowerSeries.coeff (etaHeckeIndex a b) r = 0) ∧
    CompactSpace EtaHeckeCompleted ∧ T2Space EtaHeckeCompleted ∧
    (𝓝 (0 : EtaHeckeCompleted)).HasBasis (fun _ : ℕ ↦ True) (fun d ↦
      (Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ d) :
        Set EtaHeckeCompleted)) ∧
    ∀ l ∈ etaHeckeMaxIdeal,
      (∀ d : ℕ,
        (∃ jet : ReducedHecke d ≃ (Fin 2 → {p : ℕ × ℕ // p.1 + p.2 < d} → ZMod 2),
          ∀ (x : EtaHeckeCompleted) (e : Fin 2) (p : {p : ℕ × ℕ // p.1 + p.2 < d}),
            jet (Ideal.Quotient.mk _ x) e p = etaHeckeCoeff l e p.val.1 p.val.2 x) ∧
        Nat.card (ReducedHecke d) = 2 ^ (d * (d + 1))) ∧
      (∀ s, IsClosed (etaHeckeParitySubspace l s : Set EtaHeckeCompleted)) ∧
      DirectSum.IsInternal (etaHeckeParitySubspace l) := by
  refine ⟨mem_maxIdeal_pow_iff, hecke_compact, inferInstance, hecke_nhds_basis, fun l _ ↦ ?_⟩
  exact ⟨jets_quotient l, heckeParity_closed l, heckeParity_internal l⟩

end PartitionParityEtaPowers.Trace
