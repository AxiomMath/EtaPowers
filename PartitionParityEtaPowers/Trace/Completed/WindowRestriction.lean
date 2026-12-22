/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.RingTheory.Ideal.Maps
public import PartitionParityEtaPowers.Inputs.Hecke

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.NhdsSet
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Trace.Completed.Jets

/-! # Restriction of the completed Hecke action to degree windows -/

public section

noncomputable section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped MvPowerSeries.WithPiTopology Topology

private theorem window_mono : Monotone etaCoprimeTrunc := by
  intro a b hab
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨⟨j.val, j.isLt.trans_le hab⟩, hj⟩, rfl⟩

private theorem window_le_span (d : ℕ) : etaCoprimeTrunc d ≤ etaCoprimeSpan := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩

private theorem exists_window (f : etaCoprimeSpan) : ∃ d, f.val ∈ etaCoprimeTrunc d := by
  have h : etaCoprimeSpan ≤ ⨆ d, etaCoprimeTrunc d := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem (j + 1)
      (Submodule.subset_span ⟨⟨⟨j, Nat.lt_succ_self j⟩, hj⟩, rfl⟩)
  exact (Submodule.mem_iSup_of_directed etaCoprimeTrunc window_mono.directed_le).mp (h f.property)

private theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) : p.Coprime 6 := by
  refine hp.coprime_iff_not_dvd.mpr fun h ↦ ?_
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h) with h₂ | h₃
  · exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h₂)
  · exact (not_le_of_gt hp₃) (Nat.le_of_dvd (by decide) h₃)

private theorem coprime_six_mod (j n : ℕ) (h : 6 ∣ n) : (j % n).Coprime 6 ↔ j.Coprime 6 := by
  rw [← ZMod.coprime_mod_iff_coprime (j % n) 6, Nat.mod_mod_of_dvd _ h,
    ZMod.coprime_mod_iff_coprime]

private theorem prime_preserves_window (hDegree : EtaMonskyDegreeBound) (d p : ℕ)
    (hp : p.Prime) (hp₃ : 3 < p) {f : EtaForm} (hf : f ∈ etaCoprimeTrunc d) :
    etaHecke p f ∈ etaCoprimeTrunc d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨j, hj⟩, rfl⟩
    have hc := (coprime_six_mod (p * j.val) 24 (by decide)).mpr
      ((prime_coprime_six hp hp₃).mul_left hj)
    have hs : etaTrunc (j.val + 1) (p * j.val % 24) ≤ etaCoprimeTrunc (j.val + 1) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨k, _, hk⟩, rfl⟩
      refine Submodule.subset_span ⟨⟨k, (coprime_six_mod k.val 24 (by decide)).mp ?_⟩, rfl⟩
      rwa [hk]
    exact window_mono j.isLt (hs (hDegree p j.val hp hp₃ hj))
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add] using (etaCoprimeTrunc d).add_mem hx hy
  · intro a x _ hx
    simpa only [map_smul] using (etaCoprimeTrunc d).smul_mem a hx

private abbrev heckeScalar : EtaHeckeR →+* EtaHeckeCompleted := algebraMap _ _

private def windowSubmodule (d : ℕ) : Submodule (ZMod 2) etaCoprimeSpan :=
  (etaCoprimeTrunc d).comap etaCoprimeSpan.subtype

private instance (d : ℕ) : Finite (windowSubmodule d) :=
  let : Finite (etaCoprimeTrunc d) := Module.finite_of_finite (ZMod 2)
  Finite.of_injective (fun f : windowSubmodule d ↦ (⟨f.val.val, f.property⟩ : etaCoprimeTrunc d))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : etaCoprimeTrunc d ↦ x.val) h)))

private theorem exists_pow_kills (i : MonskyHeckeAction) (d : ℕ) (r : EtaHeckeR)
    (hr : MvPowerSeries.constantCoeff r = 0)
    (h : ∀ f ∈ windowSubmodule d, i.act (heckeScalar r) f ∈ windowSubmodule d) :
    ∃ n : ℕ, ∀ f ∈ windowSubmodule d, i.act (heckeScalar (r ^ n)) f = 0 := by
  let A := i.act (heckeScalar r)
  let B := A.restrict h
  let : Finite (Module.End (ZMod 2) (windowSubmodule d)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  obtain ⟨u, v, huv, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ B ^ n)
  wlog hlt : u < v generalizing u v
  · exact this v u huv.symm heq.symm (by omega)
  have hv : 0 < v - u := Nat.sub_pos_of_lt hlt
  have hu : IsUnit (1 - r ^ (v - u)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, hr,
      zero_pow hv.ne', sub_zero]
    exact isUnit_one
  refine ⟨u, fun f hf ↦ ?_⟩
  have hpow (n : ℕ) : ((B ^ n) (⟨f, hf⟩ : windowSubmodule d)).val = (A ^ n) f := by
    induction n with
    | zero => simp [one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact congrArg A ih
  have he : (A ^ u) f = (A ^ v) f := by
    rw [← hpow, ← hpow, heq]
  have hz : i.act (heckeScalar (1 - r ^ (v - u))) ((A ^ u) f) = 0 := by
    simp only [map_sub, map_one, map_pow, LinearMap.sub_apply, one_apply_eq_self]
    change (A ^ u) f - (A ^ (v - u)) ((A ^ u) f) = 0
    rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hlt.le, he, sub_self]
  obtain ⟨unit, hunit⟩ := (hu.map heckeScalar).map i.act
  have hzero := congrArg (fun t : Module.End (ZMod 2) etaCoprimeSpan ↦ t ((A ^ u) f)) unit.inv_mul
  rw [mul_apply_eq_comp, hunit, hz, map_zero, one_apply_eq_self] at hzero
  simpa only [map_pow] using hzero.symm

private def windowAnn (i : MonskyHeckeAction) (d : ℕ) : Ideal EtaHeckeCompleted where
  carrier := {r | ∀ f ∈ windowSubmodule d, i.act r f = 0}
  zero_mem' f _ := by simp
  add_mem' hr hs f hf := by simp [hr f hf, hs f hf]
  smul_mem' r s hs f hf := by
    change i.act (r * s) f = 0
    rw [map_mul, mul_apply_eq_comp, hs f hf, map_zero]

private theorem prime_preserves_action (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (d : ℕ) (x : EtaHeckeCompleted) (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p)
    (hx : ∀ f : etaCoprimeSpan, (i.act x f).val = etaHecke p f.val) :
    ∀ f ∈ windowSubmodule d, i.act x f ∈ windowSubmodule d := by
  intro f hf
  change (i.act x f).val ∈ etaCoprimeTrunc d
  rw [hx]
  exact prime_preserves_window hDegree d p hp hp₃ hf

private theorem windowAnn_contains_pow (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (d : ℕ) : ∃ n, Ideal.map heckeScalar (etaHeckeMaxIdeal ^ n) ≤ windowAnn i d := by
  obtain ⟨u, hu⟩ := exists_pow_kills i d etaHeckeX (by simp [etaHeckeX])
    (prime_preserves_action i hDegree d _ 7 (by decide) (by decide) i.act_x)
  obtain ⟨v, hv⟩ := exists_pow_kills i d etaHeckeY (by simp [etaHeckeY])
    (prime_preserves_action i hDegree d _ 13 (by decide) (by decide) i.act_y)
  refine ⟨u + v, Ideal.map_le_iff_le_comap.mpr ?_⟩
  have hm : etaHeckeMaxIdeal = Ideal.span {etaHeckeX} ⊔ Ideal.span {etaHeckeY} := by
    rw [← Ideal.span_union]
    rfl
  rw [hm]
  apply Ideal.sup_pow_add_le_pow_sup_pow.trans
  simp only [Ideal.span_singleton_pow]
  refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ rfl
    exact hu
  · rintro _ rfl
    exact hv

private def heckeGenerators (l : EtaHeckeR) : Set EtaHeckeCompleted :=
  {heckeScalar etaHeckeX, heckeScalar etaHeckeY, etaHeckeZ l}

private theorem polynomial_mem_hecke_adjoin (l : EtaHeckeR) (p : MvPolynomial (Fin 2) (ZMod 2)) :
    heckeScalar (p : EtaHeckeR) ∈ Algebra.adjoin (ZMod 2) (heckeGenerators l) := by
  let φ := (IsScalarTower.toAlgHom (ZMod 2) EtaHeckeR EtaHeckeCompleted).comp
    (MvPolynomial.coeToMvPowerSeries.algHom (σ := Fin 2) (R := ZMod 2) (ZMod 2))
  have h : (⊤ : Subalgebra (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))) ≤
      (Algebra.adjoin (ZMod 2) (heckeGenerators l)).comap φ := by
    rw [← MvPolynomial.adjoin_range_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    apply Algebra.subset_adjoin
    change φ (MvPolynomial.X j) ∈ heckeGenerators l
    simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
      MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_X,
      MvPowerSeries.map_X]
    fin_cases j <;> simp [heckeGenerators, etaHeckeX, etaHeckeY]
  have hp := h (show p ∈ (⊤ : Subalgebra (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))) from trivial)
  simpa [φ, MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPowerSeries.map_id] using hp

private theorem sub_truncTotal_mem_pow (n : ℕ) (r : EtaHeckeR) :
    r - (MvPowerSeries.truncTotal n r : EtaHeckeR) ∈ etaHeckeMaxIdeal ^ n := by
  rw [etaHecke_jets.1]
  intro a b hab
  have hd : (etaHeckeIndex a b).degree = a + b := by
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two, etaHeckeIndex]
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ (hd ▸ hab), sub_self]

private theorem hecke_decompose (l : EtaHeckeR) (x : EtaHeckeCompleted) :
    x = heckeScalar (x.fst - l * x.snd) + etaHeckeZ l * heckeScalar x.snd := by
  apply TrivSqZeroExt.ext
  · simp [heckeScalar, etaHeckeZ, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul]
  · simp [heckeScalar, etaHeckeZ, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul]

private theorem hecke_polynomial_approximation (l : EtaHeckeR) (n : ℕ) (x : EtaHeckeCompleted) :
    ∃ y ∈ Algebra.adjoin (ZMod 2) (heckeGenerators l),
      x - y ∈ Ideal.map heckeScalar (etaHeckeMaxIdeal ^ n) := by
  let r := x.fst - l * x.snd
  let s := x.snd
  let p := MvPowerSeries.truncTotal n r
  let q := MvPowerSeries.truncTotal n s
  let y := heckeScalar (p : EtaHeckeR) + etaHeckeZ l * heckeScalar (q : EtaHeckeR)
  refine ⟨y, ?_, ?_⟩
  · exact Subalgebra.add_mem _ (polynomial_mem_hecke_adjoin l p)
      (Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp [heckeGenerators]))
        (polynomial_mem_hecke_adjoin l q))
  · have hx := hecke_decompose l x
    change x = heckeScalar r + etaHeckeZ l * heckeScalar s at hx
    rw [hx, show heckeScalar r + etaHeckeZ l * heckeScalar s - y =
        heckeScalar (r - (p : EtaHeckeR)) + etaHeckeZ l * heckeScalar (s - (q : EtaHeckeR)) by
      simp only [y, map_sub, mul_sub]
      abel]
    exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ (sub_truncTotal_mem_pow n r))
      (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (sub_truncTotal_mem_pow n s)))

private theorem window_invariant (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (d : ℕ) (x : EtaHeckeCompleted) :
    ∀ f ∈ windowSubmodule d, i.act x f ∈ windowSubmodule d := by
  have stable (y : EtaHeckeCompleted)
      (hy : y ∈ Algebra.adjoin (ZMod 2) (heckeGenerators i.lambda)) :
      ∀ f ∈ windowSubmodule d, i.act y f ∈ windowSubmodule d := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      simp only [heckeGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact prime_preserves_action i hDegree d _ 7 (by decide) (by decide) i.act_x
      · exact prime_preserves_action i hDegree d _ 13 (by decide) (by decide) i.act_y
      · exact prime_preserves_action i hDegree d _ 5 (by decide) (by decide) i.act_z
    | algebraMap a =>
      intro f hf
      rw [i.act.commutes, Algebra.algebraMap_eq_smul_one]
      simpa using (windowSubmodule d).smul_mem a hf
    | add y z hy hz ihy ihz =>
      intro f hf
      rw [map_add, LinearMap.add_apply]
      exact (windowSubmodule d).add_mem (ihy f hf) (ihz f hf)
    | mul y z hy hz ihy ihz =>
      intro f hf
      rw [map_mul, mul_apply_eq_comp]
      exact ihy _ (ihz f hf)
  obtain ⟨n, hn⟩ := windowAnn_contains_pow i hDegree d
  obtain ⟨y, hy, hxy⟩ := hecke_polynomial_approximation i.lambda n x
  intro f hf
  have hz : i.act (x - y) f = 0 := hn hxy f hf
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
  rw [hz]
  exact stable y hy f hf

private def restrictToWindow (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound) (d : ℕ) :
    EtaHeckeCompleted →ₐ[ZMod 2] Module.End (ZMod 2) (etaCoprimeTrunc d) where
  toFun r := (etaCoprimeSpan.subtype.comp ((i.act r).comp
      (Submodule.inclusion (window_le_span d)))).codRestrict (etaCoprimeTrunc d)
    (fun f ↦ window_invariant i hDegree d r ⟨f.val, window_le_span d f.property⟩ f.property)
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change (i.act 1 ⟨f.val, _⟩).val = f.val
    rw [map_one]
    rfl
  map_mul' r s := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change (i.act (r * s) ⟨f.val, _⟩).val = (i.act r (i.act s ⟨f.val, _⟩)).val
    rw [map_mul, mul_apply_eq_comp]
  map_zero' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change (i.act 0 ⟨f.val, _⟩).val = 0
    rw [map_zero]
    rfl
  map_add' r s := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change (i.act (r + s) ⟨f.val, _⟩).val = (i.act r ⟨f.val, _⟩).val + (i.act s ⟨f.val, _⟩).val
    rw [map_add, LinearMap.add_apply]
    rfl
  commutes' a := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change (i.act (algebraMap (ZMod 2) EtaHeckeCompleted a) ⟨f.val, _⟩).val = a • f.val
    rw [i.act.commutes, Algebra.algebraMap_eq_smul_one]
    rfl

private theorem restrictToWindow_apply (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (d : ℕ) (x : EtaHeckeCompleted) (f : etaCoprimeSpan) (f' : etaCoprimeTrunc d)
    (h : f.val = f'.val) : (restrictToWindow i hDegree d x f').val = (i.act x f).val := by
  change (i.act x ⟨f'.val, _⟩).val = (i.act x f).val
  rw [show (⟨f'.val, window_le_span d f'.property⟩ : etaCoprimeSpan) = f from Subtype.ext h.symm]

private theorem restrictToWindow_ker (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (d : ℕ) : RingHom.ker (restrictToWindow i hDegree d).toRingHom = windowAnn i d := by
  ext r
  rw [RingHom.mem_ker]
  change restrictToWindow i hDegree d r = 0 ↔ ∀ f ∈ windowSubmodule d, i.act r f = 0
  constructor
  · intro hr f hf
    apply Subtype.ext
    have he := restrictToWindow_apply i hDegree d r f ⟨f.val, hf⟩ rfl
    rw [hr] at he
    exact he.symm
  · intro hr
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    have he := restrictToWindow_apply i hDegree d r ⟨f.val, window_le_span d f.property⟩ f rfl
    rw [hr _ f.property] at he
    exact he

private theorem restrictToWindow_range (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (d : ℕ) : (restrictToWindow i hDegree d).range = etaWindowHeckeAlgebra d := by
  let ρ := restrictToWindow i hDegree d
  have hprime (x : EtaHeckeCompleted) (p : ℕ)
      (hx : ∀ f : etaCoprimeSpan, (i.act x f).val = etaHecke p f.val) (f : etaCoprimeTrunc d) :
      (ρ x f).val = etaHecke p f.val :=
    (restrictToWindow_apply i hDegree d x ⟨f.val, window_le_span d f.property⟩ f rfl).trans (hx _)
  apply le_antisymm
  · have hadjoin : Algebra.adjoin (ZMod 2) (heckeGenerators i.lambda) ≤
        (etaWindowHeckeAlgebra d).comap ρ := by
      refine Algebra.adjoin_le ?_
      intro x hx
      change ρ x ∈ etaWindowHeckeAlgebra d
      apply Algebra.subset_adjoin
      simp only [heckeGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨7, by decide, by decide, hprime _ 7 i.act_x⟩
      · exact ⟨13, by decide, by decide, hprime _ 13 i.act_y⟩
      · exact ⟨5, by decide, by decide, hprime _ 5 i.act_z⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := windowAnn_contains_pow i hDegree d
    obtain ⟨y, hy, hxy⟩ := hecke_polynomial_approximation i.lambda n x
    have hzero : ρ (x - y) = 0 := by
      have hk : x - y ∈ RingHom.ker ρ.toRingHom := by
        rw [restrictToWindow_ker i hDegree d]
        exact hn hxy
      exact hk
    rw [map_sub, sub_eq_zero] at hzero
    change ρ x ∈ etaWindowHeckeAlgebra d
    rw [hzero]
    exact hadjoin hy
  · refine Algebra.adjoin_le ?_
    rintro T ⟨p, hp, hp₃, hT⟩
    have hc := (coprime_six_mod p 6 dvd_rfl).mpr (prime_coprime_six hp hp₃)
    have hcheck : ∀ r : Fin 6, r.val.Coprime 6 → r.val = 1 ∨ r.val = 5 := by decide
    rcases hcheck ⟨p % 6, Nat.mod_lt p (by decide)⟩ hc with h | h
    · obtain ⟨r, _, hr⟩ := i.prime_one p hp hp₃ h
      refine ⟨heckeScalar r, LinearMap.ext fun f ↦ Subtype.ext ?_⟩
      exact (hprime _ p hr f).trans (hT f).symm
    · obtain ⟨r, hr⟩ := i.prime_five p hp hp₃ h
      refine ⟨etaHeckeZ i.lambda * heckeScalar r, LinearMap.ext fun f ↦ Subtype.ext ?_⟩
      exact (hprime _ p hr f).trans (hT f).symm

private theorem windowAnn_cofinal (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (n : ℕ) : ∃ d, windowAnn i d ≤ Ideal.map heckeScalar (etaHeckeMaxIdeal ^ n) := by
  have : CompactSpace EtaHeckeCompleted := etaHecke_jets.2.1
  let V (d : ℕ) : Set EtaHeckeCompleted := windowAnn i d
  have hanti : Antitone V := by
    intro a b hab r hr f hf
    exact hr f (window_mono hab hf)
  have hclosed (d : ℕ) : IsClosed (V d) := by
    obtain ⟨m, hm⟩ := windowAnn_contains_pow i hDegree d
    have hnh : V d ∈ 𝓝 (0 : EtaHeckeCompleted) :=
      etaHecke_jets.2.2.2.1.mem_iff.mpr ⟨m, trivial, hm⟩
    exact (windowAnn i d).toAddSubgroup.isClosed_of_isOpen
      ((windowAnn i d).toAddSubgroup.isOpen_of_mem_nhds hnh)
  have hzero : (⋂ d, V d) ⊆ {0} := by
    intro r hr
    rw [Set.mem_iInter] at hr
    rw [Set.mem_singleton_iff]
    apply i.faithful
    rw [map_zero]
    apply LinearMap.ext
    intro f
    obtain ⟨d, hd⟩ := exists_window f
    exact hr d f hd
  have hn : (Ideal.map heckeScalar (etaHeckeMaxIdeal ^ n) : Set EtaHeckeCompleted) ∈
      𝓝 (0 : EtaHeckeCompleted) :=
    etaHecke_jets.2.2.2.1.mem_iff.mpr ⟨n, trivial, subset_rfl⟩
  have hn' : (Ideal.map heckeScalar (etaHeckeMaxIdeal ^ n) : Set EtaHeckeCompleted) ∈
      𝓝ˢ ({0} : Set EtaHeckeCompleted) := by rwa [nhdsSet_singleton]
  exact exists_subset_nhds_of_compactSpace hanti.directed_ge hclosed (nhdsSet_mono hzero hn')

/-- Each finite window in `sec:translation` is invariant under the full Hecke action.
Restriction is onto the window Hecke algebra, and the restriction kernels and extended ideal
powers are cofinal in one another. -/
@[blueprint "lem_trace_window_restriction"]
theorem etaHecke_window_restriction (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound) :
    (∀ (d : ℕ) (x : EtaHeckeCompleted) (f : etaCoprimeSpan), f.val ∈ etaCoprimeTrunc d →
      (i.act x f).val ∈ etaCoprimeTrunc d) ∧
    ∃ ρ : (d : ℕ) → EtaHeckeCompleted →ₐ[ZMod 2] Module.End (ZMod 2) (etaCoprimeTrunc d),
      (∀ (d : ℕ) (x : EtaHeckeCompleted) (f : etaCoprimeSpan) (f' : etaCoprimeTrunc d),
        f.val = f'.val → (ρ d x f').val = (i.act x f).val) ∧
      (∀ d, (ρ d).range = etaWindowHeckeAlgebra d) ∧
      (∀ d, ∃ n : ℕ, Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ n) ≤
        RingHom.ker (ρ d).toRingHom) ∧
      (∀ n : ℕ, ∃ d, RingHom.ker (ρ d).toRingHom ≤
        Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ n)) := by
  refine ⟨window_invariant i hDegree, restrictToWindow i hDegree,
    restrictToWindow_apply i hDegree, restrictToWindow_range i hDegree, ?_, ?_⟩
  · intro d
    rw [restrictToWindow_ker i hDegree d]
    exact windowAnn_contains_pow i hDegree d
  · intro n
    simpa only [restrictToWindow_ker i hDegree] using windowAnn_cofinal i hDegree n

end PartitionParityEtaPowers.Trace
