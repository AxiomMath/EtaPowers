/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Completed.Realizes
public import PartitionParityEtaPowers.Trace.Core.Cyclores
public import PartitionParityEtaPowers.Trace.Frobenius.Piece
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Trace.Completed.Jets
import PartitionParityEtaPowers.Trace.Completed.WindowRestriction
import PartitionParityEtaPowers.Trace.Core.EtaSupport
import PartitionParityEtaPowers.Trace.Field.ReducedHecke
import PartitionParityEtaPowers.Trace.Frobenius.Lift
import PartitionParityEtaPowers.Trace.Frobenius.PrimeApprox
import PartitionParityEtaPowers.Trace.Frobenius.Representative

/-! # Cyclotomic grades of absolute trace values -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped BigOperators

private abbrev MonomialIndex := Fin 2 →₀ ℕ

private noncomputable abbrev heckeScalar : EtaHeckeR →+* EtaHeckeCompleted :=
  algebraMap EtaHeckeR EtaHeckeCompleted

private theorem index_coordinates (a b : ℕ) :
    etaHeckeIndex a b 0 = a ∧ etaHeckeIndex a b 1 = b := by
  simp [etaHeckeIndex]

private theorem index_eq (m : MonomialIndex) : etaHeckeIndex (m 0) (m 1) = m := by
  ext j
  fin_cases j
  · exact (index_coordinates _ _).1
  · exact (index_coordinates _ _).2

private theorem index_degree (a b : ℕ) : (etaHeckeIndex a b).degree = a + b := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, (index_coordinates _ _).1,
    (index_coordinates _ _).2]

private theorem coeff_vanish_of_grade {b n : ℕ} {f : EtaForm} (hf : f ∈ etaGrade b)
    (hn : n % 24 ≠ b) : PowerSeries.coeff n f = 0 := by
  have hle : etaGrade b ≤ (PowerSeries.coeff (R := ZMod 2) n).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact LinearMap.mem_ker.mpr ((eta_support.1 j).2 n (.inr (hj ▸ hn)))
  exact LinearMap.mem_ker.mp (hle hf)

private theorem hecke_maps_grade (hDegree : EtaMonskyDegreeBound) {p b : ℕ}
    (hp : p.Prime) (hp₃ : 3 < p) (hb : b.Coprime 6) {f : EtaForm}
    (hf : f ∈ etaGrade (b % 24)) : etaHecke p f ∈ etaGrade (p * b % 24) := by
  refine (show etaGrade (b % 24) ≤ (etaGrade (p * b % 24)).comap (etaHecke p) from
    Submodule.span_le.mpr ?_) hf
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  have hj₆ := (mod24_coprime j).mp (hj.symm ▸ (mod24_coprime b).mpr hb)
  have hres : p * j % 24 = p * b % 24 := by
    rw [← Nat.mul_mod_mod p j 24, hj, Nat.mul_mod_mod]
  have ht := hDegree p j hp hp₃ hj₆
  rw [hres] at ht
  change etaHecke p (etaSeries ^ j) ∈ etaGrade (p * b % 24)
  refine Submodule.span_mono ?_ ht
  rintro _ ⟨⟨k, _, hk⟩, rfl⟩
  exact ⟨⟨k.val, hk⟩, rfl⟩

private theorem hecke_pow_maps_grade (hDegree : EtaMonskyDegreeBound) {p b : ℕ}
    (hp : p.Prime) (hp₃ : 3 < p) (hp₆ : p.Coprime 6) (hb : b.Coprime 6)
    {f : EtaForm} (hf : f ∈ etaGrade (b % 24)) (a : ℕ) :
    (etaHecke p ^ a) f ∈ etaGrade (p ^ a * b % 24) := by
  induction a with
  | zero => simpa using hf
  | succ a ih =>
    have ht := hecke_maps_grade hDegree hp hp₃ ((hp₆.pow_left a).mul_left hb) ih
    rw [pow_succ' (etaHecke p), mul_apply_eq_comp, pow_succ' p, mul_assoc]
    exact ht

private theorem act_pow (i : MonskyHeckeAction) (A : EtaHeckeCompleted)
    (L : Module.End (ZMod 2) EtaForm) (hA : ∀ f : etaCoprimeSpan, (i.act A f).val = L f.val)
    (a : ℕ) (f : etaCoprimeSpan) : (i.act (A ^ a) f).val = (L ^ a) f.val := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', pow_succ', map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hA, ih]

private theorem monomial_one_eq (m : MonomialIndex) :
    MvPowerSeries.monomial m (1 : ZMod 2) = etaHeckeX ^ m 0 * etaHeckeY ^ m 1 := by
  rw [etaHeckeX, etaHeckeY, MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_pow,
    MvPowerSeries.monomial_pow, one_pow, one_pow, MvPowerSeries.monomial_mul_monomial, mul_one]
  have hm : m = m 0 • Finsupp.single 0 1 + m 1 • Finsupp.single 1 1 := by
    simpa [etaHeckeIndex, Finsupp.smul_single] using (index_eq m).symm
  exact congrArg (fun k ↦ MvPowerSeries.monomial k (1 : ZMod 2)) hm

private theorem act_monomial_grade (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (m : MonomialIndex) (j : ℕ) (hj : j.Coprime 6) (f : etaCoprimeSpan)
    (hf : f.val = etaSeries ^ j) :
    (i.act (heckeScalar (MvPowerSeries.monomial m 1)) f).val ∈
      etaGrade (7 ^ m 0 * (13 ^ m 1 * j) % 24) := by
  rw [monomial_one_eq, map_mul heckeScalar, map_mul i.act, map_pow heckeScalar, map_pow heckeScalar,
    mul_apply_eq_comp, act_pow i _ _ i.act_x, act_pow i _ _ i.act_y, hf]
  have h : etaSeries ^ j ∈ etaGrade (j % 24) := Submodule.subset_span ⟨⟨j, rfl⟩, rfl⟩
  exact hecke_pow_maps_grade hDegree (by decide) (by decide) (by decide)
    (((by decide : (13 : ℕ).Coprime 6).pow_left (m 1)).mul_left hj)
    (hecke_pow_maps_grade hDegree (by decide) (by decide) (by decide) hj h (m 1)) (m 0)

private theorem act_z_monomial_grade (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (m : MonomialIndex) (j : ℕ) (hj : j.Coprime 6) (f : etaCoprimeSpan)
    (hf : f.val = etaSeries ^ j) :
    (i.act (etaHeckeZ i.lambda * heckeScalar (MvPowerSeries.monomial m 1)) f).val ∈
      etaGrade (5 * (7 ^ m 0 * (13 ^ m 1 * j)) % 24) := by
  rw [map_mul, mul_apply_eq_comp, i.act_z]
  exact hecke_maps_grade hDegree (by decide) (by decide)
    (((by decide : (7 : ℕ).Coprime 6).pow_left (m 0)).mul_left
      (((by decide : (13 : ℕ).Coprime 6).pow_left (m 1)).mul_left hj))
    (act_monomial_grade i hDegree m j hj f hf)

private noncomputable def truncateR (s : Finset MonomialIndex) (r : EtaHeckeR) : EtaHeckeR :=
  ∑ m ∈ s, MvPowerSeries.monomial m (MvPowerSeries.coeff m r)

private theorem coeff_truncateR (s : Finset MonomialIndex) (r : EtaHeckeR) {m : MonomialIndex}
    (hm : m ∈ s) : MvPowerSeries.coeff m (truncateR s r) = MvPowerSeries.coeff m r := by
  classical
  rw [truncateR, map_sum, Finset.sum_eq_single_of_mem m hm]
  · simp
  · intro n _ hne
    simp [MvPowerSeries.coeff_monomial, Ne.symm hne]

private theorem split_coords (l : EtaHeckeR) (x : EtaHeckeCompleted) :
    x = heckeScalar (x.fst - l * x.snd) + etaHeckeZ l * heckeScalar x.snd := by
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, etaHeckeZ, sub_add_cancel]

private theorem exists_act_sum (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (f : etaCoprimeSpan) : ∃ s : Finset MonomialIndex, ∀ x : EtaHeckeCompleted,
      i.act x f =
        (∑ m ∈ s, i.act (heckeScalar (MvPowerSeries.monomial m
          (MvPowerSeries.coeff m (x.fst - i.lambda * x.snd)))) f) +
        ∑ m ∈ s, i.act (etaHeckeZ i.lambda * heckeScalar (MvPowerSeries.monomial m
          (MvPowerSeries.coeff m x.snd))) f := by
  classical
  obtain ⟨_, ρ, hρ, _, hn, _⟩ := etaHecke_window_restriction i hDegree
  obtain ⟨d, hd⟩ := exists_etaCoprimeTrunc_of_mem f.property
  obtain ⟨n, hn⟩ := hn d
  let s := (Finsupp.finite_of_degree_lt n (σ := Fin 2)).toFinset
  have hmem (r : EtaHeckeR) : r - truncateR s r ∈ etaHeckeMaxIdeal ^ n := by
    apply (etaHecke_jets.1 n _).mpr
    intro a b hab
    have hs : etaHeckeIndex a b ∈ s := by
      simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, index_degree] using hab
    rw [map_sub, coeff_truncateR s r hs, sub_self]
  refine ⟨s, fun x ↦ ?_⟩
  let u := x.fst - i.lambda * x.snd
  let v := x.snd
  let y := heckeScalar (truncateR s u) + etaHeckeZ i.lambda * heckeScalar (truncateR s v)
  have hxy : x - y ∈ (etaHeckeMaxIdeal ^ n).map heckeScalar := by
    have hu := Ideal.mem_map_of_mem heckeScalar (hmem u)
    have hv := Ideal.mem_map_of_mem heckeScalar (hmem v)
    have hsplit : x - y = heckeScalar (u - truncateR s u) +
        etaHeckeZ i.lambda * heckeScalar (v - truncateR s v) := by
      simp only [y, map_sub, mul_sub]
      rw [← add_sub_add_comm, ← split_coords i.lambda x]
    rw [hsplit]
    exact Ideal.add_mem _ hu (Ideal.mul_mem_left _ _ hv)
  have hρxy : ρ d x = ρ d y := by
    have hz := RingHom.mem_ker.mp (hn hxy)
    change ρ d (x - y) = 0 at hz
    rwa [map_sub, sub_eq_zero] at hz
  have hact : i.act x f = i.act y f := by
    apply Subtype.ext
    rw [← hρ d x f ⟨f.val, hd⟩ rfl, ← hρ d y f ⟨f.val, hd⟩ rfl, hρxy]
  rw [hact]
  simp only [y, u, v, truncateR, map_add, map_sum, Finset.mul_sum, LinearMap.add_apply,
    LinearMap.sum_apply]

private def monomialGrade (m : MonomialIndex) : ZMod 24 := (7 : ZMod 24) ^ m 0 * 13 ^ m 1

private theorem mod_ne_of_cast_ne {n k : ℕ} (h : (n : ZMod 24) ≠ (k : ZMod 24)) :
    n % 24 ≠ k % 24 := fun hk ↦ h ((ZMod.natCast_eq_natCast_iff n k 24).mpr hk)

/-- On a coprime power, only monomials whose output grade matches `n` contribute to `[q^n]`.
Used to prove `eq:grades`. -/
private theorem coeff_act_eq_zero (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (j : ℕ) (hj : j.Coprime 6) (f : etaCoprimeSpan) (hf : f.val = etaSeries ^ j)
    (n : ℕ) (x : EtaHeckeCompleted)
    (h₀ : ∀ m, monomialGrade m * (j : ZMod 24) = (n : ZMod 24) →
      MvPowerSeries.coeff m (x.fst - i.lambda * x.snd) = 0)
    (h₁ : ∀ m, 5 * monomialGrade m * (j : ZMod 24) = (n : ZMod 24) →
      MvPowerSeries.coeff m x.snd = 0) :
    PowerSeries.coeff n (i.act x f).val = 0 := by
  obtain ⟨s, hs⟩ := exists_act_sum i hDegree f
  let ev := (PowerSeries.coeff (R := ZMod 2) n).comp etaCoprimeSpan.subtype
  change ev (i.act x f) = 0
  rw [hs, map_add, map_sum, map_sum]
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun m _ ↦ ?_)
    (Finset.sum_eq_zero fun m _ ↦ ?_)).trans (zero_add 0)
  · by_cases hc : MvPowerSeries.coeff m (x.fst - i.lambda * x.snd) = 0
    · simp [hc]
    have hone := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hc
    rw [hone]
    apply coeff_vanish_of_grade (act_monomial_grade i hDegree m j hj f hf)
    apply mod_ne_of_cast_ne
    simpa only [monomialGrade, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
      (fun h ↦ hc (h₀ m h.symm) : (n : ZMod 24) ≠ monomialGrade m * (j : ZMod 24))
  · by_cases hc : MvPowerSeries.coeff m x.snd = 0
    · simp [hc]
    have hone := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hc
    rw [hone]
    apply coeff_vanish_of_grade (act_z_monomial_grade i hDegree m j hj f hf)
    apply mod_ne_of_cast_ne
    simpa only [monomialGrade, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
      (fun h ↦ hc (h₁ m h.symm) : (n : ZMod 24) ≠ 5 * monomialGrade m * (j : ZMod 24))

private noncomputable def restrictGrade (l : EtaHeckeR) (b : ZMod 24) (x : EtaHeckeCompleted) :
    EtaHeckeCompleted := by
  classical
  let r : EtaHeckeR := fun m ↦ if monomialGrade m = b then
    MvPowerSeries.coeff m (x.fst - l * x.snd) else 0
  let s : EtaHeckeR := fun m ↦ if 5 * monomialGrade m = b then
    MvPowerSeries.coeff m x.snd else 0
  exact ⟨r + l * s, s⟩

private theorem coeff_restrictGrade (l : EtaHeckeR) (b : ZMod 24) (x : EtaHeckeCompleted)
    (m : MonomialIndex) :
    MvPowerSeries.coeff m ((restrictGrade l b x).fst - l * (restrictGrade l b x).snd) =
      (if monomialGrade m = b then MvPowerSeries.coeff m (x.fst - l * x.snd) else 0) ∧
    MvPowerSeries.coeff m (restrictGrade l b x).snd =
      (if 5 * monomialGrade m = b then MvPowerSeries.coeff m x.snd else 0) := by
  classical
  let r : EtaHeckeR := fun n ↦ if monomialGrade n = b then
    MvPowerSeries.coeff n (x.fst - l * x.snd) else 0
  let s : EtaHeckeR := fun n ↦ if 5 * monomialGrade n = b then
    MvPowerSeries.coeff n x.snd else 0
  change MvPowerSeries.coeff m (r + l * s - l * s) = r m ∧ MvPowerSeries.coeff m s = s m
  simp [MvPowerSeries.coeff_apply]

private theorem wrong_grade_zero (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (x : EtaHeckeCompleted)
    (hAct : ∀ f : etaCoprimeSpan, (i.act x f).val = etaHecke p f.val)
    (b : ZMod 24) (hb : b ≠ (p : ZMod 24)) : restrictGrade i.lambda b x = 0 := by
  classical
  let y := restrictGrade i.lambda b x
  change y = 0
  apply i.faithful
  rw [map_zero]
  apply LinearMap.ext
  rintro ⟨f, hf⟩
  change i.act y ⟨f, hf⟩ = 0
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨j, hj⟩, rfl⟩ := hf
    let f : etaCoprimeSpan := ⟨etaSeries ^ j, Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩⟩
    change i.act y f = 0
    apply Subtype.ext
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (i.act y f).val = PowerSeries.coeff n (0 : EtaForm)
    rw [map_zero]
    by_cases hn : (n : ZMod 24) = b * (j : ZMod 24)
    · have hu : IsUnit (j : ZMod 24) := by
        let a := ZMod.unitOfCoprime j (hj.pow_right 3 |>.of_dvd_right (by decide : 24 ∣ 6 ^ 3))
        exact ⟨a, ZMod.coe_unitOfCoprime _ _⟩
      have h₀ (m : MonomialIndex) (hm : monomialGrade m * (j : ZMod 24) = (n : ZMod 24)) :
          MvPowerSeries.coeff m ((x - y).fst - i.lambda * (x - y).snd) = 0 := by
        have hg := hu.mul_right_cancel (hm.trans hn)
        rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, mul_sub, sub_sub_sub_comm, map_sub,
          (coeff_restrictGrade i.lambda b x m).1, ite_eq_left hg, sub_self]
      have h₁ (m : MonomialIndex) (hm : 5 * monomialGrade m * (j : ZMod 24) = (n : ZMod 24)) :
          MvPowerSeries.coeff m (x - y).snd = 0 := by
        have hg := hu.mul_right_cancel (hm.trans hn)
        rw [TrivSqZeroExt.snd_sub, map_sub, (coeff_restrictGrade i.lambda b x m).2,
          ite_eq_left hg, sub_self]
      have hdiff := coeff_act_eq_zero i hDegree j hj f rfl n (x - y) h₀ h₁
      simp only [map_sub, LinearMap.sub_apply, Submodule.coe_sub, sub_eq_zero] at hdiff
      rw [← hdiff, hAct]
      apply coeff_vanish_of_grade (hecke_maps_grade hDegree hp hp₃ hj
        (show etaSeries ^ j ∈ etaGrade (j % 24) from Submodule.subset_span ⟨⟨j, rfl⟩, rfl⟩))
      apply mod_ne_of_cast_ne
      intro h
      apply hb
      exact hu.mul_right_cancel (hn.symm.trans (by simpa only [Nat.cast_mul] using h))
    · apply coeff_act_eq_zero i hDegree j hj f rfl n y
      · intro m hm
        rw [(coeff_restrictGrade i.lambda b x m).1, ite_eq_right]
        exact fun h ↦ hn (h ▸ hm.symm)
      · intro m hm
        rw [(coeff_restrictGrade i.lambda b x m).2, ite_eq_right]
        exact fun h ↦ hn (h ▸ hm.symm)
  | zero => exact map_zero _
  | add f g hf hg ihf ihg =>
    change i.act y ((⟨f, hf⟩ : etaCoprimeSpan) + ⟨g, hg⟩) = 0
    rw [map_add, ihf, ihg, add_zero]
  | smul a f hf ih =>
    change i.act y (a • (⟨f, hf⟩ : etaCoprimeSpan)) = 0
    rw [map_smul, ih, smul_zero]

private theorem prime_trace_piece (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (x : EtaHeckeCompleted)
    (hAct : ∀ f : etaCoprimeSpan, (i.act x f).val = etaHecke p f.val)
    (b : (ZMod 24)ˣ) (hb : (b : ZMod 24) = (p : ZMod 24)) : x ∈ tracePiece i.lambda b := by
  intro m
  constructor
  · intro hm
    have h := (coeff_restrictGrade i.lambda (monomialGrade m) x m).1
    rw [wrong_grade_zero i hDegree hp hp₃ x hAct _ (hb ▸ hm), ite_eq_left rfl] at h
    simpa using h.symm
  · intro hm
    have hm' : 5 * monomialGrade m ≠ (p : ZMod 24) := by
      simpa only [monomialGrade, ← mul_assoc, hb] using hm
    have h := (coeff_restrictGrade i.lambda (5 * monomialGrade m) x m).2
    rw [wrong_grade_zero i hDegree hp hp₃ x hAct _ hm', ite_eq_left rfl] at h
    simpa using h.symm

private theorem const_zero_of_mem_max {r : EtaHeckeR} (hr : r ∈ etaHeckeMaxIdeal) :
    MvPowerSeries.constantCoeff r = 0 := by
  have h := (etaHecke_jets.1 1 r).mp (by simpa only [pow_one] using hr) 0 0 (by decide)
  simpa only [etaHeckeIndex, Finsupp.single_zero, add_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using h

private theorem mem_max_of_const_zero {r : EtaHeckeR} (hr : MvPowerSeries.constantCoeff r = 0) :
    r ∈ etaHeckeMaxIdeal := by
  rw [← pow_one etaHeckeMaxIdeal, etaHecke_jets.1]
  intro a b hab
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst a b
  simpa only [etaHeckeIndex, Finsupp.single_zero, add_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hr

private theorem action_eq (i : MonskyHeckeAction) {x y : EtaHeckeCompleted}
    (h : ∀ f : etaCoprimeSpan, (i.act x f).val = (i.act y f).val) : x = y :=
  i.faithful (LinearMap.ext fun f ↦ Subtype.ext (h f))

private theorem prime_mod6 {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have hp₆ : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
    have h' : p ∣ 2 * 3 := h
    rcases hp.dvd_mul.mp h' with h₂ | h₃
    · have := Nat.le_of_dvd (by decide : 0 < 2) h₂
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h₃
      omega
  have hf : ∀ a : Fin 6, a.val.Coprime 6 → a.val = 1 ∨ a.val = 5 := by decide
  exact hf ⟨p % 6, Nat.mod_lt _ (by decide)⟩ (by simpa using hp₆)

private theorem prime_first_const (i : MonskyHeckeAction) {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p)
    (x : EtaHeckeCompleted) (hAct : ∀ f : etaCoprimeSpan, (i.act x f).val = etaHecke p f.val) :
    MvPowerSeries.constantCoeff x.fst = 0 := by
  rcases prime_mod6 hp hp₃ with h | h
  · obtain ⟨r, hr, ha⟩ := i.prime_one p hp hp₃ h
    rw [action_eq i fun f ↦ (hAct f).trans (ha f).symm]
    exact const_zero_of_mem_max hr
  · obtain ⟨r, ha⟩ := i.prime_five p hp hp₃ h
    rw [action_eq i fun f ↦ (hAct f).trans (ha f).symm]
    simp [etaHeckeZ, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul,
      const_zero_of_mem_max i.lambda_mem]

private noncomputable def fiveForm : etaCoprimeSpan :=
  ⟨etaSeries ^ 5, Submodule.subset_span ⟨⟨5, by decide⟩, rfl⟩⟩

private theorem max_acts_zero_on_five (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    {r : EtaHeckeR} (hr : r ∈ etaHeckeMaxIdeal) : i.act (heckeScalar r) fiveForm = 0 := by
  have hstep (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) (hb : 6 ≤ p * 5 % 24) :
      etaHecke p (etaSeries ^ 5) = 0 := by
    have hbot : etaTrunc 6 (p * 5 % 24) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j, _, hj⟩, rfl⟩
      have hlt := j.isLt
      have hle := Nat.mod_le j.val 24
      omega
    simpa using hbot (hDegree p 5 hp hp₃ (by decide))
  change r ∈ Submodule.span EtaHeckeR {etaHeckeX, etaHeckeY} at hr
  induction hr using Submodule.span_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    apply Subtype.ext
    rcases hz with rfl | rfl
    · rw [i.act_x]
      exact hstep 7 (by decide) (by decide) (by decide)
    · rw [i.act_y]
      exact hstep 13 (by decide) (by decide) (by decide)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul a b _ hb =>
    rw [smul_eq_mul, map_mul, map_mul, mul_apply_eq_comp, hb, map_zero]

private theorem coeff_one_hecke (p : ℕ) (f : EtaForm) :
    PowerSeries.coeff 1 (etaHecke p f) = PowerSeries.coeff p f := by
  simp [etaHecke]

/-- The constant term of the scalar multiplying `Z` is the first coefficient of its action
on `C^5`. Used in the grade calculation in `sec:translation`. -/
private theorem coeff_one_act_z (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (r : EtaHeckeR) :
    PowerSeries.coeff 1 (i.act (etaHeckeZ i.lambda * heckeScalar r) fiveForm).val =
      MvPowerSeries.constantCoeff r := by
  let a := MvPowerSeries.constantCoeff r
  have hr : r - MvPowerSeries.C a ∈ etaHeckeMaxIdeal :=
    mem_max_of_const_zero (by simp [a])
  have h := max_acts_zero_on_five i hDegree hr
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  have hscalar : heckeScalar (MvPowerSeries.C a) = algebraMap (ZMod 2) EtaHeckeCompleted a :=
    (IsScalarTower.algebraMap_apply (ZMod 2) EtaHeckeR EtaHeckeCompleted a).symm
  rw [map_mul, mul_apply_eq_comp, h, hscalar, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, map_smul]
  change PowerSeries.coeff 1 (a • (i.act (etaHeckeZ i.lambda) fiveForm).val) = a
  rw [map_smul, i.act_z, coeff_one_hecke]
  change a • etaCoeff 5 5 = a
  rw [(eta_support.1 5).1, smul_eq_mul, mul_one]

private theorem prime_second_const (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (x : EtaHeckeCompleted)
    (hAct : ∀ f : etaCoprimeSpan, (i.act x f).val = etaHecke p f.val)
    (hFive : EtaCmmFiveCoefficients) (hp₅ : (p : ZMod 24) = 5) :
    MvPowerSeries.constantCoeff x.snd = 1 := by
  have h24 : p % 24 = 5 := by
    simpa only [ZMod.val_natCast, show (5 : ZMod 24).val = 5 by decide] using
      congrArg ZMod.val hp₅
  have h6 : p % 6 = 5 := by omega
  obtain ⟨r, ha⟩ := i.prime_five p hp hp₃ h6
  have hx := action_eq i fun f ↦ (hAct f).trans (ha f).symm
  rw [hx]
  have hs : (etaHeckeZ i.lambda * heckeScalar r).snd = r := by
    simp [etaHeckeZ, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul,
      smul_eq_mul]
  rw [hs, ← coeff_one_act_z i hDegree r, ha, coeff_one_hecke]
  exact (hFive p hp hp₃).mpr h24

private theorem jet_coeff_eq (i : MonskyHeckeAction) (m : MonomialIndex)
    {x y : EtaHeckeCompleted}
    (h : x - y ∈ (etaHeckeMaxIdeal ^ (m 0 + m 1 + 1)).map heckeScalar) :
    MvPowerSeries.coeff m (x.fst - i.lambda * x.snd) =
      MvPowerSeries.coeff m (y.fst - i.lambda * y.snd) ∧
    MvPowerSeries.coeff m x.snd = MvPowerSeries.coeff m y.snd := by
  let d := m 0 + m 1 + 1
  let q : EtaHeckeCompleted →+* ReducedHecke d := Ideal.Quotient.mk _
  have hxy : q x = q y := Ideal.Quotient.eq.mpr h
  obtain ⟨jet, hjet⟩ := ((etaHecke_jets.2.2.2.2 i.lambda i.lambda_mem).1 d).1
  let k : {p : ℕ × ℕ // p.1 + p.2 < d} := ⟨(m 0, m 1), Nat.lt_succ_self _⟩
  have he (e : Fin 2) : etaHeckeCoeff i.lambda e (m 0) (m 1) x =
      etaHeckeCoeff i.lambda e (m 0) (m 1) y := by
    rw [← hjet x e k, ← hjet y e k, hxy]
  constructor
  · simpa [etaHeckeCoeff, etaHeckeCoordinate, smul_eq_mul, index_eq] using he 0
  · simpa [etaHeckeCoeff, etaHeckeCoordinate, index_eq] using he 1

/-- In `sec:translation`, the inclusions `eq:grades` give the cyclotomic grade of every
trace value. The constant coefficient of its first coordinate in `(1, ε)` vanishes.
The grade-five prime coefficient formula is needed only to show that the constant
coefficient of the second coordinate is one in grade five. -/
@[blueprint "lem_trace_grades"]
theorem trace_grades (i : MonskyHeckeAction) (c : CmmEtaTrace) (hDegree : EtaMonskyDegreeBound)
    (t : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted) (hRealizes : TraceRealizes i c t)
    (g : EtaAbsoluteGalois) :
    t g ∈ tracePiece i.lambda (cyclores 24 g) ∧
      MvPowerSeries.constantCoeff (t g).fst = 0 ∧
      (EtaCmmFiveCoefficients → (cyclores 24 g : ZMod 24) = 5 →
        MvPowerSeries.constantCoeff (etaHeckeSecond (t g)) = 1) := by
  have approx (m : MonomialIndex) : ∃ (p : ℕ) (x : EtaHeckeCompleted),
      p.Prime ∧ 3 < p ∧ (p : ZMod 24) = (cyclores 24 g : ZMod 24) ∧
      (∀ f : etaCoprimeSpan, (i.act x f).val = etaHecke p f.val) ∧
      MvPowerSeries.coeff m (x.fst - i.lambda * x.snd) =
        MvPowerSeries.coeff m ((t g).fst - i.lambda * (t g).snd) ∧
      MvPowerSeries.coeff m x.snd = MvPowerSeries.coeff m (t g).snd := by
    obtain ⟨p, hp, hp₃, hpχ, hmatch⟩ := trace_prime_approx i c hDegree t hRealizes g (m 0 + m 1 + 1)
    obtain ⟨⟨u, hu⟩, hAct⟩ := simultaneous_frobenius_lift p hp hp₃
    exact ⟨p, t u, hp, hp₃, hpχ, (hAct i c t hRealizes u hu).1,
      jet_coeff_eq i m (hmatch u hu)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m
    obtain ⟨p, x, hp, hp₃, hb, ha, h₀, h₁⟩ := approx m
    have h := prime_trace_piece i hDegree hp hp₃ x ha (cyclores 24 g) hb.symm
    exact ⟨fun hm ↦ h₀.symm.trans ((h m).1 hm), fun hm ↦ h₁.symm.trans ((h m).2 hm)⟩
  · obtain ⟨p, x, hp, hp₃, _, ha, h₀, _⟩ := approx 0
    have hlam := const_zero_of_mem_max i.lambda_mem
    simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, hlam,
      zero_mul, sub_zero] at h₀
    exact h₀.symm.trans (prime_first_const i hp hp₃ x ha)
  · intro hFive hg
    obtain ⟨p, x, hp, hp₃, hχ, ha, _, h₁⟩ := approx 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h₁
    exact h₁.symm.trans (prime_second_const i hDegree hp hp₃ x ha hFive (hχ.trans hg))

end PartitionParityEtaPowers.Trace
