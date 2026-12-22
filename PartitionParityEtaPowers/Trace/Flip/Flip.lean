/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Completed.Realizes
public import PartitionParityEtaPowers.Trace.Core.Cyclores
public import PartitionParityEtaPowers.Trace.Core.ProTwoGroup
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import PartitionParityEtaPowers.Objectives.Words
import PartitionParityEtaPowers.Trace.Completed.Jets
import PartitionParityEtaPowers.Trace.Completed.WindowRestriction
import PartitionParityEtaPowers.Trace.Core.EtaSupport
import PartitionParityEtaPowers.Trace.Flip.Corner
import PartitionParityEtaPowers.Trace.Flip.WordProjection
import PartitionParityEtaPowers.Trace.Frobenius.Lift
import PartitionParityEtaPowers.Trace.Words.CH
import PartitionParityEtaPowers.Trace.Words.Filtration

/-! # A simultaneous flip in one cyclotomic coset -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped BigOperators

local notation "𝓡" => EtaHeckeR
local notation "𝓐" => EtaHeckeCompleted
local notation "𝔪" => etaHeckeMaxIdeal
local notation "X₀" => etaHeckeX
local notation "Y₀" => etaHeckeY
local notation "ι₀" => algebraMap EtaHeckeR EtaHeckeCompleted

/-- The completed Hecke algebra has characteristic two. Used in `thm:toggle`. -/
local instance : CharP 𝓐 2 :=
  charP_of_injective_ringHom (algebraMap (ZMod 2) 𝓐).injective 2

private lemma word_mul_mem {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (E : Subalgebra R S) {I J : Ideal R} {a b : S}
    (ha : a ∈ I • E.toSubmodule) (hb : b ∈ J • E.toSubmodule) :
    a * b ∈ (I * J) • E.toSubmodule := by
  refine Submodule.smul_induction_on ha (p := fun a ↦ a * b ∈ (I * J) • E.toSubmodule) ?_ ?_
  · intro r hr a ha
    refine Submodule.smul_induction_on hb (p := fun b ↦ (r • a) * b ∈ (I * J) • E.toSubmodule) ?_ ?_
    · intro s hs b hb
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) (E.mul_mem ha hb)
    · intro b b' hb hb'
      rw [mul_add]
      exact Submodule.add_mem _ hb hb'
  · intro a a' ha ha'
    rw [add_mul]
    exact Submodule.add_mem _ ha ha'

private lemma word_mul_mem_right {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (E : Subalgebra R S) {I : Ideal R} {a b : S}
    (ha : a ∈ I • E.toSubmodule) (hb : b ∈ E) : a * b ∈ I • E.toSubmodule := by
  refine Submodule.smul_induction_on ha (p := fun a ↦ a * b ∈ I • E.toSubmodule) ?_ ?_
  · intro r hr a ha
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (E.mul_mem ha hb)
  · intro a a' ha ha'
    rw [add_mul]
    exact Submodule.add_mem _ ha ha'

private lemma word_mul_mem_left {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (E : Subalgebra R S) {I : Ideal R} {a b : S}
    (ha : a ∈ E) (hb : b ∈ I • E.toSubmodule) : a * b ∈ I • E.toSubmodule := by
  refine Submodule.smul_induction_on hb (p := fun b ↦ a * b ∈ I • E.toSubmodule) ?_ ?_
  · intro r hr b hb
    rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (E.mul_mem ha hb)
  · intro b b' hb hb'
    rw [mul_add]
    exact Submodule.add_mem _ hb hb'

private lemma hecke_monomial_mem (r s : ℕ) : X₀ ^ r * Y₀ ^ s ∈ 𝔪 ^ (r + s) := by
  have hx : X₀ ∈ 𝔪 := Ideal.subset_span (by simp)
  have hy : Y₀ ∈ 𝔪 := Ideal.subset_span (by simp)
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx r) (Ideal.pow_mem_pow hy s)

/-- Commuting the chosen word with `H` increases its leading `X` exponent.
Used in the construction of `eq:flip`. -/
private lemma commutator_word_error (t : GroupTrace TraceProTwo 𝓐) (H G U : TraceProTwo)
    (htH : t H = ι₀ X₀) (htG : t G = ι₀ Y₀)
    (htHG : ∃ c : 𝓡, t (H * G) = ι₀ (X₀ * Y₀ * c))
    (hU : U ∈ Subgroup.closure ({H, G} : Set TraceProTwo)) (r s : ℕ) :
    let E := (t.wordAlgebra 𝓡 H G).toSubmodule
    let D := t.groupImage H * t.groupImage G + t.groupImage G * t.groupImage H
    let B := t.groupImage U + 1
    B ∈ (Ideal.span {X₀ * Y₀} : Ideal 𝓡) • E →
    B - (X₀ ^ r * Y₀ ^ s) • D ∈ 𝔪 ^ (r + s + 2) • E →
    let w := U * H * U⁻¹ * H⁻¹
    t.groupImage w + 1 ∈ (Ideal.span {X₀ * Y₀} : Ideal 𝓡) • E ∧
    t.groupImage w + 1 - (X₀ ^ (r + 1) * Y₀ ^ s) • (D * t.groupImage H⁻¹) ∈
      𝔪 ^ (r + s + 3) • E := by
  intro E D B hB hF w
  let V := t.wordAlgebra 𝓡 H G
  let P := t.groupImage H
  let Q := t.groupImage U⁻¹
  let P' := t.groupImage H⁻¹
  let L := (X₀ ^ r * Y₀ ^ s) • D
  let L' := (X₀ ^ (r + 1) * Y₀ ^ s) • D
  let K := P * B + B * P
  let I : Ideal 𝓡 := Ideal.span {X₀ * Y₀}
  have hneg (z : t.TraceAlgebra) : -z = z := by
    rw [← one_smul 𝓐 z, ← neg_smul, CharTwo.neg_eq]
  obtain ⟨hword, hD, hbracket⟩ := word_algebra_filtration t H G X₀ Y₀ htH htG htHG
  have hP : P ∈ V := hword H (Subgroup.subset_closure (by simp))
  have hQ : Q ∈ V := hword U⁻¹ (Subgroup.inv_mem _ hU)
  have hP' : P' ∈ V := hword H⁻¹ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  have hUQ : t.groupImage U * Q = 1 := by simp [Q, ← map_mul]
  have hHP : P * P' = 1 := by simp [P, P', ← map_mul]
  have hrel : t.groupImage w + 1 = K * Q * P' := by
    have hcancel : P * Q * P' + P * Q * P' = 0 := by
      simpa only [hneg] using neg_add_cancel (P * Q * P')
    have hprod : t.groupImage U * P * Q * P' = t.groupImage w := by simp [w, P, Q, P']
    symm
    calc
      K * Q * P' = t.groupImage U * P * Q * P' + P * t.groupImage U * Q * P' +
          (P * Q * P' + P * Q * P') := by dsimp only [K, B]; noncomm_ring
      _ = t.groupImage w + 1 := by rw [hprod, mul_assoc P (t.groupImage U) Q, hUQ,
        mul_one, hHP, hcancel, add_zero]
  have hKI : K ∈ I • E := Submodule.add_mem _ (word_mul_mem_left V hP hB)
    (word_mul_mem_right V hB hP)
  refine ⟨?_, ?_⟩
  · rw [hrel]
    exact word_mul_mem_right V (word_mul_mem_right V hKI hQ) hP'
  obtain ⟨hbrD, hbr⟩ := hbracket H (Or.inl rfl)
  have hlead : P * L + L * P = L' := by
    dsimp only [L, L', P]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hbrD, htH, IsScalarTower.algebraMap_smul,
      smul_smul, pow_succ]
    rw [mul_right_comm]
  have hKerr : K - L' ∈ 𝔪 ^ (r + s + 3) • E := by
    have h := hbr (r + s + 2) (B - L) hF
    change P * (B - L) + (B - L) * P ∈ 𝔪 ^ (r + s + 3) • E at h
    rw [show P * (B - L) + (B - L) * P = K - L' by rw [← hlead]; dsimp only [K]; noncomm_ring] at h
    exact h
  have hLmem (a b : ℕ) : (X₀ ^ a * Y₀ ^ b) • D ∈ 𝔪 ^ (a + b + 1) • E := by
    rw [pow_succ, Submodule.mul_smul]
    exact Submodule.smul_mem_smul (hecke_monomial_mem a b) hD
  have hBm : B ∈ 𝔪 ^ (r + s + 1) • E := by
    have hle : 𝔪 ^ (r + s + 2) ≤ 𝔪 ^ (r + s + 1) := Ideal.pow_le_pow_right (by omega)
    have h := Submodule.add_mem _ (Submodule.smul_mono hle le_rfl hF) (hLmem r s)
    simpa only [sub_add_cancel] using h
  have hQdiff : Q - 1 ∈ 𝔪 ^ (r + s + 1) • E := by
    have h := word_mul_mem_right V hBm hQ
    change B * Q ∈ 𝔪 ^ (r + s + 1) • E at h
    rw [show B * Q = Q - 1 by
      simp only [B, add_mul, hUQ, one_mul, sub_eq_add_neg, hneg, add_comm]] at h
    exact h
  have herrQ : L' * (Q - 1) ∈ 𝔪 ^ (r + s + 3) • E := by
    have h := word_mul_mem V (hLmem (r + 1) s) hQdiff
    rw [← pow_add] at h
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl h
  have hsum := Submodule.add_mem _ (word_mul_mem_right V hKerr hQ) herrQ
  have hsum' := word_mul_mem_right V hsum hP'
  rw [hrel, ← smul_mul_assoc]
  convert hsum' using 1
  dsimp only [L']
  noncomm_ring

private lemma hecke_index_coordinates (n : Fin 2 →₀ ℕ) : etaHeckeIndex (n 0) (n 1) = n := by
  ext j
  fin_cases j <;> simp [etaHeckeIndex]

private lemma hecke_monomial (a b : ℕ) :
    X₀ ^ a * Y₀ ^ b = MvPowerSeries.monomial (etaHeckeIndex a b) (1 : ZMod 2) := by
  simp only [etaHeckeX, etaHeckeY, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
    etaHeckeIndex, mul_one]

/-- A jet in `XYR` strictly above the terminal degree acts trivially on the form.
Used to evaluate `eq:flip`. -/
private lemma act_high_positive (i : MonskyHeckeAction) (hDegree : EtaMonskyDegreeBound)
    (f : etaCoprimeSpan) (d : ℕ)
    (hkill : ∀ u v : ℕ, 0 < u → 0 < v → d < u + v →
      i.act ((ι₀ X₀) ^ u * (ι₀ Y₀) ^ v) f = 0)
    (z : 𝓡) (hz : z ∈ (Ideal.span {X₀ * Y₀} : Ideal 𝓡)) (hz' : z ∈ 𝔪 ^ (d + 1)) :
    i.act (ι₀ z) f = 0 := by
  obtain ⟨a, ha⟩ := exists_etaCoprimeTrunc_of_mem f.property
  obtain ⟨ρ, hρ, _, hker, _⟩ := (etaHecke_window_restriction i hDegree).2
  obtain ⟨n, hn⟩ := hker a
  let q := MvPowerSeries.truncTotal n z
  have hdiff : z - (q : 𝓡) ∈ 𝔪 ^ n := by
    apply (etaHecke_jets.1 _ _).2
    intro u v huv
    have hd : (etaHeckeIndex u v).degree < n := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two, etaHeckeIndex] using huv
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hd, sub_self]
  have hzero : ρ a (ι₀ (z - (q : 𝓡))) = 0 :=
    RingHom.mem_ker.mp (hn (Ideal.mem_map_of_mem ι₀ hdiff))
  have hdiffAct : i.act (ι₀ (z - (q : 𝓡))) f = 0 := by
    apply Subtype.ext
    rw [← hρ a _ f ⟨f.val, ha⟩ rfl, hzero]
    rfl
  have hqAct : i.act (ι₀ (q : 𝓡)) f = 0 := by
    have hq : (q : 𝓡) = ∑ t ∈ q.support, MvPowerSeries.monomial t (q.coeff t) := by
      simpa only [map_sum, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_monomial] using
        congrArg MvPolynomial.coeToMvPowerSeries.ringHom q.support_sum_monomial_coeff.symm
    rw [hq, map_sum, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro t ht
    have htne := MvPolynomial.mem_support_iff.mp ht
    have htd : t.degree < n := by
      by_contra! h
      exact htne (by simp [q, MvPowerSeries.coeff_truncTotal_eq_ite, h])
    have htc : q.coeff t = MvPowerSeries.coeff t z := MvPowerSeries.coeff_truncTotal _ htd
    have hpos : 0 < t 0 ∧ 0 < t 1 := by
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hz
      have hle : etaHeckeIndex 1 1 ≤ t := by
        by_contra h
        apply htne
        rw [htc, hv, ← pow_one X₀, ← pow_one Y₀, hecke_monomial, MvPowerSeries.coeff_monomial_mul,
          ite_eq_right h]
      exact ⟨Nat.succ_le_iff.mp (by simpa [etaHeckeIndex] using hle 0),
        Nat.succ_le_iff.mp (by simpa [etaHeckeIndex] using hle 1)⟩
    have hhigh : d < t 0 + t 1 := by
      by_contra! h
      exact htne (htc.trans (by
        rw [← hecke_index_coordinates t]
        exact (etaHecke_jets.1 _ _).1 hz' _ _ (by omega)))
    have hmon : MvPowerSeries.monomial t (q.coeff t) =
        MvPowerSeries.C (q.coeff t) * (X₀ ^ t 0 * Y₀ ^ t 1) := by
      rw [hecke_monomial, hecke_index_coordinates, ← MvPowerSeries.monomial_zero_eq_C_apply,
        MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
    rw [hmon, map_mul, map_mul, mul_apply_eq_comp, map_mul, map_pow, map_pow,
      hkill _ _ hpos.1 hpos.2 hhigh, map_zero]
  rw [← sub_add_cancel z (q : 𝓡), map_add, map_add, LinearMap.add_apply, hdiffAct, hqAct, add_zero]

/-- The simultaneous translation in the proof of `thm:toggle`: for a form not killed by
`XY`, one element of the cyclotomic kernel flips the first coefficient of its trace
evaluation at every element of its grade coset. -/
@[blueprint "lem_trace_flip"]
theorem exists_trace_flip (i : MonskyHeckeAction) (c : CmmEtaTrace)
    (hBasis : EtaMonskyAdaptedBasis) (hDegree : EtaMonskyDegreeBound)
    (hFive : EtaCmmFiveCoefficients)
    (tAbs : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted) (hRealizes : TraceRealizes i c tAbs)
    (t : GroupTrace TraceProTwo EtaHeckeCompleted) (χ : TraceProTwo →* (ZMod 24)ˣ)
    (ht : ∀ g : EtaAbsoluteGalois, t (toProTwo g) = tAbs g)
    (hχ : χ.comp toProTwo = cyclores 24)
    (b : ℕ) (hb : b = 5 ∨ b = 11) (f : etaCoprimeSpan) (hf : f.val ∈ etaGrade b)
    (hxy : etaXY f.val ≠ 0) :
    ∃ w ∈ χ.ker, ∀ h : TraceProTwo, (χ h : ZMod 24) = (b : ZMod 24) →
      PowerSeries.coeff 1 (i.act (t (h * w)) f).val +
        PowerSeries.coeff 1 (i.act (t h) f).val = 1 := by
  obtain ⟨r, s, hr, hs, _, hkill, heven, hr₅, hr₁₁, hcoeff⟩ :=
    terminal_positive_shift i hBasis hDegree b hb f hf hxy
  obtain ⟨u₇, h₇⟩ := (simultaneous_frobenius_lift 7 (by decide) (by decide)).1
  obtain ⟨u₁₃, h₁₃⟩ := (simultaneous_frobenius_lift 13 (by decide) (by decide)).1
  let H := toProTwo u₇
  let G := toProTwo u₁₃
  let E := (t.wordAlgebra 𝓡 H G).toSubmodule
  let D := t.groupImage H * t.groupImage G + t.groupImage G * t.groupImage H
  let I : Ideal 𝓡 := Ideal.span {X₀ * Y₀}
  let T (h : TraceProTwo) : t.TraceAlgebra →ₗ[𝓡] 𝓐 :=
    { toFun := fun B ↦ t.quotientTrace (t.groupImage h * B)
      map_add' := fun _ _ ↦ by rw [mul_add, map_add]
      map_smul' := fun r B ↦ by
        rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul (A := 𝓐) r (t.groupImage h * B),
          map_smul, IsScalarTower.algebraMap_smul, RingHom.id_apply] }
  let S (h : TraceProTwo) : t.TraceAlgebra →ₗ[𝓡] 𝓡 := etaHeckeSecond.comp (T h)
  obtain ⟨htH, htG, htHG, htranslate, hproj₁₁, hproj₅⟩ :=
    translated_word_projection i c hDegree hFive tAbs hRealizes t χ ht hχ u₇ u₁₃ h₇ h₁₃
  have hsodd : Odd (s - 1) := by rw [Nat.odd_iff]; have := Nat.even_iff.mp heven; omega
  have hword : ∃ w ∈ χ.ker, ∃ V : t.TraceAlgebra,
      t.groupImage w + 1 ∈ I • E ∧
      t.groupImage w + 1 - (X₀ ^ r * Y₀ ^ (s - 1)) • V ∈ 𝔪 ^ (r + s + 1) • E ∧
      ∀ h : TraceProTwo, (χ h : ZMod 24) = (b : ZMod 24) → S h V - Y₀ ∈ 𝔪 ^ 2 := by
    rcases hb with hb₅ | hb₁₁
    · have hrodd : Odd (r - 1) := by rw [Nat.odd_iff]; have := Nat.even_iff.mp (hr₅ hb₅); omega
      obtain ⟨U, hU, hχU, hB, hF⟩ := exists_word_with_leading_commutator t χ H G X₀ Y₀
        htH htG htHG (r - 1) (s - 1) hrodd hsodd
      let w := U * H * U⁻¹ * H⁻¹
      refine ⟨w, MonoidHom.mem_ker.mpr (by simp [w, hχU]), D * t.groupImage H⁻¹, ?_, ?_, ?_⟩
      · exact (commutator_word_error t H G U htH htG htHG hU _ _ hB hF).1
      · simpa only [Nat.sub_add_cancel (show 1 ≤ r by omega),
          show r - 1 + (s - 1) + 3 = r + s + 1 by omega] using
          (commutator_word_error t H G U htH htG htHG hU _ _ hB hF).2
      · intro h hh
        exact hproj₅ h (by simpa [hb₅] using hh)
    · obtain ⟨U, _, hχU, hB, hF⟩ := exists_word_with_leading_commutator t χ H G X₀ Y₀
        htH htG htHG r (s - 1) (hr₁₁ hb₁₁) hsodd
      refine ⟨U, MonoidHom.mem_ker.mpr hχU, D, hB, ?_, ?_⟩
      · simpa only [etaHeckeMaxIdeal, show r + (s - 1) + 2 = r + s + 1 by omega] using hF
      · intro h hh
        exact hproj₁₁ h (by simpa [hb₁₁] using hh)
  obtain ⟨w, hw, V, hB, hF, hproj⟩ := hword
  refine ⟨w, hw, fun h hh ↦ ?_⟩
  let B := t.groupImage w + 1
  let p := S h B
  let a := X₀ ^ r * Y₀ ^ (s - 1)
  let z := p - X₀ ^ r * Y₀ ^ s
  have hh' : (χ h : ZMod 24) = 5 ∨ (χ h : ZMod 24) = 11 := by
    rcases hb with hb₅ | hb₁₁
    · exact Or.inl (by simpa [hb₅] using hh)
    · exact Or.inr (by simpa [hb₁₁] using hh)
  obtain ⟨hZ, hI⟩ := htranslate h hh'
  have hp : p ∈ I := hI I B hB
  have hmon : X₀ ^ r * Y₀ ^ s ∈ I := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨X₀ ^ (r - 1) * Y₀ ^ (s - 1), ?_⟩
    rw [← Nat.sub_add_cancel (show 1 ≤ r by omega), ← Nat.sub_add_cancel (show 1 ≤ s by omega)]
    simp only [Nat.add_sub_cancel, pow_succ]
    ac_rfl
  have hz : z ∈ I := I.sub_mem hp hmon
  have hz' : z ∈ 𝔪 ^ (r + s + 1) := by
    have h₁ : p - a * S h V ∈ 𝔪 ^ (r + s + 1) := by
      have hm : S h (B - a • V) ∈ 𝔪 ^ (r + s + 1) := hI _ _ hF
      simpa only [map_sub, map_smul, smul_eq_mul, p] using hm
    have h₂ : a * (S h V - Y₀) ∈ 𝔪 ^ (r + s + 1) := by
      have hm := Ideal.mul_mem_mul (hecke_monomial_mem r (s - 1)) (hproj h hh)
      simpa only [← pow_add, show r + (s - 1) + 2 = r + s + 1 by omega, a] using hm
    have hsum := Ideal.add_mem _ h₁ h₂
    rw [show p - a * S h V + a * (S h V - Y₀) = z by
      rw [mul_sub, sub_add_sub_cancel, show a * Y₀ = X₀ ^ r * Y₀ ^ s by
        dsimp only [a]
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ s by omega)]]] at hsum
    exact hsum
  obtain ⟨p', hp'⟩ := hZ B (Submodule.smul_le_right hB)
  change T h B = etaHeckeZ i.lambda * ι₀ p' at hp'
  have hcoord : p = p' := by
    change etaHeckeSecond (T h B) = p'
    rw [hp']
    change (etaHeckeZ i.lambda * ι₀ p').snd = p'
    rw [TrivSqZeroExt.snd_mul]
    simp [etaHeckeZ, TrivSqZeroExt.algebraMap_eq_inl]
  have htrace : T h B = t (h * w) + t h := by
    change t.quotientTrace (t.groupImage h * (t.groupImage w + 1)) = _
    rw [mul_add, mul_one, ← map_mul, map_add, (trace_algebra_relations t).2.2,
      (trace_algebra_relations t).2.2]
  have hact : i.act (ι₀ z) f = 0 := act_high_positive i hDegree f (r + s) hkill z hz hz'
  have hrem : i.act (etaHeckeZ i.lambda * ι₀ z) f = 0 := by
    rw [map_mul, mul_apply_eq_comp, hact, map_zero]
  have hp_split : p = z + X₀ ^ r * Y₀ ^ s := (sub_add_cancel _ _).symm
  rw [← map_add, ← Submodule.coe_add, ← LinearMap.add_apply, ← map_add, ← htrace, hp',
    ← hcoord, hp_split, map_add, mul_add, map_add, LinearMap.add_apply, hrem, zero_add,
    map_mul ι₀, map_pow ι₀, map_pow ι₀]
  exact hcoeff

end PartitionParityEtaPowers.Trace
