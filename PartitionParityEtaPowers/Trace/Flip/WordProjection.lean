/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Completed.Realizes
public import PartitionParityEtaPowers.Trace.Core.Cyclores
public import PartitionParityEtaPowers.Trace.Core.ProTwoGroup
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Trace.Completed.Jets
import PartitionParityEtaPowers.Trace.Frobenius.Grades
import PartitionParityEtaPowers.Trace.Frobenius.Lift
import PartitionParityEtaPowers.Trace.Frobenius.Piece
import PartitionParityEtaPowers.Trace.Words.CH

/-! # Trace projections on a translated word algebra -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs

private noncomputable abbrev scalar : EtaHeckeR →+* EtaHeckeCompleted :=
  algebraMap EtaHeckeR EtaHeckeCompleted

private abbrev modSix : ZMod 24 →+* ZMod 6 := ZMod.castHom (by decide : 6 ∣ 24) _

private lemma modSix_monomial (a b : ℕ) : modSix ((7 : ZMod 24) ^ a * 13 ^ b) = 1 := by
  rw [map_mul, map_pow, map_pow, show modSix 7 = 1 by decide, show modSix 13 = 1 by decide,
    one_pow, one_pow, mul_one]

private lemma tracePiece_modSix_five {l : EtaHeckeR} {b : (ZMod 24)ˣ}
    {x : EtaHeckeCompleted} (hx : x ∈ tracePiece l b) (hb : modSix (b : ZMod 24) = 5) :
    x = etaHeckeZ l * scalar x.snd := by
  have h : x.fst - l * x.snd = 0 := by
    apply MvPowerSeries.eq_zero_iff_forall_coeff_zero.mpr
    intro n
    apply (hx n).1
    intro he
    have he' := congrArg modSix he
    rw [modSix_monomial, hb] at he'
    exact (by decide : (1 : ZMod 6) ≠ 5) he'
  apply TrivSqZeroExt.ext
  · simpa [etaHeckeZ, TrivSqZeroExt.algebraMap_eq_inl] using sub_eq_zero.mp h
  · simp [etaHeckeZ, TrivSqZeroExt.algebraMap_eq_inl]

private lemma pow_eq_pow_mod_two {M : Type*} [Monoid M] (x : M) (hx : x ^ 2 = 1) (n : ℕ) :
    x ^ n = x ^ (n % 2) := by
  calc
    x ^ n = x ^ (n % 2 + 2 * (n / 2)) := congrArg (fun m ↦ x ^ m) (Nat.mod_add_div n 2).symm
    _ = _ := by rw [pow_add, pow_mul, hx, one_pow, mul_one]

private lemma monomial_nineteen_odd {a b : ℕ} (h : (7 : ZMod 24) ^ a * 13 ^ b = 19) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  rw [pow_eq_pow_mod_two (7 : ZMod 24) (by decide) a,
    pow_eq_pow_mod_two (13 : ZMod 24) (by decide) b] at h
  have hfinite : ∀ u v : Fin 2, (7 : ZMod 24) ^ u.val * 13 ^ v.val = 19 →
      u.val = 1 ∧ v.val = 1 := by decide
  exact hfinite ⟨a % 2, Nat.mod_lt _ (by decide)⟩ ⟨b % 2, Nat.mod_lt _ (by decide)⟩ h

private lemma tracePiece_nineteen {l : EtaHeckeR} {b : (ZMod 24)ˣ}
    {x : EtaHeckeCompleted} (hx : x ∈ tracePiece l b) (hb : (b : ZMod 24) = 19) :
    ∃ r : EtaHeckeR, x = scalar (etaHeckeX * etaHeckeY * r) := by
  have hs : x.snd = 0 := by
    apply MvPowerSeries.eq_zero_iff_forall_coeff_zero.mpr
    intro n
    apply (hx n).2
    intro he
    have he' := congrArg modSix he
    rw [mul_assoc, map_mul, modSix_monomial, mul_one, hb] at he'
    exact (by decide : modSix 5 ≠ modSix 19) he'
  let k := etaHeckeIndex 1 1
  let r : EtaHeckeR := fun n ↦ MvPowerSeries.coeff (k + n) x.fst
  refine ⟨r, TrivSqZeroExt.ext ?_ ?_⟩
  · change x.fst = etaHeckeX * etaHeckeY * r
    have hXY : etaHeckeX * etaHeckeY = MvPowerSeries.monomial k (1 : ZMod 2) := by
      simp [etaHeckeX, etaHeckeY, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
        k, etaHeckeIndex]
    rw [hXY]
    apply MvPowerSeries.ext
    intro n
    rw [MvPowerSeries.coeff_monomial_mul]
    by_cases hn : k ≤ n
    · rw [ite_eq_left hn, one_mul, MvPowerSeries.coeff_apply (f := r)]
      change MvPowerSeries.coeff n x.fst = MvPowerSeries.coeff (k + (n - k)) x.fst
      rw [add_tsub_cancel_of_le hn]
    · rw [ite_eq_right hn]
      have h := (hx n).1 (by
        intro he
        rw [hb] at he
        obtain ⟨ha, hb'⟩ := monomial_nineteen_odd he
        apply hn
        intro j
        fin_cases j
        · simpa [k, etaHeckeIndex] using (show 1 ≤ n 0 by omega)
        · simpa [k, etaHeckeIndex] using (show 1 ≤ n 1 by omega))
      simpa [hs] using h
  · exact hs

private lemma tracePiece_twentyThree_const {l : EtaHeckeR} {b : (ZMod 24)ˣ}
    {x : EtaHeckeCompleted} (hx : x ∈ tracePiece l b) (hb : (b : ZMod 24) = 23) :
    MvPowerSeries.constantCoeff (etaHeckeSecond x) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  apply (hx 0).2
  rw [hb]
  decide

private lemma mem_maxIdeal_of_const_zero {r : EtaHeckeR} (hr : MvPowerSeries.constantCoeff r = 0) :
    r ∈ etaHeckeMaxIdeal := by
  rw [← pow_one etaHeckeMaxIdeal, etaHecke_jets.1]
  intro a b hab
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  simpa [etaHeckeIndex, ha, hb, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hr

/-- In `sec:translation` (the proof of `thm:toggle`), translating the word algebra by an
element of grade five or eleven gives trace in `Z R`, and taking its second coordinate
preserves the ideal filtration. The two generator traces are `X` and `Y`, and the
projected commutator expressions are `Y` modulo `m²`. -/
@[blueprint "lem_trace_word_projection"]
theorem translated_word_projection (i : MonskyHeckeAction) (c : CmmEtaTrace)
    (hDegree : EtaMonskyDegreeBound) (hFive : EtaCmmFiveCoefficients)
    (tAbs : GroupTrace EtaAbsoluteGalois EtaHeckeCompleted) (hRealizes : TraceRealizes i c tAbs)
    (t : GroupTrace TraceProTwo EtaHeckeCompleted) (χ : TraceProTwo →* (ZMod 24)ˣ)
    (ht : ∀ g : EtaAbsoluteGalois, t (toProTwo g) = tAbs g)
    (hχ : χ.comp toProTwo = cyclores 24)
    (u₇ u₁₃ : EtaAbsoluteGalois)
    (h₇ : (cyclores 24 u₇ : ZMod 24) = 7 ∧
      ∀ K : EtaGaloisField, K.IsFrobenius 7 (K.restrict u₇))
    (h₁₃ : (cyclores 24 u₁₃ : ZMod 24) = 13 ∧
      ∀ K : EtaGaloisField, K.IsFrobenius 13 (K.restrict u₁₃)) :
    let H := toProTwo u₇
    let G := toProTwo u₁₃
    let E := (t.wordAlgebra EtaHeckeR H G).toSubmodule
    let D := t.groupImage H * t.groupImage G + t.groupImage G * t.groupImage H
    let T := fun (h : TraceProTwo) (B : t.TraceAlgebra) ↦ t.quotientTrace (t.groupImage h * B)
    t H = algebraMap EtaHeckeR EtaHeckeCompleted etaHeckeX ∧
      t G = algebraMap EtaHeckeR EtaHeckeCompleted etaHeckeY ∧
      (∃ r : EtaHeckeR,
        t (H * G) = algebraMap EtaHeckeR EtaHeckeCompleted (etaHeckeX * etaHeckeY * r)) ∧
      (∀ h : TraceProTwo, ((χ h : ZMod 24) = 5 ∨ (χ h : ZMod 24) = 11) →
        (∀ B ∈ E, ∃ r : EtaHeckeR,
          T h B = etaHeckeZ i.lambda * algebraMap EtaHeckeR EtaHeckeCompleted r) ∧
        (∀ (I : Ideal EtaHeckeR) (B : t.TraceAlgebra), B ∈ I • E → etaHeckeSecond (T h B) ∈ I)) ∧
      (∀ h : TraceProTwo, (χ h : ZMod 24) = 11 →
        etaHeckeSecond (T h D) - etaHeckeY ∈ etaHeckeMaxIdeal ^ 2) ∧
      ∀ h : TraceProTwo, (χ h : ZMod 24) = 5 →
        etaHeckeSecond (T h (D * t.groupImage (H⁻¹))) - etaHeckeY ∈ etaHeckeMaxIdeal ^ 2 := by
  intro H G E D T
  let : CharP EtaHeckeCompleted 2 :=
    charP_of_injective_ringHom (algebraMap (ZMod 2) EtaHeckeCompleted).injective 2
  have hχabs (u : EtaAbsoluteGalois) : χ (toProTwo u) = cyclores 24 u :=
    DFunLike.congr_fun hχ u
  have hpiece (g : TraceProTwo) : t g ∈ tracePiece i.lambda (χ g) := by
    obtain ⟨u, rfl⟩ := toProTwo_surjective g
    rw [ht, hχabs]
    exact (trace_grades i c hDegree tAbs hRealizes u).1
  have hconstFive (g : TraceProTwo) (hg : (χ g : ZMod 24) = 5) :
      MvPowerSeries.constantCoeff (etaHeckeSecond (t g)) = 1 := by
    obtain ⟨u, rfl⟩ := toProTwo_surjective g
    rw [ht]
    exact (trace_grades i c hDegree tAbs hRealizes u).2.2 hFive (hχabs u ▸ hg)
  have hχH : (χ H : ZMod 24) = 7 := (congrArg Units.val (hχabs u₇)).trans h₇.1
  have hχG : (χ G : ZMod 24) = 13 := (congrArg Units.val (hχabs u₁₃)).trans h₁₃.1
  have htH : t H = scalar etaHeckeX :=
    (ht u₇).trans (((simultaneous_frobenius_lift 7 (by decide) (by decide)).2
      i c tAbs hRealizes u₇ h₇).2.1 rfl)
  have htG : t G = scalar etaHeckeY :=
    (ht u₁₃).trans (((simultaneous_frobenius_lift 13 (by decide) (by decide)).2
      i c tAbs hRealizes u₁₃ h₁₃).2.2 rfl)
  have hχHG : (χ (H * G) : ZMod 24) = 19 := by
    rw [map_mul, Units.val_mul, hχH, hχG]
    decide
  obtain ⟨r, htHG⟩ := tracePiece_nineteen (hpiece (H * G)) hχHG
  let L (h : TraceProTwo) : t.TraceAlgebra →ₗ[EtaHeckeR] EtaHeckeCompleted :=
    { toFun := T h
      map_add' := fun _ _ ↦ by dsimp only [T]; rw [mul_add, map_add]
      map_smul' := fun a B ↦ by
        dsimp only [T]
        rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul (A := EtaHeckeCompleted) a
          (t.groupImage h * B), map_smul, IsScalarTower.algebraMap_smul, RingHom.id_apply] }
  let S (h : TraceProTwo) := etaHeckeSecond.comp (L h)
  have hL (h k : TraceProTwo) : L h (t.groupImage k) = t (h * k) := by
    change t.quotientTrace (t.groupImage h * t.groupImage k) = _
    rw [← map_mul, (trace_algebra_relations t).2.2]
  have hS (h k : TraceProTwo) : S h (t.groupImage k) = etaHeckeSecond (t (h * k)) := by
    change etaHeckeSecond (L h (t.groupImage k)) = _
    rw [hL]
  let z := etaHeckeX * etaHeckeY * r + etaHeckeX * etaHeckeY
  have hD : D = etaHeckeX • t.groupImage G + etaHeckeY • t.groupImage H +
      z • (1 : t.TraceAlgebra) := by
    change t.groupImage H * t.groupImage G + t.groupImage G * t.groupImage H = _
    rw [(trace_algebra_relations t).2.1, htH, htG, htHG, ← map_mul, ← map_add]
    simp only [IsScalarTower.algebraMap_smul, z]
  have hX : etaHeckeX ∈ etaHeckeMaxIdeal := Ideal.subset_span (by simp)
  have hY : etaHeckeY ∈ etaHeckeMaxIdeal := Ideal.subset_span (by simp)
  have hXY : etaHeckeX * etaHeckeY ∈ etaHeckeMaxIdeal ^ 2 :=
    pow_two etaHeckeMaxIdeal ▸ Ideal.mul_mem_mul hX hY
  have hz : z ∈ etaHeckeMaxIdeal ^ 2 :=
    (etaHeckeMaxIdeal ^ 2).add_mem ((etaHeckeMaxIdeal ^ 2).mul_mem_right r hXY) hXY
  have hproject {a b : EtaHeckeR} (w : EtaHeckeR)
      (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 1) :
      etaHeckeX * a + etaHeckeY * b + z * w - etaHeckeY ∈ etaHeckeMaxIdeal ^ 2 := by
    have ha' := mem_maxIdeal_of_const_zero ha
    have hb' : b - 1 ∈ etaHeckeMaxIdeal := mem_maxIdeal_of_const_zero (by simp [hb])
    have hXa : etaHeckeX * a ∈ etaHeckeMaxIdeal ^ 2 :=
      pow_two etaHeckeMaxIdeal ▸ Ideal.mul_mem_mul hX ha'
    have hYb : etaHeckeY * (b - 1) ∈ etaHeckeMaxIdeal ^ 2 :=
      pow_two etaHeckeMaxIdeal ▸ Ideal.mul_mem_mul hY hb'
    rw [show etaHeckeX * a + etaHeckeY * b + z * w - etaHeckeY =
      etaHeckeX * a + etaHeckeY * (b - 1) + z * w by ring]
    exact (etaHeckeMaxIdeal ^ 2).add_mem ((etaHeckeMaxIdeal ^ 2).add_mem hXa hYb)
      ((etaHeckeMaxIdeal ^ 2).mul_mem_right w hz)
  refine ⟨htH, htG, ⟨r, htHG⟩, ?_, ?_, ?_⟩
  · intro h hh
    have hh₆ : modSix (χ h : ZMod 24) = 5 := by
      rcases hh with hh | hh <;> rw [hh] <;> decide
    let M : Submonoid t.TraceAlgebra :=
      { carrier := {B | ∃ w : TraceProTwo, modSix (χ w : ZMod 24) = 1 ∧ t.groupImage w = B}
        one_mem' := ⟨1, by simp, map_one _⟩
        mul_mem' := by
          rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
          exact ⟨u * v, by rw [map_mul, Units.val_mul, map_mul, hu, hv, mul_one], map_mul ..⟩ }
    have hwords : Submonoid.closure {t.groupImage H, t.groupImage G} ≤ M := by
      apply Submonoid.closure_le.mpr
      intro B hB
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl
      · exact ⟨H, by rw [hχH]; decide, rfl⟩
      · exact ⟨G, by rw [hχG]; decide, rfl⟩
    constructor
    · intro B hB
      change ∃ v, L h B = etaHeckeZ i.lambda * scalar v
      change B ∈ (Algebra.adjoin EtaHeckeR {t.groupImage H, t.groupImage G}).toSubmodule at hB
      rw [Algebra.adjoin_eq_span] at hB
      induction hB using Submodule.span_induction with
      | mem B hB =>
        obtain ⟨w, hw, rfl⟩ := hwords hB
        have hw' : modSix (χ (h * w) : ZMod 24) = 5 := by
          rw [map_mul, Units.val_mul, map_mul, hh₆, hw, mul_one]
        exact ⟨(t (h * w)).snd, (hL h w).trans (tracePiece_modSix_five (hpiece (h * w)) hw')⟩
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨v, hv⟩ := ha
        obtain ⟨w, hw⟩ := hb
        exact ⟨v + w, by rw [map_add, hv, hw, map_add, mul_add]⟩
      | smul a b _ hb =>
        obtain ⟨v, hv⟩ := hb
        exact ⟨a * v, by
          rw [map_smul, hv, ← IsScalarTower.algebraMap_smul (A := EtaHeckeCompleted) a,
            smul_eq_mul, map_mul, mul_left_comm (scalar a)]⟩
    · intro I B hB
      change S h B ∈ I
      refine Submodule.smul_induction_on hB (fun a ha b _ ↦ ?_) (fun a b ha hb ↦ ?_)
      · rw [map_smul, smul_eq_mul]
        exact I.mul_mem_right _ ha
      · rw [map_add]
        exact I.add_mem ha hb
  · intro h hh
    have hhG : (χ (h * G) : ZMod 24) = 23 := by rw [map_mul, Units.val_mul, hh, hχG]; decide
    have hhH : (χ (h * H) : ZMod 24) = 5 := by rw [map_mul, Units.val_mul, hh, hχH]; decide
    change S h D - etaHeckeY ∈ etaHeckeMaxIdeal ^ 2
    rw [hD, map_add, map_add, map_smul, map_smul, map_smul, hS, hS]
    exact hproject _ (tracePiece_twentyThree_const (hpiece (h * G)) hhG) (hconstFive _ hhH)
  · intro h hh
    have hHinv : (χ H⁻¹ : ZMod 24) = 7 := by
      have hsq : χ H * χ H = 1 := by
        apply Units.ext
        rw [Units.val_mul, Units.val_one, hχH]
        decide
      rw [map_inv, inv_eq_of_mul_eq_one_right hsq, hχH]
    have hhGH : (χ (h * (G * H⁻¹)) : ZMod 24) = 23 := by
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hh, hχG, hHinv]
      decide
    change S h (D * t.groupImage H⁻¹) - etaHeckeY ∈ etaHeckeMaxIdeal ^ 2
    rw [hD, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      ← map_mul, ← map_mul, mul_inv_cancel]
    simp only [map_add, map_smul, hS, mul_one]
    exact hproject _ (tracePiece_twentyThree_const (hpiece (h * (G * H⁻¹))) hhGH)
      (hconstFive _ hh)

end PartitionParityEtaPowers.Trace
