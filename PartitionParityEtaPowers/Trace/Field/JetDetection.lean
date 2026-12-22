/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.Group.Conj
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Unramified.Locus
import PartitionParityEtaPowers.Trace.Completed.Lift
import PartitionParityEtaPowers.Trace.Core.ProTwo
import PartitionParityEtaPowers.Trace.Core.ProTwoGroup
import PartitionParityEtaPowers.Trace.Core.Stabilizer
import PartitionParityEtaPowers.Trace.Field.HeckeCutoff
import PartitionParityEtaPowers.Trace.Field.ReducedHecke
import PartitionParityEtaPowers.Trace.Field.TraceDegree
import PartitionParityEtaPowers.Trace.Frobenius.Lift
import PartitionParityEtaPowers.Trace.Frobenius.Representative
import PartitionParityEtaPowers.TraceAlgebra

/-! # A bounded trace field detecting both families of coefficients -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped NumberField

/-- The arithmetic Frobenius representatives at an unramified rational prime form one
conjugacy class, as needed for the evaluation maps in `prop:transfer`. -/
private theorem detection_frobenius_conj (N : EtaGaloisField) {p : ℕ}
    (hp : p.Prime) (hp₃ : 3 < p) {σ τ : N.E ≃ₐ[ℚ] N.E}
    (hσ : N.IsFrobenius p σ) (hτ : N.IsFrobenius p τ) : IsConj σ τ := by
  obtain ⟨P, hP, hPZ, hPσ⟩ := hσ
  obtain ⟨Q, hQ, hQZ, hQτ⟩ := hτ
  let : P.IsPrime := hP
  let : Q.IsPrime := hQ
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 N.E)
    (N.E ≃ₐ[ℚ] N.E) P Q (hPZ.trans hQZ.symm)
  have hQσ : IsArithFrobAt ℤ (g * σ * g⁻¹) Q := by
    rw [hg]
    exact hPσ.conj g
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQZ.symm⟩
  let : Algebra.IsUnramifiedAt ℤ Q := N.unramified p hp hp₃ Q inferInstance inferInstance
  have he := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hQσ hQτ
    (Ideal.primeCompl_le_nonZeroDivisors Q)
  refine isConj_iff.mpr ⟨g, ?_⟩
  apply AlgEquiv.toRingEquiv_injective
  apply RingEquiv.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := 𝓞 N.E)
  intro x
  exact congrArg (fun y : 𝓞 N.E ↦ (y : N.E)) (DFunLike.congr_fun he x)

/-- Starting from the trace inputs, construct the field and both Frobenius evaluation maps
of `prop:transfer`. No bound on a field in the input family is assumed. -/
@[blueprint "lem_field_jet_detection"]
theorem exists_bounded_detection_field (action : Inputs.MonskyHeckeAction) (c : Inputs.CmmEtaTrace)
    (hDegree : Inputs.EtaMonskyDegreeBound) (hBasis : Inputs.EtaMonskyAdaptedBasis)
    (k : ℕ) (hk : 3 ≤ k) :
    let h := 2 * etaL k
    ∃ (K : Inputs.EtaGaloisField) (C : IntermediateField ℚ K.E),
      IsCyclotomicExtension {24} ℚ C ∧ Module.finrank ℚ K.E ≤ 8 * 2 ^ (8 * h * (h + 1)) ∧
      ∀ b : ℕ, b = 5 ∨ b = 11 →
        ∃ Φ : (K.E ≃ₐ[ℚ] K.E) → Module.Dual (ZMod 2) (etaTrunc (4 ^ k) b),
          (∀ σ τ, Φ (τ * σ * τ⁻¹) = Φ σ) ∧
          ∀ p : ℕ, p.Prime → 3 < p → ∀ σ, K.IsFrobenius p σ → Φ σ = etaEval _ p := by
  let h := 2 * etaL k
  let I := Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ h)
  obtain ⟨t, ht, _⟩ := (etaHecke_trace_lift action c hDegree).1
  obtain ⟨_, tΓ, _, htΓ, _, _, _, hjets⟩ := trace_protwo action c hDegree t ht
  obtain ⟨_, _, N, _, hker, hdegree, q, s, hq, _, hs⟩ := hjets h
  have hjet (g : EtaAbsoluteGalois) : (Ideal.Quotient.mk I (t g) : ReducedHecke h) =
      s (N.restrict g) := calc
    _ = Ideal.Quotient.mk I (tΓ (toProTwo g)) := congrArg (Ideal.Quotient.mk I) (htΓ g).symm
    _ = s (q (toProTwo g)) := hs _
    _ = _ := congrArg s.toFun (DFunLike.congr_fun hq g)
  -- The stabilizer upstairs is precisely the restriction kernel, so the descended
  -- trace on its fixed field cannot admit a nontrivial stabilizing translation.
  have hstab (w : N.E ≃ₐ[ℚ] N.E) (hw : ∀ v, s (w * v) = s v) : w = 1 := by
    have hsurj : Function.Surjective N.restrict := AlgEquiv.restrictNormalHom_surjective _
    obtain ⟨g, rfl⟩ := hsurj w
    apply MonoidHom.mem_ker.mp
    rw [hker]
    apply mem_translationStabilizer.mpr
    intro v
    change Ideal.Quotient.mk I (t (g * v)) = Ideal.Quotient.mk I (t v)
    rw [hjet, hjet, map_mul]
    exact hw (N.restrict v)
  have hact (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) (σ : N.E ≃ₐ[ℚ] N.E)
      (hσ : N.IsFrobenius p σ) (r : EtaHeckeCompleted) (hr : Ideal.Quotient.mk I r = s σ)
      (b : ℕ) (hb : b = 5 ∨ b = 11) (f : etaCoprimeSpan) (hf : f.val ∈ etaTrunc (4 ^ k) b) :
      (action.act r f).val = etaHecke p f.val := by
    obtain ⟨⟨u, hu⟩, huAct⟩ := simultaneous_frobenius_lift p hp hp₃
    obtain ⟨g, hg⟩ := isConj_iff.mp (detection_frobenius_conj N hp hp₃ (hu.2 N) hσ)
    have hconj : s σ = s (N.restrict u) := by
      rw [← hg, mul_assoc, s.cyclic g, inv_mul_cancel_right]
    have heq := (field_hecke_cutoff hBasis action k hk b hb).2.2 r (t u)
      (hr.trans (hconj.trans (hjet u).symm)) f hf
    rw [heq]
    exact (huAct action c t ht u hu).1 f
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 24
  let C := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
  let : IsCyclotomicExtension {24} ℚ C := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  obtain ⟨K, hK, hdeg, hΦ⟩ := trace_degree hBasis action k hk N hdegree C s hstab hact
  let inc : C →ₐ[ℚ] K.E := IntermediateField.inclusion (show C ≤ K.E from hK ▸ le_sup_right)
  refine ⟨K, inc.fieldRange, IsCyclotomicExtension.equiv {24} ℚ C inc.equivFieldRange, hdeg, ?_⟩
  intro b hb
  obtain ⟨Φ, hc, hf, _⟩ := hΦ b hb
  exact ⟨Φ, hc, hf⟩

end PartitionParityEtaPowers.Trace
