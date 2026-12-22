/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Field.ReducedHecke
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.SetTheory.Cardinal.Finite
import PartitionParityEtaPowers.Trace.Completed.Jets
import PartitionParityEtaPowers.Trace.Core.EtaSupport
import PartitionParityEtaPowers.Trace.Field.Cyclotomic
import PartitionParityEtaPowers.Trace.Field.Generators
import PartitionParityEtaPowers.Trace.Field.HeckeCutoff
import PartitionParityEtaPowers.Trace.Field.RamificationCompositum
import PartitionParityEtaPowers.Trace.Field.TraceTranslates
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Unramified.AlgEquiv

/-! # A finite field determining the grade-window evaluations -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped NumberField

private theorem unramified_of_equiv {L L' : Type*} [Field L] [Field L']
    [Algebra ℚ L] [Algebra ℚ L'] (e : L ≃ₐ[ℚ] L') {q : Ideal ℤ}
    (h : Algebra.IsUnramifiedIn (𝓞 L) q) : Algebra.IsUnramifiedIn (𝓞 L') q := by
  intro P hP hpq
  let e' := (NumberField.RingOfIntegers.mapAlgEquiv e).restrictScalars ℤ
  let Q := P.comap e'.toRingHom
  let : Q.IsPrime := Ideal.IsPrime.comap _
  have hQ : Q.LiesOver q := by
    constructor
    change q = (P.comap e'.toRingHom).comap (algebraMap ℤ (𝓞 L))
    have hc : e'.toRingEquiv.toRingHom.comp (algebraMap ℤ (𝓞 L)) =
        algebraMap ℤ (𝓞 L') := RingHom.ext e'.commutes
    rw [Ideal.comap_comap, hc]
    exact P.over_def q
  exact (e'.isUnramifiedAt_iff_of_eq_comap (q := P) (p := Q) rfl).mp (h Q inferInstance hQ)

private theorem prime_gt_three_not_dvd_twentyfour {p : ℕ} (hp : p.Prime) (h₃ : 3 < p) :
    ¬ p ∣ 24 := by
  intro hd
  have hd' : p ∣ 2 ^ 3 * 3 := hd
  rcases hp.dvd_mul.mp hd' with hd₂ | hd₃
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd₂)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) hd₃
    omega

private theorem frobenius_restrict_normal (N K : EtaGaloisField)
    [Algebra N.E K.E] [IsScalarTower ℚ N.E K.E] {p : ℕ} {σ : K.E ≃ₐ[ℚ] K.E}
    (hσ : K.IsFrobenius p σ) : N.IsFrobenius p (σ.restrictNormal N.E) := by
  obtain ⟨P, hP, hPZ, hF⟩ := hσ
  let : P.IsPrime := hP
  refine ⟨P.under (𝓞 N.E), inferInstance,
    (Ideal.under_under (A := ℤ) (B := 𝓞 N.E) P).trans hPZ, ?_⟩
  rw [← Ideal.isArithFrobAt_ringOfIntegers_rat_iff]
  exact ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ P).mpr hF).restrictNormal

private theorem trace_degree_window_le (a b : ℕ) (hb : b = 5 ∨ b = 11) :
    etaTrunc a b ≤ etaCoprimeSpan := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcop : j.val.val.Coprime 6 := by
    apply (mod24_coprime j.val.val).mp
    rw [j.property.2]
    rcases hb with rfl | rfl <;> decide
  exact Submodule.subset_span ⟨⟨j.val.val, hcop⟩, rfl⟩

/-- The stabilizer field with the twenty-fourth roots of unity adjoined has bounded
degree and determines both coefficient functionals in `prop:transfer`. -/
@[blueprint "lem_field_trace_degree"]
theorem trace_degree (hBasis : Inputs.EtaMonskyAdaptedBasis)
    (action : Inputs.MonskyHeckeAction) (k : ℕ) (hk : 3 ≤ k)
    (N : Inputs.EtaGaloisField) (hdegree : ∃ j : ℕ, Module.finrank ℚ N.E = 2 ^ j)
    (C : IntermediateField ℚ (AlgebraicClosure ℚ)) [IsCyclotomicExtension {24} ℚ C]
    (t : GroupTrace (N.E ≃ₐ[ℚ] N.E) (ReducedHecke (2 * etaL k)))
    (hstabilizer : ∀ w, (∀ v, t (w * v) = t v) → w = 1)
    (hfrob : ∀ (p : ℕ), p.Prime → 3 < p → ∀ σ, N.IsFrobenius p σ →
      ∀ (r : Inputs.EtaHeckeCompleted),
        Ideal.Quotient.mk
          (Ideal.map (algebraMap Inputs.EtaHeckeR Inputs.EtaHeckeCompleted)
            (Inputs.etaHeckeMaxIdeal ^ (2 * etaL k))) r = t σ →
        ∀ (b : ℕ), (b = 5 ∨ b = 11) → ∀ f : Inputs.etaCoprimeSpan,
          f.val ∈ etaTrunc (4 ^ k) b → (action.act r f).val = etaHecke p f.val) :
    let h := 2 * etaL k
    let I := Ideal.map (algebraMap Inputs.EtaHeckeR Inputs.EtaHeckeCompleted)
      (Inputs.etaHeckeMaxIdeal ^ h)
    ∃ K : Inputs.EtaGaloisField, K.E = N.E ⊔ C ∧
      Module.finrank ℚ K.E ≤ 8 * 2 ^ (8 * h * (h + 1)) ∧
      ∀ b : ℕ, (b = 5 ∨ b = 11) →
        ∃ Φ : (K.E ≃ₐ[ℚ] K.E) → Module.Dual (ZMod 2) (etaTrunc (4 ^ k) b),
          (∀ σ τ : K.E ≃ₐ[ℚ] K.E, Φ (τ * σ * τ⁻¹) = Φ σ) ∧
          (∀ (p : ℕ), p.Prime → 3 < p → ∀ σ, K.IsFrobenius p σ →
            Φ σ = etaEval (etaTrunc (4 ^ k) b) p) ∧
          (∀ (g : Inputs.EtaAbsoluteGalois) (r : Inputs.EtaHeckeCompleted),
            Ideal.Quotient.mk I r = t (N.restrict g) →
            ∀ (f : etaTrunc (4 ^ k) b) (w : Inputs.etaCoprimeSpan), w.val = f.val →
              Φ (K.restrict g) f = PowerSeries.coeff 1 (action.act r w).val) := by
  classical
  let h := 2 * etaL k
  let I := Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ h)
  change ∃ K : EtaGaloisField, K.E = N.E ⊔ C ∧ _
  let S : Finset ℕ := {2, 3}
  have hS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  obtain ⟨gen, hgen⟩ := generators_away_s S hS hdegree fun p hp hpS ↦ by
    apply N.unramified p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
    have := hp.two_le
    omega
  have hjets : Nat.card (ReducedHecke h) = 2 ^ (h * (h + 1)) :=
    ((etaHecke_jets.2.2.2.2 action.lambda action.lambda_mem).1 h).2
  let : Finite (ReducedHecke h) := Nat.finite_of_card_ne_zero (by rw [hjets]; positivity)
  have hNdegree : Module.finrank ℚ N.E ≤ 2 ^ (8 * h * (h + 1)) := by
    have hbound := ((trace_translates t _ gen hgen).2.2 hstabilizer).2
    rwa [IsGalois.card_aut_eq_finrank, hjets, show 1 + S.card = 3 by decide,
      show (2 : ℕ) ^ 3 = 8 by decide, ← pow_mul, mul_comm (h * (h + 1)), ← mul_assoc] at hbound
  let : FiniteDimensional ℚ C := IsCyclotomicExtension.finiteDimensional {24} ℚ C
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {24} ℚ C
  let E := N.E ⊔ C
  let : NumberField E := { to_finiteDimensional := inferInstance }
  let : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  -- View both factors as subfields of the finite compositum, so the ramification
  -- calculation takes place entirely in number fields.
  let incN := IntermediateField.inclusion (show N.E ≤ E from le_sup_left)
  let incC := IntermediateField.inclusion (show C ≤ E from le_sup_right)
  let N' := incN.fieldRange
  let C' := incC.fieldRange
  let eN : N.E ≃ₐ[ℚ] N' := incN.equivFieldRange
  let eC : C ≃ₐ[ℚ] C' := incC.equivFieldRange
  let : IsCyclotomicExtension {24} ℚ C' := IsCyclotomicExtension.equiv {24} ℚ C eC
  let : IsGalois ℚ N' := IsGalois.of_algEquiv eN
  let : IsGalois ℚ C' := IsCyclotomicExtension.isGalois {24} ℚ C'
  obtain ⟨_, hCdegree, _, hCunram, _⟩ := field_cyclotomic 24 C'
  have hCdegree' : Module.finrank ℚ C = 8 :=
    eC.toLinearEquiv.finrank_eq.trans (hCdegree.trans (by decide))
  have hNC : N' ⊔ C' = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_sup, IntermediateField.lift_top]
    change (incN.fieldRange.map E.val) ⊔ (incC.fieldRange.map E.val) = E
    rw [AlgHom.map_fieldRange, AlgHom.map_fieldRange]
    change N.E.val.fieldRange ⊔ C.val.fieldRange = N.E ⊔ C
    rw [IntermediateField.fieldRange_val, IntermediateField.fieldRange_val]
  have hEunram (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) :
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) := by
    have hu := ((ramification_subfield_and_compositum (E := E) hp).2 N' C').2
      (unramified_of_equiv eN (N.unramified p hp hp₃))
      (hCunram p hp (prime_gt_three_not_dvd_twentyfour hp hp₃))
    rw [hNC] at hu
    exact unramified_of_equiv IntermediateField.topEquiv hu
  let K : EtaGaloisField := { E := E, unramified := hEunram }
  have hKdegree : Module.finrank ℚ K.E ≤ 8 * 2 ^ (8 * h * (h + 1)) := calc
    Module.finrank ℚ K.E ≤ Module.finrank ℚ N.E * Module.finrank ℚ C :=
      IntermediateField.finrank_sup_le N.E C
    _ ≤ 8 * 2 ^ (8 * h * (h + 1)) := by
      rw [hCdegree', mul_comm 8]
      exact Nat.mul_le_mul_right 8 hNdegree
  refine ⟨K, rfl, hKdegree, ?_⟩
  let : Algebra N.E K.E := incN.toRingHom.toAlgebra
  let : IsScalarTower ℚ N.E K.E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower N.E K.E (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq' rfl
  let res : (K.E ≃ₐ[ℚ] K.E) →* (N.E ≃ₐ[ℚ] N.E) := AlgEquiv.restrictNormalHom N.E
  -- Choose jet lifts once. The cutoff theorem makes their action on each window
  -- independent of this choice.
  obtain ⟨lift, hlift⟩ := (Ideal.Quotient.mk_surjective (I := I)).hasRightInverse
  intro b hb
  let V := etaTrunc (4 ^ k) b
  let inc : V →ₗ[ZMod 2] etaCoprimeSpan := Submodule.inclusion (trace_degree_window_le _ _ hb)
  let Φ (σ : K.E ≃ₐ[ℚ] K.E) : Module.Dual (ZMod 2) V :=
    (PowerSeries.coeff 1).comp
      (etaCoprimeSpan.subtype.comp ((action.act (lift (t (res σ)))).comp inc))
  have hΦ (σ : K.E ≃ₐ[ℚ] K.E) (r : EtaHeckeCompleted)
      (hr : Ideal.Quotient.mk I r = t (res σ)) (f : V) (w : etaCoprimeSpan)
      (hw : w.val = f.val) : Φ σ f = PowerSeries.coeff 1 (action.act r w).val := by
    have he : inc f = w := Subtype.ext hw.symm
    have hact := (field_hecke_cutoff hBasis action k hk b hb).2.2
      (lift (t (res σ))) r ((hlift (t (res σ))).trans hr.symm) w (hw ▸ f.2)
    change PowerSeries.coeff 1 (action.act (lift (t (res σ))) (inc f)).val = _
    rw [he, hact]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro σ τ
    have hc : t (res (τ * σ * τ⁻¹)) = t (res σ) := by
      simp only [map_mul, map_inv, mul_assoc]
      rw [t.cyclic (res τ), inv_mul_cancel_right]
    simp only [Φ, hc]
  · intro p hp hp₃ σ hσ
    ext f
    have hFrob : N.IsFrobenius p (res σ) := frobenius_restrict_normal N K hσ
    let a := lift (t (res σ))
    have ha : Ideal.Quotient.mk I a = t (res σ) := hlift _
    have hf := hfrob p hp hp₃ (res σ) hFrob a ha b hb (inc f) f.property
    rw [hΦ σ a ha f (inc f) rfl, hf]
    simp [etaHecke, etaEval, inc]
  · intro g r hr f w hw
    have hres : res (K.restrict g) = N.restrict g :=
      (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply N.E K.E g).symm
    exact hΦ (K.restrict g) r (hr.trans (congrArg t hres.symm)) f w hw

end PartitionParityEtaPowers.Trace
