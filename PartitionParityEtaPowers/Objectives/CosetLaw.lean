/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Separation.Hausdorff
import PartitionParityEtaPowers.Objectives.Toggle
import PartitionParityEtaPowers.Trace.Probability.EtaHaarBridge
import PartitionParityEtaPowers.Trace.Probability.EtaTensorRankMatch
import PartitionParityEtaPowers.Trace.Probability.ExactPairMultiplicities
import PartitionParityEtaPowers.Trace.Probability.FourierRestrictionUniform
import PartitionParityEtaPowers.Trace.Probability.FreeTranslateBias

/-!
# Coset Law

The statement of manuscript result `cor:cosetlaw`.
-/

public section

open Filter
open scoped BigOperators TensorProduct Topology

namespace PartitionParityEtaPowers

/-- The finite-sample mass of an event is the sum of its singleton masses. Used in
`cor:cosetlaw`. -/
private theorem sampleProb_sum_atoms {α Ω : Type*} [Finite Ω] (S : Finset α) (f : α → Ω)
    (E : Finset Ω) : etaSampleProb S (fun s ↦ f s ∈ E) =
      ∑ ψ ∈ E, etaSampleProb S (fun s ↦ f s = ψ) := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  let T : Finset Unit := {()}
  have h := (Trace.exactPair_multiplicities S T f id (E ×ˢ T) (fun _ ↦ 0)).1
  have h' : (S.filter (fun s ↦ f s ∈ E) ×ˢ T).card = ∑ p ∈ E ×ˢ T,
      (S.filter (fun s ↦ f s = p.1)).card * (T.filter (fun t ↦ id t = p.2)).card := by
    convert h using 1
    · congr 1
      ext p
      simp [Finset.mem_product, and_assoc, and_left_comm]
    · apply Finset.sum_congr rfl
      intro p _
      congr 2
      ext x
      simp
  rw [Finset.card_product, Finset.sum_product] at h'
  have hcount : (S.filter (fun s ↦ f s ∈ E)).card = ∑ ψ ∈ E, (S.filter (fun s ↦ f s = ψ)).card := by
    simpa [T] using h'
  simp only [etaSampleProb]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  convert hcount using 1
  congr 1
  apply Finset.filter_congr_decidable

private theorem bit_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z

/-- `cor:cosetlaw`: the limiting law is uniform on extensions of a positive-mass
restriction to the `xy` kernel, and the tensor sign for independent draws has a rank bound. -/
@[blueprint "thm_cosetlaw"]
theorem etaHaar_cosetLaw_and_tensor_bound
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound) :
    (∀ (b : ℕ) (V : Submodule (ZMod 2) EtaForm) [FiniteDimensional (ZMod 2) V],
      (b = 5 ∨ b = 11) → V ≤ etaGrade b → HasEtaHaarLaw b V ∧
      ∀ ρ : Module.Dual (ZMod 2) (etaXYKernel V),
        let extensions := etaKernelExtensions V ρ
        let m := ∑ ψ ∈ extensions, etaHaarMass b V ψ
        0 < m → ∀ ψ ∈ extensions, etaHaarMass b V ψ / m = 1 / (extensions.card : ℝ)) ∧
    (∀ (U V : Submodule (ZMod 2) EtaForm)
        [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) V],
      U ≤ etaGrade 5 → V ≤ etaGrade 11 → ∀ A : U ⊗[ZMod 2] V,
        |etaHaarProductMean U V (etaTensorSign A)| ≤ ((2 : ℝ) ^ etaXYTensorRank A)⁻¹) := by
  classical
  obtain ⟨C⟩ := hCmmEtaTrace
  have hfibers (b : ℕ) (V : Submodule (ZMod 2) EtaForm) [FiniteDimensional (ZMod 2) V]
      (hb : b = 5 ∨ b = 11) (hV : V ≤ etaGrade b) : HasEtaHaarLaw b V ∧
      ∀ (ρ : Module.Dual (ZMod 2) (etaXYKernel V)) (ψ : Module.Dual (ZMod 2) V),
        ψ ∈ etaKernelExtensions V ρ → etaHaarMass b V ψ =
          (∑ ℓ ∈ etaKernelExtensions V ρ, etaHaarMass b V ℓ) / (etaKernelExtensions V ρ).card := by
    let : Fintype (Module.Dual (ZMod 2) V) := etaDualFintype V
    have hlaw := (Trace.etaHaar_bridge C b hb V hV).2.1
    refine ⟨hlaw, ?_⟩
    -- Toggle gives zero Fourier coefficient in every direction outside the Hecke kernel.
    have hFourier (f : V) (hf : f ∉ etaXYKernel V) :
        ∑ ψ : Module.Dual (ZMod 2) V, etaHaarMass b V ψ * (-1 : ℝ) ^ (ψ f).val = 0 := by
      let E := Finset.univ.filter (fun ψ : Module.Dual (ZMod 2) V ↦ ψ f = 1)
      have hlim : Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b)
          (fun p ↦ etaEval V p ∈ E)) atTop (𝓝 (∑ ψ ∈ E, etaHaarMass b V ψ)) := by
        simp_rw [sampleProb_sum_atoms]
        exact tendsto_finsetSum E (fun ψ _ ↦ (hlaw.1 ψ).2)
      have hxy : etaXY f.val ≠ 0 := fun hz ↦ hf (LinearMap.mem_ker.mpr hz)
      have htoggle := eta_prime_coeff_tendsto_half hMonskyHeckeAction hMonskyAdaptedBasis
        hCmmFiveCoefficients ⟨C⟩ hMonskyDegreeBound b hb f.val (hV f.property) hxy
      have hmass : (∑ ψ ∈ E, etaHaarMass b V ψ) = 1 / 2 := by
        apply tendsto_nhds_unique hlim
        simpa only [E, Finset.mem_filter_univ, etaEval, LinearMap.domRestrict_apply] using htoggle
      have hsign (ψ : Module.Dual (ZMod 2) V) :
          etaHaarMass b V ψ * (-1 : ℝ) ^ (ψ f).val =
            etaHaarMass b V ψ - if ψ f = 1 then 2 * etaHaarMass b V ψ else 0 := by
        rcases bit_eq_zero_or_one (ψ f) with hz | ho
        · simp [hz]
        · rw [ho]
          norm_num [show (1 : ZMod 2).val = 1 by decide]
          ring
      simp_rw [hsign]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
      change (∑ ψ : Module.Dual (ZMod 2) V, etaHaarMass b V ψ) -
        2 * (∑ ψ ∈ E, etaHaarMass b V ψ) = 0
      rw [hlaw.2, hmass]
      norm_num
    intro ρ ψ hψ
    exact (Trace.fourier_restriction_uniform (etaXYKernel V) (etaHaarMass b V) hFourier ρ).2 ψ hψ
  have htranslate (b : ℕ) (V : Submodule (ZMod 2) EtaForm) [FiniteDimensional (ZMod 2) V]
      (hb : b = 5 ∨ b = 11) (hV : V ≤ etaGrade b) (ψ : Module.Dual (ZMod 2) V)
      (a : (etaXYKernel V).dualAnnihilator) : etaHaarMass b V (ψ + a.val) = etaHaarMass b V ψ := by
    let K := etaXYKernel V
    let ρ := K.dualRestrict ψ
    have ha : K.dualRestrict a.val = 0 := by
      apply LinearMap.mem_ker.mp
      rw [Submodule.dualRestrict_ker_eq_dualAnnihilator]
      exact a.property
    have hm (χ : Module.Dual (ZMod 2) V) : χ ∈ etaKernelExtensions V ρ ↔ K.dualRestrict χ = ρ := by
      simp [etaKernelExtensions]
      rfl
    have hp := (hm ψ).mpr rfl
    have hp' := (hm (ψ + a.val)).mpr (by rw [map_add, ha, add_zero])
    exact ((hfibers b V hb hV).2 ρ _ hp').trans ((hfibers b V hb hV).2 ρ ψ hp).symm
  constructor
  · intro b V _ hb hV
    obtain ⟨hlaw, h⟩ := hfibers b V hb hV
    refine ⟨hlaw, ?_⟩
    intro ρ extensions m hm ψ hψ
    have hψ' : etaHaarMass b V ψ = m / (extensions.card : ℝ) := h ρ ψ hψ
    rw [hψ', div_div, mul_comm, ← div_div, div_self hm.ne']
  · intro U V _ _ hU hV A
    let : Fintype (Module.Dual (ZMod 2) U) := etaDualFintype U
    let : Fintype (Module.Dual (ZMod 2) V) := etaDualFintype V
    let J := (etaXYKernel U).dualAnnihilator
    let K := (etaXYKernel V).dualAnnihilator
    let pair := (Module.Dual.eval (ZMod 2) (U ⊗[ZMod 2] V) A).comp
      (TensorProduct.dualDistrib (ZMod 2) U V)
    let B := TensorProduct.curry pair
    have hrestrict : K.dualRestrict.comp (B.domRestrict J) =
        TensorProduct.curry (pair.comp (TensorProduct.map J.subtype K.subtype)) := by
      apply LinearMap.ext fun ψ ↦ LinearMap.ext fun φ ↦ ?_
      change B ψ.val φ.val =
        TensorProduct.curry (pair.comp (TensorProduct.map J.subtype K.subtype)) ψ φ
      simp only [B, TensorProduct.curry_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
        Submodule.subtype_apply]
    have hrank : Module.finrank (ZMod 2) (K.dualRestrict.comp (B.domRestrict J)).range =
        etaXYTensorRank A := by
      rw [hrestrict]
      exact Trace.etaTensor_rank_match A
    have hsign (ψ : Module.Dual (ZMod 2) U) (φ : Module.Dual (ZMod 2) V) :
        etaTensorSign A ψ φ = (-1 : ℝ) ^ (B ψ φ).val := by
      change (if pair (ψ ⊗ₜ[ZMod 2] φ) = 0 then 1 else -1 : ℝ) = (-1) ^ (B ψ φ).val
      rw [show B ψ φ = pair (ψ ⊗ₜ[ZMod 2] φ) from rfl]
      rcases bit_eq_zero_or_one (pair (ψ ⊗ₜ[ZMod 2] φ)) with h | h
      · simp [h]
      · simp [h, show (1 : ZMod 2).val = 1 by decide]
    have hUL := (hfibers 5 U (.inl rfl) hU).1
    have hVL := (hfibers 11 V (.inr rfl) hV).1
    have h := Trace.freeTranslate_bias J K (etaHaarMass 5 U) (etaHaarMass 11 V)
      (fun ψ ↦ (hUL.1 ψ).1) (fun φ ↦ (hVL.1 φ).1) hUL.2 hVL.2
      (htranslate 5 U (.inl rfl) hU) (htranslate 11 V (.inr rfl) hV) B
    simpa only [etaHaarProductMean, hsign, hrank] using h

end PartitionParityEtaPowers
