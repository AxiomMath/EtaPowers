/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Defs.Filter
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Separation.Hausdorff
import PartitionParityEtaPowers.Objectives.CosetLaw
import PartitionParityEtaPowers.Objectives.KernelThirteen
import PartitionParityEtaPowers.Trace.Kernel.CyclicSpan
import PartitionParityEtaPowers.Trace.RayClass.FixedPrimeLaw

/-!
# Cyclic Law

The statement of manuscript result `thm:law`.
-/

public section

open Filter
open scoped BigOperators Topology

namespace PartitionParityEtaPowers

universe u

/-- Changing an event off its finite prime sample does not affect the frequency in `thm:law`. -/
private theorem cyclicSample_congr {α : Type*} (S : Finset α) {P Q : α → Prop}
    (h : ∀ x ∈ S, P x ↔ Q x) : etaSampleProb S P = etaSampleProb S Q := by
  classical
  unfold etaSampleProb
  rw [Finset.filter_congr h]

/-- For the fibre event in `thm:law`, its frequency is the sum of its atom frequencies. -/
private theorem cyclicSample_sum_atoms {α Ω : Type*} (S : Finset α) (f : α → Ω) (A : Finset Ω) :
    etaSampleProb S (fun p ↦ f p ∈ A) = ∑ ψ ∈ A, etaSampleProb S (fun p ↦ f p = ψ) := by
  classical
  simp only [etaSampleProb, ← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  convert (Finset.sum_card_fiberwise_eq_card_filter S A f).symm using 1
  congr 1
  apply Finset.filter_congr_decidable

/-- `thm:law`: in any basis extending the `g_j`, the exceptional coordinates have the
cyclic law and the other coordinates are independent uniform bits. The cyclic functions span
exactly the negation-invariant functions vanishing at zero. -/
@[blueprint "thm_law"]
theorem etaExceptional_cyclicLaw_and_uniform_complement
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hMonskyLeadingX : Inputs.EtaMonskyLeadingX)
    (hMonskyHeightLowering : Inputs.EtaMonskyHeightLowering)
    (hJacobiCube : Inputs.EtaJacobiCube)
    (k : ℕ) (hk : 3 ≤ k) :
    let V := etaTrunc (4 ^ k) 11
    let L := etaL k
    (∀ (ι : Type u) [Fintype ι] (B : Module.Basis (Fin (L / 2) ⊕ ι) (ZMod 2) V),
      (∀ j : Fin (L / 2), (B (Sum.inl j)).val = etaExceptionalForm k j) →
      ∀ v : Fin (L / 2) ⊕ ι → ZMod 2,
        Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11)
          (fun p ↦ ∀ i, etaEval V p (B i) = v i)) atTop
          (𝓝 (etaCyclicProb k {w | ∀ j, w j = v (Sum.inl j)} / (2 : ℝ) ^ Fintype.card ι))) ∧
    ((Submodule.span (ZMod 2)
        (Set.range fun j : Fin (L / 2) ↦ etaCyclicValue k j.val) : Set (ZMod L → ZMod 2)) =
      {F | F 0 = 0 ∧ ∀ h, F (-h) = F h}) := by
  classical
  intro V L
  refine ⟨?_, (Trace.etaCyclicValue_linearIndependent_and_span k).2⟩
  intro ι _ B hB v
  let K := etaXYKernel V
  let U := Submodule.span (ZMod 2) (Set.range fun j : Fin (L / 2) ↦ B (.inl j))
  have hUK : U = K := by
    obtain ⟨hK, _, hspan, _, _⟩ := etaXYKernel_eq_exceptional_and_basis hMonskyDegreeBound
      hMonskyLeadingX hMonskyAdaptedBasis hMonskyHeightLowering hJacobiCube k hk
    apply Submodule.map_injective_of_injective V.injective_subtype
    change U.map V.subtype = (etaXYKernel V).map V.subtype
    rw [show etaXYKernel V = etaExceptional k from hK, ← hspan]
    unfold U
    rw [Submodule.map_span]
    apply congrArg (Submodule.span (ZMod 2))
    ext f
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (hB j).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨B (.inl j), ⟨j, rfl⟩, hB j⟩
  have hgradeV : V ≤ etaGrade 11 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, _, hj⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
  obtain ⟨hLaw, hUniform⟩ := (etaHaar_cosetLaw_and_tensor_bound hMonskyHeckeAction
    hMonskyAdaptedBasis hCmmFiveCoefficients hCmmEtaTrace hMonskyDegreeBound).1
    11 V (.inr rfl) hgradeV
  let Ω := Module.Dual (ZMod 2) V
  let : Fintype Ω := etaDualFintype V
  let μ := etaHaarMass 11 V
  let ψ : Ω := B.constr (ZMod 2) v
  have hψ (i : Fin (L / 2) ⊕ ι) : ψ (B i) = v i := B.constr_basis (ZMod 2) _ _
  let ρ := ψ.domRestrict K
  let F := etaKernelExtensions V ρ
  -- A dual functional lies in the fibre exactly when its exceptional bits match.
  have hF (χ : Ω) : χ ∈ F ↔ ∀ j : Fin (L / 2), χ (B (.inl j)) = v (.inl j) := by
    simp only [F, etaKernelExtensions, Finset.mem_filter_univ]
    constructor
    · intro h j
      have hj : B (.inl j) ∈ K := by
        rw [← hUK]
        exact Submodule.subset_span ⟨j, rfl⟩
      exact (LinearMap.congr_fun h ⟨B (.inl j), hj⟩).trans (hψ (.inl j))
    · intro h
      have hzero : U ≤ LinearMap.ker (χ - ψ) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        apply LinearMap.mem_ker.mpr
        rw [LinearMap.sub_apply, h j, hψ, sub_self]
      apply LinearMap.ext
      intro f
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hzero (hUK.symm ▸ f.property)))
  have hψF : ψ ∈ F := (hF ψ).mpr (fun j ↦ hψ (.inl j))
  let extend (w : ι → ZMod 2) : Ω := B.constr (ZMod 2) (Sum.elim (fun j ↦ v (.inl j)) w)
  have hleft (w : ι → ZMod 2) (j : Fin (L / 2)) : extend w (B (.inl j)) = v (.inl j) :=
    B.constr_basis (ZMod 2) _ _
  have hright (w : ι → ZMod 2) (i : ι) : extend w (B (.inr i)) = w i :=
    B.constr_basis (ZMod 2) _ _
  let e : (ι → ZMod 2) ≃ F :=
    { toFun := fun w ↦ ⟨extend w, (hF _).mpr (hleft w)⟩
      invFun := fun χ i ↦ χ.val (B (.inr i))
      left_inv := fun w ↦ funext (hright w)
      right_inv := by
        intro χ
        apply Subtype.ext
        apply B.ext
        rintro (j | i)
        · exact (hleft _ j).trans ((hF _).mp χ.property j).symm
        · exact hright _ i }
  have hcard : F.card = 2 ^ Fintype.card ι := by
    rw [← Fintype.card_coe F, ← Fintype.card_congr e, Fintype.card_fun, ZMod.card]
  let E : Set (Fin (L / 2) → ZMod 2) := {w | ∀ j, w j = v (.inl j)}
  have hevent (p : ℕ) : etaEval V p ∈ F ↔ etaExceptionalEval k p ∈ E := by
    rw [hF]
    change (∀ j : Fin (L / 2), PowerSeries.coeff p (B (.inl j)).val = v (.inl j)) ↔
      ∀ j : Fin (L / 2), PowerSeries.coeff p (etaExceptionalForm k j) = v (.inl j)
    simp only [hB]
  let m := ∑ χ ∈ F, μ χ
  have hlim : Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11)
      (fun p ↦ etaEval V p ∈ F)) atTop (𝓝 m) := by
    simp_rw [cyclicSample_sum_atoms]
    exact tendsto_finsetSum F (fun χ _ ↦ (hLaw.1 χ).2)
  have hm : m = etaCyclicProb k E := by
    refine tendsto_nhds_unique_of_forall hlim (Trace.rayFixedPrimeLaw hJacobiCube k hk E) ?_
    exact fun X ↦ cyclicSample_congr _ (fun p _ ↦ hevent p)
  have hμ : μ ψ = m / F.card := by
    have hnonneg : 0 ≤ m := Finset.sum_nonneg (fun χ _ ↦ (hLaw.1 χ).1)
    rcases eq_or_lt_of_le hnonneg with hzero | hpos
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun χ _ ↦ (hLaw.1 χ).1)).mp hzero.symm
      have hψzero : μ ψ = 0 := hz ψ hψF
      rw [hψzero, ← hzero, zero_div]
    · calc
        μ ψ = μ ψ / m * m := (div_mul_cancel₀ _ hpos.ne').symm
        _ = (1 / (F.card : ℝ)) * m := by rw [hUniform ρ hpos ψ hψF]
        _ = m / F.card := by rw [mul_comm, mul_one_div]
  have htarget : μ ψ = etaCyclicProb k E / (2 : ℝ) ^ Fintype.card ι := by
    rw [hμ, hm, hcard, Nat.cast_pow, Nat.cast_ofNat]
  change Tendsto _ atTop (𝓝 (etaCyclicProb k E / (2 : ℝ) ^ Fintype.card ι))
  rw [← htarget]
  apply (hLaw.1 ψ).2.congr'
  refine Eventually.of_forall fun X ↦ cyclicSample_congr _ (fun p _ ↦ ?_)
  exact ⟨fun h i ↦ (LinearMap.congr_fun h (B i)).trans (hψ i),
    fun h ↦ B.ext (fun i ↦ (h i).trans (hψ i).symm)⟩

end PartitionParityEtaPowers
