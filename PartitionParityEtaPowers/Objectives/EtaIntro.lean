/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Defs.Filter
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Monoid
import PartitionParityEtaPowers.Objectives.CosetLaw
import PartitionParityEtaPowers.Objectives.KernelThirteen
import PartitionParityEtaPowers.Trace.Core.EtaSupport

/-!
# Eta Intro

The statement of manuscript result `th:etaintro`.
-/

public section

open Filter
open scoped BigOperators Topology

namespace PartitionParityEtaPowers

private def introLowGrade (a : ℕ) : Finset ℕ := (etaIntroLow a).filter (fun j ↦ j % 24 = 11)

/-- In the monomial basis, the grade-11 low exponents and the high exponents partition the strict
degree window. Used in `th:etaintro`. -/
private theorem introWindowBasis (a : ℕ) (ha : a / 2 + 3 < a) :
    ∃ B : Module.Basis (↑(introLowGrade a) ⊕ ↑(etaIntroHigh a)) (ZMod 2) (etaTrunc a 11),
      (∀ i : introLowGrade a, (B (.inl i)).val = etaSeries ^ i.val) ∧
      (∀ j : etaIntroHigh a, (B (.inr j)).val = etaSeries ^ j.val) := by
  classical
  let I := {j : Fin a // 0 < j.val ∧ j.val % 24 = 11}
  let lo (i : introLowGrade a) : I := by
    obtain ⟨hi, hg⟩ := Finset.mem_filter.mp i.property
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
    exact ⟨⟨i.val, h₂.trans_lt ha⟩, h₁, hg⟩
  let hi (j : etaIntroHigh a) : I := by
    obtain ⟨hj, hjcut, hjgr⟩ := Finset.mem_filter.mp j.property
    exact ⟨⟨j.val, Finset.mem_range.mp hj⟩, Nat.zero_lt_of_lt hjcut, hjgr⟩
  let splitIndex : ↑(introLowGrade a) ⊕ ↑(etaIntroHigh a) → I := Sum.elim lo hi
  have disjointIndex (i : introLowGrade a) (j : etaIntroHigh a) : lo i ≠ hi j := by
    intro h
    have hlow := (Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1).2
    have hhigh := (Finset.mem_filter.mp j.property).2.1
    have heq : i.val = j.val := congrArg (fun x : I ↦ x.val.val) h
    omega
  have hbij : Function.Bijective splitIndex := by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : I ↦ x.val.val) h))
      · exact (disjointIndex _ _ h).elim
      · exact (disjointIndex _ _ h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : I ↦ x.val.val) h))
    · intro j
      by_cases hj : j.val.val ≤ a / 2 + 3
      · refine ⟨Sum.inl ⟨j.val.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨j.property.1, hj⟩, j.property.2⟩⟩, ?_⟩
        exact Subtype.ext (Fin.ext rfl)
      · refine ⟨Sum.inr ⟨j.val.val, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr j.val.isLt, lt_of_not_ge hj, j.property.2⟩⟩, ?_⟩
        exact Subtype.ext (Fin.ext rfl)
  have hli : LinearIndependent (ZMod 2) (fun j : I ↦ etaSeries ^ j.val.val) :=
    Trace.eta_support.2.1.comp (fun j : I ↦ j.val.val) (fun _ _ h ↦ Subtype.ext (Fin.ext h))
  let B : Module.Basis I (ZMod 2) (etaTrunc a 11) := Module.Basis.span hli
  let e := Equiv.ofBijective splitIndex hbij
  have hB (s : ↑(introLowGrade a) ⊕ ↑(etaIntroHigh a)) :
      ((B.reindex e.symm) s).val = etaSeries ^ (splitIndex s).val.val := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact Module.Basis.coe_span_apply hli _
  exact ⟨B.reindex e.symm, fun i ↦ hB (.inl i), fun j ↦ hB (.inr j)⟩

private theorem introSample_congr {α : Type*} (S : Finset α) {P Q : α → Prop}
    (h : ∀ x ∈ S, P x ↔ Q x) : etaSampleProb S P = etaSampleProb S Q := by
  classical
  unfold etaSampleProb
  rw [Finset.filter_congr h]

private theorem introSample_sum_atoms {α Ω : Type*} (S : Finset α) (f : α → Ω) (A : Finset Ω) :
    etaSampleProb S (fun p ↦ f p ∈ A) = ∑ ψ ∈ A, etaSampleProb S (fun p ↦ f p = ψ) := by
  classical
  simp only [etaSampleProb, ← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  convert (Finset.sum_card_fiberwise_eq_card_filter S A f).symm using 1
  congr 1
  apply Finset.filter_congr_decidable

/-- `th:etaintro`: the higher coefficients of grade 11 are jointly uniform and independent
of the full vector of lower coefficients, relative to primes of grade 11. -/
@[blueprint "thm_etaintro"]
theorem etaIntro_coefficients_independent_uniform
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hMonskyLeadingX : Inputs.EtaMonskyLeadingX)
    (hMonskyHeightLowering : Inputs.EtaMonskyHeightLowering)
    (hJacobiCube : Inputs.EtaJacobiCube)
    (k : ℕ) (hk : 3 ≤ k) :
    let a := 4 ^ k
    let J₀ := etaIntroLow a
    let J₁ := etaIntroHigh a
    ∀ u : J₀ → ZMod 2, ∃ m : ℝ, 0 ≤ m ∧
      Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11)
        (fun p ↦ etaCoeffVector J₀ p = u)) atTop (𝓝 m) ∧
      ∀ v : J₁ → ZMod 2,
        Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11)
          (fun p ↦ etaCoeffVector J₀ p = u ∧ etaCoeffVector J₁ p = v))
          atTop (𝓝 (m / (2 : ℝ) ^ J₁.card)) := by
  classical
  intro a J₀ J₁ u
  have offGrade {p j : ℕ} (hp : p % 24 = 11) (hj : j % 24 ≠ 11) : etaCoeff j p = 0 :=
    (Trace.eta_support.1 j).2 p (Or.inr (fun h ↦ hj (h.symm.trans hp)))
  by_cases hbad : ∃ j : J₀, j.val % 24 ≠ 11 ∧ u j ≠ 0
  · obtain ⟨j, hj, hu⟩ := hbad
    have hnone (X : ℝ) (p : ℕ) (hp : p ∈ etaPrimesUpTo X 11) : etaCoeffVector J₀ p ≠ u := by
      intro he
      have hv : etaCoeff j.val p = u j := congrFun he j
      exact hu (hv.symm.trans (offGrade (Finset.mem_filter.mp hp).2.2 hj))
    have hzero (X : ℝ) (P : ℕ → Prop) (hP : ∀ p, P p → etaCoeffVector J₀ p = u) :
        etaSampleProb (etaPrimesUpTo X 11) P = 0 := by
      unfold etaSampleProb
      rw [Finset.card_filter_eq_zero_iff.mpr (fun p hp h ↦ hnone X p hp (hP p h))]
      simp
    refine ⟨0, le_rfl, ?_, fun v ↦ ?_⟩
    · simpa only [hzero _ _ (fun _ h ↦ h)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))
    · have hJ (X : ℝ) := hzero X (fun p ↦ etaCoeffVector J₀ p = u ∧ etaCoeffVector J₁ p = v)
        (fun _ h ↦ h.1)
      simp only [zero_div, hJ]
      exact tendsto_const_nhds
  have hgood (j : J₀) (hj : j.val % 24 ≠ 11) : u j = 0 := by
    by_contra h
    exact hbad ⟨j, hj, h⟩
  have ha₆₄ : 64 ≤ a := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hk
  obtain ⟨B, hB₀, hB₁⟩ := introWindowBasis a (by omega)
  let V := etaTrunc a 11
  let K := etaXYKernel V
  let U := Submodule.span (ZMod 2) (Set.range fun i : introLowGrade a ↦ B (.inl i))
  have hUmap : U.map V.subtype = etaTrunc (a / 2 + 4) 11 := by
    unfold U
    rw [Submodule.map_span]
    apply congrArg (Submodule.span (ZMod 2))
    ext f
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨hi, hgrade⟩ := Finset.mem_filter.mp i.property
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
      exact ⟨⟨⟨i.val, by omega⟩, h₁, hgrade⟩, (hB₀ i).symm⟩
    · rintro ⟨⟨i, h₁, hgrade⟩, rfl⟩
      let j : introLowGrade a := ⟨i.val, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨h₁, by have := i.isLt; omega⟩, hgrade⟩⟩
      exact ⟨B (.inl j), ⟨j, rfl⟩, hB₀ j⟩
  have hKU : K ≤ U := by
    obtain ⟨hK, _, _, _, hlow⟩ := etaXYKernel_eq_exceptional_and_basis hMonskyDegreeBound
      hMonskyLeadingX hMonskyAdaptedBasis hMonskyHeightLowering hJacobiCube k hk
    have hmap : K.map V.subtype ≤ U.map V.subtype := by
      rw [hUmap, show K = etaExceptional k from hK]
      exact hlow
    exact (Submodule.map_le_map_iff_of_injective V.injective_subtype K U).mp hmap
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
  let low (i : introLowGrade a) : J₀ := ⟨i.val, (Finset.mem_filter.mp i.property).1⟩
  let u₀ (i : introLowGrade a) := u (low i)
  let S := Finset.univ.filter (fun ψ : Ω ↦ ∀ i : introLowGrade a, ψ (B (.inl i)) = u₀ i)
  let ψ (v : J₁ → ZMod 2) : Ω := B.constr (ZMod 2) (Sum.elim u₀ v)
  have ψ_left (v : J₁ → ZMod 2) (i : introLowGrade a) : ψ v (B (.inl i)) = u₀ i :=
    B.constr_basis (ZMod 2) _ _
  have ψ_right (v : J₁ → ZMod 2) (j : J₁) : ψ v (B (.inr j)) = v j :=
    B.constr_basis (ZMod 2) _ _
  have hS (χ : Ω) : χ ∈ S ↔ ∀ i : introLowGrade a, χ (B (.inl i)) = u₀ i :=
    Finset.mem_filter_univ χ
  have ψ_mem (v : J₁ → ZMod 2) : ψ v ∈ S := (hS _).mpr (ψ_left v)
  let e : (J₁ → ZMod 2) ≃ S :=
    { toFun := fun v ↦ ⟨ψ v, ψ_mem v⟩
      invFun := fun χ j ↦ χ.val (B (.inr j))
      left_inv := fun v ↦ funext (ψ_right v)
      right_inv := by
        intro χ
        apply Subtype.ext
        apply B.ext
        rintro (i | j)
        · exact (ψ_left _ i).trans (((hS _).mp χ.property) i).symm
        · exact ψ_right _ j }
  have hcard : S.card = 2 ^ J₁.card := by
    rw [← Fintype.card_coe S, ← Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_coe]
  let ρ := (ψ 0).domRestrict K
  let F := etaKernelExtensions V ρ
  have hSF : S ⊆ F := by
    intro χ hχ
    have hzero : U ≤ LinearMap.ker (χ - ψ 0) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.sub_apply, (hS _).mp hχ i, ψ_left, sub_self]
    apply (Finset.mem_filter_univ χ).mpr
    apply LinearMap.ext
    intro f
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hzero (hKU f.property)))
  let mK := ∑ χ ∈ F, μ χ
  have hconst {χ θ : Ω} (hχ : χ ∈ S) (hθ : θ ∈ S) : μ χ = μ θ := by
    have hKnn : 0 ≤ mK := Finset.sum_nonneg (fun σ _ ↦ (hLaw.1 σ).1)
    rcases eq_or_lt_of_le hKnn with hzero | hpos
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ ↦ (hLaw.1 σ).1)).mp hzero.symm
      exact (hz χ (hSF hχ)).trans (hz θ (hSF hθ)).symm
    · have hχ' := hUniform ρ hpos χ (hSF hχ)
      have hθ' := hUniform ρ hpos θ (hSF hθ)
      have he : μ χ / mK = μ θ / mK := hχ'.trans hθ'.symm
      exact (div_left_inj₀ hpos.ne').mp he
  let m := ∑ χ ∈ S, μ χ
  have hμ (v : J₁ → ZMod 2) : μ (ψ v) = m / (2 : ℝ) ^ J₁.card := by
    apply (eq_div_iff (pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0))).mpr
    have hsum : m = (S.card : ℝ) * μ (ψ v) := by
      dsimp only [m]
      rw [Finset.sum_eq_card_nsmul (fun _ hχ ↦ hconst hχ (ψ_mem v)), nsmul_eq_mul]
    simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hsum.symm
  have eval_left (p : ℕ) (i : introLowGrade a) : etaEval V p (B (.inl i)) = etaCoeff i.val p := by
    rw [etaEval, LinearMap.domRestrict_apply, hB₀]
    rfl
  have eval_right (p : ℕ) (j : J₁) : etaEval V p (B (.inr j)) = etaCoeff j.val p := by
    rw [etaEval, LinearMap.domRestrict_apply, hB₁]
    rfl
  have hl (X p) (hp : p ∈ etaPrimesUpTo X 11) :
      etaEval V p ∈ S ↔ etaCoeffVector J₀ p = u := by
    rw [hS]
    constructor
    · intro hs
      funext i
      by_cases hg : i.val % 24 = 11
      · let j : introLowGrade a := ⟨i.val, Finset.mem_filter.mpr ⟨i.property, hg⟩⟩
        have hj := hs j
        rw [eval_left] at hj
        exact hj
      · exact (offGrade (Finset.mem_filter.mp hp).2.2 hg).trans (hgood i hg).symm
    · intro hu i
      exact (eval_left p i).trans (congrFun hu (low i))
  refine ⟨m, Finset.sum_nonneg (fun χ _ ↦ (hLaw.1 χ).1), ?_, ?_⟩
  · have hlim : Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11)
        (fun p ↦ etaEval V p ∈ S)) atTop (𝓝 m) := by
      simp_rw [introSample_sum_atoms]
      exact tendsto_finsetSum S (fun χ _ ↦ (hLaw.1 χ).2)
    exact hlim.congr' (Eventually.of_forall fun X ↦ introSample_congr _ (hl X))
  · intro v
    rw [← hμ v]
    apply (hLaw.1 (ψ v)).2.congr'
    refine Eventually.of_forall fun X ↦ introSample_congr _ (fun p hp ↦ ?_)
    constructor
    · intro h
      refine ⟨(hl X p hp).mp (h.symm ▸ ψ_mem v), ?_⟩
      funext j
      rw [etaCoeffVector, ← eval_right, h, ψ_right]
    · rintro ⟨hu, hv⟩
      apply B.ext
      rintro (i | j)
      · exact ((hS _).mp ((hl X p hp).mpr hu) i).trans (ψ_left v i).symm
      · exact (eval_right p j).trans ((congrFun hv j).trans (ψ_right v j).symm)

end PartitionParityEtaPowers
