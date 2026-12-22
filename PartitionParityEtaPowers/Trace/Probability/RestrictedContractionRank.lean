/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Contraction rank and kernel annihilators -/

public section

open scoped TensorProduct

namespace PartitionParityEtaPowers.Trace

open Module (Dual finrank)

private noncomputable def dualRangeEquiv {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) :
    Dual k f.range ≃ₗ[k] f.ker.dualAnnihilator :=
  (LinearEquiv.ofInjective f.rangeRestrict.dualMap
    (LinearMap.dualMap_injective_of_surjective f.surjective_rangeRestrict)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_rangeRestrict]))

private theorem dualRangeEquiv_apply {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N)
    (γ : Dual k f.range) (m : M) :
    (dualRangeEquiv f γ : Dual k M) m = γ (f.rangeRestrict m) := by
  simp [dualRangeEquiv, LinearMap.dualMap_apply]

private theorem dualRangeEquiv_symm_apply {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N)
    (α : f.ker.dualAnnihilator) (m : M) :
    (dualRangeEquiv f).symm α (f.rangeRestrict m) = (α : Dual k M) m := by
  rw [← dualRangeEquiv_apply, LinearEquiv.apply_symm_apply]

private noncomputable def evalOnAnnihilator {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) :
    f.range →ₗ[k] Dual k f.ker.dualAnnihilator :=
  (dualRangeEquiv f).symm.toLinearMap.dualMap.comp (Dual.eval k f.range)

private theorem evalOnAnnihilator_injective {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) :
    Function.Injective (evalOnAnnihilator f) :=
  (LinearMap.dualMap_injective_of_surjective (dualRangeEquiv f).symm.surjective).comp
    (Module.eval_apply_injective k)

private theorem finrank_range_factor {k X X' Y Y' : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
    [AddCommGroup Y] [Module k Y] [AddCommGroup Y'] [Module k Y']
    (T : X →ₗ[k] Y) (s : X' →ₗ[k] X) (i : Y →ₗ[k] Y')
    (hs : Function.Surjective s) (hi : Function.Injective i) :
    finrank k ((i.comp T).comp s).range = finrank k T.range := by
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs), LinearMap.range_comp]
  exact (T.range.equivMapOfInjective i hi).finrank_eq.symm

section Pairings

variable {k X Y P Q : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]

private def pushContraction (f : X →ₗ[k] P) (g : Y →ₗ[k] Q) :
    (X ⊗[k] Y) →ₗ[k] (Dual k P →ₗ[k] Q) :=
  (dualTensorHom k (Dual k P) Q).comp (TensorProduct.map ((Dual.eval k P).comp f) g)

private theorem pushContraction_tmul (f : X →ₗ[k] P) (g : Y →ₗ[k] Q)
    (x : X) (y : Y) (φ : Dual k P) :
    pushContraction f g (x ⊗ₜ[k] y) φ = φ (f x) • g y := by
  simp only [pushContraction, LinearMap.comp_apply, TensorProduct.map_tmul,
    dualTensorHom_apply, Dual.eval_apply]

private def restrictedPairing (f : X →ₗ[k] P) (g : Y →ₗ[k] Q) (A : X ⊗[k] Y) :
    f.ker.dualAnnihilator →ₗ[k] Dual k g.ker.dualAnnihilator :=
  TensorProduct.curry (((Dual.eval k (X ⊗[k] Y) A).comp (TensorProduct.dualDistrib k X Y)).comp
    (TensorProduct.map f.ker.dualAnnihilator.subtype g.ker.dualAnnihilator.subtype))

-- After fixing the two functionals, both sides are linear in the tensor. It suffices
-- to compare their values on pure tensors.
private theorem restrictedPairing_factor (f : X →ₗ[k] P) (g : Y →ₗ[k] Q) (A : X ⊗[k] Y) :
    restrictedPairing f g A =
      ((evalOnAnnihilator g).comp (pushContraction f.rangeRestrict g.rangeRestrict A)).comp
        (dualRangeEquiv f).symm.toLinearMap := by
  apply LinearMap.ext
  intro α
  apply LinearMap.ext
  intro β
  let L := TensorProduct.dualDistrib k X Y ((α : Dual k X) ⊗ₜ[k] (β : Dual k Y))
  let T := pushContraction f.rangeRestrict g.rangeRestrict
  let F := (dualRangeEquiv f).symm α
  let G := (dualRangeEquiv g).symm β
  let R := G.comp ((LinearMap.applyₗ F).comp T)
  have hLR : L = R := by
    apply TensorProduct.ext'
    intro x y
    simp only [L, R, T, F, G, TensorProduct.dualDistrib_apply, LinearMap.comp_apply,
      LinearMap.applyₗ_apply_apply, pushContraction_tmul, map_smul, smul_eq_mul,
      dualRangeEquiv_symm_apply]
  change L A = R A
  exact DFunLike.congr_fun hLR A

private theorem pushContraction_factor (f : X →ₗ[k] P) (g : Y →ₗ[k] Q) (A : X ⊗[k] Y) :
    pushContraction f g A =
      (g.range.subtype.comp (pushContraction f.rangeRestrict g.rangeRestrict A)).comp
        f.range.dualRestrict := by
  apply LinearMap.ext
  intro φ
  let L := (LinearMap.applyₗ φ).comp (pushContraction f g)
  let R := g.range.subtype.comp
    ((LinearMap.applyₗ (f.range.dualRestrict φ)).comp
      (pushContraction f.rangeRestrict g.rangeRestrict))
  have hLR : L = R := by
    apply TensorProduct.ext'
    intro x y
    simp only [L, R, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, pushContraction_tmul,
      map_smul, Submodule.dualRestrict_apply]
    rfl
  change L A = R A
  exact DFunLike.congr_fun hLR A

end Pairings

/-- The pairing on kernel annihilators has the rank of the image tensor's contraction on
the full ambient dual, even in infinite ambient dimension. Used in `cor:cosetlaw`. -/
@[blueprint "lem_field_doubly_restricted_contraction_rank"]
theorem contraction_rank_restricted {k X Y P Q : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    (f : X →ₗ[k] P) (g : Y →ₗ[k] Q) (A : X ⊗[k] Y) :
    let K₁ := f.ker.dualAnnihilator
    let K₂ := g.ker.dualAnnihilator
    let B := ((Dual.eval k (X ⊗[k] Y) A).comp (TensorProduct.dualDistrib k X Y)).comp
      (TensorProduct.map K₁.subtype K₂.subtype)
    let C := dualTensorHom k (Dual k P) Q (TensorProduct.map ((Dual.eval k P).comp f) g A)
    finrank k (TensorProduct.curry B).range = finrank k C.range := by
  change finrank k (restrictedPairing f g A).range = finrank k (pushContraction f g A).range
  refine (congrArg (fun T : f.ker.dualAnnihilator →ₗ[k] Dual k g.ker.dualAnnihilator ↦
    finrank k T.range) (restrictedPairing_factor f g A)).trans ?_
  refine Eq.trans ?_ (congrArg (fun T : Dual k P →ₗ[k] Q ↦ finrank k T.range)
    (pushContraction_factor f g A)).symm
  let T := pushContraction f.rangeRestrict g.rangeRestrict A
  let s₁ := (dualRangeEquiv f).symm.toLinearMap
  let i₁ := evalOnAnnihilator g
  have hs₁ : Function.Surjective s₁ := (dualRangeEquiv f).symm.surjective
  have hi₁ : Function.Injective i₁ := evalOnAnnihilator_injective g
  have hr₁ := finrank_range_factor (X := Dual k f.range) (X' := f.ker.dualAnnihilator)
    (Y := g.range) (Y' := Dual k g.ker.dualAnnihilator) T s₁ i₁ hs₁ hi₁
  let s₂ := f.range.dualRestrict
  let i₂ := g.range.subtype
  have hs₂ : Function.Surjective s₂ := Subspace.dualRestrict_surjective
  have hi₂ : Function.Injective i₂ := Subtype.val_injective
  have hr₂ := finrank_range_factor (X := Dual k f.range) (X' := Dual k P) (Y := g.range)
    (Y' := Q) T s₂ i₂ hs₂ hi₂
  exact hr₁.trans hr₂.symm

end PartitionParityEtaPowers.Trace
