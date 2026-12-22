/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.PowerSeries.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.ShiftObjects

/-! # Hecke action and coefficient evaluation on tensors of eta series -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PartitionParityEtaPowers

/-- The action of a formal Hecke tensor on the tensor product of power-series spaces.
Used in `eq:primtensor`. -/
@[blueprint "def_hecke_tensor_action"]
def heckeTensorAction (V : HeckeTensor) :
    (EtaForm ⊗[ZMod 2] EtaForm) →ₗ[ZMod 2] (EtaForm ⊗[ZMod 2] EtaForm) :=
  V.sum fun ac v ↦ v • TensorProduct.map (etaHecke ac.1) (etaHecke ac.2)

/-- Sum of paired eta powers indexed by `J`. For `j ≤ L` the two exponents sum to `L`;
otherwise natural subtraction makes the second exponent zero. Used in `th:primshift`. -/
@[blueprint "def_eta_shift_tensor"]
def etaShiftTensor (L : ℕ) (J : Finset ℕ) : EtaForm ⊗[ZMod 2] EtaForm :=
  ∑ j ∈ J, (etaSeries ^ j) ⊗ₜ[ZMod 2] (etaSeries ^ (L - j))

/-- Coefficient contraction on the tensor product: on a pure tensor `f ⊗ₜ g`
this is the product of the coefficients of `q^d` in `f` and `q^s` in `g`.
Used in `th:primshift`. -/
@[blueprint "def_eta_tensor_coeff"]
def etaTensorCoeff (d s : ℕ) : (EtaForm ⊗[ZMod 2] EtaForm) →ₗ[ZMod 2] ZMod 2 :=
  (TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap.comp
    (TensorProduct.map (PowerSeries.coeff d) (PowerSeries.coeff s))

end PartitionParityEtaPowers
