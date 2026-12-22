/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Shifts.Contracts.TensorAction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.TensorProduct.Map
import PartitionParityEtaPowers.Shifts.Contracts.EtaHeckeComp

/-! # Composition of the Hecke actions in two variables -/

public section

namespace PartitionParityEtaPowers.Rows

open scoped TensorProduct

private noncomputable def actionHom :
    HeckeTensor →+ Module.End (ZMod 2) (EtaForm ⊗[ZMod 2] EtaForm) where
  toFun := heckeTensorAction
  map_zero' := by simp [heckeTensorAction]
  map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_smul ..) (fun _ _ _ ↦ add_smul ..)

private lemma act_single (p : ℕ × ℕ) (v : ZMod 2) :
    actionHom (Finsupp.single p v) = v • TensorProduct.map (etaHecke p.1) (etaHecke p.2) := by
  change heckeTensorAction (Finsupp.single p v) = _
  simp [heckeTensorAction]

private lemma basis_mul (p q : ℕ × ℕ)
    (hp : p.1.Coprime 6 ∧ p.2.Coprime 6) (hq : q.1.Coprime 6 ∧ q.2.Coprime 6) :
    (TensorProduct.map (etaHecke p.1) (etaHecke p.2)) *
      (TensorProduct.map (etaHecke q.1) (etaHecke q.2)) =
      ∑ e ∈ (p.1.gcd q.1).divisors, ∑ f ∈ (p.2.gcd q.2).divisors,
        TensorProduct.map (etaHecke (p.1 * q.1 / e ^ 2)) (etaHecke (p.2 * q.2 / f ^ 2)) := by
  have pos {a : ℕ} (ha : a.Coprime 6) : 0 < a := by
    by_contra! hn
    simp_all [Nat.eq_zero_of_le_zero hn]
  rw [← TensorProduct.map_mul]
  change TensorProduct.map ((etaHecke _).comp _) ((etaHecke _).comp _) = _
  rw [(etaHecke_comp_divisorSum _ _ (pos hp.1) (pos hq.1) hp.1 hq.1).1,
    (etaHecke_comp_divisorSum _ _ (pos hp.2) (pos hq.2) hp.2 hq.2).1]
  apply TensorProduct.ext'
  intro x y
  simp only [TensorProduct.map_tmul, LinearMap.sum_apply, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]
  exact Finset.sum_comm

private lemma product_action (V W : HeckeTensor)
    (hV : ∀ p ∈ V.support, p.1.Coprime 6 ∧ p.2.Coprime 6)
    (hW : ∀ p ∈ W.support, p.1.Coprime 6 ∧ p.2.Coprime 6) :
    actionHom (heckeTensorMul V W) = heckeTensorAction V * heckeTensorAction W := by
  classical
  simp only [heckeTensorMul, Finsupp.sum, map_sum, act_single, heckeTensorAction,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, basis_mul p q (hV p hp) (hW q hq),
    Finset.smul_sum, mul_comm (W q) (V p)]

private lemma tensor_mul_comm (V W : HeckeTensor) : heckeTensorMul V W = heckeTensorMul W V := by
  classical
  unfold heckeTensorMul
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Nat.gcd_comm q.1 p.1, Nat.gcd_comm q.2 p.2, Nat.mul_comm q.1 p.1,
    Nat.mul_comm q.2 p.2, mul_comm (W q) (V p)]

/-- The two actions in a graded seed multiply by the formal divisor rule and commute
(`sec:seed`). -/
@[blueprint "lem_rows_tensor_comp"]
theorem tensor_action_mul (V W : HeckeTensor)
    (hV : ∀ p ∈ V.support, p.1.Coprime 6 ∧ p.2.Coprime 6)
    (hW : ∀ p ∈ W.support, p.1.Coprime 6 ∧ p.2.Coprime 6) :
    heckeTensorAction (heckeTensorMul V W) = (heckeTensorAction V).comp (heckeTensorAction W) ∧
    heckeTensorAction (heckeTensorMul V W) = (heckeTensorAction W).comp (heckeTensorAction V) := by
  refine ⟨product_action V W hV hW, ?_⟩
  rw [tensor_mul_comm]
  exact product_action W V hW hV

end PartitionParityEtaPowers.Rows
