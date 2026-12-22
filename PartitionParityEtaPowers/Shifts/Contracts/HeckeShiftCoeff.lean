/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Shifts.Contracts.TensorAction
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Basic
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Shifts.EtaProfile
import PartitionParityEtaPowers.Shifts.SquareMod

/-! # The coefficient matrix of the Hecke action on the shift tensor -/

public section

namespace PartitionParityEtaPowers

private theorem etaTensorCoeff_heckeTensorAction (V : HeckeTensor) (L d s : ℕ) (J : Finset ℕ) :
    etaTensorCoeff d s (heckeTensorAction V (etaShiftTensor L J)) =
      ∑ ac ∈ V.support, V ac *
        ∑ e ∈ (ac.1.gcd d).divisors, ∑ f ∈ (ac.2.gcd s).divisors,
          ∑ j ∈ J, etaCoeff j (ac.1 * d / e ^ 2) * etaCoeff (L - j) (ac.2 * s / f ^ 2) := by
  simp only [heckeTensorAction, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun ac _ ↦ congrArg (V ac * ·) ?_
  simp only [etaShiftTensor, map_sum, TensorProduct.map_tmul, etaTensorCoeff, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul, etaHecke, LinearMap.coe_mk,
    AddHom.coe_mk, PowerSeries.coeff_mk, Finset.sum_mul_sum, etaCoeff]
  rw [Finset.sum_comm (s := J) (t := (ac.1.gcd d).divisors)]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm

private theorem gcd_divisors_eq_filter (a n : ℕ) (hn : 0 < n) :
    (a.gcd n).divisors = n.divisors.filter (· ∣ a) := by
  rw [← Nat.divisors_filter_dvd_of_dvd hn.ne' (Nat.gcd_dvd_right a n)]
  exact Finset.filter_congr fun _ he ↦
    ⟨fun h ↦ h.trans (Nat.gcd_dvd_left a n), fun h ↦ Nat.dvd_gcd h (Nat.dvd_of_mem_divisors he)⟩

/-- The entry of the acted-on shift matrix is the joint coefficient of the
acted-on series tensor. On the prescribed grades only first exponents of
grade five contribute (`eq:Tm`, `lem:rank`). -/
@[blueprint "lem_hecke_shift_coeff"]
theorem heckeShiftEntry_eq_tensorCoeff (V : HeckeTensor)
    (hV : ∀ ac ∈ V.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6)
    (L d s : ℕ) (hd : 0 < d) (hs : 0 < s) :
    heckeShiftEntry V L d s =
      etaTensorCoeff d s (heckeTensorAction V (etaShiftTensor L (Finset.Ioo 0 L))) ∧
    (∀ h₁ h₂ : ℕ, (∀ ac ∈ V.support, ac.1 ≡ h₁ [MOD 24] ∧ ac.2 ≡ h₂ [MOD 24]) →
      L ≡ 16 [MOD 24] → d ≡ 5 * h₁ [MOD 24] → s ≡ 11 * h₂ [MOD 24] →
        heckeShiftEntry V L d s = etaTensorCoeff d s (heckeTensorAction V
          (etaShiftTensor L ((Finset.Ioo 0 L).filter fun j ↦ j ≡ 5 [MOD 24])))) := by
  constructor
  · simp only [etaTensorCoeff_heckeTensorAction, heckeShiftEntry, Finsupp.sum, shiftMatrix]
  · intro h₁ h₂ hgrade _ hdgrade _
    simp only [etaTensorCoeff_heckeTensorAction, heckeShiftEntry, Finsupp.sum, shiftMatrix,
      gcd_divisors_eq_filter _ d hd, gcd_divisors_eq_filter _ s hs]
    refine Finset.sum_congr rfl fun ac hac ↦ congrArg (V ac * ·) ?_
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨he, hea⟩ := Finset.mem_filter.mp he
    have hed := Nat.dvd_of_mem_divisors he
    -- The first coefficient alone forces the restriction on the exponent.
    have he₂ : e ^ 2 ∣ ac.1 * d := by
      simpa only [pow_two] using mul_dvd_mul hea hed
    have ha_sq := Shifts.sq_modEq_one_of_coprime_six ac.1 (hV ac hac).1
    have he_sq := Shifts.sq_modEq_one_of_coprime_six e ((hV ac hac).1.of_dvd_left hea)
    have hda := hdgrade.trans ((hgrade ac hac).1.symm.mul_left 5)
    have harg : ac.1 * d / e ^ 2 ≡ 5 [MOD 24] := by
      calc
        ac.1 * d / e ^ 2 ≡ (ac.1 * d / e ^ 2) * e ^ 2 [MOD 24] := by
          simpa only [mul_one] using he_sq.symm.mul_left (ac.1 * d / e ^ 2)
        _ = ac.1 * d := Nat.div_mul_cancel he₂
        _ ≡ ac.1 * (5 * ac.1) [MOD 24] := hda.mul_left _
        _ = 5 * ac.1 ^ 2 := by rw [pow_two, mul_left_comm ac.1 5 ac.1]
        _ ≡ 5 [MOD 24] := by simpa only [mul_one] using ha_sq.mul_left 5
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    symm
    apply Finset.sum_filter_of_ne
    intro j _ hj
    exact ((Shifts.etaCoeff_profile j).2 _ (left_ne_zero_of_mul hj)).2.symm.trans harg

end PartitionParityEtaPowers
