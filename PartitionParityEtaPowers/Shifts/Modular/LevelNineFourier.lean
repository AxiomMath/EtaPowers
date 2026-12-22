/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Data.Int.ModEq
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Shifts.Modular.IntegralLaurentExpansion
public import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries

import Lean.Elab.Tactic.Omega.Frontend
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PartitionParityEtaPowers.Shifts.Modular.EulerProduct

/-! # Fourier expansion at level nine -/

public section

open scoped BigOperators ENNReal Manifold NNReal UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open Function.Periodic

private noncomputable def nineE : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

private noncomputable def nineU : PowerSeries ℤ := PowerSeries.pentagonalSeries ℤ

private noncomputable def nineV : PowerSeries ℤ := PowerSeries.invOfUnit nineU 1

private noncomputable def nineBody : PowerSeries ℤ := nineE * nineV ^ 8

private noncomputable def nineCast : PowerSeries ℤ →+* PowerSeries ℂ :=
  PowerSeries.map (Int.castRingHom ℂ)

private theorem nineCast_coeff (A : PowerSeries ℤ) (n : ℕ) :
    (nineCast A).coeff n = (A.coeff n : ℂ) := by
  simp only [nineCast, PowerSeries.coeff_map]
  rfl

private noncomputable def nineTerm (A : PowerSeries ℂ) (x : ℂ) (n : ℕ) : ℂ :=
  A.coeff n * x ^ n

/-- A formal power series represents a function on the open unit disk with absolute convergence.
Used in `lem:coeff`. -/
private def NineExpansion (A : PowerSeries ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ x, ‖x‖ < 1 → Summable (fun n ↦ ‖nineTerm A x n‖) ∧ HasSum (nineTerm A x) (f x)

private theorem nineTerm_mul (A B : PowerSeries ℂ) (x : ℂ) (n : ℕ) :
    nineTerm (A * B) x n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, nineTerm A x p.1 * nineTerm B x p.2 := by
  rw [nineTerm, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  simp only [nineTerm]
  ring

private theorem nineExpansion_mul {A B : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hA : NineExpansion A f) (hB : NineExpansion B g) :
    NineExpansion (A * B) (fun x ↦ f x * g x) := by
  intro x hx
  obtain ⟨hAn, hAs⟩ := hA x hx
  obtain ⟨hBn, hBs⟩ := hB x hx
  rw [show nineTerm (A * B) x = _ from funext (nineTerm_mul A B x)]
  have hn := summable_norm_sum_mul_antidiagonal_of_summable_norm hAn hBn
  refine ⟨hn, ?_⟩
  change HasSum _ (f x * g x)
  rw [← hAs.tsum_eq, ← hBs.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hAn hBn]
  exact hn.of_norm.hasSum

private theorem nineExpansion_one : NineExpansion 1 (fun _ ↦ 1) := by
  intro x _
  have h : nineTerm (1 : PowerSeries ℂ) x = fun n ↦ if n = 0 then 1 else 0 := by
    funext n
    by_cases hn : n = 0 <;> simp [nineTerm, PowerSeries.coeff_one, hn]
  rw [h]
  refine ⟨?_, hasSum_ite_eq 0 1⟩
  simpa only [apply_ite norm, norm_one, norm_zero] using
    (hasSum_ite_eq 0 (1 : ℝ)).summable

private theorem nineExpansion_pow {A : PowerSeries ℂ} {f : ℂ → ℂ}
    (hA : NineExpansion A f) (k : ℕ) : NineExpansion (A ^ k) (fun x ↦ f x ^ k) := by
  induction k with
  | zero => simpa using nineExpansion_one
  | succ k ih => simpa only [pow_succ] using nineExpansion_mul ih hA

private noncomputable def nineScalarSeries (A : PowerSeries ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ A.coeff n)

private theorem nineScalarSeries_radius {A : PowerSeries ℂ} {f : ℂ → ℂ}
    (h : ∀ x, ‖x‖ < 1 → HasSum (nineTerm A x) (f x))
    {r : ℝ≥0} (hr : (r : ℝ) < 1) : (r : ℝ≥0∞) ≤ (nineScalarSeries A).radius := by
  have hs := (h ((r : ℝ) : ℂ) (by simpa using hr)).summable.tendsto_atTop_zero.norm
  apply FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0)
  simpa only [nineScalarSeries, FormalMultilinearSeries.ofScalars_norm, nineTerm, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg, norm_zero] using hs

private theorem nineEball {x : ℂ} {r : ℝ≥0} :
    x ∈ Metric.eball (0 : ℂ) (r : ℝ≥0∞) ↔ ‖x‖ < (r : ℝ) := by
  simp [dist_zero_right]

private theorem nineExpansion_of_hasSum {A : PowerSeries ℂ} {f : ℂ → ℂ}
    (h : ∀ x, ‖x‖ < 1 → HasSum (nineTerm A x) (f x)) : NineExpansion A f := by
  intro x hx
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  let R : ℝ≥0 := ⟨r, (norm_nonneg x).trans hxr.le⟩
  have hm : x ∈ Metric.eball (0 : ℂ) (nineScalarSeries A).radius :=
    Metric.eball_subset_eball (nineScalarSeries_radius h (r := R) hr) ((nineEball (r := R)).2 hxr)
  refine ⟨?_, h x hx⟩
  simpa only [nineScalarSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, nineTerm]
    using (nineScalarSeries A).summable_norm_apply hm

private theorem nineExpansion_unique {A B : PowerSeries ℂ} {f : ℂ → ℂ}
    (hA : NineExpansion A f) (hB : NineExpansion B f) : A = B := by
  have localSeries (C : PowerSeries ℂ) (hC : NineExpansion C f) :
      HasFPowerSeriesOnBall f (nineScalarSeries C) 0 ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    have hsum x hx := (hC x hx).2
    refine ⟨nineScalarSeries_radius hsum (by norm_num), by norm_num, ?_⟩
    intro y hy
    have hy' : ‖y‖ < 1 := by
      have hreal := (nineEball (r := 1 / 2)).1 hy
      norm_num at hreal
      linarith
    have h := hsum y hy'
    change HasSum (fun n ↦ C.coeff n * y ^ n) (f y) at h
    simpa only [zero_add, nineScalarSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul] using h
  have hp := (localSeries A hA).hasFPowerSeriesAt.eq_formalMultilinearSeries
    (localSeries B hB).hasFPowerSeriesAt
  ext n
  simpa only [nineScalarSeries, FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) hp

private theorem nineExpansion_taylor {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    ∃ A : PowerSeries ℂ, NineExpansion A f := by
  refine ⟨PowerSeries.mk (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0), ?_⟩
  apply nineExpansion_of_hasSum
  intro x hx
  have hx' : x ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  convert Complex.hasSum_taylorSeries_on_ball hf hx' using 1
  funext n
  simp only [sub_zero, smul_eq_mul, nineTerm, PowerSeries.coeff_mk]
  ring

private theorem nineExpansion_inv {A B : PowerSeries ℂ} {f : ℂ → ℂ}
    (hA : NineExpansion A f) (hAB : A * B = 1)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hn : ∀ x, ‖x‖ < 1 → f x ≠ 0) : NineExpansion B (fun x ↦ (f x)⁻¹) := by
  have hfi : DifferentiableOn ℂ (fun x ↦ (f x)⁻¹) (Metric.ball (0 : ℂ) 1) :=
    hf.inv fun x hx ↦ hn x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  obtain ⟨T, hT⟩ := nineExpansion_taylor hfi
  -- Taylor uniqueness identifies the analytic inverse with the formal inverse.
  have hAT : NineExpansion (A * T) (fun _ ↦ 1) := by
    intro x hx
    simpa only [mul_inv_cancel₀ (hn x hx)] using nineExpansion_mul hA hT x hx
  have h1 := nineExpansion_unique hAT nineExpansion_one
  have hBT : B = T := by
    calc
      B = B * (A * T) := by rw [h1, mul_one]
      _ = T := by rw [← mul_assoc, mul_comm B A, hAB, one_mul]
  rwa [hBT]

private theorem nineU_constant : nineU.constantCoeff = 1 := shiftsEulerProduct.1

private theorem nineU_mul_V : nineU * nineV = 1 :=
  PowerSeries.mul_invOfUnit _ _ nineU_constant

private theorem nineBody_constant : nineBody.constantCoeff = 1 := by
  have hE : nineE.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, nineE, PowerSeries.coeff_mk]
    rfl
  rw [nineBody, map_mul, map_pow, nineV, PowerSeries.constantCoeff_invOfUnit, hE]
  simp

private noncomputable def nineExpand : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ :=
  PowerSeries.expand 3 (by decide)

private theorem nineSeries_eq : levelNineSeries = HahnSeries.single (-1 : ℤ) 1 *
    (nineExpand nineBody : LaurentSeries ℤ) := by
  -- Form the inverse before substituting the cube, so its support is explicit.
  have hUV : nineExpand nineU * nineExpand nineV = 1 := by
    rw [← map_mul, nineU_mul_V, map_one]
  have hconst : (nineExpand nineU).constantCoeff = 1 := by
    simpa only [nineExpand, PowerSeries.constantCoeff_expand] using nineU_constant
  have hv : PowerSeries.invOfUnit (nineExpand nineU) 1 = nineExpand nineV := by
    calc
      _ = PowerSeries.invOfUnit (nineExpand nineU) 1 * (nineExpand nineU * nineExpand nineV) := by
        rw [hUV, mul_one]
      _ = _ := by rw [← mul_assoc, PowerSeries.invOfUnit_mul _ _ hconst, one_mul]
  change HahnSeries.single (-1 : ℤ) 1 *
    ((nineExpand nineE * PowerSeries.invOfUnit (nineExpand nineU) 1 ^ 8 : PowerSeries ℤ) :
      LaurentSeries ℤ) = _
  have heq : nineExpand nineBody = nineExpand nineE * nineExpand nineV ^ 8 := by
    simp only [nineBody, map_mul, map_pow]
  rw [hv, heq]

private def nineIndex (n : ℕ) : ℤ := 3 * (n : ℤ) - 1

private theorem nineSeries_coeff (n : ℕ) :
    levelNineSeries.coeff (nineIndex n) = nineBody.coeff n := by
  rw [nineSeries_eq, HahnSeries.coeff_single_mul, one_mul]
  rw [show nineIndex n - (-1) = ((3 * n : ℕ) : ℤ) by simp [nineIndex],
    LaurentSeries.coeff_coe_powerSeries, nineExpand, PowerSeries.coeff_expand_mul]

private theorem nineSeries_coeff_zero {t : ℤ} (ht : t ∉ Set.range nineIndex) :
    levelNineSeries.coeff t = 0 := by
  rw [nineSeries_eq, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hneg
  · rfl
  · rw [nineExpand, PowerSeries.coeff_expand, ite_eq_right]
    intro hd
    have hn : 0 ≤ t - (-1) := le_of_not_gt hneg
    obtain ⟨m, hm⟩ := hd
    apply ht
    refine ⟨m, ?_⟩
    have hc := congrArg (fun n : ℕ ↦ (n : ℤ)) hm
    simp only [Int.natAbs_of_nonneg hn, Int.natCast_mul] at hc
    norm_num at hc
    unfold nineIndex
    omega

private noncomputable def nineEuler (x : ℂ) : ℂ := ∏' n : ℕ, (1 - x ^ (n + 1))

private theorem nineEuler_expansion : NineExpansion (nineCast nineU) nineEuler := by
  intro x hx
  have h : nineTerm (nineCast nineU) x = fun n ↦ (nineU.coeff n : ℂ) * x ^ n := by
    funext n
    rw [nineTerm, nineCast_coeff]
  rw [h]
  exact (shiftsEulerProduct.2.2 x hx).2

private theorem nineEuler_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : nineEuler x ≠ 0 := by
  by_cases h₀ : x = 0
  · subst x
    simp [nineEuler]
  · let w := invQParam 1 x
    have hw : 0 < w.im := im_invQParam_pos_of_norm_lt_one (by norm_num) hx h₀
    have he := ModularForm.eta_tprod_ne_zero (z := w) hw
    rw [← qParam_right_inv (by norm_num : (1 : ℝ) ≠ 0) h₀]
    simpa only [nineEuler, ModularForm.eta_q_eq_pow, qParam, Complex.ofReal_one, div_one, w]
      using he

private theorem nineV_expansion : NineExpansion (nineCast nineV) (fun x ↦ (nineEuler x)⁻¹) := by
  apply nineExpansion_inv nineEuler_expansion
  · rw [← map_mul, nineU_mul_V, map_one]
  · exact ModularForm.differentiableOn_tprod_one_sub_pow
  · exact fun _ ↦ nineEuler_ne_zero

private theorem nineE_eq_qExpansion : nineCast nineE =
    UpperHalfPlane.qExpansion 1 ModularForm.E₄ := by
  have hB : bernoulli 4 = -1 / 30 := by
    have h := bernoulli'_eq_bernoulli 4
    rw [bernoulli'_four] at h
    norm_num at h
    simpa only [neg_div] using h.symm
  ext n
  change (nineCast nineE).coeff n =
    (UpperHalfPlane.qExpansion 1 (ModularForm.E (k := 4) (by decide))).coeff n
  rw [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) (by decide : Even 4)]
  simp only [nineCast, nineE, PowerSeries.coeff_map, PowerSeries.coeff_mk, hB]
  split_ifs <;> norm_num

private theorem nineE_hasSum (w : ℍ) :
    HasSum (nineTerm (nineCast nineE) (qParam 1 (w : ℂ))) (ModularForm.E₄ w) := by
  rw [nineE_eq_qExpansion]
  exact ModularForm.hasSum_qExpansion ModularForm.E₄ (by norm_num : (0 : ℝ) < 1)
    one_mem_strictPeriods_SL w

private noncomputable def nineEValue (x : ℂ) : ℂ :=
  if x = 0 then 1 else ModularForm.E₄ (UpperHalfPlane.ofComplex (invQParam 1 x))

private theorem nineE_expansion : NineExpansion (nineCast nineE) nineEValue := by
  apply nineExpansion_of_hasSum
  intro x hx
  by_cases h₀ : x = 0
  · subst x
    have hterm : nineTerm (nineCast nineE) 0 = fun n ↦ if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0 <;> simp [nineTerm, nineCast, nineE, hn, zero_pow]
    rw [hterm]
    simpa [nineEValue] using hasSum_ite_eq 0 (1 : ℂ)
  · have hw : 0 < (invQParam 1 x).im := im_invQParam_pos_of_norm_lt_one (by norm_num) hx h₀
    let w : ℍ := UpperHalfPlane.ofComplex (invQParam 1 x)
    have hq : qParam 1 (w : ℂ) = x := by
      have hw' : (w : ℂ) = invQParam 1 x := by
        change (↑(UpperHalfPlane.ofComplex (invQParam 1 x)) : ℂ) = _
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      rw [hw', qParam_right_inv (by norm_num) h₀]
    simpa only [hq, nineEValue, ite_eq_right h₀, w] using nineE_hasSum w

private theorem nineEValue_q (w : ℍ) : nineEValue (qParam 1 (w : ℂ)) = ModularForm.E₄ w := by
  have hn : ‖qParam 1 (w : ℂ)‖ < 1 := by
    simpa only [Nat.cast_one] using UpperHalfPlane.norm_qParam_lt_one 1 w
  have h := (nineE_expansion _ hn).2
  exact h.unique (nineE_hasSum w)

private theorem nineQ_three (z : ℂ) : qParam 1 (3 * z) = qParam 1 z ^ (3 : ℕ) := by
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem nineEta_pow (z : ℂ) :
    ModularForm.eta (3 * z) ^ 8 = qParam 1 z * nineEuler (qParam 1 z ^ (3 : ℕ)) ^ 8 := by
  rw [← nineQ_three]
  simp only [ModularForm.eta, mul_pow, nineEuler, ModularForm.eta_q_eq_pow, qParam,
    Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem nineHolomorphic : MDiff Inputs.hNine := by
  intro z
  have hz : 0 < (3 * (z : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) z.im_pos
  have hs : MDiffAt (fun w : ℍ ↦ 3 * (w : ℂ)) z :=
    mdifferentiableAt_const.mul UpperHalfPlane.mdifferentiable_coe.mdifferentiableAt
  have hscale : MDiffAt (fun w : ℍ ↦ UpperHalfPlane.ofComplex (3 * (w : ℂ))) z :=
    (UpperHalfPlane.mdifferentiableAt_ofComplex hz).comp z hs
  have hE : MDiffAt (fun w : ℍ ↦ ModularForm.E₄ (UpperHalfPlane.ofComplex (3 * (w : ℂ)))) z :=
    (ModularFormClass.holo ModularForm.E₄ _).comp z hscale
  have hη₀ : MDiffAt ModularForm.eta (3 * (z : ℂ)) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).mdifferentiableAt
  have hη : MDiffAt (fun w : ℍ ↦ ModularForm.eta (3 * (w : ℂ))) z := hη₀.comp z hs
  exact hE.div (hη.pow 8) (pow_ne_zero _ (ModularForm.eta_ne_zero hz))

private theorem nineLaurentExpansion :
    HasIntegralLaurentExpansion Inputs.hNine levelNineSeries := by
  intro z
  let q := qParam 1 (z : ℂ)
  have hq : q ≠ 0 := qParam_ne_zero _
  have hqx : ‖q ^ (3 : ℕ)‖ < 1 := by
    rw [norm_pow]
    apply pow_lt_one₀ (norm_nonneg _) _ (by decide : (3 : ℕ) ≠ 0)
    simpa only [q, Nat.cast_one] using UpperHalfPlane.norm_qParam_lt_one 1 z
  let f (x : ℂ) := nineEValue x * ((nineEuler x)⁻¹) ^ 8
  have hbody : NineExpansion (nineCast nineBody) f := by
    simpa only [nineBody, map_mul, map_pow, f] using
      nineExpansion_mul nineE_expansion (nineExpansion_pow nineV_expansion 8)
  have hz3 : 0 < (3 * (z : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) z.im_pos
  let w : ℍ := UpperHalfPlane.ofComplex (3 * (z : ℂ))
  have hw : (w : ℂ) = 3 * (z : ℂ) := by
    change (↑(UpperHalfPlane.ofComplex (3 * (z : ℂ))) : ℂ) = _
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz3]
  have hE : nineEValue (q ^ (3 : ℕ)) = ModularForm.E₄ w := by
    simpa only [hw, nineQ_three, q] using nineEValue_q w
  have hf : f (q ^ (3 : ℕ)) * q⁻¹ = Inputs.hNine z := by
    change nineEValue (q ^ (3 : ℕ)) * (nineEuler (q ^ (3 : ℕ)))⁻¹ ^ 8 * q⁻¹ =
      ModularForm.E₄ w / ModularForm.eta (3 * (z : ℂ)) ^ 8
    rw [hE, nineEta_pow]
    change _ = ModularForm.E₄ w / (q * nineEuler (q ^ (3 : ℕ)) ^ 8)
    rw [div_eq_mul_inv, mul_inv_rev, inv_pow, ← mul_assoc]
  let term (t : ℤ) := (levelNineSeries.coeff t : ℂ) * q ^ t
  have hzero (t : ℤ) (ht : t ∉ Set.range nineIndex) : term t = 0 := by
    simp [term, nineSeries_coeff_zero ht]
  have hterm (n : ℕ) : term (nineIndex n) = nineTerm (nineCast nineBody) (q ^ (3 : ℕ)) n * q⁻¹ := by
    change (levelNineSeries.coeff (nineIndex n) : ℂ) * q ^ (nineIndex n) = _
    rw [nineSeries_coeff]
    simp only [nineIndex, nineTerm, nineCast_coeff]
    rw [zpow_sub₀ hq, show 3 * (n : ℤ) = ((3 * n : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_one, div_eq_mul_inv, pow_mul, mul_assoc]
  have hindex : Function.Injective nineIndex := by
    intro a b h
    unfold nineIndex at h
    omega
  obtain ⟨hs, he⟩ := hbody _ hqx
  change Summable (fun t ↦ ‖term t‖) ∧ HasSum term (Inputs.hNine z)
  refine ⟨?_, (hindex.hasSum_iff hzero).1 ?_⟩
  · have hn : HasSum ((fun t ↦ ‖term t‖) ∘ nineIndex)
        ((∑' n, ‖nineTerm (nineCast nineBody) (q ^ (3 : ℕ)) n‖) * ‖q⁻¹‖) := by
      change HasSum (fun n ↦ ‖term (nineIndex n)‖) _
      simpa only [hterm, norm_mul] using hs.hasSum.mul_right ‖q⁻¹‖
    exact ((hindex.hasSum_iff (fun t ht ↦ by simp [hzero t ht])).1 hn).summable
  · change HasSum (fun n ↦ term (nineIndex n)) (Inputs.hNine z)
    simpa only [hterm, hf] using he.mul_right q⁻¹

/-- The level-nine quotient has integral Laurent expansion with a simple pole and support in
one residue class modulo three (`lem:coeff`). -/
@[blueprint "lem_level_nine_fourier"]
theorem levelNineFourier :
    MDiff Inputs.hNine ∧ HasIntegralLaurentExpansion Inputs.hNine levelNineSeries ∧
      levelNineSeries.coeff (-1) = 1 ∧
        ∀ t : ℤ, t ≠ -1 → levelNineSeries.coeff t ≠ 0 →
          2 ≤ t ∧ t ≡ -1 [ZMOD 3] := by
  refine ⟨nineHolomorphic, nineLaurentExpansion, ?_, ?_⟩
  · rw [← show nineIndex 0 = -1 by rfl, nineSeries_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, nineBody_constant]
  · intro t ht hc
    have hmem : t ∈ Set.range nineIndex := by
      by_contra h
      exact hc (nineSeries_coeff_zero h)
    obtain ⟨n, rfl⟩ := hmem
    have hn : n ≠ 0 := fun hn ↦ ht (by simp [nineIndex, hn])
    refine ⟨by unfold nineIndex; omega, Int.modEq_of_dvd ?_⟩
    exact ⟨-(n : ℤ), by simp [nineIndex]; ring⟩

end PartitionParityEtaPowers.Shifts
