/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import PartitionParityEtaPowers.Inputs.Modular
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # The integral expansion of the classical discriminant -/

public section

open scoped BigOperators MatrixGroups PowerSeries.WithPiTopology Topology UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open CongruenceSubgroup Filter UpperHalfPlane

private noncomputable def discriminantSeries : PowerSeries ℤ :=
  PowerSeries.X * (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1))) ^ 24

private noncomputable def discriminantPartial (s : Finset ℕ) : Polynomial ℤ :=
  Polynomial.X * (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1))) ^ 24

private noncomputable def discriminantPartialℂ (s : Finset ℕ) : Polynomial ℂ :=
  (discriminantPartial s).map (Int.castRingHom ℂ)

private noncomputable def discriminantProduct (q : ℂ) : ℂ :=
  q * (∏' i : ℕ, (1 - q ^ (i + 1))) ^ 24

private theorem discriminantPartial_series_tendsto :
    Tendsto (fun s : Finset ℕ ↦ (discriminantPartial s : PowerSeries ℤ)) atTop
      (𝓝 discriminantSeries) := by
  -- In the coefficient topology over `ℤ`, these limits give coefficient stabilization.
  have hp := (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow (R := ℤ)).hasProd
  change Tendsto (fun s : Finset ℕ ↦ ∏ i ∈ s, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ))
    atTop (𝓝 (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ))) at hp
  have heq (s : Finset ℕ) : (discriminantPartial s : PowerSeries ℤ) =
      PowerSeries.X * (∏ i ∈ s, (1 - PowerSeries.X ^ (i + 1))) ^ 24 := by
    change Polynomial.coeToPowerSeries.ringHom (discriminantPartial s) = _
    unfold discriminantPartial
    rw [map_mul, map_pow, map_prod]
    simp
  simpa only [heq, discriminantSeries] using (hp.pow 24).const_mul PowerSeries.X

private theorem discriminantPartial_coeff_tendsto (n : ℕ) :
    Tendsto (fun s : Finset ℕ ↦ ((discriminantPartial s).coeff n : ℂ)) atTop
      (𝓝 (discriminantSeries.coeff n : ℂ)) := by
  have h := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mp
    discriminantPartial_series_tendsto n
  simpa only [Function.comp_def, Polynomial.coeff_coe] using
    (Int.cast_continuous (R := ℂ)).continuousAt.tendsto.comp h

private theorem fixed_locallyUniformlyOn (f : ℂ → ℂ) (U : Set ℂ) :
    TendstoLocallyUniformlyOn (fun _ : Finset ℕ ↦ f) f atTop U :=
  (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
    Eventually.of_forall fun _ x _ ↦ by simpa only [dist_self] using hε).tendstoLocallyUniformlyOn

private theorem discriminantPartial_analytic_tendsto :
    TendstoLocallyUniformlyOn (fun s q ↦ (discriminantPartialℂ s).eval q) discriminantProduct
      atTop (Metric.ball (0 : ℂ) 1) := by
  -- Mathlib gives locally uniform convergence of the unpowered Euler product.
  let U := Metric.ball (0 : ℂ) 1
  let E := fun q : ℂ ↦ ∏' i : ℕ, (1 - q ^ (i + 1))
  let P := fun (s : Finset ℕ) (q : ℂ) ↦ ∏ i ∈ s, (1 - q ^ (i + 1))
  have hP : TendstoLocallyUniformlyOn P E atTop U :=
    hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hE : ContinuousOn E U := ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hp (k : ℕ) : TendstoLocallyUniformlyOn (fun s q ↦ P s q ^ k)
      (fun q ↦ E q ^ k) atTop U := by
    induction k with
    | zero => simpa only [pow_zero] using fixed_locallyUniformlyOn (fun _ ↦ 1) U
    | succ k ih => simpa only [pow_succ] using ih.fun_mul₀ hP (hE.pow k) hE
  have heval (s : Finset ℕ) (q : ℂ) : (discriminantPartialℂ s).eval q = q * P s q ^ 24 := by
    rw [discriminantPartialℂ, ← Polynomial.eval₂_eq_eval_map]
    simp only [discriminantPartial, P, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_finsetProd, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
  change TendstoLocallyUniformlyOn _ (fun q ↦ q * E q ^ 24) atTop U
  simpa only [heval, id_eq] using
    (fixed_locallyUniformlyOn id U).fun_mul₀ (hp 24) continuous_id.continuousOn (hE.pow 24)

private theorem iteratedDeriv_eval_polynomial (n : ℕ) (P : Polynomial ℂ) :
    iteratedDeriv n (fun q ↦ P.eval q) = fun q ↦ (Polynomial.derivative^[n] P).eval q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun _ ↦ Polynomial.deriv _

private theorem discriminantPartial_deriv_tendsto (n : ℕ) :
    TendstoLocallyUniformlyOn (fun s ↦ iteratedDeriv n (fun q ↦ (discriminantPartialℂ s).eval q))
      (iteratedDeriv n discriminantProduct) atTop (Metric.ball (0 : ℂ) 1) := by
  -- Cauchy's integral formula lets derivatives pass through the locally uniform limit.
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using discriminantPartial_analytic_tendsto
  | succ n ih =>
    have hd (s : Finset ℕ) : DifferentiableOn ℂ
        (iteratedDeriv n (fun q ↦ (discriminantPartialℂ s).eval q)) (Metric.ball (0 : ℂ) 1) := by
      rw [iteratedDeriv_eval_polynomial]
      exact (Polynomial.differentiable _).differentiableOn
    simpa only [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (Eventually.of_forall hd) Metric.isOpen_ball

private theorem discriminantPartial_taylor (s : Finset ℕ) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ (discriminantPartialℂ s).eval q) 0 =
      ((discriminantPartial s).coeff n : ℂ) := by
  simp only [iteratedDeriv_eval_polynomial, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
    discriminantPartialℂ, Polynomial.coeff_map, Int.coe_castRingHom]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem discriminant_cusp_eventuallyEq :
    cuspFunction 1 ModularForm.discriminant =ᶠ[𝓝 (0 : ℂ)] discriminantProduct := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  calc
    _ = q * ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24 := ModularForm.discriminant_cuspFunction_eqOn hq
    _ = _ := congrArg (q * ·)
      ((ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.multipliable hq).tprod_pow 24)

private theorem discriminant_qExpansion_integral :
    Inputs.IsIntegralQExpansion ModularForm.discriminant (fun n ↦ discriminantSeries.coeff n) := by
  intro n
  rw [qExpansion_coeff, discriminant_cusp_eventuallyEq.iteratedDeriv_eq n]
  have ht := (discriminantPartial_deriv_tendsto n).tendsto_at
    (Metric.mem_ball_self (zero_lt_one : (0 : ℝ) < 1))
  have ht' := ht.const_mul ((n.factorial : ℂ)⁻¹)
  exact tendsto_nhds_unique (by simpa only [discriminantPartial_taylor] using ht')
    (discriminantPartial_coeff_tendsto n)

/-- The discriminant is a nowhere-vanishing function on the upper half-plane,
is a cusp form of weight twelve at level one, and has integral expansion at
infinity with first term `q`. Used in `eq:rankwitness`. -/
@[blueprint "lem_rank_discriminant_expansion"]
theorem rank_discriminant_expansion :
    (∃ F : CuspForm (Gamma 1 : Subgroup (GL (Fin 2) ℝ)) 12,
      (F : ℍ → ℂ) = ModularForm.discriminant) ∧
      (∀ z : ℍ, ModularForm.discriminant z ≠ 0) ∧
      ∃ a : ℕ → ℤ, Inputs.IsIntegralQExpansion ModularForm.discriminant a ∧
        a 0 = 0 ∧ a 1 = 1 := by
  refine ⟨?_, ModularForm.discriminant_ne_zero,
    fun n ↦ discriminantSeries.coeff n, discriminant_qExpansion_integral, ?_, ?_⟩
  · rw [Gamma_one_coe_eq_SL]
    exact ⟨CuspForm.discriminant, CuspForm.coe_discriminant⟩
  · simp [discriminantSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  · have h := (discriminant_qExpansion_integral 1).symm.trans
      ModularForm.discriminant_qExpansion_coeff_one
    exact_mod_cast h

end PartitionParityEtaPowers.Shifts
