/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Shifts.Rank.ResidueProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.NumberTheory.ModularForms.SlashInvariantForms
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFourier
import PartitionParityEtaPowers.Shifts.Rank.JInvariantGrowth
import PartitionParityEtaPowers.Shifts.Rank.RationalPullbackGrowth
import PartitionParityEtaPowers.Shifts.Rank.TranslateInvariant

/-! # Clearing all cusp poles of a projected function -/

public section

open scoped BigOperators Manifold MatrixGroups ModularForm UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open CongruenceSubgroup Filter Matrix UpperHalfPlane

private noncomputable def cuspParamNorm (z : ℍ) : ℝ :=
  ‖Function.Periodic.qParam 1 (z : ℂ)‖

private theorem cuspParamNorm_pos (z : ℍ) : 0 < cuspParamNorm z :=
  norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _)

private theorem cuspParamNorm_le_one (z : ℍ) : cuspParamNorm z ≤ 1 :=
  (Function.Periodic.norm_qParam_lt_one one_pos z.im_pos).le

private noncomputable def rankTranslate (m j : ℕ) (z : ℍ) : ℍ :=
  ofComplex ((z : ℂ) + (j : ℂ) / (m : ℂ))

private theorem rankTranslate_mdiff (m j : ℕ) : MDiff (rankTranslate m j) := by
  have h : MDiff (fun z : ℍ ↦ (z : ℂ) + (j : ℂ) / (m : ℂ)) :=
    mdifferentiable_coe.add mdifferentiable_const
  intro z
  exact (mdifferentiableAt_ofComplex (by simpa using z.im_pos)).comp z (h z)

private noncomputable def rankProjectionCharacter (m : ℕ) (b : ℤ) (j : ℕ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (j : ℂ) / (m : ℂ)))

private theorem rankProjection_mdiff (m : ℕ) (b : ℤ) (Q : Polynomial ℂ) :
    MDiff (rankResidueProjection m b (fun z ↦ Q.eval (Inputs.hNine z))) := by
  unfold rankResidueProjection
  refine mdifferentiable_const.mul ?_
  have hsum : MDiff (∑ j ∈ Finset.range m,
      fun z : ℍ ↦ rankProjectionCharacter m b j * Q.eval (Inputs.hNine (rankTranslate m j z))) := by
    apply MDifferentiable.sum
    intro j _
    have hQ : MDiff (fun w : ℂ ↦ Q.eval w) := Q.differentiable.mdifferentiable
    exact mdifferentiable_const.mul (hQ.comp (levelNineFourier.1.comp (rankTranslate_mdiff m j)))
  simpa only [Finset.sum_fn, rankTranslate, rankProjectionCharacter] using hsum

private theorem rankProjection_invariant (hMod : Inputs.LevelNineModularity)
    (m : ℕ) (hm : 0 < m) (b : ℤ) (Q : Polynomial ℂ) :
    Inputs.IsWeightZeroInvariant (Gamma1 (9 * m ^ 2))
      (rankResidueProjection m b (fun z ↦ Q.eval (Inputs.hNine z))) := by
  intro σ hσ z
  unfold rankResidueProjection
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := rank_translate_invariant 9 m (by decide) hm Inputs.hNine hMod (j : ℤ) σ hσ z
  simpa only [Int.cast_natCast, rankProjectionCharacter] using
    congrArg (fun x : ℂ ↦ rankProjectionCharacter m b j * Q.eval x) hj

private noncomputable def positiveIntegralGL (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) :
    GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero (A.map (Int.castRingHom ℝ)) (by
    change (A.map fun x : ℤ ↦ (x : ℝ)).det ≠ 0
    rw [← Int.cast_det]; exact Int.cast_ne_zero.mpr hA.ne')

private theorem positiveIntegralGL_det (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) :
    (positiveIntegralGL A hA).det.val = (A.det : ℝ) := by
  change (A.map fun x : ℤ ↦ (x : ℝ)).det = _
  rw [Int.cast_det]

private theorem positiveIntegralGL_mul_SL (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : 0 < A.det) (σ : SL(2, ℤ)) (hB : 0 < (A * (σ : Matrix (Fin 2) (Fin 2) ℤ)).det) :
    positiveIntegralGL (A * (σ : Matrix (Fin 2) (Fin 2) ℤ)) hB =
      positiveIntegralGL A hA * SpecialLinearGroup.mapGL ℝ σ := by
  apply Units.ext
  rw [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix]
  change (A * (σ : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom ℝ) =
    A.map (Int.castRingHom ℝ) * (σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  exact Matrix.map_mul

private theorem rank_cusp_cube (m : ℕ) (hm : 0 < m) (j : ℕ) (σ : SL(2, ℤ)) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, ∃ hA : 0 < A.det,
      A.det = 3 * (m : ℤ) ^ 2 ∧ ∀ z : ℍ,
        Inputs.hNine (rankTranslate m j (σ • z)) ^ 3 =
          rankJInvariant (positiveIntegralGL A hA • z) := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![3 * (m : ℤ), 3 * (j : ℤ); 0, (m : ℤ)]
  have hMdet : M.det = 3 * (m : ℤ) ^ 2 := by simp [M, Matrix.det_fin_two, pow_two, mul_assoc]
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  have hM : 0 < M.det := hMdet ▸ (mul_pos (by decide) (pow_pos hmZ 2))
  let A := M * (σ : Matrix (Fin 2) (Fin 2) ℤ)
  have hAdet : A.det = 3 * (m : ℤ) ^ 2 := by simp [A, Matrix.det_mul, hMdet, σ.property]
  have hA : 0 < A.det := hAdet ▸ (mul_pos (by decide) (pow_pos hmZ 2))
  refine ⟨A, hA, hAdet, fun z ↦ ?_⟩
  rw [rank_j_invariant.2.2.2, positiveIntegralGL_mul_SL M hM σ hA, mul_smul]
  change rankJInvariant (ofComplex (3 * (rankTranslate m j (σ • z) : ℂ))) =
    rankJInvariant (positiveIntegralGL M hM • (σ • z))
  congr 1
  generalize σ • z = w
  apply UpperHalfPlane.ext
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw : 0 < ((w : ℂ) + (j : ℂ) / (m : ℂ)).im := by simpa using w.im_pos
  have h3w : 0 < (3 * ((w : ℂ) + (j : ℂ) / (m : ℂ))).im := by
    simpa [Complex.mul_im] using (mul_pos (by norm_num : (0 : ℝ) < 3) hw)
  have hdet : 0 < (positiveIntegralGL M hM).det.val := by
    rw [positiveIntegralGL_det]; exact_mod_cast hM
  rw [coe_smul_of_det_pos hdet]
  simp only [rankTranslate, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos h3w, coe_mk]
  change 3 * ((w : ℂ) + (j : ℂ) / (m : ℂ)) =
    (((((M.map (Int.castRingHom ℝ)) 0 0 : ℝ) : ℂ) * (w : ℂ) +
      (((M.map (Int.castRingHom ℝ)) 0 1 : ℝ) : ℂ)) /
      ((((M.map (Int.castRingHom ℝ)) 1 0 : ℝ) : ℂ) * (w : ℂ) +
        (((M.map (Int.castRingHom ℝ)) 1 1 : ℝ) : ℂ)))
  simp [M, Matrix.map_apply, Int.cast_mul]
  field_simp

private theorem rank_translate_scaled_bound (m : ℕ) (hm : 0 < m) (σ : SL(2, ℤ)) :
    ∃ K : ℝ, ∀ j : ℕ, ∀ᶠ z in atImInfty,
      ‖Inputs.hNine (rankTranslate m j (σ • z))‖ * cuspParamNorm z ^ (m ^ 2) ≤ K := by
  obtain ⟨C, Y, hC, hY, hJ⟩ := rank_j_invariant.2.2.1
  have hJ' (z : ℍ) (hz : Y ≤ z.im) :
      ‖rankJInvariant z‖ ≤ C * Real.rpow ‖Function.Periodic.qParam 1 (z : ℂ)‖ (-(1 : ℝ)) := by
    change ‖rankJInvariant z‖ ≤ C * ‖Function.Periodic.qParam 1 (z : ℂ)‖ ^ (-(1 : ℝ))
    simpa only [Real.rpow_neg_one] using hJ z hz
  refine ⟨max 1 C, fun j ↦ ?_⟩
  obtain ⟨A, hA, hAdet, hcube⟩ := rank_cusp_cube m hm j σ
  obtain ⟨Y', _, hbound⟩ := rank_rational_pullback_growth rankJInvariant rank_j_invariant.2.1
    C Y 1 hC hY zero_le_one hJ' A hA
  refine (atImInfty_mem _).mpr ⟨Y', fun z hz ↦ ?_⟩
  have h := hbound z hz
  change ‖rankJInvariant (positiveIntegralGL A hA • z)‖ ≤
    C * cuspParamNorm z ^ (-1 * (A.det : ℝ)) at h
  rw [← hcube z, norm_pow, hAdet, neg_one_mul, Real.rpow_neg (cuspParamNorm_pos z).le] at h
  have hcast : ((3 * (m : ℤ) ^ 2 : ℤ) : ℝ) = ((m ^ 2 * 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Real.rpow_natCast, ← div_eq_mul_inv] at h
  have hpowpos := pow_pos (cuspParamNorm_pos z) (m ^ 2 * 3)
  -- Bound the translate after multiplication by the compensating power of `|q|`.
  have hscaled := (le_div_iff₀ hpowpos).mp h
  rw [pow_mul, ← mul_pow] at hscaled
  exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (zero_le_one.trans (le_max_left 1 C))
    (hscaled.trans ((le_max_right 1 C).trans (le_self_pow₀ (le_max_left 1 C) (by decide))))

private theorem rank_polynomial_scaled_bound (Q : Polynomial ℂ) {B k : ℕ} (hQ : Q.natDegree ≤ B)
    (w : ℂ) {r K : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (h : ‖w‖ * r ^ k ≤ K) :
    ‖Q.eval w‖ * r ^ (k * B) ≤ ∑ i ∈ Finset.range (B + 1), ‖Q.coeff i‖ * K ^ i := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hiB : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    _ = ‖Q.coeff i‖ * (‖w‖ ^ i * r ^ (k * B)) := by rw [norm_mul, norm_pow, mul_assoc]
    _ ≤ ‖Q.coeff i‖ * (‖w‖ ^ i * r ^ (k * i)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr hr₁ (Nat.mul_le_mul_left k hiB)) (pow_nonneg (norm_nonneg _) _))
        (norm_nonneg _)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (norm_nonneg _)

private theorem rank_projection_scaled_bound (m : ℕ) (hm : 0 < m) (b : ℤ) (Q : Polynomial ℂ)
    {B : ℕ} (hQ : Q.natDegree ≤ B) (σ : SL(2, ℤ)) :
    ∃ L : ℝ, ∀ᶠ z in atImInfty,
      ‖rankResidueProjection m b (fun w ↦ Q.eval (Inputs.hNine w)) (σ • z)‖ *
        cuspParamNorm z ^ (m ^ 2 * B) ≤ L := by
  obtain ⟨K, hK⟩ := rank_translate_scaled_bound m hm σ
  let L := ∑ i ∈ Finset.range (B + 1), ‖Q.coeff i‖ * K ^ i
  let c := rankProjectionCharacter m b
  refine ⟨‖(m : ℂ)⁻¹‖ * ∑ j ∈ Finset.range m, ‖c j‖ * L, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range m)).mpr (fun j _ ↦ hK j)] with z hz
  let w := fun j ↦ Inputs.hNine (rankTranslate m j (σ • z))
  change ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, c j * Q.eval (w j)‖ *
    cuspParamNorm z ^ (m ^ 2 * B) ≤ _
  rw [norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hq := pow_nonneg (cuspParamNorm_pos z).le (m ^ 2 * B)
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hq).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rank_polynomial_scaled_bound Q hQ (w j) (cuspParamNorm_pos z).le (cuspParamNorm_le_one z)
      (hz j hj)) (norm_nonneg _)

private theorem rank_discriminant_mul_slash (u : ℕ) (P : ℍ → ℂ) (σ : SL(2, ℤ)) :
    ((fun z : ℍ ↦ ModularForm.discriminant z ^ u * P z) ∣[((12 * u : ℕ) : ℤ)] σ) =
      fun z ↦ ModularForm.discriminant z ^ u * P (σ • z) := by
  have hσ : SpecialLinearGroup.mapGL ℝ σ ∈ 𝒮ℒ := ⟨σ, rfl⟩
  have hΔ : ModularForm.discriminant ∣[(12 : ℤ)] σ = ModularForm.discriminant :=
    SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _ hσ
  funext z
  have hΔz := congrFun hΔ z
  rw [ModularForm.SL_slash_apply] at hΔz ⊢
  rw [show -((12 * u : ℕ) : ℤ) = (-12 : ℤ) * (u : ℤ) by push_cast; ring,
    _root_.zpow_mul, zpow_natCast, mul_right_comm, ← mul_pow, hΔz]

private theorem rank_clear_at_infty (m : ℕ) (hm : 0 < m) (b : ℤ) (Q : Polynomial ℂ)
    {B u : ℕ} (hQ : Q.natDegree ≤ B) (hu : m ^ 2 * B ≤ u) (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun z : ℍ ↦ ModularForm.discriminant z ^ u *
      rankResidueProjection m b (fun w ↦ Q.eval (Inputs.hNine w)) z) ∣[((12 * u : ℕ) : ℤ)] σ) := by
  rw [rank_discriminant_mul_slash]
  obtain ⟨K, hK⟩ := rank_projection_scaled_bound m hm b Q hQ σ
  obtain ⟨D, hD, hΔ⟩ := Asymptotics.isBigO_iff'.mp
    (CuspFormClass.exp_decay_atImInfty CuspForm.discriminant one_pos one_mem_strictPeriods_SL)
  have hΔ' : ∀ᶠ z in atImInfty, ‖ModularForm.discriminant z‖ ≤ D * cuspParamNorm z := by
    simpa [cuspParamNorm, Function.Periodic.norm_qParam, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hΔ
  let f := fun z : ℍ ↦ ModularForm.discriminant z ^ u *
    rankResidueProjection m b (fun w ↦ Q.eval (Inputs.hNine w)) (σ • z)
  change IsBoundedAtImInfty f
  rw [isBoundedAtImInfty_iff]
  refine ⟨D ^ u * K, (atImInfty_mem {z | ‖f z‖ ≤ D ^ u * K}).mp ?_⟩
  filter_upwards [hK, hΔ'] with z hzK hzΔ
  simp only [f, norm_mul, norm_pow]
  have hΔu := pow_le_pow_left₀ (norm_nonneg _) hzΔ u
  refine (mul_le_mul_of_nonneg_right hΔu (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc, mul_comm (cuspParamNorm z ^ u)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD.le _)
  have hq := pow_le_pow_of_le_one (cuspParamNorm_pos z).le (cuspParamNorm_le_one z) hu
  exact (mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans hzK

/-- Multiplying the residue projection of `Q(H₉)` by a sufficient power of the
classical discriminant produces a holomorphic modular form, including at the
cusps. The zero polynomial is included. Used in `eq:rankwitness`. -/
@[blueprint "lem_rank_clear_poles"]
theorem rank_clear_poles (hMod : Inputs.LevelNineModularity)
    (m : ℕ) (hm : 0 < m) (b : ℤ) (B : ℕ) (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ B)
    (u : ℕ) (hu : m ^ 2 * B ≤ u) :
    ∃ F : ModularForm (Gamma1 (9 * m ^ 2) : Subgroup (GL (Fin 2) ℝ)) ((12 * u : ℕ) : ℤ),
      (F : ℍ → ℂ) = fun z ↦ ModularForm.discriminant z ^ u *
        rankResidueProjection m b (fun w ↦ Q.eval (Inputs.hNine w)) z := by
  let Γ := Gamma1 (9 * m ^ 2)
  let P := rankResidueProjection m b (fun w ↦ Q.eval (Inputs.hNine w))
  let f := fun z : ℍ ↦ ModularForm.discriminant z ^ u * P z
  let _ : NeZero (9 * m ^ 2) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ hm.ne')⟩
  refine ⟨{ toFun := f, slash_action_eq' := ?_, holo' := ?_, bdd_at_cusps' := ?_ }, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    change f ∣[((12 * u : ℕ) : ℤ)] σ = f
    rw [rank_discriminant_mul_slash]
    exact funext fun z ↦ congrArg (fun x ↦ ModularForm.discriminant z ^ u * x)
      (rankProjection_invariant hMod m hm b Q σ hσ z)
  · exact (CuspForm.discriminant.holo'.pow u).mul (rankProjection_mdiff m b Q)
  · intro c hc
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Γ : Subgroup (GL (Fin 2) ℝ))).mp hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc').mpr fun σ _ ↦
      rank_clear_at_infty m hm b Q hQ hu σ

end PartitionParityEtaPowers.Shifts
