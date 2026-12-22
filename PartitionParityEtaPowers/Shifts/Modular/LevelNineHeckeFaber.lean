/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Shifts.Modular.IntegralFaberPolynomial
public import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Order.Filter.Tendsto
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import PartitionParityEtaPowers.Shifts.LevelNineCusps
import PartitionParityEtaPowers.Shifts.Modular.IntegralLaurentExpansion
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFaber
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFaberSymmetries
import PartitionParityEtaPowers.Shifts.Modular.LevelNineHeckeFourier
import PartitionParityEtaPowers.Shifts.Modular.LevelNineSymmetries
import PartitionParityEtaPowers.Shifts.Modular.WeightZeroCuspExtensionality

/-! # The weight-zero Hecke and Faber expressions at level nine -/

public section

open scoped Manifold MatrixGroups Topology UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open Filter Function.Periodic Matrix.SpecialLinearGroup OnePoint UpperHalfPlane
open CongruenceSubgroup (Gamma0)
open ModularGroup (S)

private theorem tendsto_sub_of_same_principal_part {f g : ℍ → ℂ} {A B : LaurentSeries ℤ}
    (hA : HasIntegralLaurentExpansion f A) (hB : HasIntegralLaurentExpansion g B)
    (hAB : ∀ t ≤ 0, A.coeff t = B.coeff t) :
    Tendsto (f - g) atImInfty (𝓝 0) := by
  let c (n : ℕ) : ℂ := (A.coeff (n : ℤ) : ℂ) - (B.coeff (n : ℤ) : ℂ)
  have hsum (z : ℍ) : HasSum (fun n : ℕ ↦ c n • qParam 1 (z : ℂ) ^ n) ((f - g) z) := by
    let d (t : ℤ) : ℂ := (A.coeff t : ℂ) * qParam 1 (z : ℂ) ^ t -
      (B.coeff t : ℂ) * qParam 1 (z : ℂ) ^ t
    have hzero (t : ℤ) (ht : t ∉ Set.range (fun n : ℕ ↦ (n : ℤ))) : d t = 0 := by
      have ht' : t ≤ 0 := by
        by_contra! h
        exact ht ⟨t.toNat, Int.toNat_of_nonneg h.le⟩
      simp only [d, hAB t ht', sub_self]
    have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := fun _ _ h ↦ Int.ofNat.inj h
    have hs := (hinj.hasSum_iff hzero).mpr ((hA z).2.sub (hB z).2)
    change HasSum (fun n : ℕ ↦ d n) (f z - g z) at hs
    simpa only [c, d, zpow_natCast, smul_eq_mul, sub_mul, Pi.sub_apply] using hs
  simpa only [c, Nat.cast_zero, hAB 0 le_rfl, sub_self] using
    tendsto_atImInfty_of_hasSum_qExpansion (h := 1) zero_lt_one hsum

private def translateReal (r : ℝ) (z : ℍ) : ℍ :=
  ⟨(z : ℂ) + (r : ℂ), by
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using z.coe_im_pos⟩

private def rescale (r : ℝ) (hr : 0 < r) (z : ℍ) : ℍ :=
  ⟨(r : ℂ) * (z : ℂ), by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using mul_pos hr z.coe_im_pos⟩

private theorem translateReal_ofComplex (r : ℝ) (z : ℍ) :
    ofComplex ((z : ℂ) + (r : ℂ)) = translateReal r z :=
  ofComplex_apply_of_im_pos (translateReal r z).im_pos

private theorem tendsto_atImInfty_of_im_mul {f : ℍ → ℍ} {r : ℝ} (hr : 0 < r)
    (him : ∀ z, (f z).im = r * z.im) : Tendsto f atImInfty atImInfty := by
  refine tendsto_def.mpr fun s hs ↦ ?_
  obtain ⟨a, ha⟩ := (atImInfty_mem s).mp hs
  refine (atImInfty_mem _).mpr ⟨a / r, fun z hz ↦ ha (f z) ?_⟩
  rw [him, mul_comm]
  exact (div_le_iff₀ hr).mp hz

private theorem translateReal_tendsto (r : ℝ) : Tendsto (translateReal r) atImInfty atImInfty := by
  refine tendsto_atImInfty_of_im_mul one_pos (fun z ↦ ?_)
  change ((z : ℂ) + (r : ℂ)).im = 1 * z.im
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, coe_im, one_mul]

private theorem rescale_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (rescale r hr) atImInfty atImInfty := by
  refine tendsto_atImInfty_of_im_mul hr (fun z ↦ ?_)
  change ((r : ℂ) * (z : ℂ)).im = r * z.im
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, coe_im]

private theorem qParam_third_zpow (m : ℕ) {t : ℤ} (ht : t ≡ -(m : ℤ) [ZMOD 3]) :
    qParam 1 (1 / 3) ^ t = qParam 1 (-(m : ℂ) / 3) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ht.symm
  have hcast : (t : ℂ) = -(m : ℂ) + 3 * (k : ℂ) := by
    exact_mod_cast (show t = -(m : ℤ) + 3 * k by omega)
  simp only [qParam, Complex.ofReal_one, div_one]
  rw [← Complex.exp_int_mul, hcast]
  calc
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(m : ℂ) / 3) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      congr 1
      ring
    _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem translateThird_of_laurent {f : ℍ → ℂ} {A : LaurentSeries ℤ}
    (hA : HasIntegralLaurentExpansion f A) (m : ℕ)
    (hmod : ∀ t : ℤ, A.coeff t ≠ 0 → t ≡ -(m : ℤ) [ZMOD 3]) (z : ℍ) :
    f (translateReal (1 / 3) z) = qParam 1 (-(m : ℂ) / 3) * f z := by
  apply (hA (translateReal (1 / 3) z)).2.unique
  convert ((hA z).2.mul_left (qParam 1 (-(m : ℂ) / 3))) using 1
  ext t
  change (A.coeff t : ℂ) * qParam 1 ((z : ℂ) + ((1 / 3 : ℝ) : ℂ)) ^ t =
    qParam 1 (-(m : ℂ) / 3) * ((A.coeff t : ℂ) * qParam 1 (z : ℂ) ^ t)
  by_cases ht : A.coeff t = 0
  · simp [ht]
  · have hq : qParam 1 ((z : ℂ) + ((1 / 3 : ℝ) : ℂ)) =
        qParam 1 (z : ℂ) * qParam 1 (1 / 3) := by
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, qParam, div_one]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((z : ℂ) + 1 / 3) =
        2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (1 / 3) by ring,
        Complex.exp_add]
    rw [hq, mul_zpow, qParam_third_zpow m (hmod t ht)]
    ring

private def heckeThirdRep : SL(2, ℤ) := ⟨!![1, 0; 3, 1], by decide⟩

private def heckeTwoThirdsRep : SL(2, ℤ) := ⟨!![2, 1; 3, 2], by decide⟩

private def heckeCuspReps : Set SL(2, ℤ) := {1, S, heckeThirdRep, heckeTwoThirdsRep}

private theorem heckeRep_cover (hCuspCover : Inputs.LevelNineCuspCover) (c : OnePoint ℝ)
    (hc : IsCusp c (Gamma0 9 : Subgroup (GL (Fin 2) ℝ))) :
    ∃ γ ∈ Gamma0 9, ∃ R ∈ heckeCuspReps, c = mapGL ℝ (γ * R) • ∞ := by
  obtain ⟨_, ⟨γ, hγ, rfl⟩, r, hr, hc⟩ := hCuspCover c hc
  have hrep (R : SL(2, ℤ)) (hR : R ∈ heckeCuspReps) (heq : mapGL ℝ R • ∞ = r) :
      ∃ γ ∈ Gamma0 9, ∃ R ∈ heckeCuspReps, c = mapGL ℝ (γ * R) • ∞ :=
    ⟨γ, hγ, R, hR, by rw [map_mul, mul_smul, heq, hc]⟩
  have hentry (R : SL(2, ℤ)) (i j : Fin 2) :
      ((mapGL ℝ R : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (R i j : ℤ) := rfl
  change r = ∞ ∨ r = ((0 : ℝ) : OnePoint ℝ) ∨
    r = ((1 / 3 : ℝ) : OnePoint ℝ) ∨ r = ((2 / 3 : ℝ) : OnePoint ℝ) at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hrep 1 (by simp [heckeCuspReps]) (by simp)
  · exact hrep S (by simp [heckeCuspReps]) (by
      rw [smul_infty_eq_ite, hentry, hentry]
      norm_num [ModularGroup.coe_S])
  · exact hrep heckeThirdRep (by simp [heckeCuspReps]) (by
      rw [smul_infty_eq_ite, hentry, hentry]
      norm_num [heckeThirdRep])
  · exact hrep heckeTwoThirdsRep (by simp [heckeCuspReps]) (by
      rw [smul_infty_eq_ite, hentry, hentry]
      norm_num [heckeTwoThirdsRep])

private theorem fricke_point (z : ℍ) :
    ofComplex (-1 / ((9 : ℂ) * (z : ℂ))) = S • rescale 9 (by norm_num) z := by
  have he : ((S • rescale 9 (by norm_num) z : ℍ) : ℂ) = -1 / (9 * (z : ℂ)) := by
    rw [modular_S_smul]
    change (-(9 * (z : ℂ)))⁻¹ = -1 / (9 * (z : ℂ))
    rw [inv_neg, neg_div, one_div]
  rw [← he, ofComplex_apply_of_im_pos (S • rescale 9 (by norm_num) z : ℍ).im_pos]

private theorem heckeRep_action (R : SL(2, ℤ)) (j : ℝ) (z : ℍ)
    (hR : ((R • z : ℍ) : ℂ) = ((j : ℂ) * (z : ℂ) + ((j : ℂ) ^ 2 - 1) / 3) /
      (3 * (z : ℂ) + (j : ℂ))) :
    R • z = translateReal (j / 3) (ofComplex (-1 / (9 * (translateReal (j / 3) z : ℂ)))) := by
  apply UpperHalfPlane.ext
  rw [hR, fricke_point, modular_S_smul]
  change _ = (-(9 * ((z : ℂ) + ((j / 3 : ℝ) : ℂ))))⁻¹ + ((j / 3 : ℝ) : ℂ)
  push_cast
  have hne : 3 * (z : ℂ) + (j : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    norm_num [Complex.add_im, Complex.mul_im] at him
    exact z.im_pos.ne' him
  rw [show -(9 * ((z : ℂ) + (j : ℂ) / 3)) = -3 * (3 * (z : ℂ) + (j : ℂ)) by ring]
  rw [show (j : ℂ) * (z : ℂ) + ((j : ℂ) ^ 2 - 1) / 3 =
    ((j : ℂ) * (3 * (z : ℂ) + (j : ℂ)) - 1) / 3 by ring]
  generalize 3 * (z : ℂ) + (j : ℂ) = d at hne ⊢
  field_simp [hne]
  ring

/-- At indices prime to three, the unnormalized weight-zero Hecke sum at level nine is the
normalized integral Faber evaluation (`lem:coeff`). -/
@[blueprint "lem_level_nine_hecke_faber"]
theorem levelNineHecke_eq_faber
    (hModularity : Inputs.LevelNineModularity)
    (hHecke : Inputs.UnramifiedWeightZeroHecke) (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) (z : ℍ) :
    Inputs.weightZeroHeckeSum m Inputs.hNine z =
      (integralFaberPolynomial levelNineSeries m).eval₂ (Int.castRingHom ℂ) (Inputs.hNine z) := by
  let H := Inputs.weightZeroHeckeSum m Inputs.hNine
  let P := fun w : ℍ ↦ (integralFaberPolynomial levelNineSeries m).eval₂ (Int.castRingHom ℂ)
    (Inputs.hNine w)
  let D := H - P
  have hcop : m.Coprime 9 := (show Nat.Prime 3 by decide).coprime_pow_of_not_dvd (m := 2) hm3
  obtain ⟨hInvH, hFrH⟩ := hHecke 9 m (by decide) hm hcop Inputs.hNine hModularity
  obtain ⟨hH, A, hA, hAp, _, hmod⟩ := levelNineHeckeFourier m hm
  obtain ⟨hP, hB, hBp, _, _⟩ := levelNineFaber_expansion m hm
  obtain ⟨hFrP, hTrP⟩ := levelNineFaberSymmetries m hm
  have hZero : Tendsto D atImInfty (𝓝 0) :=
    tendsto_sub_of_same_principal_part hA hB (fun t ht ↦ (hAp t ht).trans (hBp t ht).symm)
  have hInv : Inputs.IsWeightZeroInvariant (Gamma0 9) D := by
    intro γ hγ w
    change H (γ • w) - P (γ • w) = H w - P w
    rw [show H (γ • w) = H w from hInvH γ hγ w]
    dsimp only [P]
    rw [hModularity γ hγ w]
  have hFr (w : ℍ) : D (ofComplex (-1 / (9 * (w : ℂ)))) = D w := by
    rw [levelNineSymmetries.1] at hFrH
    exact congrArg₂ (· - ·) (congrFun hFrH w) (congrFun hFrP w)
  let phase := qParam 1 (-(m : ℂ) / 3)
  have hTr (w : ℍ) : D (translateReal (1 / 3) w) = phase * D w := by
    have hp := hTrP w
    rw [show ((1 : ℂ) / 3) = ((1 / 3 : ℝ) : ℂ) by
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat],
      translateReal_ofComplex] at hp
    change H (translateReal (1 / 3) w) - P (translateReal (1 / 3) w) = phase * (H w - P w)
    rw [show H (translateReal (1 / 3) w) = phase * H w from
      translateThird_of_laurent hA m (hmod hm3) w,
      show P (translateReal (1 / 3) w) = phase * P w from hp, mul_sub]
  have hTr₂ (w : ℍ) : D (translateReal (2 / 3) w) = (phase * phase) * D w := by
    have he : translateReal (2 / 3) w = translateReal (1 / 3) (translateReal (1 / 3) w) := by
      apply UpperHalfPlane.ext
      change (w : ℂ) + ((2 / 3 : ℝ) : ℂ) =
        (w : ℂ) + ((1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)
      push_cast
      ring
    rw [he, hTr, hTr, mul_assoc]
  -- Each cusp representative reduces to a rescaling or translation at infinity.
  have hDecay : ∀ R ∈ heckeCuspReps, Tendsto (fun w ↦ D (R • w)) atImInfty (𝓝 0) := by
    intro R hR
    simp only [heckeCuspReps, Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · simpa only [one_smul] using hZero
    · have he (w : ℍ) : ofComplex (-1 / (9 * (rescale (1 / 9) (by norm_num) w : ℂ))) =
          S • w := by
        rw [fricke_point]
        congr 1
        apply UpperHalfPlane.ext
        change ((9 : ℝ) : ℂ) * (((1 / 9 : ℝ) : ℂ) * (w : ℂ)) = (w : ℂ)
        push_cast
        ring
      have hd (w : ℍ) : D (S • w) = D (rescale (1 / 9) (by norm_num) w) := by
        rw [← he, hFr]
      simpa only [Function.comp_def, hd] using hZero.comp (rescale_tendsto (1 / 9) (by norm_num))
    · have he (w : ℍ) := heckeRep_action heckeThirdRep 1 w (by
        rw [coe_specialLinearGroup_apply]
        norm_num [heckeThirdRep])
      simpa only [Function.comp_def, he, hTr, hFr, mul_zero] using
        (hZero.comp (translateReal_tendsto (1 / 3))).const_mul phase
    · have he (w : ℍ) := heckeRep_action heckeTwoThirdsRep 2 w (by
        rw [coe_specialLinearGroup_apply]
        norm_num [heckeTwoThirdsRep])
      simpa only [Function.comp_def, he, hTr₂, hFr, mul_zero] using
        (hZero.comp (translateReal_tendsto (2 / 3))).const_mul (phase * phase)
  have hD : D = 0 := weightZeroCuspExtensionality (Gamma0 9) heckeCuspReps
    (heckeRep_cover levelNineCuspCover) D (hH.sub hP) hInv
    (fun R hR ↦ IsZeroAtImInfty.isBoundedAtImInfty (hDecay R hR)) hZero
  exact sub_eq_zero.mp (congrFun hD z)

end PartitionParityEtaPowers.Shifts
