/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Periodic
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Shifts.Modular.IntegralFaberPolynomial
public import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.MulAntidiagonal
import Mathlib.Data.Int.ModEq
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFourier
import PartitionParityEtaPowers.Shifts.Modular.LevelNineSymmetries
import PartitionParityEtaPowers.Shifts.Modular.MonicLaurentFaber

/-! # Symmetries of the integral Faber evaluations -/

public section

open scoped BigOperators UpperHalfPlane
open Function.Periodic (qParam qParam_ne_zero)

namespace PartitionParityEtaPowers.Shifts

open Polynomial

noncomputable section

private abbrev ComplexLaurent := LaurentSeries ℂ

/-- Extend scalars on a Laurent series by casting each coefficient. Used in `lem:coeff`. -/
private def castLaurent : LaurentSeries ℤ →+* ComplexLaurent where
  toFun A := A.map (Int.castRingHom ℂ)
  map_zero' := HahnSeries.map_zero (Int.castRingHom ℂ).toZeroHom
  map_one' := HahnSeries.map_one (Int.castRingHom ℂ).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (Int.castRingHom ℂ).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (Int.castRingHom ℂ).toNonUnitalRingHom

private theorem castLaurent_coeff (A : LaurentSeries ℤ) (t : ℤ) :
    (castLaurent A).coeff t = (A.coeff t : ℂ) := rfl

private theorem castLaurent_eval (P : Polynomial ℤ) (A : LaurentSeries ℤ) :
    castLaurent (P.eval₂ (algebraMap ℤ (LaurentSeries ℤ)) A) =
      (P.map (Int.castRingHom ℂ)).eval₂ (algebraMap ℂ ComplexLaurent) (castLaurent A) := by
  rw [hom_eval₂, eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem complexLaurent_algebraMap (a : ℂ) :
    algebraMap ℂ ComplexLaurent a = HahnSeries.single 0 a := by
  change ((PowerSeries.C a : PowerSeries ℂ) : ComplexLaurent) = _
  rw [PowerSeries.coe_C, HahnSeries.C_apply]

/-- Formal substitution `q ↦ c q` scales the coefficient at each signed exponent.
Used in `lem:coeff`. -/
private def scaleLaurentSeries (c : ℂ) (A : ComplexLaurent) : ComplexLaurent where
  coeff t := c ^ t * A.coeff t
  isPWO_support' := A.isPWO_support'.mono (fun t ht h ↦ ht (by simp [h]))

private theorem scaleLaurentSeries_support {c : ℂ} (hc : c ≠ 0) (A : ComplexLaurent) :
    (scaleLaurentSeries c A).support = A.support := by
  ext t
  simp only [HahnSeries.mem_support]
  change c ^ t * A.coeff t ≠ 0 ↔ A.coeff t ≠ 0
  exact ⟨fun h ha ↦ h (by rw [ha, mul_zero]), mul_ne_zero (zpow_ne_zero t hc)⟩

/-- The change of variable `q ↦ c q` for nonzero `c` is multiplicative. Used in `lem:coeff`. -/
private def scaleLaurent (c : ℂ) (hc : c ≠ 0) : ComplexLaurent →+* ComplexLaurent where
  toFun := scaleLaurentSeries c
  map_zero' := by
    apply HahnSeries.ext
    funext t
    simp only [scaleLaurentSeries, HahnSeries.coeff_zero, mul_zero]
  map_one' := by
    apply HahnSeries.ext
    funext t
    by_cases h : t = 0 <;> simp [scaleLaurentSeries, HahnSeries.coeff_one, h]
  map_add' A B := by
    apply HahnSeries.ext
    funext t
    simp only [scaleLaurentSeries, HahnSeries.coeff_add, mul_add]
  map_mul' A B := by
    apply HahnSeries.ext
    funext t
    change c ^ t * (A * B).coeff t =
      (scaleLaurentSeries c A * scaleLaurentSeries c B).coeff t
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul (x := scaleLaurentSeries c A), Finset.mul_sum]
    apply Finset.sum_congr
    · ext p
      simp only [Finset.mem_antidiagonal, scaleLaurentSeries_support hc]
    · intro p hp
      have h := (Finset.mem_antidiagonal.mp hp).2.2
      change c ^ t * (A.coeff p.1 * B.coeff p.2) =
        (c ^ p.1 * A.coeff p.1) * (c ^ p.2 * B.coeff p.2)
      rw [← h, zpow_add₀ hc]
      ac_rfl

private theorem scaleLaurent_coeff (c : ℂ) (hc : c ≠ 0) (A : ComplexLaurent) (t : ℤ) :
    (scaleLaurent c hc A).coeff t = c ^ t * A.coeff t := rfl

private theorem scaleLaurent_comp_algebraMap (c : ℂ) (hc : c ≠ 0) :
    (scaleLaurent c hc).comp (algebraMap ℂ ComplexLaurent) = algebraMap ℂ ComplexLaurent := by
  ext a : 1
  change scaleLaurent c hc (algebraMap ℂ ComplexLaurent a) = _
  rw [complexLaurent_algebraMap]
  apply HahnSeries.ext
  funext t
  rw [scaleLaurent_coeff, HahnSeries.coeff_single]
  by_cases ht : t = 0 <;> simp [ht]

private abbrev thirdRoot : ℂ := qParam 1 (1 / 3)

private theorem thirdRoot_ne_zero : thirdRoot ≠ 0 := qParam_ne_zero _

private theorem thirdRoot_zpow (t : ℤ) : thirdRoot ^ t = qParam 1 ((t : ℂ) / 3) := by
  simp only [thirdRoot, qParam, Complex.ofReal_one, div_one, ← Complex.exp_int_mul]
  congr 1
  ring

private theorem thirdRoot_zpow_of_modEq {t : ℤ} (ht : t ≡ -1 [ZMOD 3]) :
    thirdRoot ^ t = thirdRoot⁻¹ := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ht.symm
  have hcub : thirdRoot ^ (3 : ℤ) = 1 := by
    rw [thirdRoot_zpow, show ((3 : ℤ) : ℂ) / 3 = 1 by norm_num]
    simpa only [qParam, Complex.ofReal_one, div_one, mul_one] using Complex.exp_two_pi_mul_I
  rw [show t = -1 + 3 * k by omega, zpow_add₀ thirdRoot_ne_zero, zpow_mul, hcub,
    one_zpow, mul_one, zpow_neg_one]

/-- A normalized integral Faber evaluation at level nine is Fricke invariant and has the
translation multiplier prescribed by its pole order (`lem:coeff`). -/
@[blueprint "lem_level_nine_faber_symmetries"]
theorem levelNineFaberSymmetries (m : ℕ) (hm : 0 < m) :
    let F := integralFaberPolynomial levelNineSeries m
    let f := fun z ↦ F.eval₂ (Int.castRingHom ℂ) (Inputs.hNine z)
    Inputs.frickePullback 9 f = f ∧
      ∀ z : ℍ, f (UpperHalfPlane.ofComplex ((z : ℂ) + 1 / 3)) =
        Function.Periodic.qParam 1 (-(m : ℂ) / 3) * f z := by
  dsimp only
  let P := integralFaberPolynomial levelNineSeries m
  refine ⟨?_, ?_⟩
  · funext z
    exact congrArg (P.eval₂ (Int.castRingHom ℂ)) (congrFun levelNineSymmetries.1 z)
  · obtain ⟨_, _, hpole, hsupp⟩ := levelNineFourier
    have hbelow (t : ℤ) (ht : t < -1) : levelNineSeries.coeff t = 0 := by
      by_contra hne
      have hge := (hsupp t (by omega) hne).1
      omega
    let A := castLaurent levelNineSeries
    let F := P.map (Int.castRingHom ℂ)
    have hApole : A.coeff (-1) = 1 := by simp only [A, castLaurent_coeff, hpole, Int.cast_one]
    have hAbelow (t : ℤ) (ht : t < -1) : A.coeff t = 0 := by
      simp only [A, castLaurent_coeff, hbelow t ht, Int.cast_zero]
    have hF (t : ℤ) (ht : t ≤ 0) : (F.eval₂ (algebraMap ℂ ComplexLaurent) A).coeff t =
        if t = -(m : ℤ) then 1 else 0 := by
      change ((P.map (Int.castRingHom ℂ)).eval₂ (algebraMap ℂ ComplexLaurent)
        (castLaurent levelNineSeries)).coeff t = _
      rw [← castLaurent_eval, castLaurent_coeff,
        (monicLaurentFaber levelNineSeries hpole hbelow m).2.1 t ht]
      split_ifs <;> simp
    have hA_scale : scaleLaurent thirdRoot thirdRoot_ne_zero A =
        algebraMap ℂ ComplexLaurent thirdRoot⁻¹ * A := by
      apply HahnSeries.ext
      funext t
      rw [scaleLaurent_coeff, complexLaurent_algebraMap, HahnSeries.coeff_single_zero_mul]
      by_cases h : levelNineSeries.coeff t = 0
      · simp only [A, castLaurent_coeff, h, Int.cast_zero, mul_zero]
      · have ht : t ≡ -1 [ZMOD 3] := by
          by_cases ht : t = -1
          · rw [ht]
          · exact (hsupp t ht h).2
        rw [thirdRoot_zpow_of_modEq ht]
    let J := C (thirdRoot ^ m) * F.comp (C thirdRoot⁻¹ * X)
    have hJ_eval : J.eval₂ (algebraMap ℂ ComplexLaurent) A =
        algebraMap ℂ ComplexLaurent (thirdRoot ^ m) *
          scaleLaurent thirdRoot thirdRoot_ne_zero (F.eval₂ (algebraMap ℂ ComplexLaurent) A) := by
      simp only [J, eval₂_mul, eval₂_C, eval₂_comp', eval₂_X]
      rw [hom_eval₂, scaleLaurent_comp_algebraMap, hA_scale]
    have hJ (t : ℤ) (ht : t ≤ 0) : (J.eval₂ (algebraMap ℂ ComplexLaurent) A).coeff t =
        if t = -(m : ℤ) then 1 else 0 := by
      rw [hJ_eval, complexLaurent_algebraMap, HahnSeries.coeff_single_zero_mul,
        scaleLaurent_coeff, hF t ht]
      split_ifs with he
      · rw [he, zpow_neg_coe_of_pos thirdRoot hm, mul_one,
          mul_inv_cancel₀ (pow_ne_zero m thirdRoot_ne_zero)]
      · rw [mul_zero, mul_zero]
    have huniq := (monicLaurentFaber A hApole hAbelow m).2.2
    have hJF : J = F := (huniq J hJ).trans (huniq F hF).symm
    intro z
    have heval : thirdRoot ^ m * F.eval (thirdRoot⁻¹ * Inputs.hNine z) =
        F.eval (Inputs.hNine z) := by
      simpa only [J, eval_mul, eval_C, eval_comp, eval_X] using
        congrArg (fun Q : Polynomial ℂ ↦ Q.eval (Inputs.hNine z)) hJF
    have hneg (n : ℕ) : (thirdRoot ^ n)⁻¹ = qParam 1 (-(n : ℂ) / 3) := by
      simpa only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast] using
        thirdRoot_zpow (-(n : ℤ))
    have hphase : thirdRoot⁻¹ = qParam 1 (-1 / 3) := by
      simpa only [pow_one, Nat.cast_one] using hneg 1
    change P.eval₂ (Int.castRingHom ℂ) (Inputs.hNine (UpperHalfPlane.ofComplex ((z : ℂ) + 1 / 3))) =
      qParam 1 (-(m : ℂ) / 3) * P.eval₂ (Int.castRingHom ℂ) (Inputs.hNine z)
    rw [levelNineSymmetries.2 z, ← hphase, eval₂_eq_eval_map, eval₂_eq_eval_map, ← hneg]
    change F.eval (thirdRoot⁻¹ * Inputs.hNine z) = (thirdRoot ^ m)⁻¹ * F.eval (Inputs.hNine z)
    rw [← heval, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m thirdRoot_ne_zero), one_mul]

end

end PartitionParityEtaPowers.Shifts
