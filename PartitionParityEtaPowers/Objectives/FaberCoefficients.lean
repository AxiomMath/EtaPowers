/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PartitionParityEtaPowers.Shifts.Modular.IntegralFaberPolynomial
import PartitionParityEtaPowers.Shifts.Modular.IntegralLaurentExpansion
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFaber
import PartitionParityEtaPowers.Shifts.Modular.LevelNineHeckeFaber
import PartitionParityEtaPowers.Shifts.Modular.LevelNineHeckeFourier
import PartitionParityEtaPowers.Shifts.Modular.LevelNineReduction
import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries

/-!
# Faber Coefficients

The statement of manuscript result `lem:coeff`.
-/

public section

open scoped BigOperators UpperHalfPlane

namespace PartitionParityEtaPowers

open Function.Periodic Shifts

-- Clearing the pole gives a Taylor series at zero, with constant term one.
private theorem integralLaurent_shiftedTaylor {f : ℍ → ℂ} {A : LaurentSeries ℤ} (m : ℕ)
    (hA : HasIntegralLaurentExpansion f A)
    (hpolar : ∀ t : ℤ, t ≤ 0 → A.coeff t = if t = -(m : ℤ) then 1 else 0) :
    HasFPowerSeriesAt
      (fun q : ℂ ↦ if q = 0 then 1 else f (UpperHalfPlane.ofComplex (invQParam 1 q)) * q ^ m)
      (.ofScalars ℂ fun n ↦ (A.coeff ((n : ℤ) - m) : ℂ)) (0 : ℂ) := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (zero_lt_one : (0 : ℝ) < 1)] with q hq
  have hq₁ : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
  simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul]
  by_cases hq₀ : q = 0
  · subst q
    rw [ite_eq_left rfl]
    refine (hasSum_pi_single (0 : ℕ) (1 : ℂ)).congr_fun ?_
    intro n
    cases n with
    | zero => simp [hpolar (-(m : ℤ)) (by omega)]
    | succ n => simp
  · let z : ℍ := ⟨invQParam 1 q, im_invQParam_pos_of_norm_lt_one zero_lt_one hq₁ hq₀⟩
    have hz : qParam 1 (z : ℂ) = q := qParam_right_inv one_ne_zero hq₀
    have hzz : UpperHalfPlane.ofComplex (invQParam 1 q) = z :=
      UpperHalfPlane.ofComplex_apply_of_im_pos z.2
    have hs := (hA z).2
    change HasSum (fun t : ℤ ↦ (A.coeff t : ℂ) * qParam 1 (z : ℂ) ^ t) (f z) at hs
    rw [hz] at hs
    have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ) - m) := by
      intro i j hij
      dsimp at hij
      omega
    have hsum := (hinj.hasSum_iff (f := fun t : ℤ ↦ (A.coeff t : ℂ) * q ^ t) (by
      intro t ht
      have hlt : t < -(m : ℤ) := by
        by_contra! hle
        refine ht ⟨(t + (m : ℤ)).toNat, ?_⟩
        change ((t + (m : ℤ)).toNat : ℤ) - m = t
        omega
      rw [hpolar t (by omega), ite_eq_right hlt.ne, Int.cast_zero, zero_mul])).mpr hs
    rw [ite_eq_right hq₀, hzz]
    refine (hsum.mul_right (q ^ m)).congr_fun fun n ↦ ?_
    change q ^ n * (A.coeff ((n : ℤ) - m) : ℂ) =
      (A.coeff ((n : ℤ) - m) : ℂ) * q ^ ((n : ℤ) - m) * q ^ m
    rw [mul_assoc, ← zpow_natCast q m, ← zpow_add₀ hq₀, sub_add_cancel, zpow_natCast]
    exact mul_comm _ _

/-- The Faber divisor formula for positive indices prime to six, at every signed
coefficient index (`lem:coeff`). -/
@[blueprint "lem_coeff"]
theorem faberCoeff_eq_sum_partCoeff
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (m : ℕ) (hm : 0 < m) (hm6 : m.Coprime 6) (t : ℤ) :
    faberCoeff m t = ∑ e ∈ shiftCommonDivisors m t,
      partCoeff (shiftDivisorArgument m t e) := by
  have hm3 : ¬3 ∣ m := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp
    (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) hm6).symm
  obtain ⟨_, A, hA, hAp, hAcoeff, _⟩ := levelNineHeckeFourier m hm
  obtain ⟨_, hB, hBp, _, hBred⟩ := levelNineFaber_expansion m hm
  let B := (integralFaberPolynomial levelNineSeries m).eval₂
    (Int.castRingHom (LaurentSeries ℤ)) levelNineSeries
  have hf : Inputs.weightZeroHeckeSum m Inputs.hNine = fun z ↦
      (integralFaberPolynomial levelNineSeries m).eval₂ (Int.castRingHom ℂ) (Inputs.hNine z) :=
    funext (levelNineHecke_eq_faber hLevelNineModularity hUnramifiedWeightZeroHecke m hm hm3)
  have hB' : HasIntegralLaurentExpansion (Inputs.weightZeroHeckeSum m Inputs.hNine) B := hf ▸ hB
  have hTaylor := (integralLaurent_shiftedTaylor m hB' hBp).eq_formalMultilinearSeries
    (integralLaurent_shiftedTaylor m hA hAp)
  have hBA : B.coeff t = A.coeff t := by
    by_cases ht : t < -(m : ℤ)
    · rw [hBp t (by omega), hAp t (by omega)]
    · let n := (t + (m : ℤ)).toNat
      have hn : (n : ℤ) - m = t := by dsimp [n]; omega
      have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) hTaylor
      exact Int.cast_injective (by simpa only [FormalMultilinearSeries.coeff_ofScalars, hn] using h)
  have hmOdd : Odd m := (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) hm6).odd_of_right
  rw [← hBred t, hBA, hAcoeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hem : e ∣ m := Nat.dvd_trans (Nat.dvd_of_mem_divisors he) (Nat.gcd_dvd_left _ _)
  have hOdd : Odd (m / e) := hmOdd.of_dvd_nat ⟨e, (Nat.div_mul_cancel hem).symm⟩
  simp only [Int.cast_mul, Int.cast_natCast, hOdd.natCast_zmod_two, one_mul, levelNineReduction.2]

end PartitionParityEtaPowers
