/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Shifts.Modular.IntegralFaberPolynomial
public import PartitionParityEtaPowers.Shifts.Modular.IntegralLaurentExpansion
public import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.MulAntidiagonal
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Shifts.Faber.Normalization
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFourier
import PartitionParityEtaPowers.Shifts.Modular.LevelNineReduction
import PartitionParityEtaPowers.Shifts.Modular.MonicLaurentFaber

/-! # Integral Faber evaluations and their reduction -/

public section

open scoped BigOperators Manifold UpperHalfPlane
open Function.Periodic (qParam qParam_ne_zero)

namespace PartitionParityEtaPowers.Shifts

/-- Recover the two input exponents from `(total exponent, first exponent)`.
Used in `lem:coeff`. -/
private def laurentReindex : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- The analytic Cauchy product agrees with multiplication of the integral Laurent series.
Used in `lem:coeff`. -/
private theorem integralExpansion_mul {f g : ℍ → ℂ} {A B : LaurentSeries ℤ}
    (hA : HasIntegralLaurentExpansion f A) (hB : HasIntegralLaurentExpansion g B) :
    HasIntegralLaurentExpansion (fun z ↦ f z * g z) (A * B) := by
  intro z
  let q := qParam 1 (z : ℂ)
  have hq : q ≠ 0 := qParam_ne_zero _
  let F (p : ℤ × ℤ) : ℂ := (A.coeff p.1 : ℂ) * q ^ p.1 * ((B.coeff p.2 : ℂ) * q ^ p.2)
  have hF : Summable F := summable_mul_of_summable_norm (hA z).1 (hB z).1
  have hprod : HasSum F (f z * g z) := by
    rw [(hA z).2.mul_eq (hB z).2 hF.hasSum]
    exact hF.hasSum
  have hrow (t : ℤ) : HasSum (fun r : ℤ ↦ F (r, t - r)) ((↑((A * B).coeff t) : ℂ) * q ^ t) := by
    let s := Finset.antidiagonal A.isPWO_support B.isPWO_support t
    have hterm (p : ℤ × ℤ) (hp : p ∈ s) :
        F (p.1, t - p.1) = (↑(A.coeff p.1 * B.coeff p.2) : ℂ) * q ^ t := by
      have heq := (Finset.mem_antidiagonal.mp hp).2.2
      rw [show t - p.1 = p.2 by omega, Int.cast_mul, ← heq, zpow_add₀ hq]
      dsimp only [F]
      ring
    have hinj : Set.InjOn Prod.fst (s : Set (ℤ × ℤ)) := by
      intro p hp r hr hpr
      have hpt := (Finset.mem_antidiagonal.mp hp).2.2
      have hrt := (Finset.mem_antidiagonal.mp hr).2.2
      exact Prod.ext hpr (by omega)
    rw [HahnSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    change HasSum _ (∑ p ∈ s, (↑(A.coeff p.1 * B.coeff p.2) : ℂ) * q ^ t)
    rw [← Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun r : ℤ ↦ F (r, t - r)) hinj]
    apply hasSum_sum_of_ne_finset_zero
    intro r hr
    by_cases ha : A.coeff r = 0
    · simp [F, ha]
    by_cases hb : B.coeff (t - r) = 0
    · simp [F, hb]
    exact (hr (Finset.mem_image.mpr ⟨(r, t - r),
      Finset.mem_antidiagonal.mpr ⟨ha, hb, by omega⟩, rfl⟩)).elim
  have h := (laurentReindex.hasSum_iff.mpr hprod).prod_fiberwise hrow
  exact ⟨h.summable.norm, h⟩

private theorem integralExpansion_one :
    HasIntegralLaurentExpansion (fun _ : ℍ ↦ (1 : ℂ)) (1 : LaurentSeries ℤ) := by
  intro z
  have h : HasSum (fun t : ℤ ↦ ((1 : LaurentSeries ℤ).coeff t : ℂ) * qParam 1 (z : ℂ) ^ t)
      (1 : ℂ) := by
    refine (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).congr_fun fun t ↦ ?_
    by_cases ht : t = 0 <;> simp [HahnSeries.coeff_one, ht]
  exact ⟨h.summable.norm, h⟩

/-- Absolute convergence is preserved under finite polynomial substitution. Used in `lem:coeff`. -/
private theorem integralExpansion_eval {f : ℍ → ℂ} {A : LaurentSeries ℤ}
    (hA : HasIntegralLaurentExpansion f A) (P : Polynomial ℤ) :
    HasIntegralLaurentExpansion (fun z ↦ P.eval₂ (Int.castRingHom ℂ) (f z))
      (P.eval₂ (Int.castRingHom (LaurentSeries ℤ)) A) := by
  have hpow (n : ℕ) : HasIntegralLaurentExpansion (fun z ↦ f z ^ n) (A ^ n) := by
    induction n with
    | zero => simpa only [pow_zero] using integralExpansion_one
    | succ n ih => simpa only [pow_succ] using integralExpansion_mul ih hA
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    intro z
    have h := (hp z).2.add (hr z).2
    simpa only [Polynomial.eval₂_add, HahnSeries.coeff_add, Int.cast_add, add_mul] using
      And.intro h.summable.norm h
  | monomial n a =>
    intro z
    have h := ((hpow n z).2).mul_left (a : ℂ)
    have hconst : (a : LaurentSeries ℤ) = HahnSeries.C a :=
      (map_intCast (HahnSeries.C : ℤ →+* LaurentSeries ℤ) a).symm
    simpa only [Polynomial.eval₂_monomial, Int.coe_castRingHom, hconst, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul, Int.cast_mul, mul_assoc] using And.intro h.summable.norm h

/-- Coefficientwise reduction, bundled so it commutes with polynomial evaluation.
Used in `lem:coeff`. -/
private def reduceLaurent : LaurentSeries ℤ →+* LaurentSeries (ZMod 2) where
  toFun A := A.map (Int.castRingHom (ZMod 2))
  map_zero' := HahnSeries.map_zero (Int.castRingHom (ZMod 2)).toZeroHom
  map_one' := HahnSeries.map_one (Int.castRingHom (ZMod 2)).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (Int.castRingHom (ZMod 2)).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (Int.castRingHom (ZMod 2)).toNonUnitalRingHom

private theorem reduceLaurent_eval (P : Polynomial ℤ) :
    reduceLaurent (P.eval₂ (Int.castRingHom (LaurentSeries ℤ)) levelNineSeries) =
      (P.map (Int.castRingHom (ZMod 2))).eval₂ (algebraMap (ZMod 2) (LaurentSeries (ZMod 2)))
        ((etaSeries : LaurentSeries (ZMod 2))⁻¹) := by
  have hA : reduceLaurent levelNineSeries = (etaSeries : LaurentSeries (ZMod 2))⁻¹ :=
    levelNineReduction.1
  rw [Polynomial.hom_eval₂, hA, Polynomial.eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

/-- At level nine the normalized Faber evaluation has a single polar term of order `m`
and reduces to the signed Faber coefficients modulo two (`lem:coeff`). -/
@[blueprint "lem_level_nine_faber"]
theorem levelNineFaber_expansion (m : ℕ) (hm : 0 < m) :
    let F := integralFaberPolynomial levelNineSeries m
    let A := F.eval₂ (Int.castRingHom (LaurentSeries ℤ)) levelNineSeries
    let f := fun z ↦ F.eval₂ (Int.castRingHom ℂ) (Inputs.hNine z)
    MDiff f ∧ HasIntegralLaurentExpansion f A ∧
      (∀ t : ℤ, t ≤ 0 → A.coeff t = if t = -(m : ℤ) then 1 else 0) ∧
      F.map (Int.castRingHom (ZMod 2)) = faberPolynomial m ∧
      ∀ t : ℤ, (A.coeff t : ZMod 2) = faberCoeff m t := by
  dsimp only
  let F := integralFaberPolynomial levelNineSeries m
  let A := F.eval₂ (Int.castRingHom (LaurentSeries ℤ)) levelNineSeries
  obtain ⟨hhol, hA, hpole, hsupp⟩ := levelNineFourier
  have hbelow (t : ℤ) (ht : t < -1) : levelNineSeries.coeff t = 0 := by
    by_contra hne
    have ht' := (hsupp t (by omega) hne).1
    omega
  have hnorm : ∀ t : ℤ, t ≤ 0 → A.coeff t = if t = -(m : ℤ) then 1 else 0 := by
    intro t ht
    have h := (monicLaurentFaber levelNineSeries hpole hbelow m).2.1 t ht
    change (F.eval₂ (algebraMap ℤ (LaurentSeries ℤ)) levelNineSeries).coeff t = _ at h
    have hmap : algebraMap ℤ (LaurentSeries ℤ) = Int.castRingHom (LaurentSeries ℤ) :=
      Subsingleton.elim _ _
    rwa [hmap] at h
  have hcast (t : ℤ) : (reduceLaurent A).coeff t = (A.coeff t : ZMod 2) := rfl
  have hreduce : F.map (Int.castRingHom (ZMod 2)) = faberPolynomial m := by
    apply ((faberNormalization m hm).1 _).mp
    intro t ht
    rw [← reduceLaurent_eval, hcast, hnorm t ht]
    split <;> simp
  refine ⟨?_, integralExpansion_eval hA F, hnorm, hreduce, fun t ↦ ?_⟩
  · simp only [Polynomial.eval₂_eq_eval_map]
    exact (F.map (Int.castRingHom ℂ)).differentiable.mdifferentiable.comp hhol
  · rw [← hcast, reduceLaurent_eval, hreduce, faberCoeff]

end PartitionParityEtaPowers.Shifts
