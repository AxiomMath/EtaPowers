/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Order.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Residue selection in an analytic Laurent expansion -/

public section

open scoped BigOperators Topology UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

/-- A finite weighted translation average selects precisely the signed indices in one
residue class of an absolutely convergent Laurent expansion (`lem:coeff`, `lem:rank`). -/
@[blueprint "lem_laurent_translation_filter"]
theorem laurentTranslationFilter (g : ℍ → ℂ) (a : ℤ → ℂ) (ρ : ℝ)
    (_hρ : 0 < ρ) (_hρ₁ : ρ ≤ 1) (_ha : ∃ L : ℤ, ∀ t < L, a t = 0)
    (hg : ∀ z : ℍ, ‖Function.Periodic.qParam 1 (z : ℂ)‖ < ρ →
      let term := fun t : ℤ ↦ a t * Function.Periodic.qParam 1 (z : ℂ) ^ t
      Summable (fun t ↦ ‖term t‖) ∧ HasSum term (g z))
    (h : ℤ) (b : ℕ) (hb : 0 < b) (z : ℍ) (hz : ‖Function.Periodic.qParam 1 (z : ℂ)‖ < ρ) :
    (1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
      Function.Periodic.qParam 1 (-(h : ℂ) * (j : ℂ) / (b : ℂ)) *
        g (UpperHalfPlane.ofComplex ((z : ℂ) + (j : ℂ) / (b : ℂ))) =
      ∑' t : ℤ, if t ≡ h [ZMOD (b : ℤ)] then
        a t * Function.Periodic.qParam 1 (z : ℂ) ^ t else 0 := by
  let q := Function.Periodic.qParam 1
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hq (u : ℂ) : q u = Complex.exp (c * u) := by
    simp [q, c, Function.Periodic.qParam]
  let δ (j : ℕ) : ℂ := (j : ℂ) / (b : ℂ)
  let w (j : ℕ) := UpperHalfPlane.ofComplex ((z : ℂ) + δ j)
  have him (j : ℕ) : ((z : ℂ) + δ j).im = (z : ℂ).im := by
    simp [δ, Complex.add_im, Complex.div_natCast_im]
  have hw (j : ℕ) : (w j : ℂ) = (z : ℂ) + δ j := by
    have hp : 0 < ((z : ℂ) + δ j).im := (him j).symm ▸ z.coe_im_pos
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hp)
  let p (j : ℕ) := q (-(h : ℂ) * (j : ℂ) / (b : ℂ))
  let term (t : ℤ) := a t * q (z : ℂ) ^ t
  -- The unconditional `HasSum` combines the translated expansions without a support bound.
  have hsum : HasSum (fun t : ℤ ↦ ∑ j ∈ Finset.range b, p j * (a t * q (w j : ℂ) ^ t))
      (∑ j ∈ Finset.range b, p j * g (w j)) := by
    apply hasSum_sum
    intro j _
    have hj : ‖q (w j : ℂ)‖ < ρ := by
      simpa only [q, Function.Periodic.norm_qParam, hw, him] using hz
    exact (hg (w j) hj).2.mul_left (p j)
  refine Eq.symm <| HasSum.tsum_eq <| (hsum.mul_left (1 / (b : ℂ))).congr_fun
    (g := fun t : ℤ ↦ if t ≡ h [ZMOD (b : ℤ)] then term t else 0) ?_
  intro t
  symm
  let ζ := Complex.exp (c / (b : ℂ))
  let x := ζ ^ (t - h)
  have hζ : IsPrimitiveRoot ζ b := Complex.isPrimitiveRoot_exp b hb.ne'
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hx₁ : x = 1 ↔ t ≡ h [ZMOD (b : ℤ)] := by
    change ζ ^ (t - h) = 1 ↔ _
    rw [hζ.zpow_eq_one_iff_dvd, Int.modEq_comm, Int.modEq_iff_dvd]
  have hxb : x ^ b = 1 := by
    have he : (b : ℂ) * ((↑(t - h) : ℂ) * (c / (b : ℂ))) = (↑(t - h) : ℂ) * c := by
      rw [mul_left_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ hbC]
    dsimp only [x, ζ]
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul, he]
    exact Complex.exp_int_mul_two_pi_mul_I (t - h)
  have hshift (j : ℕ) : q (w j : ℂ) ^ t =
      q (z : ℂ) ^ t * Complex.exp ((t : ℂ) * (c * δ j)) := by
    rw [hq, ← Complex.exp_int_mul, hw, hq, ← Complex.exp_int_mul,
      mul_add, mul_add, Complex.exp_add]
  have hterm (j : ℕ) : p j * (a t * q (w j : ℂ) ^ t) = x ^ j * term t := by
    have hphase : p j * Complex.exp ((t : ℂ) * (c * δ j)) = x ^ j := by
      dsimp only [p, x, ζ]
      rw [hq, ← Complex.exp_add, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
      congr 1
      simp only [δ, Int.cast_sub]
      ring
    rw [hshift, ← hphase]
    dsimp only [term]
    ring
  -- The resulting geometric sum is the residue-class projector.
  have havg : (1 / (b : ℂ)) * ∑ j ∈ Finset.range b, x ^ j =
      if t ≡ h [ZMOD (b : ℤ)] then 1 else 0 := by
    by_cases ht : t ≡ h [ZMOD (b : ℤ)]
    · simp [ht, hx₁.mpr ht, hbC]
    · simp [ht, geom_sum_eq (mt hx₁.mp ht) b, hxb]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← mul_assoc, havg]
  split <;> simp

end PartitionParityEtaPowers.Shifts
