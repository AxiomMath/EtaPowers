/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Rows.QuadraticIdeals
import PartitionParityEtaPowers.Rows.QuadraticUnits
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial

/-! # Bounded solutions of the collision equation -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open scoped nonZeroDivisors NumberField

/-- The nonnegative solutions in the prescribed box. Used in `eq:forced`. -/
private def conicSolutions (j J : ℕ) (N : ℤ) (W : ℝ) : Set (ℕ × ℕ) :=
  {p | (p.1 : ℝ) ≤ W ∧ (p.2 : ℝ) ≤ W ∧ (j : ℤ) * p.1 ^ 2 - (J : ℤ) * p.2 ^ 2 = N}

/-- In the split case the nonnegative sum factor determines the pair. Used in `eq:forced`. -/
private theorem card_conic_square {j J d : ℕ} (hj : 0 < j) (hd : 0 < d)
    (hsq : j * J = d ^ 2) {N : ℤ} (hN : N ≠ 0) (W : ℝ) :
    (conicSolutions j J N W).ncard ≤ ((j : ℤ) * N).natAbs.divisors.card := by
  let a (p : ℕ × ℕ) : ℤ := (j : ℤ) * p.1 + (d : ℤ) * p.2
  let b (p : ℕ × ℕ) : ℤ := (j : ℤ) * p.1 - (d : ℤ) * p.2
  let S := conicSolutions j J N W
  have hj' : (j : ℤ) ≠ 0 := by exact_mod_cast hj.ne'
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hprod (p) (hp : p ∈ S) : a p * b p = (j : ℤ) * N := by
    have hsq' : (j : ℤ) * (J : ℤ) = (d : ℤ) ^ 2 := by exact_mod_cast hsq
    have hp' : (j : ℤ) * (p.1 : ℤ) ^ 2 - (J : ℤ) * (p.2 : ℤ) ^ 2 = N := hp.2.2
    calc
      a p * b p = (j : ℤ) ^ 2 * (p.1 : ℤ) ^ 2 - (d : ℤ) ^ 2 * (p.2 : ℤ) ^ 2 := by
        dsimp [a, b]
        ring
      _ = (j : ℤ) * N := by rw [← hsq']; linear_combination (j : ℤ) * hp'
  let T := ((j : ℤ) * N).natAbs.divisors
  rw [← Set.ncard_coe_finset T]
  apply Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => (a p).natAbs) _ _ T.finite_toSet
  · intro p hp
    exact Nat.mem_divisors.mpr
      ⟨Int.natAbs_dvd_natAbs.mpr ⟨b p, (hprod p hp).symm⟩,
        Int.natAbs_ne_zero.mpr (mul_ne_zero hj' hN)⟩
  · intro p hp q hq heq
    have ha_nonneg (t : ℕ × ℕ) : 0 ≤ a t := by dsimp [a]; positivity
    have ha : a p = a q := by
      have heq' := congrArg (fun n : ℕ => (n : ℤ)) heq
      simpa only [Int.natAbs_of_nonneg (ha_nonneg _)] using heq'
    have ha_ne : a p ≠ 0 := left_ne_zero_of_mul (hprod p hp ▸ mul_ne_zero hj' hN)
    have hb : b p = b q := mul_left_cancel₀ ha_ne (by rw [hprod p hp, ha, hprod q hq])
    dsimp [a] at ha
    dsimp [b] at hb
    have hu : (j : ℤ) * p.1 = (j : ℤ) * q.1 := by linarith only [ha, hb]
    have hv : (d : ℤ) * p.2 = (d : ℤ) * q.2 := by linarith only [ha, hb]
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ hj' hu)
      (by exact_mod_cast mul_left_cancel₀ hd' hv)

/-- Sum the bounds for generators over the finite set of ideals of the required norm.
Used in `eq:forced`. -/
private theorem card_norm_box_le (E : Type) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = 2) (σ₁ σ₂ : E →+* ℝ) (hne : σ₁ ≠ σ₂) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ W ≥ (2 : ℝ),
      let S := {z : 𝓞 E | (Ideal.span {z}).absNorm = n ∧
        |σ₁ (z : E)| ≤ W ∧ |σ₂ (z : E)| ≤ W}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * n.divisors.card * (1 + Real.log W) := by
  classical
  obtain ⟨C, hC, hgen⟩ := generators_in_real_box_le E hE σ₁ σ₂ hne
  refine ⟨C, hC, ?_⟩
  intro n hn W hW S
  let T := (TauCeti.normFiber E n).image (fun I : (Ideal (𝓞 E))⁰ => I.val)
  have hTmem (I : Ideal (𝓞 E)) : I ∈ T ↔ I.absNorm = n := by
    constructor
    · intro hI
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hI
      exact (TauCeti.mem_normFiber E).mp hJ
    · intro hI
      have hI' := Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (show I.absNorm ≠ 0 by
        rw [hI]; exact hn.ne')
      exact Finset.mem_image.mpr ⟨⟨I, hI'⟩, (TauCeti.mem_normFiber E).mpr hI, rfl⟩
  let G (I : Ideal (𝓞 E)) := {z : 𝓞 E | Ideal.span {z} = I ∧
    |σ₁ (z : E)| ≤ W ∧ |σ₂ (z : E)| ≤ W}
  have hG (I : Ideal (𝓞 E)) (hI : I ∈ T) :
      (G I).Finite ∧ ((G I).ncard : ℝ) ≤ C * (1 + Real.log W) := by
    have hnorm : I.absNorm = n := (hTmem I).mp hI
    have hIne : I ≠ ⊥ := by
      rintro rfl
      exact hn.ne' (hnorm.symm.trans Ideal.absNorm_bot)
    exact hgen I hIne W hW
  have hTcard : T.card ≤ n.divisors.card := calc
    T.card ≤ (TauCeti.normFiber E n).card := Finset.card_image_le
    _ = TauCeti.dedekindZetaCoeff E n := TauCeti.card_normFiber_eq_dedekindZetaCoeff E hn.ne'
    _ ≤ _ := dedekindZetaCoeff_le_card_divisors E hE n hn
  let U := ⋃ I ∈ T, G I
  have hU : U.Finite := T.finite_toSet.biUnion fun I hI => (hG I hI).1
  have hSU : S ⊆ U := by
    intro z hz
    exact Set.mem_iUnion₂.mpr ⟨Ideal.span {z}, (hTmem _).mpr hz.1, rfl, hz.2⟩
  refine ⟨hU.subset hSU, ?_⟩
  calc
    (S.ncard : ℝ) ≤ U.ncard := by exact_mod_cast Set.ncard_le_ncard hSU hU
    _ ≤ ((∑ I ∈ T, (G I).ncard : ℕ) : ℝ) := by
      exact_mod_cast T.set_ncard_biUnion_le G
    _ ≤ (T.card : ℝ) * (C * (1 + Real.log W)) := by
      rw [Nat.cast_sum]
      simpa only [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul T (fun I => ((G I).ncard : ℝ)) _ (fun I hI => (hG I hI).2)
    _ ≤ (n.divisors.card : ℝ) * (C * (1 + Real.log W)) := by
      have hlog := Real.log_nonneg (show 1 ≤ W by linarith)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) (by positivity)
    _ = _ := by ring

/-- In the nonsplit case the two coordinates of the quadratic integer recover the pair.
Used in `eq:forced`. -/
private theorem card_conic_nonsquare (j J : ℕ) (hj : 0 < j) (hJ : 0 < J)
    (hns : ¬ IsSquare (j * J)) :
    ∃ C > (0 : ℝ), ∀ N : ℤ, N ≠ 0 → ∀ W ≥ (2 : ℝ),
      ((conicSolutions j J N W).ncard : ℝ) ≤
        C * ((j : ℤ) * N).natAbs.divisors.card * (1 + Real.log W) := by
  let D : ℕ := j * J
  let _ : Fact (¬ IsSquare (D : ℚ)) := ⟨fun h => hns (Rat.isSquare_natCast_iff.mp h)⟩
  let E := QuadraticAlgebra ℚ (D : ℚ) 0
  let _ : Field E := inferInstanceAs (Field (QuadraticAlgebra ℚ (D : ℚ) 0))
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  have hE : Module.finrank ℚ E = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let s := Real.sqrt (D : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by dsimp [D]; positivity)
  have hss : s * s = (D : ℝ) := by simpa only [s, pow_two] using Real.sq_sqrt (Nat.cast_nonneg D)
  let ev (r : ℝ) (hr : r * r = (D : ℝ)) : E →+* ℝ :=
    (QuadraticAlgebra.lift (a := (D : ℚ)) (b := 0)
      ⟨r, by simpa [Rat.smul_def] using hr⟩).toRingHom
  have hev (r : ℝ) (hr : r * r = (D : ℝ)) (z : E) :
      ev r hr z = (z.re : ℝ) + (z.im : ℝ) * r := by
    calc
      ev r hr z = z.re • (1 : ℝ) + z.im • r :=
        QuadraticAlgebra.lift_apply_apply ⟨r, by simpa [Rat.smul_def] using hr⟩ z
      _ = _ := by simp [Rat.smul_def]
  have hss_neg : (-s) * (-s) = (D : ℝ) := by simpa only [neg_mul_neg] using hss
  let σ₁ := ev s hss
  let σ₂ := ev (-s) hss_neg
  have hne : σ₁ ≠ σ₂ := by
    intro heq
    have hω : s = -s := by
      simpa [σ₁, σ₂, hev] using DFunLike.congr_fun heq (QuadraticAlgebra.omega : E)
    linarith only [hω, hs]
  have hωint : IsIntegral ℤ (QuadraticAlgebra.omega : E) :=
    QuadraticAlgebra.isIntegral_omega ⟨(D : ℤ), by simp⟩ ⟨0, by simp⟩
  let elem (p : ℕ × ℕ) : E := ⟨(j : ℚ) * p.1, p.2⟩
  let z (p : ℕ × ℕ) : 𝓞 E := ⟨elem p, by
    dsimp [elem]
    rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, map_mul, map_natCast, map_natCast,
      map_natCast]
    exact ((isIntegral_natCast (R := ℤ) j).mul (isIntegral_natCast p.1)).add
      ((isIntegral_natCast p.2).mul hωint)⟩
  have hz_inj : Function.Injective z := by
    intro p q heq
    have hcoords := congrArg (fun a : 𝓞 E => (a : E)) heq
    have hu : (j : ℚ) * p.1 = (j : ℚ) * q.1 := congrArg QuadraticAlgebra.re hcoords
    have hv : (p.2 : ℚ) = (q.2 : ℚ) := congrArg QuadraticAlgebra.im hcoords
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ hj' hu) (by exact_mod_cast hv)
  obtain ⟨C, hC, hbox⟩ := card_norm_box_le E hE σ₁ σ₂ hne
  let K := (j : ℝ) + s
  have hK : 1 ≤ K := by
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    dsimp [K]
    linarith only [hj', hs]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨C * (1 + Real.log K), by positivity, ?_⟩
  intro N hN W hW
  let S := conicSolutions j J N W
  let n := ((j : ℤ) * N).natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (mul_ne_zero (by exact_mod_cast hj.ne') hN)
  have hW₁ : 1 ≤ W := by linarith
  have hKW : 2 ≤ K * W := calc
    2 ≤ W := hW
    _ = 1 * W := (one_mul W).symm
    _ ≤ K * W := mul_le_mul_of_nonneg_right hK (by positivity)
  have hnorm (p) (hp : p ∈ S) : (Ideal.span {z p}).absNorm = n := by
    rw [Ideal.absNorm_span_singleton]
    congr 1
    apply (Int.cast_injective (α := ℚ))
    rw [Algebra.coe_norm_int, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
    have hp' : (j : ℚ) * (p.1 : ℚ) ^ 2 - (J : ℚ) * (p.2 : ℚ) ^ 2 = (N : ℚ) := by
      exact_mod_cast hp.2.2
    change (j : ℚ) * p.1 * ((j : ℚ) * p.1) + 0 * ((j : ℚ) * p.1) * p.2 -
      (D : ℚ) * p.2 * p.2 = (((j : ℤ) * N : ℤ) : ℚ)
    dsimp [D]
    push_cast
    linear_combination (j : ℚ) * hp'
  have hbounded (p) (hp : p ∈ S) (r : ℝ) (hr : r * r = (D : ℝ)) (hr' : |r| ≤ s) :
      |ev r hr (z p : E)| ≤ K * W := by
    rw [hev r hr]
    change |(((j : ℚ) * p.1 : ℚ) : ℝ) + ((p.2 : ℚ) : ℝ) * r| ≤ _
    push_cast
    calc
      _ ≤ |(j : ℝ) * p.1| + |(p.2 : ℝ) * r| := abs_add_le _ _
      _ = (j : ℝ) * p.1 + (p.2 : ℝ) * |r| := by
        rw [abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * p.1), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg p.2)]
      _ ≤ (j : ℝ) * W + W * s := add_le_add
        (mul_le_mul_of_nonneg_left hp.1 (by positivity))
        (mul_le_mul hp.2.1 hr' (abs_nonneg _) (by positivity))
      _ = _ := by dsimp [K]; ring
  let T := {a : 𝓞 E | (Ideal.span {a}).absNorm = n ∧
    |σ₁ (a : E)| ≤ K * W ∧ |σ₂ (a : E)| ≤ K * W}
  obtain ⟨hTfin, hTcard⟩ := hbox n hn (K * W) hKW
  have hcard : S.ncard ≤ T.ncard := by
    apply Set.ncard_le_ncard_of_injOn z _ hz_inj.injOn hTfin
    intro p hp
    exact ⟨hnorm p hp, hbounded p hp s hss (by simp [abs_of_pos hs]),
      hbounded p hp (-s) hss_neg (by simp [abs_of_pos hs])⟩
  calc
    (S.ncard : ℝ) ≤ T.ncard := by exact_mod_cast hcard
    _ ≤ C * (n.divisors.card : ℝ) * (1 + Real.log (K * W)) := hTcard
    _ ≤ C * (n.divisors.card : ℝ) * ((1 + Real.log K) * (1 + Real.log W)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.log_mul (zero_lt_one.trans_le hK).ne' (zero_lt_one.trans_le hW₁).ne']
      nlinarith only [mul_nonneg hlogK (Real.log_nonneg hW₁)]
    _ = _ := by ring

/-- Fixed positive shifts give a divisor-times-logarithm bound on competing roots
in `prop:alternative`. -/
@[blueprint "lem_rows_conic"]
theorem card_conic_le (j J : ℕ) (hj : 0 < j) (hJ : 0 < J) :
    ∃ C > (0 : ℝ), ∀ N : ℤ, N ≠ 0 → ∀ W ≥ (2 : ℝ),
      (({uv : ℕ × ℕ | (uv.1 : ℝ) ≤ W ∧ (uv.2 : ℝ) ≤ W ∧
        (j : ℤ) * uv.1 ^ 2 - (J : ℤ) * uv.2 ^ 2 = N}.ncard : ℕ) : ℝ) ≤
        C * ((j : ℤ) * N).natAbs.divisors.card * (1 + Real.log W) := by
  by_cases hs : IsSquare (j * J)
  · obtain ⟨d, hd⟩ := hs
    have hdpos : 0 < d := by
      by_contra! h
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero h
      simp [hd0, hj.ne', hJ.ne'] at hd
    refine ⟨1, one_pos, ?_⟩
    intro N hN W hW
    have hcard := card_conic_square hj hdpos (by simpa only [pow_two] using hd) hN W
    have hlog : 0 ≤ Real.log W := Real.log_nonneg (by linarith)
    calc
      ((conicSolutions j J N W).ncard : ℝ) ≤ ((j : ℤ) * N).natAbs.divisors.card := by
        exact_mod_cast hcard
      _ ≤ _ := by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  · exact card_conic_nonsquare j J hj hJ hs

end PartitionParityEtaPowers.Rows
