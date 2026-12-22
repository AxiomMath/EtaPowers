/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Data.Int.ModEq
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Shifts.Modular.IntegralLaurentExpansion
public import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PartitionParityEtaPowers.Shifts.Modular.LaurentTranslationFilter
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFourier

/-! # Integral coefficients of the weight-zero Hecke sum -/

public section

open scoped BigOperators Manifold UpperHalfPlane
open Function.Periodic (qParam norm_qParam_lt_one)

namespace PartitionParityEtaPowers.Shifts

/-- The coefficient contributed by the translations indexed by the pair `(a, b)`.
Used in `eq:div`. -/
private noncomputable def nineHeckeTerm (a b : ℕ) (t : ℤ) : ℤ :=
  if (a : ℤ) ∣ t then (b : ℤ) * levelNineSeries.coeff ((b : ℤ) * (t / (a : ℤ))) else 0

private theorem nineHeckeTerm_mul {a : ℕ} (ha : 0 < a) (b : ℕ) (k : ℤ) :
    nineHeckeTerm a b ((a : ℤ) * k) = (b : ℤ) * levelNineSeries.coeff ((b : ℤ) * k) := by
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [nineHeckeTerm, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ ha']

private theorem hecke_im_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (z : ℍ) (r : ℕ) :
    0 < (((a : ℂ) * (z : ℂ) + (r : ℂ)) / (b : ℂ)).im := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  simpa only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, Complex.mul_im,
    Complex.natCast_re, zero_mul, add_zero] using div_pos (mul_pos haR z.coe_im_pos) hbR

private theorem nineHecke_holomorphic (m : ℕ) (hm : 0 < m) (hf : MDiff Inputs.hNine) :
    MDiff (Inputs.weightZeroHeckeSum m Inputs.hNine) := by
  have hfun : Inputs.weightZeroHeckeSum m Inputs.hNine =
      ∑ a ∈ m.divisors, ∑ r ∈ Finset.range (m / a), fun z : ℍ ↦ Inputs.hNine
        (UpperHalfPlane.ofComplex (((a : ℂ) * (z : ℂ) + (r : ℂ)) / (m / a : ℕ))) := by
    ext z
    simp only [Inputs.weightZeroHeckeSum, Finset.sum_apply]
  rw [hfun]
  apply MDifferentiable.sum
  intro a ha
  apply MDifferentiable.sum
  intro r _ z
  have ha' := Nat.pos_of_mem_divisors ha
  have hb : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors ha)) ha'
  have hAffine : DifferentiableAt ℂ (fun u : ℂ ↦ ((a : ℂ) * u + (r : ℂ)) / (m / a : ℕ))
      (z : ℂ) := ((differentiableAt_id.const_mul (a : ℂ)).add_const (r : ℂ)).div_const _
  have hArg := hAffine.comp_mdifferentiableAt (UpperHalfPlane.mdifferentiable_coe z)
  have hLift := (UpperHalfPlane.mdifferentiableAt_ofComplex (hecke_im_pos ha' hb z r)).comp z hArg
  exact (hf _).comp z hLift

/-- After the translation filter at `(a/b)z`, reindex the surviving input exponents `bk`
by the output exponents `ak`. Used in `eq:div`. -/
private theorem nineHecke_pair_hasSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : HasIntegralLaurentExpansion Inputs.hNine levelNineSeries)
    (hbelow : ∀ t : ℤ, t < -1 → levelNineSeries.coeff t = 0) (z : ℍ) :
    HasSum (fun t : ℤ ↦ (nineHeckeTerm a b t : ℂ) * qParam 1 (z : ℂ) ^ t)
      (∑ r ∈ Finset.range b,
        Inputs.hNine (UpperHalfPlane.ofComplex (((a : ℂ) * (z : ℂ) + (r : ℂ)) / (b : ℂ)))) := by
  have hwpos : 0 < (((a : ℂ) * (z : ℂ)) / (b : ℂ)).im := by
    simpa using hecke_im_pos ha hb z 0
  let w : ℍ := ⟨(a : ℂ) * (z : ℂ) / (b : ℂ), hwpos⟩
  have hw : (w : ℂ) = (a : ℂ) * (z : ℂ) / (b : ℂ) := rfl
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hscale (k : ℤ) : qParam 1 (w : ℂ) ^ ((b : ℤ) * k) =
      qParam 1 (z : ℂ) ^ ((a : ℤ) * k) := by
    simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_int_mul, Int.cast_mul,
      Int.cast_natCast, hw]
    congr 1
    field_simp
  let g (t : ℤ) : ℂ :=
    if (b : ℤ) ∣ t then (levelNineSeries.coeff t : ℂ) * qParam 1 (w : ℂ) ^ t else 0
  let S : ℂ := ∑ r ∈ Finset.range b,
    Inputs.hNine (UpperHalfPlane.ofComplex (((a : ℂ) * (z : ℂ) + (r : ℂ)) / (b : ℂ)))
  have hfilter : (1 / (b : ℂ)) * S = ∑' t : ℤ, g t := by
    have hq0 : qParam 1 (0 : ℂ) = 1 := by simp [qParam]
    simpa only [g, S, hw, Int.cast_zero, neg_zero, zero_mul, zero_div, hq0, one_mul,
      Int.modEq_zero_iff_dvd, add_div] using
      laurentTranslationFilter Inputs.hNine (fun t ↦ (levelNineSeries.coeff t : ℂ))
        1 zero_lt_one le_rfl ⟨-1, fun t ht ↦ by simp [hbelow t ht]⟩ (fun u _ ↦ hA u)
        0 b hb w (norm_qParam_lt_one zero_lt_one w.coe_im_pos)
  have hs : Summable g := (hA w).1.of_norm_bounded fun t ↦ by
    dsimp only [g]
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hgs : HasSum g ((1 / (b : ℂ)) * S) := by
    rw [hfilter]
    exact hs.hasSum
  have hInj (c : ℕ) (hc : 0 < c) : Function.Injective (fun k : ℤ ↦ (c : ℤ) * k) :=
    mul_right_injective₀ (by exact_mod_cast hc.ne')
  have hOff (c : ℕ) (t : ℤ) (ht : t ∉ Set.range (fun k : ℤ ↦ (c : ℤ) * k)) :
      ¬ (c : ℤ) ∣ t := fun ⟨k, hk⟩ ↦ ht ⟨k, hk.symm⟩
  have hinput := ((hInj b hb).hasSum_iff (f := g) (fun t ht ↦ by
    simp [g, hOff b t ht])).mpr hgs
  have hweighted := hinput.mul_left (b : ℂ)
  rw [← mul_assoc, mul_one_div_cancel hbC, one_mul] at hweighted
  refine ((hInj a ha).hasSum_iff (fun t ht ↦ ?_)).mp ?_
  · simp [nineHeckeTerm, hOff a t ht]
  · refine hweighted.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, nineHeckeTerm_mul ha, g, ite_eq_left (dvd_mul_right _ _),
      Int.cast_mul, Int.cast_natCast, hscale, mul_assoc]

private theorem hecke_factor {m a : ℕ} (ha : a ∈ m.divisors) :
    (a : ℤ) * ((m / a : ℕ) : ℤ) = m := by
  exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)

/-- The support at nonpositive indices of an individual pair. Used in `eq:div`. -/
private theorem nineHeckeTerm_pole {m a : ℕ} (ha : a ∈ m.divisors)
    (hsupp : ∀ t : ℤ, t ≠ -1 → levelNineSeries.coeff t ≠ 0 → 2 ≤ t ∧ t ≡ -1 [ZMOD 3])
    {t : ℤ} (ht : t ≤ 0) (hne : nineHeckeTerm a (m / a) t ≠ 0) : a = m ∧ t = -(m : ℤ) := by
  let b := m / a
  have haZ : 0 < (a : ℤ) := by exact_mod_cast Nat.pos_of_mem_divisors ha
  obtain ⟨k, rfl⟩ : (a : ℤ) ∣ t := by
    by_contra h
    exact hne (by simp [nineHeckeTerm, h])
  rw [nineHeckeTerm_mul (Nat.pos_of_mem_divisors ha)] at hne
  have hk : k ≤ 0 := nonpos_of_mul_nonpos_right ht haZ
  have hbk : (b : ℤ) * k = -1 := by
    by_contra h
    have hpos := (hsupp _ h (right_ne_zero_of_mul hne)).1
    have hnonpos : (b : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk
    omega
  have hb1 : b = 1 := by
    have hd : (b : ℤ) ∣ (-1 : ℤ) := ⟨k, hbk.symm⟩
    simpa [Int.natCast_dvd] using hd
  have hk' : k = -1 := by simpa [hb1] using hbk
  have hab : (a : ℤ) * (b : ℤ) = m := hecke_factor ha
  have hamZ : (a : ℤ) = m := by simpa [hb1] using hab
  have ham : a = m := by exact_mod_cast hamZ
  simp [ham, hk']

private theorem square_mod_three {b : ℤ} (hb : ¬ (3 : ℤ) ∣ b) : b * b ≡ 1 [ZMOD 3] := by
  have hr : b ≡ 1 [ZMOD 3] ∨ b ≡ 2 [ZMOD 3] := by
    change b % 3 = 1 % 3 ∨ b % 3 = 2 % 3
    omega
  rcases hr with h | h
  · simpa using h.mul h
  · exact (h.mul h).trans (by decide)

private theorem nineHeckeTerm_mod {m a : ℕ} (ha : a ∈ m.divisors) (hm3 : ¬ 3 ∣ m)
    (hsupp : ∀ t : ℤ, t ≠ -1 → levelNineSeries.coeff t ≠ 0 → 2 ≤ t ∧ t ≡ -1 [ZMOD 3])
    {t : ℤ} (hne : nineHeckeTerm a (m / a) t ≠ 0) : t ≡ -(m : ℤ) [ZMOD 3] := by
  let b := m / a
  have hab : (a : ℤ) * (b : ℤ) = m := hecke_factor ha
  have hb3 : ¬ (3 : ℤ) ∣ (b : ℤ) := by
    intro hd
    have hmb : (3 : ℤ) ∣ (m : ℤ) := hab ▸ dvd_mul_of_dvd_right hd (a : ℤ)
    exact hm3 (by exact_mod_cast hmb)
  obtain ⟨k, rfl⟩ : (a : ℤ) ∣ t := by
    by_contra h
    exact hne (by simp [nineHeckeTerm, h])
  rw [nineHeckeTerm_mul (Nat.pos_of_mem_divisors ha)] at hne
  have hk : (b : ℤ) * k ≡ -1 [ZMOD 3] := by
    by_cases h : (b : ℤ) * k = -1
    · rw [h]
    · exact (hsupp _ h (right_ne_zero_of_mul hne)).2
  calc
    (a : ℤ) * k ≡ ((b : ℤ) * b) * ((a : ℤ) * k) [ZMOD 3] := by
      simpa using (square_mod_three hb3).symm.mul_right ((a : ℤ) * k)
    _ = (m : ℤ) * ((b : ℤ) * k) := by rw [← hab]; ring
    _ ≡ (m : ℤ) * (-1) [ZMOD 3] := hk.mul_left _
    _ = -(m : ℤ) := by ring

private theorem nineHecke_coeff_formula (m : ℕ) (hm : 0 < m) (t : ℤ) :
    (∑ a ∈ m.divisors, nineHeckeTerm a (m / a) t) = ∑ e ∈ shiftCommonDivisors m t,
      ((m / e : ℕ) : ℤ) * levelNineSeries.coeff (shiftDivisorArgument m t e) := by
  have hfilter : shiftCommonDivisors m t = m.divisors.filter (fun a : ℕ ↦ (a : ℤ) ∣ t) := by
    ext a
    simp [shiftCommonDivisors, Nat.mem_divisors, Nat.dvd_gcd_iff, Int.natCast_dvd, hm.ne']
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  by_cases h : (a : ℤ) ∣ t
  · obtain ⟨k, rfl⟩ := h
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
    have harg : shiftDivisorArgument m ((a : ℤ) * k) a = ((m / a : ℕ) : ℤ) * k := by
      rw [shiftDivisorArgument, ← hecke_factor ha]
      have hnum : (a : ℤ) * ((m / a : ℕ) : ℤ) * ((a : ℤ) * k) =
          (a : ℤ) ^ 2 * (((m / a : ℕ) : ℤ) * k) := by ring
      rw [hnum, Int.mul_ediv_cancel_left _ (pow_ne_zero _ haZ)]
    rw [ite_eq_left (dvd_mul_right _ _), harg, nineHeckeTerm_mul (Nat.pos_of_mem_divisors ha)]
  · simp [nineHeckeTerm, h]

/-- The level-nine weight-zero Hecke sum has an integral expansion given by the signed
common-divisor formula, with only the prescribed pole (`lem:coeff`). -/
@[blueprint "lem_level_nine_hecke_fourier"]
theorem levelNineHeckeFourier (m : ℕ) (hm : 0 < m) :
    let f := Inputs.weightZeroHeckeSum m Inputs.hNine
    MDiff f ∧ ∃ A : LaurentSeries ℤ, HasIntegralLaurentExpansion f A ∧
      (∀ t : ℤ, t ≤ 0 → A.coeff t = if t = -(m : ℤ) then 1 else 0) ∧
      (∀ t : ℤ, A.coeff t = ∑ e ∈ shiftCommonDivisors m t,
        (↑(m / e) : ℤ) * levelNineSeries.coeff (shiftDivisorArgument m t e)) ∧
      ((¬ 3 ∣ m) → ∀ t : ℤ, A.coeff t ≠ 0 → t ≡ -(m : ℤ) [ZMOD 3]) := by
  obtain ⟨hhol, hA, hpole, hsupp⟩ := levelNineFourier
  let c (t : ℤ) := ∑ a ∈ m.divisors, nineHeckeTerm a (m / a) t
  have hbelow (t : ℤ) (ht : t < -1) : levelNineSeries.coeff t = 0 := by
    by_contra hne
    have ht' := (hsupp t (by omega) hne).1
    omega
  have hc (t : ℤ) (ht : t ≤ 0) : c t = if t = -(m : ℤ) then 1 else 0 := by
    by_cases h : t = -(m : ℤ)
    · subst t
      rw [ite_eq_left rfl]
      dsimp only [c]
      have hmD := Nat.mem_divisors_self m hm.ne'
      rw [Finset.sum_eq_single_of_mem m hmD]
      · rw [Nat.div_self hm, show -(m : ℤ) = (m : ℤ) * (-1) by ring,
          nineHeckeTerm_mul hm]
        simpa using hpole
      · intro a ha ham
        by_contra hne
        exact ham (nineHeckeTerm_pole ha hsupp ht hne).1
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro a ha
      by_contra hne
      exact h (nineHeckeTerm_pole ha hsupp ht hne).2
  let A : LaurentSeries ℤ := HahnSeries.ofSuppBddBelow c ⟨-(m : ℤ), fun t ht ↦ by
    by_contra! h
    exact ht (by rw [hc t (by omega), ite_eq_right (by omega)])⟩
  have hcoeff (t : ℤ) : A.coeff t = c t := HahnSeries.ofSuppBddBelow_coeff ..
  refine ⟨nineHecke_holomorphic m hm hhol, A, ?_, ?_, ?_, ?_⟩
  · intro z
    have hz : HasSum (fun t : ℤ ↦ (A.coeff t : ℂ) * qParam 1 (z : ℂ) ^ t)
        (Inputs.weightZeroHeckeSum m Inputs.hNine z) := by
      simp only [hcoeff, c, Int.cast_sum, Finset.sum_mul, Inputs.weightZeroHeckeSum]
      apply hasSum_sum
      intro a ha
      have ha' := Nat.pos_of_mem_divisors ha
      have hb := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors ha)) ha'
      exact nineHecke_pair_hasSum ha' hb hA hbelow z
    exact ⟨hz.summable.norm, hz⟩
  · intro t ht
    exact (hcoeff t).trans (hc t ht)
  · intro t
    exact (hcoeff t).trans (nineHecke_coeff_formula m hm t)
  · intro hm3 t ht
    rw [hcoeff] at ht
    by_contra h
    apply ht
    apply Finset.sum_eq_zero
    intro a ha
    by_contra hne
    exact h (nineHeckeTerm_mod ha hm3 hsupp hne)

end PartitionParityEtaPowers.Shifts
