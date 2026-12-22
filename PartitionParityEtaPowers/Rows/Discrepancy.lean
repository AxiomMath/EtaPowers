/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Sieve

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-! # A quadratic-sign estimate uniform in the row subset -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

/-- CRT realizes the product of two quadratic signs as a nonprincipal character.
Used in `lem:manyinputs`. -/
private theorem exists_quadratic_product (r s : ℕ) (hr : r.Prime) (hs : s.Prime)
    (hodd : Odd r) (hrs : r ≠ s) :
    ∃ ψ : DirichletCharacter ℂ (r * s), ψ ≠ 1 ∧
      ∀ n : ℤ, ψ (n : ZMod (r * s)) = (chi r n : ℂ) * (chi s n : ℂ) := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact s.Prime := ⟨hs⟩
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hr hs).2 hrs)
  let ψ : DirichletCharacter ℂ (r * s) :=
    { toFun := fun x => (quadraticChar (ZMod r) (e x).1 : ℂ) *
          (quadraticChar (ZMod s) (e x).2 : ℂ)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul, Int.cast_mul]
        ring
      map_nonunit' := by
        intro x hx
        by_cases h₁ : (e x).1 = 0
        · simp [h₁]
        by_cases h₂ : (e x).2 = 0
        · simp [h₂]
        have hu : IsUnit (e x) :=
          Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr h₁, isUnit_iff_ne_zero.mpr h₂⟩
        exact (hx (by simpa using hu.map e.symm.toMonoidHom)).elim }
  have heval (x : ZMod (r * s)) : ψ x = (quadraticChar (ZMod r) (e x).1 : ℂ) *
      (quadraticChar (ZMod s) (e x).2 : ℂ) := rfl
  refine ⟨ψ, ?_, ?_⟩
  · have hc : ringChar (ZMod r) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact fun h => hodd.not_two_dvd_nat (h ▸ dvd_rfl)
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hc
    let x := e.symm ((a : ZMod r), (1 : ZMod s))
    have hx : IsUnit x := (Prod.isUnit_iff.mpr ⟨a.isUnit, isUnit_one⟩).map e.symm.toMonoidHom
    have hψx : ψ x = -1 := by simp [heval, x, ha]
    intro heq
    rw [heq, MulChar.one_apply hx] at hψx
    norm_num at hψx
  · intro n
    rw [heval, map_intCast]
    change (legendreSym r n : ℂ) * (legendreSym s n : ℂ) = _
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]

private theorem chi_sq_le_one (r : ℕ) (hr : r.Prime) (n : ℤ) : (chi r n : ℝ) ^ 2 ≤ 1 := by
  let : Fact r.Prime := ⟨hr⟩
  change (jacobiSym n r : ℝ) ^ 2 ≤ 1
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  by_cases hn : (n : ZMod r) = 0
  · simp [legendreSym, hn]
  · rcases quadraticChar_dichotomy hn with h | h <;> norm_num [legendreSym, h]

/-- The off-diagonal correlation bound on an interval with integer endpoints.
Used in `lem:manyinputs`. -/
private theorem quadratic_correlation_le {C Q : ℝ} (hC : 0 < C)
    (hPV : ∀ (q : ℕ), 2 ≤ q → ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → ∀ a b : ℤ,
      ‖∑ n ∈ Finset.Ioc a b, ψ (n : ZMod q)‖ ≤ C * Real.sqrt q * Real.log q)
    (hQ : 2 ≤ Q) {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hodd : Odd r) (hrs : r ≠ s)
    (hrQ : (r : ℝ) ≤ 2 * Q) (hsQ : (s : ℝ) ≤ 2 * Q) (a b : ℤ) :
    |∑ n ∈ Finset.Ioc a b, (chi r n : ℝ) * (chi s n : ℝ)| ≤ 4 * C * Q * Real.log (2 * Q) := by
  obtain ⟨ψ, hψ, hψeval⟩ := exists_quadratic_product r s hr hs hodd hrs
  have hmod : 2 ≤ r * s := by
    calc
      2 ≤ r * 1 := by simpa using hr.two_le
      _ ≤ r * s := Nat.mul_le_mul_left r hs.one_lt.le
  have h := hPV (r * s) hmod ψ hψ a b
  simp_rw [hψeval] at h
  have hsum : ((∑ n ∈ Finset.Ioc a b, (chi r n : ℝ) * (chi s n : ℝ) : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioc a b, (chi r n : ℂ) * (chi s n : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [← hsum, Complex.norm_real, Real.norm_eq_abs] at h
  have hQpos : 0 < 2 * Q := by linarith
  have hprod : ((r * s : ℕ) : ℝ) ≤ (2 * Q) * (2 * Q) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hrQ hsQ (Nat.cast_nonneg _) hQpos.le
  have hsqrt : Real.sqrt (r * s : ℕ) ≤ 2 * Q :=
    (Real.sqrt_le_iff).2 ⟨hQpos.le, by simpa only [pow_two] using hprod⟩
  have hmod' : (2 : ℝ) ≤ (r * s : ℕ) := by exact_mod_cast hmod
  have hlog : Real.log (r * s : ℕ) ≤ 2 * Real.log (2 * Q) := by
    calc
      _ ≤ Real.log ((2 * Q) * (2 * Q)) := Real.log_le_log (by linarith) hprod
      _ = _ := by rw [Real.log_mul hQpos.ne' hQpos.ne']; ring
  calc
    _ ≤ C * Real.sqrt (r * s : ℕ) * Real.log (r * s : ℕ) := h
    _ ≤ C * (2 * Q) * (2 * Real.log (2 * Q)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le) hlog
        (Real.log_nonneg (by linarith)) (mul_nonneg hC.le hQpos.le)
    _ = _ := by ring

/-- Sum of the absolute quadratic character discrepancies over dyadic auxiliary primes;
the row indices can be an arbitrary subset (`lem:manyinputs`). -/
@[blueprint "lem_rows_discrepancy"]
theorem quadratic_discrepancy_sq_le (hpv : Inputs.PolyaVinogradov) :
    ∃ C > (0 : ℝ), ∀ P Q : ℝ, 2 ≤ P → 2 ≤ Q → ∀ A T : Finset ℕ,
      (∀ n ∈ A, 0 < n ∧ (n : ℝ) ≤ 2 * P) →
      (∀ r ∈ T, r.Prime ∧ Odd r ∧ Q ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * Q) →
        (∑ r ∈ T, |∑ n ∈ A, (chi r n : ℝ)|) ^ 2 ≤
          C * A.card * (P * Q + Q ^ 3 * Real.log (2 * Q)) := by
  classical
  obtain ⟨C₀, hC₀, hPV⟩ := hpv
  refine ⟨4 + 16 * C₀, by linarith, ?_⟩
  intro P Q hP hQ A T hA hT
  let V := Finset.Ioc (0 : ℤ) ⌊2 * P⌋
  let B := A.map (Nat.castEmbedding : ℕ ↪ ℤ)
  have hB : B ⊆ V := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    have hm₀ : (0 : ℤ) < m := by exact_mod_cast (hA m hm).1
    have hm₁ : (m : ℤ) ≤ ⌊2 * P⌋ := Int.le_floor.mpr (by simpa using (hA m hm).2)
    exact Finset.mem_Ioc.mpr ⟨hm₀, hm₁⟩
  have hVcard : (V.card : ℝ) ≤ 2 * P := by
    have hcard : (V.card : ℤ) = ⌊2 * P⌋ := by
      simpa only [sub_zero] using
        Int.card_Ioc_of_le 0 ⌊2 * P⌋ (Int.floor_nonneg.mpr (by linarith))
    calc
      (V.card : ℝ) = (⌊2 * P⌋ : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := Int.floor_le _
  have hTcard : (T.card : ℝ) ≤ 2 * Q := by
    have hsub : T ⊆ Finset.Ioc (0 : ℕ) ⌊2 * Q⌋₊ :=
      fun r hr => Finset.mem_Ioc.mpr ⟨(hT r hr).1.pos, Nat.le_floor (hT r hr).2.2.2⟩
    have hcard : T.card ≤ ⌊2 * Q⌋₊ := by simpa using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
  -- Choose the signs before interchanging the row and prime sums.
  let S (r : ℕ) : ℝ := ∑ n ∈ B, (chi r n : ℝ)
  let ε (r : ℕ) : ℝ := if 0 ≤ S r then 1 else -1
  let f (n : ℤ) : ℝ := ∑ r ∈ T, ε r * (chi r n : ℝ)
  have hε (r : ℕ) : |ε r| = 1 := by dsimp only [ε]; split <;> norm_num
  have hsign (r : ℕ) : |S r| = ε r * S r := by
    by_cases h : 0 ≤ S r
    · simp [ε, h, abs_of_nonneg h]
    · simp [ε, h, abs_of_neg (lt_of_not_ge h)]
  have hdiscrep : (∑ r ∈ T, |∑ n ∈ A, (chi r n : ℝ)|) = ∑ n ∈ B, f n := by
    calc
      _ = ∑ r ∈ T, |S r| := by simp [S, B, Finset.sum_map]
      _ = _ := by
        simp only [hsign, S, f, Finset.mul_sum]
        rw [Finset.sum_comm]
  have hCS : (∑ n ∈ B, f n) ^ 2 ≤ (A.card : ℝ) * ∑ n ∈ V, f n ^ 2 := by
    calc
      _ ≤ (B.card : ℝ) * ∑ n ∈ B, f n ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        rw [show B.card = A.card by simp [B]]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hB
          (fun n _ _ => sq_nonneg (f n))) (Nat.cast_nonneg _)
  let D := 4 * C₀ * Q * Real.log (2 * Q)
  have hP₀ : 0 ≤ P := by linarith
  have hQ₀ : 0 ≤ Q := by linarith
  have hlog₀ : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  -- The diagonal needs only the size of the interval; distinct primes use Pólya–Vinogradov.
  let K (r s : ℕ) := (ε r * ε s) * ∑ n ∈ V, (chi r n : ℝ) * (chi s n : ℝ)
  have hdiag (r : ℕ) (hr : r ∈ T) : K r r ≤ 2 * P := by
    have hsq : ε r * ε r = 1 := by rw [← pow_two, ← sq_abs, hε]; norm_num
    simp only [K, hsq, one_mul, ← pow_two]
    calc
      _ ≤ ∑ n ∈ V, (1 : ℝ) := Finset.sum_le_sum fun n _ => chi_sq_le_one r (hT r hr).1 n
      _ = (V.card : ℝ) := by simp
      _ ≤ _ := hVcard
  have hoff (r s : ℕ) (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≠ s) : K r s ≤ D := by
    obtain ⟨hrp, hro, _, hrQ⟩ := hT r hr
    obtain ⟨hsp, _, _, hsQ⟩ := hT s hs
    calc
      _ ≤ |K r s| := le_abs_self _
      _ = |∑ n ∈ V, (chi r n : ℝ) * (chi s n : ℝ)| := by simp [K, abs_mul, hε]
      _ ≤ _ := quadratic_correlation_le hC₀ hPV hQ hrp hsp hro hrs hrQ hsQ _ _
  have hrow (r : ℕ) (hr : r ∈ T) : (∑ s ∈ T, K r s) ≤ 2 * P + T.card * D := by
    calc
      _ ≤ ∑ s ∈ T, ((if s = r then 2 * P else 0) + D) := by
        refine Finset.sum_le_sum fun s hs => ?_
        by_cases h : s = r
        · subst s
          simpa using (hdiag r hr).trans (le_add_of_nonneg_right hD)
        · simpa [h] using hoff r s hr hs (Ne.symm h)
      _ = _ := by simp [Finset.sum_add_distrib, hr, mul_comm]
  have hmoment : (∑ n ∈ V, f n ^ 2) ≤
      (4 + 16 * C₀) * (P * Q + Q ^ 3 * Real.log (2 * Q)) := by
    calc
      _ = ∑ n ∈ V, ∑ r ∈ T, ∑ s ∈ T, (ε r * ε s) * ((chi r n : ℝ) * (chi s n : ℝ)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [f, pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ r ∈ T, ∑ s ∈ T, K r s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        simp only [K, Finset.mul_sum]
      _ ≤ ∑ _r ∈ T, (2 * P + T.card * D) := Finset.sum_le_sum hrow
      _ = (T.card : ℝ) * (2 * P + T.card * D) := by simp [mul_add]
      _ ≤ (2 * Q) * (2 * P + (2 * Q) * D) := by
        exact mul_le_mul hTcard (add_le_add_right (mul_le_mul_of_nonneg_right hTcard hD) _)
          (by positivity) (by positivity)
      _ = 4 * (P * Q) + (16 * C₀) * (Q ^ 3 * Real.log (2 * Q)) := by dsimp [D]; ring
      _ ≤ (4 + 16 * C₀) * (P * Q) + (4 + 16 * C₀) * (Q ^ 3 * Real.log (2 * Q)) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = _ := by ring
  rw [hdiscrep]
  calc
    _ ≤ (A.card : ℝ) * ∑ n ∈ V, f n ^ 2 := hCS
    _ ≤ (A.card : ℝ) * ((4 + 16 * C₀) * (P * Q + Q ^ 3 * Real.log (2 * Q))) :=
      mul_le_mul_of_nonneg_left hmoment (Nat.cast_nonneg _)
    _ = _ := by ring

end PartitionParityEtaPowers.Rows
