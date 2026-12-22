/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PartitionParityEtaPowers.Exponents.MeanCells

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact rational arithmetic and Riemann sums for §10.5

The final bound of §10.5 is a sum over several thousand cells of a floor of an exact
rational number.  To let the kernel evaluate it we use unreduced fractions `Frac = ℤ × ℤ`:
no `Nat.gcd` is involved, so every operation is a handful of machine-integer
multiplications.  The predicate `FOK a r` records that `a` has a positive denominator and
represents the real number `r`, and the `FOK.*` lemmas let a whole expression be transferred
from `Frac` to `ℝ` one operation at a time.

The Riemann machinery is `cell_integral_lower` (a constant lower bound on a cell integrates
to at least the constant times the length) and `sum_cell_le_integral` (the cell bounds add
up).
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open MeasureTheory Set

/-- An unreduced fraction: numerator and denominator. -/
abbrev Frac : Type := ℤ × ℤ

/-- The real number represented by a fraction. -/
noncomputable def fracVal (a : Frac) : ℝ := (a.1 : ℝ) / (a.2 : ℝ)

/-- Addition of unreduced fractions. -/
def fracAdd (a b : Frac) : Frac := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

/-- Subtraction of unreduced fractions. -/
def fracSub (a b : Frac) : Frac := (a.1 * b.2 - b.1 * a.2, a.2 * b.2)

/-- Multiplication of unreduced fractions. -/
def fracMul (a b : Frac) : Frac := (a.1 * b.1, a.2 * b.2)

/-- The reciprocal of an unreduced fraction, with the sign moved to the numerator. -/
def fracInv (a : Frac) : Frac := if 0 < a.1 then (a.2, a.1) else (-a.2, -a.1)

/-- Division of unreduced fractions. -/
def fracDiv (a b : Frac) : Frac := fracMul a (fracInv b)

/-- Comparison of unreduced fractions with positive denominators. -/
def fracLe (a b : Frac) : Bool := decide (a.1 * b.2 ≤ b.1 * a.2)

/-- The smaller of two unreduced fractions. -/
def fracMin (a b : Frac) : Frac := if fracLe a b then a else b

/-- The larger of two unreduced fractions. -/
def fracMax (a b : Frac) : Frac := if fracLe a b then b else a

/-- `FOK a r`: the fraction `a` has a positive denominator and represents `r`. -/
def FOK (a : Frac) (r : ℝ) : Prop := 0 < a.2 ∧ fracVal a = r

namespace FOK

variable {a b : Frac} {r s : ℝ}

theorem lit {n d : ℤ} (hd : 0 < d) : FOK (n, d) ((n : ℝ) / (d : ℝ)) := ⟨hd, rfl⟩

theorem den_pos (h : FOK a r) : (0 : ℝ) < (a.2 : ℝ) := Int.cast_pos.mpr h.1

theorem add (ha : FOK a r) (hb : FOK b s) : FOK (fracAdd a b) (r + s) := by
  refine ⟨mul_pos ha.1 hb.1, ?_⟩
  have h1 := ha.den_pos
  have h2 := hb.den_pos
  rw [← ha.2, ← hb.2]
  unfold fracVal fracAdd
  push_cast
  field_simp

theorem sub (ha : FOK a r) (hb : FOK b s) : FOK (fracSub a b) (r - s) := by
  refine ⟨mul_pos ha.1 hb.1, ?_⟩
  have h1 := ha.den_pos
  have h2 := hb.den_pos
  rw [← ha.2, ← hb.2]
  unfold fracVal fracSub
  push_cast
  field_simp

theorem mul (ha : FOK a r) (hb : FOK b s) : FOK (fracMul a b) (r * s) := by
  refine ⟨mul_pos ha.1 hb.1, ?_⟩
  rw [← ha.2, ← hb.2]
  unfold fracVal fracMul
  push_cast
  rw [div_mul_div_comm]

theorem inv (hb : FOK b s) (hs : s ≠ 0) : FOK (fracInv b) s⁻¹ := by
  have h2 := hb.den_pos
  have hb1 : (b.1 : ℝ) ≠ 0 := by
    intro h
    exact hs (by rw [← hb.2, fracVal, h, zero_div])
  by_cases hpos : 0 < b.1
  · have he : fracInv b = (b.2, b.1) := by simp [fracInv, hpos]
    rw [he, ← hb.2]
    exact ⟨hpos, by simp [fracVal, inv_div]⟩
  · have hneg : b.1 < 0 := by
      rcases lt_trichotomy b.1 0 with h | h | h
      · exact h
      · exact absurd (by exact_mod_cast h) hb1
      · exact absurd h hpos
    have he : fracInv b = (-b.2, -b.1) := by simp [fracInv, hpos]
    rw [he, ← hb.2]
    refine ⟨by omega, ?_⟩
    simp only [fracVal]
    push_cast
    rw [inv_div, neg_div_neg_eq]

theorem div (ha : FOK a r) (hb : FOK b s) (hs : s ≠ 0) : FOK (fracDiv a b) (r / s) := by
  rw [div_eq_mul_inv]
  exact ha.mul (hb.inv hs)

theorem le_iff (ha : FOK a r) (hb : FOK b s) : fracLe a b = true ↔ r ≤ s := by
  have h1 := ha.den_pos
  have h2 := hb.den_pos
  rw [← ha.2, ← hb.2]
  unfold fracLe fracVal
  rw [decide_eq_true_iff, div_le_div_iff₀ h1 h2]
  exact_mod_cast Iff.rfl

theorem min (ha : FOK a r) (hb : FOK b s) : FOK (fracMin a b) (min r s) := by
  by_cases h : fracLe a b
  · have he : fracMin a b = a := by simp [fracMin, h]
    rw [he, min_eq_left ((ha.le_iff hb).mp h)]
    exact ha
  · have he : fracMin a b = b := by simp [fracMin, h]
    have hsr : s ≤ r := le_of_not_ge fun hc ↦ h ((ha.le_iff hb).mpr hc)
    rw [he, min_eq_right hsr]
    exact hb

theorem max (ha : FOK a r) (hb : FOK b s) : FOK (fracMax a b) (max r s) := by
  by_cases h : fracLe a b
  · have he : fracMax a b = b := by simp [fracMax, h]
    rw [he, max_eq_right ((ha.le_iff hb).mp h)]
    exact hb
  · have he : fracMax a b = a := by simp [fracMax, h]
    have hsr : s ≤ r := le_of_not_ge fun hc ↦ h ((ha.le_iff hb).mpr hc)
    rw [he, max_eq_left hsr]
    exact ha

/-- The floor of a scaled fraction is a lower bound for the fraction. -/
theorem floor_le' (h : FOK a r) {scale : ℤ} (hs : 0 < scale) :
    ((a.1 * scale / a.2 : ℤ) : ℝ) / (scale : ℝ) ≤ r := by
  have hd := h.den_pos
  have hsc : (0 : ℝ) < (scale : ℝ) := Int.cast_pos.mpr hs
  have h1 := Int.mul_ediv_add_emod (a.1 * scale) a.2
  have h2 : 0 ≤ (a.1 * scale) % a.2 := Int.emod_nonneg _ (ne_of_gt h.1)
  have hle : a.2 * (a.1 * scale / a.2) ≤ a.1 * scale := by linarith
  have hleR : (a.2 : ℝ) * ((a.1 * scale / a.2 : ℤ) : ℝ) ≤ (a.1 : ℝ) * (scale : ℝ) := by
    exact_mod_cast hle
  rw [← h.2]
  unfold fracVal
  rw [div_le_div_iff₀ hsc hd]
  nlinarith

end FOK

section Riemann

variable {Φ : ℝ → ℝ}

/-- A constant lower bound on a cell integrates to at least the constant times the length. -/
@[blueprint "lem_cell_integral_lower"]
theorem cell_integral_lower {lo hi cst : ℝ} (hlohi : lo ≤ hi)
    (hint : IntervalIntegrable Φ volume lo hi) (hle : ∀ x ∈ Icc lo hi, cst ≤ Φ x) :
    cst * (hi - lo) ≤ ∫ x in lo..hi, Φ x := by
  have h := intervalIntegral.integral_mono_on hlohi
    (intervalIntegrable_const (c := cst)) hint hle
  simpa [mul_comm] using h

/-- The cell bounds add up to a bound for the whole integral. -/
@[blueprint "lem_sum_cell_le_integral"]
theorem sum_cell_le_integral (a w : ℕ → ℝ) (N : ℕ)
    (hint : ∀ i j : ℕ, IntervalIntegrable Φ volume (a i) (a j))
    (hle : ∀ i < N, w i ≤ ∫ x in (a i)..(a (i + 1)), Φ x) :
    ∑ i ∈ Finset.range N, w i ≤ ∫ x in (a 0)..(a N), Φ x := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi ↦ hle i (by omega))
    have h2 := hle n (by omega)
    have h3 : (∫ x in (a 0)..(a n), Φ x) + (∫ x in (a n)..(a (n + 1)), Φ x)
        = ∫ x in (a 0)..(a (n + 1)), Φ x :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 n) (hint n (n + 1))
    rw [Finset.sum_range_succ]
    linarith

end Riemann

section CellFrac

/-- `κ₀` in exact arithmetic. -/
def fkappaZero (x : Frac) : Frac :=
  fracDiv (fracSub (fracMul (4, 1) x) (3, 1)) (fracSub (fracMul (4, 1) x) (2, 1))

/-- `u_L` in exact arithmetic. -/
def fmeanDil (pF qF x : Frac) : Frac := fracSub pF (fracMul qF x)

/-- `F_L` in exact arithmetic. -/
def fmeanRoot (bL cL x : Frac) : Frac := fracSub (fracSub (fracMul x x) (fracMul bL x)) cL

/-- `D_L` in exact arithmetic. -/
def fcoverDepth (pF qF x : Frac) : Frac :=
  fracSub (1, 1) (fracDiv (fmeanDil pF qF x) (fracMul (2, 1) x))

/-- `ω_L` in exact arithmetic. -/
def fmeanOmega (bL cL z : Frac) : Frac :=
  fracDiv cL (fracMul (fracSub z bL) (fracSub z bL))

/-- `W_L` in exact arithmetic. -/
def fmeanW (bL cL z : Frac) : Frac := fracSub (1, 1) (fmeanOmega bL cL z)

/-- `B_0` in exact arithmetic. -/
def fmeanB0 (x : Frac) : Frac := fracAdd (1, 2) (fracDiv (1, 1) (fracMul (4, 1) x))

/-- `Ω_L` in exact arithmetic. -/
def fmeanCap (bL cL x : Frac) : Frac :=
  fracMul (fmeanW bL cL (fmeanB0 x))
    (fracDiv (fracSub (1, 1) x) (fracMul (4, 1) (fracMul x x)))

/-- The cell lower bound for `κ₁` in exact arithmetic. -/
def fcellKappaOneLo (bL cL pF qF lo hi : Frac) : Frac :=
  fracMax (fkappaZero lo)
    (fracSub (1, 1)
      (fracDiv (fracMul (2, 1) (fmeanRoot bL cL hi))
        (fracMul (fracSub (fracMul (2, 1) lo) (fmeanDil pF qF lo)) (fracSub lo (1, 2)))))

/-- The cell upper bound for `κ₁` in exact arithmetic. -/
def fcellKappaOneHi (bL cL pF qF lo hi : Frac) : Frac :=
  fracMin (1, 1)
    (fracSub (1, 1)
      (fracDiv (fracMul (2, 1) (fmeanRoot bL cL lo))
        (fracMul (fracSub (fracMul (2, 1) hi) (fmeanDil pF qF hi)) (fracSub hi (1, 2)))))

/-- The cell lower bound for `κ₂` in exact arithmetic. -/
def fcellKappaTwoLo (bL cL pF qF lo hi : Frac) : Frac :=
  fracAdd (fcellKappaOneLo bL cL pF qF lo hi)
    (fracMin
      (fracMul (fracMax (fracSub (fcellKappaOneLo bL cL pF qF lo hi) (fkappaZero hi)) (0, 1))
        (fracSub (1, 1)
          (fracDiv (fracMul (fcellKappaOneHi bL cL pF qF lo hi) (fcoverDepth pF qF hi)) (2, 1))))
      (fracDiv
        (fracMul (fracMul (fcellKappaOneLo bL cL pF qF lo hi)
          (fracSub (1, 1) (fcellKappaOneHi bL cL pF qF lo hi))) (fcoverDepth pF qF lo)) (2, 1)))

/-- The cell lower bound for the tail in exact arithmetic. -/
def fcellGain (bL cL pF qF lo hi : Frac) : Frac :=
  fracDiv (fcellKappaTwoLo bL cL pF qF lo hi)
    (fracAdd (1, 1) (fcellKappaTwoLo bL cL pF qF lo hi))

/-- The cell lower bound for the integrand in exact arithmetic. -/
def fcellLower (bL cL pF qF lo hi : Frac) : Frac :=
  fracMin (fracDiv (fracAdd (fmeanW bL cL lo) (fmeanCap bL cL hi)) (2, 1))
    (fracAdd (fracMul (fmeanW bL cL lo) (fcellGain bL cL pF qF lo hi))
      (fracMul (fmeanCap bL cL hi) (fracSub (1, 1) (fcellGain bL cL pF qF lo hi))))

end CellFrac

section Transfer

private theorem fracOne : FOK (1, 1) (1 : ℝ) := ⟨one_pos, by norm_num [fracVal]⟩
private theorem fracTwo : FOK (2, 1) (2 : ℝ) := ⟨one_pos, by norm_num [fracVal]⟩
private theorem fracThree : FOK (3, 1) (3 : ℝ) := ⟨one_pos, by norm_num [fracVal]⟩
private theorem fracFour : FOK (4, 1) (4 : ℝ) := ⟨one_pos, by norm_num [fracVal]⟩
private theorem fracZero : FOK (0, 1) (0 : ℝ) := ⟨one_pos, by norm_num [fracVal]⟩
private theorem fracHalf : FOK (1, 2) ((1 : ℝ) / 2) := ⟨by norm_num, by norm_num [fracVal]⟩

variable {bL cL pF qF xF : Frac} {p q x : ℝ}

theorem fkappaZero_ok (hx : FOK xF x) (hne : 4 * x - 2 ≠ 0) :
    FOK (fkappaZero xF) (kappaZero x) := by
  have h := ((fracFour.mul hx).sub fracThree).div ((fracFour.mul hx).sub fracTwo) hne
  rwa [show (4 * x - 3) / (4 * x - 2) = kappaZero x from rfl] at h

theorem fmeanDil_ok (hp : FOK pF p) (hq : FOK qF q) (hx : FOK xF x) :
    FOK (fmeanDil pF qF xF) (meanDil p q x) := hp.sub (hq.mul hx)

theorem fmeanRoot_ok (hb : FOK bL (meanShift q)) (hc : FOK cL (meanWeight p)) (hx : FOK xF x) :
    FOK (fmeanRoot bL cL xF) (meanRoot p q x) := by
  have h := ((hx.mul hx).sub (hb.mul hx)).sub hc
  rwa [show x * x - meanShift q * x - meanWeight p = meanRoot p q x from by
    unfold meanRoot; ring] at h

theorem fcoverDepth_ok (hp : FOK pF p) (hq : FOK qF q) (hx : FOK xF x) (hne : 2 * x ≠ 0) :
    FOK (fcoverDepth pF qF xF) (coverDepth x (meanDil p q x)) := by
  have h := fracOne.sub (((fmeanDil_ok hp hq hx)).div (fracTwo.mul hx) hne)
  rwa [show 1 - meanDil p q x / (2 * x) = coverDepth x (meanDil p q x) from rfl] at h

theorem fmeanOmega_ok (hb : FOK bL (meanShift q)) (hc : FOK cL (meanWeight p)) (hz : FOK xF x)
    (hne : (x - meanShift q) * (x - meanShift q) ≠ 0) :
    FOK (fmeanOmega bL cL xF) (meanOmega (meanShift q) (meanWeight p) x) := by
  have h := hc.div ((hz.sub hb).mul (hz.sub hb)) hne
  rwa [show meanWeight p / ((x - meanShift q) * (x - meanShift q))
    = meanOmega (meanShift q) (meanWeight p) x from by unfold meanOmega; ring_nf] at h

theorem fmeanW_ok (hb : FOK bL (meanShift q)) (hc : FOK cL (meanWeight p)) (hz : FOK xF x)
    (hne : (x - meanShift q) * (x - meanShift q) ≠ 0) :
    FOK (fmeanW bL cL xF) (meanW (meanShift q) (meanWeight p) x) :=
  fracOne.sub (fmeanOmega_ok hb hc hz hne)

theorem fmeanB0_ok (hx : FOK xF x) (hne : 4 * x ≠ 0) : FOK (fmeanB0 xF) (meanB₀ x) := by
  have h := fracHalf.add (fracOne.div (fracFour.mul hx) hne)
  rwa [show (1 : ℝ) / 2 + 1 / (4 * x) = meanB₀ x from rfl] at h

theorem fmeanCap_ok (hb : FOK bL (meanShift q)) (hc : FOK cL (meanWeight p)) (hx : FOK xF x)
    (hne : 4 * x ≠ 0) (hne2 : 4 * (x * x) ≠ 0)
    (hneW : (meanB₀ x - meanShift q) * (meanB₀ x - meanShift q) ≠ 0) :
    FOK (fmeanCap bL cL xF) (meanCap (meanShift q) (meanWeight p) x) := by
  have h := (fmeanW_ok hb hc (fmeanB0_ok hx hne) hneW).mul
    ((fracOne.sub hx).div (fracFour.mul (hx.mul hx)) hne2)
  rwa [show meanW (meanShift q) (meanWeight p) (meanB₀ x) * ((1 - x) / (4 * (x * x)))
    = meanCap (meanShift q) (meanWeight p) x from by unfold meanCap; ring_nf] at h

/-- The exact-arithmetic cell constant represents the real cell constant. -/
@[blueprint "lem_cell_frac_ok"]
theorem fcellLower_ok {bL cL pF qF loF hiF : Frac} {p q lo hi : ℝ}
    (hbF : FOK bL (meanShift q)) (hcF : FOK cL (meanWeight p))
    (hpF : FOK pF p) (hqF : FOK qF q) (hloF : FOK loF lo) (hhiF : FOK hiF hi)
    (hlo : 3 / 4 < lo) (hlohi : lo ≤ hi) (hhi : hi < 1)
    (hb : meanShift q ≤ 0) (hq : 0 ≤ q)
    (hule : meanDil p q lo < 2 * lo) (huhi : 0 ≤ meanDil p q hi) :
    FOK (fcellLower bL cL pF qF loF hiF) (cellLower p q lo hi) := by
  have hlo0 : (0 : ℝ) < lo := by linarith
  have hhi0 : (0 : ℝ) < hi := by linarith
  -- the elementary nonvanishing conditions
  have hnlo2 : 4 * lo - 2 ≠ 0 := by intro h; linarith
  have hnhi2 : 4 * hi - 2 ≠ 0 := by intro h; linarith
  have hn2lo : 2 * lo ≠ 0 := by intro h; linarith
  have hn2hi : 2 * hi ≠ 0 := by intro h; linarith
  have hn4hi : 4 * hi ≠ 0 := by intro h; linarith
  have hn4hi2 : 4 * (hi * hi) ≠ 0 := by
    intro h
    nlinarith
  have hWlo : (lo - meanShift q) * (lo - meanShift q) ≠ 0 := by
    intro h
    nlinarith
  have hB0hi : (0 : ℝ) < meanB₀ hi := by
    unfold meanB₀
    have : (0 : ℝ) < 1 / (4 * hi) := by positivity
    linarith
  have hWhi : (meanB₀ hi - meanShift q) * (meanB₀ hi - meanShift q) ≠ 0 := by
    intro h
    nlinarith
  -- the two correction denominators
  have humono : meanDil p q hi ≤ meanDil p q lo := by
    unfold meanDil
    nlinarith
  have huhi' : meanDil p q hi < 2 * hi := by linarith
  have hd1 : (2 * lo - meanDil p q lo) * (lo - 1 / 2) ≠ 0 := by
    have : (0 : ℝ) < (2 * lo - meanDil p q lo) * (lo - 1 / 2) :=
      mul_pos (by linarith) (by linarith)
    exact ne_of_gt this
  have hd2 : (2 * hi - meanDil p q hi) * (hi - 1 / 2) ≠ 0 := by
    have : (0 : ℝ) < (2 * hi - meanDil p q hi) * (hi - 1 / 2) :=
      mul_pos (by linarith) (by linarith)
    exact ne_of_gt this
  -- the proportions
  have hk1lo : FOK (fcellKappaOneLo bL cL pF qF loF hiF) (cellKappaOneLo p q lo hi) := by
    have h := (fkappaZero_ok hloF hnlo2).max
      (fracOne.sub ((fracTwo.mul (fmeanRoot_ok hbF hcF hhiF)).div
        ((((fracTwo.mul hloF).sub (fmeanDil_ok hpF hqF hloF))).mul (hloF.sub fracHalf)) hd1))
    rwa [show max (kappaZero lo)
      (1 - 2 * meanRoot p q hi / ((2 * lo - meanDil p q lo) * (lo - 1 / 2)))
      = cellKappaOneLo p q lo hi from rfl] at h
  have hk1hi : FOK (fcellKappaOneHi bL cL pF qF loF hiF) (cellKappaOneHi p q lo hi) := by
    have h := fracOne.min
      (fracOne.sub ((fracTwo.mul (fmeanRoot_ok hbF hcF hloF)).div
        ((((fracTwo.mul hhiF).sub (fmeanDil_ok hpF hqF hhiF))).mul (hhiF.sub fracHalf)) hd2))
    rwa [show min (1 : ℝ)
      (1 - 2 * meanRoot p q lo / ((2 * hi - meanDil p q hi) * (hi - 1 / 2)))
      = cellKappaOneHi p q lo hi from rfl] at h
  have hk2 : FOK (fcellKappaTwoLo bL cL pF qF loF hiF) (cellKappaTwoLo p q lo hi) := by
    have h := hk1lo.add
      (((hk1lo.sub (fkappaZero_ok hhiF hnhi2)).max fracZero).mul
          (fracOne.sub ((hk1hi.mul (fcoverDepth_ok hpF hqF hhiF hn2hi)).div fracTwo two_ne_zero))
        |>.min
        (((hk1lo.mul (fracOne.sub hk1hi)).mul
          (fcoverDepth_ok hpF hqF hloF hn2lo)).div fracTwo two_ne_zero))
    rwa [show cellKappaOneLo p q lo hi +
      min (max (cellKappaOneLo p q lo hi - kappaZero hi) 0 *
        (1 - cellKappaOneHi p q lo hi * coverDepth hi (meanDil p q hi) / 2))
        (cellKappaOneLo p q lo hi * (1 - cellKappaOneHi p q lo hi) *
          coverDepth lo (meanDil p q lo) / 2)
      = cellKappaTwoLo p q lo hi from rfl] at h
  have hk2nn : 0 ≤ cellKappaTwoLo p q lo hi :=
    cellKappaTwoLo_nonneg hlo.le hlo0 hlohi hq hule huhi
  have hgain : FOK (fcellGain bL cL pF qF loF hiF) (cellGain p q lo hi) := by
    have h := hk2.div (fracOne.add hk2) (by intro hc; linarith)
    rwa [show cellKappaTwoLo p q lo hi / (1 + cellKappaTwoLo p q lo hi)
      = cellGain p q lo hi from rfl] at h
  -- the two weights
  have hW : FOK (fmeanW bL cL loF) (meanW (meanShift q) (meanWeight p) lo) :=
    fmeanW_ok hbF hcF hloF hWlo
  have hCap : FOK (fmeanCap bL cL hiF) (meanCap (meanShift q) (meanWeight p) hi) :=
    fmeanCap_ok hbF hcF hhiF hn4hi hn4hi2 hWhi
  have h := ((hW.add hCap).div fracTwo two_ne_zero).min
    ((hW.mul hgain).add (hCap.mul (fracOne.sub hgain)))
  rwa [show min ((meanW (meanShift q) (meanWeight p) lo
        + meanCap (meanShift q) (meanWeight p) hi) / 2)
      (meanW (meanShift q) (meanWeight p) lo * cellGain p q lo hi
        + meanCap (meanShift q) (meanWeight p) hi * (1 - cellGain p q lo hi))
    = cellLower p q lo hi from rfl] at h

end Transfer

section Grid

variable {x0 step xend : ℤ}

/-- The right endpoint of cell `i`, in units of `10⁻⁶`. -/
def gridPt (x0 step xend : ℤ) (i : ℕ) : ℤ := min (x0 + step * i) xend

/-- The right endpoint of cell `i` as a real number. -/
noncomputable def gridR (x0 step xend : ℤ) (i : ℕ) : ℝ :=
  ((gridPt x0 step xend i : ℤ) : ℝ) / 1000000

/-- The floor of a scaled fraction. -/
def fracFloor (a : Frac) (scale : ℤ) : ℤ := a.1 * scale / a.2

/-- The exact contribution of cell `i`: the cell constant times the cell length. -/
def cellContrib (bL cL pF qF : Frac) (x0 step xend : ℤ) (i : ℕ) : Frac :=
  fracMul
    (fcellLower bL cL pF qF (gridPt x0 step xend i, 1000000)
      (gridPt x0 step xend (i + 1), 1000000))
    (gridPt x0 step xend (i + 1) - gridPt x0 step xend i, 1000000)

/-- The floored contribution of cell `i`, in units of `1 / scale`. -/
def cellUnits (bL cL pF qF : Frac) (x0 step xend scale : ℤ) (i : ℕ) : ℤ :=
  fracFloor (cellContrib bL cL pF qF x0 step xend i) scale

/-- The sum of the contributions of `n` cells starting at index `s`. -/
def cellUnitSum (bL cL pF qF : Frac) (x0 step xend scale : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, s =>
      cellUnits bL cL pF qF x0 step xend scale s
        + cellUnitSum bL cL pF qF x0 step xend scale n (s + 1)

theorem gridPt_mono (hstep : 0 ≤ step) (i : ℕ) :
    gridPt x0 step xend i ≤ gridPt x0 step xend (i + 1) := by
  unfold gridPt
  refine min_le_min ?_ le_rfl
  push_cast
  nlinarith

theorem gridPt_le (i : ℕ) : gridPt x0 step xend i ≤ xend := min_le_right _ _

theorem le_gridPt (hstep : 0 ≤ step) (hx : x0 ≤ xend) (i : ℕ) :
    x0 ≤ gridPt x0 step xend i := by
  refine le_min ?_ hx
  have : (0 : ℤ) ≤ step * i := mul_nonneg hstep (Int.natCast_nonneg i)
  linarith

theorem gridR_mono (hstep : 0 ≤ step) (i : ℕ) :
    gridR x0 step xend i ≤ gridR x0 step xend (i + 1) := by
  unfold gridR
  have h : ((gridPt x0 step xend i : ℤ) : ℝ) ≤ ((gridPt x0 step xend (i + 1) : ℤ) : ℝ) := by
    exact_mod_cast gridPt_mono hstep i
  gcongr

theorem gridR_le (i : ℕ) : gridR x0 step xend i ≤ (xend : ℝ) / 1000000 := by
  unfold gridR
  have h : ((gridPt x0 step xend i : ℤ) : ℝ) ≤ (xend : ℝ) := by exact_mod_cast gridPt_le i
  gcongr

theorem le_gridR (hstep : 0 ≤ step) (hx : x0 ≤ xend) (i : ℕ) :
    (x0 : ℝ) / 1000000 ≤ gridR x0 step xend i := by
  unfold gridR
  have h : ((x0 : ℤ) : ℝ) ≤ ((gridPt x0 step xend i : ℤ) : ℝ) := by
    exact_mod_cast le_gridPt hstep hx i
  gcongr

theorem gridR_zero (hx : x0 ≤ xend) : gridR x0 step xend 0 = (x0 : ℝ) / 1000000 := by
  unfold gridR gridPt
  norm_num [min_eq_left hx]

theorem gridR_of_end {N : ℕ} (hend : xend ≤ x0 + step * N) :
    gridR x0 step xend N = (xend : ℝ) / 1000000 := by
  unfold gridR gridPt
  rw [min_eq_right hend]

theorem cellUnitSum_eq_sum (bL cL pF qF : Frac) (scale : ℤ) :
    ∀ (n s : ℕ), cellUnitSum bL cL pF qF x0 step xend scale n s
      = ∑ i ∈ Finset.range n, cellUnits bL cL pF qF x0 step xend scale (s + i) := by
  intro n
  induction n with
  | zero => intro s; simp [cellUnitSum]
  | succ m ih =>
    intro s
    rw [show cellUnitSum bL cL pF qF x0 step xend scale (m + 1) s
      = cellUnits bL cL pF qF x0 step xend scale s
        + cellUnitSum bL cL pF qF x0 step xend scale m (s + 1) from rfl,
      ih (s + 1), Finset.sum_range_succ']
    have hc : ∀ i ∈ Finset.range m, cellUnits bL cL pF qF x0 step xend scale (s + 1 + i)
        = cellUnits bL cL pF qF x0 step xend scale (s + (i + 1)) := by
      intro i _
      congr 1
      omega
    rw [Finset.sum_congr rfl hc]
    simp [add_comm]

theorem cellUnitSum_add (bL cL pF qF : Frac) (scale : ℤ) (a b s : ℕ) :
    cellUnitSum bL cL pF qF x0 step xend scale (a + b) s
      = cellUnitSum bL cL pF qF x0 step xend scale a s
        + cellUnitSum bL cL pF qF x0 step xend scale b (s + a) := by
  rw [cellUnitSum_eq_sum, cellUnitSum_eq_sum, cellUnitSum_eq_sum, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; omega

end Grid

section Quadrature

/-- The quadrature bound of §10.5: the kernel-computed integer `Q`, divided by the scale,
is a lower bound for the integral of `Φ` over `[x₀, xend]`. -/
@[blueprint "lem_quadrature_le"]
theorem quadrature_le {Φ : ℝ → ℝ} {bL cL pF qF : Frac} {p q : ℝ} {x0 step xend scale : ℤ}
    (N : ℕ) (Q : ℤ)
    (hsum : cellUnitSum bL cL pF qF x0 step xend scale N 0 = Q)
    (hstep : 0 ≤ step) (hx0 : x0 ≤ xend) (hend : xend ≤ x0 + step * N) (hscale : 0 < scale)
    (hbF : FOK bL (meanShift q)) (hcF : FOK cL (meanWeight p))
    (hpF : FOK pF p) (hqF : FOK qF q)
    (hlo34 : 3 / 4 < (x0 : ℝ) / 1000000) (hhi1 : (xend : ℝ) / 1000000 < 1)
    (hb : meanShift q ≤ 0) (hq : 0 ≤ q)
    (hule : meanDil p q ((x0 : ℝ) / 1000000) < 2 * ((x0 : ℝ) / 1000000))
    (huhi : 0 ≤ meanDil p q ((xend : ℝ) / 1000000))
    (hint : ∀ i j : ℕ, IntervalIntegrable Φ volume (gridR x0 step xend i) (gridR x0 step xend j))
    (hcell : ∀ i < N, ∀ x ∈ Icc (gridR x0 step xend i) (gridR x0 step xend (i + 1)),
      cellLower p q (gridR x0 step xend i) (gridR x0 step xend (i + 1)) ≤ Φ x) :
    (Q : ℝ) / (scale : ℝ) ≤ ∫ x in ((x0 : ℝ) / 1000000)..((xend : ℝ) / 1000000), Φ x := by
  have hscaleR : (0 : ℝ) < (scale : ℝ) := Int.cast_pos.mpr hscale
  set w : ℕ → ℝ := fun i ↦ ((cellUnits bL cL pF qF x0 step xend scale i : ℤ) : ℝ) / (scale : ℝ)
    with hwdef
  -- each cell contributes at least its floored units
  have hle : ∀ i < N, w i ≤ ∫ x in (gridR x0 step xend i)..(gridR x0 step xend (i + 1)), Φ x := by
    intro i hi
    have hlo : 3 / 4 < gridR x0 step xend i := lt_of_lt_of_le hlo34 (le_gridR hstep hx0 i)
    have hhi : gridR x0 step xend (i + 1) < 1 := lt_of_le_of_lt (gridR_le (i + 1)) hhi1
    have hmono : gridR x0 step xend i ≤ gridR x0 step xend (i + 1) := gridR_mono hstep i
    have hlo0 : (0 : ℝ) < gridR x0 step xend i := by linarith
    have hulei : meanDil p q (gridR x0 step xend i) < 2 * gridR x0 step xend i := by
      have h1 : meanDil p q (gridR x0 step xend i) ≤ meanDil p q ((x0 : ℝ) / 1000000) := by
        unfold meanDil
        nlinarith [le_gridR hstep hx0 i]
      nlinarith [le_gridR hstep hx0 i]
    have huhii : 0 ≤ meanDil p q (gridR x0 step xend (i + 1)) := by
      have h1 : meanDil p q ((xend : ℝ) / 1000000) ≤ meanDil p q (gridR x0 step xend (i + 1)) := by
        unfold meanDil
        nlinarith [gridR_le (xend := xend) (x0 := x0) (step := step) (i + 1)]
      linarith
    have hok : FOK (cellContrib bL cL pF qF x0 step xend i)
        (cellLower p q (gridR x0 step xend i) (gridR x0 step xend (i + 1))
          * (gridR x0 step xend (i + 1) - gridR x0 step xend i)) := by
      refine (fcellLower_ok hbF hcF hpF hqF (FOK.lit (n := gridPt x0 step xend i) (by norm_num))
        (FOK.lit (n := gridPt x0 step xend (i + 1)) (by norm_num))
        hlo hmono hhi hb hq hulei huhii).mul ?_
      refine ⟨by norm_num, ?_⟩
      unfold fracVal gridR
      push_cast
      ring
    have h1 : w i ≤ cellLower p q (gridR x0 step xend i) (gridR x0 step xend (i + 1))
        * (gridR x0 step xend (i + 1) - gridR x0 step xend i) := hok.floor_le' hscale
    refine le_trans h1 ?_
    exact cell_integral_lower hmono (hint i (i + 1)) (hcell i hi)
  -- add the cells up
  have hsumw : ∑ i ∈ Finset.range N, w i = (Q : ℝ) / (scale : ℝ) := by
    rw [hwdef]
    rw [← Finset.sum_div, ← Int.cast_sum]
    congr 2
    rw [← hsum, cellUnitSum_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
  have hfin := sum_cell_le_integral (gridR x0 step xend) w N hint hle
  rw [hsumw, gridR_zero hx0, gridR_of_end hend] at hfin
  exact hfin

end Quadrature

end PartitionParityEtaPowers.Exponents
