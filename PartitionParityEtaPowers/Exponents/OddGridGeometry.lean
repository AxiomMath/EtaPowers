/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Log
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects

/-! # Parameter bounds for the odd grid

The scale estimates are independent of the sieve and the row counts. The lower constants
and the cutoff threshold are chosen before the index of the grid is selected.
-/

public section

open Filter Real

namespace PartitionParityEtaPowers.Exponents

/-- The largest natural power of four at or below a real cutoff, when the cutoff is at least one.
Used in `eq:grid-odd`. -/
noncomputable def powerOfFourBelow (Y : ℝ) : ℕ := 4 ^ (Int.log 4 Y).toNat

/-- The selected power of four fits the cutoff with loss strictly less than a factor of four.
Used in `eq:grid-odd`. -/
theorem powerOfFourBelow_spec {Y : ℝ} (hY : 1 ≤ Y) :
    IsGreatest {B : ℕ | IsPowerOfFour B ∧ (B : ℝ) ≤ Y} (powerOfFourBelow Y) ∧
      Y / 4 < (powerOfFourBelow Y : ℝ) := by
  let k := Int.log 4 Y
  have hbase : 1 < (4 : ℕ) := by decide
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hk : 0 ≤ k := (Int.zpow_le_iff_le_log hbase hY₀).mp (by simpa using hY)
  have hB : ((powerOfFourBelow Y : ℕ) : ℝ) = (4 : ℝ) ^ k := by
    rw [← Int.toNat_of_nonneg hk, zpow_natCast]
    simp [powerOfFourBelow, k]
  refine ⟨⟨⟨⟨k.toNat, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hB]
    exact Int.zpow_log_le_self hbase hY₀
  · rintro B ⟨⟨j, rfl⟩, hj⟩
    have hj' : (j : ℤ) ≤ k := (Int.zpow_le_iff_le_log hbase hY₀).mp (by
      simpa only [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using hj)
    exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 4) (by omega)
  · have h := Int.lt_zpow_succ_log_self (R := ℝ) hbase Y
    change Y < (4 : ℝ) ^ (k + 1) at h
    rw [zpow_add_one₀ (by norm_num), ← hB] at h
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr h

/-- The exponents for the sieve and the positive gap above the square-root error.
Used in `eq:grid-odd`. -/
theorem oddGridExponentBounds (ρ : ℝ) (hρ : 3 / 4 < ρ) (hρ' : ρ < 5 / 6)
    {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : Monotone v) (hstart : 3 - 2 * ρ ≤ v 0)
    (hend : v (Fin.last m) = 2 * ρ) (i : Fin (m + 1)) :
    let x := ρ - 1 / 2
    let b := (v i - 1) / 2
    1 / 4 < x ∧ x < 1 / 3 ∧ 1 / 2 - x ≤ b ∧ b ≤ x ∧
      1 / 12 < gridOddHeight ρ v i - (1 - x) / 2 := by
  have hi₀ := hstart.trans (hv (Fin.zero_le i))
  have hi₁ := (hv (Fin.le_last i)).trans_eq hend
  have hh : 5 / 4 - ρ ≤ gridOddHeight ρ v i := by
    unfold gridOddHeight
    split
    · rfl
    · unfold gridHeight
      let j : Fin (m + 1) := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
      have h := hstart.trans (hv (Fin.zero_le j))
      change 5 / 4 - ρ ≤ (v j + 2 - 2 * ρ) / 4
      linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem sq_rpow {Z : ℝ} (hZ : 0 < Z) (a : ℝ) : (Z ^ a) ^ 2 = Z ^ (2 * a) := by
  rw [pow_two, ← rpow_add hZ, two_mul]

/-- Uniform parameter geometry for the odd grid. The estimate with exponent `3` supplies the
size hypothesis for the opposite-fiber bound, while the stronger estimate at `v i` keeps the
output within its designated cutoff. Used in `eq:grid-odd`. -/
theorem oddGridGeometry (ρ : ℝ) (hρ : 3 / 4 < ρ) (hρ' : ρ < 5 / 6)
    {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : Monotone v) (hstart : 3 - 2 * ρ ≤ v 0)
    (hend : v (Fin.last m) = 2 * ρ) :
    ∃ c > (0 : ℝ), ∃ Z₀ ≥ (2 : ℝ), ∀ Z ≥ Z₀, ∀ i : Fin (m + 1),
      let x := ρ - 1 / 2
      let P := Z ^ x
      let S := rowInputScale 1 Z x
      let U := S / (4 : ℝ) ^ (m - i.val)
      let b := (v i - 1) / 2
      let B := powerOfFourBelow (Z ^ b)
      let W := √((B : ℝ) * U)
      1 / 2 - x ≤ b ∧ b ≤ x ∧
        IsGreatest {B' : ℕ | IsPowerOfFour B' ∧ (B' : ℝ) ≤ Z ^ b} B ∧
        16 ≤ B ∧ (∃ k : ℕ, B = 2 ^ k) ∧ Z ^ b / 4 < (B : ℝ) ∧ (B : ℝ) ≤ Z ^ b ∧ Z ^ b ≤ P ∧
        ((4 : ℝ) ^ m)⁻¹ * S ≤ U ∧ U ≤ S ∧ c * Z ^ gridHeight ρ (v i) ≤ W ∧
        1 / 12 < gridOddHeight ρ v i - (1 - x) / 2 ∧
        c * Z ^ (v i / 2) ≤ P * W / √(P / B) ∧
        (B : ℝ) * U / 2 * (2 * B * P) ≤ Z ^ (v i) ∧ Z ^ (v i) ≤ Z ^ (3 : ℝ) := by
  let a := ((4 : ℝ) ^ m)⁻¹
  let c := a / 64
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₂ : c ^ 2 ≤ a / 64 := by
    rw [pow_two]
    exact mul_le_of_le_one_left hc.le (by dsimp [c]; linarith)
  have hpow : ∀ᶠ Z : ℝ in atTop, (16 : ℝ) ≤ Z ^ (1 / 2 - (ρ - 1 / 2)) :=
    (tendsto_rpow_atTop (by linarith : 0 < (1 / 2 - (ρ - 1 / 2)))).eventually_ge_atTop 16
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp (hpow.and (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c, hc, Z₁, (hZ₁ Z₁ le_rfl).2, fun Z hZ i ↦ ?_⟩
  let x := ρ - 1 / 2
  let P := Z ^ x
  let S := rowInputScale 1 Z x
  let U := S / (4 : ℝ) ^ (m - i.val)
  let b := (v i - 1) / 2
  let B := powerOfFourBelow (Z ^ b)
  let W := √((B : ℝ) * U)
  obtain ⟨_, _, hb₀, hb₁, hgap⟩ := oddGridExponentBounds ρ hρ hρ' v hv hstart hend i
  have hZ₂ := (hZ₁ Z hZ).2
  have hZge : 1 ≤ Z := by linarith
  have hZpos := zero_lt_one.trans_le hZge
  have hP : 0 < P := rpow_pos_of_pos hZpos _
  have hbig : (16 : ℝ) ≤ Z ^ b := (hZ₁ Z hZ).1.trans (rpow_le_rpow_of_exponent_le hZge hb₀)
  have hbP : Z ^ b ≤ P := rpow_le_rpow_of_exponent_le hZge hb₁
  obtain ⟨hBmax, hBl⟩ := powerOfFourBelow_spec (show 1 ≤ Z ^ b by linarith)
  have hB₁ : (B : ℝ) ≤ Z ^ b := hBmax.1.2
  have hB₁₆ : 16 ≤ B := hBmax.2 (show 16 ∈ {B' : ℕ | IsPowerOfFour B' ∧ (B' : ℝ) ≤ Z ^ b} from
    ⟨⟨2, by decide⟩, by exact_mod_cast hbig⟩)
  have hB₀ : 0 < (B : ℝ) := hBl.trans' (by positivity)
  have hB₂ : ∃ k : ℕ, B = 2 ^ k := by
    obtain ⟨k, hk⟩ := hBmax.1.1
    exact ⟨2 * k, by rw [pow_mul]; exact hk⟩
  have hSdef : S = Z / (4 * P) := by simp only [S, rowInputScale, mul_one, P, rowPrimeScale]
  have hS_eq : S = Z ^ (1 - x) / 4 := by
    rw [hSdef, rpow_sub hZpos, rpow_one, div_div, mul_comm P]
  have hS : 0 < S := by rw [hS_eq]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have haU : a * S ≤ U := by
    change ((4 : ℝ) ^ m)⁻¹ * S ≤ S / (4 : ℝ) ^ (m - i.val)
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hS.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.sub_le _ _))
  have hUS : U ≤ S := div_le_self hS.le (one_le_pow₀ (by norm_num))
  have hPS : P * S = Z / 4 := by
    rw [hSdef]
    field_simp
  have hPU₀ : a * Z / 4 ≤ P * U := calc
    _ = P * (a * S) := by rw [mul_div_assoc, ← hPS]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left haU hP.le
  have hPU₁ : P * U ≤ Z / 4 := hPS ▸ mul_le_mul_of_nonneg_left hUS hP.le
  have hBU : (a / 16) * Z ^ (b + 1 - x) ≤ (B : ℝ) * U := calc
    _ = (Z ^ b / 4) * (a * S) := by
      rw [hS_eq, show b + 1 - x = b + (1 - x) by ring, rpow_add hZpos]
      ring
    _ ≤ _ := mul_le_mul hBl.le haU (by positivity) hB₀.le
  have hheight : 2 * gridHeight ρ (v i) = b + 1 - x := by dsimp [gridHeight, b, x]; ring
  have hW : c * Z ^ gridHeight ρ (v i) ≤ W := by
    apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow, sq_rpow hZpos, hheight]
    exact (mul_le_mul_of_nonneg_right (hc₂.trans (by linarith)) (by positivity)).trans hBU
  have hv_eq : 2 * b + 1 = v i := by dsimp [b]; ring
  have htotal : (Z ^ b) ^ 2 * Z = Z ^ (v i) := by
    rw [sq_rpow hZpos, ← hv_eq, rpow_add hZpos, rpow_one]
  have hpref : c * Z ^ (v i / 2) ≤ P * W / √(P / B) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hsquare : (P * W / √(P / B)) ^ 2 = (B : ℝ) ^ 2 * (P * U) := by
      rw [div_pow, mul_pow, show W ^ 2 = (B : ℝ) * U from sq_sqrt (by positivity),
        sq_sqrt (by positivity)]
      field_simp
    rw [mul_pow, sq_rpow hZpos, show 2 * (v i / 2) = v i by ring, hsquare]
    calc
      _ ≤ (a / 64) * Z ^ (v i) := mul_le_mul_of_nonneg_right hc₂ (by positivity)
      _ = (Z ^ b / 4) ^ 2 * (a * Z / 4) := by rw [← htotal]; ring
      _ ≤ _ := mul_le_mul ((sq_le_sq₀ (by positivity) hB₀.le).mpr hBl.le)
        hPU₀ (by positivity) (sq_nonneg _)
  have hproduct : (B : ℝ) * U / 2 * (2 * B * P) ≤ Z ^ (v i) := calc
    _ = (B : ℝ) ^ 2 * (P * U) := by ring
    _ ≤ (Z ^ b) ^ 2 * (Z / 4) := mul_le_mul
      ((sq_le_sq₀ hB₀.le (by positivity)).mpr hB₁) hPU₁ (by positivity) (sq_nonneg _)
    _ = Z ^ (v i) / 4 := by rw [← htotal]; ring
    _ ≤ _ := by linarith [rpow_nonneg hZpos.le (v i)]
  have hK : Z ^ (v i) ≤ Z ^ (3 : ℝ) := by
    apply rpow_le_rpow_of_exponent_le hZge
    linarith [(hv (Fin.le_last i)).trans_eq hend]
  exact ⟨hb₀, hb₁, hBmax, hB₁₆, hB₂, hBl, hB₁, hbP, haU, hUS, hW, hgap, hpref, hproduct, hK⟩

end PartitionParityEtaPowers.Exponents
