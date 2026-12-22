/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Order.OrderClosed

/-! # Parameter scales and error absorption for the mean sieve -/

public section

open Filter Real
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

private theorem sieve_sqrt_mul_rpow {Z k : ℝ} (hZ : 0 ≤ Z) (hk : 0 ≤ k) (r : ℝ) :
    sqrt (k * Z ^ r) = sqrt k * Z ^ (r / 2) := by
  rw [sqrt_mul hk, sqrt_eq_rpow (Z ^ r), ← rpow_mul hZ]
  ring_nf

/-- The power bounds on the two square-root scales of `lem:mean-sieve`. -/
theorem sieveScaleComparisons {Z x δ U : ℝ} {B : ℕ} (hZ : 1 ≤ Z) (hx : x ≤ 1 / 3)
    (hδ : 0 < δ) (hδ' : δ ≤ 2 / 3 - 2 * x)
    (hU : Z ^ (-δ) * rowInputScale 1 Z x ≤ U) (hBlo : Z ^ (1 / 2 - x) / 4 ≤ (B : ℝ))
    (hBhi : (B : ℝ) ≤ Z ^ x) :
    let P := rowPrimeScale Z x
    let W := sqrt ((B : ℝ) * U)
    let V := sqrt (2 * (B : ℝ) * P)
    0 < U ∧ sqrt (1 / 2) * Z ^ (1 / 4 : ℝ) ≤ V ∧
      V ≤ sqrt 2 * Z ^ (1 / 3 : ℝ) ∧ sqrt (1 / 8) * V * Z ^ (1 / 6 : ℝ) ≤ W := by
  let P := rowPrimeScale Z x
  let W := sqrt ((B : ℝ) * U)
  let V := sqrt (2 * (B : ℝ) * P)
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hP : 0 < P := rpow_pos_of_pos hZpos _
  have hB : 0 ≤ (B : ℝ) := Nat.cast_nonneg' _
  have hS : rowInputScale 1 Z x = Z ^ (1 - x) / 4 := by
    rw [rowInputScale, mul_one, rowPrimeScale, rpow_sub hZpos, rpow_one, div_div, mul_comm (4 : ℝ)]
  have hposU : 0 < U := by
    rw [hS] at hU
    exact (mul_pos (rpow_pos_of_pos hZpos _)
      (div_pos (rpow_pos_of_pos hZpos _) (by norm_num))).trans_le hU
  have hpow (k c : ℝ) : 2 * (k * Z ^ c) * P = (2 * k) * Z ^ (c + x) := by
    rw [rpow_add hZpos]
    unfold P rowPrimeScale
    ring
  change 0 < U ∧ _ ≤ V ∧ V ≤ _ ∧ _ ≤ W
  refine ⟨hposU, ?_, ?_, ?_⟩
  · calc
      _ = sqrt (2 * (1 / 4)) * Z ^ (((1 / 2 - x) + x) / 2) := by norm_num
      _ = sqrt (2 * ((1 / 4) * Z ^ (1 / 2 - x)) * P) := by
        rw [hpow, sieve_sqrt_mul_rpow hZpos.le (by positivity)]
      _ ≤ V := sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hBlo]) (by norm_num)) hP.le)
  · calc
      V ≤ sqrt (2 * (1 * Z ^ x) * P) := sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hBhi]) (by norm_num)) hP.le)
      _ = sqrt (2 * 1) * Z ^ ((x + x) / 2) := by
        rw [hpow, sieve_sqrt_mul_rpow hZpos.le (by positivity)]
      _ = sqrt 2 * Z ^ x := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hZ (by linarith only [hx])) (sqrt_nonneg _)
  · calc
      _ ≤ sqrt (1 / 8) * V * Z ^ ((1 - 2 * x - δ) / 2) := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hZ (by linarith only [hδ'])) (by positivity)
      _ = sqrt ((1 / 8 * (2 * B * P)) * Z ^ (1 - 2 * x - δ)) := by
        rw [sieve_sqrt_mul_rpow hZpos.le (by positivity),
          sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / 8)]
      _ = sqrt ((B : ℝ) * (Z ^ (-δ) * rowInputScale 1 Z x)) := by
        congr 1
        rw [hS]
        calc
          _ = ((B : ℝ) / 4) * (Z ^ x * Z ^ (1 - 2 * x - δ)) := by unfold P rowPrimeScale; ring
          _ = ((B : ℝ) / 4) * (Z ^ (-δ) * Z ^ (1 - x)) := by
            rw [← rpow_add hZpos, ← rpow_add hZpos]
            ring_nf
          _ = _ := by ring
      _ ≤ W := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hU hB)

private theorem sieve_level_upper {Z V A : ℝ} (hZ : 1 ≤ Z) (hV : 0 < V) (hA : 0 ≤ A)
    (hVA : V ≤ A * Z ^ (1 / 3 : ℝ)) :
    (V * Z ^ (1 / 96 : ℝ)) ^ (9 / 8 : ℝ) ≤ A ^ (1 / 8 : ℝ) * V * Z ^ (1 / 16 : ℝ) := by
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hsmall : V ^ (1 / 8 : ℝ) ≤ A ^ (1 / 8 : ℝ) * Z ^ (1 / 24 : ℝ) := calc
    _ ≤ (A * Z ^ (1 / 3 : ℝ)) ^ (1 / 8 : ℝ) := rpow_le_rpow hV.le hVA (by norm_num)
    _ = _ := by
      rw [mul_rpow hA (rpow_nonneg hZpos.le _), ← rpow_mul hZpos.le]
      norm_num
  calc
    _ = V ^ (1 / 8 : ℝ) * V * Z ^ (9 / 768 : ℝ) := by
      rw [mul_rpow hV.le (rpow_nonneg hZpos.le _), ← rpow_mul hZpos.le,
        show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, rpow_add hV, rpow_one]
      norm_num
    _ ≤ (A ^ (1 / 8 : ℝ) * Z ^ (1 / 24 : ℝ)) * V * Z ^ (9 / 768 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hV.le) (rpow_nonneg hZpos.le _)
    _ = A ^ (1 / 8 : ℝ) * V * Z ^ (41 / 768 : ℝ) := by
      rw [mul_right_comm (A ^ (1 / 8 : ℝ)), mul_assoc, ← rpow_add hZpos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hZ (by norm_num)) (by positivity)

private theorem eventually_le_sieve_power {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (M : ℝ) :
    ∀ᶠ Z : ℝ in atTop, M ≤ k * Z ^ r :=
  ((tendsto_rpow_atTop hr).const_mul_atTop hk).eventually_ge_atTop M

private theorem eventually_sieve_log_ratio_le (n : ℕ) {r : ℝ} (hr : 0 < r) (K : ℝ)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ Z : ℝ in atTop, K * ((log Z) ^ n / Z ^ r) ≤ c := by
  have ht : Tendsto (fun Z : ℝ ↦ (log Z) ^ n / Z ^ r) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using (isLittleO_log_rpow_rpow_atTop (n : ℝ) hr).tendsto_div_nhds_zero
  have ht' : Tendsto (fun Z : ℝ ↦ K * ((log Z) ^ n / Z ^ r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul K
  exact (ht'.eventually_lt_const hc).mono fun _ h ↦ h.le

/-- A power of the logarithm is eventually dominated by any positive power of `Z`.  This is
what lets the window `S/(log Z)^{C₄} ≤ U ≤ S` of the revised `lem:mean-sieve` be read as a
power window, so the geometry can be stated with absolute constants. -/
theorem eventually_mul_log_rpow_le_rpow {C₄ δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ Z : ℝ in atTop, K * (Real.log Z) ^ C₄ ≤ Z ^ δ := by
  have ht : Filter.Tendsto (fun Z : ℝ ↦ K * ((Real.log Z) ^ C₄ / Z ^ δ)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop C₄ hδ).tendsto_div_nhds_zero).const_mul K
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    eventually_gt_atTop (0 : ℝ)] with Z hlt hZ
  have hZd : (0 : ℝ) < Z ^ δ := rpow_pos_of_pos hZ _
  have he : K * (Real.log Z) ^ C₄ = (K * ((Real.log Z) ^ C₄ / Z ^ δ)) * Z ^ δ := by
    field_simp
  rw [he]
  calc (K * ((Real.log Z) ^ C₄ / Z ^ δ)) * Z ^ δ ≤ 1 * Z ^ δ :=
        mul_le_mul_of_nonneg_right hlt.le hZd.le
    _ = Z ^ δ := one_mul _

private theorem sieve_level_error {Z Q W C c : ℝ} (hZ : 1 < Z) (hQ : 0 ≤ Q) (hc : 0 ≤ c)
    (hlevel : Q * Z ^ (1 / 12 : ℝ) ≤ W)
    (hsmall : C * ((log Z) ^ 4 / Z ^ (1 / 48 : ℝ)) ≤ c) :
    C * Z ^ (1 / 16 : ℝ) * Q * (log Z) ^ 2 ≤ c * W / (log Z) ^ 2 := by
  have hZpos : 0 < Z := zero_lt_one.trans hZ
  have hpow : Z ^ (1 / 16 : ℝ) = Z ^ (1 / 12 : ℝ) / Z ^ (1 / 48 : ℝ) := by
    rw [← rpow_sub hZpos]
    norm_num
  apply (le_div_iff₀ (pow_pos (log_pos hZ) _)).mpr
  calc
    _ = (C * ((log Z) ^ 4 / Z ^ (1 / 48 : ℝ))) * (Q * Z ^ (1 / 12 : ℝ)) := by rw [hpow]; ring
    _ ≤ c * (Q * Z ^ (1 / 12 : ℝ)) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hlevel hc

private theorem sieve_large_prime_error {Z W V k C c : ℝ} (hZ : 1 < Z) (hW : 0 ≤ W)
    (hV : 0 < V) (hk : 0 < k) (hC : 0 ≤ C) (hWV : k * V * Z ^ (1 / 6 : ℝ) ≤ W)
    (hsmall : (C * (1 + 1 / k)) * ((log Z) ^ 2 / Z ^ (1 / 96 : ℝ)) ≤ c) :
    C * V * (W / (V * Z ^ (1 / 96 : ℝ)) + 1) ≤ c * W / (log Z) ^ 2 := by
  let R := Z ^ (1 / 96 : ℝ)
  have hR : 0 < R := rpow_pos_of_pos (zero_lt_one.trans hZ) _
  have hVdiv : V ≤ W / (k * R) := (le_div_iff₀ (mul_pos hk hR)).mpr (calc
    _ = k * V * R := by ring
    _ ≤ k * V * Z ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hZ.le (by norm_num)) (mul_nonneg hk.le hV.le)
    _ ≤ _ := hWV)
  have hcancel : V * (W / (V * R)) = W / R := by
    rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hV.ne']
  calc
    _ = C * (W / R + V) := by rw [mul_assoc, mul_add, hcancel, mul_one]
    _ ≤ C * (W / R + W / (k * R)) := mul_le_mul_of_nonneg_left (add_le_add_right hVdiv _) hC
    _ = C * (1 + 1 / k) * (W / R) := by rw [← div_div]; ring
    _ ≤ c * W / (log Z) ^ 2 := by
      apply (le_div_iff₀ (pow_pos (log_pos hZ) _)).mpr
      calc
        _ = (C * (1 + 1 / k) * ((log Z) ^ 2 / R)) * W := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hW

/-- Uniform scale bounds and error absorption for `lem:mean-sieve`. The threshold on `Z`
is independent of the admissible `U` and `B`. The lower bounds `M ≤ V` and `V ≤ W` express
uniform divergence of both square-root scales. Neither an upper bound on `U` nor a
power-of-four assumption on `B` is needed for these estimates. -/
theorem sieveGeometry {x δ θ C c N : ℝ} (hx : x ≤ 1 / 3) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 / 3 - 2 * x)
    (hθ : θ < 1 / 10) (hC : 0 < C) (hc : 0 < c)
    (hN : 1 ≤ N) (M : ℝ) : ∀ᶠ Z : ℝ in atTop, 1 < Z ∧
      ∀ (U : ℝ) (B : ℕ), Z ^ (-δ) * rowInputScale 1 Z x ≤ U →
        Z ^ (1 / 2 - x) / 4 ≤ (B : ℝ) → (B : ℝ) ≤ Z ^ x →
        let P := rowPrimeScale Z x
        let W := sqrt ((B : ℝ) * U)
        let V := sqrt (2 * (B : ℝ) * P)
        let z := V * Z ^ (1 / 96 : ℝ)
        let Q := z ^ (9 / 8 : ℝ)
        0 < U ∧ 16 ≤ B ∧ 0 < V ∧ M ≤ V ∧ V ≤ W ∧ V < z ∧ Z ^ θ < z ∧ z ≤ Z ∧
          Q * Z ^ (1 / 12 : ℝ) ≤ W / N ∧
          C * Z ^ (1 / 16 : ℝ) * Q * (log Z) ^ 2 ≤ c * W / (log Z) ^ 2 ∧
          C * V * (W / z + 1) ≤ c * W / (log Z) ^ 2 := by
  let A := sqrt 2
  let D := sqrt (1 / 2)
  let k := sqrt (1 / 8)
  let K := A ^ (1 / 8 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hhalf : 0 < 1 / 2 - x := by linarith only [hx]
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_le_sieve_power (show (0 : ℝ) < 1 / 4 by norm_num) hhalf 16,
    eventually_le_sieve_power hD (by norm_num : (0 : ℝ) < 1 / 4) M,
    eventually_le_sieve_power hD (by norm_num : (0 : ℝ) < 1 / 8) 1,
    eventually_le_sieve_power hk (by norm_num : (0 : ℝ) < 1 / 6) 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop A,
    eventually_le_sieve_power hk (by norm_num : (0 : ℝ) < 1 / 48) (N * K),
    eventually_sieve_log_ratio_le 4 (by norm_num : (0 : ℝ) < 1 / 48) C hc,
    eventually_sieve_log_ratio_le 2 (by norm_num : (0 : ℝ) < 1 / 96) (C * (1 + 1 / k)) hc]
    with Z hZ h16 hM hDgrow hkgrow hAgrow hKgrow hlog4 hlog2
  refine ⟨hZ, fun U B hU hBlo hBhi ↦ ?_⟩
  let P := rowPrimeScale Z x
  let W := sqrt ((B : ℝ) * U)
  let V := sqrt (2 * (B : ℝ) * P)
  let z := V * Z ^ (1 / 96 : ℝ)
  let Q := z ^ (9 / 8 : ℝ)
  have hZpos : 0 < Z := zero_lt_one.trans hZ
  obtain ⟨hUpos, hVlo, hVhi, hW⟩ := sieveScaleComparisons hZ.le hx hδ hδ' hU hBlo hBhi
  have hV : 0 < V := (mul_pos hD (rpow_pos_of_pos hZpos _)).trans_le hVlo
  have hVW : V ≤ W := calc
    V = 1 * V := (one_mul _).symm
    _ ≤ (k * Z ^ (1 / 6 : ℝ)) * V := mul_le_mul_of_nonneg_right hkgrow hV.le
    _ ≤ W := by rwa [mul_right_comm]
  have hVz : V < z := lt_mul_of_one_lt_right hV (one_lt_rpow hZ (by norm_num))
  have hθz : Z ^ θ < z := calc
    _ < Z ^ (1 / 8 : ℝ) := rpow_lt_rpow_of_exponent_lt hZ (by linarith only [hθ])
    _ ≤ D * Z ^ (1 / 4 : ℝ) := calc
      _ ≤ (D * Z ^ (1 / 8 : ℝ)) * Z ^ (1 / 8 : ℝ) :=
        le_mul_of_one_le_left (rpow_nonneg hZpos.le _) hDgrow
      _ = _ := by rw [mul_assoc, ← rpow_add hZpos]; norm_num
    _ ≤ V := hVlo
    _ < z := hVz
  have hzZ : z ≤ Z := calc
    _ ≤ (A * Z ^ (1 / 3 : ℝ)) * Z ^ (1 / 96 : ℝ) :=
      mul_le_mul_of_nonneg_right hVhi (rpow_nonneg hZpos.le _)
    _ ≤ A * Z ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, ← rpow_add hZpos]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hZ.le (by norm_num)) hA.le
    _ ≤ Z ^ (1 / 2 : ℝ) * Z ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hAgrow (rpow_nonneg hZpos.le _)
    _ = Z := by rw [← rpow_add hZpos]; norm_num
  have hQ : Q ≤ K * V * Z ^ (1 / 16 : ℝ) := sieve_level_upper hZ.le hV hA.le hVhi
  -- The exponent `7/48` leaves `1/48` of slack in the lower bound for `W / V`.
  have hlevel : Q * Z ^ (1 / 12 : ℝ) ≤ W / N := by
    apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hN)).mpr
    calc
      _ ≤ (K * V * Z ^ (1 / 16 : ℝ)) * Z ^ (1 / 12 : ℝ) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (rpow_nonneg hZpos.le _))
          (lt_of_lt_of_le zero_lt_one hN).le
      _ = (N * K) * V * Z ^ (7 / 48 : ℝ) := by
        rw [mul_assoc (K * V), ← rpow_add hZpos]
        norm_num
        ring
      _ ≤ (k * Z ^ (1 / 48 : ℝ)) * V * Z ^ (7 / 48 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKgrow hV.le)
          (rpow_nonneg hZpos.le _)
      _ = k * V * Z ^ (1 / 6 : ℝ) := by
        rw [mul_right_comm k, mul_assoc, ← rpow_add hZpos]
        norm_num
      _ ≤ W := hW
  change 0 < U ∧ 16 ≤ B ∧ 0 < V ∧ M ≤ V ∧ V ≤ W ∧ V < z ∧ Z ^ θ < z ∧ z ≤ Z ∧
    Q * Z ^ (1 / 12 : ℝ) ≤ W / N ∧ _ ∧ _
  have hWpos : 0 < W := hV.trans_le hVW
  refine ⟨hUpos, ?_, hV, hM.trans hVlo, hVW, hVz, hθz, hzZ, hlevel, ?_, ?_⟩
  · refine_lift ?_
    have h16' : (16 : ℝ) ≤ (B : ℝ) := by
      refine le_trans ?_ hBlo
      rw [div_eq_mul_inv, mul_comm]
      simpa only [one_div, mul_comm] using h16
    exact_mod_cast h16'
  · exact sieve_level_error hZ (rpow_nonneg (hV.trans hVz).le _) hc.le
      (hlevel.trans (div_le_self hWpos.le hN)) hlog4
  · exact sieve_large_prime_error hZ hWpos.le hV hk hC.le hW hlog2

end PartitionParityEtaPowers.Exponents
