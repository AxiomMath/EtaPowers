/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents.MeanAssembly

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# The cell evaluation of §10.5

For each of the three levels `L = 1`, `L = 49/60` and `L = 0.8173` the kernel evaluates
the sum of the floored cell contributions, in chunks of 256 cells, and
`meanQuadratureBound` turns the total into a lower bound for the mean of a weak occupation
limit of the minimum rate.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open MeasureTheory Set

set_option maxRecDepth 2000000

private theorem sqrtFive_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem sqrtFive_nonneg : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5

/-- `R = (1 + √5)/4` is a fixed point of `B₀`. -/
@[blueprint "lem_mean_b_zero_fixed"]
theorem meanB₀_goldenPoint : meanB₀ ((1 + Real.sqrt 5) / 4) = (1 + Real.sqrt 5) / 4 := by
  have h5 := sqrtFive_sq
  have h5n := sqrtFive_nonneg
  have hne : (1 : ℝ) + Real.sqrt 5 ≠ 0 := by nlinarith
  unfold meanB₀
  field_simp
  nlinarith

section One

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `0` to `255` at `L = 1`. -/
private theorem chunkOne_0 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 0 = 328456419 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `256` to `511` at `L = 1`. -/
private theorem chunkOne_256 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 256 = 454602690 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `512` to `767` at `L = 1`. -/
private theorem chunkOne_512 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 512 = 573406912 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `768` to `1023` at `L = 1`. -/
private theorem chunkOne_768 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 768 = 680006635 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1024` to `1279` at `L = 1`. -/
private theorem chunkOne_1024 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 1024 = 776801118 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1280` to `1535` at `L = 1`. -/
private theorem chunkOne_1280 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 1280 = 863659594 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1536` to `1791` at `L = 1`. -/
private theorem chunkOne_1536 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 1536 = 940450220 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1792` to `2047` at `L = 1`. -/
private theorem chunkOne_1792 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 1792 = 1007040274 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2048` to `2303` at `L = 1`. -/
private theorem chunkOne_2048 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 2048 = 1063296299 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2304` to `2559` at `L = 1`. -/
private theorem chunkOne_2304 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 2304 = 1109084260 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2560` to `2815` at `L = 1`. -/
private theorem chunkOne_2560 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 2560 = 1144269647 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2816` to `3071` at `L = 1`. -/
private theorem chunkOne_2816 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 2816 = 1168717730 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `3072` to `3327` at `L = 1`. -/
private theorem chunkOne_3072 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 3072 = 1182293630 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `3328` to `3583` at `L = 1`. -/
private theorem chunkOne_3328 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 3328 = 1184862559 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `3584` to `3839` at `L = 1`. -/
private theorem chunkOne_3584 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 3584 = 1176289978 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `3840` to `4095` at `L = 1`. -/
private theorem chunkOne_3840 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 3840 = 1156441778 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `4096` to `4351` at `L = 1`. -/
private theorem chunkOne_4096 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 4096 = 1125184521 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `4352` to `4607` at `L = 1`. -/
private theorem chunkOne_4352 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      256 4352 = 1076520437 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `4608` to `4611` at `L = 1`. -/
private theorem chunkOne_4608 :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      4 4608 = 13992923 := by rfl

set_option maxHeartbeats 4000000 in
-- the chunks are added up by the kernel
/-- The total of the cell contributions at `L = 1`. -/
private theorem totalOne :
    cellUnitSum (0, 1) (5, 8) (3, 1) (2, 1) 790570 4 809016 100000000000000
      4612 0 = 17025377624 := by
  rw [
    show (4612 : ℕ) = 256 + 4356 from rfl, cellUnitSum_add,
    show (4356 : ℕ) = 256 + 4100 from rfl, cellUnitSum_add,
    show (4100 : ℕ) = 256 + 3844 from rfl, cellUnitSum_add,
    show (3844 : ℕ) = 256 + 3588 from rfl, cellUnitSum_add,
    show (3588 : ℕ) = 256 + 3332 from rfl, cellUnitSum_add,
    show (3332 : ℕ) = 256 + 3076 from rfl, cellUnitSum_add,
    show (3076 : ℕ) = 256 + 2820 from rfl, cellUnitSum_add,
    show (2820 : ℕ) = 256 + 2564 from rfl, cellUnitSum_add,
    show (2564 : ℕ) = 256 + 2308 from rfl, cellUnitSum_add,
    show (2308 : ℕ) = 256 + 2052 from rfl, cellUnitSum_add,
    show (2052 : ℕ) = 256 + 1796 from rfl, cellUnitSum_add,
    show (1796 : ℕ) = 256 + 1540 from rfl, cellUnitSum_add,
    show (1540 : ℕ) = 256 + 1284 from rfl, cellUnitSum_add,
    show (1284 : ℕ) = 256 + 1028 from rfl, cellUnitSum_add,
    show (1028 : ℕ) = 256 + 772 from rfl, cellUnitSum_add,
    show (772 : ℕ) = 256 + 516 from rfl, cellUnitSum_add,
    show (516 : ℕ) = 256 + 260 from rfl, cellUnitSum_add,
    show (260 : ℕ) = 256 + 4 from rfl, cellUnitSum_add]
  norm_num [
    chunkOne_0, chunkOne_256, chunkOne_512, chunkOne_768, chunkOne_1024, chunkOne_1280,
    chunkOne_1536, chunkOne_1792, chunkOne_2048, chunkOne_2304, chunkOne_2560, chunkOne_2816,
    chunkOne_3072, chunkOne_3328, chunkOne_3584, chunkOne_3840, chunkOne_4096, chunkOne_4352,
    chunkOne_4608]

/-- The quadrature bound of §10.5 with no hypothesis on the upper limiting exponent. -/
@[blueprint "lem_mean_bound_one"]
theorem meanBoundOne (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Icc (3 / 4 : ℝ) 1)ᶜ = 0)
    (htail1 : ∀ x ∈ Ioo (3 / 4 : ℝ) (meanRootPoint 3 2),
      1 - ν.real (Ici x) ≤ ν.real (Ici (meanLine (meanShift 2) (meanWeight 3) x)))
    (htail2 : ∀ x ∈ Icc (0.790570 : ℝ) 0.809016,
      kappaTwo x (meanDil 3 2 x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici x))
    (htail3 : ∀ x ∈ Icc (meanRootPoint 3 2) ((1 + Real.sqrt 5) / 4),
      (1 - x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici (meanB₀ x))) :
    0.790739 < ∫ s, s ∂ν := by
  have h5 := sqrtFive_sq
  have h5n := sqrtFive_nonneg
  have hc : (0 : ℝ) < meanWeight 3 := by unfold meanWeight; norm_num
  have hb : meanShift 2 ≤ (0 : ℝ) := by unfold meanShift; norm_num
  have hxL : 0 < meanRootPoint 3 2 := meanRootPoint_pos hc
  have haL : (158113883 / 200000000 : ℝ) ≤ meanRootPoint 3 2 :=
    le_meanRootPoint hc hb (by unfold meanRoot meanShift meanWeight; norm_num)
  have hxLx0 : meanRootPoint 3 2 ≤ ((790570 : ℤ) : ℝ) / 1000000 :=
    meanRootPoint_le hc (by norm_num) hb (by unfold meanRoot meanShift meanWeight; norm_num)
  have e0 : ((790570 : ℤ) : ℝ) / 1000000 = 0.790570 := by norm_num
  have e1 : ((809016 : ℤ) : ℝ) / 1000000 = 0.809016 := by norm_num
  have hB1 : meanLine (meanShift 2) (meanWeight 3) (3 / 4) = 5 / 6 := by
    unfold meanLine meanShift meanWeight; norm_num
  have hbound := meanQuadratureBound (N := 4612) (Q := 17025377624) (ν := ν)
    (p := 3) (q := 2) (aL := 158113883 / 200000000) (xL := meanRootPoint 3 2)
    (R := (1 + Real.sqrt 5) / 4) (mL := 3 / 4)
    (bL := (0, 1)) (cL := (5, 8)) (pF := (3, 1)) (qF := (2, 1))
    (x0 := 790570) (step := 4) (xend := 809016) (scale := 100000000000000)
    (hsum := totalOne)
    (hbF := ⟨by norm_num, by unfold fracVal meanShift; norm_num⟩)
    (hcF := ⟨by norm_num, by unfold fracVal meanWeight; norm_num⟩)
    (hpF := ⟨by norm_num, by unfold fracVal; norm_num⟩)
    (hqF := ⟨by norm_num, by unfold fracVal; norm_num⟩)
    (hstep := by norm_num) (hx0xe := by norm_num) (hend := by norm_num)
    (hscale := by norm_num)
    (hb := hb) (hc := hc) (hp := by norm_num) (hq := by norm_num)
    (hxL := hxL) (hroot := meanWeight_eq_meanRootPoint hc)
    (hslope18 := by unfold meanShift meanWeight; norm_num)
    (haL := haL) (hxLx0 := hxLx0)
    (hlo34 := by norm_num) (hxe := by rw [e1]; nlinarith) (hR1 := by nlinarith)
    (hule := by rw [e0]; unfold meanDil; norm_num)
    (huhi := by rw [e1]; unfold meanDil; norm_num)
    (hFx0 := by rw [e0]; unfold meanRoot meanShift meanWeight; norm_num)
    (hmL := by norm_num) (hmLxL := by linarith)
    (hxLR := by rw [e0] at hxLx0; nlinarith)
    (hsupp := hsupp)
    (hB1R := by rw [hB1]; nlinarith)
    (hB1one := by rw [hB1]; norm_num)
    (hB0one := by
      have h : (1 : ℝ) / (4 * meanRootPoint 3 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      unfold meanB₀
      linarith)
    (hB0R := meanB₀_goldenPoint)
    (htail1 := htail1)
    (htail2 := by rw [e0, e1]; exact htail2)
    (htail3 := htail3)
    (hA := by
      intro x hx
      rw [e0, e1] at hx
      obtain ⟨h1, h2⟩ := hx
      nlinarith)
  refine lt_of_lt_of_le ?_ hbound
  norm_num

end One

section FiftyNine

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `0` to `255` at `L = 49/60`. -/
private theorem chunkFiftyNine_0 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 0 = 24681963471 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `256` to `511` at `L = 49/60`. -/
private theorem chunkFiftyNine_256 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 256 = 22933999597 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `512` to `767` at `L = 49/60`. -/
private theorem chunkFiftyNine_512 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 512 = 21261739474 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `768` to `1023` at `L = 49/60`. -/
private theorem chunkFiftyNine_768 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 768 = 19661245514 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1024` to `1279` at `L = 49/60`. -/
private theorem chunkFiftyNine_1024 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 1024 = 18128881025 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1280` to `1535` at `L = 49/60`. -/
private theorem chunkFiftyNine_1280 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 1280 = 16661279194 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1536` to `1791` at `L = 49/60`. -/
private theorem chunkFiftyNine_1536 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 1536 = 15255315827 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1792` to `2047` at `L = 49/60`. -/
private theorem chunkFiftyNine_1792 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 1792 = 13908085381 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2048` to `2303` at `L = 49/60`. -/
private theorem chunkFiftyNine_2048 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      256 2048 = 12616879851 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2304` to `2527` at `L = 49/60`. -/
private theorem chunkFiftyNine_2304 :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      224 2304 = 9958028947 := by rfl

set_option maxHeartbeats 4000000 in
-- the chunks are added up by the kernel
/-- The total of the cell contributions at `L = 49/60`. -/
private theorem totalFiftyNine :
    cellUnitSum (-11, 16) (19, 16) (15, 2) (15, 2) 798907 4 809016 100000000000000
      2528 0 = 175067418281 := by
  rw [
    show (2528 : ℕ) = 256 + 2272 from rfl, cellUnitSum_add,
    show (2272 : ℕ) = 256 + 2016 from rfl, cellUnitSum_add,
    show (2016 : ℕ) = 256 + 1760 from rfl, cellUnitSum_add,
    show (1760 : ℕ) = 256 + 1504 from rfl, cellUnitSum_add,
    show (1504 : ℕ) = 256 + 1248 from rfl, cellUnitSum_add,
    show (1248 : ℕ) = 256 + 992 from rfl, cellUnitSum_add,
    show (992 : ℕ) = 256 + 736 from rfl, cellUnitSum_add,
    show (736 : ℕ) = 256 + 480 from rfl, cellUnitSum_add,
    show (480 : ℕ) = 256 + 224 from rfl, cellUnitSum_add]
  norm_num [
    chunkFiftyNine_0, chunkFiftyNine_256, chunkFiftyNine_512, chunkFiftyNine_768,
    chunkFiftyNine_1024, chunkFiftyNine_1280, chunkFiftyNine_1536, chunkFiftyNine_1792,
    chunkFiftyNine_2048, chunkFiftyNine_2304]

/-- The quadrature bound of §10.5 when the upper limiting exponent is at most `49/60`. -/
@[blueprint "lem_mean_bound_fiftynine"]
theorem meanBoundFiftyNine (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Icc (15 / 19 : ℝ) 1)ᶜ = 0)
    (htail1 : ∀ x ∈ Ioo (15 / 19 : ℝ) (meanRootPoint (15 / 2) (15 / 2)),
      1 - ν.real (Ici x) ≤ ν.real (Ici (meanLine (meanShift (15 / 2)) (meanWeight (15 / 2)) x)))
    (htail2 : ∀ x ∈ Icc (0.798907 : ℝ) 0.809016,
      kappaTwo x (meanDil (15 / 2) (15 / 2) x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici x))
    (htail3 : ∀ x ∈ Icc (meanRootPoint (15 / 2) (15 / 2)) ((1 + Real.sqrt 5) / 4),
      (1 - x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici (meanB₀ x))) :
    0.800657 < ∫ s, s ∂ν := by
  have h5 := sqrtFive_sq
  have h5n := sqrtFive_nonneg
  have hc : (0 : ℝ) < meanWeight (15 / 2) := by unfold meanWeight; norm_num
  have hb : meanShift (15 / 2) ≤ (0 : ℝ) := by unfold meanShift; norm_num
  have hxL : 0 < meanRootPoint (15 / 2) (15 / 2) := meanRootPoint_pos hc
  have haL : (15978131623 / 20000000000 : ℝ) ≤ meanRootPoint (15 / 2) (15 / 2) :=
    le_meanRootPoint hc hb (by unfold meanRoot meanShift meanWeight; norm_num)
  have hxLx0 : meanRootPoint (15 / 2) (15 / 2) ≤ ((798907 : ℤ) : ℝ) / 1000000 :=
    meanRootPoint_le hc (by norm_num) hb (by unfold meanRoot meanShift meanWeight; norm_num)
  have e0 : ((798907 : ℤ) : ℝ) / 1000000 = 0.798907 := by norm_num
  have e1 : ((809016 : ℤ) : ℝ) / 1000000 = 0.809016 := by norm_num
  have hB1 : meanLine (meanShift (15 / 2)) (meanWeight (15 / 2)) (15 / 19) = 49 / 60 := by
    unfold meanLine meanShift meanWeight; norm_num
  have hbound := meanQuadratureBound (N := 2528) (Q := 175067418281) (ν := ν)
    (p := (15 / 2)) (q := (15 / 2)) (aL := 15978131623 / 20000000000)
    (xL := meanRootPoint (15 / 2) (15 / 2))
    (R := (1 + Real.sqrt 5) / 4) (mL := 15 / 19)
    (bL := (-11, 16)) (cL := (19, 16)) (pF := (15, 2)) (qF := (15, 2))
    (x0 := 798907) (step := 4) (xend := 809016) (scale := 100000000000000)
    (hsum := totalFiftyNine)
    (hbF := ⟨by norm_num, by unfold fracVal meanShift; norm_num⟩)
    (hcF := ⟨by norm_num, by unfold fracVal meanWeight; norm_num⟩)
    (hpF := ⟨by norm_num, by unfold fracVal; norm_num⟩)
    (hqF := ⟨by norm_num, by unfold fracVal; norm_num⟩)
    (hstep := by norm_num) (hx0xe := by norm_num) (hend := by norm_num)
    (hscale := by norm_num)
    (hb := hb) (hc := hc) (hp := by norm_num) (hq := by norm_num)
    (hxL := hxL) (hroot := meanWeight_eq_meanRootPoint hc)
    (hslope18 := by unfold meanShift meanWeight; norm_num)
    (haL := haL) (hxLx0 := hxLx0)
    (hlo34 := by norm_num) (hxe := by rw [e1]; nlinarith) (hR1 := by nlinarith)
    (hule := by rw [e0]; unfold meanDil; norm_num)
    (huhi := by rw [e1]; unfold meanDil; norm_num)
    (hFx0 := by rw [e0]; unfold meanRoot meanShift meanWeight; norm_num)
    (hmL := by norm_num) (hmLxL := by linarith)
    (hxLR := by rw [e0] at hxLx0; nlinarith)
    (hsupp := hsupp)
    (hB1R := by rw [hB1]; nlinarith)
    (hB1one := by rw [hB1]; norm_num)
    (hB0one := by
      have h : (1 : ℝ) / (4 * meanRootPoint (15 / 2) (15 / 2)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      unfold meanB₀
      linarith)
    (hB0R := meanB₀_goldenPoint)
    (htail1 := htail1)
    (htail2 := by rw [e0, e1]; exact htail2)
    (htail3 := htail3)
    (hA := by
      intro x hx
      rw [e0, e1] at hx
      obtain ⟨h1, h2⟩ := hx
      nlinarith)
  refine lt_of_lt_of_le ?_ hbound
  norm_num

end FiftyNine

section EightOne

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `0` to `255` at `L = 0.8173`. -/
private theorem chunkEightOne_0 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 0 = 24607002154 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `256` to `511` at `L = 0.8173`. -/
private theorem chunkEightOne_256 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 256 = 22996712088 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `512` to `767` at `L = 0.8173`. -/
private theorem chunkEightOne_512 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 512 = 21449836672 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `768` to `1023` at `L = 0.8173`. -/
private theorem chunkEightOne_768 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 768 = 19963455944 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1024` to `1279` at `L = 0.8173`. -/
private theorem chunkEightOne_1024 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 1024 = 18534854096 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1280` to `1535` at `L = 0.8173`. -/
private theorem chunkEightOne_1280 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 1280 = 17161499489 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1536` to `1791` at `L = 0.8173`. -/
private theorem chunkEightOne_1536 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 1536 = 15841027008 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `1792` to `2047` at `L = 0.8173`. -/
private theorem chunkEightOne_1792 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 1792 = 14571222354 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2048` to `2303` at `L = 0.8173`. -/
private theorem chunkEightOne_2048 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 2048 = 13350008232 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2304` to `2559` at `L = 0.8173`. -/
private theorem chunkEightOne_2304 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      256 2304 = 12175431989 := by rfl

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the exact rational arithmetic of 256 cells
/-- Cells `2560` to `2722` at `L = 0.8173`. -/
private theorem chunkEightOne_2560 :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      163 2560 = 7089085558 := by rfl

set_option maxHeartbeats 4000000 in
-- the chunks are added up by the kernel
/-- The total of the cell contributions at `L = 0.8173`. -/
private theorem totalEightOne :
    cellUnitSum (-1827, 2692) (3173, 2692) (5000, 673) (5000, 673) 798127 4 809016 100000000000000
      2723 0 = 187740135584 := by
  rw [
    show (2723 : ℕ) = 256 + 2467 from rfl, cellUnitSum_add,
    show (2467 : ℕ) = 256 + 2211 from rfl, cellUnitSum_add,
    show (2211 : ℕ) = 256 + 1955 from rfl, cellUnitSum_add,
    show (1955 : ℕ) = 256 + 1699 from rfl, cellUnitSum_add,
    show (1699 : ℕ) = 256 + 1443 from rfl, cellUnitSum_add,
    show (1443 : ℕ) = 256 + 1187 from rfl, cellUnitSum_add,
    show (1187 : ℕ) = 256 + 931 from rfl, cellUnitSum_add,
    show (931 : ℕ) = 256 + 675 from rfl, cellUnitSum_add,
    show (675 : ℕ) = 256 + 419 from rfl, cellUnitSum_add,
    show (419 : ℕ) = 256 + 163 from rfl, cellUnitSum_add]
  norm_num [
    chunkEightOne_0, chunkEightOne_256, chunkEightOne_512, chunkEightOne_768,
    chunkEightOne_1024, chunkEightOne_1280, chunkEightOne_1536, chunkEightOne_1792,
    chunkEightOne_2048, chunkEightOne_2304, chunkEightOne_2560]

/-- The quadrature bound of §10.5 when the upper limiting exponent is at most `0.8173`. -/
@[blueprint "lem_mean_bound_eightone"]
theorem meanBoundEightOne (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Icc (2500 / 3173 : ℝ) 1)ᶜ = 0)
    (htail1 : ∀ x ∈ Ioo (2500 / 3173 : ℝ) (meanRootPoint (5000 / 673) (5000 / 673)),
      1 - ν.real (Ici x)
        ≤ ν.real (Ici (meanLine (meanShift (5000 / 673)) (meanWeight (5000 / 673)) x)))
    (htail2 : ∀ x ∈ Icc (0.798127 : ℝ) 0.809016,
      kappaTwo x (meanDil (5000 / 673) (5000 / 673) x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici x))
    (htail3 : ∀ x ∈ Icc (meanRootPoint (5000 / 673) (5000 / 673)) ((1 + Real.sqrt 5) / 4),
      (1 - x) * (1 - ν.real (Ici x)) ≤ ν.real (Ici (meanB₀ x))) :
    4 / 5 < ∫ s, s ∂ν := by
  have h5 := sqrtFive_sq
  have h5n := sqrtFive_nonneg
  have hc : (0 : ℝ) < meanWeight (5000 / 673) := by unfold meanWeight; norm_num
  have hb : meanShift (5000 / 673) ≤ (0 : ℝ) := by unfold meanShift; norm_num
  have hxL : 0 < meanRootPoint (5000 / 673) (5000 / 673) := meanRootPoint_pos hc
  have haL : (5371394613929 / 6730000000000 : ℝ) ≤ meanRootPoint (5000 / 673) (5000 / 673) :=
    le_meanRootPoint hc hb (by unfold meanRoot meanShift meanWeight; norm_num)
  have hxLx0 : meanRootPoint (5000 / 673) (5000 / 673) ≤ ((798127 : ℤ) : ℝ) / 1000000 :=
    meanRootPoint_le hc (by norm_num) hb (by unfold meanRoot meanShift meanWeight; norm_num)
  have e0 : ((798127 : ℤ) : ℝ) / 1000000 = 0.798127 := by norm_num
  have e1 : ((809016 : ℤ) : ℝ) / 1000000 = 0.809016 := by norm_num
  have hB1 : meanLine (meanShift (5000 / 673)) (meanWeight (5000 / 673)) (2500 / 3173)
      = 8173 / 10000 := by
    unfold meanLine meanShift meanWeight; norm_num
  have hbound := meanQuadratureBound (N := 2723) (Q := 187740135584) (ν := ν)
    (p := (5000 / 673)) (q := (5000 / 673)) (aL := 5371394613929 / 6730000000000)
    (xL := meanRootPoint (5000 / 673) (5000 / 673))
    (R := (1 + Real.sqrt 5) / 4) (mL := 2500 / 3173)
    (bL := (-1827, 2692)) (cL := (3173, 2692)) (pF := (5000, 673)) (qF := (5000, 673))
    (x0 := 798127) (step := 4) (xend := 809016) (scale := 100000000000000)
    (hsum := totalEightOne)
    (hbF := ⟨by norm_num, by unfold fracVal meanShift; norm_num⟩)
    (hcF := ⟨by norm_num, by unfold fracVal meanWeight; norm_num⟩)
    (hpF := ⟨by norm_num, by unfold fracVal; norm_num⟩)
    (hqF := ⟨by norm_num, by unfold fracVal; norm_num⟩)
    (hstep := by norm_num) (hx0xe := by norm_num) (hend := by norm_num)
    (hscale := by norm_num)
    (hb := hb) (hc := hc) (hp := by norm_num) (hq := by norm_num)
    (hxL := hxL) (hroot := meanWeight_eq_meanRootPoint hc)
    (hslope18 := by unfold meanShift meanWeight; norm_num)
    (haL := haL) (hxLx0 := hxLx0)
    (hlo34 := by norm_num) (hxe := by rw [e1]; nlinarith) (hR1 := by nlinarith)
    (hule := by rw [e0]; unfold meanDil; norm_num)
    (huhi := by rw [e1]; unfold meanDil; norm_num)
    (hFx0 := by rw [e0]; unfold meanRoot meanShift meanWeight; norm_num)
    (hmL := by norm_num) (hmLxL := by linarith)
    (hxLR := by rw [e0] at hxLx0; nlinarith)
    (hsupp := hsupp)
    (hB1R := by rw [hB1]; nlinarith)
    (hB1one := by rw [hB1]; norm_num)
    (hB0one := by
      have h : (1 : ℝ) / (4 * meanRootPoint (5000 / 673) (5000 / 673)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      unfold meanB₀
      linarith)
    (hB0R := meanB₀_goldenPoint)
    (htail1 := htail1)
    (htail2 := by rw [e0, e1]; exact htail2)
    (htail3 := htail3)
    (hA := by
      intro x hx
      rw [e0, e1] at hx
      obtain ⟨h1, h2⟩ := hx
      nlinarith)
  refine lt_of_lt_of_le ?_ hbound
  norm_num

end EightOne

end PartitionParityEtaPowers.Exponents
