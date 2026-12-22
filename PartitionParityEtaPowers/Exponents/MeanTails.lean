/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import PartitionParityEtaPowers.Exponents.DistributionTests
import PartitionParityEtaPowers.Exponents.MeanInterval
import PartitionParityEtaPowers.Exponents.MinimizerWindows

/-!
# The three tail inequalities of the revised mean argument

Section 10.5 of the revised manuscript runs the covering argument of `lem:cover` against the
interval of dilations of `lem:interval`.  The three cases `L = 1`, `L = 49/60` and
`L = 0.8173` differ only in the affine function `u_L` and the two constants attached to it,
so everything here is stated for an affine `u_L x = p - q * x` together with the constants

* `meanB₁ p q x = (2 - q) / 8 + ((2 + p) / 8) / x`, the fixed-point map of `eq:tail1`;
* `meanB₀ x = 1 / 2 + 1 / (4 * x)`, the map of `eq:tail3`;

which satisfy `8 * x * meanB₁ p q x = 2 * x + 2 + u_L x`, the identity behind
`eq:beta-one`.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents

open Filter MeasureTheory Real Set
open scoped Topology BoundedContinuousFunction

/-- The constant term `b_L` of the fixed-point map of `eq:tail1`. -/
noncomputable def meanShift (q : ℝ) : ℝ := (2 - q) / 8

/-- The coefficient `c_L` of the fixed-point map of `eq:tail1`. -/
noncomputable def meanWeight (p : ℝ) : ℝ := (2 + p) / 8

/-- The map `B_1` of `eq:tail1`, whose fixed point is the base point `x_L`. -/
noncomputable def meanB₁ (p q x : ℝ) : ℝ := meanShift q + meanWeight p / x

/-- The map `B_0` of `eq:tail3`, extending the function of Section 10.1. -/
noncomputable def meanB₀ (x : ℝ) : ℝ := 1 / 2 + 1 / (4 * x)

/-- The quadratic `F_L` of Section 10.5, whose positive root is the base point `x_L`. -/
noncomputable def meanRoot (p q x : ℝ) : ℝ := x ^ 2 - meanShift q * x - meanWeight p

/-- `8 x B_1(x) = 2 x + 2 + u_L(x)`: the identity that turns the definition of the
proportion into `eq:beta-one`. -/
theorem meanB₁_identity (p q x : ℝ) (hx : x ≠ 0) :
    8 * x * meanB₁ p q x = 2 * x + 2 + (p - q * x) := by
  unfold meanB₁ meanShift meanWeight
  field_simp
  ring

/-- `x (x - B_1 x) = F_L x`. -/
theorem meanRoot_eq (p q x : ℝ) (hx : x ≠ 0) :
    meanRoot p q x = x * (x - meanB₁ p q x) := by
  unfold meanRoot meanB₁ meanShift meanWeight
  field_simp
  ring

/-- `1/2 + g_x(u_L x) / (2 x) = B_1 p q x`, the value taken at the right endpoint of the
interval of dilations. -/
theorem meanB₁_eq_half_add_gridHeight (p q x : ℝ) (hx : x ≠ 0) :
    1 / 2 + gridHeight x (p - q * x) / (2 * x) = meanB₁ p q x := by
  unfold gridHeight meanB₁ meanShift meanWeight
  field_simp
  ring

/-- `eq:tail1`: if the rate at `t` either already lies above `x` or lies above `B` after the
translation by `log 2x`, then the tail at `x` and the tail at `B` together carry the whole
mass of a weak occupation limit.  Used with `B = B_1 x`. -/
@[blueprint "lem_mean_tail_one"]
theorem meanTailOne {x B : ℝ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (htest : ∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ ξ > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∃ i, b i - ξ ≤ minimumRate (t + a i)) →
        1 ≤ ∑ i : Fin k, ν.real (Ici (b i)))
    (hshift : ∀ ξ > (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      x - ξ ≤ minimumRate t ∨ B - ξ ≤ minimumRate (t + Real.log (2 * x))) :
    1 ≤ ν.real (Ici x) + ν.real (Ici B) := by
  have hcover := htest 2 ![0, Real.log (2 * x)] ![x, B] ?_
  · simpa [Fin.sum_univ_two] using hcover
  · intro ξ hξ
    filter_upwards [hshift ξ hξ] with t ht
    rcases ht with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

end PartitionParityEtaPowers.Exponents
