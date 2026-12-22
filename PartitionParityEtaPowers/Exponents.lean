/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import PartitionParityEtaPowers.Counts

/-!
# Exponents and lower logarithmic density

The parameter in a mean is `t = log (log X)`. The measure defining the lower logarithmic
density, on the other hand, is `dX / X`.
-/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers

open Filter MeasureTheory Real Set

/-- Logarithmic exponent of a count at one cutoff (`th:dilation`). -/
@[blueprint "def_exponent_at"]
def exponentAt (H : ℝ → ℕ) (X : ℝ) : ℝ := log (H X) / log X

/-- Lower limiting exponent of the indicated count (`th:dilation`). -/
@[blueprint "def_lower_exponent"]
def lowerExponent (H : ℝ → ℕ) : ℝ := liminf (exponentAt H) atTop

/-- Upper limiting exponent of the indicated count (`th:dilation`). -/
@[blueprint "def_upper_exponent"]
def upperExponent (H : ℝ → ℕ) : ℝ := limsup (exponentAt H) atTop

/-- Lower logarithmic density, with the lower cutoff `exp (exp 1)` (`th:dilation`). -/
@[blueprint "def_lower_log_density"]
def lowerLogDensity (E : Set ℝ) : ℝ :=
  liminf (fun T : ℝ ↦ (∫ X in E ∩ Icc (exp (exp 1)) T, X⁻¹) / log T) atTop

/-- Half the golden ratio (`th:dilation`). -/
@[blueprint "def_golden_exponent"]
def goldenExponent : ℝ := (1 + √5) / 4

/-- Proportion of a logarithmic interval gained from an early output (`th:dilation`). -/
@[blueprint "def_interval_proportion"]
def intervalProportion : ℝ := (goldenExponent - 3 / 4) / goldenExponent

/-- Lower bound for the density of cutoffs with a large exponent for a comparison whose
multipliers are not assumed to lie in one square class (`th:comparison`).  This is the
constant `d_*` of the manuscript. -/
@[blueprint "def_general_density_bound"]
def generalDensityBound : ℝ :=
  intervalProportion / (1 + 2 * goldenExponent * intervalProportion)

/-- The proportion `β_ρ` of a logarithmic interval of cutoffs on which the dilation argument
guarantees the exponent `ρ` (`th:density`). -/
@[blueprint "def_beta_rho"]
def betaRho (ρ : ℝ) : ℝ := min 1 ((8 * ρ ^ 2 - 20 * ρ + 11) / ((4 * ρ - 2) * (4 * ρ - 3)))

/-- The constant produced by the second covering of `prop:cover`. -/
@[blueprint "def_cover_d2"]
def coverD2 (ψ Ψ β : ℝ) : ℝ :=
  if Ψ * β ≤ 1 then (ψ * β - Ψ * β ^ 2) / (ψ - Ψ * β ^ 2) else (ψ - 1) / (ψ * Ψ - 1)

/-- The lower logarithmic density `d(ρ)` guaranteed at the exponent `ρ` (`th:density`): the
larger of the two coverings of `prop:cover`, taken with `ψ = 3 - 2ρ` and `Ψ = 2ρ`. -/
@[blueprint "def_density_fn"]
def densityFn (ρ : ℝ) : ℝ :=
  max (betaRho ρ / (1 + 2 * ρ * betaRho ρ)) (coverD2 (3 - 2 * ρ) (2 * ρ) (betaRho ρ))

/-- Lower bound for the density of cutoffs with a large exponent (`th:dilation` (1.3)).
This is the value of `densityFn` at the golden exponent. -/
@[blueprint "def_density_bound"]
def densityBound : ℝ := (23 - 8 * √5) / 33

/-- The lower threshold with a log-log loss at the golden exponent (`th:dilation`). -/
@[blueprint "def_golden_threshold"]
def goldenThreshold (c X : ℝ) : ℝ := X ^ (goldenExponent - c / log (log X))

/-- The three conclusions about one count in `th:dilation`, with the lower logarithmic
density constant left as a parameter; the *same* `c` works in both the interval and the
density assertions.  `th:comparison` asserts this with `generalDensityBound` for an
arbitrary comparison and with `densityBound` when the multipliers lie in one square class. -/
@[blueprint "def_dilation_bounds_with"]
def DilationBoundsWith (d : ℝ) (H : ℝ → ℕ) : Prop :=
  1 / 2 + 1 / (4 * lowerExponent H) ≤ upperExponent H ∧
    ∃ c : ℝ, 0 < c ∧
      (∃ Z₀ : ℝ, ∀ Z ≥ Z₀, ∃ X ∈ Icc Z (Z ^ (2 * goldenExponent)), goldenThreshold c X ≤ H X) ∧
      d ≤ lowerLogDensity {X | exp (exp 1) ≤ X ∧ goldenThreshold c X ≤ H X}

/-- The three conclusions of `th:dilation`, with the density constant of (1.3). -/
@[blueprint "def_dilation_bounds"]
abbrev DilationBounds (H : ℝ → ℕ) : Prop := DilationBoundsWith densityBound H

/-- The conclusion of `th:density`: at every exponent strictly between `3/4` and the golden
exponent, the cutoffs at which the count reaches that exponent have lower logarithmic
density at least `densityFn ρ`. -/
@[blueprint "def_density_bounds"]
def DensityBounds (H : ℝ → ℕ) : Prop :=
  ∀ ρ : ℝ, 3 / 4 < ρ → ρ < goldenExponent →
    densityFn ρ ≤ lowerLogDensity {X | exp (exp 1) ≤ X ∧ X ^ ρ ≤ H X}

/-- Size of the lower bound valid at every sufficiently large cutoff (`th:comparison`). -/
@[blueprint "def_uniform_scale"]
def uniformScale (X : ℝ) : ℝ := X ^ (3 / 4 : ℝ) / (√(log X) * log (log X))

/-- Uniform lower estimate for a counting function, including both quantified constants
(`th:comparison`, `th:local`). -/
@[blueprint "def_uniform_bound"]
def UniformBound (H : ℝ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ X ≥ X₀, c * uniformScale X ≤ H X

/-- Exponent for a single parity on the double-logarithmic parameter (`th:means`). -/
@[blueprint "def_parity_rate"]
def parityRate (j : ZMod 2) (t : ℝ) : ℝ := exponentAt (partCount j) (exp (exp t))

/-- Pointwise minimum *before* integration in the double-logarithmic parameter (`th:means`). -/
@[blueprint "def_minimum_rate"]
def minimumRate (t : ℝ) : ℝ := min (parityRate 0 t) (parityRate 1 t)

/-- Lower mean with respect to `t`, not with respect to the cutoff `X` (`th:means`). -/
@[blueprint "def_lower_mean"]
def lowerMean (f : ℝ → ℝ) : ℝ := liminf (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, f t) / T) atTop

end PartitionParityEtaPowers
