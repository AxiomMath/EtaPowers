/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Defs.Filter
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.Objectives.Alternative
public import PartitionParityEtaPowers.Objectives.Comparison
public import PartitionParityEtaPowers.Objectives.CosetLaw
public import PartitionParityEtaPowers.Objectives.CrudeBound
public import PartitionParityEtaPowers.Objectives.CyclicLaw
public import PartitionParityEtaPowers.Objectives.Dilation
public import PartitionParityEtaPowers.Objectives.Domination
public import PartitionParityEtaPowers.Objectives.EtaIntro
public import PartitionParityEtaPowers.Objectives.ExceptionalRange
public import PartitionParityEtaPowers.Objectives.FaberCoefficients
public import PartitionParityEtaPowers.Objectives.Grid
public import PartitionParityEtaPowers.Objectives.Interval
public import PartitionParityEtaPowers.Objectives.IntervalDensity
public import PartitionParityEtaPowers.Objectives.KernelThirteen
public import PartitionParityEtaPowers.Objectives.Local
public import PartitionParityEtaPowers.Objectives.MeanSieve
public import PartitionParityEtaPowers.Objectives.Means
public import PartitionParityEtaPowers.Objectives.Patterns
public import PartitionParityEtaPowers.Objectives.PrimitiveShifts
public import PartitionParityEtaPowers.Objectives.RowInputs
public import PartitionParityEtaPowers.Objectives.ScaledCount
public import PartitionParityEtaPowers.Objectives.ShiftPairCount
public import PartitionParityEtaPowers.Objectives.ShiftRank
public import PartitionParityEtaPowers.Objectives.Toggle
public import PartitionParityEtaPowers.Objectives.Transfer
public import PartitionParityEtaPowers.Objectives.Cover
public import PartitionParityEtaPowers.Objectives.SquareClass
public import PartitionParityEtaPowers.Objectives.Density
public import PartitionParityEtaPowers.Objectives.Words
public import PartitionParityEtaPowers.PatternCounts
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.TraceAlgebra

/-! # Comparator solutions

Each of the 24 comparator declarations restates its challenge signature using the shared library
interface. This module compiles independently of `Challenge.Basic`, so Lean checks each wrapper
against the corresponding library theorem. The wrapper check does not certify the underlying proofs.
-/

public section

open Filter
open scoped BigOperators TensorProduct Topology

namespace PartitionParityEtaPowers.Challenge

universe u

/-- `th:dilation`: limiting exponents, a good cutoff in each power interval, and lower
logarithmic density of the good cutoffs. -/
theorem thm_dilation
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    DilationBounds smallerCount :=
  smallerCount_dilationBounds hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov
    hDivisorLogLogBound hHalfDimensionalLowerSieve

/-- `th:means`: lower means of the logarithm, the minimum, and the even exponent, with
the additional conclusion when the upper exponent of the minimum is at most `49/60`. -/
theorem thm_means
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hSecondDerivativeExpSum : Inputs.SecondDerivativeExpSum)
    (hErdosTuranDiscrepancy : Inputs.ErdosTuranDiscrepancy)
    (hLinearUpperSieve : Inputs.MatomakiLinearUpperSieve)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    Real.log (Real.sqrt (5 / 8)) ≤ lowerMean (Real.log ∘ minimumRate) ∧
    0.790739 < lowerMean minimumRate ∧
    goldenExponent ≤ lowerMean (parityRate 0) ∧
    (upperExponent smallerCount ≤ 49 / 60 → 0.800657 < lowerMean minimumRate) ∧
    (upperExponent smallerCount ≤ 0.8173 → 4 / 5 < lowerMean minimumRate) :=
  lowerMean_parityRate_bounds hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov
    hDivisorLogLogBound hSecondDerivativeExpSum hErdosTuranDiscrepancy hLinearUpperSieve
    hHalfDimensionalLowerSieve

/-- `th:comparison`: the uniform bound for ordinary partitions; the bound and all three
dilation conclusions for any one comparison and for the minimum of any fixed nonempty family. -/
theorem thm_comparison
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32)
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    UniformBound smallerCount ∧
    (∀ C : ComparisonData,
      UniformBound C.unrestricted.count ∧
      DilationBoundsWith generalDensityBound C.unrestricted.count ∧
      (C.SquareClass → DilationBounds C.unrestricted.count ∧
        DensityBounds C.unrestricted.count)) ∧
    ∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData),
      UniformBound (familyCount Cs) ∧
      DilationBoundsWith generalDensityBound (familyCount Cs) ∧
      ((∀ i, (Cs i).SquareClass) → DilationBounds (familyCount Cs) ∧
        DensityBounds (familyCount Cs)) :=
  comparison_uniformBound_and_dilationBounds hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound hMonskyHeckeAction hMonskyAdaptedBasis
    hCmmFiveCoefficients hEffectiveChebotarev hQuadraticLFunctionZeroFree
    hGoodDiscriminantEulerProduct hHalfDimensionalLowerSieve

/-- `th:etaintro`: the higher coefficients of grade 11 are jointly uniform and independent
of the full vector of lower coefficients, relative to primes of grade 11. -/
theorem thm_etaintro
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hMonskyLeadingX : Inputs.EtaMonskyLeadingX)
    (hMonskyHeightLowering : Inputs.EtaMonskyHeightLowering)
    (hJacobiCube : Inputs.EtaJacobiCube)
    (k : ℕ) (hk : 3 ≤ k) :
    let a := 4 ^ k
    let J₀ := etaIntroLow a
    let J₁ := etaIntroHigh a
    ∀ u : J₀ → ZMod 2, ∃ m : ℝ, 0 ≤ m ∧
      Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11)
        (fun p ↦ etaCoeffVector J₀ p = u)) atTop (𝓝 m) ∧
      ∀ v : J₁ → ZMod 2,
        Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11)
          (fun p ↦ etaCoeffVector J₀ p = u ∧ etaCoeffVector J₁ p = v))
          atTop (𝓝 (m / (2 : ℝ) ^ J₁.card)) :=
  etaIntro_coefficients_independent_uniform hMonskyHeckeAction hMonskyAdaptedBasis
    hCmmFiveCoefficients hCmmEtaTrace hMonskyDegreeBound hMonskyLeadingX hMonskyHeightLowering
    hJacobiCube k hk

/-- `th:local`: the local valuations, unit-part signs, and compatibility for multipliers
are specified by `C`; both uniform and dilation bounds hold for the local count. -/
theorem thm_local
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32)
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve)
    (C : LocalData) : UniformBound C.count ∧
      DilationBoundsWith generalDensityBound C.count ∧
      (C.toComparisonData.SquareClass → DilationBounds C.count ∧ DensityBounds C.count) :=
  local_uniformBound_and_dilationBounds hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound hMonskyHeckeAction hMonskyAdaptedBasis
    hCmmFiveCoefficients hEffectiveChebotarev hQuadraticLFunctionZeroFree
    hGoodDiscriminantEulerProduct hHalfDimensionalLowerSieve C

/-- `lem:dom`: for either kind of minimum a single restricted comparison supplies odd
sums, with a bounded change of scale and multiplicity. -/
theorem lem_dom :
    (∀ C : LocalData, ∃ D : LocalData, D.Restricted ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ X ≥ (1 : ℝ), (D.oddCount X : ℝ) ≤ K * C.count (K * X)) ∧
    ∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData), ∃ D : LocalData, D.Restricted ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ X ≥ (1 : ℝ), (D.oddCount X : ℝ) ≤ K * familyCount Cs (K * X) :=
  ⟨fun C ↦ by
    obtain ⟨D, hD, -, h⟩ := exists_restricted_oddCount_le.1 C
    exact ⟨D, hD, h⟩,
   fun Cs ↦ by
    obtain ⟨D, hD, -, h⟩ := exists_restricted_oddCount_le.2 Cs
    exact ⟨D, hD, h⟩⟩

/-- The Faber divisor formula for positive indices prime to six, at every signed
coefficient index (`lem:coeff`). -/
theorem lem_coeff
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (m : ℕ) (hm : 0 < m) (hm6 : m.Coprime 6) (t : ℤ) :
    faberCoeff m t = ∑ e ∈ shiftCommonDivisors m t,
      partCoeff (shiftDivisorArgument m t e) :=
  faberCoeff_eq_sum_partCoeff hLevelNineModularity hUnramifiedWeightZeroHecke m
    hm hm6 t

/-- The two primitive shift identities for restricted comparisons, with the unit,
quadratic-sign and grade assertions for all the resulting partition arguments
(`th:primshift`). -/
theorem thm_primshift
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (D : LocalData) (hD : D.Restricted) :
    (∀ d s : ℕ, D.ShiftIndex d → D.ShiftIndex s →
      ∀ L : ℕ, IsPowerOfFour L →
        (shiftSum D.F D.S L d s =
          (∑ j ∈ shiftSet D.F D.S, ∑ u ∈ squareShiftRoots L (j * s) D.M,
            shiftDivisorSum D.F d (j * s - L * u^2)) +
          (∑ j ∈ shiftSet D.F D.S, ∑ v ∈ squareShiftRoots L (j * d) D.M,
            shiftDivisorSum D.F s (j * d - L * v^2))) ∧
        (∀ j ∈ shiftSet D.F D.S,
          (∀ u ∈ squareShiftRoots L (j * s) D.M,
            D.ShiftArguments d (j * s - L * u^2)) ∧
          (∀ v ∈ squareShiftRoots L (j * d) D.M,
            D.ShiftArguments s (j * d - L * v^2)))) ∧
    (∀ ℓ s : ℕ, D.ShiftIndex ℓ → D.ShiftIndex s →
      ∀ B : ℕ, IsPowerOfFour B →
        ((∑ j ∈ shiftSet D.F D.S, ∑ u ∈ dilatedShiftRoots B (j * s) D.M,
            shiftDivisorSum D.F ℓ (((j * s - u^2) / B : ℕ) : ℤ)) =
          (∑ j ∈ shiftSet D.F D.S, ∑ v ∈ squareShiftRoots 1 (j * B * ℓ) D.M,
            shiftDivisorSum D.F s (j * B * ℓ - v^2))) ∧
        (∀ j ∈ shiftSet D.F D.S,
          (∀ u ∈ dilatedShiftRoots B (j * s) D.M,
            D.ShiftArguments ℓ (((j * s - u^2) / B : ℕ) : ℤ)) ∧
          (∀ v ∈ squareShiftRoots 1 (j * B * ℓ) D.M,
            D.ShiftArguments s (j * B * ℓ - v^2)))) :=
  primitiveShift_identities hLevelNineModularity hUnramifiedWeightZeroHecke D hD

/-- A nonzero tensor of fixed row and column grades has rank bounded below by a
positive constant times `L` on the prescribed residue classes (`lem:rank`). -/
theorem thm_rank
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (V : HeckeTensor) (hV : V ≠ 0) (h₁ h₂ : ℕ)
    (hgrades : ∀ ac ∈ V.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6 ∧
      ac.1 ≡ h₁ [MOD 24] ∧ ac.2 ≡ h₂ [MOD 24])
    (M r₀ s₀ : ℕ) (hM : 0 < M) (hM6 : M.Coprime 6)
    (hr₀ : r₀.Coprime M) (hs₀ : s₀.Coprime M) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsPowerOfFour L →
      c * (L : ℝ) ≤ ((heckeShiftMatrix V L h₁ h₂ M r₀ s₀).rank : ℝ) :=
  heckeShiftMatrix_rank_lower_bound hLevelNineModularity hGammaOneIntegralTransport
    hGammaOneSturmModTwo V hV h₁ h₂ hgrades M r₀ s₀ hM hM6 hr₀ hs₀

/-- `lem:manyinputs`: the Frobenius class of a fixed seed supplies the row primes
and auxiliary primes. The lower bound is uniform over the selected subsets with
at least `κ P / log Z` rows and the admissible cutoff factors. -/
theorem lem_manyinputs
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (D : LocalData) (K : ℝ) (hD : D.RowAdmissible K) :
    ∃ R : RowPrimeClass D, R.HasSeeds ∧ R.MatchesHecke ∧
      HasDyadicPrimeSupply R.RowPrime ∧ HasDyadicPrimeSupply R.SquareClassPrime ∧
      ∀ x : ℝ, 1 / 4 < x → x < 1 / 2 →
        ∀ κ C₂ : ℝ, 0 < κ → 0 < C₂ →
          ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
            ∀ δ : ℝ, (Real.log Z) ^ (-C₂) ≤ δ → δ ≤ 1 →
              ∀ A : Finset ℕ, A ⊆ dyadicPrimes R.RowPrime (rowPrimeScale Z x) →
                κ * rowPrimeScale Z x / Real.log Z ≤ (A.card : ℝ) →
                  c * δ ^ (3 / 4 : ℝ) * Z ^ (3 / 4 : ℝ) / (Real.log Z) ^ 4 ≤
                    ((∑ ℓ ∈ A, rowInputCount D ℓ (δ * rowInputScale K Z x) : ℕ) : ℝ) :=
  exists_rowPrimeClass_with_input_lower_bound hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov D K hD

/-- `cor:crude`: the same crude bound holds for a fixed simultaneous family
and for every fixed local comparison. -/
theorem thm_crude
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov) :
    (∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData), CrudeCountBound (familyCount Cs)) ∧
    (∀ D : LocalData, CrudeCountBound D.count) :=
  comparison_crudeCountBound hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov

/-- `prop:alternative`: a comparison count that is small at the starting scale
is large at an argument with exponent between `1` and `2ρ`. -/
theorem prop_alternative
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (ρ : ℝ) (hρ₁ : 3 / 4 < ρ) (hρ₂ : ρ < 5 / 6) :
    (∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData),
      AlternativeCountBound ρ (familyCount Cs)) ∧
    (∀ D : LocalData, AlternativeCountBound ρ D.count) :=
  comparison_alternativeCountBound hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound ρ hρ₁ hρ₂

/-- `lem:grid`: a scarce parity produces a large count at one of the prescribed
scales. The even assertion does not depend on the list and holds up to `ρ < 1`. -/
theorem lem_grid
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hSecondDerivativeExpSum : Inputs.SecondDerivativeExpSum)
    (hErdosTuranDiscrepancy : Inputs.ErdosTuranDiscrepancy)
    (hLinearUpperSieve : Inputs.MatomakiLinearUpperSieve)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    (∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
        (partCount 0 Z : ℝ) < Z ^ (ρ - ε) →
          c * Z ^ (ρ + 1 / 2) / (Real.log Z) ^ 2 ≤ (partCount 0 (Z ^ (2 * ρ)) : ℝ)) ∧
    (∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 →
      ∀ {m : ℕ} (v : Fin (m + 1) → ℝ), StrictMono v → 3 - 2 * ρ ≤ v 0 →
        v (Fin.last m) = 2 * ρ → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
          ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
            (partCount 1 Z : ℝ) < Z ^ (ρ - ε) →
              ∃ i : Fin (m + 1),
                Z ^ (v i / 2 + gridOddHeight ρ v i - ξ) ≤ (partCount 1 (Z ^ v i) : ℝ)) :=
  scarceParity_grid_lower_bounds hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov
    hDivisorLogLogBound hSecondDerivativeExpSum hErdosTuranDiscrepancy hLinearUpperSieve
    hHalfDimensionalLowerSieve

/-- `lem:mean-sieve`: for all but polylogarithmically many rows and at most
`√S` times a polylogarithmic factor exceptional inputs per remaining row, the
sieve keeps at least a constant times `W / (log Z)^2` columns. The roughness
exponent `θ` is absolute; all comparability bounds are fixed before `Z`. -/
theorem lem_mean_sieve
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    ∃ θ > (0 : ℝ), ∀ (F Sh : Finset ℕ), (∀ p ∈ Sh, 5 ≤ p) →
      HasCommonSquarefreePart (shiftSet F Sh) →
      ∀ K x : ℝ, (((shiftSet F Sh).sup id : ℕ) : ℝ) ≤ K → 1 ≤ K →
        1 / 4 < x → x < 1 / 3 → ∀ C₄ : ℝ, 0 < C₄ →
          ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ A : ℕ, ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
            let S := rowInputScale K Z x
            let M := Sh.prod id
            let J := (shiftSet F Sh).sup id
            ∀ (U : ℝ) (B : ℕ), S / (Real.log Z) ^ C₄ ≤ U → U ≤ S →
              Z ^ (1 / 2 - x) / 4 ≤ (B : ℝ) → (B : ℝ) ≤ Z ^ x → IsPowerOfFour B →
              ∃ badRows : Finset ℕ, badRows ⊆ shiftIntervalPrimes (rowPrimeScale Z x) ∧
                (badRows.card : ℝ) ≤ C * (Real.log Z) ^ A ∧
                ∀ ℓ ∈ shiftIntervalPrimes (rowPrimeScale Z x), ℓ ∉ badRows →
                  Nat.Coprime ℓ (6 * M) →
                  ∃ badInputs : Finset ℕ, badInputs ⊆ meanSieveInputs U ∧
                    (badInputs.card : ℝ) ≤ C * Real.sqrt S * (Real.log Z) ^ A ∧
                    ∀ t ∈ meanSieveInputs U, t ∉ badInputs →
                      ∀ κ : ℕ, MeanSieveClass J M B t κ →
                        c * Real.sqrt ((B : ℝ) * U) / (Real.log Z) ^ 2 ≤
                          (meanSieveCountOn Z θ U (shiftSet F Sh) M κ B ℓ t : ℝ) :=
  exists_meanSieve_exceptional_sets_on hHalfDimensionalLowerSieve



/-- Manuscript result `lem:interval`: sieving the columns makes every common divisor one,
so a single choice of inputs serves every dilation in an interval, and the lower bound on
`log H(Z^w)` rises with slope `1/2` instead of staying flat after one cutoff. -/
theorem lem_interval
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hSecondDerivativeExpSum : Inputs.SecondDerivativeExpSum)
    (hErdosTuranDiscrepancy : Inputs.ErdosTuranDiscrepancy)
    (hLinearUpperSieve : Inputs.MatomakiLinearUpperSieve)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve)
    (D : LocalData) (hD : D.Restricted) (hShift : ∀ p ∈ D.S, 5 ≤ p)
    (hsq : HasCommonSquarefreePart (shiftSet D.F D.S))
    (K : ℝ) (hK : 1 ≤ K) (hJK : (((shiftSet D.F D.S).sup id : ℕ) : ℝ) ≤ K)
    (H : ℝ → ℕ) (hmono : Monotone H)
    (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y))
    (ρ : ℝ) (hρ : 3 / 4 < ρ) (hρ' : ρ < 5 / 6) :
    ∃ C₃ > (0 : ℝ), IntervalCountBound ρ C₃ H :=
  exists_intervalCountBound hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
    hPolyaVinogradov hDivisorLogLogBound hHalfDimensionalLowerSieve D hD hShift hsq K hK hJK
    H hmono hdom ρ hρ hρ'




/-- The previous form of `lem:mean-sieve`, for unrestricted data.  It is the case
`F = {1}`, `M = K = 1` of `lem_mean_sieve`. -/
theorem lem_mean_sieve_previous
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    ∃ θ > (0 : ℝ), ∀ x : ℝ, 1 / 4 < x → x < 1 / 3 → ∀ C₄ : ℝ, 0 < C₄ →
        ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ A : ℕ, ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
          let S := rowInputScale 1 Z x
          ∀ (U : ℝ) (B : ℕ), S / (Real.log Z) ^ C₄ ≤ U → U ≤ S →
            Z ^ (1 / 2 - x) / 4 ≤ (B : ℝ) → (B : ℝ) ≤ Z ^ x → IsPowerOfFour B →
            ∃ badRows : Finset ℕ, badRows ⊆ shiftIntervalPrimes (rowPrimeScale Z x) ∧
              (badRows.card : ℝ) ≤ C * (Real.log Z) ^ A ∧
              ∀ ℓ ∈ shiftIntervalPrimes (rowPrimeScale Z x), ℓ ∉ badRows →
                Nat.Coprime ℓ 6 →
                ∃ badInputs : Finset ℕ, badInputs ⊆ meanSieveInputs U ∧
                  (badInputs.card : ℝ) ≤ C * Real.sqrt S * (Real.log Z) ^ A ∧
                  ∀ t ∈ meanSieveInputs U, t ∉ badInputs →
                    c * Real.sqrt ((B : ℝ) * U) / (Real.log Z) ^ 2 ≤
                      (meanSieveCount Z θ U B ℓ t : ℝ) :=
  exists_meanSieve_exceptional_sets hHalfDimensionalLowerSieve

/-- `thm:toggle`: a form of grade 5 or 11 not killed by `T_7 T_13` has coefficient one
at half of the primes of its grade in the limit. -/
theorem thm_toggle
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (b : ℕ) (hb : b = 5 ∨ b = 11) (f : EtaForm) (hf : f ∈ etaGrade b)
    (hxy : etaXY f ≠ 0) :
    Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b)
      (fun p ↦ PowerSeries.coeff p f = 1)) atTop (𝓝 (1 / 2 : ℝ)) :=
  eta_prime_coeff_tendsto_half hMonskyHeckeAction hMonskyAdaptedBasis hCmmFiveCoefficients
    hCmmEtaTrace hMonskyDegreeBound b hb f hf hxy

/-- `lem:words`: for positive odd `r` and `s`, a word in `H`, `G` and their inverses of
cyclotomic grade `1` has difference from `1` in `xyE`, and leading term `x^r y^s (HG + GH)`
modulo `(x,y)^(r+s+2) E`. Ideal extensions to `E` are viewed inside the trace algebra. -/
theorem lem_words {Γ B R A : Type*} [Group Γ] [CommGroup B] [CommRing R] [CommRing A]
    [Algebra R A] [CharP A 2] (t : GroupTrace Γ A) (χ : Γ →* B) (H G : Γ) (x y : R)
    (htH : t H = algebraMap R A x) (htG : t G = algebraMap R A y)
    (htHG : ∃ c : R, t (H * G) = algebraMap R A (x * y * c))
    (r s : ℕ) (hr : Odd r) (hs : Odd s) :
    let E := (t.wordAlgebra R H G).toSubmodule
    let m : Ideal R := Ideal.span {x, y}
    let D := t.groupImage H * t.groupImage G + t.groupImage G * t.groupImage H
    ∃ U ∈ Subgroup.closure ({H, G} : Set Γ), χ U = 1 ∧
      t.groupImage U + 1 ∈ (Ideal.span {x * y} : Ideal R) • E ∧
      (t.groupImage U + 1) - (x ^ r * y ^ s) • D ∈ m ^ (r + s + 2) • E :=
  exists_word_with_leading_commutator t χ H G x y htH htG htHG r s hr hs

/-- `cor:cosetlaw`: the limiting law is uniform on extensions of a positive-mass
restriction to the `xy` kernel, and the tensor sign for independent draws has a rank bound. -/
theorem thm_cosetlaw
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound) :
    (∀ (b : ℕ) (V : Submodule (ZMod 2) EtaForm) [FiniteDimensional (ZMod 2) V],
      (b = 5 ∨ b = 11) → V ≤ etaGrade b → HasEtaHaarLaw b V ∧
      ∀ ρ : Module.Dual (ZMod 2) (etaXYKernel V),
        let extensions := etaKernelExtensions V ρ
        let m := ∑ ψ ∈ extensions, etaHaarMass b V ψ
        0 < m → ∀ ψ ∈ extensions, etaHaarMass b V ψ / m = 1 / (extensions.card : ℝ)) ∧
    (∀ (U V : Submodule (ZMod 2) EtaForm)
        [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) V],
      U ≤ etaGrade 5 → V ≤ etaGrade 11 → ∀ A : U ⊗[ZMod 2] V,
        |etaHaarProductMean U V (etaTensorSign A)| ≤ ((2 : ℝ) ^ etaXYTensorRank A)⁻¹) :=
  etaHaar_cosetLaw_and_tensor_bound hMonskyHeckeAction hMonskyAdaptedBasis hCmmFiveCoefficients
    hCmmEtaTrace hMonskyDegreeBound

/-- `lem:kerthirteen`: the restricted kernels of `xy` and `T_13` coincide. The `g_j`
form a basis, and the degrees in `C` are at most `a/2+3`. -/
theorem lem_kerthirteen
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hMonskyLeadingX : Inputs.EtaMonskyLeadingX)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hMonskyHeightLowering : Inputs.EtaMonskyHeightLowering)
    (hJacobiCube : Inputs.EtaJacobiCube)
    (k : ℕ) (hk : 3 ≤ k) :
    let a := 4 ^ k
    let V := etaTrunc a 11
    let E := etaExceptional k
    etaXYKernel V = E ∧
    LinearIndependent (ZMod 2) (etaExceptionalForm k) ∧
    Submodule.span (ZMod 2) (Set.range (etaExceptionalForm k)) = E.map V.subtype ∧
    Module.finrank (ZMod 2) E = a.sqrt / 4 ∧
    E.map V.subtype ≤ etaTrunc (a / 2 + 4) 11 :=
  etaXYKernel_eq_exceptional_and_basis hMonskyDegreeBound hMonskyLeadingX hMonskyAdaptedBasis
    hMonskyHeightLowering hJacobiCube k hk

/-- `thm:law`: in any basis extending the `g_j`, the exceptional coordinates have the
cyclic law and the other coordinates are independent uniform bits. The cyclic functions span
exactly the negation-invariant functions vanishing at zero. -/
theorem thm_law
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hMonskyLeadingX : Inputs.EtaMonskyLeadingX)
    (hMonskyHeightLowering : Inputs.EtaMonskyHeightLowering)
    (hJacobiCube : Inputs.EtaJacobiCube)
    (k : ℕ) (hk : 3 ≤ k) :
    let V := etaTrunc (4 ^ k) 11
    let L := etaL k
    (∀ (ι : Type u) [Fintype ι] (B : Module.Basis (Fin (L / 2) ⊕ ι) (ZMod 2) V),
      (∀ j : Fin (L / 2), (B (Sum.inl j)).val = etaExceptionalForm k j) →
      ∀ v : Fin (L / 2) ⊕ ι → ZMod 2,
        Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11)
          (fun p ↦ ∀ i, etaEval V p (B i) = v i)) atTop
          (𝓝 (etaCyclicProb k {w | ∀ j, w j = v (Sum.inl j)} / (2 : ℝ) ^ Fintype.card ι))) ∧
    ((Submodule.span (ZMod 2)
        (Set.range fun j : Fin (L / 2) ↦ etaCyclicValue k j.val) : Set (ZMod L → ZMod 2)) =
      {F | F 0 = 0 ∧ ∀ h, F (-h) = F h}) :=
  etaExceptional_cyclicLaw_and_uniform_complement.{u} hMonskyHeckeAction hMonskyAdaptedBasis
    hCmmFiveCoefficients hCmmEtaTrace hMonskyDegreeBound hMonskyLeadingX hMonskyHeightLowering
    hJacobiCube k hk

/-- `prop:transfer`: uniformly in the degree and event, the relative error between the two
independent short-interval prime evaluations and the product Haar law tends to zero. -/
theorem prop_transfer
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (M : ℕ), M.Coprime 6 → ∀ ε : ℝ, 0 < ε →
      ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
        ∀ B₅ B₁₁ : Finset (ZMod M)ˣ, B₅.Nonempty → B₁₁.Nonempty →
          let P₅ := etaPrimeSample Y 5 M B₅
          let P₁₁ := etaPrimeSample Y 11 M B₁₁
          P₅.Nonempty ∧ P₁₁.Nonempty ∧ ∀ k : ℕ, 3 ≤ k →
            let a : ℕ := 4 ^ k
            (a : ℝ) ≤ κ * Real.log Y →
            let U := etaTrunc a 5
            let V := etaTrunc a 11
            HasEtaHaarLaw 5 U ∧ HasEtaHaarLaw 11 V ∧
            ∀ E : Set (Module.Dual (ZMod 2) U × Module.Dual (ZMod 2) V),
              let m := etaHaarProductMean U V fun ψ φ ↦ Set.indicator E (fun _ ↦ (1 : ℝ)) (ψ, φ)
              |etaSampleProb (P₅ ×ˢ P₁₁) (fun pq ↦ (etaEval U pq.1, etaEval V pq.2) ∈ E) - m|
                ≤ ε * m :=
  etaPrimeSample_relative_error_le hMonskyHeckeAction hMonskyAdaptedBasis hCmmEtaTrace
    hMonskyDegreeBound hEffectiveChebotarev

/-- `cor:exceptionalrange`: the cyclic law has uniform relative error
`O(√a Y^(-1/32) (log Y)^2)` up to `a ≤ Y^(1/16)`, tending uniformly to zero below
`Y^(1/16-ε)` for every fixed positive `ε`. -/
theorem thm_exceptionalrange
    (hJacobiCube : Inputs.EtaJacobiCube)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32) :
    (∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
      (etaPrimesInInterval Y 11).Nonempty ∧ ∀ k : ℕ, 3 ≤ k →
      let a : ℝ := ↑(4 ^ k : ℕ)
      a ≤ Y ^ (1 / 16 : ℝ) →
      ∀ E : Set (Fin (etaL k / 2) → ZMod 2), 0 < etaCyclicProb k E →
        etaExceptionalError k Y E ≤
          C * Real.sqrt a * Y ^ (-(1 / 32) : ℝ) * Real.log Y ^ 2 * etaCyclicProb k E) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
      ∀ k : ℕ, 3 ≤ k → (↑(4 ^ k : ℕ) : ℝ) ≤ Y ^ (1 / 16 - ε) →
      ∀ E : Set (Fin (etaL k / 2) → ZMod 2), 0 < etaCyclicProb k E →
        etaExceptionalError k Y E ≤ δ * etaCyclicProb k E) :=
  etaExceptionalError_bounds hJacobiCube hEffectiveChebotarev

/-- `lem:scaled`: a translated square representation of a prime in a dyadic interval.
The upper bound is uniform in the shift and the power of two. -/
theorem lem_scaled
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (D : ℕ) (hD : 0 < D) (C₀ δ : ℝ) (hC₀ : 0 < C₀) (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ b k : ℕ, 1 ≤ b → (b : ℝ) ≤ C₀ * Y →
      (2 : ℝ) ^ k ≤ Y ^ ((1 - δ) / 2) →
      (shiftedSquarePrimeCount D b (2 ^ k) Y : ℝ) ≤
        C * (Real.sqrt Y * Real.log (Real.log Y) / (2 ^ k * Real.log Y)) :=
  shiftedSquarePrimeCount_upper_bound hQuadraticLFunctionZeroFree hGoodDiscriminantEulerProduct D hD
    C₀ δ hC₀ hδ

/-- Uniform upper bound on the number of contributing ordered prime pairs in terms
of the odd comparison count (`prop:count`). -/
theorem prop_count
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (D : LocalData) (hD : D.Restricted)
    (d₀ s₀ : ℕ) (hd₀ : 0 < d₀) (hs₀ : 0 < s₀)
    (hd : d₀.Coprime (6 * D.M)) (hs : s₀.Coprime (6 * D.M))
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ a : ℕ, IsPowerOfFour a → (a : ℝ) ≤ Y ^ (1 - δ) →
        let C₁ : ℝ := 4 * d₀ * s₀ * shiftBound D.F D.S
        (shiftPairCount D a d₀ s₀ Y : ℝ) ≤ C *
          (Real.sqrt Y * Real.log (Real.log Y) / (Real.sqrt a * Real.log Y) *
            (D.oddCount (C₁ * Y ^ 2) : ℝ) + Y ^ (3 / 2 : ℝ) / Real.sqrt a) :=
  shiftPairCount_le_oddCount_bound hLevelNineModularity
    hUnramifiedWeightZeroHecke hQuadraticLFunctionZeroFree hGoodDiscriminantEulerProduct D hD d₀ s₀
    hd₀ hs₀ hd hs δ hδ₀ hδ₁

/-- `cor:patterns`: affinely independent frequent vectors, both uniformly and on the
set of cutoffs with the prescribed lower logarithmic density. -/
theorem thm_patterns
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32)
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve)
    {d : ℕ} (g : ℕ) (hg : g.Coprime 6) (m : Fin d → ℕ)
    (hm : Function.Injective m) (hmg : ∀ i, 0 < m i ∧ m i ≡ g [MOD 24]) :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ X₀ : ℝ, ∀ X ≥ X₀, HasFrequentPatterns g m X (c₀ * uniformScale X)) ∧
    (∃ c : ℝ, 0 < c ∧ generalDensityBound ≤ lowerLogDensity
      {X | Real.exp (Real.exp 1) ≤ X ∧ HasFrequentPatterns g m X (goldenThreshold c X)}) ∧
    ((∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m i * a ^ 2 = m j * b ^ 2) →
      ∃ c : ℝ, 0 < c ∧ densityBound ≤ lowerLogDensity
        {X | Real.exp (Real.exp 1) ≤ X ∧ HasFrequentPatterns g m X (goldenThreshold c X)}) :=
  hasFrequentPatterns_uniform_and_density hLevelNineModularity
    hUnramifiedWeightZeroHecke hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound
    hCmmEtaTrace hPolyaVinogradov hDivisorLogLogBound hMonskyHeckeAction hMonskyAdaptedBasis
    hCmmFiveCoefficients hEffectiveChebotarev hQuadraticLFunctionZeroFree
    hGoodDiscriminantEulerProduct hHalfDimensionalLowerSieve g hg m hm hmg

/-- Manuscript result `th:density`. -/
theorem thm_density
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    DensityBounds smallerCount :=
  smallerCount_densityBounds hLevelNineModularity hUnramifiedWeightZeroHecke
    hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
    hPolyaVinogradov hDivisorLogLogBound hHalfDimensionalLowerSieve

/-- Manuscript result `lem:cover`. -/
theorem lem_cover (E : Set ℝ) (hE : MeasurableSet E) (hbd : Bornology.IsBounded E)
    (Y : Set ℝ) (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hY : ∀ y ∈ Y, y ∈ E ∨ ∃ w < y,
      β * (y - w) ≤ MeasureTheory.volume.real (E ∩ Set.Icc w y)) :
    MeasureTheory.volume Y ≤
      ENNReal.ofReal (MeasureTheory.volume.real E / β) :=
  cover_outerMeasure_le E hE hbd Y β hβ hβ' hY

/-- Manuscript result `prop:cover`. -/
theorem prop_cover (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ Set.Ici (Real.exp 1))
    (ψ Ψ β : ℝ) (hψ : 1 ≤ ψ) (hψΨ : ψ < Ψ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (L₀ : ℝ) (hwin : ∀ s ≥ L₀, s ∉ E → ∃ u ∈ Set.Icc ψ Ψ,
      (u = Ψ ∧ Ψ * s ∈ E) ∨
      (u < Ψ ∧ β * (Ψ - u) * s ≤
        MeasureTheory.volume.real (E ∩ Set.Icc (u * s) (Ψ * s)))) :
    max (β / (1 + Ψ * β)) (coverD2 ψ Ψ β) ≤
      Filter.liminf
        (fun T : ℝ ↦ MeasureTheory.volume.real (E ∩ Set.Icc (Real.exp 1) T) / T)
        Filter.atTop :=
  cover_liminf_density E hE ψ Ψ β hψ hψΨ hβ hβ' L₀ hwin

/-- Manuscript result `lem:squareclass`. -/
theorem lem_squareclass (F S : Finset ℕ)
    (hF : HasCommonSquarefreePart F) :
    HasCommonSquarefreePart (shiftSet F S) :=
  shiftSet_hasCommonSquarefreePart hF

end PartitionParityEtaPowers.Challenge
