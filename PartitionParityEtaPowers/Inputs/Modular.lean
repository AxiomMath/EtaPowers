/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Classical modular-form inputs

The external inputs for `lem:coeff` and `lem:rank`. These are propositions about
complex functions, congruence subgroups and Fourier coefficients; no instance of
any input is assumed in this module. See `blueprint/notes/modular-inputs.md`.
-/

@[expose] public section

open scoped BigOperators MatrixGroups UpperHalfPlane

namespace PartitionParityEtaPowers.Inputs

open CongruenceSubgroup

/-- Invariance of a weight-zero function under a subgroup of `SL(2, ℤ)`. Used in `lem:coeff`. -/
@[blueprint "def_weight_zero_invariant"]
def IsWeightZeroInvariant (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = f z

/-- The complex function `H₉(z) = E₄(3z) / η(3z)^8` used in `lem:coeff` and `lem:rank`. -/
@[blueprint "def_level_nine_function"]
noncomputable def hNine (z : ℍ) : ℂ :=
  ModularForm.E₄ (UpperHalfPlane.ofComplex (3 * (z : ℂ))) /
    ModularForm.eta (3 * (z : ℂ)) ^ 8

/-- The `Γ₀(9)` invariance of Wang's function `H₉` (Wang, Lemma 2.2). Used in `lem:coeff`. -/
@[blueprint "thm_ext_level_nine_modularity"]
def LevelNineModularity : Prop := IsWeightZeroInvariant (Gamma0 9) hNine

/-- The cusps of `Γ₀(9)` are covered by the orbits of `∞`, `0`, `1/3` and `2/3`.
This is the level-nine case of Diamond–Shurman, Proposition 3.8.3. Used in `lem:coeff`. -/
def LevelNineCuspCover : Prop :=
  ∀ c : OnePoint ℝ, IsCusp c (Gamma0 9 : Subgroup (GL (Fin 2) ℝ)) →
    ∃ γ ∈ (Gamma0 9 : Subgroup (GL (Fin 2) ℝ)),
      ∃ r ∈ ({OnePoint.infty, ((0 : ℝ) : OnePoint ℝ), ((1 / 3 : ℝ) : OnePoint ℝ),
          ((2 / 3 : ℝ) : OnePoint ℝ)} : Set (OnePoint ℝ)), c = γ • r

/-- Pullback by the Fricke involution `z ↦ -1/(Nz)` at positive level `N`. Used in `lem:coeff`. -/
@[blueprint "def_fricke_pullback"]
noncomputable def frickePullback (N : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  f (UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * (z : ℂ))))

/-- The unnormalized weight-zero Hecke sum `m T_m` at levels prime to `m`. Used in `lem:coeff`. -/
@[blueprint "def_weight_zero_hecke_sum"]
noncomputable def weightZeroHeckeSum (m : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ a ∈ m.divisors,
    let b := m / a
    ∑ r ∈ Finset.range b, f (UpperHalfPlane.ofComplex (((a : ℂ) * (z : ℂ) + (r : ℂ)) / (b : ℂ)))

/-- The unramified double-coset action at weight zero and its Fricke compatibility.
Both assertions concern the action on invariant functions, independently of any
Fourier coefficients (Miyake, §4.5; Atkin–Lehner, Lemmas 11 and 17(ii)). Used in `lem:coeff`. -/
@[blueprint "thm_ext_unramified_weight_zero_hecke"]
def UnramifiedWeightZeroHecke : Prop :=
  ∀ N m : ℕ, 0 < N → 0 < m → m.Coprime N →
    ∀ f : ℍ → ℂ, IsWeightZeroInvariant (Gamma0 N) f →
      IsWeightZeroInvariant (Gamma0 N) (weightZeroHeckeSum m f) ∧
        frickePullback N (weightZeroHeckeSum m f) = weightZeroHeckeSum m (frickePullback N f)

/-- The subring `ℤ[1/N, ζ_N]` of `ℂ`, with `ζ_N = exp(2πi/N)`. Used in `lem:rank`. -/
@[blueprint "def_cusp_coefficient_ring"]
noncomputable def cuspCoefficientRing (N : ℕ) : Subring ℂ :=
  Subring.closure ({(N : ℂ)⁻¹, Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))} : Set ℂ)

/-- The width-one expansion of the function at infinity has integer coefficients `a`.
Used in `lem:rank`. -/
@[blueprint "def_integral_q_expansion"]
def IsIntegralQExpansion (f : ℍ → ℂ) (a : ℕ → ℤ) : Prop :=
  ∀ n, (UpperHalfPlane.qExpansion 1 f).coeff n = (a n : ℂ)

open ModularForm in
/-- The integral `q`-expansion principle at odd level `N > 4` for `Γ₁(N)`, from
Diamond–Im, Theorem 12.3.4 and Remark 12.3.5. Only transport from infinity to
zero is used; the coefficients at zero are taken in the parameter `exp(2πiz/N)`
after slashing by `S`. Used in `lem:rank`. -/
@[blueprint "thm_ext_gamma_one_integral_transport"]
def GammaOneIntegralTransport : Prop :=
  ∀ N k : ℕ, 4 < N → Odd N →
    ∀ (f : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (a : ℕ → ℤ),
      IsIntegralQExpansion f a →
      ∀ n, (UpperHalfPlane.qExpansion N ((f : ℍ → ℂ) ∣[(k : ℤ)] ModularGroup.S)).coeff n ∈
        cuspCoefficientRing N

/-- Sturm's mod-two congruence bound at odd level for `Γ₁(N)`. The bound includes
the constant term and is rounded down, using the index in `SL(2, ℤ)`. Used in `lem:rank`. -/
@[blueprint "thm_ext_gamma_one_sturm_mod_two"]
def GammaOneSturmModTwo : Prop :=
  ∀ N k : ℕ, 0 < N → Odd N →
    ∀ (f : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)) (a : ℕ → ℤ),
      IsIntegralQExpansion f a →
      (∀ n ≤ k * (Gamma1 N).index / 12, (2 : ℤ) ∣ a n) → ∀ n, (2 : ℤ) ∣ a n

end PartitionParityEtaPowers.Inputs
