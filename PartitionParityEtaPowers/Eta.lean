/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real

/-!
# Eta powers modulo two

The series `C`, the coefficient action of Hecke operators, and the spaces and finite
probabilities used to state the prime coefficient laws.
-/

@[expose] public section

namespace PartitionParityEtaPowers

/-- The series `C = η(24z) mod 2`: the sum of `q^(u²)` for positive `u` prime to six.
See `sec:intro`. -/
@[blueprint "def_eta_series"]
noncomputable def etaSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ if n.sqrt ^ 2 = n ∧ n.sqrt.Coprime 6 then 1 else 0

/-- The coefficient of `q^n` in the `j`th power of `C`. See `sec:intro`. -/
@[blueprint "def_eta_coeff"]
noncomputable def etaCoeff (j n : ℕ) : ZMod 2 :=
  PowerSeries.coeff n (etaSeries ^ j)

open Filter
open scoped BigOperators TensorProduct Topology

/-- Formal series over the field of two elements. Used in `sec:faber`. -/
abbrev EtaForm := PowerSeries (ZMod 2)

/-- The span of the powers of `C` of grade `b` modulo 24. See `sec:translation`. -/
@[blueprint "def_eta_grade"]
noncomputable def etaGrade (b : ℕ) : Submodule (ZMod 2) EtaForm :=
  Submodule.span (ZMod 2) (Set.range fun j : {j : ℕ // j % 24 = b} ↦ etaSeries ^ j.val)

/-- The Hecke operator `T_a` of `(eq:Tm)`, given by its divisor sum on coefficients. -/
@[blueprint "def_eta_hecke"]
noncomputable def etaHecke (a : ℕ) : EtaForm →ₗ[ZMod 2] EtaForm where
  toFun f := PowerSeries.mk fun n ↦
    ∑ e ∈ (a.gcd n).divisors, PowerSeries.coeff (a * n / e ^ 2) f
  map_add' f g := by
    ext n
    simp [Finset.sum_add_distrib]
  map_smul' r f := by
    ext n
    simp [Finset.mul_sum]

/-- The composite `T_7 T_13`, denoted by `xy` in the manuscript. See `sec:translation`. -/
@[blueprint "def_eta_xy"]
noncomputable def etaXY : EtaForm →ₗ[ZMod 2] EtaForm :=
  (etaHecke 7).comp (etaHecke 13)

/-- The kernel of `xy` restricted to `V`. See `cor:cosetlaw`. -/
@[blueprint "def_eta_xy_kernel"]
noncomputable def etaXYKernel (V : Submodule (ZMod 2) EtaForm) : Submodule (ZMod 2) V :=
  (etaXY.domRestrict V).ker

/-- The space `V_{a,b}` spanned by the positive powers below `a` of grade `b`.
Used in `sec:law`. -/
@[blueprint "def_eta_trunc"]
noncomputable def etaTrunc (a b : ℕ) : Submodule (ZMod 2) EtaForm :=
  Submodule.span (ZMod 2)
    (Set.range fun j : {j : Fin a // 0 < j.val ∧ j.val % 24 = b} ↦ etaSeries ^ j.val.val)

instance (a b : ℕ) : FiniteDimensional (ZMod 2) (etaTrunc a b) :=
  FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range _)

/-- The parameter `L` such that `4^k = 4 L²` for `k ≥ 1`. See `sec:degree`. -/
@[blueprint "def_eta_l"]
def etaL (k : ℕ) : ℕ := 2 ^ (k - 1)

/-- The space `E_a = ker(T_13|V_a)`, where `a = 4^k`. See `sec:degree`. -/
@[blueprint "def_eta_exceptional"]
noncomputable def etaExceptional (k : ℕ) : Submodule (ZMod 2) (etaTrunc (4 ^ k) 11) :=
  ((etaHecke 13).domRestrict (etaTrunc (4 ^ k) 11)).ker

/-- The forms `g_j = T_7^(2j) C^(2L²+3)` of `(eq:kernelbasis)`. -/
@[blueprint "def_eta_exceptional_form"]
noncomputable def etaExceptionalForm (k : ℕ) (j : Fin (etaL k / 2)) : EtaForm :=
  ((etaHecke 7) ^ (2 * j.val)) (etaSeries ^ (2 * etaL k ^ 2 + 3))

/-- The `j`th function of `(eq:cycliclaw)`, obtained by iterating the sum of the two shifts. -/
@[blueprint "def_eta_cyclic_value"]
def etaCyclicValue (k : ℕ) : ℕ → ZMod (etaL k) → ZMod 2
  | 0, h => if h = (↑(etaL k / 2) : ZMod (etaL k)) then 1 else 0
  | j + 1, h => etaCyclicValue k j (h + 1) + etaCyclicValue k j (h - 1)

/-- The positive exponents through the lower endpoint of the independence theorem.
See `th:etaintro`. -/
def etaIntroLow (a : ℕ) : Finset ℕ := Finset.Icc 1 (a / 2 + 3)

/-- The exponents of grade 11 strictly between the lower endpoint and `a`. See `th:etaintro`. -/
def etaIntroHigh (a : ℕ) : Finset ℕ :=
  (Finset.range a).filter fun j ↦ a / 2 + 3 < j ∧ j % 24 = 11

/-- Simultaneous values of the indicated coefficient functionals at `n`. Used in `th:etaintro`. -/
noncomputable def etaCoeffVector (J : Finset ℕ) (n : ℕ) : J → ZMod 2 :=
  fun j ↦ etaCoeff j.val n

/-- The evaluation functional `[q^n]` restricted to `V`. See `sec:translation`. -/
@[blueprint "def_eta_eval"]
noncomputable def etaEval (V : Submodule (ZMod 2) EtaForm) (n : ℕ) : Module.Dual (ZMod 2) V :=
  (PowerSeries.coeff n).domRestrict V

/-- The evaluation vector on the family `g_j`. See `eq:cycliclaw`. -/
@[blueprint "def_eta_exceptional_eval"]
noncomputable def etaExceptionalEval (k n : ℕ) : Fin (etaL k / 2) → ZMod 2 :=
  fun j ↦ PowerSeries.coeff n (etaExceptionalForm k j)

/-- The primes at most `X` in residue class `b` modulo 24. See `cor:cosetlaw`. -/
@[blueprint "def_eta_primes_up_to"]
noncomputable def etaPrimesUpTo (X : ℝ) (b : ℕ) : Finset ℕ :=
  (Finset.range (⌊X⌋₊ + 1)).filter fun p ↦ p.Prime ∧ p % 24 = b

/-- The primes in the closed interval `[Y,2Y]` in residue class `b` modulo 24.
See `prop:transfer`. -/
@[blueprint "def_eta_primes_in_interval"]
noncomputable def etaPrimesInInterval (Y : ℝ) (b : ℕ) : Finset ℕ :=
  (etaPrimesUpTo (2 * Y) b).filter fun p ↦ Y ≤ (p : ℝ)

/-- The prime interval sample further restricted to unit residue classes in `B` modulo `M`.
See `prop:transfer`. -/
@[blueprint "def_eta_prime_sample"]
noncomputable def etaPrimeSample (Y : ℝ) (b M : ℕ) (B : Finset (ZMod M)ˣ) : Finset ℕ := by
  classical
  exact (etaPrimesInInterval Y b).filter fun p ↦ ∃ u ∈ B, (p : ZMod M) = ↑u

/-- The probability of an event for the uniform distribution on a finite sample.
Used in `prop:transfer`. -/
@[blueprint "def_eta_sample_prob"]
noncomputable def etaSampleProb {α : Type*} (s : Finset α) (P : α → Prop) : ℝ := by
  classical
  exact ((s.filter P).card : ℝ) / s.card

/-- The limiting prime frequency of a specified dual functional, representing its Haar mass
when the limit exists. `HasEtaHaarLaw` asserts convergence and normalization.
See `cor:cosetlaw`. -/
@[blueprint "def_eta_haar_mass"]
noncomputable def etaHaarMass (b : ℕ) (V : Submodule (ZMod 2) EtaForm)
    (ψ : Module.Dual (ZMod 2) V) : ℝ :=
  limUnder atTop fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b) (fun p ↦ etaEval V p = ψ)

/-- The finite dual of an eta space. Used in `cor:cosetlaw`. -/
@[instance_reducible]
noncomputable def etaDualFintype (V : Submodule (ZMod 2) EtaForm)
    [FiniteDimensional (ZMod 2) V] : Fintype (Module.Dual (ZMod 2) V) :=
  @Fintype.ofFinite _ (Module.finite_of_finite (ZMod 2))

/-- The limiting frequencies exist and are a probability law on the finite dual.
See `cor:cosetlaw`. -/
@[blueprint "def_has_eta_haar_law"]
noncomputable def HasEtaHaarLaw (b : ℕ) (V : Submodule (ZMod 2) EtaForm)
    [FiniteDimensional (ZMod 2) V] : Prop :=
  letI := etaDualFintype V
  (∀ ψ : Module.Dual (ZMod 2) V, 0 ≤ etaHaarMass b V ψ ∧
    Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b) (fun p ↦ etaEval V p = ψ))
      atTop (𝓝 (etaHaarMass b V ψ))) ∧
    (∑ ψ : Module.Dual (ZMod 2) V, etaHaarMass b V ψ) = 1

/-- All extensions to `V` of the fixed functional on the `xy` kernel. See `cor:cosetlaw`. -/
@[blueprint "def_eta_kernel_extensions"]
noncomputable def etaKernelExtensions (V : Submodule (ZMod 2) EtaForm)
    [FiniteDimensional (ZMod 2) V] (ρ : Module.Dual (ZMod 2) (etaXYKernel V)) :
    Finset (Module.Dual (ZMod 2) V) := by
  classical
  letI := etaDualFintype V
  exact Finset.univ.filter fun ψ ↦ ψ.domRestrict (etaXYKernel V) = ρ

/-- The expectation of a real function on a pair of independent limiting evaluations.
See `cor:cosetlaw`. -/
@[blueprint "def_eta_haar_product_mean"]
noncomputable def etaHaarProductMean (U V : Submodule (ZMod 2) EtaForm)
    [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) V]
    (F : Module.Dual (ZMod 2) U → Module.Dual (ZMod 2) V → ℝ) : ℝ :=
  letI := etaDualFintype U
  letI := etaDualFintype V
  ∑ ψ : Module.Dual (ZMod 2) U, ∑ φ : Module.Dual (ZMod 2) V,
    etaHaarMass 5 U ψ * etaHaarMass 11 V φ * F ψ φ

/-- The sign of the tensor pairing `(ψ ⊗ φ)(A)` over the field of two elements.
See `cor:cosetlaw`. -/
@[blueprint "def_eta_tensor_sign"]
noncomputable def etaTensorSign {U V : Submodule (ZMod 2) EtaForm}
    (A : U ⊗[ZMod 2] V) (ψ : Module.Dual (ZMod 2) U) (φ : Module.Dual (ZMod 2) V) : ℝ :=
  if TensorProduct.dualDistrib (ZMod 2) U V (ψ ⊗ₜ[ZMod 2] φ) A = 0 then 1 else -1

/-- The rank of the tensor obtained by acting on both factors by `xy`, computed as the rank
of the contraction map from the left dual to the right factor. See `cor:cosetlaw`. -/
@[blueprint "def_eta_xy_tensor_rank"]
noncomputable def etaXYTensorRank {U V : Submodule (ZMod 2) EtaForm}
    (A : U ⊗[ZMod 2] V) : ℕ :=
  let D := Module.Dual (ZMod 2) EtaForm
  let xU := (Module.Dual.eval (ZMod 2) EtaForm).comp (etaXY.domRestrict U)
  let xV := etaXY.domRestrict V
  Module.finrank (ZMod 2) (dualTensorHom (ZMod 2) D EtaForm (TensorProduct.map xU xV A)).range

/-- The probability of an exceptional event when `h` is uniform modulo `L`.
The summation uses the representatives `0, …, L-1`. See `eq:cycliclaw`. -/
@[blueprint "def_eta_cyclic_prob"]
noncomputable def etaCyclicProb (k : ℕ) (E : Set (Fin (etaL k / 2) → ZMod 2)) : ℝ :=
  etaSampleProb (Finset.range (etaL k)) fun h ↦ (fun j ↦ etaCyclicValue k j.val h) ∈ E

/-- The error in the exceptional event probability on the prime interval.
Used in `cor:exceptionalrange`. -/
noncomputable def etaExceptionalError (k : ℕ) (Y : ℝ)
    (E : Set (Fin (etaL k / 2) → ZMod 2)) : ℝ :=
  |etaSampleProb (etaPrimesInInterval Y 11) (fun p ↦ etaExceptionalEval k p ∈ E) -
    etaCyclicProb k E|

end PartitionParityEtaPowers
