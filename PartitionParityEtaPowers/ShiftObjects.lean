/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.LaurentSeries
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta

/-!
# Square shifts and Hecke tensors

Faber coefficients, square-shift sums, finitely supported Hecke tensors and their
coefficient matrices. The shift objects do not require nonempty local prime support.
-/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers

/-- The normalized Faber polynomial, using the expression in `eq:fabercoeff`. -/
@[blueprint "def_faber_polynomial"]
def faberPolynomial (d : ℕ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.Icc 1 d, Polynomial.monomial j (etaCoeff j d)

/-- The coefficient `b(d,t)` of the Faber polynomial evaluated at `C⁻¹`, including
its pole (`lem:coeff`). -/
@[blueprint "def_faber_coeff"]
def faberCoeff (d : ℕ) (t : ℤ) : ZMod 2 :=
  ((faberPolynomial d).eval₂ (algebraMap (ZMod 2) (LaurentSeries (ZMod 2)))
    ((etaSeries : LaurentSeries (ZMod 2))⁻¹)).coeff t

/-- Common positive divisors of `d` and the signed index `t` (`eq:div`). -/
@[blueprint "def_shift_common_divisors"]
def shiftCommonDivisors (d : ℕ) (t : ℤ) : Finset ℕ := (d.gcd t.natAbs).divisors

/-- The signed argument `dt/e²` in the divisor formula (`eq:div`). -/
@[blueprint "def_shift_divisor_argument"]
def shiftDivisorArgument (d : ℕ) (t : ℤ) (e : ℕ) : ℤ := (d : ℤ) * t / (e : ℤ)^2

/-- The divisor sum `H_F(d,t)` that groups all the multipliers in `F` (`th:primshift`). -/
@[blueprint "def_shift_divisor_sum"]
def shiftDivisorSum (F : Finset ℕ) (d : ℕ) (t : ℤ) : ZMod 2 :=
  ∑ e ∈ shiftCommonDivisors d t, delta F (shiftDivisorArgument d t e)

/-- The entry `M_L(d,s)` of the unmodified square-shift matrix (`eq:shift`). -/
@[blueprint "def_shift_matrix"]
def shiftMatrix (L d s : ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.Ioo 0 L, etaCoeff j d * etaCoeff (L - j) s

/-- The pole term `γ_a(d,s)` in the unrestricted shift identity (`eq:shift`), for
positive `a` and positive indices. -/
@[blueprint "def_shift_polar"]
def shiftPolar (a d s : ℕ) : ZMod 2 :=
  let w := ((d + s) / a).sqrt
  if 0 < w ∧ w.Coprime 6 ∧ d + s = a * w^2 then 1 else 0

/-- Positive roots prime to `6M` with `a u² < x`, for a positive shift `a`. See `eq:shift`. -/
@[blueprint "def_square_shift_roots"]
def squareShiftRoots (a x M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (x / a).sqrt).filter fun u ↦ u.Coprime (6 * M) ∧ a * u^2 < x

/-- For positive `B`, the roots in `B t + u² = x` with `t > 0` and `u` prime to `6M`.
See `eq:basicdil`. -/
@[blueprint "def_dilated_shift_roots"]
def dilatedShiftRoots (B x M : ℕ) : Finset ℕ :=
  (squareShiftRoots 1 x M).filter fun u ↦ B ∣ x - u^2

/-- A nonnegative integral power of four, including `1`. Used in `eq:basicdil`. -/
@[blueprint "def_power_of_four"]
def IsPowerOfFour (L : ℕ) : Prop := ∃ k : ℕ, L = 4^k

/-- The formal tensors with basis `T_a ⊗ T_c`, represented by their coefficients.
Used in `eq:primtensor`. -/
@[blueprint "def_hecke_tensor"]
abbrev HeckeTensor := (ℕ × ℕ) →₀ ZMod 2

/-- Multiplication of formal Hecke tensors by the divisor rule in each index
(`eq:heckeprod`). -/
@[blueprint "def_hecke_tensor_mul"]
def heckeTensorMul (V W : HeckeTensor) : HeckeTensor :=
  V.sum fun ac v ↦ W.sum fun bd w ↦
    ∑ e ∈ (ac.1.gcd bd.1).divisors, ∑ f ∈ (ac.2.gcd bd.2).divisors,
      Finsupp.single (ac.1 * bd.1 / e^2, ac.2 * bd.2 / f^2) (v * w)

/-- The entry of `V M_L`, with the divisor formula for the Hecke action in each
variable (`eq:Tm`, `lem:rank`). -/
@[blueprint "def_hecke_shift_entry"]
def heckeShiftEntry (V : HeckeTensor) (L d s : ℕ) : ZMod 2 :=
  V.sum fun ac v ↦ v *
    ∑ e ∈ (ac.1.gcd d).divisors, ∑ f ∈ (ac.2.gcd s).divisors,
      shiftMatrix L (ac.1 * d / e^2) (ac.2 * s / f^2)

/-- The coefficients of `W_F` in `eq:primtensor`. In characteristic two the two
identity terms cancel in `Z_p ⊗ 1 + 1 ⊗ Z_p`, so a subset of `S` specifies the primes
whose `T_(p²)` factor acts in the first index. -/
@[blueprint "def_primitive_tensor"]
def heckeTensorCoeff (F S : Finset ℕ) : HeckeTensor :=
  heckeTensorMul
    (∑ U ∈ S.powerset, Finsupp.single (U.prod id ^ 2, (S \ U).prod id ^ 2) 1)
    (∑ b ∈ F, ∑ c ∈ F, Finsupp.single (b, c) 1)

/-- The indices `J_F` in `eq:primj`: positive `S`-supported multiples of `M` that
occur an odd number of times as `b h²` for `b ∈ F` and `h ∣ M`. -/
@[blueprint "def_primitive_shift_set"]
def shiftSet (F S : Finset ℕ) : Finset ℕ :=
  let M := S.prod id
  let candidates := M.divisors.biUnion fun h ↦ F.image fun b ↦ b * h^2
  candidates.filter fun j ↦ 0 < j ∧ j.primeFactors ⊆ S ∧ M ∣ j ∧
    (∑ h ∈ M.divisors, if h^2 ∣ j ∧ j / h^2 ∈ F then (1 : ZMod 2) else 0) = 1

/-- All members of `s` have the same squarefree part.  Stated without a squarefree-part
function: two positive integers share a squarefree part exactly when each becomes the other
after multiplication by a square, which is the form `lem:squareclass` is used in. -/
@[blueprint "def_common_squarefree_part"]
def HasCommonSquarefreePart (s : Finset ℕ) : Prop :=
  ∀ m ∈ s, ∀ n ∈ s, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m * a ^ 2 = n * b ^ 2

/-- The index bound `J = M² max F`, the largest shift for restricted data (`prop:count`). -/
@[blueprint "def_shift_bound"]
def shiftBound (F S : Finset ℕ) : ℕ := S.prod id ^ 2 * F.sup id

/-- The shifted coefficient sum `R_(F,L)(d,s)` in `th:primshift`. -/
@[blueprint "def_primitive_shift_sum"]
def shiftSum (F S : Finset ℕ) (L d s : ℕ) : ZMod 2 :=
  (heckeTensorCoeff F S).sum fun ac w ↦ w * shiftMatrix L (ac.1 * d) (ac.2 * s)

/-- The positivity, coprimality and sign assumptions on an index of `th:primshift`. -/
@[blueprint "def_shift_index"]
def LocalData.ShiftIndex (D : LocalData) (d : ℕ) : Prop :=
  0 < d ∧ d.Coprime (6 * D.M) ∧ ∀ p ∈ D.S, chi p d = D.sigma p

/-- The assertions of `th:primshift` about every argument of `Δ_F` in `H_F(d,t)`. -/
@[blueprint "def_shift_arguments"]
def LocalData.ShiftArguments (D : LocalData) (d : ℕ) (t : ℤ) : Prop :=
  ∀ e ∈ shiftCommonDivisors d t,
    let n := shiftDivisorArgument d t e
    n.natAbs.Coprime D.M ∧ (∀ p ∈ D.S, chi p (-n) = D.sigma p) ∧
      (delta D.F n ≠ 0 → 24 ∣ n + (D.g : ℤ))

/-- The rows or columns up to `2L` of a fixed grade and residue (`lem:rank`). -/
@[blueprint "def_shift_indices"]
def shiftIndices (L h M r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * L)).filter fun d ↦ d ≡ h [MOD 24] ∧ d ≡ r [MOD M]

/-- The submatrix of `V M_L` on the rows of grade `5h₁` and columns of grade `11h₂`,
with prescribed residues modulo `M` (`lem:rank`). -/
@[blueprint "def_hecke_shift_matrix"]
def heckeShiftMatrix (V : HeckeTensor) (L h₁ h₂ M r₀ s₀ : ℕ) :
    Matrix (shiftIndices L (5 * h₁) M r₀) (shiftIndices L (11 * h₂) M s₀) (ZMod 2) :=
  fun d s ↦ heckeShiftEntry V L d s

/-- The primes in the closed real interval `[Y, 2Y]` (`prop:count`). -/
@[blueprint "def_shift_interval_primes"]
def shiftIntervalPrimes (Y : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.ceil Y) (Nat.floor (2 * Y))).filter Nat.Prime

/-- The number `W_a(Y; d₀, s₀)` of ordered prime pairs with the specified signs and
nonzero primitive shift sum (`prop:count`). -/
@[blueprint "def_shift_pair_count"]
def shiftPairCount (D : LocalData) (a d₀ s₀ : ℕ) (Y : ℝ) : ℕ :=
  let primes := shiftIntervalPrimes Y
  ((primes ×ˢ primes).filter fun (p₁, p₂) ↦
    (∀ p ∈ D.S, chi p (d₀ * p₁) = D.sigma p ∧ chi p (s₀ * p₂) = D.sigma p) ∧
      shiftSum D.F D.S a (d₀ * p₁) (s₀ * p₂) = 1).card

end PartitionParityEtaPowers
