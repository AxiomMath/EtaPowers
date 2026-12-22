/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Unramified.Locus
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.TraceAlgebra

/-!
# Literature inputs for the Hecke action and its Galois trace

The predicates below isolate the results of Monsky and Charlton–Mauth–Medvedovsky used on
eta powers. The trace is given on the actual finite Hecke algebras of the degree windows,
with compatibility tested on the absolute Galois group of `ℚ`. No degree bounds on the
Galois fields or conclusions about prime distributions are part of the trace input.
-/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Inputs

/-- Monsky's space `W`, the span of positive powers of `C` prime to six.
Used in `sec:translation`. -/
@[blueprint "def_eta_coprime_span"]
def etaCoprimeSpan : Submodule (ZMod 2) EtaForm :=
  Submodule.span (ZMod 2) (Set.range fun j : {j : ℕ // j.Coprime 6} ↦ etaSeries ^ j.val)

/-- The degree window in Monsky's `W` with exponents strictly less than `a`. Used in `sec:seed`. -/
@[blueprint "def_eta_coprime_trunc"]
def etaCoprimeTrunc (a : ℕ) : Submodule (ZMod 2) EtaForm :=
  Submodule.span (ZMod 2)
    (Set.range fun j : {j : Fin a // j.val.Coprime 6} ↦ etaSeries ^ j.val.val)

instance (a : ℕ) : FiniteDimensional (ZMod 2) (etaCoprimeTrunc a) :=
  FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range _)

/-- Monsky's space `W⁵`, spanned by the powers of `C` with exponent `5` modulo six.
Used in `lem:kerthirteen`. -/
@[blueprint "def_eta_w5"]
def etaW5 : Submodule (ZMod 2) EtaForm :=
  Submodule.span (ZMod 2) (Set.range fun m : ℕ ↦ etaSeries ^ (6 * m + 5))

/-- Monsky, Theorem 2.17: on a power prime to six, `T_p` does not increase degree in `C`
and multiplies its grade by `p`. Used in `sec:seed`. -/
@[blueprint "thm_ext_monsky_degree_bound"]
def EtaMonskyDegreeBound : Prop :=
  ∀ p j : ℕ, p.Prime → 3 < p → j.Coprime 6 →
    etaHecke p (etaSeries ^ j) ∈ etaTrunc (j + 1) (p * j % 24)

/-- The binary-to-quaternary digit map of Monsky, Definition 2.21. Used in `lem:kerthirteen`. -/
def etaBitSpread (r : ℕ) : ℕ := (r.bitIndices.map fun i ↦ 4 ^ i).sum

/-- The monomial `[r,s,G]` of Monsky, Definition 2.23. Used in `lem:kerthirteen`. -/
@[blueprint "def_eta_monsky_monomial"]
def etaMonskyMonomial (r s : ℕ) : EtaForm :=
  etaSeries ^ (5 + 6 * etaBitSpread r + 12 * etaBitSpread s)

/-- Monsky's filtration `S_n` of `W⁵`, spanned by the monomials of height less than `n`.
Used in `lem:kerthirteen`. -/
@[blueprint "def_eta_height_span"]
def etaHeightSpan (n : ℕ) : Submodule (ZMod 2) EtaForm :=
  Submodule.span (ZMod 2) <|
    Set.range fun a : {a : ℕ × ℕ // a.1 + a.2 < n} ↦ etaMonskyMonomial a.val.1 a.val.2

/-- The span of monomials preceding `[r,s,G]`, ordered first by height and then by `s`.
Used in `lem:kerthirteen`. -/
@[blueprint "def_eta_earlier_monomials"]
def etaEarlierMonomials (r s : ℕ) : Submodule (ZMod 2) EtaForm :=
  Submodule.span (ZMod 2) <| Set.range fun a :
    {a : ℕ × ℕ // a.1 + a.2 < r + s ∨ (a.1 + a.2 = r + s ∧ a.2 < s)} ↦
      etaMonskyMonomial a.val.1 a.val.2

/-- Monsky, Theorem 2.24: `T₇ [r,s,G]` has last monomial `[r-1,s,G]` if `r > 0`.
Used in `lem:kerthirteen`. -/
@[blueprint "thm_ext_monsky_leading_x"]
def EtaMonskyLeadingX : Prop :=
  ∀ r s : ℕ, 0 < r →
    etaHecke 7 (etaMonskyMonomial r s) - etaMonskyMonomial (r - 1) s ∈
      etaEarlierMonomials (r - 1) s

/-- Monsky, Lemma 4.8 and Theorem 4.9: `T₇` and `T₁₃` lower the height filtration.
Used in `lem:kerthirteen`. -/
@[blueprint "thm_ext_monsky_height_lowering"]
def EtaMonskyHeightLowering : Prop :=
  ∀ (n : ℕ) (f : EtaForm), f ∈ etaHeightSpan (n + 1) →
    etaHecke 7 f ∈ etaHeightSpan n ∧ etaHecke 13 f ∈ etaHeightSpan n

/-- Monsky, Corollary 4.13 and Theorem 4.14: a basis of `W⁵` adapted to `T₇`, `T₁₃`
and the height filtration. Used in `lem:kerthirteen`. -/
@[blueprint "thm_ext_monsky_adapted_basis"]
def EtaMonskyAdaptedBasis : Prop :=
  ∃ m : Module.Basis (ℕ × ℕ) (ZMod 2) etaW5,
    (m (0, 0)).val = etaSeries ^ 5 ∧
    (∀ r s : ℕ, etaHecke 7 (m (r, s)).val = if r = 0 then 0 else (m (r - 1, s)).val) ∧
    (∀ r s : ℕ, etaHecke 13 (m (r, s)).val = if s = 0 then 0 else (m (r, s - 1)).val) ∧
    ∀ n : ℕ, etaHeightSpan n = Submodule.span (ZMod 2)
      (Set.range fun a : {a : ℕ × ℕ // a.1 + a.2 < n} ↦ (m a.val).val)

/-- The Jacobi cube identity in the form `C³ = ∑_{v > 0, odd} q^(3v²)` modulo two;
see CMM, equations (2.3), (2.5), and (2.6). Used in `eq:thetaker`. -/
@[blueprint "thm_ext_eta_jacobi_cube"]
def EtaJacobiCube : Prop := by
  classical
  exact etaSeries ^ 3 = PowerSeries.mk fun n ↦ if ∃ v : ℕ, Odd v ∧ n = 3 * v ^ 2 then 1 else 0

/-- Charlton–Mauth–Medvedovsky, Proposition 6.1, specialized to `α₅ = C⁵`.
Used in `sec:translation`. -/
@[blueprint "thm_ext_cmm_five_coefficients"]
def EtaCmmFiveCoefficients : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (etaCoeff 5 p = 1 ↔ p % 24 = 5)

/-- The ring `R = 𝔽₂[[x,y]]` in `sec:translation`. -/
abbrev EtaHeckeR := MvPowerSeries (Fin 2) (ZMod 2)

/-- The first formal parameter, acting by `T₇`. Used in `sec:translation`. -/
def etaHeckeX : EtaHeckeR := MvPowerSeries.X 0

/-- The second formal parameter, acting by `T₁₃`. Used in `sec:translation`. -/
def etaHeckeY : EtaHeckeR := MvPowerSeries.X 1

/-- The ideal `(x,y)` in the power series ring. Used in `sec:translation`. -/
def etaHeckeMaxIdeal : Ideal EtaHeckeR := Ideal.span {etaHeckeX, etaHeckeY}

/-- The model `R[ε]/(ε²)` for the completed Hecke algebra on `W`. Used in `sec:translation`. -/
@[blueprint "def_eta_hecke_completed"]
abbrev EtaHeckeCompleted := TrivSqZeroExt EtaHeckeR EtaHeckeR

/-- The element `Z = λ + ε`, which acts by `T₅` in Monsky's presentation.
Used in `sec:translation`. -/
def etaHeckeZ (l : EtaHeckeR) : EtaHeckeCompleted :=
  TrivSqZeroExt.inl l + TrivSqZeroExt.inr 1

/-- The `R`-linear second coordinate, equally in the bases `(1,ε)` and `(1,Z)`.
Used in `sec:translation`. -/
def etaHeckeSecond : EtaHeckeCompleted →ₗ[EtaHeckeR] EtaHeckeR := TrivSqZeroExt.sndHom _ _

/-- Monsky's faithful completed action on `W`, with the two types of prime Hecke operators
in Theorem 5.5. The square-zero presentation is the one in Corollary 4.21 and §5.
Used in `sec:translation`. -/
@[blueprint "def_monsky_hecke_action"]
structure MonskyHeckeAction where
  /-- The series `λ` for which `ε = T₅ + λ(T₇,T₁₃)`. Used in `sec:translation`. -/
  lambda : EtaHeckeR
  /-- `λ` has zero constant coefficient. Used in `sec:translation`. -/
  lambda_mem : lambda ∈ etaHeckeMaxIdeal
  /-- The action on the actual subspace of formal series. Used in `sec:translation`. -/
  act : EtaHeckeCompleted →ₐ[ZMod 2] Module.End (ZMod 2) etaCoprimeSpan
  /-- Theorem 5.3: the action is faithful. Used in `sec:translation`. -/
  faithful : Function.Injective act
  /-- Identification of the action of `x`. Used in `sec:translation`. -/
  act_x (f : etaCoprimeSpan) : (act (algebraMap EtaHeckeR EtaHeckeCompleted etaHeckeX) f).val =
    etaHecke 7 f.val
  /-- Identification of the action of `y`. Used in `sec:translation`. -/
  act_y (f : etaCoprimeSpan) : (act (algebraMap EtaHeckeR EtaHeckeCompleted etaHeckeY) f).val =
    etaHecke 13 f.val
  /-- Identification of the action of `Z`. Used in `sec:translation`. -/
  act_z (f : etaCoprimeSpan) : (act (etaHeckeZ lambda) f).val = etaHecke 5 f.val
  /-- Theorem 5.5(1): primes of grade `1` modulo six act by an element of `(x,y)`.
  Used in `sec:translation`. -/
  prime_one (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) (h : p % 6 = 1) :
    ∃ r ∈ etaHeckeMaxIdeal, ∀ f : etaCoprimeSpan,
      (act (algebraMap EtaHeckeR EtaHeckeCompleted r) f).val = etaHecke p f.val
  /-- Theorem 5.5(2): primes of grade `5` modulo six act by `Z` times a series.
  Used in `sec:translation`. -/
  prime_five (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) (h : p % 6 = 5) :
    ∃ r : EtaHeckeR, ∀ f : etaCoprimeSpan,
      (act (etaHeckeZ lambda * algebraMap EtaHeckeR EtaHeckeCompleted r) f).val =
        etaHecke p f.val

/-- Existence of Monsky's faithful presentation, Corollary 4.21 and Theorems 5.3–5.5.
Used in `sec:translation`. -/
@[blueprint "thm_ext_monsky_hecke_action"]
def HasMonskyHeckeAction : Prop := Nonempty MonskyHeckeAction

/-- The absolute Galois group of `ℚ`, used to compare restrictions to different fields.
Used in `sec:seed`. -/
abbrev EtaAbsoluteGalois := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- A finite Galois subextension of `ℚ̄/ℚ` unramified at every prime greater than three.
Used in `sec:seed`. -/
@[blueprint "def_eta_galois_field"]
structure EtaGaloisField where
  /-- The subfield of the fixed algebraic closure. Used in `sec:seed`. -/
  E : IntermediateField ℚ (AlgebraicClosure ℚ)
  /-- Finiteness over the rationals. Used in `sec:seed`. -/
  [numberField : NumberField E]
  /-- Normality and separability over the rationals. Used in `sec:seed`. -/
  [galois : IsGalois ℚ E]
  /-- Unramifiedness outside `2,3` at the finite primes. Used in `sec:seed`. -/
  unramified : ∀ p : ℕ, p.Prime → 3 < p →
    Algebra.IsUnramifiedIn (NumberField.RingOfIntegers E) (Ideal.span {(p : ℤ)})

attribute [instance] EtaGaloisField.numberField EtaGaloisField.galois

/-- Restriction of absolute automorphisms to the given subextension. Used in `sec:seed`. -/
def EtaGaloisField.restrict (K : EtaGaloisField) : EtaAbsoluteGalois →* (K.E ≃ₐ[ℚ] K.E) :=
  AlgEquiv.restrictNormalHom K.E

/-- `σ` represents arithmetic Frobenius at `p`, witnessed by a prime of the ring of integers
above `(p)`. Used in `sec:seed`. -/
def EtaGaloisField.IsFrobenius (K : EtaGaloisField) (p : ℕ) (σ : K.E ≃ₐ[ℚ] K.E) : Prop :=
  ∃ P : Ideal (NumberField.RingOfIntegers K.E), P.IsPrime ∧
    P.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ σ P

/-- The subalgebra of endomorphisms of the degree window generated by the actual prime
Hecke operators away from six. The operators are specified via their unrestricted action.
Used in `sec:seed`. -/
@[blueprint "def_eta_window_hecke_algebra"]
def etaWindowHeckeAlgebra (a : ℕ) : Subalgebra (ZMod 2) (Module.End (ZMod 2) (etaCoprimeTrunc a)) :=
  Algebra.adjoin (ZMod 2) {T | ∃ p : ℕ, p.Prime ∧ 3 < p ∧
    ∀ f : etaCoprimeTrunc a, (T f).val = etaHecke p f.val}

/-- One finite fiber of the determinant-one pseudorepresentation in CMM, §6.1(v) and
(viii)–(ix), restricted to a stable degree window. The coefficient ring is identified
faithfully with the concrete Hecke algebra of that window. Used in `sec:seed`. -/
@[blueprint "def_cmm_trace_window"]
structure CmmTraceWindow (a : ℕ) where
  /-- The extension through which this finite trace factors. Used in `sec:seed`. -/
  field : EtaGaloisField
  /-- A presentation of the commutative Hecke algebra of the window. Used in `sec:seed`. -/
  A : Type
  /-- The ring of trace values. Used in `sec:seed`. -/
  [commRing : CommRing A]
  /-- The coefficient algebra over `𝔽₂`. Used in `sec:seed`. -/
  [algebra : Algebra (ZMod 2) A]
  /-- Action on the window. Used in `sec:seed`. -/
  act : A →ₐ[ZMod 2] Module.End (ZMod 2) (etaCoprimeTrunc a)
  /-- The action identifies `A` with its image. Used in `sec:seed`. -/
  faithful : Function.Injective act
  /-- Its image is the algebra generated by the prime operators. Used in `sec:seed`. -/
  range_act : act.range = etaWindowHeckeAlgebra a
  /-- The trace of Definition 3.7 of CMM, in characteristic two. Used in `sec:translation`. -/
  trace : GroupTrace (field.E ≃ₐ[ℚ] field.E) A
  /-- At unramified arithmetic Frobenius, the trace acts as `T_p`. Used in `sec:seed`. -/
  frobenius (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) (σ : field.E ≃ₐ[ℚ] field.E)
      (hσ : field.IsFrobenius p σ) (f : etaCoprimeTrunc a) :
    (act (trace σ) f).val = etaHecke p f.val

attribute [instance] CmmTraceWindow.commRing CmmTraceWindow.algebra

instance {a : ℕ} (W : CmmTraceWindow a) : Finite W.A := by
  let : Finite (etaCoprimeTrunc a) := Module.finite_of_finite (ZMod 2)
  exact Finite.of_injective (fun (r : W.A) (f : etaCoprimeTrunc a) ↦ W.act r f)
    (LinearMap.coe_injective.comp W.faithful)

/-- Pullback of the finite trace action to an automorphism of the fixed algebraic closure.
Used in `sec:translation`. -/
def CmmTraceWindow.traceAction {a : ℕ} (W : CmmTraceWindow a) (g : EtaAbsoluteGalois) :
    Module.End (ZMod 2) (etaCoprimeTrunc a) :=
  W.act (W.trace (W.field.restrict g))

/-- The compatible finite fibers of CMM's single trace `t₉`. Compatibility is measured on
forms common to two windows, after restriction from the same absolute automorphism.
Used in `sec:translation`. -/
@[blueprint "def_cmm_eta_trace"]
structure CmmEtaTrace where
  /-- One finite trace at each degree cutoff. Used in `sec:translation`. -/
  window (a : ℕ) : CmmTraceWindow a
  /-- Both actions are restrictions of the same level-nine trace action.
  Used in `sec:translation`. -/
  compatible (a b : ℕ) (g : EtaAbsoluteGalois) (f : EtaForm)
      (ha : f ∈ etaCoprimeTrunc a) (hb : f ∈ etaCoprimeTrunc b) :
    ((window a).traceAction g ⟨f, ha⟩).val = ((window b).traceAction g ⟨f, hb⟩).val

/-- Existence of the finite-fiber trace from CMM §6.1, after restriction to the
degree windows stable by Monsky's Theorem 2.17. Used in `sec:translation`. -/
@[blueprint "thm_ext_cmm_eta_trace"]
def HasCmmEtaTrace : Prop := Nonempty CmmEtaTrace

end PartitionParityEtaPowers.Inputs
