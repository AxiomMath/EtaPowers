/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Linarith

/-!
# The quadratic field for the ray law

The rational quadratic algebra of parameter pair `(-6, 0)` and its ring of integers.
-/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- The field `ℚ(√-6)` for the ray class calculation in `sec:law`. -/
@[blueprint "def_ray_quadratic_field"]
abbrev RayField := QuadraticAlgebra ℚ (-6) 0

/-- The equation `r ^ 2 = -6` has no rational solution. Used in `sec:law`. -/
instance rayFieldNoRoot : Fact (∀ r : ℚ, r ^ 2 ≠ -6 + 0 * r) := by
  refine ⟨fun r hr ↦ ?_⟩
  have h := sq_nonneg r
  linarith

/-- The field structure on the quadratic algebra `ℚ(√-6)`. Used in `sec:law`. -/
instance rayFieldField : Field RayField :=
  inferInstanceAs (Field (QuadraticAlgebra ℚ (-6) 0))

/-- The quadratic extension `ℚ(√-6)` is finite over `ℚ`. Used in `sec:law`. -/
instance rayFieldNumberField : NumberField RayField where
  to_charZero := inferInstanceAs (CharZero (QuadraticAlgebra ℚ (-6) 0))
  to_finiteDimensional := inferInstanceAs (FiniteDimensional ℚ (QuadraticAlgebra ℚ (-6) 0))

/-- The quadratic generator `ω = √-6` as an algebraic integer of `RayField`. Used in `sec:law`. -/
def integralOmega : 𝓞 RayField :=
  ⟨QuadraticAlgebra.omega,
    QuadraticAlgebra.isIntegral_omega ⟨(-6 : ℤ), by norm_num⟩ ⟨(0 : ℤ), by simp⟩⟩

end PartitionParityEtaPowers.Trace
