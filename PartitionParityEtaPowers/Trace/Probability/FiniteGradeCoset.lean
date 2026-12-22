/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PartitionParityEtaPowers.Trace.Core.Cyclores

/-! # Finite cyclotomic grade cosets -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- The image of absolute cyclotomic grade `b` in a finite Galois field containing
a primitive twenty-fourth root of unity, used for finite sampling in `sec:translation`. -/
@[blueprint "def_trace_finite_grade_coset"]
noncomputable def finiteGradeCoset (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (_hζ : ∃ ζ : L, IsPrimitiveRoot ζ 24)
    (b : (ZMod 24)ˣ) : Set (L ≃ₐ[ℚ] L) :=
  (AlgEquiv.restrictNormalHom L) '' {g : Inputs.EtaAbsoluteGalois | cyclores 24 g = b}

end PartitionParityEtaPowers.Trace
