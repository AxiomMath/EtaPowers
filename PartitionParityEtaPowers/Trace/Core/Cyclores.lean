/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
public import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
public import PartitionParityEtaPowers.Inputs.Hecke

/-! # Cyclotomic classes in the absolute Galois group -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- The exponent of the action of an absolute automorphism on `m`th roots of unity
(`sec:translation`). The cyclotomic cosets use `m = 24`. -/
@[blueprint "def_trace_cyclores"]
noncomputable def cyclores (m : ℕ) [NeZero m] : Inputs.EtaAbsoluteGalois →* (ZMod m)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) m)).comp
      (MulSemiringAction.toRingAut Inputs.EtaAbsoluteGalois (AlgebraicClosure ℚ))

/-- All cyclotomic classes occur in the absolute Galois group. Used in `sec:translation`. -/
theorem cyclores_surjective (m : ℕ) [NeZero m] : Function.Surjective (cyclores m) :=
  TauCeti.surjective_modularCyclotomicCharacter_rat m

/-- Each finite cyclotomic character is continuous in the Krull topology.
Used in `sec:translation`. -/
theorem cyclores_continuous (m : ℕ) [NeZero m] : Continuous (cyclores m) :=
  modularCyclotomicCharacter.continuous _

end PartitionParityEtaPowers.Trace
