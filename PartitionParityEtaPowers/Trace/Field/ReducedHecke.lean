/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PartitionParityEtaPowers.Inputs.Hecke

/-! # The reduced completed Hecke algebra -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- The two-variable Hecke algebra modulo the extended `h`th power of `(X, Y)`, the
reduction used to detect coefficients in `prop:transfer`. -/
@[blueprint "def_field_reduced_hecke"]
abbrev ReducedHecke (h : ℕ) :=
  Inputs.EtaHeckeCompleted ⧸
    Ideal.map (algebraMap Inputs.EtaHeckeR Inputs.EtaHeckeCompleted) (Inputs.etaHeckeMaxIdeal ^ h)

end PartitionParityEtaPowers.Trace
