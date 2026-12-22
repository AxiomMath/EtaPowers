/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Core.Cyclores

/-! # Simultaneous arithmetic Frobenius representatives -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- A representative of arithmetic Frobenius at `p` in `sec:translation` has cyclotomic
residue `p` modulo 24 and restricts to an arithmetic Frobenius in every permitted field,
not just in the fields used to define the trace. -/
def IsSimultaneousFrob (p : ℕ) (u : Inputs.EtaAbsoluteGalois) : Prop :=
  (cyclores 24 u : ZMod 24) = (p : ZMod 24) ∧
    ∀ K : Inputs.EtaGaloisField, K.IsFrobenius p (K.restrict u)

end PartitionParityEtaPowers.Trace
