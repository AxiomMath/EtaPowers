/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.TraceAlgebra

/-! # Realization of the finite Hecke traces -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- A completed trace realizes the compatible family if its action on each finite window
agrees with the window trace after Galois restriction. Used for the trace in `sec:translation`. -/
@[blueprint "def_trace_realizes"]
def TraceRealizes (i : Inputs.MonskyHeckeAction) (c : Inputs.CmmEtaTrace)
    (t : GroupTrace Inputs.EtaAbsoluteGalois Inputs.EtaHeckeCompleted) : Prop :=
  ∀ (g : Inputs.EtaAbsoluteGalois) (d : ℕ) (f : Inputs.etaCoprimeSpan)
    (f' : Inputs.etaCoprimeTrunc d), f.val = f'.val →
      (i.act (t g) f).val = ((c.window d).traceAction g f').val

end PartitionParityEtaPowers.Trace
