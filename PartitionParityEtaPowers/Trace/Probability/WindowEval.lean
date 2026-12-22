/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke

/-! # Coefficient evaluation of a window trace -/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- The coefficient of `q` after the trace action on `V` in a finite Hecke window.
This evaluates the functionals sampled in `cor:cosetlaw`. -/
@[blueprint "def_trace_window_eval"]
noncomputable def windowEval {d : ℕ} (W : Inputs.CmmTraceWindow d)
    (V : Submodule (ZMod 2) EtaForm) (hV : V ≤ Inputs.etaCoprimeTrunc d)
    (σ : W.field.E ≃ₐ[ℚ] W.field.E) : Module.Dual (ZMod 2) V :=
  (etaEval (Inputs.etaCoprimeTrunc d) 1).comp ((W.act (W.trace σ)).comp (Submodule.inclusion hV))

end PartitionParityEtaPowers.Trace
