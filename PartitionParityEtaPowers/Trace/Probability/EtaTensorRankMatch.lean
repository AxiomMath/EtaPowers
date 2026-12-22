/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Trace.Probability.RestrictedContractionRank

/-! # Matching the ranks in the eta tensor bias estimate -/

public section

open scoped TensorProduct

namespace PartitionParityEtaPowers.Trace

/-- The tensor pairing on the two kernel annihilators has the ambient contraction rank
after applying `xy` to both factors, the rank used in `cor:cosetlaw`. -/
@[blueprint "lem_trace_eta_tensor_rank_match"]
theorem etaTensor_rank_match {U V : Submodule (ZMod 2) EtaForm}
    [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) V] (A : U ⊗[ZMod 2] V) :
    let K₁ := (etaXYKernel U).dualAnnihilator
    let K₂ := (etaXYKernel V).dualAnnihilator
    let pair := ((Module.Dual.eval (ZMod 2) (U ⊗[ZMod 2] V) A).comp
      (TensorProduct.dualDistrib (ZMod 2) U V)).comp (TensorProduct.map K₁.subtype K₂.subtype)
    Module.finrank (ZMod 2) (TensorProduct.curry pair).range = etaXYTensorRank A :=
  contraction_rank_restricted (etaXY.domRestrict U) (etaXY.domRestrict V) A

end PartitionParityEtaPowers.Trace
