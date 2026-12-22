/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public meta import Lean.Attributes

/-! # Blueprint labels

The string in `@[blueprint "label"]` links a declaration to the corresponding node in the book.
This is elaborator metadata; it adds no mathematical declarations to the proof.
-/

public meta section

open Lean

/-- Attach a blueprint node's label to its Lean declaration. -/
syntax (name := blueprint) "blueprint " str : attr

/-- The blueprint label recorded for a declaration can be read with `getParam?`. -/
initialize blueprintLabelAttr : ParametricAttribute String ← registerParametricAttribute {
  name := `blueprint
  descr := "label of the corresponding blueprint node"
  getParam := fun _ stx => do
    let some label := stx[1].isStrLit? | throwError "expected a blueprint label string"
    return label
}
