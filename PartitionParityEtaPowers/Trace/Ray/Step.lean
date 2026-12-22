/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PartitionParityEtaPowers.Eta

/-!
# The linear fractional step of the ray law

Multiplication by the chosen prime above seven acts on the coordinate by a cyclic
linear fractional transformation.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Trace

/-- The step `(z - 3)/(1 + 2z)` on residues modulo `2L`. Used in `thm:law`. -/
@[blueprint "def_ray_t"]
def rayStep (k : ℕ) (z : ZMod (2 * etaL k)) : ZMod (2 * etaL k) :=
  (z - 3) * (1 + 2 * z)⁻¹

/-- The reverse step `(z + 3)/(1 - 2z)` on residues modulo `2L`. Used in `thm:law`. -/
def rayStepInv (k : ℕ) (z : ZMod (2 * etaL k)) : ZMod (2 * etaL k) :=
  (z + 3) * (1 - 2 * z)⁻¹

/-- The even orbit through zero, indexed by residues modulo `L`. Used in `thm:law`. -/
def rayOrbit (k : ℕ) (h : ZMod (etaL k)) : ZMod (2 * etaL k) :=
  ((rayStep k)^[2 * h.val]) 0

end PartitionParityEtaPowers.Trace
