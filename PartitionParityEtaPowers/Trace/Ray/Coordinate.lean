/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Trace.Ray.Representations

/-!
# The ideal coordinate for the ray law

On a nonprincipal ideal prime to six, the coordinate is the quotient of the two
integer coordinates of a generator after multiplication by the ramified prime at two.
-/

@[expose] public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- Nonzero nonprincipal integral ideals prime to six, the domain of the ideal-coordinate formula.
Used in `thm:law`. -/
def RayCoordinateDomain (I : Ideal (𝓞 RayField)) : Prop :=
  I ≠ ⊥ ∧ rayPrimeToSix I ∧ ¬ I.IsPrincipal

/-- The residue `n/v` from a generator of `rayP 2 * I` with odd `v`, or zero if there is no such
generator. On nonprincipal ideals prime to six the choice is immaterial. Used in `thm:law`. -/
@[blueprint "def_ray_z"]
noncomputable def rayZ (k : ℕ) (I : Ideal (𝓞 RayField)) : ZMod (2 * etaL k) := by
  classical
  exact if h : ∃ nv : ℤ × ℤ, rayNormGenerator I nv.1 nv.2 ∧ Odd nv.2 then
    let nv := Classical.choose h
    (nv.1 : ZMod (2 * etaL k)) * (nv.2 : ZMod (2 * etaL k))⁻¹
  else 0

end PartitionParityEtaPowers.Trace
