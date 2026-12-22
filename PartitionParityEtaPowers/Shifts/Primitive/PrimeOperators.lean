/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Local operators on prime exponents -/

@[expose] public section

namespace PartitionParityEtaPowers.Shifts

/-- The basis vector at a signed index, extended by zero at negative indices.
Used in `eq:primcoeff`. -/
@[blueprint "not_primitive_prime_basis"]
noncomputable def signedPrimeBasis (i : ℤ) : ℕ →₀ ZMod 2 :=
  if 0 ≤ i then Finsupp.single i.toNat 1 else 0

scoped notation "E[" i "]" => signedPrimeBasis i

/-- The shift by two in both directions, with an extra copy of the basis vector at zero.
Used in `eq:primcoeff`. -/
@[blueprint "def_primitive_prime_shift"]
noncomputable def primeExponentShift : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun i : ℕ ↦
    E[(i : ℤ) + 2] + E[(i : ℤ) - 2] + if i = 0 then E[0] else 0

/-- Keep exponents at least `t` of the same parity as `t`, then shift them by `λ - t`.
Used in `eq:primcoeff`. -/
@[blueprint "def_primitive_prime_slice"]
noncomputable def primeExponentSlice (t l : ℕ) : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun i : ℕ ↦
    if t ≤ i ∧ i ≡ t [MOD 2] then E[(i : ℤ) - (t : ℤ) + (l : ℤ)] else 0

end PartitionParityEtaPowers.Shifts
