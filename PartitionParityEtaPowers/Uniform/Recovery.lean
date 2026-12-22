/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.GCD.Basic

/-! # Oriented shift witnesses without cancellation -/

@[expose] public section

namespace PartitionParityEtaPowers

/-- An oriented recoverable divisor witness for `prop:count`; the prime is not canceled. -/
@[blueprint "def_uniform_recovery"]
def RecoverableShift (d s c j n p q : ℕ) : Prop :=
  ∃ w e u : ℕ, 0 < w ∧ 0 < e ∧ 0 < u ∧ j * s * q = w + c ^ 2 * u ^ 2 ∧ ¬ p ∣ w ∧
    e ∣ (d * p).gcd w ∧ n * e ^ 2 = d * p * w

end PartitionParityEtaPowers
