/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.ModEq

/-! # Residue classes of comparison multipliers -/

public section

namespace PartitionParityEtaPowers.Reduction

/-- Every grade coprime to six is its own inverse modulo 24 (`lem:dom`). -/
@[blueprint "lem_square_mod_twentyfour"]
theorem mul_self_modEq_one {n : ℕ} (h : n.Coprime 6) : n * n ≡ 1 [MOD 24] := by
  have hr := Nat.mod_modEq n 24
  have hc : (n % 24).Coprime 6 := (hr.of_dvd (by decide : 6 ∣ 24)).gcd_eq.trans h
  have hsmall : ∀ r : Fin 24, (r : ℕ).Coprime 6 → (r : ℕ) * (r : ℕ) ≡ 1 [MOD 24] := by
    decide
  exact (hr.symm.mul hr.symm).trans (hsmall ⟨n % 24, Nat.mod_lt _ (by decide)⟩ hc)

/-- A multiplier taking grade `g'` to `g` also takes the opposite grade to the opposite
of `g` (`lem:dom`). -/
theorem dvd_mul_add_of_grade {k c n g g' : ℕ} (hn : k ∣ n + g') (hc : c * g' ≡ g [MOD k]) :
    k ∣ c * n + g := by
  have h := hn.modEq_zero_nat.mul_left c
  rw [Nat.mul_add, Nat.mul_zero] at h
  exact Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl (c * n)).add hc.symm).trans h)

end PartitionParityEtaPowers.Reduction
