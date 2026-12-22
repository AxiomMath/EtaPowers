/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import PartitionParityEtaPowers.Reduction.ComparisonGrade
import Mathlib.NumberTheory.Divisors

/-! # Multiplication of the two tensor grades -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

private theorem sq_modEq_one_of_coprime_six {e : ℕ} (he : e.Coprime 6) :
    e ^ 2 ≡ 1 [MOD 24] := by
  simpa only [pow_two] using Reduction.mul_self_modEq_one he

private theorem divisor_quotient_grade {x y a b e : ℕ}
    (hx : x.Coprime 6) (hy : y.Coprime 6) (ha : x ≡ a [MOD 24]) (hb : y ≡ b [MOD 24])
    (he : e ∈ (x.gcd y).divisors) :
    (x * y / e ^ 2).Coprime 6 ∧ x * y / e ^ 2 ≡ a * b [MOD 24] := by
  have heg := Nat.dvd_of_mem_divisors he
  have hex := heg.trans (Nat.gcd_dvd_left x y)
  have hey := heg.trans (Nat.gcd_dvd_right x y)
  have hsq : e ^ 2 ∣ x * y := by simpa only [pow_two] using Nat.mul_dvd_mul hex hey
  have hq := Nat.div_mul_cancel hsq
  refine ⟨(hx.mul_left hy).of_dvd_left ⟨e ^ 2, hq.symm⟩, ?_⟩
  have hgrade := sq_modEq_one_of_coprime_six (hx.of_dvd_left hex)
  calc
    x * y / e ^ 2 ≡ (x * y / e ^ 2) * e ^ 2 [MOD 24] := by
      simpa only [mul_one] using hgrade.symm.mul_left (x * y / e ^ 2)
    _ ≡ a * b [MOD 24] := by rw [hq]; exact ha.mul hb

/-- Multiplying Hecke tensors multiplies their grades, because all divisor reductions
are by squares of units modulo 24 (`sec:seed`). -/
@[blueprint "lem_rows_tensor_grade"]
theorem tensor_grade_mul (V W : HeckeTensor) (a b c d : ℕ)
    (hV : ∀ p ∈ V.support, p.1.Coprime 6 ∧ p.2.Coprime 6 ∧
      p.1 ≡ a [MOD 24] ∧ p.2 ≡ c [MOD 24])
    (hW : ∀ p ∈ W.support, p.1.Coprime 6 ∧ p.2.Coprime 6 ∧
      p.1 ≡ b [MOD 24] ∧ p.2 ≡ d [MOD 24]) :
    ∀ p ∈ (heckeTensorMul V W).support, p.1.Coprime 6 ∧ p.2.Coprime 6 ∧
      p.1 ≡ a * b [MOD 24] ∧ p.2 ≡ c * d [MOD 24] := by
  intro p hp
  simp only [heckeTensorMul, Finsupp.sum] at hp
  obtain ⟨v, hv, hp⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
  obtain ⟨w, hw, hp⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
  obtain ⟨e, he, hp⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
  obtain ⟨f, hf, hp⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
  have hp' := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  subst p
  obtain ⟨hv₁, hv₂, hva, hvc⟩ := hV v hv
  obtain ⟨hw₁, hw₂, hwb, hwd⟩ := hW w hw
  obtain ⟨h₁, hg₁⟩ := divisor_quotient_grade hv₁ hw₁ hva hwb he
  obtain ⟨h₂, hg₂⟩ := divisor_quotient_grade hv₂ hw₂ hvc hwd hf
  exact ⟨h₁, h₂, hg₁, hg₂⟩

end PartitionParityEtaPowers.Rows
