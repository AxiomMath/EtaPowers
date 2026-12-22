/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import PartitionParityEtaPowers.Shifts.Modular.EtaPartitionInverse

/-! # Reduction of the level-nine expansion modulo two -/

public section

namespace PartitionParityEtaPowers.Shifts

/-- Reduction of the level-nine Laurent expansion gives the eta inverse and hence the
signed partition coefficients (`lem:coeff`). -/
@[blueprint "lem_level_nine_reduction"]
theorem levelNineReduction :
    levelNineSeries.map (Int.castRingHom (ZMod 2)) = (etaSeries : LaurentSeries (ZMod 2))⁻¹ ∧
      ∀ t : ℤ, (levelNineSeries.coeff t : ZMod 2) = partCoeff t := by
  let U := PowerSeries.pentagonalSeries ℤ
  let E := PowerSeries.mk fun n : ℕ ↦
    if n = 0 then (1 : ℤ) else 240 * (ArithmeticFunction.sigma 3 n : ℤ)
  let V := PowerSeries.invOfUnit (U.expand 3 (by decide)) 1
  let r := Int.castRingHom (ZMod 2)
  let ψ := PowerSeries.map r
  let A := E.expand 3 (by decide) * V ^ 8
  have hrE : ψ E = 1 := by
    ext n
    have h240 : (240 : ZMod 2) = 0 := by decide
    by_cases hn : n = 0 <;> simp [ψ, E, r, PowerSeries.coeff_one, hn, h240]
  have hVA : U.expand 3 (by decide) * V = 1 := by
    apply PowerSeries.mul_invOfUnit
    have hzero : pentagonal 0 = 0 := by simp [pentagonal_def]
    rw [PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hzero]
    simp [U]
  have hAV : ψ A = (ψ V) ^ 8 := by
    simp only [ψ, A, map_mul, map_pow, PowerSeries.map_expand]
    change (ψ E).expand 3 _ * _ = _
    rw [hrE, map_one, one_mul]
  have hV : (ψ U).expand 24 (by decide) * (ψ V) ^ 8 = 1 := by
    have h1 : (ψ U).expand 3 (by decide) * ψ V = 1 := by
      simpa only [ψ, map_mul, PowerSeries.map_expand, map_one] using congrArg ψ hVA
    have hpow : (ψ U).expand 24 (by decide) = ((ψ U).expand 3 (by decide)) ^ 8 := by
      have hF :=
        PowerSeries.map_iterateFrobenius_expand 2 (by decide) ((ψ U).expand 3 (by decide)) 3
      have hid : iterateFrobenius (ZMod 2) 2 3 = RingHom.id _ := Subsingleton.elim _ _
      simpa only [hid, PowerSeries.map_id, id_eq, ← PowerSeries.expand_mul,
        show (2 ^ 3 : ℕ) = 8 by decide, show (8 * 3 : ℕ) = 24 by decide] using hF
    rw [hpow, ← mul_pow, h1, one_pow]
  let q : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
  have hA :
      levelNineSeries.map r = q * ((ψ A : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) := by
    ext t
    change r ((HahnSeries.single (-1 : ℤ) 1 * (A : LaurentSeries ℤ)).coeff t) = _
    simp only [q, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, ψ]
    split <;> simp [PowerSeries.coeff_map]
  have hmain : levelNineSeries.map r = (etaSeries : LaurentSeries (ZMod 2))⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    have hX : ((PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) * q = 1 := by
      simp [q, HahnSeries.single_mul_single]
    rw [etaPartitionInverse.1, hA, hAV, PowerSeries.coe_mul, mul_mul_mul_comm, hX, one_mul]
    rw [← PowerSeries.coe_mul, hV, PowerSeries.coe_one]
  exact ⟨hmain, fun t ↦ (congrArg (fun G : LaurentSeries (ZMod 2) ↦ G.coeff t) hmain).trans
    (etaPartitionInverse.2 t)⟩

end PartitionParityEtaPowers.Shifts
