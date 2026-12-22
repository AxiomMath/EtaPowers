/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Topology.Defs.Filter
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import PartitionParityEtaPowers.Common.FrobeniusCounts
import PartitionParityEtaPowers.Inputs.Field
import PartitionParityEtaPowers.Trace.Ray.QuadraticField
import PartitionParityEtaPowers.Trace.RayClass.Event
import PartitionParityEtaPowers.Trace.RayClass.GoverningField
import PartitionParityEtaPowers.Trace.RayClass.PrimeLaw
import PartitionParityEtaPowers.Trace.RayClass.ScalarGroup
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-! # Exceptional prime frequencies at a fixed cutoff -/

public section

open Filter
open scoped NumberField Topology

namespace PartitionParityEtaPowers.Trace

open Inputs

private theorem ideal_count_cutoff_split (B : Type*) [Field B] [NumberField B] [Algebra RayField B]
    (D : Set (B ≃ₐ[RayField] B)) (X : ℝ) (hX : 3 ≤ X) :
    Nat.card {P : Ideal (𝓞 RayField) // (P.absNorm : ℝ) ∈ Set.Ioc 3 X ∧
      IsUnramifiedFrobeniusIn RayField B D P} + frobeniusPrimeIdealCount RayField B D 3 =
    frobeniusPrimeIdealCount RayField B D X := by
  let S (Y : ℝ) : Set (Ideal (𝓞 RayField)) := {P |
    IsUnramifiedFrobeniusIn RayField B D P ∧ (P.absNorm : ℝ) ≤ Y}
  have hsub : S 3 ⊆ S X := fun _ h ↦ ⟨h.1, h.2.trans hX⟩
  have hfin : (S X).Finite := by
    have hfinite : {P : Ideal (𝓞 RayField) | P.absNorm ≤ ⌊X⌋₊}.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_le _
    apply hfinite.subset
    intro P hP
    exact (Nat.le_floor_iff ((by norm_num : (0 : ℝ) ≤ 3).trans hX)).mpr hP.2
  have hset : S X \ S 3 = {P : Ideal (𝓞 RayField) | (P.absNorm : ℝ) ∈ Set.Ioc 3 X ∧
      IsUnramifiedFrobeniusIn RayField B D P} := by
    ext P
    constructor
    · rintro ⟨⟨hF, hN⟩, hnot⟩
      exact ⟨⟨lt_of_not_ge (fun h ↦ hnot ⟨hF, h⟩), hN⟩, hF⟩
    · rintro ⟨⟨h₃, hN⟩, hF⟩
      exact ⟨⟨hF, hN⟩, fun h ↦ h₃.not_ge h.2⟩
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub (ht := hfin)
  rw [hset] at hcard
  exact hcard

private noncomputable def exceptionalCount (k : ℕ) (E : Set (Fin (etaL k / 2) → ZMod 2))
    (X : ℝ) : ℕ := by
  classical
  exact ((etaPrimesUpTo X 11).filter (fun p ↦ etaExceptionalEval k p ∈ E)).card

private theorem prime_count_cutoff (k : ℕ) (E : Set (Fin (etaL k / 2) → ZMod 2))
    (X : ℝ) (hX : 0 ≤ X) :
    Nat.card {p : ℕ // (p : ℝ) ∈ Set.Ioc (3 : ℝ) X ∧ p.Prime ∧ p % 24 = 11 ∧
      etaExceptionalEval k p ∈ E} = exceptionalCount k E X := by
  classical
  rw [exceptionalCount, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  simp only [Set.mem_Ioc, etaPrimesUpTo, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff hX]
  constructor
  · rintro ⟨⟨_, hX⟩, hp, hmod, hE⟩
    exact ⟨⟨hX, hp, hmod⟩, hE⟩
  · rintro ⟨⟨hX, hp, hmod⟩, hE⟩
    have hp₃ : (3 : ℝ) < (p : ℝ) := by exact_mod_cast (show 3 < p by omega)
    exact ⟨⟨hp₃, hX⟩, hp, hmod, hE⟩

/-- The rational-prime event count divided by `X / log X` tends to `ν_k(E)/8`. Used in
`thm:law`. -/
private theorem ray_prime_count_limit (hCube : EtaJacobiCube) (k : ℕ) (hk : 3 ≤ k)
    (B : Type*) [Field B] [NumberField B] [Algebra RayField B] [IsGalois RayField B]
    (artin : RayScalarGroup k ≃* (B ≃ₐ[RayField] B)) (hArtin : RayArtinLaw k B artin)
    (E : Set (Fin (etaL k / 2) → ZMod 2)) :
    Tendsto (fun X : ℝ ↦ (exceptionalCount k E X : ℝ) / (X / Real.log X))
      atTop (𝓝 (etaCyclicProb k E / 8)) := by
  classical
  let D := artin '' rayEventClasses k E
  let C := frobeniusPrimeIdealCount RayField B D
  have hcomm (σ τ : B ≃ₐ[RayField] B) : σ * τ = τ * σ := by
    obtain ⟨a, rfl⟩ := artin.surjective σ
    obtain ⟨b, rfl⟩ := artin.surjective τ
    simpa only [map_mul] using congrArg artin (mul_comm a b)
  have hlim := fixedField_frobenius_prime_counts.{0, 0, _}.1 RayField B D (by
    intro σ hσ τ
    rwa [hcomm τ σ, mul_assoc, mul_inv_cancel, mul_one])
  have hmass : (Nat.card D : ℝ) / Nat.card (B ≃ₐ[RayField] B) = etaCyclicProb k E / 4 := by
    dsimp only [D]
    rw [Nat.card_image_of_injective artin.injective, ← Nat.card_congr artin.toEquiv]
    exact (rayEventMass k hk E).2.2
  rw [hmass] at hlim
  -- The fixed initial range of norms contributes nothing after normalization.
  have hsmall : Tendsto (fun X : ℝ ↦ (C 3 : ℝ) / (X / Real.log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop TauCeti.Real.tendsto_div_log_atTop
  have hcut := (hlim.sub hsmall).div_const (2 : ℝ)
  rw [sub_zero, div_div, show (4 : ℝ) * 2 = 8 by norm_num] at hcut
  apply hcut.congr'
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with X hX
  have hcount := ideal_count_cutoff_split B D X hX
  have htwice := rayIdealToPrime hCube k hk B artin hArtin E (Set.Ioc 3 X)
    ⟨X, fun _ h ↦ h.2⟩ (fun _ h ↦ h.1)
  rw [htwice, prime_count_cutoff k E X ((by norm_num : (0 : ℝ) ≤ 3).trans hX)] at hcount
  have hc : (2 : ℝ) * (exceptionalCount k E X : ℝ) + (C 3 : ℝ) = (C X : ℝ) := by
    exact_mod_cast hcount
  rw [← sub_div, ← eq_sub_of_add_eq hc, mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]

/-- The limiting frequency of an exceptional-vector event among primes congruent to `11`
modulo `24` is its cyclic mass, as used in `thm:law`. -/
@[blueprint "prop_ray_fixed_prime_law"]
theorem rayFixedPrimeLaw (hCube : Inputs.EtaJacobiCube) (k : ℕ) (hk : 3 ≤ k)
    (E : Set (Fin (etaL k / 2) → ZMod 2)) :
    Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X 11) (fun p ↦ etaExceptionalEval k p ∈ E))
      atTop (𝓝 (etaCyclicProb k E)) := by
  classical
  obtain ⟨B, hB, hfield⟩ := rayGoverningField k hk
  let : NumberField B := hB
  obtain ⟨_, _, _, hGalois, artin, hArtin⟩ := hfield
  have hn := ray_prime_count_limit hCube k hk B artin hArtin E
  have hd := ray_prime_count_limit hCube k hk B artin hArtin Set.univ
  have hfull : etaCyclicProb k Set.univ = 1 := by
    simp only [etaCyclicProb, etaSampleProb, Set.mem_univ, Finset.filter_true, Finset.card_range]
    exact div_self (by exact_mod_cast (show etaL k ≠ 0 from pow_ne_zero _ (by decide)))
  simp only [exceptionalCount, Set.mem_univ, Finset.filter_true, hfull] at hd
  have hlim := hn.div hd (by norm_num)
  rw [show etaCyclicProb k E / 8 / (1 / 8) = etaCyclicProb k E by ring] at hlim
  apply hlim.congr'
  filter_upwards [hd.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with X hpos
  have hscale : X / Real.log X ≠ 0 := by
    intro h
    simp [h] at hpos
  simp only [Pi.div_apply, exceptionalCount, etaSampleProb]
  rw [div_div_div_cancel_right₀ hscale]

end PartitionParityEtaPowers.Trace
