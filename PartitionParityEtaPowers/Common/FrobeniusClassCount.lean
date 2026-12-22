/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import PartitionParityEtaPowers.Inputs.Field
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.VonMangoldt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.Order.Northcott.Basic

/-! # Finite additivity of fixed-field Frobenius prime counts -/

public section

open IsDedekindDomain (HeightOneSpectrum)
open NumberField.Chebotarev
open scoped BigOperators NumberField

namespace PartitionParityEtaPowers

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- A prime has a Frobenius representative in `S` exactly when its Artin class meets `S`.
Used in `lem:manyinputs`. -/
private theorem isUnramifiedFrobeniusIn_iff_exists_class (S : Set (L ≃ₐ[K] L))
    (P : HeightOneSpectrum (𝓞 K)) :
    Inputs.IsUnramifiedFrobeniusIn K L S P.asIdeal ↔
      ∃ C ∈ ConjClasses.mk '' S, P ∈ frobeniusPrimeSet K L C := by
  constructor
  · rintro ⟨_, _, hur, Q, _, hQP, σ, hσ, hFrob⟩
    let : Q.LiesOver P.asIdeal := ⟨hQP.symm⟩
    refine ⟨ConjClasses.mk σ, ⟨σ, hσ, rfl⟩, ?_⟩
    -- The action of `σ` on the ring of integers is the map in the defining congruence.
    exact mem_frobeniusPrimeSet_mk_of_isArithFrobAt (fun R hR hRP ↦ hur R hR hRP) Q hFrob
  · rintro ⟨C, ⟨σ, hσ, rfl⟩, hP⟩
    obtain ⟨Q, hFrob⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hP
    refine ⟨P.ne_bot, P.isPrime, ?_, Q.1, Q.2.1, (Ideal.over_def Q.1 P.asIdeal).symm,
      σ, hσ, hFrob⟩
    intro R hR hRP
    exact isUnramifiedAt_of_mem_frobeniusPrimeSet hP R

/-- The finite counting step in fixed-field Chebotarev: the prime count for `S` is the sum
of the counts for the conjugacy classes that meet `S`, even when `S` is not conjugation stable.
Used in `lem:manyinputs`. -/
theorem frobeniusPrimeIdealCount_eq_sum (S : Set (L ≃ₐ[K] L)) (X : ℝ) :
    Inputs.frobeniusPrimeIdealCount K L S X =
      ∑ C ∈ (ConjClasses.mk '' S).toFinite.toFinset, frobeniusPrimeCount K L C X := by
  classical
  let classes := (ConjClasses.mk '' S).toFinite.toFinset
  let cut (C : ConjClasses (L ≃ₐ[K] L)) :=
    (TauCeti.primesLE K X).filter (· ∈ frobeniusPrimeSet K L C)
  have hdisj : (classes : Set (ConjClasses (L ≃ₐ[K] L))).PairwiseDisjoint cut := by
    intro C _ D _ hne
    refine Finset.disjoint_left.mpr fun P hC hD ↦ ?_
    exact Set.disjoint_left.mp (pairwise_disjoint_frobeniusPrimeSet K L hne)
      (Finset.mem_filter.mp hC).2 (Finset.mem_filter.mp hD).2
  have hmem (P : HeightOneSpectrum (𝓞 K)) :
      P ∈ classes.biUnion cut ↔
        Inputs.IsUnramifiedFrobeniusIn K L S P.asIdeal ∧ (P.asIdeal.absNorm : ℝ) ≤ X := by
    simp only [Finset.mem_biUnion, classes, Set.Finite.mem_toFinset, cut, Finset.mem_filter,
      TauCeti.mem_normLE, isUnramifiedFrobeniusIn_iff_exists_class]
    constructor
    · rintro ⟨C, hC, hX, hP⟩
      exact ⟨⟨C, hC, hP⟩, hX⟩
    · rintro ⟨⟨C, hC, hP⟩, hX⟩
      exact ⟨C, hC, hX, hP⟩
  calc
    Inputs.frobeniusPrimeIdealCount K L S X = (classes.biUnion cut).card := by
      rw [Inputs.frobeniusPrimeIdealCount, ← Nat.card_eq_finsetCard]
      apply Nat.card_congr
      exact
        { toFun := fun ⟨P, hP, hX⟩ ↦
            let p : HeightOneSpectrum (𝓞 K) := ⟨P, hP.2.1, hP.1⟩
            ⟨p, (hmem p).mpr ⟨hP, hX⟩⟩
          invFun := fun P ↦ ⟨P.1.asIdeal, (hmem _).mp P.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subtype.ext (HeightOneSpectrum.ext rfl) }
    _ = ∑ C ∈ classes, (cut C).card := Finset.card_biUnion hdisj
    _ = ∑ C ∈ (ConjClasses.mk '' S).toFinite.toFinset, frobeniusPrimeCount K L C X := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      apply Nat.cast_injective (R := ℝ)
      rw [natCast_frobeniusPrimeCount, TauCeti.primeCount_eq_card]

end PartitionParityEtaPowers
