/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.PatternCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Interval.Finset.Defs
import PartitionParityEtaPowers.Uniform.AffineMass

/-! # Realizing the binary forms by comparisons -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers

/-- The field `ZMod 2` has just the two bits. Used in `cor:patterns`. -/
private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 :=
  (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b

/-- A nonzero binary functional sums the coordinates in its nonempty support.
Used in `cor:patterns`. -/
private theorem exists_coordinate_support {d : ℕ}
    (ℓ : Module.Dual (ZMod 2) (Fin d → ZMod 2)) (hℓ : ℓ ≠ 0) :
    ∃ S : Finset (Fin d), S.Nonempty ∧ ∀ v : Fin d → ZMod 2, ℓ v = ∑ i ∈ S, v i := by
  let S := Finset.univ.filter fun i : Fin d ↦ ℓ (Pi.single i 1) = 1
  have hsum (v : Fin d → ZMod 2) : ℓ v = ∑ i ∈ S, v i := by
    calc
      ℓ v = ℓ (∑ i, Pi.single i (v i)) :=
        congrArg ℓ (LinearMap.sum_single_apply (fun _ ↦ ZMod 2) v).symm
      _ = ∑ i, if ℓ (Pi.single i 1) = 1 then v i else 0 := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hsingle : Pi.single i (v i) = v i • (Pi.single i 1 : Fin d → ZMod 2) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [hsingle, LinearMap.map_smul]
        rcases bit_cases (ℓ (Pi.single i 1)) with h | h <;> simp [h]
      _ = _ := (Finset.sum_filter _ _).symm
  refine ⟨S, Finset.nonempty_iff_ne_empty.mpr ?_, hsum⟩
  intro hS
  exact hℓ (LinearMap.ext fun v ↦ by simp [hsum v, hS])

/-- Summing over a set of patterns counts its preimage in the sampled indices.
Used in `cor:patterns`. -/
private theorem sum_patternCount {d : ℕ} (g : ℕ) (m : Fin d → ℕ) (X : ℝ)
    (T : Finset (Fin d → ZMod 2)) :
    ∑ v ∈ T, patternCount g m v X =
      countUpTo (fun n ↦ 0 < n ∧ 24 ∣ n + g ∧ parityVector m n ∈ T) X := by
  let A := (Finset.range (⌊X⌋₊ + 1)).filter fun n ↦ 0 < n ∧ 24 ∣ n + g
  have hcount (Q : ℕ → Prop) [DecidablePred Q] :
      countUpTo (fun n ↦ 0 < n ∧ 24 ∣ n + g ∧ Q n) X = (A.filter Q).card := by
    rw [countUpTo, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff]
    exact ⟨fun ⟨hn, hp, hg, hQ⟩ ↦ ⟨⟨(Nat.le_floor_iff' hp.ne').2 hn, hp, hg⟩, hQ⟩,
      fun ⟨⟨hn, hp, hg⟩, hQ⟩ ↦ ⟨(Nat.le_floor_iff' hp.ne').1 hn, hp, hg, hQ⟩⟩
  simpa only [patternCount, hcount] using
    Finset.sum_card_fiberwise_eq_card_filter A T (fun n ↦ parityVector m n)

/-- `cor:patterns`: the family is fixed before the cutoff, including in dimension zero. -/
@[blueprint "lem_uniform_pattern_family"]
theorem exists_familyCount_frequentPatterns {d : ℕ} (g : ℕ) (hg : g.Coprime 6)
    (m : Fin d → ℕ) (hm : Function.Injective m) (hmg : ∀ i, 0 < m i ∧ m i ≡ g [MOD 24]) :
    ∃ n : ℕ, ∃ Cs : Fin (n + 1) → ComparisonData,
      ((∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m i * a ^ 2 = m j * b ^ 2) →
        ∀ k, (Cs k).SquareClass) ∧
      ∀ X : ℝ, HasFrequentPatterns g m X ((familyCount Cs X : ℝ) / (2 : ℝ) ^ d) := by
  have hgpos : 0 < g := Nat.pos_of_ne_zero fun h ↦ (by decide : ¬Nat.Coprime 0 6) (h ▸ hg)
  let dummy : ComparisonData := ⟨g, {g}, hg, by simp, by
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst k
    exact ⟨hgpos, Nat.ModEq.refl g⟩⟩
  let C (S : Finset (Fin d)) : ComparisonData :=
    if h : S.Nonempty then
      ⟨g, S.image m, hg, h.image m, by
        intro k hk
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
        exact hmg i⟩
    else dummy
  let n := Fintype.card (Finset (Fin d)) - 1
  have hn : n + 1 = Fintype.card (Finset (Fin d)) := Nat.succ_pred_eq_of_pos Fintype.card_pos
  let e : Fin (n + 1) ≃ Finset (Fin d) := (Fintype.equivFinOfCardEq hn.symm).symm
  let Cs := fun j ↦ C (e j)
  refine ⟨n, Cs, ?_, fun X ↦ ?_⟩
  · -- Each member of the family has multiplier set either an image of `m` or `{g}`.
    intro hm2 k m₁ hm₁ m₂ hm₂
    show ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m₁ * a ^ 2 = m₂ * b ^ 2
    have hFk : (Cs k).F = (e k).image m ∨ (Cs k).F = {g} := by
      simp only [Cs, C]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hFk with hF | hF <;> rw [hF] at hm₁ hm₂
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm₁
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm₂
      exact hm2 i j
    · rw [Finset.mem_singleton] at hm₁ hm₂
      exact ⟨1, 1, one_pos, one_pos, by rw [hm₁, hm₂]⟩
  have hmin (S : Finset (Fin d)) (b : ZMod 2) :
      familyCount Cs X ≤ (C S).unrestricted.parityCount b X := by
    have h : familyCount Cs X ≤ (Cs (e.symm S)).unrestricted.count X :=
      ciInf_le (OrderBot.bddBelow _) (e.symm S)
    have hle : familyCount Cs X ≤ (C S).unrestricted.count X := by simpa [Cs] using h
    rcases bit_cases b with rfl | rfl
    · exact hle.trans (min_le_left ..)
    · exact hle.trans (min_le_right ..)
  have hgrade (S : Finset (Fin d)) : (C S).g = g := by
    simp only [C]
    split <;> rfl
  have hpar (S : Finset (Fin d)) (b : ZMod 2) :
      (C S).unrestricted.parityCount b X =
      countUpTo (fun k ↦ 0 < k ∧ 24 ∣ k + g ∧ delta (C S).F k = b) X := by
    simp [LocalData.parityCount, LocalData.Admissible, ComparisonData.unrestricted, hgrade,
      and_assoc]
  have htot : familyCount Cs X ≤ ∑ v, patternCount g m v X := by
    rw [sum_patternCount]
    refine (hmin ∅ 0).trans ?_
    rw [hpar]
    unfold countUpTo
    refine Set.ncard_le_ncard (fun _ hk ↦ ⟨hk.1, hk.2.1, hk.2.2.1, Finset.mem_univ _⟩) ?_
    exact (Set.finite_Iic ⌊X⌋₊).subset fun _ hk ↦ (Nat.le_floor_iff' hk.2.1.ne').2 hk.1
  have hfiber (ℓ : Module.Dual (ZMod 2) (Fin d → ZMod 2)) (hℓ : ℓ ≠ 0) (b : ZMod 2) :
      familyCount Cs X ≤ ∑ v with ℓ v = b, patternCount g m v X := by
    obtain ⟨S, hS, hsum⟩ := exists_coordinate_support ℓ hℓ
    refine (hmin S b).trans (le_of_eq ?_)
    rw [sum_patternCount, hpar]
    have hF : (C S).F = S.image m := by simp [C, hS]
    have hδ (k : ℕ) : delta (C S).F k = ℓ (parityVector m k) := by
      rw [hF, delta, hsum, Finset.sum_image hm.injOn]
      rfl
    simp only [hδ, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨v, hv, hlarge⟩ :=
    exists_affineIndependent_of_fiberMass (fun v ↦ (patternCount g m v X : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) (familyCount Cs X) (by exact_mod_cast htot)
      (fun ℓ hℓ b ↦ by exact_mod_cast hfiber ℓ hℓ b)
  let eV := finCongr (congrArg (· + 1) (Module.finrank_fin_fun (R := ZMod 2) (n := d)).symm)
  refine ⟨v ∘ eV, (affineIndependent_equiv eV).2 hv, fun i ↦ ?_⟩
  simpa only [Function.comp_apply, Fintype.card_pi_const, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    using hlarge (eV i)

end PartitionParityEtaPowers
