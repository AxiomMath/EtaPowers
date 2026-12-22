/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Lattice.Nat
import PartitionParityEtaPowers.Common.CountMonotone
import PartitionParityEtaPowers.Reduction.ComparisonGrade
import PartitionParityEtaPowers.Reduction.FamilyProduct
import PartitionParityEtaPowers.Reduction.FiniteMultipliers
import PartitionParityEtaPowers.Reduction.RestrictedPair

/-!
# Domination

The statement of manuscript result `lem:dom`.
-/

public section

namespace PartitionParityEtaPowers

/-- A common set of multipliers gives a scale independent of the comparison they hit.
Used in `lem:dom`. -/
private theorem uniform_scale (P : ℕ → Prop) (W : Finset ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ C : LocalData,
      (∀ n, P n → ∀ j : ZMod 2, ∃ v ∈ W, 0 < v ∧
        C.Admissible (v * n) ∧ delta C.F (v * n : ℕ) = j) →
      ∀ X ≥ (1 : ℝ), (countUpTo P X : ℝ) ≤ K * C.count (K * X) := by
  let k := max 1 (max W.card (W.sup id))
  have hk : 1 ≤ k := le_max_left ..
  have hcard : W.card ≤ k := (le_max_left ..).trans (le_max_right ..)
  have hsup : W.sup id ≤ k := (le_max_right ..).trans (le_max_right ..)
  refine ⟨k, by exact_mod_cast hk, ?_⟩
  intro C h X hX
  obtain ⟨j, hj⟩ : ∃ j, C.count (k * X) = C.parityCount j (k * X) := by
    rcases min_choice (C.parityCount 0 (k * X)) (C.parityCount 1 (k * X)) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  rw [hj]
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hm := countUpTo_le_card_mul_countUpTo P
    (fun n ↦ C.Admissible n ∧ delta C.F n = j) W (fun n hn ↦ h n hn j) X hX₀
  have hcut : (↑(W.sup id : ℕ) : ℝ) * X ≤ k * X :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hsup) hX₀
  exact_mod_cast hm.trans (Nat.mul_le_mul hcard (monotone_countUpTo _ hcut))

private theorem ne_of_odd_sum : ∀ x y : ZMod 2, 1 = x + y → x ≠ y := by decide

private theorem hits_bit : ∀ x y j : ZMod 2, x ≠ y → x = j ∨ y = j := by decide

/-- The grade condition on a family multiplier transports unrestricted admissibility.
Used in `lem:dom`. -/
private theorem admissible_dilate {C B : ComparisonData} {v t : ℕ} (hv : 0 < v)
    (hg : v * C.g ≡ B.g [MOD 24]) (ht : C.unrestricted.Admissible t) :
    B.unrestricted.Admissible (v * t) :=
  ⟨Nat.mul_pos hv ht.1, Reduction.dvd_mul_add_of_grade ht.2.1 hg,
   by simp [ComparisonData.unrestricted]⟩

private theorem differing_term {B C : ComparisonData} {V : Finset ℕ}
    (hexp : ∀ t : ℤ, delta C.F t = ∑ v ∈ V, delta B.F (v * t)) {r s : ℕ}
    (hne : delta C.F r ≠ delta C.F s) :
    ∃ v ∈ V, delta B.F (v * r : ℕ) ≠ delta B.F (v * s : ℕ) := by
  classical
  by_contra! heq
  apply hne
  rw [hexp, hexp]
  exact Finset.sum_congr rfl fun v hv ↦ by simpa only [Nat.cast_mul] using heq v hv

/-- `lem:dom`: for either kind of minimum a single restricted comparison supplies odd
sums, with a bounded change of scale and multiplicity. -/
@[blueprint "lem_dom"]
theorem exists_restricted_oddCount_le :
    (∀ C : LocalData, ∃ D : LocalData, D.Restricted ∧
      (HasCommonSquarefreePart C.F → HasCommonSquarefreePart D.F) ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ X ≥ (1 : ℝ), (D.oddCount X : ℝ) ≤ K * C.count (K * X)) ∧
    ∀ {d : ℕ} (Cs : Fin (d + 1) → ComparisonData), ∃ D : LocalData, D.Restricted ∧
      ((∀ i, HasCommonSquarefreePart (Cs i).F) → HasCommonSquarefreePart D.F) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ X ≥ (1 : ℝ), (D.oddCount X : ℝ) ≤ K * familyCount Cs (K * X) := by
  classical
  constructor
  · intro C
    obtain ⟨D, hD, hsq, a, b, ha, hb, hpair⟩ := C.exists_restricted_pair
    let P (n : ℕ) := D.Admissible n ∧ delta D.F n = 1
    obtain ⟨K, hK, hbound⟩ := uniform_scale P {a, b}
    refine ⟨D, hD, hsq, K, hK, hbound C ?_⟩
    intro n hn j
    obtain ⟨har, hbr, hsum⟩ := hpair n hn.1
    have hne := ne_of_odd_sum _ _ (hn.2.symm.trans hsum)
    rcases hits_bit _ _ j hne with he | he
    · exact ⟨a, by simp, ha, har, by simpa only [Nat.cast_mul] using he⟩
    · exact ⟨b, by simp, hb, hbr, by simpa only [Nat.cast_mul] using he⟩
  · intro d Cs
    obtain ⟨C, hCsq, hC⟩ := exists_comparison_expanding_family Cs
    choose V hv hexp using hC
    obtain ⟨D, hD, hsq, a, b, ha, hb, hpair⟩ := C.unrestricted.exists_restricted_pair
    let W := Finset.univ.biUnion fun i ↦ (V i).biUnion fun v ↦ {v * a, v * b}
    let P (n : ℕ) := D.Admissible n ∧ delta D.F n = 1
    obtain ⟨K, hK, hbound⟩ := uniform_scale P W
    refine ⟨D, hD, (fun h ↦ hsq (hCsq h)), K, hK, ?_⟩
    intro X hX
    obtain ⟨i, hi⟩ := Nat.sInf_mem (Set.range_nonempty fun i ↦ (Cs i).unrestricted.count (K * X))
    change (Cs i).unrestricted.count (K * X) = familyCount Cs (K * X) at hi
    rw [← hi]
    apply hbound _ _ X hX
    intro n hn j
    obtain ⟨har, hbr, hsum⟩ := hpair n hn.1
    have hne : delta C.F (a * n : ℕ) ≠ delta C.F (b * n : ℕ) := by
      simpa only [ComparisonData.unrestricted, Nat.cast_mul] using
        ne_of_odd_sum _ _ (hn.2.symm.trans hsum)
    obtain ⟨v, hvV, hd⟩ := differing_term (hexp i) hne
    obtain ⟨hvpos, hgrade⟩ := hv i v hvV
    have hsub : {v * a, v * b} ⊆ W := fun _ hm ↦
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨v, hvV, hm⟩⟩
    rcases hits_bit _ _ j hd with he | he
    · refine ⟨v * a, hsub (by simp), Nat.mul_pos hvpos ha, ?_⟩
      simpa only [ComparisonData.unrestricted, Nat.mul_assoc] using
        And.intro (admissible_dilate hvpos hgrade har) he
    · refine ⟨v * b, hsub (by simp), Nat.mul_pos hvpos hb, ?_⟩
      simpa only [ComparisonData.unrestricted, Nat.mul_assoc] using
        And.intro (admissible_dilate hvpos hgrade hbr) he

end PartitionParityEtaPowers
