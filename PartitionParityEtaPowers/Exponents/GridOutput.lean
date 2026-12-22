/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import PartitionParityEtaPowers.Exponents.OppositeFibers
import PartitionParityEtaPowers.Objectives.FaberCoefficients
import PartitionParityEtaPowers.Shifts.Contracts.OrdinaryDilatedShift
import PartitionParityEtaPowers.Shifts.SquareMod

/-!
# Outputs of the ordinary square-shift grid

A coprime opposite root identifies a partition index with the parity of its Faber coefficient.
The same finite-fiber bound aggregates outputs of either parity.
-/

@[expose] public section

namespace PartitionParityEtaPowers.Exponents.GridOutput

open Finset

/-- Represent a count by a finite set of bounded natural indices. Used in `lem:grid`. -/
noncomputable def gridIndices (X : ℝ) (Q : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Iic ⌊X⌋₊).filter Q

theorem mem_gridIndices {X : ℝ} (hX : 0 ≤ X) {Q : ℕ → Prop} {n : ℕ} :
    n ∈ gridIndices X Q ↔ (n : ℝ) ≤ X ∧ Q n := by
  classical
  simp [gridIndices, Nat.le_floor_iff hX]

theorem card_gridIndices {X : ℝ} (hX : 0 ≤ X) (Q : ℕ → Prop) :
    (gridIndices X Q).card = countUpTo Q X := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  exact mem_gridIndices hX

/-- The positivity, coprimality and upper bound encoded by the ordinary square-root list.
Used in `lem:grid`. -/
theorem squareRoots_data {d u : ℕ} (hu : u ∈ squareShiftRoots 1 d 1) :
    0 < u ∧ u.Coprime 6 ∧ u ^ 2 < d := by
  simp only [squareShiftRoots, Nat.div_one, mul_one, one_mul, mem_filter, mem_Icc] at hu
  exact ⟨hu.1.1, hu.2.1, hu.2.2⟩

/-- Coefficient index associated with a root on the dilated first list. Used in `eq:grid-odd`. -/
def gridInput (B d u : ℕ) : ℕ := (d - u ^ 2) / B

theorem gridInput_data {B d u : ℕ} (hu : u ∈ dilatedShiftRoots B d 1) :
    0 < gridInput B d u ∧ d = B * gridInput B d u + u ^ 2 ∧ u ^ 2 < d := by
  obtain ⟨hr, hd⟩ := mem_filter.mp hu
  have hlt := (squareRoots_data hr).2.2
  have hmul : B * gridInput B d u = d - u ^ 2 := by
    dsimp [gridInput]
    rw [mul_comm, Nat.div_mul_cancel hd]
  have hpos : 0 < gridInput B d u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hmul
    omega
  exact ⟨hpos, by omega, hlt⟩

theorem zmod_two_eq_zero_or_one (j : ZMod 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem powerFour_mod {B : ℕ} (hpow : IsPowerOfFour B) (hB : 16 ≤ B) : B ≡ 16 [MOD 24] := by
  obtain ⟨k, rfl⟩ := hpow
  cases k with
  | zero => norm_num at hB
  | succ k =>
    cases k with
    | zero => norm_num at hB
    | succ k =>
      clear hB
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        exact (ih.mul (Nat.ModEq.refl 4)).trans (by decide)

theorem exists_eq_two_pow_of_powerFour {B : ℕ} (hpow : IsPowerOfFour B) : ∃ j : ℕ, B = 2 ^ j := by
  obtain ⟨j, rfl⟩ := hpow
  exact ⟨2 * j, by rw [pow_mul]; norm_num⟩

/-- The column grade forced by a permitted input and a root prime to six. Used in `eq:grid-odd`. -/
theorem column_mod_of_input {B t u : ℕ} (hB : B ≡ 16 [MOD 24]) (ht : t ≡ 19 [MOD 24])
    (hu : u.Coprime 6) : B * t + u ^ 2 ≡ 17 [MOD 24] :=
  ((hB.mul ht).add (Shifts.sq_modEq_one_of_coprime_six u hu)).trans (by decide)

/-- The partition index represented by the column `d` and opposite root `v` in row `ℓ`.
Used in `lem:grid`. -/
def partitionIndex (B ℓ d v : ℕ) : ℕ := (d * (B * ℓ - v ^ 2) + 1) / 24

/-- At a coprime opposite root, only the divisor one remains, so the Faber coefficient is
exactly the partition parity at the positive index represented by that root. Used in `lem:grid`. -/
theorem partition_of_coprime_opposite
    (hMod : Inputs.LevelNineModularity)
    (hHecke : Inputs.UnramifiedWeightZeroHecke) {B ℓ d v : ℕ}
    (hB : B ≡ 16 [MOD 24]) (hℓ : ℓ ≡ 5 [MOD 24]) (hd : 0 < d)
    (hdg : d ≡ 17 [MOD 24]) (hv : v ∈ squareShiftRoots 1 (B * ℓ) 1)
    (hcop : d.Coprime (B * ℓ - v ^ 2)) :
    let n := partitionIndex B ℓ d v
    0 < n ∧ 24 * n - 1 = d * (B * ℓ - v ^ 2) ∧
      faberCoeff d ((B : ℤ) * ℓ - (v : ℤ) ^ 2) = (partitionNumber n : ZMod 2) := by
  dsimp only
  let t := B * ℓ - v ^ 2
  let n := partitionIndex B ℓ d v
  obtain ⟨_, hvc, hvsq⟩ := squareRoots_data hv
  have hdc : d.Coprime 6 := (hdg.of_dvd (by decide : 6 ∣ 24)).gcd_eq.trans (by decide)
  have htGrade : t ≡ 7 [MOD 24] := by
    apply Nat.ModEq.add_right_cancel' (v ^ 2)
    calc
      t + v ^ 2 = B * ℓ := Nat.sub_add_cancel hvsq.le
      _ ≡ 16 * 5 [MOD 24] := hB.mul hℓ
      _ ≡ 7 + 1 [MOD 24] := by decide
      _ ≡ 7 + v ^ 2 [MOD 24] := (Shifts.sq_modEq_one_of_coprime_six v hvc).symm.add_left 7
  have hdiv : 24 ∣ d * t + 1 := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ((hdg.mul htGrade).add_right 1).trans (by decide)
  have hn : 24 * n = d * t + 1 := (mul_comm _ _).trans (Nat.div_mul_cancel hdiv)
  have hnpos : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hn
    omega
  refine ⟨hnpos, show 24 * n - 1 = d * t by rw [hn, Nat.add_sub_cancel], ?_⟩
  have htz : (t : ℤ) = (B : ℤ) * ℓ - (v : ℤ) ^ 2 := by
    simp only [t, Nat.cast_sub hvsq.le, Nat.cast_mul, Nat.cast_pow]
  rw [← htz, faberCoeff_eq_sum_partCoeff hMod hHecke d hd hdc,
    shiftCommonDivisors, Int.natAbs_natCast, hcop.gcd_eq_one, Nat.divisors_one, sum_singleton]
  have harg : shiftDivisorArgument d (t : ℤ) 1 = (↑(d * t) : ℤ) := by simp [shiftDivisorArgument]
  have hdvd : (24 : ℤ) ∣ (d * t : ℕ) + 1 := by exact_mod_cast hdiv
  have hidx : (((↑(d * t) : ℤ) + 1) / 24).toNat = n := by dsimp [n, partitionIndex, t]; omega
  rw [harg, partCoeff, ite_eq_left ⟨by omega, hdvd⟩, hidx]

/-- One isolated input equal to one and no polar term force an odd partition output.
Used in `eq:grid-odd`. -/
theorem oddOutput_of_isolatedInput
    (hMod : Inputs.LevelNineModularity)
    (hHecke : Inputs.UnramifiedWeightZeroHecke) {Z θ : ℝ} {B ℓ t u : ℕ}
    (hpow : IsPowerOfFour B) (hB : 16 ≤ B) (hℓ : ℓ ≡ 5 [MOD 24]) (ht : t ≡ 19 [MOD 24])
    (hinput : faberCoeff ℓ t = 1)
    (hcol : MeanSieveColumn Z θ B ℓ (B * t + u ^ 2))
    (hpole : shiftPolar 1 (B * t + u ^ 2) (B * ℓ) = 0)
    (hu : u ∈ dilatedShiftRoots B (B * t + u ^ 2) 1)
    (hother : ∀ w ∈ dilatedShiftRoots B (B * t + u ^ 2) 1, w ≠ u →
      faberCoeff ℓ (gridInput B (B * t + u ^ 2) w) = 0) :
    let d := B * t + u ^ 2
    ∃ v ∈ squareShiftRoots 1 (B * ℓ) 1,
      let n := partitionIndex B ℓ d v
      0 < n ∧ 24 * n - 1 = d * (B * ℓ - v ^ 2) ∧ (partitionNumber n : ZMod 2) = 1 := by
  let d := B * t + u ^ 2
  have huInput : gridInput B d u = t := by
    dsimp [gridInput, d]
    rw [Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < B)]
  have hfirst : (∑ w ∈ dilatedShiftRoots B d 1, faberCoeff ℓ (gridInput B d w)) = 1 := by
    rw [sum_eq_single_of_mem u hu hother, huInput, hinput]
  obtain ⟨_, huc, hult⟩ := squareRoots_data (mem_filter.mp hu).1
  have hd : 0 < d := (Nat.zero_le _).trans_lt hult
  have hℓpos : 0 < ℓ := by
    change ℓ % 24 = 5 at hℓ
    omega
  have hshift := ordinaryDilatedShiftIdentity ℓ d B hℓpos hd (exists_eq_two_pow_of_powerFour hpow)
  change (∑ w ∈ dilatedShiftRoots B d 1, faberCoeff ℓ (gridInput B d w)) + _ = _ at hshift
  rw [hfirst, hpole] at hshift
  have hsum : (∑ v ∈ squareShiftRoots 1 (B * ℓ) 1,
      faberCoeff d ((B : ℤ) * ℓ - (v : ℤ) ^ 2)) = 1 :=
    (eq_neg_of_add_eq_zero_right hshift).trans (by decide)
  have hnonzero : ∃ v ∈ squareShiftRoots 1 (B * ℓ) 1,
      faberCoeff d ((B : ℤ) * ℓ - (v : ℤ) ^ 2) ≠ 0 := by
    by_contra! h
    rw [sum_eq_zero h] at hsum
    exact zero_ne_one hsum
  obtain ⟨v, hv, hvne⟩ := hnonzero
  have hvone := (zmod_two_eq_zero_or_one _).resolve_left hvne
  obtain ⟨hvpos, hvc, hvlt⟩ := squareRoots_data hv
  have hBg := powerFour_mod hpow hB
  obtain ⟨hn, he, hpar⟩ := partition_of_coprime_opposite hMod hHecke hBg hℓ hd
    (column_mod_of_input hBg ht huc) hv (hcol.2 v hvpos hvc hvlt)
  exact ⟨v, hv, hn, he, hpar.symm.trans hvone⟩

/-- The triples representing a given index with roughness threshold `Z ^ θ`. Used in `lem:grid`. -/
def oppositeFiber (Z θ P : ℝ) (B n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {q | 0 < q.1 ∧ 0 < q.2.1 ∧ Odd q.2.1 ∧ P ≤ (q.2.2 : ℝ) ∧ (q.2.2 : ℝ) ≤ 2 * P ∧
    q.2.1 ^ 2 < B * q.2.2 ∧ 24 * n - 1 = q.1 * (B * q.2.2 - q.2.1 ^ 2) ∧
    ∀ p : ℕ, p.Prime → p ∣ q.1 → Z ^ θ ≤ (p : ℝ)}

theorem mem_oppositeFiber_of_root {Z θ P : ℝ} {B ℓ d v n : ℕ} (hd : 0 < d)
    (hℓlo : P ≤ (ℓ : ℝ)) (hℓhi : (ℓ : ℝ) ≤ 2 * P) (hv : v ∈ squareShiftRoots 1 (B * ℓ) 1)
    (he : 24 * n - 1 = d * (B * ℓ - v ^ 2))
    (hrough : ∀ p : ℕ, p.Prime → p ∣ d → Z ^ θ ≤ (p : ℝ)) :
    (d, v, ℓ) ∈ oppositeFiber Z θ P B n := by
  obtain ⟨hv₀, hvc, hvlt⟩ := squareRoots_data hv
  exact ⟨hd, hv₀, Nat.coprime_two_right.mp (hvc.of_dvd_right (by decide : 2 ∣ 6)),
    hℓlo, hℓhi, hvlt, he, hrough⟩

private theorem oppositeFiber_finite {Z θ P : ℝ} {B n : ℕ} : (oppositeFiber Z θ P B n).Finite := by
  let L := ⌊2 * P⌋₊
  let F := Iic (24 * n - 1) ×ˢ (Iic (B * L) ×ˢ Iic L)
  apply F.finite_toSet.subset
  rintro ⟨d, v, ℓ⟩ ⟨hd, _, _, _, hℓ, hv, he, _⟩
  have hℓ' : ℓ ≤ L := Nat.le_floor hℓ
  have hd' : d ≤ 24 * n - 1 := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hv' : v ≤ B * L := by
    have h := Nat.le_mul_of_pos_right v (by omega : 0 < v)
    exact (show v ≤ v ^ 2 by simpa only [pow_two] using h).trans
      (hv.le.trans (Nat.mul_le_mul_left B hℓ'))
  exact mem_product.mpr ⟨mem_Iic.mpr hd', mem_product.mpr ⟨mem_Iic.mpr hv', mem_Iic.mpr hℓ'⟩⟩

/-- Apply the opposite-list multiplicity estimate to the fiber used for both output parities.
Used in `lem:grid`. -/
theorem exists_oppositeFiber_bound (K θ : ℝ) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ C > (0 : ℝ), ∀ (Z P : ℝ) (B n : ℕ), 2 ≤ Z → 1 ≤ B → (B : ℝ) ≤ P →
      (∃ k : ℕ, B = 2 ^ k) → 0 < n → (24 * (n : ℝ) - 1) ≤ Z ^ K →
      ((oppositeFiber Z θ P B n).ncard : ℝ) ≤ C * Real.sqrt (P / B) :=
  oppositeFibers K θ hK hθ

/-- Passing from grid pairs to partition indices costs at most the bound on the fibers.
The row and column components of the triple recover the pair. Used in `lem:grid`. -/
theorem card_le_count_of_fibers {Z θ P X D : ℝ} {B : ℕ} {G : Finset (ℕ × ℕ)} {j : ZMod 2}
    (hX : 0 ≤ X) (hD : 0 ≤ D) (v n : ℕ × ℕ → ℕ)
    (hmap : ∀ q ∈ G, (n q : ℝ) ≤ X ∧ (partitionNumber (n q) : ZMod 2) = j ∧
      (q.2, v q, q.1) ∈ oppositeFiber Z θ P B (n q))
    (hbound : ∀ q ∈ G, ((oppositeFiber Z θ P B (n q)).ncard : ℝ) ≤ D) :
    (G.card : ℝ) ≤ D * (partCount j X : ℝ) := by
  classical
  let I := gridIndices X (fun i ↦ (partitionNumber i : ZMod 2) = j)
  have hcard : G.card ≤ ⌊D⌋₊ * I.card := by
    apply card_le_mul_card_image_of_maps_to (f := n) (t := I)
      (fun q hq ↦ (mem_gridIndices hX).mpr ⟨(hmap q hq).1, (hmap q hq).2.1⟩)
    intro i _
    let F := G.filter (fun q ↦ n q = i)
    by_cases hF : F.Nonempty
    · obtain ⟨q, hq⟩ := hF
      obtain ⟨hqG, hqi⟩ := mem_filter.mp hq
      have hfiber : F.card ≤ (oppositeFiber Z θ P B i).ncard := by
        rw [← Set.ncard_coe_finset]
        apply Set.ncard_le_ncard_of_injOn (fun q : ℕ × ℕ ↦ (q.2, v q, q.1))
          (ht := oppositeFiber_finite)
        · intro p hp
          obtain ⟨hpG, hpi⟩ := mem_filter.mp (show p ∈ F from hp)
          simpa only [hpi] using (hmap p hpG).2.2
        · intro p _ r _ heq
          exact Prod.ext (congrArg (fun z : ℕ × ℕ × ℕ ↦ z.2.2) heq)
            (congrArg (fun z : ℕ × ℕ × ℕ ↦ z.1) heq)
      refine hfiber.trans (Nat.le_floor ?_)
      simpa only [hqi] using hbound q hqG
    · have : F = ∅ := not_nonempty_iff_eq_empty.mp hF
      change F.card ≤ ⌊D⌋₊
      simp [this]
  calc
    _ ≤ (↑⌊D⌋₊ : ℝ) * I.card := by exact_mod_cast hcard
    _ ≤ D * (partCount j X : ℝ) := by
      rw [show I.card = partCount j X from card_gridIndices hX _]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hD) (Nat.cast_nonneg _)

end PartitionParityEtaPowers.Exponents.GridOutput
