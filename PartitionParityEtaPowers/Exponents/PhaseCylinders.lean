/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PartitionParityEtaPowers.Exponents.PhaseCylinder
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.RingNF

/-! # Cylinder size and the phase test for square-shift lengths -/

public section

open MeasureTheory Set

namespace PartitionParityEtaPowers.Exponents

private abbrev middleState (j : ℕ) : Prop := 1 ≤ j % 6 ∧ j % 6 < 5

private noncomputable def gridEnds (D j : ℕ) : ℝ × ℝ :=
  ((j : ℝ) / D, ((j + 1 : ℕ) : ℝ) / D)

private noncomputable def gridCell (D j : ℕ) : Set ℝ :=
  Ico (gridEnds D j).1 (gridEnds D j).2

private noncomputable def gridIndices {n : ℕ} (a : Fin (n + 1) → Bool) : Finset ℕ := by
  classical
  exact (Finset.range (6 * 8 ^ n)).filter fun j ↦
    ∀ i : Fin (n + 1), a i = true ↔ middleState (j / 8 ^ (n - i.val))

/-- The next test can accept at most six of the eight children of any cell.
The parent state and the child digit determine the new state modulo six. Used in `eq:grid-even`. -/
private def acceptedDigits (t : ℕ) (b : Bool) : Finset ℕ :=
  (Finset.range 8).filter fun r ↦ (b = true ↔ middleState (2 * t + r))

private theorem acceptedDigits_card (t : ℕ) (ht : t < 6) (b : Bool) :
    (acceptedDigits t b).card ≤ 6 := by
  interval_cases t <;> cases b <;> decide

private theorem gridIndices_card (n : ℕ) (a : Fin (n + 1) → Bool) :
    (gridIndices a).card ≤ 6 * 6 ^ n := by
  induction n with
  | zero =>
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (6 * 8 ^ 0))
  | succ n ih =>
    let prev : Fin (n + 1) → Bool := fun i ↦ a i.castSucc
    have hmaps : ∀ j ∈ gridIndices a, j / 8 ∈ gridIndices prev := by
      intro j hj
      simp only [gridIndices, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr ?_, fun i ↦ ?_⟩
      · simpa [pow_succ, Nat.mul_assoc] using hj.1
      · have hpow : n + 1 - i.val = (n - i.val) + 1 := by omega
        simpa [prev, Nat.div_div_eq_div_mul, pow_succ, hpow, mul_comm (8 : ℕ)]
          using hj.2 i.castSucc
    have hfiber (p : ℕ) : ((gridIndices a).filter (fun j ↦ j / 8 = p)).card ≤ 6 := by
      apply le_trans ?_ (acceptedDigits_card (p % 6) (Nat.mod_lt _ (by decide)) (a (Fin.last _)))
      apply Finset.card_le_card_of_injOn (· % 8)
      · intro j hj
        have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
        have hj'' := hj'.1
        simp only [gridIndices, Finset.mem_filter] at hj''
        have hbit := hj''.2 (Fin.last (n + 1))
        have hstate : (2 * (p % 6) + j % 8) % 6 = j % 6 := by
          have hdiv : j / 8 = p := hj'.2
          omega
        simp only [acceptedDigits, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
          middleState, hstate]
        exact ⟨Nat.mod_lt _ (by decide), by simpa using hbit⟩
      · intro u hu v hv heq
        have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
        have hv' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        change u % 8 = v % 8 at heq
        omega
    calc
      (gridIndices a).card ≤ 6 * (gridIndices prev).card :=
        Finset.card_le_mul_card_image_of_maps_to hmaps 6 (fun p _ ↦ hfiber p)
      _ ≤ 6 * (6 * 6 ^ n) := Nat.mul_le_mul_left _ (ih prev)
      _ = 6 * 6 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm (6 ^ n)]

/-- The binary test is constant on each half-open cell of the sixths grid.
Used in `eq:grid-even`. -/
private theorem fract_sixth {x : ℝ} {j : ℕ}
    (hl : (j : ℝ) / 6 ≤ x) (hu : x < ((j + 1 : ℕ) : ℝ) / 6) :
    Int.fract x ∈ Ico (1 / 6) (5 / 6) ↔ middleState j := by
  let r : ℕ := j % 6
  let q : ℕ := j / 6
  have hr : r < 6 := Nat.mod_lt _ (by decide)
  have hj : (j : ℝ) = (r : ℝ) + 6 * q := by exact_mod_cast (Nat.mod_add_div j 6).symm
  have hfloor : ⌊x⌋ = (q : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast at hu ⊢
    have hr' : (r : ℝ) + 1 ≤ 6 := by exact_mod_cast (show r + 1 ≤ 6 by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r]
  have hlow : (r : ℝ) / 6 ≤ Int.fract x := by
    simp only [Int.fract, hfloor, Int.cast_natCast]
    linarith
  have hhigh : Int.fract x < ((r + 1 : ℕ) : ℝ) / 6 := by
    simp only [Int.fract, hfloor, Int.cast_natCast]
    push_cast at hu ⊢
    linarith
  change (1 / 6 ≤ Int.fract x ∧ Int.fract x < 5 / 6) ↔ 1 ≤ r ∧ r < 5
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · by_contra! h
      have : r = 0 := by omega
      exact (not_lt_of_ge h₁) (by simpa [this] using hhigh)
    · by_contra! h
      have : (5 : ℝ) ≤ r := by exact_mod_cast h
      linarith
  · rintro ⟨h₁, h₂⟩
    have h₁' : (1 : ℝ) ≤ r := by exact_mod_cast h₁
    have h₂' : ((r + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show r + 1 ≤ 5 by omega)
    constructor <;> linarith

/-- After dilation by `8 ^ i`, an entire fine-grid cell lies in one sixth.
Used in `eq:grid-even`. -/
private theorem gridCell_test {n j : ℕ} (i : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ gridCell (6 * 8 ^ n) j) :
    Int.fract ((8 : ℝ) ^ i.val * s) ∈ Ico (1 / 6) (5 / 6) ↔
      middleState (j / 8 ^ (n - i.val)) := by
  let d : ℕ := 8 ^ (n - i.val)
  have hd : 0 < d := pow_pos (by decide) _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : 0 < (8 : ℝ) ^ i.val := pow_pos (by norm_num) _
  have he : (8 : ℝ) ^ n = (8 : ℝ) ^ i.val * d := by
    dsimp [d]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le (show i.val ≤ n by omega)]
  have hl : j / d * d ≤ j := (Nat.le_div_iff_mul_le hd).mp le_rfl
  have hu : j + 1 ≤ (j / d + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hl' : ((j / d : ℕ) : ℝ) * d ≤ j := by exact_mod_cast hl
  have hu' : ((j + 1 : ℕ) : ℝ) ≤ ((j / d + 1 : ℕ) : ℝ) * d := by exact_mod_cast hu
  have hD : (0 : ℝ) < 6 * (8 : ℝ) ^ n := mul_pos (by norm_num) (pow_pos (by norm_num) _)
  have hs' : (j : ℝ) / (6 * (8 : ℝ) ^ n) ≤ s ∧
      s < ((j + 1 : ℕ) : ℝ) / (6 * (8 : ℝ) ^ n) := by
    simpa [gridCell, gridEnds] using hs
  apply fract_sixth
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    have h := hl'.trans ((div_le_iff₀ hD).mp hs'.1)
    rw [he] at h
    apply le_of_mul_le_mul_right _ hd'
    calc
      _ = ((j / d : ℕ) : ℝ) * d := by ring
      _ ≤ s * (6 * ((8 : ℝ) ^ i.val * d)) := h
      _ = _ := by ring
  · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    have h := ((lt_div_iff₀ hD).mp hs'.2).trans_le hu'
    rw [he] at h
    apply lt_of_mul_lt_mul_right _ hd'.le
    calc
      _ = s * (6 * ((8 : ℝ) ^ i.val * d)) := by ring
      _ < ((j / d + 1 : ℕ) : ℝ) * d := h

private theorem phaseCylinder_eq_grid {n : ℕ} (a : Fin (n + 1) → Bool) :
    phaseCylinder a = ⋃ j ∈ (gridIndices a : Set ℕ), gridCell (6 * 8 ^ n) j := by
  let D : ℕ := 6 * 8 ^ n
  have hD : (0 : ℝ) < D := by
    exact_mod_cast (mul_pos (by decide : 0 < (6 : ℕ)) (pow_pos (by decide) n))
  ext s
  simp only [phaseCylinder, mem_ofPred_eq, mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨hs, ha⟩
    let j : ℕ := ⌊s * D⌋₊
    have hmul : 0 ≤ s * (D : ℝ) := mul_nonneg hs.1 hD.le
    have hl : (j : ℝ) ≤ s * D := Nat.floor_le hmul
    have hu : s * D < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj : s ∈ gridCell D j := by
      refine ⟨(div_le_iff₀ hD).mpr hl, (lt_div_iff₀ hD).mpr ?_⟩
      exact_mod_cast hu
    have hjD : j < D := by
      have hlt : s * (D : ℝ) < D := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hs.2 hD
      exact_mod_cast hl.trans_lt hlt
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjD,
      fun i ↦ (ha i).trans (gridCell_test i hj)⟩, hj⟩
  · rintro ⟨j, hj, hs⟩
    obtain ⟨hj, ha⟩ := Finset.mem_filter.mp (by simpa only [gridIndices] using hj)
    have hjD : ((j + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast Finset.mem_range.mp hj
    have hs' : (j : ℝ) / D ≤ s ∧ s < ((j + 1 : ℕ) : ℝ) / D := hs
    exact ⟨⟨(div_nonneg (Nat.cast_nonneg _) hD.le).trans hs'.1,
      hs'.2.trans_le ((div_le_iff₀ hD).mpr (by simpa using hjD))⟩,
      fun i ↦ (ha i).trans (gridCell_test i hs).symm⟩

private theorem gridCell_disjoint {D j l : ℕ} (hD : (0 : ℝ) < D) (h : j ≠ l) :
    Disjoint (gridCell D j) (gridCell D l) := by
  have sep : ∀ {p q : ℕ}, p < q → Disjoint (gridCell D p) (gridCell D q) := by
    intro p q hpq
    have hle : ((p + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hpq
    exact Set.disjoint_left.mpr fun _ hx hy ↦
      (not_lt_of_ge ((div_le_div_of_nonneg_right hle hD.le).trans hy.1)) hx.2
  rcases lt_or_gt_of_ne h with h' | h'
  · exact sep h'
  · exact (sep h').symm

private theorem phaseCylinder_intervals {n : ℕ} (a : Fin (n + 1) → Bool) :
    (∃ I : Finset (ℝ × ℝ), I.card ≤ 6 * 8 ^ n ∧
      (∀ i ∈ I, i.1 < i.2) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico i.1 i.2) (Ico j.1 j.2)) ∧
      phaseCylinder a = ⋃ i ∈ (I : Set (ℝ × ℝ)), Ico i.1 i.2) ∧
    volume.real (phaseCylinder a) ≤ (3 / 4 : ℝ) ^ n := by
  classical
  let D : ℕ := 6 * 8 ^ n
  change (∃ I : Finset (ℝ × ℝ), I.card ≤ D ∧ _) ∧ _
  have hD : (0 : ℝ) < D := by
    exact_mod_cast (mul_pos (by decide : 0 < (6 : ℕ)) (pow_pos (by decide) n))
  have hlen (j : ℕ) : (gridEnds D j).1 < (gridEnds D j).2 := by
    apply (div_lt_div_iff_of_pos_right hD).mpr
    exact_mod_cast Nat.lt_succ_self j
  let J := gridIndices a
  have hJ : (gridIndices a).card ≤ D := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  constructor
  · refine ⟨J.image (gridEnds D), Finset.card_image_le.trans hJ, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hlen j
    · intro i hi j hj h
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hj
      exact gridCell_disjoint hD (fun he ↦ h (congrArg (gridEnds D) he))
    · rw [phaseCylinder_eq_grid]
      ext s
      simp only [mem_iUnion, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hs⟩
        exact ⟨gridEnds D j, ⟨j, hj, rfl⟩, hs⟩
      · rintro ⟨_, ⟨j, hj, rfl⟩, hs⟩
        exact ⟨j, hj, hs⟩
  · have hvol (j : ℕ) : volume.real (gridCell D j) = 1 / D := by
      rw [gridCell, Real.volume_real_Ico_of_le (hlen j).le]
      simp only [gridEnds, Nat.cast_add, Nat.cast_one]
      ring
    rw [phaseCylinder_eq_grid]
    change volume.real (⋃ j ∈ gridIndices a, gridCell D j) ≤ _
    rw [measureReal_biUnion_finset (μ := volume) (s := gridIndices a)
      (f := gridCell D) (fun _ _ _ _ h ↦ gridCell_disjoint hD h) (fun _ _ ↦ measurableSet_Ico)
      (fun j _ ↦ by simp [gridCell, Real.volume_Ico])]
    simp only [hvol, Finset.sum_const, nsmul_eq_mul, one_div, ← div_eq_mul_inv]
    have hc : ((gridIndices a).card : ℝ) ≤ 6 * (6 : ℝ) ^ n := by
      exact_mod_cast gridIndices_card n a
    calc
      _ ≤ (6 * (6 : ℝ) ^ n) / D := div_le_div_of_nonneg_right hc hD.le
      _ = (3 / 4 : ℝ) ^ n := by
        simp only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_div_mul_left _ _ (by norm_num : (6 : ℝ) ≠ 0), ← div_pow]
        norm_num

private theorem coprime_six_iff (u : ℕ) : u.Coprime 6 ↔ u % 6 = 1 ∨ u % 6 = 5 := by
  have h : u.Coprime 6 ↔ (u % 6).Coprime 6 := by
    conv_lhs => rw [← Nat.div_add_mod u 6]
    exact Nat.coprime_mul_left_add_left _ _ _
  rw [h]
  have hu : u % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize u % 6 = r at hu ⊢
  interval_cases r <;> decide

private def residueProgression (m r : ℕ) : Finset ℕ :=
  (Finset.range m).image fun q ↦ 6 * q + r

private theorem residueProgression_card (m r : ℕ) : (residueProgression m r).card = m := by
  rw [residueProgression, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_range]

private theorem mem_residueProgression {N u r : ℕ} (hr : r < 6) :
    u ∈ residueProgression (N / 6 + if r ≤ N % 6 then 1 else 0) r ↔ u % 6 = r ∧ u ≤ N := by
  simp only [residueProgression, Finset.mem_image, Finset.mem_range]
  by_cases h : r ≤ N % 6
  all_goals
    simp only [h, ite_true, ite_false, add_zero]
    constructor
    · rintro ⟨q, hq, rfl⟩
      constructor <;> omega
    · rintro ⟨hmod, hu⟩
      exact ⟨u / 6, by omega, by omega⟩

/-- Count the two coprime residue classes in each full block, then the residues
in the incomplete block. Irrationality allows the use of the floor as the last
permitted integer even though the bound on the roots is strict. Used in `eq:grid-even`. -/
private theorem rootParity_of_irrational {x : ℕ} (hx : Irrational (Real.sqrt x)) :
    Odd (squareShiftRoots 1 x 1).card ↔ Int.fract (Real.sqrt x / 6) ∈ Ico (1 / 6) (5 / 6) := by
  let N := ⌊Real.sqrt x⌋₊
  have hu (u : ℕ) : u ^ 2 < x ↔ u ≤ N := by
    have hirr : (Real.sqrt x) ≠ (u : ℝ) := by
      simpa only [Int.cast_natCast] using hx.ne_int (u : ℤ)
    calc
      u ^ 2 < x ↔ (u : ℝ) ^ 2 < (x : ℝ) := by norm_cast
      _ ↔ (u : ℝ) < Real.sqrt x := (Real.lt_sqrt (Nat.cast_nonneg _)).symm
      _ ↔ u ≤ N := ⟨fun h ↦ Nat.le_floor h.le, fun h ↦ lt_of_le_of_ne
        ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mp h) hirr.symm⟩
  let S (r : ℕ) := residueProgression (N / 6 + if r ≤ N % 6 then 1 else 0) r
  have hS : squareShiftRoots 1 x 1 = S 1 ∪ S 5 := by
    ext u
    simp only [squareShiftRoots, Nat.div_one, mul_one, one_mul, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_union, S, mem_residueProgression (by decide : 1 < 6),
      mem_residueProgression (by decide : 5 < 6), coprime_six_iff, hu]
    constructor
    · rintro ⟨_, h | h, hN⟩
      · exact Or.inl ⟨h, hN⟩
      · exact Or.inr ⟨h, hN⟩
    · rintro (⟨h, hN⟩ | ⟨h, hN⟩)
      · exact ⟨⟨by omega, Nat.le_sqrt'.mpr ((hu u).mpr hN).le⟩, Or.inl h, hN⟩
      · exact ⟨⟨by omega, Nat.le_sqrt'.mpr ((hu u).mpr hN).le⟩, Or.inr h, hN⟩
  have hdis : Disjoint (S 1) (S 5) := by
    apply Finset.disjoint_left.mpr
    intro u h₁ h₅
    have hl := (mem_residueProgression (by decide : 1 < 6)).mp h₁
    have hr := (mem_residueProgression (by decide : 5 < 6)).mp h₅
    omega
  have hl : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg _)
  have hr : Real.sqrt x < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hS, Finset.card_union_of_disjoint hdis, fract_sixth (j := N)
    (div_le_div_of_nonneg_right hl (by norm_num))
    (div_lt_div_of_pos_right (by exact_mod_cast hr) (by norm_num))]
  simp only [S, residueProgression_card, middleState]
  have hEven (q : ℕ) : ¬ Odd (q + q) := fun h ↦ (Nat.not_even_iff_odd.mpr h) ⟨q, rfl⟩
  by_cases h₁ : 1 ≤ N % 6 <;> by_cases h₅ : 5 ≤ N % 6
  · simp [h₁, h₅, not_lt_of_ge h₅, hEven]
  · have hp : Odd (N / 6 + 1 + N / 6) := by
      simpa only [two_mul, Nat.add_right_comm] using odd_two_mul_add_one (N / 6)
    simp [h₁, h₅, Nat.lt_of_not_ge h₅, hp]
  · omega
  · simp [h₁, h₅, hEven]

private theorem fract_natMul_fract (m : ℕ) (x : ℝ) :
    Int.fract ((m : ℝ) * Int.fract x) = Int.fract ((m : ℝ) * x) := by
  calc
    _ = Int.fract (((m : ℤ) * ⌊x⌋ : ℤ) + (m : ℝ) * Int.fract x) :=
      (Int.fract_intCast_add _ _).symm
    _ = _ := by push_cast; rw [← mul_add, Int.floor_add_fract]

private theorem squareShiftRoot_phase (B ℓ i : ℕ) (hB : 0 < B) (hBs : IsSquare B)
    (hℓ : ℓ.Prime) :
    Odd (squareShiftRoots 1 (64 ^ i * B * ℓ) 1).card ↔
      Int.fract ((8 : ℝ) ^ i * Int.fract (Real.sqrt (B * (ℓ : ℝ)) / 6)) ∈ Ico (1 / 6) (5 / 6) := by
  have hscale : Real.sqrt (↑(64 ^ i * B * ℓ) : ℝ) = (8 : ℝ) ^ i * Real.sqrt (B * (ℓ : ℝ)) := by
    have hpow : (64 : ℝ) ^ i = (8 : ℝ) ^ i * 8 ^ i := by rw [← mul_pow]; norm_num
    push_cast
    rw [mul_assoc, hpow, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
  have hirr : Irrational (Real.sqrt (B * (ℓ : ℝ))) := by
    obtain ⟨b, rfl⟩ := hBs
    have hb : b ≠ 0 := fun hb ↦ by simp [hb] at hB
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self (Nat.cast_nonneg _)]
    exact hℓ.irrational_sqrt.natCast_mul hb
  have hirr' : Irrational (Real.sqrt (↑(64 ^ i * B * ℓ) : ℝ)) := by
    rw [hscale]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hirr.natCast_mul
      (show (8 : ℕ) ^ i ≠ 0 from pow_ne_zero _ (by decide))
  have hfract := fract_natMul_fract (8 ^ i) (Real.sqrt (B * (ℓ : ℝ)) / 6)
  push_cast at hfract
  rw [hfract, rootParity_of_irrational hirr', hscale, mul_div_assoc]

/-- Cylinder size and the phase test for square-shift lengths (`lem:grid`). -/
@[blueprint "lem_phase_cylinders"]
theorem phaseCylinders (k : ℕ) (hk : 1 ≤ k) (a : Fin k → Bool) :
    (∃ I : Finset (ℝ × ℝ), I.card ≤ 6 * 8 ^ (k - 1) ∧
      (∀ i ∈ I, i.1 < i.2) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico i.1 i.2) (Ico j.1 j.2)) ∧
      phaseCylinder a = ⋃ i ∈ (I : Set (ℝ × ℝ)), Ico i.1 i.2) ∧
    volume.real (phaseCylinder a) ≤ (3 / 4 : ℝ) ^ (k - 1) ∧
    ∀ B ℓ : ℕ, 0 < B → IsSquare B → ℓ.Prime → ∀ i : Fin k,
      Odd (squareShiftRoots 1 (64 ^ (i : ℕ) * B * ℓ) 1).card ↔
        Int.fract ((8 : ℝ) ^ (i : ℕ) * Int.fract (Real.sqrt (B * (ℓ : ℝ)) / 6)) ∈
          Ico (1 / 6) (5 / 6) := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨hI, hvol⟩ := phaseCylinder_intervals a
    exact ⟨hI, hvol, fun B ℓ hB hBs hℓ i ↦ squareShiftRoot_phase B ℓ i.val hB hBs hℓ⟩

end PartitionParityEtaPowers.Exponents
