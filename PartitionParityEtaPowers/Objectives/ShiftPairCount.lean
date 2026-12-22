/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Objectives.ScaledCount
import PartitionParityEtaPowers.PatternCounts
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveShiftSetMax
import PartitionParityEtaPowers.Uniform.BadPairs
import PartitionParityEtaPowers.Uniform.GoodFibre
import PartitionParityEtaPowers.Uniform.PairWitness
import PartitionParityEtaPowers.Uniform.Recovery

/-!
# Shift Pair Count

The statement of manuscript result `prop:count`.
-/

public section

namespace PartitionParityEtaPowers

/-- A finite set of multipliers in one orientation of `prop:count` shares a scaled bound. -/
private theorem uniform_scaled_shift_bound
    (hzero : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hprod : Inputs.GoodDiscriminantEulerProduct) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {s J : ℕ} (hs : 0 < s) (hJ : 0 < J) (I : Finset ℕ) (hI : I ⊆ Finset.Icc 1 J) :
    ∃ C > (0 : ℝ), ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, Real.exp 1 ≤ Y →
      ∀ k : ℕ, (2 : ℝ) ^ k ≤ Y ^ ((1 - δ) / 2) →
      ∀ j ∈ I, ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ 2 * J * s * Y →
        (shiftedSquarePrimeCount (j * s) w (2 ^ k) Y : ℝ) ≤
          C * (Real.sqrt Y * Real.log (Real.log Y) / (2 ^ k * Real.log Y)) := by
  classical
  let K : ℝ := 2 * J * s
  have hK : 0 < K := by dsimp [K]; positivity
  have hex (j : I) := shiftedSquarePrimeCount_upper_bound hzero hprod (j * s)
    (Nat.mul_pos (Finset.mem_Icc.mp (hI j.property)).1 hs) K δ hK ⟨hδ₀, hδ₁⟩
  choose C hC T hT using hex
  let S : ℝ := ∑ j ∈ I.attach, C j
  let U : ℝ := ∑ j ∈ I.attach, max 0 (T j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hC j).le
  refine ⟨S + 1, by linarith, U, ?_⟩
  intro Y hY hYexp k hk j hj w hw hwY
  let i : I := ⟨j, hj⟩
  have hi := Finset.mem_attach I i
  have hTY : T i ≤ Y := (le_max_right _ _).trans <|
    (Finset.single_le_sum (f := fun j ↦ max 0 (T j)) (fun _ _ ↦ le_max_left _ _) hi).trans hY
  have hCS : C i ≤ S + 1 :=
    (Finset.single_le_sum (fun j _ ↦ (hC j).le) hi : C i ≤ S).trans (by linarith)
  have hlog : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hYexp
  have hloglog : 0 ≤ Real.log (Real.log Y) := Real.log_nonneg hlog
  have hlog₀ : 0 ≤ Real.log Y := zero_le_one.trans hlog
  exact (hT i Y hTY w k hw hwY hk).trans <|
    mul_le_mul_of_nonneg_right hCS (by positivity)

/-- Uniform upper bound on the number of contributing ordered prime pairs in terms
of the odd comparison count (`prop:count`). -/
@[blueprint "prop_count"]
theorem shiftPairCount_le_oddCount_bound
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hQuadraticLFunctionZeroFree : Inputs.QuadraticLFunctionZeroFree31Over32)
    (hGoodDiscriminantEulerProduct : Inputs.GoodDiscriminantEulerProduct)
    (D : LocalData) (hD : D.Restricted)
    (d₀ s₀ : ℕ) (hd₀ : 0 < d₀) (hs₀ : 0 < s₀)
    (hd : d₀.Coprime (6 * D.M)) (hs : s₀.Coprime (6 * D.M))
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ a : ℕ, IsPowerOfFour a → (a : ℝ) ≤ Y ^ (1 - δ) →
        let C₁ : ℝ := 4 * d₀ * s₀ * shiftBound D.F D.S
        (shiftPairCount D a d₀ s₀ Y : ℝ) ≤ C *
          (Real.sqrt Y * Real.log (Real.log Y) / (Real.sqrt a * Real.log Y) *
            (D.oddCount (C₁ * Y ^ 2) : ℝ) + Y ^ (3 / 2 : ℝ) / Real.sqrt a) := by
  classical
  let I := shiftSet D.F D.S
  let J := shiftBound D.F D.S
  let C₁ : ℝ := 4 * d₀ * s₀ * J
  have hjpos {j : ℕ} (hj : j ∈ I) : 0 < j := (Finset.mem_filter.mp hj).2.1
  obtain ⟨hJI, hJmax⟩ := primitiveShiftSet_max D hD
  have hJ : 0 < J := hjpos hJI
  have hI : I ⊆ Finset.Icc 1 J := fun j hj ↦ Finset.mem_Icc.mpr ⟨hjpos hj, (hJmax j hj).1⟩
  obtain ⟨B₁, T₁, hB₁, _, hbad₁⟩ := card_canceling_primePairs_le s₀ hs₀ I
  obtain ⟨B₂, T₂, hB₂, _, hbad₂⟩ := card_canceling_primePairs_le d₀ hd₀ I
  obtain ⟨C₁', hC₁', U₁, hscaled₁⟩ := uniform_scaled_shift_bound hQuadraticLFunctionZeroFree
    hGoodDiscriminantEulerProduct hδ₀ hδ₁ hs₀ hJ I hI
  obtain ⟨C₂', hC₂', U₂, hscaled₂⟩ := uniform_scaled_shift_bound hQuadraticLFunctionZeroFree
    hGoodDiscriminantEulerProduct hδ₀ hδ₁ hd₀ hJ I hI
  let K (d : ℕ) (C : ℝ) : ℝ := 2 * (d.divisors.card : ℝ) * I.card * C
  refine ⟨max (K d₀ C₁' + K s₀ C₂') (B₁ + B₂),
    (add_pos hB₁ hB₂).trans_le (le_max_right _ _),
    max (Real.exp 1) (max (6 * (D.M : ℝ) + 1) (max (C₁ + 1) (max T₁ (max T₂ (max U₁ U₂))))), ?_⟩
  intro Y hY a ha haY
  simp only [max_le_iff] at hY
  obtain ⟨hYexp, hYM, hYC₁, hYT₁, hYT₂, hYU₁, hYU₂⟩ := hY
  have hY₁ : 1 < Y := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hYexp
  have hYpos : 0 < Y := zero_lt_one.trans hY₁
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hX : 0 ≤ C₁ * Y ^ 2 := by positivity
  obtain ⟨k, rfl⟩ := ha
  let c : ℕ := 2 ^ k
  have hc : 0 < c := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hfour : (4 : ℕ) ^ k = c ^ 2 := by
    dsimp [c]
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    rfl
  have hcR : (c : ℝ) = 2 ^ k := by simp [c]
  have hsqrt : Real.sqrt (((4 : ℕ) ^ k : ℕ) : ℝ) = c := by
    rw [hfour, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hk : (2 : ℝ) ^ k ≤ Y ^ ((1 - δ) / 2) := calc
    (2 : ℝ) ^ k = Real.sqrt (((4 : ℕ) ^ k : ℕ) : ℝ) := hcR.symm.trans hsqrt.symm
    _ ≤ Real.sqrt (Y ^ (1 - δ)) := Real.sqrt_le_sqrt haY
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hYpos.le]; congr 1; ring
  let E : ℝ := Real.sqrt Y * Real.log (Real.log Y) / (c * Real.log Y)
  let R : ℝ := Y ^ (3 / 2 : ℝ) / c
  have hlog : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hYexp
  have hloglog : 0 ≤ Real.log (Real.log Y) := Real.log_nonneg hlog
  have hlog₀ : 0 ≤ Real.log Y := zero_le_one.trans hlog
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let A := (Finset.range (⌊C₁ * Y ^ 2⌋₊ + 1)).filter
    (fun n ↦ D.Admissible n ∧ delta D.F n = 1)
  have hA {n : ℕ} : n ∈ A ↔ (n : ℝ) ≤ C₁ * Y ^ 2 ∧ D.Admissible n ∧ delta D.F n = 1 := by
    simp [A, Nat.le_floor_iff hX]
  have hAcard : A.card = D.oddCount (C₁ * Y ^ 2) := by
    change A.card = countUpTo (fun n ↦ D.Admissible n ∧ delta D.F n = 1) (C₁ * Y ^ 2)
    rw [countUpTo, ← Set.ncard_coe_finset]
    congr 1
    ext n
    exact hA
  let P := shiftIntervalPrimes Y ×ˢ shiftIntervalPrimes Y
  let bad (s : ℕ) := P.filter fun pq ↦ ∃ j ∈ I, ∃ u w : ℕ, 0 < u ∧ 0 < w ∧
    j * s * pq.2 = w + c ^ 2 * u ^ 2 ∧ pq.1 ∣ w
  let fibre (d s n : ℕ) := P.filter fun pq ↦ ∃ j ∈ I, RecoverableShift d s c j n pq.1 pq.2
  let covered (d s : ℕ) := bad s ∪ A.biUnion (fibre d s)
  -- Sum the uniform fibre bound over the odd indices, then restore the bad pairs.
  have hfibres {d s : ℕ} (hd' : 0 < d) (hs' : 0 < s) {B C : ℝ} (hC : 0 < C)
      (hb : ((bad s).card : ℝ) ≤ B * R)
      (hπ : ∀ j ∈ I, ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ 2 * J * s * Y →
        (shiftedSquarePrimeCount (j * s) w c Y : ℝ) ≤ C * E) :
      ((covered d s).card : ℝ) ≤ B * R + K d C * A.card * E := by
    have hf {n : ℕ} (hn : n ∈ A) : ((fibre d s n).card : ℝ) ≤ K d C * E := by
      have hnY : (n : ℝ) < Y ^ 3 := calc
        (n : ℝ) ≤ C₁ * Y ^ 2 := (hA.mp hn).1
        _ < Y * Y ^ 2 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = _ := by ring
      have h := card_recoverable_primePairs_le hd' hs' hc (hA.mp hn).2.1.1 I hI hY₁ hnY
        (mul_nonneg hC.le hE) hπ
      calc
        ((fibre d s n).card : ℝ) ≤ 2 * (d.divisors.card : ℝ) * I.card * (C * E) := h
        _ = _ := by dsimp [K]; ring
    calc
      ((covered d s).card : ℝ) ≤ (bad s).card + (A.biUnion (fibre d s)).card := by
        exact_mod_cast Finset.card_union_le (bad s) (A.biUnion (fibre d s))
      _ ≤ B * R + ∑ n ∈ A, ((fibre d s n).card : ℝ) := by
        refine add_le_add hb ?_
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr Finset.card_biUnion_le
      _ ≤ B * R + ∑ _n ∈ A, K d C * E := add_le_add_right (Finset.sum_le_sum fun _ hn ↦ hf hn) _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcov₁ := hfibres hd₀ hs₀ hC₁' (by simpa only [R, mul_div_assoc] using hbad₁ Y hYT₁ c hc)
    (by simpa only [E, hcR] using hscaled₁ Y hYU₁ hYexp k hk)
  have hcov₂ := hfibres hs₀ hd₀ hC₂' (by simpa only [R, mul_div_assoc] using hbad₂ Y hYT₂ c hc)
    (by simpa only [E, hcR] using hscaled₂ Y hYU₂ hYexp k hk)
  let T := P.filter fun (p, q) ↦
    (∀ r ∈ D.S, chi r (d₀ * p) = D.sigma r ∧ chi r (s₀ * q) = D.sigma r) ∧
      shiftSum D.F D.S (4 ^ k) (d₀ * p) (s₀ * q) = 1
  -- In either orientation the extracted witness places the pair in the deletion set
  -- or in a fibre over an odd admissible argument.
  have mem_covered {d s p q : ℕ} (hpq : (p, q) ∈ P)
      (hw : Uniform.PairWitness D c d s (C₁ * Y ^ 2) p q) : (p, q) ∈ covered d s := by
    rcases hw with hb | ⟨n, hn, hadm, hodd, j, hj, hrec⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, hb⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
        ⟨n, hA.mpr ⟨hn, hadm, hodd⟩, Finset.mem_filter.mpr ⟨hpq, j, hj, hrec⟩⟩
  have hcover : T ⊆ covered d₀ s₀ ∪ (covered s₀ d₀).image Prod.swap := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hpq, hsign, hsum⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    have hsum' : shiftSum D.F D.S (c ^ 2) (d₀ * p) (s₀ * q) = 1 := by
      rw [← hfour]
      exact hsum
    rcases Uniform.pairWitness_or_swap hLevelNineModularity hUnramifiedWeightZeroHecke hD
      hd₀ hs₀ hd hs ⟨k, hfour.symm⟩ (by linarith) hp hq hsign hsum' with hw | hw
    · exact Finset.mem_union_left _ (mem_covered hpq hw)
    · have hqp : (q, p) ∈ P := Finset.mem_product.mpr ⟨hq, hp⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q, p), mem_covered hqp hw, rfl⟩)
  change (T.card : ℝ) ≤ _
  rw [hsqrt]
  change (T.card : ℝ) ≤ max (K d₀ C₁' + K s₀ C₂') (B₁ + B₂) *
    (E * (D.oddCount (C₁ * Y ^ 2) : ℝ) + R)
  rw [← hAcard]
  calc
    (T.card : ℝ) ≤ ((covered d₀ s₀ ∪ (covered s₀ d₀).image Prod.swap).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ (covered d₀ s₀).card + (covered s₀ d₀).card := by
      exact_mod_cast (Finset.card_image_of_injective (covered s₀ d₀) Prod.swap_injective ▸
        Finset.card_union_le (covered d₀ s₀) ((covered s₀ d₀).image Prod.swap))
    _ ≤ (K d₀ C₁' + K s₀ C₂') * (E * A.card) + (B₁ + B₂) * R := by
      convert add_le_add hcov₁ hcov₂ using 1
      ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hE (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)

end PartitionParityEtaPowers
