/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Order.OrderClosed
import PartitionParityEtaPowers.Exponents.BalancedLengths
import PartitionParityEtaPowers.Exponents.EntryScarcity
import PartitionParityEtaPowers.Exponents.GridOutput
import PartitionParityEtaPowers.Exponents.RowEntries
import PartitionParityEtaPowers.RowObjects
import PartitionParityEtaPowers.ShiftObjects
import PartitionParityEtaPowers.Shifts.Contracts.OrdinaryDilatedShift

/-! # The length-parity lower bound at the even output -/

public section

open Filter Finset Real
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

open GridOutput

/-- Unpack the defining conditions for a dyadic prime. Used in `eq:grid-even`. -/
private theorem dyadicPrimes_data {A : ℕ → Prop} {V : ℝ} {p : ℕ} (hp : p ∈ dyadicPrimes A V) :
    p.Prime ∧ A p ∧ V ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * V := by
  classical
  simp only [dyadicPrimes, shiftIntervalPrimes, mem_filter, mem_Icc] at hp
  exact ⟨hp.1.2, hp.2, Nat.ceil_le.mp hp.1.1.1,
    (Nat.le_floor_iff' hp.1.2.ne_zero).mp hp.1.1.2⟩

/-- The progression prime number theorem supplies the columns via a weighted dyadic sum.
Used in `eq:grid-even`. -/
private theorem eventually_column_weight : ∀ᶠ V : ℝ in atTop,
    V / 32 ≤ ∑ d ∈ dyadicPrimes (fun d ↦ d ≡ 17 [MOD 24]) V, log (d : ℝ) := by
  classical
  let A (Y : ℝ) := (Ioc 0 ⌊Y⌋₊).filter fun d : ℕ ↦ d.Prime ∧ d ≡ 17 [MOD 24]
  let f (Y : ℝ) := ∑ d ∈ A Y, log (d : ℝ)
  have hlim : Tendsto (fun Y : ℝ ↦ f Y / Y) atTop (𝓝 (1 / 8)) := by
    have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (by decide : Nat.Coprime 17 24)
    have hφ : Nat.totient 24 = 8 := by decide
    simpa only [f, A, hφ, Nat.cast_ofNat, one_div] using h
  have hdouble : Tendsto (fun V : ℝ ↦ 2 * V) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hhi := hlim.eventually_lt_const (by norm_num : 1 / 8 < (5 : ℝ) / 32)
  have hlo := hlim.eventually_const_lt (by norm_num : (3 : ℝ) / 32 < 1 / 8)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hhi, hdouble.eventually hlo] with V hV hhi hlo
  have hV₀ : 0 < V := by linarith
  have hV₂ : V ≤ 2 * V := by linarith
  have hsub : A V ⊆ A (2 * V) := by
    intro p hp
    simp only [A, mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hV₂)⟩, hp.2⟩
  have hdyadic : A (2 * V) \ A V ⊆ dyadicPrimes (fun d ↦ d ≡ 17 [MOD 24]) V := by
    intro p hp
    obtain ⟨hp, hnot⟩ := Finset.mem_sdiff.mp hp
    simp only [A, mem_filter, mem_Ioc] at hp hnot
    have hpV : ⌊V⌋₊ < p := lt_of_not_ge fun h ↦ hnot ⟨⟨hp.1.1, h⟩, hp.2⟩
    have hVp : V ≤ (p : ℝ) := ((Nat.floor_lt (by positivity)).mp hpV).le
    simp only [dyadicPrimes, shiftIntervalPrimes, mem_filter, mem_Icc]
    exact ⟨⟨⟨Nat.ceil_le.mpr hVp, hp.1.2⟩, hp.2.1⟩, hp.2.2⟩
  have hlo' := (lt_div_iff₀ (show 0 < 2 * V by positivity)).mp hlo
  have hhi' := (div_lt_iff₀ hV₀).mp hhi
  calc
    V / 32 ≤ f (2 * V) - f V := by linarith only [hlo', hhi']
    _ = ∑ p ∈ A (2 * V) \ A V, log (p : ℝ) := (sum_sdiff_eq_sub hsub).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hdyadic fun p hp _ ↦
      log_nonneg (by exact_mod_cast (dyadicPrimes_data hp).1.one_lt.le)

/-- A fixed positive saving in the power absorbs the squared logarithmic factor.
Used in `eq:grid-even`. -/
private theorem eventually_rpow_le_rpow_div_log_sq {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ Z : ℝ in atTop, Z ^ a ≤ c * Z ^ b / log Z ^ 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hab)).def hc
  filter_upwards [eventually_gt_atTop (1 : ℝ), h] with Z hZ hpow
  have hZpos : 0 < Z := zero_lt_one.trans hZ
  have hlog := log_pos hZ
  have hpow' : log Z ^ 2 ≤ c * Z ^ (b - a) := by
    apply (le_abs_self (log Z ^ 2)).trans
    simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hZpos.le _), rpow_ofNat] using hpow
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
  calc
    _ ≤ Z ^ a * (c * Z ^ (b - a)) := mul_le_mul_of_nonneg_left hpow' (by positivity)
    _ = c * Z ^ b := by
      rw [mul_left_comm, ← rpow_add hZpos, show a + (b - a) = b by ring]

/-- Ideal first-list bit in a column, obtained by filling the permitted entries with ones.
Used in `eq:grid-even`. -/
private def filledBit (B d : ℕ) : ZMod 2 :=
  ∑ u ∈ dilatedShiftRoots B d 1, if gridInput B d u ≡ 19 [MOD 24] then 1 else 0

/-- A pair is usable if the actual first-list entries match the filling and the pole is absent.
Used in `eq:grid-even`. -/
private def usablePair (B : ℕ) (q : ℕ × ℕ) : Prop :=
  (∀ u ∈ dilatedShiftRoots B q.2 1, gridInput B q.2 u ≡ 19 [MOD 24] →
    faberCoeff q.1 (gridInput B q.2 u) ≠ 0) ∧ shiftPolar 1 q.2 (B * q.1) = 0

private theorem card_le_of_pos_le {F : Finset ℕ} {X : ℝ} (hX : 0 ≤ X)
    (hF : ∀ n ∈ F, 0 < n ∧ (n : ℝ) ≤ X) : (F.card : ℝ) ≤ X := by
  have hsub : F ⊆ Icc 1 ⌊X⌋₊ := fun n hn ↦
    mem_Icc.mpr ⟨(hF n hn).1, Nat.le_floor (hF n hn).2⟩
  have hcard := card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hX)

/-- Each erroneous input or nonzero pole rules out at most one column per possible root.
Used in `eq:grid-even`. -/
private theorem usablePairs_card (R T : Finset ℕ) (B : ℕ) (P S Z : ℝ)
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hB : 0 < (B : ℝ))
    (hR : ∀ ℓ ∈ R, 0 < ℓ ∧ (ℓ : ℝ) ≤ 2 * P)
    (hT : ∀ d ∈ T, (d : ℝ) ≤ Z / 4 ∧ (d : ℝ) ≤ B * S)
    (hsize : 2 * (B : ℝ) * P ≤ Z / 4) :
    ∃ G : Finset (ℕ × ℕ), (∀ q ∈ G, q.1 ∈ R ∧ q.2 ∈ T ∧ usablePair B q) ∧
      (R.card : ℝ) * T.card ≤ G.card +
        ((∑ ℓ ∈ R, (ordinaryRowEntries ℓ 0 S : ℝ)) + 2 * P) * √Z := by
  classical
  let E (ℓ : ℕ) := gridIndices S (fun t ↦ 0 < t ∧ t ≡ 19 [MOD 24] ∧ faberCoeff ℓ t = 0)
  let U := Icc 1 ⌊√Z⌋₊
  let A := (R.sigma E ×ˢ U).image fun p ↦ (p.1.1, B * p.1.2 + p.2 ^ 2)
  let L := (R ×ˢ U).image fun p ↦ (p.1, p.2 ^ 2 - B * p.1)
  let G := (R ×ˢ T).filter (usablePair B)
  let F := (R ×ˢ T).filter fun q ↦ ¬usablePair B q
  have hU (u : ℕ) (hu : 0 < u) (huZ : (u : ℝ) ^ 2 ≤ Z) : u ∈ U :=
    mem_Icc.mpr ⟨hu, Nat.le_floor (le_sqrt_of_sq_le huZ)⟩
  have hF : F ⊆ A ∪ L := by
    rintro ⟨ℓ, d⟩ hq
    obtain ⟨hq, hn⟩ := mem_filter.mp hq
    obtain ⟨hℓ, hd⟩ := mem_product.mp hq
    by_cases hp : shiftPolar 1 d (B * ℓ) = 0
    · have hn' : ¬(∀ u ∈ dilatedShiftRoots B d 1, gridInput B d u ≡ 19 [MOD 24] →
          faberCoeff ℓ (gridInput B d u) ≠ 0) := fun h ↦ hn ⟨h, hp⟩
      push Not at hn'
      obtain ⟨u, hu, ht, hzero⟩ := hn'
      obtain ⟨htpos, heq, husq⟩ := gridInput_data hu
      have hule : (u : ℝ) ^ 2 ≤ Z := by
        have h' : (u : ℝ) ^ 2 ≤ (d : ℝ) := by exact_mod_cast husq.le
        have hnonneg : 0 ≤ Z := by linarith only [(hT d hd).1, Nat.cast_nonneg (α := ℝ) d]
        linarith only [h', (hT d hd).1, hnonneg]
      have huU := hU u (squareRoots_data (mem_filter.mp hu).1).1 hule
      have htS : (gridInput B d u : ℝ) ≤ S := by
        apply (le_of_mul_le_mul_left ?_ hB)
        have h' : B * gridInput B d u ≤ d := by omega
        exact (show (B : ℝ) * (gridInput B d u : ℝ) ≤ (d : ℝ) by exact_mod_cast h').trans
          (hT d hd).2
      apply mem_union.mpr
      exact Or.inl (mem_image.mpr ⟨(⟨ℓ, gridInput B d u⟩, u),
        mem_product.mpr ⟨mem_sigma.mpr ⟨hℓ, (mem_gridIndices hS).mpr ⟨htS, htpos, ht, hzero⟩⟩, huU⟩,
        Prod.ext rfl heq.symm⟩)
    · have hw : ∃ u : ℕ, 0 < u ∧ d + B * ℓ = u ^ 2 := by
        simp only [shiftPolar, Nat.div_one, one_mul] at hp
        split at hp
        next h => exact ⟨_, h.1, by simpa using h.2.2⟩
        next => exact (hp rfl).elim
      obtain ⟨u, hu, heq⟩ := hw
      have heq' : (d : ℝ) + (B : ℝ) * ℓ = (u : ℝ) ^ 2 := by exact_mod_cast heq
      have hℓbound : (B : ℝ) * ℓ ≤ Z / 4 := by
        calc
          _ ≤ (B : ℝ) * (2 * P) := mul_le_mul_of_nonneg_left (hR ℓ hℓ).2 hB.le
          _ ≤ Z / 4 := by linarith only [hsize]
      have huZ : (u : ℝ) ^ 2 ≤ Z := by
        linarith only [heq', hℓbound, (hT d hd).1, sq_nonneg (u : ℝ)]
      apply mem_union.mpr
      exact Or.inr (mem_image.mpr ⟨(ℓ, u), mem_product.mpr ⟨hℓ, hU u hu huZ⟩,
        Prod.ext rfl (show u ^ 2 - B * ℓ = d by omega)⟩)
  have hcardU : (U.card : ℝ) ≤ √Z :=
    card_le_of_pos_le (sqrt_nonneg _) fun u hu ↦
      ⟨(mem_Icc.mp hu).1, (Nat.le_floor_iff (sqrt_nonneg _)).mp (mem_Icc.mp hu).2⟩
  have hcardR := card_le_of_pos_le (show 0 ≤ 2 * P by positivity) hR
  have hsum : ((R.sigma E).card : ℝ) = ∑ ℓ ∈ R, (ordinaryRowEntries ℓ 0 S : ℝ) := by
    rw [card_sigma, Nat.cast_sum]
    apply sum_congr rfl
    intro ℓ _
    rw [show (E ℓ).card = ordinaryRowEntries ℓ 0 S from card_gridIndices hS _]
  have hcardF : (F.card : ℝ) ≤ ((R.sigma E).card + R.card) * U.card := by
    have hfn : F.card ≤ (A ∪ L).card := card_le_card hF
    have hA : A.card ≤ (R.sigma E).card * U.card := card_image_le.trans_eq (card_product _ _)
    have hL : L.card ≤ R.card * U.card := card_image_le.trans_eq (card_product _ _)
    exact_mod_cast hfn.trans ((card_union_le A L).trans
      ((Nat.add_le_add hA hL).trans_eq (Nat.add_mul _ _ _).symm))
  have hsplit : (G.card : ℝ) + F.card = (R.card : ℝ) * T.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := R ×ˢ T) (usablePair B)).trans
      (card_product R T)
  refine ⟨G, ?_, ?_⟩
  · intro q hq
    obtain ⟨hRT, hgood⟩ := mem_filter.mp hq
    exact ⟨(mem_product.mp hRT).1, (mem_product.mp hRT).2, hgood⟩
  · rw [← hsplit]
    apply add_le_add_right
    refine hcardF.trans (mul_le_mul ?_ hcardU (Nat.cast_nonneg _) (by positivity))
    rw [← hsum]
    exact add_le_add_right hcardR _

/-- Opposite parity of the filled column and the row length forces a zero coefficient.
Used in `eq:grid-even`. -/
private theorem exists_zero_opposite {ℓ d B : ℕ} (hℓ : 0 < ℓ) (hd : 0 < d)
    (hB : ∃ k : ℕ, B = 2 ^ k) (huse : usablePair B (ℓ, d))
    (hsupport : ∀ t : ℕ, 0 < t → ¬ t ≡ 19 [MOD 24] → faberCoeff ℓ t = 0)
    (hparity : filledBit B d ≠ ((squareShiftRoots 1 (B * ℓ) 1).card : ZMod 2)) :
    ∃ v ∈ squareShiftRoots 1 (B * ℓ) 1, faberCoeff d ((B : ℤ) * ℓ - (v : ℤ) ^ 2) = 0 := by
  classical
  by_contra! hnonzero
  have hfirst :
      (∑ u ∈ dilatedShiftRoots B d 1, faberCoeff ℓ (gridInput B d u)) = filledBit B d := by
    apply sum_congr rfl
    intro u hu
    by_cases ht : gridInput B d u ≡ 19 [MOD 24]
    · rw [ite_eq_left ht]
      exact (zmod_two_eq_zero_or_one _).resolve_left (huse.1 u hu ht)
    · rw [ite_eq_right ht]
      exact hsupport _ (gridInput_data hu).1 ht
  have hsecond : (∑ v ∈ squareShiftRoots 1 (B * ℓ) 1,
      faberCoeff d ((B : ℤ) * ℓ - (v : ℤ) ^ 2)) =
      ((squareShiftRoots 1 (B * ℓ) 1).card : ZMod 2) := by
    calc
      _ = ∑ _v ∈ squareShiftRoots 1 (B * ℓ) 1, (1 : ZMod 2) :=
        sum_congr rfl fun v hv ↦ (zmod_two_eq_zero_or_one _).resolve_left (hnonzero v hv)
      _ = _ := by simp
  have hid := ordinaryDilatedShiftIdentity ℓ d B hℓ hd hB
  change (∑ u ∈ dilatedShiftRoots B d 1, faberCoeff ℓ (gridInput B d u)) + _ = _ at hid
  rw [hfirst, hsecond, huse.2] at hid
  apply hparity
  have hneg (j : ZMod 2) : -j = j := by
    rcases zmod_two_eq_zero_or_one j with rfl | rfl
    · exact neg_zero
    · decide
  rw [← hneg ((squareShiftRoots 1 (B * ℓ) 1).card : ZMod 2)]
  exact eq_neg_of_add_eq_zero_left hid

private theorem exists_majority_bit (T : Finset ℕ) (B : ℕ) :
    ∃ j : ZMod 2, (T.card : ℝ) / 2 ≤ ((T.filter (fun d ↦ filledBit B d = j)).card : ℝ) := by
  classical
  let T₀ := T.filter (fun d ↦ filledBit B d = 0)
  let T₁ := T.filter (fun d ↦ filledBit B d = 1)
  have h₁ : T.filter (fun d ↦ filledBit B d ≠ 0) = T₁ := by
    apply filter_congr
    intro d _
    rcases zmod_two_eq_zero_or_one (filledBit B d) with h | h <;> simp [h]
  have heq : (T₀.card : ℝ) + T₁.card = T.card := by
    have h := card_filter_add_card_filter_not (s := T) (fun d ↦ filledBit B d = 0)
    rw [h₁] at h
    exact_mod_cast h
  rcases le_total (T₀.card : ℝ) (T₁.card : ℝ) with h | h
  · exact ⟨1, by change (T.card : ℝ) / 2 ≤ T₁.card; linarith⟩
  · exact ⟨0, by change (T.card : ℝ) / 2 ≤ T₀.card; linarith⟩

/-- The length-parity lower bound at the even output (`lem:grid`). -/
@[blueprint "lem_even_grid_count"]
theorem evenGridCount
    (hMod : Inputs.LevelNineModularity)
    (hHecke : Inputs.UnramifiedWeightZeroHecke)
    (hSecond : Inputs.SecondDerivativeExpSum) (hET : Inputs.ErdosTuranDiscrepancy)
    (hSieve : Inputs.MatomakiLinearUpperSieve)
    (x : ℝ) (hx : 1 / 4 < x) (hx' : x < 1 / 2) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ Z : ℝ in atTop,
      (partCount 0 Z : ℝ) < c₁ * Z ^ (1 / 2 + x) / (Real.log Z) ^ 2 →
        c₂ * Z ^ (1 + x) / (Real.log Z) ^ 2 ≤ (partCount 0 (Z ^ (1 + 2 * x)) : ℝ) := by
  classical
  have hx₀ : 0 < x := by linarith
  obtain ⟨c, hc, b₀, hb₀, hbalanced⟩ := balancedLengths hSecond hET hSieve
  obtain ⟨C, hC, hscarce⟩ := entryScarcity hMod hHecke x hx₀ (by linarith)
  obtain ⟨F, hF, hfibers⟩ := exists_oppositeFiber_bound 3 (1 / 2) (by norm_num) (by norm_num)
  let b := min b₀ 1
  have hb : 0 < b := lt_min hb₀ zero_lt_one
  let a := b / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₈ : a ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let κ := c * a / 64
  let M := F * √(1 / b)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  let c₁ := κ / (4 * C)
  refine ⟨c₁, by dsimp [c₁]; positivity, κ / (4 * M), by positivity, ?_⟩
  have hPtop : Tendsto (fun Z : ℝ ↦ Z ^ x) atTop atTop := tendsto_rpow_atTop hx₀
  have hVtop : Tendsto (fun Z : ℝ ↦ a * Z) atTop atTop := tendsto_id.const_mul_atTop ha
  have hsepE := eventually_rpow_le_rpow_div_log_sq (show 2 * x < 1 by linarith)
    (show 0 < a / 4 by positivity)
  have hroughE := eventually_rpow_le_rpow_div_log_sq (show (1 / 2 : ℝ) < 1 by norm_num) ha
  have hSE := eventually_rpow_le_rpow_div_log_sq (show 3 / 2 - x < 1 + x by linarith)
    (show 0 < κ / C by positivity)
  have hPE := eventually_rpow_le_rpow_div_log_sq (show x + 1 / 2 < 1 + x by linarith)
    (show 0 < κ / 8 by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    hPtop.eventually_ge_atTop (16 / b), hPtop.eventually hbalanced,
    hVtop.eventually eventually_column_weight, hscarce, hsepE, hroughE, hSE, hPE]
    with Z hZ hlogZ₁ hPbig hbal hweight hsc hsep0 hrough0 hS0 hP0
  intro hsmall
  let P := rowPrimeScale Z x
  let S := rowInputScale 1 Z x
  -- Use a dyadic column interval guaranteed to lie below `B * S` for every allowed `B`.
  let V := a * Z
  let scale := Z ^ (1 + x) / log Z ^ 2
  have hZ₁ : 1 < Z := by linarith
  have hZ₀ : 0 < Z := by linarith
  have hlogZ := log_pos hZ₁
  have hlogsq : 1 ≤ log Z ^ 2 := by nlinarith only [hlogZ₁, sq_nonneg (log Z - 1)]
  have hP : 0 < P := rpow_pos_of_pos hZ₀ _
  have hS : 0 < S := by dsimp [S, rowInputScale]; positivity
  obtain ⟨B, hBpow, hBP₀, hBP, hlength⟩ := hbal
  change (B : ℝ) ≤ P at hBP
  have hBlo : b * P ≤ (B : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le).trans hBP₀
  have hB : 0 < (B : ℝ) := (mul_pos hb hP).trans_le hBlo
  have hB₁₆ : 16 ≤ B := by
    have h : (16 : ℝ) ≤ B := ((div_le_iff₀ hb).mp (show 16 / b ≤ P from hPbig)).trans
      (by simpa only [mul_comm b P] using hBlo)
    exact_mod_cast h
  have hBtwo := exists_eq_two_pow_of_powerFour hBpow
  have hSdef : S = Z / (4 * P) := by simp [S, rowInputScale, P]
  have hPS : P * S = Z / 4 := by rw [hSdef, ← div_div, mul_div_cancel₀ _ hP.ne']
  have hV₀ : 0 < V := mul_pos ha hZ₀
  have hV_upper : 2 * V ≤ Z / 4 := by
    dsimp [V]
    nlinarith only [mul_le_mul_of_nonneg_right ha₈ hZ₀.le]
  have hV_input : 2 * V ≤ (B : ℝ) * S := by
    calc
      2 * V = (b * P) * S := by rw [mul_assoc, hPS]; dsimp [V, a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBlo hS.le
  have hsep : 2 * P ^ 2 < V := by
    have hh : Z ^ (2 * x) ≤ a / 4 * Z := by
      refine hsep0.trans ?_
      rw [rpow_one]
      exact div_le_self (by positivity) hlogsq
    have hP₂ : P ^ 2 = Z ^ (2 * x) := by
      dsimp [P, rowPrimeScale]
      rw [← rpow_ofNat, ← rpow_mul hZ₀.le, mul_comm x]
    rw [hP₂]
    dsimp [V]
    linarith only [hh, hV₀]
  have hrough : Z ^ (1 / 2 : ℝ) ≤ V := by
    refine hrough0.trans ?_
    rw [rpow_one]
    exact div_le_self (by positivity) hlogsq
  have hsize : 2 * (B : ℝ) * P ≤ Z / 4 := by
    have h := mul_le_mul_of_nonneg_right hBP hP.le
    linarith only [h, hsep.le, hV_upper, hV₀]
  -- Choose the majority bit among the columns, then take rows of the opposite parity.
  let T₀ := dyadicPrimes (fun d ↦ d ≡ 17 [MOD 24]) V
  have hcol : V / 32 ≤ (T₀.card : ℝ) * log Z := by
    calc
      _ ≤ ∑ d ∈ T₀, log (d : ℝ) := hweight
      _ ≤ ∑ _d ∈ T₀, log Z := by
        apply sum_le_sum
        intro d hd
        have h := dyadicPrimes_data hd
        apply log_le_log (by exact_mod_cast h.1.pos)
        linarith only [h.2.2.2, hV_upper, hZ₀]
      _ = _ := by simp
  obtain ⟨j, hj⟩ := exists_majority_bit T₀ B
  let T := T₀.filter (fun d ↦ filledBit B d = j)
  let R := (ordinaryRowPrimes Z x).filter (fun ℓ ↦
    ((squareShiftRoots 1 (B * ℓ) 1).card : ZMod 2) = j + 1)
  have hTdata {d : ℕ} (hd : d ∈ T) :
      d.Prime ∧ d ≡ 17 [MOD 24] ∧ V ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * V :=
    dyadicPrimes_data (mem_filter.mp hd).1
  have hRdata {ℓ : ℕ} (hℓ : ℓ ∈ R) :
      ℓ.Prime ∧ ℓ ≡ 5 [MOD 24] ∧ P ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ 2 * P :=
    dyadicPrimes_data (mem_filter.mp hℓ).1
  have hTcard : V / (64 * log Z) ≤ (T.card : ℝ) := by
    apply (div_le_iff₀ (show 0 < 64 * log Z by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right (show (T₀.card : ℝ) / 2 ≤ T.card from hj) hlogZ.le
    linarith only [hm, hcol]
  have hPz : P ≤ Z :=
    (rpow_le_rpow_of_exponent_le hZ₁.le (by linarith : x ≤ 1)).trans_eq (rpow_one Z)
  have hP₁ : 1 < P := one_lt_rpow hZ₁ hx₀
  have hRcard : c * P / log Z ≤ (R.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (log_pos hP₁) (log_le_log hP hPz)).trans
      (hlength (j + 1))
  have hretained : κ * scale ≤ (R.card : ℝ) * T.card := by
    calc
      _ = (c * P / log Z) * (V / (64 * log Z)) := by
        dsimp [κ, scale, P, V, rowPrimeScale]
        rw [rpow_add hZ₀, rpow_one]
        ring
      _ ≤ _ := mul_le_mul hRcard hTcard (by positivity) (Nat.cast_nonneg _)
  obtain ⟨G, hG, hGrid⟩ := usablePairs_card R T B P S Z hP.le hS.le hB
    (fun ℓ hℓ ↦ ⟨(hRdata hℓ).1.pos, (hRdata hℓ).2.2.2⟩)
    (fun d hd ↦ ⟨(hTdata hd).2.2.2.trans hV_upper, (hTdata hd).2.2.2.trans hV_input⟩) hsize
  have hentry : (∑ ℓ ∈ R, (ordinaryRowEntries ℓ 0 S : ℝ)) ≤ C * ((partCount 0 Z : ℝ) + S) :=
    (sum_le_sum_of_subset_of_nonneg (fun _ h ↦ (mem_filter.mp h).1)
      (fun _ _ _ ↦ Nat.cast_nonneg _)).trans (hsc.1 0)
  -- The input scarcity bound pays for replacements; the other two error terms are smaller powers.
  have hNerr : C * (partCount 0 Z : ℝ) * √Z ≤ κ * scale / 4 := by
    calc
      _ ≤ C * (c₁ * Z ^ (1 / 2 + x) / log Z ^ 2) * √Z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall.le hC.le) (sqrt_nonneg Z)
      _ = κ * scale / 4 := by
        have hpow : Z ^ (1 / 2 + x) * √Z = Z ^ (1 + x) := by
          rw [sqrt_eq_rpow, ← rpow_add hZ₀, show (1 / 2 + x) + 1 / 2 = 1 + x by ring]
        dsimp [scale, c₁]
        rw [← hpow]
        field_simp
  have hSerr : C * S * √Z ≤ κ * scale / 4 := by
    have he : S * √Z = Z ^ (3 / 2 - x) / 4 := by
      rw [hSdef, sqrt_eq_rpow, show (3 / 2 - x : ℝ) = (1 + 1 / 2) - x by ring,
        rpow_sub hZ₀, rpow_add hZ₀, rpow_one]
      dsimp [P, rowPrimeScale]
      ring
    rw [mul_assoc, he]
    calc
      _ ≤ C * ((κ / C * scale) / 4) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simpa only [scale, mul_div_assoc] using hS0
      _ = κ * scale / 4 := by field_simp
  have hPerr : 2 * P * √Z ≤ κ * scale / 4 := by
    have he : P * √Z = Z ^ (x + 1 / 2) := by
      dsimp [P, rowPrimeScale]
      rw [sqrt_eq_rpow, rpow_add hZ₀]
    rw [mul_assoc, he]
    have hh : Z ^ (x + 1 / 2) ≤ κ / 8 * scale := by
      simpa only [scale, mul_div_assoc] using hP0
    linarith only [hh]
  have hgood : κ * scale / 4 ≤ (G.card : ℝ) := by
    have ht := mul_le_mul_of_nonneg_right (add_le_add_left hentry (2 * P)) (sqrt_nonneg Z)
    nlinarith only [hGrid, hretained, ht, hNerr, hSerr, hPerr]
  -- Produce one opposite root per usable pair, and map it to its partition index.
  have hwitness (q : ℕ × ℕ) (hq : q ∈ G) :
      ∃ v ∈ squareShiftRoots 1 (B * q.1) 1,
        faberCoeff q.2 ((B : ℤ) * q.1 - (v : ℤ) ^ 2) = 0 := by
    obtain ⟨hr, hd, huse⟩ := hG q hq
    apply exists_zero_opposite (hRdata hr).1.pos (hTdata hd).1.pos hBtwo huse
      (hsc.2 q.1 (mem_filter.mp hr).1).1
    rw [(mem_filter.mp hd).2, (mem_filter.mp hr).2]
    intro he
    have hh : j + 0 = j + 1 := by simpa only [add_zero] using he
    exact zero_ne_one (add_left_cancel hh)
  let v (q : ℕ × ℕ) := if h : q ∈ G then (hwitness q h).choose else 0
  let n (q : ℕ × ℕ) := partitionIndex B q.1 q.2 (v q)
  let X := Z ^ (1 + 2 * x)
  have hX : 0 < X := rpow_pos_of_pos hZ₀ _
  have hZX : Z ≤ X := calc
    Z = Z ^ (1 : ℝ) := (rpow_one Z).symm
    _ ≤ X := rpow_le_rpow_of_exponent_le hZ₁.le (by linarith)
  have hdata (q : ℕ × ℕ) (hq : q ∈ G) :
      0 < n q ∧ (n q : ℝ) ≤ X ∧ 24 * (n q : ℝ) - 1 ≤ Z ^ (3 : ℝ) ∧
        (partitionNumber (n q) : ZMod 2) = 0 ∧
        (q.2, v q, q.1) ∈ oppositeFiber Z (1 / 2) P B (n q) := by
    obtain ⟨hr, hd, _⟩ := hG q hq
    obtain ⟨hv, hz⟩ : v q ∈ squareShiftRoots 1 (B * q.1) 1 ∧
        faberCoeff q.2 ((B : ℤ) * q.1 - (v q : ℤ) ^ 2) = 0 := by
      simpa only [v, dite_eq_left hq] using (hwitness q hq).choose_spec
    have hℓB : ((B * q.1 : ℕ) : ℝ) ≤ 2 * P ^ 2 := by
      rw [Nat.cast_mul]
      calc
        _ ≤ P * (2 * P) := mul_le_mul hBP (hRdata hr).2.2.2 (Nat.cast_nonneg _) hP.le
        _ = _ := by ring
    have hsmallB : B * q.1 < q.2 := by
      exact_mod_cast (hℓB.trans_lt (hsep.trans_le (hTdata hd).2.2.1))
    have hcop : q.2.Coprime (B * q.1 - v q ^ 2) :=
      (hTdata hd).1.coprime_iff_not_dvd.mpr fun hdvd ↦
        ((Nat.sub_le _ _).trans_lt hsmallB).not_ge
          (Nat.le_of_dvd (Nat.sub_pos_of_lt (squareRoots_data hv).2.2) hdvd)
    obtain ⟨hn, he, hcoeff⟩ := partition_of_coprime_opposite hMod hHecke
      (powerFour_mod hBpow hB₁₆) (hRdata hr).2.1 (hTdata hd).1.pos (hTdata hd).2.1 hv hcop
    change 0 < n q at hn
    change 24 * n q - 1 = q.2 * (B * q.1 - v q ^ 2) at he
    have he' : 24 * (n q : ℝ) - 1 = (q.2 : ℝ) * ((B * q.1 - v q ^ 2 : ℕ) : ℝ) := by
      have hh : 24 * n q = q.2 * (B * q.1 - v q ^ 2) + 1 := by omega
      have hh' : 24 * (n q : ℝ) = (q.2 : ℝ) * ((B * q.1 - v q ^ 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hh
      linarith only [hh']
    have hprod : 24 * (n q : ℝ) - 1 ≤ X / 2 := by
      rw [he']
      calc
        _ ≤ (Z / 4) * (2 * P ^ 2) := by
          have ht : ((B * q.1 - v q ^ 2 : ℕ) : ℝ) ≤ ((B * q.1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.sub_le _ _)
          exact mul_le_mul ((hTdata hd).2.2.2.trans hV_upper) (ht.trans hℓB)
            (Nat.cast_nonneg _) (by positivity)
        _ = X / 2 := by
          dsimp [X, P, rowPrimeScale]
          rw [rpow_add hZ₀, rpow_one, mul_comm 2 x, rpow_mul hZ₀.le, rpow_ofNat]
          ring
    have hnX : (n q : ℝ) ≤ X := by linarith only [hprod, hZX, hZ]
    have hnK : 24 * (n q : ℝ) - 1 ≤ Z ^ (3 : ℝ) :=
      (hprod.trans (div_le_self hX.le (by norm_num))).trans
        (rpow_le_rpow_of_exponent_le hZ₁.le (by linarith))
    refine ⟨hn, hnX, hnK, hcoeff.symm.trans hz, mem_oppositeFiber_of_root (hTdata hd).1.pos
      (hRdata hr).2.2.1 (hRdata hr).2.2.2 hv he ?_⟩
    intro p hp hpd
    rcases (hTdata hd).1.eq_one_or_self_of_dvd p hpd with hp' | rfl
    · exact (hp.ne_one hp').elim
    · exact hrough.trans (hTdata hd).2.2.1
  have hB₁ : 1 ≤ B := by omega
  have hMB : F * √(P / (B : ℝ)) ≤ M := by
    apply mul_le_mul_of_nonneg_left _ hF.le
    apply sqrt_le_sqrt
    exact (div_le_div_iff₀ hB hb).mpr (by simpa only [one_mul, mul_comm P b] using hBlo)
  have hcount := card_le_count_of_fibers hX.le hM.le v n
    (fun q hq ↦ ⟨(hdata q hq).2.1, (hdata q hq).2.2.2.1, (hdata q hq).2.2.2.2⟩)
    (fun q hq ↦ (hfibers Z P B (n q) hZ hB₁ hBP hBtwo (hdata q hq).1 (hdata q hq).2.2.1).trans hMB)
  apply (le_of_mul_le_mul_left ?_ hM)
  calc
    _ = κ * scale / 4 := by dsimp [scale]; field_simp
    _ ≤ _ := hgood.trans hcount

end PartitionParityEtaPowers.Exponents
