/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.Rows.Objects

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Rows.Upper

/-! # Selecting a common plateau in sparse rows -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open Filter

/-- The loss `η` tends to zero, but `Z ^ η` dominates every fixed power of `log Z`.
Used in `eq:plateau`. -/
private theorem eventually_plateau_eta {C ε M L₀ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hM : 0 < M) :
    ∀ᶠ Z : ℝ in atTop, 1 < Z ∧ L₀ < Real.log Z ∧ 0 < C / Real.log (Real.log Z) ∧
      C / Real.log (Real.log Z) ≤ ε ∧ Real.log 4 ≤ Real.log (Real.log Z) ∧ 1 < Real.log Z ∧
      Z ^ (-(C / Real.log (Real.log Z))) ≤ (Real.log Z) ^ (-M) := by
  have hsquare := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (div_pos hC hM)
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop L₀,
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (max (C / ε) (Real.log 4)), Real.tendsto_log_atTop.eventually hsquare]
    with Z hZ hL₀ hL hLL hs
  change max (C / ε) (Real.log 4) ≤ Real.log (Real.log Z) at hLL
  have hLpos : 0 < Real.log Z := by linarith
  have hLLpos : 0 < Real.log (Real.log Z) := Real.log_pos hL
  have hs' : Real.log (Real.log Z) ^ 2 ≤ C / M * Real.log Z := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hLpos.le,
      abs_of_nonneg (sq_nonneg (Real.log (Real.log Z)))] using hs
  refine ⟨hZ, hL₀, div_pos hC hLLpos, ?_, (le_max_right _ _).trans hLL, hL, ?_⟩
  · apply (div_le_iff₀ hLLpos).2
    have hh := (div_le_iff₀ hε).mp ((le_max_left _ _).trans hLL)
    linarith only [hh]
  · rw [Real.rpow_def_of_pos (by linarith : 0 < Z), Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    have hsq := mul_le_mul_of_nonneg_right hs' hM.le
    have heq : C / M * Real.log Z * M = C * Real.log Z := by field_simp
    rw [heq] at hsq
    have hh : M * Real.log (Real.log Z) * Real.log (Real.log Z) ≤ C * Real.log Z := by
      nlinarith only [hsq]
    have hle := (le_div_iff₀ hLLpos).2 hh
    have he : C * Real.log Z / Real.log (Real.log Z) =
        Real.log Z * (C / Real.log (Real.log Z)) := by ring
    rw [he] at hle
    linarith only [hle]

private def quarterScale (S : ℝ) (i : ℕ) : ℝ := S * (1 / 4 : ℝ) ^ i

private theorem quarterScale_eq (S : ℝ) (i : ℕ) :
    quarterScale S i = S * (4 : ℝ) ^ (-(i : ℤ)) := by
  simp [quarterScale, one_div, inv_pow]

private theorem rowInputCount_monotone (D : LocalData) (ℓ : ℕ) : Monotone (rowInputCount D ℓ) := by
  intro U V hUV
  unfold rowInputCount countUpTo
  apply Set.ncard_le_ncard
  · exact fun n hn => ⟨hn.1.trans hUV, hn.2⟩
  · exact (Set.finite_Iic ⌊V⌋₊).subset fun n hn => Nat.le_floor hn.1

/-- The logarithmic range on one row guarantees a drop no larger than `η`. Used in `eq:plateau`. -/
private theorem exists_small_drop (f : ℕ → ℝ) {k : ℕ} {η : ℝ}
    (hstart : f 0 < 1) (hend : 0 ≤ f k) (hk : 1 ≤ (k : ℝ) * η) :
    ∃ i < k, f i - f (i + 1) ≤ η := by
  by_contra! h
  have hacc : ∀ j ≤ k, f j + (j : ℝ) * η ≤ f 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j < k := Nat.lt_of_succ_le hj
      have hh := ih hj'.le
      push_cast
      linarith [h j hj']
  linarith [hacc k le_rfl]

/-- The last cutoff is still within the inverse-logarithmic range of the uniform estimate.
Used in `eq:plateau`. -/
private theorem quarterScale_ceil_ge {C Z : ℝ} (hC : 0 < C) (hL : 1 < Real.log Z)
    (hLL : Real.log 4 ≤ Real.log (Real.log Z)) :
    let η := C / Real.log (Real.log Z)
    (Real.log Z) ^ (-(1 + Real.log 4 / C)) ≤ quarterScale 1 ⌈1 / η⌉₊ := by
  dsimp only
  let η := C / Real.log (Real.log Z)
  have hLpos : 0 < Real.log Z := zero_lt_one.trans hL
  have hη : 0 < η := div_pos hC (Real.log_pos hL)
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 1 / η by positivity)).le
  have hinv : 1 / η = Real.log (Real.log Z) / C := by simp [η, div_eq_mul_inv]
  change (Real.log Z) ^ (-(1 + Real.log 4 / C)) ≤ quarterScale 1 ⌈1 / η⌉₊
  rw [hinv] at hceil ⊢
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [quarterScale_eq, one_mul]
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hLpos _) (by positivity),
    Real.log_rpow hLpos, Real.log_zpow, Int.cast_neg, Int.cast_natCast]
  have hh : (⌈Real.log (Real.log Z) / C⌉₊ : ℝ) * Real.log 4 ≤
      (1 + Real.log 4 / C) * Real.log (Real.log Z) := by
    calc
      _ ≤ (Real.log (Real.log Z) / C + 1) * Real.log 4 := mul_le_mul_of_nonneg_right hceil h4
      _ = Real.log 4 / C * Real.log (Real.log Z) + Real.log 4 := by ring
      _ ≤ _ := by linarith only [hLL]
  linarith only [hh]

/-- Pigeonhole the drop index and the rounded logarithmic height of the good rows.
Used in `eq:plateau`. -/
private theorem plateau_of_good_rows (D : LocalData) (K : ℝ) (R : RowPrimeClass D)
    {x Z η c : ℝ} (hZ : 1 < Z) (hη : 0 < η) (hη' : η ≤ 1) (hc : 0 < c)
    (hS : 0 ≤ rowInputScale K Z x) (G : Finset ℕ)
    (hG : G ⊆ dyadicPrimes R.RowPrime (rowPrimeScale Z x))
    (hcard : c * rowPrimeScale Z x / Real.log Z / 2 ≤ (G.card : ℝ))
    (hgood : ∀ ℓ ∈ G,
      (rowInputCount D ℓ (rowInputScale K Z x) : ℝ) ≤ Z ^ (1 / 2 - 10 * η) ∧
      Z ^ (3 / 4 - x - η) ≤
        (rowInputCount D ℓ (quarterScale (rowInputScale K Z x) ⌈1 / η⌉₊) : ℝ)) :
    ∃ U h A, Plateau D K R x Z η (c / 8) U h A := by
  classical
  let S := rowInputScale K Z x
  let k := ⌈1 / η⌉₊
  let U := quarterScale S
  let B (ℓ i : ℕ) : ℝ := rowInputCount D ℓ (U i)
  let f (ℓ i : ℕ) := Real.log (B ℓ i) / Real.log Z
  have hZpos : 0 < Z := zero_lt_one.trans hZ
  have hL := Real.log_pos hZ
  have hU : Antitone U := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hS
  have hU0 : U 0 = S := by simp [U, quarterScale]
  have hUstep (i : ℕ) : U (i + 1) = U i / 4 := by
    simp [U, quarterScale, pow_succ, div_eq_mul_inv, mul_assoc]
  have hB (ℓ : ℕ) : Antitone (B ℓ) :=
    fun i j hij => Nat.cast_le.mpr (rowInputCount_monotone D ℓ (hU hij))
  have hk₁ : 1 / η ≤ (k : ℝ) := Nat.le_ceil _
  have hk₂ : (k : ℝ) < 1 / η + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkη : 1 ≤ (k : ℝ) * η := (div_le_iff₀ hη).mp hk₁
  have hkη' : (k : ℝ) * η ≤ 2 := by
    have h := (lt_div_iff₀ hη).mp (show (k : ℝ) - 1 < 1 / η by linarith)
    nlinarith only [h, hη']
  have hkpos : 0 < k := by
    exact_mod_cast ((div_pos one_pos hη).trans_le hk₁)
  have hf_bounds (ℓ : ℕ) (hℓ : ℓ ∈ G) (i : ℕ) (hi : i ≤ k) :
      0 < B ℓ i ∧ 0 ≤ f ℓ i ∧ 3 / 4 - x - η ≤ f ℓ i ∧ f ℓ i ≤ 1 / 2 - 10 * η := by
    obtain ⟨hfirst, hlast⟩ := hgood ℓ hℓ
    have hb₁ : Z ^ (3 / 4 - x - η) ≤ B ℓ i := hlast.trans (hB ℓ hi)
    have hb₂ : B ℓ i ≤ Z ^ (1 / 2 - 10 * η) :=
      (hB ℓ (Nat.zero_le i)).trans (by simpa [B, hU0] using hfirst)
    have hbp : 0 < B ℓ i := (Real.rpow_pos_of_pos hZpos _).trans_le hb₁
    have hb_one : 1 ≤ B ℓ i := by
      dsimp only [B] at hbp ⊢
      exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hbp : 0 < rowInputCount D ℓ (U i)))
    exact ⟨hbp, div_nonneg (Real.log_nonneg hb_one) hL.le,
      (le_div_iff₀ hL).2 ((Real.rpow_le_iff_le_log hZpos hbp).1 hb₁),
      (div_le_iff₀ hL).2 ((Real.le_rpow_iff_log_le hbp hZpos).1 hb₂)⟩
  have hlabel (ℓ : ℕ) : ∃ p : ℕ × ℕ, ℓ ∈ G →
      p.1 < k ∧ p.2 < k ∧ 3 / 4 - x - 2 * η ≤ (p.2 : ℝ) * η ∧
      (p.2 : ℝ) * η ≤ 1 / 2 - 10 * η ∧
      Z ^ ((p.2 : ℝ) * η - η) ≤ (rowInputCount D ℓ (U p.1 / 4) : ℝ) ∧
      B ℓ p.1 ≤ Z ^ ((p.2 : ℝ) * η + η) := by
    by_cases hℓ : ℓ ∈ G
    · obtain ⟨i, hi, hdrop⟩ := exists_small_drop (f ℓ)
        (by linarith [(hf_bounds ℓ hℓ 0 (Nat.zero_le _)).2.2.2])
        (hf_bounds ℓ hℓ k le_rfl).2.1 hkη
      obtain ⟨hbi, hfi, hlow, hhigh⟩ := hf_bounds ℓ hℓ i hi.le
      have hbj := (hf_bounds ℓ hℓ (i + 1) (Nat.succ_le_of_lt hi)).1
      let j := ⌊f ℓ i / η⌋₊
      have hj₁ : (j : ℝ) * η ≤ f ℓ i :=
        (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hfi hη.le))
      have hj₂ : f ℓ i < (j : ℝ) * η + η := by
        have hh := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (f ℓ i / η))
        linarith only [hh]
      have hj : j < k := by
        by_contra! hj
        have hh : (k : ℝ) * η ≤ (j : ℝ) * η := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hη.le
        linarith
      refine ⟨(i, j), fun _ => ⟨hi, hj, by linarith, hj₁.trans hhigh, ?_, ?_⟩⟩
      · rw [← hUstep]
        apply (Real.rpow_le_iff_le_log hZpos hbj).2
        exact (le_div_iff₀ hL).1 (show (j : ℝ) * η - η ≤ f ℓ (i + 1) by linarith)
      · apply (Real.le_rpow_iff_log_le hbi hZpos).2
        exact (div_le_iff₀ hL).1 hj₂.le
    · exact ⟨(0, 0), fun h => (hℓ h).elim⟩
  choose label hlabel using hlabel
  let bins := Finset.range k ×ˢ Finset.range k
  have hmaps (ℓ : ℕ) (hℓ : ℓ ∈ G) : label ℓ ∈ bins :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hlabel ℓ hℓ).1,
      Finset.mem_range.mpr (hlabel ℓ hℓ).2.1⟩
  have hbins : bins.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hkpos, Finset.mem_range.mpr hkpos⟩⟩
  let b := (c / 8) * η ^ 2 * rowPrimeScale Z x / Real.log Z
  have hP : 0 < rowPrimeScale Z x := Real.rpow_pos_of_pos hZpos _
  have hb : 0 < b := by dsimp [b]; positivity
  have hweight : bins.card • b ≤ ∑ _ℓ ∈ G, (1 : ℝ) := by
    simp only [bins, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul,
      Finset.sum_const, mul_one]
    calc
      _ = ((k : ℝ) * η) ^ 2 * (c * rowPrimeScale Z x / (8 * Real.log Z)) := by dsimp [b]; ring
      _ ≤ 4 * (c * rowPrimeScale Z x / (8 * Real.log Z)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
          pow_le_pow_left₀ (zero_le_one.trans hkη) hkη' 2
      _ = c * rowPrimeScale Z x / Real.log Z / 2 := by ring
      _ ≤ _ := hcard
  obtain ⟨p, hp, hfiber⟩ :=
    Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps hbins hweight
  let A := G.filter fun ℓ => label ℓ = p
  have hAcard : b ≤ (A.card : ℝ) := by simpa [A] using hfiber
  have hApos : 0 < A.card := by exact_mod_cast hb.trans_le hAcard
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp hApos
  have hp₁ : p.1 < k := Finset.mem_range.mp (Finset.mem_product.mp hp).1
  have hrow (l : ℕ) (hl : l ∈ A) := hlabel l (Finset.mem_filter.mp hl).1
  have hrow' (l : ℕ) (hl : l ∈ A) :
      3 / 4 - x - 2 * η ≤ (p.2 : ℝ) * η ∧ (p.2 : ℝ) * η ≤ 1 / 2 - 10 * η ∧
        Z ^ ((p.2 : ℝ) * η - η) ≤ (rowInputCount D l (U p.1 / 4) : ℝ) ∧
        B l p.1 ≤ Z ^ ((p.2 : ℝ) * η + η) := by
    have hh := hrow l hl
    rw [(Finset.mem_filter.mp hl).2] at hh
    exact hh.2.2
  have hcut : S * (4 : ℝ) ^ (-⌈1 / η⌉ : ℤ) ≤ U p.1 := by
    have hh := hU hp₁.le
    dsimp only [U, k] at hh
    rwa [quarterScale_eq, Int.natCast_ceil_eq_ceil (by positivity)] at hh
  exact ⟨U p.1, (p.2 : ℝ) * η, A, (Finset.filter_subset _ _).trans hG, hAcard,
    hcut, (hU (Nat.zero_le _)).trans_eq hU0, (hrow' ℓ hℓ).1, (hrow' ℓ hℓ).2.1,
    fun l hl => (hrow' l hl).2.2⟩

/-- Under scarcity, many rows have comparable counts at two successive cutoffs and
can be grouped at one height (`prop:alternative`). -/
@[blueprint "lem_rows_plateau"]
theorem exists_plateau (D : LocalData) (hD : D.Restricted) (K : ℝ) (hK : 1 ≤ K)
    (R : RowPrimeClass D) (hR : R.MatchesHecke) (hsupply : HasDyadicPrimeSupply R.RowPrime)
    (ρ C₃ : ℝ) (hρ : 3 / 4 < ρ) (hρ' : ρ < 5 / 6) (hC₃ : 0 < C₃)
    (hu : UniformAt D K R (ρ - 1 / 2)) (H : ℝ → ℕ)
    (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) :
    ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
      let η := C₃ / Real.log (Real.log Z)
      (H Z : ℝ) < Z ^ (ρ - 20 * η) →
        ∃ U h A, Plateau D K R (ρ - 1 / 2) Z η c U h A := by
  classical
  let x := ρ - 1 / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hgap : 0 < ρ - (1 - x) := by dsimp [x]; linarith
  let ε := min 1 ((ρ - (1 - x)) / 20)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨cP, hcP, CP, hCP, V₀, _, hprime⟩ := hsupply
  let c₁ := cP / x
  let c₂ := CP / x
  have hc₁ : 0 < c₁ := div_pos hcP hx
  have hc₂ : 0 < c₂ := div_pos hCP hx
  let C₂ := 1 + Real.log 4 / C₃
  have hC₂ : 0 < C₂ := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (Real.log_nonneg (by norm_num)) hC₃.le)
  obtain ⟨cU, hcU, ZU, _, huni⟩ := hu (c₁ / 4) C₂ (by positivity) hC₂
  obtain ⟨C, hC, ZB, _, hupper⟩ := row_input_sum_le D hD K hK R hR x hx
  let Csum := C * (K + 1)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hCsum : 0 < Csum := by dsimp [Csum]; positivity
  let M := C₂ + 5
  have hM : 0 < M := by dsimp [M]; positivity
  let L₀ := max (4 * Csum / c₁) (c₂ / cU)
  have hev : ∀ᶠ Z : ℝ in atTop,
      (H Z : ℝ) < Z ^ (ρ - 20 * (C₃ / Real.log (Real.log Z))) →
        ∃ U h A, Plateau D K R x Z (C₃ / Real.log (Real.log Z)) (c₁ / 8) U h A := by
    filter_upwards [eventually_plateau_eta (L₀ := L₀) hC₃ hε hM, eventually_ge_atTop K,
      eventually_ge_atTop ZU, eventually_ge_atTop ZB,
      (tendsto_rpow_atTop hx).eventually_ge_atTop V₀] with Z h_eta hZK hZU hZB hZV
    intro hscar
    let η := C₃ / Real.log (Real.log Z)
    let L := Real.log Z
    let P := rowPrimeScale Z x
    let S := rowInputScale K Z x
    let T := dyadicPrimes R.RowPrime P
    change (H Z : ℝ) < Z ^ (ρ - 20 * η) at hscar
    obtain ⟨hZ, hL₀, hη, hηε, hLL, hL, hfast⟩ := h_eta
    have hZpos : 0 < Z := zero_lt_one.trans hZ
    have hLpos : 0 < L := zero_lt_one.trans hL
    have hP : 0 < P := Real.rpow_pos_of_pos hZpos _
    have hS : 0 ≤ S := div_nonneg hZpos.le (by positivity)
    have hη₁ : η ≤ 1 := hηε.trans (min_le_left _ _)
    have hlogP : Real.log P = x * L := Real.log_rpow hZpos _
    obtain ⟨hTL, hTU⟩ := hprime P hZV
    have hconvert (a : ℝ) : a / x * P / L = a * P / (x * L) := by field_simp
    rw [hlogP, ← hconvert] at hTL hTU
    change c₁ * P / L ≤ (T.card : ℝ) at hTL
    change (T.card : ℝ) ≤ c₂ * P / L at hTU
    have hTU' : (T.card : ℝ) ≤ c₂ * P := hTU.trans (div_le_self (by positivity) hL.le)
    have hSupper : S ≤ Z ^ (ρ - 20 * η) := by
      have hs : S = Z ^ (1 - x) / (4 * K) := by
        dsimp [S, P, rowInputScale, rowPrimeScale]
        rw [Real.rpow_sub hZpos 1 x, Real.rpow_one]
        ring
      have hgap' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mp
        (hηε.trans (min_le_right _ _))
      rw [hs]
      exact (div_le_self (Real.rpow_nonneg hZpos.le _) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith))
    have hDdom : (D.oddCount (Z / K) : ℝ) ≤ K * H Z := by
      have h := hdom (Z / K) ((le_div_iff₀ hKpos).2 (by simpa using hZK))
      rwa [mul_div_cancel₀ Z hKpos.ne'] at h
    have hsum : (∑ ℓ ∈ T, (rowInputCount D ℓ S : ℝ)) ≤ Csum * Z ^ (ρ - 20 * η) := by
      calc
        _ ≤ C * ((D.oddCount (Z / K) : ℝ) + S) := by simpa only [Nat.cast_sum] using hupper Z hZB
        _ ≤ C * (K * Z ^ (ρ - 20 * η) + Z ^ (ρ - 20 * η)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hDdom.trans
            (mul_le_mul_of_nonneg_left hscar.le hKpos.le)) hSupper) hC.le
        _ = _ := by dsimp [Csum]; ring
    -- The heavy rows would already use up the upper bound at the initial cutoff.
    let top := Z ^ (1 / 2 - 10 * η)
    let T₁ := T.filter fun ℓ => (rowInputCount D ℓ S : ℝ) ≤ top
    let Heavy := T.filter fun ℓ => ¬(rowInputCount D ℓ S : ℝ) ≤ top
    have hHeavy : (Heavy.card : ℝ) < (c₁ / 4) * P / L := by
      have hweight : (Heavy.card : ℝ) * top ≤ ∑ ℓ ∈ T, (rowInputCount D ℓ S : ℝ) := by
        calc
          _ = ∑ _ℓ ∈ Heavy, top := by simp
          _ ≤ ∑ ℓ ∈ Heavy, (rowInputCount D ℓ S : ℝ) := Finset.sum_le_sum fun ℓ hℓ =>
            (le_of_not_ge (Finset.mem_filter.mp hℓ).2)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Nat.cast_nonneg _
      have hratio : Z ^ (ρ - 20 * η) / top = P * Z ^ (-(10 * η)) := by
        dsimp [top, P, rowPrimeScale, x]
        rw [← Real.rpow_sub hZpos, ← Real.rpow_add hZpos]
        congr 1
        ring
      have hcard : (Heavy.card : ℝ) ≤ Csum * (P * Z ^ (-(10 * η))) := by
        have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hZpos _)).2 (hweight.trans hsum)
        rwa [mul_div_assoc, hratio] at hh
      have hdec : Z ^ (-(10 * η)) ≤ L ^ (-(2 : ℝ)) :=
        (Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)).trans
          (hfast.trans (Real.rpow_le_rpow_of_exponent_le hL.le (by dsimp [M]; linarith)))
      have hbig := (div_lt_iff₀ hc₁).1 ((le_max_left _ _).trans_lt hL₀)
      have hcoeff : Csum / L < c₁ / 4 := (div_lt_iff₀ hLpos).2 (by linarith only [hbig])
      calc
        _ ≤ Csum * (P * L ^ (-(2 : ℝ))) := hcard.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec hP.le) hCsum.le)
        _ = (Csum / L) * P / L := by
          rw [Real.rpow_neg hLpos.le, Real.rpow_two, ← inv_pow]
          ring
        _ < _ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hcoeff hP) hLpos
    -- The rows too thin at the last cutoff cannot form a fixed positive proportion.
    let k := ⌈1 / η⌉₊
    let δ := quarterScale 1 k
    let bottom := Z ^ (3 / 4 - x - η)
    let G := T₁.filter fun ℓ => bottom ≤ (rowInputCount D ℓ (quarterScale S k) : ℝ)
    let Thin := T₁.filter fun ℓ => ¬bottom ≤ (rowInputCount D ℓ (quarterScale S k) : ℝ)
    have hThinT : Thin ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hThin : (Thin.card : ℝ) < (c₁ / 4) * P / L := by
      by_contra! hmany
      have hδ₀ : L ^ (-C₂) ≤ δ := quarterScale_ceil_ge hC₃ hL hLL
      have hδpos : 0 < δ := (Real.rpow_pos_of_pos hLpos _).trans_le hδ₀
      have hδ₁ : δ ≤ 1 := by
        simpa [δ, quarterScale] using pow_le_one₀ (n := k)
          (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hδS : δ * S = quarterScale S k := by dsimp [δ, quarterScale]; ring
      have hlower := huni Z hZU δ hδ₀ hδ₁ Thin hThinT hmany
      rw [hδS, Nat.cast_sum] at hlower
      have hthin_card : (Thin.card : ℝ) ≤ c₂ * P :=
        (Nat.cast_le.mpr (Finset.card_le_card hThinT)).trans hTU'
      have hb : 0 < bottom := Real.rpow_pos_of_pos hZpos _
      have hupp : (∑ ℓ ∈ Thin, (rowInputCount D ℓ (quarterScale S k) : ℝ)) ≤
          c₂ * (Z ^ (3 / 4 : ℝ) * Z ^ (-η)) := by
        calc
          _ ≤ ∑ _ℓ ∈ Thin, bottom := Finset.sum_le_sum fun ℓ hℓ =>
            le_of_not_ge (Finset.mem_filter.mp hℓ).2
          _ = (Thin.card : ℝ) * bottom := by simp
          _ ≤ (c₂ * P) * bottom := mul_le_mul_of_nonneg_right hthin_card hb.le
          _ = _ := by
            rw [mul_assoc]
            dsimp [bottom, P, rowPrimeScale]
            rw [← Real.rpow_add hZpos, ← Real.rpow_add hZpos]
            congr 2
            ring
      have hfast' : L ^ (-M) = (L ^ (-C₂) / L ^ 4) / L := by
        dsimp [M]
        rw [show -(C₂ + 5) = -C₂ - 4 - 1 by ring, Real.rpow_sub_one hLpos.ne',
          Real.rpow_sub hLpos, show (L ^ (4 : ℝ)) = L ^ (4 : ℕ) by norm_cast]
      have hcoeff : c₂ / L < cU := by
        have hh := (div_lt_iff₀ hcU).1 ((le_max_right _ _).trans_lt hL₀)
        exact (div_lt_iff₀ hLpos).2 (by linarith only [hh])
      have hδpow : L ^ (-C₂) ≤ δ ^ (3 / 4 : ℝ) := by
        calc
          _ ≤ δ := hδ₀
          _ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδpos hδ₁ (by norm_num)
      have hlt : c₂ * (Z ^ (3 / 4 : ℝ) * Z ^ (-η)) < cU * (δ * Z) ^ (3 / 4 : ℝ) / L ^ 4 := by
        calc
          _ ≤ c₂ * (Z ^ (3 / 4 : ℝ) * L ^ (-M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfast (by positivity)) hc₂.le
          _ = (c₂ / L) * (Z ^ (3 / 4 : ℝ) * L ^ (-C₂) / L ^ 4) := by rw [hfast']; ring
          _ < cU * (Z ^ (3 / 4 : ℝ) * L ^ (-C₂) / L ^ 4) :=
            mul_lt_mul_of_pos_right hcoeff (by positivity)
          _ ≤ cU * (Z ^ (3 / 4 : ℝ) * δ ^ (3 / 4 : ℝ) / L ^ 4) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδpow (by positivity)) (by positivity)) hcU.le
          _ = _ := by rw [Real.mul_rpow hδpos.le hZpos.le]; ring
      exact (not_lt_of_ge (hlower.trans hupp)) hlt
    have hpart₁ : (T₁.card : ℝ) + Heavy.card = T.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T)
        (fun ℓ => (rowInputCount D ℓ S : ℝ) ≤ top)
    have hpart₂ : (G.card : ℝ) + Thin.card = T₁.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T₁)
        (fun ℓ => bottom ≤ (rowInputCount D ℓ (quarterScale S k) : ℝ))
    have hcard : c₁ * P / L / 2 ≤ (G.card : ℝ) := by
      have hquarter : c₁ / 4 * P / L = (c₁ * P / L) / 4 := by ring
      rw [hquarter] at hHeavy hThin
      linarith only [hpart₁, hpart₂, hTL, hHeavy, hThin]
    refine plateau_of_good_rows D K R hZ hη hη₁ hc₁ hS G
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hcard ?_
    intro ℓ hℓ
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2, (Finset.mem_filter.mp hℓ).2⟩
  obtain ⟨W, hW⟩ := eventually_atTop.mp hev
  refine ⟨c₁ / 8, by positivity, max 2 W,
    (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  exact fun Z hZ => hW Z ((le_max_right _ _).trans hZ)

end PartitionParityEtaPowers.Rows
