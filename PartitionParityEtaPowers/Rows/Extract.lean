/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.BigOperators
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Selecting an output above the starting scale -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open Filter

/-- A fixed power gap absorbs the small-scale bound, while the loss of one `η`
absorbs the harmonic factor. Used in `prop:alternative`. -/
private theorem eventually_extract_bounds {C c d : ℝ} (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ Z : ℝ in atTop, 1 < Z ∧ 6 * (C / Real.log (Real.log Z)) ≤ d ∧
      3 ≤ c / 2 * Z ^ d ∧ 1 + 2 * Real.log Z ≤ c / 2 * Z ^ (C / Real.log (Real.log Z)) := by
  have hsquare := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < C / 2 by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (6 / c))),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (max 1 (6 * C / d))),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (6 / c)),
    Real.tendsto_log_atTop.eventually hsquare] with Z hZ hL hLL hP hsq
  change max 1 (6 * C / d) ≤ Real.log (Real.log Z) at hLL
  have hZpos : 0 < Z := by linarith
  have hLone : 1 ≤ Real.log Z := (le_max_left _ _).trans hL
  have hLpos : 0 < Real.log Z := zero_lt_one.trans_le hLone
  have hLLpos : 0 < Real.log (Real.log Z) := zero_lt_one.trans_le ((le_max_left _ _).trans hLL)
  have hsq' : Real.log (Real.log Z) ^ 2 ≤ C / 2 * Real.log Z := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (Real.log Z))),
      abs_of_nonneg hLpos.le] using hsq
  have hPow : Real.log Z ^ 2 ≤ Z ^ (C / Real.log (Real.log Z)) := by
    apply (Real.le_rpow_iff_log_le (by positivity) hZpos).2
    rw [Real.log_pow, div_mul_eq_mul_div]
    apply (le_div_iff₀ hLLpos).2
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hsq']
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have hb := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hLL)
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hLLpos).2 (by nlinarith only [hb])
  · have hb := (div_le_iff₀ hc).mp hP
    linarith only [hb]
  · have hb := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hL)
    calc
      1 + 2 * Real.log Z ≤ 3 * Real.log Z := by linarith
      _ ≤ c / 2 * Real.log Z ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hb hLpos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)

/-- Split the two pointwise bounds at `√X / √A` and sum the inverse-square tail.
Used in `prop:alternative`. -/
private theorem sum_le_sqrt_mul_sqrt {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {f : ℕ → ℝ} {X A : ℝ} (hX : 0 < X) (hA : 0 < A)
    (hfirst : ∀ e ∈ S, f e ≤ A) (hsecond : ∀ e ∈ S, f e ≤ X / (e : ℝ) ^ 2) :
    (∑ e ∈ S, f e) ≤ 3 * Real.sqrt X * Real.sqrt A := by
  let D := Real.sqrt X / Real.sqrt A
  let k := ⌊D⌋₊
  have hD : 0 < D := by dsimp [D]; positivity
  have hDA : D * A = Real.sqrt X * Real.sqrt A := by
    calc
      D * A = Real.sqrt X * (A / Real.sqrt A) := by dsimp [D]; ring
      _ = _ := by rw [Real.div_sqrt]
  have hXD : X / D = Real.sqrt X * Real.sqrt A := by
    calc
      X / D = (X / Real.sqrt X) * Real.sqrt A := by
        dsimp [D]
        rw [div_div_eq_mul_div, mul_div_right_comm]
      _ = _ := by rw [Real.div_sqrt]
  have hlo : (∑ e ∈ S with e ≤ k, f e) ≤ Real.sqrt X * Real.sqrt A := calc
    _ ≤ ∑ e ∈ S with e ≤ k, A := Finset.sum_le_sum fun e he => hfirst e (Finset.mem_filter.mp he).1
    _ ≤ ∑ _e ∈ Finset.Icc 1 k, A := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hA.le)
      intro e he
      obtain ⟨heS, hek⟩ := Finset.mem_filter.mp he
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS heS)).1, hek⟩
    _ = (k : ℝ) * A := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ D * A := mul_le_mul_of_nonneg_right (Nat.floor_le hD.le) hA.le
    _ = _ := hDA
  have hhi : (∑ e ∈ S with ¬ e ≤ k, f e) ≤ 2 * (Real.sqrt X * Real.sqrt A) := calc
    _ ≤ ∑ e ∈ S with ¬ e ≤ k, X * ((e : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro e he
      simpa only [div_eq_mul_inv] using hsecond e (Finset.mem_filter.mp he).1
    _ ≤ ∑ e ∈ Finset.Ioo k (N + 1), X * ((e : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨heS, hek⟩ := Finset.mem_filter.mp he
        exact Finset.mem_Ioo.mpr
          ⟨lt_of_not_ge hek, Nat.lt_succ_of_le (Finset.mem_Icc.mp (hS heS)).2⟩
      · intro e _ _
        positivity
    _ = X * ∑ e ∈ Finset.Ioo k (N + 1), ((e : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ X * (2 / ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le k (N + 1)) hX.le
    _ ≤ X * (2 / D) := by
      have hk : D ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one D).le
      gcongr
    _ = _ := by rw [show X * (2 / D) = 2 * (X / D) by ring, hXD]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun e => e ≤ k) f]
  linarith only [hlo, hhi]

/-- A lower bound for the divisor-weighted sum forces a sufficiently abundant
output at or above the starting scale (`prop:alternative`). -/
@[blueprint "lem_rows_extract"]
theorem extract_output (H : ℝ → ℕ) (hm : Monotone H) (hlin : ∀ Y ≥ (1 : ℝ), (H Y : ℝ) ≤ Y)
    (ρ C₃ c : ℝ) (hρ : 3 / 4 < ρ) (hρ' : ρ < 5 / 6) (hC₃ : 0 < C₃) (hc : 0 < c) :
    ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, (H Z : ℝ) < Z ^ ρ →
      let η := C₃ / Real.log (Real.log Z)
      let x := ρ - 1 / 2
      ∀ h : ℝ, 3 / 4 - x - 2 * η ≤ h →
        let b := 2 * h - 1 + x + 6 * η
        let X := Z ^ (1 + 2 * b)
        0 ≤ b → b ≤ x → c * Real.sqrt X * Z ^ (h - 4 * η) ≤
          ∑ e ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (H (X / (e : ℝ) ^ 2) : ℝ) →
        ∃ t ∈ Set.Icc (1 : ℝ) (2 * ρ), 0 < H (Z ^ t) ∧
          3 * t / 4 + (1 - ρ) / 2 - 8 * η ≤ Real.log (H (Z ^ t) : ℝ) / Real.log Z := by
  classical
  let d : ℝ := (5 / 4 - 3 * ρ / 2) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp (eventually_extract_bounds hC₃ hc hd)
  refine ⟨max 2 Z₁, one_lt_two.trans_le (le_max_left _ _), ?_⟩
  intro Z hZ hHZ η x h hh b X hb hbx hsum
  obtain ⟨hZone, hη, hgap, hlogloss⟩ := hZ₁ Z ((le_max_right _ _).trans hZ)
  have hZpos : 0 < Z := zero_lt_one.trans hZone
  have hlogZ : 0 < Real.log Z := Real.log_pos hZone
  have hvρ : 1 + 2 * b ≤ 2 * ρ := by dsimp [x] at hbx; linarith only [hbx]
  have hZX : Z ≤ X := calc
    Z = Z ^ (1 : ℝ) := (Real.rpow_one Z).symm
    _ ≤ X := Real.rpow_le_rpow_of_exponent_le hZone.le (by linarith only [hb])
  have hXone : 1 ≤ X := hZone.le.trans hZX
  have hXpos : 0 < X := hZpos.trans_le hZX
  let I := Finset.Icc 1 ⌊Real.sqrt X⌋₊
  let Y (e : ℕ) := X / (e : ℝ) ^ 2
  let f (e : ℕ) := (H (Y e) : ℝ)
  let L := I.filter (fun e => Y e < Z)
  let U := I.filter (fun e => ¬ Y e < Z)
  have hepos (e : ℕ) (he : e ∈ I) : 0 < (e : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp he).1
  have hYone (e : ℕ) (he : e ∈ I) : 1 ≤ Y e := by
    have heX : (e : ℝ) ≤ Real.sqrt X :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp he).2).trans (Nat.floor_le (Real.sqrt_nonneg X))
    apply (le_div_iff₀ (sq_pos_of_pos (hepos e he))).2
    rw [one_mul, ← Real.sq_sqrt hXpos.le]
    gcongr
  have hsplit : (∑ e ∈ L, f e) + (∑ e ∈ U, f e) = ∑ e ∈ I, f e :=
    Finset.sum_filter_add_sum_filter_not I (fun e => Y e < Z) f
  -- Below `Z`, both the scarcity and linear bounds apply.
  have hsmall : (∑ e ∈ L, f e) ≤ c / 2 * Real.sqrt X * Z ^ (h - 4 * η) := by
    have hmajor : (∑ e ∈ L, f e) ≤ 3 * Real.sqrt X * Real.sqrt (Z ^ ρ) :=
      sum_le_sqrt_mul_sqrt (fun _ he => (Finset.mem_filter.mp he).1) hXpos
        (Real.rpow_pos_of_pos hZpos ρ)
        (fun e he => (Nat.cast_le.mpr (hm (Finset.mem_filter.mp he).2.le)).trans hHZ.le)
        (fun e he => hlin (Y e) (hYone e (Finset.mem_filter.mp he).1))
    have hexp : ρ / 2 + d ≤ h - 4 * η := by
      dsimp [x] at hh
      change 6 * η ≤ d at hη
      dsimp [d] at hη ⊢
      linarith only [hη, hh]
    calc
      _ ≤ 3 * Real.sqrt X * Real.sqrt (Z ^ ρ) := hmajor
      _ = 3 * Real.sqrt X * Z ^ (ρ / 2) := by
        rw [Real.sqrt_eq_rpow (Z ^ ρ), ← Real.rpow_mul hZpos.le]
        congr 1
        ring
      _ ≤ (c / 2 * Z ^ d) * Real.sqrt X * Z ^ (ρ / 2) := by gcongr
      _ = c / 2 * Real.sqrt X * Z ^ (ρ / 2 + d) := by rw [Real.rpow_add hZpos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hZone.le hexp) (by positivity)
  have hlarge : c / 2 * Real.sqrt X * Z ^ (h - 4 * η) ≤ ∑ e ∈ U, f e := by
    change c * Real.sqrt X * Z ^ (h - 4 * η) ≤ ∑ e ∈ I, f e at hsum
    linarith only [hsum, hsplit, hsmall]
  have hUpos : 0 < ∑ e ∈ U, f e := lt_of_lt_of_le (by positivity) hlarge
  have hUne : U.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hUpos
    exact (lt_irrefl 0) hUpos
  -- Above `Z`, a maximal normalized count controls the sum by harmonic weights.
  let G (e : ℕ) := f e / Real.sqrt (Y e)
  obtain ⟨e, heU, hmax⟩ := Finset.exists_max_image U G hUne
  have hGnonneg : 0 ≤ G e := by dsimp [G, f]; positivity
  have hnorm (i : ℕ) (hi : i ∈ I) : G i * Real.sqrt (Y i) = f i :=
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 (zero_lt_one.trans_le (hYone i hi))))
  have hlogX : Real.log X ≤ 2 * Real.log Z := by
    change Real.log (Z ^ (1 + 2 * b)) ≤ _
    rw [Real.log_rpow hZpos]
    exact mul_le_mul_of_nonneg_right (hvρ.trans (by linarith)) hlogZ.le
  have hharm : (∑ i ∈ I, (i : ℝ)⁻¹) ≤ 1 + 2 * Real.log Z := calc
    _ = (harmonic ⌊Real.sqrt X⌋₊ : ℝ) := by
      simp only [I, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log (Real.sqrt X) :=
      harmonic_floor_le_one_add_log _ (Real.one_le_sqrt.mpr hXone)
    _ ≤ _ := by rw [Real.log_sqrt hXpos.le]; linarith only [hlogX, hlogZ]
  have hupper : (∑ i ∈ U, f i) ≤ (Real.sqrt X * G e) * (1 + 2 * Real.log Z) := calc
    _ ≤ ∑ i ∈ U, (Real.sqrt X * G e) * (i : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
      calc
        f i = G i * Real.sqrt (Y i) := (hnorm i hiI).symm
        _ ≤ G e * Real.sqrt (Y i) := mul_le_mul_of_nonneg_right (hmax i hi) (Real.sqrt_nonneg _)
        _ = _ := by
          dsimp only [Y]
          rw [Real.sqrt_div hXpos.le, Real.sqrt_sq (Nat.cast_nonneg i), div_eq_mul_inv]
          ring
    _ ≤ ∑ i ∈ I, (Real.sqrt X * G e) * (i : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi => (Finset.mem_filter.mp hi).1)
        (fun _ _ _ => by positivity)
    _ = (Real.sqrt X * G e) * ∑ i ∈ I, (i : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hharm (by positivity)
  have hGe : Z ^ (h - 5 * η) ≤ G e := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt X * (c / 2 * Z ^ η) by positivity)
    calc
      _ = c / 2 * Real.sqrt X * Z ^ (h - 4 * η) := by
        rw [show h - 4 * η = η + (h - 5 * η) by ring, Real.rpow_add hZpos]; ring
      _ ≤ (Real.sqrt X * G e) * (1 + 2 * Real.log Z) := hlarge.trans hupper
      _ ≤ (Real.sqrt X * G e) * (c / 2 * Z ^ η) :=
        mul_le_mul_of_nonneg_left hlogloss (by positivity)
      _ = _ := by ring
  have hGe_pos : 0 < G e := (Real.rpow_pos_of_pos hZpos _).trans_le hGe
  obtain ⟨heI, heZ⟩ := Finset.mem_filter.mp heU
  have hYpos : 0 < Y e := zero_lt_one.trans_le (hYone e heI)
  have hfpos : 0 < f e := hnorm e heI ▸ mul_pos hGe_pos (Real.sqrt_pos.2 hYpos)
  let t := Real.log (Y e) / Real.log Z
  have hZt : Z ^ t = Y e :=
    (Real.mul_log_eq_log_iff hZpos hYpos).mp (div_mul_cancel₀ _ hlogZ.ne')
  have ht₁ : 1 ≤ t := by
    apply (le_div_iff₀ hlogZ).2
    simpa only [one_mul] using Real.log_le_log hZpos (le_of_not_gt heZ)
  have ht₂ : t ≤ 1 + 2 * b := by
    apply (div_le_iff₀ hlogZ).2
    apply (Real.le_rpow_iff_log_le hYpos hZpos).1
    have he₁ : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp heI).1
    change X / (e : ℝ) ^ 2 ≤ X
    apply div_le_self hXpos.le
    nlinarith only [he₁, sq_nonneg ((e : ℝ) - 1)]
  have hheight : t / 2 + h - 5 * η ≤ Real.log (f e) / Real.log Z := by
    have hGlog := (Real.rpow_le_iff_le_log hZpos hGe_pos).1 hGe
    change (h - 5 * η) * Real.log Z ≤ Real.log (f e / Real.sqrt (Y e)) at hGlog
    rw [Real.log_div hfpos.ne' (Real.sqrt_pos.2 hYpos).ne', Real.log_sqrt hYpos.le,
      ← hZt, Real.log_rpow hZpos] at hGlog
    apply (le_div_iff₀ hlogZ).2
    calc
      _ = (h - 5 * η) * Real.log Z + (t * Real.log Z) / 2 := by ring
      _ ≤ _ := by linarith only [hGlog]
  refine ⟨t, ⟨ht₁, ht₂.trans hvρ⟩, ?_, ?_⟩
  · rw [hZt]
    change 0 < (H (Y e) : ℝ) at hfpos
    exact_mod_cast hfpos
  · rw [hZt]
    refine le_trans ?_ hheight
    dsimp [b, x] at ht₂
    linarith only [ht₂]

end PartitionParityEtaPowers.Rows
