/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-! # Skipping early outputs raises the first grid height -/

public section

open Filter Real
open scoped Topology

namespace PartitionParityEtaPowers.Exponents

private theorem log_natCast_monotone : Monotone (fun n : ℕ ↦ log (n : ℝ)) := by
  intro a b hab
  change log (a : ℝ) ≤ log (b : ℝ)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero, log_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact log_nonneg (by exact_mod_cast hb)
  · exact log_le_log (Nat.cast_pos'.mpr ha) (Nat.cast_le.mpr hab)

private theorem minimumRate_eq_smallerExponent (t : ℝ) :
    minimumRate t = exponentAt smallerCount (exp (exp t)) := by
  have hmono : Monotone (fun n : ℕ ↦ log (n : ℝ) / exp t) := fun _ _ h ↦
    div_le_div_of_nonneg_right (log_natCast_monotone h) (exp_pos t).le
  simp only [minimumRate, parityRate, exponentAt, smallerCount, log_exp]
  exact hmono.map_min.symm

private theorem smallerExponent_eventually_bounded :
    IsBoundedUnder (· ≤ ·) atTop (exponentAt smallerCount) := by
  apply isBoundedUnder_of_eventually_le (a := 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  have hXnonneg : 0 ≤ X := by linarith only [hX]
  have hcard : partCount 0 X ≤ ⌊X⌋₊ + 1 := by
    have hsub : {n : ℕ | (n : ℝ) ≤ X ∧ (partitionNumber n : ZMod 2) = 0} ⊆ Set.Iic ⌊X⌋₊ :=
      fun _ hn ↦ Nat.le_floor hn.1
    simpa only [partCount, countUpTo, Set.ncard_Iic_nat] using
      Set.ncard_le_ncard hsub (Set.finite_Iic _)
  have hreal : (partCount 0 X : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have hsmall : (smallerCount X : ℝ) ≤ X + 1 :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans
      (hreal.trans (add_le_add_left (Nat.floor_le hXnonneg) 1))
  by_cases hzero : smallerCount X = 0
  · simp [exponentAt, hzero]
  · have hpos : 0 < (smallerCount X : ℝ) := Nat.cast_pos'.mpr (Nat.pos_of_ne_zero hzero)
    have hsquare : (smallerCount X : ℝ) ≤ X ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hX hXnonneg
      nlinarith only [hsmall, h, hX]
    have hlog := log_le_log hpos hsquare
    rw [log_pow] at hlog
    exact (div_le_iff₀ (log_pos (by linarith only [hX]))).2 hlog

private theorem input_lt_rpow {j : ZMod 2} {t a : ℝ} (h : parityRate j t < a) :
    (partCount j (exp (exp t)) : ℝ) < exp (exp t) ^ a := by
  apply lt_rpow_of_log_lt (exp_pos _)
  rw [log_exp]
  exact (div_lt_iff₀ (exp_pos t)).mp (by simpa [parityRate, exponentAt] using h)

private theorem rate_at_shift (j : ZMod 2) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    parityRate j (t + log s) = exponentAt (partCount j) (exp (exp t) ^ s) := by
  unfold parityRate
  rw [exp_add, exp_log hs, exp_mul]

private theorem rate_of_grid_bound {j : ZMod 2} {t s A : ℝ} (hs : 0 < s)
    (h : exp (exp t) ^ A ≤ (partCount j (exp (exp t) ^ s) : ℝ)) :
    A / s ≤ parityRate j (t + log s) := by
  have hZ : 0 < exp (exp t) := exp_pos _
  have hlog := (rpow_le_iff_le_log hZ ((rpow_pos_of_pos hZ A).trans_le h)).mp h
  rw [rate_at_shift j t hs, exponentAt, log_rpow hZ, log_exp]
  apply (le_div_iff₀ (mul_pos hs (exp_pos t))).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
  simpa only [log_exp] using hlog

/-- Prepending equal steps changes only the first original height, to the height at `q`.
Used in `eq:mean-curve`. -/
private theorem prepend_equal_steps {ρ q d : ℝ} {m n : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hq : 3 - 2 * ρ + (n : ℝ) * d = q) (v : Fin (m + 1) → ℝ) (hv : StrictMono v)
    (hqv : q < v 0) :
    ∃ w : Fin (n + m + 1) → ℝ, StrictMono w ∧ 3 - 2 * ρ ≤ w 0 ∧
      w (Fin.last (n + m)) = v (Fin.last m) ∧
      ∀ i, (w i ≤ q ∧ gridOddHeight ρ w i = gridHeight ρ (w i - d)) ∨
        ∃ k, w i = v k ∧ gridOddHeight ρ w i =
          if k = 0 then gridHeight ρ q else gridOddHeight ρ v k := by
  let a := 3 - 2 * ρ
  let w (i : Fin (n + m + 1)) : ℝ :=
    if i.val < n then a + ((i.val : ℝ) + 1) * d else v ⟨i.val - n, by omega⟩
  have hleft {i : Fin (n + m + 1)} (hi : i.val < n) :
      w i = a + ((i.val : ℝ) + 1) * d := ite_eq_left hi
  have hright {i : Fin (n + m + 1)} (hi : n ≤ i.val) :
      w i = v ⟨i.val - n, by omega⟩ := ite_eq_right (not_lt_of_ge hi)
  have hle {i : Fin (n + m + 1)} (hi : i.val < n) : w i ≤ q := by
    have hcast : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n by omega)
    rw [hleft hi, ← hq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hcast hd.le) a
  have hmono : StrictMono w := by
    intro i k hik
    have hik' : i.val < k.val := hik
    by_cases hk : k.val < n
    · rw [hleft (hik'.trans hk), hleft hk]
      have hcast : (i.val : ℝ) < k.val := Nat.cast_lt.mpr hik'
      linarith only [mul_lt_mul_of_pos_right (add_lt_add_right hcast 1) hd]
    · rw [hright (show n ≤ k.val by omega)]
      by_cases hi : i.val < n
      · exact (hle hi).trans_lt (hqv.trans_le (hv.monotone (Fin.zero_le _)))
      · rw [hright (show n ≤ i.val by omega)]
        exact hv (show i.val - n < k.val - n by omega)
  refine ⟨w, hmono, ?_, ?_, ?_⟩
  · rw [hleft (show (0 : Fin (n + m + 1)).val < n from hn)]
    simpa [a] using hd.le
  · rw [hright (show n ≤ (Fin.last (n + m)).val by simp)]
    congr 1
    apply Fin.ext
    simp
  · intro i
    by_cases hi : i.val < n
    · refine Or.inl ⟨hle hi, ?_⟩
      rw [hleft hi, gridOddHeight]
      by_cases hi₀ : i.val = 0
      · simp [hi₀, a, gridHeight]
        ring
      · rw [ite_eq_right hi₀, hleft (show i.val - 1 < n by omega)]
        have hpred : ((i.val - 1 : ℕ) : ℝ) + 1 = i.val := by
          exact_mod_cast (show i.val - 1 + 1 = i.val by omega)
        rw [hpred]
        congr 1
        ring
    · let k : Fin (m + 1) := ⟨i.val - n, by omega⟩
      have hi₀ : i.val ≠ 0 := by omega
      refine Or.inr ⟨k, hright (by omega), ?_⟩
      rw [gridOddHeight, ite_eq_right hi₀]
      by_cases hk : k = 0
      · have hik : i.val = n := by
          have hk' : i.val - n = 0 := congrArg Fin.val hk
          omega
        rw [ite_eq_left hk, hleft (show i.val - 1 < n by omega)]
        have hpred : ((i.val - 1 : ℕ) : ℝ) + 1 = n := by
          exact_mod_cast (show i.val - 1 + 1 = n by omega)
        rw [hpred, hq]
      · have hk' : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        have hpred : n ≤ i.val - 1 := by
          change i.val - n ≠ 0 at hk'
          omega
        rw [ite_eq_right hk, hright hpred, gridOddHeight, ite_eq_right hk']
        congr 2
        apply Fin.ext
        change i.val - 1 - n = i.val - n - 1
        omega

/-- Skipping early outputs raises the first grid height (`sec:mean`). -/
@[blueprint "lem_raised_first_height"]
theorem raisedFirstHeight
    (hEven : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, (partCount 0 Z : ℝ) < Z ^ (ρ - ε) →
        c * Z ^ (ρ + 1 / 2) / (Real.log Z) ^ 2 ≤ (partCount 0 (Z ^ (2 * ρ)) : ℝ))
    (hOdd : ∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 →
      ∀ {m : ℕ} (v : Fin (m + 1) → ℝ), StrictMono v → 3 - 2 * ρ ≤ v 0 →
        v (Fin.last m) = 2 * ρ → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
          ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, (partCount 1 Z : ℝ) < Z ^ (ρ - ε) →
            ∃ i : Fin (m + 1),
              Z ^ (v i / 2 + gridOddHeight ρ v i - ξ) ≤ (partCount 1 (Z ^ v i) : ℝ))
    (j : ZMod 2) (hj : ∀ᶠ t in atTop, minimumRate t = parityRate j t)
    (hL : upperExponent smallerCount ≤ 49 / 60) (ρ : ℝ) (hρ : 15 / 19 ≤ ρ) (hρ' : ρ ≤ 49 / 60)
    {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : StrictMono v) (hs : 15 / 2 * (1 - ρ) ≤ v 0)
    (hend : v (Fin.last m) = 2 * ρ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ t : ℝ in atTop, minimumRate t < ρ - ξ →
      (j = 0 → 1 / 2 + 1 / (4 * ρ) - ξ ≤ minimumRate (t + Real.log (2 * ρ))) ∧
      (j = 1 → ∃ i : Fin (m + 1),
        let h := if i = 0 then gridHeight ρ (15 / 2 * (1 - ρ)) else gridOddHeight ρ v i
        1 / 2 + h / v i - ξ ≤ minimumRate (t + Real.log (v i))) := by
  have hρ₀ : 3 / 4 < ρ := by linarith only [hρ]
  have hρ₁ : ρ < 1 := by linarith only [hρ']
  have hρ₅ : ρ < 5 / 6 := by linarith only [hρ']
  have hscale : 1 ≤ 2 * ρ := by linarith only [hρ₀]
  have hscale_pos : 0 < 2 * ρ := zero_lt_one.trans_le hscale
  have hZtop : Tendsto (fun t : ℝ ↦ exp (exp t)) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_exp_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp hj
  have hShift {t s : ℝ} (ht : T ≤ t) (hs : 1 ≤ s) :
      minimumRate (t + log s) = parityRate j (t + log s) :=
    hT _ (ht.trans (le_add_of_nonneg_right (log_nonneg hs)))
  by_cases he : j = 0
  · subst j
    obtain ⟨c, hc, Z₀, hZ₀, hgrid⟩ := hEven ρ hρ₀ hρ₁ ξ hξ
    have hloglog : Tendsto (fun Z : ℝ ↦ log (log Z) / log Z) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
    have hlimit : Tendsto (fun Z : ℝ ↦ (2 * log (log Z) - log c) / log Z) atTop (𝓝 0) := by
      simpa only [sub_div, mul_div_assoc, mul_zero, sub_zero] using
        (hloglog.const_mul 2).sub (tendsto_log_atTop.const_div_atTop (log c))
    filter_upwards [eventually_ge_atTop T, hZtop.eventually_ge_atTop Z₀,
      hZtop.eventually (hlimit.eventually_lt_const (mul_pos hscale_pos hξ))] with t ht hZ hloss
    intro hmin
    refine ⟨fun _ ↦ ?_, fun h ↦ (zero_ne_one h).elim⟩
    let Z := exp (exp t)
    have hZpos : 0 < Z := exp_pos _
    have hlogZ : 0 < log Z := log_pos (hZ₀.trans_le hZ)
    have hbound := hgrid Z hZ (input_lt_rpow ((hT t ht).symm ▸ hmin))
    have hpow := rpow_pos_of_pos hZpos (ρ + 1 / 2)
    have hlog := log_le_log (div_pos (mul_pos hc hpow) (pow_pos hlogZ _)) hbound
    rw [log_div (mul_ne_zero hc.ne' hpow.ne') (pow_ne_zero 2 hlogZ.ne'),
      log_mul hc.ne' hpow.ne', log_rpow hZpos, log_pow] at hlog
    have hloss' : 2 * log (log Z) - log c < (2 * ρ * ξ) * log Z :=
      (div_lt_iff₀ hlogZ).mp hloss
    rw [hShift ht hscale, rate_at_shift 0 t hscale_pos, exponentAt, log_rpow hZpos]
    apply (le_div_iff₀ (mul_pos hscale_pos hlogZ)).mpr
    calc
      _ = (ρ + 1 / 2 - 2 * ρ * ξ) * log Z := by
        have hρne : ρ ≠ 0 := by linarith only [hρ₀]
        field_simp
        ring
      _ ≤ _ := by linarith only [hloss', hlog]
  by_cases ho : j = 1
  · subst j
    let a := 3 - 2 * ρ
    let b := 15 / 2 * (1 - ρ)
    let L : ℝ := 49 / 60
    have ha : 1 < a := by dsimp [a]; linarith only [hρ']
    have hab : a < b := by dsimp [a, b]; linarith only [hρ']
    have hbEnd : b ≤ 2 * ρ := by dsimp [b]; linarith only [hρ]
    have hvge (i : Fin (m + 1)) : 1 ≤ v i :=
      ha.le.trans (hab.le.trans (hs.trans (hv.monotone (Fin.zero_le i))))
    obtain ⟨q, hq₀, hqb⟩ := exists_between (max_lt hab (show b - ξ < b by linarith only [hξ]))
    have haq := (le_max_left a (b - ξ)).trans_lt hq₀
    have hqnear := (le_max_right a (b - ξ)).trans_lt hq₀
    let D := (b - q) / 15
    have hD : 0 < D := div_pos (sub_pos.mpr hqb) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt ((q - a) / D)
    have hn' : 0 < (n : ℝ) := (div_pos (sub_pos.mpr haq) hD).trans hn
    let d := (q - a) / (n : ℝ)
    have hd : 0 < d := div_pos (sub_pos.mpr haq) hn'
    have hdD : d < D := (div_lt_iff₀ hn').mpr (by
      simpa only [mul_comm] using (div_lt_iff₀ hD).mp hn)
    have hmesh : 3 - 2 * ρ + (n : ℝ) * d = q := by
      change a + (n : ℝ) * ((q - a) / (n : ℝ)) = q
      rw [mul_div_cancel₀ _ hn'.ne']
      ring
    obtain ⟨w, hw, hfirst, hlast, hcases⟩ :=
      prepend_equal_steps (Nat.cast_pos'.mp hn') hd hmesh v hv (hqb.trans_le hs)
    have hwge (i : Fin (n + m + 1)) : 1 ≤ w i :=
      ha.le.trans (hfirst.trans (hw.monotone (Fin.zero_le i)))
    let η := min (ξ / 2) (D / 4)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hηξ : η ≤ ξ / 2 := min_le_left _ _
    have hηD : η ≤ D / 4 := min_le_right _ _
    obtain ⟨Z₀, _, hgrid⟩ := hOdd ρ hρ₀ hρ₅ w hw hfirst (hlast.trans hend) ξ η hξ hη
    -- At all added scales the ideal numerator has a uniform positive excess above `L * s`.
    have hLinear (s : ℝ) : s / 2 + gridHeight ρ s = L * s + (b - s) / 15 := by
      dsimp [gridHeight, L, b]
      ring
    have hCutoff : ∀ᶠ X in atTop, exponentAt smallerCount X < L + D / 4 :=
      eventually_lt_of_limsup_lt (hL.trans_lt (by linarith only [hD] : L < L + D / 4))
        smallerExponent_eventually_bounded
    obtain ⟨U, hU⟩ := eventually_atTop.mp ((hZtop.eventually hCutoff).mono fun t ht ↦
      show minimumRate t < L + D / 4 by rwa [minimumRate_eq_smallerExponent])
    filter_upwards [eventually_ge_atTop T, eventually_ge_atTop U, hZtop.eventually_ge_atTop Z₀]
      with t ht htU hZ
    intro hmin
    refine ⟨fun h ↦ (he h).elim, fun _ ↦ ?_⟩
    obtain ⟨i, hi⟩ := hgrid _ hZ (input_lt_rpow ((hT t ht).symm ▸ hmin))
    have hipos := zero_lt_one.trans_le (hwge i)
    have hrate := rate_of_grid_bound hipos hi
    rcases hcases i with ⟨hiq, hiheight⟩ | ⟨k, hik, hiheight⟩
    · have hbase : w i / 2 + gridOddHeight ρ w i = L * w i + (b - w i) / 15 - d / 4 := by
        rw [hiheight, ← hLinear (w i)]
        unfold gridHeight
        ring
      have hmargin : D ≤ (b - w i) / 15 := by dsimp [D]; linarith only [hiq]
      have hwi : w i ≤ 2 := hiq.trans (hqb.le.trans (hbEnd.trans (by linarith only [hρ'])))
      have hpenalty : D / 4 * w i ≤ D / 2 := by
        linarith only [mul_le_mul_of_nonneg_left hwi (show 0 ≤ D / 4 by positivity)]
      have hnum : (L + D / 4) * w i ≤ w i / 2 + gridOddHeight ρ w i - η := by
        rw [add_mul, hbase]
        linarith only [hmargin, hpenalty, hdD, hηD]
      have hupper := hU _ (htU.trans (le_add_of_nonneg_right (log_nonneg (hwge i))))
      rw [hShift ht (hwge i)] at hupper
      exact (hupper.not_ge (((le_div_iff₀ hipos).mpr hnum).trans hrate)).elim
    · refine ⟨k, ?_⟩
      let h := if k = 0 then gridHeight ρ b else gridOddHeight ρ v k
      change 1 / 2 + h / v k - ξ ≤ minimumRate (t + log (v k))
      have hdiff : h ≤ gridOddHeight ρ w i + ξ / 2 := by
        rw [hiheight]
        by_cases hk : k = 0
        · simp only [h, hk, ite_true, gridHeight]
          linarith only [hqnear, hξ]
        · simp only [h, hk, ite_false]
          linarith only [hξ]
      have hkpos := zero_lt_one.trans_le (hvge k)
      have hnum : (1 / 2 + h / v k - ξ) * v k ≤ v k / 2 + gridOddHeight ρ w i - η := by
        rw [sub_mul, add_mul, div_mul_cancel₀ _ hkpos.ne']
        linarith only [hdiff, hηξ, mul_le_mul_of_nonneg_left (hvge k) hξ.le]
      rw [hShift ht (hvge k)]
      rw [hik] at hrate
      exact ((le_div_iff₀ hkpos).mpr hnum).trans hrate
  · exact Eventually.of_forall fun _ _ ↦ ⟨fun h ↦ (he h).elim, fun h ↦ (ho h).elim⟩

end PartitionParityEtaPowers.Exponents
