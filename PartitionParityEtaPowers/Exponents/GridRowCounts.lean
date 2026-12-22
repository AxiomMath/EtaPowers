/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PartitionParityEtaPowers.Exponents.GridIsolation
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import PartitionParityEtaPowers.Exponents.SieveCandidates

/-! # Distinct surviving columns in one stopping row

The stopping counts and the mean-sieve lower bound are hypotheses here. Column isolation loses
only a negligible part of each input's sieve count, and makes the column map injective.
-/

public section

open Filter

namespace PartitionParityEtaPowers.Exponents

/-- Small odd inputs belong to the input set used in the mean-sieve hypothesis.
Used in `lem:mean-sieve`. -/
theorem oddInputs_quarter_subset_meanSieveInputs (ℓ : ℕ) (U : ℝ) :
    oddInputs ℓ (U / 4) ⊆ meanSieveInputs U := by
  classical
  rw [oddInputs, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  exact Finset.filter_subset _ _

private theorem oddInputs_quarter_subset {ℓ : ℕ} {U : ℝ} (hU : 0 ≤ U) :
    oddInputs ℓ (U / 4) ⊆ oddInputs ℓ U := by
  intro t ht
  obtain ⟨ht₀, htU, htgrade, htcoeff⟩ := (mem_oddInputs ℓ t (by positivity)).mp ht
  exact (mem_oddInputs ℓ t hU).mpr ⟨ht₀, htU.trans (by linarith), htgrade, htcoeff⟩

private noncomputable def rowColumnWitnesses (Z θ U : ℝ) (B ℓ : ℕ) (bad : Finset ℕ) :
    Finset (Σ _ : ℕ, ℕ) :=
  (oddInputs ℓ (U / 4) \ bad).sigma fun t ↦
    isolatedCandidates (survivorParameters Z θ U B ℓ t) B t (rowCompetitors ℓ U)

/-- Distinct columns made by nonexceptional small inputs that survive isolation in one row.
Used in `eq:grid-odd`. -/
noncomputable def oddRowColumns (Z θ U : ℝ) (B ℓ : ℕ) (bad : Finset ℕ) : Finset ℕ :=
  (rowColumnWitnesses Z θ U B ℓ bad).image fun q ↦ B * q.1 + q.2 ^ 2

/-- Membership supplies the actual small input and isolated parameter of a column.
Used in `eq:grid-odd`. -/
theorem mem_oddRowColumns {Z θ U : ℝ} {B ℓ d : ℕ} {bad : Finset ℕ} :
    d ∈ oddRowColumns Z θ U B ℓ bad ↔
      ∃ t ∈ oddInputs ℓ (U / 4), t ∉ bad ∧
        ∃ u ∈ isolatedCandidates (survivorParameters Z θ U B ℓ t) B t (rowCompetitors ℓ U),
          d = B * t + u ^ 2 := by
  constructor
  · intro hd
    obtain ⟨⟨t, u⟩, htu, he⟩ := Finset.mem_image.mp hd
    obtain ⟨ht, hu⟩ := Finset.mem_sigma.mp htu
    obtain ⟨ht, hbad⟩ := Finset.mem_sdiff.mp ht
    exact ⟨t, ht, hbad, u, hu, he.symm⟩
  · rintro ⟨t, ht, hbad, u, hu, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨t, u⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨ht, hbad⟩, hu⟩, rfl⟩

/-- No two surviving pairs in a row produce the same column. For different inputs, the other
input is explicitly among the competitors excluded by isolation. Used in `eq:grid-odd`. -/
theorem card_oddRowColumns (Z θ U : ℝ) (B ℓ : ℕ) (bad : Finset ℕ) (hU : 0 ≤ U) :
    (oddRowColumns Z θ U B ℓ bad).card =
      ∑ t ∈ oddInputs ℓ (U / 4) \ bad,
        (isolatedCandidates (survivorParameters Z θ U B ℓ t) B t (rowCompetitors ℓ U)).card := by
  classical
  unfold oddRowColumns
  rw [Finset.card_image_of_injOn, rowColumnWitnesses, Finset.card_sigma]
  rintro ⟨t, u⟩ htu ⟨r, v⟩ hrv he
  obtain ⟨_, hu⟩ := Finset.mem_sigma.mp htu
  obtain ⟨hr, _⟩ := Finset.mem_sigma.mp hrv
  have hiso := (Finset.mem_filter.mp hu).2
  have hrt : r = t := by
    by_contra hne
    have hr' := oddInputs_quarter_subset hU (Finset.mem_sdiff.mp hr).1
    have hcomp : (r : ℤ) ∈ rowCompetitors ℓ U :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, hr', rfl⟩)
    apply hiso r hcomp (by exact_mod_cast hne) v
    change B * t + u ^ 2 = B * r + v ^ 2 at he
    exact_mod_cast he
  subst r
  have he' : u ^ 2 = v ^ 2 := Nat.add_left_cancel he
  have huv := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) he'
  cases huv
  rfl

/-- A column's representation gives the single-contribution and no-pole conclusions of
`isolatedInput_spec` whenever the row has the required coefficient support.
Used in `eq:grid-odd`. -/
theorem oddRowColumn_spec {Z θ U : ℝ} {B ℓ d : ℕ} {bad : Finset ℕ}
    (hU : 0 < U) (hB : 0 < B) (hℓ : 0 < ℓ)
    (hsupport : ∀ r : ℕ, 0 < r → ¬r ≡ 19 [MOD 24] → faberCoeff ℓ r = 0)
    (hd : d ∈ oddRowColumns Z θ U B ℓ bad) :
    ∃ t ∈ oddInputs ℓ (U / 4), t ∉ bad ∧
      ∃ u ∈ isolatedCandidates (survivorParameters Z θ U B ℓ t) B t (rowCompetitors ℓ U),
        d = B * t + u ^ 2 ∧ (d : ℝ) < B * U / 2 ∧ MeanSieveColumn Z θ B ℓ d ∧
          shiftPolar 1 d (B * ℓ) = 0 ∧ u ∈ dilatedShiftRoots B d 1 ∧
          ∀ v ∈ dilatedShiftRoots B d 1, v ≠ u → faberCoeff ℓ (((d - v ^ 2) / B : ℕ) : ℤ) = 0 := by
  obtain ⟨t, ht, hbad, u, hu, rfl⟩ := mem_oddRowColumns.mp hd
  exact ⟨t, ht, hbad, u, hu, rfl, isolatedInput_spec hU hB hℓ ht hsupport hu⟩

/-- On a polynomially bounded range, Wigert's bound is smaller than any fixed positive power
of the height, uniformly in the integer being factored. Used in `eq:grid-odd`. -/
private theorem divisorBound_on_range (hDiv : Inputs.DivisorLogLogBound)
    {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ) :
    ∃ D > (0 : ℝ), ∀ (Z : ℝ), 1 ≤ Z → ∀ n : ℕ, (n : ℝ) ≤ Z ^ K →
      (n.divisors.card : ℝ) ≤ D * Z ^ γ := by
  obtain ⟨C, hC, hdiv⟩ := hDiv
  let δ := γ / K
  have hδ : 0 < δ := div_pos hγ hK
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (C / δ))
  let D := max 3 Y
  have hD : 3 ≤ D := le_max_left _ _
  refine ⟨D, by linarith, ?_⟩
  intro Z hZ n hnZ
  have hZ₀ : 0 < Z := by linarith
  by_cases hDn : D ≤ (n : ℝ)
  · have hn₃ : (3 : ℝ) ≤ n := hD.trans hDn
    have hn₀ : 0 < (n : ℝ) := by linarith
    have hlog := (Real.le_rpow_iff_log_le hn₀ hZ₀).mp hnZ
    have hloglog : C / δ ≤ Real.log (Real.log n) := hY _ ((le_max_right _ _).trans hDn)
    have hloglog₀ : 0 < Real.log (Real.log n) := (div_pos hC hδ).trans_le hloglog
    have hCD := (div_le_iff₀ hδ).mp hloglog
    calc
      _ ≤ Real.exp (C * Real.log n / Real.log (Real.log n)) := hdiv n (by exact_mod_cast hn₃)
      _ ≤ Real.exp (δ * Real.log n) := by
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ hloglog₀).mpr
        calc
          _ ≤ (Real.log (Real.log n) * δ) * Real.log n :=
            mul_le_mul_of_nonneg_right hCD (Real.log_nonneg (by linarith))
          _ = _ := by ring
      _ ≤ Real.exp (δ * (K * Real.log Z)) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hlog hδ.le)
      _ = Z ^ γ := by
        rw [← mul_assoc, show δ * K = γ from div_mul_cancel₀ _ hK.ne',
          Real.rpow_def_of_pos hZ₀, mul_comm γ]
      _ ≤ D * Z ^ γ := le_mul_of_one_le_left (by positivity) (by linarith)
  · calc
      _ ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.card_divisors_le_self n)
      _ ≤ D := le_of_not_ge hDn
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hZ hγ.le)

/-- A fixed logarithmic power, with a fixed multiplier, is eventually absorbed by any positive
power of `Z` and any positive target multiplier. Used in `eq:grid-odd`. -/
private theorem logPow_eventually_le_rpow {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 < b)
    (A : ℕ) : ∀ᶠ Z : ℝ in atTop, a * (Real.log Z) ^ A ≤ b * Z ^ r := by
  have ha' : 0 < a + 1 := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ) hr).bound (div_pos hb ha')
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with Z hZ hlog
  have hZ₀ : 0 ≤ Z := by linarith
  have hn : 0 ≤ (Real.log Z) ^ A := pow_nonneg (Real.log_nonneg hZ) _
  have he : (Real.log Z) ^ A ≤ (b / (a + 1)) * Z ^ r := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg hn,
      abs_of_nonneg (Real.rpow_nonneg hZ₀ _)] using hlog
  calc
    _ ≤ (a + 1) * (Real.log Z) ^ A := mul_le_mul_of_nonneg_right (by linarith) hn
    _ ≤ (a + 1) * ((b / (a + 1)) * Z ^ r) := mul_le_mul_of_nonneg_left he ha'.le
    _ = _ := by rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ ha'.ne']

private theorem rowInputScale_eq_power {Z x : ℝ} (hZ : 0 < Z) :
    rowInputScale 1 Z x = Z ^ (1 - x) / 4 := by
  rw [rowInputScale, mul_one, rowPrimeScale, Real.rpow_sub hZ, Real.rpow_one, div_div, mul_comm]

/-- The integer controlling a competitor's deletions is bounded by a fixed power of the height.
Used in `eq:grid-odd`. -/
private theorem rowCompetitor_divisor_range {Z x U : ℝ} {B ℓ t : ℕ} {r : ℤ}
    (hZ : 2 ≤ Z) (hU : 0 ≤ U) (hUS : U ≤ rowInputScale 1 Z x) (hB : (B : ℝ) ≤ Z ^ x)
    (hℓ : (ℓ : ℝ) ≤ 2 * Z ^ x) (ht : t ∈ oddInputs ℓ U) (hr : r ∈ rowCompetitors ℓ U) :
    ((B * (r - t).natAbs : ℕ) : ℝ) ≤ Z ^ (max 1 (2 * x) + 2) := by
  have hZ₀ : 0 < Z := by linarith
  have hZ₁ : 1 ≤ Z := by linarith
  have htU := ((mem_oddInputs ℓ t hU).mp ht).2.1
  have hBU : (B : ℝ) * U ≤ Z / 4 := calc
    _ ≤ Z ^ x * rowInputScale 1 Z x := mul_le_mul hB hUS hU (by positivity)
    _ = _ := by rw [rowInputScale_eq_power hZ₀, ← mul_div_assoc, ← Real.rpow_add hZ₀,
      show x + (1 - x) = 1 by ring, Real.rpow_one]
  have hdist : |(r : ℝ) - (t : ℝ)| ≤ U + ℓ := by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · push_cast
      rw [show -(ℓ : ℝ) - t = -((ℓ : ℝ) + t) by ring,
        abs_neg, abs_of_nonneg (by positivity : 0 ≤ (ℓ : ℝ) + t)]
      linarith
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr'
      push_cast
      have hsU := ((mem_oddInputs ℓ s hU).mp hs).2.1
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) ℓ],
        by linarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) ℓ]⟩
  have hBℓ : (B : ℝ) * ℓ ≤ 2 * Z ^ (2 * x) := calc
    _ ≤ Z ^ x * (2 * Z ^ x) := mul_le_mul hB hℓ (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (Z ^ x * Z ^ x) := by ring
    _ = _ := by rw [← Real.rpow_add hZ₀]; congr 2; ring
  have h₁ : Z ≤ Z ^ max 1 (2 * x) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ₁ (le_max_left 1 (2 * x))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hZ₁ (le_max_right 1 (2 * x))
  calc
    _ = (B : ℝ) * |(r : ℝ) - (t : ℝ)| := by
      rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
    _ ≤ (B : ℝ) * (U + ℓ) := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)
    _ ≤ Z / 4 + 2 * Z ^ (2 * x) := by rw [mul_add]; exact add_le_add hBU hBℓ
    _ ≤ 3 * Z ^ max 1 (2 * x) := by linarith
    _ ≤ Z ^ (max 1 (2 * x) + 2) := by
      rw [Real.rpow_add hZ₀, Real.rpow_ofNat, mul_comm (3 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

private theorem survivorParameters_pos {Z θ U : ℝ} {B ℓ t u : ℕ}
    (hu : u ∈ survivorParameters Z θ U B ℓ t) : 0 < u := by
  classical
  have hs := (Finset.mem_filter.mp hu).1
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1

/-- The stopping-row counts, together with the mean-sieve lower bound off `bad`, give
many distinct columns in that row. All thresholds precede the choice of the row, of its scale,
and of its exceptional set. Used in `eq:grid-odd`. -/
theorem oddRowColumns_card_lower (hDiv : Inputs.DivisorLogLogBound)
    {x h g η c cS C : ℝ} (hη : 0 < η) (hh : (1 - x) / 2 < h - η)
    (hc : 0 < c) (hcS : 0 < cS) (hC : 0 ≤ C) (A : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ (θ U : ℝ) (B ℓ : ℕ) (bad : Finset ℕ),
      0 < U → 0 < B → U ≤ rowInputScale 1 Z x → (B : ℝ) ≤ Z ^ x → (ℓ : ℝ) ≤ 2 * Z ^ x →
      c * Z ^ g ≤ Real.sqrt ((B : ℝ) * U) →
      Z ^ (h - η) ≤ ((oddInputs ℓ (U / 4)).card : ℝ) →
      ((oddInputs ℓ U).card : ℝ) ≤ Z ^ (g - η) →
      (bad.card : ℝ) ≤ C * Real.sqrt (rowInputScale 1 Z x) * (Real.log Z) ^ A →
      (∀ t ∈ oddInputs ℓ (U / 4), t ∉ bad →
        cS * Real.sqrt ((B : ℝ) * U) / (Real.log Z) ^ 2 ≤ (meanSieveCount Z θ U B ℓ t : ℝ)) →
      cS / 4 * Z ^ (h - η) * Real.sqrt ((B : ℝ) * U) / (Real.log Z) ^ 2 ≤
        ((oddRowColumns Z θ U B ℓ bad).card : ℝ) := by
  let K := max 1 (2 * x) + 2
  let γ := η / 2
  have hK : 0 < K := by dsimp [K]; linarith [le_max_left (1 : ℝ) (2 * x)]
  have hγ : 0 < γ := by dsimp [γ]; linarith
  obtain ⟨D, hD, hdiv⟩ := divisorBound_on_range hDiv hK hγ
  have hsmall := logPow_eventually_le_rpow (sub_pos.mpr hh) hC (by norm_num : (0 : ℝ) < 1 / 2) A
  have hloss := logPow_eventually_le_rpow hγ (by positivity : 0 ≤ 2 * D)
    (by positivity : 0 < cS / 2 * c) 2
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall, hloss] with Z hZ hsmallZ hlossZ
  intro θ U B ℓ bad hU hB hUS hBscale hℓ hWlower hlow hupp hbad hsieve
  have hZ₀ : 0 < Z := by linarith
  have hZ₁ : 1 ≤ Z := by linarith
  have hlog : 0 < Real.log Z := Real.log_pos (by linarith)
  let W := Real.sqrt ((B : ℝ) * U)
  let R := oddInputs ℓ (U / 4) \ bad
  let M := ⌊D * Z ^ γ⌋₊
  have hMS : (M : ℝ) ≤ D * Z ^ γ := Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt (rowInputScale 1 Z x) ≤ Z ^ ((1 - x) / 2) := calc
    _ ≤ Real.sqrt (Z ^ (1 - x)) := by
      apply Real.sqrt_le_sqrt
      rw [rowInputScale_eq_power hZ₀]
      exact div_le_self (by positivity) (by norm_num)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ₀.le]; congr 1; ring
  have hbad' : (bad.card : ℝ) ≤ Z ^ (h - η) / 2 := calc
    _ ≤ C * Real.sqrt (rowInputScale 1 Z x) * (Real.log Z) ^ A := hbad
    _ ≤ C * (Real.log Z) ^ A * Z ^ ((1 - x) / 2) := by
      rw [mul_right_comm C]
      exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ (1 / 2) * Z ^ (h - η - (1 - x) / 2) * Z ^ ((1 - x) / 2) :=
      mul_le_mul_of_nonneg_right hsmallZ (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hZ₀,
      show h - η - (1 - x) / 2 + (1 - x) / 2 = h - η by ring]; ring
  have hR : Z ^ (h - η) / 2 ≤ (R.card : ℝ) := by
    have h : ((oddInputs ℓ (U / 4)).card : ℝ) ≤ (R.card : ℝ) + (bad.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := oddInputs ℓ (U / 4)) (t := bad))
    linarith only [h, hlow, hbad']
  have hsmallLoss : 2 * Z ^ (g - η) * (D * Z ^ γ) ≤ cS / 2 * W / (Real.log Z) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
    calc
      _ = (2 * D * (Real.log Z) ^ 2) * Z ^ (g - γ) := by
        have he : Z ^ (g - γ) = Z ^ (g - η) * Z ^ γ := by
          rw [← Real.rpow_add hZ₀, show g - η + γ = g - γ by dsimp [γ]; ring]
        rw [he]
        ring
      _ ≤ ((cS / 2 * c) * Z ^ γ) * Z ^ (g - γ) := mul_le_mul_of_nonneg_right hlossZ (by positivity)
      _ = cS / 2 * (c * Z ^ g) := by rw [mul_assoc, ← Real.rpow_add hZ₀,
        show γ + (g - γ) = g by ring]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWlower (by positivity)
  have hsurvive (t : ℕ) (ht : t ∈ R) :
      let T := rowCompetitors ℓ U
      cS / 2 * W / (Real.log Z) ^ 2 ≤
        ((isolatedCandidates (survivorParameters Z θ U B ℓ t) B t T).card : ℝ) := by
    obtain ⟨ht, htbad⟩ := Finset.mem_sdiff.mp ht
    have ht' := oddInputs_quarter_subset hU.le ht
    have hcard : (rowCompetitors ℓ U).card ≤ (oddInputs ℓ U).card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
    have hnonempty : (1 : ℝ) ≤ (oddInputs ℓ U).card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨t, ht'⟩ : 1 ≤ (oddInputs ℓ U).card)
    have hcupper : ((rowCompetitors ℓ U).card : ℝ) ≤ 2 * Z ^ (g - η) := by
      have hr : ((rowCompetitors ℓ U).card : ℝ) ≤ ((oddInputs ℓ U).card : ℝ) + 1 := by
        exact_mod_cast hcard
      linarith only [hr, hnonempty, hupp]
    have hM (r : ℤ) (hr : r ∈ rowCompetitors ℓ U) : (B * (r - t).natAbs).divisors.card ≤ M :=
      Nat.le_floor (hdiv Z hZ₁ _ (rowCompetitor_divisor_range hZ hU.le hUS hBscale hℓ ht' hr))
    have hl := lost_candidates_le (survivorParameters Z θ U B ℓ t)
      (fun _ hu ↦ survivorParameters_pos hu) B hB t (rowCompetitors ℓ U) M (fun r hr _ ↦ hM r hr)
    have hl' : (_ : ℝ) ≤ (_ : ℝ) := Nat.cast_le.mpr hl
    simp only [Nat.cast_add, Nat.cast_mul, card_survivorParameters] at hl'
    have herror : ((rowCompetitors ℓ U).card : ℝ) * M ≤ cS / 2 * W / (Real.log Z) ^ 2 :=
      (mul_le_mul hcupper hMS (Nat.cast_nonneg _) (by positivity)).trans hsmallLoss
    have hs := hsieve t ht htbad
    change cS * W / (Real.log Z) ^ 2 ≤ (meanSieveCount Z θ U B ℓ t : ℝ) at hs
    have he : cS * W / (Real.log Z) ^ 2 = 2 * (cS / 2 * W / (Real.log Z) ^ 2) := by ring
    linarith only [hl', herror, hs, he]
  change cS / 4 * Z ^ (h - η) * W / (Real.log Z) ^ 2 ≤ _
  rw [card_oddRowColumns _ _ _ _ _ _ hU.le, Nat.cast_sum]
  calc
    _ = (Z ^ (h - η) / 2) * (cS / 2 * W / (Real.log Z) ^ 2) := by ring
    _ ≤ (R.card : ℝ) * (cS / 2 * W / (Real.log Z) ^ 2) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = ∑ _t ∈ R, cS / 2 * W / (Real.log Z) ^ 2 := by simp
    _ ≤ _ := Finset.sum_le_sum hsurvive

end PartitionParityEtaPowers.Exponents
