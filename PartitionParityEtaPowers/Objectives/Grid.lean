/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import PartitionParityEtaPowers.Exponents.EntryScarcity
import PartitionParityEtaPowers.Exponents.EvenGridCount
import PartitionParityEtaPowers.Exponents.GridIsolation
import PartitionParityEtaPowers.Exponents.GridOutput
import PartitionParityEtaPowers.Exponents.GridRowCounts
import PartitionParityEtaPowers.Exponents.GridStopping
import PartitionParityEtaPowers.Exponents.OddGridGeometry
import PartitionParityEtaPowers.Exponents.RowEntries
import PartitionParityEtaPowers.Objectives.MeanSieve
import PartitionParityEtaPowers.ShiftObjects

/-!
# Grid

The statement of manuscript result `lem:grid`.
-/

public section

open Filter Finset Real

namespace PartitionParityEtaPowers.Exponents

open GridOutput

/-- Every fixed power of the logarithm is eventually smaller than a positive power of the cutoff,
with any prescribed positive multipliers. Used in `lem:grid`. -/
private theorem eventually_mul_log_pow_le {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 0 < r)
    (A : ℕ) : ∀ᶠ Z : ℝ in atTop, a * log Z ^ A ≤ c * Z ^ r := by
  have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ) hr).bound (div_pos hc ha)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with Z hZ hz
  have hZ₀ := zero_lt_one.trans_le hZ
  have hpow : 0 ≤ log Z ^ A := pow_nonneg (log_nonneg hZ) _
  have hh : log Z ^ A ≤ (c / a) * Z ^ r := by
    simpa only [rpow_natCast, Real.norm_eq_abs, abs_of_nonneg hpow,
      abs_of_nonneg (rpow_nonneg hZ₀.le _)] using hz
  calc
    _ ≤ a * ((c / a) * Z ^ r) := mul_le_mul_of_nonneg_left hh ha.le
    _ = _ := by rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne']

private theorem grid_row_data {Z x : ℝ} {ℓ : ℕ} (hℓ : ℓ ∈ ordinaryRowPrimes Z x) :
    0 < ℓ ∧ ℓ ≡ 5 [MOD 24] ∧ Z ^ x ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ 2 * Z ^ x := by
  classical
  simp only [ordinaryRowPrimes, dyadicPrimes, shiftIntervalPrimes, mem_filter, mem_Icc] at hℓ
  exact ⟨hℓ.1.2.pos, hℓ.2, Nat.ceil_le.mp hℓ.1.1.1,
    (Nat.le_floor_iff' hℓ.1.2.ne_zero).mp hℓ.1.1.2⟩

/-- Count the distinct surviving columns separately in each row. After choosing an opposite
root for each pair, the shared fiber bound controls how many pairs give the same output.
Used in `eq:grid-odd`. -/
private theorem odd_grid_count_of_columns
    (hMod : Inputs.LevelNineModularity) (hHecke : Inputs.UnramifiedWeightZeroHecke)
    {Z θ P U X D : ℝ} {B : ℕ} {R : Finset ℕ} (bad : ℕ → Finset ℕ)
    (hpow : IsPowerOfFour B) (hB : 16 ≤ B) (hU : 0 < U) (hX : 1 ≤ X)
    (hD : 0 ≤ D) (hsize : (B : ℝ) * U / 2 * (2 * B * P) ≤ X) (hXK : X ≤ Z ^ (3 : ℝ))
    (hrows : ∀ ℓ ∈ R, 0 < ℓ ∧ ℓ ≡ 5 [MOD 24] ∧ P ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ 2 * P ∧
      ∀ t : ℕ, 0 < t → ¬t ≡ 19 [MOD 24] → faberCoeff ℓ t = 0)
    (hfib : ∀ n : ℕ, 0 < n → 24 * (n : ℝ) - 1 ≤ Z ^ (3 : ℝ) →
      ((oppositeFiber Z θ P B n).ncard : ℝ) ≤ D) :
    (∑ ℓ ∈ R, ((oddRowColumns Z θ U B ℓ (bad ℓ)).card : ℝ)) ≤ D * (partCount 1 X : ℝ) := by
  classical
  let G := (R.sigma (fun ℓ ↦ oddRowColumns Z θ U B ℓ (bad ℓ))).image
    (fun q : Σ _ : ℕ, ℕ ↦ (q.1, q.2))
  have hinj : Function.Injective (fun q : Σ _ : ℕ, ℕ ↦ (q.1, q.2)) := by
    rintro ⟨ℓ, d⟩ ⟨ℓ', d'⟩ he
    have h₁ : ℓ = ℓ' := congrArg Prod.fst he
    have h₂ : d = d' := congrArg Prod.snd he
    subst ℓ'; subst d'; rfl
  have hcard : (G.card : ℝ) = ∑ ℓ ∈ R, ((oddRowColumns Z θ U B ℓ (bad ℓ)).card : ℝ) := by
    dsimp only [G]
    rw [card_image_of_injective _ hinj, card_sigma, Nat.cast_sum]
  have hwitness (q : ℕ × ℕ) (hq : q ∈ G) :
      ∃ v : ℕ, let n := partitionIndex B q.1 q.2 v
        0 < n ∧ (n : ℝ) ≤ X ∧ 24 * (n : ℝ) - 1 ≤ Z ^ (3 : ℝ) ∧
        (partitionNumber n : ZMod 2) = 1 ∧ (q.2, v, q.1) ∈ oppositeFiber Z θ P B n := by
    obtain ⟨⟨ℓ, d⟩, hpair, he⟩ := mem_image.mp hq
    subst q
    obtain ⟨hℓ, hd⟩ := mem_sigma.mp hpair
    obtain ⟨hℓ₀, hgrade, hℓP, hℓ2P, hsupport⟩ := hrows ℓ hℓ
    have hB₀ : 0 < B := by omega
    obtain ⟨t, ht, -, u, -, rfl, hdU, hcol, hpole, hu, hother⟩ :=
      oddRowColumn_spec hU hB₀ hℓ₀ hsupport hd
    obtain ⟨ht₀, -, htgrade, htvalue⟩ := (mem_oddInputs ℓ t (by positivity : 0 ≤ U / 4)).mp ht
    let d := B * t + u ^ 2
    obtain ⟨v, hv, hn, hEq, hpar⟩ := oddOutput_of_isolatedInput hMod hHecke hpow hB hgrade
      htgrade htvalue hcol hpole hu hother
    let n := partitionIndex B ℓ d v
    change 0 < n at hn
    change 24 * n - 1 = d * (B * ℓ - v ^ 2) at hEq
    have hnNat : 24 * n = d * (B * ℓ - v ^ 2) + 1 := by omega
    have hnReal : 24 * (n : ℝ) = (d : ℝ) * ((B * ℓ - v ^ 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hnNat
    have hbound : 24 * (n : ℝ) - 1 ≤ X := calc
      _ = (d : ℝ) * ((B * ℓ - v ^ 2 : ℕ) : ℝ) := by linarith only [hnReal]
      _ ≤ ((B : ℝ) * U / 2) * (2 * B * P) := by
        have hdiff : ((B * ℓ - v ^ 2 : ℕ) : ℝ) ≤ 2 * (B : ℝ) * P := calc
          _ ≤ ((B * ℓ : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          _ = (B : ℝ) * ℓ := Nat.cast_mul _ _
          _ ≤ (B : ℝ) * (2 * P) := mul_le_mul_of_nonneg_left hℓ2P (Nat.cast_nonneg _)
          _ = _ := by ring
        exact mul_le_mul hdU.le hdiff (Nat.cast_nonneg _) (by positivity)
      _ ≤ X := hsize
    have hd₀ : 0 < d := Nat.add_pos_left (Nat.mul_pos hB₀ ht₀) _
    exact ⟨v, hn, by linarith only [hbound, hX], hbound.trans hXK, hpar,
      mem_oppositeFiber_of_root hd₀ hℓP hℓ2P hv hEq hcol.1⟩
  let v (q : ℕ × ℕ) := if h : q ∈ G then (hwitness q h).choose else 0
  let n (q : ℕ × ℕ) := partitionIndex B q.1 q.2 (v q)
  have hdata (q : ℕ × ℕ) (hq : q ∈ G) :
      0 < n q ∧ (n q : ℝ) ≤ X ∧ 24 * (n q : ℝ) - 1 ≤ Z ^ (3 : ℝ) ∧
        (partitionNumber (n q) : ZMod 2) = 1 ∧ (q.2, v q, q.1) ∈ oppositeFiber Z θ P B (n q) := by
    simpa only [v, n, dite_eq_left hq] using (hwitness q hq).choose_spec
  rw [← hcard]
  exact card_le_count_of_fibers (zero_le_one.trans hX) hD v n
    (fun q hq ↦ ⟨(hdata q hq).2.1, (hdata q hq).2.2.2.1, (hdata q hq).2.2.2.2⟩)
    (fun q hq ↦ hfib (n q) (hdata q hq).1 (hdata q hq).2.2.1)

end PartitionParityEtaPowers.Exponents

namespace PartitionParityEtaPowers

open Exponents Exponents.GridOutput

/-- `lem:grid`: a scarce parity produces a large count at one of the prescribed
scales. The even assertion does not depend on the list and holds up to `ρ < 1`. -/
@[blueprint "lem_grid"]
theorem scarceParity_grid_lower_bounds
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hSecondDerivativeExpSum : Inputs.SecondDerivativeExpSum)
    (hErdosTuranDiscrepancy : Inputs.ErdosTuranDiscrepancy)
    (hLinearUpperSieve : Inputs.MatomakiLinearUpperSieve)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    (∀ ρ : ℝ, 3 / 4 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
        (partCount 0 Z : ℝ) < Z ^ (ρ - ε) →
          c * Z ^ (ρ + 1 / 2) / (Real.log Z) ^ 2 ≤ (partCount 0 (Z ^ (2 * ρ)) : ℝ)) ∧
    (∀ ρ : ℝ, 3 / 4 < ρ → ρ < 5 / 6 →
      ∀ {m : ℕ} (v : Fin (m + 1) → ℝ), StrictMono v → 3 - 2 * ρ ≤ v 0 →
        v (Fin.last m) = 2 * ρ → ∀ ε ξ : ℝ, 0 < ε → 0 < ξ →
          ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
            (partCount 1 Z : ℝ) < Z ^ (ρ - ε) →
              ∃ i : Fin (m + 1),
                Z ^ (v i / 2 + gridOddHeight ρ v i - ξ) ≤ (partCount 1 (Z ^ v i) : ℝ)) := by
  classical
  constructor
  · intro ρ hρ hρ' ε hε
    let x := ρ - 1 / 2
    obtain ⟨c₁, hc₁, c₂, hc₂, hEven⟩ := evenGridCount hLevelNineModularity
      hUnramifiedWeightZeroHecke hSecondDerivativeExpSum hErdosTuranDiscrepancy hLinearUpperSieve
      x (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    have hLoss := eventually_mul_log_pow_le (a := 1) zero_lt_one hc₁ hε 2
    obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (hEven.and (hLoss.and (eventually_ge_atTop (2 : ℝ))))
    refine ⟨c₂, hc₂, Z₀, by linarith [(hZ₀ Z₀ le_rfl).2.2], ?_⟩
    intro Z hZ hinput
    obtain ⟨heven, hloss, hZ₂⟩ := hZ₀ Z hZ
    have hZpos : 0 < Z := by linarith
    have hlog : 0 < log Z := log_pos (by linarith)
    have hthreshold : Z ^ (ρ - ε) ≤ c₁ * Z ^ (1 / 2 + x) / log Z ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
      calc
        _ ≤ Z ^ (ρ - ε) * (c₁ * Z ^ ε) := mul_le_mul_of_nonneg_left
          (by simpa only [one_mul] using hloss) (by positivity)
        _ = _ := by rw [mul_left_comm, ← rpow_add hZpos]; congr 2; dsimp [x]; ring
    have hout := heven (hinput.trans_le hthreshold)
    rwa [show 1 + x = ρ + 1 / 2 by dsimp [x]; ring,
      show 1 + 2 * x = 2 * ρ by dsimp [x]; ring] at hout
  · intro ρ hρ hρ' m v hv hstart hend ε ξ hε hξ
    let x := ρ - 1 / 2
    have hx : 1 / 4 < x := by dsimp [x]; linarith
    have hx' : x < 1 / 3 := by dsimp [x]; linarith
    have hx₀ : 0 < x := by linarith
    let margin := min (min ε (2 * x - 1 / 2)) (min (1 / 12) ξ)
    have hmargin : 0 < margin := lt_min (lt_min hε (by linarith)) (lt_min (by norm_num) hξ)
    let η := margin / 2
    have hη : 0 < η := div_pos hmargin (by norm_num)
    have hηm : η < margin := by dsimp only [η]; linarith only [hmargin]
    have hm₁ : margin ≤ min ε (2 * x - 1 / 2) := min_le_left _ _
    have hm₂ : margin ≤ min (1 / 12) ξ := min_le_right _ _
    have hηε : η < ε := (hηm.trans_le hm₁).trans_le (min_le_left _ _)
    have hηx : η < 2 * x - 1 / 2 := (hηm.trans_le hm₁).trans_le (min_le_right _ _)
    have hηsmall : η < 1 / 12 := (hηm.trans_le hm₂).trans_le (min_le_left _ _)
    have hηξ : η < ξ := (hηm.trans_le hm₂).trans_le (min_le_right _ _)
    obtain ⟨cR, hcR, hstop⟩ := gridStopping hLevelNineModularity hUnramifiedWeightZeroHecke
      hGammaOneIntegralTransport hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace
      hPolyaVinogradov ρ ε η hρ hρ' hε hη hηε hηx v hv hstart hend
    obtain ⟨cG, hcG, ZG, hZG, hgeom⟩ := oddGridGeometry ρ hρ hρ' v hv.monotone hstart hend
    obtain ⟨θ, hθ, hsieve⟩ := exists_meanSieve_exceptional_sets hHalfDimensionalLowerSieve
    obtain ⟨F, hF, hfib⟩ := exists_oppositeFiber_bound 3 θ (by norm_num) hθ
    obtain ⟨_, _, hsupport⟩ := entryScarcity hLevelNineModularity hUnramifiedWeightZeroHecke
      x hx₀ (by linarith)
    have hfixed (i : Fin (m + 1)) : ∀ᶠ Z : ℝ in atTop,
        let U := rowInputScale 1 Z x / (4 : ℝ) ^ (m - i.val)
        ∀ R ⊆ ordinaryRowPrimes Z x, cR * Z ^ x / log Z ≤ (R.card : ℝ) →
          (∀ ℓ ∈ R, (ordinaryRowEntries ℓ 1 U : ℝ) ≤ Z ^ (gridHeight ρ (v i) - η) ∧
            Z ^ (gridOddHeight ρ v i - η) ≤ (ordinaryRowEntries ℓ 1 (U / 4) : ℝ)) →
          Z ^ (v i / 2 + gridOddHeight ρ v i - ξ) ≤ (partCount 1 (Z ^ v i) : ℝ) := by
      let b := (v i - 1) / 2
      let a := ((4 : ℝ) ^ m)⁻¹
      let h := gridOddHeight ρ v i
      let g := gridHeight ρ (v i)
      obtain ⟨_, _, hblo, hbhi, hgap⟩ := oddGridExponentBounds ρ hρ hρ' v hv.monotone hstart hend i
      obtain ⟨cS, hcS, C, hC, A, ZS, _, hsieveAt⟩ := hsieve x hx hx' 1 zero_lt_one
      change 1 / 12 < h - (1 - x) / 2 at hgap
      change 1 / 2 - x ≤ (v i - 1) / 2 at hblo
      have hh : (1 - x) / 2 < h - η := by linarith only [hgap, hηsmall]
      have hrowCount := oddRowColumns_card_lower hDivisorLogLogBound (g := g) hη hh hcG hcS hC.le A
      have hrowLoss := eventually_mul_log_pow_le hC (show 0 < cR / 2 by positivity) hx₀ (A + 1)
      let κ := cR / 2 * (cS / 4)
      have hκ : 0 < κ := by dsimp [κ]; positivity
      have hlogLoss := eventually_mul_log_pow_le hF (mul_pos hκ hcG) (sub_pos.mpr hηξ) 3
      filter_upwards [eventually_ge_atTop ZG, eventually_ge_atTop ZS, hsupport, hrowCount,
        hrowLoss, hlogLoss, Real.tendsto_log_atTop.eventually_ge_atTop ((4 : ℝ) ^ m)]
        with Z hZg hZs hsupp hrowCount hrowLoss hlogLoss hlogm
      intro U R hR hRcard hstopping
      let P := Z ^ x
      let B := powerOfFourBelow (Z ^ b)
      let W := √((B : ℝ) * U)
      let X := Z ^ v i
      have hZ₂ : 2 ≤ Z := hZG.trans hZg
      have hZ₀ : 0 < Z := by linarith
      have hlog : 0 < log Z := log_pos (by linarith)
      obtain ⟨_, _, hBmax, hB₁₆, hBtwo, hB₀, hBhi, hbP, haU, hUS, hW, _, hpref, hsize, hXK⟩ :=
        hgeom Z hZg i
      have hpow := hBmax.1.1
      have hBP := hBhi.trans hbP
      have hU₀ : 0 < U := by
        dsimp [U, rowInputScale, rowPrimeScale]
        positivity
      have hBpos : 0 < B := (by decide : 0 < 16).trans_le hB₁₆
      have hX : 1 ≤ X := one_le_rpow (by linarith) (show 0 ≤ v i by linarith only [hx', hblo])
      obtain ⟨E, -, hEcard, hGood⟩ := hsieveAt Z hZs U B
        (by
          have hSpos : (0 : ℝ) < rowInputScale 1 Z x := by
            unfold rowInputScale rowPrimeScale
            positivity
          refine le_trans ?_ haU
          rw [Real.rpow_one, div_le_iff₀ hlog]
          calc rowInputScale 1 Z x = a * rowInputScale 1 Z x * (4 : ℝ) ^ m := by
                dsimp only [a]
                field_simp
            _ ≤ a * rowInputScale 1 Z x * Real.log Z :=
                mul_le_mul_of_nonneg_left hlogm (by dsimp only [a]; positivity))
        hUS
        (by
          have h1 : Z ^ (1 / 2 - x) ≤ Z ^ b :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hZ₂]) hblo
          linarith only [h1, hB₀])
        (by
          have h1 : Z ^ b ≤ Z ^ x :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hZ₂]) hbhi
          have h2 : (B : ℝ) ≤ Z ^ b := by simpa only [one_mul] using hBhi
          linarith only [h1, h2]) hpow
      -- The exceptional rows cost only a polylogarithmic number out of `P / log Z`.
      let R' := R \ E
      have hR' : cR / 2 * P / log Z ≤ (R'.card : ℝ) := by
        have hEsmall : (E.card : ℝ) ≤ cR / 2 * P / log Z := by
          refine hEcard.trans ((le_div_iff₀ hlog).mpr ?_)
          simpa only [pow_succ, mul_assoc] using hrowLoss
        have hsplit : (R.card : ℝ) ≤ (R'.card : ℝ) + E.card := by
          exact_mod_cast (card_le_card_sdiff_add_card (s := R) (t := E))
        have heq : cR * P / log Z = cR / 2 * P / log Z + cR / 2 * P / log Z := by ring
        exact le_of_add_le_add_right ((heq ▸ hRcard).trans
          (hsplit.trans (add_le_add_right hEsmall _)))
      have hrowmem (ℓ : ℕ) (hℓ : ℓ ∈ R') :
          ℓ ∈ shiftIntervalPrimes (rowPrimeScale Z x) ∧ Nat.Coprime ℓ 6 := by
        have hmem := hR (mem_sdiff.mp hℓ).1
        simp only [ordinaryRowPrimes, dyadicPrimes, Finset.mem_filter] at hmem
        refine ⟨hmem.1, ?_⟩
        have hm : ℓ % 24 = 5 % 24 := hmem.2
        have h6 : ℓ % 6 = 5 := by omega
        show Nat.gcd ℓ 6 = 1
        rw [Nat.gcd_comm, Nat.gcd_rec]
        simp only [h6]
        decide
      have hbad (ℓ : ℕ) (hℓ : ℓ ∈ R') :=
        hGood ℓ (hrowmem ℓ hℓ).1 (mem_sdiff.mp hℓ).2 (hrowmem ℓ hℓ).2
      let bad (ℓ : ℕ) := if hℓ : ℓ ∈ R' then (hbad ℓ hℓ).choose else ∅
      have hcolumns (ℓ : ℕ) (hℓ : ℓ ∈ R') : cS / 4 * Z ^ (h - η) * W / log Z ^ 2 ≤
          ((oddRowColumns Z θ U B ℓ (bad ℓ)).card : ℝ) := by
        obtain ⟨_, hcard, hsmall⟩ := (hbad ℓ hℓ).choose_spec
        have hRℓ := (mem_sdiff.mp hℓ).1
        obtain ⟨hupp, hlow⟩ := hstopping ℓ hRℓ
        apply hrowCount θ U B ℓ (bad ℓ) hU₀ hBpos hUS hBP (grid_row_data (hR hRℓ)).2.2.2 hW
        · rwa [card_oddInputs ℓ (by positivity : 0 ≤ U / 4)]
        · rwa [card_oddInputs ℓ hU₀.le]
        · simpa only [bad, dite_eq_left hℓ] using hcard
        · intro t ht hnot
          exact hsmall t (oddInputs_quarter_subset_meanSieveInputs ℓ U ht)
            (by simpa only [bad, dite_eq_left hℓ] using hnot)
      let D := F * √(P / B)
      have hsqrt : 0 < √(P / (B : ℝ)) := by dsimp [P]; positivity
      have hD : 0 ≤ D := by dsimp [D]; positivity
      have hsum := odd_grid_count_of_columns hLevelNineModularity hUnramifiedWeightZeroHecke
        (R := R') bad hpow hB₁₆ hU₀ hX hD hsize hXK
        (fun ℓ hℓ ↦ by
          have hrow := hR (mem_sdiff.mp hℓ).1
          obtain ⟨hℓ₀, hgrade, hlo, hhi⟩ := grid_row_data hrow
          exact ⟨hℓ₀, hgrade, hlo, hhi, (hsupp.2 ℓ hrow).1⟩)
        (fun n hn hnK ↦ hfib Z P B n hZ₂ (by omega) hBP hBtwo hn hnK)
      have htotal : κ * Z ^ (h - η) * (P * W) / log Z ^ 3 ≤ D * (partCount 1 X : ℝ) := by
        calc
          _ = (cR / 2 * P / log Z) * (cS / 4 * Z ^ (h - η) * W / log Z ^ 2) := by
            dsimp [κ]
            field_simp
          _ ≤ (R'.card : ℝ) * (cS / 4 * Z ^ (h - η) * W / log Z ^ 2) :=
            mul_le_mul_of_nonneg_right hR' (by positivity)
          _ = ∑ _ℓ ∈ R', cS / 4 * Z ^ (h - η) * W / log Z ^ 2 := by simp
          _ ≤ ∑ ℓ ∈ R', ((oddRowColumns Z θ U B ℓ (bad ℓ)).card : ℝ) := sum_le_sum hcolumns
          _ ≤ _ := hsum
      have hcut : κ * cG * Z ^ (v i / 2 + h - η) ≤ F * log Z ^ 3 * (partCount 1 X : ℝ) := by
        have htotal' := (div_le_iff₀ (pow_pos hlog 3)).mp htotal
        calc
          _ = κ * Z ^ (h - η) * (cG * Z ^ (v i / 2)) := by
            rw [show v i / 2 + h - η = (h - η) + v i / 2 by ring, rpow_add hZ₀]
            ring
          _ ≤ κ * Z ^ (h - η) * (P * W / √(P / B)) :=
            mul_le_mul_of_nonneg_left hpref (by positivity)
          _ = (κ * Z ^ (h - η) * (P * W)) / √(P / B) := by ring
          _ ≤ (D * (partCount 1 X : ℝ) * log Z ^ 3) / √(P / B) :=
            div_le_div_of_nonneg_right htotal' hsqrt.le
          _ = _ := by dsimp [D]; field_simp
      apply le_of_mul_le_mul_left ?_ (mul_pos hF (pow_pos hlog 3))
      calc
        _ ≤ (κ * cG * Z ^ (ξ - η)) * Z ^ (v i / 2 + h - ξ) :=
          mul_le_mul_of_nonneg_right hlogLoss (by positivity)
        _ = κ * cG * Z ^ (v i / 2 + h - η) := by
          rw [mul_assoc, ← rpow_add hZ₀]
          congr 2
          ring
        _ ≤ _ := hcut
    have heventual : ∀ᶠ Z : ℝ in atTop, (partCount 1 Z : ℝ) < Z ^ (ρ - ε) →
        ∃ i : Fin (m + 1),
          Z ^ (v i / 2 + gridOddHeight ρ v i - ξ) ≤ (partCount 1 (Z ^ v i) : ℝ) := by
      -- Take the maximum cutoff over the fixed finite list before the stopping index is chosen.
      filter_upwards [hstop, Filter.eventually_all.mpr hfixed] with Z hstopZ hfixedZ hinput
      obtain ⟨i, R, hR, hcard, hstopping⟩ := hstopZ hinput
      exact ⟨i, hfixedZ i R hR hcard hstopping⟩
    obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 : ℝ)).and heventual)
    exact ⟨Z₀, by linarith [(hZ₀ Z₀ le_rfl).1], fun Z hZ ↦ (hZ₀ Z hZ).2⟩

end PartitionParityEtaPowers
