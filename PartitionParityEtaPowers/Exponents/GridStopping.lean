/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.OrderClosed
public import PartitionParityEtaPowers.Counts
import PartitionParityEtaPowers.Exponents.EntryScarcity
import PartitionParityEtaPowers.Exponents.OrdinaryComparison
public import PartitionParityEtaPowers.Exponents.RowEntries
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
import PartitionParityEtaPowers.Objectives.RowInputs
public import PartitionParityEtaPowers.RowObjects
import PartitionParityEtaPowers.ShiftObjects

/-! # Many rows stop at one common prescribed scale -/

public section

open Filter Real

namespace PartitionParityEtaPowers.Exponents

private theorem rpow_eventually_lt_div_log_pow {a b c : ℝ} (hab : a < b) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ Z : ℝ in atTop, Z ^ a < c * Z ^ b / log Z ^ k := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hab)).def (half_pos hc)
  filter_upwards [eventually_gt_atTop (1 : ℝ), h] with Z hZ hpow
  have hZ₀ := zero_lt_one.trans hZ
  have hlog := log_pos hZ
  have hpow' : log Z ^ k ≤ (c / 2) * Z ^ (b - a) := by
    simpa only [Real.norm_eq_abs, rpow_natCast, abs_of_nonneg (pow_nonneg hlog.le _),
      abs_of_nonneg (rpow_nonneg hZ₀.le _)] using hpow
  apply (lt_div_iff₀ (pow_pos hlog _)).mpr
  calc
    _ ≤ Z ^ a * ((c / 2) * Z ^ (b - a)) := mul_le_mul_of_nonneg_left hpow' (by positivity)
    _ = (c / 2) * Z ^ b := by rw [mul_left_comm, ← rpow_add hZ₀, show a + (b - a) = b by ring]
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)

private theorem selectedRows_subset_ordinary {R : RowPrimeClass ordinaryComparison}
    (hR : R.MatchesHecke) (Z x : ℝ) :
    dyadicPrimes R.RowPrime (rowPrimeScale Z x) ⊆ ordinaryRowPrimes Z x := by
  classical
  intro ℓ hℓ
  simp only [ordinaryRowPrimes, dyadicPrimes, Finset.mem_filter] at hℓ ⊢
  have hp := hℓ.1
  simp only [shiftIntervalPrimes, Finset.mem_filter] at hp
  have hgrade := (hR ℓ hp.2 hℓ.2.1 hℓ.2.2.1).1.trans R.alpha_grade
  exact ⟨hℓ.1, hgrade⟩

private theorem ordinaryRows_card_le (Z x : ℝ) (hP : 0 ≤ rowPrimeScale Z x) :
    ((ordinaryRowPrimes Z x).card : ℝ) ≤ 2 * rowPrimeScale Z x := by
  have hsub : ordinaryRowPrimes Z x ⊆ Finset.Icc 1 ⌊2 * rowPrimeScale Z x⌋₊ := by
    intro ℓ hℓ
    simp only [ordinaryRowPrimes, dyadicPrimes, shiftIntervalPrimes, Finset.mem_filter,
      Finset.mem_Icc] at hℓ
    exact Finset.mem_Icc.mpr ⟨hℓ.1.2.pos, hℓ.1.1.2⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

private theorem eventually_upper_scarcity {ρ ε η C κ : ℝ} (hε : η < ε)
    (hηx : η < 2 * (ρ - 1 / 2) - 1 / 2) (hC : 0 < C) (hκ : 0 < κ) :
    ∀ᶠ Z : ℝ in atTop,
      C * (Z ^ (ρ - ε) + rowInputScale 1 Z (ρ - 1 / 2)) <
        (κ * rowPrimeScale Z (ρ - 1 / 2) / log Z) * Z ^ (1 / 2 - η) := by
  let x := ρ - 1 / 2
  have h₁ := rpow_eventually_lt_div_log_pow (a := ρ - ε) (b := ρ - η)
    (c := κ / (2 * C)) (by linarith) (by positivity) 1
  have h₂ := rpow_eventually_lt_div_log_pow (a := 1 - x) (b := ρ - η)
    (c := κ / (2 * C)) (by dsimp [x]; linarith) (by positivity) 1
  filter_upwards [eventually_gt_atTop (1 : ℝ), h₁, h₂] with Z hZ h₁ h₂
  have hZ₀ := zero_lt_one.trans hZ
  have hS : rowInputScale 1 Z x ≤ Z ^ (1 - x) := by
    rw [rowInputScale, mul_one, rowPrimeScale, rpow_sub hZ₀ 1 x, rpow_one]
    apply div_le_div_of_nonneg_left hZ₀.le (by positivity)
    linarith [rpow_pos_of_pos hZ₀ x]
  rw [pow_one] at h₁ h₂
  change C * (Z ^ (ρ - ε) + rowInputScale 1 Z x) <
    (κ * Z ^ x / log Z) * Z ^ (1 / 2 - η)
  calc
    _ < C * (κ / (2 * C) * Z ^ (ρ - η) / log Z + κ / (2 * C) * Z ^ (ρ - η) / log Z) :=
      mul_lt_mul_of_pos_left (add_lt_add h₁ (hS.trans_lt h₂)) hC
    _ = _ := by
      rw [show ρ - η = x + (1 / 2 - η) by dsimp [x]; ring, rpow_add hZ₀]
      field_simp
      ring

private theorem eventually_lower_mass {ρ η c δ : ℝ} (hη : 0 < η) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ Z : ℝ in atTop,
      (2 * rowPrimeScale Z (ρ - 1 / 2)) * Z ^ (5 / 4 - ρ - η) <
        c * δ ^ (3 / 4 : ℝ) * Z ^ (3 / 4 : ℝ) / log Z ^ 4 := by
  have h := rpow_eventually_lt_div_log_pow (a := 3 / 4 - η) (b := 3 / 4)
    (c := c * δ ^ (3 / 4 : ℝ) / 2) (by linarith) (by positivity) 4
  filter_upwards [eventually_gt_atTop (1 : ℝ), h] with Z hZ h
  rw [mul_assoc, rowPrimeScale, ← rpow_add (zero_lt_one.trans hZ),
    show ρ - 1 / 2 + (5 / 4 - ρ - η) = 3 / 4 - η by ring]
  calc
    _ < 2 * (c * δ ^ (3 / 4 : ℝ) / 2 * Z ^ (3 / 4 : ℝ) / log Z ^ 4) := by gcongr
    _ = _ := by ring

/-- At the first cutoff passing the upper test, failure of the lower test would make
its predecessor pass the upper test, except at the bottom where the test is given.
Used in `lem:grid`. -/
private theorem exists_stopping_index {m : ℕ} {Z S ρ η : ℝ} (v : Fin (m + 1) → ℝ)
    (hend : v (Fin.last m) = 2 * ρ) (E : ℝ → ℕ)
    (htop : (E S : ℝ) ≤ Z ^ (1 / 2 - η))
    (hbottom : Z ^ (5 / 4 - ρ - η) ≤ (E (((4 : ℝ) ^ (m + 1))⁻¹ * S) : ℝ)) :
    ∃ i : Fin (m + 1),
      let U := S / (4 : ℝ) ^ (m - i.val)
      (E U : ℝ) ≤ Z ^ (gridHeight ρ (v i) - η) ∧
        Z ^ (gridOddHeight ρ v i - η) ≤ (E (U / 4) : ℝ) := by
  classical
  let U (i : Fin (m + 1)) := S / (4 : ℝ) ^ (m - i.val)
  let good (i : Fin (m + 1)) := (E (U i) : ℝ) ≤ Z ^ (gridHeight ρ (v i) - η)
  have htop' : good (Fin.last m) := by
    simpa only [good, U, Fin.val_last, Nat.sub_self, pow_zero, div_one, hend,
      show gridHeight ρ (2 * ρ) = 1 / 2 by unfold gridHeight; ring] using htop
  let ok (k : ℕ) := ∃ i : Fin (m + 1), i.val = k ∧ good i
  have hex : ∃ k, ok k := ⟨m, Fin.last m, rfl, htop'⟩
  obtain ⟨i, hi, hui⟩ := Nat.find_spec hex
  refine ⟨i, hui, ?_⟩
  change Z ^ (gridOddHeight ρ v i - η) ≤ (E (U i / 4) : ℝ)
  by_cases hzero : i.val = 0
  · have hu : U i / 4 = ((4 : ℝ) ^ (m + 1))⁻¹ * S := by
      dsimp only [U]
      rw [hzero, Nat.sub_zero, div_div, pow_succ, div_eq_mul_inv, mul_comm]
    simpa only [gridOddHeight, hzero, ite_true, hu] using hbottom
  · by_contra! hfail
    let j : Fin (m + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hstep : U i / 4 = U j := by
      have hij : m - j.val = m - i.val + 1 := by
        change m - (i.val - 1) = m - i.val + 1
        have := i.isLt
        omega
      simp only [U, hij, pow_succ, div_div]
    have hprev : good j := by
      simpa only [good, gridOddHeight, hzero, ite_false, hstep] using hfail.le
    exact (Nat.find_min hex (by change i.val - 1 < Nat.find hex; omega)) ⟨j, rfl, hprev⟩

/-- Many rows stop at one common prescribed scale (`lem:grid`). The stopping step itself
uses only the final grid value, but the hypotheses retain the manuscript's grid constraints. -/
@[blueprint "lem_grid_stopping"]
theorem gridStopping
    (hMod : Inputs.LevelNineModularity)
    (hHecke : Inputs.UnramifiedWeightZeroHecke)
    (hTrans : Inputs.GammaOneIntegralTransport) (hSturm : Inputs.GammaOneSturmModTwo)
    (hDegree : Inputs.EtaMonskyDegreeBound) (hTrace : Inputs.HasCmmEtaTrace)
    (hPV : Inputs.PolyaVinogradov) (ρ ε η : ℝ) (hρ : 3 / 4 < ρ) (hρ' : ρ < 5 / 6)
    (_hε : 0 < ε) (hη : 0 < η) (hηε : η < ε) (hηx : η < 2 * (ρ - 1 / 2) - 1 / 2)
    {m : ℕ} (v : Fin (m + 1) → ℝ) (_hv : StrictMono v) (_hstart : 3 - 2 * ρ ≤ v 0)
    (hend : v (Fin.last m) = 2 * ρ) :
    ∃ c > (0 : ℝ), ∀ᶠ Z : ℝ in atTop, (partCount 1 Z : ℝ) < Z ^ (ρ - ε) →
      ∃ i : Fin (m + 1),
        let x := ρ - 1 / 2
        let U := rowInputScale 1 Z x / (4 : ℝ) ^ (m - i.val)
        ∃ R ⊆ ordinaryRowPrimes Z x, c * Z ^ x / Real.log Z ≤ (R.card : ℝ) ∧
          ∀ ℓ ∈ R, (ordinaryRowEntries ℓ 1 U : ℝ) ≤ Z ^ (gridHeight ρ (v i) - η) ∧
            Z ^ (gridOddHeight ρ v i - η) ≤ (ordinaryRowEntries ℓ 1 (U / 4) : ℝ) := by
  classical
  let x := ρ - 1 / 2
  have hx₁ : 1 / 4 < x := by dsimp [x]; linarith only [hρ]
  have hx₂ : x < 1 / 2 := by dsimp [x]; linarith
  have hx : 0 < x := by linarith
  have hOrd : ordinaryComparison.RowAdmissible 1 := Or.inr ⟨rfl, rfl, rfl⟩
  obtain ⟨Q, -, hQ, hSupply, -, hInputs⟩ := exists_rowPrimeClass_with_input_lower_bound
    hMod hHecke hTrans hSturm hDegree hTrace hPV ordinaryComparison 1 hOrd
  obtain ⟨c₀, hc₀, _, _, V₀, hV₀, hSupply⟩ := hSupply
  let κ := c₀ / 4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨c₁, hc₁, Z₀, hZ₀, hInputs⟩ := hInputs x hx₁ hx₂ κ 1 hκ zero_lt_one
  obtain ⟨C, hC, hscar⟩ := entryScarcity hMod hHecke x hx (by linarith)
  let δ := ((4 : ℝ) ^ (m + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp only [δ]
    exact (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
  have hδlog : ∀ᶠ Z : ℝ in atTop, (log Z) ^ (-(1 : ℝ)) ≤ δ := by
    have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_log_atTop
    exact (hlim.eventually_lt_const hδ).mono fun _ h ↦ h.le
  have hV : ∀ᶠ Z : ℝ in atTop, V₀ ≤ rowPrimeScale Z x :=
    (tendsto_rpow_atTop hx).eventually_ge_atTop V₀
  let c := (c₀ / 2) / (m + 1 : ℕ)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop Z₀, hV, hδlog, hscar,
    eventually_upper_scarcity hηε hηx hC hκ, eventually_lower_mass (ρ := ρ) hη hc₁ hδ]
    with Z hZ hV hδlog hscar hUpper hLower hNZ
  let P := rowPrimeScale Z x
  let S := rowInputScale 1 Z x
  let A := dyadicPrimes Q.RowPrime P
  have hZpos := zero_lt_one.trans (hZ₀.trans_le hZ)
  have hP : 0 < P := rpow_pos_of_pos hZpos _
  have hS : 0 ≤ S := by
    simpa only [S, rowInputScale, mul_one] using div_nonneg hZpos.le (show 0 ≤ 4 * P by positivity)
  have hlog := log_pos (hZ₀.trans_le hZ)
  have hlogP := log_pos (hV₀.trans_le hV)
  have hA : A ⊆ ordinaryRowPrimes Z x := selectedRows_subset_ordinary hQ Z x
  have hsize : c₀ * P / log Z ≤ (A.card : ℝ) := by
    apply (div_le_div_of_nonneg_left (by positivity) hlogP ?_).trans (hSupply P hV).1
    rw [show log P = x * log Z from log_rpow (by linarith) _]
    exact mul_le_of_le_one_left hlog.le (by linarith)
  let B := A.filter fun ℓ ↦ Z ^ (1 / 2 - η) < (ordinaryRowEntries ℓ 1 S : ℝ)
  let D := A.filter fun ℓ ↦ (ordinaryRowEntries ℓ 1 (δ * S) : ℝ) < Z ^ (5 / 4 - ρ - η)
  let G := A.filter fun ℓ ↦ (ordinaryRowEntries ℓ 1 S : ℝ) ≤ Z ^ (1 / 2 - η) ∧
    Z ^ (5 / 4 - ρ - η) ≤ (ordinaryRowEntries ℓ 1 (δ * S) : ℝ)
  -- The scarcity estimate bounds the number of rows that exceed the top test.
  have hB : (B.card : ℝ) < κ * P / log Z := by
    by_contra! hBsize
    apply hUpper.not_ge
    calc
      _ ≤ (B.card : ℝ) * Z ^ (1 / 2 - η) :=
        mul_le_mul_of_nonneg_right hBsize (rpow_nonneg hZpos.le _)
      _ = ∑ ℓ ∈ B, Z ^ (1 / 2 - η) := by simp
      _ ≤ ∑ ℓ ∈ B, (ordinaryRowEntries ℓ 1 S : ℝ) :=
        Finset.sum_le_sum fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.le
      _ ≤ ∑ ℓ ∈ ordinaryRowPrimes Z x, (ordinaryRowEntries ℓ 1 S : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hA)
          fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ C * ((partCount 1 Z : ℝ) + S) := hscar.1 1
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hNZ.le S) hC.le
  -- The supply lower bound applied to the bottom-test failures would exceed their total mass.
  have hD : (D.card : ℝ) < κ * P / log Z := by
    by_contra! hDsize
    have hDS : δ * S ≤ S := mul_le_of_le_one_left hS hδ₁
    have hmass := hInputs Z hZ δ hδlog hδ₁ D (Finset.filter_subset _ _) hDsize
    rw [Nat.cast_sum] at hmass
    apply hLower.not_ge
    calc
      _ ≤ ∑ ℓ ∈ D, (rowInputCount ordinaryComparison ℓ (δ * S) : ℝ) := hmass
      _ = ∑ ℓ ∈ D, (ordinaryRowEntries ℓ 1 (δ * S) : ℝ) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        rw [(hscar.2 ℓ (hA (Finset.mem_filter.mp hℓ).1)).2 _ hDS]
      _ ≤ ∑ ℓ ∈ D, Z ^ (5 / 4 - ρ - η) :=
        Finset.sum_le_sum fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.le
      _ = (D.card : ℝ) * Z ^ (5 / 4 - ρ - η) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_card ((Finset.filter_subset _ _).trans hA))).trans
          (ordinaryRows_card_le Z x hP.le)) (rpow_nonneg hZpos.le _)
  have hcover : A ⊆ B ∪ D ∪ G := by
    intro ℓ hℓ
    by_cases hb : Z ^ (1 / 2 - η) < (ordinaryRowEntries ℓ 1 S : ℝ)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hℓ, hb⟩))))
    by_cases hd : (ordinaryRowEntries ℓ 1 (δ * S) : ℝ) < Z ^ (5 / 4 - ρ - η)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hℓ, hd⟩))))
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨hℓ, le_of_not_gt hb, le_of_not_gt hd⟩))
  have hG : c₀ / 2 * P / log Z ≤ (G.card : ℝ) := by
    have hcard : A.card ≤ B.card + D.card + G.card := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcard' : (A.card : ℝ) ≤ (B.card : ℝ) + (D.card : ℝ) + (G.card : ℝ) := by
      exact_mod_cast hcard
    have heq : c₀ / 2 * P / log Z + κ * P / log Z + κ * P / log Z = c₀ * P / log Z := by
      dsimp [κ]
      ring
    linarith only [hsize, hcard', hB, hD, heq]
  let test (ℓ : ℕ) (i : Fin (m + 1)) :=
    let U := S / (4 : ℝ) ^ (m - i.val)
    (ordinaryRowEntries ℓ 1 U : ℝ) ≤ Z ^ (gridHeight ρ (v i) - η) ∧
      Z ^ (gridOddHeight ρ v i - η) ≤ (ordinaryRowEntries ℓ 1 (U / 4) : ℝ)
  have hstop (ℓ : ℕ) : ∃ i : Fin (m + 1), ℓ ∈ G → test ℓ i := by
    by_cases hℓ : ℓ ∈ G
    · obtain ⟨i, hi⟩ := exists_stopping_index v hend (ordinaryRowEntries ℓ 1)
        (Finset.mem_filter.mp hℓ).2.1 (Finset.mem_filter.mp hℓ).2.2
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨0, fun h ↦ (hℓ h).elim⟩
  choose idx hidx using hstop
  have hfib : (Finset.univ : Finset (Fin (m + 1))).card • (c * P / log Z) ≤ (G.card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    convert hG using 1
    dsimp [c]
    field_simp
  obtain ⟨i, -, hi⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (f := idx)
    (fun _ _ ↦ Finset.mem_univ _) Finset.univ_nonempty hfib
  refine ⟨i, G.filter (fun ℓ ↦ idx ℓ = i), (Finset.filter_subset _ _).trans
    ((Finset.filter_subset _ _).trans hA), hi, ?_⟩
  intro ℓ hℓ
  obtain ⟨hℓG, hidxℓ⟩ := Finset.mem_filter.mp hℓ
  exact hidxℓ ▸ hidx ℓ hℓG

end PartitionParityEtaPowers.Exponents
