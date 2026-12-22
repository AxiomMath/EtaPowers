/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Rows.HitExists
import PartitionParityEtaPowers.Rows.HitFiber
import PartitionParityEtaPowers.Rows.Objects
import PartitionParityEtaPowers.Rows.SeedScale
import PartitionParityEtaPowers.Rows.SignedSupply
import PartitionParityEtaPowers.Rows.TupleSupply
import PartitionParityEtaPowers.Rows.VarySeed
import PartitionParityEtaPowers.Rows.Window
import PartitionParityEtaPowers.ShiftObjects

/-!
# Row Inputs

The statement of manuscript result `lem:manyinputs` and the transfer from a fixed
seed class to the uniform input lower bound.
-/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers

open Filter

private noncomputable def rowInputFinset (D : LocalData) (k : ℕ) (U : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊U⌋₊ + 1)).filter fun t ↦
    RowInputIndex D t ∧ shiftDivisorSum D.F k t = 1

private theorem mem_rowInputFinset {D : LocalData} {k t : ℕ} {U : ℝ} (hU : 0 ≤ U) :
    t ∈ rowInputFinset D k U ↔
      (t : ℝ) ≤ U ∧ RowInputIndex D t ∧ shiftDivisorSum D.F k t = 1 := by
  classical
  simp [rowInputFinset, Nat.le_floor_iff hU]

private theorem card_rowInputFinset (D : LocalData) (k : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    (rowInputFinset D k U).card = rowInputCount D k U := by
  rw [rowInputCount, countUpTo, ← Set.ncard_coe_finset]
  congr 1
  ext t
  exact mem_rowInputFinset hU

private theorem row_mem_dyadic {F : ℕ → Prop} {V : ℝ} {p : ℕ} (hp : p ∈ dyadicPrimes F V) :
    p.Prime ∧ V ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * V ∧ F p := by
  classical
  obtain ⟨hi, hF⟩ := Finset.mem_filter.mp (show p ∈ (shiftIntervalPrimes V).filter F from hp)
  obtain ⟨hi', hp'⟩ := Finset.mem_filter.mp hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi'
  exact ⟨hp', Nat.ceil_le.mp hlo, (Nat.le_floor_iff' hp'.ne_zero).mp hhi, hF⟩

private theorem dyadic_subset_interval (F : ℕ → Prop) (V : ℝ) :
    dyadicPrimes F V ⊆ shiftIntervalPrimes V := by
  classical
  exact Finset.filter_subset _ _

/-- Both cutoff restrictions are uniform in the allowed choice of `δ`. Used in `lem:manyinputs`. -/
private theorem row_auxiliary_separated {x c₀ C₂ : ℝ} (hx : 1 / 4 < x) (hx' : x < 1 / 2)
    (hc₀ : 0 < c₀) (H : ℝ) :
    ∀ᶠ Z : ℝ in atTop, 1 < Z ∧ ∀ δ : ℝ, (Real.log Z) ^ (-C₂) ≤ δ → δ ≤ 1 →
      let P := rowPrimeScale Z x
      let Q := c₀ * Real.sqrt (δ * Z) / P
      H < Q ∧ 2 * Q < P := by
  let B : ℝ := max H 1 + 1
  have hHB : H < B := (le_max_left H 1).trans_lt (lt_add_one _)
  have hB : 0 < B := by have := le_max_right H (1 : ℝ); dsimp [B]; linarith
  have hg : 0 < 2 * x - 1 / 2 := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (isLittleO_log_rpow_rpow_atTop (C₂ / 2) (sub_pos.mpr hx')).def (div_pos hc₀ hB),
    (tendsto_rpow_atTop hg).eventually_gt_atTop (2 * c₀)] with Z hZ hlo hhi
  have hZpos : 0 < Z := zero_lt_one.trans hZ
  have hlog := Real.log_pos hZ
  have hl : Real.log Z ^ (C₂ / 2) ≤ c₀ / B * Z ^ (1 / 2 - x) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog.le _),
      abs_of_nonneg (Real.rpow_nonneg hZpos.le _)] using hlo
  refine ⟨hZ, fun δ hδ hδ' ↦ ?_⟩
  have hδpos : 0 < δ := (Real.rpow_pos_of_pos hlog _).trans_le hδ
  let Q := c₀ * Real.sqrt (δ * Z) / rowPrimeScale Z x
  change H < Q ∧ 2 * Q < Z ^ x
  have hQ : Q = (c₀ * Z ^ (1 / 2 - x)) * Real.sqrt δ := by
    dsimp [Q, rowPrimeScale]
    rw [Real.sqrt_mul hδpos.le, Real.sqrt_eq_rpow Z, Real.rpow_sub hZpos]
    ring
  have hloQ : c₀ * Z ^ (1 / 2 - x) / Real.log Z ^ (C₂ / 2) ≤ Q := by
    rw [hQ, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ = Real.sqrt (Real.log Z ^ (-C₂)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlog.le,
          show -C₂ * (1 / 2) = -(C₂ / 2) by ring, Real.rpow_neg hlog.le]
      _ ≤ _ := Real.sqrt_le_sqrt hδ
  have hBQ : B ≤ Q := by
    apply le_trans ((le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).2 ?_) hloQ
    calc
      B * Real.log Z ^ (C₂ / 2) ≤ B * (c₀ / B * Z ^ (1 / 2 - x)) := by gcongr
      _ = c₀ * Z ^ (1 / 2 - x) := by field_simp
  refine ⟨hHB.trans_le hBQ, ?_⟩
  calc
    2 * Q ≤ 2 * (c₀ * Z ^ (1 / 2 - x)) := by
      rw [hQ]
      have hs : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ'
      nlinarith only [mul_nonneg (show 0 ≤ c₀ * Z ^ (1 / 2 - x) by positivity) (sub_nonneg.mpr hs)]
    _ = (2 * c₀) * Z ^ (1 / 2 - x) := by ring
    _ < Z ^ (2 * x - 1 / 2) * Z ^ (1 / 2 - x) := mul_lt_mul_of_pos_right hhi (by positivity)
    _ = Z ^ x := by rw [← Real.rpow_add hZpos, show (2 * x - 1 / 2) + (1 / 2 - x) = x by ring]

private theorem exists_small_auxiliary_factor {w : ℝ} (hw : 0 ≤ w) :
    ∃ c₀ > (0 : ℝ), w * c₀ ^ 2 ≤ 1 := by
  let c₀ := (Real.sqrt (w + 1))⁻¹
  have hw₁ : 0 < w + 1 := by linarith
  refine ⟨c₀, by dsimp [c₀]; positivity, ?_⟩
  dsimp only [c₀]
  rw [inv_pow, Real.sq_sqrt hw₁.le, ← div_eq_mul_inv]
  exact (div_le_one hw₁).2 (by linarith)

private theorem row_ref_coprime_six {p : ℕ} (hp : p.Prime) (hp' : 3 < p) : p.Coprime 6 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h) with h | h
  · exact (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) h)
  · exact hp'.not_ge (Nat.le_of_dvd (by decide) h)

/-- With the reference row class fixed, count tuples through one chosen hit per tuple.
Used in `lem:manyinputs`. -/
private theorem uniformAt_of_seeds (hmod : Inputs.LevelNineModularity)
    (hhecke : Inputs.UnramifiedWeightZeroHecke)
    (hmonsky : Inputs.EtaMonskyDegreeBound) (hpv : Inputs.PolyaVinogradov)
    (D : LocalData) (K : ℝ) (hD : D.RowAdmissible K) (R : RowPrimeClass D)
    (hseeds : R.HasSeeds) (hmatch : R.MatchesHecke) (haux : HasDyadicPrimeSupply R.SquareClassPrime)
    (x : ℝ) (hx : 1 / 4 < x) (hx' : x < 1 / 2) : Rows.UniformAt D K R x := by
  classical
  have hK : 1 ≤ K := hD.elim And.right (fun h ↦ h.2.2.ge)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨aa, bb, N, hseed, hvar⟩ := Rows.vary_seed hmonsky D K hD R hmatch hseeds
  let a := aa 1
  let b := bb 1
  obtain ⟨ha, hb, haM, hbM, haGrade, hbGrade⟩ := hseed 1
  have hunit : (D.g * R.alpha ^ ((1 : Fin 2).val + 1)).Coprime 6 :=
    D.unit_grade.mul_left ((row_ref_coprime_six R.alpha_prime.1 R.alpha_prime.2).pow_left _)
  have ha6 : a.Coprime 6 := (haGrade.of_dvd (by decide : 6 ∣ 24)).gcd_eq.trans
    ((by decide : (5 : ℕ).Coprime 6).mul_left hunit)
  have hb6 : b.Coprime 6 := (hbGrade.of_dvd (by decide : 6 ∣ 24)).gcd_eq.trans
    ((by decide : (11 : ℕ).Coprime 6).mul_left hunit)
  let J : ℝ := shiftBound D.F D.S
  obtain ⟨c₀, hc₀, hsmall⟩ := exists_small_auxiliary_factor
    (show 0 ≤ 32 * K * (a : ℝ) * b * J by dsimp [J]; positivity)
  intro κ C₂ hκ hC₂
  obtain ⟨c, hc, Z₁, hZ₁, hsupply⟩ := Rows.tuple_supply hpv D K hD R haux
    a b ha hb x c₀ κ C₂ hx hx' hc₀ hκ hC₂
  obtain ⟨C, hC, Z₂, _, hfiber⟩ := Rows.card_hit_fiber_le a b R.L ha hb
    ((by decide : 0 < 16).trans_le R.large_scale) (shiftSet D.F D.S) c₀ C₂ x hc₀ hC₂ hx hx'
  obtain ⟨_, _, _, _, V₀, _, _⟩ := haux
  let H := max (max (max (a : ℝ) b) 3) (max (N : ℝ) V₀)
  obtain ⟨Z₃, hZ₃⟩ := eventually_atTop.mp (row_auxiliary_separated (C₂ := C₂) hx hx' hc₀ H)
  refine ⟨c / C, div_pos hc hC, max Z₃ (max Z₁ Z₂), hZ₁.trans_le
    ((le_max_left Z₁ Z₂).trans (le_max_right Z₃ _)), ?_⟩
  intro Z hZ δ hδ hδ' A hA hcard
  let P := rowPrimeScale Z x
  let Q := c₀ * Real.sqrt (δ * Z) / P
  let T := dyadicPrimes R.SquareClassPrime Q
  let U := δ * rowInputScale K Z x
  let E := Rows.tuples A T (shiftSet D.F D.S) a b
  have hZ₁' := (le_max_left Z₁ Z₂).trans ((le_max_right Z₃ _).trans hZ)
  have hZ₂' := (le_max_right Z₁ Z₂).trans ((le_max_right Z₃ _).trans hZ)
  obtain ⟨hZgt, hscale⟩ := hZ₃ Z ((le_max_left Z₃ _).trans hZ)
  obtain ⟨hHQ, hPQ⟩ := hscale δ hδ hδ'
  change H < Q at hHQ
  change 2 * Q < P at hPQ
  have hNQ : (N : ℝ) < Q := ((le_max_left _ _).trans (le_max_right _ _) : (N : ℝ) ≤ H).trans_lt hHQ
  have habQ : max (max (a : ℝ) b) 3 < Q := (le_max_left _ _).trans_lt hHQ
  have hQpos : 0 < Q := (by positivity : (0 : ℝ) ≤ N).trans_lt hNQ
  have hZpos : 0 < Z := zero_lt_one.trans hZgt
  have hP : 0 < P := Real.rpow_pos_of_pos hZpos x
  have hP₁ : 1 ≤ P := Real.one_le_rpow hZgt.le (by linarith)
  have hδpos : 0 < δ := (Real.rpow_pos_of_pos (Real.log_pos hZgt) _).trans_le hδ
  have hY : 0 < δ * Z := mul_pos hδpos hZpos
  have hden : 1 ≤ 4 * K * P := one_le_mul_of_one_le_of_one_le (by linarith) hP₁
  have hU : 0 ≤ U := by dsimp [U, rowInputScale]; positivity
  have hUZ : U ≤ Z := calc
    U = (δ * Z) / (4 * K * P) := by dsimp [U, rowInputScale, P]; ring
    _ ≤ δ * Z := div_le_self hY.le hden
    _ ≤ Z := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ' hZpos.le
  have hcut : 8 * (a : ℝ) * b * J * P * Q ^ 2 ≤ U := by
    have hPQQ : P * Q ^ 2 = c₀ ^ 2 * (δ * Z) / P := by
      dsimp only [Q]
      rw [div_pow, mul_pow, Real.sq_sqrt hY.le]
      field_simp
    calc
      _ = (8 * (a : ℝ) * b * J) * (P * Q ^ 2) := by ring
      _ = (32 * K * (a : ℝ) * b * J * c₀ ^ 2) * U := by
        rw [hPQQ]
        change _ = _ * (δ * (Z / (4 * K * P)))
        field_simp
        ring
      _ ≤ 1 * U := mul_le_mul_of_nonneg_right hsmall hU
      _ = U := one_mul U
  let B := A.sigma fun k ↦ rowInputFinset D k U
  have hB : B.card = ∑ k ∈ A, rowInputCount D k U := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ card_rowInputFinset D k hU
  -- The auxiliary interval is strictly below the row interval, so both varied indices
  -- are products of distinct primes. The two row primes themselves may coincide.
  have hout (z : (ℕ × ℕ) × (ℕ × ℕ)) (hz : z ∈ E) :
      ∃ p ∈ B, Rows.Hits z p.1 p.2 R.L a b (shiftSet D.F D.S) := by
    have hprod : z ∈ (A ×ˢ A) ×ˢ (T ×ˢ T) := (Finset.mem_filter.mp hz).1
    obtain ⟨⟨hlA, hl'A⟩, hrT, hr'T⟩ := by simpa only [Finset.mem_product] using hprod
    obtain ⟨hl, hlP, _, hlrow⟩ := row_mem_dyadic (hA hlA)
    obtain ⟨hl', hl'P, _, hl'row⟩ := row_mem_dyadic (hA hl'A)
    obtain ⟨hr, hrQ, hru, hrsq⟩ := row_mem_dyadic hrT
    obtain ⟨hr', hr'Q, hr'u, hr'sq⟩ := row_mem_dyadic hr'T
    have hlt₁ : (z.2.1 : ℝ) < (z.1.1 : ℝ) := hru.trans_lt (hPQ.trans_le hlP)
    have hlt₂ : (z.2.2 : ℝ) < (z.1.2 : ℝ) := hr'u.trans_lt (hPQ.trans_le hl'P)
    have hn₁ : N < z.1.1 := by exact_mod_cast hNQ.trans (by linarith : Q < (z.1.1 : ℝ))
    have hn₂ : N < z.1.2 := by exact_mod_cast hNQ.trans (by linarith : Q < (z.1.2 : ℝ))
    have hn₃ : N < z.2.1 := by exact_mod_cast hNQ.trans_le hrQ
    have hn₄ : N < z.2.2 := by exact_mod_cast hNQ.trans_le hr'Q
    have hne₁ : z.1.1 ≠ z.2.1 := by exact_mod_cast hlt₁.ne'
    have hne₂ : z.1.2 ≠ z.2.2 := by exact_mod_cast hlt₂.ne'
    have hentry := (hvar _ _ hl hl' hlrow hl'row hn₁ hn₂).2 _ _ hr hr' hrsq hr'sq hn₃ hn₄ hne₁ hne₂
    obtain ⟨k, hk, t, ht, ht₁, htle, hhit⟩ := Rows.exists_hit hmod hhecke D K hD R hmatch
      a b ha hb haM hbM ha6 hb6 P Q hPQ habQ A T hA (fun _ h ↦ h) z hz hentry
    exact ⟨⟨k, t⟩, Finset.mem_sigma.mpr ⟨hk, (mem_rowInputFinset hU).mpr
      ⟨htle.trans hcut, ht, ht₁⟩⟩, hhit⟩
  let f (z : (ℕ × ℕ) × (ℕ × ℕ)) : Σ _ : ℕ, ℕ :=
    if hz : z ∈ E then (hout z hz).choose else ⟨0, 0⟩
  have hf (z : (ℕ × ℕ) × (ℕ × ℕ)) (hz : z ∈ E) :
      f z ∈ B ∧ Rows.Hits z (f z).1 (f z).2 R.L a b (shiftSet D.F D.S) := by
    simpa only [f, dite_eq_left hz] using (hout z hz).choose_spec
  have hfib (p : Σ _ : ℕ, ℕ) (hp : p ∈ B) :
      ((E.filter fun z ↦ f z = p).card : ℝ) ≤ C * (δ * Z) ^ (1 / 4 : ℝ) := by
    have hsub : (E.filter fun z ↦ f z = p) ⊆
        ((A ×ˢ A) ×ˢ (T ×ˢ T)).filter
          (fun z ↦ Rows.Hits z p.1 p.2 R.L a b (shiftSet D.F D.S)) := by
      intro z hz
      obtain ⟨hzE, heq⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzE).1, heq ▸ (hf z hzE).2⟩
    obtain ⟨htU, ht, _⟩ := (mem_rowInputFinset hU).mp (Finset.mem_sigma.mp hp).2
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (hfiber Z hZ₂' δ hδ hδ' A T (hA.trans (dyadic_subset_interval _ _))
        (dyadic_subset_interval _ _) p.1 p.2 ht.1 (htU.trans hUZ))
  have hcount : (E.card : ℝ) ≤ (B.card : ℝ) * (C * (δ * Z) ^ (1 / 4 : ℝ)) := calc
    _ = ∑ p ∈ B, ((E.filter fun z ↦ f z = p).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := f) (s := E) (t := B)
        (fun z hz ↦ (hf z hz).1)
    _ ≤ ∑ _p ∈ B, C * (δ * Z) ^ (1 / 4 : ℝ) := Finset.sum_le_sum hfib
    _ = _ := by simp
  have htup : c * (δ * Z) / (Real.log Z) ^ 4 ≤ (E.card : ℝ) :=
    hsupply Z hZ₁' δ hδ hδ' A hA hcard
  rw [← hB]
  apply le_of_mul_le_mul_right _ (show 0 < C * (δ * Z) ^ (1 / 4 : ℝ) by positivity)
  calc
    _ = c / C * ((δ * Z) ^ (3 / 4 : ℝ) * (δ * Z) ^ (1 / 4 : ℝ)) * C / (Real.log Z) ^ 4 := by
      ring
    _ = c * (δ * Z) / (Real.log Z) ^ 4 := by
      rw [← Real.rpow_add hY, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
      field_simp
    _ ≤ _ := htup.trans hcount

/-- `lem:manyinputs`: the Frobenius class of a fixed seed supplies the row primes
and auxiliary primes. The lower bound is uniform over the selected subsets with
at least `κ P / log Z` rows and the admissible cutoff factors. -/
@[blueprint "lem_manyinputs"]
theorem exists_rowPrimeClass_with_input_lower_bound
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (D : LocalData) (K : ℝ) (hD : D.RowAdmissible K) :
    ∃ R : RowPrimeClass D, R.HasSeeds ∧ R.MatchesHecke ∧
      HasDyadicPrimeSupply R.RowPrime ∧ HasDyadicPrimeSupply R.SquareClassPrime ∧
      ∀ x : ℝ, 1 / 4 < x → x < 1 / 2 →
        ∀ κ C₂ : ℝ, 0 < κ → 0 < C₂ →
          ∃ c > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
            ∀ δ : ℝ, (Real.log Z) ^ (-C₂) ≤ δ → δ ≤ 1 →
              ∀ A : Finset ℕ, A ⊆ dyadicPrimes R.RowPrime (rowPrimeScale Z x) →
                κ * rowPrimeScale Z x / Real.log Z ≤ (A.card : ℝ) →
                  c * δ ^ (3 / 4 : ℝ) * Z ^ (3 / 4 : ℝ) / (Real.log Z) ^ 4 ≤
                    ((∑ ℓ ∈ A, rowInputCount D ℓ (δ * rowInputScale K Z x) : ℕ) : ℝ) := by
  obtain ⟨α, L, hp, hp₃, hg, hu, hl, hfour, hs⟩ := Rows.exists_seed_scale hLevelNineModularity
    hGammaOneIntegralTransport hGammaOneSturmModTwo D K hD
  obtain ⟨R, hL, hα, hmatch⟩ := Rows.exists_matching_window hCmmEtaTrace D L α hfour hl hp hp₃ hg hu
  have hseeds : R.HasSeeds := by simpa only [RowPrimeClass.HasSeeds, hL, hα] using hs
  have hrow : HasDyadicPrimeSupply R.RowPrime := Rows.signed_dyadic_prime_supply R D.sigma D.signs
  have haux : HasDyadicPrimeSupply R.SquareClassPrime :=
    Rows.signed_dyadic_prime_supply R (fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl)
  refine ⟨R, hseeds, hmatch, hrow, haux, fun x hx hx' ↦ (Rows.uniformAt_iff_factored D K R x).mp
    (uniformAt_of_seeds hLevelNineModularity hUnramifiedWeightZeroHecke hMonskyDegreeBound
      hPolyaVinogradov D K hD R hseeds hmatch haux x hx hx')⟩

end PartitionParityEtaPowers
