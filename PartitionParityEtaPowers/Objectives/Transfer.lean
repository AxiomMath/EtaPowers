/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.LinearAlgebra.Dual.Defs
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Effective
public import PartitionParityEtaPowers.Inputs.Hecke

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Hausdorff
import PartitionParityEtaPowers.Trace.Field.DyadicLi
import PartitionParityEtaPowers.Trace.Field.DyadicSampleTests
import PartitionParityEtaPowers.Trace.Field.EffectiveRelative
import PartitionParityEtaPowers.Trace.Field.JetDetection
import PartitionParityEtaPowers.Trace.Field.RelativeRatio
import PartitionParityEtaPowers.Trace.Probability.EtaHaarBridge
import PartitionParityEtaPowers.Trace.Probability.ExactPairMultiplicities

/-!
# Transfer

The statement of manuscript result `prop:transfer`.
-/

public section

noncomputable section

namespace PartitionParityEtaPowers

open Filter
open scoped BigOperators NumberField Topology

/-- The absolute degree-window constant in `prop:transfer`. -/
private def transferKappa : ℝ := (1700 * Real.log 2)⁻¹

/-- The common relative error before conditioning on the prime sample in `prop:transfer`. -/
private def transferError (A Y : ℝ) : ℝ := A * Real.log Y ^ 2 / Y ^ (17 / 800 : ℝ)

/-- The absolute constant in `prop:transfer` is positive. -/
private theorem transferKappa_pos : 0 < transferKappa :=
  inv_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- The completed detection fields in `prop:transfer` have degree at most `Y^(1/100)`. -/
private theorem transfer_detection_degree {Y : ℝ} (hY : 0 < Y) {k n : ℕ} (hk : 3 ≤ k)
    (hn : n ≤ 8 * 2 ^ (8 * (2 * etaL k) * (2 * etaL k + 1)))
    (haY : (↑(4 ^ k : ℕ) : ℝ) ≤ transferKappa * Real.log Y) :
    (n : ℝ) ≤ Y ^ (1 / 100 : ℝ) := by
  let a : ℕ := 4 ^ k
  let h : ℕ := 2 * etaL k
  have hpow : h = 2 ^ k := by
    change 2 * 2 ^ (k - 1) = 2 ^ k
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hsq : h ^ 2 = a := by rw [hpow, ← pow_mul, mul_comm k 2, pow_mul]; rfl
  have hh : 1 ≤ h := by rw [hpow]; exact Nat.succ_le_of_lt (pow_pos (by decide) _)
  have ha₀ : 3 ≤ a := by
    exact (show 3 ≤ 4 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  have he : 3 + 8 * h * (h + 1) ≤ 17 * a := by
    have hmul := Nat.mul_le_mul_left (8 * h) (show h + 1 ≤ 2 * h by omega)
    nlinarith only [hmul, hsq, ha₀]
  have hn' : n ≤ 2 ^ (17 * a) := by
    apply hn.trans
    change 2 ^ 3 * 2 ^ (8 * h * (h + 1)) ≤ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) he
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (a : ℝ) * (1700 * Real.log 2) ≤ Real.log Y := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hlog₂)).mp
    simpa only [transferKappa, inv_mul_eq_div] using haY
  calc
    (n : ℝ) ≤ (2 : ℝ) ^ (17 * a : ℕ) := by exact_mod_cast hn'
    _ ≤ Y ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hY, Nat.cast_mul, Nat.cast_ofNat]
      exact Real.exp_le_exp.mpr (by nlinarith only [hlog])

/-- The threshold in `prop:transfer` is chosen without using the degree, residue sets or event. -/
private theorem transfer_threshold (M : ℕ) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
      3 ≤ Y ∧ 6 * (M : ℝ) < Y ∧ (M : ℝ) ≤ Y ^ (99 / 100 : ℝ) ∧
      64 ≤ transferKappa * Real.log Y ∧ transferError A Y ≤ δ := by
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (64 / transferKappa)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).eventually_ge_atTop (M : ℝ)
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 17 / 800)).bound
    (div_pos hδ hA)
  have h : ∀ᶠ Y : ℝ in atTop,
      3 ≤ Y ∧ 6 * (M : ℝ) < Y ∧ (M : ℝ) ≤ Y ^ (99 / 100 : ℝ) ∧
      64 ≤ transferKappa * Real.log Y ∧ transferError A Y ≤ δ := by
    filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_gt_atTop (6 * (M : ℝ)),
      hpow, hlog, hsmall] with Y hY hM hYpow hYlog hYsmall
    have hp : 0 < Y ^ (17 / 800 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    refine ⟨hY, hM, hYpow, ?_, (div_le_iff₀ hp).mpr ?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ transferKappa_pos).mp hYlog
    · have hlog' : Real.log Y ^ 2 ≤ δ / A * Y ^ (17 / 800 : ℝ) := by
        simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log Y)),
          abs_of_pos hp] using hYsmall
      change A * Real.log Y ^ 2 ≤ _
      calc
        _ ≤ A * (δ / A * Y ^ (17 / 800 : ℝ)) := mul_le_mul_of_nonneg_left hlog' hA.le
        _ = _ := by rw [← mul_assoc, mul_comm A (δ / A), div_mul_cancel₀ δ hA.ne']
  obtain ⟨z, hz⟩ := eventually_atTop.mp h
  exact ⟨max 2 z, le_max_left _ _, fun Y hY ↦ hz Y ((le_max_right _ _).trans hY)⟩

/-- Widen the field-dependent error in `prop:transfer` to the window-independent bound. -/
private theorem transfer_widen_error {A β J Y n M : ℝ}
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hJ : 0 ≤ J) (hY : 0 < Y)
    (hn : n ≤ M * Y ^ (1 / 100 : ℝ)) :
    A * β * J * n * Y ^ (-(1 / 32) : ℝ) * Real.log Y ^ 2 ≤
      β * J * transferError (A * M) Y := by
  have hpow : Y ^ (1 / 100 : ℝ) * Y ^ (-(1 / 32) : ℝ) = (Y ^ (17 / 800 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hY, ← Real.rpow_neg hY.le]
    norm_num
  calc
    _ ≤ A * β * J * (M * Y ^ (1 / 100 : ℝ)) * Y ^ (-(1 / 32) : ℝ) * Real.log Y ^ 2 := by
      gcongr
    _ = β * J * (A * M * Real.log Y ^ 2 * (Y ^ (1 / 100 : ℝ) * Y ^ (-(1 / 32) : ℝ))) :=
      by ring
    _ = _ := by rw [hpow]; simp only [transferError, div_eq_mul_inv]

/-- The atomwise error estimate for product weights in `prop:transfer`, including zero masses. -/
private theorem transfer_pair_error {p₁ p₂ m₁ m₂ d : ℝ} (hp₂ : 0 ≤ p₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hd₀ : 0 ≤ d) (hd : d ≤ 1 / 4)
    (h₁ : |p₁ - m₁| ≤ 4 * d * m₁) (h₂ : |p₂ - m₂| ≤ 4 * d * m₂) :
    |p₁ * p₂ - m₁ * m₂| ≤ 12 * d * (m₁ * m₂) := by
  have hupper : p₂ ≤ (1 + 4 * d) * m₂ := by linarith [(abs_le.mp h₂).2]
  have hc : 8 * d + 16 * d ^ 2 ≤ 12 * d := by
    nlinarith only [mul_nonneg hd₀ (sub_nonneg.mpr hd)]
  calc
    _ = |(p₁ - m₁) * p₂ + m₁ * (p₂ - m₂)| := by congr 1; ring
    _ ≤ |p₁ - m₁| * p₂ + m₁ * |p₂ - m₂| := by
      simpa only [abs_mul, abs_of_nonneg hp₂, abs_of_nonneg hm₁] using
        abs_add_le ((p₁ - m₁) * p₂) (m₁ * (p₂ - m₂))
    _ ≤ (4 * d * m₁) * p₂ + m₁ * (4 * d * m₂) :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ hp₂) (mul_le_mul_of_nonneg_left h₂ hm₁)
    _ ≤ (4 * d * m₁) * ((1 + 4 * d) * m₂) + m₁ * (4 * d * m₂) := by
      gcongr
    _ = (8 * d + 16 * d ^ 2) * (m₁ * m₂) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hm₁ hm₂)

/-- The event probability in `prop:transfer` is the sum of the product weights of its atoms. -/
private theorem transfer_sample_sum {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (S T : Finset ℕ) (f : ℕ → Ω) (g : ℕ → Λ) (E : Set (Ω × Λ)) : by
    classical
    exact etaSampleProb (S ×ˢ T) (fun p ↦ (f p.1, g p.2) ∈ E) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ E),
        etaSampleProb S (fun p ↦ f p = v.1) * etaSampleProb T (fun p ↦ g p = v.2) := by
  classical
  have h := (Trace.exactPair_multiplicities S T f g
    (Finset.univ.filter (fun v ↦ v ∈ E)) (fun _ ↦ 0)).1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  unfold etaSampleProb
  rw [h, Finset.card_product, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [Nat.cast_mul, mul_div_mul_comm]

/-- `prop:transfer`: uniformly in the degree and event, the relative error between the two
independent short-interval prime evaluations and the product Haar law tends to zero. -/
@[blueprint "prop_transfer"]
theorem etaPrimeSample_relative_error_le
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hEffectiveChebotarev : Inputs.EffectiveChebotarev31Over32) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (M : ℕ), M.Coprime 6 → ∀ ε : ℝ, 0 < ε →
      ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
        ∀ B₅ B₁₁ : Finset (ZMod M)ˣ, B₅.Nonempty → B₁₁.Nonempty →
          let P₅ := etaPrimeSample Y 5 M B₅
          let P₁₁ := etaPrimeSample Y 11 M B₁₁
          P₅.Nonempty ∧ P₁₁.Nonempty ∧ ∀ k : ℕ, 3 ≤ k →
            let a : ℕ := 4 ^ k
            (a : ℝ) ≤ κ * Real.log Y →
            let U := etaTrunc a 5
            let V := etaTrunc a 11
            HasEtaHaarLaw 5 U ∧ HasEtaHaarLaw 11 V ∧
            ∀ E : Set (Module.Dual (ZMod 2) U × Module.Dual (ZMod 2) V),
              let m := etaHaarProductMean U V fun ψ φ ↦ Set.indicator E (fun _ ↦ (1 : ℝ)) (ψ, φ)
              |etaSampleProb (P₅ ×ˢ P₁₁) (fun pq ↦ (etaEval U pq.1, etaEval V pq.2) ∈ E) - m|
                ≤ ε * m := by
  classical
  obtain ⟨action⟩ := hMonskyHeckeAction
  obtain ⟨c⟩ := hCmmEtaTrace
  refine ⟨transferKappa, transferKappa_pos, ?_⟩
  intro M hM ε hε
  have hM₀ : M ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 0 6) hM
  let : NeZero M := ⟨hM₀⟩
  obtain ⟨C, hC, hEffect⟩ := Trace.effective_relative hEffectiveChebotarev
    (6 * M).primeFactors (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
  let δ : ℝ := min (1 / 4) (ε / 12)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by norm_num))
  obtain ⟨Y₀, hY₀, hthreshold⟩ := transfer_threshold M (A := C * (M : ℝ)) (δ := δ)
    (mul_pos hC (by exact_mod_cast Nat.pos_of_ne_zero hM₀)) hδ
  refine ⟨Y₀, hY₀, ?_⟩
  intro Y hYY₀ B₅ B₁₁ hB₅ hB₁₁
  obtain ⟨hY, hYM, hMpow, h64, hsmall⟩ := hthreshold Y hYY₀
  have hYpos : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  let d := transferError (C * (M : ℝ)) Y
  have hd₀ : 0 ≤ d := by unfold d transferError; positivity
  have hd : d ≤ 1 / 4 := hsmall.trans (min_le_left _ _)
  have hdε : 12 * d ≤ ε := by linarith [hsmall.trans (min_le_right _ _)]
  have hLi : 0 < Trace.dyadicLi Y := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg (show 2 * Trace.dyadicLi Y ≤ 0 by linarith) hlogY.le
    have hbound := Trace.le_twice_dyadicLi_mul_log (Y := Y) (by linarith)
    exact (not_lt_of_ge (hbound.trans h')) hYpos
  have hsingle (k : ℕ) (hk : 3 ≤ k) (ha : (↑(4 ^ k : ℕ) : ℝ) ≤ transferKappa * Real.log Y) :
      ∀ (b : ℕ), (b = 5 ∨ b = 11) → ∀ (B : Finset (ZMod M)ˣ), B.Nonempty →
        let W := etaTrunc (4 ^ k) b
        let P := etaPrimeSample Y b M B
        P.Nonempty ∧ HasEtaHaarLaw b W ∧ ∀ ψ : Module.Dual (ZMod 2) W,
          |etaSampleProb P (fun p ↦ etaEval W p = ψ) - etaHaarMass b W ψ| ≤
            4 * d * etaHaarMass b W ψ := by
    obtain ⟨K, Z, hZ, hK, hΦ⟩ := Trace.exists_bounded_detection_field action c
      hMonskyDegreeBound hMonskyAdaptedBasis k hk
    let := hZ
    have hKY : (Module.finrank ℚ K.E : ℝ) ≤ Y ^ (1 / 100 : ℝ) :=
      transfer_detection_degree hYpos hk hK ha
    intro b hb B hB W P
    obtain ⟨Φ, hconj, heval⟩ := hΦ b hb
    have hbW : W ≤ etaGrade b := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j, _, hj⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
    have hLaw : HasEtaHaarLaw b W := (Trace.etaHaar_bridge c b hb W hbW).2.1
    let := etaDualFintype W
    let ub := ZMod.unitOfCoprime b (n := 24) (by rcases hb with rfl | rfl <;> decide)
    have hub : (ub : ZMod 24).val = b := by
      change (↑(ZMod.unitOfCoprime b (n := 24) _) : ZMod 24).val = b
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt]
      rcases hb with rfl | rfl <;> decide
    have hatom (ψ : Module.Dual (ZMod 2) W) :
        P.Nonempty ∧ |etaSampleProb P (fun p ↦ etaEval W p = ψ) - etaHaarMass b W ψ| ≤
          4 * d * etaHaarMass b W ψ := by
      obtain ⟨J, hJ, hG, hDJ, hram, D₀, D₁, _, hD₀, hcl₀, hcl₁, hcounts, hlim⟩ :=
        Trace.exists_dyadic_sample_tests K Z Φ (etaEval W) hconj heval ub M hM B hB {ψ}
      let := hJ
      let := hG
      let G := J ≃ₐ[ℚ] J
      let β : ℝ := (Nat.card D₀ : ℝ) / Nat.card G
      let α : ℝ := (Nat.card D₁ : ℝ) / Nat.card G
      have hdegreeJ : (Module.finrank ℚ J : ℝ) ≤ (M : ℝ) * Y ^ (1 / 100 : ℝ) := calc
        _ ≤ (Module.finrank ℚ K.E : ℝ) * M.totient := by exact_mod_cast hDJ
        _ ≤ _ := by
          rw [mul_comm (M : ℝ)]
          gcongr
          exact_mod_cast Nat.totient_le M
      have hJY : (Module.finrank ℚ J : ℝ) ≤ Y := calc
        _ ≤ _ := hdegreeJ
        _ ≤ Y ^ (99 / 100 : ℝ) * Y ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hMpow (by positivity)
        _ = _ := by rw [← Real.rpow_add hYpos]; norm_num
      have hram' (p : ℕ) (hp : p.Prime) (hpS : p ∉ (6 * M).primeFactors) :
          Algebra.IsUnramifiedIn (𝓞 J) (Ideal.span {(p : ℤ)}) :=
        hram p hp (fun hdvd ↦ hpS (hp.mem_primeFactors hdvd (Nat.mul_ne_zero (by decide) hM₀)))
      have hest (D : Set G) (hcl : ∀ σ ∈ D, ∀ τ : G, τ * σ * τ⁻¹ ∈ D) :
          let γ : ℝ := (Nat.card D : ℝ) / Nat.card G
          |(Trace.dyadicFrobeniusCount ℚ J D Y : ℝ) - γ * Trace.dyadicLi Y| ≤
            γ * Trace.dyadicLi Y * d := by
        intro γ
        have he := hEffect ℚ J hram' Y hY hJY D hcl
        exact he.trans (transfer_widen_error hC.le (by dsimp [γ]; positivity) hLi.le
          hYpos hdegreeJ)
      let : Nonempty D₀ := hD₀.to_subtype
      have hGpos : 0 < (Nat.card G : ℝ) := by exact_mod_cast Nat.card_pos (α := G)
      have hβ : 0 < β := div_pos (by exact_mod_cast Nat.card_pos (α := D₀)) hGpos
      have hα : 0 ≤ α := by dsimp [α]; positivity
      have hrat : α / β = etaHaarMass b W ψ := by
        have hlim' : Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b)
            (fun p ↦ etaEval W p = ψ)) atTop (𝓝 ((Nat.card D₁ : ℝ) / Nat.card D₀)) := by
          simpa only [hub, Set.mem_singleton_iff] using hlim
        rw [show α / β = (Nat.card D₁ : ℝ) / Nat.card D₀ by
          dsimp only [α, β]
          field_simp [hGpos.ne']]
        exact tendsto_nhds_unique hlim' (hLaw.1 ψ).2
      obtain ⟨hpos, hrel⟩ := Trace.relative_ratio hLi hβ hα hd₀ hd₀
        (hd.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) (hest D₁ hcl₁) (hest D₀ hcl₀)
      obtain ⟨hN₀, hN₁⟩ := hcounts Y hYM
      rw [hub] at hN₀ hN₁
      rw [hN₀] at hpos hrel
      rw [hN₁, hrat, show 2 * (d + d) = 4 * d by ring] at hrel
      refine ⟨Finset.card_pos.mp (by exact_mod_cast hpos), ?_⟩
      simpa only [etaSampleProb, Set.mem_singleton_iff] using hrel
    exact ⟨(hatom 0).1, hLaw, fun ψ ↦ (hatom ψ).2⟩
  refine ⟨(hsingle 3 (by decide) (by simpa using h64) 5 (.inl rfl) B₅ hB₅).1,
    (hsingle 3 (by decide) (by simpa using h64) 11 (.inr rfl) B₁₁ hB₁₁).1, ?_⟩
  intro k hk a ha U V
  obtain ⟨_, hU, h₅⟩ := hsingle k hk ha 5 (.inl rfl) B₅ hB₅
  obtain ⟨_, hV, h₁₁⟩ := hsingle k hk ha 11 (.inr rfl) B₁₁ hB₁₁
  refine ⟨hU, hV, ?_⟩
  intro E m
  let := etaDualFintype U
  let := etaDualFintype V
  let s₅ (ψ : Module.Dual (ZMod 2) U) := etaSampleProb (etaPrimeSample Y 5 M B₅)
    (fun p ↦ etaEval U p = ψ)
  let s₁₁ (φ : Module.Dual (ZMod 2) V) := etaSampleProb (etaPrimeSample Y 11 M B₁₁)
    (fun p ↦ etaEval V p = φ)
  let μ₅ := etaHaarMass 5 U
  let μ₁₁ := etaHaarMass 11 V
  let A := Finset.univ.filter (fun v ↦ v ∈ E)
  have hm : m = ∑ v ∈ A, μ₅ v.1 * μ₁₁ v.2 := by
    dsimp only [m, etaHaarProductMean, A]
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ E <;> simp [hv, μ₅, μ₁₁]
  rw [transfer_sample_sum _ _ (etaEval U) (etaEval V) E, hm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hμ₅ := (hU.1 v.1).1
  have hμ₁₁ := (hV.1 v.2).1
  have hs : 0 ≤ s₁₁ v.2 := by unfold s₁₁ etaSampleProb; positivity
  exact (transfer_pair_error hs hμ₅ hμ₁₁ hd₀ hd (h₅ v.1) (h₁₁ v.2)).trans
    (mul_le_mul_of_nonneg_right hdε (mul_nonneg hμ₅ hμ₁₁))

end PartitionParityEtaPowers
