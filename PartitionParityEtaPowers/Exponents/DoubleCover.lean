/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Exponents
public import PartitionParityEtaPowers.Exponents.CoverMass

import Mathlib.Data.Set.Image
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Bounded
import PartitionParityEtaPowers.Exponents.CoverLemma
import PartitionParityEtaPowers.Exponents.LiminfRecursion

/-!
# The two coverings of `prop:cover`

The hypothesis of `prop:cover` says that every large `s` outside `E` carries an interval
`[us, Ψs]` on which `E` has density at least `β`.  Dilating the bad set by `Ψ` and applying
`lem:cover` twice, once over `[L₀, T/Ψ]` and once over `[T/(ψΨ), T/Ψ]`, gives the two
recursions `eq:cover1` and `eq:cover2`.  `liminf_recursion` then turns each into an
inequality for `δ`, and the three are combined.
-/

public section

open Filter MeasureTheory Set

namespace PartitionParityEtaPowers.Exponents

variable {E : Set ℝ}

/-- Dilation multiplies Lebesgue measure by the factor. -/
private theorem measureReal_dilate (q : ℝ) (hq : 0 < q) (A : Set ℝ) :
    volume.real ((q * ·) '' A) = q * volume.real A := by
  have hpre : (q * ·) '' A = (q⁻¹ * ·) ⁻¹' A := by
    refine congrFun (image_eq_preimage_of_inverse (g := (q⁻¹ * ·)) ?_ ?_) A <;>
      intro x <;> simp [hq.ne']
  simp only [measureReal_def, hpre, Real.volume_preimage_mul_left (inv_ne_zero hq.ne'),
    inv_inv, abs_of_pos hq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le]

/-- The part of a window not met by `E`. -/
private theorem measureReal_sdiff_eq (hE : NullMeasurableSet E volume) {a b : ℝ} (hab : a ≤ b) :
    volume.real (Icc a b \ E) = (b - a) - volume.real (E ∩ Icc a b) := by
  have hfin : volume (Icc a b) ≠ ⊤ := by simp [Real.volume_Icc]
  have := measureReal_inter_add_sdiff₀ (s := Icc a b) hE hfin
  rw [inter_comm (Icc a b) E] at this
  rw [Real.volume_real_Icc_of_le hab] at this
  linarith

/-- One application of `lem:cover` to the dilated bad set over a window `[c, T/Ψ]`.
The covering interval produced by the hypothesis lies inside `[ψ c, T]`. -/
private theorem cover_step (hE : NullMeasurableSet E volume) {ψ Ψ β L₀ c T : ℝ}
    (hψ : 1 ≤ ψ) (hψΨ : ψ < Ψ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hc : L₀ ≤ c) (hcpos : 0 < c) (hcT : c ≤ T / Ψ)
    (hwin : ∀ s ≥ L₀, s ∉ E → ∃ u ∈ Icc ψ Ψ,
      (u = Ψ ∧ Ψ * s ∈ E) ∨
      (u < Ψ ∧ β * (Ψ - u) * s ≤ volume.real (E ∩ Icc (u * s) (Ψ * s)))) :
    Ψ * volume.real (Icc c (T / Ψ) \ E) ≤ volume.real (E ∩ Icc (ψ * c) T) / β := by
  have hψpos : (0 : ℝ) < ψ := by linarith
  have hΨpos : (0 : ℝ) < Ψ := hψpos.trans hψΨ
  have hcΨ : c * Ψ ≤ T := (le_div_iff₀ hΨpos).mp hcT
  have hT : 0 < T := lt_of_lt_of_le (mul_pos hcpos hΨpos) hcΨ
  set F := Icc c (T / Ψ) \ E with hF
  set E' := E ∩ Icc (ψ * c) T with hE'
  have hE'meas : NullMeasurableSet E' volume := hE.inter nullMeasurableSet_Icc
  have hE'bd : Bornology.IsBounded E' :=
    (Metric.isBounded_Icc _ _).subset inter_subset_right
  -- Every dilated bad point is covered.
  have hcov : ∀ y ∈ (Ψ * ·) '' F, y ∈ E' ∨ ∃ w < y,
      β * (y - w) ≤ volume.real (E' ∩ Icc w y) := by
    rintro y ⟨s, ⟨⟨hs1, hs2⟩, hsE⟩, rfl⟩
    have hspos : 0 < s := lt_of_lt_of_le hcpos hs1
    have hsT : Ψ * s ≤ T := by
      have := mul_le_mul_of_nonneg_left hs2 hΨpos.le
      rwa [mul_div_cancel₀ _ hΨpos.ne'] at this
    obtain ⟨u, hu, hcase⟩ := hwin s (hc.trans hs1) hsE
    rcases hcase with ⟨rfl, hmem⟩ | ⟨hlt, hdens⟩
    · refine Or.inl ⟨hmem, ?_, hsT⟩
      exact mul_le_mul (le_refl _ |>.trans hψΨ.le) hs1 hcpos.le hΨpos.le
    · refine Or.inr ⟨u * s, by nlinarith [hlt, hspos], ?_⟩
      have hwindow : Icc (u * s) (Ψ * s) ⊆ Icc (ψ * c) T := by
        refine Icc_subset_Icc ?_ hsT
        exact mul_le_mul hu.1 hs1 hcpos.le (by linarith [hu.1])
      have hsubset : E ∩ Icc (u * s) (Ψ * s) ⊆ E' ∩ Icc (u * s) (Ψ * s) := by
        rintro x ⟨hx, hmem⟩
        exact ⟨⟨hx, hwindow hmem⟩, hmem⟩
      refine le_trans ?_ (le_trans hdens (measureReal_mono hsubset ?_))
      · have : Ψ * s - u * s = (Ψ - u) * s := by ring
        rw [this]
        linarith [mul_assoc β (Ψ - u) s]
      · exact measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Icc])
  have hmain := cover_measure_le E' hE'meas hE'bd ((Ψ * ·) '' F) β hβ hβ' hcov
  -- Convert the outer-measure bound into the stated inequality.
  have hFfin : volume ((Ψ * ·) '' F) ≠ ⊤ := by
    refine measure_ne_top_of_subset (fun y hy ↦ ?_) (by
      exact (by simp [Real.volume_Icc] : volume (Icc (Ψ * c) T) ≠ ⊤))
    obtain ⟨s, ⟨⟨hs1, hs2⟩, _⟩, rfl⟩ := hy
    have hsT : Ψ * s ≤ T := by
      have := mul_le_mul_of_nonneg_left hs2 hΨpos.le
      rwa [mul_div_cancel₀ _ hΨpos.ne'] at this
    exact ⟨mul_le_mul_of_nonneg_left hs1 hΨpos.le, hsT⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
  rw [ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hβ.le)] at hreal
  rw [← measureReal_dilate Ψ hΨpos F]
  exact le_trans (le_of_eq rfl) hreal

section Coverings

variable {psi Psi beta L0 : ℝ}

/-- `eq:cover1`: the covering over `[L₀, T/Ψ]`. -/
private theorem cover_one (hE : NullMeasurableSet E volume)
    (hpsi : 1 ≤ psi) (hpsiPsi : psi < Psi) (hbeta : 0 < beta) (hbeta' : beta ≤ 1)
    (hL0 : Real.exp 1 ≤ L0) {T : ℝ} (hT : Psi * L0 ≤ T)
    (hwin : ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ beta * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s)))) :
    beta * T - Psi * beta * L0 - Psi * beta * coverMass E (T / Psi) ≤ coverMass E T := by
  have hpsipos : (0 : ℝ) < psi := by linarith
  have hPsipos : (0 : ℝ) < Psi := hpsipos.trans hpsiPsi
  have hL0pos : 0 < L0 := lt_of_lt_of_le (Real.exp_pos 1) hL0
  have hcT : L0 ≤ T / Psi := (le_div_iff₀ hPsipos).mpr (by rw [mul_comm L0 Psi]; exact hT)
  have hstep := cover_step hE hpsi hpsiPsi hbeta hbeta' (le_refl L0) hL0pos hcT hwin
  have hfin (a b : ℝ) : volume (E ∩ Icc a b) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Icc])
  have hin : volume.real (E ∩ Icc L0 (T / Psi)) ≤ coverMass E (T / Psi) := by
    rw [coverMass_def]
    exact measureReal_mono (inter_subset_inter_right E (Icc_subset_Icc_left hL0)) (hfin _ _)
  have hout : volume.real (E ∩ Icc (psi * L0) T) ≤ coverMass E T := by
    rw [coverMass_def]
    exact measureReal_mono (inter_subset_inter_right E
      (Icc_subset_Icc_left (by nlinarith))) (hfin _ _)
  rw [measureReal_sdiff_eq hE hcT] at hstep
  have hchain : Psi * ((T / Psi - L0) - coverMass E (T / Psi)) ≤ coverMass E T / beta :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hPsipos.le)
      (le_trans hstep (div_le_div_of_nonneg_right hout hbeta.le))
  rw [le_div_iff₀ hbeta] at hchain
  have hexp : Psi * ((T / Psi - L0) - coverMass E (T / Psi)) * beta
      = beta * T - Psi * beta * L0 - Psi * beta * coverMass E (T / Psi) := by
    field_simp
  linarith [hchain, hexp]

/-- `eq:cover2`: the covering over `[T/(ψΨ), T/Ψ]`. -/
private theorem cover_two (hE : NullMeasurableSet E volume)
    (hpsi : 1 ≤ psi) (hpsiPsi : psi < Psi) (hbeta : 0 < beta) (hbeta' : beta ≤ 1)
    (hL0 : Real.exp 1 ≤ L0) {T : ℝ} (hT : psi * Psi * L0 ≤ T)
    (hwin : ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ beta * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s)))) :
    (1 - Psi * beta) * coverMass E (T / Psi) + beta * (1 - 1 / psi) * T
        + Psi * beta * coverMass E (T / (psi * Psi)) ≤ coverMass E T := by
  have hpsipos : (0 : ℝ) < psi := by linarith
  have hPsipos : (0 : ℝ) < Psi := hpsipos.trans hpsiPsi
  have hL0pos : 0 < L0 := lt_of_lt_of_le (Real.exp_pos 1) hL0
  have hprodpos : (0 : ℝ) < psi * Psi := mul_pos hpsipos hPsipos
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hcpos : 0 < T / (psi * Psi) := div_pos hTpos hprodpos
  have hcL0 : L0 ≤ T / (psi * Psi) :=
    (le_div_iff₀ hprodpos).mpr (by rw [mul_comm L0 (psi * Psi)]; exact hT)
  have hcT : T / (psi * Psi) ≤ T / Psi := by
    apply div_le_div_of_nonneg_left hTpos.le hPsipos
    nlinarith
  have hstep := cover_step hE hpsi hpsiPsi hbeta hbeta' hcL0 hcpos hcT hwin
  have hpsic : psi * (T / (psi * Psi)) = T / Psi := by field_simp
  rw [hpsic] at hstep
  have hePsi : Real.exp 1 ≤ T / Psi := le_trans hL0 (le_trans hcL0 hcT)
  have hec : Real.exp 1 ≤ T / (psi * Psi) := le_trans hL0 hcL0
  have hTPsiT : T / Psi ≤ T := by
    rw [div_le_iff₀ hPsipos]
    nlinarith
  rw [coverMass_inter_Icc hE hePsi hTPsiT, measureReal_sdiff_eq hE hcT,
    coverMass_inter_Icc hE hec hcT, le_div_iff₀ hbeta] at hstep
  have hexp : Psi * ((T / Psi - T / (psi * Psi))
        - (coverMass E (T / Psi) - coverMass E (T / (psi * Psi)))) * beta
      = beta * T - beta * (1 / psi) * T - Psi * beta * coverMass E (T / Psi)
        + Psi * beta * coverMass E (T / (psi * Psi)) := by
    field_simp
    ring
  have hgoal : beta * (1 - 1 / psi) * T = beta * T - beta * (1 / psi) * T := by ring
  linarith [hstep, hexp, hgoal]

end Coverings

section FirstBound

variable {psi Psi beta L0 : ℝ}

/-- The first covering, used without recursion: both sides of `cover_step` are bounded by
`M(T)` itself, which already gives `β/(1+Ψβ)` at finite `T`. -/
private theorem cover_first (hE : NullMeasurableSet E volume)
    (hpsi : 1 ≤ psi) (hpsiPsi : psi < Psi) (hbeta : 0 < beta) (hbeta' : beta ≤ 1)
    (hL0 : Real.exp 1 ≤ L0) {T : ℝ} (hT : Psi * L0 ≤ T)
    (hwin : ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ beta * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s)))) :
    beta * (T - Psi * L0) / (1 + Psi * beta) ≤ coverMass E T := by
  have hpsipos : (0 : ℝ) < psi := by linarith
  have hPsipos : (0 : ℝ) < Psi := hpsipos.trans hpsiPsi
  have hL0pos : 0 < L0 := lt_of_lt_of_le (Real.exp_pos 1) hL0
  have hcT : L0 ≤ T / Psi := (le_div_iff₀ hPsipos).mpr (by rw [mul_comm L0 Psi]; exact hT)
  have hTPsi : T / Psi ≤ T := by
    rw [div_le_iff₀ hPsipos]
    nlinarith [lt_of_lt_of_le (mul_pos hPsipos hL0pos) hT]
  have hstep := cover_step hE hpsi hpsiPsi hbeta hbeta' (le_refl L0) hL0pos hcT hwin
  have hfin (a b : ℝ) : volume (E ∩ Icc a b) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Icc])
  -- Both windows sit inside `[e, T]`, so both measures are at most `M(T)`.
  have hin : volume.real (E ∩ Icc L0 (T / Psi)) ≤ coverMass E T := by
    rw [coverMass_def]
    exact measureReal_mono
      (inter_subset_inter_right E (Icc_subset_Icc hL0 hTPsi)) (hfin _ _)
  have hout : volume.real (E ∩ Icc (psi * L0) T) ≤ coverMass E T := by
    rw [coverMass_def]
    exact measureReal_mono
      (inter_subset_inter_right E (Icc_subset_Icc_left (by nlinarith))) (hfin _ _)
  rw [measureReal_sdiff_eq hE hcT] at hstep
  have hchain : Psi * ((T / Psi - L0) - coverMass E T) ≤ coverMass E T / beta :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hPsipos.le)
      (le_trans hstep (div_le_div_of_nonneg_right hout hbeta.le))
  rw [le_div_iff₀ hbeta] at hchain
  have hexp : Psi * ((T / Psi - L0) - coverMass E T) * beta
      = beta * T - Psi * beta * L0 - Psi * beta * coverMass E T := by field_simp
  rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < 1 + Psi * beta)]
  nlinarith [hchain, hexp]

/-- `β/(1+Ψβ)`, the first bound of `prop:cover`. -/
private theorem liminf_first (hE : NullMeasurableSet E volume)
    (hpsi : 1 ≤ psi) (hpsiPsi : psi < Psi) (hbeta : 0 < beta) (hbeta' : beta ≤ 1)
    (hL0 : Real.exp 1 ≤ L0)
    (hwin : ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ beta * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s)))) :
    beta / (1 + Psi * beta) ≤ liminf (fun T : ℝ ↦ coverMass E T / T) atTop := by
  have hpsipos : (0 : ℝ) < psi := by linarith
  have hPsipos : (0 : ℝ) < Psi := hpsipos.trans hpsiPsi
  have hdenpos : (0 : ℝ) < 1 + Psi * beta := by nlinarith
  -- The finite-`T` bound divided by `T` tends to the stated constant.
  have h0 : Tendsto (fun T : ℝ ↦ Psi * L0 / T) atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_id
  have h1 : Tendsto (fun T : ℝ ↦ (1 : ℝ) - Psi * L0 / T) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h0
  have hlim : Tendsto (fun T : ℝ ↦ beta / (1 + Psi * beta) * (1 - Psi * L0 / T)) atTop
      (nhds (beta / (1 + Psi * beta))) := by
    simpa using h1.const_mul (beta / (1 + Psi * beta))
  have hhi : ∀ᶠ T : ℝ in atTop, coverMass E T / T ≤ 1 := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    rw [div_le_one (lt_of_lt_of_le (Real.exp_pos 1) hT)]
    exact coverMass_le hT
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun T : ℝ ↦ coverMass E T / T) :=
    isCoboundedUnder_ge_of_eventually_le _ hhi
  refine le_of_forall_lt fun c₀ hc₀ ↦ ?_
  obtain ⟨c, hc₀c, hc⟩ := exists_between hc₀
  refine lt_of_lt_of_le hc₀c (le_liminf_of_le hcobdd ?_)
  filter_upwards [hlim.eventually_const_lt hc, eventually_ge_atTop (Psi * L0),
    eventually_gt_atTop (0 : ℝ)] with T hTc hT hTpos
  have hfst := cover_first hE hpsi hpsiPsi hbeta hbeta' hL0 hT hwin
  rw [le_div_iff₀ hTpos]
  have hrw : beta / (1 + Psi * beta) * (1 - Psi * L0 / T) * T
      = beta * (T - Psi * L0) / (1 + Psi * beta) := by
    field_simp
  have hmul := mul_lt_mul_of_pos_right hTc hTpos
  linarith [hfst, hrw, hmul]

end FirstBound

section SecondBound

variable {psi Psi beta L0 : ℝ}

/-- The hypothesis of `prop:cover` weakens when the density `β` is decreased. -/
private theorem window_mono {b : ℝ} (hb : 0 < b) (hble : b ≤ beta) (hpsi : 1 ≤ psi)
    (hwin : ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ beta * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s))))
    (hL0 : 0 ≤ L0) :
    ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ b * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s))) := by
  intro s hs hsE
  obtain ⟨u, hu, hcase⟩ := hwin s hs hsE
  refine ⟨u, hu, ?_⟩
  rcases hcase with h | ⟨hlt, hdens⟩
  · exact Or.inl h
  · refine Or.inr ⟨hlt, le_trans ?_ hdens⟩
    have hs0 : 0 ≤ s := le_trans hL0 hs
    have : 0 ≤ (Psi - u) * s := mul_nonneg (by linarith) hs0
    nlinarith

/-- Combining the two coverings with weights `1 - Ψβ` and `Ψβ` cancels `M(T/Ψ)`. -/
private theorem cover_combined (hE : NullMeasurableSet E volume)
    (hpsi : 1 ≤ psi) (hpsiPsi : psi < Psi) (hbeta : 0 < beta) (hbeta' : beta ≤ 1)
    (hPsibeta : Psi * beta ≤ 1) (hL0 : Real.exp 1 ≤ L0) {T : ℝ} (hT : psi * Psi * L0 ≤ T)
    (hwin : ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ beta * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s)))) :
    beta * (1 - Psi * beta / psi) * T + (Psi * beta) ^ 2 * coverMass E (T / (psi * Psi))
        - (1 - Psi * beta) * (Psi * beta * L0) ≤ coverMass E T := by
  have hpsipos : (0 : ℝ) < psi := by linarith
  have hPsipos : (0 : ℝ) < Psi := hpsipos.trans hpsiPsi
  have hL0pos : 0 < L0 := lt_of_lt_of_le (Real.exp_pos 1) hL0
  have hassoc : psi * Psi * L0 = psi * (Psi * L0) := by ring
  have hT1 : Psi * L0 ≤ T := by
    nlinarith [hT, hassoc,
      mul_le_mul_of_nonneg_right hpsi (mul_nonneg hPsipos.le hL0pos.le)]
  have h1 := cover_one hE hpsi hpsiPsi hbeta hbeta' hL0 hT1 hwin
  have h2 := cover_two hE hpsi hpsiPsi hbeta hbeta' hL0 hT hwin
  have k1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - Psi * beta)
  have k2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Psi * beta)
  have hid : (1 - Psi * beta) * (beta * T - Psi * beta * L0
        - Psi * beta * coverMass E (T / Psi))
      + Psi * beta * ((1 - Psi * beta) * coverMass E (T / Psi) + beta * (1 - 1 / psi) * T
        + Psi * beta * coverMass E (T / (psi * Psi)))
      = beta * (1 - Psi * beta / psi) * T + (Psi * beta) ^ 2 * coverMass E (T / (psi * Psi))
        - (1 - Psi * beta) * (Psi * beta * L0) := by
    field_simp
    ring
  have hsum : (1 - Psi * beta) * coverMass E T + Psi * beta * coverMass E T
      = coverMass E T := by ring
  linarith [k1, k2, hid, hsum]

/-- The second bound of `prop:cover` when `Ψβ ≤ 1`. -/
private theorem liminf_second (hE : NullMeasurableSet E volume)
    (hpsi : 1 ≤ psi) (hpsiPsi : psi < Psi) (hbeta : 0 < beta) (hbeta' : beta ≤ 1)
    (hPsibeta : Psi * beta ≤ 1) (hL0 : Real.exp 1 ≤ L0)
    (hwin : ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ beta * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s)))) :
    (psi * beta - Psi * beta ^ 2) / (psi - Psi * beta ^ 2)
      ≤ liminf (fun T : ℝ ↦ coverMass E T / T) atTop := by
  have hpsipos : (0 : ℝ) < psi := by linarith
  have hPsipos : (0 : ℝ) < Psi := hpsipos.trans hpsiPsi
  have hPsi1 : (1 : ℝ) < Psi := lt_of_le_of_lt hpsi hpsiPsi
  have hbetalt : beta < 1 := by nlinarith
  have hden : (0 : ℝ) < psi - Psi * beta ^ 2 := by nlinarith
  have hM0 : ∀ᶠ T : ℝ in atTop, 0 ≤ coverMass E T :=
    Filter.Eventually.of_forall (coverMass_nonneg (E := E))
  have hMT : ∀ᶠ T : ℝ in atTop, coverMass E T ≤ T := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT using coverMass_le hT
  have hk : (1 : ℝ) < psi * Psi := by nlinarith
  have hrec := liminf_recursion hM0 hMT (beta * (1 - Psi * beta / psi)) ((Psi * beta) ^ 2)
    (psi * Psi) ((1 - Psi * beta) * (Psi * beta * L0)) (by positivity) hk
    (by
      filter_upwards [eventually_ge_atTop (psi * Psi * L0)] with T hT
      exact cover_combined hE hpsi hpsiPsi hbeta hbeta' hPsibeta hL0 hT hwin)
  set dd := liminf (fun T : ℝ ↦ coverMass E T / T) atTop with hdd
  have hbk : (Psi * beta) ^ 2 / (psi * Psi) = Psi * beta ^ 2 / psi := by
    field_simp
  rw [hbk] at hrec
  rw [div_le_iff₀ hden]
  have hmulpsi := mul_le_mul_of_nonneg_right hrec hpsipos.le
  have hexpand : (beta * (1 - Psi * beta / psi) + Psi * beta ^ 2 / psi * dd) * psi
      = psi * beta - Psi * beta ^ 2 + Psi * beta ^ 2 * dd := by
    field_simp
  nlinarith [hmulpsi, hexpand]

end SecondBound

/-- `prop:cover`.  If every large real outside `E` carries a window `[us, Ψs]` with
`ψ ≤ u ≤ Ψ` on which `E` has density at least `β`, then the lower density of `E` is at
least both `β/(1+Ψβ)` and `d₂(ψ,Ψ,β)`. -/
@[blueprint "prop_cover"]
theorem cover_density (hE : NullMeasurableSet E volume) {psi Psi beta L0 : ℝ}
    (hpsi : 1 ≤ psi) (hpsiPsi : psi < Psi) (hbeta : 0 < beta) (hbeta' : beta ≤ 1)
    (hL0 : Real.exp 1 ≤ L0)
    (hwin : ∀ s ≥ L0, s ∉ E → ∃ u ∈ Icc psi Psi,
      (u = Psi ∧ Psi * s ∈ E) ∨
      (u < Psi ∧ beta * (Psi - u) * s ≤ volume.real (E ∩ Icc (u * s) (Psi * s)))) :
    max (beta / (1 + Psi * beta)) (coverD2 psi Psi beta)
      ≤ liminf (fun T : ℝ ↦ coverMass E T / T) atTop := by
  have hpsipos : (0 : ℝ) < psi := by linarith
  have hPsipos : (0 : ℝ) < Psi := hpsipos.trans hpsiPsi
  have hPsi1 : (1 : ℝ) < Psi := lt_of_le_of_lt hpsi hpsiPsi
  have hL0pos : (0 : ℝ) ≤ L0 := le_of_lt (lt_of_lt_of_le (Real.exp_pos 1) hL0)
  refine max_le (liminf_first hE hpsi hpsiPsi hbeta hbeta' hL0 hwin) ?_
  rw [coverD2]
  split_ifs with hcase
  · exact liminf_second hE hpsi hpsiPsi hbeta hbeta' hcase hL0 hwin
  -- `Ψβ > 1`: run the same argument with the smaller density `1/Ψ`, for which `Ψβ = 1`.
  · push_neg at hcase
    have hinv : (0 : ℝ) < 1 / Psi := by positivity
    have hinvle : 1 / Psi ≤ beta := by
      rw [div_le_iff₀ hPsipos]
      nlinarith
    have hinv1 : 1 / Psi ≤ 1 := by rw [div_le_one hPsipos]; linarith
    have hPsiinv : Psi * (1 / Psi) ≤ 1 := by
      rw [mul_one_div, div_self hPsipos.ne']
    have hsecond := liminf_second hE hpsi hpsiPsi hinv hinv1 hPsiinv hL0
      (window_mono hinv hinvle hpsi hwin hL0pos)
    have hval : (psi * (1 / Psi) - Psi * (1 / Psi) ^ 2) / (psi - Psi * (1 / Psi) ^ 2)
        = (psi - 1) / (psi * Psi - 1) := by
      have hne : psi * Psi - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < psi * Psi - 1).ne'
      field_simp
    rwa [hval] at hsecond

end PartitionParityEtaPowers.Exponents
