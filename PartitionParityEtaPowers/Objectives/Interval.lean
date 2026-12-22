/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Objectives.RowInputs
import PartitionParityEtaPowers.Rows.ForcedUpper
import PartitionParityEtaPowers.Rows.Isolate
import PartitionParityEtaPowers.Rows.Objects
import PartitionParityEtaPowers.Rows.Plateau
import PartitionParityEtaPowers.ShiftObjects

/-!
# The interval of dilations

`lem:interval` of the manuscript.  Sieving the columns of a plateau as in the revised
`lem:mean-sieve` makes every forced pair have common divisor one, so the covering bound of
`lem:rows-forced-coprime-upper` keeps only its leading term.  The plateau then bounds
`H(B²Z)` from below for *every* power of four `B` between `Z^b/4` and `Z^x`, and the
dilations `Z^w` with `w` in `[1+2b, 2ρ]` are exactly the scales such a `B` reaches.  The
lower bound therefore rises with slope `1/2` across the whole interval instead of staying
flat after a single cutoff.
-/

public section

namespace PartitionParityEtaPowers

open Filter

/-- Any constant is eventually below `η log Z`, because `log log Z = o(log Z)`. -/
private theorem eventually_le_eta_log {C : ℝ} (hC : 0 < C) (M : ℝ) :
    ∀ᶠ Z : ℝ in atTop, M ≤ C / Real.log (Real.log Z) * Real.log Z := by
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound
    (show 0 < C / (|M| + 1) by positivity)
  filter_upwards [hsmall, eventually_gt_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1:ℝ)]
    with Z hb hZ hy
  simp only [Function.comp_apply, Real.norm_eq_abs, id_eq] at hb hy
  have hlog : 0 < Real.log Z := Real.log_pos hZ
  have hy0 : 0 < Real.log (Real.log Z) := zero_lt_one.trans_le hy
  rw [abs_of_pos hy0, abs_of_pos hlog] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hy0]
  have hMa := le_abs_self M
  have hM0 := abs_nonneg M
  have h1 : M * Real.log (Real.log Z) ≤ |M| * Real.log (Real.log Z) :=
    mul_le_mul_of_nonneg_right hMa hy0.le
  have h2 : |M| * Real.log (Real.log Z) ≤ |M| * (C / (|M| + 1) * Real.log Z) :=
    mul_le_mul_of_nonneg_left hb hM0
  have h3 : |M| * (C / (|M| + 1) * Real.log Z) ≤ C * Real.log Z := by
    rw [show |M| * (C / (|M| + 1) * Real.log Z) = |M| / (|M| + 1) * (C * Real.log Z) by
      field_simp]
    have hfrac : |M| / (|M| + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith only [hM0]) (by positivity)
    nlinarith only [hfrac, mul_pos hC hlog]
  linarith only [h1, h2, h3]

/-- `lem:interval`: a comparison count that is small at the starting scale is large at
*every* argument with exponent in an interval, with the slope `1/2` of the trivial
monotonicity bound added to the height of the cutoff. -/
@[blueprint "lem_interval"]
theorem exists_intervalCountBound
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hUnramifiedWeightZeroHecke : Inputs.UnramifiedWeightZeroHecke)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hPolyaVinogradov : Inputs.PolyaVinogradov)
    (hDivisorLogLogBound : Inputs.DivisorLogLogBound)
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve)
    (D : LocalData) (hD : D.Restricted) (hShift : ∀ p ∈ D.S, 5 ≤ p)
    (hsq : HasCommonSquarefreePart (shiftSet D.F D.S))
    (K : ℝ) (hK : 1 ≤ K) (hJK : (((shiftSet D.F D.S).sup id : ℕ) : ℝ) ≤ K)
    (H : ℝ → ℕ) (hmono : Monotone H)
    (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y))
    (ρ : ℝ) (hρ : 3 / 4 < ρ) (hρ' : ρ < 5 / 6) :
    ∃ C₃ > (0 : ℝ), IntervalCountBound ρ C₃ H := by
  classical
  set x := ρ - 1 / 2 with hxdef
  have hx₁ : 1 / 4 < x := by rw [hxdef]; linarith only [hρ]
  have hx₂ : x < 1 / 3 := by rw [hxdef]; linarith only [hρ']
  have hKpos : (0:ℝ) < K := zero_lt_one.trans_le hK
  obtain ⟨R, _, hR, hrow, _, hfactored⟩ := exists_rowPrimeClass_with_input_lower_bound
    hLevelNineModularity hUnramifiedWeightZeroHecke hGammaOneIntegralTransport
    hGammaOneSturmModTwo hMonskyDegreeBound hCmmEtaTrace hPolyaVinogradov D K
    (Or.inl ⟨hD, hK⟩)
  have hu : Rows.UniformAt D K R x :=
    (Rows.uniformAt_iff_factored D K R _).mpr
      (hfactored _ hx₁ (by linarith only [hx₂]))
  obtain ⟨Ci, hCi, hisolate⟩ := Rows.isolate_plateau_sieved hLevelNineModularity
    hUnramifiedWeightZeroHecke hDivisorLogLogBound hHalfDimensionalLowerSieve
    D hD hShift hsq K hK hJK R hR x hx₁ hx₂
  obtain ⟨Cu, hCu, hforced⟩ := Rows.forcedCoprime_card_le hDivisorLogLogBound D hD K x hK
    (by linarith only [hx₁]) (by linarith only [hx₂]) H hdom
  set C₃ := max Ci Cu with hC₃def
  have hC₃ : 0 < C₃ := hCi.trans_le (le_max_left _ _)
  obtain ⟨cp, hcp, Zp, _, hplateau⟩ := Rows.exists_plateau D hD K hK R hR hrow
    ρ C₃ hρ hρ' hC₃ hu H hdom
  obtain ⟨ci, hci, Zi, _, hiso⟩ := hisolate C₃ (le_max_left _ _) cp hcp
  obtain ⟨cu, hcu, Zu, _, hup⟩ := hforced C₃ (le_max_right _ _)
  set c' := ci / (cu * Real.sqrt (4 * K)) with hc'def
  have hc' : 0 < c' := by rw [hc'def]; positivity
  obtain ⟨Zl, hZl⟩ := eventually_atTop.mp
    (eventually_le_eta_log hC₃ (Real.log (4 / c')))
  obtain ⟨Z16, hZ16⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0:ℝ) < 1 / 2 - x by linarith only [hx₂])).eventually_ge_atTop 16)
  refine ⟨C₃, hC₃, ?_⟩
  refine ⟨max 2 (max Zp (max Zi (max Zu (max Zl Z16)))), by simp, ?_⟩
  intro Z hZ η hsmall
  have hZ2 : (2:ℝ) ≤ Z := (le_max_left _ _).trans hZ
  have hZ1 : (1:ℝ) ≤ Z := by linarith only [hZ2]
  have hZ0 : (0:ℝ) < Z := by linarith only [hZ2]
  have hZ1' : (1:ℝ) < Z := by linarith only [hZ2]
  have hlog : 0 < Real.log Z := Real.log_pos hZ1'
  have hZall := (le_max_right (2:ℝ) _).trans hZ
  simp only [max_le_iff] at hZall
  obtain ⟨hZp, hZi, hZu, hZlZ, hZ16Z⟩ := hZall
  have h16 := hZ16 Z hZ16Z
  have hetalog : Real.log (4 / c') ≤ η * Real.log Z := by
    have hh := hZl Z hZlZ
    change Real.log (4 / c') ≤ C₃ / Real.log (Real.log Z) * Real.log Z at hh
    change Real.log (4 / c') ≤ C₃ / Real.log (Real.log Z) * Real.log Z
    exact hh
  obtain ⟨U, h, A, hplateau'⟩ := hplateau Z hZp hsmall
  obtain ⟨hb₁, hb₂, -, hbound⟩ := hiso Z hZi U h A hplateau'
  set b := 2 * h - 1 + x + 6 * η with hbdef
  set P := rowPrimeScale Z x with hPdef
  set S := rowInputScale K Z x with hSdef
  have hP : 0 < P := Real.rpow_pos_of_pos hZ0 _
  have hS : 0 < S := by rw [hSdef]; unfold rowInputScale; positivity
  change 1 / 2 - x ≤ b at hb₁
  change b ≤ x at hb₂
  obtain ⟨hA, hAcard, hUlo, hUhi, hhlo, hhhi, hhc⟩ := hplateau'
  have hη : 0 < η := by
    change 0 < C₃ / Real.log (Real.log Z)
    refine div_pos hC₃ (Real.log_pos ?_)
    have h16' : (16:ℝ) ≤ Z ^ (1 / 2 - x) := h16
    have : Z ^ (1 / 2 - x) ≤ Z := by
      nth_rewrite 2 [show Z = Z ^ (1:ℝ) from (Real.rpow_one Z).symm]
      exact Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith only [hx₁])
    have hZ16' : (16:ℝ) ≤ Z := le_trans h16' this
    have hexp : Real.exp 1 < Z :=
      lt_of_lt_of_le (by nlinarith only [Real.exp_one_lt_d9]) hZ16'
    exact (Real.lt_log_iff_exp_lt hZ0).mpr hexp
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity : (0:ℝ) < S * (4:ℝ) ^ (-⌈1 / η⌉ : ℤ)) hUlo
  have hAsub : A ⊆ shiftIntervalPrimes P := hA.trans (Finset.filter_subset _ _)
  refine ⟨1 + 2 * b, ⟨by rw [hxdef] at hb₁; linarith only [hb₁],
    by rw [hxdef] at hb₂; linarith only [hb₂]⟩, ?_⟩
  intro w hw
  obtain ⟨hwlo, hwhi⟩ := hw
  -- the largest power of four that reaches `Z^w`
  have hhalf : (1:ℝ) / 2 - x ≤ (w - 1) / 2 := by linarith only [hwlo, hb₁]
  have hPlo : (16:ℝ) ≤ P := by
    refine le_trans h16 ?_
    rw [hPdef]
    unfold rowPrimeScale
    exact Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith only [hx₁])
  have hcap16 : (16:ℝ) ≤ min P (Z ^ ((w - 1) / 2)) :=
    le_min hPlo (le_trans h16 (Real.rpow_le_rpow_of_exponent_le hZ1 hhalf))
  obtain ⟨B, hBpow, hB16n, hBcap, hcapB⟩ := Rows.pow_four_floor hcap16
  have hB0 : 0 < B := (by decide : 0 < 16).trans_le hB16n
  have hBr : (0:ℝ) < (B:ℝ) := by exact_mod_cast hB0
  have hBP : (B:ℝ) ≤ P := hBcap.trans (min_le_left _ _)
  have hBw : (B:ℝ) ≤ Z ^ ((w - 1) / 2) := hBcap.trans (min_le_right _ _)
  have hZbcap : Z ^ b ≤ min P (Z ^ ((w - 1) / 2)) := by
    refine le_min ?_ (Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith only [hwlo]))
    rw [hPdef]
    unfold rowPrimeScale
    exact Real.rpow_le_rpow_of_exponent_le hZ1 hb₂
  have hZb4B : Z ^ b < 4 * (B:ℝ) := lt_of_le_of_lt hZbcap hcapB
  have hlow := hbound B hBpow hB16n hZb4B hBP
  -- the covering bound at the exponent of `B`
  have hZbB : Z ^ (Real.logb Z (B:ℝ)) = (B:ℝ) :=
    Real.rpow_logb hZ0 (by linarith only [hZ2]) hBr
  have hbB0 : 0 ≤ Real.logb Z (B:ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog, zero_mul]
    exact Real.log_nonneg (by exact_mod_cast hB0)
  have hbBx : Real.logb Z (B:ℝ) ≤ x := by
    by_contra hcon
    push Not at hcon
    have hgt : P < (B:ℝ) := by
      rw [← hZbB, hPdef]
      unfold rowPrimeScale
      exact Real.rpow_lt_rpow_of_exponent_lt hZ1' hcon
    linarith only [hgt, hBP]
  have hupB : ((Rows.forcedCoprime D A B U).card : ℝ)
      ≤ cu * Z ^ η * Real.sqrt (P / (B:ℝ)) * (H ((B:ℝ) ^ 2 * Z) : ℝ) := by
    have hh := hup Z hZu U (Real.logb Z (B:ℝ)) hU0 hUhi hbB0 hbBx B hBpow hB16n
      (le_of_eq hZbB.symm) A hAsub
    have hX : Z ^ (1 + 2 * Real.logb Z (B:ℝ)) = (B:ℝ) ^ 2 * Z := by
      rw [Real.rpow_add hZ0, Real.rpow_one, show (2:ℝ) * Real.logb Z (B:ℝ)
          = Real.logb Z (B:ℝ) + Real.logb Z (B:ℝ) by ring, Real.rpow_add hZ0, hZbB]
      ring
    change ((Rows.forcedCoprime D A B U).card : ℝ)
      ≤ cu * Z ^ η * Real.sqrt (P / (B:ℝ)) * (H (Z ^ (1 + 2 * Real.logb Z (B:ℝ))) : ℝ) at hh
    rwa [hX] at hh
  -- the two bounds share the factor `sqrt (P / B)`
  have hscale : P * Real.sqrt ((B : ℝ) * S) =
      Real.sqrt (P / (B : ℝ)) * ((B : ℝ) * Real.sqrt Z / Real.sqrt (4 * K)) := calc
    _ = Real.sqrt (P * P * ((B : ℝ) * S)) := by
      rw [Real.sqrt_mul (mul_nonneg hP.le hP.le), Real.sqrt_mul_self hP.le]
    _ = Real.sqrt (P / (B : ℝ) * ((B : ℝ) * (B : ℝ) * (Z / (4 * K)))) := by
      congr 1
      rw [hSdef]
      change P * P * ((B : ℝ) * (Z / (4 * K * rowPrimeScale Z x))) = _
      rw [← hPdef]
      field_simp
    _ = _ := by
      rw [Real.sqrt_mul (div_nonneg hP.le hBr.le),
        Real.sqrt_mul (mul_nonneg hBr.le hBr.le), Real.sqrt_mul_self hBr.le,
        Real.sqrt_div hZ0.le]
      ring
  have hq : 0 < Real.sqrt (P / (B:ℝ)) := Real.sqrt_pos.mpr (div_pos hP hBr)
  have hcancel : ci * ((B:ℝ) * Real.sqrt Z / Real.sqrt (4 * K)) * Z ^ (h - 3 * η)
      ≤ cu * Z ^ η * (H ((B:ℝ) ^ 2 * Z) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hq
    calc Real.sqrt (P / (B:ℝ)) *
          (ci * ((B:ℝ) * Real.sqrt Z / Real.sqrt (4 * K)) * Z ^ (h - 3 * η))
        = ci * P * Real.sqrt ((B : ℝ) * S) * Z ^ (h - 3 * η) := by
          rw [show ci * P * Real.sqrt ((B : ℝ) * S) * Z ^ (h - 3 * η)
              = ci * (P * Real.sqrt ((B : ℝ) * S)) * Z ^ (h - 3 * η) from by ring, hscale]
          ring
      _ ≤ ((Rows.forcedCoprime D A B U).card : ℝ) := hlow
      _ ≤ cu * Z ^ η * Real.sqrt (P / (B:ℝ)) * (H ((B:ℝ) ^ 2 * Z) : ℝ) := hupB
      _ = Real.sqrt (P / (B:ℝ)) * (cu * Z ^ η * (H ((B:ℝ) ^ 2 * Z) : ℝ)) := by ring
  have hZeta : (0:ℝ) < Z ^ η := Real.rpow_pos_of_pos hZ0 _
  have hHlow : c' * ((B:ℝ) * Real.sqrt Z) * Z ^ (h - 4 * η) ≤ (H ((B:ℝ) ^ 2 * Z) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < cu * Z ^ η by positivity)
    calc (cu * Z ^ η) * (c' * ((B:ℝ) * Real.sqrt Z) * Z ^ (h - 4 * η))
        = ci * ((B:ℝ) * Real.sqrt Z / Real.sqrt (4 * K)) * (Z ^ (h - 4 * η) * Z ^ η) := by
          rw [hc'def]
          have h4K : Real.sqrt (4 * K) ≠ 0 := by positivity
          field_simp
      _ = ci * ((B:ℝ) * Real.sqrt Z / Real.sqrt (4 * K)) * Z ^ (h - 3 * η) := by
          rw [← Real.rpow_add hZ0]
          congr 2
          ring
      _ ≤ cu * Z ^ η * (H ((B:ℝ) ^ 2 * Z) : ℝ) := hcancel
  -- `B²Z` reaches `Z^w` up to a bounded factor
  have hsqBZ : (B:ℝ) * Real.sqrt Z = Real.sqrt ((B:ℝ) ^ 2 * Z) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hBr.le]
  have hYle : (B:ℝ) ^ 2 * Z ≤ Z ^ w := by
    have hsq : (B:ℝ) ^ 2 ≤ Z ^ (w - 1) := by
      calc (B:ℝ) ^ 2 ≤ (Z ^ ((w - 1) / 2)) ^ 2 := by gcongr
        _ = Z ^ (w - 1) := by
            rw [← Real.rpow_natCast (Z ^ ((w - 1) / 2)) 2, ← Real.rpow_mul hZ0.le]
            norm_num
    calc (B:ℝ) ^ 2 * Z ≤ Z ^ (w - 1) * Z := by gcongr
      _ = Z ^ w := by
          nth_rewrite 2 [show Z = Z ^ (1:ℝ) from (Real.rpow_one Z).symm]
          rw [← Real.rpow_add hZ0]
          congr 1
          ring
  have hYge : Z ^ w / 16 ≤ (B:ℝ) ^ 2 * Z := by
    rcases min_cases P (Z ^ ((w - 1) / 2)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hcapB
      have hPB : P < 4 * (B:ℝ) := hcapB
      have hPsq : P ^ 2 ≤ 16 * (B:ℝ) ^ 2 := by nlinarith only [hPB, hP, hBr]
      have hP2 : Z ^ (1 + 2 * x) = P ^ 2 * Z := by
        rw [hPdef]
        unfold rowPrimeScale
        rw [Real.rpow_add hZ0, Real.rpow_one, show (2:ℝ) * x = x + x by ring,
          Real.rpow_add hZ0]
        ring
      have hwx : Z ^ w ≤ Z ^ (1 + 2 * x) :=
        Real.rpow_le_rpow_of_exponent_le hZ1 (by rw [hxdef] at *; linarith only [hwhi, hxdef])
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16)] at *
      nlinarith only [hwx, hP2, hPsq, hZ0]
    · rw [hmin] at hcapB
      have hBc : Z ^ ((w - 1) / 2) < 4 * (B:ℝ) := hcapB
      have hhalfsq : (Z ^ ((w - 1) / 2)) ^ 2 = Z ^ (w - 1) := by
        rw [← Real.rpow_natCast (Z ^ ((w - 1) / 2)) 2, ← Real.rpow_mul hZ0.le]
        norm_num
      have hzw : Z ^ (w - 1) * Z = Z ^ w := by
        nth_rewrite 2 [show Z = Z ^ (1:ℝ) from (Real.rpow_one Z).symm]
        rw [← Real.rpow_add hZ0]
        congr 1
        ring
      have hsq : Z ^ (w - 1) ≤ 16 * (B:ℝ) ^ 2 := by
        rw [← hhalfsq]
        nlinarith only [hBc, hBr, Real.rpow_nonneg hZ0.le ((w - 1) / 2)]
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16), ← hzw]
      nlinarith only [hsq, hZ0]
  -- the lower bound at the dilation itself
  have hHZw : c' / 4 * Z ^ (w / 2) * Z ^ (h - 4 * η) ≤ (H (Z ^ w) : ℝ) := by
    refine le_trans ?_ (le_trans hHlow (Nat.cast_le.mpr (hmono hYle)))
    have hsqrteq : Real.sqrt (Z ^ w / 16) = Z ^ (w / 2) / 4 := by
      have hpow : (Z ^ (w / 2) / 4) ^ 2 = Z ^ w / 16 := by
        rw [div_pow, ← Real.rpow_natCast (Z ^ (w / 2)) 2, ← Real.rpow_mul hZ0.le]
        norm_num
      rw [← hpow, Real.sqrt_sq (by positivity)]
    have hroot : Z ^ (w / 2) / 4 ≤ (B:ℝ) * Real.sqrt Z := by
      rw [hsqBZ, ← hsqrteq]
      exact Real.sqrt_le_sqrt hYge
    calc c' / 4 * Z ^ (w / 2) * Z ^ (h - 4 * η)
        = c' * (Z ^ (w / 2) / 4) * Z ^ (h - 4 * η) := by ring
      _ ≤ c' * ((B:ℝ) * Real.sqrt Z) * Z ^ (h - 4 * η) := by gcongr
  -- take logarithms
  have hpos : (0:ℝ) < c' / 4 * Z ^ (w / 2) * Z ^ (h - 4 * η) := by positivity
  have hlogH := Real.log_le_log hpos hHZw
  have hexpand : Real.log (c' / 4 * Z ^ (w / 2) * Z ^ (h - 4 * η))
      = Real.log (c' / 4) + (w / 2 + (h - 4 * η)) * Real.log Z := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hZ0, Real.log_rpow hZ0]
    ring
  rw [hexpand] at hlogH
  refine le_trans ?_ hlogH
  have hg : gridHeight ρ (1 + 2 * b) = h + 3 * η := by
    unfold gridHeight
    rw [hbdef, hxdef]
    ring
  rw [hg]
  have hc4 : -Real.log (c' / 4) ≤ η * Real.log Z := by
    rw [show -Real.log (c' / 4) = Real.log (4 / c') by
      rw [← Real.log_inv]
      congr 1
      field_simp]
    exact hetalog
  nlinarith only [hc4, hlog]

end PartitionParityEtaPowers
