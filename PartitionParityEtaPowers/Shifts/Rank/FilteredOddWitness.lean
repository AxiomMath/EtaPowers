/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import PartitionParityEtaPowers.Shifts.Modular.IntegralFaberPolynomial
import PartitionParityEtaPowers.Shifts.Modular.IntegralLaurentExpansion
import PartitionParityEtaPowers.Shifts.Modular.LaurentTranslationFilter
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFaber
import PartitionParityEtaPowers.Shifts.Modular.LevelNineFourier
import PartitionParityEtaPowers.Shifts.Modular.LevelNineSeries
import PartitionParityEtaPowers.Shifts.Modular.LevelNineSymmetries
import PartitionParityEtaPowers.Shifts.Modular.MonicLaurentFaber
import PartitionParityEtaPowers.Shifts.Rank.ClearPoles
import PartitionParityEtaPowers.Shifts.Rank.CuspRingDenominator
import PartitionParityEtaPowers.Shifts.Rank.DiscriminantExpansion
import PartitionParityEtaPowers.Shifts.Rank.LaurentCalculus
import PartitionParityEtaPowers.Shifts.Rank.LaurentExpansion
import PartitionParityEtaPowers.Shifts.Rank.ResidueProjection
import PartitionParityEtaPowers.Shifts.Rank.UniquePoleZero

/-! # A bounded odd coefficient in the selected residue class -/

public section

open scoped BigOperators MatrixGroups Pointwise UpperHalfPlane

namespace PartitionParityEtaPowers.Shifts

open CongruenceSubgroup Function.Periodic ModularForm

private def signedCoeffs (a : ℕ → ℤ) (i : ℤ) : ℂ :=
  if 0 ≤ i then (a i.toNat : ℂ) else 0

private theorem signedCoeffs_nat (a : ℕ → ℤ) (i : ℕ) :
    signedCoeffs a i = (a i : ℂ) := by simp [signedCoeffs]

private theorem signedCoeffs_below {a : ℕ → ℤ} {u : ℕ}
    (ha : ∀ i < u, a i = 0) {t : ℤ} (ht : t < u) : signedCoeffs a t = 0 := by
  by_cases h : 0 ≤ t
  · rw [signedCoeffs, ite_eq_left h, ha _ (by omega), Int.cast_zero]
  · exact ite_eq_right h

private theorem near_of_signedSum {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {f : ℍ → ℂ} {A : ℤ → ℂ} {l : ℤ} (hA : ∀ t < l, A t = 0)
    (hf : ∀ z : ℍ, ‖qParam w (z : ℂ)‖ < ρ →
      HasSum (fun t : ℤ ↦ A t * qParam w (z : ℂ) ^ t) (f z)) :
    HasNearLaurentExpansion w f A := by
  let r := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r]; linarith
  have hr₁ : r < 1 := hrρ.trans_le hρ₁
  have hshift (z : ℍ) (hz : ‖qParam w (z : ℂ)‖ < ρ) :
      HasSum (fun n : ℕ ↦ A (l + (n : ℤ)) * qParam w (z : ℂ) ^ (l + (n : ℤ))) (f z) := by
    have hinj : Function.Injective (fun n : ℕ ↦ l + (n : ℤ)) := fun i j hij ↦ by
      dsimp at hij
      omega
    refine (hinj.hasSum_iff (f := fun t : ℤ ↦ A t * qParam w (z : ℂ) ^ t) ?_).mpr (hf z hz)
    intro t ht
    have hlt : t < l := by
      by_contra! hle
      exact ht ⟨(t - l).toNat, by change l + ((t - l).toNat : ℤ) = t; omega⟩
    rw [hA t hlt, zero_mul]
  let q : ℂ := r
  have hqnorm : ‖q‖ = r := by simp [q, abs_of_pos hr]
  have hqne : q ≠ 0 := by simpa [q] using hr.ne'
  let z : ℍ := ⟨invQParam w q, im_invQParam_pos_of_norm_lt_one hw (hqnorm ▸ hr₁) hqne⟩
  have hz : ‖qParam w (z : ℂ)‖ = r := (congrArg norm (qParam_right_inv hw.ne' hqne)).trans hqnorm
  refine ⟨hw, l, r, hr, hr₁, hA, ?_, fun z hz ↦ hshift z (hz.trans hrρ)⟩
  simpa only [norm_mul, norm_zpow, hz] using (hshift z (hz ▸ hrρ)).summable.norm

private theorem near_project {f : ℍ → ℂ} {a : ℤ → ℤ} {l : ℤ}
    (m : ℕ) (hm : 0 < m) (b : ℤ) (hal : ∀ t < l, a t = 0)
    (hf : ∀ z : ℍ, HasSum (fun t : ℤ ↦ (a t : ℂ) * qParam 1 (z : ℂ) ^ t) (f z))
    (ha : ∀ t ≤ 0, t ≡ b [ZMOD (m : ℤ)] → a t = 0) :
    HasNearLaurentExpansion 1 (rankResidueProjection m b f)
      (signedCoeffs fun i ↦ if (i : ℤ) ≡ b [ZMOD (m : ℤ)] then a i else 0) := by
  apply near_of_signedSum (ρ := 1) (l := 0) (by norm_num) zero_lt_one le_rfl
  · intro t ht
    exact ite_eq_right ht.not_ge
  · intro z hz
    have hcut : ∀ t : ℤ,
        signedCoeffs (fun i ↦ if (i : ℤ) ≡ b [ZMOD (m : ℤ)] then a i else 0) t *
            qParam 1 (z : ℂ) ^ t =
          if t ≡ b [ZMOD (m : ℤ)] then (a t : ℂ) * qParam 1 (z : ℂ) ^ t else 0 := by
      intro t
      by_cases ht : 0 ≤ t
      · rw [signedCoeffs, ite_eq_left ht, Int.toNat_of_nonneg ht]
        split <;> simp [*]
      · rw [signedCoeffs, ite_eq_right ht, zero_mul]
        split
        · simp [ha _ (le_of_not_ge ht) ‹_›]
        · rfl
    simp only [hcut]
    have hs : Summable (fun t : ℤ ↦ if t ≡ b [ZMOD (m : ℤ)] then
        (a t : ℂ) * qParam 1 (z : ℂ) ^ t else 0) :=
      (hf z).summable.norm.of_norm_bounded fun t ↦ by
        split
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg _
    have hp := laurentTranslationFilter f (fun t ↦ (a t : ℂ)) 1 zero_lt_one le_rfl
      ⟨l, fun t ht ↦ by simp [hal t ht]⟩ (fun w _ ↦ ⟨(hf w).summable.norm, hf w⟩) b m hm z hz
    convert hs.hasSum using 1
    rw [← hp, rankResidueProjection, one_div]
    simp only [qParam, Complex.ofReal_one, div_one]
    ring_nf

private theorem cauchy_below {A B : ℤ → ℂ} {a b : ℤ}
    (hA : ∀ t < a, A t = 0) (hB : ∀ t < b, B t = 0) {t : ℤ} (ht : t < a + b) :
    (∑' r : ℤ, A r * B (t - r)) = 0 := by
  suffices (fun r : ℤ ↦ A r * B (t - r)) = fun _ ↦ 0 by rw [this, tsum_zero]
  funext r
  by_cases hr : r < a
  · rw [hA r hr, zero_mul]
  · rw [hB (t - r) (by omega), mul_zero]

private theorem cauchy_first {A B : ℤ → ℂ} {a b : ℤ}
    (hA : ∀ t < a, A t = 0) (hB : ∀ t < b, B t = 0) :
    (∑' r : ℤ, A r * B (a + b - r)) = A a * B b := by
  rw [tsum_eq_single a, add_sub_cancel_left]
  intro r hr
  by_cases h : r < a
  · rw [hA r h, zero_mul]
  · rw [hB (a + b - r) (by omega), mul_zero]

private theorem cauchy_nat (d a : ℕ → ℤ) (n : ℕ) :
    (∑' r : ℤ, signedCoeffs d r * signedCoeffs a ((n : ℤ) - r)) =
      ((∑ i ∈ Finset.range (n + 1), d i * a (n - i) : ℤ) : ℂ) := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  rw [tsum_eq_sum (s := (Finset.range (n + 1)).map e)]
  · rw [Finset.sum_map, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    change signedCoeffs d (i : ℤ) * signedCoeffs a ((n : ℤ) - i) = _
    rw [← Int.ofNat_sub hin, signedCoeffs_nat, signedCoeffs_nat, Int.cast_mul]
  · intro r hr
    by_cases h : r < 0
    · simp [signedCoeffs, h.not_ge]
    · have hn : (n : ℤ) < r := by
        by_contra! hle
        apply hr
        exact Finset.mem_map.mpr ⟨r.toNat, Finset.mem_range.mpr (by omega), by
          change (r.toNat : ℤ) = r
          omega⟩
      rw [show signedCoeffs a ((n : ℤ) - r) = 0 from ite_eq_right (by omega), mul_zero]

private theorem discriminant_pow_near (u : ℕ) :
    ∃ d : ℕ → ℤ,
      HasNearLaurentExpansion 1 (fun z ↦ discriminant z ^ u) (signedCoeffs d) ∧
      (∀ i < u, d i = 0) ∧ d u = 1 := by
  obtain ⟨⟨F, hF⟩, _, a, ha, ha₀, ha₁⟩ := rank_discriminant_expansion
  let D := PowerSeries.mk a
  let d := fun i ↦ (D ^ u).coeff i
  have hDorder : D.order = 1 := by
    apply PowerSeries.order_eq_nat.mpr
    refine ⟨by simp [D, ha₁], ?_⟩
    intro i hi
    have : i = 0 := by omega
    simp [D, this, ha₀]
  let R := D.divXPowOrder
  have hD : (PowerSeries.X : PowerSeries ℤ) * R = D := by
    have h := PowerSeries.X_pow_order_mul_divXPowOrder (f := D)
    simpa [hDorder, R] using h
  have hR : R.constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_divXPowOrder, hDorder]
    simpa [D] using ha₁
  have hd (i : ℕ) : d i = if u ≤ i then (R ^ u).coeff (i - u) else 0 := by
    change (D ^ u).coeff i = _
    rw [← hD, mul_pow, mul_comm, PowerSeries.coeff_mul_X_pow']
  refine ⟨d, ?_, fun i hi ↦ (hd i).trans (ite_eq_right hi.not_ge), ?_⟩
  · let δ := ModularFormClass.modularForm F
    have hδ : (δ : ℍ → ℂ) = discriminant := (ModularFormClass.coe_modularForm F).trans hF
    have hper : (1 : ℝ) ∈ (Gamma 1 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [strictPeriods_Gamma, Nat.cast_one]
      exact AddSubgroup.mem_zmultiples _
    let : Fact (IsCusp OnePoint.infty (Gamma 1 : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods zero_lt_one hper⟩
    have hmap : UpperHalfPlane.qExpansion 1 δ = D.map (Int.castRingHom ℂ) := by
      ext i
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hδ]
      exact ha i
    have hpcoeff (i : ℕ) : (UpperHalfPlane.qExpansion 1 (δ.pow u)).coeff i = (d i : ℂ) := by
      rw [ModularForm.qExpansion_pow zero_lt_one hper, hmap, ← map_pow, PowerSeries.coeff_map]
      rfl
    apply near_of_signedSum (ρ := 1) (l := 0) zero_lt_one zero_lt_one le_rfl
    · exact fun t ht ↦ ite_eq_right ht.not_ge
    · intro z _
      refine (Int.ofNat_injective.hasSum_iff (f := fun t : ℤ ↦
        signedCoeffs d t * qParam 1 (z : ℂ) ^ t) ?_).mp ?_
      · intro t ht
        have hneg : t < 0 := by
          by_contra! h
          exact ht ⟨t.toNat, Int.toNat_of_nonneg h⟩
        rw [signedCoeffs, ite_eq_right hneg.not_ge, zero_mul]
      · change HasSum (fun i : ℕ ↦ signedCoeffs d (i : ℤ) * qParam 1 (z : ℂ) ^ (i : ℤ)) _
        have H := ModularForm.hasSum_qExpansion (f := δ.pow u) zero_lt_one hper z
        simp_rw [hpcoeff] at H
        simpa only [signedCoeffs_nat, zpow_natCast, ModularForm.coe_pow, Pi.pow_apply, hδ] using H
  · rw [hd, ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_pow, hR, one_pow]

private theorem strictPeriod_slashS (N : ℕ) :
    (N : ℝ) ∈ (ConjAct.toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ •
      (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  have hN : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  rw [Subgroup.mem_strictPeriods_iff] at hN ⊢
  rw [map_inv ConjAct.toConjAct, Subgroup.mem_inv_pointwise_smul_iff]
  obtain ⟨γ, hγ, heq⟩ := hN
  have hσ := (Gamma_normal (N := N)).conj_mem γ hγ ModularGroup.S
  obtain ⟨h₀₀, _, h₁₀, h₁₁⟩ := Gamma_mem.mp hσ
  refine ⟨ModularGroup.S * γ * ModularGroup.S⁻¹,
    (Gamma1_mem _ _).mpr ⟨h₀₀, h₁₁, h₁₀⟩, ?_⟩
  rw [← heq, ConjAct.toConjAct_smul, map_mul, map_mul, map_inv]
  rfl

private theorem expansion_smul_left {w : ℝ} {f : ℍ → ℂ} {A : ℤ → ℂ} (c : ℂ)
    (h : HasNearLaurentExpansion w f A) :
    HasNearLaurentExpansion w (fun z ↦ c * f z) (fun t ↦ c * A t) := by
  obtain ⟨hw, a, ρ, hρ, hρ₁, ha, hs, hf⟩ := h
  refine ⟨hw, a, ρ, hρ, hρ₁, fun t ht ↦ by simp [ha t ht], ?_, ?_⟩
  · simpa only [norm_mul, mul_assoc] using hs.mul_left ‖c‖
  · intro z hz
    simpa only [mul_assoc] using (hf z hz).mul_left c

/-- A projection excluding all the prescribed polar indices has an odd positive
coefficient among the sums of the specified Faber coefficients. The witness
satisfies the residue condition and the bound obtained after pole clearance
and Sturm's estimate. Used in `eq:rankwitness`. -/
@[blueprint "lem_rank_filtered_odd_witness"]
theorem rank_filtered_odd_witness (hMod : Inputs.LevelNineModularity)
    (hTransport : Inputs.GammaOneIntegralTransport) (hSturm : Inputs.GammaOneSturmModTwo)
    (m : ℕ) (hm : 0 < m) (hm₆ : m.Coprime 6) (b₀ : ℤ) (A : Finset ℕ)
    (hA : A.Nonempty) (hpos : ∀ n ∈ A, 0 < n)
    (hPole : ∀ n ∈ A, ¬ (-(n : ℤ) ≡ b₀ [ZMOD (m : ℤ)])) :
    ∃ t : ℕ, 0 < t ∧ (t : ℤ) ≡ b₀ [ZMOD (m : ℤ)] ∧
      t + m ^ 2 * A.max' hA ≤ m ^ 2 * A.max' hA * (Gamma1 (9 * m ^ 2)).index ∧
      ∑ n ∈ A, faberCoeff n (t : ℤ) = 1 := by
  let n₀ := A.max' hA
  let N := 9 * m ^ 2
  let u := m ^ 2 * n₀
  have hn₀mem : n₀ ∈ A := A.max'_mem hA
  have hn₀ : 0 < n₀ := hpos n₀ hn₀mem
  have hm₂ : 0 < m ^ 2 := pow_pos hm _
  have hNgt : 4 < N := by dsimp [N]; omega
  have hN : 0 < N := by omega
  have hNodd : Odd N := (by decide : Odd (9 : ℕ)).mul
    ((Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) hm₆).odd_of_right.pow)
  let P := integralFaberPolynomial levelNineSeries
  let L := fun n ↦ (P n).eval₂ (Int.castRingHom (LaurentSeries ℤ)) levelNineSeries
  let v := fun n z ↦ (P n).eval₂ (Int.castRingHom ℂ) (Inputs.hNine z)
  let Q := ∑ n ∈ A, (P n).map (Int.castRingHom ℂ)
  let f := fun z ↦ Q.eval (Inputs.hNine z)
  let c := fun t ↦ ∑ n ∈ A, (L n).coeff t
  have hf : f = fun z ↦ ∑ n ∈ A, v n z := by
    funext z
    simp only [f, Q, Polynomial.eval_finsetSum, Polynomial.eval_map, v]
  have hbott (t : ℤ) (ht : t < -1) : levelNineSeries.coeff t = 0 := by
    by_contra h
    have h₂ := (levelNineFourier.2.2.2 t ht.ne h).1
    omega
  have hQ : Q.natDegree ≤ n₀ := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn
    have hdegree : (P n).natDegree = n :=
      (monicLaurentFaber _ levelNineFourier.2.2.1 hbott n).1.natDegree_eq
    exact Polynomial.natDegree_map_le.trans (hdegree.le.trans (A.le_max' n hn))
  have hfSum (z : ℍ) : HasSum (fun t : ℤ ↦ (c t : ℂ) * qParam 1 (z : ℂ) ^ t) (f z) := by
    rw [hf]
    have h (n : ℕ) (hn : n ∈ A) := ((levelNineFaber_expansion n (hpos n hn)).2.1 z).2
    simpa only [c, Int.cast_sum, Finset.sum_mul] using hasSum_sum h
  have hpol (n : ℕ) (hn : n ∈ A) (t : ℤ) (ht : t ≤ 0) :
      (L n).coeff t = if t = -(n : ℤ) then 1 else 0 :=
    (levelNineFaber_expansion n (hpos n hn)).2.2.1 t ht
  have hcZero (t : ℤ) (ht : t ≤ 0) (h : ∀ n ∈ A, t ≠ -(n : ℤ)) : c t = 0 :=
    Finset.sum_eq_zero fun n hn ↦ (hpol n hn t ht).trans (ite_eq_right (h n hn))
  have hcBelow (t : ℤ) (ht : t < -(n₀ : ℤ)) : c t = 0 := by
    apply hcZero t (by omega)
    intro n hn
    have hle : n ≤ n₀ := A.le_max' n hn
    omega
  have hcLead : c (-(n₀ : ℤ)) = 1 := by
    dsimp only [c]
    rw [Finset.sum_eq_single_of_mem n₀ hn₀mem]
    · simp [hpol n₀ hn₀mem (-(n₀ : ℤ)) (by omega)]
    · intro n hn hne
      rw [hpol n hn _ (by omega), ite_eq_right (by omega)]
  have hCent : ∀ t ≤ 0, t ≡ b₀ [ZMOD (m : ℤ)] → c t = 0 := by
    intro t ht hres
    apply hcZero t ht
    intro n hn heq
    exact hPole n hn (heq ▸ hres)
  let G := rankResidueProjection m b₀ f
  let a := fun i : ℕ ↦ if (i : ℤ) ≡ b₀ [ZMOD (m : ℤ)] then c i else 0
  have ha₀ : a 0 = 0 := by
    dsimp only [a]
    split
    · exact hCent 0 le_rfl ‹_›
    · rfl
  have hG : HasNearLaurentExpansion 1 G (signedCoeffs a) :=
    near_project m hm b₀ hcBelow hfSum hCent
  obtain ⟨F, hF⟩ := rank_clear_poles hMod m hm b₀ n₀ Q hQ u le_rfl
  obtain ⟨d, hd, hdBelow, hdLead⟩ := discriminant_pow_near u
  -- At infinity the coefficients are the finite convolution of the integral series.
  let coeff := fun r ↦ ∑ i ∈ Finset.range (r + 1), d i * a (r - i)
  have hCalc1 := rank_laurent_calculus.{0} 1 zero_lt_one
  have hFnear := hCalc1.2.2.1 _ _ _ _ hd hG
  have hFper : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples _
  have hInt : Inputs.IsIntegralQExpansion F coeff := by
    have h0 (t : ℤ) (ht : t < 0) :
        (∑' r : ℤ, signedCoeffs d r * signedCoeffs a (t - r)) = 0 := by
      apply cauchy_below (A := signedCoeffs d) (B := signedCoeffs a) (a := 0) (b := 0)
        (fun r hr ↦ ite_eq_right hr.not_ge) (fun r hr ↦ ite_eq_right hr.not_ge)
      simpa using ht
    have hTaylor := (hCalc1.2.2.2.1 _ _ (hF ▸ hFnear)
      (ModularFormClass.holo F)
      (SlashInvariantFormClass.periodic_comp_ofComplex (f := F) hFper) h0).2
    intro r
    exact (hTaylor r).trans (cauchy_nat d a r)
  -- At zero the unique polar term survives, giving a first coefficient of `1/m`.
  have hfinv : Inputs.IsWeightZeroInvariant (Gamma0 9) f := by
    intro γ hγ z
    exact congrArg Q.eval (hMod γ hγ z)
  have hfFricke : Inputs.frickePullback 9 f = f := by
    funext z
    exact congrArg Q.eval (congrFun levelNineSymmetries.1 z)
  have h9m : Nat.Coprime 9 m :=
    (Nat.coprime_pow_left_iff (by decide : 0 < 2) 3 m).mpr
      (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) hm₆).symm
  obtain ⟨B, hB, hBLead, hBBelow⟩ := rank_unique_pole_zero 9 m (by decide) hm h9m b₀
    f hfinv hfFricke (fun t ↦ (c t : ℂ))
    (near_of_signedSum (ρ := 1) (l := -(n₀ : ℤ)) zero_lt_one zero_lt_one le_rfl
      (fun t ht ↦ by simp [hcBelow t ht]) (fun z _ ↦ hfSum z)) n₀ hn₀
    (by simp [hcLead]) (fun t ht ↦ by simp [hcBelow t ht])
  have hBi : -(n₀ : ℤ) * (m : ℤ) ^ 2 = -(u : ℤ) := by simp [u, neg_mul, mul_comm]
  rw [hBi, hcLead, Int.cast_one] at hBLead
  rw [hBi] at hBBelow
  have hB' : HasNearLaurentExpansion (N : ℝ)
      (fun z ↦ G (UpperHalfPlane.ofComplex (-1 / (z : ℂ)))) B := by
    simpa [N] using hB
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hCalcN := rank_laurent_calculus.{0} (N : ℝ) hNreal
  obtain ⟨D, hD, hDScale, hDOff⟩ := hCalc1.2.2.2.2
    _ _ hd 1 0 (N : ℝ) N zero_lt_one hNreal hN (by simp)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, add_zero,
    UpperHalfPlane.ofComplex_apply] at hD
  have hDScale' (t : ℤ) : D ((N : ℤ) * t) = signedCoeffs d t := by
    simpa using hDScale t
  have hDLead : D ((N : ℤ) * (u : ℤ)) = 1 := by
    rw [hDScale', signedCoeffs_nat, hdLead, Int.cast_one]
  have hDBelow (t : ℤ) (ht : t < (N : ℤ) * (u : ℤ)) : D t = 0 := by
    by_cases h : (N : ℤ) ∣ t
    · obtain ⟨j, rfl⟩ := h
      rw [hDScale']
      apply signedCoeffs_below hdBelow
      exact lt_of_mul_lt_mul_left ht (by positivity)
    · exact hDOff t h
  let K := fun t ↦ ∑' r : ℤ, D r * B (t - r)
  let r₀ := N * u - u
  have hr₀ : (r₀ : ℤ) = (N : ℤ) * (u : ℤ) + -(u : ℤ) := by
    have hu : u ≤ N * u := by simpa using Nat.mul_le_mul_right u hN
    rw [Int.ofNat_sub hu, Nat.cast_mul, sub_eq_add_neg]
  have hKBelow (t : ℤ) (ht : t < 0) : K t = 0 :=
    cauchy_below hDBelow hBBelow (by rw [← hr₀]; omega)
  have hKLead : K (r₀ : ℤ) = 1 / (m : ℂ) := by
    dsimp only [K]
    rw [hr₀, cauchy_first hDBelow hBBelow, hDLead, hBLead, one_mul]
  have hS : ((F : ℍ → ℂ) ∣[((12 * u : ℕ) : ℤ)] ModularGroup.S) =
      fun z ↦ discriminant z ^ u * G (UpperHalfPlane.ofComplex (-1 / (z : ℂ))) := by
    funext z
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, hF]
    have hΔ := congrFun ModularForm.discriminant_S_invariant z
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S] at hΔ
    have hp : (z : ℂ) ^ (-((12 * u : ℕ) : ℤ)) = ((z : ℂ) ^ (-12 : ℤ)) ^ u := by
      rw [← zpow_natCast, ← zpow_mul]
      push_cast
      ring_nf
    have hz : ModularGroup.S • z = UpperHalfPlane.ofComplex (-1 / (z : ℂ)) := by
      rw [UpperHalfPlane.modular_S_smul, ← UpperHalfPlane.ofComplex_apply ⟨_, _⟩]
      change UpperHalfPlane.ofComplex ((-(z : ℂ))⁻¹) = _
      rw [inv_neg, div_eq_mul_inv, neg_one_mul]
    change (discriminant (ModularGroup.S • z) ^ u * G (ModularGroup.S • z)) * _ = _
    rw [hp, mul_right_comm, ← mul_pow, hΔ, hz]
  have hSnear : HasNearLaurentExpansion (N : ℝ)
      ((F : ℍ → ℂ) ∣[((12 * u : ℕ) : ℤ)] ModularGroup.S) K := by
    rw [hS]
    exact hCalcN.2.2.1 _ _ _ _ hD hB'
  have hNotAll : ¬ ∀ n, (2 : ℤ) ∣ coeff n := by
    intro hEven
    let Fhalf := (1 / 2 : ℂ) • F
    have hHalf : Inputs.IsIntegralQExpansion Fhalf (fun n ↦ coeff n / 2) := by
      intro n
      dsimp only [Fhalf]
      rw [FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one hFper (1 / 2 : ℂ) F,
        PowerSeries.coeff_smul, hInt n, smul_eq_mul]
      obtain ⟨v, hv⟩ := hEven n
      have hdiv : coeff n / 2 = v := by omega
      rw [hdiv, hv, Int.cast_mul, Int.cast_ofNat]
      ring
    let H := ModularForm.translate Fhalf (ModularGroup.S : GL (Fin 2) ℝ)
    have hH : (H : ℍ → ℂ) =
        ((Fhalf : ℍ → ℂ) ∣[((12 * u : ℕ) : ℤ)] ModularGroup.S) :=
      (ModularForm.coe_translate _ _).trans (ModularForm.SL_slash _ ModularGroup.S).symm
    have hHnear : HasNearLaurentExpansion (N : ℝ) H (fun t ↦ (1 / 2 : ℂ) * K t) := by
      rw [hH]
      dsimp only [Fhalf]
      rw [FunLike.coe_smul, ModularForm.SL_smul_slash]
      exact expansion_smul_left _ hSnear
    have hTaylor := (hCalcN.2.2.2.1 _ _ hHnear
      (ModularFormClass.holo H)
      (SlashInvariantFormClass.periodic_comp_ofComplex (f := H) (strictPeriod_slashS N))
      (fun t ht ↦ by rw [hKBelow t ht, mul_zero])).2 r₀
    rw [hH, hKLead] at hTaylor
    have hmem := hTransport N (12 * u) hNgt hNodd Fhalf _ hHalf r₀
    rw [hTaylor] at hmem
    have hden : ∃ e : ℕ, (2 * (m : ℤ)) ∣ (N : ℤ) ^ e := by
      apply rank_cusp_ring_denominator N hN 1 (2 * (m : ℤ)) (by positivity) (by simp)
      convert hmem using 1
      push_cast
      ring
    obtain ⟨e, he⟩ := hden
    have hdvd : (2 : ℤ) ∣ (N : ℤ) ^ e := (dvd_mul_right _ _).trans he
    have hNodd' : Odd (N : ℤ) := by exact_mod_cast hNodd
    exact (Int.not_even_iff_odd.mpr hNodd'.pow) (even_iff_two_dvd.mpr hdvd)
  -- Sturm bounds an odd convolution coefficient, hence an odd selected coefficient.
  obtain ⟨r, hrBound, hrOdd⟩ : ∃ r, r ≤ u * (Gamma1 N).index ∧ ¬ (2 : ℤ) ∣ coeff r := by
    by_contra! hall
    apply hNotAll
    apply hSturm N (12 * u) hN hNodd F coeff hInt
    intro r hr
    apply hall r
    rwa [Nat.mul_assoc, Nat.mul_comm 12, mul_div_cancel_right₀ _ (by decide : (12 : ℕ) ≠ 0)] at hr
  obtain ⟨i, hi, hiu, hai⟩ : ∃ i ∈ Finset.range (r + 1), u ≤ i ∧ ¬ (2 : ℤ) ∣ a (r - i) := by
    by_contra! h
    apply hrOdd
    apply Finset.dvd_sum
    intro i hi
    by_cases hiu : i < u
    · simp [hdBelow i hiu]
    · exact dvd_mul_of_dvd_right (h i hi (le_of_not_gt hiu)) _
  let t := r - i
  have ht : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    exact hai (by change (2 : ℤ) ∣ a t; simp [this, ha₀])
  have htRes : (t : ℤ) ≡ b₀ [ZMOD (m : ℤ)] := by
    by_contra h
    exact hai (by simp [a, ← show t = r - i from rfl, h])
  have hOdd : (a t : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.mpr
    (Int.not_even_iff_odd.mp (fun h ↦ hai (even_iff_two_dvd.mp h)))
  have htBound : t + u ≤ u * (Gamma1 N).index := by
    have hir := Finset.mem_range.mp hi
    dsimp [t]
    omega
  refine ⟨t, ht, htRes, htBound, ?_⟩
  rw [show a t = c t from ite_eq_left htRes, show c t = ∑ n ∈ A, (L n).coeff t from rfl,
    Int.cast_sum] at hOdd
  rw [← hOdd]
  exact Finset.sum_congr rfl fun n hn ↦
    ((levelNineFaber_expansion n (hpos n hn)).2.2.2.2 t).symm

end PartitionParityEtaPowers.Shifts
