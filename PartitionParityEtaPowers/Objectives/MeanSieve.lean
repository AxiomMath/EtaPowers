/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.RingNF
import PartitionParityEtaPowers.Exponents.ColumnDensity
import PartitionParityEtaPowers.Exponents.ColumnDimension
import PartitionParityEtaPowers.Exponents.LargePrimeRemoval
import PartitionParityEtaPowers.Exponents.RestrictedColumn
import PartitionParityEtaPowers.Exponents.SieveCandidatesOn
import PartitionParityEtaPowers.Exponents.SurvivorParameters
import PartitionParityEtaPowers.Exponents.SieveCandidates
import PartitionParityEtaPowers.Exponents.SieveGeometry
import PartitionParityEtaPowers.Exponents.TwoStageSieve

/-!
# Mean Sieve

The statement of manuscript result `lem:mean-sieve`.
-/

public section

open Filter Finset
open scoped BigOperators

namespace PartitionParityEtaPowers

open Exponents

private theorem meanSieveInputs_mono {U U' : ℝ} (hU : U ≤ U') :
    meanSieveInputs U ⊆ meanSieveInputs U' := by
  intro t ht
  obtain ⟨ht, hmod⟩ := mem_filter.mp ht
  obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ht₁, ht₂.trans (Nat.floor_mono
    (div_le_div_of_nonneg_right hU (by norm_num)))⟩, hmod⟩


private theorem shiftSet_pos {F Sh : Finset ℕ} {j : ℕ} (hj : j ∈ shiftSet F Sh) : 0 < j :=
  (mem_filter.mp hj).2.1

private theorem shiftSet_primeFactors {F Sh : Finset ℕ} {j : ℕ} (hj : j ∈ shiftSet F Sh) :
    j.primeFactors ⊆ Sh := (mem_filter.mp hj).2.2.1

/-- Shifts of restricted data are prime to six, because the prime support of the data
consists of primes above three. -/
private theorem shiftSet_coprime_six {F Sh : Finset ℕ} (hSh : ∀ p ∈ Sh, 5 ≤ p) {j : ℕ}
    (hj : j ∈ shiftSet F Sh) : Nat.Coprime j 6 := by
  refine Nat.coprime_of_dvd fun p hp hpj hp6 ↦ ?_
  have hmem : p ∈ j.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpj, (shiftSet_pos hj).ne'⟩
  have h5 := hSh p (shiftSet_primeFactors hj hmem)
  have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hp6
  have hcase : p = 5 ∨ p = 6 := by omega
  rcases hcase with rfl | rfl
  · norm_num at hp6
  · exact absurd hp (by decide)

/-- Every prime factor of a shift divides the modulus. -/
private theorem shiftSet_dvd_modulus {F Sh : Finset ℕ} {j p : ℕ} (hp : p.Prime)
    (hj : j ∈ shiftSet F Sh) (hpj : p ∣ j) : p ∣ Sh.prod id := by
  have hmem : p ∈ j.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpj, (shiftSet_pos hj).ne'⟩
  exact Finset.dvd_prod_of_mem id (shiftSet_primeFactors hj hmem)

/-- Every prime factor of `6 J M` divides `6 M`, because the shifts are supported on the
prime support of the data. -/
private theorem prime_dvd_step_iff {F Sh : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hJne : (shiftSet F Sh).Nonempty)
    (hpd : p ∣ 6 * (shiftSet F Sh).sup id * Sh.prod id) : p ∣ 6 * Sh.prod id := by
  classical
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h6 | hJ
    · exact Dvd.dvd.mul_right h6 _
    · -- `p` divides the largest shift, hence the modulus
      obtain ⟨jmax, hjmax, hsupeq⟩ := Finset.exists_mem_eq_sup (shiftSet F Sh) hJne id
      rw [hsupeq] at hJ
      exact Dvd.dvd.mul_left (shiftSet_dvd_modulus hp hjmax hJ) 6
  · exact Dvd.dvd.mul_left h 6

/-- A prime with positive column density must be active in the quadratic CRT count.
Used in `lem:mean-sieve`. -/
private theorem positiveDensity_active {B ℓ t p : ℕ} {y : ℝ}
    (hg : 0 < columnDensity B ℓ t y (p : ℤ)) :
    5 ≤ p ∧ ((p : ℝ) < y ∨ IsSquare ((↑(B * ℓ) : ZMod p))) := by
  classical
  by_cases h : 5 ≤ p ∧ p.Prime
  · refine ⟨h.1, ?_⟩
    by_contra hneg
    have hneg' : ¬ ((p : ℝ) < y ∨ IsSquare ((B : ZMod p) * ℓ)) := by
      simpa only [Nat.cast_mul] using hneg
    simp only [columnDensity, Int.toNat_natCast, dite_eq_left h, ite_eq_right hneg',
      lt_irrefl] at hg
  · simp only [columnDensity, Int.toNat_natCast, dite_eq_right h, lt_irrefl] at hg

/-- A quadratic congruence at a prime has at most two roots, so the density is at most `2 / p`.
Used in `lem:mean-sieve`. -/
private theorem meanSieve_density_bounds (B ℓ t : ℕ) (y : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ columnDensity B ℓ t y (p : ℤ) ∧ columnDensity B ℓ t y (p : ℤ) ≤ 2 / (p : ℝ) := by
  classical
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  by_cases hp₅ : 5 ≤ p
  · let : Fact p.Prime := ⟨hp⟩
    simp only [columnDensity, Int.toNat_natCast, dite_eq_left (show 5 ≤ p ∧ p.Prime from ⟨hp₅, hp⟩)]
    split_ifs
    · let R := (univ : Finset (ZMod p)).filter (fun u ↦ u ^ 2 = -((B : ZMod p) * t))
      change 0 ≤ (R.card : ℝ) / p ∧ (R.card : ℝ) / p ≤ 2 / (p : ℝ)
      refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hp₀.le⟩
      suffices hR : R.card ≤ 2 by exact_mod_cast hR
      rcases R.eq_empty_or_nonempty with h | ⟨u, hu⟩
      · simp [h]
      · have hs : R ⊆ {u, -u} := by
          intro v hv
          have h := (mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm
          simpa using eq_or_eq_neg_of_sq_eq_sq v u h
        exact (card_le_card hs).trans (by simpa using card_insert_le u ({-u} : Finset (ZMod p)))
    · exact ⟨le_rfl, by positivity⟩
  · simp [columnDensity, hp₅, show 0 ≤ (2 : ℝ) / p by positivity]

private theorem meanSieve_crt (W y : ℝ) (B ℓ t : ℕ) (I J : Finset ℕ) (hIJ : Disjoint I J)
    (hp : ∀ p ∈ I ∪ J, p.Prime)
    (hactive : ∀ p ∈ I ∪ J, 5 ≤ p ∧ ((p : ℝ) < y ∨ IsSquare ((↑(B * ℓ) : ZMod p))))
    (m : ℕ) (hm : m ∈ ((I.prod id) * (J.prod id)).divisors) :
    |(((sieveColumns W B t).filter (fun d ↦ m ∣ d)).card : ℝ) -
      (sieveColumns W B t).card * ∏ p ∈ m.primeFactors, columnDensity B ℓ t y (p : ℤ)| ≤
      (2 : ℝ) ^ m.primeFactors.card := by
  have hprod : (I ∪ J).prod id = (I.prod id) * (J.prod id) := prod_union hIJ
  have hfac : ((I ∪ J).prod id).primeFactors = I ∪ J := Nat.primeFactors_prod hp
  have hsf : Squarefree ((I ∪ J).prod id) := by
    have h := Nat.squarefree_prod_primeFactors ((I ∪ J).prod id)
    rw [hfac] at h
    exact h
  rw [← hprod] at hm
  have hd := (Nat.mem_divisors.mp hm).1
  have hsub := Nat.primeFactors_mono hd hsf.ne_zero
  rw [hfac] at hsub
  exact sieveColumns_crt_discrepancy W B ℓ t y (hsf.squarefree_of_dvd hd)
    (fun p hp ↦ hactive p (hsub hp))

/-- `lem:mean-sieve`: for all but polylogarithmically many rows and at most
`√S` times a polylogarithmic factor exceptional inputs per remaining row, the
sieve keeps at least a constant times `W / (log Z)^2` columns. The roughness
exponent `θ` is absolute; all comparability bounds are fixed before `Z`. -/
@[blueprint "lem_mean_sieve"]
theorem exists_meanSieve_exceptional_sets
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    ∃ θ > (0 : ℝ), ∀ x : ℝ, 1 / 4 < x → x < 1 / 3 → ∀ C₄ : ℝ, 0 < C₄ →
        ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ A : ℕ, ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
          let S := rowInputScale 1 Z x
          ∀ (U : ℝ) (B : ℕ), S / (Real.log Z) ^ C₄ ≤ U → U ≤ S →
            Z ^ (1 / 2 - x) / 4 ≤ (B : ℝ) → (B : ℝ) ≤ Z ^ x → IsPowerOfFour B →
            ∃ badRows : Finset ℕ, badRows ⊆ shiftIntervalPrimes (rowPrimeScale Z x) ∧
              (badRows.card : ℝ) ≤ C * (Real.log Z) ^ A ∧
              ∀ ℓ ∈ shiftIntervalPrimes (rowPrimeScale Z x), ℓ ∉ badRows →
                Nat.Coprime ℓ 6 →
                ∃ badInputs : Finset ℕ, badInputs ⊆ meanSieveInputs U ∧
                  (badInputs.card : ℝ) ≤ C * Real.sqrt S * (Real.log Z) ^ A ∧
                  ∀ t ∈ meanSieveInputs U, t ∉ badInputs →
                    c * Real.sqrt ((B : ℝ) * U) / (Real.log Z) ^ 2 ≤
                      (meanSieveCount Z θ U B ℓ t : ℝ) := by
  classical
  obtain ⟨K, hK, cV, hcV, hDimension⟩ := columnDimension
  obtain ⟨θ, hθ, cS, hcS, hSieve⟩ := twoStageLowerSieve hHalfDimensionalLowerSieve hK
    (show 0 < (1 : ℝ) by norm_num) hcV
  obtain ⟨C, hC, A, hDimension⟩ := hDimension θ hθ.1 hθ.2
  let c := cS / 100
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨θ, hθ.1, fun x hx hx' C₄ hC₄ ↦ ?_⟩
  have hδ : (0 : ℝ) < 2 / 3 - 2 * x := by linarith only [hx']
  have hGeometry := sieveGeometry hx'.le hδ (le_refl _) hθ.2
    (show 0 < (2 : ℝ) by norm_num) hc (show (1 : ℝ) ≤ 100 by norm_num) 150
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp ((hDimension x hx hx').and (hSieve.and
    (hGeometry.and (eventually_mul_log_rpow_le_rpow (C₄ := C₄) hδ 1))))
  refine ⟨c, hc, C, hC, A, max 2 Z₁, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro Z hZ S U B hU hUS hBlo hBhi hB
  obtain ⟨hDimension, hSieve, ⟨hZpos, hGeometry⟩, hlogK⟩ :=
    hZ₁ Z ((le_max_right _ _).trans hZ)
  have hSval : S = rowInputScale 1 Z x := rfl
  have hUgeo : Z ^ (-(2 / 3 - 2 * x)) * rowInputScale 1 Z x ≤ U := by
    refine le_trans ?_ hU
    rw [hSval]
    have hZ0 : (0 : ℝ) < Z := zero_lt_one.trans hZpos
    have hlog : 0 < Real.log Z := Real.log_pos hZpos
    have hR1 : (0 : ℝ) < rowInputScale 1 Z x := by
      unfold rowInputScale rowPrimeScale
      positivity
    have hLP : (0 : ℝ) < (Real.log Z) ^ C₄ := Real.rpow_pos_of_pos hlog _
    have hZd : (0 : ℝ) < Z ^ (2 / 3 - 2 * x) := Real.rpow_pos_of_pos hZ0 _
    rw [Real.rpow_neg hZ0.le, le_div_iff₀ hLP]
    calc (Z ^ (2 / 3 - 2 * x))⁻¹ * rowInputScale 1 Z x * (Real.log Z) ^ C₄
        ≤ (Z ^ (2 / 3 - 2 * x))⁻¹ * rowInputScale 1 Z x * Z ^ (2 / 3 - 2 * x) :=
          mul_le_mul_of_nonneg_left (by rw [one_mul] at hlogK; exact hlogK) (by positivity)
      _ = rowInputScale 1 Z x := by field_simp
  let y := Z ^ θ
  let V := Real.sqrt (2 * (B : ℝ) * rowPrimeScale Z x)
  let W := Real.sqrt ((B : ℝ) * U)
  let z := V * Z ^ (1 / 96 : ℝ)
  obtain ⟨hUpos, hB₁, _, hV150, hVW, hVz, hyz, hzZ, hLevel, _, hLoss⟩ := hGeometry U B hUgeo hBlo hBhi
  have hW150 : 150 ≤ W := hV150.trans hVW
  have hsub : meanSieveInputs U ⊆ meanSieveInputs (4 * S) :=
    meanSieveInputs_mono (by linarith only [hUpos, hUS])
  obtain ⟨E, hE, hEcard, hGoodRows⟩ := hDimension z hyz hzZ B hB
  refine ⟨E, hE, hEcard, fun ℓ hℓ hℓE _ ↦ ?_⟩
  obtain ⟨F, _, hFcard, hGoodInputs⟩ := hGoodRows ℓ hℓ hℓE
  let bad := meanSieveInputs U ∩ F
  have hbadcard : (bad.card : ℝ) ≤ F.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
  refine ⟨bad, inter_subset_left, hbadcard.trans hFcard, fun t ht htBad ↦ ?_⟩
  have htF : t ∉ F := fun h ↦ htBad (mem_inter.mpr ⟨ht, h⟩)
  have htmod : t ≡ 19 [MOD 24] := (mem_filter.mp ht).2
  let g (p : ℕ) := columnDensity B ℓ t y (p : ℤ)
  let P₀ := (Nat.primesBelow ⌈y⌉₊).filter (fun p ↦ 5 ≤ p)
  let P := (Nat.primesBelow ⌈z⌉₊).filter (fun p : ℕ ↦ y ≤ (p : ℝ) ∧ 0 < g p)
  obtain ⟨hDim, hProd⟩ := hGoodInputs t (hsub ht) htF
  have hp₀ {p : ℕ} (hp : p ∈ P₀) : p.Prime ∧ 5 ≤ p ∧ (p : ℝ) < y := by
    obtain ⟨hp, hp₅⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesBelow.mp hp).2, hp₅, Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hp).1⟩
  have hp₁ {p : ℕ} (hp : p ∈ P) : p.Prime ∧ y ≤ (p : ℝ) ∧ (p : ℝ) < z ∧ 0 < g p := by
    obtain ⟨hp, hpy, hpg⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesBelow.mp hp).2, hpy, Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hp).1, hpg⟩
  have hP : ∀ p ∈ P, p.Prime ∧ 0 < g p ∧ g p < 1 := by
    intro p hp
    obtain ⟨hprime, _, _, hg⟩ := hp₁ hp
    have h₅ : (5 : ℝ) ≤ p := by exact_mod_cast (positiveDensity_active hg).1
    have hlt : 2 / (p : ℝ) < 1 :=
      (div_lt_iff₀ (by linarith only [h₅])).mpr (by linarith only [h₅])
    exact ⟨hprime, hg, (meanSieve_density_bounds B ℓ t y hprime).2.trans_lt hlt⟩
  have hRange : ∀ p ∈ P, y ≤ (p : ℝ) ∧ (p : ℝ) < z := fun _ hp ↦
    ⟨(hp₁ hp).2.1, (hp₁ hp).2.2.1⟩
  have hCut : P.filter (fun p : ℕ ↦ (p : ℝ) < z) = P :=
    filter_true_of_mem (fun p hp ↦ (hRange p hp).2)
  have hCut₂ : P.filter (fun p : ℕ ↦ (2 : ℝ) ≤ p ∧ (p : ℝ) < z) = P := by
    apply filter_true_of_mem
    intro p hp
    have h₅ : (5 : ℝ) ≤ p := by exact_mod_cast (positiveDensity_active (hP p hp).2.1).1
    exact ⟨by linarith only [h₅], (hRange p hp).2⟩
  change cV * Real.sqrt θ ≤ Inputs.sieveLocalProduct P g 2 z at hProd
  rw [Inputs.sieveLocalProduct, hCut₂] at hProd
  have hdis : Disjoint P₀ P :=
    disjoint_left.mpr (fun p hp hp' ↦ (hp₀ hp).2.2.not_ge (hRange p hp').1)
  have hCRT := meanSieve_crt W y B ℓ t P₀ P hdis
    (fun p hp ↦ (mem_union.mp hp).elim (fun hp ↦ (hp₀ hp).1) (fun hp ↦ (hP p hp).1))
    (fun p hp ↦ (mem_union.mp hp).elim (fun hp ↦ ⟨(hp₀ hp).2.1, Or.inl (hp₀ hp).2.2⟩)
      (fun hp ↦ positiveDensity_active (hP p hp).2.1))
  let D := sieveColumns W B t
  have hN : W / 50 ≤ (D.card : ℝ) := by
    simpa only [D, sieveColumns_card] using sieveCandidates_card_ge hW150
  have hN' : W / 100 ≤ (D.card : ℝ) := by linarith only [hW150, hN]
  have hS := hSieve z D P g hyz hzZ hRange hP hDim
    (fun p hp ↦ meanSieve_density_bounds B ℓ t y (hp₀ hp).1) hProd (hLevel.trans hN')
    (fun m hm ↦ by simpa only [D, g, one_mul] using hCRT m hm)
  let D₀ := D.filter (fun d ↦ d.Coprime (P₀.prod id))
  let D₁ := D₀.filter (fun d ↦ d.Coprime (P.prod id))
  change cS * (D.card : ℝ) / (Real.log Z) ^ 2 ≤ (Inputs.siftedCard D₀ P z : ℝ) at hS
  rw [Inputs.siftedCard, Inputs.sievePrimeProduct, hCut] at hS
  have hCard : cS * (D.card : ℝ) / (Real.log Z) ^ 2 ≤ (D₁.card : ℝ) := hS
  -- Every positive-density prime below `z` occurs in one of the two sifted sets.
  have hAvoid (d : ℕ) (hd : d ∈ D₁) (p : ℕ) (hp : p.Prime) (hpz : (p : ℝ) < z)
      (hg : 0 < g p) : ¬p ∣ d := by
    by_cases hpy : (p : ℝ) < y
    · have hpP₀ : p ∈ P₀ := mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hpy, hp⟩, (positiveDensity_active hg).1⟩
      exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_prod_right_iff.mp
        (mem_filter.mp (mem_filter.mp hd).1).2 p hpP₀).symm)
    · have hpP : p ∈ P := mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hpz, hp⟩, le_of_not_gt hpy, hg⟩
      exact hp.coprime_iff_not_dvd.mp
        ((Nat.coprime_prod_right_iff.mp (mem_filter.mp hd).2 p hpP).symm)
  have hℓV : Real.sqrt (↑(B * ℓ : ℕ) : ℝ) ≤ V := by
    have hrow := hℓ
    simp only [shiftIntervalPrimes, mem_filter, mem_Icc] at hrow
    have hℓreal : (ℓ : ℝ) ≤ 2 * rowPrimeScale Z x :=
      (Nat.cast_le.mpr hrow.1.2).trans (Nat.floor_le (by
        unfold rowPrimeScale
        positivity))
    apply Real.sqrt_le_sqrt
    rw [Nat.cast_mul]
    calc
      _ ≤ (B : ℝ) * (2 * rowPrimeScale Z x) := mul_le_mul_of_nonneg_left hℓreal (by positivity)
      _ = _ := by ring
  have hLate := meanSieveCount_ge_filtered_columns hB hB₁ htmod hℓV hVz hyz.le
    D₁ ((filter_subset _ _).trans (filter_subset _ _)) hAvoid
  have hMain : 2 * (c * W / (Real.log Z) ^ 2) ≤ (D₁.card : ℝ) := calc
    _ = cS * (W / 50) / (Real.log Z) ^ 2 := by dsimp [c]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN hcS.le)
      (sq_nonneg _)).trans hCard
  change D₁.card - 2 * V * (W / z + 1) ≤ (meanSieveCount Z θ U B ℓ t : ℝ) at hLate
  change c * W / (Real.log Z) ^ 2 ≤ (meanSieveCount Z θ U B ℓ t : ℝ)
  linarith only [hMain, hLoss, hLate]

private theorem meanSieveOn_crt (W y : ℝ) (B ℓ t step κ : ℕ) (hstep : 0 < step)
    (I Jp : Finset ℕ) (hIJ : Disjoint I Jp) (hp : ∀ p ∈ I ∪ Jp, p.Prime)
    (hactive : ∀ p ∈ I ∪ Jp, 5 ≤ p ∧ ((p : ℝ) < y ∨ IsSquare ((↑(B * ℓ) : ZMod p))))
    (m : ℕ) (hm : m ∈ ((I.prod id) * (Jp.prod id)).divisors)
    (hmcop : Nat.Coprime step m) :
    |(((sieveCandidatesOn W step κ).filter (fun u ↦ m ∣ B * t + u ^ 2)).card : ℝ) -
      (sieveCandidatesOn W step κ).card *
        ∏ p ∈ m.primeFactors, columnDensity B ℓ t y (p : ℤ)| ≤
      2 * (2 : ℝ) ^ m.primeFactors.card := by
  have hprod : (I ∪ Jp).prod id = (I.prod id) * (Jp.prod id) := prod_union hIJ
  have hfac : ((I ∪ Jp).prod id).primeFactors = I ∪ Jp := Nat.primeFactors_prod hp
  have hsf : Squarefree ((I ∪ Jp).prod id) := by
    have h := Nat.squarefree_prod_primeFactors ((I ∪ Jp).prod id)
    rw [hfac] at h
    exact h
  rw [← hprod] at hm
  have hd := (Nat.mem_divisors.mp hm).1
  have hsub := Nat.primeFactors_mono hd hsf.ne_zero
  rw [hfac] at hsub
  exact sieveCandidatesOn_crt_discrepancy W B ℓ t y (hsf.squarefree_of_dvd hd) hstep hmcop
    (fun p hp ↦ hactive p (hsub hp))

private theorem sieveLocalProduct_congr {P : Finset ℕ} {g g' : ℕ → ℝ}
    (h : ∀ p ∈ P, g p = g' p) (w z : ℝ) :
    Inputs.sieveLocalProduct P g w z = Inputs.sieveLocalProduct P g' w z :=
  Finset.prod_congr rfl fun p hp ↦ by rw [h p (Finset.mem_filter.mp hp).1]

private theorem hasSieveDimension_congr {P : Finset ℕ} {g g' : ℕ → ℝ} {κ Kd : ℝ}
    (h : ∀ p ∈ P, g p = g' p) (hd : Inputs.HasSieveDimension P g κ Kd) :
    Inputs.HasSieveDimension P g' κ Kd := fun w z hw hwz ↦ by
  rw [← sieveLocalProduct_congr h w z]
  exact hd w z hw hwz

set_option maxHeartbeats 4000000 in
/-- The revised `lem:mean-sieve`, for restricted data.  The scale constant `K` of
`sec:inputs` is required to dominate the largest shift: that is what keeps the twisted
argument `c * ℓ * t` below `Z / 2`, exactly as `K` keeps `ℓ * t` below `Z / K` there. -/
@[blueprint "lem_mean_sieve"]
theorem exists_meanSieve_exceptional_sets_on
    (hHalfDimensionalLowerSieve : Inputs.MatomakiHalfDimensionalLowerSieve) :
    ∃ θ > (0 : ℝ), ∀ (F Sh : Finset ℕ), (∀ p ∈ Sh, 5 ≤ p) →
      HasCommonSquarefreePart (shiftSet F Sh) →
      ∀ K x : ℝ, (((shiftSet F Sh).sup id : ℕ) : ℝ) ≤ K → 1 ≤ K →
        1 / 4 < x → x < 1 / 3 → ∀ C₄ : ℝ, 0 < C₄ →
          ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ A : ℕ, ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
            let S := rowInputScale K Z x
            let M := Sh.prod id
            let J := (shiftSet F Sh).sup id
            ∀ (U : ℝ) (B : ℕ), S / (Real.log Z) ^ C₄ ≤ U → U ≤ S →
              Z ^ (1 / 2 - x) / 4 ≤ (B : ℝ) → (B : ℝ) ≤ Z ^ x → IsPowerOfFour B →
              ∃ badRows : Finset ℕ, badRows ⊆ shiftIntervalPrimes (rowPrimeScale Z x) ∧
                (badRows.card : ℝ) ≤ C * (Real.log Z) ^ A ∧
                ∀ ℓ ∈ shiftIntervalPrimes (rowPrimeScale Z x), ℓ ∉ badRows →
                  Nat.Coprime ℓ (6 * M) →
                  ∃ badInputs : Finset ℕ, badInputs ⊆ meanSieveInputs U ∧
                    (badInputs.card : ℝ) ≤ C * Real.sqrt S * (Real.log Z) ^ A ∧
                    ∀ t ∈ meanSieveInputs U, t ∉ badInputs →
                      ∀ κ : ℕ, MeanSieveClass J M B t κ →
                        c * Real.sqrt ((B : ℝ) * U) / (Real.log Z) ^ 2 ≤
                          (meanSieveCountOn Z θ U (shiftSet F Sh) M κ B ℓ t : ℝ) := by
  classical
  obtain ⟨Kdim, hKdim, cV, hcV, hDimensionAll⟩ := columnDimensionOn
  obtain ⟨θ, hθ, cS, hcS, hSieve⟩ := twoStageLowerSieve hHalfDimensionalLowerSieve hKdim
    (show (0 : ℝ) < 2 by norm_num) hcV
  refine ⟨θ, hθ.1, ?_⟩
  intro F Sh hSh hsq K x hJK hK hx hx' C₄ hC₄
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  have hMmpos : 0 < Sh.prod id := Finset.prod_pos fun p hp ↦ by
    have h := hSh p hp
    simpa using (by omega : 0 < p)
  by_cases hJne : (shiftSet F Sh).Nonempty
  · -- The substantive case.
    obtain ⟨j₀, hj₀⟩ := id hJne
    have hj₀pos : 0 < j₀ := shiftSet_pos hj₀
    obtain ⟨cpart, hcpos, hcsf, hcdvd, hrep⟩ := exists_common_squarefree_part hj₀ hj₀pos hsq
    choose! av bv havpos hbvpos havbv using hrep
    have hcop6 : Nat.Coprime cpart 6 :=
      Nat.Coprime.coprime_dvd_left hcdvd (shiftSet_coprime_six hSh hj₀)
    have hcodd : Odd cpart := by
      rw [Nat.odd_iff]
      by_contra hev
      have h2 : (2 : ℕ) ∣ cpart := by omega
      have hg : (2 : ℕ) ∣ Nat.gcd cpart 6 := Nat.dvd_gcd h2 (by norm_num)
      rw [hcop6] at hg
      omega
    have hcleK : (cpart : ℝ) ≤ K := by
      have h1 : cpart ≤ j₀ := Nat.le_of_dvd hj₀pos hcdvd
      have h2 : j₀ ≤ (shiftSet F Sh).sup id := Finset.le_sup (f := id) hj₀
      exact le_trans (by exact_mod_cast h1.trans h2) hJK
    obtain ⟨Cdim, hCdim, Adim, hDimension⟩ :=
      hDimensionAll cpart hcpos hcodd hcsf θ hθ.1 hθ.2
    set J := (shiftSet F Sh).sup id with hJdef
    set Mm := Sh.prod id with hMmdef
    have hJpos : 0 < J := lt_of_lt_of_le hj₀pos (Finset.le_sup (f := id) hj₀)
    set step := 6 * J * Mm with hstepdef
    have hsteppos : 0 < step := Nat.mul_pos (by omega) hMmpos
    have hstepR : (1 : ℝ) ≤ step := by exact_mod_cast hsteppos
    set Amax := ∏ j ∈ shiftSet F Sh, (av j * bv j) with hAmaxdef
    have hAmaxpos : 0 < Amax :=
      Finset.prod_pos fun j hj ↦ Nat.mul_pos (havpos j hj) (hbvpos j hj)
    set Jcard := (shiftSet F Sh).card with hJcarddef
    set cc := cS / (100 * step) with hccdef
    have hcc : 0 < cc := by
      have hd : (0 : ℝ) < 100 * step := by positivity
      exact div_pos hcS hd
    set Cgeo := (Jcard : ℝ) * 2 * Real.sqrt J + 1 with hCgeodef
    have hCgeo : 0 < Cgeo := by positivity
    have hN1 : (1 : ℝ) ≤ 50 * step := by nlinarith [hstepR]
    have hδ : (0 : ℝ) < 2 / 3 - 2 * x := by linarith only [hx']
    have hGeometry := sieveGeometry (x := x) (δ := 2 / 3 - 2 * x) hx'.le hδ (le_refl _)
      hθ.2 hCgeo hcc hN1 (150 * step)
    have hExtra : ∀ᶠ Z : ℝ in atTop,
        Real.sqrt J < Z ^ (1 / 96 : ℝ) ∧ (Amax : ℝ) < Z ^ θ ∧ (step : ℝ) < Z ^ θ ∧
          K * (Real.log Z) ^ C₄ ≤ Z ^ (2 / 3 - 2 * x) := by
      filter_upwards
        [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 96)).eventually_gt_atTop
          (Real.sqrt J),
         (tendsto_rpow_atTop hθ.1).eventually_gt_atTop ((Amax : ℝ)),
         (tendsto_rpow_atTop hθ.1).eventually_gt_atTop ((step : ℝ)),
         eventually_mul_log_rpow_le_rpow (C₄ := C₄) hδ K]
        with Z h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp
      (((hDimension x hx hx' K hcleK).and hSieve).and (hGeometry.and hExtra))
    refine ⟨cc, hcc, Cdim, hCdim, Adim, max 2 Z₁,
      lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    intro Z hZ S Mm' J' U B hU hUS hBlo hBhi hB
    obtain ⟨⟨hDim0, hSieve0⟩, ⟨hZpos, hGeom0⟩, hsqJ, hAmaxZ, hstepZ, hlogK⟩ :=
      hZ₁ Z ((le_max_right _ _).trans hZ)
    -- geometry at this scale
    have hSval : S = rowInputScale K Z x := rfl
    have hUgeo : Z ^ (-(2 / 3 - 2 * x)) * rowInputScale 1 Z x ≤ U := by
      refine le_trans ?_ hU
      rw [hSval]
      have hZ0 : (0 : ℝ) < Z := zero_lt_one.trans hZpos
      have hlog : 0 < Real.log Z := Real.log_pos hZpos
      have hR1 : (0 : ℝ) < rowInputScale 1 Z x := by
        unfold rowInputScale rowPrimeScale
        positivity
      have hS1 : rowInputScale K Z x = rowInputScale 1 Z x / K := by
        unfold rowInputScale
        field_simp
      have hLP : (0 : ℝ) < (Real.log Z) ^ C₄ := Real.rpow_pos_of_pos hlog _
      have hZd : (0 : ℝ) < Z ^ (2 / 3 - 2 * x) := Real.rpow_pos_of_pos hZ0 _
      rw [hS1, Real.rpow_neg hZ0.le, div_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < K * (Real.log Z) ^ C₄)]
      calc (Z ^ (2 / 3 - 2 * x))⁻¹ * rowInputScale 1 Z x * (K * (Real.log Z) ^ C₄)
          ≤ (Z ^ (2 / 3 - 2 * x))⁻¹ * rowInputScale 1 Z x * Z ^ (2 / 3 - 2 * x) :=
            mul_le_mul_of_nonneg_left hlogK (by positivity)
        _ = rowInputScale 1 Z x := by field_simp
    obtain ⟨hUpos, hB₁, hVpos, hM150, hVW, hVz, hyz, hzZ, hLevel, _, hLoss⟩ :=
      hGeom0 U B hUgeo hBlo hBhi
    set P := rowPrimeScale Z x with hPdef
    set W := Real.sqrt ((B : ℝ) * U) with hWdef
    set V := Real.sqrt (2 * (B : ℝ) * P) with hVdef
    set z := V * Z ^ (1 / 96 : ℝ) with hzdef
    set y := Z ^ θ with hydef
    have hWnn : (0 : ℝ) ≤ W := Real.sqrt_nonneg _
    -- the restricted data has `150 * step ≤ W`
    have hW150 : (150 : ℝ) * step ≤ W := hM150.trans hVW
    -- exceptional rows and inputs come straight from the dimension estimate
    obtain ⟨E, hE, hEcard, hGoodRows⟩ := hDim0 z hyz hzZ B hB
    refine ⟨E, hE, hEcard, fun ℓ hℓ hℓE hℓcop ↦ ?_⟩
    obtain ⟨Fin0, _, hFcard, hGoodInputs⟩ := hGoodRows ℓ hℓ hℓE
    have hsub : meanSieveInputs U ⊆ meanSieveInputs (4 * S) :=
      meanSieveInputs_mono (by linarith only [hUpos, hUS])
    set bad := meanSieveInputs U ∩ Fin0 with hbaddef
    have hbadcard : (bad.card : ℝ) ≤ Fin0.card :=
      Nat.cast_le.mpr (card_le_card inter_subset_right)
    refine ⟨bad, inter_subset_left, hbadcard.trans hFcard, fun t ht htBad κ hclass ↦ ?_⟩
    have htF : t ∉ Fin0 := fun h ↦ htBad (mem_inter.mpr ⟨ht, h⟩)
    have htmod : t ≡ 19 [MOD 24] := (mem_filter.mp ht).2
    have htpos : 0 < t := (mem_Icc.mp (mem_filter.mp ht).1).1
    obtain ⟨hDimℓt, hProd⟩ := hGoodInputs t (hsub ht) htF
    -- The sieving density: zero at the primes of the data, the column density elsewhere.
    let graw := fun p : ℕ ↦ columnDensity B (cpart * ℓ) t y (p : ℤ)
    let g := fun p : ℕ ↦ if p ∣ 6 * Mm then 0 else graw p
    let P₀ := (Nat.primesBelow ⌈y⌉₊).filter (fun p ↦ 5 ≤ p)
    let Pset := (Nat.primesBelow ⌈z⌉₊).filter
      (fun p : ℕ ↦ y ≤ (p : ℝ) ∧ 0 < graw p)
    have h6Mmstep : (6 : ℕ) * Mm ≤ step := by
      have h1 : 6 * 1 ≤ 6 * J := Nat.mul_le_mul_left 6 hJpos
      have h2 : (6 * 1) * Mm ≤ (6 * J) * Mm := Nat.mul_le_mul_right _ h1
      simpa [hstepdef] using h2
    have hbignotdvd : ∀ p : ℕ, y ≤ (p : ℝ) → ¬ p ∣ 6 * Mm := by
      intro p hpy hdvd
      have hle : p ≤ 6 * Mm := Nat.le_of_dvd (Nat.mul_pos (by norm_num) hMmpos) hdvd
      have h1 : (p : ℝ) ≤ ((6 * Mm : ℕ) : ℝ) := by exact_mod_cast hle
      have h2 : ((6 * Mm : ℕ) : ℝ) ≤ (step : ℝ) := by exact_mod_cast h6Mmstep
      linarith [hstepZ, hpy]
    have hgeq : ∀ p ∈ Pset, graw p = g p := by
      intro p hp
      have hpy : y ≤ (p : ℝ) := (mem_filter.mp hp).2.1
      show graw p = if p ∣ 6 * Mm then 0 else graw p
      rw [if_neg (hbignotdvd p hpy)]
    -- the two sieve inputs transfer to the modified density
    have hDimG : Inputs.HasSieveDimension Pset g (1 / 2) Kdim :=
      hasSieveDimension_congr hgeq hDimℓt
    have hProdG : cV * Real.sqrt θ ≤ Inputs.sieveLocalProduct Pset g 2 z := by
      rw [← sieveLocalProduct_congr hgeq]
      exact hProd
    -- basic facts about the sieve primes
    have hp₀ : ∀ {p : ℕ}, p ∈ P₀ → p.Prime ∧ 5 ≤ p ∧ (p : ℝ) < y := by
      intro p hp
      obtain ⟨hp, hp₅⟩ := mem_filter.mp hp
      exact ⟨(Nat.mem_primesBelow.mp hp).2, hp₅, Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hp).1⟩
    have hp₁ : ∀ {p : ℕ}, p ∈ Pset → p.Prime ∧ y ≤ (p : ℝ) ∧ (p : ℝ) < z ∧ 0 < graw p := by
      intro p hp
      obtain ⟨hp, hpy, hpg⟩ := mem_filter.mp hp
      exact ⟨(Nat.mem_primesBelow.mp hp).2, hpy, Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hp).1, hpg⟩
    have hP : ∀ p ∈ Pset, p.Prime ∧ 0 < g p ∧ g p < 1 := by
      intro p hp
      obtain ⟨hprime, _, _, hg⟩ := hp₁ hp
      have h₅ : (5 : ℝ) ≤ p := by exact_mod_cast (positiveDensity_active hg).1
      have hlt : 2 / (p : ℝ) < 1 :=
        (div_lt_iff₀ (by linarith only [h₅])).mpr (by linarith only [h₅])
      rw [← hgeq p hp]
      exact ⟨hprime, hg, (meanSieve_density_bounds B (cpart * ℓ) t y hprime).2.trans_lt hlt⟩
    have hRange : ∀ p ∈ Pset, y ≤ (p : ℝ) ∧ (p : ℝ) < z := fun _ hp ↦
      ⟨(hp₁ hp).2.1, (hp₁ hp).2.2.1⟩
    have hCut : Pset.filter (fun p : ℕ ↦ (p : ℝ) < z) = Pset :=
      filter_true_of_mem (fun p hp ↦ (hRange p hp).2)
    have hCut₂ : Pset.filter (fun p : ℕ ↦ (2 : ℝ) ≤ p ∧ (p : ℝ) < z) = Pset := by
      apply filter_true_of_mem
      intro p hp
      have h₅ : (5 : ℝ) ≤ p := by exact_mod_cast (positiveDensity_active (hp₁ hp).2.2.2).1
      exact ⟨by linarith only [h₅], (hRange p hp).2⟩
    have hP₀bounds : ∀ p ∈ P₀, 0 ≤ g p ∧ g p ≤ 2 / (p : ℝ) := by
      intro p hp
      obtain ⟨hprime, hp₅, _⟩ := hp₀ hp
      have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      by_cases hdvd : p ∣ 6 * Mm
      · have hgz : g p = 0 := by
          show (if p ∣ 6 * Mm then 0 else graw p) = 0
          rw [if_pos hdvd]
        rw [hgz]
        exact ⟨le_rfl, by positivity⟩
      · have hgr : g p = graw p := by
          show (if p ∣ 6 * Mm then 0 else graw p) = graw p
          rw [if_neg hdvd]
        rw [hgr]
        exact meanSieve_density_bounds B (cpart * ℓ) t y hprime
    have hdis : Disjoint P₀ Pset :=
      disjoint_left.mpr (fun p hp hp' ↦ (hp₀ hp).2.2.not_ge (hRange p hp').1)
    -- the restricted columns
    let cand := sieveCandidatesOn W step κ
    let fcol := fun u : ℕ ↦ (B * t + u ^ 2) / J
    have hJdvdu : ∀ u ∈ cand, J ∣ B * t + u ^ 2 := fun u hu ↦
      (hclass u ((mem_sieveCandidatesOn_iff hWnn).mp hu).1).2.1
    have hcop6Mm : ∀ u ∈ cand, (fcol u).Coprime (6 * Mm) := fun u hu ↦
      (hclass u ((mem_sieveCandidatesOn_iff hWnn).mp hu).1).2.2
    have hfinj : Set.InjOn fcol ↑cand := by
      intro u hu u' hu' he
      have h1 : J * fcol u = B * t + u ^ 2 := Nat.mul_div_cancel' (hJdvdu u (mem_coe.mp hu))
      have h2 : J * fcol u' = B * t + u' ^ 2 := Nat.mul_div_cancel' (hJdvdu u' (mem_coe.mp hu'))
      have hsq : u ^ 2 = u' ^ 2 := by
        have hsum : B * t + u ^ 2 = B * t + u' ^ 2 := by rw [← h1, ← h2, he]
        omega
      exact Nat.pow_left_injective (show (2 : ℕ) ≠ 0 by decide) hsq
    let D := cand.image fcol
    have hDcard : D.card = cand.card := card_image_of_injOn hfinj
    have hNcount : W / (50 * step) ≤ (D.card : ℝ) := by
      rw [hDcard]
      exact sieveCandidatesOn_card_ge hsteppos hW150
    have hLevelD : z ^ (9 / 8 : ℝ) * Z ^ (1 / 12 : ℝ) ≤ (D.card : ℝ) :=
      hLevel.trans hNcount
    -- divisibility transfers between the column and the quadratic
    have hdvdiff : ∀ n : ℕ, Nat.Coprime n J → ∀ u ∈ cand,
        (n ∣ fcol u ↔ n ∣ B * t + u ^ 2) := by
      intro n hn u hu
      constructor
      · intro h
        exact h.trans ⟨J, (Nat.div_mul_cancel (hJdvdu u hu)).symm⟩
      · intro h
        have hd : n ∣ J * fcol u := by rwa [Nat.mul_div_cancel' (hJdvdu u hu)]
        exact Nat.Coprime.dvd_of_dvd_mul_left hn hd
    have hfiltercard : ∀ n : ℕ, Nat.Coprime n J →
        (D.filter (fun d ↦ n ∣ d)).card
          = (cand.filter (fun u ↦ n ∣ B * t + u ^ 2)).card := by
      intro n hn
      simp only [D]
      rw [filter_image,
        card_image_of_injOn (hfinj.mono (by intro u hu; exact (mem_filter.mp (mem_coe.mp hu)).1))]
      congr 1
      ext u
      simp only [mem_filter]
      exact and_congr_right fun hu ↦ hdvdiff n hn u hu
    have hn0dvd : ∀ n ∈ ((P₀.prod id) * (Pset.prod id)).divisors, n ≠ 0 := by
      intro n hn
      rintro rfl
      exact (Nat.mem_divisors.mp hn).2 (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp hn).1)
    have hCRT : ∀ n ∈ ((P₀.prod id) * (Pset.prod id)).divisors,
        |((D.filter (fun d ↦ n ∣ d)).card : ℝ) - D.card * ∏ p ∈ n.primeFactors, g p| ≤
          2 * (2 : ℝ) ^ n.primeFactors.card := by
      intro n hn
      have hn0 := hn0dvd n hn
      by_cases hbad : ∃ p ∈ n.primeFactors, p ∣ 6 * Mm
      · obtain ⟨p, hp, hpd⟩ := hbad
        have hgp : g p = 0 := by
          show (if p ∣ 6 * Mm then 0 else graw p) = 0
          rw [if_pos hpd]
        have hprod : (∏ q ∈ n.primeFactors, g q) = 0 := Finset.prod_eq_zero hp hgp
        have hempty : D.filter (fun d ↦ n ∣ d) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun d hd ↦ ?_
          obtain ⟨hdD, hdvd⟩ := mem_filter.mp hd
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hdD
          have hpu : p ∣ fcol u := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
          have hg : p ∣ Nat.gcd (fcol u) (6 * Mm) := Nat.dvd_gcd hpu hpd
          rw [hcop6Mm u hu] at hg
          exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hg
        rw [hempty, hprod]
        simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
        positivity
      · push_neg at hbad
        have hncopstep : Nat.Coprime step n :=
          Nat.coprime_of_dvd fun p hpp hps hpn ↦
            hbad p (Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn0⟩) (prime_dvd_step_iff hpp hJne hps)
        have hnJ : Nat.Coprime n J := by
          refine Nat.coprime_of_dvd fun p hpp hpn hpJ ↦ ?_
          obtain ⟨jmax, hjmax, hsupeq⟩ := Finset.exists_mem_eq_sup (shiftSet F Sh) hJne id
          rw [hJdef, hsupeq] at hpJ
          exact hbad p (Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn0⟩)
            (Dvd.dvd.mul_left (shiftSet_dvd_modulus hpp hjmax hpJ) 6)
        have hgdensity : ∀ p ∈ n.primeFactors,
            g p = columnDensity B (cpart * ℓ) t y (p : ℤ) := by
          intro p hp
          show (if p ∣ 6 * Mm then 0 else graw p) = _
          rw [if_neg (hbad p hp)]
        rw [hfiltercard n hnJ, hDcard, Finset.prod_congr rfl hgdensity]
        refine meanSieveOn_crt W y B (cpart * ℓ) t step κ hsteppos P₀ Pset hdis ?_ ?_ n hn
          hncopstep
        · intro p hp
          rcases mem_union.mp hp with h | h
          · exact (hp₀ h).1
          · exact (hP p h).1
        · intro p hp
          rcases mem_union.mp hp with h | h
          · exact ⟨(hp₀ h).2.1, Or.inl (hp₀ h).2.2⟩
          · exact positiveDensity_active (hp₁ h).2.2.2
    have hProdFinal : cV * Real.sqrt θ ≤ ∏ p ∈ Pset, (1 - g p) := by
      rw [Inputs.sieveLocalProduct, hCut₂] at hProdG
      exact hProdG
    have hS := hSieve0 z D Pset g hyz hzZ hRange hP hDimG hP₀bounds hProdFinal hLevelD hCRT
    let D₀ := D.filter (fun d ↦ d.Coprime (P₀.prod id))
    let D₁ := D₀.filter (fun d ↦ d.Coprime (Pset.prod id))
    change cS * (D.card : ℝ) / (Real.log Z) ^ 2 ≤ (Inputs.siftedCard D₀ Pset z : ℝ) at hS
    rw [Inputs.siftedCard, Inputs.sievePrimeProduct, hCut] at hS
    have hCard : cS * (D.card : ℝ) / (Real.log Z) ^ 2 ≤ (D₁.card : ℝ) := hS
    -- every sieve prime of every twist is avoided by the sifted columns
    have hAvoid : ∀ d ∈ D₁, ∀ j ∈ shiftSet F Sh, ∀ p : ℕ, p.Prime → (p : ℝ) < z →
        0 < columnDensity B (j * ℓ) t y (p : ℤ) → ¬ p ∣ d := by
      intro d hd j hj p hp hpz hgpos
      have h₅ : 5 ≤ p := (positiveDensity_active hgpos).1
      by_cases hdvd6 : p ∣ 6 * Mm
      · obtain ⟨u, hu, hdu⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hd).1).1
        intro hpd
        rw [← hdu] at hpd
        have hg : p ∣ Nat.gcd (fcol u) (6 * Mm) := Nat.dvd_gcd hpd hdvd6
        rw [hcop6Mm u hu] at hg
        exact hp.not_dvd_one hg
      · by_cases hpy : (p : ℝ) < y
        · have hpP₀ : p ∈ P₀ := mem_filter.mpr
            ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hpy, hp⟩, h₅⟩
          exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_prod_right_iff.mp
            (mem_filter.mp (mem_filter.mp hd).1).2 p hpP₀).symm)
        · push_neg at hpy
          have havAmax : av j ∣ Amax := (dvd_mul_right (av j) (bv j)).trans
            (Finset.dvd_prod_of_mem (fun j ↦ av j * bv j) hj)
          have hbvAmax : bv j ∣ Amax := (dvd_mul_left (bv j) (av j)).trans
            (Finset.dvd_prod_of_mem (fun j ↦ av j * bv j) hj)
          have hpnotav : ¬ p ∣ av j := by
            intro hdv
            have h1 : av j ≤ Amax := Nat.le_of_dvd hAmaxpos havAmax
            have h2 : p ≤ av j := Nat.le_of_dvd (havpos j hj) hdv
            have hc : (p : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast h2.trans h1
            linarith [hAmaxZ, hpy]
          have hpnotbv : ¬ p ∣ bv j := by
            intro hdv
            have h1 : bv j ≤ Amax := Nat.le_of_dvd hAmaxpos hbvAmax
            have h2 : p ≤ bv j := Nat.le_of_dvd (hbvpos j hj) hdv
            have hc : (p : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast h2.trans h1
            linarith [hAmaxZ, hpy]
          have heq : columnDensity B (j * ℓ) t y (p : ℤ)
              = columnDensity B (cpart * ℓ) t y (p : ℤ) :=
            columnDensity_congr_of_sq_eq_mul hp (havbv j hj) hpnotav hpnotbv
          have hgrawpos : 0 < graw p := by
            show 0 < columnDensity B (cpart * ℓ) t y (p : ℤ)
            rw [← heq]
            exact hgpos
          have hpPset : p ∈ Pset := mem_filter.mpr
            ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hpz, hp⟩, hpy, hgrawpos⟩
          exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_prod_right_iff.mp
            (mem_filter.mp hd).2 p hpPset).symm)
    -- the late-prime loss
    have hℓreal : (ℓ : ℝ) ≤ 2 * P := by
      have hrow := hℓ
      simp only [shiftIntervalPrimes, mem_filter, mem_Icc] at hrow
      refine (Nat.cast_le.mpr hrow.1.2).trans (Nat.floor_le ?_)
      have : (0 : ℝ) < P := by rw [hPdef]; exact Real.rpow_pos_of_pos (by linarith) x
      linarith
    have hVbound : ∀ j ∈ shiftSet F Sh, Real.sqrt ((j * B * ℓ : ℕ) : ℝ) ≤ Real.sqrt J * V := by
      intro j hj
      have hjJ : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hj
      have hJnn : (0 : ℝ) ≤ (J : ℝ) := by positivity
      have hBnn : (0 : ℝ) ≤ (B : ℝ) := by positivity
      have hPnn : (0 : ℝ) ≤ P := by
        rw [hPdef]
        unfold rowPrimeScale
        exact Real.rpow_nonneg (by linarith) x
      rw [← Real.sqrt_mul hJnn]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      calc (j : ℝ) * B * ℓ ≤ (J : ℝ) * B * (2 * P) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hjJ hBnn) hℓreal (by positivity)
              (by positivity)
        _ = (J : ℝ) * (2 * B * P) := by ring
    have hV'z : Real.sqrt J * V < z :=
      calc Real.sqrt J * V < Z ^ (1 / 96 : ℝ) * V := mul_lt_mul_of_pos_right hsqJ hVpos
        _ = V * Z ^ (1 / 96 : ℝ) := by ring
    have hsubD₁ : D₁ ⊆ cand.image fcol := (filter_subset _ _).trans (filter_subset _ _)
    have hLate := meanSieveCountOn_ge_filtered_columns (Z := Z) (θ := θ) (U := U)
      (V := Real.sqrt J * V) (z := z) hclass hJne hVbound hV'z hyz.le D₁ hsubD₁ hAvoid
    -- combine
    have hzpos : (0 : ℝ) < z := hVpos.trans hVz
    have hMain : 2 * (cc * W / (Real.log Z) ^ 2) ≤ (D₁.card : ℝ) := by
      have he : 2 * (cc * W / (Real.log Z) ^ 2)
          = cS * (W / (50 * (step : ℝ))) / (Real.log Z) ^ 2 := by
        rw [hccdef]
        field_simp
        ring
      rw [he]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNcount hcS.le)
        (sq_nonneg _)).trans hCard
    have hLossFinal : (Jcard : ℝ) * (2 * (Real.sqrt J * V) * (W / z + 1))
        ≤ cc * W / (Real.log Z) ^ 2 := by
      refine le_trans ?_ hLoss
      have hnn : (0 : ℝ) ≤ V * (W / z + 1) := by positivity
      rw [hCgeodef]
      nlinarith [hnn]
    show cc * W / (Real.log Z) ^ 2
      ≤ (meanSieveCountOn Z θ U (shiftSet F Sh) Mm κ B ℓ t : ℝ)
    linarith only [hMain, hLossFinal, hLate]
  · -- The degenerate case: the class condition cannot be met when there are no shifts.
    refine ⟨1, one_pos, 1, one_pos, 0, 2, by norm_num, ?_⟩
    intro Z hZ S Mm' J' U B hU hUS hBlo hBhi hB
    refine ⟨∅, by simp, by simp, fun ℓ hℓ hℓE hℓcop ↦ ?_⟩
    refine ⟨∅, by simp, ?_, fun t ht htBad κ hclass ↦ ?_⟩
    · have h : (0 : ℝ) ≤ Real.sqrt S := Real.sqrt_nonneg _
      simp
    · exfalso
      have hJ0 : (shiftSet F Sh).sup id = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hJne]
        rfl
      obtain ⟨_, hJdvd, _⟩ := hclass κ (Nat.ModEq.refl _)
      have hzero : (0 : ℕ) ∣ B * t + κ ^ 2 := hJ0 ▸ hJdvd
      have hBt : B * t + κ ^ 2 = 0 := Nat.eq_zero_of_zero_dvd hzero
      obtain ⟨k, rfl⟩ := hB
      have htpos : 0 < t := (mem_Icc.mp (mem_filter.mp ht).1).1
      have hBpos : 0 < 4 ^ k := Nat.pow_pos (by norm_num)
      have : 0 < 4 ^ k * t := Nat.mul_pos hBpos htpos
      omega

end PartitionParityEtaPowers
