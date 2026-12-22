/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ZMod.Basic
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.MulAntidiagonal
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.Shifts.EtaProfile
import PartitionParityEtaPowers.Shifts.Faber.LaurentFrobenius
import PartitionParityEtaPowers.Shifts.Faber.Normalization

/-! # The ordinary shift identity -/

public section

open scoped BigOperators

namespace PartitionParityEtaPowers

namespace Shifts.Ordinary

noncomputable section

attribute [local instance] Classical.propDecidable

private abbrev F := ZMod 2
private abbrev L := LaurentSeries F
private abbrev etaL : L := (etaSeries : L)
private abbrev faberEval (d : ℕ) : L :=
  (faberPolynomial d).eval₂ (algebraMap F L) etaL⁻¹

private theorem etaL_pow_coeff (j n : ℕ) : (etaL ^ j).coeff (n : ℤ) = etaCoeff j n := by
  rw [← PowerSeries.coe_pow, LaurentSeries.coeff_coe_powerSeries]
  rfl

private theorem etaL_ne_zero : etaL ≠ 0 := by
  intro he
  have h := (etaL_pow_coeff 1 1).trans (etaCoeff_profile 1).1
  rw [pow_one, he, HahnSeries.coeff_zero] at h
  exact zero_ne_one h

private theorem etaCoeff_eq_zero_of_lt {j n : ℕ} (h : n < j) : etaCoeff j n = 0 :=
  by_contra fun hn ↦ (not_le_of_gt h) ((etaCoeff_profile j).2 n hn).1

private theorem mem_square_roots {a x u : ℕ} (ha : 0 < a) :
    u ∈ squareShiftRoots a x 1 ↔ 0 < u ∧ u.Coprime 6 ∧ a * u ^ 2 < x := by
  simp only [squareShiftRoots, Finset.mem_filter, Finset.mem_Icc, mul_one, Nat.le_sqrt',
    Nat.le_div_iff_mul_le ha, Nat.one_le_iff_ne_zero]
  rw [mul_comm (u ^ 2) a]
  omega

private theorem sqrt_div_eq_of_sq {a x u : ℕ} (ha : 0 < a) (h : x = a * u ^ 2) :
    (x / a).sqrt = u := by
  rw [h, Nat.mul_div_cancel_left _ ha, Nat.sqrt_eq']

private theorem etaL_square_coeff (t : ℤ) :
    etaL.coeff t = if ∃ u : ℕ, 0 < u ∧ u.Coprime 6 ∧ t = ((u ^ 2 : ℕ) : ℤ) then 1 else 0 := by
  classical
  by_cases ht : t < 0
  · have hnot : ¬ ∃ u : ℕ, 0 < u ∧ u.Coprime 6 ∧ t = ((u ^ 2 : ℕ) : ℤ) := by
      rintro ⟨u, -, -, hu⟩
      omega
    rw [PowerSeries.coeff_coe, ite_eq_left ht, ite_eq_right hnot]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = (n : ℤ) :=
      ⟨t.toNat, (Int.toNat_of_nonneg (le_of_not_gt ht)).symm⟩
    have h : n.sqrt ^ 2 = n ∧ n.sqrt.Coprime 6 ↔
        ∃ u : ℕ, 0 < u ∧ u.Coprime 6 ∧ (n : ℤ) = ((u ^ 2 : ℕ) : ℤ) := by
      constructor
      · rintro ⟨hn, hc⟩
        have hp : 0 < n.sqrt := by
          by_contra hh
          have hz : n.sqrt = 0 := by omega
          simp [hz] at hc
        exact ⟨n.sqrt, hp, hc, by exact_mod_cast hn.symm⟩
      · rintro ⟨u, -, hc, hu⟩
        have hn : n = u ^ 2 := by exact_mod_cast hu
        rw [hn, Nat.sqrt_eq']
        exact ⟨rfl, hc⟩
    rw [LaurentSeries.coeff_coe_powerSeries, etaSeries, PowerSeries.coeff_mk]
    simp only [h]

/-- Frobenius dilates the square exponents and preserves their coefficients. Used in `eq:shift`. -/
private theorem etaL_pow_square_coeff {a : ℕ} (ha : ∃ k : ℕ, a = 2 ^ k) (t : ℤ) :
    (etaL ^ a).coeff t = if ∃ u : ℕ, 0 < u ∧ u.Coprime 6 ∧ t = ((a * u ^ 2 : ℕ) : ℤ)
      then 1 else 0 := by
  classical
  obtain ⟨k, rfl⟩ := ha
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CharP L 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F L) (CharTwo.two_eq_zero (R := F)))
  have ha : (2 ^ k : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have haZ : ((2 ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast ha
  rw [laurentCoeff_pow_char_pow 2 k etaL]
  by_cases ht : ((2 ^ k : ℕ) : ℤ) ∣ t
  · rw [ite_eq_left ht, etaL_square_coeff]
    have hmul := Int.ediv_mul_cancel ht
    have h : (∃ u : ℕ, 0 < u ∧ u.Coprime 6 ∧ t / ((2 ^ k : ℕ) : ℤ) = ((u ^ 2 : ℕ) : ℤ)) ↔
        ∃ u : ℕ, 0 < u ∧ u.Coprime 6 ∧ t = ((2 ^ k * u ^ 2 : ℕ) : ℤ) := by
      constructor
      · rintro ⟨u, hu, hc, he⟩
        refine ⟨u, hu, hc, ?_⟩
        rw [he] at hmul
        simpa only [Nat.cast_mul, mul_comm] using hmul.symm
      · rintro ⟨u, hu, hc, he⟩
        refine ⟨u, hu, hc, mul_right_cancel₀ haZ ?_⟩
        rw [hmul, he, Nat.cast_mul, mul_comm]
    rw [h]
    split_ifs <;> simp
  · have hnot : ¬ ∃ u : ℕ, 0 < u ∧ u.Coprime 6 ∧ t = ((2 ^ k * u ^ 2 : ℕ) : ℤ) := by
      rintro ⟨u, -, -, hu⟩
      exact ht ⟨(u ^ 2 : ℕ), by simpa only [Nat.cast_mul] using hu⟩
    rw [ite_eq_right ht, ite_eq_right hnot]

/-- For a fixed coefficient, truncate the square expansion at `n` whenever all subsequent
roots read coefficients below the support of `Y`. Used in `eq:shift`. -/
private theorem coeff_etaL_pow_mul {a : ℕ} (ha : ∃ k : ℕ, a = 2 ^ k) (Y : L) (s : ℤ) (n : ℕ)
    (hY : ∀ t : ℤ, t < s - n → Y.coeff t = 0) :
    (etaL ^ a * Y).coeff s = ∑ u ∈ squareShiftRoots a (n + 1) 1,
      Y.coeff (s - ((a * u ^ 2 : ℕ) : ℤ)) := by
  classical
  have hap : 0 < a := by obtain ⟨k, rfl⟩ := ha; exact pow_pos (by decide) _
  let U := squareShiftRoots a (n + 1) 1
  let G : L := ∑ u ∈ U, HahnSeries.single ((a * u ^ 2 : ℕ) : ℤ) 1
  have hG (r : ℤ) (hr : r ≤ (n : ℤ)) : (etaL ^ a).coeff r = G.coeff r := by
    dsimp only [G]
    rw [etaL_pow_square_coeff ha, HahnSeries.coeff_sum]
    split_ifs with h
    · obtain ⟨u, hu, hc, he⟩ := h
      have hm : u ∈ U := (mem_square_roots hap).mpr ⟨hu, hc, by omega⟩
      rw [Finset.sum_eq_single_of_mem u hm]
      · rw [he, HahnSeries.coeff_single_same]
      · intro v _ hv
        apply HahnSeries.coeff_single_of_ne
        intro hv'
        have hn : a * u ^ 2 = a * v ^ 2 := by exact_mod_cast he.symm.trans hv'
        exact hv ((sqrt_div_eq_of_sq hap hn).symm.trans (sqrt_div_eq_of_sq hap rfl))
    · symm
      apply Finset.sum_eq_zero
      intro u hu
      apply HahnSeries.coeff_single_of_ne
      intro he
      obtain ⟨hp, hc, -⟩ := (mem_square_roots hap).mp hu
      exact h ⟨u, hp, hc, he⟩
  have hz : ((etaL ^ a - G) * Y).coeff s = 0 := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have his := (Finset.mem_antidiagonal.mp hi).2.2
    by_cases hii : i.1 ≤ (n : ℤ)
    · rw [HahnSeries.coeff_sub, hG _ hii, sub_self, zero_mul]
    · rw [hY _ (by omega), mul_zero]
  rw [sub_mul, HahnSeries.coeff_sub] at hz
  rw [sub_eq_zero.mp hz]
  dsimp only [G]
  rw [Finset.sum_mul, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single_mul, one_mul, U]

private theorem eval_nonpositive {d : ℕ} (hd : 0 < d) (t : ℤ) (ht : t ≤ 0) :
    (faberEval d).coeff t = if t = -(d : ℤ) then 1 else 0 :=
  ((faberNormalization d hd).1 (faberPolynomial d)).mpr rfl t ht

/-- At degree `s`, the square convolution reads the strictly positive indices and the pole.
Used in `eq:shift`. -/
private theorem coeff_mul_faber_roots {a d s : ℕ} (hap : 0 < a) (ha : ∃ k : ℕ, a = 2 ^ k)
    (hd : 0 < d) : (etaL ^ a * faberEval d).coeff (s : ℤ) =
      (∑ u ∈ squareShiftRoots a s 1, faberCoeff d ((s : ℤ) - ((a * u ^ 2 : ℕ) : ℤ))) +
        shiftPolar a d s := by
  classical
  rw [coeff_etaL_pow_mul ha _ _ (d + s) (fun t ht ↦ by
    rw [eval_nonpositive hd t (by omega), ite_eq_right (by omega)])]
  let T := squareShiftRoots a (d + s + 1) 1
  have hsplit : (∑ u ∈ T, (faberEval d).coeff ((s : ℤ) - ((a * u ^ 2 : ℕ) : ℤ))) =
      ∑ u ∈ T, ((if a * u ^ 2 < s then faberCoeff d ((s : ℤ) - ((a * u ^ 2 : ℕ) : ℤ))
        else 0) + (if d + s = a * u ^ 2 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : a * u ^ 2 < s
    · rw [ite_eq_left hu, ite_eq_right (by omega : d + s ≠ a * u ^ 2), add_zero]
      rfl
    · rw [ite_eq_right hu, zero_add, eval_nonpositive hd _ (by omega)]
      have he : (s : ℤ) - ((a * u ^ 2 : ℕ) : ℤ) = -(d : ℤ) ↔ d + s = a * u ^ 2 := by omega
      simp only [he]
  have hfilter : T.filter (fun u ↦ a * u ^ 2 < s) = squareShiftRoots a s 1 := by
    ext u
    simp only [T, Finset.mem_filter, mem_square_roots hap]
    omega
  have hpole : (∑ u ∈ T, if d + s = a * u ^ 2 then (1 : F) else 0) = shiftPolar a d s := by
    let w := ((d + s) / a).sqrt
    change _ = if 0 < w ∧ w.Coprime 6 ∧ d + s = a * w ^ 2 then 1 else 0
    by_cases hw : 0 < w ∧ w.Coprime 6 ∧ d + s = a * w ^ 2
    · have hm : w ∈ T := (mem_square_roots hap).mpr ⟨hw.1, hw.2.1, by omega⟩
      rw [ite_eq_left hw, Finset.sum_eq_single_of_mem w hm, ite_eq_left hw.2.2]
      intro u _ hu
      exact ite_eq_right (fun he ↦ hu (sqrt_div_eq_of_sq hap he).symm)
    · rw [ite_eq_right hw]
      apply Finset.sum_eq_zero
      intro u hu
      obtain ⟨hu₁, hu₂, -⟩ := (mem_square_roots hap).mp hu
      apply ite_eq_right
      intro he
      have hwu : w = u := sqrt_div_eq_of_sq hap he
      exact hw (hwu ▸ ⟨hu₁, hu₂, he⟩)
  rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, hfilter, hpole]

/-- For positive `i`, the product `CᵃCⁱ` reads only strictly positive indices of `Cⁱ`.
Used in `eq:shift`. -/
private theorem etaCoeff_add_square {a : ℕ} (hap : 0 < a) (ha : ∃ k : ℕ, a = 2 ^ k)
    (i d : ℕ) (hi : 0 < i) : etaCoeff (a + i) d =
      ∑ v ∈ squareShiftRoots a d 1, etaCoeff i (d - a * v ^ 2) := by
  have hlt (t : ℤ) (ht : t < 0) : (etaL ^ i).coeff t = 0 := by
    rw [← PowerSeries.coe_pow, PowerSeries.coeff_coe, ite_eq_left ht]
  rw [← etaL_pow_coeff, pow_add, coeff_etaL_pow_mul ha _ _ d (fun t ht ↦ hlt t (by omega))]
  rw [← Finset.sum_subset (show squareShiftRoots a d 1 ⊆ squareShiftRoots a (d + 1) 1 from
    fun u hu ↦ by
      obtain ⟨hp, hc, hb⟩ := (mem_square_roots hap).mp hu
      exact (mem_square_roots hap).mpr ⟨hp, hc, by omega⟩)]
  · apply Finset.sum_congr rfl
    intro v hv
    have h := (mem_square_roots hap).mp hv |>.2.2
    rw [← Nat.cast_sub h.le, etaL_pow_coeff]
  · intro v hv hv'
    obtain ⟨hp, hc, hb⟩ := (mem_square_roots hap).mp hv
    have he : a * v ^ 2 = d := by
      by_contra hn
      exact hv' ((mem_square_roots hap).mpr ⟨hp, hc, by omega⟩)
    rw [he, sub_self, ← Nat.cast_zero, etaL_pow_coeff, etaCoeff_eq_zero_of_lt hi]

private theorem coeff_mul_eval (A : L) (d : ℕ) (s : ℤ) : (A * faberEval d).coeff s =
    ∑ j ∈ Finset.Icc 1 d, etaCoeff j d * (A * etaL⁻¹ ^ j).coeff s := by
  simp only [faberEval, faberPolynomial, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_monomial, Finset.mul_sum, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single_zero_mul]

private theorem etaL_pow_mul_inv_pow_le {j a : ℕ} (hj : j ≤ a) :
    etaL ^ a * etaL⁻¹ ^ j = etaL ^ (a - j) := calc
  _ = (etaL ^ (a - j) * etaL ^ j) * etaL⁻¹ ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ etaL_ne_zero, one_pow, mul_one]

private theorem etaL_pow_mul_inv_pow_ge {a j : ℕ} (hj : a ≤ j) :
    etaL ^ a * etaL⁻¹ ^ j = etaL⁻¹ ^ (j - a) := calc
  _ = etaL ^ a * (etaL⁻¹ ^ a * etaL⁻¹ ^ (j - a)) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ etaL_ne_zero, one_pow, one_mul]

/-- Reindex and interchange the negative-power sum. Each root gives a Faber coefficient.
Used in `eq:shift`. -/
private theorem coeff_negative_part {a d s : ℕ} (hap : 0 < a) (ha : ∃ k : ℕ, a = 2 ^ k)
    (hs : 0 < s) :
    (∑ j ∈ Finset.Ioc a d, etaCoeff j d * (etaL⁻¹ ^ (j - a)).coeff (s : ℤ)) =
      ∑ v ∈ squareShiftRoots a d 1, faberCoeff s ((d : ℤ) - ((a * v ^ 2 : ℕ) : ℤ)) := by
  have hsum : (∑ j ∈ Finset.Ioc a d, etaCoeff j d * (etaL⁻¹ ^ (j - a)).coeff (s : ℤ)) =
      ∑ i ∈ Finset.Icc 1 (d - a), etaCoeff (a + i) d * (etaL⁻¹ ^ i).coeff (s : ℤ) := by
    refine Finset.sum_nbij' (fun j ↦ j - a) (fun i ↦ a + i) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ioc] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have h := Finset.mem_Ioc.mp hj
      omega
    · intro i _
      omega
    · intro j hj
      rw [Nat.add_sub_of_le (Finset.mem_Ioc.mp hj).1.le]
  rw [hsum]
  calc
    _ = ∑ i ∈ Finset.Icc 1 (d - a), ∑ v ∈ squareShiftRoots a d 1,
          etaCoeff i (d - a * v ^ 2) * (etaL⁻¹ ^ i).coeff (s : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [etaCoeff_add_square hap ha i d (Finset.mem_Icc.mp hi).1, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨hv₁, -, hv₂⟩ := (mem_square_roots hap).mp hv
      let n := d - a * v ^ 2
      have hn : 0 < n := Nat.sub_pos_of_lt hv₂
      have hv₃ : a ≤ a * v ^ 2 := by
        have hp : 1 ≤ v ^ 2 := pow_pos hv₁ _
        calc
          a = a * 1 := (mul_one a).symm
          _ ≤ _ := Nat.mul_le_mul_left a hp
      have hnd : n ≤ d - a := Nat.sub_le_sub_left hv₃ d
      have hF : faberCoeff n (s : ℤ) =
          ∑ i ∈ Finset.Icc 1 n, etaCoeff i n * (etaL⁻¹ ^ i).coeff (s : ℤ) := by
        simpa only [faberCoeff, one_mul] using coeff_mul_eval 1 n (s : ℤ)
      have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (d - a) := by
        intro i hi
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
        exact Finset.mem_Icc.mpr ⟨hi₁, hi₂.trans hnd⟩
      rw [← Finset.sum_subset hsub]
      · rw [← hF, (faberNormalization n hn).2 s hs, ← Nat.cast_sub hv₂.le]
      · intro i hi hin
        have hi₁ := (Finset.mem_Icc.mp hi).1
        have hi₂ : n < i := by simpa only [Finset.mem_Icc, hi₁, true_and, not_le] using hin
        rw [etaCoeff_eq_zero_of_lt hi₂, zero_mul]

/-- The polynomial expansion separates the positive, zero and negative powers of `C`.
Used in `eq:shift`. -/
private theorem coeff_mul_faber_matrix {a d s : ℕ} (hap : 0 < a) (ha : ∃ k : ℕ, a = 2 ^ k)
    (hs : 0 < s) : (etaL ^ a * faberEval d).coeff (s : ℤ) = shiftMatrix a d s +
      ∑ v ∈ squareShiftRoots a d 1, faberCoeff s ((d : ℤ) - ((a * v ^ 2 : ℕ) : ℤ)) := by
  rw [coeff_mul_eval]
  let I := Finset.Icc 1 d
  have hsplit : (∑ j ∈ I, etaCoeff j d * (etaL ^ a * etaL⁻¹ ^ j).coeff (s : ℤ)) =
      ∑ j ∈ I, ((if j < a then etaCoeff j d * etaCoeff (a - j) s else 0) +
        (if a < j then etaCoeff j d * (etaL⁻¹ ^ (j - a)).coeff (s : ℤ) else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j a with hj | rfl | hj
    · rw [etaL_pow_mul_inv_pow_le hj.le, etaL_pow_coeff, ite_eq_left hj,
        ite_eq_right (not_lt_of_ge hj.le), add_zero]
    · rw [etaL_pow_mul_inv_pow_le le_rfl, Nat.sub_self, pow_zero, HahnSeries.coeff_one]
      simp [Nat.ne_of_gt hs]
    · rw [etaL_pow_mul_inv_pow_ge hj.le, ite_eq_left hj,
        ite_eq_right (not_lt_of_ge hj.le), zero_add]
  have hsplit₁ : (∑ j ∈ I.filter (fun j ↦ j < a), etaCoeff j d * etaCoeff (a - j) s) =
      shiftMatrix a d s := by
    unfold shiftMatrix
    apply Finset.sum_subset
    · intro j hj
      simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hj ⊢
      omega
    · intro j hj hnot
      simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hj hnot
      rw [etaCoeff_eq_zero_of_lt (show d < j by omega), zero_mul]
  have hsplit₂ : I.filter (fun j ↦ a < j) = Finset.Ioc a d := by
    ext j
    simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    hsplit₁, hsplit₂, coeff_negative_part hap ha hs]

end

end Shifts.Ordinary

open Shifts.Ordinary

/-- The two lists of positive-index Faber coefficients sum to the shift-matrix
entry plus the polar term (`eq:shift`). The outer indices need not be prime to six. -/
@[blueprint "lem_ordinary_shift"]
theorem ordinaryShiftIdentity (d s a : ℕ) (hd : 0 < d) (hs : 0 < s)
    (ha : ∃ k : ℕ, a = 2 ^ k) :
    (∑ u ∈ squareShiftRoots a s 1, faberCoeff d ((s : ℤ) - a * (u : ℤ) ^ 2)) +
      (∑ v ∈ squareShiftRoots a d 1, faberCoeff s ((d : ℤ) - a * (v : ℤ) ^ 2)) =
        shiftMatrix a d s + shiftPolar a d s := by
  have hap : 0 < a := by obtain ⟨k, rfl⟩ := ha; exact pow_pos (by decide) _
  let X := ∑ u ∈ squareShiftRoots a s 1, faberCoeff d ((s : ℤ) - ((a * u ^ 2 : ℕ) : ℤ))
  let Y := ∑ v ∈ squareShiftRoots a d 1, faberCoeff s ((d : ℤ) - ((a * v ^ 2 : ℕ) : ℤ))
  have he : X + shiftPolar a d s = shiftMatrix a d s + Y :=
    (coeff_mul_faber_roots hap ha hd).symm.trans (coeff_mul_faber_matrix hap ha hs)
  have h : X + Y = shiftMatrix a d s + shiftPolar a d s := calc
    X + Y = (X + shiftPolar a d s) + (Y + shiftPolar a d s) := by
      rw [show (X + shiftPolar a d s) + (Y + shiftPolar a d s) =
        (X + Y) + (shiftPolar a d s + shiftPolar a d s) by ac_rfl,
        CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by rw [he, add_assoc, ← add_assoc Y Y, CharTwo.add_self_eq_zero, zero_add]
  simpa only [X, Y, Nat.cast_mul, Nat.cast_pow] using h

end PartitionParityEtaPowers
