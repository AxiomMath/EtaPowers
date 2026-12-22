/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed

/-! # Fixed congruences for the two prime samples -/

public section

namespace PartitionParityEtaPowers

open Filter
open scoped Topology

/-- Subtracting the cumulative counts gives a dyadic lower bound in one unit class.
Used in `eq:goodpairs`. -/
private theorem eventually_card_dyadic_modEq {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∀ᶠ Y : ℝ in atTop,
      (Nat.totient q : ℝ)⁻¹ / 2 * Y / Real.log Y ≤
        ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])).card := by
  let P (Y : ℝ) := (Finset.Ioc 0 ⌊Y⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
  let L : ℝ := (Nat.totient q : ℝ)⁻¹
  have hL : 0 < L := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  have hπ : Tendsto (fun Y : ℝ ↦ (P Y).card * Real.log Y / Y) atTop (𝓝 L) :=
    Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha
  have hdouble : Tendsto (fun Y : ℝ ↦ 2 * Y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hlog : Tendsto (fun Y : ℝ ↦ Real.log (2 * Y) / Real.log Y) atTop (𝓝 1) := by
    have hsmall := Real.tendsto_log_atTop.const_div_atTop (Real.log 2)
    have haux : Tendsto (fun Y : ℝ ↦ 1 + Real.log 2 / Real.log Y) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
    refine haux.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
    have hYpos : 0 < Y := zero_lt_one.trans hY
    rw [Real.log_mul two_ne_zero hYpos.ne', add_div, div_self (Real.log_pos hY).ne', add_comm]
  have hπ₂ : Tendsto (fun Y : ℝ ↦ (P (2 * Y)).card * Real.log Y / Y) atTop (𝓝 (2 * L)) := by
    have haux := ((hπ.comp hdouble).const_mul (2 : ℝ)).div hlog one_ne_zero
    rw [div_one] at haux
    refine haux.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
    have hYpos : 0 < Y := zero_lt_one.trans hY
    have h₂Y : 1 < 2 * Y := by linarith
    change (2 * ((P (2 * Y)).card * Real.log (2 * Y) / (2 * Y))) /
      (Real.log (2 * Y) / Real.log Y) = (P (2 * Y)).card * Real.log Y / Y
    field_simp [(Real.log_pos hY).ne', (Real.log_pos h₂Y).ne', hYpos.ne']
  have hdif : Tendsto (fun Y : ℝ ↦ ((P (2 * Y)).card - (P Y).card : ℝ) * Real.log Y / Y)
      atTop (𝓝 L) := by
    have h := hπ₂.sub hπ
    rw [show 2 * L - L = L by ring] at h
    simpa only [sub_mul, sub_div] using h
  filter_upwards [hdif.eventually_const_lt (half_lt_self hL), eventually_gt_atTop (1 : ℝ)]
    with Y hDY hY
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hsub : P Y ⊆ P (2 * Y) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by linarith))⟩, hp.2⟩
  have hinterval : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q]) =
      P (2 * Y) \ P Y := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hl, hu⟩, hp⟩
      exact ⟨⟨⟨(Nat.zero_le _).trans_lt hl, hu⟩, hp⟩, fun hn ↦ hl.not_ge hn.1.2⟩
    · rintro ⟨⟨⟨hp₀, hu⟩, hp⟩, hn⟩
      exact ⟨⟨lt_of_not_ge (fun hl ↦ hn ⟨⟨hp₀, hl⟩, hp⟩), hu⟩, hp⟩
  rw [hinterval, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  exact (div_le_iff₀ (Real.log_pos hY)).2 ((le_div_iff₀ hYpos).1 hDY.le)

/-- An odd prime admits a unit representative of either prescribed quadratic sign.
Used in `eq:goodpairs`. -/
private theorem exists_coprime_with_sign {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : ∃ b : ℕ, b.Coprime p ∧ chi p (b : ℤ) = s := by
  rcases hs with rfl | rfl
  · exact ⟨1, Nat.coprime_one_left p, jacobiSym.one_left p⟩
  · let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    have hzval := ZMod.natCast_zmod_val z
    refine ⟨z.val, ?_, ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
    · apply (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      rw [← ZMod.natCast_eq_zero_iff, hzval] at hdvd
      exact hz ⟨0, by simp [hdvd]⟩
    · simpa only [Int.cast_natCast, hzval] using hz

/-- `th:comparison`: two dyadic prime samples with the right signs for one auxiliary multiplier. -/
@[blueprint "lem_uniform_samples"]
theorem exists_uniform_primeSamples (D : LocalData) (hD : D.Restricted) :
    ∃ t : ℕ, 0 < t ∧ t ≡ D.g [MOD 24] ∧ t.Coprime (6 * D.M) ∧
      ∃ B : Finset (ZMod D.M)ˣ, B.Nonempty ∧ ∃ c Y₀ : ℝ, 0 < c ∧ 0 < Y₀ ∧
        ∀ Y ≥ Y₀, ∀ h : ℕ, h ∈ ({5, 11} : Finset ℕ) →
          c * Y / Real.log Y ≤ (etaPrimeSample Y h D.M B).card ∧
            ∀ r ∈ etaPrimeSample Y h D.M B, ¬ r ∣ t * D.M ∧
              ∀ p ∈ D.S, chi p (t * r) = D.sigma p := by
  classical
  have hpM {p : ℕ} (hp : p ∈ D.S) : p ∣ D.M := Finset.dvd_prod_of_mem id hp
  have hMpos : 0 < D.M := by
    have hM : 1 < D.M := (Finset.one_lt_prod_iff_of_one_le
      (fun p hp ↦ (D.primes p hp).1.one_lt.le)).2
        (hD.1.imp fun p hp ↦ ⟨hp, (D.primes p hp).1.one_lt⟩)
    exact zero_lt_one.trans hM
  have h24 : Nat.Coprime 24 D.M := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpprime, hpgt⟩ := D.primes p hp
    have hp₂ := (Nat.coprime_primes hpprime Nat.prime_two).2 (by omega)
    have hp₃ := (Nat.coprime_primes hpprime Nat.prime_three).2 hpgt.ne'
    have h6 : p.Coprime 6 := hp₂.mul_right hp₃
    exact ((h6.pow_right 3).of_dvd_right (by decide : 24 ∣ 6 ^ 3)).symm
  obtain ⟨t, htg, htM⟩ := Nat.chineseRemainder h24 D.g 1
  have hg24 : D.g.Coprime 24 := (D.unit_grade.pow_right 3).of_dvd_right (by decide)
  have ht24 : t.Coprime 24 := htg.gcd_eq.trans hg24
  have ht : 0 < t := by
    by_contra hz
    simp [Nat.eq_zero_of_not_pos hz] at ht24
  have htM' : t.Coprime D.M := htM.gcd_eq.trans (Nat.coprime_one_left _)
  have ht6M : t.Coprime (6 * D.M) := (ht24.of_dvd_right (by decide : 6 ∣ 24)).mul_right htM'
  have hres (p : ℕ) : ∃ n : ℕ, p ∈ D.S → n.Coprime p ∧ chi p (n : ℤ) = D.sigma p := by
    by_cases hp : p ∈ D.S
    · obtain ⟨hpprime, hpgt⟩ := D.primes p hp
      obtain ⟨n, hn⟩ := exists_coprime_with_sign hpprime (by omega) (D.signs p hp)
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨1, fun h ↦ (hp h).elim⟩
  choose bp hbp using hres
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset bp id D.S
    (fun p hp ↦ (D.primes p hp).1.ne_zero)
    (fun p hp q hq hpq ↦ (Nat.coprime_primes (D.primes p hp).1 (D.primes q hq).1).2 hpq)
  have hbM : b.Coprime D.M := Nat.Coprime.prod_right fun p hp ↦
    (hb p hp).gcd_eq.trans (hbp p hp).1
  let u : (ZMod D.M)ˣ := ZMod.unitOfCoprime b hbM
  have hu : (u : ZMod D.M) = b := ZMod.coe_unitOfCoprime b hbM
  have hmem {Y : ℝ} {h r : ℕ} : r ∈ etaPrimeSample Y h D.M {u} ↔
      r ≤ ⌊2 * Y⌋₊ ∧ r.Prime ∧ r % 24 = h ∧ Y ≤ (r : ℝ) ∧ r ≡ b [MOD D.M] := by
    simp only [etaPrimeSample, etaPrimesInInterval, etaPrimesUpTo, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff, Finset.mem_singleton, exists_eq_left, hu,
      ZMod.natCast_eq_natCast_iff]
    tauto
  let _ : NeZero (24 * D.M) := ⟨(Nat.mul_pos (by decide) hMpos).ne'⟩
  let c : ℝ := (Nat.totient (24 * D.M) : ℝ)⁻¹ / 2
  have hc : 0 < c := div_pos (inv_pos.mpr (by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos (24 * D.M)))) (by norm_num)
  have hlarge : ∀ᶠ Y : ℝ in atTop, ∀ h ∈ ({5, 11} : Finset ℕ),
      c * Y / Real.log Y ≤ (etaPrimeSample Y h D.M {u}).card := by
    apply (Finset.eventually_all _).2
    intro h hh
    have hh' : h < 24 ∧ h.Coprime 24 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> decide
    obtain ⟨a, ha24, haM⟩ := Nat.chineseRemainder h24 h b
    have ha' : a.Coprime 24 := ha24.gcd_eq.trans hh'.2
    have ha : a.Coprime (24 * D.M) := ha'.mul_right (haM.gcd_eq.trans hbM)
    filter_upwards [eventually_card_dyadic_modEq ha] with Y hY
    have hsub : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun r ↦ r.Prime ∧ r ≡ a [MOD 24 * D.M])) ⊆ etaPrimeSample Y h D.M {u} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hr
      obtain ⟨hr24, hrM⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h24).2 hr.2.2
      refine hmem.mpr ⟨hr.1.2, hr.2.1, ?_, (Nat.lt_of_floor_lt hr.1.1).le, hrM.trans haM⟩
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hh'.1] using hr24.trans ha24
    exact hY.trans (by exact_mod_cast Finset.card_le_card hsub)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hlarge
  -- Exclude divisors of the fixed multiplier and modulus from the entire closed interval.
  let Y₀ : ℝ := max Y₁ ((t * D.M : ℕ) + 1 : ℝ)
  have hY₀ : 0 < Y₀ := (by positivity : 0 < ((t * D.M : ℕ) : ℝ) + 1).trans_le (le_max_right _ _)
  refine ⟨t, ht, htg, ht6M, {u}, Finset.singleton_nonempty _, c, Y₀, hc, hY₀, ?_⟩
  intro Y hY h hh
  refine ⟨hY₁ Y ((le_max_left _ _).trans hY) h hh, ?_⟩
  intro r hr
  obtain ⟨_, _, _, hrY, hrM⟩ := hmem.mp hr
  refine ⟨?_, ?_⟩
  · intro hdvd
    have hrle : (r : ℝ) ≤ (t * D.M : ℕ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos ht hMpos) hdvd
    have hbound : ((t * D.M : ℕ) : ℝ) + 1 ≤ (r : ℝ) :=
      (le_max_right _ _).trans (hY.trans hrY)
    linarith
  · intro p hp
    have htrb : t * r ≡ b [MOD p] := by
      simpa only [one_mul] using (htM.of_dvd (hpM hp)).mul (hrM.of_dvd (hpM hp))
    have htr := htrb.trans (hb p hp)
    calc
      chi p (t * r) = chi p (bp p : ℤ) := by
        rw [← Nat.cast_mul]
        exact jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr htr)
      _ = D.sigma p := (hbp p hp).2

end PartitionParityEtaPowers
