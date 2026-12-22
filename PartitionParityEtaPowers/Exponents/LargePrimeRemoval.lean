/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import PartitionParityEtaPowers.Exponents.SieveCandidates
public import PartitionParityEtaPowers.RowObjects

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import PartitionParityEtaPowers.Exponents.ColumnDensity
import PartitionParityEtaPowers.Exponents.SurvivorParameters
import PartitionParityEtaPowers.ShiftObjects

/-! # Large-prime deletion for the mean sieve

Once the small and medium primes are removed, only one further prime per opposite
parameter can cause a deletion. Each such prime hits at most two classes of column parameters.
-/

public section

open Finset

namespace PartitionParityEtaPowers.Exponents

private theorem mem_sieveCandidates_iff {W : ℝ} {u : ℕ} :
    u ∈ sieveCandidates W ↔
      0 < u ∧ u ≡ 1 [MOD 6] ∧ W / 3 < (u : ℝ) ∧ (u : ℝ) < W / 2 := by
  rw [sieveCandidates, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨hu, _⟩, h⟩ ↦ ⟨hu, h⟩, fun ⟨hu, h⟩ ↦ ⟨⟨hu, Nat.le_floor h.2.2.le⟩, h⟩⟩

open Classical in
/-- Parameters deleted because a common prime divisor is at least `z` (`lem:mean-sieve`). -/
noncomputable def latePrimeCandidates (W z : ℝ) (B ℓ t : ℕ) : Finset ℕ :=
  (sieveCandidates W).filter fun u ↦
    ∃ v : ℕ, 0 < v ∧ v.Coprime 6 ∧ v ^ 2 < B * ℓ ∧
      ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ B * ℓ - v ^ 2 ∧ p ∣ B * t + u ^ 2

private theorem column_root_of_dvd {B t u p : ℕ} (h : p ∣ B * t + u ^ 2) :
    (u : ZMod p) ^ 2 = -((B : ZMod p) * t) := by
  have he := (ZMod.natCast_eq_zero_iff _ p).2 h
  push_cast at he
  exact add_eq_zero_iff_eq_neg'.1 he

private theorem card_roots_le_two {p : ℕ} [NeZero p] (hp : p.Prime) (c : ZMod p) :
    (univ.filter fun r : ZMod p ↦ r ^ 2 = c).card ≤ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let R := univ.filter fun r : ZMod p ↦ r ^ 2 = c
  by_cases h : R.Nonempty
  · obtain ⟨r, hr⟩ := h
    have hs : R ⊆ {r, -r} := by
      intro s hs
      have he := ((mem_filter.mp hs).2 : s ^ 2 = c).trans ((mem_filter.mp hr).2.symm)
      simpa only [mem_insert, mem_singleton] using (sq_eq_sq_iff_eq_or_eq_neg.mp he)
    exact (card_le_card hs).trans (by simpa only [card_singleton] using card_insert_le r {-r})
  · change R.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp h]

private theorem card_candidates_dvd_le {W z : ℝ} (hW : 0 ≤ W) (hz : 0 < z)
    {B t p : ℕ} (hp : p.Prime) (hzp : z ≤ (p : ℝ)) (A : Finset ℕ)
    (hA : ∀ u ∈ A, (u : ℝ) ≤ W) :
    ((A.filter fun u ↦ p ∣ B * t + u ^ 2).card) ≤ 2 * (⌊W / z⌋₊ + 1) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let R := univ.filter fun r : ZMod p ↦ r ^ 2 = -((B : ZMod p) * t)
  let Q := range (⌊W / z⌋₊ + 1)
  let S := A.filter fun u ↦ p ∣ B * t + u ^ 2
  have hp₀ : 0 < (p : ℝ) := hz.trans_le hzp
  calc
    S.card ≤ (R ×ˢ Q).card := by
      apply card_le_card_of_injOn (fun u : ℕ ↦ ((u : ZMod p), u / p))
      · intro u hu
        obtain ⟨hu, hd⟩ := mem_filter.mp hu
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, column_root_of_dvd hd⟩, ?_⟩
        apply mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
        calc
          (↑(u / p : ℕ) : ℝ) ≤ (u : ℝ) / p := Nat.cast_div_le
          _ ≤ W / p := div_le_div_of_nonneg_right (hA u hu) hp₀.le
          _ ≤ W / z := div_le_div_of_nonneg_left hW hz hzp
      · intro u _ u' _ he
        have hm := (ZMod.natCast_eq_natCast_iff u u' p).1 (congrArg Prod.fst he)
        have hq : u / p = u' / p := congrArg Prod.snd he
        calc
          u = u % p + p * (u / p) := (Nat.mod_add_div u p).symm
          _ = u' % p + p * (u' / p) := by rw [show u % p = u' % p from hm, hq]
          _ = u' := Nat.mod_add_div u' p
    _ ≤ 2 * (⌊W / z⌋₊ + 1) := by
      rw [card_product, card_range]
      exact Nat.mul_le_mul_right _ (card_roots_le_two hp _)

private theorem large_prime_unique {n p q : ℕ} {z : ℝ} (hn : 0 < n) (hz : 0 ≤ z)
    (hnz : (n : ℝ) < z ^ 2) (hp : p.Prime) (hq : q.Prime) (hpz : z ≤ (p : ℝ))
    (hqz : z ≤ (q : ℝ)) (hpn : p ∣ n) (hqn : q ∣ n) : p = q := by
  by_contra hne
  have hle : (p : ℝ) * q ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn (Nat.Prime.dvd_mul_of_dvd_ne hne hp hq hpn hqn)
  have hmul : z ^ 2 ≤ (p : ℝ) * q := by
    rw [pow_two]
    exact mul_le_mul hpz hqz hz (hz.trans hpz)
  exact hnz.not_ge (hmul.trans hle)

open Classical in
/-- The total loss from primes at least `z` is at most `2 * V * (W / z + 1)`, for any
bounded set of parameters and any single difference target `n`.
The bound also holds without imposing `z ≥ 5` or `W ≥ 1`. Used in `lem:mean-sieve`. -/
theorem card_latePrime_le {W V z : ℝ} {B t n : ℕ} (hW : 0 ≤ W)
    (hV : Real.sqrt ((n : ℕ) : ℝ) ≤ V) (hz : V < z) (A : Finset ℕ)
    (hA : ∀ u ∈ A, (u : ℝ) ≤ W) :
    ((A.filter fun u ↦ ∃ v : ℕ, 0 < v ∧ v.Coprime 6 ∧ v ^ 2 < n ∧
        ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ n - v ^ 2 ∧ p ∣ B * t + u ^ 2).card : ℝ)
      ≤ 2 * V * (W / z + 1) := by
  classical
  have hV₀ : 0 ≤ V := (Real.sqrt_nonneg _).trans hV
  have hz₀ : 0 < z := hV₀.trans_lt hz
  have hBL : ((n : ℕ) : ℝ) ≤ V ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ ((n : ℕ) : ℝ) by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hV 2
  let L := (Icc 1 ⌊V⌋₊).filter fun v : ℕ ↦ v.Coprime 6 ∧ v ^ 2 < n
  let S (v : ℕ) := A.filter fun u ↦
    ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ n - v ^ 2 ∧ p ∣ B * t + u ^ 2
  have hsub : (A.filter fun u ↦ ∃ v : ℕ, 0 < v ∧ v.Coprime 6 ∧ v ^ 2 < n ∧
      ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ n - v ^ 2 ∧ p ∣ B * t + u ^ 2)
      ⊆ L.biUnion S := by
    intro u hu
    obtain ⟨hu, v, hv, hcop, hv₁, hhit⟩ := mem_filter.mp hu
    have hvsq : (v : ℝ) ^ 2 ≤ V ^ 2 := (by exact_mod_cast hv₁.le : (v : ℝ) ^ 2 ≤ (n : ℝ)).trans hBL
    have hvV : (v : ℝ) ≤ V := by
      by_contra! hlt
      exact (pow_lt_pow_left₀ hlt hV₀ (by decide : (2 : ℕ) ≠ 0)).not_ge hvsq
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_Icc.mpr ⟨hv, Nat.le_floor hvV⟩, hcop, hv₁⟩,
      mem_filter.mpr ⟨hu, hhit⟩⟩
  have hS (v : ℕ) (hv : v ∈ L) : (S v).card ≤ 2 * (⌊W / z⌋₊ + 1) := by
    have hv' : v ^ 2 < n := (mem_filter.mp hv).2.2
    have hnz : ((n - v ^ 2 : ℕ) : ℝ) < z ^ 2 :=
      ((Nat.cast_le.mpr (Nat.sub_le ..)).trans hBL).trans_lt
        (pow_lt_pow_left₀ hz hV₀ (by decide : (2 : ℕ) ≠ 0))
    by_cases h : ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ n - v ^ 2
    · obtain ⟨p, hp, hpz, hpd⟩ := h
      refine (card_le_card ?_).trans
        (card_candidates_dvd_le (B := B) (t := t) hW hz₀ hp hpz A hA)
      intro u hu
      obtain ⟨hu, q, hq, hqz, hqd, hqu⟩ := mem_filter.mp hu
      have he := large_prime_unique (Nat.sub_pos_of_lt hv') hz₀.le hnz hp hq hpz hqz hpd hqd
      exact mem_filter.mpr ⟨hu, he ▸ hqu⟩
    · have he : S v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨_, p, hp, hpz, hpd, _⟩ := mem_filter.mp hu
        exact h ⟨p, hp, hpz, hpd⟩
      simp [he]
  have hcard : (A.filter fun u ↦ ∃ v : ℕ, 0 < v ∧ v.Coprime 6 ∧ v ^ 2 < n ∧
      ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ n - v ^ 2 ∧ p ∣ B * t + u ^ 2).card
      ≤ L.card * (2 * (⌊W / z⌋₊ + 1)) :=
    (card_le_card hsub).trans (card_biUnion_le_card_mul L S _ hS)
  have hL : (L.card : ℝ) ≤ V := by
    have h : L.card ≤ ⌊V⌋₊ := by
      calc
        _ ≤ (Icc 1 ⌊V⌋₊).card := card_le_card (filter_subset _ _)
        _ = _ := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hV₀)
  have hfloor : (↑⌊W / z⌋₊ : ℝ) ≤ W / z := Nat.floor_le (div_nonneg hW hz₀.le)
  calc
    _ ≤ (L.card : ℝ) * (2 * ((↑⌊W / z⌋₊ : ℝ) + 1)) := by exact_mod_cast hcard
    _ ≤ V * (2 * (W / z + 1)) := by gcongr
    _ = _ := by ring


/-- The previous form, for the unrestricted candidates and the difference `Bℓ - v²`.
Used in `lem:mean-sieve`. -/
theorem card_latePrimeCandidates_le {W V z : ℝ} {B ℓ t : ℕ} (hW : 0 ≤ W)
    (hV : Real.sqrt (↑(B * ℓ : ℕ) : ℝ) ≤ V) (hz : V < z) :
    ((latePrimeCandidates W z B ℓ t).card : ℝ) ≤ 2 * V * (W / z + 1) := by
  refine card_latePrime_le (B := B) (t := t) (n := B * ℓ) hW hV hz _ (fun u hu ↦ ?_)
  have h := (mem_sieveCandidates_iff.mp hu).2.2.2
  have hW₀ : (0 : ℝ) ≤ W := hW
  linarith

private theorem column_coprime_six {B t u : ℕ} (hB : IsPowerOfFour B) (hB₁ : 16 ≤ B)
    (ht : t ≡ 19 [MOD 24]) (hu : u ≡ 1 [MOD 6]) : (B * t + u ^ 2).Coprime 6 := by
  have hBmod : B ≡ 4 [MOD 6] := by
    obtain ⟨k, rfl⟩ := hB
    cases k with
    | zero => norm_num at hB₁
    | succ k =>
      clear hB₁
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        exact (ih.mul_right 4).trans (by decide)
  have htmod : t ≡ 1 [MOD 6] :=
    (ht.of_dvd (by decide : 6 ∣ 24)).trans (by decide : 19 ≡ 1 [MOD 6])
  have hmod : B * t + u ^ 2 ≡ 5 [MOD 6] :=
    ((hBmod.mul htmod).add (hu.pow 2)).trans (by decide)
  exact Nat.coprime_of_mul_modEq_one 5 ((hmod.mul_right 5).trans (by decide))

private theorem five_le_of_prime_dvd_of_coprime_six {p d : ℕ} (hp : p.Prime) (hd : p ∣ d)
    (hc : d.Coprime 6) : 5 ≤ p := by
  by_contra! hp₅
  have hp₄ : p ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have hp₂ := hp.two_le
  have h₆ : p ∣ 6 := by
    have h : p = 2 ∨ p = 3 := by omega
    rcases h with rfl | rfl <;> decide
  have h := Nat.dvd_gcd hd h₆
  rw [show d.gcd 6 = 1 from hc] at h
  exact hp.not_dvd_one h

private theorem columnDensity_pos_of_dvd {B ℓ t u p : ℕ} {y : ℝ} (hp : p.Prime)
    (hp₅ : 5 ≤ p) (hd : p ∣ B * t + u ^ 2)
    (hactive : (p : ℝ) < y ∨ IsSquare ((B : ZMod p) * ℓ)) : 0 < columnDensity B ℓ t y p := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  simp only [columnDensity, Int.toNat_natCast, dite_eq_left (show 5 ≤ p ∧ p.Prime from ⟨hp₅, hp⟩),
    ite_eq_left hactive]
  refine div_pos (Nat.cast_pos.mpr ?_) (Nat.cast_pos.mpr hp.pos)
  exact card_pos.mpr ⟨(u : ZMod p), mem_filter.mpr ⟨mem_univ _, column_root_of_dvd hd⟩⟩

private theorem isSquare_of_dvd_opposite {B ℓ v p : ℕ} (hv : v ^ 2 < B * ℓ)
    (hd : p ∣ B * ℓ - v ^ 2) : IsSquare ((B : ZMod p) * ℓ) := by
  have h := (ZMod.natCast_eq_zero_iff _ p).2 hd
  rw [Nat.cast_sub hv.le, Nat.cast_mul, Nat.cast_pow, sub_eq_zero] at h
  exact ⟨(v : ZMod p), h.trans (pow_two _)⟩

/-- Once the positive-density sieve primes below `z` have been removed, passing from filtered
columns to the survivors of `lem:mean-sieve` loses at most `2 * V * (W / z + 1)`.
The argument works in particular for grade-five rows, but does not require a restriction on `ℓ`. -/
theorem meanSieveCount_ge_filtered_columns {Z θ U V z : ℝ} {B ℓ t : ℕ}
    (hB : IsPowerOfFour B) (hB₁ : 16 ≤ B) (ht : t ≡ 19 [MOD 24])
    (hV : Real.sqrt (↑(B * ℓ : ℕ) : ℝ) ≤ V) (hz : V < z) (hyz : Z ^ θ ≤ z)
    (A : Finset ℕ) (hA : A ⊆ sieveColumns (Real.sqrt ((B : ℝ) * U)) B t)
    (havoid : ∀ d ∈ A, ∀ p : ℕ, p.Prime → (p : ℝ) < z →
      0 < columnDensity B ℓ t (Z ^ θ) p → ¬ p ∣ d) :
    (A.card : ℝ) - 2 * V * (Real.sqrt ((B : ℝ) * U) / z + 1) ≤ meanSieveCount Z θ U B ℓ t := by
  classical
  let W := Real.sqrt ((B : ℝ) * U)
  let f (u : ℕ) := B * t + u ^ 2
  let S := survivorParameters Z θ U B ℓ t
  let L := latePrimeCandidates W z B ℓ t
  have hcover : A ⊆ S.image f ∪ L.image f := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (hA hd)
    have hcp : (f u).Coprime 6 := column_coprime_six hB hB₁ ht (mem_sieveCandidates_iff.mp hu).2.1
    by_cases hlate : u ∈ L
    · exact mem_union_right _ (mem_image.mpr ⟨u, hlate, rfl⟩)
    refine mem_union_left _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, ?_⟩, rfl⟩)
    have hforbid {p : ℕ} (hp : p.Prime) (hpz : (p : ℝ) < z) (hpd : p ∣ f u)
        (hactive : (p : ℝ) < Z ^ θ ∨ IsSquare ((B : ZMod p) * ℓ)) : False := by
      have hp₅ := five_le_of_prime_dvd_of_coprime_six hp hpd hcp
      exact havoid _ hd p hp hpz (columnDensity_pos_of_dvd hp hp₅ hpd hactive) hpd
    constructor
    · intro p hp hpd
      by_contra! hpy
      exact hforbid hp (hpy.trans_le hyz) hpd (Or.inl hpy)
    · intro v hv hcop hv₂
      apply Nat.coprime_of_dvd
      intro p hp hpd hpv
      by_cases hpz : (p : ℝ) < z
      · exact hforbid hp hpz hpd (Or.inr (isSquare_of_dvd_opposite hv₂ hpv))
      · exact hlate (mem_filter.mpr ⟨hu, v, hv, hcop, hv₂, p, hp, le_of_not_gt hpz, hpv, hpd⟩)
  have hcard : A.card ≤ S.card + L.card := calc
    _ ≤ (S.image f ∪ L.image f).card := card_le_card hcover
    _ ≤ (S.image f).card + (L.image f).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le
  have hcard' : (A.card : ℝ) ≤ (S.card : ℝ) + (L.card : ℝ) := by exact_mod_cast hcard
  have hL : (L.card : ℝ) ≤ 2 * V * (W / z + 1) :=
    card_latePrimeCandidates_le (Real.sqrt_nonneg _) hV hz
  rw [← card_survivorParameters]
  change (A.card : ℝ) - 2 * V * (W / z + 1) ≤ S.card
  linarith

open Classical in
/-- Parameters deleted because a prime at least `z` divides the column and one twisted
difference (restricted `lem:mean-sieve`). -/
noncomputable def latePrimeCandidatesOn (W z : ℝ) (Jset : Finset ℕ) (M κ B ℓ t : ℕ) :
    Finset ℕ :=
  (sieveCandidatesOn W (6 * Jset.sup id * M) κ).filter fun u ↦
    ∃ j ∈ Jset, ∃ v : ℕ, 0 < v ∧ v.Coprime 6 ∧ v ^ 2 < j * B * ℓ ∧
      ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ j * B * ℓ - v ^ 2 ∧ p ∣ B * t + u ^ 2

/-- The restricted loss is at most `|J_F|` times the unrestricted one: one difference
family for each shift.  Used in `lem:mean-sieve`. -/
theorem card_latePrimeCandidatesOn_le {W V z : ℝ} {Jset : Finset ℕ} {M κ B ℓ t : ℕ}
    (hW : 0 ≤ W) (hV : ∀ j ∈ Jset, Real.sqrt ((j * B * ℓ : ℕ) : ℝ) ≤ V) (hz : V < z) :
    ((latePrimeCandidatesOn W z Jset M κ B ℓ t).card : ℝ)
      ≤ Jset.card * (2 * V * (W / z + 1)) := by
  classical
  set C := sieveCandidatesOn W (6 * Jset.sup id * M) κ with hC
  set Lj := fun j : ℕ ↦ C.filter fun u ↦ ∃ v : ℕ, 0 < v ∧ v.Coprime 6 ∧ v ^ 2 < j * B * ℓ ∧
      ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ j * B * ℓ - v ^ 2 ∧ p ∣ B * t + u ^ 2 with hLj
  have hsub : latePrimeCandidatesOn W z Jset M κ B ℓ t ⊆ Jset.biUnion Lj := by
    intro u hu
    obtain ⟨hu, j, hj, hrest⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hu, hrest⟩⟩
  have hbd : ∀ u ∈ C, (u : ℝ) ≤ W := sieveCandidatesOn_le hW
  calc ((latePrimeCandidatesOn W z Jset M κ B ℓ t).card : ℝ)
      ≤ ((Jset.biUnion Lj).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ j ∈ Jset, ((Lj j).card : ℝ) := by exact_mod_cast card_biUnion_le (s := Jset) (t := Lj)
    _ ≤ ∑ j ∈ Jset, (2 * V * (W / z + 1)) :=
        sum_le_sum fun j hj ↦ card_latePrime_le (B := B) (t := t) (n := j * B * ℓ)
          hW (hV j hj) hz C hbd
    _ = Jset.card * (2 * V * (W / z + 1)) := by rw [sum_const, nsmul_eq_mul]

/-- Once the positive-density sieve primes below `z` have been removed for every shift,
passing from filtered restricted columns to the survivors of the revised `lem:mean-sieve`
loses at most `|J_F|` times `2 * V * (W / z + 1)`. -/
theorem meanSieveCountOn_ge_filtered_columns {Z θ U V z : ℝ} {B ℓ t M κ : ℕ}
    {Jset : Finset ℕ} (hclass : MeanSieveClass (Jset.sup id) M B t κ) (hJne : Jset.Nonempty)
    (hV : ∀ j ∈ Jset, Real.sqrt ((j * B * ℓ : ℕ) : ℝ) ≤ V) (hz : V < z) (hyz : Z ^ θ ≤ z)
    (A : Finset ℕ)
    (hA : A ⊆ (sieveCandidatesOn (Real.sqrt ((B : ℝ) * U)) (6 * Jset.sup id * M) κ).image
      (fun u ↦ (B * t + u ^ 2) / Jset.sup id))
    (havoid : ∀ d ∈ A, ∀ j ∈ Jset, ∀ p : ℕ, p.Prime → (p : ℝ) < z →
      0 < columnDensity B (j * ℓ) t (Z ^ θ) p → ¬ p ∣ d) :
    (A.card : ℝ) - Jset.card * (2 * V * (Real.sqrt ((B : ℝ) * U) / z + 1))
      ≤ meanSieveCountOn Z θ U Jset M κ B ℓ t := by
  classical
  obtain ⟨j₀, hj₀⟩ := hJne
  set W := Real.sqrt ((B : ℝ) * U) with hWdef
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  set J := Jset.sup id with hJ
  set f := fun u : ℕ ↦ (B * t + u ^ 2) / J with hf
  set S := survivorParametersOn Z θ U Jset M κ B ℓ t with hS
  set L := latePrimeCandidatesOn W z Jset M κ B ℓ t with hL
  have hcover : A ⊆ S.image f ∪ L.image f := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (hA hd)
    obtain ⟨hmod, _, _⟩ := mem_sieveCandidatesOn_iff hW |>.mp hu
    obtain ⟨_, hJdvd, hcop6M⟩ := hclass u hmod
    have hcp : (f u).Coprime 6 := Nat.Coprime.coprime_dvd_right ⟨M, rfl⟩ hcop6M
    have hfdvd : f u ∣ B * t + u ^ 2 := ⟨J, (Nat.div_mul_cancel hJdvd).symm⟩
    by_cases hlate : u ∈ L
    · exact mem_union_right _ (mem_image.mpr ⟨u, hlate, rfl⟩)
    refine mem_union_left _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, ?_⟩, rfl⟩)
    have hforbid {j p : ℕ} (hj : j ∈ Jset) (hp : p.Prime) (hpz : (p : ℝ) < z)
        (hpd : p ∣ f u) (hactive : (p : ℝ) < Z ^ θ ∨ IsSquare ((B : ZMod p) * ((j * ℓ : ℕ) : ZMod p))) :
        False := by
      have hp₅ := five_le_of_prime_dvd_of_coprime_six hp hpd hcp
      have hpcol : p ∣ B * t + u ^ 2 := hpd.trans hfdvd
      exact havoid _ hd j hj p hp hpz
        (columnDensity_pos_of_dvd hp hp₅ hpcol hactive) hpd
    constructor
    · intro p hp hpd
      by_contra! hpy
      exact hforbid hj₀ hp (hpy.trans_le hyz) hpd (Or.inl hpy)
    · intro j hj v hv hcop hv₂
      apply Nat.coprime_of_dvd
      intro p hp hpd hpv
      have hv₂' : v ^ 2 < B * (j * ℓ) := by rwa [show B * (j * ℓ) = j * B * ℓ by ring]
      have hpv' : p ∣ B * (j * ℓ) - v ^ 2 := by rwa [show B * (j * ℓ) = j * B * ℓ by ring]
      by_cases hpz : (p : ℝ) < z
      · exact hforbid hj hp hpz hpd (Or.inr (isSquare_of_dvd_opposite hv₂' hpv'))
      · exact hlate (mem_filter.mpr ⟨hu, j, hj, v, hv, hcop, hv₂, p, hp,
          le_of_not_gt hpz, hpv, hpd.trans hfdvd⟩)
  have hcard : A.card ≤ S.card + L.card := calc
    _ ≤ (S.image f ∪ L.image f).card := card_le_card hcover
    _ ≤ (S.image f).card + (L.image f).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le
  have hcard' : (A.card : ℝ) ≤ (S.card : ℝ) + (L.card : ℝ) := by exact_mod_cast hcard
  have hLcard : (L.card : ℝ) ≤ Jset.card * (2 * V * (W / z + 1)) :=
    card_latePrimeCandidatesOn_le hW hV hz
  rw [← card_survivorParametersOn]
  change (A.card : ℝ) - Jset.card * (2 * V * (W / z + 1)) ≤ (S.card : ℝ)
  linarith

end PartitionParityEtaPowers.Exponents
