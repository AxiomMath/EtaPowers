/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import PartitionParityEtaPowers.Exponents.ColumnDensity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic column candidates

Finite progressions for the columns appearing in the proof of `lem:mean-sieve`.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace PartitionParityEtaPowers.Exponents

/-- The unsifted candidates, before forming the quadratic column (`lem:mean-sieve`). -/
noncomputable def sieveCandidates (W : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊W / 2⌋₊).filter fun u : ℕ ↦ u ≡ 1 [MOD 6] ∧ W / 3 < u ∧ (u : ℝ) < W / 2

/-- The positive columns attached to those candidates (`lem:mean-sieve`). -/
noncomputable def sieveColumns (W : ℝ) (B t : ℕ) : Finset ℕ :=
  (sieveCandidates W).image fun u ↦ B * t + u ^ 2

private noncomputable def indexStart (W : ℝ) : ℕ :=
  if 0 ≤ (W / 3 - 1) / 6 then ⌊(W / 3 - 1) / 6⌋₊ + 1 else 0

private noncomputable def indexStop (W : ℝ) : ℕ := ⌈(W / 2 - 1) / 6⌉₊

private theorem indexStart_le_iff {W : ℝ} {h : ℕ} :
    indexStart W ≤ h ↔ (W / 3 - 1) / 6 < h := by
  unfold indexStart
  split_ifs with hp
  · exact Nat.lt_iff_add_one_le.symm.trans (Nat.floor_lt hp)
  · simp only [zero_le, true_iff]
    exact (lt_of_not_ge hp).trans_le (Nat.cast_nonneg h)

private theorem indexStop_lt_iff {W : ℝ} {h : ℕ} :
    h < indexStop W ↔ (h : ℝ) < (W / 2 - 1) / 6 := Nat.lt_ceil

private theorem progression_injective : Function.Injective (fun h : ℕ ↦ 6 * h + 1) := by
  intro a b hab
  change 6 * a + 1 = 6 * b + 1 at hab
  omega

/-- The candidate progression is the image of a consecutive interval of natural indices.
Used in `lem:mean-sieve`. -/
private theorem sieveCandidates_eq_image (W : ℝ) :
    sieveCandidates W = (Ico (indexStart W) (indexStop W)).image (fun h ↦ 6 * h + 1) := by
  ext u
  simp only [sieveCandidates, mem_filter, mem_Icc, mem_image, mem_Ico]
  constructor
  · rintro ⟨_, hmod, hlu, huu⟩
    have hmod' : u % 6 = 1 := hmod
    have hu : 6 * (u / 6) + 1 = u := by omega
    have hcast : (6 : ℝ) * ((u / 6 : ℕ) : ℝ) + 1 = u := by exact_mod_cast hu
    exact ⟨u / 6, ⟨indexStart_le_iff.mpr (by linarith only [hcast, hlu]),
      indexStop_lt_iff.mpr (by linarith only [hcast, huu])⟩, hu⟩
  · rintro ⟨h, ⟨hl, hu⟩, rfl⟩
    have hlo := indexStart_le_iff.mp hl
    have hhi := indexStop_lt_iff.mp hu
    have hbound : ((6 * h + 1 : ℕ) : ℝ) < W / 2 := by
      push_cast
      linarith only [hhi]
    refine ⟨⟨by omega, Nat.le_floor hbound.le⟩, ?_, ?_, hbound⟩
    · change (6 * h + 1) % 6 = 1 % 6
      omega
    · push_cast
      linarith only [hlo]

/-- From a fixed absolute threshold, at least `W/50` candidates occur in the progression.
Used in `lem:mean-sieve`. -/
theorem sieveCandidates_card_ge {W : ℝ} (hW : 150 ≤ W) :
    W / 50 ≤ (sieveCandidates W).card := by
  rw [sieveCandidates_eq_image, card_image_of_injective _ progression_injective, Nat.card_Ico]
  have hlo : (indexStart W : ℝ) ≤ (W / 3 - 1) / 6 + 1 := by
    have hp : 0 ≤ (W / 3 - 1) / 6 := by linarith only [hW]
    rw [indexStart, ite_eq_left hp, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le hp) le_rfl
  have hhi : (W / 2 - 1) / 6 ≤ (indexStop W : ℝ) := Nat.le_ceil _
  have hsub : (indexStop W : ℝ) ≤ (indexStop W - indexStart W : ℕ) + (indexStart W : ℝ) := by
    exact_mod_cast (show indexStop W ≤ indexStop W - indexStart W + indexStart W by omega)
  linarith only [hW, hlo, hhi, hsub]

/-- The lower bound holds eventually as the scale tends to infinity. Used in `lem:mean-sieve`. -/
theorem eventually_sieveCandidates_card_ge :
    ∀ᶠ W : ℝ in atTop, W / 50 ≤ (sieveCandidates W).card :=
  (eventually_ge_atTop (150 : ℝ)).mono fun _ h ↦ sieveCandidates_card_ge h

/-- The unsifted progression has at most `W` candidates. Used in `lem:mean-sieve`. -/
theorem sieveCandidates_card_le {W : ℝ} (hW : 1 ≤ W) : (sieveCandidates W).card ≤ W := by
  have h := card_filter_le (s := Icc 1 ⌊W / 2⌋₊)
    (p := fun u : ℕ ↦ u ≡ 1 [MOD 6] ∧ W / 3 < u ∧ (u : ℝ) < W / 2)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans ((Nat.floor_le (by linarith only [hW])).trans
    (by linarith only [hW]))

private theorem column_injective (B t : ℕ) : Function.Injective (fun u ↦ B * t + u ^ 2) := by
  intro u v huv
  exact Nat.pow_left_injective (show (2 : ℕ) ≠ 0 by decide) (Nat.add_left_cancel huv)

/-- Distinct progression entries give distinct quadratic columns. Used in `lem:mean-sieve`. -/
theorem sieveColumns_card (W : ℝ) (B t : ℕ) :
    (sieveColumns W B t).card = (sieveCandidates W).card :=
  card_image_of_injective _ (column_injective B t)

/-- A single residue class on a consecutive interval differs from its mean count by at most one.
Used in `lem:mean-sieve`. -/
theorem card_Ico_residue_discrepancy {m : ℕ} [NeZero m] (a b : ℕ) (r : ZMod m) :
    |(((Ico a b).filter (fun h : ℕ ↦ (h : ZMod m) = r)).card : ℝ) -
      ((Ico a b).card : ℝ) / m| ≤ 1 := by
  let n := b - a
  let v := (r - (a : ZMod m)).val
  have hv (h : ℕ) : (h : ZMod m) = r - (a : ZMod m) ↔ h ≡ v [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have himage : ((range n).filter (fun h ↦ h ≡ v [MOD m])).image (a + ·) =
      (Ico a b).filter (fun h : ℕ ↦ (h : ZMod m) = r) := by
    ext k
    simp only [mem_image, mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨h, ⟨hn, hr⟩, rfl⟩
      have hn' : h < b - a := hn
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simpa [Nat.cast_add, add_comm] using eq_sub_iff_add_eq.mp ((hv h).mpr hr)
    · rintro ⟨⟨ha, hb⟩, hr⟩
      change a ≤ k at ha
      have hn : k - a < b - a := by omega
      refine ⟨k - a, ⟨hn, (hv _).mp ?_⟩, by omega⟩
      rw [Nat.cast_sub ha, hr]
  rw [← himage, card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h),
    ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (hr := Nat.pos_of_ne_zero (NeZero.ne m)), Nat.card_Ico]
  change |((n / m + (if v % m < n % m then 1 else 0) : ℕ) : ℝ) - (n : ℝ) / m| ≤ 1
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hquot : (n : ℝ) / m = ((n / m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) / m := by
    have h := Nat.mod_add_div n m
    have he : ((n % m : ℕ) : ℝ) + (m : ℝ) * ((n / m : ℕ) : ℝ) = n := by exact_mod_cast h
    apply (div_eq_iff hm.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hm.ne', mul_comm ((n / m : ℕ) : ℝ), add_comm]
    exact he.symm
  have hr₀ : 0 ≤ ((n % m : ℕ) : ℝ) / m := by positivity
  have hr₁ : ((n % m : ℕ) : ℝ) / m ≤ 1 := (div_le_one hm).mpr <|
    Nat.cast_le.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))).le
  rw [hquot, abs_le]
  split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> constructor <;> linarith

/-- The discrepancies for a finite set of residue classes sum to at most its cardinality.
Used in `lem:mean-sieve`. -/
private theorem card_Ico_residues_discrepancy {m : ℕ} [NeZero m] (a b : ℕ)
    (R : Finset (ZMod m)) :
    |(((Ico a b).filter (fun h : ℕ ↦ (h : ZMod m) ∈ R)).card : ℝ) -
      ((Ico a b).card : ℝ) / m * R.card| ≤ R.card := by
  have hsum := sum_card_fiberwise_eq_card_filter (Ico a b) R (fun h : ℕ ↦ (h : ZMod m))
  calc
    _ = |∑ r ∈ R, ((((Ico a b).filter (fun h : ℕ ↦ (h : ZMod m) = r)).card : ℝ) -
        ((Ico a b).card : ℝ) / m)| := by
      rw [sum_sub_distrib, ← Nat.cast_sum, hsum, sum_const, nsmul_eq_mul, mul_comm (R.card : ℝ)]
    _ ≤ ∑ r ∈ R, |((((Ico a b).filter (fun h : ℕ ↦ (h : ZMod m) = r)).card : ℝ) -
        ((Ico a b).card : ℝ) / m)| := abs_sum_le_sum_abs _ _
    _ ≤ (R.card : ℝ) := by
      simpa using sum_le_sum (s := R) (g := fun _ ↦ (1 : ℝ))
        (fun r _ ↦ card_Ico_residue_discrepancy a b r)

private abbrev ColumnRoot (p B t : ℕ) := {u : ZMod p // u ^ 2 = -((B : ZMod p) * t)}

private noncomputable def columnResidues (m s r B t : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun h ↦ (B : ZMod m) * t + ((s : ZMod m) * h + (r : ZMod m)) ^ 2 = 0

private theorem card_subtype_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : Nat.card (Subtype P) = (univ.filter P).card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (by simp)

private theorem columnRoot_card_le_two {p B t : ℕ} (hp : p.Prime) :
    Nat.card (ColumnRoot p B t) ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ColumnRoot, card_subtype_eq_card_filter]
  let R := (univ : Finset (ZMod p)).filter fun u ↦ u ^ 2 = -((B : ZMod p) * t)
  change R.card ≤ 2
  by_cases hR : R.Nonempty
  · obtain ⟨x, hx⟩ := hR
    have hsub : R ⊆ {x, -x} := by
      intro z hz
      have he := (mem_filter.mp hz).2.trans (mem_filter.mp hx).2.symm
      simpa using eq_or_eq_neg_of_sq_eq_sq z x he
    exact (card_le_card hsub).trans (by simpa using card_insert_le x ({-x} : Finset (ZMod p)))
  · simp [not_nonempty_iff_eq_empty.mp hR]

/-- `6` is invertible at every sieving prime. -/
private theorem six_ne_zero_of_five_le {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) :
    ((6 : ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 * 3 := (ZMod.natCast_eq_zero_iff (2 * 3) p).mp (by simpa using h)
  rcases hp.dvd_mul.mp hd with h₂ | h₃
  · have := Nat.le_of_dvd (by decide : 0 < 2) h₂
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h₃
    omega

private noncomputable def affineRootEquiv {p B t s r : ℕ} (hp : p.Prime)
    (hs : ((s : ℕ) : ZMod p) ≠ 0) :
    {h : ZMod p // (B : ZMod p) * t + ((s : ZMod p) * h + (r : ZMod p)) ^ 2 = 0} ≃
      ColumnRoot p B t := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ((Equiv.mulLeft₀ ((s : ℕ) : ZMod p) hs).trans
    (Equiv.addRight ((r : ℕ) : ZMod p))).subtypeEquiv (fun h ↦ ?_)
  change (B : ZMod p) * t + ((s : ZMod p) * h + (r : ZMod p)) ^ 2 = 0 ↔
    ((s : ZMod p) * h + (r : ZMod p)) ^ 2 = -((B : ZMod p) * t)
  rw [add_comm]
  exact add_eq_zero_iff_eq_neg

/-- Chinese remainder theorem for the residues of the affine progression parameter.
Used in `lem:mean-sieve`. -/
private theorem columnResidues_card {m s r B t : ℕ} (hm : Squarefree m) [NeZero m]
    (hs : ∀ p ∈ m.primeFactors, ((s : ℕ) : ZMod p) ≠ 0) :
    (columnResidues m s r B t).card
      = ∏ p ∈ m.primeFactors, Nat.card (ColumnRoot p B t) := by
  let ι := m.primeFactors
  let a : ι → ℕ := Subtype.val
  have hp (i : ι) : (a i).Prime := Nat.prime_of_mem_primeFactors i.property
  have hco : Pairwise (fun i j ↦ (a i).Coprime (a j)) := by
    intro i j hij
    exact ((hp i).coprime_iff_not_dvd).2 <| fun hd ↦
      hij (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd))
  have heq : ∏ i : ι, a i = m := by
    rw [show (∏ i : ι, a i) = ∏ p ∈ m.primeFactors, p from prod_coe_sort _ id]
    exact Nat.prod_primeFactors_of_squarefree hm
  let e : ZMod m ≃+* (∀ i : ι, ZMod (a i)) := heq ▸ ZMod.prodEquivPi a hco
  have he (h : ZMod m) : (B : ZMod m) * t + ((s : ZMod m) * h + (r : ZMod m)) ^ 2 = 0 ↔
      ∀ i : ι, (B : ZMod (a i)) * t
        + ((s : ZMod (a i)) * e h i + (r : ZMod (a i))) ^ 2 = 0 := by
    calc
      _ ↔ e ((B : ZMod m) * t + ((s : ZMod m) * h + (r : ZMod m)) ^ 2) = e 0 :=
        e.injective.eq_iff.symm
      _ ↔ _ := by rw [funext_iff]; simp [map_natCast]
  let er := (e.toEquiv.subtypeEquiv he).trans <| Equiv.subtypePiEquivPi.trans <|
    Equiv.piCongrRight (fun i : ι ↦
      affineRootEquiv (B := B) (t := t) (r := r) (hp i) (hs _ i.property))
  unfold columnResidues
  rw [← card_subtype_eq_card_filter, Nat.card_congr er, Nat.card_pi]
  exact prod_coe_sort m.primeFactors (fun p ↦ Nat.card (ColumnRoot p B t))

private theorem columnDensity_eq_rootCount {p B ℓ t : ℕ} {y : ℝ} (hp : p.Prime)
    (h₅ : 5 ≤ p) (hgood : (p : ℝ) < y ∨ IsSquare ((↑(B * ℓ) : ZMod p))) :
    columnDensity B ℓ t y (p : ℤ) = (Nat.card (ColumnRoot p B t) : ℝ) / p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hgood' : (p : ℝ) < y ∨ IsSquare ((B : ZMod p) * ℓ) := by
    simpa only [Nat.cast_mul] using hgood
  rw [ColumnRoot, card_subtype_eq_card_filter]
  simp [columnDensity, hp, h₅, hgood']

/-- The candidates `u ≡ κ` modulo `step` with `W/3 < u < W/2`. -/
@[blueprint "def_sieve_candidates_on"]
noncomputable def sieveCandidatesOn (W : ℝ) (step κ : ℕ) : Finset ℕ :=
  (Finset.Ico (⌊W / 3⌋₊ + 1) ⌈W / 2⌉₊).filter fun u : ℕ ↦ (u : ZMod step) = (κ : ZMod step)

/-- The restricted progression has CRT discrepancy at most `2 ^ (\omega(m) + 1)` for every
squarefree product of active sieve primes coprime to the step.  The step contributes one
further unit of discrepancy, from the count of the progression itself.
Used in `lem:mean-sieve`. -/
@[blueprint "lem_sieve_candidates_on_crt"]
theorem sieveCandidatesOn_crt_discrepancy (W : ℝ) (B ℓ t : ℕ) (y : ℝ) {m step κ : ℕ}
    (hm : Squarefree m) (hstep : 0 < step) (hcop : Nat.Coprime step m)
    (hactive : ∀ p ∈ m.primeFactors,
      5 ≤ p ∧ ((p : ℝ) < y ∨ IsSquare ((↑(B * ℓ) : ZMod p)))) :
    |((((sieveCandidatesOn W step κ).filter (fun u ↦ m ∣ B * t + u ^ 2)).card : ℝ)
        - (sieveCandidatesOn W step κ).card
            * ∏ p ∈ m.primeFactors, columnDensity B ℓ t y (p : ℤ))|
      ≤ 2 * (2 : ℝ) ^ m.primeFactors.card := by
  classical
  have : NeZero m := ⟨hm.ne_zero⟩
  have : NeZero step := ⟨hstep.ne'⟩
  have : NeZero (step * m) := ⟨Nat.mul_ne_zero hstep.ne' hm.ne_zero⟩
  set a := ⌊W / 3⌋₊ + 1 with ha
  set b := ⌈W / 2⌉₊ with hb
  set N := ((Ico a b).card : ℝ) with hN
  -- The roots of the quadratic modulo `m`.
  set Rm := columnResidues m 1 0 B t with hRmdef
  have hRm : Rm.card = ∏ p ∈ m.primeFactors, Nat.card (ColumnRoot p B t) :=
    columnResidues_card (B := B) (t := t) (s := 1) (r := 0) hm (fun p hp ↦ by
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      simp)
  -- The joint residue set modulo `step * m`.
  set e := ZMod.chineseRemainder hcop with he
  set T : Finset (ZMod (step * m)) :=
    univ.filter (fun v ↦ (e v).1 = (κ : ZMod step) ∧ (e v).2 ∈ Rm) with hT
  have hTeq : T = Rm.image (fun u ↦ e.symm ((κ : ZMod step), u)) := by
    ext v
    simp only [hT, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(e v).2, h2, ?_⟩
      rw [← h1]
      simp
    · rintro ⟨u, hu, rfl⟩
      simp [hu]
  have hTcard : T.card = Rm.card := by
    rw [hTeq, card_image_of_injective _ (fun x z hxz ↦ by
      simpa using e.symm.injective hxz)]
  have hmemT : ∀ u : ℕ, ((u : ZMod (step * m)) ∈ T ↔
      ((u : ZMod step) = (κ : ZMod step) ∧ m ∣ B * t + u ^ 2)) := by
    intro u
    have hcast : e (u : ZMod (step * m)) = ((u : ZMod step), (u : ZMod m)) := by
      rw [map_natCast]
      rfl
    simp only [hT, mem_filter, mem_univ, true_and, hcast, hRmdef, columnResidues]
    refine and_congr Iff.rfl ?_
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    ring_nf
  -- The two counts as residue counts on a consecutive interval.
  have hcand : sieveCandidatesOn W step κ
      = (Ico a b).filter (fun u : ℕ ↦ (u : ZMod step) = (κ : ZMod step)) := rfl
  have hfilt : (sieveCandidatesOn W step κ).filter (fun u ↦ m ∣ B * t + u ^ 2)
      = (Ico a b).filter (fun u : ℕ ↦ (u : ZMod (step * m)) ∈ T) := by
    ext u
    simp only [hcand, mem_filter, hmemT u]
    tauto
  -- The two discrepancy estimates.
  have hd1 := card_Ico_residue_discrepancy (m := step) a b (κ : ZMod step)
  have hd2 := card_Ico_residues_discrepancy (m := step * m) a b T
  rw [hfilt, ← hcand] at *
  -- The density product in terms of the root count.
  have hdensity : (∏ p ∈ m.primeFactors, columnDensity B ℓ t y (p : ℤ))
      = (Rm.card : ℝ) / m := by
    calc
      _ = ∏ p ∈ m.primeFactors, (Nat.card (ColumnRoot p B t) : ℝ) / p := by
        refine prod_congr rfl fun p hp ↦ ?_
        exact columnDensity_eq_rootCount (Nat.prime_of_mem_primeFactors hp)
          (hactive p hp).1 (hactive p hp).2
      _ = _ := by
        rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hm, ← hRm]
  have hstepR : (0 : ℝ) < step := by exact_mod_cast hstep
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm.ne_zero.bot_lt
  have hRmle : (Rm.card : ℝ) ≤ m := by
    have : Rm.card ≤ Fintype.card (ZMod m) := card_le_univ Rm
    simpa [ZMod.card] using (Nat.cast_le (α := ℝ)).mpr this
  have hgle : (Rm.card : ℝ) / m ≤ 1 := (div_le_one hmR).mpr hRmle
  have hgnn : (0 : ℝ) ≤ (Rm.card : ℝ) / m := by positivity
  have hRmpow : (Rm.card : ℝ) ≤ (2 : ℝ) ^ m.primeFactors.card := by
    rw [show (Rm.card : ℝ) = ((∏ p ∈ m.primeFactors, Nat.card (ColumnRoot p B t) : ℕ) : ℝ) by
      rw [hRm]]
    exact_mod_cast prod_le_pow_card _ _ _ fun p hp ↦
      columnRoot_card_le_two (Nat.prime_of_mem_primeFactors hp)
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ m.primeFactors.card := one_le_pow₀ (by norm_num)
  -- Combine.
  rw [hdensity, hTcard] at *
  set F := (((Ico a b).filter (fun u : ℕ ↦ (u : ZMod (step * m)) ∈ T)).card : ℝ) with hF
  set C := ((sieveCandidatesOn W step κ).card : ℝ) with hC
  have hsplit : N / (step * m) * Rm.card = N / step * ((Rm.card : ℝ) / m) := by
    field_simp
  have h2 : |F - N / step * ((Rm.card : ℝ) / m)| ≤ (Rm.card : ℝ) := by
    rw [← hsplit]
    push_cast at hd2 ⊢
    convert hd2 using 3
  have h1 : |N / step * ((Rm.card : ℝ) / m) - C * ((Rm.card : ℝ) / m)| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hgnn]
    calc |N / step - C| * ((Rm.card : ℝ) / m) ≤ 1 * 1 :=
          mul_le_mul (by rw [abs_sub_comm]; exact hd1) hgle hgnn (by positivity)
      _ = 1 := one_mul 1
  calc |F - C * ((Rm.card : ℝ) / m)|
      ≤ |F - N / step * ((Rm.card : ℝ) / m)|
        + |N / step * ((Rm.card : ℝ) / m) - C * ((Rm.card : ℝ) / m)| := abs_sub_le _ _ _
    _ ≤ (Rm.card : ℝ) + 1 := add_le_add h2 h1
    _ ≤ 2 * (2 : ℝ) ^ m.primeFactors.card := by linarith

/-- The unsifted progression has CRT discrepancy at most `2 ^ ω(m)` for every
squarefree product of active sieve primes. No restrictions on `W`, `B` or `t` are needed.
Used in `lem:mean-sieve`. -/
theorem sieveColumns_crt_discrepancy (W : ℝ) (B ℓ t : ℕ) (y : ℝ) {m : ℕ}
    (hm : Squarefree m)
    (hactive : ∀ p ∈ m.primeFactors,
      5 ≤ p ∧ ((p : ℝ) < y ∨ IsSquare ((↑(B * ℓ) : ZMod p)))) :
    |(((sieveColumns W B t).filter (fun d ↦ m ∣ d)).card : ℝ) -
      (sieveColumns W B t).card * ∏ p ∈ m.primeFactors, columnDensity B ℓ t y (p : ℤ)| ≤
      (2 : ℝ) ^ m.primeFactors.card := by
  have : NeZero m := ⟨hm.ne_zero⟩
  let I := Ico (indexStart W) (indexStop W)
  let R := columnResidues m 6 1 B t
  let f (h : ℕ) := B * t + (6 * h + 1) ^ 2
  have hf : Function.Injective f := (column_injective B t).comp progression_injective
  have hcol : sieveColumns W B t = I.image f := by
    rw [sieveColumns, sieveCandidates_eq_image, image_image]
    rfl
  have hdvd (h : ℕ) : m ∣ f h ↔ (h : ZMod m) ∈ R := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [f, R, columnResidues]
  have hcount : ((sieveColumns W B t).filter (fun d ↦ m ∣ d)).card =
      (I.filter (fun h : ℕ ↦ (h : ZMod m) ∈ R)).card := by
    rw [hcol, filter_image, card_image_of_injective _ hf]
    congr 1
    ext h
    simp only [mem_filter, hdvd]
  have hR := columnResidues_card (B := B) (t := t) (s := 6) (r := 1) hm
    (fun p hp ↦ six_ne_zero_of_five_le (Nat.prime_of_mem_primeFactors hp) (hactive p hp).1)
  have hdensity : (∏ p ∈ m.primeFactors, columnDensity B ℓ t y (p : ℤ)) = (R.card : ℝ) / m := by
    calc
      _ = ∏ p ∈ m.primeFactors, (Nat.card (ColumnRoot p B t) : ℝ) / p := by
        refine prod_congr rfl fun p hp ↦ ?_
        exact columnDensity_eq_rootCount (Nat.prime_of_mem_primeFactors hp)
          (hactive p hp).1 (hactive p hp).2
      _ = _ := by
        rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hm, ← hR]
  have hRle : R.card ≤ 2 ^ m.primeFactors.card := by
    rw [show R.card = _ from hR]
    exact prod_le_pow_card _ _ _ fun p hp ↦
      columnRoot_card_le_two (Nat.prime_of_mem_primeFactors hp)
  rw [hcount, hcol, card_image_of_injective _ hf, hdensity]
  calc
    _ = |(((I.filter (fun h : ℕ ↦ (h : ZMod m) ∈ R)).card) : ℝ) -
        (I.card : ℝ) / m * R.card| := by congr 1; ring
    _ ≤ (R.card : ℝ) := card_Ico_residues_discrepancy _ _ R
    _ ≤ (2 : ℝ) ^ m.primeFactors.card := by exact_mod_cast hRle

end PartitionParityEtaPowers.Exponents
