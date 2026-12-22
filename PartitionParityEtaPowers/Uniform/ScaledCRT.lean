/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import PartitionParityEtaPowers.Uniform.RootNumber
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Logic.Equiv.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring.Basic

/-! # Residue counts on the shortened progression -/

public section

namespace PartitionParityEtaPowers

open scoped BigOperators

/-- The polynomial congruence on residues modulo `d`. Used in `lem:scaled`. -/
private def scaledRoot (b c d : ℕ) (x : ZMod d) : Prop :=
  (b : ZMod d) + (c : ZMod d) ^ 2 * x ^ 2 = 0

/-- A natural number represents a root exactly when the modulus divides the polynomial value.
Used in `lem:scaled`. -/
private theorem scaledRoot_natCast_iff (b c d u : ℕ) :
    scaledRoot b c d (u : ZMod d) ↔ d ∣ b + c ^ 2 * u ^ 2 := by
  rw [scaledRoot, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add,
    CharP.cast_eq_zero_iff]

/-- Multiplication by `2c` identifies the prime-modulus roots with square roots of `-4b`.
Used in `lem:scaled`. -/
private theorem scaledRoot_card_prime (b c p : ℕ) (hp : p.Prime) (hc : p.Coprime (2 * c)) :
    Nat.card {x // scaledRoot b c p x} = (1 + jacobiSym (-(4 * (b : ℤ))) p).natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  have hdvd := hp.coprime_iff_not_dvd.mp hc
  have hp2 : p ≠ 2 := fun h ↦ hdvd (h ▸ dvd_mul_right 2 c)
  have hscale : (2 : ZMod p) * c ≠ 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      mt (CharP.cast_eq_zero_iff (ZMod p) p (2 * c)).mp hdvd
  have htwo : (2 : ZMod p) ≠ 0 := fun h ↦ hscale (by rw [h, zero_mul])
  let a : ℤ := -(4 * (b : ℤ))
  let e : {x // scaledRoot b c p x} ≃ {x : ZMod p // x ^ 2 = (a : ZMod p)} := by
    refine (Equiv.mulLeft₀ _ hscale).subtypeEquiv fun x ↦ ?_
    simp only [scaledRoot, Equiv.mulLeft₀_apply, a, Int.cast_neg, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast]
    rw [← sub_eq_zero (b := -(4 * (b : ZMod p))),
      show ((2 : ZMod p) * c * x) ^ 2 - -(4 * (b : ZMod p)) =
        (2 : ZMod p) ^ 2 * ((b : ZMod p) + (c : ZMod p) ^ 2 * x ^ 2) by ring]
    exact (mul_eq_zero_iff_left (pow_ne_zero 2 htwo)).symm
  rw [Nat.card_congr e]
  have hcount : (Nat.card {x : ZMod p // x ^ 2 = (a : ZMod p)} : ℤ) =
      1 + jacobiSym a p := by
    simpa only [← Nat.card_eq_card_toFinset, Set.coe_ofPred,
      jacobiSym.legendreSym.to_jacobiSym, add_comm] using legendreSym.card_sqrts p hp2 a
  simpa only [Int.natAbs_natCast] using congrArg Int.natAbs hcount

/-- The CRT splits the roots into independent choices at the distinct prime factors of `d`.
Used in `lem:scaled`. -/
private theorem scaledRoot_card (b c d : ℕ) (hsq : Squarefree d) (hc : d.Coprime (2 * c)) :
    Nat.card {x // scaledRoot b c d x} = scaledRootNumber b d := by
  have hprod : ∏ p : d.primeFactors, (p : ℕ) = d :=
    (Finset.prod_coe_sort _ id).trans (Nat.prod_primeFactors_of_squarefree hsq)
  have hpair : Pairwise (fun p q : d.primeFactors ↦ Nat.Coprime (p : ℕ) (q : ℕ)) := by
    intro p q hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
      (Nat.prime_of_mem_primeFactors q.property)).mpr (fun h ↦ hpq (Subtype.ext h))
  let e : ZMod d ≃+* ∀ p : d.primeFactors, ZMod (p : ℕ) :=
    (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi _ hpair)
  have hroot (x : ZMod d) : scaledRoot b c d x ↔
      ∀ p : d.primeFactors, scaledRoot b c p (e x p) := by
    unfold scaledRoot
    rw [← e.map_eq_zero_iff, map_add, map_mul, map_pow, map_pow, map_natCast, map_natCast]
    exact ⟨fun h p ↦ congrFun h p, funext⟩
  let er : {x // scaledRoot b c d x} ≃ ∀ p : d.primeFactors, {x // scaledRoot b c p x} :=
    (e.toEquiv.subtypeEquiv hroot).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr er, Nat.card_pi, scaledRootNumber,
    ← Finset.prod_coe_sort d.primeFactors (fun p ↦ (1 + jacobiSym (-(4 * (b : ℤ))) p).natAbs)]
  exact Finset.prod_congr rfl fun p _ ↦ scaledRoot_card_prime b c p
    (Nat.prime_of_mem_primeFactors p.property) (Nat.Coprime.of_dvd_left
      (Nat.dvd_of_mem_primeFactors p.property) hc)

/-- The natural representatives `0, …, d - 1` count each residue exactly once.
Used in `lem:scaled`. -/
private theorem count_scaledRoot (b c d : ℕ) (hd : 0 < d) (hsq : Squarefree d)
    (hc : d.Coprime (2 * c)) :
    Nat.count (fun u ↦ d ∣ b + c ^ 2 * u ^ 2) d = scaledRootNumber b d := by
  let : NeZero d := ⟨hd.ne'⟩
  let e : {u : ℕ // u < d ∧ d ∣ b + c ^ 2 * u ^ 2} ≃ {x // scaledRoot b c d x} :=
    { toFun := fun u ↦ ⟨u.val, (scaledRoot_natCast_iff b c d u.val).mpr u.property.2⟩
      invFun := fun x ↦ ⟨x.val.val, x.val.val_lt,
        (scaledRoot_natCast_iff b c d x.val.val).mp (by simpa only [ZMod.natCast_zmod_val]
          using x.property)⟩
      left_inv := fun u ↦ Subtype.ext (by
        change (u.val : ZMod d).val = u.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt u.property.1])
      right_inv := fun x ↦ Subtype.ext (ZMod.natCast_zmod_val x.val) }
  rw [← scaledRoot_card b c d hsq hc, ← Nat.card_congr e, Nat.count_eq_card_filter_range]
  exact (Nat.subtype_card _ (fun u ↦ by simp)).symm

/-- Each of the `k` complete periods contributes `d.count P` elements. Used in `lem:scaled`. -/
private theorem periodic_filter_Ico_card {P : ℕ → Prop} [DecidablePred P]
    {d : ℕ} (hP : Function.Periodic P d) (a k : ℕ) :
    ((Finset.Ico a (a + k * d)).filter P).card = k * d.count P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (k * d)) (Nat.le_add_right (a + k * d) d),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a (a + k * d)
          (a + k * d + d))), ih, Nat.filter_Ico_card_eq_of_periodic _ d P hP]

/-- `lem:scaled`: CRT and complete periods give an error no larger than the number of roots. -/
@[blueprint "lem_uniform_crt"]
theorem scaledRootCount_error_le (b c U d : ℕ) (hd : 0 < d) (hsq : Squarefree d)
    (hc : d.Coprime (2 * c)) :
    |(((Finset.Icc 1 U).filter (fun u ↦ d ∣ b + c ^ 2 * u ^ 2)).card : ℝ) -
      (U : ℝ) * scaledRootNumber b d / d| ≤ scaledRootNumber b d := by
  let P (u : ℕ) : Prop := d ∣ b + c ^ 2 * u ^ 2
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (_ ∣ _))
  have hP : Function.Periodic P d := by
    intro u
    change (d ∣ b + c ^ 2 * (u + d) ^ 2) = (d ∣ b + c ^ 2 * u ^ 2)
    simp only [← scaledRoot_natCast_iff, Nat.cast_add, ZMod.natCast_self, add_zero]
  let q := U / d
  let v := scaledRootNumber b d
  let r := ((Finset.Ico 1 (1 + U)).filter P).card
  have hI : Finset.Icc 1 U = Finset.Ico 1 (1 + U) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hq₁ : q * d ≤ U := Nat.div_mul_le_self U d
  have hq₂ : U ≤ (q + 1) * d := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ U hd).le
  have hblocks (k : ℕ) : ((Finset.Ico 1 (1 + k * d)).filter P).card = k * v :=
    (periodic_filter_Ico_card hP 1 k).trans (congrArg (k * ·) (count_scaledRoot b c d hd hsq hc))
  have h₁ : q * v ≤ r := by
    rw [← hblocks]
    exact Finset.card_mono (Finset.filter_subset_filter P
      (Finset.Ico_subset_Ico_right (Nat.add_le_add_left hq₁ 1)))
  have h₂ : r ≤ (q + 1) * v := by
    rw [← hblocks]
    exact Finset.card_mono (Finset.filter_subset_filter P
      (Finset.Ico_subset_Ico_right (Nat.add_le_add_left hq₂ 1)))
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hmain₁ : (q : ℝ) * v ≤ (U : ℝ) / d * v :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hdR).mpr (by exact_mod_cast hq₁)) (Nat.cast_nonneg v)
  have hmain₂ : (U : ℝ) / d * v ≤ ((q : ℝ) + 1) * v :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hdR).mpr (by exact_mod_cast hq₂)) (Nat.cast_nonneg v)
  have hr₁ : (q : ℝ) * v ≤ (r : ℝ) := by exact_mod_cast h₁
  have hr₂ : (r : ℝ) ≤ ((q : ℝ) + 1) * v := by exact_mod_cast h₂
  rw [hI]
  change |(r : ℝ) - (U : ℝ) * v / d| ≤ (v : ℝ)
  rw [mul_div_right_comm, abs_sub_le_iff]
  rw [add_mul, one_mul] at hr₂ hmain₂
  exact ⟨sub_le_iff_le_add'.mpr (hr₂.trans (add_le_add hmain₁ le_rfl)),
    sub_le_iff_le_add'.mpr (hmain₂.trans (add_le_add hr₁ le_rfl))⟩

end PartitionParityEtaPowers
