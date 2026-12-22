/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.ShiftObjects
public import PartitionParityEtaPowers.Shifts.Primitive.RootObjects
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.PowerSeries.Basic
import PartitionParityEtaPowers.Shifts.Contracts.EtaHeckeComp
import PartitionParityEtaPowers.Shifts.Primitive.PrimeCommutator

/-! # Operator cancellation for a fixed reduced root

The auxiliary monoid algebras use ordinary multiplication of indices to combine
*distinct* primes. At a single prime the Hecke divisor rule is instead encoded by
the two exponent operators. Their commutator leaves only the shifts counted by
`shiftSet`.
-/

public section

namespace PartitionParityEtaPowers.Shifts

noncomputable section

private abbrev K := ZMod 2
private abbrev Op := EtaForm →ₗ[K] EtaForm

private def pack (S : Finset ℕ) (v : ℕ → ℕ) : ℕ := ∏ p ∈ S, p ^ v p

private theorem pack_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℕ → ℕ) :
    pack S v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero

private theorem factorization_pack {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (v : ℕ → ℕ) (p : ℕ) : (pack S v).factorization p = if p ∈ S then v p else 0 := by
  rw [pack, Nat.factorization_prod_apply (fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero)]
  calc
    _ = ∑ q ∈ S, if q = p then v q else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      by_cases h : q = p
      · subst q
        simp [Nat.factorization_pow, (hS p hq).factorization]
      · simp [Nat.factorization_pow, (hS q hq).factorization, h]
    _ = _ := by simp

private def PrimeSupported (S : Finset ℕ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ n.primeFactors ⊆ S

private theorem PrimeSupported.factorization_zero {S : Finset ℕ} {n p : ℕ}
    (hn : PrimeSupported S n) (hp : p ∉ S) : n.factorization p = 0 := by
  have h : p ∉ n.factorization.support := fun h ↦ hp (hn.2 (Nat.support_factorization n ▸ h))
  exact Finsupp.notMem_support_iff.mp h

private theorem PrimeSupported.pack_eq {S : Finset ℕ} {n : ℕ} (hn : PrimeSupported S n) :
    pack S n.factorization = n := by
  calc
    pack S n.factorization = pack n.primeFactors n.factorization :=
      (Finset.prod_subset hn.2 fun p _ hp ↦ by
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
        rw [hp, pow_zero]).symm
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.1).symm

private theorem primeSupported_pack {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℕ → ℕ) :
    PrimeSupported S (pack S v) := by
  refine ⟨pack_ne_zero hS v, ?_⟩
  intro p hp
  by_contra h
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_pack hS,
    ite_eq_right h] at hp
  exact hp rfl

private theorem chi_cast_congr {p : ℕ} {x y : ℤ} (h : (x : ZMod p) = (y : ZMod p)) :
    chi p x = chi p y := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' x y p).mp h)

private theorem chi_zero_iff (p : ℕ) [Fact p.Prime] (x : ℤ) :
    chi p x = 0 ↔ (x : ZMod p) = 0 := by
  change jacobiSym x p = 0 ↔ _
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]

private theorem chi_square (p : ℕ) [Fact p.Prime] (x : ℕ) (hx : ¬ p ∣ x) :
    chi p ((x : ℤ) ^ 2) = 1 := by
  change jacobiSym ((x : ℤ) ^ 2) p = 1
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  apply legendreSym.sq_one'
  simpa only [Int.cast_natCast] using mt (ZMod.natCast_eq_zero_iff x p).mp hx

private theorem valuation_cases {p j r A u : ℕ} [hp : Fact p.Prime] {m : ℤ}
    (hj : j ≠ 0) (hm : m ≠ 0) (hmEq : m = (j : ℤ) * r - (A : ℤ) * (u : ℤ) ^ 2)
    (hr : chi p r ≠ 0) (hA : chi p A ≠ 0) (hu : p ^ 2 ∣ j → ¬ p ∣ u) :
    let t := j.factorization p
    let l := m.natAbs.factorization p
    0 < t → (¬ p ∣ u → l = 0) ∧ (p ∣ u → t = 1 ∧ l = 1) := by
  dsimp only
  intro ht
  have hjp : p ∣ j := by
    simpa only [pow_one] using (hp.out.pow_dvd_iff_le_factorization hj).mpr ht
  have hjZ : (j : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff j p).mpr hjp
  have hrZ : (r : ZMod p) ≠ 0 := by simpa only [Int.cast_natCast] using mt (chi_zero_iff p r).mpr hr
  have hAZ : (A : ZMod p) ≠ 0 := by simpa only [Int.cast_natCast] using mt (chi_zero_iff p A).mpr hA
  have hmZ : (m : ZMod p) = -(A : ZMod p) * (u : ZMod p) ^ 2 := by
    rw [hmEq]
    push_cast
    simp [hjZ]
  constructor
  · intro hup
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hmZ]
    exact mul_ne_zero (neg_ne_zero.mpr hAZ)
      (pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff u p).mp hup))
  · intro hup
    have hj₂ : ¬ p ^ 2 ∣ j := fun h ↦ hu h hup
    have ht1 : j.factorization p = 1 := by
      have hlt := mt (hp.out.pow_dvd_iff_le_factorization hj).mpr hj₂
      omega
    refine ⟨ht1, ?_⟩
    have hmp : p ∣ m.natAbs := by
      rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hmZ,
        (ZMod.natCast_eq_zero_iff u p).mpr hup, zero_pow (by decide : 2 ≠ 0), mul_zero]
    have hrp := mt (ZMod.natCast_eq_zero_iff r p).mpr hrZ
    have hr0 : r ≠ 0 := fun h ↦ hrp (h ▸ dvd_zero p)
    have hmul : (j * r).factorization p = 1 := by
      simp [Nat.factorization_mul hj hr0, ht1, Nat.factorization_eq_zero_of_not_dvd hrp]
    have hAU : ((p ^ 2 : ℕ) : ℤ) ∣ (A : ℤ) * (u : ℤ) ^ 2 := by
      push_cast
      exact (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hup) 2).trans (dvd_mul_left _ _)
    have hm₂ : ¬ p ^ 2 ∣ m.natAbs := by
      rw [← Int.natCast_dvd]
      intro h
      have hc := dvd_add h hAU
      rw [hmEq, sub_add_cancel, ← Int.natCast_mul, Int.natCast_dvd_natCast] at hc
      have hle := (hp.out.pow_dvd_iff_le_factorization (mul_ne_zero hj hr0)).mp hc
      omega
    have hm0 : m.natAbs ≠ 0 := (Int.natAbs_ne_zero).mpr hm
    have hlo := (hp.out.pow_dvd_iff_le_factorization (k := 1) hm0).mp (by simpa using hmp)
    have hup := mt (hp.out.pow_dvd_iff_le_factorization hm0).mpr hm₂
    omega

private theorem PrimeSupported.one (S : Finset ℕ) : PrimeSupported S 1 := by
  simp [PrimeSupported]

private theorem PrimeSupported.mono {S T : Finset ℕ} {a : ℕ}
    (ha : PrimeSupported S a) (h : S ⊆ T) : PrimeSupported T a := ⟨ha.1, ha.2.trans h⟩

private theorem PrimeSupported.mul {S : Finset ℕ} {a b : ℕ}
    (ha : PrimeSupported S a) (hb : PrimeSupported S b) : PrimeSupported S (a * b) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  rw [Nat.primeFactors_mul ha.1 hb.1]
  exact Finset.union_subset ha.2 hb.2

private theorem primeSupported_pow (p i : ℕ) (hp : p.Prime) : PrimeSupported {p} (p ^ i) := by
  simpa [pack] using primeSupported_pack (S := {p}) (by simpa using hp) (fun _ ↦ i)

private theorem PrimeSupported.coprime {S T : Finset ℕ} {a b : ℕ}
    (ha : PrimeSupported S a) (hb : PrimeSupported T b) (h : Disjoint S T) : a.Coprime b :=
  (Nat.disjoint_primeFactors ha.1 hb.1).mp (h.mono ha.2 hb.2)

private theorem PrimeSupported.coprime_six {S : Finset ℕ} {a : ℕ}
    (ha : PrimeSupported S a) (hS : ∀ p ∈ S, 3 < p) : a.Coprime 6 := by
  have h6 := primeSupported_pack (S := {2, 3}) (by simp [Nat.prime_two, Nat.prime_three])
    (fun _ ↦ 1)
  have h6' : PrimeSupported {2, 3} 6 := by simpa [pack] using h6
  refine ha.coprime h6' ?_
  rw [Finset.disjoint_left]
  intro p hp h
  have := hS p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem hecke_one : (etaHecke 1 : Op) = 1 :=
  (etaHecke_comp_divisorSum 1 1 (by decide) (by decide) (by decide) (by decide)).2

private theorem hecke_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha6 : a.Coprime 6) (hb6 : b.Coprime 6) (h : a.Coprime b) :
    etaHecke a * etaHecke b = etaHecke (a * b) := by
  change (etaHecke a).comp (etaHecke b) = _
  simpa [Nat.Coprime] using
    (etaHecke_comp_divisorSum a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) ha6 hb6).1.trans
      (by rw [show a.gcd b = 1 from h]; simp)

private theorem hecke_commute {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha6 : a.Coprime 6) (hb6 : b.Coprime 6) : Commute (etaHecke a) (etaHecke b) := by
  change (etaHecke a).comp (etaHecke b) = (etaHecke b).comp (etaHecke a)
  rw [(etaHecke_comp_divisorSum a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) ha6 hb6).1,
    (etaHecke_comp_divisorSum b a (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero ha) hb6 ha6).1,
    Nat.gcd_comm a b, Nat.mul_comm a b]

-- Linearly evaluate a formal coefficient array, without imposing multiplication rules on it.
private def monoidEval {α : Type*} (f : α → Op) : MonoidAlgebra K α →ₗ[K] Op :=
  (Finsupp.linearCombination K f).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] private theorem monoidEval_single {α : Type*} (f : α → Op) (a : α) (r : K) :
    monoidEval f (MonoidAlgebra.single a r) = r • f a := by
  simp [monoidEval, Finsupp.linearCombination_single]

private theorem monoidEval_eq_sum {α : Type*} (f : α → Op) (x : MonoidAlgebra K α) :
    monoidEval f x = ∑ a ∈ x.coeff.support, x.coeff a • f a := by
  simp [monoidEval, Finsupp.linearCombination_apply, Finsupp.sum]

private theorem monoidEval_mul {α : Type*} [Mul α] (f g h : α → Op)
    (x y : MonoidAlgebra K α)
    (H : ∀ a ∈ x.coeff.support, ∀ b ∈ y.coeff.support, f (a * b) = g a * h b) :
    monoidEval f (x * y) = monoidEval g x * monoidEval h y := by
  rw [MonoidAlgebra.mul_def, monoidEval_eq_sum g, monoidEval_eq_sum h, Finset.sum_mul_sum]
  simp only [Finsupp.sum, map_sum, monoidEval_single]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  rw [H a ha b hb, smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem support_mul_of {α : Type*} [Mul α]
    {P Q R : α → Prop} (x y : MonoidAlgebra K α)
    (hx : ∀ a ∈ x.coeff.support, P a) (hy : ∀ b ∈ y.coeff.support, Q b)
    (hmul : ∀ a b, P a → Q b → R (a * b)) : ∀ c ∈ (x * y).coeff.support, R c := by
  classical
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset x y hc)
  exact hmul a b (hx a ha) (hy b hb)

private def heckePoly (a b : ℕ) : MonoidAlgebra K ℕ :=
  ∑ e ∈ (a.gcd b).divisors, MonoidAlgebra.single (a * b / e ^ 2) 1

private theorem eval_heckePoly {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha6 : a.Coprime 6) (hb6 : b.Coprime 6) :
    monoidEval etaHecke (heckePoly a b) = etaHecke a * etaHecke b := by
  change _ = (etaHecke a).comp (etaHecke b)
  rw [(etaHecke_comp_divisorSum a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) ha6 hb6).1]
  simp [heckePoly]

private theorem coeff_hecke_one (a : ℕ) (f : EtaForm) :
    PowerSeries.coeff 1 (etaHecke a f) = PowerSeries.coeff a f := by
  simp [etaHecke]

private theorem eval_hecke_injective : Function.Injective (monoidEval etaHecke) := by
  intro x y h
  apply (MonoidAlgebra.coeffLinearEquiv K).injective
  ext n
  have h' := congrArg (fun L : Op ↦ PowerSeries.coeff 1 (L (PowerSeries.monomial n 1))) h
  have hzero (r : K) : (if r = 0 then 0 else r) = r := by split <;> simp_all
  simpa [monoidEval_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    coeff_hecke_one, PowerSeries.coeff_monomial, Finsupp.mem_support_iff, hzero] using h'

private theorem support_sum_of {α β : Type*} (P : α → Prop) (s : Finset β)
    (f : β → MonoidAlgebra K α) (h : ∀ b ∈ s, ∀ a ∈ (f b).coeff.support, P a) :
    ∀ a ∈ (∑ b ∈ s, f b).coeff.support, P a := by
  intro a ha
  have ha' : a ∈ (∑ b ∈ s, (f b).coeff).support := by
    change a ∈ (∑ b ∈ s, (MonoidAlgebra.coeffLinearEquiv K) (f b)).support
    rwa [← map_sum]
  obtain ⟨b, hb, hab⟩ := Finsupp.mem_support_finsetSum a ha'
  exact h b hb a hab

private theorem gcd_pow_same (p i j : ℕ) : (p ^ i).gcd (p ^ j) = p ^ min i j := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]

private theorem heckePoly_pow {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    heckePoly (p ^ i) (p ^ j) = ∑ k ∈ Finset.range (min i j + 1),
      MonoidAlgebra.single (p ^ (i + j - 2 * k)) 1 := by
  rw [heckePoly, gcd_pow_same, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  have hk' := Finset.mem_range.mp hk
  have hle : k * 2 ≤ i + j := by omega
  have hmul : p ^ i * p ^ j = p ^ (i + j - 2 * k) * (p ^ k) ^ 2 := by
    rw [← pow_add, ← pow_mul, ← pow_add, Nat.mul_comm 2 k, Nat.sub_add_cancel hle]
  rw [hmul]
  exact Nat.mul_div_cancel _ (pow_pos (pow_pos hp.pos _) _)

private theorem support_heckePoly_pow {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    ∀ a ∈ (heckePoly (p ^ i) (p ^ j)).coeff.support, PrimeSupported {p} a := by
  rw [heckePoly_pow hp]
  refine support_sum_of _ _ _ fun k _ a ha ↦ ?_
  have h : a = p ^ (i + j - 2 * k) := by simpa using ha
  subst a
  exact primeSupported_pow _ _ hp

private theorem support_prod_heckePoly {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (i j : ℕ → ℕ) :
    ∀ a ∈ (∏ p ∈ S, heckePoly (p ^ i p) (p ^ j p)).coeff.support, PrimeSupported S a := by
  induction S using Finset.induction_on with
  | empty =>
      intro a ha
      have h : a = 1 := by simpa using ha
      subst a
      exact PrimeSupported.one _
  | @insert p S hp ih =>
      rw [Finset.prod_insert hp]
      refine support_mul_of _ _ (support_heckePoly_pow (hS p (Finset.mem_insert_self p S)) _ _)
        (ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)) ?_
      intro a b ha hb
      exact (ha.mono (by simp)).mul (hb.mono (Finset.subset_insert _ _))

private theorem heckePoly_pack {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (i j : ℕ → ℕ) : heckePoly (pack S i) (pack S j) =
      ∏ p ∈ S, heckePoly (p ^ i p) (p ^ j p) := by
  induction S using Finset.induction_on with
  | empty => simp [pack, heckePoly, MonoidAlgebra.one_def]
  | @insert p S hp ih =>
      have hPS : Disjoint ({p} : Finset ℕ) S := Finset.disjoint_singleton_left.mpr hp
      have hp' := hS p (Finset.mem_insert_self p S)
      have hS' : ∀ q ∈ S, q.Prime ∧ 3 < q := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      have hPri : ∀ q ∈ S, q.Prime := fun q hq ↦ (hS' q hq).1
      have hBig : ∀ q ∈ S, 3 < q := fun q hq ↦ (hS' q hq).2
      have hsix : ∀ a, PrimeSupported {p} a → a.Coprime 6 := fun a ha ↦
        ha.coprime_six (by simpa using hp'.2)
      have hpi := primeSupported_pow p (i p) hp'.1
      have hpj := primeSupported_pow p (j p) hp'.1
      have hsi := primeSupported_pack hPri i
      have hsj := primeSupported_pack hPri j
      have hi := hpi.coprime hsi hPS
      have hj := hpj.coprime hsj hPS
      have hc := hecke_commute hsi.1 hpj.1 (hsi.coprime_six hBig) (hsix _ hpj)
      simp only [pack, Finset.prod_insert hp] at ⊢
      change heckePoly (p ^ i p * pack S i) (p ^ j p * pack S j) = _
      apply eval_hecke_injective
      rw [monoidEval_mul etaHecke etaHecke etaHecke]
      · rw [← ih hS', eval_heckePoly (mul_ne_zero hpi.1 hsi.1) (mul_ne_zero hpj.1 hsj.1)
            ((hsix _ hpi).mul_left (hsi.coprime_six hBig))
            ((hsix _ hpj).mul_left (hsj.coprime_six hBig)),
          eval_heckePoly hpi.1 hpj.1 (hsix _ hpi) (hsix _ hpj),
          eval_heckePoly hsi.1 hsj.1 (hsi.coprime_six hBig) (hsj.coprime_six hBig),
          ← hecke_mul hpi.1 hsi.1 (hsix _ hpi) (hsi.coprime_six hBig) hi,
          ← hecke_mul hpj.1 hsj.1 (hsix _ hpj) (hsj.coprime_six hBig) hj]
        simp only [mul_assoc]
        rw [← mul_assoc (etaHecke (pack S i)), hc.eq, mul_assoc]
      · intro a ha b hb
        have ha' := support_heckePoly_pow hp'.1 _ _ a ha
        have hb' := support_prod_heckePoly hPri i j b hb
        exact (hecke_mul ha'.1 hb'.1 (hsix a ha') (hb'.coprime_six hBig)
          (ha'.coprime hb' hPS)).symm

-- The column test is local: a square root exists precisely when every exponent passes the slice.
private def groupBasis (S : Finset ℕ) (t l : ℕ → ℕ) (ac : ℕ × ℕ) : Op :=
  if ∀ p ∈ S, t p ≤ ac.2.factorization p ∧ ac.2.factorization p ≡ t p [MOD 2] then
    etaHecke ac.1 * etaHecke (pack S fun p ↦ ac.2.factorization p - t p + l p)
  else 0

private theorem groupBasis_singleton (p : ℕ) (hp : p.Prime) (t l : ℕ → ℕ) (i k : ℕ) :
    groupBasis {p} t l (p ^ i, p ^ k) =
      if t p ≤ k ∧ k ≡ t p [MOD 2] then
        etaHecke (p ^ i) * etaHecke (p ^ (k - t p + l p)) else 0 := by
  simp [groupBasis, pack, Nat.factorization_pow, hp.factorization]

private theorem groupBasis_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S)
    (hS : ∀ q ∈ insert p S, q.Prime ∧ 3 < q) (t l : ℕ → ℕ) (i k : ℕ)
    {a c : ℕ} (ha : PrimeSupported S a) (hc : PrimeSupported S c) :
    groupBasis (insert p S) t l (p ^ i * a, p ^ k * c) =
      groupBasis {p} t l (p ^ i, p ^ k) * groupBasis S t l (a, c) := by
  have hp' := hS p (Finset.mem_insert_self p S)
  have hPri : ∀ q ∈ S, q.Prime := fun q hq ↦ (hS q (Finset.mem_insert_of_mem hq)).1
  have hBig : ∀ q ∈ S, 3 < q := fun q hq ↦ (hS q (Finset.mem_insert_of_mem hq)).2
  have hpBig : ∀ q ∈ ({p} : Finset ℕ), 3 < q := by simpa using hp'.2
  have hdis : Disjoint ({p} : Finset ℕ) S := Finset.disjoint_singleton_left.mpr hp
  have hfac : ∀ q, (p ^ k * c).factorization q = if q = p then k else c.factorization q := by
    intro q
    by_cases h : q = p
    · subst q
      simp [Nat.factorization_mul (pow_ne_zero _ hp'.1.ne_zero) hc.1, Nat.factorization_pow,
        hp'.1.factorization, hc.factorization_zero hp]
    · simp [Nat.factorization_mul (pow_ne_zero _ hp'.1.ne_zero) hc.1, Nat.factorization_pow,
        hp'.1.factorization, h]
  have hfac' : ∀ q ∈ S, (p ^ k * c).factorization q = c.factorization q := by
    intro q hq
    have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
    rw [hfac, ite_eq_right hqp]
  have hcond :
      (∀ q ∈ insert p S, t q ≤ (p ^ k * c).factorization q ∧ (p ^ k * c).factorization q ≡ t q
        [MOD 2]) ↔
      (t p ≤ k ∧ k ≡ t p [MOD 2]) ∧
        ∀ q ∈ S, t q ≤ c.factorization q ∧ c.factorization q ≡ t q [MOD 2] := by
    rw [Finset.forall_mem_insert, hfac p, ite_eq_left rfl]
    exact and_congr_right fun _ ↦
      ⟨fun h q hq ↦ hfac' q hq ▸ h q hq, fun h q hq ↦ (hfac' q hq).symm ▸ h q hq⟩
  have hprod : pack (insert p S) (fun q ↦ (p ^ k * c).factorization q - t q + l q) =
      p ^ (k - t p + l p) * pack S (fun q ↦ c.factorization q - t q + l q) := by
    unfold pack
    rw [Finset.prod_insert hp]
    dsimp only
    rw [hfac p, ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hfac' q hq]
  rw [groupBasis_singleton p hp'.1]
  unfold groupBasis
  simp only [hcond, hprod]
  by_cases h₁ : t p ≤ k ∧ k ≡ t p [MOD 2]
  · by_cases h₂ : ∀ q ∈ S, t q ≤ c.factorization q ∧ c.factorization q ≡ t q [MOD 2]
    · rw [ite_eq_left (And.intro h₁ h₂), ite_eq_left h₁, ite_eq_left h₂]
      have hi := primeSupported_pow p i hp'.1
      have hi' := primeSupported_pow p (k - t p + l p) hp'.1
      have hpack := primeSupported_pack hPri (fun q ↦ c.factorization q - t q + l q)
      rw [← hecke_mul hi.1 ha.1 (hi.coprime_six hpBig) (ha.coprime_six hBig) (hi.coprime ha hdis),
        ← hecke_mul hi'.1 hpack.1 (hi'.coprime_six hpBig) (hpack.coprime_six hBig)
          (hi'.coprime hpack hdis)]
      simp only [mul_assoc]
      have hcom := hecke_commute ha.1 hi'.1 (ha.coprime_six hBig) (hi'.coprime_six hpBig)
      rw [← mul_assoc (etaHecke a), hcom.eq, mul_assoc]
    · simp [h₁, h₂]
  · simp [h₁]

private theorem groupBasis_eq_rootSum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {j c : ℕ} (hj : PrimeSupported S j) (hc : PrimeSupported S c) (a : ℕ) (l : ℕ → ℕ) :
    groupBasis S j.factorization l (a, c) =
      ∑ h ∈ (Finset.Icc 1 c).filter (fun h ↦ c = j * h ^ 2),
        etaHecke a * etaHecke (h ^ 2 * pack S l) := by
  classical
  unfold groupBasis
  dsimp only
  by_cases hcond : ∀ p ∈ S, j.factorization p ≤ c.factorization p ∧
      c.factorization p ≡ j.factorization p [MOD 2]
  · rw [ite_eq_left hcond]
    let v : ℕ → ℕ := fun p ↦ (c.factorization p - j.factorization p) / 2
    let h := pack S v
    have hh : h ≠ 0 := pack_ne_zero hS v
    have hdecomp : c = j * h ^ 2 := by
      apply Nat.eq_of_factorization_eq' hc.1 (mul_ne_zero hj.1 (pow_ne_zero _ hh))
      ext p
      rw [Nat.factorization_mul hj.1 (pow_ne_zero _ hh), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, factorization_pack hS]
      by_cases hp : p ∈ S
      · rw [ite_eq_left hp]
        have h := hcond p hp
        change _ = _ + 2 * ((c.factorization p - j.factorization p) / 2)
        rw [Nat.ModEq] at h
        omega
      · simp [hp, hj.factorization_zero hp, hc.factorization_zero hp]
    have hhc : h ∣ c := by
      rw [hdecomp, pow_two]
      exact (dvd_mul_right h h).trans (dvd_mul_left _ _)
    have hmem : h ∈ (Finset.Icc 1 c).filter (fun h ↦ c = j * h ^ 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hh,
        Nat.le_of_dvd (Nat.pos_of_ne_zero hc.1) hhc⟩, hdecomp⟩
    rw [Finset.sum_eq_single_of_mem h hmem]
    · congr 2
      unfold h pack
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [← pow_mul, ← pow_add]
      congr 1
      have h := hcond p hp
      rw [Nat.ModEq] at h
      dsimp [v]
      omega
    · intro h' hh' hne
      have heq := (Finset.mem_filter.mp hh').2
      rw [hdecomp] at heq
      have heq' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj.1) heq
      exact (hne ((Nat.pow_left_injective (by decide : 2 ≠ 0) heq').symm)).elim
  · rw [ite_eq_right hcond, Finset.sum_eq_zero]
    intro h hh
    exfalso
    apply hcond
    intro p _
    obtain ⟨hh, heq⟩ := Finset.mem_filter.mp hh
    have h0 := Nat.pos_iff_ne_zero.mp ((Finset.mem_Icc.mp hh).1)
    rw [heq, Nat.factorization_mul hj.1 (pow_ne_zero _ h0), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.ModEq]
    omega

private abbrev PairAlg := MonoidAlgebra K (ℕ × ℕ)

private def leftAxis : ℕ →* ℕ × ℕ where
  toFun a := (a, 1)
  map_one' := rfl
  map_mul' _ _ := by simp

private def rightAxis : ℕ →* ℕ × ℕ where
  toFun b := (1, b)
  map_one' := rfl
  map_mul' _ _ := by simp

private def pairPoly (a c b d : ℕ) : PairAlg :=
  MonoidAlgebra.mapDomainRingHom K leftAxis (heckePoly a b) *
    MonoidAlgebra.mapDomainRingHom K rightAxis (heckePoly c d)

private theorem pairPoly_eq_sum (a c b d : ℕ) : pairPoly a c b d =
    ∑ e ∈ (a.gcd b).divisors, ∑ f ∈ (c.gcd d).divisors,
      MonoidAlgebra.single (a * b / e ^ 2, c * d / f ^ 2) 1 := by
  simp only [pairPoly, heckePoly, map_sum, Finset.sum_mul_sum]
  simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.single_mul_single, leftAxis, rightAxis]

private theorem pairPoly_pack {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (a c b d : ℕ → ℕ) : pairPoly (pack S a) (pack S c) (pack S b) (pack S d) =
      ∏ p ∈ S, pairPoly (p ^ a p) (p ^ c p) (p ^ b p) (p ^ d p) := by
  simp only [pairPoly, heckePoly_pack hS, map_prod, Finset.prod_mul_distrib]

private def localPoly (p i k : ℕ) : PairAlg :=
  pairPoly (p ^ 2) 1 (p ^ i) (p ^ k) + pairPoly 1 (p ^ 2) (p ^ i) (p ^ k)

private theorem pack_indicator {S U : Finset ℕ} (hU : U ⊆ S) (n : ℕ) :
    pack S (fun p ↦ if p ∈ U then n else 0) = (U.prod id) ^ n := by
  rw [pack, ← Finset.prod_pow]
  exact (Finset.prod_subset_one_on_sdiff hU
    (fun p hp ↦ by simp [(Finset.mem_sdiff.mp hp).2]) (fun p hp ↦ by simp [hp])).symm

private theorem sum_pairPoly_eq_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (i k : ℕ → ℕ) :
    (∑ U ∈ S.powerset,
      pairPoly ((U.prod id) ^ 2) (((S \ U).prod id) ^ 2) (pack S i) (pack S k)) =
        ∏ p ∈ S, localPoly p (i p) (k p) := by
  rw [show (∏ p ∈ S, localPoly p (i p) (k p)) = _ from Finset.prod_add _ _ S]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUS := Finset.mem_powerset.mp hU
  rw [← pack_indicator hUS 2, ← pack_indicator (Finset.sdiff_subset (s := S) (t := U)) 2,
    pairPoly_pack hS, ← Finset.prod_sdiff hUS]
  rw [mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp [hp, Finset.mem_sdiff]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp [(Finset.mem_sdiff.mp hp).2, hp]

private def tensorPolyMul : HeckeTensor →ₗ[K] (HeckeTensor →ₗ[K] PairAlg) :=
  Finsupp.linearCombination K fun ac ↦
    Finsupp.linearCombination K fun bd ↦ pairPoly ac.1 ac.2 bd.1 bd.2

private theorem tensorPolyMul_eq (V W : HeckeTensor) :
    tensorPolyMul V W = (MonoidAlgebra.coeffLinearEquiv K).symm (heckeTensorMul V W) := by
  simp only [tensorPolyMul, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, heckeTensorMul, map_sum]
  refine Finset.sum_congr rfl fun ac _ ↦ ?_
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun bd _ ↦ ?_
  simp only [pairPoly_eq_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  ext x
  simp [Finsupp.single_apply]

private theorem tensorCoeff_eq_prod {S F : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hF : ∀ b ∈ F, PrimeSupported S b) :
    (MonoidAlgebra.coeffLinearEquiv K).symm (heckeTensorCoeff F S) =
      ∑ b ∈ F, ∑ d ∈ F, ∏ p ∈ S, localPoly p (b.factorization p) (d.factorization p) := by
  rw [heckeTensorCoeff, ← tensorPolyMul_eq]
  simp only [map_sum, LinearMap.sum_apply, tensorPolyMul, Finsupp.linearCombination_single,
    one_smul]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← sum_pairPoly_eq_prod hS, (hF b hb).pack_eq, (hF d hd).pack_eq]

private abbrev Exp := ℕ →₀ K

private def evalPrime (p : ℕ) : Exp →ₗ[K] Op :=
  Finsupp.linearCombination K fun i ↦ etaHecke (p ^ i)

private def embedPrime (p : ℕ) : Exp →ₗ[K] MonoidAlgebra K ℕ :=
  Finsupp.linearCombination K fun i ↦ MonoidAlgebra.single (p ^ i) 1

private theorem basis_nat (i : ℕ) : E[(i : ℤ)] = Finsupp.single i 1 := by
  simp [signedPrimeBasis]

private theorem basis_smul (i : ℕ) (r : K) : Finsupp.single i r = r • E[(i : ℤ)] := by
  simp [basis_nat, Finsupp.smul_single]

@[simp] private theorem embedPrime_single (p i : ℕ) (r : K) :
    embedPrime p (Finsupp.single i r) = MonoidAlgebra.single (p ^ i) r := by
  rw [embedPrime, Finsupp.linearCombination_single]
  ext n
  simp [Finsupp.single_apply]

@[simp] private theorem embedPrime_basis (p i : ℕ) :
    embedPrime p E[(i : ℤ)] = MonoidAlgebra.single (p ^ i) 1 := by rw [basis_nat, embedPrime_single]

@[simp] private theorem evalPrime_basis (p i : ℕ) : evalPrime p E[(i : ℤ)] = etaHecke (p ^ i) := by
  simp [evalPrime, basis_nat, Finsupp.linearCombination_single]

private theorem shift_basis (i : ℕ) : primeExponentShift E[(i : ℤ)] =
    E[(i : ℤ) + 2] + E[(i : ℤ) - 2] + (if i = 0 then E[0] else 0) := by
  rw [basis_nat, primeExponentShift, Finsupp.linearCombination_single, one_smul]

private theorem slice_basis (i t l : ℕ) : primeExponentSlice t l E[(i : ℤ)] =
    if t ≤ i ∧ i ≡ t [MOD 2] then E[((i - t + l : ℕ) : ℤ)] else 0 := by
  rw [basis_nat, primeExponentSlice, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · congr 1
    have := h.1
    omega
  · rfl

private theorem heckePoly_one (b : ℕ) : heckePoly 1 b = MonoidAlgebra.single b 1 := by
  simp [heckePoly]

private theorem zmod_two_add_self {N : Type*} [AddCommMonoid N] [Module K N] (x : N) :
    x + x = 0 := by rw [← two_smul K x, show (2 : K) = 0 by decide, zero_smul]

private theorem heckePoly_two {p : ℕ} (hp : p.Prime) (i : ℕ) :
    heckePoly (p ^ 2) (p ^ i) = embedPrime p (primeExponentShift E[(i : ℤ)] + E[(i : ℤ)]) := by
  rw [heckePoly_pow hp, shift_basis]
  rcases i with _ | _ | i
  · simp [signedPrimeBasis, zmod_two_add_self, add_assoc]
  · simp [signedPrimeBasis, Finset.sum_range_succ, add_comm]
  · have hi : min 2 (i + 1 + 1) = 2 := by omega
    have ha : ((i + 1 + 1 : ℕ) : ℤ) + 2 = ((i + 1 + 1 + 2 : ℕ) : ℤ) := by omega
    have hb : ((i + 1 + 1 : ℕ) : ℤ) - 2 = (i : ℤ) := by omega
    rw [hi, ha, hb]
    simp only [map_add, embedPrime_basis, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have h₀ : 2 + (i + 1 + 1) - 2 * 0 = i + 1 + 1 + 2 := by omega
    have h₁ : 2 + (i + 1 + 1) - 2 * 1 = i + 1 + 1 := by omega
    have h₂ : 2 + (i + 1 + 1) - 2 * 2 = i := by omega
    simp only [h₀, h₁, h₂, zero_add]
    ac_rfl

private theorem evalPrime_embed (p : ℕ) (v : Exp) :
    monoidEval etaHecke (embedPrime p v) = evalPrime p v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single i r => simp [evalPrime, Finsupp.linearCombination_single]

private theorem evalPrime_add_shift {p : ℕ} (hp : p.Prime) (hpbig : 3 < p) (v : Exp) :
    evalPrime p (primeExponentShift v + v) = etaHecke (p ^ 2) * evalPrime p v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add] at hx hy ⊢
    rw [← hx, ← hy]
    ac_rfl
  | single i r =>
    have hp_i := primeSupported_pow p i hp
    have hp_2 := primeSupported_pow p 2 hp
    have hpBig : ∀ q ∈ ({p} : Finset ℕ), 3 < q := by simpa using hpbig
    rw [basis_smul, map_smul, ← smul_add, map_smul, map_smul, mul_smul_comm,
      ← evalPrime_embed, ← heckePoly_two hp, eval_heckePoly hp_2.1 hp_i.1
        (hp_2.coprime_six hpBig) (hp_i.coprime_six hpBig), evalPrime_basis]

-- At one prime, evaluating a pair applies the slice to the column before composing the operators.
private def expPair (p : ℕ) (v w : Exp) : PairAlg :=
  MonoidAlgebra.mapDomainRingHom K leftAxis (embedPrime p v) *
    MonoidAlgebra.mapDomainRingHom K rightAxis (embedPrime p w)

private theorem eval_expPair {p : ℕ} (hp : p.Prime) (t l : ℕ → ℕ) (v w : Exp) :
    monoidEval (groupBasis {p} t l) (expPair p v w) =
      evalPrime p v * evalPrime p (primeExponentSlice (t p) (l p) w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [expPair]
  | add x y hx hy => simp only [expPair, map_add, add_mul] at hx hy ⊢; rw [hx, hy]
  | single i r =>
    induction w using Finsupp.induction_linear with
    | zero => simp [expPair]
    | add x y hx hy => simp only [expPair, map_add, mul_add] at hx hy ⊢; rw [hx, hy]
    | single k s =>
      simp only [expPair, embedPrime_single, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, leftAxis, rightAxis, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidAlgebra.single_mul_single, Prod.mul_def, mul_one, one_mul, monoidEval_single,
        groupBasis_singleton p hp]
      rw [basis_smul i, basis_smul k, map_smul, map_smul, map_smul, evalPrime_basis, slice_basis]
      split_ifs with h
      · rw [evalPrime_basis, smul_mul_assoc, mul_smul_comm, smul_smul]
      · simp

private def commVector (i t l : ℕ) : Exp :=
  (primeExponentShift.comp (primeExponentSlice t l) +
    (primeExponentSlice t l).comp primeExponentShift) E[(i : ℤ)]

private theorem eval_localPoly {p : ℕ} (hp : p.Prime) (hpbig : 3 < p) (t l : ℕ → ℕ)
    (i k : ℕ) : monoidEval (groupBasis {p} t l) (localPoly p i k) =
      etaHecke (p ^ i) * evalPrime p (commVector k (t p) (l p)) := by
  simp only [localPoly, pairPoly, heckePoly_one, heckePoly_two hp, ← embedPrime_basis]
  change monoidEval (groupBasis {p} t l)
    (expPair p (primeExponentShift E[(i : ℤ)] + E[(i : ℤ)]) E[(k : ℤ)] +
     expPair p E[(i : ℤ)] (primeExponentShift E[(k : ℤ)] + E[(k : ℤ)])) = _
  simp only [map_add, eval_expPair hp, evalPrime_basis, evalPrime_add_shift hp hpbig]
  have hpBig : ∀ q ∈ ({p} : Finset ℕ), 3 < q := by simpa using hpbig
  have h₂ := primeSupported_pow p 2 hp
  have hᵢ := primeSupported_pow p i hp
  have hCom := hecke_commute h₂.1 hᵢ.1 (h₂.coprime_six hpBig) (hᵢ.coprime_six hpBig)
  rw [hCom.eq, mul_assoc, ← mul_add, ← evalPrime_add_shift hp hpbig]
  simp only [commVector, LinearMap.comp_apply, LinearMap.add_apply, map_add]
  congr 1
  rw [add_assoc, add_left_comm (evalPrime p (primeExponentSlice (t p) (l p) E[(k : ℤ)])),
    zmod_two_add_self, add_zero]

private def PairSupported (S : Finset ℕ) (ac : ℕ × ℕ) : Prop :=
  PrimeSupported S ac.1 ∧ PrimeSupported S ac.2

private theorem support_pairPoly_pow {p : ℕ} (hp : p.Prime) (a c i k : ℕ) :
    ∀ ac ∈ (pairPoly (p ^ a) (p ^ c) (p ^ i) (p ^ k)).coeff.support,
      PairSupported {p} ac := by
  simp only [pairPoly, heckePoly_pow hp, map_sum, Finset.sum_mul_sum]
  refine support_sum_of _ _ _ fun e _ ↦ support_sum_of _ _ _ fun f _ ac hac ↦ ?_
  have h : ac = (p ^ (a + i - 2 * e), p ^ (c + k - 2 * f)) := by
    simpa [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.single_mul_single,
      leftAxis, rightAxis] using hac
  subst ac
  exact ⟨primeSupported_pow _ _ hp, primeSupported_pow _ _ hp⟩

private theorem support_localPoly {p : ℕ} (hp : p.Prime) (i k : ℕ) :
    ∀ ac ∈ (localPoly p i k).coeff.support, PairSupported {p} ac := by
  intro ac hac
  unfold localPoly at hac
  rw [MonoidAlgebra.coeff_add] at hac
  rcases Finset.mem_union.mp (Finsupp.support_add hac) with h | h
  · exact support_pairPoly_pow hp 2 0 i k ac h
  · exact support_pairPoly_pow hp 0 2 i k ac h

private theorem support_prod_localPoly {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (i k : ℕ → ℕ) : ∀ ac ∈ (∏ p ∈ S, localPoly p (i p) (k p)).coeff.support,
      PairSupported S ac := by
  induction S using Finset.induction_on with
  | empty =>
      intro ac hac
      have h : ac = 1 := by simpa using hac
      subst ac
      exact ⟨PrimeSupported.one _, PrimeSupported.one _⟩
  | @insert p S hp ih =>
      rw [Finset.prod_insert hp]
      refine support_mul_of _ _ (support_localPoly (hS p (Finset.mem_insert_self p S)) _ _)
        (ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)) ?_
      intro a b ha hb
      exact ⟨(ha.1.mono (by simp)).mul (hb.1.mono (Finset.subset_insert _ _)),
        (ha.2.mono (by simp)).mul (hb.2.mono (Finset.subset_insert _ _))⟩

private theorem eval_prod_localPoly_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S)
    (hS : ∀ q ∈ insert p S, q.Prime ∧ 3 < q) (t l i k : ℕ → ℕ) :
    monoidEval (groupBasis (insert p S) t l) (∏ q ∈ insert p S, localPoly q (i q) (k q)) =
      (etaHecke (p ^ i p) * evalPrime p (commVector (k p) (t p) (l p))) *
        monoidEval (groupBasis S t l) (∏ q ∈ S, localPoly q (i q) (k q)) := by
  have hp' := hS p (Finset.mem_insert_self p S)
  rw [Finset.prod_insert hp, ← eval_localPoly hp'.1 hp'.2 t l]
  refine monoidEval_mul _ _ _ _ _ fun a ha b hb ↦ ?_
  have ha' := support_localPoly hp'.1 _ _ a ha
  have hb' := support_prod_localPoly (fun q hq ↦ (hS q (Finset.mem_insert_of_mem hq)).1) i k b hb
  have ha₁ : p ^ a.1.factorization p = a.1 := by simpa [pack] using ha'.1.pack_eq
  have ha₂ : p ^ a.2.factorization p = a.2 := by simpa [pack] using ha'.2.pack_eq
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simpa only [ha₁, ha₂, Prod.mul_def] using
    groupBasis_insert hp hS t l (a₁.factorization p) (a₂.factorization p) hb'.1 hb'.2

private theorem eval_prod_localPoly_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (t l i k : ℕ → ℕ) (hz : ∃ p ∈ S, commVector (k p) (t p) (l p) = 0) :
    monoidEval (groupBasis S t l) (∏ p ∈ S, localPoly p (i p) (k p)) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp at hz
  | @insert p S hp ih =>
      rw [eval_prod_localPoly_insert hp hS]
      obtain ⟨q, hq, hzero⟩ := hz
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [hzero, map_zero, mul_zero, zero_mul]
      · rw [ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)) ⟨q, hq, hzero⟩, mul_zero]

private theorem eval_prod_localPoly_basis {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (t l i k : ℕ → ℕ) (h : ∀ p ∈ S, commVector (k p) (t p) (l p) = E[0]) :
    monoidEval (groupBasis S t l) (∏ p ∈ S, localPoly p (i p) (k p)) = etaHecke (pack S i) := by
  induction S using Finset.induction_on with
  | empty => simp [pack, groupBasis, MonoidAlgebra.one_def, hecke_one]
  | @insert p S hp ih =>
      have hS' : ∀ q ∈ S, q.Prime ∧ 3 < q := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      have hp' := hS p (Finset.mem_insert_self p S)
      have ha := primeSupported_pow p (i p) hp'.1
      have hb := primeSupported_pack (fun q hq ↦ (hS' q hq).1) i
      have hh : commVector (k p) (t p) (l p) = E[(↑(0 : ℕ) : ℤ)] :=
        h p (Finset.mem_insert_self p S)
      rw [eval_prod_localPoly_insert hp hS, hh, evalPrime_basis, pow_zero, hecke_one, mul_one,
        ih hS' (fun p hp ↦ h p (Finset.mem_insert_of_mem hp))]
      have hpack : pack (insert p S) i = p ^ i p * pack S i := Finset.prod_insert hp
      rw [hpack]
      exact hecke_mul ha.1 hb.1 (ha.coprime_six (by simpa using hp'.2))
        (hb.coprime_six (fun q hq ↦ (hS' q hq).2))
        (ha.coprime hb (Finset.disjoint_singleton_left.mpr hp))

private def rootSum (W : HeckeTensor) (j z : ℕ) : Op :=
  ∑ ac ∈ W.support, ∑ h ∈ (Finset.Icc 1 ac.2).filter (fun h ↦ ac.2 = j * h ^ 2),
    W ac • (etaHecke ac.1 * etaHecke (h ^ 2 * z))

private theorem rootSum_eq_local {S F : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hF : ∀ b ∈ F, PrimeSupported S b) {j : ℕ} (hj : PrimeSupported S j) (l : ℕ → ℕ) :
    rootSum (heckeTensorCoeff F S) j (pack S l) =
      ∑ b ∈ F, ∑ d ∈ F, monoidEval (groupBasis S j.factorization l)
        (∏ p ∈ S, localPoly p (b.factorization p) (d.factorization p)) := by
  let G : ℕ × ℕ → Op := fun ac ↦
    ∑ h ∈ (Finset.Icc 1 ac.2).filter (fun h ↦ ac.2 = j * h ^ 2),
      etaHecke ac.1 * etaHecke (h ^ 2 * pack S l)
  have hPri : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  calc
    _ = monoidEval G ((MonoidAlgebra.coeffLinearEquiv K).symm (heckeTensorCoeff F S)) := by
      simp [rootSum, G, monoidEval_eq_sum, Finset.smul_sum]
    _ = ∑ b ∈ F, ∑ d ∈ F,
        monoidEval G (∏ p ∈ S, localPoly p (b.factorization p) (d.factorization p)) := by
      rw [tensorCoeff_eq_prod hS hF]
      simp only [map_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [monoidEval_eq_sum]
      refine Finset.sum_congr rfl fun ac hac ↦ ?_
      rw [groupBasis_eq_rootSum hPri hj (support_prod_localPoly hPri _ _ ac hac).2]

private theorem modulus_pack (S : Finset ℕ) : pack S (fun _ ↦ 1) = S.prod id := by simp [pack]

private theorem modulus_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : S.prod id ≠ 0 := by
  rw [← modulus_pack]
  exact pack_ne_zero hS _

private theorem modulus_dvd_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {j : ℕ} (hj : j ≠ 0) :
    S.prod id ∣ j ↔ ∀ p ∈ S, 0 < j.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (modulus_ne_zero hS) hj, ← modulus_pack S]
  constructor
  · intro h p hp
    have h' := h p
    rwa [factorization_pack hS, ite_eq_left hp] at h'
  · intro h p
    rw [factorization_pack hS]
    split_ifs with hp
    · exact h p hp
    · exact Nat.zero_le _

private theorem coprime_modulus_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (u : ℕ) :
    u.Coprime (S.prod id) ↔ ∀ p ∈ S, ¬ p ∣ u := by
  rw [Nat.coprime_prod_right_iff]
  exact ⟨fun h p hp ↦ (hS p hp).coprime_iff_not_dvd.mp (h p hp).symm,
    fun h p hp ↦ ((hS p hp).coprime_iff_not_dvd.mpr (h p hp)).symm⟩

-- Each prime exponent of a surviving multiplier differs from the shift's exponent by zero or two.
private def StepTwo (S : Finset ℕ) (j b : ℕ) : Prop :=
  ∀ p ∈ S, b.factorization p = j.factorization p ∨ b.factorization p + 2 = j.factorization p

private theorem stepTwo_iff_exists {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {j b : ℕ} (hj : PrimeSupported S j) (hb : PrimeSupported S b) :
    StepTwo S j b ↔ ∃ h ∈ (S.prod id).divisors, j = b * h ^ 2 := by
  classical
  constructor
  · intro hdif
    let v : ℕ → ℕ := fun p ↦ if b.factorization p = j.factorization p then 0 else 1
    let h := pack S v
    have hh : h ≠ 0 := pack_ne_zero hS _
    have hle : h.factorization ≤ (S.prod id).factorization := by
      intro p
      rw [← modulus_pack S, factorization_pack hS, factorization_pack hS]
      split_ifs with hp
      · dsimp [v]
        split <;> omega
      · rfl
    refine ⟨h, Nat.mem_divisors.mpr
      ⟨(Nat.factorization_le_iff_dvd hh (modulus_ne_zero hS)).mp hle, modulus_ne_zero hS⟩, ?_⟩
    apply Nat.eq_of_factorization_eq' hj.1 (mul_ne_zero hb.1 (pow_ne_zero _ hh))
    ext p
    rw [Nat.factorization_mul hb.1 (pow_ne_zero _ hh), Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, nsmul_eq_mul, factorization_pack hS]
    by_cases hp : p ∈ S
    · rcases hdif p hp with hd | hd
      · simp [hp, v, hd]
      · simp [hp, v, ← hd]
    · simp [hp, hj.factorization_zero hp, hb.factorization_zero hp]
  · rintro ⟨h, hmem, hEq⟩ p hp
    have hh := (Nat.pos_of_mem_divisors hmem).ne'
    have hle := (Nat.factorization_le_iff_dvd hh (modulus_ne_zero hS)).mpr
      (Nat.dvd_of_mem_divisors hmem) p
    rw [← modulus_pack S, factorization_pack hS, ite_eq_left hp] at hle
    rw [hEq, Nat.factorization_mul hb.1 (pow_ne_zero _ hh), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    omega

private theorem commVector_regular (i t l : ℕ) (ht : 0 < t) (hl : l = 0) :
    commVector i t l = if i = t ∨ i + 2 = t then E[0] else 0 := by
  have h := (primeExponent_commutator i t l).1 ht hl
  change commVector i t l = _ at h
  rw [h]
  by_cases h₁ : i = t
  · simp [h₁]
  · by_cases h₂ : i + 2 = t <;> simp [h₁, h₂]

private theorem commVector_nonzero {p i t l u : ℕ}
    (hv : 0 < t → (¬ p ∣ u → l = 0) ∧ (p ∣ u → t = 1 ∧ l = 1))
    (hn : commVector i t l ≠ 0) :
    (t = 0 ∧ i = 0 ∧ l ≠ 0) ∨ (0 < t ∧ ¬ p ∣ u ∧ (i = t ∨ i + 2 = t)) := by
  by_cases ht : t = 0
  · left
    have h := (primeExponent_commutator i t l).2.2 ht
    change commVector i t l = _ at h
    rw [h] at hn
    have hi : i = 0 := by by_contra hi; simp [hi] at hn
    refine ⟨ht, hi, ?_⟩
    intro hl
    simp [hi, hl, signedPrimeBasis, zmod_two_add_self] at hn
  · have ht' := Nat.pos_of_ne_zero ht
    have hup : ¬ p ∣ u := by
      intro hpu
      obtain ⟨ht1, hl1⟩ := (hv ht').2 hpu
      exact hn ((primeExponent_commutator i t l).2.1 ht1 hl1)
    rw [commVector_regular i t l ht' ((hv ht').1 hup)] at hn
    have hdiff : i = t ∨ i + 2 = t := by by_contra hd; simp [hd] at hn
    exact Or.inr ⟨ht', hup, hdiff⟩

private theorem chi_root_regular {p j r A u : ℕ} [Fact p.Prime] {m : ℤ}
    (hmEq : m = (j : ℤ) * r - (A : ℤ) * (u : ℤ) ^ 2)
    (hj : p ∣ j) (hu : ¬ p ∣ u) (hA : chi p A = 1) : chi p (-m) = 1 := by
  have hjZ := (ZMod.natCast_eq_zero_iff j p).mpr hj
  have hEq : ((-m : ℤ) : ZMod p) = (((A : ℤ) * (u : ℤ) ^ 2 : ℤ) : ZMod p) := by
    rw [hmEq]
    push_cast
    simp [hjZ]
  rw [chi_cast_congr hEq]
  change jacobiSym ((A : ℤ) * (u : ℤ) ^ 2) p = 1
  rw [jacobiSym.mul_left, show jacobiSym A p = 1 from hA,
    show jacobiSym ((u : ℤ) ^ 2) p = 1 from chi_square p u hu, one_mul]

private theorem root_unit_contradiction (D : LocalData) {p j r A u b h : ℕ}
    (hp : p ∈ D.S) (hk : D.k p = 0) (hb : b ∈ D.F)
    (hjEq : j = b * h ^ 2) (hjp : ¬ p ∣ j) (hr : chi p r = D.sigma p) (hA : chi p A = 1)
    {m : ℤ} (hmEq : m = (j : ℤ) * r - (A : ℤ) * (u : ℤ) ^ 2)
    (hm : p ∣ m.natAbs) : False := by
  have : Fact p.Prime := ⟨(D.primes p hp).1⟩
  have hbp : ¬ p ∣ b := fun hpb ↦ hjp (hjEq ▸ dvd_mul_of_dvd_left hpb _)
  have hhp : ¬ p ∣ h := by
    intro hph
    apply hjp
    rw [hjEq, pow_two]
    exact hph.trans ((dvd_mul_right h h).trans (dvd_mul_left _ _))
  have hr0 : chi p r ≠ 0 := by
    rcases D.signs p hp with hs | hs <;> simp [hr, hs]
  have hmZ : (m : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr (Int.natCast_dvd.mpr hm)
  have hEq : ((((j : ℤ) * r) : ℤ) : ZMod p) = (((A : ℤ) * (u : ℤ) ^ 2 : ℤ) : ZMod p) := by
    rw [hmEq, Int.cast_sub] at hmZ
    exact sub_eq_zero.mp hmZ
  have hup : ¬ p ∣ u := by
    intro hpu
    have H := hEq
    push_cast at H
    rw [(ZMod.natCast_eq_zero_iff u p).mpr hpu, zero_pow (by decide : 2 ≠ 0), mul_zero] at H
    rcases mul_eq_zero.mp H with h | h
    · exact hjp ((ZMod.natCast_eq_zero_iff j p).mp h)
    · exact hr0 ((chi_zero_iff p r).mpr (by simpa only [Int.cast_natCast] using h))
  have hR : chi p ((A : ℤ) * (u : ℤ) ^ 2) = 1 := by
    change jacobiSym ((A : ℤ) * (u : ℤ) ^ 2) p = 1
    rw [jacobiSym.mul_left, show jacobiSym A p = 1 from hA,
      show jacobiSym ((u : ℤ) ^ 2) p = 1 from chi_square p u hup, one_mul]
  have hL : chi p ((j : ℤ) * r) = -1 := by
    rw [hjEq, Int.natCast_mul, Int.natCast_pow]
    change jacobiSym (((b : ℤ) * (h : ℤ) ^ 2) * r) p = -1
    rw [jacobiSym.mul_left, jacobiSym.mul_left,
      show jacobiSym b p = -D.sigma p from D.compatible p hp hk b hb hbp,
      show jacobiSym ((h : ℤ) ^ 2) p = 1 from chi_square p h hhp, mul_one,
      show jacobiSym r p = D.sigma p from hr]
    rcases D.signs p hp with hs | hs <;> norm_num [hs]
  have hc := chi_cast_congr hEq
  rw [hL, hR] at hc
  omega

private def stepCount (S F : Finset ℕ) (j : ℕ) : K := by
  classical
  exact ∑ b ∈ F, if StepTwo S j b then 1 else 0

private def divisorCount (S F : Finset ℕ) (j : ℕ) : K :=
  ∑ h ∈ (S.prod id).divisors, if h ^ 2 ∣ j ∧ j / h ^ 2 ∈ F then 1 else 0

private theorem stepCount_eq_divisorCount {S F : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hF : ∀ b ∈ F, PrimeSupported S b) {j : ℕ} (hj : PrimeSupported S j) :
    stepCount S F j = divisorCount S F j := by
  classical
  unfold stepCount divisorCount
  calc
    _ = ∑ b ∈ F, ∑ h ∈ (S.prod id).divisors, if j = b * h ^ 2 then (1 : K) else 0 := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      by_cases hd : StepTwo S j b
      · obtain ⟨h, hh, heq⟩ := (stepTwo_iff_exists hS hj (hF b hb)).mp hd
        rw [ite_eq_left hd, Finset.sum_eq_single_of_mem h hh]
        · simp [heq]
        · intro h' hh' hne
          apply ite_eq_right
          intro heq'
          rw [heq] at heq'
          have hl := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hF b hb).1) heq'
          exact hne (Nat.pow_left_injective (by decide : 2 ≠ 0) hl).symm
      · rw [ite_eq_right hd, Finset.sum_eq_zero]
        intro h hh
        exact ite_eq_right (fun heq ↦ hd ((stepTwo_iff_exists hS hj (hF b hb)).mpr ⟨h, hh, heq⟩))
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hpow : 0 < h ^ 2 := pow_pos (Nat.pos_of_mem_divisors hh) _
      by_cases hd : h ^ 2 ∣ j ∧ j / h ^ 2 ∈ F
      · rw [ite_eq_left hd, Finset.sum_eq_single_of_mem (j / h ^ 2) hd.2]
        · simp [Nat.div_mul_cancel hd.1]
        · intro b hb hne
          apply ite_eq_right
          intro heq
          exact hne (by rw [heq, Nat.mul_div_cancel _ hpow])
      · rw [ite_eq_right hd]
        refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun heq ↦ hd ⟨?_, ?_⟩
        · rw [heq]; exact dvd_mul_left _ _
        · rw [heq, Nat.mul_div_cancel _ hpow]; exact hb

private theorem shiftSet_iff_divisorCount {S F : Finset ℕ} {j : ℕ}
    (hj : PrimeSupported S j) (hM : S.prod id ∣ j) :
    j ∈ shiftSet F S ↔ divisorCount S F j = 1 := by
  simp only [shiftSet, Finset.mem_filter, Nat.pos_of_ne_zero hj.1, hM, hj.2, true_and]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have hn : divisorCount S F j ≠ 0 := h.symm ▸ one_ne_zero
  obtain ⟨u, hu, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hc : u ^ 2 ∣ j ∧ j / u ^ 2 ∈ F := by by_contra h'; simp [h'] at hU
  exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr
    ⟨j / u ^ 2, hc.2, Nat.div_mul_cancel hc.1⟩⟩

/-- Only primitive reduced roots at shifts in the shift set have a surviving
operator, namely the sum of the original multiplier operators. Used in `eq:primcoeff`. -/
@[blueprint "lem_primitive_group_coeff"]
theorem primitiveGroup_coeff (D : LocalData) (hD : D.Restricted) (A r j u : ℕ)
    (hj : 0 < j) (hjS : j.primeFactors ⊆ D.S)
    (hlocal : ∀ p ∈ D.S, chi p r = D.sigma p ∧ chi p A = 1 ∧ (p ^ 2 ∣ j → ¬ p ∣ u))
    (m : ℤ) (z : ℕ) (hm : m ≠ 0) (hz : 0 < z)
    (hmEq : m = (j : ℤ) * r - (A : ℤ) * (u : ℤ) ^ 2)
    (hzEq : z = primitiveSupportedPart D.S m) :
    let W := heckeTensorCoeff D.F D.S
    (∑ ac ∈ W.support, ∑ h ∈ (Finset.Icc 1 ac.2).filter (fun h ↦ ac.2 = j * h ^ 2),
      W ac • (etaHecke ac.1).comp (etaHecke (h ^ 2 * z))) =
      (if j ∈ shiftSet D.F D.S ∧ u.Coprime D.M then ∑ b ∈ D.F, etaHecke b else 0) ∧
    (D.M ∣ j → u.Coprime D.M → z = 1 ∧ ∀ p ∈ D.S, chi p (-m) = 1) := by
  classical
  dsimp only
  change rootSum (heckeTensorCoeff D.F D.S) j z = _ ∧ _
  let t := j.factorization
  let l := z.factorization
  have hPri : ∀ p ∈ D.S, p.Prime := fun p hp ↦ (D.primes p hp).1
  have hj' : PrimeSupported D.S j := ⟨hj.ne', hjS⟩
  have hF : ∀ b ∈ D.F, PrimeSupported D.S b := fun b hb ↦ ⟨(D.valid b hb).1.ne', hD.2.2 b hb⟩
  have hz' : PrimeSupported D.S z :=
    ⟨hz.ne', hzEq ▸ (primeSupported_pack hPri m.natAbs.factorization).2⟩
  have hlEq : ∀ p ∈ D.S, l p = m.natAbs.factorization p := by
    intro p hp
    change z.factorization p = _
    rw [show z = pack D.S m.natAbs.factorization from hzEq, factorization_pack hPri, ite_eq_left hp]
  have hv : ∀ p ∈ D.S, 0 < t p → (¬ p ∣ u → l p = 0) ∧ (p ∣ u → t p = 1 ∧ l p = 1) := by
    intro p hp ht
    have : Fact p.Prime := ⟨hPri p hp⟩
    have hr : chi p r ≠ 0 := by
      rcases D.signs p hp with hs | hs <;> simp [(hlocal p hp).1, hs]
    rw [hlEq p hp]
    exact valuation_cases hj.ne' hm hmEq hr (by rw [(hlocal p hp).2.1]; decide)
      (hlocal p hp).2.2 ht
  have htl : D.M ∣ j → u.Coprime D.M → ∀ p ∈ D.S, 0 < t p ∧ l p = 0 := by
    intro hM hu p hp
    have ht := (modulus_dvd_iff hPri hj.ne').mp hM p hp
    have hup := (coprime_modulus_iff hPri u).mp hu p hp
    exact ⟨ht, (hv p hp ht).1 hup⟩
  constructor
  · rw [← hz'.pack_eq, rootSum_eq_local D.primes hF hj']
    by_cases hgood : D.M ∣ j ∧ u.Coprime D.M
    · have htl' := htl hgood.1 hgood.2
      calc
        _ = ∑ b ∈ D.F, ∑ d ∈ D.F, (if StepTwo D.S j d then (1 : K) else 0) • etaHecke b := by
          refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          by_cases hd : StepTwo D.S j d
          · rw [ite_eq_left hd, one_smul, eval_prod_localPoly_basis D.primes]
            · rw [(hF b hb).pack_eq]
            · intro p hp
              rw [commVector_regular _ _ _ (htl' p hp).1 (htl' p hp).2, ite_eq_left (hd p hp)]
          · rw [ite_eq_right hd, zero_smul]
            apply eval_prod_localPoly_zero D.primes
            by_contra hn
            apply hd
            intro p hp
            by_contra hg
            exact hn ⟨p, hp, by
              rw [commVector_regular _ _ _ (htl' p hp).1 (htl' p hp).2, ite_eq_right hg]⟩
        _ = stepCount D.S D.F j • (∑ b ∈ D.F, etaHecke b) := by
          simp only [stepCount, Finset.sum_smul, Finset.smul_sum]
        _ = _ := by
          rw [stepCount_eq_divisorCount hPri hF hj']
          have hh := shiftSet_iff_divisorCount (F := D.F) hj' hgood.1
          have hcases : ∀ v : K, v = 0 ∨ v = 1 := by decide
          rcases hcases (divisorCount D.S D.F j) with h₀ | h₁
          · have hnot : j ∉ shiftSet D.F D.S := fun hjF ↦ zero_ne_one (h₀.symm.trans (hh.mp hjF))
            simp [h₀, hnot]
          · simp [h₁, hh.mpr h₁, hgood.2]
    · have hjnot : ¬ (j ∈ shiftSet D.F D.S ∧ u.Coprime D.M) := by
        rintro ⟨h, hu⟩
        apply hgood
        simp only [shiftSet, Finset.mem_filter] at h
        exact ⟨h.2.2.2.1, hu⟩
      rw [ite_eq_right hjnot]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun d hd ↦ ?_
      apply eval_prod_localPoly_zero D.primes
      by_contra hn
      have hc : ∀ p ∈ D.S, (t p = 0 ∧ d.factorization p = 0 ∧ l p ≠ 0) ∨
          (0 < t p ∧ ¬ p ∣ u ∧ (d.factorization p = t p ∨ d.factorization p + 2 = t p)) := by
        intro p hp
        exact commVector_nonzero (hv p hp) (fun h ↦ hn ⟨p, hp, h⟩)
      have hdif : StepTwo D.S j d := by
        intro p hp
        rcases hc p hp with ⟨ht, hd, _⟩ | ⟨_, _, h⟩
        · exact Or.inl (hd.trans ht.symm)
        · exact h
      obtain ⟨h, _, heq⟩ := (stepTwo_iff_exists hPri hj' (hF d hd)).mp hdif
      have hsurv : ∀ p ∈ D.S, 0 < t p ∧ ¬ p ∣ u := by
        intro p hp
        rcases hc p hp with ⟨ht, _, hl⟩ | ⟨ht, hu, _⟩
        · exfalso
          have hjp : ¬ p ∣ j := by
            intro h
            have h' := ((hPri p hp).pow_dvd_iff_le_factorization (k := 1) hj.ne').mp
              (by simpa using h)
            exact (Nat.ne_of_gt h') ht
          have hp_m : p ∣ m.natAbs := by
            have hl' : 1 ≤ m.natAbs.factorization p := by
              rw [← hlEq p hp]; exact Nat.pos_of_ne_zero hl
            simpa using ((hPri p hp).pow_dvd_iff_le_factorization (k := 1)
              (Int.natAbs_ne_zero.mpr hm)).mpr hl'
          exact root_unit_contradiction D hp (hD.2.1 p hp) hd heq hjp (hlocal p hp).1
            (hlocal p hp).2.1 hmEq hp_m
        · exact ⟨ht, hu⟩
      exact hgood ⟨(modulus_dvd_iff hPri hj.ne').mpr (fun p hp ↦ (hsurv p hp).1),
        (coprime_modulus_iff hPri u).mpr (fun p hp ↦ (hsurv p hp).2)⟩
  · intro hM hu
    refine ⟨?_, ?_⟩
    · rw [← hz'.pack_eq, pack]
      exact Finset.prod_eq_one fun p hp ↦ by rw [(htl hM hu p hp).2, pow_zero]
    · intro p hp
      have : Fact p.Prime := ⟨hPri p hp⟩
      have hjp : p ∣ j := by
        simpa only [pow_one] using
          ((hPri p hp).pow_dvd_iff_le_factorization (k := 1) hj.ne').mpr (htl hM hu p hp).1
      exact chi_root_regular hmEq hjp ((coprime_modulus_iff hPri u).mp hu p hp) (hlocal p hp).2.1

end

end PartitionParityEtaPowers.Shifts
