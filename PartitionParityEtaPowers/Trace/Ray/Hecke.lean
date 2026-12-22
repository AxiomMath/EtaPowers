/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Ray.Coordinate
public import PartitionParityEtaPowers.Trace.Ray.Ideals
public import PartitionParityEtaPowers.Trace.Ray.QuadraticField
public import PartitionParityEtaPowers.Trace.Ray.Step
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Span
import PartitionParityEtaPowers.Trace.Kernel.ExceptionalTheta
import PartitionParityEtaPowers.Trace.Ray.NormRepresentations
import PartitionParityEtaPowers.Trace.Ray.Orbit
import PartitionParityEtaPowers.Trace.Ray.Representations

/-!
# Exceptional Hecke coefficients from the ideal orbit

The coefficients on the exceptional family are the cyclic recursion evaluated at the
coordinate of either prime ideal over the rational prime.
-/

@[expose] public section

open scoped BigOperators NumberField

namespace PartitionParityEtaPowers.Trace

private theorem natCast_mem_of_rayIsPrimeAbove {p : ℕ} {P : Ideal (𝓞 RayField)}
    (hP : rayIsPrimeAbove p P) : (p : 𝓞 RayField) ∈ P := by
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))

private theorem absNorm_ray_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11)
    {P : Ideal (𝓞 RayField)} (hP : rayIsPrimeAbove ℓ P) : P.absNorm = ℓ := by
  obtain ⟨A, hA, hAc, _, hN, hNc, hmul⟩ :=
    (rayPrimeFactorization.2.2.1 ℓ hℓ (by omega)).1 (rayPrimeFactorization.2.2.2.1 ℓ hℓ hmod)
  have hle : A * rayConj A ≤ P := by
    rw [hmul, Ideal.span_singleton_le_iff_mem]
    exact natCast_mem_of_rayIsPrimeAbove hP
  rcases hP.1.mul_le.mp hle with ha | hc
  · let : A.IsPrime := hA.1
    have hne : A ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (hN.trans_ne hℓ.ne_zero)
    have hmax : A.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne inferInstance
    rwa [← hmax.eq_of_le hP.1.ne_top ha]
  · let : (rayConj A).IsPrime := hAc.1
    have hne : rayConj A ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (hNc.trans_ne hℓ.ne_zero)
    have hmax : (rayConj A).IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne inferInstance
    rwa [← hmax.eq_of_le hP.1.ne_top hc]

private theorem rayPrimeToSix_of_primeAbove {p : ℕ} {P : Ideal (𝓞 RayField)}
    (hP : rayIsPrimeAbove p P) (hp : p.Coprime 6) : rayPrimeToSix P := by
  have hc : IsCoprime (p : 𝓞 RayField) 6 := by
    simpa using hp.isCoprime.map (Int.castRingHom (𝓞 RayField))
  rw [rayPrimeToSix, Ideal.isCoprime_iff_sup_eq]
  apply top_unique
  rw [← (Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc]
  exact sup_le_sup_right (Ideal.span_singleton_le_iff_mem _ |>.mpr
    (natCast_mem_of_rayIsPrimeAbove hP)) _

private theorem norm_residue_pow_seven {ℓ : ℕ} (hmod : ℓ % 24 = 11) (i : ℕ) :
    (7 ^ i * ℓ) % 24 = 11 ∨ (7 ^ i * ℓ) % 24 = 5 := by
  induction i with
  | zero => simp [hmod]
  | succ i ih =>
    rw [pow_succ', mul_assoc, Nat.mul_mod 7 (7 ^ i * ℓ)]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Multiplying an oriented prime over `ℓ ≡ 11` modulo `24` by powers of either prime at seven
stays in the coordinate domain. Used in `eq:ideal`. -/
private theorem rayCoordinateDomain_mul_pows {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11)
    {P : Ideal (𝓞 RayField)} (hP : rayIsPrimeAbove ℓ P) (a b : ℕ) :
    RayCoordinateDomain (P * rayQ 1 ^ a * rayQ (-1) ^ b) := by
  obtain ⟨hQ₁, hQ₂, _, _, hN₁, hN₂, _⟩ := rayPrimeFactorization.2.2.2.2
  have hNorm : (P * rayQ 1 ^ a * rayQ (-1) ^ b).absNorm = 7 ^ (a + b) * ℓ := by
    rw [map_mul, map_mul, map_pow, map_pow, absNorm_ray_prime hℓ hmod hP, hN₁, hN₂, pow_add]
    ac_rfl
  have hne : P * rayQ 1 ^ a * rayQ (-1) ^ b ≠ ⊥ := by
    apply Ideal.absNorm_eq_zero_iff.not.mp
    rw [hNorm]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hℓ.ne_zero
  have hcP := rayPrimeToSix_of_primeAbove hP
    (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega)
  have hc : rayPrimeToSix (P * rayQ 1 ^ a * rayQ (-1) ^ b) :=
    (hcP.mul_left ((rayPrimeToSix_of_primeAbove hQ₁ (by decide)).pow_left)).mul_left
      ((rayPrimeToSix_of_primeAbove hQ₂ (by decide)).pow_left)
  refine ⟨hne, hc, fun hp ↦ ?_⟩
  have h := (rayClassAndNorms.2.2 _ hne hc).1 hp
  rw [hNorm] at h
  rcases h with h | h <;> rcases norm_residue_pow_seven hmod (a + b) with he | he <;> omega

private def rayStepPerm (k : ℕ) (hk : 3 ≤ k) : Equiv.Perm (ZMod (2 * etaL k)) where
  toFun := rayStep k
  invFun := rayStepInv k
  left_inv := (rayCoordinateOrbit k hk).2.1
  right_inv := (rayCoordinateOrbit k hk).2.2.1

private theorem rayZ_mul_pows {k : ℕ} (hk : 3 ≤ k) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hmod : ℓ % 24 = 11) {P : Ideal (𝓞 RayField)} (hP : rayIsPrimeAbove ℓ P) (a b : ℕ) :
    rayZ k (P * rayQ 1 ^ a * rayQ (-1) ^ b) =
      (rayStepPerm k hk ^ ((a : ℤ) - (b : ℤ))) (rayZ k P) := by
  let U := rayStepPerm k hk
  have hA (a : ℕ) : rayZ k (P * rayQ 1 ^ a) = (U ^ (a : ℤ)) (rayZ k P) := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hd : RayCoordinateDomain (P * rayQ 1 ^ a) := by
        simpa only [pow_zero, mul_one] using rayCoordinateDomain_mul_pows hℓ hmod hP a 0
      rw [pow_succ, ← mul_assoc, ((rayCoordinateOrbit k hk).1 _ hd).2.2.1, ih,
        Nat.cast_succ, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rfl
  induction b with
  | zero => simpa only [pow_zero, mul_one, Nat.cast_zero, sub_zero] using hA a
  | succ b ih =>
    have hExp : (a : ℤ) - (↑(b + 1) : ℤ) = -1 + ((a : ℤ) - (b : ℤ)) := by omega
    rw [pow_succ, ← mul_assoc,
      ((rayCoordinateOrbit k hk).1 _ (rayCoordinateDomain_mul_pows hℓ hmod hP a b)).2.2.2.1,
      ih, hExp, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rfl

open scoped Classical in
private noncomputable def thetaPairs (L m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 m).product (Finset.Icc 1 m)).filter fun uv ↦
    uv.1.Coprime 6 ∧ Odd uv.2 ∧ 2 * L ^ 2 * uv.1 ^ 2 + 3 * uv.2 ^ 2 = m

private theorem theta_exp (k : ℕ) (hk : 3 ≤ k) : 2 ^ (2 * k - 1) = 2 * etaL k ^ 2 := by
  rw [etaL, ← pow_mul, ← pow_succ']
  congr 1
  omega

private theorem thetaCoeff_card (hJacobi : Inputs.EtaJacobiCube) (k : ℕ) (hk : 3 ≤ k) (m : ℕ) :
    PowerSeries.coeff m (etaSeries ^ (2 * etaL k ^ 2 + 3)) =
      ((thetaPairs (etaL k) m).card : ZMod 2) := by
  have h := etaCoeff_twoPow_add_three hJacobi (2 * k - 1) m
  rw [theta_exp k hk] at h
  exact h

private theorem odd_multiple_abs_iff {L n : ℤ} (hL : 0 ≤ L) :
    (∃ u : ℤ, Odd u ∧ |n| = L * u) ↔ ∃ u : ℤ, Odd u ∧ n = L * u := by
  constructor
  · rintro ⟨u, hu, he⟩
    rcases le_or_gt 0 n with h | h
    · exact ⟨u, hu, (abs_of_nonneg h).symm.trans he⟩
    · exact ⟨-u, hu.neg, by rw [mul_neg, ← he, abs_of_neg h, neg_neg]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨|u|, odd_abs.mpr hu, by rw [abs_mul, abs_of_nonneg hL]⟩

/-- Scaling the first coordinate by `L` identifies the theta pairs with the positive norm
representations whose first coordinate is an odd multiple of `L`. Used in `eq:ideal`. -/
private theorem theta_pair_iff {L m : ℕ} (hL : 0 < L) (hm₂ : Odd m) (hm₃ : ¬ 3 ∣ m)
    {n v : ℤ} (hn : 0 < n) (hv : 0 < v) (he : 2 * n ^ 2 + 3 * v ^ 2 = (m : ℤ)) :
    (∃ u : ℤ, Odd u ∧ n = (L : ℤ) * u) ↔
      ∃ uv ∈ thetaPairs L m, (n, v) = ((↑(L * uv.1) : ℤ), (uv.2 : ℤ)) := by
  constructor
  · rintro ⟨u, hu, hnu⟩
    have hu₀ : 0 < u := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ L by positivity) h
      omega
    let a := u.toNat
    let b := v.toNat
    have ha : (a : ℤ) = u := Int.toNat_of_nonneg hu₀.le
    have hb : (b : ℤ) = v := Int.toNat_of_nonneg hv.le
    have hna : (↑(L * a) : ℤ) = n := by simpa only [Nat.cast_mul, ha] using hnu.symm
    have hnorm : 2 * (L * a) ^ 2 + 3 * b ^ 2 = m := by
      exact_mod_cast (show 2 * (↑(L * a) : ℤ) ^ 2 + 3 * (b : ℤ) ^ 2 = (m : ℤ) by
        rw [hna, hb, he])
    rw [mul_pow, ← mul_assoc] at hnorm
    have ha₀ : 0 < a := by exact_mod_cast ha.symm ▸ hu₀
    have hb₀ : 0 < b := by exact_mod_cast hb.symm ▸ hv
    have ha₁ : a ≤ 2 * L ^ 2 * a ^ 2 := by
      rw [pow_two a]
      exact (Nat.le_mul_of_pos_right a ha₀).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hb₁ : b ≤ 3 * b ^ 2 := by
      rw [pow_two b]
      exact (Nat.le_mul_of_pos_right b hb₀).trans (Nat.le_mul_of_pos_left _ (by decide))
    have ha₂ : a.Coprime 2 := Nat.coprime_two_right.mpr (Int.odd_natCast a |>.mp (ha ▸ hu))
    have ha₃ : a.Coprime 3 := by
      rw [Nat.coprime_comm, (by decide : Nat.Prime 3).coprime_iff_not_dvd]
      intro h
      exact hm₃ (hnorm ▸ dvd_add (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
        (dvd_mul_right _ _))
    have hbodd : Odd b := by
      rw [← Nat.not_even_iff_odd]
      intro h
      have hm_even : Even m := hnorm ▸ (even_two.mul_right _ |>.mul_right _).add
        ((h.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).mul_left 3)
      exact (Nat.not_even_iff_odd.mpr hm₂) hm_even
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
      ha₂.mul_right ha₃, hbodd, hnorm⟩, Prod.ext hna.symm hb.symm⟩
    · exact Finset.mem_Icc.mpr ⟨ha₀, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨hb₀, by omega⟩
  · rintro ⟨uv, huv, h⟩
    have hc : uv.1.Coprime 6 := (Finset.mem_filter.mp huv).2.1
    have h₂ : uv.1.Coprime 2 := hc.coprime_dvd_right (by decide)
    exact ⟨(uv.1 : ℤ), (Int.odd_natCast _).mpr (Nat.coprime_two_right.mp h₂),
      (congrArg Prod.fst h).trans (Nat.cast_mul _ _)⟩

private def rayWalk {α : Type*} (U : Equiv.Perm α) (f : α → ZMod 2) (z : α) : ZMod 2 :=
  f (U z) + f (U.symm z)

private def raySum {α : Type*} (U : Equiv.Perm α) (i : ℕ) (f : α → ZMod 2) (z : α) : ZMod 2 :=
  ∑ b ∈ Finset.range (i + 1), f ((U ^ (2 * (b : ℤ) - (i : ℤ))) z)

private def rayIndicator (k : ℕ) (z : ZMod (2 * etaL k)) : ZMod 2 :=
  if z = (etaL k : ZMod (2 * etaL k)) then 1 else 0

/-- The base theta coefficient counts the oriented ideals whose coordinate is `L` modulo `2L`.
Used in `eq:ideal`. -/
private theorem coeff_base_raySum (hJacobi : Inputs.EtaJacobiCube) {k : ℕ} (hk : 3 ≤ k)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11) {P : Ideal (𝓞 RayField)}
    (hP : rayIsPrimeAbove ℓ P) (i : ℕ) :
    PowerSeries.coeff (7 ^ i * ℓ) (etaSeries ^ (2 * etaL k ^ 2 + 3)) =
      raySum (rayStepPerm k hk) i (rayIndicator k) (rayZ k P) := by
  classical
  let L := etaL k
  let m := 7 ^ i * ℓ
  let U := rayStepPerm k hk
  have hL : 0 < L := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hm₂ : Odd m := (show Odd (7 : ℕ) by decide).pow.mul (Nat.odd_iff.mpr (by omega))
  have hm₃ : ¬ 3 ∣ m := by
    intro h
    have h₃ : Nat.Prime 3 := by decide
    rcases h₃.dvd_mul.mp h with h | h
    · exact (by decide : ¬ (3 : ℕ) ∣ 7) (h₃.dvd_of_dvd_pow h)
    · rcases hℓ.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  obtain ⟨e, he⟩ := rayNormRepresentations ℓ hℓ hmod P hP i
  let test (b : ℕ) : Prop := (U ^ (2 * (b : ℤ) - (i : ℤ))) (rayZ k P) = (L : ZMod (2 * L))
  have htest (b : Fin (i + 1)) : test b.val ↔ ∃ u : ℤ, Odd u ∧ (e b).val.1 = (L : ℤ) * u := by
    obtain ⟨n, v, hnv, heval⟩ := he b
    let I := P * rayQ 1 ^ b.val * rayQ (-1) ^ (i - b.val)
    have hI : RayCoordinateDomain I := rayCoordinateDomain_mul_pows hℓ hmod hP _ _
    have hcoord := (((rayCoordinateOrbit k hk).1 I hI).2.2.2.2 n v hnv).2.2
    have hExp : ((b.val : ℤ) - (↑(i - b.val) : ℤ)) = 2 * (b.val : ℤ) - (i : ℤ) := by
      have := b.isLt
      omega
    have hZI : rayZ k I = (U ^ (2 * (b.val : ℤ) - (i : ℤ))) (rayZ k P) := by
      rw [show I = _ from rfl, rayZ_mul_pows hk hℓ hmod hP, hExp]
    unfold test
    rw [heval, ← hZI]
    exact hcoord.trans (odd_multiple_abs_iff (show (0 : ℤ) ≤ L by positivity)).symm
  let A := thetaPairs L m
  let B := (Finset.univ : Finset (Fin (i + 1))).filter fun b ↦ test b.val
  let image (uv : ℕ × ℕ) (huv : uv ∈ A) :
      {nv : ℤ × ℤ // 0 < nv.1 ∧ 0 < nv.2 ∧ 2 * nv.1 ^ 2 + 3 * nv.2 ^ 2 = (7 : ℤ) ^ i * ℓ} := by
    obtain ⟨huv', _, _, hn⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv'
    have hu₀ : 0 < uv.1 := (Finset.mem_Icc.mp hu).1
    have hv₀ : 0 < uv.2 := (Finset.mem_Icc.mp hv).1
    refine ⟨((↑(L * uv.1) : ℤ), uv.2), ?_, ?_, ?_⟩
    · change 0 < (↑(L * uv.1) : ℤ)
      exact_mod_cast Nat.mul_pos hL hu₀
    · change 0 < (uv.2 : ℤ)
      exact_mod_cast hv₀
    · change (2 : ℤ) * (↑(L * uv.1) : ℤ) ^ 2 + 3 * (uv.2 : ℤ) ^ 2 = (7 : ℤ) ^ i * ℓ
      have hnorm : 2 * (L * uv.1) ^ 2 + 3 * uv.2 ^ 2 = 7 ^ i * ℓ := by
        simpa only [mul_pow, ← mul_assoc] using hn
      exact_mod_cast hnorm
  have hcard : A.card = B.card := by
    refine Finset.card_bij (fun uv huv ↦ e.symm (image uv huv)) ?_ ?_ ?_
    · intro uv huv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htest _).2 ?_⟩
      rw [e.apply_symm_apply]
      have hc := (Finset.mem_filter.mp huv).2.1
      exact ⟨(uv.1 : ℤ), (Int.odd_natCast _).mpr
        (Nat.coprime_two_right.mp (hc.coprime_dvd_right (by decide))), Nat.cast_mul _ _⟩
    · intro u hu v hv huv
      have hEq := e.symm.injective huv
      have h₁ : (↑(L * u.1) : ℤ) = (↑(L * v.1) : ℤ) := congrArg (fun x ↦ x.val.1) hEq
      have h₂ : (u.2 : ℤ) = (v.2 : ℤ) := congrArg (fun x ↦ x.val.2) hEq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hL (by exact_mod_cast h₁)) (by exact_mod_cast h₂)
    · intro b hb
      let nv := e b
      have hnorm : 2 * nv.val.1 ^ 2 + 3 * nv.val.2 ^ 2 = (m : ℤ) := by
        exact_mod_cast nv.property.2.2
      obtain ⟨uv, huv, huv'⟩ := (theta_pair_iff hL hm₂ hm₃ nv.property.1 nv.property.2.1 hnorm).1
        ((htest b).1 (Finset.mem_filter.mp hb).2)
      refine ⟨uv, huv, e.injective ?_⟩
      rw [e.apply_symm_apply]
      exact Subtype.ext huv'.symm
  rw [thetaCoeff_card hJacobi k hk]
  change (A.card : ZMod 2) = _
  rw [hcard]
  unfold B raySum
  rw [← Finset.sum_boole, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem coeff_hecke_seven {ℓ : ℕ} (h7 : ¬ 7 ∣ ℓ) (i : ℕ) (f : EtaForm) :
    PowerSeries.coeff (7 ^ i * ℓ) (etaHecke 7 f) =
      PowerSeries.coeff (7 ^ (i + 1) * ℓ) f +
        if i = 0 then 0 else PowerSeries.coeff (7 ^ (i - 1) * ℓ) f := by
  simp only [etaHecke, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
  cases i with
  | zero =>
    have hcop := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7
    simp [show Nat.gcd 7 ℓ = 1 from hcop]
  | succ i =>
    have hgcd : Nat.gcd 7 (7 ^ (i + 1) * ℓ) = 7 :=
      Nat.gcd_eq_left_iff_dvd.mpr (by rw [pow_succ', mul_assoc]; exact dvd_mul_right _ _)
    have hn : 7 * (7 ^ (i + 1) * ℓ) / 7 ^ 2 = 7 ^ i * ℓ := by
      rw [show 7 * (7 ^ (i + 1) * ℓ) = 7 ^ 2 * (7 ^ i * ℓ) by rw [pow_succ']; ring]
      exact Nat.mul_div_cancel_left _ (by decide)
    rw [hgcd, Nat.Prime.divisors (by decide : Nat.Prime 7),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 7)]
    simp only [one_pow, Nat.div_one, hn, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    rw [pow_succ' 7 (i + 1), mul_assoc]

/-- The sum of the two shifts equals the sum at the next index plus the sum at the previous
index, taken as empty at index zero. Used in the passage from `eq:ideal` to `eq:cycliclaw`. -/
private theorem raySum_walk {α : Type*} (U : Equiv.Perm α) (i : ℕ)
    (f : α → ZMod 2) (z : α) :
    raySum U i (rayWalk U f) z = raySum U (i + 1) f z +
      if i = 0 then 0 else raySum U (i - 1) f z := by
  let F (b : ℕ) := f ((U ^ (2 * (b : ℤ) - (↑(i + 1) : ℤ))) z)
  have hplus (b : ℕ) : f (U ((U ^ (2 * (b : ℤ) - (i : ℤ))) z)) = F (b + 1) := by
    unfold F
    rw [show 2 * (↑(b + 1) : ℤ) - (↑(i + 1) : ℤ) = 1 + (2 * (b : ℤ) - (i : ℤ)) by omega,
      zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hminus (b : ℕ) : f (U.symm ((U ^ (2 * (b : ℤ) - (i : ℤ))) z)) = F b := by
    unfold F
    rw [show 2 * (b : ℤ) - (↑(i + 1) : ℤ) = -1 + (2 * (b : ℤ) - (i : ℤ)) by omega,
      zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rfl
  have hprevious : (if i = 0 then 0 else raySum U (i - 1) f z) =
      ∑ b ∈ Finset.range i, F (b + 1) := by
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, raySum]
      apply Finset.sum_congr rfl
      intro b _
      unfold F
      rw [show 2 * (↑(b + 1) : ℤ) - (↑(i.succ + 1) : ℤ) = 2 * (b : ℤ) - (i : ℤ) by omega]
  rw [hprevious]
  unfold raySum rayWalk
  simp only [Finset.sum_add_distrib, hplus, hminus]
  change (∑ b ∈ Finset.range (i + 1), F (b + 1)) + (∑ b ∈ Finset.range (i + 1), F b) =
    (∑ b ∈ Finset.range ((i + 1) + 1), F b) + ∑ b ∈ Finset.range i, F (b + 1)
  rw [Finset.sum_range_succ' F (i + 1), Finset.sum_range_succ' F i]
  ac_rfl

private theorem coeff_hecke_pow_raySum (hJacobi : Inputs.EtaJacobiCube) {k : ℕ} (hk : 3 ≤ k)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11) {P : Ideal (𝓞 RayField)}
    (hP : rayIsPrimeAbove ℓ P) (t i : ℕ) :
    PowerSeries.coeff (7 ^ i * ℓ) (((etaHecke 7) ^ t) (etaSeries ^ (2 * etaL k ^ 2 + 3))) =
      raySum (rayStepPerm k hk) i ((rayWalk (rayStepPerm k hk))^[t] (rayIndicator k))
        (rayZ k P) := by
  have h7 : ¬ 7 ∣ ℓ := by
    intro h
    rcases hℓ.eq_one_or_self_of_dvd 7 h with h | h <;> omega
  induction t generalizing i with
  | zero => simpa using coeff_base_raySum hJacobi hk hℓ hmod hP i
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, coeff_hecke_seven h7, Function.iterate_succ_apply',
      raySum_walk]
    simp only [ih]

private theorem rayOrbit_add_one {k : ℕ} (hk : 3 ≤ k) (h : ZMod (etaL k)) :
    rayStepPerm k hk (rayStepPerm k hk (rayOrbit k h)) = rayOrbit k (h + 1) := by
  let L := etaL k
  let U := rayStepPerm k hk
  let : NeZero L := ⟨pow_ne_zero _ (by decide)⟩
  have hperiod : U ^ (2 * L) = 1 := by
    ext z
    change (U ^ (2 * L)) z = z
    rw [Equiv.Perm.coe_pow]
    exact ((rayCoordinateOrbit k hk).2.2.2.1 z).2.2.1
  have horbit (x : ZMod L) : (U ^ (2 * x.val)) 0 = rayOrbit k x := by
    rw [Equiv.Perm.coe_pow]
    rfl
  have hval : (h + 1).val = (h.val + 1) % L := by
    rw [← ZMod.val_natCast L (h.val + 1), Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  calc
    U (U (rayOrbit k h)) = (U ^ (2 * (h.val + 1))) 0 := by
      rw [← horbit h, show 2 * (h.val + 1) = 1 + (1 + 2 * h.val) by omega,
        pow_add, pow_add, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    _ = (U ^ (2 * (h + 1).val)) 0 := by
      rw [hval]
      nth_rw 1 [← Nat.mod_add_div (h.val + 1) L]
      rw [Nat.mul_add, pow_add, ← Nat.mul_assoc, pow_mul U (2 * L), hperiod, one_pow, mul_one]
    _ = rayOrbit k (h + 1) := horbit _

private theorem rayWalk_twice {α : Type*} (U : Equiv.Perm α) (f : α → ZMod 2) (z : α) :
    rayWalk U (rayWalk U f) z = f (U (U z)) + f (U.symm (U.symm z)) := by
  simp only [rayWalk, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  calc
    _ = f (U (U z)) + (f z + f z) + f (U.symm (U.symm z)) := by ac_rfl
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

private theorem rayWalk_iterate_orbit {k : ℕ} (hk : 3 ≤ k) (j : ℕ) (h : ZMod (etaL k)) :
    ((rayWalk (rayStepPerm k hk))^[2 * j] (rayIndicator k)) (rayOrbit k h) =
      etaCyclicValue k j h := by
  let U := rayStepPerm k hk
  have hprev (h : ZMod (etaL k)) : U.symm (U.symm (rayOrbit k h)) = rayOrbit k (h - 1) := by
    have hnext := rayOrbit_add_one hk (h - 1)
    rw [sub_add_cancel] at hnext
    change U (U (rayOrbit k (h - 1))) = rayOrbit k h at hnext
    rw [← hnext, U.symm_apply_apply, U.symm_apply_apply]
  induction j generalizing h with
  | zero =>
    have hmid := (rayCoordinateOrbit k hk).2.2.2.2.2.2
    have hinj := (rayCoordinateOrbit k hk).2.2.2.2.1.injOn
    simp only [mul_zero, Function.iterate_zero_apply, rayIndicator, etaCyclicValue, ← hmid]
    simp only [show rayOrbit k h = rayOrbit k (↑(etaL k / 2)) ↔
        h = (↑(etaL k / 2) : ZMod (etaL k))
      from ⟨hinj (Set.mem_univ _) (Set.mem_univ _), congrArg (rayOrbit k)⟩]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 + 2 * j by omega, Function.iterate_add_apply]
    change rayWalk U (rayWalk U _) (rayOrbit k h) = _
    rw [rayWalk_twice, rayOrbit_add_one hk h, hprev, etaCyclicValue, ih, ih]

/-- The prime coefficient of each exceptional form is the corresponding cyclic function
(`eq:cycliclaw` in `thm:law`). -/
@[blueprint "lem_ray_hecke_cyclic"]
theorem rayHeckeCyclic (hJacobi : Inputs.EtaJacobiCube) (k : ℕ) (hk : 3 ≤ k)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hmod : ℓ % 24 = 11)
    (P : Ideal (𝓞 RayField)) (hP : rayIsPrimeAbove ℓ P)
    (h : ZMod (etaL k)) (hh : rayOrbit k h = rayZ k P) (j : Fin (etaL k / 2)) :
    PowerSeries.coeff ℓ (etaExceptionalForm k j) = etaCyclicValue k j.val h := by
  unfold etaExceptionalForm
  rw [← show 7 ^ (0 : ℕ) * ℓ = ℓ by simp, coeff_hecke_pow_raySum hJacobi hk hℓ hmod hP]
  rw [← hh]
  simpa [raySum] using rayWalk_iterate_orbit hk j.val h

end PartitionParityEtaPowers.Trace
