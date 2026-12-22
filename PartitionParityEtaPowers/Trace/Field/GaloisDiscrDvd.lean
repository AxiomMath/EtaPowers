/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import PartitionParityEtaPowers.Trace.Field.DifferentExponent
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-! # Integral discriminant bound for Galois fields -/

public section

open scoped BigOperators NumberField

namespace PartitionParityEtaPowers.Trace

open IsDedekindDomain

private lemma index_dvd_degree {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (P : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 ℚ)) [P.asIdeal.LiesOver v.asIdeal] :
    v.asIdeal.ramificationIdx' P.asIdeal ∣ Module.finrank ℚ E := by
  rw [v.asIdeal.ramificationIdx'_eq_ramificationIdx P.asIdeal v.ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal (E ≃ₐ[ℚ] E),
    ← IsGalois.card_aut_eq_finrank ℚ E,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) (E ≃ₐ[ℚ] E)]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private lemma rationalPrimeBelow_mem_under {E : Type*} [Field E] [NumberField E]
    (P : HeightOneSpectrum (𝓞 E)) :
    (TauCeti.rationalPrimeBelow P : 𝓞 ℚ) ∈ (P.under (𝓞 ℚ)).asIdeal := by
  have hp : (TauCeti.rationalPrimeBelow P : ℤ) ∈ P.asIdeal.under ℤ := by
    rw [TauCeti.under_eq_span_rationalPrimeBelow]
    exact Ideal.subset_span (Set.mem_singleton _)
  change algebraMap (𝓞 ℚ) (𝓞 E) _ ∈ P.asIdeal
  change algebraMap ℤ (𝓞 E) _ ∈ P.asIdeal at hp
  simpa using hp

/-- Divisibility form of the discriminant estimate in `prop:transfer` and
`cor:exceptionalrange`. Galoisness permits the degree itself in place of its factorial. -/
@[blueprint "lem_field_galois_discr_dvd"]
theorem galois_discr_dvd {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hunram : ∀ p : ℕ, p.Prime → p ∉ S →
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)})) :
    let n := Module.finrank ℚ E
    (NumberField.discr E).natAbs ∣ (n * ∏ p ∈ S, p) ^ n := by
  classical
  let n := Module.finrank ℚ E
  let r := ∏ p ∈ S, p
  let J (m : ℕ) : Ideal (𝓞 E) := Ideal.span {(m : 𝓞 E)}
  have hn : n ≠ 0 := (Module.finrank_pos (R := ℚ) (M := E)).ne'
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).ne_zero
  have hJ {m : ℕ} (hm : m ≠ 0) : J m ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hm)
  have hdiv {u v : ℕ} (h : u ∣ v) : J u ∣ J v :=
    Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (Nat.cast_dvd_cast h)
  have hdiff : differentIdeal (𝓞 ℚ) (𝓞 E) ∣ J n * J r := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot]
    intro P hP
    let w : HeightOneSpectrum (𝓞 E) := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
    let v := w.under (𝓞 ℚ)
    let q := TauCeti.rationalPrimeBelow w
    let e := v.asIdeal.ramificationIdx' P
    let : P.IsPrime := w.isPrime
    let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have hp : q.Prime := TauCeti.prime_rationalPrimeBelow w
    have hfin := FiniteMultiplicity.of_prime_left hP
      (mul_ne_zero (hJ hn) (hJ hr) : J n * J r ≠ 0)
    rw [(FiniteMultiplicity.of_prime_left hP differentIdeal_ne_bot).emultiplicity_eq_multiplicity,
      hfin.emultiplicity_eq_multiplicity, Nat.cast_le, multiplicity_mul hP hfin]
    by_cases hq : q ∈ S
    · have hen : e ∣ n := index_dvd_degree w v
      have he : e ≠ 0 := ne_zero_of_dvd_ne_zero hn hen
      have hw := different_exponent_le v w
      change multiplicity P _ ≤ e - 1 + e * multiplicity v.asIdeal _ at hw
      rw [← multiplicity_natCast_liesOver v w he] at hw
      have hns : multiplicity P (J e) ≤ multiplicity P (J n) :=
        hfin.mul_left.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd P (J e)).trans (hdiv hen))
      have hrs : e ≤ multiplicity P (J r) := by
        apply hfin.mul_right.le_multiplicity_of_pow_dvd
        apply Ideal.dvd_iff_le.mpr
        refine (Ideal.le_of_dvd (hdiv (Finset.dvd_prod_of_mem _ hq))).trans ?_
        refine le_trans (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr ?_)
          (Ideal.le_pow_ramificationIdx' (p := v.asIdeal) (P := P))
        change (q : 𝓞 E) ∈ v.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 E))
        rw [← map_natCast (algebraMap (𝓞 ℚ) (𝓞 E)) q]
        exact Ideal.mem_map_of_mem _ (rationalPrimeBelow_mem_under w)
      change multiplicity P _ ≤ e - 1 + multiplicity P (J e) at hw
      omega
    · let : P.LiesOver (Ideal.span {(q : ℤ)}) := ⟨(TauCeti.under_eq_span_rationalPrimeBelow w).symm⟩
      have : Algebra.IsUnramifiedAt ℤ P := hunram q hp hq P inferInstance inferInstance
      have h := Algebra.IsUnramifiedAt.of_restrictScalars (A := 𝓞 ℚ) ℤ P
      rw [multiplicity_eq_zero_of_not_dvd (not_dvd_differentIdeal_iff.mpr h)]
      exact Nat.zero_le _
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdiff)
  rw [show J n * J r = J (n * r) by simp [J, Ideal.span_singleton_mul_span_singleton]] at hnorm
  have heq := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    ℚ (𝓞 ℚ) E (𝓞 E)
  simp only [Rat.numberField_discr, Int.natAbs_one, one_pow, mul_one] at heq
  simpa only [J, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, ← heq] using hnorm

end PartitionParityEtaPowers.Trace
