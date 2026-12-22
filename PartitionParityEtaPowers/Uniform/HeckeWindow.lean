/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.NumberTheory.Divisors
import PartitionParityEtaPowers.Reduction.ComparisonGrade
import PartitionParityEtaPowers.Shifts.Contracts.EtaHeckeComp

/-! # Composite Hecke indices on strict windows -/

public section

namespace PartitionParityEtaPowers

private theorem coprime_six_of_mod24 {m n : ℕ} (h : m % 24 = n % 24) (hn : n.Coprime 6) :
    m.Coprime 6 := by
  have hd : 6 ∣ 24 := by decide
  have h₆ : m % 6 = n % 6 :=
    (Nat.mod_mod_of_dvd m hd).symm.trans ((congrArg (· % 6) h).trans (Nat.mod_mod_of_dvd n hd))
  change m.gcd 6 = 1
  rw [Nat.gcd_comm m 6, Nat.gcd_rec 6 m, h₆, ← Nat.gcd_rec 6 n, Nat.gcd_comm 6 n]
  exact hn

private theorem etaTrunc_mono_cutoff {a a' b : ℕ} (h : a ≤ a') : etaTrunc a b ≤ etaTrunc a' b := by
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨⟨j.val.val, Nat.lt_of_lt_of_le j.val.isLt h⟩, j.property⟩, rfl⟩

private theorem etaHecke_prime_mem_trunc (hMonsky : Inputs.EtaMonskyDegreeBound)
    {a b p : ℕ} (hb : b.Coprime 6) (hp : p.Prime) (hp₃ : 3 < p) {f : EtaForm}
    (hf : f ∈ etaTrunc a b) : etaHecke p f ∈ etaTrunc a (p * b % 24) := by
  rw [etaTrunc] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have hgrade : (p * j.val.val) % 24 = (p * b) % 24 := by
      rw [← Nat.mul_mod_mod p j.val.val 24, j.property.2]
    have hb₂₄ : b < 24 := j.property.2 ▸ Nat.mod_lt _ (by decide)
    have hj₆ : j.val.val.Coprime 6 :=
      coprime_six_of_mod24 (j.property.2.trans (Nat.mod_eq_of_lt hb₂₄).symm) hb
    have hj := hMonsky p j.val.val hp hp₃ hj₆
    rw [hgrade] at hj
    exact etaTrunc_mono_cutoff j.val.isLt hj
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul r x hx ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- The window-preserving grade rule used in `th:comparison`, now for composite indices. -/
@[blueprint "lem_uniform_hecke_window"]
theorem etaHecke_mem_trunc (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (a b t : ℕ) (hb : b.Coprime 6) (ht : t.Coprime 6) {f : EtaForm} (hf : f ∈ etaTrunc a b) :
    etaHecke t f ∈ etaTrunc a ((t * b) % 24) := by
  induction t using Nat.strong_induction_on generalizing b f with
  | ind t ih =>
    by_cases ht₁ : t = 1
    · subst t
      have hone := (etaHecke_comp_divisorSum 1 1 (by decide) (by decide) ht ht).2
      have hnorm : etaTrunc a b ≤ etaTrunc a (b % 24) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        have hj : b < 24 := j.property.2 ▸ Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt hj]
        exact Submodule.subset_span ⟨j, rfl⟩
      simpa only [hone, LinearMap.id_apply, one_mul] using hnorm hf
    · obtain ⟨p, hp, s, rfl⟩ := Nat.exists_prime_and_dvd ht₁
      have hp₆ := ht.of_dvd_left (Nat.dvd_mul_right p s)
      have hs₆ := ht.of_dvd_left (Nat.dvd_mul_left s p)
      have hp₃ : 3 < p := by
        refine Nat.lt_of_not_ge fun h ↦ hp.ne_one ?_
        have hc : ∀ n : Fin 4, (n : ℕ).Coprime 6 → (n : ℕ) = 1 := by decide
        exact hc ⟨p, Nat.lt_succ_of_le h⟩ hp₆
      have hs₀ : 0 < s := by
        apply Nat.pos_of_ne_zero
        rintro rfl
        exact (by decide : ¬ Nat.Coprime 0 6) hs₆
      have hslt : s < p * s := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hs₀
      have hsb₆ := coprime_six_of_mod24 (Nat.mod_mod (s * b) 24) (hs₆.mul_left hb)
      have hmem : etaHecke p (etaHecke s f) ∈ etaTrunc a (p * s * b % 24) := by
        simpa only [Nat.mul_mod_mod, ← Nat.mul_assoc] using
          etaHecke_prime_mem_trunc hMonskyDegreeBound hsb₆ hp hp₃ (ih s hslt b hb hs₆ hf)
      have hcomp := (etaHecke_comp_divisorSum p s hp.pos hs₀ hp₆ hs₆).1
      by_cases hps : p ∣ s
      · obtain ⟨k, rfl⟩ := hps
        have hkdvd := Nat.dvd_mul_left k p
        have hklt := Nat.lt_of_le_of_lt (Nat.le_of_dvd hs₀ hkdvd) hslt
        have hk := ih k hklt b hb (hs₆.of_dvd_left hkdvd) hf
        have hindex : p * (p * k) / p ^ 2 = k := by
          rw [← Nat.mul_assoc, Nat.pow_two, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hp.pos)]
        rw [Nat.gcd_eq_left (Nat.dvd_mul_right p k), hp.sum_divisors] at hcomp
        have happly := LinearMap.congr_fun hcomp f
        simp only [LinearMap.comp_apply, LinearMap.add_apply, hindex, Nat.one_pow,
          Nat.div_one] at happly
        -- The extra divisor term has the same grade as the composite index.
        have hgrade : p * (p * k) * b % 24 = k * b % 24 := by
          rw [← Nat.mul_assoc p p k, Nat.mul_assoc (p * p) k b,
            ← Nat.mod_mul_mod (p * p) (k * b) 24,
            show (p * p) % 24 = 1 from Reduction.mul_self_modEq_one hp₆, one_mul]
        rw [happly, hgrade] at hmem
        rw [hgrade]
        simpa only [add_comm (etaHecke k f), add_sub_cancel_right] using
          Submodule.sub_mem _ hmem hk
      · have hgcd : p.gcd s = 1 := (Nat.coprime_or_dvd_of_prime hp s).resolve_right hps
        rw [hgcd, Nat.divisors_one, Finset.sum_singleton, Nat.one_pow, Nat.div_one] at hcomp
        change ((etaHecke p).comp (etaHecke s)) f ∈ _ at hmem
        rwa [hcomp] at hmem

end PartitionParityEtaPowers
