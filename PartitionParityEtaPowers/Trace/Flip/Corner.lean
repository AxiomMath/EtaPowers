/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.RingTheory.PowerSeries.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.NumberTheory.Divisors
import PartitionParityEtaPowers.Trace.Core.EtaSupport

/-! # Terminal shifts of graded forms -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped BigOperators

private lemma lower_shift_pow (L : Module.End (ZMod 2) EtaForm) (v : ℕ → EtaForm)
    (hL : ∀ k : ℕ, L (v k) = if k = 0 then 0 else v (k - 1)) (n k : ℕ) :
    (L ^ n) (v k) = if n ≤ k then v (k - n) else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k <;> simp [pow_succ, hL, ih]

private lemma hecke_pow_grade (hDegree : EtaMonskyDegreeBound)
    {p b : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (hp₆ : p.Coprime 6) (hb₆ : b.Coprime 6)
    {f : EtaForm} (hf : f ∈ etaGrade (b % 24)) (n : ℕ) :
    (etaHecke p ^ n) f ∈ etaGrade (p ^ n * b % 24) := by
  have hstep (a : ℕ) (ha : a.Coprime 6) :
      etaGrade a ≤ (etaGrade (p * a % 24)).comap (etaHecke p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    have hc : j.Coprime 6 := (mod24_coprime j).mp (hj ▸ ha)
    have hgrade : p * j % 24 = p * a % 24 := by
      rw [← hj, Nat.mul_mod_mod]
    have h := hDegree p j hp hp₃ hc
    rw [hgrade] at h
    change etaHecke p (etaSeries ^ j) ∈ etaGrade (p * a % 24)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨⟨k, _, hk⟩, rfl⟩
    exact ⟨⟨k.val, hk⟩, rfl⟩
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    have hc := (mod24_coprime (p ^ n * b)).mpr ((Nat.Coprime.pow_left n hp₆).mul_left hb₆)
    have h := hstep _ hc ih
    change etaHecke p ((etaHecke p ^ n) f) ∈ etaGrade (p * (p ^ n * b % 24) % 24) at h
    rw [pow_succ' (etaHecke p), mul_apply_eq_comp, pow_succ' p, mul_assoc]
    simpa only [Nat.mul_mod_mod] using h

private lemma shift_parities {r s b : ℕ} (hb : b = 5 ∨ b = 11)
    (h : 7 ^ r * (13 ^ s * b) % 24 = 5) :
    Even s ∧ (b = 5 → Even r) ∧ (b = 11 → Odd r) := by
  have hz : (7 : ZMod 24) ^ r * ((13 : ZMod 24) ^ s * (b : ZMod 24)) = 5 := by
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ ↦ (n : ZMod 24)) h
  rw [pow_eq_pow_mod r (by decide : (7 : ZMod 24) ^ 2 = 1),
    pow_eq_pow_mod s (by decide : (13 : ZMod 24) ^ 2 = 1)] at hz
  have table : ∀ (u v : Fin 2) (a : Fin 24), a.val = 5 ∨ a.val = 11 →
      (7 : ZMod 24) ^ u.val * ((13 : ZMod 24) ^ v.val * (a.val : ZMod 24)) = 5 →
      v.val = 0 ∧ (a.val = 5 → u.val = 0) ∧ (a.val = 11 → u.val = 1) := by decide
  have hb₂₄ : b < 24 := by omega
  have hs := table ⟨r % 2, Nat.mod_lt _ (by decide)⟩ ⟨s % 2, Nat.mod_lt _ (by decide)⟩
    ⟨b, hb₂₄⟩ hb hz
  exact ⟨Nat.even_iff.mpr hs.1, fun h₅ ↦ Nat.even_iff.mpr (hs.2.1 h₅),
    fun h₁₁ ↦ Nat.odd_iff.mpr (hs.2.2 h₁₁)⟩

/-- The terminal shift in the proof of `thm:toggle`: a maximal nonzero positive shift is
`C^5`, and its grade determines the parities of the two shift exponents. Applying `Z` to
that shift gives first coefficient one. -/
@[blueprint "lem_trace_corner"]
theorem terminal_positive_shift (i : MonskyHeckeAction)
    (hBasis : EtaMonskyAdaptedBasis) (hDegree : EtaMonskyDegreeBound)
    (b : ℕ) (hb : b = 5 ∨ b = 11) (f : etaCoprimeSpan) (hf : f.val ∈ etaGrade b)
    (hxy : etaXY f.val ≠ 0) :
    let X := algebraMap EtaHeckeR EtaHeckeCompleted etaHeckeX
    let Y := algebraMap EtaHeckeR EtaHeckeCompleted etaHeckeY
    let Z := etaHeckeZ i.lambda
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ (i.act (X ^ r * Y ^ s) f).val = etaSeries ^ 5 ∧
      (∀ u v : ℕ, 0 < u → 0 < v → r + s < u + v → i.act (X ^ u * Y ^ v) f = 0) ∧
      Even s ∧ (b = 5 → Even r) ∧ (b = 11 → Odd r) ∧
      PowerSeries.coeff 1 (i.act (Z * (X ^ r * Y ^ s)) f).val = 1 := by
  classical
  intro X Y Z
  have hf₅ : f.val ∈ etaW5 := by
    refine (Submodule.span_le.mpr ?_ : etaGrade b ≤ etaW5) hf
    rintro _ ⟨⟨n, hn⟩, rfl⟩
    have h : n = 6 * (n / 6) + 5 := by omega
    exact Submodule.subset_span ⟨n / 6, congrArg (etaSeries ^ ·) h.symm⟩
  obtain ⟨m, hm₀, hmX, hmY, _⟩ := hBasis
  let c := m.repr ⟨f.val, hf₅⟩
  have hsum : ∑ a ∈ c.support, c a • (m a).val = f.val := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      Submodule.subtype_apply, c] using
      congrArg etaW5.subtype (m.linearCombination_repr ⟨f.val, hf₅⟩)
  let S := c.support.filter fun a : ℕ × ℕ ↦ 0 < a.1 ∧ 0 < a.2
  let shift (r s : ℕ) : Module.End (ZMod 2) EtaForm := etaHecke 7 ^ r * etaHecke 13 ^ s
  have shift_basis (r s : ℕ) (a : ℕ × ℕ) :
      shift r s (m a).val =
        if r ≤ a.1 ∧ s ≤ a.2 then (m (a.1 - r, a.2 - s)).val else 0 := by
    rcases a with ⟨u, v⟩
    dsimp only [shift]
    rw [mul_apply_eq_comp, lower_shift_pow (etaHecke 13) (fun k ↦ (m (u, k)).val) (hmY u)]
    by_cases hs : s ≤ v
    · simp [hs, lower_shift_pow (etaHecke 7) (fun k ↦ (m (k, v - s)).val)
        (fun k ↦ hmX k (v - s))]
    · simp [hs]
  have shift_sum (r s : ℕ) : shift r s f.val = ∑ a ∈ c.support,
      c a • (if r ≤ a.1 ∧ s ≤ a.2 then (m (a.1 - r, a.2 - s)).val else 0) := by
    rw [← hsum, map_sum]
    simp only [map_smul, shift_basis]
  have shift_zero {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
      (hbound : ∀ a ∈ S, a.1 + a.2 < r + s) : shift r s f.val = 0 := by
    rw [shift_sum]
    apply Finset.sum_eq_zero
    intro a ha
    by_cases h : r ≤ a.1 ∧ s ≤ a.2
    · have haS : a ∈ S := Finset.mem_filter.mpr ⟨ha, hr.trans_le h.1, hs.trans_le h.2⟩
      have := hbound a haS
      omega
    · simp [h]
  have hS : S.Nonempty := by
    by_contra hn
    apply hxy
    simpa only [shift, pow_one, mul_apply_eq_comp, etaXY, LinearMap.comp_apply] using
      shift_zero (r := 1) (s := 1) (by decide) (by decide) (fun a ha ↦ (hn ⟨a, ha⟩).elim)
  -- At a maximal positive support pair, the only surviving basis term shifts to `(0, 0)`.
  obtain ⟨⟨r, s⟩, hrs, hmax⟩ := S.exists_max_image (fun a ↦ a.1 + a.2) hS
  obtain ⟨hmem, hr, hs⟩ := Finset.mem_filter.mp hrs
  have hterminal : shift r s f.val = etaSeries ^ 5 := by
    rw [shift_sum, Finset.sum_eq_single (r, s)]
    · have hone : c (r, s) = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _
        (Finsupp.mem_support_iff.mp hmem)
      simp [hone, hm₀]
    · intro a ha hne
      by_cases h : r ≤ a.1 ∧ s ≤ a.2
      · have haS : a ∈ S := Finset.mem_filter.mpr ⟨ha, hr.trans_le h.1, hs.trans_le h.2⟩
        have hle : a.1 + a.2 ≤ r + s := hmax a haS
        exact (hne (Prod.ext (by omega) (by omega))).elim
      · simp [h]
    · exact fun h ↦ (h hmem).elim
  have hgrade : shift r s f.val ∈ etaGrade (7 ^ r * (13 ^ s * b) % 24) := by
    have hb₆ : b.Coprime 6 := by rcases hb with rfl | rfl <;> decide
    have hfb : f.val ∈ etaGrade (b % 24) := by rcases hb with rfl | rfl <;> exact hf
    have h₁₃ : (13 : ℕ).Coprime 6 := by decide
    change (etaHecke 7 ^ r) ((etaHecke 13 ^ s) f.val) ∈ _
    exact hecke_pow_grade hDegree (by decide) (by decide) (by decide)
      ((Nat.Coprime.pow_left s h₁₃).mul_left hb₆)
      (hecke_pow_grade hDegree (by decide) (by decide) h₁₃ hb₆ hfb s) r
  have hleading : etaCoeff 5 5 = 1 := (eta_support.1 5).1
  have hres : 7 ^ r * (13 ^ s * b) % 24 = 5 := by
    by_contra hne
    have hvanish : etaGrade (7 ^ r * (13 ^ s * b) % 24) ≤
        (PowerSeries.coeff (R := ZMod 2) 5).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact LinearMap.mem_ker.mpr
        ((eta_support.1 j).2 5 (.inr fun heq ↦ hne (hj.symm.trans heq.symm)))
    rw [hterminal] at hgrade
    exact one_ne_zero (hleading.symm.trans (LinearMap.mem_ker.mp (hvanish hgrade)))
  obtain ⟨heven, hr₅, hr₁₁⟩ := shift_parities hb hres
  have act_pow (A : EtaHeckeCompleted) (L : Module.End (ZMod 2) EtaForm)
      (hA : ∀ g : etaCoprimeSpan, (i.act A g).val = L g.val) (n : ℕ) (g : etaCoprimeSpan) :
      (i.act (A ^ n) g).val = (L ^ n) g.val := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hA, ih]
  have hact (u v : ℕ) : (i.act (X ^ u * Y ^ v) f).val = shift u v f.val := by
    dsimp only [shift]
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      act_pow X (etaHecke 7) i.act_x, act_pow Y (etaHecke 13) i.act_y]
  refine ⟨r, s, hr, hs, (hact r s).trans hterminal, ?_, heven, hr₅, hr₁₁, ?_⟩
  · intro u v hu hv huv
    apply Subtype.ext
    exact (hact u v).trans (shift_zero hu hv (fun a ha ↦ (hmax a ha).trans_lt huv))
  · rw [map_mul, mul_apply_eq_comp, i.act_z, hact, hterminal]
    simpa [etaHecke, etaCoeff] using hleading

end PartitionParityEtaPowers.Trace
