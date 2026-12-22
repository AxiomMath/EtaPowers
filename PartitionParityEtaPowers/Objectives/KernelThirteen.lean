/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import PartitionParityEtaPowers.Trace.Kernel.ExceptionalPivots
import PartitionParityEtaPowers.Trace.Kernel.Grade23Injection
import PartitionParityEtaPowers.Trace.Kernel.HeckeCutoff
import PartitionParityEtaPowers.Trace.Kernel.MonskyInterleave

/-!
# Kernel Thirteen

The statement of manuscript result `lem:kerthirteen`.
-/

public section

namespace PartitionParityEtaPowers

open Inputs
open scoped BigOperators

private lemma trunc_le_grade (a b : ℕ) : etaTrunc a b ≤ etaGrade b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, _, hj⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩

private lemma height_mono : Monotone etaHeightSpan := by
  intro n m h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨rs, hrs⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨rs, hrs.trans_le h⟩, rfl⟩

/-- A first-column monomial survives in the quotient by all strictly lower heights. Used in
`lem:kerthirteen`. -/
private lemma monskyFirst_not_mem_height (n : ℕ) :
    etaMonskyMonomial n 0 ∉ etaHeightSpan n := by
  let M (rs : ℕ × ℕ) := etaMonskyMonomial rs.1 rs.2
  obtain ⟨B, hB⟩ := Trace.etaMonskyMonomial_basis.1
  have hLI : LinearIndependent (ZMod 2) M := by
    have he : etaW5.subtype ∘ B = M := funext hB
    rw [← he]
    exact B.linearIndependent.map' etaW5.subtype (Submodule.ker_subtype _)
  have hspan : etaHeightSpan n ≤
      Submodule.span (ZMod 2) (M '' {rs | rs.1 + rs.2 < n}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨rs, hrs⟩, rfl⟩
    exact Submodule.subset_span ⟨rs, hrs, rfl⟩
  intro h
  exact hLI.notMem_span_image (show (n, 0) ∉ {rs : ℕ × ℕ | rs.1 + rs.2 < n} by simp) (hspan h)

/-- `lem:kerthirteen`: the restricted kernels of `xy` and `T_13` coincide. The `g_j`
form a basis, and the degrees in `C` are at most `a/2+3`. -/
@[blueprint "lem_kerthirteen"]
theorem etaXYKernel_eq_exceptional_and_basis
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (hMonskyLeadingX : Inputs.EtaMonskyLeadingX)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hMonskyHeightLowering : Inputs.EtaMonskyHeightLowering)
    (hJacobiCube : Inputs.EtaJacobiCube)
    (k : ℕ) (hk : 3 ≤ k) :
    let a := 4 ^ k
    let V := etaTrunc a 11
    let E := etaExceptional k
    etaXYKernel V = E ∧
    LinearIndependent (ZMod 2) (etaExceptionalForm k) ∧
    Submodule.span (ZMod 2) (Set.range (etaExceptionalForm k)) = E.map V.subtype ∧
    Module.finrank (ZMod 2) E = a.sqrt / 4 ∧
    E.map V.subtype ≤ etaTrunc (a / 2 + 4) 11 := by
  classical
  intro a V E
  let L := etaL k
  let g := etaExceptionalForm k
  let S := Submodule.span (ZMod 2) (Set.range g)
  let n (j : Fin (L / 2)) := L - 1 - 2 * j.val
  have hLsq : L ^ 2 = 4 ^ (k - 1) := calc
    L ^ 2 = ((2 : ℕ) ^ 2) ^ (k - 1) := by
      change ((2 : ℕ) ^ (k - 1)) ^ 2 = _
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := rfl
  obtain ⟨hwindow, hpiv, hreduce⟩ := Trace.etaExceptionalForm_pivots hMonskyDegreeBound
    hMonskyAdaptedBasis hMonskyLeadingX hJacobiCube k (by omega)
  have hker : etaXYKernel V = E := by
    ext f
    change etaHecke 7 (etaHecke 13 f.val) = 0 ↔ etaHecke 13 f.val = 0
    constructor
    · intro hf
      have hy : etaHecke 13 f.val ∈ etaGrade 23 := trunc_le_grade a 23
        (Trace.etaHecke_map_trunc_le hMonskyDegreeBound 13 a 11 (by decide) (by decide)
          (by decide) (Submodule.mem_map_of_mem f.property))
      have h := Trace.etaHecke_seven_injective_grade23 hMonskyLeadingX
        (a₁ := ⟨etaHecke 13 f.val, hy⟩) (a₂ := 0) (by simpa using hf)
      exact congrArg Subtype.val h
    · intro hf
      rw [hf, map_zero]
  have hmem (f : EtaForm) : f ∈ E.map V.subtype ↔ f ∈ V ∧ etaHecke 13 f = 0 := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, hu⟩
    · rintro ⟨hf, hy⟩
      exact ⟨⟨f, hf⟩, hy, rfl⟩
  have hgV (j : Fin (L / 2)) : g j ∈ V := hwindow (hpiv j).1
  have hgS (j : Fin (L / 2)) : g j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have hgLead (j : Fin (L / 2)) : g j - etaMonskyMonomial (n j) 0 ∈ etaHeightSpan (n j) :=
    (hpiv j).2.2
  have hgHeight (j : Fin (L / 2)) : g j ∈ etaHeightSpan (n j + 1) := by
    have hLpos : 0 < L := Nat.two_pow_pos _
    have hbase : etaSeries ^ (2 * L ^ 2 + 3) ∈ etaHeightSpan L := by
      have hm : etaMonskyMonomial (L - 1) 0 = etaSeries ^ (2 * L ^ 2 + 3) := by
        rw [hLsq]
        exact Trace.etaMonskyMonomial_basis.2.2.2.1 (k - 1)
      rw [← hm]
      exact Submodule.subset_span ⟨⟨(L - 1, 0), by change L - 1 + 0 < L; omega⟩, rfl⟩
    have hiterate (t : ℕ) (ht : t ≤ L) :
        ((etaHecke 7) ^ t) (etaSeries ^ (2 * L ^ 2 + 3)) ∈ etaHeightSpan (L - t) := by
      induction t with
      | zero => simpa only [pow_zero, one_apply_eq_self, Nat.sub_zero] using hbase
      | succ t ih =>
        have h := ih (by omega)
        rw [show L - t = L - (t + 1) + 1 by omega] at h
        rw [pow_succ', mul_apply_eq_comp]
        exact (hMonskyHeightLowering _ _ h).1
    have hj := j.isLt
    have h := hiterate (2 * j.val) (by omega)
    rw [show L - 2 * j.val = n j + 1 by dsimp [n]; omega] at h
    exact h
  have hspan : S = E.map V.subtype := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact (hmem (g j)).mpr ⟨hgV j, (hpiv j).2.1⟩
    · -- Removing the pivot lowers height without leaving the degree window or the kernel.
      have hdescend : ∀ t : ℕ, ∀ f ∈ etaHeightSpan t, f ∈ V → etaHecke 13 f = 0 → f ∈ S := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro f ht hf hy
          by_cases hf₀ : f = 0
          · simp [hf₀]
          obtain ⟨j, ⟨_, hnot, hsub⟩, _⟩ := hreduce f hf hf₀ hy
          have hjt : n j < t := lt_of_not_ge fun hj ↦ hnot (height_mono hj ht)
          have hV : f - g j ∈ V := V.sub_mem hf (hgV j)
          have hY : etaHecke 13 (f - g j) = 0 := by rw [map_sub, hy, (hpiv j).2.1, sub_self]
          simpa only [sub_add_cancel] using
            S.add_mem (ih (n j) hjt (f - g j) hsub hV hY) (hgS j)
      intro f hf
      obtain ⟨hV, hy⟩ := (hmem f).mp hf
      by_cases hf₀ : f = 0
      · simp [hf₀]
      obtain ⟨_, ⟨ht, _, _⟩, _⟩ := hreduce f hV hf₀ hy
      exact hdescend _ f ht hV hy
  have hindep : LinearIndependent (ZMod 2) g := by
    by_contra h
    obtain ⟨s, c, hsum, i, hi, hci⟩ := not_linearIndependent_iff.mp h
    let t := s.filter fun j ↦ c j ≠ 0
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
    -- The smallest index in the support has the largest pivot height.
    let j := t.min' ht
    obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp (t.min'_mem ht)
    have hcj₁ : c j = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hcj
    have hrest : ∑ p ∈ s.erase j, c p • g p ∈ etaHeightSpan (n j) := by
      apply Submodule.sum_mem
      intro p hp
      by_cases hc₀ : c p = 0
      · simp [hc₀]
      obtain ⟨hpj, hps⟩ := Finset.mem_erase.mp hp
      have hjp : j < p := lt_of_le_of_ne (t.min'_le _ (Finset.mem_filter.mpr ⟨hps, hc₀⟩))
        (Ne.symm hpj)
      have hle : n p + 1 ≤ n j := by
        have hjlt := j.isLt
        have hval : j.val < p.val := hjp
        dsimp only [n]
        omega
      exact (etaHeightSpan (n j)).smul_mem _ (height_mono hle (hgHeight p))
    rw [← Finset.sum_erase_add _ _ hjs, hcj₁, one_smul] at hsum
    have htotal : (∑ p ∈ s.erase j, c p • g p) + g j ∈ etaHeightSpan (n j) :=
      hsum ▸ Submodule.zero_mem _
    have hgj : g j ∈ etaHeightSpan (n j) := by
      simpa only [add_sub_cancel_left] using (etaHeightSpan (n j)).sub_mem htotal hrest
    exact monskyFirst_not_mem_height (n j) (by
      simpa only [sub_sub_cancel] using (etaHeightSpan (n j)).sub_mem hgj (hgLead j))
  have ha : a = 4 * L ^ 2 := by
    change 4 ^ k = 4 * L ^ 2
    rw [hLsq, ← pow_succ', show k - 1 + 1 = k by omega]
  have hsq : a = (2 * L) ^ 2 := by rw [ha, mul_pow]; rfl
  refine ⟨hker, hindep, hspan, ?_, ?_⟩
  · calc
      Module.finrank (ZMod 2) E = Module.finrank (ZMod 2) (E.map V.subtype) :=
        (Submodule.equivMapOfInjective V.subtype Subtype.val_injective E).finrank_eq
      _ = Fintype.card (Fin (L / 2)) := hspan ▸ finrank_span_eq_card hindep
      _ = a.sqrt / 4 := by rw [Fintype.card_fin, hsq, Nat.sqrt_eq']; omega
  · have hcut : a / 2 + 4 = 2 * L ^ 2 + 4 := by rw [ha]; omega
    rw [hcut, ← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (hpiv j).1

end PartitionParityEtaPowers
