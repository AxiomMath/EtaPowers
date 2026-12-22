/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Defs
import PartitionParityEtaPowers.Trace.Kernel.HeckeCutoff
import PartitionParityEtaPowers.Trace.Kernel.MonskyGradedKernel
import PartitionParityEtaPowers.Trace.Kernel.MonskyInterleave
import PartitionParityEtaPowers.Trace.Kernel.ThetaAnnihilation

/-! # Pivots for the exceptional kernel -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs

private lemma heightSpan_mono : Monotone etaHeightSpan := by
  intro n m hnm
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨rs, hrs⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨rs, hrs.trans_le hnm⟩, rfl⟩

private lemma trunc_mono {a A b : ℕ} (ha : a ≤ A) : etaTrunc a b ≤ etaTrunc A b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, hj₀, hjb⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨⟨j.val, j.isLt.trans_le ha⟩, hj₀, hjb⟩, rfl⟩

private lemma trunc_le_w5 (a b : ℕ) (hb : b % 6 = 5) : etaTrunc a b ≤ etaW5 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, _, hjb⟩, rfl⟩
  have hj : (j : ℕ) = 6 * (j.val / 6) + 5 := by omega
  exact Submodule.subset_span ⟨j.val / 6, by simp only [← hj]⟩

private lemma exists_mem_heightSpan {f : EtaForm} (hf : f ∈ etaW5) :
    ∃ n : ℕ, f ∈ etaHeightSpan n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, rfl⟩ := hf
    obtain ⟨⟨r, s⟩, hrs, _⟩ := etaMonskyMonomial_basis.2.1 (6 * m + 5) (by omega)
    refine ⟨r + s + 1, Submodule.subset_span ⟨⟨(r, s), Nat.lt_succ_self _⟩, ?_⟩⟩
    simpa only [etaMonskyMonomial] using congrArg (fun d : ℕ ↦ etaSeries ^ d) hrs
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add f g _ _ hf hg =>
    obtain ⟨m, hm⟩ := hf
    obtain ⟨n, hn⟩ := hg
    exact ⟨max m n, Submodule.add_mem _ (heightSpan_mono (le_max_left _ _) hm)
      (heightSpan_mono (le_max_right _ _) hn)⟩
  | smul c f _ hf =>
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, Submodule.smul_mem _ c hn⟩

/-- A nonzero form of `etaW5` lies in a height span but not the preceding one. Used in
`lem:kerthirteen`. -/
private lemma exists_height_boundary {f : EtaForm} (hf : f ∈ etaW5) (hf₀ : f ≠ 0) :
    ∃ n : ℕ, f ∈ etaHeightSpan (n + 1) ∧ f ∉ etaHeightSpan n := by
  classical
  have h₀ : etaHeightSpan 0 ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨_, hh⟩, rfl⟩
    omega
  have he := exists_mem_heightSpan hf
  have hmem := Nat.find_spec he
  have hpos : 0 < Nat.find he := by
    by_contra! h
    have h' : Nat.find he = 0 := by omega
    rw [h'] at hmem
    exact hf₀ (by simpa only [Submodule.mem_bot] using h₀ hmem)
  refine ⟨Nat.find he - 1, ?_, Nat.find_min he (by omega)⟩
  simpa only [Nat.sub_add_cancel hpos] using hmem

/-- If a truncated form differs from `etaMonskyMonomial n 0` only at smaller heights, the pivot
itself has grade eleven and exponent below the cutoff. Used in `lem:kerthirteen`. -/
private lemma pivot_exponent_in_window {A n : ℕ} {f : EtaForm} (hf : f ∈ etaTrunc A 11)
    (hn : f - etaMonskyMonomial n 0 ∈ etaHeightSpan n) :
    let d := 5 + 6 * etaBitSpread n + 12 * etaBitSpread 0
    d < A ∧ d % 24 = 11 := by
  let degree (rs : ℕ × ℕ) := 5 + 6 * etaBitSpread rs.1 + 12 * etaBitSpread rs.2
  let mon (rs : ℕ × ℕ) := etaMonskyMonomial rs.1 rs.2
  let allowed := {rs : ℕ × ℕ | rs.1 + rs.2 < n ∨ (degree rs < A ∧ degree rs % 24 = 11)}
  let U := Submodule.span (ZMod 2) (mon '' allowed)
  obtain ⟨B, hB⟩ := etaMonskyMonomial_basis.1
  have hLI : LinearIndependent (ZMod 2) mon := by
    have heq : etaW5.subtype ∘ B = mon := funext hB
    rw [← heq]
    exact B.linearIndependent.map' etaW5.subtype (Submodule.ker_subtype _)
  have hLow : etaHeightSpan n ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨rs, hrs⟩, rfl⟩
    exact Submodule.subset_span ⟨rs, Or.inl hrs, rfl⟩
  have hWindow : etaTrunc A 11 ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, _, hj₁₁⟩, rfl⟩
    obtain ⟨rs, hrs, _⟩ := etaMonskyMonomial_basis.2.1 j.val (by omega)
    have hd : degree rs = j.val := hrs
    refine Submodule.subset_span ⟨rs, Or.inr ⟨hd ▸ j.isLt, hd ▸ hj₁₁⟩, ?_⟩
    exact congrArg (fun d : ℕ ↦ etaSeries ^ d) hd
  have hPivot : mon (n, 0) ∈ U := by
    simpa only [sub_sub_cancel] using U.sub_mem (hWindow hf) (hLow hn)
  have hd : (n, 0) ∈ allowed := by
    by_contra h
    exact (hLI.notMem_span_image h) hPivot
  exact (show n + 0 < n ∨ _ from hd).resolve_left (by omega)

/-- The pivots of `eq:kernelbasis` are killed by `T₁₃` and reduce each nonzero kernel vector
in `lem:kerthirteen` to smaller height. -/
@[blueprint "lem_trace_exceptional_pivots"]
theorem etaExceptionalForm_pivots (hDegree : EtaMonskyDegreeBound)
    (hAdapted : EtaMonskyAdaptedBasis) (hLeadingX : EtaMonskyLeadingX) (hJacobi : EtaJacobiCube)
    (k : ℕ) (hk : 2 ≤ k) :
    let L := etaL k
    etaTrunc (2 * L ^ 2 + 4) 11 ≤ etaTrunc (4 ^ k) 11 ∧
    (∀ j : Fin (L / 2),
      etaExceptionalForm k j ∈ etaTrunc (2 * L ^ 2 + 4) 11 ∧
      etaHecke 13 (etaExceptionalForm k j) = 0 ∧
      etaExceptionalForm k j - etaMonskyMonomial (L - 1 - 2 * j.val) 0 ∈
        etaHeightSpan (L - 1 - 2 * j.val)) ∧
    (∀ f ∈ etaTrunc (4 ^ k) 11, f ≠ 0 → etaHecke 13 f = 0 →
      ∃! j : Fin (L / 2),
        f ∈ etaHeightSpan (L - 2 * j.val) ∧ f ∉ etaHeightSpan (L - 1 - 2 * j.val) ∧
        f - etaExceptionalForm k j ∈ etaHeightSpan (L - 1 - 2 * j.val)) := by
  let L := etaL k
  let D := 2 * L ^ 2 + 3
  have hL : L = 2 ^ (k - 1) := rfl
  have hLsq : L ^ 2 = 4 ^ (k - 1) := calc
    L ^ 2 = ((2 : ℕ) ^ 2) ^ (k - 1) := by rw [hL, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := rfl
  have hcut : 4 ^ k = 4 * L ^ 2 := by
    rw [hLsq, ← pow_succ', show k - 1 + 1 = k by omega]
  have hL_even : L % 2 = 0 := by
    rw [hL, show k - 1 = k - 2 + 1 by omega, pow_succ]
    omega
  have hL_pos : 0 < L := hL ▸ Nat.two_pow_pos _
  have hL₂ : 2 ≤ L := by omega
  have hDcut : D + 1 ≤ 4 ^ k := by
    rw [hcut]
    have hs : 4 ≤ L ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hL₂ hL₂
    dsimp [D]
    omega
  have h4mod (b : ℕ) : (4 : ℕ) ^ (b + 1) % 12 = 4 := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have hD_grade : D % 24 = 11 := by
    have h := h4mod (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega, ← hLsq] at h
    dsimp [D]
    omega
  have hbase : etaSeries ^ D ∈ etaTrunc (D + 1) 11 :=
    Submodule.subset_span ⟨⟨⟨D, Nat.lt_succ_self _⟩, by dsimp [D]; omega, hD_grade⟩, rfl⟩
  have h11 {f : EtaForm} (hf : f ∈ etaTrunc (D + 1) 11) :
      etaHecke 7 f ∈ etaTrunc (D + 1) 5 :=
    etaHecke_map_trunc_le hDegree 7 (D + 1) 11 (by decide) (by decide) (by decide)
      (Submodule.mem_map_of_mem hf)
  have h5 {f : EtaForm} (hf : f ∈ etaTrunc (D + 1) 5) :
      etaHecke 7 f ∈ etaTrunc (D + 1) 11 :=
    etaHecke_map_trunc_le hDegree 7 (D + 1) 5 (by decide) (by decide) (by decide)
      (Submodule.mem_map_of_mem hf)
  have hgrade (t : ℕ) : ((etaHecke 7) ^ t) (etaSeries ^ D) ∈
      etaTrunc (D + 1) (if t % 2 = 0 then 11 else 5) := by
    induction t with
    | zero => simpa using hbase
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp]
      by_cases ht : t % 2 = 0
      · rw [ite_eq_right (show t.succ % 2 ≠ 0 by omega)]
        exact h11 (by simpa only [ite_eq_left ht] using ih)
      · rw [ite_eq_left (show t.succ % 2 = 0 by omega)]
        exact h5 (by simpa only [ite_eq_right ht] using ih)
  have hW5 (t : ℕ) : ((etaHecke 7) ^ t) (etaSeries ^ D) ∈ etaW5 := by
    apply trunc_le_w5 (D + 1) _ _ (hgrade t)
    split <;> decide
  have hmono : etaMonskyMonomial (L - 1) 0 = etaSeries ^ D := by
    change etaMonskyMonomial (L - 1) 0 = etaSeries ^ (2 * L ^ 2 + 3)
    rw [hLsq, hL]
    exact etaMonskyMonomial_basis.2.2.2.1 (k - 1)
  obtain ⟨hcomm, hlead, hker⟩ := etaMonsky_gradedKernel hAdapted hLeadingX hJacobi
  have hkill (t : ℕ) : etaHecke 13 (((etaHecke 7) ^ t) (etaSeries ^ D)) = 0 := by
    induction t with
    | zero =>
      simp only [pow_zero, one_apply_eq_self, ← hmono, hL]
      exact (etaHecke_monskyMonomial_twoPow_sub_one_eq_zero hJacobi).2 (k - 1)
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, ← hcomm _ (hW5 t), ih, map_zero]
  have hpiv (j : Fin (L / 2)) :
      etaExceptionalForm k j ∈ etaTrunc (D + 1) 11 ∧
      etaHecke 13 (etaExceptionalForm k j) = 0 ∧
      etaExceptionalForm k j - etaMonskyMonomial (L - 1 - 2 * j.val) 0 ∈
        etaHeightSpan (L - 1 - 2 * j.val) := by
    have hj := j.isLt
    refine ⟨?_, hkill (2 * j.val), ?_⟩
    · change ((etaHecke 7) ^ (2 * j.val)) (etaSeries ^ D) ∈ etaTrunc (D + 1) 11
      simpa only [ite_eq_left (show 2 * j.val % 2 = 0 by omega)] using hgrade (2 * j.val)
    · have hr := hlead (L - 1 - 2 * j.val) (L - 1) (by omega)
      rw [hmono, show L - 1 - (L - 1 - 2 * j.val) = 2 * j.val by omega] at hr
      exact hr
  refine ⟨trunc_mono hDcut, hpiv, ?_⟩
  intro f hf hf₀ hy
  obtain ⟨n, hn, hnot⟩ := exists_height_boundary (trunc_le_w5 (4 ^ k) 11 (by decide) hf) hf₀
  obtain ⟨c, hc, _⟩ := (hker n f hn).mp (hy ▸ Submodule.zero_mem _)
  have hc₀ : c ≠ 0 := by
    intro he
    apply hnot
    simpa only [he, zero_smul, sub_zero] using hc
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hfn : f - etaMonskyMonomial n 0 ∈ etaHeightSpan n := by
    simpa only [(h01 c).resolve_left hc₀, one_smul] using hc
  obtain ⟨hncut, hnmod⟩ := pivot_exponent_in_window hf hfn
  have hnL : n < L := by
    by_contra! hnL
    have hspread := etaMonskyMonomial_basis.2.2.2.2 (k - 1) n (hL ▸ hnL)
    rw [← hLsq] at hspread
    rw [hcut] at hncut
    omega
  have hnOdd : n % 2 = 1 := by
    have hr := etaMonskyMonomial_basis.2.2.1 n 0
    rw [hnmod] at hr
    omega
  let j : Fin (L / 2) := ⟨(L - 1 - n) / 2, by omega⟩
  have hjn : L - 1 - 2 * j.val = n := by dsimp [j]; omega
  have hjs : L - 2 * j.val = n + 1 := by omega
  have hjPivot := (hpiv j).2.2
  rw [hjn] at hjPivot
  have hreduce : f - etaExceptionalForm k j ∈ etaHeightSpan n := by
    simpa only [sub_sub_sub_cancel_right] using (etaHeightSpan n).sub_mem hfn hjPivot
  refine ⟨j, ⟨hjs ▸ hn, hjn ▸ hnot, hjn ▸ hreduce⟩, ?_⟩
  intro i hi
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hi.2.1 (heightSpan_mono (show n + 1 ≤ L - 1 - 2 * i.val by omega) hn)
  · exact hnot (heightSpan_mono (show L - 2 * i.val ≤ n by omega) hi.1)

end PartitionParityEtaPowers.Trace
