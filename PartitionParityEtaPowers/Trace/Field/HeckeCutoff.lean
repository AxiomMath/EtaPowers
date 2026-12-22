/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Field.ReducedHecke
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.Module.End
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import PartitionParityEtaPowers.Trace.Kernel.MonskyInterleave

/-! # The Hecke ideal power that annihilates a grade window -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs

private theorem grade_window_le_height (k : ℕ) (hk : 3 ≤ k) (b : ℕ) (hb : b = 5 ∨ b = 11) :
    etaTrunc (4 ^ k) b ≤ etaHeightSpan (2 * etaL k) := by
  have hcut : 4 ^ k = 4 * 4 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, _, hjb⟩, rfl⟩
  have hj : j.val % 6 = 5 := by rcases hb with rfl | rfl <;> omega
  obtain ⟨⟨r, s⟩, hrs, _⟩ := etaMonskyMonomial_basis.2.1 j.val hj
  have hlt : j.val < 4 * 4 ^ (k - 1) := j.isLt.trans_le hcut.le
  change 5 + 6 * etaBitSpread r + 12 * etaBitSpread s = j.val at hrs
  have hspread (n : ℕ) (hn : etaL k ≤ n) : 4 ^ (k - 1) ≤ etaBitSpread n :=
    etaMonskyMonomial_basis.2.2.2.2 (k - 1) n hn
  have hr : r < etaL k := by
    by_contra! hr
    have := hspread r hr
    omega
  have hs : s < etaL k := by
    by_contra! hs
    have := hspread s hs
    omega
  exact Submodule.subset_span ⟨⟨(r, s), by dsimp; omega⟩,
    congrArg (fun d : ℕ ↦ etaSeries ^ d) hrs⟩

private theorem height_lowering_of_adapted (hBasis : EtaMonskyAdaptedBasis) :
    EtaMonskyHeightLowering := by
  obtain ⟨m, _, hx, hy, hspan⟩ := hBasis
  intro n f hf
  rw [hspan (n + 1)] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨⟨r, s⟩, hrs⟩, rfl⟩ := hf
    have hmem (u v : ℕ) (huv : u + v < n) : (m (u, v)).val ∈ etaHeightSpan n := by
      rw [hspan n]
      exact Submodule.subset_span ⟨⟨(u, v), huv⟩, rfl⟩
    constructor
    · rw [hx]
      split
      · exact Submodule.zero_mem _
      · exact hmem (r - 1) s (by dsimp at hrs; omega)
    · rw [hy]
      split
      · exact Submodule.zero_mem _
      · exact hmem r (s - 1) (by dsimp at hrs; omega)
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [map_add]
    exact ⟨Submodule.add_mem _ hf.1 hg.1, Submodule.add_mem _ hf.2 hg.2⟩
  | smul c f _ hf =>
    simp only [map_smul]
    exact ⟨Submodule.smul_mem _ c hf.1, Submodule.smul_mem _ c hf.2⟩

private noncomputable def heightAnn (action : MonskyHeckeAction) (n : ℕ) :
    Ideal EtaHeckeCompleted where
  carrier := {r | ∀ f : etaCoprimeSpan, f.val ∈ etaHeightSpan n → action.act r f = 0}
  zero_mem' f _ := by simp
  add_mem' hr hs f hf := by simp [hr f hf, hs f hf]
  smul_mem' r s hs f hf := by
    change action.act (r * s) f = 0
    rw [map_mul, mul_apply_eq_comp, hs f hf, map_zero]

private theorem pow_le_heightAnn (hBasis : EtaMonskyAdaptedBasis) (action : MonskyHeckeAction)
    (n : ℕ) : Ideal.map (algebraMap EtaHeckeR EtaHeckeCompleted) (etaHeckeMaxIdeal ^ n) ≤
      heightAnn action n := by
  let φ := algebraMap EtaHeckeR EtaHeckeCompleted
  let J := Ideal.map φ etaHeckeMaxIdeal
  rw [Ideal.map_pow]
  change J ^ n ≤ heightAnn action n
  have hJ : J = Ideal.span {φ etaHeckeX, φ etaHeckeY} := by
    simp [J, etaHeckeMaxIdeal, Ideal.map_span]
  have hlower := height_lowering_of_adapted hBasis
  induction n with
  | zero =>
    have hzero : etaHeightSpan 0 ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨⟨r, s⟩, hrs⟩, rfl⟩
      exact (Nat.not_lt_zero _ hrs).elim
    intro r _ f hf
    have hf₀ : f = 0 := Subtype.ext ((Submodule.mem_bot _).mp (hzero hf))
    rw [hf₀, map_zero]
  | succ n ih =>
    rw [pow_succ J n]
    apply Ideal.mul_le.mpr
    intro r hr s hs
    have hX : r * φ etaHeckeX ∈ heightAnn action (n + 1) := by
      intro f hf
      rw [map_mul, mul_apply_eq_comp]
      apply ih hr
      rw [action.act_x]
      exact (hlower n f.val hf).1
    have hY : r * φ etaHeckeY ∈ heightAnn action (n + 1) := by
      intro f hf
      rw [map_mul, mul_apply_eq_comp]
      apply ih hr
      rw [action.act_y]
      exact (hlower n f.val hf).2
    -- Expand the last factor in the extended ideal as a linear combination of `X` and `Y`.
    rw [hJ] at hs
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hs
    rw [← hab, mul_add, show r * (a * φ etaHeckeX) = a * (r * φ etaHeckeX) by ac_rfl,
      show r * (b * φ etaHeckeY) = b * (r * φ etaHeckeY) by ac_rfl]
    exact (heightAnn action (n + 1)).add_mem (Ideal.mul_mem_left _ a hX)
      (Ideal.mul_mem_left _ b hY)

/-- The two grade windows lie in the height filtration at `2 * etaL k`, so the
corresponding ideal power annihilates them in the trace reduction for `prop:transfer`. -/
@[blueprint "lem_field_hecke_cutoff"]
theorem field_hecke_cutoff (hBasis : Inputs.EtaMonskyAdaptedBasis)
    (action : Inputs.MonskyHeckeAction) (k : ℕ) (hk : 3 ≤ k) (b : ℕ)
    (hb : b = 5 ∨ b = 11) :
    let h := 2 * etaL k
    let V := etaTrunc (4 ^ k) b
    let I := Ideal.map (algebraMap Inputs.EtaHeckeR Inputs.EtaHeckeCompleted)
      (Inputs.etaHeckeMaxIdeal ^ h)
    V ≤ Inputs.etaHeightSpan h ∧
    (∀ (r : Inputs.EtaHeckeCompleted), r ∈ I →
      ∀ f : Inputs.etaCoprimeSpan, f.val ∈ V → action.act r f = 0) ∧
    (∀ (r s : Inputs.EtaHeckeCompleted), (Ideal.Quotient.mk I r : ReducedHecke h) =
      Ideal.Quotient.mk I s →
      ∀ f : Inputs.etaCoprimeSpan, f.val ∈ V → action.act r f = action.act s f) := by
  intro h V I
  have hV : V ≤ etaHeightSpan h := grade_window_le_height k hk b hb
  have hI : I ≤ heightAnn action h := pow_le_heightAnn hBasis action h
  refine ⟨hV, fun r hr f hf ↦ hI hr f (hV hf), ?_⟩
  intro r s hrs f hf
  have hzero := hI (Ideal.Quotient.eq.mp hrs) f (hV hf)
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at hzero

end PartitionParityEtaPowers.Trace
