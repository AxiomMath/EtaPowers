/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import PartitionParityEtaPowers.Eta
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Abel

/-! # Span of the cyclic functions -/

public section

namespace PartitionParityEtaPowers.Trace

open scoped BigOperators

private theorem etaCyclicValue_neg (k : ℕ) (hL : etaL k = 2 * (etaL k / 2))
    (i : ℕ) (h : ZMod (etaL k)) : etaCyclicValue k i (-h) = etaCyclicValue k i h := by
  induction i generalizing h with
  | zero =>
    have hm : -(↑(etaL k / 2) : ZMod (etaL k)) = ↑(etaL k / 2) := by
      apply neg_eq_of_add_eq_zero_left
      rw [← Nat.cast_add, show etaL k / 2 + etaL k / 2 = etaL k by omega, ZMod.natCast_self]
    simp only [etaCyclicValue, neg_eq_iff_eq_neg, hm]
  | succ i ih =>
    simp only [etaCyclicValue]
    rw [show -h + 1 = -(h - 1) by abel, show -h - 1 = -(h + 1) by abel, ih, ih, add_comm]

/-- A nonzero value has a representative within `i` shifts of the initial residue. Used in
`eq:cycliclaw`. -/
private theorem etaCyclicValue_support {k i : ℕ} {h : ZMod (etaL k)}
    (hn : etaCyclicValue k i h ≠ 0) :
    ∃ t : ℤ, -(i : ℤ) ≤ t ∧ t ≤ i ∧ h = ↑(etaL k / 2) + (t : ZMod (etaL k)) := by
  induction i generalizing h with
  | zero =>
    have he : h = (↑(etaL k / 2) : ZMod (etaL k)) := by
      by_contra hne
      simp [etaCyclicValue, hne] at hn
    exact ⟨0, by simp, by simp, by simpa using he⟩
  | succ i ih =>
    by_cases hp : etaCyclicValue k i (h + 1) = 0
    · have hm : etaCyclicValue k i (h - 1) ≠ 0 := by
        simpa only [etaCyclicValue, hp, zero_add] using hn
      obtain ⟨t, htlo, hthi, ht⟩ := ih hm
      refine ⟨t + 1, by omega, by omega, ?_⟩
      simpa only [Int.cast_add, Int.cast_one, add_assoc] using eq_add_of_sub_eq ht
    · obtain ⟨t, htlo, hthi, ht⟩ := ih hp
      refine ⟨t - 1, by omega, by omega, ?_⟩
      simpa only [Int.cast_sub, Int.cast_one, ← add_sub_assoc] using eq_sub_of_add_eq ht

private theorem etaCyclicValue_eq_zero_of_lt {k i n : ℕ} (hn : n + i < etaL k / 2) :
    etaCyclicValue k i (n : ZMod (etaL k)) = 0 := by
  by_contra h
  obtain ⟨t, htlo, hthi, ht⟩ := etaCyclicValue_support h
  let x : ℤ := (etaL k / 2 : ℕ) + t
  have hnx : (n : ℤ) < x := by dsimp [x]; omega
  have hx : x < etaL k := by dsimp [x]; omega
  have hx0 : 0 ≤ x := by omega
  let : NeZero (etaL k) := ⟨by omega⟩
  have hcast : (n : ZMod (etaL k)) = (x : ZMod (etaL k)) := by
    simpa only [x, Int.cast_add, Int.cast_natCast] using ht
  have hnval : (n : ZMod (etaL k)).val = n := ZMod.val_natCast_of_lt (by omega)
  have hv := ZMod.val_intCast (n := etaL k) x
  rw [← hcast, hnval, Int.emod_eq_of_lt hx0 hx] at hv
  omega

private theorem etaCyclicValue_diagonal (k : ℕ) {i : ℕ} (hi : i < etaL k / 2) :
    etaCyclicValue k i ((etaL k / 2 - i : ℕ) : ZMod (etaL k)) = 1 := by
  let m := etaL k / 2
  change i < m at hi
  change etaCyclicValue k i ((m - i : ℕ) : ZMod (etaL k)) = 1
  induction i with
  | zero => simp [m, etaCyclicValue]
  | succ i ih =>
    have hplus : ((m - (i + 1) : ℕ) : ZMod (etaL k)) + 1 = ((m - i : ℕ) : ZMod (etaL k)) := by
      rw [← Nat.cast_add_one, show m - (i + 1) + 1 = m - i by omega]
    have hminus : ((m - (i + 1) : ℕ) : ZMod (etaL k)) - 1 =
        ((m - (i + 2) : ℕ) : ZMod (etaL k)) := by
      simpa only [Nat.cast_one, show m - (i + 1) - 1 = m - (i + 2) by omega] using
        (Nat.cast_sub (R := ZMod (etaL k)) (show 1 ≤ m - (i + 1) by omega)).symm
    rw [etaCyclicValue, hplus, hminus, ih (by omega),
      etaCyclicValue_eq_zero_of_lt (k := k) (i := i) (n := m - (i + 2)) (by
        change m - (i + 2) + i < m
        omega), add_zero]

private def symmetricVanishing (L : ℕ) : Submodule (ZMod 2) (ZMod L → ZMod 2) where
  carrier := {f | f 0 = 0 ∧ ∀ h, f (-h) = f h}
  zero_mem' := ⟨rfl, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨hf0, hfs⟩ ⟨hg0, hgs⟩
    exact ⟨by simp [hf0, hg0], fun h ↦ by simp [hfs h, hgs h]⟩
  smul_mem' := by
    rintro c f ⟨hf0, hfs⟩
    exact ⟨by simp [hf0], fun h ↦ by simp [hfs h]⟩

/-- On residues modulo `2m`, the values on `1, …, m` determine a symmetric function vanishing at
zero. Used in `thm:law`. -/
private theorem symmetricVanishing_eq_zero {L m : ℕ} [NeZero L] (hL : L = 2 * m)
    {f : ZMod L → ZMod 2} (hf : f ∈ symmetricVanishing L)
    (h_eval : ∀ j : Fin m, f ((m - j.val : ℕ) : ZMod L) = 0) : f = 0 := by
  change f 0 = 0 ∧ ∀ h, f (-h) = f h at hf
  have hlow (a : ℕ) (ha : 0 < a) (ham : a ≤ m) : f (a : ZMod L) = 0 := by
    have he := h_eval ⟨m - a, by omega⟩
    change f ((m - (m - a) : ℕ) : ZMod L) = 0 at he
    rwa [show m - (m - a) = a by omega] at he
  funext h
  change f h = 0
  rcases eq_or_ne h 0 with rfl | hh
  · exact hf.1
  have hpos : 0 < h.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero h).2 hh)
  have hlt := ZMod.val_lt h
  by_cases hle : h.val ≤ m
  · rw [← ZMod.natCast_zmod_val h]
    exact hlow _ hpos hle
  · have hneg : ((L - h.val : ℕ) : ZMod L) = -h := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [← hf.2 h, ← hneg]
    exact hlow _ (by omega) (by omega)

/-- The functions of `eq:cycliclaw` are independent and span the symmetric functions
vanishing at zero, as used in `thm:law`. -/
@[blueprint "lem_trace_cyclic_span"]
theorem etaCyclicValue_linearIndependent_and_span (k : ℕ) :
    let L := etaL k
    let F : Fin (L / 2) → ZMod L → ZMod 2 := fun j ↦ etaCyclicValue k j.val
    LinearIndependent (ZMod 2) F ∧
    (Submodule.span (ZMod 2) (Set.range F) : Set (ZMod L → ZMod 2)) =
      {f | f 0 = 0 ∧ ∀ h, f (-h) = f h} := by
  let L := etaL k
  let m := L / 2
  let F : Fin m → ZMod L → ZMod 2 := fun j ↦ etaCyclicValue k j.val
  let W := Submodule.span (ZMod 2) (Set.range F)
  change LinearIndependent (ZMod 2) F ∧ (W : Set (ZMod L → ZMod 2)) = symmetricVanishing L
  have hLpos : 0 < L := Nat.pow_pos Nat.zero_lt_two
  let : NeZero L := ⟨hLpos.ne'⟩
  have hLcases : L = 1 ∨ L = 2 * m := by
    cases e : k - 1 with
    | zero => exact Or.inl (by simp [L, etaL, e])
    | succ a =>
      have hpow : L = 2 ^ a * 2 := by simp [L, etaL, e, pow_succ]
      exact Or.inr (by omega)
  rcases hLcases with hL | hL
  · let : IsEmpty (Fin m) := ⟨fun j ↦ by have hj := j.isLt; omega⟩
    refine ⟨linearIndependent_empty_type, ?_⟩
    have hz (h : ZMod L) : h = 0 := (ZMod.val_eq_zero h).1 (by have hh := ZMod.val_lt h; omega)
    ext f
    change f ∈ W ↔ f 0 = 0 ∧ ∀ h, f (-h) = f h
    rw [show W = ⊥ by simp [W, Set.range_eq_empty F], Submodule.mem_bot]
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ ↦ rfl⟩
    · intro hf
      funext h
      rw [hz h]
      exact hf.1
  let p (j : Fin m) : ZMod L := ((m - j.val : ℕ) : ZMod L)
  have hdiag (j : Fin m) : F j (p j) = 1 := etaCyclicValue_diagonal k j.isLt
  have htri (i j : Fin m) (hij : i.val < j.val) : F i (p j) = 0 :=
    etaCyclicValue_eq_zero_of_lt (k := k) (i := i.val) (n := m - j.val) (by
      have hj := j.isLt
      change m - j.val + i.val < m
      omega)
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    let s := Finset.univ.filter fun j ↦ g j ≠ 0
    have hs : s.Nonempty := ⟨i, (Finset.mem_filter_univ i).2 hi⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s id hs
    have hj' : g j ≠ 0 := (Finset.mem_filter_univ j).1 hj
    have hsum := congrFun hg (p j)
    rw [Fintype.sum_apply] at hsum
    change ∑ a, g a * F a (p j) = 0 at hsum
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_] at hsum
    · exact hj' (by simpa only [hdiag j, mul_one] using hsum)
    · intro a _ haj
      by_cases ha : g a = 0
      · simp [ha]
      · have hle : a ≤ j := hmax a ((Finset.mem_filter_univ a).2 ha)
        have hlt : a < j := lt_of_le_of_ne hle haj
        simp [htri a j hlt]
  · let S := symmetricVanishing L
    have hWS : W ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hj := j.isLt
      refine ⟨?_, etaCyclicValue_neg k hL j.val⟩
      simpa only [Nat.cast_zero] using
        etaCyclicValue_eq_zero_of_lt (k := k) (i := j.val) (n := 0) (by
          simpa only [zero_add] using hj)
    -- Clear the evaluation points in decreasing order, preserving the points already cleared.
    have eliminate : ∀ n ≤ m, ∀ f ∈ S,
        (∀ j : Fin m, n ≤ j.val → f (p j) = 0) → f ∈ W := by
      intro n
      induction n with
      | zero =>
        intro _ f hf hclear
        rw [symmetricVanishing_eq_zero hL hf (fun j ↦ hclear j (Nat.zero_le _))]
        exact W.zero_mem
      | succ n ih =>
        intro hn f hf hclear
        let j : Fin m := ⟨n, by omega⟩
        let c := f (p j)
        let r := f - c • F j
        have hterm : c • F j ∈ W := W.smul_mem c (Submodule.subset_span (Set.mem_range_self j))
        have hr : r ∈ S := S.sub_mem hf (hWS hterm)
        have hres : r ∈ W := ih (by omega) r hr (by
          intro a ha
          change f (p a) - c * F j (p a) = 0
          rcases eq_or_lt_of_le ha with he | hlt
          · have hja : j = a := Fin.ext he
            subst a
            rw [hdiag, mul_one, sub_self]
          · rw [hclear a (by omega), htri j a hlt, mul_zero, sub_zero])
        simpa only [r, sub_add_cancel] using W.add_mem hres hterm
    ext f
    exact ⟨fun hf ↦ hWS hf, fun hf ↦ eliminate m le_rfl f hf (fun j hj ↦ by
      have hj' := j.isLt
      omega)⟩

end PartitionParityEtaPowers.Trace
