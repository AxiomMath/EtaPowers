/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Inclusion
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.NatCard
import PartitionParityEtaPowers.Trace.Words.CH

/-! # Ordered words and the number of trace translates -/

public section

namespace PartitionParityEtaPowers.Trace

open scoped MonoidAlgebra

private def wordValue {ι M : Type*} [Monoid M] (f : ι → M) (l : List ι) : M :=
  (l.map f).prod

private def binaryWord {M : Type*} [Monoid M] {d : ℕ} (f : Fin d → M) (e : Fin d → Fin 2) : M :=
  (List.ofFn fun i ↦ f i ^ (e i).val).prod

private theorem wordValue_append {ι M : Type*} [Monoid M] (f : ι → M) (l r : List ι) :
    wordValue f (l ++ r) = wordValue f l * wordValue f r := by
  simp only [wordValue, List.map_append, List.prod_append]

private theorem wordValue_cons {ι M : Type*} [Monoid M] (f : ι → M) (i : ι) (l : List ι) :
    wordValue f (i :: l) = f i * wordValue f l := rfl

private theorem wordValue_pair {ι M : Type*} [Monoid M] (f : ι → M) (l r : List ι) (i j : ι) :
    wordValue f (l ++ i :: j :: r) = wordValue f l * (f i * f j) * wordValue f r := by
  simp only [wordValue_append, wordValue_cons, mul_assoc]

private theorem wordValue_filter {ι M : Type*} [Monoid M] (f : ι → M) (p : ι → Bool) (l : List ι) :
    wordValue f (l.filter p) = wordValue (fun i ↦ if p i then f i else 1) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : p i <;> simp [h, wordValue_cons, ih]

private theorem sorted_word_binary {M : Type*} [Monoid M] {d : ℕ} (f : Fin d → M)
    (l : List (Fin d)) (hl : l.Pairwise (· < ·)) : ∃ e : Fin d → Fin 2,
      wordValue f l = binaryWord f e := by
  classical
  let p : Fin d → Bool := fun i ↦ decide (i ∈ l)
  let l' := (List.finRange d).filter p
  have hl' : l'.Pairwise (· < ·) := (List.sortedLT_finRange d).pairwise.sublist List.filter_sublist
  have hperm : List.Perm l' l := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact hl'.imp (fun h ↦ ne_of_lt h)
    · exact hl.imp (fun h ↦ ne_of_lt h)
    · ext i
      simp [l', p]
  have hll := hperm.eq_of_sortedLE (hl'.imp (fun h ↦ le_of_lt h)).sortedLE
    (hl.imp (fun h ↦ le_of_lt h)).sortedLE
  let e : Fin d → Fin 2 := fun i ↦ if p i then 1 else 0
  refine ⟨e, ?_⟩
  calc
    wordValue f l = wordValue (fun i ↦ if p i then f i else 1) (List.finRange d) :=
      hll ▸ wordValue_filter f p (List.finRange d)
    _ = binaryWord f e := by
      rw [binaryWord, List.ofFn_eq_map]
      change wordValue _ _ = wordValue _ _
      congr 1
      funext i
      cases h : p i <;> simp [e, h]

private theorem sorted_or_adjacent {ι : Type*} [LinearOrder ι] (l : List ι) :
    l.Pairwise (· < ·) ∨ ∃ pre i j post, l = pre ++ i :: j :: post ∧ j ≤ i := by
  induction l with
  | nil => exact Or.inl List.Pairwise.nil
  | cons i l ih =>
    rcases ih with hs | ⟨pre, a, b, post, he, hab⟩
    · cases l with
      | nil => exact Or.inl (by simp)
      | cons j post =>
        by_cases h : i < j
        · refine Or.inl (List.pairwise_cons.mpr ⟨fun a ha ↦ ?_, hs⟩)
          rcases List.mem_cons.mp ha with rfl | ha
          · exact h
          · exact h.trans ((List.pairwise_cons.mp hs).1 _ ha)
        · exact Or.inr ⟨[], i, j, post, rfl, le_of_not_gt h⟩
    · exact Or.inr ⟨i :: pre, a, b, post, congrArg (i :: ·) he, hab⟩

private def inversions {ι : Type*} [LinearOrder ι] : List ι → ℕ
  | [] => 0
  | i :: l => (l.filter fun j ↦ decide (j < i)).length + inversions l

private theorem inversions_swap {ι : Type*} [LinearOrder ι] (pre post : List ι)
    {i j : ι} (h : j < i) :
    inversions (pre ++ j :: i :: post) < inversions (pre ++ i :: j :: post) := by
  induction pre with
  | nil => simp [inversions, h, not_lt_of_ge h.le]; omega
  | cons a pre ih =>
    have hcount : ((pre ++ j :: i :: post).filter fun k ↦ decide (k < a)).length =
        ((pre ++ i :: j :: post).filter fun k ↦ decide (k < a)).length := by
      by_cases hi : i < a <;> by_cases hj : j < a <;>
        simp [List.filter_append, hi, hj, Nat.add_assoc, Nat.add_comm]
    simpa only [List.cons_append, inversions, hcount, Nat.add_lt_add_iff_left] using ih

/-- Positive words belong to the span of squarefree ordered words under the square and
swap relations. This reduction is used for the translate bound in `prop:transfer`. -/
private theorem positive_words_mem {A B : Type*} [CommRing A] [Ring B] [Algebra A B] {d : ℕ}
    (f : Fin d → B) (S : Submodule A B) (hbase : ∀ e, binaryWord f e ∈ S)
    (hsq : ∀ i, ∃ a : A, f i * f i = 1 + a • f i)
    (hswap : ∀ i j, ∃ a b c : A, f i * f j = f j * f i + (a • f j + b • f i + c • 1))
    (l : List (Fin d)) : wordValue f l ∈ S := by
  suffices h : ∀ n (l : List (Fin d)), l.length = n → wordValue f l ∈ S from h _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n hshort =>
    suffices h : ∀ k (l : List (Fin d)), l.length = n → inversions l = k → wordValue f l ∈ S from
      fun l hl ↦ h _ l hl rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k hswapInv =>
      intro l hl hk
      rcases sorted_or_adjacent l with hs | ⟨pre, i, j, post, rfl, hj⟩
      · obtain ⟨e, he⟩ := sorted_word_binary f l hs
        rw [he]
        exact hbase e
      have hd (r : List (Fin d)) (hr : r.length < (pre ++ i :: j :: post).length) :
          wordValue f r ∈ S := hshort r.length (hl ▸ hr) r rfl
      have hnil := hd (pre ++ post) (by simp)
      have hi := hd (pre ++ i :: post) (by simp)
      have hj' := hd (pre ++ j :: post) (by simp)
      rcases hj.eq_or_lt with rfl | hji
      · obtain ⟨a, ha⟩ := hsq j
        rw [wordValue_pair, ha]
        simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
        simpa only [wordValue_append, wordValue_cons, mul_assoc] using
          S.add_mem hnil (S.smul_mem a hj')
      · have hlt : inversions (pre ++ j :: i :: post) < k := hk ▸ inversions_swap pre post hji
        have hlen : (pre ++ j :: i :: post).length = n := by simpa using hl
        have hsw := hswapInv _ hlt _ hlen rfl
        obtain ⟨a, b, c, habc⟩ := hswap i j
        rw [wordValue_pair, habc]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, add_assoc]
        simpa only [wordValue_append, wordValue_cons, mul_assoc, add_assoc] using
          S.add_mem hsw (S.add_mem (S.add_mem (S.smul_mem a hj') (S.smul_mem b hi))
            (S.smul_mem c hnil))

private theorem map_binaryWord {M N : Type*} [Monoid M] [Monoid N] {d : ℕ} (F : M →* N)
    (f : Fin d → M) (e : Fin d → Fin 2) :
    F (binaryWord f e) = binaryWord (F ∘ f) e := by
  simp only [binaryWord, map_list_prod, List.map_ofFn, Function.comp_def, map_pow]

private theorem trace_word_span {G A : Type*} [Group G] [CommRing A] [Algebra (ZMod 2) A]
    (t : GroupTrace G A) (d : ℕ) (g : Fin d → G) (hgen : Subgroup.closure (Set.range g) = ⊤) :
    Submodule.span A (Set.range fun e : Fin d → Fin 2 ↦ t.groupImage (binaryWord g e)) = ⊤ := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · let : Unique (Submodule A t.TraceAlgebra) := Submodule.unique'
    exact Subsingleton.elim _ _
  let : CharP A 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) A).injective 2
  obtain ⟨hquad, hpol, _⟩ := trace_algebra_relations t
  let f : Fin d → t.TraceAlgebra := t.groupImage ∘ g
  let S := Submodule.span A (Set.range fun e : Fin d → Fin 2 ↦ t.groupImage (binaryWord g e))
  have hneg (z : t.TraceAlgebra) : -z = z := by
    rw [← one_smul A z, ← neg_smul, CharTwo.neg_eq]
  have hinv (a : G) : t.groupImage a⁻¹ = t.groupImage a + t a • (1 : t.TraceAlgebra) := by
    simpa only [sub_eq_add_neg, hneg, add_comm] using eq_sub_of_add_eq' (hquad a)
  have hsq (i : Fin d) : ∃ a : A, f i * f i = 1 + a • f i := by
    refine ⟨t (g i), ?_⟩
    have h := congrArg (fun x ↦ t.groupImage (g i) * x) (hquad (g i))
    simp only [mul_add, ← map_mul t.groupImage, mul_inv_cancel, map_one, mul_smul_comm,
      mul_one] at h
    simpa only [f, Function.comp_apply, map_mul, sub_eq_add_neg, hneg, add_comm] using
      eq_sub_of_add_eq h
  have hswap (i j : Fin d) : ∃ a b c : A,
      f i * f j = f j * f i + (a • f j + b • f i + c • 1) := by
    refine ⟨t (g i), t (g j), t (g i * g j) + t (g i) * t (g j), ?_⟩
    simpa only [f, Function.comp_apply, sub_eq_add_neg, hneg, add_comm] using
      eq_sub_of_add_eq (hpol (g i) (g j))
  have hword (l : List (Fin d)) : wordValue f l ∈ S :=
    positive_words_mem f S (fun e ↦ map_binaryWord t.groupImage g e ▸ Submodule.subset_span
      (Set.mem_range_self e)) hsq hswap l
  -- The algebra generated by the letters is spanned by positive words.
  let C : Subalgebra A t.TraceAlgebra := Algebra.adjoin A (Set.range f)
  have hCS : C.toSubmodule ≤ S := by
    change (Algebra.adjoin A (Set.range f)).toSubmodule ≤ S
    rw [Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro x hx
    change x ∈ Submonoid.closure (Set.range f) at hx
    have hw : ∃ l, wordValue f l = x := by
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact ⟨[i], by simp [wordValue]⟩
      | one => exact ⟨[], rfl⟩
      | mul y z _ _ hy hz =>
        obtain ⟨l, rfl⟩ := hy
        obtain ⟨r, rfl⟩ := hz
        exact ⟨l ++ r, wordValue_append f l r⟩
    obtain ⟨l, rfl⟩ := hw
    exact hword l
  have hgenC (i : Fin d) : t.groupImage (g i) ∈ C := Algebra.subset_adjoin (Set.mem_range_self i)
  have hgroup (w : G) : t.groupImage w ∈ C := by
    have hw : w ∈ Subgroup.closure (Set.range g) := hgen ▸ Subgroup.mem_top w
    refine Subgroup.closure_induction'' ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      exact hgenC i
    · rintro _ ⟨i, rfl⟩
      rw [hinv]
      exact C.add_mem (hgenC i) (C.toSubmodule.smul_mem _ C.one_mem)
    · rw [map_one]
      exact C.one_mem
    · intro a b _ _ ha hb
      rw [map_mul]
      exact C.mul_mem ha hb
  change S = ⊤
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := A) t.traceRadical x
  let q := Ideal.Quotient.mkₐ A t.traceRadical
  change q y ∈ S
  induction y using MonoidAlgebra.induction_on with
  | of w => exact hCS (hgroup w)
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | smul r a ha => rw [map_smul]; exact S.smul_mem r ha

/-- Squarefree ordered words span the trace algebra and bound the number of trace
translates. Trivial translation stabilizer then bounds the group order in `prop:transfer`. -/
@[blueprint "lem_field_trace_translates"]
theorem trace_translates {G A : Type*} [Group G] [CommRing A] [Algebra (ZMod 2) A]
    [Finite A] (t : GroupTrace G A) (d : ℕ) (g : Fin d → G)
    (hgen : Subgroup.closure (Set.range g) = ⊤) :
    Submodule.span A (Set.range fun e : Fin d → Fin 2 =>
      t.groupImage (List.ofFn fun i => g i ^ (e i).val).prod) = ⊤ ∧
    Nat.card (Set.range fun w : G => fun v : G => t (w * v)) ≤ Nat.card A ^ (2 ^ d) ∧
    ((∀ w : G, (∀ v : G, t (w * v) = t v) → w = 1) →
      Finite G ∧ Nat.card G ≤ Nat.card A ^ (2 ^ d)) := by
  classical
  have hspan := trace_word_span t d g hgen
  let C := Fintype.linearCombination A (fun e : Fin d → Fin 2 ↦ t.groupImage (binaryWord g e))
  have hC : Function.Surjective C := by
    apply LinearMap.range_eq_top.mp
    dsimp only [C]
    rw [Fintype.range_linearCombination, hspan]
  let : Finite t.TraceAlgebra := Finite.of_surjective C hC
  have hcard : Nat.card t.TraceAlgebra ≤ Nat.card A ^ (2 ^ d) := by
    calc
      _ ≤ Nat.card ((Fin d → Fin 2) → A) := Nat.card_le_card_of_surjective C hC
      _ = _ := by rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
  -- Every translate comes from one element of the trace algebra, hence one coefficient tuple.
  let T (x : t.TraceAlgebra) (v : G) := t.quotientTrace (x * t.groupImage v)
  let tr (w v : G) := t (w * v)
  have hsub : Set.range tr ⊆ Set.range T := by
    rintro _ ⟨w, rfl⟩
    refine ⟨t.groupImage w, funext fun v ↦ ?_⟩
    change t.quotientTrace (t.groupImage w * t.groupImage v) = t (w * v)
    rw [← map_mul]
    change Finsupp.linearCombination A t.toFun (Finsupp.single (w * v) 1) = t (w * v)
    rw [Finsupp.linearCombination_single, one_smul]
  let emb := Set.inclusion hsub
  have hemb : Function.Injective emb := Set.inclusion_injective hsub
  let : Finite (Set.range tr) := Finite.of_injective emb hemb
  have hbound : Nat.card (Set.range tr) ≤ Nat.card A ^ (2 ^ d) :=
    (Nat.card_le_card_of_injective emb hemb).trans ((Finite.card_range_le T).trans hcard)
  refine ⟨hspan, hbound, fun hstab ↦ ?_⟩
  let ι := Set.rangeFactorization tr
  have hι : Function.Injective ι := by
    intro w w' hw
    have htr : tr w = tr w' := congrArg Subtype.val hw
    have hww : w * w'⁻¹ = 1 := hstab _ fun v ↦ by
      simpa only [tr, mul_assoc, mul_inv_cancel_left] using congrFun htr (w'⁻¹ * v)
    exact mul_inv_eq_one.mp hww
  exact ⟨Finite.of_injective ι hι, (Nat.card_le_card_of_injective ι hι).trans hbound⟩

end PartitionParityEtaPowers.Trace
