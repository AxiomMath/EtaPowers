/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.End
public import Mathlib.Data.ZMod.Basic
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Span.Basic
import PartitionParityEtaPowers.Trace.Kernel.MonskyInterleave
import PartitionParityEtaPowers.Trace.Kernel.ThetaAnnihilation

/-! # The kernel line in the height filtration -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs

/-- In a basis adapted to the height spans, membership in the ambient span is equivalent to
vanishing of all coordinates at or above the cutoff. Used in `lem:kerthirteen`. -/
private lemma heightSpan_mem_iff_coord (B : Module.Basis (ℕ × ℕ) (ZMod 2) etaW5)
    {n : ℕ} (hspan : etaHeightSpan n = Submodule.span (ZMod 2)
      (Set.range fun a : {a : ℕ × ℕ // a.1 + a.2 < n} ↦ (B a.val).val)) (f : etaW5) :
    f.val ∈ etaHeightSpan n ↔ ∀ a : ℕ × ℕ, n ≤ a.1 + a.2 → B.repr f a = 0 := by
  let I : Set (ℕ × ℕ) := {a | a.1 + a.2 < n}
  let S := Submodule.span (ZMod 2) (B '' I)
  have hmap : S.map etaW5.subtype = etaHeightSpan n := by
    dsimp only [S]
    rw [hspan, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨B a, ⟨a, ha, rfl⟩, rfl⟩
  have hmem : f.val ∈ S.map etaW5.subtype ↔ f ∈ S := by
    constructor
    · rintro ⟨z, hz, hzf⟩
      exact (Subtype.ext hzf : z = f) ▸ hz
    · exact fun h ↦ ⟨f, h, rfl⟩
  rw [← hmap, hmem]
  dsimp only [S]
  rw [B.mem_span_image]
  constructor
  · intro h a ha
    exact Finsupp.notMem_support_iff.mp fun hn ↦ (Nat.not_lt_of_ge ha) (h hn)
  · intro h a ha
    exact Nat.lt_of_not_ge fun hge ↦ (Finsupp.mem_support_iff.mp ha) (h a hge)

/-- Commutation, the first-column leading term, and the kernel line on each height quotient
in the proof of `lem:kerthirteen`. -/
@[blueprint "lem_trace_monsky_graded_kernel"]
theorem etaMonsky_gradedKernel (hAdapted : EtaMonskyAdaptedBasis)
    (hLeadingX : EtaMonskyLeadingX) (hJacobi : EtaJacobiCube) :
    (∀ f ∈ etaW5, etaHecke 7 (etaHecke 13 f) = etaHecke 13 (etaHecke 7 f)) ∧
    (∀ n N : ℕ, n ≤ N →
      ((etaHecke 7) ^ (N - n)) (etaMonskyMonomial N 0) - etaMonskyMonomial n 0 ∈ etaHeightSpan n) ∧
    (∀ (n : ℕ) (f : EtaForm), f ∈ etaHeightSpan (n + 1) →
      (etaHecke 13 f ∈ etaHeightSpan (n - 1) ↔
        ∃! c : ZMod 2, f - c • etaMonskyMonomial n 0 ∈ etaHeightSpan n)) := by
  classical
  obtain ⟨m, _, hmX, hmY, hmspan⟩ := hAdapted
  obtain ⟨B, hB⟩ := etaMonskyMonomial_basis.1
  let X : Module.End (ZMod 2) etaW5 := m.constr (ZMod 2) fun (r, s) ↦
    if r = 0 then 0 else m (r - 1, s)
  let Y : Module.End (ZMod 2) etaW5 := m.constr (ZMod 2) fun (r, s) ↦
    if s = 0 then 0 else m (r, s - 1)
  have hX (r s : ℕ) : X (m (r, s)) = if r = 0 then 0 else m (r - 1, s) :=
    m.constr_basis _ _ _
  have hY (r s : ℕ) : Y (m (r, s)) = if s = 0 then 0 else m (r, s - 1) :=
    m.constr_basis _ _ _
  have hx (f : etaW5) : (X f).val = etaHecke 7 f.val := by
    have heq : etaW5.subtype.comp X = (etaHecke 7).comp etaW5.subtype := by
      apply m.ext
      rintro ⟨r, s⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hX, hmX]
      split <;> rfl
    exact LinearMap.congr_fun heq f
  have hy (f : etaW5) : (Y f).val = etaHecke 13 f.val := by
    have heq : etaW5.subtype.comp Y = (etaHecke 13).comp etaW5.subtype := by
      apply m.ext
      rintro ⟨r, s⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hY, hmY]
      split <;> rfl
    exact LinearMap.congr_fun heq f
  have hcomm : Commute X Y := by
    change X * Y = Y * X
    apply m.ext
    rintro ⟨r, s⟩
    cases r <;> cases s <;> simp [mul_apply_eq_comp, hX, hY]
  have hxpow (k : ℕ) (f : etaW5) : ((X ^ k) f).val = (etaHecke 7 ^ k) f.val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hx, ih]
  have hxlower (n : ℕ) : etaHeightSpan (n + 1) ≤ (etaHeightSpan n).comap (etaHecke 7) := by
    rw [hmspan (n + 1)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨⟨r, s⟩, hrs⟩, rfl⟩
    change r + s < n + 1 at hrs
    change etaHecke 7 (m (r, s)).val ∈ etaHeightSpan n
    cases r with
    | zero => simp [hmX]
    | succ r =>
      rw [hmX, ite_eq_right (Nat.succ_ne_zero r), Nat.succ_sub_one, hmspan]
      exact Submodule.subset_span ⟨⟨(r, s), by change r + s < n; omega⟩, rfl⟩
  have hlead (n : ℕ) : etaHecke 7 (etaMonskyMonomial (n + 1) 0) -
      etaMonskyMonomial n 0 ∈ etaHeightSpan n := by
    have h := hLeadingX (n + 1) 0 (by omega)
    rw [Nat.add_sub_cancel] at h
    refine (show etaEarlierMonomials n 0 ≤ etaHeightSpan n from Submodule.span_mono ?_) h
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    change a.1 + a.2 < n + 0 ∨ (a.1 + a.2 = n + 0 ∧ a.2 < 0) at ha
    exact ⟨⟨a, by omega⟩, rfl⟩
  have hfirstAux (k n : ℕ) : (etaHecke 7 ^ k) (etaMonskyMonomial (n + k) 0) -
      etaMonskyMonomial n 0 ∈ etaHeightSpan n := by
    induction k generalizing n with
    | zero => simp
    | succ k ih =>
      have h := hxlower n (ih (n + 1))
      change etaHecke 7 ((etaHecke 7 ^ k) (etaMonskyMonomial (n + 1 + k) 0) -
        etaMonskyMonomial (n + 1) 0) ∈ etaHeightSpan n at h
      rw [map_sub] at h
      have h' := (etaHeightSpan n).add_mem h (hlead n)
      rw [sub_add_sub_cancel, show n + 1 + k = n + k.succ by omega] at h'
      rwa [pow_succ', mul_apply_eq_comp]
  have hfirst (n N : ℕ) (hnN : n ≤ N) : (etaHecke 7 ^ (N - n)) (etaMonskyMonomial N 0) -
      etaMonskyMonomial n 0 ∈ etaHeightSpan n := by
    simpa only [Nat.add_sub_of_le hnN] using hfirstAux (N - n) n
  refine ⟨?_, hfirst, ?_⟩
  · intro f hf
    let z : etaW5 := ⟨f, hf⟩
    have hz := congrArg (fun L : Module.End (ZMod 2) etaW5 ↦ (L z).val) hcomm.eq
    simpa [mul_apply_eq_comp, hx, hy, z] using hz
  -- The second shift sends each coordinate with positive second index to a unique
  -- coordinate one height lower. This also covers the boundary at height zero.
  have hycoord (f : etaW5) (r s : ℕ) : m.repr (Y f) (r, s) = m.repr f (r, s + 1) := by
    have heq : (m.coord (r, s)).comp Y = m.coord (r, s + 1) := by
      apply m.ext
      rintro ⟨u, v⟩
      cases v <;> simp [hY, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Prod.mk.injEq]
    exact LinearMap.congr_fun heq f
  have hmheight (n : ℕ) (f : etaW5) := heightSpan_mem_iff_coord m (hmspan n) f
  have hBspan (n : ℕ) : etaHeightSpan n = Submodule.span (ZMod 2)
      (Set.range fun a : {a : ℕ × ℕ // a.1 + a.2 < n} ↦ (B a.val).val) := by
    simp only [etaHeightSpan, hB]
  have hyker (n : ℕ) (f : etaW5) (hf : f.val ∈ etaHeightSpan (n + 1)) :
      (Y f).val ∈ etaHeightSpan (n - 1) ↔
        ∀ r s : ℕ, r + s = n → 0 < s → m.repr f (r, s) = 0 := by
    rw [hmheight]
    constructor
    · intro h r s hrs hs
      cases s with
      | zero => omega
      | succ s =>
        rw [← hycoord f r s]
        exact h (r, s) (by change n - 1 ≤ r + s; omega)
    · rintro h ⟨r, s⟩ hrs
      change n - 1 ≤ r + s at hrs
      rw [hycoord]
      by_cases heq : r + (s + 1) = n
      · exact h r (s + 1) heq (by omega)
      · exact (hmheight (n + 1) f).mp hf (r, s + 1) (by change n + 1 ≤ r + (s + 1); omega)
  intro n f hf
  have hspanW : etaHeightSpan (n + 1) ≤ etaW5 := by
    rw [hmspan]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact (m a.val).property
  let z : etaW5 := ⟨f, hspanW hf⟩
  let M := B (n, 0)
  have hMmem : M.val ∈ etaHeightSpan (n + 1) := by
    rw [hBspan]
    exact Submodule.subset_span ⟨⟨(n, 0), by simp⟩, rfl⟩
  have hMnot : M.val ∉ etaHeightSpan n := by
    intro h
    have hzero := (heightSpan_mem_iff_coord B (hBspan n) M).mp h (n, 0) (by simp)
    simp [M] at hzero
  -- Shift a theta monomial that is killed by `Y` down to the desired height.
  let b := Nat.size n
  let N := 2 ^ b - 1
  have hnN : n ≤ N := by
    have h := Nat.lt_size_self n
    dsimp only [N, b]
    omega
  let v := (X ^ (N - n)) (B (N, 0))
  have hYB : Y (B (N, 0)) = 0 := by
    apply Subtype.ext
    rw [hy, hB]
    exact (etaHecke_monskyMonomial_twoPow_sub_one_eq_zero hJacobi).2 b
  have hYv : Y v = 0 := by
    change (Y * X ^ (N - n)) (B (N, 0)) = 0
    rw [(hcomm.pow_left (N - n)).eq.symm, mul_apply_eq_comp, hYB, map_zero]
  have hvM : (v - M).val ∈ etaHeightSpan n := by
    change ((X ^ (N - n)) (B (N, 0))).val - (B (n, 0)).val ∈ _
    rw [hxpow, hB, hB]
    exact hfirst n N hnN
  have hMoff (r s : ℕ) (hrs : r + s = n) (hs : 0 < s) : m.repr M (r, s) = 0 := by
    have hv : m.repr v (r, s) = 0 := by
      cases s with
      | zero => omega
      | succ s => rw [← hycoord v r s, hYv, map_zero, Finsupp.zero_apply]
    have hd := (hmheight n (v - M)).mp hvM (r, s) (by simp [hrs])
    simpa [map_sub, Finsupp.sub_apply, hv] using hd
  have hMtop : m.repr M (n, 0) = 1 := by
    have hne : m.repr M (n, 0) ≠ 0 := by
      intro hz
      apply hMnot
      apply (hmheight n M).mpr
      rintro ⟨r, s⟩ hrs
      change n ≤ r + s at hrs
      by_cases heq : r + s = n
      · by_cases hs : s = 0
        · subst s
          have hr : r = n := by omega
          simpa [hr] using hz
        · exact hMoff r s heq (by omega)
      · exact (hmheight (n + 1) M).mp hMmem (r, s) (by change n + 1 ≤ r + s; omega)
    exact (show ∀ c : ZMod 2, c ≠ 0 → c = 1 by decide) _ hne
  have hMval : M.val = etaMonskyMonomial n 0 := hB (n, 0)
  rw [← hMval]
  change etaHecke 13 z.val ∈ etaHeightSpan (n - 1) ↔
    ∃! c : ZMod 2, (z - c • M).val ∈ etaHeightSpan n
  rw [← hy, hyker n z hf]
  have hsub (c : ZMod 2) (a : ℕ × ℕ) :
      m.repr (z - c • M) a = m.repr z a - c * m.repr M a := by
    simp [map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro hz
    refine ⟨m.repr z (n, 0), ?_, ?_⟩
    · apply (hmheight n _).mpr
      rintro ⟨r, s⟩ hrs
      change n ≤ r + s at hrs
      rw [hsub]
      by_cases heq : r + s = n
      · by_cases hs : s = 0
        · subst s
          have hr : r = n := by omega
          simp [hr, hMtop]
        · rw [hz r s heq (by omega), hMoff r s heq (by omega), mul_zero, sub_zero]
      · have hh : n + 1 ≤ r + s := by omega
        rw [(hmheight (n + 1) z).mp hf _ hh, (hmheight (n + 1) M).mp hMmem _ hh,
          mul_zero, sub_zero]
    · intro c hc
      have h := (hmheight n (z - c • M)).mp hc (n, 0) (by simp)
      rw [hsub, hMtop, mul_one, sub_eq_zero] at h
      exact h.symm
  · rintro ⟨c, hc, _⟩ r s hrs hs
    have h := (hmheight n (z - c • M)).mp hc (r, s) (by simp [hrs])
    simpa [hsub, hMoff r s hrs hs] using h

end PartitionParityEtaPowers.Trace
