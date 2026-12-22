/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Prod.Lex.Basic
import PartitionParityEtaPowers.Trace.Kernel.MonskyInterleave

/-! # Injectivity of the Hecke operator at seven on grade twenty-three -/

public section

namespace PartitionParityEtaPowers.Trace

open Inputs
open scoped BigOperators

private def monskyRank (a : ℕ × ℕ) : ℕ ×ₗ ℕ := toLex (a.1 + a.2, a.2)

private def monskyShift (a : ℕ × ℕ) : ℕ × ℕ := (a.1 - 1, a.2)

private theorem monskyRank_injective : Function.Injective monskyRank := by
  intro a b h
  have he : (a.1 + a.2, a.2) = (b.1 + b.2, b.2) := congrArg ofLex h
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext (by omega) h₂

/-- Decrementing positive first indices preserves strict order by height and then by second index.
Used in `lem:kerthirteen`. -/
private theorem monskyRank_shift_lt {a b : ℕ × ℕ} (ha : 0 < a.1) (hb : 0 < b.1)
    (h : monskyRank a < monskyRank b) :
    monskyRank (monskyShift a) < monskyRank (monskyShift b) := by
  simp only [monskyRank, Prod.Lex.toLex_lt_toLex, monskyShift] at h ⊢
  omega

/-- The grade-twenty-three injectivity of `T₇` used to compare the two kernels in
`lem:kerthirteen`. -/
@[blueprint "lem_trace_x_injective_grade23"]
theorem etaHecke_seven_injective_grade23 (hLeadingX : Inputs.EtaMonskyLeadingX) :
    Function.Injective ((etaHecke 7).domRestrict (etaGrade 23)) := by
  let M (a : ℕ × ℕ) := etaMonskyMonomial a.1 a.2
  let A := {a : ℕ × ℕ | a.1 % 2 = 1 ∧ a.2 % 2 = 1}
  have hgrade : etaGrade 23 = Submodule.span (ZMod 2) (M '' A) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      obtain ⟨a, ha, _⟩ := etaMonskyMonomial_basis.2.1 j (by omega)
      have hres := etaMonskyMonomial_basis.2.2.1 a.1 a.2
      rw [ha, hj] at hres
      refine Submodule.subset_span ⟨a, ?_, by simp only [M, etaMonskyMonomial, ha]⟩
      change a.1 % 2 = 1 ∧ a.2 % 2 = 1
      omega
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      change a.1 % 2 = 1 ∧ a.2 % 2 = 1 at ha
      have hres := etaMonskyMonomial_basis.2.2.1 a.1 a.2
      rw [ha.1, ha.2] at hres
      exact Submodule.subset_span ⟨⟨_, hres⟩, rfl⟩
  have hearlier (a : ℕ × ℕ) : etaEarlierMonomials a.1 a.2 =
      Submodule.span (ZMod 2) (M '' {b | monskyRank b < monskyRank a}) := by
    rw [etaEarlierMonomials]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨b, hb⟩, rfl⟩
      exact ⟨b, Prod.Lex.toLex_lt_toLex.mpr hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, Prod.Lex.toLex_lt_toLex.mp hb⟩, rfl⟩
  obtain ⟨B, hB⟩ := etaMonskyMonomial_basis.1
  have hLI : LinearIndependent (ZMod 2) M := by
    have he : M = etaW5.subtype ∘ B := (funext hB).symm
    rw [he]
    exact B.linearIndependent.map' etaW5.subtype (Submodule.ker_subtype _)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  have hzero : etaHecke 7 f.val = 0 := LinearMap.mem_ker.mp hf
  apply Subtype.ext
  change f.val = 0
  by_contra hne
  have hfgrade := (le_of_eq hgrade) f.property
  rw [Finsupp.mem_span_image_iff_linearCombination] at hfgrade
  obtain ⟨c, hcs, hc⟩ := hfgrade
  have hcne : c ≠ 0 := by
    intro h
    exact hne (by simpa [h] using hc.symm)
  have hpos (a : ℕ × ℕ) (ha : a ∈ c.support) : 0 < a.1 := by
    have hodd : a.1 % 2 = 1 ∧ a.2 % 2 = 1 := hcs ha
    omega
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image c.support monskyRank
    (Finsupp.support_nonempty_iff.mpr hcne)
  let q := monskyShift p
  let S := etaEarlierMonomials q.1 q.2
  have hlead (a : ℕ × ℕ) (ha : a ∈ c.support) :
      etaHecke 7 (M a) - M (monskyShift a) ∈
        etaEarlierMonomials (monskyShift a).1 (monskyShift a).2 := hLeadingX a.1 a.2 (hpos a ha)
  have hrest : ∑ a ∈ c.support.erase p, c a • etaHecke 7 (M a) ∈ S := by
    apply S.sum_mem
    intro a ha
    obtain ⟨hne', ham⟩ := Finset.mem_erase.mp ha
    have hlt := lt_of_le_of_ne (hmax a ham) (fun he ↦ hne' (monskyRank_injective he))
    have hshift : monskyRank (monskyShift a) < monskyRank q :=
      monskyRank_shift_lt (hpos a ham) (hpos p hp) hlt
    have hmono : etaEarlierMonomials (monskyShift a).1 (monskyShift a).2 ≤ S := by
      unfold S
      rw [hearlier (monskyShift a), hearlier q]
      exact Submodule.span_mono (Set.image_mono (fun _ hb ↦ lt_trans hb hshift))
    have hM : M (monskyShift a) ∈ S := by
      unfold S
      rw [hearlier]
      exact Submodule.subset_span ⟨monskyShift a, hshift, rfl⟩
    apply S.smul_mem (c a)
    simpa only [sub_add_cancel] using S.add_mem (hmono (hlead a ham)) hM
  have hp₁ : c p = 1 :=
    (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (Finsupp.mem_support_iff.mp hp)
  have himage : ∑ a ∈ c.support, c a • etaHecke 7 (M a) = 0 := by
    rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hzero
    simpa only [map_smul] using hzero
  rw [← Finset.sum_erase_add _ _ hp, hp₁, one_smul] at himage
  -- If the image were zero, even the leading monomial would belong to the earlier span.
  have hq := S.add_mem hrest (hlead p hp)
  rw [← add_sub_assoc, himage, zero_sub] at hq
  have hbad : M q ∈ S := by simpa only [neg_neg] using S.neg_mem hq
  unfold S at hbad
  rw [hearlier] at hbad
  have hnot : q ∉ {a | monskyRank a < monskyRank q} := lt_irrefl (monskyRank q)
  exact hLI.notMem_span_image hnot hbad

end PartitionParityEtaPowers.Trace
