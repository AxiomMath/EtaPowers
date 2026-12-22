/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Prod
import PartitionParityEtaPowers.Reduction.ComparisonGrade

/-! # Multiplicative convolution of comparisons -/

public section

namespace PartitionParityEtaPowers

/-- Values taken an odd number of times by a map on a finite type. Used in `lem:dom`. -/
private def oddImage {α : Type*} [Fintype α] (p : α → ℕ) : Finset ℕ :=
  (Finset.univ.image p).filter fun m ↦ ((Finset.univ.filter (fun x ↦ p x = m)).card : ZMod 2) ≠ 0

private theorem exists_of_mem_oddImage {α : Type*} [Fintype α] {p : α → ℕ} {m : ℕ}
    (hm : m ∈ oddImage p) : ∃ x, p x = m := by
  have h := (Finset.mem_filter.mp hm).1
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
  exact ⟨x, hx⟩

private theorem mem_oddImage_of_unique {α : Type*} [Fintype α] (p : α → ℕ) (x : α)
    (h : ∀ y, p y = p x → y = x) : p x ∈ oddImage p := by
  have hfiber : (Finset.univ.filter fun y ↦ p y = p x) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨h y, fun hy ↦ congrArg p hy⟩
  rw [oddImage, Finset.mem_filter, hfiber]
  exact ⟨Finset.mem_image_of_mem p (Finset.mem_univ x), by simp⟩

/-- Over `ZMod 2`, summing along a finite map keeps just its odd fibers. Used in `lem:dom`. -/
private theorem sum_oddImage {α : Type*} [Fintype α] (p : α → ℕ) (f : ℕ → ZMod 2) :
    ∑ m ∈ oddImage p, f m = ∑ x, f (p x) := by
  rw [oddImage, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to'
    (fun x hx ↦ Finset.mem_image_of_mem p hx) f]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul']
  by_cases h : ((Finset.univ.filter (fun x ↦ p x = m)).card : ZMod 2) ≠ 0
  · rw [ite_eq_left h, ZMod.natCast_eq_one_iff_odd.mpr (ZMod.natCast_ne_zero_iff_odd.mp h), mul_one]
  · rw [ite_eq_right h, not_not.mp h, mul_zero]

/-- One comparison expands into finitely many dilates of each family member (`lem:dom`). -/
@[blueprint "lem_family_product"]
theorem exists_comparison_expanding_family {d : ℕ} (Cs : Fin (d + 1) → ComparisonData) :
    ∃ C : ComparisonData,
      ((∀ i, HasCommonSquarefreePart (Cs i).F) → HasCommonSquarefreePart C.F) ∧
      ∀ i, ∃ V : Finset ℕ,
      (∀ v ∈ V, 0 < v ∧ v * C.g ≡ (Cs i).g [MOD 24]) ∧
        ∀ t : ℤ, delta C.F t = ∑ v ∈ V, delta (Cs i).F (v * t) := by
  let g (j : Fin (d + 1)) := (Cs j).g
  let G := ∏ j, g j
  let p (x : ∀ j, ↥(Cs j).F) : ℕ := ∏ j, (x j : ℕ)
  have hpos (j : Fin (d + 1)) (m : (Cs j).F) : 0 < (m : ℕ) := ((Cs j).valid m m.property).1
  have hgrade (j : Fin (d + 1)) (m : (Cs j).F) : (m : ℕ) ≡ g j [MOD 24] :=
    ((Cs j).valid m m.property).2
  -- The tuple of coordinatewise maxima is the only tuple with its product.
  let a : ∀ j, ↥(Cs j).F := fun j ↦ ⟨_, Finset.max'_mem _ (Cs j).nonempty⟩
  have hunique (x : ∀ j, ↥(Cs j).F) (hx : p x = p a) : x = a := by
    funext j
    apply Subtype.ext
    have hle (k : Fin (d + 1)) : (x k : ℕ) ≤ (a k : ℕ) :=
      Finset.le_max' _ _ (x k).property
    by_contra hj
    exact (ne_of_lt (Finset.prod_lt_prod₀ (fun k _ ↦ hpos k (x k)) (fun k _ ↦ hle k)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hj⟩)) hx
  refine ⟨⟨G, oddImage p, Nat.Coprime.prod_left (fun j _ ↦ (Cs j).unit_grade),
    ⟨p a, mem_oddImage_of_unique p a hunique⟩, ?_⟩, ?_, ?_⟩
  · intro m hm
    obtain ⟨x, rfl⟩ := exists_of_mem_oddImage hm
    exact ⟨Finset.prod_pos (fun j _ ↦ hpos j (x j)), Nat.ModEq.prod (fun j _ ↦ hgrade j (x j))⟩
  · -- A product of members of square classes lies in the product of the classes.
    intro hCs m hm n hn
    obtain ⟨x, rfl⟩ := exists_of_mem_oddImage hm
    obtain ⟨y, rfl⟩ := exists_of_mem_oddImage hn
    choose α β hα hβ hαβ using fun j ↦ hCs j (x j) (x j).property (y j) (y j).property
    have key : ∀ f g : Fin (d + 1) → ℕ,
        (∏ j, f j) * (∏ j, g j) ^ 2 = ∏ j, (f j * g j ^ 2) := by
      intro f g
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
    refine ⟨∏ j, α j, ∏ j, β j, Finset.prod_pos (fun j _ ↦ hα j),
      Finset.prod_pos (fun j _ ↦ hβ j), ?_⟩
    change (∏ j, ((x j : ℕ))) * (∏ j, α j) ^ 2 = (∏ j, ((y j : ℕ))) * (∏ j, β j) ^ 2
    calc (∏ j, ((x j : ℕ))) * (∏ j, α j) ^ 2 = ∏ j, ((x j : ℕ) * α j ^ 2) := key _ _
      _ = ∏ j, ((y j : ℕ) * β j ^ 2) := Finset.prod_congr rfl (fun j _ ↦ hαβ j)
      _ = _ := (key _ _).symm
  · intro i
    let q (y : ∀ j : {j // j ≠ i}, ↥(Cs j).F) : ℕ := ∏ j, (y j : ℕ)
    let H := ∏ j : {j // j ≠ i}, g j
    refine ⟨oddImage q, ?_, ?_⟩
    · intro v hv
      obtain ⟨y, rfl⟩ := exists_of_mem_oddImage hv
      have hq : q y ≡ H [MOD 24] := Nat.ModEq.prod (fun j _ ↦ hgrade j (y j))
      have hH : H.Coprime 6 := Nat.Coprime.prod_left (fun j _ ↦ (Cs j).unit_grade)
      have hG : G = g i * H := Fintype.prod_eq_mul_prod_subtype_ne g i
      change 0 < q y ∧ q y * G ≡ g i [MOD 24]
      refine ⟨Finset.prod_pos (fun j _ ↦ hpos j (y j)), ?_⟩
      calc
        q y * G ≡ H * G [MOD 24] := hq.mul_right G
        _ = g i * (H * H) := by rw [hG, mul_left_comm]
        _ ≡ g i [MOD 24] := by
          simpa only [mul_one] using (Reduction.mul_self_modEq_one hH).mul_left (g i)
    · intro t
      change (∑ m ∈ oddImage p, partCoeff ((m : ℤ) * t)) =
        ∑ v ∈ oddImage q, delta (Cs i).F ((v : ℤ) * t)
      rw [sum_oddImage, sum_oddImage]
      -- Split the full tuple into its coordinate at `i` and its remaining coordinates.
      let e := Equiv.piSplitAt i (fun j ↦ ↥(Cs j).F)
      let f (z : ↥(Cs i).F × (∀ j : {j // j ≠ i}, ↥(Cs j).F)) :=
        partCoeff ((z.1 : ℕ) * ((q z.2 : ℤ) * t))
      calc
        (∑ x, partCoeff ((p x : ℤ) * t)) = ∑ z, f z := by
          refine Fintype.sum_equiv e _ _ fun x ↦ ?_
          have hp : p x = (x i : ℕ) * q (fun j ↦ x j) :=
            Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ (x j : ℕ)) i
          simp only [f, e, Equiv.piSplitAt_apply, hp, Nat.cast_mul, mul_assoc]
        _ = ∑ y, delta (Cs i).F ((q y : ℤ) * t) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_finset_coe
            (fun m : ℕ ↦ partCoeff ((m : ℤ) * ((q y : ℤ) * t))) (Cs i).F

end PartitionParityEtaPowers
