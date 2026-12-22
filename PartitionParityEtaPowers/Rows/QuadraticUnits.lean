/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring

/-! # Generators in a bounded archimedean box -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open NumberField NumberField.InfinitePlace
open scoped NumberField

private theorem complexification_isReal {E : Type*} [Field E] (σ : E →+* ℝ) :
    ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ) := by
  apply ComplexEmbedding.isReal_iff.mpr
  ext x
  simp

/-- In unit rank one, every unit is a torsion unit times a power of a fixed nontorsion unit.
Used in `eq:forced`. -/
private theorem exists_fundamental_unit_of_rank_one (E : Type*) [Field E] [NumberField E]
    (h : Units.rank E = 1) :
    ∃ ε : (𝓞 E)ˣ, ε ∉ Units.torsion E ∧
      ∀ u : (𝓞 E)ˣ, ∃ (ζ : Units.torsion E) (m : ℤ), u = ζ.val * ε ^ m := by
  classical
  let i : Fin (Units.rank E) := ⟨0, by omega⟩
  have hi : (Finset.univ : Finset (Fin (Units.rank E))) = {i} := by
    ext j
    have hj : j = i := Fin.ext (show (j : ℕ) = 0 by have := j.isLt; omega)
    simp [hj]
  let ε := Units.fundSystem E i
  refine ⟨ε, ?_, ?_⟩
  · intro ht
    obtain ⟨p, _, hu⟩ := Units.exist_unique_eq_mul_prod E ε
    have h₀ := hu (⟨ε, ht⟩, fun _ => 0) (by simp [hi])
    have h₁ := hu (1, fun _ => 1) (by simp [hi, ε])
    have hm := congrArg (fun q : Units.torsion E × (Fin (Units.rank E) → ℤ) => q.2 i)
      (h₀.trans h₁.symm)
    norm_num at hm
  · intro u
    obtain ⟨⟨ζ, e⟩, hu, _⟩ := Units.exist_unique_eq_mul_prod E u
    exact ⟨ζ, e i, by simpa [hi, ε] using hu⟩

private theorem log_box_bounds {a b W : ℝ} (hW : 0 < W) (ha : 0 ≤ a)
    (hab : 1 ≤ a * b) (haW : a ≤ W) (hbW : b ≤ W) :
    -Real.log W ≤ Real.log a ∧ Real.log a ≤ Real.log W := by
  have hlo : W⁻¹ ≤ a := by
    rw [← one_div, div_le_iff₀ hW]
    exact hab.trans (mul_le_mul_of_nonneg_left hbW ha)
  have hpos : 0 < W⁻¹ := inv_pos.mpr hW
  exact ⟨by simpa only [Real.log_inv] using Real.log_le_log hpos hlo,
    Real.log_le_log (hpos.trans_le hlo) haW⟩

/-- In a real quadratic field a fixed nonzero ideal has only logarithmically many
generators in a box in the two real embeddings (`prop:alternative`). -/
@[blueprint "lem_rows_quadratic_units"]
theorem generators_in_real_box_le (E : Type*) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = 2) (σ₁ σ₂ : E →+* ℝ) (hne : σ₁ ≠ σ₂) :
    ∃ C > (0 : ℝ), ∀ I : Ideal (NumberField.RingOfIntegers E), I ≠ ⊥ → ∀ W ≥ (2 : ℝ),
      let S := {z : NumberField.RingOfIntegers E | Ideal.span {z} = I ∧
        |σ₁ (z : E)| ≤ W ∧ |σ₂ (z : E)| ≤ W}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (1 + Real.log W) := by
  classical
  -- The two embeddings account for all archimedean places, with multiplicity one.
  let w₁ := mk (Complex.ofRealHom.comp σ₁)
  let w₂ := mk (Complex.ofRealHom.comp σ₂)
  have w₁real : w₁.IsReal := isReal_mk_iff.mpr (complexification_isReal σ₁)
  have w₂real : w₂.IsReal := isReal_mk_iff.mpr (complexification_isReal σ₂)
  have hwne : w₁ ≠ w₂ := by
    intro heq
    have he := mk_eq_iff.mp heq
    rw [ComplexEmbedding.isReal_iff.mp (complexification_isReal σ₁), or_self] at he
    apply hne
    exact RingHom.ext fun x => Complex.ofReal_injective (DFunLike.congr_fun he x)
  have hcard : Fintype.card (InfinitePlace E) = 2 := by
    have hlow : 2 ≤ Fintype.card (InfinitePlace E) := by
      simpa [hwne] using Finset.card_le_univ ({w₁, w₂} : Finset (InfinitePlace E))
    have hcount := card_eq_nrRealPlaces_add_nrComplexPlaces E
    have hdeg := card_add_two_mul_card_eq_rank E
    omega
  have huniv : (Finset.univ : Finset (InfinitePlace E)) = {w₁, w₂} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard, hwne])).symm
  have hnorm (x : E) : w₁ x * w₂ x = |(Algebra.norm ℚ x : ℝ)| := by
    simpa only [huniv, Finset.prod_pair hwne, w₁real.mult_eq_one, w₂real.mult_eq_one, pow_one,
      Rat.cast_abs] using prod_eq_abs_norm x
  have hw (σ : E →+* ℝ) (x : E) : mk (Complex.ofRealHom.comp σ) x = |σ x| := by
    rw [InfinitePlace.apply, RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
      Real.norm_eq_abs]
  obtain ⟨ε, hε, hgen⟩ := exists_fundamental_unit_of_rank_one E (by simp [Units.rank, hcard])
  have hsign (u : (𝓞 E)ˣ) (hu : w₁ (u : E) = 1) : u = 1 ∨ u = -1 := by
    rw [show w₁ (u : E) = |σ₁ (u : E)| from hw σ₁ u] at hu
    have hinj := σ₁.injective.comp (Units.coe_injective E)
    rcases eq_or_eq_neg_of_abs_eq hu with hu | hu
    · exact Or.inl (hinj (by simpa using hu))
    · exact Or.inr (hinj (by simpa using hu))
  have hεpos : 0 < w₁ (ε : E) := Units.pos_at_place ε w₁
  have hεne : w₁ (ε : E) ≠ 1 := by
    intro hu
    apply hε
    rcases hsign ε hu with rfl | rfl
    · exact Subgroup.one_mem _
    · exact neg_one_mem_torsion
  let c := |Real.log (w₁ (ε : E))|
  have hc : 0 < c := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεpos hεne)
  have hC : 0 < 2 * (1 + 4 / c) := by positivity
  refine ⟨2 * (1 + 4 / c), hC, ?_⟩
  intro I hI W hW S
  have hWpos : 0 < W := by linarith
  have hlogW : 0 ≤ Real.log W := Real.log_nonneg (by linarith)
  by_cases hS : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    simp [mul_nonneg hC.le (show 0 ≤ 1 + Real.log W by linarith)]
  obtain ⟨z₀, hz₀⟩ := hS
  have hzne (z : 𝓞 E) (hz : z ∈ S) : z ≠ 0 :=
    fun h => hI (hz.1.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  -- The integer norm bounds each absolute value away from zero inside the box.
  have hlog (z : 𝓞 E) (hz : z ∈ S) :
      -Real.log W ≤ Real.log (w₁ (z : E)) ∧ Real.log (w₁ (z : E)) ≤ Real.log W := by
    have hz' : Ideal.span {z} = I ∧ |σ₁ (z : E)| ≤ W ∧ |σ₂ (z : E)| ≤ W := hz
    have hone : 1 ≤ w₁ (z : E) * w₂ (z : E) := by
      rw [hnorm, ← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Int.cast_one]
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr (hzne z hz))
    exact log_box_bounds hWpos (apply_nonneg w₁ _) hone
      (by simpa only [w₁, hw] using hz'.2.1) (by simpa only [w₂, hw] using hz'.2.2)
  -- Each generator comes from the chosen generator by a sign and an exponent in [-M, M].
  let B := 2 * Real.log W / c
  let M : ℤ := ⌊B⌋
  have hM : 0 ≤ M := Int.floor_nonneg.mpr (by dsimp [B]; positivity)
  let T : Finset ((𝓞 E)ˣ × ℤ) := {1, -1} ×ˢ Finset.Icc (-M) M
  let f (p : (𝓞 E)ˣ × ℤ) : 𝓞 E := z₀ * (↑(p.1 * ε ^ p.2) : 𝓞 E)
  have hsub : S ⊆ (T.image f : Set (𝓞 E)) := by
    intro z hz
    have hassoc : Associated z₀ z := Ideal.span_singleton_eq_span_singleton.mp
      (hz₀.1.trans hz.1.symm)
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨ζ, m, rfl⟩ := hgen u
    have hζ := (Units.mem_torsion E).mp ζ.property w₁
    have hzmul : w₁ (z : E) = w₁ (z₀ : E) * w₁ (ε : E) ^ m := by
      change w₁ (algebraMap (𝓞 E) E z) = _
      rw [← hu, map_mul, map_mul, Units.coe_mul, map_mul, hζ, one_mul, Units.coe_zpow, map_zpow₀]
    have hlogmul : Real.log (w₁ (z : E)) =
        Real.log (w₁ (z₀ : E)) + (m : ℝ) * Real.log (w₁ (ε : E)) := by
      have hwz₀ne : w₁ (z₀ : E) ≠ 0 :=
        (pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (hzne z₀ hz₀))).ne'
      rw [hzmul, Real.log_mul hwz₀ne (zpow_ne_zero _ hεpos.ne'), Real.log_zpow]
    have hm : |(m : ℝ)| ≤ B := by
      have hdiff : Real.log (w₁ (z : E)) - Real.log (w₁ (z₀ : E)) =
          (m : ℝ) * Real.log (w₁ (ε : E)) := by linarith only [hlogmul]
      apply (le_div_iff₀ hc).mpr
      rw [← abs_mul, ← hdiff]
      obtain ⟨hzlow, hzup⟩ := hlog z hz
      obtain ⟨hz₀low, hz₀up⟩ := hlog z₀ hz₀
      exact abs_le.mpr ⟨by linarith only [hzlow, hz₀up], by linarith only [hzup, hz₀low]⟩
    have hm₁ : m ≤ M := Int.le_floor.mpr ((abs_le.mp hm).2)
    have hm₂ : -m ≤ M := Int.le_floor.mpr (by rw [Int.cast_neg]; linarith [(abs_le.mp hm).1])
    exact Finset.mem_image.mpr ⟨(ζ.val, m), Finset.mem_product.mpr
      ⟨by simpa using hsign ζ.val hζ, Finset.mem_Icc.mpr ⟨by omega, hm₁⟩⟩, hu⟩
  have hf := (T.image f).finite_toSet
  refine ⟨hf.subset hsub, ?_⟩
  have hsize : S.ncard ≤ T.card := (Set.ncard_le_ncard hsub hf).trans (by
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le)
  have hMcard : ((Finset.Icc (-M) M).card : ℝ) ≤ 2 * B + 1 := by
    have heq := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
    have heq' : ((Finset.Icc (-M) M).card : ℝ) = (M : ℝ) + 1 - (-(M : ℝ)) := by
      exact_mod_cast heq
    linarith [Int.floor_le B]
  calc
    (S.ncard : ℝ) ≤ T.card := by exact_mod_cast hsize
    _ ≤ 2 * ((Finset.Icc (-M) M).card : ℝ) := by
      simp only [T, Finset.card_product, Nat.cast_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_two
    _ ≤ 2 * (2 * B + 1) := mul_le_mul_of_nonneg_left hMcard zero_le_two
    _ ≤ 2 * (1 + 4 / c) * (1 + Real.log W) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      calc
        2 * B + 1 = 1 + (4 / c) * Real.log W := by dsimp [B]; ring
        _ ≤ (1 + 4 / c) * (1 + Real.log W) := by linarith [show 0 ≤ 4 / c by positivity]

end PartitionParityEtaPowers.Rows
