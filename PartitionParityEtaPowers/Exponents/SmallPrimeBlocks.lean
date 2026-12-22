/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.NumberTheory.Mertens

/-! # Small-prime truncation with controlled remainder moduli -/

public section

open Filter Finset
open scoped BigOperators Topology

noncomputable section

namespace PartitionParityEtaPowers.Exponents

/-! ## Finite inclusion–exclusion and its block polynomials -/

private def block (b : ℕ → ℕ) (P : Finset ℕ) (i : ℕ) : Finset ℕ :=
  P.filter (fun p ↦ b p = i)

private def mono (s : Finset ℕ) (x : ℕ → ℝ) : ℝ := ∏ p ∈ s, x p

private def upperCoef (r : ℕ) (s : Finset ℕ) : ℝ :=
  if s.card ≤ r then (-1 : ℝ) ^ s.card else 0

private def gapCoef (r : ℕ) (s : Finset ℕ) : ℝ :=
  if s.card = r + 1 then 1 else 0

private def eval (P : Finset ℕ) (a : Finset ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ s ∈ P.powerset, a s * mono s x

private theorem upper_zero (P : Finset ℕ) (x : ℕ → ℝ) : eval P (upperCoef 0) x = 1 := by
  classical
  unfold eval
  rw [sum_eq_single ∅]
  · simp [upperCoef, mono]
  · intro s _ hs
    simp [upperCoef, hs]
  · simp

private theorem upper_succ_insert (P : Finset ℕ) (a r : ℕ) (ha : a ∉ P) (x : ℕ → ℝ) :
    eval (insert a P) (upperCoef (r + 1)) x =
      eval P (upperCoef (r + 1)) x - x a * eval P (upperCoef r) x := by
  classical
  unfold eval
  rw [sum_powerset_insert ha, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro s hs
  have has : a ∉ s := fun h ↦ ha (mem_powerset.mp hs h)
  simp only [upperCoef, card_insert_of_notMem has, Nat.add_le_add_iff_right, mono, prod_insert has]
  split_ifs <;> simp [pow_succ, mul_left_comm]

/-- The sign of the error alternates with the last retained inclusion–exclusion degree.
Used in `eq:mean-small`. -/
private theorem truncation_sign (P : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ p ∈ P, x p ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    0 ≤ (-1 : ℝ) ^ r * (eval P (upperCoef r) x - mono P (fun p ↦ 1 - x p)) := by
  classical
  induction P using Finset.induction_on generalizing r with
  | empty => simp [eval, upperCoef, mono]
  | @insert a P ha ih =>
    have hP : ∀ p ∈ P, x p ∈ Set.Icc (0 : ℝ) 1 := fun p hp ↦ hx p (mem_insert_of_mem hp)
    cases r with
    | zero =>
      simp only [pow_zero, upper_zero, one_mul, sub_nonneg, mono]
      exact prod_le_one₀ (fun p hp ↦ sub_nonneg.mpr (hx p hp).2)
        (fun p hp ↦ sub_le_self _ (hx p hp).1)
    | succ r =>
      rw [upper_succ_insert P a r ha]
      simp only [mono, prod_insert ha] at ⊢
      have h := ih hP (r + 1)
      have h' := mul_nonneg (hx a (mem_insert_self a P)).1 (ih hP r)
      convert add_nonneg h h' using 1
      simp only [mono, pow_succ]
      ring

private theorem truncation_gap (P : Finset ℕ) (x : ℕ → ℝ) (d : ℕ) :
    eval P (upperCoef (2 * d)) x - eval P (upperCoef (2 * d + 1)) x =
      eval P (gapCoef (2 * d)) x := by
  unfold eval
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  unfold upperCoef gapCoef
  by_cases h : s.card = 2 * d + 1
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega), h, pow_succ, pow_mul]
    norm_num
  · by_cases h' : s.card ≤ 2 * d
    · simp [h, h', show s.card ≤ 2 * d + 1 by omega]
    · simp [h, h', show ¬ s.card ≤ 2 * d + 1 by omega]

private theorem truncation_bounds (P : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ p ∈ P, x p ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    0 ≤ eval P (upperCoef (2 * d)) x - mono P (fun p ↦ 1 - x p) ∧
      eval P (upperCoef (2 * d)) x - mono P (fun p ↦ 1 - x p) ≤ eval P (gapCoef (2 * d)) x := by
  have hu := truncation_sign P x hx (2 * d)
  have hl := truncation_sign P x hx (2 * d + 1)
  norm_num [pow_succ, pow_mul] at hu hl
  rw [← truncation_gap]
  exact ⟨sub_nonneg.mpr hu, by linarith⟩

/-- Partitioning a subset by its prime blocks is a bijection with tuples of block subsets.
Used in `eq:mean-small`. -/
private theorem sum_block_choices (I P : Finset ℕ) (b : ℕ → ℕ) (hb : ∀ p ∈ P, b p ∈ I)
    (f : ℕ → Finset ℕ → ℝ) :
    (∏ i ∈ I, ∑ s ∈ (block b P i).powerset, f i s) =
      ∑ t ∈ P.powerset, ∏ i ∈ I, f i (block b t i) := by
  classical
  have pick (s : ∀ i ∈ I, Finset ℕ) (hs : s ∈ I.pi (fun i ↦ (block b P i).powerset))
      (i : {i // i ∈ I}) :
      block b (I.attach.biUnion (fun j ↦ s j j.property)) i = s i i.property := by
    ext p
    simp only [block, mem_filter, mem_biUnion, mem_attach, true_and]
    constructor
    · rintro ⟨⟨j, hp⟩, hi⟩
      have hj := (mem_filter.mp ((mem_powerset.mp (Finset.mem_pi.mp hs j j.property)) hp)).2
      have eq : (j : ℕ) = i := hj.symm.trans hi
      rwa [Subtype.ext eq] at hp
    · intro hp
      exact ⟨⟨i, hp⟩, (mem_filter.mp ((mem_powerset.mp (Finset.mem_pi.mp hs i i.property)) hp)).2⟩
  rw [prod_sum]
  refine sum_bij' (fun s _ ↦ I.attach.biUnion (fun i ↦ s i i.property))
    (fun t _ i _ ↦ block b t i) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_powerset]
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    have hi' := (mem_powerset.mp (Finset.mem_pi.mp hs i i.property)) hi
    exact (mem_filter.mp hi').1
  · intro t ht
    apply Finset.mem_pi.mpr
    intro i _
    exact mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp ht))
  · intro s hs
    funext i hi
    exact pick s hs ⟨i, hi⟩
  · intro t ht
    ext p
    simp only [mem_biUnion, mem_attach, true_and, block, mem_filter]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨⟨b p, hb p (mem_powerset.mp ht h)⟩, h, rfl⟩⟩
  · intro s hs
    rw [← prod_attach I (fun i ↦ f i (block b (I.attach.biUnion (fun i ↦ s i i.property)) i))]
    apply prod_congr rfl
    intro i _
    rw [pick s hs i]

private def jointUpper (I : Finset ℕ) (b r : ℕ → ℕ) (s : Finset ℕ) : ℝ :=
  ∏ i ∈ I, upperCoef (r i) (block b s i)

private def jointGap (I : Finset ℕ) (b r : ℕ → ℕ) (s : Finset ℕ) : ℝ :=
  ∑ i ∈ I, ∏ j ∈ I, (if j = i then gapCoef (r j) else upperCoef (r j)) (block b s j)

private theorem eval_product (I P : Finset ℕ) (b : ℕ → ℕ) (hb : ∀ p ∈ P, b p ∈ I)
    (a : ℕ → Finset ℕ → ℝ) (x : ℕ → ℝ) :
    (∏ i ∈ I, eval (block b P i) (a i) x) = eval P (fun s ↦ ∏ i ∈ I, a i (block b s i)) x := by
  unfold eval
  rw [sum_block_choices I P b hb]
  apply sum_congr rfl
  intro s hs
  rw [prod_mul_distrib]
  congr 1
  exact prod_fiberwise_of_maps_to (fun p hp ↦ hb p (mem_powerset.mp hs hp)) x

private theorem eval_jointGap (I P : Finset ℕ) (b r : ℕ → ℕ) (hb : ∀ p ∈ P, b p ∈ I)
    (x : ℕ → ℝ) : eval P (jointGap I b r) x =
      ∑ i ∈ I, eval (block b P i) (gapCoef (r i)) x *
        ∏ j ∈ I.erase i, eval (block b P j) (upperCoef (r j)) x := by
  calc
    eval P (jointGap I b r) x = ∑ i ∈ I,
        eval P (fun s ↦ ∏ j ∈ I,
          (if j = i then gapCoef (r j) else upperCoef (r j)) (block b s j)) x := by
      unfold eval jointGap
      simp_rw [sum_mul]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [← eval_product I P b hb, ← mul_prod_erase _ _ hi]
      simp only [ite_true]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [ite_eq_right (mem_erase.mp hj).1]

private theorem prod_gap_le (I : Finset ℕ) (U V G : ℕ → ℝ)
    (hV : ∀ i ∈ I, 0 ≤ V i) (hVU : ∀ i ∈ I, V i ≤ U i) (hG : ∀ i ∈ I, U i - V i ≤ G i) :
    (∏ i ∈ I, U i) - ∏ i ∈ I, V i ≤ ∑ i ∈ I, G i * ∏ j ∈ I.erase i, U j := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have lift (i : ℕ) (hi : i ∈ I) : i ∈ insert a I := mem_insert_of_mem hi
    have hi := ih (fun i hi ↦ hV i (lift i hi)) (fun i hi ↦ hVU i (lift i hi))
      (fun i hi ↦ hG i (lift i hi))
    have ha' := mem_insert_self a I
    have hv := hV a ha'
    have hu := hv.trans (hVU a ha')
    have hgap := hG a ha'
    have hprod := prod_le_prod₀ (fun i hi ↦ hV i (lift i hi)) (fun i hi ↦ hVU i (lift i hi))
    have hpos := prod_nonneg (fun i hi ↦ hV i (lift i hi))
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    calc
      _ = U a * ((∏ i ∈ I, U i) - ∏ i ∈ I, V i) + (U a - V a) * ∏ i ∈ I, V i := by ring
      _ ≤ U a * (∑ i ∈ I, G i * ∏ j ∈ I.erase i, U j) + G a * ∏ i ∈ I, U i :=
        add_le_add (mul_le_mul_of_nonneg_left hi hu)
          (mul_le_mul hgap hprod hpos (by linarith [hVU a ha']))
      _ = _ := by
        rw [add_comm, mul_sum]
        congr 1
        apply sum_congr rfl
        intro i hi'
        have hai : a ≠ i := fun h ↦ ha (h ▸ hi')
        rw [erase_insert_of_ne hai, prod_insert (fun h ↦ ha (mem_erase.mp h).2)]
        ring

private theorem joint_bounds (I P : Finset ℕ) (b d : ℕ → ℕ) (hb : ∀ p ∈ P, b p ∈ I)
    (x : ℕ → ℝ) (hx : ∀ p ∈ P, x p ∈ Set.Icc (0 : ℝ) 1) :
    eval P (jointUpper I b (fun i ↦ 2 * d i)) x - eval P (jointGap I b (fun i ↦ 2 * d i)) x ≤
      mono P (fun p ↦ 1 - x p) ∧
    mono P (fun p ↦ 1 - x p) ≤ eval P (jointUpper I b (fun i ↦ 2 * d i)) x := by
  unfold jointUpper
  rw [← eval_product I P b hb, eval_jointGap I P b _ hb]
  let V i := mono (block b P i) (fun p ↦ 1 - x p)
  let U i := eval (block b P i) (upperCoef (2 * d i)) x
  let G i := eval (block b P i) (gapCoef (2 * d i)) x
  have hV i (_ : i ∈ I) : 0 ≤ V i :=
    prod_nonneg (fun p hp ↦ sub_nonneg.mpr (hx p (mem_filter.mp hp).1).2)
  have hb' i := truncation_bounds (block b P i) x (fun p hp ↦ hx p (mem_filter.mp hp).1) (d i)
  have hVU i (_ : i ∈ I) : V i ≤ U i := sub_nonneg.mp (hb' i).1
  have hG i (_ : i ∈ I) : U i - V i ≤ G i := (hb' i).2
  have heq : ∏ i ∈ I, V i = mono P (fun p ↦ 1 - x p) := prod_fiberwise_of_maps_to hb _
  rw [← heq]
  change (∏ i ∈ I, U i) - (∑ i ∈ I, G i * ∏ j ∈ I.erase i, U j) ≤ ∏ i ∈ I, V i ∧ _
  exact ⟨sub_le_comm.mp (prod_gap_le I U V G hV hVU hG), prod_le_prod₀ hV hVU⟩

private theorem abs_upperCoef (r : ℕ) (s : Finset ℕ) : |upperCoef r s| ≤ 1 := by
  unfold upperCoef
  split_ifs <;> simp [abs_pow]

private theorem abs_gapCoef (r : ℕ) (s : Finset ℕ) : |gapCoef r s| ≤ 1 := by
  unfold gapCoef
  split_ifs <;> simp

/-- A subset either stays under every upper cutoff or contributes via at most one excessive
block. In particular, summing the gap polynomials introduces no coefficient of size above one.
Used in `eq:mean-small`. -/
private theorem joint_coef_bounds (I : Finset ℕ) (b r : ℕ → ℕ) (s : Finset ℕ) :
    |jointUpper I b r s| ≤ 1 ∧ |jointUpper I b r s - jointGap I b r s| ≤ 1 := by
  have hu : |jointUpper I b r s| ≤ 1 := by
    rw [jointUpper, Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ abs_upperCoef (r i) _)
  refine ⟨hu, ?_⟩
  by_cases h : ∃ i ∈ I, ¬(block b s i).card ≤ r i
  · obtain ⟨i, hi, hbad⟩ := h
    have hz : jointUpper I b r s = 0 :=
      prod_eq_zero hi (by simp [upperCoef, hbad])
    rw [hz, zero_sub, abs_neg, jointGap, sum_eq_single_of_mem i hi]
    · rw [Finset.abs_prod]
      refine prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ ?_)
      split_ifs
      · exact abs_gapCoef _ _
      · exact abs_upperCoef _ _
    · intro j _ hji
      exact prod_eq_zero hi (by simp [Ne.symm hji, upperCoef, hbad])
  · push Not at h
    have hz : jointGap I b r s = 0 := by
      apply sum_eq_zero
      intro i hi
      exact prod_eq_zero hi (by simp [gapCoef, show (block b s i).card ≠ r i + 1 by
        have := h i hi
        omega])
    simpa [hz] using hu

private theorem joint_coef_vanish (I : Finset ℕ) (b r : ℕ → ℕ) (s : Finset ℕ)
    (h : ∃ i ∈ I, r i + 1 < (block b s i).card) :
    jointUpper I b r s = 0 ∧ jointGap I b r s = 0 := by
  obtain ⟨i, hi, hc⟩ := h
  have h₁ : ¬(block b s i).card ≤ r i := by omega
  have h₂ : (block b s i).card ≠ r i + 1 := by omega
  refine ⟨prod_eq_zero hi (by simp [upperCoef, h₁]), sum_eq_zero (fun j _ ↦ ?_)⟩
  apply prod_eq_zero hi
  split_ifs <;> simp [upperCoef, gapCoef, h₁, h₂]

/-! ## Dyadic prime blocks and estimates for the model -/

private def dyad (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

private theorem dyad_pos (i : ℕ) : 0 < dyad i := by unfold dyad; positivity

private theorem sum_dyad_le (I : Finset ℕ) : ∑ i ∈ I, dyad i ≤ 2 := by
  have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact sum_le_hasSum I (fun i _ ↦ (dyad_pos i).le) h

private theorem sum_mul_dyad_le (I : Finset ℕ) : ∑ i ∈ I, (i : ℝ) * dyad i ≤ 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  norm_num at h
  exact sum_le_hasSum I (fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (dyad_pos i).le) h

private theorem exp_neg_two_mul_le (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  rw [← Real.exp_log hpos, Real.exp_le_exp]
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h' : -2 * x ≤ 1 - (1 - x)⁻¹ := by
    rw [le_sub_comm, inv_le_iff_one_le_mul₀' hpos]
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  exact h'.trans h

private theorem prod_exp_lower (S : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1 / 2) :
    Real.exp (-2 * ∑ p ∈ S, x p) ≤ mono S (fun p ↦ 1 - x p) := by
  rw [mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
    (fun p hp ↦ exp_neg_two_mul_le _ (hx p hp).1 (hx p hp).2)

/-- Bound a single omitted degree by expanding a product with doubled local densities.
Used in `eq:mean-small`. -/
private theorem gap_small (S : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) (K : ℝ)
    (hx : ∀ p ∈ S, 0 ≤ x p) (hK : ∑ p ∈ S, x p ≤ K) :
    eval S (gapCoef r) x ≤ dyad (r + 1) * Real.exp (2 * K) := by
  have hscaled : (2 : ℝ) ^ (r + 1) * eval S (gapCoef r) x ≤ Real.exp (2 * K) := calc
    _ ≤ ∑ t ∈ S.powerset, ∏ p ∈ t, (2 * x p) := by
      unfold eval
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      rw [prod_mul_distrib, prod_const]
      unfold gapCoef
      split_ifs with h
      · simp [h, mono]
      · simp only [zero_mul, mul_zero]
        positivity [prod_nonneg (fun p hp ↦ hx p (mem_powerset.mp ht hp))]
    _ = ∏ p ∈ S, (1 + 2 * x p) := (prod_one_add S).symm
    _ ≤ ∏ p ∈ S, Real.exp (2 * x p) :=
      prod_le_prod₀ (fun p hp ↦ by linarith [hx p hp])
        (fun p _ ↦ by simpa [add_comm] using Real.add_one_le_exp (2 * x p))
    _ ≤ Real.exp (2 * K) := by
      rw [← Real.exp_sum, ← mul_sum]
      exact Real.exp_le_exp.mpr (by linarith)
  rw [dyad, div_pow, one_pow, one_div, inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hscaled)

private def primeCut (x : ℝ) : Finset ℕ := Nat.primesBelow ⌈x⌉₊

private theorem mem_primeCut {p : ℕ} {x : ℝ} : p ∈ primeCut x ↔ (p : ℝ) < x ∧ p.Prime := by
  rw [primeCut, Nat.mem_primesBelow, Nat.lt_ceil]

private theorem reciprocal_interval_bound :
    ∃ K > (0 : ℝ), ∀ u v : ℝ, 2 ≤ u → u ≤ v → Real.log v ≤ 2 * Real.log u →
      ∑ p ∈ primeCut v \ primeCut u, (2 / (p : ℝ)) ≤ K := by
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_sum_primesBelow_ceil_inv_sub_log_log_sub_le
  let K := 2 * (Real.log 2 + 2 * (|C| / Real.log 2)) + 1
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, by dsimp [K]; positivity, fun u v hu huv hlogs ↦ ?_⟩
  have hlog (w : ℝ) (hw : 2 ≤ w) : Real.log 2 ≤ Real.log w :=
    Real.log_le_log (by norm_num) hw
  have herr (w : ℝ) (hw : 2 ≤ w) :
      |(∑ p ∈ primeCut w, (p : ℝ)⁻¹) - Real.log (Real.log w) - TauCeti.meisselMertensConstant| ≤
        |C| / Real.log 2 :=
    (hC w hw).trans ((div_le_div_of_nonneg_right (le_abs_self _) (hl₂.le.trans (hlog w hw))).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hl₂ (hlog w hw)))
  have hlogu := hl₂.trans_le (hlog u hu)
  have hlogv := hl₂.trans_le (hlog v (hu.trans huv))
  have hdiff : Real.log (Real.log v) - Real.log (Real.log u) ≤ Real.log 2 := by
    rw [← Real.log_div hlogv.ne' hlogu.ne']
    exact Real.log_le_log (div_pos hlogv hlogu) ((div_le_iff₀ hlogu).2 hlogs)
  have hsub : primeCut u ⊆ primeCut v := fun p hp ↦
    mem_primeCut.mpr ⟨(mem_primeCut.mp hp).1.trans_le huv, (mem_primeCut.mp hp).2⟩
  simp only [div_eq_mul_inv, ← mul_sum, sum_sdiff_eq_sub hsub]
  dsimp [K]
  linarith [(abs_le.mp (herr u hu)).1, (abs_le.mp (herr v (hu.trans huv))).2]

private def endpoint (y : ℝ) (i : ℕ) : ℝ := y ^ dyad i

private theorem choose_blocks (P : Finset ℕ) (y : ℝ) (hy : 1 < y)
    (hP : ∀ p ∈ P, 5 ≤ p ∧ (p : ℝ) < y) :
    ∃ b : ℕ → ℕ, ∀ p ∈ P, endpoint y (b p + 1) ≤ p ∧ (p : ℝ) < endpoint y (b p) := by
  have ht : Tendsto (endpoint y) atTop (𝓝 1) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hc : Continuous (fun z : ℝ ↦ Real.exp (Real.log y * z)) := by fun_prop
    have heq : endpoint y = fun i ↦ Real.exp (Real.log y * (1 / 2 : ℝ) ^ i) :=
      funext (fun i ↦ Real.rpow_def_of_pos (zero_lt_one.trans hy) (dyad i))
    rw [heq]
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      (hc.continuousAt (x := 0)).tendsto.comp hq
  have hex (p : ℕ) (hp : p ∈ P) : ∃ i : ℕ, endpoint y (i + 1) ≤ p := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := (hP p hp).1; omega)
    obtain ⟨i, hi⟩ := eventually_atTop.mp (ht.eventually_lt_const hp')
    exact ⟨i, (hi (i + 1) (by omega)).le⟩
  refine ⟨fun p ↦ if hp : p ∈ P then Nat.find (hex p hp) else 0, fun p hp ↦ ?_⟩
  simp only [dite_eq_left hp]
  refine ⟨Nat.find_spec (hex p hp), ?_⟩
  generalize he : Nat.find (hex p hp) = i
  cases i with
  | zero => simpa [endpoint, dyad] using (hP p hp).2
  | succ i =>
    exact lt_of_not_ge (Nat.find_min (hex p hp) (m := i) (by omega))

private theorem block_mass (P : Finset ℕ) (y : ℝ) (hy : 1 < y) (b : ℕ → ℕ) (g : ℕ → ℝ)
    (hb : ∀ p ∈ P, endpoint y (b p + 1) ≤ p ∧ (p : ℝ) < endpoint y (b p))
    (hp₅ : ∀ p ∈ P, 5 ≤ p) (hp' : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, g p ≤ 2 / (p : ℝ))
    (K : ℝ) (hK : 0 ≤ K) (hI : ∀ u v : ℝ, 2 ≤ u → u ≤ v → Real.log v ≤ 2 * Real.log u →
      ∑ p ∈ primeCut v \ primeCut u, (2 / (p : ℝ)) ≤ K) (i : ℕ) :
    ∑ p ∈ block b P i, g p ≤ K := by
  let u := max 5 (endpoint y (i + 1))
  let v := endpoint y i
  have hs p (hp : p ∈ block b P i) : (p ∈ P) ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < v := by
    obtain ⟨hp, hi⟩ := mem_filter.mp hp
    have hp₅' : (5 : ℝ) ≤ p := by exact_mod_cast hp₅ p hp
    have h := hb p hp
    rw [hi] at h
    exact ⟨hp, max_le hp₅' h.1, h.2⟩
  rcases (block b P i).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · simpa [h] using hK
  have hu : (2 : ℝ) ≤ u := le_trans (by norm_num : (2 : ℝ) ≤ 5) (le_max_left _ _)
  have huv : u ≤ v := (hs p hp).2.1.trans (hs p hp).2.2.le
  have hlog : Real.log v ≤ 2 * Real.log u := by
    have hlog' := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hy) (dyad (i + 1)))
      (le_max_right 5 (endpoint y (i + 1)))
    have heq : Real.log v = 2 * Real.log (endpoint y (i + 1)) := by
      simp only [v, endpoint, Real.log_rpow (zero_lt_one.trans hy), dyad, pow_succ]
      ring
    change Real.log (endpoint y (i + 1)) ≤ Real.log u at hlog'
    linarith
  calc
    _ ≤ ∑ p ∈ block b P i, (2 / (p : ℝ)) := sum_le_sum (fun p hp ↦ hg p (hs p hp).1)
    _ ≤ ∑ p ∈ primeCut v \ primeCut u, (2 / (p : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
      intro p hp
      obtain ⟨hpP, hpu, hpv⟩ := hs p hp
      simp [mem_primeCut, hp' p hpP, hpv, not_lt.mpr hpu]
    _ ≤ K := hI u v hu huv hlog

private theorem euler_product_lower : ∃ c > (0 : ℝ), ∀ (y : ℝ), 5 ≤ y →
    ∀ (P : Finset ℕ) (g : ℕ → ℝ), P ⊆ primeCut y → (∀ p ∈ P, 5 ≤ p) →
      (∀ p ∈ P, g p ≤ 2 / (p : ℝ)) → c / (Real.log y) ^ 2 ≤ mono P (fun p ↦ 1 - g p) := by
  obtain ⟨c₁, _, hc₁, _, hM⟩ := TauCeti.exists_pos_prod_primesLE_one_sub_inv_bounds
  let T := ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹
  refine ⟨Real.exp (-8 * T) * c₁ ^ 2, by positivity, ?_⟩
  intro y hy P g hP h₅ hg
  have hy₂ : (2 : ℝ) ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hsub : P ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    have h := mem_primeCut.mp (hP hp)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor h.1.le, h.2⟩
  have inv_le_one (p : ℕ) (hp : p.Prime) : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hprod : c₁ / Real.log y ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) :=
    ((hM y hy₂).1).trans <| prod_le_prod_of_subset_of_le_one₀ hsub
      (fun p hp ↦ sub_nonneg.mpr (inv_le_one p (Nat.mem_primesLE.mp hp).2))
      (fun _ _ _ ↦ sub_le_self _ (by positivity))
  let err (p : ℕ) := (((p : ℝ) - 1) ^ 2)⁻¹
  have h₅' p (hp : p ∈ P) : (5 : ℝ) ≤ p := by exact_mod_cast h₅ p hp
  have he p (hp : p ∈ P) : 0 ≤ err p ∧ err p ≤ 1 / 2 := by
    refine ⟨by dsimp [err]; positivity, ?_⟩
    have hp₅ := h₅' p hp
    dsimp [err]
    rw [inv_le_iff_one_le_mul₀' (pow_pos (by linarith : 0 < (p : ℝ) - 1) _)]
    nlinarith [sq_nonneg ((p : ℝ) - 5)]
  have herr : ∑ p ∈ P, err p ≤ 4 * T := by
    have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    rw [mul_comm]
    calc
      _ ≤ ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ * 4 := by
        apply sum_le_sum
        intro p hp
        have hp₅ := h₅' p hp
        dsimp [err]
        rw [← div_eq_inv_mul, inv_le_iff_one_le_mul₀' (pow_pos (by linarith : 0 < (p : ℝ) - 1) _)]
        rw [← mul_div_assoc, one_le_div₀ (pow_pos (by linarith : 0 < (p : ℝ)) _)]
        nlinarith [sq_nonneg ((p : ℝ) - 5)]
      _ ≤ T * 4 := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum P (fun _ _ ↦ by positivity)) (by norm_num)
  have hcor : Real.exp (-8 * T) ≤ mono P (fun p ↦ 1 - err p) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (prod_exp_lower P err he)
  have hfact p (hp : p ∈ P) :
      1 - 2 / (p : ℝ) = (1 - (p : ℝ)⁻¹) ^ 2 * (1 - err p) := by
    have hp₅ := h₅' p hp
    dsimp [err]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  calc
    _ = (c₁ / Real.log y) ^ 2 * Real.exp (-8 * T) := by ring
    _ ≤ (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ^ 2 * mono P (fun p ↦ 1 - err p) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hprod _) hcor (by positivity) (sq_nonneg _)
    _ = ∏ p ∈ P, (1 - 2 / (p : ℝ)) := by
      rw [mono, ← prod_pow, ← prod_mul_distrib]
      exact prod_congr rfl (fun p hp ↦ (hfact p hp).symm)
    _ ≤ mono P (fun p ↦ 1 - g p) := by
      apply prod_le_prod₀ _ (fun p hp ↦ sub_le_sub_left (hg p hp) _)
      intro p hp
      exact sub_nonneg.mpr ((div_le_iff₀ (by positivity [h₅' p hp])).2 (by linarith [h₅' p hp]))

private theorem gap_relative (I P : Finset ℕ) (b : ℕ → ℕ) (hb : ∀ p ∈ P, b p ∈ I)
    (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2) (D : ℕ) (K : ℝ)
    (hK : ∀ i ∈ I, ∑ p ∈ block b P i, g p ≤ K) :
    eval P (jointGap I b (fun i ↦ 2 * (D + i))) g ≤
      mono P (fun p ↦ 1 - g p) *
        (2 * Real.exp (4 * K) * Real.exp (2 * Real.exp (4 * K))) * dyad D := by
  let V i := mono (block b P i) (fun p ↦ 1 - g p)
  let U i := eval (block b P i) (upperCoef (2 * (D + i))) g
  let G i := eval (block b P i) (gapCoef (2 * (D + i))) g
  let M := Real.exp (4 * K)
  let e i := M * dyad D * dyad i
  have hloc i (p : ℕ) (hp : p ∈ block b P i) := hg p (mem_filter.mp hp).1
  have hv i (hi : i ∈ I) : Real.exp (-2 * K) ≤ V i :=
    (Real.exp_le_exp.mpr (by linarith [hK i hi])).trans (prod_exp_lower (block b P i) g (hloc i))
  have hv₀ i (hi : i ∈ I) := (Real.exp_pos _).le.trans (hv i hi)
  have hGU i (hi : i ∈ I) : G i ≤ V i * e i := by
    have hd : dyad (2 * (D + i) + 1) ≤ dyad D * dyad i := by
      unfold dyad
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc
      G i ≤ dyad (2 * (D + i) + 1) * Real.exp (2 * K) :=
        gap_small _ _ _ _ (fun p hp ↦ (hloc i p hp).1) (hK i hi)
      _ ≤ (dyad D * dyad i) * Real.exp (2 * K) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = Real.exp (-2 * K) * e i := by
        have heq : Real.exp (-2 * K) * M = Real.exp (2 * K) := by
          dsimp [M]
          rw [← Real.exp_add]
          congr 1
          ring
        rw [show Real.exp (-2 * K) * e i = (dyad D * dyad i) * (Real.exp (-2 * K) * M) by
          dsimp [e]; ring, heq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv i hi) (by dsimp [e, M, dyad]; positivity)
  have hu i (hi : i ∈ I) : V i ≤ U i ∧ U i - V i ≤ G i := by
    have h := truncation_bounds (block b P i) g (fun p hp ↦ ⟨(hloc i p hp).1,
      (hloc i p hp).2.trans (by norm_num)⟩) (D + i)
    exact ⟨sub_nonneg.mp h.1, h.2⟩
  have hu₀ i (hi : i ∈ I) := (hv₀ i hi).trans (hu i hi).1
  have hE : ∑ i ∈ I, e i ≤ 2 * M * dyad D := by
    dsimp [e]
    rw [← mul_sum]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_left (sum_dyad_le I) (by dsimp [M, dyad]; positivity : 0 ≤ M * dyad D))
  have hD : dyad D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hE' : ∑ i ∈ I, e i ≤ 2 * M := hE.trans (mul_le_of_le_one_right (by dsimp [M]; positivity) hD)
  have hUpper : ∏ i ∈ I, U i ≤ (∏ i ∈ I, V i) * Real.exp (2 * M) := calc
    _ ≤ ∏ i ∈ I, (V i * Real.exp (e i)) := by
      apply prod_le_prod₀ hu₀
      intro i hi
      have h := (hu i hi).2.trans (hGU i hi)
      calc
        U i ≤ V i * (e i + 1) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hv₀ i hi)
    _ = (∏ i ∈ I, V i) * Real.exp (∑ i ∈ I, e i) := by rw [prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE') (prod_nonneg hv₀)
  rw [eval_jointGap I P b _ hb]
  change ∑ i ∈ I, G i * ∏ j ∈ I.erase i, U j ≤ _
  calc
    _ ≤ ∑ i ∈ I, e i * (∏ j ∈ I, U j) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_prod_erase I U hi]
      have he₀ : 0 ≤ e i := by dsimp [e, M, dyad]; positivity
      have h := (hGU i hi).trans (mul_le_mul_of_nonneg_right (hu i hi).1 he₀)
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right h (prod_nonneg (fun j hj ↦ hu₀ j (mem_erase.mp hj).2))
    _ = (∑ i ∈ I, e i) * (∏ j ∈ I, U j) := by rw [sum_mul]
    _ ≤ (2 * M * dyad D) * ((∏ i ∈ I, V i) * Real.exp (2 * M)) :=
      mul_le_mul hE hUpper (prod_nonneg hu₀) (by dsimp [M, dyad]; positivity)
    _ = _ := by
      have hp : ∏ i ∈ I, V i = mono P (fun p ↦ 1 - g p) := prod_fiberwise_of_maps_to hb _
      rw [hp]
      dsimp [M]
      ring

/-! ## Modulus support and transfer to divisibility counts -/

private def modulus (s : Finset ℕ) : ℕ := s.prod id

private theorem modulus_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : 0 < modulus s :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun p hp ↦ (hs p hp).ne_zero))

/-- Each block contributes at most its logarithmic width bound times its degree cap.
Used in `eq:mean-small`. -/
private theorem modulus_level (I P : Finset ℕ) (b : ℕ → ℕ) (hb : ∀ p ∈ P, b p ∈ I)
    (hp : ∀ p ∈ P, p.Prime) (D : ℕ) (Z θ : ℝ) (hZ : 1 < Z) (hθ : 0 < θ)
    (hlevel : (4 * (D : ℝ) + 6) * θ ≤ 1 / 16)
    (hblock : ∀ p ∈ P, (p : ℝ) ≤ endpoint (Z ^ θ) (b p))
    (hcard : ∀ i ∈ I, (block b P i).card ≤ 2 * (D + i) + 1) :
    (modulus P : ℝ) ≤ Z ^ (1 / 16 : ℝ) := by
  have hZ₀ := zero_lt_one.trans hZ
  have hlZ := Real.log_pos hZ
  have hlog p (h : p ∈ P) : Real.log p ≤ (Real.log Z * θ) * dyad (b p) := by
    refine (Real.log_le_log (by exact_mod_cast (hp p h).pos) (hblock p h)).trans_eq ?_
    rw [endpoint, Real.log_rpow (Real.rpow_pos_of_pos hZ₀ _), Real.log_rpow hZ₀]
    ring
  have hsum : ∑ i ∈ I, ((2 * (D + i) + 1 : ℕ) : ℝ) * dyad i ≤ 4 * (D : ℝ) + 6 := by
    have heq : ∑ i ∈ I, ((2 * (D + i) + 1 : ℕ) : ℝ) * dyad i =
        (2 * (D : ℝ) + 1) * (∑ i ∈ I, dyad i) + 2 * (∑ i ∈ I, (i : ℝ) * dyad i) := by
      simp only [mul_sum, ← sum_add_distrib, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_ofNat]
      apply sum_congr rfl
      intro i _
      ring
    rw [heq]
    have h := mul_le_mul_of_nonneg_left (sum_dyad_le I) (by positivity : 0 ≤ 2 * (D : ℝ) + 1)
    linarith [sum_mul_dyad_le I]
  rw [Real.rpow_def_of_pos hZ₀]
  apply Real.le_exp_of_log_le
  change Real.log ((∏ p ∈ P, p : ℕ) : ℝ) ≤ _
  rw [Nat.cast_prod, Real.log_prod (fun p hm ↦ by exact_mod_cast (hp p hm).ne_zero),
    ← sum_fiberwise_of_maps_to hb (fun p ↦ Real.log p)]
  calc
    _ ≤ ∑ i ∈ I, ((2 * (D + i) + 1 : ℕ) : ℝ) * ((Real.log Z * θ) * dyad i) := by
      apply sum_le_sum
      intro i hi
      change ∑ p ∈ block b P i, Real.log p ≤ _
      calc
        _ ≤ ∑ _p ∈ block b P i, ((Real.log Z * θ) * dyad i) := by
          apply sum_le_sum
          intro p hm
          obtain ⟨hm, he⟩ := mem_filter.mp hm
          simpa [he] using hlog p hm
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i hi)
            (by positivity [dyad_pos i])
    _ = (Real.log Z * θ) * (∑ i ∈ I, ((2 * (D + i) + 1 : ℕ) : ℝ) * dyad i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ (Real.log Z * θ) * (4 * (D : ℝ) + 6) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlevel hlZ.le]

private theorem modulus_divisors_card (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (modulus s).divisors.card = 2 ^ s.card := by
  have hf : (modulus s).primeFactors = s := Nat.primeFactors_prod hs
  have hsf : Squarefree (modulus s) := by
    rw [← hf, modulus] at ⊢
    exact Nat.squarefree_prod_primeFactors (modulus s)
  rw [Nat.card_divisors (modulus_pos s hs).ne', hf, ← prod_const]
  apply prod_congr rfl
  intro p hp
  have hle := hsf.natFactorization_le_one p
  have hpos : 0 < (modulus s).factorization p := by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization, hf]
    exact hp
  omega

/-- Count ordered pairs with product at most `Y`, then bound the resulting harmonic sum.
Used in `eq:mean-small`. -/
private theorem divisor_sum_le (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ≤ Y * (1 + Real.log Y) := by
  have hsum : ∑ n ∈ Icc 1 ⌊Y⌋₊, n.divisors.card = ∑ n ∈ Icc 1 ⌊Y⌋₊, ⌊Y⌋₊ / n := by
    have heq : Ioc 0 ⌊Y⌋₊ = Icc 1 ⌊Y⌋₊ := by ext n; simp; omega
    simpa only [heq, ArithmeticFunction.sigma_zero_apply] using
      ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div ⌊Y⌋₊
  have hH : ∑ n ∈ Icc 1 ⌊Y⌋₊, (n : ℝ)⁻¹ ≤ 1 + Real.log Y := by
    have h := harmonic_floor_le_one_add_log Y hY
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simpa using h
  calc
    _ = ∑ n ∈ Icc 1 ⌊Y⌋₊, ((⌊Y⌋₊ / n : ℕ) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, Y * (n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n _
      exact (Nat.cast_div_le (α := ℝ)).trans (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ Y)) (by positivity))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hH (by linarith)

private def hit (d : ℤ) (p : ℕ) : ℝ := if (p : ℤ) ∣ d then 1 else 0

private theorem prod_flag (s : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] :
    mono s (fun p ↦ if q p then 1 else 0) = if ∀ p ∈ s, q p then 1 else 0 := by
  classical
  by_cases h : ∀ p ∈ s, q p
  · rw [ite_eq_left h, mono]
    exact prod_eq_one (fun p hp ↦ ite_eq_left (h p hp))
  · push Not at h
    obtain ⟨p, hp, hq⟩ := h
    rw [ite_eq_right (fun h ↦ hq (h p hp)), mono]
    exact prod_eq_zero hp (ite_eq_right hq)

private theorem mono_hit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (d : ℤ) :
    mono s (hit d) = if (modulus s : ℤ) ∣ d then 1 else 0 := by
  unfold hit
  rw [prod_flag]
  congr 1
  simp only [Int.natCast_dvd, eq_iff_iff]
  constructor
  · intro h
    by_cases hd : d.natAbs = 0
    · simp [hd]
    · have hsub : s ⊆ d.natAbs.primeFactors := fun p hp ↦
        Nat.mem_primeFactors.mpr ⟨hs p hp, h p hp, hd⟩
      exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd d.natAbs)
  · exact fun h p hp ↦ (dvd_prod_of_mem id hp).trans h

private theorem mono_avoid (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (d : ℤ) :
    mono P (fun p ↦ 1 - hit d p) = if d.natAbs.Coprime (modulus P) then 1 else 0 := by
  have heq : (fun p ↦ 1 - hit d p) = fun p : ℕ ↦ if ¬(p : ℤ) ∣ d then (1 : ℝ) else 0 := by
    funext p
    by_cases hp : (p : ℤ) ∣ d <;> simp [hit, hp]
  rw [heq, prod_flag]
  congr 1
  rw [eq_iff_iff, modulus, Nat.coprime_prod_right_iff]
  exact forall₂_congr (fun p hp ↦ by
    rw [id_eq, Nat.coprime_comm, (hP p hp).coprime_iff_not_dvd, Int.natCast_dvd])

private def countMod (A : Finset ℤ) (m : ℤ) (s : Finset ℕ) : ℝ :=
  (A.filter (fun d ↦ m * (modulus s : ℤ) ∣ d)).card

private def countSifted (A : Finset ℤ) (m : ℤ) (P : Finset ℕ) : ℝ :=
  (A.filter (fun d ↦ m ∣ d ∧ d.natAbs.Coprime (modulus P))).card

private def countPoly (A : Finset ℤ) (m : ℤ) (P : Finset ℕ) (a : Finset ℕ → ℝ) : ℝ :=
  ∑ s ∈ P.powerset, a s * countMod A m s

private theorem countPoly_eval (A : Finset ℤ) (m : ℤ) (P : Finset ℕ) (a : Finset ℕ → ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hm : m.natAbs.Coprime (modulus P)) :
    countPoly A m P a = ∑ d ∈ A.filter (fun d ↦ m ∣ d), eval P a (hit d) := by
  have hcount (s : Finset ℕ) (hs : s ∈ P.powerset) :
      countMod A m s = ∑ d ∈ A.filter (fun d ↦ m ∣ d), mono s (hit d) := by
    simp_rw [mono_hit s (fun p hp ↦ hP p (mem_powerset.mp hs hp))]
    rw [← sum_filter]
    have hcop : IsCoprime m (modulus s : ℤ) := Int.isCoprime_iff_nat_coprime.mpr <| by
      simpa [modulus] using hm.of_dvd_right (prod_dvd_prod_of_subset s P id (mem_powerset.mp hs))
    have hset : A.filter (fun d ↦ m * (modulus s : ℤ) ∣ d) =
        (A.filter (fun d ↦ m ∣ d)).filter (fun d ↦ (modulus s : ℤ) ∣ d) := by
      ext d
      simp only [mem_filter, and_assoc]
      exact and_congr_right (fun _ ↦ ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun h ↦ hcop.mul_dvd h.1 h.2⟩)
    simp [countMod, hset]
  unfold countPoly eval
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [hcount s hs, mul_sum]

private theorem count_bounds (I P : Finset ℕ) (b d : ℕ → ℕ) (hb : ∀ p ∈ P, b p ∈ I)
    (A : Finset ℤ) (m : ℤ) (hm : m.natAbs.Coprime (modulus P)) (hP : ∀ p ∈ P, p.Prime) :
    let U := jointUpper I b (fun i ↦ 2 * d i)
    let G := jointGap I b (fun i ↦ 2 * d i)
    countPoly A m P (fun s ↦ U s - G s) ≤ countSifted A m P ∧
      countSifted A m P ≤ countPoly A m P U := by
  dsimp only
  have hcount : countSifted A m P =
      ∑ n ∈ A.filter (fun n ↦ m ∣ n), mono P (fun p ↦ 1 - hit n p) := by
    simp_rw [mono_avoid P hP]
    rw [← sum_filter]
    simp [countSifted, filter_filter]
  rw [hcount, countPoly_eval A m P _ hP hm, countPoly_eval A m P _ hP hm]
  have h (n : ℤ) := joint_bounds I P b d hb (hit n) (fun p _ ↦ by
    unfold hit
    split_ifs <;> norm_num)
  constructor <;> apply sum_le_sum <;> intro n _
  · simpa only [eval, sub_mul, sum_sub_distrib] using (h n).1
  · exact (h n).2

private theorem countPoly_error (A : Finset ℤ) (m : ℤ) (P : Finset ℕ) (a : Finset ℕ → ℝ)
    (hP : ∀ p ∈ P, p.Prime) (W E Y : ℝ) (hE : 0 ≤ E) (hY : 1 ≤ Y) (g : ℕ → ℝ)
    (ha : ∀ s ∈ P.powerset, |a s| ≤ 1)
    (hlevel : ∀ s ∈ P.powerset, a s ≠ 0 → (modulus s : ℝ) ≤ Y)
    (hErr : ∀ s ∈ P.powerset, |countMod A m s - W * mono s g| ≤ E * 2 ^ s.card) :
    |countPoly A m P a - W * eval P a g| ≤ E * (Y * (1 + Real.log Y)) := by
  let S := P.powerset.filter (fun s ↦ (modulus s : ℝ) ≤ Y)
  let e s := countMod A m s - W * mono s g
  have hsum : countPoly A m P a - W * eval P a g = ∑ s ∈ S, a s * e s := by
    unfold countPoly eval
    rw [mul_sum, ← sum_sub_distrib, sum_subset (filter_subset _ _) (s₁ := S)]
    · apply sum_congr rfl
      intro s _
      dsimp [e]
      ring
    · intro s hs hns
      have hz : a s = 0 := by_contra (fun hh ↦ hns (mem_filter.mpr ⟨hs, hlevel s hs hh⟩))
      simp [hz]
  have hS : S ⊆ P.powerset := filter_subset _ _
  have hsPrime (s : Finset ℕ) (hs : s ∈ S) (p : ℕ) (hp : p ∈ s) :=
    hP p (mem_powerset.mp (hS hs) hp)
  have hinj : Set.InjOn modulus (↑S : Set (Finset ℕ)) := by
    intro s hs t ht heq
    have he := congrArg Nat.primeFactors heq
    exact (Nat.primeFactors_prod (hsPrime s hs)).symm.trans
      (he.trans (Nat.primeFactors_prod (hsPrime t ht)))
  have himage : S.image modulus ⊆ Icc 1 ⌊Y⌋₊ := by
    intro n hn
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨modulus_pos s (hsPrime s hs), Nat.le_floor (mem_filter.mp hs).2⟩
  rw [hsum]
  calc
    _ ≤ ∑ s ∈ S, |a s * e s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ S, E * ((modulus s).divisors.card : ℝ) := by
      apply sum_le_sum
      intro s hs
      rw [abs_mul, modulus_divisors_card s (hsPrime s hs), Nat.cast_pow, Nat.cast_ofNat]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha s (hS hs))).trans (hErr s (hS hs))
    _ = ∑ n ∈ S.image modulus, E * (n.divisors.card : ℝ) :=
      (sum_image (f := fun n ↦ E * (n.divisors.card : ℝ)) hinj).symm
    _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, E * (n.divisors.card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ ↦ by positivity)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (divisor_sum_le Y hY) hE

private theorem dyad_cutoff (θ : ℝ) (hθ : 0 < θ) (D : ℕ) (hD : D = ⌊1 / (128 * θ)⌋₊) :
    dyad D ≤ 2 * Real.exp (-(Real.log 2 / 128) / θ) := by
  have hpow : dyad D = Real.exp (-Real.log 2 * (D : ℝ)) := by
    rw [dyad, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    simp [one_div, Real.log_inv]
  have hfloor : 1 / (128 * θ) ≤ (D : ℝ) + 1 := by
    rw [hD]
    exact (Nat.lt_floor_add_one _).le
  have hlog₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hfloor hlog₂.le
  have heq : 1 / (128 * θ) * Real.log 2 = (Real.log 2 / 128) / θ := by
    field_simp
  rw [heq] at hmul
  calc
    dyad D ≤ Real.exp (Real.log 2 + -(Real.log 2 / 128) / θ) := by
      rw [hpow, Real.exp_le_exp, neg_div]
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Small-prime truncation with controlled remainder moduli (`lem:mean-sieve`). -/
@[blueprint "lem_small_prime_blocks"]
theorem smallPrimeBlocks :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ₀ > (0 : ℝ), ∀ θ : ℝ, 0 < θ → θ < θ₀ →
      ∀ᶠ Z : ℝ in atTop, ∀ (A : Finset ℤ) (N : ℝ) (g : ℕ → ℝ) (m : ℤ) (gₘ Eₘ : ℝ),
        let P := (Nat.primesBelow ⌈Z ^ θ⌉₊).filter (fun p ↦ 5 ≤ p)
        let V₀ := ∏ p ∈ P, (1 - g p)
        0 ≤ N → 0 ≤ gₘ → 0 ≤ Eₘ → (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 2 / p) →
        m.natAbs.Coprime (P.prod id) →
        (∀ a ∈ (P.prod id).divisors,
          |((A.filter (fun d ↦ m * (a : ℤ) ∣ d)).card : ℝ) - N * gₘ * (∏ p ∈ a.primeFactors, g p)| ≤
            Eₘ * 2 ^ a.primeFactors.card) →
        c / (Real.log Z) ^ 2 ≤ V₀ ∧
          |((A.filter (fun d ↦ m ∣ d ∧ d.natAbs.Coprime (P.prod id))).card : ℝ) - N * gₘ * V₀| ≤
            C * (N * gₘ * V₀ * Real.exp (-c / θ) + Eₘ * Z ^ (1 / 16 : ℝ) * Real.log Z) := by
  obtain ⟨cV, hcV, hVglobal⟩ := euler_product_lower
  obtain ⟨K, hK, hI⟩ := reciprocal_interval_bound
  let c := min cV (Real.log 2 / 128)
  let B := 2 * Real.exp (4 * K) * Real.exp (2 * Real.exp (4 * K))
  let C := 2 * B + 2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨c, lt_min hcV (by positivity [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]),
    C, by dsimp [C]; positivity, 1 / 192, by norm_num, fun θ hθ hθ' ↦ ?_⟩
  have hylarge := (tendsto_rpow_atTop hθ).eventually_ge_atTop 5
  filter_upwards [eventually_ge_atTop (Real.exp 1), hylarge] with Z hZ hy
  have hZ₁ : 1 < Z := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hZ
  have hZ₀ := zero_lt_one.trans hZ₁
  have hlogZ : 1 ≤ Real.log Z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hZ
  let y := Z ^ θ
  let Y := Z ^ (1 / 16 : ℝ)
  let D := ⌊1 / (128 * θ)⌋₊
  have hy₁ : 1 < y := by linarith [hy]
  have hY : 1 ≤ Y := Real.one_le_rpow hZ₁.le (by norm_num)
  have hD : (4 * (D : ℝ) + 6) * θ ≤ 1 / 16 := by
    have hf : (D : ℝ) ≤ 1 / (128 * θ) := Nat.floor_le (by positivity)
    have hh := (le_div_iff₀ (show 0 < 128 * θ by positivity)).mp hf
    linarith
  intro A N g m gₘ Eₘ
  let P := (primeCut y).filter (fun p ↦ 5 ≤ p)
  let V := mono P (fun p ↦ 1 - g p)
  change 0 ≤ N → 0 ≤ gₘ → 0 ≤ Eₘ →
    (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 2 / p) → m.natAbs.Coprime (modulus P) → _
  intro hN hgm hEm hg hm hmodel
  change c / (Real.log Z) ^ 2 ≤ V ∧
    |countSifted A m P - N * gₘ * V| ≤ C * (N * gₘ * V * Real.exp (-c / θ) + Eₘ * Y * Real.log Z)
  have hp₅ (p : ℕ) (hp : p ∈ P) := (mem_filter.mp hp).2
  have hpPrime (p : ℕ) (hp : p ∈ P) := (mem_primeCut.mp (mem_filter.mp hp).1).2
  have hg₁ (p : ℕ) (hp : p ∈ P) : 0 ≤ g p ∧ g p ≤ 1 / 2 := by
    have hh : (5 : ℝ) ≤ p := by exact_mod_cast hp₅ p hp
    exact ⟨(hg p hp).1, (hg p hp).2.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))⟩
  have hVpos : 0 ≤ V := prod_nonneg (fun p hp ↦ by linarith [(hg₁ p hp).2])
  refine ⟨?_, ?_⟩
  · have hlogy : 0 < Real.log y := Real.log_pos hy₁
    have hlogyz : Real.log y ≤ Real.log Z := by
      change Real.log (Z ^ θ) ≤ Real.log Z
      rw [Real.log_rpow hZ₀]
      exact mul_le_of_le_one_left (by linarith) (by linarith)
    calc
      _ ≤ cV / (Real.log Z) ^ 2 := div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ cV / (Real.log y) ^ 2 :=
        div_le_div_of_nonneg_left hcV.le (by positivity) (pow_le_pow_left₀ hlogy.le hlogyz _)
      _ ≤ V := hVglobal y hy P g (filter_subset _ _) hp₅ (fun p hp ↦ (hg p hp).2)
  obtain ⟨b, hb⟩ := choose_blocks P y hy₁
    (fun p hp ↦ ⟨hp₅ p hp, (mem_primeCut.mp (mem_filter.mp hp).1).1⟩)
  let I := P.image b
  have hmaps (p : ℕ) (hp : p ∈ P) : b p ∈ I := mem_image_of_mem _ hp
  let r (i : ℕ) := 2 * (D + i)
  let U := jointUpper I b r
  let G := jointGap I b r
  let L (s : Finset ℕ) := U s - G s
  let W := N * gₘ
  let R := Eₘ * (Y * (1 + Real.log Y))
  have hW : 0 ≤ W := mul_nonneg hN hgm
  have hmod (s : Finset ℕ) (hs : s ∈ P.powerset)
      (hcard : ∀ i ∈ I, (block b s i).card ≤ r i + 1) : (modulus s : ℝ) ≤ Y :=
    modulus_level I s b (fun p hp ↦ hmaps p (mem_powerset.mp hs hp))
      (fun p hp ↦ hpPrime p (mem_powerset.mp hs hp)) D Z θ hZ₁ hθ hD
      (fun p hp ↦ (hb p (mem_powerset.mp hs hp)).2.le) hcard
  have hsupp (s : Finset ℕ) (hs : s ∈ P.powerset) (hn : (modulus s : ℝ) > Y) :
      U s = 0 ∧ G s = 0 := by
    apply joint_coef_vanish
    by_contra! h
    exact hn.not_ge (hmod s hs h)
  have hmodel' (s : Finset ℕ) (hs : s ∈ P.powerset) :
      |countMod A m s - W * mono s g| ≤ Eₘ * 2 ^ s.card := by
    have hdvd : modulus s ∈ (modulus P).divisors := Nat.mem_divisors.mpr
      ⟨prod_dvd_prod_of_subset s P id (mem_powerset.mp hs), (modulus_pos P hpPrime).ne'⟩
    have h := hmodel (modulus s) hdvd
    have hf : (modulus s).primeFactors = s :=
      Nat.primeFactors_prod (fun p hp ↦ hpPrime p (mem_powerset.mp hs hp))
    rwa [hf] at h
  have hUE : |countPoly A m P U - W * eval P U g| ≤ R :=
    countPoly_error A m P U hpPrime W Eₘ Y hEm hY g (fun s _ ↦ (joint_coef_bounds I b r s).1)
      (fun s hs hh ↦ le_of_not_gt (fun hn ↦ hh (hsupp s hs hn).1)) hmodel'
  have hLE : |countPoly A m P L - W * eval P L g| ≤ R :=
    countPoly_error A m P L hpPrime W Eₘ Y hEm hY g (fun s _ ↦ (joint_coef_bounds I b r s).2)
      (fun s hs hh ↦ le_of_not_gt (fun hn ↦ hh (by simp [L, (hsupp s hs hn).1, (hsupp s hs hn).2])))
      hmodel'
  have hbounds := count_bounds I P b (fun i ↦ D + i) hmaps A m hm hpPrime
  have hpolys := joint_bounds I P b (fun i ↦ D + i) hmaps g
    (fun p hp ↦ ⟨(hg₁ p hp).1, (hg₁ p hp).2.trans (by norm_num)⟩)
  change eval P U g - eval P G g ≤ V ∧ V ≤ eval P U g at hpolys
  have hL : eval P L g = eval P U g - eval P G g := by simp only [eval, L, sub_mul, sum_sub_distrib]
  have habs : |countSifted A m P - W * V| ≤ W * eval P G g + R := by
    change countPoly A m P L ≤ countSifted A m P ∧ countSifted A m P ≤ countPoly A m P U at hbounds
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_left hpolys.1 hW
    have h₂ := mul_le_mul_of_nonneg_left hpolys.2 hW
    constructor
    · rw [hL] at hLE
      linarith only [hbounds.1, (abs_le.mp hLE).1, h₂]
    · linarith only [hbounds.2, (abs_le.mp hUE).2, h₁]
  have hgap : eval P G g ≤ V * B * dyad D :=
    gap_relative I P b hmaps g hg₁ D K
      (fun i _ ↦ block_mass P y hy₁ b g hb hp₅ hpPrime (fun p hp ↦ (hg p hp).2) K hK.le hI i)
  have hd : dyad D ≤ 2 * Real.exp (-c / θ) := (dyad_cutoff θ hθ D rfl).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
      div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _)) hθ.le) (by norm_num)
  have hR : R ≤ 2 * (Eₘ * Y * Real.log Z) := by
    dsimp [R, Y]
    rw [Real.log_rpow hZ₀]
    have hh : 1 + (1 / 16 : ℝ) * Real.log Z ≤ 2 * Real.log Z := by linarith
    have hh' := mul_le_mul_of_nonneg_left hh
      (mul_nonneg hEm (Real.rpow_nonneg hZ₀.le (1 / 16 : ℝ)))
    linarith only [hh']
  calc
    _ ≤ W * eval P G g + R := habs
    _ ≤ W * (V * B * (2 * Real.exp (-c / θ))) + 2 * (Eₘ * Y * Real.log Z) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (hgap.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hVpos hB.le))) hW) hR
    _ ≤ _ := by
      dsimp [C]
      have hmain : 0 ≤ W * V * Real.exp (-c / θ) := by positivity
      have herr : 0 ≤ Eₘ * Y * Real.log Z := by positivity
      nlinarith [mul_nonneg hB.le herr]

end PartitionParityEtaPowers.Exponents
