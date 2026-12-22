/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.ModEq
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Rows.Ordinary
import PartitionParityEtaPowers.Rows.PrimitiveGrades
import PartitionParityEtaPowers.Rows.TensorComp
import PartitionParityEtaPowers.Rows.TensorGrade
import PartitionParityEtaPowers.Rows.WindowPair
import PartitionParityEtaPowers.Shifts.Contracts.HeckeShiftCoeff
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveShiftEqHeckeEntry
import PartitionParityEtaPowers.Shifts.Contracts.TensorAction

/-! # Replace the seed operators by distinct large primes -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open scoped TensorProduct

private noncomputable def axis (p q : ℕ) : HeckeTensor := Finsupp.single (p, q) 1

private theorem axis_action (p q : ℕ) :
    heckeTensorAction (axis p q) = TensorProduct.map (etaHecke p) (etaHecke q) := by
  simp [axis, heckeTensorAction]

private abbrev Grade (V : HeckeTensor) (g : ℕ) :=
  ∀ p ∈ V.support, p.1.Coprime 6 ∧ p.2.Coprime 6 ∧ p.1 ≡ g [MOD 24] ∧ p.2 ≡ g [MOD 24]

private lemma axis_grade {p q g : ℕ} (hp : p.Coprime 6) (hq : q.Coprime 6)
    (hp' : p ≡ g [MOD 24]) (hq' : q ≡ g [MOD 24]) : Grade (axis p q) g := by
  intro z hz
  obtain rfl : z = (p, q) := (Finsupp.mem_support_single ..).mp hz |>.1
  exact ⟨hp, hq, hp', hq'⟩

private lemma units_of_grade {V : HeckeTensor} {g : ℕ} (h : Grade V g) :
    ∀ p ∈ V.support, p.1.Coprime 6 ∧ p.2.Coprime 6 :=
  fun p hp ↦ ⟨(h p hp).1, (h p hp).2.1⟩

private lemma coeff_axis_coprime (a b m n : ℕ) (ha : m.Coprime a) (hb : n.Coprime b)
    (X : EtaForm ⊗[ZMod 2] EtaForm) :
    etaTensorCoeff a b (heckeTensorAction (axis m n) X) = etaTensorCoeff (a * m) (b * n) X := by
  rw [axis_action]
  have heq : (etaTensorCoeff a b).comp (TensorProduct.map (etaHecke m) (etaHecke n)) =
      etaTensorCoeff (a * m) (b * n) := by
    apply TensorProduct.ext'
    intro x y
    simp [etaTensorCoeff, etaHecke, ha.gcd_eq_one, hb.gcd_eq_one, Nat.mul_comm]
  exact LinearMap.congr_fun heq X

private lemma move_seed (W V : HeckeTensor) (g h L a b m n : ℕ)
    (hW : Grade W g) (hV : Grade V h) (hN : Grade (axis m n) h)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (hL : L ≡ 16 [MOD 24]) (ha' : a ≡ 5 * (g * h) [MOD 24]) (hb' : b ≡ 11 * (g * h) [MOD 24])
    (hma : m.Coprime a) (hnb : n.Coprime b)
    (he : let X := etaShiftTensor L ((Finset.Ioo 0 L).filter fun j ↦ j ≡ 5 [MOD 24])
          heckeTensorAction (axis m n) X = heckeTensorAction V X) :
    heckeShiftEntry W L (a * m) (b * n) = heckeShiftEntry (heckeTensorMul V W) L a b := by
  let X := etaShiftTensor L ((Finset.Ioo 0 L).filter fun j ↦ j ≡ 5 [MOD 24])
  have restrict (B : HeckeTensor) (hB : Grade B h) : heckeShiftEntry (heckeTensorMul B W) L a b =
      etaTensorCoeff a b (heckeTensorAction W (heckeTensorAction B X)) := by
    have hBW : Grade (heckeTensorMul B W) (g * h) := by
      simpa only [mul_comm g h] using tensor_grade_mul B W h g h g hB hW
    rw [(heckeShiftEntry_eq_tensorCoeff _ (units_of_grade hBW) L a b ha hb).2 (g * h) (g * h)
      (fun p hp ↦ (hBW p hp).2.2) hL ha' hb', (tensor_action_mul _ _ (units_of_grade hB)
      (units_of_grade hW)).2]
    rfl
  have hNW := tensor_grade_mul (axis m n) W h g h g hN hW
  calc heckeShiftEntry W L (a * m) (b * n) = _ :=
        (heckeShiftEntry_eq_tensorCoeff W (units_of_grade hW) L _ _
          (Nat.mul_pos ha hm) (Nat.mul_pos hb hn)).1
    _ = _ := (coeff_axis_coprime a b m n hma hnb _).symm
    _ = heckeShiftEntry (heckeTensorMul (axis m n) W) L a b := by
        rw [(heckeShiftEntry_eq_tensorCoeff _ (units_of_grade hNW) L a b ha hb).1,
          (tensor_action_mul _ _ (units_of_grade hN) (units_of_grade hW)).1]
        rfl
    _ = _ := by rw [restrict _ hN, restrict _ hV, he]

private lemma direct_eq_entry {D : LocalData} {K : ℝ} (hD : D.RowAdmissible K) (L d s : ℕ)
    (hd : 0 < d) (hs : 0 < s) (hds : (d * s).Coprime D.M) :
    shiftSum D.F D.S L d s = heckeShiftEntry (heckeTensorCoeff D.F D.S) L d s := by
  rcases hD with hr | ho
  · exact shiftSum_eq_heckeShiftEntry_of_coprime D hr.1 L d s hd hs hds
  · rw [ho.1, ho.2.1, ordinary_normalization.1, ordinary_normalization.2.2.1]
    simp [heckeShiftEntry]

private theorem fourPow_grade {L : ℕ} (h : IsPowerOfFour L) (hl : 16 ≤ L) : L ≡ 16 [MOD 24] := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => norm_num at hl
  | succ k =>
    cases k with
    | zero => norm_num at hl
    | succ k =>
      clear hl
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        exact (ih.mul_right 4).trans (by decide : 16 * 4 ≡ 16 [MOD 24])

private lemma prime_six {p : ℕ} (hp : p.Prime) (h : 3 < p) : p.Coprime 6 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hd) with h' | h' <;>
    have := Nat.le_of_dvd (by decide) h' <;> omega

/-- Independent variation of one prime or two primes in each index of the fixed
entries, using the two different selection predicates (`sec:seed`). -/
@[blueprint "lem_rows_vary_seed"]
theorem vary_seed (hmonsky : Inputs.EtaMonskyDegreeBound) (D : LocalData) (K : ℝ)
    (hD : D.RowAdmissible K) (R : RowPrimeClass D) (hR : R.MatchesHecke) (hseeds : R.HasSeeds) :
    ∃ a b : Fin 2 → ℕ, ∃ N : ℕ,
      (∀ i : Fin 2, 0 < a i ∧ 0 < b i ∧ a i ≡ 1 [MOD D.M] ∧ b i ≡ 1 [MOD D.M] ∧
        a i ≡ 5 * (D.g * R.alpha ^ (i.val + 1)) [MOD 24] ∧
        b i ≡ 11 * (D.g * R.alpha ^ (i.val + 1)) [MOD 24]) ∧
      ∀ ℓ ℓ' : ℕ, ℓ.Prime → ℓ'.Prime → R.RowPrime ℓ → R.RowPrime ℓ' → N < ℓ → N < ℓ' →
        shiftSum D.F D.S R.L (a 0 * ℓ) (b 0 * ℓ') = 1 ∧
        ∀ r r' : ℕ, r.Prime → r'.Prime → R.SquareClassPrime r → R.SquareClassPrime r' →
          N < r → N < r' → ℓ ≠ r → ℓ' ≠ r' →
            shiftSum D.F D.S R.L (a 1 * ℓ * r) (b 1 * ℓ' * r') = 1 := by
  classical
  let W := heckeTensorCoeff D.F D.S
  let T := axis R.alpha R.alpha
  let Ti (i : Fin 2) := if i.val = 0 then T else heckeTensorMul T T
  let g (i : Fin 2) := D.g * R.alpha ^ (i.val + 1)
  change ∀ i : Fin 2, ∃ d ∈ shiftIndices R.L (5 * g i) D.M 1,
    ∃ s ∈ shiftIndices R.L (11 * g i) D.M 1, heckeShiftEntry (heckeTensorMul (Ti i) W) R.L d s = 1
    at hseeds
  choose a ha b hb he using hseeds
  have mem_info {z t : ℕ} (h : z ∈ shiftIndices R.L t D.M 1) :
      (1 ≤ z ∧ z ≤ 2 * R.L) ∧ z ≡ t [MOD 24] ∧ z ≡ 1 [MOD D.M] := by
    simpa [shiftIndices] using h
  have A (i) := mem_info (ha i)
  have B (i) := mem_info (hb i)
  let N := max (2 * R.L) D.M
  let I := (Finset.Ioo 0 R.L).filter fun j : ℕ ↦ j ≡ 5 [MOD 24]
  let X := etaShiftTensor R.L I
  have hL := fourPow_grade R.power_scale R.large_scale
  have hI : ∀ j ∈ I, 0 < j ∧ j < R.L ∧ j.Coprime 6 ∧ (R.L - j).Coprime 6 := by
    intro j hj
    obtain ⟨hjb, hj5⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj0, hjL⟩ := Finset.mem_Ioo.mp hjb
    have hd : R.L - j ≡ 11 [MOD 24] := by
      change R.L % 24 = 16 at hL
      change j % 24 = 5 at hj5
      change (R.L - j) % 24 = 11
      omega
    exact ⟨hj0, hjL, (hj5.of_dvd (by decide : 6 ∣ 24)).gcd_eq.trans (by decide),
      (hd.of_dvd (by decide : 6 ∣ 24)).gcd_eq.trans (by decide)⟩
  have hα := prime_six R.alpha_prime.1 R.alpha_prime.2
  have hT : Grade T R.alpha := axis_grade hα hα rfl rfl
  have hTi (i) : Grade (Ti i) (R.alpha ^ (i.val + 1)) := by
    fin_cases i
    · simpa [Ti] using hT
    · simpa [Ti, pow_two] using tensor_grade_mul T T _ _ _ _ hT hT
  have hW : Grade W D.g := (graded_primitive D K hD).2
  have hM : 0 < D.M := Finset.prod_pos fun p hp ↦ (D.primes p hp).1.pos
  have cp {p z : ℕ} (hp : p.Prime) (hz : 0 < z) (hz' : z ≤ N) (hp' : N < p) : p.Coprime z :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ (hz'.trans_lt hp').not_ge (Nat.le_of_dvd hz h)
  have res (i : Fin 2) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (hgr : Grade (axis m n) (R.alpha ^ (i.val + 1)))
      (ham : m.Coprime (a i)) (hbn : n.Coprime (b i))
      (hmM : m.Coprime D.M) (hnM : n.Coprime D.M)
      (heq : heckeTensorAction (axis m n) X = heckeTensorAction (Ti i) X) :
      shiftSum D.F D.S R.L (a i * m) (b i * n) = 1 := by
    have haM : (a i).Coprime D.M := (A i).2.2.gcd_eq.trans (by simp)
    have hbM : (b i).Coprime D.M := (B i).2.2.gcd_eq.trans (by simp)
    rw [direct_eq_entry hD _ _ _ (Nat.mul_pos (A i).1.1 hm) (Nat.mul_pos (B i).1.1 hn)
      ((haM.mul_left hmM).mul_left (hbM.mul_left hnM))]
    exact (move_seed W (Ti i) _ _ R.L _ _ _ _ hW (hTi i) hgr (A i).1.1 (B i).1.1 hm hn
      hL (A i).2.1 (B i).2.1 ham hbn heq).trans (he i)
  refine ⟨a, b, N, fun i ↦ ⟨(A i).1.1, (B i).1.1, (A i).2.2, (B i).2.2, (A i).2.1, (B i).2.1⟩, ?_⟩
  intro ℓ ℓ' hl hl' hr hr' hb₁ hb₂
  have grade₁ := (hR ℓ hl hr.1 hr.2.1).1
  have grade₂ := (hR ℓ' hl' hr'.1 hr'.2.1).1
  have pair := matching_window_pair hmonsky R hR I hI ℓ ℓ' hl hr.1 hr.2.1 hl' hr'.1 hr'.2.1
  have lc := prime_six hl hr.1
  have lc' := prime_six hl' hr'.1
  have hla (i) := cp hl (A i).1.1 ((A i).1.2.trans (le_max_left _ _)) hb₁
  have hlb (i) := cp hl' (B i).1.1 ((B i).1.2.trans (le_max_left _ _)) hb₂
  have hlM := cp hl hM (le_max_right _ _) hb₁
  have hlM' := cp hl' hM (le_max_right _ _) hb₂
  constructor
  · apply res 0 ℓ ℓ' hl.pos hl'.pos (by simpa using axis_grade lc lc' grade₁ grade₂)
      (hla 0) (hlb 0) hlM hlM'
    simpa only [Ti, T, Fin.val_zero, ite_true, axis_action, X] using pair.1
  · intro r r' hpr hpr' hsr hsr' hb₃ hb₄ hne hne'
    have rc := prime_six hpr hsr.1
    have rc' := prime_six hpr' hsr'.1
    have hrg := (hR r hpr hsr.1 hsr.2.1).1
    have hrg' := (hR r' hpr' hsr'.1 hsr'.2.1).1
    have hm := axis_grade (lc.mul_left rc) (lc'.mul_left rc') (grade₁.mul hrg) (grade₂.mul hrg')
    rw [Nat.mul_assoc, Nat.mul_assoc]
    apply res 1 _ _ (Nat.mul_pos hl.pos hpr.pos) (Nat.mul_pos hl'.pos hpr'.pos)
      (by simpa [pow_two] using hm)
      ((hla 1).mul_left (cp hpr (A 1).1.1 ((A 1).1.2.trans (le_max_left _ _)) hb₃))
      ((hlb 1).mul_left (cp hpr' (B 1).1.1 ((B 1).1.2.trans (le_max_left _ _)) hb₄))
      (hlM.mul_left (cp hpr hM (le_max_right _ _) hb₃))
      (hlM'.mul_left (cp hpr' hM (le_max_right _ _) hb₄))
    have ht := (tensor_action_mul T T (units_of_grade hT) (units_of_grade hT)).1
    change heckeTensorAction (axis _ _) X = heckeTensorAction (heckeTensorMul T T) X
    rw [ht, LinearMap.comp_apply, axis_action]
    simpa only [T, axis_action, X] using pair.2 r r' hpr hsr.1 hsr.2.1 hpr' hsr'.1 hsr'.2.1
      hne.symm hne'.symm

end PartitionParityEtaPowers.Rows
