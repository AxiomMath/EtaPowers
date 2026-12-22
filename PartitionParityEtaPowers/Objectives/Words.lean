/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import PartitionParityEtaPowers.TraceAlgebra
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import PartitionParityEtaPowers.Trace.Words.CH
import PartitionParityEtaPowers.Trace.Words.Filtration
import PartitionParityEtaPowers.Trace.Words.Growth

/-!
# Words

The statement of manuscript result `lem:words`.
-/

public section

namespace PartitionParityEtaPowers

private theorem words_mul_mem {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (E : Subalgebra R S) (I J : Ideal R) {a b : S}
    (ha : a ∈ I • E.toSubmodule) (hb : b ∈ J • E.toSubmodule) :
    a * b ∈ (I * J) • E.toSubmodule := by
  refine Submodule.smul_induction_on ha (p := fun v ↦ v * b ∈ (I * J) • E.toSubmodule) ?_ ?_
  · intro r hr v hv
    refine Submodule.smul_induction_on hb
      (p := fun w ↦ (r • v) * w ∈ (I * J) • E.toSubmodule) ?_ ?_
    · intro s hs w hw
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) (E.mul_mem hv hw)
    · intro w₁ w₂ hw₁ hw₂
      rw [mul_add]
      exact Submodule.add_mem _ hw₁ hw₂
  · intro v₁ v₂ hv₁ hv₂
    rw [add_mul]
    exact Submodule.add_mem _ hv₁ hv₂

/-- `lem:words`: for positive odd `r` and `s`, a word in `H`, `G` and their inverses of
cyclotomic grade `1` has difference from `1` in `xyE`, and leading term `x^r y^s (HG + GH)`
modulo `(x,y)^(r+s+2) E`. Ideal extensions to `E` are viewed inside the trace algebra. -/
@[blueprint "lem_words"]
theorem exists_word_with_leading_commutator {Γ B R A : Type*}
    [Group Γ] [CommGroup B] [CommRing R] [CommRing A] [Algebra R A] [CharP A 2]
    (t : GroupTrace Γ A) (χ : Γ →* B) (H G : Γ) (x y : R)
    (htH : t H = algebraMap R A x) (htG : t G = algebraMap R A y)
    (htHG : ∃ c : R, t (H * G) = algebraMap R A (x * y * c))
    (r s : ℕ) (hr : Odd r) (hs : Odd s) :
    let E := (t.wordAlgebra R H G).toSubmodule
    let m : Ideal R := Ideal.span {x, y}
    let D := t.groupImage H * t.groupImage G + t.groupImage G * t.groupImage H
    ∃ U ∈ Subgroup.closure ({H, G} : Set Γ), χ U = 1 ∧
      t.groupImage U + 1 ∈ (Ideal.span {x * y} : Ideal R) • E ∧
      (t.groupImage U + 1) - (x ^ r * y ^ s) • D ∈ m ^ (r + s + 2) • E := by
  intro E m D
  let S := t.wordAlgebra R H G
  let K := Subgroup.closure ({H, G} : Set Γ)
  let J : Ideal R := Ideal.span {x * y}
  let Good (a b : ℕ) : Prop := ∃ U ∈ K, χ U = 1 ∧ t.groupImage U + 1 ∈ J • E ∧
    (t.groupImage U + 1) - (x ^ a * y ^ b) • D ∈ m ^ (a + b + 2) • E
  obtain ⟨hwords, hD, _⟩ := Trace.word_algebra_filtration t H G x y htH htG htHG
  have hneg (z : t.TraceAlgebra) : -z = z := by
    rw [← one_smul A z, ← neg_smul, CharTwo.neg_eq]
  have hdouble (z : t.TraceAlgebra) : z + z = 0 := by
    simpa only [hneg] using add_neg_cancel z
  have hsquare (g : Γ) : t.groupImage g ^ 2 = 1 + t g • t.groupImage g := by
    have h := congrArg (fun z ↦ z * t.groupImage g) ((Trace.trace_algebra_relations t).1 g)
    simp only [add_mul, ← map_mul t.groupImage g⁻¹ g, inv_mul_cancel, map_one,
      smul_mul_assoc, one_mul] at h
    simpa only [pow_two, sub_eq_add_neg, hneg, add_comm] using eq_sub_of_add_eq h
  have hinv_sq (g : Γ) : t.groupImage g ^ 2 * t.groupImage g⁻¹ ^ 2 = 1 := by
    have h : t.groupImage g * t.groupImage g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc
      _ = t.groupImage g * (t.groupImage g * t.groupImage g⁻¹) * t.groupImage g⁻¹ := by
        simp only [pow_two, mul_assoc]
      _ = 1 := by rw [h, mul_one, h]
  have hH : H ∈ K := Subgroup.subset_closure (by simp)
  have hG : G ∈ K := Subgroup.subset_closure (by simp)
  have hx : x ∈ m := Ideal.subset_span (by simp)
  have hy : y ∈ m := Ideal.subset_span (by simp)
  have hright (I : Ideal R) {a c : t.TraceAlgebra} (ha : a ∈ I • E) (hc : c ∈ E) :
      a * c ∈ I • E := by
    have hc' : c ∈ (1 : Ideal R) • E := by simpa only [one_smul] using hc
    simpa only [mul_one] using words_mul_mem S I 1 ha hc'
  have hinv_err (g : Γ) (hg : g ∈ K) (z : R) (hz : z ∈ m)
      (htg : t g = algebraMap R A z) : t.groupImage g⁻¹ ^ 2 - 1 ∈ m • E := by
    have hterm : 1 - t.groupImage g ^ 2 ∈ m • E := by
      rw [hsquare, htg, IsScalarTower.algebraMap_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
      exact Submodule.neg_mem _ (Submodule.smul_mem_smul hz (hwords g hg))
    have hinv_mem : t.groupImage g⁻¹ ^ 2 ∈ S :=
      pow_mem (show t.groupImage g⁻¹ ∈ S from hwords _ (K.inv_mem hg)) 2
    simpa only [sub_mul, one_mul, hinv_sq] using hright m hterm hinv_mem
  have hbase : Good 1 1 := by
    -- The commutator of the squares has leading term `xyD`.
    let U := H ^ 2 * G ^ 2 * (H⁻¹) ^ 2 * (G⁻¹) ^ 2
    let P := t.groupImage H
    let Q := t.groupImage G
    let Pi := t.groupImage H⁻¹ ^ 2
    let Qi := t.groupImage G⁻¹ ^ 2
    let V := Pi * Qi
    let L := (x * y) • D
    have hU : U ∈ K :=
      K.mul_mem (K.mul_mem (K.mul_mem (pow_mem hH 2) (pow_mem hG 2))
        (pow_mem (K.inv_mem hH) 2)) (pow_mem (K.inv_mem hG) 2)
    have hχ : χ U = 1 := by
      simp only [U, map_mul, map_pow, map_inv, inv_pow]
      rw [mul_right_comm (χ H ^ 2), mul_inv_cancel, one_mul, mul_inv_cancel]
    have hPi : Pi ∈ S := pow_mem (show t.groupImage H⁻¹ ∈ S from hwords _ (K.inv_mem hH)) 2
    have hQi : Qi ∈ S := pow_mem (show t.groupImage G⁻¹ ∈ S from hwords _ (K.inv_mem hG)) 2
    have hV : V ∈ E := S.mul_mem hPi hQi
    have hPsq : P ^ 2 = 1 + x • P := by
      simpa only [P, htH, IsScalarTower.algebraMap_smul] using hsquare H
    have hQsq : Q ^ 2 = 1 + y • Q := by
      simpa only [Q, htG, IsScalarTower.algebraMap_smul] using hsquare G
    have hlead : P ^ 2 * Q ^ 2 + Q ^ 2 * P ^ 2 = L := by
      rw [hPsq, hQsq]
      calc
        _ = ((x • P) * (y • Q) + (y • Q) * (x • P)) +
            ((1 + 1) + (x • P + x • P) + (y • Q + y • Q)) := by
          simp only [mul_add, add_mul, mul_one, one_mul]
          abel
        _ = L := by
          simp only [hdouble, add_zero, smul_mul_smul, mul_comm y x, ← smul_add]
          rfl
    have hcancel : (Q ^ 2 * P ^ 2) * V = 1 := by
      have hP : P ^ 2 * Pi = 1 := hinv_sq H
      have hQ : Q ^ 2 * Qi = 1 := hinv_sq G
      rw [show (Q ^ 2 * P ^ 2) * V = Q ^ 2 * (P ^ 2 * Pi) * Qi by simp [V, mul_assoc],
        hP, mul_one, hQ]
    have hUeq : t.groupImage U + 1 = L * V := by
      rw [← hlead, add_mul, hcancel]
      simp only [U, V, P, Q, Pi, Qi, map_mul, map_pow, mul_assoc]
    have hLJ : L ∈ J • E :=
      Submodule.smul_mem_smul (Ideal.subset_span (by simp)) (Submodule.smul_le_right hD)
    have hL3 : L ∈ m ^ 3 • E := by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, Submodule.mul_smul, pow_one]
      exact Submodule.smul_mem_smul (by rw [pow_two]; exact Ideal.mul_mem_mul hx hy) hD
    have hVerr : V - 1 ∈ m • E := by
      have hprod := hright m (hinv_err H hH x hx htH) hQi
      have hsum := Submodule.add_mem _ hprod (hinv_err G hG y hy htG)
      change (Pi - 1) * Qi + (Qi - 1) ∈ m • E at hsum
      convert hsum using 1
      dsimp only [V]
      noncomm_ring
    refine ⟨U, hU, hχ, ?_, ?_⟩
    · rw [hUeq]
      exact hright J hLJ hV
    · rw [hUeq, pow_one, pow_one]
      change L * V - L ∈ m ^ 4 • E
      rw [show L * V - L = L * (V - 1) by rw [mul_sub, mul_one],
        show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one]
      exact words_mul_mem S _ _ hL3 hVerr
  have hstep (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : Good a b) :
      Good (a + 2) b ∧ Good a (b + 2) := by
    obtain ⟨U, hU, hχ, hxy, herr⟩ := h
    obtain ⟨h₁, h₂⟩ := Trace.word_double_conjugation t χ H G x y htH htG htHG a b ha hb
      U hU hχ hxy herr
    exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩
  have hfirst (a : ℕ) : Good (1 + a * 2) 1 := by
    induction a with
    | zero => exact hbase
    | succ a ih =>
      simpa only [Nat.succ_mul, ← Nat.add_assoc] using
        (hstep (1 + a * 2) 1 (by omega) (by decide) ih).1
  have hboth (a b : ℕ) : Good (1 + a * 2) (1 + b * 2) := by
    induction b with
    | zero => exact hfirst a
    | succ b ih =>
      simpa only [Nat.succ_mul, ← Nat.add_assoc] using
        (hstep (1 + a * 2) (1 + b * 2) (by omega) (by omega) ih).2
  have hr' : 1 + r / 2 * 2 = r := by rw [Nat.add_comm 1, Nat.div_two_mul_two_add_one_of_odd hr]
  have hs' : 1 + s / 2 * 2 = s := by rw [Nat.add_comm 1, Nat.div_two_mul_two_add_one_of_odd hs]
  change Good r s
  simpa only [hr', hs'] using hboth (r / 2) (s / 2)

end PartitionParityEtaPowers
