/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import PartitionParityEtaPowers.Shifts.EtaProfile

/-! # Support and independence of the monomials in the eta series -/

public section

namespace PartitionParityEtaPowers.Trace

/-- A residue modulo twenty-four is prime to six exactly when its representative is.
Used in `sec:translation`. -/
lemma mod24_coprime (m : ℕ) : (m % 24).Coprime 6 ↔ m.Coprime 6 := by
  have h := Nat.coprime_add_mul_left_left (m % 24) 6 (4 * (m / 24))
  rw [show m % 24 + 6 * (4 * (m / 24)) = m by omega] at h
  exact h.symm

private lemma power_coeffs (j : ℕ) : etaCoeff j j = 1 ∧
    ∀ n, etaCoeff j n ≠ 0 → j ≤ n ∧ n % 24 = j % 24 :=
  Shifts.etaCoeff_profile j

private lemma powers_independent : LinearIndependent (ZMod 2) (fun j : ℕ ↦ etaSeries ^ j) := by
  classical
  by_contra h
  obtain ⟨s, g, hsum, j, hj, hgj⟩ := not_linearIndependent_iff.mp h
  let t := s.filter fun n ↦ g n ≠ 0
  have ht : t.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hgj⟩⟩
  let m := t.min' ht
  have hm : m ∈ t := t.min'_mem ht
  have hms : m ∈ s := (Finset.mem_filter.mp hm).1
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm).2
  have hcoeff := congrArg (PowerSeries.coeff m (R := ZMod 2)) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single m] at hcoeff
  · have := (power_coeffs m).1
    change PowerSeries.coeff m (etaSeries ^ m) = 1 at this
    simp [map_smul, this, hgm] at hcoeff
  · intro i hi him
    by_cases hgi : g i = 0
    · simp [hgi]
    have hmi : m ≤ i := t.min'_le _ (Finset.mem_filter.mpr ⟨hi, hgi⟩)
    have hz : etaCoeff i m = 0 := by
      by_contra hc
      have := ((power_coeffs i).2 m hc).1
      omega
    simpa [map_smul, etaCoeff] using congrArg (fun z : ZMod 2 ↦ g i • z) hz
  · simp [hms]

/-- The coprime degree windows are nested as the cutoff increases. Used in `sec:translation`. -/
lemma etaCoprimeTrunc_mono : Monotone Inputs.etaCoprimeTrunc := by
  intro d e hde
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨⟨i.val, lt_of_lt_of_le i.isLt hde⟩, hi⟩, rfl⟩

/-- A coprime degree window is contained in the span of all powers prime to six.
Used in `sec:translation`. -/
lemma etaCoprimeTrunc_le_span (d : ℕ) : Inputs.etaCoprimeTrunc d ≤ Inputs.etaCoprimeSpan := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩

/-- Every form in the full coprime span belongs to some finite degree window.
Used in `sec:translation`. -/
lemma exists_etaCoprimeTrunc_of_mem {f : EtaForm} (hf : f ∈ Inputs.etaCoprimeSpan) :
    ∃ d, f ∈ Inputs.etaCoprimeTrunc d := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, hj⟩, rfl⟩ := hx
    exact ⟨j + 1, Submodule.subset_span ⟨⟨⟨j, Nat.lt_succ_self _⟩, hj⟩, rfl⟩⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add f g _ _ hf hg =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    exact ⟨max u v, Submodule.add_mem _ (etaCoprimeTrunc_mono (le_max_left u v) hu)
      (etaCoprimeTrunc_mono (le_max_right u v) hv)⟩
  | smul r f _ hf =>
    obtain ⟨u, hu⟩ := hf
    exact ⟨u, Submodule.smul_mem _ r hu⟩

private lemma grade_in_windows (b : ℕ) (hb : b.Coprime 6) {f : EtaForm} (hf : f ∈ etaGrade b) :
    ∃ d, f ∈ Inputs.etaCoprimeTrunc d := by
  apply exists_etaCoprimeTrunc_of_mem
  refine Submodule.span_mono ?_ hf
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  exact ⟨⟨j, (mod24_coprime j).mp (hj ▸ hb)⟩, rfl⟩

/-- The leading term of `C ^ j` is `q ^ j`, its support has grade `j`, and any finite-dimensional
space of a unit grade fits in a single Hecke window (`sec:translation`, `lem:kerthirteen`). -/
@[blueprint "lem_trace_eta_support"]
theorem eta_support :
    (∀ j : ℕ, etaCoeff j j = 1 ∧ ∀ n : ℕ, n < j ∨ n % 24 ≠ j % 24 → etaCoeff j n = 0) ∧
      LinearIndependent (ZMod 2) (fun j : ℕ ↦ etaSeries ^ j) ∧
      ∀ (b : ℕ) (V : Submodule (ZMod 2) EtaForm) [FiniteDimensional (ZMod 2) V],
        b.Coprime 6 → V ≤ etaGrade b → ∃ d : ℕ, V ≤ Inputs.etaCoprimeTrunc d := by
  classical
  refine ⟨fun j ↦ ⟨(power_coeffs j).1, fun n hn ↦ ?_⟩, powers_independent, ?_⟩
  · by_contra hc
    obtain ⟨h₁, h₂⟩ := (power_coeffs j).2 n hc
    omega
  · intro b V _ hb hV
    let : Finite V := Module.finite_of_finite (ZMod 2)
    let := Fintype.ofFinite V
    choose d hd using fun x : V ↦ grade_in_windows b hb (hV x.property)
    refine ⟨Finset.univ.sup d, fun x hx ↦ ?_⟩
    exact etaCoprimeTrunc_mono (Finset.le_sup (f := d) (Finset.mem_univ (⟨x, hx⟩ : V))) (hd ⟨x, hx⟩)

end PartitionParityEtaPowers.Trace
