/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Inputs.Modular
public import PartitionParityEtaPowers.ShiftObjects

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import PartitionParityEtaPowers.Objectives.ShiftRank
import PartitionParityEtaPowers.Reduction.ComparisonGrade
import PartitionParityEtaPowers.Shifts.Contracts.EtaHeckeComp
import PartitionParityEtaPowers.Shifts.Contracts.HeckeShiftCoeff
import PartitionParityEtaPowers.Shifts.Contracts.HeckeTensorMulLexMax
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveShiftEqHeckeEntry
import PartitionParityEtaPowers.Shifts.Contracts.PrimitiveTensorSupport
import PartitionParityEtaPowers.Shifts.Contracts.TensorAction
import PartitionParityEtaPowers.Uniform.Contraction
import PartitionParityEtaPowers.Uniform.HeckeWindow

/-! # Joint high rank on the two distinct truncated spaces -/

public section

noncomputable section

open scoped TensorProduct

namespace PartitionParityEtaPowers

private lemma coprime_six_congr {m n : ℕ} (h : m ≡ n [MOD 24]) :
    m.Coprime 6 ↔ n.Coprime 6 := by
  have h₆ : m % 6 = n % 6 := h.of_dvd (by decide)
  change m.gcd 6 = 1 ↔ n.gcd 6 = 1
  rw [Nat.gcd_comm m 6, Nat.gcd_rec 6 m, Nat.gcd_comm n 6, Nat.gcd_rec 6 n, h₆]

private lemma heckeIndex_grade {t b e : ℕ} (ht : t.Coprime 6) (hb : b.Coprime 6)
    (he : e ∈ (t.gcd b).divisors) :
    (t * b / e ^ 2).Coprime 6 ∧ t * b / e ^ 2 ≡ t * b [MOD 24] := by
  have het := (Nat.dvd_of_mem_divisors he).trans (Nat.gcd_dvd_left t b)
  have heb := (Nat.dvd_of_mem_divisors he).trans (Nat.gcd_dvd_right t b)
  have hsq : e ^ 2 ∣ t * b := by simpa [pow_two] using mul_dvd_mul het heb
  refine ⟨(ht.mul_left hb).of_dvd_left (Nat.div_dvd_of_dvd hsq), ?_⟩
  have he₂ : e ^ 2 ≡ 1 [MOD 24] := by
    simpa only [pow_two] using Reduction.mul_self_modEq_one (ht.of_dvd_left het)
  have h := (Nat.ModEq.refl (t * b / e ^ 2)).mul he₂
  rw [Nat.div_mul_cancel hsq, mul_one] at h
  exact h.symm

private def diagonalMul (t : ℕ) (W : HeckeTensor) : HeckeTensor :=
  heckeTensorMul (Finsupp.single (t, t) 1) W

private lemma diagonalMul_sum (t : ℕ) (W : HeckeTensor) :
    diagonalMul t W = ∑ ac ∈ W.support, ∑ e ∈ (t.gcd ac.1).divisors,
      ∑ f ∈ (t.gcd ac.2).divisors,
        Finsupp.single (t * ac.1 / e ^ 2, t * ac.2 / f ^ 2) (W ac) := by
  simp [diagonalMul, heckeTensorMul, Finsupp.sum]

private lemma diagonalMul_grades (t : ℕ) (ht : t.Coprime 6) (W : HeckeTensor) (h₁ h₂ : ℕ)
    (hW : ∀ ac ∈ W.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6 ∧
      ac.1 ≡ h₁ [MOD 24] ∧ ac.2 ≡ h₂ [MOD 24]) :
    ∀ ac ∈ (diagonalMul t W).support, ac.1.Coprime 6 ∧ ac.2.Coprime 6 ∧
      ac.1 ≡ t * h₁ [MOD 24] ∧ ac.2 ≡ t * h₂ [MOD 24] := by
  intro ac hac
  rw [diagonalMul_sum] at hac
  obtain ⟨bd, hbd, hb⟩ := Finsupp.mem_support_finsetSum ac hac
  obtain ⟨e, he, hf⟩ := Finsupp.mem_support_finsetSum ac hb
  obtain ⟨f, hf', hsingle⟩ := Finsupp.mem_support_finsetSum ac hf
  have hne : W bd ≠ 0 := Finsupp.mem_support_iff.mp hbd
  rw [Finsupp.support_single _ hne, Finset.mem_singleton] at hsingle
  subst ac
  obtain ⟨hbl, hbr, hgl, hgr⟩ := hW bd hbd
  obtain ⟨hl, hle⟩ := heckeIndex_grade ht hbl he
  obtain ⟨hr, hre⟩ := heckeIndex_grade ht hbr hf'
  exact ⟨hl, hr, hle.trans (hgl.mul_left t), hre.trans (hgr.mul_left t)⟩

private lemma diagonalMul_top (t : ℕ) (ht : 0 < t) (W : HeckeTensor) (top : ℕ × ℕ)
    (hW : ∀ ac ∈ W.support, 0 < ac.1 ∧ 0 < ac.2)
    (hmem : W top = 1) (hmax : ∀ ac ∈ W.support, toLex ac ≤ toLex top) :
    diagonalMul t W (t * top.1, t * top.2) = 1 ∧
    ∀ ac ∈ (diagonalMul t W).support, toLex ac ≤ toLex (t * top.1, t * top.2) := by
  refine heckeTensorMul_lexMax _ W (t, t) top ?_ hW (by simp) ?_ (by simp) hmax
  · simp [ht]
  · simp [Finsupp.mem_support_iff, hmem]

private abbrev SeriesTensor := EtaForm ⊗[ZMod 2] EtaForm

private def actionLinear : HeckeTensor →ₗ[ZMod 2] (SeriesTensor →ₗ[ZMod 2] SeriesTensor) :=
  Finsupp.lsum (ZMod 2) fun ac ↦ LinearMap.id.smulRight
    (TensorProduct.map (etaHecke ac.1) (etaHecke ac.2))

/-- Multiplication by `T_t ⊗ T_t` acts by applying `T_t` to both series factors.
Used in `eq:goodpairs`. -/
private lemma diagonalMul_action (t : ℕ) (ht : 0 < t) (ht₆ : t.Coprime 6) (W : HeckeTensor)
    (hW : ∀ ac ∈ W.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6) (K : SeriesTensor) :
    heckeTensorAction (diagonalMul t W) K =
      TensorProduct.map (etaHecke t) (etaHecke t) (heckeTensorAction W K) := by
  change actionLinear (diagonalMul t W) K = TensorProduct.map (etaHecke t) (etaHecke t)
    ((∑ ac ∈ W.support, W ac • TensorProduct.map (etaHecke ac.1) (etaHecke ac.2)) K)
  simp only [diagonalMul_sum, map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun ac hac ↦ ?_
  obtain ⟨hl, hr⟩ := hW ac hac
  have hlpos : 0 < ac.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hl
  have hrpos : 0 < ac.2 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr
  have hcomp : (TensorProduct.map (etaHecke t) (etaHecke t)).comp
      (TensorProduct.map (etaHecke ac.1) (etaHecke ac.2)) =
      ∑ e ∈ (t.gcd ac.1).divisors, ∑ f ∈ (t.gcd ac.2).divisors,
        TensorProduct.map (etaHecke (t * ac.1 / e ^ 2)) (etaHecke (t * ac.2 / f ^ 2)) := by
    rw [← TensorProduct.map_comp, (etaHecke_comp_divisorSum t ac.1 ht hlpos ht₆ hl).1,
      (etaHecke_comp_divisorSum t ac.2 ht hrpos ht₆ hr).1]
    apply TensorProduct.ext'
    intro u v
    simp only [TensorProduct.map_tmul, LinearMap.sum_apply, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum]
    exact Finset.sum_comm
  simp only [actionLinear, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    LinearMap.smul_apply, ← Finset.smul_sum, ← LinearMap.sum_apply, ← hcomp, LinearMap.comp_apply]

private abbrev shiftExponents (a : ℕ) : Finset ℕ := (Finset.Ioo 0 a).filter fun j ↦ j ≡ 5 [MOD 24]

private lemma etaPower_mem_trunc {a b j : ℕ} (hj : 0 < j) (hja : j < a) (hjb : j % 24 = b) :
    etaSeries ^ j ∈ etaTrunc a b :=
  Submodule.subset_span ⟨⟨⟨j, hja⟩, hj, hjb⟩, rfl⟩

private def liftHeckePower (hMonsky : Inputs.EtaMonskyDegreeBound) {a b j t : ℕ}
    (hb : b.Coprime 6) (ht : t.Coprime 6) (ht₁ : t ≡ 1 [MOD 24]) (hb₂₄ : b < 24)
    (hj : 0 < j) (hja : j < a) (hjb : j % 24 = b) : etaTrunc a b :=
  ⟨etaHecke t (etaSeries ^ j), by
    have htb : (t * b) % 24 = b := by
      simpa only [Nat.ModEq, one_mul, Nat.mod_eq_of_lt hb₂₄] using ht₁.mul_right b
    simpa only [htb] using etaHecke_mem_trunc hMonsky a b t hb ht (etaPower_mem_trunc hj hja hjb)⟩

/-- Lift each pure summand separately into the grade-five and grade-eleven windows.
Used in `eq:goodpairs`. -/
private lemma liftShiftTensor (hMonsky : Inputs.EtaMonskyDegreeBound) (a : ℕ)
    (ha : a ≡ 16 [MOD 24]) (L : HeckeTensor)
    (hL : ∀ ac ∈ L.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6 ∧
      ac.1 ≡ 1 [MOD 24] ∧ ac.2 ≡ 1 [MOD 24]) :
    ∃ A : etaTrunc a 5 ⊗[ZMod 2] etaTrunc a 11,
      TensorProduct.map (etaTrunc a 5).subtype (etaTrunc a 11).subtype A =
        heckeTensorAction L (etaShiftTensor a (shiftExponents a)) := by
  let u (ac : L.support) (j : shiftExponents a) : etaTrunc a 5 :=
    let hj := Finset.mem_filter.mp j.property
    let hi := Finset.mem_Ioo.mp hj.1
    let hc := hL ac ac.property
    liftHeckePower hMonsky (by decide) hc.1 hc.2.2.1 (by decide) hi.1 hi.2 hj.2
  let v (ac : L.support) (j : shiftExponents a) : etaTrunc a 11 :=
    let hj := Finset.mem_filter.mp j.property
    let hi := Finset.mem_Ioo.mp hj.1
    let hc := hL ac ac.property
    liftHeckePower hMonsky (by decide) hc.2.1 hc.2.2.2 (by decide)
      (Nat.sub_pos_of_lt hi.2) (Nat.sub_lt (hi.1.trans hi.2) hi.1)
      (ha.sub hi.2.le (by decide) hj.2)
  refine ⟨∑ ac ∈ L.support.attach, L ac • ∑ j ∈ (shiftExponents a).attach,
    u ac j ⊗ₜ[ZMod 2] v ac j, ?_⟩
  simp only [map_sum, map_smul, TensorProduct.map_tmul, Submodule.subtype_apply, u, v,
    liftHeckePower, heckeTensorAction, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, etaShiftTensor]
  rw [Finset.sum_comm]
  rw [Finset.sum_attach L.support (fun ac ↦ L ac • ∑ j ∈ (shiftExponents a).attach,
    (etaHecke ac.1) (etaSeries ^ j.val) ⊗ₜ[ZMod 2] (etaHecke ac.2) (etaSeries ^ (a - j.val)))]
  refine Finset.sum_congr rfl fun ac _ ↦ ?_
  rw [Finset.sum_attach (shiftExponents a) (fun j ↦
    (etaHecke ac.1) (etaSeries ^ j) ⊗ₜ[ZMod 2] (etaHecke ac.2) (etaSeries ^ (a - j))),
    Finset.smul_sum]

private lemma jointEval_subtype {U V : Submodule (ZMod 2) EtaForm} (d s : ℕ)
    (A : U ⊗[ZMod 2] V) :
    TensorProduct.dualDistrib (ZMod 2) U V (etaEval U d ⊗ₜ[ZMod 2] etaEval V s) A =
      etaTensorCoeff d s (TensorProduct.map U.subtype V.subtype A) := by
  have h : TensorProduct.dualDistrib (ZMod 2) U V (etaEval U d ⊗ₜ[ZMod 2] etaEval V s) =
      (etaTensorCoeff d s).comp (TensorProduct.map U.subtype V.subtype) := by
    apply TensorProduct.ext'
    intro u v
    simp [TensorProduct.dualDistrib_apply, etaEval, etaTensorCoeff]
  exact LinearMap.congr_fun h A

private lemma jointCoeff_hecke_of_coprime (t d s : ℕ) (hd : t.Coprime d) (hs : t.Coprime s)
    (K : SeriesTensor) :
    etaTensorCoeff d s (TensorProduct.map (etaHecke t) (etaHecke t) K) =
      etaTensorCoeff (t * d) (t * s) K := by
  have h : (etaTensorCoeff d s).comp (TensorProduct.map (etaHecke t) (etaHecke t)) =
      etaTensorCoeff (t * d) (t * s) := by
    apply TensorProduct.ext'
    intro f g
    simp [etaTensorCoeff, etaHecke, show t.gcd d = 1 from hd, show t.gcd s = 1 from hs]
  exact LinearMap.congr_fun h K

private lemma etaXY_eq : etaXY = etaHecke 91 := by
  simpa [etaXY] using
    (etaHecke_comp_divisorSum 7 13 (by decide) (by decide) (by decide) (by decide)).1

private def xyContraction {U V : Submodule (ZMod 2) EtaForm} (A : U ⊗[ZMod 2] V) :
    Module.Dual (ZMod 2) EtaForm →ₗ[ZMod 2] EtaForm :=
  dualTensorHom (ZMod 2) (Module.Dual (ZMod 2) EtaForm) EtaForm
    (TensorProduct.map ((Module.Dual.eval (ZMod 2) EtaForm).comp (etaXY.domRestrict U))
      (etaXY.domRestrict V) A)

/-- The contraction lands in the image of the right window under `xy`. Used in `eq:goodpairs`. -/
private lemma xyContraction_finiteRange {U V : Submodule (ZMod 2) EtaForm}
    [FiniteDimensional (ZMod 2) V] (A : U ⊗[ZMod 2] V) :
    FiniteDimensional (ZMod 2) (xyContraction A).range := by
  have h : (xyContraction A).range ≤ (etaXY.domRestrict V).range := by
    rintro z ⟨φ, rfl⟩
    induction A using TensorProduct.inductionOn with
    | tmul u v =>
      simpa [xyContraction, dualTensorHom_apply] using
        (etaXY.domRestrict V).mem_range_self (φ (etaXY u) • v)
    | add f g hf hg =>
      simpa only [xyContraction, map_add, LinearMap.add_apply] using
        Submodule.add_mem _ hf hg
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

private lemma xySample_eq_coeff {U V : Submodule (ZMod 2) EtaForm} (A : U ⊗[ZMod 2] V)
    (d s : ℕ) : PowerSeries.coeff s (xyContraction A (PowerSeries.coeff d)) =
      etaTensorCoeff d s
        (TensorProduct.map etaXY etaXY (TensorProduct.map U.subtype V.subtype A)) := by
  induction A using TensorProduct.inductionOn with
  | tmul u v => simp [xyContraction, etaTensorCoeff, dualTensorHom_apply]
  | add f g hf hg =>
    simpa only [xyContraction, map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hf hg

private lemma power_four_grade {k : ℕ} (hk : 2 ≤ k) : 4 ^ k ≡ 16 [MOD 24] := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction i with
  | zero => decide
  | succ i hi =>
    rw [Nat.add_succ, pow_succ]
    exact (hi.mul_right 4).trans (by decide)

/-- The tensor controlling the prime-pair evaluations in `th:comparison` lives on two windows. -/
@[blueprint "lem_uniform_small_tensor"]
theorem exists_smallTensor_highRank
    (hLevelNineModularity : Inputs.LevelNineModularity)
    (hGammaOneIntegralTransport : Inputs.GammaOneIntegralTransport)
    (hGammaOneSturmModTwo : Inputs.GammaOneSturmModTwo)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (D : LocalData) (hD : D.Restricted) (t : ℕ) (ht : 0 < t) (htg : t ≡ D.g [MOD 24])
    (htM : t.Coprime (6 * D.M)) :
    ∃ α : ℝ, 0 < α ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let a := 4 ^ k
      ∃ A : etaTrunc a 5 ⊗[ZMod 2] etaTrunc a 11, α * a ≤ (etaXYTensorRank A : ℝ) ∧
        ∀ p q : ℕ, p.Prime → q.Prime → p ≡ 5 [MOD 24] → q ≡ 11 [MOD 24] →
          ¬ p ∣ t * D.M → ¬ q ∣ t * D.M →
            TensorProduct.dualDistrib (ZMod 2) (etaTrunc a 5) (etaTrunc a 11)
              (etaEval (etaTrunc a 5) p ⊗ₜ[ZMod 2] etaEval (etaTrunc a 11) q) A =
                shiftSum D.F D.S a (t * p) (t * q) := by
  let W := heckeTensorCoeff D.F D.S
  let L := diagonalMul t W
  let V := diagonalMul 91 L
  let top := (shiftBound D.F D.S, D.F.sup id)
  obtain ⟨hW, hWmax, hWtop, _⟩ := primitiveTensor_support_lexMax D hD
  have hWgrades : ∀ ac ∈ W.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6 ∧
      ac.1 ≡ D.g [MOD 24] ∧ ac.2 ≡ D.g [MOD 24] := by
    intro ac hac
    obtain ⟨_, _, _, _, h₁, h₂⟩ := hW ac hac
    exact ⟨(coprime_six_congr h₁).2 D.unit_grade, (coprime_six_congr h₂).2 D.unit_grade, h₁, h₂⟩
  have ht₆ := htM.of_dvd_right (dvd_mul_right 6 D.M)
  have htM' := htM.of_dvd_right (dvd_mul_left D.M 6)
  have htg₁ : t * D.g ≡ 1 [MOD 24] :=
    (htg.mul_right D.g).trans (Reduction.mul_self_modEq_one D.unit_grade)
  have hLgrades : ∀ ac ∈ L.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6 ∧
      ac.1 ≡ 1 [MOD 24] ∧ ac.2 ≡ 1 [MOD 24] := by
    intro ac hac
    obtain ⟨h₁, h₂, h₃, h₄⟩ := diagonalMul_grades t ht₆ W D.g D.g hWgrades ac hac
    exact ⟨h₁, h₂, h₃.trans htg₁, h₄.trans htg₁⟩
  have hVgrades : ∀ ac ∈ V.support, ac.1.Coprime 6 ∧ ac.2.Coprime 6 ∧
      ac.1 ≡ 19 [MOD 24] ∧ ac.2 ≡ 19 [MOD 24] := by
    intro ac hac
    obtain ⟨h₁, h₂, h₃, h₄⟩ := diagonalMul_grades 91 (by decide) L 1 1 hLgrades ac hac
    exact ⟨h₁, h₂, h₃.trans (by decide), h₄.trans (by decide)⟩
  -- The leading support pair keeps coefficient one under both formal products.
  have hWpos : ∀ ac ∈ W.support, 0 < ac.1 ∧ 0 < ac.2 := by
    intro ac hac
    exact ⟨(hW ac hac).1, (hW ac hac).2.1⟩
  obtain ⟨hLtop, hLmax⟩ := diagonalMul_top t ht W top hWpos hWtop hWmax
  have hLpos : ∀ ac ∈ L.support, 0 < ac.1 ∧ 0 < ac.2 := by
    intro ac hac
    obtain ⟨h₁, h₂, _, _⟩ := hLgrades ac hac
    exact ⟨Nat.pos_of_ne_zero fun h ↦ by simp [h] at h₁,
      Nat.pos_of_ne_zero fun h ↦ by simp [h] at h₂⟩
  obtain ⟨hVtop, _⟩ := diagonalMul_top 91 (by decide) L _ hLpos hLtop hLmax
  have hV : V ≠ 0 := by
    intro h
    change V (91 * (t * top.1), 91 * (t * top.2)) = 1 at hVtop
    simp [h] at hVtop
  obtain ⟨α, hα, L₀, hrank⟩ := heckeShiftMatrix_rank_lower_bound hLevelNineModularity
    hGammaOneIntegralTransport hGammaOneSturmModTwo V hV 19 19 hVgrades
    1 1 1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨α, hα, max 2 L₀, fun k hk ↦ ?_⟩
  dsimp only
  let a := 4 ^ k
  have ha := power_four_grade ((le_max_left 2 L₀).trans hk)
  have hpow (j : ℕ) : j ≤ 4 ^ j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      have hp : 0 < (4 : ℕ) ^ j := pow_pos (by decide) _
      omega
  have ha₀ : L₀ ≤ a := (le_max_right 2 L₀).trans (hk.trans (hpow k))
  obtain ⟨A, hA⟩ := liftShiftTensor hMonskyDegreeBound a ha L hLgrades
  refine ⟨A, ?_, ?_⟩
  · let R := heckeShiftMatrix V a 19 19 1 1 1
    let T := xyContraction A
    let : FiniteDimensional (ZMod 2) T.range := xyContraction_finiteRange A
    let u (d : shiftIndices a (5 * 19) 1 1) : Module.Dual (ZMod 2) EtaForm := PowerSeries.coeff d
    let v (s : shiftIndices a (11 * 19) 1 1) : Module.Dual (ZMod 2) EtaForm := PowerSeries.coeff s
    have hR : R = Matrix.of fun d s ↦ v s (T (u d)) := by
      ext d s
      have hd := Finset.mem_filter.mp d.property
      have hs := Finset.mem_filter.mp s.property
      have hdpos := (Finset.mem_Icc.mp hd.1).1
      have hspos := (Finset.mem_Icc.mp hs.1).1
      change heckeShiftEntry V a d s =
        PowerSeries.coeff s.val (xyContraction A (PowerSeries.coeff d.val))
      rw [xySample_eq_coeff, hA, etaXY_eq]
      have hentry := (heckeShiftEntry_eq_tensorCoeff V (fun ac h ↦
        ⟨(hVgrades ac h).1, (hVgrades ac h).2.1⟩) a d s hdpos hspos).2
        19 19 (fun ac h ↦ (hVgrades ac h).2.2) ha hd.2.1 hs.2.1
      rw [hentry, diagonalMul_action 91 (by decide) (by decide) L
        (fun ac h ↦ ⟨(hLgrades ac h).1, (hLgrades ac h).2.1⟩)]
    have hup := sampled_rank_le_finrank_range T u v
    rw [← hR] at hup
    change R.rank ≤ etaXYTensorRank A at hup
    exact (hrank a ha₀ ⟨k, rfl⟩).trans (by exact_mod_cast hup)
  · intro p q hp hq hp₅ hq₁₁ hpM hqM
    have hp' := hp.coprime_iff_not_dvd.mpr hpM
    have hq' := hq.coprime_iff_not_dvd.mpr hqM
    have hpₜ : t.Coprime p := (hp'.of_dvd_right (dvd_mul_right t D.M)).symm
    have hqₜ : t.Coprime q := (hq'.of_dvd_right (dvd_mul_right t D.M)).symm
    have hp'ₘ : p.Coprime D.M := hp'.of_dvd_right (dvd_mul_left D.M t)
    have hq'ₘ : q.Coprime D.M := hq'.of_dvd_right (dvd_mul_left D.M t)
    have hd := Nat.mul_pos ht hp.pos
    have hs := Nat.mul_pos ht hq.pos
    rw [jointEval_subtype, hA, diagonalMul_action t ht ht₆ W
      (fun ac h ↦ ⟨(hWgrades ac h).1, (hWgrades ac h).2.1⟩),
      jointCoeff_hecke_of_coprime t p q hpₜ hqₜ,
      shiftSum_eq_heckeShiftEntry_of_coprime D hD a _ _ hd hs
        ((htM'.mul_left hp'ₘ).mul_left (htM'.mul_left hq'ₘ))]
    exact ((heckeShiftEntry_eq_tensorCoeff W (fun ac h ↦
      ⟨(hWgrades ac h).1, (hWgrades ac h).2.1⟩) a (t * p) (t * q) hd hs).2
      D.g D.g (fun ac h ↦ (hWgrades ac h).2.2) ha
      (by simpa only [Nat.mul_comm D.g 5] using htg.mul hp₅)
      (by simpa only [Nat.mul_comm D.g 11] using htg.mul hq₁₁)).symm

end PartitionParityEtaPowers
