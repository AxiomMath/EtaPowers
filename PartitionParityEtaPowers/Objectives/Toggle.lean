/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Defs.Filter
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith.Frontend
import PartitionParityEtaPowers.Trace.Completed.Lift
import PartitionParityEtaPowers.Trace.Completed.Realizes
import PartitionParityEtaPowers.Trace.Core.Cyclores
import PartitionParityEtaPowers.Trace.Core.EtaSupport
import PartitionParityEtaPowers.Trace.Core.ProTwo
import PartitionParityEtaPowers.Trace.Core.ProTwoGroup
import PartitionParityEtaPowers.Trace.Flip.Flip
import PartitionParityEtaPowers.Trace.Probability.CosetHaarRefinement
import PartitionParityEtaPowers.Trace.Probability.EtaHaarBridge
import PartitionParityEtaPowers.Trace.Probability.FiniteCosetHaar
import PartitionParityEtaPowers.Trace.Probability.FiniteGradeCoset
import PartitionParityEtaPowers.Trace.Probability.WindowEval

/-!
# Toggle

The statement of manuscript result `thm:toggle`.
-/

public section

open Filter
open scoped Topology

namespace PartitionParityEtaPowers

/-- A right translation in the subgroup that flips a bit divides the coset mass in half. Used in
`thm:toggle`. -/
private theorem toggle_coset_mass {G Ω : Type*} [Group G] [Finite G] [Finite Ω]
    [MeasurableSpace G] [DiscreteMeasurableSpace G]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (H : Subgroup G) (a v : G) (hv : v ∈ H) (e : G → Ω) (bit : Ω → ZMod 2)
    (hflip : ∀ σ : G, a⁻¹ * σ ∈ H → bit (e (σ * v)) + bit (e σ) = 1) :
    ((MeasureTheory.Measure.map e (Trace.finiteCosetHaar H a)) {z | bit z = 1}).toReal =
      (1 / 2 : ℝ) := by
  classical
  let C : Set G := {σ | a⁻¹ * σ ∈ H}
  let E : Set Ω := {z | bit z = 1}
  let D := C ∩ e ⁻¹' E
  let ρ : G ≃ G := Equiv.mulRight v
  have hpre : ρ ⁻¹' D = C \ D := by
    ext σ
    change (a⁻¹ * (σ * v) ∈ H ∧ bit (e (σ * v)) = 1) ↔
      a⁻¹ * σ ∈ H ∧ ¬ (a⁻¹ * σ ∈ H ∧ bit (e σ) = 1)
    rw [← mul_assoc, H.mul_mem_cancel_right hv]
    by_cases hσ : a⁻¹ * σ ∈ H
    · have hbit : ∀ x y : ZMod 2, x + y = 1 → (x = 1 ↔ y ≠ 1) := by decide
      simpa only [hσ, true_and] using hbit _ _ (hflip σ hσ)
    · simp [hσ]
  have hsame : (C \ D).ncard = D.ncard := by
    rw [← hpre]
    exact Set.ncard_preimage_of_injective_subset_range ρ.injective (by simp [ρ.surjective.range_eq])
  have hsum := Set.ncard_sdiff_add_ncard_of_subset
    (show D ⊆ C from Set.inter_subset_left) (ht := Set.toFinite C)
  rw [hsame] at hsum
  have hsumR : (D.ncard : ℝ) + D.ncard = C.ncard := by exact_mod_cast hsum
  have hC : C.Nonempty := ⟨a, by simp [C]⟩
  have hn : (C.ncard : ℝ) ≠ 0 := by exact_mod_cast ((Set.ncard_pos (Set.toFinite C)).mpr hC).ne'
  have hm := (Trace.finiteCosetHaar_refinement.{_, _, 0} H a).2.2.2.1 e E
  change ((MeasureTheory.Measure.map e (Trace.finiteCosetHaar H a)) E).toReal = _
  rw [hm, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  change (D.ncard : ℝ) / C.ncard = 1 / 2
  apply (div_eq_iff hn).mpr
  linarith only [hsumR]

/-- `thm:toggle`: a form of grade 5 or 11 not killed by `T_7 T_13` has coefficient one
at half of the primes of its grade in the limit. -/
@[blueprint "thm_toggle"]
theorem eta_prime_coeff_tendsto_half
    (hMonskyHeckeAction : Inputs.HasMonskyHeckeAction)
    (hMonskyAdaptedBasis : Inputs.EtaMonskyAdaptedBasis)
    (hCmmFiveCoefficients : Inputs.EtaCmmFiveCoefficients)
    (hCmmEtaTrace : Inputs.HasCmmEtaTrace)
    (hMonskyDegreeBound : Inputs.EtaMonskyDegreeBound)
    (b : ℕ) (hb : b = 5 ∨ b = 11) (f : EtaForm) (hf : f ∈ etaGrade b)
    (hxy : etaXY f ≠ 0) :
    Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b)
      (fun p ↦ PowerSeries.coeff p f = 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
  classical
  obtain ⟨i⟩ := hMonskyHeckeAction
  obtain ⟨c⟩ := hCmmEtaTrace
  obtain ⟨tAbs, hRealizes, _⟩ := (Trace.etaHecke_trace_lift i c hMonskyDegreeBound).1
  obtain ⟨_, tΓ, χΓ, ht, hχ, _, _, _⟩ := Trace.trace_protwo i c hMonskyDegreeBound tAbs hRealizes
  let V := Submodule.span (ZMod 2) ({f} : Set EtaForm)
  let : FiniteDimensional (ZMod 2) V := FiniteDimensional.span_singleton (ZMod 2) f
  let : Fintype (Module.Dual (ZMod 2) V) := etaDualFintype V
  have hgrade : V ≤ etaGrade b := (Submodule.span_singleton_le_iff_mem f _).mpr hf
  obtain ⟨⟨d, hd⟩, _, hbridge⟩ := Trace.etaHaar_bridge c b hb V hgrade
  let fV : V := ⟨f, Submodule.mem_span_singleton_self f⟩
  let fN : Inputs.etaCoprimeTrunc d := Submodule.inclusion hd fV
  let fW : Inputs.etaCoprimeSpan := Submodule.inclusion (Trace.etaCoprimeTrunc_le_span d) fN
  obtain ⟨w, hw, hflip⟩ := Trace.exists_trace_flip i c hMonskyAdaptedBasis hMonskyDegreeBound
    hCmmFiveCoefficients tAbs hRealizes tΓ χΓ ht hχ b hb fW hf hxy
  -- Enlarge the chosen window field just enough to read the cyclotomic residue there.
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 24
  let K := IntermediateField.adjoin ℚ ({z} : Set (AlgebraicClosure ℚ))
  let : IsCyclotomicExtension {24} ℚ K := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField K := IsCyclotomicExtension.numberField {24} ℚ K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {24} ℚ K
  let W := c.window d
  let L := W.field.E ⊔ K
  have hNL : W.field.E ≤ L := le_sup_left
  have hKL : K ≤ L := le_sup_right
  let zL : L := ⟨z, hKL (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton z))⟩
  have hζ : ∃ ζ : L, IsPrimitiveRoot ζ 24 :=
    ⟨zL, hz.of_map_of_injective (f := L.val) L.val.injective⟩
  let : MeasurableSpace (L ≃ₐ[ℚ] L) := ⊤
  let : MeasurableSpace (Module.Dual (ZMod 2) V) := ⊤
  let := (IntermediateField.inclusion hNL).toRingHom.toAlgebra
  let := IsScalarTower.of_algHom (IntermediateField.inclusion hNL)
  let : IsScalarTower W.field.E L (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq' rfl
  let rL : Inputs.EtaAbsoluteGalois →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictNormalHom L
  let rN : (L ≃ₐ[ℚ] L) →* (W.field.E ≃ₐ[ℚ] W.field.E) := AlgEquiv.restrictNormalHom W.field.E
  let e := Trace.windowEval W V hd ∘ rN
  let ub := ZMod.unitOfCoprime b (n := 24) (by rcases hb with rfl | rfl <;> decide)
  obtain ⟨H, a, hcoset, hevent⟩ := hbridge d hd L hNL hζ
  change Trace.finiteGradeCoset L hζ ub = {σ : L ≃ₐ[ℚ] L | a⁻¹ * σ ∈ H} at hcoset
  -- Both evaluations agree on every absolute lift, by realization on the window.
  have heval (g : Inputs.EtaAbsoluteGalois) :
      e (rL g) fV = PowerSeries.coeff 1 (i.act (tΓ (Trace.toProTwo g)) fW).val := by
    have hres : rN (rL g) = W.field.restrict g :=
      (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply W.field.E L g).symm
    change PowerSeries.coeff 1 (W.act (W.trace (rN (rL g))) fN).val = _
    rw [hres, ht g]
    exact congrArg (PowerSeries.coeff 1) (hRealizes g d fW fN rfl).symm
  -- Restrict an absolute lift of the word, not the pro-two element itself.
  obtain ⟨wAbs, hwAbs⟩ := Trace.toProTwo_surjective w
  let v := rL wAbs
  have hχpull (g : Inputs.EtaAbsoluteGalois) : χΓ (Trace.toProTwo g) = Trace.cyclores 24 g :=
    DFunLike.congr_fun hχ g
  have hwgrade : Trace.cyclores 24 wAbs = 1 := by
    rw [← hχpull, hwAbs]
    exact MonoidHom.mem_ker.mp hw
  have lift_grade (σ : L ≃ₐ[ℚ] L) (hσ : a⁻¹ * σ ∈ H) :
      ∃ g : Inputs.EtaAbsoluteGalois, Trace.cyclores 24 g = ub ∧ rL g = σ := by
    have hs : σ ∈ Trace.finiteGradeCoset L hζ ub := by rw [hcoset]; exact hσ
    exact hs
  have hv : v ∈ H := by
    obtain ⟨g, hgrade, hres⟩ := lift_grade a (by simp)
    have hs : a * v ∈ Trace.finiteGradeCoset L hζ ub := by
      refine ⟨g * wAbs, ?_, ?_⟩
      · change Trace.cyclores 24 (g * wAbs) = ub
        rw [map_mul, hgrade, hwgrade, mul_one]
      · change rL (g * wAbs) = a * v
        rw [map_mul, hres]
    rw [hcoset] at hs
    simpa only [Set.mem_ofPred_eq, ← mul_assoc, inv_mul_cancel, one_mul] using hs
  have hflipL (σ : L ≃ₐ[ℚ] L) (hσ : a⁻¹ * σ ∈ H) : e (σ * v) fV + e σ fV = 1 := by
    obtain ⟨g, hg, hres⟩ := lift_grade σ hσ
    have hgrade_g : (χΓ (Trace.toProTwo g) : ZMod 24) = (b : ZMod 24) := by
      rw [hχpull, hg, ZMod.coe_unitOfCoprime]
    have hprod : rL (g * wAbs) = σ * v := by rw [map_mul, hres]
    rw [← hprod, ← hres, heval (g * wAbs), heval g, map_mul, hwAbs]
    exact hflip (Trace.toProTwo g) hgrade_g
  let E : Set (Module.Dual (ZMod 2) V) := {ψ | ψ fV = 1}
  have hhalf := toggle_coset_mass H a v hv e (fun ψ ↦ ψ fV) hflipL
  obtain ⟨hlim, hmass⟩ := hevent E
  change _ = ((MeasureTheory.Measure.map e (Trace.finiteCosetHaar H a)) E).toReal at hmass
  rw [hhalf] at hmass
  rw [hmass] at hlim
  exact hlim

end PartitionParityEtaPowers
