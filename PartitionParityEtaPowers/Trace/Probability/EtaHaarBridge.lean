/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.MeasureTheory.Measure.Map
public import PartitionParityEtaPowers.Eta
public import PartitionParityEtaPowers.Inputs.Hecke
public import PartitionParityEtaPowers.Trace.Probability.FiniteCosetHaar
public import PartitionParityEtaPowers.Trace.Probability.FiniteGradeCoset
public import PartitionParityEtaPowers.Trace.Probability.WindowEval
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Topology.Separation.Hausdorff
import PartitionParityEtaPowers.Trace.Core.Cyclores
import PartitionParityEtaPowers.Trace.Core.EtaSupport
import PartitionParityEtaPowers.Trace.Probability.CosetHaarRefinement
import PartitionParityEtaPowers.Trace.Probability.FixedChebotarevPushforward
import PartitionParityEtaPowers.TraceAlgebra

/-! # Identification of the eta limiting masses with finite coset Haar -/

public section

open Filter MeasureTheory
open scoped BigOperators NumberField Topology

namespace PartitionParityEtaPowers.Trace

private def rationalFrobenius {L : Type*} [Field L] [Algebra ℚ L]
    (p : ℕ) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧ IsArithFrobAt ℤ σ P

private theorem rationalFrobenius_exists (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime) : ∃ σ : L ≃ₐ[ℚ] L, rationalFrobenius p σ := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨P, hP, hPI⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 L) I (Ideal.comap_bot_le_of_injective _ Int.cast_injective)
  have hpP : (p : 𝓞 L) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := hPI ▸ Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 L) (p : ℤ) ∈ P at h
    simpa only [map_natCast] using h
  have hne : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpP)
  let : P.IsPrime := hP
  let : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hne
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) P
  exact ⟨σ, P, hP, hPI, hσ⟩

private theorem rationalFrobenius_restrict {N L : Type*} [Field N] [Field L]
    [Algebra ℚ N] [Algebra ℚ L] [Algebra N L] [IsScalarTower ℚ N L] [Normal ℚ N]
    {p : ℕ} {σ : L ≃ₐ[ℚ] L} (hσ : rationalFrobenius p σ) :
    rationalFrobenius p (σ.restrictNormal N) := by
  obtain ⟨P, hP, hPZ, hσ⟩ := hσ
  let : P.IsPrime := hP
  let f := NumberField.RingOfIntegers.mapRingHom (algebraMap N L)
  let Q := P.comap f
  have hQZ : Q.under ℤ = P.under ℤ := by
    change (P.comap f).comap (algebraMap ℤ (𝓞 N)) = P.comap (algebraMap ℤ (𝓞 L))
    rw [Ideal.comap_comap]
    congr 1
    ext x
    simp
  refine ⟨Q, Ideal.IsPrime.comap f, hQZ.trans hPZ, ?_⟩
  intro x
  have hx := hσ (f x)
  change f ((σ.restrictNormal N) • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ)) ∈ P
  rw [map_sub, map_pow, hQZ]
  have hcomm : f ((σ.restrictNormal N) • x) = σ • f x := by
    apply Subtype.ext
    exact σ.restrictNormal_commutes N (x : N)
  rw [hcomm]
  exact hx

private theorem rationalFrobenius_primitiveRoot {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} {σ : L ≃ₐ[ℚ] L} (hσ : rationalFrobenius p σ) (hp : ¬p ∣ 24)
    {ζ : L} (hζ : IsPrimitiveRoot ζ 24) : σ ζ = ζ ^ p := by
  obtain ⟨P, _, hPZ, hσ⟩ := hσ
  have h24 : (↑(24 : ℕ) : 𝓞 L) ∉ P := by
    have h : (↑(24 : ℕ) : ℤ) ∉ P.under ℤ := by
      rw [hPZ, Ideal.mem_span_singleton]
      exact fun h ↦ hp (by simpa using Int.natCast_dvd.mp h)
    change algebraMap ℤ (𝓞 L) (↑(24 : ℕ) : ℤ) ∉ P at h
    simpa only [map_natCast] using h
  have h := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ hζ.toInteger_isPrimitiveRoot.pow_eq_one h24
  have hp' : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [hPZ, Int.card_ideal_quot]
  rw [hp'] at h
  exact congrArg (fun z : 𝓞 L ↦ (z : L)) h

private theorem cyclores_restrict_eq {L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [Normal ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ 24) (g : Inputs.EtaAbsoluteGalois) :
    hζ.autToPow ℚ (AlgEquiv.restrictNormalHom L g) = cyclores 24 g := by
  have hz : IsPrimitiveRoot (L.val ζ) 24 := hζ.map_of_injective L.val.injective
  apply Units.ext
  apply ZMod.val_injective 24
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  trans g (L.val ζ)
  · have h := congrArg L.val (hζ.autToPow_spec ℚ (AlgEquiv.restrictNormalHom L g))
    rw [map_pow] at h
    exact h.trans (g.restrictNormal_commutes L ζ)
  · exact modularCyclotomicCharacter.spec (L := AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) 24) g.toRingEquiv
      (SetLike.coe_mem hz.toRootsOfUnity)

private theorem etaSampleProb_congr {α : Type*} {s t : Finset α} {P Q : α → Prop}
    (hs : ∀ p, p ∈ s ↔ p ∈ t) (hP : ∀ p ∈ t, P p ↔ Q p) :
    etaSampleProb s P = etaSampleProb t Q := by
  classical
  rw [Finset.ext hs]
  unfold etaSampleProb
  rw [Finset.filter_congr hP]

private theorem etaWindow_convergence {d : ℕ} (W : Inputs.CmmTraceWindow d)
    (b : ℕ) (hb : b = 5 ∨ b = 11) (hcop : b.Coprime 24)
    (V : Submodule (ZMod 2) EtaForm) [FiniteDimensional (ZMod 2) V]
    (hV : V ≤ Inputs.etaCoprimeTrunc d)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hNL : W.field.E ≤ L) (hζ : ∃ ζ : L, IsPrimitiveRoot ζ 24) :
    letI : MeasurableSpace (L ≃ₐ[ℚ] L) := ⊤
    letI : MeasurableSpace (Module.Dual (ZMod 2) V) := ⊤
    letI := (IntermediateField.inclusion hNL).toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom (IntermediateField.inclusion hNL)
    let e := windowEval W V hV ∘ AlgEquiv.restrictNormalHom W.field.E
    ∃ (H : Subgroup (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L),
      finiteGradeCoset L hζ (ZMod.unitOfCoprime b hcop) = {σ : L ≃ₐ[ℚ] L | a⁻¹ * σ ∈ H} ∧
      IsProbabilityMeasure (Measure.map e (finiteCosetHaar H a)) ∧
      ∀ E : Set (Module.Dual (ZMod 2) V),
        Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b) (fun p ↦ etaEval V p ∈ E))
          atTop (𝓝 ((Measure.map e (finiteCosetHaar H a)) E).toReal) := by
  classical
  dsimp only
  let : NumberField L := { to_finiteDimensional := inferInstance }
  let : MeasurableSpace (L ≃ₐ[ℚ] L) := ⊤
  let : MeasurableSpace (Module.Dual (ZMod 2) V) := ⊤
  let := (IntermediateField.inclusion hNL).toRingHom.toAlgebra
  let := IsScalarTower.of_algHom (IntermediateField.inclusion hNL)
  let := etaDualFintype V
  let r : (L ≃ₐ[ℚ] L) →* (W.field.E ≃ₐ[ℚ] W.field.E) := AlgEquiv.restrictNormalHom _
  let e := windowEval W V hV ∘ r
  let ub := ZMod.unitOfCoprime b hcop
  obtain ⟨ζ, hz⟩ := hζ
  let χ := hz.autToPow ℚ
  obtain ⟨g, hg⟩ := cyclores_surjective 24 ub
  let a := AlgEquiv.restrictNormalHom L g
  have ha : χ a = ub := (cyclores_restrict_eq hz g).trans hg
  have hker (σ : L ≃ₐ[ℚ] L) : a⁻¹ * σ ∈ χ.ker ↔ χ σ = ub := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_eq_one, eq_comm]
  refine ⟨χ.ker, a, ?_, ?_, ?_⟩
  · ext σ
    change (∃ g' : Inputs.EtaAbsoluteGalois,
      cyclores 24 g' = ub ∧ AlgEquiv.restrictNormalHom L g' = σ) ↔ a⁻¹ * σ ∈ χ.ker
    rw [hker]
    constructor
    · rintro ⟨g', hg', rfl⟩
      exact (cyclores_restrict_eq hz g').trans hg'
    · intro hσ
      have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom L :
          Inputs.EtaAbsoluteGalois → (L ≃ₐ[ℚ] L)) := AlgEquiv.restrictNormalHom_surjective _
      obtain ⟨g', rfl⟩ := hsurj σ
      exact ⟨g', (cyclores_restrict_eq hz g').symm.trans hσ, rfl⟩
  · change IsProbabilityMeasure (Measure.map e (finiteCosetHaar χ.ker a))
    apply isProbabilityMeasure_iff.mpr
    rw [Measure.map_apply (Measurable.of_discrete : Measurable e) MeasurableSet.univ,
      Set.preimage_univ]
    exact (finiteCosetHaar_refinement.{0, 0, 0} χ.ker a).2.1
  · have hcentral (σ τ : L ≃ₐ[ℚ] L) : a⁻¹ * σ ∈ χ.ker → a⁻¹ * (τ * σ * τ⁻¹) ∈ χ.ker := by
      simp only [hker, map_mul, map_inv, mul_right_comm (χ τ) (χ σ), mul_inv_cancel, one_mul,
        imp_self]
    have hecentral (σ τ : L ≃ₐ[ℚ] L) : e (τ * σ * τ⁻¹) = e σ := by
      simp only [e, Function.comp_apply, map_mul, map_inv, windowEval]
      rw [W.trace.cyclic (r τ * r σ) (r τ)⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
    let exceptional := insert 2 (insert 3 (NumberField.discr L).natAbs.divisors)
    have hgood {p : ℕ} (hp : p.Prime) (hpe : p ∉ exceptional) :
        3 < p ∧ ¬p ∣ 24 ∧ Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) := by
      have h₂ : p ≠ 2 := fun h ↦ hpe (h ▸ Finset.mem_insert_self _ _)
      have h₃ : p ≠ 3 := fun h ↦ hpe (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hgt : 3 < p := by have := hp.two_le; omega
      refine ⟨hgt, ?_, ?_⟩
      · intro hp24
        have hd : p ∣ 2 ^ 3 * 3 := hp24
        rcases hp.dvd_mul.mp hd with h | h
        · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
          omega
        · have := Nat.le_of_dvd (by decide : 0 < 3) h
          omega
      · exact (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
          (Nat.prime_iff_prime_int.mp hp)).mp (by
          intro h
          exact hpe (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Nat.mem_divisors.mpr
            ⟨Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L)⟩))))
    have hress {p : ℕ} {σ : L ≃ₐ[ℚ] L} (hp24 : ¬p ∣ 24) (hσ : rationalFrobenius p σ) :
        a⁻¹ * σ ∈ χ.ker ↔ p % 24 = b := by
      have hpow : ζ ^ ((p : ZMod 24).val) = ζ ^ p := by
        rw [ZMod.val_natCast, ← IsPrimitiveRoot.iff_orderOf.mp hz, pow_mod_orderOf]
      have hchar : (χ σ : ZMod 24) = p := by
        apply ZMod.val_injective 24
        apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
        exact (hz.autToPow_spec ℚ σ).trans
          ((rationalFrobenius_primitiveRoot hσ hp24 hz).trans hpow.symm)
      have hb24 : b < 24 := by rcases hb with rfl | rfl <;> decide
      rw [hker, ← Units.val_inj, hchar, ZMod.coe_unitOfCoprime,
        ← (ZMod.val_injective 24).eq_iff, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb24]
    have heval {p : ℕ} {σ : L ≃ₐ[ℚ] L} (hp : p.Prime) (hp₃ : 3 < p)
        (hσ : rationalFrobenius p σ) : e σ = etaEval V p := by
      apply LinearMap.ext
      intro f
      have hf := W.frobenius p hp hp₃ (r σ) (rationalFrobenius_restrict hσ)
        (Submodule.inclusion hV f)
      have h := congrArg (PowerSeries.coeff 1 (R := ZMod 2)) hf
      simpa [e, windowEval, etaEval, etaHecke] using h
    have hevent {p : ℕ} (hp : p.Prime) (hpe : p ∉ exceptional)
        (E : Set (Module.Dual (ZMod 2) V)) :
        (∃ σ : L ≃ₐ[ℚ] L, a⁻¹ * σ ∈ χ.ker ∧ rationalFrobenius p σ ∧ e σ ∈ E) ↔
          p % 24 = b ∧ etaEval V p ∈ E := by
      obtain ⟨hp₃, hp24, _⟩ := hgood hp hpe
      constructor
      · rintro ⟨σ, hσ, hF, hE⟩
        exact ⟨(hress hp24 hF).mp hσ, heval hp hp₃ hF ▸ hE⟩
      · rintro ⟨hr, hE⟩
        obtain ⟨σ, hF⟩ := rationalFrobenius_exists L p hp
        exact ⟨σ, (hress hp24 hF).mpr hr, hF, (heval hp hp₃ hF).symm ▸ hE⟩
    intro E
    have hlim := (fixedChebotarev_pushforward L χ.ker a hcentral e hecentral E exceptional
      (fun p ↦ p % 24 = b) (etaEval V)).2
    apply hlim.congr'
    refine Eventually.of_forall fun X ↦ etaSampleProb_congr ?_ ?_
    · intro p
      simp only [etaPrimesUpTo, Finset.mem_filter]
      refine and_congr_right fun _ ↦ and_congr_right fun hp ↦ ?_
      by_cases hpe : p ∈ exceptional
      · simp [hpe]
      rw [ite_eq_right hpe, and_iff_right (hgood hp hpe).2.2]
      simpa only [rationalFrobenius, Set.mem_univ, and_true] using hevent hp hpe Set.univ
    · intro p hp
      obtain ⟨hp, hr⟩ := (Finset.mem_filter.mp hp).2
      by_cases hpe : p ∈ exceptional
      · simp [hpe]
      rw [ite_eq_right hpe]
      exact (hevent hp hpe E).trans (and_iff_right hr)

private theorem etaHaar_identify (b : ℕ) (V : Submodule (ZMod 2) EtaForm)
    [FiniteDimensional (ZMod 2) V] [MeasurableSpace (Module.Dual (ZMod 2) V)]
    [DiscreteMeasurableSpace (Module.Dual (ZMod 2) V)]
    (μ : Measure (Module.Dual (ZMod 2) V)) [IsProbabilityMeasure μ]
    (hμ : ∀ E : Set (Module.Dual (ZMod 2) V),
      Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b) (fun p ↦ etaEval V p ∈ E))
        atTop (𝓝 (μ.real E))) : by
    classical
    letI := etaDualFintype V
    exact HasEtaHaarLaw b V ∧ ∀ E : Set (Module.Dual (ZMod 2) V),
      let m := ∑ ψ ∈ Finset.univ.filter (fun ψ ↦ ψ ∈ E), etaHaarMass b V ψ
      Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b) (fun p ↦ etaEval V p ∈ E))
        atTop (𝓝 m) ∧ m = μ.real E := by
  classical
  let := etaDualFintype V
  have hsing (ψ : Module.Dual (ZMod 2) V) :
      Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b) (fun p ↦ etaEval V p = ψ))
        atTop (𝓝 (μ.real {ψ})) := by
    simpa only [Set.mem_singleton_iff] using hμ {ψ}
  have hatom (ψ : Module.Dual (ZMod 2) V) : etaHaarMass b V ψ = μ.real {ψ} :=
    (hsing ψ).limUnder_eq
  refine ⟨⟨fun ψ ↦ ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hatom]
    exact ENNReal.toReal_nonneg
  · rw [hatom]
    exact hsing ψ
  · simp only [hatom, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  · intro E
    dsimp only
    have hsum : (∑ ψ ∈ Finset.univ.filter (fun ψ ↦ ψ ∈ E), etaHaarMass b V ψ) = μ.real E := by
      simp only [hatom, sum_measureReal_singleton, Finset.coe_filter_univ, Set.ofPred_mem_eq]
    exact ⟨hsum.symm ▸ hμ E, hsum⟩

/-- The finite coset Haar pushforward gives the limiting mass of each event on the dual
in `cor:cosetlaw`. The window and the overfield containing the cyclotomic field are arbitrary. -/
@[blueprint "lem_trace_eta_haar_bridge"]
theorem etaHaar_bridge (C : Inputs.CmmEtaTrace) (b : ℕ) (hb : b = 5 ∨ b = 11)
    (V : Submodule (ZMod 2) EtaForm) [FiniteDimensional (ZMod 2) V] (hbV : V ≤ etaGrade b) : by
    classical
    letI := etaDualFintype V
    let ub := ZMod.unitOfCoprime b (n := 24) (by rcases hb with rfl | rfl <;> decide)
    exact (∃ d, V ≤ Inputs.etaCoprimeTrunc d) ∧ HasEtaHaarLaw b V ∧
      ∀ (d : ℕ) (hV : V ≤ Inputs.etaCoprimeTrunc d)
        (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
        (hNL : (C.window d).field.E ≤ L) (hζ : ∃ ζ : L, IsPrimitiveRoot ζ 24),
        letI : MeasurableSpace (L ≃ₐ[ℚ] L) := ⊤
        letI : MeasurableSpace (Module.Dual (ZMod 2) V) := ⊤
        letI := (IntermediateField.inclusion hNL).toRingHom.toAlgebra
        letI := IsScalarTower.of_algHom (IntermediateField.inclusion hNL)
        let e := windowEval (C.window d) V hV ∘ AlgEquiv.restrictNormalHom (C.window d).field.E
        ∃ (H : Subgroup (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L),
          finiteGradeCoset L hζ ub = {σ : L ≃ₐ[ℚ] L | a⁻¹ * σ ∈ H} ∧
          ∀ E : Set (Module.Dual (ZMod 2) V),
            let m := ∑ ψ ∈ Finset.univ.filter (fun ψ ↦ ψ ∈ E), etaHaarMass b V ψ
            Tendsto (fun X : ℝ ↦ etaSampleProb (etaPrimesUpTo X b) (fun p ↦ etaEval V p ∈ E))
              atTop (𝓝 m) ∧
            m = ((Measure.map e (finiteCosetHaar H a)) E).toReal := by
  classical
  dsimp only
  have hb₆ : b.Coprime 6 := by rcases hb with rfl | rfl <;> decide
  have hb₂₄ : b.Coprime 24 := by rcases hb with rfl | rfl <;> decide
  obtain ⟨d₀, hV₀⟩ := eta_support.2.2 b V hb₆ hbV
  refine ⟨⟨d₀, hV₀⟩, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 24
    let K := IntermediateField.adjoin ℚ ({z} : Set (AlgebraicClosure ℚ))
    let : IsCyclotomicExtension {24} ℚ K := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
    let : NumberField K := IsCyclotomicExtension.numberField {24} ℚ K
    let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {24} ℚ K
    let W := C.window d₀
    let L := W.field.E ⊔ K
    have hNL : W.field.E ≤ L := le_sup_left
    have hKL : K ≤ L := le_sup_right
    let zL : L := ⟨z, hKL (IntermediateField.subset_adjoin ℚ {z} (Set.mem_singleton z))⟩
    have hzL : IsPrimitiveRoot zL 24 := hz.of_map_of_injective (f := L.val) L.val.injective
    obtain ⟨H, a, _, hμ, hlim⟩ := etaWindow_convergence W b hb hb₂₄ V hV₀ L hNL ⟨zL, hzL⟩
    let : MeasurableSpace (L ≃ₐ[ℚ] L) := ⊤
    let : MeasurableSpace (Module.Dual (ZMod 2) V) := ⊤
    let := (IntermediateField.inclusion hNL).toRingHom.toAlgebra
    let := IsScalarTower.of_algHom (IntermediateField.inclusion hNL)
    let e : (L ≃ₐ[ℚ] L) → _ := windowEval W V hV₀ ∘ AlgEquiv.restrictNormalHom W.field.E
    let : IsProbabilityMeasure (Measure.map e (finiteCosetHaar H a)) := hμ
    exact (etaHaar_identify b V _ hlim).1
  · intro d hV L _ _ hNL hζ
    obtain ⟨H, a, hcoset, hμ, hlim⟩ := etaWindow_convergence (C.window d) b hb hb₂₄ V hV L hNL hζ
    let : MeasurableSpace (L ≃ₐ[ℚ] L) := ⊤
    let : MeasurableSpace (Module.Dual (ZMod 2) V) := ⊤
    let := (IntermediateField.inclusion hNL).toRingHom.toAlgebra
    let := IsScalarTower.of_algHom (IntermediateField.inclusion hNL)
    let e : (L ≃ₐ[ℚ] L) → _ :=
      windowEval (C.window d) V hV ∘ AlgEquiv.restrictNormalHom (C.window d).field.E
    let : IsProbabilityMeasure (Measure.map e (finiteCosetHaar H a)) := hμ
    exact ⟨H, a, hcoset, (etaHaar_identify b V _ hlim).2⟩

end PartitionParityEtaPowers.Trace
