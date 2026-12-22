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
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Unramified.Locus
import PartitionParityEtaPowers.Eta
import PartitionParityEtaPowers.TraceAlgebra
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure

/-! # The Frobenius class on one degree window -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open scoped NumberField

private theorem not_dvd_twenty_four {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) : ¬ p ∣ 24 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide]
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega

/-- Compare the integral base rings used for unramifiedness over the rationals.
Used in `sec:seed`. -/
private theorem unramifiedIn_map_rat_iff (F : Type*) [Field F] [NumberField F]
    (I : Ideal ℤ) :
    Algebra.IsUnramifiedIn (𝓞 F) (I.map (algebraMap ℤ (𝓞 ℚ))) ↔
      Algebra.IsUnramifiedIn (𝓞 F) I := by
  have hinj : Function.Injective (Ideal.map (algebraMap ℤ (𝓞 ℚ))) := by
    intro J K h
    simpa only [Ideal.comap_map_of_bijective _ Rat.algebraMap_int_ringOfIntegers_bijective]
      using congrArg (Ideal.comap (algebraMap ℤ (𝓞 ℚ))) h
  simp only [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one, Ideal.liesOver_iff,
    Ideal.under_ringOfIntegers_rat_eq_map, hinj.eq_iff,
    Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]

/-- Transport rational-prime unramifiedness along an isomorphism of number fields.
Used in `sec:seed`. -/
private theorem unramifiedIn_equiv_iff {F G : Type*} [Field F] [Field G]
    [NumberField F] [NumberField G] (e : F ≃ₐ[ℚ] G) {p : ℤ} (hp : Prime p) :
    Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {p}) ↔
      Algebra.IsUnramifiedIn (𝓞 G) (Ideal.span {p}) := by
  rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hp,
    ← NumberField.not_dvd_discr_iff_isUnramifiedIn G (𝓞 G) hp,
    NumberField.discr_eq_discr_of_algEquiv F e]

/-- The compositum of the two fields retains their common unramified primes. Used in `sec:seed`. -/
private theorem unramifiedIn_sup {N C : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [NumberField N] [NumberField C]
    [NumberField (N ⊔ C : IntermediateField ℚ (AlgebraicClosure ℚ))]
    [IsGalois ℚ (N ⊔ C : IntermediateField ℚ (AlgebraicClosure ℚ))] {p : ℤ} (hp : Prime p)
    (hN : Algebra.IsUnramifiedIn (𝓞 N) (Ideal.span {p}))
    (hC : Algebra.IsUnramifiedIn (𝓞 C) (Ideal.span {p})) :
    Algebra.IsUnramifiedIn (𝓞 ↥(N ⊔ C)) (Ideal.span {p}) := by
  let E := N ⊔ C
  -- Apply the compositum criterion in the finite ambient field `E`, not in `ℚ̄`.
  let N' := IntermediateField.restrict (le_sup_left : N ≤ E)
  let C' := IntermediateField.restrict (le_sup_right : C ≤ E)
  have htop : N' ⊔ C' = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_sup, IntermediateField.lift_top]
    exact congrArg₂ (· ⊔ ·) (IntermediateField.lift_restrict _) (IntermediateField.lift_restrict _)
  let I : Ideal ℤ := Ideal.span {p}
  have hN' := (unramifiedIn_equiv_iff (IntermediateField.restrictAlgEquiv (le_sup_left : N ≤ E))
    hp).mp hN
  have hC' := (unramifiedIn_equiv_iff (IntermediateField.restrictAlgEquiv (le_sup_right : C ≤ E))
    hp).mp hC
  have h := (Ideal.isUnramifiedIn_sup_iff (I.map (algebraMap ℤ (𝓞 ℚ))) N' C').mpr
    ⟨(unramifiedIn_map_rat_iff N' I).mpr hN', (unramifiedIn_map_rat_iff C' I).mpr hC'⟩
  rw [htop] at h
  exact (unramifiedIn_equiv_iff (IntermediateField.topEquiv : (⊤ : IntermediateField ℚ E) ≃ₐ[ℚ] E)
    hp).mp ((unramifiedIn_map_rat_iff (⊤ : IntermediateField ℚ E) I).mp h)

/-- Extending an integral Frobenius to fractions and restricting it to a normal subfield
preserves the Frobenius congruence at the contracted prime. Used in `sec:seed`. -/
private theorem restrict_frobenius {F E : Type*} [Field F] [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [IsScalarTower ℚ F E] [Normal ℚ F]
    {P : Ideal (𝓞 E)} {f : (𝓞 E) ≃ₐ[ℤ] (𝓞 E)} (hf : f.toAlgHom.IsArithFrobAt P) :
    IsArithFrobAt ℤ ((IsFractionRing.fieldEquivOfAlgEquivHom ℚ E f).restrictNormal F)
      (P.under (𝓞 F)) := by
  let σ := IsFractionRing.fieldEquivOfAlgEquivHom ℚ E f
  have hσ : IsArithFrobAt ℤ σ P := by
    intro x
    have hx : σ • x = f x := by
      apply NumberField.RingOfIntegers.ext
      change algebraMap (𝓞 E) E (σ • x) = algebraMap (𝓞 E) E (f x)
      rw [NumberField.algebraMap_smul_eq_apply]
      exact IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℚ E E f x
    rw [MulSemiringAction.toAlgHom_apply, hx]
    exact hf x
  exact (Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ _).mp
    (IsArithFrobAt.restrictNormal ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ P).mpr hσ))

/-- Adjoin the grade-modulo-24 cyclotomic character to the trace field in `sec:seed`. -/
@[blueprint "lem_rows_window"]
theorem exists_matching_window (htrace : Inputs.HasCmmEtaTrace) (D : LocalData)
    (L α : ℕ) (hL : IsPowerOfFour L) (hl : 16 ≤ L) (hα : α.Prime) (hα₃ : 3 < α)
    (hgrade : α ≡ 5 * D.g [MOD 24]) (hunit : ¬ α ∣ D.M) :
    ∃ R : RowPrimeClass D, R.L = L ∧ R.alpha = α ∧ R.MatchesHecke := by
  obtain ⟨trace⟩ := htrace
  let W := trace.window L
  let N := W.field.E
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 24
  let C := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
  let : IsCyclotomicExtension {24} ℚ C := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField C := IsCyclotomicExtension.numberField {24} ℚ C
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {24} ℚ C
  let E := N ⊔ C
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : IsGalois ℚ E := inferInstanceAs (IsGalois ℚ ↥(N ⊔ C))
  have hur (p : ℕ) (hp : p.Prime) (hp₃ : 3 < p) :
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) := by
    apply unramifiedIn_sup (N := N) (C := C) (Nat.prime_iff_prime_int.mp hp)
      (W.field.unramified p hp hp₃)
    let : Fact p.Prime := ⟨hp⟩
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro P _ _
    exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p C P (not_dvd_twenty_four hp hp₃)
  let R : RowPrimeClass D :=
    { E := E, unramified := hur, L := L, large_scale := hl, power_scale := hL,
      alpha := α, alpha_prime := ⟨hα, hα₃⟩, alpha_grade := hgrade, alpha_unit := hunit }
  refine ⟨R, rfl, rfl, ?_⟩
  intro p hp hp₃ hsame
  obtain ⟨P, Q, f, g, hP, hQ, hPp, hQα, hf, hg, hfg⟩ := hsame
  let : P.IsPrime := hP
  let : Q.IsPrime := hQ
  let : Algebra N E := (IntermediateField.inclusion (le_sup_left : N ≤ E)).toAlgebra
  let : IsScalarTower ℚ N E := IsScalarTower.of_algHom (IntermediateField.inclusion le_sup_left)
  let : Algebra C E := (IntermediateField.inclusion (le_sup_right : C ≤ E)).toAlgebra
  let : IsScalarTower ℚ C E := IsScalarTower.of_algHom (IntermediateField.inclusion le_sup_right)
  let extend : ((𝓞 E) ≃ₐ[ℤ] (𝓞 E)) →* (E ≃ₐ[ℚ] E) :=
    IsFractionRing.fieldEquivOfAlgEquivHom ℚ E
  let resN : ((𝓞 E) ≃ₐ[ℤ] (𝓞 E)) →* (N ≃ₐ[ℚ] N) :=
    (AlgEquiv.restrictNormalHom N).comp extend
  let resC : ((𝓞 E) ≃ₐ[ℤ] (𝓞 E)) →* (C ≃ₐ[ℚ] C) :=
    (AlgEquiv.restrictNormalHom C).comp extend
  let χ := (IsCyclotomicExtension.Rat.galEquivZMod 24 C).toMonoidHom.comp resC
  have hchar {q : ℕ} (hq : q.Prime) (hq₃ : 3 < q) {S : Ideal (𝓞 E)} [S.IsPrime]
      (hSq : S.under ℤ = Ideal.span {(q : ℤ)})
      {s : (𝓞 E) ≃ₐ[ℤ] (𝓞 E)} (hs : s.toAlgHom.IsArithFrobAt S) :
      (χ s : ZMod 24) = q := by
    let : Fact q.Prime := ⟨hq⟩
    let : (S.under (𝓞 C)).LiesOver (Ideal.span {(q : ℤ)}) :=
      ⟨by simpa only [Ideal.under_under] using hSq.symm⟩
    have hcop := hq.coprime_iff_not_dvd.mpr (not_dvd_twenty_four hq hq₃)
    have h := (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime hcop
      (S.under (𝓞 C)) (resC s)).mp (restrict_frobenius (F := C) hs)
    change ((IsCyclotomicExtension.Rat.galEquivZMod 24 C (resC s) : (ZMod 24)ˣ) : ZMod 24) = q
    rw [h, ZMod.coe_unitOfCoprime]
  refine ⟨(ZMod.natCast_eq_natCast_iff p α 24).mp ?_, ?_⟩
  · calc
      (p : ZMod 24) = (χ f : ZMod 24) := (hchar hp hp₃ hPp hf).symm
      _ = (χ g : ZMod 24) := congrArg Units.val (isConj_iff_eq.mp (χ.map_isConj hfg))
      _ = (α : ZMod 24) := hchar hα hα₃ hQα hg
  · have hfN : W.field.IsFrobenius p (resN f) :=
      ⟨P.under (𝓞 N), inferInstance,
        (Ideal.under_under (B := 𝓞 N) (P : Ideal (𝓞 E))).trans hPp, restrict_frobenius hf⟩
    have hgN : W.field.IsFrobenius α (resN g) :=
      ⟨Q.under (𝓞 N), inferInstance,
        (Ideal.under_under (B := 𝓞 N) (Q : Ideal (𝓞 E))).trans hQα, restrict_frobenius hg⟩
    have ht : W.trace (resN f) = W.trace (resN g) := by
      obtain ⟨u, hu⟩ := isConj_iff.mp (resN.map_isConj hfg)
      rw [← hu]
      simpa [mul_assoc] using (W.trace.cyclic (u * resN f) u⁻¹).symm
    intro j _ hj hj₆
    let x : Inputs.etaCoprimeTrunc L := ⟨etaSeries ^ j,
      Submodule.subset_span ⟨⟨⟨j, hj⟩, hj₆⟩, rfl⟩⟩
    calc
      etaHecke p (etaSeries ^ j) = (W.act (W.trace (resN f)) x).val :=
        (W.frobenius p hp hp₃ _ hfN x).symm
      _ = (W.act (W.trace (resN g)) x).val := by rw [ht]
      _ = etaHecke α (etaSeries ^ j) := W.frobenius α hα hα₃ _ hgN x

end PartitionParityEtaPowers.Rows
