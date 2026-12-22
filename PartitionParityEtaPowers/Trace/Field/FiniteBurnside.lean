/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Pi.Hom
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Atoms.Finite
import Mathlib.SetTheory.Cardinal.Finite

/-! # Burnside lifting for finite 2-groups -/

public section

namespace PartitionParityEtaPowers.Trace

universe u

/-- The intersection of the kernels of the quadratic characters of a group, used in the
generator bound for `prop:transfer`. -/
def quadraticCharacterKernel (G : Type*) [Group G] : Subgroup G :=
  ⨅ χ : G →* Multiplicative (ZMod 2), χ.ker

/-- The common kernel is normal, allowing the quadratic character quotient used for
`prop:transfer`. -/
instance (G : Type*) [Group G] : (quadraticCharacterKernel G).Normal := by
  exact Subgroup.normal_iInf_normal fun χ => χ.normal_ker

private theorem quadraticCharacterKernel_le_coatom {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {M : Subgroup G} (hM : IsCoatom M) : quadraticCharacterKernel G ≤ M := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have hcard : Nat.card (G ⧸ M) = 2 := (hG.isCoatom_iff_index_eq_prime).mp hM
  let a : (G ⧸ M) ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq hcard (Nat.card_zmod 2)
  let χ := a.toMonoidHom.comp (QuotientGroup.mk' M)
  intro x hx
  have hχ : χ x = 1 := MonoidHom.mem_ker.mp ((iInf_le (fun ψ ↦ ψ.ker) χ) hx)
  apply (QuotientGroup.eq_one_iff (N := M) x).mp
  apply a.injective
  rw [map_one]
  exact hχ

/-- The quadratic character quotient is elementary abelian, and lifts of a basis generate
the finite 2-group. This is the finite Burnside step used for `prop:transfer`. -/
@[blueprint "lem_field_finite_burnside"]
theorem finite_burnside {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    ∃ V : Type u, ∃ _ : AddCommGroup V, ∃ _ : Module (ZMod 2) V,
      ∃ e : (G ⧸ quadraticCharacterKernel G) ≃* Multiplicative V,
        ∀ {ι : Type u} (b : Module.Basis ι (ZMod 2) V) (g : ι → G),
          (∀ i, e (QuotientGroup.mk' (quadraticCharacterKernel G) (g i)) =
            Multiplicative.ofAdd (b i)) → Subgroup.closure (Set.range g) = ⊤ := by
  classical
  let D := quadraticCharacterKernel G
  let Q := G ⧸ D
  let χs : G →* ((G →* Multiplicative (ZMod 2)) → Multiplicative (ZMod 2)) :=
    MonoidHom.pi fun χ ↦ χ
  have hker : D = χs.ker := by
    ext x
    simp only [D, quadraticCharacterKernel, Subgroup.mem_iInf, MonoidHom.mem_ker,
      funext_iff, χs, MonoidHom.pi_apply, Pi.one_apply]
  let j : Q →* ((G →* Multiplicative (ZMod 2)) → Multiplicative (ZMod 2)) :=
    QuotientGroup.lift D χs hker.le
  have hj : Function.Injective j := (QuotientGroup.injective_lift_iff D χs hker.le).mpr hker
  let : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := fun x y ↦ hj (by rw [map_mul, map_mul, mul_comm]) }
  have hsq (x : Q) : x ^ 2 = 1 := by
    apply hj
    rw [map_pow, map_one]
    funext χ
    change 2 • (j x χ).toAdd = (0 : ZMod 2)
    exact ZModModule.char_nsmul_eq_zero (n := 2) (j x χ).toAdd
  let V := Additive Q
  let : AddCommGroup V := inferInstanceAs (AddCommGroup (Additive Q))
  let : Module (ZMod 2) V := AddCommGroup.zmodModule (n := 2) fun v ↦ hsq v.toMul
  let e : Q ≃* Multiplicative V := AddEquiv.toMultiplicativeRight (AddEquiv.refl V)
  refine ⟨V, ‹AddCommGroup V›, ‹Module (ZMod 2) V›, e, ?_⟩
  intro ι b g hg
  by_contra hproper
  let : IsCoatomic (Subgroup G) := Finite.to_isCoatomic
  obtain ⟨M, hM, hgen⟩ := ((isCoatomic_iff (Subgroup G)).mp inferInstance _).resolve_left hproper
  have hDM : D ≤ M := quadraticCharacterKernel_le_coatom hG hM
  let q : G →* Multiplicative V := e.toMonoidHom.comp (QuotientGroup.mk' D)
  let W : Submodule (ZMod 2) V := AddSubgroup.toZModSubmodule 2 (M.map q).toAddSubgroup
  have hspan : Submodule.span (ZMod 2) (Set.range b) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change Multiplicative.ofAdd (b i) ∈ M.map q
    exact ⟨g i, hgen (Subgroup.subset_closure (Set.mem_range_self i)), hg i⟩
  rw [b.span_eq] at hspan
  apply hM.ne_top
  apply top_unique
  intro x _
  have hx : (q x).toAdd ∈ W := hspan (Submodule.mem_top : (q x).toAdd ∈ ⊤)
  change q x ∈ M.map q at hx
  obtain ⟨y, hy, hey⟩ := hx
  have hdiff : y⁻¹ * x ∈ D := by
    apply (QuotientGroup.eq_one_iff (N := D) (y⁻¹ * x)).mp
    apply e.injective
    change q (y⁻¹ * x) = e 1
    rw [map_mul, map_inv, hey, inv_mul_cancel, map_one]
  simpa only [mul_inv_cancel_left] using M.mul_mem hy (hDM hdiff)

end PartitionParityEtaPowers.Trace
