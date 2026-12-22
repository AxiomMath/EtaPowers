/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Cast.Defs
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

/-! # Ideal multiplicities in a quadratic field -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

open TauCeti.Multiquadratic

/-- In a quadratic number field, the number of integral ideals of positive norm `n` is
at most the number of positive divisors of `n` (used in `prop:alternative`). -/
@[blueprint "lem_rows_quadratic_ideals"]
theorem dedekindZetaCoeff_le_card_divisors (E : Type*) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = 2) (n : ℕ) (hn : 0 < n) :
    TauCeti.dedekindZetaCoeff E n ≤ n.divisors.card := by
  apply Int.le_of_ofNat_le_ofNat
  rw [TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors hE hn.ne']
  let hD := isFundamentalDiscr_discr hE
  simpa only [nsmul_one] using
    Finset.sum_le_card_nsmul n.divisors (fun d ↦ fundamentalDiscriminantChar _ hD d) 1
      (fun d _ ↦ by
        rcases fundamentalDiscriminantChar_isQuadratic hD d with h | h | h <;> simp [h])

end PartitionParityEtaPowers.Rows
