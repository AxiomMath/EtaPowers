/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Wild

/-! # A bound on the local different exponent -/

public section

open scoped NumberField

namespace PartitionParityEtaPowers.Trace

/-- The multiplicity of a nonzero rational integer scales by the ramification index.
This converts the local different estimate to the form used in `sec:prime`. -/
theorem multiplicity_natCast_liesOver {F E : Type*} [Field F] [Field E] [NumberField F]
    [NumberField E] [Algebra F E]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) [P.asIdeal.LiesOver p.asIdeal]
    {e : ℕ} (he : e ≠ 0) :
    multiplicity P.asIdeal (Ideal.span {(e : 𝓞 E)}) =
      p.asIdeal.ramificationIdx' P.asIdeal * multiplicity p.asIdeal (Ideal.span {(e : 𝓞 F)}) := by
  let I : Ideal (𝓞 F) := Ideal.span {(e : 𝓞 F)}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr he)
  have hP := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime P.ne_bot P.isPrime)
    (Ideal.map_ne_bot_of_ne_bot hI : I.map (algebraMap (𝓞 F) (𝓞 E)) ≠ ⊥)
  have hp := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime p.ne_bot p.isPrime) hI
  have hm := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hI
    p.irreducible P.irreducible P.ne_bot
  rw [hP.emultiplicity_eq_multiplicity, hp.emultiplicity_eq_multiplicity] at hm
  simp only [I, Ideal.map_span, Set.image_singleton, map_natCast] at hm
  exact_mod_cast hm

/-- The local different bound used in `sec:prime`: at a prime above `𝔭` with index `e`,
the exponent is at most `e - 1` plus `e` times the multiplicity of `𝔭` in `(e)`. -/
@[blueprint "lem_field_different_exponent"]
theorem different_exponent_le {F E : Type*} [Field F] [Field E] [NumberField F]
    [NumberField E] [Algebra F E]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) [P.asIdeal.LiesOver p.asIdeal] :
    let e := p.asIdeal.ramificationIdx' P.asIdeal
    multiplicity P.asIdeal (differentIdeal (𝓞 F) (𝓞 E)) ≤
      e - 1 + e * multiplicity p.asIdeal (Ideal.span {(e : 𝓞 F)}) := by
  let e := P.asIdeal.ramificationIdx (𝓞 F)
  have hs := multiplicity_natCast_liesOver p P (Ideal.ramificationIdx_pos (𝓞 F) P.asIdeal).ne'
  rw [p.asIdeal.ramificationIdx'_eq_ramificationIdx P.asIdeal p.ne_bot] at hs
  have hd := p.multiplicity_differentIdeal_le_ramificationIdx_sub_one_add_multiplicity_span P
  dsimp only
  rw [p.asIdeal.ramificationIdx'_eq_ramificationIdx P.asIdeal p.ne_bot]
  exact hd.trans_eq (congrArg (fun n ↦ e - 1 + n) hs)

end PartitionParityEtaPowers.Trace
