/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.Rows.Objects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import PartitionParityEtaPowers.Rows.LargeFactors

/-! # Recover a tuple from a row and input -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

private theorem mem_prime_interval {V : ℝ} {p : ℕ} (h : p ∈ shiftIntervalPrimes V) :
    p.Prime ∧ V ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * V := by
  obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp h
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hp
  exact ⟨hprime, Nat.ceil_le.mp hlo, Nat.le_floor_iff' hprime.ne_zero |>.mp hhi⟩

private def HitSide (z : (ℕ × ℕ) × (ℕ × ℕ)) (k t L a b : ℕ) (J : Finset ℕ) : Prop :=
  k = z.1.1 ∧ ∃ j ∈ J, ∃ u > 0, ∃ e : ℕ,
    0 < e ∧ e ∣ a ∧ L * u ^ 2 < j * b * z.1.2 * z.2.2 ∧
    e ∣ j * b * z.1.2 * z.2.2 - L * u ^ 2 ∧
    t = a / e * z.2.1 * ((j * b * z.1.2 * z.2.2 - L * u ^ 2) / e)

/-- The input equation, with the two exact divisions cleared. Used in `lem:manyinputs`. -/
private theorem clear_hit_divisions {a r w e t : ℕ} (hea : e ∣ a) (hew : e ∣ w)
    (ht : t = a / e * r * (w / e)) : a * r * w = t * e ^ 2 := by
  calc
    a * r * w = (a / e * e) * r * (w / e * e) := by
      rw [Nat.div_mul_cancel hea, Nat.div_mul_cancel hew]
    _ = t * e ^ 2 := by rw [ht]; ring

open Classical in
/-- For one orientation, the shift, divisor, auxiliary prime and square root determine the tuple.
Used in `lem:manyinputs`. -/
private theorem card_hit_side_le {a b L k t : ℕ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (ht : 0 < t) (J : Finset ℕ) {P Q K : ℝ} (hQ : 0 ≤ Q) (hsep : 2 * Q < P)
    (hK : ∀ j ∈ J, 4 * (j : ℝ) * b ≤ K)
    {A T : Finset ℕ} (hA : A ⊆ shiftIntervalPrimes P) (hT : T ⊆ shiftIntervalPrimes Q) :
    (({z ∈ (A ×ˢ A) ×ˢ (T ×ˢ T) | HitSide z k t L a b J}.card : ℕ) : ℝ) ≤
      (J.card : ℝ) * a * ((t.primeFactors.filter fun r : ℕ ↦ Q ≤ (r : ℝ)).card : ℝ) *
        Real.sqrt (K * (P * Q)) := by
  let S := {z ∈ (A ×ˢ A) ×ˢ (T ×ˢ T) | HitSide z k t L a b J}
  let F := t.primeFactors.filter fun r : ℕ ↦ Q ≤ (r : ℝ)
  let U := Real.sqrt (K * (P * Q))
  have hP : 0 ≤ P := by linarith
  have hmem (z : S) := Finset.mem_product.mp (Finset.mem_filter.mp z.property).1
  have hrow (z : S) := mem_prime_interval (hA (Finset.mem_product.mp (hmem z).1).2)
  have haux (z : S) := mem_prime_interval (hT (Finset.mem_product.mp (hmem z).2).1)
  have haux' (z : S) := mem_prime_interval (hT (Finset.mem_product.mp (hmem z).2).2)
  have hhit (z : S) : HitSide z.val k t L a b J := (Finset.mem_filter.mp z.property).2
  have hk (z : S) : k = z.val.1.1 := (hhit z).1
  choose j hj u hu e he hed hw hwd hte using fun z ↦ (hhit z).2
  let w (z : S) := j z * b * z.val.1.2 * z.val.2.2 - L * (u z) ^ 2
  have hfactor (z : S) : a * z.val.2.1 * w z = t * (e z) ^ 2 :=
    clear_hit_divisions (hed z) (hwd z) (hte z)
  have hu_le (z : S) : (u z : ℝ) ≤ U := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (u z) ^ 2 ≤ j z * b * z.val.1.2 * z.val.2.2 :=
      (Nat.le_mul_of_pos_left _ hL).trans (hw z).le
    calc
      (u z : ℝ) ^ 2 ≤ (j z : ℝ) * b * (z.val.1.2 : ℝ) * (z.val.2.2 : ℝ) := by
        exact_mod_cast hsq
      _ ≤ (j z : ℝ) * b * (2 * P) * (2 * Q) := by gcongr; exacts [(hrow z).2.2, (haux' z).2.2]
      _ = (4 * (j z : ℝ) * b) * (P * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK _ (hj z)) (mul_nonneg hP hQ)
  have hrF (z : S) : z.val.2.1 ∈ F := by
    have hd : z.val.2.1 ∣ t := by
      rw [hte z]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    exact Finset.mem_filter.mpr ⟨(haux z).1.mem_primeFactors hd ht.ne', (haux z).2.1⟩
  let Codes := J ×ˢ (Finset.Icc 1 a ×ˢ (F ×ˢ Finset.Icc 1 ⌊U⌋₊))
  let code (z : S) : Codes := ⟨(j z, e z, z.val.2.1, u z), by
    exact Finset.mem_product.mpr ⟨hj z, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨he z, Nat.le_of_dvd ha (hed z)⟩, Finset.mem_product.mpr
        ⟨hrF z, Finset.mem_Icc.mpr ⟨hu z, Nat.le_floor (hu_le z)⟩⟩⟩⟩⟩
  have hcode : Function.Injective code := by
    intro v z hvz
    have hc := congrArg Subtype.val hvz
    change (j v, e v, v.val.2.1, u v) = (j z, e z, z.val.2.1, u z) at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hj', he', hr', hu'⟩ := hc
    have hw' : w v = w z := by
      apply mul_left_cancel₀ (Nat.mul_pos ha (haux v).1.pos).ne'
      rw [hfactor v, hr', hfactor z, he']
    have hsum (s : S) : w s + L * (u s) ^ 2 = j s * b * s.val.1.2 * s.val.2.2 :=
      Nat.sub_add_cancel (hw s).le
    have hjpos : 0 < j v := by
      by_contra! hh
      have hj0 : j v = 0 := Nat.eq_zero_of_le_zero hh
      simpa [hj0] using hw v
    have hprod : v.val.1.2 * v.val.2.2 = z.val.1.2 * z.val.2.2 := by
      apply mul_left_cancel₀ (Nat.mul_pos hjpos hb).ne'
      rw [← mul_assoc, ← mul_assoc, ← hsum v, hj', ← hsum z, hw', hu']
    have hl' : v.val.1.2 = z.val.1.2 := by
      have hd : v.val.1.2 ∣ z.val.1.2 * z.val.2.2 := hprod ▸ dvd_mul_right _ _
      rcases (hrow v).1.dvd_mul.mp hd with hd | hd
      · exact (Nat.prime_dvd_prime_iff_eq (hrow v).1 (hrow z).1).mp hd
      · have hbad := (Nat.prime_dvd_prime_iff_eq (hrow v).1 (haux' z).1).mp hd
        have hlower := (hrow v).2.1
        rw [hbad] at hlower
        exact (hsep.not_ge (hlower.trans (haux' z).2.2)).elim
    have hz' : v.val.2.2 = z.val.2.2 := by
      rw [hl'] at hprod
      exact mul_left_cancel₀ (hrow z).1.ne_zero hprod
    exact Subtype.ext (Prod.ext (Prod.ext ((hk v).symm.trans (hk z)) hl') (Prod.ext hr' hz'))
  have hc := Finset.card_le_card_of_injective hcode
  simp only [Codes, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hc' : (S.card : ℝ) ≤ (J.card : ℝ) * a * (F.card : ℝ) * (⌊U⌋₊ : ℝ) := by
    simpa only [Nat.cast_mul, mul_assoc] using (Nat.cast_le (α := ℝ)).mpr hc
  exact hc'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) (by positivity))

open Filter in
/-- The auxiliary interval grows at least as a fixed power of the height and stays below the row
interval, uniformly over all allowed cutoffs. Used in `lem:manyinputs`. -/
private theorem hit_scale_bounds {x c₀ : ℝ} (hx : 1 / 4 < x) (hx' : x < 1 / 2)
    (hc₀ : 0 < c₀) (C₂ : ℝ) :
    ∀ᶠ Z : ℝ in atTop, 1 < Z ∧ ∀ δ : ℝ, Real.log Z ^ (-C₂) ≤ δ → δ ≤ 1 →
      let Q := c₀ * Real.sqrt (δ * Z) / rowPrimeScale Z x
      Z ^ ((1 / 2 - x) / 2) ≤ Q ∧ 2 * Q < rowPrimeScale Z x := by
  let s : ℝ := (1 / 2 - x) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hgap : 0 < 2 * x - 1 / 2 := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ), (isLittleO_log_rpow_rpow_atTop (C₂ / 2) hs).def hc₀,
    (tendsto_rpow_atTop hgap).eventually_ge_atTop (2 * c₀ + 1)] with Z hZ hlo hhi
  have hZpos : 0 < Z := by linarith
  have hlog := Real.log_pos hZ
  have hZx := Real.rpow_pos_of_pos hZpos x
  have hlo' : Real.log Z ^ (C₂ / 2) ≤ c₀ * Z ^ s := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog.le _),
      abs_of_nonneg (Real.rpow_nonneg hZpos.le _)] using hlo
  refine ⟨hZ, fun δ hδ hδ' ↦ ?_⟩
  let Q := c₀ * Real.sqrt (δ * Z) / Z ^ x
  change Z ^ s ≤ Q ∧ 2 * Q < Z ^ x
  have hlower : c₀ * Z ^ (1 / 2 - x) / Real.log Z ^ (C₂ / 2) ≤ Q := by
    calc
      _ = c₀ * Real.sqrt (Real.log Z ^ (-C₂) * Z) / Z ^ x := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hlog.le _) Z, Real.sqrt_eq_rpow (Real.log Z ^ (-C₂)),
          ← Real.rpow_mul hlog.le, show -C₂ * (1 / 2) = -(C₂ / 2) by ring,
          Real.rpow_neg hlog.le, Real.sqrt_eq_rpow Z, Real.rpow_sub hZpos]
        ring
      _ ≤ Q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hδ hZpos.le)) hc₀.le) hZx.le
  have hupper : Q ≤ c₀ * Z ^ (1 / 2 - x) := by
    calc
      Q ≤ c₀ * Real.sqrt Z / Z ^ x := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by simpa using mul_le_mul_of_nonneg_right hδ' hZpos.le)) hc₀.le) hZx.le
      _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_sub hZpos, mul_div_assoc]
  constructor
  · refine le_trans ((le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).2 ?_) hlower
    calc
      Z ^ s * Real.log Z ^ (C₂ / 2) ≤ Z ^ s * (c₀ * Z ^ s) :=
        mul_le_mul_of_nonneg_left hlo' (by positivity)
      _ = c₀ * (Z ^ s * Z ^ s) := by ring
      _ = c₀ * Z ^ (1 / 2 - x) := by rw [← Real.rpow_add hZpos]; congr 2; dsimp [s]; ring
  · calc
      2 * Q ≤ 2 * (c₀ * Z ^ (1 / 2 - x)) := by gcongr
      _ = Z ^ (1 / 2 - x) * (2 * c₀) := by ring
      _ < Z ^ (1 / 2 - x) * Z ^ (2 * x - 1 / 2) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le (by linarith) hhi) (by positivity)
      _ = Z ^ x := by rw [← Real.rpow_add hZpos]; congr 1; ring

open Classical in
/-- The surviving auxiliary divisor and then the square root bound the number of
tuples above a specified input in `lem:manyinputs`. -/
@[blueprint "lem_rows_hit_fiber"]
theorem card_hit_fiber_le (a b L : ℕ) (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (J : Finset ℕ) (c₀ C₂ x : ℝ) (hc₀ : 0 < c₀) (hC₂ : 0 < C₂)
    (hx : 1 / 4 < x) (hx' : x < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀, ∀ δ : ℝ,
      (Real.log Z) ^ (-C₂) ≤ δ → δ ≤ 1 →
      let P := rowPrimeScale Z x
      let Q := c₀ * Real.sqrt (δ * Z) / P
      ∀ A T : Finset ℕ, A ⊆ shiftIntervalPrimes P → T ⊆ shiftIntervalPrimes Q →
        ∀ k t : ℕ, 0 < t → (t : ℝ) ≤ Z →
        (({z ∈ (A ×ˢ A) ×ˢ (T ×ˢ T) | Hits z k t L a b J}.card : ℕ) : ℝ) ≤
          C * (δ * Z) ^ (1 / 4 : ℝ) := by
  let s : ℝ := (1 / 2 - x) / 2
  let K : ℝ := 4 * ((J.sup id : ℕ) + 1 : ℝ) * ((a : ℝ) + b)
  have hs : 0 < s := by dsimp [s]; linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hK : 0 < K := by dsimp [K]; positivity
  let C := ((J.card : ℝ) * ((a : ℝ) + b) + C₂) * (1 / s) * (Real.sqrt K * Real.sqrt c₀)
  obtain ⟨Z₁, hZ₁⟩ := Filter.eventually_atTop.mp (hit_scale_bounds hx hx' hc₀ C₂)
  refine ⟨C, by dsimp [C]; positivity, max Z₁ 2, by norm_num, ?_⟩
  intro Z hZ δ hδ hδ' P Q A T hA hT k t ht htZ
  obtain ⟨hZpos, hsc⟩ := hZ₁ Z ((le_max_left _ _).trans hZ)
  obtain ⟨hQ, hsep⟩ := hsc δ hδ hδ'
  change Z ^ s ≤ Q at hQ
  have hlog := Real.log_pos hZpos
  have hZpositive : 0 < Z := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hZpositive x
  have hQ₁ : 1 < Q := (Real.one_lt_rpow hZpos hs).trans_le hQ
  have hQpos : 0 < Q := by linarith
  have hδpos : 0 < δ := (Real.rpow_pos_of_pos hlog _).trans_le hδ
  let F := t.primeFactors.filter fun r : ℕ ↦ Q ≤ (r : ℝ)
  have hQlog : s * Real.log Z ≤ Real.log Q := by
    rw [← Real.log_rpow hZpositive]
    exact Real.log_le_log (by positivity) hQ
  have hF : (F.card : ℝ) ≤ 1 / s := calc
    _ ≤ Real.log t / Real.log Q := card_large_primeFactors_le ht hQ₁
    _ ≤ Real.log Z / Real.log Q := div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast ht) htZ) (Real.log_nonneg hQ₁.le)
    _ ≤ Real.log Z / (s * Real.log Z) := div_le_div_of_nonneg_left hlog.le (by positivity) hQlog
    _ = 1 / s := by field_simp
  have hKb {d : ℕ} (hd : d ≤ a + b) (j : ℕ) (hj : j ∈ J) : 4 * (j : ℝ) * d ≤ K := by
    dsimp [K]
    have hj' : (j : ℝ) ≤ (J.sup id : ℕ) := by exact_mod_cast (Finset.le_sup (f := id) hj : j ≤ _)
    have hd' : (d : ℝ) ≤ (a : ℝ) + b := by exact_mod_cast hd
    gcongr
    linarith
  let S₁ := {z ∈ (A ×ˢ A) ×ˢ (T ×ˢ T) | HitSide z k t L a b J}
  let swap (z : (ℕ × ℕ) × (ℕ × ℕ)) := (z.1.swap, z.2.swap)
  let S₂ := {z ∈ (A ×ˢ A) ×ˢ (T ×ˢ T) | HitSide (swap z) k t L b a J}
  let S₂' := {z ∈ (A ×ˢ A) ×ˢ (T ×ˢ T) | HitSide z k t L b a J}
  have hS₂ : S₂.card ≤ S₂'.card := by
    apply Finset.card_le_card_of_injOn swap
    · intro z hz
      have ⟨hm, hh⟩ := Finset.mem_filter.mp (show z ∈ S₂ from hz)
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := by simpa only [Finset.mem_product] using hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, Finset.mem_product.mpr ⟨h₄, h₃⟩⟩, hh⟩
    · intro y _ z _ hyz
      exact congrArg swap hyz
  have hsplit : {z ∈ (A ×ˢ A) ×ˢ (T ×ˢ T) | Hits z k t L a b J} = S₁ ∪ S₂ := by
    ext z
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, ← and_or_left]
    rfl
  have hroot : Real.sqrt (K * (P * Q)) =
      Real.sqrt K * Real.sqrt c₀ * (δ * Z) ^ (1 / 4 : ℝ) := by
    have heq : P * Q = c₀ * Real.sqrt (δ * Z) := by dsimp [Q]; field_simp
    rw [heq, Real.sqrt_mul hK.le, Real.sqrt_mul hc₀.le, mul_assoc, Real.sqrt_eq_rpow (δ * Z),
      Real.sqrt_eq_rpow ((δ * Z) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hsplit]
  calc
    _ ≤ (S₁.card : ℝ) + (S₂'.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add_left hS₂ _)
    _ ≤ (J.card : ℝ) * a * (F.card : ℝ) * Real.sqrt (K * (P * Q)) +
        (J.card : ℝ) * b * (F.card : ℝ) * Real.sqrt (K * (P * Q)) :=
      add_le_add (card_hit_side_le ha hb hL ht J hQpos.le hsep (hKb (Nat.le_add_left b a)) hA hT)
        (card_hit_side_le hb ha hL ht J hQpos.le hsep (hKb (Nat.le_add_right a b)) hA hT)
    _ = (J.card : ℝ) * ((a : ℝ) + b) * (F.card : ℝ) * Real.sqrt (K * (P * Q)) := by ring
    _ ≤ ((J.card : ℝ) * ((a : ℝ) + b) + C₂) * (1 / s) * Real.sqrt (K * (P * Q)) := by
      gcongr
      linarith
    _ = _ := by rw [hroot]; dsimp [C]; ring

end PartitionParityEtaPowers.Rows
