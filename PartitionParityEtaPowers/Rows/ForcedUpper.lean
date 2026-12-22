/-
Copyright (c) 2026 PartitionParityEtaPowers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PartitionParityEtaPowers contributors
-/
module

public import BlueprintAttribute
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import PartitionParityEtaPowers.Counts
public import PartitionParityEtaPowers.Inputs.Sieve
public import PartitionParityEtaPowers.RowObjects
public import PartitionParityEtaPowers.Rows.Objects
public import PartitionParityEtaPowers.ShiftObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring
import PartitionParityEtaPowers.Rows.DivisorAllowance
import PartitionParityEtaPowers.Rows.TwoRoots

/-! # Upper count retaining every common divisor -/

@[expose] public section

noncomputable section

namespace PartitionParityEtaPowers.Rows

private def oddArguments (D : LocalData) (Y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊Y⌋₊ + 1)).filter fun n => D.Admissible n ∧ delta D.F n = 1

private theorem mem_oddArguments {D : LocalData} {Y : ℝ} {n : ℕ} :
    n ∈ oddArguments D Y ↔ (n : ℝ) ≤ Y ∧ D.Admissible n ∧ delta D.F n = 1 := by
  classical
  simp only [oddArguments, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨h, hn, hp⟩
    exact ⟨(Nat.le_floor_iff' (Nat.ne_of_gt hn.1)).mp h, hn, hp⟩
  · rintro ⟨h, hn, hp⟩
    exact ⟨Nat.le_floor h, hn, hp⟩

private theorem card_oddArguments (D : LocalData) (Y : ℝ) :
    (oddArguments D Y).card = D.oddCount Y := by
  rw [← Set.ncard_coe_finset]
  unfold LocalData.oddCount LocalData.parityCount countUpTo
  congr 1
  ext n
  exact mem_oddArguments

private theorem card_biUnion_real_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (F : α → Finset β) (w : α → ℝ)
    (h : ∀ a ∈ S, ((F a).card : ℝ) ≤ w a) :
    ((S.biUnion F).card : ℝ) ≤ ∑ a ∈ S, w a := by
  calc
    ((S.biUnion F).card : ℝ) ≤ ∑ a ∈ S, ((F a).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum h

private theorem card_biUnion_real_le_mul {α β : Type*} [DecidableEq β]
    (S : Finset α) (F : α → Finset β) {w : ℝ}
    (h : ∀ a ∈ S, ((F a).card : ℝ) ≤ w) :
    ((S.biUnion F).card : ℝ) ≤ S.card * w := by
  simpa using card_biUnion_real_le S F (fun _ => w) h

/-- Membership already yields the upper bound, without using the maximal shift's membership.
Used in `prop:alternative`. -/
private theorem shift_pos_le_bound {F S : Finset ℕ} {j : ℕ} (hj : j ∈ shiftSet F S) :
    0 < j ∧ j ≤ shiftBound F S := by
  classical
  simp only [shiftSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image] at hj
  obtain ⟨⟨d, hd, b, hb, rfl⟩, hj, _⟩ := hj
  obtain ⟨hdvd, hdne⟩ := Nat.mem_divisors.mp hd
  have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero hdne) hdvd
  have hble : b ≤ F.sup id := Finset.le_sup (f := id) hb
  refine ⟨hj, ?_⟩
  rw [shiftBound, mul_comm]
  gcongr

private theorem div_sq_eq_mul_divs {s m e : ℕ} (he : 0 < e) (hs : e ∣ s) (hm : e ∣ m) :
    s * m / e ^ 2 = (s / e) * (m / e) := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := hm
  rw [show (e * a) * (e * b) = e ^ 2 * (a * b) by ring,
    Nat.mul_div_cancel_left _ (pow_pos he _), Nat.mul_div_cancel_left _ he,
    Nat.mul_div_cancel_left _ he]

private def columnRootCandidates (B m : ℕ) (Q : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊Q⌋₊ + 1)).filter fun v => Odd v ∧ (B : ℤ) ∣ (v : ℤ) ^ 2 + m

private theorem mem_columnRootCandidates {B m v : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) :
    v ∈ columnRootCandidates B m Q ↔
      (v : ℝ) ≤ Q ∧ Odd v ∧ (B : ℤ) ∣ (v : ℤ) ^ 2 + m := by
  classical
  simp only [columnRootCandidates, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff hQ]

/-- Quotient and remainder separate the choice of a residue from its lifts into the box.
Used in `prop:alternative`. -/
private theorem card_columnRootCandidates {B : ℕ} (hpow : IsPowerOfFour B) (hB : 16 ≤ B)
    (m : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    ((columnRootCandidates B m Q).card : ℝ) ≤ 4 * (1 + Q / B) := by
  classical
  have hBpos : 0 < B := by omega
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hBpos
  obtain ⟨k, hk⟩ := hpow
  have htwo : B = 2 ^ (2 * k) := by rw [pow_mul, hk]; norm_num
  have hk' : 3 ≤ 2 * k := by
    by_contra! h
    have hkle : k ≤ 1 := by omega
    have hp : 4 ^ k ≤ (4 : ℕ) ^ 1 := Nat.pow_le_pow_right (by decide) hkle
    omega
  have hBeven : Even B := by
    rw [htwo, show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
    exact even_two.mul_left _
  let R := (Finset.range B).filter fun r : ℕ => Odd r ∧ (B : ℤ) ∣ (r : ℤ) ^ 2 - (-(m : ℤ))
  let T := Finset.range (⌊Q / (B : ℝ)⌋₊ + 1)
  have hR : R.card ≤ 4 := by
    simpa only [R, htwo, Nat.cast_pow, Nat.cast_ofNat] using
      card_odd_square_roots_le (2 * k) hk' (-(m : ℤ))
  have hT : (T.card : ℝ) ≤ 1 + Q / B := by
    simp only [T, Finset.card_range, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ)]
    exact add_le_add_right (Nat.floor_le (div_nonneg hQ hBr.le)) 1
  have hcard : (columnRootCandidates B m Q).card ≤ (R ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun v => (v % B, v / B))
    · intro v hv
      obtain ⟨hvQ, hvodd, hvmod⟩ := (mem_columnRootCandidates hQ).mp hv
      have hc : ((v % B : ℕ) : ℤ) ≡ (v : ℤ) [ZMOD (B : ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq v B)
      have hd := Int.modEq_iff_dvd.mp (hc.pow 2)
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hBpos),
        hvodd.mod_even hBeven, ?_⟩, ?_⟩
      · convert Int.dvd_sub hvmod hd using 1
        ring
      · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor
          ((Nat.cast_div_le (α := ℝ)).trans (div_le_div_of_nonneg_right hvQ hBr.le))))
    · intro u _ v _ huv
      have hr := congrArg Prod.fst huv
      have hq := congrArg Prod.snd huv
      calc
        u = u % B + B * (u / B) := (Nat.mod_add_div u B).symm
        _ = v % B + B * (v / B) := by rw [show u % B = v % B from hr,
          show u / B = v / B from hq]
        _ = v := Nat.mod_add_div v B
  calc
    ((columnRootCandidates B m Q).card : ℝ) ≤ ((R ×ˢ T).card : ℝ) := by exact_mod_cast hcard
    _ = (R.card : ℝ) * T.card := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ 4 * (1 + Q / B) := mul_le_mul (by exact_mod_cast hR) hT (by positivity) (by norm_num)

/-- Recover the ordered factorization of a forced argument, with the common divisor
restricted to `Es` (`prop:alternative`, `lem:interval`). -/
@[blueprint "lem_rows_forced_upper"]
theorem forcedOn_card_le (hdiv : Inputs.DivisorLogLogBound) (D : LocalData) (hD : D.Restricted)
    (K x : ℝ) (hK : 1 ≤ K) (hx : 0 < x) (hx' : x < 1) (H : ℝ → ℕ)
    (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) (Es : ℕ → Prop) [DecidablePred Es] :
    ∃ C₀ > (0 : ℝ), ∀ C₃ ≥ C₀, ∃ C > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
      let P := rowPrimeScale Z x
      let η := C₃ / Real.log (Real.log Z)
      ∀ U b : ℝ, 0 < U → U ≤ rowInputScale K Z x → 0 ≤ b → b ≤ x →
        ∀ B : ℕ, IsPowerOfFour B → 16 ≤ B → (B : ℝ) ≤ Z ^ b →
        ∀ A : Finset ℕ, A ⊆ shiftIntervalPrimes P →
          let X := Z ^ (1 + 2 * b)
          ((forcedOn D A B U Es).card : ℝ) ≤ C * Z ^ η * Real.sqrt (P / B) *
            ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt X⌋₊).filter Es, (H (X / (e : ℝ) ^ 2) : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hallow⟩ := divisor_allowance hdiv (A := 3) (c := 1) (d := 1)
    (by norm_num) (by norm_num) (by norm_num)
  let J := shiftBound D.F D.S
  have hJr : 0 < (J : ℝ) := by
    obtain ⟨p, hp⟩ := hD.1
    obtain ⟨j, hj⟩ := D.nonempty
    have hM : 0 < D.S.prod id := by
      rw [← Finset.mul_prod_erase D.S id hp]
      exact mul_pos (D.primes p hp).1.pos
        (Finset.prod_pos fun q hq => (D.primes q (Finset.mem_of_mem_erase hq)).1.pos)
    exact_mod_cast Nat.mul_pos (pow_pos hM 2)
      ((D.valid j hj).1.trans_le (Finset.le_sup (f := id) hj))
  let Ajs := shiftSet D.F D.S
  let L : ℝ := 4 * (1 + Real.sqrt (2 * J))
  let C : ℝ := K * ((Ajs.card : ℝ) + 1) * L
  have hKpos : 0 < K := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C₀, hC₀, fun C₃ hC₃ => ?_⟩
  obtain ⟨Z₀, hZ₀, hdivisor⟩ := hallow C₃ hC₃
  refine ⟨C, hC, Z₀, hZ₀, ?_⟩
  intro Z hZ P η U b hU hUS hb hbx B hpow hB hBZ A hA X
  have hZ1 : 1 ≤ Z := hZ₀.le.trans hZ
  have hZpos : 0 < Z := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hZpos x
  have hX : 0 < X := Real.rpow_pos_of_pos hZpos _
  have hBr : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hBP : (B : ℝ) ≤ P := hBZ.trans (Real.rpow_le_rpow_of_exponent_le hZ1 hbx)
  have hX3 : X ≤ Z ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
  have hXB : Z * (B : ℝ) ^ 2 ≤ X := by
    calc
      Z * (B : ℝ) ^ 2 ≤ Z * (Z ^ b) ^ 2 := by gcongr
      _ = X := by
        change Z * (Z ^ b) ^ 2 = Z ^ (1 + 2 * b)
        rw [show (Z ^ b) ^ (2 : ℕ) = (Z ^ b) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hZpos.le, mul_comm b 2, Real.rpow_add hZpos, Real.rpow_one]
  have htau (n : ℕ) (hn : 1 ≤ n) (hnX : (n : ℝ) ≤ X) :
      (n.divisors.card : ℝ) ≤ Z ^ η := by
    have hd := hdivisor Z hZ n hn (hnX.trans hX3)
    rw [one_mul, Real.rpow_one] at hd
    calc
      (n.divisors.card : ℝ) = 1 * n.divisors.card := (one_mul _).symm
      _ ≤ (1 + Real.log Z) * n.divisors.card := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.log_nonneg hZ1))
          (Nat.cast_nonneg _)
      _ ≤ Z ^ η := hd
  let Q := Real.sqrt (2 * J * B * P)
  let R := Real.sqrt (P / B)
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR₁ : 1 ≤ R := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hBr).mpr (by simpa using hBP))
  have hQdiv : Q / B = Real.sqrt (2 * J) * R := by
    dsimp [Q, R]
    have heq : (2 : ℝ) * J * B * P = (2 * J * (P / B)) * (B : ℝ) ^ 2 := by field_simp
    rw [heq, Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) * J * (P / B)), Real.sqrt_sq hBr.le,
      Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) * J), mul_div_cancel_right₀ _ hBr.ne']
  have hroots (m : ℕ) : ((columnRootCandidates B m Q).card : ℝ) ≤ L * R := by
    refine (card_columnRootCandidates hpow hB m hQ).trans ?_
    rw [hQdiv]
    dsimp [L]
    nlinarith only [hR₁]
  -- Cover the columns by images indexed by the divisor, argument, and ordered factorization.
  let E := Finset.Icc 1 ⌊Real.sqrt X⌋₊
  let Y (e : ℕ) := X / (K * (e : ℝ) ^ 2)
  let columns (e n d : ℕ) : Finset (ℕ × ℕ) :=
    (Ajs ×ˢ columnRootCandidates B (e * (n / d)) Q).image fun jv =>
      ((e * (n / d) + jv.2 ^ 2) / (jv.1 * B), e * d)
  let fromArgument (e n : ℕ) := n.divisors.biUnion (columns e n)
  let fromDivisor (e : ℕ) := (oddArguments D (Y e)).biUnion (fromArgument e)
  have hcover : forcedOn D A B U Es ⊆ (E.filter Es).biUnion fromDivisor := by
    rintro ⟨l, s⟩ hls
    obtain ⟨⟨hl, hs, _⟩, hsc, j, hj, v, hv, e, he, hEse, hadm, hpar⟩ := mem_forcedOn.mp hls
    let m := j * B * l - v ^ 2
    let n := s * m / e ^ 2
    change e ∈ (s.gcd m).divisors at he
    change D.Admissible n at hadm
    change delta D.F ((n : ℕ) : ℤ) = 1 at hpar
    have hv' := hv
    simp only [squareShiftRoots, Finset.mem_filter, one_mul] at hv'
    have hv2 : v ^ 2 < j * B * l := hv'.2.2
    have hmsum : m + v ^ 2 = j * B * l := Nat.sub_add_cancel hv2.le
    obtain ⟨hjpos, hjJ⟩ := shift_pos_le_bound hj
    have hlP : (l : ℝ) ≤ 2 * P := by
      have hi := hA hl
      simp only [shiftIntervalPrimes, Finset.mem_filter, Finset.mem_Icc] at hi
      exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * P)).mp hi.1.2
    have hheight : ((j : ℝ) * B * l) ≤ 2 * J * B * P := by
      calc
        (j : ℝ) * B * l ≤ (J : ℝ) * B * (2 * P) := by gcongr
        _ = _ := by ring
    have hm : (m : ℝ) ≤ 2 * J * B * P :=
      (by exact_mod_cast Nat.sub_le (j * B * l) (v ^ 2) : (m : ℝ) ≤ (j : ℝ) * B * l).trans hheight
    have hsc' : (s : ℝ) ≤ B * rowInputScale K Z x / (2 * J) :=
      hsc.le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUS hBr.le)
        (by positivity))
    have hprod : K * s * m ≤ X := by
      have hSpos : 0 < rowInputScale K Z x := hU.trans_le hUS
      calc
        K * s * m ≤ K * (B * rowInputScale K Z x / (2 * J)) * (2 * J * B * P) := by
          gcongr
        _ = Z * (B : ℝ) ^ 2 / 4 := by
          unfold rowInputScale
          change K * (B * (Z / (4 * K * P)) / (2 * J)) * (2 * J * B * P) = _
          field_simp
        _ ≤ Z * (B : ℝ) ^ 2 := by nlinarith only [show 0 ≤ Z * (B : ℝ) ^ 2 by positivity]
        _ ≤ X := hXB
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    have hEr : 0 < (e : ℝ) := by exact_mod_cast hepos
    have hse : e ∣ s := (Nat.dvd_of_mem_divisors he).trans (Nat.gcd_dvd_left _ _)
    have hme : e ∣ m := (Nat.dvd_of_mem_divisors he).trans (Nat.gcd_dvd_right _ _)
    let d := s / e
    have hnfactor : n = d * (m / e) := div_sq_eq_mul_divs hepos hse hme
    have hs_eq : e * d = s := by rw [mul_comm]; exact Nat.div_mul_cancel hse
    have hdpos : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd
      rw [hd, mul_zero] at hs_eq
      exact (Nat.ne_of_gt hs) hs_eq.symm
    have hm_eq : e * (n / d) = m := by
      rw [hnfactor, Nat.mul_div_cancel_left _ hdpos, mul_comm, Nat.div_mul_cancel hme]
    have hsm : e ^ 2 * n = s * m := by
      rw [hnfactor]
      calc
        e ^ 2 * (d * (m / e)) = (e * d) * ((m / e) * e) := by ring
        _ = _ := by rw [hs_eq, Nat.div_mul_cancel hme]
    have hkn : K * (e : ℝ) ^ 2 * n ≤ X := by
      have hr := congrArg (fun q : ℕ => (q : ℝ)) hsm
      push_cast at hr
      simpa only [mul_assoc, hr] using hprod
    have hnY : (n : ℝ) ≤ Y e := by
      apply (le_div_iff₀ (by positivity : 0 < K * (e : ℝ) ^ 2)).mpr
      rw [mul_comm]
      exact hkn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hadm.1
    have heX : (e : ℝ) ^ 2 ≤ X := calc
      (e : ℝ) ^ 2 = 1 * (e : ℝ) ^ 2 * 1 := by ring
      _ ≤ K * (e : ℝ) ^ 2 * n := by gcongr
      _ ≤ X := hkn
    have heE : e ∈ E.filter Es := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hepos, Nat.le_floor (Real.le_sqrt_of_sq_le heX)⟩, hEse⟩
    have hnarg : n ∈ oddArguments D (Y e) := mem_oddArguments.mpr ⟨hnY, hadm, hpar⟩
    have hdvd : d ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨⟨m / e, hnfactor⟩, hadm.1.ne'⟩
    have hvQ : (v : ℝ) ≤ Q := Real.le_sqrt_of_sq_le
      ((by exact_mod_cast hv2.le : (v : ℝ) ^ 2 ≤ (j : ℝ) * B * l).trans hheight)
    have hvodd : Odd v := Nat.coprime_two_right.mp
      (hv'.2.1.coprime_dvd_right (show 2 ∣ 6 * D.M by exact dvd_mul_of_dvd_left (by decide) _))
    have hvmod : (B : ℤ) ∣ (v : ℤ) ^ 2 + m := by
      have heq := congrArg (fun q : ℕ => (q : ℤ)) hmsum
      push_cast at heq
      rw [add_comm, heq]
      exact ⟨(j : ℤ) * l, by ring⟩
    refine Finset.mem_biUnion.mpr ⟨e, heE, Finset.mem_biUnion.mpr ⟨n, hnarg,
      Finset.mem_biUnion.mpr ⟨d, hdvd, Finset.mem_image.mpr ⟨(j, v), ?_, ?_⟩⟩⟩⟩
    · apply Finset.mem_product.mpr
      refine ⟨hj, ?_⟩
      change v ∈ columnRootCandidates B (e * (n / d)) Q
      rw [hm_eq]
      exact (mem_columnRootCandidates hQ).mpr ⟨hvQ, hvodd, hvmod⟩
    · dsimp only
      rw [hm_eq, hs_eq, hmsum, Nat.mul_div_cancel_left _ (Nat.mul_pos hjpos (by omega : 0 < B))]
  have harg (e : ℕ) (he : e ∈ E.filter Es) :
      ((oddArguments D (Y e)).card : ℝ) ≤ K * H (X / (e : ℝ) ^ 2) := by
    have hepos : 0 < (e : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    by_cases hY : 1 ≤ Y e
    · have heq : K * Y e = X / (e : ℝ) ^ 2 := by dsimp [Y]; field_simp
      rw [card_oddArguments, ← heq]
      exact hdom _ hY
    · have hnil : oddArguments D (Y e) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hnY, hnp, _⟩ := mem_oddArguments.mp hn
        have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hnp.1
        exact hY (hn₁.trans hnY)
      rw [hnil, Finset.card_empty, Nat.cast_zero]
      positivity
  let F : ℝ := ((Ajs.card : ℝ) + 1) * L * R
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hcols (e n d : ℕ) : ((columns e n d).card : ℝ) ≤ F := by
    calc
      ((columns e n d).card : ℝ) ≤ ((Ajs ×ˢ columnRootCandidates B (e * (n / d)) Q).card : ℝ) :=
        by exact_mod_cast Finset.card_image_le
      _ = (Ajs.card : ℝ) * (columnRootCandidates B (e * (n / d)) Q).card := by
        rw [Finset.card_product, Nat.cast_mul]
      _ ≤ F := by
        dsimp [F]
        rw [mul_assoc]
        exact mul_le_mul (by linarith) (hroots _) (by positivity) (by positivity)
  have hfromArg (e : ℕ) (he : e ∈ E.filter Es) (n : ℕ)
      (hn : n ∈ oddArguments D (Y e)) :
      ((fromArgument e n).card : ℝ) ≤ Z ^ η * F := by
    have he₁ : (1 : ℝ) ≤ e := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    obtain ⟨hnY, hnpos, _⟩ := mem_oddArguments.mp hn
    have hnX : (n : ℝ) ≤ X := hnY.trans (div_le_self hX.le (by
      calc (1 : ℝ) = 1 * 1 ^ 2 := by norm_num
      _ ≤ K * (e : ℝ) ^ 2 := by gcongr))
    exact (card_biUnion_real_le_mul n.divisors (columns e n) (fun d _ => hcols e n d)).trans
      (mul_le_mul_of_nonneg_right (htau n hnpos.1 hnX) hF)
  have hfromDiv (e : ℕ) (he : e ∈ E.filter Es) :
      ((fromDivisor e).card : ℝ) ≤ (K * H (X / (e : ℝ) ^ 2)) * (Z ^ η * F) :=
    (card_biUnion_real_le_mul (oddArguments D (Y e)) (fromArgument e) (hfromArg e he)).trans
      (mul_le_mul_of_nonneg_right (harg e he) (by positivity))
  calc
    ((forcedOn D A B U Es).card : ℝ) ≤ (((E.filter Es).biUnion fromDivisor).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ e ∈ E.filter Es, (K * H (X / (e : ℝ) ^ 2)) * (Z ^ η * F) :=
      card_biUnion_real_le (E.filter Es) fromDivisor _ hfromDiv
    _ = C * Z ^ η * R * ∑ e ∈ E.filter Es, (H (X / (e : ℝ) ^ 2) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      dsimp [C, F]
      ring

/-- `prop:alternative` keeps every common divisor: the case `Es = True`. -/
@[blueprint "lem_rows_forced_upper"]
theorem forced_card_le (hdiv : Inputs.DivisorLogLogBound) (D : LocalData) (hD : D.Restricted)
    (K x : ℝ) (hK : 1 ≤ K) (hx : 0 < x) (hx' : x < 1) (H : ℝ → ℕ)
    (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) :
    ∃ C₀ > (0 : ℝ), ∀ C₃ ≥ C₀, ∃ C > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
      let P := rowPrimeScale Z x
      let η := C₃ / Real.log (Real.log Z)
      ∀ U b : ℝ, 0 < U → U ≤ rowInputScale K Z x → 0 ≤ b → b ≤ x →
        ∀ B : ℕ, IsPowerOfFour B → 16 ≤ B → (B : ℝ) ≤ Z ^ b →
        ∀ A : Finset ℕ, A ⊆ shiftIntervalPrimes P →
          let X := Z ^ (1 + 2 * b)
          ((forced D A B U).card : ℝ) ≤ C * Z ^ η * Real.sqrt (P / B) *
            ∑ e ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (H (X / (e : ℝ) ^ 2) : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hall⟩ := forcedOn_card_le hdiv D hD K x hK hx hx' H hdom (fun _ ↦ True)
  refine ⟨C₀, hC₀, fun C₃ hC₃ ↦ ?_⟩
  obtain ⟨C, hC, Z₀, hZ₀, hmain⟩ := hall C₃ hC₃
  refine ⟨C, hC, Z₀, hZ₀, ?_⟩
  intro Z hZ P η U b hU hUS hb hbx B hpow hB hBZ A hA X
  have hkey : ((forcedOn D A B U fun _ : ℕ ↦ True).card : ℝ) ≤
      C * Z ^ (C₃ / Real.log (Real.log Z)) * Real.sqrt (rowPrimeScale Z x / B) *
        ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (Z ^ (1 + 2 * b))⌋₊).filter (fun _ : ℕ ↦ True),
          (H (Z ^ (1 + 2 * b) / (e : ℝ) ^ 2) : ℝ) :=
    hmain Z hZ U b hU hUS hb hbx B hpow hB hBZ A hA
  have hfil : (Finset.Icc 1 ⌊Real.sqrt (Z ^ (1 + 2 * b))⌋₊).filter (fun _ : ℕ ↦ True) = Finset.Icc 1 ⌊Real.sqrt (Z ^ (1 + 2 * b))⌋₊ :=
    Finset.filter_true_of_mem fun _ _ ↦ trivial
  rw [hfil] at hkey
  exact hkey

/-- `lem:interval` sieves the columns, so the two factors are coprime and the divisor sum
has the single term at `e = 1`. -/
@[blueprint "lem_rows_forced_coprime_upper"]
theorem forcedCoprime_card_le (hdiv : Inputs.DivisorLogLogBound) (D : LocalData)
    (hD : D.Restricted)
    (K x : ℝ) (hK : 1 ≤ K) (hx : 0 < x) (hx' : x < 1) (H : ℝ → ℕ)
    (hdom : ∀ Y ≥ (1 : ℝ), (D.oddCount Y : ℝ) ≤ K * H (K * Y)) :
    ∃ C₀ > (0 : ℝ), ∀ C₃ ≥ C₀, ∃ C > (0 : ℝ), ∃ Z₀ > (1 : ℝ), ∀ Z ≥ Z₀,
      let P := rowPrimeScale Z x
      let η := C₃ / Real.log (Real.log Z)
      ∀ U b : ℝ, 0 < U → U ≤ rowInputScale K Z x → 0 ≤ b → b ≤ x →
        ∀ B : ℕ, IsPowerOfFour B → 16 ≤ B → (B : ℝ) ≤ Z ^ b →
        ∀ A : Finset ℕ, A ⊆ shiftIntervalPrimes P →
          let X := Z ^ (1 + 2 * b)
          ((forcedCoprime D A B U).card : ℝ) ≤ C * Z ^ η * Real.sqrt (P / B) * (H X : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hall⟩ := forcedOn_card_le hdiv D hD K x hK hx hx' H hdom (fun e ↦ e = 1)
  refine ⟨C₀, hC₀, fun C₃ hC₃ ↦ ?_⟩
  obtain ⟨C, hC, Z₀, hZ₀, hmain⟩ := hall C₃ hC₃
  refine ⟨C, hC, max Z₀ 1, lt_of_lt_of_le hZ₀ (le_max_left _ _), ?_⟩
  intro Z hZ P η U b hU hUS hb hbx B hpow hB hBZ A hA X
  have hZ1 : 1 ≤ Z := (le_max_right Z₀ 1).trans hZ
  have hX1 : (1 : ℝ) ≤ Z ^ (1 + 2 * b) := Real.one_le_rpow hZ1 (by linarith)
  have hfl : 1 ≤ ⌊Real.sqrt (Z ^ (1 + 2 * b))⌋₊ := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hX1)
  have hkey : ((forcedOn D A B U fun e ↦ e = 1).card : ℝ) ≤
      C * Z ^ (C₃ / Real.log (Real.log Z)) * Real.sqrt (rowPrimeScale Z x / B) *
        ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (Z ^ (1 + 2 * b))⌋₊).filter (fun e ↦ e = 1),
          (H (Z ^ (1 + 2 * b) / (e : ℝ) ^ 2) : ℝ) :=
    hmain Z ((le_max_left Z₀ 1).trans hZ) U b hU hUS hb hbx B hpow hB hBZ A hA
  have hfil : (Finset.Icc 1 ⌊Real.sqrt (Z ^ (1 + 2 * b))⌋₊).filter (fun e ↦ e = 1) = {1} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · exact fun h ↦ h.2
    · rintro rfl
      exact ⟨⟨le_refl 1, hfl⟩, rfl⟩
  rw [hfil, Finset.sum_singleton, Nat.cast_one, one_pow, div_one] at hkey
  exact hkey

end PartitionParityEtaPowers.Rows
