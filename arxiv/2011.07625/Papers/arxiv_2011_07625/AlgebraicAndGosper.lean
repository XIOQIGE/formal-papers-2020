module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Two Quick Proofs of a Catalan Lemma Needed by Lisa
Sauermann and Yuval Wigderson", arXiv:2011.07625v1 (2020-11-15), https://arxiv.org/abs/2011.07625.
Original paper copyright (c) 2020 Shalosh B. Ekhad and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Algebraic and Gosper Proofs of the Ekhad–Zeilberger Catalan Identities

This module formalizes Ekhad's Gosper telescoping proof of Identity `(1)` and a generating-function
proof of Identity `(3)` over arbitrary commutative binomial rings from Shalosh B. Ekhad and Doron
Zeilberger, *Two Quick Proofs of a Catalan Lemma Needed by Lisa Sauermann and Yuval Wigderson*
(`arXiv:2011.07625v1`, 2020-11-15):

1. **Proof 1 of Identity `(1)` via Gosper's telescoping certificate**:
   - `Papers.«arxiv-2011.07625».gosperCertOne`,
     `Papers.«arxiv-2011.07625».gosperCertOne_def`,
     `Papers.«arxiv-2011.07625».gosperCertOne_succ_self`,
     `Papers.«arxiv-2011.07625».gosperCertOne_zero`,
     `Papers.«arxiv-2011.07625».gosperCertOne_succ_sub`.
   - `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_zero_of_gosper`,
     `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_ite_of_gosper`, and
     `Papers.«arxiv-2011.07625».centralBinom_div_choose_alt_sum_eq_zero_of_gosper`.
2. **Power-series proof of Identity `(3)`**:
   - `Papers.«arxiv-2011.07625».catalan_choose_identity3_general` over any commutative binomial
     ring `R`, specialized to `ℤ` (`Papers.«arxiv-2011.07625».catalan_choose_identity3_int`), `ℕ`
     (`Papers.«arxiv-2011.07625».catalan_choose_identity3_nat`), and `Polynomial ℚ`
     (`Papers.«arxiv-2011.07625».catalan_choose_identity3_poly`).

## Source correspondence

- `main.tex` lines 40–49 (Identity `(1)`, Proof 1 via Gosper's algorithm):
  `Papers.«arxiv-2011.07625».gosperCertOne`,
  `Papers.«arxiv-2011.07625».gosperCertOne_succ_sub`,
  `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_zero_of_gosper`,
  `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_ite_of_gosper`,
  `Papers.«arxiv-2011.07625».centralBinom_div_choose_alt_sum_eq_zero_of_gosper`.
- `main.tex` lines 100–103 (Identity `(3)` over commutative binomial rings):
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_general`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_int`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_nat`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_poly`.
-/

@[expose] public section

namespace Papers.arxiv_2011_07625

/-! ### 1. Proof 1 of Identity `(1)` via Gosper's telescoping certificate -/

/-- Gosper's telescoping certificate `G(s, i)` for the alternating Catalan–binomial sum
`∑ i, (-1)^i * C_i * choose (i + 1) (s - i)` over `0 ≤ i ≤ s`, extended by `0` for `i > s`. -/
def gosperCertOne (s i : ℕ) : ℤ :=
  if i ≤ s then
    (-1 : ℤ) ^ (i + 1) * (2 * (i : ℤ) - s) * (2 * (i : ℤ) + 1 - s) *
      (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ)
  else 0

/-- Unfolding lemma for `gosperCertOne`. -/
theorem gosperCertOne_def (s i : ℕ) :
    gosperCertOne s i =
      if i ≤ s then
        (-1 : ℤ) ^ (i + 1) * (2 * (i : ℤ) - s) * (2 * (i : ℤ) + 1 - s) *
          (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ)
      else 0 :=
  rfl

@[simp]
theorem gosperCertOne_succ_self (s : ℕ) : gosperCertOne s (s + 1) = 0 := by
  simp [gosperCertOne]

/-- For `1 ≤ s`, the Gosper certificate vanishes at `i = 0`. -/
theorem gosperCertOne_zero {s : ℕ} (hs : 1 ≤ s) : gosperCertOne s 0 = 0 := by
  rw [gosperCertOne, ite_eq_left (Nat.zero_le s)]
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp
  · simp [Nat.choose_eq_zero_of_lt hs2]

private lemma catalan_succ_mul_int (i : ℕ) :
    ((i : ℤ) + 2) * (catalan (i + 1) : ℤ) = 2 * (2 * (i : ℤ) + 1) * (catalan i : ℤ) := by
  have hnat : (i + 1) * ((i + 2) * catalan (i + 1)) =
      (i + 1) * (2 * (2 * i + 1) * catalan i) := by
    calc
      (i + 1) * ((i + 2) * catalan (i + 1))
          = (i + 1) * (i + 1).centralBinom := by
            rw [succ_mul_catalan_eq_centralBinom (i + 1)]
      _ = 2 * (2 * i + 1) * i.centralBinom := Nat.succ_mul_centralBinom_succ i
      _ = 2 * (2 * i + 1) * ((i + 1) * catalan i) := by
            rw [succ_mul_catalan_eq_centralBinom i]
      _ = (i + 1) * (2 * (2 * i + 1) * catalan i) := by ring
  have hcancel : (i + 2) * catalan (i + 1) = 2 * (2 * i + 1) * catalan i :=
    Nat.mul_left_cancel (Nat.succ_pos i) hnat
  exact_mod_cast hcancel

private lemma choose_gosper_step_int (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ((a : ℤ) + 1 - b) * ((a : ℤ) + 2 - b) * ((a + 1).choose (b - 1) : ℤ) =
      ((a : ℤ) + 1) * (b : ℤ) * (a.choose b : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  simp only [Nat.add_sub_cancel]
  by_cases hka : k + 1 ≤ a
  · have h1 : (a.choose k : ℤ) * ((a : ℤ) + 1) =
        ((a + 1).choose k : ℤ) * ((a : ℤ) + 1 - k) := by
      have hn := Nat.choose_mul_succ_eq a k
      have hsub : ((a + 1 - k : ℕ) : ℤ) = (a : ℤ) + 1 - k := by omega
      have hn' : (a.choose k : ℤ) * ((a : ℤ) + 1) =
          ((a + 1).choose k : ℤ) * ((a + 1 - k : ℕ) : ℤ) := by
        exact_mod_cast hn
      rw [hn', hsub]
    have h2 : (a.choose (k + 1) : ℤ) * ((k : ℤ) + 1) =
        (a.choose k : ℤ) * ((a : ℤ) - k) := by
      have hn := Nat.choose_succ_right_eq a k
      have hsub : ((a - k : ℕ) : ℤ) = (a : ℤ) - k := by omega
      have hn' : (a.choose (k + 1) : ℤ) * ((k : ℤ) + 1) =
          (a.choose k : ℤ) * ((a - k : ℕ) : ℤ) := by
        exact_mod_cast hn
      rw [hn', hsub]
    push_cast
    linear_combination ((a : ℤ) - k) * h1.symm + ((a : ℤ) + 1) * h2.symm
  · have hak : a < k + 1 := Nat.lt_of_not_ge hka
    rw [Nat.choose_eq_zero_of_lt hak]
    have hak' : a ≤ k := Nat.lt_succ_iff.mp hak
    rcases eq_or_lt_of_le hak' with rfl | hak1
    · push_cast
      ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hak1) with ha2 | hak2
      · have hk_eq : k = a + 1 := ha2.symm
        subst hk_eq
        push_cast
        ring
      · rw [Nat.choose_eq_zero_of_lt hak2]
        simp

/-- Gosper telescoping step identity for `gosperCertOne` over `i ≤ s`. -/
theorem gosperCertOne_succ_sub {s i : ℕ} (his : i ≤ s) :
    gosperCertOne s (i + 1) - gosperCertOne s i =
      (s : ℤ) * ((s : ℤ) + 1) * (-1 : ℤ) ^ i * (catalan i : ℤ) *
        ((i + 1).choose (s - i) : ℤ) := by
  rcases eq_or_lt_of_le his with rfl | hi_lt
  · rw [gosperCertOne_succ_self, gosperCertOne, ite_eq_left le_rfl, Nat.sub_self,
      Nat.choose_zero_right]
    simp only [Nat.cast_one, mul_one, zero_sub, pow_succ]
    ring
  · have hi1_le : i + 1 ≤ s := hi_lt
    have hb : 1 ≤ s - i := Nat.sub_pos_of_lt hi_lt
    have hsub_eq : s - (i + 1) = (s - i) - 1 := by omega
    have hi2_ne : (i : ℤ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hi2_ne
    rw [gosperCertOne, ite_eq_left hi1_le, gosperCertOne, ite_eq_left his, hsub_eq]
    have hcat := catalan_succ_mul_int i
    have hbinom := choose_gosper_step_int (i + 1) hb
    have hbinom' : (2 * ((i : ℤ) + 1) - s) * (2 * ((i : ℤ) + 1) + 1 - s) *
        ((i + 2).choose (s - i - 1) : ℤ) =
        ((i : ℤ) + 2) * ((s : ℤ) - i) * ((i + 1).choose (s - i) : ℤ) := by
      have hcast1 : ((s - i : ℕ) : ℤ) = (s : ℤ) - i := by omega
      have hcast2 : (((i + 1 : ℕ) : ℤ)) = (i : ℤ) + 1 := by push_cast; rfl
      rw [hcast1, hcast2] at hbinom
      convert hbinom using 2 <;> ring
    have hpow : (-1 : ℤ) ^ (i + 1 + 1) = (-1 : ℤ) ^ i := by
      rw [pow_succ, pow_succ]
      ring
    have hpow1 : (-1 : ℤ) ^ (i + 1) = -((-1 : ℤ) ^ i) := by
      rw [pow_succ]
      ring
    push_cast
    calc
      ((i : ℤ) + 2) *
          ((-1 : ℤ) ^ (i + 1 + 1) * (2 * ((i : ℤ) + 1) - s) * (2 * ((i : ℤ) + 1) + 1 - s) *
              (catalan (i + 1) : ℤ) * ((i + 1 + 1).choose (s - i - 1) : ℤ) -
            (-1 : ℤ) ^ (i + 1) * (2 * (i : ℤ) - s) * (2 * (i : ℤ) + 1 - s) *
              (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ))
          = (-1 : ℤ) ^ i *
              (((i : ℤ) + 2) * (catalan (i + 1) : ℤ)) *
              ((2 * ((i : ℤ) + 1) - s) * (2 * ((i : ℤ) + 1) + 1 - s) *
                ((i + 2).choose (s - i - 1) : ℤ)) +
            ((i : ℤ) + 2) * (-1 : ℤ) ^ i * (2 * (i : ℤ) - s) * (2 * (i : ℤ) + 1 - s) *
              (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ) := by
            rw [hpow, hpow1]
            ring
      _ = (-1 : ℤ) ^ i * (2 * (2 * (i : ℤ) + 1) * (catalan i : ℤ)) *
              (((i : ℤ) + 2) * ((s : ℤ) - i) * ((i + 1).choose (s - i) : ℤ)) +
            ((i : ℤ) + 2) * (-1 : ℤ) ^ i * (2 * (i : ℤ) - s) * (2 * (i : ℤ) + 1 - s) *
              (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ) := by
            rw [hcat, hbinom']
      _ = ((i : ℤ) + 2) * ((s : ℤ) * ((s : ℤ) + 1) * (-1 : ℤ) ^ i * (catalan i : ℤ) *
            ((i + 1).choose (s - i) : ℤ)) := by ring

/-- Proof 1 of Identity `(1)` via Gosper's telescoping certificate: for `1 ≤ s`,
`∑ i ∈ Finset.range (s + 1), (-1)^i * C_i * choose (i + 1) (s - i) = 0`. -/
theorem catalan_choose_alt_sum_eq_zero_of_gosper {s : ℕ} (hs : 1 ≤ s) :
    ∑ i ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ) = 0 := by
  have hmul :
      (s : ℤ) * ((s : ℤ) + 1) *
        (∑ i ∈ Finset.range (s + 1),
          (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ)) = 0 := by
    calc
      (s : ℤ) * ((s : ℤ) + 1) *
          (∑ i ∈ Finset.range (s + 1),
            (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ))
          = ∑ i ∈ Finset.range (s + 1),
              (s : ℤ) * ((s : ℤ) + 1) * (-1 : ℤ) ^ i * (catalan i : ℤ) *
                ((i + 1).choose (s - i) : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ i ∈ Finset.range (s + 1),
            (gosperCertOne s (i + 1) - gosperCertOne s i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            exact (gosperCertOne_succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
      _ = gosperCertOne s (s + 1) - gosperCertOne s 0 :=
            Finset.sum_range_sub (gosperCertOne s) (s + 1)
      _ = 0 := by rw [gosperCertOne_succ_self, gosperCertOne_zero hs, sub_zero]
  have hs_ne : (s : ℤ) * ((s : ℤ) + 1) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hmul).resolve_left hs_ne

/-- Complete evaluation of the alternating Catalan–binomial sum for all `s : ℕ`. -/
theorem catalan_choose_alt_sum_eq_ite_of_gosper (s : ℕ) :
    ∑ i ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ) =
        if s = 0 then 1 else 0 := by
  cases s with
  | zero => simp
  | succ s =>
    rw [ite_eq_right (Nat.succ_ne_zero s)]
    exact catalan_choose_alt_sum_eq_zero_of_gosper (Nat.succ_pos s)

/-- Central-binomial quotient form of Identity `(1)`, matching Ekhad's Maple summation call
`sum((-1)**i * binomial(2*i, i) / (i + 1) * binomial(i + 1, s - i), i = 0..s)`. -/
theorem centralBinom_div_choose_alt_sum_eq_zero_of_gosper {s : ℕ} (hs : 1 ≤ s) :
    ∑ i ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ i * ((2 * i).choose i / (i + 1) : ℤ) *
        ((i + 1).choose (s - i) : ℤ) = 0 := by
  rw [← catalan_choose_alt_sum_eq_zero_of_gosper hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdvd : (i + 1 : ℤ) ∣ ((2 * i).choose i : ℤ) := by
    exact_mod_cast (Nat.centralBinom_eq_two_mul_choose i ▸ Nat.succ_dvd_centralBinom i)
  have hcat : ((catalan i : ℕ) : ℤ) * ((i + 1 : ℕ) : ℤ) = ((2 * i).choose i : ℤ) := by
    exact_mod_cast (mul_comm (i + 1) (catalan i) ▸
      (Nat.centralBinom_eq_two_mul_choose i ▸ succ_mul_catalan_eq_centralBinom i))
  have hi1 : ((i : ℤ) + 1) ≠ 0 := by positivity
  rw [← Int.ediv_mul_cancel hdvd] at hcat
  have hcat' : (catalan i : ℤ) * ((i : ℤ) + 1) =
      (((2 * i).choose i : ℤ) / ((i : ℤ) + 1)) * ((i : ℤ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using hcat
  rw [mul_right_cancel₀ hi1 hcat']

/-! ### 2. Power-series generating-function proof of Identity `(3)` -/

private noncomputable def catalanSeriesOver (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.catalanSeries.map (Nat.castRingHom R)

private lemma catalanSeriesOver_sq_mul_X_add_one (R : Type*) [CommRing R] :
    (catalanSeriesOver R) ^ 2 * PowerSeries.X + 1 = catalanSeriesOver R := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom R))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  exact h

private lemma catalanSeriesOver_subst_eq_invOfUnit (R : Type*) [CommRing R] :
    (catalanSeriesOver R).subst (-PowerSeries.X * (1 + PowerSeries.X) : PowerSeries R) =
      PowerSeries.invOfUnit (1 + PowerSeries.X) 1 := by
  set T : PowerSeries R := -PowerSeries.X * (1 + PowerSeries.X)
  have hT_const : PowerSeries.constantCoeff T = 0 := by simp [T]
  have hT : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' hT_const
  set Y : PowerSeries R := (catalanSeriesOver R).subst T
  have hY : Y ^ 2 * T + 1 = Y := by
    have h0 := congrArg (PowerSeries.substAlgHom hT) (catalanSeriesOver_sq_mul_X_add_one R)
    rw [map_add, map_mul, map_pow, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h0
    exact h0
  set u : PowerSeries R := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  have hu_const :
      PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries R) = ((1 : Rˣ) : R) := by
    simp
  have hu_mul : u * (1 + PowerSeries.X) = 1 := PowerSeries.invOfUnit_mul _ 1 hu_const
  have hu : u ^ 2 * T + 1 = u := by
    calc
      u ^ 2 * T + 1 = -(u * PowerSeries.X) * (u * (1 + PowerSeries.X)) + 1 := by
        simp only [T]
        ring
      _ = -(u * PowerSeries.X) + u * (1 + PowerSeries.X) := by
        rw [hu_mul, mul_one]
      _ = u := by ring
  have hdiff : (Y - u) * (1 - (Y + u) * T) = 0 := by
    calc
      (Y - u) * (1 - (Y + u) * T) = (Y - (Y ^ 2 * T + 1)) - (u - (u ^ 2 * T + 1)) := by ring
      _ = 0 := by rw [hY, hu, sub_self, sub_self, sub_zero]
  have hunit : IsUnit (1 - (Y + u) * T) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hT_const])
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hdiff)

private lemma catalanSeriesOver_subst_mul_binomialSeries (R : Type*) [CommRing R] [BinomialRing R]
    (r : R) :
    (catalanSeriesOver R).subst (-PowerSeries.X * (1 + PowerSeries.X) : PowerSeries R) *
        PowerSeries.binomialSeries R r =
      PowerSeries.binomialSeries R (r - 1) := by
  have h1 : PowerSeries.binomialSeries R (1 : R) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (A := R) (R := R) 1
  have hmul : (1 + PowerSeries.X) * PowerSeries.binomialSeries R (r - 1) =
      PowerSeries.binomialSeries R r := by
    rw [← h1, ← PowerSeries.binomialSeries_add]
    congr 1
    abel
  have hu_const :
      PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries R) = ((1 : Rˣ) : R) := by
    simp
  calc
    (catalanSeriesOver R).subst (-PowerSeries.X * (1 + PowerSeries.X)) *
        PowerSeries.binomialSeries R r
        = PowerSeries.invOfUnit (1 + PowerSeries.X) 1 *
            ((1 + PowerSeries.X) * PowerSeries.binomialSeries R (r - 1)) := by
          rw [catalanSeriesOver_subst_eq_invOfUnit, hmul]
    _ = (PowerSeries.invOfUnit (1 + PowerSeries.X) 1 * (1 + PowerSeries.X)) *
          PowerSeries.binomialSeries R (r - 1) := by ring
    _ = PowerSeries.binomialSeries R (r - 1) := by
          rw [PowerSeries.invOfUnit_mul _ 1 hu_const, one_mul]

/-- Generating-function proof of Identity `(3)` over any commutative binomial ring `R`:
`∑ k ∈ Finset.range (m + 1), (-1)^k * Ring.choose (l - m + k) (m - k) * C_k` equals
`Ring.choose (l - m - 1) m`. -/
theorem catalan_choose_identity3_general {R : Type*} [CommRing R] [BinomialRing R]
    (l : R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : R) ^ k * Ring.choose (l - m + k) (m - k) * (catalan k : R) =
        Ring.choose (l - m - 1) m := by
  let T : PowerSeries R := -PowerSeries.X * (1 + PowerSeries.X)
  have hT_const : PowerSeries.constantCoeff T = 0 := by simp [T]
  have hT : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' hT_const
  let Y : PowerSeries R := (catalanSeriesOver R).subst T
  let S : PowerSeries R := ∑ k ∈ Finset.range (m + 1), PowerSeries.C (catalan k : R) * T ^ k
  let B : PowerSeries R := PowerSeries.binomialSeries R (l - m)
  have hT_pow_coeff : ∀ k a : ℕ, a < k → PowerSeries.coeff a (T ^ k) = 0 := by
    intro k a hak
    have hTk : T ^ k = PowerSeries.X ^ k * (-(1 + PowerSeries.X)) ^ k := by
      rw [show T = PowerSeries.X * (-(1 + PowerSeries.X)) from by simp only [T]; ring, mul_pow]
    rw [hTk, PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hak)]
  have hYS_coeff : ∀ a : ℕ, a ≤ m → PowerSeries.coeff a Y = PowerSeries.coeff a S := by
    intro a ham
    rw [PowerSeries.coeff_subst' hT]
    have hsupp : Function.support (fun d : ℕ ↦
        PowerSeries.coeff d (catalanSeriesOver R) • PowerSeries.coeff a (T ^ d)) ⊆
        Finset.range (m + 1) := by
      intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      by_contra hmd
      have had : a < d := lt_of_le_of_lt ham (Nat.lt_of_not_ge hmd)
      apply hd
      rw [hT_pow_coeff d a had, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    simp only [S, map_sum, PowerSeries.coeff_C_mul, catalanSeriesOver, PowerSeries.coeff_map,
      PowerSeries.catalanSeries_coeff, eq_natCast, smul_eq_mul]
  have hYS_mul : PowerSeries.coeff m (Y * B) = PowerSeries.coeff m (S * B) := by
    rw [← sub_eq_zero, ← map_sub, ← sub_mul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab1 : ab.1 ≤ m := by
      have := Finset.mem_antidiagonal.mp hab
      omega
    rw [map_sub, hYS_coeff ab.1 hab1, sub_self, zero_mul]
  have hS_mul : PowerSeries.coeff m (S * B) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ k * Ring.choose (l - m + k) (m - k) * (catalan k : R) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    have hTkB : T ^ k * B =
        PowerSeries.C ((-1 : R) ^ k) *
          (PowerSeries.X ^ k * PowerSeries.binomialSeries R (l - m + k)) := by
      have h1 : (1 + PowerSeries.X : PowerSeries R) ^ k = PowerSeries.binomialSeries R (k : R) := by
        simp
      have h2 : T ^ k = PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ k *
          (1 + PowerSeries.X) ^ k := by
        have hneg : (-PowerSeries.X : PowerSeries R) ^ k =
            PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ k := by
          rw [← neg_one_mul PowerSeries.X, mul_pow, map_pow, map_neg, map_one]
        rw [show T = -PowerSeries.X * (1 + PowerSeries.X) from rfl, mul_pow, hneg]
      rw [h2, h1, mul_assoc, mul_assoc]
      congr 2
      rw [PowerSeries.binomialSeries_add, mul_comm]
    rw [hTkB, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hkm,
      PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
    ring
  have hrhs : PowerSeries.coeff m (Y * B) = Ring.choose (l - m - 1) m := by
    rw [show Y * B = PowerSeries.binomialSeries R (l - m - 1) from
      catalanSeriesOver_subst_mul_binomialSeries R (l - m)]
    simp [PowerSeries.binomialSeries_coeff]
  rw [← hS_mul, ← hYS_mul, hrhs]

/-- Integer specialization of Identity `(3)` for all `l : ℤ` and `m : ℕ`. -/
theorem catalan_choose_identity3_int (l : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * Ring.choose (l - m + k) (m - k) * (catalan k : ℤ) =
        Ring.choose (l - m - 1) m :=
  catalan_choose_identity3_general l m

/-- Natural-number specialization of Identity `(3)` for `m + 1 ≤ l`. -/
theorem catalan_choose_identity3_nat {l m : ℕ} (hlm : m + 1 ≤ l) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * ((l - m + k).choose (m - k) : ℤ) * (catalan k : ℤ) =
        ((l - m - 1).choose m : ℤ) := by
  have h := catalan_choose_identity3_int (l : ℤ) m
  have hrhs : Ring.choose ((l : ℤ) - m - 1) m = ((l - m - 1).choose m : ℤ) := by
    have heq : (l : ℤ) - m - 1 = ((l - m - 1 : ℕ) : ℤ) := by omega
    rw [heq, Ring.choose_natCast]
  rw [hrhs] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (l : ℤ) - m + k = ((l - m + k : ℕ) : ℤ) := by omega
  rw [heq, Ring.choose_natCast]

/-- Polynomial specialization of Identity `(3)` in `Polynomial ℚ` with indeterminate
`Polynomial.X`. -/
theorem catalan_choose_identity3_poly (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : Polynomial ℚ) ^ k *
          Ring.choose (Polynomial.X - (m : Polynomial ℚ) + (k : Polynomial ℚ)) (m - k) *
          (catalan k : Polynomial ℚ) =
        Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m :=
  catalan_choose_identity3_general Polynomial.X m

end Papers.arxiv_2011_07625
