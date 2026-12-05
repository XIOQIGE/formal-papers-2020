module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Kargın, Ayhan Dil, Mümün Can,
   "Formulas for sums of powers of integers and their reciprocals", arXiv:2006.01132 (v1),
   https://arxiv.org/abs/2006.01132. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_01132.GeneralizedHarmonic
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formulas for Sums of Powers of Integers via Stirling and Poly-Bernoulli Numbers

This module formalizes the power-sum formulas and supporting identities from Levent Kargın,
Ayhan Dil, and Mümün Can, *Formulas for sums of powers of integers and their reciprocals*
(`arXiv:2006.01132v1`), including the Arakawa--Kaneko negative-order poly-Bernoulli identity,
the Nyul--Rácz Stirling-matrix identity via Lah numbers, the non-alternating Stirling power-sum
formula, Wood's negative-order polylogarithm identity in both formal power series and real-analytic
forms, the alternating Stirling power-sum formula, and the classical Faulhaber and Gould power-sum
formulas.

## Main declarations

- `Papers.arxiv_2006_01132.arakawa_kaneko_polyBernoulli_neg`: Arakawa--Kaneko symmetric Stirling
  representation for negative-order poly-Bernoulli numbers $B_k^{(-p)}$.
- `Papers.arxiv_2006_01132.nyul_racz_factorial_mul_sum_stirling`,
  `Papers.arxiv_2006_01132.nyul_racz_sum_stirling`: Nyul--Rácz identity
  $\sum_{k=j}^n \genfrac{[}{]}{0pt}{}{n + 1}{k + 1} \genfrac{\{}{\}}{0pt}{}{k + 1}{j + 1} =
  \frac{n!}{j!} \binom{n + 1}{j + 1}$.
- `Papers.arxiv_2006_01132.sum_Icc_succ_pow_eq_double_sum`,
  `Papers.arxiv_2006_01132.sum_Icc_pow_eq_sum_stirlingSecond`,
  `Papers.arxiv_2006_01132.sum_Icc_pow_eq_sum_stirlingSecond_semiring`: non-alternating power-sum
  formula $\sum_{k=1}^n k^p = \sum_{j=0}^p j!\, \genfrac{\{}{\}}{0pt}{}{p + 1}{j + 1}
  \binom{n}{j + 1}$ over $\mathbb{N}$ and arbitrary semirings.
- `Papers.arxiv_2006_01132.one_sub_X_mul_sum_pow_series`,
  `Papers.arxiv_2006_01132.polylogSeries_neg_nat_eq`,
  `Papers.arxiv_2006_01132.polylogReal_neg_nat_eq`: generating series of power sums and Wood's
  representation of $\mathrm{Li}_{-p}$ in $\mathbb{Q}\llbracket X \rrbracket$ and on $(-1, 1)$.
- `Papers.arxiv_2006_01132.sum_Icc_pow_eq_sum_alternating_stirlingSecond`,
  `Papers.arxiv_2006_01132.sum_Icc_zpow_eq_sum_alternating_stirlingSecond`,
  `Papers.arxiv_2006_01132.sum_Icc_pow_eq_sum_alternating_stirlingSecond_ring`: alternating
  power-sum formula $\sum_{k=1}^n k^p = \sum_{j=0}^p (-1)^{p + j} j!\,
  \genfrac{\{}{\}}{0pt}{}{p + 1}{j + 1} \binom{n + j + 1}{j + 1}$ over $\mathbb{Z}$ and arbitrary
  rings.
- `Papers.arxiv_2006_01132.faulhaber_sum_pow`,
  `Papers.arxiv_2006_01132.gould_sum_pow_first`: classical Faulhaber and Gould power-sum formulas.
- `Papers.arxiv_2006_01132.corollary_cor_witness`,
  `Papers.arxiv_2006_01132.theorem_teo2_witness`: concrete non-vacuity witnesses at $n = 4,
  p = 3$.

## Source correspondence

- `main.tex` (`arXiv:2006.01132v1`):
  - Section 1 (Faulhaber and Gould background formulas): `faulhaber_sum_pow`,
    `gould_sum_pow_first`.
  - Section 1, Corollary 2: `sum_Icc_pow_eq_sum_stirlingSecond`,
    `sum_Icc_pow_eq_sum_stirlingSecond_semiring`.
  - Section 1, Theorem 3: `sum_Icc_pow_eq_sum_alternating_stirlingSecond`,
    `sum_Icc_zpow_eq_sum_alternating_stirlingSecond`,
    `sum_Icc_pow_eq_sum_alternating_stirlingSecond_ring`.
  - Section 2.2 (Proof of Corollary 2): `arakawa_kaneko_polyBernoulli_neg`,
    `nyul_racz_factorial_mul_sum_stirling`, `nyul_racz_sum_stirling`,
    `sum_Icc_succ_pow_eq_double_sum`.
  - Section 2.3 (Proof of Theorem 3): `one_sub_X_mul_sum_pow_series`,
    `polylogSeries_neg_nat_eq`, `polylogReal_neg_nat_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2006_01132

/-! ### Section 2.2: Arakawa--Kaneko, Nyul--Rácz, and Non-Alternating Power Sums -/

/-- Arakawa--Kaneko symmetric Stirling representation for negative-order poly-Bernoulli numbers:
$B_k^{(-p)} = \sum_{j=0}^{\min(k, p)} (j!)^2\, \genfrac{\{}{\}}{0pt}{}{p + 1}{j + 1}
\genfrac{\{}{\}}{0pt}{}{k + 1}{j + 1}$. -/
theorem arakawa_kaneko_polyBernoulli_neg (k p : ℕ) :
    Bernoulli.intPolyBernoulli (-(p : ℤ)) k =
      ∑ j ∈ Finset.range (min k p + 1),
        ((j.factorial : ℚ) ^ 2) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
          (Nat.stirlingSecond (k + 1) (j + 1) : ℚ) := by
  rw [Bernoulli.intPolyBernoulli_neg_natCast]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Natural-number form of the Nyul--Rácz Stirling matrix identity:
$j! \sum_{k=j}^n \genfrac{[}{]}{0pt}{}{n + 1}{k + 1} \genfrac{\{}{\}}{0pt}{}{k + 1}{j + 1} =
n! \binom{n + 1}{j + 1}$. -/
theorem nyul_racz_factorial_mul_sum_stirling (n j : ℕ) :
    j.factorial *
        ∑ k ∈ Finset.Icc j n,
          Nat.stirlingFirst (n + 1) (k + 1) * Nat.stirlingSecond (k + 1) (j + 1) =
      n.factorial * (n + 1).choose (j + 1) := by
  have hsub : Finset.Icc j n ⊆ Finset.range (n + 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  have hsum :
      (∑ k ∈ Finset.Icc j n,
          Nat.stirlingFirst (n + 1) (k + 1) * Nat.stirlingSecond (k + 1) (j + 1)) =
        Nat.lahNumber (n + 1) (j + 1) := by
    rw [Nat.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond (n + 1) (j + 1),
      Finset.sum_range_succ' _ (n + 1), Nat.stirlingFirst_succ_zero, zero_mul, add_zero]
    refine Finset.sum_subset hsub fun k hk hkj ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hkj
    have hlt : k + 1 < j + 1 := by omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]
  rw [hsum]
  apply Nat.mul_left_cancel (Nat.succ_pos j)
  calc
    (j + 1) * (j.factorial * Nat.lahNumber (n + 1) (j + 1))
        = (j + 1).factorial * Nat.lahNumber (n + 1) (j + 1) := by
      rw [Nat.factorial_succ]
      ring
    _ = (n + 1).factorial * n.choose j :=
      Nat.factorial_succ_mul_lahNumber_succ n j
    _ = n.factorial * ((n + 1) * n.choose j) := by
      rw [Nat.factorial_succ]
      ring
    _ = n.factorial * ((n + 1).choose (j + 1) * (j + 1)) := by
      rw [Nat.add_one_mul_choose_eq]
    _ = (j + 1) * (n.factorial * (n + 1).choose (j + 1)) := by
      ring

/-- Rational form of the Nyul--Rácz Stirling matrix identity:
$\sum_{k=j}^n \genfrac{[}{]}{0pt}{}{n + 1}{k + 1} \genfrac{\{}{\}}{0pt}{}{k + 1}{j + 1} =
\frac{n!}{j!} \binom{n + 1}{j + 1}$. -/
theorem nyul_racz_sum_stirling (n j : ℕ) :
    (∑ k ∈ Finset.Icc j n,
        (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℚ)) =
      ((n.factorial : ℚ) / (j.factorial : ℚ)) * ((n + 1).choose (j + 1) : ℚ) := by
  have hnat := congrArg (Nat.cast (R := ℚ)) (nyul_racz_factorial_mul_sum_stirling n j)
  push_cast at hnat
  have hfj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hfj]
  linarith

/-- Double-sum representation of $\sum_{k=1}^{n+1} k^p$ obtained by substituting the
Arakawa--Kaneko identity into the Stirling--poly-Bernoulli expansion of $H_{n+1}^{(-p)}$. -/
theorem sum_Icc_succ_pow_eq_double_sum (n p : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), (k : ℚ) ^ p) =
      (1 / (n.factorial : ℚ)) *
        ∑ j ∈ Finset.range (n + 1),
          ((j.factorial : ℚ) ^ 2) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
            ∑ k ∈ Finset.Icc j n,
              (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) *
                (Nat.stirlingSecond (k + 1) (j + 1) : ℚ) := by
  rw [← genHarmonicRat_neg_nat (n + 1) p, genHarmonicRat_succ_eq (-(p : ℤ)) n]
  congr 1
  have hexpand :
      (∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) * Bernoulli.intPolyBernoulli (-(p : ℤ)) k) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          ((j.factorial : ℚ) ^ 2) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
            ((Nat.stirlingFirst (n + 1) (k + 1) : ℚ) *
              (Nat.stirlingSecond (k + 1) (j + 1) : ℚ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    trans ∑ j ∈ Finset.range (min k p + 1),
        ((j.factorial : ℚ) ^ 2) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
          ((Nat.stirlingFirst (n + 1) (k + 1) : ℚ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℚ))
    · rw [arakawa_kaneko_polyBernoulli_neg k p, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left k p)))
        fun j hj hjm ↦ ?_
      rw [Finset.mem_range] at hj hjm
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : p + 1 < j + 1), Nat.cast_zero,
        mul_zero, zero_mul]
  rw [hexpand]
  let f : ℕ → ℕ → ℚ := fun k j ↦
    ((j.factorial : ℚ) ^ 2) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
      ((Nat.stirlingFirst (n + 1) (k + 1) : ℚ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℚ))
  have hswap :
      (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), f k j) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc j n, f k j := by
    trans ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), if j ≤ k then f k j else 0
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_left (by omega)]
      · intro j hj hjk
        rw [Finset.mem_range] at hj hjk
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_subset (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega) : Finset.Icc j n ⊆ Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [ite_eq_left hk.1]
    · intro k hk hkj
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hkj
      rw [ite_eq_right (by omega)]
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Non-alternating Stirling power-sum formula over $\mathbb{N}$:
$\sum_{k=1}^n k^p = \sum_{j=0}^p j!\, \genfrac{\{}{\}}{0pt}{}{p + 1}{j + 1} \binom{n}{j + 1}$
for all $n, p \in \mathbb{N}$. -/
theorem sum_Icc_pow_eq_sum_stirlingSecond (n p : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k ^ p =
      ∑ j ∈ Finset.range (p + 1),
        j.factorial * Nat.stirlingSecond (p + 1) (j + 1) * n.choose (j + 1) := by
  cases n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos j), mul_zero]
  | succ n =>
    suffices hrat :
        (∑ k ∈ Finset.Icc 1 (n + 1), (k : ℚ) ^ p) =
          ∑ j ∈ Finset.range (p + 1),
            (j.factorial : ℚ) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
              ((n + 1).choose (j + 1) : ℚ) by
      exact_mod_cast hrat
    rw [sum_Icc_succ_pow_eq_double_sum n p, Finset.mul_sum]
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hterm :
        (∑ j ∈ Finset.range (n + 1),
            (1 / (n.factorial : ℚ)) *
              (((j.factorial : ℚ) ^ 2) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
                ∑ k ∈ Finset.Icc j n,
                  (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) *
                    (Nat.stirlingSecond (k + 1) (j + 1) : ℚ))) =
          ∑ j ∈ Finset.range (n + 1),
            (j.factorial : ℚ) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
              ((n + 1).choose (j + 1) : ℚ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [nyul_racz_sum_stirling n j]
      have hfj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hfn, hfj]
    rw [hterm]
    have hleft :
        (∑ j ∈ Finset.range (n + 1),
            (j.factorial : ℚ) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
              ((n + 1).choose (j + 1) : ℚ)) =
          ∑ j ∈ Finset.range (min n p + 1),
            (j.factorial : ℚ) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
              ((n + 1).choose (j + 1) : ℚ) := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n p)))
        fun j hj hjm ↦ ?_).symm
      rw [Finset.mem_range] at hj hjm
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : p + 1 < j + 1)]
      simp
    have hright :
        (∑ j ∈ Finset.range (p + 1),
            (j.factorial : ℚ) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
              ((n + 1).choose (j + 1) : ℚ)) =
          ∑ j ∈ Finset.range (min n p + 1),
            (j.factorial : ℚ) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
              ((n + 1).choose (j + 1) : ℚ) := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right n p)))
        fun j hj hjm ↦ ?_).symm
      rw [Finset.mem_range] at hj hjm
      rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1)]
      simp
    exact hleft.trans hright.symm

/-- Non-alternating Stirling power-sum formula over an arbitrary semiring $R$:
$\sum_{k=1}^n k^p = \sum_{j=0}^p j!\, \genfrac{\{}{\}}{0pt}{}{p + 1}{j + 1} \binom{n}{j + 1}$
for all $n, p \in \mathbb{N}$. -/
theorem sum_Icc_pow_eq_sum_stirlingSecond_semiring {R : Type*} [Semiring R] (n p : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : R) ^ p) =
      ∑ j ∈ Finset.range (p + 1),
        (j.factorial : R) * (Nat.stirlingSecond (p + 1) (j + 1) : R) * (n.choose (j + 1) : R) := by
  have h := congrArg (Nat.cast (R := R)) (sum_Icc_pow_eq_sum_stirlingSecond n p)
  push_cast at h
  exact h

/-! ### Section 2.3: Wood's Polylogarithm Formula and Alternating Power Sums -/

/-- Formal generating series identity for integer power sums:
$(1 - X) \sum_{n=0}^\infty \left(\sum_{k=1}^n k^p\right) X^n = \mathrm{Li}_{-p}(X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_X_mul_sum_pow_series (p : ℕ) :
    (1 - PowerSeries.X) * (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ p) =
      PowerSeries.polylogSeries (-(p : ℤ)) := by
  have hmk : (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ p) =
      genHarmonicSeries (-(p : ℤ)) := by
    rw [genHarmonicSeries_def]
    congr 1
    ext n
    exact (genHarmonicRat_neg_nat n p).symm
  rw [hmk, one_sub_X_mul_genHarmonicSeries]

private lemma invOneSubPow_one_mul_one_sub_X :
    (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) * (1 - PowerSeries.X) = 1 := by
  rw [← pow_one (1 - PowerSeries.X), ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ 1]
  exact (PowerSeries.invOneSubPow ℚ 1).val_inv

private lemma one_sub_X_mul_invOneSubPow_one :
    (1 - PowerSeries.X) * (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) = 1 := by
  rw [← pow_one (1 - PowerSeries.X), ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ 1]
  exact (PowerSeries.invOneSubPow ℚ 1).inv_val

private lemma X_mul_derivative_neg_invOneSubPow_pow (k : ℕ) :
    PowerSeries.X *
        PowerSeries.derivative
          ((-(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) ^ (k + 1)) =
      -((k + 1 : ℚ) •
        ((-(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) ^ (k + 2) +
          (-(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) ^ (k + 1))) := by
  let Y : PowerSeries ℚ := -(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)
  change PowerSeries.X * PowerSeries.derivative (Y ^ (k + 1)) =
    -((k + 1 : ℚ) • (Y ^ (k + 2) + Y ^ (k + 1)))
  have h1XY : (1 - PowerSeries.X) * Y = -1 := by
    dsimp only [Y]
    rw [mul_neg, one_sub_X_mul_invOneSubPow_one]
  have hXY : PowerSeries.X * Y = Y + 1 := by
    have hsub : Y - PowerSeries.X * Y = -1 := by
      calc
        Y - PowerSeries.X * Y = (1 - PowerSeries.X) * Y := by ring
        _ = -1 := h1XY
    calc
      PowerSeries.X * Y = Y - (Y - PowerSeries.X * Y) := by ring
      _ = Y + 1 := by rw [hsub]; ring
  have hdY : PowerSeries.derivative Y = -Y ^ 2 := by
    have hd := congrArg PowerSeries.derivative h1XY
    have hd0 : PowerSeries.derivative (-1 : PowerSeries ℚ) = 0 := by
      rw [map_neg, PowerSeries.derivative_one, neg_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, PowerSeries.derivative_one,
      PowerSeries.derivative_X, zero_sub, mul_neg_one, hd0] at hd
    have h1Xd : (1 - PowerSeries.X) * PowerSeries.derivative Y = Y := by
      calc
        (1 - PowerSeries.X) * PowerSeries.derivative Y
            = ((1 - PowerSeries.X) * PowerSeries.derivative Y + -Y) + Y := by ring
        _ = 0 + Y := by rw [hd]
        _ = Y := by ring
    calc
      PowerSeries.derivative Y
          = (-Y) * ((1 - PowerSeries.X) * PowerSeries.derivative Y) := by
        rw [← mul_assoc]
        have hY1X : (-Y) * (1 - PowerSeries.X) = 1 := by
          dsimp only [Y]
          rw [neg_neg, invOneSubPow_one_mul_one_sub_X]
        rw [hY1X, one_mul]
      _ = (-Y) * Y := by rw [h1Xd]
      _ = -Y ^ 2 := by ring
  rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, hdY]
  calc
    PowerSeries.X * (((k + 1 : ℕ) : PowerSeries ℚ) * Y ^ k * (-Y ^ 2))
        = -(((k + 1 : ℕ) : PowerSeries ℚ) * ((PowerSeries.X * Y) * Y ^ (k + 1))) := by ring
    _ = -(((k + 1 : ℕ) : PowerSeries ℚ) * ((Y + 1) * Y ^ (k + 1))) := by rw [hXY]
    _ = -((k + 1 : ℚ) • (Y ^ (k + 2) + Y ^ (k + 1))) := by
      rw [PowerSeries.smul_eq_C_mul, map_add, map_natCast, map_one]
      push_cast
      ring

private lemma X_mul_derivative_polylogSeries_neg (p : ℕ) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.polylogSeries (-(p : ℤ))) =
      PowerSeries.polylogSeries (-((p + 1 : ℕ) : ℤ)) := by
  ext m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_polylogSeries_zero]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_polylogSeries_succ, PowerSeries.coeff_polylogSeries_succ,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_inv, inv_inv, pow_succ]

/-- Wood's representation of negative-order polylogarithms in $\mathbb{Q}\llbracket X \rrbracket$:
$\mathrm{Li}_{-p}(X) = (-1)^{p+1} \sum_{k=0}^p k!\, \genfrac{\{}{\}}{0pt}{}{p + 1}{k + 1}
\left(-\frac{1}{1 - X}\right)^{k + 1}$ for all $p \ge 1$. -/
theorem polylogSeries_neg_nat_eq {p : ℕ} (hp : 1 ≤ p) :
    PowerSeries.polylogSeries (-(p : ℤ)) =
      (-1 : ℚ) ^ (p + 1) •
        ∑ k ∈ Finset.range (p + 1),
          ((k.factorial : ℚ) * (Nat.stirlingSecond (p + 1) (k + 1) : ℚ)) •
            (-(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) ^ (k + 1) := by
  let Y : PowerSeries ℚ := -(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)
  let W : ℕ → PowerSeries ℚ := fun q ↦
    (-1 : ℚ) ^ (q + 1) •
      ∑ k ∈ Finset.range (q + 1),
        ((k.factorial : ℚ) * (Nat.stirlingSecond (q + 1) (k + 1) : ℚ)) • Y ^ (k + 1)
  suffices h : ∀ q : ℕ, 1 ≤ q → PowerSeries.polylogSeries (-(q : ℤ)) = W q from h p hp
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    have hW1 : W 1 = Y + Y ^ 2 := by
      dsimp only [W]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hs21 : Nat.stirlingSecond 2 1 = 1 := Nat.stirlingSecond_one_right 1
      have hs22 : Nat.stirlingSecond 2 2 = 1 := Nat.stirlingSecond_self 2
      simp [hs21, hs22]
    have h1XY : (1 - PowerSeries.X) * Y = -1 := by
      dsimp only [Y]
      rw [mul_neg, one_sub_X_mul_invOneSubPow_one]
    have h2W : (1 - PowerSeries.X) ^ 2 * W 1 = PowerSeries.X := by
      rw [hW1]
      calc
        (1 - PowerSeries.X) ^ 2 * (Y + Y ^ 2)
            = (1 - PowerSeries.X) * ((1 - PowerSeries.X) * Y) + ((1 - PowerSeries.X) * Y) ^ 2 := by
          ring
        _ = (1 - PowerSeries.X) * (-1) + (-1) ^ 2 := by rw [h1XY]
        _ = PowerSeries.X := by ring
    have h2Li : (1 - PowerSeries.X) ^ 2 * PowerSeries.polylogSeries (-1) = PowerSeries.X := by
      have hsq : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 =
          1 - PowerSeries.X - PowerSeries.X + PowerSeries.X ^ 2 := by
        ring
      rw [hsq]
      ext m
      rcases m with _ | _ | _ | m
      · simp [add_mul, sub_mul]
      · simp [add_mul, sub_mul, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_polylogSeries_zero,
          PowerSeries.coeff_polylogSeries_succ]
      · simp [add_mul, sub_mul, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_polylogSeries_zero, PowerSeries.coeff_polylogSeries_succ,
          PowerSeries.coeff_X]
      · have hsub2 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
        rw [add_mul, sub_mul, sub_mul, one_mul, map_add, map_sub, map_sub,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
          hsub2, PowerSeries.coeff_polylogSeries_succ, PowerSeries.coeff_polylogSeries_succ,
          PowerSeries.coeff_polylogSeries_succ, zpow_neg_one, zpow_neg_one, zpow_neg_one,
          inv_inv, inv_inv, inv_inv]
        have hX : PowerSeries.coeff (m + 1 + 1 + 1) (PowerSeries.X : PowerSeries ℚ) = 0 := by
          rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
        rw [hX]
        push_cast
        ring
    have hunit : (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ) * (1 - PowerSeries.X) ^ 2 = 1 := by
      rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ 2]
      exact (PowerSeries.invOneSubPow ℚ 2).val_inv
    calc
      PowerSeries.polylogSeries (-((1 : ℕ) : ℤ))
          = (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ) *
              ((1 - PowerSeries.X) ^ 2 * PowerSeries.polylogSeries (-1)) := by
        rw [← mul_assoc, hunit, one_mul]
        rfl
      _ = (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ) * ((1 - PowerSeries.X) ^ 2 * W 1) := by
        rw [h2Li, h2W]
      _ = W 1 := by
        rw [← mul_assoc, hunit, one_mul]
  | succ q _ ih =>
    rw [← X_mul_derivative_polylogSeries_neg q, ih]
    dsimp only [W]
    rw [Derivation.map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
    have hterm :
        (∑ k ∈ Finset.range (q + 1),
            PowerSeries.X * PowerSeries.derivative
              (((k.factorial : ℚ) * (Nat.stirlingSecond (q + 1) (k + 1) : ℚ)) • Y ^ (k + 1))) =
          -∑ k ∈ Finset.range (q + 1),
            (((k + 1).factorial : ℚ) * (Nat.stirlingSecond (q + 1) (k + 1) : ℚ)) •
              (Y ^ (k + 2) + Y ^ (k + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hXYk :
          PowerSeries.X * PowerSeries.derivative (Y ^ (k + 1)) =
            -((k + 1 : ℚ) • (Y ^ (k + 2) + Y ^ (k + 1))) :=
        X_mul_derivative_neg_invOneSubPow_pow k
      rw [Derivation.map_smul, mul_smul_comm, hXYk, smul_neg, smul_smul, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add_one]
      congr 2
      ring
    have hneg :
        (-1 : ℚ) ^ (q + 1) •
            (-∑ k ∈ Finset.range (q + 1),
              (((k + 1).factorial : ℚ) * (Nat.stirlingSecond (q + 1) (k + 1) : ℚ)) •
                (Y ^ (k + 2) + Y ^ (k + 1))) =
          (-1 : ℚ) ^ (q + 2) •
            ∑ k ∈ Finset.range (q + 1),
              (((k + 1).factorial : ℚ) * (Nat.stirlingSecond (q + 1) (k + 1) : ℚ)) •
                (Y ^ (k + 2) + Y ^ (k + 1)) := by
      rw [smul_neg, ← neg_one_smul ℚ, smul_smul, ← pow_succ']
    rw [hterm, hneg]
    congr 1
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hshift :
        (∑ k ∈ Finset.range (q + 1),
            (((k + 1).factorial : ℚ) * (Nat.stirlingSecond (q + 1) (k + 1) : ℚ)) • Y ^ (k + 2)) =
          ∑ k ∈ Finset.range (q + 2),
            ((k.factorial : ℚ) * (Nat.stirlingSecond (q + 1) k : ℚ)) • Y ^ (k + 1) := by
      rw [Finset.sum_range_succ' _ (q + 1), Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero,
        zero_smul, add_zero]
    have hext :
        (∑ k ∈ Finset.range (q + 1),
            (((k + 1).factorial : ℚ) * (Nat.stirlingSecond (q + 1) (k + 1) : ℚ)) • Y ^ (k + 1)) =
          ∑ k ∈ Finset.range (q + 2),
            (((k + 1 : ℚ) * (k.factorial : ℚ)) *
              (Nat.stirlingSecond (q + 1) (k + 1) : ℚ)) • Y ^ (k + 1) := by
      rw [Finset.sum_range_succ _ (q + 1),
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (q + 1)), Nat.cast_zero, mul_zero,
        zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rw [hshift, hext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, Nat.stirlingSecond_succ_succ (q + 1) k, Nat.cast_add, Nat.cast_mul,
      Nat.cast_add_one]
    congr 1
    ring

private lemma coeff_neg_invOneSubPow_one_pow (k n : ℕ) :
    PowerSeries.coeff n ((-(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) ^ (k + 1)) =
      (-1 : ℚ) ^ (k + 1) * ((n + k).choose k : ℚ) := by
  have hpow :
      (-(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) ^ (k + 1) =
        (-1 : ℚ) ^ (k + 1) • (PowerSeries.invOneSubPow ℚ (k + 1) : PowerSeries ℚ) := by
    have hunit :
        ((PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) ^ (k + 1)) =
          (PowerSeries.invOneSubPow ℚ (k + 1) : PowerSeries ℚ) := by
      rw [← Units.val_pow_eq_pow_val, PowerSeries.invOneSubPow_eq_inv_one_sub_pow, ← pow_mul,
        one_mul, ← PowerSeries.invOneSubPow_eq_inv_one_sub_pow]
    have hneg :
        (-(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) =
          (-1 : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) := by
      ring
    rw [hneg, mul_pow, hunit, PowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one]
  rw [hpow, map_smul, smul_eq_mul, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, Nat.add_comm k n]

/-- Real-analytic form of Wood's negative-order polylogarithm identity:
$\mathrm{Li}_{-p}(t) = (-1)^{p+1} \sum_{k=0}^p k!\, \genfrac{\{}{\}}{0pt}{}{p + 1}{k + 1}
\left(\frac{-1}{1 - t}\right)^{k + 1}$ for all $p \ge 1$ and $|t| < 1$. -/
theorem polylogReal_neg_nat_eq {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : |t| < 1) :
    polylogReal (-(p : ℤ)) t =
      (-1 : ℝ) ^ (p + 1) *
        ∑ k ∈ Finset.range (p + 1),
          (k.factorial : ℝ) * (Nat.stirlingSecond (p + 1) (k + 1) : ℝ) *
            (-1 / (1 - t)) ^ (k + 1) := by
  have hnorm : ‖t‖ < 1 := by simpa using ht
  have hterm : ∀ k ∈ Finset.range (p + 1),
      HasSum
        (fun n : ℕ ↦
          (-1 : ℝ) ^ (p + 1) *
            ((k.factorial : ℝ) * (Nat.stirlingSecond (p + 1) (k + 1) : ℝ) *
              ((-1 : ℝ) ^ (k + 1) * ((n + k).choose k : ℝ))) * t ^ n)
        ((-1 : ℝ) ^ (p + 1) *
          ((k.factorial : ℝ) * (Nat.stirlingSecond (p + 1) (k + 1) : ℝ) *
            (-1 / (1 - t)) ^ (k + 1))) := by
    intro k _
    have hbase := (hasSum_choose_mul_geometric_of_norm_lt_one k hnorm).mul_left
      ((-1 : ℝ) ^ (p + 1) * (k.factorial : ℝ) * (Nat.stirlingSecond (p + 1) (k + 1) : ℝ) *
        (-1 : ℝ) ^ (k + 1))
    refine hbase.congr_fun (fun n ↦ by ring) |>.trans_eq ?_
    have hpow :
        (-1 / (1 - t)) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * ((1 - t) ^ (k + 1))⁻¹ := by
      rw [div_pow, div_eq_mul_inv]
    rw [hpow, one_div]
    ring_nf
  have hsum := hasSum_sum hterm
  have hli := hasSum_polylogReal (-(p : ℤ)) ht
  have hfun :
      (fun n : ℕ ↦
        ∑ k ∈ Finset.range (p + 1),
          (-1 : ℝ) ^ (p + 1) *
            ((k.factorial : ℝ) * (Nat.stirlingSecond (p + 1) (k + 1) : ℝ) *
              ((-1 : ℝ) ^ (k + 1) * ((n + k).choose k : ℝ))) * t ^ n) =
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else t ^ n / (n : ℝ) ^ (-(p : ℤ))) := by
    ext n
    have hcoeff := congrArg (fun f : PowerSeries ℚ ↦ (PowerSeries.coeff (R := ℚ) n f : ℝ))
      (polylogSeries_neg_nat_eq hp)
    rw [map_smul, smul_eq_mul, map_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_sum, Finset.mul_sum] at hcoeff
    have hcoeff' :
        (PowerSeries.coeff (R := ℚ) n (PowerSeries.polylogSeries (-(p : ℤ))) : ℝ) * t ^ n =
          ∑ k ∈ Finset.range (p + 1),
            (-1 : ℝ) ^ (p + 1) *
              ((k.factorial : ℝ) * (Nat.stirlingSecond (p + 1) (k + 1) : ℝ) *
                ((-1 : ℝ) ^ (k + 1) * ((n + k).choose k : ℝ))) * t ^ n := by
      rw [hcoeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, coeff_neg_invOneSubPow_one_pow]
      push_cast
      ring
    rw [← hcoeff']
    cases n with
    | zero =>
      simp [PowerSeries.coeff_polylogSeries_zero]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), PowerSeries.coeff_polylogSeries_succ,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_inv, div_inv_eq_mul, mul_comm]
      push_cast
      rfl
  rw [hfun] at hsum
  have heq := hli.unique hsum
  rw [heq, ← Finset.mul_sum]

private lemma sum_Icc_pow_eq_sum_alternating_stirlingSecond_int
    (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ p) =
      ∑ j ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ (p + j) * (j.factorial : ℤ) *
          (Nat.stirlingSecond (p + 1) (j + 1) : ℤ) * ((n + j + 1).choose (j + 1) : ℤ) := by
  have hps :
      (PowerSeries.mk fun m ↦ ∑ k ∈ Finset.Icc 1 m, (k : ℚ) ^ p) =
        (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) *
          PowerSeries.polylogSeries (-(p : ℤ)) := by
    rw [← one_sub_X_mul_sum_pow_series p, ← mul_assoc, invOneSubPow_one_mul_one_sub_X, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  rw [PowerSeries.coeff_mk, polylogSeries_neg_nat_eq hp, mul_smul_comm, map_smul,
    smul_eq_mul, Finset.mul_sum, map_sum] at hcoeff
  have hrat :
      (∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ p) =
        ∑ j ∈ Finset.range (p + 1),
          (-1 : ℚ) ^ (p + j) * (j.factorial : ℚ) *
            (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) * ((n + j + 1).choose (j + 1) : ℚ) := by
    rw [hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    have hmul :
        (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) *
            (-(PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) ^ (j + 1) =
          (-1 : ℚ) ^ (j + 1) • (PowerSeries.invOneSubPow ℚ (j + 2) : PowerSeries ℚ) := by
      have hunit :
          ((PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) ^ (j + 2)) =
            (PowerSeries.invOneSubPow ℚ (j + 2) : PowerSeries ℚ) := by
        rw [← Units.val_pow_eq_pow_val, PowerSeries.invOneSubPow_eq_inv_one_sub_pow, ← pow_mul,
          one_mul, ← PowerSeries.invOneSubPow_eq_inv_one_sub_pow]
      rw [← hunit, PowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one]
      ring
    rw [hmul, map_smul, smul_eq_mul, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk, show j + 1 + n = n + j + 1 by omega]
    have hsign : (-1 : ℚ) ^ (p + 1) * (-1 : ℚ) ^ (j + 1) = (-1 : ℚ) ^ (p + j) := by
      have hexp : (p + 1) + (j + 1) = (p + j) + 2 := by omega
      rw [← pow_add, hexp, pow_add]
      norm_num
    calc
      (-1 : ℚ) ^ (p + 1) *
          ((j.factorial : ℚ) * (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) *
            ((-1 : ℚ) ^ (j + 1) * ((n + j + 1).choose (j + 1) : ℚ)))
          = ((-1 : ℚ) ^ (p + 1) * (-1 : ℚ) ^ (j + 1)) * (j.factorial : ℚ) *
              (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) * ((n + j + 1).choose (j + 1) : ℚ) := by
        ring
      _ = (-1 : ℚ) ^ (p + j) * (j.factorial : ℚ) *
            (Nat.stirlingSecond (p + 1) (j + 1) : ℚ) * ((n + j + 1).choose (j + 1) : ℚ) := by
        rw [hsign]
  exact_mod_cast hrat

/-- Alternating Stirling power-sum formula over $\mathbb{Z}$ for positive natural numbers $n, p$:
$\sum_{k=1}^n k^p = \sum_{j=0}^p (-1)^{p + j} j!\,
\genfrac{\{}{\}}{0pt}{}{p + 1}{j + 1} \binom{n + j + 1}{j + 1}$. -/
theorem sum_Icc_pow_eq_sum_alternating_stirlingSecond
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ p) =
      ∑ j ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ (p + j) * (j.factorial : ℤ) *
          (Nat.stirlingSecond (p + 1) (j + 1) : ℤ) * ((n + j + 1).choose (j + 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact sum_Icc_pow_eq_sum_alternating_stirlingSecond_int (m + 1) hp

/-- Alternating Stirling power-sum formula over $\mathbb{Z}$ for positive integers
$n, p \in \mathbb{Z}$:
$\sum_{k=1}^n k^p = \sum_{j=0}^p (-1)^{p + j} j!\,
\genfrac{\{}{\}}{0pt}{}{p + 1}{j + 1} \binom{n + j + 1}{j + 1}$. -/
theorem sum_Icc_zpow_eq_sum_alternating_stirlingSecond
    {n p : ℤ} (hn : 0 < n) (hp : 0 < p) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ p.toNat) =
      ∑ j ∈ Finset.range (p.toNat + 1),
        (-1 : ℤ) ^ (p.toNat + j) * (j.factorial : ℤ) *
          (Nat.stirlingSecond (p.toNat + 1) (j + 1) : ℤ) *
          ((n.toNat + j + 1).choose (j + 1) : ℤ) := by
  have hsum :
      (∑ k ∈ Finset.Icc (1 : ℤ) n, k ^ p.toNat) =
        ∑ k ∈ Finset.Icc 1 n.toNat, (k : ℤ) ^ p.toNat := by
    refine (Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ))
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk ⊢
        omega)
      (fun _ _ _ _ h ↦ Nat.cast_inj.mp h)
      (fun m hm ↦ ⟨m.toNat, by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm ⊢
        omega, Int.toNat_of_nonneg (by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        omega)⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum]
  exact sum_Icc_pow_eq_sum_alternating_stirlingSecond (by omega) (by omega)

/-- Alternating Stirling power-sum formula over an arbitrary ring $R$:
$\sum_{k=1}^n k^p = \sum_{j=0}^p (-1)^{p + j} j!\,
\genfrac{\{}{\}}{0pt}{}{p + 1}{j + 1} \binom{n + j + 1}{j + 1}$
for all $n \in \mathbb{N}$ and $p > 0$. -/
theorem sum_Icc_pow_eq_sum_alternating_stirlingSecond_ring
    {R : Type*} [Ring R] (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ k ∈ Finset.Icc 1 n, (k : R) ^ p) =
      ∑ j ∈ Finset.range (p + 1),
        (-1 : R) ^ (p + j) * (j.factorial : R) *
          (Nat.stirlingSecond (p + 1) (j + 1) : R) * ((n + j + 1).choose (j + 1) : R) := by
  have h := congrArg (Int.cast (R := R)) (sum_Icc_pow_eq_sum_alternating_stirlingSecond_int n hp)
  push_cast at h
  exact h

/-! ### Section 1: Classical Faulhaber and Gould Power-Sum Formulas -/

/-- Faulhaber's classical power-sum formula in terms of Bernoulli numbers:
$\sum_{k=1}^n k^p = \frac{1}{p + 1} \sum_{k=0}^p (-1)^k \binom{p + 1}{k} B_k\, n^{p + 1 - k}$
for all $n, p \in \mathbb{N}$. -/
theorem faulhaber_sum_pow (n p : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ p) =
      (1 / ((p : ℚ) + 1)) *
        ∑ k ∈ Finset.range (p + 1),
          (-1 : ℚ) ^ k * ((p + 1).choose k : ℚ) * bernoulli k * (n : ℚ) ^ (p + 1 - k) := by
  rw [← Finset.Ico_add_one_right_eq_Icc 1 n, sum_Ico_pow n p, ← Finset.sum_div, one_div,
    div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernoulli'_eq_bernoulli k]
  ring

/-- Gould's first explicit power-sum formula in terms of Stirling numbers of the second kind:
$\sum_{k=1}^n k^p = \sum_{j=0}^p j!\, \genfrac{\{}{\}}{0pt}{}{p}{j} \binom{n + 1}{j + 1}$
for all $n \in \mathbb{N}$ and $p > 0$. -/
theorem gould_sum_pow_first (n : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ k ∈ Finset.Icc 1 n, k ^ p =
      ∑ j ∈ Finset.range (p + 1),
        j.factorial * Nat.stirlingSecond p j * (n + 1).choose (j + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hexp :
      (∑ k ∈ Finset.Icc 1 n, k ^ (m + 1)) =
        ∑ j ∈ Finset.range (m + 2),
          j.factorial * Nat.stirlingSecond (m + 1) j * ∑ k ∈ Finset.Icc 1 n, k.choose j := by
    have hpow : ∀ k : ℕ,
        k ^ (m + 1) =
          ∑ j ∈ Finset.range (m + 2),
            j.factorial * Nat.stirlingSecond (m + 1) j * k.choose j := fun k ↦ by
      rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k (m + 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    simp_rw [hpow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hexp, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.stirlingSecond_succ_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : Finset.Icc (j + 1) n ⊆ Finset.Icc 1 n := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hchoose : (∑ k ∈ Finset.Icc 1 n, k.choose (j + 1)) = (n + 1).choose (j + 2) := by
    rw [← Nat.sum_Icc_choose n (j + 1)]
    refine (Finset.sum_subset hsub fun k hk hkj ↦ ?_).symm
    rw [Finset.mem_Icc] at hk hkj
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hchoose]

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for the non-alternating Stirling power-sum formula at
$n = 4, p = 3$ ($\sum_{k=1}^4 k^3 = 100$). -/
theorem corollary_cor_witness :
    ∑ k ∈ Finset.Icc 1 4, k ^ 3 = 100 ∧
      ∑ j ∈ Finset.range 4,
        j.factorial * Nat.stirlingSecond 4 (j + 1) * Nat.choose 4 (j + 1) = 100 := by
  have h1 : ∑ k ∈ Finset.Icc 1 4, k ^ 3 = 100 := by decide
  have h2 :
      ∑ j ∈ Finset.range 4,
        j.factorial * Nat.stirlingSecond 4 (j + 1) * Nat.choose 4 (j + 1) = 100 := by
    rw [← sum_Icc_pow_eq_sum_stirlingSecond 4 3, h1]
  exact ⟨h1, h2⟩

/-- Concrete non-vacuity witness for the alternating Stirling power-sum formula at
$n = 4, p = 3$ ($\sum_{k=1}^4 k^3 = 100$). -/
theorem theorem_teo2_witness :
    (∑ k ∈ Finset.Icc 1 4, (k : ℤ) ^ 3) = 100 ∧
      ∑ j ∈ Finset.range 4,
        (-1 : ℤ) ^ (3 + j) * (j.factorial : ℤ) *
          (Nat.stirlingSecond 4 (j + 1) : ℤ) * (Nat.choose (4 + j + 1) (j + 1) : ℤ) = 100 := by
  have h1 : (∑ k ∈ Finset.Icc 1 4, (k : ℤ) ^ 3) = 100 := by decide
  have h2_eq := sum_Icc_pow_eq_sum_alternating_stirlingSecond (n := 4) (p := 3)
    (by decide) (by decide)
  change (∑ k ∈ Finset.Icc 1 4, (k : ℤ) ^ 3) = _ at h2_eq
  exact ⟨h1, h2_eq.symm.trans h1⟩

end Papers.arxiv_2006_01132
