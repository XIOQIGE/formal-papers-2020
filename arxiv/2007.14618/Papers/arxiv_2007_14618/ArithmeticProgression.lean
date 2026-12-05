module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Taras Goy, "More
   Fibonacci-Bernoulli relations with and without balancing polynomials", arXiv:2007.14618v1,
   https://arxiv.org/abs/2007.14618v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See companion README.md.
-/

public import PaperLib.Data.Int.Lucas
public import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.SunDuality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bernoulli Polynomials and Fibonacci Numbers in Arithmetic Progression

This module formalizes Section 3 ("A special polynomial identity") of Robert Frontczak and Taras
Goy, *More Fibonacci-Bernoulli relations with and without balancing polynomials*
(`arXiv:2007.14618v1`), relating Bernoulli polynomials and numbers to Fibonacci and Lucas numbers
in arithmetic progression.

## Main declarations

* `Papers.arxiv_2007_14618.fib_bernoulli_sum_eq`,
  `Papers.arxiv_2007_14618.fib_neg_bernoulli_sum_eq`: Theorem 13 (Eqs. (15)–(16)), proving both
  signed Fibonacci–Bernoulli polynomial sum identities via formal exponential generating power
  series in `PowerSeries ℂ`.
* `Papers.arxiv_2007_14618.fib_bernoulli_sum_zero_eq_goldenConj`,
  `Papers.arxiv_2007_14618.fib_bernoulli_sum_zero_eq_lucas_sub`,
  `Papers.arxiv_2007_14618.fib_neg_bernoulli_sum_zero_eq_goldenRatio`,
  `Papers.arxiv_2007_14618.fib_neg_bernoulli_sum_zero_eq_lucas_add`,
  `Papers.arxiv_2007_14618.fib_bernoulli_sum_zero_add_neg_eq_lucas`: the `x = 0` Bernoulli-number
  specializations and their combined Lucas-number identity (including negative-index bilateral
  terms at `n = 0`).
* `Papers.arxiv_2007_14618.fib_bernoulli_half_sum_eq`,
  `Papers.arxiv_2007_14618.fib_bernoulli_half_sum_two_eq`,
  `Papers.arxiv_2007_14618.fib_bernoulli_half_sum_four_eq`,
  `Papers.arxiv_2007_14618.fib_bernoulli_half_sum_three_eq`: Corollary 14 (Eq. (17)) at
  `x = 1 / 2` and its `j = 2`, `j = 4`, and `j = 3` specializations.
* `Papers.arxiv_2007_14618.fib_bernoulli_mul_sum_eq`,
  `Papers.arxiv_2007_14618.fib_bernoulli_three_mul_sum_eq`: Corollary 15 (Eq. (18)) via Raabe's
  multiplication theorem and its `q = 3` specialization.
* `Papers.arxiv_2007_14618.fib_bernoulli_descFactorial_sum_eq`,
  `Papers.arxiv_2007_14618.fib_neg_bernoulli_descFactorial_sum_eq`: Corollary 16 via `m`-fold
  differentiation.
* `Papers.arxiv_2007_14618.integral_bernoulli_range`,
  `Papers.arxiv_2007_14618.sum_goldenRatio_add_sqrt_five_fib_pow_sub`,
  `Papers.arxiv_2007_14618.sum_goldenConj_sub_sqrt_five_fib_pow_sub`: Faulhaber's Bernoulli
  polynomial integral and Corollary 17.

## Source correspondence

From `main.tex`, Section 3 ("A special polynomial identity"):
* Theorem 13 (Eqs. (15)–(16)):
  `fib_bernoulli_sum_eq`, `fib_bernoulli_sum_eq_of_one_le`, `fib_neg_bernoulli_sum_eq`,
  `fib_neg_bernoulli_sum_eq_of_one_le`.
* Prose specializations at `x = 0` (lines 385–399):
  `fib_bernoulli_sum_zero_eq_goldenConj`, `fib_bernoulli_sum_zero_eq_lucas_sub`,
  `fib_neg_bernoulli_sum_zero_eq_goldenRatio`, `fib_neg_bernoulli_sum_zero_eq_lucas_add`,
  `fib_bernoulli_sum_zero_add_neg_eq_lucas`.
* Corollary 14 (Eq. (17) and `j = 2, 4, 3` specializations):
  `fib_bernoulli_half_sum_eq`, `fib_bernoulli_half_sum_two_eq` (yields Eq. (10)),
  `fib_bernoulli_half_sum_four_eq` (yields Eq. (9)), `fib_bernoulli_half_sum_three_eq`.
* Corollary 15 (Eq. (18) and `q = 3` specialization):
  `fib_bernoulli_mul_sum_eq`, `fib_bernoulli_three_mul_sum_eq`.
* Corollary 16 (`m`-fold derivative identities):
  `fib_bernoulli_descFactorial_sum_eq`, `fib_neg_bernoulli_descFactorial_sum_eq`.
* Corollary 17 (telescoping golden-power sums and Faulhaber integral):
  `integral_bernoulli_range`, `sum_goldenRatio_add_sqrt_five_fib_pow_sub`,
  `sum_goldenConj_sub_sqrt_five_fib_pow_sub`.

## Formalization notes

* The prose following Corollary 14 at line 409 of `main.tex` reverses the equation-number pairing
  (`j = 2` yields Eq. (10) with $F_{2k}$ and `j = 4` yields Eq. (9) with $F_{4k}$).
-/

@[expose] public section

namespace Papers.arxiv_2007_14618

open Finset

/-! ### Binet and Fibonacci–Lucas auxiliary identities -/

private lemma sqrt_five_real_ne_zero : √(5 : ℝ) ≠ 0 := by positivity

private lemma sqrt_five_complex_ne_zero : (√5 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr sqrt_five_real_ne_zero

private lemma goldenRatio_pow_eq_real {j : ℕ} (hj : 1 ≤ j) :
    Real.goldenRatio ^ j = Real.goldenRatio * (Int.fib j : ℝ) + (Int.fib (j - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, Int.fib_natCast, Int.fib_natCast,
    Int.cast_natCast, Int.cast_natCast]
  exact (Real.goldenRatio_mul_fib_succ_add_fib k).symm

private lemma goldenConj_pow_eq_real {j : ℕ} (hj : 1 ≤ j) :
    Real.goldenConj ^ j = Real.goldenConj * (Int.fib j : ℝ) + (Int.fib (j - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, Int.fib_natCast, Int.fib_natCast,
    Int.cast_natCast, Int.cast_natCast]
  exact (Real.goldenConj_mul_fib_succ_add_fib k).symm

private lemma goldenRatio_pow_eq_complex {j : ℕ} (hj : 1 ≤ j) :
    (Real.goldenRatio : ℂ) ^ j =
      (Real.goldenRatio : ℂ) * (Int.fib j : ℂ) + (Int.fib (j - 1) : ℂ) := by
  have h := congrArg (Complex.ofReal) (goldenRatio_pow_eq_real hj)
  simpa using h

private lemma goldenConj_pow_eq_complex {j : ℕ} (hj : 1 ≤ j) :
    (Real.goldenConj : ℂ) ^ j =
      (Real.goldenConj : ℂ) * (Int.fib j : ℂ) + (Int.fib (j - 1) : ℂ) := by
  have h := congrArg (Complex.ofReal) (goldenConj_pow_eq_real hj)
  simpa using h

private lemma goldenRatio_pow_sub_goldenConj_pow_real {j : ℕ} (hj : 1 ≤ j) :
    Real.goldenRatio ^ j - Real.goldenConj ^ j = √5 * (Int.fib j : ℝ) := by
  rw [goldenRatio_pow_eq_real hj, goldenConj_pow_eq_real hj]
  have hsub : Real.goldenRatio - Real.goldenConj = √5 := Real.goldenRatio_sub_goldenConj
  linear_combination (Int.fib j : ℝ) * hsub

private lemma goldenRatio_pow_sub_goldenConj_pow_complex {j : ℕ} (hj : 1 ≤ j) :
    (Real.goldenRatio : ℂ) ^ j - (Real.goldenConj : ℂ) ^ j = (√5 : ℂ) * (Int.fib j : ℂ) := by
  have h := congrArg Complex.ofReal (goldenRatio_pow_sub_goldenConj_pow_real hj)
  simpa using h

private lemma coe_intFib_complex (m : ℕ) :
    (Int.fib m : ℂ) = ((Real.goldenRatio : ℂ) ^ m - (Real.goldenConj : ℂ) ^ m) / (√5 : ℂ) := by
  rw [Int.fib_natCast, Int.cast_natCast]
  simpa using congrArg Complex.ofReal (Real.coe_fib_eq m)

private lemma coe_intLucas_eq_real (m : ℤ) :
    (Int.lucas m : ℝ) = Real.goldenRatio ^ m + Real.goldenConj ^ m := by
  have hlin : ((Int.lucas m : ℤ) : ℝ) = 2 * (Int.fib (m + 1) : ℝ) - (Int.fib m : ℝ) := by
    exact_mod_cast Int.lucas_eq_two_mul_fib_add_one_sub_fib m
  rw [hlin, Real.coe_intFib_eq (m + 1), Real.coe_intFib_eq m]
  rw [zpow_add_one₀ Real.goldenRatio_ne_zero, zpow_add_one₀ Real.goldenConj_ne_zero]
  have hφ : 2 * Real.goldenRatio - 1 = √5 := by rw [Real.goldenRatio]; ring
  have hψ : 2 * Real.goldenConj - 1 = -√5 := by rw [Real.goldenConj]; ring
  have hne : √(5 : ℝ) ≠ 0 := sqrt_five_real_ne_zero
  field_simp [hne]
  linear_combination Real.goldenRatio ^ m * hφ - Real.goldenConj ^ m * hψ

private lemma coe_intLucas_nat_eq_real (j : ℕ) :
    (Int.lucas j : ℝ) = Real.goldenRatio ^ j + Real.goldenConj ^ j := by
  simpa using coe_intLucas_eq_real (j : ℤ)

private lemma goldenRatio_zpow_eq_lucas_add_fib (m : ℤ) :
    Real.goldenRatio ^ m = ((Int.lucas m : ℝ) + √5 * (Int.fib m : ℝ)) / 2 := by
  rw [coe_intLucas_eq_real m, Real.coe_intFib_eq m]
  have hne : √(5 : ℝ) ≠ 0 := sqrt_five_real_ne_zero
  field_simp [hne]
  ring

private lemma goldenConj_zpow_eq_lucas_sub_fib (m : ℤ) :
    Real.goldenConj ^ m = ((Int.lucas m : ℝ) - √5 * (Int.fib m : ℝ)) / 2 := by
  rw [coe_intLucas_eq_real m, Real.coe_intFib_eq m]
  have hne : √(5 : ℝ) ≠ 0 := sqrt_five_real_ne_zero
  field_simp [hne]
  ring

private lemma intLucas_eq_fib_add_two_mul_fib_pred (j : ℕ) :
    Int.lucas j = Int.fib j + 2 * Int.fib (j - 1) := by
  have hL := Int.lucas_eq_fib_sub_one_add_fib_add_one (j : ℤ)
  have hF := Int.fib_add_two ((j : ℤ) - 1)
  have hj2 : ((j : ℤ) - 1) + 2 = (j : ℤ) + 1 := by omega
  have hj3 : ((j : ℤ) - 1) + 1 = (j : ℤ) := by omega
  rw [hj2, hj3] at hF
  omega

private lemma aeval_bernoulli_ofReal_complex (k : ℕ) (x : ℝ) :
    (Polynomial.aeval x (Polynomial.bernoulli k) : ℂ) =
      Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k) := by
  rw [← bernoulliFun_eq_aeval, ofReal_bernoulliFun_eq_aeval]

private lemma aeval_bernoulli_zero_real (k : ℕ) :
    Polynomial.aeval (0 : ℝ) (Polynomial.bernoulli k) = (_root_.bernoulli k : ℝ) := by
  rw [← bernoulliFun_eq_aeval, bernoulliFun_eval_zero]

private lemma aeval_bernoulli_half_real (k : ℕ) :
    Polynomial.aeval (1 / 2 : ℝ) (Polynomial.bernoulli k) =
      ((2 : ℝ) ^ (1 - (k : ℤ)) - 1) * (_root_.bernoulli k : ℝ) := by
  have h := Polynomial.aeval_bernoulli_half (R := ℝ) k
  have hhalf : algebraMap ℚ ℝ (1 / 2 : ℚ) = (1 / 2 : ℝ) := by simp
  have h2pow : (2 : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ (1 - (k : ℤ)) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
  rw [hhalf] at h
  rw [h]
  simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_one, eq_ratCast, h2pow]

/-! ### Theorem 13: Exponential generating function identity -/

private lemma powerSeries_rescale_X (c : ℂ) :
    PowerSeries.rescale c PowerSeries.X = PowerSeries.C c * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

private lemma powerSeries_rescale_rescale (c x : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.rescale c (PowerSeries.rescale x f) = PowerSeries.rescale (c * x) f := by
  ext n
  simp [PowerSeries.coeff_rescale, mul_pow, mul_assoc]

private lemma bernoulliPoly_mul_exp_sub_one (x : ℂ) :
    PowerSeries.bernoulliPoly x * (PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  convert Polynomial.bernoulli_generating_function x using 2
  ext n
  simp [Algebra.smul_def]

/-- Positive-sign Fibonacci–Bernoulli polynomial sum identity: for every $n \in \mathbb{N}$,
$j \ge 1$, and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^n \binom{n}{k} F_{j k} (\sqrt{5} F_j)^{n-k} B_{n-k}(x)
  = n F_j \bigl((\sqrt{5} x + \psi) F_j + F_{j-1}\bigr)^{n-1},
$$
where $\psi = (1 - \sqrt{5})/2$ (`Real.goldenConj`). At $n = 0$, both sides vanish. -/
theorem fib_bernoulli_sum_eq (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
          ((√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℂ) * (Int.fib j : ℂ) *
        (((√5 : ℂ) * x + (Real.goldenConj : ℂ)) * (Int.fib j : ℂ) +
          (Int.fib (j - 1) : ℂ)) ^ ((n : ℤ) - 1) := by
  let a : ℂ := (Real.goldenRatio : ℂ) ^ j
  let b : ℂ := (Real.goldenConj : ℂ) ^ j
  let c : ℂ := (√5 : ℂ) * (Int.fib j : ℂ)
  let d : ℂ := ((√5 : ℂ) * x + (Real.goldenConj : ℂ)) * (Int.fib j : ℂ) + (Int.fib (j - 1) : ℂ)
  have hab : a = b + c := by
    dsimp only [a, b, c]
    have hdiff := goldenRatio_pow_sub_goldenConj_pow_complex hj
    linear_combination hdiff
  have hbd : b + c * x = d := by
    dsimp only [b, c, d]
    rw [goldenConj_pow_eq_complex hj]
    ring
  let Fser : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ (Int.fib (j * k) : ℂ) / (Nat.factorial k : ℂ)
  have hFser : PowerSeries.C (√5 : ℂ) * Fser =
      PowerSeries.rescale a (PowerSeries.exp ℂ) - PowerSeries.rescale b (PowerSeries.exp ℂ) := by
    ext k
    simp only [Fser, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]
    have hbinet : (√5 : ℂ) * (Int.fib (j * k) : ℂ) = a ^ k - b ^ k := by
      rw [show (j : ℤ) * (k : ℤ) = ((j * k : ℕ) : ℤ) by push_cast; rfl,
        coe_intFib_complex, mul_div_cancel₀ _ sqrt_five_complex_ne_zero, pow_mul, pow_mul]
    rw [← mul_div_assoc, hbinet]
    ring
  have hgen_c :
      PowerSeries.rescale c (PowerSeries.bernoulliPoly x) *
          (PowerSeries.rescale c (PowerSeries.exp ℂ) - 1) =
        PowerSeries.C c * PowerSeries.X * PowerSeries.rescale (c * x) (PowerSeries.exp ℂ) := by
    have h := congrArg (PowerSeries.rescale c) (bernoulliPoly_mul_exp_sub_one x)
    rw [map_mul, map_sub, map_one, map_mul, powerSeries_rescale_X,
      powerSeries_rescale_rescale] at h
    exact h
  have hprod :
      PowerSeries.C (√5 : ℂ) * (Fser * PowerSeries.rescale c (PowerSeries.bernoulliPoly x)) =
        PowerSeries.C (√5 : ℂ) *
          (PowerSeries.C (Int.fib j : ℂ) * PowerSeries.X *
            PowerSeries.rescale d (PowerSeries.exp ℂ)) := by
    calc
      PowerSeries.C (√5 : ℂ) * (Fser * PowerSeries.rescale c (PowerSeries.bernoulliPoly x))
        = (PowerSeries.C (√5 : ℂ) * Fser) *
            PowerSeries.rescale c (PowerSeries.bernoulliPoly x) := by ring
      _ = (PowerSeries.rescale (b + c) (PowerSeries.exp ℂ) -
            PowerSeries.rescale b (PowerSeries.exp ℂ)) *
            PowerSeries.rescale c (PowerSeries.bernoulliPoly x) := by rw [hFser, hab]
      _ = PowerSeries.rescale b (PowerSeries.exp ℂ) *
            (PowerSeries.rescale c (PowerSeries.bernoulliPoly x) *
              (PowerSeries.rescale c (PowerSeries.exp ℂ) - 1)) := by
          rw [← PowerSeries.exp_mul_exp_eq_exp_add]
          ring
      _ = PowerSeries.rescale b (PowerSeries.exp ℂ) *
            (PowerSeries.C c * PowerSeries.X *
              PowerSeries.rescale (c * x) (PowerSeries.exp ℂ)) := by
          rw [hgen_c]
      _ = PowerSeries.C c * PowerSeries.X *
            (PowerSeries.rescale b (PowerSeries.exp ℂ) *
              PowerSeries.rescale (c * x) (PowerSeries.exp ℂ)) := by ring
      _ = PowerSeries.C c * PowerSeries.X * PowerSeries.rescale d (PowerSeries.exp ℂ) := by
          rw [PowerSeries.exp_mul_exp_eq_exp_add, hbd]
      _ = PowerSeries.C (√5 : ℂ) *
            (PowerSeries.C (Int.fib j : ℂ) * PowerSeries.X *
              PowerSeries.rescale d (PowerSeries.exp ℂ)) := by
          simp only [c, map_mul]
          ring
  have hcoeff := congrArg (fun f ↦ (Nat.factorial n : ℂ) * PowerSeries.coeff n f) hprod
  simp only [PowerSeries.coeff_C_mul] at hcoeff
  have hLHS :
      (Nat.factorial n : ℂ) * PowerSeries.coeff n
          (Fser * PowerSeries.rescale c (PowerSeries.bernoulliPoly x)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) * c ^ (n - k) *
            Polynomial.aeval x (Polynomial.bernoulli (n - k)) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Fser, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
      PowerSeries.coeff_bernoulliPoly, one_div, map_inv₀, map_natCast]
    have hk0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : (Nat.factorial (n - k) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hch : (n.choose k : ℂ) =
        (Nat.factorial n : ℂ) / ((Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ)) := by
      have hnat : (n.choose k : ℂ) * (Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ) =
          (Nat.factorial n : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      field_simp [hk0, hnk0]
      exact hnat
    rw [hch]
    field_simp [hk0, hnk0]
  have hRHS :
      (Nat.factorial n : ℂ) * PowerSeries.coeff n
          (PowerSeries.C (Int.fib j : ℂ) * PowerSeries.X *
            PowerSeries.rescale d (PowerSeries.exp ℂ)) =
        (n : ℂ) * (Int.fib j : ℂ) * d ^ ((n : ℤ) - 1) := by
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [mul_assoc (PowerSeries.C (Int.fib j : ℂ)), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        one_div, map_inv₀, map_natCast]
      have hm0 : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfac : (Nat.factorial (m + 1) : ℂ) =
          ((m + 1 : ℕ) : ℂ) * (Nat.factorial m : ℂ) := by
        exact_mod_cast Nat.factorial_succ m
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      rw [hfac, hexp, zpow_natCast]
      field_simp [hm0]
  have hcancel :
      (√5 : ℂ) * ((Nat.factorial n : ℂ) * PowerSeries.coeff n
          (Fser * PowerSeries.rescale c (PowerSeries.bernoulliPoly x))) =
        (√5 : ℂ) * ((Nat.factorial n : ℂ) * PowerSeries.coeff n
          (PowerSeries.C (Int.fib j : ℂ) * PowerSeries.X *
            PowerSeries.rescale d (PowerSeries.exp ℂ))) := by
    linear_combination hcoeff
  rw [hLHS, hRHS] at hcancel
  exact mul_left_cancel₀ sqrt_five_complex_ne_zero hcancel

/-- Positive-$n$ natural-exponent variant of `fib_bernoulli_sum_eq`: for $n \ge 1$, $j \ge 1$,
and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^n \binom{n}{k} F_{j k} (\sqrt{5} F_j)^{n-k} B_{n-k}(x)
  = n F_j \bigl((\sqrt{5} x + \psi) F_j + F_{j-1}\bigr)^{n-1}.
$$ -/
theorem fib_bernoulli_sum_eq_of_one_le {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
          ((√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℂ) * (Int.fib j : ℂ) *
        (((√5 : ℂ) * x + (Real.goldenConj : ℂ)) * (Int.fib j : ℂ) +
          (Int.fib (j - 1) : ℂ)) ^ (n - 1) := by
  have hexp : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have h := fib_bernoulli_sum_eq n hj x
  rwa [hexp, zpow_natCast] at h

/-- Alternating-sign Fibonacci–Bernoulli polynomial sum identity: for every $n \in \mathbb{N}$,
$j \ge 1$, and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^n \binom{n}{k} F_{j k} (-\sqrt{5} F_j)^{n-k} B_{n-k}(x)
  = n F_j \bigl((\varphi - \sqrt{5} x) F_j + F_{j-1}\bigr)^{n-1},
$$
where $\varphi = (1 + \sqrt{5})/2$ (`Real.goldenRatio`). At $n = 0$, both sides vanish. -/
theorem fib_neg_bernoulli_sum_eq (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
          (-(√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℂ) * (Int.fib j : ℂ) *
        (((Real.goldenRatio : ℂ) - (√5 : ℂ) * x) * (Int.fib j : ℂ) +
          (Int.fib (j - 1) : ℂ)) ^ ((n : ℤ) - 1) := by
  have h := fib_bernoulli_sum_eq n hj (1 - x)
  have hLHS :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
            ((√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) *
            Polynomial.aeval (1 - x) (Polynomial.bernoulli (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
            (-(√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) *
            Polynomial.aeval x (Polynomial.bernoulli (n - k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.aeval_bernoulli_one_sub]
    have hpow :
        ((√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) * (-1 : ℂ) ^ (n - k) =
          (-(√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) * ((√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) *
          ((-1 : ℂ) ^ (n - k) * Polynomial.aeval x (Polynomial.bernoulli (n - k)))
        = (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
            (((√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) * (-1 : ℂ) ^ (n - k)) *
            Polynomial.aeval x (Polynomial.bernoulli (n - k)) := by ring
      _ = _ := by rw [hpow]
  have harg : (√5 : ℂ) * (1 - x) + (Real.goldenConj : ℂ) =
      (Real.goldenRatio : ℂ) - (√5 : ℂ) * x := by
    have hsub : (Real.goldenRatio : ℂ) - (Real.goldenConj : ℂ) = (√5 : ℂ) := by
      exact_mod_cast Real.goldenRatio_sub_goldenConj
    linear_combination -hsub
  rw [hLHS, harg] at h
  exact h

/-- Positive-$n$ natural-exponent variant of `fib_neg_bernoulli_sum_eq`: for $n \ge 1$, $j \ge 1$,
and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^n \binom{n}{k} F_{j k} (-\sqrt{5} F_j)^{n-k} B_{n-k}(x)
  = n F_j \bigl((\varphi - \sqrt{5} x) F_j + F_{j-1}\bigr)^{n-1}.
$$ -/
theorem fib_neg_bernoulli_sum_eq_of_one_le {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
          (-(√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℂ) * (Int.fib j : ℂ) *
        (((Real.goldenRatio : ℂ) - (√5 : ℂ) * x) * (Int.fib j : ℂ) +
          (Int.fib (j - 1) : ℂ)) ^ (n - 1) := by
  have hexp : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have h := fib_neg_bernoulli_sum_eq n hj x
  rwa [hexp, zpow_natCast] at h

private theorem fib_bernoulli_sum_real_eq (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (Int.fib (j * k) : ℝ) *
          (√5 * (Int.fib j : ℝ)) ^ (n - k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) * (Int.fib j : ℝ) *
        ((√5 * x + Real.goldenConj) * (Int.fib j : ℝ) +
          (Int.fib (j - 1) : ℝ)) ^ ((n : ℤ) - 1) := by
  apply Complex.ofReal_injective
  have h := fib_bernoulli_sum_eq n hj (x : ℂ)
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_zpow, Complex.ofReal_natCast, Complex.ofReal_intCast,
    aeval_bernoulli_ofReal_complex] using h

private theorem fib_neg_bernoulli_sum_real_eq (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (Int.fib (j * k) : ℝ) *
          (-√5 * (Int.fib j : ℝ)) ^ (n - k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) * (Int.fib j : ℝ) *
        ((Real.goldenRatio - √5 * x) * (Int.fib j : ℝ) +
          (Int.fib (j - 1) : ℝ)) ^ ((n : ℤ) - 1) := by
  apply Complex.ofReal_injective
  have h := fib_neg_bernoulli_sum_eq n hj (x : ℂ)
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_zpow, Complex.ofReal_natCast,
    Complex.ofReal_intCast, aeval_bernoulli_ofReal_complex] using h

/-! ### Specializations at `x = 0` -/

/-- Specialization at $x = 0$ of the positive-sign Fibonacci–Bernoulli identity in terms of
$\psi = (1 - \sqrt{5})/2$:
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5} F_j)^{n-k} F_{j k} B_{n-k}
  = n F_j \psi^{j (n - 1)}.
$$ -/
theorem fib_bernoulli_sum_zero_eq_goldenConj (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
          (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) * (Int.fib j : ℝ) * Real.goldenConj ^ ((j : ℤ) * ((n : ℤ) - 1)) := by
  have h := fib_bernoulli_sum_real_eq n hj 0
  have hLHS :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (Int.fib (j * k) : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
            Polynomial.aeval (0 : ℝ) (Polynomial.bernoulli (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
            (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [aeval_bernoulli_zero_real]
    ring
  have hRHS :
      ((√5 * (0 : ℝ) + Real.goldenConj) * (Int.fib j : ℝ) + (Int.fib (j - 1) : ℝ)) ^
          ((n : ℤ) - 1) =
        Real.goldenConj ^ ((j : ℤ) * ((n : ℤ) - 1)) := by
    rw [mul_zero, zero_add, ← goldenConj_pow_eq_real hj, ← zpow_natCast Real.goldenConj j,
      ← zpow_mul]
  rw [hLHS, hRHS] at h
  exact h

/-- Specialization at $x = 0$ of the positive-sign Fibonacci–Bernoulli identity in bilateral
Lucas–Fibonacci form:
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5} F_j)^{n-k} F_{j k} B_{n-k}
  = \frac{n}{2} F_j \bigl(L_{j (n - 1)} - \sqrt{5} F_{j (n - 1)}\bigr).
$$ -/
theorem fib_bernoulli_sum_zero_eq_lucas_sub (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
          (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) / 2 * (Int.fib j : ℝ) *
        ((Int.lucas ((j : ℤ) * ((n : ℤ) - 1)) : ℝ) -
          √5 * (Int.fib ((j : ℤ) * ((n : ℤ) - 1)) : ℝ)) := by
  rw [fib_bernoulli_sum_zero_eq_goldenConj n hj, goldenConj_zpow_eq_lucas_sub_fib]
  ring

/-- Specialization at $x = 0$ of the alternating-sign Fibonacci–Bernoulli identity in terms of
$\varphi = (1 + \sqrt{5})/2$:
$$
  \sum_{k=0}^n \binom{n}{k} (-\sqrt{5} F_j)^{n-k} F_{j k} B_{n-k}
  = n F_j \varphi^{j (n - 1)}.
$$ -/
theorem fib_neg_bernoulli_sum_zero_eq_goldenRatio (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-√5 * (Int.fib j : ℝ)) ^ (n - k) *
          (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) * (Int.fib j : ℝ) * Real.goldenRatio ^ ((j : ℤ) * ((n : ℤ) - 1)) := by
  have h := fib_neg_bernoulli_sum_real_eq n hj 0
  have hLHS :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (Int.fib (j * k) : ℝ) * (-√5 * (Int.fib j : ℝ)) ^ (n - k) *
            Polynomial.aeval (0 : ℝ) (Polynomial.bernoulli (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-√5 * (Int.fib j : ℝ)) ^ (n - k) *
            (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [aeval_bernoulli_zero_real]
    ring
  have hRHS :
      ((Real.goldenRatio - √5 * (0 : ℝ)) * (Int.fib j : ℝ) + (Int.fib (j - 1) : ℝ)) ^
          ((n : ℤ) - 1) =
        Real.goldenRatio ^ ((j : ℤ) * ((n : ℤ) - 1)) := by
    rw [mul_zero, sub_zero, ← goldenRatio_pow_eq_real hj, ← zpow_natCast Real.goldenRatio j,
      ← zpow_mul]
  rw [hLHS, hRHS] at h
  exact h

/-- Specialization at $x = 0$ of the alternating-sign Fibonacci–Bernoulli identity in bilateral
Lucas–Fibonacci form:
$$
  \sum_{k=0}^n \binom{n}{k} (-\sqrt{5} F_j)^{n-k} F_{j k} B_{n-k}
  = \frac{n}{2} F_j \bigl(L_{j (n - 1)} + \sqrt{5} F_{j (n - 1)}\bigr).
$$ -/
theorem fib_neg_bernoulli_sum_zero_eq_lucas_add (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-√5 * (Int.fib j : ℝ)) ^ (n - k) *
          (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) / 2 * (Int.fib j : ℝ) *
        ((Int.lucas ((j : ℤ) * ((n : ℤ) - 1)) : ℝ) +
          √5 * (Int.fib ((j : ℤ) * ((n : ℤ) - 1)) : ℝ)) := by
  rw [fib_neg_bernoulli_sum_zero_eq_goldenRatio n hj, goldenRatio_zpow_eq_lucas_add_fib]
  ring

/-- Combined Lucas identity at $x = 0$:
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5} F_j)^{n-k} \bigl(1 + (-1)^{n-k}\bigr) F_{j k} B_{n-k}
  = n F_j L_{j (n - 1)}.
$$ -/
theorem fib_bernoulli_sum_zero_add_neg_eq_lucas (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
          (1 + (-1 : ℝ) ^ (n - k)) * (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) * (Int.fib j : ℝ) * (Int.lucas ((j : ℤ) * ((n : ℤ) - 1)) : ℝ) := by
  have h1 := fib_bernoulli_sum_zero_eq_lucas_sub n hj
  have h2 := fib_neg_bernoulli_sum_zero_eq_lucas_add n hj
  have hcomb :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
            (1 + (-1 : ℝ) ^ (n - k)) * (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
        (∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
              (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ)) +
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (-√5 * (Int.fib j : ℝ)) ^ (n - k) *
              (Int.fib (j * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : (-√5 * (Int.fib j : ℝ)) ^ (n - k) =
        (-1 : ℝ) ^ (n - k) * (√5 * (Int.fib j : ℝ)) ^ (n - k) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hneg]
    ring
  rw [hcomb, h1, h2]
  ring

/-! ### Corollary 14 and specializations -/

/-- Half-argument specialization at $x = 1/2$: for every $n \in \mathbb{N}$ and $j \ge 1$,
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5} F_j)^{n-k} \bigl(2^{1 - (n - k)} - 1\bigr) F_{j k} B_{n-k}
  = n 2^{1 - n} F_j L_j^{n - 1}.
$$ -/
theorem fib_bernoulli_half_sum_eq (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
          ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (j * k) : ℝ) *
          (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)) * (Int.fib j : ℝ) *
        (Int.lucas j : ℝ) ^ ((n : ℤ) - 1) := by
  have h := fib_bernoulli_sum_real_eq n hj (1 / 2 : ℝ)
  have hLHS :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (Int.fib (j * k) : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
            Polynomial.aeval (1 / 2 : ℝ) (Polynomial.bernoulli (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
            ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (j * k) : ℝ) *
            (_root_.bernoulli (n - k) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkZ : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
    rw [aeval_bernoulli_half_real, hkZ]
    ring
  have harg : (√5 * (1 / 2 : ℝ) + Real.goldenConj) * (Int.fib j : ℝ) + (Int.fib (j - 1) : ℝ) =
      (Int.lucas j : ℝ) / 2 := by
    have hL : (Int.lucas j : ℝ) = (Int.fib j : ℝ) + 2 * (Int.fib (j - 1) : ℝ) := by
      exact_mod_cast intLucas_eq_fib_add_two_mul_fib_pred j
    rw [hL, Real.goldenConj]
    ring
  have hRHS : ((Int.lucas j : ℝ) / 2) ^ ((n : ℤ) - 1) =
      (2 : ℝ) ^ (1 - (n : ℤ)) * (Int.lucas j : ℝ) ^ ((n : ℤ) - 1) := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg, show -((n : ℤ) - 1) = 1 - (n : ℤ) by omega,
      mul_comm]
  rw [hLHS, harg, hRHS] at h
  rw [h]
  ring

/-- The $j = 2$ half-argument specialization:
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5})^{n-k} \bigl(2^{1 - (n - k)} - 1\bigr) F_{2 k} B_{n-k}
  = n \Bigl(\frac{3}{2}\Bigr)^{n - 1}.
$$ -/
theorem fib_bernoulli_half_sum_two_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (√5) ^ (n - k) *
          ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (2 * k) : ℝ) *
          (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) * (3 / 2 : ℝ) ^ ((n : ℤ) - 1) := by
  have h := fib_bernoulli_half_sum_eq n (j := 2) (by omega)
  simp only [Nat.cast_ofNat, Int.fib_two, Int.lucas_two, Int.cast_one, Int.cast_ofNat,
    mul_one] at h
  have hpow : (2 : ℝ) ^ (1 - (n : ℤ)) * (3 : ℝ) ^ ((n : ℤ) - 1) =
      (3 / 2 : ℝ) ^ ((n : ℤ) - 1) := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg, show -((n : ℤ) - 1) = 1 - (n : ℤ) by omega,
      mul_comm]
  rw [h, mul_assoc, hpow]

/-- The $j = 4$ half-argument specialization:
$$
  \sum_{k=0}^n \binom{n}{k} (3\sqrt{5})^{n-k} \bigl(2^{1 - (n - k)} - 1\bigr) F_{4 k} B_{n-k}
  = 3 n \Bigl(\frac{7}{2}\Bigr)^{n - 1}.
$$ -/
theorem fib_bernoulli_half_sum_four_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (3 * √5) ^ (n - k) *
          ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (4 * k) : ℝ) *
          (_root_.bernoulli (n - k) : ℝ) =
      3 * (n : ℝ) * (7 / 2 : ℝ) ^ ((n : ℤ) - 1) := by
  have h := fib_bernoulli_half_sum_eq n (j := 4) (by omega)
  simp only [Nat.cast_ofNat] at h
  have hf4 : (Int.fib 4 : ℝ) = 3 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, Int.fib_natCast]
    norm_num [Nat.fib_add_two]
  have hl4 : (Int.lucas 4 : ℝ) = 7 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, Int.lucas_natCast]
    norm_num [Nat.lucas_add_two]
  rw [hf4, hl4] at h
  have hLHS :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (√5 * 3) ^ (n - k) * ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) *
            (Int.fib (4 * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (3 * √5) ^ (n - k) * ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) *
            (Int.fib (4 * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (√5) 3]
  have hpow : (2 : ℝ) ^ (1 - (n : ℤ)) * (7 : ℝ) ^ ((n : ℤ) - 1) =
      (7 / 2 : ℝ) ^ ((n : ℤ) - 1) := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg, show -((n : ℤ) - 1) = 1 - (n : ℤ) by omega,
      mul_comm]
  rw [hLHS] at h
  rw [h]
  calc
    (n : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)) * 3 * (7 : ℝ) ^ ((n : ℤ) - 1)
      = 3 * (n : ℝ) * ((2 : ℝ) ^ (1 - (n : ℤ)) * (7 : ℝ) ^ ((n : ℤ) - 1)) := by ring
    _ = 3 * (n : ℝ) * (7 / 2 : ℝ) ^ ((n : ℤ) - 1) := by rw [hpow]

/-- The $j = 3$ half-argument specialization:
$$
  \sum_{k=0}^n \binom{n}{k} (2\sqrt{5})^{n-k} \bigl(2^{1 - (n - k)} - 1\bigr) F_{3 k} B_{n-k}
  = n 2^n.
$$ -/
theorem fib_bernoulli_half_sum_three_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (2 * √5) ^ (n - k) *
          ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (3 * k) : ℝ) *
          (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ n := by
  have h := fib_bernoulli_half_sum_eq n (j := 3) (by omega)
  simp only [Nat.cast_ofNat] at h
  have hf3 : (Int.fib 3 : ℝ) = 2 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Int.fib_natCast]
    norm_num [Nat.fib_add_two]
  have hl3 : (Int.lucas 3 : ℝ) = 4 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Int.lucas_natCast]
    norm_num [Nat.lucas_add_two]
  rw [hf3, hl3] at h
  have hLHS :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (√5 * 2) ^ (n - k) * ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) *
            (Int.fib (3 * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (2 * √5) ^ (n - k) * ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) *
            (Int.fib (3 * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (√5) 2]
  have hpow : (2 : ℝ) ^ (1 - (n : ℤ)) * 2 * (4 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ n := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
    rw [h4, ← zpow_mul, mul_assoc, ← zpow_one_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    have hexp : 1 - (n : ℤ) + (1 + 2 * ((n : ℤ) - 1)) = (n : ℤ) := by omega
    rw [hexp, zpow_natCast]
  rw [hLHS] at h
  rw [h]
  calc
    (n : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)) * 2 * (4 : ℝ) ^ ((n : ℤ) - 1)
      = (n : ℝ) * ((2 : ℝ) ^ (1 - (n : ℤ)) * 2 * (4 : ℝ) ^ ((n : ℤ) - 1)) := by ring
    _ = (n : ℝ) * (2 : ℝ) ^ n := by rw [hpow]

/-! ### Corollary 15: Raabe multiplication identity and `q = 3` specialization -/

private lemma sum_Ico_aeval_bernoulli_div_real (m : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∑ r ∈ Finset.Ico 1 q, Polynomial.aeval ((r : ℝ) / (q : ℝ)) (Polynomial.bernoulli m) =
      ((q : ℝ) ^ (1 - (m : ℤ)) - 1) * (_root_.bernoulli m : ℝ) := by
  have hq0 : 0 < q := by omega
  have hraabe := Polynomial.bernoulli_eval_raabe m q hq0 0
  rw [mul_zero, Polynomial.bernoulli_eval_zero, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hq0, Nat.cast_zero, zero_div, add_zero, zero_add,
    Polynomial.bernoulli_eval_zero] at hraabe
  simp only [zero_add] at hraabe
  have hQ : ∑ r ∈ Finset.Ico 1 q, (Polynomial.bernoulli m).eval ((r : ℚ) / (q : ℚ)) =
      ((q : ℚ) ^ (1 - (m : ℤ)) - 1) * _root_.bernoulli m := by
    linear_combination hraabe
  have hR := congrArg (Rat.cast : ℚ → ℝ) hQ
  push_cast at hR
  rw [← hR]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcast : ∀ y : ℚ, (y : ℝ) = algebraMap ℚ ℝ y := fun y ↦ (eq_ratCast (algebraMap ℚ ℝ) y).symm
  rw [← Rat.cast_natCast r, ← Rat.cast_natCast q, ← Rat.cast_div, hcast, hcast,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

/-- Raabe multiplication Fibonacci–Bernoulli identity: for integers $n \ge 1$, $j \ge 1$, and
$q \ge 2$,
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5} F_j)^{n-k} \bigl(q^{1 - (n - k)} - 1\bigr) F_{j k} B_{n-k}
  = n F_j q^{1 - n} \sum_{r=1}^{q-1} \bigl(r \varphi^j + (q - r) \psi^j\bigr)^{n - 1}.
$$ -/
theorem fib_bernoulli_mul_sum_eq {n j q : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hq : 2 ≤ q) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
          ((q : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (j * k) : ℝ) *
          (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) * (Int.fib j : ℝ) * (q : ℝ) ^ (1 - (n : ℤ)) *
        ∑ r ∈ Finset.Ico 1 q,
          ((r : ℝ) * Real.goldenRatio ^ j + ((q - r : ℕ) : ℝ) * Real.goldenConj ^ j) ^ (n - 1) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have hsum_r :
      ∑ r ∈ Finset.Ico 1 q,
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (Int.fib (j * k) : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
              Polynomial.aeval ((r : ℝ) / (q : ℝ)) (Polynomial.bernoulli (n - k)) =
        ∑ r ∈ Finset.Ico 1 q,
          (n : ℝ) * (Int.fib j : ℝ) *
            ((√5 * ((r : ℝ) / (q : ℝ)) + Real.goldenConj) * (Int.fib j : ℝ) +
              (Int.fib (j - 1) : ℝ)) ^ (n - 1) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h := fib_bernoulli_sum_real_eq n hj ((r : ℝ) / (q : ℝ))
    rwa [hexp, zpow_natCast] at h
  have hLHS :
      ∑ r ∈ Finset.Ico 1 q,
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (Int.fib (j * k) : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
              Polynomial.aeval ((r : ℝ) / (q : ℝ)) (Polynomial.bernoulli (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
            ((q : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (j * k) : ℝ) *
            (_root_.bernoulli (n - k) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkZ : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
    rw [← Finset.mul_sum, sum_Ico_aeval_bernoulli_div_real (n - k) hq, hkZ]
    ring
  have hRHS :
      ∑ r ∈ Finset.Ico 1 q,
          (n : ℝ) * (Int.fib j : ℝ) *
            ((√5 * ((r : ℝ) / (q : ℝ)) + Real.goldenConj) * (Int.fib j : ℝ) +
              (Int.fib (j - 1) : ℝ)) ^ (n - 1) =
        (n : ℝ) * (Int.fib j : ℝ) * (q : ℝ) ^ (1 - (n : ℤ)) *
          ∑ r ∈ Finset.Ico 1 q,
            ((r : ℝ) * Real.goldenRatio ^ j +
              ((q - r : ℕ) : ℝ) * Real.goldenConj ^ j) ^ (n - 1) := by
    calc
      ∑ r ∈ Finset.Ico 1 q,
          (n : ℝ) * (Int.fib j : ℝ) *
            ((√5 * ((r : ℝ) / (q : ℝ)) + Real.goldenConj) * (Int.fib j : ℝ) +
              (Int.fib (j - 1) : ℝ)) ^ (n - 1)
        = (n : ℝ) * (Int.fib j : ℝ) *
            ∑ r ∈ Finset.Ico 1 q,
              ((√5 * ((r : ℝ) / (q : ℝ)) + Real.goldenConj) * (Int.fib j : ℝ) +
                (Int.fib (j - 1) : ℝ)) ^ (n - 1) := (Finset.mul_sum _ _ _).symm
      _ = (n : ℝ) * (Int.fib j : ℝ) * ((q : ℝ) ^ (1 - (n : ℤ)) *
            ∑ r ∈ Finset.Ico 1 q,
              ((r : ℝ) * Real.goldenRatio ^ j +
                ((q - r : ℕ) : ℝ) * Real.goldenConj ^ j) ^ (n - 1)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrle : r ≤ q := (Finset.mem_Ico.mp hr).2.le
          have hqpow : (q : ℝ) ^ (1 - (n : ℤ)) = ((q : ℝ)⁻¹) ^ (n - 1) := by
            rw [show (1 : ℤ) - (n : ℤ) = -((n - 1 : ℕ) : ℤ) by omega,
              zpow_neg, zpow_natCast, inv_pow]
          have hlin :
              (√5 * ((r : ℝ) / (q : ℝ)) + Real.goldenConj) * (Int.fib j : ℝ) +
                  (Int.fib (j - 1) : ℝ) =
                (q : ℝ)⁻¹ * ((r : ℝ) * Real.goldenRatio ^ j +
                  ((q - r : ℕ) : ℝ) * Real.goldenConj ^ j) := by
            rw [Nat.cast_sub hrle, add_mul, add_assoc, ← goldenConj_pow_eq_real hj]
            have hdiff := goldenRatio_pow_sub_goldenConj_pow_real hj
            have hnum :
                √5 * (r : ℝ) * (Int.fib j : ℝ) + (q : ℝ) * Real.goldenConj ^ j =
                  (r : ℝ) * Real.goldenRatio ^ j + ((q : ℝ) - (r : ℝ)) * Real.goldenConj ^ j := by
              rw [show √5 * (r : ℝ) * (Int.fib j : ℝ) = (r : ℝ) * (√5 * (Int.fib j : ℝ)) by ring,
                ← hdiff]
              ring
            calc
              √5 * ((r : ℝ) / (q : ℝ)) * (Int.fib j : ℝ) + Real.goldenConj ^ j
                = (q : ℝ)⁻¹ *
                    (√5 * (r : ℝ) * (Int.fib j : ℝ) + (q : ℝ) * Real.goldenConj ^ j) := by
                    field_simp [hq0]
              _ = (q : ℝ)⁻¹ * ((r : ℝ) * Real.goldenRatio ^ j +
                    ((q : ℝ) - (r : ℝ)) * Real.goldenConj ^ j) := by rw [hnum]
          rw [hlin, mul_pow, hqpow]
      _ = _ := by ring
  rw [← hLHS, hsum_r, hRHS]

/-- The $q = 3$ Raabe multiplication specialization:
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5} F_j)^{n-k} \bigl(3^{1 - (n - k)} - 1\bigr) F_{j k} B_{n-k}
  = n F_j 3^{1 - n} \bigl((L_j + \psi^j)^{n - 1} + (L_j + \varphi^j)^{n - 1}\bigr).
$$ -/
theorem fib_bernoulli_three_mul_sum_eq {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (n - k) *
          ((3 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (j * k) : ℝ) *
          (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) * (Int.fib j : ℝ) * (3 : ℝ) ^ (1 - (n : ℤ)) *
        (((Int.lucas j : ℝ) + Real.goldenConj ^ j) ^ (n - 1) +
          ((Int.lucas j : ℝ) + Real.goldenRatio ^ j) ^ (n - 1)) := by
  have h := fib_bernoulli_mul_sum_eq hn hj (q := 3) (by omega)
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide)] at h
  have h1 :
      ((1 : ℕ) : ℝ) * Real.goldenRatio ^ j + ((3 - 1 : ℕ) : ℝ) * Real.goldenConj ^ j =
        (Int.lucas j : ℝ) + Real.goldenConj ^ j := by
    rw [coe_intLucas_nat_eq_real j]
    norm_num
    ring
  have h2 :
      ((2 : ℕ) : ℝ) * Real.goldenRatio ^ j + ((3 - 2 : ℕ) : ℝ) * Real.goldenConj ^ j =
        (Int.lucas j : ℝ) + Real.goldenRatio ^ j := by
    rw [coe_intLucas_nat_eq_real j]
    norm_num
    ring
  rw [h1, h2] at h
  exact h

/-! ### Corollary 16: Higher derivatives in `x` -/

private lemma fib_bernoulli_descFactorial_poly_aux (n : ℕ) {j : ℕ} (m : ℕ)
    (hm : m ≤ n - 1) (a b : ℂ)
    (hpoly :
      ∀ x : ℂ,
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) * a ^ (n - k) *
              Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
          (n : ℂ) * (Int.fib j : ℂ) * (a * x + b) ^ (n - 1)) :
    ∀ x : ℂ,
      ∑ k ∈ Finset.range (n - m + 1),
          (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) * a ^ (n - k) *
            ((n - k).descFactorial m : ℂ) *
            Polynomial.aeval x (Polynomial.bernoulli (n - m - k)) =
        (n.descFactorial (m + 1) : ℂ) * (Int.fib j : ℂ) * a ^ m *
          (a * x + b) ^ (n - 1 - m) := by
  induction m with
  | zero =>
    intro x
    simpa using hpoly x
  | succ m ih =>
    intro x
    have ih_fun := ih (Nat.le_of_succ_le hm)
    let L : Polynomial ℂ :=
      ∑ k ∈ Finset.range (n - m + 1),
        Polynomial.C ((n.choose k : ℂ) * (Int.fib (j * k) : ℂ) * a ^ (n - k) *
            ((n - k).descFactorial m : ℂ)) *
          (Polynomial.bernoulli (n - m - k)).map (algebraMap ℚ ℂ)
    let R : Polynomial ℂ :=
      Polynomial.C ((n.descFactorial (m + 1) : ℂ) * (Int.fib j : ℂ) * a ^ m) *
        (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (n - 1 - m)
    have heq : L = R := by
      apply Polynomial.funext
      intro y
      simp only [L, R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_map_algebraMap, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      exact ih_fun y
    have hderiv := congrArg (fun P : Polynomial ℂ ↦ P.derivative.eval x) heq
    have hnm_succ : n - m = (n - (m + 1)) + 1 := by omega
    have hnm1_succ : n - 1 - m = (n - 1 - (m + 1)) + 1 := by omega
    have hLHS :
        L.derivative.eval x =
          ∑ k ∈ Finset.range (n - (m + 1) + 1),
            (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) * a ^ (n - k) *
              ((n - k).descFactorial (m + 1) : ℂ) *
              Polynomial.aeval x (Polynomial.bernoulli (n - (m + 1) - k)) := by
      dsimp only [L]
      rw [Polynomial.derivative_sum, hnm_succ, Finset.sum_range_succ, Nat.sub_self,
        Polynomial.bernoulli_zero, Polynomial.map_one, Polynomial.derivative_C_mul,
        Polynomial.derivative_one, mul_zero, add_zero, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n - (m + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub_eq : (n - (m + 1) + 1) - k = (n - (m + 1) - k) + 1 := by omega
      have hsub_km : n - k - m = (n - (m + 1) - k) + 1 := by omega
      rw [hsub_eq, Polynomial.derivative_C_mul, Polynomial.derivative_map,
        Polynomial.derivative_bernoulli_add_one, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_natCast, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one,
        Polynomial.eval_map_algebraMap]
      have hdesc :
          ((n - k).descFactorial m : ℂ) * (((n - (m + 1) - k : ℕ) : ℂ) + 1) =
            ((n - k).descFactorial (m + 1) : ℂ) := by
        have hnat : (n - k).descFactorial m * ((n - (m + 1) - k) + 1) =
            (n - k).descFactorial (m + 1) := by
          rw [← hsub_km, mul_comm, ← Nat.descFactorial_succ]
        exact_mod_cast hnat
      calc
        (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) * a ^ (n - k) *
            ((n - k).descFactorial m : ℂ) *
            ((((n - (m + 1) - k : ℕ) : ℂ) + 1) *
              Polynomial.aeval x (Polynomial.bernoulli (n - (m + 1) - k)))
          = (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) * a ^ (n - k) *
              (((n - k).descFactorial m : ℂ) * (((n - (m + 1) - k : ℕ) : ℂ) + 1)) *
              Polynomial.aeval x (Polynomial.bernoulli (n - (m + 1) - k)) := by ring
        _ = _ := by rw [hdesc]
    have hRHS :
        R.derivative.eval x =
          (n.descFactorial (m + 1 + 1) : ℂ) * (Int.fib j : ℂ) * a ^ (m + 1) *
            (a * x + b) ^ (n - 1 - (m + 1)) := by
      dsimp only [R]
      rw [hnm1_succ, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add, Polynomial.derivative_X, mul_one, Polynomial.derivative_C, add_zero,
        Nat.add_sub_cancel]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hfac :
          (n.descFactorial (m + 1) : ℂ) * ((n - 1 - (m + 1) + 1 : ℕ) : ℂ) =
            (n.descFactorial (m + 1 + 1) : ℂ) := by
        have hsub : n - 1 - (m + 1) + 1 = n - (m + 1) := by omega
        have hnat : n.descFactorial (m + 1) * ((n - 1 - (m + 1)) + 1) =
            n.descFactorial (m + 1 + 1) := by
          rw [hsub, mul_comm, ← Nat.descFactorial_succ]
        exact_mod_cast hnat
      calc
        (n.descFactorial (m + 1) : ℂ) * (Int.fib j : ℂ) * a ^ m *
            (((n - 1 - (m + 1) + 1 : ℕ) : ℂ) * (a * x + b) ^ (n - 1 - (m + 1)) * a)
          = ((n.descFactorial (m + 1) : ℂ) * ((n - 1 - (m + 1) + 1 : ℕ) : ℂ)) *
              (Int.fib j : ℂ) * (a ^ m * a) * (a * x + b) ^ (n - 1 - (m + 1)) := by ring
        _ = _ := by rw [hfac, ← pow_succ]
    rw [hLHS, hRHS] at hderiv
    exact hderiv

/-- First $m$-fold differentiated Fibonacci–Bernoulli identity: for integers $n \ge 1$, $j \ge 1$,
$0 \le m \le n - 1$, and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^{n-m} \binom{n}{k} F_{j k} (\sqrt{5} F_j)^{n-k} (n - k)_m B_{n - m - k}(x)
  = (n)_{m + 1} F_j (\sqrt{5} F_j)^m \bigl((\sqrt{5} x + \psi) F_j + F_{j-1}\bigr)^{n - 1 - m}.
$$ -/
theorem fib_bernoulli_descFactorial_sum_eq {n j m : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hm : m ≤ n - 1) (x : ℂ) :
    ∑ k ∈ Finset.range (n - m + 1),
        (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
          ((√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) * ((n - k).descFactorial m : ℂ) *
          Polynomial.aeval x (Polynomial.bernoulli (n - m - k)) =
      (n.descFactorial (m + 1) : ℂ) * (Int.fib j : ℂ) *
        ((√5 : ℂ) * (Int.fib j : ℂ)) ^ m *
        (((√5 : ℂ) * x + (Real.goldenConj : ℂ)) * (Int.fib j : ℂ) +
          (Int.fib (j - 1) : ℂ)) ^ (n - 1 - m) := by
  have h := fib_bernoulli_descFactorial_poly_aux n m hm ((√5 : ℂ) * (Int.fib j : ℂ))
    ((Real.goldenConj : ℂ) * (Int.fib j : ℂ) + (Int.fib (j - 1) : ℂ)) (fun y ↦ by
      have hy := fib_bernoulli_sum_eq_of_one_le hn hj y
      convert hy using 2
      ring) x
  convert h using 2
  ring

/-- Second $m$-fold differentiated Fibonacci–Bernoulli identity: for integers $n \ge 1$, $j \ge 1$,
$0 \le m \le n - 1$, and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^{n-m} \binom{n}{k} F_{j k} (-\sqrt{5} F_j)^{n-k} (n - k)_m B_{n - m - k}(x)
  = (n)_{m + 1} F_j (-\sqrt{5} F_j)^m \bigl((\varphi - \sqrt{5} x) F_j + F_{j-1}\bigr)^{n - 1 - m}.
$$ -/
theorem fib_neg_bernoulli_descFactorial_sum_eq {n j m : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hm : m ≤ n - 1) (x : ℂ) :
    ∑ k ∈ Finset.range (n - m + 1),
        (n.choose k : ℂ) * (Int.fib (j * k) : ℂ) *
          (-(√5 : ℂ) * (Int.fib j : ℂ)) ^ (n - k) * ((n - k).descFactorial m : ℂ) *
          Polynomial.aeval x (Polynomial.bernoulli (n - m - k)) =
      (n.descFactorial (m + 1) : ℂ) * (Int.fib j : ℂ) *
        (-(√5 : ℂ) * (Int.fib j : ℂ)) ^ m *
        (((Real.goldenRatio : ℂ) - (√5 : ℂ) * x) * (Int.fib j : ℂ) +
          (Int.fib (j - 1) : ℂ)) ^ (n - 1 - m) := by
  have h := fib_bernoulli_descFactorial_poly_aux n m hm (-(√5 : ℂ) * (Int.fib j : ℂ))
    ((Real.goldenRatio : ℂ) * (Int.fib j : ℂ) + (Int.fib (j - 1) : ℂ)) (fun y ↦ by
      have hy := fib_neg_bernoulli_sum_eq_of_one_le hn hj y
      convert hy using 2
      ring) x
  convert h using 2
  ring

/-! ### Faulhaber integral and Corollary 17 -/

/-- Faulhaber's integral formula for Bernoulli polynomials: for all $n, N \in \mathbb{N}$ (with
$0^0 = 1$),
$$
  \int_0^{N + 1} B_n(x)\,\mathrm{d}x = \sum_{s=0}^N s^n.
$$ -/
theorem integral_bernoulli_range (n N : ℕ) :
    ∫ x in (0 : ℝ)..(N + 1 : ℝ), Polynomial.aeval x (Polynomial.bernoulli n) =
      ∑ s ∈ Finset.range (N + 1), (s : ℝ) ^ n := by
  have hftc := bernoulliFun_eq_integral n 0 (N + 1 : ℝ)
  have hint :
      ∫ t in (0 : ℝ)..(N + 1 : ℝ), ((n + 1 : ℕ) : ℝ) * bernoulliFun n t =
        ((n + 1 : ℕ) : ℝ) *
          ∫ t in (0 : ℝ)..(N + 1 : ℝ), Polynomial.aeval t (Polynomial.bernoulli n) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [bernoulliFun_eq_aeval]
  have hdiff := Polynomial.aeval_bernoulli_add_natCast_sub (N + 1) (n + 1) (0 : ℝ)
  simp only [zero_add, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hdiff
  rw [hint] at hftc
  simp only [bernoulliFun_eq_aeval, Nat.cast_add, Nat.cast_one] at hftc
  have hmul : ((n : ℝ) + 1) *
        ∫ t in (0 : ℝ)..(N + 1 : ℝ), Polynomial.aeval t (Polynomial.bernoulli n) =
      ((n : ℝ) + 1) * ∑ s ∈ Finset.range (N + 1), (s : ℝ) ^ n := by
    linear_combination -hftc + hdiff
  exact mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0) hmul

private lemma integral_linear_pow {a b : ℝ} (ha : a ≠ 0) (m : ℕ) (u : ℝ) :
    ∫ x in (0 : ℝ)..u, ((m + 1 : ℕ) : ℝ) * (a * x + b) ^ m =
      ((a * u + b) ^ (m + 1) - b ^ (m + 1)) / a := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun t ↦ (a * t + b) ^ (m + 1) / a) (((m + 1 : ℕ) : ℝ) * (a * x + b) ^ m) x := by
    intro x _
    have hinner : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    have hpow := (hinner.pow (m + 1)).div_const a
    convert hpow using 1
    rw [Nat.add_sub_cancel]
    field_simp [ha]
  have hint : IntervalIntegrable (fun x ↦ ((m + 1 : ℕ) : ℝ) * (a * x + b) ^ m)
      MeasureTheory.volume 0 u := Continuous.intervalIntegrable (by fun_prop) 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, zero_add, sub_div]

/-- First telescoping arithmetic-progression golden-power sum identity: for all
$n, N \in \mathbb{N}$ and $j \ge 1$,
$$
  \sum_{s=0}^N \Bigl(\bigl(\varphi^j + \sqrt{5} F_j s\bigr)^n -
    \bigl(\psi^j + \sqrt{5} F_j s\bigr)^n\Bigr)
  = \bigl(\sqrt{5} F_j N + \varphi^j\bigr)^n - \psi^{j n}.
$$ -/
theorem sum_goldenRatio_add_sqrt_five_fib_pow_sub (n N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ s ∈ Finset.range (N + 1),
        ((Real.goldenRatio ^ j + √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ n -
          (Real.goldenConj ^ j + √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ n) =
      (√5 * (Int.fib j : ℝ) * (N : ℝ) + Real.goldenRatio ^ j) ^ n -
        Real.goldenConj ^ (j * n) := by
  cases n with
  | zero => simp
  | succ m =>
    have hfpos : 0 < Nat.fib j := Nat.fib_pos.mpr hj
    have hf_ne : (Int.fib j : ℝ) ≠ 0 := by
      rw [Int.fib_natCast, Int.cast_natCast]
      exact Nat.cast_ne_zero.mpr hfpos.ne'
    have hsqrt_ne : √(5 : ℝ) ≠ 0 := sqrt_five_real_ne_zero
    have ha_ne : √5 * (Int.fib j : ℝ) ≠ 0 := mul_ne_zero hsqrt_ne hf_ne
    have hthm : ∀ x : ℝ,
        ∑ k ∈ Finset.range (m + 1 + 1),
            ((m + 1).choose k : ℝ) * (Int.fib (j * k) : ℝ) * (√5 * (Int.fib j : ℝ)) ^ (m + 1 - k) *
              Polynomial.aeval x (Polynomial.bernoulli (m + 1 - k)) =
          (Int.fib j : ℝ) * (((m + 1 : ℕ) : ℝ) *
            ((√5 * (Int.fib j : ℝ)) * x + Real.goldenConj ^ j) ^ m) := by
      intro x
      have h := fib_bernoulli_sum_real_eq (m + 1) hj x
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      rw [hexp, zpow_natCast] at h
      rw [h, goldenConj_pow_eq_real hj]
      ring
    have hint_eq :
        ∫ x in (0 : ℝ)..(N + 1 : ℝ),
            ∑ k ∈ Finset.range (m + 1 + 1),
              ((m + 1).choose k : ℝ) * (Int.fib (j * k) : ℝ) *
                (√5 * (Int.fib j : ℝ)) ^ (m + 1 - k) *
                Polynomial.aeval x (Polynomial.bernoulli (m + 1 - k)) =
          ∫ x in (0 : ℝ)..(N + 1 : ℝ),
            (Int.fib j : ℝ) * (((m + 1 : ℕ) : ℝ) *
              ((√5 * (Int.fib j : ℝ)) * x + Real.goldenConj ^ j) ^ m) :=
      intervalIntegral.integral_congr fun x _ ↦ hthm x
    have hint_LHS :
        ∫ x in (0 : ℝ)..(N + 1 : ℝ),
            ∑ k ∈ Finset.range (m + 1 + 1),
              ((m + 1).choose k : ℝ) * (Int.fib (j * k) : ℝ) *
                (√5 * (Int.fib j : ℝ)) ^ (m + 1 - k) *
                Polynomial.aeval x (Polynomial.bernoulli (m + 1 - k)) =
          (∑ s ∈ Finset.range (N + 1),
            ((Real.goldenRatio ^ j + √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ (m + 1) -
              (Real.goldenConj ^ j + √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ (m + 1))) / √5 := by
      rw [intervalIntegral.integral_finsetSum (fun k _ ↦
        Continuous.intervalIntegrable (by fun_prop) 0 (N + 1 : ℝ))]
      have hterm : ∀ k ∈ Finset.range (m + 1 + 1),
          ∫ x in (0 : ℝ)..(N + 1 : ℝ),
            ((m + 1).choose k : ℝ) * (Int.fib (j * k) : ℝ) *
              (√5 * (Int.fib j : ℝ)) ^ (m + 1 - k) *
              Polynomial.aeval x (Polynomial.bernoulli (m + 1 - k)) =
            ((m + 1).choose k : ℝ) * (Int.fib (j * k) : ℝ) *
              (√5 * (Int.fib j : ℝ)) ^ (m + 1 - k) *
              ∑ s ∈ Finset.range (N + 1), (s : ℝ) ^ (m + 1 - k) := fun k _ ↦ by
        rw [intervalIntegral.integral_const_mul, integral_bernoulli_range]
      rw [Finset.sum_congr rfl hterm]
      have hswap :
          ∑ k ∈ Finset.range (m + 1 + 1),
              ((m + 1).choose k : ℝ) * (Int.fib (j * k) : ℝ) *
                (√5 * (Int.fib j : ℝ)) ^ (m + 1 - k) *
                ∑ s ∈ Finset.range (N + 1), (s : ℝ) ^ (m + 1 - k) =
            ∑ s ∈ Finset.range (N + 1),
              ∑ k ∈ Finset.range (m + 1 + 1),
                ((m + 1).choose k : ℝ) * (Int.fib (j * k) : ℝ) *
                  (√5 * (Int.fib j : ℝ) * (s : ℝ)) ^ (m + 1 - k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow]
        ring
      rw [hswap, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hbin :
          ∑ k ∈ Finset.range (m + 1 + 1),
              ((m + 1).choose k : ℝ) * (Int.fib (j * k) : ℝ) *
                (√5 * (Int.fib j : ℝ) * (s : ℝ)) ^ (m + 1 - k) =
            ((∑ k ∈ Finset.range (m + 1 + 1),
                (Real.goldenRatio ^ j) ^ k * (√5 * (Int.fib j : ℝ) * (s : ℝ)) ^ (m + 1 - k) *
                  ((m + 1).choose k : ℝ)) -
              ∑ k ∈ Finset.range (m + 1 + 1),
                (Real.goldenConj ^ j) ^ k * (√5 * (Int.fib j : ℝ) * (s : ℝ)) ^ (m + 1 - k) *
                  ((m + 1).choose k : ℝ)) / √5 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hF : (Int.fib (j * k) : ℝ) =
            ((Real.goldenRatio ^ j) ^ k - (Real.goldenConj ^ j) ^ k) / √5 := by
          rw [show (j : ℤ) * (k : ℤ) = ((j * k : ℕ) : ℤ) by push_cast; rfl,
            Int.fib_natCast, Int.cast_natCast, Real.coe_fib_eq, pow_mul, pow_mul]
        rw [hF]
        ring
      rw [hbin, ← add_pow, ← add_pow]
    have hint_RHS :
        ∫ x in (0 : ℝ)..(N + 1 : ℝ),
            (Int.fib j : ℝ) * (((m + 1 : ℕ) : ℝ) *
              ((√5 * (Int.fib j : ℝ)) * x + Real.goldenConj ^ j) ^ m) =
          ((√5 * (Int.fib j : ℝ) * (N : ℝ) + Real.goldenRatio ^ j) ^ (m + 1) -
            Real.goldenConj ^ (j * (m + 1))) / √5 := by
      rw [intervalIntegral.integral_const_mul, integral_linear_pow ha_ne m (N + 1 : ℝ)]
      have hstep : √5 * (Int.fib j : ℝ) * (N + 1 : ℝ) + Real.goldenConj ^ j =
          √5 * (Int.fib j : ℝ) * (N : ℝ) + Real.goldenRatio ^ j := by
        have hdiff := goldenRatio_pow_sub_goldenConj_pow_real hj
        linear_combination -hdiff
      rw [hstep, pow_mul]
      field_simp [hf_ne, hsqrt_ne]
    rw [hint_LHS, hint_RHS] at hint_eq
    exact (div_left_inj₀ hsqrt_ne).mp hint_eq

/-- Second telescoping arithmetic-progression golden-power sum identity: for all
$n, N \in \mathbb{N}$ and $j \ge 1$,
$$
  \sum_{s=0}^N \Bigl(\bigl(\psi^j - \sqrt{5} F_j s\bigr)^n -
    \bigl(\varphi^j - \sqrt{5} F_j s\bigr)^n\Bigr)
  = \bigl(-\sqrt{5} F_j N + \psi^j\bigr)^n - \varphi^{j n}.
$$ -/
theorem sum_goldenConj_sub_sqrt_five_fib_pow_sub (n N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ s ∈ Finset.range (N + 1),
        ((Real.goldenConj ^ j - √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ n -
          (Real.goldenRatio ^ j - √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ n) =
      (-√5 * (Int.fib j : ℝ) * (N : ℝ) + Real.goldenConj ^ j) ^ n -
        Real.goldenRatio ^ (j * n) := by
  have hstep : ∀ s : ℕ,
      Real.goldenConj ^ j - √5 * (Int.fib j : ℝ) * (s : ℝ) =
        Real.goldenRatio ^ j - √5 * (Int.fib j : ℝ) * ((s + 1 : ℕ) : ℝ) := fun s ↦ by
    have hdiff := goldenRatio_pow_sub_goldenConj_pow_real hj
    push_cast
    linear_combination -hdiff
  have hsum :
      ∑ s ∈ Finset.range (N + 1),
          ((Real.goldenConj ^ j - √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ n -
            (Real.goldenRatio ^ j - √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ n) =
        ∑ s ∈ Finset.range (N + 1),
          ((Real.goldenRatio ^ j - √5 * (Int.fib j : ℝ) * ((s + 1 : ℕ) : ℝ)) ^ n -
            (Real.goldenRatio ^ j - √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ n) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hstep s]
  rw [hsum, Finset.sum_range_sub (fun s ↦ (Real.goldenRatio ^ j -
    √5 * (Int.fib j : ℝ) * (s : ℝ)) ^ n) (N + 1)]
  simp only [Nat.cast_zero, mul_zero, sub_zero, pow_mul]
  rw [← hstep N]
  ring_nf

end Papers.arxiv_2007_14618
