module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irem Kucukoglu, "Implementation of
   computation formulas for certain classes of Apostol-type polynomials and some properties
   associated with these polynomials", arXiv:2012.09208 (v1), https://arxiv.org/abs/2012.09208v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Preliminaries on Apostol-Type, Simsek, Bernstein, and Cauchy Generating Functions

This module formalizes the definitions, formal exponential generating series, explicit formulas,
polynomial basis expansions, Bernstein polynomial connections, Cauchy numbers (Bernoulli numbers of
the second kind), and convergent real Taylor series from Section 1 of Irem Kucukoglu,
*"Implementation of computation formulas for certain classes of Apostol-type polynomials and some
properties associated with these polynomials"*, `arXiv:2012.09208v1`.

All statements are proved under standard Lean axioms, reusing Mathlib's `descPochhammer`,
`Ring.choose`, `PowerSeries.binomialSeries`, and `bernsteinPolynomial` / `bernstein`, together with
`Nat.signedStirlingFirst`, `PowerSeries.stirlingFirstPow`, `daeheeNumber`, and `PowerSeries.daehee`
from `PaperLib`.

## Main declarations

- `Papers.arxiv_2012_09208.descPochhammer_eval_eq_sum_signedStirlingFirst`,
  `Papers.arxiv_2012_09208.chu_vandermonde`: falling Pochhammer Stirling expansion and real
  Chu--Vandermonde identity.
- `Papers.arxiv_2012_09208.simsekNumSeries`, `Papers.arxiv_2012_09208.simsekSeries`,
  `Papers.arxiv_2012_09208.simsekNumber`, `Papers.arxiv_2012_09208.simsekPolyFun`,
  `Papers.arxiv_2012_09208.simsekPoly`, `Papers.arxiv_2012_09208.simsekNumber_eq`,
  `Papers.arxiv_2012_09208.simsekPolyFun_eq_sum`,
  `Papers.arxiv_2012_09208.hasSum_simsekNumber_div_factorial`,
  `Papers.arxiv_2012_09208.hasSum_simsekPolyFun_div_factorial`: Simsek numbers $Y_n(\lambda)$ and
  polynomials $Y_n(x; \lambda)$, functional equations, explicit formulas, and real Taylor series.
- `Papers.arxiv_2012_09208.negHigherSimsekNumSeries`,
  `Papers.arxiv_2012_09208.negHigherSimsekSeries`,
  `Papers.arxiv_2012_09208.negHigherSimsekNumber`,
  `Papers.arxiv_2012_09208.negHigherSimsekPolyFun`,
  `Papers.arxiv_2012_09208.negHigherSimsekPoly`,
  `Papers.arxiv_2012_09208.negHigherSimsekNumber_eq`,
  `Papers.arxiv_2012_09208.negHigherSimsekPolyFun_eq_sum`,
  `Papers.arxiv_2012_09208.hasSum_bernsteinPolynomial_div_factorial`,
  `Papers.arxiv_2012_09208.negHigherSimsekNumber_eq_bernsteinPolynomial`,
  `Papers.arxiv_2012_09208.negHigherSimsekNumber_eq_bernstein`: negative higher-order Simsek
  numbers $Y_n^{(-k)}(\lambda)$, polynomials $Q_n(x; \lambda, k)$, and Bernstein relations.
- `Papers.arxiv_2012_09208.cauchyNumber`, `Papers.arxiv_2012_09208.cauchySeries`,
  `Papers.arxiv_2012_09208.cauchyNumber_eq_sum_signedStirlingFirst`,
  `Papers.arxiv_2012_09208.cauchySeries_mul_daehee`,
  `Papers.arxiv_2012_09208.log_mul_cauchySeries`,
  `Papers.arxiv_2012_09208.hasSum_cauchyNumber_div_factorial`: Cauchy numbers $b_n(0)$, Stirling
  formula, formal inverse identity with `PowerSeries.daehee`, and real series $t / \log(t + 1)$.
- `Papers.arxiv_2012_09208.apostolDaeheeNumSeries`,
  `Papers.arxiv_2012_09208.apostolDaeheeSeries`,
  `Papers.arxiv_2012_09208.apostolDaeheeNumber`,
  `Papers.arxiv_2012_09208.apostolDaeheePolyFun`,
  `Papers.arxiv_2012_09208.apostolDaeheePoly`,
  `Papers.arxiv_2012_09208.apostolDaeheeNumber_one_right`,
  `Papers.arxiv_2012_09208.mul_apostolDaeheeNumSeries`,
  `Papers.arxiv_2012_09208.apostolDaeheeNumber_succ_rec`,
  `Papers.arxiv_2012_09208.apostolDaeheePolyFun_eq_sum`,
  `Papers.arxiv_2012_09208.hasSum_apostolDaeheeNumber_div_factorial`,
  `Papers.arxiv_2012_09208.hasSum_apostolDaeheePolyFun_div_factorial`: $\lambda$-Apostol--Daehee
  numbers $\mathfrak{D}_n(\lambda)$ and polynomials $\mathfrak{D}_n(x; \lambda)$ on $\lambda > 0$
  with $\mathfrak{D}_n(1) = D_n$, functional equations, recurrence, and real Taylor series.

## Source correspondence

Source file: `Arxiv2020Kucukoglu.tex` (`arXiv:2012.09208v1`,
Section 1, lines 112--340):

- ,  (Eqs. (1.1)--(1.2), lines 115--138):
  `apostolDaeheeNumSeries`, `apostolDaeheeSeries`, `apostolDaeheeNumber`, `apostolDaeheePolyFun`,
  `apostolDaeheePoly`, `apostolDaeheeNumber_one_right`, `mul_apostolDaeheeNumSeries`,
  `mul_apostolDaeheeSeries`, `apostolDaeheeNumber_succ_rec`, `apostolDaeheePolyFun_eq_sum`,
  `apostolDaeheeNumber_zero`, `apostolDaeheeNumber_one`, `apostolDaeheeNumber_two`,
  `apostolDaeheeNumber_three`, `hasSum_apostolDaeheeNumber_div_factorial`,
  `hasSum_apostolDaeheePolyFun_div_factorial`.
- , , ,  (Eqs. (1.3)--(1.6),
  lines 140--189): `simsekNumSeries`, `simsekSeries`, `simsekNumber`, `simsekPolyFun`, `simsekPoly`,
  `mul_simsekNumSeries`, `mul_simsekSeries`, `simsekNumber_eq`, `simsekNumber_zero`,
  `simsekNumber_one`, `simsekNumber_two`, `simsekNumber_three`, `simsekNumber_four`,
  `simsekPolyFun_eq_sum`, `simsekPolyFun_zero`, `simsekPolyFun_one`, `simsekPolyFun_two`,
  `simsekPolyFun_three`, `hasSum_simsekNumber_div_factorial`,
  `hasSum_simsekPolyFun_div_factorial`.
- -- (Eqs. (1.7)--(1.13), lines 191--270):
  `negHigherSimsekNumSeries`, `negHigherSimsekSeries`, `negHigherSimsekNumber`,
  `negHigherSimsekPolyFun`, `negHigherSimsekPoly`, `negHigherSimsekNumber_eq`,
  `negHigherSimsekNumber_zero_left`, `negHigherSimsekNumber_one_left`,
  `negHigherSimsekNumber_two_left`, `negHigherSimsekNumber_self`,
  `negHigherSimsekNumber_eq_zero_of_lt`, `negHigherSimsekPolyFun_eq_sum`,
  `negHigherSimsekPolyFun_zero`, `negHigherSimsekPolyFun_one`, `negHigherSimsekPolyFun_two`,
  `negHigherSimsekPolyFun_two_printed_counterexample`,
  `hasSum_negHigherSimsekNumber_div_factorial`, `hasSum_negHigherSimsekPolyFun_div_factorial`,
  `hasSum_bernsteinPolynomial_div_factorial`, `hasSum_bernstein_div_factorial`,
  `negHigherSimsekNumber_eq_bernsteinPolynomial`, `negHigherSimsekNumber_eq_bernstein`.
- , , , ,
   (Eqs. (1.14)--(1.15), (1.19)--(1.21)):
  `descPochhammer_eval_eq_sum_signedStirlingFirst`, `chu_vandermonde`, together with imported
  `PowerSeries.stirlingFirstPow`, `Real.hasSum_signedStirlingFirst_div_factorial`, `daeheeNumber`,
  `PowerSeries.daehee`, and `Real.hasSum_daeheeNumber_div_factorial`.
- , ,
  (Eqs. (1.16)--(1.18), lines 291--309): `cauchyNumber`, `cauchyNumber_zero`, `cauchyNumber_one`,
  `cauchyNumber_eq_sum_signedStirlingFirst`, `cauchySeries`, `cauchySeries_mul_daehee`,
  `log_mul_cauchySeries`, `hasSum_cauchyNumber_div_factorial`.

## Formalization Notes

- Section 1, unnumbered displayed formula for $Q_2(x; \lambda, k)$ (`arXiv:2012.09208v1`,
  lines 244--248): the constant term is printed with exponent $k - 1$ as
  $2^{-k} k (k - 1) \lambda^4 (\lambda - 1)^{k - 1}$, whereas Eq.
  and Eq.  give
  $Y_2^{(-k)}(\lambda) = 2^{-k} k (k - 1) \lambda^4 (\lambda - 1)^{k - 2}$ for $k \ge 2$. The sharp
  identity is proved in `negHigherSimsekPolyFun_two`, and the concrete counterexample at
  $(x, \lambda, k) = (0, 3, 2)$ ($81 / 2 \neq 81$) is proved in
  `negHigherSimsekPolyFun_two_printed_counterexample`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Topology unitInterval

namespace Papers.arxiv_2012_09208

/-! ### 1. Pochhammer, Stirling, and Chu--Vandermonde bridges -/

/-- Monomial expansion $(x)_n = \sum_{k=0}^{n} S_1(n, k)\, x^k$ of the falling Pochhammer
polynomial evaluated at $x \in \mathbb{R}$. -/
theorem descPochhammer_eval_eq_sum_signedStirlingFirst (n : ℕ) (x : ℝ) :
    (descPochhammer ℝ n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℝ) * x ^ k := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (descPochhammer_eq_sum_C_signedStirlingFirst ℝ n)

private lemma eval_descPochhammer_eq_factorial_mul_choose (x : ℝ) (n : ℕ) :
    (descPochhammer ℝ n).eval x = (n.factorial : ℝ) * Ring.choose x n := by
  have h := PowerSeries.factorial_mul_coeff_binomialSeries x n
  rwa [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, eq_comm] at h

/-- Real Chu--Vandermonde identity
$\binom{x + y}{n} = \frac{1}{n!} \sum_{k=0}^{n} \binom{n}{k} (x)_k (y)_{n - k}$. -/
theorem chu_vandermonde (x y : ℝ) (n : ℕ) :
    Ring.choose (x + y) n =
      (n.factorial : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (descPochhammer ℝ k).eval x *
            (descPochhammer ℝ (n - k)).eval y := by
  have hdeg := degenerateDescFactorial_add (1 : ℝ) x y n
  simp only [degenerateDescFactorial_one_left] at hdeg
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hdeg, eval_descPochhammer_eq_factorial_mul_choose, inv_mul_cancel_left₀ hn]

/-! ### Private convolution and analytic helpers -/

private lemma eball_mem_of_abs_lt {w r : ℝ} (hw : |w| < r) :
    w ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal r) := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg w) hw
  rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff hr]

private lemma hasSum_inv_sub_linear {lam t : ℝ} (hlam : lam ≠ 1) (ht : |lam ^ 2 * t| < |lam - 1|) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (1 / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n * t ^ n)
      (1 / (lam * (1 + lam * t) - 1)) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hratio : |-(lam ^ 2 / (lam - 1) * t)| < 1 := by
    rw [abs_neg, show lam ^ 2 / (lam - 1) * t = (lam ^ 2 * t) / (lam - 1) by ring, abs_div,
      div_lt_one (abs_pos.mpr hsub)]
    exact ht
  have hgeom := (hasSum_geometric_of_abs_lt_one hratio).mul_left (1 / (lam - 1))
  have hval : 1 / (lam - 1) * (1 - -(lam ^ 2 / (lam - 1) * t))⁻¹ =
      1 / (lam * (1 + lam * t) - 1) := by
    have hden : 1 - -(lam ^ 2 / (lam - 1) * t) =
        (lam * (1 + lam * t) - 1) / (lam - 1) := by field_simp [hsub]; ring
    rw [hden, inv_div]
    field_simp [hsub]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [show -(lam ^ 2 / (lam - 1) * t) = (-1 : ℝ) * (lam ^ 2 / (lam - 1)) * t by ring,
    mul_pow, mul_pow]
  ring

private lemma factorial_mul_coeff_mul_rescale_binomialSeries (f : PowerSeries ℝ)
    (n : ℕ) (lam x : ℝ) :
    (n.factorial : ℝ) *
        PowerSeries.coeff n (f * PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x)) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j.factorial : ℝ) * PowerSeries.coeff j f) *
          lam ^ (n - j) * (descPochhammer ℝ (n - j)).eval x := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n.factorial : ℝ) =
      (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjn).symm
  rw [PowerSeries.coeff_rescale, ← PowerSeries.factorial_mul_coeff_binomialSeries x (n - j), hch]
  ring

private lemma summable_norm_choose_mul_pow (x : ℝ) {w : ℝ} (hw : |w| < 1) :
    Summable (fun n : ℕ ↦ ‖Ring.choose x n * w ^ n‖) := by
  have hmem : w ∈ Metric.eball (0 : ℝ) 1 := by simpa using eball_mem_of_abs_lt hw
  have hf := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := x)
  have hs : Summable (fun n : ℕ ↦ ‖(binomialSeries ℝ x n) fun _ ↦ w‖) :=
    (binomialSeries ℝ x).summable_norm_apply (Metric.eball_subset_eball hf.r_le hmem)
  refine hs.congr fun n ↦ ?_
  congr 1
  simp [_root_.binomialSeries]
  ring

private lemma summable_norm_inv_sub_linear {lam t : ℝ} (hlam : lam ≠ 1)
    (ht : |lam ^ 2 * t| < |lam - 1|) :
    Summable (fun n : ℕ ↦
      ‖(-1 : ℝ) ^ n * (1 / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n * t ^ n‖) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hratio : |lam ^ 2 / (lam - 1) * t| < 1 := by
    rw [show lam ^ 2 / (lam - 1) * t = (lam ^ 2 * t) / (lam - 1) by ring, abs_div,
      div_lt_one (abs_pos.mpr hsub)]
    exact ht
  have hs := (summable_geometric_of_lt_one (abs_nonneg _) hratio).mul_left ‖1 / (lam - 1)‖
  refine hs.congr fun n ↦ ?_
  have hrearr : (-1 : ℝ) ^ n * (1 / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n * t ^ n =
      (-1 : ℝ) ^ n * ((1 / (lam - 1)) * (lam ^ 2 / (lam - 1) * t) ^ n) := by
    rw [mul_pow]; ring
  rw [hrearr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_pow,
    Real.norm_eq_abs (lam ^ 2 / (lam - 1) * t)]

private lemma hasSum_binomial_convolution (a : ℕ → ℝ) (x : ℝ) {S lam t : ℝ}
    (ha_sum : HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) S)
    (ha_norm : Summable (fun n : ℕ ↦ ‖a n * (t ^ n / (n.factorial : ℝ))‖))
    (hlt : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * a j * lam ^ (n - j) * (descPochhammer ℝ (n - j)).eval x) *
          (t ^ n / (n.factorial : ℝ)))
      (S * (1 + lam * t) ^ x) := by
  have hg_sum := Real.hasSum_choose_mul_pow x hlt
  have hprod := hasSum_sum_range_mul_of_summable_norm ha_norm (summable_norm_choose_mul_pow x hlt)
  rw [ha_sum.tsum_eq, hg_sum.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hpow : t ^ n = t ^ j * t ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hjn]
  rw [eval_descPochhammer_eq_factorial_mul_choose, mul_pow, hpow]
  symm
  apply mul_right_cancel₀ hnf
  apply mul_right_cancel₀ hjf
  calc
    a j * (t ^ j / (j.factorial : ℝ)) * (Ring.choose x (n - j) * (lam ^ (n - j) * t ^ (n - j))) *
        (n.factorial : ℝ) * (j.factorial : ℝ)
        = (t ^ j / (j.factorial : ℝ) * (j.factorial : ℝ)) * a j * Ring.choose x (n - j) *
            lam ^ (n - j) * t ^ (n - j) * (n.factorial : ℝ) := by ring
    _ = a j * Ring.choose x (n - j) * lam ^ (n - j) * t ^ j * t ^ (n - j) *
          ((n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
          rw [div_mul_cancel₀ _ hjf, hch]; ring
    _ = ((n.choose j : ℝ) * a j * lam ^ (n - j) *
          (((n - j).factorial : ℝ) * Ring.choose x (n - j))) *
          (t ^ j * t ^ (n - j) / (n.factorial : ℝ) * (n.factorial : ℝ)) *
          (j.factorial : ℝ) := by
          rw [div_mul_cancel₀ _ hnf]; ring
    _ = (n.choose j : ℝ) * a j * lam ^ (n - j) *
          (((n - j).factorial : ℝ) * Ring.choose x (n - j)) *
          (t ^ j * t ^ (n - j) / (n.factorial : ℝ)) * (n.factorial : ℝ) *
          (j.factorial : ℝ) := by ring

private lemma eval_descPochhammer_two (x : ℝ) : (descPochhammer ℝ 2).eval x = x * (x - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right]; simp

/-! ### 2. Simsek numbers and Simsek polynomials -/

/-- Formal exponential generating series
$\frac{2}{(\lambda - 1) + \lambda^2 X} \in \mathbb{R}\llbracket X \rrbracket$ of the Simsek numbers
$Y_n(\lambda)$. -/
def simsekNumSeries (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.C 2 * (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X)⁻¹

/-- Definitional unfolding of `simsekNumSeries`. -/
theorem simsekNumSeries_def (lam : ℝ) :
    simsekNumSeries lam =
      PowerSeries.C 2 * (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X)⁻¹ :=
  rfl

/-- Formal exponential generating series
$\frac{2(1 + \lambda X)^x}{(\lambda - 1) + \lambda^2 X} \in \mathbb{R}\llbracket X \rrbracket$ of
the Simsek polynomials $Y_n(x; \lambda)$. -/
def simsekSeries (lam x : ℝ) : PowerSeries ℝ :=
  simsekNumSeries lam * PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x)

/-- Definitional unfolding of `simsekSeries`. -/
theorem simsekSeries_def (lam x : ℝ) :
    simsekSeries lam x =
      simsekNumSeries lam * PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) := rfl

/-- The $n$-th Simsek number $Y_n(\lambda) = n!\, [X^n] F(X, \lambda) \in \mathbb{R}$. -/
def simsekNumber (n : ℕ) (lam : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (simsekNumSeries lam)

/-- Definitional unfolding of `simsekNumber`. -/
theorem simsekNumber_def (n : ℕ) (lam : ℝ) :
    simsekNumber n lam = (n.factorial : ℝ) * PowerSeries.coeff n (simsekNumSeries lam) := rfl

/-- The $n$-th Simsek polynomial function $Y_n(x; \lambda) = n!\, [X^n] F(X, x, \lambda)$. -/
def simsekPolyFun (n : ℕ) (x lam : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (simsekSeries lam x)

/-- Definitional unfolding of `simsekPolyFun`. -/
theorem simsekPolyFun_def (n : ℕ) (x lam : ℝ) :
    simsekPolyFun n x lam = (n.factorial : ℝ) * PowerSeries.coeff n (simsekSeries lam x) := rfl

/-- The $n$-th Simsek polynomial $Y_n(X; \lambda) \in \mathbb{R}[X]$. -/
def simsekPoly (n : ℕ) (lam : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℝ) * simsekNumber j lam * lam ^ (n - j)) *
      descPochhammer ℝ (n - j)

/-- Definitional unfolding of `simsekPoly`. -/
theorem simsekPoly_def (n : ℕ) (lam : ℝ) :
    simsekPoly n lam =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : ℝ) * simsekNumber j lam * lam ^ (n - j)) *
          descPochhammer ℝ (n - j) := rfl

private lemma constantCoeff_linear_simsek {lam : ℝ} (hlam : lam ≠ 1) :
    PowerSeries.constantCoeff
      (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X) ≠ 0 := by
  simp [sub_ne_zero.mpr hlam]

/-- Formal functional equation $((\lambda - 1) + \lambda^2 X)\, F(X, \lambda) = 2$ for
$\lambda \neq 1$. -/
theorem mul_simsekNumSeries {lam : ℝ} (hlam : lam ≠ 1) :
    (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X) *
      simsekNumSeries lam = PowerSeries.C 2 := by
  rw [simsekNumSeries_def, mul_left_comm,
    PowerSeries.mul_inv_cancel _ (constantCoeff_linear_simsek hlam), mul_one]

/-- Formal functional equation
$((\lambda - 1) + \lambda^2 X)\, F(X, x, \lambda) = 2 (1 + \lambda X)^x$ for $\lambda \neq 1$. -/
theorem mul_simsekSeries {lam : ℝ} (hlam : lam ≠ 1) (x : ℝ) :
    (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X) *
      simsekSeries lam x =
      PowerSeries.C 2 * PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) := by
  rw [simsekSeries_def, ← mul_assoc, mul_simsekNumSeries hlam]

private lemma coeff_inv_linear_simsek {lam : ℝ} (hlam : lam ≠ 1) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X)⁻¹ =
      (-1 : ℝ) ^ n * (1 / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  let g : PowerSeries ℝ :=
    PowerSeries.mk fun m ↦ (-1 : ℝ) ^ m * (1 / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ m
  have hinv : (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X)⁻¹ = g := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (constantCoeff_linear_simsek hlam)]
    ext m
    cases m with
    | zero => simp [g, hsub]
    | succ m =>
      rw [mul_add, map_add, mul_comm _ (PowerSeries.C (lam - 1)), PowerSeries.coeff_C_mul,
        ← mul_assoc g, mul_comm g, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X]
      simp only [g, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      rw [pow_succ (-1 : ℝ), pow_succ (lam ^ 2 / (lam - 1))]
      field_simp [hsub]; ring
  rw [hinv]; simp [g]

/-- Closed-form evaluation
$Y_n(\lambda) = 2 (-1)^n \frac{n!}{\lambda - 1} \left(\frac{\lambda^2}{\lambda - 1}\right)^n$ for
$\lambda \neq 1$. -/
theorem simsekNumber_eq {lam : ℝ} (hlam : lam ≠ 1) (n : ℕ) :
    simsekNumber n lam =
      2 * (-1 : ℝ) ^ n * ((n.factorial : ℝ) / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n := by
  rw [simsekNumber_def, simsekNumSeries_def, PowerSeries.coeff_C_mul,
    coeff_inv_linear_simsek hlam]
  ring

/-- Base value $Y_0(\lambda) = \frac{2}{\lambda - 1}$ for $\lambda \neq 1$. -/
theorem simsekNumber_zero {lam : ℝ} (hlam : lam ≠ 1) :
    simsekNumber 0 lam = 2 / (lam - 1) := by
  rw [simsekNumber_eq hlam 0]; simp [div_eq_mul_inv]

/-- Degree-$1$ value $Y_1(\lambda) = -\frac{2 \lambda^2}{(\lambda - 1)^2}$ for $\lambda \neq 1$. -/
theorem simsekNumber_one {lam : ℝ} (hlam : lam ≠ 1) :
    simsekNumber 1 lam = -(2 * lam ^ 2 / (lam - 1) ^ 2) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [simsekNumber_eq hlam 1]; simp; field_simp [hsub]

/-- Degree-$2$ value $Y_2(\lambda) = \frac{4 \lambda^4}{(\lambda - 1)^3}$ for $\lambda \neq 1$. -/
theorem simsekNumber_two {lam : ℝ} (hlam : lam ≠ 1) :
    simsekNumber 2 lam = 4 * lam ^ 4 / (lam - 1) ^ 3 := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [simsekNumber_eq hlam 2]; norm_num [Nat.factorial]; field_simp [hsub]; ring

/-- Degree-$3$ value $Y_3(\lambda) = -\frac{12 \lambda^6}{(\lambda - 1)^4}$ for
$\lambda \neq 1$. -/
theorem simsekNumber_three {lam : ℝ} (hlam : lam ≠ 1) :
    simsekNumber 3 lam = -(12 * lam ^ 6 / (lam - 1) ^ 4) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [simsekNumber_eq hlam 3]; norm_num [Nat.factorial]; field_simp [hsub]; ring

/-- Degree-$4$ value $Y_4(\lambda) = \frac{48 \lambda^8}{(\lambda - 1)^5}$ for $\lambda \neq 1$. -/
theorem simsekNumber_four {lam : ℝ} (hlam : lam ≠ 1) :
    simsekNumber 4 lam = 48 * lam ^ 8 / (lam - 1) ^ 5 := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [simsekNumber_eq hlam 4]; norm_num [Nat.factorial]; field_simp [hsub]; ring

/-- Falling Pochhammer expansion
$Y_n(x; \lambda) = \sum_{j=0}^{n} \binom{n}{j} Y_j(\lambda) \lambda^{n - j} (x)_{n - j}$. -/
theorem simsekPolyFun_eq_sum (n : ℕ) (x lam : ℝ) :
    simsekPolyFun n x lam =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * simsekNumber j lam * lam ^ (n - j) *
          (descPochhammer ℝ (n - j)).eval x := by
  rw [simsekPolyFun_def, simsekSeries_def, factorial_mul_coeff_mul_rescale_binomialSeries]; rfl

/-- Evaluating `simsekPoly n lam` at $x$ recovers `simsekPolyFun n x lam`. -/
@[simp, grind =]
theorem eval_simsekPoly (n : ℕ) (lam x : ℝ) :
    (simsekPoly n lam).eval x = simsekPolyFun n x lam := by
  rw [simsekPoly_def, simsekPolyFun_eq_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Evaluating the Simsek polynomial at $x = 0$ recovers $Y_n(\lambda)$. -/
@[simp, grind =]
theorem simsekPolyFun_zero_left (n : ℕ) (lam : ℝ) :
    simsekPolyFun n 0 lam = simsekNumber n lam := by
  rw [simsekPolyFun_def, simsekSeries_def, PowerSeries.binomialSeries_zero, map_one, mul_one,
    simsekNumber_def]

/-- Degree-$0$ Simsek polynomial $Y_0(x; \lambda) = \frac{2}{\lambda - 1}$ for $\lambda \neq 1$. -/
theorem simsekPolyFun_zero (x : ℝ) {lam : ℝ} (hlam : lam ≠ 1) :
    simsekPolyFun 0 x lam = 2 / (lam - 1) := by
  rw [simsekPolyFun_eq_sum, Finset.sum_range_one]; simp [simsekNumber_zero hlam]

/-- Degree-$1$ Simsek polynomial
$Y_1(x; \lambda) = \frac{2\lambda}{\lambda - 1} x - \frac{2\lambda^2}{(\lambda - 1)^2}$ for
$\lambda \neq 1$. -/
theorem simsekPolyFun_one (x : ℝ) {lam : ℝ} (hlam : lam ≠ 1) :
    simsekPolyFun 1 x lam = 2 * lam / (lam - 1) * x - 2 * lam ^ 2 / (lam - 1) ^ 2 := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [simsekPolyFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_one,
    descPochhammer_one, Polynomial.eval_X, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    descPochhammer_zero, Polynomial.eval_one, simsekNumber_zero hlam, simsekNumber_one hlam]
  field_simp [hsub]; ring

/-- Degree-$2$ Simsek polynomial formula for $Y_2(x; \lambda)$ when $\lambda \neq 1$. -/
theorem simsekPolyFun_two (x : ℝ) {lam : ℝ} (hlam : lam ≠ 1) :
    simsekPolyFun 2 x lam =
      2 * lam ^ 2 / (lam - 1) * x ^ 2 -
        (6 * lam ^ 3 - 2 * lam ^ 2) / (lam - 1) ^ 2 * x +
        4 * lam ^ 4 / (lam - 1) ^ 3 := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [simsekPolyFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [simsekNumber_zero hlam, simsekNumber_one hlam, simsekNumber_two hlam, eval_descPochhammer_two]
  norm_num [Nat.choose, descPochhammer_one, descPochhammer_zero]
  field_simp [hsub]; ring

/-- Degree-$3$ Simsek polynomial formula for $Y_3(x; \lambda)$ when $\lambda \neq 1$. -/
theorem simsekPolyFun_three (x : ℝ) {lam : ℝ} (hlam : lam ≠ 1) :
    simsekPolyFun 3 x lam =
      2 * lam ^ 3 / (lam - 1) * x ^ 3 -
        (12 * lam ^ 4 - 6 * lam ^ 3) / (lam - 1) ^ 2 * x ^ 2 +
        (22 * lam ^ 5 - 14 * lam ^ 4 + 4 * lam ^ 3) / (lam - 1) ^ 3 * x -
        12 * lam ^ 6 / (lam - 1) ^ 4 := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hp3 : (descPochhammer ℝ 3).eval x = x * (x - 1) * (x - 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right, Polynomial.eval_mul,
      eval_descPochhammer_two]; simp
  rw [simsekPolyFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [simsekNumber_zero hlam, simsekNumber_one hlam, simsekNumber_two hlam,
    simsekNumber_three hlam, eval_descPochhammer_two, hp3]
  norm_num [Nat.choose, descPochhammer_one, descPochhammer_zero]
  field_simp [hsub]; ring

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} Y_n(\lambda) \frac{t^n}{n!} = \frac{2}{\lambda(1 + \lambda t) - 1}$ on
$|\lambda^2 t| < |\lambda - 1|$ for $\lambda \neq 1$. -/
theorem hasSum_simsekNumber_div_factorial {lam t : ℝ} (hlam : lam ≠ 1)
    (ht : |lam ^ 2 * t| < |lam - 1|) :
    HasSum (fun n : ℕ ↦ simsekNumber n lam * (t ^ n / (n.factorial : ℝ)))
      (2 / (lam * (1 + lam * t) - 1)) := by
  have hbase := (hasSum_inv_sub_linear hlam ht).mul_left 2
  rw [mul_one_div] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [simsekNumber_eq hlam n]; field_simp [hnf]

private lemma summable_norm_simsekNumber_div_factorial {lam t : ℝ} (hlam : lam ≠ 1)
    (ht : |lam ^ 2 * t| < |lam - 1|) :
    Summable (fun n : ℕ ↦ ‖simsekNumber n lam * (t ^ n / (n.factorial : ℝ))‖) := by
  have hs : Summable (fun n : ℕ ↦
      ‖(2 : ℝ)‖ * ‖(-1 : ℝ) ^ n * (1 / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n * t ^ n‖) :=
    (summable_norm_inv_sub_linear hlam ht).mul_left ‖(2 : ℝ)‖
  refine hs.congr fun n ↦ ?_
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hterm : simsekNumber n lam * (t ^ n / (n.factorial : ℝ)) =
      2 * ((-1 : ℝ) ^ n * (1 / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n * t ^ n) := by
    rw [simsekNumber_eq hlam n]; field_simp [hnf]
  rw [hterm, norm_mul (2 : ℝ)]

/-- Convergent real exponential generating series for $Y_n(x; \lambda)$ summing to
$\frac{2 (1 + \lambda t)^x}{\lambda(1 + \lambda t) - 1}$ when $|\lambda^2 t| < |\lambda - 1|$ and
$|\lambda t| < 1$ ($\lambda \neq 1$). -/
theorem hasSum_simsekPolyFun_div_factorial {lam x t : ℝ} (hlam : lam ≠ 1)
    (ht : |lam ^ 2 * t| < |lam - 1|) (hlt : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ simsekPolyFun n x lam * (t ^ n / (n.factorial : ℝ)))
      (2 * (1 + lam * t) ^ x / (lam * (1 + lam * t) - 1)) := by
  have hconv := hasSum_binomial_convolution (fun n ↦ simsekNumber n lam) x
    (hasSum_simsekNumber_div_factorial hlam ht)
    (summable_norm_simsekNumber_div_factorial hlam ht) hlt
  rw [div_mul_eq_mul_div] at hconv
  exact hconv.congr_fun fun n ↦ by rw [← simsekPolyFun_eq_sum]

/-! ### 3. Negative higher-order Simsek numbers, polynomials, and Bernstein bridges -/

/-- Formal exponential generating series
$2^{-k} ((\lambda - 1) + \lambda^2 X)^k \in \mathbb{R}\llbracket X \rrbracket$ of the negative
higher-order Simsek numbers $Y_n^{(-k)}(\lambda)$. -/
def negHigherSimsekNumSeries (k : ℕ) (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.C ((2 : ℝ) ^ (-(k : ℤ))) *
    (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X) ^ k

/-- Definitional unfolding of `negHigherSimsekNumSeries`. -/
theorem negHigherSimsekNumSeries_def (k : ℕ) (lam : ℝ) :
    negHigherSimsekNumSeries k lam =
      PowerSeries.C ((2 : ℝ) ^ (-(k : ℤ))) *
        (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X) ^ k := rfl

/-- Formal exponential generating series
$2^{-k} ((\lambda - 1) + \lambda^2 X)^k (1 + \lambda X)^x \in \mathbb{R}\llbracket X \rrbracket$
of the negative higher-order Simsek polynomials $Q_n(x; \lambda, k)$. -/
def negHigherSimsekSeries (k : ℕ) (lam x : ℝ) : PowerSeries ℝ :=
  negHigherSimsekNumSeries k lam * PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x)

/-- Definitional unfolding of `negHigherSimsekSeries`. -/
theorem negHigherSimsekSeries_def (k : ℕ) (lam x : ℝ) :
    negHigherSimsekSeries k lam x =
      negHigherSimsekNumSeries k lam * PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) :=
  rfl

/-- The negative higher-order Simsek number
$Y_n^{(-k)}(\lambda) = n!\, [X^n] \mathcal{G}_Y(X, k; \lambda) \in \mathbb{R}$. -/
def negHigherSimsekNumber (n k : ℕ) (lam : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (negHigherSimsekNumSeries k lam)

/-- Definitional unfolding of `negHigherSimsekNumber`. -/
theorem negHigherSimsekNumber_def (n k : ℕ) (lam : ℝ) :
    negHigherSimsekNumber n k lam =
      (n.factorial : ℝ) * PowerSeries.coeff n (negHigherSimsekNumSeries k lam) := rfl

/-- The negative higher-order Simsek polynomial function
$Q_n(x; \lambda, k) = n!\, [X^n] \mathcal{G}_Q(X, x, k; \lambda)$. -/
def negHigherSimsekPolyFun (n : ℕ) (x lam : ℝ) (k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (negHigherSimsekSeries k lam x)

/-- Definitional unfolding of `negHigherSimsekPolyFun`. -/
theorem negHigherSimsekPolyFun_def (n : ℕ) (x lam : ℝ) (k : ℕ) :
    negHigherSimsekPolyFun n x lam k =
      (n.factorial : ℝ) * PowerSeries.coeff n (negHigherSimsekSeries k lam x) := rfl

/-- The negative higher-order Simsek polynomial $Q_n(X; \lambda, k) \in \mathbb{R}[X]$. -/
def negHigherSimsekPoly (n k : ℕ) (lam : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℝ) * negHigherSimsekNumber j k lam * lam ^ (n - j)) *
      descPochhammer ℝ (n - j)

/-- Definitional unfolding of `negHigherSimsekPoly`. -/
theorem negHigherSimsekPoly_def (n k : ℕ) (lam : ℝ) :
    negHigherSimsekPoly n k lam =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : ℝ) * negHigherSimsekNumber j k lam * lam ^ (n - j)) *
          descPochhammer ℝ (n - j) := rfl

private lemma coeff_linear_pow (a b : ℝ) (k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.C a + PowerSeries.C b * PowerSeries.X) ^ k) =
      if n ≤ k then (k.choose n : ℝ) * b ^ n * a ^ (k - n) else 0 := by
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      PowerSeries.coeff n
          ((PowerSeries.C b * PowerSeries.X) ^ j * PowerSeries.C a ^ (k - j) *
            (k.choose j : PowerSeries ℝ)) =
        if j = n then (k.choose j : ℝ) * b ^ j * a ^ (k - j) else 0 := fun j _ ↦ by
    rw [mul_pow, ← map_pow, ← map_pow, ← map_natCast (PowerSeries.C (R := ℝ))]
    have hrearr :
        PowerSeries.C (b ^ j) * PowerSeries.X ^ j * PowerSeries.C (a ^ (k - j)) *
          PowerSeries.C (k.choose j : ℝ) =
        PowerSeries.C ((k.choose j : ℝ) * b ^ j * a ^ (k - j)) * PowerSeries.X ^ j := by
      simp only [map_mul]; ring
    rw [hrearr, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hjn : j = n
    · subst hjn; simp
    · have hnj : n ≠ j := Ne.symm hjn
      simp [hjn, hnj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range]

/-- Explicit binomial formula for $Y_n^{(-k)}(\lambda)$:
$2^{-k} n! \binom{k}{n} \lambda^{2n} (\lambda - 1)^{k - n}$ for $n \le k$, and $0$ for $n > k$. -/
theorem negHigherSimsekNumber_eq (n k : ℕ) (lam : ℝ) :
    negHigherSimsekNumber n k lam =
      if n ≤ k then
        (2 : ℝ) ^ (-(k : ℤ)) * (n.factorial : ℝ) * (k.choose n : ℝ) *
          lam ^ (2 * n) * (lam - 1) ^ (k - n)
      else 0 := by
  rw [negHigherSimsekNumber_def, negHigherSimsekNumSeries_def, PowerSeries.coeff_C_mul,
    coeff_linear_pow]
  split_ifs with hnk
  · rw [pow_mul]; ring
  · simp

/-- Base value $Y_0^{(-k)}(\lambda) = 2^{-k} (\lambda - 1)^k$. -/
@[simp, grind =]
theorem negHigherSimsekNumber_zero_left (k : ℕ) (lam : ℝ) :
    negHigherSimsekNumber 0 k lam = (2 : ℝ) ^ (-(k : ℤ)) * (lam - 1) ^ k := by
  rw [negHigherSimsekNumber_eq]; simp

/-- Degree-$1$ value $Y_1^{(-k)}(\lambda) = 2^{-k} k \lambda^2 (\lambda - 1)^{k - 1}$ for
$1 \le k$. -/
theorem negHigherSimsekNumber_one_left {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    negHigherSimsekNumber 1 k lam =
      (2 : ℝ) ^ (-(k : ℤ)) * (k : ℝ) * lam ^ 2 * (lam - 1) ^ (k - 1) := by
  rw [negHigherSimsekNumber_eq, ite_eq_left hk]; simp

/-- Degree-$2$ value
$Y_2^{(-k)}(\lambda) = 2^{-k} 2! \binom{k}{2} \lambda^4 (\lambda - 1)^{k - 2}$ for $2 \le k$. -/
theorem negHigherSimsekNumber_two_left {k : ℕ} (hk : 2 ≤ k) (lam : ℝ) :
    negHigherSimsekNumber 2 k lam =
      (2 : ℝ) ^ (-(k : ℤ)) * 2 * (k.choose 2 : ℝ) * lam ^ 4 * (lam - 1) ^ (k - 2) := by
  rw [negHigherSimsekNumber_eq, ite_eq_left hk]; norm_num [Nat.factorial]

/-- Diagonal evaluation $Y_k^{(-k)}(\lambda) = 2^{-k} k! \lambda^{2k}$. -/
@[simp, grind =]
theorem negHigherSimsekNumber_self (k : ℕ) (lam : ℝ) :
    negHigherSimsekNumber k k lam = (2 : ℝ) ^ (-(k : ℤ)) * (k.factorial : ℝ) * lam ^ (2 * k) := by
  rw [negHigherSimsekNumber_eq]; simp

/-- Vanishing above the order: $Y_n^{(-k)}(\lambda) = 0$ whenever $k < n$. -/
theorem negHigherSimsekNumber_eq_zero_of_lt {n k : ℕ} (h : k < n) (lam : ℝ) :
    negHigherSimsekNumber n k lam = 0 := by
  rw [negHigherSimsekNumber_eq, ite_eq_right (not_le.mpr h)]

/-- Falling Pochhammer expansion
$Q_n(x; \lambda, k) = \sum_{j=0}^{n} \binom{n}{j} Y_j^{(-k)}(\lambda) \lambda^{n - j} (x)_{n - j}$.
-/
theorem negHigherSimsekPolyFun_eq_sum (n : ℕ) (x lam : ℝ) (k : ℕ) :
    negHigherSimsekPolyFun n x lam k =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * negHigherSimsekNumber j k lam * lam ^ (n - j) *
          (descPochhammer ℝ (n - j)).eval x := by
  rw [negHigherSimsekPolyFun_def, negHigherSimsekSeries_def,
    factorial_mul_coeff_mul_rescale_binomialSeries]; rfl

/-- Evaluating `negHigherSimsekPoly n k lam` at $x$ recovers `negHigherSimsekPolyFun n x lam k`. -/
@[simp, grind =]
theorem eval_negHigherSimsekPoly (n k : ℕ) (lam x : ℝ) :
    (negHigherSimsekPoly n k lam).eval x = negHigherSimsekPolyFun n x lam k := by
  rw [negHigherSimsekPoly_def, negHigherSimsekPolyFun_eq_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Evaluating $Q_n(x; \lambda, k)$ at $x = 0$ recovers $Y_n^{(-k)}(\lambda)$. -/
@[simp, grind =]
theorem negHigherSimsekPolyFun_zero_arg (n : ℕ) (lam : ℝ) (k : ℕ) :
    negHigherSimsekPolyFun n 0 lam k = negHigherSimsekNumber n k lam := by
  rw [negHigherSimsekPolyFun_def, negHigherSimsekSeries_def, PowerSeries.binomialSeries_zero,
    map_one, mul_one, negHigherSimsekNumber_def]

/-- Degree-$0$ evaluation $Q_0(x; \lambda, k) = 2^{-k} (\lambda - 1)^k$. -/
theorem negHigherSimsekPolyFun_zero (x lam : ℝ) (k : ℕ) :
    negHigherSimsekPolyFun 0 x lam k = (2 : ℝ) ^ (-(k : ℤ)) * (lam - 1) ^ k := by
  rw [negHigherSimsekPolyFun_eq_sum, Finset.sum_range_one]; simp

/-- Degree-$1$ evaluation
$Q_1(x; \lambda, k) = 2^{-k} (\lambda - 1)^k \lambda x + 2^{-k} k \lambda^2 (\lambda - 1)^{k - 1}$
for $1 \le k$. -/
theorem negHigherSimsekPolyFun_one (x lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    negHigherSimsekPolyFun 1 x lam k =
      (2 : ℝ) ^ (-(k : ℤ)) * (lam - 1) ^ k * lam * x +
        (2 : ℝ) ^ (-(k : ℤ)) * (k : ℝ) * lam ^ 2 * (lam - 1) ^ (k - 1) := by
  rw [negHigherSimsekPolyFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, negHigherSimsekNumber_zero_left,
    Nat.sub_zero, pow_one, descPochhammer_one, Polynomial.eval_X, Nat.choose_self,
    negHigherSimsekNumber_one_left hk, Nat.sub_self, pow_zero, mul_one, descPochhammer_zero,
    Polynomial.eval_one]

/-- Sharp degree-$2$ evaluation for $Q_2(x; \lambda, k)$ when $2 \le k$, with $(\lambda - 1)^{k-2}$
in the constant term $2^{-k} k (k - 1) \lambda^4 (\lambda - 1)^{k - 2}$. -/
theorem negHigherSimsekPolyFun_two (x lam : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    negHigherSimsekPolyFun 2 x lam k =
      (2 : ℝ) ^ (-(k : ℤ)) * (lam - 1) ^ k * lam ^ 2 * x ^ 2 +
        (-(2 : ℝ) ^ (-(k : ℤ)) * (lam - 1) ^ k * lam ^ 2 +
          (2 : ℝ) ^ (-(k : ℤ) + 1) * (k : ℝ) * lam ^ 3 * (lam - 1) ^ (k - 1)) * x +
        (2 : ℝ) ^ (-(k : ℤ)) * (k : ℝ) * ((k : ℝ) - 1) * lam ^ 4 * (lam - 1) ^ (k - 2) := by
  have hk1 : 1 ≤ k := by omega
  have hch2 : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left 2 m)
    rw [Nat.add_sub_cancel, Nat.factorial_two] at h
    have hfac : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring
    have hnat : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m)
      linarith
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast ⊢
    linarith
  have hzpow : (2 : ℝ) ^ (-(k : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  rw [negHigherSimsekPolyFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [negHigherSimsekNumber_zero_left, negHigherSimsekNumber_one_left hk1,
    negHigherSimsekNumber_two_left hk, show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl,
    show 2 - 2 = 0 from rfl, eval_descPochhammer_two, descPochhammer_one, Polynomial.eval_X,
    descPochhammer_zero, Polynomial.eval_one, hzpow]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one]
  linear_combination (2 : ℝ) ^ (-(k : ℤ)) * lam ^ 4 * (lam - 1) ^ (k - 2) * hch2

/-- Counterexample witnessing that the printed exponent $k - 1$ in the constant term of
$Q_2(x; \lambda, k)$ fails at $(x, \lambda, k) = (0, 3, 2)$ ($81 / 2 \neq 81$). -/
theorem negHigherSimsekPolyFun_two_printed_counterexample :
    negHigherSimsekPolyFun 2 0 3 2 ≠
      (2 : ℝ) ^ (-(2 : ℤ)) * (3 - 1) ^ 2 * 3 ^ 2 * 0 ^ 2 +
        (-(2 : ℝ) ^ (-(2 : ℤ)) * (3 - 1) ^ 2 * 3 ^ 2 +
          (2 : ℝ) ^ (-(2 : ℤ) + 1) * 2 * 3 ^ 3 * (3 - 1) ^ (2 - 1)) * 0 +
        (2 : ℝ) ^ (-(2 : ℤ)) * 2 * (2 - 1) * 3 ^ 4 * (3 - 1) ^ (2 - 1) := by
  rw [negHigherSimsekPolyFun_two 0 3 (le_refl 2)]; norm_num

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} Y_n^{(-k)}(\lambda) \frac{t^n}{n!} = 2^{-k} (\lambda(1 + \lambda t) - 1)^k$.
-/
theorem hasSum_negHigherSimsekNumber_div_factorial (k : ℕ) (lam t : ℝ) :
    HasSum (fun n : ℕ ↦ negHigherSimsekNumber n k lam * (t ^ n / (n.factorial : ℝ)))
      ((2 : ℝ) ^ (-(k : ℤ)) * (lam * (1 + lam * t) - 1) ^ k) := by
  have hsum :
      ∑ n ∈ Finset.range (k + 1), negHigherSimsekNumber n k lam * (t ^ n / (n.factorial : ℝ)) =
        (2 : ℝ) ^ (-(k : ℤ)) * (lam * (1 + lam * t) - 1) ^ k := by
    rw [show lam * (1 + lam * t) - 1 = (lam ^ 2 * t) + (lam - 1) by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [negHigherSimsekNumber_eq, ite_eq_left hnk, mul_pow, pow_mul]
    field_simp [hnf]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [negHigherSimsekNumber_eq_zero_of_lt (by omega : k < n)]

private lemma summable_norm_negHigherSimsekNumber_div_factorial (k : ℕ) (lam t : ℝ) :
    Summable (fun n : ℕ ↦ ‖negHigherSimsekNumber n k lam * (t ^ n / (n.factorial : ℝ))‖) := by
  refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [negHigherSimsekNumber_eq_zero_of_lt (by omega : k < n)]

/-- Convergent real exponential generating series for $Q_n(x; \lambda, k)$ summing to
$2^{-k} (\lambda(1 + \lambda t) - 1)^k (1 + \lambda t)^x$ for $|\lambda t| < 1$. -/
theorem hasSum_negHigherSimsekPolyFun_div_factorial (k : ℕ) {lam x t : ℝ} (hlt : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ negHigherSimsekPolyFun n x lam k * (t ^ n / (n.factorial : ℝ)))
      ((2 : ℝ) ^ (-(k : ℤ)) * (lam * (1 + lam * t) - 1) ^ k * (1 + lam * t) ^ x) := by
  have hconv := hasSum_binomial_convolution (fun n ↦ negHigherSimsekNumber n k lam) x
    (hasSum_negHigherSimsekNumber_div_factorial k lam t)
    (summable_norm_negHigherSimsekNumber_div_factorial k lam t) hlt
  exact hconv.congr_fun fun n ↦ by rw [← negHigherSimsekPolyFun_eq_sum]

/-- Exponential generating series
$\sum_{n=0}^{\infty} B_k^n(x) \frac{t^n}{n!} = \frac{(x t)^k e^{(1 - x) t}}{k!}$ of the Bernstein
basis polynomials `bernsteinPolynomial ℝ n k`. -/
theorem hasSum_bernsteinPolynomial_div_factorial (k : ℕ) (x t : ℝ) :
    HasSum (fun n : ℕ ↦ (bernsteinPolynomial ℝ n k).eval x * (t ^ n / (n.factorial : ℝ)))
      ((x * t) ^ k * Real.exp ((1 - x) * t) / (k.factorial : ℝ)) := by
  have hexp : HasSum (fun m : ℕ ↦ ((1 - x) * t) ^ m / (m.factorial : ℝ))
      (Real.exp ((1 - x) * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((1 - x) * t)
  have hscaled := hexp.mul_left ((x * t) ^ k / (k.factorial : ℝ))
  rw [div_mul_eq_mul_div] at hscaled
  have hshift :
      HasSum (fun m : ℕ ↦
          (bernsteinPolynomial ℝ (m + k) k).eval x * (t ^ (m + k) / ((m + k).factorial : ℝ)))
        ((x * t) ^ k * Real.exp ((1 - x) * t) / (k.factorial : ℝ)) := by
    refine hscaled.congr_fun fun m ↦ ?_
    have hch : ((m + k).choose k : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) =
        ((m + k).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmkf : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast, Nat.add_sub_cancel]
    apply mul_right_cancel₀ hmkf
    rw [mul_assoc, div_mul_cancel₀ _ hmkf, pow_add t m k, mul_pow, mul_pow, ← hch]
    field_simp [hkf, hmf]
  rw [← hasSum_nat_add_iff' k]
  have hlow : ∑ i ∈ Finset.range k,
      (bernsteinPolynomial ℝ i k).eval x * (t ^ i / (i.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Finset.mem_range.mp hi)]
  simpa [hlow] using hshift

/-- Exponential generating series
$\sum_{n=0}^{\infty} B_k^n(x) \frac{t^n}{n!} = \frac{(x t)^k e^{(1 - x) t}}{k!}$ expressed via
Mathlib's unit-interval Bernstein basis functions `bernstein n k`. -/
theorem hasSum_bernstein_div_factorial (k : ℕ) (x : I) (t : ℝ) :
    HasSum (fun n : ℕ ↦ bernstein n k x * (t ^ n / (n.factorial : ℝ)))
      (((x : ℝ) * t) ^ k * Real.exp ((1 - (x : ℝ)) * t) / (k.factorial : ℝ)) :=
  (hasSum_bernsteinPolynomial_div_factorial k (x : ℝ) t).congr_fun fun n ↦ by
    simp [bernstein_apply, bernsteinPolynomial]

/-- Identity $Y_n^{(-k)}(\lambda) = \frac{(-1)^{k - n} n!}{2^k} \lambda^n B_n^k(\lambda)$ relating
negative higher-order Simsek numbers to `bernsteinPolynomial ℝ k n`. -/
theorem negHigherSimsekNumber_eq_bernsteinPolynomial (n k : ℕ) (lam : ℝ) :
    negHigherSimsekNumber n k lam =
      (-1 : ℝ) ^ (k - n) * (n.factorial : ℝ) / (2 : ℝ) ^ k * lam ^ n *
        (bernsteinPolynomial ℝ k n).eval lam := by
  rw [negHigherSimsekNumber_eq]
  split_ifs with hnk
  · have hz : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hsign : (lam - 1) ^ (k - n) = (-1 : ℝ) ^ (k - n) * (1 - lam) ^ (k - n) := by
      rw [← mul_pow]; congr 1; ring
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast]
    rw [hz, hsign, two_mul, pow_add, div_eq_mul_inv]; ring
  · simp [bernsteinPolynomial.eq_zero_of_lt ℝ (not_le.mp hnk)]

/-- Identity $Y_n^{(-k)}(\lambda) = \frac{(-1)^{k - n} n!}{2^k} \lambda^n B_n^k(\lambda)$ for
$\lambda \in [0, 1]$, expressed via `bernstein k n`. -/
theorem negHigherSimsekNumber_eq_bernstein (n k : ℕ) (lam : I) :
    negHigherSimsekNumber n k (lam : ℝ) =
      (-1 : ℝ) ^ (k - n) * (n.factorial : ℝ) / (2 : ℝ) ^ k * (lam : ℝ) ^ n *
        bernstein k n lam := by
  rw [negHigherSimsekNumber_eq_bernsteinPolynomial]
  simp [bernstein_apply, bernsteinPolynomial]

/-! ### 4. Cauchy numbers (Bernoulli numbers of the second kind) -/

/-- The $n$-th Cauchy number (Bernoulli number of the second kind)
$b_n(0) = \int_0^1 (x)_n\, \mathrm{d}x \in \mathbb{R}$. -/
def cauchyNumber (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (descPochhammer ℝ n).eval x

/-- Definitional unfolding of `cauchyNumber`. -/
theorem cauchyNumber_def (n : ℕ) :
    cauchyNumber n = ∫ x in (0 : ℝ)..1, (descPochhammer ℝ n).eval x := rfl

/-- Base value $b_0(0) = 1$. -/
@[simp, grind =]
theorem cauchyNumber_zero : cauchyNumber 0 = 1 := by simp [cauchyNumber_def]

/-- Expansion $b_n(0) = \sum_{m=0}^{n} \frac{S_1(n, m)}{m + 1}$ of the Cauchy numbers in terms of
signed Stirling numbers of the first kind. -/
theorem cauchyNumber_eq_sum_signedStirlingFirst (n : ℕ) :
    cauchyNumber n =
      ∑ m ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n m : ℝ) / (m + 1 : ℝ) := by
  rw [cauchyNumber_def]
  simp_rw [descPochhammer_eval_eq_sum_signedStirlingFirst]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hint_pow : ∫ x in (0 : ℝ)..1, x ^ m = 1 / ((m : ℝ) + 1) := by
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / ((m : ℝ) + 1)) (x ^ m) x := fun x _ ↦ by
        have h := (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)
        rwa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hm1] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow m).intervalIntegrable 0 1)]
      simp [zero_pow (Nat.succ_ne_zero m)]
    rw [intervalIntegral.integral_const_mul, hint_pow, mul_one_div]
  · exact fun m _ ↦ (continuous_const.mul (continuous_pow m)).intervalIntegrable 0 1

/-- Degree-$1$ value $b_1(0) = 1 / 2$. -/
theorem cauchyNumber_one : cauchyNumber 1 = 1 / 2 := by
  rw [cauchyNumber_eq_sum_signedStirlingFirst, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Formal exponential generating series
$G_C(X) = \sum_{n=0}^{\infty} b_n(0) \frac{X^n}{n!} \in \mathbb{R}\llbracket X \rrbracket$ of the
Cauchy numbers. -/
def cauchySeries : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ cauchyNumber n / (n.factorial : ℝ)

/-- Definitional unfolding of `cauchySeries`. -/
theorem cauchySeries_def :
    cauchySeries = PowerSeries.mk fun n ↦ cauchyNumber n / (n.factorial : ℝ) := rfl

/-- Coefficient of $X^n$ in `cauchySeries`. -/
@[simp, grind =]
theorem coeff_cauchySeries (n : ℕ) :
    PowerSeries.coeff n cauchySeries = cauchyNumber n / (n.factorial : ℝ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `cauchySeries` equals $1$. -/
@[simp]
theorem constantCoeff_cauchySeries : PowerSeries.constantCoeff cauchySeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_cauchySeries]; simp

private lemma cauchySeries_subst_exp_sub_one :
    cauchySeries.subst (PowerSeries.exp ℝ - 1) =
      PowerSeries.mk fun k ↦ 1 / ((k + 1).factorial : ℝ) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.exp ℝ - 1 : PowerSeries ℝ) :=
    PowerSeries.HasSubst.exp_sub_one
  have hcoeff_S1 : ∀ m k : ℕ,
      PowerSeries.coeff k ((PowerSeries.stirlingFirstPow ℝ m).subst (PowerSeries.exp ℝ - 1)) =
        if m = k then 1 / (k.factorial : ℝ) else 0 := fun m k ↦ by
    rw [PowerSeries.subst_stirlingFirstPow_exp_sub_one, PowerSeries.coeff_smul,
      PowerSeries.coeff_X_pow, smul_eq_mul, eq_ratCast]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hkm : k ≠ m := Ne.symm hmk
      simp [hmk, hkm]
  ext k
  rw [PowerSeries.coeff_subst' hsub]
  simp only [PowerSeries.coeff_mk, smul_eq_mul]
  let M := k + 1
  have hord_vanish : ∀ x : ℕ, M ≤ x → PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ x) = 0 := by
    intro x hxM
    let u : PowerSeries ℝ := PowerSeries.mk fun n ↦ 1 / ((n + 1).factorial : ℝ)
    have hu : (PowerSeries.exp ℝ - 1 : PowerSeries ℝ) = PowerSeries.X * u := by
      ext n; cases n <;> simp [u]
    rw [hu, mul_pow, PowerSeries.coeff_X_pow_mul']
    simp [show ¬x ≤ k by omega]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range M)]
  · have hterm : ∀ n ∈ Finset.range M,
        PowerSeries.coeff n cauchySeries *
            PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ n) =
          ∑ m ∈ Finset.range M,
            (1 / (m + 1 : ℝ)) * PowerSeries.coeff n (PowerSeries.stirlingFirstPow ℝ m) *
              PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ n) := fun n hn ↦ by
      have hnM : n < M := Finset.mem_range.mp hn
      rw [coeff_cauchySeries, cauchyNumber_eq_sum_signedStirlingFirst, Finset.sum_div,
        Finset.sum_mul]
      have hsplit :
          ∑ m ∈ Finset.range M,
              (1 / (m + 1 : ℝ)) * PowerSeries.coeff n (PowerSeries.stirlingFirstPow ℝ m) *
                PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ n) =
            ∑ m ∈ Finset.range (n + 1),
              (1 / (m + 1 : ℝ)) * PowerSeries.coeff n (PowerSeries.stirlingFirstPow ℝ m) *
                PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ n) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ M)) fun m _ hmn ↦ ?_
        rw [Finset.mem_range, not_lt] at hmn
        simp [PowerSeries.coeff_stirlingFirstPow,
          Nat.signedStirlingFirst_eq_zero_of_lt (by omega : n < m)]
      rw [hsplit]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.coeff_stirlingFirstPow, eq_ratCast]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range M,
        (∑ x ∈ Finset.range M,
            1 / (m + 1 : ℝ) * PowerSeries.coeff x (PowerSeries.stirlingFirstPow ℝ m) *
              PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ x)) =
          if m = k then 1 / ((k + 1).factorial : ℝ) else 0 := fun m _ ↦ by
      simp_rw [mul_assoc (1 / (m + 1 : ℝ)), ← Finset.mul_sum]
      have hfinsum :
          ∑ x ∈ Finset.range M,
              PowerSeries.coeff x (PowerSeries.stirlingFirstPow ℝ m) *
                PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ x) =
            PowerSeries.coeff k
              ((PowerSeries.stirlingFirstPow ℝ m).subst (PowerSeries.exp ℝ - 1)) := by
        rw [PowerSeries.coeff_subst' hsub]
        simp only [smul_eq_mul]
        symm
        refine finsum_eq_sum_of_support_subset _ (s := Finset.range M) fun x hx ↦ ?_
        rw [Function.mem_support] at hx
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hxM
        exact hx (by simp [hord_vanish x (not_lt.mp hxM)])
      rw [hfinsum, hcoeff_S1]
      by_cases hmk : m = k
      · rw [ite_eq_left hmk, ite_eq_left hmk, hmk, Nat.factorial_succ]
        push_cast
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hkf, hk1]
      · simp [hmk]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self k))]
  · intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnM
    exact hn (by simp [hord_vanish n (not_lt.mp hnM)])

/-- Formal power-series identity $G_C(X)\, F_D(X) = 1$ showing that `cauchySeries` and
`PowerSeries.daehee ℝ` are mutual multiplicative inverses in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem cauchySeries_mul_daehee : cauchySeries * PowerSeries.daehee ℝ = 1 := by
  have hsub1 : PowerSeries.HasSubst (PowerSeries.exp ℝ - 1 : PowerSeries ℝ) :=
    PowerSeries.HasSubst.exp_sub_one
  have hsub2 : PowerSeries.HasSubst (PowerSeries.log ℝ) := PowerSeries.HasSubst.log
  let E : PowerSeries ℝ := PowerSeries.mk fun k ↦ 1 / ((k + 1).factorial : ℝ)
  have hXE : (PowerSeries.X : PowerSeries ℝ) * E = PowerSeries.exp ℝ - 1 := by
    ext n; cases n <;> simp [E]
  have hd_subst : (PowerSeries.daehee ℝ).subst (PowerSeries.exp ℝ - 1) * (PowerSeries.exp ℝ - 1) =
      PowerSeries.X := by
    have hlog := congrArg (PowerSeries.subst (PowerSeries.exp ℝ - 1))
      (PowerSeries.X_mul_daehee_eq_log (R := ℝ))
    rwa [PowerSeries.subst_mul hsub1, PowerSeries.subst_X hsub1,
      PowerSeries.subst_log_exp_sub_one ℝ, mul_comm] at hlog
  have hprod_X :
      ((cauchySeries * PowerSeries.daehee ℝ).subst (PowerSeries.exp ℝ - 1)) * PowerSeries.X =
        PowerSeries.X := by
    calc
      ((cauchySeries * PowerSeries.daehee ℝ).subst (PowerSeries.exp ℝ - 1)) * PowerSeries.X
          = E * ((PowerSeries.daehee ℝ).subst (PowerSeries.exp ℝ - 1) * PowerSeries.X) := by
            rw [PowerSeries.subst_mul hsub1, mul_assoc, cauchySeries_subst_exp_sub_one]
      _ = (PowerSeries.daehee ℝ).subst (PowerSeries.exp ℝ - 1) * (PowerSeries.X * E) := by ring
      _ = PowerSeries.X := by rw [hXE, hd_subst]
  have hprod_subst : (cauchySeries * PowerSeries.daehee ℝ).subst (PowerSeries.exp ℝ - 1) = 1 := by
    ext n
    have hc := congrArg (PowerSeries.coeff (n + 1)) hprod_X
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_X] at hc
    rw [hc, PowerSeries.coeff_one]
    cases n <;> simp
  have hback := congrArg (PowerSeries.subst (PowerSeries.log ℝ)) hprod_subst
  rwa [PowerSeries.subst_comp_subst_apply hsub1 hsub2, PowerSeries.subst_sub hsub2,
    PowerSeries.subst_exp_log ℝ, ← PowerSeries.coe_substAlgHom hsub2 (R := ℝ), map_one,
    add_sub_cancel_left, PowerSeries.X_subst] at hback

/-- Formal functional equation $\log(1 + X)\, G_C(X) = X$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem log_mul_cauchySeries : PowerSeries.log ℝ * cauchySeries = PowerSeries.X := by
  rw [← PowerSeries.X_mul_daehee_eq_log, mul_assoc, mul_comm (PowerSeries.daehee ℝ) cauchySeries,
    cauchySeries_mul_daehee, mul_one]

private lemma abs_eval_descPochhammer_le_factorial (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(descPochhammer ℝ n).eval x| ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, abs_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    cases n with
    | zero =>
      simp only [descPochhammer_zero, Polynomial.eval_one, abs_one, one_mul, Nat.cast_zero,
        sub_zero, Nat.factorial_zero, Nat.cast_one, zero_add, mul_one]
      rwa [abs_of_nonneg hx0]
    | succ m =>
      have hterm : |x - ((m + 1 : ℕ) : ℝ)| ≤ (m + 1 : ℝ) + 1 := by
        rw [abs_le]; push_cast; constructor <;> linarith
      calc
        |(descPochhammer ℝ (m + 1)).eval x| * |x - ((m + 1 : ℕ) : ℝ)|
            ≤ ((m + 1).factorial : ℝ) * ((m + 1 : ℝ) + 1) := by gcongr
        _ = (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1).factorial : ℝ)) := by push_cast; ring

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} b_n(0) \frac{t^n}{n!} = \frac{t}{\log(t + 1)}$ on $(-1, 1) \setminus \{0\}$.
-/
theorem hasSum_cauchyNumber_div_factorial {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ cauchyNumber n * (t ^ n / (n.factorial : ℝ)))
      (t / Real.log (t + 1)) := by
  have h1t_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have hlog_ne : Real.log (1 + t) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one h1t_pos (fun h ↦ ht0 (by linarith))
  let F : ℕ → ℝ → ℝ := fun n x ↦ Ring.choose x n * t ^ n
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ |t| ^ n
  have hF_eq : ∀ n : ℕ, F n =
      fun x ↦ (descPochhammer ℝ n).eval x * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
    ext x
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp [F]; rw [eval_descPochhammer_eq_factorial_mul_choose]; field_simp [hnf]
  have hmeas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (F n)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := fun n ↦ by
    rw [hF_eq n]; exact ((descPochhammer ℝ n).continuous.mul continuous_const).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.uIoc (0 : ℝ) 1 → ‖F n x‖ ≤ bound n x := fun n ↦
    Filter.Eventually.of_forall fun x hx ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hle := abs_eval_descPochhammer_le_factorial n (le_of_lt hx.1) hx.2
      rw [eval_descPochhammer_eq_factorial_mul_choose, abs_mul, abs_of_pos hnf_pos] at hle
      have hch_le : |Ring.choose x n| ≤ 1 := le_of_mul_le_mul_left (by simpa using hle) hnf_pos
      calc
        ‖F n x‖ = |Ring.choose x n| * |t| ^ n := by
          rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_mul, abs_pow]
        _ ≤ 1 * |t| ^ n := by gcongr
        _ = bound n x := one_mul _
  have hbint : IntervalIntegrable (fun x : ℝ ↦ ∑' n : ℕ, bound n x) MeasureTheory.volume 0 1 := by
    change IntervalIntegrable (fun _ : ℝ ↦ ∑' n : ℕ, |t| ^ n) MeasureTheory.volume 0 1
    exact intervalIntegrable_const
  have hint_sum := intervalIntegral.hasSum_integral_of_dominated_convergence bound hmeas hbound
    (Filter.Eventually.of_forall fun _ _ ↦ summable_geometric_of_lt_one (abs_nonneg t) ht) hbint
    (Filter.Eventually.of_forall fun x _ ↦ Real.hasSum_choose_mul_pow x ht)
  have hint_rpow : ∫ x in (0 : ℝ)..1, (1 + t) ^ x = t / Real.log (t + 1) := by
    let G : ℝ → ℝ := fun x ↦ (1 + t) ^ x / Real.log (1 + t)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((1 + t) ^ x) x := fun x _ ↦ by
      have hd := ((hasDerivAt_id' x).const_rpow h1t_pos).div_const (Real.log (1 + t))
      exact hd.congr_deriv (by field_simp [hlog_ne])
    have hcont : IntervalIntegrable (fun x : ℝ ↦ (1 + t) ^ x) MeasureTheory.volume 0 1 :=
      (Real.continuous_const_rpow h1t_pos.ne').intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    dsimp [G]; rw [Real.rpow_one, Real.rpow_zero, ← sub_div, add_comm 1 t]; ring
  rw [hint_rpow] at hint_sum
  refine hint_sum.congr_fun fun n ↦ ?_
  rw [hF_eq n, intervalIntegral.integral_mul_const, cauchyNumber_def]

/-! ### 5. $\lambda$-Apostol--Daehee numbers and polynomials -/

/-- Formal exponential generating series $G_{\mathfrak{D}}(X; \lambda)$ in
$\mathbb{R}\llbracket X \rrbracket$ of the $\lambda$-Apostol--Daehee numbers
$\mathfrak{D}_n(\lambda)$ on $\lambda > 0$, matching `PowerSeries.daehee ℝ` continuously at
$\lambda = 1$ and guarded by $0$ for $\lambda \le 0$. -/
def apostolDaeheeNumSeries (lam : ℝ) : PowerSeries ℝ :=
  if 0 < lam then
    if lam = 1 then PowerSeries.daehee ℝ
    else
      (PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ)) *
        (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X)⁻¹
  else 0

/-- Definitional unfolding of `apostolDaeheeNumSeries`. -/
theorem apostolDaeheeNumSeries_def (lam : ℝ) :
    apostolDaeheeNumSeries lam =
      if 0 < lam then
        if lam = 1 then PowerSeries.daehee ℝ
        else
          (PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ)) *
            (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X)⁻¹
      else 0 := rfl

/-- At $\lambda = 1$, `apostolDaeheeNumSeries 1` coincides with `PowerSeries.daehee ℝ`. -/
@[simp, grind =]
theorem apostolDaeheeNumSeries_one : apostolDaeheeNumSeries 1 = PowerSeries.daehee ℝ := by
  simp [apostolDaeheeNumSeries_def]

/-- Rational-logarithmic generating formula for `apostolDaeheeNumSeries lam` when $\lambda > 0$ and
$\lambda \neq 1$. -/
theorem apostolDaeheeNumSeries_of_pos_of_ne_one {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheeNumSeries lam =
      (PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ)) *
        (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X)⁻¹ := by
  rw [apostolDaeheeNumSeries_def, ite_eq_left hlam, ite_eq_right hlam1]

/-- Formal exponential generating series
$G_{\mathfrak{D}}(X, x; \lambda) = G_{\mathfrak{D}}(X; \lambda) (1 + \lambda X)^x$ of the
$\lambda$-Apostol--Daehee polynomials $\mathfrak{D}_n(x; \lambda)$. -/
def apostolDaeheeSeries (lam x : ℝ) : PowerSeries ℝ :=
  apostolDaeheeNumSeries lam * PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x)

/-- Definitional unfolding of `apostolDaeheeSeries`. -/
theorem apostolDaeheeSeries_def (lam x : ℝ) :
    apostolDaeheeSeries lam x =
      apostolDaeheeNumSeries lam * PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) := rfl

/-- The $n$-th $\lambda$-Apostol--Daehee number
$\mathfrak{D}_n(\lambda) = n!\, [X^n] G_{\mathfrak{D}}(X; \lambda) \in \mathbb{R}$. -/
def apostolDaeheeNumber (n : ℕ) (lam : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (apostolDaeheeNumSeries lam)

/-- Definitional unfolding of `apostolDaeheeNumber`. -/
theorem apostolDaeheeNumber_def (n : ℕ) (lam : ℝ) :
    apostolDaeheeNumber n lam =
      (n.factorial : ℝ) * PowerSeries.coeff n (apostolDaeheeNumSeries lam) := rfl

/-- The $n$-th $\lambda$-Apostol--Daehee polynomial function
$\mathfrak{D}_n(x; \lambda) = n!\, [X^n] G_{\mathfrak{D}}(X, x; \lambda)$. -/
def apostolDaeheePolyFun (n : ℕ) (x lam : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (apostolDaeheeSeries lam x)

/-- Definitional unfolding of `apostolDaeheePolyFun`. -/
theorem apostolDaeheePolyFun_def (n : ℕ) (x lam : ℝ) :
    apostolDaeheePolyFun n x lam =
      (n.factorial : ℝ) * PowerSeries.coeff n (apostolDaeheeSeries lam x) := rfl

/-- The $n$-th $\lambda$-Apostol--Daehee polynomial
$\mathfrak{D}_n(X; \lambda) \in \mathbb{R}[X]$. -/
def apostolDaeheePoly (n : ℕ) (lam : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℝ) * apostolDaeheeNumber j lam * lam ^ (n - j)) *
      descPochhammer ℝ (n - j)

/-- Definitional unfolding of `apostolDaeheePoly`. -/
theorem apostolDaeheePoly_def (n : ℕ) (lam : ℝ) :
    apostolDaeheePoly n lam =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : ℝ) * apostolDaeheeNumber j lam * lam ^ (n - j)) *
          descPochhammer ℝ (n - j) := rfl

/-- At $\lambda = 1$, $\mathfrak{D}_n(1)$ coincides with the classical Daehee number $D_n$. -/
@[simp, grind =]
theorem apostolDaeheeNumber_one_right (n : ℕ) :
    apostolDaeheeNumber n 1 = (daeheeNumber n : ℝ) := by
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [apostolDaeheeNumber_def, apostolDaeheeNumSeries_one, PowerSeries.coeff_daehee, eq_ratCast]
  push_cast; exact mul_div_cancel₀ _ hnf

/-- Formal functional equation
$((\lambda - 1) + \lambda^2 X)\, G_{\mathfrak{D}}(X; \lambda) = \log \lambda + \log(1 + \lambda X)$
for all $\lambda > 0$ (including $\lambda = 1$). -/
theorem mul_apostolDaeheeNumSeries {lam : ℝ} (hlam : 0 < lam) :
    (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X) *
      apostolDaeheeNumSeries lam =
      PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ) := by
  by_cases hlam1 : lam = 1
  · subst hlam1; simp [PowerSeries.X_mul_daehee_eq_log]
  · rw [apostolDaeheeNumSeries_of_pos_of_ne_one hlam hlam1, mul_left_comm,
      PowerSeries.mul_inv_cancel _ (constantCoeff_linear_simsek hlam1), mul_one]

/-- Formal functional equation for $G_{\mathfrak{D}}(X, x; \lambda)$ when $\lambda > 0$:
multiplying by $(\lambda - 1) + \lambda^2 X$ yields
$(\log \lambda + \log(1 + \lambda X)) (1 + \lambda X)^x$. -/
theorem mul_apostolDaeheeSeries {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X) *
      apostolDaeheeSeries lam x =
      (PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ)) *
        PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) := by
  rw [apostolDaeheeSeries_def, ← mul_assoc, mul_apostolDaeheeNumSeries hlam]

/-- Coefficient recurrence relating $\mathfrak{D}_{j + 1}(\lambda)$ and $\mathfrak{D}_j(\lambda)$
for $\lambda > 0$ and $j \in \mathbb{N}$. -/
theorem apostolDaeheeNumber_succ_rec {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    (lam - 1) * (apostolDaeheeNumber (j + 1) lam / ((j + 1).factorial : ℝ)) +
      lam ^ 2 * (apostolDaeheeNumber j lam / (j.factorial : ℝ)) =
      (-1 : ℝ) ^ j * lam ^ (j + 1) / (j + 1 : ℝ) := by
  have hcoeff := congrArg (PowerSeries.coeff (j + 1)) (mul_apostolDaeheeNumSeries hlam)
  have hj1f : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [apostolDaeheeNumber_def, mul_div_cancel_left₀ _ hj1f, apostolDaeheeNumber_def,
    mul_div_cancel_left₀ _ hjf]
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C,
    ite_eq_right (Nat.succ_ne_zero j), zero_add, PowerSeries.coeff_rescale,
    PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero j)] at hcoeff
  rw [hcoeff, eq_ratCast]
  have hpow : (-1 : ℝ) ^ (j + 1 + 1) = (-1 : ℝ) ^ j := by rw [add_assoc, pow_add]; norm_num
  push_cast; rw [hpow]; ring

/-- Falling Pochhammer expansion of the $\lambda$-Apostol--Daehee polynomials
$\mathfrak{D}_n(x; \lambda)$ in terms of $\mathfrak{D}_j(\lambda)$ and $(x)_{n - j}$. -/
theorem apostolDaeheePolyFun_eq_sum (n : ℕ) (x lam : ℝ) :
    apostolDaeheePolyFun n x lam =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * apostolDaeheeNumber j lam * lam ^ (n - j) *
          (descPochhammer ℝ (n - j)).eval x := by
  rw [apostolDaeheePolyFun_def, apostolDaeheeSeries_def,
    factorial_mul_coeff_mul_rescale_binomialSeries]; rfl

/-- Evaluating `apostolDaeheePoly n lam` at $x$ recovers `apostolDaeheePolyFun n x lam`. -/
@[simp, grind =]
theorem eval_apostolDaeheePoly (n : ℕ) (lam x : ℝ) :
    (apostolDaeheePoly n lam).eval x = apostolDaeheePolyFun n x lam := by
  rw [apostolDaeheePoly_def, apostolDaeheePolyFun_eq_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Evaluating $\mathfrak{D}_n(x; \lambda)$ at $x = 0$ recovers $\mathfrak{D}_n(\lambda)$. -/
@[simp, grind =]
theorem apostolDaeheePolyFun_zero_left (n : ℕ) (lam : ℝ) :
    apostolDaeheePolyFun n 0 lam = apostolDaeheeNumber n lam := by
  rw [apostolDaeheePolyFun_def, apostolDaeheeSeries_def, PowerSeries.binomialSeries_zero, map_one,
    mul_one, apostolDaeheeNumber_def]

/-- Explicit value $\mathfrak{D}_0(\lambda) = \frac{\log \lambda}{\lambda - 1}$ for $\lambda > 0$,
$\lambda \neq 1$. -/
theorem apostolDaeheeNumber_zero {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheeNumber 0 lam = Real.log lam / (lam - 1) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have h0 := congrArg (PowerSeries.coeff 0) (mul_apostolDaeheeNumSeries hlam)
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, map_add, PowerSeries.coeff_C,
    ite_eq_left rfl, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_log,
    ite_eq_left rfl, add_zero] at h0
  rw [apostolDaeheeNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul, eq_div_iff hsub, mul_comm]
  exact h0

/-- Explicit value for $\mathfrak{D}_1(\lambda)$ when $\lambda > 0$ and $\lambda \neq 1$. -/
theorem apostolDaeheeNumber_one {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheeNumber 1 lam =
      -(lam ^ 2 * Real.log lam / (lam - 1) ^ 2) + lam / (lam - 1) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hrec := apostolDaeheeNumber_succ_rec hlam 0
  rw [apostolDaeheeNumber_zero hlam hlam1] at hrec
  norm_num [Nat.factorial] at hrec
  apply mul_left_cancel₀ hsub
  rw [show (lam - 1) * apostolDaeheeNumber 1 lam =
      lam - lam ^ 2 * (Real.log lam / (lam - 1)) by linarith]
  field_simp [hsub]; ring

/-- Explicit value for $\mathfrak{D}_2(\lambda)$ when $\lambda > 0$ and $\lambda \neq 1$. -/
theorem apostolDaeheeNumber_two {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheeNumber 2 lam =
      2 * lam ^ 4 * Real.log lam / (lam - 1) ^ 3 +
        lam ^ 2 * (1 - 3 * lam) / (lam - 1) ^ 2 := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hrec := apostolDaeheeNumber_succ_rec hlam 1
  rw [apostolDaeheeNumber_one hlam hlam1] at hrec
  norm_num [Nat.factorial] at hrec
  apply mul_left_cancel₀ hsub
  rw [show (lam - 1) * apostolDaeheeNumber 2 lam =
      2 * (-(lam ^ 2 / 2) -
        lam ^ 2 * (-(lam ^ 2 * Real.log lam / (lam - 1) ^ 2) + lam / (lam - 1))) by linarith]
  field_simp [hsub]; ring

/-- Explicit value for $\mathfrak{D}_3(\lambda)$ when $\lambda > 0$ and $\lambda \neq 1$. -/
theorem apostolDaeheeNumber_three {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheeNumber 3 lam =
      -(6 * lam ^ 6 * Real.log lam / (lam - 1) ^ 4) +
        lam ^ 3 * (11 * lam ^ 2 - 7 * lam + 2) / (lam - 1) ^ 3 := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hrec := apostolDaeheeNumber_succ_rec hlam 2
  rw [apostolDaeheeNumber_two hlam hlam1] at hrec
  norm_num [Nat.factorial] at hrec
  apply mul_left_cancel₀ hsub
  rw [show (lam - 1) * apostolDaeheeNumber 3 lam =
      6 * (lam ^ 3 / 3 - lam ^ 2 *
        ((2 * lam ^ 4 * Real.log lam / (lam - 1) ^ 3 +
          lam ^ 2 * (1 - 3 * lam) / (lam - 1) ^ 2) / 2)) by linarith]
  field_simp [hsub]; ring

private lemma coeff_log_series_real (lam : ℝ) (j : ℕ) :
    PowerSeries.coeff j
        (PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ)) =
      if j = 0 then Real.log lam else (-1 : ℝ) ^ (j + 1) * lam ^ j / (j : ℝ) := by
  cases j with
  | zero =>
    rw [map_add, PowerSeries.coeff_C, ite_eq_left rfl, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_log, ite_eq_left rfl, ite_eq_left rfl, add_zero]
  | succ m =>
    rw [map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      PowerSeries.coeff_rescale, PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero m),
      ite_eq_right (Nat.succ_ne_zero m), eq_ratCast]
    push_cast; ring

private lemma hasSum_log_factor {lam t : ℝ} (hlt : |lam * t| < 1) :
    HasSum (fun j : ℕ ↦
        PowerSeries.coeff j
          (PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ)) * t ^ j)
      (Real.log lam + Real.log (1 + lam * t)) := by
  have hlog1 := Real.hasSum_signedStirlingFirst_div_factorial 1 hlt
  simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one] at hlog1
  rw [← hasSum_nat_add_iff' 1] at hlog1 ⊢
  rw [Finset.sum_range_one, Nat.signedStirlingFirst_eq_zero_of_lt zero_lt_one,
    Int.cast_zero, zero_mul, zero_div, sub_zero] at hlog1
  rw [Finset.sum_range_one, coeff_log_series_real lam 0, ite_eq_left rfl, pow_zero, mul_one,
    add_sub_cancel_left]
  refine hlog1.congr_fun fun m ↦ ?_
  rw [coeff_log_series_real lam (m + 1), ite_eq_right (Nat.succ_ne_zero m),
    Nat.signedStirlingFirst_one_right, Nat.factorial_succ]
  have hpow : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by rw [add_assoc, pow_add]; norm_num
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast; rw [hpow, mul_pow]; field_simp [hmf, hm1]

private lemma summable_norm_log_factor {lam t : ℝ} (hlt : |lam * t| < 1) :
    Summable (fun j : ℕ ↦
      ‖PowerSeries.coeff j
        (PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ)) * t ^ j‖) := by
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable (fun m : ℕ ↦ |lam * t| ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (abs_nonneg _) hlt)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
  rw [coeff_log_series_real, ite_eq_right (Nat.succ_ne_zero m), Real.norm_eq_abs]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc
    |(-1 : ℝ) ^ (m + 1 + 1) * lam ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * t ^ (m + 1)|
        = |lam * t| ^ (m + 1) / ((m : ℝ) + 1) := by
          rw [Nat.cast_succ, div_mul_eq_mul_div, abs_div, abs_mul, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_pow, abs_of_pos hm_pos, ← mul_pow,
            ← abs_mul]
    _ ≤ |lam * t| ^ (m + 1) / 1 := by gcongr
    _ = |lam * t| ^ (m + 1) := div_one _

/-- Convergent real exponential generating series for $\mathfrak{D}_n(\lambda)$ summing to
$\frac{\log \lambda + \log(1 + \lambda t)}{\lambda(1 + \lambda t) - 1}$ for $\lambda > 0$,
$\lambda \neq 1$, $|\lambda t| < 1$, and $|\lambda^2 t| < |\lambda - 1|$. -/
theorem hasSum_apostolDaeheeNumber_div_factorial {lam t : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (hlt : |lam * t| < 1) (ht : |lam ^ 2 * t| < |lam - 1|) :
    HasSum (fun n : ℕ ↦ apostolDaeheeNumber n lam * (t ^ n / (n.factorial : ℝ)))
      ((Real.log lam + Real.log (1 + lam * t)) / (lam * (1 + lam * t) - 1)) := by
  have hf_sum := hasSum_log_factor (lam := lam) hlt
  have hg_sum := hasSum_inv_sub_linear hlam1 ht
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_log_factor (lam := lam) hlt) (summable_norm_inv_sub_linear hlam1 ht)
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq, mul_one_div] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcancel : apostolDaeheeNumber n lam * (t ^ n / (n.factorial : ℝ)) =
      PowerSeries.coeff n (apostolDaeheeNumSeries lam) * t ^ n := by
    rw [apostolDaeheeNumber_def]; field_simp [hnf]
  rw [hcancel, apostolDaeheeNumSeries_of_pos_of_ne_one hlam hlam1, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_inv_linear_simsek hlam1 (n - j),
    show t ^ n = t ^ j * t ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn]]
  ring

private lemma summable_norm_apostolDaeheeNumber_div_factorial {lam t : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) (hlt : |lam * t| < 1) (ht : |lam ^ 2 * t| < |lam - 1|) :
    Summable (fun n : ℕ ↦ ‖apostolDaeheeNumber n lam * (t ^ n / (n.factorial : ℝ))‖) := by
  have hs := summable_norm_sum_mul_range_of_summable_norm
    (summable_norm_log_factor (lam := lam) hlt) (summable_norm_inv_sub_linear hlam1 ht)
  refine hs.congr fun n ↦ ?_
  congr 1
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcancel : apostolDaeheeNumber n lam * (t ^ n / (n.factorial : ℝ)) =
      PowerSeries.coeff n (apostolDaeheeNumSeries lam) * t ^ n := by
    rw [apostolDaeheeNumber_def]; field_simp [hnf]
  rw [hcancel, apostolDaeheeNumSeries_of_pos_of_ne_one hlam hlam1, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_inv_linear_simsek hlam1 (n - j),
    show t ^ n = t ^ j * t ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn]]
  ring

/-- Convergent real exponential generating series for $\mathfrak{D}_n(x; \lambda)$ summing to
$\frac{\log \lambda + \log(1 + \lambda t)}{\lambda(1 + \lambda t) - 1} (1 + \lambda t)^x$ for
$\lambda > 0$, $\lambda \neq 1$, $|\lambda t| < 1$, and $|\lambda^2 t| < |\lambda - 1|$. -/
theorem hasSum_apostolDaeheePolyFun_div_factorial {lam x t : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) (hlt : |lam * t| < 1) (ht : |lam ^ 2 * t| < |lam - 1|) :
    HasSum (fun n : ℕ ↦ apostolDaeheePolyFun n x lam * (t ^ n / (n.factorial : ℝ)))
      ((Real.log lam + Real.log (1 + lam * t)) / (lam * (1 + lam * t) - 1) *
        (1 + lam * t) ^ x) := by
  have hconv := hasSum_binomial_convolution (fun n ↦ apostolDaeheeNumber n lam) x
    (hasSum_apostolDaeheeNumber_div_factorial hlam hlam1 hlt ht)
    (summable_norm_apostolDaeheeNumber_div_factorial hlam hlam1 hlt ht) hlt
  exact hconv.congr_fun fun n ↦ by rw [← apostolDaeheePolyFun_eq_sum]

end Papers.arxiv_2012_09208

end
