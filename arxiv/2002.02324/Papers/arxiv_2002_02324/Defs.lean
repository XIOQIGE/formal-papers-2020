module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Gilad Reti, "Poisson summation
   formulas involving the sum-of-squares function", arXiv:2002.02324 (v2),
   https://arxiv.org/abs/2002.02324. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.WeylCounting
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.PSeries

/-!
# Core Definitions for Poisson Summation Involving the Sum-of-Squares Function

Foundational definitions and algebraic-analytic identities for Nir Lev and Gilad Reti,
*Poisson summation formulas involving the sum-of-squares function* (`arXiv:2002.02324v2`):

1. The odd-dimension Fourier weight coefficients `Papers.arxiv_2002_02324.alphaCoeff` ($\alpha_k$)
   and `Papers.arxiv_2002_02324.betaCoeff` ($\beta_{j,k}$), concrete low-dimensional values
   ($k = 3, 5$), their bridge to `Complex.hankelCoeff`, and the two-step dimension-shift
   recurrences from $k = 2n + 3, 2n + 5$ to $k = 2n + 7$.
2. The Bessel polynomials `Papers.arxiv_2002_02324.besselTheta` ($\theta_n \in \mathbb{C}[z]$),
   their monicity and degree, and their explicit expansion in terms of
   `Papers.arxiv_2002_02324.betaCoeff`.
3. The integer lattice sphere `Papers.arxiv_2002_02324.sumOfSquaresSet`, its finite representation
   count `Papers.arxiv_2002_02324.sumOfSquaresCount`
   ($r_k(n) = \#\{m \in \mathbb{Z}^k : |m|^2 = n\}$), Euclidean norm characterizations via
   `MeasureTheory.intLatticePoint`, polynomial shell-sum growth bounds, radial lattice fiber
   summation over $\mathbb{Z}^k$, and rapid-decay summability of Schwartz derivatives along
   $\pm\sqrt{n+1}$ shells.

## Main declarations

- `Papers.arxiv_2002_02324.alphaCoeff`, `Papers.arxiv_2002_02324.betaCoeff`: Fourier coefficients
  $\alpha_k$ and $\beta_{j,k}$, with `Papers.arxiv_2002_02324.alphaCoeff_ne_zero`,
  `Papers.arxiv_2002_02324.two_pi_pow_mul_betaCoeff_eq_hankelCoeff`,
  `Papers.arxiv_2002_02324.betaCoeff_zero_add_four`,
  `Papers.arxiv_2002_02324.betaCoeff_one_add_four`,
  `Papers.arxiv_2002_02324.betaCoeff_add_two_add_four`, and
  `Papers.arxiv_2002_02324.betaCoeff_top_add_four`.
- `Papers.arxiv_2002_02324.besselTheta`: Bessel polynomials $\theta_n(z)$, with
  `Papers.arxiv_2002_02324.monic_besselTheta`, `Papers.arxiv_2002_02324.natDegree_besselTheta`, and
  `Papers.arxiv_2002_02324.eval_besselTheta`.
- `Papers.arxiv_2002_02324.sumOfSquaresSet`, `Papers.arxiv_2002_02324.sumOfSquaresCount`,
  `Papers.arxiv_2002_02324.sumOfSquaresFinset`: sum-of-$k$-squares lattice shells and
  representation counts $r_k(n)$, with
  `Papers.arxiv_2002_02324.sum_Icc_sumOfSquaresCount_le_pow_two_mul_sqrt_add_one`,
  `Papers.arxiv_2002_02324.exists_sum_Icc_sumOfSquaresCount_le_rpow`,
  `Papers.arxiv_2002_02324.summable_sumOfSquaresCount_mul`,
  `Papers.arxiv_2002_02324.tsum_eq_zero_add_tsum_sumOfSquaresCount_mul`,
  `Papers.arxiv_2002_02324.summable_real_sumOfSquaresCount_mul`,
  `Papers.arxiv_2002_02324.tsum_real_eq_zero_add_tsum_sumOfSquaresCount_mul`,
  `Papers.arxiv_2002_02324.summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_sqrt`, and
  `Papers.arxiv_2002_02324.summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_neg_sqrt`.

## Source correspondence

`main.tex` (`arXiv:2002.02324v2`):
- Eq. (2.4): `alphaCoeff`, `betaCoeff`, `alphaCoeff_three`, `alphaCoeff_five`,
  `betaCoeff_zero_three`, `betaCoeff_zero_five`, `betaCoeff_one_five`,
  `two_pi_pow_mul_betaCoeff_eq_hankelCoeff`, `betaCoeff_zero_add_four`, `betaCoeff_one_add_four`,
  `betaCoeff_add_two_add_four`, `betaCoeff_top_add_four`.
- Remark 4.6: `besselTheta`, `monic_besselTheta`, `natDegree_besselTheta`,
  `eval_besselTheta`.
- Eq. (1.3): `sumOfSquaresSet`, `sumOfSquaresCount`, `sumOfSquaresFinset`,
  `norm_sq_intLatticePoint`, `norm_intLatticePoint_eq_sqrt`, `mem_sumOfSquaresSet_iff_norm_sq`,
  `sum_Icc_sumOfSquaresCount_le_pow_two_mul_sqrt_add_one`,
  `exists_sum_Icc_sumOfSquaresCount_le_rpow`, `summable_sumOfSquaresCount_mul`,
  `tsum_eq_zero_add_tsum_sumOfSquaresCount_mul`, `summable_real_sumOfSquaresCount_mul`,
  `tsum_real_eq_zero_add_tsum_sumOfSquaresCount_mul`,
  `summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_sqrt`,
  `summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_neg_sqrt`.
-/

public section

noncomputable section

open scoped SchwartzMap

namespace Papers.arxiv_2002_02324

section CoeffsAndBessel

open scoped Nat

/-! ### Odd-dimension Fourier coefficients $\alpha_k$ and $\beta_{j,k}$ -/

/-- The origin derivative weight
$\alpha_k = \frac{(-1)^{(k-3)/2}}{(k-2)!!} \left(\frac{1}{2\pi}\right)^{(k-3)/2}$
associated with dimension $k$. -/
def alphaCoeff (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((k - 3) / 2) / ((k - 2)‼ : ℝ) * (1 / (2 * Real.pi)) ^ ((k - 3) / 2)

theorem alphaCoeff_def (k : ℕ) :
    alphaCoeff k =
      (-1 : ℝ) ^ ((k - 3) / 2) / ((k - 2)‼ : ℝ) * (1 / (2 * Real.pi)) ^ ((k - 3) / 2) := by
  rw [alphaCoeff]

/-- The shell derivative weight
$\beta_{j,k} = \frac{(-1)^j (k - j - 3)!}{j! \, (k - 2j - 3)!!}
\left(\frac{1}{2\pi}\right)^{(k-3)/2}$
for derivative order $j$ in dimension $k$. -/
def betaCoeff (j k : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * ((k - j - 3).factorial : ℝ) /
    ((j.factorial : ℝ) * ((k - 2 * j - 3)‼ : ℝ)) * (1 / (2 * Real.pi)) ^ ((k - 3) / 2)

theorem betaCoeff_def (j k : ℕ) :
    betaCoeff j k =
      (-1 : ℝ) ^ j * ((k - j - 3).factorial : ℝ) /
        ((j.factorial : ℝ) * ((k - 2 * j - 3)‼ : ℝ)) * (1 / (2 * Real.pi)) ^ ((k - 3) / 2) := by
  rw [betaCoeff]

/-- Evaluation of $\alpha_k$ at $k = 3$: $\alpha_3 = 1$. -/
@[simp, grind =]
theorem alphaCoeff_three : alphaCoeff 3 = 1 := by
  simp [alphaCoeff]

/-- Evaluation of $\alpha_k$ at $k = 5$: $\alpha_5 = -\frac{1}{6\pi}$. -/
@[simp, grind =]
theorem alphaCoeff_five : alphaCoeff 5 = -(1 / (6 * Real.pi)) := by
  have hdf : (3‼ : ℕ) = 3 := by decide
  rw [alphaCoeff, show (5 - 3) / 2 = 1 by omega, show 5 - 2 = 3 by omega, hdf]
  push_cast
  ring

/-- For every natural number $k$, the coefficient $\alpha_k$ is nonzero. -/
theorem alphaCoeff_ne_zero (k : ℕ) : alphaCoeff k ≠ 0 := by
  rw [alphaCoeff]
  refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
    (pow_ne_zero _ (one_div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  exact Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'

/-- Evaluation of $\beta_{0,3}$: $\beta_{0,3} = 1$. -/
@[simp, grind =]
theorem betaCoeff_zero_three : betaCoeff 0 3 = 1 := by
  simp [betaCoeff]

/-- Evaluation of $\beta_{0,5}$: $\beta_{0,5} = \frac{1}{2\pi}$. -/
@[simp, grind =]
theorem betaCoeff_zero_five : betaCoeff 0 5 = 1 / (2 * Real.pi) := by
  have hfac : (2 : ℕ).factorial = 2 := by decide
  have hdf : (2‼ : ℕ) = 2 := by decide
  rw [betaCoeff, show 5 - 0 - 3 = 2 by omega, show (5 - 3) / 2 = 1 by omega, hfac, hdf]
  simp

/-- Evaluation of $\beta_{1,5}$: $\beta_{1,5} = -\frac{1}{2\pi}$. -/
@[simp, grind =]
theorem betaCoeff_one_five : betaCoeff 1 5 = -(1 / (2 * Real.pi)) := by
  rw [betaCoeff, show 5 - 1 - 3 = 1 by omega, show 5 - 2 * 1 - 3 = 0 by omega,
    show (5 - 3) / 2 = 1 by omega]
  simp

/-- Top-order evaluation $\beta_{n, 2n+3} = (-1)^n (2\pi)^{-n}$. -/
theorem betaCoeff_self (n : ℕ) :
    betaCoeff n (2 * n + 3) = (-1 : ℝ) ^ n * (1 / (2 * Real.pi)) ^ n := by
  rw [betaCoeff, show 2 * n + 3 - n - 3 = n by omega,
    show 2 * n + 3 - 2 * n - 3 = 0 by omega, show (2 * n + 3 - 3) / 2 = n by omega]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [hfac]

/-- Relation between $\beta_{j, 2n+3}$ and the Rayleigh--Hankel polynomial coefficient
$a_{n, n-j} = \frac{(2n-j)!}{(n-j)! \, j!}$ for $j \le n$:
$(2\pi)^n \beta_{j, 2n+3} = (-1)^j \frac{a_{n, n-j}}{2^{n-j}}$. -/
theorem two_pi_pow_mul_betaCoeff_eq_hankelCoeff {n j : ℕ} (hj : j ≤ n) :
    (2 * Real.pi) ^ n * betaCoeff j (2 * n + 3) =
      (-1 : ℝ) ^ j * ((Complex.hankelCoeff n (n - j) : ℝ) / (2 : ℝ) ^ (n - j)) := by
  have h1 : 2 * n + 3 - j - 3 = n + (n - j) := by omega
  have h2 : 2 * n + 3 - 2 * j - 3 = 2 * (n - j) := by omega
  have h3 : (2 * n + 3 - 3) / 2 = n := by omega
  have hhank :
      ((n + (n - j)).factorial : ℝ) =
        (Complex.hankelCoeff n (n - j) : ℝ) * ((n - j).factorial : ℝ) * (j.factorial : ℝ) := by
    have hnat := Complex.hankelCoeff_mul_factorial (n := n) (m := n - j) (Nat.sub_le n j)
    rw [show n - (n - j) = j by omega] at hnat
    exact_mod_cast hnat.symm
  rw [betaCoeff, h1, h2, h3, Nat.doubleFactorial_two_mul, hhank]
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have h2pow : (2 : ℝ) ^ (n - j) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  field_simp [h2pi, hjf, hnjf, h2pow]
  rw [mul_right_comm, ← mul_pow, mul_one_div_cancel h2pi, one_pow, one_mul]

/-- Two-step dimension recurrence for $\beta_{0, k}$:
$\beta_{0, 2n+7} = \frac{2n+3}{2\pi} \beta_{0, 2n+5}$. -/
theorem betaCoeff_zero_add_four (n : ℕ) :
    betaCoeff 0 (2 * n + 7) = ((2 * n + 3 : ℝ) / (2 * Real.pi)) * betaCoeff 0 (2 * n + 5) := by
  have hf7 : (2 * n + 4).factorial = (2 * n + 4)‼ * ((2 * n + 3) * (2 * n + 1)‼) := by
    rw [show 2 * n + 4 = (2 * n + 3) + 1 by omega,
      Nat.factorial_eq_mul_doubleFactorial (2 * n + 3),
      show 2 * n + 3 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two (2 * n + 1)]
  have hf5 : (2 * n + 2).factorial = (2 * n + 2)‼ * (2 * n + 1)‼ := by
    simpa [show (2 * n + 1) + 1 = 2 * n + 2 by omega] using
      Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
  rw [betaCoeff, betaCoeff]
  simp only [Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
    show 2 * n + 7 - 3 = 2 * n + 4 by omega, show 2 * n + 5 - 3 = 2 * n + 2 by omega,
    show (2 * n + 4) / 2 = n + 2 by omega, show (2 * n + 2) / 2 = n + 1 by omega, hf7, hf5]
  have hdf4 : ((2 * n + 4)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hdf2 : ((2 * n + 2)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  push_cast
  rw [pow_succ (1 / (2 * Real.pi)) (n + 1)]
  field_simp [hdf4, hdf2, h2pi]

/-- Two-step dimension recurrence for $\beta_{1, k}$:
$\beta_{1, 2n+7} = \frac{2n+3}{2\pi} \beta_{1, 2n+5}$. -/
theorem betaCoeff_one_add_four (n : ℕ) :
    betaCoeff 1 (2 * n + 7) = ((2 * n + 3 : ℝ) / (2 * Real.pi)) * betaCoeff 1 (2 * n + 5) := by
  have hf7 : (2 * n + 3).factorial = (2 * n + 2)‼ * ((2 * n + 3) * (2 * n + 1)‼) := by
    rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega,
      Nat.factorial_eq_mul_doubleFactorial (2 * n + 2),
      show (2 * n + 2) + 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two (2 * n + 1)]
    ring
  have hf5 : (2 * n + 1).factorial = (2 * n)‼ * (2 * n + 1)‼ := by
    rw [Nat.factorial_eq_mul_doubleFactorial (2 * n), mul_comm]
  rw [betaCoeff, betaCoeff]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul,
    show 2 * n + 7 - 1 - 3 = 2 * n + 3 by omega, show 2 * n + 7 - 2 * 1 - 3 = 2 * n + 2 by omega,
    show (2 * n + 7 - 3) / 2 = n + 2 by omega, show 2 * n + 5 - 1 - 3 = 2 * n + 1 by omega,
    show 2 * n + 5 - 2 * 1 - 3 = 2 * n by omega, show (2 * n + 5 - 3) / 2 = n + 1 by omega,
    hf7, hf5]
  have hdf2 : ((2 * n + 2)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hdf0 : ((2 * n)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  push_cast
  rw [pow_succ (1 / (2 * Real.pi)) (n + 1)]
  field_simp [hdf2, hdf0, h2pi]

/-- Interior two-step recurrence for $\beta_{j+2, 2n+7}$ when $j + 1 \le n$:
$\beta_{j+2, 2n+7} = \frac{2n+3}{2\pi} \beta_{j+2, 2n+5} + \frac{1}{4\pi^2} \beta_{j, 2n+3}$. -/
theorem betaCoeff_add_two_add_four {n j : ℕ} (hj : j + 1 ≤ n) :
    betaCoeff (j + 2) (2 * n + 7) =
      ((2 * n + 3 : ℝ) / (2 * Real.pi)) * betaCoeff (j + 2) (2 * n + 5) +
        betaCoeff j (2 * n + 3) / (4 * Real.pi ^ 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hfac_num :
      (j + 2 * a + 4).factorial =
        (j + 2 * a + 4) * (j + 2 * a + 3) * (j + 2 * a + 2).factorial := by
    rw [show j + 2 * a + 4 = (j + 2 * a + 3) + 1 by omega, Nat.factorial_succ,
      show j + 2 * a + 3 = (j + 2 * a + 2) + 1 by omega, Nat.factorial_succ, mul_assoc]
  have hfac_j : (j + 2).factorial = (j + 2) * (j + 1) * j.factorial := by
    rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j, mul_assoc]
  have hdf : (2 * a + 2)‼ = (2 * a + 2) * (2 * a)‼ := Nat.doubleFactorial_add_two (2 * a)
  rw [betaCoeff, betaCoeff, betaCoeff]
  simp only [show 2 * (j + 1 + a) + 7 - (j + 2) - 3 = j + 2 * a + 4 by omega,
    show 2 * (j + 1 + a) + 7 - 2 * (j + 2) - 3 = 2 * a + 2 by omega,
    show (2 * (j + 1 + a) + 7 - 3) / 2 = j + 1 + a + 2 by omega,
    show 2 * (j + 1 + a) + 5 - (j + 2) - 3 = j + 2 * a + 2 by omega,
    show 2 * (j + 1 + a) + 5 - 2 * (j + 2) - 3 = 2 * a by omega,
    show (2 * (j + 1 + a) + 5 - 3) / 2 = j + 1 + a + 1 by omega,
    show 2 * (j + 1 + a) + 3 - j - 3 = j + 2 * a + 2 by omega,
    show 2 * (j + 1 + a) + 3 - 2 * j - 3 = 2 * a + 2 by omega,
    show (2 * (j + 1 + a) + 3 - 3) / 2 = j + 1 + a by omega,
    pow_add (-1 : ℝ) j 2, neg_one_sq, mul_one, hfac_num, hfac_j, hdf]
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
  have ha2 : (2 * (a : ℝ) + 2) ≠ 0 := by positivity
  have hdfa : ((2 * a)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  rw [pow_add (1 / (2 * Real.pi)) (j + 1 + a) 2, pow_add (1 / (2 * Real.pi)) (j + 1 + a) 1,
    pow_one]
  field_simp [hjf, hj1, hj2, ha2, hdfa, hpi]
  ring

/-- Top-index two-step recurrence $\beta_{n+2, 2n+7} = \frac{1}{4\pi^2} \beta_{n, 2n+3}$. -/
theorem betaCoeff_top_add_four (n : ℕ) :
    betaCoeff (n + 2) (2 * n + 7) = betaCoeff n (2 * n + 3) / (4 * Real.pi ^ 2) := by
  rw [show 2 * n + 7 = 2 * (n + 2) + 3 by omega, betaCoeff_self (n + 2), betaCoeff_self n,
    pow_add (-1 : ℝ) n 2, neg_one_sq, mul_one, pow_add _ n 2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### Bessel polynomials $\theta_n(z)$ -/

/-- The sequence of Bessel polynomials $\theta_n(z) \in \mathbb{C}[z]$ defined recursively by
$\theta_0(z) = 1$, $\theta_1(z) = z + 1$, and
$\theta_{n+2}(z) = (2n + 3)\theta_{n+1}(z) + z^2 \theta_n(z)$. -/
def besselTheta : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | n + 2 => ((2 * (n : ℂ) + 3) • besselTheta (n + 1)) + Polynomial.X ^ 2 * besselTheta n

@[simp, grind =]
theorem besselTheta_zero : besselTheta 0 = 1 := by rw [besselTheta]

@[simp, grind =]
theorem besselTheta_one : besselTheta 1 = Polynomial.X + 1 := by rw [besselTheta]

@[simp, grind =]
theorem besselTheta_add_two (n : ℕ) :
    besselTheta (n + 2) =
      ((2 * (n : ℂ) + 3) • besselTheta (n + 1)) + Polynomial.X ^ 2 * besselTheta n := by
  rw [besselTheta]

theorem besselTheta_def (n : ℕ) :
    besselTheta n = match n with
      | 0 => 1
      | 1 => Polynomial.X + 1
      | m + 2 => ((2 * (m : ℂ) + 3) • besselTheta (m + 1)) + Polynomial.X ^ 2 * besselTheta m := by
  rcases n with _ | _ | m
  · exact besselTheta_zero
  · exact besselTheta_one
  · exact besselTheta_add_two m

private lemma monic_and_natDegree_besselTheta :
    ∀ n : ℕ, (besselTheta n).Monic ∧ (besselTheta n).natDegree = n
  | 0 => by rw [besselTheta_zero]; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  | 1 => by rw [besselTheta_one]; exact ⟨Polynomial.monic_X_add_C 1, Polynomial.natDegree_X_add_C 1⟩
  | n + 2 => by
      obtain ⟨hm0, hd0⟩ := monic_and_natDegree_besselTheta n
      obtain ⟨_, hd1⟩ := monic_and_natDegree_besselTheta (n + 1)
      have hx2_monic : (Polynomial.X ^ 2 * besselTheta n).Monic :=
        (Polynomial.monic_X_pow 2).mul hm0
      have hx2_deg : (Polynomial.X ^ 2 * besselTheta n).natDegree = n + 2 := by
        rw [(Polynomial.monic_X_pow 2).natDegree_mul hm0, Polynomial.natDegree_X_pow, hd0]
        omega
      have hlt :
          ((2 * (n : ℂ) + 3) • besselTheta (n + 1)).natDegree <
            (Polynomial.X ^ 2 * besselTheta n).natDegree := by
        have hle := Polynomial.natDegree_smul_le (2 * (n : ℂ) + 3) (besselTheta (n + 1))
        omega
      rw [besselTheta_add_two]
      exact ⟨by rw [add_comm]; exact hx2_monic.add_of_left (Polynomial.degree_lt_degree hlt),
        (Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt).trans hx2_deg⟩

/-- Every Bessel polynomial $\theta_n$ is monic. -/
theorem monic_besselTheta (n : ℕ) : (besselTheta n).Monic :=
  (monic_and_natDegree_besselTheta n).1

/-- The $n$-th Bessel polynomial $\theta_n$ has exact degree $n$. -/
theorem natDegree_besselTheta (n : ℕ) : (besselTheta n).natDegree = n :=
  (monic_and_natDegree_besselTheta n).2

/-- Explicit expansion of the Bessel polynomial $\theta_n(z)$ in terms of $\beta_{j, 2n+3}$:
$\theta_n(z) = (2\pi)^n \sum_{j=0}^n \beta_{j, 2n+3} (-z)^j$. -/
theorem eval_besselTheta :
    ∀ (n : ℕ) (z : ℂ),
      (besselTheta n).eval z =
        (2 * Real.pi : ℂ) ^ n *
          ∑ j ∈ Finset.range (n + 1), (betaCoeff j (2 * n + 3) : ℂ) * (-z) ^ j
  | 0, z => by simp
  | 1, z => by
      simp only [besselTheta_one, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        pow_one, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, pow_zero, mul_one, betaCoeff_zero_five, betaCoeff_one_five, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
      ring
  | n + 2, z => by
      have ih0 := eval_besselTheta n z
      have ih1 := eval_besselTheta (n + 1) z
      rw [besselTheta_add_two, Polynomial.smul_eq_C_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ih1, ih0]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      let g (m j : ℕ) : ℂ := (betaCoeff j (2 * m + 3) : ℂ) * (-z) ^ j
      change (2 * (n : ℂ) + 3) *
            ((2 * Real.pi : ℂ) ^ (n + 1) * ∑ j ∈ Finset.range (n + 2), g (n + 1) j) +
          z ^ 2 * ((2 * Real.pi : ℂ) ^ n * ∑ j ∈ Finset.range (n + 1), g n j) =
        (2 * Real.pi : ℂ) ^ (n + 2) * ∑ j ∈ Finset.range (n + 3), g (n + 2) j
      have hsplit2 : ∑ j ∈ Finset.range (n + 3), g (n + 2) j =
          g (n + 2) 0 + g (n + 2) 1 +
            (∑ j ∈ Finset.range n, g (n + 2) (j + 2)) + g (n + 2) (n + 2) := by
        rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ' _ (n + 1),
          Finset.sum_range_succ' _ n]
        ring
      have hsplit1 : ∑ j ∈ Finset.range (n + 2), g (n + 1) j =
          g (n + 1) 0 + g (n + 1) 1 + ∑ j ∈ Finset.range n, g (n + 1) (j + 2) := by
        rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ n]
        ring
      have hsplit0 : ∑ j ∈ Finset.range (n + 1), g n j =
          (∑ j ∈ Finset.range n, g n j) + g n n := Finset.sum_range_succ _ n
      have h0 : (2 * Real.pi : ℂ) ^ (n + 2) * g (n + 2) 0 =
          (2 * (n : ℂ) + 3) * (2 * Real.pi : ℂ) ^ (n + 1) * g (n + 1) 0 := by
        dsimp only [g]
        rw [show 2 * (n + 2) + 3 = 2 * n + 7 by omega, show 2 * (n + 1) + 3 = 2 * n + 5 by omega,
          betaCoeff_zero_add_four n]
        push_cast
        rw [pow_succ (2 * (Real.pi : ℂ)) (n + 1)]
        field_simp [hpi]
      have h1 : (2 * Real.pi : ℂ) ^ (n + 2) * g (n + 2) 1 =
          (2 * (n : ℂ) + 3) * (2 * Real.pi : ℂ) ^ (n + 1) * g (n + 1) 1 := by
        dsimp only [g]
        rw [show 2 * (n + 2) + 3 = 2 * n + 7 by omega, show 2 * (n + 1) + 3 = 2 * n + 5 by omega,
          betaCoeff_one_add_four n]
        push_cast
        rw [pow_succ (2 * (Real.pi : ℂ)) (n + 1)]
        field_simp [hpi]
      have htop : (2 * Real.pi : ℂ) ^ (n + 2) * g (n + 2) (n + 2) =
          z ^ 2 * (2 * Real.pi : ℂ) ^ n * g n n := by
        dsimp only [g]
        rw [show 2 * (n + 2) + 3 = 2 * n + 7 by omega, betaCoeff_top_add_four n]
        push_cast
        rw [pow_add (2 * (Real.pi : ℂ)) n 2, pow_add (-z) n 2]
        field_simp [hpi]
        ring
      have hmid :
          (2 * Real.pi : ℂ) ^ (n + 2) * (∑ j ∈ Finset.range n, g (n + 2) (j + 2)) =
            (2 * (n : ℂ) + 3) * (2 * Real.pi : ℂ) ^ (n + 1) *
                (∑ j ∈ Finset.range n, g (n + 1) (j + 2)) +
              z ^ 2 * (2 * Real.pi : ℂ) ^ n * (∑ j ∈ Finset.range n, g n j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j + 1 ≤ n := Finset.mem_range.mp hj
        dsimp only [g]
        rw [show 2 * (n + 2) + 3 = 2 * n + 7 by omega, show 2 * (n + 1) + 3 = 2 * n + 5 by omega,
          betaCoeff_add_two_add_four hj_le]
        push_cast
        rw [pow_add (2 * (Real.pi : ℂ)) n 2, pow_succ (2 * (Real.pi : ℂ)) n, pow_add (-z) j 2]
        field_simp [hpi]
        ring
      rw [hsplit2, hsplit1, hsplit0]
      linear_combination -h0 - h1 - hmid - htop

end CoeffsAndBessel

/-! ### Sum-of-$k$-squares representations $r_k(n)$ and lattice shell partitions -/

/-- The integer lattice sphere $\{m \in \mathbb{Z}^k : \sum_{i=1}^k m_i^2 = n\}$ of norm-squared
$n$. -/
def sumOfSquaresSet (k n : ℕ) : Set (Fin k → ℤ) :=
  {m : Fin k → ℤ | ∑ i : Fin k, (m i) ^ 2 = (n : ℤ)}

theorem sumOfSquaresSet_def (k n : ℕ) :
    sumOfSquaresSet k n = {m : Fin k → ℤ | ∑ i : Fin k, (m i) ^ 2 = (n : ℤ)} := by
  rw [sumOfSquaresSet]

@[simp, grind =]
theorem mem_sumOfSquaresSet {k n : ℕ} {m : Fin k → ℤ} :
    m ∈ sumOfSquaresSet k n ↔ ∑ i : Fin k, (m i) ^ 2 = (n : ℤ) := by
  rw [sumOfSquaresSet]; rfl

/-- The sum-of-$k$-squares counting function
$r_k(n) = \#\{m \in \mathbb{Z}^k : \sum_{i=1}^k m_i^2 = n\}$. -/
def sumOfSquaresCount (k n : ℕ) : ℕ :=
  (sumOfSquaresSet k n).ncard

theorem sumOfSquaresCount_def (k n : ℕ) :
    sumOfSquaresCount k n = (sumOfSquaresSet k n).ncard := by
  rw [sumOfSquaresCount]

/-- The squared Euclidean norm of an integer lattice point $m \in \mathbb{Z}^k$ equals
$\sum_{i=1}^k m_i^2$. -/
theorem norm_sq_intLatticePoint {k : ℕ} (m : Fin k → ℤ) :
    ‖MeasureTheory.intLatticePoint m‖ ^ 2 = ∑ i : Fin k, ((m i : ℝ) ^ 2) := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-- Characterization of `sumOfSquaresSet k n` via the squared Euclidean norm of
`MeasureTheory.intLatticePoint`. -/
theorem mem_sumOfSquaresSet_iff_norm_sq {k n : ℕ} {m : Fin k → ℤ} :
    m ∈ sumOfSquaresSet k n ↔ ‖MeasureTheory.intLatticePoint m‖ ^ 2 = (n : ℝ) := by
  rw [norm_sq_intLatticePoint, mem_sumOfSquaresSet]
  exact_mod_cast Iff.rfl

/-- Every lattice vector $m \in \mathbb{Z}^k$ with $\sum_{i=1}^k m_i^2 = n$ has Euclidean norm
$\sqrt{n}$. -/
theorem norm_intLatticePoint_eq_sqrt {k n : ℕ} {m : Fin k → ℤ} (hm : m ∈ sumOfSquaresSet k n) :
    ‖MeasureTheory.intLatticePoint m‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg _), mem_sumOfSquaresSet_iff_norm_sq.mp hm]

/-- Bounding cube `[-\lfloor\sqrt{N}\rfloor, \lfloor\sqrt{N}\rfloor]^k` containing all lattice
points with squared norm at most `N`. -/
private def latticeBoxFinset (k N : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)

private lemma mem_latticeBoxFinset_of_sum_sq_le {k N : ℕ} {m : Fin k → ℤ}
    (hm : ∑ i : Fin k, (m i) ^ 2 ≤ (N : ℤ)) :
    m ∈ latticeBoxFinset k N := by
  rw [latticeBoxFinset, Fintype.mem_piFinset]
  intro i
  have hi_sq : (m i) ^ 2 ≤ (N : ℤ) :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (m j)) (Finset.mem_univ i)).trans hm
  have hnat_sq : (m i).natAbs * (m i).natAbs ≤ N := by
    have hcast : (((m i).natAbs * (m i).natAbs : ℕ) : ℤ) = (m i) ^ 2 := by
      simp [sq]
    exact_mod_cast hcast.trans_le hi_sq
  have hnat_le : (m i).natAbs ≤ Nat.sqrt N := Nat.le_sqrt.mpr hnat_sq
  have habs : |m i| ≤ (Nat.sqrt N : ℤ) := by
    simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr hnat_le)
  exact Finset.mem_Icc.mpr (abs_le.mp habs)

private lemma card_latticeBoxFinset (k N : ℕ) :
    (latticeBoxFinset k N).card = (2 * Nat.sqrt N + 1) ^ k := by
  rw [latticeBoxFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- For every dimension $k$ and radius-squared $n$, the integer lattice sphere
`sumOfSquaresSet k n` is finite. -/
theorem finite_sumOfSquaresSet (k n : ℕ) : (sumOfSquaresSet k n).Finite :=
  (latticeBoxFinset k n).finite_toSet.subset fun _ hm ↦
    mem_latticeBoxFinset_of_sum_sq_le (mem_sumOfSquaresSet.mp hm).le

/-- The finite set of lattice vectors $m \in \mathbb{Z}^k$ satisfying $\sum_{i=1}^k m_i^2 = n$. -/
def sumOfSquaresFinset (k n : ℕ) : Finset (Fin k → ℤ) :=
  (finite_sumOfSquaresSet k n).toFinset

theorem sumOfSquaresFinset_def (k n : ℕ) :
    sumOfSquaresFinset k n = (finite_sumOfSquaresSet k n).toFinset := by
  rw [sumOfSquaresFinset]

@[simp, grind =]
theorem mem_sumOfSquaresFinset {k n : ℕ} {m : Fin k → ℤ} :
    m ∈ sumOfSquaresFinset k n ↔ m ∈ sumOfSquaresSet k n :=
  Set.Finite.mem_toFinset _

@[simp, grind =]
theorem card_sumOfSquaresFinset (k n : ℕ) :
    (sumOfSquaresFinset k n).card = sumOfSquaresCount k n := by
  rw [sumOfSquaresFinset, sumOfSquaresCount,
    Set.ncard_eq_toFinset_card _ (finite_sumOfSquaresSet k n)]

/-- The $0$-radius lattice sphere in $\mathbb{Z}^k$ consists solely of the origin. -/
theorem sumOfSquaresSet_zero_right (k : ℕ) : sumOfSquaresSet k 0 = {0} := by
  ext m
  simp only [mem_sumOfSquaresSet, Nat.cast_zero, Set.mem_singleton_iff]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (m i))]
  simp [funext_iff]

/-- The finset of representations of $0$ as a sum of $k$ squares is $\{0\}$. -/
theorem sumOfSquaresFinset_zero_right (k : ℕ) : sumOfSquaresFinset k 0 = {0} := by
  ext m
  simp [sumOfSquaresSet_zero_right]

/-- Every dimension $k$ admits a unique representation of $0$ as a sum of $k$ squares:
$r_k(0) = 1$. -/
@[simp, grind =]
theorem sumOfSquaresCount_zero_right (k : ℕ) : sumOfSquaresCount k 0 = 1 := by
  rw [← card_sumOfSquaresFinset, sumOfSquaresFinset_zero_right, Finset.card_singleton]

/-- In dimension $0$, no positive integer $n + 1$ is a sum of $0$ squares:
$r_0(n + 1) = 0$. -/
@[simp, grind =]
theorem sumOfSquaresCount_zero_left_succ (n : ℕ) : sumOfSquaresCount 0 (n + 1) = 0 := by
  have hempty : sumOfSquaresSet 0 (n + 1) = ∅ := by
    ext m
    simp only [mem_sumOfSquaresSet, Finset.univ_eq_empty, Finset.sum_empty,
      Set.mem_empty_iff_false, iff_false]
    omega
  rw [sumOfSquaresCount, hempty, Set.ncard_empty]

private def signedBasisVec {k : ℕ} (p : Fin k × Bool) : Fin k → ℤ :=
  Pi.single p.1 (if p.2 then 1 else -1)

private lemma signedBasisVec_injective (k : ℕ) :
    Function.Injective (signedBasisVec (k := k)) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hval := congr_fun h i₁
  simp only [signedBasisVec, Pi.single_eq_same] at hval
  have hi : i₁ = i₂ := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hval
    cases b₁ <;> simp at hval
  subst hi
  rw [Pi.single_eq_same] at hval
  cases b₁ <;> cases b₂ <;> simp at hval ⊢

private lemma range_signedBasisVec_eq (k : ℕ) :
    Set.range (signedBasisVec (k := k)) = sumOfSquaresSet k 1 := by
  ext m
  simp only [Set.mem_range, Prod.exists, mem_sumOfSquaresSet, Nat.cast_one]
  refine ⟨?_, fun hm ↦ ?_⟩
  · rintro ⟨i, b, rfl⟩
    rw [Finset.sum_eq_single i]
    · cases b <;> simp [signedBasisVec]
    · intro j _ hne
      simp [signedBasisVec, Pi.single_eq_of_ne hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hm]; norm_num)
    have hzero : ∀ j : Fin k, j ≠ i → m j = 0 := by
      intro j hj
      by_contra hmj
      have hi1 : (1 : ℤ) ≤ (m i) ^ 2 := by
        have hpos : 0 < (m i) ^ 2 := lt_of_le_of_ne (sq_nonneg (m i)) hi_ne.symm
        omega
      have hj1 : (1 : ℤ) ≤ (m j) ^ 2 := by
        have hpos : 0 < (m j) ^ 2 := lt_of_le_of_ne (sq_nonneg (m j)) (pow_ne_zero 2 hmj).symm
        omega
      have hpair : (m i) ^ 2 + (m j) ^ 2 ≤ ∑ l : Fin k, (m l) ^ 2 :=
        Finset.add_le_sum (fun l _ ↦ sq_nonneg (m l))
          (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
      omega
    have hmi_sq : (m i) ^ 2 = 1 := by
      rw [← hm, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hzero j hj])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rcases sq_eq_one_iff.mp hmi_sq with hmi | hmi
    · refine ⟨i, true, ?_⟩
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [signedBasisVec, hmi]
      · simp [signedBasisVec, Pi.single_eq_of_ne hj, hzero j hj]
    · refine ⟨i, false, ?_⟩
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [signedBasisVec, hmi]
      · simp [signedBasisVec, Pi.single_eq_of_ne hj, hzero j hj]

/-- The number of representations of $1$ as a sum of $k$ squares equals $2k$ (the signed standard
basis vectors $\pm e_i$). -/
theorem sumOfSquaresCount_one_right (k : ℕ) : sumOfSquaresCount k 1 = 2 * k := by
  rw [sumOfSquaresCount, ← range_signedBasisVec_eq k, ← Set.image_univ,
    Set.ncard_image_of_injective Set.univ (signedBasisVec_injective k), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Concrete evaluation $r_1(1) = 2$. -/
@[simp, grind =]
theorem sumOfSquaresCount_one_one : sumOfSquaresCount 1 1 = 2 :=
  sumOfSquaresCount_one_right 1

/-- Concrete evaluation $r_3(1) = 6$. -/
@[simp, grind =]
theorem sumOfSquaresCount_three_one : sumOfSquaresCount 3 1 = 6 :=
  sumOfSquaresCount_one_right 3

/-- Concrete evaluation $r_5(1) = 10$. -/
@[simp, grind =]
theorem sumOfSquaresCount_five_one : sumOfSquaresCount 5 1 = 10 :=
  sumOfSquaresCount_one_right 5

/-- Single-shell upper bound $r_k(n) \le (2\lfloor\sqrt{n}\rfloor + 1)^k$. -/
theorem sumOfSquaresCount_le_pow_two_mul_sqrt_add_one (k n : ℕ) :
    sumOfSquaresCount k n ≤ (2 * Nat.sqrt n + 1) ^ k := by
  rw [← card_sumOfSquaresFinset, ← card_latticeBoxFinset k n]
  exact Finset.card_le_card fun m hm ↦
    mem_latticeBoxFinset_of_sum_sq_le (mem_sumOfSquaresSet.mp (mem_sumOfSquaresFinset.mp hm)).le

/-- Cumulative shell-count upper bound
$\sum_{n=1}^N r_k(n) \le (2\lfloor\sqrt{N}\rfloor + 1)^k$. -/
theorem sum_Icc_sumOfSquaresCount_le_pow_two_mul_sqrt_add_one (k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, sumOfSquaresCount k n ≤ (2 * Nat.sqrt N + 1) ^ k := by
  have hdisj :
      (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint (sumOfSquaresFinset k) := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm₁ hm₂
    apply hne
    have h₁ := mem_sumOfSquaresSet.mp (mem_sumOfSquaresFinset.mp hm₁)
    have h₂ := mem_sumOfSquaresSet.mp (mem_sumOfSquaresFinset.mp hm₂)
    exact_mod_cast h₁.symm.trans h₂
  have hcard :
      ((Finset.Icc 1 N).biUnion (sumOfSquaresFinset k)).card =
        ∑ n ∈ Finset.Icc 1 N, sumOfSquaresCount k n := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun n _ ↦ card_sumOfSquaresFinset k n
  rw [← hcard, ← card_latticeBoxFinset k N]
  refine Finset.card_le_card fun m hm ↦ ?_
  obtain ⟨n, hnIcc, hmn⟩ := Finset.mem_biUnion.mp hm
  have hle : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hnIcc).2
  exact mem_latticeBoxFinset_of_sum_sq_le
    ((mem_sumOfSquaresSet.mp (mem_sumOfSquaresFinset.mp hmn)).le.trans hle)

/-- Explicit polynomial shell-sum growth bound: for $1 \le N$,
$\sum_{n=1}^N r_k(n) \le 3^k N^{k/2}$. -/
theorem sum_Icc_sumOfSquaresCount_le_three_pow_mul_rpow (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (sumOfSquaresCount k n : ℝ)) ≤
      (3 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hbox :
      (∑ n ∈ Finset.Icc 1 N, (sumOfSquaresCount k n : ℝ)) ≤
        ((2 * Nat.sqrt N + 1 : ℝ)) ^ k := by
    exact_mod_cast sum_Icc_sumOfSquaresCount_le_pow_two_mul_sqrt_add_one k N
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have hone_le : (1 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hbase : (2 * Nat.sqrt N + 1 : ℝ) ≤ 3 * Real.sqrt N := by linarith
  have hpow_eq : (Real.sqrt N) ^ k = (N : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    ring_nf
  calc (∑ n ∈ Finset.Icc 1 N, (sumOfSquaresCount k n : ℝ))
      ≤ (2 * Nat.sqrt N + 1 : ℝ) ^ k := hbox
    _ ≤ (3 * Real.sqrt N) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = (3 : ℝ) ^ k * (Real.sqrt N) ^ k := mul_pow _ _ _
    _ = (3 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 2) := by rw [hpow_eq]

/-- Polynomial upper bound for the cumulative sum-of-$k$-squares count: there exists $C > 0$
such that $\sum_{n=1}^N r_k(n) \le C N^{k/2}$ for every $N \ge 1$. -/
theorem exists_sum_Icc_sumOfSquaresCount_le_rpow (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, (sumOfSquaresCount k n : ℝ)) ≤ C * (N : ℝ) ^ ((k : ℝ) / 2) :=
  ⟨(3 : ℝ) ^ k, by positivity, fun _ hN ↦ sum_Icc_sumOfSquaresCount_le_three_pow_mul_rpow k hN⟩

private def sqNormNat {k : ℕ} (m : Fin k → ℤ) : ℕ :=
  (∑ i : Fin k, (m i) ^ 2).toNat

private lemma preimage_sqNormNat_eq (k r : ℕ) :
    sqNormNat ⁻¹' {r} = sumOfSquaresSet k r := by
  ext m
  simp only [Set.mem_preimage, Set.mem_singleton_iff, sqNormNat, mem_sumOfSquaresSet]
  have hnn : 0 ≤ ∑ i : Fin k, (m i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (m i)
  exact ⟨fun h ↦ by rw [← h, Int.toNat_of_nonneg hnn],
    fun h ↦ by rw [h, Int.toNat_natCast]⟩

private lemma hasSum_shell_partition_nsmul {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] {k : ℕ} {F : (Fin k → ℤ) → E}
    {c : ℕ → E} (hF : Summable F)
    (hc : ∀ n : ℕ, ∀ m ∈ sumOfSquaresSet k (n + 1), F m = c n) :
    HasSum (fun r : ℕ ↦ match r with
        | 0 => F 0
        | n + 1 => sumOfSquaresCount k (n + 1) • c n)
      (∑' m : Fin k → ℤ, F m) := by
  have hfib := hF.hasSum.tsum_fiberwise (sqNormNat (k := k))
  refine hfib.congr_fun fun r ↦ ?_
  rcases r with _ | n
  · have hsub : sqNormNat ⁻¹' {(0 : ℕ)} = ({0} : Set (Fin k → ℤ)) := by
      rw [preimage_sqNormNat_eq, sumOfSquaresSet_zero_right]
    rw [tsum_congr_set_coe F hsub, tsum_singleton]
  · dsimp only
    have hsub : sqNormNat ⁻¹' {n + 1} = (sumOfSquaresFinset k (n + 1) : Set (Fin k → ℤ)) := by
      rw [preimage_sqNormNat_eq, sumOfSquaresFinset_def, Set.Finite.coe_toFinset]
    rw [tsum_congr_set_coe F hsub, tsum_fintype,
      Finset.sum_congr rfl (fun b _ ↦ hc n b.1 (mem_sumOfSquaresFinset.mp b.2)),
      Finset.sum_const, Finset.card_univ]
    simp only [Finset.coe_sort_coe, Fintype.card_coe, card_sumOfSquaresFinset]

/-- Radial shell summability over $\mathbb{Z}^k$: if $F : \mathbb{Z}^k \to \mathbb{C}$ is summable
and takes the constant value $c(n)$ on each sphere `sumOfSquaresSet k (n + 1)`, then
$n \mapsto r_k(n + 1) c(n)$ is summable. -/
theorem summable_sumOfSquaresCount_mul {k : ℕ} {F : (Fin k → ℤ) → ℂ} {c : ℕ → ℂ}
    (hF : Summable F) (hc : ∀ n : ℕ, ∀ m ∈ sumOfSquaresSet k (n + 1), F m = c n) :
    Summable fun n : ℕ ↦ (sumOfSquaresCount k (n + 1) : ℂ) * c n := by
  have hsum := (hasSum_shell_partition_nsmul hF hc).summable
  have hshift := hsum.comp_injective Nat.succ_injective
  exact hshift.congr fun n ↦ by simp [nsmul_eq_mul]

/-- Radial shell partition of a lattice series over $\mathbb{Z}^k$: if
$F : \mathbb{Z}^k \to \mathbb{C}$ is summable and equals $c(n)$ on `sumOfSquaresSet k (n + 1)`,
then $\sum_{m \in \mathbb{Z}^k} F(m) = F(0) + \sum_{n=0}^\infty r_k(n + 1) c(n)$. -/
theorem tsum_eq_zero_add_tsum_sumOfSquaresCount_mul {k : ℕ} {F : (Fin k → ℤ) → ℂ} {c : ℕ → ℂ}
    (hF : Summable F) (hc : ∀ n : ℕ, ∀ m ∈ sumOfSquaresSet k (n + 1), F m = c n) :
    ∑' m : Fin k → ℤ, F m = F 0 + ∑' n : ℕ, (sumOfSquaresCount k (n + 1) : ℂ) * c n := by
  have hh := hasSum_shell_partition_nsmul hF hc
  rw [← hh.tsum_eq, hh.summable.tsum_eq_zero_add]
  congr 1
  exact tsum_congr fun n ↦ by simp [nsmul_eq_mul]

/-- Real-valued radial shell summability over $\mathbb{Z}^k$: if $F : \mathbb{Z}^k \to \mathbb{R}$
is summable and equals $c(n)$ on `sumOfSquaresSet k (n + 1)`, then $n \mapsto r_k(n + 1) c(n)$ is
summable. -/
theorem summable_real_sumOfSquaresCount_mul {k : ℕ} {F : (Fin k → ℤ) → ℝ} {c : ℕ → ℝ}
    (hF : Summable F) (hc : ∀ n : ℕ, ∀ m ∈ sumOfSquaresSet k (n + 1), F m = c n) :
    Summable fun n : ℕ ↦ (sumOfSquaresCount k (n + 1) : ℝ) * c n := by
  have hsum := (hasSum_shell_partition_nsmul hF hc).summable
  have hshift := hsum.comp_injective Nat.succ_injective
  exact hshift.congr fun n ↦ by simp [nsmul_eq_mul]

/-- Real-valued radial shell partition over $\mathbb{Z}^k$: if $F : \mathbb{Z}^k \to \mathbb{R}$
is summable and equals $c(n)$ on `sumOfSquaresSet k (n + 1)`, then
$\sum_{m \in \mathbb{Z}^k} F(m) = F(0) + \sum_{n=0}^\infty r_k(n + 1) c(n)$. -/
theorem tsum_real_eq_zero_add_tsum_sumOfSquaresCount_mul
    {k : ℕ} {F : (Fin k → ℤ) → ℝ} {c : ℕ → ℝ}
    (hF : Summable F) (hc : ∀ n : ℕ, ∀ m ∈ sumOfSquaresSet k (n + 1), F m = c n) :
    ∑' m : Fin k → ℤ, F m = F 0 + ∑' n : ℕ, (sumOfSquaresCount k (n + 1) : ℝ) * c n := by
  have hh := hasSum_shell_partition_nsmul hF hc
  rw [← hh.tsum_eq, hh.summable.tsum_eq_zero_add]
  congr 1
  exact tsum_congr fun n ↦ by simp [nsmul_eq_mul]

private lemma summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_of_abs
    (k j : ℕ) (s : ℝ) (φ : 𝓢(ℝ, ℂ)) {x : ℕ → ℝ}
    (hx : ∀ n : ℕ, |x n| = Real.sqrt (n + 1)) :
    Summable fun n : ℕ ↦
      (sumOfSquaresCount k (n + 1) : ℝ) * ((n + 1 : ℝ) ^ s) *
        ‖iteratedDeriv j (φ : ℝ → ℂ) (x n)‖ := by
  let M : ℕ := ⌈max s 0⌉₊
  let d : ℕ := k + M + 2
  let C₀ : ℝ := SchwartzMap.seminorm ℝ (2 * d) j φ
  have hp2 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
    have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by omega)
    exact ((summable_nat_add_iff 1).mpr hbase).congr fun n ↦ by push_cast; ring
  refine ((hp2.mul_left ((3 : ℝ) ^ k * C₀)).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_))
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) s))
      (norm_nonneg _)
  · set t : ℝ := (n : ℝ) + 1
    have ht_pos : 0 < t := by positivity
    have ht_ge_one : 1 ≤ t := by simp [t]
    have hcnt_nat : sumOfSquaresCount k (n + 1) ≤ (3 * (n + 1)) ^ k := by
      refine (sumOfSquaresCount_le_pow_two_mul_sqrt_add_one k (n + 1)).trans
        (Nat.pow_le_pow_left ?_ k)
      have hsq := Nat.sqrt_le_self (n + 1)
      omega
    have hcnt : (sumOfSquaresCount k (n + 1) : ℝ) ≤ (3 : ℝ) ^ k * t ^ k := by
      have hcast : (sumOfSquaresCount k (n + 1) : ℝ) ≤ ((3 * (n + 1) : ℕ) : ℝ) ^ k := by
        exact_mod_cast hcnt_nat
      refine hcast.trans_eq ?_
      rw [show ((3 * (n + 1) : ℕ) : ℝ) = 3 * t by simp [t], mul_pow]
    have hrpow : t ^ s ≤ t ^ M := by
      have hsM : s ≤ (M : ℝ) := (le_max_left s 0).trans (Nat.le_ceil _)
      exact (Real.rpow_le_rpow_of_exponent_le ht_ge_one hsM).trans_eq (Real.rpow_natCast t M)
    have hpow_abs : |x n| ^ (2 * d) = t ^ d := by
      rw [hx n, pow_mul, Real.sq_sqrt ht_pos.le]
    have hschwartz : t ^ d * ‖iteratedDeriv j (φ : ℝ → ℂ) (x n)‖ ≤ C₀ := by
      rw [← hpow_abs]
      exact φ.le_seminorm' ℝ (2 * d) j (x n)
    have ht2_pos : 0 < t ^ 2 := by positivity
    rw [mul_one_div, le_div_iff₀ ht2_pos]
    calc (sumOfSquaresCount k (n + 1) : ℝ) * t ^ s *
          ‖iteratedDeriv j (φ : ℝ → ℂ) (x n)‖ * t ^ 2
        ≤ ((3 : ℝ) ^ k * t ^ k) * t ^ M *
            ‖iteratedDeriv j (φ : ℝ → ℂ) (x n)‖ * t ^ 2 := by gcongr
      _ = (3 : ℝ) ^ k * (t ^ d * ‖iteratedDeriv j (φ : ℝ → ℂ) (x n)‖) := by
          have htd : t ^ d = t ^ k * t ^ M * t ^ 2 := by
            dsimp only [d]
            rw [pow_add, pow_add]
          rw [htd]
          ring
      _ ≤ (3 : ℝ) ^ k * C₀ := by gcongr

/-- Rapid decay of Schwartz derivatives along positive square-root shells: for any $k, j \in
\mathbb{N}$, $s \in \mathbb{R}$, and $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, the series
$\sum_{n=0}^\infty r_k(n+1) (n+1)^s \|\varphi^{(j)}(\sqrt{n+1})\|$ is summable. -/
theorem summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_sqrt
    (k j : ℕ) (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℕ ↦
      (sumOfSquaresCount k (n + 1) : ℝ) * ((n + 1 : ℝ) ^ s) *
        ‖iteratedDeriv j (φ : ℝ → ℂ) (Real.sqrt (n + 1))‖ :=
  summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_of_abs k j s φ fun n ↦
    abs_of_nonneg (Real.sqrt_nonneg (n + 1))

/-- Rapid decay of Schwartz derivatives along negative square-root shells: for any $k, j \in
\mathbb{N}$, $s \in \mathbb{R}$, and $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, the series
$\sum_{n=0}^\infty r_k(n+1) (n+1)^s \|\varphi^{(j)}(-\sqrt{n+1})\|$ is summable. -/
theorem summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_neg_sqrt
    (k j : ℕ) (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℕ ↦
      (sumOfSquaresCount k (n + 1) : ℝ) * ((n + 1 : ℝ) ^ s) *
        ‖iteratedDeriv j (φ : ℝ → ℂ) (-Real.sqrt (n + 1))‖ :=
  summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_of_abs k j s φ fun n ↦ by
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg (n + 1))]

end Papers.arxiv_2002_02324
