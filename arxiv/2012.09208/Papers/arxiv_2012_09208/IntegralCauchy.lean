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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_09208.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Integral Formulas, Cauchy-Number Identities, and Computation of Apostol--Daehee Polynomials

This module formalizes Section 3 and Section 4 of Irem Kucukoglu, *"Implementation of computation
formulas for certain classes of Apostol-type polynomials and some properties associated with these
polynomials"*, `arXiv:2012.09208v1`.

In Section 3, we define the real exponential generating kernels $G_{\mathfrak{D}}(t; \lambda)$,
$G_{\mathfrak{D}}(t, x; \lambda)$, and $G_C(t)$, prove their definite integral functional equations
over $[0, 1]$ and $[0, z]$, establish the Cauchy-number integral formulas for the
$\lambda$-Apostol--Daehee polynomials $\mathfrak{D}_n(x; \lambda)$ (along with Choi's normalized
sequence $p_m = b_m(0) / m!$), and connect the termwise-integrated exponential generating series to
the analytic Cauchy product.

In Section 4, we formalize verbatim the three computational formulas for $Y_n(\lambda)$,
$Y_n(x; \lambda)$, and $\mathfrak{D}_n(x; \lambda)$ given in Mathematica, prove their equivalence
with `simsekNumber`, `simsekPolyFun`, and `apostolDaeheePolyFun`, derive the closed-form
expressions for $\mathfrak{D}_0(x; \lambda)$, $\mathfrak{D}_1(x; \lambda)$,
$\mathfrak{D}_2(x; \lambda)$, and $\mathfrak{D}_3(x; \lambda)$, and establish the analytic and
geometric properties illustrated in the paper's plots: continuity with respect to $\lambda$ on
$[3/2, 7/2]$, exact polynomial degree $n$ and positive leading coefficient for all $\lambda > 0$,
strict monotonicity of $\mathfrak{D}_1(x; \lambda)$, strict convexity of
$\mathfrak{D}_2(x; \lambda)$, concrete evaluations at $\lambda = e$ and $\lambda = e^2$, and a
joint intended-domain witness at $(\lambda, z, n) = (3/2, 2, 2)$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_09208.apostolDaeheeNumGenFun`,
  `Papers.arxiv_2012_09208.apostolDaeheeGenFun`,
  `Papers.arxiv_2012_09208.cauchyGenFun`,
  `Papers.arxiv_2012_09208.integral_zero_one_apostolDaeheeGenFun`,
  `Papers.arxiv_2012_09208.integral_zero_one_apostolDaeheeGenFun_eq_mul_cauchyGenFun`,
  `Papers.arxiv_2012_09208.integral_zero_apostolDaeheeGenFun`,
  `Papers.arxiv_2012_09208.integral_zero_apostolDaeheeGenFun_eq_cauchyGenFun`: real generating
  kernels and definite integral functional equations on $[0, 1]$ and $[0, z]$.
- `Papers.arxiv_2012_09208.integral_zero_one_apostolDaeheePolyFun`,
  `Papers.arxiv_2012_09208.hasSum_integral_zero_one_apostolDaeheePolyFun_div_factorial`,
  `Papers.arxiv_2012_09208.choiCoeff`,
  `Papers.arxiv_2012_09208.factorial_mul_choiCoeff`,
  `Papers.arxiv_2012_09208.integral_zero_one_apostolDaeheePolyFun_eq_sum_choiCoeff`,
  `Papers.arxiv_2012_09208.integral_zero_apostolDaeheePolyFun`: unit-interval and
  variable-endpoint Cauchy-number integral formulas for $\mathfrak{D}_n(x; \lambda)$ and Choi's
  normalized sequence.
- `Papers.arxiv_2012_09208.yNumImpl`, `Papers.arxiv_2012_09208.yPolyImpl`,
  `Papers.arxiv_2012_09208.dPolyImpl`,
  `Papers.arxiv_2012_09208.yNumImpl_eq_simsekNumber`,
  `Papers.arxiv_2012_09208.yPolyImpl_eq_simsekPolyFun`,
  `Papers.arxiv_2012_09208.dPolyImpl_eq_apostolDaeheePolyFun`: computational formulas for Simsek
  and $\lambda$-Apostol--Daehee sequences and equivalence theorems.
- `Papers.arxiv_2012_09208.apostolDaeheePolyFun_zero`,
  `Papers.arxiv_2012_09208.apostolDaeheePolyFun_one`,
  `Papers.arxiv_2012_09208.apostolDaeheePolyFun_two`,
  `Papers.arxiv_2012_09208.apostolDaeheePolyFun_three`,
  `Papers.arxiv_2012_09208.continuousOn_apostolDaeheePolyFun_Icc`,
  `Papers.arxiv_2012_09208.natDegree_apostolDaeheePoly`,
  `Papers.arxiv_2012_09208.leadingCoeff_apostolDaeheePoly_pos`,
  `Papers.arxiv_2012_09208.strictMono_apostolDaeheePolyFun_one`,
  `Papers.arxiv_2012_09208.strictConvexOn_apostolDaeheePolyFun_two`,
  `Papers.arxiv_2012_09208.exists_integralCauchy_witness`: closed-form low-degree polynomials,
  qualitative plot properties, $\lambda \in \{e, e^2\}$ specializations, and joint witness.

## Source correspondence

Source file: `Arxiv2020Kucukoglu.tex` (`arXiv:2012.09208v1`,
Sections 3--4, lines 496--656):

- Section 3, Eqs. (3.1)--(3.5) (lines 501--519):
  `apostolDaeheeNumGenFun`, `apostolDaeheeGenFun`, `cauchyGenFun`,
  `integral_zero_one_apostolDaeheeGenFun`,
  `integral_zero_one_apostolDaeheeGenFun_eq_mul_cauchyGenFun`,
  `hasSum_integral_zero_one_apostolDaeheePolyFun_div_factorial`.
- Theorem 4 (, Eq. (3.6), lines 520--525):
  `integral_zero_one_apostolDaeheePolyFun`, `integral_zero_one_eval_apostolDaeheePoly`.
- Remark 2 (lines 527--541): `choiCoeff`, `factorial_mul_choiCoeff`,
  `integral_zero_one_apostolDaeheePolyFun_eq_sum_choiCoeff`.
- Section 3, Eqs. (3.7)--(3.9) and Theorem 5 (Eq. (3.10), lines 543--567):
  `integral_zero_apostolDaeheeGenFun`, `integral_zero_apostolDaeheeGenFun_eq_cauchyGenFun`,
  `integral_zero_apostolDaeheePolyFun`, `integral_zero_eval_apostolDaeheePoly`.
- Section 4, Implementations 1--3 (,
  , , lines 574--586): `yNumImpl`, `yPolyImpl`, `dPolyImpl`,
  `yNumImpl_eq_simsekNumber`, `yPolyImpl_eq_simsekPolyFun`, `dPolyImpl_eq_apostolDaeheePolyFun`.
- Section 4, low-degree evaluations (lines 588--596): `apostolDaeheePolyFun_zero`,
  `apostolDaeheePolyFun_one`, `apostolDaeheePolyFun_two`, `apostolDaeheePolyFun_three`.
- Section 4, Figures 1--4 (--, lines 598--656):
  `continuousOn_apostolDaeheePolyFun`, `continuousOn_apostolDaeheePolyFun_Icc`,
  `apostolDaeheeNumber_zero_pos`, `natDegree_apostolDaeheePoly`,
  `leadingCoeff_apostolDaeheePoly_pos`, `strictMono_apostolDaeheePolyFun_one`,
  `strictConvexOn_apostolDaeheePolyFun_two`, `apostolDaeheePolyFun_zero_exp_one`,
  `apostolDaeheePolyFun_one_exp_one`, `apostolDaeheePolyFun_two_exp_one`,
  `apostolDaeheePolyFun_zero_exp_two`, `apostolDaeheePolyFun_one_exp_two`,
  `apostolDaeheePolyFun_two_exp_two`, `exists_integralCauchy_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2012_09208

/-! ### 1. Real generating kernels and Taylor-series bridges -/

/-- Real exponential generating function
$G_{\mathfrak{D}}(t; \lambda)
= \frac{\log \lambda + \log(1 + \lambda t)}{\lambda(1 + \lambda t) - 1}$
of the $\lambda$-Apostol--Daehee numbers $\mathfrak{D}_n(\lambda)$. -/
def apostolDaeheeNumGenFun (t lam : ℝ) : ℝ :=
  (Real.log lam + Real.log (1 + lam * t)) / (lam * (1 + lam * t) - 1)

/-- Definitional unfolding of `apostolDaeheeNumGenFun`. -/
theorem apostolDaeheeNumGenFun_def (t lam : ℝ) :
    apostolDaeheeNumGenFun t lam =
      (Real.log lam + Real.log (1 + lam * t)) / (lam * (1 + lam * t) - 1) := rfl

/-- Real exponential generating function
$G_{\mathfrak{D}}(t, x; \lambda) = G_{\mathfrak{D}}(t; \lambda)\, (1 + \lambda t)^x$ of the
$\lambda$-Apostol--Daehee polynomials $\mathfrak{D}_n(x; \lambda)$. -/
def apostolDaeheeGenFun (t x lam : ℝ) : ℝ :=
  apostolDaeheeNumGenFun t lam * (1 + lam * t) ^ x

/-- Definitional unfolding of `apostolDaeheeGenFun`. -/
theorem apostolDaeheeGenFun_def (t x lam : ℝ) :
    apostolDaeheeGenFun t x lam = apostolDaeheeNumGenFun t lam * (1 + lam * t) ^ x := rfl

/-- Evaluating `apostolDaeheeGenFun` at $x = 0$ recovers `apostolDaeheeNumGenFun`. -/
@[simp, grind =]
theorem apostolDaeheeGenFun_zero_middle (t lam : ℝ) :
    apostolDaeheeGenFun t 0 lam = apostolDaeheeNumGenFun t lam := by
  rw [apostolDaeheeGenFun_def, Real.rpow_zero, mul_one]

/-- Real exponential generating function $G_C(t) = \frac{t}{\log(t + 1)}$ of the Cauchy numbers
$b_n(0)$. -/
def cauchyGenFun (t : ℝ) : ℝ :=
  t / Real.log (t + 1)

/-- Definitional unfolding of `cauchyGenFun`. -/
theorem cauchyGenFun_def (t : ℝ) :
    cauchyGenFun t = t / Real.log (t + 1) := rfl

/-- Exponential generating series expansion of `apostolDaeheeNumGenFun t lam` for $\lambda > 0$,
$\lambda \neq 1$, $|\lambda t| < 1$, and $|\lambda^2 t| < |\lambda - 1|$. -/
theorem hasSum_apostolDaeheeNumber_div_factorial_eq_genFun {lam t : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) (hlt : |lam * t| < 1) (ht : |lam ^ 2 * t| < |lam - 1|) :
    HasSum (fun n : ℕ ↦ apostolDaeheeNumber n lam * (t ^ n / (n.factorial : ℝ)))
      (apostolDaeheeNumGenFun t lam) := by
  rw [apostolDaeheeNumGenFun_def]
  exact hasSum_apostolDaeheeNumber_div_factorial hlam hlam1 hlt ht

/-- Exponential generating series expansion of `apostolDaeheeGenFun t x lam` for $\lambda > 0$,
$\lambda \neq 1$, $|\lambda t| < 1$, and $|\lambda^2 t| < |\lambda - 1|$. -/
theorem hasSum_apostolDaeheePolyFun_div_factorial_eq_genFun {lam x t : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) (hlt : |lam * t| < 1) (ht : |lam ^ 2 * t| < |lam - 1|) :
    HasSum (fun n : ℕ ↦ apostolDaeheePolyFun n x lam * (t ^ n / (n.factorial : ℝ)))
      (apostolDaeheeGenFun t x lam) := by
  rw [apostolDaeheeGenFun_def, apostolDaeheeNumGenFun_def]
  exact hasSum_apostolDaeheePolyFun_div_factorial hlam hlam1 hlt ht

/-- Exponential generating series expansion of `cauchyGenFun t` on $(-1, 1) \setminus \{0\}$. -/
theorem hasSum_cauchyNumber_div_factorial_eq_genFun {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ cauchyNumber n * (t ^ n / (n.factorial : ℝ))) (cauchyGenFun t) := by
  rw [cauchyGenFun_def]
  exact hasSum_cauchyNumber_div_factorial ht ht0

/-! ### 2. Definite integrals of the generating kernels -/

private lemma integral_zero_one_add_rpow {w : ℝ} (hw0 : w ≠ 0) (hw : |w| < 1) (z : ℝ) :
    ∫ x in (0 : ℝ)..z, (1 + w) ^ x = ((1 + w) ^ z - 1) / Real.log (1 + w) := by
  have hpos : 0 < 1 + w := by linarith [(abs_lt.mp hw).1]
  have hlog_ne : Real.log (1 + w) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hpos (fun h ↦ hw0 (by linarith))
  let G : ℝ → ℝ := fun x ↦ (1 + w) ^ x / Real.log (1 + w)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) z, HasDerivAt G ((1 + w) ^ x) x := fun x _ ↦ by
    have hd := ((hasDerivAt_id' x).const_rpow hpos).div_const (Real.log (1 + w))
    exact hd.congr_deriv (by field_simp [hlog_ne])
  have hint : IntervalIntegrable (fun x : ℝ ↦ (1 + w) ^ x) MeasureTheory.volume 0 z :=
    (Real.continuous_const_rpow hpos.ne').intervalIntegrable 0 z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  rw [Real.rpow_zero, sub_div]

/-- Variable-endpoint definite integral formula
$\int_0^z G_{\mathfrak{D}}(t, x; \lambda)\, \mathrm{d}x
= \frac{((1 + \lambda t)^z - 1)(\log \lambda + \log(1 + \lambda t))}
  {(\lambda(1 + \lambda t) - 1)\log(1 + \lambda t)}$
for $\lambda > 0$, $t \neq 0$, and $|\lambda t| < 1$. -/
theorem integral_zero_apostolDaeheeGenFun {t z lam : ℝ} (hlam : 0 < lam) (ht0 : t ≠ 0)
    (hlt : |lam * t| < 1) :
    ∫ x in (0 : ℝ)..z, apostolDaeheeGenFun t x lam =
      ((1 + lam * t) ^ z - 1) * (Real.log lam + Real.log (1 + lam * t)) /
        ((lam * (1 + lam * t) - 1) * Real.log (1 + lam * t)) := by
  have hlt0 : lam * t ≠ 0 := mul_ne_zero hlam.ne' ht0
  simp_rw [apostolDaeheeGenFun_def]
  rw [intervalIntegral.integral_const_mul, integral_zero_one_add_rpow hlt0 hlt z,
    apostolDaeheeNumGenFun_def, div_mul_div_comm,
    mul_comm (Real.log lam + Real.log (1 + lam * t))]

/-- Variable-endpoint functional equation
$\int_0^z G_{\mathfrak{D}}(t, x; \lambda)\, \mathrm{d}x
= \frac{(G_{\mathfrak{D}}(t, z; \lambda) - G_{\mathfrak{D}}(t; \lambda))\, G_C(\lambda t)}
  {\lambda t}$
for $\lambda > 0$, $t \neq 0$, and $|\lambda t| < 1$. -/
theorem integral_zero_apostolDaeheeGenFun_eq_cauchyGenFun {t z lam : ℝ} (hlam : 0 < lam)
    (ht0 : t ≠ 0) (hlt : |lam * t| < 1) :
    ∫ x in (0 : ℝ)..z, apostolDaeheeGenFun t x lam =
      (apostolDaeheeGenFun t z lam - apostolDaeheeNumGenFun t lam) *
        cauchyGenFun (lam * t) / (lam * t) := by
  have hlt0 : lam * t ≠ 0 := mul_ne_zero hlam.ne' ht0
  rw [integral_zero_apostolDaeheeGenFun hlam ht0 hlt]
  have hdiff : apostolDaeheeGenFun t z lam - apostolDaeheeNumGenFun t lam =
      ((1 + lam * t) ^ z - 1) * (Real.log lam + Real.log (1 + lam * t)) /
        (lam * (1 + lam * t) - 1) := by
    rw [apostolDaeheeGenFun_def, apostolDaeheeNumGenFun_def]
    ring
  have hcauchy : cauchyGenFun (lam * t) / (lam * t) = 1 / Real.log (1 + lam * t) := by
    rw [cauchyGenFun_def, add_comm (lam * t) 1, div_right_comm, div_self hlt0]
  rw [hdiff, mul_div_assoc (_ / _), hcauchy, div_mul_div_comm, mul_one]

/-- Unit-interval definite integral formula
$\int_0^1 G_{\mathfrak{D}}(t, x; \lambda)\, \mathrm{d}x
= \frac{\lambda t (\log \lambda + \log(1 + \lambda t))}
  {(\lambda(1 + \lambda t) - 1)\log(1 + \lambda t)}$
for $\lambda > 0$, $t \neq 0$, and $|\lambda t| < 1$. -/
theorem integral_zero_one_apostolDaeheeGenFun {t lam : ℝ} (hlam : 0 < lam) (ht0 : t ≠ 0)
    (hlt : |lam * t| < 1) :
    ∫ x in (0 : ℝ)..1, apostolDaeheeGenFun t x lam =
      lam * t * (Real.log lam + Real.log (1 + lam * t)) /
        ((lam * (1 + lam * t) - 1) * Real.log (1 + lam * t)) := by
  rw [integral_zero_apostolDaeheeGenFun hlam ht0 hlt, Real.rpow_one, add_sub_cancel_left]

/-- Unit-interval functional equation
$\int_0^1 G_{\mathfrak{D}}(t, x; \lambda)\, \mathrm{d}x
= G_{\mathfrak{D}}(t; \lambda)\, G_C(\lambda t)$
for $\lambda > 0$, $t \neq 0$, and $|\lambda t| < 1$. -/
theorem integral_zero_one_apostolDaeheeGenFun_eq_mul_cauchyGenFun {t lam : ℝ} (hlam : 0 < lam)
    (ht0 : t ≠ 0) (hlt : |lam * t| < 1) :
    ∫ x in (0 : ℝ)..1, apostolDaeheeGenFun t x lam =
      apostolDaeheeNumGenFun t lam * cauchyGenFun (lam * t) := by
  rw [integral_zero_one_apostolDaeheeGenFun hlam ht0 hlt, apostolDaeheeNumGenFun_def,
    cauchyGenFun_def, add_comm (lam * t) 1, div_mul_div_comm,
    mul_comm (Real.log lam + Real.log (1 + lam * t))]

/-! ### 3. Unit-interval integral identity, Cauchy numbers, and Choi's normalization -/

/-- Degree-$2$ Cauchy number $b_2(0) = -1 / 6$. -/
theorem cauchyNumber_two : cauchyNumber 2 = -1 / 6 := by
  rw [cauchyNumber_eq_sum_signedStirlingFirst]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  norm_num

/-- Degree-$3$ Cauchy number $b_3(0) = 1 / 4$. -/
theorem cauchyNumber_three : cauchyNumber 3 = 1 / 4 := by
  rw [cauchyNumber_eq_sum_signedStirlingFirst]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  norm_num

/-- Unit-interval integral identity
$\int_0^1 \mathfrak{D}_n(x; \lambda)\, \mathrm{d}x
= \sum_{m=0}^{n} \binom{n}{m} \lambda^m b_m(0)\, \mathfrak{D}_{n - m}(\lambda)$
expressing the integral of the $n$-th $\lambda$-Apostol--Daehee polynomial over $[0, 1]$ as a
binomial convolution of Cauchy numbers and $\lambda$-Apostol--Daehee numbers. -/
theorem integral_zero_one_apostolDaeheePolyFun (n : ℕ) (lam : ℝ) :
    ∫ x in (0 : ℝ)..1, apostolDaeheePolyFun n x lam =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * lam ^ m * cauchyNumber m * apostolDaeheeNumber (n - m) lam := by
  simp_rw [apostolDaeheePolyFun_eq_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm :
        (∑ j ∈ Finset.range (n + 1),
            ∫ x in (0 : ℝ)..1,
              (n.choose j : ℝ) * apostolDaeheeNumber j lam * lam ^ (n - j) *
                (descPochhammer ℝ (n - j)).eval x) =
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * apostolDaeheeNumber j lam * lam ^ (n - j) *
              cauchyNumber (n - j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [intervalIntegral.integral_const_mul, ← cauchyNumber_def]
    rw [hterm, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show n + 1 - 1 - m = n - m by omega, Nat.sub_sub_self hmn, Nat.choose_symm hmn]
    ring
  · exact fun j _ ↦
      (continuous_const.mul (descPochhammer ℝ (n - j)).continuous).intervalIntegrable 0 1

/-- Polynomial evaluation form of `integral_zero_one_apostolDaeheePolyFun`. -/
theorem integral_zero_one_eval_apostolDaeheePoly (n : ℕ) (lam : ℝ) :
    ∫ x in (0 : ℝ)..1, (apostolDaeheePoly n lam).eval x =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * lam ^ m * cauchyNumber m * apostolDaeheeNumber (n - m) lam := by
  simp_rw [eval_apostolDaeheePoly]
  exact integral_zero_one_apostolDaeheePolyFun n lam

private lemma abs_eval_descPochhammer_le_factorial_unit (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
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

private lemma abs_cauchyNumber_le_factorial (m : ℕ) :
    |cauchyNumber m| ≤ (m.factorial : ℝ) := by
  rw [cauchyNumber_def]
  calc
    |∫ x in (0 : ℝ)..1, (descPochhammer ℝ m).eval x|
        ≤ ∫ x in (0 : ℝ)..1, |(descPochhammer ℝ m).eval x| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, (m.factorial : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_abs.comp (descPochhammer ℝ m).continuous).intervalIntegrable 0 1)
            intervalIntegrable_const
            (fun x hx ↦ abs_eval_descPochhammer_le_factorial_unit m hx.1 hx.2)
    _ = (m.factorial : ℝ) := by simp

private lemma summable_norm_cauchyNumber_div_factorial {w : ℝ} (hw : |w| < 1) :
    Summable (fun m : ℕ ↦ ‖cauchyNumber m * (w ^ m / (m.factorial : ℝ))‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (abs_nonneg w) hw)
  have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hmf_pos, mul_div_left_comm]
  calc
    |w| ^ m * (|cauchyNumber m| / (m.factorial : ℝ))
        ≤ |w| ^ m * ((m.factorial : ℝ) / (m.factorial : ℝ)) := by
          gcongr; exact abs_cauchyNumber_le_factorial m
    _ = |w| ^ m := by rw [div_self hmf_pos.ne', mul_one]

private lemma summable_norm_of_hasSum_larger_radius (a : ℕ → ℝ) {t r : ℝ} (htr : |t| < r)
    {S : ℝ} (hr_sum : HasSum (fun n : ℕ ↦ a n * (r ^ n / (n.factorial : ℝ))) S) :
    Summable (fun n : ℕ ↦ ‖a n * (t ^ n / (n.factorial : ℝ))‖) := by
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg t) htr
  have hratio_lt : |t| / r < 1 := (div_lt_one hr_pos).mpr htr
  have htend : Filter.Tendsto (fun n : ℕ ↦ a n * (r ^ n / (n.factorial : ℝ)))
      Filter.atTop (nhds 0) := hr_sum.summable.tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖a n * (r ^ n / (n.factorial : ℝ))‖ ≤ 1 := by
    have hball : Metric.closedBall (0 : ℝ) 1 ∈ nhds (0 : ℝ) :=
      Metric.closedBall_mem_nhds 0 zero_lt_one
    filter_upwards [htend hball] with n hn
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (|t| / r) ^ n)
    (summable_geometric_of_lt_one (by positivity) hratio_lt) ?_
  filter_upwards [hev] with n hn
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Real.norm_eq_abs] at hn
  rw [norm_norm, Real.norm_eq_abs]
  have hdecomp : |a n * (t ^ n / (n.factorial : ℝ))| =
      |a n * (r ^ n / (n.factorial : ℝ))| * (|t| / r) ^ n := by
    rw [abs_mul, abs_div, abs_pow, abs_of_pos hnf_pos, abs_mul, abs_div, abs_pow,
      abs_of_pos hr_pos, abs_of_pos hnf_pos, div_pow]
    have hrn_ne : r ^ n ≠ 0 := pow_ne_zero n hr_pos.ne'
    field_simp [hnf_pos.ne', hrn_ne]
  rw [hdecomp]
  calc
    |a n * (r ^ n / (n.factorial : ℝ))| * (|t| / r) ^ n
        ≤ 1 * (|t| / r) ^ n := by gcongr
    _ = (|t| / r) ^ n := one_mul _

/-- Convergent exponential generating series identity
$\sum_{n=0}^{\infty} \left(\int_0^1 \mathfrak{D}_n(x; \lambda)\, \mathrm{d}x\right) \frac{t^n}{n!}
= \int_0^1 G_{\mathfrak{D}}(t, x; \lambda)\, \mathrm{d}x
= G_{\mathfrak{D}}(t; \lambda)\, G_C(\lambda t)$
for $\lambda > 0$, $\lambda \neq 1$, $t \neq 0$, $|\lambda t| < 1$, and
$|\lambda^2 t| < |\lambda - 1|$. -/
theorem hasSum_integral_zero_one_apostolDaeheePolyFun_div_factorial {lam t : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) (ht0 : t ≠ 0) (hlt : |lam * t| < 1) (ht : |lam ^ 2 * t| < |lam - 1|) :
    HasSum (fun n : ℕ ↦
        (∫ x in (0 : ℝ)..1, apostolDaeheePolyFun n x lam) * (t ^ n / (n.factorial : ℝ)))
      (∫ x in (0 : ℝ)..1, apostolDaeheeGenFun t x lam) := by
  have hlt0 : lam * t ≠ 0 := mul_ne_zero hlam.ne' ht0
  have ht_lt1 : |t| < 1 / lam := by
    rw [abs_mul, abs_of_pos hlam] at hlt
    exact (lt_div_iff₀' hlam).mpr hlt
  have ht_lt2 : |t| < |lam - 1| / lam ^ 2 := by
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    rw [abs_mul, abs_of_pos hlam2] at ht
    exact (lt_div_iff₀' hlam2).mpr ht
  let R := min (1 / lam) (|lam - 1| / lam ^ 2)
  have htR : |t| < R := lt_min ht_lt1 ht_lt2
  let r := (|t| + R) / 2
  have htr : |t| < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg t) htr
  have hlr : |lam * r| < 1 := by
    rw [abs_mul, abs_of_pos hlam, abs_of_pos hr_pos]
    exact (lt_div_iff₀' hlam).mp (lt_of_lt_of_le hrR (min_le_left _ _))
  have hr2 : |lam ^ 2 * r| < |lam - 1| := by
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    rw [abs_mul, abs_of_pos hlam2, abs_of_pos hr_pos]
    exact (lt_div_iff₀' hlam2).mp (lt_of_lt_of_le hrR (min_le_right _ _))
  have hnorm_D : Summable (fun j : ℕ ↦ ‖apostolDaeheeNumber j lam * (t ^ j / (j.factorial : ℝ))‖) :=
    summable_norm_of_hasSum_larger_radius (fun j ↦ apostolDaeheeNumber j lam) htr
      (hasSum_apostolDaeheeNumber_div_factorial hlam hlam1 hlr hr2)
  have hnorm_C : Summable (fun m : ℕ ↦
      ‖cauchyNumber m * ((lam * t) ^ m / (m.factorial : ℝ))‖) :=
    summable_norm_cauchyNumber_div_factorial hlt
  have hsum_C := hasSum_cauchyNumber_div_factorial_eq_genFun hlt hlt0
  have hsum_D := hasSum_apostolDaeheeNumber_div_factorial_eq_genFun hlam hlam1 hlt ht
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_C hnorm_D
  rw [hsum_C.tsum_eq, hsum_D.tsum_eq, mul_comm (cauchyGenFun (lam * t)),
    ← integral_zero_one_apostolDaeheeGenFun_eq_mul_cauchyGenFun hlam ht0 hlt] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [integral_zero_one_apostolDaeheePolyFun n lam, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnmf : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have htpow : t ^ n = t ^ m * t ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [mul_pow, htpow]
  apply mul_right_cancel₀ hnf
  rw [mul_assoc _ (t ^ m * t ^ (n - m) / (n.factorial : ℝ)), div_mul_cancel₀ _ hnf, ← hch]
  field_simp [hmf, hnmf]

/-- Choi's normalized Cauchy coefficient $p_m = \frac{b_m(0)}{m!} \in \mathbb{R}$. -/
def choiCoeff (m : ℕ) : ℝ :=
  cauchyNumber m / (m.factorial : ℝ)

/-- Definitional unfolding of `choiCoeff`. -/
theorem choiCoeff_def (m : ℕ) :
    choiCoeff m = cauchyNumber m / (m.factorial : ℝ) := rfl

/-- Base value $p_0 = 1$ of Choi's normalized Cauchy sequence. -/
@[simp, grind =]
theorem choiCoeff_zero : choiCoeff 0 = 1 := by
  rw [choiCoeff_def, cauchyNumber_zero]; norm_num

/-- Degree-$1$ value $p_1 = 1 / 2$ of Choi's normalized Cauchy sequence. -/
theorem choiCoeff_one : choiCoeff 1 = 1 / 2 := by
  rw [choiCoeff_def, cauchyNumber_one]; norm_num

/-- Degree-$2$ value $p_2 = -1 / 12$ of Choi's normalized Cauchy sequence. -/
theorem choiCoeff_two : choiCoeff 2 = -1 / 12 := by
  rw [choiCoeff_def, cauchyNumber_two]; norm_num [Nat.factorial]

/-- Degree-$3$ value $p_3 = 1 / 24$ of Choi's normalized Cauchy sequence. -/
theorem choiCoeff_three : choiCoeff 3 = 1 / 24 := by
  rw [choiCoeff_def, cauchyNumber_three]; norm_num [Nat.factorial]

/-- `choiCoeff m` coincides with the $m$-th formal power-series coefficient of `cauchySeries`. -/
theorem coeff_cauchySeries_eq_choiCoeff (m : ℕ) :
    PowerSeries.coeff m cauchySeries = choiCoeff m := by
  rw [coeff_cauchySeries, choiCoeff_def]

/-- Factorial-clearing identity $m!\, p_m = b_m(0)$ identifying Choi's normalized sequence with the
Cauchy numbers. -/
theorem factorial_mul_choiCoeff (m : ℕ) :
    (m.factorial : ℝ) * choiCoeff m = cauchyNumber m := by
  rw [choiCoeff_def]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- Unit-interval integral identity
$\int_0^1 \mathfrak{D}_n(x; \lambda)\, \mathrm{d}x
= \sum_{m=0}^{n} m! \binom{n}{m} \lambda^m \mathfrak{D}_{n - m}(\lambda)\, p_m$
expressed in terms of Choi's normalized coefficients $p_m$. -/
theorem integral_zero_one_apostolDaeheePolyFun_eq_sum_choiCoeff (n : ℕ) (lam : ℝ) :
    ∫ x in (0 : ℝ)..1, apostolDaeheePolyFun n x lam =
      ∑ m ∈ Finset.range (n + 1),
        (m.factorial : ℝ) * (n.choose m : ℝ) * lam ^ m *
          apostolDaeheeNumber (n - m) lam * choiCoeff m := by
  rw [integral_zero_one_apostolDaeheePolyFun]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← factorial_mul_choiCoeff m]
  ring

/-! ### 4. Variable-endpoint integral formula via formal power series -/

private def expSubOneDivXSeries (z : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ z ^ (m + 1) / ((m + 1).factorial : ℝ)

private def pochhammerIntSeries (z : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ (k.factorial : ℝ)⁻¹ * ∫ x in (0 : ℝ)..z, (descPochhammer ℝ k).eval x

private lemma expSubOneDivXSeries_mul_X (z : ℝ) :
    expSubOneDivXSeries z * PowerSeries.X =
      PowerSeries.rescale z (PowerSeries.exp ℝ) - 1 := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_mul_X, map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_exp, PowerSeries.coeff_one]
    simp
  | succ m =>
    rw [PowerSeries.coeff_succ_mul_X, expSubOneDivXSeries, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero]
    push_cast
    ring

private lemma integral_zero_pow (r : ℕ) (z : ℝ) :
    ∫ x in (0 : ℝ)..z, x ^ r = z ^ (r + 1) / ((r : ℝ) + 1) := by
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun t : ℝ ↦ t ^ (r + 1) / ((r : ℝ) + 1)) (x ^ r) x := fun x _ ↦ by
    have h := (hasDerivAt_pow (r + 1) x).div_const ((r : ℝ) + 1)
    rwa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hr1] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_pow r).intervalIntegrable 0 z)]
  simp [zero_pow (Nat.succ_ne_zero r)]

private lemma subst_log_expSubOneDivXSeries (z : ℝ) :
    (expSubOneDivXSeries z).subst (PowerSeries.log ℝ) = pochhammerIntSeries z := by
  have hsub : PowerSeries.HasSubst (PowerSeries.log ℝ) := PowerSeries.HasSubst.log
  ext k
  rw [PowerSeries.coeff_subst' hsub, pochhammerIntSeries, PowerSeries.coeff_mk]
  simp only [smul_eq_mul]
  have hord_vanish : ∀ r : ℕ, k + 1 ≤ r → PowerSeries.coeff k (PowerSeries.log ℝ ^ r) = 0 := by
    intro r hrk
    rw [← PowerSeries.X_mul_daehee_eq_log, mul_pow, PowerSeries.coeff_X_pow_mul']
    simp [show ¬r ≤ k by omega]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
  · simp_rw [descPochhammer_eval_eq_sum_signedStirlingFirst]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [expSubOneDivXSeries, PowerSeries.coeff_mk,
        PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
        smul_eq_mul, PowerSeries.coeff_stirlingFirstPow, eq_ratCast,
        intervalIntegral.integral_const_mul, integral_zero_pow, Nat.factorial_succ]
      have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast
      field_simp [hrf, hr1, hkf]
    · exact fun r _ ↦ (continuous_const.mul (continuous_pow r)).intervalIntegrable 0 z
  · intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hrk
    exact hr (by simp [hord_vanish r (not_lt.mp hrk)])

private lemma pochhammerIntSeries_mul_log (z : ℝ) :
    pochhammerIntSeries z * PowerSeries.log ℝ = PowerSeries.binomialSeries ℝ z - 1 := by
  have hsub_zX : PowerSeries.HasSubst (PowerSeries.C z * PowerSeries.X) :=
    PowerSeries.HasSubst.X'.mul_right
  have hsub_log : PowerSeries.HasSubst (PowerSeries.log ℝ) := PowerSeries.HasSubst.log
  have hone : (1 : PowerSeries ℝ).subst (PowerSeries.log ℝ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hsub_log (R := ℝ), map_one]
  have hsubst := congrArg (PowerSeries.subst (PowerSeries.log ℝ)) (expSubOneDivXSeries_mul_X z)
  rw [PowerSeries.subst_mul hsub_log, PowerSeries.subst_X hsub_log, subst_log_expSubOneDivXSeries,
    PowerSeries.subst_sub hsub_log, hone, PowerSeries.rescale_eq_subst,
    PowerSeries.smul_eq_C_mul, PowerSeries.subst_comp_subst_apply hsub_zX hsub_log,
    PowerSeries.subst_mul hsub_log, PowerSeries.subst_C, PowerSeries.subst_X hsub_log] at hsubst
  rwa [← PowerSeries.subst_exp_C_mul_log z]

private lemma X_mul_pochhammerIntSeries (z : ℝ) :
    PowerSeries.X * pochhammerIntSeries z =
      (PowerSeries.binomialSeries ℝ z - 1) * cauchySeries := by
  calc
    PowerSeries.X * pochhammerIntSeries z
        = pochhammerIntSeries z * (PowerSeries.log ℝ * cauchySeries) := by
          rw [log_mul_cauchySeries, mul_comm]
    _ = (pochhammerIntSeries z * PowerSeries.log ℝ) * cauchySeries := by rw [mul_assoc]
    _ = (PowerSeries.binomialSeries ℝ z - 1) * cauchySeries := by
          rw [pochhammerIntSeries_mul_log]

private lemma factorial_mul_coeff_apostolDaeheeNum_mul_pochhammerInt (n : ℕ) (lam z : ℝ) :
    (n.factorial : ℝ) *
        PowerSeries.coeff n
          (apostolDaeheeNumSeries lam * PowerSeries.rescale lam (pochhammerIntSeries z)) =
      ∫ x in (0 : ℝ)..z, apostolDaeheePolyFun n x lam := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  simp_rw [apostolDaeheePolyFun_eq_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (n.factorial : ℝ) =
        (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjn).symm
    have hnmf : ((n - j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [PowerSeries.coeff_rescale, pochhammerIntSeries, PowerSeries.coeff_mk,
      intervalIntegral.integral_const_mul, apostolDaeheeNumber_def, hch]
    field_simp [hnmf]
  · exact fun j _ ↦
      (continuous_const.mul (descPochhammer ℝ (n - j)).continuous).intervalIntegrable 0 z

/-- Variable-endpoint integral formula
$\int_0^z \mathfrak{D}_n(x; \lambda)\, \mathrm{d}x
= \frac{1}{n + 1} \sum_{m=0}^{n + 1} \binom{n + 1}{m} \lambda^{m - 1} b_m(0)
  (\mathfrak{D}_{n + 1 - m}(z; \lambda) - \mathfrak{D}_{n + 1 - m}(\lambda))$
for $\lambda > 0$, $n \in \mathbb{N}$, and $z \in \mathbb{R}$. -/
theorem integral_zero_apostolDaeheePolyFun {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (z : ℝ) :
    ∫ x in (0 : ℝ)..z, apostolDaeheePolyFun n x lam =
      (1 / ((n : ℝ) + 1)) *
        ∑ m ∈ Finset.range (n + 2),
          ((n + 1).choose m : ℝ) * lam ^ ((m : ℤ) - 1) * cauchyNumber m *
            (apostolDaeheePolyFun (n + 1 - m) z lam - apostolDaeheeNumber (n + 1 - m) lam) := by
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hseries :
      PowerSeries.C lam *
          (PowerSeries.X *
            (apostolDaeheeNumSeries lam * PowerSeries.rescale lam (pochhammerIntSeries z))) =
        PowerSeries.rescale lam cauchySeries *
          (apostolDaeheeSeries lam z - apostolDaeheeNumSeries lam) := by
    have hresc := congrArg (PowerSeries.rescale lam) (X_mul_pochhammerIntSeries z)
    rw [map_mul, PowerSeries.rescale_X, map_mul, map_sub, map_one] at hresc
    calc
      PowerSeries.C lam *
          (PowerSeries.X *
            (apostolDaeheeNumSeries lam * PowerSeries.rescale lam (pochhammerIntSeries z)))
          = apostolDaeheeNumSeries lam *
              (PowerSeries.C lam * PowerSeries.X *
                PowerSeries.rescale lam (pochhammerIntSeries z)) := by ring
      _ = apostolDaeheeNumSeries lam *
            ((PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ z) - 1) *
              PowerSeries.rescale lam cauchySeries) := by rw [hresc]
      _ = PowerSeries.rescale lam cauchySeries *
            (apostolDaeheeSeries lam z - apostolDaeheeNumSeries lam) := by
            rw [apostolDaeheeSeries_def]; ring
  have hcoeff := congrArg (fun f : PowerSeries ℝ ↦
    ((n + 1).factorial : ℝ) * PowerSeries.coeff (n + 1) f) hseries
  have hlhs :
      ((n + 1).factorial : ℝ) *
          PowerSeries.coeff (n + 1)
            (PowerSeries.C lam *
              (PowerSeries.X *
                (apostolDaeheeNumSeries lam *
                  PowerSeries.rescale lam (pochhammerIntSeries z)))) =
        ((n : ℝ) + 1) * lam * ∫ x in (0 : ℝ)..z, apostolDaeheePolyFun n x lam := by
    calc
      ((n + 1).factorial : ℝ) *
          PowerSeries.coeff (n + 1)
            (PowerSeries.C lam *
              (PowerSeries.X *
                (apostolDaeheeNumSeries lam *
                  PowerSeries.rescale lam (pochhammerIntSeries z))))
          = ((n : ℝ) + 1) * lam *
              ((n.factorial : ℝ) *
                PowerSeries.coeff n
                  (apostolDaeheeNumSeries lam *
                    PowerSeries.rescale lam (pochhammerIntSeries z))) := by
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, Nat.factorial_succ]
            push_cast
            ring
      _ = ((n : ℝ) + 1) * lam * ∫ x in (0 : ℝ)..z, apostolDaeheePolyFun n x lam := by
            rw [factorial_mul_coeff_apostolDaeheeNum_mul_pochhammerInt]
  have hrhs :
      ((n + 1).factorial : ℝ) *
          PowerSeries.coeff (n + 1)
            (PowerSeries.rescale lam cauchySeries *
              (apostolDaeheeSeries lam z - apostolDaeheeNumSeries lam)) =
        lam *
          ∑ m ∈ Finset.range (n + 2),
            ((n + 1).choose m : ℝ) * lam ^ ((m : ℤ) - 1) * cauchyNumber m *
              (apostolDaeheePolyFun (n + 1 - m) z lam - apostolDaeheeNumber (n + 1 - m) lam) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn1 : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch : ((n + 1).factorial : ℝ) =
        ((n + 1).choose m : ℝ) * (m.factorial : ℝ) * ((n + 1 - m).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hmn1).symm
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hzpow : lam * lam ^ ((m : ℤ) - 1) = lam ^ m := by
      rw [zpow_sub_one₀ hlam0, zpow_natCast, mul_left_comm, mul_inv_cancel₀ hlam0, mul_one]
    rw [PowerSeries.coeff_rescale, coeff_cauchySeries, map_sub, hch]
    have hdiff :
        ((n + 1 - m).factorial : ℝ) *
            (PowerSeries.coeff (n + 1 - m) (apostolDaeheeSeries lam z) -
              PowerSeries.coeff (n + 1 - m) (apostolDaeheeNumSeries lam)) =
          apostolDaeheePolyFun (n + 1 - m) z lam - apostolDaeheeNumber (n + 1 - m) lam := by
      rw [mul_sub, ← apostolDaeheePolyFun_def, ← apostolDaeheeNumber_def]
    calc
      ((n + 1).choose m : ℝ) * (m.factorial : ℝ) * ((n + 1 - m).factorial : ℝ) *
          (lam ^ m * (cauchyNumber m / (m.factorial : ℝ)) *
            (PowerSeries.coeff (n + 1 - m) (apostolDaeheeSeries lam z) -
              PowerSeries.coeff (n + 1 - m) (apostolDaeheeNumSeries lam)))
          = ((n + 1).choose m : ℝ) * lam ^ m *
              ((m.factorial : ℝ) * (cauchyNumber m / (m.factorial : ℝ))) *
              (((n + 1 - m).factorial : ℝ) *
                (PowerSeries.coeff (n + 1 - m) (apostolDaeheeSeries lam z) -
                  PowerSeries.coeff (n + 1 - m) (apostolDaeheeNumSeries lam))) := by ring
      _ = ((n + 1).choose m : ℝ) * (lam * lam ^ ((m : ℤ) - 1)) * cauchyNumber m *
            (apostolDaeheePolyFun (n + 1 - m) z lam - apostolDaeheeNumber (n + 1 - m) lam) := by
            rw [mul_div_cancel₀ _ hmf, hdiff, hzpow]
      _ = lam * (((n + 1).choose m : ℝ) * lam ^ ((m : ℤ) - 1) * cauchyNumber m *
            (apostolDaeheePolyFun (n + 1 - m) z lam - apostolDaeheeNumber (n + 1 - m) lam)) := by
            ring
  rw [hlhs, hrhs] at hcoeff
  apply mul_left_cancel₀ hn1
  apply mul_left_cancel₀ hlam0
  calc
    lam * (((n : ℝ) + 1) * ∫ x in (0 : ℝ)..z, apostolDaeheePolyFun n x lam)
        = ((n : ℝ) + 1) * lam * ∫ x in (0 : ℝ)..z, apostolDaeheePolyFun n x lam := by ring
    _ = lam *
          ∑ m ∈ Finset.range (n + 2),
            ((n + 1).choose m : ℝ) * lam ^ ((m : ℤ) - 1) * cauchyNumber m *
              (apostolDaeheePolyFun (n + 1 - m) z lam - apostolDaeheeNumber (n + 1 - m) lam) :=
          hcoeff
    _ = lam * (((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) *
          ∑ m ∈ Finset.range (n + 2),
            ((n + 1).choose m : ℝ) * lam ^ ((m : ℤ) - 1) * cauchyNumber m *
              (apostolDaeheePolyFun (n + 1 - m) z lam - apostolDaeheeNumber (n + 1 - m) lam))) := by
          rw [← mul_assoc ((n : ℝ) + 1), mul_one_div_cancel hn1, one_mul]

/-- Polynomial evaluation form of `integral_zero_apostolDaeheePolyFun`. -/
theorem integral_zero_eval_apostolDaeheePoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (z : ℝ) :
    ∫ x in (0 : ℝ)..z, (apostolDaeheePoly n lam).eval x =
      (1 / ((n : ℝ) + 1)) *
        ∑ m ∈ Finset.range (n + 2),
          ((n + 1).choose m : ℝ) * lam ^ ((m : ℤ) - 1) * cauchyNumber m *
            (apostolDaeheePolyFun (n + 1 - m) z lam - apostolDaeheeNumber (n + 1 - m) lam) := by
  simp_rw [eval_apostolDaeheePoly]
  exact integral_zero_apostolDaeheePolyFun hlam n z

/-! ### 5. Computation formulas and explicit low-degree polynomials -/

/-- Computational formula
$2 (-1)^n \frac{n!}{\lambda - 1} \left(\frac{\lambda^2}{\lambda - 1}\right)^n$
for the $n$-th Simsek number $Y_n(\lambda)$. -/
def yNumImpl (lam : ℝ) (n : ℕ) : ℝ :=
  2 * (-1 : ℝ) ^ n * ((n.factorial : ℝ) / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n

/-- Definitional unfolding of `yNumImpl`. -/
theorem yNumImpl_def (lam : ℝ) (n : ℕ) :
    yNumImpl lam n =
      2 * (-1 : ℝ) ^ n * ((n.factorial : ℝ) / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n := rfl

/-- Computational falling-factorial sum
$\sum_{j=0}^{n} \binom{n}{j} \lambda^{n - j} (x)_{n - j}\, Y_j(\lambda)$
for the $n$-th Simsek polynomial $Y_n(x; \lambda)$. -/
def yPolyImpl (x lam : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * lam ^ (n - j) * (descPochhammer ℝ (n - j)).eval x * yNumImpl lam j

/-- Definitional unfolding of `yPolyImpl`. -/
theorem yPolyImpl_def (x lam : ℝ) (n : ℕ) :
    yPolyImpl x lam n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * lam ^ (n - j) * (descPochhammer ℝ (n - j)).eval x *
          yNumImpl lam j := rfl

/-- Computational formula
$\frac{\log \lambda}{2} Y_n(x; \lambda) + \frac{n!}{2} \sum_{j=0}^{n - 1} (-1)^{n - j - 1}
  \frac{\lambda^{n - j} Y_j(x; \lambda)}{j!\, (n - j)}$
for the $n$-th $\lambda$-Apostol--Daehee polynomial $\mathfrak{D}_n(x; \lambda)$. -/
def dPolyImpl (x lam : ℝ) (n : ℕ) : ℝ :=
  (Real.log lam / 2) * yPolyImpl x lam n +
    ((n.factorial : ℝ) / 2) *
      ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (n - j - 1) *
          (lam ^ (n - j) * yPolyImpl x lam j / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ)))

/-- Definitional unfolding of `dPolyImpl`. -/
theorem dPolyImpl_def (x lam : ℝ) (n : ℕ) :
    dPolyImpl x lam n =
      (Real.log lam / 2) * yPolyImpl x lam n +
        ((n.factorial : ℝ) / 2) *
          ∑ j ∈ Finset.range n,
            (-1 : ℝ) ^ (n - j - 1) *
              (lam ^ (n - j) * yPolyImpl x lam j / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))) := rfl

/-- Equivalence of `yNumImpl lam n` with `simsekNumber n lam` for $\lambda \neq 1$. -/
theorem yNumImpl_eq_simsekNumber {lam : ℝ} (hlam : lam ≠ 1) (n : ℕ) :
    yNumImpl lam n = simsekNumber n lam := by
  rw [yNumImpl_def, simsekNumber_eq hlam n]

/-- Equivalence of `yPolyImpl x lam n` with `simsekPolyFun n x lam` for $\lambda \neq 1$. -/
theorem yPolyImpl_eq_simsekPolyFun {lam : ℝ} (hlam : lam ≠ 1) (x : ℝ) (n : ℕ) :
    yPolyImpl x lam n = simsekPolyFun n x lam := by
  rw [yPolyImpl_def, simsekPolyFun_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [yNumImpl_eq_simsekNumber hlam j]
  ring

/-- Equivalence of `dPolyImpl x lam n` with `apostolDaeheePolyFun n x lam` for $\lambda > 0$ and
$\lambda \neq 1$. -/
theorem dPolyImpl_eq_apostolDaeheePolyFun {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (x : ℝ) (n : ℕ) :
    dPolyImpl x lam n = apostolDaeheePolyFun n x lam := by
  let L : PowerSeries ℝ := PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X
  have hL0 : PowerSeries.constantCoeff L ≠ 0 := by
    dsimp [L]; simp [sub_ne_zero.mpr hlam1]
  have hL_eq :
      L * apostolDaeheeSeries lam x =
        L *
          ((PowerSeries.C (Real.log lam / 2) +
              PowerSeries.C (1 / 2) *
                (PowerSeries.C lam * PowerSeries.X *
                  PowerSeries.rescale lam (PowerSeries.daehee ℝ))) *
            simsekSeries lam x) := by
    have hlog_daehee :
        PowerSeries.C lam * PowerSeries.X * PowerSeries.rescale lam (PowerSeries.daehee ℝ) =
          PowerSeries.rescale lam (PowerSeries.log ℝ) := by
      rw [← PowerSeries.X_mul_daehee_eq_log, map_mul, PowerSeries.rescale_X, mul_assoc]
    have hhalf :
        (PowerSeries.C (Real.log lam / 2) +
            PowerSeries.C (1 / 2) * PowerSeries.rescale lam (PowerSeries.log ℝ)) *
          PowerSeries.C 2 =
          PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ) := by
      rw [add_mul, ← map_mul, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_right_comm,
        ← map_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), map_one, one_mul]
    calc
      L * apostolDaeheeSeries lam x
          = (PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ)) *
              PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) :=
            mul_apostolDaeheeSeries hlam x
      _ = ((PowerSeries.C (Real.log lam / 2) +
              PowerSeries.C (1 / 2) * PowerSeries.rescale lam (PowerSeries.log ℝ)) *
            PowerSeries.C 2) *
            PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) := by rw [hhalf]
      _ = (PowerSeries.C (Real.log lam / 2) +
              PowerSeries.C (1 / 2) * PowerSeries.rescale lam (PowerSeries.log ℝ)) *
            (L * simsekSeries lam x) := by
            rw [mul_assoc, ← mul_simsekSeries hlam1 x]
      _ = L *
            ((PowerSeries.C (Real.log lam / 2) +
                PowerSeries.C (1 / 2) *
                  (PowerSeries.C lam * PowerSeries.X *
                    PowerSeries.rescale lam (PowerSeries.daehee ℝ))) *
              simsekSeries lam x) := by
            rw [hlog_daehee]; ring
  have hseries :
      apostolDaeheeSeries lam x =
        PowerSeries.C (Real.log lam / 2) * simsekSeries lam x +
          PowerSeries.C (1 / 2) *
            (simsekSeries lam x * PowerSeries.rescale lam (PowerSeries.log ℝ)) := by
    have hlog_daehee :
        PowerSeries.C lam * PowerSeries.X * PowerSeries.rescale lam (PowerSeries.daehee ℝ) =
          PowerSeries.rescale lam (PowerSeries.log ℝ) := by
      rw [← PowerSeries.X_mul_daehee_eq_log, map_mul, PowerSeries.rescale_X, mul_assoc]
    have hcancel := congrArg (L⁻¹ * ·) hL_eq
    rw [← mul_assoc, ← mul_assoc, mul_comm L⁻¹ L, PowerSeries.mul_inv_cancel L hL0, one_mul,
      one_mul, hlog_daehee] at hcancel
    rw [hcancel]; ring
  rw [apostolDaeheePolyFun_def, hseries, map_add, mul_add, PowerSeries.coeff_C_mul,
    mul_left_comm (n.factorial : ℝ), ← simsekPolyFun_def, ← yPolyImpl_eq_simsekPolyFun hlam1 x n,
    dPolyImpl_def]
  congr 1
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_log, ite_eq_left rfl,
    mul_zero, add_zero, ← mul_assoc (n.factorial : ℝ), div_eq_mul_one_div (n.factorial : ℝ) 2]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hnj0 : n - j ≠ 0 := by omega
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hsign : (-1 : ℝ) ^ (n - j + 1) = (-1 : ℝ) ^ (n - j - 1) := by
    rw [show n - j + 1 = (n - j - 1) + 2 by omega, pow_add]; norm_num
  have hsim : PowerSeries.coeff j (simsekSeries lam x) =
      yPolyImpl x lam j / (j.factorial : ℝ) := by
    rw [yPolyImpl_eq_simsekPolyFun hlam1 x j, simsekPolyFun_def, mul_div_cancel_left₀ _ hjf]
  rw [hsim, PowerSeries.coeff_rescale, PowerSeries.coeff_log, ite_eq_right hnj0, eq_ratCast]
  push_cast
  rw [hsign]
  ring

/-- Closed-form evaluation $\mathfrak{D}_0(x; \lambda) = \frac{\log \lambda}{\lambda - 1}$ for
$\lambda > 0$ and $\lambda \neq 1$. -/
theorem apostolDaeheePolyFun_zero (x : ℝ) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheePolyFun 0 x lam = Real.log lam / (lam - 1) := by
  rw [apostolDaeheePolyFun_eq_sum, Finset.sum_range_one]
  simp [apostolDaeheeNumber_zero hlam hlam1]

/-- Closed-form evaluation
$\mathfrak{D}_1(x; \lambda)
= \frac{\lambda}{\lambda - 1} + \left(\frac{\lambda x}{\lambda - 1}
  - \frac{\lambda^2}{(\lambda - 1)^2}\right) \log \lambda$
for $\lambda > 0$ and $\lambda \neq 1$. -/
theorem apostolDaeheePolyFun_one (x : ℝ) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheePolyFun 1 x lam =
      lam / (lam - 1) + (lam * x / (lam - 1) - lam ^ 2 / (lam - 1) ^ 2) * Real.log lam := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  rw [apostolDaeheePolyFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_one,
    descPochhammer_one, Polynomial.eval_X, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    descPochhammer_zero, Polynomial.eval_one, apostolDaeheeNumber_zero hlam hlam1,
    apostolDaeheeNumber_one hlam hlam1]
  field_simp [hsub]
  ring

/-- Closed-form evaluation
$\mathfrak{D}_2(x; \lambda)
= -\frac{2\lambda^3}{(\lambda - 1)^2} + \frac{\lambda^2 (2x - 1)}{\lambda - 1}
  + \left(\frac{2\lambda^4}{(\lambda - 1)^3} - \frac{2\lambda^3 x}{(\lambda - 1)^2}
  + \frac{\lambda^2 x(x - 1)}{\lambda - 1}\right) \log \lambda$
for $\lambda > 0$ and $\lambda \neq 1$. -/
theorem apostolDaeheePolyFun_two (x : ℝ) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheePolyFun 2 x lam =
      -(2 * lam ^ 3 / (lam - 1) ^ 2) + lam ^ 2 * (2 * x - 1) / (lam - 1) +
        (2 * lam ^ 4 / (lam - 1) ^ 3 - 2 * lam ^ 3 * x / (lam - 1) ^ 2 +
          lam ^ 2 * x * (x - 1) / (lam - 1)) * Real.log lam := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hp2 : (descPochhammer ℝ 2).eval x = x * (x - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right]; simp
  rw [apostolDaeheePolyFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [apostolDaeheeNumber_zero hlam hlam1, apostolDaeheeNumber_one hlam hlam1,
    apostolDaeheeNumber_two hlam hlam1, hp2]
  norm_num [Nat.choose, descPochhammer_one, descPochhammer_zero]
  field_simp [hsub]
  ring

/-- Closed-form evaluation of the cubic $\lambda$-Apostol--Daehee polynomial
$\mathfrak{D}_3(x; \lambda)$ for $\lambda > 0$ and $\lambda \neq 1$. -/
theorem apostolDaeheePolyFun_three (x : ℝ) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) :
    apostolDaeheePolyFun 3 x lam =
      lam ^ 3 * (11 * lam ^ 2 - 7 * lam + 2) / (lam - 1) ^ 3 +
        3 * lam ^ 3 * (1 - 3 * lam) * x / (lam - 1) ^ 2 +
        3 * lam ^ 3 * x * (x - 1) / (lam - 1) +
        (-(6 * lam ^ 6 / (lam - 1) ^ 4) + 6 * lam ^ 5 * x / (lam - 1) ^ 3 -
          3 * lam ^ 4 * x * (x - 1) / (lam - 1) ^ 2 +
          lam ^ 3 * x * (x - 1) * (x - 2) / (lam - 1)) * Real.log lam := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hp2 : (descPochhammer ℝ 2).eval x = x * (x - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right]; simp
  have hp3 : (descPochhammer ℝ 3).eval x = x * (x - 1) * (x - 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right, Polynomial.eval_mul, hp2]; simp
  rw [apostolDaeheePolyFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [apostolDaeheeNumber_zero hlam hlam1, apostolDaeheeNumber_one hlam hlam1,
    apostolDaeheeNumber_two hlam hlam1, apostolDaeheeNumber_three hlam hlam1, hp2, hp3]
  norm_num [Nat.choose, descPochhammer_one, descPochhammer_zero]
  field_simp [hsub]
  ring

/-! ### 6. Qualitative curve properties, parameter specializations, and witnesses -/

private lemma continuousOn_sum_range {n : ℕ} {s : Set ℝ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ j ∈ Finset.range n, ContinuousOn (f j) s) :
    ContinuousOn (fun lam : ℝ ↦ ∑ j ∈ Finset.range n, f j lam) s := by
  induction n with
  | zero => simp [continuousOn_const]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦
      hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).add
      (hf m (Finset.self_mem_range_succ m))

/-- Continuity of $\lambda \mapsto \mathfrak{D}_n(x; \lambda)$ on any subset
$s \subseteq (0, \infty) \setminus \{1\}$. -/
theorem continuousOn_apostolDaeheePolyFun {s : Set ℝ}
    (hs : ∀ lam ∈ s, 0 < lam ∧ lam ≠ 1) (n : ℕ) (x : ℝ) :
    ContinuousOn (fun lam : ℝ ↦ apostolDaeheePolyFun n x lam) s := by
  have hsub : ∀ lam ∈ s, lam - 1 ≠ 0 := fun lam hlam ↦ sub_ne_zero.mpr (hs lam hlam).2
  have hyNum : ∀ j : ℕ, ContinuousOn (fun lam : ℝ ↦ yNumImpl lam j) s := fun j ↦ by
    simp_rw [yNumImpl_def]
    have hden : ContinuousOn (fun lam : ℝ ↦ lam - 1) s := continuousOn_id.sub continuousOn_const
    have hq1 : ContinuousOn (fun lam : ℝ ↦ (j.factorial : ℝ) / (lam - 1)) s :=
      continuousOn_const.div hden hsub
    have hq2 : ContinuousOn (fun lam : ℝ ↦ (lam ^ 2 / (lam - 1)) ^ j) s :=
      ((continuousOn_id.pow 2).div hden hsub).pow j
    exact (continuousOn_const.mul hq1).mul hq2
  have hyPoly : ∀ m : ℕ, ContinuousOn (fun lam : ℝ ↦ yPolyImpl x lam m) s := fun m ↦ by
    simp_rw [yPolyImpl_def]
    exact continuousOn_sum_range fun j _ ↦
      ((continuousOn_const.mul (continuousOn_id.pow (m - j))).mul continuousOn_const).mul
        (hyNum j)
  have hdPoly : ContinuousOn (fun lam : ℝ ↦ dPolyImpl x lam n) s := by
    simp_rw [dPolyImpl_def]
    have hlog : ContinuousOn Real.log s :=
      Real.continuousOn_log.mono fun lam hlam ↦ (hs lam hlam).1.ne'
    have h1 : ContinuousOn (fun lam : ℝ ↦ (Real.log lam / 2) * yPolyImpl x lam n) s :=
      (hlog.div_const 2).mul (hyPoly n)
    have h2 : ContinuousOn (fun lam : ℝ ↦
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (n - j - 1) *
            (lam ^ (n - j) * yPolyImpl x lam j / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ)))) s :=
      continuousOn_sum_range fun j _ ↦
        continuousOn_const.mul
          (((continuousOn_id.pow (n - j)).mul (hyPoly j)).div_const _)
    exact h1.add (continuousOn_const.mul h2)
  exact hdPoly.congr fun lam hlam ↦
    (dPolyImpl_eq_apostolDaeheePolyFun (hs lam hlam).1 (hs lam hlam).2 x n).symm

/-- Continuity of $\lambda \mapsto \mathfrak{D}_n(x; \lambda)$ on the compact parameter interval
$[3/2, 7/2]$. -/
theorem continuousOn_apostolDaeheePolyFun_Icc (n : ℕ) (x : ℝ) :
    ContinuousOn (fun lam : ℝ ↦ apostolDaeheePolyFun n x lam) (Set.Icc (3 / 2) (7 / 2)) :=
  continuousOn_apostolDaeheePolyFun
    (fun lam hlam ↦ ⟨by linarith [hlam.1], by linarith [hlam.1]⟩) n x

/-- Strict positivity $\mathfrak{D}_0(\lambda) > 0$ for every $\lambda > 0$ (including
$\lambda = 1$, where $\mathfrak{D}_0(1) = D_0 = 1$). -/
theorem apostolDaeheeNumber_zero_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < apostolDaeheeNumber 0 lam := by
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · rw [apostolDaeheeNumber_zero hlam hlt.ne]
    exact div_pos_of_neg_of_neg (Real.log_neg hlam hlt) (by linarith)
  · rw [apostolDaeheeNumber_one_right, daeheeNumber_zero]
    norm_num
  · rw [apostolDaeheeNumber_zero hlam hgt.ne']
    exact div_pos (Real.log_pos hgt) (by linarith)

private lemma natDegree_descPochhammer_real (m : ℕ) :
    (descPochhammer ℝ m).natDegree = m := by
  rw [← degenerateDescPochhammer_one_left, natDegree_degenerateDescPochhammer]

private lemma monic_descPochhammer_real (m : ℕ) :
    (descPochhammer ℝ m).Monic := by
  rw [← degenerateDescPochhammer_one_left]
  exact monic_degenerateDescPochhammer (1 : ℝ) m

/-- Top-degree coefficient $[X^n] \mathfrak{D}_n(X; \lambda) = \mathfrak{D}_0(\lambda)\, \lambda^n$
of `apostolDaeheePoly n lam`. -/
theorem coeff_apostolDaeheePoly_self (n : ℕ) (lam : ℝ) :
    (apostolDaeheePoly n lam).coeff n = apostolDaeheeNumber 0 lam * lam ^ n := by
  rw [apostolDaeheePoly_def, Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have hlow :
      ∑ k ∈ Finset.range n,
          (Polynomial.C ((n.choose (k + 1) : ℝ) * apostolDaeheeNumber (k + 1) lam *
              lam ^ (n - (k + 1))) *
            descPochhammer ℝ (n - (k + 1))).coeff n = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc
        (Polynomial.C ((n.choose (k + 1) : ℝ) * apostolDaeheeNumber (k + 1) lam *
            lam ^ (n - (k + 1))) *
          descPochhammer ℝ (n - (k + 1))).natDegree
            ≤ (descPochhammer ℝ (n - (k + 1))).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ = n - (k + 1) := natDegree_descPochhammer_real _
        _ < n := by omega
  have htop : (descPochhammer ℝ n).coeff n = 1 := by
    have hm := (monic_descPochhammer_real n).leadingCoeff
    rwa [Polynomial.leadingCoeff, natDegree_descPochhammer_real n] at hm
  rw [hlow, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Polynomial.coeff_C_mul, htop, mul_one]

private lemma coeff_apostolDaeheePoly_eq_zero_of_lt {n m : ℕ} (hnm : n < m) (lam : ℝ) :
    (apostolDaeheePoly n lam).coeff m = 0 := by
  rw [apostolDaeheePoly_def, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ ↦ by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc
      (Polynomial.C ((n.choose j : ℝ) * apostolDaeheeNumber j lam * lam ^ (n - j)) *
        descPochhammer ℝ (n - j)).natDegree
          ≤ (descPochhammer ℝ (n - j)).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ = n - j := natDegree_descPochhammer_real _
      _ < m := by omega

/-- For every $\lambda > 0$ and $n \in \mathbb{N}$, the $\lambda$-Apostol--Daehee polynomial
$\mathfrak{D}_n(X; \lambda) \in \mathbb{R}[X]$ has exact degree $n$. -/
theorem natDegree_apostolDaeheePoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (apostolDaeheePoly n lam).natDegree = n := by
  have hc_pos : 0 < (apostolDaeheePoly n lam).coeff n := by
    rw [coeff_apostolDaeheePoly_self]
    exact mul_pos (apostolDaeheeNumber_zero_pos hlam) (pow_pos hlam n)
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ hc_pos.ne'
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun m hnm ↦ coeff_apostolDaeheePoly_eq_zero_of_lt hnm lam

/-- Exact leading coefficient $\mathfrak{D}_0(\lambda)\, \lambda^n$ of `apostolDaeheePoly n lam`
for $\lambda > 0$. -/
theorem leadingCoeff_apostolDaeheePoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (apostolDaeheePoly n lam).leadingCoeff = apostolDaeheeNumber 0 lam * lam ^ n := by
  rw [Polynomial.leadingCoeff, natDegree_apostolDaeheePoly hlam n, coeff_apostolDaeheePoly_self]

/-- Strict positivity of the leading coefficient of `apostolDaeheePoly n lam` for every
$\lambda > 0$ and $n \in \mathbb{N}$. -/
theorem leadingCoeff_apostolDaeheePoly_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < (apostolDaeheePoly n lam).leadingCoeff := by
  rw [leadingCoeff_apostolDaeheePoly hlam n]
  exact mul_pos (apostolDaeheeNumber_zero_pos hlam) (pow_pos hlam n)

/-- For every $\lambda > 0$, the degree-$1$ $\lambda$-Apostol--Daehee polynomial
$x \mapsto \mathfrak{D}_1(x; \lambda)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_apostolDaeheePolyFun_one {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun x : ℝ ↦ apostolDaeheePolyFun 1 x lam) := by
  intro x y hxy
  dsimp only
  have hslope : 0 < apostolDaeheeNumber 0 lam * lam :=
    mul_pos (apostolDaeheeNumber_zero_pos hlam) hlam
  have hx : apostolDaeheePolyFun 1 x lam =
      apostolDaeheeNumber 0 lam * lam * x + apostolDaeheeNumber 1 lam := by
    rw [apostolDaeheePolyFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hy : apostolDaeheePolyFun 1 y lam =
      apostolDaeheeNumber 0 lam * lam * y + apostolDaeheeNumber 1 lam := by
    rw [apostolDaeheePolyFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hx, hy]
  linarith [mul_lt_mul_of_pos_left hxy hslope]

private lemma strictConvexOn_univ_quadratic_of_pos {A B C : ℝ} (hA : 0 < A) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ A * x ^ 2 + B * x + C) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < A * a * b * (x - y) ^ 2 := by positivity
  have hdiff :
      a * (A * x ^ 2 + B * x + C) + b * (A * y ^ 2 + B * y + C) -
          (A * (a * x + b * y) ^ 2 + B * (a * x + b * y) + C) =
        A * a * b * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  linarith

/-- For every $\lambda > 0$, the degree-$2$ $\lambda$-Apostol--Daehee polynomial
$x \mapsto \mathfrak{D}_2(x; \lambda)$ is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_apostolDaeheePolyFun_two {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ apostolDaeheePolyFun 2 x lam) := by
  let A : ℝ := apostolDaeheeNumber 0 lam * lam ^ 2
  let B : ℝ := 2 * apostolDaeheeNumber 1 lam * lam - apostolDaeheeNumber 0 lam * lam ^ 2
  let C : ℝ := apostolDaeheeNumber 2 lam
  have hA : 0 < A := mul_pos (apostolDaeheeNumber_zero_pos hlam) (sq_pos_of_pos hlam)
  refine (strictConvexOn_univ_quadratic_of_pos (B := B) (C := C) hA).congr fun x _ ↦ ?_
  have hp2 : (descPochhammer ℝ 2).eval x = x * (x - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right]; simp
  rw [apostolDaeheePolyFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hp2]
  norm_num [Nat.choose, descPochhammer_one, descPochhammer_zero]
  dsimp [A, B, C]
  ring

private lemma exp_one_ne_one : Real.exp 1 ≠ 1 :=
  ne_of_gt (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

private lemma exp_two_ne_one : Real.exp 2 ≠ 1 :=
  ne_of_gt (by linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)])

/-- Specialization $\mathfrak{D}_0(x; e) = \frac{1}{e - 1}$ at $\lambda = e$. -/
theorem apostolDaeheePolyFun_zero_exp_one (x : ℝ) :
    apostolDaeheePolyFun 0 x (Real.exp 1) = 1 / (Real.exp 1 - 1) := by
  rw [apostolDaeheePolyFun_zero x (Real.exp_pos 1) exp_one_ne_one, Real.log_exp]

/-- Specialization
$\mathfrak{D}_1(x; e) = \frac{e (x + 1)}{e - 1} - \frac{e^2}{(e - 1)^2}$ at $\lambda = e$. -/
theorem apostolDaeheePolyFun_one_exp_one (x : ℝ) :
    apostolDaeheePolyFun 1 x (Real.exp 1) =
      Real.exp 1 * (x + 1) / (Real.exp 1 - 1) - (Real.exp 1) ^ 2 / (Real.exp 1 - 1) ^ 2 := by
  rw [apostolDaeheePolyFun_one x (Real.exp_pos 1) exp_one_ne_one, Real.log_exp]
  ring

/-- Specialization
$\mathfrak{D}_2(x; e)
= \frac{e^2 (x^2 + x - 1)}{e - 1} - \frac{2 e^3 (x + 1)}{(e - 1)^2} + \frac{2 e^4}{(e - 1)^3}$
at $\lambda = e$. -/
theorem apostolDaeheePolyFun_two_exp_one (x : ℝ) :
    apostolDaeheePolyFun 2 x (Real.exp 1) =
      (Real.exp 1) ^ 2 * (x ^ 2 + x - 1) / (Real.exp 1 - 1) -
        2 * (Real.exp 1) ^ 3 * (x + 1) / (Real.exp 1 - 1) ^ 2 +
        2 * (Real.exp 1) ^ 4 / (Real.exp 1 - 1) ^ 3 := by
  rw [apostolDaeheePolyFun_two x (Real.exp_pos 1) exp_one_ne_one, Real.log_exp]
  ring

/-- Specialization $\mathfrak{D}_0(x; e^2) = \frac{2}{e^2 - 1}$ at $\lambda = e^2$. -/
theorem apostolDaeheePolyFun_zero_exp_two (x : ℝ) :
    apostolDaeheePolyFun 0 x (Real.exp 2) = 2 / (Real.exp 2 - 1) := by
  rw [apostolDaeheePolyFun_zero x (Real.exp_pos 2) exp_two_ne_one, Real.log_exp]

/-- Specialization
$\mathfrak{D}_1(x; e^2) = \frac{e^2 (2 x + 1)}{e^2 - 1} - \frac{2 e^4}{(e^2 - 1)^2}$
at $\lambda = e^2$. -/
theorem apostolDaeheePolyFun_one_exp_two (x : ℝ) :
    apostolDaeheePolyFun 1 x (Real.exp 2) =
      Real.exp 2 * (2 * x + 1) / (Real.exp 2 - 1) -
        2 * (Real.exp 2) ^ 2 / (Real.exp 2 - 1) ^ 2 := by
  rw [apostolDaeheePolyFun_one x (Real.exp_pos 2) exp_two_ne_one, Real.log_exp]
  ring

/-- Specialization
$\mathfrak{D}_2(x; e^2)
= \frac{e^4 (2 x^2 - 1)}{e^2 - 1} - \frac{2 e^6 (2 x + 1)}{(e^2 - 1)^2}
  + \frac{4 e^8}{(e^2 - 1)^3}$
at $\lambda = e^2$. -/
theorem apostolDaeheePolyFun_two_exp_two (x : ℝ) :
    apostolDaeheePolyFun 2 x (Real.exp 2) =
      (Real.exp 2) ^ 2 * (2 * x ^ 2 - 1) / (Real.exp 2 - 1) -
        2 * (Real.exp 2) ^ 3 * (2 * x + 1) / (Real.exp 2 - 1) ^ 2 +
        4 * (Real.exp 2) ^ 4 / (Real.exp 2 - 1) ^ 3 := by
  rw [apostolDaeheePolyFun_two x (Real.exp_pos 2) exp_two_ne_one, Real.log_exp]
  ring

/-- Joint intended-domain witness at $\lambda = 3 / 2$, $z = 2$, $n = 2$, and $t = 1 / 6$:
simultaneously verifies the analytic convergence domain, the computational equivalence
`dPolyImpl 2 (3 / 2) 2 = apostolDaeheePolyFun 2 2 (3 / 2)`, exact degree $2$ and positive leading
coefficient, strict convexity of $x \mapsto \mathfrak{D}_2(x; 3 / 2)$, and the closed-form value of
the variable-endpoint integral $\int_0^2 \mathfrak{D}_2(x; 3 / 2)\, \mathrm{d}x$. -/
theorem exists_integralCauchy_witness :
    (0 : ℝ) < 3 / 2 ∧
      (3 / 2 : ℝ) ≠ 1 ∧
      (1 / 6 : ℝ) ≠ 0 ∧
      |(3 / 2 : ℝ) * (1 / 6)| < 1 ∧
      |(3 / 2 : ℝ) ^ 2 * (1 / 6)| < |(3 / 2 : ℝ) - 1| ∧
      dPolyImpl 2 (3 / 2) 2 = apostolDaeheePolyFun 2 2 (3 / 2) ∧
      apostolDaeheePolyFun 2 2 (3 / 2) = -27 / 2 + 36 * Real.log (3 / 2) ∧
      (apostolDaeheePoly 2 (3 / 2)).natDegree = 2 ∧
      0 < (apostolDaeheePoly 2 (3 / 2)).leadingCoeff ∧
      StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ apostolDaeheePolyFun 2 x (3 / 2)) ∧
      ∫ x in (0 : ℝ)..2, apostolDaeheePolyFun 2 x (3 / 2) =
        -45 + 111 * Real.log (3 / 2) := by
  have hlam : (0 : ℝ) < 3 / 2 := by norm_num
  have hlam1 : (3 / 2 : ℝ) ≠ 1 := by norm_num
  have hval : apostolDaeheePolyFun 2 2 (3 / 2) = -27 / 2 + 36 * Real.log (3 / 2) := by
    rw [apostolDaeheePolyFun_two 2 hlam hlam1]
    norm_num
  have hint :
      ∫ x in (0 : ℝ)..2, apostolDaeheePolyFun 2 x (3 / 2) =
        -45 + 111 * Real.log (3 / 2) := by
    rw [integral_zero_apostolDaeheePolyFun hlam 2 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show 2 + 1 - 0 = 3 from rfl, show 2 + 1 - 1 = 2 from rfl, show 2 + 1 - 2 = 1 from rfl,
      show 2 + 1 - 3 = 0 from rfl, cauchyNumber_zero, cauchyNumber_one, cauchyNumber_two,
      cauchyNumber_three, apostolDaeheePolyFun_three 2 hlam hlam1,
      apostolDaeheePolyFun_two 2 hlam hlam1, apostolDaeheePolyFun_one 2 hlam hlam1,
      apostolDaeheePolyFun_zero 2 hlam hlam1, apostolDaeheeNumber_three hlam hlam1,
      apostolDaeheeNumber_two hlam hlam1, apostolDaeheeNumber_one hlam hlam1,
      apostolDaeheeNumber_zero hlam hlam1]
    norm_num [Nat.choose]
    ring
  refine ⟨hlam, hlam1, by norm_num, by norm_num, by norm_num,
    dPolyImpl_eq_apostolDaeheePolyFun hlam hlam1 2 2, hval,
    natDegree_apostolDaeheePoly hlam 2, leadingCoeff_apostolDaeheePoly_pos hlam 2,
    strictConvexOn_apostolDaeheePolyFun_two hlam, hint⟩

end Papers.arxiv_2012_09208

end
