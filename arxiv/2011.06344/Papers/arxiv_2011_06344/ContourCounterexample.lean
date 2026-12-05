module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky and Dylan Phung,
   "Remarks on results by Müger and Tuset on the moments of polynomials",
   arXiv:2011.06344 (v1), https://arxiv.org/abs/2011.06344. Original paper copyright (c) 2020
   Greg Markowsky and Dylan Phung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Moments.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Contour.ArcFTC

/-!
# Complex Contour Counterexample to Interval Supremum Moment Growth

Formalization of the complex-coefficient quadratic counterexample
$f(z) = 1 - (z + i/2)^2$ from Greg Markowsky and Dylan Phung, *Remarks on results by Müger and
Tuset on the moments of polynomials*, `arXiv:2011.06344v1`, showing that for polynomials with
complex coefficients the asymptotic root-moment growth $L(f) = \limsup_{p \to \infty} |M_p|^{1/p}$
can be strictly smaller than the uniform supremum norm on the integration interval.

On $[-1, 1]$, the polynomial $f(z) = 1 - (z + i/2)^2$ attains its maximum modulus at $z = 0$ with
$\sup_{x \in [-1, 1]} |f(x)| = |f(0)| = 5/4$. Changing variables $w = f(z)$ via the reflected
square-root inverse branch $f^{-1}(w) = \sqrt{1 - w} - i/2$ holomorphic on
$\mathbb{C} \setminus (-\infty, 1]$ expresses the $p$-th moment $M_p = \int_{-1}^1 f(x)^p \, dx$
as a contour integral along the parabolic arc $\mathcal{P} = f([-1, 1])$, deforms $\mathcal{P}$ by
Cauchy's theorem to the circular arc $\mathcal{C}$ of radius $\sqrt{17}/4$ connecting
$1/4 + i$ and $1/4 - i$, and applies the $ML$-inequality on $\mathcal{C}$ to establish
$|M_p| \le K \cdot 17^{p/2} / 4^p$ and hence $L(f) \le \sqrt{17}/4 < 5/4$. Composing with the
affine reparametrization $2X - 1$ transports the strict inequality to $[0, 1]$.

## Main declarations

- **Shifted square $f_1$ and complex counterexample polynomial $f$**:
  `Papers.arxiv_2011_06344.markowskyPhungShiftedSqPoly`,
  `Papers.arxiv_2011_06344.markowskyPhungComplexPoly`,
  `Papers.arxiv_2011_06344.derivative_markowskyPhungComplexPoly`,
  `Papers.arxiv_2011_06344.natDegree_markowskyPhungComplexPoly`,
  `Papers.arxiv_2011_06344.markowskyPhungComplexPoly_ne_zero`,
  `Papers.arxiv_2011_06344.coeff_one_markowskyPhungComplexPoly_im_ne_zero`.
- **Exact supremum on $[-1, 1]$**:
  `Papers.arxiv_2011_06344.norm_eval_zero_markowskyPhungComplexPoly`,
  `Papers.arxiv_2011_06344.normSq_eval_markowskyPhungComplexPoly_ofReal`,
  `Papers.arxiv_2011_06344.intervalSupNorm_markowskyPhungComplexPoly_eq_norm_eval_zero`,
  `Papers.arxiv_2011_06344.intervalSupNorm_markowskyPhungComplexPoly`.
- **Parabolic arc geometry and reflected square-root inverse branch**:
  `Papers.arxiv_2011_06344.image_markowskyPhungShiftedSqPoly_Icc`,
  `Papers.arxiv_2011_06344.image_markowskyPhungComplexPoly_Icc`,
  `Papers.arxiv_2011_06344.reflectedSlitPlane`, `Papers.arxiv_2011_06344.isOpen_reflectedSlitPlane`,
  `Papers.arxiv_2011_06344.reflectedSqrt`, `Papers.arxiv_2011_06344.hasDerivAt_reflectedSqrt`,
  `Papers.arxiv_2011_06344.differentiableOn_reflectedSqrt`,
  `Papers.arxiv_2011_06344.markowskyPhungInv`,
  `Papers.arxiv_2011_06344.eval_markowskyPhungComplexPoly_markowskyPhungInv`,
  `Papers.arxiv_2011_06344.markowskyPhungInv_eval_markowskyPhungComplexPoly_ofReal`.
- **Contour representation, Cauchy deformation from $\mathcal{P}$ to $\mathcal{C}$, and
  $ML$-inequality**:
  `Papers.arxiv_2011_06344.parabolicArcContour`, `Papers.arxiv_2011_06344.circularArcAngle`,
  `Papers.arxiv_2011_06344.circularArcContour`, `Papers.arxiv_2011_06344.momentContourIntegrand`,
  `Papers.arxiv_2011_06344.differentiableOn_momentContourIntegrand`,
  `Papers.arxiv_2011_06344.intervalMoment_markowskyPhungComplexPoly_eq_parabolicContour`,
  `Papers.arxiv_2011_06344.parabolicContour_integral_eq_circularContour_integral`,
  `Papers.arxiv_2011_06344.norm_intervalMoment_markowskyPhungComplexPoly_le_ml`,
  `Papers.arxiv_2011_06344.exists_norm_intervalMoment_markowskyPhungComplexPoly_le`.
- **Asymptotic moment bound and refutation of complex sup-norm equality**:
  `Papers.arxiv_2011_06344.asympMomentGrowth_markowskyPhungComplexPoly_le`,
  `Papers.arxiv_2011_06344.markowskyPhungComplexPoly_sup_and_asympMomentGrowth`,
  `Papers.arxiv_2011_06344.asympMomentGrowth_lt_intervalSupNorm_markowskyPhungComplexPoly`,
  `Papers.arxiv_2011_06344.markowskyPhungUnitPoly`,
  `Papers.arxiv_2011_06344.asympMomentGrowth_lt_intervalSupNorm_markowskyPhungUnitPoly`,
  `Papers.arxiv_2011_06344.not_forall_asympMomentGrowth_eq_intervalSupNorm`.

## Source correspondence

- `main.tex` (`arXiv:2011.06344v1`, lines 106–140):
  - Line 106 (affine reduction to $[-1, 1]$, complex quadratic $f(x) = 1 - (x + i/2)^2$ with a
    non-real coefficient): `Papers.arxiv_2011_06344.markowskyPhungComplexPoly`,
    `Papers.arxiv_2011_06344.coeff_one_markowskyPhungComplexPoly_im_ne_zero`,
    `Papers.arxiv_2011_06344.markowskyPhungUnitPoly`,
    `Papers.arxiv_2011_06344.not_forall_asympMomentGrowth_eq_intervalSupNorm`.
  - Lines 108–110 (Proposition 3: $\sup_{x \in [-1, 1]} |f(x)| = |f(0)| = 5/4$ and
    $L(f) \le \sqrt{17}/4$):
    `Papers.arxiv_2011_06344.intervalSupNorm_markowskyPhungComplexPoly_eq_norm_eval_zero`,
    `Papers.arxiv_2011_06344.intervalSupNorm_markowskyPhungComplexPoly`,
    `Papers.arxiv_2011_06344.asympMomentGrowth_markowskyPhungComplexPoly_le`,
    `Papers.arxiv_2011_06344.markowskyPhungComplexPoly_sup_and_asympMomentGrowth`.
  - Line 112 (parabolic arcs $f_1([-1, 1])$ and $f([-1, 1])$, reflection about $1/2$, branch cut
    $(-\infty, 1]$, and inverse branch $f^{-1}(w) = \sqrt{1 - w} - i/2$):
    `Papers.arxiv_2011_06344.markowskyPhungShiftedSqPoly`,
    `Papers.arxiv_2011_06344.image_markowskyPhungShiftedSqPoly_Icc`,
    `Papers.arxiv_2011_06344.one_sub_eval_markowskyPhungShiftedSqPoly`,
    `Papers.arxiv_2011_06344.image_markowskyPhungComplexPoly_Icc`,
    `Papers.arxiv_2011_06344.reflectedSlitPlane`, `Papers.arxiv_2011_06344.reflectedSqrt`,
    `Papers.arxiv_2011_06344.markowskyPhungInv`,
    `Papers.arxiv_2011_06344.eval_markowskyPhungComplexPoly_markowskyPhungInv`,
    `Papers.arxiv_2011_06344.markowskyPhungInv_eval_markowskyPhungComplexPoly_ofReal`.
  - Lines 114–127 (change of variables $w = f(z)$ to the parabolic contour $\mathcal{P}$ and
    Cauchy contour deformation to the circular arc $\mathcal{C} \subset \{x^2 + y^2 = 17/16\}$):
    `Papers.arxiv_2011_06344.parabolicArcContour`, `Papers.arxiv_2011_06344.circularArcAngle`,
    `Papers.arxiv_2011_06344.circularArcContour`, `Papers.arxiv_2011_06344.momentContourIntegrand`,
    `Papers.arxiv_2011_06344.intervalMoment_markowskyPhungComplexPoly_eq_parabolicContour`,
    `Papers.arxiv_2011_06344.parabolicContour_integral_eq_circularContour_integral`,
    `Papers.arxiv_2011_06344.intervalMoment_markowskyPhungComplexPoly_eq_circularContour`.
  - Lines 132–138 ($ML$-inequality along $\mathcal{C}$ and deduction of $L(f) \le \sqrt{17}/4$):
    `Papers.arxiv_2011_06344.circularArcLength`,
    `Papers.arxiv_2011_06344.norm_intervalMoment_markowskyPhungComplexPoly_le_ml`,
    `Papers.arxiv_2011_06344.exists_norm_intervalMoment_markowskyPhungComplexPoly_le_pow`,
    `Papers.arxiv_2011_06344.exists_norm_intervalMoment_markowskyPhungComplexPoly_le`,
    `Papers.arxiv_2011_06344.asympMomentGrowth_markowskyPhungComplexPoly_le`.
  - Line 140 (ratio bound $\kappa(f) \le \sqrt{17}/5$):
    `Papers.arxiv_2011_06344.asympMomentGrowth_div_intervalSupNorm_markowskyPhungComplexPoly_le`.

-/

public section
noncomputable section

namespace Papers.arxiv_2011_06344

open Complex Polynomial MeasureTheory Set Filter PaperLib.Polynomial
open scoped Polynomial Real

/-! ### 1. The Complex Quadratic $f(z) = 1 - (z + i/2)^2$ and Shifted Square $f_1(z)$ -/

/-- The shifted-square auxiliary polynomial $f_1(z) = (z + i/2)^2 \in \mathbb{C}[X]$. -/
@[expose] def markowskyPhungShiftedSqPoly : ℂ[X] := (X + C (Complex.I / 2)) ^ 2
theorem markowskyPhungShiftedSqPoly_def :
    markowskyPhungShiftedSqPoly = (X + C (Complex.I / 2)) ^ 2 := rfl
@[simp, grind =] theorem eval_markowskyPhungShiftedSqPoly (z : ℂ) :
    markowskyPhungShiftedSqPoly.eval z = (z + Complex.I / 2) ^ 2 := by
  simp [markowskyPhungShiftedSqPoly]

/-- The Markowsky–Phung complex quadratic polynomial $f(z) = 1 - (z + i/2)^2 \in \mathbb{C}[X]$. -/
@[expose] def markowskyPhungComplexPoly : ℂ[X] := 1 - (X + C (Complex.I / 2)) ^ 2
theorem markowskyPhungComplexPoly_def :
    markowskyPhungComplexPoly = 1 - (X + C (Complex.I / 2)) ^ 2 := rfl
/-- `markowskyPhungComplexPoly` equals $1 - f_1$. -/
theorem markowskyPhungComplexPoly_eq_one_sub_shiftedSqPoly :
    markowskyPhungComplexPoly = 1 - markowskyPhungShiftedSqPoly := rfl
@[simp, grind =] theorem eval_markowskyPhungComplexPoly (z : ℂ) :
    markowskyPhungComplexPoly.eval z = 1 - (z + Complex.I / 2) ^ 2 := by
  simp [markowskyPhungComplexPoly]
/-- Reflection identity $1 - f_1(z) = f(z)$ (reflection across $1/2$ in $\mathbb{C}$). -/
theorem one_sub_eval_markowskyPhungShiftedSqPoly (z : ℂ) :
    1 - markowskyPhungShiftedSqPoly.eval z = markowskyPhungComplexPoly.eval z := by simp

/-- Expanded monomial form $f(X) = -X^2 - i X + 5/4$ of `markowskyPhungComplexPoly`. -/
theorem markowskyPhungComplexPoly_eq_expanded :
    markowskyPhungComplexPoly = -X ^ 2 - C Complex.I * X + C (5 / 4 : ℂ) := by
  apply Polynomial.funext; intro z
  simp only [eval_markowskyPhungComplexPoly, eval_add, eval_sub, eval_neg, eval_pow, eval_mul,
    eval_C, eval_X]
  ring_nf; simp only [Complex.I_sq]; ring

/-- The formal derivative of $f(X) = 1 - (X + i/2)^2$ is $-2(X + i/2)$. -/
theorem derivative_markowskyPhungComplexPoly :
    markowskyPhungComplexPoly.derivative = -2 * (X + C (Complex.I / 2)) := by
  rw [markowskyPhungComplexPoly_eq_expanded]; apply Polynomial.funext; intro z
  simp only [derivative_add, derivative_sub, derivative_neg, derivative_pow, derivative_X,
    derivative_mul, derivative_C, zero_mul, zero_add, add_zero, mul_one, eval_sub, eval_neg,
    eval_mul, eval_ofNat, eval_pow, eval_X, eval_C, eval_add]
  ring
@[simp, grind =] theorem eval_derivative_markowskyPhungComplexPoly (z : ℂ) :
    markowskyPhungComplexPoly.derivative.eval z = -2 * (z + Complex.I / 2) := by
  rw [derivative_markowskyPhungComplexPoly]; simp

/-- The linear coefficient of $f(X) = 1 - (X + i/2)^2$ has imaginary part $-1$. -/
theorem coeff_one_markowskyPhungComplexPoly_im :
    (markowskyPhungComplexPoly.coeff 1).im = -1 := by
  rw [markowskyPhungComplexPoly_eq_expanded]; simp [coeff_X_pow]

/-- `markowskyPhungComplexPoly` has a strictly non-real linear coefficient. -/
theorem coeff_one_markowskyPhungComplexPoly_im_ne_zero :
    (markowskyPhungComplexPoly.coeff 1).im ≠ 0 := by
  rw [coeff_one_markowskyPhungComplexPoly_im]; norm_num

/-- `markowskyPhungComplexPoly` has degree $2$. -/
theorem natDegree_markowskyPhungComplexPoly :
    markowskyPhungComplexPoly.natDegree = 2 := by
  rw [markowskyPhungComplexPoly_eq_expanded]
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
    have h2 : n ≠ 2 := by omega
    have h1 : 1 ≠ n := by omega
    have h0 : n ≠ 0 := by omega
    simp [coeff_X_pow, coeff_X, coeff_C, h2, h1, h0]
  · simp [coeff_X_pow]

/-- `markowskyPhungComplexPoly` is nonzero. -/
theorem markowskyPhungComplexPoly_ne_zero : markowskyPhungComplexPoly ≠ 0 := by
  intro h; have hdeg := natDegree_markowskyPhungComplexPoly; rw [h, natDegree_zero] at hdeg; omega

/-! ### 2. Exact Supremum of $f$ on $[-1, 1]$ -/

private lemma re_eval_markowskyPhungShiftedSqPoly_ofReal (x : ℝ) :
    (markowskyPhungShiftedSqPoly.eval (x : ℂ)).re = x ^ 2 - 1 / 4 := by
  rw [eval_markowskyPhungShiftedSqPoly, sq]
  simp only [mul_re, add_re, ofReal_re, div_ofNat_re, I_re, zero_div, add_zero, add_im, ofReal_im,
    div_ofNat_im, I_im, zero_add]
  ring

private lemma im_eval_markowskyPhungShiftedSqPoly_ofReal (x : ℝ) :
    (markowskyPhungShiftedSqPoly.eval (x : ℂ)).im = x := by
  rw [eval_markowskyPhungShiftedSqPoly, sq]
  simp only [mul_im, add_re, ofReal_re, div_ofNat_re, I_re, zero_div, add_zero, add_im, ofReal_im,
    div_ofNat_im, I_im, zero_add]
  ring

private lemma re_eval_markowskyPhungComplexPoly_ofReal (x : ℝ) :
    (markowskyPhungComplexPoly.eval (x : ℂ)).re = -x ^ 2 + 5 / 4 := by
  rw [← one_sub_eval_markowskyPhungShiftedSqPoly, sub_re, one_re,
    re_eval_markowskyPhungShiftedSqPoly_ofReal]
  ring

private lemma im_eval_markowskyPhungComplexPoly_ofReal (x : ℝ) :
    (markowskyPhungComplexPoly.eval (x : ℂ)).im = -x := by
  rw [← one_sub_eval_markowskyPhungShiftedSqPoly, sub_im, one_im,
    im_eval_markowskyPhungShiftedSqPoly_ofReal, zero_sub]

/-- At $z = 0$, $f(0) = 5/4$. -/
theorem eval_zero_markowskyPhungComplexPoly : markowskyPhungComplexPoly.eval 0 = 5 / 4 := by
  simp only [eval_markowskyPhungComplexPoly, zero_add]; ring_nf; simp only [Complex.I_sq]; ring
/-- At $z = 0$, $|f(0)| = 5/4$. -/
theorem norm_eval_zero_markowskyPhungComplexPoly :
    ‖markowskyPhungComplexPoly.eval 0‖ = 5 / 4 := by
  rw [eval_zero_markowskyPhungComplexPoly]; norm_num
/-- Exact squared-modulus identity $|f(x)|^2 = \frac{25}{16} - x^2\left(\frac{3}{2} - x^2\right)$
for all $x \in \mathbb{R}$. -/
theorem normSq_eval_markowskyPhungComplexPoly_ofReal (x : ℝ) :
    Complex.normSq (markowskyPhungComplexPoly.eval (x : ℂ)) =
      25 / 16 - x ^ 2 * (3 / 2 - x ^ 2) := by
  rw [Complex.normSq_apply, re_eval_markowskyPhungComplexPoly_ofReal,
    im_eval_markowskyPhungComplexPoly_ofReal]; ring

/-- The uniform supremum of $|f(x)|$ on $[-1, 1]$ equals $5/4$. -/
theorem intervalSupNorm_markowskyPhungComplexPoly :
    intervalSupNorm markowskyPhungComplexPoly (-1) 1 = 5 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [intervalSupNorm_le_iff _ (by norm_num)]; intro x hx
    rcases Set.mem_Icc.mp hx with ⟨hx1, hx2⟩
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    have hnsq : Complex.normSq (markowskyPhungComplexPoly.eval (x : ℂ)) ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [normSq_eval_markowskyPhungComplexPoly_ofReal]; nlinarith [sq_nonneg x]
    rw [Complex.norm_def]; exact (Real.sqrt_le_sqrt hnsq).trans_eq (Real.sqrt_sq (by norm_num))
  · rw [← norm_eval_zero_markowskyPhungComplexPoly, ← Complex.ofReal_zero]
    exact norm_eval_le_intervalSupNorm markowskyPhungComplexPoly (by norm_num)
/-- The uniform supremum of $|f(x)|$ on $[-1, 1]$ is attained at $0$:
$\sup_{x \in [-1, 1]} |f(x)| = |f(0)|$. -/
theorem intervalSupNorm_markowskyPhungComplexPoly_eq_norm_eval_zero :
    intervalSupNorm markowskyPhungComplexPoly (-1) 1 = ‖markowskyPhungComplexPoly.eval 0‖ := by
  rw [intervalSupNorm_markowskyPhungComplexPoly, norm_eval_zero_markowskyPhungComplexPoly]

/-! ### 3. Parabolic Arc Geometry and the Reflected Square-Root Inverse Branch -/

/-- Left endpoint of $f_1([-1, 1])$: $f_1(-1) = 3/4 - i$. -/
theorem eval_neg_one_markowskyPhungShiftedSqPoly :
    markowskyPhungShiftedSqPoly.eval (-1) = 3 / 4 - Complex.I := by
  simp only [eval_markowskyPhungShiftedSqPoly]; ring_nf; simp only [Complex.I_sq]; ring
/-- Right endpoint of $f_1([-1, 1])$: $f_1(1) = 3/4 + i$. -/
theorem eval_one_markowskyPhungShiftedSqPoly :
    markowskyPhungShiftedSqPoly.eval 1 = 3 / 4 + Complex.I := by
  simp only [eval_markowskyPhungShiftedSqPoly]; ring_nf; simp only [Complex.I_sq]; ring

/-- The polynomial $f_1(z) = (z + i/2)^2$ maps $[-1, 1]$ onto the parabolic sub-arc
$\{w \in \mathbb{C} : \mathrm{Re}\, w = (\mathrm{Im}\, w)^2 - 1/4,\; \mathrm{Im}\, w \in [-1, 1]\}$
between $3/4 - i$ and $3/4 + i$. -/
theorem image_markowskyPhungShiftedSqPoly_Icc :
    (fun x : ℝ ↦ markowskyPhungShiftedSqPoly.eval (x : ℂ)) '' Set.Icc (-1) 1 =
      {w : ℂ | w.re = w.im ^ 2 - 1 / 4 ∧ w.im ∈ Set.Icc (-1) 1} := by
  ext w; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, re_eval_markowskyPhungShiftedSqPoly_ofReal,
      im_eval_markowskyPhungShiftedSqPoly_ofReal]
    exact ⟨rfl, hx⟩
  · rintro ⟨hre, him⟩
    refine ⟨w.im, him, Complex.ext ?_ ?_⟩
    · rw [re_eval_markowskyPhungShiftedSqPoly_ofReal, hre]
    · rw [im_eval_markowskyPhungShiftedSqPoly_ofReal]

/-- Left endpoint of $f([-1, 1])$: $f(-1) = 1/4 + i$. -/
theorem eval_neg_one_markowskyPhungComplexPoly :
    markowskyPhungComplexPoly.eval (-1) = 1 / 4 + Complex.I := by
  rw [← one_sub_eval_markowskyPhungShiftedSqPoly, eval_neg_one_markowskyPhungShiftedSqPoly]; ring

/-- Right endpoint of $f([-1, 1])$: $f(1) = 1/4 - i$. -/
theorem eval_one_markowskyPhungComplexPoly :
    markowskyPhungComplexPoly.eval 1 = 1 / 4 - Complex.I := by
  rw [← one_sub_eval_markowskyPhungShiftedSqPoly, eval_one_markowskyPhungShiftedSqPoly]; ring

/-- The polynomial $f(z) = 1 - (z + i/2)^2$ maps $[-1, 1]$ onto the parabolic sub-arc
$\{w \in \mathbb{C} : \mathrm{Re}\, w = -(\mathrm{Im}\, w)^2 + 5/4,\; \mathrm{Im}\, w \in [-1, 1]\}$
connecting $1/4 + i$ and $1/4 - i$. -/
theorem image_markowskyPhungComplexPoly_Icc :
    (fun x : ℝ ↦ markowskyPhungComplexPoly.eval (x : ℂ)) '' Set.Icc (-1) 1 =
      {w : ℂ | w.re = -w.im ^ 2 + 5 / 4 ∧ w.im ∈ Set.Icc (-1) 1} := by
  ext w; constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Set.mem_Icc.mp hx with ⟨hx1, hx2⟩
    rw [Set.mem_ofPred_eq, re_eval_markowskyPhungComplexPoly_ofReal,
      im_eval_markowskyPhungComplexPoly_ofReal]
    exact ⟨by ring, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hre, him⟩
    rcases Set.mem_Icc.mp him with ⟨him1, him2⟩
    refine ⟨-w.im, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, Complex.ext ?_ ?_⟩
    · rw [re_eval_markowskyPhungComplexPoly_ofReal, hre]; ring
    · rw [im_eval_markowskyPhungComplexPoly_ofReal, neg_neg]

/-- The complement $\mathbb{C} \setminus (-\infty, 1]$ of the reflected branch cut
$(-\infty, 1]$. -/
@[expose] def reflectedSlitPlane : Set ℂ := {w : ℂ | ¬ (w.re ≤ 1 ∧ w.im = 0)}
theorem reflectedSlitPlane_def : reflectedSlitPlane = {w : ℂ | ¬ (w.re ≤ 1 ∧ w.im = 0)} := rfl
theorem mem_reflectedSlitPlane_iff {w : ℂ} :
    w ∈ reflectedSlitPlane ↔ ¬ (w.re ≤ 1 ∧ w.im = 0) := Iff.rfl

@[simp, grind =] theorem mem_reflectedSlitPlane {w : ℂ} :
    w ∈ reflectedSlitPlane ↔ w - 1 ∈ Complex.slitPlane := by
  rw [mem_reflectedSlitPlane_iff, Complex.mem_slitPlane_iff, sub_re, one_re, sub_im, one_im,
    sub_zero]
  push Not
  constructor
  · intro h
    by_cases hlt : w.re ≤ 1
    · exact Or.inr (h hlt)
    · exact Or.inl (by linarith)
  · rintro (hgt | hne) hle
    · linarith
    · exact hne

/-- The reflected slit plane $\mathbb{C} \setminus (-\infty, 1]$ is open in $\mathbb{C}$. -/
theorem isOpen_reflectedSlitPlane : IsOpen reflectedSlitPlane := by
  have heq : reflectedSlitPlane = (fun w : ℂ ↦ w - 1) ⁻¹' Complex.slitPlane :=
    Set.ext fun _ ↦ mem_reflectedSlitPlane
  rw [heq]; exact Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)

/-- The holomorphic branch $\sqrt{1 - w} := i \sqrt{w - 1}$ on $\mathbb{C} \setminus (-\infty, 1]$,
which agrees with $r^{1/2} e^{i\theta/2}$ when $1 - w = r e^{i\theta}$ ($0 < \theta < 2\pi$) and
takes positive imaginary part on `reflectedSlitPlane`. -/
@[expose] def reflectedSqrt (w : ℂ) : ℂ := Complex.I * Complex.sqrt (w - 1)
theorem reflectedSqrt_def (w : ℂ) : reflectedSqrt w = Complex.I * Complex.sqrt (w - 1) := rfl

/-- Algebraic squaring identity $(\sqrt{1 - w})^2 = 1 - w$ for all $w \in \mathbb{C}$. -/
@[simp, grind =] theorem sq_reflectedSqrt (w : ℂ) :
    reflectedSqrt w ^ 2 = 1 - w := by
  rw [reflectedSqrt_def, mul_pow, Complex.I_sq, Complex.sq_sqrt]; ring

/-- On `reflectedSlitPlane`, `reflectedSqrt w` has strictly positive imaginary part. -/
theorem im_reflectedSqrt_pos {w : ℂ} (hw : w ∈ reflectedSlitPlane) :
    0 < (reflectedSqrt w).im := by
  rw [reflectedSqrt_def, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, Complex.sqrt_re_pos_iff]
  exact mem_reflectedSlitPlane.mp hw

/-- On `reflectedSlitPlane`, `reflectedSqrt w` never vanishes. -/
theorem reflectedSqrt_ne_zero {w : ℂ} (hw : w ∈ reflectedSlitPlane) :
    reflectedSqrt w ≠ 0 := by
  intro h0; have him := im_reflectedSqrt_pos hw; rw [h0, zero_im] at him; exact lt_irrefl 0 him

private lemma hasDerivAt_sqrt_inv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
  have hd := Complex.hasDerivAt_sqrt hz
  have hsq : HasDerivAt (Complex.sqrt ^ 2)
      (2 * Complex.sqrt z ^ (2 - 1) * (z ^ (-1 / 2 : ℂ) / 2)) z := hd.pow 2
  have hfun : (Complex.sqrt ^ 2 : ℂ → ℂ) = id := by ext u; exact Complex.sq_sqrt u
  have hrel : 2 * Complex.sqrt z ^ (2 - 1) * (z ^ (-1 / 2 : ℂ) / 2) = 1 := by
    rw [hfun] at hsq; exact hsq.unique (hasDerivAt_id z)
  have hne : Complex.sqrt z ≠ 0 := by
    intro h0; have hpos := (Complex.sqrt_re_pos_iff z).mpr hz; rw [h0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  refine hd.congr_deriv ?_
  have h2ne : 2 * Complex.sqrt z ≠ 0 := mul_ne_zero two_ne_zero hne
  apply mul_left_cancel₀ h2ne
  calc 2 * Complex.sqrt z * (z ^ (-1 / 2 : ℂ) / 2)
      = 2 * Complex.sqrt z ^ (2 - 1) * (z ^ (-1 / 2 : ℂ) / 2) := by simp
    _ = 1 := hrel
    _ = 2 * Complex.sqrt z * (1 / (2 * Complex.sqrt z)) := (mul_one_div_cancel h2ne).symm

/-- Derivative formula $\frac{d}{dw}\sqrt{1 - w} = \frac{-1}{2\sqrt{1 - w}}$ on
`reflectedSlitPlane`. -/
theorem hasDerivAt_reflectedSqrt {w : ℂ} (hw : w ∈ reflectedSlitPlane) :
    HasDerivAt reflectedSqrt (-1 / (2 * reflectedSqrt w)) w := by
  have hz : w - 1 ∈ Complex.slitPlane := mem_reflectedSlitPlane.mp hw
  have hne : Complex.sqrt (w - 1) ≠ 0 := by
    intro h0; have hpos := (Complex.sqrt_re_pos_iff (w - 1)).mpr hz; rw [h0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hcomp : HasDerivAt reflectedSqrt
      (Complex.I * ((1 / (2 * Complex.sqrt (w - 1))) * 1)) w := by
    change HasDerivAt (fun y : ℂ ↦ Complex.I * (Complex.sqrt ∘ fun x : ℂ ↦ id x - 1) y) _ w
    exact ((hasDerivAt_sqrt_inv hz).comp w ((hasDerivAt_id w).sub_const 1)).const_mul Complex.I
  refine hcomp.congr_deriv ?_
  rw [reflectedSqrt_def]; field_simp [hne, Complex.I_ne_zero]; simp [Complex.I_sq]

/-- `reflectedSqrt` is complex-differentiable on `reflectedSlitPlane`. -/
theorem differentiableOn_reflectedSqrt :
    DifferentiableOn ℂ reflectedSqrt reflectedSlitPlane :=
  fun _ hw ↦ (hasDerivAt_reflectedSqrt hw).differentiableAt.differentiableWithinAt

/-- The inverse branch $f^{-1}(w) = \sqrt{1 - w} - i/2$ of `markowskyPhungComplexPoly` on
$\mathbb{C} \setminus (-\infty, 1]$. -/
@[expose] def markowskyPhungInv (w : ℂ) : ℂ :=
  reflectedSqrt w - Complex.I / 2

theorem markowskyPhungInv_def (w : ℂ) :
    markowskyPhungInv w = reflectedSqrt w - Complex.I / 2 := rfl

/-- Right-inverse identity $f(f^{-1}(w)) = w$ for all $w \in \mathbb{C}$. -/
@[grind =] theorem eval_markowskyPhungComplexPoly_markowskyPhungInv (w : ℂ) :
    markowskyPhungComplexPoly.eval (markowskyPhungInv w) = w := by
  rw [eval_markowskyPhungComplexPoly, markowskyPhungInv_def, sub_add_cancel, sq_reflectedSqrt]
  ring

/-- Derivative formula $(f^{-1})'(w) = \frac{-1}{2\sqrt{1 - w}}$ on `reflectedSlitPlane`. -/
theorem hasDerivAt_markowskyPhungInv {w : ℂ} (hw : w ∈ reflectedSlitPlane) :
    HasDerivAt markowskyPhungInv (-1 / (2 * reflectedSqrt w)) w :=
  (hasDerivAt_reflectedSqrt hw).sub_const (Complex.I / 2)

/-- `markowskyPhungInv` is complex-differentiable on `reflectedSlitPlane`. -/
theorem differentiableOn_markowskyPhungInv :
    DifferentiableOn ℂ markowskyPhungInv reflectedSlitPlane :=
  fun _ hw ↦ (hasDerivAt_markowskyPhungInv hw).differentiableAt.differentiableWithinAt

/-- Every real point $x \in \mathbb{R}$ maps under $f$ into the cut-free domain
`reflectedSlitPlane`. -/
theorem eval_markowskyPhungComplexPoly_ofReal_mem_reflectedSlitPlane (x : ℝ) :
    markowskyPhungComplexPoly.eval (x : ℂ) ∈ reflectedSlitPlane := by
  rw [mem_reflectedSlitPlane_iff, re_eval_markowskyPhungComplexPoly_ofReal,
    im_eval_markowskyPhungComplexPoly_ofReal]
  rintro ⟨hle, him⟩
  have hx : x = 0 := by linarith
  subst hx; norm_num at hle

/-- On the image of the real line, the reflected square root recovers $x + i/2$. -/
@[grind =] theorem reflectedSqrt_eval_markowskyPhungComplexPoly_ofReal (x : ℝ) :
    reflectedSqrt (markowskyPhungComplexPoly.eval (x : ℂ)) = (x : ℂ) + Complex.I / 2 := by
  set z : ℂ := markowskyPhungComplexPoly.eval (x : ℂ) - 1
  set u : ℂ := (1 / 2 : ℂ) - Complex.I * (x : ℂ)
  have hu2 : u ^ 2 = z := by
    simp only [u, z, eval_markowskyPhungComplexPoly]; ring_nf; simp only [Complex.I_sq]; ring
  have hsq : (Complex.sqrt z - u) * (Complex.sqrt z + u) = 0 := by
    calc (Complex.sqrt z - u) * (Complex.sqrt z + u)
        = Complex.sqrt z ^ 2 - u ^ 2 := by ring
      _ = z - z := by rw [Complex.sq_sqrt, hu2]
      _ = 0 := sub_self z
  have h_eq : Complex.sqrt z = u := by
    rcases mul_eq_zero.mp hsq with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hre0 : 0 ≤ (Complex.sqrt z).re := Complex.sqrt_re_nonneg z
      have hreu : u.re = 1 / 2 := by simp [u]
      have hsum : (Complex.sqrt z + u).re = 0 := by rw [hadd, zero_re]
      rw [add_re, hreu] at hsum; linarith
  rw [reflectedSqrt_def, show markowskyPhungComplexPoly.eval (x : ℂ) - 1 = z from rfl, h_eq]
  simp only [u]; ring_nf; simp only [Complex.I_sq]; ring

/-- Left-inverse identity $f^{-1}(f(x)) = x$ for all $x \in \mathbb{R}$. -/
@[grind =] theorem markowskyPhungInv_eval_markowskyPhungComplexPoly_ofReal (x : ℝ) :
    markowskyPhungInv (markowskyPhungComplexPoly.eval (x : ℂ)) = (x : ℂ) := by
  rw [markowskyPhungInv_def, reflectedSqrt_eval_markowskyPhungComplexPoly_ofReal]; ring

/-! ### 4. Contour Representation, Cauchy Deformation to $\mathcal{C}$, and $ML$-Inequality -/

/-- The parabolic contour $\mathcal{P} : [-1, 1] \to \mathbb{C}$, $t \mapsto f(t)$, running from
$1/4 + i$ at $t = -1$ to $1/4 - i$ at $t = 1$. -/
@[expose] def parabolicArcContour (t : ℝ) : ℂ := markowskyPhungComplexPoly.eval (t : ℂ)
theorem parabolicArcContour_def (t : ℝ) :
    parabolicArcContour t = markowskyPhungComplexPoly.eval (t : ℂ) := rfl
@[simp, grind =] theorem parabolicArcContour_neg_one :
    parabolicArcContour (-1) = 1 / 4 + Complex.I := by
  simpa [parabolicArcContour] using eval_neg_one_markowskyPhungComplexPoly
@[simp, grind =] theorem parabolicArcContour_one :
    parabolicArcContour 1 = 1 / 4 - Complex.I := by
  simpa [parabolicArcContour] using eval_one_markowskyPhungComplexPoly
/-- Image of $[-1, 1]$ under `parabolicArcContour`. -/
theorem image_parabolicArcContour_Icc :
    parabolicArcContour '' Set.Icc (-1) 1 =
      {w : ℂ | w.re = -w.im ^ 2 + 5 / 4 ∧ w.im ∈ Set.Icc (-1) 1} :=
  image_markowskyPhungComplexPoly_Icc
/-- The parabolic contour `parabolicArcContour` lies entirely inside `reflectedSlitPlane`. -/
theorem parabolicArcContour_mem_reflectedSlitPlane (t : ℝ) :
    parabolicArcContour t ∈ reflectedSlitPlane :=
  eval_markowskyPhungComplexPoly_ofReal_mem_reflectedSlitPlane t
/-- Real-parameter derivative of `parabolicArcContour`. -/
theorem hasDerivAt_parabolicArcContour (t : ℝ) :
    HasDerivAt parabolicArcContour (-2 * ((t : ℂ) + Complex.I / 2)) t := by
  have h := (markowskyPhungComplexPoly.hasDerivAt (t : ℂ)).comp_ofReal
  rw [eval_derivative_markowskyPhungComplexPoly] at h; exact h
/-- Explicit derivative formula `deriv parabolicArcContour t = -2 * (t + i / 2)` for all
$t \in \mathbb{R}$. -/
theorem deriv_parabolicArcContour (t : ℝ) :
    deriv parabolicArcContour t = -2 * ((t : ℂ) + Complex.I / 2) :=
  (hasDerivAt_parabolicArcContour t).deriv

/-- The half-angle $\theta_0 = \arctan 4 \in (0, \pi/2)$ of the circular contour $\mathcal{C}$. -/
@[expose] def circularArcAngle : ℝ := Real.arctan 4
theorem circularArcAngle_def : circularArcAngle = Real.arctan 4 := rfl
/-- The half-angle `circularArcAngle` is strictly positive. -/
theorem circularArcAngle_pos : 0 < circularArcAngle := by simp [circularArcAngle]
/-- The half-angle `circularArcAngle` is strictly less than $\pi / 2$. -/
theorem circularArcAngle_lt_pi_div_two : circularArcAngle < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two 4

/-- The circular-arc contour $\mathcal{C} : [-\arctan 4, \arctan 4] \to \mathbb{C}$,
$\theta \mapsto \frac{\sqrt{17}}{4} e^{-i\theta}$, connecting $1/4 + i$ and $1/4 - i$ along the
circle $\{x^2 + y^2 = 17/16\}$. -/
@[expose] def circularArcContour (θ : ℝ) : ℂ :=
  ((Real.sqrt 17 / 4 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
theorem circularArcContour_def (θ : ℝ) :
    circularArcContour θ = ((Real.sqrt 17 / 4 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := rfl

@[simp] private lemma re_circularArcContour (θ : ℝ) :
    (circularArcContour θ).re = Real.sqrt 17 / 4 * Real.cos θ := by
  have hexp : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [circularArcContour_def, hexp, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]; ring

@[simp] private lemma im_circularArcContour (θ : ℝ) :
    (circularArcContour θ).im = -(Real.sqrt 17 / 4 * Real.sin θ) := by
  have hexp : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [circularArcContour_def, hexp, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  simp only [mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- At $\theta = -\arctan 4$, `circularArcContour` starts at $1/4 + i$. -/
@[simp, grind =] theorem circularArcContour_neg_angle :
    circularArcContour (-circularArcAngle) = 1 / 4 + Complex.I := by
  have h17 : Real.sqrt 17 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcos : Real.cos circularArcAngle = 1 / Real.sqrt 17 := by
    rw [circularArcAngle_def, Real.cos_arctan]; norm_num
  have hsin : Real.sin circularArcAngle = 4 / Real.sqrt 17 := by
    rw [circularArcAngle_def, Real.sin_arctan]; norm_num
  apply Complex.ext
  · rw [re_circularArcContour, Real.cos_neg, hcos]
    simp only [add_re, div_ofNat_re, one_re, I_re, add_zero]; field_simp [h17]
  · rw [im_circularArcContour, Real.sin_neg, hsin]
    simp only [add_im, div_ofNat_im, one_im, zero_div, I_im, zero_add]; field_simp [h17]

/-- At $\theta = \arctan 4$, `circularArcContour` ends at $1/4 - i$. -/
@[simp, grind =] theorem circularArcContour_angle :
    circularArcContour circularArcAngle = 1 / 4 - Complex.I := by
  have h17 : Real.sqrt 17 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcos : Real.cos circularArcAngle = 1 / Real.sqrt 17 := by
    rw [circularArcAngle_def, Real.cos_arctan]; norm_num
  have hsin : Real.sin circularArcAngle = 4 / Real.sqrt 17 := by
    rw [circularArcAngle_def, Real.sin_arctan]; norm_num
  apply Complex.ext
  · rw [re_circularArcContour, hcos]
    simp only [sub_re, div_ofNat_re, one_re, I_re, sub_zero]; field_simp [h17]
  · rw [im_circularArcContour, hsin]
    simp only [sub_im, div_ofNat_im, one_im, zero_div, I_im, zero_sub]; field_simp [h17]

/-- Endpoint matching between `circularArcContour` and `parabolicArcContour` at the initial
endpoint $1/4 + i$. -/
theorem circularArcContour_neg_angle_eq_parabolicArcContour :
    circularArcContour (-circularArcAngle) = parabolicArcContour (-1) := by
  rw [circularArcContour_neg_angle, parabolicArcContour_neg_one]

/-- Endpoint matching between `circularArcContour` and `parabolicArcContour` at the terminal
endpoint $1/4 - i$. -/
theorem circularArcContour_angle_eq_parabolicArcContour :
    circularArcContour circularArcAngle = parabolicArcContour 1 := by
  rw [circularArcContour_angle, parabolicArcContour_one]

/-- Every point on `circularArcContour` has modulus $\sqrt{17}/4$. -/
@[simp, grind =] theorem norm_circularArcContour (θ : ℝ) :
    ‖circularArcContour θ‖ = Real.sqrt 17 / 4 := by
  rw [circularArcContour_def,
    show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Every point on `circularArcContour` lies on the circle $x^2 + y^2 = 17/16$. -/
theorem re_sq_add_im_sq_circularArcContour (θ : ℝ) :
    (circularArcContour θ).re ^ 2 + (circularArcContour θ).im ^ 2 = 17 / 16 := by
  have hnsq : Complex.normSq (circularArcContour θ) = ‖circularArcContour θ‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  rw [Complex.normSq_apply, norm_circularArcContour] at hnsq
  calc (circularArcContour θ).re ^ 2 + (circularArcContour θ).im ^ 2
      = (circularArcContour θ).re * (circularArcContour θ).re +
          (circularArcContour θ).im * (circularArcContour θ).im := by ring
    _ = (Real.sqrt 17 / 4) ^ 2 := hnsq
    _ = 17 / 16 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Uniform positive distance from `circularArcContour θ` to the branch point $1$:
$|w - 1| \ge \sqrt{17}/4 - 1 > 0$ for all $\theta \in \mathbb{R}$. -/
theorem norm_circularArcContour_sub_one_ge (θ : ℝ) :
    Real.sqrt 17 / 4 - 1 ≤ ‖circularArcContour θ - 1‖ := by
  have htri := norm_sub_norm_le (circularArcContour θ) 1
  rwa [norm_circularArcContour, norm_one] at htri

/-- Throughout $[-\arctan 4, \arctan 4]$, the circular arc $\mathcal{C}$ avoids the branch cut
$(-\infty, 1]$. -/
theorem circularArcContour_mem_reflectedSlitPlane {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-circularArcAngle) circularArcAngle) :
    circularArcContour θ ∈ reflectedSlitPlane := by
  rcases Set.mem_Icc.mp hθ with ⟨hθ1, hθ2⟩
  have hlt := circularArcAngle_lt_pi_div_two
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hre : 0 < (circularArcContour θ).re := by rw [re_circularArcContour]; positivity
  rw [mem_reflectedSlitPlane_iff]
  rintro ⟨hle, him⟩
  have hcir := re_sq_add_im_sq_circularArcContour θ
  rw [him] at hcir; nlinarith

/-- Real-parameter derivative of `circularArcContour`. -/
theorem hasDerivAt_circularArcContour (θ : ℝ) :
    HasDerivAt circularArcContour (-Complex.I * circularArcContour θ) θ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I))
      (Complex.exp (-(θ : ℂ) * Complex.I) * (-1 * Complex.I)) θ :=
    (Complex.hasDerivAt_exp _).comp θ (((hasDerivAt_id θ).ofReal_comp.neg).mul_const Complex.I)
  refine (hexp.const_mul ((Real.sqrt 17 / 4 : ℝ) : ℂ)).congr_deriv ?_
  rw [circularArcContour_def]; ring

/-- Explicit derivative formula `deriv circularArcContour θ = -i * circularArcContour θ` for all
$\theta \in \mathbb{R}$. -/
theorem deriv_circularArcContour (θ : ℝ) :
    deriv circularArcContour θ = -Complex.I * circularArcContour θ :=
  (hasDerivAt_circularArcContour θ).deriv

@[simp] theorem norm_deriv_circularArcContour (θ : ℝ) :
    ‖deriv circularArcContour θ‖ = Real.sqrt 17 / 4 := by
  rw [deriv_circularArcContour, norm_mul, norm_neg, Complex.norm_I, one_mul,
    norm_circularArcContour]

/-- The contour integrand $g_p(w) = \frac{w^p}{-2\sqrt{1 - w}}$ appearing in the moment
representation $M_p = \int_{\mathcal{P}} \frac{w^p}{-2\sqrt{1 - w}} \, dw$. -/
@[expose] def momentContourIntegrand (p : ℕ) (w : ℂ) : ℂ := w ^ p / (-2 * reflectedSqrt w)
theorem momentContourIntegrand_def (p : ℕ) (w : ℂ) :
    momentContourIntegrand p w = w ^ p / (-2 * reflectedSqrt w) := rfl

/-- For every $p \in \mathbb{N}$, `momentContourIntegrand p` is holomorphic on
`reflectedSlitPlane`. -/
theorem differentiableOn_momentContourIntegrand (p : ℕ) :
    DifferentiableOn ℂ (momentContourIntegrand p) reflectedSlitPlane :=
  (differentiableOn_id.pow p).div
    (differentiableOn_const _ |>.mul differentiableOn_reflectedSqrt)
    fun _ hw ↦ mul_ne_zero (by norm_num) (reflectedSqrt_ne_zero hw)

/-- Change-of-variables representation of the $p$-th moment of $f$ on $[-1, 1]$ as the contour
integral of $\frac{w^p}{-2\sqrt{1 - w}}$ along the parabolic arc $\mathcal{P}$. -/
theorem intervalMoment_markowskyPhungComplexPoly_eq_parabolicContour (p : ℕ) :
    intervalMoment markowskyPhungComplexPoly (-1) 1 p =
      ∫ t in (-1 : ℝ)..1,
        deriv parabolicArcContour t * momentContourIntegrand p (parabolicArcContour t) := by
  rw [intervalMoment_eq_integral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [deriv_parabolicArcContour, momentContourIntegrand_def, parabolicArcContour_def,
    reflectedSqrt_eval_markowskyPhungComplexPoly_ofReal]
  have hne : -2 * ((t : ℂ) + Complex.I / 2) ≠ 0 := by
    refine mul_ne_zero (by norm_num) fun h0 ↦ ?_
    have him : ((t : ℂ) + Complex.I / 2).im = 1 / 2 := by simp
    rw [h0, zero_im] at him
    norm_num at him
  exact (mul_div_cancel₀ _ hne).symm

/-- Auxiliary odd polynomial $Q_p(Z) = \sum_{k=0}^p \frac{(-1)^k \binom{p}{k}}{2k + 1} Z^{2k + 1}$
satisfying $Q_p'(Z) = (1 - Z^2)^p$. -/
private def momentPrimitiveAuxPoly (p : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (p + 1),
    C ((-1 : ℂ) ^ k * (p.choose k : ℂ) / (2 * (k : ℂ) + 1)) * X ^ (2 * k + 1)

private lemma eval_derivative_momentPrimitiveAuxPoly (p : ℕ) (z : ℂ) :
    (momentPrimitiveAuxPoly p).derivative.eval z = (1 - z ^ 2) ^ p := by
  rw [momentPrimitiveAuxPoly, derivative_sum, ← coe_evalRingHom, map_sum]
  have hsum : ∑ k ∈ Finset.range (p + 1),
      evalRingHom z (C ((-1 : ℂ) ^ k * (p.choose k : ℂ) / (2 * (k : ℂ) + 1)) *
        X ^ (2 * k + 1)).derivative =
      ∑ k ∈ Finset.range (p + 1), (-z ^ 2) ^ k * (1 : ℂ) ^ (p - k) * (p.choose k : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_ne : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    rw [coe_evalRingHom]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, derivative_X,
      mul_one, Nat.add_sub_cancel, eval_mul, eval_C, eval_pow, eval_X,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [← mul_assoc, div_mul_cancel₀ _ hk_ne, one_pow, mul_one, pow_mul z 2 k,
      neg_pow (z ^ 2) k]
    ring
  rw [hsum, ← add_pow]; ring

/-- Explicit holomorphic primitive $G_p(w) = Q_p(\sqrt{1 - w})$ of `momentContourIntegrand p` on
`reflectedSlitPlane`. -/
private def momentContourPrimitive (p : ℕ) (w : ℂ) : ℂ :=
  (momentPrimitiveAuxPoly p).eval (reflectedSqrt w)

private lemma hasDerivAt_momentContourPrimitive {w : ℂ} (hw : w ∈ reflectedSlitPlane) (p : ℕ) :
    HasDerivAt (momentContourPrimitive p) (momentContourIntegrand p w) w := by
  have hcomp :=
    ((momentPrimitiveAuxPoly p).hasDerivAt (reflectedSqrt w)).comp w (hasDerivAt_reflectedSqrt hw)
  refine hcomp.congr_deriv ?_
  rw [eval_derivative_momentPrimitiveAuxPoly, sq_reflectedSqrt, momentContourIntegrand_def]
  have hne : reflectedSqrt w ≠ 0 := reflectedSqrt_ne_zero hw
  rw [show 1 - (1 - w) = w by ring]; field_simp [hne]

private lemma differentiableOn_momentContourPrimitive (p : ℕ) :
    DifferentiableOn ℂ (momentContourPrimitive p) reflectedSlitPlane :=
  fun _ hw ↦ (hasDerivAt_momentContourPrimitive hw p).differentiableAt.differentiableWithinAt

/-- **Cauchy contour deformation from $\mathcal{P}$ to $\mathcal{C}$**: the contour integral of
$\frac{w^p}{-2\sqrt{1 - w}}$ along the parabolic arc $\mathcal{P}$ equals its contour integral
along the circular arc $\mathcal{C}$ with the same endpoints $1/4 + i$ and $1/4 - i$. -/
theorem parabolicContour_integral_eq_circularContour_integral (p : ℕ) :
    (∫ t in (-1 : ℝ)..1,
        deriv parabolicArcContour t * momentContourIntegrand p (parabolicArcContour t)) =
      ∫ θ in (-circularArcAngle)..circularArcAngle,
        deriv circularArcContour θ * momentContourIntegrand p (circularArcContour θ) := by
  have hP_cont : Continuous parabolicArcContour :=
    markowskyPhungComplexPoly.continuous.comp Complex.continuous_ofReal
  have hP_mem : MapsTo parabolicArcContour (Set.uIcc (-1) 1) reflectedSlitPlane :=
    fun t _ ↦ parabolicArcContour_mem_reflectedSlitPlane t
  have hP_prim_cont : ContinuousOn (momentContourPrimitive p ∘ parabolicArcContour)
      (Set.uIcc (-1) 1) :=
    (differentiableOn_momentContourPrimitive p).continuousOn.comp hP_cont.continuousOn hP_mem
  have hP_int_cont : ContinuousOn
      (fun t : ℝ ↦ deriv parabolicArcContour t * momentContourIntegrand p (parabolicArcContour t))
      (Set.uIcc (-1) 1) := by
    refine ContinuousOn.mul ?_
      ((differentiableOn_momentContourIntegrand p).continuousOn.comp hP_cont.continuousOn hP_mem)
    have hderiv_eq : deriv parabolicArcContour = fun t : ℝ ↦ -2 * ((t : ℂ) + Complex.I / 2) := by
      ext t; exact deriv_parabolicArcContour t
    rw [hderiv_eq]
    exact (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).continuousOn
  have hP_ftc : (∫ t in (-1 : ℝ)..1,
      deriv parabolicArcContour t * momentContourIntegrand p (parabolicArcContour t)) =
      momentContourPrimitive p (parabolicArcContour 1) -
        momentContourPrimitive p (parabolicArcContour (-1)) :=
    TauCeti.Contour.integral_deriv_smul_comp_eq_sub_of_hasDerivAt hP_prim_cont
      (fun t _ ↦ (hasDerivAt_parabolicArcContour t).differentiableAt)
      (fun t _ ↦ hasDerivAt_momentContourPrimitive (parabolicArcContour_mem_reflectedSlitPlane t) p)
      hP_int_cont.intervalIntegrable
  have hθ_le : -circularArcAngle ≤ circularArcAngle := by linarith [circularArcAngle_pos]
  have hC_cont : Continuous circularArcContour :=
    continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const))
  have hC_mem : MapsTo circularArcContour
      (Set.uIcc (-circularArcAngle) circularArcAngle) reflectedSlitPlane := by
    rw [Set.uIcc_of_le hθ_le]; exact fun _ hθ ↦ circularArcContour_mem_reflectedSlitPlane hθ
  have hC_prim_cont : ContinuousOn (momentContourPrimitive p ∘ circularArcContour)
      (Set.uIcc (-circularArcAngle) circularArcAngle) :=
    (differentiableOn_momentContourPrimitive p).continuousOn.comp hC_cont.continuousOn hC_mem
  have hC_int_cont : ContinuousOn
      (fun θ : ℝ ↦ deriv circularArcContour θ * momentContourIntegrand p (circularArcContour θ))
      (Set.uIcc (-circularArcAngle) circularArcAngle) := by
    refine ContinuousOn.mul ?_
      ((differentiableOn_momentContourIntegrand p).continuousOn.comp hC_cont.continuousOn hC_mem)
    have hderiv_eq : deriv circularArcContour = fun θ : ℝ ↦ -Complex.I * circularArcContour θ := by
      ext θ; exact deriv_circularArcContour θ
    rw [hderiv_eq]
    exact (continuous_const.mul hC_cont).continuousOn
  have hC_ftc : (∫ θ in (-circularArcAngle)..circularArcAngle,
      deriv circularArcContour θ * momentContourIntegrand p (circularArcContour θ)) =
      momentContourPrimitive p (circularArcContour circularArcAngle) -
        momentContourPrimitive p (circularArcContour (-circularArcAngle)) :=
    TauCeti.Contour.integral_deriv_smul_comp_eq_sub_of_hasDerivAt hC_prim_cont
      (fun θ _ ↦ (hasDerivAt_circularArcContour θ).differentiableAt)
      (fun θ hθ ↦ hasDerivAt_momentContourPrimitive
        (circularArcContour_mem_reflectedSlitPlane
          (by rw [min_eq_left hθ_le, max_eq_right hθ_le] at hθ; exact Set.Ioo_subset_Icc_self hθ))
        p)
      hC_int_cont.intervalIntegrable
  rw [hP_ftc, hC_ftc, circularArcContour_angle_eq_parabolicArcContour,
    circularArcContour_neg_angle_eq_parabolicArcContour]

/-- Circular-contour representation of the $p$-th moment of $f$ on $[-1, 1]$. -/
theorem intervalMoment_markowskyPhungComplexPoly_eq_circularContour (p : ℕ) :
    intervalMoment markowskyPhungComplexPoly (-1) 1 p =
      ∫ θ in (-circularArcAngle)..circularArcAngle,
        deriv circularArcContour θ * momentContourIntegrand p (circularArcContour θ) := by
  rw [intervalMoment_markowskyPhungComplexPoly_eq_parabolicContour,
    parabolicContour_integral_eq_circularContour_integral]

/-- Arc length $\mathrm{length}(\mathcal{C}) = 2 \arctan(4) \cdot \frac{\sqrt{17}}{4}$ of the
circular contour $\mathcal{C}$. -/
@[expose] def circularArcLength : ℝ :=
  2 * circularArcAngle * (Real.sqrt 17 / 4)

theorem circularArcLength_def :
    circularArcLength = 2 * circularArcAngle * (Real.sqrt 17 / 4) := rfl

/-- The circular contour arc length `circularArcLength` is strictly positive. -/
theorem circularArcLength_pos : 0 < circularArcLength := by
  have h1 : 0 < circularArcAngle := circularArcAngle_pos
  have h2 : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  rw [circularArcLength_def]; positivity

/-- `circularArcLength` equals the arc-length integral
$\int_{-\arctan 4}^{\arctan 4} |\gamma'(\theta)| \, d\theta$. -/
theorem circularArcLength_eq_integral_norm_deriv :
    circularArcLength =
      ∫ θ in (-circularArcAngle)..circularArcAngle, ‖deriv circularArcContour θ‖ := by
  simp only [norm_deriv_circularArcContour, intervalIntegral.integral_const, smul_eq_mul,
    circularArcLength_def]
  ring

/-- **$ML$-inequality along the circular arc $\mathcal{C}$**:
$|M_p| \le \mathrm{length}(\mathcal{C}) \sup_{w \in \mathcal{C}}
  \left|\frac{w^p}{-2\sqrt{1 - w}}\right|$. -/
theorem norm_intervalMoment_markowskyPhungComplexPoly_le_ml (p : ℕ) :
    ‖(intervalMoment markowskyPhungComplexPoly) (-1) 1 p‖ ≤
      circularArcLength *
        sSup ((fun w : ℂ ↦ ‖momentContourIntegrand p w‖) ''
          (circularArcContour '' Set.Icc (-circularArcAngle) circularArcAngle)) := by
  let S : Set ℝ := (fun w : ℂ ↦ ‖momentContourIntegrand p w‖) ''
    (circularArcContour '' Set.Icc (-circularArcAngle) circularArcAngle)
  have hθ_le : -circularArcAngle ≤ circularArcAngle := by linarith [circularArcAngle_pos]
  have hC_cont : Continuous circularArcContour :=
    continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const))
  have hC_mem : MapsTo circularArcContour
      (Set.Icc (-circularArcAngle) circularArcAngle) reflectedSlitPlane :=
    fun _ hθ ↦ circularArcContour_mem_reflectedSlitPlane hθ
  have hS_comp : IsCompact S := by
    dsimp only [S]; rw [← Set.image_comp]
    exact isCompact_Icc.image_of_continuousOn
      (((differentiableOn_momentContourIntegrand p).continuousOn.comp
        hC_cont.continuousOn hC_mem).norm)
  rw [intervalMoment_markowskyPhungComplexPoly_eq_circularContour]
  calc ‖∫ θ in (-circularArcAngle)..circularArcAngle,
          deriv circularArcContour θ * momentContourIntegrand p (circularArcContour θ)‖
      ≤ (Real.sqrt 17 / 4 * sSup S) * |circularArcAngle - -circularArcAngle| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
        have hθ_icc : θ ∈ Set.Icc (-circularArcAngle) circularArcAngle := by
          rw [← Set.uIcc_of_le hθ_le]; exact Set.uIoc_subset_uIcc hθ
        rw [norm_mul, norm_deriv_circularArcContour]
        exact mul_le_mul_of_nonneg_left
          (le_csSup hS_comp.bddAbove (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hθ_icc)))
          (by positivity)
    _ = circularArcLength * sSup S := by
        rw [abs_of_pos (by linarith [circularArcAngle_pos]), circularArcLength_def]; ring

private lemma four_lt_sqrt_seventeen : (4 : ℝ) < Real.sqrt 17 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma pow_sqrt_seventeen_div_four (p : ℕ) :
    (Real.sqrt 17 / 4 : ℝ) ^ p = (17 : ℝ) ^ ((p : ℝ) / 2) / (4 : ℝ) ^ p := by
  rw [div_pow]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((17 : ℝ) ^ (1 / 2 : ℝ)) p,
    ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

/-- Uniform exponential moment bound $|M_p| \le K (\sqrt{17}/4)^p$ on $[-1, 1]$ for an explicit
constant $K > 0$ independent of $p$. -/
theorem exists_norm_intervalMoment_markowskyPhungComplexPoly_le_pow :
    ∃ K > 0, ∀ p : ℕ,
      ‖(intervalMoment markowskyPhungComplexPoly) (-1) 1 p‖ ≤ K * (Real.sqrt 17 / 4) ^ p := by
  have hgap : 0 < Real.sqrt 17 / 4 - 1 := by linarith [four_lt_sqrt_seventeen]
  let δ : ℝ := Real.sqrt (Real.sqrt 17 / 4 - 1)
  have hδ : 0 < δ := Real.sqrt_pos.mpr hgap
  refine ⟨circularArcLength / (2 * δ), div_pos circularArcLength_pos (by positivity), fun p ↦ ?_⟩
  have hpt : ∀ θ : ℝ, ‖momentContourIntegrand p (circularArcContour θ)‖ ≤
      (Real.sqrt 17 / 4) ^ p / (2 * δ) := by
    intro θ
    have href_sq : δ ^ 2 ≤ ‖reflectedSqrt (circularArcContour θ)‖ ^ 2 := by
      rw [Real.sq_sqrt hgap.le, ← norm_pow, sq_reflectedSqrt, norm_sub_rev]
      exact norm_circularArcContour_sub_one_ge θ
    have href_ge : δ ≤ ‖reflectedSqrt (circularArcContour θ)‖ := by
      nlinarith [norm_nonneg (reflectedSqrt (circularArcContour θ)), hδ]
    rw [momentContourIntegrand_def, norm_div, norm_pow, norm_circularArcContour, norm_mul,
      norm_neg, norm_ofNat]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  rw [intervalMoment_markowskyPhungComplexPoly_eq_circularContour]
  calc ‖∫ θ in (-circularArcAngle)..circularArcAngle,
          deriv circularArcContour θ * momentContourIntegrand p (circularArcContour θ)‖
      ≤ (Real.sqrt 17 / 4 * ((Real.sqrt 17 / 4) ^ p / (2 * δ))) *
          |circularArcAngle - -circularArcAngle| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
        rw [norm_mul, norm_deriv_circularArcContour]
        exact mul_le_mul_of_nonneg_left (hpt θ) (by positivity)
    _ = circularArcLength / (2 * δ) * (Real.sqrt 17 / 4) ^ p := by
        rw [abs_of_pos (by linarith [circularArcAngle_pos]), circularArcLength_def]; ring

/-- Uniform moment bound $|M_p| \le K \cdot \frac{17^{p/2}}{4^p}$ on $[-1, 1]$ for an explicit
constant $K > 0$ independent of $p$. -/
theorem exists_norm_intervalMoment_markowskyPhungComplexPoly_le :
    ∃ K > 0, ∀ p : ℕ,
      ‖(intervalMoment markowskyPhungComplexPoly) (-1) 1 p‖ ≤
        K * ((17 : ℝ) ^ ((p : ℝ) / 2) / (4 : ℝ) ^ p) := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_intervalMoment_markowskyPhungComplexPoly_le_pow
  exact ⟨K, hK, fun p ↦ by rw [← pow_sqrt_seventeen_div_four]; exact hbound p⟩

/-! ### 5. Asymptotic Moment Growth Bound and Refutation of Complex Sup-Norm Equality -/

/-- Asymptotic root-moment growth bound $L(f) \le \sqrt{17}/4$ for
$f(z) = 1 - (z + i/2)^2$ on $[-1, 1]$. -/
theorem asympMomentGrowth_markowskyPhungComplexPoly_le :
    asympMomentGrowth markowskyPhungComplexPoly (-1) 1 ≤ Real.sqrt 17 / 4 := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_intervalMoment_markowskyPhungComplexPoly_le_pow
  exact asympMomentGrowth_le_of_norm_intervalMoment_le (by positivity)
    ⟨K, hK, Filter.Eventually.of_forall hbound⟩

/-- Combined supremum and asymptotic root-moment growth theorem for
$f(z) = 1 - (z + i/2)^2$ on $[-1, 1]$:
$\sup_{x \in [-1, 1]} |f(x)| = |f(0)| = 5/4$, while $L(f) \le \sqrt{17}/4$. -/
theorem markowskyPhungComplexPoly_sup_and_asympMomentGrowth :
    intervalSupNorm markowskyPhungComplexPoly (-1) 1 = ‖markowskyPhungComplexPoly.eval 0‖ ∧
      ‖markowskyPhungComplexPoly.eval 0‖ = 5 / 4 ∧
      asympMomentGrowth markowskyPhungComplexPoly (-1) 1 ≤ Real.sqrt 17 / 4 :=
  ⟨intervalSupNorm_markowskyPhungComplexPoly_eq_norm_eval_zero,
    norm_eval_zero_markowskyPhungComplexPoly,
    asympMomentGrowth_markowskyPhungComplexPoly_le⟩

private lemma sqrt_seventeen_div_four_lt_five_div_four : Real.sqrt 17 / 4 < 5 / 4 := by
  have h5 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Strict gap $L(f) < \sup_{x \in [-1, 1]} |f(x)|$ on $[-1, 1]$ for
$f(z) = 1 - (z + i/2)^2$. -/
theorem asympMomentGrowth_lt_intervalSupNorm_markowskyPhungComplexPoly :
    asympMomentGrowth markowskyPhungComplexPoly (-1) 1 <
      intervalSupNorm markowskyPhungComplexPoly (-1) 1 := by
  rw [intervalSupNorm_markowskyPhungComplexPoly]
  exact asympMomentGrowth_markowskyPhungComplexPoly_le.trans_lt
    sqrt_seventeen_div_four_lt_five_div_four

/-- Normalized moment-to-supremum ratio bound
$\kappa(f) = \frac{L(f)}{\sup_{x \in [-1, 1]} |f(x)|} \le \frac{\sqrt{17}}{5}$ on $[-1, 1]$. -/
theorem asympMomentGrowth_div_intervalSupNorm_markowskyPhungComplexPoly_le :
    asympMomentGrowth markowskyPhungComplexPoly (-1) 1 /
      intervalSupNorm markowskyPhungComplexPoly (-1) 1 ≤ Real.sqrt 17 / 5 := by
  rw [intervalSupNorm_markowskyPhungComplexPoly]
  calc asympMomentGrowth markowskyPhungComplexPoly (-1) 1 / (5 / 4)
      ≤ (Real.sqrt 17 / 4) / (5 / 4) :=
        div_le_div_of_nonneg_right asympMomentGrowth_markowskyPhungComplexPoly_le (by norm_num)
    _ = Real.sqrt 17 / 5 := by ring

/-- The unit-interval pullback $f_0(X) = f(2X - 1) = 1 - (2X - 1 + i/2)^2 \in \mathbb{C}[X]$
transporting the counterexample from $[-1, 1]$ to $[0, 1]$. -/
@[expose] def markowskyPhungUnitPoly : ℂ[X] := markowskyPhungComplexPoly.comp (2 * X - 1)
theorem markowskyPhungUnitPoly_def :
    markowskyPhungUnitPoly = markowskyPhungComplexPoly.comp (2 * X - 1) := rfl
@[simp, grind =] theorem eval_markowskyPhungUnitPoly (z : ℂ) :
    markowskyPhungUnitPoly.eval z = 1 - (2 * z - 1 + Complex.I / 2) ^ 2 := by
  simp [markowskyPhungUnitPoly]

/-- `markowskyPhungUnitPoly` has degree $2$. -/
theorem natDegree_markowskyPhungUnitPoly : markowskyPhungUnitPoly.natDegree = 2 := by
  rw [markowskyPhungUnitPoly_def, ← affineIntervalPoly_neg_one_one_zero_one,
    natDegree_comp_affineIntervalPoly markowskyPhungComplexPoly (by norm_num) (by norm_num),
    natDegree_markowskyPhungComplexPoly]

/-- `markowskyPhungUnitPoly` is nonzero. -/
theorem markowskyPhungUnitPoly_ne_zero : markowskyPhungUnitPoly ≠ 0 := by
  rw [markowskyPhungUnitPoly_def, ← affineIntervalPoly_neg_one_one_zero_one,
    comp_affineIntervalPoly_ne_zero_iff markowskyPhungComplexPoly (by norm_num) (by norm_num)]
  exact markowskyPhungComplexPoly_ne_zero

/-- On $[0, 1]$, `markowskyPhungUnitPoly` has uniform supremum norm $5/4$. -/
theorem intervalSupNorm_markowskyPhungUnitPoly :
    intervalSupNorm markowskyPhungUnitPoly 0 1 = 5 / 4 := by
  rw [markowskyPhungUnitPoly_def, intervalSupNorm_comp_two_mul_X_sub_one,
    intervalSupNorm_markowskyPhungComplexPoly]

/-- On $[0, 1]$, `markowskyPhungUnitPoly` satisfies $L(f_0) \le \sqrt{17}/4$. -/
theorem asympMomentGrowth_markowskyPhungUnitPoly_le :
    asympMomentGrowth markowskyPhungUnitPoly 0 1 ≤ Real.sqrt 17 / 4 := by
  rw [markowskyPhungUnitPoly_def, asympMomentGrowth_comp_two_mul_X_sub_one]
  exact asympMomentGrowth_markowskyPhungComplexPoly_le

/-- Strict gap $L(f_0) < \sup_{x \in [0, 1]} |f_0(x)|$ on $[0, 1]$ for `markowskyPhungUnitPoly`. -/
theorem asympMomentGrowth_lt_intervalSupNorm_markowskyPhungUnitPoly :
    asympMomentGrowth markowskyPhungUnitPoly 0 1 <
      intervalSupNorm markowskyPhungUnitPoly 0 1 := by
  rw [intervalSupNorm_markowskyPhungUnitPoly]
  exact asympMomentGrowth_markowskyPhungUnitPoly_le.trans_lt
    sqrt_seventeen_div_four_lt_five_div_four

/-- Existence of a nonzero complex polynomial whose asymptotic root-moment growth on $[0, 1]$ is
strictly smaller than its uniform supremum norm on $[0, 1]$. -/
theorem exists_complex_poly_asympMomentGrowth_lt_intervalSupNorm :
    ∃ f : ℂ[X], f ≠ 0 ∧ asympMomentGrowth f 0 1 < intervalSupNorm f 0 1 :=
  ⟨markowskyPhungUnitPoly, markowskyPhungUnitPoly_ne_zero,
    asympMomentGrowth_lt_intervalSupNorm_markowskyPhungUnitPoly⟩

/-- Refutation of the complex-coefficient extension of the real supremum formula on $[0, 1]$:
it is false that every complex polynomial $f \in \mathbb{C}[X]$ satisfies
$L(f) = \sup_{x \in [0, 1]} |f(x)|$. -/
theorem not_forall_asympMomentGrowth_eq_intervalSupNorm :
    ¬ ∀ f : ℂ[X], asympMomentGrowth f 0 1 = intervalSupNorm f 0 1 :=
  fun h ↦ asympMomentGrowth_lt_intervalSupNorm_markowskyPhungUnitPoly.ne
    (h markowskyPhungUnitPoly)

/-- Nonzero-polynomial form of `not_forall_asympMomentGrowth_eq_intervalSupNorm`. -/
theorem not_forall_ne_zero_asympMomentGrowth_eq_intervalSupNorm :
    ¬ ∀ f : ℂ[X], f ≠ 0 → asympMomentGrowth f 0 1 = intervalSupNorm f 0 1 :=
  fun h ↦ asympMomentGrowth_lt_intervalSupNorm_markowskyPhungUnitPoly.ne
    (h markowskyPhungUnitPoly markowskyPhungUnitPoly_ne_zero)

end Papers.arxiv_2011_06344
