module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Jacobi Theta Foundations and Infinite Product Representations

This module formalizes the foundational theory of the four classical Jacobi theta functions
$\theta_1, \theta_2, \theta_3, \theta_4$, their convergence and analyticity properties, bridges to
`jacobiTheta₂` and `UpperHalfPlane.jacobiOddTheta`, and their infinite product and $q$-Pochhammer
factorizations in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2012_01670.qParam`, `Papers.arxiv_2012_01670.qPow`: the nome
  $q = \exp(2\pi i\tau)$ and fractional powers $q^\alpha = \exp(2\pi i\alpha\tau)$.
- `Papers.arxiv_2012_01670.theta1`, `Papers.arxiv_2012_01670.theta2`,
  `Papers.arxiv_2012_01670.theta3`, `Papers.arxiv_2012_01670.theta4`: the four Jacobi theta
  functions defined by their trigonometric $q$-series, together with absolute summability, uniform
  convergence on compact subsets of $\mathbb{C}$, entireness in $z$, and bridges to
  `jacobiTheta₂` and `UpperHalfPlane.jacobiOddTheta`.
- `Papers.arxiv_2012_01670.theta1_eq_tprod`, `Papers.arxiv_2012_01670.theta2_eq_tprod`,
  `Papers.arxiv_2012_01670.theta3_eq_tprod`, `Papers.arxiv_2012_01670.theta4_eq_tprod`,
  `Papers.arxiv_2012_01670.theta3_eq_tprod_sub_half`,
  `Papers.arxiv_2012_01670.theta4_eq_tprod_sub_half` (and `qPochhammerInf` factorizations):
  infinite product representations via the Jacobi triple product.

## Source correspondence

- `main.tex`, Section 1:
  - Nome convention (`q = \exp(2\pi i\tau)`, lines 84--85): `qParam`, `qPow` and algebraic/norm API.
  - Definition (, lines 86--98): `theta1`, `theta2`, `theta3`, `theta4`,
    `summable_norm_theta1_term`--`summable_norm_theta4_term`,
    `tendstoUniformlyOn_theta1_partialSum`--`tendstoUniformlyOn_theta4_partialSum`,
    `differentiable_theta1`--`differentiable_theta4`, bridges to `jacobiTheta₂` and
    `UpperHalfPlane.jacobiOddTheta`.
  - Proposition (, lines 101--109): `theta1_eq_tprod`, `theta2_eq_tprod`,
    `theta3_eq_tprod`, `theta4_eq_tprod`, `theta3_eq_tprod_sub_half`, `theta4_eq_tprod_sub_half`,
    `theta1_eq_qPochhammerInf`--`theta4_eq_qPochhammerInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01670

/-! ### 1. Nome and Fractional Powers -/

/-- The nome $q = \exp(2\pi i \tau)$ associated to $\tau \in \mathbb{C}$. -/
noncomputable def qParam (τ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * τ)

/-- Defining formula for `qParam`. -/
theorem qParam_def (τ : ℂ) : qParam τ = Complex.exp (2 * Real.pi * Complex.I * τ) := by
  rfl

/-- The fractional power $q^\alpha = \exp(2\pi i \alpha \tau)$ of the nome $q = \exp(2\pi i \tau)$.
-/
noncomputable def qPow (τ α : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * α * τ)

/-- Defining formula for `qPow`. -/
theorem qPow_def (τ α : ℂ) : qPow τ α = Complex.exp (2 * Real.pi * Complex.I * α * τ) := by
  rfl

/-- At exponent $\alpha = 0$, $q^0 = 1$. -/
@[simp, grind =]
theorem qPow_zero (τ : ℂ) : qPow τ 0 = 1 := by
  simp [qPow_def]

/-- At exponent $\alpha = 1$, $q^1 = q$. -/
@[simp, grind =]
theorem qPow_one (τ : ℂ) : qPow τ 1 = qParam τ := by
  simp [qPow_def, qParam_def]

/-- At natural-number exponents $n \in \mathbb{N}$, $q^n$ agrees with `(qParam τ) ^ n`. -/
@[simp, grind =]
theorem qPow_natCast (τ : ℂ) (n : ℕ) : qPow τ (n : ℂ) = qParam τ ^ n := by
  rw [qPow_def, qParam_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- At integer exponents $k \in \mathbb{Z}$, $q^k$ agrees with `(qParam τ) ^ k`. -/
@[simp, grind =]
theorem qPow_intCast (τ : ℂ) (k : ℤ) : qPow τ (k : ℂ) = qParam τ ^ k := by
  rw [qPow_def, qParam_def, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Addition of exponents for `qPow`: $q^{\alpha + \beta} = q^\alpha q^\beta$. -/
theorem qPow_add (τ α β : ℂ) : qPow τ (α + β) = qPow τ α * qPow τ β := by
  rw [qPow_def, qPow_def, qPow_def, ← Complex.exp_add]
  congr 1
  ring

/-- Negation of exponents for `qPow`: $q^{-\alpha} = (q^\alpha)^{-1}$. -/
theorem qPow_neg (τ α : ℂ) : qPow τ (-α) = (qPow τ α)⁻¹ := by
  rw [qPow_def, qPow_def, ← Complex.exp_neg]
  congr 1
  ring

/-- Scaling the modular parameter in `qPow`: $\exp(2\pi i \alpha (c \tau)) = q^{c \alpha}$. -/
theorem qPow_mul_tau (c τ α : ℂ) : qPow (c * τ) α = qPow τ (c * α) := by
  rw [qPow_def, qPow_def]
  congr 1
  ring

/-- Natural-number power of `qPow`: $(q^\alpha)^n = q^{n \alpha}$. -/
theorem qPow_pow (τ α : ℂ) (n : ℕ) : qPow τ α ^ n = qPow τ ((n : ℂ) * α) := by
  rw [qPow_def, qPow_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Integer power of `qPow`: $(q^\alpha)^k = q^{k \alpha}$. -/
theorem qPow_zpow (τ α : ℂ) (k : ℤ) : qPow τ α ^ k = qPow τ ((k : ℂ) * α) := by
  rw [qPow_def, qPow_def, ← Complex.exp_int_mul]
  congr 1
  ring

/-- The nome $q = \exp(2\pi i \tau)$ is never zero. -/
theorem qParam_ne_zero (τ : ℂ) : qParam τ ≠ 0 :=
  Complex.exp_ne_zero _

/-- Fractional powers $q^\alpha = \exp(2\pi i \alpha \tau)$ are never zero. -/
theorem qPow_ne_zero (τ α : ℂ) : qPow τ α ≠ 0 :=
  Complex.exp_ne_zero _

/-- Exact norm of the nome: $\lVert q \rVert = \exp(-2\pi\,\mathrm{Im}\,\tau)$. -/
theorem norm_qParam (τ : ℂ) : ‖qParam τ‖ = Real.exp (-2 * Real.pi * τ.im) := by
  rw [qParam_def, Complex.norm_exp]
  congr 1
  have h : 2 * (Real.pi : ℂ) * Complex.I * τ = ((2 * Real.pi : ℝ) : ℂ) * τ * Complex.I := by
    push_cast
    ring
  rw [h, Complex.mul_I_re, Complex.im_ofReal_mul]
  ring

/-- Exact norm of `qPow` at real exponents $r \in \mathbb{R}$:
$\lVert q^r \rVert = \exp(-2\pi r\,\mathrm{Im}\,\tau)$. -/
theorem norm_qPow_ofReal (τ : ℂ) (r : ℝ) :
    ‖qPow τ (r : ℂ)‖ = Real.exp (-2 * Real.pi * r * τ.im) := by
  rw [qPow_def, Complex.norm_exp]
  congr 1
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * τ =
      ((2 * Real.pi * r : ℝ) : ℂ) * τ * Complex.I := by
    push_cast
    ring
  rw [h, Complex.mul_I_re, Complex.im_ofReal_mul]
  ring

/-- For $\mathrm{Im}\,\tau > 0$, the nome satisfies $\lVert q \rVert < 1$. -/
theorem norm_qParam_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖qParam τ‖ < 1 := by
  rw [norm_qParam, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- For $\mathrm{Im}\,\tau > 0$ and real $r > 0$, $\lVert q^r \rVert < 1$. -/
theorem norm_qPow_ofReal_lt_one {τ : ℂ} (hτ : 0 < τ.im) {r : ℝ} (hr : 0 < r) :
    ‖qPow τ (r : ℂ)‖ < 1 := by
  rw [norm_qPow_ofReal, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, mul_pos hr hτ]

/-! ### 2. Trigonometric Series Definitions, Convergence, Entireness, and Bridges -/

/-- The first Jacobi theta function
$\theta_1(z \mid \tau) = 2 \sum_{n=0}^\infty (-1)^n q^{(2n+1)^2/8} \sin((2n+1)z)$. -/
noncomputable def theta1 (z τ : ℂ) : ℂ :=
  2 * ∑' n : ℕ, (-1 : ℂ) ^ n * qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
    Complex.sin ((2 * (n : ℂ) + 1) * z)

/-- The second Jacobi theta function
$\theta_2(z \mid \tau) = 2 \sum_{n=0}^\infty q^{(2n+1)^2/8} \cos((2n+1)z)$. -/
noncomputable def theta2 (z τ : ℂ) : ℂ :=
  2 * ∑' n : ℕ, qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) * Complex.cos ((2 * (n : ℂ) + 1) * z)

/-- The third Jacobi theta function
$\theta_3(z \mid \tau) = 1 + 2 \sum_{n=0}^\infty q^{(n+1)^2/2} \cos(2(n+1)z)$. -/
noncomputable def theta3 (z τ : ℂ) : ℂ :=
  1 + 2 * ∑' n : ℕ, qPow τ (((n + 1 : ℂ) ^ 2) / 2) * Complex.cos (2 * (n + 1 : ℂ) * z)

/-- The fourth Jacobi theta function
$\theta_4(z \mid \tau) = 1 + 2 \sum_{n=0}^\infty (-1)^{n+1} q^{(n+1)^2/2} \cos(2(n+1)z)$. -/
noncomputable def theta4 (z τ : ℂ) : ℂ :=
  1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * qPow τ (((n + 1 : ℂ) ^ 2) / 2) *
    Complex.cos (2 * (n + 1 : ℂ) * z)

/-- Defining trigonometric $q$-series for `theta1`. -/
theorem theta1_def (z τ : ℂ) :
    theta1 z τ = 2 * ∑' n : ℕ, (-1 : ℂ) ^ n * qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
      Complex.sin ((2 * (n : ℂ) + 1) * z) := by
  rfl

/-- Defining trigonometric $q$-series for `theta2`. -/
theorem theta2_def (z τ : ℂ) :
    theta2 z τ = 2 * ∑' n : ℕ, qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
      Complex.cos ((2 * (n : ℂ) + 1) * z) := by
  rfl

/-- Defining trigonometric $q$-series for `theta3`. -/
theorem theta3_def (z τ : ℂ) :
    theta3 z τ = 1 + 2 * ∑' n : ℕ, qPow τ (((n + 1 : ℂ) ^ 2) / 2) *
      Complex.cos (2 * (n + 1 : ℂ) * z) := by
  rfl

/-- Defining trigonometric $q$-series for `theta4`. -/
theorem theta4_def (z τ : ℂ) :
    theta4 z τ = 1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * qPow τ (((n + 1 : ℂ) ^ 2) / 2) *
      Complex.cos (2 * (n + 1 : ℂ) * z) := by
  rfl

/-- At $z = 0$, $\theta_1(0 \mid \tau) = 0$. -/
@[simp, grind =]
theorem theta1_zero (τ : ℂ) : theta1 0 τ = 0 := by
  simp [theta1_def]

/-- Odd parity of $\theta_1$: $\theta_1(-z \mid \tau) = -\theta_1(z \mid \tau)$. -/
@[simp, grind =]
theorem theta1_neg (z τ : ℂ) : theta1 (-z) τ = -theta1 z τ := by
  simp only [theta1_def, mul_neg, Complex.sin_neg, tsum_neg]

/-- Even parity of $\theta_2$: $\theta_2(-z \mid \tau) = \theta_2(z \mid \tau)$. -/
@[simp, grind =]
theorem theta2_neg (z τ : ℂ) : theta2 (-z) τ = theta2 z τ := by
  simp only [theta2_def, mul_neg, Complex.cos_neg]

/-- Even parity of $\theta_3$: $\theta_3(-z \mid \tau) = \theta_3(z \mid \tau)$. -/
@[simp, grind =]
theorem theta3_neg (z τ : ℂ) : theta3 (-z) τ = theta3 z τ := by
  simp only [theta3_def, mul_neg, Complex.cos_neg]

/-- Even parity of $\theta_4$: $\theta_4(-z \mid \tau) = \theta_4(z \mid \tau)$. -/
@[simp, grind =]
theorem theta4_neg (z τ : ℂ) : theta4 (-z) τ = theta4 z τ := by
  simp only [theta4_def, mul_neg, Complex.cos_neg]

private lemma norm_exp_I_mul_le (w : ℂ) : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp, Complex.mul_I_re]
  exact Real.exp_le_exp.mpr ((neg_le_abs w.im).trans (Complex.abs_im_le_norm w))

private lemma norm_sin_le_exp_norm (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h1 : ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ ≤
      ‖Complex.exp (-w * Complex.I)‖ + ‖Complex.exp (w * Complex.I)‖ := norm_sub_le _ _
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    simpa only [norm_neg] using norm_exp_I_mul_le (-w)
  have h3 := norm_exp_I_mul_le w
  linarith

private lemma norm_cos_le_exp_norm (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cos, norm_div, Complex.norm_two]
  have h1 : ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ ≤
      ‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖ := norm_add_le _ _
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    simpa only [norm_neg] using norm_exp_I_mul_le (-w)
  have h3 := norm_exp_I_mul_le w
  linarith

private lemma summable_exp_neg_quadratic_bound {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Summable fun n : ℕ ↦ Real.exp (-a * (n : ℝ) ^ 2 + b * (n : ℝ) + c) := by
  have hlin : Summable fun n : ℕ ↦ Real.exp (-(1 : ℝ) * (n : ℝ)) := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))
    refine h.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) ?_
    (hlin.mul_left (Real.exp ((|b| + 1) ^ 2 / a + |c|)))
  intro n
  rw [← Real.exp_add, Real.exp_le_exp]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb : b * (n : ℝ) ≤ |b| * (n : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self b) hn
  have hc : c ≤ |c| := le_abs_self c
  have hsq : 0 ≤ (a * (n : ℝ) - (|b| + 1)) ^ 2 := sq_nonneg _
  have hdiv : (|b| + 1) * (n : ℝ) ≤ a * (n : ℝ) ^ 2 + (|b| + 1) ^ 2 / a := by
    have hmul : 2 * a * (|b| + 1) * (n : ℝ) ≤ a ^ 2 * (n : ℝ) ^ 2 + (|b| + 1) ^ 2 := by
      nlinarith
    have hdiv' : a * ((|b| + 1) * (n : ℝ)) ≤ a * (a * (n : ℝ) ^ 2 + (|b| + 1) ^ 2 / a) := by
      have ha' : a ≠ 0 := ha.ne'
      have h1 : a * (a * (n : ℝ) ^ 2 + (|b| + 1) ^ 2 / a) =
          a ^ 2 * (n : ℝ) ^ 2 + (|b| + 1) ^ 2 := by
        field_simp [ha']
      nlinarith [Real.pi_pos]
    exact le_of_mul_le_mul_left hdiv' ha
  linarith

private lemma odd_theta_term_bound {τ z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8)‖ * Real.exp (‖(2 * (n : ℂ) + 1) * z‖) ≤
      Real.exp (-(Real.pi * τ.im) * (n : ℝ) ^ 2 +
        (2 * R - Real.pi * τ.im) * (n : ℝ) + (R - Real.pi * τ.im / 4)) := by
  have hcast : (((2 * (n : ℂ) + 1) ^ 2) / 8 : ℂ) = ((((2 * (n : ℝ) + 1) ^ 2) / 8 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, norm_qPow_ofReal, ← Real.exp_add, Real.exp_le_exp]
  have hn : ‖(2 * (n : ℂ) + 1) * z‖ ≤ (2 * (n : ℝ) + 1) * R := by
    rw [norm_mul]
    have h2n1 : ‖(2 * (n : ℂ) + 1 : ℂ)‖ = 2 * (n : ℝ) + 1 := by
      have h' : (2 * (n : ℂ) + 1 : ℂ) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [h', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2n1]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private lemma even_theta_term_bound {τ z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖qPow τ (((n + 1 : ℂ) ^ 2) / 2)‖ * Real.exp (‖2 * (n + 1 : ℂ) * z‖) ≤
      Real.exp (-(Real.pi * τ.im) * (n : ℝ) ^ 2 +
        (2 * R - 2 * Real.pi * τ.im) * (n : ℝ) + (2 * R - Real.pi * τ.im)) := by
  have hcast : (((n + 1 : ℂ) ^ 2) / 2 : ℂ) = ((((n + 1 : ℝ) ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, norm_qPow_ofReal, ← Real.exp_add, Real.exp_le_exp]
  have hn : ‖2 * (n + 1 : ℂ) * z‖ ≤ 2 * ((n : ℝ) + 1) * R := by
    rw [norm_mul]
    have h2n1 : ‖(2 * (n + 1 : ℂ) : ℂ)‖ = 2 * ((n : ℝ) + 1) := by
      have h' : (2 * (n + 1 : ℂ) : ℂ) = ((2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [h', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2n1]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

/-- Absolute summability of the trigonometric $q$-series of $\theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_theta1_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
        Complex.sin ((2 * (n : ℂ) + 1) * z)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_exp_neg_quadratic_bound (mul_pos Real.pi_pos hτ)
      (2 * ‖z‖ - Real.pi * τ.im) (‖z‖ - Real.pi * τ.im / 4))
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (mul_le_mul_of_nonneg_left (norm_sin_le_exp_norm _) (norm_nonneg _)).trans
    (odd_theta_term_bound le_rfl n)

/-- Absolute summability of the trigonometric $q$-series of $\theta_2(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_theta2_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ ↦
      ‖qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) * Complex.cos ((2 * (n : ℂ) + 1) * z)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_exp_neg_quadratic_bound (mul_pos Real.pi_pos hτ)
      (2 * ‖z‖ - Real.pi * τ.im) (‖z‖ - Real.pi * τ.im / 4))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_cos_le_exp_norm _) (norm_nonneg _)).trans
    (odd_theta_term_bound le_rfl n)

/-- Absolute summability of the trigonometric $q$-series of $\theta_3(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_theta3_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ ↦
      ‖qPow τ (((n + 1 : ℂ) ^ 2) / 2) * Complex.cos (2 * (n + 1 : ℂ) * z)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_exp_neg_quadratic_bound (mul_pos Real.pi_pos hτ)
      (2 * ‖z‖ - 2 * Real.pi * τ.im) (2 * ‖z‖ - Real.pi * τ.im))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_cos_le_exp_norm _) (norm_nonneg _)).trans
    (even_theta_term_bound le_rfl n)

/-- Absolute summability of the trigonometric $q$-series of $\theta_4(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_theta4_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ (n + 1) * qPow τ (((n + 1 : ℂ) ^ 2) / 2) *
        Complex.cos (2 * (n + 1 : ℂ) * z)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_exp_neg_quadratic_bound (mul_pos Real.pi_pos hτ)
      (2 * ‖z‖ - 2 * Real.pi * τ.im) (2 * ‖z‖ - Real.pi * τ.im))
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (mul_le_mul_of_nonneg_left (norm_cos_le_exp_norm _) (norm_nonneg _)).trans
    (even_theta_term_bound le_rfl n)

/-- Uniform convergence on compact subsets of $\mathbb{C}$ for the partial sums of
$\theta_1(z \mid \tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem tendstoUniformlyOn_theta1_partialSum {τ : ℂ} (hτ : 0 < τ.im) {K : Set ℂ}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N z ↦ 2 * ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
        Complex.sin ((2 * (n : ℂ) + 1) * z))
      (fun z ↦ theta1 z τ) Filter.atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hu := (summable_exp_neg_quadratic_bound (mul_pos Real.pi_pos hτ)
    (2 * R - Real.pi * τ.im) (R - Real.pi * τ.im / 4)).mul_left 2
  have hfu : ∀ (n : ℕ) (z : ℂ), z ∈ K →
      ‖2 * ((-1 : ℂ) ^ n * qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
        Complex.sin ((2 * (n : ℂ) + 1) * z))‖ ≤
      2 * Real.exp (-(Real.pi * τ.im) * (n : ℝ) ^ 2 +
        (2 * R - Real.pi * τ.im) * (n : ℝ) + (R - Real.pi * τ.im / 4)) := by
    intro n z hz
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    rw [norm_mul, Complex.norm_two, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (norm_sin_le_exp_norm _) (norm_nonneg _)).trans
        (odd_theta_term_bound hzR n)) zero_le_two
  have ht := tendstoUniformlyOn_tsum_nat hu hfu
  simpa only [Finset.mul_sum, tsum_mul_left, theta1_def] using ht

/-- Uniform convergence on compact subsets of $\mathbb{C}$ for the partial sums of
$\theta_2(z \mid \tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem tendstoUniformlyOn_theta2_partialSum {τ : ℂ} (hτ : 0 < τ.im) {K : Set ℂ}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N z ↦ 2 * ∑ n ∈ Finset.range N, qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
        Complex.cos ((2 * (n : ℂ) + 1) * z))
      (fun z ↦ theta2 z τ) Filter.atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hu := (summable_exp_neg_quadratic_bound (mul_pos Real.pi_pos hτ)
    (2 * R - Real.pi * τ.im) (R - Real.pi * τ.im / 4)).mul_left 2
  have hfu : ∀ (n : ℕ) (z : ℂ), z ∈ K →
      ‖2 * (qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) * Complex.cos ((2 * (n : ℂ) + 1) * z))‖ ≤
      2 * Real.exp (-(Real.pi * τ.im) * (n : ℝ) ^ 2 +
        (2 * R - Real.pi * τ.im) * (n : ℝ) + (R - Real.pi * τ.im / 4)) := by
    intro n z hz
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    rw [norm_mul, Complex.norm_two, norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (norm_cos_le_exp_norm _) (norm_nonneg _)).trans
        (odd_theta_term_bound hzR n)) zero_le_two
  have ht := tendstoUniformlyOn_tsum_nat hu hfu
  simpa only [Finset.mul_sum, tsum_mul_left, theta2_def] using ht

/-- Uniform convergence on compact subsets of $\mathbb{C}$ for the partial sums of
$\theta_3(z \mid \tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem tendstoUniformlyOn_theta3_partialSum {τ : ℂ} (hτ : 0 < τ.im) {K : Set ℂ}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N z ↦ 1 + 2 * ∑ n ∈ Finset.range N, qPow τ (((n + 1 : ℂ) ^ 2) / 2) *
        Complex.cos (2 * (n + 1 : ℂ) * z))
      (fun z ↦ theta3 z τ) Filter.atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hu := (summable_exp_neg_quadratic_bound (mul_pos Real.pi_pos hτ)
    (2 * R - 2 * Real.pi * τ.im) (2 * R - Real.pi * τ.im)).mul_left 2
  have hfu : ∀ (n : ℕ) (z : ℂ), z ∈ K →
      ‖2 * (qPow τ (((n + 1 : ℂ) ^ 2) / 2) * Complex.cos (2 * (n + 1 : ℂ) * z))‖ ≤
      2 * Real.exp (-(Real.pi * τ.im) * (n : ℝ) ^ 2 +
        (2 * R - 2 * Real.pi * τ.im) * (n : ℝ) + (2 * R - Real.pi * τ.im)) := by
    intro n z hz
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    rw [norm_mul, Complex.norm_two, norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (norm_cos_le_exp_norm _) (norm_nonneg _)).trans
        (even_theta_term_bound hzR n)) zero_le_two
  have ht := tendstoUniformlyOn_tsum_nat hu hfu
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with N hN z hz
  simpa only [Finset.mul_sum, tsum_mul_left, theta3_def, dist_add_left] using hN z hz

/-- Uniform convergence on compact subsets of $\mathbb{C}$ for the partial sums of
$\theta_4(z \mid \tau)$ when $\mathrm{Im}\,\tau > 0$. -/
theorem tendstoUniformlyOn_theta4_partialSum {τ : ℂ} (hτ : 0 < τ.im) {K : Set ℂ}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N z ↦ 1 + 2 * ∑ n ∈ Finset.range N, (-1 : ℂ) ^ (n + 1) *
        qPow τ (((n + 1 : ℂ) ^ 2) / 2) * Complex.cos (2 * (n + 1 : ℂ) * z))
      (fun z ↦ theta4 z τ) Filter.atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hu := (summable_exp_neg_quadratic_bound (mul_pos Real.pi_pos hτ)
    (2 * R - 2 * Real.pi * τ.im) (2 * R - Real.pi * τ.im)).mul_left 2
  have hfu : ∀ (n : ℕ) (z : ℂ), z ∈ K →
      ‖2 * ((-1 : ℂ) ^ (n + 1) * qPow τ (((n + 1 : ℂ) ^ 2) / 2) *
        Complex.cos (2 * (n + 1 : ℂ) * z))‖ ≤
      2 * Real.exp (-(Real.pi * τ.im) * (n : ℝ) ^ 2 +
        (2 * R - 2 * Real.pi * τ.im) * (n : ℝ) + (2 * R - Real.pi * τ.im)) := by
    intro n z hz
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    rw [norm_mul, Complex.norm_two, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (norm_cos_le_exp_norm _) (norm_nonneg _)).trans
        (even_theta_term_bound hzR n)) zero_le_two
  have ht := tendstoUniformlyOn_tsum_nat hu hfu
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with N hN z hz
  simpa only [Finset.mul_sum, tsum_mul_left, theta4_def, dist_add_left] using hN z hz

private lemma complex_sin_add_nat_mul_pi (w : ℂ) (n : ℕ) :
    Complex.sin (w + (n : ℂ) * Real.pi) = (-1 : ℂ) ^ n * Complex.sin w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.sin_add_pi, ih,
      pow_succ]
    ring

private lemma complex_cos_add_nat_mul_pi (w : ℂ) (n : ℕ) :
    Complex.cos (w + (n : ℂ) * Real.pi) = (-1 : ℂ) ^ n * Complex.cos w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.cos_add_pi, ih,
      pow_succ]
    ring

/-- Bridge between $\theta_3(z \mid \tau)$ and Mathlib's `jacobiTheta₂`:
for $\mathrm{Im}\,\tau > 0$, $\theta_3(z \mid \tau) = \theta(z / \pi, \tau)$. -/
theorem theta3_eq_jacobiTheta₂ (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 z τ = jacobiTheta₂ (z / Real.pi) τ := by
  let f : ℤ → ℂ := fun k ↦ jacobiTheta₂_term k (z / Real.pi) τ
  have hf : Summable f := (summable_jacobiTheta₂_term_iff (z / Real.pi) τ).mpr hτ
  have hpair : (∑' n : ℕ, (f n + f (-n))) = (∑' k : ℤ, f k) + f 0 := tsum_nat_add_neg hf
  have hsplit : (∑' n : ℕ, (f n + f (-n))) =
      (f 0 + f (-0)) + ∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) :=
    hf.nat_add_neg.tsum_eq_zero_add
  have hf0 : f 0 = 1 := by simp [f, jacobiTheta₂_term]
  have heven : ∀ n : ℕ,
      f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ)) =
        2 * (qPow τ (((n + 1 : ℂ) ^ 2) / 2) * Complex.cos (2 * (n + 1 : ℂ) * z)) := by
    intro n
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcancel : (Real.pi : ℂ) * (z / Real.pi) = z := mul_div_cancel₀ z hpi
    dsimp only [f]
    rw [jacobiTheta₂_term, jacobiTheta₂_term, qPow_def, Complex.cos]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) * (z / Real.pi) +
        Real.pi * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) ^ 2 * τ =
        (2 * Real.pi * Complex.I * (((n + 1 : ℂ) ^ 2) / 2) * τ) +
          ((2 * (n + 1 : ℂ) * z) * Complex.I) := by
      push_cast
      linear_combination (2 * Complex.I * ((n : ℂ) + 1)) * hcancel
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (z / Real.pi) +
        Real.pi * Complex.I * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) ^ 2 * τ =
        (2 * Real.pi * Complex.I * (((n + 1 : ℂ) ^ 2) / 2) * τ) +
          (-(2 * (n + 1 : ℂ) * z) * Complex.I) := by
      push_cast
      linear_combination (-2 * Complex.I * ((n : ℂ) + 1)) * hcancel
    rw [h1, h2, Complex.exp_add, Complex.exp_add]
    ring
  have hsum_eq : (∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ)))) =
      2 * ∑' n : ℕ, qPow τ (((n + 1 : ℂ) ^ 2) / 2) * Complex.cos (2 * (n + 1 : ℂ) * z) := by
    rw [tsum_congr heven, tsum_mul_left]
  rw [neg_zero] at hsplit
  rw [hf0] at hpair hsplit
  rw [theta3_def, jacobiTheta₂]
  change 1 + 2 * ∑' n : ℕ, qPow τ (((n + 1 : ℂ) ^ 2) / 2) * Complex.cos (2 * (n + 1 : ℂ) * z) =
    ∑' k : ℤ, f k
  linear_combination hpair - hsplit - hsum_eq

/-- Bridge between $\theta_4(z \mid \tau)$ and Mathlib's `jacobiTheta₂`:
for $\mathrm{Im}\,\tau > 0$, $\theta_4(z \mid \tau) = \theta(z / \pi + 1 / 2, \tau)$. -/
theorem theta4_eq_jacobiTheta₂ (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 z τ = jacobiTheta₂ (z / Real.pi + 1 / 2) τ := by
  have hshift : theta3 (z + Real.pi / 2) τ = theta4 z τ := by
    rw [theta3_def, theta4_def]
    congr 2
    refine tsum_congr fun n ↦ ?_
    have harg : 2 * (n + 1 : ℂ) * (z + Real.pi / 2) =
        2 * (n + 1 : ℂ) * z + ((n + 1 : ℕ) : ℂ) * Real.pi := by
      push_cast
      ring
    rw [harg, complex_cos_add_nat_mul_pi]
    ring
  rw [← hshift, theta3_eq_jacobiTheta₂ _ hτ]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private lemma odd_series_pair (z τ : ℂ) (n : ℕ) :
    Complex.exp (Real.pi * Complex.I * (((n : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
        2 * Real.pi * Complex.I * (((n : ℤ) : ℂ) + 1 / 2) * (z / Real.pi + 1 / 2)) +
      Complex.exp (Real.pi * Complex.I * (((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
        2 * Real.pi * Complex.I * (((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 / 2) * (z / Real.pi + 1 / 2)) =
      -(2 * ((-1 : ℂ) ^ n * qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
        Complex.sin ((2 * (n : ℂ) + 1) * z))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcancel : (Real.pi : ℂ) * (z / Real.pi) = z := mul_div_cancel₀ z hpi
  have h1 : Real.pi * Complex.I * (((n : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
      2 * Real.pi * Complex.I * (((n : ℤ) : ℂ) + 1 / 2) * (z / Real.pi + 1 / 2) =
      (2 * Real.pi * Complex.I * (((2 * (n : ℂ) + 1) ^ 2) / 8) * τ) +
        ((2 * (n : ℂ) + 1) * z * Complex.I) + ((n : ℂ) * (Real.pi * Complex.I)) +
        Real.pi * Complex.I / 2 := by
    push_cast
    linear_combination (Complex.I * (2 * (n : ℂ) + 1)) * hcancel
  have h2 : Real.pi * Complex.I * (((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
      2 * Real.pi * Complex.I * (((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 / 2) * (z / Real.pi + 1 / 2) =
      (2 * Real.pi * Complex.I * (((2 * (n : ℂ) + 1) ^ 2) / 8) * τ) +
        (-(2 * (n : ℂ) + 1) * z * Complex.I) - ((n : ℂ) * (Real.pi * Complex.I)) -
        Real.pi * Complex.I / 2 := by
    push_cast
    linear_combination (-Complex.I * (2 * (n : ℂ) + 1)) * hcancel
  have hexpI : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
    rw [mul_div_right_comm, Complex.exp_pi_div_two_mul_I]
  have hexpI' : Complex.exp (-(Real.pi * Complex.I / 2)) = -Complex.I := by
    rw [Complex.exp_neg, hexpI, Complex.inv_I]
  have hn1 : Complex.exp ((n : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ n := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hn2 : Complex.exp (-((n : ℂ) * (Real.pi * Complex.I))) = (-1 : ℂ) ^ n := by
    rw [Complex.exp_neg, hn1, ← inv_pow, inv_neg, inv_one]
  rw [h1, h2, sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, hexpI, hexpI', hn1, hn2, qPow_def,
    Complex.sin]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring_nf

/-- Bridge between $\theta_1(z \mid \tau)$ and `UpperHalfPlane.jacobiOddTheta`:
for $\mathrm{Im}\,\tau > 0$, $\theta_1(z \mid \tau) = -\vartheta(\tau, z / \pi)$. -/
theorem theta1_eq_neg_jacobiOddTheta (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 z τ = -(⟨τ, hτ⟩ : UpperHalfPlane).jacobiOddTheta (z / Real.pi) := by
  set τH : UpperHalfPlane := ⟨τ, hτ⟩
  have hsum := UpperHalfPlane.hasSum_jacobiOddTheta τH (z / Real.pi)
  have hs := hsum.summable
  have hs1 : Summable fun n : ℕ ↦
      Complex.exp (Real.pi * Complex.I * (((n : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
        2 * Real.pi * Complex.I * (((n : ℤ) : ℂ) + 1 / 2) * (z / Real.pi + 1 / 2)) :=
    hs.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ ↦
      Complex.exp (Real.pi * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
        2 * Real.pi * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) * (z / Real.pi + 1 / 2)) :=
    hs.comp_injective fun _ _ h ↦ by omega
  rw [← hsum.tsum_eq]
  change theta1 z τ = -(∑' k : ℤ,
    Complex.exp (Real.pi * Complex.I * ((k : ℂ) + 1 / 2) ^ 2 * τ +
      2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (z / Real.pi + 1 / 2)))
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, ← hs1.tsum_add hs2]
  have hcongr : (∑' n : ℕ,
      (Complex.exp (Real.pi * Complex.I * (((n : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
          2 * Real.pi * Complex.I * (((n : ℤ) : ℂ) + 1 / 2) * (z / Real.pi + 1 / 2)) +
        Complex.exp (Real.pi * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
          2 * Real.pi * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) *
            (z / Real.pi + 1 / 2)))) =
      -(theta1 z τ) := by
    rw [theta1_def, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [show (-((n : ℤ) + 1) : ℤ) = -(n : ℤ) - 1 by ring]
    exact odd_series_pair z τ n
  rw [hcongr, neg_neg]

/-- Shift relation $\theta_1(z + \pi / 2 \mid \tau) = \theta_2(z \mid \tau)$ directly from the
defining trigonometric $q$-series (valid for all $\tau \in \mathbb{C}$). -/
theorem theta1_add_pi_div_two_all (z τ : ℂ) :
    theta1 (z + Real.pi / 2) τ = theta2 z τ := by
  rw [theta1_def, theta2_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have harg : (2 * (n : ℂ) + 1) * (z + Real.pi / 2) =
      ((2 * (n : ℂ) + 1) * z + Real.pi / 2) + (n : ℂ) * Real.pi := by
    ring
  rw [harg, complex_sin_add_nat_mul_pi, Complex.sin_add_pi_div_two]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ n * qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
        ((-1 : ℂ) ^ n * Complex.cos ((2 * (n : ℂ) + 1) * z))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) *
          Complex.cos ((2 * (n : ℂ) + 1) * z) := by ring
    _ = qPow τ (((2 * (n : ℂ) + 1) ^ 2) / 8) * Complex.cos ((2 * (n : ℂ) + 1) * z) := by
        rw [hsign, one_mul]

/-- Bridge between $\theta_2(z \mid \tau)$ and `UpperHalfPlane.jacobiOddTheta`:
for $\mathrm{Im}\,\tau > 0$, $\theta_2(z \mid \tau) = -\vartheta(\tau, z / \pi + 1 / 2)$. -/
theorem theta2_eq_neg_jacobiOddTheta (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 z τ = -(⟨τ, hτ⟩ : UpperHalfPlane).jacobiOddTheta (z / Real.pi + 1 / 2) := by
  rw [← theta1_add_pi_div_two_all z τ, theta1_eq_neg_jacobiOddTheta _ hτ]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Entireness of $z \mapsto \theta_1(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem differentiable_theta1 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ theta1 z τ) := by
  have hfn : (fun z ↦ theta1 z τ) =
      fun z ↦ -(⟨τ, hτ⟩ : UpperHalfPlane).jacobiOddTheta (z / Real.pi) :=
    funext fun z ↦ theta1_eq_neg_jacobiOddTheta z hτ
  rw [hfn]
  exact ((UpperHalfPlane.differentiable_jacobiOddTheta ⟨τ, hτ⟩).comp
    (differentiable_id.div_const (Real.pi : ℂ))).neg

/-- Entireness of $z \mapsto \theta_2(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem differentiable_theta2 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ theta2 z τ) := by
  have hfn : (fun z ↦ theta2 z τ) =
      fun z ↦ -(⟨τ, hτ⟩ : UpperHalfPlane).jacobiOddTheta (z / Real.pi + 1 / 2) :=
    funext fun z ↦ theta2_eq_neg_jacobiOddTheta z hτ
  rw [hfn]
  exact ((UpperHalfPlane.differentiable_jacobiOddTheta ⟨τ, hτ⟩).comp
    ((differentiable_id.div_const (Real.pi : ℂ)).add_const (1 / 2))).neg

/-- Entireness of $z \mapsto \theta_3(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem differentiable_theta3 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ theta3 z τ) := by
  have hfn : (fun z ↦ theta3 z τ) = fun z ↦ jacobiTheta₂ (z / Real.pi) τ :=
    funext fun z ↦ theta3_eq_jacobiTheta₂ z hτ
  rw [hfn]
  exact (Differentiable.comp (g := fun w ↦ jacobiTheta₂ w τ) (f := fun z ↦ z / (Real.pi : ℂ))
    (fun w ↦ differentiableAt_jacobiTheta₂_fst w hτ)
    (differentiable_id.div_const (Real.pi : ℂ)))

/-- Entireness of $z \mapsto \theta_4(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem differentiable_theta4 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ theta4 z τ) := by
  have hfn : (fun z ↦ theta4 z τ) = fun z ↦ jacobiTheta₂ (z / Real.pi + 1 / 2) τ :=
    funext fun z ↦ theta4_eq_jacobiTheta₂ z hτ
  rw [hfn]
  exact (Differentiable.comp (g := fun w ↦ jacobiTheta₂ w τ)
    (f := fun z ↦ z / (Real.pi : ℂ) + 1 / 2)
    (fun w ↦ differentiableAt_jacobiTheta₂_fst w hτ)
    ((differentiable_id.div_const (Real.pi : ℂ)).add_const (1 / 2)))

/-! ### 3. Infinite Product and `qPochhammerInf` Factorizations -/

/-- Infinite $q$-Pochhammer factorization of $\theta_3(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_3(z \mid \tau) = (q; q)_\infty (-q^{1/2} e^{2iz}; q)_\infty
(-q^{1/2} e^{-2iz}; q)_\infty$. -/
theorem theta3_eq_qPochhammerInf (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 z τ =
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
        TauCeti.qPochhammerInf (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) (qParam τ) *
        TauCeti.qPochhammerInf (-qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) (qParam τ) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  set w : ℂ := qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)
  have hw : w ≠ 0 := mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _)
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq hw
  have hqw : -(qParam τ) / w = -qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z) := by
    have hqq : qParam τ = qPow τ (1 / 2) * qPow τ (1 / 2) := by
      rw [← qPow_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, qPow_one]
    dsimp only [w]
    have hexpneg : Complex.exp (-2 * Complex.I * z) = (Complex.exp (2 * Complex.I * z))⁻¹ := by
      rw [show -2 * Complex.I * z = -(2 * Complex.I * z) by ring, Complex.exp_neg]
    rw [hqq, hexpneg]
    have h1 : qPow τ (1 / 2) ≠ 0 := qPow_ne_zero _ _
    have h2 : Complex.exp (2 * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp [h1, h2]
  rw [hqw, show -w = -qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z) by dsimp [w]; ring] at hjtp
  rw [theta3_eq_jacobiTheta₂ z hτ, jacobiTheta₂, ← hjtp]
  refine tsum_congr fun n ↦ ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : qParam τ ^ (n * (n - 1) / 2) = qPow τ (((n * (n - 1) / 2 : ℤ) : ℂ)) := by
    rw [qPow_intCast]
  have h2 : w ^ n = qPow τ ((n : ℂ) * (1 / 2)) * Complex.exp ((n : ℂ) * (2 * Complex.I * z)) := by
    dsimp only [w]
    rw [mul_zpow, qPow_zpow, ← Complex.exp_int_mul]
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  have hm' : ((n * (n - 1) / 2 : ℤ) : ℂ) + (n : ℂ) * (1 / 2) = ((n : ℂ) ^ 2) / 2 := by
    rw [show n * (n - 1) / 2 = m by omega]
    have hmc : (n : ℂ) * ((n : ℂ) - 1) = 2 * (m : ℂ) := by exact_mod_cast hm
    linear_combination -hmc / 2
  rw [jacobiTheta₂_term, h1, h2, ← mul_assoc, ← qPow_add, hm', qPow_def, ← Complex.exp_add]
  congr 1
  linear_combination (2 * Complex.I * (n : ℂ)) * mul_div_cancel₀ z hpi

/-- Infinite product representation of $\theta_3(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_3(z \mid \tau) = \prod_{n=0}^\infty (1 - q^{n+1}) (1 + q^{n + 1/2} e^{2iz})
(1 + q^{n + 1/2} e^{-2iz})$. -/
theorem theta3_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 z τ =
      ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 + qPow τ ((n : ℂ) + 1 / 2) * Complex.exp (2 * Complex.I * z)) *
        (1 + qPow τ ((n : ℂ) + 1 / 2) * Complex.exp (-2 * Complex.I * z)) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  rw [theta3_eq_qPochhammerInf z hτ, QSeries.qPochhammerInf_self_eq_tprod hq,
    QSeries.qPochhammerInf_eq_tprod _ hq, QSeries.qPochhammerInf_eq_tprod _ hq]
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦
      1 - (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) * qParam τ ^ n := by
    have h := TauCeti.multipliable_one_sub_pow_mul hq
      (-qPow τ (-1 / 2) * Complex.exp (2 * Complex.I * z))
    refine h.congr fun n ↦ ?_
    rw [pow_succ', ← qPow_natCast, ← qPow_one τ]
    have h12 : qPow τ 1 * qPow τ (-1 / 2) = qPow τ (1 / 2) := by
      rw [← qPow_add]; congr 1; ring
    have hmul : qPow τ 1 * qPow τ (n : ℂ) * (-qPow τ (-1 / 2) * Complex.exp (2 * Complex.I * z)) =
        (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) * qPow τ (n : ℂ) := by
      calc qPow τ 1 * qPow τ (n : ℂ) * (-qPow τ (-1 / 2) * Complex.exp (2 * Complex.I * z))
          = -(qPow τ 1 * qPow τ (-1 / 2)) * Complex.exp (2 * Complex.I * z) * qPow τ (n : ℂ) := by
            ring
        _ = (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) * qPow τ (n : ℂ) := by
            rw [h12]
    rw [hmul]
  have hm3 : Multipliable fun n : ℕ ↦
      1 - (-qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) * qParam τ ^ n := by
    have h := TauCeti.multipliable_one_sub_pow_mul hq
      (-qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z))
    refine h.congr fun n ↦ ?_
    rw [pow_succ', ← qPow_natCast, ← qPow_one τ]
    have h12 : qPow τ 1 * qPow τ (-1 / 2) = qPow τ (1 / 2) := by
      rw [← qPow_add]; congr 1; ring
    have hmul : qPow τ 1 * qPow τ (n : ℂ) * (-qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z)) =
        (-qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) * qPow τ (n : ℂ) := by
      calc qPow τ 1 * qPow τ (n : ℂ) * (-qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z))
          = -(qPow τ 1 * qPow τ (-1 / 2)) * Complex.exp (-2 * Complex.I * z) * qPow τ (n : ℂ) := by
            ring
        _ = (-qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) * qPow τ (n : ℂ) := by
            rw [h12]
    rw [hmul]
  rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
  refine tprod_congr fun n ↦ ?_
  have hqn : qPow τ ((n : ℂ) + 1 / 2) = qPow τ (1 / 2) * qParam τ ^ n := by
    rw [qPow_add, qPow_natCast]; ring
  rw [hqn]
  ring

/-- Shifted-exponent infinite product representation of $\theta_3(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$:
$\theta_3(z \mid \tau) = \prod_{n=0}^\infty (1 - q^{n+1}) (1 + q^{(n+1) - 1/2} e^{2iz})
(1 + q^{(n+1) - 1/2} e^{-2iz})$. -/
theorem theta3_eq_tprod_sub_half (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 z τ =
      ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 + qPow τ ((n + 1 : ℂ) - 1 / 2) * Complex.exp (2 * Complex.I * z)) *
        (1 + qPow τ ((n + 1 : ℂ) - 1 / 2) * Complex.exp (-2 * Complex.I * z)) := by
  rw [theta3_eq_tprod z hτ]
  refine tprod_congr fun n ↦ ?_
  rw [show ((n + 1 : ℂ) - 1 / 2) = (n : ℂ) + 1 / 2 by ring]

/-- Infinite $q$-Pochhammer factorization of $\theta_4(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_4(z \mid \tau) = (q; q)_\infty (q^{1/2} e^{2iz}; q)_\infty
(q^{1/2} e^{-2iz}; q)_\infty$. -/
theorem theta4_eq_qPochhammerInf (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 z τ =
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
        TauCeti.qPochhammerInf (qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) (qParam τ) *
        TauCeti.qPochhammerInf (qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) (qParam τ) := by
  have hshift : theta4 z τ = theta3 (z + Real.pi / 2) τ := by
    rw [theta4_eq_jacobiTheta₂ z hτ, theta3_eq_jacobiTheta₂ _ hτ]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hshift, theta3_eq_qPochhammerInf _ hτ]
  have he1 : Complex.exp (2 * Complex.I * (z + Real.pi / 2)) =
      -Complex.exp (2 * Complex.I * z) := by
    rw [show 2 * Complex.I * (z + Real.pi / 2) = 2 * Complex.I * z + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have he2 : Complex.exp (-2 * Complex.I * (z + Real.pi / 2)) =
      -Complex.exp (-2 * Complex.I * z) := by
    rw [show -2 * Complex.I * (z + Real.pi / 2) =
        -2 * Complex.I * z - Real.pi * Complex.I by ring,
      sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
  rw [he1, he2, neg_mul_neg, neg_mul_neg]

/-- Infinite product representation of $\theta_4(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_4(z \mid \tau) = \prod_{n=0}^\infty (1 - q^{n+1}) (1 - q^{n + 1/2} e^{2iz})
(1 - q^{n + 1/2} e^{-2iz})$. -/
theorem theta4_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 z τ =
      ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 - qPow τ ((n : ℂ) + 1 / 2) * Complex.exp (2 * Complex.I * z)) *
        (1 - qPow τ ((n : ℂ) + 1 / 2) * Complex.exp (-2 * Complex.I * z)) := by
  have hshift : theta4 z τ = theta3 (z + Real.pi / 2) τ := by
    rw [theta4_eq_jacobiTheta₂ z hτ, theta3_eq_jacobiTheta₂ _ hτ]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hshift, theta3_eq_tprod _ hτ]
  refine tprod_congr fun n ↦ ?_
  have he1 : Complex.exp (2 * Complex.I * (z + Real.pi / 2)) =
      -Complex.exp (2 * Complex.I * z) := by
    rw [show 2 * Complex.I * (z + Real.pi / 2) = 2 * Complex.I * z + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have he2 : Complex.exp (-2 * Complex.I * (z + Real.pi / 2)) =
      -Complex.exp (-2 * Complex.I * z) := by
    rw [show -2 * Complex.I * (z + Real.pi / 2) =
        -2 * Complex.I * z - Real.pi * Complex.I by ring,
      sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
  rw [he1, he2]
  ring

/-- Shifted-exponent infinite product representation of $\theta_4(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$:
$\theta_4(z \mid \tau) = \prod_{n=0}^\infty (1 - q^{n+1}) (1 - q^{(n+1) - 1/2} e^{2iz})
(1 - q^{(n+1) - 1/2} e^{-2iz})$. -/
theorem theta4_eq_tprod_sub_half (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 z τ =
      ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 - qPow τ ((n + 1 : ℂ) - 1 / 2) * Complex.exp (2 * Complex.I * z)) *
        (1 - qPow τ ((n + 1 : ℂ) - 1 / 2) * Complex.exp (-2 * Complex.I * z)) := by
  rw [theta4_eq_tprod z hτ]
  refine tprod_congr fun n ↦ ?_
  rw [show ((n + 1 : ℂ) - 1 / 2) = (n : ℂ) + 1 / 2 by ring]

/-- Infinite $q$-Pochhammer factorization of $\theta_2(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_2(z \mid \tau) = q^{1/8} e^{-iz} (q; q)_\infty (-e^{2iz}; q)_\infty
(-q e^{-2iz}; q)_\infty$. -/
theorem theta2_eq_qPochhammerInf (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 z τ =
      qPow τ (1 / 8) * Complex.exp (-Complex.I * z) *
        TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
        TauCeti.qPochhammerInf (-Complex.exp (2 * Complex.I * z)) (qParam τ) *
        TauCeti.qPochhammerInf (-qParam τ * Complex.exp (-2 * Complex.I * z)) (qParam τ) := by
  have hrel : theta2 z τ =
      qPow τ (1 / 8) * Complex.exp (Complex.I * z) * theta3 (z + Real.pi * τ / 2) τ := by
    rw [theta2_eq_neg_jacobiOddTheta z hτ, UpperHalfPlane.jacobiOddTheta_def,
      theta3_eq_jacobiTheta₂ _ hτ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have harg : (z + Real.pi * τ / 2) / Real.pi = z / Real.pi + τ / 2 := by
      field_simp [hpi]
    have harg2 : z / Real.pi + 1 / 2 + (1 + τ) / 2 = z / Real.pi + τ / 2 + 1 := by ring
    rw [harg, UpperHalfPlane.coe_mk, harg2, jacobiTheta₂_add_left]
    have hexp : -Complex.exp (Real.pi * Complex.I * τ / 4 +
        Real.pi * Complex.I * (z / Real.pi + 1 / 2 + 1 / 2)) =
        qPow τ (1 / 8) * Complex.exp (Complex.I * z) := by
      rw [qPow_def, ← Complex.exp_add]
      have hrew : Real.pi * Complex.I * τ / 4 +
          Real.pi * Complex.I * (z / Real.pi + 1 / 2 + 1 / 2) =
          Real.pi * Complex.I + (2 * Real.pi * Complex.I * (1 / 8) * τ + Complex.I * z) := by
        field_simp [hpi]
        ring
      rw [hrew, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    linear_combination jacobiTheta₂ (z / Real.pi + τ / 2) τ * hexp
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  rw [hrel, theta3_eq_qPochhammerInf _ hτ]
  have he1 : -qPow τ (1 / 2) * Complex.exp (2 * Complex.I * (z + Real.pi * τ / 2)) =
      -Complex.exp (2 * Complex.I * z) * qParam τ := by
    rw [qPow_def, qParam_def]
    have h' : 2 * Complex.I * (z + Real.pi * τ / 2) =
        2 * Complex.I * z + Real.pi * Complex.I * τ := by ring
    rw [h', Complex.exp_add]
    have h'' : Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * τ) *
        Complex.exp (Real.pi * Complex.I * τ) =
        Complex.exp (2 * Real.pi * Complex.I * τ) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -Complex.exp (2 * Complex.I * z) * h''
  have he2 : -qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * (z + Real.pi * τ / 2)) =
      -Complex.exp (-2 * Complex.I * z) := by
    rw [qPow_def]
    have h' : -2 * Complex.I * (z + Real.pi * τ / 2) =
        -2 * Complex.I * z - Real.pi * Complex.I * τ := by ring
    rw [h', sub_eq_add_neg, Complex.exp_add]
    have h'' : Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * τ) *
        Complex.exp (-(Real.pi * Complex.I * τ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : 2 * Real.pi * Complex.I * (1 / 2) * τ + -(Real.pi * Complex.I * τ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    linear_combination -Complex.exp (-2 * Complex.I * z) * h''
  rw [he1, he2]
  have hshift1 := TauCeti.qPochhammerInf_eq_mul_shift hq (-Complex.exp (2 * Complex.I * z))
  have hshift2 := TauCeti.qPochhammerInf_eq_mul_shift hq (-Complex.exp (-2 * Complex.I * z))
  rw [show -Complex.exp (-2 * Complex.I * z) * qParam τ =
      -qParam τ * Complex.exp (-2 * Complex.I * z) by ring] at hshift2
  have hcos : Complex.exp (Complex.I * z) * (1 - -Complex.exp (-2 * Complex.I * z)) =
      Complex.exp (-Complex.I * z) * (1 - -Complex.exp (2 * Complex.I * z)) := by
    have h1 : Complex.exp (Complex.I * z) * Complex.exp (-2 * Complex.I * z) =
        Complex.exp (-Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-Complex.I * z) * Complex.exp (2 * Complex.I * z) =
        Complex.exp (Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination h1 - h2
  rw [hshift1, hshift2]
  linear_combination qPow τ (1 / 8) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
    TauCeti.qPochhammerInf (-Complex.exp (2 * Complex.I * z) * qParam τ) (qParam τ) *
    TauCeti.qPochhammerInf (-qParam τ * Complex.exp (-2 * Complex.I * z)) (qParam τ) * hcos

/-- Infinite product representation of $\theta_2(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_2(z \mid \tau) = 2 q^{1/8} (\cos z) \prod_{n=0}^\infty (1 - q^{n+1})
(1 + q^{n+1} e^{2iz}) (1 + q^{n+1} e^{-2iz})$. -/
theorem theta2_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 z τ =
      2 * qPow τ (1 / 8) * Complex.cos z *
        ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
          (1 + qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * z)) *
          (1 + qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * z)) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  rw [theta2_eq_qPochhammerInf z hτ, QSeries.qPochhammerInf_self_eq_tprod hq,
    TauCeti.qPochhammerInf_def (-Complex.exp (2 * Complex.I * z)),
    QSeries.qPochhammerInf_eq_tprod (-qParam τ * Complex.exp (-2 * Complex.I * z)) hq]
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦
      1 - qParam τ ^ (n + 1) * -Complex.exp (2 * Complex.I * z) :=
    TauCeti.multipliable_one_sub_pow_mul hq (-Complex.exp (2 * Complex.I * z))
  have hm3 : Multipliable fun n : ℕ ↦
      1 - (-qParam τ * Complex.exp (-2 * Complex.I * z)) * qParam τ ^ n := by
    refine (TauCeti.multipliable_one_sub_pow_mul hq
      (-Complex.exp (-2 * Complex.I * z))).congr fun n ↦ ?_
    rw [pow_succ']
    ring
  have hcos : Complex.exp (-Complex.I * z) * (1 - -Complex.exp (2 * Complex.I * z)) =
      2 * Complex.cos z := by
    rw [Complex.cos]
    have h1 : Complex.exp (-Complex.I * z) * Complex.exp (2 * Complex.I * z) =
        Complex.exp (z * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-Complex.I * z) = Complex.exp (-z * Complex.I) := by
      congr 1; ring
    linear_combination h1 + h2
  have hprod : (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * -Complex.exp (2 * Complex.I * z))) *
      (∏' n : ℕ, (1 - (-qParam τ * Complex.exp (-2 * Complex.I * z)) * qParam τ ^ n)) =
      ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 + qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * z)) *
        (1 + qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * z)) := by
    rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
    refine tprod_congr fun n ↦ ?_
    rw [pow_succ' (qParam τ) n]
    ring
  calc qPow τ (1 / 8) * Complex.exp (-Complex.I * z) *
        (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        ((1 - -Complex.exp (2 * Complex.I * z)) *
          ∏' n : ℕ, (1 - qParam τ ^ (n + 1) * -Complex.exp (2 * Complex.I * z))) *
        (∏' n : ℕ, (1 - (-qParam τ * Complex.exp (-2 * Complex.I * z)) * qParam τ ^ n))
      = qPow τ (1 / 8) * (Complex.exp (-Complex.I * z) * (1 - -Complex.exp (2 * Complex.I * z))) *
          ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
            (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * -Complex.exp (2 * Complex.I * z))) *
            (∏' n : ℕ, (1 - (-qParam τ * Complex.exp (-2 * Complex.I * z)) * qParam τ ^ n))) := by
        ring
    _ = _ := by rw [hcos, hprod]; ring

/-- Infinite $q$-Pochhammer factorization of $\theta_1(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_1(z \mid \tau) = i q^{1/8} e^{-iz} (q; q)_\infty (e^{2iz}; q)_\infty
(q e^{-2iz}; q)_\infty$. -/
theorem theta1_eq_qPochhammerInf (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 z τ =
      Complex.I * qPow τ (1 / 8) * Complex.exp (-Complex.I * z) *
        TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
        TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * z)) (qParam τ) *
        TauCeti.qPochhammerInf (qParam τ * Complex.exp (-2 * Complex.I * z)) (qParam τ) := by
  have hshift : theta1 z τ = theta2 (z - Real.pi / 2) τ := by
    simpa [sub_add_cancel] using theta1_add_pi_div_two_all (z - Real.pi / 2) τ
  rw [hshift, theta2_eq_qPochhammerInf _ hτ]
  have he0 : Complex.exp (-Complex.I * (z - Real.pi / 2)) =
      Complex.I * Complex.exp (-Complex.I * z) := by
    rw [show -Complex.I * (z - Real.pi / 2) =
        Real.pi / 2 * Complex.I + (-Complex.I * z) by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have he1 : -Complex.exp (2 * Complex.I * (z - Real.pi / 2)) =
      Complex.exp (2 * Complex.I * z) := by
    rw [show 2 * Complex.I * (z - Real.pi / 2) =
        2 * Complex.I * z - Real.pi * Complex.I by ring,
      sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I]
    ring
  have he2 : -qParam τ * Complex.exp (-2 * Complex.I * (z - Real.pi / 2)) =
      qParam τ * Complex.exp (-2 * Complex.I * z) := by
    rw [show -2 * Complex.I * (z - Real.pi / 2) =
        -2 * Complex.I * z + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [he0, he1, he2]
  ring

/-- Infinite product representation of $\theta_1(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_1(z \mid \tau) = 2 q^{1/8} (\sin z) \prod_{n=0}^\infty (1 - q^{n+1})
(1 - q^{n+1} e^{2iz}) (1 - q^{n+1} e^{-2iz})$. -/
theorem theta1_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 z τ =
      2 * qPow τ (1 / 8) * Complex.sin z *
        ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
          (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * z)) *
          (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * z)) := by
  have hshift : theta1 z τ = theta2 (z - Real.pi / 2) τ := by
    simpa [sub_add_cancel] using theta1_add_pi_div_two_all (z - Real.pi / 2) τ
  rw [hshift, theta2_eq_tprod _ hτ, Complex.cos_sub_pi_div_two]
  congr 1
  refine tprod_congr fun n ↦ ?_
  have he1 : Complex.exp (2 * Complex.I * (z - Real.pi / 2)) =
      -Complex.exp (2 * Complex.I * z) := by
    rw [show 2 * Complex.I * (z - Real.pi / 2) =
        2 * Complex.I * z - Real.pi * Complex.I by ring,
      sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
  have he2 : Complex.exp (-2 * Complex.I * (z - Real.pi / 2)) =
      -Complex.exp (-2 * Complex.I * z) := by
    rw [show -2 * Complex.I * (z - Real.pi / 2) =
        -2 * Complex.I * z + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [he1, he2]
  ring


end Papers.arxiv_2012_01670
