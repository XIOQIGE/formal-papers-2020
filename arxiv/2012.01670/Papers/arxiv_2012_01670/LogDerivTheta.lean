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

public import Papers.arxiv_2012_01670.ThetaPeriods

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Logarithmic Derivatives of Jacobi Theta Functions

This module formalizes in Lean with standard axioms the parity, quasi-periodicity, half-period
bridge identities, and trigonometric Lambert series expansions for the logarithmic derivatives of
the Jacobi theta functions $\theta_1, \theta_2, \theta_3, \theta_4$ used in Section 6 of
Zhi-Guo Liu, *Kronecker theta function and a decomposition theorem for theta functions I*
(`arXiv:2012.01670`).

## Main declarations

- **Derivative parity and oddness of logarithmic derivatives**:
  `Papers.arxiv_2012_01670.deriv_theta1_neg`--`Papers.arxiv_2012_01670.deriv_theta4_neg` and
  `Papers.arxiv_2012_01670.deriv_theta1_div_neg`--`deriv_theta4_div_neg`.
- **Quasi-period and half-period shift laws of logarithmic derivatives**:
  `Papers.arxiv_2012_01670.deriv_theta1_div_add_pi`,
  `Papers.arxiv_2012_01670.deriv_theta1_div_add_pi_mul_tau`,
  `Papers.arxiv_2012_01670.deriv_theta4_div_add_pi`,
  `Papers.arxiv_2012_01670.deriv_theta4_div_add_pi_mul_tau`,
  `Papers.arxiv_2012_01670.deriv_theta1_div_add_pi_div_two`,
  `Papers.arxiv_2012_01670.deriv_theta1_div_sub_pi_div_two`,
  `Papers.arxiv_2012_01670.deriv_theta1_div_add_pi_mul_tau_div_two`,
  `Papers.arxiv_2012_01670.deriv_theta1_div_sub_pi_mul_tau_div_two`,
  `Papers.arxiv_2012_01670.deriv_theta1_div_add_pi_add_pi_mul_tau_div_two`,
  `Papers.arxiv_2012_01670.deriv_theta1_div_sub_pi_add_pi_mul_tau_div_two`.
- **Trigonometric series expansions for $\theta_1'/\theta_1$ and $\theta_4'/\theta_4$**:
  `Papers.arxiv_2012_01670.hasSum_logDeriv_theta4`,
  `Papers.arxiv_2012_01670.deriv_theta4_div_eq_tsum`,
  `Papers.arxiv_2012_01670.hasSum_logDeriv_theta1`,
  `Papers.arxiv_2012_01670.deriv_theta1_div_eq_cot_add_tsum`, and
  `Papers.arxiv_2012_01670.deriv_theta1_div_sub_deriv_theta4_div_two_mul`.

## Source correspondence

- `main.tex`:
  - Section 6.1: oddness of $\theta_k'(z\mid\tau)/\theta_k(z\mid\tau)$ for
    $k \in \{1, 2, 3, 4\}$ (`deriv_theta1_div_neg`--`deriv_theta4_div_neg`).
  - Section 6.2: trigonometric Lambert series expansions (`hasSum_logDeriv_theta1`,
    `deriv_theta1_div_eq_cot_add_tsum`, `hasSum_logDeriv_theta4`, `deriv_theta4_div_eq_tsum`),
    and half-period and quasi-period logarithmic-derivative shift identities.
  - Section 6.4: `deriv_theta1_div_sub_deriv_theta4_div_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01670

/-! ### 1. Derivative Parity, Oddness, and Shift Laws of Logarithmic Derivatives -/

/-- Derivative parity of $\theta_1$: since $\theta_1$ is odd,
$\theta_1'(-z \mid \tau) = \theta_1'(z \mid \tau)$. -/
theorem deriv_theta1_neg (z τ : ℂ) :
    deriv (fun w ↦ theta1 w τ) (-z) = deriv (fun w ↦ theta1 w τ) z := by
  have h := deriv_comp_neg (fun w ↦ theta1 w τ) z
  have hfn : (fun w ↦ theta1 (-w) τ) = fun w ↦ -theta1 w τ := funext fun w ↦ theta1_neg w τ
  rw [hfn, show deriv (fun w ↦ -theta1 w τ) z = -deriv (fun w ↦ theta1 w τ) z from
    deriv.neg (f := fun w ↦ theta1 w τ)] at h
  linear_combination -h.symm

/-- Derivative parity of $\theta_2$: since $\theta_2$ is even,
$\theta_2'(-z \mid \tau) = -\theta_2'(z \mid \tau)$. -/
theorem deriv_theta2_neg (z τ : ℂ) :
    deriv (fun w ↦ theta2 w τ) (-z) = -deriv (fun w ↦ theta2 w τ) z := by
  have h := deriv_comp_neg (fun w ↦ theta2 w τ) z
  have hfn : (fun w ↦ theta2 (-w) τ) = fun w ↦ theta2 w τ := funext fun w ↦ theta2_neg w τ
  rw [hfn] at h
  linear_combination -h.symm

/-- Derivative parity of $\theta_3$: since $\theta_3$ is even,
$\theta_3'(-z \mid \tau) = -\theta_3'(z \mid \tau)$. -/
theorem deriv_theta3_neg (z τ : ℂ) :
    deriv (fun w ↦ theta3 w τ) (-z) = -deriv (fun w ↦ theta3 w τ) z := by
  have h := deriv_comp_neg (fun w ↦ theta3 w τ) z
  have hfn : (fun w ↦ theta3 (-w) τ) = fun w ↦ theta3 w τ := funext fun w ↦ theta3_neg w τ
  rw [hfn] at h
  linear_combination -h.symm

/-- Derivative parity of $\theta_4$: since $\theta_4$ is even,
$\theta_4'(-z \mid \tau) = -\theta_4'(z \mid \tau)$. -/
theorem deriv_theta4_neg (z τ : ℂ) :
    deriv (fun w ↦ theta4 w τ) (-z) = -deriv (fun w ↦ theta4 w τ) z := by
  have h := deriv_comp_neg (fun w ↦ theta4 w τ) z
  have hfn : (fun w ↦ theta4 (-w) τ) = fun w ↦ theta4 w τ := funext fun w ↦ theta4_neg w τ
  rw [hfn] at h
  linear_combination -h.symm

/-- Oddness of the logarithmic derivative $\theta_1'(z \mid \tau) / \theta_1(z \mid \tau)$ in $z$.
-/
theorem deriv_theta1_div_neg (z τ : ℂ) :
    deriv (fun w ↦ theta1 w τ) (-z) / theta1 (-z) τ =
      -(deriv (fun w ↦ theta1 w τ) z / theta1 z τ) := by
  rw [deriv_theta1_neg, theta1_neg, div_neg]

/-- Oddness of the logarithmic derivative $\theta_2'(z \mid \tau) / \theta_2(z \mid \tau)$ in $z$.
-/
theorem deriv_theta2_div_neg (z τ : ℂ) :
    deriv (fun w ↦ theta2 w τ) (-z) / theta2 (-z) τ =
      -(deriv (fun w ↦ theta2 w τ) z / theta2 z τ) := by
  rw [deriv_theta2_neg, theta2_neg, neg_div]

/-- Oddness of the logarithmic derivative $\theta_3'(z \mid \tau) / \theta_3(z \mid \tau)$ in $z$.
-/
theorem deriv_theta3_div_neg (z τ : ℂ) :
    deriv (fun w ↦ theta3 w τ) (-z) / theta3 (-z) τ =
      -(deriv (fun w ↦ theta3 w τ) z / theta3 z τ) := by
  rw [deriv_theta3_neg, theta3_neg, neg_div]

/-- Oddness of the logarithmic derivative $\theta_4'(z \mid \tau) / \theta_4(z \mid \tau)$ in $z$.
-/
theorem deriv_theta4_div_neg (z τ : ℂ) :
    deriv (fun w ↦ theta4 w τ) (-z) / theta4 (-z) τ =
      -(deriv (fun w ↦ theta4 w τ) z / theta4 z τ) := by
  rw [deriv_theta4_neg, theta4_neg, neg_div]

/-- Periodicity of $\theta_1' / \theta_1$ under translation by $\pi$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1'(z + \pi \mid \tau) / \theta_1(z + \pi \mid \tau) = \theta_1'(z \mid \tau) /
\theta_1(z \mid \tau)$. -/
theorem deriv_theta1_div_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta1 w τ) (z + Real.pi) / theta1 (z + Real.pi) τ =
      deriv (fun w ↦ theta1 w τ) z / theta1 z τ := by
  rw [deriv_theta1_add_pi z hτ, theta1_add_pi z hτ, neg_div_neg_eq]

/-- Quasi-period shift of $\theta_1' / \theta_1$ under translation by $\pi\tau$: for
$\mathrm{Im}\,\tau > 0$ and $z \notin \Lambda$,
$\theta_1'(z + \pi\tau \mid \tau) / \theta_1(z + \pi\tau \mid \tau) =
\theta_1'(z \mid \tau) / \theta_1(z \mid \tau) - 2i$. -/
theorem deriv_theta1_div_add_pi_mul_tau {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : z ∉ periodLattice τ) :
    deriv (fun w ↦ theta1 w τ) (z + Real.pi * τ) / theta1 (z + Real.pi * τ) τ =
      deriv (fun w ↦ theta1 w τ) z / theta1 z τ - 2 * Complex.I := by
  have hθ : theta1 z τ ≠ 0 := mt (theta1_eq_zero_iff z hτ).mp hz
  have hc : -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  rw [deriv_theta1_add_pi_mul_tau z hτ, theta1_add_pi_mul_tau z hτ, mul_div_mul_left _ _ hc,
    sub_div, mul_div_cancel_right₀ _ hθ]

/-- Derivative shift of $\theta_4$ under translation by $\pi$: for $\mathrm{Im}\,\tau > 0$,
$\theta_4'(z + \pi \mid \tau) = \theta_4'(z \mid \tau)$. -/
theorem deriv_theta4_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta4 w τ) (z + Real.pi) = deriv (fun w ↦ theta4 w τ) z := by
  rw [← deriv_comp_add_const (fun w ↦ theta4 w τ) Real.pi z, funext fun w ↦ theta4_add_pi w hτ]

/-- Periodicity of $\theta_4' / \theta_4$ under translation by $\pi$: for $\mathrm{Im}\,\tau > 0$,
$\theta_4'(z + \pi \mid \tau) / \theta_4(z + \pi \mid \tau) = \theta_4'(z \mid \tau) /
\theta_4(z \mid \tau)$. -/
theorem deriv_theta4_div_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta4 w τ) (z + Real.pi) / theta4 (z + Real.pi) τ =
      deriv (fun w ↦ theta4 w τ) z / theta4 z τ := by
  rw [deriv_theta4_add_pi z hτ, theta4_add_pi z hτ]

/-- Derivative shift of $\theta_4$ under translation by $\pi\tau$: for $\mathrm{Im}\,\tau > 0$,
$\theta_4'(z + \pi\tau \mid \tau) = -q^{-1/2} e^{-2iz}
(\theta_4'(z \mid \tau) - 2i\,\theta_4(z \mid \tau))$. -/
theorem deriv_theta4_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta4 w τ) (z + Real.pi * τ) =
      -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) *
        (deriv (fun w ↦ theta4 w τ) z - 2 * Complex.I * theta4 z τ) := by
  set a : ℂ := -2 * Complex.I
  set C : ℂ := -qPow τ (-1 / 2)
  have hexp : HasDerivAt (fun w ↦ Complex.exp (a * w)) (Complex.exp (a * z) * a) z := by
    simpa only [Function.comp_def, mul_one] using
      (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)
  have hrhs := ((hexp.mul (differentiable_theta4 hτ z).hasDerivAt).const_mul C).deriv
  have hfn : (fun w ↦ theta4 (w + Real.pi * τ) τ) =
      fun w ↦ C * (Complex.exp (a * w) * theta4 w τ) := by
    ext w
    dsimp only [a, C]
    rw [theta4_add_pi_mul_tau w hτ]
    ring
  have hrhs' : deriv (fun w ↦ C * (Complex.exp (a * w) * theta4 w τ)) z =
      C * (Complex.exp (a * z) * a * theta4 z τ +
        Complex.exp (a * z) * deriv (fun w ↦ theta4 w τ) z) := hrhs
  rw [← deriv_comp_add_const (fun w ↦ theta4 w τ) (Real.pi * τ) z, hfn, hrhs']
  dsimp only [a, C]
  ring

/-- Quasi-period shift of $\theta_4' / \theta_4$ under translation by $\pi\tau$: for
$\mathrm{Im}\,\tau > 0$ and $\theta_4(z \mid \tau) \ne 0$,
$\theta_4'(z + \pi\tau \mid \tau) / \theta_4(z + \pi\tau \mid \tau) =
\theta_4'(z \mid \tau) / \theta_4(z \mid \tau) - 2i$. -/
theorem deriv_theta4_div_add_pi_mul_tau {z τ : ℂ} (hτ : 0 < τ.im) (hz : theta4 z τ ≠ 0) :
    deriv (fun w ↦ theta4 w τ) (z + Real.pi * τ) / theta4 (z + Real.pi * τ) τ =
      deriv (fun w ↦ theta4 w τ) z / theta4 z τ - 2 * Complex.I := by
  have hc : -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  rw [deriv_theta4_add_pi_mul_tau z hτ, theta4_add_pi_mul_tau z hτ, mul_div_mul_left _ _ hc,
    sub_div, mul_div_cancel_right₀ _ hz]

/-- Half-period bridge $\theta_1'(z + \pi/2 \mid \tau) / \theta_1(z + \pi/2 \mid \tau) =
\theta_2'(z \mid \tau) / \theta_2(z \mid \tau)$. -/
theorem deriv_theta1_div_add_pi_div_two (z τ : ℂ) :
    deriv (fun w ↦ theta1 w τ) (z + Real.pi / 2) / theta1 (z + Real.pi / 2) τ =
      deriv (fun w ↦ theta2 w τ) z / theta2 z τ := by
  rw [← deriv_comp_add_const (fun w ↦ theta1 w τ) (Real.pi / 2) z,
    funext fun w ↦ theta1_add_pi_div_two_all w τ, theta1_add_pi_div_two_all z τ]

/-- Half-period bridge $\theta_1'(z - \pi/2 \mid \tau) / \theta_1(z - \pi/2 \mid \tau) =
\theta_2'(z \mid \tau) / \theta_2(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem deriv_theta1_div_sub_pi_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta1 w τ) (z - Real.pi / 2) / theta1 (z - Real.pi / 2) τ =
      deriv (fun w ↦ theta2 w τ) z / theta2 z τ := by
  rw [← deriv_comp_sub_const (fun w ↦ theta1 w τ) (Real.pi / 2) z,
    funext fun w ↦ theta1_sub_pi_div_two w hτ, theta1_sub_pi_div_two z hτ,
    show deriv (fun w ↦ -theta2 w τ) z = -deriv (fun w ↦ theta2 w τ) z from
      deriv.neg (f := fun w ↦ theta2 w τ), neg_div_neg_eq]

private lemma logDeriv_exp_linear_mul {f : ℂ → ℂ} {z a C : ℂ} (hf : DifferentiableAt ℂ f z)
    (hf0 : f z ≠ 0) (hC : C ≠ 0) :
    deriv (fun w ↦ C * Complex.exp (a * w) * f w) z / (C * Complex.exp (a * z) * f z) =
      a + deriv f z / f z := by
  have hexp : HasDerivAt (fun w ↦ Complex.exp (a * w)) (Complex.exp (a * z) * a) z := by
    simpa only [Function.comp_def, mul_one] using
      (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)
  have hd : HasDerivAt (fun w ↦ C * Complex.exp (a * w) * f w)
      ((C * (Complex.exp (a * z) * a)) * f z + (C * Complex.exp (a * z)) * deriv f z) z :=
    (hexp.const_mul C).mul hf.hasDerivAt
  have hce : C * Complex.exp (a * z) ≠ 0 := mul_ne_zero hC (Complex.exp_ne_zero _)
  rw [hd.deriv]
  field_simp [hce, hf0]

/-- Half-period bridge $\theta_1'(z + \pi\tau/2 \mid \tau) / \theta_1(z + \pi\tau/2 \mid \tau) =
-i + \theta_4'(z \mid \tau) / \theta_4(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$ and
$\theta_4(z \mid \tau) \ne 0$. -/
theorem deriv_theta1_div_add_pi_mul_tau_div_two {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta4 z τ ≠ 0) :
    deriv (fun w ↦ theta1 w τ) (z + Real.pi * τ / 2) / theta1 (z + Real.pi * τ / 2) τ =
      -Complex.I + deriv (fun w ↦ theta4 w τ) z / theta4 z τ := by
  rw [← deriv_comp_add_const (fun w ↦ theta1 w τ) (Real.pi * τ / 2) z,
    funext fun w ↦ theta1_add_pi_mul_tau_div_two w hτ, theta1_add_pi_mul_tau_div_two z hτ]
  exact logDeriv_exp_linear_mul (differentiable_theta4 hτ z) hz
    (mul_ne_zero Complex.I_ne_zero (qPow_ne_zero _ _))

/-- Half-period bridge $\theta_1'(z - \pi\tau/2 \mid \tau) / \theta_1(z - \pi\tau/2 \mid \tau) =
i + \theta_4'(z \mid \tau) / \theta_4(z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$ and
$\theta_4(z \mid \tau) \ne 0$. -/
theorem deriv_theta1_div_sub_pi_mul_tau_div_two {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta4 z τ ≠ 0) :
    deriv (fun w ↦ theta1 w τ) (z - Real.pi * τ / 2) / theta1 (z - Real.pi * τ / 2) τ =
      Complex.I + deriv (fun w ↦ theta4 w τ) z / theta4 z τ := by
  rw [← deriv_comp_sub_const (fun w ↦ theta1 w τ) (Real.pi * τ / 2) z,
    funext fun w ↦ theta1_sub_pi_mul_tau_div_two w hτ, theta1_sub_pi_mul_tau_div_two z hτ]
  exact logDeriv_exp_linear_mul (differentiable_theta4 hτ z) hz
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (qPow_ne_zero _ _))

/-- Half-period bridge $\theta_1'(z + (\pi + \pi\tau)/2 \mid \tau) /
\theta_1(z + (\pi + \pi\tau)/2 \mid \tau) = -i + \theta_3'(z \mid \tau) / \theta_3(z \mid \tau)$
for $\mathrm{Im}\,\tau > 0$ and $\theta_3(z \mid \tau) \ne 0$. -/
theorem deriv_theta1_div_add_pi_add_pi_mul_tau_div_two {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta3 z τ ≠ 0) :
    deriv (fun w ↦ theta1 w τ) (z + (Real.pi + Real.pi * τ) / 2) /
        theta1 (z + (Real.pi + Real.pi * τ) / 2) τ =
      -Complex.I + deriv (fun w ↦ theta3 w τ) z / theta3 z τ := by
  rw [← deriv_comp_add_const (fun w ↦ theta1 w τ) ((Real.pi + Real.pi * τ) / 2) z,
    funext fun w ↦ theta1_add_pi_add_pi_mul_tau_div_two w hτ,
    theta1_add_pi_add_pi_mul_tau_div_two z hτ]
  exact logDeriv_exp_linear_mul (differentiable_theta3 hτ z) hz (qPow_ne_zero _ _)

/-- Half-period bridge $\theta_1'(z - (\pi + \pi\tau)/2 \mid \tau) /
\theta_1(z - (\pi + \pi\tau)/2 \mid \tau) = i + \theta_3'(z \mid \tau) / \theta_3(z \mid \tau)$
for $\mathrm{Im}\,\tau > 0$ and $\theta_3(z \mid \tau) \ne 0$. -/
theorem deriv_theta1_div_sub_pi_add_pi_mul_tau_div_two {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta3 z τ ≠ 0) :
    deriv (fun w ↦ theta1 w τ) (z - (Real.pi + Real.pi * τ) / 2) /
        theta1 (z - (Real.pi + Real.pi * τ) / 2) τ =
      Complex.I + deriv (fun w ↦ theta3 w τ) z / theta3 z τ := by
  rw [← deriv_comp_sub_const (fun w ↦ theta1 w τ) ((Real.pi + Real.pi * τ) / 2) z,
    funext fun w ↦ theta1_sub_pi_add_pi_mul_tau_div_two w hτ,
    theta1_sub_pi_add_pi_mul_tau_div_two z hτ]
  exact logDeriv_exp_linear_mul (differentiable_theta3 hτ z) hz
    (neg_ne_zero.mpr (qPow_ne_zero _ _))

/-! ### 2. Trigonometric Series Expansions for $\theta_1'/\theta_1$ and $\theta_4'/\theta_4$ -/

private lemma norm_exp_two_I_mul (z : ℂ) :
    ‖Complex.exp (2 * Complex.I * z)‖ = Real.exp (-2 * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * Complex.I * z = (2 : ℝ) * (Complex.I * z) := by push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

private lemma norm_exp_neg_two_I_mul (z : ℂ) :
    ‖Complex.exp (-2 * Complex.I * z)‖ = Real.exp (2 * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have h : -2 * Complex.I * z = (-2 : ℝ) * (Complex.I * z) := by push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

private lemma norm_qPow_half_mul_exp_lt_one {τ z : ℂ} (_hτ : 0 < τ.im)
    (hz : |z.im| < Real.pi * τ.im / 2) :
    ‖qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)‖ < 1 := by
  rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_qPow_ofReal,
    norm_exp_two_I_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  have h1 : -z.im ≤ |z.im| := neg_le_abs z.im
  linarith

private lemma norm_qPow_half_mul_exp_neg_lt_one {τ z : ℂ} (_hτ : 0 < τ.im)
    (hz : |z.im| < Real.pi * τ.im / 2) :
    ‖qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)‖ < 1 := by
  rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_qPow_ofReal,
    norm_exp_neg_two_I_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  have h1 : z.im ≤ |z.im| := le_abs_self z.im
  linarith

private lemma norm_qParam_mul_exp_lt_one {τ z : ℂ} (_hτ : 0 < τ.im)
    (hz : |z.im| < Real.pi * τ.im) :
    ‖qParam τ * Complex.exp (2 * Complex.I * z)‖ < 1 := by
  rw [norm_mul, norm_qParam, norm_exp_two_I_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  have h1 : -z.im ≤ |z.im| := neg_le_abs z.im
  linarith

private lemma norm_qParam_mul_exp_neg_lt_one {τ z : ℂ} (_hτ : 0 < τ.im)
    (hz : |z.im| < Real.pi * τ.im) :
    ‖qParam τ * Complex.exp (-2 * Complex.I * z)‖ < 1 := by
  rw [norm_mul, norm_qParam, norm_exp_neg_two_I_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  have h1 : z.im ≤ |z.im| := le_abs_self z.im
  linarith

private lemma logDeriv_one_sub_const_mul_exp (c a z : ℂ) :
    logDeriv (fun w ↦ 1 - c * Complex.exp (a * w)) z =
      -(a * c * Complex.exp (a * z)) / (1 - c * Complex.exp (a * z)) := by
  have h : HasDerivAt (fun w ↦ 1 - c * Complex.exp (a * w))
      (-(c * (Complex.exp (a * z) * a))) z := by
    have h1 := ((Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)).const_mul c
    simpa only [Function.comp_def, id_eq, mul_one] using h1.const_sub 1
  rw [logDeriv_apply, h.deriv]
  congr 1
  ring

private lemma summable_logDeriv_one_sub_qPow_mul_exp {q u a z : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ logDeriv (fun w ↦ 1 - q ^ n * u * Complex.exp (a * w)) z := by
  set u' : ℂ := u * Complex.exp (a * z)
  have hlim : Summable fun n : ℕ ↦ ‖-(a * (q ^ n * u')) / (1 - q ^ n * u')‖ := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n : ℕ, ‖1 - q ^ n * u'‖⁻¹ ≤ C := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 - q ^ n * u') Filter.atTop (nhds 1) := by
        have hg : Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
        simpa using tendsto_const_nhds.sub (hg.mul_const u')
      have hne : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ ‖1 - q ^ n * u'‖ := by
        have hlt : Filter.Tendsto (fun n : ℕ ↦ ‖1 - q ^ n * u'‖) Filter.atTop (nhds 1) := by
          simpa using h0.norm
        filter_upwards [hlt.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
        exact hn.le
      have hle : ∀ᶠ n in Filter.atTop, ‖1 - q ^ n * u'‖⁻¹ ≤ 2 := by
        filter_upwards [hne] with n hn
        rw [inv_le_comm₀ (by linarith) two_pos]
        linarith
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hle
      refine ⟨max 2 (∑ k ∈ Finset.range N, ‖1 - q ^ k * u'‖⁻¹), fun n ↦ ?_⟩
      by_cases hn : n < N
      · exact (Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (norm_nonneg (1 - q ^ k * u')))
          (Finset.mem_range.mpr hn)).trans (le_max_right 2 _)
      · exact (hN n (Nat.not_lt.mp hn)).trans (le_max_left 2 _)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖a‖ * ‖u'‖)).mul_right C)
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_pow, div_eq_mul_inv]
    calc ‖a‖ * (‖q‖ ^ n * ‖u'‖) * ‖1 - q ^ n * u'‖⁻¹
        = ‖a‖ * ‖u'‖ * ‖q‖ ^ n * ‖1 - q ^ n * u'‖⁻¹ := by ring
      _ ≤ ‖a‖ * ‖u'‖ * ‖q‖ ^ n * C :=
          mul_le_mul_of_nonneg_left (hC n) (by positivity)
  refine hlim.of_norm.congr fun n ↦ ?_
  rw [logDeriv_one_sub_const_mul_exp (q ^ n * u) a z]
  simp only [u', mul_assoc]

private lemma multipliableLocallyUniformlyOn_one_sub_qPow_mul_exp (q u a : ℂ) (hq : ‖q‖ < 1) :
    MultipliableLocallyUniformlyOn (fun (n : ℕ) w ↦ 1 - q ^ n * u * Complex.exp (a * w))
      Set.univ := by
  use fun w ↦ ∏' n : ℕ, (1 - q ^ n * u * Complex.exp (a * w))
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (Continuous.continuousOn (by fun_prop : Continuous fun w : ℂ ↦ u * Complex.exp (a * w)))
  have hu : Summable fun n : ℕ ↦ ‖q‖ ^ n * M :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right M
  have hle : ∀ᶠ n in Filter.atTop, ∀ w ∈ K, ‖-(q ^ n * u * Complex.exp (a * w))‖ ≤ ‖q‖ ^ n * M :=
    Filter.Eventually.of_forall fun n w hw ↦ by
      rw [norm_neg, mul_assoc, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hM w hw) (pow_nonneg (norm_nonneg q) n)
  have hcts : ∀ n : ℕ, ContinuousOn (fun w ↦ -(q ^ n * u * Complex.exp (a * w))) K := fun _ ↦
    Continuous.continuousOn (by fun_prop)
  have hp := Summable.hasProdUniformlyOn_nat_one_add (R := ℂ) hK hu hle hcts
  simpa only [← sub_eq_add_neg] using hp

private lemma logDeriv_tprod_one_sub_qPow_mul_exp {q u a z : ℂ} (hq : ‖q‖ < 1)
    (hqu : ∀ n : ℕ, 1 - q ^ n * u * Complex.exp (a * z) ≠ 0) :
    logDeriv (fun w ↦ ∏' n : ℕ, (1 - q ^ n * u * Complex.exp (a * w))) z =
      ∑' n : ℕ, -(a * (q ^ n * u * Complex.exp (a * z))) /
        (1 - q ^ n * u * Complex.exp (a * z)) := by
  have hnez : (∏' n : ℕ, (1 - q ^ n * u * Complex.exp (a * z))) ≠ 0 := by
    have hmul : (∏' n : ℕ, (1 - q ^ n * u * Complex.exp (a * z))) =
        TauCeti.qPochhammerInf (u * Complex.exp (a * z)) q := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by ring
    rw [hmul]
    exact TauCeti.qPochhammerInf_ne_zero hq fun n heq ↦ hqu n (by
      have h1 : q ^ n * u * Complex.exp (a * z) = u * Complex.exp (a * z) * q ^ n := by ring
      rw [h1, heq, sub_self])
  have hld := logDeriv_tprod_eq_tsum isOpen_univ (Set.mem_univ z) hqu
    (fun _ ↦ Differentiable.differentiableOn (by fun_prop))
    (summable_logDeriv_one_sub_qPow_mul_exp hq)
    (multipliableLocallyUniformlyOn_one_sub_qPow_mul_exp q u a hq) hnez
  rw [hld]
  refine tsum_congr fun n ↦ ?_
  rw [logDeriv_one_sub_const_mul_exp (q ^ n * u) a z]
  ring_nf

private lemma summable_prod_double_geom {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ q ^ (p.1 * (p.2 + 1)) * u ^ (p.2 + 1) := by
  have hnorm : Summable fun p : ℕ × ℕ ↦ ‖q ^ (p.1 * (p.2 + 1)) * u ^ (p.2 + 1)‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ ?_, ?_⟩
    · refine ((summable_geometric_of_lt_one (norm_nonneg u) hu).mul_left ‖u‖).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      dsimp only
      rw [norm_mul, norm_pow, norm_pow, pow_succ']
      calc ‖q‖ ^ (k * (m + 1)) * (‖u‖ * ‖u‖ ^ m)
          ≤ 1 * (‖u‖ * ‖u‖ ^ m) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity)
        _ = ‖u‖ * ‖u‖ ^ m := one_mul _
    · have htsum : ∀ k : ℕ, (∑' m : ℕ, ‖q ^ (k * (m + 1)) * u ^ (m + 1)‖) =
          ‖q ^ k * u‖ / (1 - ‖q ^ k * u‖) := by
        intro k
        have hku : ‖q ^ k * u‖ < 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (norm_nonneg u) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt
            hu
        have heq : (fun m : ℕ ↦ ‖q ^ (k * (m + 1)) * u ^ (m + 1)‖) =
            fun m : ℕ ↦ ‖q ^ k * u‖ * ‖q ^ k * u‖ ^ m := by
          ext m
          rw [norm_mul, norm_pow, norm_pow, ← pow_succ', norm_mul, norm_pow, mul_pow, ← pow_mul]
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hku, div_eq_mul_inv]
      simp_rw [htsum]
      refine ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right
        (‖u‖ / (1 - ‖u‖))).of_nonneg_of_le
        (fun _ ↦ div_nonneg (norm_nonneg _) (sub_nonneg.mpr (by
          rw [norm_mul, norm_pow]
          exact ((mul_le_of_le_one_left (norm_nonneg u)
            (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hu).le))) fun k ↦ ?_
      rw [norm_mul, norm_pow]
      have hku : ‖q‖ ^ k * ‖u‖ ≤ ‖u‖ := mul_le_of_le_one_left (norm_nonneg u)
        (pow_le_one₀ (norm_nonneg q) hq.le)
      have hden : 1 - ‖u‖ ≤ 1 - ‖q‖ ^ k * ‖u‖ := sub_le_sub_left hku 1
      have hden_pos : 0 < 1 - ‖u‖ := sub_pos.mpr hu
      calc ‖q‖ ^ k * ‖u‖ / (1 - ‖q‖ ^ k * ‖u‖)
          ≤ ‖q‖ ^ k * ‖u‖ / (1 - ‖u‖) :=
            div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (norm_nonneg q) k) (norm_nonneg u))
              hden_pos hden
        _ = ‖q‖ ^ k * (‖u‖ / (1 - ‖u‖)) := by ring
  exact hnorm.of_norm

private lemma tsum_qPow_mul_div_one_sub_eq {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ < 1) :
    (∑' k : ℕ, q ^ k * u / (1 - q ^ k * u)) = ∑' m : ℕ, u ^ (m + 1) / (1 - q ^ (m + 1)) := by
  let f : ℕ → ℕ → ℂ := fun k m ↦ q ^ (k * (m + 1)) * u ^ (m + 1)
  have hf : Summable (Function.uncurry f) := summable_prod_double_geom hq hu
  have hrow : ∀ k : ℕ, (∑' m : ℕ, f k m) = q ^ k * u / (1 - q ^ k * u) := by
    intro k
    have hku : ‖q ^ k * u‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg u) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hu
    have hgeom := (hasSum_geometric_of_norm_lt_one hku).mul_left (q ^ k * u)
    have hfn : (fun m : ℕ ↦ q ^ k * u * (q ^ k * u) ^ m) = f k := by
      ext m
      dsimp only [f]
      rw [← pow_succ', mul_pow, ← pow_mul]
    rw [hfn] at hgeom
    simpa only [div_eq_mul_inv] using hgeom.tsum_eq
  have hcol : ∀ m : ℕ, (∑' k : ℕ, f k m) = u ^ (m + 1) / (1 - q ^ (m + 1)) := by
    intro m
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    have hgeom := (hasSum_geometric_of_norm_lt_one hqm).mul_right (u ^ (m + 1))
    have hts := hgeom.tsum_eq
    have hcongr : (∑' k : ℕ, (q ^ (m + 1)) ^ k * u ^ (m + 1)) = ∑' k : ℕ, f k m :=
      tsum_congr fun k ↦ by dsimp only [f]; rw [← pow_mul, mul_comm (m + 1) k]
    rw [← hcongr, hts]
    ring
  calc (∑' k : ℕ, q ^ k * u / (1 - q ^ k * u))
      = ∑' k : ℕ, ∑' m : ℕ, f k m := tsum_congr fun k ↦ (hrow k).symm
    _ = ∑' m : ℕ, ∑' k : ℕ, f k m := hf.tsum_comm.symm
    _ = ∑' m : ℕ, u ^ (m + 1) / (1 - q ^ (m + 1)) := tsum_congr hcol

private lemma summable_exp_mul_div_one_sub_qParam {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ < 1) :
    Summable fun m : ℕ ↦ u ^ (m + 1) / (1 - q ^ (m + 1)) :=
  ((summable_prod_double_geom hq hu).prod_symm.prod).congr fun m ↦ by
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    have hgeom := (hasSum_geometric_of_norm_lt_one hqm).mul_right (u ^ (m + 1))
    have hts := hgeom.tsum_eq
    have hcongr : (∑' k : ℕ, (q ^ (m + 1)) ^ k * u ^ (m + 1)) =
        ∑' k : ℕ, q ^ (k * (m + 1)) * u ^ (m + 1) :=
      tsum_congr fun k ↦ by rw [← pow_mul, mul_comm (m + 1) k]
    change (∑' k : ℕ, q ^ (k * (m + 1)) * u ^ (m + 1)) = _
    rw [← hcongr, hts]
    ring

/-- Trigonometric Lambert series identity (Eq. (6.6)) in `HasSum` form: for $\mathrm{Im}\,\tau > 0$
and $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau / 2$,
$\sum_{n=0}^\infty 4 \frac{q^{(n+1)/2}}{1 - q^{n+1}} \sin(2(n+1)z) =
\theta_4'(z \mid \tau) / \theta_4(z \mid \tau)$. -/
theorem hasSum_logDeriv_theta4 {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : |z.im| < Real.pi * τ.im / 2) :
    HasSum
      (fun n : ℕ ↦
        4 * (qPow τ ((n + 1 : ℂ) / 2) / (1 - qParam τ ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * z)))
      (deriv (fun w ↦ theta4 w τ) z / theta4 z τ) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hu1 : ‖qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)‖ < 1 :=
    norm_qPow_half_mul_exp_lt_one hτ hz
  have hu2 : ‖qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)‖ < 1 :=
    norm_qPow_half_mul_exp_neg_lt_one hτ hz
  have hne1 : ∀ n : ℕ, 1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z) ≠ 0 :=
    fun n ↦ sub_ne_zero.mpr <| by
      intro heq
      have hlt : ‖qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)‖ < 1 := by
        calc ‖qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)‖
            = ‖qParam τ‖ ^ n * ‖qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)‖ := by
              rw [mul_assoc, norm_mul, norm_pow]
          _ ≤ 1 * ‖qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
          _ < 1 := by simpa using hu1
      rw [← heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
  have hne2 : ∀ n : ℕ, 1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z) ≠ 0 :=
    fun n ↦ sub_ne_zero.mpr <| by
      intro heq
      have hlt : ‖qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)‖ < 1 := by
        calc ‖qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)‖
            = ‖qParam τ‖ ^ n * ‖qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)‖ := by
              rw [mul_assoc, norm_mul, norm_pow]
          _ ≤ 1 * ‖qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
          _ < 1 := by simpa using hu2
      rw [← heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
  have ht4_fn : (fun w ↦ theta4 w τ) = fun w ↦
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
        (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w))) *
        (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * w))) := by
    ext w
    rw [theta4_eq_qPochhammerInf w hτ]
    have hp1 : TauCeti.qPochhammerInf (qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w))
        (qParam τ) =
        ∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w)) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by ring
    have hp2 : TauCeti.qPochhammerInf (qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * w))
        (qParam τ) =
        ∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * w)) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by ring
    rw [hp1, hp2]
  have hd1 : DifferentiableAt ℂ
      (fun w ↦ ∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w)))
      z := by
    have hdiff := (multipliableLocallyUniformlyOn_one_sub_qPow_mul_exp (qParam τ) (qPow τ (1 / 2))
      (2 * Complex.I) hq).hasProdLocallyUniformlyOn.differentiableOn (.of_forall fun s ↦ by
        simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop) isOpen_univ
    exact hdiff.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  have hd2 : DifferentiableAt ℂ
      (fun w ↦ ∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * w)))
      z := by
    have hdiff := (multipliableLocallyUniformlyOn_one_sub_qPow_mul_exp (qParam τ) (qPow τ (1 / 2))
      (-2 * Complex.I) hq).hasProdLocallyUniformlyOn.differentiableOn (.of_forall fun s ↦ by
        simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop) isOpen_univ
    exact hdiff.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  have hp1_ne : (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z))) ≠
      0 := by
    have hmul : (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z))) =
        TauCeti.qPochhammerInf (qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) (qParam τ) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by ring
    rw [hmul]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hu1
  have hp2_ne : (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z))) ≠
      0 := by
    have hmul : (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z))) =
        TauCeti.qPochhammerInf (qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) (qParam τ) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by ring
    rw [hmul]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hu2
  have hC : TauCeti.qPochhammerInf (qParam τ) (qParam τ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hlog : deriv (fun w ↦ theta4 w τ) z / theta4 z τ =
      logDeriv (fun w ↦ ∏' n : ℕ,
        (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w))) z +
      logDeriv (fun w ↦ ∏' n : ℕ,
        (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * w))) z := by
    change logDeriv (fun w ↦ theta4 w τ) z = _
    rw [ht4_fn, show (fun w ↦ TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
        (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w))) *
        (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * w)))) =
        fun w ↦ TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
          ((∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w))) *
            (∏' n : ℕ, (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * w)))) by
          ext w; ring]
    rw [logDeriv_const_mul z _ hC, logDeriv_fun_mul z hp1_ne hp2_ne hd1 hd2]
  rw [logDeriv_tprod_one_sub_qPow_mul_exp hq hne1,
    logDeriv_tprod_one_sub_qPow_mul_exp hq hne2] at hlog
  have hsum1 : (∑' n : ℕ,
        -(2 * Complex.I * (qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z))) /
          (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z))) =
      (-2 * Complex.I) * ∑' m : ℕ, (qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) ^ (m + 1) /
        (1 - qParam τ ^ (m + 1)) := by
    rw [← tsum_qPow_mul_div_one_sub_eq hq hu1, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  have hsum2 : (∑' n : ℕ,
        -((-2 * Complex.I) *
            (qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z))) /
          (1 - qParam τ ^ n * qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z))) =
      (2 * Complex.I) * ∑' m : ℕ, (qPow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)) ^ (m + 1) /
        (1 - qParam τ ^ (m + 1)) := by
    rw [← tsum_qPow_mul_div_one_sub_eq hq hu2, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  rw [hsum1, hsum2] at hlog
  have hs1 := ((summable_exp_mul_div_one_sub_qParam hq hu1).mul_left (-2 * Complex.I)).hasSum
  have hs2 := ((summable_exp_mul_div_one_sub_qParam hq hu2).mul_left (2 * Complex.I)).hasSum
  rw [← (summable_exp_mul_div_one_sub_qParam hq hu1).tsum_mul_left,
    ← (summable_exp_mul_div_one_sub_qParam hq hu2).tsum_mul_left] at hlog
  rw [hlog]
  refine (hs1.add hs2).congr_fun fun m ↦ ?_
  have hqhalf : qPow τ (1 / 2) ^ (m + 1) = qPow τ ((m + 1 : ℂ) / 2) := by
    rw [qPow_pow]; congr 1; push_cast; ring
  have he1 : Complex.exp (2 * Complex.I * z) ^ (m + 1) =
      Complex.exp ((2 * (m + 1 : ℂ) * z) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he2 : Complex.exp (-2 * Complex.I * z) ^ (m + 1) =
      Complex.exp (-(2 * (m + 1 : ℂ) * z) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, mul_pow, hqhalf, he1, he2, Complex.sin]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Trigonometric Lambert series identity (Eq. (6.6)) in `tsum` form: for $\mathrm{Im}\,\tau > 0$
and $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau / 2$,
$\theta_4'(z \mid \tau) / \theta_4(z \mid \tau) =
4 \sum_{n=0}^\infty \frac{q^{(n+1)/2}}{1 - q^{n+1}} \sin(2(n+1)z)$. -/
theorem deriv_theta4_div_eq_tsum {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : |z.im| < Real.pi * τ.im / 2) :
    deriv (fun w ↦ theta4 w τ) z / theta4 z τ =
      4 * ∑' n : ℕ, qPow τ ((n + 1 : ℂ) / 2) / (1 - qParam τ ^ (n + 1)) *
        Complex.sin (2 * (n + 1 : ℂ) * z) := by
  rw [← (hasSum_logDeriv_theta4 hτ hz).tsum_eq, tsum_mul_left]

/-- Trigonometric Lambert series identity (Eq. (6.5)) in `HasSum` form: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, and $\sin z \ne 0$,
$\sum_{n=0}^\infty 4 \frac{q^{n+1}}{1 - q^{n+1}} \sin(2(n+1)z) =
\theta_1'(z \mid \tau) / \theta_1(z \mid \tau) - \cot z$. -/
theorem hasSum_logDeriv_theta1 {τ z : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hsin : Complex.sin z ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) * Complex.sin (2 * (n + 1 : ℂ) * z)))
      (deriv (fun w ↦ theta1 w τ) z / theta1 z τ - Complex.cos z / Complex.sin z) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hu1 : ‖qParam τ * Complex.exp (2 * Complex.I * z)‖ < 1 :=
    norm_qParam_mul_exp_lt_one hτ hz_im
  have hu2 : ‖qParam τ * Complex.exp (-2 * Complex.I * z)‖ < 1 :=
    norm_qParam_mul_exp_neg_lt_one hτ hz_im
  have hne1 : ∀ n : ℕ, 1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * z) ≠ 0 :=
    fun n ↦ sub_ne_zero.mpr <| by
      intro heq
      have hlt : ‖qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * z)‖ < 1 := by
        calc ‖qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * z)‖
            = ‖qParam τ‖ ^ n * ‖qParam τ * Complex.exp (2 * Complex.I * z)‖ := by
              rw [mul_assoc, norm_mul, norm_pow]
          _ ≤ 1 * ‖qParam τ * Complex.exp (2 * Complex.I * z)‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
          _ < 1 := by simpa using hu1
      rw [← heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
  have hne2 : ∀ n : ℕ, 1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * z) ≠ 0 :=
    fun n ↦ sub_ne_zero.mpr <| by
      intro heq
      have hlt : ‖qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * z)‖ < 1 := by
        calc ‖qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * z)‖
            = ‖qParam τ‖ ^ n * ‖qParam τ * Complex.exp (-2 * Complex.I * z)‖ := by
              rw [mul_assoc, norm_mul, norm_pow]
          _ ≤ 1 * ‖qParam τ * Complex.exp (-2 * Complex.I * z)‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
          _ < 1 := by simpa using hu2
      rw [← heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
  have ht1_fn : (fun w ↦ theta1 w τ) = fun w ↦
      2 * qPow τ (1 / 8) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
        (Complex.sin w *
          ((∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * w))) *
            (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * w))))) := by
    ext w
    rw [theta1_eq_tprod w hτ, QSeries.qPochhammerInf_self_eq_tprod hq]
    have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
      simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
    have hm2 : Multipliable fun n : ℕ ↦
        1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * w) :=
      TauCeti.multipliable_one_sub_pow_mul hq _
    have hm3 : Multipliable fun n : ℕ ↦
        1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * w) :=
      TauCeti.multipliable_one_sub_pow_mul hq _
    have hmul : (∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
          (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * w)) *
          (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * w))) =
        (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * w))) *
            (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * w)))) := by
      rw [← hm2.tprod_mul hm3, ← hm1.tprod_mul (hm2.mul hm3)]
      exact tprod_congr fun n ↦ by ring
    have hp1 : (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * w))) =
        ∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * w)) :=
      tprod_congr fun n ↦ by rw [pow_succ]
    have hp2 : (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * w))) =
        ∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * w)) :=
      tprod_congr fun n ↦ by rw [pow_succ]
    rw [hmul, hp1, hp2]
    ring
  have hd1 : DifferentiableAt ℂ
      (fun w ↦ ∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * w))) z := by
    have hdiff := (multipliableLocallyUniformlyOn_one_sub_qPow_mul_exp (qParam τ) (qParam τ)
      (2 * Complex.I) hq).hasProdLocallyUniformlyOn.differentiableOn (.of_forall fun s ↦ by
        simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop) isOpen_univ
    exact hdiff.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  have hd2 : DifferentiableAt ℂ
      (fun w ↦ ∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * w))) z := by
    have hdiff := (multipliableLocallyUniformlyOn_one_sub_qPow_mul_exp (qParam τ) (qParam τ)
      (-2 * Complex.I) hq).hasProdLocallyUniformlyOn.differentiableOn (.of_forall fun s ↦ by
        simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop) isOpen_univ
    exact hdiff.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  have hp1_ne : (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * z))) ≠
      0 := by
    have hmul : (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * z))) =
        TauCeti.qPochhammerInf (qParam τ * Complex.exp (2 * Complex.I * z)) (qParam τ) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by ring
    rw [hmul]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hu1
  have hp2_ne : (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * z))) ≠
      0 := by
    have hmul : (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * z))) =
        TauCeti.qPochhammerInf (qParam τ * Complex.exp (-2 * Complex.I * z)) (qParam τ) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by ring
    rw [hmul]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hu2
  have hC : 2 * qPow τ (1 / 8) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (qPow_ne_zero _ _))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hlog : deriv (fun w ↦ theta1 w τ) z / theta1 z τ - Complex.cos z / Complex.sin z =
      logDeriv (fun w ↦ ∏' n : ℕ,
        (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * w))) z +
      logDeriv (fun w ↦ ∏' n : ℕ,
        (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * w))) z := by
    have hld_eq : deriv (fun w ↦ theta1 w τ) z / theta1 z τ =
        logDeriv (fun w ↦ theta1 w τ) z := rfl
    have hprod_ne : (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * z))) *
        (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * z))) ≠ 0 :=
      mul_ne_zero hp1_ne hp2_ne
    have hsin_ld : logDeriv Complex.sin z = Complex.cos z / Complex.sin z := by
      rw [logDeriv_apply, Complex.deriv_sin]
    have hmul_ld := logDeriv_fun_mul (f := Complex.sin)
      (g := fun w ↦
        (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * w))) *
          (∏' n : ℕ, (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * w))))
      z hsin hprod_ne Complex.differentiableAt_sin (hd1.mul hd2)
    rw [hld_eq, ht1_fn, logDeriv_const_mul z _ hC, hmul_ld,
      logDeriv_fun_mul z hp1_ne hp2_ne hd1 hd2, hsin_ld]
    ring
  rw [logDeriv_tprod_one_sub_qPow_mul_exp hq hne1,
    logDeriv_tprod_one_sub_qPow_mul_exp hq hne2] at hlog
  have hsum1 : (∑' n : ℕ,
        -(2 * Complex.I * (qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * z))) /
          (1 - qParam τ ^ n * qParam τ * Complex.exp (2 * Complex.I * z))) =
      (-2 * Complex.I) * ∑' m : ℕ, (qParam τ * Complex.exp (2 * Complex.I * z)) ^ (m + 1) /
        (1 - qParam τ ^ (m + 1)) := by
    rw [← tsum_qPow_mul_div_one_sub_eq hq hu1, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  have hsum2 : (∑' n : ℕ,
        -((-2 * Complex.I) * (qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * z))) /
          (1 - qParam τ ^ n * qParam τ * Complex.exp (-2 * Complex.I * z))) =
      (2 * Complex.I) * ∑' m : ℕ, (qParam τ * Complex.exp (-2 * Complex.I * z)) ^ (m + 1) /
        (1 - qParam τ ^ (m + 1)) := by
    rw [← tsum_qPow_mul_div_one_sub_eq hq hu2, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  rw [hsum1, hsum2] at hlog
  have hs1 := ((summable_exp_mul_div_one_sub_qParam hq hu1).mul_left (-2 * Complex.I)).hasSum
  have hs2 := ((summable_exp_mul_div_one_sub_qParam hq hu2).mul_left (2 * Complex.I)).hasSum
  rw [← (summable_exp_mul_div_one_sub_qParam hq hu1).tsum_mul_left,
    ← (summable_exp_mul_div_one_sub_qParam hq hu2).tsum_mul_left] at hlog
  rw [hlog]
  refine (hs1.add hs2).congr_fun fun m ↦ ?_
  have he1 : Complex.exp (2 * Complex.I * z) ^ (m + 1) =
      Complex.exp ((2 * (m + 1 : ℂ) * z) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he2 : Complex.exp (-2 * Complex.I * z) ^ (m + 1) =
      Complex.exp (-(2 * (m + 1 : ℂ) * z) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, mul_pow, he1, he2, Complex.sin]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Trigonometric Lambert series identity (Eq. (6.5)) in `tsum` form: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, and $\sin z \ne 0$,
$\theta_1'(z \mid \tau) / \theta_1(z \mid \tau) =
\cot z + 4 \sum_{n=0}^\infty \frac{q^{n+1}}{1 - q^{n+1}} \sin(2(n+1)z)$. -/
theorem deriv_theta1_div_eq_cot_add_tsum {τ z : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hsin : Complex.sin z ≠ 0) :
    deriv (fun w ↦ theta1 w τ) z / theta1 z τ =
      Complex.cos z / Complex.sin z +
        4 * ∑' n : ℕ, qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * z) := by
  have hs := (hasSum_logDeriv_theta1 hτ hz_im hsin).tsum_eq
  rw [tsum_mul_left] at hs
  linear_combination -hs

/-- Section 6.4 difference corollary: for $\mathrm{Im}\,\tau > 0$, $|\mathrm{Im}\,z| <
\pi\,\mathrm{Im}\,\tau$, and $\sin z \ne 0$,
$\frac{\theta_1'(z \mid 2\tau)}{\theta_1(z \mid 2\tau)} -
\frac{\theta_4'(z \mid 2\tau)}{\theta_4(z \mid 2\tau)} =
\cot z - 4 \sum_{n=0}^\infty \frac{q^{n+1}}{1 + q^{n+1}} \sin(2(n+1)z)$. -/
theorem deriv_theta1_div_sub_deriv_theta4_div_two_mul {τ z : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hsin : Complex.sin z ≠ 0) :
    deriv (fun w ↦ theta1 w (2 * τ)) z / theta1 z (2 * τ) -
        deriv (fun w ↦ theta4 w (2 * τ)) z / theta4 z (2 * τ) =
      Complex.cos z / Complex.sin z -
        4 * ∑' n : ℕ, qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * z) := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have h2im1 : |z.im| < Real.pi * (2 * τ).im := by
    have h : (2 * τ).im = 2 * τ.im := by simp
    nlinarith [abs_nonneg z.im, Real.pi_pos]
  have h2im4 : |z.im| < Real.pi * (2 * τ).im / 2 := by
    have h : (2 * τ).im = 2 * τ.im := by simp
    nlinarith [Real.pi_pos]
  have hs1 := hasSum_logDeriv_theta1 h2τ h2im1 hsin
  have hs4 := hasSum_logDeriv_theta4 h2τ h2im4
  have hsub := hs1.sub hs4
  have hts := hsub.tsum_eq
  have hcongr : (∑' n : ℕ,
      (4 * (qParam (2 * τ) ^ (n + 1) / (1 - qParam (2 * τ) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * z)) -
        4 * (qPow (2 * τ) ((n + 1 : ℂ) / 2) / (1 - qParam (2 * τ) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * z)))) =
      -(4 * ∑' n : ℕ, qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1)) *
        Complex.sin (2 * (n + 1 : ℂ) * z)) := by
    rw [← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    have hq2 : qParam (2 * τ) ^ (n + 1) = (qParam τ ^ (n + 1)) ^ 2 := by
      rw [← qPow_natCast, qPow_mul_tau]
      have harg : 2 * (((n + 1 : ℕ) : ℂ)) = ((2 * (n + 1) : ℕ) : ℂ) := by push_cast; ring
      rw [harg, qPow_natCast, pow_mul]
      ring
    have hqh : qPow (2 * τ) ((n + 1 : ℂ) / 2) = qParam τ ^ (n + 1) := by
      rw [qPow_mul_tau, show 2 * ((n + 1 : ℂ) / 2) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
        qPow_natCast]
    have hne_sub : 1 - qParam τ ^ (n + 1) ≠ 0 := by
      have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
      have hlt : ‖qParam τ ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
      intro h
      have heq : qParam τ ^ (n + 1) = 1 := by linear_combination -h
      rw [heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hne_add : 1 + qParam τ ^ (n + 1) ≠ 0 := by
      have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
      have hlt : ‖-(qParam τ ^ (n + 1))‖ < 1 := by
        rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
      intro h
      have heq : 1 = -(qParam τ ^ (n + 1)) := eq_neg_of_add_eq_zero_left h
      rw [← heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [hq2, hqh]
    have h1 : 1 - (qParam τ ^ (n + 1)) ^ 2 =
        (1 - qParam τ ^ (n + 1)) * (1 + qParam τ ^ (n + 1)) := by ring
    rw [h1]
    field_simp [hne_sub, hne_add]
    ring
  rw [hts] at hcongr
  linear_combination hcongr


end Papers.arxiv_2012_01670
