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

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2012_01670.JacobiTheta

import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Quasi-Period Relations, Zero Loci, and Dedekind Eta Identities for Jacobi Theta Functions

This module formalizes the quasi-period and full integer lattice shift equations, half-period shift
relations, fundamental parallelogram, period lattice, zero-locus characterizations, lattice-point
derivatives, and Dedekind $\eta$-function evaluations at $z = 0$ for the four Jacobi theta
functions $\theta_1, \theta_2, \theta_3, \theta_4$ in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2012_01670.theta1_add_pi`, `Papers.arxiv_2012_01670.theta1_eq_neg_add_pi`,
  `Papers.arxiv_2012_01670.theta1_add_pi_mul_tau`,
  `Papers.arxiv_2012_01670.theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau` (and analogues for
  `theta2`, `theta3`, `theta4`), together with full lattice shift laws
  `theta1_add_int_mul_pi_add_int_mul_pi_tau`--`theta4_add_int_mul_pi_add_int_mul_pi_tau`.
- `Papers.arxiv_2012_01670.theta1_add_pi_div_two`,
  `Papers.arxiv_2012_01670.theta1_add_pi_mul_tau_div_two`,
  `Papers.arxiv_2012_01670.theta2_add_pi_mul_tau_div_two`,
  `Papers.arxiv_2012_01670.theta1_add_pi_add_pi_mul_tau_div_two`,
  `Papers.arxiv_2012_01670.theta3_add_pi_add_pi_mul_tau_div_two`, etc.: half-period shift
  identities among $\theta_1, \theta_2, \theta_3, \theta_4$, together with source-erratum
  counterexamples `Papers.arxiv_2012_01670.theta2_add_pi_mul_tau_div_two_ne_source_rhs` and
  `Papers.arxiv_2012_01670.theta3_add_pi_add_pi_mul_tau_div_two_ne_source_rhs` at $\tau = i,
  z = 0$.
- `Papers.arxiv_2012_01670.fundamentalParallelogram`, `Papers.arxiv_2012_01670.periodLattice`,
  `Papers.arxiv_2012_01670.piPeriodPair`, `Papers.arxiv_2012_01670.ModPeriodEquiv`: the
  fundamental parallelogram $\Pi$, period lattice $\Lambda = \mathbb{Z}\pi + \mathbb{Z}\pi\tau$,
  and congruence modulo $\Lambda$, with zero-locus characterizations `theta1_eq_zero_iff`--
  `theta4_eq_zero_iff` and `theta1_eq_zero_in_fundamentalParallelogram_iff`.
- `Papers.arxiv_2012_01670.eta_eq_qPow_mul_tprod`,
  `Papers.arxiv_2012_01670.deriv_theta1_zero_eq_tprod`,
  `Papers.arxiv_2012_01670.deriv_theta1_zero_eq_two_mul_eta_cube`,
  `Papers.arxiv_2012_01670.deriv_theta1_zero_ne_zero`,
  `Papers.arxiv_2012_01670.deriv_theta1_add_pi`,
  `Papers.arxiv_2012_01670.deriv_theta1_add_pi_mul_tau`,
  `Papers.arxiv_2012_01670.deriv_theta1_int_mul_pi_add_int_mul_pi_tau`,
  `Papers.arxiv_2012_01670.deriv_theta1_ne_zero_of_mem_periodLattice`,
  `Papers.arxiv_2012_01670.theta2_zero_eq_eta`--`Papers.arxiv_2012_01670.theta4_zero_eq_eta`,
  `Papers.arxiv_2012_01670.theta2_zero_mul_theta3_zero_mul_theta4_zero`: Dedekind $\eta$-function
  product identities, lattice-point derivatives and simple-zero nonvanishing of $\theta_1$, and
  $\theta_1'(0\mid\tau) = 2\eta(\tau)^3 = \theta_2(0\mid\tau)\theta_3(0\mid\tau)
  \theta_4(0\mid\tau)$.

## Source correspondence

- `main.tex`, Section 1:
  - Proposition (, lines 111--125): `theta1_eq_neg_add_pi`,
    `theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau`, `theta1_add_pi`, `theta1_add_pi_mul_tau` (and
    analogues for `theta2`, `theta3`, `theta4`, plus integer lattice shifts).
  - Proposition (, lines 127--133): `theta1_add_pi_div_two`,
    `theta1_add_pi_mul_tau_div_two`, `theta2_add_pi_mul_tau_div_two`,
    `theta1_add_pi_add_pi_mul_tau_div_two`, `theta3_add_pi_add_pi_mul_tau_div_two`, full half-period
    table, and counterexamples `theta2_add_pi_mul_tau_div_two_ne_source_rhs`,
    `theta3_add_pi_add_pi_mul_tau_div_two_ne_source_rhs`.
  - Equations and Definition (,
    lines 134--152): `fundamentalParallelogram`, `periodLattice`, `piPeriodPair`, `ModPeriodEquiv`,
    `theta1_eq_zero_iff`--`theta4_eq_zero_iff`, `theta1_eq_zero_in_fundamentalParallelogram_iff`.
  - Equations (, , lines 155--161): `eta_eq_qPow_mul_tprod`,
    `deriv_theta1_zero_eq_tprod`, `deriv_theta1_zero_eq_two_mul_eta_cube`,
    `deriv_theta1_zero_ne_zero`, lattice-point derivative shifts, and `theta2_zero_eq_eta`--
    `theta4_zero_eq_eta`.

## Formalization Notes

- In Proposition 1.4 (, lines 130--131 of `arXiv:2012.01670`), the second
  displayed equation prints $\theta_2(z + \pi\tau/2 \mid \tau) = i q^{-1/8} e^{-iz}
  \theta_4(z \mid \tau)$ instead of $\theta_1(z + \pi\tau/2 \mid \tau) = i q^{-1/8} e^{-iz}
  \theta_4(z \mid \tau)$ (whereas $\theta_2(z + \pi\tau/2 \mid \tau) = q^{-1/8} e^{-iz}
  \theta_3(z \mid \tau)$), and the third displayed equation prints
  $\theta_3(z + (\pi + \pi\tau)/2 \mid \tau) = q^{-1/8} e^{-iz} \theta_3(z \mid \tau)$ instead of
  $\theta_1(z + (\pi + \pi\tau)/2 \mid \tau) = q^{-1/8} e^{-iz} \theta_3(z \mid \tau)$ (whereas
  $\theta_3(z + (\pi + \pi\tau)/2 \mid \tau) = i q^{-1/8} e^{-iz} \theta_1(z \mid \tau)$). Both
  printed equations are refuted at $\tau = i, z = 0$ by
  `theta2_add_pi_mul_tau_div_two_ne_source_rhs` and
  `theta3_add_pi_add_pi_mul_tau_div_two_ne_source_rhs`, and the repaired identities are proved for
  both left-hand sides.
-/

public section

namespace Papers.arxiv_2012_01670

/-! ### 4. Quasi-Period Functional Equations -/

/-- Translation of $\theta_1$ by $\pi$: $\theta_1(z + \pi \mid \tau) = -\theta_1(z \mid \tau)$. -/
theorem theta1_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (z + Real.pi) τ = -theta1 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta1_eq_neg_jacobiOddTheta _ hτ, theta1_eq_neg_jacobiOddTheta z hτ,
    show (z + Real.pi) / Real.pi = z / Real.pi + 1 by field_simp [hpi],
    UpperHalfPlane.jacobiOddTheta_add_one]

/-- Symmetric form of $\pi$-quasi-periodicity of $\theta_1$:
$\theta_1(z \mid \tau) = -\theta_1(z + \pi \mid \tau)$. -/
theorem theta1_eq_neg_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 z τ = -theta1 (z + Real.pi) τ := by
  rw [theta1_add_pi z hτ, neg_neg]

/-- Translation of $\theta_1$ by $\pi\tau$:
$\theta_1(z + \pi\tau \mid \tau) = -q^{-1/2} e^{-2iz} \theta_1(z \mid \tau)$. -/
theorem theta1_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (z + Real.pi * τ) τ =
      -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * theta1 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta1_eq_neg_jacobiOddTheta _ hτ, theta1_eq_neg_jacobiOddTheta z hτ]
  have harg : (z + Real.pi * τ) / Real.pi = z / Real.pi + (⟨τ, hτ⟩ : UpperHalfPlane) := by
    change (z + Real.pi * τ) / Real.pi = z / Real.pi + τ
    field_simp [hpi]
  rw [harg, UpperHalfPlane.jacobiOddTheta_add_tau, UpperHalfPlane.coe_mk, qPow_def]
  have hexp : Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * (z / Real.pi)) =
      Complex.exp (2 * Real.pi * Complex.I * (-1 / 2) * τ) * Complex.exp (-2 * Complex.I * z) := by
    rw [← Complex.exp_add]
    congr 1
    linear_combination (-2 * Complex.I) * mul_div_cancel₀ z hpi
  rw [hexp]
  ring

private lemma qPow_half_mul_exp_cancel (z τ : ℂ) :
    (qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z)) *
      (qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z)) = 1 := by
  have hq : qPow τ (1 / 2) * qPow τ (-1 / 2) = 1 := by
    rw [← qPow_add, show (1 / 2 : ℂ) + (-1 / 2) = 0 by ring, qPow_zero]
  have he : Complex.exp (2 * Complex.I * z) * Complex.exp (-2 * Complex.I * z) = 1 := by
    rw [← Complex.exp_add, show 2 * Complex.I * z + (-2 * Complex.I * z) = 0 by ring,
      Complex.exp_zero]
  linear_combination Complex.exp (2 * Complex.I * z) * Complex.exp (-2 * Complex.I * z) * hq + he

/-- Symmetric form of $\pi\tau$-quasi-periodicity of $\theta_1$:
$\theta_1(z \mid \tau) = -q^{1/2} e^{2iz} \theta_1(z + \pi\tau \mid \tau)$. -/
theorem theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 z τ =
      -qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z) * theta1 (z + Real.pi * τ) τ := by
  rw [theta1_add_pi_mul_tau z hτ]
  linear_combination -theta1 z τ * qPow_half_mul_exp_cancel z τ

/-- Translation of $\theta_2$ by $\pi$: $\theta_2(z + \pi \mid \tau) = -\theta_2(z \mid \tau)$. -/
theorem theta2_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (z + Real.pi) τ = -theta2 z τ := by
  rw [← theta1_add_pi_div_two_all, ← theta1_add_pi_div_two_all,
    show z + Real.pi + Real.pi / 2 = (z + Real.pi / 2) + Real.pi by ring, theta1_add_pi _ hτ]

/-- Symmetric form of $\pi$-quasi-periodicity of $\theta_2$:
$\theta_2(z \mid \tau) = -\theta_2(z + \pi \mid \tau)$. -/
theorem theta2_eq_neg_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 z τ = -theta2 (z + Real.pi) τ := by
  rw [theta2_add_pi z hτ, neg_neg]

/-- Translation of $\theta_2$ by $\pi\tau$:
$\theta_2(z + \pi\tau \mid \tau) = q^{-1/2} e^{-2iz} \theta_2(z \mid \tau)$. -/
theorem theta2_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (z + Real.pi * τ) τ =
      qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * theta2 z τ := by
  rw [← theta1_add_pi_div_two_all, ← theta1_add_pi_div_two_all,
    show z + Real.pi * τ + Real.pi / 2 = (z + Real.pi / 2) + Real.pi * τ by ring,
    theta1_add_pi_mul_tau _ hτ]
  have he : Complex.exp (-2 * Complex.I * (z + Real.pi / 2)) =
      -Complex.exp (-2 * Complex.I * z) := by
    rw [show -2 * Complex.I * (z + Real.pi / 2) =
        -2 * Complex.I * z - Real.pi * Complex.I by ring,
      sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
  rw [he]; ring

/-- Symmetric form of $\pi\tau$-quasi-periodicity of $\theta_2$:
$\theta_2(z \mid \tau) = q^{1/2} e^{2iz} \theta_2(z + \pi\tau \mid \tau)$. -/
theorem theta2_eq_qPow_mul_exp_mul_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 z τ =
      qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z) * theta2 (z + Real.pi * τ) τ := by
  rw [theta2_add_pi_mul_tau z hτ]
  linear_combination -theta2 z τ * qPow_half_mul_exp_cancel z τ

/-- Periodicity of $\theta_3$ under translation by $\pi$:
$\theta_3(z + \pi \mid \tau) = \theta_3(z \mid \tau)$. -/
theorem theta3_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z + Real.pi) τ = theta3 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta3_eq_jacobiTheta₂ _ hτ, theta3_eq_jacobiTheta₂ z hτ,
    show (z + Real.pi) / Real.pi = z / Real.pi + 1 by field_simp [hpi], jacobiTheta₂_add_left]

/-- Symmetric form of $\pi$-periodicity of $\theta_3$:
$\theta_3(z \mid \tau) = \theta_3(z + \pi \mid \tau)$. -/
theorem theta3_eq_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 z τ = theta3 (z + Real.pi) τ :=
  (theta3_add_pi z hτ).symm

/-- Translation of $\theta_3$ by $\pi\tau$:
$\theta_3(z + \pi\tau \mid \tau) = q^{-1/2} e^{-2iz} \theta_3(z \mid \tau)$. -/
theorem theta3_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z + Real.pi * τ) τ =
      qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * theta3 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta3_eq_jacobiTheta₂ _ hτ, theta3_eq_jacobiTheta₂ z hτ,
    show (z + Real.pi * τ) / Real.pi = z / Real.pi + τ by field_simp [hpi],
    jacobiTheta₂_add_left', qPow_def, ← Complex.exp_add]
  congr 2
  linear_combination (-2 * Complex.I) * mul_div_cancel₀ z hpi

/-- Symmetric form of $\pi\tau$-quasi-periodicity of $\theta_3$:
$\theta_3(z \mid \tau) = q^{1/2} e^{2iz} \theta_3(z + \pi\tau \mid \tau)$. -/
theorem theta3_eq_qPow_mul_exp_mul_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 z τ =
      qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z) * theta3 (z + Real.pi * τ) τ := by
  rw [theta3_add_pi_mul_tau z hτ]
  linear_combination -theta3 z τ * qPow_half_mul_exp_cancel z τ

/-- Periodicity of $\theta_4$ under translation by $\pi$:
$\theta_4(z + \pi \mid \tau) = \theta_4(z \mid \tau)$. -/
theorem theta4_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (z + Real.pi) τ = theta4 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta4_eq_jacobiTheta₂ _ hτ, theta4_eq_jacobiTheta₂ z hτ,
    show (z + Real.pi) / Real.pi + 1 / 2 = (z / Real.pi + 1 / 2) + 1 by field_simp [hpi]; ring,
    jacobiTheta₂_add_left]

/-- Symmetric form of $\pi$-periodicity of $\theta_4$:
$\theta_4(z \mid \tau) = \theta_4(z + \pi \mid \tau)$. -/
theorem theta4_eq_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 z τ = theta4 (z + Real.pi) τ :=
  (theta4_add_pi z hτ).symm

/-- Translation of $\theta_4$ by $\pi\tau$:
$\theta_4(z + \pi\tau \mid \tau) = -q^{-1/2} e^{-2iz} \theta_4(z \mid \tau)$. -/
theorem theta4_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (z + Real.pi * τ) τ =
      -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * theta4 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta4_eq_jacobiTheta₂ _ hτ, theta4_eq_jacobiTheta₂ z hτ,
    show (z + Real.pi * τ) / Real.pi + 1 / 2 = (z / Real.pi + 1 / 2) + τ by
      field_simp [hpi]; ring,
    jacobiTheta₂_add_left', qPow_def]
  have hexp : Complex.exp (-Real.pi * Complex.I * (τ + 2 * (z / Real.pi + 1 / 2))) =
      -Complex.exp (2 * Real.pi * Complex.I * (-1 / 2) * τ) * Complex.exp (-2 * Complex.I * z) := by
    have hrew : -Real.pi * Complex.I * (τ + 2 * (z / Real.pi + 1 / 2)) =
        -(Real.pi * Complex.I) +
          (2 * Real.pi * Complex.I * (-1 / 2) * τ + (-2 * Complex.I * z)) := by
      linear_combination (-2 * Complex.I) * mul_div_cancel₀ z hpi
    rw [hrew, Complex.exp_add, Complex.exp_add, Complex.exp_neg_pi_mul_I]; ring
  rw [hexp]

/-- Symmetric form of $\pi\tau$-quasi-periodicity of $\theta_4$:
$\theta_4(z \mid \tau) = -q^{1/2} e^{2iz} \theta_4(z + \pi\tau \mid \tau)$. -/
theorem theta4_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 z τ =
      -qPow τ (1 / 2) * Complex.exp (2 * Complex.I * z) * theta4 (z + Real.pi * τ) τ := by
  rw [theta4_add_pi_mul_tau z hτ]
  linear_combination -theta4 z τ * qPow_half_mul_exp_cancel z τ

private lemma exp_neg_int_mul_pi_I (n : ℤ) :
    Complex.exp (-(n : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ n := by
  rw [show -(n : ℂ) * (Real.pi * Complex.I) = (n : ℂ) * (-(Real.pi * Complex.I)) by ring,
    Complex.exp_int_mul, Complex.exp_neg_pi_mul_I]

/-- Full integer lattice shift law for $\theta_1$: for $m, n \in \mathbb{Z}$ and
$\mathrm{Im}\,\tau > 0$,
$\theta_1(z + m\pi + n\pi\tau \mid \tau) = (-1)^{m+n} q^{-n^2/2} e^{-2inz} \theta_1(z \mid \tau)$.
-/
theorem theta1_add_int_mul_pi_add_int_mul_pi_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    theta1 (z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) τ =
      (-1 : ℂ) ^ (m + n) * qPow τ (-(n : ℂ) ^ 2 / 2) *
        Complex.exp (-2 * (n : ℂ) * Complex.I * z) * theta1 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta1_eq_neg_jacobiOddTheta _ hτ, theta1_eq_neg_jacobiOddTheta z hτ]
  have harg : (z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) / Real.pi =
      z / Real.pi + (n : ℂ) * ((⟨τ, hτ⟩ : UpperHalfPlane) : ℂ) + (m : ℂ) := by
    rw [UpperHalfPlane.coe_mk]
    field_simp [hpi]
    ring
  rw [harg, UpperHalfPlane.jacobiOddTheta_add_int_mul_tau_add_int, UpperHalfPlane.coe_mk,
    add_comm n m, qPow_def]
  have hexp : Complex.exp (-Real.pi * Complex.I * (n : ℂ) ^ 2 * τ -
        2 * Real.pi * Complex.I * (n : ℂ) * (z / Real.pi)) =
      Complex.exp (2 * Real.pi * Complex.I * (-(n : ℂ) ^ 2 / 2) * τ) *
        Complex.exp (-2 * (n : ℂ) * Complex.I * z) := by
    rw [← Complex.exp_add]
    congr 1
    linear_combination (-2 * (n : ℂ) * Complex.I) * mul_div_cancel₀ z hpi
  rw [hexp]
  ring

/-- Full integer lattice shift law for $\theta_2$: for $m, n \in \mathbb{Z}$ and
$\mathrm{Im}\,\tau > 0$,
$\theta_2(z + m\pi + n\pi\tau \mid \tau) = (-1)^m q^{-n^2/2} e^{-2inz} \theta_2(z \mid \tau)$. -/
theorem theta2_add_int_mul_pi_add_int_mul_pi_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    theta2 (z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) τ =
      (-1 : ℂ) ^ m * qPow τ (-(n : ℂ) ^ 2 / 2) *
        Complex.exp (-2 * (n : ℂ) * Complex.I * z) * theta2 z τ := by
  rw [← theta1_add_pi_div_two_all, ← theta1_add_pi_div_two_all z τ,
    show z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ + Real.pi / 2 =
      (z + Real.pi / 2) + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ by ring,
    theta1_add_int_mul_pi_add_int_mul_pi_tau _ hτ m n]
  have he : Complex.exp (-2 * (n : ℂ) * Complex.I * (z + Real.pi / 2)) =
      Complex.exp (-2 * (n : ℂ) * Complex.I * z) * (-1 : ℂ) ^ n := by
    rw [show -2 * (n : ℂ) * Complex.I * (z + Real.pi / 2) =
        -2 * (n : ℂ) * Complex.I * z + (-(n : ℂ) * (Real.pi * Complex.I)) by ring,
      Complex.exp_add, exp_neg_int_mul_pi_I]
  have hsign : (-1 : ℂ) ^ (m + n) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ m := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show m + n + n = m + 2 * n by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, mul_one]
  rw [he]
  linear_combination qPow τ (-(n : ℂ) ^ 2 / 2) *
    Complex.exp (-2 * (n : ℂ) * Complex.I * z) * theta1 (z + Real.pi / 2) τ * hsign

/-- Full integer lattice shift law for $\theta_3$: for $m, n \in \mathbb{Z}$ and
$\mathrm{Im}\,\tau > 0$,
$\theta_3(z + m\pi + n\pi\tau \mid \tau) = q^{-n^2/2} e^{-2inz} \theta_3(z \mid \tau)$. -/
theorem theta3_add_int_mul_pi_add_int_mul_pi_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    theta3 (z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) τ =
      qPow τ (-(n : ℂ) ^ 2 / 2) * Complex.exp (-2 * (n : ℂ) * Complex.I * z) * theta3 z τ := by
  have hper_pi : Function.Periodic (fun w ↦ theta3 w τ) Real.pi := fun w ↦ theta3_add_pi w hτ
  have h1 : theta3 (z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) τ =
      theta3 (z + (n : ℂ) * Real.pi * τ) τ := by
    have h' := hper_pi.int_mul m (z + (n : ℂ) * Real.pi * τ)
    simpa [show z + (n : ℂ) * Real.pi * τ + (m : ℂ) * Real.pi =
      z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ by ring] using h'
  rw [h1]
  clear h1
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hadd : z + (((k : ℤ) + 1 : ℤ) : ℂ) * Real.pi * τ =
        (z + ((k : ℤ) : ℂ) * Real.pi * τ) + Real.pi * τ := by push_cast; ring
    rw [hadd, theta3_add_pi_mul_tau _ hτ, ih]
    have hcomb : qPow τ (-1 / 2) *
          Complex.exp (-2 * Complex.I * (z + ((k : ℤ) : ℂ) * Real.pi * τ)) *
          (qPow τ (-((k : ℤ) : ℂ) ^ 2 / 2) *
            Complex.exp (-2 * ((k : ℤ) : ℂ) * Complex.I * z)) =
        qPow τ (-(((k : ℤ) + 1 : ℤ) : ℂ) ^ 2 / 2) *
          Complex.exp (-2 * (((k : ℤ) + 1 : ℤ) : ℂ) * Complex.I * z) := by
      simp only [qPow_def, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination theta3 z τ * hcomb
  | pred k ih =>
    set n' : ℤ := -(k : ℤ) - 1
    have hn1 : n' + 1 = -(k : ℤ) := by grind
    have hstep := theta3_add_pi_mul_tau (z + (n' : ℂ) * Real.pi * τ) hτ
    have hadd : z + (n' : ℂ) * Real.pi * τ + Real.pi * τ =
        z + ((-(k : ℤ) : ℤ) : ℂ) * Real.pi * τ := by rw [← hn1]; push_cast; ring
    rw [hadd, ih] at hstep
    have hcomb : qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * (z + (n' : ℂ) * Real.pi * τ)) *
          (qPow τ (-(n' : ℂ) ^ 2 / 2) * Complex.exp (-2 * (n' : ℂ) * Complex.I * z)) =
        qPow τ (-((-(k : ℤ) : ℤ) : ℂ) ^ 2 / 2) *
          Complex.exp (-2 * ((-(k : ℤ) : ℤ) : ℂ) * Complex.I * z) := by
      rw [← hn1]; simp only [qPow_def, ← Complex.exp_add]; congr 1; push_cast; ring
    have hne : qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * (z + (n' : ℂ) * Real.pi * τ)) ≠
        0 := mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _)
    apply mul_left_cancel₀ hne
    linear_combination -hstep - theta3 z τ * hcomb

/-- Full integer lattice shift law for $\theta_4$: for $m, n \in \mathbb{Z}$ and
$\mathrm{Im}\,\tau > 0$,
$\theta_4(z + m\pi + n\pi\tau \mid \tau) = (-1)^n q^{-n^2/2} e^{-2inz} \theta_4(z \mid \tau)$. -/
theorem theta4_add_int_mul_pi_add_int_mul_pi_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    theta4 (z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) τ =
      (-1 : ℂ) ^ n * qPow τ (-(n : ℂ) ^ 2 / 2) *
        Complex.exp (-2 * (n : ℂ) * Complex.I * z) * theta4 z τ := by
  have hshift : ∀ w : ℂ, theta4 w τ = theta3 (w + Real.pi / 2) τ := by
    intro w
    rw [theta4_eq_jacobiTheta₂ w hτ, theta3_eq_jacobiTheta₂ _ hτ]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hshift, hshift z,
    show z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ + Real.pi / 2 =
      (z + Real.pi / 2) + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ by ring,
    theta3_add_int_mul_pi_add_int_mul_pi_tau _ hτ m n]
  have he : Complex.exp (-2 * (n : ℂ) * Complex.I * (z + Real.pi / 2)) =
      Complex.exp (-2 * (n : ℂ) * Complex.I * z) * (-1 : ℂ) ^ n := by
    rw [show -2 * (n : ℂ) * Complex.I * (z + Real.pi / 2) =
        -2 * (n : ℂ) * Complex.I * z + (-(n : ℂ) * (Real.pi * Complex.I)) by ring,
      Complex.exp_add, exp_neg_int_mul_pi_I]
  rw [he]
  ring

/-! ### 5. Half-Period Relations and Source Erratum Counterexamples -/

/-- Half-period shift $\theta_1(z + \pi/2 \mid \tau) = \theta_2(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta1_add_pi_div_two (z : ℂ) {τ : ℂ} (_hτ : 0 < τ.im) :
    theta1 (z + Real.pi / 2) τ = theta2 z τ :=
  theta1_add_pi_div_two_all z τ

/-- Half-period shift $\theta_1(z - \pi/2 \mid \tau) = -\theta_2(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta1_sub_pi_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (z - Real.pi / 2) τ = -theta2 z τ := by
  have h := theta1_add_pi (z - Real.pi / 2) hτ
  rw [show z - Real.pi / 2 + Real.pi = z + Real.pi / 2 by ring, theta1_add_pi_div_two_all] at h
  linear_combination h

/-- Half-period shift $\theta_2(z + \pi/2 \mid \tau) = -\theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta2_add_pi_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (z + Real.pi / 2) τ = -theta1 z τ := by
  rw [← theta1_add_pi_div_two_all, show z + Real.pi / 2 + Real.pi / 2 = z + Real.pi by ring,
    theta1_add_pi z hτ]

/-- Half-period shift $\theta_2(z - \pi/2 \mid \tau) = \theta_1(z \mid \tau)$. -/
theorem theta2_sub_pi_div_two (z : ℂ) {τ : ℂ} (_hτ : 0 < τ.im) :
    theta2 (z - Real.pi / 2) τ = theta1 z τ := by
  simpa [sub_add_cancel] using (theta1_add_pi_div_two_all (z - Real.pi / 2) τ).symm

/-- Half-period shift $\theta_3(z + \pi/2 \mid \tau) = \theta_4(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta3_add_pi_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z + Real.pi / 2) τ = theta4 z τ := by
  rw [theta3_eq_jacobiTheta₂ _ hτ, theta4_eq_jacobiTheta₂ z hτ]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Half-period shift $\theta_3(z - \pi/2 \mid \tau) = \theta_4(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta3_sub_pi_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z - Real.pi / 2) τ = theta4 z τ := by
  rw [← theta3_add_pi (z - Real.pi / 2) hτ,
    show z - Real.pi / 2 + Real.pi = z + Real.pi / 2 by ring, theta3_add_pi_div_two z hτ]

/-- Half-period shift $\theta_4(z + \pi/2 \mid \tau) = \theta_3(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta4_add_pi_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (z + Real.pi / 2) τ = theta3 z τ := by
  rw [← theta3_add_pi_div_two _ hτ, show z + Real.pi / 2 + Real.pi / 2 = z + Real.pi by ring,
    theta3_add_pi z hτ]

/-- Half-period shift $\theta_4(z - \pi/2 \mid \tau) = \theta_3(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta4_sub_pi_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (z - Real.pi / 2) τ = theta3 z τ := by
  simpa [sub_add_cancel] using (theta3_add_pi_div_two (z - Real.pi / 2) hτ).symm

/-- Half-period shift $\theta_1(z + \pi\tau/2 \mid \tau) = i q^{-1/8} e^{-iz} \theta_4(z \mid \tau)$
for $\mathrm{Im}\,\tau > 0$. -/
theorem theta1_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (z + Real.pi * τ / 2) τ =
      Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta4 z τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta1_eq_neg_jacobiOddTheta _ hτ, UpperHalfPlane.jacobiOddTheta_def, UpperHalfPlane.coe_mk,
    theta4_eq_jacobiTheta₂ z hτ]
  have harg : (z + Real.pi * τ / 2) / Real.pi + (1 + τ) / 2 = (z / Real.pi + 1 / 2) + τ := by
    field_simp [hpi]; ring
  rw [harg, jacobiTheta₂_add_left', qPow_def]
  have hexp : -Complex.exp (Real.pi * Complex.I * τ / 4 +
        Real.pi * Complex.I * ((z + Real.pi * τ / 2) / Real.pi + 1 / 2)) *
      Complex.exp (-Real.pi * Complex.I * (τ + 2 * (z / Real.pi + 1 / 2))) =
      Complex.I * Complex.exp (2 * Real.pi * Complex.I * (-1 / 8) * τ) *
        Complex.exp (-Complex.I * z) := by
    rw [neg_mul, ← Complex.exp_add]
    have hrew : Real.pi * Complex.I * τ / 4 +
        Real.pi * Complex.I * ((z + Real.pi * τ / 2) / Real.pi + 1 / 2) +
        (-Real.pi * Complex.I * (τ + 2 * (z / Real.pi + 1 / 2))) =
        -(Real.pi / 2 * Complex.I) +
          (2 * Real.pi * Complex.I * (-1 / 8) * τ + (-Complex.I * z)) := by
      field_simp [hpi]; ring
    rw [hrew, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
    ring
  linear_combination jacobiTheta₂ (z / Real.pi + 1 / 2) τ * hexp

/-- Half-period shift
$\theta_1(z - \pi\tau/2 \mid \tau) = -i q^{-1/8} e^{iz} \theta_4(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta1_sub_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (z - Real.pi * τ / 2) τ =
      -Complex.I * qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta4 z τ := by
  have h := theta1_add_pi_mul_tau_div_two (-z) hτ
  rw [show -z + Real.pi * τ / 2 = -(z - Real.pi * τ / 2) by ring, theta1_neg, theta4_neg,
    show -Complex.I * -z = Complex.I * z by ring] at h
  linear_combination -h

/-- Half-period shift $\theta_2(z + \pi\tau/2 \mid \tau) = q^{-1/8} e^{-iz} \theta_3(z \mid \tau)$
for $\mathrm{Im}\,\tau > 0$. -/
theorem theta2_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (z + Real.pi * τ / 2) τ =
      qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta3 z τ := by
  rw [← theta1_add_pi_div_two_all,
    show z + Real.pi * τ / 2 + Real.pi / 2 = (z + Real.pi / 2) + Real.pi * τ / 2 by ring,
    theta1_add_pi_mul_tau_div_two _ hτ, theta4_add_pi_div_two z hτ]
  have he : Complex.exp (-Complex.I * (z + Real.pi / 2)) =
      -Complex.I * Complex.exp (-Complex.I * z) := by
    rw [show -Complex.I * (z + Real.pi / 2) =
        -(Real.pi / 2 * Complex.I) + (-Complex.I * z) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [he]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Half-period shift $\theta_2(z - \pi\tau/2 \mid \tau) = q^{-1/8} e^{iz} \theta_3(z \mid \tau)$
for $\mathrm{Im}\,\tau > 0$. -/
theorem theta2_sub_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (z - Real.pi * τ / 2) τ =
      qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta3 z τ := by
  have h := theta2_add_pi_mul_tau_div_two (-z) hτ
  rw [show -z + Real.pi * τ / 2 = -(z - Real.pi * τ / 2) by ring, theta2_neg, theta3_neg,
    show -Complex.I * -z = Complex.I * z by ring] at h
  exact h

/-- Half-period shift $\theta_3(z + \pi\tau/2 \mid \tau) = q^{-1/8} e^{-iz} \theta_2(z \mid \tau)$
for $\mathrm{Im}\,\tau > 0$. -/
theorem theta3_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z + Real.pi * τ / 2) τ =
      qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta2 z τ := by
  have h := theta2_sub_pi_mul_tau_div_two (z + Real.pi * τ / 2) hτ
  rw [show z + Real.pi * τ / 2 - Real.pi * τ / 2 = z by ring] at h
  have h1 : Complex.exp (-Complex.I * z) *
      (qPow τ (-1 / 8) * Complex.exp (Complex.I * (z + Real.pi * τ / 2))) =
      qPow τ (1 / 8) := by
    simp only [qPow_def, ← Complex.exp_add]
    congr 1
    ring
  have h2 : qPow τ (-1 / 8) * qPow τ (1 / 8) = 1 := by
    rw [← qPow_add, show (-1 / 8 : ℂ) + 1 / 8 = 0 by ring, qPow_zero]
  calc theta3 (z + Real.pi * τ / 2) τ
      = (qPow τ (-1 / 8) * qPow τ (1 / 8)) * theta3 (z + Real.pi * τ / 2) τ := by rw [h2, one_mul]
    _ = qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) *
          (qPow τ (-1 / 8) * Complex.exp (Complex.I * (z + Real.pi * τ / 2)) *
            theta3 (z + Real.pi * τ / 2) τ) := by rw [← h1]; ring
    _ = qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta2 z τ := by rw [← h]

/-- Half-period shift $\theta_3(z - \pi\tau/2 \mid \tau) = q^{-1/8} e^{iz} \theta_2(z \mid \tau)$
for $\mathrm{Im}\,\tau > 0$. -/
theorem theta3_sub_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z - Real.pi * τ / 2) τ =
      qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta2 z τ := by
  have h := theta3_add_pi_mul_tau_div_two (-z) hτ
  rw [show -z + Real.pi * τ / 2 = -(z - Real.pi * τ / 2) by ring, theta3_neg, theta2_neg,
    show -Complex.I * -z = Complex.I * z by ring] at h
  exact h

/-- Half-period shift
$\theta_4(z + \pi\tau/2 \mid \tau) = i q^{-1/8} e^{-iz} \theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta4_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (z + Real.pi * τ / 2) τ =
      Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta1 z τ := by
  rw [← theta3_add_pi_div_two _ hτ,
    show z + Real.pi * τ / 2 + Real.pi / 2 = (z + Real.pi / 2) + Real.pi * τ / 2 by ring,
    theta3_add_pi_mul_tau_div_two _ hτ, theta2_add_pi_div_two z hτ]
  have he : Complex.exp (-Complex.I * (z + Real.pi / 2)) =
      -Complex.I * Complex.exp (-Complex.I * z) := by
    rw [show -Complex.I * (z + Real.pi / 2) =
        -(Real.pi / 2 * Complex.I) + (-Complex.I * z) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [he]
  ring

/-- Half-period shift
$\theta_4(z - \pi\tau/2 \mid \tau) = -i q^{-1/8} e^{iz} \theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta4_sub_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (z - Real.pi * τ / 2) τ =
      -Complex.I * qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta1 z τ := by
  have h := theta4_add_pi_mul_tau_div_two (-z) hτ
  rw [show -z + Real.pi * τ / 2 = -(z - Real.pi * τ / 2) by ring, theta4_neg, theta1_neg,
    show -Complex.I * -z = Complex.I * z by ring] at h
  linear_combination h

/-- Half-period shift
$\theta_1(z + (\pi + \pi\tau)/2 \mid \tau) = q^{-1/8} e^{-iz} \theta_3(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta1_add_pi_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (z + (Real.pi + Real.pi * τ) / 2) τ =
      qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta3 z τ := by
  rw [show z + (Real.pi + Real.pi * τ) / 2 = (z + Real.pi * τ / 2) + Real.pi / 2 by ring,
    theta1_add_pi_div_two_all, theta2_add_pi_mul_tau_div_two z hτ]

/-- Half-period shift
$\theta_1(z - (\pi + \pi\tau)/2 \mid \tau) = -q^{-1/8} e^{iz} \theta_3(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta1_sub_pi_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (z - (Real.pi + Real.pi * τ) / 2) τ =
      -qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta3 z τ := by
  have h := theta1_add_pi_add_pi_mul_tau_div_two (-z) hτ
  rw [show -z + (Real.pi + Real.pi * τ) / 2 = -(z - (Real.pi + Real.pi * τ) / 2) by ring,
    theta1_neg, theta3_neg, show -Complex.I * -z = Complex.I * z by ring] at h
  linear_combination -h

/-- Half-period shift
$\theta_2(z + (\pi + \pi\tau)/2 \mid \tau) = -i q^{-1/8} e^{-iz} \theta_4(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta2_add_pi_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (z + (Real.pi + Real.pi * τ) / 2) τ =
      -Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta4 z τ := by
  rw [show z + (Real.pi + Real.pi * τ) / 2 = (z + Real.pi * τ / 2) + Real.pi / 2 by ring,
    theta2_add_pi_div_two _ hτ, theta1_add_pi_mul_tau_div_two z hτ]
  ring

/-- Half-period shift
$\theta_2(z - (\pi + \pi\tau)/2 \mid \tau) = -i q^{-1/8} e^{iz} \theta_4(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta2_sub_pi_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (z - (Real.pi + Real.pi * τ) / 2) τ =
      -Complex.I * qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta4 z τ := by
  have h := theta2_add_pi_add_pi_mul_tau_div_two (-z) hτ
  rw [show -z + (Real.pi + Real.pi * τ) / 2 = -(z - (Real.pi + Real.pi * τ) / 2) by ring,
    theta2_neg, theta4_neg, show -Complex.I * -z = Complex.I * z by ring] at h
  exact h

/-- Half-period shift
$\theta_3(z + (\pi + \pi\tau)/2 \mid \tau) = i q^{-1/8} e^{-iz} \theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta3_add_pi_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z + (Real.pi + Real.pi * τ) / 2) τ =
      Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta1 z τ := by
  rw [show z + (Real.pi + Real.pi * τ) / 2 = (z + Real.pi * τ / 2) + Real.pi / 2 by ring,
    theta3_add_pi_div_two _ hτ, theta4_add_pi_mul_tau_div_two z hτ]

/-- Half-period shift
$\theta_3(z - (\pi + \pi\tau)/2 \mid \tau) = -i q^{-1/8} e^{iz} \theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta3_sub_pi_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z - (Real.pi + Real.pi * τ) / 2) τ =
      -Complex.I * qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta1 z τ := by
  have h := theta3_add_pi_add_pi_mul_tau_div_two (-z) hτ
  rw [show -z + (Real.pi + Real.pi * τ) / 2 = -(z - (Real.pi + Real.pi * τ) / 2) by ring,
    theta3_neg, theta1_neg, show -Complex.I * -z = Complex.I * z by ring] at h
  linear_combination h

/-- Half-period shift
$\theta_4(z + (\pi + \pi\tau)/2 \mid \tau) = q^{-1/8} e^{-iz} \theta_2(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta4_add_pi_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (z + (Real.pi + Real.pi * τ) / 2) τ =
      qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) * theta2 z τ := by
  rw [show z + (Real.pi + Real.pi * τ) / 2 = (z + Real.pi * τ / 2) + Real.pi / 2 by ring,
    theta4_add_pi_div_two _ hτ, theta3_add_pi_mul_tau_div_two z hτ]

/-- Half-period shift
$\theta_4(z - (\pi + \pi\tau)/2 \mid \tau) = q^{-1/8} e^{iz} \theta_2(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem theta4_sub_pi_add_pi_mul_tau_div_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (z - (Real.pi + Real.pi * τ) / 2) τ =
      qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta2 z τ := by
  have h := theta4_add_pi_add_pi_mul_tau_div_two (-z) hτ
  rw [show -z + (Real.pi + Real.pi * τ) / 2 = -(z - (Real.pi + Real.pi * τ) / 2) by ring,
    theta4_neg, theta2_neg, show -Complex.I * -z = Complex.I * z by ring] at h
  exact h

/-- At $z = 0$ and $\mathrm{Im}\,\tau > 0$, $\theta_3(0 \mid \tau) \neq 0$. -/
theorem theta3_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta3 0 τ ≠ 0 := by
  rw [theta3_eq_jacobiTheta₂ 0 hτ, zero_div]
  exact jacobiTheta₂_zero_ne_zero hτ

/-- At $z = 0$ and $\mathrm{Im}\,\tau > 0$, $\theta_2(0 \mid \tau) \neq 0$. -/
theorem theta2_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta2 0 τ ≠ 0 := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  rw [theta2_eq_qPochhammerInf 0 hτ]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (qPow_ne_zero _ _)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)) ?_)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq))
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hq (by norm_num) (by norm_num)

/-- At $z = 0$ and $\mathrm{Im}\,\tau > 0$, $\theta_4(0 \mid \tau) \neq 0$. -/
theorem theta4_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta4 0 τ ≠ 0 := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq2 : ‖qPow τ (1 / 2)‖ < 1 := by
    simpa using norm_qPow_ofReal_lt_one hτ (by norm_num : (0 : ℝ) < 1 / 2)
  rw [theta4_eq_qPochhammerInf 0 hτ]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  exact mul_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2)

/-- Counterexample at $\tau = i, z = 0$ showing that $\theta_2(z + \pi\tau/2 \mid \tau)$ does not
equal $i q^{-1/8} e^{-iz} \theta_4(z \mid \tau)$. -/
theorem theta2_add_pi_mul_tau_div_two_ne_source_rhs :
    0 < Complex.I.im ∧
      theta2 (0 + Real.pi * Complex.I / 2) Complex.I ≠
        Complex.I * qPow Complex.I (-1 / 8) * Complex.exp (-Complex.I * 0) *
          theta4 0 Complex.I := by
  have hI : 0 < Complex.I.im := by simp
  refine ⟨hI, ?_⟩
  rw [theta2_add_pi_mul_tau_div_two 0 hI]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  intro heq
  have hq0 : qPow Complex.I (-1 / 8) ≠ 0 := qPow_ne_zero _ _
  have hrel : theta3 0 Complex.I = Complex.I * theta4 0 Complex.I := by
    apply mul_left_cancel₀ hq0
    linear_combination heq
  have hreal3 : (theta3 0 Complex.I).im = 0 := by
    rw [theta3_eq_jacobiTheta₂ 0 hI, zero_div, ← Complex.conj_eq_iff_im, jacobiTheta₂_conj]
    simp
  have hreal4 : (theta4 0 Complex.I).im = 0 := by
    rw [theta4_eq_jacobiTheta₂ 0 hI, zero_div, zero_add, ← Complex.conj_eq_iff_im,
      jacobiTheta₂_conj]
    simp [map_ofNat]
  have him := congrArg Complex.im hrel
  rw [hreal3, Complex.I_mul_im] at him
  exact theta4_zero_ne_zero hI (Complex.ext him.symm hreal4)

/-- Counterexample at $\tau = i, z = 0$ showing that $\theta_3(z + (\pi + \pi\tau)/2 \mid \tau)$
does not equal $q^{-1/8} e^{-iz} \theta_3(z \mid \tau)$. -/
theorem theta3_add_pi_add_pi_mul_tau_div_two_ne_source_rhs :
    0 < Complex.I.im ∧
      theta3 (0 + (Real.pi + Real.pi * Complex.I) / 2) Complex.I ≠
        qPow Complex.I (-1 / 8) * Complex.exp (-Complex.I * 0) * theta3 0 Complex.I := by
  have hI : 0 < Complex.I.im := by simp
  refine ⟨hI, ?_⟩
  rw [theta3_add_pi_add_pi_mul_tau_div_two 0 hI, theta1_zero]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  exact (mul_ne_zero (qPow_ne_zero _ _) (theta3_zero_ne_zero hI)).symm

/-! ### 6. Fundamental Parallelogram, Period Lattice, and Zero Loci -/

/-- The fundamental periodic parallelogram
$\Pi = \{x\pi + y\pi\tau \mid 0 \le x < 1,\ 0 \le y < 1\}$. -/
def fundamentalParallelogram (τ : ℂ) : Set ℂ :=
  {z | ∃ x ∈ Set.Ico (0 : ℝ) 1, ∃ y ∈ Set.Ico (0 : ℝ) 1, z = x * Real.pi + y * Real.pi * τ}

/-- Defining formula for `fundamentalParallelogram`. -/
theorem fundamentalParallelogram_def (τ : ℂ) :
    fundamentalParallelogram τ =
      {z | ∃ x ∈ Set.Ico (0 : ℝ) 1, ∃ y ∈ Set.Ico (0 : ℝ) 1,
        z = x * Real.pi + y * Real.pi * τ} := by
  rfl

/-- Membership characterization for `fundamentalParallelogram`. -/
@[simp, grind =]
theorem mem_fundamentalParallelogram_iff {τ z : ℂ} :
    z ∈ fundamentalParallelogram τ ↔
      ∃ x ∈ Set.Ico (0 : ℝ) 1, ∃ y ∈ Set.Ico (0 : ℝ) 1, z = x * Real.pi + y * Real.pi * τ := by
  rfl

/-- The period lattice $\Lambda = \{m\pi + n\pi\tau \mid m, n \in \mathbb{Z}\}$ as an additive
subgroup of $\mathbb{C}$. -/
noncomputable def periodLattice (τ : ℂ) : AddSubgroup ℂ :=
  (Submodule.span ℤ ({(Real.pi : ℂ), (Real.pi : ℂ) * τ} : Set ℂ)).toAddSubgroup

/-- Defining formula for `periodLattice`. -/
theorem periodLattice_def (τ : ℂ) :
    periodLattice τ =
      (Submodule.span ℤ ({(Real.pi : ℂ), (Real.pi : ℂ) * τ} : Set ℂ)).toAddSubgroup := by
  rfl

/-- Membership in `periodLattice τ` holds if and only if $z = m\pi + n\pi\tau$ for some
$m, n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem mem_periodLattice_iff {τ z : ℂ} :
    z ∈ periodLattice τ ↔ ∃ m n : ℤ, z = m * Real.pi + n * Real.pi * τ := by
  change z ∈ Submodule.span ℤ ({(Real.pi : ℂ), (Real.pi : ℂ) * τ} : Set ℂ) ↔ _
  rw [Submodule.mem_span_pair]
  simp only [zsmul_eq_mul]
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨m, n, by linear_combination -h⟩,
    fun ⟨m, n, h⟩ ↦ ⟨m, n, by linear_combination -h⟩⟩

/-- Period pair $(\pi\tau, \pi)$ associated to $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$.
-/
noncomputable def piPeriodPair (τ : ℂ) (hτ : 0 < τ.im) : PeriodPair :=
  Units.mk0 (Real.pi : ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) •
    UpperHalfPlane.periodPair ⟨τ, hτ⟩

/-- Defining formula for `piPeriodPair`. -/
theorem piPeriodPair_def (τ : ℂ) (hτ : 0 < τ.im) :
    piPeriodPair τ hτ =
      Units.mk0 (Real.pi : ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) •
        UpperHalfPlane.periodPair ⟨τ, hτ⟩ := by
  rfl

/-- First period of `piPeriodPair τ hτ`: $\omega_1 = \pi\tau$. -/
@[simp, grind =]
theorem piPeriodPair_ω₁ (τ : ℂ) (hτ : 0 < τ.im) :
    (piPeriodPair τ hτ).ω₁ = Real.pi * τ := by
  simp [piPeriodPair]

/-- Second period of `piPeriodPair τ hτ`: $\omega_2 = \pi$. -/
@[simp, grind =]
theorem piPeriodPair_ω₂ (τ : ℂ) (hτ : 0 < τ.im) :
    (piPeriodPair τ hτ).ω₂ = Real.pi := by
  simp [piPeriodPair]

/-- The additive subgroup underlying `(piPeriodPair τ hτ).lattice` coincides with
`periodLattice τ`. -/
theorem piPeriodPair_lattice_toAddSubgroup (τ : ℂ) (hτ : 0 < τ.im) :
    (piPeriodPair τ hτ).lattice.toAddSubgroup = periodLattice τ := by
  ext z
  rw [Submodule.mem_toAddSubgroup, PeriodPair.mem_lattice, piPeriodPair_ω₁, piPeriodPair_ω₂,
    mem_periodLattice_iff]
  exact ⟨fun ⟨n, m, h⟩ ↦ ⟨m, n, by linear_combination -h⟩,
    fun ⟨m, n, h⟩ ↦ ⟨n, m, by linear_combination -h⟩⟩

/-- Membership in `(piPeriodPair τ hτ).lattice` coincides with membership in `periodLattice τ`. -/
theorem mem_piPeriodPair_lattice_iff {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ} :
    z ∈ (piPeriodPair τ hτ).lattice ↔ z ∈ periodLattice τ := by
  rw [← Submodule.mem_toAddSubgroup, piPeriodPair_lattice_toAddSubgroup]

/-- Scaling equivalence between `(⟨τ, hτ⟩ : UpperHalfPlane).periodPair.lattice` and
`periodLattice τ`. -/
theorem div_pi_mem_periodPair_lattice_iff {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ} :
    z / Real.pi ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice ↔ z ∈ periodLattice τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mem_piPeriodPair_lattice_iff hτ, piPeriodPair]
  have hz : z = (Units.mk0 (Real.pi : ℂ) hpi : ℂ) * (z / Real.pi) := by
    simp [mul_div_cancel₀ _ hpi]
  conv_rhs => rw [hz]
  exact (PeriodPair.mul_mem_lattice_smul_iff _ _).symm

/-- Congruence of complex numbers modulo the period lattice $\Lambda = \mathbb{Z}\pi +
\mathbb{Z}\pi\tau$: $z \equiv w \pmod{\Lambda}$ iff $z - w \in \Lambda$. -/
def ModPeriodEquiv (τ z w : ℂ) : Prop :=
  z - w ∈ periodLattice τ

/-- Defining formula for `ModPeriodEquiv`. -/
theorem ModPeriodEquiv_def (τ z w : ℂ) :
    ModPeriodEquiv τ z w = (z - w ∈ periodLattice τ) := by
  rfl

/-- Unfolding equivalence for `ModPeriodEquiv`. -/
@[simp, grind =]
theorem ModPeriodEquiv_iff {τ z w : ℂ} :
    ModPeriodEquiv τ z w ↔ z - w ∈ periodLattice τ := by
  rfl

/-- `ModPeriodEquiv τ` is an equivalence relation on $\mathbb{C}$. -/
theorem equivalence_modPeriodEquiv (τ : ℂ) : Equivalence (ModPeriodEquiv τ) where
  refl z := by simp [(periodLattice τ).zero_mem]
  symm {z w} h := by
    rw [ModPeriodEquiv_iff] at h ⊢
    simpa using (periodLattice τ).neg_mem h
  trans {x y z} hxy hyz := by
    rw [ModPeriodEquiv_iff] at hxy hyz ⊢
    simpa [sub_add_sub_cancel] using (periodLattice τ).add_mem hxy hyz

/-- Zero locus characterization of $\theta_1$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1(z \mid \tau) = 0 \iff z \in \Lambda$. -/
theorem theta1_eq_zero_iff (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 z τ = 0 ↔ z ∈ periodLattice τ := by
  rw [theta1_eq_neg_jacobiOddTheta z hτ, neg_eq_zero, UpperHalfPlane.jacobiOddTheta_eq_zero_iff,
    div_pi_mem_periodPair_lattice_iff hτ]

/-- Zero locus characterization of $\theta_2$: for $\mathrm{Im}\,\tau > 0$,
$\theta_2(z \mid \tau) = 0 \iff z + \pi/2 \in \Lambda$. -/
theorem theta2_eq_zero_iff (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 z τ = 0 ↔ z + Real.pi / 2 ∈ periodLattice τ := by
  rw [← theta1_add_pi_div_two_all z τ, theta1_eq_zero_iff _ hτ]

/-- Zero locus characterization of $\theta_3$: for $\mathrm{Im}\,\tau > 0$,
$\theta_3(z \mid \tau) = 0 \iff z + (\pi + \pi\tau)/2 \in \Lambda$. -/
theorem theta3_eq_zero_iff (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 z τ = 0 ↔ z + (Real.pi + Real.pi * τ) / 2 ∈ periodLattice τ := by
  have h := theta1_add_pi_add_pi_mul_tau_div_two z hτ
  have hne : qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) ≠ 0 :=
    mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _)
  rw [← mul_right_inj' hne, mul_zero, ← h, theta1_eq_zero_iff _ hτ]

/-- Zero locus characterization of $\theta_4$: for $\mathrm{Im}\,\tau > 0$,
$\theta_4(z \mid \tau) = 0 \iff z + \pi\tau/2 \in \Lambda$. -/
theorem theta4_eq_zero_iff (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 z τ = 0 ↔ z + Real.pi * τ / 2 ∈ periodLattice τ := by
  have h := theta1_add_pi_mul_tau_div_two z hτ
  have hne : Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  rw [← mul_right_inj' hne, mul_zero, ← h, theta1_eq_zero_iff _ hτ]

/-- In the fundamental parallelogram $\Pi$, the unique zero of $\theta_1(z \mid \tau)$ (for
$\mathrm{Im}\,\tau > 0$) is $z = 0$. -/
theorem theta1_eq_zero_in_fundamentalParallelogram_iff {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : z ∈ fundamentalParallelogram τ) :
    theta1 z τ = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  rw [theta1_eq_zero_iff z hτ, mem_periodLattice_iff] at h0
  obtain ⟨m, n, hmn⟩ := h0
  obtain ⟨x, hx, y, hy, hxy⟩ := hz
  have hlin : (y - (n : ℝ)) • (piPeriodPair τ hτ).ω₁ +
      (x - (m : ℝ)) • (piPeriodPair τ hτ).ω₂ = 0 := by
    simp only [piPeriodPair_ω₁, piPeriodPair_ω₂, Complex.real_smul]
    push_cast
    linear_combination hxy.symm.trans hmn
  obtain ⟨hy0, hx0⟩ := LinearIndependent.pair_iff.mp (piPeriodPair τ hτ).indep
    (y - (n : ℝ)) (x - (m : ℝ)) hlin
  have hy_eq : y = n := sub_eq_zero.mp hy0
  have hx_eq : x = m := sub_eq_zero.mp hx0
  rw [Set.mem_Ico] at hx hy
  have hm0 : m = 0 := by
    have h1 : (0 : ℤ) ≤ m := by exact_mod_cast (hx_eq ▸ hx.1 : (0 : ℝ) ≤ m)
    have h2 : m < (1 : ℤ) := by exact_mod_cast (hx_eq ▸ hx.2 : (m : ℝ) < 1)
    omega
  have hn0 : n = 0 := by
    have h1 : (0 : ℤ) ≤ n := by exact_mod_cast (hy_eq ▸ hy.1 : (0 : ℝ) ≤ n)
    have h2 : n < (1 : ℤ) := by exact_mod_cast (hy_eq ▸ hy.2 : (n : ℝ) < 1)
    omega
  rw [hmn, hm0, hn0]
  simp

/-! ### 7. Dedekind Eta Function, Lattice Derivatives, and Special Values at `z = 0` -/

/-- Dedekind's $\eta$-function in `qPow` and `qParam` notation:
$\eta(\tau) = q^{1/24} \prod_{n=0}^\infty (1 - q^{n+1})$. -/
theorem eta_eq_qPow_mul_tprod {τ : ℂ} (_hτ : 0 < τ.im) :
    ModularForm.eta τ = qPow τ (1 / 24) * ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, qPow_def, qParam_def]
  congr 2
  ring

/-- For $\mathrm{Im}\,\tau > 0$, $\eta(\tau) \neq 0$. -/
theorem eta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : ModularForm.eta τ ≠ 0 := by
  rw [eta_eq_qPow_mul_tprod hτ]
  exact mul_ne_zero (qPow_ne_zero _ _) (TauCeti.tprod_one_sub_pow_ne_zero (norm_qParam_lt_one hτ))

/-- Product formula for $\theta_1'(0 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1'(0 \mid \tau) = 2 q^{1/8} \prod_{n=0}^\infty (1 - q^{n+1})^3$. -/
theorem deriv_theta1_zero_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 z τ) 0 =
      2 * qPow τ (1 / 8) * ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) ^ 3 := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  set P : ℂ → ℂ := fun z ↦
    ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
      (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * z)) *
      (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * z))
  have hP_eq : ∀ z : ℂ, P z =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * z))) *
        (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * z))) := by
    intro z
    have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
      simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
    have hm2 := TauCeti.multipliable_one_sub_pow_mul hq (Complex.exp (2 * Complex.I * z))
    have hm3 := TauCeti.multipliable_one_sub_pow_mul hq (Complex.exp (-2 * Complex.I * z))
    dsimp only [P]
    rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
  have hP_cont : ContinuousAt P 0 := by
    have hc2 : Continuous fun z : ℂ ↦
        ∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * z)) :=
      (differentiableOn_univ.mp <|
        TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_univ
          (differentiableOn_const (qParam τ)) (fun _ _ ↦ hq) (by fun_prop)).continuous
    have hc3 : Continuous fun z : ℂ ↦
        ∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * z)) :=
      (differentiableOn_univ.mp <|
        TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_univ
          (differentiableOn_const (qParam τ)) (fun _ _ ↦ hq) (by fun_prop)).continuous
    have hc : Continuous P := by
      rw [funext hP_eq]
      exact (continuous_const.mul hc2).mul hc3
    exact hc.continuousAt
  have hsin : HasDerivAt (fun z : ℂ ↦ 2 * qPow τ (1 / 8) * Complex.sin z)
      (2 * qPow τ (1 / 8)) 0 := by
    simpa [Complex.cos_zero, mul_one] using
      (Complex.hasDerivAt_sin 0).const_mul (2 * qPow τ (1 / 8))
  have hprod_deriv : HasDerivAt (fun z : ℂ ↦ 2 * qPow τ (1 / 8) * Complex.sin z * P z)
      (2 * qPow τ (1 / 8) * P 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hsin).mul
      (hP_cont.tendsto.mono_left nhdsWithin_le_nhds)
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _hz
    simp only [smul_eq_mul, zero_add, Complex.sin_zero, mul_zero, zero_mul, sub_zero]
    ring
  have htheta_deriv : HasDerivAt (fun z : ℂ ↦ theta1 z τ) (2 * qPow τ (1 / 8) * P 0) 0 :=
    hprod_deriv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ theta1_eq_tprod z hτ)
  rw [htheta_deriv.deriv]
  congr 1
  dsimp only [P]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  exact tprod_congr fun n ↦ by ring

/-- Cube-of-$\eta$ evaluation of $\theta_1'(0 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1'(0 \mid \tau) = 2 \eta(\tau)^3$. -/
theorem deriv_theta1_zero_eq_two_mul_eta_cube {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 z τ) 0 = 2 * ModularForm.eta τ ^ 3 := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hm : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  rw [deriv_theta1_zero_eq_tprod hτ, eta_eq_qPow_mul_tprod hτ, mul_pow, qPow_pow,
    show ((3 : ℕ) : ℂ) * (1 / 24) = 1 / 8 by norm_num, ← hm.tprod_pow 3]
  ring

/-- Nonvanishing of $\theta_1'(0 \mid \tau)$ on the upper half-plane: for $\mathrm{Im}\,\tau > 0$,
$\theta_1'(0 \mid \tau) \neq 0$. -/
theorem deriv_theta1_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 z τ) 0 ≠ 0 := by
  rw [deriv_theta1_zero_eq_two_mul_eta_cube hτ]
  exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (eta_ne_zero hτ))

private lemma deriv_theta1_comp_add_const (z c : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta1 (w + c) τ) z = deriv (fun w ↦ theta1 w τ) (z + c) := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    ((differentiable_theta1 hτ (z + c)).hasDerivAt.comp z ((hasDerivAt_id z).add_const c)).deriv

/-- Derivative shift of $\theta_1$ under translation by $\pi$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1'(z + \pi \mid \tau) = -\theta_1'(z \mid \tau)$. -/
theorem deriv_theta1_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta1 w τ) (z + Real.pi) = -deriv (fun w ↦ theta1 w τ) z := by
  rw [← deriv_theta1_comp_add_const z Real.pi hτ, funext fun w ↦ theta1_add_pi w hτ]
  exact (differentiable_theta1 hτ z).hasDerivAt.neg.deriv

/-- Derivative shift of $\theta_1$ under full integer lattice translations: for
$m, n \in \mathbb{Z}$ and $\mathrm{Im}\,\tau > 0$, $\theta_1'(z + m\pi + n\pi\tau \mid \tau) =
(-1)^{m+n} q^{-n^2/2} e^{-2inz} (\theta_1'(z \mid \tau) - 2in\,\theta_1(z \mid \tau))$. -/
theorem deriv_theta1_add_int_mul_pi_add_int_mul_pi_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    deriv (fun w ↦ theta1 w τ) (z + (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) =
      (-1 : ℂ) ^ (m + n) * qPow τ (-(n : ℂ) ^ 2 / 2) *
        Complex.exp (-2 * (n : ℂ) * Complex.I * z) *
        (deriv (fun w ↦ theta1 w τ) z - 2 * (n : ℂ) * Complex.I * theta1 z τ) := by
  set c : ℂ := (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ
  set a : ℂ := -2 * (n : ℂ) * Complex.I
  set C : ℂ := (-1 : ℂ) ^ (m + n) * qPow τ (-(n : ℂ) ^ 2 / 2)
  have hexp := (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)
  have hrhs := ((hexp.mul (differentiable_theta1 hτ z).hasDerivAt).const_mul C).deriv
  have hfn : (fun w ↦ theta1 (w + c) τ) =
      fun w ↦ C * ((fun w ↦ Complex.exp (a * w)) * fun z ↦ theta1 z τ) w := by
    ext w
    dsimp only [c, a, C, Pi.mul_apply]
    rw [← add_assoc, theta1_add_int_mul_pi_add_int_mul_pi_tau w hτ m n]
    ring
  rw [add_assoc, ← deriv_theta1_comp_add_const z c hτ, hfn]
  dsimp only [Function.comp_def] at hrhs
  rw [hrhs]
  dsimp only [a, C]
  ring

/-- Derivative shift of $\theta_1$ under translation by $\pi\tau$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1'(z + \pi\tau \mid \tau) = -q^{-1/2} e^{-2iz}
(\theta_1'(z \mid \tau) - 2i\,\theta_1(z \mid \tau))$. -/
theorem deriv_theta1_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta1 w τ) (z + Real.pi * τ) =
      -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) *
        (deriv (fun w ↦ theta1 w τ) z - 2 * Complex.I * theta1 z τ) := by
  simpa [neg_mul] using deriv_theta1_add_int_mul_pi_add_int_mul_pi_tau z hτ 0 1

/-- Exact evaluation of $\theta_1'$ at every lattice point $m\pi + n\pi\tau$: for
$m, n \in \mathbb{Z}$ and $\mathrm{Im}\,\tau > 0$,
$\theta_1'(m\pi + n\pi\tau \mid \tau) = (-1)^{m+n} q^{-n^2/2} \theta_1'(0 \mid \tau)$. -/
theorem deriv_theta1_int_mul_pi_add_int_mul_pi_tau {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    deriv (fun w ↦ theta1 w τ) ((m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) =
      (-1 : ℂ) ^ (m + n) * qPow τ (-(n : ℂ) ^ 2 / 2) * deriv (fun w ↦ theta1 w τ) 0 := by
  simpa using deriv_theta1_add_int_mul_pi_add_int_mul_pi_tau 0 hτ m n

/-- Every zero of $w \mapsto \theta_1(w \mid \tau)$ on the period lattice $\Lambda$ is simple:
for $\mathrm{Im}\,\tau > 0$ and $\omega \in \Lambda$, $\theta_1'(\omega \mid \tau) \neq 0$. -/
theorem deriv_theta1_ne_zero_of_mem_periodLattice {ω τ : ℂ} (hτ : 0 < τ.im)
    (hω : ω ∈ periodLattice τ) :
    deriv (fun w ↦ theta1 w τ) ω ≠ 0 := by
  rw [mem_periodLattice_iff] at hω
  obtain ⟨m, n, rfl⟩ := hω
  rw [deriv_theta1_int_mul_pi_add_int_mul_pi_tau hτ m n]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (qPow_ne_zero _ _))
    (deriv_theta1_zero_ne_zero hτ)

/-- Dedekind $\eta$-quotient formula for $\theta_2(0 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_2(0 \mid \tau) = 2 \eta(2\tau)^2 / \eta(\tau)$. -/
theorem theta2_zero_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 0 τ = 2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦ 1 + qParam τ ^ (n + 1) :=
    TauCeti.multipliable_one_add_pow hq
  have ht2 : theta2 0 τ =
      2 * qPow τ (1 / 8) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ^ 2 := by
    rw [theta2_eq_tprod 0 hτ]
    simp only [Complex.cos_zero, mul_one, mul_zero, Complex.exp_zero]
    rw [(hm1.mul hm2).tprod_mul hm2, hm1.tprod_mul hm2]
    ring
  have heta2 := TauCeti.ModularForm.eta_two_mul hτ
  rw [← qParam_def] at heta2
  have heta_ne : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  rw [eq_div_iff heta_ne, ht2, heta2, eta_eq_qPow_mul_tprod hτ]
  have hexp : Complex.exp (Real.pi * Complex.I * τ / 12) ^ 2 * qPow τ (1 / 24) =
      qPow τ (1 / 8) := by
    rw [qPow_def, qPow_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc 2 * qPow τ (1 / 8) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ^ 2 *
        (qPow τ (1 / 24) * ∏' n : ℕ, (1 - qParam τ ^ (n + 1)))
      = 2 * qPow τ (1 / 8) * qPow τ (1 / 24) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ^ 2 *
          (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ^ 2 := by ring
    _ = 2 * (Complex.exp (Real.pi * Complex.I * τ / 12) ^ 2 * qPow τ (1 / 24)) *
          qPow τ (1 / 24) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ^ 2 *
          (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ^ 2 := by rw [hexp]
    _ = 2 * (Complex.exp (Real.pi * Complex.I * τ / 12) *
          (qPow τ (1 / 24) * ∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          ∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ^ 2 := by ring

/-- Dedekind $\eta$-quotient formula for $\theta_4(0 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_4(0 \mid \tau) = \eta(\tau / 2)^2 / \eta(\tau)$. -/
theorem theta4_zero_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 0 τ = ModularForm.eta (τ / 2) ^ 2 / ModularForm.eta τ := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  set s : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hs_eq : s = qPow τ ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [s]; rw [qPow_def]; congr 1; push_cast; ring
  have hs : ‖s‖ < 1 := hs_eq ▸ norm_qPow_ofReal_lt_one hτ (by norm_num)
  have hpow : ∀ n : ℕ, qPow τ ((n : ℂ) + 1 / 2) = s ^ (2 * n + 1) := by
    intro n; dsimp only [s]; rw [qPow_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦ 1 - s ^ (2 * n + 1) :=
    TauCeti.multipliable_one_sub_pow_odd hs
  have ht4 : theta4 0 τ =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 := by
    rw [theta4_eq_tprod 0 hτ]
    simp only [mul_zero, Complex.exp_zero, mul_one, hpow]
    rw [(hm1.mul hm2).tprod_mul hm2, hm1.tprod_mul hm2]
    ring
  have heta_half := TauCeti.ModularForm.eta_div_two hτ
  have heta_ne : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  rw [eq_div_iff heta_ne, ht4, heta_half, eta_eq_qPow_mul_tprod hτ]
  have hexp : Complex.exp (-(Real.pi * Complex.I * τ / 24)) ^ 2 * qPow τ (1 / 24) ^ 2 =
      qPow τ (1 / 24) := by
    rw [qPow_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 *
        (qPow τ (1 / 24) * ∏' n : ℕ, (1 - qParam τ ^ (n + 1)))
      = qPow τ (1 / 24) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ^ 2 *
          (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 := by ring
    _ = (Complex.exp (-(Real.pi * Complex.I * τ / 24)) ^ 2 * qPow τ (1 / 24) ^ 2) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ^ 2 *
          (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 := by rw [hexp]
    _ = (Complex.exp (-(Real.pi * Complex.I * τ / 24)) *
          (qPow τ (1 / 24) * ∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          ∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 := by ring

/-- Triple product at $z = 0$: for $\mathrm{Im}\,\tau > 0$,
$\theta_2(0 \mid \tau)\,\theta_3(0 \mid \tau)\,\theta_4(0 \mid \tau) = 2 \eta(\tau)^3$. -/
theorem theta2_zero_mul_theta3_zero_mul_theta4_zero {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 0 τ * theta3 0 τ * theta4 0 τ = 2 * ModularForm.eta τ ^ 3 := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  set s : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hs_eq : s = qPow τ ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [s]; rw [qPow_def]; congr 1; push_cast; ring
  have hs : ‖s‖ < 1 := hs_eq ▸ norm_qPow_ofReal_lt_one hτ (by norm_num)
  have hs2 : s ^ 2 = qParam τ := by
    dsimp only [s]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hpow : ∀ n : ℕ, qPow τ ((n : ℂ) + 1 / 2) = s ^ (2 * n + 1) := by
    intro n; dsimp only [s]; rw [qPow_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm_add_q : Multipliable fun n : ℕ ↦ 1 + qParam τ ^ (n + 1) :=
    TauCeti.multipliable_one_add_pow hq
  have hm_add_odd : Multipliable fun n : ℕ ↦ 1 + s ^ (2 * n + 1) :=
    TauCeti.multipliable_one_add_pow_odd hs
  have hm_sub_odd : Multipliable fun n : ℕ ↦ 1 - s ^ (2 * n + 1) :=
    TauCeti.multipliable_one_sub_pow_odd hs
  have ht2 : theta2 0 τ =
      2 * qPow τ (1 / 8) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ^ 2 := by
    rw [theta2_eq_tprod 0 hτ]
    simp only [Complex.cos_zero, mul_one, mul_zero, Complex.exp_zero]
    rw [(hm1.mul hm_add_q).tprod_mul hm_add_q, hm1.tprod_mul hm_add_q]
    ring
  have ht3 : theta3 0 τ =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 := by
    rw [theta3_eq_tprod 0 hτ]
    simp only [mul_zero, Complex.exp_zero, mul_one, hpow]
    rw [(hm1.mul hm_add_odd).tprod_mul hm_add_odd, hm1.tprod_mul hm_add_odd]
    ring
  have ht4 : theta4 0 τ =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 := by
    rw [theta4_eq_tprod 0 hτ]
    simp only [mul_zero, Complex.exp_zero, mul_one, hpow]
    rw [(hm1.mul hm_sub_odd).tprod_mul hm_sub_odd, hm1.tprod_mul hm_sub_odd]
    ring
  have hodds := TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hs
  rw [hs2] at hodds
  have heuler := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
  have hcancel : (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) *
      ((∏' n : ℕ, (1 + s ^ (2 * n + 1))) * (∏' n : ℕ, (1 - s ^ (2 * n + 1)))) = 1 := by
    rw [mul_comm (∏' n : ℕ, (1 + s ^ (2 * n + 1))), hodds, heuler]
  rw [ht2, ht3, ht4, eta_eq_qPow_mul_tprod hτ, mul_pow, qPow_pow,
    show ((3 : ℕ) : ℂ) * (1 / 24) = 1 / 8 by norm_num]
  calc 2 * qPow τ (1 / 8) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ^ 2 *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2) *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2)
      = 2 * qPow τ (1 / 8) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ^ 3 *
          ((∏' n : ℕ, (1 + qParam τ ^ (n + 1))) *
            ((∏' n : ℕ, (1 + s ^ (2 * n + 1))) * (∏' n : ℕ, (1 - s ^ (2 * n + 1))))) ^ 2 := by ring
    _ = 2 * (qPow τ (1 / 8) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ^ 3) := by
          rw [hcancel, one_pow, mul_one]; ring

/-- Dedekind $\eta$-quotient formula for $\theta_3(0 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_3(0 \mid \tau) = \eta(\tau)^5 / (\eta(\tau / 2)^2 \, \eta(2\tau)^2)$. -/
theorem theta3_zero_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 0 τ =
      ModularForm.eta τ ^ 5 / (ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta (2 * τ) ^ 2) := by
  have hprod := theta2_zero_mul_theta3_zero_mul_theta4_zero hτ
  have ht2 := theta2_zero_eq_eta hτ
  have ht4 := theta4_zero_eq_eta hτ
  have heta : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have heta_half : ModularForm.eta (τ / 2) ≠ 0 :=
    eta_ne_zero (by simpa [Complex.div_ofNat_im] using half_pos hτ)
  have heta_two : ModularForm.eta (2 * τ) ≠ 0 :=
    eta_ne_zero (by simpa using mul_pos two_pos hτ)
  rw [ht2, ht4] at hprod
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 heta_half) (pow_ne_zero 2 heta_two))]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have h1 : (2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ) * ModularForm.eta τ =
      2 * ModularForm.eta (2 * τ) ^ 2 := div_mul_cancel₀ _ heta
  have h2 : (ModularForm.eta (τ / 2) ^ 2 / ModularForm.eta τ) * ModularForm.eta τ =
      ModularForm.eta (τ / 2) ^ 2 := div_mul_cancel₀ _ heta
  calc 2 * (theta3 0 τ * (ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta (2 * τ) ^ 2))
      = theta3 0 τ *
          ((2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ) * ModularForm.eta τ) *
          ((ModularForm.eta (τ / 2) ^ 2 / ModularForm.eta τ) * ModularForm.eta τ) := by
        rw [h1, h2]; ring
    _ = ((2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ) * theta3 0 τ *
          (ModularForm.eta (τ / 2) ^ 2 / ModularForm.eta τ)) * ModularForm.eta τ ^ 2 := by ring
    _ = 2 * ModularForm.eta τ ^ 5 := by rw [hprod]; ring

/-- Jacobi's identity relating $\theta_1'(0 \mid \tau)$ to the product of the three even theta
nullwerte: for $\mathrm{Im}\,\tau > 0$,
$\theta_1'(0 \mid \tau) = \theta_2(0 \mid \tau)\,\theta_3(0 \mid \tau)\,\theta_4(0 \mid \tau)$. -/
theorem deriv_theta1_zero_eq_theta2_zero_mul_theta3_zero_mul_theta4_zero {τ : ℂ}
    (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 z τ) 0 = theta2 0 τ * theta3 0 τ * theta4 0 τ := by
  rw [deriv_theta1_zero_eq_two_mul_eta_cube hτ,
    theta2_zero_mul_theta3_zero_mul_theta4_zero hτ]

end Papers.arxiv_2012_01670
