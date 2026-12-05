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

public import Papers.arxiv_2012_01670.QuotientDecomposition

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Data.Fin.VecNotation

/-!
# Half-Period Decomposition, Four-Theta Identities, and Multiplier Formulas

This module formalizes in Lean under standard Lean axioms the half-period decomposition theorem,
its vanishing specialization, the four-term quartic theta identity, the cubic-modulus theta
identity (together with a counterexample refuting the source's misprinted denominator), the
$n$-multiplier theta decomposition theorem with its $m = 0$, $\theta_2$, and logarithmic-derivative
specializations, the small-$q$ asymptotics of $\theta_1$ and $\theta_1'$, and the limiting
trigonometric identity from Section 3 of Zhi-Guo Liu, *Kronecker theta function and a decomposition
theorem for theta functions I* (`arXiv:2012.01670`).

## Main declarations

- `Papers.arxiv_2012_01670.halfPeriodZeros`,
  `Papers.arxiv_2012_01670.isCompleteModPeriodZeroFamily_theta1_two_mul`,
  `Papers.arxiv_2012_01670.theta1_two_mul_simple_zeros`,
  `Papers.arxiv_2012_01670.deriv_theta1_two_mul_zero`,
  `Papers.arxiv_2012_01670.deriv_theta1_two_mul_pi_div_two`,
  `Papers.arxiv_2012_01670.deriv_theta1_two_mul_pi_add_pi_mul_tau_div_two`,
  `Papers.arxiv_2012_01670.deriv_theta1_two_mul_pi_mul_tau_div_two`: complete zero family,
  simplicity of zeros, and explicit half-period derivatives of $z \mapsto \theta_1(2z \mid \tau)$.
- `Papers.arxiv_2012_01670.theta_half_period_decomposition`,
  `Papers.arxiv_2012_01670.theta_half_period_sum_eq_zero`: half-period decomposition identity
  for entire functions satisfying $f(z) = f(z+\pi) = q^2 e^{8iz+2iy} f(z+\pi\tau)$ and its $y=0$
  vanishing specialization.
- `Papers.arxiv_2012_01670.prod_theta1_sub_prod_theta2_add_prod_theta3_sub_prod_theta4_eq_zero`,
  `Papers.arxiv_2012_01670.theta1_prod_four_identity`: four-term quartic theta identity for
  $y_1 + y_2 + y_3 + y_4 = 0$.
- `Papers.arxiv_2012_01670.theta_triple_modulus_identity`,
  `Papers.arxiv_2012_01670.theta_triple_modulus_source_denom_counterexample`: repaired
  cubic-modulus theta identity and verified counterexample at $\tau = i, z = y = \pi/4$ to the
  source equation with misprinted denominator $\theta_1(2z \mid 2\tau)$.
- `Papers.arxiv_2012_01670.theta1_multiplier_decomposition`,
  `Papers.arxiv_2012_01670.theta1_multiplier_decomposition_zero`,
  `Papers.arxiv_2012_01670.theta2_multiplier_decomposition`,
  `Papers.arxiv_2012_01670.logDeriv_theta1_multiplier_identity`: $n$-multiplier theta
  decomposition and its $m = 0$, $\theta_2$, and logarithmic-derivative specializations.
- `Papers.arxiv_2012_01670.tendsto_theta1_div_two_mul_qPow`,
  `Papers.arxiv_2012_01670.tendsto_deriv_theta1_zero_div_two_mul_qPow`,
  `Papers.arxiv_2012_01670.tendsto_theta1_div_theta1`,
  `Papers.arxiv_2012_01670.sin_mul_div_sin_eq_sum`: small-$q$ asymptotics along $\tau = it$ as
  $t \to +\infty$ and the limiting trigonometric identity.

## Source correspondence

- `main.tex`, Sections 1 and 3:
  - Equation (, lines 344--353): `halfPeriodZeros`,
    `isCompleteModPeriodZeroFamily_theta1_two_mul`, `theta1_two_mul_simple_zeros`,
    `deriv_theta1_two_mul_zero`, `deriv_theta1_two_mul_pi_div_two`,
    `deriv_theta1_two_mul_pi_add_pi_mul_tau_div_two`, `deriv_theta1_two_mul_pi_mul_tau_div_two`.
  - Theorem (, , , lines 252--263
    and 344--364): `theta_half_period_decomposition`.
  - Theorem (, , , lines 366--377):
    `theta_half_period_sum_eq_zero`.
  - Proposition (, , lines 381--391):
    `prod_theta1_sub_prod_theta2_add_prod_theta3_sub_prod_theta4_eq_zero`,
    `theta1_prod_four_identity`.
  - Equation (, lines 392--398): `theta_triple_modulus_identity`,
    `theta_triple_modulus_source_denom_counterexample`.
  - Theorem (, , lines 400--418):
    `theta1_multiplier_decomposition`.
  - Equations (, , , lines
    421--451): `theta1_multiplier_decomposition_zero`, `theta2_multiplier_decomposition`,
    `logDeriv_theta1_multiplier_identity`.
  - Equations (, , , lines 265--269
    and 428--438): `tendsto_theta1_div_two_mul_qPow`,
    `tendsto_deriv_theta1_zero_div_two_mul_qPow`, `tendsto_theta1_div_theta1`,
    `sin_mul_div_sin_eq_sum`.

## Formalization Notes

- In Equation (3.5) (, line 397 of `arXiv:2012.01670`), the denominator of the
  first term on the right-hand side prints $\theta_1(2z \mid 2\tau)$ instead of
  $\theta_1(2z \mid \tau)$. The repaired identity with $\theta_1(2z \mid \tau)$ is proved in
  `theta_triple_modulus_identity`, and the printed formula with $\theta_1(2z \mid 2\tau)$ is
  refuted at $\tau = i, z = y = \pi/4$ (where both $\theta_1(2z \mid \tau)$ and
  $\theta_1(2z \mid 2\tau)$ are nonzero) by `theta_triple_modulus_source_denom_counterexample`.
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Complete Zero Family and Derivatives of $G(z) = \theta_1(2z \mid \tau)$ -/

/-- The four half-period representatives $0, \pi/2, (\pi + \pi\tau)/2, \pi\tau/2$ forming a
complete set of $\Lambda$-inequivalent zeros of $z \mapsto \theta_1(2z \mid \tau)$. -/
noncomputable def halfPeriodZeros (τ : ℂ) : Fin 4 → ℂ :=
  ![(0 : ℂ), (Real.pi : ℂ) / 2, ((Real.pi : ℂ) + (Real.pi : ℂ) * τ) / 2, (Real.pi : ℂ) * τ / 2]

/-- Defining formula for `halfPeriodZeros`. -/
theorem halfPeriodZeros_def (τ : ℂ) :
    halfPeriodZeros τ =
      ![(0 : ℂ), (Real.pi : ℂ) / 2, ((Real.pi : ℂ) + (Real.pi : ℂ) * τ) / 2,
        (Real.pi : ℂ) * τ / 2] := by
  rfl

/-- First component of `halfPeriodZeros`. -/
@[simp, grind =]
theorem halfPeriodZeros_zero (τ : ℂ) : halfPeriodZeros τ 0 = 0 := by rfl

/-- Second component of `halfPeriodZeros`. -/
@[simp, grind =]
theorem halfPeriodZeros_one (τ : ℂ) : halfPeriodZeros τ 1 = (Real.pi : ℂ) / 2 := by rfl

/-- Third component of `halfPeriodZeros`. -/
@[simp, grind =]
theorem halfPeriodZeros_two (τ : ℂ) :
    halfPeriodZeros τ 2 = ((Real.pi : ℂ) + (Real.pi : ℂ) * τ) / 2 := by rfl

/-- Fourth component of `halfPeriodZeros`. -/
@[simp, grind =]
theorem halfPeriodZeros_three (τ : ℂ) : halfPeriodZeros τ 3 = (Real.pi : ℂ) * τ / 2 := by rfl

private lemma deriv_theta1_scale (c w : ℂ) {τ' : ℂ} (hτ' : 0 < τ'.im) :
    deriv (fun z ↦ theta1 (c * z) τ') w = c * deriv (fun u ↦ theta1 u τ') (c * w) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ c * z) c w := by
    simpa using (hasDerivAt_id w).const_mul c
  have h2 := (differentiable_theta1 hτ' (c * w)).hasDerivAt.comp w h1
  simpa only [Function.comp_def, mul_comm c] using h2.deriv

private lemma eq_zero_of_real_linear_combo_pi_tau {τ : ℂ} (hτ : 0 < τ.im) {x y : ℝ}
    (h : (x : ℂ) * Real.pi + (y : ℂ) * Real.pi * τ = 0) : x = 0 ∧ y = 0 := by
  have hlin : y • (piPeriodPair τ hτ).ω₁ + x • (piPeriodPair τ hτ).ω₂ = 0 := by
    simp only [piPeriodPair_ω₁, piPeriodPair_ω₂, Complex.real_smul]
    linear_combination h
  obtain ⟨hy, hx⟩ := LinearIndependent.pair_iff.mp (piPeriodPair τ hτ).indep y x hlin
  exact ⟨hx, hy⟩

private lemma frac_combo_not_mem_periodLattice {τ : ℂ} (hτ : 0 < τ.im) {d : ℕ} (hd : 0 < d)
    {a b : ℤ} (hnd : ¬ ((d : ℤ) ∣ a) ∨ ¬ ((d : ℤ) ∣ b)) :
    ((a : ℂ) * Real.pi + (b : ℂ) * Real.pi * τ) / (d : ℂ) ∉ periodLattice τ := by
  intro hmem
  rw [mem_periodLattice_iff] at hmem
  obtain ⟨m, n, hmn⟩ := hmem
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmul : (a : ℂ) * Real.pi + (b : ℂ) * Real.pi * τ =
      (d : ℂ) * ((m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ) := by
    have := congrArg (fun u ↦ (d : ℂ) * u) hmn
    rwa [mul_div_cancel₀ _ hd_ne] at this
  have h0 : (((a - (d : ℤ) * m : ℤ) : ℝ) : ℂ) * Real.pi +
      (((b - (d : ℤ) * n : ℤ) : ℝ) : ℂ) * Real.pi * τ = 0 := by
    push_cast
    linear_combination hmul
  obtain ⟨ha, hb⟩ := eq_zero_of_real_linear_combo_pi_tau hτ h0
  have ha' : (a - (d : ℤ) * m : ℤ) = 0 := by exact_mod_cast ha
  have hb' : (b - (d : ℤ) * n : ℤ) = 0 := by exact_mod_cast hb
  rcases hnd with h | h
  · exact h ⟨m, by omega⟩
  · exact h ⟨n, by omega⟩

private def halfPeriodCoords : Fin 4 → ℤ × ℤ :=
  ![(0, 0), (1, 0), (1, 1), (0, 1)]

private lemma halfPeriodZeros_eq_coords (τ : ℂ) (k : Fin 4) :
    halfPeriodZeros τ k =
      (((halfPeriodCoords k).1 : ℂ) * Real.pi +
        ((halfPeriodCoords k).2 : ℂ) * Real.pi * τ) / 2 := by
  fin_cases k
  · simp [halfPeriodZeros_zero, halfPeriodCoords]
  · simp [halfPeriodZeros_one, halfPeriodCoords]
  · simp [halfPeriodZeros_two, halfPeriodCoords]
  · simp [halfPeriodZeros_three, halfPeriodCoords]

/-- The four half-period representatives `halfPeriodZeros τ` form a complete system of pairwise
$\Lambda$-inequivalent zeros of $z \mapsto \theta_1(2z \mid \tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem isCompleteModPeriodZeroFamily_theta1_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    IsCompleteModPeriodZeroFamily τ (fun z ↦ theta1 (2 * z) τ) (halfPeriodZeros τ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff, halfPeriodZeros_eq_coords]
    exact ⟨(halfPeriodCoords k).1, (halfPeriodCoords k).2, by ring⟩
  · intro i j hij
    rw [ModPeriodEquiv_iff, halfPeriodZeros_eq_coords, halfPeriodZeros_eq_coords]
    set a₁ : ℤ := (halfPeriodCoords i).1
    set b₁ : ℤ := (halfPeriodCoords i).2
    set a₂ : ℤ := (halfPeriodCoords j).1
    set b₂ : ℤ := (halfPeriodCoords j).2
    have hdiff : ((a₁ : ℂ) * Real.pi + (b₁ : ℂ) * Real.pi * τ) / 2 -
        ((a₂ : ℂ) * Real.pi + (b₂ : ℂ) * Real.pi * τ) / 2 =
        (((a₁ - a₂ : ℤ) : ℂ) * Real.pi + ((b₁ - b₂ : ℤ) : ℂ) * Real.pi * τ) / ((2 : ℕ) : ℂ) := by
      push_cast; ring
    rw [hdiff]
    have hnd : ¬ ((2 : ℤ) ∣ (a₁ - a₂)) ∨ ¬ ((2 : ℤ) ∣ (b₁ - b₂)) := by
      fin_cases i <;> fin_cases j <;>
        simp_all [a₁, b₁, a₂, b₂, halfPeriodCoords]
    exact frac_combo_not_mem_periodLattice hτ two_pos hnd
  · intro w hw
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff] at hw
    obtain ⟨m, n, hmn⟩ := hw
    have hm_mod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hn_mod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm_mod with hm | hm <;> rcases hn_mod with hn | hn
    · refine ⟨0, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨m / 2, n / 2, ?_⟩)⟩
      have hm' : (m : ℂ) = 2 * ((m / 2 : ℤ) : ℂ) := by exact_mod_cast (by omega : m = 2 * (m / 2))
      have hn' : (n : ℂ) = 2 * ((n / 2 : ℤ) : ℂ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
      rw [halfPeriodZeros_zero, sub_zero]
      linear_combination (hmn + hm' * Real.pi + hn' * Real.pi * τ) / 2
    · refine ⟨3, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨m / 2, n / 2, ?_⟩)⟩
      have hm' : (m : ℂ) = 2 * ((m / 2 : ℤ) : ℂ) := by exact_mod_cast (by omega : m = 2 * (m / 2))
      have hn' : (n : ℂ) = 2 * ((n / 2 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
      rw [halfPeriodZeros_three]
      linear_combination (hmn + hm' * Real.pi + hn' * Real.pi * τ) / 2
    · refine ⟨1, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨m / 2, n / 2, ?_⟩)⟩
      have hm' : (m : ℂ) = 2 * ((m / 2 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : m = 2 * (m / 2) + 1)
      have hn' : (n : ℂ) = 2 * ((n / 2 : ℤ) : ℂ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
      rw [halfPeriodZeros_one]
      linear_combination (hmn + hm' * Real.pi + hn' * Real.pi * τ) / 2
    · refine ⟨2, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨m / 2, n / 2, ?_⟩)⟩
      have hm' : (m : ℂ) = 2 * ((m / 2 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : m = 2 * (m / 2) + 1)
      have hn' : (n : ℂ) = 2 * ((n / 2 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
      rw [halfPeriodZeros_two]
      linear_combination (hmn + hm' * Real.pi + hn' * Real.pi * τ) / 2

/-- Every zero of $z \mapsto \theta_1(2z \mid \tau)$ is simple when $\mathrm{Im}\,\tau > 0$. -/
theorem theta1_two_mul_simple_zeros {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ w : ℂ, theta1 (2 * w) τ = 0 → deriv (fun z ↦ theta1 (2 * z) τ) w ≠ 0 := by
  intro w hw
  rw [deriv_theta1_scale 2 w hτ]
  exact mul_ne_zero two_ne_zero
    (deriv_theta1_ne_zero_of_mem_periodLattice hτ ((theta1_eq_zero_iff (2 * w) hτ).mp hw))

/-- Derivative of $G(z) = \theta_1(2z \mid \tau)$ at $z = 0$:
$G'(0) = 2\,\theta_1'(0 \mid \tau)$. -/
theorem deriv_theta1_two_mul_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 (2 * z) τ) 0 = 2 * deriv (fun w ↦ theta1 w τ) 0 := by
  rw [deriv_theta1_scale 2 0 hτ, mul_zero]

/-- Derivative of $G(z) = \theta_1(2z \mid \tau)$ at $z = \pi/2$:
$G'(\pi/2) = -2\,\theta_1'(0 \mid \tau)$. -/
theorem deriv_theta1_two_mul_pi_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 (2 * z) τ) (Real.pi / 2) = -2 * deriv (fun w ↦ theta1 w τ) 0 := by
  rw [deriv_theta1_scale 2 (Real.pi / 2) hτ,
    show 2 * ((Real.pi : ℂ) / 2) = 0 + Real.pi by ring, deriv_theta1_add_pi 0 hτ]
  ring

/-- Derivative of $G(z) = \theta_1(2z \mid \tau)$ at $z = (\pi + \pi\tau)/2$:
$G'((\pi + \pi\tau)/2) = 2 q^{-1/2} \theta_1'(0 \mid \tau)$. -/
theorem deriv_theta1_two_mul_pi_add_pi_mul_tau_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 (2 * z) τ) ((Real.pi + Real.pi * τ) / 2) =
      2 * qPow τ (-1 / 2) * deriv (fun w ↦ theta1 w τ) 0 := by
  rw [deriv_theta1_scale 2 _ hτ,
    show 2 * (((Real.pi : ℂ) + Real.pi * τ) / 2) =
      ((1 : ℤ) : ℂ) * Real.pi + ((1 : ℤ) : ℂ) * Real.pi * τ by push_cast; ring,
    deriv_theta1_int_mul_pi_add_int_mul_pi_tau hτ 1 1]
  have h1 : (-1 : ℂ) ^ ((1 : ℤ) + 1) = 1 := by norm_num
  have h2 : (-((1 : ℤ) : ℂ) ^ 2 / 2 : ℂ) = -1 / 2 := by norm_num
  rw [h1, h2]; ring

/-- Derivative of $G(z) = \theta_1(2z \mid \tau)$ at $z = \pi\tau/2$:
$G'(\pi\tau/2) = -2 q^{-1/2} \theta_1'(0 \mid \tau)$. -/
theorem deriv_theta1_two_mul_pi_mul_tau_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 (2 * z) τ) (Real.pi * τ / 2) =
      -2 * qPow τ (-1 / 2) * deriv (fun w ↦ theta1 w τ) 0 := by
  rw [deriv_theta1_scale 2 _ hτ,
    show 2 * ((Real.pi : ℂ) * τ / 2) =
      ((0 : ℤ) : ℂ) * Real.pi + ((1 : ℤ) : ℂ) * Real.pi * τ by push_cast; ring,
    deriv_theta1_int_mul_pi_add_int_mul_pi_tau hτ 0 1]
  have h1 : (-1 : ℂ) ^ ((0 : ℤ) + 1) = -1 := by norm_num
  have h2 : (-((1 : ℤ) : ℂ) ^ 2 / 2 : ℂ) = -1 / 2 := by norm_num
  rw [h1, h2]; ring

/-! ### 2. Half-Period Decomposition Theorem, Vanishing Specialization, and Quartic Identity -/

private lemma theta1_two_mul_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (2 * z) τ = theta1 (2 * (z + Real.pi)) τ := by
  rw [show 2 * (z + Real.pi) = 2 * z + ((2 : ℤ) : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * τ by
      push_cast; ring,
    theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * z) hτ 2 0]
  have h1 : (-1 : ℂ) ^ ((2 : ℤ) + 0) = 1 := by norm_num
  rw [h1]; simp

private lemma theta1_two_mul_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (2 * z) τ =
      qParam τ ^ 2 * Complex.exp (8 * Complex.I * z) * theta1 (2 * (z + Real.pi * τ)) τ := by
  rw [show 2 * (z + Real.pi * τ) =
      2 * z + ((0 : ℤ) : ℂ) * Real.pi + ((2 : ℤ) : ℂ) * Real.pi * τ by push_cast; ring,
    theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * z) hτ 0 2]
  have h1 : (-1 : ℂ) ^ ((0 : ℤ) + 2) = 1 := by norm_num
  have hq : qParam τ ^ 2 * qPow τ (-((2 : ℤ) : ℂ) ^ 2 / 2) = 1 := by
    rw [← qPow_natCast, ← qPow_add, show ((2 : ℕ) : ℂ) + -((2 : ℤ) : ℂ) ^ 2 / 2 = 0 by norm_num,
      qPow_zero]
  have he : Complex.exp (8 * Complex.I * z) *
      Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * z)) = 1 := by
    rw [← Complex.exp_add,
      show 8 * Complex.I * z + -2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * z) = 0 by push_cast; ring,
      Complex.exp_zero]
  rw [h1, one_mul]
  linear_combination
    -theta1 (2 * z) τ * (Complex.exp (8 * Complex.I * z) *
      Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * z)) * hq + he)

/-- **Half-period decomposition theorem**: for an entire function $f$
satisfying $f(z) = f(z + \pi) = q^2 e^{8iz + 2iy} f(z + \pi\tau)$ and $\mathrm{Im}\,\tau > 0$,
for every $z \in \mathbb{C}$ with $\theta_1(2z \mid \tau) \neq 0$,
$$\frac{2\,\theta_1(y \mid \tau)\,f(z)}{\theta_1(2z \mid \tau)}
  = f(0)\,\frac{\theta_1(z+y \mid \tau)}{\theta_1(z \mid \tau)}
  - f\!\left(\frac{\pi}{2}\right)\frac{\theta_2(z+y \mid \tau)}{\theta_2(z \mid \tau)}
  + q^{1/2} f\!\left(\frac{\pi+\pi\tau}{2}\right)
    \frac{e^{iy}\theta_3(z+y \mid \tau)}{\theta_3(z \mid \tau)}
  - q^{1/2} f\!\left(\frac{\pi\tau}{2}\right)
    \frac{e^{iy}\theta_4(z+y \mid \tau)}{\theta_4(z \mid \tau)}.$$ -/
theorem theta_half_period_decomposition {f : ℂ → ℂ} {y z τ : ℂ} (hτ : 0 < τ.im)
    (hf : Differentiable ℂ f)
    (hpi : ∀ w : ℂ, f w = f (w + Real.pi))
    (htau : ∀ w : ℂ, f w =
      qParam τ ^ 2 * Complex.exp (8 * Complex.I * w + 2 * Complex.I * y) * f (w + Real.pi * τ))
    (hz : theta1 (2 * z) τ ≠ 0) :
    2 * theta1 y τ * f z / theta1 (2 * z) τ =
      f 0 * (theta1 (z + y) τ / theta1 z τ) -
        f (Real.pi / 2) * (theta2 (z + y) τ / theta2 z τ) +
        qPow τ (1 / 2) * f ((Real.pi + Real.pi * τ) / 2) *
          (Complex.exp (Complex.I * y) * theta3 (z + y) τ / theta3 z τ) -
        qPow τ (1 / 2) * f (Real.pi * τ / 2) *
          (Complex.exp (Complex.I * y) * theta4 (z + y) τ / theta4 z τ) := by
  have hG : Differentiable ℂ (fun w ↦ theta1 (2 * w) τ) :=
    (differentiable_theta1 hτ).comp ((differentiable_const (2 : ℂ)).mul differentiable_id)
  have hc₂ : ∀ w : ℂ, qParam τ ^ 2 * Complex.exp (8 * Complex.I * w) ≠ 0 := fun w ↦
    mul_ne_zero (pow_ne_zero 2 (qParam_ne_zero τ)) (Complex.exp_ne_zero _)
  have hdec := theta1_quotient_decomposition_general (F := f) (G := fun w ↦ theta1 (2 * w) τ)
    (y := y) (a := halfPeriodZeros τ) hτ hf hG one_ne_zero hc₂
    (fun w ↦ by simpa using hpi w) (fun w ↦ by rw [htau w, Complex.exp_add]; ring)
    (fun w ↦ by simpa using theta1_two_mul_add_pi w hτ)
    (fun w ↦ theta1_two_mul_add_pi_mul_tau w hτ)
    (theta1_two_mul_simple_zeros hτ) (isCompleteModPeriodZeroFamily_theta1_two_mul hτ) hz
  rw [Fin.sum_univ_four, halfPeriodZeros_zero, halfPeriodZeros_one, halfPeriodZeros_two,
    halfPeriodZeros_three, deriv_theta1_two_mul_zero hτ, deriv_theta1_two_mul_pi_div_two hτ,
    deriv_theta1_two_mul_pi_add_pi_mul_tau_div_two hτ,
    deriv_theta1_two_mul_pi_mul_tau_div_two hτ] at hdec
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hq_inv : (qPow τ (-1 / 2))⁻¹ = qPow τ (1 / 2) := by rw [← qPow_neg]; congr 1; ring
  have hq8 : qPow τ (-1 / 8) ≠ 0 := qPow_ne_zero _ _
  have hq2 : qPow τ (-1 / 2) ≠ 0 := qPow_ne_zero _ _
  have hez : Complex.exp (Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hexp_split : Complex.exp (Complex.I * (z + y)) =
      Complex.exp (Complex.I * z) * Complex.exp (Complex.I * y) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hmul := congrArg (fun u ↦ 2 * deriv (fun w ↦ theta1 w τ) 0 * u) hdec
  have hlhs : 2 * deriv (fun w ↦ theta1 w τ) 0 *
      (f z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * theta1 (2 * z) τ)) =
      2 * theta1 y τ * f z / theta1 (2 * z) τ := by field_simp [hd0, hz]
  rw [hlhs] at hmul
  rw [hmul, mul_add, mul_add, mul_add]
  have ht0 : 2 * deriv (fun w ↦ theta1 w τ) 0 *
      (f 0 * theta1 (z + y - 0) τ / (2 * deriv (fun w ↦ theta1 w τ) 0 * theta1 (z - 0) τ)) =
      f 0 * (theta1 (z + y) τ / theta1 z τ) := by simp only [sub_zero]; field_simp [hd0]
  have ht1 : 2 * deriv (fun w ↦ theta1 w τ) 0 *
      (f (Real.pi / 2) * theta1 (z + y - Real.pi / 2) τ /
        (-2 * deriv (fun w ↦ theta1 w τ) 0 * theta1 (z - Real.pi / 2) τ)) =
      -(f (Real.pi / 2) * (theta2 (z + y) τ / theta2 z τ)) := by
    rw [theta1_sub_pi_div_two (z + y) hτ, theta1_sub_pi_div_two z hτ]; field_simp [hd0]
  have ht2 : 2 * deriv (fun w ↦ theta1 w τ) 0 *
      (f ((Real.pi + Real.pi * τ) / 2) * theta1 (z + y - (Real.pi + Real.pi * τ) / 2) τ /
        (2 * qPow τ (-1 / 2) * deriv (fun w ↦ theta1 w τ) 0 *
          theta1 (z - (Real.pi + Real.pi * τ) / 2) τ)) =
      qPow τ (1 / 2) * f ((Real.pi + Real.pi * τ) / 2) *
        (Complex.exp (Complex.I * y) * theta3 (z + y) τ / theta3 z τ) := by
    rw [theta1_sub_pi_add_pi_mul_tau_div_two (z + y) hτ,
      theta1_sub_pi_add_pi_mul_tau_div_two z hτ, hexp_split, ← hq_inv]
    set c : ℂ := 2 * deriv (fun w ↦ theta1 w τ) 0 * (-qPow τ (-1 / 8)) * Complex.exp (Complex.I * z)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd0)
      (neg_ne_zero.mpr hq8)) hez
    have hnum : 2 * deriv (fun w ↦ theta1 w τ) 0 *
        (f ((Real.pi + Real.pi * τ) / 2) *
          (-qPow τ (-1 / 8) * (Complex.exp (Complex.I * z) * Complex.exp (Complex.I * y)) *
            theta3 (z + y) τ)) =
        c * (f ((Real.pi + Real.pi * τ) / 2) * (Complex.exp (Complex.I * y) * theta3 (z + y) τ)) :=
      by dsimp only [c]; ring
    have hden : 2 * qPow τ (-1 / 2) * deriv (fun w ↦ theta1 w τ) 0 *
        (-qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta3 z τ) =
        c * (qPow τ (-1 / 2) * theta3 z τ) := by dsimp only [c]; ring
    rw [← mul_div_assoc, hnum, hden, mul_div_mul_left _ _ hc]
    ring
  have ht3 : 2 * deriv (fun w ↦ theta1 w τ) 0 *
      (f (Real.pi * τ / 2) * theta1 (z + y - Real.pi * τ / 2) τ /
        (-2 * qPow τ (-1 / 2) * deriv (fun w ↦ theta1 w τ) 0 *
          theta1 (z - Real.pi * τ / 2) τ)) =
      -(qPow τ (1 / 2) * f (Real.pi * τ / 2) *
        (Complex.exp (Complex.I * y) * theta4 (z + y) τ / theta4 z τ)) := by
    rw [theta1_sub_pi_mul_tau_div_two (z + y) hτ, theta1_sub_pi_mul_tau_div_two z hτ, hexp_split,
      ← hq_inv]
    set c : ℂ := 2 * deriv (fun w ↦ theta1 w τ) 0 *
      (-Complex.I * qPow τ (-1 / 8)) * Complex.exp (Complex.I * z)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd0)
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hq8)) hez
    have hnum : 2 * deriv (fun w ↦ theta1 w τ) 0 *
        (f (Real.pi * τ / 2) *
          (-Complex.I * qPow τ (-1 / 8) *
            (Complex.exp (Complex.I * z) * Complex.exp (Complex.I * y)) * theta4 (z + y) τ)) =
        c * (f (Real.pi * τ / 2) * (Complex.exp (Complex.I * y) * theta4 (z + y) τ)) := by
      dsimp only [c]; ring
    have hden : -2 * qPow τ (-1 / 2) * deriv (fun w ↦ theta1 w τ) 0 *
        (-Complex.I * qPow τ (-1 / 8) * Complex.exp (Complex.I * z) * theta4 z τ) =
        c * (-qPow τ (-1 / 2) * theta4 z τ) := by dsimp only [c]; ring
    rw [← mul_div_assoc, hnum, hden, mul_div_mul_left _ _ hc]
    ring
  rw [ht0, ht1, ht2, ht3]; ring

private lemma theta1_two_mul_pi_div_four_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (2 * ((Real.pi : ℂ) / 4)) τ ≠ 0 := by
  rw [show 2 * ((Real.pi : ℂ) / 4) = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
  exact theta2_zero_ne_zero hτ

private lemma halfPeriod_theta_ne_zero_at_pi_div_four {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (Real.pi / 4) τ ≠ 0 ∧ theta2 (Real.pi / 4) τ ≠ 0 ∧
      theta3 (Real.pi / 4) τ ≠ 0 ∧ theta4 (Real.pi / 4) τ ≠ 0 := by
  have h1 : theta1 (Real.pi / 4) τ ≠ 0 := by
    rw [ne_eq, theta1_eq_zero_iff _ hτ]
    have h := frac_combo_not_mem_periodLattice hτ (d := 4) (by norm_num) (a := 1) (b := 0)
      (Or.inl (by omega))
    simpa using h
  have h2 : theta2 (Real.pi / 4) τ ≠ 0 := by
    rw [ne_eq, theta2_eq_zero_iff _ hτ]
    have h := frac_combo_not_mem_periodLattice hτ (d := 4) (by norm_num) (a := 3) (b := 0)
      (Or.inl (by omega))
    convert h using 1; push_cast; ring
  have h3 : theta3 (Real.pi / 4) τ ≠ 0 := by
    rw [ne_eq, theta3_eq_zero_iff _ hτ]
    have h := frac_combo_not_mem_periodLattice hτ (d := 4) (by norm_num) (a := 3) (b := 2)
      (Or.inl (by omega))
    convert h using 1; push_cast; ring
  have h4 : theta4 (Real.pi / 4) τ ≠ 0 := by
    rw [ne_eq, theta4_eq_zero_iff _ hτ]
    have h := frac_combo_not_mem_periodLattice hτ (d := 4) (by norm_num) (a := 1) (b := 2)
      (Or.inl (by omega))
    convert h using 1; push_cast; ring
  exact ⟨h1, h2, h3, h4⟩

/-- **Half-period vanishing theorem**: for an entire function $f$
satisfying $f(z) = f(z + \pi) = q^2 e^{8iz} f(z + \pi\tau)$ and $\mathrm{Im}\,\tau > 0$,
$$f(0) - f\!\left(\frac{\pi}{2}\right) + q^{1/2} f\!\left(\frac{\pi + \pi\tau}{2}\right)
  - q^{1/2} f\!\left(\frac{\pi\tau}{2}\right) = 0.$$ -/
theorem theta_half_period_sum_eq_zero {f : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hf : Differentiable ℂ f)
    (hpi : ∀ w : ℂ, f w = f (w + Real.pi))
    (htau : ∀ w : ℂ, f w = qParam τ ^ 2 * Complex.exp (8 * Complex.I * w) * f (w + Real.pi * τ)) :
    f 0 - f (Real.pi / 2) + qPow τ (1 / 2) * f ((Real.pi + Real.pi * τ) / 2) -
      qPow τ (1 / 2) * f (Real.pi * τ / 2) = 0 := by
  have h := theta_half_period_decomposition (f := f) (y := 0) (z := Real.pi / 4) hτ hf hpi
    (fun w ↦ by simpa using htau w) (theta1_two_mul_pi_div_four_ne_zero hτ)
  obtain ⟨h1, h2, h3, h4⟩ := halfPeriod_theta_ne_zero_at_pi_div_four hτ
  simp only [theta1_zero, mul_zero, zero_mul, zero_div, add_zero, Complex.exp_zero, one_mul,
    div_self h1, div_self h2, div_self h3, div_self h4, mul_one] at h
  exact h.symm

/-- **Four-term quartic theta identity** (`Fin 4` form, ): for
$\mathrm{Im}\,\tau > 0$ and $y : \mathrm{Fin}\,4 \to \mathbb{C}$ with $\sum_{j=0}^3 y_j = 0$,
$$\prod_{j=0}^3 \theta_1(y_j \mid \tau) - \prod_{j=0}^3 \theta_2(y_j \mid \tau)
  + \prod_{j=0}^3 \theta_3(y_j \mid \tau) - \prod_{j=0}^3 \theta_4(y_j \mid \tau) = 0.$$ -/
theorem prod_theta1_sub_prod_theta2_add_prod_theta3_sub_prod_theta4_eq_zero
    {τ : ℂ} (hτ : 0 < τ.im) {y : Fin 4 → ℂ} (hy : ∑ j : Fin 4, y j = 0) :
    (∏ j : Fin 4, theta1 (y j) τ) - (∏ j : Fin 4, theta2 (y j) τ) +
      (∏ j : Fin 4, theta3 (y j) τ) - (∏ j : Fin 4, theta4 (y j) τ) = 0 := by
  let f : ℂ → ℂ := fun w ↦ ∏ j : Fin 4, theta1 (w + y j) τ
  have hf : Differentiable ℂ f := by
    have h1 : f = fun w ↦ theta1 (w + y 0) τ * theta1 (w + y 1) τ * theta1 (w + y 2) τ *
        theta1 (w + y 3) τ := by
      ext w; simp [f, Fin.prod_univ_four]
    rw [h1]
    have hd : ∀ j : Fin 4, Differentiable ℂ (fun w ↦ theta1 (w + y j) τ) := fun j ↦
      (differentiable_theta1 hτ).comp (differentiable_id.add (differentiable_const (y j)))
    exact (((hd 0).mul (hd 1)).mul (hd 2)).mul (hd 3)
  have hpi : ∀ w : ℂ, f w = f (w + Real.pi) := fun w ↦ by
    dsimp only [f]
    have hprod : (∏ j : Fin 4, theta1 (w + Real.pi + y j) τ) =
        ∏ j : Fin 4, -theta1 (w + y j) τ :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [show w + Real.pi + y j = (w + y j) + Real.pi by ring, theta1_add_pi _ hτ]
    rw [hprod, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]; norm_num
  have htau : ∀ w : ℂ,
      f w = qParam τ ^ 2 * Complex.exp (8 * Complex.I * w) * f (w + Real.pi * τ) := fun w ↦ by
    dsimp only [f]
    have hprod : (∏ j : Fin 4, theta1 (w + y j) τ) =
        ∏ j : Fin 4, (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * (w + y j))) *
          theta1 (w + Real.pi * τ + y j) τ :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [show w + Real.pi * τ + y j = (w + y j) + Real.pi * τ by ring]
        exact theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (w + y j) hτ
    rw [hprod, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_sum]
    have hq4 : (-qPow τ (1 / 2)) ^ 4 = qParam τ ^ 2 := by
      rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, qPow_pow,
        show ((4 : ℕ) : ℂ) * (1 / 2) = ((2 : ℕ) : ℂ) by norm_num, qPow_natCast]
    have hsum : (∑ j : Fin 4, 2 * Complex.I * (w + y j)) = 8 * Complex.I * w := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hy, add_zero]; push_cast; ring
    rw [hq4, hsum]
  have hmain := theta_half_period_sum_eq_zero hτ hf hpi htau
  have hf0 : f 0 = ∏ j : Fin 4, theta1 (y j) τ := by simp [f]
  have hf1 : f (Real.pi / 2) = ∏ j : Fin 4, theta2 (y j) τ :=
    Finset.prod_congr rfl fun j _ ↦ by rw [add_comm, theta1_add_pi_div_two_all]
  have hsum_negI : (∑ j : Fin 4, -Complex.I * y j) = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
  have hq_cancel : qPow τ (1 / 2) * qPow τ (-1 / 8) ^ 4 = 1 := by
    rw [qPow_pow, ← qPow_add,
      show (1 / 2 : ℂ) + ((4 : ℕ) : ℂ) * (-1 / 8) = 0 by norm_num, qPow_zero]
  have hf2 : qPow τ (1 / 2) * f ((Real.pi + Real.pi * τ) / 2) = ∏ j : Fin 4, theta3 (y j) τ := by
    dsimp only [f]
    have hprod : (∏ j : Fin 4, theta1 ((Real.pi + Real.pi * τ) / 2 + y j) τ) =
        ∏ j : Fin 4, (qPow τ (-1 / 8) * Complex.exp (-Complex.I * y j)) * theta3 (y j) τ :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [add_comm, theta1_add_pi_add_pi_mul_tau_div_two (y j) hτ]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum, hsum_negI, Complex.exp_zero, mul_one,
      ← mul_assoc, hq_cancel, one_mul]
  have hf3 : qPow τ (1 / 2) * f (Real.pi * τ / 2) = ∏ j : Fin 4, theta4 (y j) τ := by
    dsimp only [f]
    have hprod : (∏ j : Fin 4, theta1 (Real.pi * τ / 2 + y j) τ) =
        ∏ j : Fin 4, (Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * y j)) *
          theta4 (y j) τ :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [add_comm, theta1_add_pi_mul_tau_div_two (y j) hτ]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_sum, hsum_negI, Complex.exp_zero, mul_one]
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by simp [Complex.I_sq]
    rw [hI4, one_mul, ← mul_assoc, hq_cancel, one_mul]
  rwa [hf0, hf1, hf2, hf3] at hmain

/-- **Four-term quartic theta identity** (explicit 4-variable form, ):
for $\mathrm{Im}\,\tau > 0$ and $y_1 + y_2 + y_3 + y_4 = 0$,
$$\theta_1(y_1\mid\tau)\theta_1(y_2\mid\tau)\theta_1(y_3\mid\tau)\theta_1(y_4\mid\tau)
  - \theta_2(y_1\mid\tau)\theta_2(y_2\mid\tau)\theta_2(y_3\mid\tau)\theta_2(y_4\mid\tau)$$
$$+ \theta_3(y_1\mid\tau)\theta_3(y_2\mid\tau)\theta_3(y_3\mid\tau)\theta_3(y_4\mid\tau)
  - \theta_4(y_1\mid\tau)\theta_4(y_2\mid\tau)\theta_4(y_3\mid\tau)\theta_4(y_4\mid\tau) = 0.$$ -/
theorem theta1_prod_four_identity {y₁ y₂ y₃ y₄ τ : ℂ} (hτ : 0 < τ.im)
    (hy : y₁ + y₂ + y₃ + y₄ = 0) :
    theta1 y₁ τ * theta1 y₂ τ * theta1 y₃ τ * theta1 y₄ τ -
      theta2 y₁ τ * theta2 y₂ τ * theta2 y₃ τ * theta2 y₄ τ +
      theta3 y₁ τ * theta3 y₂ τ * theta3 y₃ τ * theta3 y₄ τ -
      theta4 y₁ τ * theta4 y₂ τ * theta4 y₃ τ * theta4 y₄ τ = 0 := by
  have hsum : ∑ j : Fin 4, (![y₁, y₂, y₃, y₄] : Fin 4 → ℂ) j = 0 := by
    rw [Fin.sum_univ_four]; simpa [add_assoc] using hy
  have h := prod_theta1_sub_prod_theta2_add_prod_theta3_sub_prod_theta4_eq_zero hτ hsum
  simp only [Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h
  exact h

/-! ### 3. Cubic-Modulus Identity (Repaired Eq. 3.5) and Source Erratum Counterexample -/

private lemma im_three_mul {τ : ℂ} (hτ : 0 < τ.im) : 0 < (3 * τ).im := by
  simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hτ

/-- **Cubic-modulus theta identity** (repaired ): for $\mathrm{Im}\,\tau > 0$
and $y, z \in \mathbb{C}$ with $\theta_1(2z \mid \tau) \neq 0$,
$$\frac{\theta_2(y\mid\tau)\,\theta_2(z+y\mid\tau)\,\theta_2(0\mid 3\tau)}{\theta_2(z\mid\tau)}
  + \frac{\theta_4(y\mid\tau)\,\theta_4(z+y\mid\tau)\,\theta_4(0\mid 3\tau)}{\theta_4(z\mid\tau)}$$
$$= \frac{2\,\theta_1(y\mid\tau)\,\theta_1(z+y\mid\tau)\,\theta_1(3z\mid 3\tau)}
  {\theta_1(2z\mid\tau)}
  + \frac{\theta_3(y\mid\tau)\,\theta_3(z+y\mid\tau)\,\theta_3(0\mid 3\tau)}
  {\theta_3(z\mid\tau)}.$$ -/
theorem theta_triple_modulus_identity {y z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 (2 * z) τ ≠ 0) :
    theta2 y τ * theta2 (z + y) τ * theta2 0 (3 * τ) / theta2 z τ +
        theta4 y τ * theta4 (z + y) τ * theta4 0 (3 * τ) / theta4 z τ =
      2 * theta1 y τ * theta1 (z + y) τ * theta1 (3 * z) (3 * τ) / theta1 (2 * z) τ +
        theta3 y τ * theta3 (z + y) τ * theta3 0 (3 * τ) / theta3 z τ := by
  have h3τ : 0 < (3 * τ).im := im_three_mul hτ
  let f : ℂ → ℂ := fun w ↦ theta1 (w + y) τ * theta1 (3 * w) (3 * τ)
  have hf : Differentiable ℂ f :=
    ((differentiable_theta1 hτ).comp (differentiable_id.add (differentiable_const y))).mul
      ((differentiable_theta1 h3τ).comp ((differentiable_const (3 : ℂ)).mul differentiable_id))
  have hpi : ∀ w : ℂ, f w = f (w + Real.pi) := fun w ↦ by
    dsimp only [f]
    have h1 : theta1 (w + Real.pi + y) τ = -theta1 (w + y) τ := by
      rw [show w + Real.pi + y = (w + y) + Real.pi by ring, theta1_add_pi _ hτ]
    have h2 : theta1 (3 * (w + Real.pi)) (3 * τ) = -theta1 (3 * w) (3 * τ) := by
      rw [show 3 * (w + Real.pi) = 3 * w + ((3 : ℤ) : ℂ) * Real.pi +
            ((0 : ℤ) : ℂ) * Real.pi * (3 * τ) by push_cast; ring,
        theta1_add_int_mul_pi_add_int_mul_pi_tau (3 * w) h3τ 3 0]
      have hsign : (-1 : ℂ) ^ ((3 : ℤ) + 0) = -1 := by norm_num
      rw [hsign]; simp
    rw [h1, h2]; ring
  have htau : ∀ w : ℂ, f w =
      qParam τ ^ 2 * Complex.exp (8 * Complex.I * w + 2 * Complex.I * y) *
        f (w + Real.pi * τ) := fun w ↦ by
    dsimp only [f]
    have h1 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (w + y) hτ
    have h2 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (3 * w) h3τ
    rw [show (w + y) + Real.pi * τ = w + Real.pi * τ + y by ring] at h1
    rw [show 3 * w + Real.pi * (3 * τ) = 3 * (w + Real.pi * τ) by ring] at h2
    have hq : qPow τ (1 / 2) * qPow (3 * τ) (1 / 2) = qParam τ ^ 2 := by
      rw [qPow_mul_tau, ← qPow_add, show (1 / 2 : ℂ) + 3 * (1 / 2) = ((2 : ℕ) : ℂ) by norm_num,
        qPow_natCast]
    have he : Complex.exp (2 * Complex.I * (w + y)) * Complex.exp (2 * Complex.I * (3 * w)) =
        Complex.exp (8 * Complex.I * w + 2 * Complex.I * y) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc theta1 (w + y) τ * theta1 (3 * w) (3 * τ)
        = (qPow τ (1 / 2) * qPow (3 * τ) (1 / 2)) *
            (Complex.exp (2 * Complex.I * (w + y)) * Complex.exp (2 * Complex.I * (3 * w))) *
            (theta1 (w + Real.pi * τ + y) τ * theta1 (3 * (w + Real.pi * τ)) (3 * τ)) := by
          rw [h1, h2]; ring
      _ = _ := by rw [hq, he]
  have hdec := theta_half_period_decomposition hτ hf hpi htau hz
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f (Real.pi / 2) = -theta2 y τ * theta2 0 (3 * τ) := by
    dsimp only [f]
    rw [show Real.pi / 2 + y = y + Real.pi / 2 by ring, theta1_add_pi_div_two_all,
      show 3 * ((Real.pi : ℂ) / 2) = (0 + Real.pi / 2) + Real.pi by ring,
      theta1_add_pi _ h3τ, theta1_add_pi_div_two_all]; ring
  have hq3 : qPow τ (1 / 2) * qPow τ (-1 / 8) * qPow (3 * τ) (-1 / 8) = 1 := by
    rw [qPow_mul_tau, ← qPow_add, ← qPow_add,
      show (1 / 2 : ℂ) + -1 / 8 + 3 * (-1 / 8) = 0 by norm_num, qPow_zero]
  have he : Complex.exp (-Complex.I * y) * Complex.exp (Complex.I * y) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * y + Complex.I * y = 0 by ring, Complex.exp_zero]
  have hf2 : qPow τ (1 / 2) * f ((Real.pi + Real.pi * τ) / 2) * Complex.exp (Complex.I * y) =
      -theta3 y τ * theta3 0 (3 * τ) := by
    dsimp only [f]
    rw [add_comm ((Real.pi + Real.pi * τ) / 2) y, theta1_add_pi_add_pi_mul_tau_div_two y hτ,
      show 3 * (((Real.pi : ℂ) + Real.pi * τ) / 2) =
        (0 + (Real.pi + Real.pi * (3 * τ)) / 2) + Real.pi by ring,
      theta1_add_pi _ h3τ, theta1_add_pi_add_pi_mul_tau_div_two 0 h3τ]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    calc qPow τ (1 / 2) *
          (qPow τ (-1 / 8) * Complex.exp (-Complex.I * y) * theta3 y τ *
            -(qPow (3 * τ) (-1 / 8) * theta3 0 (3 * τ))) * Complex.exp (Complex.I * y)
        = -(qPow τ (1 / 2) * qPow τ (-1 / 8) * qPow (3 * τ) (-1 / 8)) *
            (Complex.exp (-Complex.I * y) * Complex.exp (Complex.I * y)) *
            theta3 y τ * theta3 0 (3 * τ) := by ring
      _ = -theta3 y τ * theta3 0 (3 * τ) := by rw [hq3, he]; ring
  have hf3 : qPow τ (1 / 2) * f (Real.pi * τ / 2) * Complex.exp (Complex.I * y) =
      -theta4 y τ * theta4 0 (3 * τ) := by
    dsimp only [f]
    rw [add_comm (Real.pi * τ / 2) y, theta1_add_pi_mul_tau_div_two y hτ,
      show 3 * ((Real.pi : ℂ) * τ / 2) = 0 + Real.pi * (3 * τ) / 2 by ring,
      theta1_add_pi_mul_tau_div_two 0 h3τ]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    calc qPow τ (1 / 2) *
          (Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * y) * theta4 y τ *
            (Complex.I * qPow (3 * τ) (-1 / 8) * theta4 0 (3 * τ))) * Complex.exp (Complex.I * y)
        = (Complex.I ^ 2) * (qPow τ (1 / 2) * qPow τ (-1 / 8) * qPow (3 * τ) (-1 / 8)) *
            (Complex.exp (-Complex.I * y) * Complex.exp (Complex.I * y)) *
            theta4 y τ * theta4 0 (3 * τ) := by ring
      _ = -theta4 y τ * theta4 0 (3 * τ) := by rw [Complex.I_sq, hq3, he]; ring
  have hdec' : 2 * theta1 y τ * (theta1 (z + y) τ * theta1 (3 * z) (3 * τ)) / theta1 (2 * z) τ =
      -f (Real.pi / 2) * (theta2 (z + y) τ / theta2 z τ) +
        (qPow τ (1 / 2) * f ((Real.pi + Real.pi * τ) / 2) * Complex.exp (Complex.I * y)) *
          (theta3 (z + y) τ / theta3 z τ) -
        (qPow τ (1 / 2) * f (Real.pi * τ / 2) * Complex.exp (Complex.I * y)) *
          (theta4 (z + y) τ / theta4 z τ) := by
    rw [hf0, zero_mul, zero_sub] at hdec; linear_combination hdec
  rw [hf1, hf2, hf3] at hdec'; linear_combination -hdec'

private lemma theta2_zero_I_mul_real_eq (t : ℝ) :
    (theta2 0 (Complex.I * (t : ℂ))).re =
      2 * ∑' n : ℕ, Real.exp (-2 * Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) * t) := by
  have hterm : ∀ n : ℕ,
      qPow (Complex.I * (t : ℂ)) (((2 * (n : ℂ) + 1) ^ 2) / 8) *
          Complex.cos ((2 * (n : ℂ) + 1) * 0) =
        ((Real.exp (-2 * Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) * t) : ℝ) : ℂ) := by
    intro n
    simp only [mul_zero, Complex.cos_zero, mul_one, qPow_def, Complex.ofReal_exp]
    congr 1; push_cast
    linear_combination (2 * (Real.pi : ℂ) * (((2 * (n : ℂ) + 1) ^ 2) / 8) * (t : ℂ)) *
      Complex.I_sq
  rw [theta2_def, tsum_congr hterm, ← Complex.ofReal_tsum]; simp

private lemma theta2_zero_I_ne_theta2_zero_two_I :
    theta2 0 Complex.I ≠ theta2 0 (2 * Complex.I) := by
  intro heq
  have h1 : (theta2 0 Complex.I).re =
      2 * ∑' n : ℕ, Real.exp (-2 * Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) * 1) := by
    simpa using theta2_zero_I_mul_real_eq 1
  have h2 : (theta2 0 (2 * Complex.I)).re =
      2 * ∑' n : ℕ, Real.exp (-2 * Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) * 2) := by
    simpa [mul_comm] using theta2_zero_I_mul_real_eq 2
  have hre := congrArg Complex.re heq
  rw [h1, h2] at hre
  have hs_iff : ∀ {t : ℝ}, 0 < t →
      Summable fun n : ℕ ↦ Real.exp (-2 * Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) * t) := by
    intro t ht
    refine (summable_norm_theta2_term 0 (by simpa using ht : 0 < (Complex.I * (t : ℂ)).im)).congr
      fun n ↦ ?_
    have hqpow : qPow (Complex.I * (t : ℂ)) (((2 * (n : ℂ) + 1) ^ 2) / 8) =
        ((Real.exp (-2 * Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) * t) : ℝ) : ℂ) := by
      rw [qPow_def, Complex.ofReal_exp]; congr 1; push_cast
      linear_combination (2 * (Real.pi : ℂ) * (((2 * (n : ℂ) + 1) ^ 2) / 8) * (t : ℂ)) *
        Complex.I_sq
    simp only [mul_zero, Complex.cos_zero, mul_one, hqpow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlt : (∑' n : ℕ, Real.exp (-2 * Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) * 2)) <
      ∑' n : ℕ, Real.exp (-2 * Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) * 1) := by
    refine (hs_iff zero_lt_two).tsum_lt_tsum (i := 0) (fun n ↦ Real.exp_le_exp.mpr ?_)
      (Real.exp_lt_exp.mpr ?_) (hs_iff zero_lt_one)
    · have hpos : 0 < Real.pi * (((2 * (n : ℝ) + 1) ^ 2) / 8) := by positivity
      linarith
    · norm_num; linarith [Real.pi_pos]
  linarith

/-- **Counterexample to the printed denominator in the cubic-modulus identity**: at $\tau = i$
and $z = y = \pi/4$, both $\theta_1(2z \mid \tau)$ and
$\theta_1(2z \mid 2\tau)$ are nonzero, yet replacing $\theta_1(2z \mid \tau)$ by
$\theta_1(2z \mid 2\tau)$ violates the identity. -/
theorem theta_triple_modulus_source_denom_counterexample :
    0 < Complex.I.im ∧
      theta1 (2 * ((Real.pi : ℂ) / 4)) Complex.I ≠ 0 ∧
      theta1 (2 * ((Real.pi : ℂ) / 4)) (2 * Complex.I) ≠ 0 ∧
      theta2 (Real.pi / 4) Complex.I * theta2 (Real.pi / 4 + Real.pi / 4) Complex.I *
            theta2 0 (3 * Complex.I) / theta2 (Real.pi / 4) Complex.I +
          theta4 (Real.pi / 4) Complex.I * theta4 (Real.pi / 4 + Real.pi / 4) Complex.I *
            theta4 0 (3 * Complex.I) / theta4 (Real.pi / 4) Complex.I ≠
        2 * theta1 (Real.pi / 4) Complex.I * theta1 (Real.pi / 4 + Real.pi / 4) Complex.I *
            theta1 (3 * ((Real.pi : ℂ) / 4)) (3 * Complex.I) /
            theta1 (2 * ((Real.pi : ℂ) / 4)) (2 * Complex.I) +
          theta3 (Real.pi / 4) Complex.I * theta3 (Real.pi / 4 + Real.pi / 4) Complex.I *
            theta3 0 (3 * Complex.I) / theta3 (Real.pi / 4) Complex.I := by
  have hI : 0 < Complex.I.im := by simp
  have h2I : 0 < (2 * Complex.I).im := by simp
  have h3I : 0 < (3 * Complex.I).im := by simp
  have hz1 : theta1 (2 * ((Real.pi : ℂ) / 4)) Complex.I ≠ 0 :=
    theta1_two_mul_pi_div_four_ne_zero hI
  have hz2 : theta1 (2 * ((Real.pi : ℂ) / 4)) (2 * Complex.I) ≠ 0 :=
    theta1_two_mul_pi_div_four_ne_zero h2I
  refine ⟨hI, hz1, hz2, fun hbad ↦ ?_⟩
  have hgood := theta_triple_modulus_identity (y := Real.pi / 4) (z := Real.pi / 4) hI hz1
  have hfrac :
      2 * theta1 (Real.pi / 4) Complex.I * theta1 (Real.pi / 4 + Real.pi / 4) Complex.I *
          theta1 (3 * ((Real.pi : ℂ) / 4)) (3 * Complex.I) /
          theta1 (2 * ((Real.pi : ℂ) / 4)) Complex.I =
        2 * theta1 (Real.pi / 4) Complex.I * theta1 (Real.pi / 4 + Real.pi / 4) Complex.I *
          theta1 (3 * ((Real.pi : ℂ) / 4)) (3 * Complex.I) /
          theta1 (2 * ((Real.pi : ℂ) / 4)) (2 * Complex.I) := by
    linear_combination hbad - hgood
  have hnum_ne :
      2 * theta1 (Real.pi / 4) Complex.I * theta1 (Real.pi / 4 + Real.pi / 4) Complex.I *
          theta1 (3 * ((Real.pi : ℂ) / 4)) (3 * Complex.I) ≠ 0 := by
    have h1 := (halfPeriod_theta_ne_zero_at_pi_div_four hI).1
    have h2 : theta1 (Real.pi / 4 + Real.pi / 4) Complex.I ≠ 0 := by
      rw [show (Real.pi : ℂ) / 4 + Real.pi / 4 = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
      exact theta2_zero_ne_zero hI
    have h3 : theta1 (3 * ((Real.pi : ℂ) / 4)) (3 * Complex.I) ≠ 0 := by
      rw [ne_eq, theta1_eq_zero_iff _ h3I]
      have h := frac_combo_not_mem_periodLattice h3I (d := 4) (by norm_num) (a := 3) (b := 0)
        (Or.inl (by omega))
      convert h using 1; push_cast; ring
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) h3
  have hden_eq : theta1 (2 * ((Real.pi : ℂ) / 4)) Complex.I =
      theta1 (2 * ((Real.pi : ℂ) / 4)) (2 * Complex.I) := by
    rw [div_eq_mul_inv, div_eq_mul_inv] at hfrac
    exact inv_injective (mul_left_cancel₀ hnum_ne hfrac)
  rw [show 2 * ((Real.pi : ℂ) / 4) = 0 + Real.pi / 2 by ring,
    theta1_add_pi_div_two_all, theta1_add_pi_div_two_all] at hden_eq
  exact theta2_zero_I_ne_theta2_zero_two_I hden_eq

/-! ### 4. Multiplier Decomposition Theorem and Specializations -/

private lemma im_nat_mul {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((n : ℂ) * τ).im := by
  have him : ((n : ℂ) * τ).im = (n : ℝ) * τ.im := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
  rw [him]
  exact mul_pos (Nat.cast_pos.mpr hn) hτ

private lemma isCompleteModPeriodZeroFamily_theta1_nat_mul {n : ℕ} (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) :
    IsCompleteModPeriodZeroFamily τ (fun w ↦ theta1 ((n : ℂ) * w) ((n : ℂ) * τ))
      (fun k : Fin n ↦ (k.1 : ℂ) * Real.pi / (n : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnτ : 0 < ((n : ℂ) * τ).im := im_nat_mul hn hτ
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [theta1_eq_zero_iff _ hnτ, mem_periodLattice_iff]
    refine ⟨(k.1 : ℤ), 0, ?_⟩
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
    field_simp [hn_ne]
  · intro i j hij
    rw [ModPeriodEquiv_iff]
    have hdiff : (i.1 : ℂ) * Real.pi / (n : ℂ) - (j.1 : ℂ) * Real.pi / (n : ℂ) =
        ((((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * τ) / (n : ℂ) := by
      push_cast; ring
    rw [hdiff]
    refine frac_combo_not_mem_periodLattice hτ hn (Or.inl ?_)
    rintro ⟨r, hr⟩
    have hi : (i.1 : ℤ) < n := Int.ofNat_lt.mpr i.2
    have hj : (j.1 : ℤ) < n := Int.ofNat_lt.mpr j.2
    have hr0 : r = 0 := by nlinarith
    rw [hr0, mul_zero] at hr
    have hij' : i.1 = j.1 := by omega
    exact hij (Fin.ext hij')
  · intro w hw
    rw [theta1_eq_zero_iff _ hnτ, mem_periodLattice_iff] at hw
    obtain ⟨a, b, hab⟩ := hw
    have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    set r : ℤ := a % (n : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg a hn_pos.ne'
    have hrn : r < (n : ℤ) := Int.emod_lt_of_pos a hn_pos
    set k : Fin n := ⟨r.toNat, by omega⟩
    have hk_eq : (k.1 : ℤ) = r := Int.toNat_of_nonneg hr0
    refine ⟨k, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨a / (n : ℤ), b, ?_⟩)⟩
    have hdiv : (a : ℂ) = (n : ℂ) * ((a / (n : ℤ) : ℤ) : ℂ) + (k.1 : ℂ) := by
      have hZ : a = (n : ℤ) * (a / (n : ℤ)) + (k.1 : ℤ) := by
        rw [hk_eq]
        exact (Int.mul_ediv_add_emod a (n : ℤ)).symm
      exact_mod_cast hZ
    have hmul : (n : ℂ) * (w - (k.1 : ℂ) * Real.pi / (n : ℂ)) =
        (n : ℂ) * (((a / (n : ℤ) : ℤ) : ℂ) * Real.pi + (b : ℂ) * Real.pi * τ) := by
      have hc : (n : ℂ) * ((k.1 : ℂ) * Real.pi / (n : ℂ)) = (k.1 : ℂ) * Real.pi := by
        field_simp [hn_ne]
      rw [mul_sub, hc, hab, hdiv]; ring
    exact mul_left_cancel₀ hn_ne hmul

private lemma theta1_nat_mul_simple_zeros {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ w : ℂ, theta1 ((n : ℂ) * w) ((n : ℂ) * τ) = 0 →
      deriv (fun u ↦ theta1 ((n : ℂ) * u) ((n : ℂ) * τ)) w ≠ 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnτ : 0 < ((n : ℂ) * τ).im := im_nat_mul hn hτ
  intro w hw
  rw [deriv_theta1_scale (n : ℂ) w hnτ]
  exact mul_ne_zero hn_ne
    (deriv_theta1_ne_zero_of_mem_periodLattice hnτ ((theta1_eq_zero_iff _ hnτ).mp hw))

/-- **$n$-multiplier theta decomposition theorem**: for
$\mathrm{Im}\,\tau > 0$, $n \ge 1$, $m \in \mathbb{Z}$, and $y, z \in \mathbb{C}$ with
$\theta_1(y + m\pi\tau \mid n\tau) \neq 0$ and $\theta_1(nz \mid n\tau) \neq 0$,
$$e^{2miz}\,\frac{n\,\theta_1'(0 \mid n\tau)\,\theta_1(nz + m\pi\tau + y \mid n\tau)\,
  \theta_1(y \mid \tau)}{\theta_1'(0 \mid \tau)\,\theta_1(y + m\pi\tau \mid n\tau)\,
  \theta_1(nz \mid n\tau)}
  = \sum_{k=0}^{n-1} e^{\frac{2imk\pi}{n}}\,
    \frac{\theta_1\!\left(z + y - \frac{k\pi}{n} \mid \tau\right)}
         {\theta_1\!\left(z - \frac{k\pi}{n} \mid \tau\right)}.$$ -/
theorem theta1_multiplier_decomposition {n : ℕ} (hn : 0 < n) (m : ℤ) {y z τ : ℂ}
    (hτ : 0 < τ.im)
    (hy : theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0)
    (hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) :
    Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
          theta1 ((n : ℂ) * z + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) * theta1 y τ /
          (deriv (fun w ↦ theta1 w τ) 0 *
            theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
            theta1 ((n : ℂ) * z) ((n : ℂ) * τ))) =
      ∑ k ∈ Finset.range n,
        Complex.exp (2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ)) *
          (theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
            theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnτ : 0 < ((n : ℂ) * τ).im := im_nat_mul hn hτ
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (2 * (m : ℂ) * Complex.I * w) *
      theta1 ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ)
  let G : ℂ → ℂ := fun w ↦ theta1 ((n : ℂ) * w) ((n : ℂ) * τ)
  have hF : Differentiable ℂ F :=
    (Complex.differentiable_exp.comp
      ((differentiable_const (2 * (m : ℂ) * Complex.I)).mul differentiable_id)).mul
      ((differentiable_theta1 hnτ).comp
        ((((differentiable_const (n : ℂ)).mul differentiable_id).add (differentiable_const _)).add
          (differentiable_const y)))
  have hG : Differentiable ℂ G :=
    (differentiable_theta1 hnτ).comp ((differentiable_const (n : ℂ)).mul differentiable_id)
  have hc₁ : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hc₂ : ∀ w : ℂ, -qPow ((n : ℂ) * τ) (1 / 2) *
      Complex.exp (2 * Complex.I * ((n : ℂ) * w)) ≠ 0 := fun w ↦
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hG_pi : ∀ w : ℂ, G w = (-1 : ℂ) ^ n * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]
    rw [show (n : ℂ) * (w + Real.pi) =
          (n : ℂ) * w + ((n : ℤ) : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * ((n : ℂ) * τ) by
        push_cast; ring,
      theta1_add_int_mul_pi_add_int_mul_pi_tau ((n : ℂ) * w) hnτ (n : ℤ) 0]
    simp only [add_zero, Int.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div, qPow_zero,
      mul_one, mul_zero, zero_mul, Complex.exp_zero, zpow_natCast]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hG_tau : ∀ w : ℂ,
      G w = (-qPow ((n : ℂ) * τ) (1 / 2) * Complex.exp (2 * Complex.I * ((n : ℂ) * w))) *
        G (w + Real.pi * τ) := fun w ↦ by
    dsimp only [G]
    rw [show (n : ℂ) * (w + Real.pi * τ) = (n : ℂ) * w + Real.pi * ((n : ℂ) * τ) by ring]
    exact theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau ((n : ℂ) * w) hnτ
  have hF_pi : ∀ w : ℂ, F w = (-1 : ℂ) ^ n * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    have hexp : Complex.exp (2 * (m : ℂ) * Complex.I * (w + Real.pi)) =
        Complex.exp (2 * (m : ℂ) * Complex.I * w) := by
      rw [show 2 * (m : ℂ) * Complex.I * (w + Real.pi) =
            2 * (m : ℂ) * Complex.I * w + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    have hth : theta1 ((n : ℂ) * (w + Real.pi) + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) =
        (-1 : ℂ) ^ n * theta1 ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) := by
      rw [show (n : ℂ) * (w + Real.pi) + (m : ℂ) * Real.pi * τ + y =
            ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) + ((n : ℤ) : ℂ) * Real.pi +
              ((0 : ℤ) : ℂ) * Real.pi * ((n : ℂ) * τ) by push_cast; ring,
        theta1_add_int_mul_pi_add_int_mul_pi_tau _ hnτ (n : ℤ) 0]
      simp
    rw [hexp, hth]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination -Complex.exp (2 * (m : ℂ) * Complex.I * w) *
      theta1 ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) * hsign
  have hF_tau : ∀ w : ℂ,
      F w = (-qPow ((n : ℂ) * τ) (1 / 2) * Complex.exp (2 * Complex.I * ((n : ℂ) * w))) *
        Complex.exp (2 * Complex.I * y) * F (w + Real.pi * τ) := fun w ↦ by
    dsimp only [F]
    have hth := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau
      ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) hnτ
    rw [show (n : ℂ) * w + (m : ℂ) * Real.pi * τ + y + Real.pi * ((n : ℂ) * τ) =
          (n : ℂ) * (w + Real.pi * τ) + (m : ℂ) * Real.pi * τ + y by ring] at hth
    have hexp : Complex.exp (2 * (m : ℂ) * Complex.I * w) *
        Complex.exp (2 * Complex.I * ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y)) =
        Complex.exp (2 * Complex.I * ((n : ℂ) * w)) * Complex.exp (2 * Complex.I * y) *
          Complex.exp (2 * (m : ℂ) * Complex.I * (w + Real.pi * τ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hth]
    linear_combination -qPow ((n : ℂ) * τ) (1 / 2) *
      theta1 ((n : ℂ) * (w + Real.pi * τ) + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) * hexp
  have hdec := theta1_quotient_decomposition_general hτ hF hG hc₁ hc₂ hF_pi hF_tau hG_pi hG_tau
    (theta1_nat_mul_simple_zeros hn hτ) (isCompleteModPeriodZeroFamily_theta1_nat_mul hn hτ) hz
  have hdn0 : deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 ≠ 0 := deriv_theta1_zero_ne_zero hnτ
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hmul := congrArg
    (fun u ↦ ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 /
      theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ)) * u) hdec
  have hlhs :
      ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 /
          theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ)) *
        (F z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z)) =
      Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
          theta1 ((n : ℂ) * z + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) * theta1 y τ /
          (deriv (fun w ↦ theta1 w τ) 0 *
            theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
            theta1 ((n : ℂ) * z) ((n : ℂ) * τ))) := by
    dsimp only [F, G]; field_simp [hd0, hy, hz]
  rw [hlhs, Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 /
        theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ)) *
      (F ((k : ℂ) * Real.pi / (n : ℂ)) * theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
        (deriv G ((k : ℂ) * Real.pi / (n : ℂ)) *
          theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ)))] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hFk : F ((k : ℂ) * Real.pi / (n : ℂ)) =
      (-1 : ℂ) ^ k * Complex.exp (2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ)) *
        theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) := by
    dsimp only [F]
    have harg : (n : ℂ) * ((k : ℂ) * Real.pi / (n : ℂ)) + (m : ℂ) * Real.pi * τ + y =
        (y + (m : ℂ) * Real.pi * τ) + ((k : ℤ) : ℂ) * Real.pi +
          ((0 : ℤ) : ℂ) * Real.pi * ((n : ℂ) * τ) := by
      simp only [Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
      have hc : (n : ℂ) * ((k : ℂ) * Real.pi / (n : ℂ)) = (k : ℂ) * Real.pi := by
        field_simp [hn_ne]
      rw [hc]; ring
    rw [harg, theta1_add_int_mul_pi_add_int_mul_pi_tau _ hnτ (k : ℤ) 0]
    simp only [add_zero, Int.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div, qPow_zero,
      mul_one, mul_zero, zero_mul, Complex.exp_zero, zpow_natCast]
    rw [show 2 * (m : ℂ) * Complex.I * ((k : ℂ) * Real.pi / (n : ℂ)) =
      2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ) by ring]
    ring
  have hGk : deriv G ((k : ℂ) * Real.pi / (n : ℂ)) =
      (-1 : ℂ) ^ k * (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 := by
    dsimp only [G]
    have harg : (n : ℂ) * ((k : ℂ) * Real.pi / (n : ℂ)) =
        ((k : ℤ) : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * ((n : ℂ) * τ) := by
      simp only [Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
      field_simp [hn_ne]
    rw [deriv_theta1_scale (n : ℂ) _ hnτ, harg,
      deriv_theta1_int_mul_pi_add_int_mul_pi_tau hnτ (k : ℤ) 0]
    simp only [add_zero, Int.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div, qPow_zero,
      mul_one, zpow_natCast]
    ring
  have hsign_ne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hFk, hGk]
  set c : ℂ := (-1 : ℂ) ^ k * (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
    theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hsign_ne hn_ne) hdn0) hy
  have hnum : (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
      ((-1 : ℂ) ^ k * Complex.exp (2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ)) *
        theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
        theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ) =
      c * (Complex.exp (2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ)) *
        theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by dsimp only [c]; ring
  have hden : theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
      ((-1 : ℂ) ^ k * (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
        theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) =
      c * theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ := by dsimp only [c]; ring
  rw [div_mul_div_comm, hnum, hden, mul_div_mul_left _ _ hc, mul_div_assoc]

/-- **Zero-shift ($m = 0$) multiplier theta identity**: for
$\mathrm{Im}\,\tau > 0$, $n \ge 1$, and $y, z \in \mathbb{C}$ with $\theta_1(y \mid n\tau) \neq 0$
and $\theta_1(nz \mid n\tau) \neq 0$,
$$\frac{n\,\theta_1'(0 \mid n\tau)\,\theta_1(nz + y \mid n\tau)\,\theta_1(y \mid \tau)}
  {\theta_1'(0 \mid \tau)\,\theta_1(nz \mid n\tau)\,\theta_1(y \mid n\tau)}
  = \sum_{k=0}^{n-1} \frac{\theta_1\!\left(z + y - \frac{k\pi}{n} \mid \tau\right)}
                          {\theta_1\!\left(z - \frac{k\pi}{n} \mid \tau\right)}.$$ -/
theorem theta1_multiplier_decomposition_zero {n : ℕ} (hn : 0 < n) {y z τ : ℂ} (hτ : 0 < τ.im)
    (hy : theta1 y ((n : ℂ) * τ) ≠ 0)
    (hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) :
    (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
        theta1 ((n : ℂ) * z + y) ((n : ℂ) * τ) * theta1 y τ /
        (deriv (fun w ↦ theta1 w τ) 0 * theta1 ((n : ℂ) * z) ((n : ℂ) * τ) *
          theta1 y ((n : ℂ) * τ)) =
      ∑ k ∈ Finset.range n,
        theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
          theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ := by
  have h := theta1_multiplier_decomposition hn 0 hτ (y := y) (z := z) (by simpa using hy) hz
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, add_zero, zero_div] at h
  rw [← h]; ring

/-- **$\theta_2$-specialization of the multiplier decomposition theorem**:
for $\mathrm{Im}\,\tau > 0$, $n \ge 1$, $m \in \mathbb{Z}$, and $y, z \in \mathbb{C}$ with
$\theta_2(y + m\pi\tau \mid n\tau) \neq 0$ and $\theta_1(nz \mid n\tau) \neq 0$,
$$e^{2miz}\,\frac{n\,\theta_1'(0 \mid n\tau)\,\theta_2(nz + m\pi\tau + y \mid n\tau)\,
  \theta_2(y \mid \tau)}{\theta_1'(0 \mid \tau)\,\theta_2(y + m\pi\tau \mid n\tau)\,
  \theta_1(nz \mid n\tau)}
  = \sum_{k=0}^{n-1} e^{\frac{2imk\pi}{n}}\,
    \frac{\theta_2\!\left(z + y - \frac{k\pi}{n} \mid \tau\right)}
         {\theta_1\!\left(z - \frac{k\pi}{n} \mid \tau\right)}.$$ -/
theorem theta2_multiplier_decomposition {n : ℕ} (hn : 0 < n) (m : ℤ) {y z τ : ℂ}
    (hτ : 0 < τ.im)
    (hy : theta2 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0)
    (hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) :
    Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
          theta2 ((n : ℂ) * z + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) * theta2 y τ /
          (deriv (fun w ↦ theta1 w τ) 0 *
            theta2 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
            theta1 ((n : ℂ) * z) ((n : ℂ) * τ))) =
      ∑ k ∈ Finset.range n,
        Complex.exp (2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ)) *
          (theta2 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
            theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by
  have hy' : theta1 (y + Real.pi / 2 + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0 := by
    rwa [show y + Real.pi / 2 + (m : ℂ) * Real.pi * τ =
        (y + (m : ℂ) * Real.pi * τ) + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
  have h := theta1_multiplier_decomposition hn m hτ hy' hz
  rw [show (n : ℂ) * z + (m : ℂ) * Real.pi * τ + (y + Real.pi / 2) =
        ((n : ℂ) * z + (m : ℂ) * Real.pi * τ + y) + Real.pi / 2 by ring,
    show y + Real.pi / 2 + (m : ℂ) * Real.pi * τ =
        (y + (m : ℂ) * Real.pi * τ) + Real.pi / 2 by ring,
    theta1_add_pi_div_two_all, theta1_add_pi_div_two_all, theta1_add_pi_div_two_all] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show z + (y + Real.pi / 2) - (k : ℂ) * Real.pi / (n : ℂ) =
      (z + y - (k : ℂ) * Real.pi / (n : ℂ)) + Real.pi / 2 by ring, theta1_add_pi_div_two_all]

private lemma theta1_int_mul_pi_tau_ne_zero_of_not_dvd {n : ℕ} (hn : 0 < n) {m : ℤ}
    (hndvd : ¬ ((n : ℤ) ∣ m)) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 ((m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0 := by
  have hnτ : 0 < ((n : ℂ) * τ).im := im_nat_mul hn hτ
  rw [ne_eq, theta1_eq_zero_iff _ hnτ, mem_periodLattice_iff]
  rintro ⟨r, s, hrs⟩
  have h0 : (((-r : ℤ) : ℝ) : ℂ) * Real.pi +
      (((m - (n : ℤ) * s : ℤ) : ℝ) : ℂ) * Real.pi * τ = 0 := by
    push_cast; linear_combination hrs
  obtain ⟨_, hb⟩ := eq_zero_of_real_linear_combo_pi_tau hτ h0
  have hms : (m - (n : ℤ) * s : ℤ) = 0 := by exact_mod_cast hb
  exact hndvd ⟨s, by omega⟩

/-- **Logarithmic-derivative multiplier identity**: for
$\mathrm{Im}\,\tau > 0$, $n \ge 1$, $m \in \mathbb{Z}$ with $n \nmid m$, and $z \in \mathbb{C}$
with $\theta_1(nz \mid n\tau) \neq 0$,
$$e^{2miz}\,\frac{n\,\theta_1'(0 \mid n\tau)\,\theta_1(nz + m\pi\tau \mid n\tau)}
  {\theta_1(m\pi\tau \mid n\tau)\,\theta_1(nz \mid n\tau)}
  = \sum_{k=0}^{n-1} e^{\frac{2mk\pi i}{n}}\,
    \frac{\theta_1'\!\left(z - \frac{k\pi}{n} \mid \tau\right)}
         {\theta_1\!\left(z - \frac{k\pi}{n} \mid \tau\right)}.$$ -/
theorem logDeriv_theta1_multiplier_identity {n : ℕ} (hn : 0 < n) {m : ℤ}
    (hndvd : ¬ ((n : ℤ) ∣ m)) {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) :
    Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
          theta1 ((n : ℂ) * z + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) /
          (theta1 ((m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
            theta1 ((n : ℂ) * z) ((n : ℂ) * τ))) =
      ∑ k ∈ Finset.range n,
        Complex.exp (2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ)) *
          (deriv (fun w ↦ theta1 w τ) (z - (k : ℂ) * Real.pi / (n : ℂ)) /
            theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by
  have hnτ : 0 < ((n : ℂ) * τ).im := im_nat_mul hn hτ
  have hm0 : theta1 (0 + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0 := by
    simpa using theta1_int_mul_pi_tau_ne_zero_of_not_dvd hn hndvd hτ
  let L : ℂ → ℂ := fun y ↦
    Complex.exp (2 * (m : ℂ) * Complex.I * z) *
      ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
        theta1 ((n : ℂ) * z + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) * theta1 y τ /
        (deriv (fun w ↦ theta1 w τ) 0 *
          theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta1 ((n : ℂ) * z) ((n : ℂ) * τ)))
  let R : ℂ → ℂ := fun y ↦
    ∑ k ∈ Finset.range n,
      Complex.exp (2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ)) *
        (theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
          theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ)
  have heq : L =ᶠ[𝓝 (0 : ℂ)] R := by
    have hcont : ContinuousAt (fun y ↦ theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ)) 0 :=
      ((differentiable_theta1 hnτ).comp
        (differentiable_id.add (differentiable_const _))).continuous.continuousAt
    filter_upwards [hcont.eventually_ne hm0] with y hy
    exact theta1_multiplier_decomposition hn m hτ hy hz
  let A : ℂ → ℂ := fun y ↦
    Complex.exp (2 * (m : ℂ) * Complex.I * z) *
      ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
        theta1 ((n : ℂ) * z + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) /
        (deriv (fun w ↦ theta1 w τ) 0 *
          theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta1 ((n : ℂ) * z) ((n : ℂ) * τ)))
  have hA_diff : DifferentiableAt ℂ A 0 := by
    have hnum : DifferentiableAt ℂ
        (fun y ↦ (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
          theta1 ((n : ℂ) * z + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ)) 0 :=
      (differentiableAt_const _).mul
        (((differentiable_theta1 hnτ).comp ((differentiable_const _).add differentiable_id)) 0)
    have hden : DifferentiableAt ℂ
        (fun y ↦ deriv (fun w ↦ theta1 w τ) 0 *
          theta1 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta1 ((n : ℂ) * z) ((n : ℂ) * τ)) 0 :=
      ((differentiableAt_const _).mul
        (((differentiable_theta1 hnτ).comp
          (differentiable_id.add (differentiable_const _))) 0)).mul (differentiableAt_const _)
    exact (differentiableAt_const _).mul
      (hnum.div hden (mul_ne_zero (mul_ne_zero (deriv_theta1_zero_ne_zero hτ) hm0) hz))
  have hdL : HasDerivAt L (A 0 * deriv (fun w ↦ theta1 w τ) 0) 0 := by
    have hL_eq : L = fun y ↦ A y * theta1 y τ := by ext y; dsimp only [L, A]; ring
    rw [hL_eq]
    simpa [theta1_zero] using hA_diff.hasDerivAt.fun_mul (differentiable_theta1 hτ 0).hasDerivAt
  have hdR : HasDerivAt R
      (∑ k ∈ Finset.range n,
        Complex.exp (2 * Complex.I * (m : ℂ) * (k : ℂ) * Real.pi / (n : ℂ)) *
          (deriv (fun w ↦ theta1 w τ) (z - (k : ℂ) * Real.pi / (n : ℂ)) /
            theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ)) 0 := by
    dsimp only [R]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hshift : HasDerivAt (fun y : ℂ ↦ z + y - (k : ℂ) * Real.pi / (n : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_add z).sub_const ((k : ℂ) * Real.pi / (n : ℂ))
    have hth0 : HasDerivAt (fun w ↦ theta1 w τ)
        (deriv (fun w ↦ theta1 w τ) (z + 0 - (k : ℂ) * Real.pi / (n : ℂ)))
        (z + 0 - (k : ℂ) * Real.pi / (n : ℂ)) :=
      (differentiable_theta1 hτ _).hasDerivAt
    have hth : HasDerivAt (fun y : ℂ ↦ theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ)
        (deriv (fun w ↦ theta1 w τ) (z - (k : ℂ) * Real.pi / (n : ℂ))) 0 := by
      simpa only [Function.comp_def, add_zero, mul_one] using hth0.comp 0 hshift
    exact (hth.div_const _).const_mul _
  have huniq := (hdL.congr_of_eventuallyEq heq.symm).unique hdR
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hA0 : A 0 * deriv (fun w ↦ theta1 w τ) 0 =
      Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
          theta1 ((n : ℂ) * z + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) /
          (theta1 ((m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
            theta1 ((n : ℂ) * z) ((n : ℂ) * τ))) := by
    dsimp only [A]; simp only [add_zero, zero_add]; field_simp [hd0, hz]
  rw [← hA0, huniq]

/-! ### 5. Small-$q$ Asymptotics and Limiting Trigonometric Identity -/

private lemma tendsto_qParam_I_mul_atTop :
    Filter.Tendsto (fun t : ℝ ↦ qParam (Complex.I * (t : ℂ))) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun t : ℝ ↦ ‖qParam (Complex.I * (t : ℂ))‖) =
      fun t : ℝ ↦ Real.exp (-2 * Real.pi * t) := by
    ext t; rw [norm_qParam]; simp
  rw [hnorm]
  exact Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) Filter.tendsto_id)

private lemma tendsto_tprod_qParam_mul (c : ℂ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∏' n : ℕ, (1 - qParam (Complex.I * (t : ℂ)) ^ (n + 1) * c))
      Filter.atTop (𝓝 1) := by
  have hq0 := tendsto_qParam_I_mul_atTop
  have hqc : Filter.Tendsto (fun t : ℝ ↦ qParam (Complex.I * (t : ℂ)) * c) Filter.atTop (𝓝 0) := by
    simpa using hq0.mul (tendsto_const_nhds (x := c))
  exact TauCeti.tendsto_tprod_one_sub_pow_mul hq0 hqc

/-- **Small-$q$ asymptotic of $\theta_1$** (, first part): along the purely
imaginary ray $\tau = i t$ as $t \to +\infty$,
$$\frac{\theta_1(z \mid i t)}{2 q^{1/8}} \longrightarrow \sin z.$$ -/
theorem tendsto_theta1_div_two_mul_qPow (z : ℂ) :
    Filter.Tendsto
      (fun t : ℝ ↦ theta1 z (Complex.I * (t : ℂ)) / (2 * qPow (Complex.I * (t : ℂ)) (1 / 8)))
      Filter.atTop (𝓝 (Complex.sin z)) := by
  have h1 := tendsto_tprod_qParam_mul 1
  have h2 := tendsto_tprod_qParam_mul (Complex.exp (2 * Complex.I * z))
  have h3 := tendsto_tprod_qParam_mul (Complex.exp (-2 * Complex.I * z))
  have hmul : Filter.Tendsto
      (fun t : ℝ ↦ Complex.sin z *
        ((∏' n : ℕ, (1 - qParam (Complex.I * (t : ℂ)) ^ (n + 1) * (1 : ℂ))) *
          (∏' n : ℕ,
            (1 - qParam (Complex.I * (t : ℂ)) ^ (n + 1) * Complex.exp (2 * Complex.I * z))) *
          (∏' n : ℕ,
            (1 - qParam (Complex.I * (t : ℂ)) ^ (n + 1) * Complex.exp (-2 * Complex.I * z)))))
      Filter.atTop (𝓝 (Complex.sin z)) := by
    simpa only [mul_one] using ((h1.mul h2).mul h3).const_mul (Complex.sin z)
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht0
  have hτ : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht0
  have hq : ‖qParam (Complex.I * (t : ℂ))‖ < 1 := norm_qParam_lt_one hτ
  have hm1 := TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)
  have hm2 := TauCeti.multipliable_one_sub_pow_mul hq (Complex.exp (2 * Complex.I * z))
  have hm3 := TauCeti.multipliable_one_sub_pow_mul hq (Complex.exp (-2 * Complex.I * z))
  have hden : 2 * qPow (Complex.I * (t : ℂ)) (1 / 8) ≠ 0 :=
    mul_ne_zero two_ne_zero (qPow_ne_zero _ _)
  rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3, theta1_eq_tprod z hτ,
    mul_assoc (2 * qPow (Complex.I * (t : ℂ)) (1 / 8)), mul_div_cancel_left₀ _ hden]
  congr 1
  exact tprod_congr fun n ↦ by simp only [mul_one]

/-- **Small-$q$ asymptotic of $\theta_1'(0 \mid \tau)$** (, second part):
along $\tau = i t$ as $t \to +\infty$,
$$\frac{\theta_1'(0 \mid i t)}{2 q^{1/8}} \longrightarrow 1.$$ -/
theorem tendsto_deriv_theta1_zero_div_two_mul_qPow :
    Filter.Tendsto
      (fun t : ℝ ↦
        deriv (fun w ↦ theta1 w (Complex.I * (t : ℂ))) 0 /
          (2 * qPow (Complex.I * (t : ℂ)) (1 / 8)))
      Filter.atTop (𝓝 1) := by
  have hcube : Filter.Tendsto
      (fun t : ℝ ↦ (∏' n : ℕ, (1 - qParam (Complex.I * (t : ℂ)) ^ (n + 1) * (1 : ℂ))) ^ 3)
      Filter.atTop (𝓝 1) := by
    simpa only [one_pow] using (tendsto_tprod_qParam_mul 1).pow 3
  refine hcube.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht0
  have hτ : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht0
  have hq : ‖qParam (Complex.I * (t : ℂ))‖ < 1 := norm_qParam_lt_one hτ
  have hm : Multipliable fun n : ℕ ↦ 1 - qParam (Complex.I * (t : ℂ)) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hden : 2 * qPow (Complex.I * (t : ℂ)) (1 / 8) ≠ 0 :=
    mul_ne_zero two_ne_zero (qPow_ne_zero _ _)
  rw [deriv_theta1_zero_eq_tprod hτ, mul_div_cancel_left₀ _ hden, hm.tprod_pow 3]
  congr 1
  exact tprod_congr fun n ↦ by simp only [mul_one]

/-- **Small-$q$ ratio limit for $\theta_1$**: for $x, y \in \mathbb{C}$
with $\sin y \neq 0$, along $\tau = i t$ as $t \to +\infty$,
$$\frac{\theta_1(x \mid i t)}{\theta_1(y \mid i t)} \longrightarrow \frac{\sin x}{\sin y}.$$ -/
theorem tendsto_theta1_div_theta1 {x y : ℂ} (hy : Complex.sin y ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ theta1 x (Complex.I * (t : ℂ)) / theta1 y (Complex.I * (t : ℂ)))
      Filter.atTop (𝓝 (Complex.sin x / Complex.sin y)) := by
  have h := (tendsto_theta1_div_two_mul_qPow x).div (tendsto_theta1_div_two_mul_qPow y) hy
  refine h.congr fun t ↦ ?_
  exact div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero (qPow_ne_zero _ _)) _ _

private lemma eventually_theta1_I_mul_ne_zero {w : ℂ} (hw : Complex.sin w ≠ 0) :
    ∀ᶠ t : ℝ in Filter.atTop, theta1 w (Complex.I * (t : ℂ)) ≠ 0 := by
  filter_upwards [(tendsto_theta1_div_two_mul_qPow w).eventually_ne hw] with t ht h0
  rw [h0, zero_div] at ht
  exact ht rfl

private lemma sin_sub_frac_pi_ne_zero_of_sin_nat_mul_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hsin : Complex.sin ((n : ℂ) * z) ≠ 0) (k : ℕ) :
    Complex.sin (z - (k : ℂ) * Real.pi / (n : ℂ)) ≠ 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro h0
  obtain ⟨r, hr⟩ := Complex.sin_eq_zero_iff.mp h0
  refine hsin (Complex.sin_eq_zero_iff.mpr ⟨(n : ℤ) * r + (k : ℤ), ?_⟩)
  have hmul : (n : ℂ) * (z - (k : ℂ) * Real.pi / (n : ℂ)) =
      (n : ℂ) * ((r : ℂ) * Real.pi) := congrArg (fun u ↦ (n : ℂ) * u) hr
  have hc : (n : ℂ) * ((k : ℂ) * Real.pi / (n : ℂ)) = (k : ℂ) * Real.pi := by
    field_simp [hn_ne]
  rw [mul_sub, hc] at hmul
  push_cast
  linear_combination hmul

private lemma sin_mul_div_sin_eq_sum_of_sin_ne_zero {n : ℕ} (hn : 0 < n) {z y : ℂ}
    (hsin : Complex.sin ((n : ℂ) * z) ≠ 0) (hy : Complex.sin y ≠ 0) :
    (n : ℂ) * Complex.sin ((n : ℂ) * z + y) / Complex.sin ((n : ℂ) * z) =
      ∑ k ∈ Finset.range n,
        Complex.sin (z + y - (k : ℂ) * Real.pi / (n : ℂ)) /
          Complex.sin (z - (k : ℂ) * Real.pi / (n : ℂ)) := by
  have hscale : Filter.Tendsto (fun t : ℝ ↦ (n : ℝ) * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hn) Filter.tendsto_id
  have hq_eq : ∀ t : ℝ, (n : ℂ) * (Complex.I * (t : ℂ)) = Complex.I * (((n : ℝ) * t : ℝ) : ℂ) := by
    intro t; push_cast; ring
  have hlim_rhs : Filter.Tendsto
      (fun t : ℝ ↦
        ∑ k ∈ Finset.range n,
          theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) (Complex.I * (t : ℂ)) /
            theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) (Complex.I * (t : ℂ)))
      Filter.atTop
      (𝓝 (∑ k ∈ Finset.range n,
        Complex.sin (z + y - (k : ℂ) * Real.pi / (n : ℂ)) /
          Complex.sin (z - (k : ℂ) * Real.pi / (n : ℂ)))) := by
    induction Finset.range n using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (tendsto_theta1_div_theta1
        (sin_sub_frac_pi_ne_zero_of_sin_nat_mul_ne_zero hn hsin a)).add ih
  have hlim_r1 : Filter.Tendsto
      (fun t : ℝ ↦
        theta1 ((n : ℂ) * z + y) (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)) /
          theta1 ((n : ℂ) * z) (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)))
      Filter.atTop (𝓝 (Complex.sin ((n : ℂ) * z + y) / Complex.sin ((n : ℂ) * z))) :=
    (tendsto_theta1_div_theta1 hsin).comp hscale
  have hlim_r2 : Filter.Tendsto
      (fun t : ℝ ↦
        deriv (fun w ↦ theta1 w (Complex.I * (((n : ℝ) * t : ℝ) : ℂ))) 0 /
          theta1 y (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)))
      Filter.atTop (𝓝 (1 / Complex.sin y)) := by
    have h := (tendsto_deriv_theta1_zero_div_two_mul_qPow.div
      (tendsto_theta1_div_two_mul_qPow y) hy).comp hscale
    refine h.congr fun t ↦ ?_
    exact div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero (qPow_ne_zero _ _)) _ _
  have hlim_r3 : Filter.Tendsto
      (fun t : ℝ ↦
        theta1 y (Complex.I * (t : ℂ)) / deriv (fun w ↦ theta1 w (Complex.I * (t : ℂ))) 0)
      Filter.atTop (𝓝 (Complex.sin y / 1)) := by
    have h := (tendsto_theta1_div_two_mul_qPow y).div
      tendsto_deriv_theta1_zero_div_two_mul_qPow one_ne_zero
    refine h.congr fun t ↦ ?_
    exact div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero (qPow_ne_zero _ _)) _ _
  have hlim_lhs : Filter.Tendsto
      (fun t : ℝ ↦
        (n : ℂ) *
          (theta1 ((n : ℂ) * z + y) (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)) /
            theta1 ((n : ℂ) * z) (Complex.I * (((n : ℝ) * t : ℝ) : ℂ))) *
          (deriv (fun w ↦ theta1 w (Complex.I * (((n : ℝ) * t : ℝ) : ℂ))) 0 /
            theta1 y (Complex.I * (((n : ℝ) * t : ℝ) : ℂ))) *
          (theta1 y (Complex.I * (t : ℂ)) /
            deriv (fun w ↦ theta1 w (Complex.I * (t : ℂ))) 0))
      Filter.atTop
      (𝓝 ((n : ℂ) * Complex.sin ((n : ℂ) * z + y) / Complex.sin ((n : ℂ) * z))) := by
    have hprod := ((hlim_r1.const_mul (n : ℂ)).mul hlim_r2).mul hlim_r3
    have hval : (n : ℂ) * (Complex.sin ((n : ℂ) * z + y) / Complex.sin ((n : ℂ) * z)) *
        (1 / Complex.sin y) * (Complex.sin y / 1) =
        (n : ℂ) * Complex.sin ((n : ℂ) * z + y) / Complex.sin ((n : ℂ) * z) := by
      field_simp [hy, hsin]
    rwa [hval] at hprod
  have hev_eq :
      (fun t : ℝ ↦
        (n : ℂ) *
          (theta1 ((n : ℂ) * z + y) (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)) /
            theta1 ((n : ℂ) * z) (Complex.I * (((n : ℝ) * t : ℝ) : ℂ))) *
          (deriv (fun w ↦ theta1 w (Complex.I * (((n : ℝ) * t : ℝ) : ℂ))) 0 /
            theta1 y (Complex.I * (((n : ℝ) * t : ℝ) : ℂ))) *
          (theta1 y (Complex.I * (t : ℂ)) /
            deriv (fun w ↦ theta1 w (Complex.I * (t : ℂ))) 0)) =ᶠ[Filter.atTop]
      (fun t : ℝ ↦
        ∑ k ∈ Finset.range n,
          theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) (Complex.I * (t : ℂ)) /
            theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) (Complex.I * (t : ℂ))) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hscale.eventually (eventually_theta1_I_mul_ne_zero hy),
      hscale.eventually (eventually_theta1_I_mul_ne_zero hsin)] with t ht hyt hzt
    have hτ : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
    have hdec := theta1_multiplier_decomposition_zero hn hτ
      (y := y) (z := z) (by rwa [hq_eq t]) (by rwa [hq_eq t])
    rw [hq_eq t] at hdec
    rw [← hdec]; ring
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev_eq.symm)

private lemma complex_sin_add_int_mul_pi (w : ℂ) (r : ℤ) :
    Complex.sin (w + (r : ℂ) * Real.pi) = (-1 : ℂ) ^ r * Complex.sin w := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show w + (((k : ℤ) + 1 : ℤ) : ℂ) * Real.pi =
        (w + ((k : ℤ) : ℂ) * Real.pi) + Real.pi by push_cast; ring,
      Complex.sin_add_pi, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    ring
  | pred k ih =>
    have h := Complex.sin_add_pi (w + (((-(k : ℤ) - 1 : ℤ) : ℂ) * Real.pi))
    rw [show w + (((-(k : ℤ) - 1 : ℤ) : ℂ) * Real.pi) + Real.pi =
        w + ((-(k : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring, ih] at h
    have hpow : (-1 : ℂ) ^ (-(k : ℤ) - 1) = -((-1 : ℂ) ^ (-(k : ℤ))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    rw [hpow]
    linear_combination h

/-- **Trigonometric identity from the small-$q$ limit**: for $n \ge 1$ and
$y, z \in \mathbb{C}$ with $\sin(nz) \neq 0$,
$$\frac{n \sin(nz + y)}{\sin(nz)}
  = \sum_{k=0}^{n-1} \frac{\sin\!\left(z + y - \frac{k\pi}{n}\right)}
                          {\sin\!\left(z - \frac{k\pi}{n}\right)}.$$ -/
theorem sin_mul_div_sin_eq_sum {n : ℕ} (hn : 0 < n) {z y : ℂ}
    (hsin : Complex.sin ((n : ℂ) * z) ≠ 0) :
    (n : ℂ) * Complex.sin ((n : ℂ) * z + y) / Complex.sin ((n : ℂ) * z) =
      ∑ k ∈ Finset.range n,
        Complex.sin (z + y - (k : ℂ) * Real.pi / (n : ℂ)) /
          Complex.sin (z - (k : ℂ) * Real.pi / (n : ℂ)) := by
  by_cases hy : Complex.sin y ≠ 0
  · exact sin_mul_div_sin_eq_sum_of_sin_ne_zero hn hsin hy
  · push Not at hy
    obtain ⟨r, rfl⟩ := Complex.sin_eq_zero_iff.mp hy
    rw [complex_sin_add_int_mul_pi ((n : ℂ) * z) r, ← mul_assoc, mul_div_cancel_right₀ _ hsin]
    have hsum : (∑ k ∈ Finset.range n,
        Complex.sin (z + (r : ℂ) * Real.pi - (k : ℂ) * Real.pi / (n : ℂ)) /
          Complex.sin (z - (k : ℂ) * Real.pi / (n : ℂ))) =
        ∑ k ∈ Finset.range n, (-1 : ℂ) ^ r := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show z + (r : ℂ) * Real.pi - (k : ℂ) * Real.pi / (n : ℂ) =
          (z - (k : ℂ) * Real.pi / (n : ℂ)) + (r : ℂ) * Real.pi by ring,
        complex_sin_add_int_mul_pi,
        mul_div_cancel_right₀ _ (sin_sub_frac_pi_ne_zero_of_sin_nat_mul_ne_zero hn hsin k)]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Papers.arxiv_2012_01670
