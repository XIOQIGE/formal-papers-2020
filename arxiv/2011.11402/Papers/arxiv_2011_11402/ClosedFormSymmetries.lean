module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Grinevich, P M Santini, "The linear and
   nonlinear instability of the Akhmediev breather", arXiv:2011.11402,
   https://arxiv.org/abs/2011.11402, DOI: https://doi.org/10.1088/1361-6544/ac3143. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.AkhmedievBreather
public import PaperLib.Analysis.PDE.ZeroCurvatureNLS

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Closed-Form Symmetry Profiles and Quarter-Period Parity Reductions (`arXiv:2011.11402`, §3.2)

Formalization of the closed-form periodic symmetry denominators, the spatially even Akhmediev
breather (57), and the closed-form periodic symmetry profiles (52),
(55), (58), and (60), together with spatial periodicity,
parity, time-conjugation symmetries, and quarter-period shift reductions in §3.2 (lines 543–650) of
P. G. Grinevich and P. M. Santini, *"The linear and nonlinear instability of the Akhmediev
breather"* (`arXiv:2011.11402`), built over `PaperLib.Analysis.PDE.AkhmedievBreather` and
`PaperLib.Analysis.PDE.ZeroCurvatureNLS`. All results in this module are proved under the
standard Lean axioms.

## Main declarations

- **Symmetry denominators (eqs. (53), (59); `.tex` lines 562–564, 626)**: `abSymDenom`,
  `abSymDenom_eq_sixteen_mul_sq`, `abSymDenom_pos`, `abSymDenom_ne_zero`, `abEvenSymDenom`,
  `abEvenSymDenom_eq_sixteen_mul_sq`, `abEvenSymDenom_pos`, `abEvenSymDenom_ne_zero`,
  `abEvenSymDenom_neg_space`, `abEvenSymDenom_neg_time`, `abSymDenom_shift_quarter_period`,
  `periodic_abSymDenom`, `periodic_abEvenSymDenom`.
- **Spatially even Akhmediev breather (eq. (57), `.tex` lines 600–604)**: `abEvenProfile`,
  `abEvenProfile_eq_akhmedievShiftedBreather`, `abEvenProfile_even`, `periodic_abEvenProfile`,
  `isNLSSolution_shifted_abEvenProfile`, `isNLSSolution_nlsPhaseGauge_abEvenProfile`.
- **Closed-form periodic symmetries (eqs. (52)–(60), `.tex` lines 549–649)**:
  `abSym1Numer`, `abSym1Closed`, `abSym2Numer`, `abSym2Closed`, `abOddSym1Numer`, `abOddSym1`,
  `abEvenSym2Numer`, `abEvenSym2`, `periodic_abSym1Closed`, `periodic_abSym2Closed`,
  `periodic_abOddSym1`, `periodic_abEvenSym2`, `abOddSym1_neg`, `abOddSym1_zero_right`,
  `abEvenSym2_neg`, `abOddSym1_neg_time`, `abEvenSym2_neg_time`, `abOddSym1_eq_oddPart_shift`,
  `abEvenSym2_eq_shift` (all inside `namespace Papers.arxiv_2011_11402`).

## Source correspondence

- `akhm_instability_last_03Dec.tex`, lines 543–598 (eqs. (52), (53),
  (55), (56)): `abSymDenom`, `abSym1Numer`, `abSym1Closed`, `abSym2Numer`,
  `abSym2Closed`, and spatial $(\pi / \cos\phi)$-periodicity.
- `akhm_instability_last_03Dec.tex`, lines 600–604 (eq. (57)): `abEvenProfile`,
  identification with `PDE.akhmedievShiftedBreather φ 0 0`, spatial evenness, periodicity, and
  focusing cubic NLS solutions (`TauCeti.IsNLSSolution`).
- `akhm_instability_last_03Dec.tex`, lines 607–650 (eqs. (58), (60)):
  `abEvenSymDenom`, `abOddSym1Numer`, `abOddSym1`, `abEvenSym2Numer`, `abEvenSym2`, spatial
  parity, time-conjugation symmetries, and exact quarter-period shift reductions from
  `abSym1Closed` and `abSym2Closed`.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter Set PDE PaperLib.PDE TauCeti

/-! ### 1. Symmetry denominators, square factorizations, positivity, and quarter-period shift -/

/-- Closed-form denominator $\mathcal{D}(\phi; t, x)$ of `abSym1Closed` and `abSym2Closed`:
$4 [4 k \cosh^2(\sigma t) + 4 \sigma \sin(k x) \cosh(\sigma t) + k(4 - k^2) \sin^2(k x)]$. -/
def abSymDenom (φ t x : ℝ) : ℝ :=
  4 * (4 * akhmedievWavenumber φ * Real.cosh (akhmedievGrowth φ * t) ^ 2 +
    4 * akhmedievGrowth φ * Real.sin (akhmedievWavenumber φ * x) *
      Real.cosh (akhmedievGrowth φ * t) + akhmedievWavenumber φ *
    (4 - akhmedievWavenumber φ ^ 2) * Real.sin (akhmedievWavenumber φ * x) ^ 2)

lemma abSymDenom_def (φ t x : ℝ) :
    abSymDenom φ t x = 4 * (4 * akhmedievWavenumber φ * Real.cosh (akhmedievGrowth φ * t) ^ 2 +
      4 * akhmedievGrowth φ * Real.sin (akhmedievWavenumber φ * x) *
        Real.cosh (akhmedievGrowth φ * t) + akhmedievWavenumber φ *
      (4 - akhmedievWavenumber φ ^ 2) * Real.sin (akhmedievWavenumber φ * x) ^ 2) := by rfl

@[simp, grind =] lemma abSymDenom_zero_angle (t x : ℝ) : abSymDenom 0 t x = 32 := by
  rw [abSymDenom_def, akhmedievWavenumber_zero, akhmedievGrowth_zero]; norm_num

@[simp, grind =] lemma abSymDenom_pi_div_two (t x : ℝ) : abSymDenom (Real.pi / 2) t x = 0 := by
  rw [abSymDenom_def, akhmedievWavenumber_pi_div_two, akhmedievGrowth_pi_div_two]; norm_num

/-- Exact square factorization
$\mathcal{D}(\phi; t, x) = 16 k(\phi) (\cosh(\sigma(\phi) t) + \sin\phi \sin(k(\phi) x))^2$. -/
theorem abSymDenom_eq_sixteen_mul_sq (φ t x : ℝ) :
    abSymDenom φ t x = 16 * akhmedievWavenumber φ *
      (Real.cosh (akhmedievGrowth φ * t) +
        Real.sin φ * Real.sin (akhmedievWavenumber φ * x)) ^ 2 := by
  have h4k : 4 - akhmedievWavenumber φ ^ 2 = 4 * Real.sin φ ^ 2 := by
    rw [akhmedievWavenumber_def]; linear_combination -4 * Real.sin_sq_add_cos_sq φ
  have hσ : akhmedievGrowth φ = 2 * akhmedievWavenumber φ * Real.sin φ := by
    rw [akhmedievGrowth_eq_four_sin_cos, akhmedievWavenumber_def]; ring
  rw [abSymDenom_def, h4k, hσ]; ring

private lemma sin_lt_one_of_pos_of_lt_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Real.sin φ < 1 := by
  have hc : 0 < Real.cos φ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩)
  nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_le_one φ]

/-- Strict space-time positivity $\mathcal{D}(\phi; t, x) > 0$ on $0 < \phi < \pi / 2$. -/
theorem abSymDenom_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    0 < abSymDenom φ t x := by
  rw [abSymDenom_eq_sixteen_mul_sq]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)
  have hsin_lt : Real.sin φ < 1 := sin_lt_one_of_pos_of_lt_pi_div_two hφ₀ hφ₁
  have hge := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (akhmedievWavenumber φ * x))
    hsin_pos.le
  exact mul_pos (mul_pos (by norm_num) (akhmedievWavenumber_pos hφ₀ hφ₁))
    (sq_pos_of_pos (by linarith [Real.one_le_cosh (akhmedievGrowth φ * t)]))

/-- Nonvanishing of `abSymDenom` on $0 < \phi < \pi / 2$. -/
theorem abSymDenom_ne_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abSymDenom φ t x ≠ 0 := (abSymDenom_pos hφ₀ hφ₁ t x).ne'

/-- Closed-form denominator $\mathcal{D}_{\mathrm{even}}(\phi; t, x)$ of `abOddSym1` and
`abEvenSym2`:
$4 [4 k \cosh^2(\sigma t) - 4 \sigma \cosh(\sigma t) \cos(k x) + k(4 - k^2) \cos^2(k x)]$. -/
def abEvenSymDenom (φ t x : ℝ) : ℝ :=
  4 * (4 * akhmedievWavenumber φ * Real.cosh (akhmedievGrowth φ * t) ^ 2 -
    4 * akhmedievGrowth φ * Real.cosh (akhmedievGrowth φ * t) *
      Real.cos (akhmedievWavenumber φ * x) + akhmedievWavenumber φ *
    (4 - akhmedievWavenumber φ ^ 2) * Real.cos (akhmedievWavenumber φ * x) ^ 2)

lemma abEvenSymDenom_def (φ t x : ℝ) :
    abEvenSymDenom φ t x = 4 * (4 * akhmedievWavenumber φ * Real.cosh (akhmedievGrowth φ * t) ^ 2 -
      4 * akhmedievGrowth φ * Real.cosh (akhmedievGrowth φ * t) *
        Real.cos (akhmedievWavenumber φ * x) + akhmedievWavenumber φ *
      (4 - akhmedievWavenumber φ ^ 2) * Real.cos (akhmedievWavenumber φ * x) ^ 2) := by rfl

@[simp, grind =] lemma abEvenSymDenom_zero_angle (t x : ℝ) : abEvenSymDenom 0 t x = 32 := by
  rw [abEvenSymDenom_def, akhmedievWavenumber_zero, akhmedievGrowth_zero]; norm_num

@[simp, grind =] lemma abEvenSymDenom_pi_div_two (t x : ℝ) :
    abEvenSymDenom (Real.pi / 2) t x = 0 := by
  rw [abEvenSymDenom_def, akhmedievWavenumber_pi_div_two, akhmedievGrowth_pi_div_two]; norm_num

/-- Exact square factorization
$\mathcal{D}_{\mathrm{even}}(\phi; t, x) = 16 k(\phi) D_{\mathrm{AB}}(\phi, 0, 0; t, x)^2$. -/
theorem abEvenSymDenom_eq_sixteen_mul_sq (φ t x : ℝ) :
    abEvenSymDenom φ t x = 16 * akhmedievWavenumber φ * akhmedievDenom φ 0 0 t x ^ 2 := by
  have h4k : 4 - akhmedievWavenumber φ ^ 2 = 4 * Real.sin φ ^ 2 := by
    rw [akhmedievWavenumber_def]; linear_combination -4 * Real.sin_sq_add_cos_sq φ
  have hσ : akhmedievGrowth φ = 2 * akhmedievWavenumber φ * Real.sin φ := by
    rw [akhmedievGrowth_eq_four_sin_cos, akhmedievWavenumber_def]; ring
  rw [abEvenSymDenom_def, akhmedievDenom_def, sub_zero, sub_zero, h4k, hσ]; ring

/-- Strict space-time positivity $\mathcal{D}_{\mathrm{even}}(\phi; t, x) > 0$ on
$0 < \phi < \pi / 2$. -/
theorem abEvenSymDenom_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    0 < abEvenSymDenom φ t x := by
  rw [abEvenSymDenom_eq_sixteen_mul_sq]
  exact mul_pos (mul_pos (by norm_num) (akhmedievWavenumber_pos hφ₀ hφ₁))
    (sq_pos_of_pos (akhmedievDenom_pos (sin_lt_one_of_pos_of_lt_pi_div_two hφ₀ hφ₁).ne 0 0 t x))

/-- Nonvanishing of `abEvenSymDenom` on $0 < \phi < \pi / 2$. -/
theorem abEvenSymDenom_ne_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abEvenSymDenom φ t x ≠ 0 := (abEvenSymDenom_pos hφ₀ hφ₁ t x).ne'

/-- Spatial evenness of `abEvenSymDenom` in $x$. -/
@[simp, grind =] theorem abEvenSymDenom_neg_space (φ t x : ℝ) :
    abEvenSymDenom φ t (-x) = abEvenSymDenom φ t x := by
  simp only [abEvenSymDenom_def, mul_neg, Real.cos_neg]

/-- Temporal evenness of `abEvenSymDenom` in $t$. -/
@[simp, grind =] theorem abEvenSymDenom_neg_time (φ t x : ℝ) :
    abEvenSymDenom φ (-t) x = abEvenSymDenom φ t x := by
  simp only [abEvenSymDenom_def, mul_neg, Real.cosh_neg]

private lemma shift_quarter_trigs {φ : ℝ} (hcos : Real.cos φ ≠ 0) (x : ℝ) :
    let y := x - (Real.pi / Real.cos φ) / 4; let k := akhmedievWavenumber φ
    Real.sin (k * y) = -Real.cos (k * x) ∧ Real.cos (k * y) = Real.sin (k * x) ∧
      Real.sin (2 * k * y) = -Real.sin (2 * k * x) ∧
      Real.cos (2 * k * y) = -Real.cos (2 * k * x) ∧
      Real.sin (3 * k * y) = Real.cos (3 * k * x) ∧
      Real.cos (3 * k * y) = -Real.sin (3 * k * x) := by
  have h1 : akhmedievWavenumber φ * (x - (Real.pi / Real.cos φ) / 4) =
      akhmedievWavenumber φ * x - Real.pi / 2 := by
    rw [akhmedievWavenumber_def]; field_simp [hcos]; ring
  have h2 : 2 * akhmedievWavenumber φ * (x - (Real.pi / Real.cos φ) / 4) =
      2 * akhmedievWavenumber φ * x - Real.pi := by linear_combination 2 * h1
  have h3 : 3 * akhmedievWavenumber φ * (x - (Real.pi / Real.cos φ) / 4) =
      (3 * akhmedievWavenumber φ * x - Real.pi / 2) - Real.pi := by linear_combination 3 * h1
  refine ⟨by rw [h1, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring,
    by rw [h1, Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring,
    by rw [h2, Real.sin_sub_pi], by rw [h2, Real.cos_sub_pi],
    by rw [h3, Real.sin_sub_pi, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring,
    by rw [h3, Real.cos_sub_pi, Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring⟩

/-- Quarter-period shift identity
$\mathcal{D}(\phi; t, x - (\pi / \cos\phi) / 4) = \mathcal{D}_{\mathrm{even}}(\phi; t, x)$
whenever $\cos\phi \neq 0$. -/
theorem abSymDenom_shift_quarter_period {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t x : ℝ) :
    abSymDenom φ t (x - (Real.pi / Real.cos φ) / 4) = abEvenSymDenom φ t x := by
  rw [abSymDenom_def, (shift_quarter_trigs hcos x).1, abEvenSymDenom_def]; ring

private lemma period_trigs {φ : ℝ} (hcos : Real.cos φ ≠ 0) (x : ℝ) :
    let y := x + Real.pi / Real.cos φ; let k := akhmedievWavenumber φ
    Real.sin (k * y) = Real.sin (k * x) ∧ Real.cos (k * y) = Real.cos (k * x) ∧
      Real.sin (2 * k * y) = Real.sin (2 * k * x) ∧ Real.cos (2 * k * y) = Real.cos (2 * k * x) ∧
      Real.sin (3 * k * y) = Real.sin (3 * k * x) ∧
      Real.cos (3 * k * y) = Real.cos (3 * k * x) := by
  have h1 : akhmedievWavenumber φ * (x + Real.pi / Real.cos φ) =
      akhmedievWavenumber φ * x + 2 * Real.pi := by rw [akhmedievWavenumber_def]; field_simp [hcos]
  have h2 : 2 * akhmedievWavenumber φ * (x + Real.pi / Real.cos φ) =
      2 * akhmedievWavenumber φ * x + (2 : ℕ) * (2 * Real.pi) := by
    push_cast; linear_combination 2 * h1
  have h3 : 3 * akhmedievWavenumber φ * (x + Real.pi / Real.cos φ) =
      3 * akhmedievWavenumber φ * x + (3 : ℕ) * (2 * Real.pi) := by
    push_cast; linear_combination 3 * h1
  exact ⟨by rw [h1, Real.sin_add_two_pi], by rw [h1, Real.cos_add_two_pi],
    by rw [h2, Real.sin_add_nat_mul_two_pi], by rw [h2, Real.cos_add_nat_mul_two_pi],
    by rw [h3, Real.sin_add_nat_mul_two_pi], by rw [h3, Real.cos_add_nat_mul_two_pi]⟩

/-- Spatial $(\pi / \cos\phi)$-periodicity of `abSymDenom` when $\cos\phi \neq 0$. -/
theorem periodic_abSymDenom {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t : ℝ) :
    Function.Periodic (abSymDenom φ t) (Real.pi / Real.cos φ) := fun x ↦ by
  simp only [abSymDenom_def, (period_trigs hcos x).1]

/-- Spatial $(\pi / \cos\phi)$-periodicity of `abEvenSymDenom` when $\cos\phi \neq 0$. -/
theorem periodic_abEvenSymDenom {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t : ℝ) :
    Function.Periodic (abEvenSymDenom φ t) (Real.pi / Real.cos φ) := fun x ↦ by
  simp only [abEvenSymDenom_def, (period_trigs hcos x).2.1]

/-! ### 2. Spatially even Akhmediev breather profile (eq. (57)) -/

/-- Spatially even background-shifted Akhmediev breather profile
$u_{\mathrm{AB2}}(\phi; t, x) = \frac{(2 k^2 - \sigma^2)\cosh(\sigma t) + k \sigma \cos(k x) +
i k^2 \sigma \sinh(\sigma t)}{k (2 \cosh(\sigma t) k - \sigma \cos(k x))}$. -/
def abEvenProfile (φ t x : ℝ) : ℂ :=
  ((((2 * akhmedievWavenumber φ ^ 2 - akhmedievGrowth φ ^ 2) *
        Real.cosh (akhmedievGrowth φ * t) +
      akhmedievWavenumber φ * akhmedievGrowth φ *
        Real.cos (akhmedievWavenumber φ * x) : ℝ) : ℂ) +
    Complex.I * ((akhmedievWavenumber φ ^ 2 * akhmedievGrowth φ *
      Real.sinh (akhmedievGrowth φ * t) : ℝ) : ℂ)) /
  ((akhmedievWavenumber φ * (2 * Real.cosh (akhmedievGrowth φ * t) * akhmedievWavenumber φ -
    akhmedievGrowth φ * Real.cos (akhmedievWavenumber φ * x)) : ℝ) : ℂ)

lemma abEvenProfile_def (φ t x : ℝ) :
    abEvenProfile φ t x = ((((2 * akhmedievWavenumber φ ^ 2 - akhmedievGrowth φ ^ 2) *
        Real.cosh (akhmedievGrowth φ * t) + akhmedievWavenumber φ * akhmedievGrowth φ *
          Real.cos (akhmedievWavenumber φ * x) : ℝ) : ℂ) +
      Complex.I * ((akhmedievWavenumber φ ^ 2 * akhmedievGrowth φ *
        Real.sinh (akhmedievGrowth φ * t) : ℝ) : ℂ)) /
      ((akhmedievWavenumber φ * (2 * Real.cosh (akhmedievGrowth φ * t) * akhmedievWavenumber φ -
        akhmedievGrowth φ * Real.cos (akhmedievWavenumber φ * x)) : ℝ) : ℂ) := by rfl

@[simp, grind =] lemma abEvenProfile_zero_angle (t x : ℝ) : abEvenProfile 0 t x = 1 := by
  rw [abEvenProfile_def, akhmedievWavenumber_zero, akhmedievGrowth_zero]; norm_num

/-- Exact algebraic identification `abEvenProfile φ t x = PDE.akhmedievShiftedBreather φ 0 0 t x`
whenever $\cos\phi \neq 0$. -/
theorem abEvenProfile_eq_akhmedievShiftedBreather {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t x : ℝ) :
    abEvenProfile φ t x = akhmedievShiftedBreather φ 0 0 t x := by
  have hk_ne : akhmedievWavenumber φ ≠ 0 := by
    rw [akhmedievWavenumber_def]; exact mul_ne_zero two_ne_zero hcos
  let c : ℂ := ((2 * akhmedievWavenumber φ ^ 2 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 2 hk_ne))
  have h2k_minus : 2 * akhmedievWavenumber φ ^ 2 - akhmedievGrowth φ ^ 2 =
      2 * akhmedievWavenumber φ ^ 2 * Real.cos (2 * φ) := by
    rw [akhmedievWavenumber_def, akhmedievGrowth_eq_four_sin_cos, Real.cos_two_mul']
    linear_combination -8 * Real.cos φ ^ 2 * Real.sin_sq_add_cos_sq φ
  have hk_sig : akhmedievWavenumber φ * akhmedievGrowth φ =
      2 * akhmedievWavenumber φ ^ 2 * Real.sin φ := by
    rw [akhmedievWavenumber_def, akhmedievGrowth_eq_four_sin_cos]; ring
  have hk2_sig : akhmedievWavenumber φ ^ 2 * akhmedievGrowth φ =
      2 * akhmedievWavenumber φ ^ 2 * Real.sin (2 * φ) := by rw [akhmedievGrowth_def]; ring
  have hden : ((akhmedievWavenumber φ *
      (2 * Real.cosh (akhmedievGrowth φ * t) * akhmedievWavenumber φ -
        akhmedievGrowth φ * Real.cos (akhmedievWavenumber φ * x)) : ℝ) : ℂ) =
      c * (akhmedievDenom φ 0 0 t x : ℂ) := by
    dsimp only [c]; rw [← Complex.ofReal_mul]; congr 1
    rw [akhmedievDenom_def, sub_zero, sub_zero, akhmedievWavenumber_def,
      akhmedievGrowth_eq_four_sin_cos]; ring
  have hnum : ((((2 * akhmedievWavenumber φ ^ 2 - akhmedievGrowth φ ^ 2) *
          Real.cosh (akhmedievGrowth φ * t) + akhmedievWavenumber φ * akhmedievGrowth φ *
            Real.cos (akhmedievWavenumber φ * x) : ℝ) : ℂ) +
      Complex.I * ((akhmedievWavenumber φ ^ 2 * akhmedievGrowth φ *
        Real.sinh (akhmedievGrowth φ * t) : ℝ) : ℂ)) =
      c * akhmedievShiftedNumer φ 0 0 t x := by
    dsimp only [c]; rw [h2k_minus, hk_sig, hk2_sig, akhmedievShiftedNumer_def, sub_zero, sub_zero]
    push_cast; ring
  rw [abEvenProfile_def, hnum, hden, mul_div_mul_left _ _ hc_ne, akhmedievShiftedBreather_def]

/-- Spatial evenness $u_{\mathrm{AB2}}(\phi; t, -x) = u_{\mathrm{AB2}}(\phi; t, x)$. -/
@[simp, grind =] theorem abEvenProfile_even (φ t x : ℝ) :
    abEvenProfile φ t (-x) = abEvenProfile φ t x := by
  simp only [abEvenProfile_def, mul_neg, Real.cos_neg]

/-- Spatial $(\pi / \cos\phi)$-periodicity of `abEvenProfile` when $\cos\phi \neq 0$. -/
theorem periodic_abEvenProfile {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t : ℝ) :
    Function.Periodic (abEvenProfile φ t) (Real.pi / Real.cos φ) := fun x ↦ by
  rw [abEvenProfile_eq_akhmedievShiftedBreather hcos,
    abEvenProfile_eq_akhmedievShiftedBreather hcos]
  exact periodic_akhmedievShiftedBreather hcos 0 0 t x

/-- For $0 < \phi < \pi / 2$, `abEvenProfile φ` solves the background-shifted focusing cubic NLS
equation $i\,\partial_t u + \partial_x^2 u + 2(|u|^2 - 1) u = 0$. -/
theorem isNLSSolution_shifted_abEvenProfile {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsNLSSolution 2 (fun s ↦ s - 1) (abEvenProfile φ) := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  rw [show abEvenProfile φ = akhmedievShiftedBreather φ 0 0 from
    funext fun t ↦ funext fun x ↦ abEvenProfile_eq_akhmedievShiftedBreather hcos t x]
  exact isNLSSolution_akhmedievShiftedBreather
    (sin_lt_one_of_pos_of_lt_pi_div_two hφ₀ hφ₁).ne 0 0

/-- For $0 < \phi < \pi / 2$, `PDE.nlsPhaseGauge 2 (abEvenProfile φ)` solves the focusing cubic
NLS equation $i\,\partial_t v + \partial_x^2 v + 2|v|^2 v = 0$. -/
theorem isNLSSolution_nlsPhaseGauge_abEvenProfile {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsNLSSolution 2 id (nlsPhaseGauge 2 (abEvenProfile φ)) :=
  isNLSSolution_shifted_iff.mp (isNLSSolution_shifted_abEvenProfile hφ₀ hφ₁)

/-! ### 3. Closed-form periodic symmetry profiles, parity, and quarter-period reductions -/

/-- Closed-form numerator $\mathrm{Num}_1(\phi; t, x)$ of `abSym1Closed` (eq. (53), `.tex` lines
549–560). -/
def abSym1Numer (φ t x : ℝ) : ℂ :=
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  let cx := Real.cos (k * x); let c2x := Real.cos (2 * k * x); let c3x := Real.cos (3 * k * x)
  let s2x := Real.sin (2 * k * x); let sh := Real.sinh (σ * t); let sh2 := Real.sinh (2 * σ * t)
  let sh3 := Real.sinh (3 * σ * t); let ch := Real.cosh (σ * t); let ch2 := Real.cosh (2 * σ * t)
  let ch3 := Real.cosh (3 * σ * t)
  (192 * Complex.I * k ^ 4 * cx * sh - 80 * Complex.I * k ^ 6 * cx * sh +
      8 * Complex.I * k ^ 8 * cx * sh + 48 * k ^ 4 * σ * cx * ch - 8 * k ^ 6 * σ * cx * ch) * t +
    16 * k ^ 2 * c3x * sh - 8 * k ^ 4 * c3x * sh + k ^ 6 * c3x * sh + 24 * k ^ 4 * cx * sh -
    k ^ 6 * cx * sh + 32 * k ^ 2 * σ * sh2 - 8 * k ^ 4 * σ * sh2 - 48 * k ^ 2 * cx * sh3 +
    16 * k ^ 4 * cx * sh3 - 64 * k ^ 2 * cx * sh - 32 * k * σ * s2x * sh2 +
    8 * k ^ 3 * σ * s2x * sh2 - 64 * Complex.I * k * s2x + Complex.I * k ^ 4 * σ * c3x * ch -
    Complex.I * k ^ 4 * σ * cx * ch + 48 * Complex.I * k ^ 3 * s2x - 8 * Complex.I * k ^ 5 * s2x -
    4 * Complex.I * k ^ 6 * c2x - 64 * Complex.I * k ^ 2 * c2x - 48 * Complex.I * k ^ 4 * ch2 +
    32 * Complex.I * k ^ 4 * c2x + 64 * Complex.I * k ^ 2 * ch2 + 8 * Complex.I * k ^ 6 * ch2 -
    64 * Complex.I * σ * cx * ch - 16 * Complex.I * σ * cx * ch3 -
    64 * Complex.I * k * s2x * ch2 + 48 * Complex.I * k ^ 3 * s2x * ch2 -
    8 * Complex.I * k ^ 5 * s2x * ch2 + 16 * Complex.I * σ * c3x * ch - 128 * Complex.I * k ^ 2 +
    48 * Complex.I * k ^ 4 - 4 * Complex.I * k ^ 6 + 16 * Complex.I * k ^ 2 * σ * cx * ch3 +
    40 * Complex.I * k ^ 2 * σ * cx * ch - 8 * Complex.I * k ^ 2 * σ * c3x * ch

lemma abSym1Numer_def (φ t x : ℝ) :
    abSym1Numer φ t x = (let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
      let cx := Real.cos (k * x); let c2x := Real.cos (2 * k * x); let c3x := Real.cos (3 * k * x)
      let s2x := Real.sin (2 * k * x); let sh := Real.sinh (σ * t); let sh2 := Real.sinh (2 * σ * t)
      let sh3 := Real.sinh (3 * σ * t); let ch := Real.cosh (σ * t)
      let ch2 := Real.cosh (2 * σ * t); let ch3 := Real.cosh (3 * σ * t)
      (192 * Complex.I * k ^ 4 * cx * sh - 80 * Complex.I * k ^ 6 * cx * sh +
          8 * Complex.I * k ^ 8 * cx * sh + 48 * k ^ 4 * σ * cx * ch -
          8 * k ^ 6 * σ * cx * ch) * t +
        16 * k ^ 2 * c3x * sh - 8 * k ^ 4 * c3x * sh + k ^ 6 * c3x * sh + 24 * k ^ 4 * cx * sh -
        k ^ 6 * cx * sh + 32 * k ^ 2 * σ * sh2 - 8 * k ^ 4 * σ * sh2 - 48 * k ^ 2 * cx * sh3 +
        16 * k ^ 4 * cx * sh3 - 64 * k ^ 2 * cx * sh - 32 * k * σ * s2x * sh2 +
        8 * k ^ 3 * σ * s2x * sh2 - 64 * Complex.I * k * s2x + Complex.I * k ^ 4 * σ * c3x * ch -
        Complex.I * k ^ 4 * σ * cx * ch + 48 * Complex.I * k ^ 3 * s2x -
        8 * Complex.I * k ^ 5 * s2x - 4 * Complex.I * k ^ 6 * c2x - 64 * Complex.I * k ^ 2 * c2x -
        48 * Complex.I * k ^ 4 * ch2 + 32 * Complex.I * k ^ 4 * c2x +
        64 * Complex.I * k ^ 2 * ch2 + 8 * Complex.I * k ^ 6 * ch2 -
        64 * Complex.I * σ * cx * ch - 16 * Complex.I * σ * cx * ch3 -
        64 * Complex.I * k * s2x * ch2 + 48 * Complex.I * k ^ 3 * s2x * ch2 -
        8 * Complex.I * k ^ 5 * s2x * ch2 + 16 * Complex.I * σ * c3x * ch -
        128 * Complex.I * k ^ 2 + 48 * Complex.I * k ^ 4 - 4 * Complex.I * k ^ 6 +
        16 * Complex.I * k ^ 2 * σ * cx * ch3 + 40 * Complex.I * k ^ 2 * σ * cx * ch -
        8 * Complex.I * k ^ 2 * σ * c3x * ch) := by rfl

/-- Closed-form unshifted first periodic symmetry
$\mathrm{Sym}_1(\phi; t, x) = k(\phi) \mathrm{Num}_1(\phi; t, x) / \mathcal{D}(\phi; t, x)$
(eq. (52)). -/
def abSym1Closed (φ t x : ℝ) : ℂ :=
  (akhmedievWavenumber φ : ℂ) * abSym1Numer φ t x / (abSymDenom φ t x : ℂ)

lemma abSym1Closed_def (φ t x : ℝ) :
    abSym1Closed φ t x =
      (akhmedievWavenumber φ : ℂ) * abSym1Numer φ t x / (abSymDenom φ t x : ℂ) := by rfl

@[simp, grind =] lemma abSym1Closed_zero_angle (t x : ℝ) : abSym1Closed 0 t x = 0 := by
  rw [abSym1Closed_def, abSym1Numer_def, abSymDenom_zero_angle, akhmedievWavenumber_zero,
    akhmedievGrowth_zero]; dsimp only
  simp only [mul_zero, zero_mul, Real.sinh_zero, Real.cosh_zero, Complex.ofReal_zero,
    Complex.ofReal_one, Complex.ofReal_ofNat]; ring

@[simp, grind =] lemma abSym1Closed_pi_div_two (t x : ℝ) : abSym1Closed (Real.pi / 2) t x = 0 := by
  rw [abSym1Closed_def, akhmedievWavenumber_pi_div_two]; simp

/-- Closed-form numerator $\mathrm{Num}_2(\phi; t, x)$ of `abSym2Closed` (eq. (56), `.tex` lines
581–596). -/
def abSym2Numer (φ t x : ℝ) : ℂ :=
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  let sx := Real.sin (k * x); let s3x := Real.sin (3 * k * x); let c2x := Real.cos (2 * k * x)
  let sh := Real.sinh (σ * t); let sh2 := Real.sinh (2 * σ * t); let sh3 := Real.sinh (3 * σ * t)
  let ch := Real.cosh (σ * t); let ch2 := Real.cosh (2 * σ * t); let ch3 := Real.cosh (3 * σ * t)
  (512 * k ^ 2 * σ * sx * sh + 256 * Complex.I * k * σ * ch2 -
      2176 * Complex.I * k ^ 4 * sx * ch - 416 * k ^ 4 * σ * sx * sh +
      48 * k ^ 6 * σ * sx * sh + 608 * Complex.I * k ^ 6 * sx * ch -
      48 * Complex.I * k ^ 8 * sx * ch + 2048 * Complex.I * k ^ 2 * sx * ch +
      64 * Complex.I * k ^ 5 * σ + 64 * k ^ 7 * sh2 - 256 * Complex.I * k ^ 3 * σ * ch2 +
      192 * Complex.I * k ^ 3 * σ * c2x - 32 * Complex.I * k ^ 5 * σ * c2x -
      256 * Complex.I * k * σ * c2x - 512 * Complex.I * k ^ 3 * σ +
      64 * Complex.I * k ^ 5 * σ * ch2 + 512 * Complex.I * k * σ + 512 * k ^ 3 * sh2 -
      384 * k ^ 5 * sh2) * t -
    64 * k * σ * c2x * ch2 + 16 * k ^ 3 * σ * c2x * ch2 + 128 * k * σ - 32 * k ^ 2 * s3x * ch -
    64 * k * σ * c2x + 128 * k * σ * ch2 + 640 * k ^ 2 * sx * ch + 96 * k ^ 2 * sx * ch3 -
    112 * k ^ 4 * sx * ch + 6 * k ^ 6 * sx * ch + 16 * k ^ 4 * s3x * ch - 2 * k ^ 6 * s3x * ch -
    32 * k ^ 4 * sx * ch3 + 16 * k ^ 3 * σ * c2x + 128 * Complex.I * k * sh2 -
    128 * Complex.I * k ^ 3 * sh2 - 128 * Complex.I * k * c2x * sh2 -
    32 * Complex.I * σ * s3x * sh + 96 * Complex.I * k ^ 3 * c2x * sh2 -
    16 * Complex.I * k ^ 5 * c2x * sh2 + 128 * Complex.I * σ * sx * sh +
    32 * Complex.I * σ * sx * sh3 - 2 * Complex.I * k ^ 4 * σ * s3x * sh +
    16 * Complex.I * k ^ 2 * σ * s3x * sh - 80 * Complex.I * k ^ 2 * σ * sx * sh +
    6 * Complex.I * k ^ 4 * σ * sx * sh - 32 * Complex.I * k ^ 2 * σ * sx * sh3

lemma abSym2Numer_def (φ t x : ℝ) :
    abSym2Numer φ t x = (let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
      let sx := Real.sin (k * x); let s3x := Real.sin (3 * k * x); let c2x := Real.cos (2 * k * x)
      let sh := Real.sinh (σ * t); let sh2 := Real.sinh (2 * σ * t)
      let sh3 := Real.sinh (3 * σ * t); let ch := Real.cosh (σ * t)
      let ch2 := Real.cosh (2 * σ * t); let ch3 := Real.cosh (3 * σ * t)
      (512 * k ^ 2 * σ * sx * sh + 256 * Complex.I * k * σ * ch2 -
          2176 * Complex.I * k ^ 4 * sx * ch - 416 * k ^ 4 * σ * sx * sh +
          48 * k ^ 6 * σ * sx * sh + 608 * Complex.I * k ^ 6 * sx * ch -
          48 * Complex.I * k ^ 8 * sx * ch + 2048 * Complex.I * k ^ 2 * sx * ch +
          64 * Complex.I * k ^ 5 * σ + 64 * k ^ 7 * sh2 - 256 * Complex.I * k ^ 3 * σ * ch2 +
          192 * Complex.I * k ^ 3 * σ * c2x - 32 * Complex.I * k ^ 5 * σ * c2x -
          256 * Complex.I * k * σ * c2x - 512 * Complex.I * k ^ 3 * σ +
          64 * Complex.I * k ^ 5 * σ * ch2 + 512 * Complex.I * k * σ + 512 * k ^ 3 * sh2 -
          384 * k ^ 5 * sh2) * t -
        64 * k * σ * c2x * ch2 + 16 * k ^ 3 * σ * c2x * ch2 + 128 * k * σ -
        32 * k ^ 2 * s3x * ch - 64 * k * σ * c2x + 128 * k * σ * ch2 + 640 * k ^ 2 * sx * ch +
        96 * k ^ 2 * sx * ch3 - 112 * k ^ 4 * sx * ch + 6 * k ^ 6 * sx * ch +
        16 * k ^ 4 * s3x * ch - 2 * k ^ 6 * s3x * ch - 32 * k ^ 4 * sx * ch3 +
        16 * k ^ 3 * σ * c2x + 128 * Complex.I * k * sh2 - 128 * Complex.I * k ^ 3 * sh2 -
        128 * Complex.I * k * c2x * sh2 - 32 * Complex.I * σ * s3x * sh +
        96 * Complex.I * k ^ 3 * c2x * sh2 - 16 * Complex.I * k ^ 5 * c2x * sh2 +
        128 * Complex.I * σ * sx * sh + 32 * Complex.I * σ * sx * sh3 -
        2 * Complex.I * k ^ 4 * σ * s3x * sh + 16 * Complex.I * k ^ 2 * σ * s3x * sh -
        80 * Complex.I * k ^ 2 * σ * sx * sh + 6 * Complex.I * k ^ 4 * σ * sx * sh -
        32 * Complex.I * k ^ 2 * σ * sx * sh3) := by rfl

/-- Closed-form unshifted second periodic symmetry
$\mathrm{Sym}_2(\phi; t, x) = \mathrm{Num}_2(\phi; t, x) / \mathcal{D}(\phi; t, x)$
(eq. (55)). -/
def abSym2Closed (φ t x : ℝ) : ℂ := abSym2Numer φ t x / (abSymDenom φ t x : ℂ)

lemma abSym2Closed_def (φ t x : ℝ) :
    abSym2Closed φ t x = abSym2Numer φ t x / (abSymDenom φ t x : ℂ) := by rfl

@[simp, grind =] lemma abSym2Closed_pi_div_two (t x : ℝ) :
    abSym2Closed (Real.pi / 2) t x = 0 := by rw [abSym2Closed_def, abSymDenom_pi_div_two]; simp

/-- Closed-form numerator $\widehat{\mathrm{Num}}_1(\phi; t, x)$ of `abOddSym1` (eq. (59),
`.tex` lines 614–623). -/
def abOddSym1Numer (φ t x : ℝ) : ℂ :=
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  let sx := Real.sin (k * x); let s2x := Real.sin (2 * k * x); let s3x := Real.sin (3 * k * x)
  let sh := Real.sinh (σ * t); let sh2 := Real.sinh (2 * σ * t); let sh3 := Real.sinh (3 * σ * t)
  let ch := Real.cosh (σ * t); let ch2 := Real.cosh (2 * σ * t); let ch3 := Real.cosh (3 * σ * t)
  (((48 * σ * k ^ 4 - 8 * σ * k ^ 6) * ch +
      (192 * Complex.I * k ^ 4 + 8 * Complex.I * k ^ 8 - 80 * Complex.I * k ^ 6) * sh) * t +
    ((-16 * Complex.I * σ + 16 * Complex.I * σ * k ^ 2) * ch3 +
      (-64 * Complex.I * σ + 40 * Complex.I * σ * k ^ 2 - Complex.I * k ^ 4 * σ) * ch +
      (16 * k ^ 4 - 48 * k ^ 2) * sh3 + (-64 * k ^ 2 - k ^ 6 + 24 * k ^ 4) * sh)) * sx +
  ((-48 * Complex.I * k ^ 3 + 64 * Complex.I * k + 8 * Complex.I * k ^ 5) * ch2 +
    (32 * σ * k - 8 * σ * k ^ 3) * sh2 +
    (8 * Complex.I * k ^ 5 - 48 * Complex.I * k ^ 3 + 64 * Complex.I * k)) * s2x +
  ((8 * Complex.I * σ * k ^ 2 - Complex.I * σ * k ^ 4 - 16 * Complex.I * σ) * ch +
    (8 * k ^ 4 - 16 * k ^ 2 - k ^ 6) * sh) * s3x

lemma abOddSym1Numer_def (φ t x : ℝ) :
    abOddSym1Numer φ t x = (let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
      let sx := Real.sin (k * x); let s2x := Real.sin (2 * k * x); let s3x := Real.sin (3 * k * x)
      let sh := Real.sinh (σ * t); let sh2 := Real.sinh (2 * σ * t)
      let sh3 := Real.sinh (3 * σ * t); let ch := Real.cosh (σ * t)
      let ch2 := Real.cosh (2 * σ * t); let ch3 := Real.cosh (3 * σ * t)
      (((48 * σ * k ^ 4 - 8 * σ * k ^ 6) * ch +
          (192 * Complex.I * k ^ 4 + 8 * Complex.I * k ^ 8 - 80 * Complex.I * k ^ 6) * sh) * t +
        ((-16 * Complex.I * σ + 16 * Complex.I * σ * k ^ 2) * ch3 +
          (-64 * Complex.I * σ + 40 * Complex.I * σ * k ^ 2 - Complex.I * k ^ 4 * σ) * ch +
          (16 * k ^ 4 - 48 * k ^ 2) * sh3 + (-64 * k ^ 2 - k ^ 6 + 24 * k ^ 4) * sh)) * sx +
      ((-48 * Complex.I * k ^ 3 + 64 * Complex.I * k + 8 * Complex.I * k ^ 5) * ch2 +
        (32 * σ * k - 8 * σ * k ^ 3) * sh2 +
        (8 * Complex.I * k ^ 5 - 48 * Complex.I * k ^ 3 + 64 * Complex.I * k)) * s2x +
      ((8 * Complex.I * σ * k ^ 2 - Complex.I * σ * k ^ 4 - 16 * Complex.I * σ) * ch +
        (8 * k ^ 4 - 16 * k ^ 2 - k ^ 6) * sh) * s3x) := by rfl

/-- Closed-form spatially odd periodic symmetry
$\widehat{\mathrm{Sym}}_1(\phi; t, x) =
k(\phi) \widehat{\mathrm{Num}}_1(\phi; t, x) / \mathcal{D}_{\mathrm{even}}(\phi; t, x)$
(eq. (58)). -/
def abOddSym1 (φ t x : ℝ) : ℂ :=
  (akhmedievWavenumber φ : ℂ) * abOddSym1Numer φ t x / (abEvenSymDenom φ t x : ℂ)

lemma abOddSym1_def (φ t x : ℝ) :
    abOddSym1 φ t x =
      (akhmedievWavenumber φ : ℂ) * abOddSym1Numer φ t x / (abEvenSymDenom φ t x : ℂ) := by rfl

@[simp, grind =] lemma abOddSym1_zero_angle (t x : ℝ) : abOddSym1 0 t x = 0 := by
  rw [abOddSym1_def, abOddSym1Numer_def, abEvenSymDenom_zero_angle, akhmedievWavenumber_zero,
    akhmedievGrowth_zero]; dsimp only
  simp only [mul_zero, zero_mul, Real.sinh_zero, Real.cosh_zero, Complex.ofReal_zero,
    Complex.ofReal_one, Complex.ofReal_ofNat]; ring

@[simp, grind =] lemma abOddSym1_pi_div_two (t x : ℝ) : abOddSym1 (Real.pi / 2) t x = 0 := by
  rw [abOddSym1_def, akhmedievWavenumber_pi_div_two]; simp

/-- Closed-form numerator $\mathrm{Num}_{2,\mathrm{even}}(\phi; t, x)$ of `abEvenSym2`
(eq. (61), `.tex` lines 635–649). -/
def abEvenSym2Numer (φ t x : ℝ) : ℂ :=
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  let cx := Real.cos (k * x); let c2x := Real.cos (2 * k * x); let c3x := Real.cos (3 * k * x)
  let sh := Real.sinh (σ * t); let sh2 := Real.sinh (2 * σ * t); let sh3 := Real.sinh (3 * σ * t)
  let ch := Real.cosh (σ * t); let ch2 := Real.cosh (2 * σ * t); let ch3 := Real.cosh (3 * σ * t)
  (256 * Complex.I * σ * k - 192 * Complex.I * k ^ 3 * σ + 32 * Complex.I * k ^ 5 * σ) * t * c2x +
    ((2176 * Complex.I * k ^ 4 + 48 * Complex.I * k ^ 8 - 2048 * Complex.I * k ^ 2 -
        608 * Complex.I * k ^ 6) * ch +
      (416 * σ * k ^ 4 - 48 * σ * k ^ 6 - 512 * σ * k ^ 2) * sh) * t * cx -
    64 * k * ((6 * k ^ 4 - 8 * k ^ 2 - k ^ 6) * sh2 +
      (4 * Complex.I * σ * k ^ 2 - Complex.I * k ^ 4 * σ - 4 * Complex.I * σ) * ch2 +
      (-Complex.I * k ^ 4 * σ + 8 * Complex.I * σ * k ^ 2 - 8 * Complex.I * σ)) * t +
    ((-2 * k ^ 6 - 32 * k ^ 2 + 16 * k ^ 4) * ch +
      (-2 * Complex.I * σ * k ^ 4 + 16 * Complex.I * σ * k ^ 2 - 32 * Complex.I * σ) * sh) * c3x +
    ((64 * σ * k - 16 * σ * k ^ 3) * ch2 +
      (-96 * Complex.I * k ^ 3 + 128 * Complex.I * k + 16 * Complex.I * k ^ 5) * sh2 +
      (64 * σ * k - 16 * σ * k ^ 3)) * c2x +
    ((-96 * k ^ 2 + 32 * k ^ 4) * ch3 + (-640 * k ^ 2 + 112 * k ^ 4 - 6 * k ^ 6) * ch +
      (32 * Complex.I * σ * k ^ 2 - 32 * Complex.I * σ) * sh3 +
      (-6 * Complex.I * σ * k ^ 4 + 80 * Complex.I * σ * k ^ 2 - 128 * Complex.I * σ) * sh) * cx -
    64 * k * ((2 * Complex.I * k ^ 2 - 2 * Complex.I) * sh2 - 2 * σ * ch2 - 2 * σ)

lemma abEvenSym2Numer_def (φ t x : ℝ) :
    abEvenSym2Numer φ t x = (let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
      let cx := Real.cos (k * x); let c2x := Real.cos (2 * k * x); let c3x := Real.cos (3 * k * x)
      let sh := Real.sinh (σ * t); let sh2 := Real.sinh (2 * σ * t)
      let sh3 := Real.sinh (3 * σ * t); let ch := Real.cosh (σ * t)
      let ch2 := Real.cosh (2 * σ * t); let ch3 := Real.cosh (3 * σ * t)
      (256 * Complex.I * σ * k - 192 * Complex.I * k ^ 3 * σ +
          32 * Complex.I * k ^ 5 * σ) * t * c2x +
        ((2176 * Complex.I * k ^ 4 + 48 * Complex.I * k ^ 8 - 2048 * Complex.I * k ^ 2 -
            608 * Complex.I * k ^ 6) * ch +
          (416 * σ * k ^ 4 - 48 * σ * k ^ 6 - 512 * σ * k ^ 2) * sh) * t * cx -
        64 * k * ((6 * k ^ 4 - 8 * k ^ 2 - k ^ 6) * sh2 +
          (4 * Complex.I * σ * k ^ 2 - Complex.I * k ^ 4 * σ - 4 * Complex.I * σ) * ch2 +
          (-Complex.I * k ^ 4 * σ + 8 * Complex.I * σ * k ^ 2 - 8 * Complex.I * σ)) * t +
        ((-2 * k ^ 6 - 32 * k ^ 2 + 16 * k ^ 4) * ch +
          (-2 * Complex.I * σ * k ^ 4 + 16 * Complex.I * σ * k ^ 2 -
            32 * Complex.I * σ) * sh) * c3x +
        ((64 * σ * k - 16 * σ * k ^ 3) * ch2 +
          (-96 * Complex.I * k ^ 3 + 128 * Complex.I * k + 16 * Complex.I * k ^ 5) * sh2 +
          (64 * σ * k - 16 * σ * k ^ 3)) * c2x +
        ((-96 * k ^ 2 + 32 * k ^ 4) * ch3 + (-640 * k ^ 2 + 112 * k ^ 4 - 6 * k ^ 6) * ch +
          (32 * Complex.I * σ * k ^ 2 - 32 * Complex.I * σ) * sh3 +
          (-6 * Complex.I * σ * k ^ 4 + 80 * Complex.I * σ * k ^ 2 -
            128 * Complex.I * σ) * sh) * cx -
        64 * k * ((2 * Complex.I * k ^ 2 - 2 * Complex.I) * sh2 - 2 * σ * ch2 - 2 * σ)) := by rfl

/-- Closed-form spatially even periodic symmetry
$\mathrm{Sym}_{2,\mathrm{even}}(\phi; t, x) =
\mathrm{Num}_{2,\mathrm{even}}(\phi; t, x) / \mathcal{D}_{\mathrm{even}}(\phi; t, x)$
(eq. (60)). -/
def abEvenSym2 (φ t x : ℝ) : ℂ := abEvenSym2Numer φ t x / (abEvenSymDenom φ t x : ℂ)

lemma abEvenSym2_def (φ t x : ℝ) :
    abEvenSym2 φ t x = abEvenSym2Numer φ t x / (abEvenSymDenom φ t x : ℂ) := by rfl

@[simp, grind =] lemma abEvenSym2_pi_div_two (t x : ℝ) : abEvenSym2 (Real.pi / 2) t x = 0 := by
  rw [abEvenSym2_def, abEvenSymDenom_pi_div_two]; simp

/-- Spatial $(\pi / \cos\phi)$-periodicity of `abSym1Closed` when $\cos\phi \neq 0$. -/
theorem periodic_abSym1Closed {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t : ℝ) :
    Function.Periodic (abSym1Closed φ t) (Real.pi / Real.cos φ) := fun x ↦ by
  obtain ⟨_, hcx, hs2x, hc2x, _, hc3x⟩ := period_trigs hcos x
  have hnum : abSym1Numer φ t (x + Real.pi / Real.cos φ) = abSym1Numer φ t x := by
    simp only [abSym1Numer_def, hcx, hc2x, hc3x, hs2x]
  rw [abSym1Closed_def, abSym1Closed_def, hnum, periodic_abSymDenom hcos t x]

/-- Spatial $(\pi / \cos\phi)$-periodicity of `abSym2Closed` when $\cos\phi \neq 0$. -/
theorem periodic_abSym2Closed {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t : ℝ) :
    Function.Periodic (abSym2Closed φ t) (Real.pi / Real.cos φ) := fun x ↦ by
  obtain ⟨hsx, _, _, hc2x, hs3x, _⟩ := period_trigs hcos x
  have hnum : abSym2Numer φ t (x + Real.pi / Real.cos φ) = abSym2Numer φ t x := by
    simp only [abSym2Numer_def, hsx, hs3x, hc2x]
  rw [abSym2Closed_def, abSym2Closed_def, hnum, periodic_abSymDenom hcos t x]

/-- Spatial $(\pi / \cos\phi)$-periodicity of `abOddSym1` when $\cos\phi \neq 0$. -/
theorem periodic_abOddSym1 {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t : ℝ) :
    Function.Periodic (abOddSym1 φ t) (Real.pi / Real.cos φ) := fun x ↦ by
  obtain ⟨hsx, _, hs2x, _, hs3x, _⟩ := period_trigs hcos x
  have hnum : abOddSym1Numer φ t (x + Real.pi / Real.cos φ) = abOddSym1Numer φ t x := by
    simp only [abOddSym1Numer_def, hsx, hs2x, hs3x]
  rw [abOddSym1_def, abOddSym1_def, hnum, periodic_abEvenSymDenom hcos t x]

/-- Spatial $(\pi / \cos\phi)$-periodicity of `abEvenSym2` when $\cos\phi \neq 0$. -/
theorem periodic_abEvenSym2 {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t : ℝ) :
    Function.Periodic (abEvenSym2 φ t) (Real.pi / Real.cos φ) := fun x ↦ by
  obtain ⟨_, hcx, _, hc2x, _, hc3x⟩ := period_trigs hcos x
  have hnum : abEvenSym2Numer φ t (x + Real.pi / Real.cos φ) = abEvenSym2Numer φ t x := by
    simp only [abEvenSym2Numer_def, hcx, hc2x, hc3x]
  rw [abEvenSym2_def, abEvenSym2_def, hnum, periodic_abEvenSymDenom hcos t x]

/-- Spatial oddness of `abOddSym1` in $x$. -/
@[simp, grind =] theorem abOddSym1_neg (φ t x : ℝ) :
    abOddSym1 φ t (-x) = -abOddSym1 φ t x := by
  have hnum : abOddSym1Numer φ t (-x) = -abOddSym1Numer φ t x := by
    simp only [abOddSym1Numer_def, mul_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  rw [abOddSym1_def, abOddSym1_def, hnum, abEvenSymDenom_neg_space, mul_neg, neg_div]

/-- Vanishing at the spatial origin $\widehat{\mathrm{Sym}}_1(\phi; t, 0) = 0$. -/
@[simp, grind =] theorem abOddSym1_zero_right (φ t : ℝ) : abOddSym1 φ t 0 = 0 := by
  simp [abOddSym1_def, abOddSym1Numer_def]

/-- Spatial evenness of `abEvenSym2` in $x$. -/
@[simp, grind =] theorem abEvenSym2_neg (φ t x : ℝ) :
    abEvenSym2 φ t (-x) = abEvenSym2 φ t x := by
  simp only [abEvenSym2_def, abEvenSym2Numer_def, abEvenSymDenom_neg_space, mul_neg, Real.cos_neg]

/-- Time-reversal anti-conjugation symmetry
$\widehat{\mathrm{Sym}}_1(\phi; -t, x) = -\overline{\widehat{\mathrm{Sym}}_1(\phi; t, x)}$. -/
theorem abOddSym1_neg_time (φ t x : ℝ) :
    abOddSym1 φ (-t) x = -starRingEnd ℂ (abOddSym1 φ t x) := by
  rw [abOddSym1_def, abOddSym1_def, abEvenSymDenom_neg_time, map_div₀, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]
  have hnum : abOddSym1Numer φ (-t) x = -starRingEnd ℂ (abOddSym1Numer φ t x) := by
    simp only [abOddSym1Numer_def, show 2 * akhmedievGrowth φ * -t =
        -(2 * akhmedievGrowth φ * t) by ring,
      show 3 * akhmedievGrowth φ * -t = -(3 * akhmedievGrowth φ * t) by ring,
      mul_neg, Real.sinh_neg, Real.cosh_neg, Complex.ofReal_neg,
      map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hnum, mul_neg, neg_div]

/-- Time-reversal conjugation symmetry
$\mathrm{Sym}_{2,\mathrm{even}}(\phi; -t, x) =
\overline{\mathrm{Sym}_{2,\mathrm{even}}(\phi; t, x)}$. -/
theorem abEvenSym2_neg_time (φ t x : ℝ) :
    abEvenSym2 φ (-t) x = starRingEnd ℂ (abEvenSym2 φ t x) := by
  rw [abEvenSym2_def, abEvenSym2_def, abEvenSymDenom_neg_time, map_div₀, Complex.conj_ofReal]
  congr 1
  simp only [abEvenSym2Numer_def, show 2 * akhmedievGrowth φ * -t =
      -(2 * akhmedievGrowth φ * t) by ring,
    show 3 * akhmedievGrowth φ * -t = -(3 * akhmedievGrowth φ * t) by ring,
    mul_neg, Real.sinh_neg, Real.cosh_neg, Complex.ofReal_neg,
    map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Quarter-period shift and spatial odd-part reduction (eq. (58)): whenever
$\cos\phi \neq 0$, the odd part of $x \mapsto \mathrm{Sym}_1(\phi; t, x - (\pi / \cos\phi) / 4)$
equals `abOddSym1 φ t x`. -/
theorem abOddSym1_eq_oddPart_shift {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t x : ℝ) :
    (abSym1Closed φ t (x - (Real.pi / Real.cos φ) / 4) -
      abSym1Closed φ t (-x - (Real.pi / Real.cos φ) / 4)) / 2 = abOddSym1 φ t x := by
  obtain ⟨_, hcp, hs2p, hc2p, _, hc3p⟩ := shift_quarter_trigs hcos x
  obtain ⟨_, hcn, hs2n, hc2n, _, hc3n⟩ := shift_quarter_trigs hcos (-x)
  have hnum : (abSym1Numer φ t (x - (Real.pi / Real.cos φ) / 4) -
      abSym1Numer φ t (-x - (Real.pi / Real.cos φ) / 4)) / 2 = abOddSym1Numer φ t x := by
    rw [abSym1Numer_def, abSym1Numer_def, abOddSym1Numer_def]
    simp only [hcp, hc2p, hc3p, hs2p, hcn, hc2n, hc3n, hs2n,
      mul_neg, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]; ring
  rw [abSym1Closed_def, abSym1Closed_def, abSymDenom_shift_quarter_period hcos t x,
    abSymDenom_shift_quarter_period hcos t (-x), abEvenSymDenom_neg_space, abOddSym1_def, ← hnum]
  ring

/-- Quarter-period shift reduction (eq. (60)): whenever $\cos\phi \neq 0$, shifting
$\mathrm{Sym}_2$ by $-(\pi / \cos\phi) / 4$ gives `abEvenSym2 φ t x`. -/
theorem abEvenSym2_eq_shift {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t x : ℝ) :
    abSym2Closed φ t (x - (Real.pi / Real.cos φ) / 4) = abEvenSym2 φ t x := by
  obtain ⟨hsp, _, _, hc2p, hs3p, _⟩ := shift_quarter_trigs hcos x
  have hnum : abSym2Numer φ t (x - (Real.pi / Real.cos φ) / 4) = abEvenSym2Numer φ t x := by
    rw [abSym2Numer_def, abEvenSym2Numer_def]; simp only [hsp, hs3p, hc2p, Complex.ofReal_neg]; ring
  rw [abSym2Closed_def, abSymDenom_shift_quarter_period hcos, hnum, abEvenSym2_def]

end Papers.arxiv_2011_11402

end
