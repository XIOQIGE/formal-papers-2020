module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Yong Zeng, Shi Jin, Chao-Kai Wen,
   Pingping Xu, "Communication and Localization with Extremely Large Lens Antenna Array",
   arXiv:2012.11161 (v1), https://arxiv.org/abs/2012.11161. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11161.Geometry

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# ExLens Fresnel Approximation Error, Far-Field Limits, and Focusing Window Analysis

This module formalizes the asymptotic derivation of the closed-form ExLens array response, the
far-field continuity and convergence analysis together with its fixed-focal-radius failure mode,
and the near-field energy-focusing window formulas and finite-focal-radius discrepancies from
`arXiv:2012.11161v1`, under standard Lean axioms.

## Main declarations
* Fresnel bounds & asymptotics: `abs_sqrt_sub_quad_source_le`, `abs_sqrt_arc_sub_quad_le`,
  `abs_sqrt_leftFocal_sub_quad_le`, `abs_amplitude_ratio_sub_one_le`, `responseApproxErrorBound`,
  `norm_arrayResponseExactNormalized_sub_closed_le`,
  `norm_arrayResponseExactNormalized_sub_closed_design1_le`,
  `norm_arrayResponseExactNormalized_sub_closed_design2_le`,
  `tendsto_arrayResponseExactNormalized_sub_closed_design1`,
  `tendsto_arrayResponseExactNormalized_sub_closed_design2`,
  `tendsto_arrayResponseClosed_design2_to_design1`.
* Far-field main lobe, continuity, limits & fixed-`F` counterexamples: `norm_jaClosed_sub_le`,
  `norm_jaClosed_sub_zero_le`, `continuous_jaClosed`, `tendsto_jaClosed_zero`,
  `farFieldArrayResponse_eq_zero_of_sin_sub_eq`, `farFieldMainLobe_nulls_and_width`,
  `tendsto_arrayResponseClosed_of_tendsto_alpha_zero`, `tendsto_arrayResponseClosed_design1_atTop`,
  `tendsto_arrayResponseClosed_design2_atTop`, `tendsto_arrayResponseClosed_design1_theta_zero`,
  `tendsto_arrayResponseClosed_design2_theta_zero`, `tendsto_arrayResponseClosed_fixed_F_design1`,
  `tendsto_arrayResponseClosed_fixed_F_design2`, `re_jaClosed_five_pi_zero_one_lt_one`,
  `jaClosed_fixed_F_ne_farField_witness`, `not_tendsto_arrayResponseClosed_eq_farField_design1`,
  `not_tendsto_arrayResponseClosed_eq_farField_design2`.
* Focusing window, `Complex.erf` zeros, `|φ|`-monotonicity & finite-`F` discrepancies:
  `windowQuad1`, `windowQuad2`, `windowDisc1`, `windowDisc2`, `windowLeftEdge`, `windowRightEdge`,
  `windowCenter`, `windowWidth`, `windowCenterApprox`, `windowWidthApprox`,
  `windowWidthApprox_neg`, `windowWidthApprox_design1_antitoneOn_Icc`,
  `windowWidthApprox_design2_monotoneOn_Icc`, `windowArg1_eq_zero_iff`, `windowArg2_eq_zero_iff`,
  `erf_windowArg1_eq_zero_iff`, `erf_windowArg2_eq_zero_iff`, `windowCenter_eq_w6`,
  `windowWidth_eq_w7`, `windowWidth_eq_rationalized`, `windowDisc1_pos_of_cond`,
  `windowDisc2_pos_of_cond`, `windowLeftEdge_mem_Ioo`, `windowQuad1_eq_zero_iff_of_mem_Ioo`,
  `existsUnique_windowQuad1_mem_Ioo`, `windowRightEdge_mem_Ioo`,
  `windowQuad2_eq_zero_iff_of_mem_Ioo`, `existsUnique_windowQuad2_mem_Ioo`,
  `existsUnique_erf_windowArg1_mem_Ioo`, `existsUnique_erf_windowArg2_mem_Ioo`,
  `alphaParamOfSin_design2_pos`, `tendsto_windowCenter_atTop`, `tendsto_windowWidth_atTop`,
  `tendsto_windowWidthApprox_design2_atTop`, `windowWidth_design1_ne_approx`,
  `windowWidth_design2_ne_approx`, `windowCenter_design2_ne_sin`, `window_uniqueness_cond_witness`.

## Source correspondence (`paper.tex`, `arXiv:2012.11161v1`)
* Theorem 1 (`\label{t1}`, `\eqref{response}`, lines 394–395), Appendix A (`\label{A}`,
  `\eqref{a1}`–`\eqref{a6}`): `abs_sqrt_sub_quad_source_le` to
  `tendsto_arrayResponseClosed_design2_to_design1`.
* Section III (`\label{property}`, lines 421–426, 531), Lemma 1 (`\label{lem1}`, `\eqref{sv1}`),
  Appendix B (`\label{B}`): `norm_jaClosed_sub_zero_le` to
  `not_tendsto_arrayResponseClosed_eq_farField_design2`.
* Section III.B–C, Lemma 2 (`\label{lem2}`, `\eqref{width1}`–`\eqref{width2}`, lines 476–492,
  566–573), Appendix C (`\label{C}`, `\eqref{w2}`–`\eqref{w7}`): `windowQuad1` to
  `window_uniqueness_cond_witness`.

## Formalization Notes
* Note 1 (Lemma 1, eq. (12), Appendix B): asserts convergence
  of `arrayResponseClosed` to `farFieldArrayResponse` as `d → ∞` (`F₀ → ∞` in Design 2) at fixed
  `F`, which fails for `θ ≠ 0` (`not_tendsto_arrayResponseClosed_eq_farField_design1`, `_design2`).
* Note 2 (Lemma 2, eqs. (15)–(16), Appendix C): writes exact equalities
  `v_c = sin φ` and `Δv = D_y |c - cos² φ / d|` for `F → ∞` asymptotics;
  disproved at finite `F` (`windowWidth_design1_ne_approx`, `windowWidth_design2_ne_approx`,
  `windowCenter_design2_ne_sin`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2012_11161

/-! ### 1. Fresnel Approximation Bounds and Asymptotics -/

private lemma abs_sub_sq_bounds_of_abs_le {d y : ℝ} (hd : 0 < d) (hy : |y| ≤ d / 2)
    (s : ℝ) (hs : |s| ≤ 1) :
    (d - |y|) ^ 2 ≤ d ^ 2 + y ^ 2 - 2 * d * y * s ∧
      d ^ 2 + y ^ 2 - 2 * d * y * s ≤ (d + |y|) ^ 2 ∧
      (d / 2) ^ 2 ≤ d ^ 2 + y ^ 2 - 2 * d * y * s := by
  have hys_abs : |y * s| ≤ |y| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg y) hs
  have hys1 : 2 * d * (y * s) ≤ 2 * d * |y| :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hys_abs) (by positivity)
  have hys2 : -(2 * d * |y|) ≤ 2 * d * (y * s) := by
    linarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le hys_abs) (by positivity : 0 ≤ 2 * d)]
  have hlo : (d / 2) ^ 2 ≤ (d - |y|) ^ 2 := by nlinarith
  have h_lb : (d - |y|) ^ 2 ≤ d ^ 2 + y ^ 2 - 2 * d * y * s := by nlinarith [sq_nonneg d, sq_abs y]
  exact ⟨h_lb, by nlinarith [sq_nonneg d, sq_abs y], hlo.trans h_lb⟩

/-- Explicit Taylor-quadratic approximation error bound for the source-to-lens distance
`‖u - p‖ = √(d² + y² - 2 d y sin φ)` when `0 < d` and `|y| ≤ d / 2`. -/
theorem abs_sqrt_sub_quad_source_le {d y : ℝ} (hd : 0 < d) (hy : |y| ≤ d / 2) (φ : ℝ) :
    |Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
        (d - y * Real.sin φ + y ^ 2 * Real.cos φ ^ 2 / (2 * d))| ≤ 2 * |y| ^ 3 / d ^ 2 := by
  set r := Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ)
  set g := d - y * Real.sin φ + y ^ 2 * Real.cos φ ^ 2 / (2 * d)
  have hrad := abs_sub_sq_bounds_of_abs_le hd hy (Real.sin φ) (Real.abs_sin_le_one φ)
  have hr_ge : d / 2 ≤ r := Real.le_sqrt_of_sq_le hrad.2.2
  have hysin : y * Real.sin φ ≤ |y| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one φ))
  have hsum_ge : d ≤ r + g := by
    dsimp only [g]; linarith [show 0 ≤ y ^ 2 * Real.cos φ ^ 2 / (2 * d) by positivity]
  have hdiff_sq : r ^ 2 - g ^ 2 =
      y ^ 3 * Real.sin φ * Real.cos φ ^ 2 / d - y ^ 4 * Real.cos φ ^ 4 / (4 * d ^ 2) := by
    rw [Real.sq_sqrt ((sq_nonneg (d / 2)).trans hrad.2.2)]; dsimp only [g]
    rw [show d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ = d ^ 2 +
      y ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) - 2 * d * y * Real.sin φ by
        rw [Real.sin_sq_add_cos_sq φ, mul_one]]
    field_simp [hd.ne']; ring
  have hnum_bound : |r ^ 2 - g ^ 2| ≤ 2 * |y| ^ 3 / d := by
    rw [hdiff_sq]
    have ht1 : |y ^ 3 * Real.sin φ * Real.cos φ ^ 2 / d| ≤ |y| ^ 3 / d := by
      rw [abs_div, abs_of_pos hd, abs_mul, abs_mul, abs_pow, abs_pow]
      have hcos2 : |Real.cos φ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
      have hprod : |y| ^ 3 * |Real.sin φ| * |Real.cos φ| ^ 2 ≤ |y| ^ 3 * 1 * 1 := by
        gcongr; exact Real.abs_sin_le_one φ
      exact (div_le_div_of_nonneg_right hprod hd.le).trans_eq (by ring)
    have ht2 : |y ^ 4 * Real.cos φ ^ 4 / (4 * d ^ 2)| ≤ |y| ^ 3 / d := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * d ^ 2), abs_mul, abs_pow, abs_pow]
      have hcos4 : |Real.cos φ| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
      have hy4 : |y| ^ 4 * |Real.cos φ| ^ 4 ≤ (d / 2) * |y| ^ 3 * 1 :=
        (mul_le_mul_of_nonneg_left hcos4 (by positivity)).trans
          (by rw [show |y| ^ 4 * 1 = |y| * |y| ^ 3 * 1 by ring]; gcongr)
      exact (div_le_div_of_nonneg_right hy4 (by positivity)).trans
        ((by field_simp [hd.ne']; ring :
            (d / 2) * |y| ^ 3 * 1 / (4 * d ^ 2) = |y| ^ 3 / (8 * d)).trans_le
          (div_le_div_of_nonneg_left (by positivity) hd (by linarith)))
    exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hrg_pos : 0 < r + g := lt_of_lt_of_le hd hsum_ge
  rw [show |r - g| = |r ^ 2 - g ^ 2| / (r + g) by
    rw [← show (r - g) * (r + g) = r ^ 2 - g ^ 2 by ring, abs_mul, abs_of_pos hrg_pos,
      mul_div_cancel_right₀ _ hrg_pos.ne']]
  exact (div_le_div_of_nonneg_right hnum_bound hrg_pos.le).trans
    ((div_le_div_of_nonneg_left (by positivity) hd hsum_ge).trans_eq (by ring))

/-- Explicit Taylor-quadratic approximation error bound for the lens-to-arc path difference
`‖p - b‖ - ‖p - b₀‖ = √(F² + y² + 2 y F sin θ) - √(F² + y²)` when `0 < F` and `|y| ≤ F / 2`. -/
theorem abs_sqrt_arc_sub_quad_le {F y : ℝ} (hF : 0 < F) (hy : |y| ≤ F / 2) (θ : ℝ) :
    |Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2) -
        (y * Real.sin θ - y ^ 2 * Real.sin θ ^ 2 / (2 * F))| ≤ 4 * |y| ^ 3 / F ^ 2 := by
  have h1 := abs_sqrt_sub_quad_source_le hF hy (-θ)
  have h2 := abs_sqrt_sub_quad_source_le hF hy 0
  rw [Real.sin_neg, Real.cos_neg, show F ^ 2 + y ^ 2 - 2 * F * y * (-Real.sin θ) =
    F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ by ring] at h1
  rw [Real.sin_zero, Real.cos_zero,
    show F ^ 2 + y ^ 2 - 2 * F * y * 0 = F ^ 2 + y ^ 2 by ring] at h2
  have hquad_eq : (F - y * (-Real.sin θ) + y ^ 2 * Real.cos θ ^ 2 / (2 * F)) -
      (F - y * 0 + y ^ 2 * 1 ^ 2 / (2 * F)) =
      y * Real.sin θ - y ^ 2 * Real.sin θ ^ 2 / (2 * F) := by
    field_simp [hF.ne']; linear_combination y ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [show Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2) -
        (y * Real.sin θ - y ^ 2 * Real.sin θ ^ 2 / (2 * F)) =
      (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) -
          (F - y * (-Real.sin θ) + y ^ 2 * Real.cos θ ^ 2 / (2 * F))) -
        (Real.sqrt (F ^ 2 + y ^ 2) - (F - y * 0 + y ^ 2 * 1 ^ 2 / (2 * F))) by
      rw [← hquad_eq]; ring]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Explicit quadratic approximation error bound for Design 2 left-focal path difference
`√(F₀² + y²) - F₀` vs `y² / (2 F₀)` for all `y : ℝ` and `0 < F₀`. -/
theorem abs_sqrt_leftFocal_sub_quad_le {F₀ y : ℝ} (hF₀ : 0 < F₀) :
    |Real.sqrt (F₀ ^ 2 + y ^ 2) - F₀ - y ^ 2 / (2 * F₀)| ≤ 2 * |y| ^ 3 / F₀ ^ 2 := by
  by_cases hy0 : y = 0
  · subst hy0; simp [Real.sqrt_sq hF₀.le]
  · set r := Real.sqrt (F₀ ^ 2 + y ^ 2); set g := F₀ + y ^ 2 / (2 * F₀)
    have hr_ge : |y| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg F₀])
    have hg_pos : 0 < g := by positivity
    have hsum_pos : 0 < r + g := lt_of_lt_of_le (abs_pos.mpr hy0) (by linarith)
    have hdiff_sq : r ^ 2 - g ^ 2 = -y ^ 4 / (4 * F₀ ^ 2) := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ F₀ ^ 2 + y ^ 2)]; dsimp only [g]; field_simp [hF₀.ne']
      ring
    rw [show Real.sqrt (F₀ ^ 2 + y ^ 2) - F₀ - y ^ 2 / (2 * F₀) = r - g by dsimp only [r, g]; ring,
      show |r - g| = |r ^ 2 - g ^ 2| / (r + g) by
        rw [← show (r - g) * (r + g) = r ^ 2 - g ^ 2 by ring, abs_mul, abs_of_pos hsum_pos,
          mul_div_cancel_right₀ _ hsum_pos.ne'],
      hdiff_sq, abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : 0 < 4 * F₀ ^ 2)]
    have hy_ne : |y| ≠ 0 := abs_ne_zero.mpr hy0
    refine (div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hy0) (by linarith)).trans ?_
    rw [show |y| ^ 4 / (4 * F₀ ^ 2) / |y| = (1 / 4) * |y| ^ 3 / F₀ ^ 2 by field_simp [hy_ne]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (abs_nonneg y) 3]) (sq_nonneg F₀)

private lemma sqrt_source_ge_half_and_abs_div_sub_one_le {d Dy y : ℝ} (hd : 0 < d)
    (hDyd : Dy ≤ d) (hy : |y| ≤ Dy / 2) (s : ℝ) (hs : |s| ≤ 1) :
    d / 2 ≤ Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * s) ∧
      |d / Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * s) - 1| ≤ Dy / d := by
  set r := Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * s)
  have hrad := abs_sub_sq_bounds_of_abs_le hd (hy.trans (by linarith)) s hs
  have hr_ge : d / 2 ≤ r := Real.le_sqrt_of_sq_le hrad.2.2
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
  have hr_ge_dm : d - |y| ≤ r := Real.le_sqrt_of_sq_le hrad.1
  have hr_le_dp : r ≤ d + |y| := Real.sqrt_le_iff.mpr ⟨by positivity, hrad.2.1⟩
  have hdiff_le : |d - r| ≤ Dy / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hr_ge, ?_⟩
  rw [show d / r - 1 = (d - r) / r by field_simp [hr_pos.ne'], abs_div, abs_of_pos hr_pos]
  exact (div_le_div_of_nonneg_right hdiff_le hr_pos.le).trans
    ((div_le_div_of_nonneg_left (by linarith [abs_nonneg y]) (by positivity) hr_ge).trans_eq
      (by field_simp [hd.ne']))

/-- Amplitude ratio error bound `|F d / (r_d r_f) - 1| ≤ 2 D_y / F + D_y / d` for
`y ∈ [-D_y / 2, D_y / 2]` when `0 < d`, `0 < F`, `D_y ≤ d`, and `D_y ≤ F`. -/
theorem abs_amplitude_ratio_sub_one_le {d F Dy y : ℝ} (hd : 0 < d) (hF : 0 < F)
    (hDyd : Dy ≤ d) (hDyF : Dy ≤ F) (hy : |y| ≤ Dy / 2) (θ φ : ℝ) :
    |F * d / (Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) *
        Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)) - 1| ≤ 2 * Dy / F + Dy / d := by
  set rd := Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ)
  set rf := Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)
  have hrd := sqrt_source_ge_half_and_abs_div_sub_one_le hd hDyd hy _ (Real.abs_sin_le_one φ)
  have hrf := sqrt_source_ge_half_and_abs_div_sub_one_le hF hDyF hy (-Real.sin θ)
    (by simpa [abs_neg] using Real.abs_sin_le_one θ)
  rw [show F ^ 2 + y ^ 2 - 2 * F * y * (-Real.sin θ) =
    F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ by ring] at hrf
  have hrd_pos : 0 < rd := lt_of_lt_of_le (by positivity) hrd.1
  have hrf_pos : 0 < rf := lt_of_lt_of_le (by positivity) hrf.1
  have hdr_le : |d / rd| ≤ 2 := (abs_of_pos (div_pos hd hrd_pos)).trans_le
    ((div_le_div_of_nonneg_left hd.le (by positivity) hrd.1).trans_eq (by field_simp [hd.ne']))
  rw [show F * d / (rd * rf) - 1 = (d / rd) * (F / rf - 1) + (d / rd - 1) by
    field_simp [hrd_pos.ne', hrf_pos.ne']; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, mul_div_assoc]
  exact add_le_add (mul_le_mul hdr_le hrf.2 (abs_nonneg _) (by norm_num)) hrd.2

/-- Explicit upper bound for the Fresnel approximation error between
`arrayResponseExactNormalized` and `arrayResponseClosed`. -/
def responseApproxErrorBound (design : LensDesign) (lam F Dy d : ℝ) : ℝ :=
  Dy * (2 * Dy / F + Dy / d + Real.pi * Dy ^ 3 / (lam * F ^ 2) +
    Real.pi * Dy ^ 3 / (2 * lam * d ^ 2) +
    Real.pi * Dy ^ 3 * (lensCurvatureParam design) ^ 2 / (2 * lam))

/-- Defining formula for `responseApproxErrorBound`. -/
theorem responseApproxErrorBound_def (design : LensDesign) (lam F Dy d : ℝ) :
    responseApproxErrorBound design lam F Dy d =
      Dy * (2 * Dy / F + Dy / d + Real.pi * Dy ^ 3 / (lam * F ^ 2) +
        Real.pi * Dy ^ 3 / (2 * lam * d ^ 2) +
        Real.pi * Dy ^ 3 * (lensCurvatureParam design) ^ 2 / (2 * lam)) := by rfl

/-- Specialization of `responseApproxErrorBound` to Design 1. -/
@[simp, grind =] theorem responseApproxErrorBound_design1 (lam F Dy d : ℝ) :
    responseApproxErrorBound .design1 lam F Dy d = Dy * (2 * Dy / F + Dy / d +
      Real.pi * Dy ^ 3 / (lam * F ^ 2) + Real.pi * Dy ^ 3 / (2 * lam * d ^ 2)) := by
  rw [responseApproxErrorBound_def, lensCurvatureParam_design1]; ring

/-- Specialization of `responseApproxErrorBound` to Design 2. -/
@[simp, grind =] theorem responseApproxErrorBound_design2 (F₀ lam F Dy d : ℝ) :
    responseApproxErrorBound (.design2 F₀) lam F Dy d =
      Dy * (2 * Dy / F + Dy / d + Real.pi * Dy ^ 3 / (lam * F ^ 2) +
        Real.pi * Dy ^ 3 / (2 * lam * d ^ 2) + Real.pi * Dy ^ 3 / (2 * lam * F₀ ^ 2)) := by
  rw [responseApproxErrorBound_def, lensCurvatureParam_design2]; ring

private lemma norm_exp_I_mul_ofReal_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hre : Complex.exp (Complex.I * (t : ℂ)) - 1 =
      ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    rw [hre, Complex.sq_norm, Complex.normSq_add_mul_I]
    have h2 := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h2
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    linear_combination -2 * hcos + Real.sin_sq_add_cos_sq t
  have hnorm := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hnorm
  rw [hnorm]; exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)).trans_eq
    (by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring)

private lemma norm_exp_I_ofReal_sub_exp_I_ofReal_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  rw [show Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul, show Complex.I * (b : ℂ) = (b : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_mul_ofReal_sub_one_le (a - b)

private lemma continuous_exactPhaseFn (design : LensDesign) (lam F θ d φ : ℝ) :
    Continuous (exactPhaseFn design lam F θ d φ) := by
  cases design with
  | design1 =>
    rw [show exactPhaseFn .design1 lam F θ d φ = fun y ↦ waveNumber lam *
      (d - Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
        (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2)))
      from funext (exactPhaseFn_design1 lam F θ d φ)]; fun_prop
  | design2 F₀ =>
    rw [show exactPhaseFn (.design2 F₀) lam F θ d φ = fun y ↦ waveNumber lam *
      (d - Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
        (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2)) +
        (Real.sqrt (F₀ ^ 2 + y ^ 2) - F₀))
      from funext (exactPhaseFn_design2 F₀ lam F θ d φ)]; fun_prop

private lemma abs_exactPhaseFn_sub_approx_design1_le {lam F Dy d : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hd : 0 < d) (hDyF : Dy ≤ F) (hDyd : Dy ≤ d)
    {y : ℝ} (hy : |y| ≤ Dy / 2) (θ φ : ℝ) :
    |exactPhaseFn .design1 lam F θ d φ y -
        (alphaParam .design1 lam F θ d φ * y ^ 2 - 2 * Real.pi * betaParam lam θ φ * y)| ≤
      Real.pi * Dy ^ 3 / (lam * F ^ 2) + Real.pi * Dy ^ 3 / (2 * lam * d ^ 2) := by
  have h1 := abs_sqrt_sub_quad_source_le hd (hy.trans (by linarith)) φ
  have h2 := abs_sqrt_arc_sub_quad_le hF (hy.trans (by linarith)) θ
  have hy3 : |y| ^ 3 ≤ (Dy / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy 3
  have hpi : 0 ≤ 2 * Real.pi / lam := by positivity
  set ed := Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
    (d - y * Real.sin φ + y ^ 2 * Real.cos φ ^ 2 / (2 * d))
  set ef := Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2) -
    (y * Real.sin θ - y ^ 2 * Real.sin θ ^ 2 / (2 * F))
  rw [exactPhaseFn_design1, alphaParam_design1, betaParam_def, waveNumber_def,
    show 2 * Real.pi / lam * (d - Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
          (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2))) -
        ((Real.pi * Real.sin θ ^ 2 / (lam * F) - Real.pi * Real.cos φ ^ 2 / (lam * d)) * y ^ 2 -
          2 * Real.pi * ((Real.sin θ - Real.sin φ) / lam) * y) =
      (2 * Real.pi / lam) * (-ed - ef) by
      dsimp only [ed, ef]; field_simp [hlam.ne', hF.ne', hd.ne']; ring, abs_mul, abs_of_nonneg hpi]
  have hsum : |-ed - ef| ≤ 2 * (Dy / 2) ^ 3 / d ^ 2 + 4 * (Dy / 2) ^ 3 / F ^ 2 :=
    (abs_sub _ _).trans ((by rw [abs_neg] : |-ed| + |ef| = |ed| + |ef|).trans_le
      ((add_le_add h1 h2).trans (by gcongr)))
  exact (mul_le_mul_of_nonneg_left hsum hpi).trans_eq
    (by field_simp [hlam.ne', hF.ne', hd.ne']; ring)

private lemma abs_exactPhaseFn_sub_approx_le (design : LensDesign) {lam F Dy d : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hd : 0 < d) (hDyF : Dy ≤ F) (hDyd : Dy ≤ d)
    (hdesign : ∀ F₀, design = .design2 F₀ → 0 < F₀) {y : ℝ} (hy : |y| ≤ Dy / 2) (θ φ : ℝ) :
    |exactPhaseFn design lam F θ d φ y -
        (alphaParam design lam F θ d φ * y ^ 2 - 2 * Real.pi * betaParam lam θ φ * y)| ≤
      Real.pi * Dy ^ 3 / (lam * F ^ 2) + Real.pi * Dy ^ 3 / (2 * lam * d ^ 2) +
        Real.pi * Dy ^ 3 * (lensCurvatureParam design) ^ 2 / (2 * lam) := by
  have hd1 := abs_exactPhaseFn_sub_approx_design1_le hlam hF hd hDyF hDyd hy θ φ
  cases design with
  | design1 =>
    rw [lensCurvatureParam_design1, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]; exact hd1
  | design2 F₀ =>
    have hF₀ : 0 < F₀ := hdesign F₀ rfl
    have hy3 : |y| ^ 3 ≤ (Dy / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy 3
    have hpi : 0 ≤ 2 * Real.pi / lam := by positivity
    rw [show exactPhaseFn (.design2 F₀) lam F θ d φ y -
          (alphaParam (.design2 F₀) lam F θ d φ * y ^ 2 - 2 * Real.pi * betaParam lam θ φ * y) =
        (exactPhaseFn .design1 lam F θ d φ y -
            (alphaParam .design1 lam F θ d φ * y ^ 2 - 2 * Real.pi * betaParam lam θ φ * y)) +
          (2 * Real.pi / lam) * (Real.sqrt (F₀ ^ 2 + y ^ 2) - F₀ - y ^ 2 / (2 * F₀)) by
      rw [exactPhaseFn_design2, exactPhaseFn_design1, alphaParam_design2, alphaParam_design1,
        waveNumber_def]; field_simp [hlam.ne', hF₀.ne']; ring, lensCurvatureParam_design2]
    have hrem : |(2 * Real.pi / lam) * (Real.sqrt (F₀ ^ 2 + y ^ 2) - F₀ - y ^ 2 / (2 * F₀))| ≤
        Real.pi * Dy ^ 3 * (1 / F₀) ^ 2 / (2 * lam) := by
      rw [abs_mul, abs_of_nonneg hpi]
      exact (mul_le_mul_of_nonneg_left (abs_sqrt_leftFocal_sub_quad_le hF₀) hpi).trans
        ((by gcongr : 2 * Real.pi / lam * (2 * |y| ^ 3 / F₀ ^ 2) ≤
          2 * Real.pi / lam * (2 * (Dy / 2) ^ 3 / F₀ ^ 2)).trans_eq
          (by field_simp [hlam.ne', hF₀.ne']))
    exact (abs_add_le _ _).trans (add_le_add hd1 hrem)

/-- Quantitative Fresnel approximation error bound between `arrayResponseExactNormalized` and
`arrayResponseClosed`, requiring positivity of `F₀` whenever `design = .design2 F₀`. -/
theorem norm_arrayResponseExactNormalized_sub_closed_le (design : LensDesign) {lam F Dy d : ℝ}
    (hlam : 0 < lam) (hDy : 0 ≤ Dy) (hd : 0 < d) (hF : 0 < F) (hDyd : Dy ≤ d) (hDyF : Dy ≤ F)
    (hdesign : ∀ F₀, design = .design2 F₀ → 0 < F₀) (θ φ : ℝ) :
    ‖arrayResponseExactNormalized design lam F Dy θ d φ -
        arrayResponseClosed design lam F Dy θ d φ‖ ≤
      responseApproxErrorBound design lam F Dy d := by
  rw [arrayResponseExactNormalized_eq_integral design hlam.ne', arrayResponseClosed_def,
    ← jaIntegral_eq_jaClosed_all, jaIntegral_def]
  set α := alphaParam design lam F θ d φ; set β := betaParam lam θ φ
  set f : ℝ → ℂ := fun y ↦ ((F * d / (Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) *
    Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((exactPhaseFn design lam F θ d φ y : ℝ) : ℂ))
  set g : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((α * y ^ 2 - 2 * Real.pi * β * y : ℝ) : ℂ))
  have hc_ph : Continuous (fun y : ℝ ↦
      Complex.exp (Complex.I * ((exactPhaseFn design lam F θ d φ y : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_exactPhaseFn design lam F θ d φ)))
  have hf_cont : ContinuousOn f (uIcc (-Dy / 2) (Dy / 2)) := by
    rw [uIcc_of_le (by linarith)]
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) hc_ph.continuousOn
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun y hy ↦ ?_
    have hy_abs : |y| ≤ Dy / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hrd := sqrt_source_ge_half_and_abs_div_sub_one_le hd hDyd hy_abs _ (Real.abs_sin_le_one φ)
    have hrf := sqrt_source_ge_half_and_abs_div_sub_one_le hF hDyF hy_abs (-Real.sin θ)
      (by simpa [abs_neg] using Real.abs_sin_le_one θ)
    rw [show F ^ 2 + y ^ 2 - 2 * F * y * (-Real.sin θ) =
      F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ by ring] at hrf
    exact (mul_pos (lt_of_lt_of_le (by positivity) hrd.1)
      (lt_of_lt_of_le (by positivity) hrf.1)).ne'
  rw [← intervalIntegral.integral_sub hf_cont.intervalIntegrable
    ((by dsimp only [g]; fun_prop : Continuous g).intervalIntegrable _ _)]
  set C := 2 * Dy / F + Dy / d + Real.pi * Dy ^ 3 / (lam * F ^ 2) +
    Real.pi * Dy ^ 3 / (2 * lam * d ^ 2) +
    Real.pi * Dy ^ 3 * (lensCurvatureParam design) ^ 2 / (2 * lam)
  have hpt : ∀ y ∈ uIoc (-Dy / 2) (Dy / 2), ‖f y - g y‖ ≤ C := fun y hy ↦ by
    rw [uIoc_of_le (by linarith)] at hy
    have hy_abs : |y| ≤ Dy / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    set amp : ℝ := F * d / (Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) *
      Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ))
    have h1 : ‖((amp - 1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((exactPhaseFn design lam F θ d φ y : ℝ) : ℂ))‖ ≤
        2 * Dy / F + Dy / d := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * ((exactPhaseFn design lam F θ d φ y : ℝ) : ℂ) =
          ((exactPhaseFn design lam F θ d φ y : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact abs_amplitude_ratio_sub_one_le hd hF hDyd hDyF hy_abs θ φ
    have h2 := (norm_exp_I_ofReal_sub_exp_I_ofReal_le _ _).trans
      (abs_exactPhaseFn_sub_approx_le design hlam hF hd hDyF hDyd hdesign hy_abs θ φ)
    rw [show f y - g y = ((amp - 1 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((exactPhaseFn design lam F θ d φ y : ℝ) : ℂ)) +
        (Complex.exp (Complex.I * ((exactPhaseFn design lam F θ d φ y : ℝ) : ℂ)) - g y) by
      dsimp only [f, amp]; push_cast; ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show |Dy / 2 - (-Dy / 2)| = Dy by
    rw [show Dy / 2 - -Dy / 2 = Dy by ring, abs_of_nonneg hDy]] at hint_le
  exact hint_le.trans_eq (by rw [responseApproxErrorBound_def]; ring)

/-- Quantitative Fresnel approximation error bound for Design 1 when `0 < λ`, `0 ≤ D_y`,
`0 < d`, `0 < F`, `D_y ≤ d`, and `D_y ≤ F`. -/
theorem norm_arrayResponseExactNormalized_sub_closed_design1_le {lam F Dy d : ℝ}
    (hlam : 0 < lam) (hDy : 0 ≤ Dy) (hd : 0 < d) (hF : 0 < F) (hDyd : Dy ≤ d) (hDyF : Dy ≤ F)
    (θ φ : ℝ) : ‖arrayResponseExactNormalized .design1 lam F Dy θ d φ -
      arrayResponseClosed .design1 lam F Dy θ d φ‖ ≤
      responseApproxErrorBound .design1 lam F Dy d :=
  norm_arrayResponseExactNormalized_sub_closed_le .design1 hlam hDy hd hF hDyd hDyF
    (fun _ h ↦ by cases h) θ φ

/-- Quantitative Fresnel approximation error bound for Design 2 when `0 < λ`, `0 ≤ D_y`,
`0 < d`, `0 < F`, `0 < F₀`, `D_y ≤ d`, and `D_y ≤ F`. -/
theorem norm_arrayResponseExactNormalized_sub_closed_design2_le {F₀ lam F Dy d : ℝ}
    (hlam : 0 < lam) (hDy : 0 ≤ Dy) (hd : 0 < d) (hF : 0 < F) (hF₀ : 0 < F₀)
    (hDyd : Dy ≤ d) (hDyF : Dy ≤ F) (θ φ : ℝ) :
    ‖arrayResponseExactNormalized (.design2 F₀) lam F Dy θ d φ -
      arrayResponseClosed (.design2 F₀) lam F Dy θ d φ‖ ≤
      responseApproxErrorBound (.design2 F₀) lam F Dy d :=
  norm_arrayResponseExactNormalized_sub_closed_le (.design2 F₀) hlam hDy hd hF hDyd hDyF
    (fun _ h ↦ by cases h; exact hF₀) θ φ

private lemma tendsto_const_div_mul_sq_atTop {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i ↦ c / (a * f i ^ 2)) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hf).const_mul_atTop ha)

/-- Asymptotic validity of the Fresnel approximation in Design 1 as `d → ∞` and `F → ∞`. -/
theorem tendsto_arrayResponseExactNormalized_sub_closed_design1 {lam Dy : ℝ}
    (hlam : 0 < lam) (hDy : 0 ≤ Dy) (θ φ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ ‖arrayResponseExactNormalized .design1 lam p.2 Dy θ p.1 φ -
        arrayResponseClosed .design1 lam p.2 Dy θ p.1 φ‖) (atTop ×ˢ atTop) (𝓝 0) := by
  have ht1 : Tendsto (fun p : ℝ × ℝ ↦ p.1) (atTop ×ˢ atTop) atTop := tendsto_fst
  have ht2 : Tendsto (fun p : ℝ × ℝ ↦ p.2) (atTop ×ˢ atTop) atTop := tendsto_snd
  have hbd : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop,
      ‖arrayResponseExactNormalized .design1 lam p.2 Dy θ p.1 φ -
          arrayResponseClosed .design1 lam p.2 Dy θ p.1 φ‖ ≤
        responseApproxErrorBound .design1 lam p.2 Dy p.1 := by
    filter_upwards [ht1.eventually (eventually_ge_atTop (max 1 Dy)),
      ht2.eventually (eventually_ge_atTop (max 1 Dy))] with p hp1 hp2
    exact norm_arrayResponseExactNormalized_sub_closed_design1_le hlam hDy
      (by linarith [le_max_left 1 Dy]) (by linarith [le_max_left 1 Dy])
      ((le_max_right 1 Dy).trans hp1) ((le_max_right 1 Dy).trans hp2) θ φ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd ?_
  simp_rw [responseApproxErrorBound_design1]
  have hsum := ((((tendsto_const_nhds (x := 2 * Dy)).div_atTop ht2).add
    ((tendsto_const_nhds (x := Dy)).div_atTop ht1)).add
    (tendsto_const_div_mul_sq_atTop ht2 (Real.pi * Dy ^ 3) hlam)).add
    (tendsto_const_div_mul_sq_atTop ht1 (Real.pi * Dy ^ 3) (a := 2 * lam) (by positivity))
  simpa only [add_zero, mul_zero] using hsum.const_mul Dy

/-- Asymptotic validity of the Fresnel approximation in Design 2 as `d, F, F₀ → ∞`. -/
theorem tendsto_arrayResponseExactNormalized_sub_closed_design2 {lam Dy : ℝ}
    (hlam : 0 < lam) (hDy : 0 ≤ Dy) (θ φ : ℝ) :
    Tendsto (fun p : ℝ × ℝ × ℝ ↦
        ‖arrayResponseExactNormalized (.design2 p.2.2) lam p.2.1 Dy θ p.1 φ -
          arrayResponseClosed (.design2 p.2.2) lam p.2.1 Dy θ p.1 φ‖)
      (atTop ×ˢ (atTop ×ˢ atTop)) (𝓝 0) := by
  have ht1 : Tendsto (fun p : ℝ × ℝ × ℝ ↦ p.1) (atTop ×ˢ (atTop ×ˢ atTop)) atTop := tendsto_fst
  have ht2 : Tendsto (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (atTop ×ˢ (atTop ×ˢ atTop)) atTop :=
    tendsto_fst.comp tendsto_snd
  have ht3 : Tendsto (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (atTop ×ˢ (atTop ×ˢ atTop)) atTop :=
    tendsto_snd.comp tendsto_snd
  have hbd : ∀ᶠ p : ℝ × ℝ × ℝ in atTop ×ˢ (atTop ×ˢ atTop),
      ‖arrayResponseExactNormalized (.design2 p.2.2) lam p.2.1 Dy θ p.1 φ -
          arrayResponseClosed (.design2 p.2.2) lam p.2.1 Dy θ p.1 φ‖ ≤
        responseApproxErrorBound (.design2 p.2.2) lam p.2.1 Dy p.1 := by
    filter_upwards [ht1.eventually (eventually_ge_atTop (max 1 Dy)),
      ht2.eventually (eventually_ge_atTop (max 1 Dy)),
      ht3.eventually (eventually_ge_atTop 1)] with p hp1 hp2 hp3
    exact norm_arrayResponseExactNormalized_sub_closed_design2_le hlam hDy
      (by linarith [le_max_left 1 Dy]) (by linarith [le_max_left 1 Dy]) (by linarith)
      ((le_max_right 1 Dy).trans hp1) ((le_max_right 1 Dy).trans hp2) θ φ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd ?_
  simp_rw [responseApproxErrorBound_design2]
  have hsum := (((((tendsto_const_nhds (x := 2 * Dy)).div_atTop ht2).add
    ((tendsto_const_nhds (x := Dy)).div_atTop ht1)).add
    (tendsto_const_div_mul_sq_atTop ht2 (Real.pi * Dy ^ 3) hlam)).add
    (tendsto_const_div_mul_sq_atTop ht1 (Real.pi * Dy ^ 3) (a := 2 * lam) (by positivity))).add
    (tendsto_const_div_mul_sq_atTop ht3 (Real.pi * Dy ^ 3) (a := 2 * lam) (by positivity))
  simpa only [add_zero, mul_zero] using hsum.const_mul Dy

/-! ### 2. Continuity of `jaClosed`, Far-Field Limit, and Fixed-`F` Counterexamples -/

/-- Global Lipschitz bound for `jaClosed` in `α`:
`‖jaClosed α₁ β Dy - jaClosed α₂ β Dy‖ ≤ |α₁ - α₂| * |D_y|³ / 4`. -/
theorem norm_jaClosed_sub_le (α₁ α₂ β Dy : ℝ) :
    ‖jaClosed α₁ β Dy - jaClosed α₂ β Dy‖ ≤ |α₁ - α₂| * |Dy| ^ 3 / 4 := by
  have hnonneg : ∀ D : ℝ, 0 ≤ D →
      ‖jaClosed α₁ β D - jaClosed α₂ β D‖ ≤ |α₁ - α₂| * D ^ 3 / 4 := fun D hD ↦ by
    rw [← jaIntegral_eq_jaClosed_all, ← jaIntegral_eq_jaClosed_all, jaIntegral_def, jaIntegral_def,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hpt : ∀ y ∈ uIoc (-D / 2) (D / 2),
        ‖Complex.exp (Complex.I * ((α₁ * y ^ 2 - 2 * Real.pi * β * y : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((α₂ * y ^ 2 - 2 * Real.pi * β * y : ℝ) : ℂ))‖ ≤
          |α₁ - α₂| * D ^ 2 / 4 := fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      have hy2 : y ^ 2 ≤ (D / 2) ^ 2 := (sq_abs y).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) 2)
      have hexp := norm_exp_I_ofReal_sub_exp_I_ofReal_le
        (α₁ * y ^ 2 - 2 * Real.pi * β * y) (α₂ * y ^ 2 - 2 * Real.pi * β * y)
      rw [show (α₁ * y ^ 2 - 2 * Real.pi * β * y) - (α₂ * y ^ 2 - 2 * Real.pi * β * y) =
          (α₁ - α₂) * y ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg y)] at hexp
      exact hexp.trans ((mul_le_mul_of_nonneg_left hy2 (abs_nonneg _)).trans_eq (by ring))
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show D / 2 - -D / 2 = D by ring, abs_of_nonneg hD] at hbd; exact hbd.trans_eq (by ring)
  rcases le_total 0 Dy with hDy | hDy
  · simpa [abs_of_nonneg hDy] using hnonneg Dy hDy
  · have hneg := hnonneg (-Dy) (neg_nonneg.mpr hDy)
    have hsym : ∀ α : ℝ, jaClosed α β (-Dy) = -jaClosed α β Dy := fun α ↦ by
      rw [← jaIntegral_eq_jaClosed_all, ← jaIntegral_eq_jaClosed_all, jaIntegral_def,
        jaIntegral_def, show -(-Dy) / 2 = Dy / 2 by ring,
        show (-Dy) / 2 = -Dy / 2 by ring, intervalIntegral.integral_symm]
    rw [hsym α₁, hsym α₂, show -jaClosed α₁ β Dy - -jaClosed α₂ β Dy =
      -(jaClosed α₁ β Dy - jaClosed α₂ β Dy) by ring, norm_neg, ← abs_of_nonpos hDy] at hneg
    exact hneg

/-- Error bound `‖jaClosed α β Dy - jaClosed 0 β Dy‖ ≤ |α| * |D_y|³ / 4` relative to `α = 0`. -/
theorem norm_jaClosed_sub_zero_le (α β Dy : ℝ) :
    ‖jaClosed α β Dy - jaClosed 0 β Dy‖ ≤ |α| * |Dy| ^ 3 / 4 := by
  simpa using norm_jaClosed_sub_le α 0 β Dy

/-- `jaClosed α β Dy` is continuous as a function of `α : ℝ` on all of `ℝ` (including `0`). -/
theorem continuous_jaClosed (β Dy : ℝ) : Continuous (fun α ↦ jaClosed α β Dy) := by
  refine continuous_iff_continuousAt.mpr fun α₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero_norm' (a := fun α : ℝ ↦ |α - α₀| * |Dy| ^ 3 / 4)
    (Eventually.of_forall fun α ↦ (norm_norm _).trans_le (norm_jaClosed_sub_le α α₀ β Dy)) ?_
  have hc : Continuous (fun α : ℝ ↦ |α - α₀| * |Dy| ^ 3 / 4) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).mul continuous_const).div_const 4
  simpa using hc.tendsto α₀

/-- Continuity limit of `jaClosed` as `α → 0`, recovering `D_y \mathrm{sinc}(\pi D_y \beta)`. -/
theorem tendsto_jaClosed_zero (β Dy : ℝ) : Tendsto (fun α ↦ jaClosed α β Dy) (𝓝 0)
    (𝓝 ((Dy * Real.sinc (Real.pi * Dy * β) : ℝ) : ℂ)) := by
  rw [← jaClosed_zero]; exact (continuous_jaClosed β Dy).tendsto 0

/-- At the first main-lobe nulls `sin θ - sin φ = ± 1 / D̃_y` (`λ, D_y ≠ 0`),
`farFieldArrayResponse` vanishes. -/
theorem farFieldArrayResponse_eq_zero_of_sin_sub_eq {lam Dy θ φ : ℝ} (hlam : lam ≠ 0)
    (hDy : Dy ≠ 0) (h : Real.sin θ - Real.sin φ = 1 / electricalLength Dy lam ∨
      Real.sin θ - Real.sin φ = -(1 / electricalLength Dy lam)) :
    farFieldArrayResponse lam Dy θ φ = 0 := by
  have hD : Dy / lam ≠ 0 := div_ne_zero hDy hlam
  rw [farFieldArrayResponse_def]; rw [electricalLength_def] at h
  rcases h with h | h
  · rw [h, show Real.pi * (Dy / lam) * (1 / (Dy / lam)) = Real.pi by field_simp [hD],
      Real.sinc_pi, mul_zero, Complex.ofReal_zero]
  · rw [h, show Real.pi * (Dy / lam) * -(1 / (Dy / lam)) = -Real.pi by field_simp [hD],
      Real.sinc_neg_pi, mul_zero, Complex.ofReal_zero]

/-- Main-lobe null pair, strict interior positivity, and `2 / D̃_y` directional-sine width of
`farFieldArrayResponse` when `0 < λ`, `0 < D_y`, and `|sin φ| + 1 / D̃_y ≤ 1`. -/
theorem farFieldMainLobe_nulls_and_width {lam Dy φ : ℝ} (hlam : 0 < lam) (hDy : 0 < Dy)
    (hφ : |Real.sin φ| + 1 / electricalLength Dy lam ≤ 1) :
    let θ₁ := Real.arcsin (Real.sin φ - 1 / electricalLength Dy lam)
    let θ₂ := Real.arcsin (Real.sin φ + 1 / electricalLength Dy lam)
    farFieldArrayResponse lam Dy θ₁ φ = 0 ∧ farFieldArrayResponse lam Dy θ₂ φ = 0 ∧
      Real.sin θ₂ - Real.sin θ₁ = 2 / electricalLength Dy lam ∧
      ∀ θ : ℝ, Real.sin θ ∈ Set.Ioo (Real.sin θ₁) (Real.sin θ₂) →
        0 < (farFieldArrayResponse lam Dy θ φ).re := by
  set w := 1 / electricalLength Dy lam
  have hw : 0 < w := div_pos one_pos (by rw [electricalLength_def]; positivity)
  have habs := abs_le.mp (by linarith : |Real.sin φ| ≤ 1 - w)
  have hs1 := Real.sin_arcsin (x := Real.sin φ - w) (by linarith) (by linarith)
  have hs2 := Real.sin_arcsin (x := Real.sin φ + w) (by linarith) (by linarith)
  refine ⟨farFieldArrayResponse_eq_zero_of_sin_sub_eq hlam.ne' hDy.ne' (Or.inr (by linarith)),
    farFieldArrayResponse_eq_zero_of_sin_sub_eq hlam.ne' hDy.ne' (Or.inl (by linarith)),
    by rw [hs1, hs2]; dsimp only [w]; ring, fun θ hθ ↦ ?_⟩
  rw [hs1, hs2] at hθ
  have harg : |Real.pi * (Dy / lam) * (Real.sin θ - Real.sin φ)| < |Real.pi| := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (div_pos hDy hlam)]
    have hlt : |Real.sin θ - Real.sin φ| < w := abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    dsimp only [w] at hlt; rw [electricalLength_def] at hlt
    nlinarith [(lt_div_iff₀' (div_pos hDy hlam)).mp hlt, Real.pi_pos]
  have hsinc := Real.sinc_lt_sinc_of_abs_lt harg (by rw [abs_of_pos Real.pi_pos])
  rw [Real.sinc_pi] at hsinc; rw [farFieldArrayResponse_def, Complex.ofReal_re]
  exact mul_pos hDy hsinc

private lemma tendsto_const_div_mul_atTop {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) (c lam : ℝ) : Tendsto (fun i ↦ c / (lam * f i)) l (𝓝 0) := by
  simp_rw [show ∀ i, c / (lam * f i) = (c / lam) / f i from fun _ ↦ by ring]
  exact (tendsto_const_nhds (x := c / lam)).div_atTop hf

/-- Reduction of Design 2 to Design 1 in the closed-form array response as `F₀ → ∞`. -/
theorem tendsto_arrayResponseClosed_design2_to_design1 (lam F Dy θ d φ : ℝ) :
    Tendsto (fun F₀ ↦ arrayResponseClosed (.design2 F₀) lam F Dy θ d φ) atTop
      (𝓝 (arrayResponseClosed .design1 lam F Dy θ d φ)) := by
  simp_rw [arrayResponseClosed_def]
  refine ((continuous_jaClosed (betaParam lam θ φ) Dy).tendsto _).comp ?_
  simp_rw [alphaParam_design2, alphaParam_design1]
  simpa using tendsto_const_nhds.add (tendsto_const_div_mul_atTop tendsto_id Real.pi lam)

/-- General far-field limit: whenever `α → 0` along `l`, `arrayResponseClosed` converges to
`farFieldArrayResponse`. -/
theorem tendsto_arrayResponseClosed_of_tendsto_alpha_zero {ι : Type*} {l : Filter ι}
    {design : ι → LensDesign} {F d : ι → ℝ} {lam Dy θ φ : ℝ}
    (hα : Tendsto (fun i ↦ alphaParam (design i) lam (F i) θ (d i) φ) l (𝓝 0)) :
    Tendsto (fun i ↦ arrayResponseClosed (design i) lam (F i) Dy θ (d i) φ) l
      (𝓝 (farFieldArrayResponse lam Dy θ φ)) := by
  simp_rw [arrayResponseClosed_def]; rw [← jaClosed_zero_beta_eq_farField]
  exact ((continuous_jaClosed (betaParam lam θ φ) Dy).tendsto 0).comp hα

/-- Repaired far-field limit for Design 1 when both `d → ∞` and `F → ∞`. -/
theorem tendsto_arrayResponseClosed_design1_atTop (lam Dy θ φ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ arrayResponseClosed .design1 lam p.2 Dy θ p.1 φ)
      (atTop ×ˢ atTop) (𝓝 (farFieldArrayResponse lam Dy θ φ)) := by
  refine tendsto_arrayResponseClosed_of_tendsto_alpha_zero ?_; simp_rw [alphaParam_design1]
  simpa using (tendsto_const_div_mul_atTop tendsto_snd (Real.pi * Real.sin θ ^ 2) lam).sub
    (tendsto_const_div_mul_atTop tendsto_fst (Real.pi * Real.cos φ ^ 2) lam)

/-- Repaired far-field limit for Design 2 when `d → ∞`, `F → ∞`, and `F₀ → ∞`. -/
theorem tendsto_arrayResponseClosed_design2_atTop (lam Dy θ φ : ℝ) :
    Tendsto (fun p : ℝ × ℝ × ℝ ↦ arrayResponseClosed (.design2 p.2.2) lam p.2.1 Dy θ p.1 φ)
      (atTop ×ˢ (atTop ×ˢ atTop)) (𝓝 (farFieldArrayResponse lam Dy θ φ)) := by
  refine tendsto_arrayResponseClosed_of_tendsto_alpha_zero ?_; simp_rw [alphaParam_design2]
  simpa using ((tendsto_const_div_mul_atTop (tendsto_fst.comp tendsto_snd)
    (Real.pi * Real.sin θ ^ 2) lam).sub
    (tendsto_const_div_mul_atTop tendsto_fst (Real.pi * Real.cos φ ^ 2) lam)).add
    (tendsto_const_div_mul_atTop (tendsto_snd.comp tendsto_snd) Real.pi lam)

/-- Repaired far-field limit for Design 1 at fixed `F` when `θ = 0` as `d → ∞`. -/
theorem tendsto_arrayResponseClosed_design1_theta_zero (lam F Dy φ : ℝ) :
    Tendsto (fun d : ℝ ↦ arrayResponseClosed .design1 lam F Dy 0 d φ) atTop
      (𝓝 (farFieldArrayResponse lam Dy 0 φ)) := by
  refine tendsto_arrayResponseClosed_of_tendsto_alpha_zero ?_
  simp_rw [alphaParam_design1, Real.sin_zero, zero_pow two_ne_zero, mul_zero, zero_div, zero_sub]
  simpa using (tendsto_const_div_mul_atTop tendsto_id (Real.pi * Real.cos φ ^ 2) lam).neg

/-- Repaired far-field limit for Design 2 at fixed `F` when `θ = 0` as `d → ∞` and `F₀ → ∞`. -/
theorem tendsto_arrayResponseClosed_design2_theta_zero (lam F Dy φ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ arrayResponseClosed (.design2 p.2) lam F Dy 0 p.1 φ)
      (atTop ×ˢ atTop) (𝓝 (farFieldArrayResponse lam Dy 0 φ)) := by
  refine tendsto_arrayResponseClosed_of_tendsto_alpha_zero ?_
  simp_rw [alphaParam_design2, Real.sin_zero, zero_pow two_ne_zero, mul_zero, zero_div, zero_sub]
  simpa using (tendsto_const_div_mul_atTop tendsto_fst (Real.pi * Real.cos φ ^ 2) lam).neg.add
    (tendsto_const_div_mul_atTop tendsto_snd Real.pi lam)

/-- Exact limit of Design 1 for fixed `λ` and `F` as `d → ∞`. -/
theorem tendsto_arrayResponseClosed_fixed_F_design1 (lam F Dy θ φ : ℝ) :
    Tendsto (fun d : ℝ ↦ arrayResponseClosed .design1 lam F Dy θ d φ) atTop
      (𝓝 (jaClosed (Real.pi * Real.sin θ ^ 2 / (lam * F)) (betaParam lam θ φ) Dy)) := by
  simp_rw [arrayResponseClosed_def, alphaParam_design1]
  refine ((continuous_jaClosed (betaParam lam θ φ) Dy).tendsto _).comp ?_
  simpa using tendsto_const_nhds.sub
    (tendsto_const_div_mul_atTop tendsto_id (Real.pi * Real.cos φ ^ 2) lam)

/-- Exact limit of Design 2 for fixed `λ` and `F` as `d → ∞` and `F₀ → ∞`. -/
theorem tendsto_arrayResponseClosed_fixed_F_design2 (lam F Dy θ φ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ arrayResponseClosed (.design2 p.2) lam F Dy θ p.1 φ) (atTop ×ˢ atTop)
      (𝓝 (jaClosed (Real.pi * Real.sin θ ^ 2 / (lam * F)) (betaParam lam θ φ) Dy)) := by
  simp_rw [arrayResponseClosed_def, alphaParam_design2]
  refine ((continuous_jaClosed (betaParam lam θ φ) Dy).tendsto _).comp ?_
  simpa using (tendsto_const_nhds.sub
    (tendsto_const_div_mul_atTop tendsto_fst (Real.pi * Real.cos φ ^ 2) lam)).add
    (tendsto_const_div_mul_atTop tendsto_snd Real.pi lam)

/-- Real-part strict upper bound `Re (jaClosed (5π) 0 1) < 1`, established by splitting
`∫_{-1/2}^{1/2} cos (5π y²) dy` at `1 / 3` where `cos (5π y²) ≤ 0` on `[1/3, 1/2]`. -/
theorem re_jaClosed_five_pi_zero_one_lt_one : (jaClosed (5 * Real.pi) 0 1).re < 1 := by
  rw [← jaIntegral_eq_jaClosed_all, jaIntegral_def]
  have hi : IntervalIntegrable (fun y : ℝ ↦
      Complex.exp (Complex.I * ((5 * Real.pi * y ^ 2 - 2 * Real.pi * 0 * y : ℝ) : ℂ)))
      volume (-1 / 2) (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi,
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [Complex.reCLM_apply,
        show 5 * Real.pi * y ^ 2 - 2 * Real.pi * 0 * y = 5 * Real.pi * y ^ 2 by ring,
        show Complex.I * ((5 * Real.pi * y ^ 2 : ℝ) : ℂ) =
          ((5 * Real.pi * y ^ 2 : ℝ) : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I_re]]
  have hc : Continuous (fun y : ℝ ↦ Real.cos (5 * Real.pi * y ^ 2)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1 / 2) (1 / 3))
    (hc.intervalIntegrable (1 / 3) (1 / 2))]
  have hpart1 : ∫ y in (-1 / 2 : ℝ)..(1 / 3), Real.cos (5 * Real.pi * y ^ 2) ≤ 5 / 6 := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 3)
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume))
      fun y _ ↦ Real.cos_le_one (5 * Real.pi * y ^ 2)
    exact (by simpa using hmono :
      ∫ y in (-1 / 2 : ℝ)..(1 / 3), Real.cos (5 * Real.pi * y ^ 2) ≤ 1 / 3 - (-1 / 2)).trans_eq
      (by norm_num)
  have hpart2 : ∫ y in (1 / 3 : ℝ)..(1 / 2), Real.cos (5 * Real.pi * y ^ 2) ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      fun y hy ↦ by
        have hy2 : (1 / 9 : ℝ) ≤ y ^ 2 ∧ y ^ 2 ≤ 1 / 4 :=
          ⟨by nlinarith [hy.1], by nlinarith [hy.1, hy.2]⟩
        have hnn := Real.cos_nonneg_of_mem_Icc (x := 5 * Real.pi * y ^ 2 - Real.pi)
          ⟨by nlinarith [hy2.1, Real.pi_pos], by nlinarith [hy2.2, Real.pi_pos]⟩
        rw [show 5 * Real.pi * y ^ 2 = (5 * Real.pi * y ^ 2 - Real.pi) + Real.pi by ring,
          Real.cos_add_pi]; linarith
  linarith

/-- Non-equality between the fixed-`F` asymptotic value and `farFieldArrayResponse` at concrete
physical parameters `λ = 0.01`, `F = 5`, `D_y = 1`, `θ = π/6`, `φ = π/6`. -/
theorem jaClosed_fixed_F_ne_farField_witness :
    jaClosed (Real.pi * Real.sin (Real.pi / 6) ^ 2 / ((1 / 100 : ℝ) * 5))
        (betaParam (1 / 100 : ℝ) (Real.pi / 6) (Real.pi / 6)) 1 ≠
      farFieldArrayResponse (1 / 100 : ℝ) 1 (Real.pi / 6) (Real.pi / 6) := by
  rw [show Real.pi * Real.sin (Real.pi / 6) ^ 2 / ((1 / 100 : ℝ) * 5) = 5 * Real.pi by
      rw [Real.sin_pi_div_six]; ring,
    show betaParam (1 / 100 : ℝ) (Real.pi / 6) (Real.pi / 6) = 0 by
      rw [betaParam_def, sub_self, zero_div],
    show farFieldArrayResponse (1 / 100 : ℝ) 1 (Real.pi / 6) (Real.pi / 6) = 1 by
      rw [farFieldArrayResponse_def, sub_self, mul_zero, Real.sinc_zero, mul_one]; norm_num]
  intro heq; have hre := congrArg Complex.re heq
  rw [Complex.one_re] at hre; exact re_jaClosed_five_pi_zero_one_lt_one.ne hre

/-- Fixed-focal-radius non-convergence in Design 1: for fixed `F = 5` at `θ = φ = π/6`, `D_y = 1`,
`λ = 0.01`, `arrayResponseClosed` does not converge to `farFieldArrayResponse` as `d → ∞`. -/
theorem not_tendsto_arrayResponseClosed_eq_farField_design1 :
    ¬ Tendsto (fun d ↦ arrayResponseClosed .design1 (1 / 100 : ℝ) 5 1 (Real.pi / 6) d (Real.pi / 6))
        atTop (𝓝 (farFieldArrayResponse (1 / 100 : ℝ) 1 (Real.pi / 6) (Real.pi / 6))) :=
  fun hlim ↦ jaClosed_fixed_F_ne_farField_witness (tendsto_nhds_unique
    (tendsto_arrayResponseClosed_fixed_F_design1 (1 / 100) 5 1 (Real.pi / 6) (Real.pi / 6)) hlim)

/-- Fixed-focal-radius non-convergence in Design 2: for fixed `F = 5` at `θ = φ = π/6`, `D_y = 1`,
`λ = 0.01`, `arrayResponseClosed` does not converge to `farFieldArrayResponse` as `d, F₀ → ∞`. -/
theorem not_tendsto_arrayResponseClosed_eq_farField_design2 :
    ¬ Tendsto (fun p : ℝ × ℝ ↦
        arrayResponseClosed (.design2 p.2) (1 / 100 : ℝ) 5 1 (Real.pi / 6) p.1 (Real.pi / 6))
      (atTop ×ˢ atTop) (𝓝 (farFieldArrayResponse (1 / 100 : ℝ) 1 (Real.pi / 6) (Real.pi / 6))) :=
  fun hlim ↦ jaClosed_fixed_F_ne_farField_witness (tendsto_nhds_unique
    (tendsto_arrayResponseClosed_fixed_F_design2 (1 / 100) 5 1 (Real.pi / 6) (Real.pi / 6)) hlim)

/-! ### 3. Energy-Focusing Window Effect, Asymptotics, and Counterexamples -/

/-- First quadratic polynomial in `v = sin θ` governing the zero `ξ₁ = 0`. -/
def windowQuad1 (design : LensDesign) (F Dy d φ v : ℝ) : ℝ :=
  v ^ 2 + 2 * F / Dy * v +
    (F * lensCurvatureParam design - 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d)

/-- Defining formula for `windowQuad1`. -/
theorem windowQuad1_def (design : LensDesign) (F Dy d φ v : ℝ) :
    windowQuad1 design F Dy d φ v = v ^ 2 + 2 * F / Dy * v +
      (F * lensCurvatureParam design - 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d) := by rfl

/-- Second quadratic polynomial in `v = sin θ` governing the zero `ξ₂ = 0`. -/
def windowQuad2 (design : LensDesign) (F Dy d φ v : ℝ) : ℝ :=
  v ^ 2 - 2 * F / Dy * v +
    (F * lensCurvatureParam design + 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d)

/-- Defining formula for `windowQuad2`. -/
theorem windowQuad2_def (design : LensDesign) (F Dy d φ v : ℝ) :
    windowQuad2 design F Dy d φ v = v ^ 2 - 2 * F / Dy * v +
      (F * lensCurvatureParam design + 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d) := by rfl

/-- Discriminant of `windowQuad1` after completing the square around `-F / D_y`. -/
def windowDisc1 (design : LensDesign) (F Dy d φ : ℝ) : ℝ :=
  (F / Dy) ^ 2 - (F * lensCurvatureParam design - 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d)

/-- Defining formula for `windowDisc1`. -/
theorem windowDisc1_def (design : LensDesign) (F Dy d φ : ℝ) :
    windowDisc1 design F Dy d φ = (F / Dy) ^ 2 -
      (F * lensCurvatureParam design - 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d) := by rfl

/-- Discriminant of `windowQuad2` after completing the square around `F / D_y`. -/
def windowDisc2 (design : LensDesign) (F Dy d φ : ℝ) : ℝ :=
  (F / Dy) ^ 2 - (F * lensCurvatureParam design + 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d)

/-- Defining formula for `windowDisc2`. -/
theorem windowDisc2_def (design : LensDesign) (F Dy d φ : ℝ) :
    windowDisc2 design F Dy d φ = (F / Dy) ^ 2 -
      (F * lensCurvatureParam design + 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d) := by rfl

/-- Exact window edge `v₁` solving `windowQuad1 = 0` inside `(-1, 1)`. -/
def windowLeftEdge (design : LensDesign) (F Dy d φ : ℝ) : ℝ :=
  -(F / Dy) + Real.sqrt (windowDisc1 design F Dy d φ)

/-- Defining formula for `windowLeftEdge`. -/
theorem windowLeftEdge_def (design : LensDesign) (F Dy d φ : ℝ) :
    windowLeftEdge design F Dy d φ = -(F / Dy) + Real.sqrt (windowDisc1 design F Dy d φ) := by rfl

/-- Exact window edge `v₂` solving `windowQuad2 = 0` inside `(-1, 1)`. -/
def windowRightEdge (design : LensDesign) (F Dy d φ : ℝ) : ℝ :=
  F / Dy - Real.sqrt (windowDisc2 design F Dy d φ)

/-- Defining formula for `windowRightEdge`. -/
theorem windowRightEdge_def (design : LensDesign) (F Dy d φ : ℝ) :
    windowRightEdge design F Dy d φ = F / Dy - Real.sqrt (windowDisc2 design F Dy d φ) := by rfl

/-- Exact energy-focusing window center `v_c = (v₁ + v₂) / 2`. -/
def windowCenter (design : LensDesign) (F Dy d φ : ℝ) : ℝ :=
  (windowLeftEdge design F Dy d φ + windowRightEdge design F Dy d φ) / 2

/-- Defining formula for `windowCenter`. -/
theorem windowCenter_def (design : LensDesign) (F Dy d φ : ℝ) :
    windowCenter design F Dy d φ =
      (windowLeftEdge design F Dy d φ + windowRightEdge design F Dy d φ) / 2 := by rfl

/-- Exact energy-focusing window width `Δv = |v₁ - v₂|`. -/
def windowWidth (design : LensDesign) (F Dy d φ : ℝ) : ℝ :=
  |windowLeftEdge design F Dy d φ - windowRightEdge design F Dy d φ|

/-- Defining formula for `windowWidth`. -/
theorem windowWidth_def (design : LensDesign) (F Dy d φ : ℝ) :
    windowWidth design F Dy d φ =
      |windowLeftEdge design F Dy d φ - windowRightEdge design F Dy d φ| := by rfl

/-- Large-`F` asymptotic center `sin φ` of the energy-focusing window. -/
def windowCenterApprox (φ : ℝ) : ℝ := Real.sin φ

/-- Defining formula for `windowCenterApprox`. -/
@[simp, grind =] theorem windowCenterApprox_def (φ : ℝ) :
    windowCenterApprox φ = Real.sin φ := by rfl

/-- Large-`F` asymptotic width `D_y |c - cos² φ / d|` of the energy-focusing window. -/
def windowWidthApprox (design : LensDesign) (Dy d φ : ℝ) : ℝ :=
  Dy * |lensCurvatureParam design - Real.cos φ ^ 2 / d|

/-- Defining formula for `windowWidthApprox`. -/
theorem windowWidthApprox_def (design : LensDesign) (Dy d φ : ℝ) :
    windowWidthApprox design Dy d φ =
      Dy * |lensCurvatureParam design - Real.cos φ ^ 2 / d| := by rfl

/-- Specialization of `windowWidthApprox` to Design 1. -/
@[simp, grind =] theorem windowWidthApprox_design1 (Dy d φ : ℝ) :
    windowWidthApprox .design1 Dy d φ = Dy * |Real.cos φ ^ 2 / d| := by
  rw [windowWidthApprox_def, lensCurvatureParam_design1, zero_sub, abs_neg]

/-- Specialization of `windowWidthApprox` to Design 2. -/
@[simp, grind =] theorem windowWidthApprox_design2 (F₀ Dy d φ : ℝ) :
    windowWidthApprox (.design2 F₀) Dy d φ = Dy * |1 / F₀ - Real.cos φ ^ 2 / d| := by
  rw [windowWidthApprox_def, lensCurvatureParam_design2]

/-- Evenness of `windowWidthApprox` in the source angle `φ`. -/
@[simp, grind =] theorem windowWidthApprox_neg (design : LensDesign) (Dy d φ : ℝ) :
    windowWidthApprox design Dy d (-φ) = windowWidthApprox design Dy d φ := by
  rw [windowWidthApprox_def, windowWidthApprox_def, Real.cos_neg]

/-- For `0 ≤ D_y` and `0 < d`, `windowWidthApprox .design1 Dy d` is antitone on `[0, π / 2]`. -/
theorem windowWidthApprox_design1_antitoneOn_Icc {Dy d : ℝ} (hDy : 0 ≤ Dy) (hd : 0 < d) :
    AntitoneOn (windowWidthApprox .design1 Dy d) (Set.Icc 0 (Real.pi / 2)) := by
  intro φ₁ h₁ φ₂ h₂ hle
  have hc₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩
  have hcos := Real.antitoneOn_cos ⟨h₁.1, by linarith [h₁.2, Real.pi_pos]⟩
    ⟨h₂.1, by linarith [h₂.2, Real.pi_pos]⟩ hle
  rw [windowWidthApprox_design1, windowWidthApprox_design1,
    abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le), abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hc₂ hcos 2) hd.le) hDy

/-- For `0 ≤ D_y`, `0 < F₀`, and `0 < d`, in the regime `F₀ cos² φ ≤ d`,
`windowWidthApprox (.design2 F₀) Dy d` is monotone on `[0, π / 2]`. -/
theorem windowWidthApprox_design2_monotoneOn_Icc {F₀ Dy d : ℝ} (hDy : 0 ≤ Dy) (hF₀ : 0 < F₀)
    (hd : 0 < d) : MonotoneOn (windowWidthApprox (.design2 F₀) Dy d)
      {φ ∈ Set.Icc 0 (Real.pi / 2) | F₀ * Real.cos φ ^ 2 ≤ d} := by
  rintro φ₁ ⟨h₁, hd₁⟩ φ₂ ⟨h₂, hd₂⟩ hle
  have hc₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩
  have hcos := Real.antitoneOn_cos ⟨h₁.1, by linarith [h₁.2, Real.pi_pos]⟩
    ⟨h₂.1, by linarith [h₂.2, Real.pi_pos]⟩ hle
  have hdiv := div_le_div_of_nonneg_right (pow_le_pow_left₀ hc₂ hcos 2) hd.le
  rw [windowWidthApprox_design2, windowWidthApprox_design2,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hd hF₀).mpr (by linarith))),
    abs_of_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hd hF₀).mpr (by linarith)))]
  exact mul_le_mul_of_nonneg_left (by linarith) hDy

private lemma windowQuad2_eq_windowQuad1_neg (design : LensDesign) (F Dy d φ v : ℝ) :
    windowQuad2 design F Dy d φ v = windowQuad1 design F Dy d (-φ) (-v) := by
  rw [windowQuad2_def, windowQuad1_def, Real.sin_neg, Real.cos_neg]; ring

private lemma windowDisc2_eq_windowDisc1_neg (design : LensDesign) (F Dy d φ : ℝ) :
    windowDisc2 design F Dy d φ = windowDisc1 design F Dy d (-φ) := by
  rw [windowDisc2_def, windowDisc1_def, Real.sin_neg, Real.cos_neg]; ring

private lemma windowRightEdge_eq_neg_windowLeftEdge (design : LensDesign) (F Dy d φ : ℝ) :
    windowRightEdge design F Dy d φ = -windowLeftEdge design F Dy d (-φ) := by
  rw [windowRightEdge_def, windowLeftEdge_def, windowDisc2_eq_windowDisc1_neg]; ring

private lemma windowArg_zero_iff_aux {α β Dy : ℝ} (hα : α ≠ 0) (c : ℝ) :
    ((α * Dy + c * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α) *
      Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) = 0 ↔ α * Dy + c * Real.pi * β = 0 := by
  rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), div_eq_zero_iff,
    or_iff_left (mul_ne_zero (by norm_num) (realComplexSqrt_ne_zero hα)), Complex.ofReal_eq_zero]

private lemma fresnelS_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.fresnelS x := by
  rcases le_or_gt x (Real.sqrt 2) with hx2 | hx2
  · have hx_sq : x ^ 2 ≤ 2 := (pow_le_pow_left₀ hx.le hx2 2).trans_eq (Real.sq_sqrt zero_le_two)
    rw [Real.fresnelS_def]
    refine intervalIntegral.integral_pos hx (by fun_prop) (fun t ht ↦ ?_)
      ⟨x / 2, ⟨by linarith, by linarith⟩, Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_⟩
    · have ht_sq : t ^ 2 ≤ 2 := (pow_le_pow_left₀ ht.1.le ht.2 2).trans hx_sq
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        ((mul_le_mul_of_nonneg_left ht_sq (by positivity)).trans_eq (by ring))
    · have hc_sq : (x / 2) ^ 2 ≤ 1 / 2 := by linarith [show (x / 2) ^ 2 = x ^ 2 / 4 by ring]
      exact (mul_le_mul_of_nonneg_left hc_sq (by positivity)).trans_lt (by linarith [Real.pi_pos])
  · set s := Real.sqrt (Real.pi / 2); set a := x * s
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos Real.pi_pos two_pos)
    have hs_gt : 3 / 2 < s ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith [Real.pi_gt_three]
    have ha_pos : 0 < a := mul_pos hx hs_pos
    have hx_sq : 2 < x ^ 2 := by
      simpa [Real.sq_sqrt zero_le_two] using pow_lt_pow_left₀ hx2 (Real.sqrt_nonneg 2) two_ne_zero
    have ha_sq : 3 < a ^ 2 := (by norm_num : (3 : ℝ) = 2 * (3 / 2)).trans_lt
      ((mul_lt_mul'' hx_sq hs_gt (by norm_num) (by norm_num)).trans_eq (by dsimp only [a]; ring))
    have ha_gt : 3 / 2 < a := by nlinarith
    have ha_cube : 9 / 2 < a ^ 3 := (by norm_num : (9 / 2 : ℝ) = 3 * (3 / 2)).trans_lt
      ((mul_lt_mul'' ha_sq ha_gt (by norm_num) (by norm_num)).trans_eq (by ring))
    set z : ℂ := (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)
    set w : ℂ := -Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))
    have hw : ‖w‖ = 1 / (2 * a) := by
      dsimp only [w]; rw [norm_div, norm_neg,
        show Complex.I * (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg ha_pos.le, mul_one]
    have hz : ‖z‖ ≤ 1 / (2 * a ^ 3) + 1 / (2 * a) := by
      rw [show z = (z - w) + w by ring]
      exact (norm_add_le _ _).trans
        (add_le_add (Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha_pos) hw.le)
    have htail : Real.fresnelSinTail a ≤ 1 / (2 * a ^ 3) + 1 / (2 * a) :=
      (le_abs_self _).trans ((by simp [z] : |z.im| = |Real.fresnelSinTail a|) ▸
        (Complex.abs_im_le_norm z).trans hz)
    have hdef := Real.fresnelSinTail_def a
    rw [show a * Real.sqrt (2 / Real.pi) = x by
      dsimp only [a, s]; rw [mul_assoc, ← Real.sqrt_mul (by positivity),
        show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero],
        Real.sqrt_one, mul_one]] at hdef
    have hlt1 : 1 / (2 * a ^ 3) < 1 / 9 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hlt2 : 1 / (2 * a) < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hs1 : 1 < s := by nlinarith
    exact pos_of_mul_pos_right (a := s) (by linarith) hs_pos.le

private lemma exp_three_pi_div_four_eq :
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      -((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
  rw [show Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) =
      ((Real.pi - Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring

private lemma erf_ofReal_mul_exp_three_pi_div_four_eq_zero_iff (r : ℝ) :
    Complex.erf ((r : ℂ) * Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))) = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Complex.ofReal_zero, zero_mul, Complex.erf_zero]⟩
  set x : ℝ := -r * Real.sqrt (2 / Real.pi)
  have hsqrt : Real.sqrt Real.pi * Real.sqrt (2 / Real.pi) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul Real.pi_pos.le, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hre : Real.sqrt Real.pi / 2 * x = -r * (Real.sqrt 2 / 2) := by
    dsimp only [x]; rw [show Real.sqrt Real.pi / 2 * (-r * Real.sqrt (2 / Real.pi)) =
      -r * (Real.sqrt Real.pi * Real.sqrt (2 / Real.pi)) / 2 by ring, hsqrt]; ring
  have harg : (Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * (x : ℂ) =
      (r : ℂ) * Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) := by
    rw [exp_three_pi_div_four_eq, show (Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * (x : ℂ) =
      ((Real.sqrt Real.pi / 2 * x : ℝ) : ℂ) * (1 - Complex.I) by push_cast; ring, hre]
    push_cast; ring
  have hfres := Real.fresnelC_add_im_fresnelS_eq_erf x; rw [harg, h, mul_zero] at hfres
  have him : Real.fresnelS x = 0 := by simpa using congrArg Complex.im hfres
  have hx0 : x = 0 := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hp := fresnelS_pos_of_pos (neg_pos.mpr hx); rw [Real.fresnelS_neg, him] at hp; linarith
    · exact hx
    · linarith [fresnelS_pos_of_pos hx]
  exact neg_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_right
    (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne')

private lemma erf_conj (z : ℂ) :
    Complex.erf (starRingEnd ℂ z) = starRingEnd ℂ (Complex.erf z) := by
  rw [Complex.erf_def, Complex.erf_def, map_mul, ← Complex.star_def, tsum_star]
  have hcoeff : star (2 / Real.sqrt Real.pi : ℂ) = (2 / Real.sqrt Real.pi : ℂ) := by
    rw [Complex.star_def]
    exact_mod_cast Complex.conj_ofReal (2 / Real.sqrt Real.pi)
  rw [hcoeff]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Complex.star_def]
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_ofNat]

private lemma erf_div_realComplexSqrt_mul_exp_eq_zero_iff {α : ℝ} (hα : α ≠ 0) (s : ℝ) :
    Complex.erf (((s : ℝ) : ℂ) / (2 * realComplexSqrt α) *
        Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))) = 0 ↔ s = 0 := by
  set ω := Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · rw [realComplexSqrt_of_neg hneg]; set r : ℝ := s / (2 * Real.sqrt (-α))
    have hconj : ((s : ℝ) : ℂ) / (2 * ((Real.sqrt (-α) : ℂ) * Complex.I)) * ω =
        starRingEnd ℂ (((-r : ℝ) : ℂ) * ω) := by
      dsimp only [r, ω]; rw [exp_three_pi_div_four_eq]
      simp only [map_mul, map_neg, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I]
      have hs0 : (Real.sqrt (-α) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'
      push_cast; field_simp [hs0, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hconj, erf_conj, map_eq_zero,
      erf_ofReal_mul_exp_three_pi_div_four_eq_zero_iff, neg_eq_zero]
    exact div_eq_zero_iff.trans
      (or_iff_left (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'))
  · rw [realComplexSqrt_of_nonneg hpos.le,
      show ((s : ℝ) : ℂ) / (2 * (Real.sqrt α : ℂ)) = ((s / (2 * Real.sqrt α) : ℝ) : ℂ) by
        push_cast; rfl, erf_ofReal_mul_exp_three_pi_div_four_eq_zero_iff]
    exact div_eq_zero_iff.trans
      (or_iff_left (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'))

/-- Characterization of `windowArg1 = 0` via `windowQuad1 = 0` when `α, λ, D_y, F ≠ 0`. -/
theorem windowArg1_eq_zero_iff (design : LensDesign) {lam F Dy v d φ : ℝ}
    (hα : alphaParamOfSin design lam F v d φ ≠ 0) (hlam : lam ≠ 0) (hDy : Dy ≠ 0) (hF : F ≠ 0) :
    windowArg1 (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) Dy = 0 ↔
      windowQuad1 design F Dy d φ v = 0 := by
  rw [windowArg1_def, windowArg_zero_iff_aux hα 2,
    show alphaParamOfSin design lam F v d φ * Dy + 2 * Real.pi * betaParamOfSin lam v φ =
        (Real.pi * Dy / (lam * F)) * windowQuad1 design F Dy d φ v by
      rw [alphaParamOfSin_def, betaParamOfSin_def, windowQuad1_def]
      field_simp [hlam, hDy, hF]; ring,
    mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero Real.pi_ne_zero hDy) (mul_ne_zero hlam hF))]

/-- Characterization of `windowArg2 = 0` via `windowQuad2 = 0` when `α, λ, D_y, F ≠ 0`. -/
theorem windowArg2_eq_zero_iff (design : LensDesign) {lam F Dy v d φ : ℝ}
    (hα : alphaParamOfSin design lam F v d φ ≠ 0) (hlam : lam ≠ 0) (hDy : Dy ≠ 0) (hF : F ≠ 0) :
    windowArg2 (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) Dy = 0 ↔
      windowQuad2 design F Dy d φ v = 0 := by
  rw [windowArg2_def,
    show alphaParamOfSin design lam F v d φ * Dy - 2 * Real.pi * betaParamOfSin lam v φ =
      alphaParamOfSin design lam F v d φ * Dy + (-2) * Real.pi * betaParamOfSin lam v φ by ring,
    windowArg_zero_iff_aux hα (-2),
    show alphaParamOfSin design lam F v d φ * Dy + -2 * Real.pi * betaParamOfSin lam v φ =
        (Real.pi * Dy / (lam * F)) * windowQuad2 design F Dy d φ v by
      rw [alphaParamOfSin_def, betaParamOfSin_def, windowQuad2_def]
      field_simp [hlam, hDy, hF]; ring,
    mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero Real.pi_ne_zero hDy) (mul_ne_zero hlam hF))]

/-- Along the Fresnel ray of `windowArg1`, `Complex.erf` vanishes iff `windowQuad1` vanishes
when `α, λ, D_y, F ≠ 0`. -/
theorem erf_windowArg1_eq_zero_iff (design : LensDesign) {lam F Dy v d φ : ℝ}
    (hα : alphaParamOfSin design lam F v d φ ≠ 0) (hlam : lam ≠ 0) (hDy : Dy ≠ 0) (hF : F ≠ 0) :
    Complex.erf (windowArg1 (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) Dy) = 0 ↔
      windowQuad1 design F Dy d φ v = 0 := by
  rw [← windowArg1_eq_zero_iff design hα hlam hDy hF, windowArg1_def,
    erf_div_realComplexSqrt_mul_exp_eq_zero_iff hα, windowArg_zero_iff_aux hα 2]

/-- Along the Fresnel ray of `windowArg2`, `Complex.erf` vanishes iff `windowQuad2` vanishes
when `α, λ, D_y, F ≠ 0`. -/
theorem erf_windowArg2_eq_zero_iff (design : LensDesign) {lam F Dy v d φ : ℝ}
    (hα : alphaParamOfSin design lam F v d φ ≠ 0) (hlam : lam ≠ 0) (hDy : Dy ≠ 0) (hF : F ≠ 0) :
    Complex.erf (windowArg2 (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) Dy) = 0 ↔
      windowQuad2 design F Dy d φ v = 0 := by
  rw [← windowArg2_eq_zero_iff design hα hlam hDy hF, windowArg2_def,
    erf_div_realComplexSqrt_mul_exp_eq_zero_iff hα,
    show alphaParamOfSin design lam F v d φ * Dy - 2 * Real.pi * betaParamOfSin lam v φ =
      alphaParamOfSin design lam F v d φ * Dy + (-2) * Real.pi * betaParamOfSin lam v φ by ring,
    windowArg_zero_iff_aux hα (-2)]

private lemma windowDisc1_eq_scaled (design : LensDesign) {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0)
    (d φ : ℝ) : windowDisc1 design F Dy d φ = (F / Dy) ^ 2 * (1 -
      (Dy ^ 2 * lensCurvatureParam design / F - 2 * Dy * Real.sin φ / F -
        Dy ^ 2 * Real.cos φ ^ 2 / (F * d))) := by
  rw [windowDisc1_def]; by_cases hd0 : d = 0
  · subst hd0; simp only [div_zero, mul_zero, sub_zero]; field_simp [hF, hDy]
  · field_simp [hF, hDy, hd0]

private lemma windowDisc2_eq_scaled (design : LensDesign) {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0)
    (d φ : ℝ) : windowDisc2 design F Dy d φ = (F / Dy) ^ 2 * (1 -
      (Dy ^ 2 * lensCurvatureParam design / F + 2 * Dy * Real.sin φ / F -
        Dy ^ 2 * Real.cos φ ^ 2 / (F * d))) := by
  rw [windowDisc2_eq_windowDisc1_neg, windowDisc1_eq_scaled design hF hDy d (-φ),
    Real.sin_neg, Real.cos_neg]; ring

private lemma sqrt_windowDisc1_eq_scaled (design : LensDesign) {F Dy : ℝ} (hDy : 0 < Dy)
    (hF : 0 < F) (d φ : ℝ) : Real.sqrt (windowDisc1 design F Dy d φ) = (F / Dy) * Real.sqrt
      (1 - (Dy ^ 2 * lensCurvatureParam design / F - 2 * Dy * Real.sin φ / F -
        Dy ^ 2 * Real.cos φ ^ 2 / (F * d))) := by
  rw [windowDisc1_eq_scaled design hF.ne' hDy.ne', Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

private lemma sqrt_windowDisc2_eq_scaled (design : LensDesign) {F Dy : ℝ} (hDy : 0 < Dy)
    (hF : 0 < F) (d φ : ℝ) : Real.sqrt (windowDisc2 design F Dy d φ) = (F / Dy) * Real.sqrt
      (1 - (Dy ^ 2 * lensCurvatureParam design / F + 2 * Dy * Real.sin φ / F -
        Dy ^ 2 * Real.cos φ ^ 2 / (F * d))) := by
  rw [windowDisc2_eq_scaled design hF.ne' hDy.ne', Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

/-- Rationalized exact formula for `windowCenter` when discriminants are nonnegative and not
both zero. -/
theorem windowCenter_eq_w6 (design : LensDesign) {F Dy d φ : ℝ} (hDy : 0 < Dy) (hF : 0 < F)
    (h1 : 0 ≤ windowDisc1 design F Dy d φ) (h2 : 0 ≤ windowDisc2 design F Dy d φ)
    (hsum : 0 < windowDisc1 design F Dy d φ + windowDisc2 design F Dy d φ) :
    windowCenter design F Dy d φ = (16 * F * Real.sin φ / Dy) / (8 * (F / Dy) *
      (Real.sqrt (1 - (Dy ^ 2 * lensCurvatureParam design / F + 2 * Dy * Real.sin φ / F -
          Dy ^ 2 * Real.cos φ ^ 2 / (F * d))) +
        Real.sqrt (1 - (Dy ^ 2 * lensCurvatureParam design / F - 2 * Dy * Real.sin φ / F -
          Dy ^ 2 * Real.cos φ ^ 2 / (F * d))))) := by
  have hs_pos : 0 < Real.sqrt (windowDisc1 design F Dy d φ) +
      Real.sqrt (windowDisc2 design F Dy d φ) := by
    rcases lt_or_eq_of_le h1 with h1pos | h1zero
    · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr h1pos) (Real.sqrt_nonneg _)
    · rw [← h1zero, zero_add] at hsum
      exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hsum)
  have hsub_eq : Real.sqrt (windowDisc1 design F Dy d φ) -
      Real.sqrt (windowDisc2 design F Dy d φ) = (4 * F * Real.sin φ / Dy) /
        (Real.sqrt (windowDisc1 design F Dy d φ) + Real.sqrt (windowDisc2 design F Dy d φ)) := by
    rw [eq_div_iff hs_pos.ne', show (Real.sqrt (windowDisc1 design F Dy d φ) -
        Real.sqrt (windowDisc2 design F Dy d φ)) * (Real.sqrt (windowDisc1 design F Dy d φ) +
        Real.sqrt (windowDisc2 design F Dy d φ)) = Real.sqrt (windowDisc1 design F Dy d φ) ^ 2 -
          Real.sqrt (windowDisc2 design F Dy d φ) ^ 2 by ring,
      Real.sq_sqrt h1, Real.sq_sqrt h2, windowDisc1_def, windowDisc2_def]; ring
  have hsqrt1 := sqrt_windowDisc1_eq_scaled design hDy hF d φ
  have hsqrt2 := sqrt_windowDisc2_eq_scaled design hDy hF d φ
  rw [windowCenter_def, windowLeftEdge_def, windowRightEdge_def,
    show (-(F / Dy) + Real.sqrt (windowDisc1 design F Dy d φ) +
        (F / Dy - Real.sqrt (windowDisc2 design F Dy d φ))) / 2 =
      (Real.sqrt (windowDisc1 design F Dy d φ) - Real.sqrt (windowDisc2 design F Dy d φ)) / 2 by
        ring, hsub_eq, hsqrt1, hsqrt2]
  rw [hsqrt1, hsqrt2] at hs_pos
  have hmul : 0 < (F / Dy) * (Real.sqrt (1 - (Dy ^ 2 * lensCurvatureParam design / F +
      2 * Dy * Real.sin φ / F - Dy ^ 2 * Real.cos φ ^ 2 / (F * d))) +
      Real.sqrt (1 - (Dy ^ 2 * lensCurvatureParam design / F - 2 * Dy * Real.sin φ / F -
        Dy ^ 2 * Real.cos φ ^ 2 / (F * d)))) := by linarith
  have hs_pos' := pos_of_mul_pos_right hmul (div_nonneg hF.le hDy.le)
  field_simp [hF.ne', hDy.ne', hs_pos'.ne']; ring

/-- Exact scaled square-root formula for `windowWidth` when `0 < D_y` and `0 < F`. -/
theorem windowWidth_eq_w7 (design : LensDesign) {F Dy : ℝ} (hDy : 0 < Dy) (hF : 0 < F) (d φ : ℝ) :
    windowWidth design F Dy d φ = |F / Dy * (1 - Real.sqrt (1 -
      (Dy ^ 2 * lensCurvatureParam design / F + 2 * Dy * Real.sin φ / F -
        Dy ^ 2 * Real.cos φ ^ 2 / (F * d)))) + F / Dy * (1 - Real.sqrt (1 -
      (Dy ^ 2 * lensCurvatureParam design / F - 2 * Dy * Real.sin φ / F -
        Dy ^ 2 * Real.cos φ ^ 2 / (F * d))))| := by
  rw [windowWidth_def, windowLeftEdge_def, windowRightEdge_def,
    sqrt_windowDisc1_eq_scaled design hDy hF d φ,
    sqrt_windowDisc2_eq_scaled design hDy hF d φ, ← abs_neg]; congr 1; ring

/-- Rationalized exact formula for `windowWidth` when `0 < D_y`, `0 < F`, and nonnegative
discriminants. -/
theorem windowWidth_eq_rationalized (design : LensDesign) {F Dy d φ : ℝ} (hDy : 0 < Dy) (hF : 0 < F)
    (h1 : 0 ≤ windowDisc1 design F Dy d φ) (h2 : 0 ≤ windowDisc2 design F Dy d φ) :
    windowWidth design F Dy d φ =
      |(Dy * (lensCurvatureParam design - Real.cos φ ^ 2 / d) - 2 * Real.sin φ) / (1 + Real.sqrt
          (1 - (Dy ^ 2 * lensCurvatureParam design / F - 2 * Dy * Real.sin φ / F -
            Dy ^ 2 * Real.cos φ ^ 2 / (F * d)))) +
        (Dy * (lensCurvatureParam design - Real.cos φ ^ 2 / d) + 2 * Real.sin φ) / (1 + Real.sqrt
          (1 - (Dy ^ 2 * lensCurvatureParam design / F + 2 * Dy * Real.sin φ / F -
            Dy ^ 2 * Real.cos φ ^ 2 / (F * d))))| := by
  set δ₁ := Dy ^ 2 * lensCurvatureParam design / F - 2 * Dy * Real.sin φ / F -
    Dy ^ 2 * Real.cos φ ^ 2 / (F * d)
  set δ₂ := Dy ^ 2 * lensCurvatureParam design / F + 2 * Dy * Real.sin φ / F -
    Dy ^ 2 * Real.cos φ ^ 2 / (F * d)
  have hu1 : 0 ≤ 1 - δ₁ := nonneg_of_mul_nonneg_right
    (by rwa [← windowDisc1_eq_scaled design hF.ne' hDy.ne']) (by positivity)
  have hu2 : 0 ≤ 1 - δ₂ := nonneg_of_mul_nonneg_right
    (by rwa [← windowDisc2_eq_scaled design hF.ne' hDy.ne']) (by positivity)
  have hrat : ∀ u : ℝ, 0 ≤ u → 1 - Real.sqrt u = (1 - u) / (1 + Real.sqrt u) := fun u hu ↦ by
    rw [eq_div_iff (by linarith [Real.sqrt_nonneg u])]; nlinarith [Real.sq_sqrt hu]
  have hnum : ∀ s : ℝ, F / Dy * (1 - (1 - (Dy ^ 2 * lensCurvatureParam design / F +
      s * (2 * Dy * Real.sin φ / F) - Dy ^ 2 * Real.cos φ ^ 2 / (F * d)))) =
      Dy * (lensCurvatureParam design - Real.cos φ ^ 2 / d) + s * (2 * Real.sin φ) := fun s ↦ by
    by_cases hd0 : d = 0
    · subst hd0; simp only [div_zero, sub_zero, mul_zero]; field_simp [hF.ne', hDy.ne']; ring
    · field_simp [hF.ne', hDy.ne', hd0]; ring
  rw [windowWidth_eq_w7 design hDy hF d φ, hrat _ hu1, hrat _ hu2, mul_div_assoc', mul_div_assoc',
    show F / Dy * (1 - (1 - δ₂)) =
      Dy * (lensCurvatureParam design - Real.cos φ ^ 2 / d) + 2 * Real.sin φ by
        dsimp only [δ₂]; linarith [hnum 1],
    show F / Dy * (1 - (1 - δ₁)) =
      Dy * (lensCurvatureParam design - Real.cos φ ^ 2 / d) - 2 * Real.sin φ by
        dsimp only [δ₁]; convert hnum (-1) using 2 <;> ring, add_comm]

private lemma windowQuad1_endpoints (design : LensDesign) {F Dy d φ : ℝ} (hDy : 0 < Dy)
    (hF : 0 < F) (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) :
    windowQuad1 design F Dy d φ (-1) < 0 ∧ 0 < windowQuad1 design F Dy d φ 1 := by
  set p := F / Dy; set q := lensCurvatureParam design - Real.cos φ ^ 2 / d
  have hp : 0 < p := div_pos hF hDy
  have hFq_ub : F * q ≤ F * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) hF.le
  have hFq_lb : -(F * |q|) ≤ F * q := by linarith [mul_le_mul_of_nonneg_left (neg_abs_le q) hF.le]
  have h2p : 2 * F * (1 - |Real.sin φ|) / Dy = 2 * p * (1 - |Real.sin φ|) := by
    dsimp only [p]; ring
  have hp_lo1 : F * |q| + 1 < 2 * p * (1 + Real.sin φ) := lt_of_lt_of_le hcond
    (h2p ▸ mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (Real.sin φ)]) (by positivity))
  have hp_lo2 : F * |q| + 1 < 2 * p * (1 - Real.sin φ) := lt_of_lt_of_le hcond
    (h2p ▸ mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.sin φ)]) (by positivity))
  rw [windowQuad1_def, windowQuad1_def,
    show (-1 : ℝ) ^ 2 + 2 * F / Dy * (-1) +
        (F * lensCurvatureParam design - 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d) =
      1 + F * q - 2 * p * (1 + Real.sin φ) by dsimp only [p, q]; ring,
    show (1 : ℝ) ^ 2 + 2 * F / Dy * 1 +
        (F * lensCurvatureParam design - 2 * F * Real.sin φ / Dy - F * Real.cos φ ^ 2 / d) =
      1 + F * q + 2 * p * (1 - Real.sin φ) by dsimp only [p, q]; ring]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `windowDisc1` under the physical window-uniqueness condition. -/
theorem windowDisc1_pos_of_cond (design : LensDesign) {F Dy d φ : ℝ} (hDy : 0 < Dy) (hF : 0 < F)
    (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) : 0 < windowDisc1 design F Dy d φ := by
  have hneg := (windowQuad1_endpoints design hDy hF hcond).1
  rw [show windowQuad1 design F Dy d φ (-1) = (-1 + F / Dy) ^ 2 - windowDisc1 design F Dy d φ by
    rw [windowQuad1_def, windowDisc1_def]; ring] at hneg
  linarith [sq_nonneg (-1 + F / Dy)]

/-- Strict positivity of `windowDisc2` under the physical window-uniqueness condition. -/
theorem windowDisc2_pos_of_cond (design : LensDesign) {F Dy d φ : ℝ} (hDy : 0 < Dy) (hF : 0 < F)
    (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) : 0 < windowDisc2 design F Dy d φ :=
  (windowDisc2_eq_windowDisc1_neg design F Dy d φ).symm ▸ windowDisc1_pos_of_cond design hDy hF
    (by simpa [Real.cos_neg, Real.sin_neg, abs_neg] using hcond)

private lemma windowLeftEdge_bounds_of_cond (design : LensDesign) {F Dy d φ : ℝ}
    (hDy : 0 < Dy) (hF : 0 < F) (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) :
    0 < windowDisc1 design F Dy d φ ∧ -(F / Dy) - Real.sqrt (windowDisc1 design F Dy d φ) < -1 ∧
      windowLeftEdge design F Dy d φ ∈ Set.Ioo (-1) 1 := by
  have hend := windowQuad1_endpoints design hDy hF hcond
  have hdisc := windowDisc1_pos_of_cond design hDy hF hcond
  have hsq1 : (-1 + F / Dy) ^ 2 < Real.sqrt (windowDisc1 design F Dy d φ) ^ 2 := by
    rw [Real.sq_sqrt hdisc.le, show (-1 + F / Dy) ^ 2 =
      windowQuad1 design F Dy d φ (-1) + windowDisc1 design F Dy d φ by
        rw [windowQuad1_def, windowDisc1_def]; ring]; linarith [hend.1]
  have habs1 := abs_lt_of_sq_lt_sq' hsq1 (Real.sqrt_nonneg _)
  have hsq2 : Real.sqrt (windowDisc1 design F Dy d φ) ^ 2 < (1 + F / Dy) ^ 2 := by
    rw [Real.sq_sqrt hdisc.le, show (1 + F / Dy) ^ 2 =
      windowQuad1 design F Dy d φ 1 + windowDisc1 design F Dy d φ by
        rw [windowQuad1_def, windowDisc1_def]; ring]; linarith [hend.2]
  have habs2 := abs_lt_of_sq_lt_sq' hsq2 (by positivity); rw [windowLeftEdge_def]
  exact ⟨hdisc, by linarith [habs1.1], ⟨by linarith [habs1.2], by linarith [habs2.2]⟩⟩

/-- Under physical conditions, `windowLeftEdge` lies strictly in `(-1, 1)`. -/
theorem windowLeftEdge_mem_Ioo (design : LensDesign) {F Dy d φ : ℝ} (hDy : 0 < Dy) (hF : 0 < F)
    (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) : windowLeftEdge design F Dy d φ ∈ Set.Ioo (-1) 1 :=
  (windowLeftEdge_bounds_of_cond design hDy hF hcond).2.2

/-- Root characterization for `windowQuad1` on `(-1, 1)` under physical conditions. -/
theorem windowQuad1_eq_zero_iff_of_mem_Ioo (design : LensDesign) {F Dy d φ : ℝ}
    (hDy : 0 < Dy) (hF : 0 < F) (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    windowQuad1 design F Dy d φ v = 0 ↔ v = windowLeftEdge design F Dy d φ := by
  obtain ⟨hdisc, hother, _⟩ := windowLeftEdge_bounds_of_cond design hDy hF hcond
  rw [show windowQuad1 design F Dy d φ v =
      (v + F / Dy) ^ 2 - Real.sqrt (windowDisc1 design F Dy d φ) ^ 2 by
    rw [windowQuad1_def, Real.sq_sqrt hdisc.le, windowDisc1_def]; ring,
    sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg, windowLeftEdge_def]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd hv.1 (by linarith)),
    fun h ↦ Or.inl (by linarith)⟩

/-- Uniqueness and existence of the root of `windowQuad1` in `(-1, 1)`. -/
theorem existsUnique_windowQuad1_mem_Ioo (design : LensDesign) {F Dy d φ : ℝ}
    (hDy : 0 < Dy) (hF : 0 < F) (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) :
    ∃! v, v ∈ Set.Ioo (-1) 1 ∧ windowQuad1 design F Dy d φ v = 0 := by
  have hmem := windowLeftEdge_mem_Ioo design hDy hF hcond
  exact ⟨windowLeftEdge design F Dy d φ,
    ⟨hmem, (windowQuad1_eq_zero_iff_of_mem_Ioo design hDy hF hcond hmem).mpr rfl⟩,
    fun _ ⟨hv, hvq⟩ ↦ (windowQuad1_eq_zero_iff_of_mem_Ioo design hDy hF hcond hv).mp hvq⟩

/-- Under physical conditions, `windowRightEdge` lies strictly in `(-1, 1)`. -/
theorem windowRightEdge_mem_Ioo (design : LensDesign) {F Dy d φ : ℝ} (hDy : 0 < Dy) (hF : 0 < F)
    (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) : windowRightEdge design F Dy d φ ∈ Set.Ioo (-1) 1 := by
  rw [windowRightEdge_eq_neg_windowLeftEdge]
  have hmem := windowLeftEdge_mem_Ioo design hDy hF (φ := -φ)
    (by simpa [Real.cos_neg, Real.sin_neg, abs_neg] using hcond)
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Root characterization for `windowQuad2` on `(-1, 1)` under physical conditions. -/
theorem windowQuad2_eq_zero_iff_of_mem_Ioo (design : LensDesign) {F Dy d φ : ℝ}
    (hDy : 0 < Dy) (hF : 0 < F) (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    windowQuad2 design F Dy d φ v = 0 ↔ v = windowRightEdge design F Dy d φ := by
  rw [windowQuad2_eq_windowQuad1_neg, windowRightEdge_eq_neg_windowLeftEdge,
    windowQuad1_eq_zero_iff_of_mem_Ioo design hDy hF (φ := -φ)
      (by simpa [Real.cos_neg, Real.sin_neg, abs_neg] using hcond)
      (v := -v) ⟨by linarith [hv.2], by linarith [hv.1]⟩]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Uniqueness and existence of the root of `windowQuad2` in `(-1, 1)`. -/
theorem existsUnique_windowQuad2_mem_Ioo (design : LensDesign) {F Dy d φ : ℝ}
    (hDy : 0 < Dy) (hF : 0 < F) (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) :
    ∃! v, v ∈ Set.Ioo (-1) 1 ∧ windowQuad2 design F Dy d φ v = 0 := by
  have hmem := windowRightEdge_mem_Ioo design hDy hF hcond
  exact ⟨windowRightEdge design F Dy d φ,
    ⟨hmem, (windowQuad2_eq_zero_iff_of_mem_Ioo design hDy hF hcond hmem).mpr rfl⟩,
    fun _ ⟨hv, hvq⟩ ↦ (windowQuad2_eq_zero_iff_of_mem_Ioo design hDy hF hcond hv).mp hvq⟩

/-- Existence and uniqueness of the zero point `v₁ ∈ (-1, 1)` of `Complex.erf (windowArg1 ...)`
when `α ≠ 0` on `(-1, 1)` and the physical window condition holds. -/
theorem existsUnique_erf_windowArg1_mem_Ioo (design : LensDesign) {lam F Dy d φ : ℝ}
    (hDy : 0 < Dy) (hF : 0 < F) (hlam : lam ≠ 0)
    (hα : ∀ v ∈ Set.Ioo (-1) 1, alphaParamOfSin design lam F v d φ ≠ 0)
    (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) :
    ∃! v, v ∈ Set.Ioo (-1) 1 ∧ Complex.erf (windowArg1 (alphaParamOfSin design lam F v d φ)
      (betaParamOfSin lam v φ) Dy) = 0 :=
  (existsUnique_congr fun v ↦ and_congr_right fun hv ↦
    (erf_windowArg1_eq_zero_iff design (hα v hv) hlam hDy.ne' hF.ne').symm).mp
      (existsUnique_windowQuad1_mem_Ioo design hDy hF hcond)

/-- Existence and uniqueness of the zero point `v₂ ∈ (-1, 1)` of `Complex.erf (windowArg2 ...)`
when `α ≠ 0` on `(-1, 1)` and the physical window condition holds. -/
theorem existsUnique_erf_windowArg2_mem_Ioo (design : LensDesign) {lam F Dy d φ : ℝ}
    (hDy : 0 < Dy) (hF : 0 < F) (hlam : lam ≠ 0)
    (hα : ∀ v ∈ Set.Ioo (-1) 1, alphaParamOfSin design lam F v d φ ≠ 0)
    (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) :
    ∃! v, v ∈ Set.Ioo (-1) 1 ∧ Complex.erf (windowArg2 (alphaParamOfSin design lam F v d φ)
      (betaParamOfSin lam v φ) Dy) = 0 :=
  (existsUnique_congr fun v ↦ and_congr_right fun hv ↦
    (erf_windowArg2_eq_zero_iff design (hα v hv) hlam hDy.ne' hF.ne').symm).mp
      (existsUnique_windowQuad2_mem_Ioo design hDy hF hcond)

/-- In Design 2, whenever `0 < λ`, `0 < F`, `0 < F₀`, `0 < d`, and `F₀ cos² φ < d`, the quadratic
phase coefficient `alphaParamOfSin (.design2 F₀)` is strictly positive for all `v : ℝ`. -/
theorem alphaParamOfSin_design2_pos {F₀ lam F d φ : ℝ} (hlam : 0 < lam) (hF : 0 < F)
    (hF₀ : 0 < F₀) (hd : 0 < d) (hdF : F₀ * Real.cos φ ^ 2 < d) (v : ℝ) :
    0 < alphaParamOfSin (.design2 F₀) lam F v d φ := by
  rw [alphaParamOfSin_def, lensCurvatureParam_design2]
  have hdiff : 0 < (Real.pi / lam) * (1 / F₀ - Real.cos φ ^ 2 / d) :=
    mul_pos (div_pos Real.pi_pos hlam) (sub_pos.mpr ((div_lt_div_iff₀ hd hF₀).mpr (by linarith)))
  linarith [show 0 ≤ Real.pi * v ^ 2 / (lam * F) by positivity,
    show Real.pi * (1 / F₀) / lam - Real.pi * Real.cos φ ^ 2 / (lam * d) =
      (Real.pi / lam) * (1 / F₀ - Real.cos φ ^ 2 / d) by ring]

private lemma tendsto_window_one_sub_delta1 (design : LensDesign) (Dy d φ : ℝ) :
    Tendsto (fun F : ℝ ↦ 1 - (Dy ^ 2 * lensCurvatureParam design / F - 2 * Dy * Real.sin φ / F -
      Dy ^ 2 * Real.cos φ ^ 2 / (F * d))) atTop (𝓝 1) := by
  have t3 : Tendsto (fun F : ℝ ↦ Dy ^ 2 * Real.cos φ ^ 2 / (F * d)) atTop (𝓝 0) := by
    simp_rw [show ∀ F : ℝ, Dy ^ 2 * Real.cos φ ^ 2 / (F * d) =
      (Dy ^ 2 * Real.cos φ ^ 2 / d) / F from fun _ ↦ by ring]
    exact tendsto_const_nhds.div_atTop tendsto_id
  simpa using tendsto_const_nhds.sub (((tendsto_const_nhds.div_atTop tendsto_id).sub
    (tendsto_const_nhds.div_atTop tendsto_id)).sub t3)

private lemma tendsto_window_one_sub_delta2 (design : LensDesign) (Dy d φ : ℝ) :
    Tendsto (fun F : ℝ ↦ 1 - (Dy ^ 2 * lensCurvatureParam design / F + 2 * Dy * Real.sin φ / F -
      Dy ^ 2 * Real.cos φ ^ 2 / (F * d))) atTop (𝓝 1) := by
  simpa [Real.sin_neg, Real.cos_neg, neg_div, sub_neg_eq_add] using
    tendsto_window_one_sub_delta1 design Dy d (-φ)

/-- Asymptotic convergence of `windowCenter` to `sin φ` as `F → ∞` for `0 < D_y`. -/
theorem tendsto_windowCenter_atTop (design : LensDesign) {Dy : ℝ} (hDy : 0 < Dy) (d φ : ℝ) :
    Tendsto (fun F : ℝ ↦ windowCenter design F Dy d φ) atTop (𝓝 (windowCenterApprox φ)) := by
  set δ₁ : ℝ → ℝ := fun F ↦ Dy ^ 2 * lensCurvatureParam design / F -
    2 * Dy * Real.sin φ / F - Dy ^ 2 * Real.cos φ ^ 2 / (F * d)
  set δ₂ : ℝ → ℝ := fun F ↦ Dy ^ 2 * lensCurvatureParam design / F +
    2 * Dy * Real.sin φ / F - Dy ^ 2 * Real.cos φ ^ 2 / (F * d)
  have hu1 := tendsto_window_one_sub_delta1 design Dy d φ
  have hu2 := tendsto_window_one_sub_delta2 design Dy d φ
  have heq : (fun F : ℝ ↦ windowCenter design F Dy d φ) =ᶠ[atTop]
      fun F : ℝ ↦ (2 * Real.sin φ) / (Real.sqrt (1 - δ₂ F) + Real.sqrt (1 - δ₁ F)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hu1.eventually (eventually_gt_nhds zero_lt_one),
      hu2.eventually (eventually_gt_nhds zero_lt_one)] with F hF h1 h2
    have hd1 : 0 < windowDisc1 design F Dy d φ :=
      (windowDisc1_eq_scaled design hF.ne' hDy.ne' d φ).symm ▸ mul_pos (by positivity) h1
    have hd2 : 0 < windowDisc2 design F Dy d φ :=
      (windowDisc2_eq_scaled design hF.ne' hDy.ne' d φ).symm ▸ mul_pos (by positivity) h2
    rw [windowCenter_eq_w6 design hDy hF hd1.le hd2.le (add_pos hd1 hd2)]
    dsimp only [δ₁, δ₂]; field_simp [hF.ne', hDy.ne']; ring
  have hden : Tendsto (fun F : ℝ ↦ Real.sqrt (1 - δ₂ F) + Real.sqrt (1 - δ₁ F)) atTop (𝓝 2) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using (hu2.sqrt).add (hu1.sqrt)
  have hrat := (tendsto_const_nhds (x := 2 * Real.sin φ)).div hden (by norm_num)
  rw [show (2 * Real.sin φ) / 2 = windowCenterApprox φ by rw [windowCenterApprox_def]; ring] at hrat
  exact hrat.congr' heq.symm

/-- Asymptotic convergence of `windowWidth` to `windowWidthApprox` as `F → ∞` for `0 < D_y`. -/
theorem tendsto_windowWidth_atTop (design : LensDesign) {Dy : ℝ} (hDy : 0 < Dy) (d φ : ℝ) :
    Tendsto (fun F : ℝ ↦ windowWidth design F Dy d φ) atTop
      (𝓝 (windowWidthApprox design Dy d φ)) := by
  set δ₁ : ℝ → ℝ := fun F ↦ Dy ^ 2 * lensCurvatureParam design / F -
    2 * Dy * Real.sin φ / F - Dy ^ 2 * Real.cos φ ^ 2 / (F * d)
  set δ₂ : ℝ → ℝ := fun F ↦ Dy ^ 2 * lensCurvatureParam design / F +
    2 * Dy * Real.sin φ / F - Dy ^ 2 * Real.cos φ ^ 2 / (F * d)
  have hu1 := tendsto_window_one_sub_delta1 design Dy d φ
  have hu2 := tendsto_window_one_sub_delta2 design Dy d φ
  set q := lensCurvatureParam design - Real.cos φ ^ 2 / d
  have heq : (fun F : ℝ ↦ windowWidth design F Dy d φ) =ᶠ[atTop] fun F ↦
      |(Dy * q - 2 * Real.sin φ) / (1 + Real.sqrt (1 - δ₁ F)) +
        (Dy * q + 2 * Real.sin φ) / (1 + Real.sqrt (1 - δ₂ F))| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hu1.eventually (eventually_gt_nhds zero_lt_one),
      hu2.eventually (eventually_gt_nhds zero_lt_one)] with F hF h1 h2
    exact windowWidth_eq_rationalized design hDy hF
      ((windowDisc1_eq_scaled design hF.ne' hDy.ne' d φ).symm ▸ mul_nonneg (sq_nonneg _) h1.le)
      ((windowDisc2_eq_scaled design hF.ne' hDy.ne' d φ).symm ▸ mul_nonneg (sq_nonneg _) h2.le)
  have hden1 : Tendsto (fun F : ℝ ↦ 1 + Real.sqrt (1 - δ₁ F)) atTop (𝓝 2) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).add hu1.sqrt
  have hden2 : Tendsto (fun F : ℝ ↦ 1 + Real.sqrt (1 - δ₂ F)) atTop (𝓝 2) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).add hu2.sqrt
  have hsum := (((tendsto_const_nhds (x := Dy * q - 2 * Real.sin φ)).div hden1 (by norm_num)).add
    ((tendsto_const_nhds (x := Dy * q + 2 * Real.sin φ)).div hden2 (by norm_num))).abs
  rw [show |(Dy * q - 2 * Real.sin φ) / 2 + (Dy * q + 2 * Real.sin φ) / 2| =
      windowWidthApprox design Dy d φ by
    rw [show (Dy * q - 2 * Real.sin φ) / 2 + (Dy * q + 2 * Real.sin φ) / 2 = Dy * q by ring,
      abs_mul, abs_of_pos hDy, windowWidthApprox_def]] at hsum
  exact hsum.congr' heq.symm

/-- Asymptotic convergence of the approximate Design 2 window width to Design 1 as `F₀ → ∞`. -/
theorem tendsto_windowWidthApprox_design2_atTop (Dy d φ : ℝ) :
    Tendsto (fun F₀ : ℝ ↦ windowWidthApprox (.design2 F₀) Dy d φ) atTop
      (𝓝 (windowWidthApprox .design1 Dy d φ)) := by
  simp_rw [windowWidthApprox_design2, windowWidthApprox_design1]
  have hsub : Tendsto (fun F₀ : ℝ ↦ |1 / F₀ - Real.cos φ ^ 2 / d|) atTop
      (𝓝 |0 - Real.cos φ ^ 2 / d|) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds).abs
  simpa using hsub.const_mul Dy

/-- Finite-focal-radius width discrepancy in Design 1 at `F = 5`, `D_y = 1`, `d = 7`, `φ = 0`. -/
theorem windowWidth_design1_ne_approx :
    windowWidth .design1 5 1 7 0 ≠ windowWidthApprox .design1 1 7 0 := by
  rw [windowWidth_def, windowLeftEdge_def, windowRightEdge_def, windowDisc1_def, windowDisc2_def,
    windowWidthApprox_design1, lensCurvatureParam_design1, Real.sin_zero, Real.cos_zero,
    show (5 / 1 : ℝ) ^ 2 - (5 * 0 - 2 * 5 * 0 / 1 - 5 * 1 ^ 2 / 7) = 180 / 7 by norm_num,
    show (5 / 1 : ℝ) ^ 2 - (5 * 0 + 2 * 5 * 0 / 1 - 5 * 1 ^ 2 / 7) = 180 / 7 by norm_num,
    show (1 : ℝ) * |1 ^ 2 / 7| = 1 / 7 by norm_num]
  have hgt : (5 : ℝ) < Real.sqrt (180 / 7) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [show |-(5 / 1 : ℝ) + Real.sqrt (180 / 7) - (5 / 1 - Real.sqrt (180 / 7))| =
    2 * Real.sqrt (180 / 7) - 10 by rw [abs_of_nonneg (by linarith)]; ring]; intro heq
  have hsq := congrArg (· ^ 2) (by linarith : 2 * Real.sqrt (180 / 7) = (71 / 7 : ℝ))
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Finite-focal-radius width discrepancy in Design 2 at `F = 5`, `F₀ = 15`, `D_y = 1`, `d = 50`,
`φ = 0`. -/
theorem windowWidth_design2_ne_approx :
    windowWidth (.design2 15) 5 1 50 0 ≠ windowWidthApprox (.design2 15) 1 50 0 := by
  rw [windowWidth_def, windowLeftEdge_def, windowRightEdge_def, windowDisc1_def, windowDisc2_def,
    windowWidthApprox_design2, lensCurvatureParam_design2, Real.sin_zero, Real.cos_zero,
    show (5 / 1 : ℝ) ^ 2 - (5 * (1 / 15) - 2 * 5 * 0 / 1 - 5 * 1 ^ 2 / 50) = 743 / 30 by norm_num,
    show (5 / 1 : ℝ) ^ 2 - (5 * (1 / 15) + 2 * 5 * 0 / 1 - 5 * 1 ^ 2 / 50) = 743 / 30 by norm_num,
    show (1 : ℝ) * |1 / 15 - 1 ^ 2 / 50| = 7 / 150 by norm_num]
  have hlt : Real.sqrt (743 / 30) < (5 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [show |-(5 / 1 : ℝ) + Real.sqrt (743 / 30) - (5 / 1 - Real.sqrt (743 / 30))| =
    10 - 2 * Real.sqrt (743 / 30) by rw [abs_of_nonpos (by linarith)]; ring]; intro heq
  have hsq := congrArg (· ^ 2) (by linarith : 2 * Real.sqrt (743 / 30) = (1493 / 150 : ℝ))
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Finite-focal-radius center discrepancy in Design 2 at `F = 5`, `F₀ = 15`, `D_y = 1`, `d = 50`,
`φ = π / 6`. -/
theorem windowCenter_design2_ne_sin :
    windowCenter (.design2 15) 5 1 50 (Real.pi / 6) ≠ windowCenterApprox (Real.pi / 6) := by
  have hcos : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
    rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [windowCenter_def, windowLeftEdge_def, windowRightEdge_def, windowDisc1_def, windowDisc2_def,
    windowCenterApprox_def, lensCurvatureParam_design2, Real.sin_pi_div_six, hcos,
    show (5 / 1 : ℝ) ^ 2 - (5 * (1 / 15) - 2 * 5 * (1 / 2) / 1 - 5 * (3 / 4) / 50) =
      3569 / 120 by norm_num,
    show (5 / 1 : ℝ) ^ 2 - (5 * (1 / 15) + 2 * 5 * (1 / 2) / 1 - 5 * (3 / 4) / 50) =
      2369 / 120 by norm_num]; intro heq
  have hsq1 := congrArg (· ^ 2)
    (by linarith : Real.sqrt (3569 / 120) = 1 + Real.sqrt (2369 / 120))
  rw [Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt (by norm_num)] at hsq1
  have hsq2 := congrArg (· ^ 2) (by linarith : Real.sqrt (2369 / 120) = (9 / 2 : ℝ))
  rw [Real.sq_sqrt (by norm_num)] at hsq2; norm_num at hsq2

/-- Physical domain-inhabitation witness showing that the uniqueness condition, positive
discriminants, and unique `Complex.erf` zeros hold simultaneously at `λ = 0.01`, `F = 5`,
`F₀ = 15`, `D_y = 1`, `d = 50`, `φ = π / 6`. -/
theorem window_uniqueness_cond_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 5 ∧ (50 : ℝ) ≠ 0 ∧ (15 : ℝ) ≠ 0 ∧
      5 * |lensCurvatureParam (.design2 15) - Real.cos (Real.pi / 6) ^ 2 / 50| + 1 <
        2 * 5 * (1 - |Real.sin (Real.pi / 6)|) / 1 ∧
      0 < windowDisc1 (.design2 15) 5 1 50 (Real.pi / 6) ∧
      0 < windowDisc2 (.design2 15) 5 1 50 (Real.pi / 6) ∧
      windowLeftEdge (.design2 15) 5 1 50 (Real.pi / 6) ∈ Set.Ioo (-1) 1 ∧
      windowRightEdge (.design2 15) 5 1 50 (Real.pi / 6) ∈ Set.Ioo (-1) 1 ∧
      (∃! v, v ∈ Set.Ioo (-1) 1 ∧
        Complex.erf (windowArg1 (alphaParamOfSin (.design2 15) (1 / 100) 5 v 50 (Real.pi / 6))
          (betaParamOfSin (1 / 100) v (Real.pi / 6)) 1) = 0) ∧
      (∃! v, v ∈ Set.Ioo (-1) 1 ∧
        Complex.erf (windowArg2 (alphaParamOfSin (.design2 15) (1 / 100) 5 v 50 (Real.pi / 6))
          (betaParamOfSin (1 / 100) v (Real.pi / 6)) 1) = 0) := by
  have hcos : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
    rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcond : 5 * |lensCurvatureParam (.design2 15) - Real.cos (Real.pi / 6) ^ 2 / 50| + 1 <
      2 * 5 * (1 - |Real.sin (Real.pi / 6)|) / 1 := by
    rw [lensCurvatureParam_design2, hcos, Real.sin_pi_div_six]; norm_num
  have hα : ∀ v ∈ Set.Ioo (-1) 1,
      alphaParamOfSin (.design2 15) (1 / 100) 5 v 50 (Real.pi / 6) ≠ 0 := fun v _ ↦
    (alphaParamOfSin_design2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcos]; norm_num) v).ne'
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcond,
    windowDisc1_pos_of_cond _ (by norm_num) (by norm_num) hcond,
    windowDisc2_pos_of_cond _ (by norm_num) (by norm_num) hcond,
    windowLeftEdge_mem_Ioo _ (by norm_num) (by norm_num) hcond,
    windowRightEdge_mem_Ioo _ (by norm_num) (by norm_num) hcond,
    existsUnique_erf_windowArg1_mem_Ioo _ (by norm_num) (by norm_num) (by norm_num) hα hcond,
    existsUnique_erf_windowArg2_mem_Ioo _ (by norm_num) (by norm_num) (by norm_num) hα hcond⟩

end Papers.arxiv_2012_11161

end
