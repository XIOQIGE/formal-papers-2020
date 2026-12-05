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

public import PaperLib.Analysis.PDE.AkhmedievFourier
public import Papers.arxiv_2011_11402.QualitativeRecurrence

/-!
# Large-`T` Initial-Time Asymptotics and Unperturbed Gap Parameters (`arXiv:2011.11402`, §4)

Formalization of the Section 4 large-$T$ ($\delta = e^{-\sigma T} \ll 1$) initial-time ($t = 0$)
Fourier coefficient asymptotics and unperturbed spectral gap parameters
$\alpha_{\mathrm{AB}}, \beta_{\mathrm{AB}}$ of the Akhmediev breather from P. G. Grinevich and
P. M. Santini, *"The linear and nonlinear instability of the Akhmediev breather"*
(`arXiv:2011.11402`), built over `PaperLib.Analysis.PDE.AkhmedievFourier` and
`Papers.arxiv_2011_11402.QualitativeRecurrence`. All results in this module are proved under the
standard Lean axioms.

## Main declarations

- **Exponentially small initial scale $\delta = e^{-\sigma T}$**: `abInitDelta`,
  `abInitDelta_pos`, `abInitDelta_lt_one`, `tendsto_abInitDelta_atTop`.
- **Zero-mode initial-time evaluation and $O(\delta^2)$ asymptotics**:
  `akhmedievFourierCoeff_zero_time_zero`, `akhmedievFourierCoeff_pi_div_three_zero_eq_zero`,
  `exists_norm_akhmedievFourierCoeff_zero_sub_le`,
  `eventually_akhmedievFourierCoeff_zero_ne_zero`.
- **Normalized initial Fourier modes $c_n = C_n(0) / C_0(0)$**: `abNormFourierCoeff`,
  `abNormFourierCoeff_zero`, `abModeLead`, `norm_cexp_two_I_mul_akhmedievFourierCoeff_sub_le`,
  `exists_norm_abNormFourierCoeff_one_sub_le`, `exists_norm_abNormFourierCoeff_neg_one_sub_le`.
- **Unperturbed gap parameters $\alpha_{\mathrm{AB}}, \beta_{\mathrm{AB}}$ and bridge bounds**:
  `abUnperturbedAlpha`, `abUnperturbedBeta`, `abAlphaLead`, `norm_abAlphaLead`,
  `abAlphaLead_ne_zero`, `norm_abGapAlpha_one_le`, `norm_abGapBeta_one_le`, `abGapAlpha_sub`,
  `abGapBeta_sub`, `abGapAlpha_mode_lead_eq`, `abGapBeta_mode_lead_eq_zero`,
  `exists_norm_abUnperturbedAlpha_sub_le`, `exists_norm_abUnperturbedBeta_le`.

## Source correspondence

- `akhm_instability_last_03Dec.tex`, lines 688–712: large-$T$ expansion in
  $\delta = e^{-\sigma T}$ for $C_0$, $c_n = C_n(0)/C_0(0)$ (at $t = 0$, where $e^{2 i t} = 1$),
  $c_{\pm 1}$, $\alpha_{\mathrm{AB}}$, and $\beta_{\mathrm{AB}}$, together with the exact $T = 0$
  value $C_0(\phi, X, 0; 0) = 2\cos\phi - 1$ vanishing at $\phi = \pi / 3$ ($L = 2\pi$).

## Formalization Notes

None in the scope of this module (`akhm_instability_last_03Dec.tex`, lines 688–712).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter Set PDE
open scoped Topology

/-! ### 1. Exponentially small initial-time scale `δ = exp (-σ T)` -/

/-- Exponentially small initial-time amplitude scale $\delta(\phi, T) = e^{-\sigma(\phi) T}$. -/
def abInitDelta (φ T : ℝ) : ℝ := Real.exp (-akhmedievGrowth φ * T)

lemma abInitDelta_def (φ T : ℝ) : abInitDelta φ T = Real.exp (-akhmedievGrowth φ * T) := by rfl

@[simp, grind =] lemma abInitDelta_zero (φ : ℝ) : abInitDelta φ 0 = 1 := by simp [abInitDelta_def]

@[simp, grind =] lemma abInitDelta_zero_angle (T : ℝ) : abInitDelta 0 T = 1 := by
  simp [abInitDelta_def]

/-- Strict positivity $0 < \delta(\phi, T)$ for all $\phi, T \in \mathbb{R}$. -/
theorem abInitDelta_pos (φ T : ℝ) : 0 < abInitDelta φ T := Real.exp_pos _

/-- Strict contractivity $\delta(\phi, T) < 1$ for $0 < \phi < \pi / 2$ and $T > 0$. -/
theorem abInitDelta_lt_one {φ T : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (hT : 0 < T) :
    abInitDelta φ T < 1 := by
  rw [abInitDelta_def, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (akhmedievGrowth_pos hφ₀ hφ₁)) hT

/-- Exponential decay $\delta(\phi, T) \to 0$ as $T \to +\infty$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_abInitDelta_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (abInitDelta φ) atTop (𝓝 0) := by
  rw [funext (abInitDelta_def φ)]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_neg_of_pos (akhmedievGrowth_pos hφ₀ hφ₁)))

/-! ### 2. Initial-time discriminant and zero-mode Fourier asymptotics -/

private lemma norm_cexp_I_mul_ofReal (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I r

private def abInitDisc (φ T : ℝ) : ℝ :=
  Real.sqrt ((1 + abInitDelta φ T ^ 2) ^ 2 - 4 * Real.sin φ ^ 2 * abInitDelta φ T ^ 2)

private lemma abInitDisc_sq_eq (φ T : ℝ) :
    (1 + abInitDelta φ T ^ 2) ^ 2 - 4 * Real.sin φ ^ 2 * abInitDelta φ T ^ 2 =
      (1 - abInitDelta φ T ^ 2) ^ 2 + 4 * Real.cos φ ^ 2 * abInitDelta φ T ^ 2 := by
  linear_combination -4 * abInitDelta φ T ^ 2 * Real.sin_sq_add_cos_sq φ

private lemma abInitDisc_pos {φ : ℝ} (hφ₁ : φ < Real.pi / 2) (hφ₀ : 0 < φ) (T : ℝ) :
    0 < abInitDisc φ T := by
  rw [abInitDisc, abInitDisc_sq_eq]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩
  have hδ : 0 < abInitDelta φ T := abInitDelta_pos φ T
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))

private lemma cosh_init_eq_delta (φ T : ℝ) :
    Real.cosh (akhmedievGrowth φ * (0 - T)) =
      (1 + abInitDelta φ T ^ 2) / (2 * abInitDelta φ T) := by
  have hδ : abInitDelta φ T ≠ 0 := (abInitDelta_pos φ T).ne'
  rw [zero_sub, mul_neg, Real.cosh_neg, Real.cosh_eq, Real.exp_neg,
    show Real.exp (akhmedievGrowth φ * T) = (abInitDelta φ T)⁻¹ by
      rw [abInitDelta_def, neg_mul, Real.exp_neg, inv_inv]]
  field_simp [hδ]

private lemma sinh_init_eq_delta (φ T : ℝ) :
    Real.sinh (akhmedievGrowth φ * (0 - T)) =
      -(1 - abInitDelta φ T ^ 2) / (2 * abInitDelta φ T) := by
  have hδ : abInitDelta φ T ≠ 0 := (abInitDelta_pos φ T).ne'
  rw [zero_sub, mul_neg, Real.sinh_neg, Real.sinh_eq, Real.exp_neg,
    show Real.exp (akhmedievGrowth φ * T) = (abInitDelta φ T)⁻¹ by
      rw [abInitDelta_def, neg_mul, Real.exp_neg, inv_inv]]
  field_simp [hδ]

private lemma sqrt_akhmedievFourierB_init {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (T : ℝ) :
    Real.sqrt (akhmedievFourierB φ T 0 ^ 2 - 1) =
      abInitDisc φ T / (2 * Real.sin φ * abInitDelta φ T) := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)
  have hδ : 0 < abInitDelta φ T := abInitDelta_pos φ T
  have hden : 0 < 2 * Real.sin φ * abInitDelta φ T := by positivity
  rw [akhmedievFourierB_def, cosh_init_eq_delta,
    show ((1 + abInitDelta φ T ^ 2) / (2 * abInitDelta φ T) / Real.sin φ) ^ 2 - 1 =
      ((1 + abInitDelta φ T ^ 2) ^ 2 - 4 * Real.sin φ ^ 2 * abInitDelta φ T ^ 2) /
        (2 * Real.sin φ * abInitDelta φ T) ^ 2 by
      field_simp [hsin.ne', hδ.ne']; ring,
    Real.sqrt_div (by rw [abInitDisc_sq_eq]; positivity), Real.sqrt_sq hden.le, abInitDisc]

private lemma trigResolventRatio_init {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (T : ℝ) :
    trigResolventRatio (akhmedievFourierB φ T 0) =
      2 * Real.sin φ * abInitDelta φ T / (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)
  have hδ : 0 < abInitDelta φ T := abInitDelta_pos φ T
  have hq : 0 < abInitDisc φ T := abInitDisc_pos hφ₁ hφ₀ T
  have hq_sq : abInitDisc φ T ^ 2 =
      (1 + abInitDelta φ T ^ 2) ^ 2 - 4 * Real.sin φ ^ 2 * abInitDelta φ T ^ 2 :=
    Real.sq_sqrt (by rw [abInitDisc_sq_eq]; positivity)
  rw [trigResolventRatio_def, sqrt_akhmedievFourierB_init hφ₀ hφ₁ T, akhmedievFourierB_def,
    cosh_init_eq_delta]
  field_simp [hsin.ne', hδ.ne',
    (by positivity : 2 * Real.sin φ * abInitDelta φ T ≠ 0),
    (by positivity : 1 + abInitDelta φ T ^ 2 + abInitDisc φ T ≠ 0)]
  linear_combination -hq_sq

private lemma fourierAB_div_sqrt_init {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (T : ℝ) :
    (akhmedievFourierA φ T 0 + akhmedievFourierB φ T 0) /
        (Real.sqrt (akhmedievFourierB φ T 0 ^ 2 - 1) : ℂ) =
      ((1 + Complex.exp (-2 * Complex.I * φ)) +
        (1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)) /
        (abInitDisc φ T : ℂ) := by
  have hsin : (Real.sin φ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)).ne'
  have hδ : (abInitDelta φ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abInitDelta_pos φ T).ne'
  have hq : (abInitDisc φ T : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abInitDisc_pos hφ₁ hφ₀ T).ne'
  have hep : Complex.exp (2 * Complex.I * φ) =
      (Real.cos (2 * φ) : ℂ) + Complex.I * (Real.sin (2 * φ) : ℂ) := by
    rw [show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]; ring
  have hem : Complex.exp (-2 * Complex.I * φ) =
      (Real.cos (2 * φ) : ℂ) - Complex.I * (Real.sin (2 * φ) : ℂ) := by
    rw [show -2 * Complex.I * (φ : ℂ) = ((-(2 * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [sqrt_akhmedievFourierB_init hφ₀ hφ₁ T, akhmedievFourierA_def, akhmedievFourierB_def,
    cosh_init_eq_delta, sinh_init_eq_delta, hep, hem]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hsin, hδ, hq]; ring

private lemma abInitDisc_bounds {φ T : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hδ : abInitDelta φ T ≤ 1 / 2) :
    3 / 4 ≤ abInitDisc φ T ∧ |abInitDisc φ T - 1| ≤ 3 * abInitDelta φ T ^ 2 := by
  have hδ₀ : 0 ≤ abInitDelta φ T := (abInitDelta_pos φ T).le
  have hδ2₀ : 0 ≤ abInitDelta φ T ^ 2 := sq_nonneg _
  have hδ2 : abInitDelta φ T ^ 2 ≤ 1 / 4 := by nlinarith
  have hq_pos : 0 < abInitDisc φ T := abInitDisc_pos hφ₁ hφ₀ T
  have hq_sq : abInitDisc φ T ^ 2 =
      (1 + abInitDelta φ T ^ 2) ^ 2 - 4 * Real.sin φ ^ 2 * abInitDelta φ T ^ 2 :=
    Real.sq_sqrt (by rw [abInitDisc_sq_eq]; positivity)
  have hlow : 3 / 4 ≤ abInitDisc φ T := by
    have h1 : (1 - abInitDelta φ T ^ 2) ^ 2 ≤ abInitDisc φ T ^ 2 := by
      rw [hq_sq, abInitDisc_sq_eq]
      linarith [sq_nonneg (2 * Real.cos φ * abInitDelta φ T)]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by linarith), Real.sqrt_sq hq_pos.le] at h2; linarith
  refine ⟨hlow, ?_⟩
  have hdiff : abInitDisc φ T - 1 =
      ((2 - 4 * Real.sin φ ^ 2 + abInitDelta φ T ^ 2) * abInitDelta φ T ^ 2) /
        (abInitDisc φ T + 1) := by
    field_simp [(by linarith : abInitDisc φ T + 1 ≠ 0)]; linear_combination hq_sq
  have habs_coeff : |2 - 4 * Real.sin φ ^ 2 + abInitDelta φ T ^ 2| ≤ 3 := by
    have hs1 : Real.sin φ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.sin φ)]
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg hδ2₀,
    abs_of_pos (by linarith : 0 < abInitDisc φ T + 1)]
  exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)).trans
    ((div_one _).le.trans (mul_le_mul_of_nonneg_right habs_coeff hδ2₀))

/-- Exact evaluation $C_0(\phi, X, 0; 0) = 2 \cos\phi - 1$ at $T = t = 0$ for
$0 < \phi < \pi / 2$. -/
theorem akhmedievFourierCoeff_zero_time_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X : ℝ) :
    akhmedievFourierCoeff φ X 0 0 0 = ((2 * Real.cos φ - 1 : ℝ) : ℂ) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩
  have hdisc0 : abInitDisc φ 0 = 2 * Real.cos φ := by
    rw [abInitDisc, abInitDisc_sq_eq, abInitDelta_zero, one_pow, sub_self,
      zero_pow two_ne_zero, zero_add, mul_one,
      show 4 * Real.cos φ ^ 2 = (2 * Real.cos φ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hexp_sum :
      (1 + Complex.exp (-2 * Complex.I * φ)) + (1 + Complex.exp (2 * Complex.I * φ)) =
        ((4 * Real.cos φ ^ 2 : ℝ) : ℂ) := by
    rw [show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -2 * Complex.I * (φ : ℂ) = ((-(2 * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_two_mul]; push_cast; ring
  rw [akhmedievFourierCoeff_zero, fourierAB_div_sqrt_init hφ₀ hφ₁ 0, abInitDelta_zero, one_pow,
    Complex.ofReal_one, mul_one, hexp_sum, hdisc0]
  have hc0 : (Real.cos φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  field_simp [hc0]; ring

/-- Sharpness witness: at $T = t = 0$ and $\phi = \pi / 3$ (the boundary $L = 2\pi$), the
zero-mode Fourier coefficient $C_0(\pi / 3, X, 0; 0)$ vanishes identically, obstructing
$C_0$-normalization without large-$T$ separation. -/
theorem akhmedievFourierCoeff_pi_div_three_zero_eq_zero (X : ℝ) :
    akhmedievFourierCoeff (Real.pi / 3) X 0 0 0 = 0 := by
  rw [akhmedievFourierCoeff_zero_time_zero (by positivity) (by linarith [Real.pi_pos]) X,
    Real.cos_pi_div_three]; norm_num

private lemma norm_one_add_cexp_two_I_le (φ : ℝ) :
    ‖1 + Complex.exp (2 * Complex.I * φ)‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,
    show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_cexp_I_mul_ofReal]; norm_num

private lemma norm_akhmedievFourierCoeff_zero_sub_le_of_delta_le {φ T : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hδ : abInitDelta φ T ≤ 1 / 2) (X : ℝ) :
    ‖akhmedievFourierCoeff φ X T 0 0 - Complex.exp (-2 * Complex.I * φ)‖ ≤
      11 * abInitDelta φ T ^ 2 := by
  obtain ⟨hq_low, hq_diff⟩ := abInitDisc_bounds hφ₀ hφ₁ hδ
  have hq_ne : (abInitDisc φ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [akhmedievFourierCoeff_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    fourierAB_div_sqrt_init hφ₀ hφ₁ T,
    show -1 + ((1 + Complex.exp (-2 * Complex.I * φ)) +
        (1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)) /
        (abInitDisc φ T : ℂ) - Complex.exp (-2 * Complex.I * φ) =
      ((1 + Complex.exp (-2 * Complex.I * φ)) * ((1 - abInitDisc φ T : ℝ) : ℂ) +
        (1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)) /
        (abInitDisc φ T : ℂ) by
      simp only [Complex.ofReal_sub, Complex.ofReal_one]; field_simp [hq_ne]; ring,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hb1 : ‖(1 + Complex.exp (-2 * Complex.I * φ)) * ((1 - abInitDisc φ T : ℝ) : ℂ)‖ ≤
      6 * abInitDelta φ T ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h2 : ‖1 + Complex.exp (-2 * Complex.I * φ)‖ ≤ 2 := by
      simpa [neg_mul] using norm_one_add_cexp_two_I_le (-φ)
    nlinarith [norm_nonneg (1 + Complex.exp (-2 * Complex.I * φ)),
      abs_nonneg (abInitDisc φ T - 1)]
  have hb2 : ‖(1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)‖ ≤
      2 * abInitDelta φ T ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (norm_one_add_cexp_two_I_le φ) (sq_nonneg _)
  have hnum : ‖(1 + Complex.exp (-2 * Complex.I * φ)) * ((1 - abInitDisc φ T : ℝ) : ℂ) +
      (1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)‖ ≤
      8 * abInitDelta φ T ^ 2 := (norm_add_le _ _).trans (by linarith)
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hq_low).trans
    (((div_le_div_iff_of_pos_right (by norm_num)).mpr hnum).trans
      (by nlinarith [sq_nonneg (abInitDelta φ T)]))

/-- Quantitative $O(\delta^2)$ asymptotic bound on $C_0(\phi, X, T; 0) - e^{-2 i \phi}$ as
$T \to +\infty$ for $0 < \phi < \pi / 2$. -/
theorem exists_norm_akhmedievFourierCoeff_zero_sub_le {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    ∃ K₀ > 0, ∀ᶠ T in atTop, ∀ X : ℝ,
      ‖akhmedievFourierCoeff φ X T 0 0 - Complex.exp (-2 * Complex.I * φ)‖ ≤
        K₀ * abInitDelta φ T ^ 2 :=
  ⟨11, by norm_num, ((tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 (1 / 2)
    (by norm_num)).mono fun _ hT X ↦
      norm_akhmedievFourierCoeff_zero_sub_le_of_delta_le hφ₀ hφ₁ hT.le X⟩

/-- Eventual nonvanishing of $C_0(\phi, X, T; 0)$ uniformly in $X$ as $T \to +\infty$ for
$0 < \phi < \pi / 2$. -/
theorem eventually_akhmedievFourierCoeff_zero_ne_zero {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    ∀ᶠ T in atTop, ∀ X : ℝ, akhmedievFourierCoeff φ X T 0 0 ≠ 0 := by
  filter_upwards [(tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 (1 / 5) (by norm_num)]
    with T hT X h0
  have hb := norm_akhmedievFourierCoeff_zero_sub_le_of_delta_le hφ₀ hφ₁
    (by linarith : abInitDelta φ T ≤ 1 / 2) X
  rw [h0, zero_sub, norm_neg,
    show -2 * Complex.I * (φ : ℂ) = ((-2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_cexp_I_mul_ofReal] at hb
  nlinarith [(abInitDelta_pos φ T).le]

/-! ### 3. Normalized initial Fourier modes `c_n = C_n(0) / C_0(0)` and `O(δ^3)` asymptotics -/

/-- Normalized initial-time Fourier coefficients $c_n(\phi, X, T) = C_n(0) / C_0(0)$. -/
def abNormFourierCoeff (φ X T : ℝ) (n : ℤ) : ℂ :=
  akhmedievFourierCoeff φ X T 0 n / akhmedievFourierCoeff φ X T 0 0

lemma abNormFourierCoeff_def (φ X T : ℝ) (n : ℤ) :
    abNormFourierCoeff φ X T n =
      akhmedievFourierCoeff φ X T 0 n / akhmedievFourierCoeff φ X T 0 0 := by rfl

/-- Unit zero-mode normalization $c_0(\phi, X, T) = 1$ whenever $C_0(\phi, X, T; 0) \neq 0$. -/
theorem abNormFourierCoeff_zero {φ X T : ℝ} (h0 : akhmedievFourierCoeff φ X T 0 0 ≠ 0) :
    abNormFourierCoeff φ X T 0 = 1 := div_self h0

/-- Leading-order initial mode amplitude
$\delta(\phi, T) e^{-i n k(\phi) X} \sin\phi (1 + e^{2 i \phi})$ for $n = \pm 1$. -/
def abModeLead (φ X T : ℝ) (n : ℤ) : ℂ :=
  (abInitDelta φ T : ℂ) * Complex.exp (-Complex.I * n * (akhmedievWavenumber φ * X)) *
    (Real.sin φ : ℂ) * (1 + Complex.exp (2 * Complex.I * φ))

lemma abModeLead_def (φ X T : ℝ) (n : ℤ) :
    abModeLead φ X T n =
      (abInitDelta φ T : ℂ) * Complex.exp (-Complex.I * n * (akhmedievWavenumber φ * X)) *
        (Real.sin φ : ℂ) * (1 + Complex.exp (2 * Complex.I * φ)) := by rfl

@[simp, grind =] lemma abModeLead_zero_angle (X T : ℝ) (n : ℤ) : abModeLead 0 X T n = 0 := by
  simp [abModeLead_def]

private lemma norm_abModeLead_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X T : ℝ)
    (n : ℤ) : ‖abModeLead φ X T n‖ ≤ 2 * abInitDelta φ T := by
  have hδ_pos : 0 < abInitDelta φ T := abInitDelta_pos φ T
  rw [abModeLead_def, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hδ_pos.le,
    show -Complex.I * (n : ℂ) * ((akhmedievWavenumber φ : ℂ) * X) =
      ((-n * (akhmedievWavenumber φ * X) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_cexp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)), mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [Real.sin_le_one φ, norm_one_add_cexp_two_I_le φ,
      Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith),
      norm_nonneg (1 + Complex.exp (2 * Complex.I * φ))]) hδ_pos.le

/-- Quantitative $O(\delta^3)$ approximation of the phase-rotated initial Fourier modes
$e^{2 i \phi} C_{\pm 1}(\phi, X, T; 0)$ by `abModeLead` whenever $\delta(\phi, T) \le 1 / 2$. -/
theorem norm_cexp_two_I_mul_akhmedievFourierCoeff_sub_le {φ T : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hδ : abInitDelta φ T ≤ 1 / 2) (X : ℝ) {n : ℤ}
    (hn : n = 1 ∨ n = -1) :
    ‖Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 n - abModeLead φ X T n‖ ≤
      24 * abInitDelta φ T ^ 3 := by
  have hn0 : n ≠ 0 := by rcases hn with rfl | rfl <;> decide
  have hnat : n.natAbs = 1 := by rcases hn with rfl | rfl <;> rfl
  obtain ⟨hq_low, hq_diff⟩ := abInitDisc_bounds hφ₀ hφ₁ hδ
  have hδ_pos : 0 < abInitDelta φ T := abInitDelta_pos φ T
  have hq_pos : 0 < abInitDisc φ T := by linarith
  have hden_pos : 0 < abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) := by
    positivity
  have h1e : Complex.exp (2 * Complex.I * φ) * (1 + Complex.exp (-2 * Complex.I * φ)) =
      1 + Complex.exp (2 * Complex.I * φ) := by
    rw [mul_add, mul_one, ← Complex.exp_add,
      show 2 * Complex.I * (φ : ℂ) + -2 * Complex.I * φ = 0 by ring, Complex.exp_zero, add_comm]
  rw [akhmedievFourierCoeff_of_ne_zero φ X T 0 hn0, Complex.ofReal_zero, mul_zero, zero_sub, hnat,
    pow_one, fourierAB_div_sqrt_init hφ₀ hφ₁ T, trigResolventRatio_init hφ₀ hφ₁ T]
  have hqc : (abInitDisc φ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hdenc : ((1 + abInitDelta φ T ^ 2 + abInitDisc φ T : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have halg : Complex.exp (2 * Complex.I * φ) *
        (Complex.exp (-(Complex.I * (n : ℂ) * ((akhmedievWavenumber φ : ℂ) * X))) *
          (((1 + Complex.exp (-2 * Complex.I * φ)) +
            (1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)) /
            (abInitDisc φ T : ℂ)) *
          ((2 * Real.sin φ * abInitDelta φ T /
            (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) : ℝ) : ℂ)) - abModeLead φ X T n =
      abModeLead φ X T n *
        ((2 * Complex.exp (2 * Complex.I * φ) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ) +
          ((2 - abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) : ℝ) : ℂ)) /
          ((abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) : ℝ) : ℂ)) := by
    have hnum_exp : Complex.exp (2 * Complex.I * φ) *
        (((1 + Complex.exp (-2 * Complex.I * φ)) +
          (1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)) /
          (abInitDisc φ T : ℂ)) =
        (1 + Complex.exp (2 * Complex.I * φ)) *
          ((1 + Complex.exp (2 * Complex.I * φ) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)) /
            (abInitDisc φ T : ℂ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination (abInitDisc φ T : ℂ)⁻¹ * h1e
    rw [abModeLead_def, show Complex.exp (2 * Complex.I * φ) *
        (Complex.exp (-(Complex.I * (n : ℂ) * ((akhmedievWavenumber φ : ℂ) * X))) *
          (((1 + Complex.exp (-2 * Complex.I * φ)) +
            (1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)) /
            (abInitDisc φ T : ℂ)) *
          ((2 * Real.sin φ * abInitDelta φ T /
            (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * n * (akhmedievWavenumber φ * X)) *
        (Complex.exp (2 * Complex.I * φ) *
          (((1 + Complex.exp (-2 * Complex.I * φ)) +
            (1 + Complex.exp (2 * Complex.I * φ)) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ)) /
            (abInitDisc φ T : ℂ))) *
        ((2 * Real.sin φ * abInitDelta φ T /
          (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) : ℝ) : ℂ) by
      rw [show -Complex.I * (n : ℂ) * ((akhmedievWavenumber φ : ℂ) * X) =
        -(Complex.I * (n : ℂ) * ((akhmedievWavenumber φ : ℂ) * X)) by ring]; ring,
      hnum_exp, Complex.ofReal_div (2 * Real.sin φ * abInitDelta φ T), Complex.ofReal_sub,
      Complex.ofReal_ofNat, Complex.ofReal_mul (abInitDisc φ T),
      Complex.ofReal_mul (2 * Real.sin φ), Complex.ofReal_mul 2, Complex.ofReal_ofNat]
    field_simp [hqc, hdenc]; ring
  rw [halg, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hq_up : abInitDisc φ T ≤ 7 / 4 := by have := abs_le.mp hq_diff; nlinarith [hδ]
  have hreal_rem : |2 - abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T)| ≤
      13 * abInitDelta φ T ^ 2 := by
    rw [show 2 - abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) =
      -(abInitDisc φ T + 2) * (abInitDisc φ T - 1) - abInitDisc φ T * abInitDelta φ T ^ 2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < abInitDisc φ T + 2), abs_mul,
      abs_of_pos hq_pos, abs_of_nonneg (sq_nonneg (abInitDelta φ T))]
    nlinarith [abs_nonneg (abInitDisc φ T - 1)]
  have hnum_le : ‖2 * Complex.exp (2 * Complex.I * φ) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ) +
      ((2 - abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) : ℝ) : ℂ)‖ ≤
      15 * abInitDelta φ T ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat,
      show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_cexp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Complex.norm_real, Real.norm_eq_abs]; linarith
  have hquot_le : ‖2 * Complex.exp (2 * Complex.I * φ) * ((abInitDelta φ T ^ 2 : ℝ) : ℂ) +
        ((2 - abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) : ℝ) : ℂ)‖ /
      (abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T)) ≤
      12 * abInitDelta φ T ^ 2 := by
    have hden_low : 21 / 16 ≤ abInitDisc φ T * (1 + abInitDelta φ T ^ 2 + abInitDisc φ T) := by
      nlinarith [sq_nonneg (abInitDelta φ T), hq_low]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_low).trans
      (((div_le_div_iff_of_pos_right (by norm_num)).mpr hnum_le).trans
        (by nlinarith [sq_nonneg (abInitDelta φ T)]))
  exact (mul_le_mul (norm_abModeLead_le hφ₀ hφ₁ X T n) hquot_le (by positivity)
    (by positivity)).trans_eq (by ring)

private lemma norm_abNormFourierCoeff_sub_lead_le {φ T : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hδ : abInitDelta φ T ≤ 1 / 5) (X : ℝ) {n : ℤ}
    (hn : n = 1 ∨ n = -1) :
    ‖abNormFourierCoeff φ X T n - abModeLead φ X T n‖ ≤ 92 * abInitDelta φ T ^ 3 := by
  have hδ_pos : 0 < abInitDelta φ T := abInitDelta_pos φ T
  have hδ_half : abInitDelta φ T ≤ 1 / 2 := by linarith
  let Z₀ := Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 0
  let M := Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 n
  have hZ₀_sub : ‖Z₀ - 1‖ ≤ 11 * abInitDelta φ T ^ 2 := by
    have heq : Z₀ - 1 = Complex.exp (2 * Complex.I * φ) *
        (akhmedievFourierCoeff φ X T 0 0 - Complex.exp (-2 * Complex.I * φ)) := by
      dsimp only [Z₀]
      rw [mul_sub, ← Complex.exp_add,
        show 2 * Complex.I * (φ : ℂ) + -2 * Complex.I * φ = 0 by ring, Complex.exp_zero]
    rw [heq, norm_mul,
      show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_cexp_I_mul_ofReal, one_mul]
    exact norm_akhmedievFourierCoeff_zero_sub_le_of_delta_le hφ₀ hφ₁ hδ_half X
  have hZ₀_low : 1 / 2 ≤ ‖Z₀‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - Z₀)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h1; nlinarith
  have hZ₀_ne : Z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm_eq : abNormFourierCoeff φ X T n = M / Z₀ := by
    rw [abNormFourierCoeff_def]; exact (mul_div_mul_left _ _ (Complex.exp_ne_zero _)).symm
  rw [hnorm_eq, show M / Z₀ - abModeLead φ X T n =
      ((M - abModeLead φ X T n) - abModeLead φ X T n * (Z₀ - 1)) / Z₀ by
    field_simp [hZ₀_ne]; ring, norm_div]
  have hnum : ‖(M - abModeLead φ X T n) - abModeLead φ X T n * (Z₀ - 1)‖ ≤
      46 * abInitDelta φ T ^ 3 := by
    refine (norm_sub_le _ _).trans ?_
    have hM := norm_cexp_two_I_mul_akhmedievFourierCoeff_sub_le hφ₀ hφ₁ hδ_half X hn
    rw [norm_mul]
    have hLZ : ‖abModeLead φ X T n‖ * ‖Z₀ - 1‖ ≤ 22 * abInitDelta φ T ^ 3 :=
      (mul_le_mul (norm_abModeLead_le hφ₀ hφ₁ X T n) hZ₀_sub (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    linarith
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hZ₀_low).trans
    (((div_le_div_iff_of_pos_right (by norm_num)).mpr hnum).trans_eq (by ring))

/-- Quantitative $O(\delta^3)$ asymptotic formula for the normalized mode $c_1(\phi, X, T)$ at
$t = 0$ as $T \to +\infty$ for $0 < \phi < \pi / 2$. -/
theorem exists_norm_abNormFourierCoeff_one_sub_le {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    ∃ K₁ > 0, ∀ᶠ T in atTop, ∀ X : ℝ,
      ‖abNormFourierCoeff φ X T 1 -
          (abInitDelta φ T : ℂ) * Complex.exp (-Complex.I * (akhmedievWavenumber φ * X)) *
            (Real.sin φ : ℂ) * (1 + Complex.exp (2 * Complex.I * φ))‖ ≤
        K₁ * abInitDelta φ T ^ 3 :=
  ⟨92, by norm_num, ((tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 (1 / 5)
    (by norm_num)).mono fun _ hT X ↦ by
      simpa [abModeLead_def] using
        norm_abNormFourierCoeff_sub_lead_le hφ₀ hφ₁ hT.le X (Or.inl rfl)⟩

/-- Quantitative $O(\delta^3)$ asymptotic formula for the normalized mode $c_{-1}(\phi, X, T)$ at
$t = 0$ as $T \to +\infty$ for $0 < \phi < \pi / 2$. -/
theorem exists_norm_abNormFourierCoeff_neg_one_sub_le {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    ∃ K₁ > 0, ∀ᶠ T in atTop, ∀ X : ℝ,
      ‖abNormFourierCoeff φ X T (-1) -
          (abInitDelta φ T : ℂ) * Complex.exp (Complex.I * (akhmedievWavenumber φ * X)) *
            (Real.sin φ : ℂ) * (1 + Complex.exp (2 * Complex.I * φ))‖ ≤
        K₁ * abInitDelta φ T ^ 3 :=
  ⟨92, by norm_num, ((tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 (1 / 5)
    (by norm_num)).mono fun _ hT X ↦ by
      simpa [abModeLead_def, neg_mul] using
        norm_abNormFourierCoeff_sub_lead_le hφ₀ hφ₁ hT.le X (Or.inr rfl)⟩

/-! ### 4. Unperturbed AB spectral gap parameters and cancellation asymptotics -/

/-- Unperturbed Akhmediev breather $\alpha$-gap parameter $\alpha_{\mathrm{AB}}(\phi, X, T)$ from
the normalized initial modes $c_{\pm 1}$. -/
def abUnperturbedAlpha (φ X T : ℝ) : ℂ :=
  abGapAlpha φ 1 (abNormFourierCoeff φ X T 1) (abNormFourierCoeff φ X T (-1))

lemma abUnperturbedAlpha_def (φ X T : ℝ) :
    abUnperturbedAlpha φ X T =
      abGapAlpha φ 1 (abNormFourierCoeff φ X T 1) (abNormFourierCoeff φ X T (-1)) := by rfl

/-- Unperturbed Akhmediev breather $\beta$-gap parameter $\beta_{\mathrm{AB}}(\phi, X, T)$ from
the normalized initial modes $c_{\pm 1}$. -/
def abUnperturbedBeta (φ X T : ℝ) : ℂ :=
  abGapBeta φ 1 (abNormFourierCoeff φ X T 1) (abNormFourierCoeff φ X T (-1))

lemma abUnperturbedBeta_def (φ X T : ℝ) :
    abUnperturbedBeta φ X T =
      abGapBeta φ 1 (abNormFourierCoeff φ X T 1) (abNormFourierCoeff φ X T (-1)) := by rfl

/-- Leading-order initial Akhmediev $\alpha$-gap parameter
$-2 i \delta e^{i k(\phi) X} \sin^2(2\phi)$. -/
def abAlphaLead (φ X T : ℝ) : ℂ :=
  -2 * Complex.I * (abInitDelta φ T : ℂ) * Complex.exp (Complex.I * (akhmedievWavenumber φ * X)) *
    ((Real.sin (2 * φ) ^ 2 : ℝ) : ℂ)

lemma abAlphaLead_def (φ X T : ℝ) :
    abAlphaLead φ X T = -2 * Complex.I * (abInitDelta φ T : ℂ) *
      Complex.exp (Complex.I * (akhmedievWavenumber φ * X)) *
      ((Real.sin (2 * φ) ^ 2 : ℝ) : ℂ) := by
  rfl

@[simp, grind =] lemma abAlphaLead_zero_angle (X T : ℝ) : abAlphaLead 0 X T = 0 := by
  simp [abAlphaLead_def]

/-- Exact modulus formula $\|\alpha_{\mathrm{lead}}(\phi, X, T)\| = 2 \delta \sin^2(2\phi)$. -/
theorem norm_abAlphaLead (φ X T : ℝ) :
    ‖abAlphaLead φ X T‖ = 2 * abInitDelta φ T * Real.sin (2 * φ) ^ 2 := by
  rw [abAlphaLead_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (abInitDelta_pos φ T).le,
    show Complex.I * ((akhmedievWavenumber φ : ℂ) * X) =
      ((akhmedievWavenumber φ * X : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_cexp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

/-- Nonvanishing of `abAlphaLead` for $0 < \phi < \pi / 2$. -/
theorem abAlphaLead_ne_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X T : ℝ) :
    abAlphaLead φ X T ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_abAlphaLead]
  have hsin : 0 < Real.sin (2 * φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hδ : 0 < abInitDelta φ T := abInitDelta_pos φ T
  positivity

/-- Triangle bound $\| \alpha_1(\phi; a, b) \| \le \|a\| + \|b\|$ on unit-parameter
`abGapAlpha`. -/
theorem norm_abGapAlpha_one_le (φ : ℝ) (a b : ℂ) : ‖abGapAlpha φ 1 a b‖ ≤ ‖a‖ + ‖b‖ := by
  rw [abGapAlpha_one_eps]; refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj,
    show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
    norm_cexp_I_mul_ofReal, norm_cexp_I_mul_ofReal, one_mul, one_mul]

/-- Triangle bound $\| \beta_1(\phi; a, b) \| \le \|a\| + \|b\|$ on unit-parameter
`abGapBeta`. -/
theorem norm_abGapBeta_one_le (φ : ℝ) (a b : ℂ) : ‖abGapBeta φ 1 a b‖ ≤ ‖a‖ + ‖b‖ := by
  rw [abGapBeta_one_eps]; refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj,
    show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
    norm_cexp_I_mul_ofReal, norm_cexp_I_mul_ofReal, one_mul, one_mul, add_comm]

/-- Difference linearity of `abGapAlpha` in `(a, b)`. -/
theorem abGapAlpha_sub (φ ε : ℝ) (a₁ b₁ a₂ b₂ : ℂ) :
    abGapAlpha φ ε a₁ b₁ - abGapAlpha φ ε a₂ b₂ = abGapAlpha φ ε (a₁ - a₂) (b₁ - b₂) := by
  rw [abGapAlpha_def, abGapAlpha_def, abGapAlpha_def, map_sub]; ring

/-- Difference linearity of `abGapBeta` in `(a, b)`. -/
theorem abGapBeta_sub (φ ε : ℝ) (a₁ b₁ a₂ b₂ : ℂ) :
    abGapBeta φ ε a₁ b₁ - abGapBeta φ ε a₂ b₂ = abGapBeta φ ε (a₁ - a₂) (b₁ - b₂) := by
  rw [abGapBeta_def, abGapBeta_def, abGapBeta_def, map_sub]; ring

private lemma one_add_cexp_two_I_eq (φ : ℝ) :
    1 + Complex.exp (2 * Complex.I * φ) = 2 * (Real.cos φ : ℂ) * Complex.exp (Complex.I * φ) := by
  rw [show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_two_mul, Real.sin_two_mul]
  push_cast; ring

/-- Exact leading-order evaluation of `abGapAlpha` on the initial mode leads `abModeLead` at
$n = \pm 1$. -/
theorem abGapAlpha_mode_lead_eq (φ X T : ℝ) :
    abGapAlpha φ 1 (abModeLead φ X T 1) (abModeLead φ X T (-1)) = abAlphaLead φ X T := by
  have hconj_kx : starRingEnd ℂ (Complex.exp (-Complex.I * (akhmedievWavenumber φ * X))) =
      Complex.exp (Complex.I * (akhmedievWavenumber φ * X)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hconj_φ : starRingEnd ℂ (Complex.exp (Complex.I * φ)) = Complex.exp (-Complex.I * φ) := by
    rw [← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hsub : Complex.exp (-Complex.I * φ) * Complex.exp (-Complex.I * φ) -
      Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * φ) =
      -2 * Complex.I * (Real.sin (2 * φ) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.exp_add,
      show -Complex.I * (φ : ℂ) + -Complex.I * φ = ((-(2 * φ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * (φ : ℂ) + Complex.I * φ = ((2 * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [abModeLead_def, abModeLead_def, Int.cast_one, Int.cast_neg, Int.cast_one, mul_one, mul_neg,
    mul_one, neg_neg, one_add_cexp_two_I_eq, abGapAlpha_one_eps, abAlphaLead_def]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, hconj_kx, hconj_φ]
  rw [show ((Real.sin (2 * φ) ^ 2 : ℝ) : ℂ) =
      2 * (Real.sin φ : ℂ) * (Real.cos φ : ℂ) * (Real.sin (2 * φ) : ℂ) by
    have hsq : Real.sin (2 * φ) ^ 2 = 2 * Real.sin φ * Real.cos φ * Real.sin (2 * φ) := by
      rw [sq]; nth_rw 1 [Real.sin_two_mul]
    rw [hsq]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]]
  linear_combination 2 * (abInitDelta φ T : ℂ) * (Real.sin φ : ℂ) * (Real.cos φ : ℂ) *
    Complex.exp (Complex.I * (akhmedievWavenumber φ * X)) * hsub

/-- Exact leading-order cancellation of `abGapBeta` on the initial mode leads `abModeLead` at
$n = \pm 1$. -/
theorem abGapBeta_mode_lead_eq_zero (φ X T : ℝ) :
    abGapBeta φ 1 (abModeLead φ X T 1) (abModeLead φ X T (-1)) = 0 := by
  have hconj_kx : starRingEnd ℂ (Complex.exp (Complex.I * (akhmedievWavenumber φ * X))) =
      Complex.exp (-Complex.I * (akhmedievWavenumber φ * X)) := by
    rw [← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hconj_φ : starRingEnd ℂ (Complex.exp (Complex.I * φ)) = Complex.exp (-Complex.I * φ) := by
    rw [← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [abModeLead_def, abModeLead_def, Int.cast_one, Int.cast_neg, Int.cast_one, mul_one, mul_neg,
    mul_one, neg_neg, one_add_cexp_two_I_eq, abGapBeta_one_eps]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, hconj_kx, hconj_φ]; ring

/-- Quantitative $O(\delta^3)$ asymptotic approximation of $\alpha_{\mathrm{AB}}(\phi, X, T)$ by
$-2 i \delta e^{i k(\phi) X} \sin^2(2\phi)$ as $T \to +\infty$ for $0 < \phi < \pi / 2$. -/
theorem exists_norm_abUnperturbedAlpha_sub_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ∃ K > 0, ∀ᶠ T in atTop, ∀ X : ℝ,
      ‖abUnperturbedAlpha φ X T - abAlphaLead φ X T‖ ≤ K * abInitDelta φ T ^ 3 := by
  refine ⟨184, by norm_num, ?_⟩
  filter_upwards [(tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 (1 / 5) (by norm_num)]
    with T hT X
  rw [abUnperturbedAlpha_def, ← abGapAlpha_mode_lead_eq φ X T, abGapAlpha_sub]
  exact (norm_abGapAlpha_one_le _ _ _).trans (by
    linarith [norm_abNormFourierCoeff_sub_lead_le hφ₀ hφ₁ hT.le X (Or.inl rfl),
      norm_abNormFourierCoeff_sub_lead_le hφ₀ hφ₁ hT.le X (Or.inr rfl)])

/-- Quantitative $O(\delta^3)$ cancellation bound on $\beta_{\mathrm{AB}}(\phi, X, T)$ as
$T \to +\infty$ for $0 < \phi < \pi / 2$. -/
theorem exists_norm_abUnperturbedBeta_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ∃ K > 0, ∀ᶠ T in atTop, ∀ X : ℝ,
      ‖abUnperturbedBeta φ X T‖ ≤ K * abInitDelta φ T ^ 3 := by
  refine ⟨184, by norm_num, ?_⟩
  filter_upwards [(tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 (1 / 5) (by norm_num)]
    with T hT X
  rw [abUnperturbedBeta_def, ← sub_zero (abGapBeta φ 1 _ _), ← abGapBeta_mode_lead_eq_zero φ X T,
    abGapBeta_sub]
  exact (norm_abGapBeta_one_le _ _ _).trans (by
    linarith [norm_abNormFourierCoeff_sub_lead_le hφ₀ hφ₁ hT.le X (Or.inl rfl),
      norm_abNormFourierCoeff_sub_lead_le hφ₀ hφ₁ hT.le X (Or.inr rfl)])

end Papers.arxiv_2011_11402
