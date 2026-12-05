module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fourier Convention, Admissible Test Functions, and the Triangular Test Function

Formalization of the Fourier transform convention, rescaling $\varphi_t(\ell) = t\varphi(t\ell)$,
admissible test-function class $\mathcal{T}$, monotone majorant $F_\varphi$ (including Footnote 1
positivity), and the triangular test function $\psi$ from Sections 2--3 of `arXiv:2002.02911v2`.

## Main declarations

- `Papers.arxiv_2002_02911.fourierWave`, `Papers.arxiv_2002_02911.fourierWaveReal`,
  `Papers.arxiv_2002_02911.rescaleTestFun`,
  `Papers.arxiv_2002_02911.fourierWaveReal_rescaleTestFun`
- `Papers.arxiv_2002_02911.testMajorant`, `Papers.arxiv_2002_02911.testMajorant_antitone`,
  `Papers.arxiv_2002_02911.tendsto_testMajorant_atTop_zero`,
  `Papers.arxiv_2002_02911.IsAdmissibleTestFun`,
  `Papers.arxiv_2002_02911.IsAdmissibleTestFun.testMajorant_pos`,
  `Papers.arxiv_2002_02911.IsAdmissibleTestFun.rescale`
- `Papers.arxiv_2002_02911.triTestFun`, `Papers.arxiv_2002_02911.fourierWaveReal_triTestFun`,
  `Papers.arxiv_2002_02911.isAdmissibleTestFun_triTestFun`

## Source correspondence

- `main.tex`: lines 194, 201--210, 221, 267--275, 344 (Footnote 1).

## Formalization Notes

None.
-/

public section

open scoped ContDiff FourierTransform Real Topology Interval
open MeasureTheory Filter Set

namespace Papers.arxiv_2002_02911

/-! ### 1. Paper's Fourier Transform and Test-Function Rescaling -/

section FourierAndRescale

/-- The paper's Fourier transform $\hat{f}(k) = \int_{-\infty}^{+\infty} e^{i k \ell}
f(\ell)\,d\ell$. -/
noncomputable def fourierWave (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ ℓ : ℝ, Complex.exp (Complex.I * ℓ * k) • f ℓ

/-- Definitional unfolding of `fourierWave`. -/
theorem fourierWave_def (f : ℝ → ℂ) (k : ℝ) :
    fourierWave f k = ∫ ℓ : ℝ, Complex.exp (Complex.I * ℓ * k) • f ℓ := by rfl

/-- The paper's Fourier transform evaluated on a real-valued function $\varphi$. -/
noncomputable def fourierWaveReal (φ : ℝ → ℝ) (k : ℝ) : ℂ :=
  fourierWave (fun ℓ ↦ (φ ℓ : ℂ)) k

/-- Definitional unfolding of `fourierWaveReal`. -/
theorem fourierWaveReal_def (φ : ℝ → ℝ) (k : ℝ) :
    fourierWaveReal φ k = fourierWave (fun ℓ ↦ (φ ℓ : ℂ)) k := by rfl

/-- `fourierWave f k` equals Mathlib's `𝓕 f (-(k / (2 * π)))`. -/
theorem fourierWave_eq_fourierIntegral (f : ℝ → ℂ) (k : ℝ) :
    fourierWave f k = 𝓕 f (-(k / (2 * Real.pi))) := by
  rw [fourierWave_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun ℓ ↦ ?_)
  simp only [smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 2; push_cast; field_simp

/-- The integrand of `fourierWave f k` is integrable iff `f` is integrable. -/
theorem fourierWave_convergent_iff (f : ℝ → ℂ) (k : ℝ) :
    Integrable (fun ℓ : ℝ ↦ Complex.exp (Complex.I * ℓ * k) • f ℓ) ↔ Integrable f := by
  have hconv := Real.fourierIntegral_convergent_iff (μ := volume) (V := ℝ) (E := ℂ)
    (f := f) (-(k / (2 * Real.pi)))
  refine (integrable_congr (.of_forall fun ℓ ↦ ?_)).trans hconv
  simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 2; push_cast; field_simp

/-- Uniform $L^\infty$ bound `‖fourierWave f k‖ ≤ ∫ ℓ, ‖f ℓ‖`. -/
theorem norm_fourierWave_le_integral_norm (f : ℝ → ℂ) (k : ℝ) :
    ‖fourierWave f k‖ ≤ ∫ ℓ : ℝ, ‖f ℓ‖ := by
  rw [fourierWave_eq_fourierIntegral]
  exact Real.norm_fourier_le_integral_norm f (-(k / (2 * Real.pi)))

/-- For real $\varphi$, `fourierWaveReal φ (-k)` is the conjugate of `fourierWaveReal φ k`. -/
theorem fourierWaveReal_neg (φ : ℝ → ℝ) (k : ℝ) :
    fourierWaveReal φ (-k) = starRingEnd ℂ (fourierWaveReal φ k) := by
  rw [fourierWaveReal_def, fourierWaveReal_def, fourierWave_def, fourierWave_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun ℓ ↦ ?_)
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2; push_cast; ring

/-- For real $\varphi$,
$\hat{\varphi}(k) + \hat{\varphi}(-k) = 2\,\mathrm{Re}\,\hat{\varphi}(k)$. -/
theorem fourierWaveReal_add_neg_eq_two_mul_re (φ : ℝ → ℝ) (k : ℝ) :
    fourierWaveReal φ k + fourierWaveReal φ (-k) = 2 * ((fourierWaveReal φ k).re : ℂ) := by
  rw [fourierWaveReal_neg, Complex.add_conj]; push_cast; rfl

/-- At zero frequency, `fourierWaveReal φ 0` equals $\int_\mathbb{R} \varphi$. -/
theorem fourierWaveReal_zero (φ : ℝ → ℝ) :
    fourierWaveReal φ 0 = ((∫ ℓ : ℝ, φ ℓ : ℝ) : ℂ) := by
  rw [fourierWaveReal_def, fourierWave_def]; simp [smul_eq_mul, integral_complex_ofReal]

/-- For integrable $\varphi : \mathbb{R} \to \mathbb{R}$,
$\mathrm{Re}\,\hat{\varphi}(k) = \int_\mathbb{R} \cos(\ell k)\,\varphi(\ell)\,d\ell$. -/
theorem re_fourierWaveReal_eq_integral {φ : ℝ → ℝ} (hφ : Integrable φ) (k : ℝ) :
    (fourierWaveReal φ k).re = ∫ ℓ : ℝ, Real.cos (ℓ * k) * φ ℓ := by
  rw [fourierWaveReal_def, fourierWave_def]
  have hint := (fourierWave_convergent_iff (fun ℓ ↦ (φ ℓ : ℂ)) k).2 hφ.ofReal
  rw [← RCLike.re_eq_complex_re, ← integral_re hint]
  refine integral_congr_ae (.of_forall fun ℓ ↦ ?_); dsimp only
  have harg : Complex.I * (ℓ : ℂ) * (k : ℂ) = (((ℓ * k : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [smul_eq_mul, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]

/-- The $L^1$-normalized rescaling $\varphi_t(\ell) := t\varphi(t\ell)$ (`main.tex` line 221). -/
noncomputable def rescaleTestFun (t : ℝ) (φ : ℝ → ℝ) (ℓ : ℝ) : ℝ := t * φ (t * ℓ)

/-- Definitional unfolding of `rescaleTestFun`. -/
theorem rescaleTestFun_def (t : ℝ) (φ : ℝ → ℝ) (ℓ : ℝ) :
    rescaleTestFun t φ ℓ = t * φ (t * ℓ) := by rfl

/-- Rescaling $\varphi$ by $t > 0$ gives $\widehat{\varphi_t}(k) = \hat{\varphi}(k/t)$. -/
theorem fourierWaveReal_rescaleTestFun {t : ℝ} (ht : 0 < t) (φ : ℝ → ℝ) (k : ℝ) :
    fourierWaveReal (rescaleTestFun t φ) k = fourierWaveReal φ (k / t) := by
  rw [fourierWaveReal_def, fourierWaveReal_def, fourierWave_def, fourierWave_def]
  have h : (fun ℓ : ℝ ↦ Complex.exp (Complex.I * ℓ * k) • (rescaleTestFun t φ ℓ : ℂ)) =
      fun ℓ : ℝ ↦ (t : ℝ) •
        (Complex.exp (Complex.I * ((t * ℓ : ℝ) : ℂ) * ((k : ℂ) / (t : ℂ))) •
          (φ (t * ℓ) : ℂ)) := by
    ext ℓ; simp only [rescaleTestFun_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hexp : Complex.I * (ℓ : ℂ) * (k : ℂ) =
        Complex.I * ((t : ℂ) * (ℓ : ℂ)) * ((k : ℂ) / (t : ℂ)) := by field_simp [ht0]
    rw [hexp, ← Complex.ofReal_mul]; ring
  rw [h, integral_smul, Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (Complex.I * u * ((k : ℂ) / (t : ℂ))) • (φ u : ℂ)) t,
    abs_of_pos (inv_pos.mpr ht), Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul, Complex.ofReal_div]

end FourierAndRescale

/-! ### 2. Admissible Test-Function Class $\mathcal{T}$ and Monotone Majorant $F_\varphi$ -/

section AdmissibleTestFun

/-- Smallest non-increasing majorant
$F_\varphi(k) := \sup_{y \ge k} |\mathrm{Re}\,\hat{\varphi}(y)|$ (`main.tex` line 206). -/
noncomputable def testMajorant (φ : ℝ → ℝ) (k : ℝ) : ℝ :=
  sSup ((fun y : ℝ ↦ |(fourierWaveReal φ y).re|) '' Set.Ici k)

/-- Definitional unfolding of `testMajorant`. -/
theorem testMajorant_def (φ : ℝ → ℝ) (k : ℝ) :
    testMajorant φ k = sSup ((fun y : ℝ ↦ |(fourierWaveReal φ y).re|) '' Set.Ici k) := by rfl

/-- `testMajorant φ k` is nonnegative. -/
theorem testMajorant_nonneg (φ : ℝ → ℝ) (k : ℝ) : 0 ≤ testMajorant φ k :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Upper bound on `testMajorant φ k` from a uniform bound on `[k, ∞)`. -/
theorem testMajorant_le_of_forall_ge {φ : ℝ → ℝ} {k C : ℝ}
    (hC : ∀ y : ℝ, k ≤ y → |(fourierWaveReal φ y).re| ≤ C) : testMajorant φ k ≤ C := by
  refine csSup_le ⟨|(fourierWaveReal φ k).re|, ⟨k, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩; exact hC y hy

/-- Rescaling $\varphi$ by $t > 0$ gives $F_{\varphi_t}(k) = F_\varphi(k / t)$. -/
theorem testMajorant_rescaleTestFun {t : ℝ} (ht : 0 < t) (φ : ℝ → ℝ) (k : ℝ) :
    testMajorant (rescaleTestFun t φ) k = testMajorant φ (k / t) := by
  rw [testMajorant_def, testMajorant_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y / t, div_le_div_of_nonneg_right hy ht.le, by rw [fourierWaveReal_rescaleTestFun ht]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨t * u, (div_le_iff₀' ht).mp hu, by
      rw [fourierWaveReal_rescaleTestFun ht, mul_div_cancel_left₀ u ht.ne']⟩

private theorem bddAbove_abs_re_fourierWaveReal (φ : ℝ → ℝ) (k : ℝ) :
    BddAbove ((fun y : ℝ ↦ |(fourierWaveReal φ y).re|) '' Set.Ici k) := by
  refine ⟨∫ ℓ : ℝ, |φ ℓ|, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  refine (Complex.abs_re_le_norm _).trans
    ((norm_fourierWave_le_integral_norm (fun ℓ ↦ (φ ℓ : ℂ)) y).trans_eq ?_)
  simp [Complex.norm_real]

private lemma antitone_testMajorant (φ : ℝ → ℝ) : Antitone (testMajorant φ) := fun k₁ k₂ hle ↦
  csSup_le_csSup (bddAbove_abs_re_fourierWaveReal φ k₁)
    ⟨|(fourierWaveReal φ k₂).re|, ⟨k₂, le_rfl, rfl⟩⟩ (Set.image_mono (Set.Ici_subset_Ici.mpr hle))

/-- Pointwise domination $|\mathrm{Re}\,\hat{\varphi}(k)| \le F_\varphi(k)$. -/
theorem abs_re_fourierWaveReal_le_testMajorant (φ : ℝ → ℝ) (k : ℝ) :
    |(fourierWaveReal φ k).re| ≤ testMajorant φ k :=
  le_csSup (bddAbove_abs_re_fourierWaveReal φ k) ⟨k, le_rfl, rfl⟩

/-- Monotonicity bound $|\mathrm{Re}\,\hat{\varphi}(y)| \le F_\varphi(k)$ for $k \le y$. -/
theorem abs_re_fourierWaveReal_le_testMajorant_of_le (φ : ℝ → ℝ) {k y : ℝ} (hky : k ≤ y) :
    |(fourierWaveReal φ y).re| ≤ testMajorant φ k :=
  le_csSup (bddAbove_abs_re_fourierWaveReal φ k) ⟨y, hky, rfl⟩

/-- The majorant $F_\varphi$ is non-increasing (`Antitone`). -/
theorem testMajorant_antitone (φ : ℝ → ℝ) : Antitone (testMajorant φ) :=
  antitone_testMajorant φ

/-- By the Riemann--Lebesgue lemma, $F_\varphi(k) \to 0$ as $k \to +\infty$. -/
theorem tendsto_testMajorant_atTop_zero (φ : ℝ → ℝ) :
    Tendsto (testMajorant φ) atTop (𝓝 0) := by
  have hrl : Tendsto (fun y : ℝ ↦ |(fourierWaveReal φ y).re|) atTop (𝓝 0) := by
    have hfreq : Tendsto (fun y : ℝ ↦ -(y / (2 * Real.pi))) atTop (cocompact ℝ) :=
      (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const Real.two_pi_pos)).mono_right atBot_le_cocompact
    have hcw : Tendsto (fourierWave (fun ℓ ↦ (φ ℓ : ℂ))) atTop (𝓝 0) :=
      ((Real.zero_at_infty_fourier (fun ℓ : ℝ ↦ (φ ℓ : ℂ))).comp hfreq).congr
        fun y ↦ (fourierWave_eq_fourierIntegral _ y).symm
    have hre : Tendsto (fun y : ℝ ↦ (fourierWaveReal φ y).re) atTop (𝓝 0) :=
      ((Complex.continuous_re.tendsto 0).comp hcw).congr
        fun y ↦ congrArg Complex.re (fourierWaveReal_def φ y).symm
    rw [← abs_zero]; exact (continuous_abs.tendsto 0).comp hre
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hrl.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (testMajorant_nonneg φ k)]
  refine (testMajorant_le_of_forall_ge fun y hy ↦ ?_).trans_lt (half_lt_self hε)
  have hyK := hK y (hk.trans hy)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hyK
  exact hyK.le

private lemma integral_eq_intervalIntegral_zero_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hsupp : Function.support f ⊆ Set.Icc 0 1) :
    ∫ ℓ : ℝ, f ℓ = ∫ ℓ in (0 : ℝ)..1, f ℓ := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcompl : ∫ ℓ : ℝ, f ℓ = ∫ ℓ in Set.Icc (0 : ℝ) 1, f ℓ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun ℓ hℓ ↦
      Function.notMem_support.mp fun h ↦ hℓ (hsupp h)).symm
  rwa [← setIntegral_congr_set Ioc_ae_eq_Icc] at hcompl

private lemma integrableOn_testMajorant_of_bound {φ : ℝ → ℝ} (hnonneg : ∀ ℓ, 0 ≤ φ ℓ)
    (hint : ∫ ℓ : ℝ, φ ℓ = 1) {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi c) volume) (hbound : ∀ k : ℝ, c < k → testMajorant φ k ≤ g k) :
    IntegrableOn (testMajorant φ) (Set.Ioi 0) volume := by
  have hmeas : Measurable (testMajorant φ) := (antitone_testMajorant φ).measurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi hc.le]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hmeas.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun k _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (testMajorant_nonneg φ k)]
    refine testMajorant_le_of_forall_ge fun y _ ↦ (Complex.abs_re_le_norm _).trans ?_
    refine (norm_fourierWave_le_integral_norm (fun ℓ ↦ (φ ℓ : ℂ)) y).trans_eq ?_
    have hnorm : (fun ℓ : ℝ ↦ ‖(φ ℓ : ℂ)‖) = φ := by
      ext ℓ; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg ℓ)]
    rw [hnorm, hint]
  · refine hg.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (testMajorant_nonneg φ k)]; exact hbound k hk

private lemma two_mul_I_mul_sin_eq (x : ℝ) :
    2 * Complex.I * (Real.sin x : ℂ) =
      Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-(Complex.I * (x : ℂ))) := by
  have h2 := Complex.two_sin (x : ℂ); rw [← Complex.ofReal_sin] at h2
  have h2' : 2 * Complex.I * (Real.sin x : ℂ) =
      (Complex.exp (-(x : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)) *
        (Complex.I ^ 2) := by
    linear_combination Complex.I * h2
  rw [Complex.I_sq] at h2'
  have h2'' : 2 * Complex.I * (Real.sin x : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) := by
    linear_combination h2'
  rw [h2'']; congr 2 <;> ring

/-- The class $\mathcal{T}$ of admissible test functions supported in $[0, T]$ (`main.tex` lines
201–207). -/
structure IsAdmissibleTestFun (T : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- Condition (i): $\varphi$ is continuous on $\mathbb{R}$. -/
  continuous : Continuous φ
  /-- Condition (i): $\varphi$ is nonnegative everywhere. -/
  nonneg : ∀ x : ℝ, 0 ≤ φ x
  /-- Condition (ii): $T > 0$. -/
  T_pos : 0 < T
  /-- Condition (ii): $\mathrm{supp}(\varphi) \subseteq [0, T]$. -/
  support_subset : Function.support φ ⊆ Set.Icc 0 T
  /-- Condition (iii): $\int_{-\infty}^{+\infty} \varphi(\ell)\,d\ell = 1$. -/
  integral_eq_one : ∫ x : ℝ, φ x = 1
  /-- Condition (iv): $F_\varphi$ is integrable on $(0, +\infty)$. -/
  integrableOn_testMajorant : IntegrableOn (testMajorant φ) (Set.Ioi 0) volume

namespace IsAdmissibleTestFun

variable {T : ℝ} {φ : ℝ → ℝ}

/-- An admissible test function vanishes on $(-\infty, 0]$. -/
theorem eq_zero_of_le_zero (hφ : IsAdmissibleTestFun T φ) {x : ℝ} (hx : x ≤ 0) : φ x = 0 := by
  rcases lt_or_eq_of_le hx with hxlt | rfl
  · by_contra hne
    exact absurd (hφ.support_subset (Function.mem_support.mpr hne)).1 (not_le_of_gt hxlt)
  · have hL : Tendsto φ (𝓝[<] (0 : ℝ)) (𝓝 (φ 0)) :=
      hφ.continuous.continuousAt.continuousWithinAt.tendsto
    have hR : Tendsto φ (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
      by_contra hne
      exact absurd (hφ.support_subset (Function.mem_support.mpr (Ne.symm hne))).1 (not_le_of_gt hy)
    exact tendsto_nhds_unique hL hR

/-- An admissible test function vanishes on $[T, +\infty)$. -/
theorem eq_zero_of_ge (hφ : IsAdmissibleTestFun T φ) {x : ℝ} (hx : T ≤ x) : φ x = 0 := by
  rcases lt_or_eq_of_le hx with hxgt | rfl
  · by_contra hne
    exact absurd (hφ.support_subset (Function.mem_support.mpr hne)).2 (not_le_of_gt hxgt)
  · have hL : Tendsto φ (𝓝[>] T) (𝓝 (φ T)) :=
      hφ.continuous.continuousAt.continuousWithinAt.tendsto
    have hR : Tendsto φ (𝓝[>] T) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : T < y)
      by_contra hne
      exact absurd (hφ.support_subset (Function.mem_support.mpr (Ne.symm hne))).2 (not_le_of_gt hy)
    exact tendsto_nhds_unique hL hR

/-- An admissible test function has compact support. -/
theorem hasCompactSupport (hφ : IsAdmissibleTestFun T φ) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ.support_subset

/-- Every admissible test function is integrable on $\mathbb{R}$. -/
theorem integrable (hφ : IsAdmissibleTestFun T φ) : Integrable φ :=
  hφ.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport

/-- Uniform bound $|\mathrm{Re}\,\hat{\varphi}(k)| \le 1$ for $\varphi \in \mathcal{T}$. -/
theorem abs_re_fourierWaveReal_le_one (hφ : IsAdmissibleTestFun T φ) (k : ℝ) :
    |(fourierWaveReal φ k).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans
    ((norm_fourierWave_le_integral_norm (fun ℓ ↦ (φ ℓ : ℂ)) k).trans_eq ?_)
  have hnorm : (fun ℓ : ℝ ↦ ‖(φ ℓ : ℂ)‖) = φ := by
    ext ℓ; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg ℓ)]
  rw [hnorm, hφ.integral_eq_one]

/-- The majorant $F_\varphi(k)$ is bounded above by $1$. -/
theorem testMajorant_le_one (hφ : IsAdmissibleTestFun T φ) (k : ℝ) : testMajorant φ k ≤ 1 :=
  testMajorant_le_of_forall_ge fun y _ ↦ hφ.abs_re_fourierWaveReal_le_one y

private theorem re_fourierWaveReal_eq_intervalIntegral (hφ : IsAdmissibleTestFun T φ) (y : ℝ) :
    (fourierWaveReal φ y).re = ∫ ℓ in (0 : ℝ)..T, Real.cos (ℓ * y) * φ ℓ := by
  rw [re_fourierWaveReal_eq_integral hφ.integrable y, intervalIntegral.integral_of_le hφ.T_pos.le]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ℓ hℓ ↦ ?_).symm
  have hzero : φ ℓ = 0 := by
    by_cases hle : ℓ ≤ 0
    · exact hφ.eq_zero_of_le_zero hle
    · exact hφ.eq_zero_of_ge (le_of_not_gt fun hlt ↦ hℓ ⟨lt_of_not_ge hle, hlt.le⟩)
  simp [hzero]

private theorem differentiable_complex_cos_integral (hφ : IsAdmissibleTestFun T φ) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ ℓ in (0 : ℝ)..T, Complex.cos (ℓ * z) * (φ ℓ : ℂ)) := by
  intro z₀
  have hcont_φ : Continuous φ := hφ.continuous
  let F : ℂ → ℝ → ℂ := fun z ℓ ↦ Complex.cos ((ℓ : ℂ) * z) * (φ ℓ : ℂ)
  have hderiv_pt (t : ℝ) (z : ℂ) : HasDerivAt (fun w : ℂ ↦ F w t)
      (-(t : ℂ) * Complex.sin ((t : ℂ) * z) * (φ t : ℂ)) z := by
    have hcos : HasDerivAt (fun w : ℂ ↦ Complex.cos ((t : ℂ) * w))
        (-(Complex.sin ((t : ℂ) * z) * (t : ℂ))) z := by
      simpa [Function.comp_def] using
        (Complex.hasDerivAt_cos ((t : ℂ) * z)).comp z ((hasDerivAt_id' z).const_mul (t : ℂ))
    convert hcos.mul_const (φ t : ℂ) using 1; ring
  have hF₃_eq : (fun x : ℂ × ℝ ↦ fderiv ℂ (fun y ↦ F y x.2) x.1) = fun x : ℂ × ℝ ↦
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (-(x.2 : ℂ) * Complex.sin ((x.2 : ℂ) * x.1) * (φ x.2 : ℂ)) := by
    ext x; rw [(hderiv_pt x.2 x.1).hasFDerivAt.fderiv]; simp
  refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv Filter.univ_mem
    (by fun_prop : Continuous F.uncurry).continuousOn
    (fun t _ z _ ↦ (hderiv_pt t z).differentiableAt.differentiableWithinAt) ?_).differentiableAt
  rw [hF₃_eq]
  exact ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous.comp
    (by fun_prop : Continuous fun x : ℂ × ℝ ↦
      -(x.2 : ℂ) * Complex.sin ((x.2 : ℂ) * x.1) * (φ x.2 : ℂ))).continuousOn

/-- **Footnote 1** (`main.tex` line 344): for every $\varphi \in \mathcal{T}$ and
$k \in \mathbb{R}$, $F_\varphi(k) > 0$, via entire analyticity of
$z \mapsto \int_0^T \cos(\ell z)\varphi(\ell)\,d\ell$. -/
theorem testMajorant_pos (hφ : IsAdmissibleTestFun T φ) (k : ℝ) : 0 < testMajorant φ k := by
  by_contra hle; push Not at hle
  have hzero_real : ∀ y : ℝ, k ≤ y → (fourierWaveReal φ y).re = 0 := fun y hy ↦
    abs_nonpos_iff.mp ((abs_re_fourierWaveReal_le_testMajorant_of_le φ hy).trans hle)
  let g : ℂ → ℂ := fun z ↦ ∫ ℓ in (0 : ℝ)..T, Complex.cos (ℓ * z) * (φ ℓ : ℂ)
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hφ.differentiable_complex_cos_integral
  have hg_real (y : ℝ) : g (y : ℂ) = ((fourierWaveReal φ y).re : ℂ) := by
    simp only [g, hφ.re_fourierWaveReal_eq_intervalIntegral y, ← Complex.ofReal_cos,
      ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  have htend : Tendsto (fun n : ℕ ↦ ((k + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (k : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto k).comp
      (by simpa using (tendsto_const_nhds (x := k)).add tendsto_one_div_add_atTop_nhds_zero_nat),
      Eventually.of_forall fun n ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (k : ℂ), g z = 0 := htend.frequently (Frequently.of_forall fun n ↦ by
    rw [hg_real, hzero_real _ (le_add_of_nonneg_right (by positivity)), Complex.ofReal_zero])
  have hg0 := hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (k : ℂ)) hfreq (Set.mem_univ (0 : ℂ))
  rw [← Complex.ofReal_zero, hg_real 0, fourierWaveReal_zero, hφ.integral_eq_one] at hg0
  simp at hg0

/-- Rescaling invariance of $\mathcal{T}$ (`main.tex` line 221): for $t > 0$,
$\varphi_t(\ell) = t\varphi(t\ell)$ is admissible with support in $[0, T/t]$. -/
theorem rescale (hφ : IsAdmissibleTestFun T φ) {t : ℝ} (ht : 0 < t) :
    IsAdmissibleTestFun (T / t) (rescaleTestFun t φ) where
  continuous := continuous_const.mul (hφ.continuous.comp (continuous_const.mul continuous_id))
  nonneg x := mul_nonneg ht.le (hφ.nonneg _)
  T_pos := div_pos hφ.T_pos ht
  support_subset x hx := by
    rw [Function.mem_support, rescaleTestFun_def] at hx
    have hmem := hφ.support_subset (Function.mem_support.mpr fun h ↦ hx (by rw [h, mul_zero]))
    exact ⟨(mul_nonneg_iff_of_pos_left ht).mp hmem.1, (le_div_iff₀' ht).mpr hmem.2⟩
  integral_eq_one := by
    simp_rw [rescaleTestFun_def]
    rw [integral_const_mul, Measure.integral_comp_mul_left φ t, smul_eq_mul,
      abs_of_pos (inv_pos.mpr ht), hφ.integral_eq_one, mul_one, mul_inv_cancel₀ ht.ne']
  integrableOn_testMajorant := by
    refine IntegrableOn.congr_fun ?_ (fun k _ ↦ (testMajorant_rescaleTestFun ht φ k).symm)
      measurableSet_Ioi
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hind : (Set.Ioi (0 : ℝ)).indicator (fun k ↦ testMajorant φ (k / t)) =
        fun k ↦ ((Set.Ioi (0 : ℝ)).indicator (testMajorant φ)) (k / t) := by
      ext k; simp only [Set.indicator_apply, Set.mem_Ioi, div_pos_iff_of_pos_right ht]
    rw [hind]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      hφ.integrableOn_testMajorant).comp_div ht.ne'

end IsAdmissibleTestFun

end AdmissibleTestFun

/-! ### 3. Triangular Test Function $\psi$ -/

section TriangularTestFun

/-- Triangular test function $\psi(\ell) = 4\ell \mathbf{1}_{[0, 1/2]}(\ell) +
4(1 - \ell)\mathbf{1}_{(1/2, 1]}(\ell)$ (`main.tex` line 268). -/
noncomputable def triTestFun (ℓ : ℝ) : ℝ :=
  if 0 ≤ ℓ ∧ ℓ ≤ 1 / 2 then 4 * ℓ else if 1 / 2 < ℓ ∧ ℓ ≤ 1 then 4 * (1 - ℓ) else 0

/-- Definitional unfolding of `triTestFun`. -/
theorem triTestFun_def (ℓ : ℝ) : triTestFun ℓ =
    if 0 ≤ ℓ ∧ ℓ ≤ 1 / 2 then 4 * ℓ else if 1 / 2 < ℓ ∧ ℓ ≤ 1 then 4 * (1 - ℓ) else 0 := by
  rfl

/-- Closed-form tent representation $\psi(\ell) = \max(0, 2 - 4 |\ell - 1/2|)$. -/
theorem triTestFun_eq_max (ℓ : ℝ) : triTestFun ℓ = max 0 (2 - 4 * |ℓ - 1 / 2|) := by
  rw [triTestFun_def]
  split_ifs with h1 h2
  · rw [abs_of_nonpos (by linarith [h1.2]), max_eq_right (by linarith [h1.1])]; ring
  · rw [abs_of_nonneg (by linarith [h2.1]), max_eq_right (by linarith [h2.2])]; ring
  · rcases le_or_gt ℓ 0 with hle | hgt
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    · have hgt1 : 1 < ℓ := by
        by_contra hle1; push Not at hle1
        rcases le_or_gt ℓ (1 / 2) with hm | hm
        · exact h1 ⟨hgt.le, hm⟩
        · exact h2 ⟨hm, hle1⟩
      rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]

/-- The triangular test function is nonnegative everywhere. -/
theorem triTestFun_nonneg (ℓ : ℝ) : 0 ≤ triTestFun ℓ := by
  rw [triTestFun_eq_max]; exact le_max_left _ _

/-- Continuity of the triangular test function $\psi$. -/
theorem continuous_triTestFun : Continuous triTestFun := by
  have heq : triTestFun = fun ℓ : ℝ ↦ max 0 (2 - 4 * |ℓ - 1 / 2|) := funext triTestFun_eq_max
  rw [heq]; fun_prop

/-- Support inclusion $\mathrm{supp}(\psi) \subseteq [0, 1]$. -/
theorem support_triTestFun_subset : Function.support triTestFun ⊆ Set.Icc 0 1 := by
  intro ℓ hℓ; rw [Function.mem_support, triTestFun_def] at hℓ
  split_ifs at hℓ with h1 h2
  · exact ⟨h1.1, by linarith [h1.2]⟩
  · exact ⟨by linarith [h2.1], h2.2⟩
  · exact absurd rfl hℓ

private lemma integral_mul_cexp_zero_half {a : ℂ} (ha : a ≠ 0) :
    ∫ x in (0 : ℝ)..1 / 2, (x : ℂ) * Complex.exp (a * x) =
      ((a / 2 - 1) * Complex.exp (a / 2) + 1) / a ^ 2 := by
  have hu : ∀ x ∈ [[(0 : ℝ), 1 / 2]], HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := fun _ _ ↦
    Complex.ofRealCLM.hasDerivAt
  have hv : ∀ x ∈ [[(0 : ℝ), 1 / 2]],
      HasDerivAt (fun t : ℝ ↦ Complex.exp (a * t) / a) (Complex.exp (a * x)) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
    simpa [mul_div_cancel_right₀ _ ha] using hmul.cexp.div_const a
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv intervalIntegrable_const
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (a * x)).intervalIntegrable 0 (1 / 2))
  have hexp : ∫ x in (0 : ℝ)..1 / 2, 1 * (Complex.exp (a * x) / a) =
      (Complex.exp (a / 2) - 1) / a ^ 2 := by
    simp only [one_mul, intervalIntegral.integral_div, integral_exp_mul_complex ha,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    rw [show a * (1 / 2 : ℂ) = a / 2 by ring]; field_simp [ha]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, hexp, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] at hibp
  rw [hibp, show a * (1 / 2 : ℂ) = a / 2 by ring]; field_simp [ha]; ring

/-- Fourier transform of the triangular test function at $k \ne 0$ (`main.tex` line 274):
$\hat{\psi}(k) = e^{ik/2}\left(\frac{\sin(k/4)}{k/4}\right)^2$. -/
theorem fourierWaveReal_triTestFun {k : ℝ} (hk : k ≠ 0) :
    fourierWaveReal triTestFun k =
      Complex.exp (Complex.I * k / 2) * (((Real.sin (k / 4) / (k / 4)) ^ 2 : ℝ) : ℂ) := by
  rw [fourierWaveReal_def, fourierWave_def]
  have hsupp : Function.support
      (fun ℓ : ℝ ↦ Complex.exp (Complex.I * ℓ * k) • (triTestFun ℓ : ℂ)) ⊆ Set.Icc 0 1 :=
    fun ℓ hℓ ↦ support_triTestFun_subset fun h ↦ hℓ (by simp [h])
  have hcont : Continuous fun ℓ : ℝ ↦ Complex.exp (Complex.I * ℓ * k) * (triTestFun ℓ : ℂ) :=
    (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp continuous_triTestFun)
  rw [integral_eq_intervalIntegral_zero_one hsupp]
  simp_rw [smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ ℓ in (0 : ℝ)..1 / 2, Complex.exp (Complex.I * ℓ * k) * (triTestFun ℓ : ℂ) =
      4 * ∫ ℓ in (0 : ℝ)..1 / 2, (ℓ : ℂ) * Complex.exp ((Complex.I * k) * ℓ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ℓ hℓ ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hℓ
    simp only [triTestFun_def, hℓ.1, hℓ.2, and_self, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    rw [show Complex.I * (ℓ : ℂ) * (k : ℂ) = (Complex.I * (k : ℂ)) * (ℓ : ℂ) by ring]; ring
  have h2 : ∫ ℓ in (1 / 2 : ℝ)..1, Complex.exp (Complex.I * ℓ * k) * (triTestFun ℓ : ℂ) =
      4 * Complex.exp (Complex.I * k) *
        ∫ u in (0 : ℝ)..1 / 2, (u : ℂ) * Complex.exp ((-(Complex.I * k)) * u) := by
    have hcongr : ∫ ℓ in (1 / 2 : ℝ)..1, Complex.exp (Complex.I * ℓ * k) * (triTestFun ℓ : ℂ) =
        ∫ ℓ in (1 / 2 : ℝ)..1, (4 * Complex.exp (Complex.I * k)) *
          (((1 - ℓ : ℝ) : ℂ) * Complex.exp ((-(Complex.I * k)) * ((1 - ℓ : ℝ) : ℂ))) := by
      refine intervalIntegral.integral_congr fun ℓ hℓ ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hℓ
      have htri : triTestFun ℓ = 4 * (1 - ℓ) := by
        rcases eq_or_lt_of_le hℓ.1 with rfl | hgt
        · simp [triTestFun_def]; ring
        · have hnot : ¬(0 ≤ ℓ ∧ ℓ ≤ 1 / 2) := fun h ↦ absurd h.2 hgt.not_ge
          simp only [triTestFun_def, hnot, ↓reduceIte, hgt, hℓ.2, and_self]
      rw [htri, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one,
        show Complex.exp (Complex.I * (ℓ : ℂ) * (k : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ)) * (1 - (ℓ : ℂ)))
          by rw [← Complex.exp_add]; congr 1; ring]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (u : ℂ) * Complex.exp ((-(Complex.I * (k : ℂ))) * (u : ℂ))) 1
      (a := 1 / 2) (b := 1)
    norm_num at hsub
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using hsub
  have hIk : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  rw [h1, h2, integral_mul_cexp_zero_half hIk, integral_mul_cexp_zero_half (neg_ne_zero.mpr hIk)]
  have hsin := two_mul_I_mul_sin_eq (k / 4)
  have hexp_sq :
      Complex.exp (Complex.I * (k : ℂ) / 2) *
        (Complex.exp (Complex.I * ((k / 4 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * ((k / 4 : ℝ) : ℂ)))) ^ 2 =
        Complex.exp (Complex.I * (k : ℂ)) - 2 * Complex.exp (Complex.I * (k : ℂ) / 2) + 1 := by
    rw [sub_sq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_add, mul_sub, ← Complex.exp_add,
      ← Complex.exp_add, mul_assoc (2 : ℂ), ← Complex.exp_add]
    have ha1 : Complex.I * (k : ℂ) / 2 + (2 : ℕ) * (Complex.I * ((k / 4 : ℝ) : ℂ)) =
        Complex.I * (k : ℂ) := by push_cast; ring
    have ha2 : Complex.I * ((k / 4 : ℝ) : ℂ) + -(Complex.I * ((k / 4 : ℝ) : ℂ)) = 0 := by ring
    have ha3 : Complex.I * (k : ℂ) / 2 + (2 : ℕ) * -(Complex.I * ((k / 4 : ℝ) : ℂ)) = 0 := by
      push_cast; ring
    rw [ha1, ha2, ha3, Complex.exp_zero]; ring
  have hexp_mul : Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ)) / 2) =
      Complex.exp (Complex.I * (k : ℂ) / 2) := by rw [← Complex.exp_add]; congr 1; ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  calc 4 * (((Complex.I * ↑k / 2 - 1) * Complex.exp (Complex.I * ↑k / 2) + 1) /
            (Complex.I * ↑k) ^ 2) +
        4 * Complex.exp (Complex.I * ↑k) *
          (((-(Complex.I * ↑k) / 2 - 1) * Complex.exp (-(Complex.I * ↑k) / 2) + 1) /
            (-(Complex.I * ↑k)) ^ 2)
      = 4 * (Complex.exp (Complex.I * ↑k) - 2 * Complex.exp (Complex.I * ↑k / 2) + 1) /
          (-(↑k ^ 2)) := by
        rw [neg_sq, show (Complex.I * (k : ℂ)) ^ 2 = -(k : ℂ) ^ 2 by rw [mul_pow, hI2]; ring]
        linear_combination (4 * (-(Complex.I * (k : ℂ)) / 2 - 1) / (-(k : ℂ) ^ 2)) * hexp_mul
    _ = (Complex.exp (Complex.I * ↑k / 2) *
          (Complex.exp (Complex.I * ((k / 4 : ℝ) : ℂ)) -
            Complex.exp (-(Complex.I * ((k / 4 : ℝ) : ℂ)))) ^ 2) / (-(↑k ^ 2 / 4)) := by
        rw [hexp_sq]; ring
    _ = Complex.exp (Complex.I * ↑k / 2) * (((Real.sin (k / 4) / (k / 4)) ^ 2 : ℝ) : ℂ) := by
        rw [← hsin, mul_pow, mul_pow, show (2 : ℂ) ^ 2 = 4 by norm_num, hI2]
        push_cast; field_simp [hk_c]

/-- At zero frequency, `fourierWaveReal triTestFun 0 = 1`. -/
@[simp] theorem fourierWaveReal_triTestFun_zero : fourierWaveReal triTestFun 0 = 1 := by
  rw [fourierWaveReal_zero, integral_eq_intervalIntegral_zero_one support_triTestFun_subset,
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_triTestFun.intervalIntegrable 0 (1 / 2))
      (continuous_triTestFun.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ ℓ in (0 : ℝ)..1 / 2, triTestFun ℓ = ∫ ℓ in (0 : ℝ)..1 / 2, 4 * ℓ :=
    intervalIntegral.integral_congr fun ℓ hℓ ↦ by
      rw [uIcc_of_le (by norm_num)] at hℓ
      simp only [triTestFun_def, hℓ.1, hℓ.2, and_self, ↓reduceIte]
  have h2 : ∫ ℓ in (1 / 2 : ℝ)..1, triTestFun ℓ = ∫ ℓ in (1 / 2 : ℝ)..1, 4 * (1 - ℓ) :=
    intervalIntegral.integral_congr fun ℓ hℓ ↦ by
      rw [uIcc_of_le (by norm_num)] at hℓ
      rcases eq_or_lt_of_le hℓ.1 with rfl | hgt
      · simp [triTestFun_def]; ring
      · have hnot : ¬(0 ≤ ℓ ∧ ℓ ≤ 1 / 2) := fun h ↦ absurd h.2 hgt.not_ge
        simp only [triTestFun_def, hnot, ↓reduceIte, hgt, hℓ.2, and_self]
  have hint_sub : ∫ ℓ in (1 / 2 : ℝ)..1, (1 - ℓ) =
      (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ)) - ∫ ℓ in (1 / 2 : ℝ)..1, ℓ :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_sub,
    integral_id, integral_id, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  norm_num

/-- The triangular test function $\psi$ belongs to $\mathcal{T}$ with $T = 1$. -/
theorem isAdmissibleTestFun_triTestFun : IsAdmissibleTestFun 1 triTestFun where
  continuous := continuous_triTestFun
  nonneg := triTestFun_nonneg
  T_pos := one_pos
  support_subset := support_triTestFun_subset
  integral_eq_one := by
    have h := fourierWaveReal_triTestFun_zero
    rw [fourierWaveReal_zero, ← Complex.ofReal_one, Complex.ofReal_inj] at h; exact h
  integrableOn_testMajorant := by
    have hint1 : ∫ ℓ : ℝ, triTestFun ℓ = 1 := by
      have h := fourierWaveReal_triTestFun_zero
      rw [fourierWaveReal_zero, ← Complex.ofReal_one, Complex.ofReal_inj] at h; exact h
    have hdom : IntegrableOn (fun k : ℝ ↦ 16 * k ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul 16
    refine integrableOn_testMajorant_of_bound triTestFun_nonneg hint1 one_pos hdom
      fun k (hk : 1 < k) ↦ testMajorant_le_of_forall_ge fun y (hy : k ≤ y) ↦ ?_
    have hy0 : 0 < y := zero_lt_one.trans (hk.trans_le hy)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [fourierWaveReal_triTestFun hy0.ne', norm_mul,
      show Complex.I * (y : ℂ) / 2 = ((y / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), div_pow]
    have hnum : Real.sin (y / 4) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_le_one (y / 4), Real.neg_one_le_sin (y / 4)]
    calc Real.sin (y / 4) ^ 2 / (y / 4) ^ 2 ≤ 1 / (y / 4) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = 16 * (y ^ 2)⁻¹ := by ring
      _ ≤ 16 * (k ^ 2)⁻¹ := by gcongr
      _ = 16 * k ^ (-2 : ℝ) := by rw [Real.rpow_neg (zero_lt_one.trans hk).le, Real.rpow_two]

end TriangularTestFun

end Papers.arxiv_2002_02911
