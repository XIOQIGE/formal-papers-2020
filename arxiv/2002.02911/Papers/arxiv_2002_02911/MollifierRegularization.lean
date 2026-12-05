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

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2002_02911.TestFunctions

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Fourier.Continuous

/-!
# Smooth Even Mollifier Regularization

Formalization of the Appendix A smooth even mollifier regularization from `arXiv:2002.02911v2`
(`main.tex`, ) under standard Lean axioms:

- Canonical smooth, nonnegative, even, unit-integral bump $\theta$ (`unitBump`) supported in
  $(-1, 1) \subseteq [-1, 1]$, rescaled kernels $\theta_{n+1}(x) = (n + 1)\theta((n + 1)x)$
  (`mollifierKernel`), convolution regularization $\varphi_n = \theta_{n+1} * \varphi$
  (`mollifyTestFun`), and its complex Schwartz lift (`mollifySchwartz`).
- Support containment in $[a - 1/(n+1), b + 1/(n+1)]$, integral preservation, and uniform as well
  as pointwise convergence $\varphi_n(\ell) \to \varphi(\ell)$ as $n \to \infty$.
- Fourier convolution factorization
  $\widehat{\varphi_n}(k) = \hat{\theta}(k/(n+1))\,\hat{\varphi}(k)$, uniform real-part domination
  $|\mathrm{Re}\,\widehat{\varphi_n}(k)| \le |\mathrm{Re}\,\hat{\varphi}(k)|$, and dominated
  convergence of spectral Fourier series.

## Main declarations

- `Papers.arxiv_2002_02911.unitBump`, `Papers.arxiv_2002_02911.mollifierKernel`,
  `Papers.arxiv_2002_02911.mollifyTestFun`, `Papers.arxiv_2002_02911.mollifySchwartz`
- `Papers.arxiv_2002_02911.mollifyTestFun_eq_zero_of_notMem_Icc`,
  `Papers.arxiv_2002_02911.support_mollifyTestFun_subset_Icc`,
  `Papers.arxiv_2002_02911.integral_mollifyTestFun`
- `Papers.arxiv_2002_02911.tendstoUniformly_mollifyTestFun_atTop`,
  `Papers.arxiv_2002_02911.tendsto_mollifyTestFun_atTop`
- `Papers.arxiv_2002_02911.fourierWaveReal_mollifyTestFun`,
  `Papers.arxiv_2002_02911.re_fourierWaveReal_mollifyTestFun`,
  `Papers.arxiv_2002_02911.abs_re_fourierWaveReal_mollifyTestFun_le`,
  `Papers.arxiv_2002_02911.tendsto_re_fourierWaveReal_mollifierKernel_atTop`,
  `Papers.arxiv_2002_02911.tendsto_tsum_re_fourierWaveReal_mollifyTestFun_atTop`

## Source correspondence

- `main.tex`: Appendix A, lines 749--780.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Convolution FourierTransform Real SchwartzMap Topology
open MeasureTheory Filter Set

namespace Papers.arxiv_2002_02911

section MollifierRegularization

private noncomputable def shrinkingBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ContDiffBump.shrinking one_pos n

/-- Canonical smooth, nonnegative, even, unit-integral bump $\theta : \mathbb{R} \to \mathbb{R}$
supported in $(-1, 1) \subseteq [-1, 1]$ (`main.tex` line 753). -/
noncomputable def unitBump : ℝ → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed (volume : Measure ℝ)

/-- Definitional unfolding of `unitBump`. -/
theorem unitBump_def :
    unitBump =
      (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed (volume : Measure ℝ) :=
  by rfl

private lemma unitBump_eq_shrinking_zero :
    unitBump = (shrinkingBump 0).normed (volume : Measure ℝ) := by
  rw [unitBump_def]
  have h : (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) = shrinkingBump 0 := by
    rcases h0 : shrinkingBump 0 with ⟨rIn, rOut, h1, h2⟩
    have hrIn : rIn = 1 / 2 := by
      have := congrArg ContDiffBump.rIn h0.symm
      simpa [shrinkingBump, ContDiffBump.rIn_shrinking] using this
    have hrOut : rOut = 1 := by
      have := congrArg ContDiffBump.rOut h0.symm
      simpa [shrinkingBump, ContDiffBump.rOut_shrinking] using this
    subst hrIn hrOut
    rfl
  rw [h]

/-- `unitBump` is smooth of class $C^\infty$. -/
theorem contDiff_unitBump : ContDiff ℝ ∞ unitBump := by
  rw [unitBump_eq_shrinking_zero]
  exact (shrinkingBump 0).contDiff_normed

/-- `unitBump` is continuous on $\mathbb{R}$. -/
theorem continuous_unitBump : Continuous unitBump :=
  contDiff_unitBump.continuous

/-- `unitBump` is nonnegative everywhere. -/
theorem unitBump_nonneg (x : ℝ) : 0 ≤ unitBump x := by
  rw [unitBump_eq_shrinking_zero]
  exact (shrinkingBump 0).nonneg_normed x

/-- `unitBump` is even: $\theta(-x) = \theta(x)$. -/
theorem unitBump_even (x : ℝ) : unitBump (-x) = unitBump x := by
  rw [unitBump_eq_shrinking_zero]
  exact (shrinkingBump 0).normed_neg x

/-- `unitBump` vanishes outside $(-1, 1)$, i.e. whenever $1 \le |x|$. -/
theorem unitBump_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : unitBump x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support unitBump := Function.mem_support.mpr hne
  rw [unitBump_eq_shrinking_zero, (shrinkingBump 0).support_normed_eq (μ := (volume : Measure ℝ)),
    shrinkingBump, ContDiffBump.rOut_shrinking, Nat.cast_zero, zero_add, div_one,
    Real.ball_eq_Ioo, zero_sub, zero_add, Set.mem_Ioo] at hmem
  exact not_lt_of_ge hx (abs_lt.mpr hmem)

/-- `unitBump` has compact support. -/
theorem hasCompactSupport_unitBump : HasCompactSupport unitBump := by
  rw [unitBump_eq_shrinking_zero]
  exact (shrinkingBump 0).hasCompactSupport_normed (μ := (volume : Measure ℝ))

/-- `unitBump` is integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_unitBump : Integrable unitBump :=
  continuous_unitBump.integrable_of_hasCompactSupport hasCompactSupport_unitBump

/-- `unitBump` has unit integral $\int_{\mathbb{R}} \theta(\ell)\,d\ell = 1$. -/
theorem integral_unitBump : ∫ x : ℝ, unitBump x = 1 := by
  rw [unitBump_eq_shrinking_zero]
  exact (shrinkingBump 0).integral_normed (μ := (volume : Measure ℝ))

/-- Rescaled mollifier kernel $\theta_{n+1}(x) := (n + 1)\theta((n + 1)x)$ (`main.tex` line 753,
with $n + 1 \ge 1$ avoiding $0$-scale degeneracy). -/
noncomputable def mollifierKernel (n : ℕ) (x : ℝ) : ℝ :=
  (n + 1 : ℝ) * unitBump ((n + 1 : ℝ) * x)

/-- Definitional unfolding of `mollifierKernel`. -/
theorem mollifierKernel_def (n : ℕ) (x : ℝ) :
    mollifierKernel n x = (n + 1 : ℝ) * unitBump ((n + 1 : ℝ) * x) := by rfl

/-- `mollifierKernel n` coincides with `rescaleTestFun (n + 1 : ℝ) unitBump`. -/
theorem mollifierKernel_eq_rescaleTestFun (n : ℕ) :
    mollifierKernel n = rescaleTestFun (n + 1 : ℝ) unitBump := by
  ext x
  rw [mollifierKernel_def, rescaleTestFun_def]

private lemma mollifierKernel_eq_shrinking_normed (n : ℕ) :
    mollifierKernel n = (shrinkingBump n).normed (volume : Measure ℝ) := by
  ext x
  set S : ℝ := (n : ℝ) + 1
  have hS : 0 < S := by positivity
  have happly (y : ℝ) : shrinkingBump n y = shrinkingBump 0 (S * y) := by
    simpa [shrinkingBump, S, smul_eq_mul] using ContDiffBump.shrinking_apply_eq one_pos n y
  have hint : ∫ y : ℝ, shrinkingBump n y = S⁻¹ * ∫ s : ℝ, shrinkingBump 0 s := by
    simp_rw [happly]
    rw [Measure.integral_comp_mul_left (fun s ↦ shrinkingBump 0 s) S, abs_of_pos (inv_pos.mpr hS),
      smul_eq_mul]
  have hI0 : ∫ s : ℝ, shrinkingBump 0 s ≠ 0 :=
    ((shrinkingBump 0).integral_pos (μ := (volume : Measure ℝ))).ne'
  rw [mollifierKernel_def, unitBump_eq_shrinking_zero]
  change S * (shrinkingBump 0 (S * x) / ∫ s : ℝ, shrinkingBump 0 s) =
    shrinkingBump n x / ∫ y : ℝ, shrinkingBump n y
  rw [happly x, hint]
  field_simp [hS.ne', hI0]

/-- Each `mollifierKernel n` is smooth of class $C^\infty$. -/
theorem contDiff_mollifierKernel (n : ℕ) : ContDiff ℝ ∞ (mollifierKernel n) := by
  rw [mollifierKernel_eq_shrinking_normed]
  exact (shrinkingBump n).contDiff_normed

/-- Each `mollifierKernel n` is continuous on $\mathbb{R}$. -/
theorem continuous_mollifierKernel (n : ℕ) : Continuous (mollifierKernel n) :=
  (contDiff_mollifierKernel n).continuous

/-- Each `mollifierKernel n` is nonnegative everywhere. -/
theorem mollifierKernel_nonneg (n : ℕ) (x : ℝ) : 0 ≤ mollifierKernel n x := by
  rw [mollifierKernel_def]
  exact mul_nonneg (by positivity) (unitBump_nonneg _)

/-- Each `mollifierKernel n` is even: $\theta_{n+1}(-x) = \theta_{n+1}(x)$. -/
theorem mollifierKernel_even (n : ℕ) (x : ℝ) :
    mollifierKernel n (-x) = mollifierKernel n x := by
  rw [mollifierKernel_def, mollifierKernel_def, mul_neg, unitBump_even]

/-- `mollifierKernel n` vanishes whenever $1 / (n + 1) \le |x|$. -/
theorem mollifierKernel_eq_zero_of_le_abs (n : ℕ) {x : ℝ} (hx : 1 / (n + 1 : ℝ) ≤ |x|) :
    mollifierKernel n x = 0 := by
  have hS : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 ≤ |(n + 1 : ℝ) * x| := by
    rw [abs_mul, abs_of_pos hS]
    exact (div_le_iff₀' hS).mp hx
  rw [mollifierKernel_def, unitBump_eq_zero_of_one_le_abs h1, mul_zero]

/-- Each `mollifierKernel n` has compact support. -/
theorem hasCompactSupport_mollifierKernel (n : ℕ) : HasCompactSupport (mollifierKernel n) := by
  rw [mollifierKernel_eq_shrinking_normed]
  exact (shrinkingBump n).hasCompactSupport_normed (μ := (volume : Measure ℝ))

/-- Each `mollifierKernel n` is integrable on $\mathbb{R}$. -/
theorem integrable_mollifierKernel (n : ℕ) : Integrable (mollifierKernel n) :=
  (continuous_mollifierKernel n).integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierKernel n)

/-- Each `mollifierKernel n` has unit integral $\int_{\mathbb{R}} \theta_{n+1}(x)\,dx = 1$. -/
theorem integral_mollifierKernel (n : ℕ) : ∫ x : ℝ, mollifierKernel n x = 1 := by
  rw [mollifierKernel_eq_shrinking_normed]
  exact (shrinkingBump n).integral_normed (μ := (volume : Measure ℝ))

/-- Convolution regularization $\varphi_n(x) := (\theta_{n+1} * \varphi)(x) =
\int_{\mathbb{R}} \theta_{n+1}(y)\,\varphi(x - y)\,dy$ (`main.tex` line 755). -/
noncomputable def mollifyTestFun (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, mollifierKernel n y * φ (x - y)

/-- Definitional unfolding of `mollifyTestFun`. -/
theorem mollifyTestFun_def (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    mollifyTestFun n φ x = ∫ y : ℝ, mollifierKernel n y * φ (x - y) := by rfl

/-- `mollifyTestFun n φ` agrees with Mathlib's convolution `mollifierKernel n ⋆ φ`. -/
theorem mollifyTestFun_eq_convolution (n : ℕ) (φ : ℝ → ℝ) :
    mollifyTestFun n φ =
      mollifierKernel n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ := by
  ext x
  rw [mollifyTestFun_def, MeasureTheory.convolution_def]
  rfl

/-- Nonnegativity of `φ` is preserved by `mollifyTestFun n`. -/
theorem mollifyTestFun_nonneg (n : ℕ) {φ : ℝ → ℝ} (hnonneg : ∀ x, 0 ≤ φ x) (x : ℝ) :
    0 ≤ mollifyTestFun n φ x := by
  rw [mollifyTestFun_def]
  exact integral_nonneg fun y ↦ mul_nonneg (mollifierKernel_nonneg n y) (hnonneg (x - y))

/-- For any continuous `φ : ℝ → ℝ`, `mollifyTestFun n φ` is smooth of class $C^\infty$. -/
theorem contDiff_mollifyTestFun (n : ℕ) {φ : ℝ → ℝ} (hcont : Continuous φ) :
    ContDiff ℝ ∞ (mollifyTestFun n φ) := by
  rw [mollifyTestFun_eq_convolution]
  exact (hasCompactSupport_mollifierKernel n).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollifierKernel n) hcont.locallyIntegrable

/-- For compactly supported `φ : ℝ → ℝ`, `mollifyTestFun n φ` has compact support. -/
theorem hasCompactSupport_mollifyTestFun (n : ℕ) {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (mollifyTestFun n φ) := by
  rw [mollifyTestFun_eq_convolution]
  exact (hasCompactSupport_mollifierKernel n).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hsupp

/-- Complex-valued Schwartz lift of `mollifyTestFun n φ` for continuous compactly supported `φ`. -/
noncomputable def mollifySchwartz (n : ℕ) (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : HasCompactSupport φ) : 𝓢(ℝ, ℂ) :=
  ((hasCompactSupport_mollifyTestFun n hsupp).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_mollifyTestFun n hcont))

/-- Evaluation of `mollifySchwartz` coerces `mollifyTestFun n φ x` to `ℂ`. -/
@[simp]
theorem mollifySchwartz_apply (n : ℕ) (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : HasCompactSupport φ) (x : ℝ) :
    mollifySchwartz n φ hcont hsupp x = (mollifyTestFun n φ x : ℂ) := by
  rfl

/-- Support containment (`main.tex` line 755): if `φ` vanishes outside `[a, b]`, then
`mollifyTestFun n φ` vanishes outside `[a - 1/(n + 1), b + 1/(n + 1)]`. -/
theorem mollifyTestFun_eq_zero_of_notMem_Icc (n : ℕ) {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ ℓ ∉ Set.Icc a b, φ ℓ = 0) {x : ℝ}
    (hx : x ∉ Set.Icc (a - 1 / (n + 1 : ℝ)) (b + 1 / (n + 1 : ℝ))) :
    mollifyTestFun n φ x = 0 := by
  rw [mollifyTestFun_def]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.zero_apply]
  by_cases hy : 1 / (n + 1 : ℝ) ≤ |y|
  · rw [mollifierKernel_eq_zero_of_le_abs n hy, zero_mul]
  · have hy_abs : |y| < 1 / (n + 1 : ℝ) := lt_of_not_ge hy
    have hxy : x - y ∉ Set.Icc a b := by
      intro hmem
      apply hx
      rcases abs_lt.mp hy_abs with ⟨hyL, hyR⟩
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [hφ (x - y) hxy, mul_zero]

/-- Support inclusion `support (mollifyTestFun n φ) ⊆ [a - 1/(n + 1), b + 1/(n + 1)]` when
`support φ ⊆ [a, b]`. -/
theorem support_mollifyTestFun_subset_Icc (n : ℕ) {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : Function.support φ ⊆ Set.Icc a b) :
    Function.support (mollifyTestFun n φ) ⊆
      Set.Icc (a - 1 / (n + 1 : ℝ)) (b + 1 / (n + 1 : ℝ)) := by
  intro x hx
  by_contra hx_not
  exact hx (mollifyTestFun_eq_zero_of_notMem_Icc n
    (fun ℓ hℓ ↦ Function.notMem_support.mp fun hmem ↦ hℓ (hφ hmem)) hx_not)

/-- Convolution with `mollifierKernel n` preserves integrability. -/
theorem integrable_mollifyTestFun (n : ℕ) {φ : ℝ → ℝ} (hφ : Integrable φ) :
    Integrable (mollifyTestFun n φ) := by
  rw [mollifyTestFun_eq_convolution]
  exact (integrable_mollifierKernel n).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφ

/-- Integral preservation (`main.tex` line 755):
$\int_{\mathbb{R}} (\theta_{n+1} * \varphi)(x)\,dx = \int_{\mathbb{R}} \varphi(x)\,dx$. -/
theorem integral_mollifyTestFun (n : ℕ) {φ : ℝ → ℝ} (hφ : Integrable φ) :
    ∫ x : ℝ, mollifyTestFun n φ x = ∫ x : ℝ, φ x := by
  rw [mollifyTestFun_eq_convolution,
    MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_mollifierKernel n) hφ,
    integral_mollifierKernel n, ContinuousLinearMap.lsmul_apply, one_smul]

/-- Uniform convergence $\varphi_n \to \varphi$ on $\mathbb{R}$ as $n \to \infty$ for continuous
compactly supported $\varphi$. -/
theorem tendstoUniformly_mollifyTestFun_atTop {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    TendstoUniformly (fun n : ℕ ↦ mollifyTestFun n φ) φ atTop := by
  have hconv : (fun n : ℕ ↦ mollifyTestFun n φ) =
      fun n : ℕ ↦ (shrinkingBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ := by
    ext n x
    rw [mollifyTestFun_eq_convolution, mollifierKernel_eq_shrinking_normed]
  rw [hconv]
  exact ContDiffBump.tendstoUniformly_normed_convolution
    (ContDiffBump.tendsto_rOut_shrinking one_pos)
    (hsupp.uniformContinuous_of_continuous hcont)

/-- Pointwise convergence $\varphi_n(x) \to \varphi(x)$ as $n \to \infty$ for every continuous
$\varphi : \mathbb{R} \to \mathbb{R}$ (`main.tex` line 764). -/
theorem tendsto_mollifyTestFun_atTop {φ : ℝ → ℝ} (hcont : Continuous φ) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ mollifyTestFun n φ x) atTop (𝓝 (φ x)) := by
  have hconv : (fun n : ℕ ↦ mollifyTestFun n φ x) =
      fun n : ℕ ↦
        ((shrinkingBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x := by
    ext n
    rw [mollifyTestFun_eq_convolution, mollifierKernel_eq_shrinking_normed]
  rw [hconv]
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (ContDiffBump.tendsto_rOut_shrinking one_pos) hcont x

private lemma fourierWaveReal_even {θ : ℝ → ℝ} (hθ : ∀ x, θ (-x) = θ x) (k : ℝ) :
    fourierWaveReal θ (-k) = fourierWaveReal θ k := by
  rw [fourierWaveReal_def, fourierWaveReal_def, fourierWave_def, fourierWave_def,
    ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_)
  dsimp only
  simp only [hθ ℓ, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Because `mollifierKernel n` is real-valued and even, its Fourier transform has zero imaginary
part (`main.tex` line 753). -/
theorem im_fourierWaveReal_mollifierKernel (n : ℕ) (k : ℝ) :
    (fourierWaveReal (mollifierKernel n) k).im = 0 := by
  have heven := fourierWaveReal_even (mollifierKernel_even n) k
  rw [fourierWaveReal_neg] at heven
  exact Complex.conj_eq_iff_im.mp heven

/-- `fourierWaveReal (mollifierKernel n) k` equals `fourierWaveReal unitBump (k / (n + 1))`
(`main.tex` line 753). -/
theorem fourierWaveReal_mollifierKernel_eq_unitBump (n : ℕ) (k : ℝ) :
    fourierWaveReal (mollifierKernel n) k = fourierWaveReal unitBump (k / (n + 1 : ℝ)) := by
  rw [mollifierKernel_eq_rescaleTestFun]
  exact fourierWaveReal_rescaleTestFun (by positivity : (0 : ℝ) < n + 1) unitBump k

/-- Uniform bound $|\mathrm{Re}\,\widehat{\theta_{n+1}}(k)| \le 1$ (`main.tex` line 753). -/
theorem abs_re_fourierWaveReal_mollifierKernel_le_one (n : ℕ) (k : ℝ) :
    |(fourierWaveReal (mollifierKernel n) k).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [fourierWaveReal_def]
  refine (norm_fourierWave_le_integral_norm _ k).trans_eq ?_
  have hnorm : (fun ℓ : ℝ ↦ ‖(mollifierKernel n ℓ : ℂ)‖) = mollifierKernel n := by
    ext ℓ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mollifierKernel_nonneg n ℓ)]
  rw [hnorm, integral_mollifierKernel n]

private lemma continuous_fourierWaveReal_unitBump : Continuous (fourierWaveReal unitBump) := by
  have hcontF : Continuous (𝓕 (fun ℓ : ℝ ↦ (unitBump ℓ : ℂ))) :=
    integrable_unitBump.ofReal.continuous_fourier
  have heq : fourierWaveReal unitBump =
      fun k : ℝ ↦ 𝓕 (fun ℓ : ℝ ↦ (unitBump ℓ : ℂ)) (-(k / (2 * Real.pi))) := by
    ext k
    rw [fourierWaveReal_def, fourierWave_eq_fourierIntegral]
  rw [heq]
  exact hcontF.comp ((continuous_id.div_const (2 * Real.pi)).neg)

/-- As $n \to \infty$, $\mathrm{Re}\,\widehat{\theta_{n+1}}(k) \to 1$ for every $k \in \mathbb{R}$
(`main.tex` line 776). -/
theorem tendsto_re_fourierWaveReal_mollifierKernel_atTop (k : ℝ) :
    Tendsto (fun n : ℕ ↦ (fourierWaveReal (mollifierKernel n) k).re) atTop (𝓝 1) := by
  have harg : Tendsto (fun n : ℕ ↦ k / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0 : (fourierWaveReal unitBump 0).re = 1 := by
    rw [fourierWaveReal_zero, integral_unitBump, Complex.ofReal_one, Complex.one_re]
  rw [← h0]
  have hcont : Continuous fun y : ℝ ↦ (fourierWaveReal unitBump y).re :=
    Complex.continuous_re.comp continuous_fourierWaveReal_unitBump
  exact (hcont.tendsto 0).comp harg |>.congr fun n ↦ by
    rw [Function.comp_apply, fourierWaveReal_mollifierKernel_eq_unitBump]

/-- Fourier convolution factorization (`main.tex` line 759):
$\widehat{\theta_{n+1} * \varphi}(k) = \widehat{\theta_{n+1}}(k)\,\hat{\varphi}(k)$ for every
integrable $\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem fourierWaveReal_mollifyTestFun (n : ℕ) {φ : ℝ → ℝ} (hφ : Integrable φ) (k : ℝ) :
    fourierWaveReal (mollifyTestFun n φ) k =
      fourierWaveReal (mollifierKernel n) k * fourierWaveReal φ k := by
  let F : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * (p.1 : ℂ) * (k : ℂ)) *
      ((mollifierKernel n p.2 : ℂ) * (φ (p.1 - p.2) : ℂ))
  have hnorm_exp (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ) * (k : ℂ))‖ = 1 := by
    have harg : Complex.I * (x : ℂ) * (k : ℂ) = (((x * k : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (p.1 : ℂ) * (k : ℂ)) :=
      Complex.measurable_exp.comp
        ((measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)).mul
          measurable_const)
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (mollifierKernel n p.2 : ℂ))
        (volume.prod volume) :=
      (Complex.continuous_ofReal.comp
        ((continuous_mollifierKernel n).comp continuous_snd)).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (φ (p.1 - p.2) : ℂ))
        (volume.prod volume) :=
      hφ.ofReal.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.quasiMeasurePreserving_sub volume volume)
    exact h1.aestronglyMeasurable.mul (h2.mul h3)
  have hF_int : Integrable F (volume.prod volume) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod_symm _ hF_meas.eNorm]
    have hinner (y : ℝ) :
        (∫⁻ x : ℝ, ‖F (x, y)‖ₑ) =
          ‖mollifierKernel n y‖ₑ * ∫⁻ u : ℝ, ‖φ u‖ₑ := by
      have hpoint (x : ℝ) : ‖F (x, y)‖ₑ = ‖mollifierKernel n y‖ₑ * ‖φ (x - y)‖ₑ := by
        simp only [F, ← ofReal_norm, norm_mul, hnorm_exp x, one_mul, Complex.norm_real]
        exact ENNReal.ofReal_mul (norm_nonneg _)
      simp_rw [hpoint]
      have hm : AEMeasurable (fun x : ℝ ↦ ‖φ (x - y)‖ₑ) volume :=
        hφ.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
          (MeasureTheory.measurePreserving_sub_right volume y).quasiMeasurePreserving
      rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun u : ℝ ↦ ‖φ u‖ₑ) y]
    simp_rw [hinner]
    rw [lintegral_mul_const'' _ (integrable_mollifierKernel n).aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top (integrable_mollifierKernel n).2 hφ.2
  rw [fourierWaveReal_def, fourierWave_def]
  have hlhs : (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) •
        (mollifyTestFun n φ x : ℂ)) = fun x : ℝ ↦ ∫ y : ℝ, F (x, y) := by
    ext x
    rw [smul_eq_mul, mollifyTestFun_def, ← integral_complex_ofReal, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [F, Complex.ofReal_mul])
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs (y : ℝ) :
      (∫ x : ℝ, F (x, y)) =
        (Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) • (mollifierKernel n y : ℂ)) *
          fourierWaveReal φ k := by
    have hsplit (x : ℝ) :
        F (x, y) =
          (Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) * (mollifierKernel n y : ℂ)) *
            (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (k : ℂ)) • (φ (x - y) : ℂ)) := by
      simp only [F, smul_eq_mul]
      have hexp : Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) =
          Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) *
            Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (k : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    simp_rw [hsplit]
    rw [integral_const_mul,
      integral_sub_right_eq_self
        (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (k : ℂ)) • (φ u : ℂ)) y,
      smul_eq_mul, ← fourierWave_def, ← fourierWaveReal_def]
  simp_rw [hrhs]
  rw [integral_mul_const, ← fourierWave_def, ← fourierWaveReal_def]

/-- Real-part factorization (`main.tex` line 759):
$\mathrm{Re}\,\widehat{\varphi_n}(k) = \mathrm{Re}\,\widehat{\theta_{n+1}}(k)\,
\mathrm{Re}\,\hat{\varphi}(k)$. -/
theorem re_fourierWaveReal_mollifyTestFun (n : ℕ) {φ : ℝ → ℝ} (hφ : Integrable φ) (k : ℝ) :
    (fourierWaveReal (mollifyTestFun n φ) k).re =
      (fourierWaveReal (mollifierKernel n) k).re * (fourierWaveReal φ k).re := by
  rw [fourierWaveReal_mollifyTestFun n hφ k, Complex.mul_re,
    im_fourierWaveReal_mollifierKernel n k, zero_mul, sub_zero]

/-- Pointwise domination $|\mathrm{Re}\,\widehat{\varphi_n}(k)| \le |\mathrm{Re}\,\hat{\varphi}(k)|$
(`main.tex` line 774). -/
theorem abs_re_fourierWaveReal_mollifyTestFun_le (n : ℕ) {φ : ℝ → ℝ} (hφ : Integrable φ)
    (k : ℝ) :
    |(fourierWaveReal (mollifyTestFun n φ) k).re| ≤ |(fourierWaveReal φ k).re| := by
  rw [re_fourierWaveReal_mollifyTestFun n hφ k, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_re_fourierWaveReal_mollifierKernel_le_one n k)

/-- Dominated convergence of regularized Fourier series over any countable index type (`main.tex`
lines 773--780): if $\sum_i |\mathrm{Re}\,\hat{\varphi}(\omega_i)| < \infty$, then
$\sum_i \mathrm{Re}\,\widehat{\varphi_n}(\omega_i) \to \sum_i \mathrm{Re}\,\hat{\varphi}(\omega_i)$
as $n \to \infty$. -/
theorem tendsto_tsum_re_fourierWaveReal_mollifyTestFun_atTop {ι : Type*} {φ : ℝ → ℝ}
    (hφ : Integrable φ) {freq : ι → ℝ}
    (hsumm : Summable fun i : ι ↦ |(fourierWaveReal φ (freq i)).re|) :
    Tendsto (fun n : ℕ ↦ ∑' i : ι, (fourierWaveReal (mollifyTestFun n φ) (freq i)).re)
      atTop (𝓝 (∑' i : ι, (fourierWaveReal φ (freq i)).re)) := by
  refine tendsto_tsum_of_dominated_convergence hsumm (fun i ↦ ?_)
    (Filter.Eventually.of_forall fun n i ↦ ?_)
  · simp_rw [re_fourierWaveReal_mollifyTestFun _ hφ (freq i)]
    simpa [one_mul] using
      (tendsto_re_fourierWaveReal_mollifierKernel_atTop (freq i)).mul_const
        (fourierWaveReal φ (freq i)).re
  · rw [Real.norm_eq_abs]
    exact abs_re_fourierWaveReal_mollifyTestFun_le n hφ (freq i)

end MollifierRegularization

end Papers.arxiv_2002_02911
