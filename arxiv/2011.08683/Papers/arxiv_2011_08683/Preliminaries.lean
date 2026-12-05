module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Precious Ugo Abara, Sandra Hirche, "Fisher
   Information of a Family of Generalized Normal Distributions", arXiv:2011.08683 (v1),
   https://arxiv.org/abs/2011.08683. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaMultifactorial
public import PaperLib.Data.Nat.MultiFactorial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.GeneralizedNormal.Moments
public import TauCeti.Probability.Distributions.GeneralizedNormal.Relations
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.GeneralizedNormal.Affine

/-!
# Preliminaries: Regular Log-Likelihoods, Generalized Normal Moments, and Multifactorial Gamma Laws

Formalizes Section I (Introduction) and Section II (Preliminaries) of Precious Ugo Abara and
Sandra Hirche, *Fisher Information of a Family of Generalized Normal Distributions*
(`arXiv:2011.08683v1`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Section I (Eqs. (1)–(2))**: density normalization
  $\int f(x, \theta)\,\mathrm{d}\mu(x) = 1$, score definition $\partial_\theta \log f(x, \theta)$,
  derivation of $\mathbb{E}[\partial_\theta \log f(X, \theta)] = 0$ from differentiating
  $\int f(x, \theta)\,\mathrm{d}\mu(x) = 1$ under the integral sign (both abstractly via
  `HasDerivAt` and concretely via dominated convergence), and derivation of the second-derivative
  Fisher information identity $\mathrm{Var}(\partial_\theta \log f(X, \theta)) =
  \mathbb{E}[(\partial_\theta \log f(X, \theta))^2] =
  -\mathbb{E}[\partial_\theta^2 \log f(X, \theta)]$ from second-order differentiation under the
  integral sign.
- **Section II (Eq. (3))**: zero-mean generalized
  normal density and measure via `TauCeti.Probability.generalizedNormalPDFReal` and
  `TauCeti.Probability.generalizedNormalMeasure`, `Real.Gamma` and `Complex.Gamma` factorial and
  Euler-integral representations, symmetry, special cases $\beta = 1$ (Laplace,
  `TauCeti.Probability.laplaceMeasure`) and $\beta = 2$ (Gaussian,
  `ProbabilityTheory.gaussianReal`), and pointwise convergence as $\beta \to \infty$ inside
  $(-\theta, \theta)$, outside $[-\theta, \theta]$, at the boundary $|x| = \theta$ (to
  $(2\theta e)^{-1}$), and almost everywhere to `uniformPDFReal (-\theta) \theta`.
- **Section II, Moments Lemma**: existence and finiteness of absolute moments $\mathbb{E}[|X|^k]$
  for $k > -1$, and even/odd plain central moments $\mathbb{E}[X^k]$ for all $k \in \mathbb{N}$
  both on `generalizedNormalMeasure 0 \theta \beta` and for random variables satisfying
  `ProbabilityTheory.HasLaw`.
- **Section II, Multifactorial Gamma Lemma (Eq. (4))**: faithful
  paper recall of `Nat.multiFactorial` and `Real.Gamma_add_one_div_eq_multiFactorial` from
  `PaperLib.Data.Nat.MultiFactorial` and
  `PaperLib.Analysis.SpecialFunctions.GammaMultifactorial`.

## Main declarations

- `Papers.arxiv_2011_08683.logDensityScore`,
  `Papers.arxiv_2011_08683.logDensitySecondDeriv`,
  `Papers.arxiv_2011_08683.integral_logDensityScore_mul_eq_zero_of_hasDerivAt`,
  `Papers.arxiv_2011_08683.integral_logDensityScore_mul_eq_zero_of_dominated`,
  `Papers.arxiv_2011_08683.integral_sq_logDensityScore_eq_neg_integral_secondDeriv_of_hasDerivAt`,
  `Papers.arxiv_2011_08683.integral_sq_logDensityScore_eq_neg_integral_secondDeriv_of_dominated`,
  `Papers.arxiv_2011_08683.variance_logDensityScore_withDensity_eq_neg_integral_secondDeriv`.
- `Papers.arxiv_2011_08683.generalizedNormalPDFReal_zero_eq`,
  `Papers.arxiv_2011_08683.integral_generalizedNormalPDFReal_zero_eq_one`,
  `Papers.arxiv_2011_08683.tendsto_generalizedNormalPDFReal_zero_atTop_of_abs_lt`,
  `Papers.arxiv_2011_08683.tendsto_generalizedNormalPDFReal_zero_atTop_of_lt_abs`,
  `Papers.arxiv_2011_08683.tendsto_generalizedNormalPDFReal_zero_atTop_of_abs_eq`,
  `Papers.arxiv_2011_08683.tendsto_generalizedNormalPDFReal_zero_atTop_uniformPDFReal`,
  `Papers.arxiv_2011_08683.ae_tendsto_generalizedNormalPDFReal_zero_atTop_uniformPDFReal`.
- `Papers.arxiv_2011_08683.integrable_abs_rpow_generalizedNormalMeasure_zero_iff`,
  `Papers.arxiv_2011_08683.integral_abs_rpow_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.integrable_abs_rpow_of_hasLaw_generalizedNormalMeasure_zero_iff`,
  `Papers.arxiv_2011_08683.integral_abs_rpow_of_hasLaw_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.integrable_pow_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.integral_pow_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.integrable_pow_of_hasLaw_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.integral_pow_of_hasLaw_generalizedNormalMeasure_zero`.
- `Papers.arxiv_2011_08683.multiFactorial`,
  `Papers.arxiv_2011_08683.multiFactorial_mul_sub_pred_eq_prod`,
  `Papers.arxiv_2011_08683.Gamma_add_one_div_eq_prod`,
  `Papers.arxiv_2011_08683.Gamma_add_one_div_eq_multiFactorial`.

## Source correspondence

- `fisher.tex` (`arXiv:2011.08683v1`):
  - Eq. (1) (lines 118–121): `integral_generalizedNormalPDFReal_zero_eq_one`.
  - Unnumbered expected-score equation (lines 122–125):
    `integral_deriv_eq_zero_of_hasDerivAt_integral`,
    `integral_logDensityScore_mul_eq_zero_of_hasDerivAt`,
    `integral_logDensityScore_mul_eq_zero_of_dominated`,
    `integral_logDensityScore_withDensity_eq_zero`,
    `integral_logDensityScore_mul_eq_zero`.
  - Eq. (2) (lines 127–134):
    `integral_secondDeriv_eq_zero_of_hasDerivAt_integral`,
    `integral_sq_logDensityScore_eq_neg_integral_secondDeriv_of_hasDerivAt`,
    `integral_sq_logDensityScore_eq_neg_integral_secondDeriv_of_dominated`,
    `integral_sq_logDensityScore_withDensity_eq_neg_integral_secondDeriv`,
    `variance_logDensityScore_withDensity_eq_neg_integral_secondDeriv`,
    `integral_sq_logDensityScore_eq_neg_integral_secondDeriv`.
  - Eq. (3) (lines 138–158):
    `generalizedNormalPDFReal_zero_eq`, `Gamma_natCast_eq_factorial_sub_one`,
    `Gamma_eq_integral_of_pos`, `complex_Gamma_natCast_eq_factorial_sub_one`,
    `complex_Gamma_eq_integral_of_re_pos`, `generalizedNormalPDFReal_zero_neg`,
    `generalizedNormalMeasure_zero_one_eq_laplaceMeasure`,
    `generalizedNormalMeasure_zero_two_eq_gaussianReal`,
    `tendsto_generalizedNormalPDFReal_zero_atTop_of_abs_lt`,
    `tendsto_generalizedNormalPDFReal_zero_atTop_of_lt_abs`,
    `tendsto_generalizedNormalPDFReal_zero_atTop_of_abs_eq`,
    `tendsto_generalizedNormalPDFReal_zero_atTop_uniformPDFReal`,
    `ae_tendsto_generalizedNormalPDFReal_zero_atTop_uniformPDFReal`.
  - Lemma 1 (Moments, lines 159–168):
    `integrable_abs_rpow_generalizedNormalMeasure_zero_iff`,
    `integral_abs_rpow_generalizedNormalMeasure_zero`,
    `integrable_abs_rpow_of_hasLaw_generalizedNormalMeasure_zero_iff`,
    `integral_abs_rpow_of_hasLaw_generalizedNormalMeasure_zero`,
    `integrable_pow_generalizedNormalMeasure_zero`,
    `integral_pow_generalizedNormalMeasure_zero`,
    `integrable_pow_of_hasLaw_generalizedNormalMeasure_zero`,
    `integral_pow_of_hasLaw_generalizedNormalMeasure_zero`.
  - Lemma 2 (Eq. (4), lines 169–183):
    `multiFactorial`, `multiFactorial_mul_sub_pred_eq_prod`, `Gamma_add_one_div_eq_prod`,
    `Gamma_add_one_div_eq_multiFactorial`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2011_08683

/-! ### Section I: Score and Second-Derivative Representation of Fisher Information -/

section PointwiseLogLikelihood

variable {Ω : Type*}

/-- Pointwise parametric score $\frac{\partial}{\partial \theta} \log f(x, \theta)$ of a density
family $f : \Omega \to \mathbb{R} \to \mathbb{R}$ with respect to the parameter $\theta$. -/
noncomputable def logDensityScore (f : Ω → ℝ → ℝ) (x : Ω) (θ : ℝ) : ℝ :=
  deriv (fun t ↦ Real.log (f x t)) θ

/-- Definitional unfolding of `logDensityScore`. -/
lemma logDensityScore_def (f : Ω → ℝ → ℝ) (x : Ω) (θ : ℝ) :
    logDensityScore f x θ = deriv (fun t ↦ Real.log (f x t)) θ := by
  rfl

/-- Pointwise second partial derivative $\frac{\partial^2}{\partial \theta^2} \log f(x, \theta)$ of
the log-density with respect to $\theta$. -/
noncomputable def logDensitySecondDeriv (f : Ω → ℝ → ℝ) (x : Ω) (θ : ℝ) : ℝ :=
  deriv (fun t ↦ deriv (fun s ↦ Real.log (f x s)) t) θ

/-- Definitional unfolding of `logDensitySecondDeriv`. -/
lemma logDensitySecondDeriv_def (f : Ω → ℝ → ℝ) (x : Ω) (θ : ℝ) :
    logDensitySecondDeriv f x θ = deriv (fun t ↦ deriv (fun s ↦ Real.log (f x s)) t) θ := by
  rfl

/-- Pointwise first derivative of $\theta \mapsto \log f(x, \theta)$ when $f(x, \theta) \neq 0$. -/
theorem hasDerivAt_log_density {f : Ω → ℝ → ℝ} {x : Ω} {θ f' : ℝ}
    (hf : HasDerivAt (f x) f' θ) (hne : f x θ ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (f x t)) (f' / f x θ) θ :=
  hf.log hne

/-- Evaluation of `logDensityScore f x θ` as $\frac{\partial_\theta f(x, \theta)}{f(x, \theta)}$
when $f(x, \cdot)$ is differentiable at $\theta$ and $f(x, \theta) \neq 0$. -/
theorem logDensityScore_eq_div {f : Ω → ℝ → ℝ} {x : Ω} {θ : ℝ}
    (hd : DifferentiableAt ℝ (f x) θ) (hne : f x θ ≠ 0) :
    logDensityScore f x θ = deriv (f x) θ / f x θ :=
  (hd.hasDerivAt.log hne).deriv

/-- Multiplying the score by the density recovers the parameter derivative
$\partial_\theta f(x, \theta)$. -/
theorem logDensityScore_mul_self {f : Ω → ℝ → ℝ} {x : Ω} {θ : ℝ}
    (hd : DifferentiableAt ℝ (f x) θ) (hne : f x θ ≠ 0) :
    logDensityScore f x θ * f x θ = deriv (f x) θ := by
  rw [logDensityScore_eq_div hd hne, div_mul_cancel₀ _ hne]

/-- Pointwise second derivative of $\theta \mapsto \log f(x, \theta)$ in terms of the first and
second parameter derivatives of $f(x, \cdot)$. -/
theorem hasDerivAt_logDensityScore {f : Ω → ℝ → ℝ} {x : Ω} {θ f' f'' : ℝ}
    (hdiff : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (f x) t)
    (hf : HasDerivAt (f x) f' θ) (hf' : HasDerivAt (deriv (f x)) f'' θ) (hne : f x θ ≠ 0) :
    HasDerivAt (logDensityScore f x) (f'' / f x θ - (f' / f x θ) ^ 2) θ := by
  have hne_nhds : ∀ᶠ t in 𝓝 θ, f x t ≠ 0 := hf.continuousAt.eventually_ne hne
  have heq : logDensityScore f x =ᶠ[𝓝 θ] fun t ↦ deriv (f x) t / f x t := by
    filter_upwards [hdiff, hne_nhds] with t ht ht_ne
    exact logDensityScore_eq_div ht ht_ne
  have hquot : HasDerivAt (fun t ↦ deriv (f x) t / f x t)
      ((f'' * f x θ - deriv (f x) θ * f') / f x θ ^ 2) θ :=
    hf'.div hf hne
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hf.deriv]
  field_simp [hne]

/-- Pointwise identity $(\partial_\theta^2 \log f(x, \theta)) f(x, \theta) =
\partial_\theta^2 f(x, \theta) - (\partial_\theta \log f(x, \theta))^2 f(x, \theta)$. -/
theorem logDensitySecondDeriv_mul_self {f : Ω → ℝ → ℝ} {x : Ω} {θ : ℝ}
    (hdiff : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (f x) t)
    (hd2 : DifferentiableAt ℝ (deriv (f x)) θ) (hne : f x θ ≠ 0) :
    logDensitySecondDeriv f x θ * f x θ =
      deriv (deriv (f x)) θ - logDensityScore f x θ ^ 2 * f x θ := by
  have hd1 : DifferentiableAt ℝ (f x) θ := hdiff.self_of_nhds
  have h2 := (hasDerivAt_logDensityScore hdiff hd1.hasDerivAt hd2.hasDerivAt hne).deriv
  change logDensitySecondDeriv f x θ = _ at h2
  rw [h2, logDensityScore_eq_div hd1 hne]
  field_simp [hne]

end PointwiseLogLikelihood

section IntegralLogLikelihood

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Differentiating $\int f(x, t)\,\mathrm{d}\mu(x) = 1$ under the integral sign yields
$\int \partial_\theta f(x, \theta)\,\mathrm{d}\mu(x) = 0$. -/
theorem integral_deriv_eq_zero_of_hasDerivAt_integral {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1)
    (hderiv : HasDerivAt (fun t ↦ ∫ x, f x t ∂μ) (∫ x, deriv (f x) θ ∂μ) θ) :
    ∫ x, deriv (f x) θ ∂μ = 0 := by
  have hconst : HasDerivAt (fun t ↦ ∫ x, f x t ∂μ) 0 θ :=
    (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hmass
  exact hderiv.unique hconst

/-- **Vanishing expected score under integral differentiation**: if $f(x, \cdot)$ is a.e.
differentiable at $\theta$ with $f(x, \theta) \neq 0$ and $\int \partial_\theta f = 0$, then
$\int (\partial_\theta \log f(x, \theta)) f(x, \theta)\,\mathrm{d}\mu(x) = 0$. -/
theorem integral_logDensityScore_mul_eq_zero {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ (f x) θ ∧ f x θ ≠ 0)
    (hint : ∫ x, deriv (f x) θ ∂μ = 0) :
    ∫ x, logDensityScore f x θ * f x θ ∂μ = 0 := by
  rw [integral_congr_ae (hd.mono fun x hx ↦ logDensityScore_mul_self hx.1 hx.2), hint]

/-- **Vanishing expected score derived from Eq. `(1)`** ($\int f(x, t)\,\mathrm{d}\mu(x) = 1$)
via a `HasDerivAt` interchange hypothesis at $\theta$. -/
theorem integral_logDensityScore_mul_eq_zero_of_hasDerivAt {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ (f x) θ ∧ f x θ ≠ 0)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1)
    (hderiv : HasDerivAt (fun t ↦ ∫ x, f x t ∂μ) (∫ x, deriv (f x) θ ∂μ) θ) :
    ∫ x, logDensityScore f x θ * f x θ ∂μ = 0 :=
  integral_logDensityScore_mul_eq_zero hd
    (integral_deriv_eq_zero_of_hasDerivAt_integral hmass hderiv)

/-- **Vanishing expected score via dominated convergence** from Eq. `(1)`
($\int f(x, t)\,\mathrm{d}\mu(x) = 1$). -/
theorem integral_logDensityScore_mul_eq_zero_of_dominated {f : Ω → ℝ → ℝ} {θ : ℝ}
    {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 θ)
    (hF_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hF_int : Integrable (fun x ↦ f x θ) μ)
    (hF'_meas : AEStronglyMeasurable (fun x ↦ deriv (f x) θ) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ t ∈ s, ‖deriv (f x) t‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ t ∈ s, DifferentiableAt ℝ (f x) t)
    (hne : ∀ᵐ x ∂μ, f x θ ≠ 0)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1) :
    HasDerivAt (fun t ↦ ∫ x, f x t ∂μ) (∫ x, deriv (f x) θ ∂μ) θ ∧
      ∫ x, logDensityScore f x θ * f x θ ∂μ = 0 := by
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x ↦ f x t)
    (F' := fun t x ↦ deriv (f x) t) hs hF_meas hF_int hF'_meas h_bound hbound_int
    (h_diff.mono fun x hx t ht ↦ (hx t ht).hasDerivAt)
  have hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ (f x) θ ∧ f x θ ≠ 0 :=
    (h_diff.and hne).mono fun x ⟨hx, h0⟩ ↦ ⟨hx θ (mem_of_mem_nhds hs), h0⟩
  exact ⟨hdom.2, integral_logDensityScore_mul_eq_zero_of_hasDerivAt hd hmass hdom.2⟩

/-- Differentiating $\int f(x, t)\,\mathrm{d}\mu(x) = 1$ twice under the integral sign yields
$\int \partial_\theta^2 f(x, \theta)\,\mathrm{d}\mu(x) = 0$. -/
theorem integral_secondDeriv_eq_zero_of_hasDerivAt_integral {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1)
    (hderiv1 : ∀ᶠ t in 𝓝 θ, HasDerivAt (fun s ↦ ∫ x, f x s ∂μ) (∫ x, deriv (f x) t ∂μ) t)
    (hderiv2 : HasDerivAt (fun t ↦ ∫ x, deriv (f x) t ∂μ)
      (∫ x, deriv (deriv (f x)) θ ∂μ) θ) :
    ∫ x, deriv (deriv (f x)) θ ∂μ = 0 := by
  have hfirst : ∀ᶠ t in 𝓝 θ, ∫ x, deriv (f x) t ∂μ = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hmass, hderiv1] with t hmass_t hd_t
    exact integral_deriv_eq_zero_of_hasDerivAt_integral hmass_t hd_t
  have hconst : HasDerivAt (fun t ↦ ∫ x, deriv (f x) t ∂μ) 0 θ :=
    (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hfirst
  exact hderiv2.unique hconst

/-- **Second-derivative representation of Fisher information** from $\int \partial_\theta^2 f = 0$.
-/
theorem integral_sq_logDensityScore_eq_neg_integral_secondDeriv {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hreg : ∀ᵐ x ∂μ, (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (f x) t) ∧
      DifferentiableAt ℝ (deriv (f x)) θ ∧ f x θ ≠ 0)
    (hint_d2 : Integrable (fun x ↦ deriv (deriv (f x)) θ) μ)
    (hint_sq : Integrable (fun x ↦ logDensityScore f x θ ^ 2 * f x θ) μ)
    (hzero : ∫ x, deriv (deriv (f x)) θ ∂μ = 0) :
    ∫ x, logDensityScore f x θ ^ 2 * f x θ ∂μ =
      -∫ x, logDensitySecondDeriv f x θ * f x θ ∂μ := by
  have hcongr : (fun x ↦ logDensitySecondDeriv f x θ * f x θ) =ᵐ[μ]
      fun x ↦ deriv (deriv (f x)) θ - logDensityScore f x θ ^ 2 * f x θ :=
    hreg.mono fun x ⟨h1, h2, h3⟩ ↦ logDensitySecondDeriv_mul_self h1 h2 h3
  rw [integral_congr_ae hcongr, integral_sub hint_d2 hint_sq, hzero, zero_sub, neg_neg]

/-- **Second-derivative representation derived from differentiating Eq. `(1)` twice** via
`HasDerivAt` interchange hypotheses. -/
theorem integral_sq_logDensityScore_eq_neg_integral_secondDeriv_of_hasDerivAt
    {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hreg : ∀ᵐ x ∂μ, (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (f x) t) ∧
      DifferentiableAt ℝ (deriv (f x)) θ ∧ f x θ ≠ 0)
    (hint_d2 : Integrable (fun x ↦ deriv (deriv (f x)) θ) μ)
    (hint_sq : Integrable (fun x ↦ logDensityScore f x θ ^ 2 * f x θ) μ)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1)
    (hderiv1 : ∀ᶠ t in 𝓝 θ, HasDerivAt (fun s ↦ ∫ x, f x s ∂μ) (∫ x, deriv (f x) t ∂μ) t)
    (hderiv2 : HasDerivAt (fun t ↦ ∫ x, deriv (f x) t ∂μ)
      (∫ x, deriv (deriv (f x)) θ ∂μ) θ) :
    ∫ x, logDensityScore f x θ ^ 2 * f x θ ∂μ =
      -∫ x, logDensitySecondDeriv f x θ * f x θ ∂μ :=
  integral_sq_logDensityScore_eq_neg_integral_secondDeriv hreg hint_d2 hint_sq
    (integral_secondDeriv_eq_zero_of_hasDerivAt_integral hmass hderiv1 hderiv2)

/-- **Second-derivative representation via dominated convergence** from differentiating Eq. `(1)`
($\int f(x, t)\,\mathrm{d}\mu(x) = 1$) twice under the integral sign. -/
theorem integral_sq_logDensityScore_eq_neg_integral_secondDeriv_of_dominated
    {f : Ω → ℝ → ℝ} {θ : ℝ} {s : Set ℝ} {bound1 bound2 : Ω → ℝ}
    (hs : s ∈ 𝓝 θ)
    (hF_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hF_int : ∀ᶠ t in 𝓝 θ, Integrable (fun x ↦ f x t) μ)
    (hF'_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (fun x ↦ deriv (f x) t) μ)
    (h_bound1 : ∀ᵐ x ∂μ, ∀ t ∈ s, ‖deriv (f x) t‖ ≤ bound1 x)
    (hbound1_int : Integrable bound1 μ)
    (hF'_int : Integrable (fun x ↦ deriv (f x) θ) μ)
    (hF''_meas : AEStronglyMeasurable (fun x ↦ deriv (deriv (f x)) θ) μ)
    (h_bound2 : ∀ᵐ x ∂μ, ∀ t ∈ s, ‖deriv (deriv (f x)) t‖ ≤ bound2 x)
    (hbound2_int : Integrable bound2 μ)
    (h_diff1 : ∀ᵐ x ∂μ, ∀ t ∈ s, DifferentiableAt ℝ (f x) t)
    (h_diff2 : ∀ᵐ x ∂μ, ∀ t ∈ s, DifferentiableAt ℝ (deriv (f x)) t)
    (hne : ∀ᵐ x ∂μ, f x θ ≠ 0)
    (hint_sq : Integrable (fun x ↦ logDensityScore f x θ ^ 2 * f x θ) μ)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1) :
    (∀ᶠ t in 𝓝 θ, HasDerivAt (fun r ↦ ∫ x, f x r ∂μ) (∫ x, deriv (f x) t ∂μ) t) ∧
      HasDerivAt (fun t ↦ ∫ x, deriv (f x) t ∂μ) (∫ x, deriv (deriv (f x)) θ ∂μ) θ ∧
      ∫ x, logDensityScore f x θ ^ 2 * f x θ ∂μ =
        -∫ x, logDensitySecondDeriv f x θ * f x θ ∂μ := by
  obtain ⟨u, hus, hu_open, hθu⟩ := mem_nhds_iff.mp hs
  have hu_nhds : u ∈ 𝓝 θ := hu_open.mem_nhds hθu
  have hderiv1 : ∀ᶠ t in 𝓝 θ,
      HasDerivAt (fun r ↦ ∫ x, f x r ∂μ) (∫ x, deriv (f x) t ∂μ) t := by
    filter_upwards [hu_nhds, eventually_eventually_nhds.mpr hF_meas, hF_int, hF'_meas] with
      t htu ht_meas ht_int ht'_meas
    have hs_t : s ∈ 𝓝 t := Filter.mem_of_superset (hu_open.mem_nhds htu) hus
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun r x ↦ f x r)
      (F' := fun r x ↦ deriv (f x) r) hs_t ht_meas ht_int ht'_meas h_bound1 hbound1_int
      (h_diff1.mono fun x hx r hr ↦ (hx r hr).hasDerivAt)).2
  have hdom2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ deriv (f x) t) (F' := fun t x ↦ deriv (deriv (f x)) t)
    hs hF'_meas hF'_int hF''_meas h_bound2 hbound2_int
    (h_diff2.mono fun x hx t ht ↦ (hx t ht).hasDerivAt)
  have hreg : ∀ᵐ x ∂μ, (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (f x) t) ∧
      DifferentiableAt ℝ (deriv (f x)) θ ∧ f x θ ≠ 0 := by
    filter_upwards [h_diff1, h_diff2, hne] with x hx1 hx2 h0
    refine ⟨?_, hx2 θ (mem_of_mem_nhds hs), h0⟩
    filter_upwards [hs] with t ht
    exact hx1 t ht
  exact ⟨hderiv1, hdom2.2,
    integral_sq_logDensityScore_eq_neg_integral_secondDeriv_of_hasDerivAt
      hreg hdom2.1 hint_sq hmass hderiv1 hdom2.2⟩

/-- Expected score equals zero under the density measure `μ.withDensity (ENNReal.ofReal ∘ f · θ)`.
-/
theorem integral_logDensityScore_withDensity_eq_zero {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hρ : AEMeasurable (fun x ↦ f x θ) μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ f x θ)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ (f x) θ ∧ f x θ ≠ 0)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1)
    (hderiv : HasDerivAt (fun t ↦ ∫ x, f x t ∂μ) (∫ x, deriv (f x) θ ∂μ) θ) :
    ∫ x, logDensityScore f x θ ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x θ))) = 0 := by
  rw [integral_withDensity_ofReal hρ hnn]
  simp_rw [smul_eq_mul, mul_comm (f _ θ)]
  exact integral_logDensityScore_mul_eq_zero_of_hasDerivAt hd hmass hderiv

/-- Score second moment equals negative expected second derivative under `μ.withDensity`. -/
theorem integral_sq_logDensityScore_withDensity_eq_neg_integral_secondDeriv
    {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hρ : AEMeasurable (fun x ↦ f x θ) μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ f x θ)
    (hreg : ∀ᵐ x ∂μ, (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (f x) t) ∧
      DifferentiableAt ℝ (deriv (f x)) θ ∧ f x θ ≠ 0)
    (hint_d2 : Integrable (fun x ↦ deriv (deriv (f x)) θ) μ)
    (hint_sq : Integrable (fun x ↦ logDensityScore f x θ ^ 2 * f x θ) μ)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1)
    (hderiv1 : ∀ᶠ t in 𝓝 θ, HasDerivAt (fun s ↦ ∫ x, f x s ∂μ) (∫ x, deriv (f x) t ∂μ) t)
    (hderiv2 : HasDerivAt (fun t ↦ ∫ x, deriv (f x) t ∂μ)
      (∫ x, deriv (deriv (f x)) θ ∂μ) θ) :
    ∫ x, logDensityScore f x θ ^ 2 ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x θ))) =
      -∫ x, logDensitySecondDeriv f x θ ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x θ))) := by
  rw [integral_withDensity_ofReal hρ hnn, integral_withDensity_ofReal hρ hnn]
  simp_rw [smul_eq_mul, mul_comm (f _ θ)]
  exact integral_sq_logDensityScore_eq_neg_integral_secondDeriv_of_hasDerivAt
    hreg hint_d2 hint_sq hmass hderiv1 hderiv2

/-- **Score variance equals negative expected second derivative** under `μ.withDensity`, linking
the variance definition of Fisher information to Eq. `(2)`. -/
theorem variance_logDensityScore_withDensity_eq_neg_integral_secondDeriv
    {f : Ω → ℝ → ℝ} {θ : ℝ}
    (hρ : AEMeasurable (fun x ↦ f x θ) μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ f x θ)
    (hmeas : AEMeasurable (fun x ↦ logDensityScore f x θ)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x θ))))
    (hreg : ∀ᵐ x ∂μ, (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (f x) t) ∧
      DifferentiableAt ℝ (deriv (f x)) θ ∧ f x θ ≠ 0)
    (hint_d2 : Integrable (fun x ↦ deriv (deriv (f x)) θ) μ)
    (hint_sq : Integrable (fun x ↦ logDensityScore f x θ ^ 2 * f x θ) μ)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f x t ∂μ = 1)
    (hderiv1 : ∀ᶠ t in 𝓝 θ, HasDerivAt (fun s ↦ ∫ x, f x s ∂μ) (∫ x, deriv (f x) t ∂μ) t)
    (hderiv2 : HasDerivAt (fun t ↦ ∫ x, deriv (f x) t ∂μ)
      (∫ x, deriv (deriv (f x)) θ ∂μ) θ) :
    variance (fun x ↦ logDensityScore f x θ)
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x θ))) =
      -∫ x, logDensitySecondDeriv f x θ
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x θ))) := by
  have hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ (f x) θ ∧ f x θ ≠ 0 :=
    hreg.mono fun x ⟨h1, _, h3⟩ ↦ ⟨h1.self_of_nhds, h3⟩
  rw [variance_of_integral_eq_zero hmeas
    (integral_logDensityScore_withDensity_eq_zero hρ hnn hd hmass hderiv1.self_of_nhds)]
  exact integral_sq_logDensityScore_withDensity_eq_neg_integral_secondDeriv
    hρ hnn hreg hint_d2 hint_sq hmass hderiv1 hderiv2

end IntegralLogLikelihood

/-! ### Section II: Zero-Mean Generalized Normal Distribution, Gamma Function, and Special Cases -/

section GeneralizedNormalPreliminaries

/-- Explicit formula for the zero-mean generalized normal density: for $\theta > 0$ and
$\beta > 0$,
$f(x, \theta) = \frac{\beta}{2\theta\Gamma(1/\beta)} \exp(-|x|^\beta / \theta^\beta)$. -/
theorem generalizedNormalPDFReal_zero_eq {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (x : ℝ) :
    generalizedNormalPDFReal 0 θ β x =
      β / (2 * θ * Real.Gamma (1 / β)) * Real.exp (-|x| ^ β / θ ^ β) := by
  rw [generalizedNormalPDFReal_of_pos hθ hβ, sub_zero, one_div, abs_div, abs_of_pos hθ,
    Real.div_rpow (abs_nonneg x) hθ.le, neg_div]

/-- Normalization of the zero-mean generalized normal density: for $\theta > 0$ and $\beta > 0$,
$\int_{\mathbb{R}} f(x, \theta)\,\mathrm{d}x = 1$. -/
theorem integral_generalizedNormalPDFReal_zero_eq_one {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    ∫ x, generalizedNormalPDFReal 0 θ β x = 1 :=
  integral_generalizedNormalPDFReal_eq_one hθ hβ 0

/-- At positive integer arguments $z = n > 0$, the real Gamma function evaluates to $(n - 1)!$. -/
theorem Gamma_natCast_eq_factorial_sub_one {n : ℕ} (hn : 0 < n) :
    Real.Gamma (n : ℝ) = ((n - 1)! : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [Real.Gamma_nat_eq_factorial]

/-- For real $z > 0$, $\Gamma(z) = \int_0^\infty x^{z - 1} \exp(-x)\,\mathrm{d}x$. -/
theorem Gamma_eq_integral_of_pos {z : ℝ} (hz : 0 < z) :
    Real.Gamma z = ∫ x in Ioi (0 : ℝ), x ^ (z - 1) * Real.exp (-x) := by
  rw [Real.Gamma_eq_integral hz]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _

/-- At positive integer arguments $z = n > 0$, the complex Gamma function evaluates to
$(n - 1)!$. -/
theorem complex_Gamma_natCast_eq_factorial_sub_one {n : ℕ} (hn : 0 < n) :
    Complex.Gamma (n : ℂ) = ((n - 1)! : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [Complex.Gamma_nat_eq_factorial]

/-- For complex $z$ with $\mathrm{Re}(z) > 0$,
$\Gamma(z) = \int_0^\infty x^{z - 1} \exp(-x)\,\mathrm{d}x$. -/
theorem complex_Gamma_eq_integral_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z = ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (z - 1) * Complex.exp (-x) := by
  rw [Complex.Gamma_eq_integral hz]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- Symmetry of the zero-mean generalized normal density: $f(-x, \theta) = f(x, \theta)$. -/
theorem generalizedNormalPDFReal_zero_neg (θ β x : ℝ) :
    generalizedNormalPDFReal 0 θ β (-x) = generalizedNormalPDFReal 0 θ β x := by
  by_cases h : 0 < θ ∧ 0 < β
  · rw [generalizedNormalPDFReal_zero_eq h.1 h.2, generalizedNormalPDFReal_zero_eq h.1 h.2,
      abs_neg]
  · simp [generalizedNormalPDFReal_of_not_pos h]

/-- Special case $\beta = 1$: the zero-mean generalized normal law with shape $\beta = 1$ is the
zero-mean Laplace distribution `laplaceMeasure 0 θ`. -/
theorem generalizedNormalMeasure_zero_one_eq_laplaceMeasure (θ : ℝ) :
    generalizedNormalMeasure 0 θ 1 = laplaceMeasure 0 θ :=
  generalizedNormalMeasure_one 0 θ

/-- Special case $\beta = 2$: for $\theta > 0$, the zero-mean generalized normal law with shape
$\beta = 2$ is the zero-mean Gaussian distribution with variance $\theta^2 / 2$. -/
theorem generalizedNormalMeasure_zero_two_eq_gaussianReal {θ : ℝ} (hθ : 0 < θ) :
    generalizedNormalMeasure 0 θ 2 = gaussianReal 0 (θ ^ 2 / 2).toNNReal :=
  generalizedNormalMeasure_two hθ 0

private lemma tendsto_normConst_generalizedNormal_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun β : ℝ ↦ β / (2 * θ * Real.Gamma β⁻¹)) atTop (𝓝 (2 * θ)⁻¹) := by
  have hGamma_cont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m hm ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hinv_plus : Tendsto (fun β : ℝ ↦ β⁻¹ + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hGamma_lim : Tendsto (fun β : ℝ ↦ Real.Gamma (β⁻¹ + 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.Gamma_one] using hGamma_cont.tendsto.comp hinv_plus
  have hdenom : Tendsto (fun β : ℝ ↦ (2 * θ * Real.Gamma (β⁻¹ + 1))⁻¹) atTop (𝓝 (2 * θ)⁻¹) := by
    simpa only [mul_one] using (hGamma_lim.const_mul (2 * θ)).inv₀ (by positivity)
  refine hdenom.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hβ_inv : β⁻¹ ≠ 0 := inv_ne_zero hβ.ne'
  rw [Real.Gamma_add_one hβ_inv]
  field_simp [hθ.ne', hβ.ne', (Real.Gamma_pos_of_pos (inv_pos.mpr hβ)).ne']

/-- **Pointwise convergence to the uniform density inside $(-\theta, \theta)$**: for $\theta > 0$
and $|x| < \theta$, $\lim_{\beta \to \infty} f(x, \theta) = \frac{1}{2\theta}$. -/
theorem tendsto_generalizedNormalPDFReal_zero_atTop_of_abs_lt {θ x : ℝ}
    (hx : |x| < θ) :
    Tendsto (fun β : ℝ ↦ generalizedNormalPDFReal 0 θ β x) atTop (𝓝 (2 * θ)⁻¹) := by
  have hθ : 0 < θ := (abs_nonneg x).trans_lt hx
  have hr_lt : |x / θ| < 1 := by
    rw [abs_div, abs_of_pos hθ]
    exact (div_lt_one hθ).mpr hx
  have hrpow : Tendsto (fun β : ℝ ↦ |x / θ| ^ β) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le (abs_nonneg (x / θ)) with hr0 | hr_pos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      rw [← hr0, Real.zero_rpow hβ.ne']
    · have hlog : Real.log |x / θ| < 0 := Real.log_neg hr_pos hr_lt
      have hlin : Tendsto (fun β : ℝ ↦ β * Real.log |x / θ|) atTop atBot :=
        Tendsto.atTop_mul_const_of_neg hlog tendsto_id
      have hexp : Tendsto (fun β : ℝ ↦ Real.exp (β * Real.log |x / θ|)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      refine hexp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β _
      rw [Real.rpow_def_of_pos hr_pos, mul_comm]
  have hexp_lim : Tendsto (fun β : ℝ ↦ Real.exp (-|x / θ| ^ β)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hrpow.neg
  have hprod := (tendsto_normConst_generalizedNormal_atTop hθ).mul hexp_lim
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [generalizedNormalPDFReal_of_pos hθ hβ, sub_zero]

/-- **Pointwise convergence to $0$ outside $[-\theta, \theta]$**: for $0 < \theta < |x|$,
$\lim_{\beta \to \infty} f(x, \theta) = 0$. -/
theorem tendsto_generalizedNormalPDFReal_zero_atTop_of_lt_abs {θ x : ℝ}
    (hθ : 0 < θ) (hx : θ < |x|) :
    Tendsto (fun β : ℝ ↦ generalizedNormalPDFReal 0 θ β x) atTop (𝓝 0) := by
  have hr_gt : 1 < |x / θ| := by
    rw [abs_div, abs_of_pos hθ]
    exact (one_lt_div hθ).mpr hx
  have hr_pos : 0 < |x / θ| := zero_lt_one.trans hr_gt
  have hlog : 0 < Real.log |x / θ| := Real.log_pos hr_gt
  have hlin : Tendsto (fun β : ℝ ↦ β * Real.log |x / θ|) atTop atTop :=
    Tendsto.atTop_mul_const hlog tendsto_id
  have hrpow : Tendsto (fun β : ℝ ↦ |x / θ| ^ β) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlin).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β _
    dsimp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos hr_pos, mul_comm]
  have hexp_lim : Tendsto (fun β : ℝ ↦ Real.exp (-|x / θ| ^ β)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hrpow)
  have hprod := (tendsto_normConst_generalizedNormal_atTop hθ).mul hexp_lim
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [generalizedNormalPDFReal_of_pos hθ hβ, sub_zero]

/-- **Boundary pointwise limit at $|x| = \theta$** (matching Figure 1 at $x = \pm \theta$):
$\lim_{\beta \to \infty} f(\pm\theta, \theta) = (2\theta e)^{-1}$. -/
theorem tendsto_generalizedNormalPDFReal_zero_atTop_of_abs_eq {θ x : ℝ}
    (hθ : 0 < θ) (hx : |x| = θ) :
    Tendsto (fun β : ℝ ↦ generalizedNormalPDFReal 0 θ β x) atTop
      (𝓝 (2 * θ * Real.exp 1)⁻¹) := by
  have hconst := (tendsto_normConst_generalizedNormal_atTop hθ).mul_const (Real.exp (-1))
  have hlim_eq : (2 * θ)⁻¹ * Real.exp (-1) = (2 * θ * Real.exp 1)⁻¹ := by
    rw [Real.exp_neg, ← mul_inv]
  rw [hlim_eq] at hconst
  refine hconst.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hr : |(x - 0) / θ| = 1 := by
    rw [sub_zero, abs_div, abs_of_pos hθ, hx, div_self hθ.ne']
  rw [generalizedNormalPDFReal_of_pos hθ hβ, hr, Real.one_rpow]

/-- **Pointwise convergence to `uniformPDFReal (-θ) θ` away from the boundary $|x| = \theta$**:
for $\theta > 0$ and every $x \in \mathbb{R}$ with $|x| \neq \theta$,
$\lim_{\beta \to \infty} f(x, \theta) = \mathrm{uniformPDFReal}(-\theta, \theta, x)$. -/
theorem tendsto_generalizedNormalPDFReal_zero_atTop_uniformPDFReal {θ x : ℝ}
    (hθ : 0 < θ) (hx : |x| ≠ θ) :
    Tendsto (fun β : ℝ ↦ generalizedNormalPDFReal 0 θ β x) atTop
      (𝓝 (uniformPDFReal (-θ) θ x)) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hmem : x ∈ Ioc (-θ) θ := by
      rw [abs_lt] at hlt
      exact ⟨hlt.1, hlt.2.le⟩
    rw [uniformPDFReal_of_mem hmem, show θ - -θ = 2 * θ by ring]
    exact tendsto_generalizedNormalPDFReal_zero_atTop_of_abs_lt hlt
  · have hnotMem : x ∉ Ioc (-θ) θ := fun hmem ↦ by
      have habs : |x| ≤ θ := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
      linarith
    rw [uniformPDFReal_of_notMem hnotMem]
    exact tendsto_generalizedNormalPDFReal_zero_atTop_of_lt_abs hθ hgt

/-- **Almost-everywhere pointwise convergence to `uniformPDFReal (-θ) θ`**: for $\theta > 0$,
$\lim_{\beta \to \infty} f(x, \theta) = \mathrm{uniformPDFReal}(-\theta, \theta, x)$ for
Lebesgue-a.e. $x \in \mathbb{R}$. -/
theorem ae_tendsto_generalizedNormalPDFReal_zero_atTop_uniformPDFReal {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ x ∂volume, Tendsto (fun β : ℝ ↦ generalizedNormalPDFReal 0 θ β x) atTop
      (𝓝 (uniformPDFReal (-θ) θ x)) := by
  have hnull : volume ({-θ, θ} : Set ℝ) = 0 :=
    (Set.toFinite ({-θ, θ} : Set ℝ)).measure_zero volume
  have hae : ∀ᵐ x : ℝ ∂volume, x ∉ ({-θ, θ} : Set ℝ) := compl_mem_ae_iff.mpr (by simpa using hnull)
  filter_upwards [hae] with x hx
  have hx_ne : |x| ≠ θ := by
    intro habs
    rcases abs_eq hθ.le |>.mp habs with rfl | rfl <;> simp at hx
  exact tendsto_generalizedNormalPDFReal_zero_atTop_uniformPDFReal hθ hx_ne

/-! ### Section II, Lemma 1: Moments of the Zero-Mean Generalized Normal Distribution -/

/-- **Existence and finiteness of moments for $k > -1$** (measure form): under the zero-mean
generalized normal law with scale $\theta > 0$ and shape $\beta > 0$, $|x|^k$ is integrable if and
only if $-1 < k$. -/
theorem integrable_abs_rpow_generalizedNormalMeasure_zero_iff {θ β k : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ |x| ^ k) (generalizedNormalMeasure 0 θ β) ↔ -1 < k := by
  simpa only [sub_zero] using
    integrable_rpow_abs_sub_generalizedNormalMeasure_iff (q := k) hθ hβ 0

/-- **Absolute moments of order $k > -1$** (measure form): for $\theta > 0$, $\beta > 0$, and
$k > -1$, $\mathbb{E}[|X|^k] = \theta^k \frac{\Gamma((k + 1)/\beta)}{\Gamma(1/\beta)}$. -/
theorem integral_abs_rpow_generalizedNormalMeasure_zero {θ β k : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (hk : -1 < k) :
    ∫ x, |x| ^ k ∂generalizedNormalMeasure 0 θ β =
      θ ^ k * Real.Gamma ((k + 1) / β) / Real.Gamma (1 / β) := by
  simpa only [sub_zero, one_div] using
    integral_rpow_abs_sub_generalizedNormalMeasure (q := k) hθ hβ hk 0

/-- **Existence and finiteness of moments for $k > -1$** (`HasLaw` random-variable form). -/
theorem integrable_abs_rpow_of_hasLaw_generalizedNormalMeasure_zero_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ β k : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (hX : HasLaw X (generalizedNormalMeasure 0 θ β) P) :
    Integrable (fun ω ↦ |X ω| ^ k) P ↔ -1 < k := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ k) (P.map X) :=
    (continuous_abs.measurable.pow_const k).aestronglyMeasurable
  have hiff := (integrable_map_measure hmeas hX.aemeasurable).symm
  rw [hX.map_eq, integrable_abs_rpow_generalizedNormalMeasure_zero_iff hθ hβ] at hiff
  exact hiff

/-- **Absolute moments of order $k > -1$** (`HasLaw` random-variable form): for $\theta > 0$,
$\beta > 0$, and $k > -1$,
$\mathbb{E}[|X|^k] = \theta^k \frac{\Gamma((k + 1)/\beta)}{\Gamma(1/\beta)}$. -/
theorem integral_abs_rpow_of_hasLaw_generalizedNormalMeasure_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ β k : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (hk : -1 < k)
    (hX : HasLaw X (generalizedNormalMeasure 0 θ β) P) :
    ∫ ω, |X ω| ^ k ∂P = θ ^ k * Real.Gamma ((k + 1) / β) / Real.Gamma (1 / β) := by
  calc ∫ ω, |X ω| ^ k ∂P
      = ∫ x, |x| ^ k ∂generalizedNormalMeasure 0 θ β :=
        hX.integral_comp (f := fun x : ℝ ↦ |x| ^ k)
          (continuous_abs.measurable.pow_const k).aestronglyMeasurable
    _ = θ ^ k * Real.Gamma ((k + 1) / β) / Real.Gamma (1 / β) :=
        integral_abs_rpow_generalizedNormalMeasure_zero hθ hβ hk

/-- **Integrability of plain central moments of order $k \in \mathbb{N}$** (measure form). -/
theorem integrable_pow_generalizedNormalMeasure_zero (θ β : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (generalizedNormalMeasure 0 θ β) := by
  simpa only [sub_zero] using integrable_pow_sub_generalizedNormalMeasure 0 θ β k

/-- **Plain central moments of integer order $k \in \mathbb{N}$** (measure form): for $\theta > 0$
and $\beta > 0$,
$\int x^k\,\mathrm{d}(\mathrm{generalizedNormalMeasure}\ 0\ \theta\ \beta)(x) =
\theta^k \frac{\Gamma((k + 1)/\beta)}{\Gamma(1/\beta)}$ when $k$ is even, and $0$ when $k$ is
odd. -/
theorem integral_pow_generalizedNormalMeasure_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (k : ℕ) :
    ∫ x, x ^ k ∂generalizedNormalMeasure 0 θ β =
      if Even k then θ ^ k * Real.Gamma (((k : ℝ) + 1) / β) / Real.Gamma (1 / β) else 0 := by
  split_ifs with hk
  · simpa only [sub_zero, one_div, Real.rpow_natCast] using
      integral_pow_sub_generalizedNormalMeasure_of_even hθ hβ hk 0
  · simpa only [sub_zero] using
      integral_pow_sub_generalizedNormalMeasure_of_odd (Nat.not_even_iff_odd.mp hk) 0 θ β

/-- **Integrability of plain central moments of order $k \in \mathbb{N}$** (`HasLaw`
random-variable form). -/
theorem integrable_pow_of_hasLaw_generalizedNormalMeasure_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ β : ℝ}
    (hX : HasLaw X (generalizedNormalMeasure 0 θ β) P) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k) P :=
  integrable_pow_of_hasLaw_generalizedNormalMeasure hX k

/-- **Plain central moments of a zero-mean generalized normal random variable** (`HasLaw`
random-variable form). -/
theorem integral_pow_of_hasLaw_generalizedNormalMeasure_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (hX : HasLaw X (generalizedNormalMeasure 0 θ β) P) (k : ℕ) :
    ∫ ω, X ω ^ k ∂P =
      if Even k then θ ^ k * Real.Gamma (((k : ℝ) + 1) / β) / Real.Gamma (1 / β) else 0 := by
  calc ∫ ω, X ω ^ k ∂P
      = ∫ x, x ^ k ∂generalizedNormalMeasure 0 θ β :=
        hX.integral_comp (f := fun x : ℝ ↦ x ^ k) (by fun_prop)
    _ = if Even k then θ ^ k * Real.Gamma (((k : ℝ) + 1) / β) / Real.Gamma (1 / β) else 0 :=
        integral_pow_generalizedNormalMeasure_zero hθ hβ k

end GeneralizedNormalPreliminaries

/-! ### Section II, Lemma 2: Multifactorials and Gamma Function at Rational Arguments -/

section MultiFactorialAndGamma

/-- Transparent paper recall of the $p$-th multifactorial $m!^{(p)}$ from
`PaperLib.Data.Nat.MultiFactorial`. -/
public abbrev multiFactorial : ℕ → ℕ → ℕ := Nat.multiFactorial

/-- Arithmetic-progression product representation of $(pn - (p - 1))!^{(p)}$ recalled from
`Nat.multiFactorial_mul_sub_pred_eq_prod`. -/
theorem multiFactorial_mul_sub_pred_eq_prod {p : ℕ} (hp : 0 < p) (n : ℕ) :
    multiFactorial p (p * n - (p - 1)) = ∏ i ∈ Finset.range n, (p * i + 1) :=
  Nat.multiFactorial_mul_sub_pred_eq_prod hp n

/-- Product expansion for $\Gamma(n + 1/p)$ recalled from `Real.Gamma_add_one_div_eq_prod`. -/
theorem Gamma_add_one_div_eq_prod {p : ℕ} (hp : 0 < p) (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / (p : ℝ)) =
      Real.Gamma (1 / (p : ℝ)) * ((∏ i ∈ Finset.range n, (p * i + 1) : ℕ) : ℝ) /
        (p : ℝ) ^ n :=
  Real.Gamma_add_one_div_eq_prod hp n

/-- **Gamma function at rational arguments $n + 1/p$** (Lemma 2, Eq. `(4)`): for integers
$n \ge 0$ and $p > 0$,
$\Gamma(n + 1/p) = \Gamma(1/p) \frac{(pn - (p - 1))!^{(p)}}{p^n}$. -/
theorem Gamma_add_one_div_eq_multiFactorial {n p : ℕ} (hp : 0 < p) :
    Real.Gamma ((n : ℝ) + 1 / (p : ℝ)) =
      Real.Gamma (1 / (p : ℝ)) * (multiFactorial p (p * n - (p - 1)) : ℝ) / (p : ℝ) ^ n :=
  Real.Gamma_add_one_div_eq_multiFactorial hp n

end MultiFactorialAndGamma

end Papers.arxiv_2011_08683
