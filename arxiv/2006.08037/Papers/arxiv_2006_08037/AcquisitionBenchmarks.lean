module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan Wild, "Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian
   Optimization", arXiv:2006.08037 (v1), https://arxiv.org/abs/2006.08037. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2006_08037.GaussianProcess

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Time-Dependent Acquisition Functions, Regret Metric, and Benchmark Landscapes

This module formalizes the baseline time-dependent Bayesian optimization acquisition functions,
the $\log_{10}$ normalized simple regret metric, and the synthetic benchmark test functions from
Renganathan, Larson, and Wild (*Recursive Two-Step Lookahead Expected Payoff for Time-Dependent
Bayesian Optimization*, `arXiv:2006.08037v1`):

1. **Time-Dependent Acquisition Functions (`Papers.arxiv_2006_08037.maxExpectedImprovement`,
   `Papers.arxiv_2006_08037.timeDependentUCB`, `Papers.arxiv_2006_08037.bogunovicUCBScore`,
   `Papers.arxiv_2006_08037.timeDependentPI`)**:
   * Maximization Expected Improvement `maxExpectedImprovement μ σ ξ`: nonnegativity, strict
     positivity for $\sigma > 0$, Gaussian expectation and density integral representations for
     $\sigma \ge 0$, and the repaired closed-form identity
     $(\mu - \xi)\Phi((\mu - \xi)/\sigma) + \sigma\phi((\mu - \xi)/\sigma)$ for $\sigma > 0$.
   * Time-dependent GP-UCB `timeDependentUCB μ σ β = μ + √β * σ`, monotonicity in $\beta \ge 0$
     and $\sigma \ge 0$, and `bogunovicUCBScore` connecting the forgetting-factor kernel
     $k_t(t_1, t_2) = (1 - \epsilon)^{|t_1 - t_2| / 2}$ and GP posterior mean/std from
     `Papers.arxiv_2006_08037.GaussianProcess` to GP-UCB.
   * Time-dependent Probability of Improvement `timeDependentPI μ σ ξ`, normal CDF formula
     $\Phi((\mu - \xi)/\sigma)$, and upper-tail identity
     $P(Y \ge \xi) = \mathrm{timeDependentPI}(\mu, \sigma, \xi)$ for $\sigma > 0$.
2. **Normalized Simple Regret Metric (`Papers.arxiv_2006_08037.normalizedSimpleRegret`)**:
   $\log_{10}((f_{\max} - f_{\mathrm{val}}) / (f_{\max} - f_{\min}))$, nonpositivity on
   $[f_{\min}, f_{\max})$ (strict negativity on $(f_{\min}, f_{\max})$), strict antitonicity on
   $[f_{\min}, f_{\max})$, and divergence to $-\infty$ as $f_{\mathrm{val}} \to f_{\max}^-$.
3. **1D Quadratic Test Functions and High-Dimensional Static Benchmarks**:
   * `quadraticTestA`, `quadraticTestB`, `quadraticTestC`, `quadraticTestD` on
     $[0, 1] \times [0, 4]$:
     exact square completion and unique maximizer $x^*(t) = 1/2 + \sin(t)/4$ for `quadraticTestD`;
     stationarity of $x^* = 1/2$ for $t \le 3$ and negative derivative $-\pi < 0$ at $(1/2, 4)$ for
     `quadraticTestC`; multimodality of `quadraticTestB` at $t = 2$; and boundary-to-boundary
     maximizer jumps around $t = 1$ and $t = 3$ for `quadraticTestA`.
   * High-dimensional static components `griewank2D`, `hartmann3D`, `hartmann6D`, `levy8D`, and
     `styblinskiTang10D` in maximization convention $-f(x)$, with global maximality proofs
     `isMaxOn_griewank2D_zero` on $[-5, 5]^2$ and `isMaxOn_levy8D_one` on $[-10, 10]^8$.

## Main declarations

* `Papers.arxiv_2006_08037.maxExpectedImprovement`, `Papers.arxiv_2006_08037.timeDependentUCB`,
  `Papers.arxiv_2006_08037.bogunovicUCBScore`, `Papers.arxiv_2006_08037.timeDependentPI`.
* `Papers.arxiv_2006_08037.normalizedSimpleRegret`.
* `Papers.arxiv_2006_08037.quadraticBase`, `Papers.arxiv_2006_08037.quadraticTestA`,
  `Papers.arxiv_2006_08037.quadraticTestB`, `Papers.arxiv_2006_08037.quadraticTestC`,
  `Papers.arxiv_2006_08037.quadraticTestD`.
* `Papers.arxiv_2006_08037.griewank2D`, `Papers.arxiv_2006_08037.hartmann3D`,
  `Papers.arxiv_2006_08037.hartmann6D`, `Papers.arxiv_2006_08037.levy8D`,
  `Papers.arxiv_2006_08037.styblinskiTang10D`.

## Source correspondence

* Supplementary material, Expected Improvement (`\label{e:improvement}`,
  `\label{e:exp_improvement}`, `\label{e:exp_improvement2}`), GP Upper Confidence Bound, and
  Probability of Improvement (`\label{eq:acquisition_PI}`).
* Section 4 (`neurips_2020.tex`): $\log_{10}$ normalized simple regret metric.
* Supplementary material, 1D Quadratic Test Functions (`\label{eq:1dq}`) and higher-dimensional
  synthetic test functions.

## Formalization notes

* In Supplementary material (`neurips_2020.tex`, Eq. 16), the closed-form Expected Improvement
  formula swaps the standard normal CDF $\Phi$ and PDF $\phi$;
  `maxExpectedImprovement_eq_closedForm` proves the corrected identity
  $(\mu - \xi)\Phi((\mu - \xi)/\sigma) + \sigma\phi((\mu - \xi)/\sigma)$.
-/

@[expose] public section

namespace Papers.arxiv_2006_08037

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Matrix Topology NNReal

section AcquisitionFunctions

/-! ### Time-dependent Expected Improvement -/

/-- Maximization Expected Improvement acquisition value
$\alpha_{\mathrm{EI}}(\mu, \sigma, \xi) =
\mathbb{E}_{Y \sim \mathcal{N}(\mu, \sigma^2)}[\max(0, Y - \xi)]$. -/
noncomputable def maxExpectedImprovement (μ σ ξ : ℝ) : ℝ :=
  ProbabilityTheory.expectedImprovement (-ξ) (-μ) σ

/-- Unfolding equation for `Papers.arxiv_2006_08037.maxExpectedImprovement`. -/
lemma maxExpectedImprovement_def (μ σ ξ : ℝ) :
    maxExpectedImprovement μ σ ξ = ProbabilityTheory.expectedImprovement (-ξ) (-μ) σ := rfl

/-- When $\sigma \le 0$, `maxExpectedImprovement` reduces to $\max(\mu - \xi, 0)$. -/
theorem maxExpectedImprovement_of_nonpos (μ : ℝ) {σ : ℝ} (hσ : σ ≤ 0) (ξ : ℝ) :
    maxExpectedImprovement μ σ ξ = max (μ - ξ) 0 := by
  rw [maxExpectedImprovement_def, ProbabilityTheory.expectedImprovement_of_nonpos hσ]
  ring_nf

/-- At zero standard deviation, `maxExpectedImprovement` reduces to $\max(\mu - \xi, 0)$. -/
@[simp, grind =]
theorem maxExpectedImprovement_zero (μ ξ : ℝ) : maxExpectedImprovement μ 0 ξ = max (μ - ξ) 0 :=
  maxExpectedImprovement_of_nonpos μ le_rfl ξ

/-- Nonnegativity of `maxExpectedImprovement` for all $\mu, \sigma, \xi \in \mathbb{R}$. -/
theorem maxExpectedImprovement_nonneg (μ σ ξ : ℝ) : 0 ≤ maxExpectedImprovement μ σ ξ :=
  ProbabilityTheory.expectedImprovement_nonneg (-ξ) (-μ) σ

/-- Strict positivity of `maxExpectedImprovement` whenever $\sigma > 0$. -/
theorem maxExpectedImprovement_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    0 < maxExpectedImprovement μ σ ξ :=
  ProbabilityTheory.expectedImprovement_pos (-ξ) (-μ) hσ

/-- Closed-form identity for `maxExpectedImprovement` when $\sigma > 0$:
$\alpha_{\mathrm{EI}}(\mu, \sigma, \xi) = (\mu - \xi)\Phi((\mu - \xi)/\sigma) +
\sigma \phi((\mu - \xi)/\sigma)$. -/
theorem maxExpectedImprovement_eq_closedForm (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    maxExpectedImprovement μ σ ξ =
      (μ - ξ) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((μ - ξ) / σ) +
        σ * ProbabilityTheory.gaussianPDFReal 0 1 ((μ - ξ) / σ) := by
  rw [maxExpectedImprovement_def, ProbabilityTheory.expectedImprovement_of_pos hσ,
    ProbabilityTheory.standardizedImprovement_def]
  ring_nf

/-- Right-half-line Gaussian density integral representation of `maxExpectedImprovement` for
$\sigma > 0$. -/
theorem maxExpectedImprovement_eq_setIntegral_gaussianPDFReal
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    maxExpectedImprovement μ σ ξ =
      ∫ y in Set.Ioi ξ,
        (y - ξ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) y := by
  rw [maxExpectedImprovement_def,
    ProbabilityTheory.expectedImprovement_eq_setIntegral_gaussianPDFReal (-ξ) (-μ) hσ]
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  let f : ℝ → ℝ := fun y ↦ (y - ξ) * ProbabilityTheory.gaussianPDFReal μ v y
  have hind : ∀ t : ℝ,
      (Set.Ioi ξ).indicator f (-t) = (Set.Iio (-ξ)).indicator (fun u ↦ f (-u)) t := by
    intro t
    by_cases ht : t < -ξ
    · rw [Set.indicator_of_mem (by simp only [Set.mem_Ioi]; linarith),
        Set.indicator_of_mem (ht : t ∈ Set.Iio (-ξ))]
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith),
        Set.indicator_of_notMem (ht : t ∉ Set.Iio (-ξ))]
  calc
    ∫ t in Set.Iic (-ξ), (-ξ - t) * ProbabilityTheory.gaussianPDFReal (-μ) v t
      = ∫ t in Set.Iic (-ξ), f (-t) := by
          refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
          dsimp only [f]
          rw [← TauCeti.Probability.gaussianPDFReal_neg μ v t]
          ring
    _ = ∫ t in Set.Iio (-ξ), f (-t) := MeasureTheory.integral_Iic_eq_integral_Iio
    _ = ∫ t : ℝ, (Set.Iio (-ξ)).indicator (fun u ↦ f (-u)) t :=
          (MeasureTheory.integral_indicator measurableSet_Iio).symm
    _ = ∫ t : ℝ, (Set.Ioi ξ).indicator f (-t) :=
          integral_congr_ae (Eventually.of_forall fun t ↦ (hind t).symm)
    _ = ∫ y : ℝ, (Set.Ioi ξ).indicator f y :=
          MeasureTheory.integral_neg_eq_self (μ := volume) _
    _ = ∫ y in Set.Ioi ξ, f y := MeasureTheory.integral_indicator measurableSet_Ioi

/-- Full-line Gaussian density integral representation of `maxExpectedImprovement` for
$\sigma > 0$. -/
theorem maxExpectedImprovement_eq_integral_gaussianPDFReal
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    maxExpectedImprovement μ σ ξ =
      ∫ y : ℝ, max 0 (y - ξ) *
        ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) y := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hfun : (fun y : ℝ ↦ max 0 (y - ξ) * ProbabilityTheory.gaussianPDFReal μ v y) =
      (Set.Ioi ξ).indicator (fun y ↦ (y - ξ) * ProbabilityTheory.gaussianPDFReal μ v y) := by
    ext y
    by_cases hy : ξ < y
    · rw [Set.indicator_of_mem hy, max_eq_right (sub_pos.mpr hy).le]
    · rw [Set.indicator_of_notMem hy, max_eq_left (sub_nonpos.mpr (not_lt.mp hy)), zero_mul]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioi]
  exact maxExpectedImprovement_eq_setIntegral_gaussianPDFReal μ hσ ξ

/-- Gaussian expectation representation of `maxExpectedImprovement` for all $\sigma \ge 0$:
$\alpha_{\mathrm{EI}}(\mu, \sigma, \xi) =
\int_{\mathbb{R}} \max(0, y - \xi) \,\mathrm{d}\mathcal{N}(\mu, \sigma^2)(y)$. -/
theorem maxExpectedImprovement_eq_integral_gaussianReal
    (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (ξ : ℝ) :
    maxExpectedImprovement μ σ ξ =
      ∫ y : ℝ, max 0 (y - ξ) ∂(ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))) := by
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · simp [max_comm]
  · let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
    have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hpos))
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv,
      maxExpectedImprovement_eq_integral_gaussianPDFReal μ hpos ξ]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]

/-- Monotonicity of `maxExpectedImprovement` with respect to the predictive mean $\mu$. -/
theorem maxExpectedImprovement_mono_mean (σ ξ : ℝ) :
    Monotone (fun μ ↦ maxExpectedImprovement μ σ ξ) := by
  intro μ₁ μ₂ hμ; dsimp only; rw [maxExpectedImprovement_def, maxExpectedImprovement_def]
  exact ProbabilityTheory.expectedImprovement_anti_mean (-ξ) σ (neg_le_neg hμ)

/-- Antitonicity of `maxExpectedImprovement` with respect to the target threshold $\xi$. -/
theorem maxExpectedImprovement_anti_target (μ σ : ℝ) :
    Antitone (fun ξ ↦ maxExpectedImprovement μ σ ξ) := by
  intro ξ₁ ξ₂ hξ; dsimp only; rw [maxExpectedImprovement_def, maxExpectedImprovement_def]
  exact ProbabilityTheory.expectedImprovement_mono_yTarget (-μ) σ (neg_le_neg hξ)

/-- Strict monotonicity of `maxExpectedImprovement` in $\sigma$ on $[0, \infty)$. -/
theorem strictMonoOn_maxExpectedImprovement_stdDev (μ ξ : ℝ) :
    StrictMonoOn (fun σ ↦ maxExpectedImprovement μ σ ξ) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt; dsimp only; rw [maxExpectedImprovement_def, maxExpectedImprovement_def]
  exact ProbabilityTheory.strictMonoOn_expectedImprovement_stdDev (-ξ) (-μ) hσ₁ hσ₂ hlt

/-! ### Time-dependent GP-UCB and forgetting-factor GP posterior -/

/-- Time-dependent Gaussian Process Upper Confidence Bound acquisition function
$\alpha_{\mathrm{UCB}}(\mu, \sigma, \beta) = \mu + \beta^{1/2} \sigma$. -/
noncomputable def timeDependentUCB (μ σ β : ℝ) : ℝ := μ + Real.sqrt β * σ

/-- Unfolding equation for `Papers.arxiv_2006_08037.timeDependentUCB`. -/
lemma timeDependentUCB_def (μ σ β : ℝ) :
    timeDependentUCB μ σ β = μ + Real.sqrt β * σ := rfl

/-- At zero standard deviation, `timeDependentUCB` equals the predictive mean $\mu$. -/
@[simp, grind =]
lemma timeDependentUCB_zero_stdDev (μ β : ℝ) : timeDependentUCB μ 0 β = μ := by
  simp [timeDependentUCB_def]

/-- At zero exploration weight $\beta = 0$, `timeDependentUCB` equals $\mu$. -/
@[simp, grind =]
lemma timeDependentUCB_zero_beta (μ σ : ℝ) : timeDependentUCB μ σ 0 = μ := by
  simp [timeDependentUCB_def]

/-- Monotonicity of `timeDependentUCB` in $\beta \ge 0$ when $\sigma \ge 0$. -/
theorem timeDependentUCB_mono_beta (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    MonotoneOn (fun β ↦ timeDependentUCB μ σ β) (Set.Ici 0) := by
  intro β₁ _ β₂ _ hβ; dsimp only; rw [timeDependentUCB_def, timeDependentUCB_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hβ) hσ) μ

/-- Monotonicity of `timeDependentUCB` in the predictive standard deviation $\sigma \ge 0$. -/
theorem timeDependentUCB_mono_sigma (μ β : ℝ) :
    MonotoneOn (fun σ ↦ timeDependentUCB μ σ β) (Set.Ici 0) := by
  intro σ₁ _ σ₂ _ hσ; dsimp only; rw [timeDependentUCB_def, timeDependentUCB_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hσ (Real.sqrt_nonneg β)) μ

/-- Monotonicity of `timeDependentUCB` in the predictive mean $\mu$. -/
theorem timeDependentUCB_mono_mean (σ β : ℝ) : Monotone (fun μ ↦ timeDependentUCB μ σ β) := by
  intro μ₁ μ₂ hμ; dsimp only; rw [timeDependentUCB_def, timeDependentUCB_def]
  exact add_le_add_left hμ _

/-- Time-varying GP-UCB acquisition score with temporal forgetting factor $\epsilon$:
$\alpha_{\mathrm{TV\text{-}UCB}}(\mathbf{x}, t) =
\mu_n^{(\epsilon)}(\mathbf{x}, t) + \beta^{1/2} \sigma_n^{(\epsilon)}(\mathbf{x}, t)$. -/
noncomputable def bogunovicUCBScore {X : Type*} (kx : X → X → ℝ) (ε noiseVar β : ℝ)
    {n : ℕ} (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) (x : X) (t : ℝ) : ℝ :=
  timeDependentUCB
    (gpPosteriorMean (productKernel kx (forgettingKernel ε)) noiseVar pts obs x t)
    (Real.sqrt (gpPosteriorVar (productKernel kx (forgettingKernel ε)) noiseVar pts x t))
    β

/-- Unfolding equation for `Papers.arxiv_2006_08037.bogunovicUCBScore`. -/
lemma bogunovicUCBScore_def {X : Type*} (kx : X → X → ℝ) (ε noiseVar β : ℝ)
    {n : ℕ} (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) (x : X) (t : ℝ) :
    bogunovicUCBScore kx ε noiseVar β pts obs x t =
      timeDependentUCB
        (gpPosteriorMean (productKernel kx (forgettingKernel ε)) noiseVar pts obs x t)
        (Real.sqrt (gpPosteriorVar (productKernel kx (forgettingKernel ε)) noiseVar pts x t))
        β := rfl

/-- Exact bridge connecting `bogunovicUCBScore` to `timeDependentUCB` applied to zero-mean
`simpleKrigingMean` and unit-scale `simpleKrigingStd`. -/
theorem bogunovicUCBScore_eq_simpleKriging {X : Type*} (kx : X → X → ℝ) (ε noiseVar β : ℝ)
    {n : ℕ} (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) {x : X} (hxx : kx x x = 1) (t : ℝ) :
    bogunovicUCBScore kx ε noiseVar β pts obs x t =
      timeDependentUCB
        (ProbabilityTheory.simpleKrigingMean
          (noisyCovMatrix (productKernel kx (forgettingKernel ε)) noiseVar pts)
          (crossCovVec (productKernel kx (forgettingKernel ε)) pts x t) obs 0)
        (ProbabilityTheory.simpleKrigingStd
          (noisyCovMatrix (productKernel kx (forgettingKernel ε)) noiseVar pts)
          (crossCovVec (productKernel kx (forgettingKernel ε)) pts x t) 1)
        β := by
  have hkxx : productKernel kx (forgettingKernel ε) (x, t) (x, t) = 1 := by
    rw [productKernel_apply, hxx, forgettingKernel_self, mul_one]
  rw [bogunovicUCBScore_def, gpPosteriorMean_def,
    gpPosteriorVar_eq_simpleKrigingVar noiseVar pts hkxx,
    ProbabilityTheory.simpleKrigingVar_def, ProbabilityTheory.simpleKrigingStd_def, one_mul,
    one_mul]

/-- Monotonicity of `bogunovicUCBScore` in the exploration parameter $\beta \ge 0$. -/
theorem bogunovicUCBScore_mono_beta {X : Type*} (kx : X → X → ℝ) (ε noiseVar : ℝ)
    {n : ℕ} (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) (x : X) (t : ℝ) :
    MonotoneOn (fun β ↦ bogunovicUCBScore kx ε noiseVar β pts obs x t) (Set.Ici 0) := by
  simpa only [bogunovicUCBScore_def] using
    timeDependentUCB_mono_beta
      (gpPosteriorMean (productKernel kx (forgettingKernel ε)) noiseVar pts obs x t)
      (Real.sqrt_nonneg _)

/-! ### Time-dependent Probability of Improvement -/

/-- Time-dependent Probability of Improvement acquisition function
$\alpha_{\mathrm{PI}}(\mu, \sigma, \xi) = \Phi((\mu - \xi) / \sigma)$. -/
noncomputable def timeDependentPI (μ σ ξ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianProbImprovement (-ξ) (-μ) σ

/-- Unfolding equation for `Papers.arxiv_2006_08037.timeDependentPI`. -/
lemma timeDependentPI_def (μ σ ξ : ℝ) :
    timeDependentPI μ σ ξ = ProbabilityTheory.gaussianProbImprovement (-ξ) (-μ) σ := rfl

/-- When the target equals the predictive mean, `timeDependentPI` evaluates to $1 / 2$. -/
@[simp, grind =]
theorem timeDependentPI_self (μ σ : ℝ) : timeDependentPI μ σ μ = 1 / 2 :=
  ProbabilityTheory.gaussianProbImprovement_self (-μ) σ

/-- At zero predictive standard deviation, `timeDependentPI` evaluates to $1 / 2$. -/
@[simp, grind =]
theorem timeDependentPI_zero_stdDev (μ ξ : ℝ) : timeDependentPI μ 0 ξ = 1 / 2 :=
  ProbabilityTheory.gaussianProbImprovement_zero_stdDev (-ξ) (-μ)

/-- Strict positivity $0 < \alpha_{\mathrm{PI}}(\mu, \sigma, \xi)$ everywhere. -/
theorem timeDependentPI_pos (μ σ ξ : ℝ) : 0 < timeDependentPI μ σ ξ :=
  ProbabilityTheory.gaussianProbImprovement_pos (-ξ) (-μ) σ

/-- Strict upper bound $\alpha_{\mathrm{PI}}(\mu, \sigma, \xi) < 1$ everywhere. -/
theorem timeDependentPI_lt_one (μ σ ξ : ℝ) : timeDependentPI μ σ ξ < 1 :=
  ProbabilityTheory.gaussianProbImprovement_lt_one (-ξ) (-μ) σ

/-- Standard normal CDF formula for `timeDependentPI` when $\sigma > 0$:
$\alpha_{\mathrm{PI}}(\mu, \sigma, \xi) = \Phi((\mu - \xi)/\sigma)$. -/
theorem timeDependentPI_eq_cdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    timeDependentPI μ σ ξ =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((μ - ξ) / σ) := by
  rw [timeDependentPI_def, ProbabilityTheory.gaussianProbImprovement_def,
    ProbabilityTheory.standardizedImprovement_def]
  congr 1
  field_simp [hσ.ne']
  ring

/-- Exact Gaussian upper-tail probability identity for `timeDependentPI` when $\sigma > 0$:
$P_{Y \sim \mathcal{N}(\mu, \sigma^2)}(Y \ge \xi) = \alpha_{\mathrm{PI}}(\mu, \sigma, \xi)$. -/
theorem measureReal_Ici_gaussianReal_eq_timeDependentPI
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    (ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))).real (Set.Ici ξ) =
      timeDependentPI μ σ ξ := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ))
  have hns : NullSingletonClass (ProbabilityTheory.gaussianReal μ v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have hdiff1 : (ProbabilityTheory.gaussianReal μ v) (Set.Ici ξ \ Set.Ioi ξ) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton ξ)
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, not_lt] at hx
    exact le_antisymm hx.2 hx.1
  have hIci : (ProbabilityTheory.gaussianReal μ v).real (Set.Ici ξ) =
      (ProbabilityTheory.gaussianReal μ v).real (Set.Ioi ξ) := by
    refine MeasureTheory.measureReal_congr (MeasureTheory.ae_eq_set.mpr ⟨hdiff1, ?_⟩)
    rw [Set.sdiff_eq_empty.mpr Set.Ioi_subset_Ici_self, measure_empty]
  rw [hIci, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv ξ,
    Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), Real.sqrt_sq hσ.le, ← timeDependentPI_eq_cdf μ hσ ξ]

end AcquisitionFunctions

section NormalizedSimpleRegret

/-! ### Base-10 Normalized Simple Regret Metric -/

/-- Base-10 logarithmic normalized simple regret:
$\log_{10}\bigl((f_{\max} - f_{\mathrm{val}}) / (f_{\max} - f_{\min})\bigr)$. -/
noncomputable def normalizedSimpleRegret (fMax fMin fVal : ℝ) : ℝ :=
  Real.logb 10 ((fMax - fVal) / (fMax - fMin))

/-- Unfolding equation for `Papers.arxiv_2006_08037.normalizedSimpleRegret`. -/
lemma normalizedSimpleRegret_def (fMax fMin fVal : ℝ) :
    normalizedSimpleRegret fMax fMin fVal = Real.logb 10 ((fMax - fVal) / (fMax - fMin)) := rfl

/-- At $f_{\mathrm{val}} = f_{\min}$ with $f_{\min} < f_{\max}$, normalized simple regret is $0$. -/
@[simp, grind =]
theorem normalizedSimpleRegret_at_min {fMin fMax : ℝ} (h : fMin < fMax) :
    normalizedSimpleRegret fMax fMin fMin = 0 := by
  rw [normalizedSimpleRegret_def, div_self (sub_pos.mpr h).ne', Real.logb_one]

/-- Nonpositivity of `normalizedSimpleRegret` when $f_{\min} \le f_{\mathrm{val}} < f_{\max}$. -/
theorem normalizedSimpleRegret_nonpos {fMin fMax fVal : ℝ}
    (hMin : fMin ≤ fVal) (hMax : fVal < fMax) :
    normalizedSimpleRegret fMax fMin fVal ≤ 0 := by
  rw [normalizedSimpleRegret_def]
  have hden : 0 < fMax - fMin := sub_pos.mpr (hMin.trans_lt hMax)
  exact Real.logb_nonpos (by norm_num) (by positivity)
    ((div_le_one hden).mpr (sub_le_sub_left hMin fMax))

/-- Strict negativity of `normalizedSimpleRegret` when $f_{\min} < f_{\mathrm{val}} < f_{\max}$. -/
theorem normalizedSimpleRegret_neg {fMin fMax fVal : ℝ}
    (hMin : fMin < fVal) (hMax : fVal < fMax) :
    normalizedSimpleRegret fMax fMin fVal < 0 := by
  rw [normalizedSimpleRegret_def]
  have hden : 0 < fMax - fMin := sub_pos.mpr (hMin.trans hMax)
  exact Real.logb_neg (by norm_num) (by positivity)
    ((div_lt_one hden).mpr (sub_lt_sub_left hMin fMax))

/-- Strict antitonicity of `normalizedSimpleRegret` on $[f_{\min}, f_{\max})$. -/
theorem normalizedSimpleRegret_strictAntiOn (fMax fMin : ℝ) :
    StrictAntiOn (normalizedSimpleRegret fMax fMin) (Set.Ico fMin fMax) := by
  intro x hx y hy hxy
  rw [normalizedSimpleRegret_def, normalizedSimpleRegret_def]
  have hden : 0 < fMax - fMin := sub_pos.mpr (hx.1.trans_lt hx.2)
  have hnum : 0 < fMax - y := sub_pos.mpr hy.2
  exact Real.logb_lt_logb (by norm_num) (by positivity)
    (div_lt_div_of_pos_right (sub_lt_sub_left hxy fMax) hden)

/-- Antitonicity of `normalizedSimpleRegret` on $[f_{\min}, f_{\max})$. -/
theorem normalizedSimpleRegret_antitoneOn (fMax fMin : ℝ) :
    AntitoneOn (normalizedSimpleRegret fMax fMin) (Set.Ico fMin fMax) :=
  (normalizedSimpleRegret_strictAntiOn fMax fMin).antitoneOn

/-- As $f_{\mathrm{val}} \to f_{\max}^-$, `normalizedSimpleRegret` diverges to $-\infty$. -/
theorem tendsto_normalizedSimpleRegret_atBot {fMin fMax : ℝ} (h : fMin < fMax) :
    Filter.Tendsto (normalizedSimpleRegret fMax fMin)
      (nhdsWithin fMax (Set.Iio fMax)) Filter.atBot := by
  have hfun : normalizedSimpleRegret fMax fMin =
      fun fVal ↦ (Real.log 10)⁻¹ * Real.log ((fMax - fVal) / (fMax - fMin)) := by
    ext fVal; rw [normalizedSimpleRegret_def, ← Real.log_div_log, div_eq_inv_mul]
  rw [hfun]
  have hlim : Filter.Tendsto (fun fVal ↦ (fMax - fVal) / (fMax - fMin))
      (nhdsWithin fMax (Set.Iio fMax)) (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := fMax) (f := nhds fMax)).sub tendsto_id).div_const
      (fMax - fMin)
    rw [sub_self, zero_div] at h1; exact tendsto_nhdsWithin_of_tendsto_nhds h1
  have hwithin : Filter.Tendsto (fun fVal ↦ (fMax - fVal) / (fMax - fMin))
      (nhdsWithin fMax (Set.Iio fMax)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
    filter_upwards [self_mem_nhdsWithin] with fVal hfVal
    exact div_pos (sub_pos.mpr hfVal) (sub_pos.mpr h)
  exact Filter.Tendsto.const_mul_atBot (inv_pos.mpr (Real.log_pos (by norm_num)))
    (Real.tendsto_log_nhdsGT_zero.comp hwithin)

end NormalizedSimpleRegret

section SyntheticBenchmarks1D

/-! ### One-Dimensional Quadratic Test Functions -/

/-- Static quadratic baseline $f_{\mathbf{x}}(x) = -\alpha (x - s)^2$. -/
def quadraticBase (α s x : ℝ) : ℝ := -α * (x - s) ^ 2

/-- Unfolding equation for `Papers.arxiv_2006_08037.quadraticBase`. -/
lemma quadraticBase_def (α s x : ℝ) : quadraticBase α s x = -α * (x - s) ^ 2 := rfl

/-- At $x = s$, `quadraticBase` vanishes. -/
@[simp, grind =]
lemma quadraticBase_self (α s : ℝ) : quadraticBase α s s = 0 := by simp [quadraticBase_def]

/-- 1D synthetic test function `Quadratic-a`:
$f(x, t) = -4 (x - 1/2)^2 + \sin(\pi(x + t)) + \cos(\pi(x + t))$. -/
noncomputable def quadraticTestA (x t : ℝ) : ℝ :=
  quadraticBase 4 (1 / 2) x + Real.sin (Real.pi * (x + t)) + Real.cos (Real.pi * (x + t))

/-- Unfolding equation for `Papers.arxiv_2006_08037.quadraticTestA`. -/
lemma quadraticTestA_def (x t : ℝ) : quadraticTestA x t =
    quadraticBase 4 (1 / 2) x + Real.sin (Real.pi * (x + t)) + Real.cos (Real.pi * (x + t)) := rfl

/-- 1D synthetic test function `Quadratic-b`:
$f(x, t) = -4 (x - 1/2)^2 + \sin(\pi x t) + \cos(\pi x t)$. -/
noncomputable def quadraticTestB (x t : ℝ) : ℝ :=
  quadraticBase 4 (1 / 2) x + Real.sin (Real.pi * (x * t)) + Real.cos (Real.pi * (x * t))

/-- Unfolding equation for `Papers.arxiv_2006_08037.quadraticTestB`. -/
lemma quadraticTestB_def (x t : ℝ) : quadraticTestB x t =
    quadraticBase 4 (1 / 2) x + Real.sin (Real.pi * (x * t)) + Real.cos (Real.pi * (x * t)) := rfl

/-- 1D synthetic test function `Quadratic-c`:
$f(x, t) = -4 (x - 1/2)^2 + \sin(\pi x \max(0, t - 3)) + \cos(\pi x \max(0, t - 3))$. -/
noncomputable def quadraticTestC (x t : ℝ) : ℝ :=
  quadraticBase 4 (1 / 2) x +
    Real.sin (Real.pi * (x * max 0 (t - 3))) + Real.cos (Real.pi * (x * max 0 (t - 3)))

/-- Unfolding equation for `Papers.arxiv_2006_08037.quadraticTestC`. -/
lemma quadraticTestC_def (x t : ℝ) : quadraticTestC x t = quadraticBase 4 (1 / 2) x +
    Real.sin (Real.pi * (x * max 0 (t - 3))) + Real.cos (Real.pi * (x * max 0 (t - 3))) := rfl

/-- 1D synthetic test function `Quadratic-d`:
$f(x, t) = -4 (x - 1/2)^2 + 2 x \sin(t) - \sin^2(t)$. -/
noncomputable def quadraticTestD (x t : ℝ) : ℝ :=
  quadraticBase 4 (1 / 2) x + 2 * x * Real.sin t - (Real.sin t) ^ 2

/-- Unfolding equation for `Papers.arxiv_2006_08037.quadraticTestD`. -/
lemma quadraticTestD_def (x t : ℝ) :
    quadraticTestD x t = quadraticBase 4 (1 / 2) x + 2 * x * Real.sin t - (Real.sin t) ^ 2 := rfl

/-- Exact square-completion identity for `quadraticTestD`. -/
theorem quadraticTestD_eq_completeSquare (x t : ℝ) :
    quadraticTestD x t =
      -4 * (x - (1 / 2 + Real.sin t / 4)) ^ 2 + Real.sin t - 3 * (Real.sin t) ^ 2 / 4 := by
  rw [quadraticTestD_def, quadraticBase_def]; ring

private lemma quadraticTestD_opt_eq (t : ℝ) :
    quadraticTestD (1 / 2 + Real.sin t / 4) t = Real.sin t - 3 * (Real.sin t) ^ 2 / 4 := by
  rw [quadraticTestD_eq_completeSquare]; ring

/-- For every $t \in \mathbb{R}$, $1/2 + \sin(t)/4$ lies in $[0, 1]$. -/
theorem quadraticTestD_maximizer_mem_Icc (t : ℝ) : 1 / 2 + Real.sin t / 4 ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]

/-- Global maximality of $x^*(t) = 1/2 + \sin(t)/4$ for `quadraticTestD · t` on $[0, 1]$. -/
theorem isMaxOn_quadraticTestD (t : ℝ) :
    IsMaxOn (fun x ↦ quadraticTestD x t) (Set.Icc 0 1) (1 / 2 + Real.sin t / 4) := by
  intro x _; change quadraticTestD x t ≤ quadraticTestD (1 / 2 + Real.sin t / 4) t
  rw [quadraticTestD_eq_completeSquare x t, quadraticTestD_opt_eq t]
  nlinarith [sq_nonneg (x - (1 / 2 + Real.sin t / 4))]

/-- Strict uniqueness of $x^*(t) = 1/2 + \sin(t)/4$ as global maximizer of `quadraticTestD · t`. -/
theorem quadraticTestD_strict_max (t x : ℝ) (hx : x ≠ 1 / 2 + Real.sin t / 4) :
    quadraticTestD x t < quadraticTestD (1 / 2 + Real.sin t / 4) t := by
  rw [quadraticTestD_eq_completeSquare x t, quadraticTestD_opt_eq t]
  have hsq : 0 < (x - (1 / 2 + Real.sin t / 4)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  linarith

/-- For all $t \le 3$, `quadraticTestC x t` simplifies to $-4(x - 1/2)^2 + 1$. -/
theorem quadraticTestC_eq_of_le_three (x : ℝ) {t : ℝ} (ht : t ≤ 3) :
    quadraticTestC x t = -4 * (x - 1 / 2) ^ 2 + 1 := by
  rw [quadraticTestC_def, quadraticBase_def, max_eq_left (sub_nonpos.mpr ht), mul_zero, mul_zero,
    Real.sin_zero, Real.cos_zero]; ring

/-- For all $t \le 3$, $x^* = 1/2$ is a global maximizer of `quadraticTestC · t` on $[0, 1]$. -/
theorem isMaxOn_quadraticTestC_of_le_three {t : ℝ} (ht : t ≤ 3) :
    IsMaxOn (fun x ↦ quadraticTestC x t) (Set.Icc 0 1) (1 / 2) := by
  intro x _; change quadraticTestC x t ≤ quadraticTestC (1 / 2) t
  rw [quadraticTestC_eq_of_le_three x ht, quadraticTestC_eq_of_le_three (1 / 2) ht]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- For all $t \le 3$, $x^* = 1/2$ is the strict global maximizer of `quadraticTestC · t`. -/
theorem quadraticTestC_strict_max_of_le_three {t : ℝ} (ht : t ≤ 3) {x : ℝ} (hx : x ≠ 1 / 2) :
    quadraticTestC x t < quadraticTestC (1 / 2) t := by
  rw [quadraticTestC_eq_of_le_three x ht, quadraticTestC_eq_of_le_three (1 / 2) ht]
  have hsq : 0 < (x - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  linarith

/-- At $t = 4$, the spatial derivative of `quadraticTestC · 4` at $x = 1/2$ equals $-\pi$. -/
theorem deriv_quadraticTestC_four_at_half :
    deriv (fun x ↦ quadraticTestC x 4) (1 / 2) = -Real.pi := by
  have hfun : (fun x ↦ quadraticTestC x 4) =
      fun x ↦ -4 * (x - 1 / 2) ^ 2 + Real.sin (Real.pi * x) + Real.cos (Real.pi * x) := by
    ext x
    rw [quadraticTestC_def, quadraticBase_def, show max (0 : ℝ) (4 - 3) = 1 by norm_num, mul_one]
  rw [hfun]
  have hquad : HasDerivAt (fun x : ℝ ↦ -4 * (x - 1 / 2) ^ 2) 0 (1 / 2) := by
    have hpow := ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 2
    simpa using hpow.const_mul (-4 : ℝ)
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul Real.pi
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x)) 0 (1 / 2) := by
    have h0 := (Real.hasDerivAt_sin (Real.pi * (1 / 2))).comp (1 / 2) hlin
    rwa [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_mul] at h0
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x)) (-Real.pi) (1 / 2) := by
    have h0 := (Real.hasDerivAt_cos (Real.pi * (1 / 2))).comp (1 / 2) hlin
    rwa [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, neg_one_mul] at h0
  have hsum := (hquad.add hsin).add hcos
  rw [zero_add, zero_add] at hsum; exact hsum.deriv

/-- At $t = 4$, the spatial derivative of `quadraticTestC · 4` at $x = 1/2$ is strictly negative. -/
theorem deriv_quadraticTestC_four_at_half_neg :
    deriv (fun x ↦ quadraticTestC x 4) (1 / 2) < 0 := by
  rw [deriv_quadraticTestC_four_at_half]; exact neg_neg_iff_pos.mpr Real.pi_pos

/-- At $t = 2$, `quadraticTestB · 2` is multimodal on $[0, 1]$, with peaks at $1/8$ and $7/8$
separated by a lower central valley at $1/2$. -/
theorem quadraticTestB_multimodal_at_two :
    (1 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (7 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      quadraticTestB (1 / 2) 2 < quadraticTestB (1 / 8) 2 ∧
      quadraticTestB (1 / 2) 2 < quadraticTestB (7 / 8) 2 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ?_, ?_⟩ <;>
    rw [quadraticTestB_def, quadraticTestB_def, quadraticBase_def, quadraticBase_def]
  · rw [show Real.pi * ((1 / 2 : ℝ) * 2) = Real.pi by ring,
      show Real.pi * ((1 / 8 : ℝ) * 2) = Real.pi / 4 by ring,
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]; linarith
  · rw [show Real.pi * ((1 / 2 : ℝ) * 2) = Real.pi by ring,
      show Real.pi * ((7 / 8 : ℝ) * 2) = -(Real.pi / 4) + 2 * Real.pi by ring,
      Real.sin_pi, Real.cos_pi, Real.sin_add_two_pi, Real.cos_add_two_pi,
      Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]; linarith

/-- Time-periodicity of `quadraticTestA`: $f(x, t + 2) = f(x, t)$. -/
theorem quadraticTestA_periodic_t (x t : ℝ) : quadraticTestA x (t + 2) = quadraticTestA x t := by
  rw [quadraticTestA_def, quadraticTestA_def,
    show Real.pi * (x + (t + 2)) = Real.pi * (x + t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Boundary-to-boundary maximizer jumps of `quadraticTestA` around $t = 1$ and $t = 3$. -/
theorem quadraticTestA_boundary_jump :
    quadraticTestA 1 0 < quadraticTestA (1 / 4) 0 ∧
      quadraticTestA (1 / 4) (1 / 2) < quadraticTestA 0 (1 / 2) ∧
      quadraticTestA (1 / 4) 1 < quadraticTestA 1 1 ∧
      quadraticTestA (3 / 4) (5 / 2) < quadraticTestA 0 (5 / 2) ∧
      quadraticTestA (3 / 4) 3 < quadraticTestA 1 3 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [quadraticTestA_def, quadraticTestA_def, quadraticBase_def, quadraticBase_def]
  · rw [show Real.pi * ((1 : ℝ) + 0) = Real.pi by ring,
      show Real.pi * ((1 / 4 : ℝ) + 0) = Real.pi / 4 by ring,
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]; linarith
  · rw [show Real.pi * ((1 / 4 : ℝ) + 1 / 2) = -(Real.pi / 4) + Real.pi by ring,
      show Real.pi * ((0 : ℝ) + 1 / 2) = Real.pi / 2 by ring,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two]
    linarith
  · rw [show Real.pi * ((1 / 4 : ℝ) + 1) = Real.pi / 4 + Real.pi by ring,
      show Real.pi * ((1 : ℝ) + 1) = 2 * Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four,
      Real.sin_two_pi, Real.cos_two_pi]; linarith
  · rw [show Real.pi * ((3 / 4 : ℝ) + 5 / 2) = Real.pi / 4 + Real.pi + 2 * Real.pi by ring,
      show Real.pi * ((0 : ℝ) + 5 / 2) = Real.pi / 2 + 2 * Real.pi by ring]
    simp only [Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_add_pi, Real.cos_add_pi,
      Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two]
    linarith
  · rw [show Real.pi * ((3 / 4 : ℝ) + 3) = -(Real.pi / 4) + 2 * Real.pi + 2 * Real.pi by ring,
      show Real.pi * ((1 : ℝ) + 3) = 2 * Real.pi + 2 * Real.pi by ring]
    simp only [Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_two_pi, Real.cos_two_pi]; linarith

end SyntheticBenchmarks1D

section SyntheticBenchmarksHighDim

/-! ### High-Dimensional Static Benchmark Functions (Maximization Convention) -/

/-- 2D Griewank benchmark static component in maximization convention $-f(\mathbf{x})$. -/
noncomputable def griewank2D (x : Fin 2 → ℝ) : ℝ :=
  -(∑ i : Fin 2, (x i) ^ 2 / 4000 -
    ∏ i : Fin 2, Real.cos (x i / Real.sqrt ((i : ℝ) + 1)) + 1)

/-- Unfolding equation for `Papers.arxiv_2006_08037.griewank2D`. -/
lemma griewank2D_def (x : Fin 2 → ℝ) :
    griewank2D x = -(∑ i : Fin 2, (x i) ^ 2 / 4000 -
      ∏ i : Fin 2, Real.cos (x i / Real.sqrt ((i : ℝ) + 1)) + 1) := rfl

/-- Expanded two-coordinate formula for `griewank2D`. -/
theorem griewank2D_eq (x : Fin 2 → ℝ) :
    griewank2D x =
      Real.cos (x 0) * Real.cos (x 1 / Real.sqrt 2) - 1 - ((x 0) ^ 2 + (x 1) ^ 2) / 4000 := by
  rw [griewank2D_def, Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_add, Real.sqrt_one,
    div_one, Nat.one_mod, Nat.cast_one]
  norm_num; ring

private lemma cos_mul_cos_div_sqrt_two_le_one (a b : ℝ) :
    Real.cos a * Real.cos (b / Real.sqrt 2) ≤ 1 := by
  calc
    Real.cos a * Real.cos (b / Real.sqrt 2)
      ≤ |Real.cos a * Real.cos (b / Real.sqrt 2)| := le_abs_self _
    _ = |Real.cos a| * |Real.cos (b / Real.sqrt 2)| := abs_mul _ _
    _ ≤ 1 * 1 :=
        mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- At the origin $x = 0$, `griewank2D` evaluates to $0$. -/
@[simp, grind =]
theorem griewank2D_zero : griewank2D 0 = 0 := by rw [griewank2D_eq]; simp

/-- Global upper bound `griewank2D x ≤ 0` for all $x \in \mathbb{R}^2$. -/
theorem griewank2D_le_zero (x : Fin 2 → ℝ) : griewank2D x ≤ 0 := by
  rw [griewank2D_eq]
  have hprod := cos_mul_cos_div_sqrt_two_le_one (x 0) (x 1)
  have hsq : 0 ≤ ((x 0) ^ 2 + (x 1) ^ 2) / 4000 := by positivity
  linarith

/-- Global maximality of $x^* = 0$ for `griewank2D` on $[-5, 5]^2$. -/
theorem isMaxOn_griewank2D_zero :
    IsMaxOn griewank2D (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-5 : ℝ) 5) 0 := by
  intro x _; change griewank2D x ≤ griewank2D 0
  rw [griewank2D_zero]; exact griewank2D_le_zero x

/-- Strict global maximality of $x^* = 0$ for `griewank2D` across all $x \neq 0$. -/
theorem griewank2D_strict_max {x : Fin 2 → ℝ} (hx : x ≠ 0) : griewank2D x < griewank2D 0 := by
  rw [griewank2D_zero, griewank2D_eq]
  have hprod := cos_mul_cos_div_sqrt_two_le_one (x 0) (x 1)
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hx (funext fun i ↦ Fin.cases hcon.1 (fun j ↦ by rw [Fin.eq_zero j]; exact hcon.2) i)
  have hpos : 0 < ((x 0) ^ 2 + (x 1) ^ 2) / 4000 := by
    rcases hne with h0 | h1
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0; linarith [sq_nonneg (x 1)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1; linarith [sq_nonneg (x 0)]
  linarith

/-- Weight vector $\alpha = (1.0, 1.2, 3.0, 3.2)^\top$ for the Hartmann 3D and 6D benchmarks. -/
noncomputable def hartmannAlpha : Fin 4 → ℝ := ![1, 1.2, 3, 3.2]

private lemma hartmannAlpha_pos (i : Fin 4) : 0 < hartmannAlpha i := by
  fin_cases i <;> norm_num [hartmannAlpha]

/-- Matrix $A \in \mathbb{R}^{4 \times 3}$ for the Hartmann 3D benchmark. -/
noncomputable def hartmann3A : Fin 4 → Fin 3 → ℝ :=
  ![![3, 10, 30], ![0.1, 10, 35], ![3, 10, 30], ![0.1, 10, 35]]

/-- Location matrix $P \in \mathbb{R}^{4 \times 3}$ for the Hartmann 3D benchmark. -/
noncomputable def hartmann3P : Fin 4 → Fin 3 → ℝ :=
  ![![0.3689, 0.1170, 0.2673], ![0.4699, 0.4387, 0.7470],
    ![0.1091, 0.8732, 0.5547], ![0.0381, 0.5743, 0.8828]]

/-- 3D Hartmann benchmark static component in maximization convention $-f(\mathbf{x})$. -/
noncomputable def hartmann3D (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 4, hartmannAlpha i *
    Real.exp (-∑ j : Fin 3, hartmann3A i j * (x j - hartmann3P i j) ^ 2)

/-- Unfolding equation for `Papers.arxiv_2006_08037.hartmann3D`. -/
lemma hartmann3D_def (x : Fin 3 → ℝ) :
    hartmann3D x = ∑ i : Fin 4, hartmannAlpha i *
      Real.exp (-∑ j : Fin 3, hartmann3A i j * (x j - hartmann3P i j) ^ 2) := rfl

/-- Strict positivity of `hartmann3D` everywhere on $\mathbb{R}^3$. -/
theorem hartmann3D_pos (x : Fin 3 → ℝ) : 0 < hartmann3D x := by
  rw [hartmann3D_def]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hartmannAlpha_pos i) (Real.exp_pos _))
    Finset.univ_nonempty

/-- Matrix $A \in \mathbb{R}^{4 \times 6}$ for the Hartmann 6D benchmark. -/
noncomputable def hartmann6A : Fin 4 → Fin 6 → ℝ :=
  ![![10, 3, 17, 3.5, 1.7, 8], ![0.05, 10, 17, 0.1, 8, 14],
    ![3, 3.5, 1.7, 10, 17, 8], ![17, 8, 0.05, 10, 0.1, 14]]

/-- Location matrix $P \in \mathbb{R}^{4 \times 6}$ for the Hartmann 6D benchmark. -/
noncomputable def hartmann6P : Fin 4 → Fin 6 → ℝ :=
  ![![0.1312, 0.1696, 0.5569, 0.0124, 0.8283, 0.5886],
    ![0.2329, 0.4135, 0.8307, 0.3736, 0.1004, 0.9991],
    ![0.2348, 0.1451, 0.3522, 0.2883, 0.3047, 0.6650],
    ![0.4047, 0.8828, 0.8732, 0.5743, 0.1091, 0.0381]]

/-- 6D Hartmann benchmark static component in maximization convention $-f(\mathbf{x})$. -/
noncomputable def hartmann6D (x : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 4, hartmannAlpha i *
    Real.exp (-∑ j : Fin 6, hartmann6A i j * (x j - hartmann6P i j) ^ 2)

/-- Unfolding equation for `Papers.arxiv_2006_08037.hartmann6D`. -/
lemma hartmann6D_def (x : Fin 6 → ℝ) :
    hartmann6D x = ∑ i : Fin 4, hartmannAlpha i *
      Real.exp (-∑ j : Fin 6, hartmann6A i j * (x j - hartmann6P i j) ^ 2) := rfl

/-- Strict positivity of `hartmann6D` everywhere on $\mathbb{R}^6$. -/
theorem hartmann6D_pos (x : Fin 6 → ℝ) : 0 < hartmann6D x := by
  rw [hartmann6D_def]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hartmannAlpha_pos i) (Real.exp_pos _))
    Finset.univ_nonempty

/-- Coordinate transformation $w(u) = 1 + (u - 1) / 4$ in the Levy benchmark function. -/
noncomputable def levyW (u : ℝ) : ℝ := 1 + (u - 1) / 4

/-- Unfolding equation for `Papers.arxiv_2006_08037.levyW`. -/
lemma levyW_def (u : ℝ) : levyW u = 1 + (u - 1) / 4 := rfl

/-- At $u = 1$, `levyW` equals $1$. -/
@[simp, grind =]
lemma levyW_one : levyW 1 = 1 := by simp [levyW_def]

/-- 8D Levy benchmark static component in maximization convention $-f(\mathbf{x})$. -/
noncomputable def levy8D (x : Fin 8 → ℝ) : ℝ :=
  -(Real.sin (Real.pi * levyW (x 0)) ^ 2 +
    ∑ i : Fin 7, (levyW (x i.castSucc) - 1) ^ 2 *
      (1 + 10 * Real.sin (Real.pi * levyW (x i.castSucc) + 1) ^ 2) +
    (levyW (x 7) - 1) ^ 2 * (1 + Real.sin (2 * Real.pi * levyW (x 7)) ^ 2))

/-- Unfolding equation for `Papers.arxiv_2006_08037.levy8D`. -/
lemma levy8D_def (x : Fin 8 → ℝ) :
    levy8D x = -(Real.sin (Real.pi * levyW (x 0)) ^ 2 +
      ∑ i : Fin 7, (levyW (x i.castSucc) - 1) ^ 2 *
        (1 + 10 * Real.sin (Real.pi * levyW (x i.castSucc) + 1) ^ 2) +
      (levyW (x 7) - 1) ^ 2 * (1 + Real.sin (2 * Real.pi * levyW (x 7)) ^ 2)) := rfl

/-- At the all-ones point $\mathbf{1} \in \mathbb{R}^8$, `levy8D` evaluates to $0$. -/
@[simp, grind =]
theorem levy8D_one : levy8D (fun _ ↦ 1) = 0 := by simp [levy8D_def]

private lemma levy8D_mid_nonneg (x : Fin 8 → ℝ) :
    0 ≤ ∑ i : Fin 7, (levyW (x i.castSucc) - 1) ^ 2 *
      (1 + 10 * Real.sin (Real.pi * levyW (x i.castSucc) + 1) ^ 2) :=
  Finset.sum_nonneg fun i _ ↦ by positivity

private lemma levy8D_tail_nonneg (x : Fin 8 → ℝ) :
    0 ≤ (levyW (x 7) - 1) ^ 2 * (1 + Real.sin (2 * Real.pi * levyW (x 7)) ^ 2) := by
  positivity

/-- Global upper bound `levy8D x ≤ 0` for all $x \in \mathbb{R}^8$. -/
theorem levy8D_le_zero (x : Fin 8 → ℝ) : levy8D x ≤ 0 := by
  rw [levy8D_def]
  linarith [sq_nonneg (Real.sin (Real.pi * levyW (x 0))), levy8D_mid_nonneg x,
    levy8D_tail_nonneg x]

/-- Global maximality of $x^* = \mathbf{1}$ for `levy8D` on $[-10, 10]^8$. -/
theorem isMaxOn_levy8D_one :
    IsMaxOn levy8D (Set.univ.pi fun _ : Fin 8 ↦ Set.Icc (-10 : ℝ) 10) (fun _ ↦ 1) := by
  intro x _
  change levy8D x ≤ levy8D (fun _ ↦ 1)
  rw [levy8D_one]
  exact levy8D_le_zero x

/-- Strict global maximality of $x^* = \mathbf{1}$ for `levy8D` across all $x \neq \mathbf{1}$. -/
theorem levy8D_strict_max {x : Fin 8 → ℝ} (hx : x ≠ fun _ ↦ 1) :
    levy8D x < levy8D (fun _ ↦ 1) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 8, x j ≠ 1 := by
    by_contra hcon; push Not at hcon; exact hx (funext hcon)
  have hwj : (levyW (x j) - 1) ^ 2 > 0 := by
    rw [levyW_def, show 1 + (x j - 1) / 4 - 1 = (x j - 1) / 4 by ring]
    exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hj) (by norm_num))
  rw [levy8D_one, levy8D_def]
  have h1 := sq_nonneg (Real.sin (Real.pi * levyW (x 0)))
  rcases eq_or_ne j 7 with rfl | hj7
  · have h3_pos : 0 < (levyW (x 7) - 1) ^ 2 *
        (1 + Real.sin (2 * Real.pi * levyW (x 7)) ^ 2) := mul_pos hwj (by positivity)
    linarith [levy8D_mid_nonneg x]
  · let i₀ : Fin 7 := ⟨j.val, by omega⟩
    have hterm : 0 < (levyW (x i₀.castSucc) - 1) ^ 2 *
        (1 + 10 * Real.sin (Real.pi * levyW (x i₀.castSucc) + 1) ^ 2) := by
      rw [show i₀.castSucc = j from Fin.ext rfl]; exact mul_pos hwj (by positivity)
    have hsum_pos : 0 < ∑ i : Fin 7, (levyW (x i.castSucc) - 1) ^ 2 *
        (1 + 10 * Real.sin (Real.pi * levyW (x i.castSucc) + 1) ^ 2) :=
      Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ i₀, hterm⟩
    linarith [levy8D_tail_nonneg x]

/-- 10D Styblinski–Tang benchmark static component in maximization convention $-f(\mathbf{x})$. -/
noncomputable def styblinskiTang10D (x : Fin 10 → ℝ) : ℝ :=
  -(1 / 2 * ∑ i : Fin 10, ((x i) ^ 4 - 16 * (x i) ^ 2 + 5 * x i))

/-- Unfolding equation for `Papers.arxiv_2006_08037.styblinskiTang10D`. -/
lemma styblinskiTang10D_def (x : Fin 10 → ℝ) :
    styblinskiTang10D x = -(1 / 2 * ∑ i : Fin 10, ((x i) ^ 4 - 16 * (x i) ^ 2 + 5 * x i)) := rfl

/-- Global upper bound `styblinskiTang10D x < 395` across all $x \in \mathbb{R}^{10}$. -/
theorem styblinskiTang10D_lt (x : Fin 10 → ℝ) : styblinskiTang10D x < 395 := by
  rw [styblinskiTang10D_def]
  have hcoord : ∀ i : Fin 10, -79 < (x i) ^ 4 - 16 * (x i) ^ 2 + 5 * x i := fun i ↦ by
    set u := x i
    have hid : u ^ 4 - 16 * u ^ 2 + 5 * u + 79 =
        (u ^ 2 - 841 / 100) ^ 2 + 41 / 50 * (u + 125 / 41) ^ 2 + 266479 / 410000 := by ring
    nlinarith [sq_nonneg (u ^ 2 - 841 / 100), sq_nonneg (u + 125 / 41)]
  have hsum : (-790 : ℝ) < ∑ i : Fin 10, ((x i) ^ 4 - 16 * (x i) ^ 2 + 5 * x i) :=
    (by simp; norm_num : (-790 : ℝ) = ∑ _i : Fin 10, (-79 : ℝ)).trans_lt
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcoord i)
  linarith

end SyntheticBenchmarksHighDim

end Papers.arxiv_2006_08037
