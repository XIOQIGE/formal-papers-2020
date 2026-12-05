module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovannni Samaey, 'A
   micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals II: indirect reconstruction', arXiv:2003.11962 (v1),
   https://arxiv.org/abs/2003.11962v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# MCMC Sample Variance, Correlation Factors, and Micro-Macro Efficiency Gain

This module formalizes under standard Lean axioms the Markov chain Monte Carlo (MCMC) sample-mean
variance decomposition, correlation factors, effective sample size, and micro-macro efficiency gain
criterion for molecular dynamics observables with respect to a target Gibbs probability measure.

## Main declarations

* `Papers.arxiv_2003_11962.mcmcSampleMean`: empirical MCMC sample average over steps `1, ..., N`.
* `Papers.arxiv_2003_11962.inherentVariance`: stationary variance of an observable under `μ`.
* `Papers.arxiv_2003_11962.markovAutocovariance`: lag-`n` autocovariance along the Markov chain.
* `Papers.arxiv_2003_11962.bartlettCorrelationFactor`: exact finite-`N` Cesàro-weighted
  correlation factor.
* `Papers.arxiv_2003_11962.paperCorrelationFactor`: unweighted partial-sum correlation factor.
* `Papers.arxiv_2003_11962.asymptoticCorrelationFactor`: infinite-horizon integrated
  autocorrelation factor.
* `Papers.arxiv_2003_11962.variance_mcmcSampleMean_eq_bartlett`: exact finite-`N` stationary
  sample-mean variance identity.
* `Papers.arxiv_2003_11962.tendsto_bartlettCorrelationFactor`,
  `Papers.arxiv_2003_11962.tendsto_paperCorrelationFactor`,
  `Papers.arxiv_2003_11962.tendsto_mul_variance_mcmcSampleMean`: asymptotic equivalence as
  `N → ∞` under summable autocovariances.
* `Papers.arxiv_2003_11962.gaussianAR1Kernel`,
  `Papers.arxiv_2003_11962.paperCorrelationFactor_neg_counterexample`: reversible Gaussian
  autoregressive chain on `EuclideanSpace ℝ (Fin 1)` witnessing negativity of the unweighted
  finite-`N` correlation factor.
* `Papers.arxiv_2003_11962.effectiveSampleSize`, `Papers.arxiv_2003_11962.efficiencyGain`,
  `Papers.arxiv_2003_11962.efficiencyGain_eq_corrRatio_mul_timeRatio`,
  `Papers.arxiv_2003_11962.efficiencyGain_eq_effectiveSampleSizeRatio_mul_timeRatio`:
  micro-macro efficiency gain identities.

## Source correspondence

* `main2.tex`, Section 6.1 (,
  lines 567–595):
  * Sample average and inherent variance (lines 568–579): `mcmcSampleMean`, `inherentVariance`,
    `integral_mcmcSampleMean_eq`.
  * Sample-mean variance and correlation factor (`\eqref{eq:varF}` and line 582):
    `markovAutocovariance`, `bartlettCorrelationFactor`, `paperCorrelationFactor`,
    `asymptoticCorrelationFactor`, `variance_mcmcSampleMean_eq_sum`,
    `variance_mcmcSampleMean_eq_bartlett`, `tendsto_paperCorrelationFactor`,
    `tendsto_bartlettCorrelationFactor`, `tendsto_mul_variance_mcmcSampleMean`.
  * Effective sample size and efficiency gain (`\eqref{eq:effgain}`, lines 586–595):
    `effectiveSampleSize`, `efficiencyGain`, `efficiencyGain_eq_corrRatio_mul_timeRatio`,
    `efficiencyGain_eq_effectiveSampleSizeRatio_mul_timeRatio`.

## Formalization Notes

* In Section 6.1 (`\eqref{eq:varF}` and line 582 of `arXiv:2003.11962v1`), the finite-`N` variance
  of the MCMC estimator `\hat{F} = N^{-1} \sum_{n=1}^N F(x_n)` is written with the unweighted
  partial sum `K_{\mathrm{corr}} = 1 + (2 / \sigma_F^2) \sum_{n=1}^N \mathrm{Cov}(F(x_n), F(x_0))`.
  For finite `N`, expanding the square of a stationary sum yields the Bartlett Cesàro-weighted
  factor `1 + (2 / \sigma_F^2) \sum_{n=1}^{N-1} (1 - n / N) \mathrm{Cov}(F(x_n), F(x_0))`
  (`variance_mcmcSampleMean_eq_bartlett`). On `EuclideanSpace ℝ (Fin 1)` equipped with the standard
  Gaussian Gibbs measure (`V(x) = ‖x‖^2 / 2`, `\beta = 1`) and the reversible Gaussian AR(1) kernel
  with parameter `-3 / 4`, the unweighted formula evaluates to `-1 / 2 < 0` at `N = 1` and
  disagrees with the true sample-mean variance at `N = 1` and `N = 2`
  (`paperCorrelationFactor_neg_counterexample`). Under summable autocovariances, both finite-`N`
  expressions converge to `asymptoticCorrelationFactor` as `N → ∞`
  (`tendsto_paperCorrelationFactor`, `tendsto_bartlettCorrelationFactor`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2003_11962

/-! ### 1. MCMC Sample Average, Inherent Variance, and Autocovariance -/

/-- Empirical Markov chain Monte Carlo sample average `(N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, F (ω n)` over
positive step indices `1, ..., N`. -/
def mcmcSampleMean {E : Type*} (F : E → ℝ) (N : ℕ) (ω : ℕ → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n)

/-- Definitional unfolding of `mcmcSampleMean`. -/
theorem mcmcSampleMean_def {E : Type*} (F : E → ℝ) (N : ℕ) (ω : ℕ → E) :
    mcmcSampleMean F N ω = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n) := by rfl

/-- Pointwise evaluation of `mcmcSampleMean`. -/
@[simp, grind =]
theorem mcmcSampleMean_apply {E : Type*} (F : E → ℝ) (N : ℕ) (ω : ℕ → E) :
    mcmcSampleMean F N ω = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n) := by rfl

/-- At `N = 0`, `mcmcSampleMean F 0` vanishes identically. -/
theorem mcmcSampleMean_zero {E : Type*} (F : E → ℝ) (ω : ℕ → E) :
    mcmcSampleMean F 0 ω = 0 := by
  simp

/-- Measurability of `mcmcSampleMean` for a measurable scalar observable `F`. -/
@[fun_prop]
theorem measurable_mcmcSampleMean {E : Type*} [MeasurableSpace E] {F : E → ℝ}
    (hF : Measurable F) (N : ℕ) :
    Measurable (mcmcSampleMean F N) := by
  unfold mcmcSampleMean
  refine measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 N) fun n _ ↦ ?_)
  exact hF.comp (measurable_pi_apply n)

/-- Inherent stationary variance `∫ x, (F x - ∫ y, F y ∂μ) ^ 2 ∂μ` of a scalar observable `F`
with respect to a target measure `μ`. -/
def inherentVariance {E : Type*} [MeasurableSpace E] (μ : Measure E) (F : E → ℝ) : ℝ :=
  ∫ x, (F x - ∫ y, F y ∂μ) ^ 2 ∂μ

/-- Definitional unfolding of `inherentVariance`. -/
theorem inherentVariance_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (F : E → ℝ) :
    inherentVariance μ F = ∫ x, (F x - ∫ y, F y ∂μ) ^ 2 ∂μ := by rfl

/-- Nonnegativity of `inherentVariance`. -/
theorem inherentVariance_nonneg {E : Type*} [MeasurableSpace E] (μ : Measure E) (F : E → ℝ) :
    0 ≤ inherentVariance μ F := by
  rw [inherentVariance_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Agreement of `inherentVariance` with `ProbabilityTheory.variance` for an `AEMeasurable`
observable. -/
theorem inherentVariance_eq_variance {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {F : E → ℝ} (hF : AEMeasurable F μ) :
    inherentVariance μ F = Var[F; μ] :=
  (variance_eq_integral hF).symm

/-- Lag-`n` Markov chain autocovariance of a scalar observable `F` under `markovChainLaw μ κ`. -/
def markovAutocovariance {E : Type*} [MeasurableSpace E] (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (F (ω n) - ∫ y, F y ∂μ) * (F (ω 0) - ∫ y, F y ∂μ) ∂markovChainLaw μ κ

/-- Definitional unfolding of `markovAutocovariance`. -/
theorem markovAutocovariance_def {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (κ : Kernel E E) [IsMarkovKernel κ] (F : E → ℝ) (n : ℕ) :
    markovAutocovariance μ κ F n =
      ∫ ω, (F (ω n) - ∫ y, F y ∂μ) * (F (ω 0) - ∫ y, F y ∂μ) ∂markovChainLaw μ κ := by rfl

private theorem measurePreserving_eval_markovChainLaw {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → E ↦ ω n) (markovChainLaw μ κ) μ :=
  ⟨measurable_pi_apply n, by rw [Measure.markovChainLaw_map_eval, hinv.pow_comp n]⟩

private theorem memLp_eval_markovChainLaw {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ)
    {F : E → ℝ} {p : ℝ≥0∞} (hF : MemLp F p μ) (n : ℕ) :
    MemLp (fun ω : ℕ → E ↦ F (ω n)) p (markovChainLaw μ κ) :=
  hF.comp_measurePreserving (measurePreserving_eval_markovChainLaw hinv n)

private theorem memLp_centered_eval_markovChainLaw {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) (n : ℕ) :
    MemLp (fun ω : ℕ → E ↦ F (ω n) - ∫ y, F y ∂μ) 2 (markovChainLaw μ κ) :=
  (memLp_eval_markovChainLaw hinv hF n).sub (memLp_const _)

private theorem integral_eval_markovChainLaw {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ)
    {g : E → ℝ} (hg : AEStronglyMeasurable g μ) (n : ℕ) :
    ∫ ω, g (ω n) ∂markovChainLaw μ κ = ∫ x, g x ∂μ := by
  have hmap : (markovChainLaw μ κ).map (fun ω : ℕ → E ↦ ω n) = μ :=
    (measurePreserving_eval_markovChainLaw hinv n).map_eq
  calc
    ∫ ω, g (ω n) ∂markovChainLaw μ κ
        = ∫ x, g x ∂(markovChainLaw μ κ).map (fun ω : ℕ → E ↦ ω n) :=
          (integral_map (measurable_pi_apply n).aemeasurable (by rwa [hmap])).symm
    _ = ∫ x, g x ∂μ := by rw [hmap]

/-- At lag `0`, `markovAutocovariance` equals `inherentVariance` for any `AEStronglyMeasurable`
observable `F`. -/
@[simp]
theorem markovAutocovariance_zero {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (κ : Kernel E E) [IsMarkovKernel κ] {F : E → ℝ} (hF : AEStronglyMeasurable F μ) :
    markovAutocovariance μ κ F 0 = inherentVariance μ F := by
  rw [markovAutocovariance_def, inherentVariance_def]
  have hmap : (markovChainLaw μ κ).map (fun ω : ℕ → E ↦ ω 0) = μ :=
    markovChainLaw_map_eval_zero μ κ
  let g : E → ℝ := fun x ↦ (F x - ∫ y, F y ∂μ) ^ 2
  have hg : AEStronglyMeasurable g μ := (hF.sub aestronglyMeasurable_const).pow 2
  calc
    ∫ ω, (F (ω 0) - ∫ y, F y ∂μ) * (F (ω 0) - ∫ y, F y ∂μ) ∂markovChainLaw μ κ
        = ∫ ω, g (ω 0) ∂markovChainLaw μ κ :=
          integral_congr_ae (ae_of_all _ fun _ ↦ (sq _).symm)
    _ = ∫ x, g x ∂(markovChainLaw μ κ).map (fun ω : ℕ → E ↦ ω 0) :=
          (integral_map (measurable_pi_apply 0).aemeasurable (by rwa [hmap])).symm
    _ = ∫ x, g x ∂μ := by rw [hmap]

/-- Shift-invariance of two-time autocovariances along a stationary Markov chain: for `a ≤ b`,
the covariance between `F (ω b)` and `F (ω a)` depends only on the lag `b - a`. -/
theorem integral_centered_mul_eq_markovAutocovariance {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) {a b : ℕ} (hab : a ≤ b) :
    ∫ ω, (F (ω b) - ∫ y, F y ∂μ) * (F (ω a) - ∫ y, F y ∂μ) ∂markovChainLaw μ κ =
      markovAutocovariance μ κ F (b - a) := by
  set P := markovChainLaw μ κ
  set m := ∫ y, F y ∂μ
  let H : (ℕ → E) → ℝ := fun ω ↦ (F (ω (b - a)) - m) * (F (ω 0) - m)
  have hshift : P.map (shift E)^[a] = P := by
    rw [Measure.markovChainLaw_map_shift_iterate μ κ a, hinv.pow_comp a]
  have hHm : AEStronglyMeasurable H P :=
    ((memLp_centered_eval_markovChainLaw hinv hF (b - a)).integrable_mul
      (memLp_centered_eval_markovChainLaw hinv hF 0)).aestronglyMeasurable
  calc
    ∫ ω, (F (ω b) - m) * (F (ω a) - m) ∂P
        = ∫ ω, H ((shift E)^[a] ω) ∂P := by
          refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
          simp [H, shift_iterate_apply, Nat.sub_add_cancel hab]
      _ = ∫ ω, H ω ∂P.map (shift E)^[a] :=
          (integral_map (measurable_shift_iterate a).aemeasurable (by rwa [hshift])).symm
      _ = markovAutocovariance μ κ F (b - a) := by
          rw [hshift, markovAutocovariance_def]

/-- Cauchy–Schwarz bound on the lag-`n` Markov chain autocovariance:
`|markovAutocovariance μ κ F n| ≤ inherentVariance μ F`. -/
theorem abs_markovAutocovariance_le_inherentVariance {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) (n : ℕ) :
    |markovAutocovariance μ κ F n| ≤ inherentVariance μ F := by
  set P := markovChainLaw μ κ
  set m := ∫ y, F y ∂μ
  let g : E → ℝ := fun x ↦ F x - m
  have hg : MemLp g 2 μ := hF.sub (memLp_const m)
  have hg_sq : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have hgn : MemLp (fun ω : ℕ → E ↦ g (ω n)) 2 P := memLp_eval_markovChainLaw hinv hg n
  have hg0 : MemLp (fun ω : ℕ → E ↦ g (ω 0)) 2 P := memLp_eval_markovChainLaw hinv hg 0
  have hprod : Integrable (fun ω : ℕ → E ↦ g (ω n) * g (ω 0)) P := hgn.integrable_mul hg0
  have hsqn : Integrable (fun ω : ℕ → E ↦ g (ω n) ^ 2) P := hgn.integrable_sq
  have hsq0 : Integrable (fun ω : ℕ → E ↦ g (ω 0) ^ 2) P := hg0.integrable_sq
  have hint_n : ∫ ω, g (ω n) ^ 2 ∂P = inherentVariance μ F := by
    rw [integral_eval_markovChainLaw hinv hg_sq.aestronglyMeasurable n, inherentVariance_def]
  have hint_0 : ∫ ω, g (ω 0) ^ 2 ∂P = inherentVariance μ F := by
    rw [integral_eval_markovChainLaw hinv hg_sq.aestronglyMeasurable 0, inherentVariance_def]
  have hupper : 2 * markovAutocovariance μ κ F n ≤ 2 * inherentVariance μ F := by
    have hnonneg : 0 ≤ ∫ ω, (g (ω n) - g (ω 0)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (g (ω n) - g (ω 0)) ^ 2 ∂P =
        (∫ ω, g (ω n) ^ 2 ∂P) - 2 * markovAutocovariance μ κ F n + ∫ ω, g (ω 0) ^ 2 ∂P := by
      calc
        ∫ ω, (g (ω n) - g (ω 0)) ^ 2 ∂P
            = ∫ ω, ((g (ω n) ^ 2 - 2 * (g (ω n) * g (ω 0))) + g (ω 0) ^ 2) ∂P :=
              integral_congr_ae (ae_of_all P fun ω ↦ by ring)
        _ = (∫ ω, (g (ω n) ^ 2 - 2 * (g (ω n) * g (ω 0))) ∂P) + ∫ ω, g (ω 0) ^ 2 ∂P :=
              integral_add (hsqn.sub (hprod.const_mul 2)) hsq0
        _ = (∫ ω, g (ω n) ^ 2 ∂P) - 2 * markovAutocovariance μ κ F n + ∫ ω, g (ω 0) ^ 2 ∂P := by
              rw [integral_sub hsqn (hprod.const_mul 2), integral_const_mul,
                markovAutocovariance_def]
    linarith
  have hlower : -2 * inherentVariance μ F ≤ 2 * markovAutocovariance μ κ F n := by
    have hnonneg : 0 ≤ ∫ ω, (g (ω n) + g (ω 0)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (g (ω n) + g (ω 0)) ^ 2 ∂P =
        (∫ ω, g (ω n) ^ 2 ∂P) + 2 * markovAutocovariance μ κ F n + ∫ ω, g (ω 0) ^ 2 ∂P := by
      calc
        ∫ ω, (g (ω n) + g (ω 0)) ^ 2 ∂P
            = ∫ ω, ((g (ω n) ^ 2 + 2 * (g (ω n) * g (ω 0))) + g (ω 0) ^ 2) ∂P :=
              integral_congr_ae (ae_of_all P fun ω ↦ by ring)
        _ = (∫ ω, (g (ω n) ^ 2 + 2 * (g (ω n) * g (ω 0))) ∂P) + ∫ ω, g (ω 0) ^ 2 ∂P :=
              integral_add (hsqn.add (hprod.const_mul 2)) hsq0
        _ = (∫ ω, g (ω n) ^ 2 ∂P) + 2 * markovAutocovariance μ κ F n + ∫ ω, g (ω 0) ^ 2 ∂P := by
              rw [integral_add hsqn (hprod.const_mul 2), integral_const_mul,
                markovAutocovariance_def]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 2. Exact Bartlett Variance Decomposition vs Unweighted Partial Sum & Asymptotic Limit -/

/-- Exact finite-`N` Bartlett Cesàro-weighted correlation factor
`1 + (2 / inherentVariance μ F) * ∑ n ∈ Ico 1 N, (1 - n / N) * markovAutocovariance μ κ F n`. -/
def bartlettCorrelationFactor {E : Type*} [MeasurableSpace E] (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) (N : ℕ) : ℝ :=
  1 + (2 / inherentVariance μ F) *
    ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * markovAutocovariance μ κ F n

/-- Definitional unfolding of `bartlettCorrelationFactor`. -/
theorem bartlettCorrelationFactor_def {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (κ : Kernel E E) [IsMarkovKernel κ] (F : E → ℝ) (N : ℕ) :
    bartlettCorrelationFactor μ κ F N =
      1 + (2 / inherentVariance μ F) *
        ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * markovAutocovariance μ κ F n := by rfl

/-- At `N = 1`, `bartlettCorrelationFactor` equals `1`. -/
@[simp]
theorem bartlettCorrelationFactor_one {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (κ : Kernel E E) [IsMarkovKernel κ] (F : E → ℝ) :
    bartlettCorrelationFactor μ κ F 1 = 1 := by
  simp [bartlettCorrelationFactor_def]

/-- Unweighted partial-sum correlation factor
`1 + (2 / inherentVariance μ F) * ∑ n ∈ Icc 1 N, markovAutocovariance μ κ F n`. -/
def paperCorrelationFactor {E : Type*} [MeasurableSpace E] (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) (N : ℕ) : ℝ :=
  1 + (2 / inherentVariance μ F) * ∑ n ∈ Finset.Icc 1 N, markovAutocovariance μ κ F n

/-- Definitional unfolding of `paperCorrelationFactor`. -/
theorem paperCorrelationFactor_def {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (κ : Kernel E E) [IsMarkovKernel κ] (F : E → ℝ) (N : ℕ) :
    paperCorrelationFactor μ κ F N =
      1 + (2 / inherentVariance μ F) * ∑ n ∈ Finset.Icc 1 N, markovAutocovariance μ κ F n := by rfl

/-- Asymptotic integrated correlation factor
`1 + (2 / inherentVariance μ F) * ∑' n : ℕ, markovAutocovariance μ κ F (n + 1)`. -/
def asymptoticCorrelationFactor {E : Type*} [MeasurableSpace E] (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) : ℝ :=
  1 + (2 / inherentVariance μ F) * ∑' n : ℕ, markovAutocovariance μ κ F (n + 1)

/-- Definitional unfolding of `asymptoticCorrelationFactor`. -/
theorem asymptoticCorrelationFactor_def {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (κ : Kernel E E) [IsMarkovKernel κ] (F : E → ℝ) :
    asymptoticCorrelationFactor μ κ F =
      1 + (2 / inherentVariance μ F) * ∑' n : ℕ, markovAutocovariance μ κ F (n + 1) := by rfl

/-- Stationary unbiasedness of the MCMC sample average: for `1 ≤ N`, the expectation of
`mcmcSampleMean F N` under `markovChainLaw μ κ` equals `∫ x, F x ∂μ`. -/
theorem integral_mcmcSampleMean_eq {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : Integrable F μ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, mcmcSampleMean F N ω ∂markovChainLaw μ κ = ∫ x, F x ∂μ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : ∀ n ∈ Finset.Icc 1 N, Integrable (fun ω : ℕ → E ↦ F (ω n)) (markovChainLaw μ κ) := by
    intro n _
    rw [← memLp_one_iff_integrable] at hF ⊢
    exact memLp_eval_markovChainLaw hinv hF n
  simp_rw [mcmcSampleMean_def]
  rw [integral_const_mul, integral_finsetSum (Finset.Icc 1 N) hint]
  have hsum : ∑ n ∈ Finset.Icc 1 N, ∫ ω, F (ω n) ∂markovChainLaw μ κ =
      (N : ℝ) * ∫ x, F x ∂μ := by
    calc
      ∑ n ∈ Finset.Icc 1 N, ∫ ω, F (ω n) ∂markovChainLaw μ κ
          = ∑ _n ∈ Finset.Icc 1 N, ∫ x, F x ∂μ :=
            Finset.sum_congr rfl fun n _ ↦
              integral_eval_markovChainLaw hinv hF.aestronglyMeasurable n
      _ = (Finset.Icc 1 N).card • ∫ x, F x ∂μ := Finset.sum_const _
      _ = (N : ℝ) * ∫ x, F x ∂μ := by
            rw [Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
  rw [hsum]
  field_simp [hN_ne]

/-- Combinatorial Bartlett diagonal-plus-off-diagonal reduction for any symmetric Toeplitz sum on
`Finset.Icc 1 N ×ˢ Finset.Icc 1 N`. -/
private theorem sum_Icc_prod_toeplitz (c : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, c (if j ≤ i then i - j else j - i) =
      (N : ℝ) * c 0 + 2 * ∑ n ∈ Finset.Ico 1 N, ((N - n : ℕ) : ℝ) * c n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotMem]
    have hrow : ∑ j ∈ insert (N + 1) (Finset.Icc 1 N),
        c (if j ≤ N + 1 then N + 1 - j else j - (N + 1)) =
        c 0 + ∑ j ∈ Finset.Icc 1 N, c (N + 1 - j) := by
      rw [Finset.sum_insert hnotMem]
      simp only [le_rfl, ↓reduceIte, Nat.sub_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ N + 1 := by
        rw [Finset.mem_Icc] at hj
        omega
      simp [hj']
    have hcols : ∑ i ∈ Finset.Icc 1 N,
        ∑ j ∈ insert (N + 1) (Finset.Icc 1 N), c (if j ≤ i then i - j else j - i) =
        (∑ j ∈ Finset.Icc 1 N, c (N + 1 - j)) +
          ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, c (if j ≤ i then i - j else j - i) := by
      calc
        ∑ i ∈ Finset.Icc 1 N,
            ∑ j ∈ insert (N + 1) (Finset.Icc 1 N), c (if j ≤ i then i - j else j - i)
            = ∑ i ∈ Finset.Icc 1 N,
                (c (N + 1 - i) + ∑ j ∈ Finset.Icc 1 N, c (if j ≤ i then i - j else j - i)) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Finset.sum_insert hnotMem]
              have hi' : ¬ N + 1 ≤ i := by
                rw [Finset.mem_Icc] at hi
                omega
              simp [hi']
        _ = (∑ i ∈ Finset.Icc 1 N, c (N + 1 - i)) +
              ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, c (if j ≤ i then i - j else j - i) :=
            Finset.sum_add_distrib
    rw [hrow, hcols, ih]
    have hbij : ∑ j ∈ Finset.Icc 1 N, c (N + 1 - j) = ∑ n ∈ Finset.Icc 1 N, c n := by
      refine Finset.sum_bij (fun j _ ↦ N + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro n hn
        refine ⟨N + 1 - n, ?_, ?_⟩
        · rw [Finset.mem_Icc] at hn ⊢
          omega
        · rw [Finset.mem_Icc] at hn
          omega
      · intros
        rfl
    rw [hbij]
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have hIco : Finset.Ico 1 (N + 1) = insert N (Finset.Ico 1 N) := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hIcc_eq : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]
        omega
      have hN_notMem : N ∉ Finset.Ico 1 N := by simp
      rw [hIco, hIcc_eq, Finset.sum_insert hN_notMem, Finset.sum_insert hN_notMem]
      have hstep : ∑ x ∈ Finset.Ico 1 N, ((N + 1 - x : ℕ) : ℝ) * c x =
          ∑ x ∈ Finset.Ico 1 N, (((N - x : ℕ) : ℝ) * c x + c x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_Ico] at hx
        have hsub : N + 1 - x = (N - x) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
        ring
      rw [hstep, Finset.sum_add_distrib]
      have hN1 : ((N + 1 - N : ℕ) : ℝ) = 1 := by
        rw [show N + 1 - N = 1 by omega, Nat.cast_one]
      rw [hN1, Nat.cast_add, Nat.cast_one]
      ring

/-- **Exact finite-`N` stationary variance decomposition** of `mcmcSampleMean`: for a stationary
Markov chain with `MemLp F 2 μ` and `1 ≤ N`, the mean-square error equals `(1 / N)` times
`inherentVariance μ F` plus the Bartlett Cesàro-weighted autocovariance sum. -/
theorem variance_mcmcSampleMean_eq_sum {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (mcmcSampleMean F N ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κ =
      (inherentVariance μ F +
        2 * ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * markovAutocovariance μ κ F n) /
        (N : ℝ) := by
  set P := markovChainLaw μ κ
  set m := ∫ x, F x ∂μ
  let g : E → ℝ := fun x ↦ F x - m
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean_sub : ∀ ω : ℕ → E,
      (mcmcSampleMean F N ω - m) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, g (ω i) * g (ω j) := by
    intro ω
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc, show N + 1 - 1 = N by omega]
    have hdiff : mcmcSampleMean F N ω - m = (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, g (ω i) := by
      rw [mcmcSampleMean_def]
      have hsum_sub : ∑ i ∈ Finset.Icc 1 N, g (ω i) =
          (∑ i ∈ Finset.Icc 1 N, F (ω i)) - (N : ℝ) * m := by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [hsum_sub]
      field_simp [hN_ne]
    rw [hdiff, mul_pow, inv_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hint_prod : ∀ i j : ℕ, Integrable (fun ω : ℕ → E ↦ g (ω i) * g (ω j)) P := fun i j ↦
    (memLp_centered_eval_markovChainLaw hinv hF i).integrable_mul
      (memLp_centered_eval_markovChainLaw hinv hF j)
  have hterm_eq : ∀ i j : ℕ,
      ∫ ω, g (ω i) * g (ω j) ∂P =
        markovAutocovariance μ κ F (if j ≤ i then i - j else j - i) := by
    intro i j
    by_cases hij : j ≤ i
    · simp only [hij, ↓reduceIte]
      exact integral_centered_mul_eq_markovAutocovariance hinv hF hij
    · have hji : i ≤ j := by omega
      simp only [hij, ↓reduceIte]
      calc
        ∫ ω, g (ω i) * g (ω j) ∂P = ∫ ω, g (ω j) * g (ω i) ∂P :=
          integral_congr_ae (ae_of_all P fun _ ↦ mul_comm _ _)
        _ = markovAutocovariance μ κ F (j - i) :=
          integral_centered_mul_eq_markovAutocovariance hinv hF hji
  calc
    ∫ ω, (mcmcSampleMean F N ω - m) ^ 2 ∂P
        = ∫ ω, ((N : ℝ) ^ 2)⁻¹ *
            (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, g (ω i) * g (ω j)) ∂P :=
          integral_congr_ae (ae_of_all P hmean_sub)
    _ = ((N : ℝ) ^ 2)⁻¹ *
          ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∫ ω, g (ω i) * g (ω j) ∂P := by
          rw [integral_const_mul, integral_finsetSum (Finset.Icc 1 N) fun i _ ↦
            integrable_finsetSum (Finset.Icc 1 N) fun j _ ↦ hint_prod i j]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_finsetSum (Finset.Icc 1 N) fun j _ ↦ hint_prod i j
    _ = ((N : ℝ) ^ 2)⁻¹ *
          ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
            markovAutocovariance μ κ F (if j ≤ i then i - j else j - i) := by
          simp_rw [hterm_eq]
    _ = ((N : ℝ) ^ 2)⁻¹ *
          ((N : ℝ) * markovAutocovariance μ κ F 0 +
            2 * ∑ n ∈ Finset.Ico 1 N, ((N - n : ℕ) : ℝ) * markovAutocovariance μ κ F n) := by
          rw [sum_Icc_prod_toeplitz (markovAutocovariance μ κ F) N]
    _ = (inherentVariance μ F +
          2 * ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * markovAutocovariance μ κ F n) /
          (N : ℝ) := by
          rw [markovAutocovariance_zero μ κ hF.aestronglyMeasurable]
          have hweights : ∑ n ∈ Finset.Ico 1 N, ((N - n : ℕ) : ℝ) * markovAutocovariance μ κ F n =
              (N : ℝ) * ∑ n ∈ Finset.Ico 1 N,
                (1 - (n : ℝ) / (N : ℝ)) * markovAutocovariance μ κ F n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [Finset.mem_Ico] at hn
            rw [Nat.cast_sub (by omega : n ≤ N)]
            field_simp [hN_ne]
          rw [hweights]
          field_simp [hN_ne]

/-- **Exact finite-`N` Bartlett correlation factor formula** for the MCMC sample-mean variance when
`0 < inherentVariance μ F`. -/
theorem variance_mcmcSampleMean_eq_bartlett {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < inherentVariance μ F)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (mcmcSampleMean F N ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κ =
      inherentVariance μ F * bartlettCorrelationFactor μ κ F N / (N : ℝ) := by
  rw [variance_mcmcSampleMean_eq_sum hinv hF hN, bartlettCorrelationFactor_def]
  have hvar_ne : inherentVariance μ F ≠ 0 := hvar.ne'
  congr 1
  field_simp [hvar_ne]

/-- **Exact finite-`N` Bartlett correlation factor formula** for `Var[mcmcSampleMean F N; ...]`. -/
theorem variance_mcmcSampleMean_eq_bartlett' {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < Var[F; μ])
    {N : ℕ} (hN : 1 ≤ N) :
    Var[mcmcSampleMean F N; markovChainLaw μ κ] =
      Var[F; μ] * bartlettCorrelationFactor μ κ F N / (N : ℝ) := by
  have hF_int : Integrable F μ := hF.integrable one_le_two
  have hm : AEMeasurable (mcmcSampleMean F N) (markovChainLaw μ κ) := by
    have hsum := ((memLp_finsetSum' (Finset.Icc 1 N) fun n _ ↦
      memLp_eval_markovChainLaw hinv hF n).const_mul (N : ℝ)⁻¹).aemeasurable
    refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
    simp
  have hvar' : 0 < inherentVariance μ F := by
    rwa [inherentVariance_eq_variance μ hF.aemeasurable]
  rw [variance_eq_integral hm, integral_mcmcSampleMean_eq hinv hF_int hN,
    ← inherentVariance_eq_variance μ hF.aemeasurable]
  exact variance_mcmcSampleMean_eq_bartlett hinv hF hvar' hN

/-- Nonnegativity of `bartlettCorrelationFactor` for every `1 ≤ N` when `0 < inherentVariance μ F`.
-/
theorem bartlettCorrelationFactor_nonneg {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < inherentVariance μ F)
    {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ bartlettCorrelationFactor μ κ F N := by
  have hmse_nonneg : 0 ≤ ∫ ω, (mcmcSampleMean F N ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [variance_mcmcSampleMean_eq_bartlett hinv hF hvar hN] at hmse_nonneg
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_nonneg : 0 ≤ inherentVariance μ F * bartlettCorrelationFactor μ κ F N := by
    have hmul := mul_nonneg hmse_nonneg hN_pos.le
    rwa [div_mul_cancel₀ _ hN_pos.ne'] at hmul
  exact nonneg_of_mul_nonneg_right hprod_nonneg hvar

/-- Under summable autocovariances, the unweighted `paperCorrelationFactor` converges as `N → ∞`
to `asymptoticCorrelationFactor`. -/
theorem tendsto_paperCorrelationFactor {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {κ : Kernel E E} [IsMarkovKernel κ] {F : E → ℝ}
    (hsum : Summable fun n : ℕ ↦ |markovAutocovariance μ κ F (n + 1)|) :
    Tendsto (paperCorrelationFactor μ κ F) atTop (𝓝 (asymptoticCorrelationFactor μ κ F)) := by
  have hsum' : Summable fun n : ℕ ↦ markovAutocovariance μ κ F (n + 1) := hsum.of_abs
  have hpartial : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, markovAutocovariance μ κ F (k + 1))
      atTop (𝓝 (∑' n : ℕ, markovAutocovariance μ κ F (n + 1))) :=
    hsum'.hasSum.tendsto_sum_nat
  have hreindex : paperCorrelationFactor μ κ F =
      fun N : ℕ ↦ 1 + (2 / inherentVariance μ F) *
        ∑ k ∈ Finset.range N, markovAutocovariance μ κ F (k + 1) := by
    ext N
    rw [paperCorrelationFactor_def]
    congr 2
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hreindex, asymptoticCorrelationFactor_def]
  exact tendsto_const_nhds.add (hpartial.const_mul _)

/-- Under summable autocovariances, the exact `bartlettCorrelationFactor` converges as `N → ∞`
to `asymptoticCorrelationFactor` by Tannery's dominated convergence theorem (Kronecker/Cesàro). -/
theorem tendsto_bartlettCorrelationFactor {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {κ : Kernel E E} [IsMarkovKernel κ] {F : E → ℝ}
    (hsum : Summable fun n : ℕ ↦ |markovAutocovariance μ κ F (n + 1)|) :
    Tendsto (bartlettCorrelationFactor μ κ F) atTop (𝓝 (asymptoticCorrelationFactor μ κ F)) := by
  let f : ℕ → ℕ → ℝ := fun N k ↦
    if k + 1 < N then (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) * markovAutocovariance μ κ F (k + 1)
    else 0
  have hpt : ∀ k : ℕ, Tendsto (fun N ↦ f N k) atTop (𝓝 (markovAutocovariance μ κ F (k + 1))) := by
    intro k
    have hdiv : Tendsto (fun N : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    have hlin : Tendsto
        (fun N : ℕ ↦ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) * markovAutocovariance μ κ F (k + 1))
        atTop (𝓝 (markovAutocovariance μ κ F (k + 1))) := by
      simpa using h1.mul_const (markovAutocovariance μ κ F (k + 1))
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop (k + 1)] with N hN
    simp [f, hN]
  have hbdd : ∀ᶠ N in atTop, ∀ k : ℕ, ‖f N k‖ ≤ |markovAutocovariance μ κ F (k + 1)| := by
    refine Eventually.of_forall fun N k ↦ ?_
    dsimp only [f]
    split_ifs with hk
    · rw [Real.norm_eq_abs, abs_mul]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
      have hw0 : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        have hle1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hk_le
        linarith
      have hw1 : 1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
        have hdiv0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
        linarith
      rw [abs_of_nonneg hw0]
      exact mul_le_of_le_one_left (abs_nonneg _) hw1
    · simp
  have htannery : Tendsto (fun N ↦ ∑' k : ℕ, f N k) atTop
      (𝓝 (∑' k : ℕ, markovAutocovariance μ κ F (k + 1))) :=
    tendsto_tsum_of_dominated_convergence hsum hpt hbdd
  have htsum_eq : bartlettCorrelationFactor μ κ F =
      fun N : ℕ ↦ 1 + (2 / inherentVariance μ F) * ∑' k : ℕ, f N k := by
    ext N
    rw [bartlettCorrelationFactor_def]
    congr 2
    symm
    rw [tsum_eq_sum (s := Finset.range (N - 1))]
    · refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico]
        omega
      · intro k₁ _ k₂ _ heq
        omega
      · intro n hn
        rw [Finset.mem_Ico] at hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        have hkN : k + 1 < N := by omega
        simp [f, hkN, Nat.cast_add, Nat.cast_one]
    · intro k hk
      rw [Finset.mem_range] at hk
      have hkN : ¬ k + 1 < N := by omega
      simp [f, hkN]
  rw [htsum_eq, asymptoticCorrelationFactor_def]
  exact tendsto_const_nhds.add (htannery.const_mul _)

/-- Asymptotic scaled sample-mean variance convergence: `N * Var[\hat{F}_N] → σ_F^2 * K_corr^∞`
as `N → ∞` under stationarity and summable autocovariances. -/
theorem tendsto_mul_variance_mcmcSampleMean {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < inherentVariance μ F)
    (hsum : Summable fun n : ℕ ↦ |markovAutocovariance μ κ F (n + 1)|) :
    Tendsto (fun N : ℕ ↦
      (N : ℝ) * ∫ ω, (mcmcSampleMean F N ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κ)
      atTop (𝓝 (inherentVariance μ F * asymptoticCorrelationFactor μ κ F)) := by
  have hlim : Tendsto (fun N : ℕ ↦ inherentVariance μ F * bartlettCorrelationFactor μ κ F N)
      atTop (𝓝 (inherentVariance μ F * asymptoticCorrelationFactor μ κ F)) :=
    (tendsto_bartlettCorrelationFactor hsum).const_mul (inherentVariance μ F)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [variance_mcmcSampleMean_eq_bartlett hinv hF hvar hN]
  field_simp [hN_ne]

/-- Nonnegativity of `asymptoticCorrelationFactor` under stationarity and summable autocovariances.
-/
theorem asymptoticCorrelationFactor_nonneg {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < inherentVariance μ F)
    (hsum : Summable fun n : ℕ ↦ |markovAutocovariance μ κ F (n + 1)|) :
    0 ≤ asymptoticCorrelationFactor μ κ F := by
  refine ge_of_tendsto (tendsto_bartlettCorrelationFactor hsum) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact bartlettCorrelationFactor_nonneg hinv hF hvar hN

/-! ### 3. Continuum Gaussian Gibbs Counterexample on `EuclideanSpace ℝ (Fin 1)` -/

/-- Reversible Gaussian autoregressive AR(1) Markov kernel on `EuclideanSpace ℝ ι`: from state `x`,
the next state is drawn from `multivariateGaussian (c • x) ((1 - c ^ 2) • 1)`. -/
def gaussianAR1Kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x := multivariateGaussian (c • x) ((1 - c ^ 2) • (1 : Matrix ι ι ℝ))
  measurable' :=
    measurable_multivariateGaussian.comp ((measurable_id.const_smul c).prodMk measurable_const)

/-- Pointwise evaluation of `gaussianAR1Kernel`. -/
@[simp, grind =]
theorem gaussianAR1Kernel_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    gaussianAR1Kernel c x = multivariateGaussian (c • x) ((1 - c ^ 2) • (1 : Matrix ι ι ℝ)) := by
  rfl

/-- `gaussianAR1Kernel c` is a Markov kernel on `EuclideanSpace ℝ ι` for every `c : ℝ`. -/
instance isMarkovKernel_gaussianAR1Kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    IsMarkovKernel (gaussianAR1Kernel (ι := ι) c) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (c • x) _))⟩

private theorem one_sub_sq_pos_of_abs_lt_one {c : ℝ} (hc : |c| < 1) : 0 < 1 - c ^ 2 := by
  have hc' := abs_lt.mp hc
  nlinarith

/-- Lebesgue transition density of `gaussianAR1Kernel c` when `|c| < 1`, showing everywhere-positive
Gaussian transition density on `EuclideanSpace ℝ ι`. -/
theorem gaussianAR1Kernel_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
    (hc : |c| < 1) (x : EuclideanSpace ℝ ι) :
    gaussianAR1Kernel c x =
      volume.withDensity
        (multivariateGaussianPDF (c • x) ((1 - c ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rw [gaussianAR1Kernel_apply]
  exact multivariateGaussian_eq_withDensity
    (Matrix.PosDef.one.smul (one_sub_sq_pos_of_abs_lt_one hc)) (c • x)

/-- Detailed balance (reversibility) of `gaussianAR1Kernel c` (`|c| < 1`) with respect to the
standard Gaussian Gibbs measure `stdGaussian (EuclideanSpace ℝ ι)` (`V(x) = ‖x‖^2 / 2`, `β = 1`).
-/
theorem isReversible_gaussianAR1Kernel_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
    (hc : |c| < 1) :
    (gaussianAR1Kernel (ι := ι) c).IsReversible (stdGaussian (EuclideanSpace ℝ ι)) := by
  have h1c : 0 < 1 - c ^ 2 := one_sub_sq_pos_of_abs_lt_one hc
  set s := 1 - c ^ 2
  set S : Matrix ι ι ℝ := s • (1 : Matrix ι ι ℝ)
  let p₀ : EuclideanSpace ℝ ι → ℝ := fun x ↦
    (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖x‖ ^ 2 / 2)
  have hp₀_nonneg : ∀ x, 0 ≤ p₀ x := fun _ ↦ by dsimp only [p₀]; positivity
  have hp₀_meas : Measurable (fun x ↦ ENNReal.ofReal (p₀ x)) := by
    dsimp only [p₀]
    fun_prop
  have hstd : stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) := stdGaussian_eq_withDensity
  have hSinv : ∀ z : EuclideanSpace ℝ ι, ⟪z, S⁻¹.toEuclideanLin z⟫ = s⁻¹ * ‖z‖ ^ 2 := by
    intro z
    have hmul1 : S * (s⁻¹ • (1 : Matrix ι ι ℝ)) = 1 := by
      dsimp only [S]
      rw [smul_mul_smul_comm, mul_inv_cancel₀ h1c.ne', one_smul, mul_one]
    have hinv_mat : S⁻¹ = s⁻¹ • (1 : Matrix ι ι ℝ) :=
      Matrix.inv_eq_right_inv hmul1
    have hlin : (s⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin z = s⁻¹ • z := by
      ext i
      simp
    rw [hinv_mat, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hflux_symm : ∀ x y : EuclideanSpace ℝ ι,
      p₀ x * multivariateGaussianPDFReal (c • x) S y =
        p₀ y * multivariateGaussianPDFReal (c • y) S x := by
    intro x y
    dsimp only [p₀]
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only
    rw [hSinv (y - c • x), hSinv (x - c • y)]
    have hquad : ‖x‖ ^ 2 + s⁻¹ * ‖y - c • x‖ ^ 2 = ‖y‖ ^ 2 + s⁻¹ * ‖x - c • y‖ ^ 2 := by
      have hyx : ‖y - c • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * c * ⟪y, x⟫ + c ^ 2 * ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
        ring
      have hxy : ‖x - c • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * c * ⟪y, x⟫ + c ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
          real_inner_comm]
        ring
      rw [hyx, hxy]
      have hs_def : s = 1 - c ^ 2 := rfl
      field_simp [h1c.ne']
      rw [hs_def]
      ring
    have hexp :
        exp (-‖x‖ ^ 2 / 2) * exp (-(s⁻¹ * ‖y - c • x‖ ^ 2) / 2) =
          exp (-‖y‖ ^ 2 / 2) * exp (-(s⁻¹ * ‖x - c • y‖ ^ 2) / 2) := by
      rw [← exp_add, ← exp_add]
      congr 1
      linarith
    calc
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖x‖ ^ 2 / 2) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            exp (-(s⁻¹ * ‖y - c • x‖ ^ 2) / 2))
          = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
              ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
              (exp (-‖x‖ ^ 2 / 2) * exp (-(s⁻¹ * ‖y - c • x‖ ^ 2) / 2)) := by ring
      _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
              ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
              (exp (-‖y‖ ^ 2 / 2) * exp (-(s⁻¹ * ‖x - c • y‖ ^ 2) / 2)) := by rw [hexp]
      _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖y‖ ^ 2 / 2) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            exp (-(s⁻¹ * ‖x - c • y‖ ^ 2) / 2)) := by ring
  intro A B hA hB
  have hkerA : Measurable fun x : EuclideanSpace ℝ ι ↦ gaussianAR1Kernel c x B :=
    (gaussianAR1Kernel c).measurable_coe hB
  have hkerB : Measurable fun y : EuclideanSpace ℝ ι ↦ gaussianAR1Kernel c y A :=
    (gaussianAR1Kernel c).measurable_coe hA
  have hjoint_meas : Measurable fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (p₀ q.1 * multivariateGaussianPDFReal (c • q.1) S q.2) := by
    refine Measurable.ennreal_ofReal ?_
    have hsub : Continuous fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2 - c • q.1 :=
      continuous_snd.sub (continuous_fst.const_smul c)
    have hcont : Continuous fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p₀ q.1 * multivariateGaussianPDFReal (c • q.1) S q.2 := by
      have heq_fn : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          p₀ q.1 * multivariateGaussianPDFReal (c • q.1) S q.2) =
          fun q ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖q.1‖ ^ 2 / 2) *
            ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
              exp (-⟪q.2 - c • q.1, S⁻¹.toEuclideanLin (q.2 - c • q.1)⟫ / 2)) := by
        ext q
        simp [p₀, multivariateGaussianPDFReal_def]
      rw [heq_fn]
      refine (continuous_const.mul (Real.continuous_exp.comp
        (((continuous_fst.norm.pow 2).neg).div_const 2))).mul ?_
      exact continuous_const.mul (Real.continuous_exp.comp
        (((hsub.inner ((LinearMap.continuous_of_finiteDimensional _).comp hsub)).neg).div_const 2))
    exact hcont.measurable
  have hside (U V : Set (EuclideanSpace ℝ ι)) (hU : MeasurableSet U) (hV : MeasurableSet V)
      (hkerV : Measurable fun x ↦ gaussianAR1Kernel c x V) :
      ∫⁻ x in U, gaussianAR1Kernel c x V ∂stdGaussian (EuclideanSpace ℝ ι) =
        ∫⁻ x, ∫⁻ y, (U ×ˢ V).indicator
          (fun q ↦ ENNReal.ofReal (p₀ q.1 * multivariateGaussianPDFReal (c • q.1) S q.2))
          (x, y) ∂volume ∂volume := by
    rw [hstd, ← lintegral_indicator hU,
      lintegral_withDensity_eq_lintegral_mul _ hp₀_meas (hkerV.indicator hU)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ U
    · simp only [Pi.mul_apply, Set.indicator_of_mem hx]
      rw [gaussianAR1Kernel_eq_withDensity hc x, withDensity_apply _ hV, ← lintegral_indicator hV,
        ← lintegral_const_mul _ ((measurable_multivariateGaussianPDF _ _).indicator hV)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ V
      · have hxy : (x, y) ∈ U ×ˢ V := ⟨hx, hy⟩
        simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hxy, multivariateGaussianPDF_def,
          ← ENNReal.ofReal_mul (hp₀_nonneg x), S, s]
      · have hxy : (x, y) ∉ U ×ˢ V := fun h ↦ hy h.2
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]
    · simp only [Pi.mul_apply, Set.indicator_of_notMem hx, mul_zero]
      symm
      refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all _ fun y ↦ ?_)
      · exact ((hjoint_meas.indicator (hU.prod hV)).comp
          (measurable_const.prodMk measurable_id)).aemeasurable
      · have hxy : (x, y) ∉ U ×ˢ V := fun h ↦ hx h.1
        simp [Set.indicator_of_notMem hxy]
  rw [hside A B hA hB hkerA, hside B A hB hA hkerB]
  let G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ := fun x y ↦
    (A ×ˢ B).indicator
      (fun q ↦ ENNReal.ofReal (p₀ q.1 * multivariateGaussianPDFReal (c • q.1) S q.2)) (x, y)
  have hGm : AEMeasurable (Function.uncurry G) (volume.prod volume) :=
    (hjoint_meas.indicator (hA.prod hB)).aemeasurable
  change (∫⁻ x, ∫⁻ y, G x y ∂volume ∂volume) = _
  rw [lintegral_lintegral_swap hGm]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  dsimp only [G]
  by_cases hy : y ∈ B <;> by_cases hx : x ∈ A
  · have hxy : (x, y) ∈ A ×ˢ B := ⟨hx, hy⟩
    have hyx : (y, x) ∈ B ×ˢ A := ⟨hy, hx⟩
    simp [Set.indicator_of_mem hxy, Set.indicator_of_mem hyx, hflux_symm x y]
  · have hxy : (x, y) ∉ A ×ˢ B := fun h ↦ hx h.1
    have hyx : (y, x) ∉ B ×ˢ A := fun h ↦ hx h.2
    simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hyx]
  · have hxy : (x, y) ∉ A ×ˢ B := fun h ↦ hy h.2
    have hyx : (y, x) ∉ B ×ˢ A := fun h ↦ hy h.1
    simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hyx]
  · have hxy : (x, y) ∉ A ×ˢ B := fun h ↦ hx h.1
    have hyx : (y, x) ∉ B ×ˢ A := fun h ↦ hy h.1
    simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hyx]

/-- Stationarity of `stdGaussian (EuclideanSpace ℝ ι)` under `gaussianAR1Kernel c` (`|c| < 1`). -/
theorem invariant_gaussianAR1Kernel_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
    (hc : |c| < 1) :
    (gaussianAR1Kernel (ι := ι) c).Invariant (stdGaussian (EuclideanSpace ℝ ι)) :=
  (isReversible_gaussianAR1Kernel_stdGaussian hc).invariant

/-- First coordinate observable `x ↦ x 0` on `EuclideanSpace ℝ (Fin 1)`. -/
private def coordZeroObs (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

private theorem memLp_coordZeroObs (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp coordZeroObs p (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  have hclm : coordZeroObs = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
  rw [hclm, ← multivariateGaussian_zero_one]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (IsGaussian.memLp_id _ p hp)

private theorem integral_coordZeroObs_stdGaussian :
    ∫ x, coordZeroObs x ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 0 := by
  change ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x
    ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 0
  exact integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))

private theorem inherentVariance_coordZeroObs_stdGaussian :
    inherentVariance (stdGaussian (EuclideanSpace ℝ (Fin 1))) coordZeroObs = 1 := by
  have hmeas : AEMeasurable coordZeroObs (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    (memLp_coordZeroObs 2 ENNReal.ofNat_ne_top).aemeasurable
  rw [inherentVariance_eq_variance _ hmeas, ← multivariateGaussian_zero_one]
  change Var[fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0;
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)] = 1
  rw [variance_eval_multivariateGaussian Matrix.PosSemidef.one 0]
  simp

private theorem integral_coordZeroObs_gaussianAR1Kernel (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ∫ y, coordZeroObs y ∂gaussianAR1Kernel c x = c * coordZeroObs x := by
  rw [gaussianAR1Kernel_apply]
  change ∫ y, y 0 ∂multivariateGaussian (c • x) ((1 - c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
    c * x 0
  rw [integral_eval_multivariateGaussian]
  simp

private theorem markovAutocovariance_coordZeroObs {c : ℝ} (hc : |c| < 1) (n : ℕ) :
    markovAutocovariance (stdGaussian (EuclideanSpace ℝ (Fin 1))) (gaussianAR1Kernel c)
      coordZeroObs n = c ^ n := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  set κ := gaussianAR1Kernel (ι := Fin 1) c
  have hinv : κ.Invariant μ := invariant_gaussianAR1Kernel_stdGaussian hc
  have hF2 : MemLp coordZeroObs 2 μ := memLp_coordZeroObs 2 ENNReal.ofNat_ne_top
  have hmean : ∫ y, coordZeroObs y ∂μ = 0 := integral_coordZeroObs_stdGaussian
  have hcoord_meas : Measurable coordZeroObs :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  induction n with
  | zero =>
    rw [markovAutocovariance_zero μ κ hF2.aestronglyMeasurable,
      inherentVariance_coordZeroObs_stdGaussian, pow_zero]
  | succ n ih =>
    let P := markovChainLaw μ κ
    let pref : (ℕ → EuclideanSpace ℝ (Fin 1)) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1) :=
      fun ω i ↦ ω i.1
    let pair : (ℕ → EuclideanSpace ℝ (Fin 1)) →
        (Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ (pref ω, ω (n + 1))
    let K := κ.comap (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) ↦ w (Fin.last n))
      (measurable_pi_apply (Fin.last n))
    have hpref_meas : Measurable pref := by fun_prop
    have hpair_meas : Measurable pair := hpref_meas.prodMk (measurable_pi_apply (n + 1))
    have hjoint : P.map pair = P.map pref ⊗ₘ K :=
      markovChainLaw_map_prefix_succ_eq_compProd μ κ n
    let ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun q ↦ coordZeroObs q.2 * coordZeroObs (q.1 0)
    have hψ_meas : Measurable ψ :=
      (hcoord_meas.comp measurable_snd).mul
        (hcoord_meas.comp ((measurable_pi_apply 0).comp measurable_fst))
    have hψ_chain : Integrable (fun ω ↦ coordZeroObs (ω (n + 1)) * coordZeroObs (ω 0)) P :=
      (memLp_eval_markovChainLaw hinv hF2 (n + 1)).integrable_mul
        (memLp_eval_markovChainLaw hinv hF2 0)
    have hψ_comp : Integrable ψ (P.map pref ⊗ₘ K) := by
      rw [← hjoint, integrable_map_measure hψ_meas.aestronglyMeasurable hpair_meas.aemeasurable]
      exact hψ_chain
    let ξ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun w ↦ coordZeroObs (w (Fin.last n)) * coordZeroObs (w 0)
    have hξ_meas : Measurable ξ :=
      (hcoord_meas.comp (measurable_pi_apply (Fin.last n))).mul
        (hcoord_meas.comp (measurable_pi_apply 0))
    rw [markovAutocovariance_def, hmean]
    simp only [sub_zero]
    calc
      ∫ ω, coordZeroObs (ω (n + 1)) * coordZeroObs (ω 0) ∂P
          = ∫ q, ψ q ∂P.map pair :=
            (integral_map hpair_meas.aemeasurable
              (by rw [hjoint]; exact hψ_comp.aestronglyMeasurable)).symm
      _ = ∫ q, ψ q ∂(P.map pref ⊗ₘ K) := by rw [hjoint]
      _ = ∫ w, ∫ y, coordZeroObs y * coordZeroObs (w 0) ∂K w ∂P.map pref :=
            Measure.integral_compProd hψ_comp
      _ = ∫ w, c * ξ w ∂P.map pref := by
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            dsimp only [K, ξ]
            rw [Kernel.comap_apply, integral_mul_const,
              integral_coordZeroObs_gaussianAR1Kernel c (w (Fin.last n))]
            ring
      _ = c * ∫ w, ξ w ∂P.map pref := integral_const_mul c ξ
      _ = c * ∫ ω, ξ (pref ω) ∂P := by
            rw [integral_map hpref_meas.aemeasurable
              (hξ_meas.stronglyMeasurable.aestronglyMeasurable)]
      _ = c * markovAutocovariance μ κ coordZeroObs n := by
            congr 1
            rw [markovAutocovariance_def, hmean]
            refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
            simp [ξ, pref]
      _ = c ^ (n + 1) := by
            rw [ih, pow_succ']

/-- **Standing-assumption-compliant continuum counterexample on `EuclideanSpace ℝ (Fin 1)`**:
for the standard Gaussian Gibbs measure `μ = stdGaussian (EuclideanSpace ℝ (Fin 1))` (harmonic
potential `V(x) = ‖x‖^2 / 2` at `β = 1`), the reversible Gaussian AR(1) kernel
`κ = gaussianAR1Kernel (-3 / 4)` with everywhere-positive Gaussian transition density, and the
linear coordinate observable `F(x) = x_0`, the unweighted finite-`N` formula gives
`paperCorrelationFactor μ κ F 1 = -1 / 2 < 0` and disagrees with the true sample-mean variance
at both `N = 1` and `N = 2`. -/
theorem paperCorrelationFactor_neg_counterexample :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let κ := gaussianAR1Kernel (ι := Fin 1) (-3 / 4)
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    κ.IsReversible μ ∧ κ.Invariant μ ∧ MemLp F 2 μ ∧
      inherentVariance μ F = 1 ∧
      markovAutocovariance μ κ F 1 = -3 / 4 ∧
      paperCorrelationFactor μ κ F 1 = -1 / 2 ∧
      paperCorrelationFactor μ κ F 1 < 0 ∧
      bartlettCorrelationFactor μ κ F 1 = 1 ∧
      inherentVariance μ F * paperCorrelationFactor μ κ F 1 / (1 : ℝ) ≠
        ∫ ω, (mcmcSampleMean F 1 ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κ ∧
      inherentVariance μ F * paperCorrelationFactor μ κ F 2 / (2 : ℝ) ≠
        ∫ ω, (mcmcSampleMean F 2 ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κ := by
  intro μ κ F
  have hc : |(-3 / 4 : ℝ)| < 1 := by norm_num
  have hrev : κ.IsReversible μ := isReversible_gaussianAR1Kernel_stdGaussian hc
  have hinv : κ.Invariant μ := hrev.invariant
  have hF2 : MemLp F 2 μ := memLp_coordZeroObs 2 ENNReal.ofNat_ne_top
  have hvar : inherentVariance μ F = 1 := inherentVariance_coordZeroObs_stdGaussian
  have hcov1 : markovAutocovariance μ κ F 1 = -3 / 4 := by
    have h1 := markovAutocovariance_coordZeroObs (c := -3 / 4) hc 1
    rw [pow_one] at h1
    exact h1
  have hcov2 : markovAutocovariance μ κ F 2 = 9 / 16 := by
    have h2 := markovAutocovariance_coordZeroObs (c := -3 / 4) hc 2
    have hsq : (-3 / 4 : ℝ) ^ 2 = 9 / 16 := by norm_num
    rw [hsq] at h2
    exact h2
  have hpaper1 : paperCorrelationFactor μ κ F 1 = -1 / 2 := by
    rw [paperCorrelationFactor_def, Finset.Icc_self, Finset.sum_singleton, hvar, hcov1]
    norm_num
  have hbart1 : bartlettCorrelationFactor μ κ F 1 = 1 := bartlettCorrelationFactor_one μ κ F
  have hexact1 :
      ∫ ω, (mcmcSampleMean F 1 ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κ = 1 := by
    rw [variance_mcmcSampleMean_eq_bartlett hinv hF2 (by rw [hvar]; norm_num) le_rfl, hvar, hbart1]
    norm_num
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hIco2 : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  have hpaper2 : paperCorrelationFactor μ κ F 2 = 5 / 8 := by
    rw [paperCorrelationFactor_def, hIcc2, Finset.sum_pair (by decide), hvar, hcov1, hcov2]
    norm_num
  have hbart2 : bartlettCorrelationFactor μ κ F 2 = 1 / 4 := by
    rw [bartlettCorrelationFactor_def, hIco2, Finset.sum_singleton, hvar, hcov1]
    norm_num
  have hexact2 :
      ∫ ω, (mcmcSampleMean F 2 ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κ = 1 / 8 := by
    rw [variance_mcmcSampleMean_eq_bartlett hinv hF2 (by rw [hvar]; norm_num) (by decide),
      hvar, hbart2]
    norm_num
  refine ⟨hrev, hinv, hF2, hvar, hcov1, hpaper1, by linarith, hbart1, ?_, ?_⟩
  · rw [hexact1, hvar, hpaper1]
    norm_num
  · rw [hexact2, hvar, hpaper2]
    norm_num

/-! ### 4. Effective Sample Size and Micro-Macro Efficiency Gain Criterion -/

/-- Effective sample size `N / K_corr` associated with `N` MCMC steps and correlation factor
`kCorr`. -/
def effectiveSampleSize (N : ℕ) (kCorr : ℝ) : ℝ :=
  (N : ℝ) / kCorr

/-- Definitional unfolding of `effectiveSampleSize`. -/
theorem effectiveSampleSize_def (N : ℕ) (kCorr : ℝ) :
    effectiveSampleSize N kCorr = (N : ℝ) / kCorr := by rfl

/-- Pointwise evaluation of `effectiveSampleSize`. -/
@[simp, grind =]
theorem effectiveSampleSize_apply (N : ℕ) (kCorr : ℝ) :
    effectiveSampleSize N kCorr = (N : ℝ) / kCorr := by rfl

/-- Efficiency gain `(varMicro / varMM) * (timeMicro / timeMM)` comparing a micro-macro MCMC
estimator against a microscopic MCMC estimator over a fixed number of sampling steps. -/
def efficiencyGain (varMicro varMM timeMicro timeMM : ℝ) : ℝ :=
  (varMicro / varMM) * (timeMicro / timeMM)

/-- Definitional unfolding of `efficiencyGain`. -/
theorem efficiencyGain_def (varMicro varMM timeMicro timeMM : ℝ) :
    efficiencyGain varMicro varMM timeMicro timeMM =
      (varMicro / varMM) * (timeMicro / timeMM) := by rfl

/-- Pointwise evaluation of `efficiencyGain`. -/
@[simp, grind =]
theorem efficiencyGain_apply (varMicro varMM timeMicro timeMM : ℝ) :
    efficiencyGain varMicro varMM timeMicro timeMM =
      (varMicro / varMM) * (timeMicro / timeMM) := by rfl

/-- **Efficiency gain in terms of Bartlett correlation factors**: for two stationary Markov chains
`κMicro` and `κMM` sharing the same target probability measure `μ` and scalar observable `F`
(`MemLp F 2 μ`, `0 < inherentVariance μ F`), the inherent variance `σ_F^2` and step count `N`
cancel out of the variance ratio, yielding `(K_{corr, micro} / K_{corr, mM}) * (T_micro / T_mM)`.
-/
theorem efficiencyGain_eq_corrRatio_mul_timeRatio {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {κMicro κMM : Kernel E E} [IsMarkovKernel κMicro] [IsMarkovKernel κMM]
    (hinvMicro : κMicro.Invariant μ) (hinvMM : κMM.Invariant μ)
    {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < inherentVariance μ F)
    {N : ℕ} (hN : 1 ≤ N)
    (hkMM : 0 < bartlettCorrelationFactor μ κMM F N)
    (timeMicro timeMM : ℝ) :
    efficiencyGain
        (∫ ω, (mcmcSampleMean F N ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κMicro)
        (∫ ω, (mcmcSampleMean F N ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κMM)
        timeMicro timeMM =
      (bartlettCorrelationFactor μ κMicro F N / bartlettCorrelationFactor μ κMM F N) *
        (timeMicro / timeMM) := by
  rw [efficiencyGain_def,
    variance_mcmcSampleMean_eq_bartlett hinvMicro hF hvar hN,
    variance_mcmcSampleMean_eq_bartlett hinvMM hF hvar hN]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvar_ne : inherentVariance μ F ≠ 0 := hvar.ne'
  have hkMM_ne : bartlettCorrelationFactor μ κMM F N ≠ 0 := hkMM.ne'
  congr 1
  field_simp [hN_ne, hvar_ne, hkMM_ne]

/-- **Efficiency gain in terms of `ProbabilityTheory.variance`**: for two stationary Markov chains
`κMicro` and `κMM` sharing the same target probability measure `μ` and scalar observable `F`
(`MemLp F 2 μ`, `0 < Var[F; μ]`), the variance ratio of `mcmcSampleMean F N` equals the ratio of
their Bartlett correlation factors. -/
theorem efficiencyGain_variance_eq_corrRatio_mul_timeRatio {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {κMicro κMM : Kernel E E} [IsMarkovKernel κMicro] [IsMarkovKernel κMM]
    (hinvMicro : κMicro.Invariant μ) (hinvMM : κMM.Invariant μ)
    {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < Var[F; μ])
    {N : ℕ} (hN : 1 ≤ N)
    (hkMM : 0 < bartlettCorrelationFactor μ κMM F N)
    (timeMicro timeMM : ℝ) :
    efficiencyGain
        Var[mcmcSampleMean F N; markovChainLaw μ κMicro]
        Var[mcmcSampleMean F N; markovChainLaw μ κMM]
        timeMicro timeMM =
      (bartlettCorrelationFactor μ κMicro F N / bartlettCorrelationFactor μ κMM F N) *
        (timeMicro / timeMM) := by
  rw [efficiencyGain_def,
    variance_mcmcSampleMean_eq_bartlett' hinvMicro hF hvar hN,
    variance_mcmcSampleMean_eq_bartlett' hinvMM hF hvar hN]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvar_ne : Var[F; μ] ≠ 0 := hvar.ne'
  have hkMM_ne : bartlettCorrelationFactor μ κMM F N ≠ 0 := hkMM.ne'
  congr 1
  field_simp [hN_ne, hvar_ne, hkMM_ne]

/-- **Efficiency gain in terms of effective sample sizes**: when both Bartlett correlation factors
are strictly positive and `1 ≤ N`, the efficiency gain equals the ratio of effective sample sizes
`(ESS_mM / ESS_micro)` multiplied by the execution-time ratio `(T_micro / T_mM)`. -/
theorem efficiencyGain_eq_effectiveSampleSizeRatio_mul_timeRatio {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {κMicro κMM : Kernel E E} [IsMarkovKernel κMicro] [IsMarkovKernel κMM]
    (hinvMicro : κMicro.Invariant μ) (hinvMM : κMM.Invariant μ)
    {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < inherentVariance μ F)
    {N : ℕ} (hN : 1 ≤ N)
    (hkMicro : 0 < bartlettCorrelationFactor μ κMicro F N)
    (hkMM : 0 < bartlettCorrelationFactor μ κMM F N)
    (timeMicro timeMM : ℝ) :
    efficiencyGain
        (∫ ω, (mcmcSampleMean F N ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κMicro)
        (∫ ω, (mcmcSampleMean F N ω - ∫ x, F x ∂μ) ^ 2 ∂markovChainLaw μ κMM)
        timeMicro timeMM =
      (effectiveSampleSize N (bartlettCorrelationFactor μ κMM F N) /
        effectiveSampleSize N (bartlettCorrelationFactor μ κMicro F N)) *
        (timeMicro / timeMM) := by
  rw [efficiencyGain_eq_corrRatio_mul_timeRatio hinvMicro hinvMM hF hvar hN hkMM timeMicro timeMM,
    effectiveSampleSize_def, effectiveSampleSize_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkMicro_ne : bartlettCorrelationFactor μ κMicro F N ≠ 0 := hkMicro.ne'
  have hkMM_ne : bartlettCorrelationFactor μ κMM F N ≠ 0 := hkMM.ne'
  congr 1
  field_simp [hN_ne, hkMicro_ne, hkMM_ne]

end Papers.arxiv_2003_11962
