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

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2006_08037.GaussianProcess
public import Papers.arxiv_2006_08037.GradientUnbiasedness
public import Papers.arxiv_2006_08037.LookaheadAcquisition

import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Monte Carlo Gradient Estimators, Unbiasedness, $1/M$ Variance Decay, and MSE

This module formalizes the Monte Carlo gradient estimator for `twoStepLookaheadPayoff` and its
unbiasedness, $1/M$ variance decay, and mean squared error convergence from Renganathan, Larson, and
Wild (*Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian Optimization*,
`arXiv:2006.08037v1`, Section 2 Eq. 12, Algorithm 2, and Section 3 Theorem 3.1):

1. **Monte Carlo gradient and joint value-gradient estimators**:
   * `Papers.arxiv_2006_08037.mcTwoStepLookaheadGrad`: $M$-sample Fréchet gradient average.
   * `Papers.arxiv_2006_08037.mcTwoStepLookaheadDeriv`: scalar $M$-sample derivative average.
   * `Papers.arxiv_2006_08037.mcTwoStepLookaheadWithGrad`: paired Algorithm 2 value and
     gradient estimator driven by common standard normal draws
     $Z_1, \dots, Z_M \sim \mathcal{N}(0, 1)$.
2. **Unbiasedness, variance decay, and MSE**:
   * `Papers.arxiv_2006_08037.integral_mcTwoStepLookaheadGrad_eq` and
     `Papers.arxiv_2006_08037.hasFDerivAt_twoStepLookaheadPayoff_eq_integral_mcGrad`: exact
     unbiasedness of `mcTwoStepLookaheadGrad`.
   * `Papers.arxiv_2006_08037.integral_mcTwoStepLookaheadDeriv_eq` and
     `Papers.arxiv_2006_08037.estimatorBias_mcTwoStepLookaheadDeriv_eq_zero`: exact zero
     `ProbabilityTheory.estimatorBias` for `mcTwoStepLookaheadDeriv`.
   * `Papers.arxiv_2006_08037.memLp_two_reparamPathwiseDeriv_gaussianReal`,
     `Papers.arxiv_2006_08037.variance_mcTwoStepLookaheadDeriv_eq`, and
     `Papers.arxiv_2006_08037.meanSquaredError_mcTwoStepLookaheadDeriv_eq`: $L^2$ regularity,
     $1/M$ variance decay, and $1/M$ `ProbabilityTheory.meanSquaredError` convergence, together
     with canonical $M$-fold product Gaussian sample space instantiations.

## Main declarations

* `Papers.arxiv_2006_08037.mcTwoStepLookaheadGrad`,
  `Papers.arxiv_2006_08037.mcTwoStepLookaheadDeriv`,
  `Papers.arxiv_2006_08037.mcTwoStepLookaheadWithGrad`.
* `Papers.arxiv_2006_08037.integral_mcTwoStepLookaheadGrad_eq`,
  `Papers.arxiv_2006_08037.hasFDerivAt_twoStepLookaheadPayoff_eq_integral_mcGrad`.
* `Papers.arxiv_2006_08037.estimatorBias_mcTwoStepLookaheadDeriv_eq_zero`,
  `Papers.arxiv_2006_08037.variance_mcTwoStepLookaheadDeriv_eq`,
  `Papers.arxiv_2006_08037.meanSquaredError_mcTwoStepLookaheadDeriv_eq`.

## Source correspondence

* Section 2 (`neurips_2020.tex`): Eq. (12) Monte Carlo gradient average (`\label{e:2LEY_grad_MC}`)
  and Algorithm 2 (`\label{a:2LEY1}`).
* Section 3 (`neurips_2020.tex`): Theorem 3.1 (`\label{thm:grad_exp}`), unbiased gradient
  estimation.

## Formalization notes

* In `neurips_2020.tex` (Section 2, Eq. 12, `\label{e:2LEY_grad_MC}`), the Monte Carlo gradient
  sum writes $\frac{1}{M}\sum_{i=1}^M g^*(\mathbf{x}_{j+1}, T) \mid y_{j+1}^i$ omitting the
  gradient operator $\nabla$; `mcTwoStepLookaheadGrad` formalizes the corrected gradient average.
-/

public section

namespace Papers.arxiv_2006_08037

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

section MonteCarloGradient

/-- $M$-sample Monte Carlo Fréchet gradient estimator of `twoStepLookaheadPayoff`:
$$\widehat{\nabla \alpha}_{\mathrm{2LEY}, M}(\mathbf{x}_0) =
\frac{1}{M} \sum_{i=1}^M \mathrm{reparamPathwiseGrad}\bigl(\mathbf{x}_0,
\mathbf{x}_q^*(Z_i), Z_i\bigr).$$ -/
@[expose] noncomputable def mcTwoStepLookaheadGrad {E T Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (tNext T_hor : T) (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ : E) (xqStar : ℝ → E) (M : ℕ) (Z : Fin M → Ω → ℝ) (ω : Ω) : E →L[ℝ] ℝ :=
  (M : ℝ)⁻¹ • ∑ i : Fin M,
    reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar (Z i ω)) (Z i ω)

/-- Unfolding equation for `Papers.arxiv_2006_08037.mcTwoStepLookaheadGrad`. -/
lemma mcTwoStepLookaheadGrad_def {E T Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (tNext T_hor : T) (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ : E) (xqStar : ℝ → E) (M : ℕ) (Z : Fin M → Ω → ℝ) (ω : Ω) :
    mcTwoStepLookaheadGrad k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z ω =
      (M : ℝ)⁻¹ • ∑ i : Fin M,
        reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar (Z i ω)) (Z i ω) := rfl

/-- Evaluation equation for `Papers.arxiv_2006_08037.mcTwoStepLookaheadGrad`. -/
@[simp, grind =]
lemma mcTwoStepLookaheadGrad_apply {E T Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (tNext T_hor : T) (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ : E) (xqStar : ℝ → E) (M : ℕ) (Z : Fin M → Ω → ℝ) (ω : Ω) :
    mcTwoStepLookaheadGrad k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z ω =
      (M : ℝ)⁻¹ • ∑ i : Fin M,
        reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar (Z i ω)) (Z i ω) := rfl

/-- Scalar $M$-sample Monte Carlo derivative estimator of `twoStepLookaheadPayoff`:
$$\widehat{\alpha'}_{\mathrm{2LEY}, M}(x_0) =
\frac{1}{M} \sum_{i=1}^M \mathrm{reparamPathwiseDeriv}(x_0, x_q^*(Z_i), Z_i).$$ -/
@[expose] noncomputable def mcTwoStepLookaheadDeriv {T Ω : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ : ℝ) (xqStar : ℝ → ℝ) (M : ℕ) (Z : Fin M → Ω → ℝ) (ω : Ω) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M,
    reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar (Z i ω)) (Z i ω)

/-- Unfolding equation for `Papers.arxiv_2006_08037.mcTwoStepLookaheadDeriv`. -/
lemma mcTwoStepLookaheadDeriv_def {T Ω : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ : ℝ) (xqStar : ℝ → ℝ) (M : ℕ) (Z : Fin M → Ω → ℝ) (ω : Ω) :
    mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z ω =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar (Z i ω)) (Z i ω) := rfl

/-- Evaluation equation for `Papers.arxiv_2006_08037.mcTwoStepLookaheadDeriv`. -/
@[simp, grind =]
lemma mcTwoStepLookaheadDeriv_apply {T Ω : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ : ℝ) (xqStar : ℝ → ℝ) (M : ℕ) (Z : Fin M → Ω → ℝ) (ω : Ω) :
    mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z ω =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar (Z i ω)) (Z i ω) := rfl

/-- Joint Monte Carlo estimator returning both the estimated acquisition value
`mcTwoStepLookahead` and its estimated Fréchet gradient `mcTwoStepLookaheadGrad` from the same
standard normal sample draws $Z_1, \dots, Z_M \sim \mathcal{N}(0, 1)$. -/
@[expose] noncomputable def mcTwoStepLookaheadWithGrad {E T Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (Xset : Set E)
    (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ : E) (xqStar : ℝ → E) (M : ℕ) (Z : Fin M → Ω → ℝ) (ω : Ω) :
    ℝ × (E →L[ℝ] ℝ) :=
  (mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset x₀ M
      (fun i ω' ↦ gpPosteriorMean k noiseVar pts obs x₀ tNext +
        Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * Z i ω') ω,
   mcTwoStepLookaheadGrad k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z ω)

/-- Unfolding equation for `Papers.arxiv_2006_08037.mcTwoStepLookaheadWithGrad`. -/
lemma mcTwoStepLookaheadWithGrad_def {E T Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (Xset : Set E)
    (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ : E) (xqStar : ℝ → E) (M : ℕ) (Z : Fin M → Ω → ℝ) (ω : Ω) :
    mcTwoStepLookaheadWithGrad k noiseVar pts obs tNext T_hor Xset c' s2' x₀ xqStar M Z ω =
      (mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset x₀ M
          (fun i ω' ↦ gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * Z i ω') ω,
       mcTwoStepLookaheadGrad k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z ω) := rfl

/-- Exact expectation identity for `mcTwoStepLookaheadGrad`: whenever $M > 0$,
$Z_i \sim \mathcal{N}(0, 1)$, and the pathwise integrand is $\mathcal{N}(0, 1)$-integrable,
$$\mathbb{E}\bigl[\widehat{\nabla \alpha}_{\mathrm{2LEY}, M}(\mathbf{x}_0)\bigr] =
\int_{\mathbb{R}} \mathrm{reparamPathwiseGrad}(\mathbf{x}_0, \mathbf{x}_q^*(z), z)\,
\mathrm{d}\mathcal{N}(0, 1)(z).$$ -/
theorem integral_mcTwoStepLookaheadGrad_eq {E T Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (tNext T_hor : T) (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ : E) (xqStar : ℝ → E) {M : ℕ} (hM : 0 < M) {Z : Fin M → Ω → ℝ}
    (hZ_law : ∀ i : Fin M, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgrad_int : Integrable
      (fun z ↦ reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1)) :
    ∫ ω : Ω, mcTwoStepLookaheadGrad k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z ω ∂P =
      ∫ z : ℝ, reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1) := by
  let g : ℝ → E →L[ℝ] ℝ :=
    fun z ↦ reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
  have hterm_int : ∀ i : Fin M, Integrable (fun ω ↦ g (Z i ω)) P :=
    fun i ↦ (hZ_law i).integrable_fun_comp hgrad_int
  have hterm_eq : ∀ i : Fin M,
      ∫ ω, g (Z i ω) ∂P = ∫ z : ℝ, g z ∂(ProbabilityTheory.gaussianReal 0 1) := by
    intro i
    change P[g ∘ Z i] = _
    exact (hZ_law i).integral_comp hgrad_int.aestronglyMeasurable
  simp_rw [mcTwoStepLookaheadGrad_apply]
  rw [MeasureTheory.integral_smul,
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hterm_int i)]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← mul_smul, inv_mul_cancel₀ hM_ne, one_smul]

/-- Joint unbiasedness of the paired estimator `mcTwoStepLookaheadWithGrad` under
$\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_0, t_{\mathrm{next}}) > 0$ on a ball around $x_0$ and
the hypotheses of `hasFDerivAt_reparamTwoStepLookahead`: component `1` has expectation
`twoStepLookaheadPayoff ... x₀` and component `2` has expectation equal to
`HasFDerivAt` of `twoStepLookaheadPayoff` at $x_0$. -/
theorem integral_mcTwoStepLookaheadWithGrad_eq {E T Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set E}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hs_pos : ∀ x ∈ Metric.ball x₀ r, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : E × E ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : E → E → E →L[ℝ] ℝ}
    (hc' : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      HasFDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ∀ xq ∈ Xset, ContinuousAt (fun p : E × E ↦ c' p.1 p.2) (x₀, xq))
    {s2' : E → E →L[ℝ] ℝ}
    (hs2' : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousAt s2' x₀)
    {μ' : E → E →L[ℝ] ℝ}
    (hμ' : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousAt μ' x₀)
    {L : ℝ}
    (h_lip : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      LipschitzOnWith (Real.nnabs (L * |z|))
        (fun x ↦ reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x z)
        (Metric.ball x₀ r))
    (xqStar : ℝ → E)
    (hxq_uniq : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      xqStar z ∈ Xset ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq) Xset (xqStar z) ∧
        (∀ xq ∈ Xset,
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq =
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) (xqStar z) →
          xq = xqStar z))
    (hgrad_meas : AEStronglyMeasurable
      (fun z ↦ reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1))
    {M : ℕ} (hM : 0 < M) {Z : Fin M → Ω → ℝ}
    (hZ_law : ∀ i : Fin M,
      ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) P) :
    (∫ ω : Ω,
        (mcTwoStepLookaheadWithGrad k noiseVar pts obs tNext T_hor Xset c' s2' x₀ xqStar M Z
          ω).1 ∂P =
        twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x₀) ∧
    HasFDerivAt
      (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x)
      (∫ ω : Ω,
        (mcTwoStepLookaheadWithGrad k noiseVar pts obs tNext T_hor Xset c' s2' x₀ xqStar M Z
          ω).2 ∂P)
      x₀ := by
  have hs₀ : 0 ≤ gpObsVar k noiseVar pts x₀ tNext :=
    (hs_pos x₀ (Metric.mem_ball_self hr)).le
  set μ₀ := gpPosteriorMean k noiseVar pts obs x₀ tNext
  set s₂ := gpObsVar k noiseVar pts x₀ tNext
  let fAff : ℝ → ℝ := fun z ↦ μ₀ + Real.sqrt s₂ * z
  have hY_law : ∀ i : Fin M, ProbabilityTheory.HasLaw (fun ω ↦ fAff (Z i ω))
      (ProbabilityTheory.gaussianReal μ₀ (Real.toNNReal s₂)) P := by
    intro i
    have hmap : (ProbabilityTheory.gaussianReal 0 1).map fAff =
        ProbabilityTheory.gaussianReal μ₀ (Real.toNNReal s₂) := by
      dsimp [fAff]
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · ring
      · ext
        simp [Real.sq_sqrt hs₀, Real.coe_toNNReal s₂ hs₀]
    have hfAff_law : ProbabilityTheory.HasLaw fAff
        (ProbabilityTheory.gaussianReal μ₀ (Real.toNNReal s₂))
        (ProbabilityTheory.gaussianReal 0 1) := by
      rw [← hmap]
      exact ProbabilityTheory.hasLaw_map (by fun_prop)
    exact hfAff_law.fun_comp (hZ_law i)
  have hval := integral_mcTwoStepLookahead_eq noiseVar pts obs tNext T_hor hX_comp hk_left x₀
    hM hY_law
  have hrep := hasFDerivAt_reparamTwoStepLookahead hk noiseVar pts hK obs tNext T_hor hX_ne hX_comp
    hr hs_pos hk_left hk_right hk_joint hc' hc'_cont hs2' hs2'_cont hμ' hμ'_cont h_lip xqStar
    hxq_uniq hgrad_meas
  have hgrad := integral_mcTwoStepLookaheadGrad_eq k noiseVar pts tNext T_hor c' s2' x₀ xqStar
    hM hZ_law hrep.1
  dsimp only [fAff, μ₀, s₂] at hval
  refine ⟨?_, ?_⟩
  · simpa only [mcTwoStepLookaheadWithGrad_def] using hval
  · rw [← hgrad] at hrep
    simpa only [mcTwoStepLookaheadWithGrad_def] using hrep.2

/-- Exact expectation identity for the scalar Monte Carlo derivative estimator
`mcTwoStepLookaheadDeriv`. -/
theorem integral_mcTwoStepLookaheadDeriv_eq {T Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ : ℝ) (xqStar : ℝ → ℝ) {M : ℕ} (hM : 0 < M) {Z : Fin M → Ω → ℝ}
    (hZ_law : ∀ i : Fin M, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgrad_int : Integrable
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1)) :
    ∫ ω : Ω, mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z ω ∂P =
      ∫ z : ℝ, reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1) := by
  let g : ℝ → ℝ :=
    fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
  have hterm_int : ∀ i : Fin M, Integrable (fun ω ↦ g (Z i ω)) P :=
    fun i ↦ (hZ_law i).integrable_fun_comp hgrad_int
  have hterm_eq : ∀ i : Fin M,
      ∫ ω, g (Z i ω) ∂P = ∫ z : ℝ, g z ∂(ProbabilityTheory.gaussianReal 0 1) := by
    intro i
    change P[g ∘ Z i] = _
    exact (hZ_law i).integral_comp hgrad_int.aestronglyMeasurable
  simp_rw [mcTwoStepLookaheadDeriv_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hterm_int i)]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  dsimp only [g]
  field_simp

/-- Zero estimator bias (`ProbabilityTheory.estimatorBias = 0`) of `mcTwoStepLookaheadDeriv`
relative to any derivative $D$ satisfying `∫ z, reparamPathwiseDeriv ... ∂N(0, 1) = D`
(in particular $D = \frac{\mathrm{d}}{\mathrm{d}x}\alpha_{\mathrm{2LEY}}(x_0)$). -/
theorem estimatorBias_mcTwoStepLookaheadDeriv_eq_zero {T Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ : ℝ) (xqStar : ℝ → ℝ) {M : ℕ} (hM : 0 < M) {Z : Fin M → Ω → ℝ}
    (hZ_law : ∀ i : Fin M, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgrad_int : Integrable
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1))
    {D : ℝ}
    (hD : ∫ z : ℝ, reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1) = D) :
    ProbabilityTheory.estimatorBias
      (mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z) D P = 0 := by
  rw [ProbabilityTheory.estimatorBias_apply,
    integral_mcTwoStepLookaheadDeriv_eq k noiseVar pts tNext T_hor c' s2' x₀ xqStar hM hZ_law
      hgrad_int, hD, sub_self]

/-- Square-integrability ($L^2(\mathcal{N}(0, 1))$ membership) of the scalar pathwise integrand
`z ↦ reparamPathwiseDeriv ... (xqStar z) z` whenever $\mathcal{X}$ is compact, $c'(x_0, \cdot)$
and $k((\cdot, T), p)$ are continuous on $\mathcal{X}$, and $\mathbf{x}_q^*(z) \in \mathcal{X}$
a.s. -/
theorem memLp_two_reparamPathwiseDeriv_gaussianReal {T : Type*}
    {k : (ℝ × T) → (ℝ × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) {Xset : Set ℝ} (hX_comp : IsCompact Xset)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (c' : ℝ → ℝ → ℝ) {x₀ : ℝ} (hc'_cont : ContinuousOn (fun xq ↦ c' x₀ xq) Xset)
    (s2' : ℝ → ℝ) (xqStar : ℝ → ℝ)
    (hxq_mem : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1), xqStar z ∈ Xset)
    (hgrad_meas : AEStronglyMeasurable
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1)) :
    MemLp
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      2 (ProbabilityTheory.gaussianReal 0 1) := by
  let A : ℝ → ℝ := fun xq ↦
    (Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))⁻¹ * c' x₀ xq -
      (gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext) /
        (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ^ 3)) * s2' x₀
  have hcov_cont : Continuous (fun xq ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext)) := by
    have heq : (fun xq ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext)) =
        fun xq ↦ k (xq, T_hor) (x₀, tNext) -
          ∑ i : Fin n, k (xq, T_hor) (pts i) *
            ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x₀ tNext) i := by
      ext xq
      simp [gpPosteriorCov_apply, dotProduct, crossCovVec_apply]
    rw [heq]
    refine (hk_left (x₀, tNext)).sub ?_
    refine continuous_finsetSum Finset.univ fun i _ ↦ (hk_left (pts i)).mul continuous_const
  have hA_cont : ContinuousOn (fun xq ↦ |A xq|) Xset :=
    (((continuousOn_const.mul hc'_cont).sub
      (((hcov_cont.continuousOn.div_const _).mul continuousOn_const))).abs)
  have hX_ne : Xset.Nonempty := by
    obtain ⟨z, hz⟩ := hxq_mem.exists
    exact ⟨xqStar z, hz⟩
  obtain ⟨xqMax, hxqMax, hmax⟩ := hX_comp.exists_isMaxOn hX_ne hA_cont
  set B : ℝ := |A xqMax|
  have hid : MemLp (fun z : ℝ ↦ B * |z|) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)).norm).const_mul B
  refine hid.mono' hgrad_meas ?_
  filter_upwards [hxq_mem] with z hz
  have hle : |A (xqStar z)| ≤ B := hmax hz
  have hnorm : ‖reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z‖ =
      |z| * |A (xqStar z)| := by
    rw [reparamPathwiseDeriv_def, Real.norm_eq_abs, abs_mul]
  rw [hnorm]
  calc
    |z| * |A (xqStar z)| ≤ |z| * B := mul_le_mul_of_nonneg_left hle (abs_nonneg z)
    _ = B * |z| := by ring

/-- Exact $1/M$ variance decay of `mcTwoStepLookaheadDeriv` for $M > 0$ independent standard
normal draws $Z_i \sim \mathcal{N}(0, 1)$. -/
theorem variance_mcTwoStepLookaheadDeriv_eq {T Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ : ℝ) (xqStar : ℝ → ℝ) {M : ℕ} (hM : 0 < M) {Z : Fin M → Ω → ℝ}
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_law : ∀ i : Fin M, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgrad_memLp : MemLp
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      2 (ProbabilityTheory.gaussianReal 0 1)) :
    ProbabilityTheory.variance
        (mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z) P =
      (M : ℝ)⁻¹ * ProbabilityTheory.variance
        (fun z : ℝ ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
        (ProbabilityTheory.gaussianReal 0 1) := by
  let g : ℝ → ℝ :=
    fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
  have hfun : mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z =
      fun ω ↦ (M : ℝ)⁻¹ * (∑ i : Fin M, fun ω' ↦ g (Z i ω')) ω := by
    ext ω
    simp [mcTwoStepLookaheadDeriv_apply, g]
  rw [hfun, ProbabilityTheory.variance_const_mul]
  have hU_memLp : ∀ i ∈ (Finset.univ : Finset (Fin M)), MemLp (fun ω ↦ g (Z i ω)) 2 P :=
    fun i _ ↦ (hZ_law i).memLp_fun_comp hgrad_memLp
  have hU_indep : Set.Pairwise (↑(Finset.univ : Finset (Fin M)) : Set (Fin M))
      (fun i j ↦ (fun ω ↦ g (Z i ω)) ⟂ᵢ[P] (fun ω ↦ g (Z j ω))) := by
    intro i _ j _ hij
    exact (hZ_indep.comp₀ (fun _ ↦ g) (fun r ↦ (hZ_law r).aemeasurable) (fun r ↦ by
      rw [(hZ_law r).map_eq]
      exact hgrad_memLp.aestronglyMeasurable.aemeasurable)).indepFun hij
  rw [ProbabilityTheory.IndepFun.variance_sum hU_memLp hU_indep]
  have hterm_var : ∀ i : Fin M,
      ProbabilityTheory.variance (fun ω ↦ g (Z i ω)) P =
        ProbabilityTheory.variance g (ProbabilityTheory.gaussianReal 0 1) := by
    intro i
    change ProbabilityTheory.variance (g ∘ Z i) P = _
    rw [← ProbabilityTheory.variance_map _ (hZ_law i).aemeasurable, (hZ_law i).map_eq]
    rw [(hZ_law i).map_eq]
    exact hgrad_memLp.aestronglyMeasurable.aemeasurable
  simp_rw [hterm_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  dsimp only [g]
  field_simp

/-- Exact $1/M$ Mean Squared Error decay of `mcTwoStepLookaheadDeriv` relative to the true
derivative $D = \mathbb{E}_Z[\mathrm{reparamPathwiseDeriv}(x_0, x_q^*(Z), Z)]$. -/
theorem meanSquaredError_mcTwoStepLookaheadDeriv_eq {T Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ : ℝ) (xqStar : ℝ → ℝ) {M : ℕ} (hM : 0 < M) {Z : Fin M → Ω → ℝ}
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_law : ∀ i : Fin M, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgrad_memLp : MemLp
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      2 (ProbabilityTheory.gaussianReal 0 1))
    {D : ℝ}
    (hD : ∫ z : ℝ, reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1) = D) :
    ProbabilityTheory.meanSquaredError
        (mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z) D P =
      (M : ℝ)⁻¹ * ProbabilityTheory.variance
        (fun z : ℝ ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
        (ProbabilityTheory.gaussianReal 0 1) := by
  let g : ℝ → ℝ :=
    fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
  have hmem : MemLp
      (mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z) 2 P := by
    have hfun : mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M Z =
        fun ω ↦ (M : ℝ)⁻¹ • ∑ i : Fin M, (g (Z i ω)) := by
      ext ω
      simp [mcTwoStepLookaheadDeriv_apply, g]
    rw [hfun]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ (hZ_law i).memLp_fun_comp hgrad_memLp).const_smul
      (M : ℝ)⁻¹
  rw [ProbabilityTheory.meanSquaredError_eq_variance_add_estimatorBias_sq hmem D,
    estimatorBias_mcTwoStepLookaheadDeriv_eq_zero k noiseVar pts tNext T_hor c' s2' x₀ xqStar hM
      hZ_law (hgrad_memLp.integrable one_le_two) hD,
    sq, mul_zero, add_zero,
    variance_mcTwoStepLookaheadDeriv_eq k noiseVar pts tNext T_hor c' s2' x₀ xqStar hM hZ_indep
      hZ_law hgrad_memLp]

private lemma hasLaw_coord_canonicalStdGaussian (M : ℕ) (i : Fin M) :
    ProbabilityTheory.HasLaw (fun (ω : Fin M → ℝ) ↦ ω i)
      (ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1)) :=
  (MeasureTheory.measurePreserving_eval
    (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1) i).hasLaw

private lemma iIndepFun_coord_canonicalStdGaussian (M : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin M) (ω : Fin M → ℝ) ↦ ω i)
      (Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1)) :=
  ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)

/-- Canonical $M$-fold product standard Gaussian unbiasedness of `mcTwoStepLookaheadGrad`. -/
theorem integral_mcTwoStepLookaheadGrad_canonicalStdGaussian {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (tNext T_hor : T) (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ : E) (xqStar : ℝ → E) {M : ℕ} (hM : 0 < M)
    (hgrad_int : Integrable
      (fun z ↦ reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1)) :
    ∫ ω : Fin M → ℝ,
      mcTwoStepLookaheadGrad k noiseVar pts tNext T_hor c' s2' x₀ xqStar M (fun i ω' ↦ ω' i) ω
      ∂(Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1)) =
      ∫ z : ℝ, reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1) :=
  integral_mcTwoStepLookaheadGrad_eq k noiseVar pts tNext T_hor c' s2' x₀ xqStar hM
    (hasLaw_coord_canonicalStdGaussian M) hgrad_int

/-- Canonical $M$-fold product standard Gaussian $1/M$ MSE decay of `mcTwoStepLookaheadDeriv`. -/
theorem meanSquaredError_mcTwoStepLookaheadDeriv_canonicalStdGaussian {T : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ : ℝ) (xqStar : ℝ → ℝ) {M : ℕ} (hM : 0 < M)
    (hgrad_memLp : MemLp
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      2 (ProbabilityTheory.gaussianReal 0 1))
    {D : ℝ}
    (hD : ∫ z : ℝ, reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1) = D) :
    ProbabilityTheory.meanSquaredError
        (mcTwoStepLookaheadDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar M
          (fun i ω' ↦ ω' i))
        D (Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1)) =
      (M : ℝ)⁻¹ * ProbabilityTheory.variance
        (fun z : ℝ ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
        (ProbabilityTheory.gaussianReal 0 1) :=
  meanSquaredError_mcTwoStepLookaheadDeriv_eq k noiseVar pts tNext T_hor c' s2' x₀ xqStar hM
    (iIndepFun_coord_canonicalStdGaussian M) (hasLaw_coord_canonicalStdGaussian M) hgrad_memLp hD

end MonteCarloGradient

end Papers.arxiv_2006_08037
