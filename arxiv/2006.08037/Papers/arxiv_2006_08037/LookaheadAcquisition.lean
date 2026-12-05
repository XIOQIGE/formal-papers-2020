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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2006_08037.AcquisitionBenchmarks
public import Papers.arxiv_2006_08037.GaussianProcess

import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Two-Step and Multi-Step Lookahead Expected Payoff Acquisition Function

This module formalizes the recursive two-step lookahead expected payoff (`r2LEY`) acquisition
function, its multi-step dynamic programming foundation, and its Monte Carlo estimator from
Renganathan, Larson, and Wild (*Recursive Two-Step Lookahead Expected Payoff for Time-Dependent
Bayesian Optimization*, `arXiv:2006.08037v1`, Section 2):

1. **One-step acquisition and final-stage horizon decision**:
   * `Papers.arxiv_2006_08037.oneStepAcquisition`: general Gaussian-posterior expectation
     $\alpha(\mathbf{x}, t_{n+1}) = \int I(y)\,\mathrm{d}\mathcal{N}(\mu, \sigma^2)(y)$,
     recovering `maxExpectedImprovement` for $I(y) = \max(0, y - \xi)$ and reducing to $\mu$ for
     $I(y) = y$.
   * `Papers.arxiv_2006_08037.continuous_gpPosteriorMean` and
     `Papers.arxiv_2006_08037.exists_isMaxOn_gpPosteriorMean`: existence of a global maximizer
     $\mathbf{x}_q^* \in \mathcal{X}$ of $\mu_n(\mathbf{x}_q, T)$ over any nonempty compact
     action set $\mathcal{X}$.
2. **Augmented horizon payoff and two-step lookahead acquisition (`r2LEY`)**:
   * `Papers.arxiv_2006_08037.augmentedHorizonMean`: updated horizon posterior mean
     $\mu_{j+1}(\mathbf{x}_q, T \mid (\mathbf{x}_{j+1}, t_{j+1}), y_{j+1})$.
   * `Papers.arxiv_2006_08037.optimalHorizonPayoff`: optimal horizon payoff functional
     $g^*(\mathbf{x}_{j+1}, T, y_{j+1}) = \sup_{\mathbf{x}_q \in \mathcal{X}}
     \mu_{j+1}(\mathbf{x}_q, T \mid y_{j+1})$.
   * `Papers.arxiv_2006_08037.lipschitzWith_optimalHorizonPayoff_obs`,
     `Papers.arxiv_2006_08037.continuous_optimalHorizonPayoff_obs`,
     `Papers.arxiv_2006_08037.integrable_optimalHorizonPayoff_gaussianReal`, and
     `Papers.arxiv_2006_08037.memLp_two_optimalHorizonPayoff_gaussianReal`: Lipschitz continuity,
     integrability, and $L^2$ membership of $y_{j+1} \mapsto g^*(\mathbf{x}_{j+1}, T, y_{j+1})$
     under any real Gaussian law.
   * `Papers.arxiv_2006_08037.twoStepLookaheadPayoff`: the `r2LEY` acquisition function
     $\alpha_{\mathrm{2LEY}}(\mathbf{x}_{j+1}) = \mathbb{E}_j[g^*(\mathbf{x}_{j+1}, T, Y_{j+1})]$,
     together with its standard normal reparameterization
     (`twoStepLookaheadPayoff_eq_standardGaussian`) and Gaussian density integral representation
     (`twoStepLookaheadPayoff_eq_integral_gaussianPDFReal`).
3. **Bayesian tower identity, value-of-information inequality, and zero-correlation collapse**:
   * `Papers.arxiv_2006_08037.integral_augmentedHorizonMean_gaussianReal`: exact tower identity
     $\mathbb{E}_j[\mu_{j+1}(\mathbf{x}_q, T \mid Y_{j+1})] = \mu_j(\mathbf{x}_q, T)$.
   * `Papers.arxiv_2006_08037.sSup_gpPosteriorMean_le_twoStepLookaheadPayoff`:
     value-of-information bound $\sup_{\mathbf{x}_q \in \mathcal{X}} \mu_j(\mathbf{x}_q, T) \le
     \alpha_{\mathrm{2LEY}}(\mathbf{x}_{j+1})$.
   * `Papers.arxiv_2006_08037.twoStepLookaheadPayoff_eq_of_zero_cov`: exact collapse of the
     lookahead information bonus when posterior cross-covariance with the horizon vanishes.
4. **General $m$-step lookahead dynamic programming recursion**:
   * `Papers.arxiv_2006_08037.multiStepLookaheadValue` and
     `Papers.arxiv_2006_08037.multiStepLookaheadQ`: recursive action-value and state-value
     functions for $m \ge 1$ steps remaining, recovering one-step posterior mean (`m = 1`),
     `twoStepLookaheadPayoff` (`m = 2`), and the three-step action-marginalized integral (`m = 3`).
5. **Monte Carlo estimator**:
   * `Papers.arxiv_2006_08037.mcTwoStepLookahead`: $M$-sample Monte Carlo estimator
     $\widehat{\alpha}_{\mathrm{2LEY}, M}(\mathbf{x}_{j+1})$, with exact unbiasedness
     (`integral_mcTwoStepLookahead_eq`), $1/M$ variance decay (`variance_mcTwoStepLookahead_eq`),
     and probability measure verification on the canonical product Gaussian sample space
     (`isProbabilityMeasure_canonicalMCSampleSpace`).

## Main declarations

* `Papers.arxiv_2006_08037.oneStepAcquisition`,
  `Papers.arxiv_2006_08037.exists_isMaxOn_gpPosteriorMean`.
* `Papers.arxiv_2006_08037.augmentedHorizonMean`,
  `Papers.arxiv_2006_08037.optimalHorizonPayoff`,
  `Papers.arxiv_2006_08037.lipschitzWith_optimalHorizonPayoff_obs`,
  `Papers.arxiv_2006_08037.twoStepLookaheadPayoff`.
* `Papers.arxiv_2006_08037.integral_augmentedHorizonMean_gaussianReal`,
  `Papers.arxiv_2006_08037.sSup_gpPosteriorMean_le_twoStepLookaheadPayoff`,
  `Papers.arxiv_2006_08037.twoStepLookaheadPayoff_eq_of_zero_cov`.
* `Papers.arxiv_2006_08037.multiStepLookaheadValue`,
  `Papers.arxiv_2006_08037.multiStepLookaheadQ`.
* `Papers.arxiv_2006_08037.mcTwoStepLookahead`,
  `Papers.arxiv_2006_08037.integral_mcTwoStepLookahead_eq`,
  `Papers.arxiv_2006_08037.variance_mcTwoStepLookahead_eq`.

## Source correspondence

* Section 2 (`neurips_2020.tex`): one-step acquisition, final-stage horizon optimization,
  three-step and $m$-step lookahead dynamic programming recursion, two-step lookahead payoff
  `r2LEY`, and its Monte Carlo estimator (Algorithm 2).

## Formalization notes

None in the definitions and mathematical properties formalized in this module; all statements are
proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2006_08037

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

/-! ### One-step acquisition and final-stage horizon decision -/

section OneStepAcquisition

/-- One-step Gaussian posterior acquisition functional
$\alpha(\mu, \sigma) = \int_{\mathbb{R}} I(y)\,\mathrm{d}\mathcal{N}(\mu, \sigma^2)(y)$. -/
noncomputable def oneStepAcquisition (I : ℝ → ℝ) (μ σ : ℝ) : ℝ :=
  ∫ y : ℝ, I y ∂(ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2)))

/-- Unfolding equation for `Papers.arxiv_2006_08037.oneStepAcquisition`. -/
lemma oneStepAcquisition_def (I : ℝ → ℝ) (μ σ : ℝ) :
    oneStepAcquisition I μ σ =
      ∫ y : ℝ, I y ∂(ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))) := rfl

/-- At zero standard deviation $\sigma = 0$, `oneStepAcquisition` evaluates to $I(\mu)$. -/
@[simp, grind =]
theorem oneStepAcquisition_zero (I : ℝ → ℝ) (μ : ℝ) :
    oneStepAcquisition I μ 0 = I μ := by
  simp [oneStepAcquisition_def]

/-- For the improvement integrand $I(y) = \max(0, y - \xi)$ and $\sigma \ge 0$,
`oneStepAcquisition` recovers `maxExpectedImprovement`. -/
theorem oneStepAcquisition_expectedImprovement (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (ξ : ℝ) :
    oneStepAcquisition (fun y ↦ max 0 (y - ξ)) μ σ = maxExpectedImprovement μ σ ξ :=
  (maxExpectedImprovement_eq_integral_gaussianReal μ hσ ξ).symm

/-- For the identity integrand $I(y) = y$, `oneStepAcquisition` equals the predictive mean $\mu$. -/
@[simp, grind =]
theorem oneStepAcquisition_id (μ σ : ℝ) :
    oneStepAcquisition id μ σ = μ := by
  rw [oneStepAcquisition_def]
  exact ProbabilityTheory.integral_id_gaussianReal

private lemma continuous_finsetSum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the horizon GP posterior mean $\mathbf{x}_q \mapsto \mu_n(\mathbf{x}_q, T)$
when $k((\cdot, T), p)$ is continuous for every $p$. -/
theorem continuous_gpPosteriorMean {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (T_hor : T)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p))
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ) :
    Continuous (fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) := by
  have hfun : (fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) =
      fun xq ↦ ∑ i : Fin n, obs i *
        ∑ j : Fin n, (noisyCovMatrix k noiseVar pts)⁻¹ i j * k (xq, T_hor) (pts j) := by
    ext xq
    simp [gpPosteriorMean_apply, dotProduct, Matrix.mulVec, crossCovVec_apply]
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  exact continuous_const.mul (hk_cont (pts j))

/-- Existence of a global maximizer $\mathbf{x}_q^* \in \mathcal{X}$ for the horizon GP
posterior mean $\mu_n(\mathbf{x}_q, T)$ over any nonempty compact set $\mathcal{X}$. -/
theorem exists_isMaxOn_gpPosteriorMean {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (T_hor : T) {Xset : Set X} (hX_ne : Xset.Nonempty)
    (hX_comp : IsCompact Xset) (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) :
    ∃ xqStar ∈ Xset,
      IsMaxOn (fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) Xset xqStar :=
  hX_comp.exists_isMaxOn hX_ne
    (continuous_gpPosteriorMean T_hor hk_cont noiseVar pts obs).continuousOn

end OneStepAcquisition

/-! ### Augmented horizon payoff and two-step lookahead acquisition -/

section TwoStepLookahead

/-- Augmented horizon GP posterior mean
$\mu_{n+1}(\mathbf{x}_q, T \mid (\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}),
y_{\mathrm{next}})$. -/
noncomputable def augmentedHorizonMean {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (xNext : X) (yNext : ℝ) (xq : X) : ℝ :=
  gpPosteriorMean k noiseVar (Fin.snoc pts (xNext, tNext)) (Fin.snoc obs yNext) xq T_hor

/-- Unfolding equation for `Papers.arxiv_2006_08037.augmentedHorizonMean`. -/
lemma augmentedHorizonMean_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (xNext : X) (yNext : ℝ) (xq : X) :
    augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq =
      gpPosteriorMean k noiseVar (Fin.snoc pts (xNext, tNext)) (Fin.snoc obs yNext)
        xq T_hor := rfl

/-- Evaluation equation for `Papers.arxiv_2006_08037.augmentedHorizonMean`. -/
@[simp, grind =]
lemma augmentedHorizonMean_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (xNext : X) (yNext : ℝ) (xq : X) :
    augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq =
      gpPosteriorMean k noiseVar (Fin.snoc pts (xNext, tNext)) (Fin.snoc obs yNext)
        xq T_hor := rfl

/-- Optimal horizon payoff functional
$g^*(\mathbf{x}_{\mathrm{next}}, T, y_{\mathrm{next}}) =
\sup_{\mathbf{x}_q \in \mathcal{X}}
\mu_{n+1}(\mathbf{x}_q, T \mid (\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}),
y_{\mathrm{next}})$. -/
noncomputable def optimalHorizonPayoff {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (xNext : X) (yNext : ℝ) : ℝ :=
  sSup ((fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq) '' Xset)

/-- Unfolding equation for `Papers.arxiv_2006_08037.optimalHorizonPayoff`. -/
lemma optimalHorizonPayoff_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (xNext : X) (yNext : ℝ) :
    optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext yNext =
      sSup ((fun xq ↦
        augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq) '' Xset) := rfl

/-- Continuity of $\mathbf{x}_q \mapsto \mu_{n+1}(\mathbf{x}_q, T \mid y_{\mathrm{next}})$ for
fixed candidate $(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}})$ and simulated observation
$y_{\mathrm{next}}$. -/
theorem continuous_augmentedHorizonMean {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X) (yNext : ℝ) :
    Continuous (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq) :=
  continuous_gpPosteriorMean T_hor hk_cont noiseVar
    (Fin.snoc pts (xNext, tNext)) (Fin.snoc obs yNext)

/-- Existence of a global maximizer $\mathbf{x}_q^* \in \mathcal{X}$ for the augmented horizon
posterior mean over any nonempty compact set $\mathcal{X}$. -/
theorem exists_isMaxOn_augmentedHorizonMean {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_ne : Xset.Nonempty)
    (hX_comp : IsCompact Xset) (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p))
    (xNext : X) (yNext : ℝ) :
    ∃ xqStar ∈ Xset,
      IsMaxOn (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq)
        Xset xqStar :=
  exists_isMaxOn_gpPosteriorMean noiseVar (Fin.snoc pts (xNext, tNext))
    (Fin.snoc obs yNext) T_hor hX_ne hX_comp hk_cont

/-- Equality between `optimalHorizonPayoff` and the augmented horizon posterior mean evaluated at
any global maximizer $\mathbf{x}_q^* \in \mathcal{X}$. -/
theorem optimalHorizonPayoff_eq_max {X T : Type*}
    (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (Xset : Set X) (xNext : X) (yNext : ℝ)
    {xqStar : X} (hxq_mem : xqStar ∈ Xset)
    (hxq_max : IsMaxOn
      (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq)
      Xset xqStar) :
    optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext yNext =
      augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xqStar :=
  (hxq_max.isLUB hxq_mem).csSup_eq ⟨_, Set.mem_image_of_mem _ hxq_mem⟩

/-- Pointwise upper bound $\mu_{n+1}(\mathbf{x}_q, T \mid y_{\mathrm{next}}) \le
g^*(\mathbf{x}_{\mathrm{next}}, T, y_{\mathrm{next}})$ for every $\mathbf{x}_q \in \mathcal{X}$
when $\mathcal{X}$ is compact and $k((\cdot, T), p)$ is continuous. -/
theorem augmentedHorizonMean_le_optimalHorizonPayoff {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X) (yNext : ℝ)
    {xq : X} (hxq : xq ∈ Xset) :
    augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq ≤
      optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext yNext := by
  have hcont := continuous_augmentedHorizonMean noiseVar pts obs tNext T_hor hk_cont xNext yNext
  exact le_csSup (hX_comp.image hcont).bddAbove ⟨xq, hxq, rfl⟩

private lemma continuous_gpPosteriorCov_left {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (T_hor : T)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p))
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (p : X × T) :
    Continuous (fun xq ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) p) := by
  have hfun : (fun xq ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) p) =
      fun xq ↦ k (xq, T_hor) p -
        ∑ i : Fin n, k (xq, T_hor) (pts i) *
          ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts p.1 p.2) i := by
    ext xq
    simp [gpPosteriorCov_apply, dotProduct, crossCovVec_apply]
  rw [hfun]
  refine (hk_cont p).sub (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (hk_cont (pts i)).mul continuous_const

private lemma lipschitzWith_sSup_image_of_affine {X : Type*} [TopologicalSpace X]
    {Xset : Set X} (hX_comp : IsCompact Xset)
    {f : ℝ → X → ℝ} (hf_cont : ∀ y, Continuous (f y))
    {w : X → ℝ} (hw_cont : Continuous w)
    (haff : ∀ y₁ y₂ x, f y₁ x - f y₂ x = w x * (y₁ - y₂)) :
    LipschitzWith (Real.toNNReal (sSup ((fun x ↦ |w x|) '' Xset)))
      (fun y ↦ sSup ((fun x ↦ f y x) '' Xset)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [Real.dist_eq, Real.dist_eq]
  rcases Set.eq_empty_or_nonempty Xset with rfl | hX_ne
  · simp
  · set L : ℝ≥0 := Real.toNNReal (sSup ((fun x ↦ |w x|) '' Xset))
    have hS_bdd : BddAbove ((fun x ↦ |w x|) '' Xset) := (hX_comp.image hw_cont.abs).bddAbove
    obtain ⟨x₀, hx₀⟩ := hX_ne
    have hS_nonneg : 0 ≤ sSup ((fun x ↦ |w x|) '' Xset) :=
      (abs_nonneg (w x₀)).trans (le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩)
    have hL_coe : (L : ℝ) = sSup ((fun x ↦ |w x|) '' Xset) :=
      Real.coe_toNNReal _ hS_nonneg
    have hw_le : ∀ x ∈ Xset, |w x| ≤ (L : ℝ) := fun x hx ↦ by
      rw [hL_coe]
      exact le_csSup hS_bdd ⟨x, hx, rfl⟩
    have hstep : ∀ a b : ℝ,
        sSup ((fun x ↦ f a x) '' Xset) - sSup ((fun x ↦ f b x) '' Xset) ≤
          (L : ℝ) * |a - b| := by
      intro a b
      have hsup_le : sSup ((fun x ↦ f a x) '' Xset) ≤
          sSup ((fun x ↦ f b x) '' Xset) + (L : ℝ) * |a - b| := by
        refine csSup_le ⟨_, Set.mem_image_of_mem _ hx₀⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        have hfb_le : f b x ≤ sSup ((fun x ↦ f b x) '' Xset) :=
          le_csSup (hX_comp.image (hf_cont b)).bddAbove ⟨x, hx, rfl⟩
        have hdiff_le : f a x - f b x ≤ (L : ℝ) * |a - b| := by
          rw [haff a b x]
          calc
            w x * (a - b) ≤ |w x * (a - b)| := le_abs_self _
            _ = |w x| * |a - b| := abs_mul _ _
            _ ≤ (L : ℝ) * |a - b| := mul_le_mul_of_nonneg_right (hw_le x hx) (abs_nonneg _)
        linarith
      linarith
    refine abs_sub_le_iff.mpr ⟨hstep y₁ y₂, ?_⟩
    simpa [abs_sub_comm] using hstep y₂ y₁

/-- Global Lipschitz continuity of $y_{\mathrm{next}} \mapsto
g^*(\mathbf{x}_{\mathrm{next}}, T, y_{\mathrm{next}})$ with Lipschitz constant equal to the
supremum over $\mathcal{X}$ of the Kalman gain slope
$|\mathrm{cov}_n((\mathbf{x}_q, T), (\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}})) /
\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}})|$. -/
theorem lipschitzWith_optimalHorizonPayoff_obs {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {tNext T_hor : T} {xNext : X}
    (hs : 0 < gpObsVar k noiseVar pts xNext tNext)
    {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) :
    LipschitzWith
      (Real.toNNReal (sSup ((fun xq ↦
        |gpPosteriorCov k noiseVar pts (xq, T_hor) (xNext, tNext) /
          gpObsVar k noiseVar pts xNext tNext|) '' Xset)))
      (fun yNext ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext yNext) := by
  let w : X → ℝ := fun xq ↦
    gpPosteriorCov k noiseVar pts (xq, T_hor) (xNext, tNext) /
      gpObsVar k noiseVar pts xNext tNext
  have hw_cont : Continuous w :=
    (continuous_gpPosteriorCov_left T_hor hk_cont noiseVar pts (xNext, tNext)).div_const _
  have hf_cont : ∀ yNext, Continuous
      (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq) :=
    continuous_augmentedHorizonMean noiseVar pts obs tNext T_hor hk_cont xNext
  have haff : ∀ y₁ y₂ xq,
      augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y₁ xq -
        augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y₂ xq =
        w xq * (y₁ - y₂) := by
    intro y₁ y₂ xq
    rw [augmentedHorizonMean_def, augmentedHorizonMean_def,
      gpPosteriorMean_snoc_affine hk hK obs hs xq T_hor y₁,
      gpPosteriorMean_snoc_affine hk hK obs hs xq T_hor y₂]
    dsimp only [w]
    ring
  exact lipschitzWith_sSup_image_of_affine hX_comp hf_cont hw_cont haff

private lemma exists_lipschitzWith_optimalHorizonPayoff_obs {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun yNext ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext yNext) := by
  let pts' : Fin (n + 1) → X × T := Fin.snoc pts (xNext, tNext)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (noisyCovMatrix k noiseVar pts')⁻¹
  let w₀ : X → ℝ := fun xq ↦
    ∑ j : Fin (n + 1), M (Fin.last n) j * k (xq, T_hor) (pts' j)
  have hw₀_cont : Continuous w₀ :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hk_cont _)
  have hf_cont : ∀ yNext, Continuous
      (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext yNext xq) :=
    continuous_augmentedHorizonMean noiseVar pts obs tNext T_hor hk_cont xNext
  have haff : ∀ y₁ y₂ xq,
      augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y₁ xq -
        augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y₂ xq =
        w₀ xq * (y₁ - y₂) := by
    intro y₁ y₂ xq
    have hexpand : ∀ y : ℝ,
        augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y xq =
          (∑ i : Fin n, obs i *
            ∑ j : Fin (n + 1), M (Fin.castSucc i) j * k (xq, T_hor) (pts' j)) +
          w₀ xq * y := by
      intro y
      rw [augmentedHorizonMean_def, gpPosteriorMean_apply, dotProduct, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.mulVec, dotProduct, crossCovVec_apply,
        pts', M, w₀]
      ring
    rw [hexpand y₁, hexpand y₂]
    ring
  exact ⟨_, lipschitzWith_sSup_image_of_affine hX_comp hf_cont hw₀_cont haff⟩

/-- Continuity of $y_{\mathrm{next}} \mapsto g^*(\mathbf{x}_{\mathrm{next}}, T, y_{\mathrm{next}})$
whenever $\mathcal{X}$ is compact and $k((\cdot, T), p)$ is continuous for every $p$. -/
theorem continuous_optimalHorizonPayoff_obs {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X) :
    Continuous
      (fun yNext ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext yNext) := by
  obtain ⟨_, hL⟩ :=
    exists_lipschitzWith_optimalHorizonPayoff_obs noiseVar pts obs tNext T_hor hX_comp hk_cont xNext
  exact hL.continuous

private lemma memLp_gaussianReal_of_lipschitzWith {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith L f) (p : ℝ≥0∞) (hp : p ≠ ∞) (μ : ℝ) (v : ℝ≥0) :
    MemLp f p (ProbabilityTheory.gaussianReal μ v) := by
  have hconst : MemLp (fun _ : ℝ ↦ |f 0|) p (ProbabilityTheory.gaussianReal μ v) :=
    memLp_const |f 0|
  have hid : MemLp ((L : ℝ) • fun y : ℝ ↦ |y|) p (ProbabilityTheory.gaussianReal μ v) :=
    ((ProbabilityTheory.memLp_id_gaussianReal' p hp).norm).const_smul (L : ℝ)
  refine (hconst.add hid).mono' hf.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hdist : |f y - f 0| ≤ (L : ℝ) * |y| := by
    simpa [Real.dist_eq, sub_zero] using hf.dist_le_mul y 0
  calc
    ‖f y‖ = |f y| := Real.norm_eq_abs _
    _ = |(f y - f 0) + f 0| := by ring_nf
    _ ≤ |f y - f 0| + |f 0| := abs_add_le _ _
    _ ≤ (L : ℝ) * |y| + |f 0| := add_le_add_left hdist _
    _ = |f 0| + ((L : ℝ) • fun y : ℝ ↦ |y|) y := by simp [smul_eq_mul, add_comm]

/-- Membership of $y_{\mathrm{next}} \mapsto g^*(\mathbf{x}_{\mathrm{next}}, T, y_{\mathrm{next}})$
in $L^2(\mathcal{N}(\mu, v))$ for every real Gaussian measure $\mathcal{N}(\mu, v)$. -/
theorem memLp_two_optimalHorizonPayoff_gaussianReal {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X)
    (μ : ℝ) (v : ℝ≥0) :
    MemLp (fun yNext ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext yNext)
      2 (ProbabilityTheory.gaussianReal μ v) := by
  obtain ⟨_, hL⟩ :=
    exists_lipschitzWith_optimalHorizonPayoff_obs noiseVar pts obs tNext T_hor hX_comp hk_cont xNext
  exact memLp_gaussianReal_of_lipschitzWith hL 2 ENNReal.ofNat_ne_top μ v

/-- Integrability of
$y_{\mathrm{next}} \mapsto g^*(\mathbf{x}_{\mathrm{next}}, T, y_{\mathrm{next}})$
against every real Gaussian measure $\mathcal{N}(\mu, v)$. -/
theorem integrable_optimalHorizonPayoff_gaussianReal {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X)
    (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun yNext ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext yNext)
      (ProbabilityTheory.gaussianReal μ v) :=
  (memLp_two_optimalHorizonPayoff_gaussianReal
    noiseVar pts obs tNext T_hor hX_comp hk_cont xNext μ v).integrable one_le_two

/-- Recursive two-step lookahead expected payoff (`r2LEY`) acquisition function:
$$\alpha_{\mathrm{2LEY}}(\mathbf{x}_{\mathrm{next}}) =
\int_{\mathbb{R}} g^*(\mathbf{x}_{\mathrm{next}}, T, y)\,
\mathrm{d}\mathcal{N}\bigl(\mu_n(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}),\,
\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}})\bigr)(y).$$ -/
noncomputable def twoStepLookaheadPayoff {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (xNext : X) : ℝ :=
  ∫ y : ℝ, optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext y
    ∂(ProbabilityTheory.gaussianReal
      (gpPosteriorMean k noiseVar pts obs xNext tNext)
      (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext)))

/-- Unfolding equation for `Papers.arxiv_2006_08037.twoStepLookaheadPayoff`. -/
lemma twoStepLookaheadPayoff_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (xNext : X) :
    twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset xNext =
      ∫ y : ℝ, optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext y
        ∂(ProbabilityTheory.gaussianReal
          (gpPosteriorMean k noiseVar pts obs xNext tNext)
          (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext))) := rfl

/-- Standard normal reparameterization of `twoStepLookaheadPayoff` when
$\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}) \ge 0$:
$$\alpha_{\mathrm{2LEY}}(\mathbf{x}_{\mathrm{next}}) =
\int_{\mathbb{R}} g^*\bigl(\mathbf{x}_{\mathrm{next}}, T,\,
\mu_n(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}) +
\sqrt{\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}})}\, z\bigr)\,
\mathrm{d}\mathcal{N}(0, 1)(z).$$ -/
theorem twoStepLookaheadPayoff_eq_standardGaussian {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (Xset : Set X) (xNext : X)
    (hs : 0 ≤ gpObsVar k noiseVar pts xNext tNext)
    (hX_comp : IsCompact Xset) (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) :
    twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset xNext =
      ∫ z : ℝ, optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext
        (gpPosteriorMean k noiseVar pts obs xNext tNext +
          Real.sqrt (gpObsVar k noiseVar pts xNext tNext) * z)
        ∂(ProbabilityTheory.gaussianReal 0 1) := by
  set μ_j := gpPosteriorMean k noiseVar pts obs xNext tNext
  set s2 := gpObsVar k noiseVar pts xNext tNext
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ μ_j + Real.sqrt s2 * z) =
      ProbabilityTheory.gaussianReal μ_j (Real.toNNReal s2) := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext
      simp [Real.sq_sqrt hs, Real.coe_toNNReal s2 hs]
  have hcont := continuous_optimalHorizonPayoff_obs
    noiseVar pts obs tNext T_hor hX_comp hk_cont xNext
  rw [twoStepLookaheadPayoff_def, ← hmap,
    MeasureTheory.integral_map (by fun_prop) hcont.aestronglyMeasurable]

/-- Lebesgue density integral representation of `twoStepLookaheadPayoff` when
$\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}) > 0$. -/
theorem twoStepLookaheadPayoff_eq_integral_gaussianPDFReal {X T : Type*}
    (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (Xset : Set X) (xNext : X)
    (hs : 0 < gpObsVar k noiseVar pts xNext tNext) :
    twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset xNext =
      ∫ y : ℝ, optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext y *
        ProbabilityTheory.gaussianPDFReal
          (gpPosteriorMean k noiseVar pts obs xNext tNext)
          (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext)) y := by
  have hv : Real.toNNReal (gpObsVar k noiseVar pts xNext tNext) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr hs)
  rw [twoStepLookaheadPayoff_def, ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  simp_rw [smul_eq_mul, mul_comm]

end TwoStepLookahead

/-! ### Bayesian tower identity, value of information, and zero-correlation collapse -/

section ValueOfInformation

private lemma integrable_augmentedHorizonMean_gaussianReal {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {tNext T_hor : T} {xNext : X}
    (hs : 0 < gpObsVar k noiseVar pts xNext tNext) (xq : X) :
    Integrable (fun y : ℝ ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y xq)
      (ProbabilityTheory.gaussianReal
        (gpPosteriorMean k noiseVar pts obs xNext tNext)
        (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext))) := by
  set P := ProbabilityTheory.gaussianReal
    (gpPosteriorMean k noiseVar pts obs xNext tNext)
    (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext))
  have hfun : (fun y : ℝ ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y xq) =
      fun y : ℝ ↦ gpPosteriorMean k noiseVar pts obs xq T_hor +
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (xNext, tNext) /
          gpObsVar k noiseVar pts xNext tNext) *
          (y - gpPosteriorMean k noiseVar pts obs xNext tNext) := by
    ext y
    exact gpPosteriorMean_snoc_eq hk hK obs hs xq T_hor y
  rw [hfun]
  have hint_id : Integrable (fun y : ℝ ↦ y) P :=
    (ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  exact (integrable_const _).add ((hint_id.sub (integrable_const _)).const_mul _)

/-- Bayesian tower identity for the updated horizon GP posterior mean:
$$\mathbb{E}_{Y \sim \mathcal{N}(\mu_n(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}),\,
\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}))}
\bigl[\mu_{n+1}(\mathbf{x}_q, T \mid (\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}), Y)\bigr]
= \mu_n(\mathbf{x}_q, T).$$ -/
theorem integral_augmentedHorizonMean_gaussianReal {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {tNext T_hor : T} {xNext : X}
    (hs : 0 < gpObsVar k noiseVar pts xNext tNext) (xq : X) :
    ∫ y : ℝ, augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y xq
      ∂(ProbabilityTheory.gaussianReal
        (gpPosteriorMean k noiseVar pts obs xNext tNext)
        (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext))) =
      gpPosteriorMean k noiseVar pts obs xq T_hor := by
  set P := ProbabilityTheory.gaussianReal
    (gpPosteriorMean k noiseVar pts obs xNext tNext)
    (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext))
  set μ_q := gpPosteriorMean k noiseVar pts obs xq T_hor
  set μ_next := gpPosteriorMean k noiseVar pts obs xNext tNext
  set w := gpPosteriorCov k noiseVar pts (xq, T_hor) (xNext, tNext) /
    gpObsVar k noiseVar pts xNext tNext
  have hfun : (fun y : ℝ ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext y xq) =
      fun y : ℝ ↦ μ_q + w * (y - μ_next) := by
    ext y
    exact gpPosteriorMean_snoc_eq hk hK obs hs xq T_hor y
  have hint_id : Integrable (fun y : ℝ ↦ y) P :=
    (ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hint_sub : Integrable (fun y : ℝ ↦ y - μ_next) P := hint_id.sub (integrable_const μ_next)
  rw [hfun, MeasureTheory.integral_add (integrable_const μ_q) (hint_sub.const_mul w),
    MeasureTheory.integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hint_id (integrable_const μ_next)]
  simp [P, μ_next]

/-- Value-of-information inequality for `twoStepLookaheadPayoff`:
$$\sup_{\mathbf{x}_q \in \mathcal{X}} \mu_n(\mathbf{x}_q, T) \le
\alpha_{\mathrm{2LEY}}(\mathbf{x}_{\mathrm{next}})$$
for every candidate $\mathbf{x}_{\mathrm{next}}$ with
$\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}) > 0$. -/
theorem sSup_gpPosteriorMean_le_twoStepLookaheadPayoff {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {tNext T_hor : T} {Xset : Set X} (hX_ne : Xset.Nonempty)
    (hX_comp : IsCompact Xset) (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p))
    {xNext : X} (hs : 0 < gpObsVar k noiseVar pts xNext tNext) :
    sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) '' Xset) ≤
      twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset xNext := by
  refine csSup_le (Set.Nonempty.image _ hX_ne) ?_
  rintro _ ⟨xq, hxq, rfl⟩
  dsimp only
  rw [← integral_augmentedHorizonMean_gaussianReal hk hK obs hs xq, twoStepLookaheadPayoff_def]
  exact MeasureTheory.integral_mono
    (integrable_augmentedHorizonMean_gaussianReal hk hK obs hs xq)
    (integrable_optimalHorizonPayoff_gaussianReal
      noiseVar pts obs tNext T_hor hX_comp hk_cont xNext _ _)
    (fun y ↦ augmentedHorizonMean_le_optimalHorizonPayoff
      noiseVar pts obs tNext T_hor hX_comp hk_cont xNext y hxq)

/-- Zero-correlation collapse: when the posterior cross-covariance
$\mathrm{cov}_n((\mathbf{x}_q, T), (\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}))$ vanishes
for all $\mathbf{x}_q \in \mathcal{X}$, the two-step lookahead payoff reduces to
$\sup_{\mathbf{x}_q \in \mathcal{X}} \mu_n(\mathbf{x}_q, T)$. -/
theorem twoStepLookaheadPayoff_eq_of_zero_cov {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {tNext T_hor : T} {Xset : Set X} {xNext : X}
    (hs : 0 < gpObsVar k noiseVar pts xNext tNext)
    (hcov : ∀ xq ∈ Xset, gpPosteriorCov k noiseVar pts (xq, T_hor) (xNext, tNext) = 0) :
    twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset xNext =
      sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) '' Xset) := by
  have hpayoff : ∀ y : ℝ,
      optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext y =
        sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) '' Xset) := by
    intro y
    rw [optimalHorizonPayoff_def]
    congr 1
    refine Set.image_congr fun xq hxq ↦ ?_
    rw [augmentedHorizonMean_def, gpPosteriorMean_snoc_eq hk hK obs hs xq T_hor y,
      hcov xq hxq, zero_div, zero_mul, add_zero]
  rw [twoStepLookaheadPayoff_def]
  simp_rw [hpayoff]
  rw [MeasureTheory.integral_const, probReal_univ, one_smul]

end ValueOfInformation

/-! ### General m-step lookahead dynamic programming recursion -/

section MultiStepLookahead

/-- Recursive state-value function $V_m(\mathcal{D}_n)$ for $m \ge 1$ remaining evaluations on
schedule `tSched : ℕ → ℝ` with target horizon `T_hor` and intermediate action-marginalization
measure `priorX : Measure X`. At $m = 1$, $V_1(\mathcal{D}_n) =
\sup_{\mathbf{x}_q \in \mathcal{X}} \mu_n(\mathbf{x}_q, T)$; for $m + 1 \ge 2$,
$V_{m+1}(\mathcal{D}_n) = \int_{\mathcal{X}} Q_{m+1}(\mathcal{D}_n, \mathbf{x})\,
\mathrm{d}\mathrm{priorX}(\mathbf{x})$. -/
noncomputable def multiStepLookaheadValue {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) :
    (m n : ℕ) → (Fin n → X × ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _, _ => 0
  | 1, _, pts, obs =>
      sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) '' Xset)
  | m + 2, n, pts, obs =>
      ∫ x : X,
        (∫ y : ℝ,
          multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX
            (m + 1) (n + 1) (Fin.snoc pts (x, tSched n)) (Fin.snoc obs y)
          ∂(ProbabilityTheory.gaussianReal
            (gpPosteriorMean k noiseVar pts obs x (tSched n))
            (Real.toNNReal (gpObsVar k noiseVar pts x (tSched n)))))
        ∂priorX

/-- Recursive action-value function $Q_m(\mathcal{D}_n, \mathbf{x})$ for $m \ge 1$ remaining
evaluations on schedule `tSched : ℕ → ℝ` with target horizon `T_hor` and action-marginalization
measure `priorX : Measure X`. -/
noncomputable def multiStepLookaheadQ {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) :
    (m n : ℕ) → (Fin n → X × ℝ) → (Fin n → ℝ) → X → ℝ
  | 0, _, _, _, _ => 0
  | 1, _, pts, obs, x => gpPosteriorMean k noiseVar pts obs x T_hor
  | m + 2, n, pts, obs, x =>
      ∫ y : ℝ,
        multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX
          (m + 1) (n + 1) (Fin.snoc pts (x, tSched n)) (Fin.snoc obs y)
        ∂(ProbabilityTheory.gaussianReal
          (gpPosteriorMean k noiseVar pts obs x (tSched n))
          (Real.toNNReal (gpObsVar k noiseVar pts x (tSched n))))

/-- Base case $m = 0$ of `multiStepLookaheadValue`. -/
@[simp, grind =]
lemma multiStepLookaheadValue_zero {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) (n : ℕ) (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) :
    multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX 0 n pts obs = 0 := rfl

/-- Base case $m = 0$ of `multiStepLookaheadQ`. -/
@[simp, grind =]
lemma multiStepLookaheadQ_zero {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) (n : ℕ) (pts : Fin n → X × ℝ)
    (obs : Fin n → ℝ) (x : X) :
    multiStepLookaheadQ k noiseVar tSched T_hor Xset priorX 0 n pts obs x = 0 := rfl

/-- Final-stage ($m = 1$) state value $V_1(\mathcal{D}_n) =
\sup_{\mathbf{x}_q \in \mathcal{X}} \mu_n(\mathbf{x}_q, T)$. -/
theorem multiStepLookaheadValue_one {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) (n : ℕ) (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) :
    multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX 1 n pts obs =
      sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) '' Xset) := rfl

/-- Final-stage ($m = 1$) action value $Q_1(\mathcal{D}_n, \mathbf{x}) = \mu_n(\mathbf{x}, T)$,
matching the horizon GP posterior mean decision criterion. -/
theorem multiStepLookaheadQ_one {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) (n : ℕ) (pts : Fin n → X × ℝ)
    (obs : Fin n → ℝ) (x : X) :
    multiStepLookaheadQ k noiseVar tSched T_hor Xset priorX 1 n pts obs x =
      gpPosteriorMean k noiseVar pts obs x T_hor := rfl

/-- Two-step ($m = 2$) lookahead action value $Q_2(\mathcal{D}_n, \mathbf{x})$ recovers
`twoStepLookaheadPayoff` at observation time `tSched n`. -/
theorem multiStepLookaheadQ_two {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) (n : ℕ) (pts : Fin n → X × ℝ)
    (obs : Fin n → ℝ) (x : X) :
    multiStepLookaheadQ k noiseVar tSched T_hor Xset priorX 2 n pts obs x =
      twoStepLookaheadPayoff k noiseVar pts obs (tSched n) T_hor Xset x := rfl

/-- Two-step ($m = 2$) state value $V_2(\mathcal{D}_n)$ marginalizes `twoStepLookaheadPayoff`
over the intermediate action distribution `priorX`. -/
theorem multiStepLookaheadValue_two {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) (n : ℕ) (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) :
    multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX 2 n pts obs =
      ∫ x : X, twoStepLookaheadPayoff k noiseVar pts obs (tSched n) T_hor Xset x ∂priorX := rfl

/-- Three-step ($m = 3$) lookahead action value $Q_3(\mathcal{D}_n, \mathbf{x})$ expressed in
terms of the conditional two-step lookahead payoff integrated over the first simulated observation
$y$ and intermediate action $x_1$. -/
theorem multiStepLookaheadQ_three_eq_twoStepLookahead {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) (n : ℕ) (pts : Fin n → X × ℝ)
    (obs : Fin n → ℝ) (x : X) :
    multiStepLookaheadQ k noiseVar tSched T_hor Xset priorX 3 n pts obs x =
      ∫ y : ℝ,
        (∫ x₁ : X,
          twoStepLookaheadPayoff k noiseVar
            (Fin.snoc pts (x, tSched n)) (Fin.snoc obs y)
            (tSched (n + 1)) T_hor Xset x₁ ∂priorX)
        ∂(ProbabilityTheory.gaussianReal
          (gpPosteriorMean k noiseVar pts obs x (tSched n))
          (Real.toNNReal (gpObsVar k noiseVar pts x (tSched n)))) := rfl

/-- Three-step ($m = 3$) lookahead action value $Q_3(\mathcal{D}_n, \mathbf{x})$ recovering the
nested three-stage integral over the first observation $y$, intermediate action $x_1$, and
second observation $y_1$. -/
theorem multiStepLookaheadQ_three {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) (n : ℕ) (pts : Fin n → X × ℝ)
    (obs : Fin n → ℝ) (x : X) :
    multiStepLookaheadQ k noiseVar tSched T_hor Xset priorX 3 n pts obs x =
      ∫ y : ℝ,
        (∫ x₁ : X,
          (∫ y₁ : ℝ,
            optimalHorizonPayoff k noiseVar
              (Fin.snoc pts (x, tSched n)) (Fin.snoc obs y)
              (tSched (n + 1)) T_hor Xset x₁ y₁
            ∂(ProbabilityTheory.gaussianReal
              (gpPosteriorMean k noiseVar
                (Fin.snoc pts (x, tSched n)) (Fin.snoc obs y) x₁ (tSched (n + 1)))
              (Real.toNNReal (gpObsVar k noiseVar
                (Fin.snoc pts (x, tSched n)) x₁ (tSched (n + 1))))))
          ∂priorX)
        ∂(ProbabilityTheory.gaussianReal
          (gpPosteriorMean k noiseVar pts obs x (tSched n))
          (Real.toNNReal (gpObsVar k noiseVar pts x (tSched n)))) := rfl

/-- Bellman step recursion for `multiStepLookaheadQ` at $m + 1$ remaining steps ($m \ge 1$). -/
theorem multiStepLookaheadQ_succ {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) (x : X) :
    multiStepLookaheadQ k noiseVar tSched T_hor Xset priorX (m + 1) n pts obs x =
      ∫ y : ℝ,
        multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX
          m (n + 1) (Fin.snoc pts (x, tSched n)) (Fin.snoc obs y)
        ∂(ProbabilityTheory.gaussianReal
          (gpPosteriorMean k noiseVar pts obs x (tSched n))
          (Real.toNNReal (gpObsVar k noiseVar pts x (tSched n)))) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rfl

/-- Action-marginalization identity for `multiStepLookaheadValue` at $m \ge 2$ remaining steps. -/
theorem multiStepLookaheadValue_eq_integral {X : Type*} [MeasurableSpace X]
    (k : (X × ℝ) → (X × ℝ) → ℝ) (noiseVar : ℝ) (tSched : ℕ → ℝ) (T_hor : ℝ)
    (Xset : Set X) (priorX : Measure X) {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    (pts : Fin n → X × ℝ) (obs : Fin n → ℝ) :
    multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX m n pts obs =
      ∫ x : X,
        multiStepLookaheadQ k noiseVar tSched T_hor Xset priorX m n pts obs x ∂priorX := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rfl

/-- Value-of-information monotonicity between the one-step horizon value $V_1(\mathcal{D}_n)$ and
the two-step action-marginalized value $V_2(\mathcal{D}_n)$ under a probability measure
`priorX`. -/
theorem multiStepLookaheadValue_one_le_two {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {k : (X × ℝ) → (X × ℝ) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} (tSched : ℕ → ℝ) (T_hor : ℝ) {Xset : Set X} (hX_ne : Xset.Nonempty)
    (hX_comp : IsCompact Xset) (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p))
    (priorX : Measure X) [IsProbabilityMeasure priorX] {n : ℕ} {pts : Fin n → X × ℝ}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef) (obs : Fin n → ℝ)
    (hs : ∀ x : X, 0 < gpObsVar k noiseVar pts x (tSched n))
    (hint : Integrable
      (fun x : X ↦ twoStepLookaheadPayoff k noiseVar pts obs (tSched n) T_hor Xset x) priorX) :
    multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX 1 n pts obs ≤
      multiStepLookaheadValue k noiseVar tSched T_hor Xset priorX 2 n pts obs := by
  rw [multiStepLookaheadValue_one, multiStepLookaheadValue_two]
  have hconst :
      sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) '' Xset) =
        ∫ _x : X,
          sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) '' Xset) ∂priorX := by
    rw [MeasureTheory.integral_const, probReal_univ, one_smul]
  rw [hconst]
  exact MeasureTheory.integral_mono (integrable_const _) hint fun x ↦
    sSup_gpPosteriorMean_le_twoStepLookaheadPayoff
      hk hK obs hX_ne hX_comp hk_cont (hs x)

end MultiStepLookahead

/-! ### Monte Carlo estimator for two-step lookahead expected payoff -/

section MonteCarloEstimator

/-- $M$-sample Monte Carlo estimator of `twoStepLookaheadPayoff`:
$$\widehat{\alpha}_{\mathrm{2LEY}, M}(\mathbf{x}_{\mathrm{next}}) =
\frac{1}{M} \sum_{i=1}^M g^*(\mathbf{x}_{\mathrm{next}}, T, Y_i).$$ -/
noncomputable def mcTwoStepLookahead {X T Ω : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (xNext : X) (M : ℕ)
    (Y : Fin M → Ω → ℝ) (ω : Ω) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M,
    optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext (Y i ω)

/-- Unfolding equation for `Papers.arxiv_2006_08037.mcTwoStepLookahead`. -/
lemma mcTwoStepLookahead_def {X T Ω : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (xNext : X) (M : ℕ)
    (Y : Fin M → Ω → ℝ) (ω : Ω) :
    mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset xNext M Y ω =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext (Y i ω) := rfl

/-- Evaluation equation for `Papers.arxiv_2006_08037.mcTwoStepLookahead`. -/
@[simp, grind =]
lemma mcTwoStepLookahead_apply {X T Ω : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (xNext : X) (M : ℕ)
    (Y : Fin M → Ω → ℝ) (ω : Ω) :
    mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset xNext M Y ω =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext (Y i ω) := rfl

/-- Exact unbiasedness of the Monte Carlo estimator `mcTwoStepLookahead` for any $M > 0$ and
identically distributed draws $Y_i \sim \mathcal{N}(\mu_n(\mathbf{x}_{\mathrm{next}},
t_{\mathrm{next}}),\, \sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}))$:
$$\mathbb{E}\bigl[\widehat{\alpha}_{\mathrm{2LEY}, M}(\mathbf{x}_{\mathrm{next}})\bigr] =
\alpha_{\mathrm{2LEY}}(\mathbf{x}_{\mathrm{next}}).$$ -/
theorem integral_mcTwoStepLookahead_eq {X T Ω : Type*} [TopologicalSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X)
    {M : ℕ} (hM : 0 < M) {Y : Fin M → Ω → ℝ}
    (hY_law : ∀ i : Fin M, ProbabilityTheory.HasLaw (Y i)
      (ProbabilityTheory.gaussianReal
        (gpPosteriorMean k noiseVar pts obs xNext tNext)
        (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext))) P) :
    ∫ ω : Ω, mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset xNext M Y ω ∂P =
      twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset xNext := by
  let g : ℝ → ℝ := fun y ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext y
  let ν := ProbabilityTheory.gaussianReal
    (gpPosteriorMean k noiseVar pts obs xNext tNext)
    (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext))
  have hg_cont : Continuous g :=
    continuous_optimalHorizonPayoff_obs noiseVar pts obs tNext T_hor hX_comp hk_cont xNext
  have hg_int : Integrable g ν :=
    integrable_optimalHorizonPayoff_gaussianReal
      noiseVar pts obs tNext T_hor hX_comp hk_cont xNext _ _
  have hterm_int : ∀ i : Fin M, Integrable (fun ω ↦ g (Y i ω)) P :=
    fun i ↦ (hY_law i).integrable_fun_comp hg_int
  have hterm_eq : ∀ i : Fin M,
      ∫ ω, g (Y i ω) ∂P = twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset xNext := by
    intro i
    change P[g ∘ Y i] = _
    rw [(hY_law i).integral_comp hg_cont.aestronglyMeasurable, twoStepLookaheadPayoff_def]
  simp_rw [mcTwoStepLookahead_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hterm_int i)]
  simp_rw [hterm_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp

/-- Exact $1/M$ variance decay of the Monte Carlo estimator `mcTwoStepLookahead` for $M > 0$
independent draws $Y_i \sim \mathcal{N}(\mu, v)$:
$$\mathrm{Var}\bigl[\widehat{\alpha}_{\mathrm{2LEY}, M}(\mathbf{x}_{\mathrm{next}})\bigr] =
\frac{1}{M}\,\mathrm{Var}_{Y \sim \mathcal{N}(\mu, v)}
\bigl[g^*(\mathbf{x}_{\mathrm{next}}, T, Y)\bigr].$$ -/
theorem variance_mcTwoStepLookahead_eq {X T Ω : Type*} [TopologicalSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X)
    {M : ℕ} (hM : 0 < M) {Y : Fin M → Ω → ℝ}
    (hY_indep : ProbabilityTheory.iIndepFun Y P)
    {μ : ℝ} {v : ℝ≥0}
    (hY_law : ∀ i : Fin M,
      ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.gaussianReal μ v) P) :
    ProbabilityTheory.variance
        (mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset xNext M Y) P =
      (M : ℝ)⁻¹ * ProbabilityTheory.variance
        (fun y : ℝ ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext y)
        (ProbabilityTheory.gaussianReal μ v) := by
  let g : ℝ → ℝ := fun y ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext y
  have hg_cont : Continuous g :=
    continuous_optimalHorizonPayoff_obs noiseVar pts obs tNext T_hor hX_comp hk_cont xNext
  have hg_memLp : MemLp g 2 (ProbabilityTheory.gaussianReal μ v) :=
    memLp_two_optimalHorizonPayoff_gaussianReal
      noiseVar pts obs tNext T_hor hX_comp hk_cont xNext μ v
  have hfun : mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset xNext M Y =
      fun ω ↦ (M : ℝ)⁻¹ * (∑ i : Fin M, fun ω' ↦ g (Y i ω')) ω := by
    ext ω
    simp [mcTwoStepLookahead_apply, g]
  rw [hfun, ProbabilityTheory.variance_const_mul]
  have hZ_memLp : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      MemLp (fun ω ↦ g (Y i ω)) 2 P :=
    fun i _ ↦ (hY_law i).memLp_fun_comp hg_memLp
  have hZ_indep : Set.Pairwise (↑(Finset.univ : Finset (Fin M)) : Set (Fin M))
      (fun i j ↦ (fun ω ↦ g (Y i ω)) ⟂ᵢ[P] (fun ω ↦ g (Y j ω))) := by
    intro i _ j _ hij
    exact (hY_indep.comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)).indepFun hij
  rw [ProbabilityTheory.IndepFun.variance_sum hZ_memLp hZ_indep]
  have hterm_var : ∀ i : Fin M,
      ProbabilityTheory.variance (fun ω ↦ g (Y i ω)) P =
        ProbabilityTheory.variance g (ProbabilityTheory.gaussianReal μ v) := by
    intro i
    change ProbabilityTheory.variance (g ∘ Y i) P = _
    rw [← ProbabilityTheory.variance_map
      hg_cont.measurable.aemeasurable (hY_law i).aemeasurable, (hY_law i).map_eq]
  simp_rw [hterm_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  dsimp only [g]
  field_simp

/-- The canonical $M$-fold product Gaussian sample space
`Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal μ v)` is a probability measure. -/
theorem isProbabilityMeasure_canonicalMCSampleSpace (M : ℕ) (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal μ v)) :=
  inferInstance

private lemma hasLaw_coord_canonicalMCSampleSpace (M : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin M) :
    ProbabilityTheory.HasLaw (fun (ω : Fin M → ℝ) ↦ ω i)
      (ProbabilityTheory.gaussianReal μ v)
      (Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal μ v)) :=
  (MeasureTheory.measurePreserving_eval
    (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal μ v) i).hasLaw

private lemma iIndepFun_coord_canonicalMCSampleSpace (M : ℕ) (μ : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.iIndepFun (fun (i : Fin M) (ω : Fin M → ℝ) ↦ ω i)
      (Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal μ v)) :=
  ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)

/-- Unbiasedness of `mcTwoStepLookahead` instantiated on the canonical $M$-fold product Gaussian
sample space `Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal μ_n v_n)`. -/
theorem integral_mcTwoStepLookahead_canonicalMCSampleSpace {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X)
    {M : ℕ} (hM : 0 < M) :
    ∫ ω : Fin M → ℝ,
      mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset xNext M
        (fun i ω' ↦ ω' i) ω
      ∂(Measure.pi (fun _ : Fin M ↦
        ProbabilityTheory.gaussianReal
          (gpPosteriorMean k noiseVar pts obs xNext tNext)
          (Real.toNNReal (gpObsVar k noiseVar pts xNext tNext)))) =
      twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset xNext :=
  integral_mcTwoStepLookahead_eq noiseVar pts obs tNext T_hor hX_comp hk_cont xNext hM
    (hasLaw_coord_canonicalMCSampleSpace M _ _)

/-- Exact $1/M$ variance decay of `mcTwoStepLookahead` instantiated on the canonical $M$-fold
product Gaussian sample space `Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal μ v)`. -/
theorem variance_mcTwoStepLookahead_canonicalMCSampleSpace {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X} (hX_comp : IsCompact Xset)
    (hk_cont : ∀ p, Continuous (fun x ↦ k (x, T_hor) p)) (xNext : X)
    {M : ℕ} (hM : 0 < M) (μ : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.variance
        (mcTwoStepLookahead k noiseVar pts obs tNext T_hor Xset xNext M
          (fun i ω' ↦ ω' i))
        (Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal μ v)) =
      (M : ℝ)⁻¹ * ProbabilityTheory.variance
        (fun y : ℝ ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext y)
        (ProbabilityTheory.gaussianReal μ v) :=
  variance_mcTwoStepLookahead_eq noiseVar pts obs tNext T_hor hX_comp hk_cont xNext hM
    (iIndepFun_coord_canonicalMCSampleSpace M μ v)
    (hasLaw_coord_canonicalMCSampleSpace M μ v)

end MonteCarloEstimator

end Papers.arxiv_2006_08037
