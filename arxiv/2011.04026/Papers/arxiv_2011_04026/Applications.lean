module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Wilson, Viacheslav Borovitskiy,
   Alexander Terenin, Peter Mostowsky, Marc Peter Deisenroth, "Pathwise Conditioning of Gaussian
   Processes", Journal of Machine Learning Research 22(105):1-47 (2021), arXiv:2011.04026v1,
   https://arxiv.org/abs/2011.04026. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2011_04026.PosteriorContraction
public import Papers.arxiv_2011_04026.ProcessConditioning

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Applications of Pathwise Gaussian Process Conditioning

This module formalizes Section 7 ("Applications") of James T. Wilson, Viacheslav Borovitskiy,
Alexander Terenin, Peter Mostowsky, and Marc Peter Deisenroth, *Pathwise Conditioning of Gaussian
Processes* (JMLR 22(105):1–47, 2021; `arXiv:2011.04026v1`), together with concrete non-degenerate
intended-domain joint non-vacuity witnesses on a two-dimensional quadratic polynomial reproducing
kernel Hilbert space.

## Main definitions

* `Papers.arxiv_2011_04026.pathwiseMinimizerSet`: the global minimizer set
  `\arg\min_{x \in s} g(x)` for black-box optimization and pathwise Thompson sampling.
* `Papers.arxiv_2011_04026.maternKLVariance` and
  `Papers.arxiv_2011_04026.maternKLTruncation`: Karhunen–Loève spectral weights and truncated
  eigenfunction expansions for boundary-constrained Matérn Gaussian process priors.
* `Papers.arxiv_2011_04026.eulerMaruyamaStep`,
  `Papers.arxiv_2011_04026.eulerMaruyamaRollout`, and
  `Papers.arxiv_2011_04026.fitzhughNagumoDrift`: Euler–Maruyama stochastic difference equation
  discretization, multi-step state rollouts, and the FitzHugh–Nagumo neuron drift field.
* `Papers.arxiv_2011_04026.policyRollout` and
  `Papers.arxiv_2011_04026.expectedCumulativeReward`: closed-loop policy rollouts and expected
  cumulative reward `R(\theta)` in model-based reinforcement learning.
* `Papers.arxiv_2011_04026.deepGPCompose`: recursive composition of `T` layers in a deep
  Gaussian process model.

## Main results

* `Papers.arxiv_2011_04026.nonempty_pathwiseMinimizerSet_of_isCompact` and
  `Papers.arxiv_2011_04026.nonempty_pathwiseMinimizerSet_matheronGPUpdate`: existence of
  pathwise global minimizers over nonempty compact domains for continuous sample paths and
  Matheron-updated Gaussian process draws.
* `Papers.arxiv_2011_04026.maternKLTruncation_isGP` and
  `Papers.arxiv_2011_04026.maternKLTruncation_dirichlet_zero`: Gaussian process characterization
  and Dirichlet boundary preservation for truncated Matérn Karhunen–Loève expansions.
* `Papers.arxiv_2011_04026.ialongo_conditional_step_law_eq`: distributional equivalence between
  Matheron pathwise drift sampling and conditional-mean-plus-augmented-diffusion sampling in
  Euler–Maruyama dynamics.
* `Papers.arxiv_2011_04026.expectedCumulativeReward_eq_sum_integral`: linearity decomposition of
  expected cumulative reward into the sum of per-step expected rewards.
* `Papers.arxiv_2011_04026.intended_domain_joint_witness` and
  `Papers.arxiv_2011_04026.intended_domain_error_analysis_witness`: joint non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 2)` with the degree-2 polynomial RKHS, compact unit ball
  `Metric.closedBall 0 1`, strictly positive-definite Gram matrices, Borel measurable `C(s, ℝ)` and
  `L^2(s)` path spaces, and non-vacuous instantiation of Propositions 5–7 and Corollaries 8–9.

## Source correspondence

* Global optimization and Thompson sampling (Section 7.1): `pathwiseMinimizerSet`,
  `nonempty_pathwiseMinimizerSet_of_isCompact`, `nonempty_pathwiseMinimizerSet_matheronGPUpdate`.
* Boundary-constrained Matérn Karhunen–Loève expansion (Section 7.2):
  `maternKLVariance`, `maternKLTruncation`, `maternKLTruncation_isGP`,
  `maternKLTruncation_dirichlet_zero`.
* Dynamical systems, Euler–Maruyama rollouts, and FitzHugh–Nagumo neuron (Section 7.3):
  `eulerMaruyamaStep`, `eulerMaruyamaRollout`, `ialongo_conditional_step_law_eq`,
  `fitzhughNagumoDrift`, `fitzhughNagumoStep`.
* Model-based reinforcement learning (Section 7.4): `policyRollout`,
  `expectedCumulativeReward`, `expectedCumulativeReward_eq_sum_integral`.
* Deep Gaussian process composition (Section 7.5): `deepGPCompose`,
  `deepGPSamplePath`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2011_04026

section GlobalOptimization

/-- The set of global minimizers `\arg\min_{x \in s} g(x)` of an objective `g : X → ℝ` over a
feasible set `s : Set X`. -/
def pathwiseMinimizerSet {X : Type*} (s : Set X) (g : X → ℝ) : Set X :=
  {x ∈ s | ∀ x' ∈ s, g x ≤ g x'}

/-- Defining formula for `pathwiseMinimizerSet`. -/
theorem pathwiseMinimizerSet_def {X : Type*} (s : Set X) (g : X → ℝ) :
    pathwiseMinimizerSet s g = {x ∈ s | ∀ x' ∈ s, g x ≤ g x'} :=
  rfl

/-- Membership characterization for `pathwiseMinimizerSet`. -/
@[simp, grind =]
theorem mem_pathwiseMinimizerSet_iff {X : Type*} {s : Set X} {g : X → ℝ} {x : X} :
    x ∈ pathwiseMinimizerSet s g ↔ x ∈ s ∧ ∀ x' ∈ s, g x ≤ g x' :=
  Iff.rfl

/-- Any function `g : X → ℝ` continuous on a nonempty compact set `s` attains its global minimum
on `s`, so `pathwiseMinimizerSet s g` is nonempty. -/
theorem nonempty_pathwiseMinimizerSet_of_isCompact {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) {g : X → ℝ} (hg : ContinuousOn g s) :
    (pathwiseMinimizerSet s g).Nonempty := by
  obtain ⟨x, hxs, hmin⟩ := hs.exists_isMinOn hne hg
  exact ⟨x, hxs, fun x' hx' ↦ hmin hx'⟩

/-- Pathwise global minimizer existence for Thompson sampling: when a prior sample path `f · ω`
and the canonical kernel basis functions `k · (xn i)` are continuous on a nonempty compact domain
`s`, the posterior sample path `matheronGPUpdate k xn y f · ω` admits a global minimizer in `s`. -/
theorem nonempty_pathwiseMinimizerSet_matheronGPUpdate {X Ω : Type*} [TopologicalSpace X]
    {n : ℕ} {s : Set X} (hs : IsCompact s) (hne : s.Nonempty)
    {k : X → X → ℝ} {xn : Fin n → X} (y : EuclideanSpace ℝ (Fin n))
    {f : X → Ω → ℝ} (ω : Ω)
    (hf : ContinuousOn (fun x ↦ f x ω) s)
    (hk : ∀ i : Fin n, ContinuousOn (fun x ↦ k x (xn i)) s) :
    (pathwiseMinimizerSet s (fun x ↦ matheronGPUpdate k xn y f x ω)).Nonempty := by
  refine nonempty_pathwiseMinimizerSet_of_isCompact hs hne ?_
  have hcont : ContinuousOn
      (fun x ↦ f x ω + ∑ i : Fin n, ∑ j : Fin n,
        k x (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - f (xn j) ω)) s := by
    fun_prop
  simpa only [matheronGPUpdate_def] using hcont

end GlobalOptimization

section BoundaryConstrainedMatern

/-- Karhunen–Loève spectral weight variance
`(\sigma^2 / C_\nu) (2 \nu / \kappa^2 + \lambda_i)^{-\nu - d / 2}` associated with a Dirichlet
Laplacian eigenvalue `\lambda_i` for a Matérn process in dimension `d`. -/
def maternKLVariance (σ Cν ν κ : ℝ) (d : ℕ) (lami : ℝ) : ℝ :=
  (σ ^ 2 / Cν) * (2 * ν / κ ^ 2 + lami) ^ (-ν - (d : ℝ) / 2)

/-- Defining formula for `maternKLVariance`. -/
theorem maternKLVariance_def (σ Cν ν κ : ℝ) (d : ℕ) (lami : ℝ) :
    maternKLVariance σ Cν ν κ d lami =
      (σ ^ 2 / Cν) * (2 * ν / κ ^ 2 + lami) ^ (-ν - (d : ℝ) / 2) :=
  rfl

/-- Nonnegativity of `maternKLVariance` whenever `Cν > 0` and `2 ν / κ^2 + \lambda_i ≥ 0`. -/
theorem maternKLVariance_nonneg {σ Cν ν κ lami : ℝ} (hC : 0 < Cν)
    (hspec : 0 ≤ 2 * ν / κ ^ 2 + lami) (d : ℕ) :
    0 ≤ maternKLVariance σ Cν ν κ d lami :=
  mul_nonneg (div_nonneg (sq_nonneg σ) hC.le) (Real.rpow_nonneg hspec _)

/-- Truncated `\ell`-term Karhunen–Loève expansion `\tilde{f}(x) = \sum_{i=1}^\ell w_i \phi_i(x)`
for a boundary-constrained Matérn Gaussian process prior. -/
def maternKLTruncation {X Ω : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ)
    (w : Ω → EuclideanSpace ℝ (Fin ℓ)) (x : X) (ω : Ω) : ℝ :=
  ∑ i : Fin ℓ, w ω i * φ i x

/-- Defining formula for `maternKLTruncation`. -/
theorem maternKLTruncation_def {X Ω : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ)
    (w : Ω → EuclideanSpace ℝ (Fin ℓ)) (x : X) (ω : Ω) :
    maternKLTruncation φ w x ω = ∑ i : Fin ℓ, w ω i * φ i x :=
  rfl

/-- `maternKLTruncation` coincides with the general weight-space `bayesianLinearModel`. -/
theorem maternKLTruncation_eq_bayesianLinearModel {X Ω : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ)
    (w : Ω → EuclideanSpace ℝ (Fin ℓ)) :
    maternKLTruncation φ w = bayesianLinearModel φ w :=
  rfl

/-- When the Karhunen–Loève weights `w` follow a centered diagonal multivariate Gaussian law with
variances `maternKLVariance σ Cν ν κ d (lam i) ≥ 0`, the truncated expansion
`maternKLTruncation φ w` is a centered Gaussian process with covariance kernel
`k(x, x') = \sum_{i=1}^\ell v_i \phi_i(x) \phi_i(x')`. -/
theorem maternKLTruncation_isGP {X Ω : Type*} [MeasurableSpace Ω] {ℓ : ℕ}
    {P : Measure Ω} (φ : Fin ℓ → X → ℝ) (w : Ω → EuclideanSpace ℝ (Fin ℓ))
    (σ Cν ν κ : ℝ) (d : ℕ) (lam : Fin ℓ → ℝ)
    (hvar : ∀ i : Fin ℓ, 0 ≤ maternKLVariance σ Cν ν κ d (lam i))
    (hw : HasLaw w
      (multivariateGaussian 0
        (Matrix.diagonal fun i : Fin ℓ ↦ maternKLVariance σ Cν ν κ d (lam i))) P) :
    IsGPWithMeanCov (maternKLTruncation φ w) P 0
      (fun x x' ↦ ∑ i : Fin ℓ, maternKLVariance σ Cν ν κ d (lam i) * φ i x * φ i x') := by
  let v : Fin ℓ → ℝ := fun i ↦ maternKLVariance σ Cν ν κ d (lam i)
  let Sigma_w : Matrix (Fin ℓ) (Fin ℓ) ℝ := Matrix.diagonal v
  have hSigma_psd : Sigma_w.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hvar
  intro N xs
  have hlaw := bayesianLinearModel_hasLaw_eval φ hSigma_psd hw xs
  have hmean : meanVec (0 : X → ℝ) xs = 0 := by ext r; rfl
  have hcov :
      (Matrix.of fun r s ↦ bayesianLinearKernel φ Sigma_w (xs r) (xs s)) =
        gramMatrix (fun x x' ↦ ∑ i : Fin ℓ, v i * φ i x * φ i x') xs := by
    ext r s
    simp only [Matrix.of_apply, bayesianLinearKernel_def, Sigma_w, Matrix.diagonal_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      gramMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  dsimp only [v] at hcov
  rw [maternKLTruncation_eq_bayesianLinearModel, hmean, ← hcov]
  exact hlaw

/-- Every realization of `maternKLTruncation φ w` satisfies the homogeneous Dirichlet boundary
condition `f|_{\partial s} = 0` whenever each Laplacian eigenfunction `\phi_i` vanishes on the
boundary `frontier s`. -/
theorem maternKLTruncation_dirichlet_zero {X Ω : Type*} [TopologicalSpace X] {ℓ : ℕ}
    {s : Set X} {φ : Fin ℓ → X → ℝ} (hbdry : ∀ (i : Fin ℓ) (x : X), x ∈ frontier s → φ i x = 0)
    (w : Ω → EuclideanSpace ℝ (Fin ℓ)) (ω : Ω) {x : X} (hx : x ∈ frontier s) :
    maternKLTruncation φ w x ω = 0 := by
  simp [maternKLTruncation_def, hbdry _ x hx]

end BoundaryConstrainedMatern

section DynamicalSystems

/-- Single Euler–Maruyama discretization step
`x_{t+1} = x_t + \tau f(x_t, a_t) + \sqrt{\tau} \varepsilon_t` with step size `\tau`, drift `f`,
action `act`, and noise vector `eps`. -/
def eulerMaruyamaStep {d a : ℕ} (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (act : EuclideanSpace ℝ (Fin a))
    (eps : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + τ • f x act + Real.sqrt τ • eps

/-- Defining formula for `eulerMaruyamaStep`. -/
theorem eulerMaruyamaStep_def {d a : ℕ} (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (act : EuclideanSpace ℝ (Fin a))
    (eps : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep τ f x act eps = x + τ • f x act + Real.sqrt τ • eps :=
  rfl

/-- Recursive `T`-step Euler–Maruyama trajectory rollout from initial state `x₀` along control
sequence `acts : Fin T → EuclideanSpace ℝ (Fin a)` and diffusion sequence
`eps : Fin T → EuclideanSpace ℝ (Fin d)`. -/
def eulerMaruyamaRollout {d a : ℕ} (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    {T : ℕ} → (Fin T → EuclideanSpace ℝ (Fin a)) → (Fin T → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)
  | 0, _, _ => x₀
  | T + 1, acts, eps =>
      eulerMaruyamaStep τ f
        (eulerMaruyamaRollout τ f x₀ (fun i : Fin T ↦ acts i.castSucc)
          (fun i : Fin T ↦ eps i.castSucc))
        (acts (Fin.last T)) (eps (Fin.last T))

/-- Zero-step Euler–Maruyama rollout returns the initial state `x₀`. -/
@[simp]
theorem eulerMaruyamaRollout_zero {d a : ℕ} (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (acts : Fin 0 → EuclideanSpace ℝ (Fin a)) (eps : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaRollout τ f x₀ acts eps = x₀ :=
  rfl

/-- `(T + 1)`-step Euler–Maruyama rollout applies `eulerMaruyamaStep` to the `T`-step state. -/
@[simp]
theorem eulerMaruyamaRollout_succ {d a T : ℕ} (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (acts : Fin (T + 1) → EuclideanSpace ℝ (Fin a))
    (eps : Fin (T + 1) → EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaRollout τ f x₀ acts eps =
      eulerMaruyamaStep τ f
        (eulerMaruyamaRollout τ f x₀ (fun i : Fin T ↦ acts i.castSucc)
          (fun i : Fin T ↦ eps i.castSucc))
        (acts (Fin.last T)) (eps (Fin.last T)) :=
  rfl

private lemma hasLaw_coord_zero_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 1)}
    {m₁ : EuclideanSpace ℝ (Fin 1)} {S₁ : Matrix (Fin 1) (Fin 1) ℝ}
    (hS₁ : S₁.PosSemidef) (hZ : HasLaw Z (multivariateGaussian m₁ S₁) P) :
    HasLaw (fun ω ↦ Z ω 0) (gaussianReal (m₁ 0) (S₁ 0 0).toNNReal) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω ↦ Z ω 0) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable.comp_aemeasurable hZ.aemeasurable
  refine ⟨hmeas, Measure.ext_of_charFun (funext fun t : ℝ ↦ ?_)⟩
  rw [charFun_apply, integral_map hmeas (by fun_prop), charFun_gaussianReal]
  have hcf :
      (∫ ω, Complex.exp (Complex.ofReal ⟪Z ω 0, t⟫ * Complex.I) ∂P) =
        charFun (multivariateGaussian m₁ S₁) (EuclideanSpace.single 0 t) := by
    have hinner (z : EuclideanSpace ℝ (Fin 1)) :
        Complex.ofReal ⟪z 0, t⟫ * Complex.I =
          Complex.ofReal ⟪z, EuclideanSpace.single 0 t⟫ * Complex.I := by
      simp [EuclideanSpace.inner_single_right]
    simp_rw [hinner]
    rw [← integral_map hZ.aemeasurable
      (f := fun z ↦ Complex.exp (Complex.ofReal ⟪z, EuclideanSpace.single 0 t⟫ * Complex.I))
      (by fun_prop), hZ.map_eq, charFun_apply]
  rw [hcf, charFun_multivariateGaussian hS₁]
  have hS00 : 0 ≤ S₁ 0 0 := hS₁.diag_nonneg
  have hnn : ((S₁ 0 0).toNNReal : ℝ) = S₁ 0 0 := Real.coe_toNNReal _ hS00
  have hsingle : (EuclideanSpace.single (0 : Fin 1) t) 0 = t := by
    simp [EuclideanSpace.single]
  congr 1
  simp only [EuclideanSpace.inner_single_left, hnn, hsingle, dotProduct, Matrix.mulVec,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul]
  ring

/-- **Distributional equivalence with conditional-mean-plus-diffusion sampling**: for a centered
Gaussian process `f \sim \mathcal{GP}(0, k)` conditioned on inducing variables `u` at `zn`, the
one-step Euler–Maruyama increment `\tau (f \mid u)(s_t) + \sqrt{\tau} \varepsilon` (with
`\varepsilon \sim \mathcal{N}(0, \sigma_e^2)` independent of `f`) has the exact same marginal
Gaussian law as `\tau (\mu_{f \mid u}(s_t) + \eta) + \sqrt{\tau} \varepsilon`, where
`\eta \sim \mathcal{N}(0, k^{(f \mid u)}(s_t, s_t))` is independent of `\varepsilon`. -/
theorem ialongo_conditional_step_law_eq {X Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : X → Ω → ℝ} {P : Measure Ω} {k : X → X → ℝ}
    (hf : IsGPWithMeanCov f P 0 k) (hk : Matrix.PosSemidef k)
    {zn : Fin m → X} (hK : (gramMatrix k zn).PosDef)
    (u : EuclideanSpace ℝ (Fin m)) (s_t : X) (τ σe : ℝ)
    {eps η : Ω → ℝ}
    (heps : HasLaw eps (gaussianReal 0 ⟨σe ^ 2, sq_nonneg σe⟩) P)
    (hη : HasLaw η (gaussianReal 0 (gpCondKernel k zn s_t s_t).toNNReal) P)
    (hf_eps : IndepFun (fun ω x ↦ f x ω) eps P) (hη_eps : IndepFun η eps P) :
    P.map (fun ω ↦ τ * matheronGPUpdate k zn u f s_t ω + Real.sqrt τ * eps ω) =
      P.map (fun ω ↦ τ * (gpCondMean 0 k zn u s_t + η ω) + Real.sqrt τ * eps ω) := by
  have : IsProbabilityMeasure P := (hf 0 Fin.elim0).isProbabilityMeasure
  let μc : ℝ := gpCondMean 0 k zn u s_t
  let vc : NNReal := (gpCondKernel k zn s_t s_t).toNNReal
  have hgp_cond := matheron_gp_update_isGP hf hk hK u
  have h1d := hgp_cond 1 ![s_t]
  have hS₁ : (gramMatrix (gpCondKernel k zn) ![s_t]).PosSemidef :=
    (posSemidef_gpCondKernel hk hK).submatrix ![s_t]
  have hA₁ : HasLaw (fun ω ↦ matheronGPUpdate k zn u f s_t ω) (gaussianReal μc vc) P :=
    hasLaw_coord_zero_gaussianReal hS₁ h1d
  have hA₂ : HasLaw (fun ω ↦ μc + η ω) (gaussianReal μc vc) P := by
    have hshift : HasLaw (fun y : ℝ ↦ μc + y) (gaussianReal μc vc) (gaussianReal 0 vc) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_add]
      simp
    exact hshift.comp hη
  let g_upd : (X → ℝ) → ℝ := fun g ↦
    g s_t + ∑ i : Fin m, ∑ j : Fin m,
      k s_t (zn i) * (gramMatrix k zn)⁻¹ i j * (u.ofLp j - g (zn j))
  have hg_meas : Measurable g_upd := by
    unfold g_upd
    fun_prop
  have hind₁ : IndepFun (fun ω ↦ matheronGPUpdate k zn u f s_t ω) eps P := by
    have heq : (fun ω ↦ matheronGPUpdate k zn u f s_t ω) = g_upd ∘ (fun ω x ↦ f x ω) := rfl
    rw [heq]
    exact hf_eps.comp hg_meas measurable_id
  have hind₂ : IndepFun (fun ω ↦ μc + η ω) eps P :=
    hη_eps.comp (measurable_const_add μc) measurable_id
  have hpair₁ : P.map (fun ω ↦ (matheronGPUpdate k zn u f s_t ω, eps ω)) =
      (gaussianReal μc vc).prod (gaussianReal 0 ⟨σe ^ 2, sq_nonneg σe⟩) := by
    rw [hind₁.map_prod_eq_prod_map_map hA₁.aemeasurable heps.aemeasurable, hA₁.map_eq, heps.map_eq]
  have hpair₂ : P.map (fun ω ↦ (μc + η ω, eps ω)) =
      (gaussianReal μc vc).prod (gaussianReal 0 ⟨σe ^ 2, sq_nonneg σe⟩) := by
    rw [hind₂.map_prod_eq_prod_map_map hA₂.aemeasurable heps.aemeasurable, hA₂.map_eq, heps.map_eq]
  let comb : ℝ × ℝ → ℝ := fun p ↦ τ * p.1 + Real.sqrt τ * p.2
  have hcomb_meas : Measurable comb := by
    unfold comb
    fun_prop
  calc
    P.map (fun ω ↦ τ * matheronGPUpdate k zn u f s_t ω + Real.sqrt τ * eps ω)
        = (P.map (fun ω ↦ (matheronGPUpdate k zn u f s_t ω, eps ω))).map comb := by
          rw [AEMeasurable.map_map_of_aemeasurable hcomb_meas.aemeasurable
            (hA₁.aemeasurable.prodMk heps.aemeasurable)]
          rfl
    _ = ((gaussianReal μc vc).prod (gaussianReal 0 ⟨σe ^ 2, sq_nonneg σe⟩)).map comb := by
          rw [hpair₁]
    _ = (P.map (fun ω ↦ (μc + η ω, eps ω))).map comb := by
          rw [hpair₂]
    _ = P.map (fun ω ↦ τ * (μc + η ω) + Real.sqrt τ * eps ω) := by
          rw [AEMeasurable.map_map_of_aemeasurable hcomb_meas.aemeasurable
            (hA₂.aemeasurable.prodMk heps.aemeasurable)]
          rfl

/-- Drift vector field of the FitzHugh–Nagumo neuron model
`f(v, w; a) = (v - v^3 / 3 - w + a, (v - \beta w + \alpha) / \gamma)` with membrane potential
`v = x_0`, recovery variable `w = x_1`, and injected current `a_{\mathrm{curr}}`. -/
def fitzhughNagumoDrift (a_curr α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - x 0 ^ 3 / 3 - x 1 + a_curr, (x 0 - β * x 1 + α) / γ]

/-- Defining formula for `fitzhughNagumoDrift`. -/
theorem fitzhughNagumoDrift_def (a_curr α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzhughNagumoDrift a_curr α β γ x =
      WithLp.toLp 2 ![x 0 - x 0 ^ 3 / 3 - x 1 + a_curr, (x 0 - β * x 1 + α) / γ] :=
  rfl

/-- First coordinate (membrane potential rate) of `fitzhughNagumoDrift`. -/
@[simp]
theorem fitzhughNagumoDrift_apply_zero (a_curr α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzhughNagumoDrift a_curr α β γ x 0 = x 0 - x 0 ^ 3 / 3 - x 1 + a_curr :=
  rfl

/-- Second coordinate (recovery variable rate) of `fitzhughNagumoDrift`. -/
@[simp]
theorem fitzhughNagumoDrift_apply_one (a_curr α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzhughNagumoDrift a_curr α β γ x 1 = (x 0 - β * x 1 + α) / γ :=
  rfl

/-- Single Euler–Maruyama update step for the stochastic FitzHugh–Nagumo model neuron with scalar
injected current `act 0`. -/
def fitzhughNagumoStep (τ α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (act : EuclideanSpace ℝ (Fin 1)) (eps : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  eulerMaruyamaStep τ (fun s u ↦ fitzhughNagumoDrift (u 0) α β γ s) x act eps

end DynamicalSystems

section ReinforcementLearningAndDeepGPs

/-- Closed-loop deterministic state trajectory `x_0, x_1, \ldots` induced by drift `f`,
feedback policy `\pi_\theta`, and initial state `x_1`, satisfying
`x_{t+1} = x_t + f(x_t, \pi_\theta(x_t))`. -/
def policyRollout {X A Θ : Type*} [Add X]
    (f : X → A → X) (π : Θ → X → A) (θ : Θ) (x₁ : X) : ℕ → X
  | 0 => x₁
  | t + 1 =>
      let xt := policyRollout f π θ x₁ t
      xt + f xt (π θ xt)

/-- Initial state of `policyRollout`. -/
@[simp]
theorem policyRollout_zero {X A Θ : Type*} [Add X]
    (f : X → A → X) (π : Θ → X → A) (θ : Θ) (x₁ : X) :
    policyRollout f π θ x₁ 0 = x₁ :=
  rfl

/-- One-step recurrence of `policyRollout`. -/
@[simp]
theorem policyRollout_succ {X A Θ : Type*} [Add X]
    (f : X → A → X) (π : Θ → X → A) (θ : Θ) (x₁ : X) (t : ℕ) :
    policyRollout f π θ x₁ (t + 1) =
      policyRollout f π θ x₁ t + f (policyRollout f π θ x₁ t) (π θ (policyRollout f π θ x₁ t)) :=
  rfl

/-- Expected cumulative reward `R(\theta) = \mathbb{E}_{f, x_1}[\sum_{t=1}^T r(x_{t+1})]` over a
horizon of `T` steps for a random dynamics model `f` and random initial state `x_1`. -/
def expectedCumulativeReward {X A Θ Ω : Type*} [MeasurableSpace Ω] [Add X]
    (P : Measure Ω) (T : ℕ) (f : Ω → X → A → X) (π : Θ → X → A)
    (x₁ : Ω → X) (r : X → ℝ) (θ : Θ) : ℝ :=
  ∫ ω, ∑ t : Fin T, r (policyRollout (f ω) π θ (x₁ ω) (t.val + 1)) ∂P

/-- Defining formula for `expectedCumulativeReward`. -/
theorem expectedCumulativeReward_def {X A Θ Ω : Type*} [MeasurableSpace Ω] [Add X]
    (P : Measure Ω) (T : ℕ) (f : Ω → X → A → X) (π : Θ → X → A)
    (x₁ : Ω → X) (r : X → ℝ) (θ : Θ) :
    expectedCumulativeReward P T f π x₁ r θ =
      ∫ ω, ∑ t : Fin T, r (policyRollout (f ω) π θ (x₁ ω) (t.val + 1)) ∂P :=
  rfl

/-- Linearity decomposition of expected cumulative reward: when each step reward is integrable,
`R(\theta) = \sum_{t=1}^T \mathbb{E}_{x_{t+1}}[r(x_{t+1})]`. -/
theorem expectedCumulativeReward_eq_sum_integral {X A Θ Ω : Type*} [MeasurableSpace Ω]
    [Add X] (P : Measure Ω) (T : ℕ) (f : Ω → X → A → X) (π : Θ → X → A)
    (x₁ : Ω → X) (r : X → ℝ) (θ : Θ)
    (hint : ∀ t : Fin T,
      Integrable (fun ω ↦ r (policyRollout (f ω) π θ (x₁ ω) (t.val + 1))) P) :
    expectedCumulativeReward P T f π x₁ r θ =
      ∑ t : Fin T, ∫ ω, r (policyRollout (f ω) π θ (x₁ ω) (t.val + 1)) ∂P := by
  have hint_sum (s : Finset (Fin T)) :
      Integrable (fun ω ↦ ∑ t ∈ s, r (policyRollout (f ω) π θ (x₁ ω) (t.val + 1))) P := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hint a).add ih
  unfold expectedCumulativeReward
  induction (Finset.univ : Finset (Fin T)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hint a) (hint_sum s), ih]

/-- Recursive composition `(f^{(T)} \circ \cdots \circ f^{(2)} \circ f^{(1)})(x)` of `T` layers
in a deep Gaussian process. -/
def deepGPCompose {X : Type*} : {T : ℕ} → (Fin T → X → X) → X → X
  | 0, _, x => x
  | T + 1, layers, x =>
      layers (Fin.last T) (deepGPCompose (fun i : Fin T ↦ layers i.castSucc) x)

/-- Zero-layer deep Gaussian process composition is the identity map. -/
@[simp]
theorem deepGPCompose_zero {X : Type*} (layers : Fin 0 → X → X) (x : X) :
    deepGPCompose layers x = x :=
  rfl

/-- Single-layer deep Gaussian process composition applies `layers 0`. -/
@[simp]
theorem deepGPCompose_one {X : Type*} (layers : Fin 1 → X → X) (x : X) :
    deepGPCompose layers x = layers 0 x :=
  rfl

/-- Inductive step of `deepGPCompose`. -/
@[simp]
theorem deepGPCompose_succ {X : Type*} {T : ℕ} (layers : Fin (T + 1) → X → X) (x : X) :
    deepGPCompose layers x =
      layers (Fin.last T) (deepGPCompose (fun i : Fin T ↦ layers i.castSucc) x) :=
  rfl

/-- Sample-path evaluation of a `T`-layer deep Gaussian process
`(f^{(T)} \circ \cdots \circ f^{(1)})(x)` at input `x` and outcome `\omega`. -/
def deepGPSamplePath {X Ω : Type*} {T : ℕ} (layers : Fin T → X → Ω → X) (x : X) (ω : Ω) : X :=
  deepGPCompose (fun t : Fin T ↦ fun z ↦ layers t z ω) x

/-- Defining formula for `deepGPSamplePath`. -/
theorem deepGPSamplePath_def {X Ω : Type*} {T : ℕ} (layers : Fin T → X → Ω → X) (x : X) (ω : Ω) :
    deepGPSamplePath layers x ω = deepGPCompose (fun t : Fin T ↦ fun z ↦ layers t z ω) x :=
  rfl

end ReinforcementLearningAndDeepGPs

section IntendedDomainWitness

private def poly2DFeatures : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, _ => 1
  | 1, x => Real.sqrt 2 * x 0
  | 2, x => Real.sqrt 2 * x 1
  | 3, x => x 0 ^ 2
  | 4, x => Real.sqrt 2 * (x 0 * x 1)
  | 5, x => x 1 ^ 2

private lemma sum_poly2DFeatures_eq_polyKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    (∑ i : Fin 6, poly2DFeatures i x * poly2DFeatures i y) =
      RKHS.polyKernel 1 1 2 x y := by
  simp only [Fin.sum_univ_six, poly2DFeatures, RKHS.polyKernel_apply, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    1 * 1 + Real.sqrt 2 * x 0 * (Real.sqrt 2 * y 0) +
        Real.sqrt 2 * x 1 * (Real.sqrt 2 * y 1) +
        x 0 ^ 2 * y 0 ^ 2 +
        Real.sqrt 2 * (x 0 * x 1) * (Real.sqrt 2 * (y 0 * y 1)) +
        x 1 ^ 2 * y 1 ^ 2
      = 1 + (Real.sqrt 2 * Real.sqrt 2) * (x 0 * y 0) +
          (Real.sqrt 2 * Real.sqrt 2) * (x 1 * y 1) +
          x 0 ^ 2 * y 0 ^ 2 +
          (Real.sqrt 2 * Real.sqrt 2) * (x 0 * y 0 * (x 1 * y 1)) +
          x 1 ^ 2 * y 1 ^ 2 := by ring
    _ = 1 + 2 * (x 0 * y 0) + 2 * (x 1 * y 1) +
          x 0 ^ 2 * y 0 ^ 2 + 2 * (x 0 * y 0 * (x 1 * y 1)) + x 1 ^ 2 * y 1 ^ 2 := by
        rw [hsq]
    _ = (1 * (y 0 * x 0 + y 1 * x 1) + 1) ^ 2 := by ring

/-- **Concrete intended-domain joint non-vacuity witness**: on `X = EuclideanSpace ℝ (Fin 2)` with
the degree-2 polynomial kernel `k(x, y) = (\langle x, y \rangle + 1)^2` and its canonical
reproducing kernel Hilbert space `H = RKHS.OfKernel (positiveDefiniteKernelOperator k)`, two
distinct points `x_0 = (0, 0)` and `x_1 = (1, 0)` yield:
1. a strictly positive-definite `2 \times 2` Gram matrix `[[1, 1], [1, 4]]` (determinant `3 > 0`),
2. a nonzero RKHS kernel basis element `\phi_0 = RKHS.kerFun H x_0 1` belonging to `H`,
3. a genuine centered prior Gaussian process `f` with covariance kernel `k` on a probability space
   `(\Omega, P)`, and
4. a pathwise posterior process `matheronGPUpdate` that is a genuine Gaussian process with
   posterior moments `(gpCondMean, gpCondKernel)` and interpolates every observation vector `y`
   exactly at `x_0` and `x_1`. -/
theorem intended_domain_joint_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let kPoly : X → X → ℝ := RKHS.polyKernel 1 1 2
    let K_op := TauCeti.positiveDefiniteKernelOperator kPoly
    have hK_op : K_op.PosSemidef :=
      TauCeti.posSemidef_positiveDefiniteKernelOperator
        (RKHS.posSemidef_polyKernel zero_le_one zero_le_one 2)
    let _ : Fact K_op.PosSemidef := ⟨hK_op⟩
    let H := RKHS.OfKernel K_op
    let k : X → X → ℝ := fun x y ↦ RKHS.kernel H x y 1
    let x₀ : X := 0
    let x₁ : X := EuclideanSpace.single 0 1
    let xn : Fin 2 → X := ![x₀, x₁]
    let φ₀ : X → ℝ := fun x ↦ RKHS.kerFun H x₀ 1 x
    x₀ ≠ x₁ ∧
      (gramMatrix k xn).PosDef ∧
      (∃ ψ : H, ∀ x, ψ x = φ₀ x) ∧
      φ₀ x₀ ≠ 0 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (f : X → Ω → ℝ),
        IsGPWithMeanCov f P 0 k ∧
        ∀ y : EuclideanSpace ℝ (Fin 2),
          IsGPWithMeanCov (matheronGPUpdate k xn y f) P
            (gpCondMean 0 k xn y) (gpCondKernel k xn) ∧
          ∀ ω : Ω,
            matheronGPUpdate k xn y f x₀ ω = y 0 ∧
            matheronGPUpdate k xn y f x₁ ω = y 1 := by
  intro X kPoly K_op hK_op _ H k x₀ x₁ xn φ₀
  have hk_eq (x y : X) : k x y = kPoly x y := by
    change RKHS.kernel (RKHS.OfKernel K_op) x y 1 = kPoly x y
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [K_op]
  have hk_psd : Matrix.PosSemidef k := by
    have heq : k = kPoly := funext fun x ↦ funext fun y ↦ hk_eq x y
    rw [heq]
    exact RKHS.posSemidef_polyKernel zero_le_one zero_le_one 2
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have h0 : x₀ 0 = x₁ 0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [x₀, x₁] at h0
  have h00 : k x₀ x₀ = 1 := by
    simp [hk_eq, kPoly, RKHS.polyKernel_apply, x₀]
  have h01 : k x₀ x₁ = 1 := by
    simp [hk_eq, kPoly, RKHS.polyKernel_apply, x₀]
  have h10 : k x₁ x₀ = 1 := by
    simp [hk_eq, kPoly, RKHS.polyKernel_apply, x₀]
  have h11 : k x₁ x₁ = 4 := by
    have hinner : ⟪x₁, x₁⟫ = 1 := by
      dsimp only [x₁]
      rw [EuclideanSpace.inner_single_right]
      simp [EuclideanSpace.single]
    rw [hk_eq]
    dsimp only [kPoly]
    rw [RKHS.polyKernel_apply, hinner]
    norm_num
  have hK_pd : (gramMatrix k xn).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [xn, h00, h01, h10, h11]
    · have hquad :
          star v ⬝ᵥ (gramMatrix k xn).mulVec v =
            (v 0 + v 1) ^ 2 + 3 * v 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, gramMatrix_apply,
          xn, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11]
        ring
      rw [hquad]
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := by
          intro hv0
          apply hv
          ext i
          fin_cases i <;> simp [hv0, hv1]
        have hpos0 : 0 < (v 0 + v 1) ^ 2 := sq_pos_of_ne_zero (by simpa [hv1] using hv0)
        linarith [sq_nonneg (v 1)]
      · have hpos1 : 0 < 3 * v 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hv1)
        linarith [sq_nonneg (v 0 + v 1)]
  have hφ₀_val : φ₀ x₀ = 1 := by
    change RKHS.kerFun H x₀ 1 x₀ = 1
    rw [RKHS.kerFun_apply]
    exact h00
  refine ⟨hx01, hK_pd, ⟨RKHS.kerFun H x₀ 1, fun _ ↦ rfl⟩, ?_, ?_⟩
  · rw [hφ₀_val]
    exact one_ne_zero
  · let Ω := EuclideanSpace ℝ (Fin 6)
    let P : Measure Ω := stdGaussian Ω
    let f : X → Ω → ℝ := fun x ω ↦ ∑ i : Fin 6, ω i * poly2DFeatures i x
    have hw : HasLaw (id : Ω → Ω) (multivariateGaussian 0 1) P := by
      rw [multivariateGaussian_zero_one]
      exact ⟨aemeasurable_id, Measure.map_id⟩
    have hf_gp : IsGPWithMeanCov f P 0 k := by
      intro N xs
      have hbl := bayesianLinearModel_std_hasLaw_eval poly2DFeatures hw xs
      have hcov_eq :
          (Matrix.of fun r s ↦
              stdBayesianLinearKernel poly2DFeatures (xs r) (xs s)) =
            gramMatrix k xs := by
        ext r s
        simp only [Matrix.of_apply, stdBayesianLinearKernel_def, gramMatrix_apply,
          sum_poly2DFeatures_eq_polyKernel, hk_eq]
        rfl
      rw [hcov_eq] at hbl
      exact hbl
    refine ⟨Ω, inferInstance, P, inferInstance, f, hf_gp, fun y ↦ ⟨?_, fun ω ↦ ⟨?_, ?_⟩⟩⟩
    · exact matheron_gp_update_isGP hf_gp hk_psd hK_pd y
    · simpa [xn] using matheronGPUpdate_apply_train hK_pd y f 0 ω
    · simpa [xn] using matheronGPUpdate_apply_train hK_pd y f 1 ω

/-- **Concrete intended-domain error-analysis witness**: on `X = EuclideanSpace ℝ (Fin 2)`
with compact domain `s = Metric.closedBall 0 1` and the degree-2 polynomial kernel
`k(x, y) = (\langle x, y \rangle + 1)^2` (with canonical RKHS `H`), all hypotheses of the
`2`-Wasserstein, covariance-operator, and RKHS posterior-contraction bounds hold jointly on genuine
Borel path spaces `C(s, ℝ)` and `L^2(s)`:
1. `s` is nonempty and compact with positive-definite Gram matrix on `x_0 = (0, 0) ≠ x_1 = (1, 0)`,
2. the kernel section features `φ_i(x) = k(z_i, x)` lie in `H`
   (`∀ i, ∃ ψ : H, ∀ x ∈ s, ψ x = φ i x`) and satisfy `posterior_var_contraction_le`,
3. `exists_rff_posterior_cov_error_bound` holds on `s` at `O(ℓ^{-1/2})`, and
4. `wasserstein_L2_posterior_le`, `tendsto_posterior_cov_uniform`, and
   `tendsto_wasserstein_L2_posterior` are jointly inhabited on `(Ω, P)`. -/
theorem intended_domain_error_analysis_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let s : Set X := Metric.closedBall 0 1
    have hs_compact : CompactSpace s :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : X) 1)
    let _ : CompactSpace s := hs_compact
    let kPoly : X → X → ℝ := RKHS.polyKernel 1 1 2
    let K_op := TauCeti.positiveDefiniteKernelOperator kPoly
    have hK_op : K_op.PosSemidef :=
      TauCeti.posSemidef_positiveDefiniteKernelOperator
        (RKHS.posSemidef_polyKernel zero_le_one zero_le_one 2)
    let _ : Fact K_op.PosSemidef := ⟨hK_op⟩
    let H := RKHS.OfKernel K_op
    let k : X → X → ℝ := fun x y ↦ RKHS.kernel H x y 1
    let k_cont : C(s × s, ℝ) :=
      { toFun := fun p ↦ kPoly p.1.1 p.2.1
        continuous_toFun := by
          simp only [kPoly, RKHS.polyKernel_apply]
          exact ((((continuous_subtype_val.comp continuous_fst).inner
            (continuous_subtype_val.comp continuous_snd)).const_mul 1).add continuous_const).pow 2 }
    let msC : MeasurableSpace C(s, ℝ) := borel C(s, ℝ)
    let _ : MeasurableSpace C(s, ℝ) := msC
    let _ : BorelSpace C(s, ℝ) := ⟨rfl⟩
    let ν : Measure s := MeasureTheory.volume.comap (Subtype.val : s → X)
    let msLp : MeasurableSpace (MeasureTheory.Lp ℝ 2 ν) := borel (MeasureTheory.Lp ℝ 2 ν)
    let _ : MeasurableSpace (MeasureTheory.Lp ℝ 2 ν) := msLp
    let _ : BorelSpace (MeasureTheory.Lp ℝ 2 ν) := ⟨rfl⟩
    ∃ (xn : Fin 2 → s) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
      (φ_rkhs : Fin 2 → X → ℝ),
      (xn 0).1 ≠ (xn 1).1 ∧
      (gramMatrix k (fun j ↦ (xn j).1)).PosDef ∧
      (∀ i : Fin 2, ∃ ψ : H, ∀ x ∈ s, ψ x = φ_rkhs i x) ∧
      (∀ x ∈ s, |approxPosteriorKernel k φ_rkhs (fun j ↦ (xn j).1) x x| ≤
        ((2 : ℝ) * (⨆ i : Fin 2, rkhsLocalSqNormInf H s (φ_rkhs i))) * 4) ∧
      (∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∫ param,
            ‖covUpdateOp (fun x x' ↦ spectralKernel (Measure.dirac (0 : X)) (x - x'))
                (spectralContKernel s (Measure.dirac (0 : X))) (fun _ ↦ rfl) xn
                (rffContKernel s param) -
              covUpdateOp (fun x x' ↦ spectralKernel (Measure.dirac (0 : X)) (x - x'))
                (spectralContKernel s (Measure.dirac (0 : X))) (fun _ ↦ rfl) xn
                (spectralContKernel s (Measure.dirac (0 : X)))‖
          ∂(rffLaw ℓ (Measure.dirac (0 : X))) ≤
          (ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
            covUpdateConst (fun x x' ↦ spectralKernel (Measure.dirac (0 : X)) (x - x'))
              (spectralContKernel s (Measure.dirac (0 : X))) xn * C₃) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (f : X → Ω → ℝ) (f_path : Ω → C(s, ℝ)) (w : Ω → EuclideanSpace ℝ (Fin 6)),
        IsGPWithMeanCov f P 0 k ∧
        Measurable f_path ∧
        (∀ (x : s) (ω : Ω), f_path ω x = f x.1 ω) ∧
        HasLaw w (multivariateGaussian 0 (1 : Matrix (Fin 6) (Fin 6) ℝ)) P ∧
        (∀ y : EuclideanSpace ℝ (Fin 2),
          TauCeti.wassersteinEDist 2
            (P.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y ∘ f_path))
            (P.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y ∘ f_path)) =
              0) := by
  intro X s hs_compact _ kPoly K_op hK_op _ H k k_cont msC _ _ ν msLp _ _
  have hk_eq (x y : X) : k x y = kPoly x y := by
    change RKHS.kernel (RKHS.OfKernel K_op) x y 1 = kPoly x y
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [K_op]
  have hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1 := fun p ↦ (hk_eq p.1.1 p.2.1).symm
  let x₀ : X := 0
  let x₁ : X := EuclideanSpace.single 0 1
  have hx₀_mem : x₀ ∈ s := by simp [s, x₀]
  have hx₁_mem : x₁ ∈ s := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖x₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [x₁]
      rw [EuclideanSpace.inner_single_right]
      simp [EuclideanSpace.single]
    nlinarith [norm_nonneg x₁]
  let xn : Fin 2 → s := ![(⟨x₀, hx₀_mem⟩ : s), (⟨x₁, hx₁_mem⟩ : s)]
  let φ_rkhs : Fin 2 → X → ℝ := fun i x ↦ RKHS.kerFun H (xn i).1 1 x
  have hφ_loc : ∀ i : Fin 2, ∃ ψ : H, ∀ x ∈ s, ψ x = φ_rkhs i x :=
    fun i ↦ ⟨RKHS.kerFun H (xn i).1 1, fun _ _ ↦ rfl⟩
  have hx01 : (xn 0).1 ≠ (xn 1).1 := by
    intro h
    have h0 : x₀ 0 = x₁ 0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [x₀, x₁] at h0
  have h00 : k x₀ x₀ = 1 := by simp [hk_eq, kPoly, RKHS.polyKernel_apply, x₀]
  have h01 : k x₀ x₁ = 1 := by simp [hk_eq, kPoly, RKHS.polyKernel_apply, x₀]
  have h10 : k x₁ x₀ = 1 := by simp [hk_eq, kPoly, RKHS.polyKernel_apply, x₀]
  have h11 : k x₁ x₁ = 4 := by
    have hinner : ⟪x₁, x₁⟫ = 1 := by
      dsimp only [x₁]
      rw [EuclideanSpace.inner_single_right]
      simp [EuclideanSpace.single]
    rw [hk_eq]; dsimp only [kPoly]; rw [RKHS.polyKernel_apply, hinner]; norm_num
  have hfn_eq : (fun j : Fin 2 ↦ (xn j).1) = ![x₀, x₁] := by
    ext j; fin_cases j <;> rfl
  have hK_pd : (gramMatrix k (fun j ↦ (xn j).1)).PosDef := by
    rw [hfn_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · have hquad : star v ⬝ᵥ (gramMatrix k ![x₀, x₁]).mulVec v = (v 0 + v 1) ^ 2 + 3 * v 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, gramMatrix_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11]
        ring
      rw [hquad]
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i <;> simp [hv0, hv1])
        have hpos0 : 0 < (v 0 + v 1) ^ 2 := sq_pos_of_ne_zero (by simpa [hv1] using hv0)
        linarith [sq_nonneg (v 1)]
      · have hpos1 : 0 < 3 * v 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hv1)
        linarith [sq_nonneg (v 0 + v 1)]
  have hcond_le_4 : ∀ z ∈ s, gpCondKernel k (fun j ↦ (xn j).1) z z ≤ 4 := by
    intro z hz
    have hkz : k z z ≤ 4 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      rw [hk_eq]; dsimp only [kPoly]; rw [RKHS.polyKernel_apply, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖z‖]
    have hquad_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        k z (xn i).1 * (gramMatrix k (fun r ↦ (xn r).1))⁻¹ i j * k (xn j).1 z := by
      let u : Fin 2 → ℝ := fun i ↦ k z (xn i).1
      have hsymm (a b : X) : k a b = k b a := by
        simp [hk_eq, kPoly, RKHS.polyKernel_apply, real_inner_comm]
      have hinv_psd := hK_pd.posSemidef.inv
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hinv_psd
      have hnn := hinv_psd.2 u
      have heq : star u ⬝ᵥ (gramMatrix k (fun r ↦ (xn r).1))⁻¹.mulVec u =
          ∑ i : Fin 2, ∑ j : Fin 2,
            k z (xn i).1 * (gramMatrix k (fun r ↦ (xn r).1))⁻¹ i j * k (xn j).1 z := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, u]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hsymm z (xn j).1]; ring
      linarith
    rw [gpCondKernel_def]
    linarith
  have hprop6 : ∀ x ∈ s, |approxPosteriorKernel k φ_rkhs (fun j ↦ (xn j).1) x x| ≤
      ((2 : ℝ) * (⨆ i : Fin 2, rkhsLocalSqNormInf H s (φ_rkhs i))) * 4 := fun x hx ↦
    posterior_var_contraction_le (fun _ _ ↦ rfl) hφ_loc (fun j ↦ (xn j).2) hK_pd
      (by norm_num) hcond_le_4 hx
  have hρ_mom : Integrable (fun z : X ↦ ‖z‖ ^ 2) (Measure.dirac (0 : X)) :=
    integrable_dirac (by simp)
  obtain ⟨C₃, hC₃_nn, hC₃⟩ :=
    exists_rff_posterior_cov_error_bound (Measure.dirac (0 : X)) hρ_mom (s := s)
  refine ⟨xn, hk_cont, φ_rkhs, hx01, hK_pd, hφ_loc, hprop6,
    ⟨C₃, hC₃_nn, fun ℓ hℓ ↦ hC₃ (by omega) xn ℓ hℓ⟩, ?_⟩
  let Ω := EuclideanSpace ℝ (Fin 6)
  let P : Measure Ω := stdGaussian Ω
  have hc0 : Continuous (fun x : s ↦ (x.1 : X) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hc1 : Continuous (fun x : s ↦ (x.1 : X) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hφ_cont : ∀ i : Fin 6, Continuous (fun x : s ↦ poly2DFeatures i x.1) := by
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const.mul hc0
    · exact continuous_const.mul hc1
    · exact hc0.pow 2
    · exact continuous_const.mul (hc0.mul hc1)
    · exact hc1.pow 2
  let f : X → Ω → ℝ := fun x ω ↦ ∑ i : Fin 6, ω i * poly2DFeatures i x
  let f_path : Ω → C(s, ℝ) := bayesianLinearContinuousMap poly2DFeatures hφ_cont
  have hf_path_meas : Measurable f_path :=
    (ContinuousMap.continuous_of_continuous_uncurry f_path (by
      simp only [f_path, Function.uncurry_def, bayesianLinearContinuousMap_apply]
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
        ((hφ_cont i).comp continuous_snd))).measurable
  have hw : HasLaw (id : Ω → Ω) (multivariateGaussian 0 (1 : Matrix (Fin 6) (Fin 6) ℝ)) P := by
    rw [multivariateGaussian_zero_one]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hf_gp : IsGPWithMeanCov f P 0 k := by
    intro N xs
    have hbl := bayesianLinearModel_std_hasLaw_eval poly2DFeatures hw xs
    have hcov_eq :
        (Matrix.of fun r r' ↦
            stdBayesianLinearKernel poly2DFeatures (xs r) (xs r')) =
          gramMatrix k xs := by
      ext r r'
      simp only [Matrix.of_apply, stdBayesianLinearKernel_def, gramMatrix_apply,
        sum_poly2DFeatures_eq_polyKernel, hk_eq]
      rfl
    rwa [hcov_eq] at hbl
  refine ⟨Ω, inferInstance, P, inferInstance, f, f_path, id, hf_gp, hf_path_meas,
    fun x ω ↦ rfl, hw, fun y ↦ ?_⟩
  let μ_prior : Measure C(s, ℝ) := P.map f_path
  have : IsProbabilityMeasure μ_prior :=
    (Measure.isProbabilityMeasure_map_iff hf_path_meas.aemeasurable).mpr inferInstance
  have : SecondCountableTopology X :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology s := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology C(s, ℝ) := inferInstance
  have hprop4 := wasserstein_L2_posterior_le k k_cont hk_cont xn y μ_prior μ_prior
  have hself : TauCeti.wassersteinEDist 2 μ_prior μ_prior = 0 :=
    TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist 2 μ_prior
  have hmap_eq :
      P.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y ∘ f_path) =
        μ_prior.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y) := by
    have hLip : LipschitzWith
        ⟨wassersteinLipschitzConst k k_cont xn, wassersteinLipschitzConst_nonneg k k_cont xn⟩
        (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y) :=
      LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
        dsimp only [Function.comp_apply]
        rw [dist_eq_norm, dist_eq_norm g₁ g₂]
        exact norm_continuousToLp_pathwiseCond_sub_le k k_cont hk_cont xn y g₁ g₂
    exact (Measure.map_map hLip.continuous.measurable hf_path_meas).symm
  rw [hmap_eq]
  rw [hself, mul_zero, nonpos_iff_eq_zero] at hprop4
  exact hprop4

end IntendedDomainWitness

end Papers.arxiv_2011_04026
