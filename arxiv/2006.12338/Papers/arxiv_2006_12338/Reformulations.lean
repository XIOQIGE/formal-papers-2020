module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private Convex
   Optimization with Feasibility Guarantees", arXiv:2006.12338 (v1),
   https://arxiv.org/abs/2006.12338. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12338.Defs
public import PaperLib.Optimization.ChanceConstrained.RectangularScenario
public import PaperLib.Probability.Distributions.Unimodal.WintnerConvolution
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Tractable Reformulations, Feasibility Guarantees, and Variance Control

Formalization of Sections 4 and 5 of Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck,
Jalal Kazempour, and Pierre Pinson, *Differentially Private Convex Optimization with Feasibility
Guarantees* (`arXiv:2006.12338v1`), under standard Lean axioms.

## Main declarations

- **Section 4, "Objective function reformulation" (Expected quadratic and affine costs)**:
  `expectedCost_quadraticCost_eq_analytic`, `expectedCost_quadraticCost_piqLaplaceNoise`,
  `not_variance_laplaceMeasure_eq_scale`, `expectedCost_quadraticCost_isotropicGaussianNoise`,
  `expectedCost_affine_eq`, `expectedCost_linear_eq`.
- **Section 4, "Sample approximation" (Rectangular sample box, Eq. `(6)`, and Theorem 6)**:
  `forall_mem_Icc_affineRecourse_le_iff_boxVertex`, `isMeasureJCCFeasible_of_boxVertex_affine`,
  `not_boxVertex_necessary_for_jcc`, `margellos_sample_jcc_confidence`,
  `margellos_sample_chanceConstrainedFeasible_confidence`.
- **Section 4, "Analytic reformulation" (Analytic SOCP, Eq. `(7)`, and Bonferroni bound)**:
  `individual_cc_of_satisfiesAnalyticSOCP_gauss`,
  `individual_cc_of_satisfiesAnalyticSOCP_piqLaplaceNoise`, `satisfiesAnalyticSOCP_gaussian_iff`,
  `isMeasureJCCFeasible_of_individual_sum_le`,
  `isChanceConstrainedFeasible_of_satisfiesAnalyticSOCP_gauss`,
  `not_jcc_of_uniform_individual_eta`.
- **Section 5 (Variance-aware objectives, convexity, and Eq. `(9)` repair)**:
  `variance_optimalityLoss_eq`, `variance_linear_affineRecourse_eq_trace`,
  `trace_linear_variance_eq_l2VecNorm_sq`, `not_variance_linear_eq_trace_diagonal_sq`,
  `lossVarianceTradeoffObj_eq_mean_std`, `convexOn_lossVarianceTradeoffObj`,
  `totalSolutionVariance_eq_trace_and_frobenius`, `variableVarianceTradeoffObj_eq_mean_std`,
  `convexOn_variableVarianceTradeoffObj`,
  `not_l2VecNorm_mulVec_ones_eq_sqrt_totalSolutionVariance`.

## Source correspondence

- `arxiv.tex`:
  - Section 4 (`\label{sec:ref_and_guarant}`), Objective function reformulation (lines 549–555):
    `expectedCost_quadraticCost_eq_analytic`, `expectedCost_quadraticCost_piqLaplaceNoise`,
    `not_variance_laplaceMeasure_eq_scale`, `expectedCost_quadraticCost_isotropicGaussianNoise`,
    `expectedCost_affine_eq`, `expectedCost_linear_eq`.
  - Section 4, Sample approximation, Equation `(6)` (`\label{sample_ref}`), and Theorem 6
    (lines 557–575): `forall_mem_Icc_affineRecourse_le_iff_boxVertex`,
    `isMeasureJCCFeasible_of_boxVertex_affine`, `not_boxVertex_necessary_for_jcc`,
    `margellos_sample_jcc_confidence`, `margellos_sample_chanceConstrainedFeasible_confidence`.
  - Section 4, Analytic reformulation, Equation `(7)` (`\label{analytic_ref}`), and Bonferroni
    joint bound (lines 577–587): `individual_cc_of_satisfiesAnalyticSOCP_gauss`,
    `individual_cc_of_satisfiesAnalyticSOCP_piqLaplaceNoise`, `satisfiesAnalyticSOCP_gaussian_iff`,
    `isMeasureJCCFeasible_of_individual_sum_le`,
    `isChanceConstrainedFeasible_of_satisfiesAnalyticSOCP_gauss`,
    `not_jcc_of_uniform_individual_eta`.
  - Section 5 (`\label{sec:variance_control}`), Equations `(8)` (`\label{var_problem_loss}`) and
    `(9)` (`\label{var_problem_variables}`) (lines 589–608): `variance_optimalityLoss_eq`,
    `variance_linear_affineRecourse_eq_trace`, `trace_linear_variance_eq_l2VecNorm_sq`,
    `not_variance_linear_eq_trace_diagonal_sq`, `lossVarianceTradeoffObj_eq_mean_std`,
    `convexOn_lossVarianceTradeoffObj`, `totalSolutionVariance_eq_trace_and_frobenius`,
    `variableVarianceTradeoffObj_eq_mean_std`, `convexOn_variableVarianceTradeoffObj`,
    `not_l2VecNorm_mulVec_ones_eq_sqrt_totalSolutionVariance`.

## Formalization notes

See `Papers/arxiv-2006.12338/README.md` (`## Formalization Notes`) for notes on:
- Section 4, "Objective function reformulation" (`arxiv.tex:549`): Laplace perturbations
  $\mathrm{Lap}(\lambda)^p$ have coordinate variance $2 \lambda^2$, not $\lambda$
  (`not_variance_laplaceMeasure_eq_scale`, `expectedCost_quadraticCost_piqLaplaceNoise`);
- Equation `(6)`: vertex inequalities on a sample box are a conservative sufficient condition for
  joint chance-constraint feasibility, not a bidirectional equivalence
  (`not_boxVertex_necessary_for_jcc`);
- Equation `(7)` (`\label{analytic_ref}`): setting uniform $\bar{\eta}_i = \eta$ without Bonferroni
  scaling $\sum_i \bar{\eta}_i \le \eta$ does not preserve joint satisfaction
  (`not_jcc_of_uniform_individual_eta`), and `individual_cc_of_satisfiesAnalyticSOCP_gauss`
  guards $0 < \bar{\eta}_i$ cleanly against the benign division-by-zero boundary typo
  $0 \le \bar{\eta}_i$ at `arxiv.tex:584`;
- Section 5 linear-cost variance prose formula: $\mathrm{Var}[c_1^\top (z + Z\xi)]$ equals
  $\mathrm{Tr}(Z^\top c_1 c_1^\top Z \Sigma) = \|\Sigma^{1/2} Z^\top c_1\|_2^2$ (so Equation `(8)`
  itself is exact), whereas $\mathrm{Tr}(Z^\top \mathrm{diag}(c_1)\mathrm{diag}(c_1) Z \Sigma)$
  drops off-diagonal cross-terms (`not_variance_linear_eq_trace_diagonal_sq`);
- Equation `(9)`: the total solution variance equals $\mathrm{Tr}(Z^\top Z \Sigma) =
  \|Z \Sigma^{1/2}\|_F^2$, whereas the literal vector norm $\|Z \Sigma^{1/2} \mathbf{1}\|_2$ can
  vanish due to row cancellation (`not_l2VecNorm_mulVec_ones_eq_sqrt_totalSolutionVariance`).
-/

public section

namespace Papers.arxiv_2006_12338

open MeasureTheory ProbabilityTheory Matrix
open PaperLib PaperLib.ProbabilityTheory
open scoped BigOperators Matrix ENNReal NNReal

private lemma isotropicGaussianNoise_eq_pi (q : ℕ) (σ : ℝ) :
    isotropicGaussianNoise q σ =
      Measure.pi fun _ : Fin q ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) :=
  isotropicGaussianNoise_def q σ

local instance instIsProbabilityMeasureIsotropicGaussianNoise (q : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (isotropicGaussianNoise q σ) := by
  rw [isotropicGaussianNoise_eq_pi]; infer_instance

/-! ### 1. Section 4 ("Objective function reformulation"): Expected quadratic and affine costs -/

section ObjectiveReformulation

variable {n p : ℕ}

private lemma memLp_eval_pi {μ : Fin p → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (hLp : ∀ k, MemLp id 2 (μ k)) (k : Fin p) :
    MemLp (fun ξ : Fin p → ℝ ↦ ξ k) 2 (Measure.pi μ) :=
  (hLp k).comp_measurePreserving (measurePreserving_eval μ k)

private lemma integral_eval_pi {μ : Fin p → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (k : Fin p) :
    ∫ ξ : Fin p → ℝ, ξ k ∂Measure.pi μ = ∫ x, x ∂μ k := by
  have h := integral_map (μ := Measure.pi μ) (measurable_pi_apply k).aemeasurable
    (f := fun x : ℝ ↦ x) (by fun_prop)
  rw [show (fun f : Fin p → ℝ ↦ f k) = Function.eval k from rfl,
    (measurePreserving_eval μ k).map_eq] at h
  exact h.symm

private lemma integral_mul_eval_pi_eq_diagonal {μ : Fin p → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] (hLp : ∀ k, MemLp id 2 (μ k))
    (hmean : ∀ k, ∫ x, x ∂μ k = 0) (j k : Fin p) :
    ∫ ξ : Fin p → ℝ, ξ j * ξ k ∂Measure.pi μ =
      (Matrix.diagonal fun r : Fin p ↦ ∫ x, x ^ 2 ∂μ r) j k := by
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.diagonal_apply_eq]
    have h := integral_map (μ := Measure.pi μ) (measurable_pi_apply j).aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [show (fun f : Fin p → ℝ ↦ f j) = Function.eval j from rfl,
      (measurePreserving_eval μ j).map_eq] at h
    rw [h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
  · simp only [Matrix.diagonal_apply_ne _ hjk]
    have hind : IndepFun (fun ξ : Fin p → ℝ ↦ ξ j) (fun ξ : Fin p → ℝ ↦ ξ k) (Measure.pi μ) :=
      (iIndepFun_pi (μ := μ) (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).indepFun hjk
    rw [hind.integral_fun_mul_eq_mul_integral (memLp_eval_pi hLp j).aestronglyMeasurable
      (memLp_eval_pi hLp k).aestronglyMeasurable, integral_eval_pi j, integral_eval_pi k,
      hmean j, zero_mul]

private lemma memLp_id_laplaceZero {b : ℝ} :
    MemLp id 2 (TauCeti.Probability.laplaceMeasure 0 b) := by
  refine (memLp_two_iff_integrable_sq
    (TauCeti.Probability.integrable_id_laplaceMeasure 0).aestronglyMeasurable).mpr ?_
  simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 2

private lemma memLp_id_gaussianZero (σ : ℝ) :
    MemLp id 2 (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
  IsGaussian.memLp_two_id

private lemma quadraticCost_affineRecourse_expand (c₁ c₂ z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) :
    quadraticCost c₁ c₂ (affineRecourse z Z ξ) =
      (c₁ ⬝ᵥ z + z ⬝ᵥ (Matrix.diagonal c₂ *ᵥ z)) +
      (∑ k : Fin p, (∑ i : Fin n, (c₁ i + 2 * c₂ i * z i) * Z i k) * ξ k) +
      ∑ j : Fin p, ∑ k : Fin p, (Zᵀ * Matrix.diagonal c₂ * Z) j k * (ξ j * ξ k) := by
  rw [quadraticCost_apply, affineRecourse_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Pi.add_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hquad :
      ∑ i : Fin n, (z i + ∑ k : Fin p, Z i k * ξ k) *
          (c₂ i * (z i + ∑ k : Fin p, Z i k * ξ k)) =
        (∑ i : Fin n, z i * (c₂ i * z i)) +
        (∑ k : Fin p, (∑ i : Fin n, 2 * c₂ i * z i * Z i k) * ξ k) +
        ∑ j : Fin p, ∑ k : Fin p,
          (∑ i : Fin n, Z i j * c₂ i * Z i k) * (ξ j * ξ k) := by
    have hpt : ∀ i : Fin n,
        (z i + ∑ k : Fin p, Z i k * ξ k) * (c₂ i * (z i + ∑ k : Fin p, Z i k * ξ k)) =
          z i * (c₂ i * z i) +
          (∑ k : Fin p, 2 * c₂ i * z i * Z i k * ξ k) +
          ∑ j : Fin p, ∑ k : Fin p, Z i j * c₂ i * Z i k * (ξ j * ξ k) := by
      intro i
      set s := ∑ k : Fin p, Z i k * ξ k
      have h1 : (z i + s) * (c₂ i * (z i + s)) =
          z i * (c₂ i * z i) + 2 * c₂ i * z i * s + c₂ i * (s * s) := by ring
      rw [h1]
      have hs1 : 2 * c₂ i * z i * s = ∑ k : Fin p, 2 * c₂ i * z i * Z i k * ξ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hs2 : c₂ i * (s * s) =
          ∑ j : Fin p, ∑ k : Fin p, Z i j * c₂ i * Z i k * (ξ j * ξ k) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs1, hs2]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
  have hlin : ∑ i : Fin n, c₁ i * (z i + ∑ k : Fin p, Z i k * ξ k) =
      (∑ i : Fin n, c₁ i * z i) + ∑ k : Fin p, (∑ i : Fin n, c₁ i * Z i k) * ξ k := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin, hquad]
  have hlin_comb :
      (∑ k : Fin p, (∑ i : Fin n, c₁ i * Z i k) * ξ k) +
        (∑ k : Fin p, (∑ i : Fin n, 2 * c₂ i * z i * Z i k) * ξ k) =
      ∑ k : Fin p, (∑ i : Fin n, (c₁ i + 2 * c₂ i * z i) * Z i k) * ξ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_mul, ← Finset.sum_add_distrib]
    exact congrArg (· * ξ k) (Finset.sum_congr rfl fun i _ ↦ by ring)
  linarith

/-- **Section 4 ("Objective function reformulation") expected quadratic cost reformulation**: for
any centered second-moment noise law `Pξ` on `Fin p → ℝ` with covariance matrix
`covMat j k = ∫ ξ, ξ j * ξ k ∂Pξ`, the expected separable quadratic cost of `z + Z *ᵥ ξ` equals
`c₁ ⬝ᵥ z + z ⬝ᵥ (diagonal c₂ *ᵥ z) + (Zᵀ * diagonal c₂ * Z * covMat).trace`. -/
theorem expectedCost_quadraticCost_eq_analytic (c₁ c₂ z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) {Pξ : Measure (Fin p → ℝ)} [IsProbabilityMeasure Pξ]
    (hLp : ∀ k : Fin p, MemLp (fun ξ : Fin p → ℝ ↦ ξ k) 2 Pξ)
    (hmean : ∀ k : Fin p, ∫ ξ, ξ k ∂Pξ = 0) :
    expectedCost (quadraticCost c₁ c₂) Pξ z Z =
      analyticQuadraticExpectedCost c₁ c₂
        (Matrix.of fun j k : Fin p ↦ ∫ ξ, ξ j * ξ k ∂Pξ) z Z := by
  rw [expectedCost_def, analyticQuadraticExpectedCost_def]
  simp_rw [quadraticCost_affineRecourse_expand c₁ c₂ z Z]
  set a : Fin p → ℝ := fun k ↦ ∑ i : Fin n, (c₁ i + 2 * c₂ i * z i) * Z i k
  set M : Matrix (Fin p) (Fin p) ℝ := Zᵀ * Matrix.diagonal c₂ * Z
  have hInt1 : ∀ k : Fin p, Integrable (fun ξ : Fin p → ℝ ↦ a k * ξ k) Pξ := fun k ↦
    ((hLp k).integrable one_le_two).const_mul (a k)
  have hInt2 : ∀ j k : Fin p, Integrable (fun ξ : Fin p → ℝ ↦ M j k * (ξ j * ξ k)) Pξ :=
    fun j k ↦ ((hLp j).integrable_mul (hLp k)).const_mul (M j k)
  have hIntLin : Integrable (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, a k * ξ k) Pξ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hInt1 k
  have hIntQuad : Integrable (fun ξ : Fin p → ℝ ↦ ∑ j : Fin p, ∑ k : Fin p, M j k * (ξ j * ξ k))
      Pξ :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hInt2 j k
  rw [integral_add ((integrable_const _).fun_add hIntLin) hIntQuad,
    integral_add (integrable_const _) hIntLin, integral_const, probReal_univ, one_smul]
  have hlin0 : ∫ ξ, (∑ k : Fin p, a k * ξ k) ∂Pξ = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hInt1 k]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hmean k, mul_zero]
  have hquad_tr :
      ∫ ξ, (∑ j : Fin p, ∑ k : Fin p, M j k * (ξ j * ξ k)) ∂Pξ =
        (M * Matrix.of fun j k : Fin p ↦ ∫ ξ, ξ j * ξ k ∂Pξ).trace := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hInt2 j k]
    simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hInt2 j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    have hsymm : ∫ ξ, ξ j * ξ k ∂Pξ = ∫ ξ, ξ k * ξ j ∂Pξ := by
      congr 1; ext ξ; ring
    rw [hsymm]
  rw [hlin0, add_zero, hquad_tr]

/-- Specialization of the expected quadratic cost reformulation to i.i.d. centered Laplace noise
`piqLaplaceNoise p b` (`0 < b`), whose covariance matrix is `(2 * b ^ 2) • 1`. -/
theorem expectedCost_quadraticCost_piqLaplaceNoise (c₁ c₂ z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) {b : ℝ} (hb : 0 < b) :
    expectedCost (quadraticCost c₁ c₂) (piqLaplaceNoise p b) z Z =
      analyticQuadraticExpectedCost c₁ c₂ ((2 * b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) z Z := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  rw [piqLaplaceNoise_def, InformationTheory.laplacePiMeasure_def]
  simp_rw [Pi.zero_apply]
  have hLp : ∀ k : Fin p, MemLp (fun ξ : Fin p → ℝ ↦ ξ k) 2
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.laplaceMeasure 0 b) :=
    fun k ↦ memLp_eval_pi (fun _ ↦ memLp_id_laplaceZero) k
  have hmean1 : ∀ _ : Fin p, ∫ x, x ∂TauCeti.Probability.laplaceMeasure 0 b = 0 :=
    fun _ ↦ TauCeti.Probability.integral_id_laplaceMeasure hb 0
  have hmean : ∀ k : Fin p,
      ∫ ξ, ξ k ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.laplaceMeasure 0 b) = 0 :=
    fun k ↦ by rw [integral_eval_pi k, hmean1 k]
  rw [expectedCost_quadraticCost_eq_analytic c₁ c₂ z Z hLp hmean]
  congr 1
  ext j k
  rw [Matrix.of_apply, integral_mul_eval_pi_eq_diagonal (fun _ ↦ memLp_id_laplaceZero) hmean1 j k]
  have hvar : ∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 b = 2 * b ^ 2 := by
    simpa using InformationTheory.integral_sq_sub_laplaceMeasure hb 0
  by_cases hjk : j = k
  · subst hjk; simp [hvar]
  · simp [hjk]

/-- Refutation of the Section 4 ("Objective function reformulation") prose claim (`arxiv.tex:549`)
that $\Sigma_{ii} = \lambda$ for Laplace perturbations $\mathrm{Lap}(\lambda)^p$: the true
coordinate variance is $2 b^2$, which differs from $b$ whenever $b \ne 1 / 2$ (for example
$2 \ne 1$ at $b = 1$). -/
theorem not_variance_laplaceMeasure_eq_scale :
    ∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (1 : ℝ) ≠ (1 : ℝ) ∧
      ∀ {b : ℝ}, 0 < b →
        (∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 b = b ↔ b = 1 / 2) := by
  have hvar : ∀ {b : ℝ}, 0 < b →
      ∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 b = 2 * b ^ 2 := fun {b} hb ↦ by
    simpa using InformationTheory.integral_sq_sub_laplaceMeasure hb 0
  refine ⟨by rw [hvar zero_lt_one]; norm_num, fun {b} hb ↦ ?_⟩
  rw [hvar hb]
  constructor
  · intro h
    have hfac : b * (2 * b - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | h2
    · exact absurd rfl hb.ne'
    · linarith
  · rintro rfl; norm_num

/-- Specialization of the expected quadratic cost reformulation to isotropic centered Gaussian noise
`isotropicGaussianNoise p σ`, whose covariance matrix is `(σ ^ 2) • 1`. -/
theorem expectedCost_quadraticCost_isotropicGaussianNoise (c₁ c₂ z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    expectedCost (quadraticCost c₁ c₂) (isotropicGaussianNoise p σ) z Z =
      analyticQuadraticExpectedCost c₁ c₂ ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) z Z := by
  rw [isotropicGaussianNoise_eq_pi]
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hLp : ∀ k : Fin p, MemLp (fun ξ : Fin p → ℝ ↦ ξ k) 2
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 v) :=
    fun k ↦ memLp_eval_pi (fun _ ↦ memLp_id_gaussianZero σ) k
  have hmean1 : ∀ _ : Fin p, ∫ x, x ∂gaussianReal 0 v = 0 :=
    fun _ ↦ integral_id_gaussianReal
  have hmean : ∀ k : Fin p,
      ∫ ξ, ξ k ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 v) = 0 :=
    fun k ↦ by rw [integral_eval_pi k, hmean1 k]
  rw [expectedCost_quadraticCost_eq_analytic c₁ c₂ z Z hLp hmean]
  congr 1
  ext j k
  rw [Matrix.of_apply,
    integral_mul_eval_pi_eq_diagonal (fun _ ↦ memLp_id_gaussianZero σ) hmean1 j k]
  have hvar : ∫ x, x ^ 2 ∂gaussianReal 0 v = σ ^ 2 := by
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v)
      aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal] at h
    exact h.symm
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.diagonal_apply_eq, hvar]
    simp
  · simp [hjk]

/-- **Section 4 ("Objective function reformulation") affine cost reformulation**: under any centered
integrable noise law `Pξ`, the expected value of an affine cost `c(w) = c₁ ⬝ᵥ w + c₀` reduces to
`c₁ ⬝ᵥ z + c₀`. -/
theorem expectedCost_affine_eq (c₁ z : Fin n → ℝ) (c₀ : ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    {Pξ : Measure (Fin p → ℝ)} [IsProbabilityMeasure Pξ]
    (hInt : ∀ k : Fin p, Integrable (fun ξ : Fin p → ℝ ↦ ξ k) Pξ)
    (hmean : ∀ k : Fin p, ∫ ξ, ξ k ∂Pξ = 0) :
    expectedCost (fun w ↦ c₁ ⬝ᵥ w + c₀) Pξ z Z = c₁ ⬝ᵥ z + c₀ := by
  rw [expectedCost_def]
  have hexp : ∀ ξ : Fin p → ℝ,
      c₁ ⬝ᵥ affineRecourse z Z ξ + c₀ =
        (c₁ ⬝ᵥ z + c₀) + ∑ k : Fin p, (∑ i : Fin n, c₁ i * Z i k) * ξ k := by
    intro ξ
    rw [affineRecourse_apply, dotProduct_add]
    have hdot : c₁ ⬝ᵥ (Z *ᵥ ξ) = ∑ k : Fin p, (∑ i : Fin n, c₁ i * Z i k) * ξ k := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  simp_rw [hexp]
  have hsumInt : ∀ k : Fin p,
      Integrable (fun ξ : Fin p → ℝ ↦ (∑ i : Fin n, c₁ i * Z i k) * ξ k) Pξ :=
    fun k ↦ (hInt k).const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun k _ ↦ hsumInt k),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun k _ ↦ hsumInt k]
  have hzero : ∑ k : Fin p, ∫ ξ, (∑ i : Fin n, c₁ i * Z i k) * ξ k ∂Pξ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hmean k, mul_zero]
  rw [hzero, add_zero]

/-- **Section 4 ("Objective function reformulation") linear cost reformulation**: under any centered
integrable noise law `Pξ`, the expected value of a linear cost `c(w) = c₁ ⬝ᵥ w` reduces to
`c₁ ⬝ᵥ z`. -/
theorem expectedCost_linear_eq (c₁ z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    {Pξ : Measure (Fin p → ℝ)} [IsProbabilityMeasure Pξ]
    (hInt : ∀ k : Fin p, Integrable (fun ξ : Fin p → ℝ ↦ ξ k) Pξ)
    (hmean : ∀ k : Fin p, ∫ ξ, ξ k ∂Pξ = 0) :
    expectedCost (fun w ↦ c₁ ⬝ᵥ w) Pξ z Z = c₁ ⬝ᵥ z := by
  simpa using expectedCost_affine_eq c₁ z 0 Z hInt hmean

end ObjectiveReformulation

/-! ### 2. Section 4 ("Sample approximation"): Rectangular sample approximation and Theorem 6 -/

section SampleApproximation

variable {m ell n p : ℕ}

/-- **Equation `(6)` deterministic box–vertex equivalence**: for `lower ≤ upper`, robust
satisfaction of `A (z + Z ξ) ≤ b` over the entire hyperrectangle `Set.Icc lower upper` is
equivalent to the `2 ^ p` deterministic linear inequalities at the box vertices
`ChanceConstrained.boxVertex lower upper v`. -/
theorem forall_mem_Icc_affineRecourse_le_iff_boxVertex {lower upper : Fin p → ℝ}
    (hle : lower ≤ upper) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    (∀ ξ ∈ Set.Icc lower upper, A *ᵥ affineRecourse z Z ξ ≤ b) ↔
      ∀ v : Fin p → Bool,
        A *ᵥ z ≤ b - A *ᵥ (Z *ᵥ ChanceConstrained.boxVertex lower upper v) := by
  simpa only [affineRecourse_apply] using
    ChanceConstrained.forall_mem_Icc_mulVec_affine_le_iff_forall_boxVertex hle A z Z b

/-- **Sufficiency of the `2 ^ p` vertex constraints for joint chance-constraint feasibility**:
if `Set.Icc lower upper` has `Pξ`-probability at least `1 - η` and `(z, Z)` satisfies all `2 ^ p`
vertex linear inequalities, then `(z, Z)` is `ChanceConstrained.IsMeasureJCCFeasible`. -/
theorem isMeasureJCCFeasible_of_boxVertex_affine {Pξ : Measure (Fin p → ℝ)} [IsFiniteMeasure Pξ]
    {lower upper : Fin p → ℝ} (hle : lower ≤ upper) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) {η : ℝ}
    (hmass : 1 - η ≤ Pξ.real (Set.Icc lower upper))
    (hvert : ∀ v : Fin p → Bool,
      A *ᵥ z ≤ b - A *ᵥ (Z *ᵥ ChanceConstrained.boxVertex lower upper v)) :
    ChanceConstrained.IsMeasureJCCFeasible Pξ (affineInequalityConstraint A b) η (z, Z) := by
  rw [ChanceConstrained.isMeasureJCCFeasible_iff]
  have hev : ChanceConstrained.jointSatisfiedEvent (affineInequalityConstraint A b) (z, Z) =
      {ξ : Fin p → ℝ | A *ᵥ (z + Z *ᵥ ξ) ≤ b} := by
    ext ξ
    simp [Pi.le_def]
  rw [hev]
  exact ChanceConstrained.measureReal_mulVec_affine_ge_of_boxVertex hle A z Z b hmass hvert

/-- **Sharpness counterexample to bidirectional `≡` in Equation `(6)`**: in 1D under standard
Gaussian noise `isotropicGaussianNoise 1 1` with `η = 1 / 2`, `A = 1`, `Z = 1`, `z = 0`, `b = 0`,
and the box `[-2, 2]` (which has probability mass strictly larger than `1 / 2`), `(z, Z)` is
jointly chance-constrained feasible (`P(ξ ≤ 0) = 1 / 2 = 1 - η`), yet violates the vertex
inequality at `v = true` (`0 ≤ 0 - 2`). -/
theorem not_boxVertex_necessary_for_jcc :
    let Pξ := isotropicGaussianNoise 1 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    let z : Fin 1 → ℝ := 0
    let b : Fin 1 → ℝ := 0
    let lower : Fin 1 → ℝ := fun _ ↦ -2
    let upper : Fin 1 → ℝ := fun _ ↦ 2
    lower ≤ upper ∧
      ChanceConstrained.IsMeasureJCCFeasible Pξ (affineInequalityConstraint A b) (1 / 2) (z, Z) ∧
      ¬ (∀ v : Fin 1 → Bool,
          A *ᵥ z ≤ b - A *ᵥ (Z *ᵥ ChanceConstrained.boxVertex lower upper v)) := by
  intro Pξ A Z z b lower upper
  refine ⟨fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [ChanceConstrained.isMeasureJCCFeasible_iff]
    have hev : ChanceConstrained.jointSatisfiedEvent (affineInequalityConstraint A b) (z, Z) =
        (Function.eval (0 : Fin 1)) ⁻¹' Set.Iic 0 := by
      ext ξ
      simp [A, Z, z, b, Fin.forall_fin_one]
    rw [hev, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic]
    have hmap : Pξ.map (Function.eval (0 : Fin 1)) = gaussianReal 0 1 := by
      dsimp only [Pξ]
      rw [isotropicGaussianNoise_eq_pi, (measurePreserving_eval _ 0).map_eq]
      congr 1
      apply NNReal.coe_injective
      norm_num
    rw [hmap, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  · intro h
    have h0 := h (fun _ ↦ true) 0
    simp [A, Z, z, b, upper] at h0
    linarith

/-- **Theorem 6 (Margellos–Goulart–Lygeros, 2014) — joint chance-constraint confidence**: for
`[NeZero p]`, `η, β ∈ (0, 1)`, and `N ≥ margellosSampleBound p η β`, enforcing the `2 ^ p` vertex
inequalities of the sample bounding box implies `IsMeasureJCCFeasible` with `Pξ^N`-confidence at
least `1 - β` over `N` i.i.d. draws from `Pξ`. -/
theorem margellos_sample_jcc_confidence [NeZero p] {N : ℕ}
    (Pξ : Measure (Fin p → ℝ)) [IsProbabilityMeasure Pξ]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (z : (Fin N → Fin p → ℝ) → Fin n → ℝ) (Z : (Fin N → Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    {η β : ℝ} (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hN_bound : ChanceConstrained.margellosSampleBound p η β ≤ N)
    (hN : 0 < N := ChanceConstrained.pos_of_margellosSampleBound
      (Nat.pos_of_ne_zero NeZero.out) hη hβ hN_bound) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ Pξ).real
      {ω : Fin N → Fin p → ℝ |
        (∀ v : Fin p → Bool,
          A *ᵥ z ω ≤ b - A *ᵥ (Z ω *ᵥ ChanceConstrained.boxVertex
            (ChanceConstrained.sampleBoxLower hN ω)
            (ChanceConstrained.sampleBoxUpper hN ω) v)) →
          ChanceConstrained.IsMeasureJCCFeasible Pξ
            (affineInequalityConstraint A b) η (z ω, Z ω)} := by
  have hcard : Fintype.card (Fin p) = p := Fintype.card_fin p
  have hcov := ChanceConstrained.measureReal_sampleBoundingBox_ge_one_sub_beta Pξ hη hβ
    (by rwa [hcard]) hN
  refine hcov.trans (measureReal_mono fun ω hmass hvertω ↦ ?_)
  change 1 - η ≤ Pξ.real (ChanceConstrained.sampleBoundingBox hN ω) at hmass
  rw [ChanceConstrained.sampleBoundingBox_def] at hmass
  exact isMeasureJCCFeasible_of_boxVertex_affine
    (ChanceConstrained.sampleBoxLower_le_sampleBoxUpper hN ω) A b (z ω) (Z ω) hmass hvertω

/-- **Theorem 6 (Margellos–Goulart–Lygeros, 2014) — full chance-constrained feasibility
confidence**: on every sample `ω` for which `(z ω, Z ω)` satisfies the `2 ^ p` sample-box vertex
inequalities, `Z ω ∈ Q`, and the balance equations `G (z ω) = d`, `G (Z ω) = 0`, the decision
rule satisfies `IsChanceConstrainedFeasible` with `Pξ^N`-confidence at least `1 - β`. -/
theorem margellos_sample_chanceConstrainedFeasible_confidence [NeZero p] {N : ℕ}
    (P : BaseProblem m ell n) (d : Fin ell → ℝ) (Q : Set (Matrix (Fin n) (Fin p) ℝ))
    (Pξ : Measure (Fin p → ℝ)) [IsProbabilityMeasure Pξ]
    (z : (Fin N → Fin p → ℝ) → Fin n → ℝ) (Z : (Fin N → Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    {η β : ℝ} (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hN_bound : ChanceConstrained.margellosSampleBound p η β ≤ N)
    (hN : 0 < N := ChanceConstrained.pos_of_margellosSampleBound
      (Nat.pos_of_ne_zero NeZero.out) hη hβ hN_bound) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ Pξ).real
      {ω : Fin N → Fin p → ℝ |
        ((∀ v : Fin p → Bool,
          P.ineqMat *ᵥ z ω ≤ P.ineqRhs - P.ineqMat *ᵥ (Z ω *ᵥ ChanceConstrained.boxVertex
            (ChanceConstrained.sampleBoxLower hN ω)
            (ChanceConstrained.sampleBoxUpper hN ω) v)) ∧
          Z ω ∈ Q ∧ SatisfiesBalanceEquations P.eqMat d (z ω) (Z ω)) →
          IsChanceConstrainedFeasible P d Q Pξ η (z ω) (Z ω)} := by
  refine (margellos_sample_jcc_confidence Pξ P.ineqMat P.ineqRhs z Z hη hβ hN_bound hN).trans
    (measureReal_mono fun ω hjcc ⟨hvertω, hQω, hbalω⟩ ↦ ?_)
  rw [isChanceConstrainedFeasible_iff]
  refine ⟨hQω, hjcc hvertω, Filter.Eventually.of_forall fun ξ ↦ ?_⟩
  rcases (satisfiesBalanceEquations_iff).mp hbalω with ⟨hGz, hGZ⟩
  rw [affineRecourse_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, hGz, hGZ, Matrix.zero_mulVec,
    add_zero]

end SampleApproximation

/-! ### 3. Section 4 ("Analytic reformulation"): Analytic SOCP reformulation and Bonferroni bound -/

section AnalyticReformulation

variable {m ell n p : ℕ}

private lemma row_affineRecourse_eq (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) (i : Fin m) :
    (A *ᵥ affineRecourse z Z ξ) i = (A *ᵥ z) i + ∑ k : Fin p, (A * Z) i k * ξ k := by
  rw [affineRecourse_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
  rfl

/-- **Section 4 ("Analytic reformulation") symmetric unimodal SOCP guarantee (Equation `(7)`)**: for
independent symmetric unimodal zero-mean coordinates `μ k` with finite second moments and
`covSqrt = diagonal (fun k ↦ √(∫ x, x ^ 2 ∂μ k))`, satisfying `SatisfiesAnalyticSOCP` with
Gauss's safety factor `gaussSafetyFactor (ηBar i) = √(2 / (9 * ηBar i))` (`0 < ηBar i`) implies
each individual chance constraint with probability at least `1 - ηBar i`. On `0 < ηBar i ≤ 1 / 6`,
this strictly tightens Cantelli's bound by `gaussSafetyFactor_le_cantelli_of_le_one_sixth`. -/
theorem individual_cc_of_satisfiesAnalyticSOCP_gauss (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    {μ : Fin p → Measure ℝ} (hμ : ∀ k, ProbabilityTheory.IsSymmetricUnimodalZero (μ k))
    (hLp : ∀ k, MemLp id 2 (μ k)) {ηBar : Fin m → ℝ} (hη : ∀ i, 0 < ηBar i)
    (hsocp : SatisfiesAnalyticSOCP A b
      (Matrix.diagonal fun k ↦ Real.sqrt (∫ x, x ^ 2 ∂μ k))
      (fun i ↦ ProbabilityTheory.gaussSafetyFactor (ηBar i)) z Z) :
    ∀ i : Fin m,
      1 - ηBar i ≤ (Measure.pi μ).real {ξ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i} := by
  intro i
  have hi := (satisfiesAnalyticSOCP_iff).mp hsocp i
  have hnorm :
      l2VecNorm (fun k : Fin p ↦
          ((A * Z * Matrix.diagonal fun r ↦ Real.sqrt (∫ x, x ^ 2 ∂μ r)) i k)) =
        Real.sqrt (∑ k : Fin p, (A * Z) i k ^ 2 * ∫ x, x ^ 2 ∂μ k) := by
    rw [l2VecNorm_eq_sqrt_sum_sq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg x)]
  rw [hnorm] at hi
  have hset : {ξ : Fin p → ℝ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i} =
      {ξ : Fin p → ℝ | ((A *ᵥ z) i - b i) + ∑ k : Fin p, (A * Z) i k * ξ k ≤ 0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, row_affineRecourse_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact ProbabilityTheory.measureReal_halfspace_pi_ge_of_gaussSafetyFactor hμ hLp
    (fun k ↦ (A * Z) i k) (hη i) (by linarith)

/-- Specialization of `individual_cc_of_satisfiesAnalyticSOCP_gauss` to i.i.d. centered Laplace
noise `piqLaplaceNoise p b` (`0 < b`) with `covSqrt = (√2 * b) • 1`. -/
theorem individual_cc_of_satisfiesAnalyticSOCP_piqLaplaceNoise (A : Matrix (Fin m) (Fin n) ℝ)
    (rhs : Fin m → ℝ) (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    {b : ℝ} (hb : 0 < b) {ηBar : Fin m → ℝ} (hη : ∀ i, 0 < ηBar i)
    (hsocp : SatisfiesAnalyticSOCP A rhs
      ((Real.sqrt 2 * b) • (1 : Matrix (Fin p) (Fin p) ℝ))
      (fun i ↦ ProbabilityTheory.gaussSafetyFactor (ηBar i)) z Z) :
    ∀ i : Fin m,
      1 - ηBar i ≤ (piqLaplaceNoise p b).real {ξ | (A *ᵥ affineRecourse z Z ξ) i ≤ rhs i} := by
  rw [piqLaplaceNoise_def, InformationTheory.laplacePiMeasure_def]
  have hdiag : ((Real.sqrt 2 * b) • (1 : Matrix (Fin p) (Fin p) ℝ)) =
      Matrix.diagonal fun _ : Fin p ↦
        Real.sqrt (∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 b) := by
    have hmom : ∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 b = 2 * b ^ 2 := by
      simpa using InformationTheory.integral_sq_sub_laplaceMeasure hb 0
    have hsq : Real.sqrt (2 * b ^ 2) = Real.sqrt 2 * b := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hb.le]
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [hmom, hsq]
    · simp [hjk]
  rw [hdiag] at hsocp
  exact individual_cc_of_satisfiesAnalyticSOCP_gauss A rhs z Z
    (fun _ ↦ ProbabilityTheory.IsSymmetricUnimodalZero.of_laplaceMeasure hb)
    (fun _ ↦ memLp_id_laplaceZero) hη hsocp

private lemma map_linear_isotropicGaussianNoise (w : Fin p → ℝ) (σ : ℝ) :
    (isotropicGaussianNoise p σ).map (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, w k * ξ k) =
      gaussianReal 0 (NNReal.mk ((σ * l2VecNorm w) ^ 2) (sq_nonneg _)) := by
  rw [isotropicGaussianNoise_eq_pi]
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let ν : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ gaussianReal 0 v
  have hind : iIndepFun (fun k (ξ : Fin p → ℝ) ↦ w k * ξ k) ν :=
    (iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).comp
      (fun k x ↦ w k * x) fun _ ↦ by fun_prop
  have hlaw : ∀ k : Fin p,
      HasLaw (fun ξ : Fin p → ℝ ↦ w k * ξ k)
        (gaussianReal 0 (NNReal.mk (w k ^ 2) (sq_nonneg _) * v)) ν := fun k ↦ by
    refine ⟨(measurable_const.mul (measurable_pi_apply k)).aemeasurable, ?_⟩
    have hcomp : (fun ξ : Fin p → ℝ ↦ w k * ξ k) = (fun x : ℝ ↦ w k * x) ∘ Function.eval k := rfl
    rw [hcomp, ← Measure.map_map (μ := ν) (g := fun x : ℝ ↦ w k * x) (f := Function.eval k)
      (by fun_prop) (measurable_pi_apply k),
      (measurePreserving_eval _ k).map_eq, gaussianReal_map_const_mul, mul_zero]
  have hfin : ∀ s : Finset (Fin p),
      HasLaw (∑ k ∈ s, fun ξ : Fin p → ℝ ↦ w k * ξ k)
        (gaussianReal 0 (∑ k ∈ s, (NNReal.mk (w k ^ 2) (sq_nonneg _) * v))) ν := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert k s hks ih =>
      have hk_ind : IndepFun (∑ j ∈ s, fun ξ : Fin p → ℝ ↦ w j * ξ j)
          (fun ξ : Fin p → ℝ ↦ w k * ξ k) ν :=
        hind.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hlaw j).aemeasurable) hks
      have hadd := hk_ind.symm.hasLaw_add (hlaw k) ih
      rw [gaussianReal_conv_gaussianReal, zero_add] at hadd
      simpa only [Finset.sum_insert hks] using hadd
  have hfun : (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, w k * ξ k) =
      ∑ k : Fin p, fun ξ : Fin p → ℝ ↦ w k * ξ k := by
    ext ξ; simp [Finset.sum_apply]
  rw [hfun, (hfin Finset.univ).map_eq]
  congr 1
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, v, l2VecNorm_eq_sqrt_sum_sq, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Section 4 ("Analytic reformulation") exact Gaussian quantile SOCP equivalence (Eq. `(7)`)**:
for `0 < σ`, `covSqrt = σ • 1`, and `ηBar i ∈ (0, 1)`, the second-order cone constraints with
safety parameter `f(1 - ηBar i) = (gaussianReal 0 1).quantile (1 - ηBar i)` are **necessary and
sufficient** for the individual chance constraints under `isotropicGaussianNoise p σ`. -/
theorem satisfiesAnalyticSOCP_gaussian_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ηBar : Fin m → ℝ} (hη : ∀ i, ηBar i ∈ Set.Ioo 0 1) :
    SatisfiesAnalyticSOCP A b (σ • (1 : Matrix (Fin p) (Fin p) ℝ))
      (fun i ↦ (gaussianReal 0 1).quantile (1 - ηBar i)) z Z ↔
      ∀ i : Fin m,
        1 - ηBar i ≤
          (isotropicGaussianNoise p σ).real {ξ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i} := by
  rw [satisfiesAnalyticSOCP_iff]
  refine forall_congr' fun i ↦ ?_
  have ht0 : 0 < 1 - ηBar i := sub_pos.mpr (hη i).2
  have ht1 : 1 - ηBar i < 1 := sub_lt_self 1 (hη i).1
  let w : Fin p → ℝ := fun k ↦ (A * Z) i k
  let r : ℝ := σ * l2VecNorm w
  have hr_nonneg : 0 ≤ r := mul_nonneg hσ.le (l2VecNorm_nonneg w)
  have hnorm_eq :
      l2VecNorm (fun k : Fin p ↦ ((A * Z * (σ • (1 : Matrix (Fin p) (Fin p) ℝ))) i k)) = r := by
    rw [Matrix.mul_smul, Matrix.mul_one, l2VecNorm_eq_sqrt_sum_sq]
    dsimp only [r]
    rw [l2VecNorm_eq_sqrt_sum_sq]
    simp only [Matrix.smul_apply, smul_eq_mul, w, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hL_meas : Measurable (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, w k * ξ k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hset : {ξ : Fin p → ℝ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i} =
      (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, w k * ξ k) ⁻¹' Set.Iic (b i - (A *ᵥ z) i) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, row_affineRecourse_eq, w]
    constructor <;> intro h <;> linarith
  rw [hnorm_eq, hset, ← map_measureReal_apply hL_meas measurableSet_Iic,
    map_linear_isotropicGaussianNoise w σ, ← cdf_eq_real]
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · have hvar0 : NNReal.mk (r ^ 2) (sq_nonneg r) = 0 := by
      apply NNReal.coe_injective; simp [← hr0]
    rw [← hr0, hvar0, TauCeti.Probability.cdf_gaussianReal_zero, mul_zero, sub_zero]
    by_cases hle : (0 : ℝ) ≤ b i - (A *ᵥ z) i
    · simp only [hle, ↓reduceIte]
      exact ⟨fun _ ↦ ht1.le, fun _ ↦ by linarith⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨fun h ↦ absurd (by linarith : (0 : ℝ) ≤ b i - (A *ᵥ z) i) hle,
        fun h ↦ absurd h (not_le_of_gt ht0)⟩
  · have hv_ne : NNReal.mk (r ^ 2) (sq_nonneg r) ≠ 0 := by
      intro h
      have h0 : r ^ 2 = 0 := congrArg NNReal.toReal h
      exact hr_pos.ne' (sq_eq_zero_iff.mp h0)
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, sub_zero]
    have hsqrt : Real.sqrt ((NNReal.mk (r ^ 2) (sq_nonneg r) : ℝ≥0) : ℝ) = r :=
      Real.sqrt_sq hr_pos.le
    rw [hsqrt, ← Measure.quantile_le_iff (gaussianReal 0 1) ht0 ht1, le_div_iff₀ hr_pos]
    constructor <;> intro h <;> linarith

/-- **Bonferroni union bound for joint chance-constraint feasibility**: if individual chance
constraints hold at levels `1 - ηBar i` with `∑ i, ηBar i ≤ η`, then the joint chance constraint
holds at level `1 - η`. -/
theorem isMeasureJCCFeasible_of_individual_sum_le (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) {Pξ : Measure (Fin p → ℝ)}
    [IsProbabilityMeasure Pξ] {ηBar : Fin m → ℝ} {η : ℝ}
    (hind : ∀ i : Fin m, 1 - ηBar i ≤ Pξ.real {ξ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i})
    (hsum : ∑ i : Fin m, ηBar i ≤ η) :
    ChanceConstrained.IsMeasureJCCFeasible Pξ (affineInequalityConstraint A b) η (z, Z) := by
  rw [ChanceConstrained.isMeasureJCCFeasible_iff]
  have hmeas_i : ∀ i : Fin m,
      MeasurableSet {ξ : Fin p → ℝ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i} :=
    fun i ↦ by
      simp_rw [row_affineRecourse_eq]
      exact measurableSet_le
        (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul (measurable_pi_apply k)))
        measurable_const
  have hev : ChanceConstrained.jointSatisfiedEvent (affineInequalityConstraint A b) (z, Z) =
      (⋃ i : Fin m, {ξ : Fin p → ℝ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i}ᶜ)ᶜ := by
    ext ξ
    simp
  rw [hev, probReal_compl_eq_one_sub (MeasurableSet.iUnion fun i ↦ (hmeas_i i).compl)]
  have hunion : Pξ.real (⋃ i : Fin m, {ξ : Fin p → ℝ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i}ᶜ) ≤
      ∑ i : Fin m, ηBar i := by
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [probReal_compl_eq_one_sub (hmeas_i i)]
    linarith [hind i]
  linarith

/-- **Full analytic SOCP feasibility certificate**: combining `SatisfiesAnalyticSOCP` under Gauss's
safety factor with Bonferroni budget `∑ i, ηBar i ≤ η`, recourse admissibility `Z ∈ Q`, and
deterministic balance equations `SatisfiesBalanceEquations` yields `IsChanceConstrainedFeasible`. -/
theorem isChanceConstrainedFeasible_of_satisfiesAnalyticSOCP_gauss (P : BaseProblem m ell n)
    (d : Fin ell → ℝ) (Q : Set (Matrix (Fin n) (Fin p) ℝ))
    {μ : Fin p → Measure ℝ} (hμ : ∀ k, ProbabilityTheory.IsSymmetricUnimodalZero (μ k))
    (hLp : ∀ k, MemLp id 2 (μ k)) {ηBar : Fin m → ℝ} {η : ℝ}
    (hη : ∀ i, 0 < ηBar i) (hsum : ∑ i : Fin m, ηBar i ≤ η)
    {z : Fin n → ℝ} {Z : Matrix (Fin n) (Fin p) ℝ}
    (hQ : Z ∈ Q) (hbal : SatisfiesBalanceEquations P.eqMat d z Z)
    (hsocp : SatisfiesAnalyticSOCP P.ineqMat P.ineqRhs
      (Matrix.diagonal fun k ↦ Real.sqrt (∫ x, x ^ 2 ∂μ k))
      (fun i ↦ ProbabilityTheory.gaussSafetyFactor (ηBar i)) z Z) :
    IsChanceConstrainedFeasible P d Q (Measure.pi μ) η z Z := by
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hμ k).isProbabilityMeasure
  rw [isChanceConstrainedFeasible_iff]
  refine ⟨hQ, isMeasureJCCFeasible_of_individual_sum_le P.ineqMat P.ineqRhs z Z
    (individual_cc_of_satisfiesAnalyticSOCP_gauss P.ineqMat P.ineqRhs z Z hμ hLp hη hsocp) hsum,
    Filter.Eventually.of_forall fun ξ ↦ ?_⟩
  rcases (satisfiesBalanceEquations_iff).mp hbal with ⟨hGz, hGZ⟩
  rw [affineRecourse_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, hGz, hGZ, Matrix.zero_mulVec,
    add_zero]

/-- **Sharpness counterexample to unadjusted `ηBar = η` (Section 4, "Analytic reformulation")**:
on `m = 2, p = 2` under standard Gaussian noise `isotropicGaussianNoise 2 1`, setting
`ηBar = fun _ ↦ η` for any `η ∈ (0, 1)` satisfies both individual chance constraints with exact
probability `1 - η`, yet the joint satisfaction probability equals `(1 - η) ^ 2 < 1 - η`, failing
`IsMeasureJCCFeasible`. -/
theorem not_jcc_of_uniform_individual_eta {η : ℝ} (hη : η ∈ Set.Ioo 0 1) :
    let Pξ := isotropicGaussianNoise 2 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
    let z : Fin 2 → ℝ := 0
    let b : Fin 2 → ℝ := fun _ ↦ (gaussianReal 0 1).quantile (1 - η)
    (∀ i : Fin 2, Pξ.real {ξ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i} = 1 - η) ∧
      Pξ.real (ChanceConstrained.jointSatisfiedEvent (affineInequalityConstraint A b) (z, Z)) =
        (1 - η) ^ 2 ∧
      ¬ ChanceConstrained.IsMeasureJCCFeasible Pξ (affineInequalityConstraint A b) η (z, Z) := by
  intro Pξ A Z z b
  have ht0 : 0 < 1 - η := sub_pos.mpr hη.2
  have ht1 : 1 - η < 1 := sub_lt_self 1 hη.1
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_q :
      (gaussianReal 0 1).real (Set.Iic ((gaussianReal 0 1).quantile (1 - η))) = 1 - η := by
    rw [← cdf_eq_real, Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) ht0 ht1]
  have h1 : ∀ i : Fin 2, Pξ.real {ξ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i} = 1 - η := by
    intro i
    have hset : {ξ : Fin 2 → ℝ | (A *ᵥ affineRecourse z Z ξ) i ≤ b i} =
        (Function.eval i) ⁻¹' Set.Iic (b i) := by
      ext ξ; simp [A, Z, z, affineRecourse_apply]
    have hmap : Pξ.map (Function.eval i) = gaussianReal 0 1 := by
      dsimp only [Pξ]
      rw [isotropicGaussianNoise_eq_pi, (measurePreserving_eval _ i).map_eq]
      congr 1
      apply NNReal.coe_injective
      norm_num
    rw [hset, ← map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic, hmap]
    exact hcdf_q
  have h2 : Pξ.real (ChanceConstrained.jointSatisfiedEvent (affineInequalityConstraint A b) (z, Z))
      = (1 - η) ^ 2 := by
    have hev : ChanceConstrained.jointSatisfiedEvent (affineInequalityConstraint A b) (z, Z) =
        Set.univ.pi fun _ : Fin 2 ↦ Set.Iic ((gaussianReal 0 1).quantile (1 - η)) := by
      ext ξ
      simp [A, Z, z, b, Pi.le_def]
    dsimp only [Pξ]
    rw [hev, measureReal_def, isotropicGaussianNoise_eq_pi, Measure.pi_pi]
    have h1eq : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by
      apply NNReal.coe_injective; norm_num
    rw [h1eq]
    simp only [Fin.prod_univ_two, ENNReal.toReal_mul, ← measureReal_def, hcdf_q, sq]
  refine ⟨h1, h2, ?_⟩
  rw [ChanceConstrained.isMeasureJCCFeasible_iff, h2]
  nlinarith

end AnalyticReformulation

/-! ### 4. Section 5: Variance-aware objectives, convexity, and Equation `(9)` repair -/

section VarianceControl

variable {n p : ℕ}

private lemma l2VecNorm_convexOn_univ :
    ConvexOn ℝ (Set.univ : Set (Fin p → ℝ)) (fun v : Fin p → ℝ ↦ l2VecNorm v) := by
  have heq : (fun v : Fin p → ℝ ↦ l2VecNorm v) =
      (norm : EuclideanSpace ℝ (Fin p) → ℝ) ∘
        (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap := by
    ext v; simp [l2VecNorm_def]
  rw [heq]
  simpa using (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin p))).comp_linearMap
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap

/-- **Optimality-loss variance invariance (Section 5)**: subtracting the deterministic optimal base
cost `c zStar` does not change the variance of the realized cost under any probability law `Pξ`. -/
theorem variance_optimalityLoss_eq (c : (Fin n → ℝ) → ℝ) (zStar z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) {Pξ : Measure (Fin p → ℝ)} [IsProbabilityMeasure Pξ]
    (hmeas : AEStronglyMeasurable (fun ξ ↦ c (affineRecourse z Z ξ)) Pξ) :
    ProbabilityTheory.variance (fun ξ ↦ optimalityLoss c zStar z Z ξ) Pξ =
      ProbabilityTheory.variance (fun ξ ↦ c (affineRecourse z Z ξ)) Pξ := by
  have heq : (fun ξ ↦ optimalityLoss c zStar z Z ξ) =
      fun ξ ↦ c (affineRecourse z Z ξ) - c zStar := by
    ext ξ; simp [optimalityLoss_apply, affineRecourse_apply]
  rw [heq]
  exact variance_sub_const hmeas (c zStar)

/-- **Linear cost variance trace identity (Section 5)**: under centered independent coordinates
`Measure.pi μ` with finite second moments and diagonal covariance matrix
`covMat = diagonal (fun k ↦ ∫ x, x ^ 2 ∂μ k)`, the variance of `c₁ ⬝ᵥ (z + Z *ᵥ ξ)` equals
`(Zᵀ * vecMulVec c₁ c₁ * Z * covMat).trace` (with outer product `c₁ c₁ᵀ` rather than
`diagonal c₁ * diagonal c₁`). -/
theorem variance_linear_affineRecourse_eq_trace (c₁ z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) {μ : Fin p → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] (hLp : ∀ k, MemLp id 2 (μ k))
    (hmean : ∀ k, ∫ x, x ∂μ k = 0) :
    ProbabilityTheory.variance (fun ξ ↦ c₁ ⬝ᵥ affineRecourse z Z ξ) (Measure.pi μ) =
      (Zᵀ * Matrix.vecMulVec c₁ c₁ * Z *
        Matrix.diagonal fun k ↦ ∫ x, x ^ 2 ∂μ k).trace := by
  let w : Fin p → ℝ := Zᵀ *ᵥ c₁
  have hfun : (fun ξ : Fin p → ℝ ↦ c₁ ⬝ᵥ affineRecourse z Z ξ) =
      fun ξ ↦ (∑ k : Fin p, w k * ξ k) + c₁ ⬝ᵥ z := by
    ext ξ
    rw [affineRecourse_apply, dotProduct_add, add_comm]
    congr 1
    simp only [w, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hmeas : AEStronglyMeasurable (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, w k * ξ k) (Measure.pi μ) :=
    (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k)).aestronglyMeasurable
  rw [hfun, variance_add_const hmeas (c₁ ⬝ᵥ z)]
  have hsum_fn : (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, w k * ξ k) =
      ∑ k : Fin p, fun ξ : Fin p → ℝ ↦ w k * ξ k := by
    ext ξ; simp [Finset.sum_apply]
  rw [hsum_fn, variance_sum_pi (X := fun k x ↦ w k * x) fun k ↦ (hLp k).const_mul (w k)]
  have hdiag_tr :
      (Zᵀ * Matrix.vecMulVec c₁ c₁ * Z *
          Matrix.diagonal fun k ↦ ∫ x, x ^ 2 ∂μ k).trace =
        ∑ k : Fin p, w k ^ 2 * ∫ x, x ^ 2 ∂μ k := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hw : w k = ∑ i : Fin n, Z i k * c₁ i := by
      simp [w, Matrix.mulVec, dotProduct]
    rw [hw, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiag_tr]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun x : ℝ ↦ w k * x) = fun x ↦ w k * id x from rfl, variance_const_mul,
    variance_of_integral_eq_zero aemeasurable_id (hmean k)]
  rfl

/-- **Algebraic identity connecting the linear variance trace to the SOCP norm** in Equation `(8)`:
`(Zᵀ * vecMulVec c₁ c₁ * Z * covMat).trace = l2VecNorm (covSqrt *ᵥ (Zᵀ *ᵥ c₁)) ^ 2` for
diagonal `covMat = diagonal v` with nonnegative entries and `covSqrt = diagonal (√v_k)`. -/
theorem trace_linear_variance_eq_l2VecNorm_sq (c₁ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    {v : Fin p → ℝ} (hv : ∀ k, 0 ≤ v k) :
    (Zᵀ * Matrix.vecMulVec c₁ c₁ * Z * Matrix.diagonal v).trace =
      l2VecNorm ((Matrix.diagonal fun k ↦ Real.sqrt (v k)) *ᵥ (Zᵀ *ᵥ c₁)) ^ 2 := by
  rw [l2VecNorm_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.mulVec_diagonal]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (hv k)]
  have hw : (Zᵀ *ᵥ c₁) k = ∑ i : Fin n, Z i k * c₁ i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hw, sq, mul_comm _ (v k)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Genuine counterexample to literal `Tr(Zᵀ diag(c₁) diag(c₁) Z Σ)` prose formula** (Section 5,
line 596): on `n = 2, p = 1` under standard Gaussian noise `isotropicGaussianNoise 1 1` with
`c₁ = ![1, 1]` and `Z = ![![1], ![1]]`, the realized linear cost `c₁ ⬝ᵥ (0 + Z *ᵥ ξ) = 2 * ξ 0`
has variance `4 = l2VecNorm (1 *ᵥ (Zᵀ *ᵥ c₁)) ^ 2`, whereas `Tr(Zᵀ diag(c₁) diag(c₁) Z 1) = 2`
because `diag(c₁) diag(c₁)` omits off-diagonal cross-terms of `vecMulVec c₁ c₁`. -/
theorem not_variance_linear_eq_trace_diagonal_sq :
    let Pξ := isotropicGaussianNoise 1 1
    let c₁ : Fin 2 → ℝ := ![1, 1]
    let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    ProbabilityTheory.variance (fun ξ ↦ c₁ ⬝ᵥ affineRecourse 0 Z ξ) Pξ = 4 ∧
      (Zᵀ * Matrix.diagonal c₁ * Matrix.diagonal c₁ * Z * (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace
        = 2 ∧
      ProbabilityTheory.variance (fun ξ ↦ c₁ ⬝ᵥ affineRecourse 0 Z ξ) Pξ ≠
        (Zᵀ * Matrix.diagonal c₁ * Matrix.diagonal c₁ * Z *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace := by
  intro Pξ c₁ Z
  have hmom : ∫ x, x ^ 2 ∂gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1)) = 1 := by
    have h := variance_of_integral_eq_zero
      (μ := gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1)))
      aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal] at h
    simpa using h.symm
  have hvar : ProbabilityTheory.variance (fun ξ ↦ c₁ ⬝ᵥ affineRecourse 0 Z ξ) Pξ = 4 := by
    dsimp only [Pξ]
    rw [isotropicGaussianNoise_eq_pi,
      variance_linear_affineRecourse_eq_trace c₁ 0 Z
        (fun _ ↦ memLp_id_gaussianZero 1) (fun _ ↦ integral_id_gaussianReal)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, hmom,
      Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [c₁, Z]
  have htr : (Zᵀ * Matrix.diagonal c₁ * Matrix.diagonal c₁ * Z *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = 2 := by
    rw [Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [c₁, Z]
  exact ⟨hvar, htr, by linarith⟩

/-- **Equation `(8)` (`\label{var_problem_loss}`) mean–standard-deviation identity**: for a linear
cost `c(w) = c₁ ⬝ᵥ w` under centered independent coordinates `Measure.pi μ`, the objective
`lossVarianceTradeoffObj` equals
`(1 - φ) * expectedCost (fun w ↦ c₁ ⬝ᵥ w) (Measure.pi μ) z Z + φ * √Var[optimalityLoss]`. -/
theorem lossVarianceTradeoffObj_eq_mean_std (φ : ℝ) (c₁ zStar z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) {μ : Fin p → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] (hLp : ∀ k, MemLp id 2 (μ k))
    (hmean : ∀ k, ∫ x, x ∂μ k = 0) :
    lossVarianceTradeoffObj φ c₁ (Matrix.diagonal fun k ↦ Real.sqrt (∫ x, x ^ 2 ∂μ k)) z Z =
      (1 - φ) * expectedCost (fun w ↦ c₁ ⬝ᵥ w) (Measure.pi μ) z Z +
        φ * Real.sqrt (ProbabilityTheory.variance
          (fun ξ ↦ optimalityLoss (fun w ↦ c₁ ⬝ᵥ w) zStar z Z ξ) (Measure.pi μ)) := by
  have hInt : ∀ k : Fin p, Integrable (fun ξ : Fin p → ℝ ↦ ξ k) (Measure.pi μ) :=
    fun k ↦ (memLp_eval_pi hLp k).integrable one_le_two
  have hmean_pi : ∀ k : Fin p, ∫ ξ, ξ k ∂Measure.pi μ = 0 :=
    fun k ↦ by rw [integral_eval_pi k, hmean k]
  have hmeas : AEStronglyMeasurable (fun ξ : Fin p → ℝ ↦ c₁ ⬝ᵥ affineRecourse z Z ξ)
      (Measure.pi μ) := by
    have heq : (fun ξ : Fin p → ℝ ↦ c₁ ⬝ᵥ affineRecourse z Z ξ) =
        fun ξ ↦ c₁ ⬝ᵥ z + ∑ k : Fin p, (Zᵀ *ᵥ c₁) k * ξ k := by
      ext ξ
      rw [affineRecourse_apply, dotProduct_add]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    exact (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k))).aestronglyMeasurable
  rw [lossVarianceTradeoffObj_def, expectedCost_linear_eq c₁ z Z hInt hmean_pi,
    variance_optimalityLoss_eq _ zStar z Z hmeas,
    variance_linear_affineRecourse_eq_trace c₁ z Z hLp hmean,
    trace_linear_variance_eq_l2VecNorm_sq c₁ Z fun k ↦ integral_nonneg fun x ↦ sq_nonneg x,
    Real.sqrt_sq (l2VecNorm_nonneg _)]

/-- **Convexity of Equation `(8)` (`lossVarianceTradeoffObj`)** jointly in `(z, Z)` for `0 ≤ φ`. -/
theorem convexOn_lossVarianceTradeoffObj {φ : ℝ} (hφ : 0 ≤ φ) (c₁ : Fin n → ℝ)
    (covSqrt : Matrix (Fin p) (Fin p) ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦
        lossVarianceTradeoffObj φ c₁ covSqrt x.1 x.2) := by
  have heq : (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦
        lossVarianceTradeoffObj φ c₁ covSqrt x.1 x.2) =
      (fun x ↦ (1 - φ) * (c₁ ⬝ᵥ x.1)) +
        fun x ↦ φ * l2VecNorm (covSqrt *ᵥ (x.2ᵀ *ᵥ c₁)) := by
    ext x; simp only [Pi.add_apply, lossVarianceTradeoffObj_def]
  rw [heq]
  have hlin_conv : ConvexOn ℝ Set.univ
      (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦ (1 - φ) * (c₁ ⬝ᵥ x.1)) := by
    let L : ((Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ (1 - φ) * (c₁ ⬝ᵥ x.1)
        map_add' := fun x y ↦ by simp [dotProduct_add, mul_add]
        map_smul' := fun r x ↦ by simp [dotProduct_smul, smul_eq_mul]; ring }
    exact L.convexOn convex_univ
  have hnorm_conv : ConvexOn ℝ Set.univ
      (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦
        l2VecNorm (covSqrt *ᵥ (x.2ᵀ *ᵥ c₁))) := by
    let T : ((Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
      { toFun := fun x ↦ covSqrt *ᵥ (x.2ᵀ *ᵥ c₁)
        map_add' := fun x y ↦ by
          change covSqrt *ᵥ ((x.2 + y.2)ᵀ *ᵥ c₁) =
            covSqrt *ᵥ (x.2ᵀ *ᵥ c₁) + covSqrt *ᵥ (y.2ᵀ *ᵥ c₁)
          rw [Matrix.transpose_add, Matrix.add_mulVec, Matrix.mulVec_add]
        map_smul' := fun r x ↦ by
          change covSqrt *ᵥ ((r • x.2)ᵀ *ᵥ c₁) = r • (covSqrt *ᵥ (x.2ᵀ *ᵥ c₁))
          rw [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul] }
    exact l2VecNorm_convexOn_univ.comp_linearMap T
  exact hlin_conv.add (hnorm_conv.smul hφ)

/-- **Total solution variance trace and Frobenius identity (Section 5)**: under centered independent
coordinates `Measure.pi μ` with diagonal covariance `covMat = diagonal (fun k ↦ ∫ x, x ^ 2 ∂μ k)`
and `covSqrt = diagonal (fun k ↦ √(∫ x, x ^ 2 ∂μ k))`, the total solution variance
`totalSolutionVariance (Measure.pi μ) z Z` equals `(Zᵀ * Z * covMat).trace`,
`(Z * covMat * Zᵀ).trace`, and `solutionStdDevFrobenius covSqrt Z ^ 2`. -/
theorem totalSolutionVariance_eq_trace_and_frobenius (z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) {μ : Fin p → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] (hLp : ∀ k, MemLp id 2 (μ k))
    (hmean : ∀ k, ∫ x, x ∂μ k = 0) :
    let covMat : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun k ↦ ∫ x, x ^ 2 ∂μ k
    let covSqrt : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun k ↦ Real.sqrt (∫ x, x ^ 2 ∂μ k)
    totalSolutionVariance (Measure.pi μ) z Z = (Zᵀ * Z * covMat).trace ∧
      (Zᵀ * Z * covMat).trace = (Z * covMat * Zᵀ).trace ∧
      totalSolutionVariance (Measure.pi μ) z Z = solutionStdDevFrobenius covSqrt Z ^ 2 := by
  intro covMat covSqrt
  have hvar_i : ∀ i : Fin n,
      ProbabilityTheory.variance (fun ξ ↦ affineRecourse z Z ξ i) (Measure.pi μ) =
        ∑ k : Fin p, Z i k ^ 2 * ∫ x, x ^ 2 ∂μ k := by
    intro i
    have hfun : (fun ξ : Fin p → ℝ ↦ affineRecourse z Z ξ i) =
        fun ξ ↦ (∑ k : Fin p, Z i k * ξ k) + z i := by
      ext ξ
      simp [affineRecourse_apply, Matrix.mulVec, dotProduct, add_comm]
    have hmeas : AEStronglyMeasurable (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, Z i k * ξ k)
        (Measure.pi μ) :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_pi_apply k)).aestronglyMeasurable
    rw [hfun, variance_add_const hmeas (z i)]
    have hsum_fn : (fun ξ : Fin p → ℝ ↦ ∑ k : Fin p, Z i k * ξ k) =
        ∑ k : Fin p, fun ξ : Fin p → ℝ ↦ Z i k * ξ k := by
      ext ξ; simp [Finset.sum_apply]
    rw [hsum_fn, variance_sum_pi (X := fun k x ↦ Z i k * x) fun k ↦ (hLp k).const_mul (Z i k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun x : ℝ ↦ Z i k * x) = fun x ↦ Z i k * id x from rfl, variance_const_mul,
      variance_of_integral_eq_zero aemeasurable_id (hmean k)]
    rfl
  have h1 : totalSolutionVariance (Measure.pi μ) z Z = (Zᵀ * Z * covMat).trace := by
    rw [totalSolutionVariance_def]
    simp_rw [hvar_i]
    rw [Finset.sum_comm]
    simp only [covMat, Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (Zᵀ * Z * covMat).trace = (Z * covMat * Zᵀ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h3 : totalSolutionVariance (Measure.pi μ) z Z = solutionStdDevFrobenius covSqrt Z ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ k : Fin p, (Z * covSqrt) i k ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    rw [totalSolutionVariance_def, solutionStdDevFrobenius_def, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hvar_i i]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [covSqrt]
    rw [Matrix.mul_diagonal, mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg x)]
  exact ⟨h1, h2, h3⟩

/-- **Repaired Equation `(9)` (`\label{var_problem_variables}`) mean–standard-deviation identity**:
under centered independent coordinates `Measure.pi μ`, `variableVarianceTradeoffObj` equals
`(1 - φ) * expectedCost c (Measure.pi μ) z Z + φ * √(totalSolutionVariance (Measure.pi μ) z Z)`. -/
theorem variableVarianceTradeoffObj_eq_mean_std (φ : ℝ) (c : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) {μ : Fin p → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] (hLp : ∀ k, MemLp id 2 (μ k))
    (hmean : ∀ k, ∫ x, x ∂μ k = 0) :
    variableVarianceTradeoffObj φ c (Measure.pi μ)
        (Matrix.diagonal fun k ↦ Real.sqrt (∫ x, x ^ 2 ∂μ k)) z Z =
      (1 - φ) * expectedCost c (Measure.pi μ) z Z +
        φ * Real.sqrt (totalSolutionVariance (Measure.pi μ) z Z) := by
  rw [variableVarianceTradeoffObj_def,
    (totalSolutionVariance_eq_trace_and_frobenius z Z hLp hmean).2.2,
    Real.sqrt_sq (by rw [solutionStdDevFrobenius_def]; exact Real.sqrt_nonneg _)]

/-- **Convexity of repaired Equation `(9)` (`variableVarianceTradeoffObj`)**: for `φ ∈ [0, 1]`,
convex cost `c` on `ℝ^n`, and integrable `c (z + Z ξ)` at every `(z, Z)`, the Frobenius
mean–standard-deviation objective `variableVarianceTradeoffObj` is jointly convex in `(z, Z)`. -/
theorem convexOn_variableVarianceTradeoffObj {φ : ℝ} (hφ : φ ∈ Set.Icc 0 1)
    {c : (Fin n → ℝ) → ℝ} (hc : ConvexOn ℝ Set.univ c) {Pξ : Measure (Fin p → ℝ)}
    (hc_int : ∀ (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ),
      Integrable (fun ξ ↦ c (affineRecourse z Z ξ)) Pξ)
    (covSqrt : Matrix (Fin p) (Fin p) ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦
        variableVarianceTradeoffObj φ c Pξ covSqrt x.1 x.2) := by
  have heq : (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦
        variableVarianceTradeoffObj φ c Pξ covSqrt x.1 x.2) =
      (fun x ↦ (1 - φ) * expectedCost c Pξ x.1 x.2) +
        fun x ↦ φ * solutionStdDevFrobenius covSqrt x.2 := by
    ext x; simp [variableVarianceTradeoffObj_def]
  rw [heq]
  have hexp_conv : ConvexOn ℝ Set.univ
      (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦ expectedCost c Pξ x.1 x.2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, expectedCost_def]
    have hpt : ∀ ξ : Fin p → ℝ,
        c (affineRecourse (a • x.1 + b • y.1) (a • x.2 + b • y.2) ξ) ≤
          a * c (affineRecourse x.1 x.2 ξ) + b * c (affineRecourse y.1 y.2 ξ) := fun ξ ↦ by
      have haff : affineRecourse (a • x.1 + b • y.1) (a • x.2 + b • y.2) ξ =
          a • affineRecourse x.1 x.2 ξ + b • affineRecourse y.1 y.2 ξ := by
        simp only [affineRecourse_apply, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add]
        abel
      rw [haff]
      exact hc.2 trivial trivial ha hb hab
    calc ∫ ξ, c (affineRecourse (a • x.1 + b • y.1) (a • x.2 + b • y.2) ξ) ∂Pξ
        ≤ ∫ ξ, (a * c (affineRecourse x.1 x.2 ξ) + b * c (affineRecourse y.1 y.2 ξ)) ∂Pξ :=
          integral_mono (hc_int _ _)
            (((hc_int x.1 x.2).const_mul a).add ((hc_int y.1 y.2).const_mul b)) hpt
      _ = a * (∫ ξ, c (affineRecourse x.1 x.2 ξ) ∂Pξ) +
            b * (∫ ξ, c (affineRecourse y.1 y.2 ξ) ∂Pξ) := by
          rw [integral_add ((hc_int x.1 x.2).const_mul a) ((hc_int y.1 y.2).const_mul b),
            integral_const_mul, integral_const_mul]
  have hfrob_conv : ConvexOn ℝ Set.univ
      (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦
        solutionStdDevFrobenius covSqrt x.2) := by
    let T : ((Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin p) :=
      { toFun := fun x ↦ WithLp.toLp 2 fun ij : Fin n × Fin p ↦ (x.2 * covSqrt) ij.1 ij.2
        map_add' := fun x y ↦ by ext ⟨i, k⟩; simp [Matrix.add_mul]
        map_smul' := fun r x ↦ by ext ⟨i, k⟩; simp [Matrix.smul_mul] }
    have hnorm : (fun x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ ↦
          solutionStdDevFrobenius covSqrt x.2) =
        (norm : EuclideanSpace ℝ (Fin n × Fin p) → ℝ) ∘ T := by
      ext x
      simp only [Function.comp_apply, solutionStdDevFrobenius_def, EuclideanSpace.norm_eq,
        Real.norm_eq_abs, sq_abs, T, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
    rw [hnorm]
    simpa using (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin n × Fin p))).comp_linearMap T
  exact (hexp_conv.smul (sub_nonneg.mpr hφ.2)).add (hfrob_conv.smul hφ.1)

/-- **Genuine counterexample to literal Equation `(9)`**: on `n = 1, p = 2` under standard Gaussian
noise `isotropicGaussianNoise 2 1` (`covSqrt = 1`) and recourse matrix `Z = ![![1, -1]]`, the
literal vector expression `‖Z Σ^{1/2} 1‖_2` vanishes by row cancellation, whereas
`totalSolutionVariance = 2 > 0` and `solutionStdDevFrobenius = √2 ≠ 0`. -/
theorem not_l2VecNorm_mulVec_ones_eq_sqrt_totalSolutionVariance :
    let Pξ := isotropicGaussianNoise 2 1
    let covSqrt : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, -1]]
    l2VecNorm ((Z * covSqrt) *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) = 0 ∧
      totalSolutionVariance Pξ 0 Z = 2 ∧
      solutionStdDevFrobenius covSqrt Z = Real.sqrt 2 ∧
      l2VecNorm ((Z * covSqrt) *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) ≠
        Real.sqrt (totalSolutionVariance Pξ 0 Z) := by
  intro Pξ covSqrt Z
  have h0 : l2VecNorm ((Z * covSqrt) *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) = 0 := by
    rw [l2VecNorm_eq_sqrt_sum_sq]
    simp [Z, covSqrt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfrob : solutionStdDevFrobenius covSqrt Z = Real.sqrt 2 := by
    rw [solutionStdDevFrobenius_def]
    norm_num [Z, covSqrt, Fin.sum_univ_two]
  have hvar : totalSolutionVariance Pξ 0 Z = 2 := by
    let μ1 : Measure ℝ := gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))
    have hmom : ∫ x, x ^ 2 ∂μ1 = 1 := by
      have h := variance_of_integral_eq_zero (μ := μ1) aemeasurable_id integral_id_gaussianReal
      rw [variance_id_gaussianReal] at h
      simpa using h.symm
    have hdiag : covSqrt = Matrix.diagonal fun _ : Fin 2 ↦ Real.sqrt (∫ x, x ^ 2 ∂μ1) := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        rw [Matrix.diagonal_apply_eq, hmom]
        simp [covSqrt]
      · simp [covSqrt, hjk]
    have ht := (totalSolutionVariance_eq_trace_and_frobenius (n := 1) (p := 2) 0 Z
      (μ := fun _ ↦ μ1)
      (fun _ ↦ memLp_id_gaussianZero 1) (fun _ ↦ integral_id_gaussianReal)).2.2
    dsimp only [Pξ]
    rw [isotropicGaussianNoise_eq_pi, ht, ← hdiag, hfrob, Real.sq_sqrt zero_le_two]
  refine ⟨h0, hvar, hfrob, ?_⟩
  rw [h0, hvar]
  exact (Real.sqrt_pos.mpr zero_lt_two).ne

end VarianceControl

end Papers.arxiv_2006_12338
