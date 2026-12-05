module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos P. Bakas, Vagelis Plevris, Andreas
   Langousis, Savvas A. Chatzichristofis, "ITSO: A novel Inverse Transform Sampling-based
   Optimization algorithm for stochastic search", arXiv:2001.02500v3,
   https://arxiv.org/abs/2001.02500v3, DOI: https://doi.org/10.1007/s00477-021-02025-w. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_02500.SamplingKernels
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Density

/-!
# Marginal Expectations, Inverse Transform Convergence, and First-Moment Sharpness

This module formalizes under standard Lean axioms the convergence analysis of Section 3 of
Bakas, Plevris, Langousis, and Chatzichristofis, *ITSO: A novel Inverse Transform Sampling-based
Optimization algorithm for stochastic search* (`arXiv:2001.02500v3`), covering marginal expectation
vectors, Fubini integration-by-parts and Parker inverse-integral identities, Heaviside and Dirac
quantile limits, elitist trajectory convergence under separable coordinate-wise and joint-coordinate
updates, a bilinear non-separable trap counterexample for single-coordinate updates, and the sharp
`L^1` quantile (Wasserstein-1) and endpoint equivalences repairing the converse argument at the end
of Section 3 together with stationary uniform and one-step atomless counterexamples.

## Main declarations

* `Papers.arxiv_2001_02500.marginalExpectationVec`,
  `Papers.arxiv_2001_02500.expectation_kernelProbMeasure`,
  `Papers.arxiv_2001_02500.integral_eq_ub_sub_integral_cdf`,
  `Papers.arxiv_2001_02500.integral_eq_boundary_sub_integral_cdf_kernelProbMeasure`,
  `Papers.arxiv_2001_02500.integral_quantile_eq_expectation`,
  `Papers.arxiv_2001_02500.integral_quantile_add_integral_cdf`: multivariate marginal expectation
  vector, density-weighted expectation formula, Fubini / integration-by-parts cumulative
  distribution identity on `[lb, ub]`, and inverse-transform expectation and Parker inverse-integral
  identities.
* `Papers.arxiv_2001_02500.heavisideAt`,
  `Papers.arxiv_2001_02500.cdf_diracProbMeasure`,
  `Papers.arxiv_2001_02500.quantile_diracProbMeasure_of_mem_Ioo`,
  `Papers.arxiv_2001_02500.integral_quantile_diracProbMeasure`,
  `Papers.arxiv_2001_02500.ub_sub_integral_heavisideAt`: right-continuous Heaviside step function
  centered at `x_m` and exact cumulative distribution, interior quantile, and integral identities
  for `diracProbMeasure x_m`.
* `Papers.arxiv_2001_02500.tendsto_cdf_heavisideAt_of_tendsto_dirac`,
  `Papers.arxiv_2001_02500.tendsto_quantile_of_tendsto_dirac`,
  `Papers.arxiv_2001_02500.tendsto_integral_quantile_of_tendsto_dirac`,
  `Papers.arxiv_2001_02500.tendsto_ub_sub_integral_cdf_of_tendsto_dirac`,
  `Papers.arxiv_2001_02500.tendsto_marginalExpectationVec_of_tendsto_dirac`,
  `Papers.arxiv_2001_02500.tendsto_l1_quantile_of_tendsto_dirac`,
  `Papers.arxiv_2001_02500.tendsto_l2_quantile_of_tendsto_dirac`: pointwise CDF, interior
  quantile, univariate and multivariate expectation, and `L^1`/`L^2` quantile convergence under
  weak convergence to a Dirac point mass on `[lb, ub]`.
* `Papers.arxiv_2001_02500.tendsto_itsoTrajectory_of_separable`,
  `Papers.arxiv_2001_02500.jointItsoCandidate`,
  `Papers.arxiv_2001_02500.jointItsoStep`,
  `Papers.arxiv_2001_02500.jointItsoTrajectory`,
  `Papers.arxiv_2001_02500.tendsto_jointItsoTrajectory`: deterministic convergence of
  coordinate-wise elitist `itsoTrajectory` on separable continuous objectives and of
  joint-coordinate elitist `jointItsoTrajectory` on arbitrary continuous objectives with a unique
  global minimizer.
* `Papers.arxiv_2001_02500.bilinearTrapObjective`,
  `Papers.arxiv_2001_02500.argMinSet_bilinearTrapObjective`,
  `Papers.arxiv_2001_02500.itsoTrajectory_bilinearTrapObjective_eq_zero`,
  `Papers.arxiv_2001_02500.exists_dirac_marginals_not_tendsto_itsoTrajectory_bilinearTrap`:
  explicit non-separable bilinear objective `x_0 + x_1 - 4 x_0 x_1` on `[0, 1]^2` on which single
  coordinate-wise elitist updates remain trapped at `(0, 0)` even when all marginal laws converge
  weakly to `\delta_1` at the unique global minimizer `(1, 1)`.
* `Papers.arxiv_2001_02500.tendsto_dirac_iff_tendsto_l1_quantile`,
  `Papers.arxiv_2001_02500.eq_diracProbMeasure_iff_integral_abs_quantile_sub_eq_zero`,
  `Papers.arxiv_2001_02500.pos_integral_abs_quantile_sub_of_ne_dirac`,
  `Papers.arxiv_2001_02500.tendsto_dirac_iff_tendsto_expectation_of_eq_lb`,
  `Papers.arxiv_2001_02500.tendsto_dirac_iff_tendsto_expectation_of_eq_ub`: equivalence between
  weak Dirac convergence on `[lb, ub]` and `L^1` quantile convergence `\int_0^1 |F^{-1}(y) - x_m|
  \to 0`, strict positivity of `\int_0^1 |F^{-1}(y) - x_m|` for every non-Dirac law on `[lb, ub]`,
  and signed first-moment equivalence when `x_m` lies at an endpoint `lb` or `ub`.
* `Papers.arxiv_2001_02500.uniformIccProbMeasure`,
  `Papers.arxiv_2001_02500.uniformIccProbMeasure_ne_dirac`,
  `Papers.arxiv_2001_02500.integral_quantile_uniformIccProbMeasure`,
  `Papers.arxiv_2001_02500.uniformIcc_zero_ten_counterexample_lemma1`,
  `Papers.arxiv_2001_02500.measure_itsoStep_eq_min_zero_of_kernelProbMeasure`: explicit uniform
  counterexample on `[0, 10]` for `(x - 5)^2` whose inverse-transform expectation equals the unique
  global minimizer `5` without converging to `\delta_5`, and zero single-step hit measure for every
  density-based `kernelProbMeasure` versus one-query deterministic midpoint evaluation.

## Source correspondence

* Section 3 (`main.tex`, lines 206–233, Equation 8): `marginalExpectationVec`,
  `expectation_kernelProbMeasure`, `marginalExpectationVec_kernelProbMeasure_apply`.
* Section 3, Theorem 1 (`main.tex`, lines 245–298, Equations 9–16):
  `integral_eq_ub_sub_integral_cdf`, `integral_eq_boundary_sub_integral_cdf_kernelProbMeasure`,
  `integral_quantile_eq_expectation`, `integral_quantile_add_integral_cdf`, `heavisideAt`,
  `cdf_diracProbMeasure`, `quantile_diracProbMeasure_of_mem_Ioo`,
  `integral_quantile_diracProbMeasure`, `ub_sub_integral_heavisideAt`,
  `tendsto_cdf_heavisideAt_of_tendsto_dirac`, `tendsto_quantile_of_tendsto_dirac`,
  `tendsto_integral_quantile_of_tendsto_dirac`, `tendsto_ub_sub_integral_cdf_of_tendsto_dirac`,
  `tendsto_marginalExpectationVec_of_tendsto_dirac`, `tendsto_l1_quantile_of_tendsto_dirac`,
  `tendsto_l2_quantile_of_tendsto_dirac`, `tendsto_itsoTrajectory_of_separable`,
  `tendsto_jointItsoTrajectory`.
* Section 3, Lemma 1 (`main.tex`, lines 300–329, Equations 17–19):
  `tendsto_dirac_iff_tendsto_l1_quantile`,
  `eq_diracProbMeasure_iff_integral_abs_quantile_sub_eq_zero`,
  `pos_integral_abs_quantile_sub_of_ne_dirac`,
  `tendsto_dirac_iff_tendsto_expectation_of_eq_lb`,
  `tendsto_dirac_iff_tendsto_expectation_of_eq_ub`,
  `uniformIcc_zero_ten_counterexample_lemma1`,
  `measure_itsoStep_eq_min_zero_of_kernelProbMeasure`.

## Implementation notes

* In Section 3, Theorem 1 (`main.tex`, lines 245–298), the proof establishes
  convergence of the marginal expectations `E[X_j] = \int_0^1 F_{X_j}^{-1}(y)\,dy \to x_{m,j}` as
  each marginal law converges weakly to `\delta_{x_{m,j}}` on `[lb_j, ub_j]` (with a minor
  typographical integration range `\int_0^1 H_m(y)\,dy` in Equation 16 in place of
  `\int_{lb_j}^{ub_j} H_m(x)\,dx = ub_j - x_{m,j}`, repaired in `ub_sub_integral_heavisideAt` and
  `tendsto_ub_sub_integral_cdf_of_tendsto_dirac`). For the elitist single-coordinate update rule
  `itsoTrajectory` of Algorithm 1, weak marginal convergence to `\delta_{x_{m,j}}` implies iterate
  convergence `x^{(k)} \to x_m` on separable continuous objectives with unique coordinate
  minimizers (`tendsto_itsoTrajectory_of_separable`), and joint-coordinate updates converge on
  arbitrary continuous objectives with a unique global minimizer (`tendsto_jointItsoTrajectory`);
  however, on non-separable continuous objectives, single-coordinate elitist updates can stall at a
  strict coordinate-wise minimum even when every marginal law converges weakly to `\delta_{x_{m,j}}`
  (`bilinearTrapObjective`, `itsoTrajectory_bilinearTrapObjective_eq_zero`,
  `exists_dirac_marginals_not_tendsto_itsoTrajectory_bilinearTrap`).
* In Section 3, Lemma 1 (`main.tex`, lines 300–329, Equations 17–19), two
  distinct mathematical points arise: (1) in the converse calculation, a probability law on
  `[lb, ub]` that does not converge weakly to `\delta_{x_m}` can still satisfy `E[X_i] = x_m` when
  `x_m \in (lb, ub)` because signed deviations below and above `x_m` cancel, as shown on `[0, 10]`
  for `fig1Objective(x) = (x - 5)^2` by the stationary uniform law `uniformIccProbMeasure 0 10`
  whose inverse-transform integral equals `5` (`uniformIcc_zero_ten_counterexample_lemma1`).
  Replacing the signed expectation remainder by the `L^1` quantile distance
  `\int_0^1 |F_{X_i}^{-1}(y) - x_m|\,dy` yields an exact characterization of weak convergence to
  `\delta_{x_m}` on `[lb, ub]` (`tendsto_dirac_iff_tendsto_l1_quantile`,
  `pos_integral_abs_quantile_sub_of_ne_dirac`), while signed expectation convergence is equivalent
  at the boundary points `x_m = lb` and `x_m = ub`
  (`tendsto_dirac_iff_tendsto_expectation_of_eq_lb`,
  `tendsto_dirac_iff_tendsto_expectation_of_eq_ub`); and (2) the unqualified optimality phrasing
  ("fastest possible optimization framework") does not hold for finite-query black-box evaluations
  from an atomless kernel density, since every `kernelProbMeasure` assigns measure zero to
  singletons and thus hits the unique minimizer `5` of `fig1Objective` on `[0, 10]` from `0` in one
  `itsoStep` for a null set of uniform draws `r \in (0, 1)`, whereas deterministic midpoint
  evaluation `(0 + 10) / 2` evaluates `argMinSet` in one query
  (`measure_itsoStep_eq_min_zero_of_kernelProbMeasure`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2001_02500

/-! ### Section 1: Marginal Expectation Vector, CDF Integration-by-Parts, and Parker Identity -/

/-- Multivariate marginal expectation vector `(∫ x, x ∂(μ j))_{j < n}` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def marginalExpectationVec {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ ∫ x, x ∂(μ j : Measure ℝ))

/-- Explicit definition of `marginalExpectationVec`. -/
theorem marginalExpectationVec_def {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ) :
    marginalExpectationVec μ = WithLp.toLp 2 (fun j ↦ ∫ x, x ∂(μ j : Measure ℝ)) := by
  rfl

/-- Coordinate evaluation of `marginalExpectationVec`. -/
@[simp, grind =]
theorem marginalExpectationVec_apply {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ) (j : Fin n) :
    marginalExpectationVec μ j = ∫ x, x ∂(μ j : Measure ℝ) := by
  rfl

private theorem integrable_normalizedKernelPdf_aux {lb ub : ℝ} {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc lb ub)) :
    Integrable (normalizedKernelPdf lb ub w) volume := by
  rw [normalizedKernelPdf_def, integrable_indicator_iff measurableSet_Icc]
  exact hw_int.div_const _

/-- The first moment of `kernelProbMeasure lb ub w` equals the interval integral
`∫ ξ in lb..ub, ξ * normalizedKernelPdf lb ub w ξ`. -/
theorem expectation_kernelProbMeasure {lb ub : ℝ} {w : ℝ → ℝ} (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) :
    ∫ x, x ∂(kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) =
      ∫ ξ in lb..ub, ξ * normalizedKernelPdf lb ub w ξ := by
  rw [coe_kernelProbMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (integrable_normalizedKernelPdf_aux hw_int).aemeasurable
      (ae_of_all _ (normalizedKernelPdf_nonneg hlu.le hw_nonneg))]
  have hind : (fun x : ℝ ↦ normalizedKernelPdf lb ub w x • x) =
      Set.indicator (Set.Icc lb ub) (fun ξ ↦ ξ * normalizedKernelPdf lb ub w ξ) := by
    ext x
    by_cases hx : x ∈ Set.Icc lb ub
    · simp [Set.indicator_of_mem hx, mul_comm]
    · simp [normalizedKernelPdf_of_notMem w hx, Set.indicator_of_notMem hx]
  rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlu.le]

/-- Coordinatewise density-integral formula for `marginalExpectationVec` when each marginal law is
given by `kernelProbMeasure`. -/
theorem marginalExpectationVec_kernelProbMeasure_apply {n : ℕ} {lb ub : Fin n → ℝ}
    {w : Fin n → ℝ → ℝ} (hlu : ∀ j, lb j < ub j)
    (hw_int : ∀ j, IntegrableOn (w j) (Set.Icc (lb j) (ub j)))
    (hw_nonneg : ∀ j, ∀ x ∈ Set.Icc (lb j) (ub j), 0 ≤ w j x)
    (hw_pos : ∀ j, 0 < ∫ ξ in lb j..ub j, w j ξ) (j : Fin n) :
    marginalExpectationVec
        (fun i ↦ kernelProbMeasure (lb i) (ub i) (w i) (hlu i) (hw_int i) (hw_nonneg i) (hw_pos i))
        j =
      ∫ ξ in lb j..ub j, ξ * normalizedKernelPdf (lb j) (ub j) (w j) ξ := by
  rw [marginalExpectationVec_apply]
  exact expectation_kernelProbMeasure (hlu j) (hw_int j) (hw_nonneg j) (hw_pos j)

private theorem ae_mem_Icc_of_compl_eq_zero {lb ub : ℝ} {μ : Measure ℝ}
    (hsupp : μ (Set.Icc lb ub)ᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc lb ub := by
  rwa [ae_iff]

private theorem norm_le_max_abs_of_mem_Icc {lb ub x : ℝ} (hx : x ∈ Set.Icc lb ub) :
    ‖x‖ ≤ max |lb| |ub| := by
  rw [Real.norm_eq_abs, abs_le]
  have h1 : -max |lb| |ub| ≤ lb := by
    have hlb : -|lb| ≤ lb := neg_abs_le lb
    have hle : |lb| ≤ max |lb| |ub| := le_max_left _ _
    linarith
  have h2 : ub ≤ max |lb| |ub| := (le_abs_self ub).trans (le_max_right _ _)
  exact ⟨h1.trans hx.1, hx.2.trans h2⟩

private theorem integrable_id_of_compl_Icc_eq_zero {lb ub : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc lb ub)ᶜ = 0) :
    Integrable (fun x : ℝ ↦ x) μ := by
  refine (integrable_const (max |lb| |ub|)).mono' aestronglyMeasurable_id ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with x hx
  exact norm_le_max_abs_of_mem_Icc hx

/-- Fubini / integration-by-parts identity on `[lb, ub]`: for every real probability measure `μ`
supported on `[lb, ub]`, its expectation equals `ub - ∫ t in lb..ub, cdf μ t`. -/
theorem integral_eq_ub_sub_integral_cdf {lb ub : ℝ} {μ : ProbabilityMeasure ℝ}
    (hlu : lb ≤ ub) (hsupp : (μ : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) :
    ∫ x, x ∂(μ : Measure ℝ) = ub - ∫ t in lb..ub, cdf (μ : Measure ℝ) t := by
  let ν : Measure ℝ := volume.restrict (Set.Icc lb ub)
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ if x ≤ t then 1 else 0
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hpsi_eq : Function.uncurry ψ = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨x, t⟩
    simp [ψ, Set.indicator_apply]
  have hmeas_ψ : Measurable (Function.uncurry ψ) := by
    rw [hpsi_eq]
    exact measurable_const.indicator hmeas_set
  have hint_ψ : Integrable (Function.uncurry ψ) ((μ : Measure ℝ).prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hmeas_ψ.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp [Function.uncurry, ψ]
    by_cases hp : p.1 ≤ p.2 <;> simp [hp]
  have hswap := MeasureTheory.integral_integral_swap hint_ψ
  have hrhs : ∫ t, (∫ x, ψ x t ∂(μ : Measure ℝ)) ∂ν =
      ∫ t in lb..ub, cdf (μ : Measure ℝ) t := by
    have hinner : (fun t : ℝ ↦ ∫ x, ψ x t ∂(μ : Measure ℝ)) = cdf (μ : Measure ℝ) := by
      ext t
      have heq_ind : (fun x : ℝ ↦ ψ x t) = (Set.Iic t).indicator (1 : ℝ → ℝ) := by
        ext x
        simp [ψ, Set.indicator_apply]
      rw [heq_ind, integral_indicator_one measurableSet_Iic, cdf_eq_real]
    rw [hinner, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu]
  have hlhs : ∫ x, (∫ t, ψ x t ∂ν) ∂(μ : Measure ℝ) =
      ub - ∫ x, x ∂(μ : Measure ℝ) := by
    have hae : ∀ᵐ x ∂(μ : Measure ℝ), ∫ t, ψ x t ∂ν = ub - x := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with x hx
      have heq_ind : (fun t : ℝ ↦ ψ x t) = (Set.Ici x).indicator (1 : ℝ → ℝ) := by
        ext t
        simp [ψ, Set.indicator_apply]
      have hinter : Set.Ici x ∩ Set.Icc lb ub = Set.Icc x ub := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨hxt, _, htub⟩ ↦ ⟨hxt, htub⟩, fun ⟨hxt, htub⟩ ↦ ⟨hxt, hx.1.trans hxt, htub⟩⟩
      rw [heq_ind, integral_indicator_one measurableSet_Ici,
        Measure.real, Measure.restrict_apply measurableSet_Ici, hinter,
        ← Measure.real, Real.volume_real_Icc_of_le hx.2]
    rw [integral_congr_ae hae,
      integral_sub (integrable_const ub) (integrable_id_of_compl_Icc_eq_zero hsupp),
      integral_const, probReal_univ, one_smul]
  linarith [hswap, hlhs, hrhs]

/-- Integration-by-parts expectation formula with explicit boundary terms `[ξ F(ξ)]_{lb}^{ub}` for
`kernelProbMeasure`. -/
theorem integral_eq_boundary_sub_integral_cdf_kernelProbMeasure {lb ub : ℝ} {w : ℝ → ℝ}
    (hlu : lb < ub) (hw_int : IntegrableOn w (Set.Icc lb ub))
    (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x) (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) :
    ∫ x, x ∂(kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) =
      ub * cdf (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) ub -
        lb * cdf (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) lb -
        ∫ t in lb..ub,
          cdf (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) t := by
  rw [cdf_kernelProbMeasure_of_ub_le hlu hw_int hw_nonneg hw_pos le_rfl,
    cdf_kernelProbMeasure_of_le_lb hlu hw_int hw_nonneg hw_pos le_rfl,
    mul_one, mul_zero, sub_zero]
  exact integral_eq_ub_sub_integral_cdf hlu.le
    (kernelProbMeasure_compl_Icc_eq_zero lb ub w hlu hw_int hw_nonneg hw_pos)

/-- For any probability measure `μ` supported on `[lb, ub]`, its quantile function is interval
integrable on `0..1`. -/
theorem intervalIntegrable_quantile_of_compl_Icc_eq_zero {lb ub : ℝ} {μ : ProbabilityMeasure ℝ}
    (hsupp : (μ : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) :
    IntervalIntegrable (μ : Measure ℝ).quantile volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    Measure.integrableOn_quantile_iff]
  exact integrable_id_of_compl_Icc_eq_zero hsupp

/-- Inverse-transform expectation identity: for any real probability measure `μ`, the definite
integral of its quantile function over `0..1` equals its expectation `∫ x, x ∂μ`. -/
theorem integral_quantile_eq_expectation (μ : ProbabilityMeasure ℝ) :
    ∫ y in (0 : ℝ)..1, (μ : Measure ℝ).quantile y = ∫ x, x ∂(μ : Measure ℝ) := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    Measure.setIntegral_quantile_eq_integral]

/-- Parker inverse-integral identity for cumulative distribution functions on `[lb, ub]`: for every
probability measure `μ` supported on `[lb, ub]`, the sum of `∫ y in 0..1, quantile μ y` and
`∫ x in lb..ub, cdf μ x` equals `ub`. -/
theorem integral_quantile_add_integral_cdf {lb ub : ℝ} {μ : ProbabilityMeasure ℝ}
    (hlu : lb ≤ ub) (hsupp : (μ : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) :
    (∫ y in (0 : ℝ)..1, (μ : Measure ℝ).quantile y) +
        ∫ x in lb..ub, cdf (μ : Measure ℝ) x = ub := by
  rw [integral_quantile_eq_expectation, integral_eq_ub_sub_integral_cdf hlu hsupp]
  ring

/-- Right-continuous Heaviside step function centered at `x_m`, equal to `1` for `x_m ≤ x` and `0`
for `x < x_m`. -/
noncomputable def heavisideAt (x_m x : ℝ) : ℝ :=
  if x_m ≤ x then 1 else 0

/-- Explicit conditional definition of `heavisideAt`. -/
theorem heavisideAt_def (x_m x : ℝ) : heavisideAt x_m x = if x_m ≤ x then 1 else 0 := by
  rfl

/-- At or to the right of `x_m`, `heavisideAt x_m` takes the value `1`. -/
@[simp]
theorem heavisideAt_of_le {x_m x : ℝ} (h : x_m ≤ x) : heavisideAt x_m x = 1 := by
  rw [heavisideAt_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim]

/-- Strictly to the left of `x_m`, `heavisideAt x_m` takes the value `0`. -/
@[simp]
theorem heavisideAt_of_lt {x_m x : ℝ} (h : x < x_m) : heavisideAt x_m x = 0 := by
  rw [heavisideAt_def, ite_eq_right_iff.mpr fun hle ↦ (h.not_ge hle).elim]

/-- The cumulative distribution function of `diracProbMeasure x_m` is `heavisideAt x_m`. -/
theorem cdf_diracProbMeasure (x_m x : ℝ) :
    cdf (diracProbMeasure x_m : Measure ℝ) x = heavisideAt x_m x := by
  rw [coe_diracProbMeasure, cdf_eq_real, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic, heavisideAt_def]
  by_cases h : x_m ≤ x <;> simp [h]

/-- At every interior uniform level `y ∈ (0, 1)`, the quantile of `diracProbMeasure x_m` is
`x_m`. -/
theorem quantile_diracProbMeasure_of_mem_Ioo {x_m y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    (diracProbMeasure x_m : Measure ℝ).quantile y = x_m := by
  have hae : ∀ᵐ x ∂(diracProbMeasure x_m : Measure ℝ), x ∈ ({x_m} : Set ℝ) := by
    rw [ae_iff]
    change (diracProbMeasure x_m : Measure ℝ) ({x_m} : Set ℝ)ᶜ = 0
    rw [coe_diracProbMeasure, Measure.dirac_apply' _ (measurableSet_singleton x_m).compl]
    simp
  exact Set.mem_singleton_iff.mp (Set.ordConnected_singleton.quantile_mem hae hy.1 hy.2)

/-- Integrating the quantile function of `diracProbMeasure x_m` over `0..1` yields `x_m`. -/
theorem integral_quantile_diracProbMeasure (x_m : ℝ) :
    ∫ y in (0 : ℝ)..1, (diracProbMeasure x_m : Measure ℝ).quantile y = x_m := by
  rw [integral_quantile_eq_expectation, coe_diracProbMeasure, integral_dirac]

private theorem diracProbMeasure_compl_Icc_eq_zero {lb ub x_m : ℝ} (hxm : x_m ∈ Set.Icc lb ub) :
    (diracProbMeasure x_m : Measure ℝ) (Set.Icc lb ub)ᶜ = 0 := by
  rw [coe_diracProbMeasure, Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [hxm]

/-- For `x_m ∈ [lb, ub]`, the definite integral of `heavisideAt x_m` over `lb..ub` is `ub - x_m`. -/
theorem integral_heavisideAt_of_mem_Icc {lb ub x_m : ℝ} (hxm : x_m ∈ Set.Icc lb ub) :
    ∫ x in lb..ub, heavisideAt x_m x = ub - x_m := by
  have h := integral_eq_ub_sub_integral_cdf (hxm.1.trans hxm.2)
    (diracProbMeasure_compl_Icc_eq_zero hxm)
  simp only [coe_diracProbMeasure, integral_dirac, ← cdf_diracProbMeasure] at h ⊢
  linarith

/-- Subtracting the interval integral of `heavisideAt x_m` over `lb..ub` from `ub` recovers `x_m`
whenever `x_m ∈ [lb, ub]`. -/
theorem ub_sub_integral_heavisideAt {lb ub x_m : ℝ} (hxm : x_m ∈ Set.Icc lb ub) :
    ub - ∫ x in lb..ub, heavisideAt x_m x = x_m := by
  rw [integral_heavisideAt_of_mem_Icc hxm]
  ring

/-! ### Section 2: Weak Dirac Convergence of CDFs, Quantiles, Moments, and L1/L2 Errors -/

/-- Under weak convergence `μ i → diracProbMeasure x_m`, the cumulative distribution functions
`cdf (μ i)` converge pointwise to `heavisideAt x_m x` at every point `x ≠ x_m`. -/
theorem tendsto_cdf_heavisideAt_of_tendsto_dirac {μ : ℕ → ProbabilityMeasure ℝ} {x_m x : ℝ}
    (hμ : Tendsto μ atTop (𝓝 (diracProbMeasure x_m))) (hx : x ≠ x_m) :
    Tendsto (fun i ↦ cdf (μ i : Measure ℝ) x) atTop (𝓝 (heavisideAt x_m x)) := by
  have hcont : ContinuousAt (cdf (diracProbMeasure x_m : Measure ℝ)) x := by
    rw [Measure.continuousAt_cdf_iff, coe_diracProbMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    simp [hx.symm]
  have hlim := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hμ hcont
  rwa [cdf_diracProbMeasure] at hlim

/-- Under weak convergence `μ i → diracProbMeasure x_m`, the quantile functions
`quantile (μ i) y` converge to `x_m` at every interior level `y ∈ (0, 1)`. -/
theorem tendsto_quantile_of_tendsto_dirac {μ : ℕ → ProbabilityMeasure ℝ} {x_m y : ℝ}
    (hμ : Tendsto μ atTop (𝓝 (diracProbMeasure x_m))) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ (μ i : Measure ℝ).quantile y) atTop (𝓝 x_m) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set x := (a + x_m) / 2
    have hax : a < x := by dsimp [x]; linarith
    have hxm : x < x_m := by dsimp [x]; linarith
    have hlim := tendsto_cdf_heavisideAt_of_tendsto_dirac hμ hxm.ne
    have h0 : heavisideAt x_m x = 0 := by simp [heavisideAt, not_le.2 hxm]
    rw [h0] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hy.1)] with i hi
    exact hax.trans (((μ i : Measure ℝ).lt_quantile_iff hy.1 hy.2).2 hi)
  · set z := (x_m + b) / 2
    have hxz : x_m < z := by dsimp [z]; linarith
    have hzb : z < b := by dsimp [z]; linarith
    have hlim := tendsto_cdf_heavisideAt_of_tendsto_dirac hμ hxz.ne'
    have h1 : heavisideAt x_m z = 1 := by simp [heavisideAt, hxz.le]
    rw [h1] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hy.2)] with i hi
    exact (((μ i : Measure ℝ).quantile_le_iff hy.1 hy.2).2 hi.le).trans_lt hzb

private theorem norm_quantile_le_of_compl_Icc_eq_zero {lb ub y : ℝ} {μ : ProbabilityMeasure ℝ}
    (hsupp : (μ : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ‖(μ : Measure ℝ).quantile y‖ ≤ max |lb| |ub| :=
  norm_le_max_abs_of_mem_Icc
    (Set.ordConnected_Icc.quantile_mem (ae_mem_Icc_of_compl_eq_zero hsupp) hy.1 hy.2)

/-- Under weak convergence `μ i → diracProbMeasure x_m` for probability measures supported on
`[lb, ub]`, the `L^1` quantile error `∫ y in 0..1, |quantile (μ i) y - x_m|` converges to `0`. -/
theorem tendsto_l1_quantile_of_tendsto_dirac {lb ub x_m : ℝ} {μ : ℕ → ProbabilityMeasure ℝ}
    (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0)
    (hμ : Tendsto μ atTop (𝓝 (diracProbMeasure x_m))) :
    Tendsto (fun i ↦ ∫ y in (0 : ℝ)..1, |(μ i : Measure ℝ).quantile y - x_m|) atTop (𝓝 0) := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure U := ⟨by simp [U]⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hlim : Tendsto (fun i ↦ ∫ y, |(μ i : Measure ℝ).quantile y - x_m| ∂U) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂U)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max |lb| |ub| + |x_m|)
      (fun i ↦ (continuous_abs.measurable.comp
        ((μ i : Measure ℝ).measurable_quantile.sub measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun i ↦ ?_) ?_
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_abs]
      have hq := norm_quantile_le_of_compl_Icc_eq_zero (hsupp i) hy
      rw [Real.norm_eq_abs] at hq
      exact (abs_sub _ _).trans (add_le_add hq le_rfl)
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun y hy ↦ ?_
      simpa using (tendsto_quantile_of_tendsto_dirac hμ hy).sub_const x_m |>.abs
  simpa only [integral_zero] using hlim

/-- Under weak convergence `μ i → diracProbMeasure x_m` for probability measures supported on
`[lb, ub]`, the `L^2` quantile error `∫ y in 0..1, (quantile (μ i) y - x_m)^2` converges to `0`. -/
theorem tendsto_l2_quantile_of_tendsto_dirac {lb ub x_m : ℝ} {μ : ℕ → ProbabilityMeasure ℝ}
    (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0)
    (hμ : Tendsto μ atTop (𝓝 (diracProbMeasure x_m))) :
    Tendsto (fun i ↦ ∫ y in (0 : ℝ)..1, ((μ i : Measure ℝ).quantile y - x_m) ^ 2) atTop (𝓝 0) := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure U := ⟨by simp [U]⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hlim : Tendsto (fun i ↦ ∫ y, ((μ i : Measure ℝ).quantile y - x_m) ^ 2 ∂U) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂U)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (max |lb| |ub| + |x_m|) ^ 2)
      (fun i ↦ (((μ i : Measure ℝ).measurable_quantile.sub measurable_const).pow_const
        2).aestronglyMeasurable)
      (integrable_const _) (fun i ↦ ?_) ?_
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hq := norm_quantile_le_of_compl_Icc_eq_zero (hsupp i) hy
      rw [Real.norm_eq_abs] at hq
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hq le_rfl)) 2
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun y hy ↦ ?_
      simpa using ((tendsto_quantile_of_tendsto_dirac hμ hy).sub_const x_m).pow 2
  simpa only [integral_zero] using hlim

/-- Under weak convergence `μ i → diracProbMeasure x_m` for probability measures supported on
`[lb, ub]`, the quantile expectation `∫ y in 0..1, quantile (μ i) y` converges to
`∫ y in 0..1, quantile (diracProbMeasure x_m) y`. -/
theorem tendsto_integral_quantile_of_tendsto_dirac {lb ub x_m : ℝ} {μ : ℕ → ProbabilityMeasure ℝ}
    (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0)
    (hμ : Tendsto μ atTop (𝓝 (diracProbMeasure x_m))) :
    Tendsto (fun i ↦ ∫ y in (0 : ℝ)..1, (μ i : Measure ℝ).quantile y) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, (diracProbMeasure x_m : Measure ℝ).quantile y)) := by
  rw [integral_quantile_diracProbMeasure]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl1 := (Metric.tendsto_nhds.mp (tendsto_l1_quantile_of_tendsto_dirac hsupp hμ)) ε hε
  filter_upwards [hl1] with i hi
  rw [Real.dist_eq] at hi ⊢
  rw [sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)]
    at hi
  have hsub : (∫ y in (0 : ℝ)..1, (μ i : Measure ℝ).quantile y) - x_m =
      ∫ y in (0 : ℝ)..1, ((μ i : Measure ℝ).quantile y - x_m) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_quantile_of_compl_Icc_eq_zero (hsupp i))
      intervalIntegrable_const, intervalIntegral.integral_const]
    ring
  rw [hsub]
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans_lt hi

/-- Under weak convergence `μ i → diracProbMeasure x_m` for probability measures supported on
`[lb, ub]`, the expectations `∫ x, x ∂(μ i)` converge to `x_m`. -/
theorem tendsto_expectation_of_tendsto_dirac {lb ub x_m : ℝ} {μ : ℕ → ProbabilityMeasure ℝ}
    (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0)
    (hμ : Tendsto μ atTop (𝓝 (diracProbMeasure x_m))) :
    Tendsto (fun i ↦ ∫ x, x ∂(μ i : Measure ℝ)) atTop (𝓝 x_m) := by
  have hq := tendsto_integral_quantile_of_tendsto_dirac hsupp hμ
  rw [integral_quantile_diracProbMeasure] at hq
  simpa only [integral_quantile_eq_expectation] using hq

/-- Under weak convergence `μ i → diracProbMeasure x_m` for probability measures supported on
`[lb, ub]`, the cumulative-distribution expression `ub - ∫ x in lb..ub, cdf (μ i) x` converges to
`x_m`. -/
theorem tendsto_ub_sub_integral_cdf_of_tendsto_dirac {lb ub x_m : ℝ}
    {μ : ℕ → ProbabilityMeasure ℝ} (hlu : lb ≤ ub)
    (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0)
    (hμ : Tendsto μ atTop (𝓝 (diracProbMeasure x_m))) :
    Tendsto (fun i ↦ ub - ∫ x in lb..ub, cdf (μ i : Measure ℝ) x) atTop (𝓝 x_m) := by
  have heq : (fun i ↦ ub - ∫ x in lb..ub, cdf (μ i : Measure ℝ) x) =
      fun i ↦ ∫ x, x ∂(μ i : Measure ℝ) := by
    ext i
    exact (integral_eq_ub_sub_integral_cdf hlu (hsupp i)).symm
  rw [heq]
  exact tendsto_expectation_of_tendsto_dirac hsupp hμ

private theorem tendsto_euclideanSpace_of_coord {ι : Type*} {l : Filter ι} {n : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (h : ∀ j, Tendsto (fun i ↦ v i j) l (𝓝 (x j))) :
    Tendsto v l (𝓝 x) := by
  have hpi : Tendsto (fun i ↦ WithLp.ofLp (v i)) l (𝓝 (WithLp.ofLp x)) :=
    tendsto_pi_nhds.mpr h
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto (WithLp.ofLp x)).comp hpi

/-- Multivariate expectation convergence: if each marginal law `μ i j` is supported on
`[lb j, ub j]` and converges weakly to `diracProbMeasure (x_m j)`, then `marginalExpectationVec`
converges to `x_m` in `EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_marginalExpectationVec_of_tendsto_dirac {n : ℕ} {lb ub : Fin n → ℝ}
    {μ : ℕ → Fin n → ProbabilityMeasure ℝ} {x_m : EuclideanSpace ℝ (Fin n)}
    (hsupp : ∀ i j, (μ i j : Measure ℝ) (Set.Icc (lb j) (ub j))ᶜ = 0)
    (hμ : ∀ j, Tendsto (fun i ↦ μ i j) atTop (𝓝 (diracProbMeasure (x_m j)))) :
    Tendsto (fun i ↦ marginalExpectationVec (μ i)) atTop (𝓝 x_m) := by
  refine tendsto_euclideanSpace_of_coord fun j ↦ ?_
  simpa only [marginalExpectationVec_apply] using
    tendsto_expectation_of_tendsto_dirac (fun i ↦ hsupp i j) (hμ j)

/-! ### Section 3: Elitist Trajectory Convergence and Non-Separable Coordinate-Wise Stalling -/

private theorem tendsto_of_antitone_of_forall_le_of_forall_pos_exists_lt {a : ℕ → ℝ} {c : ℝ}
    (ha : Antitone a) (hlow : ∀ k, c ≤ a k) (hup : ∀ ε > 0, ∃ k, a k < c + ε) :
    Tendsto a atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := hup ε hε
  filter_upwards [eventually_ge_atTop k₀] with k hk
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlow k))]
  linarith [ha hk]

private theorem tendsto_of_isCompact_of_unique_min {E : Type*} [MetricSpace E] {K : Set E}
    {g : E → ℝ} {seq : ℕ → E} {x_m : E} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hseq : ∀ k, seq k ∈ K) (huniq : ∀ z ∈ K, z ≠ x_m → g x_m < g z)
    (hlim : Tendsto (fun k ↦ g (seq k)) atTop (𝓝 (g x_m))) :
    Tendsto seq atTop (𝓝 x_m) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L := K \ Metric.ball x_m ε
  have hL_comp : IsCompact L := hK.diff Metric.isOpen_ball
  by_cases hLne : L.Nonempty
  · obtain ⟨z₀, hz₀L, hz₀_min⟩ := hL_comp.exists_isMinOn hLne (hg.mono Set.sdiff_subset)
    have hz₀_ne : z₀ ≠ x_m := fun heq ↦ hz₀L.2 (heq ▸ Metric.mem_ball_self hε)
    have hlt : g x_m < g z₀ := huniq z₀ hz₀L.1 hz₀_ne
    filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with k hk
    by_contra hdist
    have hmemL : seq k ∈ L := ⟨hseq k, fun hb ↦ hdist (Metric.mem_ball.mp hb)⟩
    exact (hz₀_min hmemL).not_gt hk
  · rw [Set.not_nonempty_iff_eq_empty] at hLne
    filter_upwards with k
    by_contra hdist
    have hmemL : seq k ∈ L := ⟨hseq k, fun hb ↦ hdist (Metric.mem_ball.mp hb)⟩
    rw [hLne] at hmemL
    exact hmemL

/-- Separable coordinate-wise elitist ITSO convergence: if `f(x) = ∑ j, fCoord j (x j)` has
continuous coordinate components on `[lb j, ub j]` with unique coordinate minimizers `x_m j`, each
marginal law `μ k j` is supported on `[lb j, ub j]` and converges weakly to
`diracProbMeasure (x_m j)`, and each coordinate `j` is selected infinitely often at uniform levels
bounded away from `0` and `1`, then `itsoTrajectory` converges to `x_m`. -/
theorem tendsto_itsoTrajectory_of_separable {n : ℕ} {lb ub : Fin n → ℝ}
    {fCoord : Fin n → ℝ → ℝ} {μ : ℕ → Fin n → ProbabilityMeasure ℝ}
    {x0 x_m : EuclideanSpace ℝ (Fin n)} {coords : ℕ → Fin n} {levels : ℕ → ℝ}
    (hx0 : x0 ∈ searchBox lb ub) (hxm : x_m ∈ searchBox lb ub)
    (hcont : ∀ j, ContinuousOn (fCoord j) (Set.Icc (lb j) (ub j)))
    (huniq : ∀ j z, z ∈ Set.Icc (lb j) (ub j) → z ≠ x_m j → fCoord j (x_m j) < fCoord j z)
    (hsupp : ∀ k j, (μ k j : Measure ℝ) (Set.Icc (lb j) (ub j))ᶜ = 0)
    (hlev : ∀ k, levels k ∈ Set.Ioo 0 1)
    (hdirac : ∀ j, Tendsto (fun k ↦ μ k j) atTop (𝓝 (diracProbMeasure (x_m j))))
    (hsched : ∀ j, ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ᶠ k in atTop, coords k = j ∧ levels k ∈ Set.Icc η (1 - η)) :
    Tendsto (itsoTrajectory (fun x ↦ ∑ j : Fin n, fCoord j (x j)) μ x0 coords levels)
      atTop (𝓝 x_m) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : Fin n, fCoord i (x i)
  let tr : ℕ → EuclideanSpace ℝ (Fin n) := itsoTrajectory f μ x0 coords levels
  have hdiff : ∀ (xStar : EuclideanSpace ℝ (Fin n)) (c : Fin n) (v : ℝ),
      f (updateCoord xStar c v) - f xStar = fCoord c v - fCoord c (xStar c) := by
    intro xStar c v
    dsimp [f]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single c (fun i _ hic ↦ ?_)
      (fun hc ↦ (hc (Finset.mem_univ c)).elim)).trans ?_
    · rw [updateCoord_of_ne xStar v hic, sub_self]
    · rw [updateCoord_same]
  have hmem : ∀ k, tr k ∈ searchBox lb ub :=
    itsoTrajectory_mem_searchBox f μ hx0 hsupp hlev
  refine tendsto_euclideanSpace_of_coord fun j ↦ ?_
  have hant : Antitone (fun k ↦ fCoord j (tr k j)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hsucc : tr (k + 1) = itsoStep f (μ k) (tr k) (coords k) (levels k) :=
      itsoTrajectory_succ f μ x0 coords levels k
    rw [hsucc, itsoStep_def, itsoCandidate_def]
    split_ifs with hacc
    · by_cases hjc : j = coords k
      · rw [← hjc] at hacc ⊢
        rw [updateCoord_same]
        have hd := hdiff (tr k) j ((μ k j : Measure ℝ).quantile (levels k))
        linarith
      · rw [updateCoord_of_ne _ _ hjc]
    · exact le_rfl
  have hstep_le : ∀ k, coords k = j →
      fCoord j (tr (k + 1) j) ≤ fCoord j ((μ k j : Measure ℝ).quantile (levels k)) := by
    intro k hcj
    have hsucc : tr (k + 1) = itsoStep f (μ k) (tr k) (coords k) (levels k) :=
      itsoTrajectory_succ f μ x0 coords levels k
    rw [hsucc, hcj, itsoStep_def, itsoCandidate_def]
    split_ifs with hacc
    · rw [updateCoord_same]
    · have hd := hdiff (tr k) j ((μ k j : Measure ℝ).quantile (levels k))
      linarith
  have hlow : ∀ k, fCoord j (x_m j) ≤ fCoord j (tr k j) := by
    intro k
    have hkj : tr k j ∈ Set.Icc (lb j) (ub j) := mem_searchBox_iff.mp (hmem k) j
    rcases eq_or_ne (tr k j) (x_m j) with heq | hne
    · rw [heq]
    · exact (huniq j (tr k j) hkj hne).le
  have hval_lim : Tendsto (fun k ↦ fCoord j (tr k j)) atTop (𝓝 (fCoord j (x_m j))) := by
    refine tendsto_of_antitone_of_forall_le_of_forall_pos_exists_lt hant hlow fun ε hε ↦ ?_
    have hxm_j : x_m j ∈ Set.Icc (lb j) (ub j) := mem_searchBox_iff.mp hxm j
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont j (x_m j) hxm_j) ε hε
    obtain ⟨η, hη_mem, hfreq⟩ := hsched j
    have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη_mem.1, by linarith [hη_mem.2]⟩
    have h1η_Ioo : 1 - η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hη_mem.2], by linarith [hη_mem.1]⟩
    have hq_lo := (Metric.tendsto_nhds.mp (tendsto_quantile_of_tendsto_dirac (hdirac j) hη_Ioo))
      δ hδ_pos
    have hq_hi := (Metric.tendsto_nhds.mp (tendsto_quantile_of_tendsto_dirac (hdirac j) h1η_Ioo))
      δ hδ_pos
    obtain ⟨k, ⟨hcj, hlk⟩, hd_lo, hd_hi⟩ := (hfreq.and_eventually (hq_lo.and hq_hi)).exists
    have hmono := (μ k j : Measure ℝ).monotoneOn_quantile
    have hle_lo : (μ k j : Measure ℝ).quantile η ≤ (μ k j : Measure ℝ).quantile (levels k) :=
      hmono hη_Ioo (hlev k) hlk.1
    have hle_hi : (μ k j : Measure ℝ).quantile (levels k) ≤ (μ k j : Measure ℝ).quantile (1 - η) :=
      hmono (hlev k) h1η_Ioo hlk.2
    rw [Real.dist_eq, abs_lt] at hd_lo hd_hi
    have hdist_q : dist ((μ k j : Measure ℝ).quantile (levels k)) (x_m j) < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hq_mem : (μ k j : Measure ℝ).quantile (levels k) ∈ Set.Icc (lb j) (ub j) :=
      Set.ordConnected_Icc.quantile_mem (ae_mem_Icc_of_compl_eq_zero (hsupp k j))
        (hlev k).1 (hlev k).2
    have hf_lt : fCoord j ((μ k j : Measure ℝ).quantile (levels k)) < fCoord j (x_m j) + ε := by
      have hd_f := hδ hq_mem hdist_q
      rw [Real.dist_eq, abs_lt] at hd_f
      linarith
    exact ⟨k + 1, (hstep_le k hcj).trans_lt hf_lt⟩
  exact tendsto_of_isCompact_of_unique_min isCompact_Icc (hcont j)
    (fun k ↦ mem_searchBox_iff.mp (hmem k) j) (huniq j) hval_lim

/-- Joint-coordinate inverse transform sampling candidate vector whose `j`-th coordinate is the
quantile of `μ j` at uniform level `r j`. -/
noncomputable def jointItsoCandidate {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ)
    (r : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ (μ j : Measure ℝ).quantile (r j))

/-- Explicit definition of `jointItsoCandidate`. -/
theorem jointItsoCandidate_def {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ) (r : Fin n → ℝ) :
    jointItsoCandidate μ r = WithLp.toLp 2 (fun j ↦ (μ j : Measure ℝ).quantile (r j)) := by
  rfl

/-- Coordinate evaluation of `jointItsoCandidate`. -/
@[simp, grind =]
theorem jointItsoCandidate_apply {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ) (r : Fin n → ℝ)
    (j : Fin n) :
    jointItsoCandidate μ r j = (μ j : Measure ℝ).quantile (r j) := by
  rfl

/-- One elitist step of joint-coordinate inverse transform sampling optimization, accepting
`jointItsoCandidate μ r` if and only if it does not increase `f`. -/
noncomputable def jointItsoStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if f (jointItsoCandidate μ r) ≤ f xStar then jointItsoCandidate μ r else xStar

/-- Explicit conditional definition of `jointItsoStep`. -/
theorem jointItsoStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    jointItsoStep f μ xStar r =
      if f (jointItsoCandidate μ r) ≤ f xStar then jointItsoCandidate μ r else xStar := by
  rfl

/-- A single elitist `jointItsoStep` never increases the objective value `f`. -/
theorem f_jointItsoStep_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    f (jointItsoStep f μ xStar r) ≤ f xStar := by
  rw [jointItsoStep_def]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Recursive trajectory of joint-coordinate elitist inverse transform sampling iterates. -/
noncomputable def jointItsoTrajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (levels : ℕ → Fin n → ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | k + 1 => jointItsoStep f (μ k) (jointItsoTrajectory f μ x0 levels k) (levels k)

/-- Initial iterate of `jointItsoTrajectory` at step `0`. -/
@[simp]
theorem jointItsoTrajectory_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (levels : ℕ → Fin n → ℝ) :
    jointItsoTrajectory f μ x0 levels 0 = x0 := by
  rfl

/-- One-step recursion equation for `jointItsoTrajectory` at step `k + 1`. -/
@[simp]
theorem jointItsoTrajectory_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (levels : ℕ → Fin n → ℝ) (k : ℕ) :
    jointItsoTrajectory f μ x0 levels (k + 1) =
      jointItsoStep f (μ k) (jointItsoTrajectory f μ x0 levels k) (levels k) := by
  rfl

/-- Objective values along any `jointItsoTrajectory` form a monotonically nonincreasing sequence. -/
theorem f_jointItsoTrajectory_antitone {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (levels : ℕ → Fin n → ℝ) :
    Antitone (fun k ↦ f (jointItsoTrajectory f μ x0 levels k)) :=
  antitone_nat_of_succ_le fun k ↦ f_jointItsoStep_le f (μ k) _ (levels k)

/-- At step `k + 1`, the objective value at `jointItsoTrajectory` is at most the value at the
proposed joint quantile candidate. -/
theorem f_jointItsoTrajectory_le_candidate {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (levels : ℕ → Fin n → ℝ) (k : ℕ) :
    f (jointItsoTrajectory f μ x0 levels (k + 1)) ≤
      f (jointItsoCandidate (μ k) (levels k)) := by
  rw [jointItsoTrajectory_succ, jointItsoStep_def]
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h

/-- Search-box invariance of `jointItsoTrajectory`. -/
theorem jointItsoTrajectory_mem_searchBox {n : ℕ} {lb ub : Fin n → ℝ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℕ → Fin n → ProbabilityMeasure ℝ)
    {x0 : EuclideanSpace ℝ (Fin n)} {levels : ℕ → Fin n → ℝ}
    (hx0 : x0 ∈ searchBox lb ub)
    (hsupp : ∀ k j, (μ k j : Measure ℝ) (Set.Icc (lb j) (ub j))ᶜ = 0)
    (hlev : ∀ k j, levels k j ∈ Set.Ioo 0 1) (k : ℕ) :
    jointItsoTrajectory f μ x0 levels k ∈ searchBox lb ub := by
  induction k with
  | zero => exact hx0
  | succ k ih =>
    rw [jointItsoTrajectory_succ, jointItsoStep_def]
    split_ifs
    · rw [mem_searchBox_iff]
      intro j
      rw [jointItsoCandidate_apply]
      exact Set.ordConnected_Icc.quantile_mem (ae_mem_Icc_of_compl_eq_zero (hsupp k j))
        (hlev k j).1 (hlev k j).2
    · exact ih

/-- Joint-coordinate elitist ITSO convergence: for any continuous objective `f` on `searchBox lb ub`
with unique global minimizer `x_m`, if each marginal law `μ k j` is supported on `[lb j, ub j]` and
converges weakly to `diracProbMeasure (x_m j)` and the uniform level vectors infinitely often lie
coordinatewise in `[η, 1 - η]` for some `η ∈ (0, 1 / 2)`, then `jointItsoTrajectory` converges to
`x_m`. -/
theorem tendsto_jointItsoTrajectory {n : ℕ} {lb ub : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℕ → Fin n → ProbabilityMeasure ℝ}
    {x0 x_m : EuclideanSpace ℝ (Fin n)} {levels : ℕ → Fin n → ℝ}
    (hx0 : x0 ∈ searchBox lb ub)
    (hf_cont : ContinuousOn f (searchBox lb ub))
    (hxm : argMinSet f (searchBox lb ub) = {x_m})
    (hsupp : ∀ k j, (μ k j : Measure ℝ) (Set.Icc (lb j) (ub j))ᶜ = 0)
    (hlev : ∀ k j, levels k j ∈ Set.Ioo 0 1)
    (hdirac : ∀ j, Tendsto (fun k ↦ μ k j) atTop (𝓝 (diracProbMeasure (x_m j))))
    (hsched : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ᶠ k in atTop, ∀ j, levels k j ∈ Set.Icc η (1 - η)) :
    Tendsto (jointItsoTrajectory f μ x0 levels) atTop (𝓝 x_m) := by
  let tr := jointItsoTrajectory f μ x0 levels
  have hxm_mem_arg : x_m ∈ argMinSet f (searchBox lb ub) := hxm ▸ Set.mem_singleton x_m
  have hxm_box : x_m ∈ searchBox lb ub := (mem_argMinSet_iff.mp hxm_mem_arg).1
  have hxm_le : ∀ z ∈ searchBox lb ub, f x_m ≤ f z := (mem_argMinSet_iff.mp hxm_mem_arg).2
  have huniq : ∀ z ∈ searchBox lb ub, z ≠ x_m → f x_m < f z := by
    intro z hz hne
    refine lt_of_le_of_ne (hxm_le z hz) fun heq ↦ hne ?_
    have hz_arg : z ∈ argMinSet f (searchBox lb ub) :=
      mem_argMinSet_iff.mpr ⟨hz, fun y hy ↦ heq.symm.le.trans (hxm_le y hy)⟩
    rwa [hxm, Set.mem_singleton_iff] at hz_arg
  have hmem : ∀ k, tr k ∈ searchBox lb ub :=
    jointItsoTrajectory_mem_searchBox f μ hx0 hsupp hlev
  have hval_lim : Tendsto (fun k ↦ f (tr k)) atTop (𝓝 (f x_m)) := by
    refine tendsto_of_antitone_of_forall_le_of_forall_pos_exists_lt
      (f_jointItsoTrajectory_antitone f μ x0 levels)
      (fun k ↦ hxm_le (tr k) (hmem k)) fun ε hε ↦ ?_
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont x_m hxm_box) ε hε
    obtain ⟨δ, hδ_pos, hδ_equiv⟩ :=
      Metric.continuousAt_iff.mp
        ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt (x := WithLp.ofLp x_m))
        δ₀ hδ₀_pos
    obtain ⟨η, hη_mem, hfreq⟩ := hsched
    have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη_mem.1, by linarith [hη_mem.2]⟩
    have h1η_Ioo : 1 - η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hη_mem.2], by linarith [hη_mem.1]⟩
    have hev_all : ∀ᶠ k in atTop, ∀ j : Fin n,
        dist ((μ k j : Measure ℝ).quantile η) (x_m j) < δ ∧
          dist ((μ k j : Measure ℝ).quantile (1 - η)) (x_m j) < δ :=
      eventually_all.mpr fun j ↦
        ((Metric.tendsto_nhds.mp (tendsto_quantile_of_tendsto_dirac (hdirac j) hη_Ioo))
          δ hδ_pos).and
          ((Metric.tendsto_nhds.mp (tendsto_quantile_of_tendsto_dirac (hdirac j) h1η_Ioo))
            δ hδ_pos)
    obtain ⟨k, hlk, hdk⟩ := (hfreq.and_eventually hev_all).exists
    let cand := jointItsoCandidate (μ k) (levels k)
    have hcand_box : cand ∈ searchBox lb ub := by
      rw [mem_searchBox_iff]
      intro j
      rw [jointItsoCandidate_apply]
      exact Set.ordConnected_Icc.quantile_mem (ae_mem_Icc_of_compl_eq_zero (hsupp k j))
        (hlev k j).1 (hlev k j).2
    have hpi_dist : dist (WithLp.ofLp cand) (WithLp.ofLp x_m) < δ := by
      refine (dist_pi_lt_iff hδ_pos).mpr fun j ↦ ?_
      obtain ⟨hd_lo, hd_hi⟩ := hdk j
      have hmono := (μ k j : Measure ℝ).monotoneOn_quantile
      have hle_lo := hmono hη_Ioo (hlev k j) (hlk j).1
      have hle_hi := hmono (hlev k j) h1η_Ioo (hlk j).2
      rw [Real.dist_eq, abs_lt] at hd_lo hd_hi ⊢
      change _ < cand j - x_m j ∧ cand j - x_m j < _
      rw [jointItsoCandidate_apply]
      exact ⟨by linarith, by linarith⟩
    have hcand_dist : dist cand x_m < δ₀ := hδ_equiv hpi_dist
    have hf_lt : f cand < f x_m + ε := by
      have hd_f := hδ₀ hcand_box hcand_dist
      rw [Real.dist_eq, abs_lt] at hd_f
      linarith
    exact ⟨k + 1, (f_jointItsoTrajectory_le_candidate f μ x0 levels k).trans_lt hf_lt⟩
  exact tendsto_of_isCompact_of_unique_min (isCompact_searchBox lb ub) hf_cont hmem huniq hval_lim

private theorem euclideanSpace_ext {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ j, x j = y j) : x = y :=
  WithLp.ofLp_injective 2 (funext h)

/-- Non-separable continuous bilinear objective `x 0 + x 1 - 4 * x 0 * x 1` on `ℝ²`, which has a
strict coordinate-wise minimum at `(0, 0)` while attaining its unique global minimum on `[0, 1]²`
at `(1, 1)`. -/
def bilinearTrapObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + x 1 - 4 * x 0 * x 1

/-- Explicit formula for `bilinearTrapObjective`. -/
theorem bilinearTrapObjective_def (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearTrapObjective x = x 0 + x 1 - 4 * x 0 * x 1 := by
  rfl

/-- Continuity of `bilinearTrapObjective` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_bilinearTrapObjective : Continuous bilinearTrapObjective := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  unfold bilinearTrapObjective
  exact (h0.add h1).sub ((continuous_const.mul h0).mul h1)

/-- On `[0, 1]²`, the unique global minimizer of `bilinearTrapObjective` is `(1, 1)` (with minimum
value `-2`). -/
theorem argMinSet_bilinearTrapObjective :
    argMinSet bilinearTrapObjective (searchBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1)) =
      {constVec 2 1} := by
  ext x
  rw [mem_argMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx_box, hmin⟩
    have hx0 := mem_searchBox_iff.mp hx_box 0
    have hx1 := mem_searchBox_iff.mp hx_box 1
    have h1_mem : constVec 2 1 ∈ searchBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) :=
      constVec_mem_searchBox fun _ ↦ ⟨zero_le_one, le_rfl⟩
    have hle := hmin (constVec 2 1) h1_mem
    rw [bilinearTrapObjective_def, bilinearTrapObjective_def, constVec_apply, constVec_apply] at hle
    have hid : x 0 + x 1 - 4 * x 0 * x 1 + 2 =
        2 * (1 - x 0 * x 1) + x 0 * (1 - x 1) + x 1 * (1 - x 0) := by
      ring
    have hprod_le : x 0 * x 1 ≤ 1 := by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
    have hterm1 : 0 ≤ 1 - x 0 * x 1 := sub_nonneg.mpr hprod_le
    have hterm2 : 0 ≤ x 0 * (1 - x 1) := mul_nonneg hx0.1 (sub_nonneg.mpr hx1.2)
    have hterm3 : 0 ≤ x 1 * (1 - x 0) := mul_nonneg hx1.1 (sub_nonneg.mpr hx0.2)
    have hprod_eq : x 0 * x 1 = 1 := by linarith
    have hx0_eq : x 0 = 1 := by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
    have hx1_eq : x 1 = 1 := by nlinarith [hx0_eq]
    refine euclideanSpace_ext fun j ↦ ?_
    fin_cases j
    · simpa using hx0_eq
    · simpa using hx1_eq
  · rintro rfl
    refine ⟨constVec_mem_searchBox fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun y hy ↦ ?_⟩
    have hy0 := mem_searchBox_iff.mp hy 0
    have hy1 := mem_searchBox_iff.mp hy 1
    rw [bilinearTrapObjective_def, bilinearTrapObjective_def, constVec_apply, constVec_apply]
    have hid : y 0 + y 1 - 4 * y 0 * y 1 + 2 =
        2 * (1 - y 0 * y 1) + y 0 * (1 - y 1) + y 1 * (1 - y 0) := by
      ring
    have hprod_le : y 0 * y 1 ≤ 1 := by nlinarith [hy0.1, hy0.2, hy1.1, hy1.2]
    have hterm1 : 0 ≤ 1 - y 0 * y 1 := sub_nonneg.mpr hprod_le
    have hterm2 : 0 ≤ y 0 * (1 - y 1) := mul_nonneg hy0.1 (sub_nonneg.mpr hy1.2)
    have hterm3 : 0 ≤ y 1 * (1 - y 0) := mul_nonneg hy1.1 (sub_nonneg.mpr hy0.2)
    linarith

/-- Starting at `(0, 0)`, every iterate of single-coordinate elitist `itsoTrajectory` on
`bilinearTrapObjective` remains identically `(0, 0)` for any marginal laws supported on `[0, 1]`,
any coordinate schedule, and any interior uniform levels in `(0, 1)`. -/
theorem itsoTrajectory_bilinearTrapObjective_eq_zero
    (μ : ℕ → Fin 2 → ProbabilityMeasure ℝ) (coords : ℕ → Fin 2) (levels : ℕ → ℝ)
    (hsupp : ∀ k j, (μ k j : Measure ℝ) (Set.Icc 0 1)ᶜ = 0)
    (hlev : ∀ k, levels k ∈ Set.Ioo 0 1) (k : ℕ) :
    itsoTrajectory bilinearTrapObjective μ (constVec 2 0) coords levels k = constVec 2 0 := by
  induction k with
  | zero => exact itsoTrajectory_zero _ _ _ _ _
  | succ k ih =>
    rw [itsoTrajectory_succ, ih, itsoStep_def, itsoCandidate_def]
    have hstep_coord : ∀ (j : Fin 2) (q : ℝ), 0 ≤ q →
        (if bilinearTrapObjective (updateCoord (constVec 2 0) j q) ≤
            bilinearTrapObjective (constVec 2 0)
          then updateCoord (constVec 2 0) j q else constVec 2 0) = constVec 2 0 := by
      intro j q hq0_nn
      have hval_zero : bilinearTrapObjective (constVec 2 0) = 0 := by
        simp [bilinearTrapObjective_def]
      have hval_cand : bilinearTrapObjective (updateCoord (constVec 2 0) j q) = q := by
        by_cases hj0 : j = 0
        · subst hj0
          rw [bilinearTrapObjective_def, updateCoord_same,
            updateCoord_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), constVec_apply]
          ring
        · have hj1 : j = 1 := by omega
          subst hj1
          rw [bilinearTrapObjective_def, updateCoord_same,
            updateCoord_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), constVec_apply]
          ring
      rw [hval_cand, hval_zero]
      split_ifs with hq_le
      · have hq_eq : q = 0 := le_antisymm hq_le hq0_nn
        rw [hq_eq]
        refine euclideanSpace_ext fun i ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      · rfl
    have hq_mem : (μ k (coords k) : Measure ℝ).quantile (levels k) ∈ Set.Icc (0 : ℝ) 1 :=
      Set.ordConnected_Icc.quantile_mem (ae_mem_Icc_of_compl_eq_zero (hsupp k (coords k)))
        (hlev k).1 (hlev k).2
    exact hstep_coord (coords k) _ hq_mem.1

/-- Explicit non-separable witness on `[0, 1]²`: smooth Gaussian-kernel marginals converging weakly
to `diracProbMeasure 1` in both coordinates, an alternating coordinate schedule, and interior level
`1 / 2` for which single-coordinate elitist `itsoTrajectory` stays trapped at `(0, 0)` and fails to
converge to the unique global minimizer `(1, 1)` of `bilinearTrapObjective`. -/
theorem exists_dirac_marginals_not_tendsto_itsoTrajectory_bilinearTrap :
    ∃ (μ : ℕ → Fin 2 → ProbabilityMeasure ℝ) (coords : ℕ → Fin 2) (levels : ℕ → ℝ),
      (∀ k j, (μ k j : Measure ℝ) (Set.Icc 0 1)ᶜ = 0) ∧
      (∀ k, levels k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ j, Tendsto (fun k ↦ μ k j) atTop (𝓝 (diracProbMeasure (constVec 2 1 j)))) ∧
      (∀ j, ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∃ᶠ k in atTop, coords k = j ∧ levels k ∈ Set.Icc η (1 - η)) ∧
      (∀ k, itsoTrajectory bilinearTrapObjective μ (constVec 2 0) coords levels k =
        constVec 2 0) ∧
      ¬ Tendsto (itsoTrajectory bilinearTrapObjective μ (constVec 2 0) coords levels)
          atTop (𝓝 (constVec 2 1)) := by
  have hh_cont : ContinuousOn (fun z : ℝ ↦ (z - 1) ^ 2) (Set.Icc 0 1) := by fun_prop
  let μ : ℕ → Fin 2 → ProbabilityMeasure ℝ := fun k _ ↦
    kernelGaussianProbMeasure 0 1 (fun z ↦ (z - 1) ^ 2) (fun i : ℕ ↦ (i : ℝ))
      zero_lt_one hh_cont k
  let coords : ℕ → Fin 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k two_pos⟩
  let levels : ℕ → ℝ := fun _ ↦ 1 / 2
  have hsupp : ∀ k j, (μ k j : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 := fun k _ ↦
    kernelGaussianProbMeasure_compl_Icc_eq_zero 0 1 _ _ zero_lt_one hh_cont k
  have hlev : ∀ k, levels k ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by dsimp [levels]; norm_num
  refine ⟨μ, coords, levels, hsupp, hlev, ?_, ?_,
    itsoTrajectory_bilinearTrapObjective_eq_zero μ coords levels hsupp hlev, ?_⟩
  · intro j
    rw [constVec_apply]
    refine tendsto_kernelGaussianProbMeasure_dirac zero_lt_one hh_cont
      ⟨zero_le_one, le_rfl⟩ (by norm_num) (fun z _ hne ↦ ?_) tendsto_natCast_atTop_atTop
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    simpa using sq_pos_of_ne_zero hsub
  · intro j
    refine ⟨1 / 4, by norm_num, ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    fin_cases j
    · refine ⟨2 * N, by omega, ?_, by dsimp [levels]; norm_num⟩
      ext
      simp [coords]
    · refine ⟨2 * N + 1, by omega, ?_, by dsimp [levels]; norm_num⟩
      ext
      simp [coords, Nat.add_mod]
  · intro hlim
    have hconst : Tendsto (fun _ : ℕ ↦ constVec 2 (0 : ℝ)) atTop (𝓝 (constVec 2 1)) :=
      hlim.congr (itsoTrajectory_bilinearTrapObjective_eq_zero μ coords levels hsupp hlev)
    have heq : constVec 2 (0 : ℝ) = constVec 2 1 := tendsto_const_nhds_iff.mp hconst
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp at h

/-! ### Section 4: Repaired First-Moment Quantile Equivalence and Counterexamples -/

/-- Inverse transform sampling identity for absolute deviations: for any real probability measure
`ν` and reference point `x_m`, `∫ y in 0..1, |quantile ν y - x_m| = ∫ x, |x - x_m| ∂ν`. -/
theorem integral_abs_quantile_sub_eq_integral_abs_sub (ν : ProbabilityMeasure ℝ) (x_m : ℝ) :
    ∫ y in (0 : ℝ)..1, |(ν : Measure ℝ).quantile y - x_m| =
      ∫ x, |x - x_m| ∂(ν : Measure ℝ) := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← integral_map (f := fun x : ℝ ↦ |x - x_m|) (ν : Measure ℝ).measurable_quantile.aemeasurable
      ((continuous_id.sub continuous_const).abs.aestronglyMeasurable),
    Measure.map_quantile_volume_Ioo]

private theorem integrable_abs_sub_of_compl_Icc_eq_zero {lb ub x_m : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Set.Icc lb ub)ᶜ = 0) :
    Integrable (fun x : ℝ ↦ |x - x_m|) μ :=
  ((integrable_id_of_compl_Icc_eq_zero hsupp).sub (integrable_const x_m)).norm

/-- Sharp `L^1` quantile characterization of weak Dirac convergence on `[lb, ub]`: a sequence of
probability measures `μ` supported on `[lb, ub]` converges weakly to `diracProbMeasure x_m` if and
only if `∫ y in 0..1, |quantile (μ i) y - x_m|` converges to `0`. -/
theorem tendsto_dirac_iff_tendsto_l1_quantile {lb ub x_m : ℝ} {μ : ℕ → ProbabilityMeasure ℝ}
    (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) :
    Tendsto μ atTop (𝓝 (diracProbMeasure x_m)) ↔
      Tendsto (fun i ↦ ∫ y in (0 : ℝ)..1, |(μ i : Measure ℝ).quantile y - x_m|) atTop (𝓝 0) := by
  constructor
  · exact tendsto_l1_quantile_of_tendsto_dirac hsupp
  · intro hl1
    have hl1' : Tendsto (fun i ↦ ∫ x, |x - x_m| ∂(μ i : Measure ℝ)) atTop (𝓝 0) := by
      simpa only [integral_abs_quantile_sub_eq_integral_abs_sub] using hl1
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    rw [coe_diracProbMeasure, integral_dirac, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp φ.continuous.continuousAt (ε / 2) (half_pos hε)
    let C : ℝ := (2 * ‖φ‖ + 1) / δ
    have hC_pos : 0 < C := div_pos (by linarith [norm_nonneg φ]) hδ_pos
    have hpoint : ∀ x : ℝ, |φ x - φ x_m| ≤ ε / 2 + C * |x - x_m| := by
      intro x
      by_cases hlt : |x - x_m| < δ
      · have hd : dist x x_m < δ := by rwa [Real.dist_eq]
        have hφd : |φ x - φ x_m| < ε / 2 := by simpa [Real.dist_eq] using hδ hd
        have hnn : 0 ≤ C * |x - x_m| := mul_nonneg hC_pos.le (abs_nonneg _)
        linarith
      · push Not at hlt
        have htri : |φ x - φ x_m| ≤ 2 * ‖φ‖ := by
          have h1 : |φ x| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x
          have h2 : |φ x_m| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x_m
          linarith [abs_sub (φ x) (φ x_m)]
        have hCδ : 2 * ‖φ‖ + 1 ≤ C * |x - x_m| := by
          have hmul : C * δ ≤ C * |x - x_m| := mul_le_mul_of_nonneg_left hlt hC_pos.le
          have heq : C * δ = 2 * ‖φ‖ + 1 := div_mul_cancel₀ _ hδ_pos.ne'
          linarith
        linarith
    have hev := (Metric.tendsto_nhds.mp hl1') ((ε / 2) / C) (div_pos (half_pos hε) hC_pos)
    filter_upwards [hev] with i hi
    let ν : Measure ℝ := μ i
    have hint_abs : Integrable (fun x : ℝ ↦ |x - x_m|) ν :=
      integrable_abs_sub_of_compl_Icc_eq_zero (hsupp i)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hi
    rw [Real.dist_eq]
    have hsub : (∫ x, φ x ∂ν) - φ x_m = ∫ x, (φ x - φ x_m) ∂ν := by
      rw [integral_sub (φ.integrable ν) (integrable_const _), integral_const, probReal_univ,
        one_smul]
    have habs : |∫ x, (φ x - φ x_m) ∂ν| ≤ ∫ x, |φ x - φ x_m| ∂ν := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ φ x - φ x_m)
    have hmono : ∫ x, |φ x - φ x_m| ∂ν ≤ ε / 2 + C * ∫ x, |x - x_m| ∂ν := by
      calc ∫ x, |φ x - φ x_m| ∂ν
          ≤ ∫ x, (ε / 2 + C * |x - x_m|) ∂ν :=
            integral_mono ((φ.integrable ν).sub (integrable_const _)).norm
              ((integrable_const (ε / 2)).add (hint_abs.const_mul C)) hpoint
        _ = ε / 2 + C * ∫ x, |x - x_m| ∂ν := by
            rw [integral_add (integrable_const _) (hint_abs.const_mul C),
              integral_const, probReal_univ, one_smul, integral_const_mul]
    have hC_lt : C * ∫ x, |x - x_m| ∂ν < ε / 2 := (lt_div_iff₀' hC_pos).mp hi
    rw [hsub]
    linarith

/-- A probability measure `ν` supported on `[lb, ub]` equals `diracProbMeasure x_m` if and only if
`∫ y in 0..1, |quantile ν y - x_m| = 0`. -/
theorem eq_diracProbMeasure_iff_integral_abs_quantile_sub_eq_zero {lb ub x_m : ℝ}
    {ν : ProbabilityMeasure ℝ} (hsupp : (ν : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) :
    ν = diracProbMeasure x_m ↔
      ∫ y in (0 : ℝ)..1, |(ν : Measure ℝ).quantile y - x_m| = 0 := by
  have hiff := tendsto_dirac_iff_tendsto_l1_quantile (μ := fun _ : ℕ ↦ ν) (x_m := x_m)
    (fun _ ↦ hsupp)
  simpa only [tendsto_const_nhds_iff] using hiff

/-- For every probability measure `ν` supported on `[lb, ub]` distinct from `diracProbMeasure x_m`,
the `L^1` quantile discrepancy `∫ y in 0..1, |quantile ν y - x_m|` is strictly positive. -/
theorem pos_integral_abs_quantile_sub_of_ne_dirac {lb ub x_m : ℝ} {ν : ProbabilityMeasure ℝ}
    (hsupp : (ν : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) (hne : ν ≠ diracProbMeasure x_m) :
    0 < ∫ y in (0 : ℝ)..1, |(ν : Measure ℝ).quantile y - x_m| :=
  lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
    (Ne.symm ((eq_diracProbMeasure_iff_integral_abs_quantile_sub_eq_zero hsupp).not.mp hne))

/-- Lower-endpoint first-moment equivalence: when the target point is the lower bound `lb`, weak
convergence of probability measures `μ i` supported on `[lb, ub]` to `diracProbMeasure lb` is
equivalent to convergence of their signed expectations `∫ x, x ∂(μ i)` to `lb`. -/
theorem tendsto_dirac_iff_tendsto_expectation_of_eq_lb {lb ub : ℝ}
    {μ : ℕ → ProbabilityMeasure ℝ} (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) :
    Tendsto μ atTop (𝓝 (diracProbMeasure lb)) ↔
      Tendsto (fun i ↦ ∫ x, x ∂(μ i : Measure ℝ)) atTop (𝓝 lb) := by
  rw [tendsto_dirac_iff_tendsto_l1_quantile hsupp]
  have heq : (fun i ↦ ∫ y in (0 : ℝ)..1, |(μ i : Measure ℝ).quantile y - lb|) =
      fun i ↦ (∫ x, x ∂(μ i : Measure ℝ)) - lb := by
    ext i
    rw [integral_abs_quantile_sub_eq_integral_abs_sub]
    have hae : ∀ᵐ x ∂(μ i : Measure ℝ), |x - lb| = x - lb := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero (hsupp i)] with x hx
      exact abs_of_nonneg (sub_nonneg.mpr hx.1)
    rw [integral_congr_ae hae,
      integral_sub (integrable_id_of_compl_Icc_eq_zero (hsupp i)) (integrable_const lb),
      integral_const, probReal_univ, one_smul]
  rw [heq]
  constructor
  · intro h
    simpa using h.add_const lb
  · intro h
    simpa using h.sub_const lb

/-- Upper-endpoint first-moment equivalence: when the target point is the upper bound `ub`, weak
convergence of probability measures `μ i` supported on `[lb, ub]` to `diracProbMeasure ub` is
equivalent to convergence of their signed expectations `∫ x, x ∂(μ i)` to `ub`. -/
theorem tendsto_dirac_iff_tendsto_expectation_of_eq_ub {lb ub : ℝ}
    {μ : ℕ → ProbabilityMeasure ℝ} (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0) :
    Tendsto μ atTop (𝓝 (diracProbMeasure ub)) ↔
      Tendsto (fun i ↦ ∫ x, x ∂(μ i : Measure ℝ)) atTop (𝓝 ub) := by
  rw [tendsto_dirac_iff_tendsto_l1_quantile hsupp]
  have heq : (fun i ↦ ∫ y in (0 : ℝ)..1, |(μ i : Measure ℝ).quantile y - ub|) =
      fun i ↦ ub - ∫ x, x ∂(μ i : Measure ℝ) := by
    ext i
    rw [integral_abs_quantile_sub_eq_integral_abs_sub]
    have hae : ∀ᵐ x ∂(μ i : Measure ℝ), |x - ub| = ub - x := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero (hsupp i)] with x hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      ring
    rw [integral_congr_ae hae,
      integral_sub (integrable_const ub) (integrable_id_of_compl_Icc_eq_zero (hsupp i)),
      integral_const, probReal_univ, one_smul]
  rw [heq]
  constructor
  · intro h
    have hneg := h.neg
    simpa [sub_eq_add_neg] using hneg.add_const ub
  · intro h
    simpa using (tendsto_const_nhds (x := ub)).sub h

/-- Every density-based `kernelProbMeasure` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_kernelProbMeasure {lb ub : ℝ} {w : ℝ → ℝ} (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) :
    NullSingletonClass (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) := by
  refine ⟨fun x ↦ ?_⟩
  rw [coe_kernelProbMeasure]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

/-- No density-based `kernelProbMeasure` equals any Dirac point mass `diracProbMeasure x_m`. -/
theorem kernelProbMeasure_ne_dirac {lb ub : ℝ} {w : ℝ → ℝ} (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) (x_m : ℝ) :
    kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos ≠ diracProbMeasure x_m := by
  intro heq
  have h := nullSingletonClass_kernelProbMeasure hlu hw_int hw_nonneg hw_pos
  have h0 : (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) {x_m} = 0 :=
    measure_singleton x_m
  rw [heq, coe_diracProbMeasure, Measure.dirac_apply' _ (measurableSet_singleton x_m)] at h0
  simp at h0

/-- Uniform probability measure on `[lb, ub]` for `lb < ub`, constructed as the constant-weight
specialization of `kernelProbMeasure`. -/
noncomputable def uniformIccProbMeasure (lb ub : ℝ) (hlu : lb < ub) : ProbabilityMeasure ℝ :=
  kernelProbMeasure lb ub (fun _ ↦ 1) hlu
    (integrableOn_const measure_Icc_lt_top.ne)
    (fun _ _ ↦ zero_le_one)
    (by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      exact sub_pos.mpr hlu)

/-- Explicit `kernelProbMeasure` presentation of `uniformIccProbMeasure`. -/
theorem uniformIccProbMeasure_def (lb ub : ℝ) (hlu : lb < ub) :
    uniformIccProbMeasure lb ub hlu =
      kernelProbMeasure lb ub (fun _ ↦ 1) hlu
        (integrableOn_const measure_Icc_lt_top.ne)
        (fun _ _ ↦ zero_le_one)
        (by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          exact sub_pos.mpr hlu) := by
  rfl

/-- `uniformIccProbMeasure lb ub hlu` assigns zero mass outside `[lb, ub]`. -/
theorem uniformIccProbMeasure_compl_Icc_eq_zero (lb ub : ℝ) (hlu : lb < ub) :
    (uniformIccProbMeasure lb ub hlu : Measure ℝ) (Set.Icc lb ub)ᶜ = 0 := by
  rw [uniformIccProbMeasure_def]
  exact kernelProbMeasure_compl_Icc_eq_zero lb ub (fun _ ↦ 1) hlu _ _ _

/-- `uniformIccProbMeasure lb ub hlu` is distinct from every `diracProbMeasure x_m`. -/
theorem uniformIccProbMeasure_ne_dirac (lb ub : ℝ) (hlu : lb < ub) (x_m : ℝ) :
    uniformIccProbMeasure lb ub hlu ≠ diracProbMeasure x_m := by
  rw [uniformIccProbMeasure_def]
  exact kernelProbMeasure_ne_dirac hlu _ _ _ x_m

/-- The expectation of `uniformIccProbMeasure lb ub hlu` is the interval midpoint
`(lb + ub) / 2`. -/
theorem expectation_uniformIccProbMeasure (lb ub : ℝ) (hlu : lb < ub) :
    ∫ x, x ∂(uniformIccProbMeasure lb ub hlu : Measure ℝ) = (lb + ub) / 2 := by
  rw [uniformIccProbMeasure_def, expectation_kernelProbMeasure]
  have hcongr : Set.EqOn (fun ξ ↦ ξ * normalizedKernelPdf lb ub (fun _ ↦ 1) ξ)
      (fun ξ ↦ ξ / (ub - lb)) (Set.uIcc lb ub) := by
    intro ξ hξ
    dsimp only
    rw [Set.uIcc_of_le hlu.le] at hξ
    rw [normalizedKernelPdf_of_mem (fun _ ↦ 1) hξ, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, mul_one_div]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
  have h2int : ∫ ξ in lb..ub, (2 : ℝ) * ξ = ub ^ 2 - lb ^ 2 := by
    have hderiv : ∀ ξ ∈ Set.uIcc lb ub, HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℝ) * ξ) ξ := by
      intro ξ _
      convert hasDerivAt_pow 2 ξ using 1
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable lb ub)
  rw [intervalIntegral.integral_const_mul] at h2int
  have hint_id : ∫ ξ in lb..ub, ξ = (ub ^ 2 - lb ^ 2) / 2 := by linarith
  rw [hint_id]
  have hne : ub - lb ≠ 0 := (sub_pos.mpr hlu).ne'
  field_simp [hne]
  ring

/-- Integrating the quantile function of `uniformIccProbMeasure lb ub hlu` over `0..1` gives the
midpoint `(lb + ub) / 2`. -/
theorem integral_quantile_uniformIccProbMeasure (lb ub : ℝ) (hlu : lb < ub) :
    ∫ y in (0 : ℝ)..1, (uniformIccProbMeasure lb ub hlu : Measure ℝ).quantile y =
      (lb + ub) / 2 := by
  rw [integral_quantile_eq_expectation, expectation_uniformIccProbMeasure]

/-- On `[0, 10]`, the unique global minimizer of `fig1Objective` is `5`. -/
theorem argMinSet_fig1Objective_Icc_zero_ten :
    argMinSet fig1Objective (Set.Icc 0 10) = {5} := by
  ext x
  rw [mem_argMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : fig1Objective x ≤ fig1Objective 5 := hmin 5 (by norm_num)
    rw [fig1Objective_def, fig1Objective_def] at hle
    have h0 : (x - 5) ^ 2 ≤ 0 := by linarith
    have heq : x - 5 = 0 := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    linarith
  · rintro rfl
    exact ⟨by norm_num, fun y _ ↦ by simp [fig1Objective_def, sq_nonneg]⟩

/-- Interior signed-expectation counterexample on `[0, 10]` for `fig1Objective`: `5` is the unique
global minimizer of `fig1Objective` on `[0, 10]`, and the stationary uniform law
`uniformIccProbMeasure 0 10` is supported on `[0, 10]`, never converges weakly to
`diracProbMeasure 5`, yet has inverse-transform quantile integral and expectation identically equal
to `5`. -/
theorem uniformIcc_zero_ten_counterexample_lemma1 (hlu : (0 : ℝ) < 10 := by norm_num) :
    argMinSet fig1Objective (Set.Icc 0 10) = {5} ∧
    (uniformIccProbMeasure 0 10 hlu : Measure ℝ) (Set.Icc 0 10)ᶜ = 0 ∧
    uniformIccProbMeasure 0 10 hlu ≠ diracProbMeasure 5 ∧
    ¬ Tendsto (fun _ : ℕ ↦ uniformIccProbMeasure 0 10 hlu) atTop (𝓝 (diracProbMeasure 5)) ∧
    ∫ y in (0 : ℝ)..1, (uniformIccProbMeasure 0 10 hlu : Measure ℝ).quantile y = 5 ∧
    Tendsto (fun _ : ℕ ↦ ∫ x, x ∂(uniformIccProbMeasure 0 10 hlu : Measure ℝ)) atTop (𝓝 5) := by
  have hne : uniformIccProbMeasure 0 10 hlu ≠ diracProbMeasure 5 :=
    uniformIccProbMeasure_ne_dirac 0 10 hlu 5
  have hexp : ∫ x, x ∂(uniformIccProbMeasure 0 10 hlu : Measure ℝ) = 5 := by
    rw [expectation_uniformIccProbMeasure]
    norm_num
  refine ⟨argMinSet_fig1Objective_Icc_zero_ten,
    uniformIccProbMeasure_compl_Icc_eq_zero 0 10 hlu,
    hne,
    fun hlim ↦ hne (tendsto_const_nhds_iff.mp hlim),
    by rw [integral_quantile_eq_expectation, hexp],
    by simpa only [hexp] using tendsto_const_nhds⟩

/-- When the marginal law `μ j` is atomless (`NullSingletonClass`) and `xStar j ≠ x_m j`, the set
of interior uniform draws `r ∈ (0, 1)` for which one `itsoStep` at coordinate `j` lands on `x_m`
has Lebesgue measure zero. -/
theorem measure_itsoStep_eq_zero_of_nullSingletonClass {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Fin n → ProbabilityMeasure ℝ)
    {xStar x_m : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    [NullSingletonClass (μ j : Measure ℝ)] (hne : xStar j ≠ x_m j) :
    volume {r ∈ Set.Ioo (0 : ℝ) 1 | itsoStep f μ xStar j r = x_m} = 0 := by
  have hsub : {r ∈ Set.Ioo (0 : ℝ) 1 | itsoStep f μ xStar j r = x_m} ⊆
      (μ j : Measure ℝ).quantile ⁻¹' {x_m j} ∩ Set.Ioo (0 : ℝ) 1 := by
    rintro r ⟨hr_Ioo, hstep⟩
    refine ⟨?_, hr_Ioo⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    rw [itsoStep_def, itsoCandidate_def] at hstep
    split_ifs at hstep with hacc
    · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hstep
      simpa using hj
    · exact (hne (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hstep)).elim
  refine measure_mono_null hsub ?_
  have hm_pre : MeasurableSet ((μ j : Measure ℝ).quantile ⁻¹' {x_m j}) :=
    (μ j : Measure ℝ).measurable_quantile (measurableSet_singleton (x_m j))
  rw [← Measure.restrict_apply hm_pre,
    ← Measure.map_apply (μ j : Measure ℝ).measurable_quantile (measurableSet_singleton (x_m j)),
    Measure.map_quantile_volume_Ioo]
  exact measure_singleton (x_m j)

/-- One-step finite-budget comparison on `[0, 10]` for `fig1Objective`: the unique global minimizer
on `searchBox (fun _ ↦ 0) (fun _ ↦ 10)` in dimension `1` is `constVec 1 5`, the deterministic
midpoint query `constVec 1 ((0 + 10) / 2)` belongs to `argMinSet` in one evaluation, whereas for
every density-based `kernelProbMeasure 0 10 w` starting from `constVec 1 0`, the Lebesgue measure
of uniform draws `r ∈ (0, 1)` for which one `itsoStep` reaches `constVec 1 5` is `0`. -/
theorem measure_itsoStep_eq_min_zero_of_kernelProbMeasure {w : ℝ → ℝ}
    (hlu : (0 : ℝ) < 10) (hw_int : IntegrableOn w (Set.Icc 0 10))
    (hw_nonneg : ∀ x ∈ Set.Icc 0 10, 0 ≤ w x) (hw_pos : 0 < ∫ ξ in (0 : ℝ)..10, w ξ) :
    argMinSet (fun x : EuclideanSpace ℝ (Fin 1) ↦ fig1Objective (x 0))
        (searchBox (fun _ ↦ 0) (fun _ ↦ 10)) = {constVec 1 5} ∧
      constVec 1 ((0 + 10) / 2) ∈
        argMinSet (fun x : EuclideanSpace ℝ (Fin 1) ↦ fig1Objective (x 0))
          (searchBox (fun _ ↦ 0) (fun _ ↦ 10)) ∧
      volume {r ∈ Set.Ioo (0 : ℝ) 1 |
        itsoStep (fun x : EuclideanSpace ℝ (Fin 1) ↦ fig1Objective (x 0))
          (fun _ ↦ kernelProbMeasure 0 10 w hlu hw_int hw_nonneg hw_pos)
          (constVec 1 0) 0 r = constVec 1 5} = 0 := by
  have harg : argMinSet (fun x : EuclideanSpace ℝ (Fin 1) ↦ fig1Objective (x 0))
      (searchBox (fun _ ↦ 0) (fun _ ↦ 10)) = {constVec 1 5} := by
    ext x
    rw [mem_argMinSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hmin⟩
      have h5_box : constVec 1 5 ∈ searchBox (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 10) :=
        constVec_mem_searchBox fun _ ↦ by norm_num
      have hle := hmin (constVec 1 5) h5_box
      rw [constVec_apply, fig1Objective_def, fig1Objective_def] at hle
      have h0 : (x 0 - 5) ^ 2 ≤ 0 := by linarith
      have hx0 : x 0 = 5 := by
        have heq := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
        linarith
      refine euclideanSpace_ext fun i ↦ ?_
      fin_cases i
      simpa using hx0
    · rintro rfl
      refine ⟨constVec_mem_searchBox fun _ ↦ by norm_num, fun y _ ↦ ?_⟩
      simp [fig1Objective_def, sq_nonneg]
  have hmid : constVec 1 ((0 + 10 : ℝ) / 2) = constVec 1 5 := by
    refine euclideanSpace_ext fun i ↦ ?_
    simp
    norm_num
  have hno_atoms :
      NullSingletonClass (kernelProbMeasure 0 10 w hlu hw_int hw_nonneg hw_pos : Measure ℝ) :=
    nullSingletonClass_kernelProbMeasure hlu hw_int hw_nonneg hw_pos
  refine ⟨harg, ?_, ?_⟩
  · rw [hmid, harg]
    exact Set.mem_singleton _
  · exact @measure_itsoStep_eq_zero_of_nullSingletonClass 1
      (fun x ↦ fig1Objective (x 0))
      (fun _ ↦ kernelProbMeasure 0 10 w hlu hw_int hw_nonneg hw_pos)
      (constVec 1 0) (constVec 1 5) 0 hno_atoms (by simp)

end Papers.arxiv_2001_02500
