module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11502.Algorithm
public import Papers.arxiv_2012_11502.GlobalConvergence
public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic
public import Papers.arxiv_2012_11502.ResidualErrorBound
public import Papers.arxiv_2012_11502.SaddleResidual
public import Papers.arxiv_2012_11502.TightMajorizationRate

/-!
# Benchmark Convergence, Re-exported Residual Bound, and Tight-Majorization Linear Rate

Formalization of end-to-end convergence on the Section 5 smooth and nonsmooth quadratic-bilinear
benchmark problems (`\label{lr}`, `\label{cmm}`, `\label{example-alt}`) of `arXiv:2012.11502v1`
(`Majorized-spADM-minmax-Dec22.tex`) under standard Lean axioms,
together with public re-exports of the Section 4 proximal saddle residual bound and auxiliary
tight-majorization linear convergence rate.

- **Saddle-residual upper bound (Proposition 4.1, `\label{prop:RE}`)**: lives in
  `Papers.«arxiv-2012.11502».ResidualErrorBound` (publicly re-exported here), containing
  `norm_saddleResidual_mspACMIter_succ_sq_le`, `norm_saddleResidual_mspACMIter_succ_sq_le_one`, and
  `not_norm_saddleResidual_mspACMIter_succ_sq_le_unscaled`.
- **Metric projection attainment and tight-majorization linear rate**: lives in
  `Papers.«arxiv-2012.11502».TightMajorizationRate` (publicly re-exported here), containing
  `exists_mem_saddlePointSet_metricNorm_eq_metricInfDist`,
  `mspACMIter_linear_convergence_of_tightMajorization`, `mspACMIter_linear_convergence_of_zero`, and
  `mspACMIter_linear_convergence_of_quadBilinearCoupling`. Note that literal Theorem 4.1
  (`\label{gconR}`) omits tight majorization and is formally refuted under all its stated
  hypotheses in `Papers/arxiv-2012.11502/TheoremRefutations.lean` (`not_theorem_4_1_gconR`).
- **End-to-end benchmark convergence and sign discrepancy** (`section BenchmarkConvergence`,
  defined in this module):
  `mspACMIter_linear_convergence_linearRegression` (`\label{lr}`),
  `exists_sigma_linearRegression_convergence`, `mspACMIter_tendsto_saddlePointSet_linfConstrained`
  (`\label{cmm}`, Cases 1–3), `isClosed_and_convex_linfConstrained_cases`, and
  `not_eq_minimaxLagrangian_add_charIndicator` (counterexample to `+δ_Y(y)` in
  `\label{example-alt}`).

## Main declarations

Defined in `section BenchmarkConvergence` of this module:

* `mspACMIter_linear_convergence_linearRegression`: end-to-end linear convergence of `mspACM` on
  the Section 5.1 smooth linear regression problem (`\label{lr}`).
* `exists_sigma_linearRegression_convergence`: joint non-vacuity and step-size feasibility witness
  for `\label{lr}`.
* `mspACMIter_tendsto_saddlePointSet_linfConstrained`: end-to-end global monotone convergence on
  the Section 5.2 `ℓ_∞`-regularized constrained minimax problem (`\label{cmm}`,
  `\label{example-alt}`).
* `isClosed_and_convex_linfConstrained_cases`: closedness and convexity of the six Section 5.2
  constraint sets (`\label{cmm}`, Cases 1–3).
* `not_eq_minimaxLagrangian_add_charIndicator`: counterexample to the `+δ_Y(y)` sign discrepancy in
  `\label{example-alt}`.

Publicly re-exported from `Papers.«arxiv-2012.11502».ResidualErrorBound` and
`Papers.«arxiv-2012.11502».TightMajorizationRate`:

* `norm_saddleResidual_mspACMIter_succ_sq_le`, `norm_saddleResidual_mspACMIter_succ_sq_le_one`,
  `not_norm_saddleResidual_mspACMIter_succ_sq_le_unscaled`.
* `exists_mem_saddlePointSet_metricNorm_eq_metricInfDist`,
  `mspACMIter_linear_convergence_of_tightMajorization`,
  `mspACMIter_linear_convergence_of_zero`, `mspACMIter_linear_convergence_of_quadBilinearCoupling`.

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{Sec6}`, `\label{lr}`, `\label{cmm}`, `\label{example-alt}` (in this module,
  `section BenchmarkConvergence`):
  `mspACMIter_linear_convergence_linearRegression`, `exists_sigma_linearRegression_convergence`,
  `mspACMIter_tendsto_saddlePointSet_linfConstrained`,
  `isClosed_and_convex_linfConstrained_cases`,
  `not_eq_minimaxLagrangian_add_charIndicator`.
* `\label{prop:RE}`, `\label{eq:REs}`, `\label{eq:c1}` (in `ResidualErrorBound`, re-exported):
  `norm_saddleResidual_mspACMIter_succ_sq_le`, `norm_saddleResidual_mspACMIter_succ_sq_le_one`,
  `not_norm_saddleResidual_mspACMIter_succ_sq_le_unscaled`.
* `\label{ab1a}`, projection attainment (`\label{gconR}` proof line 859), and auxiliary
  tight-majorization rate (in `TightMajorizationRate`, re-exported):
  `exists_mem_saddlePointSet_metricNorm_eq_metricInfDist`,
  `mspACMIter_linear_convergence_of_tightMajorization`, `mspACMIter_linear_convergence_of_zero`,
  `mspACMIter_linear_convergence_of_quadBilinearCoupling` (literal `\label{gconR}` is refuted in
  `TheoremRefutations.lean`).

## Formalization notes

* Statement notes in Section 4 (`\label{prop:RE}`, `\label{eq:REs}`, `\label{eq:c1}`,
  `\label{gconR}`) and Section 5.2 (`\label{example-alt}`): dividing the subproblem optimality
  conditions `\label{key-o}` by `\sigma` produces `\sigma^{-1} \Theta` rather than `\Theta` in
  `\label{eq:c1}` and `\label{eq:REs}` when `\sigma \ne 1`
  (`not_norm_saddleResidual_mspACMIter_succ_sq_le_unscaled` in `ResidualErrorBound`); literal
  Theorem 4.1 (`\label{gconR}`) is false under all its stated assumptions (`not_theorem_4_1_gconR`
  in `TheoremRefutations.lean`); and `\label{example-alt}` writes `+\delta_Y(y)` inside
  `\max_{y \in \mathbb{R}^m}` where `-\delta_Y(y)` is intended
  (`not_eq_minimaxLagrangian_add_charIndicator`).
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### End-to-End Benchmark Convergence and `\label{example-alt}` Sign Discrepancy -/

section BenchmarkConvergence

private lemma nontrivial_prod_of_pos_right (n : ℕ) {m : ℕ} (hm : 0 < m) :
    Nontrivial (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) := by
  refine ⟨⟨WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)),
    (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin m))), 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
    z.ofLp.2.ofLp ⟨0, hm⟩) h
  norm_num at h1

private lemma linearRegressionCoupling_op_norm_bound {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ +
      ‖(m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖ +
      2 * ‖(m : ℝ)⁻¹ • A‖ ≤ |lam| + (m : ℝ)⁻¹ + 2 * ((m : ℝ)⁻¹ * ‖A‖) + 1 := by
  have h1 : ‖lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ |lam| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have h2 : ‖(m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖ ≤ (m : ℝ)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have h3 : ‖(m : ℝ)⁻¹ • A‖ = (m : ℝ)⁻¹ * ‖A‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith

/-- End-to-end global and linear convergence of `mspACM` on the Section 5.1 smooth linear
regression saddle-point problem (`\label{lr}`): for `0 < m`, `0 < lam`, and any `0 < σ`
satisfying `IsGlobalConvergenceParam`, `mspACMIter` converges linearly in `lyapunovG` norm to
`linearRegressionSaddlePoint m lam A b`. -/
theorem mspACMIter_linear_convergence_linearRegression {n m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {s t σ : ℝ} (hσ : 0 < σ)
    (hparam : IsGlobalConvergenceParam
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      ((m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      (|lam| + (m : ℝ)⁻¹ + 2 * ((m : ℝ)⁻¹ * ‖A‖) + 1) σ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    let Sf := lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    let Sg := (m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))
    let S := s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    let T := t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))
    let zStar := linearRegressionSaddlePoint m lam A b
    ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      Tendsto (mspACMIter (0 : EuclideanSpace ℝ (Fin n) → EReal)
        (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b)
        Sf Sg σ S T z0) atTop (nhds zStar) ∧
      (∀ k : ℕ,
        MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
          (mspACMIter (0 : EuclideanSpace ℝ (Fin n) → EReal)
            (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b)
            Sf Sg σ S T z0 (N + k) - zStar) ≤
        2 * ρ ^ k * MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
          (mspACMIter (0 : EuclideanSpace ℝ (Fin n) → EReal)
            (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b)
            Sf Sg σ S T z0 N - zStar)) := by
  have := nontrivial_prod_of_pos_right n hm
  have hη₀ : 0 < |lam| + (m : ℝ)⁻¹ + 2 * ((m : ℝ)⁻¹ * ‖A‖) + 1 := by positivity
  have hΩ : (saddlePointSet (0 : EuclideanSpace ℝ (Fin n) → EReal)
      (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b)).Nonempty := by
    rw [saddlePointSet_linearRegressionCoupling_eq_singleton hm hlam A b]
    exact ⟨linearRegressionSaddlePoint m lam A b, rfl⟩
  have hMSR : ∀ z ∈ saddlePointSet (0 : EuclideanSpace ℝ (Fin n) → EReal)
      (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b),
      IsLocallyMetricallySubregularAt (0 : EuclideanSpace ℝ (Fin n) → EReal)
        (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b) z := by
    intro z hz
    rw [saddlePointSet_linearRegressionCoupling_eq_singleton hm hlam A b, mem_singleton_iff] at hz
    rw [hz]
    exact isLocallyMetricallySubregularAt_linearRegressionCoupling hm hlam A b
  obtain ⟨zBar, hzBar, N, ρ, hρ_pos, hρ_lt, hlim, _, hrate⟩ :=
    mspACMIter_linear_convergence_of_quadBilinearCoupling inGamma0_zero inGamma0_zero
      (isPosDefOp_id.isPositive.smul_of_nonneg hlam.le)
      (isPosDefOp_id.isPositive.smul_of_nonneg (by positivity))
      ((m : ℝ)⁻¹ • A) 0 ((m : ℝ)⁻¹ • b) hη₀
      (linearRegressionCoupling_op_norm_bound m lam A)
      hΩ hσ hparam hMSR (z0 := z0) ⟨EReal.zero_ne_top, EReal.zero_ne_top⟩
  rw [← linearRegressionCoupling_def] at hzBar hlim hrate
  rw [saddlePointSet_linearRegressionCoupling_eq_singleton hm hlam A b, mem_singleton_iff] at hzBar
  subst hzBar
  refine ⟨N, ρ, hρ_pos, hρ_lt, hlim, fun k ↦ (hrate k).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact MonotoneOperator.metricInfDist_le_metricNorm _
    (by rw [saddlePointSet_linearRegressionCoupling_eq_singleton hm hlam A b]; rfl)

/-- Joint non-vacuity and step-size feasibility witness for the Section 5.1 smooth linear
regression problem (`\label{lr}`): for any `0 < m`, `0 < lam`, `0 < s`, `0 < t`, `A`, `b`, and `z0`,
there exists `σ₀ > 0` such that every `0 < σ < σ₀` delivers linear convergence of `mspACM` to
`linearRegressionSaddlePoint m lam A b`. -/
theorem exists_sigma_linearRegression_convergence {n m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    ∃ σ₀ > 0, ∀ {σ : ℝ}, 0 < σ → σ < σ₀ →
      let Sf := lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
      let Sg := (m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))
      let S := s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
      let T := t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))
      let zStar := linearRegressionSaddlePoint m lam A b
      ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
        Tendsto (mspACMIter (0 : EuclideanSpace ℝ (Fin n) → EReal)
          (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b)
          Sf Sg σ S T z0) atTop (nhds zStar) ∧
        (∀ k : ℕ,
          MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
            (mspACMIter (0 : EuclideanSpace ℝ (Fin n) → EReal)
              (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b)
              Sf Sg σ S T z0 (N + k) - zStar) ≤
          2 * ρ ^ k * MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
            (mspACMIter (0 : EuclideanSpace ℝ (Fin n) → EReal)
              (0 : EuclideanSpace ℝ (Fin m) → EReal) (linearRegressionCoupling m lam A b)
              Sf Sg σ S T z0 N - zStar)) := by
  have := nontrivial_prod_of_pos_right n hm
  have hη₀ : 0 < |lam| + (m : ℝ)⁻¹ + 2 * ((m : ℝ)⁻¹ * ‖A‖) + 1 := by positivity
  obtain ⟨σ₀, hσ₀, hparam⟩ := exists_sigma_isGlobalConvergenceParam
    (Sf := lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (Sg := (m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
    (isPosDefOp_id.smul_of_pos hs) (isPosDefOp_id.smul_of_pos ht) hη₀
  exact ⟨σ₀, hσ₀, fun hσ_pos hσ_lt ↦
    mspACMIter_linear_convergence_linearRegression hm hlam A b hσ_pos (hparam hσ_pos hσ_lt) z0⟩

/-- End-to-end global monotone convergence of `mspACM` on the Section 5.2 nonsmooth
`ℓ_∞`-regularized constrained minimax problem (`\label{cmm}`, `\label{example-alt}`) over any
nonempty closed convex constraint sets `SX` and `SY`. -/
theorem mspACMIter_tendsto_saddlePointSet_linfConstrained {n m : ℕ}
    {SX : Set (EuclideanSpace ℝ (Fin n))} {SY : Set (EuclideanSpace ℝ (Fin m))}
    (hSX_ne : SX.Nonempty) (hSX_cl : IsClosed SX) (hSX_conv : Convex ℝ SX)
    (hSY_ne : SY.Nonempty) (hSY_cl : IsClosed SY) (hSY_conv : Convex ℝ SY)
    {μx μy lam s t σ : ℝ} (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (hΩ : (saddlePointSet (linfConstrainedPotential SX μx) (linfConstrainedPotential SY μy)
      (linearRegressionCoupling m lam A b)).Nonempty)
    (hparam : IsGlobalConvergenceParam
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      ((m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      (|lam| + (m : ℝ)⁻¹ + 2 * ((m : ℝ)⁻¹ * ‖A‖) + 1) σ)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0_x : z0.ofLp.1 ∈ SX) (hz0_y : z0.ofLp.2 ∈ SY) :
    let f := linfConstrainedPotential SX μx
    let g := linfConstrainedPotential SY μy
    let K := linearRegressionCoupling m lam A b
    let Sf := lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    let Sg := (m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))
    let S := s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    let T := t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))
    ∃ zBar ∈ saddlePointSet f g K,
      Tendsto (mspACMIter f g K Sf Sg σ S T z0) atTop (nhds zBar) ∧
        Antitone (fun k ↦ MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
          (mspACMIter f g K Sf Sg σ S T z0 k - zBar)) := by
  have hη₀ : 0 < |lam| + (m : ℝ)⁻¹ + 2 * ((m : ℝ)⁻¹ * ‖A‖) + 1 := by positivity
  refine exists_mem_saddlePointSet_tendsto_mspACMIter_of_quadBilinearCoupling
    (inGamma0_linfConstrainedPotential hSX_ne hSX_cl hSX_conv hμx)
    (inGamma0_linfConstrainedPotential hSY_ne hSY_cl hSY_conv hμy)
    (isPosDefOp_id.isPositive.smul_of_nonneg hlam)
    (isPosDefOp_id.isPositive.smul_of_nonneg (by positivity))
    ((m : ℝ)⁻¹ • A) 0 ((m : ℝ)⁻¹ • b) hη₀
    (linearRegressionCoupling_op_norm_bound m lam A)
    hΩ hσ hparam ?_
  rw [effDomProd_linfConstrainedPotential]
  exact ⟨hz0_x, hz0_y⟩

/-- Closedness and convexity of the six Section 5.2 constraint sets (`\label{cmm}`, Cases 1–3):
linear equalities (`linearEqConstraintSet`), componentwise linear inequalities
(`linearIneqConstraintSet`), and positive-semidefinite quadratic sublevel sets
(`quadIneqConstraintSet`), discharging the closedness and convexity hypotheses of
`mspACMIter_tendsto_saddlePointSet_linfConstrained`. -/
theorem isClosed_and_convex_linfConstrained_cases {n m p₁ p₂ q₁ q₂ : ℕ}
    (Bx : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p₁))
    (bex : EuclideanSpace ℝ (Fin p₁))
    (By : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin p₂))
    (bey : EuclideanSpace ℝ (Fin p₂))
    (Mx : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin q₁ → ℝ)) (bix : Fin q₁ → ℝ)
    (My : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin q₂ → ℝ)) (biy : Fin q₂ → ℝ)
    {Qx : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hQx : Qx.IsPositive)
    (cx : EuclideanSpace ℝ (Fin n)) (bqx : ℝ)
    {Qy : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hQy : Qy.IsPositive)
    (cy : EuclideanSpace ℝ (Fin m)) (bqy : ℝ) :
    (IsClosed (linearEqConstraintSet Bx bex) ∧ Convex ℝ (linearEqConstraintSet Bx bex)) ∧
    (IsClosed (linearEqConstraintSet By bey) ∧ Convex ℝ (linearEqConstraintSet By bey)) ∧
    (IsClosed (linearIneqConstraintSet Mx bix) ∧ Convex ℝ (linearIneqConstraintSet Mx bix)) ∧
    (IsClosed (linearIneqConstraintSet My biy) ∧ Convex ℝ (linearIneqConstraintSet My biy)) ∧
    (IsClosed (quadIneqConstraintSet Qx cx bqx) ∧ Convex ℝ (quadIneqConstraintSet Qx cx bqx)) ∧
    (IsClosed (quadIneqConstraintSet Qy cy bqy) ∧ Convex ℝ (quadIneqConstraintSet Qy cy bqy)) :=
  ⟨⟨isClosed_linearEqConstraintSet Bx bex, convex_linearEqConstraintSet Bx bex⟩,
   ⟨isClosed_linearEqConstraintSet By bey, convex_linearEqConstraintSet By bey⟩,
   ⟨isClosed_linearIneqConstraintSet Mx bix, convex_linearIneqConstraintSet Mx bix⟩,
   ⟨isClosed_linearIneqConstraintSet My biy, convex_linearIneqConstraintSet My biy⟩,
   ⟨isClosed_quadIneqConstraintSet Qx cx bqx, convex_quadIneqConstraintSet hQx cx bqx⟩,
   ⟨isClosed_quadIneqConstraintSet Qy cy bqy, convex_quadIneqConstraintSet hQy cy bqy⟩⟩

/-- Counterexample to the sign typo `+ δ_Y(y)` in `\label{example-alt}`: when `SX = Set.univ`,
`SY = {0}`, `y = 1 ∉ SY`, `μx = μy = 0`, and `K = 0`, the true minimax Lagrangian
`f(x) + K(x, y) - g(y)` equals `⊥` (penalizing infeasible `y` in `max_y`), whereas replacing
`-δ_Y(y)` by `+δ_Y(y)` yields `⊤`. -/
theorem not_eq_minimaxLagrangian_add_charIndicator :
    let SX : Set ℝ := Set.univ
    let SY : Set ℝ := {(0 : ℝ)}
    let z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
    minimaxLagrangian (VariationalAnalysis.charIndicator SX) (VariationalAnalysis.charIndicator SY)
        (0 : WithLp 2 (ℝ × ℝ) → ℝ) z ≠
      VariationalAnalysis.charIndicator SX z.ofLp.1 +
        ((0 : WithLp 2 (ℝ × ℝ) → ℝ) z : EReal) +
        VariationalAnalysis.charIndicator SY z.ofLp.2 := by
  intro SX SY z
  have hy : z.ofLp.2 ∉ SY := by simp [z, SY]
  rw [minimaxLagrangian_def, VariationalAnalysis.charIndicator_of_notMem hy, EReal.sub_top,
    EReal.add_top_of_ne_bot]
  · exact bot_ne_top
  · simp [SX]

end BenchmarkConvergence

end Papers.arxiv_2012_11502

end
