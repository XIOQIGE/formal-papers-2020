module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, Tobias Glasmachers, "Non-local
   Optimization: Imposing Structure on Optimization Problems by Relaxation", arXiv:2011.06064,
   https://arxiv.org/abs/2011.06064. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2011_06064.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Isotropic Gaussian Stochastic Relaxation of the Rastrigin Benchmark

This module formalizes the closed-form Gaussian stochastic relaxation of the `n`-dimensional
Rastrigin benchmark function and its structural optimization properties from Nils Müller and
Tobias Glasmachers, *Non-local Optimization: Imposing Structure on Optimization Problems by
Relaxation* (`arXiv:2011.06064v1`), under standard Lean axioms.

Given amplitudes `a : Fin n → ℝ`, frequencies `ξ : Fin n → ℝ`, mean parameter
`θ : EuclideanSpace ℝ (Fin n)`, and scale parameter `σ : ℝ`, the stochastic relaxation of
`rastrigin a ξ` under `isotropicGaussian θ σ` evaluates in closed form to
`(n : ℝ) * σ ^ 2 + ‖θ‖ ^ 2 - ∑ j : Fin n, a j * Real.cos (ξ j * θ j) *
  Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))`.
From this representation we establish arbitrary-precision approximation as `σ → 0`, infinite
differentiability (`C^∞`), explicit gradients with global Lipschitz continuity, explicit second
directional derivatives along standard basis vectors, logarithmic variance thresholds, and global
strong and strict convexity above the critical scale `σ*`.

## Main declarations

* `integral_norm_sq_isotropicGaussian` and `stochasticRelaxation_isotropicGaussian_norm_sq`:
  closed-form second moment `(n : ℝ) * σ ^ 2 + ‖θ‖ ^ 2` of `isotropicGaussian θ σ`.
* `integral_cos_coord_isotropicGaussian` and `stochasticRelaxation_isotropicGaussian_cos_coord`:
  closed-form trigonometric moment `Real.cos (ξ * θ j) * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2))` derived
  via the multivariate Gaussian characteristic function.
* `stochasticRelaxation_isotropicGaussian_rastrigin`: closed-form formula for the isotropic
  Gaussian relaxation of `rastrigin a ξ`.
* `tendsto_stochasticRelaxation_isotropicGaussian_rastrigin_nhds` and
  `exists_pos_abs_stochasticRelaxation_isotropicGaussian_rastrigin_sub_lt`: convergence to
  `rastrigin a ξ x` as `σ → 0` and arbitrary-precision positive-scale approximation, together with
  specialization at the origin.
* `contDiff_stochasticRelaxation_isotropicGaussian_rastrigin`,
  `gradient_stochasticRelaxation_isotropicGaussian_rastrigin_apply`, and
  `lipschitzWith_gradient_stochasticRelaxation_isotropicGaussian_rastrigin`: `C^∞` smoothness,
  explicit coordinate gradient formula, and global Lipschitz continuity of the gradient.
* `lineDeriv_lineDeriv_stochasticRelaxation_isotropicGaussian_rastrigin_single`,
  `hessianDiag_pos_iff_stochasticRelaxation_isotropicGaussian_rastrigin`,
  `rastrigin_damping_lt_two_iff_log_lt_sq`,
  `strongConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin`,
  `strictConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin`, and
  `exists_threshold_strictConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin`: second
  partial derivatives, diagonal Hessian positivity criterion, logarithmic threshold equivalence,
  and global strong and strict convexity for `σ > σ*`.

## Source correspondence

* Section 2, Example 2.1 (`writing/theory.tex`, lines 12–98):
  - Second moment calculation (lines 34–52): `integral_norm_sq_isotropicGaussian`,
    `stochasticRelaxation_isotropicGaussian_norm_sq`.
  - Characteristic-function cosine expectation (lines 54–76):
    `integral_cos_coord_isotropicGaussian`, `stochasticRelaxation_isotropicGaussian_cos_coord`.
  - Closed-form Rastrigin relaxation (lines 79–83):
    `stochasticRelaxation_isotropicGaussian_rastrigin`.
  - Arbitrary-precision approximation as `σ → 0` and at `0` (line 28):
    `tendsto_stochasticRelaxation_isotropicGaussian_rastrigin_nhds`,
    `exists_pos_abs_stochasticRelaxation_isotropicGaussian_rastrigin_sub_lt`,
    `exists_pos_abs_stochasticRelaxation_isotropicGaussian_rastrigin_zero_sub_lt`.
  - Smoothness and Lipschitz gradient for `σ > 0` (line 29):
    `contDiff_stochasticRelaxation_isotropicGaussian_rastrigin`,
    `gradient_stochasticRelaxation_isotropicGaussian_rastrigin_apply`,
    `lipschitzWith_gradient_stochasticRelaxation_isotropicGaussian_rastrigin_const`,
    `lipschitzWith_gradient_stochasticRelaxation_isotropicGaussian_rastrigin`.
  - Second partial derivatives, Hessian positivity, log threshold, and strict convexity for
    `σ > σ*` (lines 30, 84–98):
    `lineDeriv_lineDeriv_stochasticRelaxation_isotropicGaussian_rastrigin_single`,
    `hessianDiag_pos_iff_stochasticRelaxation_isotropicGaussian_rastrigin`,
    `rastrigin_damping_lt_two_iff_log_lt_sq`,
    `strongConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin`,
    `strictConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin`,
    `exists_threshold_strictConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin`.
-/

public section

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder Gradient

namespace Papers.arxiv_2011_06064

/-! ### Auxiliary Lemmas on Isotropic Covariance and Univariate Moments -/

private theorem posSemidef_sq_smul_one {n : ℕ} (σ : ℝ) :
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)

private theorem integral_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ z : ℝ, z ^ 2 ∂(gaussianReal μ v) = (v : ℝ) + μ ^ 2 := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have hvar := variance_eq_sub hmem
  rw [variance_id_gaussianReal] at hvar
  change (v : ℝ) =
    (∫ z : ℝ, z ^ 2 ∂(gaussianReal μ v)) - (∫ z : ℝ, z ∂(gaussianReal μ v)) ^ 2 at hvar
  rw [integral_id_gaussianReal] at hvar
  linarith

private theorem integrable_coord_sq_isotropicGaussian {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (k : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x k) ^ 2) (isotropicGaussian θ σ) := by
  rw [isotropicGaussian_def]
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := θ) (posSemidef_sq_smul_one σ) (i := k)
  have hid : Integrable (fun z : ℝ ↦ z ^ 2)
      (gaussianReal (θ k) (((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) k k).toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact hmp.integrable_comp_of_integrable hid

private theorem integrable_norm_sq_isotropicGaussian {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (isotropicGaussian θ σ) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum Finset.univ fun k _ ↦ integrable_coord_sq_isotropicGaussian θ σ k

private theorem integrable_cos_coord_isotropicGaussian {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (ξ : ℝ) (j : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.cos (ξ * x j))
      (isotropicGaussian θ σ) := by
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  refine Integrable.of_bound
    (Real.continuous_cos.comp (continuous_const.mul hproj)).aestronglyMeasurable 1 ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (ξ * x j)

/-! ### Second Moment Formula -/

/-- The second moment `∫ x, ‖x‖ ^ 2 ∂(isotropicGaussian θ σ)` of the isotropic multivariate
Gaussian distribution on `EuclideanSpace ℝ (Fin n)` equals `(n : ℝ) * σ ^ 2 + ‖θ‖ ^ 2`. -/
theorem integral_norm_sq_isotropicGaussian {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂(isotropicGaussian θ σ) = (n : ℝ) * σ ^ 2 + ‖θ‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum Finset.univ
    (fun k _ ↦ integrable_coord_sq_isotropicGaussian θ σ k)]
  have hcoord : ∀ k : Fin n,
      ∫ x : EuclideanSpace ℝ (Fin n), (x k) ^ 2 ∂(isotropicGaussian θ σ) =
        σ ^ 2 + (θ k) ^ 2 := by
    intro k
    rw [isotropicGaussian_def]
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := θ) (posSemidef_sq_smul_one σ) (i := k)
    have hmap := hmp.map_eq
    have hmeas_map : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2)
        ((multivariateGaussian θ
          ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).map (fun x ↦ x k)) :=
      (continuous_pow 2).aestronglyMeasurable
    calc
      ∫ x : EuclideanSpace ℝ (Fin n), (x k) ^ 2
          ∂(multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
        = ∫ z : ℝ, z ^ 2
            ∂((multivariateGaussian θ
              ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).map (fun x ↦ x k)) :=
          (integral_map hmp.measurable.aemeasurable hmeas_map).symm
      _ = ∫ z : ℝ, z ^ 2
            ∂(gaussianReal (θ k)
              (((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) k k).toNNReal) := by
          rw [hmap]
      _ = ((((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) k k).toNNReal : ℝ) + (θ k) ^ 2 :=
          integral_sq_gaussianReal _ _
      _ = σ ^ 2 + (θ k) ^ 2 := by
          simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The stochastic relaxation of the squared Euclidean norm `x ↦ ‖x‖ ^ 2` under
`isotropicGaussian · σ` evaluates at `θ` to `(n : ℝ) * σ ^ 2 + ‖θ‖ ^ 2`. -/
theorem stochasticRelaxation_isotropicGaussian_norm_sq {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (fun x ↦ ‖x‖ ^ 2) θ =
      (n : ℝ) * σ ^ 2 + ‖θ‖ ^ 2 := by
  rw [stochasticRelaxation_def, integral_norm_sq_isotropicGaussian]

/-! ### Cosine Moment Formula via the Characteristic Function -/

/-- For every coordinate `j : Fin n` and frequency `ξ : ℝ`, the expectation of
`x ↦ Real.cos (ξ * x j)` under `isotropicGaussian θ σ` equals
`Real.cos (ξ * θ j) * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2))`. -/
theorem integral_cos_coord_isotropicGaussian {n : ℕ} (j : Fin n) (ξ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    ∫ x, Real.cos (ξ * x j) ∂(isotropicGaussian θ σ) =
      Real.cos (ξ * θ j) * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) := by
  let Ξ : EuclideanSpace ℝ (Fin n) := ξ • EuclideanSpace.single j (1 : ℝ)
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n), ⟪x, Ξ⟫ = ξ * x j := by
    intro x
    rw [real_inner_comm]
    simp [Ξ, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hcos : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.cos (ξ * x j) = (Complex.exp ((⟪x, Ξ⟫ : ℂ) * Complex.I)).re := by
    intro x
    rw [hinner x, Complex.exp_ofReal_mul_I_re]
  have hint_cexp : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp ((⟪x, Ξ⟫ : ℂ) * Complex.I))
      (isotropicGaussian θ σ) := by
    have hcont : Continuous
        (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp ((⟪x, Ξ⟫ : ℂ) * Complex.I)) := by
      have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, Ξ⟫) :=
        continuous_id.inner continuous_const
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp hlin).mul continuous_const)
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
    filter_upwards with x
    simp [Complex.norm_exp_ofReal_mul_I]
  have hchar : ∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp ((⟪x, Ξ⟫ : ℂ) * Complex.I) ∂(isotropicGaussian θ σ) =
        Complex.exp (((ξ * θ j : ℝ) : ℂ) * Complex.I - ((σ ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [isotropicGaussian_def, ← charFun_apply,
      charFun_multivariateGaussian (posSemidef_sq_smul_one σ) Ξ]
    have hθ : ⟪Ξ, θ⟫ = ξ * θ j := by rw [real_inner_comm, hinner θ]
    have hquad : dotProduct Ξ.ofLp
        (Matrix.mulVec ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) Ξ.ofLp) =
          σ ^ 2 * ξ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct Ξ.ofLp Ξ.ofLp = ‖Ξ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hnorm : ‖Ξ‖ ^ 2 = ξ ^ 2 := by
        simp [Ξ, norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one j]
      rw [hdot, hnorm]
    rw [hθ]
    change Complex.exp (((ξ * θ j : ℝ) : ℂ) * Complex.I -
      ((dotProduct Ξ.ofLp
        (Matrix.mulVec ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) Ξ.ofLp) : ℝ) : ℂ) / 2) = _
    rw [hquad]
    push_cast
    rfl
  calc
    ∫ x, Real.cos (ξ * x j) ∂(isotropicGaussian θ σ)
      = ∫ x, (Complex.exp ((⟪x, Ξ⟫ : ℂ) * Complex.I)).re ∂(isotropicGaussian θ σ) := by
          simp_rw [hcos]
    _ = (∫ x, Complex.exp ((⟪x, Ξ⟫ : ℂ) * Complex.I) ∂(isotropicGaussian θ σ)).re :=
          integral_re hint_cexp
    _ = (Complex.exp (((ξ * θ j : ℝ) : ℂ) * Complex.I -
          ((σ ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ))).re := by
          rw [hchar]
    _ = Real.cos (ξ * θ j) * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) := by
          rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
            mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]

/-- The stochastic relaxation of `x ↦ Real.cos (ξ * x j)` under `isotropicGaussian · σ`
evaluates at `θ` to `Real.cos (ξ * θ j) * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2))`. -/
theorem stochasticRelaxation_isotropicGaussian_cos_coord {n : ℕ} (j : Fin n) (ξ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (fun x ↦ Real.cos (ξ * x j)) θ =
      Real.cos (ξ * θ j) * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) := by
  rw [stochasticRelaxation_def, integral_cos_coord_isotropicGaussian]

/-! ### Closed-Form Rastrigin Gaussian Relaxation -/

/-- Closed-form expression for the isotropic Gaussian stochastic relaxation of the `n`-dimensional
Rastrigin function, valid for all amplitudes `a`, frequencies `ξ`, mean `θ`, and scale `σ`. -/
theorem stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ} (a ξ : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (rastrigin a ξ) θ =
      (n : ℝ) * σ ^ 2 + ‖θ‖ ^ 2 -
        ∑ j : Fin n, a j * Real.cos (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) := by
  have hfun : rastrigin a ξ = fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ 2 - ∑ j : Fin n, a j * Real.cos (ξ j * x j) := by
    ext x
    exact rastrigin_def a ξ x
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      ((fun θ' ↦ isotropicGaussian θ' σ) θ) :=
    integrable_norm_sq_isotropicGaussian θ σ
  have hsum_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, a j * Real.cos (ξ j * x j))
      ((fun θ' ↦ isotropicGaussian θ' σ) θ) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_cos_coord_isotropicGaussian θ σ (ξ j) j).const_mul (a j)
  rw [hfun,
    stochasticRelaxation_sub (P := fun θ' ↦ isotropicGaussian θ' σ) hnorm_int hsum_int,
    stochasticRelaxation_isotropicGaussian_norm_sq,
    stochasticRelaxation_sum Finset.univ (P := fun θ' ↦ isotropicGaussian θ' σ) (fun j _ ↦
      (integrable_cos_coord_isotropicGaussian θ σ (ξ j) j).const_mul (a j))]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stochasticRelaxation_const_mul, stochasticRelaxation_isotropicGaussian_cos_coord, mul_assoc]

/-! ### Arbitrary-Precision Approximation as `σ → 0` -/

/-- As the standard deviation `σ` tends to `0`, the isotropic Gaussian relaxation of
`rastrigin a ξ` at any point `x` converges to `rastrigin a ξ x`. -/
theorem tendsto_stochasticRelaxation_isotropicGaussian_rastrigin_nhds {n : ℕ}
    (a ξ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun σ : ℝ ↦
        stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ) x)
      (𝓝 0) (𝓝 (rastrigin a ξ x)) := by
  let g : ℝ → ℝ := fun σ ↦
    (n : ℝ) * σ ^ 2 + ‖x‖ ^ 2 -
      ∑ j : Fin n, a j * Real.cos (ξ j * x j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))
  have hcont : Continuous g := by fun_prop
  have heq : (fun σ : ℝ ↦
      stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ) x) = g := by
    ext σ
    exact stochasticRelaxation_isotropicGaussian_rastrigin a ξ x σ
  have h0 : g 0 = rastrigin a ξ x := by
    rw [rastrigin_def]
    simp [g]
  rw [heq, ← h0]
  exact hcont.tendsto 0

/-- At every candidate point `x` and tolerance `ε > 0`, there exists a strictly positive scale
`σ > 0` at which the isotropic Gaussian relaxation approximates `rastrigin a ξ x` within `ε`. -/
theorem exists_pos_abs_stochasticRelaxation_isotropicGaussian_rastrigin_sub_lt {n : ℕ}
    (a ξ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0,
      |stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ) x -
        rastrigin a ξ x| < ε := by
  have htend := (Metric.tendsto_nhds.mp
    (tendsto_stochasticRelaxation_isotropicGaussian_rastrigin_nhds a ξ x)) ε hε
  rcases Metric.mem_nhds_iff.mp htend with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  simpa [Real.dist_eq] using hball hmem

/-- Specialization of positive-scale approximation to the global minimizer `0` of Rastrigin's
function. -/
theorem exists_pos_abs_stochasticRelaxation_isotropicGaussian_rastrigin_zero_sub_lt {n : ℕ}
    (a ξ : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0,
      |stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ) 0 -
        rastrigin a ξ 0| < ε :=
  exists_pos_abs_stochasticRelaxation_isotropicGaussian_rastrigin_sub_lt a ξ 0 hε

/-! ### Smoothness, Explicit Gradient, and Global Lipschitz Gradient -/

/-- The isotropic Gaussian stochastic relaxation of `rastrigin a ξ` is smooth (`C^∞`) on
`EuclideanSpace ℝ (Fin n)` for every real scale `σ`. -/
theorem contDiff_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) :
    ContDiff ℝ ⊤ (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) := by
  have hfun : stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ) =
      fun θ : EuclideanSpace ℝ (Fin n) ↦
        (n : ℝ) * σ ^ 2 + ‖θ‖ ^ 2 -
          ∑ j : Fin n, a j * Real.cos (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) := by
    ext θ
    exact stochasticRelaxation_isotropicGaussian_rastrigin a ξ θ σ
  rw [hfun]
  refine (contDiff_const.add (contDiff_norm_sq ℝ)).sub (ContDiff.sum fun j _ ↦ ?_)
  have hproj : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin n) ↦ θ j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hproj))).mul contDiff_const

private theorem hasFDerivAt_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (rastrigin a ξ))
      (2 • innerSL ℝ θ +
        ∑ j : Fin n,
          (a j * ξ j * Real.sin (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))) •
            EuclideanSpace.proj (𝕜 := ℝ) j)
      θ := by
  have hfun : stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (rastrigin a ξ) =
      fun θ' : EuclideanSpace ℝ (Fin n) ↦
        (n : ℝ) * σ ^ 2 + ‖θ'‖ ^ 2 -
          ∑ j : Fin n, a j * Real.cos (ξ j * θ' j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) := by
    ext θ'
    exact stochasticRelaxation_isotropicGaussian_rastrigin a ξ θ' σ
  rw [hfun]
  have hquad : HasFDerivAt
      (fun θ' : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) * σ ^ 2 + ‖θ'‖ ^ 2)
      (2 • innerSL ℝ θ) θ := by
    convert (hasFDerivAt_const ((n : ℝ) * σ ^ 2) θ).add
      (hasStrictFDerivAt_norm_sq θ).hasFDerivAt using 1
    simp
  have hterm : ∀ j : Fin n,
      HasFDerivAt
        (fun θ' : EuclideanSpace ℝ (Fin n) ↦
          a j * Real.cos (ξ j * θ' j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)))
        ((-(a j * ξ j * Real.sin (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)))) •
          EuclideanSpace.proj (𝕜 := ℝ) j)
        θ := by
    intro j
    have hproj : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin n) ↦ θ' j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) θ :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hlin : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin n) ↦ ξ j * θ' j)
        (ξ j • EuclideanSpace.proj (𝕜 := ℝ) j) θ := by
      simpa using hproj.const_mul (ξ j)
    have hcos : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin n) ↦ Real.cos (ξ j * θ' j))
        ((-Real.sin (ξ j * θ j)) • (ξ j • EuclideanSpace.proj (𝕜 := ℝ) j)) θ :=
      hlin.cos
    have hmul1 : HasFDerivAt
        (fun θ' : EuclideanSpace ℝ (Fin n) ↦ a j * Real.cos (ξ j * θ' j))
        (a j • ((-Real.sin (ξ j * θ j)) • (ξ j • EuclideanSpace.proj (𝕜 := ℝ) j))) θ :=
      hcos.const_mul (a j)
    have hmul2 : HasFDerivAt
        (fun θ' : EuclideanSpace ℝ (Fin n) ↦
          (a j * Real.cos (ξ j * θ' j)) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)))
        (Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) •
          (a j • ((-Real.sin (ξ j * θ j)) • (ξ j • EuclideanSpace.proj (𝕜 := ℝ) j)))) θ := by
      simpa [mul_comm] using hmul1.const_mul (Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)))
    convert hmul2 using 1
    ext v
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun θ' : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, a j * Real.cos (ξ j * θ' j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)))
      (∑ j : Fin n,
        (-(a j * ξ j * Real.sin (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)))) •
          EuclideanSpace.proj (𝕜 := ℝ) j)
      θ := by
    have hraw := HasFDerivAt.sum (u := Finset.univ) (fun j _ ↦ hterm j)
    convert hraw using 1
    ext θ'
    simp
  convert hquad.sub hsum using 1
  ext v
  simp [sub_eq_add_neg]

/-- Explicit directional derivative of the isotropic Gaussian Rastrigin relaxation along any
direction `v : EuclideanSpace ℝ (Fin n)`. -/
theorem lineDeriv_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) (θ v : EuclideanSpace ℝ (Fin n)) :
    lineDeriv ℝ (stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (rastrigin a ξ)) θ v =
      2 * ⟪θ, v⟫ +
        ∑ j : Fin n,
          a j * ξ j * Real.sin (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) * v j := by
  have hf := (hasFDerivAt_stochasticRelaxation_isotropicGaussian_rastrigin a ξ σ θ).hasLineDerivAt v
  rw [hf.lineDeriv]
  simp [smul_eq_mul, mul_assoc]

/-- Explicit `HasGradientAt` witness for the isotropic Gaussian Rastrigin relaxation. -/
theorem hasGradientAt_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (rastrigin a ξ))
      (WithLp.toLp 2 fun j : Fin n ↦
        2 * θ j + a j * ξ j * Real.sin (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)))
      θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_stochasticRelaxation_isotropicGaussian_rastrigin a ξ σ θ using 1
  ext v
  simp only [toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, add_apply, smul_apply,
    innerSL_apply_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Explicit coordinate formula for the gradient of the isotropic Gaussian relaxation of
`rastrigin a ξ`. -/
theorem gradient_stochasticRelaxation_isotropicGaussian_rastrigin_apply {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradient (stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (rastrigin a ξ)) θ j =
      2 * θ j + a j * ξ j * Real.sin (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) := by
  rw [(hasGradientAt_stochasticRelaxation_isotropicGaussian_rastrigin a ξ σ θ).gradient]

/-- Explicit global Lipschitz constant for the gradient of the isotropic Gaussian Rastrigin
relaxation at scale `σ`. -/
noncomputable def rastriginRelaxationGradLipschitzConst {n : ℕ} (a ξ : Fin n → ℝ) (σ : ℝ) :
    ℝ≥0 :=
  (2 + ∑ j : Fin n, |a j| * (ξ j) ^ 2 * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))).toNNReal

/-- Explicit unfolding of `rastriginRelaxationGradLipschitzConst`. -/
theorem rastriginRelaxationGradLipschitzConst_def {n : ℕ} (a ξ : Fin n → ℝ) (σ : ℝ) :
    rastriginRelaxationGradLipschitzConst a ξ σ =
      (2 + ∑ j : Fin n, |a j| * (ξ j) ^ 2 * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))).toNNReal := by
  rfl

/-- Unfolding of `rastriginRelaxationGradLipschitzConst` as a nonnegative real. -/
@[simp]
theorem coe_rastriginRelaxationGradLipschitzConst {n : ℕ} (a ξ : Fin n → ℝ) (σ : ℝ) :
    (rastriginRelaxationGradLipschitzConst a ξ σ : ℝ) =
      2 + ∑ j : Fin n, |a j| * (ξ j) ^ 2 * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) := by
  have hnonneg :
      0 ≤ 2 + ∑ j : Fin n, |a j| * (ξ j) ^ 2 * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
  exact Real.coe_toNNReal _ hnonneg

private theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hlip : LipschitzWith 1 Real.sin := by
    refine lipschitzWith_of_nnNorm_fderiv_le Real.differentiable_sin fun t ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [fderiv_eq_smul_deriv, norm_smul, Real.deriv_sin, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (norm_nonneg u)
  simpa [Real.dist_eq] using hlip.dist_le_mul x y

/-- The gradient of the isotropic Gaussian relaxation of `rastrigin a ξ` is globally Lipschitz
with explicit constant `rastriginRelaxationGradLipschitzConst a ξ σ` for every `σ : ℝ`. -/
theorem lipschitzWith_gradient_stochasticRelaxation_isotropicGaussian_rastrigin_const {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) :
    LipschitzWith (rastriginRelaxationGradLipschitzConst a ξ σ)
      (gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ))) := by
  set M : ℝ := 2 + ∑ j : Fin n, |a j| * (ξ j) ^ 2 * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))
  have hM_nonneg : 0 ≤ M :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
  rw [lipschitzWith_iff_dist_le_mul]
  intro θ₁ θ₂
  rw [coe_rastriginRelaxationGradLipschitzConst, dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ j : Fin n,
      |(gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₁ -
          gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₂) j| ≤
        M * |(θ₁ - θ₂) j| := by
    intro j
    set E_j : ℝ := Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))
    have hEj : 0 ≤ E_j := Real.exp_nonneg _
    have hdiff :
        (gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₁ -
            gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₂) j =
          2 * (θ₁ j - θ₂ j) +
            a j * ξ j * E_j * (Real.sin (ξ j * θ₁ j) - Real.sin (ξ j * θ₂ j)) := by
      change gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₁ j -
        gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₂ j = _
      rw [gradient_stochasticRelaxation_isotropicGaussian_rastrigin_apply,
        gradient_stochasticRelaxation_isotropicGaussian_rastrigin_apply]
      ring
    have hsin : |Real.sin (ξ j * θ₁ j) - Real.sin (ξ j * θ₂ j)| ≤ |ξ j| * |θ₁ j - θ₂ j| := by
      calc
        |Real.sin (ξ j * θ₁ j) - Real.sin (ξ j * θ₂ j)|
          ≤ |ξ j * θ₁ j - ξ j * θ₂ j| := abs_sin_sub_sin_le _ _
        _ = |ξ j * (θ₁ j - θ₂ j)| := by rw [← mul_sub]
        _ = |ξ j| * |θ₁ j - θ₂ j| := abs_mul _ _
    have hterm_le_sum :
        |a j| * (ξ j) ^ 2 * E_j ≤ ∑ i : Fin n, |a i| * (ξ i) ^ 2 *
          Real.exp (-(σ ^ 2 * (ξ i) ^ 2 / 2)) :=
      Finset.single_le_sum
        (f := fun i : Fin n ↦ |a i| * (ξ i) ^ 2 * Real.exp (-(σ ^ 2 * (ξ i) ^ 2 / 2)))
        (fun i _ ↦ by positivity) (Finset.mem_univ j)
    calc
      |(gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₁ -
          gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₂) j|
        = |2 * (θ₁ j - θ₂ j) +
            a j * ξ j * E_j * (Real.sin (ξ j * θ₁ j) - Real.sin (ξ j * θ₂ j))| := by
              rw [hdiff]
      _ ≤ |2 * (θ₁ j - θ₂ j)| +
            |a j * ξ j * E_j * (Real.sin (ξ j * θ₁ j) - Real.sin (ξ j * θ₂ j))| :=
              abs_add_le _ _
      _ = 2 * |θ₁ j - θ₂ j| +
            (|a j| * |ξ j| * E_j) * |Real.sin (ξ j * θ₁ j) - Real.sin (ξ j * θ₂ j)| := by
              rw [abs_mul, Nat.abs_ofNat, abs_mul, abs_mul, abs_mul, abs_of_nonneg hEj]
      _ ≤ 2 * |θ₁ j - θ₂ j| + (|a j| * |ξ j| * E_j) * (|ξ j| * |θ₁ j - θ₂ j|) := by
              gcongr
      _ = (2 + |a j| * (ξ j) ^ 2 * E_j) * |θ₁ j - θ₂ j| := by
              have hsq : |ξ j| * |ξ j| = (ξ j) ^ 2 := by rw [← sq, sq_abs]
              calc
                2 * |θ₁ j - θ₂ j| + (|a j| * |ξ j| * E_j) * (|ξ j| * |θ₁ j - θ₂ j|)
                  = (2 + |a j| * (|ξ j| * |ξ j|) * E_j) * |θ₁ j - θ₂ j| := by ring
                _ = (2 + |a j| * (ξ j) ^ 2 * E_j) * |θ₁ j - θ₂ j| := by rw [hsq]
      _ ≤ M * |(θ₁ - θ₂) j| := by
              change (2 + |a j| * (ξ j) ^ 2 * E_j) * |θ₁ j - θ₂ j| ≤ M * |θ₁ j - θ₂ j|
              gcongr
              linarith
  have hsq :
      ‖gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₁ -
          gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₂‖ ^ 2 ≤
        (M * ‖θ₁ - θ₂‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := hcoord j
    have h1 :
        ((gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₁ -
            gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) θ₂) j) ^
          2 ≤ (M * |(θ₁ - θ₂) j|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hj 2
    simpa [mul_pow, sq_abs] using h1
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg _))).mp hsq

/-- For every scale `σ : ℝ` (in particular for `0 < σ`), the gradient of the isotropic Gaussian
relaxation of `rastrigin a ξ` is globally Lipschitz continuous. -/
theorem lipschitzWith_gradient_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) :
    ∃ L : ℝ≥0,
      LipschitzWith L
        (gradient (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ))) :=
  ⟨rastriginRelaxationGradLipschitzConst a ξ σ,
    lipschitzWith_gradient_stochasticRelaxation_isotropicGaussian_rastrigin_const a ξ σ⟩

/-! ### Hessian / Second Partial Derivatives and Strict Convexity for `σ > σ*` -/

/-- First partial derivative of the isotropic Gaussian Rastrigin relaxation along the `k`-th
standard basis vector `EuclideanSpace.single k 1`. -/
theorem lineDeriv_stochasticRelaxation_isotropicGaussian_rastrigin_single {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    lineDeriv ℝ (stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (rastrigin a ξ)) θ
        (EuclideanSpace.single k (1 : ℝ)) =
      2 * θ k + a k * ξ k * Real.sin (ξ k * θ k) * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2)) := by
  rw [lineDeriv_stochasticRelaxation_isotropicGaussian_rastrigin]
  have hinner : ⟪θ, EuclideanSpace.single k (1 : ℝ)⟫ = θ k := by
    simp [EuclideanSpace.inner_single_right]
  rw [hinner, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Second partial derivative of the isotropic Gaussian Rastrigin relaxation along standard basis
vectors `EuclideanSpace.single k 1` and `EuclideanSpace.single j 1`, exhibiting the diagonal
Hessian structure with Kronecker delta `if j = k then ... else 0`. -/
theorem lineDeriv_lineDeriv_stochasticRelaxation_isotropicGaussian_rastrigin_single {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    lineDeriv ℝ
        (fun θ' ↦ lineDeriv ℝ
          (stochasticRelaxation (fun θ'' ↦ isotropicGaussian θ'' σ) (rastrigin a ξ))
          θ' (EuclideanSpace.single k (1 : ℝ)))
        θ (EuclideanSpace.single j (1 : ℝ)) =
      if j = k then
        2 + a j * (ξ j) ^ 2 * Real.cos (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))
      else 0 := by
  have hfun :
      (fun θ' : EuclideanSpace ℝ (Fin n) ↦
          lineDeriv ℝ (stochasticRelaxation (fun θ'' ↦ isotropicGaussian θ'' σ) (rastrigin a ξ))
            θ' (EuclideanSpace.single k (1 : ℝ))) =
        fun θ' : EuclideanSpace ℝ (Fin n) ↦
          2 * θ' k + a k * ξ k * Real.sin (ξ k * θ' k) * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2)) := by
    ext θ'
    exact lineDeriv_stochasticRelaxation_isotropicGaussian_rastrigin_single a ξ σ θ' k
  rw [hfun]
  have hproj : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin n) ↦ θ' k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hlin1 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin n) ↦ 2 * θ' k)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) k) θ := by
    simpa using hproj.const_mul (2 : ℝ)
  have hlin2 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin n) ↦ ξ k * θ' k)
      (ξ k • EuclideanSpace.proj (𝕜 := ℝ) k) θ := by
    simpa using hproj.const_mul (ξ k)
  have hsin : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin n) ↦ Real.sin (ξ k * θ' k))
      (Real.cos (ξ k * θ k) • (ξ k • EuclideanSpace.proj (𝕜 := ℝ) k)) θ :=
    hlin2.sin
  have hmul : HasFDerivAt
      (fun θ' : EuclideanSpace ℝ (Fin n) ↦
        a k * ξ k * Real.sin (ξ k * θ' k) * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2)))
      ((a k * ξ k * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2))) •
        (Real.cos (ξ k * θ k) • (ξ k • EuclideanSpace.proj (𝕜 := ℝ) k))) θ := by
    have hrew :
        (fun θ' : EuclideanSpace ℝ (Fin n) ↦
            a k * ξ k * Real.sin (ξ k * θ' k) * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2))) =
          fun θ' : EuclideanSpace ℝ (Fin n) ↦
            (a k * ξ k * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2))) * Real.sin (ξ k * θ' k) := by
      ext θ'
      ring
    rw [hrew]
    exact hsin.const_mul (a k * ξ k * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2)))
  have hsum_fderiv : HasFDerivAt
      (fun θ' : EuclideanSpace ℝ (Fin n) ↦
        2 * θ' k + a k * ξ k * Real.sin (ξ k * θ' k) * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2)))
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) k +
        (a k * ξ k * Real.exp (-(σ ^ 2 * (ξ k) ^ 2 / 2))) •
          (Real.cos (ξ k * θ k) • (ξ k • EuclideanSpace.proj (𝕜 := ℝ) k))) θ := by
    convert hlin1.add hmul using 1
  have hderiv := hsum_fderiv.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))
  rw [hderiv.lineDeriv]
  by_cases hjk : j = k
  · subst hjk
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply, smul_eq_mul,
      ↓reduceIte]
    ring
  · have hkj : k ≠ j := Ne.symm hjk
    simp [add_apply, smul_apply, smul_eq_mul, hjk, hkj]

/-- The diagonal entries of the Hessian of the isotropic Gaussian Rastrigin relaxation at `θ` are
all strictly positive if and only if every coordinate oscillatory curvature term exceeds `-2`. -/
theorem hessianDiag_pos_iff_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (∀ j : Fin n,
        0 < 2 + a j * (ξ j) ^ 2 * Real.cos (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))) ↔
      ∀ j : Fin n,
        -2 < a j * (ξ j) ^ 2 * Real.cos (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) := by
  refine forall_congr' fun j ↦ ?_
  constructor <;> intro h <;> linarith

/-- Equivalence between the uniform oscillatory-curvature bound
`a * ξ ^ 2 * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) < 2` and the logarithmic scale threshold
`2 / ξ ^ 2 * Real.log (a * ξ ^ 2 / 2) < σ ^ 2` for `0 < a` and `0 < ξ`. -/
theorem rastrigin_damping_lt_two_iff_log_lt_sq {a ξ σ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    a * ξ ^ 2 * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) < 2 ↔
      2 / ξ ^ 2 * Real.log (a * ξ ^ 2 / 2) < σ ^ 2 := by
  have hξ2 : 0 < ξ ^ 2 := sq_pos_of_pos hξ
  have hpos : 0 < a * ξ ^ 2 / 2 := by positivity
  have hexp_pos : 0 < Real.exp (σ ^ 2 * ξ ^ 2 / 2) := Real.exp_pos _
  constructor
  · intro h
    have h1 : a * ξ ^ 2 / 2 < Real.exp (σ ^ 2 * ξ ^ 2 / 2) := by
      rw [div_lt_iff₀ zero_lt_two]
      have hmul : (a * ξ ^ 2 * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2))) *
          Real.exp (σ ^ 2 * ξ ^ 2 / 2) < 2 * Real.exp (σ ^ 2 * ξ ^ 2 / 2) :=
        mul_lt_mul_of_pos_right h hexp_pos
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      linarith
    have hlog : Real.log (a * ξ ^ 2 / 2) < σ ^ 2 * ξ ^ 2 / 2 :=
      (Real.log_lt_iff_lt_exp hpos).mpr h1
    have h2 : 2 * Real.log (a * ξ ^ 2 / 2) < σ ^ 2 * ξ ^ 2 := by linarith
    have hdiv : (2 * Real.log (a * ξ ^ 2 / 2)) / ξ ^ 2 < σ ^ 2 := (div_lt_iff₀ hξ2).mpr h2
    simpa [div_mul_eq_mul_div] using hdiv
  · intro h
    have hdiv : (2 * Real.log (a * ξ ^ 2 / 2)) / ξ ^ 2 < σ ^ 2 := by
      simpa [div_mul_eq_mul_div] using h
    have h2 : 2 * Real.log (a * ξ ^ 2 / 2) < σ ^ 2 * ξ ^ 2 := (div_lt_iff₀ hξ2).mp hdiv
    have hlog : Real.log (a * ξ ^ 2 / 2) < σ ^ 2 * ξ ^ 2 / 2 := by linarith
    have h1 : a * ξ ^ 2 / 2 < Real.exp (σ ^ 2 * ξ ^ 2 / 2) :=
      (Real.log_lt_iff_lt_exp hpos).mp hlog
    have hmul : (a * ξ ^ 2 / 2) * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) <
        Real.exp (σ ^ 2 * ξ ^ 2 / 2) * Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) :=
      mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith

private theorem convexOn_coord_aux {c ξ A : ℝ} (hA : 0 ≤ A) (hc : A * ξ ^ 2 ≤ c) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (c / 2) * t ^ 2 - A * Real.cos (ξ * t)) := by
  let g : ℝ → ℝ := fun t ↦ (c / 2) * t ^ 2 - A * Real.cos (ξ * t)
  let g' : ℝ → ℝ := fun t ↦ c * t + A * ξ * Real.sin (ξ * t)
  let g'' : ℝ → ℝ := fun t ↦ c + A * ξ ^ 2 * Real.cos (ξ * t)
  have hg_cont : ContinuousOn g Set.univ := by
    refine Continuous.continuousOn ?_
    fun_prop
  have hg1 : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hquad : HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2) (c * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (c / 2) using 1
      ring
    have hcos : HasDerivAt (fun s : ℝ ↦ A * Real.cos (ξ * s)) (-(A * ξ * Real.sin (ξ * t))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ξ * s) ξ t := by
        simpa using (hasDerivAt_id t).const_mul ξ
      convert hlin.cos.const_mul A using 1
      ring
    convert hquad.sub hcos using 1
    simp [g', sub_neg_eq_add]
  have hg2 : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hsin : HasDerivAt (fun s : ℝ ↦ A * ξ * Real.sin (ξ * s))
        (A * ξ ^ 2 * Real.cos (ξ * t)) t := by
      have hinner : HasDerivAt (fun s : ℝ ↦ ξ * s) ξ t := by
        simpa using (hasDerivAt_id t).const_mul ξ
      have hrew : (fun s : ℝ ↦ A * ξ * Real.sin (ξ * s)) =
          fun s : ℝ ↦ (A * ξ) * Real.sin (ξ * s) := by
        ext s
        ring
      rw [hrew]
      convert hinner.sin.const_mul (A * ξ) using 1
      ring
    exact hlin.add hsin
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ hg_cont
    (f' := g') (f'' := g'')
    (fun t _ ↦ (hg1 t).hasDerivWithinAt)
    (fun t _ ↦ (hg2 t).hasDerivWithinAt) ?_
  intro t _
  have hcos_ge : -(A * ξ ^ 2) ≤ A * ξ ^ 2 * Real.cos (ξ * t) := by
    have hnonneg : 0 ≤ A * ξ ^ 2 := mul_nonneg hA (sq_nonneg ξ)
    have h1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (ξ * t)) hnonneg
    linarith
  dsimp [g'']
  linarith

/-- Above the logarithmic variance threshold `σStar`, the isotropic Gaussian stochastic relaxation
of `rastrigin a ξ` is globally strongly convex with positive strong-convexity modulus on
`EuclideanSpace ℝ (Fin n)`. -/
theorem strongConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    {a ξ : Fin n → ℝ} {σStar σ : ℝ}
    (ha : ∀ j, 0 < a j) (hξ : ∀ j, 0 < ξ j) (hσStar : 0 ≤ σStar)
    (hthresh : ∀ j : Fin n, 2 / (ξ j) ^ 2 * Real.log (a j * (ξ j) ^ 2 / 2) < σStar ^ 2)
    (hσ : σStar < σ) :
    ∃ m > 0,
      StrongConvexOn Set.univ m
        (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) := by
  have hσ_pos : 0 < σ := lt_of_le_of_lt hσStar hσ
  have hσ_sq_lt : σStar ^ 2 < σ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hσStar, abs_of_pos hσ_pos])
  have hdamp : ∀ j : Fin n,
      a j * (ξ j) ^ 2 * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) < 2 := by
    intro j
    exact (rastrigin_damping_lt_two_iff_log_lt_sq (ha j) (hξ j)).mpr
      (lt_trans (hthresh j) hσ_sq_lt)
  let m_coord : Fin n → ℝ := fun j ↦
    2 - a j * (ξ j) ^ 2 * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))
  have hm_coord_pos : ∀ j : Fin n, 0 < m_coord j := fun j ↦ sub_pos.mpr (hdamp j)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨2, zero_lt_two, ?_⟩
    rw [strongConvexOn_iff_convex]
    have hconst : (fun x : EuclideanSpace ℝ (Fin 0) ↦
        stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ) x -
          2 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x
      rw [Subsingleton.elim x 0, stochasticRelaxation_isotropicGaussian_rastrigin]
      simp
    rw [hconst]
    exact convexOn_const 0 convex_univ
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty m_coord
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hm_coord_pos j
    have hm_le : ∀ j : Fin n, m ≤ m_coord j := fun j ↦
      Finset.inf'_le m_coord (Finset.mem_univ j)
    refine ⟨m, hm_pos, ?_⟩
    rw [strongConvexOn_iff_convex]
    have hdecomp :
        (fun θ : EuclideanSpace ℝ (Fin n) ↦
            stochasticRelaxation (fun θ' ↦ isotropicGaussian θ' σ) (rastrigin a ξ) θ -
              m / 2 * ‖θ‖ ^ 2) =
          (fun _ : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) * σ ^ 2) +
            ∑ j : Fin n, fun θ : EuclideanSpace ℝ (Fin n) ↦
              ((2 - m) / 2) * (θ j) ^ 2 -
                (a j * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))) * Real.cos (ξ j * θ j) := by
      ext θ
      rw [stochasticRelaxation_isotropicGaussian_rastrigin, EuclideanSpace.real_norm_sq_eq,
        Pi.add_apply, Finset.sum_apply, Finset.mul_sum]
      simp only [Finset.sum_sub_distrib]
      have hquad_eq :
          (∑ j : Fin n, (θ j) ^ 2) - ∑ j : Fin n, m / 2 * (θ j) ^ 2 =
            ∑ j : Fin n, (2 - m) / 2 * (θ j) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hcos_eq :
          (∑ j : Fin n, a j * Real.cos (ξ j * θ j) * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))) =
            ∑ j : Fin n, (a j * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))) * Real.cos (ξ j * θ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      linarith
    rw [hdecomp]
    have hsum_conv :
        ConvexOn ℝ Set.univ
          (∑ j : Fin n, fun θ : EuclideanSpace ℝ (Fin n) ↦
            ((2 - m) / 2) * (θ j) ^ 2 -
              (a j * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))) * Real.cos (ξ j * θ j)) := by
      have hterm_conv : ∀ j : Fin n,
          ConvexOn ℝ Set.univ
            (fun θ : EuclideanSpace ℝ (Fin n) ↦
              ((2 - m) / 2) * (θ j) ^ 2 -
                (a j * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))) * Real.cos (ξ j * θ j)) := by
        intro j
        have hA_nonneg : 0 ≤ a j * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2)) :=
          mul_nonneg (ha j).le (Real.exp_nonneg _)
        have h1d : ConvexOn ℝ Set.univ
            (fun t : ℝ ↦
              ((2 - m) / 2) * t ^ 2 -
                (a j * Real.exp (-(σ ^ 2 * (ξ j) ^ 2 / 2))) * Real.cos (ξ j * t)) := by
          refine convexOn_coord_aux hA_nonneg ?_
          have hj := hm_le j
          dsimp [m_coord] at hj
          linarith
        exact h1d.comp_linearMap (EuclideanSpace.projₗ j)
      refine Finset.sum_induction _ (fun f ↦ ConvexOn ℝ Set.univ f)
        (fun _ _ hf hg ↦ hf.add hg) (convexOn_const 0 convex_univ) fun j _ ↦ hterm_conv j
    exact (convexOn_const ((n : ℝ) * σ ^ 2) convex_univ).add hsum_conv

/-- Above the logarithmic variance threshold `σStar`, the isotropic Gaussian stochastic relaxation
of `rastrigin a ξ` is globally strictly convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem strictConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    {a ξ : Fin n → ℝ} {σStar σ : ℝ}
    (ha : ∀ j, 0 < a j) (hξ : ∀ j, 0 < ξ j) (hσStar : 0 ≤ σStar)
    (hthresh : ∀ j : Fin n, 2 / (ξ j) ^ 2 * Real.log (a j * (ξ j) ^ 2 / 2) < σStar ^ 2)
    (hσ : σStar < σ) :
    StrictConvexOn ℝ Set.univ
      (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) := by
  rcases strongConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin
    ha hξ hσStar hthresh hσ with ⟨m, hm, hstrong⟩
  exact hstrong.strictConvexOn hm

/-- For any positive amplitudes `a j > 0` and positive frequencies `ξ j > 0`, there exists a
critical threshold `σStar > 0` such that the isotropic Gaussian relaxation of `rastrigin a ξ` is
globally strictly convex for every `σ > σStar`. -/
theorem exists_threshold_strictConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ}
    {a ξ : Fin n → ℝ} (ha : ∀ j, 0 < a j) (hξ : ∀ j, 0 < ξ j) :
    ∃ σStar > 0, ∀ σ > σStar,
      StrictConvexOn ℝ Set.univ
        (stochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ)) := by
  let B : ℝ := ∑ j : Fin n, |2 / (ξ j) ^ 2 * Real.log (a j * (ξ j) ^ 2 / 2)|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  let σStar : ℝ := Real.sqrt (B + 1)
  have hB1_pos : 0 < B + 1 := by linarith
  have hσStar_pos : 0 < σStar := Real.sqrt_pos.mpr hB1_pos
  have hσStar_sq : σStar ^ 2 = B + 1 := Real.sq_sqrt hB1_pos.le
  have hthresh : ∀ j : Fin n,
      2 / (ξ j) ^ 2 * Real.log (a j * (ξ j) ^ 2 / 2) < σStar ^ 2 := by
    intro j
    have hj_abs : |2 / (ξ j) ^ 2 * Real.log (a j * (ξ j) ^ 2 / 2)| ≤ B :=
      Finset.single_le_sum
        (f := fun i : Fin n ↦ |2 / (ξ i) ^ 2 * Real.log (a i * (ξ i) ^ 2 / 2)|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hj_le : 2 / (ξ j) ^ 2 * Real.log (a j * (ξ j) ^ 2 / 2) ≤ B :=
      (le_abs_self _).trans hj_abs
    linarith
  refine ⟨σStar, hσStar_pos, fun σ hσ ↦ ?_⟩
  exact strictConvexOn_stochasticRelaxation_isotropicGaussian_rastrigin
    ha hξ hσStar_pos.le hthresh hσ

end Papers.arxiv_2011_06064
