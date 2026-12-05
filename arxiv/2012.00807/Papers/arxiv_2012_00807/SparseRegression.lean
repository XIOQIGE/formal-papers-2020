module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_00807.SparseRegressionDefs
public import Papers.arxiv_2012_00807.SparseRegressionNoise

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Papers.arxiv_2012_00807.GaussianConcentration
import Papers.arxiv_2012_00807.GaussianMoments
import Papers.arxiv_2012_00807.GeneralTheory
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Sparse Linear Model with the $\ell_1$-Norm (Theorems 3.1 and 3.2)

Formalizes Theorems 3.1 and 3.2 of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`) under
standard Lean axioms, assembling the subdifferential bounds (`SparseRegressionDefs`) and noise
interpolator bounds (`SparseRegressionNoise`):

- Non-asymptotic prediction error bounds for minimum $\ell_1$-norm interpolators (basis pursuit,
  `sparseRegression_interpolator_error_bound`, Theorem 3.1) and regularized empirical risk
  minimizers (Lasso, `sparseRegression_rerm_error_bound`, Theorem 3.2), both without sparsity and
  in the `s`-sparse restricted-eigenvalue regime, with the exact diagonal-scale factor
  `maxDiag hp S` on the `‖hStar‖₁² log(p/n) / n` term.
- Exact unit-diagonal corollaries (`sparseRegression_interpolator_error_bound_of_maxDiag_le_one`,
  `sparseRegression_rerm_error_bound_of_maxDiag_le_one`) and a simultaneous counterexample
  (`exists_sparseRegression_unscaled_counterexample`) showing that omitting `maxDiag hp S` on the
  `‖hStar‖₁² log(p/n) / n` term fails for scaled isotropic covariances `S = σ² I_p`.

## Main declarations

- `Papers.arxiv_2012_00807.sparseRegression_interpolator_error_bound`
- `Papers.arxiv_2012_00807.sparseRegression_rerm_error_bound`
- `Papers.arxiv_2012_00807.sparseRegression_interpolator_error_bound_of_maxDiag_le_one`
- `Papers.arxiv_2012_00807.sparseRegression_rerm_error_bound_of_maxDiag_le_one`
- `Papers.arxiv_2012_00807.exists_sparseRegression_unscaled_counterexample`

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`):
- Section 3.1 (`lines 460–496`): `sparseRegression_interpolator_error_bound`,
  `sparseRegression_rerm_error_bound`.
- Section 5.4 (`lines 935–976`): assembly of Theorems 3.1 & 3.2 from Steps 1–5.

## Formalization Notes

In the non-sparse displays of Theorem 3.1 (`L1Interpolation.tex`, line 463) and Theorem 3.2
(`L1Interpolation.tex`, line 489), the term `‖h*‖₁² log(p/n) / n` omits the diagonal-variance
factor `max_i Σ_{ii}` that enters via `r*(γ)²` (Section 5.4, line 912). Since
`1 ∨ (sup_{‖b‖₁=1} ‖Σ^{-1/2} b‖₁² max_i Σ_{ii})` is scale-invariant under `Σ ↦ σ² Σ` while
`‖Σ^{1/2}(hHat - h*)‖₂²` scales as `σ²` in the noiseless regime `ξ = 0`, both unscaled displays
fail for `Σ = σ² I_p` with large `σ` (`exists_sparseRegression_unscaled_counterexample`). The
repaired bounds carry `maxDiag hp S` on the `‖h*‖₁² log(p/n) / n` term and recover the literal
printed displays whenever `maxDiag hp S ≤ 1`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise
open scoped RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. Deterministic and Probabilistic Helpers for Theorems 3.1 and 3.2 -/
section SparseRegressionHelpers

private lemma log_two_ge_half_sparse : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
  rw [one_div, Real.log_inv] at h1; linarith

private lemma sparse_c1_def_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let γ : ℝ := 1 / (216 * Real.sqrt 3)
    let q : ℝ := 1 / (1 - β)
    0 < max (((2 * Real.log (72 / β) + 1) * Real.sqrt (2 * Real.pi)) ^ q)
      (max (Real.exp (1 / β)) ((384 * Real.exp 1) / γ ^ 2) * 2 ^ q) := by
  intro γ q
  have hlog72 : 0 < Real.log (72 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma sparse_c1_implies {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n p : ℕ} (hn2 : 2 ≤ n)
    (hp_cond :
      let γ : ℝ := 1 / (216 * Real.sqrt 3)
      let q : ℝ := 1 / (1 - β)
      max (((2 * Real.log (72 / β) + 1) * Real.sqrt (2 * Real.pi)) ^ q)
        (max (Real.exp (1 / β)) ((384 * Real.exp 1) / γ ^ 2) * 2 ^ q) *
        (n : ℝ) * Real.log (n : ℝ) ^ q ≤ (p : ℝ)) :
    let γ : ℝ := 1 / (216 * Real.sqrt 3)
    (n : ℝ) *
        max ((Real.log (72 * (n : ℝ) / β) * Real.sqrt (2 * Real.pi)) ^ (1 / (1 - β)))
            (Real.exp (1 / β)) ≤ (p : ℝ) ∧
      (384 * Real.exp 1) / γ ^ 2 ≤ (p : ℝ) / (n : ℝ) ∧
      Real.exp 1 ≤ (p : ℝ) / (n : ℝ) ∧
      2 * γ ^ 2 * (n : ℝ) < (p : ℝ) ∧
      2 ≤ p := by
  intro γ
  set q : ℝ := 1 / (1 - β)
  set c₁ : ℝ := max (((2 * Real.log (72 / β) + 1) * Real.sqrt (2 * Real.pi)) ^ q)
    (max (Real.exp (1 / β)) ((384 * Real.exp 1) / γ ^ 2) * 2 ^ q)
  have hq_pos : 0 < q := div_pos zero_lt_one (sub_pos.mpr hβ1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    log_two_ge_half_sparse.trans (Real.log_le_log (by norm_num) hn_ge2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog72 : 0 < Real.log (72 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have hcond_div : c₁ * Real.log (n : ℝ) ^ q ≤ (p : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; linarith
  have hpow_half : (1 / 2 : ℝ) ^ q ≤ Real.log (n : ℝ) ^ q :=
    Real.rpow_le_rpow (by norm_num) hlogn_ge hq_pos.le
  have h2_cancel : (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hK_le : max (Real.exp (1 / β)) ((384 * Real.exp 1) / γ ^ 2) ≤ (p : ℝ) / (n : ℝ) := by
    calc max (Real.exp (1 / β)) ((384 * Real.exp 1) / γ ^ 2)
        = max (Real.exp (1 / β)) ((384 * Real.exp 1) / γ ^ 2) * 2 ^ q * (1 / 2 : ℝ) ^ q := by
          rw [mul_assoc, h2_cancel, mul_one]
      _ ≤ c₁ * Real.log (n : ℝ) ^ q :=
          mul_le_mul (le_max_right _ _) hpow_half (by positivity) (by positivity)
      _ ≤ (p : ℝ) / (n : ℝ) := hcond_div
  have hexp_beta_le : Real.exp (1 / β) ≤ (p : ℝ) / (n : ℝ) := (le_max_left _ _).trans hK_le
  have h384_le : (384 * Real.exp 1) / γ ^ 2 ≤ (p : ℝ) / (n : ℝ) := (le_max_right _ _).trans hK_le
  have hexp1_le : Real.exp 1 ≤ (p : ℝ) / (n : ℝ) :=
    (Real.exp_le_exp.mpr ((one_le_div hβ0).mpr hβ1.le)).trans hexp_beta_le
  have hlog_term : (Real.log (72 * (n : ℝ) / β) * Real.sqrt (2 * Real.pi)) ^ q ≤
      (p : ℝ) / (n : ℝ) := by
    have hlog_split : Real.log (72 * (n : ℝ) / β) ≤
        (2 * Real.log (72 / β) + 1) * Real.log (n : ℝ) := by
      rw [show 72 * (n : ℝ) / β = (72 / β) * (n : ℝ) by ring,
        Real.log_mul (by positivity) hn_pos.ne']; nlinarith
    have hprod_le : Real.log (72 * (n : ℝ) / β) * Real.sqrt (2 * Real.pi) ≤
        ((2 * Real.log (72 / β) + 1) * Real.sqrt (2 * Real.pi)) * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hlog_split (Real.sqrt_nonneg (2 * Real.pi)); linarith
    have hlog72n_nn : 0 ≤ Real.log (72 * (n : ℝ) / β) :=
      Real.log_nonneg (by rw [one_le_div hβ0]; nlinarith)
    calc (Real.log (72 * (n : ℝ) / β) * Real.sqrt (2 * Real.pi)) ^ q
        ≤ (((2 * Real.log (72 / β) + 1) * Real.sqrt (2 * Real.pi)) * Real.log (n : ℝ)) ^ q :=
          Real.rpow_le_rpow (by positivity) hprod_le hq_pos.le
      _ = ((2 * Real.log (72 / β) + 1) * Real.sqrt (2 * Real.pi)) ^ q * Real.log (n : ℝ) ^ q :=
          Real.mul_rpow (by positivity) hlogn_pos.le
      _ ≤ c₁ * Real.log (n : ℝ) ^ q :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ (p : ℝ) / (n : ℝ) := hcond_div
  have hmax_le : (n : ℝ) *
      max ((Real.log (72 * (n : ℝ) / β) * Real.sqrt (2 * Real.pi)) ^ q) (Real.exp (1 / β)) ≤
      (p : ℝ) := (le_div_iff₀' hn_pos).mp (max_le hlog_term hexp_beta_le)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2n_le_p : 2 * (n : ℝ) ≤ (p : ℝ) := by
    have := (le_div_iff₀ hn_pos).mp (he2.trans hexp1_le); linarith
  have hγ_lt1 : 2 * γ ^ 2 < 2 := by
    have : γ ^ 2 = 1 / 139968 := by
      dsimp [γ]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [this]; norm_num
  exact ⟨hmax_le, h384_le, hexp1_le, by nlinarith, by exact_mod_cast (by linarith : (2 : ℝ) ≤ p)⟩

private lemma one_sub_p_exp_le_zero_of_lt {n p : ℕ} (hn_lt : n < 2000) (hp2 : 2 ≤ p) :
    1 - (p : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) ≤ 0 := by
  have hn_real : (n : ℝ) ≤ 2000 := by exact_mod_cast hn_lt.le
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hexp_ge : 1 / 2 ≤ Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
    calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [log_two_ge_half_sparse])
  nlinarith

private lemma exp_tail_sparse_ge_two_le {n p : ℕ} (hn_ge : 2000 ≤ n) (hp2 : 2 ≤ p)
    {β : ℝ} (hβ1 : β < 1) :
    Real.exp (-((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8)) +
        (p : ℝ) * Real.exp (-(n : ℝ) / 2) +
        Real.exp (-(Real.exp (1 - β) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ)) ≤
      (p : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
  have hn_real : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hhalf : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hexp_shift : ∀ a : ℝ, a ≤ -(1 : ℝ) + -(1 / 4000 : ℝ) * (n : ℝ) →
      Real.exp a ≤ (1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := fun a ha ↦ by
    calc Real.exp a ≤ Real.exp (-(1 : ℝ) + -(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr ha
      _ = Real.exp (-1 : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_add _ _
      _ ≤ (1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
  have ht1 := hexp_shift (-((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8)) (by nlinarith)
  have ht2 : (p : ℝ) * Real.exp (-(n : ℝ) / 2) ≤
      ((p : ℝ) / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
    have hstep := hexp_shift (-(n : ℝ) / 2) (by linarith)
    nlinarith [Real.exp_pos (-(1 / 4000 : ℝ) * (n : ℝ))]
  have hrate : (1 / 6 : ℝ) ≤ Real.exp (1 - β) / (2 * Real.sqrt (2 * Real.pi)) := by
    have hsp_lt : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    have hexp_ge1 : 1 ≤ Real.exp (1 - β) := Real.one_le_exp (by linarith)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have ht3 := hexp_shift (-(Real.exp (1 - β) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ))
    (by nlinarith)
  calc Real.exp (-((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8)) +
        (p : ℝ) * Real.exp (-(n : ℝ) / 2) +
        Real.exp (-(Real.exp (1 - β) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ))
      ≤ (1 + (p : ℝ) / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by linarith
    _ ≤ (p : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma sparse_joint_event_prob {n p : ℕ} (hn_ge : 2000 ≤ n) (hp2 : 2 ≤ p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp_l53 : (n : ℝ) *
      max ((Real.log (72 * (n : ℝ) / β) * Real.sqrt (2 * Real.pi)) ^ (1 / (1 - β)))
          (Real.exp (1 / β)) ≤ (p : ℝ)) :
    let κ : ℝ := 1 / Real.sqrt 3
    let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
    let γ : ℝ := κ * δ / 32
    let μ := multivariateGaussian 0 S
    let N := l1Seminorm p
    1 - (p : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        ({X : Fin n → EuclideanSpace ℝ (Fin p) |
            ∀ h ∈ smallBallCone N μ (localRadFixedPoint N μ n γ),
              predNormSq μ h ≤
                (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)} ∩
          {X : Fin n → EuclideanSpace ℝ (Fin p) |
            ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
              Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
                linfNorm (∑ i : Fin n, v i • X i)}) := by
  intro κ δ γ μ N
  have hn : 0 < n := by omega
  have hp : 0 < p := by omega
  let P := Measure.pi fun _ : Fin n ↦ μ
  have hκ_mem : κ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      (Real.one_le_sqrt.mpr (by norm_num))⟩
  have hδ_eq : δ = 4 / 27 := by
    dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x :=
    ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact l1Seminorm_coercive x⟩
  let E1 : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ h ∈ smallBallCone N μ (localRadFixedPoint N μ n γ),
      predNormSq μ h ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)}
  let E2 : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
        linfNorm (∑ i : Fin n, v i • X i)}
  have hE1_prob : 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ P.real E1 :=
    smallBall_quadratic_process_lower_bound_sharp hcoerc hn (by positivity) hδ_pos
      (hasSmallBall_multivariateGaussian_zero S hκ_mem)
      (localRadFixedPoint_l1_nonempty hn hS.posSemidef (by positivity))
      (fun _ hs ↦ integrable_rademacher_l1 S hs)
  have hE2_prob := sparse_dual_inf_lower_bound hn hp hS hβ0 hβ1 hp_l53
  have hE1_meas : MeasurableSet E1 := by
    rw [show E1 = ⋂ h : {h : EuclideanSpace ℝ (Fin p) //
          h ∈ smallBallCone N μ (localRadFixedPoint N μ n γ)},
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          predNormSq μ h.1 ≤
            (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h.1⟫_ℝ ^ 2)} by ext X; simp [E1]]
    exact (isClosed_iInter fun h ↦ isClosed_le continuous_const (by fun_prop)).measurableSet
  have hE2_meas : MeasurableSet E2 := by
    rw [show E2 = ⋂ v : {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1},
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
            linfNorm (∑ i : Fin n, v.1 i • X i)} by ext X; simp [E2]]
    exact (isClosed_iInter fun v ↦
      isClosed_le continuous_const ((continuous_linfNorm p).comp (by fun_prop))).measurableSet
  have hfail1 : P.real E1ᶜ ≤ Real.exp (-((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8)) := by
    rw [probReal_compl_eq_one_sub hE1_meas]
    have : -δ ^ 2 * (n : ℝ) / 8 = -((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8) := by rw [hδ_eq]; ring
    rw [this] at hE1_prob; linarith
  have hfail2 : P.real E2ᶜ ≤ (p : ℝ) * Real.exp (-(n : ℝ) / 2) +
      Real.exp (-(Real.exp (1 - β) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ)) := by
    rw [probReal_compl_eq_one_sub hE2_meas]; linarith
  have hinter : 1 - (P.real E1ᶜ + P.real E2ᶜ) ≤ P.real (E1 ∩ E2) := by
    have h1 := probReal_compl_eq_one_sub (μ := P) (hE1_meas.inter hE2_meas)
    rw [Set.compl_inter] at h1
    linarith [measureReal_union_le (μ := P) E1ᶜ E2ᶜ]
  linarith [exp_tail_sparse_ge_two_le hn_ge hp2 hβ1]

private lemma sparse_one_one_prob {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef) :
    1 - (1 : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (1 : ℝ)) ≤
      (Measure.pi fun _ : Fin 1 ↦ multivariateGaussian 0 S).real
        {X : Fin 1 → EuclideanSpace ℝ (Fin 1) |
          1 / 2 ≤ |((CFC.sqrt S)⁻¹.toEuclideanLin (X 0)) 0|} := by
  let μ := multivariateGaussian 0 S
  let P := Measure.pi fun _ : Fin 1 ↦ μ
  let ψ : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun X ↦ ((CFC.sqrt S)⁻¹.toEuclideanLin (X 0)) 0
  have hψ_meas : Measurable ψ :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
      ((CFC.sqrt S)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
        (measurable_pi_apply 0))
  have hlaw : P.map ψ = gaussianReal 0 1 := by
    let f1 : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
    let f2 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := (CFC.sqrt S)⁻¹.toEuclideanLin
    let f3 : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) := fun X ↦ X 0
    have hm1 : Measurable f1 := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
    have hm2 : Measurable f2 :=
      (CFC.sqrt S)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable
    have hm3 : Measurable f3 := measurable_pi_apply 0
    have heval : P.map f3 = μ := (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq
    have hf2_law : μ.map f2 = stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
      rw [show μ = (stdGaussian (EuclideanSpace ℝ (Fin 1))).map
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) from
          TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
        Measure.map_map hm2 (by fun_prop)]
      have hcancel : f2 ∘ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) = id :=
        funext fun g ↦ cfcSqrt_inv_toEuclideanLin_apply hS g
      rw [hcancel, Measure.map_id]
    have hf1_law : (stdGaussian (EuclideanSpace ℝ (Fin 1))).map f1 = gaussianReal 0 1 := by
      let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
        innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      have hL : (L : EuclideanSpace ℝ (Fin 1) → ℝ) = f1 := by
        ext y; simp [L, f1, innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.single]
      rw [← hL, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
        variance_dual_stdGaussian, innerSL_apply_norm]; simp
    rw [show ψ = (f1 ∘ f2) ∘ f3 from rfl, ← Measure.map_map (hm1.comp hm2) hm3, heval,
      ← Measure.map_map hm1 hm2, hf2_law, hf1_law]
  have hmeas_set : MeasurableSet {x : ℝ | (1 / 2 : ℝ) ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  rw [show {X : Fin 1 → EuclideanSpace ℝ (Fin 1) |
      1 / 2 ≤ |((CFC.sqrt S)⁻¹.toEuclideanLin (X 0)) 0|} =
      ψ ⁻¹' {x : ℝ | (1 / 2 : ℝ) ≤ |x|} from rfl,
    ← map_measureReal_apply hψ_meas hmeas_set, hlaw]
  have htail := measureReal_abs_le_gaussianReal_le (t := (1 / 2 : ℝ)) (by norm_num)
  have hmeas_le : MeasurableSet {x : ℝ | |x| ≤ (1 / 2 : ℝ)} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hsub : {x : ℝ | |x| ≤ (1 / 2 : ℝ)}ᶜ ⊆ {x : ℝ | (1 / 2 : ℝ) ≤ |x|} := by
    intro x hx; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢; exact hx.le
  have hge_compl : 1 - (gaussianReal 0 1).real {x : ℝ | |x| ≤ (1 / 2 : ℝ)} ≤
      (gaussianReal 0 1).real {x : ℝ | (1 / 2 : ℝ) ≤ |x|} := by
    rw [← probReal_compl_eq_one_sub hmeas_le]; exact measureReal_mono hsub
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hexp_ge : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) ^ 2 / 2)]
  have hu_ge : (7 / 24 : ℝ) ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) / ((1 / 2 : ℝ) + 1) := by
    have hnum : (7 / 16 : ℝ) ≤ Real.sqrt (2 / Real.pi) * Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) := by
      have := mul_le_mul hsqrt_ge hexp_ge (by norm_num) (Real.sqrt_nonneg _); linarith
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]; linarith
  have hexp4000 : 1 - (1 / 4000 : ℝ) ≤ Real.exp (-(1 / 4000 : ℝ) * (1 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4000 : ℝ) * (1 : ℝ))]
  linarith

private lemma max_sq_le_max_sq_sparse {a b : ℝ} : (max a b) ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h]; exact le_max_left _ _

private lemma add_sq_le_two_mul_sq_sparse {a b : ℝ} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sparse_rStar_le_explicit {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hpn : (384 * Real.exp 1) / (1 / (216 * Real.sqrt 3)) ^ 2 ≤ (p : ℝ) / (n : ℝ))
    (hpn_e : Real.exp 1 ≤ (p : ℝ) / (n : ℝ)) :
    localRadFixedPoint (l1Seminorm p) (multivariateGaussian 0 S) n (1 / (216 * Real.sqrt 3)) ≤
      2592 * Real.sqrt (maxDiag hp S) * Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by
  have hup := localRadFixedPoint_l1_le hn hp hS (by positivity) hpn hpn_e
  have hconst : Real.sqrt (48 * maxDiag hp S) / (1 / (216 * Real.sqrt 3)) =
      2592 * Real.sqrt (maxDiag hp S) := by
    rw [div_div_eq_mul_div, div_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48)]
    have h48 : Real.sqrt 48 * Real.sqrt 3 = 12 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48),
        show (48 : ℝ) * 3 = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt 48 * Real.sqrt (maxDiag hp S) * (216 * Real.sqrt 3)
        = 216 * (Real.sqrt 48 * Real.sqrt 3) * Real.sqrt (maxDiag hp S) := by ring
      _ = 2592 * Real.sqrt (maxDiag hp S) := by rw [h48]; ring
  rwa [hconst] at hup

private lemma sparse_hrν_sq_bound {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {β r : ℝ} (hβ0 : 0 < β) (hr_nn : 0 ≤ r)
    (hlog_pos : 0 < Real.log ((p : ℝ) / (n : ℝ)))
    (hr_le : r ≤ 2592 * Real.sqrt (maxDiag hp S) *
      Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)))
    {νHat : EuclideanSpace ℝ (Fin p)} {ξ : Fin n → ℝ}
    (hν_le : l1Seminorm p νHat ≤ invSqrtL1OpNorm S * ‖WithLp.toLp 2 ξ‖ /
      Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ)))) :
    (r * l1Seminorm p νHat) ^ 2 ≤
      13436928 * max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S) *
        (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul_le := mul_le_mul hr_le hν_le (apply_nonneg (l1Seminorm p) νHat) (by positivity)
  have hpow := pow_le_pow_left₀ (mul_nonneg hr_nn (apply_nonneg _ _)) hmul_le 2
  have hrhs_eq : ((2592 * Real.sqrt (maxDiag hp S) *
        Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) *
      (invSqrtL1OpNorm S * ‖WithLp.toLp 2 ξ‖ /
        Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))))) ^ 2 =
      13436928 * (invSqrtL1OpNorm S ^ 2 * maxDiag hp S) *
        (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ))) := by
    rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (maxDiag_pos hp hS).le,
      Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le),
      Real.sq_sqrt (mul_nonneg (by positivity) hlog_pos.le)]
    field_simp [hlog_pos.ne', hβ0.ne', hn_pos.ne']; ring
  rw [hrhs_eq] at hpow
  exact hpow.trans (by gcongr; exact le_max_right _ _)

private lemma sparse_hr_star_sq_bound {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {r : ℝ} (hr_nn : 0 ≤ r)
    (hlog_pos : 0 < Real.log ((p : ℝ) / (n : ℝ)))
    (hr_le : r ≤ 2592 * Real.sqrt (maxDiag hp S) *
      Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)))
    (hStar : EuclideanSpace ℝ (Fin p)) :
    (2 * (r * l1Seminorm p hStar)) ^ 2 ≤
      26873856 * (max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S) *
        (maxDiag hp S * l1Seminorm p hStar ^ 2 *
          (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 2 * (r * l1Seminorm p hStar) ≤
      5184 * Real.sqrt (maxDiag hp S) *
        Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) * l1Seminorm p hStar := by
    have := mul_le_mul_of_nonneg_right hr_le (apply_nonneg (l1Seminorm p) hStar); linarith
  have hpow2 := pow_le_pow_left₀ (mul_nonneg zero_le_two (mul_nonneg hr_nn (apply_nonneg _ _))) h1 2
  have hrhs2 : (5184 * Real.sqrt (maxDiag hp S) *
        Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) * l1Seminorm p hStar) ^ 2 =
      26873856 * (maxDiag hp S * l1Seminorm p hStar ^ 2 *
        (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (maxDiag_pos hp hS).le,
      Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)]; ring
  rw [hrhs2] at hpow2
  have hM_step : maxDiag hp S * l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) ≤
      max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S) *
        (maxDiag hp S * l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) :=
    le_mul_of_one_le_left
      (mul_nonneg (mul_nonneg (maxDiag_pos hp hS).le (sq_nonneg _))
        (div_nonneg hlog_pos.le hn_pos.le))
      (le_max_left _ _)
  linarith only [hpow2, hM_step]

private lemma sparse_h2sr_bound {n p s : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) {r ψ : ℝ} (hψ : 0 < ψ)
    (hr_le : r ≤ 2592 * Real.sqrt (maxDiag hp S) *
      Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)))
    (hsd : maxDiag hp S * (s : ℝ) * Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ) ≤
      (1 / 107495424 : ℝ) * ψ ^ 2) :
    2 * Real.sqrt s * r / ψ ≤ 1 / 2 := by
  have hprod : Real.sqrt s * Real.sqrt (maxDiag hp S) *
      Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) ≤ (1 / 10368 : ℝ) * ψ := by
    have hsq_eq : Real.sqrt s * Real.sqrt (maxDiag hp S) *
        Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) =
        Real.sqrt (maxDiag hp S * (s : ℝ) * Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg s),
        ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg s) (maxDiag_pos hp hS).le)]
      congr 1; ring
    rw [hsq_eq]
    calc Real.sqrt (maxDiag hp S * (s : ℝ) * Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))
        ≤ Real.sqrt ((1 / 107495424 : ℝ) * ψ ^ 2) := Real.sqrt_le_sqrt hsd
      _ = Real.sqrt (((1 / 10368 : ℝ) * ψ) ^ 2) := by congr 1; ring
      _ = (1 / 10368 : ℝ) * ψ := Real.sqrt_sq (by positivity)
  have hnum : 2 * Real.sqrt s * r ≤ (1 / 2 : ℝ) * ψ := by
    calc 2 * Real.sqrt s * r
        ≤ 2 * Real.sqrt s * (2592 * Real.sqrt (maxDiag hp S) *
            Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = 5184 * (Real.sqrt s * Real.sqrt (maxDiag hp S) *
            Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) := by ring
      _ ≤ 5184 * ((1 / 10368 : ℝ) * ψ) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = (1 / 2 : ℝ) * ψ := by ring
  exact (div_le_iff₀ hψ).mpr hnum

private lemma sparse_one_one_inner_eq {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef)
    (x v : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, v⟫_ℝ = ((CFC.sqrt S)⁻¹.toEuclideanLin x) 0 * ((CFC.sqrt S).toEuclideanLin v) 0 := by
  have h1 : ⟪x, v⟫_ℝ = ⟪(CFC.sqrt S)⁻¹.toEuclideanLin x, (CFC.sqrt S).toEuclideanLin v⟫_ℝ := by
    conv_lhs => rw [← cfcSqrt_toEuclideanLin_inv_apply hS x]
    rw [← LinearMap.adjoint_inner_right, cfcSqrt_toEuclideanLin_adjoint S]
  rw [h1, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
  simp [Fin.default_eq_zero, mul_comm]

private lemma sparse_one_one_norm_sq {v : EuclideanSpace ℝ (Fin 1)} :
    ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Finset.sum_singleton]
  simp [Fin.default_eq_zero, Real.norm_eq_abs, sq_abs]

private lemma lp2_norm_sq_fin1 (ξ : Fin 1 → ℝ) :
    ‖WithLp.toLp 2 ξ‖ ^ 2 = (ξ 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]
  simp [Fin.default_eq_zero, Real.norm_eq_abs, sq_abs]

end SparseRegressionHelpers

/-! ### 2. Theorems 3.1 and 3.2 — Basis Pursuit and Lasso RERM Error Bounds -/
section SparseRegressionTheorems

/-- **Theorem 3.1** (`L1Interpolation.tex`, `Theorem \ref{thm cs}` with repaired diagonal-variance
scaling `maxDiag hp S` on the `‖h*‖₁² log(p/n) / n` term): non-asymptotic prediction error bounds
for minimum $\ell_1$-norm interpolators (basis pursuit) under `N(0, S)` Gaussian design, both
without sparsity and in the `s`-sparse restricted-eigenvalue regime. -/
theorem sparseRegression_interpolator_error_bound :
    ∃ C > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ {β : ℝ}, 0 < β → β < 1 →
        ∃ c₁ > (0 : ℝ),
          ∀ {n p : ℕ}, 0 < n → ∀ (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ},
            S.PosDef →
            c₁ * (n : ℝ) * Real.log (n : ℝ) ^ (1 / (1 - β)) ≤ (p : ℝ) →
            1 - (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) ≤
              (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
                {X : Fin n → EuclideanSpace ℝ (Fin p) |
                  ∀ (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
                    (hHat : EuclideanSpace ℝ (Fin p)),
                    IsMinNormInterpolator (l1Seminorm p) X
                      (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
                    let M := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
                    ‖(CFC.sqrt S).toEuclideanLin (hHat - hStar)‖ ^ 2 ≤
                      C * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)) +
                        maxDiag hp S * l1Seminorm p hStar ^ 2 *
                          (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) ∧
                    ∀ {s : ℕ} {ψ : ℝ},
                      (suppFinset hStar).card ≤ s →
                      0 < ψ →
                      HasRestrictedEigenvalue S (suppFinset hStar) ψ →
                      maxDiag hp S * (s : ℝ) * Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ) ≤
                        c₃ * ψ ^ 2 →
                      ‖(CFC.sqrt S).toEuclideanLin (hHat - hStar)‖ ^ 2 ≤
                        C * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)))} := by
  refine ⟨53747712, by norm_num, 1 / 4000, by norm_num, 1 / 107495424, by norm_num, ?_⟩
  intro β hβ0 hβ1
  let γ₀ : ℝ := 1 / (216 * Real.sqrt 3)
  let q : ℝ := 1 / (1 - β)
  let c₁ : ℝ := max (((2 * Real.log (72 / β) + 1) * Real.sqrt (2 * Real.pi)) ^ q)
    (max (Real.exp (1 / β)) ((384 * Real.exp 1) / γ₀ ^ 2) * 2 ^ q)
  refine ⟨c₁, sparse_c1_def_pos hβ0 hβ1, ?_⟩
  intro n p hn hp S hS hp_cond
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · have hn_eq : n = 1 := hn1.symm; subst hn_eq
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with hp1 | hp2
    · have hp_eq : p = 1 := hp1.symm; subst hp_eq
      simp only [Nat.cast_one]
      refine (sparse_one_one_prob hS).trans (measureReal_mono ?_)
      intro X hX hStar ξ hHat hhHat
      set M : ℝ := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
      have hM1 : 1 ≤ M := le_max_left _ _
      set z : ℝ := ((CFC.sqrt S)⁻¹.toEuclideanLin (X 0)) 0
      set b : ℝ := ((CFC.sqrt S).toEuclideanLin (hHat - hStar)) 0
      have hz_sq : (1 / 4 : ℝ) ≤ z ^ 2 := by
        have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hX 2
        rw [sq_abs] at h1; linarith
      have hzb : z * b = ξ 0 := by
        rw [← sparse_one_one_inner_eq hS (X 0) (hHat - hStar), inner_sub_right,
          ((isMinNormInterpolator_iff ..).mp hhHat).1 0]; ring
      have hb_sq : b ^ 2 ≤ 4 * (ξ 0) ^ 2 := by
        have hsq : z ^ 2 * b ^ 2 = (ξ 0) ^ 2 := by rw [← mul_pow, hzb]
        nlinarith [sq_nonneg b]
      have hxi_bound : ‖(CFC.sqrt S).toEuclideanLin (hHat - hStar)‖ ^ 2 ≤
          53747712 * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * 1)) := by
        rw [sparse_one_one_norm_sq, lp2_norm_sq_fin1]
        have hβ_le : (ξ 0) ^ 2 ≤ (ξ 0) ^ 2 / (β * 1) := by
          rw [mul_one, le_div_iff₀ hβ0]; nlinarith [sq_nonneg (ξ 0)]
        have hM_le := le_mul_of_one_le_left (show 0 ≤ (ξ 0) ^ 2 / (β * 1) by positivity) hM1
        nlinarith
      refine ⟨?_, fun _ _ _ _ ↦ hxi_bound⟩
      rw [div_one, div_one, Real.log_one, mul_zero, add_zero]; exact hxi_bound
    · exact (one_sub_p_exp_le_zero_of_lt (by omega) hp2).trans measureReal_nonneg
  · obtain ⟨hp_l53, h384_le, hexp1_le, h2γp, hp2⟩ := sparse_c1_implies hβ0 hβ1 hn2 hp_cond
    by_cases hn_lt : n < 2000
    · exact (one_sub_p_exp_le_zero_of_lt hn_lt hp2).trans measureReal_nonneg
    · push Not at hn_lt
      let κ : ℝ := 1 / Real.sqrt 3
      let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
      let γ : ℝ := κ * δ / 32
      let μ := multivariateGaussian 0 S
      let N := l1Seminorm p
      have hδ_eq : δ = 4 / 27 := by
        dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
      have hγ_eq : γ = 1 / (216 * Real.sqrt 3) := by dsimp [γ]; rw [hδ_eq]; dsimp [κ]; ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlog_pos : 0 < Real.log ((p : ℝ) / (n : ℝ)) := lt_of_lt_of_le zero_lt_one
        (by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp1_le)
      have hr_le : localRadFixedPoint N μ n γ ≤ 2592 * Real.sqrt (maxDiag hp S) *
          Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by
        rw [hγ_eq]; exact sparse_rStar_le_explicit hn hp hS h384_le hexp1_le
      have hsub_ne_set : (subdiffLowerSet N μ (localRadFixedPoint N μ n γ)).Nonempty := by
        rw [hγ_eq]; exact (subdiffLowerSet_l1_nonempty_and_pos hn hp hS (by positivity) h2γp).2
      have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x :=
        ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact l1Seminorm_coercive x⟩
      refine (sparse_joint_event_prob hn_lt hp2 hS hβ0 hβ1 hp_l53).trans (measureReal_mono ?_)
      rintro X ⟨hX1, hX2⟩ hStar ξ hHat hhHat
      dsimp only
      set M : ℝ := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM_nn : 0 ≤ M := by linarith
      obtain ⟨νHat, hνHat, hν_le⟩ :=
        noiseInterpolator_l1_bound_of_dualInf hn hp hS hβ0 hlog_pos hX2 ξ
      have hrν_sq := sparse_hrν_sq_bound hn hp hS hβ0 (localRadFixedPoint_nonneg _ _ _ _)
        hlog_pos hr_le hν_le
      have hsb_const_sq : (Real.sqrt 8 / (κ * Real.sqrt δ)) ^ 2 = 162 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
          Real.sq_sqrt hδ_pos.le, hδ_eq]
        dsimp [κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hxi_M : ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) ≤
          M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ))) :=
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)).trans
          (le_mul_of_one_le_left (by positivity) hM1)
      have hsb_term_sq : (Real.sqrt 8 / (κ * Real.sqrt δ) *
          (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 ≤
          162 * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ))) := by
        rw [mul_pow, hsb_const_sq, div_pow, Real.sq_sqrt hn_pos.le]; linarith only [hxi_M]
      have hpos_xi : 0 ≤ M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ))) := by positivity
      obtain ⟨hp1, hp2_ev⟩ := minNormInterpolator_error_bound_of_smallBall_event hn (by positivity)
        hδ_pos hcoerc hX1 hStar ξ hHat νHat hhHat hνHat
      refine ⟨?_, ?_⟩
      · rw [predNorm_multivariateGaussian_zero] at hp1
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hp1 2
        have hr_star_sq := sparse_hr_star_sq_bound hn hp hS (localRadFixedPoint_nonneg _ _ _ _)
          hlog_pos hr_le hStar
        have hbranch2 : (localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2 ≤
            2 * (2 * (localRadFixedPoint N μ n γ * N hStar)) ^ 2 +
              2 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by
          rw [show localRadFixedPoint N μ n γ * (2 * N hStar + N νHat) =
              2 * (localRadFixedPoint N μ n γ * N hStar) +
                localRadFixedPoint N μ n γ * N νHat by ring]
          exact add_sq_le_two_mul_sq_sparse
        have hpos_star : 0 ≤ M * (maxDiag hp S * N hStar ^ 2 *
            (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) :=
          mul_nonneg hM_nn (mul_nonneg (mul_nonneg (maxDiag_pos hp hS).le (sq_nonneg _))
            (div_nonneg hlog_pos.le hn_pos.le))
        refine hpow.trans (max_sq_le_max_sq_sparse.trans ?_)
        rw [mul_add]; exact max_le (by linarith only [hsb_term_sq, hpos_xi, hpos_star])
          (by linarith only [hbranch2, hr_star_sq, hrν_sq, hpos_xi, hpos_star])
      · intro s ψ hs hψ hRE hsd
        have hp2' := hp2_ev (ζ := 1 / 2) (by norm_num)
          (normSubdiff_nonempty_of_continuous (continuous_l1Seminorm p) hStar)
          (l1_subdiffLower_ge_half hψ hRE hs hsub_ne_set (sparse_h2sr_bound hp hS hψ hr_le hsd))
        rw [predNorm_multivariateGaussian_zero] at hp2'
        refine (pow_le_pow_left₀ (norm_nonneg _) hp2' 2).trans (max_sq_le_max_sq_sparse.trans ?_)
        rw [show (localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2 =
            4 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 by ring]
        exact max_le (by linarith only [hsb_term_sq, hpos_xi]) (by linarith only [hrν_sq, hpos_xi])

private lemma sparse_rerm_one_one_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef)
    {X : Fin 1 → EuclideanSpace ℝ (Fin 1)}
    (hX : 1 / 2 ≤ |((CFC.sqrt S)⁻¹.toEuclideanLin (X 0)) 0|)
    (lam : ℝ) (hStar : EuclideanSpace ℝ (Fin 1)) (ξ : Fin 1 → ℝ)
    (hLam : EuclideanSpace ℝ (Fin 1)) (hlam : 0 < lam)
    (hRERM : IsRERM (l1Seminorm 1) X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam) :
    let M := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag Nat.one_pos S)
    ‖(CFC.sqrt S).toEuclideanLin (hLam - hStar)‖ ^ 2 ≤
      53747712 * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * 1) +
        maxDiag Nat.one_pos S * l1Seminorm 1 hStar ^ 2 * (Real.log (1 / 1) / 1) +
        lam * l1Seminorm 1 hStar) ∧
    ∀ {s : ℕ} {ψ : ℝ},
      (suppFinset hStar).card ≤ s → 0 < ψ →
      HasRestrictedEigenvalue S (suppFinset hStar) ψ →
      ‖(CFC.sqrt S).toEuclideanLin (hLam - hStar)‖ ^ 2 ≤
        53747712 * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * 1) + (s : ℝ) * lam ^ 2 / ψ ^ 2) := by
  set M : ℝ := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag Nat.one_pos S)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by linarith
  set z : ℝ := ((CFC.sqrt S)⁻¹.toEuclideanLin (X 0)) 0
  set b : ℝ := ((CFC.sqrt S).toEuclideanLin (hLam - hStar)) 0
  have hz_sq : (1 / 4 : ℝ) ≤ z ^ 2 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hX 2
    rw [sq_abs] at h1; linarith
  have hemp := rerm_empirical_sq_le hRERM
  rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
    sparse_one_one_inner_eq hS (X 0) (hLam - hStar), lp2_norm_sq_fin1] at hemp
  simp only [Nat.cast_one, mul_one] at hemp
  have hzb_sq : z ^ 2 * b ^ 2 ≤ 4 * (ξ 0) ^ 2 +
      4 * lam * (l1Seminorm 1 hStar - l1Seminorm 1 hLam) := by rwa [mul_pow] at hemp
  have hxi_M : (ξ 0) ^ 2 ≤ M * ((ξ 0) ^ 2 / (β * 1)) := by
    have hβ_le : (ξ 0) ^ 2 ≤ (ξ 0) ^ 2 / (β * 1) := by
      rw [mul_one, le_div_iff₀ hβ0]; nlinarith [sq_nonneg (ξ 0)]
    exact hβ_le.trans (le_mul_of_one_le_left (by positivity) hM1)
  have hpos_xi : 0 ≤ M * ((ξ 0) ^ 2 / (β * 1)) := by positivity
  refine ⟨?_, ?_⟩
  · have hdiff_le : l1Seminorm 1 hStar - l1Seminorm 1 hLam ≤ l1Seminorm 1 hStar := by
      linarith [apply_nonneg (l1Seminorm 1) hLam]
    have hb_sq : b ^ 2 ≤ 16 * (ξ 0) ^ 2 + 16 * (lam * l1Seminorm 1 hStar) := by
      have : z ^ 2 * b ^ 2 ≤ 4 * (ξ 0) ^ 2 + 4 * (lam * l1Seminorm 1 hStar) := by nlinarith
      nlinarith [sq_nonneg b]
    rw [sparse_one_one_norm_sq, lp2_norm_sq_fin1, div_one, div_one, Real.log_one, mul_zero,
      add_zero, mul_add]
    have hlam_M : lam * l1Seminorm 1 hStar ≤ M * (lam * l1Seminorm 1 hStar) :=
      le_mul_of_one_le_left (mul_nonneg hlam.le (apply_nonneg _ _)) hM1
    have hpos_lam : 0 ≤ M * (lam * l1Seminorm 1 hStar) :=
      mul_nonneg hM_nn (mul_nonneg hlam.le (apply_nonneg _ _))
    linarith only [hb_sq, hxi_M, hlam_M, hpos_xi, hpos_lam]
  · intro s ψ hs hψ hRE
    rw [sparse_one_one_norm_sq, lp2_norm_sq_fin1, mul_add]
    have hpos_sl : 0 ≤ M * ((s : ℝ) * lam ^ 2 / ψ ^ 2) := by positivity
    by_cases h0 : hStar 0 = 0
    · have hl1_0 : l1Seminorm 1 hStar = 0 := by
        rw [l1Seminorm_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
          h0, abs_zero]
      have h1 : z ^ 2 * b ^ 2 ≤ 4 * (ξ 0) ^ 2 := by nlinarith [apply_nonneg (l1Seminorm 1) hLam]
      have hb_sq : b ^ 2 ≤ 16 * (ξ 0) ^ 2 := by nlinarith [sq_nonneg b]
      linarith only [hb_sq, hxi_M, hpos_xi, hpos_sl]
    · have hsupp_univ : suppFinset hStar = Finset.univ := by
        ext j; fin_cases j; simp [mem_suppFinset_iff, h0]
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast (show 1 ≤ (suppFinset hStar).card by rw [hsupp_univ]; simp).trans hs
      have hcone_1 : l1Seminorm 1 (coordProj (suppFinset hStar)ᶜ (hLam - hStar)) ≤
          3 * l1Seminorm 1 (coordProj (suppFinset hStar) (hLam - hStar)) := by
        rw [l1Seminorm_coordProj_eq, hsupp_univ, Finset.compl_univ, Finset.sum_empty]
        exact mul_nonneg (by norm_num) (apply_nonneg _ _)
      have hre_1 := (hasRestrictedEigenvalue_iff ..).mp hRE (hLam - hStar) hcone_1
      have hproj_norm : ‖coordProj (suppFinset hStar) (hLam - hStar)‖ = |hLam 0 - hStar 0| := by
        rw [← Real.sqrt_sq (norm_nonneg _), sparse_one_one_norm_sq, coordProj_apply, hsupp_univ]
        simp [Real.sqrt_sq_eq_abs]
      have hsqrt_norm : ‖(CFC.sqrt S).toEuclideanLin (hLam - hStar)‖ = |b| := by
        rw [← Real.sqrt_sq (norm_nonneg _), sparse_one_one_norm_sq, Real.sqrt_sq_eq_abs]
      rw [hproj_norm, hsqrt_norm] at hre_1
      have hdiff_le : l1Seminorm 1 hStar - l1Seminorm 1 hLam ≤ |b| / ψ := by
        rw [show l1Seminorm 1 hStar - l1Seminorm 1 hLam = |hStar 0| - |hLam 0| by
          simp [l1Seminorm_apply, Finset.univ_unique, Fin.default_eq_zero]]
        have habs_diff : |hStar 0| - |hLam 0| ≤ |hLam 0 - hStar 0| := by
          have := abs_sub_abs_le_abs_sub (hStar 0) (hLam 0); rwa [abs_sub_comm] at this
        exact habs_diff.trans ((le_div_iff₀' hψ).mpr hre_1)
      have hcross : 4 * lam * (|b| / ψ) ≤ (z ^ 2 / 2) * b ^ 2 + 8 * lam ^ 2 / (ψ ^ 2 * z ^ 2) := by
        have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_sq; linarith
        have hdiv := div_nonneg (sq_nonneg (z ^ 2 * |b| * ψ - 4 * lam))
          (show 0 ≤ 2 * (ψ ^ 2 * z ^ 2) by positivity)
        have heq : (z ^ 2 * |b| * ψ - 4 * lam) ^ 2 / (2 * (ψ ^ 2 * z ^ 2)) =
            (z ^ 2 / 2) * b ^ 2 + 8 * lam ^ 2 / (ψ ^ 2 * z ^ 2) - 4 * lam * (|b| / ψ) := by
          field_simp [hψ.ne', hz_ne]; rw [show b ^ 2 = |b| ^ 2 from (sq_abs b).symm]; ring
        linarith
      have hz_b : (z ^ 2 / 2) * b ^ 2 ≤ 4 * (ξ 0) ^ 2 + 32 * (lam ^ 2 / ψ ^ 2) := by
        have hinv_z : 8 * lam ^ 2 / (ψ ^ 2 * z ^ 2) ≤ 32 * (lam ^ 2 / ψ ^ 2) := by
          have h1 : (1 / 4 : ℝ) * ψ ^ 2 ≤ ψ ^ 2 * z ^ 2 := by nlinarith [sq_pos_of_pos hψ]
          calc 8 * lam ^ 2 / (ψ ^ 2 * z ^ 2)
              ≤ 8 * lam ^ 2 / ((1 / 4 : ℝ) * ψ ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h1
            _ = 32 * (lam ^ 2 / ψ ^ 2) := by ring
        have hstep1 : z ^ 2 * b ^ 2 ≤ 4 * (ξ 0) ^ 2 + 4 * lam * (|b| / ψ) := by
          linarith [mul_le_mul_of_nonneg_left hdiff_le (show 0 ≤ 4 * lam by positivity)]
        linarith
      have hb_sq : b ^ 2 ≤ 32 * (ξ 0) ^ 2 + 256 * ((s : ℝ) * lam ^ 2 / ψ ^ 2) := by
        have hs_mul : lam ^ 2 / ψ ^ 2 ≤ (s : ℝ) * lam ^ 2 / ψ ^ 2 := by
          rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) hs_ge1
        nlinarith [sq_nonneg b]
      have hsl_M : (s : ℝ) * lam ^ 2 / ψ ^ 2 ≤ M * ((s : ℝ) * lam ^ 2 / ψ ^ 2) :=
        le_mul_of_one_le_left (by positivity) hM1
      linarith only [hb_sq, hxi_M, hsl_M, hpos_xi, hpos_sl]

/-- **Theorem 3.2** (`L1Interpolation.tex`, `Theorem \ref{erm lasso}`, repaired with diagonal
scaling `maxDiag hp S` on the `‖h*‖₁² log(p/n) / n` term): non-asymptotic prediction error bounds
for the regularized $\ell_1$ empirical risk minimizer (Lasso, `lam > 0`) under `N(0, S)` Gaussian
design, both without sparsity and in the `s`-sparse restricted-eigenvalue regime. -/
theorem sparseRegression_rerm_error_bound :
    ∃ C > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ {β : ℝ}, 0 < β → β < 1 →
        ∃ c₁ > (0 : ℝ),
          ∀ {n p : ℕ}, 0 < n → ∀ (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ},
            S.PosDef →
            c₁ * (n : ℝ) * Real.log (n : ℝ) ^ (1 / (1 - β)) ≤ (p : ℝ) →
            1 - (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) ≤
              (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
                {X : Fin n → EuclideanSpace ℝ (Fin p) |
                  ∀ (lam : ℝ) (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
                    (hLam : EuclideanSpace ℝ (Fin p)),
                    0 < lam →
                    IsRERM (l1Seminorm p) X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam →
                    let M := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
                    ‖(CFC.sqrt S).toEuclideanLin (hLam - hStar)‖ ^ 2 ≤
                      C * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)) +
                        maxDiag hp S * l1Seminorm p hStar ^ 2 *
                          (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) +
                        lam * l1Seminorm p hStar) ∧
                    ∀ {s : ℕ} {ψ : ℝ},
                      (suppFinset hStar).card ≤ s →
                      0 < ψ →
                      HasRestrictedEigenvalue S (suppFinset hStar) ψ →
                      maxDiag hp S * (s : ℝ) * Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ) ≤
                        c₃ * ψ ^ 2 →
                      ‖(CFC.sqrt S).toEuclideanLin (hLam - hStar)‖ ^ 2 ≤
                        C * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)) +
                          (s : ℝ) * lam ^ 2 / ψ ^ 2)} := by
  refine ⟨53747712, by norm_num, 1 / 4000, by norm_num, 1 / 107495424, by norm_num, ?_⟩
  intro β hβ0 hβ1
  let γ₀ : ℝ := 1 / (216 * Real.sqrt 3)
  let q : ℝ := 1 / (1 - β)
  let c₁ : ℝ := max (((2 * Real.log (72 / β) + 1) * Real.sqrt (2 * Real.pi)) ^ q)
    (max (Real.exp (1 / β)) ((384 * Real.exp 1) / γ₀ ^ 2) * 2 ^ q)
  refine ⟨c₁, sparse_c1_def_pos hβ0 hβ1, ?_⟩
  intro n p hn hp S hS hp_cond
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · have hn_eq : n = 1 := hn1.symm; subst hn_eq
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with hp1 | hp2
    · have hp_eq : p = 1 := hp1.symm; subst hp_eq
      simp only [Nat.cast_one]
      refine (sparse_one_one_prob hS).trans (measureReal_mono ?_)
      intro X hX lam hStar ξ hLam hlam hRERM
      obtain ⟨h1, h2⟩ := sparse_rerm_one_one_bound hβ0 hβ1 hS hX lam hStar ξ hLam hlam hRERM
      exact ⟨h1, fun hs hψ hRE _ ↦ h2 hs hψ hRE⟩
    · exact (one_sub_p_exp_le_zero_of_lt (by omega) hp2).trans measureReal_nonneg
  · obtain ⟨hp_l53, h384_le, hexp1_le, h2γp, hp2⟩ := sparse_c1_implies hβ0 hβ1 hn2 hp_cond
    by_cases hn_lt : n < 2000
    · exact (one_sub_p_exp_le_zero_of_lt hn_lt hp2).trans measureReal_nonneg
    · push Not at hn_lt
      let κ : ℝ := 1 / Real.sqrt 3
      let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
      let γ : ℝ := κ * δ / 32
      let μ := multivariateGaussian 0 S
      let N := l1Seminorm p
      have hδ_eq : δ = 4 / 27 := by
        dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
      have hγ_eq : γ = 1 / (216 * Real.sqrt 3) := by dsimp [γ]; rw [hδ_eq]; dsimp [κ]; ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlog_pos : 0 < Real.log ((p : ℝ) / (n : ℝ)) := lt_of_lt_of_le zero_lt_one
        (by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp1_le)
      have hr_le : localRadFixedPoint N μ n γ ≤ 2592 * Real.sqrt (maxDiag hp S) *
          Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by
        rw [hγ_eq]; exact sparse_rStar_le_explicit hn hp hS h384_le hexp1_le
      obtain ⟨hr_pos, hsub_ne_set⟩ : 0 < localRadFixedPoint N μ n γ ∧
          (subdiffLowerSet N μ (localRadFixedPoint N μ n γ)).Nonempty := by
        rw [hγ_eq]; exact subdiffLowerSet_l1_nonempty_and_pos hn hp hS (by positivity) h2γp
      have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x :=
        ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact l1Seminorm_coercive x⟩
      refine (sparse_joint_event_prob hn_lt hp2 hS hβ0 hβ1 hp_l53).trans (measureReal_mono ?_)
      rintro X ⟨hX1, hX2⟩ lam hStar ξ hLam hlam hRERM
      dsimp only
      set M : ℝ := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM_nn : 0 ≤ M := by linarith
      obtain ⟨νHat, hνHat, hν_le⟩ :=
        noiseInterpolator_l1_bound_of_dualInf hn hp hS hβ0 hlog_pos hX2 ξ
      have hrν_sq := sparse_hrν_sq_bound hn hp hS hβ0 hr_pos.le hlog_pos hr_le hν_le
      have hδκ_val : δ * κ ^ 2 = 4 / 81 := by
        rw [hδ_eq]; dsimp [κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h2sqrt8_sq : (2 * Real.sqrt 8 / (Real.sqrt δ * κ)) ^ 2 = 648 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
          Real.sq_sqrt hδ_pos.le, hδκ_val]; norm_num
      have h4sqrt8_sq : (4 * Real.sqrt 8 / (Real.sqrt δ * κ)) ^ 2 = 2592 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
          Real.sq_sqrt hδ_pos.le, hδκ_val]; norm_num
      have h32_val : 32 / (δ * κ ^ 2) = 648 := by rw [hδκ_val]; norm_num
      have hxi_M : ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) ≤
          M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ))) :=
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)).trans
          (le_mul_of_one_le_left (by positivity) hM1)
      have hpos_xi : 0 ≤ M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ))) := by positivity
      obtain ⟨hp1, hp2_ev⟩ := rerm_error_bound_of_smallBall_event hn (by positivity) hδ_pos
        hcoerc hX1 hlam hStar ξ hLam νHat hRERM hνHat
      refine ⟨?_, ?_⟩
      · rw [predNorm_multivariateGaussian_zero] at hp1
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hp1 2
        have hlam_M : lam * N hStar ≤ M * (lam * N hStar) :=
          le_mul_of_one_le_left (mul_nonneg hlam.le (apply_nonneg N hStar)) hM1
        have hbranch1 : (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
            (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar))) ^ 2 ≤
            1296 * (M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)))) +
              1296 * (M * (lam * N hStar)) := by
          rw [mul_pow, h2sqrt8_sq]
          have hadd : (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)) ^ 2 ≤
              2 * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) ^ 2 +
                2 * (Real.sqrt (lam * N hStar)) ^ 2 := add_sq_le_two_mul_sq_sparse
          rw [div_pow, Real.sq_sqrt hn_pos.le,
            Real.sq_sqrt (mul_nonneg hlam.le (apply_nonneg N hStar))] at hadd
          linarith only [hadd, hxi_M, hlam_M]
        have hr_star_sq := sparse_hr_star_sq_bound hn hp hS hr_pos.le hlog_pos hr_le hStar
        have hbranch2 : (localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2 ≤
            2 * (2 * (localRadFixedPoint N μ n γ * N hStar)) ^ 2 +
              2 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by
          rw [show localRadFixedPoint N μ n γ * (2 * N hStar + N νHat) =
              2 * (localRadFixedPoint N μ n γ * N hStar) +
                localRadFixedPoint N μ n γ * N νHat by ring]
          exact add_sq_le_two_mul_sq_sparse
        have hpos_star : 0 ≤ M * (maxDiag hp S * N hStar ^ 2 *
            (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) :=
          mul_nonneg hM_nn (mul_nonneg (mul_nonneg (maxDiag_pos hp hS).le (sq_nonneg _))
            (div_nonneg hlog_pos.le hn_pos.le))
        have hpos_lam : 0 ≤ M * (lam * N hStar) :=
          mul_nonneg hM_nn (mul_nonneg hlam.le (apply_nonneg N hStar))
        refine hpow.trans (max_sq_le_max_sq_sparse.trans ?_)
        rw [mul_add, mul_add]
        exact max_le (by linarith only [hbranch1, hpos_xi, hpos_star, hpos_lam])
          (by linarith only [hbranch2, hr_star_sq, hrν_sq, hpos_xi, hpos_star, hpos_lam])
      · intro s ψ hs hψ hRE hsd
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · have hsupp_empty : suppFinset hStar = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
          have hstar0 : N hStar = 0 := by
            rw [l1Seminorm_apply]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hj : hStar j = 0 := by
              by_contra hne
              have : j ∈ suppFinset hStar := (mem_suppFinset_iff hStar j).mpr hne
              rw [hsupp_empty] at this; exact Finset.notMem_empty j this
            simp [hj]
          rw [predNorm_multivariateGaussian_zero] at hp1
          rw [hstar0, mul_zero, Real.sqrt_zero, add_zero, mul_zero, zero_add] at hp1
          have hbranch1 : (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 ≤
              648 * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ))) := by
            rw [mul_pow, h2sqrt8_sq, div_pow, Real.sq_sqrt hn_pos.le]; linarith only [hxi_M]
          simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
          exact (pow_le_pow_left₀ (norm_nonneg _) hp1 2).trans (max_sq_le_max_sq_sparse.trans
            (max_le (by linarith only [hbranch1, hpos_xi]) (by linarith only [hrν_sq, hpos_xi])))
        · have hp2' := hp2_ev (ζ := 1 / 2)
            (ζBar := Real.sqrt s * localRadFixedPoint N μ n γ / ψ) hr_pos (by norm_num)
            (by positivity) (normSubdiff_nonempty_of_continuous (continuous_l1Seminorm p) hStar)
            (l1_subdiffLower_ge_half hψ hRE hs hsub_ne_set (sparse_h2sr_bound hp hS hψ hr_le hsd))
            (l1_subdiffUpper_le hr_pos.le hψ hRE hs)
          rw [predNorm_multivariateGaussian_zero] at hp2'
          rw [show lam * (Real.sqrt s * localRadFixedPoint N μ n γ / ψ) /
                localRadFixedPoint N μ n γ = Real.sqrt s * lam / ψ by
              field_simp [hr_pos.ne', hψ.ne'], h32_val] at hp2'
          have hsl_M : (s : ℝ) * lam ^ 2 / ψ ^ 2 ≤ M * ((s : ℝ) * lam ^ 2 / ψ ^ 2) :=
            le_mul_of_one_le_left (by positivity) hM1
          have hbranch1 : (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) + 648 * (Real.sqrt s * lam / ψ)) ^ 2 ≤
              5184 * (M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)))) +
                839808 * (M * ((s : ℝ) * lam ^ 2 / ψ ^ 2)) := by
            have hadd := add_sq_le_two_mul_sq_sparse
              (a := 4 * Real.sqrt 8 / (Real.sqrt δ * κ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
              (b := 648 * (Real.sqrt s * lam / ψ))
            have ht1 : (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 ≤
                2592 * (M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)))) := by
              rw [mul_pow, h4sqrt8_sq, div_pow, Real.sq_sqrt hn_pos.le]; linarith only [hxi_M]
            have ht2 : (648 * (Real.sqrt s * lam / ψ)) ^ 2 =
                419904 * ((s : ℝ) * lam ^ 2 / ψ ^ 2) := by
              rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]; ring
            linarith only [hadd, ht1, ht2, hsl_M]
          have hpos_sl : 0 ≤ M * ((s : ℝ) * lam ^ 2 / ψ ^ 2) := by positivity
          refine (pow_le_pow_left₀ (norm_nonneg _) hp2' 2).trans (max_sq_le_max_sq_sparse.trans ?_)
          rw [show (localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2 =
              4 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 by ring, mul_add]
          exact max_le (by linarith only [hbranch1, hpos_xi, hpos_sl])
            (by linarith only [hrν_sq, hpos_xi, hpos_sl])

private lemma sparse_maxDiag_le_one_setup {β c₁ : ℝ} (hβ1 : β < 1) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (hp_cond : max c₁ (2 ^ (1 / (1 - β))) * (n : ℝ) * Real.log (n : ℝ) ^ (1 / (1 - β)) ≤ (p : ℝ)) :
    c₁ * (n : ℝ) * Real.log (n : ℝ) ^ (1 / (1 - β)) ≤ (p : ℝ) ∧
      0 ≤ Real.log ((p : ℝ) / (n : ℝ)) := by
  set q : ℝ := 1 / (1 - β)
  have hq_pos : 0 < q := div_pos zero_lt_one (sub_pos.mpr hβ1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hpow_nn : 0 ≤ Real.log (n : ℝ) ^ q := Real.rpow_nonneg hlog_nn q
  have hcond1 : c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q ≤ (p : ℝ) :=
    (by gcongr; exact le_max_left _ _ : c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q ≤
      max c₁ (2 ^ q) * (n : ℝ) * Real.log (n : ℝ) ^ q).trans hp_cond
  have hnp : (n : ℝ) ≤ (p : ℝ) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
    · rw [← hn1]; exact_mod_cast hp
    · have hpow_ge : (1 / 2 : ℝ) ^ q ≤ Real.log (n : ℝ) ^ q :=
        Real.rpow_le_rpow (by norm_num)
          (log_two_ge_half_sparse.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2)))
          hq_pos.le
      have hcancel : (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      calc (n : ℝ) = 2 ^ q * (n : ℝ) * (1 / 2 : ℝ) ^ q := by
            rw [mul_right_comm, hcancel, one_mul]
        _ ≤ max c₁ (2 ^ q) * (n : ℝ) * Real.log (n : ℝ) ^ q := by gcongr; exact le_max_right _ _
        _ ≤ (p : ℝ) := hp_cond
  exact ⟨hcond1, Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hn)).mpr hnp)⟩

/-- Corollary of Theorem 3.1 recovering the literal unscaled display of `L1Interpolation.tex`
(line 463) under the diagonal normalization `maxDiag hp S ≤ 1`. -/
theorem sparseRegression_interpolator_error_bound_of_maxDiag_le_one :
    ∃ C > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ {β : ℝ}, 0 < β → β < 1 →
        ∃ c₁ > (0 : ℝ),
          ∀ {n p : ℕ}, 0 < n → ∀ (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ},
            S.PosDef →
            maxDiag hp S ≤ 1 →
            c₁ * (n : ℝ) * Real.log (n : ℝ) ^ (1 / (1 - β)) ≤ (p : ℝ) →
            1 - (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) ≤
              (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
                {X : Fin n → EuclideanSpace ℝ (Fin p) |
                  ∀ (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
                    (hHat : EuclideanSpace ℝ (Fin p)),
                    IsMinNormInterpolator (l1Seminorm p) X
                      (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
                    let M := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
                    ‖(CFC.sqrt S).toEuclideanLin (hHat - hStar)‖ ^ 2 ≤
                      C * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)) +
                        l1Seminorm p hStar ^ 2 *
                          (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))) ∧
                    ∀ {s : ℕ} {ψ : ℝ},
                      (suppFinset hStar).card ≤ s →
                      0 < ψ →
                      HasRestrictedEigenvalue S (suppFinset hStar) ψ →
                      maxDiag hp S * (s : ℝ) * Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ) ≤
                        c₃ * ψ ^ 2 →
                      ‖(CFC.sqrt S).toEuclideanLin (hHat - hStar)‖ ^ 2 ≤
                        C * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)))} := by
  obtain ⟨C, hC, c₂, hc₂, c₃, hc₃, hmain⟩ := sparseRegression_interpolator_error_bound
  refine ⟨C, hC, c₂, hc₂, c₃, hc₃, fun {β} hβ0 hβ1 ↦ ?_⟩
  obtain ⟨c₁, hc₁, hβ⟩ := hmain hβ0 hβ1
  refine ⟨max c₁ (2 ^ (1 / (1 - β))), lt_of_lt_of_le hc₁ (le_max_left _ _),
    fun {n p} hn hp S hS hdiag hp_cond ↦ ?_⟩
  obtain ⟨hcond1, hlog_nn⟩ := sparse_maxDiag_le_one_setup hβ1 hn hp hp_cond
  refine (hβ hn hp hS hcond1).trans (measureReal_mono ?_)
  intro X hX hStar ξ hHat hhHat
  obtain ⟨h1, h2⟩ := hX hStar ξ hHat hhHat
  refine ⟨?_, h2⟩
  have hnn : 0 ≤ l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by positivity
  have hterm : maxDiag hp S * l1Seminorm p hStar ^ 2 *
      (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) ≤
      l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by nlinarith
  have hM_nn : 0 ≤ C * max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S) := by positivity
  exact h1.trans (by gcongr)

/-- Corollary of Theorem 3.2 recovering the literal unscaled display of `L1Interpolation.tex`
(line 489) under the diagonal normalization `maxDiag hp S ≤ 1`. -/
theorem sparseRegression_rerm_error_bound_of_maxDiag_le_one :
    ∃ C > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ {β : ℝ}, 0 < β → β < 1 →
        ∃ c₁ > (0 : ℝ),
          ∀ {n p : ℕ}, 0 < n → ∀ (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ},
            S.PosDef →
            maxDiag hp S ≤ 1 →
            c₁ * (n : ℝ) * Real.log (n : ℝ) ^ (1 / (1 - β)) ≤ (p : ℝ) →
            1 - (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) ≤
              (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
                {X : Fin n → EuclideanSpace ℝ (Fin p) |
                  ∀ (lam : ℝ) (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
                    (hLam : EuclideanSpace ℝ (Fin p)),
                    0 < lam →
                    IsRERM (l1Seminorm p) X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam →
                    let M := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
                    ‖(CFC.sqrt S).toEuclideanLin (hLam - hStar)‖ ^ 2 ≤
                      C * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)) +
                        l1Seminorm p hStar ^ 2 *
                          (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) +
                        lam * l1Seminorm p hStar) ∧
                    ∀ {s : ℕ} {ψ : ℝ},
                      (suppFinset hStar).card ≤ s →
                      0 < ψ →
                      HasRestrictedEigenvalue S (suppFinset hStar) ψ →
                      maxDiag hp S * (s : ℝ) * Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ) ≤
                        c₃ * ψ ^ 2 →
                      ‖(CFC.sqrt S).toEuclideanLin (hLam - hStar)‖ ^ 2 ≤
                        C * M * (‖WithLp.toLp 2 ξ‖ ^ 2 / (β * (n : ℝ)) +
                          (s : ℝ) * lam ^ 2 / ψ ^ 2)} := by
  obtain ⟨C, hC, c₂, hc₂, c₃, hc₃, hmain⟩ := sparseRegression_rerm_error_bound
  refine ⟨C, hC, c₂, hc₂, c₃, hc₃, fun {β} hβ0 hβ1 ↦ ?_⟩
  obtain ⟨c₁, hc₁, hβ⟩ := hmain hβ0 hβ1
  refine ⟨max c₁ (2 ^ (1 / (1 - β))), lt_of_lt_of_le hc₁ (le_max_left _ _),
    fun {n p} hn hp S hS hdiag hp_cond ↦ ?_⟩
  obtain ⟨hcond1, hlog_nn⟩ := sparse_maxDiag_le_one_setup hβ1 hn hp hp_cond
  refine (hβ hn hp hS hcond1).trans (measureReal_mono ?_)
  intro X hX lam hStar ξ hLam hlam hRERM
  obtain ⟨h1, h2⟩ := hX lam hStar ξ hLam hlam hRERM
  refine ⟨?_, h2⟩
  have hnn : 0 ≤ l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by positivity
  have hterm : maxDiag hp S * l1Seminorm p hStar ^ 2 *
      (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) ≤
      l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by nlinarith
  have hM_nn : 0 ≤ C * max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S) := by positivity
  exact h1.trans (by gcongr)

end SparseRegressionTheorems

/-! ### 3. Counterexample to the Unscaled Non-Sparse Displays of Theorems 3.1 and 3.2 -/
section UnscaledCounterexamples

private lemma cfcSqrt_smul_one {p : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    CFC.sqrt ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) =
      σ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.one.smul (sq_nonneg σ)).nonneg
    (Matrix.PosSemidef.one.smul hσ.le).nonneg]
  simp [smul_smul, sq]

private lemma cfcSqrt_inv_smul_one {p : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (CFC.sqrt ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)))⁻¹ =
      σ⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [cfcSqrt_smul_one hσ]
  exact Matrix.inv_eq_right_inv (by simp [smul_smul, inv_mul_cancel₀ hσ.ne'])

private lemma invSqrtL1OpNorm_smul_one {p : ℕ} (hp : 0 < p) {σ : ℝ} (hσ : 0 < σ) :
    invSqrtL1OpNorm ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) = σ⁻¹ := by
  rw [invSqrtL1OpNorm_eq_max_col hp, cfcSqrt_inv_smul_one hσ]
  have hcol : ∀ j : Fin p, l1Seminorm p
      ((σ⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (EuclideanSpace.single j 1)) =
      σ⁻¹ := fun j ↦ by
    have heq : (σ⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (EuclideanSpace.single j 1) =
        EuclideanSpace.single j σ⁻¹ := by
      ext k; simp [Matrix.toEuclideanLin, EuclideanSpace.single]
    rw [heq, l1Seminorm_single, abs_of_pos (inv_pos.mpr hσ)]
  simp_rw [hcol]; exact Finset.sup'_const _ _

private lemma maxDiag_smul_one {p : ℕ} (hp : 0 < p) {σ : ℝ} :
    maxDiag hp ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) = σ ^ 2 := by
  rw [maxDiag_def]; simp_rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact Finset.sup'_const _ _

private lemma stdGaussian_proper_submodule_eq_zero {p : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (hW : W ≠ ⊤) :
    stdGaussian (EuclideanSpace ℝ (Fin p)) (W : Set (EuclideanSpace ℝ (Fin p))) = 0 := by
  have : W.HasOrthogonalProjection := inferInstance
  obtain ⟨y, hy⟩ := SetLike.exists_notMem_of_ne_top W hW
  obtain ⟨w, hw, hyw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := W) y
  let v : EuclideanSpace ℝ (Fin p) := y - w
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun h ↦ hy (h ▸ hw)
  let u : EuclideanSpace ℝ (Fin p) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hv_ne).ne']
  have hu_orth : ∀ x ∈ W, ⟪u, x⟫_ℝ = 0 := fun x hx ↦ by
    rw [real_inner_smul_left, real_inner_comm, (Submodule.mem_orthogonal W v).mp hyw x hx, mul_zero]
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) := innerSL ℝ u
  have hlaw : (stdGaussian (EuclideanSpace ℝ (Fin p))).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hu_norm]; simp
  have hzero : gaussianReal 0 1 {(0 : ℝ)} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr volume_singleton, lintegral_zero_measure]
  refine le_antisymm ?_ bot_le
  calc stdGaussian (EuclideanSpace ℝ (Fin p)) (W : Set (EuclideanSpace ℝ (Fin p)))
      ≤ stdGaussian (EuclideanSpace ℝ (Fin p)) (L ⁻¹' {(0 : ℝ)}) :=
        measure_mono fun x hx ↦ by simp [L, hu_orth x hx]
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin p))).map L) {(0 : ℝ)} :=
        (Measure.map_apply L.continuous.measurable (measurableSet_singleton 0)).symm
    _ = 0 := by rw [hlaw, hzero]

private lemma multivariateGaussian_smul_one_proper_submodule_eq_zero {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (hW : W ≠ ⊤) :
    multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))
        (W : Set (EuclideanSpace ℝ (Fin p))) = 0 := by
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt, cfcSqrt_smul_one hσ,
    Measure.map_apply (by fun_prop) (Submodule.isClosed_of_finiteDimensional W).measurableSet]
  have hpre : (Matrix.toEuclideanCLM (𝕜 := ℝ) (σ • (1 : Matrix (Fin p) (Fin p) ℝ))) ⁻¹'
      (W : Set (EuclideanSpace ℝ (Fin p))) = (W : Set (EuclideanSpace ℝ (Fin p))) := by
    ext x
    have hsm : Matrix.toEuclideanCLM (𝕜 := ℝ) (σ • (1 : Matrix (Fin p) (Fin p) ℝ)) x = σ • x := by
      ext j; change ((σ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x) j = (σ • x) j
      simp [Matrix.toEuclideanLin]
    simp only [Set.mem_preimage, hsm, SetLike.mem_coe]
    exact ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hσ.ne'] using W.smul_mem σ⁻¹ h,
      fun h ↦ W.smul_mem σ h⟩
  rw [hpre]; exact stdGaussian_proper_submodule_eq_zero W hW

private lemma measurableSet_mem_span_range {k p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    MeasurableSet {X : Fin k → EuclideanSpace ℝ (Fin p) |
      v ∈ Submodule.span ℝ (Set.range X)} := by
  have heq : {X : Fin k → EuclideanSpace ℝ (Fin p) | v ∈ Submodule.span ℝ (Set.range X)} =
      ⋃ N : ℕ, {X : Fin k → EuclideanSpace ℝ (Fin p) |
        ∃ c ∈ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-(N : ℝ)) (N : ℝ)),
          ∑ i : Fin k, c i • X i = v} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ_pi, Set.mem_Icc]
    refine ⟨fun hv ↦ ?_,
      fun ⟨_, c, _, hc⟩ ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, hc⟩⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ i : Fin k, |c i|)
    exact ⟨N, c, fun i ↦ abs_le.mp
      ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ i)).trans hN.le), hc⟩
  rw [heq]
  refine MeasurableSet.iUnion fun N ↦ ?_
  let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (-(N : ℝ)) (N : ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let S : Set ((Fin k → EuclideanSpace ℝ (Fin p)) × K) := {q | ∑ i : Fin k, q.2.1 i • q.1 i = v}
  have hsum_cont : Continuous (fun q : (Fin k → EuclideanSpace ℝ (Fin p)) × K ↦
      ∑ i : Fin k, q.2.1 i • q.1 i) := by
    suffices ∀ s : Finset (Fin k),
        Continuous (fun q : (Fin k → EuclideanSpace ℝ (Fin p)) × K ↦
          ∑ i ∈ s, q.2.1 i • q.1 i) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
        ((continuous_apply i).comp continuous_fst)).add ih
  have hS_closed : IsClosed S := isClosed_eq hsum_cont continuous_const
  rw [show {X : Fin k → EuclideanSpace ℝ (Fin p) | ∃ c ∈ K, ∑ i : Fin k, c i • X i = v} =
      Prod.fst '' S by ext X; simp [S, K]]
  exact (isClosedMap_fst_of_compactSpace S hS_closed).measurableSet

private lemma pi_multivariateGaussian_mem_span_eq_zero {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {v : EuclideanSpace ℝ (Fin p)} (hv : v ≠ 0) :
    ∀ {k : ℕ}, k < p →
      (Measure.pi fun _ : Fin k ↦
          multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)))
        {X : Fin k → EuclideanSpace ℝ (Fin p) | v ∈ Submodule.span ℝ (Set.range X)} = 0
  | 0, _ => by
    rw [show {X : Fin 0 → EuclideanSpace ℝ (Fin p) | v ∈ Submodule.span ℝ (Set.range X)} = ∅ by
      ext X; simp [hv], measure_empty]
  | k + 1, hkp => by
    let μ := multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin p)) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
    let A : Set (Fin (k + 1) → EuclideanSpace ℝ (Fin p)) :=
      {X | v ∈ Submodule.span ℝ (Set.range X)}
    let B : Set (EuclideanSpace ℝ (Fin p) × (Fin k → EuclideanSpace ℝ (Fin p))) := e.symm ⁻¹' A
    have hB_meas : MeasurableSet B := (measurableSet_mem_span_range v).preimage e.symm.measurable
    have hrew : (Measure.pi fun _ : Fin (k + 1) ↦ μ) A =
        (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) B := by
      rw [show A = e ⁻¹' B by ext X; simp [B]]; exact hmp.measure_preimage hB_meas.nullMeasurableSet
    rw [show {X : Fin (k + 1) → EuclideanSpace ℝ (Fin p) |
        v ∈ Submodule.span ℝ (Set.range X)} = A from rfl, hrew, Measure.prod_apply_symm hB_meas]
    have hB0_zero : (Measure.pi fun _ : Fin k ↦ μ)
        {Y : Fin k → EuclideanSpace ℝ (Fin p) | v ∈ Submodule.span ℝ (Set.range Y)} = 0 :=
      pi_multivariateGaussian_mem_span_eq_zero hσ hv (Nat.lt_of_succ_lt hkp)
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hB_meas)).mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hB0_zero] with Y hY
    have hslice_sub : (Prod.mk · Y) ⁻¹' B ⊆
        (Submodule.span ℝ (insert v (Set.range Y)) : Set (EuclideanSpace ℝ (Fin p))) := by
      intro x hx
      have hmem : v ∈ Submodule.span ℝ (Set.range (e.symm (x, Y))) := hx
      have hrange : Set.range (e.symm (x, Y)) = insert x (Set.range Y) := by
        ext z; simp only [Set.mem_range, Set.mem_insert_iff]
        refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.cases (Or.inl (by simp [e]))
          (fun j ↦ Or.inr ⟨j, by simp [e]⟩) i, ?_⟩
        rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, by simp [e]⟩
        · exact ⟨j.succ, by simp [e]⟩
      rw [hrange, Submodule.mem_span_insert] at hmem
      obtain ⟨c, w, hw, hvw⟩ := hmem
      have hc : c ≠ 0 := by
        rintro rfl; simp only [zero_smul, zero_add] at hvw; exact hY (hvw ▸ hw)
      rw [SetLike.mem_coe, show x = c⁻¹ • (v - w) by
        rw [hvw, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert v _))
        (Submodule.span_mono (Set.subset_insert v _) hw))
    have hW_ne_top : Submodule.span ℝ (insert v (Set.range Y)) ≠ ⊤ := by
      intro htop
      have hcard_im : (Finset.image Y Finset.univ).card ≤ k :=
        Finset.card_image_le.trans (by simp)
      have hfin : Module.finrank ℝ (Submodule.span ℝ (insert v (Set.range Y))) ≤ k + 1 := by
        refine (finrank_span_le_card (insert v (Set.range Y))).trans ?_
        rw [Set.toFinset_insert, Set.toFinset_range]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard_im 1)
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin; omega
    exact le_antisymm ((measure_mono hslice_sub).trans
      (le_of_eq (multivariateGaussian_smul_one_proper_submodule_eq_zero hσ _ hW_ne_top))) bot_le

private lemma exists_n_p_for_counterexample {c₁ c₂ β : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ1 : β < 1) :
    ∃ (n p : ℕ), 0 < n ∧ n < p ∧
      c₁ * (n : ℝ) * Real.log (n : ℝ) ^ (1 / (1 - β)) ≤ (p : ℝ) ∧
      0 < 1 - (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) := by
  set q : ℝ := 1 / (1 - β)
  have hq_pos : 0 < q := div_pos zero_lt_one (sub_pos.mpr hβ1)
  set k : ℕ := Nat.ceil q
  have htend : Tendsto (fun n : ℕ ↦ ((c₁ + 3) / c₂ ^ (k + 1)) *
      ((c₂ * (n : ℝ)) ^ (k + 1) * Real.exp (-(c₂ * (n : ℝ))))) atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc₂)
    simpa using h1.const_mul ((c₁ + 3) / c₂ ^ (k + 1))
  obtain ⟨n, hlt, hn2⟩ := ((htend.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 2)).exists
  let p : ℕ := Nat.ceil (c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q) + n + 1
  have hp_cast : (p : ℝ) =
      (Nat.ceil (c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q) : ℝ) + (n : ℝ) + 1 := by
    dsimp [p]; push_cast; ring
  have hp_ge : c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q ≤ (p : ℝ) := by
    linarith [Nat.le_ceil (c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q)]
  have hp_le : (p : ℝ) ≤ (c₁ + 3) * (n : ℝ) ^ (k + 1) := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hpow_le : Real.log (n : ℝ) ^ q ≤ (n : ℝ) ^ k :=
      (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) hq_pos.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil q)).trans
          (Real.rpow_natCast _ _).le)
    have hceil_lt : (Nat.ceil (c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q) : ℝ) ≤
        c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hn1_le : (n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ)) (Nat.succ_pos k)
    have hc1_le : c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q ≤ c₁ * (n : ℝ) ^ (k + 1) := by
      calc c₁ * (n : ℝ) * Real.log (n : ℝ) ^ q
          ≤ c₁ * (n : ℝ) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = c₁ * (n : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    linarith
  have hprod_lt : (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) < 1 := by
    have heq : ((c₁ + 3) / c₂ ^ (k + 1)) *
        ((c₂ * (n : ℝ)) ^ (k + 1) * Real.exp (-(c₂ * (n : ℝ)))) =
        (c₁ + 3) * (n : ℝ) ^ (k + 1) * Real.exp (-c₂ * (n : ℝ)) := by
      rw [mul_pow, neg_mul]; field_simp [(pow_pos hc₂ (k + 1)).ne']
    have hstep := mul_le_mul_of_nonneg_right hp_le (Real.exp_pos (-c₂ * (n : ℝ))).le
    linarith
  exact ⟨n, p, by omega, by omega, hp_ge, by linarith⟩

private lemma exists_orth_sum_pos_of_not_mem_span {n p : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin p)} {hStar : EuclideanSpace ℝ (Fin p)}
    (hnot : hStar ∉ Submodule.span ℝ (Set.range X)) :
    ∃ w : EuclideanSpace ℝ (Fin p), (∀ i : Fin n, ⟪X i, w⟫_ℝ = 0) ∧ 0 < ⟪hStar, w⟫_ℝ := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ (Set.range X)
  have : W.HasOrthogonalProjection := inferInstance
  obtain ⟨u, huW, horth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := W) hStar
  let w : EuclideanSpace ℝ (Fin p) := hStar - u
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr fun h ↦ hnot (h ▸ huW)
  refine ⟨w, fun i ↦ (Submodule.mem_orthogonal W w).mp horth (X i)
      (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  have hu_w : ⟪u, w⟫_ℝ = 0 := (Submodule.mem_orthogonal W w).mp horth u huW
  rw [show ⟪hStar, w⟫_ℝ = ‖w‖ ^ 2 by
    rw [show hStar = u + w by simp [w], inner_add_left, hu_w, zero_add,
      real_inner_self_eq_norm_sq]]
  exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)

private lemma exists_minNormInterpolator_l1_of_feasible {n p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (hStar : EuclideanSpace ℝ (Fin p)) :
    ∃ hHat : EuclideanSpace ℝ (Fin p),
      IsMinNormInterpolator (l1Seminorm p) X (fun i ↦ ⟪X i, hStar⟫_ℝ) hHat := by
  let K : Set (EuclideanSpace ℝ (Fin p)) :=
    {h | (∀ i : Fin n, ⟪X i, h⟫_ℝ = ⟪X i, hStar⟫_ℝ) ∧ l1Seminorm p h ≤ l1Seminorm p hStar}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {h : EuclideanSpace ℝ (Fin p) |
        ∀ i : Fin n, ⟪X i, h⟫_ℝ = ⟪X i, hStar⟫_ℝ} := by
      rw [show {h : EuclideanSpace ℝ (Fin p) | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ⟪X i, hStar⟫_ℝ} =
          ⋂ i : Fin n, {h | ⟪X i, h⟫_ℝ = ⟪X i, hStar⟫_ℝ} by ext h; simp]
      exact isClosed_iInter fun i ↦
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact h1.inter (isClosed_le (continuous_l1Seminorm p) continuous_const)
  have hK_bdd : Bornology.IsBounded K := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨l1Seminorm p hStar, fun h hh ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (l1Seminorm_coercive h).trans hh.2⟩
  obtain ⟨hHat, hh_mem, hh_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_isMinOn
      ⟨hStar, fun _ ↦ rfl, le_rfl⟩ (continuous_l1Seminorm p).continuousOn
  refine ⟨hHat, (isMinNormInterpolator_iff ..).mpr ⟨hh_mem.1, fun h hh ↦ ?_⟩⟩
  by_cases hle : l1Seminorm p h ≤ l1Seminorm p hStar
  · exact hh_min ⟨hh, hle⟩
  · push Not at hle; exact (hh_min ⟨fun _ ↦ rfl, le_rfl⟩).trans hle.le

private lemma exists_rerm_l1 {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ hLam : EuclideanSpace ℝ (Fin p), IsRERM (l1Seminorm p) X Y lam hLam := by
  have hcont : Continuous (rermObjective (l1Seminorm p) X Y lam) := by
    rw [show rermObjective (l1Seminorm p) X Y lam =
        fun h ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - ⟪X i, h⟫_ℝ) ^ 2 + 2 * lam * l1Seminorm p h from
      funext fun h ↦ rermObjective_def ..]
    have h1 : Continuous (fun h : EuclideanSpace ℝ (Fin p) ↦ l1Seminorm p h) :=
      continuous_l1Seminorm p
    fun_prop
  let R : ℝ := rermObjective (l1Seminorm p) X Y lam 0
  let K : Set (EuclideanSpace ℝ (Fin p)) := {h | rermObjective (l1Seminorm p) X Y lam h ≤ R}
  have h0K : (0 : EuclideanSpace ℝ (Fin p)) ∈ K := le_refl R
  have hK_bdd : Bornology.IsBounded K := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨R / (2 * lam), fun h hh ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hh' : (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - ⟪X i, h⟫_ℝ) ^ 2 +
          2 * lam * l1Seminorm p h ≤ R := by rwa [← rermObjective_def]
      have hnn_sq : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - ⟪X i, h⟫_ℝ) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (l1Seminorm_coercive h) (by positivity : (0 : ℝ) ≤ 2 * lam)
      linarith⟩
  have hK_cpt : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const) hK_bdd
  obtain ⟨hLam, _, hh_min⟩ := hK_cpt.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  refine ⟨hLam, (isRERM_iff ..).mpr fun h ↦ ?_⟩
  by_cases hle : rermObjective (l1Seminorm p) X Y lam h ≤ R
  · exact hh_min hle
  · push Not at hle; exact (hh_min h0K).trans hle.le

private lemma one_le_norm_sub_allOnes_of_orth_shift {p : ℕ} (hp : 0 < p)
    {h w : EuclideanSpace ℝ (Fin p)}
    (hw_pos : 0 < ⟪WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ)), w⟫_ℝ)
    (hmin : ∀ t : ℝ, 0 < t → l1Seminorm p h ≤ l1Seminorm p (h - t • w)) :
    1 ≤ ‖h - WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ))‖ := by
  by_contra hlt; push Not at hlt
  have hpos_coord : ∀ j : Fin p, 0 < h j := fun j ↦ by
    have h1 : |h j - 1| ≤ ‖h - WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (h - WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ))) j
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hlt)).1]
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne (fun j ↦ h j)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hpos_coord j
  let t : ℝ := m / (2 * (linfNorm w + 1))
  have ht_pos : 0 < t := div_pos hm_pos (by linarith [linfNorm_nonneg w])
  have hpos_shift : ∀ j : Fin p, 0 ≤ h j - t * w j := fun j ↦ by
    have hmj : m ≤ h j := Finset.inf'_le (f := fun k ↦ h k) (Finset.mem_univ j)
    have htw : t * |w j| ≤ m / 2 := by
      have hw1 : |w j| ≤ linfNorm w + 1 := by linarith [abs_apply_le_linfNorm w j]
      calc t * |w j| ≤ m / (2 * (linfNorm w + 1)) * (linfNorm w + 1) :=
            mul_le_mul_of_nonneg_left hw1 (by linarith [linfNorm_nonneg w, hm_pos])
        _ = m / 2 := by field_simp [(show 0 < linfNorm w + 1 by linarith [linfNorm_nonneg w]).ne']
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (w j)) ht_pos.le]
  have hsum_w : 0 < ∑ j : Fin p, w j := by
    simpa [PiLp.inner_apply, RCLike.inner_apply] using hw_pos
  have hl1_shift : l1Seminorm p (h - t • w) = l1Seminorm p h - t * ∑ j : Fin p, w j := by
    rw [l1Seminorm_apply, l1Seminorm_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [abs_of_nonneg (hpos_shift j), abs_of_pos (hpos_coord j)]
  have hle := hmin t ht_pos
  rw [hl1_shift] at hle; nlinarith

/-- **Simultaneous counterexample to the literal unscaled displays of Theorems 3.1 and 3.2**
(`L1Interpolation.tex`, lines 463 and 489): for every `C, c₁, c₂ > 0` and `β ∈ (0, 1)`, there
exist `0 < n < p`, a positive definite scaled identity covariance `S = σ² I_p`, a fixed
deterministic target `hStar = (1,…,1)`, and `lam = 1 > 0` such that `c₁ n (log n)^{1/(1-β)} ≤ p`
and `0 < 1 - p exp(-c₂ n)`, yet on a full-probability set of designs `X` both a minimum
$\ell_1$-norm interpolator `hHat` and a Lasso RERM `hLam` exist and violate the unscaled bounds
with `ξ = 0`. -/
theorem exists_sparseRegression_unscaled_counterexample
    {C c₁ c₂ β : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ1 : β < 1) :
    ∃ (n p : ℕ) (_ : 0 < n) (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ)
      (hStar : EuclideanSpace ℝ (Fin p)) (lam : ℝ),
      S.PosDef ∧ 0 < lam ∧
      c₁ * (n : ℝ) * Real.log (n : ℝ) ^ (1 / (1 - β)) ≤ (p : ℝ) ∧
      0 < 1 - (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) ∧
      ¬ (1 - (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) ≤
        (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
          {X : Fin n → EuclideanSpace ℝ (Fin p) |
            ∀ (hHat : EuclideanSpace ℝ (Fin p)),
              IsMinNormInterpolator (l1Seminorm p) X (fun i ↦ ⟪X i, hStar⟫_ℝ) hHat →
              let M := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
              ‖(CFC.sqrt S).toEuclideanLin (hHat - hStar)‖ ^ 2 ≤
                C * M * (l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)))}) ∧
      ¬ (1 - (p : ℝ) * Real.exp (-c₂ * (n : ℝ)) ≤
        (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
          {X : Fin n → EuclideanSpace ℝ (Fin p) |
            ∀ (hLam : EuclideanSpace ℝ (Fin p)),
              IsRERM (l1Seminorm p) X (fun i ↦ ⟪X i, hStar⟫_ℝ) lam hLam →
              let M := max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S)
              ‖(CFC.sqrt S).toEuclideanLin (hLam - hStar)‖ ^ 2 ≤
                C * M * (l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) +
                  lam * l1Seminorm p hStar)}) := by
  obtain ⟨n, p, hn, hnp, hp_cond, hprob_pos⟩ := exists_n_p_for_counterexample hc₁ hc₂ hβ1
  have hp : 0 < p := Nat.lt_trans hn hnp
  let hStar : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun _ : Fin p ↦ (1 : ℝ)
  have hStar_ne : hStar ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) ⟨0, hp⟩; simp [hStar] at this
  let rhs1 : ℝ := C * (l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)))
  let rhs2 : ℝ := C * (l1Seminorm p hStar ^ 2 * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) +
    1 * l1Seminorm p hStar)
  let σ : ℝ := Real.sqrt (max (max rhs1 rhs2) 0 + 1)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = max (max rhs1 rhs2) 0 + 1 := Real.sq_sqrt (by positivity)
  let S : Matrix (Fin p) (Fin p) ℝ := (σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hM_eq : max 1 (invSqrtL1OpNorm S ^ 2 * maxDiag hp S) = 1 := by
    rw [invSqrtL1OpNorm_smul_one hp hσ_pos, maxDiag_smul_one hp, inv_pow,
      inv_mul_cancel₀ (sq_pos_of_pos hσ_pos).ne', max_self]
  have hzero : (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
      {X : Fin n → EuclideanSpace ℝ (Fin p) | hStar ∈ Submodule.span ℝ (Set.range X)} = 0 := by
    rw [measureReal_def, pi_multivariateGaussian_mem_span_eq_zero hσ_pos hStar_ne hnp]; simp
  have hscale : ∀ u : EuclideanSpace ℝ (Fin p),
      ‖(CFC.sqrt S).toEuclideanLin u‖ ^ 2 = σ ^ 2 * ‖u‖ ^ 2 := fun u ↦ by
    rw [cfcSqrt_smul_one hσ_pos,
      show (σ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin u = σ • u by
        ext j; simp [Matrix.toEuclideanLin],
      norm_smul, Real.norm_of_nonneg hσ_pos.le, mul_pow]
  refine ⟨n, p, hn, hp, S, hStar, 1, Matrix.PosDef.one.smul (sq_pos_of_pos hσ_pos),
    one_pos, hp_cond, hprob_pos, ?_, ?_⟩
  · refine not_le.mpr (lt_of_le_of_lt ((measureReal_mono ?_).trans hzero.le) hprob_pos)
    intro X hX; by_contra hnot
    obtain ⟨w, hw_orth, hw_pos⟩ := exists_orth_sum_pos_of_not_mem_span hnot
    obtain ⟨hHat, hhHat⟩ := exists_minNormInterpolator_l1_of_feasible X hStar
    have hhHat' := (isMinNormInterpolator_iff ..).mp hhHat
    have hnorm_ge : 1 ≤ ‖hHat - hStar‖ :=
      one_le_norm_sub_allOnes_of_orth_shift hp hw_pos fun t _ ↦
        hhHat'.2 (hHat - t • w) fun i ↦ by
          rw [inner_sub_right, real_inner_smul_right, hw_orth i, mul_zero, sub_zero, hhHat'.1 i]
    have hbound := hX hHat hhHat
    dsimp only at hbound; rw [hM_eq, mul_one, hscale] at hbound
    have h1 : σ ^ 2 ≤ σ ^ 2 * ‖hHat - hStar‖ ^ 2 := by
      nlinarith [sq_pos_of_pos hσ_pos, show (1 : ℝ) ≤ ‖hHat - hStar‖ ^ 2 by nlinarith]
    linarith [hσ_sq, hbound, h1, (le_max_left rhs1 rhs2).trans (le_max_left _ (0 : ℝ))]
  · refine not_le.mpr (lt_of_le_of_lt ((measureReal_mono ?_).trans hzero.le) hprob_pos)
    intro X hX; by_contra hnot
    obtain ⟨w, hw_orth, hw_pos⟩ := exists_orth_sum_pos_of_not_mem_span hnot
    obtain ⟨hLam, hhLam⟩ := exists_rerm_l1 X (fun i ↦ ⟪X i, hStar⟫_ℝ) one_pos
    have hnorm_ge : 1 ≤ ‖hLam - hStar‖ :=
      one_le_norm_sub_allOnes_of_orth_shift hp hw_pos fun t _ ↦ by
        have hopt := (isRERM_iff ..).mp hhLam (hLam - t • w)
        rw [rermObjective_def, rermObjective_def] at hopt
        have hsum_eq : ∑ i : Fin n, (⟪X i, hStar⟫_ℝ - ⟪X i, hLam - t • w⟫_ℝ) ^ 2 =
            ∑ i : Fin n, (⟪X i, hStar⟫_ℝ - ⟪X i, hLam⟫_ℝ) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [inner_sub_right, real_inner_smul_right, hw_orth i, mul_zero, sub_zero]
        rw [hsum_eq] at hopt; linarith
    have hbound := hX hLam hhLam
    dsimp only at hbound; rw [hM_eq, mul_one, hscale] at hbound
    have h1 : σ ^ 2 ≤ σ ^ 2 * ‖hLam - hStar‖ ^ 2 := by
      nlinarith [sq_pos_of_pos hσ_pos, show (1 : ℝ) ≤ ‖hLam - hStar‖ ^ 2 by nlinarith]
    linarith [hσ_sq, hbound, h1, (le_max_right rhs1 rhs2).trans (le_max_left _ (0 : ℝ))]

end UnscaledCounterexamples

end Papers.arxiv_2012_00807
