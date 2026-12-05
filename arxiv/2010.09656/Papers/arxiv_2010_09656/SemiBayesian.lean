module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Philip A. Etter and Lexing Ying, "Operator shifting for noisy elliptic systems" (preprint
   title "Operator Augmentation for Noisy Elliptic Systems"), arXiv:2010.09656,
   https://arxiv.org/abs/2010.09656, DOI https://doi.org/10.1007/s40687-023-00414-x. Original
   paper copyright (c) 2023 Philip A. Etter and Lexing Ying, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2010_09656.Defs
public import Papers.arxiv_2010_09656.LoewnerInversion

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Operator Shifting in Operator Inner Product Norms

Formalization of Section 5 (Operator Shifting in Operator Inner Product Norms) and Section 8
(Estimating the Optimal Shift Factor / Algorithm 8.1) of Philip A. Etter and Lexing Ying,
*Operator Shifting for Noisy Elliptic Systems* (`arXiv:2010.09656v5`):

1. Quadratic expansion of `bayesError` in `beta`
   (`bayesError_eq_integral_trace_quadratic`,
   `bayesError_eq_trace_quadratic`), optimal shift factor `optAugFacBayes`, and `IsLeast`
   optimality.
2. Commutation and square-root factorization for commuting PSD matrices `R` and `B`:
   `posSemidef_mul_of_commute`,
   `cfcSqrt_commute_of_commute`,
   `cfcSqrt_mul_of_commute`, and
   `trace_mul_le_trace_sq_of_le`.
3. General compatible operator shifting (Theorem 5.1, `full_operator_augmentation`) for
   $\hat{\mathbf{K}} = \mathbf{C} \hat{\mathbf{A}}^{-1} \mathbf{D}$ with
   $\mathbf{R} \mathbf{D}^T = \mathbf{C}^T \mathbf{B}$ symmetric PSD and nonzero, proving
   $0 \le \mathcal{E}_{\mathbf{C}^T\mathbf{B}, \mathbf{R}\mathbf{D}^T}(\hat{\mathbf{A}}^{-1}) /
   \mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{C}^T\mathbf{B}\mathbf{C},
   \mathbf{D}\mathbf{R}\mathbf{D}^T} \le \beta^* \le
   \sqrt{\mathcal{E}_{\mathbf{B}, \mathbf{R}}(\hat{\mathbf{A}}^{-1}) /
   \mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{C}^T\mathbf{B}\mathbf{C},
   \mathbf{D}\mathbf{R}\mathbf{D}^T}}$ and the optimal relative error reduction bound.
4. Frobenius-norm specialization (Corollary 5.2, `frobenius_operator_augmentation`) for
   $\hat{\mathbf{K}} = \hat{\mathbf{A}}^{-1}$, proving
   $0 \le \mathcal{E}_F / \mathbb{E}\|\hat{\mathbf{A}}^{-1}\|_F^2 \le \beta^* \le
   \sqrt{\mathcal{E}_F / \mathbb{E}\|\hat{\mathbf{A}}^{-1}\|_F^2} \le 1$ and the relative
   Frobenius error reduction bound.
5. Probabilistic trace forms (`optAugFacBayes_eq_general_probTrace`,
   `optAugFacBayes_eq_probTrace_iterated`, `optAugFacBayes_eq_probTrace_prod`,
   `optAugFacBayes_eq_gaussian_probTrace`), bootstrap factor `semiBayesianBootstrapAugFac`,
   and Algorithm 8.1 Monte Carlo estimator `semiBayesianMonteCarloAugFac` with unbiasedness of
   numerator and denominator.

## Main declarations

- `optAugFacBayes`,
  `bayesError_eq_integral_trace_quadratic`,
  `bayesError_eq_trace_quadratic`,
  `bayesError_optAugFacBayes_eq`,
  `isLeast_bayesError_optAugFacBayes`,
  `bayesError_le_of_nonneg_le_optAugFacBayes`.
- `posSemidef_mul_of_commute`,
  `cfcSqrt_commute_of_commute`,
  `cfcSqrt_mul_of_commute`,
  `trace_mul_le_trace_sq_of_le`.
- `integral_opNormSq_compat_pos`,
  `full_operator_augmentation`,
  `frobenius_operator_augmentation`,
  `isHermitian_augInverse_self_weight`.
- `optAugFacBayes_eq_general_probTrace`,
  `optAugFacBayes_eq_probTrace_iterated`,
  `optAugFacBayes_eq_probTrace_prod`,
  `optAugFacBayes_eq_gaussian_probTrace`,
  `semiBayesianBootstrapAugFac`,
  `semiBayesianBootstrapAugFac_eq_optAugFacBayes`,
  `semiBayesianMonteCarloAugFac`,
  `semiBayesianMonteCarloAugFac_num_expectation`,
  `semiBayesianMonteCarloAugFac_den_expectation`.

## Source correspondence

- `ex_article.tex` (`arXiv:2010.09656v5`):
  Section 5 (lines 436–583), Theorem 5.1 (lines 490–565), Corollary 5.2 (lines 569–579),
  and Section 8 / Algorithm 8.1 (lines 672–727).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2010_09656

section Helpers

private lemma hermitian_transpose_eq_self {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : Mᵀ = M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

private lemma integrable_conjSqrt_transpose_mul_mul {Ω ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] {D : Measure Ω} {M N : Ω → Matrix ι ι ℝ} (S B : Matrix ι ι ℝ)
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 D) (hN : ∀ i j, MemLp (fun ω ↦ N ω i j) 2 D) :
    Integrable (fun ω ↦ (S * ((M ω)ᵀ * B * N ω) * S).trace) D := by
  have hMN := fun i j ↦ integrable_transpose_mul_mul_of_memLp B hM hN i j
  have hL : ∀ i j, Integrable (fun ω ↦ (S * ((M ω)ᵀ * B * N ω)) i j) D := fun i j ↦ by
    simp only [Matrix.mul_apply]; exact integrable_finsetSum _ fun l _ ↦ (hMN l j).const_mul (S i l)
  have hR : ∀ i j, Integrable (fun ω ↦ (S * ((M ω)ᵀ * B * N ω) * S) i j) D := fun i j ↦ by
    simp only [Matrix.mul_apply]; exact integrable_finsetSum _ fun l _ ↦ (hL i l).mul_const (S l j)
  simp only [Matrix.trace, Matrix.diag_apply]
  exact integrable_finsetSum _ fun i _ ↦ hR i i

private lemma memLp_left_mul_right {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {D : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 D) (L K : Matrix ι ι ℝ) (i j : ι) :
    MemLp (fun ω ↦ (L * M ω * K) i j) 2 D := by
  simp only [Matrix.mul_apply]
  refine memLp_finsetSum _ fun l _ ↦ ?_
  simp_rw [Finset.sum_mul]
  exact memLp_finsetSum _ fun k _ ↦ ((hM k l).const_mul (L i k)).mul_const (K l j)

end Helpers

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]

/-! ### Section 5: Semi-Bayesian Quadratic Expansion and Optimal Factor -/

section SemiBayesianQuadratic

variable [DecidableEq ι]

/-- Optimal semi-Bayesian augmentation factor $\beta^* =
\frac{\mathbb{E}[\mathrm{tr}(\mathbf{R}^{1/2} \hat{\mathbf{K}}^T \mathbf{B}
(\hat{\mathbf{A}}^{-1} - \mathbf{A}^{-1}) \mathbf{R}^{1/2})]}
{\mathbb{E}[\mathrm{tr}(\mathbf{R}^{1/2} \hat{\mathbf{K}}^T \mathbf{B}
\hat{\mathbf{K}} \mathbf{R}^{1/2})]}$. -/
@[expose] def optAugFacBayes (P : Measure (EuclideanSpace ℝ ι)) (D : Measure Ω)
    (Ahat Khat : Ω → Matrix ι ι ℝ) (A B : Matrix ι ι ℝ) : ℝ :=
  (∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) *
    CFC.sqrt (autoCorMatrix P)).trace ∂D) /
    ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
      CFC.sqrt (autoCorMatrix P)).trace ∂D

/-- Definitional expansion of `optAugFacBayes`. -/
theorem optAugFacBayes_def (P : Measure (EuclideanSpace ℝ ι)) (D : Measure Ω)
    (Ahat Khat : Ω → Matrix ι ι ℝ) (A B : Matrix ι ι ℝ) :
    optAugFacBayes P D Ahat Khat A B =
      (∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) *
        CFC.sqrt (autoCorMatrix P)).trace ∂D) /
        ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
          CFC.sqrt (autoCorMatrix P)).trace ∂D := rfl

/-- Symmetric square-root trace expansion of `bayesError` as a quadratic in `beta`
(`\label{eq:errBayes}`, lines 389–390). -/
theorem bayesError_eq_integral_trace_quadratic {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) {D : Measure Ω} [IsFiniteMeasure D]
    {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 D) (beta : ℝ) :
    bayesError P D Ahat Khat A B beta =
      bayesError P D Ahat Khat A B 0 -
        2 * beta * ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B *
          ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt (autoCorMatrix P)).trace ∂D +
        beta ^ 2 * ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
          CFC.sqrt (autoCorMatrix P)).trace ∂D := by
  let R := autoCorMatrix P
  let S := CFC.sqrt R
  have hS_t : Sᵀ = S := hermitian_transpose_eq_self
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)).isHermitian
  have hB_t : Bᵀ = B := hermitian_transpose_eq_self hB
  have hdiff : ∀ i j, MemLp (fun ω ↦ ((Ahat ω)⁻¹ - A⁻¹) i j) 2 D := fun i j ↦
    (hAhat i j).sub (memLp_const _)
  have hE (β' : ℝ) := fun i j ↦ integrable_transpose_mul_mul_of_memLp B
    (memLp_augInverse_sub_inv hAhat hKhat A β') (memLp_augInverse_sub_inv hAhat hKhat A β') i j
  have hint0 := integrable_conjSqrt_transpose_mul_mul S B hdiff hdiff
  have hint1 := integrable_conjSqrt_transpose_mul_mul S B hKhat hdiff
  have hint2 := integrable_conjSqrt_transpose_mul_mul S B hKhat hKhat
  have hpt : (fun ω ↦ (S * ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
        (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) * S).trace) =
      fun ω ↦ (S * (((Ahat ω)⁻¹ - A⁻¹)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) * S).trace -
        2 * beta * (S * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * S).trace +
        beta ^ 2 * (S * (Khat ω)ᵀ * B * Khat ω * S).trace := funext fun ω ↦ by
    have hcross : (S * (((Ahat ω)⁻¹ - A⁻¹)ᵀ * B * Khat ω) * S).trace =
        (S * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * S).trace := by
      rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_t, hB_t, Matrix.mul_assoc]
    have hexp : S * ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
          (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) * S =
        S * (((Ahat ω)⁻¹ - A⁻¹)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) * S -
          beta • (S * (((Ahat ω)⁻¹ - A⁻¹)ᵀ * B * Khat ω) * S +
            S * ((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) * S) +
          (beta ^ 2) • (S * ((Khat ω)ᵀ * B * Khat ω) * S) := by
      rw [augInverse_sub_inv]
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hcross]
    simp only [Matrix.mul_assoc]; ring
  rw [bayesError_eq_integral_trace_conjSqrt hP (hE beta),
    bayesError_eq_integral_trace_conjSqrt hP (hE 0)]
  have hzero : (fun ω ↦ (S * ((augInverse (Ahat ω) (Khat ω) 0 - A⁻¹)ᵀ * B *
        (augInverse (Ahat ω) (Khat ω) 0 - A⁻¹)) * S).trace) =
      fun ω ↦ (S * (((Ahat ω)⁻¹ - A⁻¹)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) * S).trace :=
    funext fun ω ↦ by simp [augInverse_zero]
  have hint1' : Integrable (fun ω ↦ 2 * beta *
      (S * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * S).trace) D := by
    simpa only [Matrix.mul_assoc] using hint1.const_mul (2 * beta)
  have hint01 : Integrable (fun ω ↦
      (S * (((Ahat ω)⁻¹ - A⁻¹)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) * S).trace -
        2 * beta * (S * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * S).trace) D := hint0.sub hint1'
  have hint2' : Integrable (fun ω ↦ beta ^ 2 * (S * (Khat ω)ᵀ * B * Khat ω * S).trace) D := by
    simpa only [Matrix.mul_assoc] using hint2.const_mul (beta ^ 2)
  change ∫ ω, (S * ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
      (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) * S).trace ∂D =
    ∫ ω, (S * ((augInverse (Ahat ω) (Khat ω) 0 - A⁻¹)ᵀ * B *
      (augInverse (Ahat ω) (Khat ω) 0 - A⁻¹)) * S).trace ∂D -
    2 * beta * ∫ ω, (S * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * S).trace ∂D +
    beta ^ 2 * ∫ ω, (S * (Khat ω)ᵀ * B * Khat ω * S).trace ∂D
  rw [hpt, hzero, integral_add hint01 hint2', integral_sub hint0 hint1']
  simp_rw [integral_const_mul]

/-- Trace-against-`autoCorMatrix` quadratic expansion of `bayesError` (lines 377, 383). -/
theorem bayesError_eq_trace_quadratic {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsFiniteMeasure D] {Ahat Khat : Ω → Matrix ι ι ℝ}
    {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 D) (beta : ℝ) :
    bayesError P D Ahat Khat A B beta =
      bayesError P D Ahat Khat A B 0 -
        2 * beta * ∫ ω, ((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * autoCorMatrix P).trace ∂D +
        beta ^ 2 * ∫ ω, ((Khat ω)ᵀ * B * Khat ω * autoCorMatrix P).trace ∂D := by
  rw [bayesError_eq_integral_trace_quadratic hP hB hAhat hKhat beta]
  have hR := posSemidef_autoCorMatrix hP
  have h1 : (fun ω ↦ (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) *
        CFC.sqrt (autoCorMatrix P)).trace) =
      fun ω ↦ ((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * autoCorMatrix P).trace :=
    funext fun ω ↦ by
      simpa only [Matrix.mul_assoc] using
        hR.trace_sqrt_mul_mul_sqrt ((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹))
  have h2 : (fun ω ↦ (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
        CFC.sqrt (autoCorMatrix P)).trace) =
      fun ω ↦ ((Khat ω)ᵀ * B * Khat ω * autoCorMatrix P).trace :=
    funext fun ω ↦ by
      simpa only [Matrix.mul_assoc] using hR.trace_sqrt_mul_mul_sqrt ((Khat ω)ᵀ * B * Khat ω)
  rw [h1, h2]

/-- Exact semi-Bayesian error achieved at `optAugFacBayes` (line 399). -/
theorem bayesError_optAugFacBayes_eq {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsFiniteMeasure D] {Ahat Khat : Ω → Matrix ι ι ℝ}
    {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 D)
    (hdenom : 0 < ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
      CFC.sqrt (autoCorMatrix P)).trace ∂D) :
    bayesError P D Ahat Khat A B (optAugFacBayes P D Ahat Khat A B) =
      bayesError P D Ahat Khat A B 0 -
        (∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) *
          CFC.sqrt (autoCorMatrix P)).trace ∂D) ^ 2 /
          ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
            CFC.sqrt (autoCorMatrix P)).trace ∂D := by
  rw [bayesError_eq_integral_trace_quadratic hP hB hAhat hKhat _, optAugFacBayes_def]
  field_simp [hdenom.ne']; ring

/-- `optAugFacBayes` minimizes `beta ↦ bayesError P D Ahat Khat A B beta` over `beta : ℝ`
(line 395). -/
theorem isLeast_bayesError_optAugFacBayes {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsFiniteMeasure D] {Ahat Khat : Ω → Matrix ι ι ℝ}
    {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 D)
    (hdenom : 0 < ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
      CFC.sqrt (autoCorMatrix P)).trace ∂D) :
    IsLeast (Set.range fun beta ↦ bayesError P D Ahat Khat A B beta)
      (bayesError P D Ahat Khat A B (optAugFacBayes P D Ahat Khat A B)) := by
  refine ⟨⟨optAugFacBayes P D Ahat Khat A B, rfl⟩, ?_⟩
  rintro _ ⟨beta, rfl⟩
  dsimp only
  rw [bayesError_optAugFacBayes_eq hP hB hAhat hKhat hdenom,
    bayesError_eq_integral_trace_quadratic hP hB hAhat hKhat beta]
  set c₀ := bayesError P D Ahat Khat A B 0
  set c₁ := ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) *
    CFC.sqrt (autoCorMatrix P)).trace ∂D
  set c₂ := ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
    CFC.sqrt (autoCorMatrix P)).trace ∂D
  have hsq : 0 ≤ c₂ * (beta - c₁ / c₂) ^ 2 := mul_nonneg hdenom.le (sq_nonneg _)
  have hid :
      c₀ - c₁ ^ 2 / c₂ + c₂ * (beta - c₁ / c₂) ^ 2 = c₀ - 2 * beta * c₁ + beta ^ 2 * c₂ := by
    field_simp [hdenom.ne']; ring
  linarith [hid]

/-- Any `beta` in `[0, optAugFacBayes]` reduces `bayesError` by at least
`beta ^ 2 * ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * B * Khat ω * CFC.sqrt R).trace ∂D`. -/
theorem bayesError_le_of_nonneg_le_optAugFacBayes {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) {D : Measure Ω} [IsFiniteMeasure D] {Ahat Khat : Ω → Matrix ι ι ℝ}
    {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 D)
    (hdenom : 0 < ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
      CFC.sqrt (autoCorMatrix P)).trace ∂D)
    {beta : ℝ} (h0 : 0 ≤ beta) (hopt : beta ≤ optAugFacBayes P D Ahat Khat A B) :
    bayesError P D Ahat Khat A B beta ≤
      bayesError P D Ahat Khat A B 0 -
        beta ^ 2 * ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
          CFC.sqrt (autoCorMatrix P)).trace ∂D := by
  rw [bayesError_eq_integral_trace_quadratic hP hB hAhat hKhat beta]
  rw [optAugFacBayes_def, le_div_iff₀ hdenom] at hopt
  have hmul : beta ^ 2 * ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
        CFC.sqrt (autoCorMatrix P)).trace ∂D ≤
      beta * ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) *
        CFC.sqrt (autoCorMatrix P)).trace ∂D := by
    simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_left hopt h0
  linarith

end SemiBayesianQuadratic

/-! ### Commuting PSD Matrices, Square Roots, and Loewner Trace Inequality -/

section CommutingPSD

/-- The square root of a Hermitian PSD matrix commutes with any matrix commuting with it. -/
theorem cfcSqrt_commute_of_commute {R B : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hcomm : R * B = B * R) :
    let _ : DecidableEq ι := Classical.decEq ι
    CFC.sqrt R * B = B * CFC.sqrt R := by
  dsimp only; classical
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ R hR.nonneg]
  exact hR.isHermitian.cfc_mul_eq_mul_cfc hR.isHermitian hcomm _

/-- The product of two commuting positive semidefinite real matrices is positive semidefinite. -/
theorem posSemidef_mul_of_commute {R B : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hB : B.PosSemidef) (hcomm : R * B = B * R) :
    (R * B).PosSemidef := by
  classical
  have hSR : CFC.sqrt R * B = B * CFC.sqrt R :=
    cfcSqrt_commute_of_commute hR hcomm
  have hSR_herm : (CFC.sqrt R).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)).isHermitian
  have hfac : R * B = (CFC.sqrt R)ᴴ * B * CFC.sqrt R := by
    rw [hSR_herm.eq, Matrix.mul_assoc, ← hSR, ← Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self R hR.nonneg]
  rw [hfac]; exact hB.conjTranspose_mul_mul_same (CFC.sqrt R)

/-- For commuting PSD matrices `R` and `B`, their square roots commute and
`CFC.sqrt (R * B) = CFC.sqrt R * CFC.sqrt B`. -/
theorem cfcSqrt_mul_of_commute {R B : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hB : B.PosSemidef) (hcomm : R * B = B * R) :
    let _ : DecidableEq ι := Classical.decEq ι
    CFC.sqrt R * CFC.sqrt B = CFC.sqrt B * CFC.sqrt R ∧
      CFC.sqrt (R * B) = CFC.sqrt R * CFC.sqrt B := by
  dsimp only; classical
  have hSR_psd : (CFC.sqrt R).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)
  have hSB_psd : (CFC.sqrt B).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
  have hSR_B := cfcSqrt_commute_of_commute hR hcomm
  have hSB_SR := cfcSqrt_commute_of_commute hB hSR_B.symm
  have hSRB_psd := posSemidef_mul_of_commute hSR_psd hSB_psd hSB_SR.symm
  have hRB_psd := posSemidef_mul_of_commute hR hB hcomm
  have hsq : (CFC.sqrt R * CFC.sqrt B) * (CFC.sqrt R * CFC.sqrt B) = R * B := by
    calc (CFC.sqrt R * CFC.sqrt B) * (CFC.sqrt R * CFC.sqrt B)
        = CFC.sqrt R * (CFC.sqrt B * CFC.sqrt R) * CFC.sqrt B := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt R * CFC.sqrt R) * (CFC.sqrt B * CFC.sqrt B) := by
          rw [hSB_SR]; simp only [Matrix.mul_assoc]
      _ = R * B := by
          rw [CFC.sqrt_mul_sqrt_self R hR.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  exact ⟨hSB_SR.symm, (CFC.sqrt_eq_iff (R * B) (CFC.sqrt R * CFC.sqrt B)
    hRB_psd.nonneg hSRB_psd.nonneg).mpr hsq⟩

/-- Loewner monotonicity of the matrix trace pairing (lines 441–448):
if `C` is positive semidefinite and `D ≤ C`, then `(C * D).trace ≤ (C * C).trace`. -/
theorem trace_mul_le_trace_sq_of_le {C D : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hDC : D ≤ C) : (C * D).trace ≤ (C * C).trace := by
  classical
  have hSC_herm : (CFC.sqrt C).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  have hsand_psd : (CFC.sqrt C * (C - D) * CFC.sqrt C).PosSemidef := by
    simpa only [hSC_herm.eq] using (Matrix.le_iff.mp hDC).conjTranspose_mul_mul_same (CFC.sqrt C)
  have htr_nn : 0 ≤ (C * (C - D)).trace := by
    rw [Matrix.trace_mul_comm C (C - D), ← hC.trace_sqrt_mul_mul_sqrt (C - D)]
    exact hsand_psd.trace_nonneg
  rw [Matrix.mul_sub, Matrix.trace_sub] at htr_nn; linarith

end CommutingPSD

/-! ### Operator Shifting in Operator Inner Product Norms (Theorem 5.1 & Corollary 5.2) -/

section FullAugmentation

private lemma num_integrand_eq_conjW_aux {R B C M SR SW : Matrix ι ι ℝ}
    (hR_herm : R.IsHermitian) (hB_herm : B.IsHermitian) (hM_herm : M.IsHermitian)
    (hSR : SR * SR = R) (hSW : SW * SW = R * B) :
    (SR * (R * M * B)ᵀ * B * (M - C) * SR).trace =
      ((SW * M * SW) * (SW * (M - C) * SW)).trace := by
  rw [show (R * M * B)ᵀ = B * M * R by simp only [Matrix.transpose_mul,
    hermitian_transpose_eq_self hR_herm, hermitian_transpose_eq_self hB_herm,
    hermitian_transpose_eq_self hM_herm, Matrix.mul_assoc]]
  calc (SR * (B * M * R) * B * (M - C) * SR).trace
      = ((B * M * (R * B) * (M - C)) * (SR * SR)).trace := by
          rw [show SR * (B * M * R) * B * (M - C) * SR =
            SR * (B * M * (R * B) * (M - C) * SR) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = ((R * B) * M * (R * B) * (M - C)).trace := by
          rw [hSR, Matrix.trace_mul_comm _ R]; simp only [Matrix.mul_assoc]
    _ = (SW * (SW * M * SW * SW * (M - C))).trace := by rw [← hSW]; simp only [Matrix.mul_assoc]
    _ = ((SW * M * SW) * (SW * (M - C) * SW)).trace := by
          rw [Matrix.trace_mul_comm SW]; simp only [Matrix.mul_assoc]

private lemma trace_khat_sq_eq_BW_RW {R B M SR : Matrix ι ι ℝ}
    (hR_herm : R.IsHermitian) (hB_herm : B.IsHermitian) (hM_herm : M.IsHermitian)
    (hcomm : R * B = B * R) (hSR : SR * SR = R) :
    (SR * (R * M * B)ᵀ * B * (R * M * B) * SR).trace =
      ((B * (R * B)) * M * (R * (R * B)) * M).trace := by
  rw [show (R * M * B)ᵀ = B * M * R by simp only [Matrix.transpose_mul,
    hermitian_transpose_eq_self hR_herm, hermitian_transpose_eq_self hB_herm,
    hermitian_transpose_eq_self hM_herm, Matrix.mul_assoc]]
  calc (SR * (B * M * R) * B * (R * M * B) * SR).trace
      = ((B * M * (R * B) * (R * M * B)) * (SR * SR)).trace := by
          rw [show SR * (B * M * R) * B * (R * M * B) * SR =
            SR * (B * M * (R * B) * (R * M * B) * SR) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (R * (B * M * (R * B) * (R * M * B))).trace := by rw [hSR, Matrix.trace_mul_comm _ R]
    _ = (B * ((R * B) * M * (R * (R * B)) * M)).trace := by
          rw [← Matrix.trace_mul_comm _ B]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc B R (M * B), ← hcomm, Matrix.mul_assoc R B (M * B)]
    _ = ((B * (R * B)) * M * (R * (R * B)) * M).trace := by simp only [Matrix.mul_assoc]

private lemma opNormSq_compat_pos_of_posDef {R B C Dmat X : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hB : B.PosDef) (hcompat : R * Dmatᵀ = Cᵀ * B)
    (hM_psd : (R * Dmatᵀ).PosSemidef) (hM_ne : R * Dmatᵀ ≠ 0) (hX : X.PosDef) :
    0 < opNormSq (Cᵀ * B * C) (Dmat * R * Dmatᵀ) X := by
  classical
  rw [← opNormSq_mul_left_right, opNormSq_eq_frobeniusNorm_sq hB.posSemidef hR]
  refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
  intro hF0
  set M := R * Dmatᵀ
  have hMt : Mᵀ = M := hermitian_transpose_eq_self hM_psd.isHermitian
  have hRt : Rᵀ = R := hermitian_transpose_eq_self hR.isHermitian
  have hBt : Bᵀ = B := hermitian_transpose_eq_self hB.isHermitian
  have hDR : Dmat * R = M := by
    calc Dmat * R = (R * Dmatᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hRt]
      _ = M := hMt
  have hBC : B * C = M := by
    calc B * C = (Cᵀ * B)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hBt]
      _ = Mᵀ := by rw [← hcompat]
      _ = M := hMt
  have hMXM : M * X * M = 0 := by
    have hmul := congrArg (fun Z ↦ CFC.sqrt B * Z * CFC.sqrt R) hF0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hmul
    calc M * X * M = (B * C) * X * (Dmat * R) := by rw [hBC, hDR]
      _ = (CFC.sqrt B * CFC.sqrt B) * C * X * Dmat * (CFC.sqrt R * CFC.sqrt R) := by
            rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg,
              CFC.sqrt_mul_sqrt_self R hR.nonneg]
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt B * (CFC.sqrt B * (C * X * Dmat) * CFC.sqrt R) * CFC.sqrt R := by
            simp only [Matrix.mul_assoc]
      _ = 0 := hmul
  have hne_entry : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hM_ne (Matrix.ext h)
  obtain ⟨i₀, j₀, hij⟩ := hne_entry
  let v : ι → ℝ := Pi.single j₀ 1
  have hMv_ne : M *ᵥ v ≠ 0 := fun h0 ↦ hij <| by
    have hi := congrFun h0 i₀
    simpa [v, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hpos : 0 < (M *ᵥ v) ⬝ᵥ X *ᵥ (M *ᵥ v) := by
    simpa only [star_trivial] using hX.dotProduct_mulVec_pos hMv_ne
  have hzero : (M *ᵥ v) ⬝ᵥ X *ᵥ (M *ᵥ v) = 0 := by
    rw [← dotProduct_transpose_mul_mul_mulVec, hMt, hMXM, Matrix.zero_mulVec, dotProduct_zero]
  linarith

variable [DecidableEq ι]

/-- On a probability space, for compatible matrices `C, Dmat` satisfying `R * Dmatᵀ = Cᵀ * B`
symmetric PSD and nonzero with `B.PosDef`, `R.PosSemidef`, and a.s. positive definite `Ahat` with
entrywise $L^2$ inverse, the denominator
$\mathbb{E}[\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{C}^T \mathbf{B} \mathbf{C},
\mathbf{D} \mathbf{R} \mathbf{D}^T}]$ in Theorem 5.1 is strictly positive. -/
theorem integral_opNormSq_compat_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R B C Dmat : Matrix ι ι ℝ} (hR : R.PosSemidef) (hB : B.PosDef)
    (hcompat : R * Dmatᵀ = Cᵀ * B) (hM_psd : (R * Dmatᵀ).PosSemidef) (hM_ne : R * Dmatᵀ ≠ 0)
    {Ahat : Ω → Matrix ι ι ℝ} (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ) :
    0 < ∫ ω, opNormSq (Cᵀ * B * C) (Dmat * R * Dmatᵀ) (Ahat ω)⁻¹ ∂μ := by
  let F : Ω → Matrix ι ι ℝ := fun ω ↦
    CFC.sqrt B * (C * (Ahat ω)⁻¹ * Dmat) * CFC.sqrt R
  have hpt_eq : (fun ω ↦ opNormSq (Cᵀ * B * C) (Dmat * R * Dmatᵀ) (Ahat ω)⁻¹) =
      fun ω ↦ ‖F ω‖ ^ 2 := funext fun ω ↦ by
    rw [← opNormSq_mul_left_right, opNormSq_eq_frobeniusNorm_sq hB.posSemidef hR]
  have hden_int : Integrable (fun ω ↦ opNormSq (Cᵀ * B * C) (Dmat * R * Dmatᵀ) (Ahat ω)⁻¹) μ := by
    rw [hpt_eq]
    have hF_memLp := memLp_left_mul_right (memLp_left_mul_right hAhat_inv_memLp C Dmat)
      (CFC.sqrt B) (CFC.sqrt R)
    have hFtF := fun i j ↦ integrable_transpose_mul_mul_of_memLp (1 : Matrix ι ι ℝ)
      hF_memLp hF_memLp i j
    simp_rw [frobeniusNorm_sq_eq_trace_transpose_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_one] at hFtF ⊢
    exact integrable_finsetSum _ fun i _ ↦ hFtF i i
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < opNormSq (Cᵀ * B * C) (Dmat * R * Dmatᵀ) (Ahat ω)⁻¹ :=
    hAhat_ae.mono fun ω hω ↦ opNormSq_compat_pos_of_posDef hR hB hcompat hM_psd hM_ne hω.inv
  rw [integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) hden_int]
  set S : Set Ω := Function.support fun ω ↦ opNormSq (Cᵀ * B * C) (Dmat * R * Dmatᵀ) (Ahat ω)⁻¹
  have hcompl : μ Sᶜ = 0 := by
    rw [ae_iff] at hpos_ae
    refine measure_mono_null (fun ω hω ↦ ?_) hpos_ae
    simp only [S, Set.mem_compl_iff, Function.mem_support, not_not] at hω
    change ¬0 < opNormSq (Cᵀ * B * C) (Dmat * R * Dmatᵀ) (Ahat ω)⁻¹
    rw [hω]; exact lt_irrefl 0
  have h1 : (1 : ENNReal) ≤ μ S := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ S + μ Sᶜ := by simpa only [Set.union_compl_self] using measure_union_le S Sᶜ
      _ = μ S := by rw [hcompl, add_zero]
  exact lt_of_lt_of_le zero_lt_one h1

private lemma inv_sqrt_mul_inv_sqrt_eq_inv' {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  let _ : Invertible A := hA.isUnit.invertible
  symm
  apply Matrix.inv_eq_right_inv
  calc A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
      = (CFC.sqrt A * CFC.sqrt A) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) := by
          rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    _ = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]

/-- **Operator Shifting in Operator Inner Product Norms** (Theorem 5.1,
`ex_article.tex:490-565`):
Under the assumptions of Section 3 (`A` positive definite, `Ahat` a.s. positive definite with
$\mathbb{E}[\hat{\mathbf{A}}] \preceq \mathbf{A}$ and entrywise $L^2$ inverse), square-integrable
prior `P` with autocorrelation $\mathbf{R} = \mathrm{autoCorMatrix}(P)$, positive definite norm
matrix `B`, and any matrices `C, Dmat` satisfying the compatibility conditions
$\mathbf{R}\mathbf{D}^T = \mathbf{C}^T \mathbf{B} \succeq \mathbf{0}$ and
$\mathbf{R}\mathbf{D}^T \neq \mathbf{0}$, the operator shift
$\hat{\mathbf{K}} = \mathbf{C} \hat{\mathbf{A}}^{-1} \mathbf{D}$ has optimal shift factor
$\beta^* = \mathrm{optAugFacBayes}$ satisfying:
$$0 \le \frac{\mathcal{E}_{\mathbf{C}^T\mathbf{B}, \mathbf{R}\mathbf{D}^T}(\hat{\mathbf{A}}^{-1})}
{\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{C}^T\mathbf{B}\mathbf{C},
\mathbf{D}\mathbf{R}\mathbf{D}^T}}
\le \beta^* \le
\sqrt{\frac{\mathcal{E}_{\mathbf{B}, \mathbf{R}}(\hat{\mathbf{A}}^{-1})}
{\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{C}^T\mathbf{B}\mathbf{C},
\mathbf{D}\mathbf{R}\mathbf{D}^T}}},$$
minimizing `bayesError` (equivalently `opMSE`), and achieving the relative error reduction bound.
-/
theorem full_operator_augmentation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) μ)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hle : expectedMatrix μ Ahat ≤ A)
    {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {C Dmat : Matrix ι ι ℝ}
    (hcompat : autoCorMatrix P * Dmatᵀ = Cᵀ * B)
    (hM_psd : (autoCorMatrix P * Dmatᵀ).PosSemidef)
    (hM_ne : autoCorMatrix P * Dmatᵀ ≠ 0) :
    let R := autoCorMatrix P
    let Khat : Ω → Matrix ι ι ℝ := fun ω ↦ C * (Ahat ω)⁻¹ * Dmat
    let den : ℝ := ∫ ω, opNormSq (Cᵀ * B * C) (Dmat * R * Dmatᵀ) (Ahat ω)⁻¹ ∂μ
    let errM : ℝ := opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ (Cᵀ * B) (R * Dmatᵀ)
    let err0 : ℝ := opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ B R
    let β_opt : ℝ := optAugFacBayes P μ Ahat Khat A B
    0 < den ∧
      0 ≤ errM / den ∧
      errM / den ≤ β_opt ∧
      β_opt ≤ Real.sqrt (err0 / den) ∧
      IsLeast (Set.range fun beta ↦ bayesError P μ Ahat Khat A B beta)
        (bayesError P μ Ahat Khat A B β_opt) ∧
      IsGreatest
        (Set.range fun beta ↦
          (bayesError P μ Ahat Khat A B 0 - bayesError P μ Ahat Khat A B beta) /
            bayesError P μ Ahat Khat A B 0)
        ((bayesError P μ Ahat Khat A B 0 - bayesError P μ Ahat Khat A B β_opt) /
          bayesError P μ Ahat Khat A B 0) ∧
      errM ^ 2 / (den * err0) ≤
        (err0 - opMSE μ (fun ω ↦ augInverse (Ahat ω) (Khat ω) β_opt) A⁻¹ B R) / err0 := by
  intro R Khat den errM err0 β_opt
  set M := R * Dmatᵀ
  have hR_psd := posSemidef_autoCorMatrix hP
  have hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) μ := fun i j ↦
    (hAhat_inv_memLp i j).integrable one_le_two
  have hKhat_memLp := memLp_left_mul_right hAhat_inv_memLp C Dmat
  have hdiff_memLp : ∀ i j, MemLp (fun ω ↦ ((Ahat ω)⁻¹ - A⁻¹) i j) 2 μ := fun i j ↦
    (hAhat_inv_memLp i j).sub (memLp_const _)
  have hden_pos : 0 < den :=
    integral_opNormSq_compat_pos hR_psd hB hcompat hM_psd hM_ne hAhat_ae hAhat_inv_memLp
  have hden_eq :
      ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * B * Khat ω * CFC.sqrt R).trace ∂μ = den := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← opNormSq_mul_left_right, opNormSq_def, ← hR_psd.trace_sqrt_mul_mul_sqrt]
    simp only [R, Khat, Matrix.mul_assoc]
  have hden_bayes_pos :
      0 < ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * B * Khat ω * CFC.sqrt R).trace ∂μ := by rwa [hden_eq]
  have hnum_eq_opInner :
      ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂μ =
        ∫ ω, opInner M M (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹) ∂μ := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    calc (CFC.sqrt R * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace
        = opInner B R (Khat ω) ((Ahat ω)⁻¹ - A⁻¹) := by
            rw [opInner_def, ← hR_psd.trace_sqrt_mul_mul_sqrt]
            simp only [R, Matrix.mul_assoc]
      _ = opInner (Cᵀ * B) (R * Dmatᵀ) (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹) :=
            opInner_mul_left_right B R C Dmat (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹)
      _ = opInner M M (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹) := by rw [← hcompat]
  have hcross_int : Integrable (fun ω ↦ opInner M M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹)) μ := by
    have h1 : ∀ i j, Integrable (fun ω ↦ (((Ahat ω)⁻¹ - A⁻¹) * M) i j) μ := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun l _ ↦
        ((hdiff_memLp i l).integrable one_le_two).mul_const (M l j)
    have h2 : ∀ i j, Integrable (fun ω ↦ ((A⁻¹)ᵀ * M * (((Ahat ω)⁻¹ - A⁻¹) * M)) i j) μ :=
      fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun l _ ↦ (h1 l j).const_mul _
    simp only [opInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_assoc]
    exact integrable_finsetSum _ fun i _ ↦ by simpa only [Matrix.mul_assoc] using h2 i i
  have hnormM_int : Integrable (fun ω ↦ opNormSq M M ((Ahat ω)⁻¹ - A⁻¹)) μ := by
    have h1 := fun i j ↦ integrable_transpose_mul_mul_of_memLp M hdiff_memLp hdiff_memLp i j
    have h2 : ∀ i j, Integrable (fun ω ↦
        (((Ahat ω)⁻¹ - A⁻¹)ᵀ * M * ((Ahat ω)⁻¹ - A⁻¹) * M) i j) μ := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun l _ ↦ (h1 i l).mul_const (M l j)
    simp only [opNormSq_def, Matrix.trace, Matrix.diag_apply]
    exact integrable_finsetSum _ fun i _ ↦ h2 i i
  have hcross_nonneg : 0 ≤ ∫ ω, opInner M M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹) ∂μ := by
    have hloewner : A⁻¹ ≤ expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) :=
      loewner_inv_expectation hA hAhat_ae hAhat_int hAhat_inv_int hle
    have hAinv_t : (A⁻¹)ᵀ = A⁻¹ := hermitian_transpose_eq_self hA.inv.isHermitian
    have hMt : Mᵀ = M := hermitian_transpose_eq_self hM_psd.isHermitian
    have hSAinv_t : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
      hermitian_transpose_eq_self
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
    have hdiff_int : ∀ i j, Integrable (fun ω ↦ ((Ahat ω)⁻¹ - A⁻¹) i j) μ := fun i j ↦
      (hAhat_inv_int i j).sub (integrable_const _)
    have hL_int : ∀ i j, Integrable (fun ω ↦ ((A⁻¹ * M) * ((Ahat ω)⁻¹ - A⁻¹)) i j) μ :=
      fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun l _ ↦ (hdiff_int l j).const_mul _
    have hR_int : ∀ i j, Integrable (fun ω ↦ (((A⁻¹ * M) * ((Ahat ω)⁻¹ - A⁻¹)) * M) i j) μ :=
      fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun l _ ↦ (hL_int i l).mul_const _
    have hsub_em : expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹ - A⁻¹) =
        expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹ := by
      have h1 := expectedMatrix_sub hAhat_inv_int (N := fun _ ↦ A⁻¹) (fun _ _ ↦ integrable_const _)
      rwa [expectedMatrix_const] at h1
    have hint_eq : ∫ ω, opInner M M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹) ∂μ =
        (A⁻¹ * M * (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹) * M).trace := by
      have hpt : (fun ω ↦ opInner M M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹)) =
          fun ω ↦ (((A⁻¹ * M) * ((Ahat ω)⁻¹ - A⁻¹)) * M).trace := funext fun ω ↦ by
        simp only [opInner_def, hAinv_t, Matrix.mul_assoc]
      rw [hpt, ← expectedMatrix_trace hR_int, expectedMatrix_mul_right _ M hL_int,
        expectedMatrix_mul_left (A⁻¹ * M) _ hdiff_int, hsub_em]
    rw [hint_eq]
    set Δ := expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹
    have hΔ_psd : Δ.PosSemidef := Matrix.le_iff.mp hloewner
    have htr_conj :
        (A⁻¹ * M * Δ * M).trace =
          ((M * (CFC.sqrt A)⁻¹)ᴴ * Δ * (M * (CFC.sqrt A)⁻¹)).trace := by
      rw [← inv_sqrt_mul_inv_sqrt_eq_inv' hA]
      calc ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ * M * Δ * M).trace
          = ((CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * M * Δ * M)).trace := by simp only [Matrix.mul_assoc]
        _ = ((CFC.sqrt A)⁻¹ * M * Δ * M * (CFC.sqrt A)⁻¹).trace := Matrix.trace_mul_comm _ _
        _ = ((M * (CFC.sqrt A)⁻¹)ᴴ * Δ * (M * (CFC.sqrt A)⁻¹)).trace := by
              rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hSAinv_t, hMt]
              simp only [Matrix.mul_assoc]
    rw [htr_conj]
    exact (hΔ_psd.conjTranspose_mul_mul_same (M * (CFC.sqrt A)⁻¹)).trace_nonneg
  have herrM_eq : errM = ∫ ω, opNormSq M M ((Ahat ω)⁻¹ - A⁻¹) ∂μ := by
    simp only [errM, opMSE_def, M, ← hcompat]
  have herrM_nn : 0 ≤ errM := by
    rw [herrM_eq]
    exact integral_nonneg fun ω ↦ opNormSq_nonneg hM_psd hM_psd _
  have herrM_le_num :
      errM ≤ ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂μ := by
    rw [hnum_eq_opInner, herrM_eq]
    have hpt : (fun ω ↦ opInner M M (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹)) =
        fun ω ↦ opNormSq M M ((Ahat ω)⁻¹ - A⁻¹) + opInner M M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹) :=
      funext fun ω ↦ by
        simp only [opInner_def, opNormSq_def, ← Matrix.trace_add]
        congr 1
        simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
        abel
    rw [hpt, integral_add hnormM_int hcross_int]
    linarith
  have hlow_nn : 0 ≤ errM / den := div_nonneg herrM_nn hden_pos.le
  have hlow_le_opt : errM / den ≤ β_opt := by
    change errM / den ≤ optAugFacBayes P μ Ahat Khat A B
    rw [optAugFacBayes_def, hden_eq]
    exact div_le_div_of_nonneg_right herrM_le_num hden_pos.le
  have hE_eq (beta : ℝ) :
      bayesError P μ Ahat Khat A B beta =
        opMSE μ (fun ω ↦ augInverse (Ahat ω) (Khat ω) beta) A⁻¹ B R :=
    bayesError_eq_opMSE hP (fun i j ↦ integrable_transpose_mul_mul_of_memLp B
      (memLp_augInverse_sub_inv hAhat_inv_memLp hKhat_memLp A beta)
      (memLp_augInverse_sub_inv hAhat_inv_memLp hKhat_memLp A beta) i j)
  have herr0_eq : bayesError P μ Ahat Khat A B 0 = err0 := by
    simpa only [augInverse_zero] using hE_eq 0
  have hopt_eq := bayesError_optAugFacBayes_eq hP (A := A) hB.isHermitian hAhat_inv_memLp
    hKhat_memLp hden_bayes_pos
  have hopt_nn : 0 ≤ bayesError P μ Ahat Khat A B β_opt :=
    bayesError_nonneg P μ Ahat Khat A hB.posSemidef β_opt
  have hopt_le_sqrt : β_opt ≤ Real.sqrt (err0 / den) := by
    refine Real.le_sqrt_of_sq_le ?_
    set num := ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂μ
    have hnum2_le : num ^ 2 / den ≤ err0 := by
      have h1 : 0 ≤ err0 - num ^ 2 / den := by
        rw [← herr0_eq, ← hden_eq, ← hopt_eq]; exact hopt_nn
      linarith
    have hβ_def : β_opt = num / den := by
      change optAugFacBayes P μ Ahat Khat A B = num / den
      rw [optAugFacBayes_def, hden_eq]
    rw [hβ_def, div_pow]
    calc num ^ 2 / den ^ 2 = (num ^ 2 / den) / den := by rw [div_div, ← sq]
      _ ≤ err0 / den := div_le_div_of_nonneg_right hnum2_le hden_pos.le
  have hleast := isLeast_bayesError_optAugFacBayes hP (A := A) hB.isHermitian hAhat_inv_memLp
    hKhat_memLp hden_bayes_pos
  have herr0_nn : 0 ≤ err0 := herr0_eq ▸ bayesError_nonneg P μ Ahat Khat A hB.posSemidef 0
  have hgreatest :
      IsGreatest
        (Set.range fun beta ↦
          (bayesError P μ Ahat Khat A B 0 - bayesError P μ Ahat Khat A B beta) /
            bayesError P μ Ahat Khat A B 0)
        ((bayesError P μ Ahat Khat A B 0 - bayesError P μ Ahat Khat A B β_opt) /
          bayesError P μ Ahat Khat A B 0) := by
    refine ⟨⟨β_opt, rfl⟩, ?_⟩
    rintro _ ⟨beta, rfl⟩
    have hle_b : bayesError P μ Ahat Khat A B β_opt ≤ bayesError P μ Ahat Khat A B beta :=
      hleast.2 ⟨beta, rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_left hle_b _) (herr0_eq ▸ herr0_nn)
  have hrel_red :
      errM ^ 2 / (den * err0) ≤
        (err0 - opMSE μ (fun ω ↦ augInverse (Ahat ω) (Khat ω) β_opt) A⁻¹ B R) / err0 := by
    rw [← hE_eq β_opt, ← herr0_eq, hopt_eq, hden_eq, herr0_eq]
    set num := ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂μ
    have hsub : err0 - (err0 - num ^ 2 / den) = num ^ 2 / den := by ring
    rw [hsub, div_div]
    have hsq : errM ^ 2 ≤ num ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right hsq (mul_nonneg hden_pos.le herr0_nn)
  exact ⟨hden_pos, hlow_nn, hlow_le_opt, hopt_le_sqrt, hleast, hgreatest, hrel_red⟩

/-- **Frobenius-Norm Operator Shifting** (Corollary 5.2, `ex_article.tex:569-579`):
Specializing Theorem 5.1 to the Frobenius norm ($\mathbf{B} = \mathbf{R} = \mathbf{C} =
\mathbf{D} = \mathbf{I}$, shift $\hat{\mathbf{K}} = \hat{\mathbf{A}}^{-1}$), the optimal shift
factor $\beta^* = \mathbb{E}[\mathrm{tr}(\hat{\mathbf{A}}^{-1}(\hat{\mathbf{A}}^{-1} -
\mathbf{A}^{-1}))] / \mathbb{E}[\|\hat{\mathbf{A}}^{-1}\|_F^2]$ satisfies
$$0 \le \frac{\mathcal{E}_F(\hat{\mathbf{A}}^{-1})}{\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|_F^2}
\le \beta^* \le
\sqrt{\frac{\mathcal{E}_F(\hat{\mathbf{A}}^{-1})}{\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|_F^2}}
\le 1$$
and achieves relative Frobenius error reduction at least
$\mathcal{E}_F(\hat{\mathbf{A}}^{-1}) / \mathbb{E}\|\hat{\mathbf{A}}^{-1}\|_F^2$. -/
theorem frobenius_operator_augmentation [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) μ)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hle : expectedMatrix μ Ahat ≤ A) :
    let P : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
    let Khat : Ω → Matrix ι ι ℝ := fun ω ↦ (Ahat ω)⁻¹
    let E_F : ℝ → ℝ := fun beta ↦ ∫ ω, ‖augInverse (Ahat ω) (Khat ω) beta - A⁻¹‖ ^ 2 ∂μ
    let D₀ : ℝ := ∫ ω, ‖(Ahat ω)⁻¹‖ ^ 2 ∂μ
    let β_opt : ℝ := optAugFacBayes P μ Ahat Khat A 1
    0 < D₀ ∧
      β_opt = (∫ ω, ((Ahat ω)⁻¹ * ((Ahat ω)⁻¹ - A⁻¹)).trace ∂μ) / D₀ ∧
      0 ≤ E_F 0 / D₀ ∧
      E_F 0 / D₀ ≤ β_opt ∧
      β_opt ≤ Real.sqrt (E_F 0 / D₀) ∧
      Real.sqrt (E_F 0 / D₀) ≤ 1 ∧
      IsLeast (Set.range E_F) (E_F β_opt) ∧
      IsGreatest (Set.range fun beta ↦ (E_F 0 - E_F beta) / E_F 0)
        ((E_F 0 - E_F β_opt) / E_F 0) ∧
      E_F 0 / D₀ ≤ (E_F 0 - E_F β_opt) / E_F 0 := by
  intro P Khat E_F D₀ β_opt
  have hP : MemLp id 2 P := IsGaussian.memLp_two_id
  have hR1 : autoCorMatrix P = 1 := autoCorMatrix_stdGaussian
  have h1_ne : (1 : Matrix ι ι ℝ) ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h := congrFun (congrFun h0 i₀) i₀
    simp at h
  have hmain := full_operator_augmentation hP hA hAhat_ae hAhat_int hAhat_inv_memLp hle
    Matrix.PosDef.one (C := (1 : Matrix ι ι ℝ)) (Dmat := (1 : Matrix ι ι ℝ))
    (by simp [hR1]) (by rw [hR1, Matrix.transpose_one, Matrix.mul_one]; exact Matrix.PosSemidef.one)
    (by simp [hR1, h1_ne])
  have hKhat_eq : (fun ω ↦ (1 : Matrix ι ι ℝ) * (Ahat ω)⁻¹ * 1) = Khat := funext fun ω ↦ by
    simp [Khat]
  have hEF_eq (beta : ℝ) : bayesError P μ Ahat Khat A 1 beta = E_F beta := by
    have hInt := fun i j ↦ integrable_transpose_mul_mul_of_memLp (1 : Matrix ι ι ℝ)
      (memLp_augInverse_sub_inv hAhat_inv_memLp hAhat_inv_memLp A beta)
      (memLp_augInverse_sub_inv hAhat_inv_memLp hAhat_inv_memLp A beta) i j
    rw [bayesError_eq_opMSE hP hInt, hR1, opMSE_one_one_eq_integral_frobeniusNorm_sq]
  have hD₀_eq : ∫ ω, opNormSq ((1 : Matrix ι ι ℝ)ᵀ * 1 * 1) (1 * autoCorMatrix P * 1ᵀ)
      (Ahat ω)⁻¹ ∂μ = D₀ := by
    simp only [hR1, Matrix.transpose_one, Matrix.mul_one, opNormSq_one_one_eq_frobeniusNorm_sq, D₀]
  have herr0_eq : opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ 1 (autoCorMatrix P) = E_F 0 := by
    rw [hR1, opMSE_one_one_eq_integral_frobeniusNorm_sq]
    simp only [E_F, augInverse_zero]
  have herrM_eq : opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ ((1 : Matrix ι ι ℝ)ᵀ * 1)
      (autoCorMatrix P * 1ᵀ) = E_F 0 := by
    simpa only [Matrix.transpose_one, Matrix.mul_one] using herr0_eq
  have hD₀_pos : 0 < D₀ := hD₀_eq ▸ hmain.1
  have hβ_formula : β_opt = (∫ ω, ((Ahat ω)⁻¹ * ((Ahat ω)⁻¹ - A⁻¹)).trace ∂μ) / D₀ := by
    change optAugFacBayes P μ Ahat Khat A 1 = _
    rw [optAugFacBayes_def, hR1, CFC.sqrt_one]
    congr 1
    · refine integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_)
      dsimp only
      rw [Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
        hermitian_transpose_eq_self hω.inv.isHermitian]
    · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, frobeniusNorm_sq_eq_trace_transpose_mul]
  have hEF0_le_D₀ : E_F 0 ≤ D₀ := by
    have hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) μ := fun i j ↦
      (hAhat_inv_memLp i j).integrable one_le_two
    have hloewner : A⁻¹ ≤ expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) :=
      loewner_inv_expectation hA hAhat_ae hAhat_int hAhat_inv_int hle
    have htr_ge : (A⁻¹ * A⁻¹).trace ≤ (A⁻¹ * expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹)).trace := by
      have hΔ : (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹).PosSemidef :=
        Matrix.le_iff.mp hloewner
      have hSAinv_t : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
        hermitian_transpose_eq_self
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
      have htr_nn : 0 ≤ (A⁻¹ * (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹)).trace := by
        conv_rhs => enter [1, 1]; rw [← inv_sqrt_mul_inv_sqrt_eq_inv' hA]
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        have hconj : ((CFC.sqrt A)⁻¹ * (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹) *
            (CFC.sqrt A)⁻¹).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hSAinv_t] using
            hΔ.conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹
        simpa only [Matrix.mul_assoc] using hconj.trace_nonneg
      rw [Matrix.mul_sub, Matrix.trace_sub] at htr_nn
      linarith
    have hAinv_sq_nn : 0 ≤ (A⁻¹ * A⁻¹).trace := by
      have hAinv_t : (A⁻¹)ᵀ = A⁻¹ := hermitian_transpose_eq_self hA.inv.isHermitian
      conv_rhs => enter [1, 1]; rw [← hAinv_t]
      rw [← frobeniusNorm_sq_eq_trace_transpose_mul]
      exact sq_nonneg _
    have hsq_int : Integrable (fun ω ↦ ‖(Ahat ω)⁻¹‖ ^ 2) μ := by
      simp_rw [frobeniusNorm_sq_eq_trace_transpose_mul]
      have h1 := fun i j ↦ integrable_transpose_mul_mul_of_memLp (1 : Matrix ι ι ℝ)
        hAhat_inv_memLp hAhat_inv_memLp i j
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_one] at h1 ⊢
      exact integrable_finsetSum _ fun i _ ↦ h1 i i
    have hcross_int : Integrable (fun ω ↦ (A⁻¹ * (Ahat ω)⁻¹).trace) μ := by
      have h1 : ∀ i j, Integrable (fun ω ↦ (A⁻¹ * (Ahat ω)⁻¹) i j) μ := fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun l _ ↦ (hAhat_inv_int l j).const_mul _
      simp only [Matrix.trace, Matrix.diag_apply]
      exact integrable_finsetSum _ fun i _ ↦ h1 i i
    have hcross_val : ∫ ω, (A⁻¹ * (Ahat ω)⁻¹).trace ∂μ =
        (A⁻¹ * expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹)).trace := by
      have h1 : ∀ i j, Integrable (fun ω ↦ (A⁻¹ * (Ahat ω)⁻¹) i j) μ := fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun l _ ↦ (hAhat_inv_int l j).const_mul _
      rw [← expectedMatrix_trace h1, expectedMatrix_mul_left A⁻¹ _ hAhat_inv_int]
    have hpt : (fun ω ↦ ‖(Ahat ω)⁻¹ - A⁻¹‖ ^ 2) =ᵐ[μ]
        fun ω ↦ (‖(Ahat ω)⁻¹‖ ^ 2 - 2 * (A⁻¹ * (Ahat ω)⁻¹).trace) + (A⁻¹ * A⁻¹).trace := by
      filter_upwards [hAhat_ae] with ω hω
      have hAinv_t : (A⁻¹)ᵀ = A⁻¹ := hermitian_transpose_eq_self hA.inv.isHermitian
      have hω_t : ((Ahat ω)⁻¹)ᵀ = (Ahat ω)⁻¹ := hermitian_transpose_eq_self hω.inv.isHermitian
      rw [frobeniusNorm_sq_eq_trace_transpose_mul, frobeniusNorm_sq_eq_trace_transpose_mul,
        Matrix.transpose_sub, hω_t, hAinv_t, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_mul_comm (Ahat ω)⁻¹ A⁻¹]
      ring
    have hsub_int : Integrable (fun ω ↦ ‖(Ahat ω)⁻¹‖ ^ 2 - 2 * (A⁻¹ * (Ahat ω)⁻¹).trace) μ :=
      hsq_int.sub (hcross_int.const_mul 2)
    have hEF0_expand : E_F 0 = D₀ - 2 * (A⁻¹ * expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹)).trace +
        (A⁻¹ * A⁻¹).trace := by
      change ∫ ω, ‖augInverse (Ahat ω) (Khat ω) 0 - A⁻¹‖ ^ 2 ∂μ = _
      simp only [augInverse_zero]
      rw [integral_congr_ae hpt, integral_add hsub_int (integrable_const _),
        integral_sub hsq_int (hcross_int.const_mul 2), integral_const_mul, integral_const,
        probReal_univ, one_smul, hcross_val]
    linarith
  have hsqrt_le_one : Real.sqrt (E_F 0 / D₀) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hD₀_pos).mpr hEF0_le_D₀
  have hrel_red : E_F 0 / D₀ ≤ (E_F 0 - E_F β_opt) / E_F 0 := by
    by_cases hE0 : E_F 0 = 0
    · simp [hE0]
    · have hE0_pos : 0 < E_F 0 := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hE0)
      have hraw := hmain.2.2.2.2.2.2
      dsimp only at hraw
      rw [hKhat_eq, hD₀_eq, herr0_eq, herrM_eq, hR1,
        opMSE_one_one_eq_integral_frobeniusNorm_sq] at hraw
      have hsimp : E_F 0 ^ 2 / (D₀ * E_F 0) = E_F 0 / D₀ := by
        field_simp [hD₀_pos.ne', hE0_pos.ne']
      rw [hsimp] at hraw
      simpa only [Matrix.one_mul, Matrix.mul_one] using hraw
  have hleast : IsLeast (Set.range E_F) (E_F β_opt) := by
    have h := hmain.2.2.2.2.1
    simp only [hKhat_eq, hEF_eq] at h
    exact h
  have hgreatest : IsGreatest (Set.range fun beta ↦ (E_F 0 - E_F beta) / E_F 0)
      ((E_F 0 - E_F β_opt) / E_F 0) := by
    have h := hmain.2.2.2.2.2.1
    simp only [hKhat_eq, hEF_eq] at h
    exact h
  refine ⟨hD₀_pos, hβ_formula, ?_, ?_, ?_, hsqrt_le_one, hleast, hgreatest, hrel_red⟩
  · simpa only [hD₀_eq, herrM_eq] using hmain.2.1
  · simpa only [hKhat_eq, hD₀_eq, herrM_eq] using hmain.2.2.1
  · simpa only [hKhat_eq, hD₀_eq, herr0_eq] using hmain.2.2.2.1

/-- When `B = R` (`Khat = R * Ahat⁻¹ * R`), the shifted inverse `augInverse Ahat Khat beta` is
symmetric/Hermitian whenever `Ahat` and `R` are. -/
theorem isHermitian_augInverse_self_weight {Ahat R : Matrix ι ι ℝ}
    (hAhat : Ahat.IsHermitian) (hR : R.IsHermitian) (beta : ℝ) :
    (augInverse Ahat (R * Ahat⁻¹ * R) beta).IsHermitian := by
  rw [augInverse_def]
  have hK : (R * Ahat⁻¹ * R).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
      hermitian_transpose_eq_self hR] using isHermitian_conjTranspose_mul_mul R hAhat.inv
  exact hAhat.inv.sub (hK.smul (IsSelfAdjoint.all beta))

end FullAugmentation

/-! ### Subsection 5.1: Probabilistic Trace Forms and Bootstrap / Monte Carlo Estimators -/

section ProbabilisticTrace

private lemma trace_conjSqrt_mul_inv_mul_inv {W M A : Matrix ι ι ℝ} (hW : W.PosSemidef) :
    let _ : DecidableEq ι := Classical.decEq ι
    ((CFC.sqrt W * M * CFC.sqrt W) * (CFC.sqrt W * (M - A) * CFC.sqrt W)).trace =
      (CFC.sqrt W * (M * W * M) * CFC.sqrt W).trace -
        (CFC.sqrt W * (M * W * A) * CFC.sqrt W).trace := by
  dsimp only; classical
  have hexp : (CFC.sqrt W * M * CFC.sqrt W) * (CFC.sqrt W * (M - A) * CFC.sqrt W) =
      CFC.sqrt W * (M * W * M) * CFC.sqrt W - CFC.sqrt W * (M * W * A) * CFC.sqrt W := by
    calc (CFC.sqrt W * M * CFC.sqrt W) * (CFC.sqrt W * (M - A) * CFC.sqrt W)
        = CFC.sqrt W * (M * (CFC.sqrt W * CFC.sqrt W) * (M - A)) * CFC.sqrt W := by
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt W * (M * W * M) * CFC.sqrt W - CFC.sqrt W * (M * W * A) * CFC.sqrt W := by
            rw [CFC.sqrt_mul_sqrt_self W hW.nonneg]; simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hexp, Matrix.trace_sub]

private lemma quadForm_mul_mul_inv_eq {M W : Matrix ι ι ℝ} (hM : M.IsHermitian) (q : ι → ℝ) :
    quadForm (M * W * M) q = quadForm W (M *ᵥ q) := by
  conv_lhs => enter [1, 1, 1]; rw [← hermitian_transpose_eq_self hM]
  exact quadForm_transpose_mul_mul M W q

private lemma quadForm_mul_mul_eq_dotProduct {M W N : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (q : ι → ℝ) : quadForm (M * W * N) q = (M *ᵥ q) ⬝ᵥ W *ᵥ (N *ᵥ q) := by
  rw [quadForm_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  conv_lhs => enter [1, 2]; rw [← hermitian_transpose_eq_self hM]
  rw [vecMul_transpose]

private lemma memLp_coord_eval {Q : Measure (EuclideanSpace ℝ ι)} (hQ : MemLp id 2 Q) (i : ι) :
    MemLp (fun q : EuclideanSpace ℝ ι ↦ q i) 2 Q :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).comp_memLp' hQ

private lemma bilinear_eq_sum_transpose {M N W : Matrix ι ι ℝ} (q : ι → ℝ) :
    (M *ᵥ q) ⬝ᵥ W *ᵥ (N *ᵥ q) = ∑ i : ι, ∑ j : ι, (Mᵀ * W * N) i j * (q i * q j) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_prod_quadForm_transpose {D : Measure Ω}
    {Q : Measure (EuclideanSpace ℝ ι)}
    {M N : Ω → Matrix ι ι ℝ} (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 D)
    (hN : ∀ i j, MemLp (fun ω ↦ N ω i j) 2 D) (hQ : MemLp id 2 Q) (W : Matrix ι ι ℝ) :
    Integrable (fun p : Ω × EuclideanSpace ℝ ι ↦
      (M p.1 *ᵥ p.2.ofLp) ⬝ᵥ W *ᵥ (N p.1 *ᵥ p.2.ofLp)) (D.prod Q) := by
  simp_rw [bilinear_eq_sum_transpose]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  exact (integrable_transpose_mul_mul_of_memLp W hM hN i j).mul_prod
    ((memLp_coord_eval hQ i).integrable_mul (memLp_coord_eval hQ j))

private lemma integral_indep_bilinear_eq_iterated {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {D : Measure Ω}
    {Q : Measure (EuclideanSpace ℝ ι)} {X : Ω' → Ω} {q : Ω' → EuclideanSpace ℝ ι}
    {M N : Ω → Matrix ι ι ℝ} (hM_int : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 D)
    (hN_int : ∀ i j, MemLp (fun ω ↦ N ω i j) 2 D) (hQ_mem : MemLp id 2 Q)
    (hX_meas : AEMeasurable X ν) (hq_meas : AEMeasurable q ν)
    (hX_law : ν.map X = D) (hq_law : ν.map q = Q) (hIndep : X ⟂ᵢ[ν] q) (W : Matrix ι ι ℝ) :
    Integrable (fun ω' ↦ (M (X ω') *ᵥ (q ω').ofLp) ⬝ᵥ W *ᵥ (N (X ω') *ᵥ (q ω').ofLp)) ν ∧
      ∫ ω', (M (X ω') *ᵥ (q ω').ofLp) ⬝ᵥ W *ᵥ (N (X ω') *ᵥ (q ω').ofLp) ∂ν =
        ∫ ω, ∫ v : EuclideanSpace ℝ ι, (M ω *ᵥ v.ofLp) ⬝ᵥ W *ᵥ (N ω *ᵥ v.ofLp) ∂Q ∂D := by
  have hpt : (fun ω' ↦ (M (X ω') *ᵥ (q ω').ofLp) ⬝ᵥ W *ᵥ (N (X ω') *ᵥ (q ω').ofLp)) =
      fun ω' ↦ ∑ i : ι, ∑ j : ι, ((M (X ω'))ᵀ * W * N (X ω')) i j * (q ω' i * q ω' j) :=
    funext fun ω' ↦ bilinear_eq_sum_transpose _
  have hf_int := fun i j ↦ integrable_transpose_mul_mul_of_memLp W hM_int hN_int i j
  have hg_int : ∀ i j, Integrable (fun v : EuclideanSpace ℝ ι ↦ v i * v j) Q := fun i j ↦
    (memLp_coord_eval hQ_mem i).integrable_mul (memLp_coord_eval hQ_mem j)
  have hterm_int : ∀ i j, Integrable (fun ω' ↦
      ((M (X ω'))ᵀ * W * N (X ω')) i j * (q ω' i * q ω' j)) ν := fun i j ↦ by
    let f : Ω → ℝ := fun ω ↦ ((M ω)ᵀ * W * N ω) i j
    let g : EuclideanSpace ℝ ι → ℝ := fun v ↦ v i * v j
    have hfX : Integrable (f ∘ X) ν :=
      (integrable_map_measure (hX_law ▸ (hf_int i j).1) hX_meas).mp (hX_law ▸ hf_int i j)
    have hgq : Integrable (g ∘ q) ν :=
      (integrable_map_measure (hq_law ▸ (hg_int i j).1) hq_meas).mp (hq_law ▸ hg_int i j)
    exact (hIndep.comp₀ hX_meas hq_meas (hX_law ▸ (hf_int i j).1).aemeasurable
      (hq_law ▸ (hg_int i j).1).aemeasurable).integrable_mul hfX hgq
  refine ⟨by rw [hpt]; exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hterm_int i j, ?_⟩
  rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
  have hsum : ∑ i : ι, ∫ ω', ∑ j : ι,
        ((M (X ω'))ᵀ * W * N (X ω')) i j * (q ω' i * q ω' j) ∂ν =
      ∑ i : ι, ∑ j : ι,
        (∫ ω, ((M ω)ᵀ * W * N ω) i j ∂D) * (∫ v : EuclideanSpace ℝ ι, v i * v j ∂Q) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hind := hIndep.integral_fun_comp_mul_comp hX_meas hq_meas
      (hX_law ▸ (hf_int i j).1) (hq_law ▸ (hg_int i j).1)
    rw [hind, ← hX_law, ← hq_law,
      integral_map hX_meas (hX_law ▸ (hf_int i j).1),
      integral_map hq_meas (hq_law ▸ (hg_int i j).1)]
  have hrhs : (fun ω ↦ ∫ v : EuclideanSpace ℝ ι, (M ω *ᵥ v.ofLp) ⬝ᵥ W *ᵥ (N ω *ᵥ v.ofLp) ∂Q) =
      fun ω ↦ ∑ i : ι, ∑ j : ι,
        ((M ω)ᵀ * W * N ω) i j * ∫ v : EuclideanSpace ℝ ι, v i * v j ∂Q := funext fun ω ↦ by
    simp_rw [bilinear_eq_sum_transpose]
    have hinner_int (i : ι) : Integrable (fun v : EuclideanSpace ℝ ι ↦
        ∑ j : ι, ((M ω)ᵀ * W * N ω) i j * (v i * v j)) Q :=
      integrable_finsetSum _ fun j _ ↦ (hg_int i j).const_mul _
    rw [integral_finsetSum _ fun i _ ↦ hinner_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hg_int i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hsum, hrhs, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hf_int i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hf_int i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_mul_const _ _).symm

private lemma sum_indep_bilinear_expectation {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {D : Measure Ω}
    {Q : Measure (EuclideanSpace ℝ ι)} {M N : Ω → Matrix ι ι ℝ}
    (hM_int : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 D) (hN_int : ∀ i j, MemLp (fun ω ↦ N ω i j) 2 D)
    (hQ_mem : MemLp id 2 Q) {K : ℕ} (hK : 0 < K)
    {X : Fin K → Ω' → Ω} {q : Fin K → Ω' → EuclideanSpace ℝ ι}
    (hX_meas : ∀ i, AEMeasurable (X i) ν) (hq_meas : ∀ i, AEMeasurable (q i) ν)
    (hX_law : ∀ i, ν.map (X i) = D) (hq_law : ∀ i, ν.map (q i) = Q)
    (hIndep : ∀ i, X i ⟂ᵢ[ν] q i) (W : Matrix ι ι ℝ) :
    Integrable (fun ω' ↦
        ∑ i : Fin K, (M (X i ω') *ᵥ (q i ω').ofLp) ⬝ᵥ W *ᵥ (N (X i ω') *ᵥ (q i ω').ofLp)) ν ∧
      (K : ℝ)⁻¹ * ∫ ω',
          ∑ i : Fin K, (M (X i ω') *ᵥ (q i ω').ofLp) ⬝ᵥ W *ᵥ (N (X i ω') *ᵥ (q i ω').ofLp) ∂ν =
        ∫ ω, ∫ v : EuclideanSpace ℝ ι, (M ω *ᵥ v.ofLp) ⬝ᵥ W *ᵥ (N ω *ᵥ v.ofLp) ∂Q ∂D := by
  have hterm (i : Fin K) := integral_indep_bilinear_eq_iterated hM_int hN_int hQ_mem
    (hX_meas i) (hq_meas i) (hX_law i) (hq_law i) (hIndep i) W
  refine ⟨integrable_finsetSum _ fun i _ ↦ (hterm i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (hterm i).1]
  simp_rw [fun i ↦ (hterm i).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hK.ne')]

variable [DecidableEq ι]

/-- General probabilistic trace formula for `optAugFacBayes` (Section 8, `ex_article.tex:689`):
for any square-integrable probe distribution `Q` with autocorrelation `autoCorMatrix Q =
autoCorMatrix P` (for example $\mathcal{N}(\mathbf{0}, \mathbf{R})$),
$\beta^* = \mathbb{E}[\langle \hat{\mathbf{K}} \hat{\mathbf{q}}, (\hat{\mathbf{A}}^{-1} -
\mathbf{A}^{-1}) \hat{\mathbf{q}} \rangle_{\mathbf{B}}] /
\mathbb{E}[\|\hat{\mathbf{K}} \hat{\mathbf{q}}\|_{\mathbf{B}}^2]$. -/
theorem optAugFacBayes_eq_general_probTrace {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} {A B : Matrix ι ι ℝ} {Ahat Khat : Ω → Matrix ι ι ℝ}
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    (hQ : autoCorMatrix Q = autoCorMatrix P) :
    optAugFacBayes P D Ahat Khat A B =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
        (Khat ω *ᵥ q.ofLp) ⬝ᵥ B *ᵥ (((Ahat ω)⁻¹ - A⁻¹) *ᵥ q.ofLp) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm B (Khat ω *ᵥ q.ofLp) ∂Q ∂D) := by
  have hR := posSemidef_autoCorMatrix hP
  rw [optAugFacBayes_def]
  congr 1
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) *
        CFC.sqrt (autoCorMatrix P) =
      CFC.sqrt (autoCorMatrix P) * ((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *
        CFC.sqrt (autoCorMatrix P) by simp only [Matrix.mul_assoc],
      trace_conjSqrt_mul_eq_integral_quadForm hR hQ_mem hQ]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [quadForm_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show CFC.sqrt (autoCorMatrix P) * (Khat ω)ᵀ * B * Khat ω *
        CFC.sqrt (autoCorMatrix P) =
      CFC.sqrt (autoCorMatrix P) * ((Khat ω)ᵀ * B * Khat ω) *
        CFC.sqrt (autoCorMatrix P) by simp only [Matrix.mul_assoc],
      trace_conjSqrt_mul_eq_integral_quadForm hR hQ_mem hQ]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [quadForm_transpose_mul_mul]

/-- Iterated probabilistic trace formula for `optAugFacBayes` (Section 8, specialized to
$\hat{\mathbf{K}} = \mathbf{R}\hat{\mathbf{A}}^{-1}\mathbf{B}$), for any square-integrable probe
distributions `Q₁` with autocorrelation `W = R * B` and `Q₂` with autocorrelation `B * W`. -/
theorem optAugFacBayes_eq_probTrace_iterated {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsFiniteMeasure D] {A : Matrix ι ι ℝ} {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hcomm : autoCorMatrix P * B = B * autoCorMatrix P)
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ ι)} (hQ₁_mem : MemLp id 2 Q₁) (hQ₂_mem : MemLp id 2 Q₂)
    (hQ₁ : autoCorMatrix Q₁ = autoCorMatrix P * B)
    (hQ₂ : autoCorMatrix Q₂ = B * (autoCorMatrix P * B)) :
    let R := autoCorMatrix P
    let W := R * B
    optAugFacBayes P D Ahat (fun ω ↦ R * (Ahat ω)⁻¹ * B) A B =
      ((∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm W ((Ahat ω)⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D) -
        ∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ((Ahat ω)⁻¹ *ᵥ q.ofLp) ⬝ᵥ W *ᵥ (A⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D) /
      ∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm (R * W) ((Ahat ω)⁻¹ *ᵥ q.ofLp) ∂Q₂ ∂D := by
  intro R W
  have hR := posSemidef_autoCorMatrix hP
  have hW := posSemidef_mul_of_commute hR hB hcomm
  have hBW := posSemidef_mul_of_commute hB hW (by
    calc B * W = B * R * B := (Matrix.mul_assoc _ _ _).symm
      _ = W * B := by rw [← hcomm])
  have hnum1_int : Integrable (fun ω ↦ (CFC.sqrt W * ((Ahat ω)⁻¹ * W * (Ahat ω)⁻¹) *
      CFC.sqrt W).trace) D := by
    have htr : (fun ω ↦ (CFC.sqrt W * ((Ahat ω)⁻¹ * W * (Ahat ω)⁻¹) * CFC.sqrt W).trace) =
        fun ω ↦ ((CFC.sqrt W * (Ahat ω)⁻¹ * CFC.sqrt W) *
          (CFC.sqrt W * (Ahat ω)⁻¹ * CFC.sqrt W)).trace := funext fun ω ↦ by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt W) (CFC.sqrt W),
        CFC.sqrt_mul_sqrt_self W hW.nonneg]
    rw [htr]
    have hM := memLp_left_mul_right hAhat_inv_memLp (CFC.sqrt W) (CFC.sqrt W)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hM i k).integrable_mul (hM k i)
  have hnum2_int : Integrable (fun ω ↦ (CFC.sqrt W * ((Ahat ω)⁻¹ * W * A⁻¹) *
      CFC.sqrt W).trace) D := by
    have hM := memLp_left_mul_right hAhat_inv_memLp (CFC.sqrt W) (W * A⁻¹ * CFC.sqrt W)
    simp only [Matrix.trace, Matrix.diag_apply]
    exact integrable_finsetSum _ fun i _ ↦ by
      simpa only [Matrix.mul_assoc] using (hM i i).integrable one_le_two
  have hnum_lhs :
      ∫ ω, (CFC.sqrt R * (R * (Ahat ω)⁻¹ * B)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂D =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm W ((Ahat ω)⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D) -
        ∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ((Ahat ω)⁻¹ *ᵥ q.ofLp) ⬝ᵥ W *ᵥ (A⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D := by
    have hcongr :
        ∫ ω, (CFC.sqrt R * (R * (Ahat ω)⁻¹ * B)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹) *
            CFC.sqrt R).trace ∂D =
        ∫ ω, ((CFC.sqrt W * ((Ahat ω)⁻¹ * W * (Ahat ω)⁻¹) * CFC.sqrt W).trace -
          (CFC.sqrt W * ((Ahat ω)⁻¹ * W * A⁻¹) * CFC.sqrt W).trace) ∂D :=
      integral_congr_ae (hAhat_ae.mono fun ω hω ↦ by
        dsimp only
        rw [num_integrand_eq_conjW_aux hR.isHermitian hB.isHermitian hω.inv.isHermitian
          (CFC.sqrt_mul_sqrt_self R hR.nonneg) (CFC.sqrt_mul_sqrt_self W hW.nonneg),
          trace_conjSqrt_mul_inv_mul_inv hW])
    rw [hcongr, integral_sub hnum1_int hnum2_int]
    congr 1
    · refine integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_)
      dsimp only; rw [trace_conjSqrt_mul_eq_integral_quadForm hW hQ₁_mem hQ₁]
      exact integral_congr_ae (.of_forall fun q ↦ quadForm_mul_mul_inv_eq hω.inv.isHermitian q.ofLp)
    · refine integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_)
      dsimp only; rw [trace_conjSqrt_mul_eq_integral_quadForm hW hQ₁_mem hQ₁]
      exact integral_congr_ae (.of_forall fun q ↦
        quadForm_mul_mul_eq_dotProduct hω.inv.isHermitian q.ofLp)
  have hden_lhs :
      ∫ ω, (CFC.sqrt R * (R * (Ahat ω)⁻¹ * B)ᵀ * B * (R * (Ahat ω)⁻¹ * B) * CFC.sqrt R).trace ∂D =
      ∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm (R * W) ((Ahat ω)⁻¹ *ᵥ q.ofLp) ∂Q₂ ∂D := by
    refine integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_)
    dsimp only
    have htr1 :
        (CFC.sqrt R * (R * (Ahat ω)⁻¹ * B)ᵀ * B * (R * (Ahat ω)⁻¹ * B) * CFC.sqrt R).trace =
        (CFC.sqrt (B * W) * ((Ahat ω)⁻¹ * (R * W) * (Ahat ω)⁻¹) * CFC.sqrt (B * W)).trace := by
      rw [trace_khat_sq_eq_BW_RW hR.isHermitian hB.isHermitian hω.inv.isHermitian hcomm
        (CFC.sqrt_mul_sqrt_self R hR.nonneg), hBW.trace_sqrt_mul_mul_sqrt]
      calc ((B * W) * (Ahat ω)⁻¹ * (R * W) * (Ahat ω)⁻¹).trace
          = ((B * W) * ((Ahat ω)⁻¹ * (R * W) * (Ahat ω)⁻¹)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Ahat ω)⁻¹ * (R * W) * (Ahat ω)⁻¹ * (B * W)).trace := Matrix.trace_mul_comm _ _
    rw [htr1, trace_conjSqrt_mul_eq_integral_quadForm hBW hQ₂_mem hQ₂]
    exact integral_congr_ae (.of_forall fun q ↦ quadForm_mul_mul_inv_eq hω.inv.isHermitian q.ofLp)
  rw [optAugFacBayes_def, hnum_lhs, hden_lhs]

/-- Product-measure probabilistic trace formula for `optAugFacBayes` (`\label{sec:genaugalg}`,
line 519) over `D.prod Q₁` and `D.prod Q₂`. -/
theorem optAugFacBayes_eq_probTrace_prod {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsProbabilityMeasure D] {A : Matrix ι ι ℝ}
    {Ahat : Ω → Matrix ι ι ℝ} (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hcomm : autoCorMatrix P * B = B * autoCorMatrix P)
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁_mem : MemLp id 2 Q₁) (hQ₂_mem : MemLp id 2 Q₂)
    (hQ₁ : autoCorMatrix Q₁ = autoCorMatrix P * B)
    (hQ₂ : autoCorMatrix Q₂ = B * (autoCorMatrix P * B)) :
    let R := autoCorMatrix P
    let W := R * B
    optAugFacBayes P D Ahat (fun ω ↦ R * (Ahat ω)⁻¹ * B) A B =
      ((∫ p : Ω × EuclideanSpace ℝ ι,
          quadForm W ((Ahat p.1)⁻¹ *ᵥ p.2.ofLp) ∂(D.prod Q₁)) -
        ∫ p : Ω × EuclideanSpace ℝ ι,
          ((Ahat p.1)⁻¹ *ᵥ p.2.ofLp) ⬝ᵥ W *ᵥ (A⁻¹ *ᵥ p.2.ofLp) ∂(D.prod Q₁)) /
      ∫ p : Ω × EuclideanSpace ℝ ι,
        quadForm (R * W) ((Ahat p.1)⁻¹ *ᵥ p.2.ofLp) ∂(D.prod Q₂) := by
  intro R W
  rw [optAugFacBayes_eq_probTrace_iterated hP hAhat_ae hAhat_inv_memLp hB hcomm
    hQ₁_mem hQ₂_mem hQ₁ hQ₂]
  have hint1 : Integrable (fun p : Ω × EuclideanSpace ℝ ι ↦
      quadForm W ((Ahat p.1)⁻¹ *ᵥ p.2.ofLp)) (D.prod Q₁) := by
    simpa only [quadForm_def] using
      integrable_prod_quadForm_transpose hAhat_inv_memLp hAhat_inv_memLp hQ₁_mem W
  have hint2 := integrable_prod_quadForm_transpose hAhat_inv_memLp
    (N := fun _ ↦ A⁻¹) (fun _ _ ↦ memLp_const _) hQ₁_mem W
  have hint3 : Integrable (fun p : Ω × EuclideanSpace ℝ ι ↦
      quadForm (R * W) ((Ahat p.1)⁻¹ *ᵥ p.2.ofLp)) (D.prod Q₂) := by
    simpa only [quadForm_def] using
      integrable_prod_quadForm_transpose hAhat_inv_memLp hAhat_inv_memLp hQ₂_mem (R * W)
  rw [integral_prod _ hint1, integral_prod _ hint2, integral_prod _ hint3]

/-- Centered Gaussian specialization of `optAugFacBayes_eq_probTrace_prod` (`\label{sec:genaugalg}`,
line 519), using `multivariateGaussian 0 (R * B)` and `multivariateGaussian 0 (B * (R * B))`. -/
theorem optAugFacBayes_eq_gaussian_probTrace {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsProbabilityMeasure D] {A : Matrix ι ι ℝ}
    {Ahat : Ω → Matrix ι ι ℝ} (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hcomm : autoCorMatrix P * B = B * autoCorMatrix P) :
    let R := autoCorMatrix P
    let W := R * B
    let Q₁ := multivariateGaussian (0 : EuclideanSpace ℝ ι) W
    let Q₂ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (B * W)
    optAugFacBayes P D Ahat (fun ω ↦ R * (Ahat ω)⁻¹ * B) A B =
      ((∫ p : Ω × EuclideanSpace ℝ ι,
          quadForm W ((Ahat p.1)⁻¹ *ᵥ p.2.ofLp) ∂(D.prod Q₁)) -
        ∫ p : Ω × EuclideanSpace ℝ ι,
          ((Ahat p.1)⁻¹ *ᵥ p.2.ofLp) ⬝ᵥ W *ᵥ (A⁻¹ *ᵥ p.2.ofLp) ∂(D.prod Q₁)) /
      ∫ p : Ω × EuclideanSpace ℝ ι,
        quadForm (R * W) ((Ahat p.1)⁻¹ *ᵥ p.2.ofLp) ∂(D.prod Q₂) := by
  intro R W Q₁ Q₂
  have hR := posSemidef_autoCorMatrix hP
  have hW := posSemidef_mul_of_commute hR hB hcomm
  have hBW := posSemidef_mul_of_commute hB hW (by
    calc B * W = B * R * B := (Matrix.mul_assoc _ _ _).symm
      _ = W * B := by rw [← hcomm])
  exact optAugFacBayes_eq_probTrace_prod hP hAhat_ae hAhat_inv_memLp hB hcomm
    IsGaussian.memLp_two_id IsGaussian.memLp_two_id
    (autoCorMatrix_multivariateGaussian_zero hW) (autoCorMatrix_multivariateGaussian_zero hBW)

/-- Bootstrap semi-Bayesian augmentation factor $\beta_{\mathrm{boot}}^*(\hat{\mathbf{A}})$
(line 523), replacing $\mathbf{A}$ with observed $\mathbf{A}_0$ and $\mathcal{D}$ with a
bootstrap distribution `D_boot`. -/
@[expose] def semiBayesianBootstrapAugFac (D_boot : Measure Ω) (Ahat_boot : Ω → Matrix ι ι ℝ)
    (A₀ R B : Matrix ι ι ℝ) (Q₁ Q₂ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  let W := R * B
  ((∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm W ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D_boot) -
    ∫ ω, ∫ q : EuclideanSpace ℝ ι,
      ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ⬝ᵥ W *ᵥ (A₀⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D_boot) /
  ∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm (R * W) ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ∂Q₂ ∂D_boot

/-- Definitional expansion of `semiBayesianBootstrapAugFac`. -/
theorem semiBayesianBootstrapAugFac_def (D_boot : Measure Ω) (Ahat_boot : Ω → Matrix ι ι ℝ)
    (A₀ R B : Matrix ι ι ℝ) (Q₁ Q₂ : Measure (EuclideanSpace ℝ ι)) :
    semiBayesianBootstrapAugFac D_boot Ahat_boot A₀ R B Q₁ Q₂ =
      ((∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm (R * B) ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D_boot) -
        ∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ⬝ᵥ (R * B) *ᵥ (A₀⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D_boot) /
      ∫ ω, ∫ q : EuclideanSpace ℝ ι,
        quadForm (R * (R * B)) ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ∂Q₂ ∂D_boot := rfl

/-- When `Q₁` and `Q₂` have autocorrelations `R * B` and `B * (R * B)`,
`semiBayesianBootstrapAugFac` equals `optAugFacBayes` under the bootstrap distribution `D_boot`
and base matrix `A₀`. -/
theorem semiBayesianBootstrapAugFac_eq_optAugFacBayes {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) {D_boot : Measure Ω} [IsFiniteMeasure D_boot] {A₀ : Matrix ι ι ℝ}
    {Ahat_boot : Ω → Matrix ι ι ℝ} (hAhat_ae : ∀ᵐ ω ∂D_boot, (Ahat_boot ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat_boot ω)⁻¹ i j) 2 D_boot)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hcomm : autoCorMatrix P * B = B * autoCorMatrix P)
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ ι)} (hQ₁_mem : MemLp id 2 Q₁) (hQ₂_mem : MemLp id 2 Q₂)
    (hQ₁ : autoCorMatrix Q₁ = autoCorMatrix P * B)
    (hQ₂ : autoCorMatrix Q₂ = B * (autoCorMatrix P * B)) :
    semiBayesianBootstrapAugFac D_boot Ahat_boot A₀ (autoCorMatrix P) B Q₁ Q₂ =
      optAugFacBayes P D_boot Ahat_boot (fun ω ↦ autoCorMatrix P * (Ahat_boot ω)⁻¹ * B) A₀ B := by
  rw [semiBayesianBootstrapAugFac_def]
  exact (optAugFacBayes_eq_probTrace_iterated hP hAhat_ae hAhat_inv_memLp hB hcomm
    hQ₁_mem hQ₂_mem hQ₁ hQ₂).symm

/-- Monte Carlo estimator $\hat{\beta}_{\mathrm{boot}}^*(\hat{\mathbf{A}})$
(`\label{sec:genaugalg}`, line 527) using `M` bootstrap matrix samples and probe vectors. -/
@[expose] def semiBayesianMonteCarloAugFac {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_num q_den : Fin M → EuclideanSpace ℝ ι) (A₀ R B : Matrix ι ι ℝ) : ℝ :=
  let W := R * B
  ((∑ i : Fin M, quadForm W ((Ahat_samples i)⁻¹ *ᵥ (q_num i).ofLp)) -
    ∑ i : Fin M, ((Ahat_samples i)⁻¹ *ᵥ (q_num i).ofLp) ⬝ᵥ W *ᵥ (A₀⁻¹ *ᵥ (q_num i).ofLp)) /
  ∑ i : Fin M, quadForm (R * W) ((Ahat_samples i)⁻¹ *ᵥ (q_den i).ofLp)

/-- Definitional expansion of `semiBayesianMonteCarloAugFac`. -/
theorem semiBayesianMonteCarloAugFac_def {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_num q_den : Fin M → EuclideanSpace ℝ ι) (A₀ R B : Matrix ι ι ℝ) :
    semiBayesianMonteCarloAugFac Ahat_samples q_num q_den A₀ R B =
      ((∑ i : Fin M, quadForm (R * B) ((Ahat_samples i)⁻¹ *ᵥ (q_num i).ofLp)) -
        ∑ i : Fin M, ((Ahat_samples i)⁻¹ *ᵥ (q_num i).ofLp) ⬝ᵥ
          (R * B) *ᵥ (A₀⁻¹ *ᵥ (q_num i).ofLp)) /
      ∑ i : Fin M, quadForm (R * (R * B)) ((Ahat_samples i)⁻¹ *ᵥ (q_den i).ofLp) := rfl

/-- Unbiasedness of the normalized Monte Carlo numerator in `semiBayesianMonteCarloAugFac`
(lines 523–542). -/
theorem semiBayesianMonteCarloAugFac_num_expectation {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {D_boot : Measure Ω}
    {Ahat_boot : Ω → Matrix ι ι ℝ}
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat_boot ω)⁻¹ i j) 2 D_boot)
    {Q₁ : Measure (EuclideanSpace ℝ ι)} (hQ₁_mem : MemLp id 2 Q₁)
    (A₀ R B : Matrix ι ι ℝ) {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω' → Ω} {q_num : Fin M → Ω' → EuclideanSpace ℝ ι}
    (hX_meas : ∀ i, AEMeasurable (X i) ν) (hq_meas : ∀ i, AEMeasurable (q_num i) ν)
    (hX_law : ∀ i, ν.map (X i) = D_boot) (hq_law : ∀ i, ν.map (q_num i) = Q₁)
    (hIndep : ∀ i, X i ⟂ᵢ[ν] q_num i) :
    let W := R * B
    (M : ℝ)⁻¹ * ∫ ω', ((∑ i : Fin M, quadForm W ((Ahat_boot (X i ω'))⁻¹ *ᵥ (q_num i ω').ofLp)) -
        ∑ i : Fin M, ((Ahat_boot (X i ω'))⁻¹ *ᵥ (q_num i ω').ofLp) ⬝ᵥ
          W *ᵥ (A₀⁻¹ *ᵥ (q_num i ω').ofLp)) ∂ν =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm W ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D_boot) -
        ∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ⬝ᵥ W *ᵥ (A₀⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D_boot := by
  intro W
  have hA₀_memLp : ∀ i j, MemLp (fun _ : Ω ↦ A₀⁻¹ i j) 2 D_boot := fun _ _ ↦ by
    have : IsFiniteMeasure D_boot := by rw [← hX_law ⟨0, hM⟩]; exact inferInstance
    exact memLp_const _
  have h1 := sum_indep_bilinear_expectation hAhat_inv_memLp hAhat_inv_memLp hQ₁_mem hM
    hX_meas hq_meas hX_law hq_law hIndep W
  have h2 := sum_indep_bilinear_expectation hAhat_inv_memLp hA₀_memLp hQ₁_mem hM
    hX_meas hq_meas hX_law hq_law hIndep W
  rw [integral_sub (by simpa only [quadForm_def] using h1.1) h2.1, mul_sub]
  simpa only [quadForm_def] using congrArg₂ (· - ·) h1.2 h2.2

/-- Unbiasedness of the normalized Monte Carlo denominator in `semiBayesianMonteCarloAugFac`
(lines 523–542). -/
theorem semiBayesianMonteCarloAugFac_den_expectation {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {D_boot : Measure Ω}
    {Ahat_boot : Ω → Matrix ι ι ℝ}
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat_boot ω)⁻¹ i j) 2 D_boot)
    {Q₂ : Measure (EuclideanSpace ℝ ι)} (hQ₂_mem : MemLp id 2 Q₂)
    (R B : Matrix ι ι ℝ) {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω' → Ω} {q_den : Fin M → Ω' → EuclideanSpace ℝ ι}
    (hX_meas : ∀ i, AEMeasurable (X i) ν) (hq_meas : ∀ i, AEMeasurable (q_den i) ν)
    (hX_law : ∀ i, ν.map (X i) = D_boot) (hq_law : ∀ i, ν.map (q_den i) = Q₂)
    (hIndep : ∀ i, X i ⟂ᵢ[ν] q_den i) :
    let W := R * B
    (M : ℝ)⁻¹ * ∫ ω', ∑ i : Fin M,
        quadForm (R * W) ((Ahat_boot (X i ω'))⁻¹ *ᵥ (q_den i ω').ofLp) ∂ν =
      ∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm (R * W) ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ∂Q₂ ∂D_boot := by
  simpa only [quadForm_def] using (sum_indep_bilinear_expectation hAhat_inv_memLp hAhat_inv_memLp
    hQ₂_mem hM hX_meas hq_meas hX_law hq_law hIndep (R * (R * B))).2

end ProbabilisticTrace

end Papers.arxiv_2010_09656
