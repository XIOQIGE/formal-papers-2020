module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raaz Dwivedi, Chandan Singh, Bin Yu, Martin
   J. Wainwright, "Revisiting minimum description length complexity in overparameterized
   models", arXiv:2006.10189 (v4), https://arxiv.org/abs/2006.10189. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_10189.LinearComplexity

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fixed-Design Prediction MSE and Optimal Redundancy Bound

This module formalizes fixed-design prediction MSE optimality and the optimal-redundancy bound
(Theorem 2) of Raaz Dwivedi, Chandan Singh, Bin Yu, and Martin J. Wainwright, *Revisiting minimum
description length complexity in overparameterized models* (`arXiv:2006.10189v4`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.expectedRidgeFixedDesignMSE_eq`,
  `Papers.arxiv_2006_10189.expectedRidgeFixedDesignMSE_opt_eq`,
  `Papers.arxiv_2006_10189.expectedRidgeFixedDesignMSE_opt_le`,
  `Papers.arxiv_2006_10189.isMinOn_expectedRidgeFixedDesignMSE_opt`,
  `Papers.arxiv_2006_10189.sInf_expectedRidgeFixedDesignMSE_eq`,
  `Papers.arxiv_2006_10189.expectedRidgeFixedDesignMSE_opt_le_two_mul_optimalRedundancy`,
  `Papers.arxiv_2006_10189.expectedRidgeFixedDesignMSE_opt_le_two_mul_linearRedundancyPerSample`,
  `Papers.arxiv_2006_10189.sInf_expectedRidgeFixedDesignMSE_le_two_mul_optimalRedundancy`: exact
  fixed-design prediction MSE decomposition, optimality of `\Lambda_{\mathrm{opt}}`, and
  optimal-redundancy upper bound.

## Source correspondence

- `main.tex` (`arXiv:2006.10189v4`):
  - Section 4.1 & Appendix C.2 (Theorem 2, Eqs. `(30a)`–`(30b)`, `(64)`): fixed-design prediction
    MSE optimality and optimal-redundancy upper bound.

## Formalization notes

See `Papers/arxiv_2006_10189/README.md` (`## Formalization Notes`) for the factor-of-2 constant
discrepancy in Eq. `(30b)` (`(2 \sigma^2 / n) \mathcal{R}_{\mathrm{opt}}` for unnormalized
`\mathcal{R}_{\mathrm{opt}}`, equivalently `2 \sigma^2` times the `1 / n`-normalized redundancy).
-/

public section

namespace Papers.arxiv_2006_10189

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

section FixedDesignMSE

variable {n d : ℕ}

private lemma trace_ridgeHat_sq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) (hpos : ∀ i : Fin d, 0 < ρ i + lam i) :
    let H := X * (Xᵀ * X + diagConjMatrix U lam)⁻¹ * Xᵀ
    (H * H).trace = ∑ i : Fin d, (ρ i) ^ 2 / (ρ i + lam i) ^ 2 := by
  intro H
  set Λ := diagConjMatrix U lam
  have hH : H = X * (Xᵀ * X + Λ)⁻¹ * Xᵀ := rfl
  have hMinv : (Xᵀ * X + Λ)⁻¹ = diagConjMatrix U (fun i ↦ (ρ i + lam i)⁻¹) := by
    rw [hX, diagConjMatrix_add]
    exact diagConjMatrix_inv hU (fun i ↦ (hpos i).ne')
  have h1 : (H * H).trace =
      ((Xᵀ * X) * (Xᵀ * X + Λ)⁻¹ * (Xᵀ * X) * (Xᵀ * X + Λ)⁻¹).trace := by
    calc
      (H * H).trace = (X * ((Xᵀ * X + Λ)⁻¹ * Xᵀ * X * (Xᵀ * X + Λ)⁻¹ * Xᵀ)).trace := by
          simp only [hH, Matrix.mul_assoc]
      _ = ((Xᵀ * X + Λ)⁻¹ * Xᵀ * X * (Xᵀ * X + Λ)⁻¹ * Xᵀ * X).trace := by
          rw [Matrix.trace_mul_comm]
      _ = ((Xᵀ * X) * (Xᵀ * X + Λ)⁻¹ * (Xᵀ * X) * (Xᵀ * X + Λ)⁻¹).trace := by
          have hrot : (Xᵀ * X + Λ)⁻¹ * Xᵀ * X * (Xᵀ * X + Λ)⁻¹ * Xᵀ * X =
              ((Xᵀ * X + Λ)⁻¹ * (Xᵀ * X) * (Xᵀ * X + Λ)⁻¹) * (Xᵀ * X) := by
            simp only [Matrix.mul_assoc]
          rw [hrot, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
  rw [h1, hMinv, hX, diagConjMatrix_mul hU, diagConjMatrix_mul hU, diagConjMatrix_mul hU,
    diagConjMatrix_trace hU]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : ρ i + lam i ≠ 0 := (hpos i).ne'
  field_simp [hpi]

private lemma bias_ridgeHat_sq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) (hpos : ∀ i : Fin d, 0 < ρ i + lam i)
    (θstar : EuclideanSpace ℝ (Fin d)) :
    let Λ := diagConjMatrix U lam
    let H := X * (Xᵀ * X + Λ)⁻¹ * Xᵀ
    ‖H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar‖ ^ 2 =
      ∑ i : Fin d, (lam i) ^ 2 * ρ i * (rotatedParam U θstar i) ^ 2 / (ρ i + lam i) ^ 2 := by
  intro Λ H
  have hMinv : (Xᵀ * X + Λ)⁻¹ = diagConjMatrix U (fun i ↦ (ρ i + lam i)⁻¹) := by
    rw [hX, diagConjMatrix_add]
    exact diagConjMatrix_inv hU (fun i ↦ (hpos i).ne')
  have hHt : Hᵀ = H := by
    have hDt : (diagConjMatrix U (fun i ↦ (ρ i + lam i)⁻¹))ᵀ =
        diagConjMatrix U (fun i ↦ (ρ i + lam i)⁻¹) := by
      rw [diagConjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    simp only [H, hMinv, Matrix.transpose_mul, Matrix.transpose_transpose, hDt, Matrix.mul_assoc]
  have hA_sym : (linearPrecisionMat X Λ)ᵀ = linearPrecisionMat X Λ := by
    rw [linearPrecisionMat_def, Matrix.transpose_sub, Matrix.transpose_one, hHt]
  have hdiff : H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar =
      -((linearPrecisionMat X Λ * X).toEuclideanLin θstar) := by
    rw [← toEuclideanLin_mul_apply, linearPrecisionMat_def, Matrix.sub_mul, Matrix.one_mul,
      map_sub, LinearMap.sub_apply]
    dsimp only [H]
    abel
  rw [hdiff, norm_neg, ← real_inner_self_eq_norm_sq]
  have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ)
    (linearPrecisionMat X Λ * X) 1 θstar
  rw [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hA_sym] at hquad
  rw [hquad]
  have hmat : Xᵀ * linearPrecisionMat X Λ * (linearPrecisionMat X Λ * X) =
      diagConjMatrix U (fun i ↦ (lam i) ^ 2 * ρ i / (ρ i + lam i) ^ 2) := by
    have hexp : Xᵀ * linearPrecisionMat X Λ * (linearPrecisionMat X Λ * X) =
        Xᵀ * X - (Xᵀ * H * X + Xᵀ * H * X) + Xᵀ * H * H * X := by
      have hA : linearPrecisionMat X Λ = 1 - H := linearPrecisionMat_def X Λ
      rw [hA]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hXHX : Xᵀ * H * X = diagConjMatrix U (fun i ↦ (ρ i) ^ 2 / (ρ i + lam i)) := by
      have h1 : Xᵀ * H * X = (Xᵀ * X) * (Xᵀ * X + Λ)⁻¹ * (Xᵀ * X) := by
        simp only [H, Matrix.mul_assoc]
      rw [h1, hMinv, hX, diagConjMatrix_mul hU, diagConjMatrix_mul hU]
      congr 1; ext i; ring
    have hXHHX : Xᵀ * H * H * X =
        diagConjMatrix U (fun i ↦ (ρ i) ^ 3 / (ρ i + lam i) ^ 2) := by
      have h1 : Xᵀ * H * H * X =
          (Xᵀ * X) * (Xᵀ * X + Λ)⁻¹ * (Xᵀ * X) * (Xᵀ * X + Λ)⁻¹ * (Xᵀ * X) := by
        simp only [H, Matrix.mul_assoc]
      rw [h1, hMinv, hX, diagConjMatrix_mul hU, diagConjMatrix_mul hU,
        diagConjMatrix_mul hU, diagConjMatrix_mul hU]
      congr 1; ext i
      have hpi : ρ i + lam i ≠ 0 := (hpos i).ne'
      field_simp [hpi]
    rw [hexp, hX, hXHX, hXHHX, diagConjMatrix_add, diagConjMatrix_sub, diagConjMatrix_add]
    congr 1
    ext i
    have hpi : ρ i + lam i ≠ 0 := (hpos i).ne'
    field_simp [hpi]
    ring
  rw [hmat, inner_diagConjMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Exact fixed-design prediction MSE formula** for any simultaneously diagonalizable
`\Lambda = U \mathrm{diag}(\lambda) U^\top` with `\rho_i + \lambda_i > 0` for all `i`. -/
theorem expectedRidgeFixedDesignMSE_eq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    (hpos : ∀ i : Fin d, 0 < ρ i + lam i)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    expectedRidgeFixedDesignMSE X (diagConjMatrix U lam) θstar σSq =
      (n : ℝ)⁻¹ * ∑ i : Fin d,
        ((lam i) ^ 2 * ρ i * (rotatedParam U θstar i) ^ 2 + σSq * (ρ i) ^ 2) /
          (ρ i + lam i) ^ 2 := by
  set Λ := diagConjMatrix U lam
  set H : Matrix (Fin n) (Fin n) ℝ := X * (Xᵀ * X + Λ)⁻¹ * Xᵀ
  set P := linearTrueMeasure X θstar σSq
  have hS : (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  have hP_eq : P = multivariateGaussian (X.toEuclideanLin θstar)
      (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) := linearTrueMeasure_def X θstar σSq
  have hProb : IsProbabilityMeasure P := by rw [hP_eq]; infer_instance
  have hMem : MemLp id 2 P := by rw [hP_eq]; exact IsGaussian.memLp_two_id
  have hmean : ∫ y, y ∂P = X.toEuclideanLin θstar := by
    rw [hP_eq]; exact integral_id_multivariateGaussian
  have hcov : TauCeti.covMatrix P = σSq • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hP_eq]; exact covMatrix_multivariateGaussian _ hS.posSemidef
  have hMinv : (Xᵀ * X + Λ)⁻¹ = diagConjMatrix U (fun i ↦ (ρ i + lam i)⁻¹) := by
    rw [hX, diagConjMatrix_add]
    exact diagConjMatrix_inv hU (fun i ↦ (hpos i).ne')
  have hHt : Hᵀ = H := by
    have hDt : (diagConjMatrix U (fun i ↦ (ρ i + lam i)⁻¹))ᵀ =
        diagConjMatrix U (fun i ↦ (ρ i + lam i)⁻¹) := by
      rw [diagConjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    simp only [H, hMinv, Matrix.transpose_mul, Matrix.transpose_transpose, hDt, Matrix.mul_assoc]
  have hH_sq_sym : (H * H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hHt]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖X.toEuclideanLin (ridgeEstimator X Λ y) - X.toEuclideanLin θstar‖ ^ 2 =
        (⟪y - X.toEuclideanLin θstar, (H * H).toEuclideanLin (y - X.toEuclideanLin θstar)⟫ +
        2 * ⟪Hᵀ.toEuclideanLin
          (H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar),
          y - X.toEuclideanLin θstar⟫) +
        ‖H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar‖ ^ 2 := by
    intro y
    have hHy : X.toEuclideanLin (ridgeEstimator X Λ y) = H.toEuclideanLin y := by
      rw [ridgeEstimator_apply, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc]
    rw [hHy]
    have hdecomp : H.toEuclideanLin y - X.toEuclideanLin θstar =
        H.toEuclideanLin (y - X.toEuclideanLin θstar) +
          (H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar) := by
      rw [map_sub]; abel
    rw [hdecomp, norm_add_sq_real]
    have hquad : ‖H.toEuclideanLin (y - X.toEuclideanLin θstar)‖ ^ 2 =
        ⟪y - X.toEuclideanLin θstar, (H * H).toEuclideanLin (y - X.toEuclideanLin θstar)⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, hHt,
        ← toEuclideanLin_mul_apply, real_inner_comm]
    have hcross : ⟪H.toEuclideanLin (y - X.toEuclideanLin θstar),
        H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar⟫ =
        ⟪Hᵀ.toEuclideanLin
          (H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar),
          y - X.toEuclideanLin θstar⟫ := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose]
    rw [hquad, hcross]
  have hquad_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ⟪y - X.toEuclideanLin θstar, (H * H).toEuclideanLin (y - X.toEuclideanLin θstar)⟫) P :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hMem (H * H) (X.toEuclideanLin θstar)
  have hsub_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ y - X.toEuclideanLin θstar) P :=
    (hMem.sub (memLp_const _)).integrable one_le_two
  have hlin_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      2 * ⟪Hᵀ.toEuclideanLin
        (H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar),
        y - X.toEuclideanLin θstar⟫) P :=
    (hsub_int.const_inner _).const_mul 2
  have hlin_zero : ∫ y, 2 * ⟪Hᵀ.toEuclideanLin
      (H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar),
      y - X.toEuclideanLin θstar⟫ ∂P = 0 := by
    rw [integral_const_mul, integral_inner hsub_int]
    have h0 : ∫ y, y - X.toEuclideanLin θstar ∂P = 0 := by
      rw [integral_sub (f := fun y ↦ y) (hMem.integrable one_le_two) (integrable_const _),
        hmean, integral_const, probReal_univ, one_smul, sub_self]
    rw [h0, inner_zero_right, mul_zero]
  have hvar : ∫ y, ⟪y - X.toEuclideanLin θstar,
      (H * H).toEuclideanLin (y - X.toEuclideanLin θstar)⟫ ∂P =
      σSq * (H * H).trace := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add hMem hH_sq_sym, hmean, sub_self, map_zero,
      inner_zero_right, add_zero, hcov, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
  rw [expectedRidgeFixedDesignMSE_def]
  simp_rw [fixedDesignMSE_apply]
  change ∫ y, (n : ℝ)⁻¹ *
      ‖X.toEuclideanLin (ridgeEstimator X Λ y) - X.toEuclideanLin θstar‖ ^ 2 ∂P = _
  rw [integral_const_mul, integral_congr_ae (.of_forall hpt),
    integral_add (f := fun y ↦
      ⟪y - X.toEuclideanLin θstar, (H * H).toEuclideanLin (y - X.toEuclideanLin θstar)⟫ +
        2 * ⟪Hᵀ.toEuclideanLin
          (H.toEuclideanLin (X.toEuclideanLin θstar) - X.toEuclideanLin θstar),
          y - X.toEuclideanLin θstar⟫)
      (hquad_int.add hlin_int) (integrable_const _),
    integral_add (f := fun y ↦
      ⟪y - X.toEuclideanLin θstar, (H * H).toEuclideanLin (y - X.toEuclideanLin θstar)⟫)
      hquad_int hlin_int,
    hlin_zero, add_zero, integral_const, probReal_univ, one_smul, hvar,
    trace_ridgeHat_sq hU hX hpos, bias_ridgeHat_sq hU hX hpos θstar, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma mse_term_opt_le {ρ w σSq l : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 < σSq) (hl : 0 < ρ + l) :
    σSq * (ρ * w ^ 2 / (ρ * w ^ 2 + σSq)) ≤
      (l ^ 2 * ρ * w ^ 2 + σSq * ρ ^ 2) / (ρ + l) ^ 2 := by
  have hden1 : 0 < ρ * w ^ 2 + σSq := by
    have : 0 ≤ ρ * w ^ 2 := by positivity
    linarith
  have hden2 : 0 < (ρ + l) ^ 2 := sq_pos_of_pos hl
  rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
  have hdiff : (l ^ 2 * ρ * w ^ 2 + σSq * ρ ^ 2) * (ρ * w ^ 2 + σSq) -
      σSq * (ρ * w ^ 2) * (ρ + l) ^ 2 = ρ ^ 2 * (l * w ^ 2 - σSq) ^ 2 := by ring
  nlinarith [sq_nonneg ρ, sq_nonneg (l * w ^ 2 - σSq)]

private lemma mse_term_at_opt {ρ w σSq : ℝ} (hρ : 0 ≤ ρ) (hw : w ≠ 0) (hσ : 0 < σSq) :
    let l := σSq / w ^ 2
    (l ^ 2 * ρ * w ^ 2 + σSq * ρ ^ 2) / (ρ + l) ^ 2 =
      σSq * (ρ * w ^ 2 / (ρ * w ^ 2 + σSq)) := by
  intro l
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hl : 0 < l := div_pos hσ hw2
  have h1 : ρ + l ≠ 0 := by linarith
  have h2 : ρ * w ^ 2 + σSq ≠ 0 := by
    have : 0 ≤ ρ * w ^ 2 := by positivity
    linarith
  dsimp only [l]
  field_simp [hw2.ne', h1, h2]
  ring

/-- Exact closed form for the expected fixed-design prediction MSE at `\Lambda_{\mathrm{opt}}`. -/
theorem expectedRidgeFixedDesignMSE_opt_eq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq =
      (σSq / (n : ℝ)) * ∑ i : Fin d,
        (ρ i * (rotatedParam U θstar i) ^ 2) / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq) := by
  rw [linearOptLambdaMat_def, expectedRidgeFixedDesignMSE_eq hU hX (fun i ↦ by
      have hρ := eigenval_nonneg_of_diag hU hX i
      rw [linearOptLambdaVec_apply]
      have : 0 < σSq / (rotatedParam U θstar i) ^ 2 := div_pos hσ (sq_pos_of_ne_zero (hw i))
      linarith) θstar hσ]
  have hsum : ∑ i : Fin d,
      ((linearOptLambdaVec U θstar σSq i) ^ 2 * ρ i * (rotatedParam U θstar i) ^ 2 +
          σSq * (ρ i) ^ 2) / (ρ i + linearOptLambdaVec U θstar σSq i) ^ 2 =
      σSq * ∑ i : Fin d,
        (ρ i * (rotatedParam U θstar i) ^ 2) / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [linearOptLambdaVec_apply] using
      mse_term_at_opt (eigenval_nonneg_of_diag hU hX i) (hw i) hσ
  rw [hsum]
  ring

/-- **Optimality of `\Lambda_{\mathrm{opt}}` for fixed-design prediction MSE**:
`\Lambda_{\mathrm{opt}}` minimizes expected fixed-design prediction MSE over all simultaneously
diagonalizable `\Lambda` with `X^\top X + \Lambda` positive definite. -/
theorem expectedRidgeFixedDesignMSE_opt_le {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    (hpos : ∀ i : Fin d, 0 < ρ i + lam i)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq ≤
      expectedRidgeFixedDesignMSE X (diagConjMatrix U lam) θstar σSq := by
  rw [expectedRidgeFixedDesignMSE_opt_eq hU hX hσ hw,
    expectedRidgeFixedDesignMSE_eq hU hX hpos θstar hσ,
    div_eq_mul_inv, mul_comm σSq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact mse_term_opt_le (eigenval_nonneg_of_diag hU hX i) hσ (hpos i)

/-- `linearOptLambdaMat U θstar σSq` achieves the global minimum of `expectedRidgeFixedDesignMSE`
over `simDiagPosDefSet U`. -/
theorem isMinOn_expectedRidgeFixedDesignMSE_opt {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    IsMinOn (fun Λ ↦ expectedRidgeFixedDesignMSE X Λ θstar σSq) (simDiagPosDefSet U)
      (linearOptLambdaMat U θstar σSq) := by
  intro Λ hΛ
  rw [mem_simDiagPosDefSet_iff] at hΛ
  rcases hΛ with ⟨lam, hlam, rfl⟩
  refine expectedRidgeFixedDesignMSE_opt_le hU hX (fun i ↦ ?_) hσ hw
  have hρ := eigenval_nonneg_of_diag hU hX i
  linarith [hlam i]

/-- **Unconditional infimum of fixed-design MSE** over `\mathcal{M}_+(U)`. -/
theorem sInf_expectedRidgeFixedDesignMSE_eq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    sInf ((fun Λ ↦ expectedRidgeFixedDesignMSE X Λ θstar σSq) '' simDiagPosDefSet U) =
      (σSq / (n : ℝ)) * ∑ i : Fin d,
        (ρ i * (rotatedParam U θstar i) ^ 2) / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq) := by
  set target : ℝ := (σSq / (n : ℝ)) * ∑ i : Fin d,
    (ρ i * (rotatedParam U θstar i) ^ 2) / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq)
  have hne : ((fun Λ ↦ expectedRidgeFixedDesignMSE X Λ θstar σSq) ''
      simDiagPosDefSet U).Nonempty := by
    refine ⟨_, ⟨diagConjMatrix U (fun _ ↦ 1), ?_, rfl⟩⟩
    rw [mem_simDiagPosDefSet_iff]
    exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  have hlb : ∀ y ∈ (fun Λ ↦ expectedRidgeFixedDesignMSE X Λ θstar σSq) '' simDiagPosDefSet U,
      target ≤ y := by
    rintro _ ⟨Λ, hΛ, rfl⟩
    dsimp only
    rw [mem_simDiagPosDefSet_iff] at hΛ
    rcases hΛ with ⟨lam, hlam, rfl⟩
    rw [expectedRidgeFixedDesignMSE_eq hU hX (fun i ↦ by
        have hρ := eigenval_nonneg_of_diag hU hX i; linarith [hlam i]) θstar hσ]
    dsimp only [target]
    rw [div_eq_mul_inv, mul_comm σSq, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact mse_term_opt_le (eigenval_nonneg_of_diag hU hX i) hσ
      (by have := eigenval_nonneg_of_diag hU hX i; linarith [hlam i])
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set R2 : ℝ := ∑ i : Fin d, (ρ i) ^ 2
    have hR2_nn : 0 ≤ R2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    set M : ℝ := max 1 (Real.sqrt (σSq * R2 / ε) + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let lam : Fin d → ℝ := fun i ↦
      if rotatedParam U θstar i = 0 then M else σSq / (rotatedParam U θstar i) ^ 2
    have hlam : ∀ i, 0 < lam i := fun i ↦ by
      dsimp only [lam]
      split_ifs with h
      · exact hM_pos
      · exact div_pos hσ (sq_pos_of_ne_zero h)
    have hmem : expectedRidgeFixedDesignMSE X (diagConjMatrix U lam) θstar σSq ∈
        (fun Λ ↦ expectedRidgeFixedDesignMSE X Λ θstar σSq) '' simDiagPosDefSet U := by
      refine ⟨diagConjMatrix U lam, ?_, rfl⟩
      rw [mem_simDiagPosDefSet_iff]
      exact ⟨lam, hlam, rfl⟩
    refine le_trans (csInf_le ⟨target, hlb⟩ hmem) ?_
    rw [expectedRidgeFixedDesignMSE_eq hU hX (fun i ↦ by
        have hρ := eigenval_nonneg_of_diag hU hX i; linarith [hlam i]) θstar hσ]
    by_cases hn : n = 0
    · subst hn
      dsimp only [target]
      simp only [CharP.cast_eq_zero, inv_zero, div_zero, zero_mul, zero_add]
      exact hε.le
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hterm : ∀ i : Fin d,
          ((lam i) ^ 2 * ρ i * (rotatedParam U θstar i) ^ 2 + σSq * (ρ i) ^ 2) /
            (ρ i + lam i) ^ 2 ≤
          σSq * (ρ i * (rotatedParam U θstar i) ^ 2 / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq)) +
            σSq * (ρ i) ^ 2 / M ^ 2 := by
        intro i
        have hρ := eigenval_nonneg_of_diag hU hX i
        dsimp only [lam]
        split_ifs with hw
        · rw [hw, zero_pow two_ne_zero, mul_zero, mul_zero, zero_add, zero_div, mul_zero, zero_add]
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_pos)
            (sq_le_sq' (by linarith) (by linarith))
        · rw [mse_term_at_opt hρ hw hσ]
          have : 0 ≤ σSq * (ρ i) ^ 2 / M ^ 2 := by positivity
          linarith
      have hsum_le : ∑ i : Fin d,
          ((lam i) ^ 2 * ρ i * (rotatedParam U θstar i) ^ 2 + σSq * (ρ i) ^ 2) /
            (ρ i + lam i) ^ 2 ≤
          (σSq * ∑ i : Fin d,
              (ρ i * (rotatedParam U θstar i) ^ 2) / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq)) +
            σSq * R2 / M ^ 2 := by
        calc
          _ ≤ ∑ i : Fin d,
              (σSq * (ρ i * (rotatedParam U θstar i) ^ 2 /
                (ρ i * (rotatedParam U θstar i) ^ 2 + σSq)) + σSq * (ρ i) ^ 2 / M ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
      have hM_sq : σSq * R2 / ε ≤ M ^ 2 := by
        have h1 : Real.sqrt (σSq * R2 / ε) ≤ M := le_trans (by linarith) (le_max_right _ _)
        have h2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (σSq * R2 / ε)]) h1
        rwa [Real.sq_sqrt (by positivity)] at h2
      have herr : σSq * R2 / M ^ 2 ≤ ε := by
        rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
        have h3 := (div_le_iff₀ hε).mp hM_sq
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      have hinv_err : (n : ℝ)⁻¹ * (σSq * R2 / M ^ 2) ≤ ε := by
        have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
        calc
          (n : ℝ)⁻¹ * (σSq * R2 / M ^ 2) ≤ 1 * ε :=
            mul_le_mul hinv_le herr (by positivity) zero_le_one
          _ = ε := one_mul ε
      have htarget_eq : (n : ℝ)⁻¹ * (σSq * ∑ i : Fin d,
          (ρ i * (rotatedParam U θstar i) ^ 2) / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq)) =
          target := by
        dsimp only [target]; ring
      rw [mul_add, htarget_eq] at hmul
      linarith
  · exact le_csInf hne hlb

private lemma div_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u / (u + 1) ≤ Real.log (1 + u) := by
  have hpos : 0 < (1 + u)⁻¹ := inv_pos.mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_inv] at hlog
  have heq : 1 - (1 + u)⁻¹ = u / (u + 1) := by
    field_simp [show 1 + u ≠ 0 by linarith, show u + 1 ≠ 0 by linarith]
    ring
  linarith

private lemma sum_mse_le_sum_log {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    (σSq / (n : ℝ)) * ∑ i : Fin d,
        (ρ i * (rotatedParam U θstar i) ^ 2) / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq) ≤
      (2 * σSq / (n : ℝ)) *
        (2⁻¹ * ∑ i : Fin d, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq)) := by
  have hcoeff : 2 * σSq / (n : ℝ) * 2⁻¹ = σSq / (n : ℝ) := by ring
  rw [← mul_assoc, hcoeff]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hρ := eigenval_nonneg_of_diag hU hX i
  set u : ℝ := ρ i * (rotatedParam U θstar i) ^ 2 / σSq
  have hu : 0 ≤ u := by positivity
  have hrew : (ρ i * (rotatedParam U θstar i) ^ 2) / (ρ i * (rotatedParam U θstar i) ^ 2 + σSq) =
      u / (u + 1) := by
    dsimp only [u]
    have hden : ρ i * (rotatedParam U θstar i) ^ 2 + σSq ≠ 0 := by
      have : 0 ≤ ρ i * (rotatedParam U θstar i) ^ 2 := by positivity
      linarith
    field_simp [hσ.ne', hden, show ρ i * (rotatedParam U θstar i) ^ 2 / σSq + 1 ≠ 0 by
      have : 0 ≤ ρ i * (rotatedParam U θstar i) ^ 2 / σSq := by positivity
      linarith]
  rw [hrew]
  exact div_add_le_log_one_add hu

/-- **Optimal-redundancy upper bound on optimal fixed-design MSE**:
`\mathbb{E}[\frac{1}{n}\Vert X \widehat{\theta}_{\Lambda_{\mathrm{opt}}} - X \theta_\star \Vert_2^2]
  \le \frac{2 \sigma^2}{n} \mathcal{R}_{\mathrm{opt}}(\mathbb{P}_{\theta_\star},
    \mathcal{Q}_{\mathrm{Ridge}}^X)`. -/
theorem expectedRidgeFixedDesignMSE_opt_le_two_mul_optimalRedundancy
    {X : Matrix (Fin n) (Fin d) ℝ} {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq ≤
      (2 * σSq / (n : ℝ)) *
        optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) := by
  rw [expectedRidgeFixedDesignMSE_opt_eq hU hX hσ hw,
    optimalRedundancy_linearLNMLFamily hU hX θstar hσ]
  exact sum_mse_le_sum_log hU hX θstar hσ

/-- Per-sample formulation of the optimal-redundancy upper bound on fixed-design MSE:
`\mathbb{E}[\frac{1}{n}\Vert X \widehat{\theta}_{\Lambda_{\mathrm{opt}}} - X \theta_\star \Vert_2^2]
  \le 2 \sigma^2 \cdot \mathrm{linearRedundancyPerSample}(X, U, \theta_\star, \sigma^2)`. -/
theorem expectedRidgeFixedDesignMSE_opt_le_two_mul_linearRedundancyPerSample
    {X : Matrix (Fin n) (Fin d) ℝ} {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq ≤
      2 * σSq * linearRedundancyPerSample X U θstar σSq := by
  have h := expectedRidgeFixedDesignMSE_opt_le_two_mul_optimalRedundancy hU hX hσ hw
  rw [linearRedundancyPerSample_def]
  have hrhs : (2 * σSq / (n : ℝ)) *
      optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) =
      2 * σSq * ((n : ℝ)⁻¹ *
        optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq)) := by ring
  linarith

/-- Unconditional infimum bound: the infimum of expected fixed-design prediction MSE over
`\mathcal{M}_+(U)` is bounded above by `(2 \sigma^2 / n) \mathcal{R}_{\mathrm{opt}}`. -/
theorem sInf_expectedRidgeFixedDesignMSE_le_two_mul_optimalRedundancy
    {X : Matrix (Fin n) (Fin d) ℝ} {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    sInf ((fun Λ ↦ expectedRidgeFixedDesignMSE X Λ θstar σSq) '' simDiagPosDefSet U) ≤
      (2 * σSq / (n : ℝ)) *
        optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) := by
  rw [sInf_expectedRidgeFixedDesignMSE_eq hU hX θstar hσ,
    optimalRedundancy_linearLNMLFamily hU hX θstar hσ]
  exact sum_mse_le_sum_log hU hX θstar hσ

end FixedDesignMSE

end Papers.arxiv_2006_10189
