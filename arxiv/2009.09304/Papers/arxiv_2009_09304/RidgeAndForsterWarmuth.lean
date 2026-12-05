module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2009_09304.EstimatorDefs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ridge Regression Excess Risk via Average Stability and Leave-One-Out Analysis

This module formalizes the average-stability excess-risk analysis of the ridge regression
estimator from Vaškevičius and Zhivotovskiy, *Suboptimality of constrained least squares and
improvements via non-linear predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.empiricalLeverage_le_norm_sq_div_add`,
  `Papers.arxiv_2009_09304.empiricalLeverage_lt_one`,
  `Papers.arxiv_2009_09304.empiricalLeverage_le_inv_one_add`: quantitative leverage upper bounds
  `h_j ≤ ‖X_j‖^2 / (‖X_j‖^2 + λ) < 1` and `h_j ≤ 1 / (1 + c)` when `c * r^2 ≤ λ`.
- `Papers.arxiv_2009_09304.inv_unnormRegGram_removeNth`,
  `Papers.arxiv_2009_09304.loo_ridge_residual_eq`,
  `Papers.arxiv_2009_09304.loo_ridge_sq_residual_sub_eq`,
  `Papers.arxiv_2009_09304.loo_ridge_sq_residual_sub_le`: leave-one-out Sherman–Morrison inverse
  identity, exact squared-residual ratio `1 / (1 - h_i)^2`, and average-stability upper bound.
- `Papers.arxiv_2009_09304.ridge_fitting_term_le`,
  `Papers.arxiv_2009_09304.quad_tradeoff_le`: quadratic-curvature fitting inequality and
  pointwise stability-fitting quadratic trade-off.
- `Papers.arxiv_2009_09304.ridgeEstimator_excess_risk_le_of_gt`,
  `Papers.arxiv_2009_09304.ridgeEstimator_excess_risk_le_fourteen`,
  `Papers.arxiv_2009_09304.ridgeEstimator_constrained_excess_risk_le`,
  `Papers.arxiv_2009_09304.IsIIDSample.ridgeEstimator_excess_risk_le`: excess-risk upper bounds
  for the ridge regression estimator on an i.i.d. sample of size `n`.

## Source correspondence

- Section 2.2 (Theorem 2.2) and Appendix A (Proof of Theorem 2.2): `inv_unnormRegGram_removeNth`,
  `loo_ridge_residual_eq`, `loo_ridge_sq_residual_sub_eq`, `empiricalLeverage_le_norm_sq_div_add`,
  `empiricalLeverage_le_inv_one_add`, `loo_ridge_sq_residual_sub_le`, `ridge_fitting_term_le`,
  `quad_tradeoff_le`, `ridgeEstimator_excess_risk_le_of_gt`,
  `ridgeEstimator_excess_risk_le_fourteen`, `ridgeEstimator_constrained_excess_risk_le`,
  `IsIIDSample.ridgeEstimator_excess_risk_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2009_09304

/-! ### 1. Leave-One-Out Sherman–Morrison Identities and Leverage Separation -/

private lemma outerProd_mul_mul_outerProd {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    outerProd x * M * outerProd x = ⟪x, M.toEuclideanLin x⟫_ℝ • outerProd x := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  simp [Matrix.toLpLin_mul_same, toEuclideanLin_outerProd, smul_smul, mul_comm]

/-- Splitting `unnormRegGram X lam` on `n + 1` covariates into the `j`-th leave-one-out Gram
matrix plus `outerProd (X j)`. -/
theorem unnormRegGram_eq_removeNth_add_outerProd {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (j : Fin (n + 1)) :
    unnormRegGram X lam = unnormRegGram (j.removeNth X) lam + outerProd (X j) := by
  rw [unnormRegGram_def, unnormRegGram_def, Fin.sum_univ_succAbove _ j]
  simp only [Fin.removeNth]
  abel

/-- Splitting `∑ i, Y i • X i` on `n + 1` points at index `j`. -/
theorem sum_smul_eq_removeNth_add {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (Y : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (∑ i : Fin (n + 1), Y i • X i) =
      (∑ k : Fin n, j.removeNth Y k • j.removeNth X k) + Y j • X j := by
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.removeNth, add_comm]

/-- Quantitative rank-one upper bound on empirical leverage scores: for `0 < lam`,
`empiricalLeverage X lam i ≤ ‖X i‖ ^ 2 / (‖X i‖ ^ 2 + lam)`. -/
theorem empiricalLeverage_le_norm_sq_div_add {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    empiricalLeverage X lam i ≤ ‖X i‖ ^ 2 / (‖X i‖ ^ 2 + lam) := by
  let S₀ : Matrix (Fin d) (Fin d) ℝ := lam • 1 + outerProd (X i)
  have hS₀_posDef : S₀.PosDef :=
    (Matrix.PosDef.one.smul hlam).add_posSemidef (posSemidef_outerProd _)
  have hle : S₀ ≤ unnormRegGram X lam := by
    rw [Matrix.le_iff, unnormRegGram_def]
    have hdiff : lam • (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ j : Fin n, outerProd (X j) - S₀ =
        ∑ j ∈ Finset.univ.erase i, outerProd (X j) := by
      simp only [S₀, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      abel
    rw [hdiff]
    exact Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_outerProd (X j)
  have hmono : empiricalLeverage X lam i ≤ ⟪X i, S₀⁻¹.toEuclideanLin (X i)⟫_ℝ :=
    inner_inv_le_of_posDef_le hS₀_posDef hle (X i)
  have hdenom : 0 < ‖X i‖ ^ 2 + lam := by linarith [sq_nonneg ‖X i‖]
  have heig : S₀.toEuclideanLin (X i) = (‖X i‖ ^ 2 + lam) • X i := by
    change (lam • (1 : Matrix (Fin d) (Fin d) ℝ) + outerProd (X i)).toEuclideanLin (X i) = _
    rw [map_add, map_smul]
    simp [Matrix.toLpLin_one, toEuclideanLin_outerProd, add_smul, add_comm]
  have hdet : IsUnit S₀.det := (isUnit_iff_isUnit_det _).mp hS₀_posDef.isUnit
  have hinv_eig : S₀⁻¹.toEuclideanLin (X i) = (‖X i‖ ^ 2 + lam)⁻¹ • X i := by
    have h1 : S₀⁻¹.toEuclideanLin (S₀.toEuclideanLin (X i)) = X i := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet,
        Matrix.toLpLin_one, LinearMap.id_apply]
    rw [heig, map_smul] at h1
    have h2 := congrArg ((‖X i‖ ^ 2 + lam)⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ hdenom.ne', one_smul] using h2
  have hval : ⟪X i, S₀⁻¹.toEuclideanLin (X i)⟫_ℝ = ‖X i‖ ^ 2 / (‖X i‖ ^ 2 + lam) := by
    rw [hinv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  exact hval ▸ hmono

/-- Strict upper bound `empiricalLeverage X lam i < 1` for every `0 < lam`. -/
theorem empiricalLeverage_lt_one {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) : empiricalLeverage X lam i < 1 := by
  have hdenom : 0 < ‖X i‖ ^ 2 + lam := by linarith [sq_nonneg ‖X i‖]
  have hlt : ‖X i‖ ^ 2 / (‖X i‖ ^ 2 + lam) < 1 := (div_lt_one hdenom).mpr (by linarith)
  exact (empiricalLeverage_le_norm_sq_div_add X hlam i).trans_lt hlt

/-- Separation of `empiricalLeverage` from `1`: if `0 ≤ r`, `0 ≤ c`, `0 < lam`, `‖X i‖ ≤ r`, and
`c * r ^ 2 ≤ lam`, then `empiricalLeverage X lam i ≤ 1 / (1 + c)`. -/
theorem empiricalLeverage_le_inv_one_add {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {r c lam : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hlam : 0 < lam) {i : Fin n} (hX : ‖X i‖ ≤ r)
    (hcr : c * r ^ 2 ≤ lam) :
    empiricalLeverage X lam i ≤ 1 / (1 + c) := by
  have h1c : 0 < 1 + c := by linarith
  have hdenom : 0 < ‖X i‖ ^ 2 + lam := by linarith [sq_nonneg ‖X i‖]
  have hsq : ‖X i‖ ^ 2 ≤ r ^ 2 := by
    have habs : |‖X i‖| ≤ |r| := by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr]; exact hX
    exact sq_le_sq.mpr habs
  refine (empiricalLeverage_le_norm_sq_div_add X hlam i).trans ?_
  rw [div_le_div_iff₀ hdenom h1c]
  nlinarith

/-- **Leave-one-out Sherman–Morrison formula**: for `0 < lam`, the inverse of the leave-one-out
regularized Gram matrix `unnormRegGram (j.removeNth X) lam` equals
`S⁻¹ + (1 - h_j)⁻¹ • (S⁻¹ * outerProd (X j) * S⁻¹)`. -/
theorem inv_unnormRegGram_removeNth {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (j : Fin (n + 1)) :
    (unnormRegGram (j.removeNth X) lam)⁻¹ =
      (unnormRegGram X lam)⁻¹ +
        (1 - empiricalLeverage X lam j)⁻¹ •
          ((unnormRegGram X lam)⁻¹ * outerProd (X j) * (unnormRegGram X lam)⁻¹) := by
  have hlt : empiricalLeverage X lam j < 1 := empiricalLeverage_lt_one X hlam j
  set S := unnormRegGram X lam with hS_def
  set P := outerProd (X j) with hP_def
  set h := empiricalLeverage X lam j with hh_def
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det _).mp (isUnit_unnormRegGram X hlam)
  have hne : 1 - h ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hSj : unnormRegGram (j.removeNth X) lam = S - P := by
    rw [hS_def, hP_def, unnormRegGram_eq_removeNth_add_outerProd X lam j, add_sub_cancel_right]
  refine Matrix.inv_eq_right_inv ?_
  rw [hSj, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h1 : S * (S⁻¹ * P * S⁻¹) = P * S⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
  have h2 : P * (S⁻¹ * P * S⁻¹) = h • (P * S⁻¹) := by
    calc P * (S⁻¹ * P * S⁻¹)
        = (P * S⁻¹ * P) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (h • P) * S⁻¹ := by
          rw [hP_def, outerProd_mul_mul_outerProd]
          rfl
      _ = h • (P * S⁻¹) := Matrix.smul_mul _ _ _
  rw [hSS, h1, h2, smul_smul]
  have hscalar : (1 - h)⁻¹ - 1 - (1 - h)⁻¹ * h = 0 := by field_simp; ring
  have hzero : (1 - h)⁻¹ • (P * S⁻¹) - (P * S⁻¹ + ((1 - h)⁻¹ * h) • (P * S⁻¹)) = 0 := by
    calc (1 - h)⁻¹ • (P * S⁻¹) - (P * S⁻¹ + ((1 - h)⁻¹ * h) • (P * S⁻¹))
        = ((1 - h)⁻¹ - 1 - (1 - h)⁻¹ * h) • (P * S⁻¹) := by
          rw [sub_smul, sub_smul, one_smul, sub_sub]
      _ = 0 := by rw [hscalar, zero_smul]
  rw [add_sub_assoc, hzero, add_zero]

/-- Action of `(unnormRegGram (j.removeNth X) lam)⁻¹` on the held-out covariate `X j`. -/
theorem inv_unnormRegGram_removeNth_apply_self {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (j : Fin (n + 1)) :
    (unnormRegGram (j.removeNth X) lam)⁻¹.toEuclideanLin (X j) =
      (1 - empiricalLeverage X lam j)⁻¹ • (unnormRegGram X lam)⁻¹.toEuclideanLin (X j) := by
  have hlt : empiricalLeverage X lam j < 1 := empiricalLeverage_lt_one X hlam j
  rw [inv_unnormRegGram_removeNth X hlam j, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, LinearMap.comp_apply, toEuclideanLin_outerProd, map_smul, smul_smul]
  set h := empiricalLeverage X lam j with hh_def
  set v := (unnormRegGram X lam)⁻¹.toEuclideanLin (X j)
  have hne : 1 - h ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hq : ⟪X j, v⟫_ℝ = h := rfl
  rw [hq]
  calc v + ((1 - h)⁻¹ * h) • v
      = (1 + (1 - h)⁻¹ * h) • v := by rw [add_smul, one_smul]
    _ = (1 - h)⁻¹ • v := by
        congr 1; field_simp; ring

/-- Exact leave-one-out residual identity for ridge regression:
`Y i - ⟪ω̂_λ^{(-i)}, X i⟫_ℝ = (1 - h_i)⁻¹ * (Y i - ⟪ω̃_λ, X i⟫_ℝ)`. -/
theorem loo_ridge_residual_eq {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (Y : Fin (n + 1) → ℝ) {lam : ℝ} (hlam : 0 < lam) (i : Fin (n + 1)) :
    Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ =
      (1 - empiricalLeverage X lam i)⁻¹ * (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) := by
  have hlt : empiricalLeverage X lam i < 1 := empiricalLeverage_lt_one X hlam i
  have hH : (unnormRegGram X lam)⁻¹.IsHermitian := (isHermitian_unnormRegGram X lam).inv
  have hH_i : (unnormRegGram (i.removeNth X) lam)⁻¹.IsHermitian :=
    (isHermitian_unnormRegGram (i.removeNth X) lam).inv
  have hpred : ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ =
      (1 - empiricalLeverage X lam i)⁻¹ *
        (⟪ridgeEstimator X Y lam, X i⟫_ℝ - Y i * empiricalLeverage X lam i) := by
    rw [ridgeEstimator_def, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH_i.eq,
      inv_unnormRegGram_removeNth_apply_self X hlam i, real_inner_smul_right]
    congr 1
    have hsum : (∑ k : Fin n, i.removeNth Y k • i.removeNth X k) =
        (∑ j : Fin (n + 1), Y j • X j) - Y i • X i := by
      rw [sum_smul_eq_removeNth_add X Y i, add_sub_cancel_right]
    rw [hsum, inner_sub_left, real_inner_smul_left]
    have hfull : ⟪∑ j : Fin (n + 1), Y j • X j,
        (unnormRegGram X lam)⁻¹.toEuclideanLin (X i)⟫_ℝ =
        ⟪ridgeEstimator X Y lam, X i⟫_ℝ := by
      rw [ridgeEstimator_def, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
    rw [hfull]; rfl
  rw [hpred]
  set h := empiricalLeverage X lam i
  set u := ⟪ridgeEstimator X Y lam, X i⟫_ℝ
  have hne : 1 - h ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp; ring

/-- Exact leave-one-out squared-residual identity for ridge regression:
`(Y i - ⟪ω̂_λ^{(-i)}, X i⟫_ℝ)^2 = (1 - h_i)⁻¹ ^ 2 * (Y i - ⟪ω̃_λ, X i⟫_ℝ)^2`. -/
theorem loo_ridge_sq_residual_eq {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (Y : Fin (n + 1) → ℝ) {lam : ℝ} (hlam : 0 < lam) (i : Fin (n + 1)) :
    (Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 =
      (1 - empiricalLeverage X lam i)⁻¹ ^ 2 * (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 := by
  rw [loo_ridge_residual_eq X Y hlam i, mul_pow]

/-- Exact average-stability identity expanding the difference between the leave-one-out squared
residual and the full-sample squared residual. -/
theorem loo_ridge_sq_residual_sub_eq {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (Y : Fin (n + 1) → ℝ) {lam : ℝ} (hlam : 0 < lam) (i : Fin (n + 1)) :
    (Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
        (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 =
      (empiricalLeverage X lam i / (1 - empiricalLeverage X lam i) ^ 2 +
        empiricalLeverage X lam i / (1 - empiricalLeverage X lam i)) *
        (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 := by
  have hlt : empiricalLeverage X lam i < 1 := empiricalLeverage_lt_one X hlam i
  rw [loo_ridge_sq_residual_eq X Y hlam i]
  set h := empiricalLeverage X lam i
  set r_sq := (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2
  have hne : 1 - h ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hrat : (1 - h)⁻¹ ^ 2 - 1 = h / (1 - h) ^ 2 + h / (1 - h) := by field_simp; ring
  calc (1 - h)⁻¹ ^ 2 * r_sq - r_sq = ((1 - h)⁻¹ ^ 2 - 1) * r_sq := by ring
    _ = (h / (1 - h) ^ 2 + h / (1 - h)) * r_sq := by rw [hrat]

/-- Pointwise stability bound: if `0 ≤ r`, `0 < c`, `0 < lam`, `‖X i‖ ≤ r`, and `c * r ^ 2 ≤ lam`,
then the leave-one-out stability difference is bounded by
`((1 + 3 * c + 2 * c ^ 2) / c ^ 2) * h_i * (Y i - ⟪ω̃_λ, X i⟫_ℝ) ^ 2`. -/
theorem loo_ridge_sq_residual_sub_le {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (Y : Fin (n + 1) → ℝ) {r c lam : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hlam : 0 < lam)
    {i : Fin (n + 1)} (hX : ‖X i‖ ≤ r) (hcr : c * r ^ 2 ≤ lam) :
    (Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
        (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 ≤
      ((1 + 3 * c + 2 * c ^ 2) / c ^ 2) * empiricalLeverage X lam i *
        (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 := by
  have hh0 : 0 ≤ empiricalLeverage X lam i := empiricalLeverage_nonneg X hlam.le i
  have hhc : empiricalLeverage X lam i ≤ 1 / (1 + c) :=
    empiricalLeverage_le_inv_one_add X hr hc.le hlam hX hcr
  rw [loo_ridge_sq_residual_sub_eq X Y hlam i]
  set h := empiricalLeverage X lam i
  set r_sq := (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2
  have hr_nn : 0 ≤ r_sq := sq_nonneg _
  have h1c : 0 < 1 + c := by linarith
  have hsub_ge : c / (1 + c) ≤ 1 - h := by
    have h1 : 1 - 1 / (1 + c) = c / (1 + c) := by field_simp; ring
    linarith
  have hsub_pos : 0 < 1 - h := lt_of_lt_of_le (div_pos hc h1c) hsub_ge
  have hinv_le : (1 - h)⁻¹ ≤ (1 + c) / c := by
    rw [← inv_div c (1 + c)]
    exact inv_anti₀ (div_pos hc h1c) hsub_ge
  have hinv_sq_le : (1 - h)⁻¹ ^ 2 ≤ ((1 + c) / c) ^ 2 := by
    have h0 : 0 ≤ (1 - h)⁻¹ := inv_nonneg.mpr hsub_pos.le
    nlinarith
  have hfactor : h / (1 - h) ^ 2 + h / (1 - h) ≤ ((1 + 3 * c + 2 * c ^ 2) / c ^ 2) * h := by
    have heq1 : h / (1 - h) ^ 2 + h / (1 - h) = ((1 - h)⁻¹ ^ 2 + (1 - h)⁻¹) * h := by
      rw [inv_pow]; ring
    have heq2 : ((1 + c) / c) ^ 2 + (1 + c) / c = (1 + 3 * c + 2 * c ^ 2) / c ^ 2 := by
      field_simp; ring
    rw [heq1, ← heq2]
    exact mul_le_mul_of_nonneg_right (add_le_add hinv_sq_le hinv_le) hh0
  exact mul_le_mul_of_nonneg_right hfactor hr_nn

/-! ### 2. Curvature Fitting Inequality, Quadratic Trade-off, and Ridge Excess Risk Bound -/

/-- **Curvature fitting-term inequality**: for `0 < lam` and **any** comparator `ωStar`,
`∑ i, ((Y i - ⟪ω̃_λ, X i⟫)^2 - (Y i - ⟪ωStar, X i⟫)^2) ≤ -∑ i, (ξ_i - ξ̂_i)^2 + λ ‖ωStar‖^2 / 2`. -/
theorem ridge_fitting_term_le {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) (ωStar : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin m, ((Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 - (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2)) ≤
      -(∑ i : Fin m,
          (noiseFunc ωStar (X i, Y i) - (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ)) ^ 2) +
        lam * ‖ωStar‖ ^ 2 / 2 := by
  have hquad := ridgeObjective_sub_eq_quad X Y hlam ωStar
  rw [ridgeObjective_def, ridgeObjective_def, inner_toEuclideanLin_unnormRegGram,
    empiricalSumSqLoss_def, empiricalSumSqLoss_def] at hquad
  set ωHat := ridgeEstimator X Y lam
  have hres_diff : (∑ i : Fin m, ⟪X i, ωStar - ωHat⟫_ℝ ^ 2) =
      ∑ i : Fin m, (noiseFunc ωStar (X i, Y i) - (Y i - ⟪ωHat, X i⟫_ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : noiseFunc ωStar (X i, Y i) - (Y i - ⟪ωHat, X i⟫_ℝ) = -⟪X i, ωStar - ωHat⟫_ℝ := by
      simp only [noiseFunc_apply, inner_sub_right, real_inner_comm (X i)]; ring
    rw [h1, neg_sq]
  have hnorm_id : ‖ωStar‖ ^ 2 - ‖ωHat‖ ^ 2 - ‖ωStar - ωHat‖ ^ 2 ≤ ‖ωStar‖ ^ 2 / 2 := by
    have h1 : ‖ωStar - ωHat‖ ^ 2 = ‖ωStar‖ ^ 2 - 2 * ⟪ωStar, ωHat⟫_ℝ + ‖ωHat‖ ^ 2 :=
      norm_sub_sq_real ωStar ωHat
    have h2 : 0 ≤ ‖ωHat - (1 / 2 : ℝ) • ωStar‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos
      (by norm_num : (0 : ℝ) < 1 / 2), real_inner_comm ωStar ωHat] at h2
    linarith
  have hsum_neg : (∑ i : Fin m, ((Y i - ⟪ωHat, X i⟫_ℝ) ^ 2 - (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2)) =
      -((∑ i : Fin m, (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2) -
        ∑ i : Fin m, (Y i - ⟪ωHat, X i⟫_ℝ) ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul_le : lam * (‖ωStar‖ ^ 2 - ‖ωHat‖ ^ 2 - ‖ωStar - ωHat‖ ^ 2) ≤
      lam * ‖ωStar‖ ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left hnorm_id hlam.le
    linarith
  linarith

/-- Elementary quadratic trade-off inequality: for `α < 1` and any `ξ, ξHat : ℝ`,
`α * ξHat ^ 2 - (ξ - ξHat) ^ 2 ≤ (α / (1 - α)) * ξ ^ 2`. -/
theorem quad_tradeoff_le {α : ℝ} (hα : α < 1) (ξ ξHat : ℝ) :
    α * ξHat ^ 2 - (ξ - ξHat) ^ 2 ≤ (α / (1 - α)) * ξ ^ 2 := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα
  have heq : (α / (1 - α)) * ξ ^ 2 - (α * ξHat ^ 2 - (ξ - ξHat) ^ 2) =
      ((1 - α) * ξHat - ξ) ^ 2 / (1 - α) := by
    field_simp; ring
  have hnn : 0 ≤ ((1 - α) * ξHat - ξ) ^ 2 / (1 - α) := div_nonneg (sq_nonneg _) hpos.le
  linarith

/-- Deterministic sample-of-size-`(n + 1)` stability-fitting inequality for ridge regression:
for `0 ≤ r`, `0 < c`, `1 + 2 * c < c ^ 2`, `0 < lam`, `c * r ^ 2 ≤ lam`, `∀ i, ‖X i‖ ≤ r`, and
any comparator `ωStar`, the sum of leave-one-out excess squared residuals is bounded by
`((1 + 3 * c + 2 * c ^ 2) / (c ^ 2 - 2 * c - 1)) * ∑ i, ξ_i^2 h_i + λ ‖ωStar‖^2 / 2`. -/
theorem ridge_loo_sum_sub_le {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (Y : Fin (n + 1) → ℝ) {r c lam : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hc_sq : 1 + 2 * c < c ^ 2)
    (hlam : 0 < lam) (hX : ∀ i, ‖X i‖ ≤ r) (hcr : c * r ^ 2 ≤ lam)
    (ωStar : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin (n + 1),
        ((Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
          (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2)) ≤
      ((1 + 3 * c + 2 * c ^ 2) / (c ^ 2 - 2 * c - 1)) *
          (∑ i : Fin (n + 1), (noiseFunc ωStar (X i, Y i)) ^ 2 * empiricalLeverage X lam i) +
        lam * ‖ωStar‖ ^ 2 / 2 := by
  have hstab : (∑ i : Fin (n + 1),
      ((Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
        (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2)) ≤
      ∑ i : Fin (n + 1),
        ((1 + 3 * c + 2 * c ^ 2) / c ^ 2) * empiricalLeverage X lam i *
          (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ loo_ridge_sq_residual_sub_le X Y hr hc hlam (hX i) hcr
  have hfit := ridge_fitting_term_le X Y hlam ωStar
  set K : ℝ := (1 + 3 * c + 2 * c ^ 2) / c ^ 2 with hK_def
  set C_c : ℝ := (1 + 3 * c + 2 * c ^ 2) / (c ^ 2 - 2 * c - 1) with hCc_def
  have hK_pos : 0 < K := by rw [hK_def]; positivity
  have hsplit : (∑ i : Fin (n + 1),
      ((Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
        (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2)) =
      (∑ i : Fin (n + 1),
        ((Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
          (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2)) +
      (∑ i : Fin (n + 1),
        ((Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 - (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomb : (∑ i : Fin (n + 1),
      ((Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
        (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2)) ≤
      (∑ i : Fin (n + 1),
        (K * empiricalLeverage X lam i * (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 -
          (noiseFunc ωStar (X i, Y i) - (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ)) ^ 2)) +
        lam * ‖ωStar‖ ^ 2 / 2 := by
    calc (∑ i : Fin (n + 1),
          ((Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
            (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2))
        = (∑ i : Fin (n + 1),
            ((Y i - ⟪ridgeEstimator (i.removeNth X) (i.removeNth Y) lam, X i⟫_ℝ) ^ 2 -
              (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2)) +
          (∑ i : Fin (n + 1),
            ((Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 - (Y i - ⟪ωStar, X i⟫_ℝ) ^ 2)) := hsplit
      _ ≤ (∑ i : Fin (n + 1),
            K * empiricalLeverage X lam i * (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2) +
          (-(∑ i : Fin (n + 1),
              (noiseFunc ωStar (X i, Y i) - (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ)) ^ 2) +
            lam * ‖ωStar‖ ^ 2 / 2) := add_le_add hstab hfit
      _ = (∑ i : Fin (n + 1),
            (K * empiricalLeverage X lam i * (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 -
              (noiseFunc ωStar (X i, Y i) - (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ)) ^ 2)) +
            lam * ‖ωStar‖ ^ 2 / 2 := by
          rw [Finset.sum_sub_distrib]; ring
  have hterm : ∀ i : Fin (n + 1),
      K * empiricalLeverage X lam i * (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 -
        (noiseFunc ωStar (X i, Y i) - (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ)) ^ 2 ≤
      C_c * ((noiseFunc ωStar (X i, Y i)) ^ 2 * empiricalLeverage X lam i) := by
    intro i
    have hh0 : 0 ≤ empiricalLeverage X lam i := empiricalLeverage_nonneg X hlam.le i
    have hhc : empiricalLeverage X lam i ≤ 1 / (1 + c) :=
      empiricalLeverage_le_inv_one_add X hr hc.le hlam (hX i) hcr
    set h := empiricalLeverage X lam i
    set ξ := noiseFunc ωStar (X i, Y i)
    set ξHat := Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ
    have hKh_le : K * h ≤ (1 + 2 * c) / c ^ 2 := by
      have heq : K * (1 / (1 + c)) = (1 + 2 * c) / c ^ 2 := by
        have h1c : 1 + c ≠ 0 := by linarith
        have hc0 : c ≠ 0 := hc.ne'
        rw [hK_def]; field_simp; ring
      exact (mul_le_mul_of_nonneg_left hhc hK_pos.le).trans_eq heq
    have hlt1 : (1 + 2 * c) / c ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hc)).mpr hc_sq
    have hKh_lt : K * h < 1 := hKh_le.trans_lt hlt1
    have hq := quad_tradeoff_le hKh_lt ξ ξHat
    have hden_ge : (c ^ 2 - 2 * c - 1) / c ^ 2 ≤ 1 - K * h := by
      have heq : 1 - (1 + 2 * c) / c ^ 2 = (c ^ 2 - 2 * c - 1) / c ^ 2 := by
        have hc0 : c ≠ 0 := hc.ne'
        field_simp; ring
      linarith
    have hden_pos : 0 < (c ^ 2 - 2 * c - 1) / c ^ 2 :=
      div_pos (by linarith) (sq_pos_of_pos hc)
    have hcoef : (K * h) / (1 - K * h) ≤ C_c * h := by
      have h1 : (K * h) / (1 - K * h) ≤ (K * h) / ((c ^ 2 - 2 * c - 1) / c ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hK_pos.le hh0) hden_pos hden_ge
      have h2 : (K * h) / ((c ^ 2 - 2 * c - 1) / c ^ 2) = C_c * h := by
        have hc0 : c ≠ 0 := hc.ne'
        have hsub0 : c ^ 2 - 2 * c - 1 ≠ 0 := by linarith
        rw [hK_def, hCc_def]; field_simp
      exact h1.trans_eq h2
    calc K * h * ξHat ^ 2 - (ξ - ξHat) ^ 2
        ≤ ((K * h) / (1 - K * h)) * ξ ^ 2 := hq
      _ ≤ (C_c * h) * ξ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = C_c * (ξ ^ 2 * h) := by ring
  have hsum_term := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [← Finset.mul_sum] at hsum_term
  exact hcomb.trans (add_le_add_left hsum_term _)

private lemma norm_sq_ridgeEstimator_le {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖ridgeEstimator X Y lam‖ ^ 2 ≤ lam⁻¹ * ∑ i : Fin m, (Y i) ^ 2 := by
  have hmin := ridgeObjective_ridgeEstimator_le X Y hlam 0
  rw [ridgeObjective_def, ridgeObjective_def, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero, empiricalSumSqLoss_def, empiricalSumSqLoss_def] at hmin
  have h0 : (∑ i : Fin m, (Y i - ⟪(0 : EuclideanSpace ℝ (Fin d)), X i⟫_ℝ) ^ 2) =
      ∑ i : Fin m, (Y i) ^ 2 := by simp
  rw [h0] at hmin
  have hloss_nn : 0 ≤ ∑ i : Fin m, (Y i - ⟪ridgeEstimator X Y lam, X i⟫_ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : lam * ‖ridgeEstimator X Y lam‖ ^ 2 ≤ ∑ i : Fin m, (Y i) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlam.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hmul

/-- Measurability of matrix-vector Euclidean linear action `(M a).toEuclideanLin (v a)`. -/
theorem measurable_toEuclideanLin_apply {α : Type*} [MeasurableSpace α] {d : ℕ}
    {M : α → Matrix (Fin d) (Fin d) ℝ} {v : α → EuclideanSpace ℝ (Fin d)}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun a ↦ (M a).toEuclideanLin (v a)) := by
  have heq : (fun a ↦ (M a).toEuclideanLin (v a)) =
      fun a ↦ WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin d, M a i j * (v a).ofLp j) := by
    funext a
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hMij : Measurable (fun a ↦ M a i j) := hM.eval_matrix
  have hvj : Measurable (fun a ↦ (v a).ofLp j) :=
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hv)
  exact hMij.mul hvj

/-- Measurability of matrix inversion `M ↦ M⁻¹` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem measurable_inv_matrix_local {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  have heq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) = fun M ↦ M.det⁻¹ • M.adjugate := by
    ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]; exact hdet.inv.smul hadj

private lemma measurable_ridgeEstimator {d m : ℕ} (lam : ℝ) :
    Measurable (fun s : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ridgeEstimator (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam) := by
  refine measurable_toEuclideanLin_apply ?_ ?_
  · refine measurable_inv_matrix_local.comp (Measurable.of_eval_matrix _ fun a b ↦ ?_)
    have hfun : (fun s : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦
        unnormRegGram (fun k ↦ (s k).1) lam a b) =
        fun s ↦ (if a = b then lam else 0) + ∑ i : Fin m, (s i).1.ofLp a * (s i).1.ofLp b := by
      ext s; rw [unnormRegGram_def]
      simp [Matrix.one_apply, Matrix.sum_apply, outerProd_apply]
    rw [hfun]
    refine Measurable.const_add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
    have hof : Measurable (fun s : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦ (s i).1.ofLp) :=
      (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (measurable_fst.comp (measurable_pi_apply i))
    exact ((measurable_pi_apply a).comp hof).mul ((measurable_pi_apply b).comp hof)
  · refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hy : Measurable (fun s : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦ (s i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    have hx : Measurable (fun s : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦ (s i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    exact hy.smul hx

/-- Reusable leave-one-out expectation bridge via `MeasurableEquiv.piFinSuccAbove` and Fubini:
for any jointly integrable squared prediction error `(z.2 - G u z.1) ^ 2` on `P × P^n`, every
leave-one-out index `i : Fin (n + 1)` has expected squared error equal to `∫ u, R(G u) dP^n`. -/
theorem integral_loo_sq_eq_integral_predictorRisk {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (G : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt : Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.1.2 - G p.2 p.1.1) ^ 2)
      (P.prod (Measure.pi fun _ : Fin n ↦ P))) :
    Integrable (fun u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ predictorRisk P (G u))
      (Measure.pi fun _ : Fin n ↦ P) ∧
    ∀ i : Fin (n + 1),
      Integrable (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
        ((s i).2 - G (i.removeNth s) (s i).1) ^ 2)
        (Measure.pi fun _ : Fin (n + 1) ↦ P) ∧
      (∫ s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ,
          ((s i).2 - G (i.removeNth s) (s i).1) ^ 2
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ P)) =
        ∫ u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          predictorRisk P (G u) ∂(Measure.pi fun _ : Fin n ↦ P) := by
  refine ⟨hInt.integral_prod_right, fun i ↦ ?_⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d) × ℝ) i
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ P)
      (P.prod (Measure.pi fun _ : Fin n ↦ P)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) i
  let Φ : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun p ↦ (p.1.2 - G p.2 p.1.1) ^ 2
  have hcomp_eq : (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((s i).2 - G (i.removeNth s) (s i).1) ^ 2) = Φ ∘ e := rfl
  refine ⟨hcomp_eq ▸ hmp.integrable_comp_of_integrable hInt, ?_⟩
  rw [hcomp_eq, Function.comp_def, hmp.integral_comp' Φ, integral_prod_symm Φ hInt]
  simp only [Φ, predictorRisk_def]

private lemma integrable_prod_ridge_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] {r lam : ℝ}
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P) (hlam : 0 < lam) :
    Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.1.2 - ⟪ridgeEstimator (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam, p.1.1⟫_ℝ) ^ 2)
      (P.prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hmeas_w : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ridgeEstimator (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam) :=
    (measurable_ridgeEstimator lam).comp measurable_snd
  have hmeas_x : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hmeas_y : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hmeas_inner : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ⟪ridgeEstimator (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam, p.1.1⟫_ℝ) :=
    continuous_inner.measurable.comp (hmeas_w.prodMk hmeas_x)
  have hmeas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      (p.1.2 - ⟪ridgeEstimator (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam, p.1.1⟫_ℝ) ^ 2) :=
    (continuous_pow 2).measurable.comp (hmeas_y.sub hmeas_inner)
  have hint_y1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * z.2 ^ 2) P :=
    hY.integrable_sq.const_mul 2
  have hint_ysum : Integrable (fun u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (2 * r ^ 2 * lam⁻¹) * ∑ k : Fin n, (u k).2 ^ 2) μn :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) k).integrable_comp_of_integrable
        hY.integrable_sq).const_mul _
  have hint_dom : Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        2 * p.1.2 ^ 2 + (2 * r ^ 2 * lam⁻¹) * ∑ k : Fin n, (p.2 k).2 ^ 2)
      (P.prod μn) :=
    (hint_y1.comp_fst μn).add (hint_ysum.comp_snd P)
  refine hint_dom.mono' hmeas.aestronglyMeasurable ?_
  have hae_x : ∀ᵐ p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
      ∂(P.prod μn), ‖p.1.1‖ ≤ r :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hr.2
  filter_upwards [hae_x] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hw := norm_sq_ridgeEstimator_le (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) hlam
  set ωHat := ridgeEstimator (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam
  have hcs : ⟪ωHat, p.1.1⟫_ℝ ^ 2 ≤ ‖ωHat‖ ^ 2 * r ^ 2 := by
    have h1 : |⟪ωHat, p.1.1⟫_ℝ| ≤ ‖ωHat‖ * r :=
      (abs_real_inner_le_norm ωHat p.1.1).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    have h2 : |⟪ωHat, p.1.1⟫_ℝ| ≤ |‖ωHat‖ * r| := h1.trans (le_abs_self _)
    simpa [mul_pow] using sq_le_sq.mpr h2
  have hprod : ‖ωHat‖ ^ 2 * r ^ 2 ≤ (lam⁻¹ * ∑ k : Fin n, (p.2 k).2 ^ 2) * r ^ 2 :=
    mul_le_mul_of_nonneg_right hw (sq_nonneg r)
  nlinarith [sq_nonneg (p.1.2 + ⟪ωHat, p.1.1⟫_ℝ)]

/-- Sample-size monotonicity of the expected leverage-weighted noise multiplier: decreasing the
sample size from `n + 1` to `n ≥ 1` only increases the expected leverage-weighted squared
residual, linking the `(n + 1)`-sample stability proof to `multiplierTerm` on `n` samples. -/
theorem multiplierTerm_succ_le {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] (hn : 0 < n) (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam)
    (ωStar : EuclideanSpace ℝ (Fin d)) :
    multiplierTerm (n := n + 1) P lam ωStar ≤ multiplierTerm (n := n) P lam ωStar := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [multiplierTerm_eq_single (Nat.succ_pos n) hX hY hlam ωStar i₀.castSucc,
    multiplierTerm_eq_single hn hX hY hlam ωStar i₀]
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d) × ℝ) (Fin.last n)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ P)
      (P.prod (Measure.pi fun _ : Fin n ↦ P)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) (Fin.last n)
  let f : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun u ↦ (noiseFunc ωStar (u i₀)) ^ 2 * empiricalLeverage (fun k ↦ (u k).1) lam i₀
  let Φ : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun p ↦ f p.2
  have hint_n : Integrable f (Measure.pi fun _ : Fin n ↦ P) :=
    integrable_noiseFunc_sq_mul_empiricalLeverage hX hY hlam ωStar i₀
  have hint_Φ : Integrable Φ (P.prod (Measure.pi fun _ : Fin n ↦ P)) := hint_n.comp_snd P
  have hint_comp : Integrable (fun s ↦ Φ (e s)) (Measure.pi fun _ : Fin (n + 1) ↦ P) :=
    hmp.integrable_comp_of_integrable hint_Φ
  have hint_n1 : Integrable (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (noiseFunc ωStar (s i₀.castSucc)) ^ 2 *
        empiricalLeverage (fun k ↦ (s k).1) lam i₀.castSucc)
      (Measure.pi fun _ : Fin (n + 1) ↦ P) :=
    integrable_noiseFunc_sq_mul_empiricalLeverage hX hY hlam ωStar i₀.castSucc
  have hrhs_eq : (∫ s, Φ (e s) ∂(Measure.pi fun _ : Fin (n + 1) ↦ P)) =
      ∫ u, f u ∂(Measure.pi fun _ : Fin n ↦ P) := by
    rw [hmp.integral_comp' Φ, integral_prod_symm Φ hint_Φ]
    simp [Φ]
  rw [← hrhs_eq]
  refine integral_mono hint_n1 hint_comp fun s ↦ ?_
  let u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ := (Fin.last n).removeNth s
  have hui₀ : u i₀ = s i₀.castSucc := by
    change s ((Fin.last n).succAbove i₀) = s i₀.castSucc
    rw [Fin.succAbove_last]
  have hgram_le : unnormRegGram (fun k : Fin n ↦ (u k).1) lam ≤
      unnormRegGram (fun k : Fin (n + 1) ↦ (s k).1) lam := by
    rw [Matrix.le_iff,
      unnormRegGram_eq_removeNth_add_outerProd (fun k ↦ (s k).1) lam (Fin.last n)]
    have hrem : (Fin.last n).removeNth (fun k : Fin (n + 1) ↦ (s k).1) = fun k ↦ (u k).1 := rfl
    rw [hrem, add_sub_cancel_left]
    exact posSemidef_outerProd _
  have hlev_le : empiricalLeverage (fun k : Fin (n + 1) ↦ (s k).1) lam i₀.castSucc ≤
      empiricalLeverage (fun k : Fin n ↦ (u k).1) lam i₀ := by
    have h := inner_inv_le_of_posDef_le (posDef_unnormRegGram (fun k ↦ (u k).1) hlam) hgram_le
      (u i₀).1
    simpa [empiricalLeverage_def, hui₀] using h
  change (noiseFunc ωStar (s i₀.castSucc)) ^ 2 *
      empiricalLeverage (fun k ↦ (s k).1) lam i₀.castSucc ≤
    (noiseFunc ωStar (u i₀)) ^ 2 * empiricalLeverage (fun k ↦ (u k).1) lam i₀
  rw [hui₀]
  exact mul_le_mul_of_nonneg_left hlev_le (sq_nonneg _)

/-- Integrability of the population risk `s ↦ risk P (ridgeEstimator ... lam)` on `P^n` under
bounded covariates, square-integrable response, and `0 < lam`. -/
theorem integrable_risk_ridgeEstimator {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] {r lam : ℝ}
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P) (hlam : 0 < lam) :
    Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      risk P (ridgeEstimator (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam))
      (Measure.pi fun _ : Fin n ↦ P) := by
  let G : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ ⟪ridgeEstimator (fun k ↦ (u k).1) (fun k ↦ (u k).2) lam, x⟫_ℝ
  have h1 := (integral_loo_sq_eq_integral_predictorRisk G (integrable_prod_ridge_sq hr hY hlam)).1
  simpa [G, predictorRisk_linear] using h1

/-- **Parametric Ridge Excess-Risk Bound**: for any `0 < n`, `0 < c` with `1 + 2 * c < c ^ 2`,
`0 < lam` with `c * r ^ 2 ≤ lam`, `[IsProbabilityMeasure P]`, `IsCovariateBounded P r`,
`HasSquareIntegrableResponse P`, and **any** reference vector `ωStar`,
`𝔼[R(ω̂_λ)] - R(ωStar) ≤ C(c) * multiplierTerm + λ ‖ωStar‖^2 / (2 * (n + 1))`. -/
theorem ridgeEstimator_excess_risk_le_of_gt {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {r c lam : ℝ} (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    (hc : 0 < c) (hc_sq : 1 + 2 * c < c ^ 2) (hlam : 0 < lam) (hcr : c * r ^ 2 ≤ lam)
    (ωStar : EuclideanSpace ℝ (Fin d)) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        risk P (ridgeEstimator (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam)
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      ((1 + 3 * c + 2 * c ^ 2) / (c ^ 2 - 2 * c - 1)) * multiplierTerm (n := n) P lam ωStar +
        lam * ‖ωStar‖ ^ 2 / (2 * ((n : ℝ) + 1)) := by
  let μn1 := Measure.pi fun _ : Fin (n + 1) ↦ P
  let G : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ ⟪ridgeEstimator (fun k ↦ (u k).1) (fun k ↦ (u k).2) lam, x⟫_ℝ
  have hloo := (integral_loo_sq_eq_integral_predictorRisk G
    (integrable_prod_ridge_sq hr hY hlam)).2
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
  have hint_star : ∀ i : Fin (n + 1), Integrable
      (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
        ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2) μn1 := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i).integrable_comp_of_integrable
      (integrable_sq_sub_inner hr hY ωStar)
  have hint_star_eq : ∀ i : Fin (n + 1),
      (∫ s, ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2 ∂μn1) = risk P ωStar := by
    intro i
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.2 - ⟪ωStar, z.1⟫_ℝ) ^ 2) :=
      by fun_prop
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i
    have him : (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, (z.2 - ⟪ωStar, z.1⟫_ℝ) ^ 2
        ∂Measure.map (Function.eval i) μn1) =
        ∫ s, ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2 ∂μn1 :=
      MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        hcont.measurable.aestronglyMeasurable
    rw [hmp.map_eq] at him
    simpa [risk_def] using him.symm
  have hlhs_eq : (∫ u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      risk P (ridgeEstimator (fun k ↦ (u k).1) (fun k ↦ (u k).2) lam)
      ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∫ s, ∑ i : Fin (n + 1),
        (((s i).2 - ⟪ridgeEstimator (i.removeNth fun k ↦ (s k).1)
            (i.removeNth fun k ↦ (s k).2) lam, (s i).1⟫_ℝ) ^ 2 -
          ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2) ∂μn1 := by
    have hint_diff : ∀ i : Fin (n + 1), Integrable
        (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
          ((s i).2 - ⟪ridgeEstimator (i.removeNth fun k ↦ (s k).1)
              (i.removeNth fun k ↦ (s k).2) lam, (s i).1⟫_ℝ) ^ 2 -
            ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2) μn1 :=
      fun i ↦ (hloo i).1.sub (hint_star i)
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_diff i]
    have heach : ∀ i : Fin (n + 1),
        (∫ s, (((s i).2 - ⟪ridgeEstimator (i.removeNth fun k ↦ (s k).1)
            (i.removeNth fun k ↦ (s k).2) lam, (s i).1⟫_ℝ) ^ 2 -
          ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2) ∂μn1) =
        (∫ u, risk P (ridgeEstimator (fun k ↦ (u k).1) (fun k ↦ (u k).2) lam)
          ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar := by
      intro i
      change (∫ s, (((s i).2 - G (i.removeNth s) (s i).1) ^ 2 -
          ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2) ∂μn1) = _
      rw [integral_sub (hloo i).1 (hint_star i), (hloo i).2, hint_star_eq i]
      simp [G, predictorRisk_linear]
    have hsum_const : (∑ i : Fin (n + 1),
        ∫ s, (((s i).2 - ⟪ridgeEstimator (i.removeNth fun k ↦ (s k).1)
            (i.removeNth fun k ↦ (s k).2) lam, (s i).1⟫_ℝ) ^ 2 -
          ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2) ∂μn1) =
        ((n + 1 : ℕ) : ℝ) * ((∫ u, risk P (ridgeEstimator (fun k ↦ (u k).1)
            (fun k ↦ (u k).2) lam) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar) := by
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_const, ← mul_assoc, inv_mul_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), one_mul]
  have hint_lhs : Integrable (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∑ i : Fin (n + 1),
        (((s i).2 - ⟪ridgeEstimator (i.removeNth fun k ↦ (s k).1)
            (i.removeNth fun k ↦ (s k).2) lam, (s i).1⟫_ℝ) ^ 2 -
          ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2)) μn1 :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hloo i).1.sub (hint_star i)
  let C_c : ℝ := (1 + 3 * c + 2 * c ^ 2) / (c ^ 2 - 2 * c - 1)
  have hC_pos : 0 < C_c := div_pos (by positivity) (by linarith)
  have hint_mult : Integrable (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∑ i : Fin (n + 1),
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i) μn1 :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_noiseFunc_sq_mul_empiricalLeverage (hr.memLp_fst 2) hY hlam ωStar i
  have hint_rhs : Integrable (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
      C_c * (∑ i : Fin (n + 1),
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i) +
        lam * ‖ωStar‖ ^ 2 / 2) μn1 :=
    (hint_mult.const_mul C_c).add (integrable_const _)
  have hae_bound : ∀ᵐ s ∂μn1,
      (∑ i : Fin (n + 1),
        (((s i).2 - ⟪ridgeEstimator (i.removeNth fun k ↦ (s k).1)
            (i.removeNth fun k ↦ (s k).2) lam, (s i).1⟫_ℝ) ^ 2 -
          ((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) ^ 2)) ≤
      C_c * (∑ i : Fin (n + 1),
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i) +
        lam * ‖ωStar‖ ^ 2 / 2 := by
    have hall : ∀ i : Fin (n + 1), ∀ᵐ s ∂μn1, ‖(s i).1‖ ≤ r := fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i).quasiMeasurePreserving.ae
        hr.2
    rw [← eventually_all] at hall
    filter_upwards [hall] with s hs
    exact ridge_loo_sum_sub_le (fun k ↦ (s k).1) (fun k ↦ (s k).2) hr.1 hc hc_sq hlam hs hcr
      ωStar
  have hint_le := integral_mono_ae hint_lhs hint_rhs hae_bound
  rw [integral_add (hint_mult.const_mul C_c) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hint_le
  have hmult_n1 : ((n + 1 : ℕ) : ℝ)⁻¹ *
      (∫ s, ∑ i : Fin (n + 1),
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ∂μn1) =
      multiplierTerm (n := n + 1) P lam ωStar := by
    rw [multiplierTerm_def, integral_const_mul]
  have hstep1 : (∫ u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      risk P (ridgeEstimator (fun k ↦ (u k).1) (fun k ↦ (u k).2) lam)
      ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      C_c * multiplierTerm (n := n + 1) P lam ωStar +
        lam * ‖ωStar‖ ^ 2 / (2 * ((n : ℝ) + 1)) := by
    rw [hlhs_eq]
    have hmul := mul_le_mul_of_nonneg_left hint_le
      (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))
    have hrhs_simp : ((n + 1 : ℕ) : ℝ)⁻¹ *
        (C_c * (∫ s, ∑ i : Fin (n + 1),
            (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ∂μn1) +
          lam * ‖ωStar‖ ^ 2 / 2) =
        C_c * multiplierTerm (n := n + 1) P lam ωStar +
          lam * ‖ωStar‖ ^ 2 / (2 * ((n : ℝ) + 1)) := by
      calc ((n + 1 : ℕ) : ℝ)⁻¹ *
            (C_c * (∫ s, ∑ i : Fin (n + 1),
                (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ∂μn1) +
              lam * ‖ωStar‖ ^ 2 / 2)
          = C_c * (((n + 1 : ℕ) : ℝ)⁻¹ * ∫ s, ∑ i : Fin (n + 1),
              (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ∂μn1) +
            ((n + 1 : ℕ) : ℝ)⁻¹ * (lam * ‖ωStar‖ ^ 2 / 2) := by ring
        _ = C_c * multiplierTerm (n := n + 1) P lam ωStar +
            lam * ‖ωStar‖ ^ 2 / (2 * ((n : ℝ) + 1)) := by
            rw [hmult_n1, hn1_cast]; field_simp
    exact hmul.trans_eq hrhs_simp
  have hstep2 : multiplierTerm (n := n + 1) P lam ωStar ≤ multiplierTerm (n := n) P lam ωStar :=
    multiplierTerm_succ_le hn (hr.memLp_fst 2) hY hlam ωStar
  linarith [mul_le_mul_of_nonneg_left hstep2 hC_pos.le]

/-- **Ridge Regression Excess-Risk Bound (`c = 3` canonical form)**: for any `0 < n`, `0 < lam`
with `3 * r ^ 2 ≤ lam`, `[IsProbabilityMeasure P]`, `IsCovariateBounded P r`,
`HasSquareIntegrableResponse P`, and **any** comparator `ωStar`,
`𝔼[R(ω̂_λ)] - R(ωStar) ≤ 14 * multiplierTerm (n := n) P lam ωStar + λ ‖ωStar‖^2 / (2 * n)`. -/
theorem ridgeEstimator_excess_risk_le_fourteen {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {r lam : ℝ} (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    (hlam : 0 < lam) (hcr : 3 * r ^ 2 ≤ lam) (ωStar : EuclideanSpace ℝ (Fin d)) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        risk P (ridgeEstimator (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam)
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      14 * multiplierTerm (n := n) P lam ωStar + lam * ‖ωStar‖ ^ 2 / (2 * (n : ℝ)) := by
  have hc : (0 : ℝ) < 3 := by norm_num
  have hc_sq : 1 + 2 * (3 : ℝ) < (3 : ℝ) ^ 2 := by norm_num
  have h1 := ridgeEstimator_excess_risk_le_of_gt hn hr hY hc hc_sq hlam hcr ωStar
  have hconst : (1 + 3 * (3 : ℝ) + 2 * (3 : ℝ) ^ 2) / ((3 : ℝ) ^ 2 - 2 * (3 : ℝ) - 1) = 14 := by
    norm_num
  rw [hconst] at h1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbias : lam * ‖ωStar‖ ^ 2 / (2 * ((n : ℝ) + 1)) ≤ lam * ‖ωStar‖ ^ 2 / (2 * (n : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

/-- **Constrained Benchmark Ridge Excess-Risk Bound**: for any `0 < n`, `0 ≤ b`, `0 < lam` with
`3 * r ^ 2 ≤ lam`, `[IsProbabilityMeasure P]`, `IsCovariateBounded P r`,
`HasSquareIntegrableResponse P`, and `ωStar ∈ ballConstraint d b` (in particular any
`IsOptimalPredictor P b ωStar`),
`𝔼[R(ω̂_λ)] - R(ωStar) ≤ 14 * multiplierTerm (n := n) P lam ωStar + λ b^2 / (2 * n)`. -/
theorem ridgeEstimator_constrained_excess_risk_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {b r lam : ℝ} (hb : 0 ≤ b) (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) (hlam : 0 < lam) (hcr : 3 * r ^ 2 ≤ lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hωStar : ωStar ∈ ballConstraint d b) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        risk P (ridgeEstimator (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam)
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      14 * multiplierTerm (n := n) P lam ωStar + lam * b ^ 2 / (2 * (n : ℝ)) := by
  have h1 := ridgeEstimator_excess_risk_le_fourteen hn hr hY hlam hcr ωStar
  have hnorm : ‖ωStar‖ ≤ b := mem_ballConstraint_iff.mp hωStar
  have hsq : ‖ωStar‖ ^ 2 ≤ b ^ 2 := by
    have habs : |‖ωStar‖| ≤ |b| := by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hb]; exact hnorm
    exact sq_le_sq.mpr habs
  have hbias : lam * ‖ωStar‖ ^ 2 / (2 * (n : ℝ)) ≤ lam * b ^ 2 / (2 * (n : ℝ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hlam.le) (by positivity)
  linarith

/-- Abstract-probability-space version of the ridge excess-risk bound for any i.i.d. sample
`IsIIDSample μ P X Y` of size `n > 0`. -/
theorem IsIIDSample.ridgeEstimator_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {μ : Measure Ω} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    (hiid : IsIIDSample μ P X Y) (hn : 0 < n) {b r lam : ℝ} (hb : 0 ≤ b)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P) (hlam : 0 < lam)
    (hcr : 3 * r ^ 2 ≤ lam) {ωStar : EuclideanSpace ℝ (Fin d)}
    (hωStar : ωStar ∈ ballConstraint d b) :
    (∫ ω₀, risk P (ridgeEstimator (fun k ↦ X k ω₀) (fun k ↦ Y k ω₀) lam) ∂μ) - risk P ωStar ≤
      14 * multiplierTerm (n := n) P lam ωStar + lam * b ^ 2 / (2 * (n : ℝ)) := by
  have hlaw := hiid.hasLaw_bundleSample
  have hint := integrable_risk_ridgeEstimator (n := n) hr hY hlam
  have heq : (∫ ω₀, risk P (ridgeEstimator (fun k ↦ X k ω₀) (fun k ↦ Y k ω₀) lam) ∂μ) =
      ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        risk P (ridgeEstimator (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam)
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
    simpa [bundleSample_def] using hlaw.integral_comp hint.aestronglyMeasurable
  rw [heq]
  exact ridgeEstimator_constrained_excess_risk_le hn hb hr hY hlam hcr hωStar

end Papers.arxiv_2009_09304



