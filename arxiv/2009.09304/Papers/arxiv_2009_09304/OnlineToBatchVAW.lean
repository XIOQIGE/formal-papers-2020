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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2009_09304.ForsterWarmuthAndVAW

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Online-to-Batch Vovk–Azoury–Warmuth (VAW) Logarithmic Excess-Risk Improvement

This module formalizes the online-to-batch Vovk–Azoury–Warmuth (VAW) forecaster, its
deterministic cumulative regret bound, and the tuned logarithmic excess-risk bound from Section 3.1
of Vaškevičius and Zhivotovskiy, *Suboptimality of constrained least squares and improvements via
non-linear predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4 under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.prefixCovariates`, `Papers.arxiv_2009_09304.prefixResponses`,
  `Papers.arxiv_2009_09304.avgVawPredictor`, `Papers.arxiv_2009_09304.tunedVawLambda`:
  prefix-slice definitions, averaged VAW predictor, and optimal tuning `d m^2 / b^2`.
- `Papers.arxiv_2009_09304.vaw_regret_le`: deterministic VAW cumulative regret bound
  `∑ t, (Y_t - f_{λ,t}(X_t))^2 - ∑ t, (Y_t - ⟪ω, X_t⟫)^2 ≤
  λ‖ω‖^2 + m^2 logdet(I + λ⁻¹ ∑ X_t X_tᵀ)`.
- `Papers.arxiv_2009_09304.avgVawPredictor_excess_risk_le`,
  `Papers.arxiv_2009_09304.avgVawPredictor_tuned_excess_risk_le`,
  `Papers.arxiv_2009_09304.avgVawPredictor_tuned_excess_risk_le_mul_log`: online-to-batch
  excess-risk bound and tuned logarithmic excess-risk bounds.
- `Papers.arxiv_2009_09304.not_avgVawPredictor_naive_lambda_bound`,
  `Papers.arxiv_2009_09304.vaw_naive_lambda_diverges_counterexample`: genuine-carrier
  counterexample on `EuclideanSpace ℝ (Fin 1) × ℝ` showing that the literal parameter
  `λ* = d m^2 / b` violates Equation (17) for every constant `C`.

## Source correspondence

- Section 3.1 (VAW forecaster definition and Equation (17), lines 585–589): `prefixCovariates`,
  `prefixResponses`, `avgVawPredictor`, `tunedVawLambda`, `vaw_regret_le`,
  `avgVawPredictor_excess_risk_le`, `avgVawPredictor_tuned_excess_risk_le`,
  `avgVawPredictor_tuned_excess_risk_le_mul_log`, `not_avgVawPredictor_naive_lambda_bound`,
  `vaw_naive_lambda_diverges_counterexample`.

## Formalization notes

- In `arXiv:2009.09304v2`, Section 3.1, Equation (17) (lines 585–589), the regularization parameter
  for the online-to-batch VAW forecaster is written as $\lambda^* = d m^2 / b$ instead of
  $\lambda^* = d m^2 / b^2$. Under the literal parameter $\lambda^* = d m^2 / b$, the regret-bound
  penalty term $b / n$ diverges relative to $C \log(1 + b^2 n) / n$
  (`vaw_naive_lambda_diverges_counterexample`), and on a deterministic noiseless law on
  $\mathbb{R}^1 \times \mathbb{R}$ satisfying `IsBoundedRegressionLaw P r 1` the expected excess
  risk of `avgVawPredictor` stays at least $1 / 4$ while the Equation (17) right-hand side is
  $O(\log n / n)$ (`not_avgVawPredictor_naive_lambda_bound`). Using
  `tunedVawLambda d m b = d m^2 / b^2` proves the unconditional additive bound
  `(d m^2 / n) * (1 + log(1 + r^2 b^2 n / (d^2 m^2)))` (`avgVawPredictor_tuned_excess_risk_le`)
  and, under the regime condition `d^2 * m^2 ≤ r^2 * b^2 * n`, the pure multiplicative logarithmic
  bound of Equation (17) (`avgVawPredictor_tuned_excess_risk_le_mul_log`); see `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2009_09304

/-- Prefix of the first `t` covariates from a sample of length `n`. -/
def prefixCovariates {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    Fin t.1 → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ X (Fin.castLE (le_of_lt t.2) k)

/-- Definitional expansion of `prefixCovariates`. -/
theorem prefixCovariates_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    prefixCovariates X t = fun k ↦ X (Fin.castLE (le_of_lt t.2) k) := rfl

/-- Evaluation of `prefixCovariates` at index `k`. -/
@[simp, grind =]
theorem prefixCovariates_apply {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin n)
    (k : Fin t.1) : prefixCovariates X t k = X (Fin.castLE (le_of_lt t.2) k) := rfl

/-- Prefix of the first `t` responses from a sample of length `n`. -/
def prefixResponses {n : ℕ} (Y : Fin n → ℝ) (t : Fin n) : Fin t.1 → ℝ :=
  fun k ↦ Y (Fin.castLE (le_of_lt t.2) k)

/-- Definitional expansion of `prefixResponses`. -/
theorem prefixResponses_def {n : ℕ} (Y : Fin n → ℝ) (t : Fin n) :
    prefixResponses Y t = fun k ↦ Y (Fin.castLE (le_of_lt t.2) k) := rfl

/-- Evaluation of `prefixResponses` at index `k`. -/
@[simp, grind =]
theorem prefixResponses_apply {n : ℕ} (Y : Fin n → ℝ) (t : Fin n) (k : Fin t.1) :
    prefixResponses Y t k = Y (Fin.castLE (le_of_lt t.2) k) := rfl

/-- Online-to-batch averaged Vovk–Azoury–Warmuth (VAW) non-linear predictor
`f̃^{VAW}_λ(x) = n⁻¹ ∑_{t=0}^{n-1} ⟪ω̂_{λ, t}(x), x⟫_ℝ`. -/
def avgVawPredictor {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, vawPredictor (prefixCovariates X t) (prefixResponses Y t) lam x

/-- Definitional expansion of `avgVawPredictor`. -/
theorem avgVawPredictor_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    avgVawPredictor X Y lam x =
      (n : ℝ)⁻¹ * ∑ t : Fin n,
        vawPredictor (prefixCovariates X t) (prefixResponses Y t) lam x := rfl

/-- Regularization parameter `λ* = d m^2 / b^2` yielding the tuned logarithmic excess-risk bound
`(d m^2 / n) * (1 + log(1 + r^2 b^2 n / (d^2 m^2)))`. -/
def tunedVawLambda (d : ℕ) (m b : ℝ) : ℝ := (d : ℝ) * m ^ 2 / b ^ 2

/-- Definitional expansion of `tunedVawLambda`. -/
theorem tunedVawLambda_def (d : ℕ) (m b : ℝ) :
    tunedVawLambda d m b = (d : ℝ) * m ^ 2 / b ^ 2 := rfl

private lemma regGram_step_le_logdet_diff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (A + outerProd x)⁻¹.toEuclideanLin x⟫_ℝ ≤
      Real.log (A + outerProd x).det - Real.log A.det := by
  let B := A + outerProd x
  have hB : B.PosDef := hA.add_posSemidef (posSemidef_outerProd x)
  have hdetA : 0 < A.det := hA.det_pos
  have hdetB : 0 < B.det := hB.det_pos
  have hdet_invB : IsUnit B.det := isUnit_iff_ne_zero.mpr hdetB.ne'
  let uCol : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ ↦ (B⁻¹.toEuclideanLin x).ofLp i
  let xRow : Matrix Unit (Fin d) ℝ := Matrix.of fun _ j ↦ x.ofLp j
  let M : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) uCol xRow (1 : Matrix Unit Unit ℝ)
  have hM1 : M.det = (1 - uCol * xRow).det := by
    have hs := Matrix.det_fromBlocks_one₂₂ (1 : Matrix (Fin d) (Fin d) ℝ) uCol xRow
    simp [M]
  have hM2 : M.det = (1 - xRow * uCol).det := by
    have hs := Matrix.det_fromBlocks_one₁₁ uCol xRow (1 : Matrix Unit Unit ℝ)
    simpa [M] using hs
  have hmat1 : 1 - uCol * xRow = B⁻¹ * A := by
    have hAB : A = B - outerProd x := by simp [B]
    rw [hAB, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet_invB]
    congr 1; ext i j
    simp only [uCol, xRow, Matrix.mul_apply, Matrix.of_apply, outerProd_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.univ_punit, Finset.sum_singleton]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmat2 : (1 - xRow * uCol).det = 1 - ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ := by
    rw [Matrix.det_unique]
    simp only [xRow, uCol, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply,
      Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdet_eq : 1 - ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ = A.det / B.det := by
    have h1 : (B⁻¹ * A).det = 1 - ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ := by
      rw [← hmat1, ← hM1, hM2, hmat2]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_inv_mul] at h1
    exact h1.symm
  have hpos_one_sub : 0 < 1 - ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ := by
    rw [hdet_eq]; exact div_pos hdetA hdetB
  have hlog : ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ ≤ -Real.log (1 - ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ) := by
    have h1 : Real.log (1 - ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ) ≤ -⟪x, B⁻¹.toEuclideanLin x⟫_ℝ :=
      (Real.log_le_sub_one_of_pos hpos_one_sub).trans_eq (by ring)
    linarith
  have hlog_div : -Real.log (1 - ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ) =
      Real.log B.det - Real.log A.det := by
    rw [hdet_eq, Real.log_div hdetA.ne' hdetB.ne']; ring
  exact hlog.trans_eq hlog_div

private lemma vaw_one_step_telescope {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    (y - vawPredictor X Y lam x) ^ 2 ≤
      ridgeObjective (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x)
          (Fin.snoc (α := fun _ ↦ ℝ) Y y) lam
          (ridgeEstimator (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x)
            (Fin.snoc (α := fun _ ↦ ℝ) Y y) lam) -
        ridgeObjective X Y lam (ridgeEstimator X Y lam) +
        y ^ 2 * (Real.log (vawGram X lam x).det -
          Real.log (unnormRegGram X lam).det) := by
  let S_t : Matrix (Fin d) (Fin d) ℝ := unnormRegGram X lam
  let S_vaw : Matrix (Fin d) (Fin d) ℝ := vawGram X lam x
  let X' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x
  let Y' : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) Y y
  let Y0 : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) Y 0
  have hS_t : S_t.PosDef := posDef_unnormRegGram X hlam
  have hS_vaw : S_vaw.PosDef := posDef_vawGram X hlam x
  have hgram' : S_vaw = unnormRegGram X' lam := by
    change vawGram X lam x = unnormRegGram X' lam
    rw [vawGram_def, unnormRegGram_def, Fin.sum_univ_castSucc, add_assoc]
    simp [X']
  let ω_t := ridgeEstimator X Y lam
  let ω_t1 := ridgeEstimator X' Y' lam
  let w_t := vawWeight X Y lam x
  have hw_eq : w_t = ridgeEstimator X' Y0 lam := by
    change vawWeight X Y lam x = ridgeEstimator X' Y0 lam
    rw [vawWeight_eq_inv_of_pos X Y hlam x, ridgeEstimator_def, ← hgram']
    have hsum0 : (∑ i : Fin m, Y i • X i) = ∑ i : Fin (m + 1), Y0 i • X' i := by
      rw [Fin.sum_univ_castSucc]; simp [X', Y0]
    rw [hsum0]
  have hvaw_diff : ridgeObjective X Y lam ω_t1 + ⟪ω_t1, x⟫_ℝ ^ 2 -
      (ridgeObjective X Y lam w_t + ⟪w_t, x⟫_ℝ ^ 2) =
      ⟪ω_t1 - w_t, S_vaw.toEuclideanLin (ω_t1 - w_t)⟫_ℝ := by
    have hobj : ∀ ω : EuclideanSpace ℝ (Fin d),
        ridgeObjective X Y lam ω + ⟪ω, x⟫_ℝ ^ 2 = ridgeObjective X' Y0 lam ω := by
      intro ω
      rw [ridgeObjective_def, ridgeObjective_def, empiricalSumSqLoss_def,
        empiricalSumSqLoss_def, Fin.sum_univ_castSucc]
      simp [X', Y0]; ring
    rw [hobj ω_t1, hobj w_t, hw_eq, hgram']
    exact ridgeObjective_sub_eq_quad X' Y0 hlam ω_t1
  have hω_diff : ω_t1 - w_t = y • S_vaw⁻¹.toEuclideanLin x := by
    have hsum : (∑ i : Fin (m + 1), Y' i • X' i) - (∑ i : Fin (m + 1), Y0 i • X' i) =
        y • x := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp [X', Y', Y0]
    change ridgeEstimator X' Y' lam - w_t = y • S_vaw⁻¹.toEuclideanLin x
    rw [hw_eq, ridgeEstimator_def, ridgeEstimator_def, ← hgram', ← map_sub, hsum, map_smul]
  have hdet_S : IsUnit S_vaw.det := (isUnit_iff_isUnit_det _).mp hS_vaw.isUnit
  have hquad_val : ⟪ω_t1 - w_t, S_vaw.toEuclideanLin (ω_t1 - w_t)⟫_ℝ =
      y ^ 2 * ⟪x, S_vaw⁻¹.toEuclideanLin x⟫_ℝ := by
    rw [hω_diff, map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hdet_S, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_smul_left, real_inner_smul_right, real_inner_comm]
    simp [sq, mul_assoc]
  have hinner_val : ⟪ω_t1, x⟫_ℝ = vawPredictor X Y lam x + y * ⟪x, S_vaw⁻¹.toEuclideanLin x⟫_ℝ := by
    have h1 : ω_t1 = w_t + (ω_t1 - w_t) := (add_sub_cancel w_t ω_t1).symm
    rw [h1, inner_add_left, hω_diff, real_inner_smul_left, vawPredictor_def, real_inner_comm x]
    rw [real_inner_comm x]
  have hmin_t : ridgeObjective X Y lam ω_t ≤ ridgeObjective X Y lam w_t :=
    ridgeObjective_ridgeEstimator_le X Y hlam w_t
  have hF_t1 : ridgeObjective X' Y' lam ω_t1 =
      ridgeObjective X Y lam ω_t1 + (y - ⟪ω_t1, x⟫_ℝ) ^ 2 := by
    rw [ridgeObjective_def, ridgeObjective_def, empiricalSumSqLoss_def,
      empiricalSumSqLoss_def, Fin.sum_univ_castSucc]
    simp [X', Y']; ring
  have hstep_lev : ridgeObjective X Y lam ω_t + (y - vawPredictor X Y lam x) ^ 2 ≤
      ridgeObjective X' Y' lam ω_t1 + y ^ 2 * ⟪x, S_vaw⁻¹.toEuclideanLin x⟫_ℝ := by
    have hexpand : (y - ⟪ω_t1, x⟫_ℝ) ^ 2 - ⟪ω_t1, x⟫_ℝ ^ 2 + ⟪w_t, x⟫_ℝ ^ 2 -
        (y - vawPredictor X Y lam x) ^ 2 + ⟪ω_t1 - w_t, S_vaw.toEuclideanLin (ω_t1 - w_t)⟫_ℝ =
        - (y ^ 2 * ⟪x, S_vaw⁻¹.toEuclideanLin x⟫_ℝ) := by
      rw [hquad_val, hinner_val, vawPredictor_def]; ring
    linarith
  have hlog : ⟪x, S_vaw⁻¹.toEuclideanLin x⟫_ℝ ≤
      Real.log S_vaw.det - Real.log S_t.det := by
    have hsum_vaw : S_vaw = S_t + outerProd x := vawGram_eq_unnormRegGram_add X lam x
    rw [hsum_vaw]
    exact regGram_step_le_logdet_diff S_t hS_t x
  have hmul : y ^ 2 * ⟪x, S_vaw⁻¹.toEuclideanLin x⟫_ℝ ≤
      y ^ 2 * (Real.log S_vaw.det - Real.log S_t.det) :=
    mul_le_mul_of_nonneg_left hlog (sq_nonneg y)
  linarith

/-- **Vovk–Azoury–Warmuth (VAW) Deterministic Cumulative Regret Bound**:
for any sequence `(X, Y)` of length `n`, any `0 < lam`, any `m` with `∀ t, |Y t| ≤ m`, and any
`ω : EuclideanSpace ℝ (Fin d)`,
`∑ t, (Y t - vawPredictor (prefixCovariates X t) (prefixResponses Y t) lam (X t))^2 -
    ∑ t, (Y t - ⟪ω, X t⟫_ℝ)^2 ≤
  lam * ‖ω‖^2 + m^2 * log det(I_d + λ⁻¹ ∑ t, X_t X_tᵀ)`. -/
theorem vaw_regret_le {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    {lam m : ℝ} (hlam : 0 < lam) (hm : ∀ t : Fin n, |Y t| ≤ m) (ω : EuclideanSpace ℝ (Fin d)) :
    (∑ t : Fin n,
        (Y t - vawPredictor (prefixCovariates X t) (prefixResponses Y t) lam (X t)) ^ 2) -
        (∑ t : Fin n, (Y t - ⟪ω, X t⟫_ℝ) ^ 2) ≤
      lam * ‖ω‖ ^ 2 +
        m ^ 2 * (Real.log (unnormRegGram X lam).det -
          Real.log (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det) := by
  let prefixObj : ∀ k : ℕ, k ≤ n → ℝ := fun k hk ↦
    let Xk : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ X (Fin.castLE hk i)
    let Yk : Fin k → ℝ := fun i ↦ Y (Fin.castLE hk i)
    ridgeObjective Xk Yk lam (ridgeEstimator Xk Yk lam)
  let prefixLogDet : ∀ k : ℕ, k ≤ n → ℝ := fun k hk ↦
    let Xk : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ X (Fin.castLE hk i)
    Real.log (unnormRegGram Xk lam).det
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      (Y ⟨k, hk⟩ - vawPredictor (prefixCovariates X ⟨k, hk⟩) (prefixResponses Y ⟨k, hk⟩) lam
          (X ⟨k, hk⟩)) ^ 2 ≤
        prefixObj (k + 1) hk - prefixObj k (Nat.le_of_succ_le hk) +
          m ^ 2 * (prefixLogDet (k + 1) hk - prefixLogDet k (Nat.le_of_succ_le hk)) := by
    intro k hk
    let Xk : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ X (Fin.castLE (Nat.le_of_succ_le hk) i)
    let Yk : Fin k → ℝ := fun i ↦ Y (Fin.castLE (Nat.le_of_succ_le hk) i)
    have hsnocX : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) Xk (X ⟨k, hk⟩) =
        fun i : Fin (k + 1) ↦ X (Fin.castLE hk i) := by
      ext i j
      refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
      · simp [Fin.castLE]
      · simp [Fin.castLE, Xk]
    have hsnocY : Fin.snoc (α := fun _ ↦ ℝ) Yk (Y ⟨k, hk⟩) =
        fun i : Fin (k + 1) ↦ Y (Fin.castLE hk i) := by
      ext i
      refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
      · simp [Fin.castLE]
      · simp [Fin.castLE, Yk]
    have hvaw_gram : vawGram Xk lam (X ⟨k, hk⟩) =
        unnormRegGram (fun i : Fin (k + 1) ↦ X (Fin.castLE hk i)) lam := by
      rw [← hsnocX, vawGram_def, unnormRegGram_def, Fin.sum_univ_castSucc, add_assoc]
      simp
    have hlog_nn : 0 ≤ prefixLogDet (k + 1) hk - prefixLogDet k (Nat.le_of_succ_le hk) := by
      have hposA : (unnormRegGram Xk lam).PosDef := posDef_unnormRegGram Xk hlam
      have hposB : (vawGram Xk lam (X ⟨k, hk⟩)).PosDef := posDef_vawGram Xk hlam (X ⟨k, hk⟩)
      have hlev := regGram_step_le_logdet_diff (unnormRegGram Xk lam) hposA (X ⟨k, hk⟩)
      have hq : 0 ≤ ⟪X ⟨k, hk⟩, (unnormRegGram Xk lam + outerProd (X ⟨k, hk⟩))⁻¹.toEuclideanLin
          (X ⟨k, hk⟩)⟫_ℝ := by
        have hinv : (unnormRegGram Xk lam + outerProd (X ⟨k, hk⟩))⁻¹.PosDef := by
          rw [← vawGram_eq_unnormRegGram_add]; exact hposB.inv
        have hdot := hinv.posSemidef.dotProduct_mulVec_nonneg (X ⟨k, hk⟩).ofLp
        simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          dotProduct, star_trivial, mul_comm] using hdot
      have hdiff_eq : prefixLogDet (k + 1) hk - prefixLogDet k (Nat.le_of_succ_le hk) =
          Real.log (unnormRegGram Xk lam + outerProd (X ⟨k, hk⟩)).det -
            Real.log (unnormRegGram Xk lam).det := by
        simp only [prefixLogDet, ← hvaw_gram, vawGram_eq_unnormRegGram_add]
        rfl
      linarith [hq, hlev, hdiff_eq]
    have hm_sq : Y ⟨k, hk⟩ ^ 2 ≤ m ^ 2 :=
      sq_le_sq.mpr ((hm ⟨k, hk⟩).trans (le_abs_self m))
    have h1 := vaw_one_step_telescope Xk Yk hlam (X ⟨k, hk⟩) (Y ⟨k, hk⟩)
    have hXk : prefixCovariates X ⟨k, hk⟩ = Xk := rfl
    have hYk : prefixResponses Y ⟨k, hk⟩ = Yk := rfl
    have hobj1 : prefixObj (k + 1) hk =
        ridgeObjective (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) Xk (X ⟨k, hk⟩))
          (Fin.snoc (α := fun _ ↦ ℝ) Yk (Y ⟨k, hk⟩)) lam
          (ridgeEstimator (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) Xk (X ⟨k, hk⟩))
            (Fin.snoc (α := fun _ ↦ ℝ) Yk (Y ⟨k, hk⟩)) lam) := by
      simp only [prefixObj, hsnocX, hsnocY]
    have hobj0 : prefixObj k (Nat.le_of_succ_le hk) =
        ridgeObjective Xk Yk lam (ridgeEstimator Xk Yk lam) := rfl
    have hdet_diff : Real.log (vawGram Xk lam (X ⟨k, hk⟩)).det -
          Real.log (unnormRegGram Xk lam).det =
        prefixLogDet (k + 1) hk - prefixLogDet k (Nat.le_of_succ_le hk) := by
      simp only [prefixLogDet, ← hvaw_gram]; rfl
    have hmul : Y ⟨k, hk⟩ ^ 2 * (prefixLogDet (k + 1) hk - prefixLogDet k (Nat.le_of_succ_le hk)) ≤
        m ^ 2 * (prefixLogDet (k + 1) hk - prefixLogDet k (Nat.le_of_succ_le hk)) :=
      mul_le_mul_of_nonneg_right hm_sq hlog_nn
    calc (Y ⟨k, hk⟩ - vawPredictor (prefixCovariates X ⟨k, hk⟩)
            (prefixResponses Y ⟨k, hk⟩) lam (X ⟨k, hk⟩)) ^ 2
        = (Y ⟨k, hk⟩ - vawPredictor Xk Yk lam (X ⟨k, hk⟩)) ^ 2 := by rw [hXk, hYk]
      _ ≤ ridgeObjective (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) Xk (X ⟨k, hk⟩))
              (Fin.snoc (α := fun _ ↦ ℝ) Yk (Y ⟨k, hk⟩)) lam
              (ridgeEstimator (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) Xk (X ⟨k, hk⟩))
                (Fin.snoc (α := fun _ ↦ ℝ) Yk (Y ⟨k, hk⟩)) lam) -
            ridgeObjective Xk Yk lam (ridgeEstimator Xk Yk lam) +
            Y ⟨k, hk⟩ ^ 2 * (Real.log (vawGram Xk lam (X ⟨k, hk⟩)).det -
              Real.log (unnormRegGram Xk lam).det) := h1
      _ = prefixObj (k + 1) hk - prefixObj k (Nat.le_of_succ_le hk) +
            Y ⟨k, hk⟩ ^ 2 * (prefixLogDet (k + 1) hk - prefixLogDet k (Nat.le_of_succ_le hk)) := by
          rw [← hobj1, ← hobj0, hdet_diff]
      _ ≤ prefixObj (k + 1) hk - prefixObj k (Nat.le_of_succ_le hk) +
            m ^ 2 * (prefixLogDet (k + 1) hk - prefixLogDet k (Nat.le_of_succ_le hk)) :=
          add_le_add_right hmul _
  have hsum_k : ∀ (k : ℕ) (hk : k ≤ n),
      (∑ t : Fin k,
          (Y (Fin.castLE hk t) -
            vawPredictor (prefixCovariates X (Fin.castLE hk t))
              (prefixResponses Y (Fin.castLE hk t)) lam (X (Fin.castLE hk t))) ^ 2) ≤
        prefixObj k hk - prefixObj 0 (Nat.zero_le n) +
          m ^ 2 * (prefixLogDet k hk - prefixLogDet 0 (Nat.zero_le n)) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      have hih := ih (Nat.le_of_succ_le hk)
      have hs := hstep k hk
      have hterm : (Y (Fin.castLE hk (Fin.last k)) -
          vawPredictor (prefixCovariates X (Fin.castLE hk (Fin.last k)))
            (prefixResponses Y (Fin.castLE hk (Fin.last k))) lam
            (X (Fin.castLE hk (Fin.last k)))) ^ 2 =
          (Y ⟨k, hk⟩ - vawPredictor (prefixCovariates X ⟨k, hk⟩)
            (prefixResponses Y ⟨k, hk⟩) lam (X ⟨k, hk⟩)) ^ 2 := rfl
      have hsum_eq : (∑ x : Fin k,
          (Y (Fin.castLE hk x.castSucc) -
            vawPredictor (prefixCovariates X (Fin.castLE hk x.castSucc))
              (prefixResponses Y (Fin.castLE hk x.castSucc)) lam
              (X (Fin.castLE hk x.castSucc))) ^ 2) =
          ∑ t : Fin k,
            (Y (Fin.castLE (Nat.le_of_succ_le hk) t) -
              vawPredictor (prefixCovariates X (Fin.castLE (Nat.le_of_succ_le hk) t))
                (prefixResponses Y (Fin.castLE (Nat.le_of_succ_le hk) t)) lam
                (X (Fin.castLE (Nat.le_of_succ_le hk) t))) ^ 2 := rfl
      rw [hterm, hsum_eq]
      linarith [hih, hs]
  have hfull := hsum_k n le_rfl
  have h0_obj : prefixObj 0 (Nat.zero_le n) = 0 := by
    simp [prefixObj, ridgeObjective_def, empiricalSumSqLoss_def, ridgeEstimator_def]
  have h0_det : prefixLogDet 0 (Nat.zero_le n) =
      Real.log (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
    simp [prefixLogDet, unnormRegGram_def]
  have hn_det : prefixLogDet n le_rfl = Real.log (unnormRegGram X lam).det := by
    simp [prefixLogDet, unnormRegGram_def]
  have hn_obj : prefixObj n le_rfl ≤ ridgeObjective X Y lam ω := by
    simpa [prefixObj] using ridgeObjective_ridgeEstimator_le X Y hlam ω
  have hobj_ω : ridgeObjective X Y lam ω =
      (∑ t : Fin n, (Y t - ⟪ω, X t⟫_ℝ) ^ 2) + lam * ‖ω‖ ^ 2 := by
    rw [ridgeObjective_def, empiricalSumSqLoss_def]
  have hlhs_eq : (∑ t : Fin n,
      (Y (Fin.castLE le_rfl t) -
        vawPredictor (prefixCovariates X (Fin.castLE le_rfl t))
          (prefixResponses Y (Fin.castLE le_rfl t)) lam (X (Fin.castLE le_rfl t))) ^ 2) =
      ∑ t : Fin n,
        (Y t - vawPredictor (prefixCovariates X t) (prefixResponses Y t) lam (X t)) ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by simp
  rw [hlhs_eq, h0_obj, h0_det, hn_det] at hfull
  linarith

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma log_det_unnormRegGram_sub_le {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam r : ℝ} (hlam : 0 < lam) (hr : ∀ t : Fin n, ‖X t‖ ≤ r) :
    Real.log (unnormRegGram X lam).det -
        Real.log (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≤
      (d : ℝ) * Real.log (1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam)) := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let M : Matrix (Fin d) (Fin d) ℝ := (lam⁻¹) • unnormRegGram X lam
    have hM_pd : M.PosDef := (posDef_unnormRegGram X hlam).smul (inv_pos.mpr hlam)
    have hM_herm : M.IsHermitian :=
      (isHermitian_unnormRegGram X lam).smul (IsSelfAdjoint.all lam⁻¹)
    have hdet_eq : (unnormRegGram X lam).det / (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
        M.det := by
      have h1 : (unnormRegGram X lam).det = lam ^ d * M.det := by
        have hsmul : unnormRegGram X lam = lam • M := by
          simp only [M, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
        rw [hsmul, Matrix.det_smul, Fintype.card_fin]
      have h2 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det = lam ^ d := by
        rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      rw [h1, h2, mul_div_cancel_left₀ _ (pow_ne_zero d hlam.ne')]
    have hdetA : 0 < (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
      (Matrix.PosDef.one.smul hlam).det_pos
    have hdetB : 0 < (unnormRegGram X lam).det := (posDef_unnormRegGram X hlam).det_pos
    have hlog_div : Real.log (unnormRegGram X lam).det -
        Real.log (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det = Real.log M.det := by
      rw [← Real.log_div hdetB.ne' hdetA.ne', hdet_eq]
    rw [hlog_div]
    have heig_pos : ∀ i : Fin d, 0 < hM_herm.eigenvalues i := fun i ↦ hM_pd.eigenvalues_pos i
    have hdet_prod : M.det = ∏ i : Fin d, hM_herm.eigenvalues i := hM_herm.det_eq_prod_eigenvalues
    have htr_sum : M.trace = ∑ i : Fin d, hM_herm.eigenvalues i := hM_herm.trace_eq_sum_eigenvalues
    have htr_le : M.trace ≤ (d : ℝ) + (n : ℝ) * r ^ 2 / lam := by
      have h1 : M = (1 : Matrix (Fin d) (Fin d) ℝ) + lam⁻¹ • ∑ t : Fin n, outerProd (X t) := by
        simp only [M, unnormRegGram_def, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      rw [h1, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, Matrix.trace_sum,
        Fintype.card_fin]
      have hsum_tr : ∑ t : Fin n, (outerProd (X t)).trace ≤ (n : ℝ) * r ^ 2 := by
        calc ∑ t : Fin n, (outerProd (X t)).trace
            = ∑ t : Fin n, ‖X t‖ ^ 2 := Finset.sum_congr rfl fun t _ ↦ trace_outerProd (X t)
          _ ≤ ∑ _t : Fin n, r ^ 2 := Finset.sum_le_sum fun t _ ↦ by
              exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg
                ((norm_nonneg (X t)).trans (hr t))]; exact hr t)
          _ = (n : ℝ) * r ^ 2 := by simp
      have hsmul_le : lam⁻¹ • ∑ t : Fin n, (outerProd (X t)).trace ≤ (n : ℝ) * r ^ 2 / lam := by
        rw [smul_eq_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hsum_tr (inv_nonneg.mpr hlam.le)
      linarith
    have hamgm : (∏ i : Fin d, hM_herm.eigenvalues i) ≤ (M.trace / (d : ℝ)) ^ d := by
      have hgm_le := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin d ↦ (d : ℝ)⁻¹) hM_herm.eigenvalues
        (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d))
        (by simp [hd_pos.ne'])
        (fun i _ ↦ (heig_pos i).le)
      have hprod_eq : (∏ i : Fin d, hM_herm.eigenvalues i ^ (d : ℝ)⁻¹) =
          (∏ i : Fin d, hM_herm.eigenvalues i) ^ (d : ℝ)⁻¹ :=
        (finset_prod_rpow_of_nonneg Finset.univ hM_herm.eigenvalues
          (fun i _ ↦ (heig_pos i).le) (d : ℝ)⁻¹).symm
      have hsum_eq : (∑ i : Fin d, (d : ℝ)⁻¹ * hM_herm.eigenvalues i) = M.trace / (d : ℝ) := by
        rw [← Finset.mul_sum, ← htr_sum, div_eq_inv_mul]
      rw [hprod_eq, hsum_eq] at hgm_le
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg
        (Finset.prod_nonneg fun i _ ↦ (heig_pos i).le) _) hgm_le (Nat.cast_nonneg d)
      rw [← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ (heig_pos i).le),
        inv_mul_cancel₀ hd_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
      exact hpow
    have htr_div_le : M.trace / (d : ℝ) ≤ 1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam) := by
      calc M.trace / (d : ℝ)
          ≤ ((d : ℝ) + (n : ℝ) * r ^ 2 / lam) / (d : ℝ) :=
            div_le_div_of_nonneg_right htr_le hd_pos.le
        _ = 1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam) := by field_simp
    have htr_pos : 0 < M.trace / (d : ℝ) :=
      div_pos (htr_sum ▸ Finset.sum_pos (fun i _ ↦ heig_pos i)
        ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩) hd_pos
    have hdet_le_pow : M.det ≤ (1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam)) ^ d := by
      rw [hdet_prod]
      exact hamgm.trans (pow_le_pow_left₀ htr_pos.le htr_div_le d)
    have hlog_le : Real.log M.det ≤
        Real.log ((1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam)) ^ d) :=
      Real.log_le_log hM_pd.det_pos hdet_le_pow
    simpa [Real.log_pow] using hlog_le

private lemma convexOn_sq_univ : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h0 : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
              rw [hab, mul_one, mul_one]
        _ = a * b * (x - y) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    simp only [smul_eq_mul]
    linarith⟩

private lemma measurable_vawPredictor_prefix {d n : ℕ} (lam : ℝ) (t : Fin n) :
    Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
        (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) := by
  let S : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) →
      Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ (lam • 1 + ∑ k : Fin t.1, outerProd ((p.2 (Fin.castLE (le_of_lt t.2) k)).1)) +
      outerProd p.1.1
  have hS_meas : Measurable S := by
    refine Measurable.of_eval_matrix _ fun a b ↦ ?_
    have hfun : (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        S p a b) =
        fun p ↦ (if a = b then lam else 0) +
          (∑ k : Fin t.1,
            (p.2 (Fin.castLE (le_of_lt t.2) k)).1.ofLp a *
            (p.2 (Fin.castLE (le_of_lt t.2) k)).1.ofLp b) +
          p.1.1.ofLp a * p.1.1.ofLp b := by
      ext p; simp [S, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply, outerProd_apply]
    rw [hfun]
    have hx0 : Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.1.ofLp) :=
      (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (measurable_fst.comp measurable_fst)
    have hxk : ∀ k : Fin t.1, Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.2 (Fin.castLE (le_of_lt t.2) k)).1.ofLp) := fun k ↦
      (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp
        (measurable_fst.comp ((measurable_pi_apply (Fin.castLE (le_of_lt t.2) k)).comp
          measurable_snd))
    refine (Measurable.const_add (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply a).comp (hxk k)).mul ((measurable_pi_apply b).comp (hxk k))) _).add
      (((measurable_pi_apply a).comp hx0).mul ((measurable_pi_apply b).comp hx0))
  have hx_meas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hrhs_meas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∑ k : Fin t.1,
        (p.2 (Fin.castLE (le_of_lt t.2) k)).2 • (p.2 (Fin.castLE (le_of_lt t.2) k)).1) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hy : Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.2 (Fin.castLE (le_of_lt t.2) k)).2) :=
      measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)
    have hx : Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.2 (Fin.castLE (le_of_lt t.2) k)).1) :=
      measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
    exact hy.smul hx
  have heq : (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
        (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) =
      fun p ↦ ⟪(S p).pinv.toEuclideanLin
        (∑ k : Fin t.1, (p.2 (Fin.castLE (le_of_lt t.2) k)).2 •
          (p.2 (Fin.castLE (le_of_lt t.2) k)).1), p.1.1⟫_ℝ := by
    ext p; rfl
  have hS_herm : ∀ p, (S p).IsHermitian := fun p ↦ by
    rw [Matrix.isHermitian_iff_isSymm]; ext a b
    simp [S, Matrix.add_apply, Matrix.one_apply, eq_comm, Matrix.sum_apply,
      outerProd_apply, mul_comm]
  have hPinv_meas : Measurable (fun p ↦ (S p).pinv) :=
    measurable_pinv_of_isHermitian hS_meas hS_herm
  rw [heq]
  exact continuous_inner.measurable.comp
    ((measurable_toEuclideanLin_apply hPinv_meas hrhs_meas).prodMk hx_meas)

private lemma abs_vawPredictor_le_of_pos {d t : ℕ} (X : Fin t → EuclideanSpace ℝ (Fin d))
    (Y : Fin t → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    |vawPredictor X Y lam x| ≤ Real.sqrt (∑ k : Fin t, Y k ^ 2) := by
  let X' : Fin (t + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x
  let Y' : Fin (t + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) Y 0
  have hgram' : vawGram X lam x = unnormRegGram X' lam := by
    rw [vawGram_def, unnormRegGram_def, Fin.sum_univ_castSucc, add_assoc]; simp [X']
  have hsum' : (∑ i : Fin t, Y i • X i) = ∑ i : Fin (t + 1), Y' i • X' i := by
    rw [Fin.sum_univ_castSucc]; simp [X', Y']
  have hvaw_eq : vawPredictor X Y lam x = ⟪ridgeEstimator X' Y' lam, x⟫_ℝ := by
    rw [vawPredictor_def, vawWeight_eq_inv_of_pos X Y hlam x, ridgeEstimator_def, hgram', hsum']
  have hmin := ridgeObjective_ridgeEstimator_le X' Y' hlam 0
  rw [ridgeObjective_def, ridgeObjective_def, empiricalSumSqLoss_def,
    empiricalSumSqLoss_def] at hmin
  have hloss_0 : (∑ i : Fin (t + 1), (Y' i - ⟪(0 : EuclideanSpace ℝ (Fin d)), X' i⟫_ℝ) ^ 2) +
      lam * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ k : Fin t, Y k ^ 2 := by
    rw [Fin.sum_univ_castSucc]; simp [Y']
  rw [hloss_0] at hmin
  have hlast : (⟪ridgeEstimator X' Y' lam, x⟫_ℝ) ^ 2 ≤ ∑ k : Fin t, Y k ^ 2 := by
    have hmem : (Y' (Fin.last t) - ⟪ridgeEstimator X' Y' lam, X' (Fin.last t)⟫_ℝ) ^ 2 ≤
        ∑ i : Fin (t + 1), (Y' i - ⟪ridgeEstimator X' Y' lam, X' i⟫_ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin (t + 1) ↦
        (Y' i - ⟪ridgeEstimator X' Y' lam, X' i⟫_ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (Fin.last t))
    have heval : (Y' (Fin.last t) - ⟪ridgeEstimator X' Y' lam, X' (Fin.last t)⟫_ℝ) ^ 2 =
        (⟪ridgeEstimator X' Y' lam, x⟫_ℝ) ^ 2 := by simp [X', Y']
    have hlam_nn : 0 ≤ lam * ‖ridgeEstimator X' Y' lam‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    linarith
  rw [hvaw_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hlast

private lemma integrable_prod_vawPrefix_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam) (t : Fin n) :
    Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
          (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2)
      (P.prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hmeas_y : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hmeas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
        (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2) :=
    (continuous_pow 2).measurable.comp (hmeas_y.sub (measurable_vawPredictor_prefix lam t))
  have hint_y1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * z.2 ^ 2) P :=
    hY.integrable_sq.const_mul 2
  have hint_ysum : Integrable (fun u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      2 * ∑ k : Fin n, (u k).2 ^ 2) μn :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) k).integrable_comp_of_integrable
        hY.integrable_sq).const_mul 2
  have hint_dom : Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        2 * p.1.2 ^ 2 + 2 * ∑ k : Fin n, (p.2 k).2 ^ 2)
      (P.prod μn) :=
    (hint_y1.comp_fst μn).add (hint_ysum.comp_snd P)
  refine hint_dom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hpred := abs_vawPredictor_le_of_pos (prefixCovariates (fun k ↦ (p.2 k).1) t)
    (prefixResponses (fun k ↦ (p.2 k).2) t) hlam p.1.1
  have hsq_le : (vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
      (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2 ≤
      ∑ k : Fin n, (p.2 k).2 ^ 2 := by
    have h1 := sq_le_sq.mpr (hpred.trans (le_abs_self _))
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    calc (vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
          (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2
        ≤ ∑ k : Fin t.1, (prefixResponses (fun j ↦ (p.2 j).2) t k) ^ 2 := h1
      _ ≤ ∑ j : Fin n, (p.2 j).2 ^ 2 := by
          have hfin : ∑ k : Fin t.1, (p.2 (Fin.castLE (le_of_lt t.2) k)).2 ^ 2 ≤
              ∑ j : Fin n, (p.2 j).2 ^ 2 := by
            rw [← Finset.sum_image (f := fun j : Fin n ↦ (p.2 j).2 ^ 2)
              (g := Fin.castLE (le_of_lt t.2))
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          simpa [prefixResponses_def] using hfin
  nlinarith [sq_nonneg (p.1.2 + vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
    (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1)]

private lemma integrable_prod_avgVaw_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.1.2 - avgVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam p.1.1) ^ 2)
      (P.prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hmeas_y : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hmeas_avg : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      avgVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam p.1.1) := by
    have heq : (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        avgVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam p.1.1) =
        fun p ↦ (n : ℝ)⁻¹ * ∑ t : Fin n,
          vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
            (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1 := rfl
    rw [heq]
    exact (Finset.measurable_sum Finset.univ fun t _ ↦
      measurable_vawPredictor_prefix lam t).const_mul _
  have hmeas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      (p.1.2 - avgVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam p.1.1) ^ 2) :=
    (continuous_pow 2).measurable.comp (hmeas_y.sub hmeas_avg)
  have hint_sum : Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (n : ℝ)⁻¹ * ∑ t : Fin n,
          (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
            (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2)
      (P.prod μn) :=
    (integrable_finsetSum Finset.univ fun t _ ↦
      integrable_prod_vawPrefix_sq hY hlam t).const_mul _
  refine hint_sum.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff_avg : p.1.2 - avgVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam p.1.1 =
      ∑ t : Fin n, ((n : ℝ)⁻¹ •
        (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
          (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1)) := by
    rw [avgVawPredictor_def, ← Finset.smul_sum, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  rw [hdiff_avg]
  have hj := convexOn_sq_univ.map_sum_le (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
    (p := fun t : Fin n ↦ p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
      (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
  simpa [smul_eq_mul, Finset.mul_sum] using hj

/-- Integrability of `s ↦ erisk P (avgVawPredictor ... lam)` on `P^n`. -/
theorem integrable_erisk_avgVawPredictor {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      erisk P (avgVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam))
      (Measure.pi fun _ : Fin n ↦ P) := by
  let G : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ avgVawPredictor (fun k ↦ (u k).1) (fun k ↦ (u k).2) lam x
  exact (integral_loo_sq_eq_integral_predictorRisk G
    (integrable_prod_avgVaw_sq hn hY hlam)).1

private lemma integral_prefix_vaw_eq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {lam : ℝ} (t : Fin n) :
    (∫ p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
        (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
          (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2
        ∂(P.prod (Measure.pi fun _ : Fin n ↦ P))) =
      ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        ((s t).2 - vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
          (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (Fin.pos t).ne').ne'
  let e_n := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d) × ℝ) t
  have he_n : MeasurePreserving e_n (Measure.pi fun _ : Fin (m + 1) ↦ P)
      (P.prod (Measure.pi fun _ : Fin m ↦ P)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) t
  let ι : Fin t.1 → Fin m := Fin.castLE (Nat.lt_succ_iff.mp t.2)
  have hsuccAbove_ι : ∀ k : Fin t.1, t.succAbove (ι k) = Fin.castLE (le_of_lt t.2) k := by
    intro k
    have hk : (ι k).castSucc < t := by change (k : ℕ) < t.1; exact k.2
    rw [Fin.succAbove_of_castSucc_lt _ _ hk]; rfl
  let g : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun q ↦ (q.1.2 - vawPredictor (fun k : Fin t.1 ↦ (q.2 (ι k)).1)
      (fun k : Fin t.1 ↦ (q.2 (ι k)).2) lam q.1.1) ^ 2
  have hg_lhs : (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin (m + 1) → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
        (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2) =
      fun p ↦ g (p.1, t.removeNth p.2) := by
    ext p; simp [g, prefixCovariates_def, prefixResponses_def, Fin.removeNth, hsuccAbove_ι]
  have hg_rhs : (fun s : Fin (m + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((s t).2 - vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
        (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2) =
      fun s ↦ g (e_n s) := by
    ext s
    simp [g, e_n, MeasurableEquiv.piFinSuccAbove_apply, prefixCovariates_def,
      prefixResponses_def, Fin.removeNth, hsuccAbove_ι]
  have hmp_rem : MeasurePreserving (t.removeNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d) × ℝ))
      (Measure.pi fun _ : Fin (m + 1) ↦ P) (Measure.pi fun _ : Fin m ↦ P) :=
    ⟨measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (t.succAbove j), by
      have hmap : Measure.map (t.removeNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d) × ℝ))
          (Measure.pi fun _ : Fin (m + 1) ↦ P) =
          Measure.map Prod.snd (Measure.map e_n (Measure.pi fun _ : Fin (m + 1) ↦ P)) := by
        rw [Measure.map_map measurable_snd he_n.measurable]; rfl
      rw [hmap, he_n.map_eq, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hmp_prod : MeasurePreserving
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin (m + 1) → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.1, t.removeNth p.2))
      (P.prod (Measure.pi fun _ : Fin (m + 1) ↦ P))
      (P.prod (Measure.pi fun _ : Fin m ↦ P)) :=
    (MeasurePreserving.id P).prod hmp_rem
  have hg_meas : Measurable g := by
    let p_emb : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin (m + 1) → EuclideanSpace ℝ (Fin d) × ℝ) :=
      fun q ↦ (q.1, e_n.symm q)
    have hp_meas : Measurable p_emb := measurable_fst.prodMk e_n.symm.measurable
    have hg_eq : g = (fun p ↦ (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
        (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2) ∘ p_emb := by
      ext q
      have hsucc : ∀ k : Fin t.1,
          (e_n.symm q) (Fin.castLE (le_of_lt t.2) k) = q.2 (ι k) := fun k ↦ by
        rw [← hsuccAbove_ι k]
        simp [e_n, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
      simp [g, p_emb, prefixCovariates_def, prefixResponses_def, hsucc]
    have hmeas_y : Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin (m + 1) → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.2) :=
      measurable_snd.comp measurable_fst
    rw [hg_eq]
    exact ((continuous_pow 2).measurable.comp
      (hmeas_y.sub (measurable_vawPredictor_prefix lam t))).comp hp_meas
  rw [hg_lhs, hg_rhs]
  have hL : (∫ p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin (m + 1) → EuclideanSpace ℝ (Fin d) × ℝ),
        g (p.1, t.removeNth p.2) ∂(P.prod (Measure.pi fun _ : Fin (m + 1) ↦ P))) =
      ∫ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin m → EuclideanSpace ℝ (Fin d) × ℝ),
        g q ∂(P.prod (Measure.pi fun _ : Fin m ↦ P)) := by
    rw [← hmp_prod.map_eq, MeasureTheory.integral_map hmp_prod.measurable.aemeasurable
      hg_meas.aestronglyMeasurable]
  have hR : (∫ s : Fin (m + 1) → EuclideanSpace ℝ (Fin d) × ℝ,
        g (e_n s) ∂(Measure.pi fun _ : Fin (m + 1) ↦ P)) =
      ∫ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin m → EuclideanSpace ℝ (Fin d) × ℝ),
        g q ∂(P.prod (Measure.pi fun _ : Fin m ↦ P)) := by
    rw [← he_n.map_eq, MeasureTheory.integral_map he_n.measurable.aemeasurable
      hg_meas.aestronglyMeasurable]
  exact hL.trans hR.symm

/-- **Online-to-Batch VAW Excess-Risk Theorem**: for any `0 < n`, `0 < lam`,
`[IsProbabilityMeasure P]`, `IsCovariateBounded P r`, `IsResponseBounded P m`, and **any**
`ω : EuclideanSpace ℝ (Fin d)`,
`𝔼[R(f̃^{VAW}_λ)] - R(ω) ≤ (λ / n) * ‖ω‖^2 + (d * m^2 / n) * log(1 + n * r^2 / (d * λ))`. -/
theorem avgVawPredictor_excess_risk_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {r m lam : ℝ} (hr : IsCovariateBounded P r) (hm : IsResponseBounded P m) (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        erisk P (avgVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam)
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ω ≤
      (lam * ‖ω‖ ^ 2) / (n : ℝ) +
        ((d : ℝ) * m ^ 2 / (n : ℝ)) * Real.log (1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam)) := by
  have hY : HasSquareIntegrableResponse P := hm.hasSquareIntegrableResponse
  have hX : MemLp Prod.fst 2 P := hr.memLp_fst 2
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hint_prod := integrable_prod_avgVaw_sq hn hY hlam
  have hfubini : (∫ u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      erisk P (avgVawPredictor (fun k ↦ (u k).1) (fun k ↦ (u k).2) lam) ∂μn) =
      ∫ p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
        (p.1.2 - avgVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam p.1.1) ^ 2
        ∂(P.prod μn) := by
    rw [integral_prod_symm _ hint_prod]
    rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt_jensen : ∀ p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      (p.1.2 - avgVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam p.1.1) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ t : Fin n,
        (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
          (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2 := by
    intro p
    have hdiff_avg : p.1.2 - avgVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) lam p.1.1 =
        ∑ t : Fin n, ((n : ℝ)⁻¹ •
          (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
            (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1)) := by
      rw [avgVawPredictor_def, ← Finset.smul_sum, smul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    rw [hdiff_avg]
    have hj := convexOn_sq_univ.map_sum_le (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
      (p := fun t : Fin n ↦ p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
        (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    simpa [smul_eq_mul, Finset.mul_sum] using hj
  have hint_sum_prod : Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (n : ℝ)⁻¹ * ∑ t : Fin n,
          (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
            (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2)
      (P.prod μn) :=
    (integrable_finsetSum Finset.univ fun t _ ↦
      integrable_prod_vawPrefix_sq hY hlam t).const_mul _
  have hle_prod := integral_mono hint_prod hint_sum_prod hpt_jensen
  rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦
    integrable_prod_vawPrefix_sq hY hlam t] at hle_prod
  have hsum_eq : (∑ t : Fin n,
      ∫ p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
        (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
          (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2
        ∂(P.prod μn)) =
      ∑ t : Fin n,
        ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          ((s t).2 - vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
            (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2 ∂μn :=
    Finset.sum_congr rfl fun t _ ↦ integral_prefix_vaw_eq t
  have hint_t : ∀ t : Fin n, Integrable
      (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        ((s t).2 - vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
          (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2) μn := by
    intro t
    have hmeas_t : Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        ((s t).2 - vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
          (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2) := by
      have heq : (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          ((s t).2 - vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
            (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2) =
          (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
            (p.1.2 - vawPredictor (prefixCovariates (fun k ↦ (p.2 k).1) t)
              (prefixResponses (fun k ↦ (p.2 k).2) t) lam p.1.1) ^ 2) ∘
            fun s ↦ (s t, s) := rfl
      have hmeas_y : Measurable (fun p :
          (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.2) :=
        measurable_snd.comp measurable_fst
      rw [heq]
      exact ((continuous_pow 2).measurable.comp
        (hmeas_y.sub (measurable_vawPredictor_prefix lam t))).comp
        ((measurable_pi_apply t).prodMk measurable_id)
    have hint_dom : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        2 * (s t).2 ^ 2 + 2 * ∑ j : Fin n, (s j).2 ^ 2) μn :=
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) t).integrable_comp_of_integrable
        (hY.integrable_sq.const_mul 2)).add
        ((integrable_finsetSum Finset.univ fun j _ ↦
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) j).integrable_comp_of_integrable
            hY.integrable_sq).const_mul 2)
    refine hint_dom.mono' hmeas_t.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpred := abs_vawPredictor_le_of_pos (prefixCovariates (fun k ↦ (s k).1) t)
      (prefixResponses (fun k ↦ (s k).2) t) hlam (s t).1
    have hsq_le : (vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
        (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2 ≤
        ∑ j : Fin n, (s j).2 ^ 2 := by
      have h1 := sq_le_sq.mpr (hpred.trans (le_abs_self _))
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      calc (vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
            (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2
          ≤ ∑ k : Fin t.1, (prefixResponses (fun j ↦ (s j).2) t k) ^ 2 := h1
        _ ≤ ∑ j : Fin n, (s j).2 ^ 2 := by
            have hfin : ∑ k : Fin t.1, (s (Fin.castLE (le_of_lt t.2) k)).2 ^ 2 ≤
                ∑ j : Fin n, (s j).2 ^ 2 := by
              rw [← Finset.sum_image (f := fun j : Fin n ↦ (s j).2 ^ 2)
                (g := Fin.castLE (le_of_lt t.2))
                (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
            simpa [prefixResponses_def] using hfin
    nlinarith [sq_nonneg ((s t).2 + vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
      (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1)]
  have hint_star : ∀ t : Fin n, Integrable
      (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ ((s t).2 - ⟪ω, (s t).1⟫_ℝ) ^ 2) μn :=
    fun t ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) t).integrable_comp_of_integrable
        (integrable_sq_sub_inner_of_memLp hX hY ω)
  have hint_star_eq : ∀ t : Fin n,
      (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, ((s t).2 - ⟪ω, (s t).1⟫_ℝ) ^ 2 ∂μn) =
      risk P ω := by
    intro t
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) :=
      by fun_prop
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) t
    have him : (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2
        ∂Measure.map (Function.eval t) μn) =
        ∫ s, ((s t).2 - ⟪ω, (s t).1⟫_ℝ) ^ 2 ∂μn :=
      MeasureTheory.integral_map (measurable_pi_apply t).aemeasurable
        hcont.measurable.aestronglyMeasurable
    rw [hmp.map_eq] at him
    simpa [risk_def] using him.symm
  have hrisk_eq : risk P ω = (n : ℝ)⁻¹ * ∑ t : Fin n,
      ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, ((s t).2 - ⟪ω, (s t).1⟫_ℝ) ^ 2 ∂μn := by
    simp_rw [hint_star_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hint_diff : Integrable
      (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (∑ t : Fin n,
          ((s t).2 - vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
            (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2) -
        ∑ t : Fin n, ((s t).2 - ⟪ω, (s t).1⟫_ℝ) ^ 2) μn :=
    (integrable_finsetSum Finset.univ fun t _ ↦ hint_t t).sub
      (integrable_finsetSum Finset.univ fun t _ ↦ hint_star t)
  have hae_regret : ∀ᵐ s ∂μn,
      (∑ t : Fin n,
        ((s t).2 - vawPredictor (prefixCovariates (fun k ↦ (s k).1) t)
          (prefixResponses (fun k ↦ (s k).2) t) lam (s t).1) ^ 2) -
      (∑ t : Fin n, ((s t).2 - ⟪ω, (s t).1⟫_ℝ) ^ 2) ≤
      lam * ‖ω‖ ^ 2 +
        (d : ℝ) * m ^ 2 * Real.log (1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam)) := by
    have hall_x : ∀ t : Fin n, ∀ᵐ s ∂μn, ‖(s t).1‖ ≤ r := fun t ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) t).quasiMeasurePreserving.ae hr.2
    have hall_y : ∀ t : Fin n, ∀ᵐ s ∂μn, |(s t).2| ≤ m := fun t ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) t).quasiMeasurePreserving.ae hm.2
    rw [← eventually_all] at hall_x hall_y
    filter_upwards [hall_x, hall_y] with s hsx hsy
    have hreg := vaw_regret_le (fun k ↦ (s k).1) (fun k ↦ (s k).2) hlam hsy ω
    have hld := log_det_unnormRegGram_sub_le (fun k ↦ (s k).1) hlam hsx
    have hm_nn : 0 ≤ m ^ 2 := sq_nonneg m
    have hmul := mul_le_mul_of_nonneg_left hld hm_nn
    linarith
  have hint_le := integral_mono_ae hint_diff (integrable_const _) hae_regret
  rw [integral_const, probReal_univ, one_smul,
    integral_sub (integrable_finsetSum Finset.univ fun t _ ↦ hint_t t)
      (integrable_finsetSum Finset.univ fun t _ ↦ hint_star t),
    integral_finsetSum Finset.univ fun t _ ↦ hint_t t,
    integral_finsetSum Finset.univ fun t _ ↦ hint_star t] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hn_pos.le)
  have hrhs_eq : (n : ℝ)⁻¹ * (lam * ‖ω‖ ^ 2 +
      (d : ℝ) * m ^ 2 * Real.log (1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam))) =
      (lam * ‖ω‖ ^ 2) / (n : ℝ) +
        ((d : ℝ) * m ^ 2 / (n : ℝ)) * Real.log (1 + (n : ℝ) * r ^ 2 / ((d : ℝ) * lam)) := by
    ring
  rw [hfubini]
  change (∫ (x : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)),
      (x.1.2 - avgVawPredictor (fun k ↦ (x.2 k).1) (fun k ↦ (x.2 k).2) lam x.1.1) ^ 2
      ∂P.prod μn) ≤ _ at hle_prod
  rw [hsum_eq] at hle_prod
  rw [hrisk_eq]
  linarith [hle_prod, hmul, hrhs_eq]

/-- **Tuned VAW Logarithmic Excess-Risk Bound**: taking `λ* = tunedVawLambda d m b = d m^2 / b^2`
for `0 < d`, `0 < m`, `0 < b`, and `0 < n`, under `IsBoundedRegressionLaw P r m` and any
`ωStar ∈ ballConstraint d b`,
`𝔼[R(f̃^{VAW}_{λ*})] - R(ωStar) ≤
  (d * m^2 / n) * (1 + log(1 + r^2 * b^2 * n / (d^2 * m^2)))`. -/
theorem avgVawPredictor_tuned_excess_risk_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hd : 0 < d) (hn : 0 < n)
    {r b m : ℝ} (hb : 0 < b) (hm_pos : 0 < m) (hLaw : IsBoundedRegressionLaw P r m)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hωStar : ωStar ∈ ballConstraint d b) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        erisk P (avgVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2) (tunedVawLambda d m b))
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      ((d : ℝ) * m ^ 2 / (n : ℝ)) *
        (1 + Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2))) := by
  have hlam : 0 < tunedVawLambda d m b := by rw [tunedVawLambda_def]; positivity
  have h1 := avgVawPredictor_excess_risk_le hn hLaw.1 hLaw.2 hlam ωStar
  have hnorm : ‖ωStar‖ ≤ b := mem_ballConstraint_iff.mp hωStar
  have hsq : ‖ωStar‖ ^ 2 ≤ b ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hb.le]; exact hnorm)
  have hfirst : (tunedVawLambda d m b * ‖ωStar‖ ^ 2) / (n : ℝ) ≤ (d : ℝ) * m ^ 2 / (n : ℝ) := by
    rw [tunedVawLambda_def]
    have hmul : ((d : ℝ) * m ^ 2 / b ^ 2) * ‖ωStar‖ ^ 2 ≤ ((d : ℝ) * m ^ 2 / b ^ 2) * b ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hcancel : ((d : ℝ) * m ^ 2 / b ^ 2) * b ^ 2 = (d : ℝ) * m ^ 2 := by field_simp
    rw [hcancel] at hmul
    exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n)
  have harg : (n : ℝ) * r ^ 2 / ((d : ℝ) * tunedVawLambda d m b) =
      r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2) := by
    rw [tunedVawLambda_def]; field_simp
  rw [harg] at h1
  linarith

/-- Multiplicative logarithmic form of the tuned VAW excess-risk bound when
`1 ≤ r^2 * b^2 * n / (d^2 * m^2)`:
`𝔼[R(f̃^{VAW}_{λ*})] - R(ωStar) ≤
  (1 + (Real.log 2)⁻¹) * ((d * m^2 / n) * log(1 + r^2 * b^2 * n / (d^2 * m^2)))`. -/
theorem avgVawPredictor_tuned_excess_risk_le_mul_log {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hd : 0 < d) (hn : 0 < n)
    {r b m : ℝ} (hb : 0 < b) (hm_pos : 0 < m) (hLaw : IsBoundedRegressionLaw P r m)
    (hlarge : (d : ℝ) ^ 2 * m ^ 2 ≤ r ^ 2 * b ^ 2 * (n : ℝ))
    {ωStar : EuclideanSpace ℝ (Fin d)} (hωStar : ωStar ∈ ballConstraint d b) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        erisk P (avgVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2) (tunedVawLambda d m b))
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      (1 + (Real.log 2)⁻¹) *
        (((d : ℝ) * m ^ 2 / (n : ℝ)) *
          Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2))) := by
  have h1 := avgVawPredictor_tuned_excess_risk_le hd hn hb hm_pos hLaw hωStar
  have hd2m2 : 0 < (d : ℝ) ^ 2 * m ^ 2 := by positivity
  have hge1 : 1 ≤ r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2) :=
    (one_le_div hd2m2).mpr hlarge
  have hge2 : (2 : ℝ) ≤ 1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2) := by linarith
  have hlog2 : Real.log 2 ≤ Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2)) :=
    Real.log_le_log (by norm_num) hge2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone : 1 ≤ (Real.log 2)⁻¹ * Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) /
      ((d : ℝ) ^ 2 * m ^ 2)) := by
    rw [← div_eq_inv_mul, one_le_div hlog2_pos]; exact hlog2
  have hcoeff : 1 + Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2)) ≤
      (1 + (Real.log 2)⁻¹) *
        Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2)) := by
    linarith
  have hmul : ((d : ℝ) * m ^ 2 / (n : ℝ)) *
      (1 + Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2))) ≤
      ((d : ℝ) * m ^ 2 / (n : ℝ)) *
        ((1 + (Real.log 2)⁻¹) *
          Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((d : ℝ) ^ 2 * m ^ 2))) :=
    mul_le_mul_of_nonneg_left hcoeff (by positivity)
  linarith

/-- Divergence of the linear-in-`b` regularization penalty `(d m^2 / b) ‖ω‖^2 / n` at `d = 1`,
`m = 1`, `r = 1`, and `‖ω‖ = b`: the penalty `((1 / b) * b^2) / n = b / n` grows linearly in `b`,
exceeding `C * (1 / n) * log(1 + b^2 * n)` for large `b`. -/
theorem vaw_naive_lambda_diverges_counterexample (C : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ b : ℝ, 0 < b ∧
      C * ((1 : ℝ) / (n : ℝ)) * Real.log (1 + (b ^ 2 * (n : ℝ))) <
        ((1 : ℝ) / b) * b ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_exists : ∃ k : ℕ, 1 ≤ k ∧ C * (Real.log (2 * (n : ℝ)) + 2 * (k : ℝ)) <
      (k : ℝ) ^ 2 / 2 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * |C| * (|Real.log (2 * (n : ℝ))| + 4)) 4)
    have hK4 : (4 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < (K : ℝ) := by linarith
      exact_mod_cast this.le
    refine ⟨K, hK1, ?_⟩
    have hKC : 2 * |C| * (|Real.log (2 * (n : ℝ))| + 4) < (K : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hK
    have hlog_bd : Real.log (2 * (n : ℝ)) + 2 * (K : ℝ) ≤
        |Real.log (2 * (n : ℝ))| + 2 * (K : ℝ) :=
      add_le_add (le_abs_self _) le_rfl
    have h1 : C * (Real.log (2 * (n : ℝ)) + 2 * (K : ℝ)) ≤
        |C| * (|Real.log (2 * (n : ℝ))| + 2 * (K : ℝ)) := by
      calc C * (Real.log (2 * (n : ℝ)) + 2 * (K : ℝ))
          ≤ |C * (Real.log (2 * (n : ℝ)) + 2 * (K : ℝ))| := le_abs_self _
        _ = |C| * |Real.log (2 * (n : ℝ)) + 2 * (K : ℝ)| := abs_mul _ _
        _ ≤ |C| * (|Real.log (2 * (n : ℝ))| + |2 * (K : ℝ)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg C)
        _ = |C| * (|Real.log (2 * (n : ℝ))| + 2 * (K : ℝ)) := by
            congr 2; exact abs_of_nonneg (by positivity)
    have h2 : |C| * (|Real.log (2 * (n : ℝ))| + 2 * (K : ℝ)) ≤
        |C| * (|Real.log (2 * (n : ℝ))| + 4) * (K : ℝ) := by
      have h3 : |Real.log (2 * (n : ℝ))| + 2 * (K : ℝ) ≤
          (|Real.log (2 * (n : ℝ))| + 4) * (K : ℝ) := by
        nlinarith [abs_nonneg (Real.log (2 * (n : ℝ)))]
      calc |C| * (|Real.log (2 * (n : ℝ))| + 2 * (K : ℝ))
          ≤ |C| * ((|Real.log (2 * (n : ℝ))| + 4) * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
        _ = |C| * (|Real.log (2 * (n : ℝ))| + 4) * (K : ℝ) := by ring
    nlinarith
  rcases hk_exists with ⟨k, hk1, hk_ineq⟩
  refine ⟨Real.exp k, Real.exp_pos k, ?_⟩
  have hexp2 : (Real.exp k) ^ 2 = Real.exp (2 * (k : ℝ)) := by
    rw [← Real.exp_nat_mul]; simp [mul_comm]
  have h1le : (1 : ℝ) ≤ (Real.exp k) ^ 2 * (n : ℝ) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp k := Real.one_le_exp (Nat.cast_nonneg k)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    nlinarith [sq_nonneg (Real.exp k - 1)]
  have hlog_le : Real.log (1 + (Real.exp k) ^ 2 * (n : ℝ)) ≤
      Real.log (2 * (n : ℝ)) + 2 * (k : ℝ) := by
    have hle : 1 + (Real.exp k) ^ 2 * (n : ℝ) ≤ 2 * (n : ℝ) * Real.exp (2 * (k : ℝ)) := by
      rw [← hexp2]; linarith
    calc Real.log (1 + (Real.exp k) ^ 2 * (n : ℝ))
        ≤ Real.log (2 * (n : ℝ) * Real.exp (2 * (k : ℝ))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (2 * (n : ℝ)) + Real.log (Real.exp (2 * (k : ℝ))) :=
          Real.log_mul (by positivity) (Real.exp_pos _).ne'
      _ = Real.log (2 * (n : ℝ)) + 2 * (k : ℝ) := by rw [Real.log_exp]
  have hexp_lb : (k : ℝ) ^ 2 / 2 < Real.exp k := by
    have hpow3 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at hpow3
    simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hpow3
    linarith
  have hrhs_eq : ((1 : ℝ) / Real.exp k) * (Real.exp k) ^ 2 / (n : ℝ) = Real.exp k / (n : ℝ) := by
    have hne : Real.exp k ≠ 0 := (Real.exp_pos k).ne'
    field_simp
  rw [hrhs_eq]
  rcases le_total 0 C with hC0 | hC0
  · have hmul1 : C * ((1 : ℝ) / (n : ℝ)) * Real.log (1 + (Real.exp k) ^ 2 * (n : ℝ)) ≤
        C * ((1 : ℝ) / (n : ℝ)) * (Real.log (2 * (n : ℝ)) + 2 * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hmul2 : C * ((1 : ℝ) / (n : ℝ)) * (Real.log (2 * (n : ℝ)) + 2 * (k : ℝ)) <
        Real.exp k / (n : ℝ) := by
      have h3 : C * (Real.log (2 * (n : ℝ)) + 2 * (k : ℝ)) < Real.exp k := hk_ineq.trans hexp_lb
      have h4 := div_lt_div_of_pos_right h3 hn_pos
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h4
    exact hmul1.trans_lt hmul2
  · have hlog_nn : 0 ≤ Real.log (1 + (Real.exp k) ^ 2 * (n : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hmul1 : C * ((1 : ℝ) / (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 (div_nonneg zero_le_one hn_pos.le)
    have hlhs_np : C * ((1 : ℝ) / (n : ℝ)) * Real.log (1 + (Real.exp k) ^ 2 * (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hmul1 hlog_nn
    exact hlhs_np.trans_lt (div_pos (Real.exp_pos k) hn_pos)

/-- **Counterexample to the Untuned `λ = d m^2 / b` Logarithmic Bound on Genuine Carriers**:
for every constant `C : ℝ`, there exist `n > 0`, `b > 0`, `r > 0`, `m > 0`, a Borel probability
measure `P` on `EuclideanSpace ℝ (Fin 1) × ℝ` satisfying `IsBoundedRegressionLaw P r m`, and an
optimal linear predictor `ωStar` satisfying `IsOptimalPredictor P b ωStar` (`risk P ωStar = 0`)
such that the expected excess risk of `avgVawPredictor` at the un-squared parameter `(1 * m^2) / b`
strictly exceeds `C * ((1 * m^2 / n) * log(1 + r^2 * b^2 * n / (1^2 * m^2)))`. -/
theorem not_avgVawPredictor_naive_lambda_bound (C : ℝ) :
    ∃ (n : ℕ) (b r m : ℝ) (P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ))
      (ωStar : EuclideanSpace ℝ (Fin 1)),
      0 < n ∧ 0 < b ∧ 0 < r ∧ 0 < m ∧
      IsProbabilityMeasure P ∧
      IsBoundedRegressionLaw P r m ∧
      IsOptimalPredictor P b ωStar ∧
      risk P ωStar = 0 ∧
      C * (((1 : ℝ) * m ^ 2 / (n : ℝ)) *
          Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((1 : ℝ) ^ 2 * m ^ 2))) <
        (∫ s : Fin n → EuclideanSpace ℝ (Fin 1) × ℝ,
            predictorRisk P
              (avgVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2) ((1 : ℝ) * m ^ 2 / b))
            ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar := by
  let K : ℝ := max |C| 1
  have hK1 : 1 ≤ K := le_max_right |C| 1
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (16 * K * |Real.log (16 * K)|) 1)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hn_pos : 0 < n := by exact_mod_cast (zero_lt_one.trans hn_gt1)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_K : 16 * K * |Real.log (16 * K)| < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hlog_ub : Real.log (1 + (n : ℝ)) ≤ |Real.log (16 * K)| + (n : ℝ) / (8 * K) := by
    have hdiv_pos : 0 < (1 + (n : ℝ)) / (16 * K) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : (1 + (n : ℝ)) / (16 * K) ≤ 2 * (n : ℝ) / (16 * K) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : 2 * (n : ℝ) / (16 * K) = (n : ℝ) / (8 * K) := by ring
    have h4 : Real.log (16 * K) ≤ |Real.log (16 * K)| := le_abs_self _
    linarith
  have hK_log : K * Real.log (1 + (n : ℝ)) < (1 / 4 : ℝ) * (n : ℝ) := by
    have hmul : K * Real.log (1 + (n : ℝ)) ≤
        K * |Real.log (16 * K)| + K * ((n : ℝ) / (8 * K)) := by
      have := mul_le_mul_of_nonneg_left hlog_ub hK_pos.le
      linarith
    have hcancel : K * ((n : ℝ) / (8 * K)) = (n : ℝ) / 8 := by
      field_simp [hK_pos.ne']
    linarith
  have hK_div : K * (Real.log (1 + (n : ℝ)) / (n : ℝ)) < 1 / 4 := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hn_rpos).mpr hK_log
  have hC_lt : C * ((1 / (n : ℝ)) * Real.log (1 + (n : ℝ))) < 1 / 4 := by
    have hlog_nn : 0 ≤ Real.log (1 + (n : ℝ)) / (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith)) hn_rpos.le
    have hC_le_K : C ≤ K := (le_abs_self C).trans (le_max_left |C| 1)
    have h1 : C * ((1 / (n : ℝ)) * Real.log (1 + (n : ℝ))) =
        C * (Real.log (1 + (n : ℝ)) / (n : ℝ)) := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hC_le_K hlog_nn).trans_lt hK_div
  let b : ℝ := 2 * (n : ℝ)
  let r : ℝ := (2 * (n : ℝ))⁻¹
  let m : ℝ := 1
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hm_pos : 0 < m := zero_lt_one
  have hrb : r * b = 1 := by
    dsimp only [r, b]
    exact inv_mul_cancel₀ (by positivity)
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have he0_inner : ⟪e0, e0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  let x0 : EuclideanSpace ℝ (Fin 1) := r • e0
  have hx0_norm : ‖x0‖ = r := by
    dsimp only [x0]
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he0_norm, mul_one]
  have hx0_inner : ⟪x0, x0⟫_ℝ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hx0_norm]
  let z0 : EuclideanSpace ℝ (Fin 1) × ℝ := (x0, 1)
  let P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.dirac z0
  have hP_prob : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.dirac z0))
  let ωStar : EuclideanSpace ℝ (Fin 1) := b • e0
  have hbdd : IsBoundedRegressionLaw P r m := by
    refine ⟨⟨hr_pos.le, ae_iff.mpr ?_⟩, ⟨hm_pos.le, ae_iff.mpr ?_⟩⟩
    · have hnot : z0 ∉ {z : EuclideanSpace ℝ (Fin 1) × ℝ | ¬‖z.1‖ ≤ r} := by
        simp [z0, hx0_norm]
      rw [Measure.dirac_apply' _ (by measurability), Set.indicator_of_notMem hnot]
    · have hnot : z0 ∉ {z : EuclideanSpace ℝ (Fin 1) × ℝ | ¬|z.2| ≤ m} := by
        simp [z0, m]
      rw [Measure.dirac_apply' _ (by measurability), Set.indicator_of_notMem hnot]
  have hω_mem : ωStar ∈ ballConstraint 1 b := by
    rw [mem_ballConstraint_iff]
    dsimp only [ωStar]
    rw [norm_smul, Real.norm_of_nonneg hb_pos.le, he0_norm, mul_one]
  have hrisk0 : risk P ωStar = 0 := by
    rw [risk_def]
    dsimp only [P]
    rw [integral_dirac]
    dsimp only [z0, ωStar, x0]
    rw [real_inner_smul_left, real_inner_smul_right, he0_inner, mul_one, mul_comm b r, hrb,
      sub_self, zero_pow two_ne_zero]
  have hopt : IsOptimalPredictor P b ωStar :=
    ⟨hω_mem, fun ω _ ↦ hrisk0.symm ▸ risk_nonneg P ω⟩
  let lam_lit : ℝ := (1 : ℝ) * m ^ 2 / b
  have hlam_eq : lam_lit = r := by
    dsimp only [lam_lit, m, b, r]
    ring
  have hlam_pos : 0 < lam_lit := hlam_eq ▸ hr_pos
  have houter_x0 : outerProd x0 = (r ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [x0, e0, outerProd_apply, sq]
  have hvaw_step_le : ∀ t : Fin n,
      vawPredictor (prefixCovariates (fun _ : Fin n ↦ x0) t)
        (prefixResponses (fun _ : Fin n ↦ (1 : ℝ)) t) lam_lit x0 ≤ 1 / 2 := fun t ↦ by
    let Xt : Fin t.1 → EuclideanSpace ℝ (Fin 1) := prefixCovariates (fun _ : Fin n ↦ x0) t
    let Yt : Fin t.1 → ℝ := prefixResponses (fun _ : Fin n ↦ (1 : ℝ)) t
    let α : ℝ := lam_lit + ((t.1 : ℝ) + 1) * r ^ 2
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hgram : vawGram Xt lam_lit x0 = α • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [vawGram_def]
      have hsum_out : (∑ _k : Fin t.1, outerProd x0) =
          ((t.1 : ℝ) * r ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, houter_x0,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hXt : (∑ k : Fin t.1, outerProd (Xt k)) = ∑ _k : Fin t.1, outerProd x0 := rfl
      rw [hXt, hsum_out, houter_x0, ← add_smul, ← add_smul]
      congr 1
      dsimp only [α]
      ring
    have hinv : (vawGram Xt lam_lit x0)⁻¹ = α⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hgram]
      refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hα_pos.ne', one_smul, Matrix.mul_one]
    have hrhs_vec : (∑ k : Fin t.1, Yt k • Xt k) = (t.1 : ℝ) • x0 := by
      have heq : (∑ k : Fin t.1, Yt k • Xt k) = ∑ _k : Fin t.1, x0 :=
        Finset.sum_congr rfl fun _ _ ↦ one_smul ℝ x0
      rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    have hval : vawPredictor Xt Yt lam_lit x0 = ((t.1 : ℝ) * r ^ 2) / α := by
      rw [vawPredictor_def, vawWeight_eq_inv_of_pos Xt Yt hlam_pos x0, hinv, hrhs_vec,
        map_smul, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, real_inner_smul_left, real_inner_smul_left, hx0_inner]
      ring
    change vawPredictor Xt Yt lam_lit x0 ≤ 1 / 2
    rw [hval]
    have ht_le : (t.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast t.2.le
    have hα_ge : r ≤ α := by
      dsimp only [α]
      rw [hlam_eq]
      have : 0 ≤ ((t.1 : ℝ) + 1) * r ^ 2 := by positivity
      linarith
    calc ((t.1 : ℝ) * r ^ 2) / α
        ≤ ((n : ℝ) * r ^ 2) / α :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le (sq_nonneg r)) hα_pos.le
      _ ≤ ((n : ℝ) * r ^ 2) / r :=
          div_le_div_of_nonneg_left (by positivity) hr_pos hα_ge
      _ = (n : ℝ) * r := by field_simp [hr_pos.ne']
      _ = 1 / 2 := by dsimp only [r]; field_simp [hn_rpos.ne']
  have havg_le : avgVawPredictor (fun _ : Fin n ↦ x0) (fun _ : Fin n ↦ (1 : ℝ)) lam_lit x0 ≤
      1 / 2 := by
    rw [avgVawPredictor_def]
    have hsum_le : (∑ t : Fin n,
        vawPredictor (prefixCovariates (fun _ : Fin n ↦ x0) t)
          (prefixResponses (fun _ : Fin n ↦ (1 : ℝ)) t) lam_lit x0) ≤
        ∑ _t : Fin n, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun t _ ↦ hvaw_step_le t
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    calc (n : ℝ)⁻¹ * ∑ t : Fin n,
          vawPredictor (prefixCovariates (fun _ : Fin n ↦ x0) t)
            (prefixResponses (fun _ : Fin n ↦ (1 : ℝ)) t) lam_lit x0
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_rpos.le)
      _ = 1 / 2 := by field_simp [hn_rpos.ne']
  let μn := Measure.pi fun _ : Fin n ↦ P
  let s0 : Fin n → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ ↦ z0
  have hae_z0 : ∀ᵐ z ∂P, z = z0 := by
    rw [ae_iff]
    have hm_compl : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) × ℝ | ¬z = z0} := by
      convert (isClosed_singleton (x := z0)).measurableSet.compl using 1
      ext z; simp
    have hnot : z0 ∉ {z : EuclideanSpace ℝ (Fin 1) × ℝ | ¬z = z0} := by simp
    rw [Measure.dirac_apply' _ hm_compl, Set.indicator_of_notMem hnot]
  have hae_s0 : ∀ᵐ s ∂μn, s = s0 := by
    have hall : ∀ k : Fin n, ∀ᵐ s ∂μn, s k = z0 := fun k ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) k).quasiMeasurePreserving.ae hae_z0
    rw [← eventually_all] at hall
    filter_upwards [hall] with s hs
    exact funext hs
  have hint_pi : (∫ s : Fin n → EuclideanSpace ℝ (Fin 1) × ℝ,
      predictorRisk P (avgVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam_lit) ∂μn) =
      (1 - avgVawPredictor (fun _ : Fin n ↦ x0) (fun _ : Fin n ↦ (1 : ℝ)) lam_lit x0) ^ 2 := by
    have hcongr : (fun s : Fin n → EuclideanSpace ℝ (Fin 1) × ℝ ↦
        predictorRisk P (avgVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam_lit)) =ᵐ[μn]
        fun _ ↦ predictorRisk P
          (avgVawPredictor (fun _ : Fin n ↦ x0) (fun _ : Fin n ↦ (1 : ℝ)) lam_lit) := by
      filter_upwards [hae_s0] with s hs
      rw [hs]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    change (∫ z, (z.2 - avgVawPredictor (fun _ : Fin n ↦ x0)
      (fun _ : Fin n ↦ (1 : ℝ)) lam_lit z.1) ^ 2 ∂Measure.dirac z0) = _
    rw [integral_dirac]
  have hsq_ge : (1 / 4 : ℝ) ≤
      (1 - avgVawPredictor (fun _ : Fin n ↦ x0) (fun _ : Fin n ↦ (1 : ℝ)) lam_lit x0) ^ 2 := by
    nlinarith [sq_nonneg
      ((1 - avgVawPredictor (fun _ : Fin n ↦ x0) (fun _ : Fin n ↦ (1 : ℝ)) lam_lit x0) - 1 / 2)]
  refine ⟨n, b, r, m, P, ωStar, hn_pos, hb_pos, hr_pos, hm_pos, hP_prob, hbdd, hopt, hrisk0, ?_⟩
  have hlhs_eq : C * (((1 : ℝ) * m ^ 2 / (n : ℝ)) *
      Real.log (1 + r ^ 2 * b ^ 2 * (n : ℝ) / ((1 : ℝ) ^ 2 * m ^ 2))) =
      C * ((1 / (n : ℝ)) * Real.log (1 + (n : ℝ))) := by
    have hrb2 : r ^ 2 * b ^ 2 = 1 := by
      calc r ^ 2 * b ^ 2 = (r * b) ^ 2 := by ring
        _ = 1 := by rw [hrb, one_pow]
    dsimp only [m]
    rw [hrb2]
    ring_nf
  rw [hlhs_eq, hrisk0, sub_zero]
  change C * ((1 / (n : ℝ)) * Real.log (1 + (n : ℝ))) <
    ∫ s : Fin n → EuclideanSpace ℝ (Fin 1) × ℝ,
      predictorRisk P (avgVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2) lam_lit) ∂μn
  rw [hint_pi]
  exact hC_lt.trans_le hsq_ge

end Papers.arxiv_2009_09304

