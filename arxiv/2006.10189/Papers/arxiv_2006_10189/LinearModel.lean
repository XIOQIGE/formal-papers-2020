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

public import Papers.arxiv_2006_10189.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear-Model Ridge Optimality and LNML Gaussian Law

This module formalizes Shtarkov infinity, ridge estimator optimality, LNML density validity,
dimension-unified Woodbury precision/covariance identities, and the multivariate Gaussian
identification of the ridge-LNML code from Raaz Dwivedi, Chandan Singh, Bin Yu, and Martin J.
Wainwright, *Revisiting minimum description length complexity in overparameterized models*
(`arXiv:2006.10189v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.not_integrable_sSup_linearDataFitDensity`: Shtarkov infinity of the
  unregularized linear-model NML integral when `X.toEuclideanLin` is surjective and `0 < n`.
- `Papers.arxiv_2006_10189.ridgeObjective_eq_min_add_quad`,
  `Papers.arxiv_2006_10189.isMinOn_ridgeObjective_ridgeEstimator`,
  `Papers.arxiv_2006_10189.isMaxOn_linearLNMLWeight_ridgeEstimator`,
  `Papers.arxiv_2006_10189.linearLNMLDensity_eq_lnmlDensity`: optimality of the generalized ridge
  estimator and validity of the ridge-induced LNML density.
- `Papers.arxiv_2006_10189.linearPrecisionMat`, `Papers.arxiv_2006_10189.linearCovMat`,
  `Papers.arxiv_2006_10189.linearPrecisionMat_mul_linearCovMat`,
  `Papers.arxiv_2006_10189.linearPrecisionMat_posDef`,
  `Papers.arxiv_2006_10189.linearNormConst_eq_sqrt_det`,
  `Papers.arxiv_2006_10189.linearLNMLMeasure_eq_multivariateGaussian`: dimension-unified
  precision/covariance Woodbury identities, Gaussian normalizing constant, and Gaussian law of the
  ridge-LNML code.

## Source correspondence

- `main.tex` (`arXiv:2006.10189v4`):
  - Section 2.3 (Eq. `(3)`): Shtarkov infinity for full-row-rank Gaussian linear models.
  - Section 3.1 (Eqs. `(8)`, `(14)`–`(15)`): ridge optimality and LNML density validity.
  - Appendix C.1 (Eqs. `(50b)`, `(59)`–`(60)`): Gaussian identification of `\mathbb{Q}_\Lambda`.
-/

public section

namespace Papers.arxiv_2006_10189

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

section Helpers

variable {n d : ℕ}

/-- Matrix multiplication corresponds to composition of `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply {l m k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  congrArg (fun f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) ↦ f x)
    (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) A B)

/-- Inner product adjoint relation for `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin k)) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪Aᵀ.toEuclideanLin x, y⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [hadj]
  exact (LinearMap.adjoint_inner_left A.toEuclideanLin y x).symm

private lemma inner_toEuclideanLin_diagonal (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (Matrix.diagonal w).toEuclideanLin x⟫ = ∑ i : Fin d, w i * (x i) ^ 2 := by
  have h := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) w x
  rw [RCLike.re_to_real, real_inner_comm] at h
  change ⟪x, (Matrix.diagonal w).toEuclideanLin x⟫ = ∑ i : Fin d, ‖x i‖ ^ 2 * w i at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, mul_comm]

private lemma isHermitian_transpose_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq

private lemma orthogonal_mul_transpose {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : U * Uᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (A := U)).mp hU

private lemma orthogonal_transpose_mul {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Uᵀ * U = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (A := U)).mp hU

/-- Additivity of `diagConjMatrix U`. -/
theorem diagConjMatrix_add (U : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    diagConjMatrix U a + diagConjMatrix U b = diagConjMatrix U (fun i ↦ a i + b i) := by
  rw [diagConjMatrix_def, diagConjMatrix_def, diagConjMatrix_def,
    (Matrix.diagonal_add a b).symm, Matrix.mul_add, Matrix.add_mul]

/-- Subtractivity of `diagConjMatrix U`. -/
theorem diagConjMatrix_sub (U : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    diagConjMatrix U a - diagConjMatrix U b = diagConjMatrix U (fun i ↦ a i - b i) := by
  rw [diagConjMatrix_def, diagConjMatrix_def, diagConjMatrix_def,
    (Matrix.diagonal_sub a b).symm, Matrix.mul_sub, Matrix.sub_mul]

/-- Multiplicativity of `diagConjMatrix U` for orthogonal `U`. -/
theorem diagConjMatrix_mul {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a b : Fin d → ℝ) :
    diagConjMatrix U a * diagConjMatrix U b = diagConjMatrix U (fun i ↦ a i * b i) := by
  rw [diagConjMatrix_def, diagConjMatrix_def, diagConjMatrix_def]
  calc
    U * Matrix.diagonal a * Uᵀ * (U * Matrix.diagonal b * Uᵀ)
      = U * Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᵀ := by
          rw [orthogonal_transpose_mul hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ a i * b i) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

/-- Identity representation via `diagConjMatrix U` for orthogonal `U`. -/
theorem diagConjMatrix_one {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    diagConjMatrix U (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [diagConjMatrix_def, Matrix.diagonal_one, Matrix.mul_one, orthogonal_mul_transpose hU]

/-- Inverse of `diagConjMatrix U a` when all diagonal entries `a i` are nonzero. -/
theorem diagConjMatrix_inv {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) {a : Fin d → ℝ} (ha : ∀ i, a i ≠ 0) :
    (diagConjMatrix U a)⁻¹ = diagConjMatrix U (fun i ↦ (a i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagConjMatrix_mul hU]
  convert diagConjMatrix_one hU using 2
  ext i
  exact mul_inv_cancel₀ (ha i)

/-- Positive definiteness of `diagConjMatrix U lam` for orthogonal `U` and positive `lam`. -/
theorem diagConjMatrix_posDef {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    (diagConjMatrix U lam).PosDef := by
  rw [diagConjMatrix_def]
  have hD : (Matrix.diagonal lam).PosDef := Matrix.posDef_diagonal_iff.mpr hlam
  have hvec : Function.Injective U.vecMul := by
    intro v₁ v₂ h
    have h1 := congrArg (fun w ↦ Matrix.vecMul w Uᵀ) h
    simpa only [Matrix.vecMul_vecMul, orthogonal_mul_transpose hU, Matrix.vecMul_one] using h1
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same hvec

/-- Determinant of `diagConjMatrix U a` for orthogonal `U`. -/
theorem diagConjMatrix_det {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a : Fin d → ℝ) :
    (diagConjMatrix U a).det = ∏ i : Fin d, a i := by
  rw [diagConjMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm (U.det * ∏ i, a i), ← mul_assoc, ← Matrix.det_mul, orthogonal_transpose_mul hU,
    Matrix.det_one, one_mul]

/-- Trace of `diagConjMatrix U a` for orthogonal `U`. -/
theorem diagConjMatrix_trace {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a : Fin d → ℝ) :
    (diagConjMatrix U a).trace = ∑ i : Fin d, a i := by
  rw [diagConjMatrix_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    orthogonal_transpose_mul hU, Matrix.one_mul, Matrix.trace_diagonal]

/-- Every eigenvalue in an orthogonal diagonalization of `Xᵀ * X` is nonnegative. -/
theorem eigenval_nonneg_of_diag {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) (i : Fin d) :
    0 ≤ ρ i := by
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  rw [hX, diagConjMatrix_def] at hpsd
  have hD : (Matrix.diagonal ρ).PosSemidef := by
    have h1 := hpsd.conjTranspose_mul_mul_same U
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    have h2 : Uᵀ * (U * Matrix.diagonal ρ * Uᵀ) * U = Matrix.diagonal ρ := by
      calc
        Uᵀ * (U * Matrix.diagonal ρ * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal ρ * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ρ := by
            rw [orthogonal_transpose_mul hU, Matrix.one_mul, Matrix.mul_one]
    rwa [h2] at h1
  exact (Matrix.posSemidef_diagonal_iff.mp hD) i

/-- Orthogonal similarity reduction `Uᵀ * diagConjMatrix U a * U = Matrix.diagonal a`. -/
theorem diag_eq_mul_transpose_diag_mul {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a : Fin d → ℝ) :
    Uᵀ * diagConjMatrix U a * U = Matrix.diagonal a := by
  rw [diagConjMatrix_def]
  calc
    Uᵀ * (U * Matrix.diagonal a * Uᵀ) * U
      = (Uᵀ * U) * Matrix.diagonal a * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal a := by
        rw [orthogonal_transpose_mul hU, Matrix.one_mul, Matrix.mul_one]

/-- Quadratic form of `diagConjMatrix U a` expressed via `rotatedParam U θ`. -/
theorem inner_diagConjMatrix (U : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ, (diagConjMatrix U a).toEuclideanLin θ⟫ =
      ∑ i : Fin d, a i * (rotatedParam U θ i) ^ 2 := by
  rw [diagConjMatrix_def, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    inner_toEuclideanLin_transpose, ← rotatedParam_apply, inner_toEuclideanLin_diagonal]

end Helpers

/-! ### 1. Shtarkov Infinity, Ridge Optimality, and LNML Validity -/

section RidgeOptimality

variable {n d : ℕ}

/-- For a positive-definite regularization matrix `\Lambda`, `X^\top X + \Lambda` is positive
definite. -/
theorem posDef_transpose_mul_self_add (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    (Xᵀ * X + Λ).PosDef := by
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  rw [add_comm]
  exact hΛ.add_posSemidef hpsd

/-- Completing the square for the generalized ridge regression objective:
`ridgeObjective X Λ y θ = ridgeObjective X Λ y (ridgeEstimator X Λ y) +
  2⁻¹ * ⟪θ - ridgeEstimator X Λ y, (Xᵀ * X + Λ).toEuclideanLin (θ - ridgeEstimator X Λ y)⟫`. -/
theorem ridgeObjective_eq_min_add_quad (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef)
    (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    ridgeObjective X Λ y θ =
      ridgeObjective X Λ y (ridgeEstimator X Λ y) +
        2⁻¹ * ⟪θ - ridgeEstimator X Λ y,
          (Xᵀ * X + Λ).toEuclideanLin (θ - ridgeEstimator X Λ y)⟫ := by
  set M : Matrix (Fin d) (Fin d) ℝ := Xᵀ * X + Λ
  set θhat := ridgeEstimator X Λ y
  have hM : M.PosDef := posDef_transpose_mul_self_add X hΛ
  have hM_mul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hnormal : M.toEuclideanLin θhat = Xᵀ.toEuclideanLin y := by
    rw [show θhat = (M⁻¹ * Xᵀ).toEuclideanLin y from ridgeEstimator_apply X Λ y,
      ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hM_mul, Matrix.one_mul]
  have hM_sym : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have hexpand : ∀ v : EuclideanSpace ℝ (Fin d),
      ridgeObjective X Λ y v =
        2⁻¹ * ‖y‖ ^ 2 - ⟪Xᵀ.toEuclideanLin y, v⟫ + 2⁻¹ * ⟪v, M.toEuclideanLin v⟫ := by
    intro v
    rw [ridgeObjective_apply, norm_sub_sq_real]
    have hnormX : ‖X.toEuclideanLin v‖ ^ 2 = ⟪v, (Xᵀ * X).toEuclideanLin v⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose,
        ← toEuclideanLin_mul_apply, real_inner_comm]
    have hM_add : ⟪v, M.toEuclideanLin v⟫ =
        ⟪v, (Xᵀ * X).toEuclideanLin v⟫ + ⟪v, Λ.toEuclideanLin v⟫ := by
      rw [show M.toEuclideanLin v = (Xᵀ * X).toEuclideanLin v + Λ.toEuclideanLin v by
        simp [M, map_add], inner_add_right]
    rw [hnormX, hM_add, inner_toEuclideanLin_transpose X y v]
    ring
  rw [hexpand θ, hexpand θhat]
  have hquad : ⟪θ - θhat, M.toEuclideanLin (θ - θhat)⟫ =
      ⟪θ, M.toEuclideanLin θ⟫ - 2 * ⟪M.toEuclideanLin θhat, θ⟫ +
        ⟪θhat, M.toEuclideanLin θhat⟫ := by
    have hsym1 : ⟪θhat, M.toEuclideanLin θ⟫ = ⟪M.toEuclideanLin θhat, θ⟫ :=
      (hM_sym θhat θ).symm
    have hsym2 : ⟪θ, M.toEuclideanLin θhat⟫ = ⟪M.toEuclideanLin θhat, θ⟫ :=
      real_inner_comm _ _
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym1, hsym2]
    ring
  rw [hquad, hnormal]
  have hcomm : ⟪θhat, Xᵀ.toEuclideanLin y⟫ = ⟪Xᵀ.toEuclideanLin y, θhat⟫ :=
    real_inner_comm _ _
  linarith

/-- The closed-form generalized ridge estimator minimizes `ridgeObjective X Λ y` globally on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isMinOn_ridgeObjective_ridgeEstimator (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (ridgeObjective X Λ y) Set.univ (ridgeEstimator X Λ y) := by
  intro θ _
  change ridgeObjective X Λ y (ridgeEstimator X Λ y) ≤ ridgeObjective X Λ y θ
  rw [ridgeObjective_eq_min_add_quad X hΛ y θ]
  have hM : (Xᵀ * X + Λ).PosDef := posDef_transpose_mul_self_add X hΛ
  have hnn : 0 ≤ ⟪θ - ridgeEstimator X Λ y,
      (Xᵀ * X + Λ).toEuclideanLin (θ - ridgeEstimator X Λ y)⟫ := by
    have hdot := hM.posSemidef.dotProduct_mulVec_nonneg (θ - ridgeEstimator X Λ y).ofLp
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      Matrix.toLpLin_apply, star_trivial] using hdot
  linarith

/-- For `0 < σSq` and positive-definite `\Lambda`, the ridge-LNML weight is globally maximized at
the closed-form generalized ridge estimator `ridgeEstimator X Λ y`. -/
theorem isMaxOn_linearLNMLWeight_ridgeEstimator (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMaxOn (linearLNMLWeight X Λ σSq y) Set.univ (ridgeEstimator X Λ y) := by
  intro θ _
  change linearLNMLWeight X Λ σSq y θ ≤ linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y)
  have hweight : ∀ v : EuclideanSpace ℝ (Fin d),
      linearLNMLWeight X Λ σSq y v =
        (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-ridgeObjective X Λ y v / σSq) := by
    intro v
    rw [linearLNMLWeight_apply, linearDataFitDensity_apply, linearLuckiness_apply,
      ridgeObjective_apply, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hweight θ, hweight (ridgeEstimator X Λ y)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hmin := isMinOn_ridgeObjective_ridgeEstimator X hΛ y (Set.mem_univ θ)
  exact div_le_div_of_nonneg_right (neg_le_neg hmin) hσ.le

/-- The supremum of `linearLNMLWeight X Λ σSq y` over all `\theta` is attained at
`ridgeEstimator X Λ y`. -/
theorem sSup_range_linearLNMLWeight (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin n)) :
    sSup (Set.range (linearLNMLWeight X Λ σSq y)) =
      linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y) := by
  have hmax := isMaxOn_linearLNMLWeight_ridgeEstimator X hΛ hσ y
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    exact hmax (Set.mem_univ θ)
  · refine le_csSup ⟨linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y), ?_⟩
      ⟨ridgeEstimator X Λ y, rfl⟩
    rintro _ ⟨θ, rfl⟩
    exact hmax (Set.mem_univ θ)

/-- The ridge-induced density `linearLNMLDensity` coincides with the general LNML density
`lnmlDensity` for the Gaussian linear data-fit density and ridge luckiness factor. -/
theorem linearLNMLDensity_eq_lnmlDensity (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin n)) :
    linearLNMLDensity X Λ σSq y =
      lnmlDensity volume (linearDataFitDensity X σSq) (linearLuckiness Λ σSq) y := by
  rw [linearLNMLDensity_apply, lnmlDensity_apply, linearNormConst_def, lnmlIntegral_def]
  have hpt : ∀ z, sSup (Set.range (fun θ ↦ linearDataFitDensity X σSq z θ *
      linearLuckiness Λ σSq θ)) = linearLNMLWeight X Λ σSq z (ridgeEstimator X Λ z) := by
    intro z
    have hfun : (fun θ ↦ linearDataFitDensity X σSq z θ * linearLuckiness Λ σSq θ) =
        linearLNMLWeight X Λ σSq z := funext fun θ ↦ (linearLNMLWeight_apply X Λ σSq z θ).symm
    rw [hfun]
    exact sSup_range_linearLNMLWeight X hΛ hσ z
  rw [hpt y]
  congr 1
  exact integral_congr_ae (.of_forall fun z ↦ (hpt z).symm)

/-- When `X.toEuclideanLin` is surjective and `0 < σSq`, the unregularized Gaussian data-fit
supremum equals the positive constant `(2 \pi \sigma^2)^{-n/2}` for every `y`. -/
theorem sSup_range_linearDataFitDensity_eq_const (X : Matrix (Fin n) (Fin d) ℝ)
    (hsurj : Function.Surjective X.toEuclideanLin) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin n)) :
    sSup (Set.range (linearDataFitDensity X σSq y)) = (2 * π * σSq) ^ (-(n : ℝ) / 2) := by
  obtain ⟨θ₀, hθ₀⟩ := hsurj y
  have hub : ∀ θ, linearDataFitDensity X σSq y θ ≤ (2 * π * σSq) ^ (-(n : ℝ) / 2) := by
    intro θ
    rw [linearDataFitDensity_apply]
    have hexp : Real.exp (-‖y - X.toEuclideanLin θ‖ ^ 2 / (2 * σSq)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc
      (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - X.toEuclideanLin θ‖ ^ 2 / (2 * σSq))
        ≤ (2 * π * σSq) ^ (-(n : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 * π * σSq) ^ (-(n : ℝ) / 2) := mul_one _
  have hatt : linearDataFitDensity X σSq y θ₀ = (2 * π * σSq) ^ (-(n : ℝ) / 2) := by
    rw [linearDataFitDensity_apply, hθ₀, sub_self, norm_zero, zero_pow two_ne_zero, neg_zero,
      zero_div, Real.exp_zero, mul_one]
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    exact hub θ
  · refine le_csSup ⟨(2 * π * σSq) ^ (-(n : ℝ) / 2), ?_⟩ ⟨θ₀, hatt⟩
    rintro _ ⟨θ, rfl⟩
    exact hub θ

/-- **Shtarkov infinity**: for a surjective linear design `X` with `0 < n` and `0 < σSq`, the
unregularized NML integrand `y ↦ sSup (Set.range (linearDataFitDensity X σSq y))` is not
Lebesgue integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem not_integrable_sSup_linearDataFitDensity (X : Matrix (Fin n) (Fin d) ℝ)
    (hsurj : Function.Surjective X.toEuclideanLin) (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq) :
    ¬ Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      sSup (Set.range (linearDataFitDensity X σSq y))) volume := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
      sSup (Set.range (linearDataFitDensity X σSq y))) =
      fun _ ↦ (2 * π * σSq) ^ (-(n : ℝ) / 2) :=
    funext (sSup_range_linearDataFitDensity_eq_const X hsurj hσ)
  rw [hfun]
  have hc : (2 * π * σSq) ^ (-(n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [integrable_const_iff_isFiniteMeasure hc, not_isFiniteMeasure_iff]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin n)
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin n))) Set.univ =
      (volume : Measure (Fin n → ℝ)) Set.univ := by
    have hpre := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    simpa only [Set.preimage_univ] using hpre
  rw [huniv]
  have hpi : (volume : Measure (Fin n → ℝ)) Set.univ =
      ∏ _i : Fin n, (volume : Measure ℝ) Set.univ := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]
  rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_univ,
    ENNReal.top_pow hn.ne']

end RidgeOptimality

/-! ### 2. Dimension-Unified Precision Algebra and Gaussian Law of the Ridge-LNML Code -/

section PrecisionAndGaussian

variable {n d : ℕ}

/-- The `n \times n` precision matrix `A_\Lambda = I_n - X (X^\top X + \Lambda)^{-1} X^\top`
appearing in the quadratic form of the ridge-LNML code. -/
noncomputable def linearPrecisionMat (X : Matrix (Fin n) (Fin d) ℝ)
    (Λ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - X * (Xᵀ * X + Λ)⁻¹ * Xᵀ

theorem linearPrecisionMat_def (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ) :
    linearPrecisionMat X Λ = 1 - X * (Xᵀ * X + Λ)⁻¹ * Xᵀ := by rfl

/-- The `n \times n` unscaled covariance matrix `B_\Lambda = I_n + X \Lambda^{-1} X^\top`, which
is the Woodbury inverse of `linearPrecisionMat X Λ`. -/
noncomputable def linearCovMat (X : Matrix (Fin n) (Fin d) ℝ)
    (Λ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + X * Λ⁻¹ * Xᵀ

theorem linearCovMat_def (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ) :
    linearCovMat X Λ = 1 + X * Λ⁻¹ * Xᵀ := by rfl

/-- **Woodbury right-inverse identity**: `A_\Lambda B_\Lambda = I_n` whenever `\Lambda` is positive
definite, uniformly for all dimensions `n, d : \mathbb{N}`. -/
theorem linearPrecisionMat_mul_linearCovMat (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    linearPrecisionMat X Λ * linearCovMat X Λ = 1 := by
  rw [linearPrecisionMat_def, linearCovMat_def]
  set M := Xᵀ * X + Λ
  have hM : M.PosDef := posDef_transpose_mul_self_add X hΛ
  have hMinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hΛinv : Λ * Λ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')
  have hmid : X * M⁻¹ * Xᵀ * (X * Λ⁻¹ * Xᵀ) = X * Λ⁻¹ * Xᵀ - X * M⁻¹ * Xᵀ := by
    have hsplit : M⁻¹ * (Xᵀ * X) = 1 - M⁻¹ * Λ := by
      have h1 : M⁻¹ * (Xᵀ * X) + M⁻¹ * Λ = 1 := by rw [← Matrix.mul_add]; exact hMinv
      exact eq_sub_of_add_eq h1
    calc
      X * M⁻¹ * Xᵀ * (X * Λ⁻¹ * Xᵀ)
        = X * (M⁻¹ * (Xᵀ * X)) * Λ⁻¹ * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = X * (1 - M⁻¹ * Λ) * Λ⁻¹ * Xᵀ := by rw [hsplit]
      _ = X * Λ⁻¹ * Xᵀ - X * M⁻¹ * (Λ * Λ⁻¹) * Xᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = X * Λ⁻¹ * Xᵀ - X * M⁻¹ * Xᵀ := by rw [hΛinv, Matrix.mul_one]
  calc
    (1 - X * M⁻¹ * Xᵀ) * (1 + X * Λ⁻¹ * Xᵀ)
      = 1 + X * Λ⁻¹ * Xᵀ - X * M⁻¹ * Xᵀ - X * M⁻¹ * Xᵀ * (X * Λ⁻¹ * Xᵀ) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
          abel
    _ = 1 := by rw [hmid]; abel

/-- **Woodbury left-inverse identity**: `B_\Lambda A_\Lambda = I_n` whenever `\Lambda` is positive
definite. -/
theorem linearCovMat_mul_linearPrecisionMat (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    linearCovMat X Λ * linearPrecisionMat X Λ = 1 :=
  mul_eq_one_comm.mp (linearPrecisionMat_mul_linearCovMat X hΛ)

/-- `linearCovMat X Λ = I_n + X \Lambda^{-1} X^\top` is positive definite whenever `\Lambda` is
positive definite. -/
theorem linearCovMat_posDef (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    (linearCovMat X Λ).PosDef := by
  rw [linearCovMat_def]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  have h2 : (X * Λ⁻¹ * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΛ.inv.posSemidef.mul_mul_conjTranspose_same X
  exact h1.add_posSemidef h2

/-- The inverse of `linearCovMat X Λ` is `linearPrecisionMat X Λ`. -/
theorem linearCovMat_inv (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    (linearCovMat X Λ)⁻¹ = linearPrecisionMat X Λ :=
  Matrix.inv_eq_right_inv (linearCovMat_mul_linearPrecisionMat X hΛ)

/-- The inverse of `linearPrecisionMat X Λ` is `linearCovMat X Λ`. -/
theorem linearPrecisionMat_inv (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    (linearPrecisionMat X Λ)⁻¹ = linearCovMat X Λ :=
  Matrix.inv_eq_right_inv (linearPrecisionMat_mul_linearCovMat X hΛ)

/-- `linearPrecisionMat X Λ` is positive definite whenever `\Lambda` is positive definite. -/
theorem linearPrecisionMat_posDef (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    (linearPrecisionMat X Λ).PosDef := by
  rw [← linearCovMat_inv X hΛ]
  exact (linearCovMat_posDef X hΛ).inv

/-- Dimension-unified matrix collapse of the squared residual plus ridge penalty matrix:
`A_\Lambda^2 + X (X^\top X + \Lambda)^{-1} \Lambda (X^\top X + \Lambda)^{-1} X^\top = A_\Lambda`.
-/
theorem linearPrecisionMat_sq_add_penalty (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    linearPrecisionMat X Λ * linearPrecisionMat X Λ +
        X * (Xᵀ * X + Λ)⁻¹ * Λ * (Xᵀ * X + Λ)⁻¹ * Xᵀ =
      linearPrecisionMat X Λ := by
  rw [linearPrecisionMat_def]
  set M := Xᵀ * X + Λ
  have hM : M.PosDef := posDef_transpose_mul_self_add X hΛ
  have hMinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hcomb : X * M⁻¹ * Xᵀ * (X * M⁻¹ * Xᵀ) + X * M⁻¹ * Λ * M⁻¹ * Xᵀ = X * M⁻¹ * Xᵀ := by
    calc
      X * M⁻¹ * Xᵀ * (X * M⁻¹ * Xᵀ) + X * M⁻¹ * Λ * M⁻¹ * Xᵀ
        = X * (M⁻¹ * (Xᵀ * X) + M⁻¹ * Λ) * M⁻¹ * Xᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = X * (M⁻¹ * M) * M⁻¹ * Xᵀ := by rw [← Matrix.mul_add]
      _ = X * M⁻¹ * Xᵀ := by rw [hMinv, Matrix.mul_one]
  calc
    (1 - X * M⁻¹ * Xᵀ) * (1 - X * M⁻¹ * Xᵀ) + X * M⁻¹ * Λ * M⁻¹ * Xᵀ
      = 1 - X * M⁻¹ * Xᵀ - X * M⁻¹ * Xᵀ +
          (X * M⁻¹ * Xᵀ * (X * M⁻¹ * Xᵀ) + X * M⁻¹ * Λ * M⁻¹ * Xᵀ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          abel
    _ = 1 - X * M⁻¹ * Xᵀ := by rw [hcomb]; abel

/-- **Unified quadratic-form identity**: at `\widehat{\theta}_\Lambda`,
`\Vert y - X \widehat{\theta}_\Lambda(y) \Vert_2^2 +
  \widehat{\theta}_\Lambda(y)^\top \Lambda \widehat{\theta}_\Lambda(y) = y^\top A_\Lambda y`. -/
theorem ridge_residual_add_penalty_eq_inner_precision (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - X.toEuclideanLin (ridgeEstimator X Λ y)‖ ^ 2 +
        ⟪ridgeEstimator X Λ y, Λ.toEuclideanLin (ridgeEstimator X Λ y)⟫ =
      ⟪y, (linearPrecisionMat X Λ).toEuclideanLin y⟫ := by
  set M := Xᵀ * X + Λ
  have hM : M.PosDef := posDef_transpose_mul_self_add X hΛ
  have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := isHermitian_transpose_eq hM.inv.isHermitian
  have hA_sym : (linearPrecisionMat X Λ)ᵀ = linearPrecisionMat X Λ :=
    isHermitian_transpose_eq (linearPrecisionMat_posDef X hΛ).isHermitian
  have hres : y - X.toEuclideanLin (ridgeEstimator X Λ y) =
      (linearPrecisionMat X Λ).toEuclideanLin y := by
    rw [ridgeEstimator_apply, linearPrecisionMat_def, ← toEuclideanLin_mul_apply,
      ← Matrix.mul_assoc, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]
  have hnorm : ‖y - X.toEuclideanLin (ridgeEstimator X Λ y)‖ ^ 2 =
      ⟪y, (linearPrecisionMat X Λ * linearPrecisionMat X Λ).toEuclideanLin y⟫ := by
    rw [hres, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, hA_sym,
      ← toEuclideanLin_mul_apply, real_inner_comm]
  have hpen : ⟪ridgeEstimator X Λ y, Λ.toEuclideanLin (ridgeEstimator X Λ y)⟫ =
      ⟪y, (X * M⁻¹ * Λ * M⁻¹ * Xᵀ).toEuclideanLin y⟫ := by
    rw [ridgeEstimator_apply]
    have hstep := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) (M⁻¹ * Xᵀ) Λ y
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMinv_sym] at hstep
    simpa only [Matrix.mul_assoc] using hstep
  rw [hnorm, hpen, ← inner_add_right]
  have hadd : (linearPrecisionMat X Λ * linearPrecisionMat X Λ).toEuclideanLin y +
      (X * M⁻¹ * Λ * M⁻¹ * Xᵀ).toEuclideanLin y =
      (linearPrecisionMat X Λ).toEuclideanLin y := by
    rw [← LinearMap.add_apply, ← map_add, linearPrecisionMat_sq_add_penalty X hΛ]
  rw [hadd]

/-- The ridge-LNML weight evaluated at `ridgeEstimator X Λ y` equals
`\sqrt{\det B_\Lambda}` times the multivariate Gaussian density
`\mathcal{N}(0, \sigma^2 B_\Lambda)`. -/
theorem linearLNMLWeight_ridgeEstimator_eq_sqrt_det_mul_pdf (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin n)) :
    linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y) =
      Real.sqrt (linearCovMat X Λ).det *
        multivariateGaussianPDFReal 0 (σSq • linearCovMat X Λ) y := by
  have hB : (linearCovMat X Λ).PosDef := linearCovMat_posDef X hΛ
  have hdetB : 0 < (linearCovMat X Λ).det := hB.det_pos
  rw [linearLNMLWeight_apply, linearDataFitDensity_apply, linearLuckiness_apply, mul_assoc,
    ← Real.exp_add]
  have hexp_arg : -‖y - X.toEuclideanLin (ridgeEstimator X Λ y)‖ ^ 2 / (2 * σSq) +
      -⟪ridgeEstimator X Λ y, Λ.toEuclideanLin (ridgeEstimator X Λ y)⟫ / (2 * σSq) =
      -⟪y, (linearPrecisionMat X Λ).toEuclideanLin y⟫ / (2 * σSq) := by
    rw [← add_div, ← neg_add, ridge_residual_add_penalty_eq_inner_precision X hΛ y]
  rw [hexp_arg, multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, Fintype.card_fin]
  have hinv_smul : (σSq • linearCovMat X Λ)⁻¹ = σSq⁻¹ • linearPrecisionMat X Λ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
      linearCovMat_mul_linearPrecisionMat X hΛ]
  have hquad_eq : -⟪y, (σSq • linearCovMat X Λ)⁻¹.toEuclideanLin y⟫ / 2 =
      -⟪y, (linearPrecisionMat X Λ).toEuclideanLin y⟫ / (2 * σSq) := by
    rw [hinv_smul, map_smul, LinearMap.smul_apply, inner_smul_right]
    ring
  rw [hquad_eq, Matrix.det_smul, Fintype.card_fin]
  have hdet_rpow : (σSq ^ n * (linearCovMat X Λ).det) ^ (-(1 : ℝ) / 2) =
      σSq ^ (-(n : ℝ) / 2) * (Real.sqrt (linearCovMat X Λ).det)⁻¹ := by
    rw [Real.mul_rpow (pow_nonneg hσ.le n) hdetB.le, ← Real.rpow_natCast σSq n,
      ← Real.rpow_mul hσ.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hdetB.le]
    congr 1 <;> ring_nf
  have hpi_rpow : (2 * π * σSq) ^ (-(n : ℝ) / 2) =
      (2 * π) ^ (-(n : ℝ) / 2) * σSq ^ (-(n : ℝ) / 2) :=
    Real.mul_rpow (by positivity) hσ.le
  rw [hdet_rpow, hpi_rpow]
  have hsqrt_ne : Real.sqrt (linearCovMat X Λ).det ≠ 0 := (Real.sqrt_pos.mpr hdetB).ne'
  field_simp [hsqrt_ne]

/-- **Gaussian normalizing constant**: `C_\Lambda = \sqrt{\det B_\Lambda}` for every
positive-definite `\Lambda` and `0 < \sigma^2`. -/
theorem linearNormConst_eq_sqrt_det (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq) :
    linearNormConst X Λ σSq = Real.sqrt (linearCovMat X Λ).det := by
  have hS : (σSq • linearCovMat X Λ).PosDef := (linearCovMat_posDef X hΛ).smul hσ
  have hint_one : ∫ z : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDFReal 0 (σSq • linearCovMat X Λ) z = 1 := by
    have hprob : (multivariateGaussian 0 (σSq • linearCovMat X Λ)) Set.univ = 1 := measure_univ
    rw [multivariateGaussian_eq_withDensity hS 0, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, multivariateGaussianPDF_def] at hprob
    have hint : Integrable (multivariateGaussianPDFReal 0 (σSq • linearCovMat X Λ)) volume := by
      refine ⟨(measurable_multivariateGaussianPDFReal 0 _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall (multivariateGaussianPDFReal_nonneg 0 _)),
        hprob]
      exact ENNReal.one_lt_top
    have heq := integral_eq_lintegral_of_nonneg_ae
      (.of_forall (multivariateGaussianPDFReal_nonneg 0 _)) hint.aestronglyMeasurable
    rw [heq, hprob, ENNReal.toReal_one]
  rw [linearNormConst_def]
  have hcongr : (fun z ↦ linearLNMLWeight X Λ σSq z (ridgeEstimator X Λ z)) =
      fun z ↦ Real.sqrt (linearCovMat X Λ).det *
        multivariateGaussianPDFReal 0 (σSq • linearCovMat X Λ) z :=
    funext (linearLNMLWeight_ridgeEstimator_eq_sqrt_det_mul_pdf X hΛ hσ)
  rw [hcongr, integral_const_mul, hint_one, mul_one]

/-- The ridge-LNML density equals the multivariate Gaussian density
`\mathcal{N}(0, \sigma^2 B_\Lambda)`. -/
theorem linearLNMLDensity_eq_multivariateGaussianPDFReal (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin n)) :
    linearLNMLDensity X Λ σSq y =
      multivariateGaussianPDFReal 0 (σSq • linearCovMat X Λ) y := by
  have hdetB : 0 < (linearCovMat X Λ).det := (linearCovMat_posDef X hΛ).det_pos
  have hsqrt_ne : Real.sqrt (linearCovMat X Λ).det ≠ 0 := (Real.sqrt_pos.mpr hdetB).ne'
  rw [linearLNMLDensity_apply, linearLNMLWeight_ridgeEstimator_eq_sqrt_det_mul_pdf X hΛ hσ y,
    linearNormConst_eq_sqrt_det X hΛ hσ, mul_div_cancel_left₀ _ hsqrt_ne]

/-- **Gaussian identification of the ridge-LNML code**:
`\mathbb{Q}_\Lambda = \mathcal{N}(0, \sigma^2 (I_n + X \Lambda^{-1} X^\top))`. -/
theorem linearLNMLMeasure_eq_multivariateGaussian (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq) :
    linearLNMLMeasure X Λ σSq = multivariateGaussian 0 (σSq • linearCovMat X Λ) := by
  have hS : (σSq • linearCovMat X Λ).PosDef := (linearCovMat_posDef X hΛ).smul hσ
  rw [linearLNMLMeasure_def, multivariateGaussian_eq_withDensity hS 0, multivariateGaussianPDF_def]
  congr 1
  ext y
  rw [linearLNMLDensity_eq_multivariateGaussianPDFReal X hΛ hσ y]

end PrecisionAndGaussian

end Papers.arxiv_2006_10189
