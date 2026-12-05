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

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_00807.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2012_00807.DualityAndLowerBound
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Moment Identities, Small-Ball Condition, and Rademacher Symmetrization

Gaussian $L_4$-$L_2$ moment identities, small-ball verification for Gaussian covariates, and
Rademacher symmetrization for centered multivariate and matrix-valued Gaussian distributions,
supporting all four Gaussian applications of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`).

## Main declarations

- **Gaussian $L_4$-$L_2$ moments and small-ball condition**:
  - `Papers.arxiv_2012_00807.cfcSqrt_toEuclideanLin_adjoint`
  - `Papers.arxiv_2012_00807.integral_sq_gaussianReal_zero`,
    `Papers.arxiv_2012_00807.integral_pow_four_gaussianReal_zero`
  - `Papers.arxiv_2012_00807.integral_inner_sq_multivariateGaussian_zero`,
    `Papers.arxiv_2012_00807.integral_inner_pow_four_multivariateGaussian_zero`,
    `Papers.arxiv_2012_00807.memLp_inner_four_multivariateGaussian_zero`,
    `Papers.arxiv_2012_00807.hasSmallBall_multivariateGaussian_zero`
  - `Papers.arxiv_2012_00807.integral_inner_sq_stdGaussian`,
    `Papers.arxiv_2012_00807.integral_inner_pow_four_stdGaussian`,
    `Papers.arxiv_2012_00807.memLp_inner_four_stdGaussian`,
    `Papers.arxiv_2012_00807.hasSmallBall_stdGaussian`
  - `Papers.arxiv_2012_00807.integral_trace_transpose_mul_sq_stdGaussianMatrix`,
    `Papers.arxiv_2012_00807.integral_trace_transpose_mul_pow_four_stdGaussianMatrix`,
    `Papers.arxiv_2012_00807.memLp_trace_transpose_mul_four_stdGaussianMatrix`
- **Gaussian Rademacher symmetrization**:
  - `Papers.arxiv_2012_00807.map_sum_rademacher_pi_multivariateGaussian_zero`
  - `Papers.arxiv_2012_00807.continuous_sSup_inner`
  - `Papers.arxiv_2012_00807.integrable_sSup_inner_stdGaussian`
  - `Papers.arxiv_2012_00807.integral_expect_rademacher_sup_multivariateGaussian`
  - `Papers.arxiv_2012_00807.integral_expect_rademacher_sup_stdGaussianMatrix`

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`),
Steps 2–3 of Section 5 (`lines 898–900`, `982–984`, `1064–1066`).

## Formalization Notes

None (uses the repaired Paley–Zygmund small-ball factor `(1 - κ ^ 2) ^ 2 / 3` from
`DualityAndLowerBound.lean`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise
open scoped RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. Gaussian $L_4$-$L_2$ Moment Identities and Small-Ball Condition -/

section GaussianMoments

/-- Second moment of a centered 1D Gaussian `gaussianReal 0 v`. -/
theorem integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v

/-- Fourth moment of a centered 1D Gaussian `gaussianReal 0 v`. -/
theorem integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v

section Multivariate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix square root `CFC.sqrt S` induces a self-adjoint Euclidean linear map. -/
lemma cfcSqrt_toEuclideanLin_adjoint (S : Matrix ι ι ℝ) :
    (CFC.sqrt S).toEuclideanLin.adjoint = (CFC.sqrt S).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq

/-- Second moment of a linear projection `x ↦ ⟪h, x⟫` under `multivariateGaussian 0 S`. -/
theorem integral_inner_sq_multivariateGaussian_zero (S : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι) :
    ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂(multivariateGaussian 0 S) =
      ‖(CFC.sqrt S).toEuclideanLin h‖ ^ 2 := by
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Matrix.toEuclideanCLM_apply]
  have heq : (fun y : EuclideanSpace ℝ ι ↦ ⟪h, (CFC.sqrt S).toEuclideanLin y⟫_ℝ ^ 2) =
      fun y ↦ ⟪(CFC.sqrt S).toEuclideanLin h, y⟫_ℝ ^ 2 := by
    funext y; rw [← LinearMap.adjoint_inner_left, cfcSqrt_toEuclideanLin_adjoint S]
  rw [heq, TauCeti.Probability.integral_sq_inner_stdGaussian]

/-- Fourth moment of a linear projection `x ↦ ⟪h, x⟫` under `multivariateGaussian 0 S`. -/
theorem integral_inner_pow_four_multivariateGaussian_zero (S : Matrix ι ι ℝ)
    (h : EuclideanSpace ℝ ι) :
    ∫ x, ⟪h, x⟫_ℝ ^ 4 ∂(multivariateGaussian 0 S) =
      3 * (∫ x, ⟪h, x⟫_ℝ ^ 2 ∂(multivariateGaussian 0 S)) ^ 2 := by
  rw [integral_inner_sq_multivariateGaussian_zero S h,
    TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Matrix.toEuclideanCLM_apply]
  have heq : (fun y : EuclideanSpace ℝ ι ↦ ⟪h, (CFC.sqrt S).toEuclideanLin y⟫_ℝ ^ 4) =
      fun y ↦ ⟪(CFC.sqrt S).toEuclideanLin h, y⟫_ℝ ^ 4 := by
    funext y; rw [← LinearMap.adjoint_inner_left, cfcSqrt_toEuclideanLin_adjoint S]
  rw [heq, TauCeti.Probability.integral_pow_four_inner_stdGaussian, ← pow_mul]

/-- Every linear projection `x ↦ ⟪h, x⟫` belongs to `L⁴(multivariateGaussian 0 S)`. -/
theorem memLp_inner_four_multivariateGaussian_zero (S : Matrix ι ι ℝ)
    (h : EuclideanSpace ℝ ι) :
    MemLp (fun x ↦ ⟪h, x⟫_ℝ) 4 (multivariateGaussian 0 S) :=
  IsGaussian.memLp_dual (multivariateGaussian 0 S) (innerSL ℝ h) 4 (by simp)

/-- Centered multivariate Gaussian covariates satisfy the small-ball condition with parameter
`δ = (1 - κ ^ 2) ^ 2 / 3` for every `κ ∈ [0, 1]`. -/
theorem hasSmallBall_multivariateGaussian_zero (S : Matrix ι ι ℝ) {κ : ℝ}
    (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    HasSmallBall (multivariateGaussian 0 S) κ ((1 - κ ^ 2) ^ 2 / 3) := by
  let B : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
  have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by norm_num)
  have hB4 : B ^ 4 = 3 := by
    dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hl4 : ∀ h : EuclideanSpace ℝ ι,
      l4Norm (multivariateGaussian 0 S) h ≤ B * predNorm (multivariateGaussian 0 S) h := by
    intro h
    have h4eq : l4Norm (multivariateGaussian 0 S) h ^ 4 =
        (B * predNorm (multivariateGaussian 0 S) h) ^ 4 := by
      rw [l4Norm_pow_four, integral_inner_pow_four_multivariateGaussian_zero S h,
        mul_pow, hB4, show predNorm (multivariateGaussian 0 S) h ^ 4 =
          (predNorm (multivariateGaussian 0 S) h ^ 2) ^ 2 by ring,
        predNorm_sq, predNormSq_def]
    by_contra hlt; push Not at hlt
    have hstrict := pow_lt_pow_left₀ (n := 4) hlt
      (mul_nonneg (zero_le_one.trans hB1) (predNorm_nonneg _ h)) (by norm_num)
    linarith [h4eq, hstrict]
  simpa only [hB4] using hasSmallBall_of_l4_le_l2 hB1
    (memLp_inner_four_multivariateGaussian_zero S) hl4 hκ

end Multivariate

section StdGaussian

variable {ι : Type*} [Fintype ι]

/-- Second moment of a linear projection under `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integral_inner_sq_stdGaussian (h : EuclideanSpace ℝ ι) :
    ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) = ‖h‖ ^ 2 :=
  TauCeti.Probability.integral_sq_inner_stdGaussian h

/-- Fourth moment of a linear projection under `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integral_inner_pow_four_stdGaussian (h : EuclideanSpace ℝ ι) :
    ∫ x, ⟪h, x⟫_ℝ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      3 * (∫ x, ⟪h, x⟫_ℝ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι))) ^ 2 := by
  rw [integral_inner_sq_stdGaussian, TauCeti.Probability.integral_pow_four_inner_stdGaussian,
    ← pow_mul]

/-- Every linear projection belongs to `L⁴(stdGaussian (EuclideanSpace ℝ ι))`. -/
theorem memLp_inner_four_stdGaussian (h : EuclideanSpace ℝ ι) :
    MemLp (fun x ↦ ⟪h, x⟫_ℝ) 4 (stdGaussian (EuclideanSpace ℝ ι)) :=
  TauCeti.Probability.memLp_inner_stdGaussian h 4 (by simp)

/-- Standard Gaussian covariates satisfy the small-ball condition with `δ = (1 - κ ^ 2) ^ 2 / 3`. -/
theorem hasSmallBall_stdGaussian {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    HasSmallBall (stdGaussian (EuclideanSpace ℝ ι)) κ ((1 - κ ^ 2) ^ 2 / 3) := by
  classical
  simpa only [multivariateGaussian_zero_one] using
    hasSmallBall_multivariateGaussian_zero (1 : Matrix ι ι ℝ) hκ

end StdGaussian

section MatrixMoments

variable {p₁ p₂ : ℕ}

/-- Flattening equivalence sending a matrix to `EuclideanSpace ℝ (Fin m × Fin n)`. -/
def matToEuclid {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun q : Fin m × Fin n ↦ X q.1 q.2

lemma matToEuclid_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : Fin m × Fin n) :
    matToEuclid X q = X q.1 q.2 := by rfl

lemma measurePreserving_matToEuclid (m n : ℕ) :
    MeasurePreserving (matToEuclid (m := m) (n := n))
      (TauCeti.Probability.stdGaussianMatrix m n)
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))) :=
  TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix m n

lemma inner_matToEuclid_eq_trace (h X : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ⟪matToEuclid h, matToEuclid X⟫_ℝ = (hᵀ * X).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matToEuclid,
    Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma norm_matToEuclid_sq_eq_trace (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ‖matToEuclid h‖ ^ 2 = (hᵀ * h).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_matToEuclid_eq_trace]

/-- Second moment of the Frobenius inner product `(hᵀ * X).trace` under `stdGaussianMatrix`. -/
theorem integral_trace_transpose_mul_sq_stdGaussianMatrix (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ∫ X, (hᵀ * X).trace ^ 2 ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂) = (hᵀ * h).trace := by
  have hmp := measurePreserving_matToEuclid p₁ p₂
  have hmap : ∫ y, ⟪matToEuclid h, y⟫_ℝ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂))) =
      ∫ X, (hᵀ * X).trace ^ 2 ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
    exact integral_congr_ae (.of_forall fun X ↦ by
      dsimp only [Function.comp_apply]; rw [← inner_matToEuclid_eq_trace h X])
  rw [← hmap, TauCeti.Probability.integral_sq_inner_stdGaussian, norm_matToEuclid_sq_eq_trace]

/-- Fourth moment of the Frobenius inner product `(hᵀ * X).trace` under `stdGaussianMatrix`. -/
theorem integral_trace_transpose_mul_pow_four_stdGaussianMatrix (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ∫ X, (hᵀ * X).trace ^ 4 ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂) =
      3 * (∫ X, (hᵀ * X).trace ^ 2 ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂)) ^ 2 := by
  have hmp := measurePreserving_matToEuclid p₁ p₂
  have hmap4 : ∫ y, ⟪matToEuclid h, y⟫_ℝ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂))) =
      ∫ X, (hᵀ * X).trace ^ 4 ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
    exact integral_congr_ae (.of_forall fun X ↦ by
      dsimp only [Function.comp_apply]; rw [← inner_matToEuclid_eq_trace h X])
  rw [integral_trace_transpose_mul_sq_stdGaussianMatrix, ← hmap4,
    TauCeti.Probability.integral_pow_four_inner_stdGaussian,
    show ‖matToEuclid h‖ ^ 4 = (‖matToEuclid h‖ ^ 2) ^ 2 by ring, norm_matToEuclid_sq_eq_trace]

/-- The Frobenius linear form `X ↦ (hᵀ * X).trace` belongs to `L⁴(stdGaussianMatrix p₁ p₂)`. -/
theorem memLp_trace_transpose_mul_four_stdGaussianMatrix (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    MemLp (fun X ↦ (hᵀ * X).trace) 4 (TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
  have hmp := measurePreserving_matToEuclid p₁ p₂
  have hmem := TauCeti.Probability.memLp_inner_stdGaussian (matToEuclid h) 4 (by simp)
  rw [← hmp.map_eq] at hmem
  have hmem2 := (memLp_map_measure_iff (by fun_prop) hmp.measurable.aemeasurable).mp hmem
  exact MemLp.ae_eq (.of_forall fun X ↦ by
    dsimp only [Function.comp_apply]; rw [← inner_matToEuclid_eq_trace h X]) hmem2

end MatrixMoments

end GaussianMoments

/-! ### 2. Gaussian Rademacher Symmetrization -/

section RademacherSymmetrization

/-- A normalized signed sum `(√n)⁻¹ • ∑ i, ε i • x i` of i.i.d. centered multivariate Gaussians
`multivariateGaussian 0 S` has distribution `multivariateGaussian 0 S` for every fixed sign vector
`ε : Fin n → ℤˣ` when `n > 0`. -/
theorem map_sum_rademacher_pi_multivariateGaussian_zero {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hn : 0 < n) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (ε : Fin n → ℤˣ) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).map
        (fun x ↦ (Real.sqrt n)⁻¹ • ∑ i, ((ε i : ℤ) : ℝ) • x i) =
      multivariateGaussian 0 S := by
  let μ := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S
  have hmeas : Measurable (fun x : Fin n → EuclideanSpace ℝ ι ↦
      (Real.sqrt n)⁻¹ • ∑ i, ((ε i : ℤ) : ℝ) • x i) := by fun_prop
  have : IsProbabilityMeasure (μ.map fun x ↦ (Real.sqrt n)⁻¹ • ∑ i, ((ε i : ℤ) : ℝ) • x i) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hexp (x : Fin n → EuclideanSpace ℝ ι) :
      Complex.exp ((⟪(Real.sqrt n)⁻¹ • ∑ i, ((ε i : ℤ) : ℝ) • x i, t⟫_ℝ : ℝ) * Complex.I) =
        ∏ i : Fin n, Complex.exp
          ((⟪x i, (((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) • t⟫_ℝ : ℝ) * Complex.I) := by
    simp only [real_inner_smul_left, real_inner_smul_right, sum_inner, Complex.ofReal_mul,
      Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  change (∫ x : Fin n → EuclideanSpace ℝ ι,
      Complex.exp ((⟪(Real.sqrt n)⁻¹ • ∑ i, ((ε i : ℤ) : ℝ) • x i, t⟫_ℝ : ℝ) * Complex.I)
      ∂μ) = charFun (multivariateGaussian 0 S) t
  simp_rw [hexp]
  rw [integral_fintype_prod_eq_prod
    (f := fun i (y : EuclideanSpace ℝ ι) ↦
      Complex.exp ((⟪y, (((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) • t⟫_ℝ : ℝ) * Complex.I))]
  have hfac (i : Fin n) :
      (∫ y : EuclideanSpace ℝ ι,
        Complex.exp ((⟪y, (((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) • t⟫_ℝ : ℝ) * Complex.I)
        ∂multivariateGaussian 0 S) =
        Complex.exp (-(t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / (2 * (n : ℂ))) := by
    have hcf := charFun_multivariateGaussian (μ := 0) hS
      ((((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) • t)
    rw [charFun_apply] at hcf
    rw [hcf]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hquad : (((((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) • t).ofLp ⬝ᵥ
        S *ᵥ ((((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) • t).ofLp) =
        (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / n := by
      have heps : ((ε i : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      have hsq : (((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
        rw [mul_pow, heps, one_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      change ((((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) • t.ofLp) ⬝ᵥ
          S *ᵥ ((((ε i : ℤ) : ℝ) * (Real.sqrt n)⁻¹) • t.ofLp) = (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / n
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, hsq, div_eq_inv_mul]
    rw [hquad, Complex.ofReal_div, Complex.ofReal_natCast]; congr 1; ring
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
  rw [charFun_multivariateGaussian hS t]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1; field_simp [hn_ne]

/-- Continuity of the support function `g ↦ sup_{h ∈ S} ⟪g, h⟫` for nonempty bounded `S`. -/
lemma continuous_sSup_inner {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℝ ι)} (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    Continuous (fun g : EuclideanSpace ℝ ι ↦ sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S)) := by
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : EuclideanSpace ℝ ι)
  have hR_nonneg : 0 ≤ R := by
    have ⟨h₀, hh₀⟩ := hS_ne
    exact (norm_nonneg h₀).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hh₀)
  refine LipschitzWith.continuous (K := Real.toNNReal R)
    (LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_)
  rw [Real.dist_eq, Real.coe_toNNReal R hR_nonneg]
  have hbdd (g : EuclideanSpace ℝ ι) : BddAbove ((fun h ↦ ⟪g, h⟫_ℝ) '' S) := by
    refine ⟨R * ‖g‖, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have hnorm : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hh
    exact (real_inner_le_norm g h).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg g))
  have hdiff_le (x y : EuclideanSpace ℝ ι) :
      sSup ((fun h ↦ ⟪x, h⟫_ℝ) '' S) - sSup ((fun h ↦ ⟪y, h⟫_ℝ) '' S) ≤ R * dist x y := by
    rw [sub_le_iff_le_add]
    refine csSup_le (Set.Nonempty.image _ hS_ne) ?_
    rintro _ ⟨h, hh, rfl⟩
    have hnorm : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hh
    have hsplit : ⟪x, h⟫_ℝ = ⟪y, h⟫_ℝ + ⟪x - y, h⟫_ℝ := by rw [← inner_add_left, add_sub_cancel]
    have h1 : ⟪x - y, h⟫_ℝ ≤ R * dist x y := by
      rw [dist_eq_norm]
      exact (real_inner_le_norm (x - y) h).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    linarith [le_csSup (hbdd y) (mem_image_of_mem _ hh)]
  have h21 :
      sSup ((fun h ↦ ⟪g₂, h⟫_ℝ) '' S) - sSup ((fun h ↦ ⟪g₁, h⟫_ℝ) '' S) ≤ R * dist g₁ g₂ := by
    have h := hdiff_le g₂ g₁; rwa [dist_comm] at h
  exact abs_le.mpr ⟨by linarith, hdiff_le g₁ g₂⟩

/-- Integrability of the support function `g ↦ sup_{h ∈ S} ⟪g, h⟫` under `stdGaussian`. -/
lemma integrable_sSup_inner_stdGaussian {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℝ ι)} (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    Integrable (fun g : EuclideanSpace ℝ ι ↦
      sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : EuclideanSpace ℝ ι)
  have hbound (g : EuclideanSpace ℝ ι) :
      |sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S)| ≤ R * ‖g‖ := by
    have ⟨h₀, hh₀⟩ := hS_ne
    have hmem_bdd : BddAbove ((fun h ↦ ⟪g, h⟫_ℝ) '' S) := by
      refine ⟨R * ‖g‖, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      have hnorm : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hh
      exact (real_inner_le_norm g h).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg g))
    have hupper : sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S) ≤ R * ‖g‖ := by
      refine csSup_le (Set.Nonempty.image _ hS_ne) ?_
      rintro _ ⟨h, hh, rfl⟩
      have hnorm : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hh
      exact (real_inner_le_norm g h).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg g))
    have hlower : -(R * ‖g‖) ≤ sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S) := by
      have hnorm0 : ‖h₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hh₀
      have h1 : -(R * ‖g‖) ≤ ⟪g, h₀⟫_ℝ := by
        have hcs : |⟪g, h₀⟫_ℝ| ≤ ‖g‖ * ‖h₀‖ := abs_real_inner_le_norm g h₀
        linarith [(abs_le.mp hcs).1, mul_le_mul_of_nonneg_left hnorm0 (norm_nonneg g)]
      exact h1.trans (le_csSup hmem_bdd (mem_image_of_mem _ hh₀))
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hnorm_int : Integrable (fun g : EuclideanSpace ℝ ι ↦ R * ‖g‖)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ι))).norm.const_mul R
  exact hnorm_int.mono' (continuous_sSup_inner hS_ne hS_bdd).aestronglyMeasurable
    (.of_forall fun g ↦ by simpa [Real.norm_eq_abs] using hbound g)

private lemma integrable_sSup_inner_sqrt_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {T : Set (EuclideanSpace ℝ ι)}
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T) :
    Integrable (fun g : EuclideanSpace ℝ ι ↦
      sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' T))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let L := (CFC.sqrt S).toEuclideanLin.toContinuousLinearMap
  have himg_ne : (L '' T).Nonempty := Set.Nonempty.image L hT_ne
  have himg_bdd : Bornology.IsBounded (L '' T) := L.lipschitzWith.isBounded_image hT_bdd
  have heq : (fun g : EuclideanSpace ℝ ι ↦
      sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' T)) =
      fun g ↦ sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' (L '' T)) := by
    funext g; congr 1; ext r; simp [L]
  rw [heq]
  exact integrable_sSup_inner_stdGaussian himg_ne himg_bdd

/-- **Gaussian Rademacher symmetrization** for `multivariateGaussian 0 C`:
for i.i.d. `X_1, ..., X_n ~ N(0, C)` (`n > 0`) and a bounded nonempty set `S`,
`E_X E_ε sup_{h ∈ S} ∑ i, ε_i ⟪X_i, h⟫ = √n * E_g sup_{h ∈ S} ⟪g, C^{1/2} h⟫`
where `g ~ N(0, I)`. -/
theorem integral_expect_rademacher_sup_multivariateGaussian {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hn : 0 < n) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {S : Set (EuclideanSpace ℝ ι)} (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    ∫ x : Fin n → EuclideanSpace ℝ ι,
        (𝔼 ε : Fin n → ℤˣ,
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S))
        ∂(Measure.pi fun _ ↦ multivariateGaussian 0 C) =
      Real.sqrt n * ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt C).toEuclideanLin h⟫_ℝ) '' S)
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  let μπ := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 C
  let φ : (Fin n → ℤˣ) → (Fin n → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
    fun ε x ↦ (Real.sqrt n)⁻¹ • ∑ i, ((ε i : ℤ) : ℝ) • x i
  have hφ_meas (ε : Fin n → ℤˣ) : Measurable (φ ε) := by fun_prop
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hpt (ε : Fin n → ℤˣ) (x : Fin n → EuclideanSpace ℝ ι) :
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S) =
        Real.sqrt n * sSup ((fun h ↦ ⟪φ ε x, h⟫_ℝ) '' S) := by
    have heq : (fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S =
        (Real.sqrt n) • ((fun h ↦ ⟪φ ε x, h⟫_ℝ) '' S) := by
      ext r; simp only [mem_image, mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨⟪φ ε x, h⟫_ℝ, ⟨h, hh, rfl⟩, ?_⟩
        simp only [φ, real_inner_smul_left, sum_inner]; field_simp [hsqrt_pos.ne']
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        refine ⟨h, hh, ?_⟩
        simp only [φ, real_inner_smul_left, sum_inner]; field_simp [hsqrt_pos.ne']
    rw [heq, Real.sSup_smul_of_nonneg hsqrt_pos.le, smul_eq_mul]
  have hint_mg : Integrable (fun y : EuclideanSpace ℝ ι ↦
      sSup ((fun h ↦ ⟪y, h⟫_ℝ) '' S)) (multivariateGaussian 0 C) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt C,
      integrable_map_measure (continuous_sSup_inner hS_ne hS_bdd).aestronglyMeasurable
        (by fun_prop)]
    have heq_f : ((fun y : EuclideanSpace ℝ ι ↦ sSup ((fun h ↦ ⟪y, h⟫_ℝ) '' S)) ∘
        ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C))) =
        fun g ↦ sSup ((fun h ↦ ⟪g, (CFC.sqrt C).toEuclideanLin h⟫_ℝ) '' S) := by
      funext g; simp only [Function.comp_apply, Matrix.toEuclideanCLM_apply]
      congr 1; ext r; simp only [mem_image]
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, by rw [← LinearMap.adjoint_inner_left,
          cfcSqrt_toEuclideanLin_adjoint C]⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, by rw [← LinearMap.adjoint_inner_left,
          cfcSqrt_toEuclideanLin_adjoint C]⟩
    rw [heq_f]
    exact integrable_sSup_inner_sqrt_stdGaussian C hS_ne hS_bdd
  have hint_eps (ε : Fin n → ℤˣ) : Integrable (fun x : Fin n → EuclideanSpace ℝ ι ↦
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S)) μπ := by
    rw [show (fun x : Fin n → EuclideanSpace ℝ ι ↦
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S)) =
        fun x ↦ Real.sqrt n * sSup ((fun h ↦ ⟪φ ε x, h⟫_ℝ) '' S) from funext (hpt ε)]
    refine Integrable.const_mul ?_ (Real.sqrt n)
    have hmap_mg : μπ.map (φ ε) = multivariateGaussian 0 C :=
      map_sum_rademacher_pi_multivariateGaussian_zero hn hC ε
    rw [← hmap_mg] at hint_mg
    exact (integrable_map_measure hint_mg.aestronglyMeasurable (hφ_meas ε).aemeasurable).mp hint_mg
  have hsingle (ε : Fin n → ℤˣ) :
      (∫ x : Fin n → EuclideanSpace ℝ ι,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S) ∂μπ) =
        Real.sqrt n * ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt C).toEuclideanLin h⟫_ℝ) '' S)
          ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [show (fun x : Fin n → EuclideanSpace ℝ ι ↦
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S)) =
        fun x ↦ Real.sqrt n * sSup ((fun h ↦ ⟪φ ε x, h⟫_ℝ) '' S) from funext (hpt ε),
      integral_const_mul]
    congr 1
    have hmap_mg : μπ.map (φ ε) = multivariateGaussian 0 C :=
      map_sum_rademacher_pi_multivariateGaussian_zero hn hC ε
    have h1 : (∫ x : Fin n → EuclideanSpace ℝ ι,
        sSup ((fun h ↦ ⟪φ ε x, h⟫_ℝ) '' S) ∂μπ) =
        ∫ y : EuclideanSpace ℝ ι,
          sSup ((fun h ↦ ⟪y, h⟫_ℝ) '' S) ∂(μπ.map (φ ε)) :=
      (integral_map (hφ_meas ε).aemeasurable (by
        rw [hmap_mg]; exact hint_mg.aestronglyMeasurable)).symm
    rw [h1, hmap_mg,
      TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt C,
      integral_map (by fun_prop) (by
        rw [← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt C]
        exact hint_mg.aestronglyMeasurable)]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only [Function.comp_apply]; congr 1; ext r; simp only [mem_image]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, by rw [Matrix.toEuclideanCLM_apply,
        ← LinearMap.adjoint_inner_left, cfcSqrt_toEuclideanLin_adjoint C]⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, by rw [Matrix.toEuclideanCLM_apply,
        ← LinearMap.adjoint_inner_left, cfcSqrt_toEuclideanLin_adjoint C]⟩
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ fun ε _ ↦ hint_eps ε]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp [hcard_pos.ne']

/-- **Gaussian Rademacher symmetrization** for `stdGaussianMatrix p₁ p₂` with the Frobenius
inner product `(hᵀ * X).trace`. -/
theorem integral_expect_rademacher_sup_stdGaussianMatrix {n p₁ p₂ : ℕ} (hn : 0 < n)
    {S : Set (Matrix (Fin p₁) (Fin p₂) ℝ)} (hS_ne : S.Nonempty)
    (hS_bdd : open scoped Matrix.Norms.Frobenius in Bornology.IsBounded S) :
    ∫ X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ,
        (𝔼 ε : Fin n → ℤˣ,
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * (hᵀ * X i).trace) '' S))
        ∂(Measure.pi fun _ ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂) =
      Real.sqrt n * ∫ G, sSup ((fun h ↦ (hᵀ * G).trace) '' S)
        ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
  let e : Matrix (Fin p₁) (Fin p₂) ℝ → EuclideanSpace ℝ (Fin p₁ × Fin p₂) := matToEuclid
  have he_mp : MeasurePreserving e (TauCeti.Probability.stdGaussianMatrix p₁ p₂)
      (stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂))) :=
    measurePreserving_matToEuclid p₁ p₂
  have hpi_mp : MeasurePreserving (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦ fun i ↦ e (X i))
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂)
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂))) :=
    ⟨measurable_pi_iff.mpr fun i ↦ he_mp.measurable.comp (measurable_pi_apply i),
      by rw [Measure.pi_map_pi (fun _ ↦ he_mp.aemeasurable)]; simp_rw [he_mp.map_eq]⟩
  have hS'_ne : (e '' S).Nonempty := Set.Nonempty.image e hS_ne
  have hS'_bdd : Bornology.IsBounded (e '' S) := by
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : Matrix (Fin p₁) (Fin p₂) ℝ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p₁ × Fin p₂))]
    refine ⟨R, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have hnorm : open scoped Matrix.Norms.Frobenius in ‖h‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hh
    have he_norm : open scoped Matrix.Norms.Frobenius in ‖e h‖ = ‖h‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_matToEuclid_sq_eq_trace, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]
    simpa [Metric.mem_closedBall, dist_zero_right, he_norm] using hnorm
  have hS'_eq (x : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) (ε : Fin n → ℤˣ) :
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * (hᵀ * x i).trace) '' S) =
        sSup ((fun h' ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪e (x i), h'⟫_ℝ) '' (e '' S)) := by
    congr 1; ext r; simp only [mem_image]
    constructor
    · rintro ⟨h, hh, rfl⟩; refine ⟨e h, ⟨h, hh, rfl⟩, Finset.sum_congr rfl fun i _ ↦ ?_⟩
      rw [inner_matToEuclid_eq_trace, show ((x i)ᵀ * h).trace = (hᵀ * x i).trace by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]]
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; refine ⟨h, hh, Finset.sum_congr rfl fun i _ ↦ ?_⟩
      rw [inner_matToEuclid_eq_trace, show ((x i)ᵀ * h).trace = (hᵀ * x i).trace by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]]
  have hRHS_eq :
      (∫ G, sSup ((fun h ↦ (hᵀ * G).trace) '' S)
          ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂)) =
        ∫ g, sSup ((fun h' ↦ ⟪g, (CFC.sqrt (1 : Matrix (Fin p₁ × Fin p₂)
          (Fin p₁ × Fin p₂) ℝ)).toEuclideanLin h'⟫_ℝ) '' (e '' S))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂))) := by
    have h1 : (∫ G, sSup ((fun h ↦ (hᵀ * G).trace) '' S)
        ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂)) =
        ∫ g, sSup ((fun h' ↦ ⟪g, h'⟫_ℝ) '' (e '' S))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂))) := by
      rw [← he_mp.map_eq, integral_map he_mp.measurable.aemeasurable
        (continuous_sSup_inner hS'_ne hS'_bdd).aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun G ↦ ?_)
      dsimp only [Function.comp_apply]; congr 1; ext r; simp only [mem_image]
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨e h, ⟨h, hh, rfl⟩, by
          rw [inner_matToEuclid_eq_trace, show (Gᵀ * h).trace = (hᵀ * G).trace by
            rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]]⟩
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, by
          rw [inner_matToEuclid_eq_trace, show (Gᵀ * h).trace = (hᵀ * G).trace by
            rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]]⟩
    rw [h1]
    simp only [CFC.sqrt_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hf_cont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin p₁ × Fin p₂) ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h' ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h'⟫_ℝ) '' (e '' S))) := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    have hterm (ε : Fin n → ℤˣ) :
        Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin p₁ × Fin p₂) ↦
          sSup ((fun h' ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h'⟫_ℝ) '' (e '' S))) := by
      have hsum_cont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin p₁ × Fin p₂) ↦
          ∑ i, ((ε i : ℤ) : ℝ) • x i) := by fun_prop
      have hcomp := (continuous_sSup_inner hS'_ne hS'_bdd).comp hsum_cont
      refine hcomp.congr fun x ↦ ?_
      simp only [Function.comp_apply]; congr 1; ext r; simp only [mem_image]
      constructor
      · rintro ⟨h', hh', rfl⟩
        exact ⟨h', hh', by simp only [sum_inner, real_inner_smul_left]⟩
      · rintro ⟨h', hh', rfl⟩
        exact ⟨h', hh', by simp only [sum_inner, real_inner_smul_left]⟩
    fun_prop
  have hLHS_eq :
      (∫ X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ,
        (𝔼 ε : Fin n → ℤˣ, sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * (hᵀ * X i).trace) '' S))
        ∂(Measure.pi fun _ ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂)) =
        ∫ x : Fin n → EuclideanSpace ℝ (Fin p₁ × Fin p₂),
          (𝔼 ε : Fin n → ℤˣ,
            sSup ((fun h' ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h'⟫_ℝ) '' (e '' S)))
          ∂(Measure.pi fun _ ↦
            multivariateGaussian (0 : EuclideanSpace ℝ (Fin p₁ × Fin p₂)) 1) := by
    simp_rw [hS'_eq]
    rw [multivariateGaussian_zero_one, ← hpi_mp.map_eq,
      integral_map hpi_mp.measurable.aemeasurable
        (by rw [hpi_mp.map_eq]; exact hf_cont.aestronglyMeasurable)]
  rw [hLHS_eq, hRHS_eq]
  exact integral_expect_rademacher_sup_multivariateGaussian hn Matrix.PosSemidef.one hS'_ne hS'_bdd

end RademacherSymmetrization

end Papers.arxiv_2012_00807
