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

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Core Definitions and Matrix-Expectation Identities for Operator Shifting

Foundational definitions and algebraic/probabilistic identities for operator shifting on noisy
elliptic linear systems $\hat{\mathbf{A}} \hat{\mathbf{x}} = \mathbf{b}$ approximating
$\mathbf{A} \mathbf{x} = \mathbf{b}$:

1. Real matrix quadratic forms `quadForm` and Frobenius norm trace identity.
2. Entrywise matrix expectation `expectedMatrix` with linearity, Hermitian /
   positive (semi)definiteness, Loewner monotonicity, trace, and quadratic-form evaluation.
3. Matrix covariance trace `matrixCovTrace`, equal to the sum of entrywise
   variances and to $\mathrm{tr}(\mathbb{E}[\mathbf{M}^2] - \mathbb{E}[\mathbf{M}]^2)$ for
   Hermitian random matrices.
4. Operator inner product `opInner`, squared operator norm `opNormSq`, and operator
   mean-squared error `opMSE` induced by positive semidefinite weights $(\mathbf{B}, \mathbf{R})$.
5. Operator shifting inverse `augInverse`, approximation `augApprox`, fixed-RHS error
   `fixedRhsError`, semi-Bayesian error `bayesError`, and prior autocorrelation matrix
   `autoCorMatrix` with its trace-quadratic-form duality.

## Main declarations

- `quadForm`, `dotProduct_transpose_mul_mul_mulVec`,
  `frobeniusNorm_sq_eq_trace_transpose_mul`.
- `expectedMatrix`, `matrixCovTrace`.
- `opInner`, `opNormSq`, `opMSE`, `opNormSq_one_one_eq_frobeniusNorm_sq`,
  `bayesError_eq_opMSE`.
- `augInverse`, `augApprox`,
  `fixedRhsError`, `bayesError`.
- `autoCorMatrix`,
  `integral_quadForm_eq_trace_mul_autoCorMatrix`,
  `trace_conjSqrt_mul_eq_integral_quadForm`,
  `bayesError_eq_trace_mul_autoCorMatrix`,
  `bayesError_eq_integral_trace_conjSqrt`.

## Source correspondence

- `ex_article.tex` (`arXiv:2010.09656v5`):
  Section 1 (lines 184–201), Section 3 (lines 290–299), Section 5 (lines 438–466),
  and Section 8 (lines 674–686).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2010_09656

/-! ### Quadratic Forms and Frobenius Norm Identity -/

section QuadForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Real quadratic form `x ⬝ᵥ B *ᵥ x` of a square matrix `B` at a vector `x`. -/
def quadForm (B : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

/-- Definitional expansion of `quadForm`. -/
theorem quadForm_def (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm B x = x ⬝ᵥ B *ᵥ x := rfl

/-- The quadratic form of the zero matrix vanishes. -/
@[simp, grind =]
theorem quadForm_zero (x : ι → ℝ) : quadForm (0 : Matrix ι ι ℝ) x = 0 := by
  simp [quadForm_def]

/-- The quadratic form of the identity matrix is the Euclidean dot product `x ⬝ᵥ x`. -/
@[simp, grind =]
theorem quadForm_one [DecidableEq ι] (x : ι → ℝ) :
    quadForm (1 : Matrix ι ι ℝ) x = x ⬝ᵥ x := by
  simp [quadForm_def]

/-- Negating the matrix negates its quadratic form. -/
@[simp, grind =]
theorem quadForm_neg (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (-B) x = -quadForm B x := by
  simp [quadForm_def, neg_mulVec]

/-- The quadratic form is additive in the matrix argument. -/
@[simp, grind =]
theorem quadForm_add (B₁ B₂ : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (B₁ + B₂) x = quadForm B₁ x + quadForm B₂ x := by
  simp [quadForm_def, add_mulVec, dotProduct_add]

/-- The quadratic form is subtractive in the matrix argument. -/
@[simp, grind =]
theorem quadForm_sub (B₁ B₂ : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (B₁ - B₂) x = quadForm B₁ x - quadForm B₂ x := by
  simp [quadForm_def, sub_mulVec, dotProduct_sub]

/-- Scaling the matrix scales its quadratic form. -/
@[simp, grind =]
theorem quadForm_smul (c : ℝ) (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (c • B) x = c * quadForm B x := by
  simp [quadForm_def, smul_mulVec, dotProduct_smul]

/-- Every quadratic form vanishes at the zero vector. -/
@[simp, grind =]
theorem quadForm_zero_vec (B : Matrix ι ι ℝ) : quadForm B 0 = 0 := by
  simp [quadForm_def]

/-- Every quadratic form is even in the vector argument. -/
@[simp, grind =]
theorem quadForm_neg_vec (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm B (-x) = quadForm B x := by
  simp [quadForm_def, mulVec_neg]

/-- Scaling the vector scales the quadratic form by the square of the scalar. -/
theorem quadForm_smul_vec (B : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm B (c • x) = c ^ 2 * quadForm B x := by
  simp only [quadForm_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Transposing a real matrix preserves its quadratic form. -/
theorem quadForm_transpose (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm Bᵀ x = quadForm B x := by
  rw [quadForm_def, quadForm_def, dotProduct_transpose_mulVec]

/-- Symmetric expansion of `quadForm B (x + y)` when `B` is Hermitian. -/
theorem quadForm_add_vec {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x y : ι → ℝ) :
    quadForm B (x + y) = quadForm B x + 2 * (x ⬝ᵥ B *ᵥ y) + quadForm B y := by
  have hsym : y ⬝ᵥ B *ᵥ x = x ⬝ᵥ B *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    have hBt : Bᵀ = B := by simpa [conjTranspose_eq_transpose_of_trivial] using hB.eq
    rw [hBt, dotProduct_comm]
  simp only [quadForm_def, mulVec_add, add_dotProduct, dotProduct_add, hsym]
  ring

/-- Symmetric expansion of `quadForm B (x - y)` when `B` is Hermitian. -/
theorem quadForm_sub_vec {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x y : ι → ℝ) :
    quadForm B (x - y) = quadForm B x - 2 * (x ⬝ᵥ B *ᵥ y) + quadForm B y := by
  have h := quadForm_add_vec hB x (-y)
  simpa [sub_eq_add_neg, mulVec_neg, dotProduct_neg] using h

/-- The quadratic form of `1` equals the squared Euclidean norm on `EuclideanSpace ℝ ι`. -/
theorem quadForm_one_eq_norm_sq [DecidableEq ι] (x : ι → ℝ) :
    quadForm (1 : Matrix ι ι ℝ) x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [quadForm_one, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Pullback of a bilinear/quadratic matrix pairing along a rectangular matrix `M`. -/
theorem dotProduct_transpose_mul_mul_mulVec (M : Matrix κ ι ℝ) (B : Matrix κ κ ℝ)
    (x y : ι → ℝ) :
    x ⬝ᵥ (Mᵀ * B * M) *ᵥ y = (M *ᵥ x) ⬝ᵥ B *ᵥ (M *ᵥ y) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Congruence identity for quadratic forms: `quadForm (Mᵀ * B * M) x = quadForm B (M *ᵥ x)`. -/
theorem quadForm_transpose_mul_mul (M : Matrix κ ι ℝ) (B : Matrix κ κ ℝ) (x : ι → ℝ) :
    quadForm (Mᵀ * B * M) x = quadForm B (M *ᵥ x) := by
  rw [quadForm_def, quadForm_def, dotProduct_transpose_mul_mul_mulVec]

/-- A positive semidefinite matrix has nonnegative quadratic form. -/
theorem quadForm_nonneg {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (x : ι → ℝ) :
    0 ≤ quadForm B x := by
  simpa [quadForm_def] using hB.dotProduct_mulVec_nonneg x

/-- A positive definite matrix has strictly positive quadratic form on nonzero vectors. -/
theorem quadForm_pos {B : Matrix ι ι ℝ} (hB : B.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < quadForm B x := by
  simpa [quadForm_def] using hB.dotProduct_mulVec_pos hx

/-- Loewner order implies pointwise inequality of quadratic forms. -/
theorem quadForm_mono {B₁ B₂ : Matrix ι ι ℝ} (hB : B₁ ≤ B₂) (x : ι → ℝ) :
    quadForm B₁ x ≤ quadForm B₂ x := by
  have hnn : 0 ≤ quadForm (B₂ - B₁) x := quadForm_nonneg (Matrix.le_iff.mp hB) x
  rw [quadForm_sub] at hnn
  linarith

/-- For Hermitian matrices, Loewner order is equivalent to pointwise quadratic-form dominance. -/
theorem le_iff_quadForm_le {B₁ B₂ : Matrix ι ι ℝ} (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) :
    B₁ ≤ B₂ ↔ ∀ x : ι → ℝ, quadForm B₁ x ≤ quadForm B₂ x := by
  refine ⟨fun h x ↦ quadForm_mono h x, fun h ↦ Matrix.le_iff.mpr ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hB₂.sub hB₁) fun x ↦ ?_
  have hx := sub_nonneg.mpr (h x)
  rw [← quadForm_sub] at hx
  simpa only [star_trivial, ← quadForm_def] using hx

/-- Continuity of `quadForm B`. -/
@[fun_prop]
theorem continuous_quadForm (B : Matrix ι ι ℝ) : Continuous (quadForm B) := by
  rw [show quadForm B = fun x ↦ x ⬝ᵥ B *ᵥ x from rfl]
  simp only [dotProduct, mulVec]
  fun_prop

/-- Measurability of `quadForm B`. -/
@[fun_prop]
theorem measurable_quadForm (B : Matrix ι ι ℝ) : Measurable (quadForm B) :=
  (continuous_quadForm B).measurable

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of a real matrix `C` equals `(Cᵀ * C).trace`. -/
theorem frobeniusNorm_sq_eq_trace_transpose_mul (C : Matrix κ ι ℝ) :
    ‖C‖ ^ 2 = (Cᵀ * C).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

end QuadForm

/-! ### Entrywise Matrix Expectation and Covariance Trace -/

section ExpectedMatrix

variable {Ω m n k ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Entrywise Bochner expectation of a matrix-valued random variable. -/
def expectedMatrix (μ : Measure Ω) (M : Ω → Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ

/-- Definitional expansion of `expectedMatrix`. -/
theorem expectedMatrix_def (μ : Measure Ω) (M : Ω → Matrix m n ℝ) :
    expectedMatrix μ M = Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ := rfl

/-- Entrywise evaluation of `expectedMatrix`. -/
@[simp, grind =]
theorem expectedMatrix_apply (μ : Measure Ω) (M : Ω → Matrix m n ℝ) (i : m) (j : n) :
    expectedMatrix μ M i j = ∫ ω, M ω i j ∂μ := rfl

/-- Expectation of a constant matrix under a probability measure. -/
theorem expectedMatrix_const [IsProbabilityMeasure μ] (C : Matrix m n ℝ) :
    expectedMatrix μ (fun _ ↦ C) = C := by
  ext i j
  simp

/-- Scalar multiplication commutes with `expectedMatrix`. -/
theorem expectedMatrix_smul (c : ℝ) (M : Ω → Matrix m n ℝ) :
    expectedMatrix μ (fun ω ↦ c • M ω) = c • expectedMatrix μ M := by
  ext i j
  simp [integral_const_mul]

/-- `expectedMatrix` is additive for entrywise integrable matrix-valued functions. -/
theorem expectedMatrix_add {M N : Ω → Matrix m n ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hN : ∀ i j, Integrable (fun ω ↦ N ω i j) μ) :
    expectedMatrix μ (fun ω ↦ M ω + N ω) = expectedMatrix μ M + expectedMatrix μ N := by
  ext i j
  simp [integral_add (hM i j) (hN i j)]

/-- `expectedMatrix` is subtractive for entrywise integrable matrix-valued functions. -/
theorem expectedMatrix_sub {M N : Ω → Matrix m n ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hN : ∀ i j, Integrable (fun ω ↦ N ω i j) μ) :
    expectedMatrix μ (fun ω ↦ M ω - N ω) = expectedMatrix μ M - expectedMatrix μ N := by
  ext i j
  simp [integral_sub (hM i j) (hN i j)]

/-- Transposition commutes with `expectedMatrix`. -/
@[simp, grind =]
theorem expectedMatrix_transpose (M : Ω → Matrix m n ℝ) :
    (expectedMatrix μ M)ᵀ = expectedMatrix μ (fun ω ↦ (M ω)ᵀ) := by
  ext i j
  rfl

/-- An almost-everywhere Hermitian random matrix has Hermitian expectation. -/
theorem isHermitian_expectedMatrix {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ᵐ ω ∂μ, (M ω).IsHermitian) :
    (expectedMatrix μ M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, expectedMatrix_apply]
  refine integral_congr_ae ?_
  filter_upwards [hM] with ω hω
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hω.eq i) j

/-- Trace commutes with `expectedMatrix` under entrywise integrability. -/
theorem expectedMatrix_trace [Fintype ι] {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    (expectedMatrix μ M).trace = ∫ ω, (M ω).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, expectedMatrix_apply]
  exact (integral_finsetSum _ fun i _ ↦ hM i i).symm

/-- Constant left matrix multiplication commutes with `expectedMatrix`. -/
theorem expectedMatrix_mul_left [Fintype k] (C : Matrix m k ℝ) (M : Ω → Matrix k n ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    expectedMatrix μ (fun ω ↦ C * M ω) = C * expectedMatrix μ M := by
  ext i j
  simp only [expectedMatrix_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun l _ ↦ (hM l j).const_mul (C i l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul]

/-- Constant right matrix multiplication commutes with `expectedMatrix`. -/
theorem expectedMatrix_mul_right [Fintype k] (M : Ω → Matrix m k ℝ) (C : Matrix k n ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    expectedMatrix μ (fun ω ↦ M ω * C) = expectedMatrix μ M * C := by
  ext i j
  simp only [expectedMatrix_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun l _ ↦ (hM i l).mul_const (C l j)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_mul_const]

/-- Bilinear evaluation of `expectedMatrix μ M` pulls out of the Bochner integral. -/
theorem dotProduct_expectedMatrix_mulVec [Fintype m] [Fintype n] {M : Ω → Matrix m n ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (x : m → ℝ) (y : n → ℝ) :
    x ⬝ᵥ (expectedMatrix μ M) *ᵥ y = ∫ ω, x ⬝ᵥ M ω *ᵥ y ∂μ := by
  have hint : ∀ i : m, Integrable (fun ω ↦ x i * ∑ j : n, M ω i j * y j) μ := fun i ↦
    (integrable_finsetSum _ fun j _ ↦ (hM i j).mul_const (y j)).const_mul (x i)
  simp only [dotProduct, Matrix.mulVec, expectedMatrix_apply]
  symm
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hM i j).mul_const (y j)]
  refine congrArg (x i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [integral_mul_const]

/-- Quadratic-form evaluation of `expectedMatrix μ M` equals the expected quadratic form. -/
theorem quadForm_expectedMatrix [Fintype ι] {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (x : ι → ℝ) :
    quadForm (expectedMatrix μ M) x = ∫ ω, quadForm (M ω) x ∂μ := by
  simpa only [quadForm_def] using dotProduct_expectedMatrix_mulVec hM x x

/-- An almost-everywhere positive semidefinite random matrix has PSD expectation. -/
theorem posSemidef_expectedMatrix [Finite ι] {M : Ω → Matrix ι ι ℝ}
    (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hM_psd : ∀ᵐ ω ∂μ, (M ω).PosSemidef) :
    (expectedMatrix μ M).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_expectedMatrix (hM_psd.mono fun _ h ↦ h.isHermitian)) fun x ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_expectedMatrix_mulVec hM_int x x]
  refine integral_nonneg_of_ae (hM_psd.mono fun ω hω ↦ ?_)
  have hx := hω.dotProduct_mulVec_nonneg x
  simpa only [Pi.zero_apply, star_trivial] using hx

/-- An almost-everywhere PSD random matrix that is positive definite on a set of positive measure
has positive definite expectation. -/
theorem posDef_expectedMatrix_of_pos_measure [Finite ι] {M : Ω → Matrix ι ι ℝ}
    (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hM_psd : ∀ᵐ ω ∂μ, (M ω).PosSemidef)
    (hM_pos : 0 < μ {ω | (M ω).PosDef}) :
    (expectedMatrix μ M).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_expectedMatrix (hM_psd.mono fun _ h ↦ h.isHermitian), fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_expectedMatrix_mulVec hM_int x x]
  have hf_int : Integrable (fun ω ↦ x ⬝ᵥ M ω *ᵥ x) μ := by
    simp only [dotProduct, Matrix.mulVec]
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_finsetSum _ fun j _ ↦ (hM_int i j).mul_const (x j)).const_mul (x i)
  have hf_nn : 0 ≤ᵐ[μ] fun ω ↦ x ⬝ᵥ M ω *ᵥ x :=
    hM_psd.mono fun ω hω ↦ by
      have hnon := hω.dotProduct_mulVec_nonneg x
      simpa only [Pi.zero_apply, star_trivial] using hnon
  refine (integral_pos_iff_support_of_nonneg_ae hf_nn hf_int).mpr ?_
  refine lt_of_lt_of_le hM_pos (measure_mono fun ω hω ↦ ?_)
  exact (hω.dotProduct_mulVec_pos hx).ne'

/-- On a probability space, an almost-everywhere positive definite integrable random matrix has
positive definite expectation. -/
theorem posDef_expectedMatrix [Finite ι] [IsProbabilityMeasure μ] {M : Ω → Matrix ι ι ℝ}
    (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hM_ae : ∀ᵐ ω ∂μ, (M ω).PosDef) :
    (expectedMatrix μ M).PosDef := by
  refine posDef_expectedMatrix_of_pos_measure hM_int (hM_ae.mono fun _ h ↦ h.posSemidef) ?_
  have hcompl : μ {ω | (M ω).PosDef}ᶜ = 0 := by exact hM_ae
  have h1 : (1 : ENNReal) ≤ μ {ω | (M ω).PosDef} := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ {ω | (M ω).PosDef} + μ {ω | (M ω).PosDef}ᶜ := by
          simpa only [Set.union_compl_self] using
            measure_union_le {ω | (M ω).PosDef} {ω | (M ω).PosDef}ᶜ
      _ = μ {ω | (M ω).PosDef} := by rw [hcompl, add_zero]
  exact lt_of_lt_of_le zero_lt_one h1

/-- Loewner monotonicity of `expectedMatrix`. -/
theorem expectedMatrix_mono [Finite ι] {M N : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hN : ∀ i j, Integrable (fun ω ↦ N ω i j) μ)
    (hle : ∀ᵐ ω ∂μ, M ω ≤ N ω) :
    expectedMatrix μ M ≤ expectedMatrix μ N := by
  rw [Matrix.le_iff, ← expectedMatrix_sub hN hM]
  exact posSemidef_expectedMatrix (fun i j ↦ (hN i j).sub (hM i j))
    (hle.mono fun _ h ↦ Matrix.le_iff.mp h)

/-- Characterization of `expectedMatrix μ M ≤ A` via expected quadratic forms. -/
theorem expectedMatrix_le_iff [Fintype ι] {M : Ω → Matrix ι ι ℝ}
    (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hM_herm : ∀ᵐ ω ∂μ, (M ω).IsHermitian) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    expectedMatrix μ M ≤ A ↔ ∀ x : ι → ℝ, ∫ ω, quadForm (M ω) x ∂μ ≤ quadForm A x := by
  rw [le_iff_quadForm_le (isHermitian_expectedMatrix hM_herm) hA]
  simp_rw [quadForm_expectedMatrix hM_int]

/-- Characterization of `A ≤ expectedMatrix μ M` via expected quadratic forms. -/
theorem le_expectedMatrix_iff [Fintype ι] {M : Ω → Matrix ι ι ℝ}
    (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hM_herm : ∀ᵐ ω ∂μ, (M ω).IsHermitian) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A ≤ expectedMatrix μ M ↔ ∀ x : ι → ℝ, quadForm A x ≤ ∫ ω, quadForm (M ω) x ∂μ := by
  rw [le_iff_quadForm_le hA (isHermitian_expectedMatrix hM_herm)]
  simp_rw [quadForm_expectedMatrix hM_int]

/-- `expectedMatrix` commutes with `Matrix.fromBlocks`. -/
theorem expectedMatrix_fromBlocks
    (A : Ω → Matrix m k ℝ) (B : Ω → Matrix m n ℝ)
    (C : Ω → Matrix ι k ℝ) (D : Ω → Matrix ι n ℝ) :
    expectedMatrix μ (fun ω ↦ Matrix.fromBlocks (A ω) (B ω) (C ω) (D ω)) =
      Matrix.fromBlocks (expectedMatrix μ A) (expectedMatrix μ B)
        (expectedMatrix μ C) (expectedMatrix μ D) := by
  ext (i | i) (j | j) <;> rfl

/-- Total covariance trace $\mathrm{tr}(\mathrm{Cov}(\mathbf{M})) =
\mathrm{tr}(\mathbb{E}[\mathbf{M}^T \mathbf{M}] - \mathbb{E}[\mathbf{M}]^T \mathbb{E}[\mathbf{M}])$
of a random matrix `M`. -/
def matrixCovTrace [Fintype ι] (μ : Measure Ω) (M : Ω → Matrix ι ι ℝ) : ℝ :=
  (expectedMatrix μ (fun ω ↦ (M ω)ᵀ * M ω) -
    (expectedMatrix μ M)ᵀ * expectedMatrix μ M).trace

/-- Definitional expansion of `matrixCovTrace`. -/
theorem matrixCovTrace_def [Fintype ι] (μ : Measure Ω) (M : Ω → Matrix ι ι ℝ) :
    matrixCovTrace μ M =
      (expectedMatrix μ (fun ω ↦ (M ω)ᵀ * M ω) -
        (expectedMatrix μ M)ᵀ * expectedMatrix μ M).trace := rfl

/-- `matrixCovTrace` equals the sum of entrywise variances under entrywise $L^2$ integrability. -/
theorem matrixCovTrace_eq_sum_variance [Fintype ι] [IsProbabilityMeasure μ]
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 μ) :
    matrixCovTrace μ M = ∑ j : ι, ∑ i : ι, Var[fun ω ↦ M ω i j; μ] := by
  rw [matrixCovTrace_def, Matrix.trace_sub]
  simp only [Matrix.trace, Matrix.diag_apply, expectedMatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hint (j i : ι) : Integrable (fun ω ↦ M ω i j * M ω i j) μ :=
    (hM i j).integrable_mul (hM i j)
  have htr : (∑ j : ι, ∫ ω, ∑ i : ι, M ω i j * M ω i j ∂μ) =
      ∑ j : ι, ∑ i : ι, ∫ ω, (M ω i j) ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ hint j i]
    exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [sq]
  rw [htr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_eq_sub (hM i j), ← sq]
  rfl

/-- `matrixCovTrace` is nonnegative for any entrywise $L^2$-integrable random matrix. -/
theorem matrixCovTrace_nonneg [Fintype ι] [IsProbabilityMeasure μ]
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 μ) :
    0 ≤ matrixCovTrace μ M := by
  rw [matrixCovTrace_eq_sum_variance hM]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _

/-- For an almost-everywhere Hermitian random matrix, `matrixCovTrace` equals
`(expectedMatrix μ (fun ω ↦ M ω * M ω) - expectedMatrix μ M * expectedMatrix μ M).trace`. -/
theorem matrixCovTrace_eq_of_isHermitian [Fintype ι]
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ᵐ ω ∂μ, (M ω).IsHermitian) :
    matrixCovTrace μ M =
      (expectedMatrix μ (fun ω ↦ M ω * M ω) - expectedMatrix μ M * expectedMatrix μ M).trace := by
  rw [matrixCovTrace_def]
  have hEt : (expectedMatrix μ M)ᵀ = expectedMatrix μ M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isHermitian_expectedMatrix hM).eq
  have hcongr : expectedMatrix μ (fun ω ↦ (M ω)ᵀ * M ω) =
      expectedMatrix μ (fun ω ↦ M ω * M ω) := by
    ext i j
    simp only [expectedMatrix_apply]
    refine integral_congr_ae ?_
    filter_upwards [hM] with ω hω
    have ht : (M ω)ᵀ = M ω := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hω.eq
    rw [ht]
  rw [hEt, hcongr]

end ExpectedMatrix

/-! ### Operator Augmentation Operators and Fixed-RHS / Bayesian Errors -/

section AugmentationDefs

variable {Ω ι : Type*} [Fintype ι]

/-- The augmented inverse operator $\hat{\mathbf{A}}^{-1} - \beta \hat{\mathbf{K}}$. -/
def augInverse [DecidableEq ι] (Ahat Khat : Matrix ι ι ℝ) (beta : ℝ) : Matrix ι ι ℝ :=
  Ahat⁻¹ - beta • Khat

/-- Definitional expansion of `augInverse`. -/
theorem augInverse_def [DecidableEq ι] (Ahat Khat : Matrix ι ι ℝ) (beta : ℝ) :
    augInverse Ahat Khat beta = Ahat⁻¹ - beta • Khat := rfl

/-- At `beta = 0`, `augInverse` reduces to the naive inverse `Ahat⁻¹`. -/
@[simp, grind =]
theorem augInverse_zero [DecidableEq ι] (Ahat Khat : Matrix ι ι ℝ) :
    augInverse Ahat Khat 0 = Ahat⁻¹ := by
  simp [augInverse_def]

/-- Decomposition of `augInverse Ahat Khat beta - A⁻¹`. -/
theorem augInverse_sub_inv [DecidableEq ι] (Ahat Khat A : Matrix ι ι ℝ) (beta : ℝ) :
    augInverse Ahat Khat beta - A⁻¹ = (Ahat⁻¹ - A⁻¹) - beta • Khat := by
  rw [augInverse_def]
  abel

/-- The augmented approximation $\tilde{\mathbf{x}}_\beta = (\hat{\mathbf{A}}^{-1} -
\beta \hat{\mathbf{K}}) \mathbf{b}$ for a right-hand side `b`. -/
def augApprox [DecidableEq ι] (Ahat Khat : Matrix ι ι ℝ) (beta : ℝ) (b : ι → ℝ) : ι → ℝ :=
  augInverse Ahat Khat beta *ᵥ b

/-- Definitional expansion of `augApprox`. -/
theorem augApprox_def [DecidableEq ι] (Ahat Khat : Matrix ι ι ℝ) (beta : ℝ) (b : ι → ℝ) :
    augApprox Ahat Khat beta b = augInverse Ahat Khat beta *ᵥ b := rfl

/-- At `beta = 0`, `augApprox` reduces to the naive solution `Ahat⁻¹ *ᵥ b`. -/
@[simp, grind =]
theorem augApprox_zero [DecidableEq ι] (Ahat Khat : Matrix ι ι ℝ) (b : ι → ℝ) :
    augApprox Ahat Khat 0 b = Ahat⁻¹ *ᵥ b := by
  simp [augApprox_def]

/-- Error vector identity `augApprox Ahat Khat beta b - A⁻¹ *ᵥ b`. -/
theorem augApprox_sub [DecidableEq ι] (Ahat Khat A : Matrix ι ι ℝ) (beta : ℝ) (b : ι → ℝ) :
    augApprox Ahat Khat beta b - A⁻¹ *ᵥ b =
      (augInverse Ahat Khat beta - A⁻¹) *ᵥ b := by
  rw [augApprox_def, sub_mulVec]

/-- Fixed-RHS error functional $\mathcal{E}_{\mathbf{B}}(\tilde{\mathbf{x}}_\beta) =
\mathbb{E}[\|\tilde{\mathbf{x}}_\beta - \mathbf{x}\|_{\mathbf{B}}^2]$ for deterministic `b`. -/
def fixedRhsError [DecidableEq ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (Ahat Khat : Ω → Matrix ι ι ℝ) (A B : Matrix ι ι ℝ) (beta : ℝ) (b : ι → ℝ) : ℝ :=
  ∫ ω, quadForm B (augApprox (Ahat ω) (Khat ω) beta b - A⁻¹ *ᵥ b) ∂μ

/-- Definitional expansion of `fixedRhsError`. -/
theorem fixedRhsError_def [DecidableEq ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (Ahat Khat : Ω → Matrix ι ι ℝ) (A B : Matrix ι ι ℝ) (beta : ℝ) (b : ι → ℝ) :
    fixedRhsError μ Ahat Khat A B beta b =
      ∫ ω, quadForm B (augApprox (Ahat ω) (Khat ω) beta b - A⁻¹ *ᵥ b) ∂μ := rfl

/-- When `B` is positive semidefinite, `fixedRhsError` is nonnegative. -/
theorem fixedRhsError_nonneg [DecidableEq ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (Ahat Khat : Ω → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (beta : ℝ) (b : ι → ℝ) :
    0 ≤ fixedRhsError μ Ahat Khat A B beta b := by
  rw [fixedRhsError_def]
  exact integral_nonneg fun ω ↦ quadForm_nonneg hB _

/-- For `B = 1`, `fixedRhsError` is the expected squared Euclidean norm error. -/
theorem fixedRhsError_one_eq_integral_norm_sq [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (Ahat Khat : Ω → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (beta : ℝ)
    (b : ι → ℝ) :
    fixedRhsError μ Ahat Khat A 1 beta b =
      ∫ ω, ‖WithLp.toLp 2 (augApprox (Ahat ω) (Khat ω) beta b - A⁻¹ *ᵥ b)‖ ^ 2 ∂μ := by
  rw [fixedRhsError_def]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  exact quadForm_one_eq_norm_sq _

/-- At `beta = 0`, `fixedRhsError` is the naive solution error. -/
theorem fixedRhsError_zero [DecidableEq ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (Ahat Khat : Ω → Matrix ι ι ℝ) (A B : Matrix ι ι ℝ) (b : ι → ℝ) :
    fixedRhsError μ Ahat Khat A B 0 b =
      ∫ ω, quadForm B ((Ahat ω)⁻¹ *ᵥ b - A⁻¹ *ᵥ b) ∂μ := by
  simp [fixedRhsError_def]

/-- Entrywise $L^2$ integrability of `ω ↦ augInverse (Ahat ω) (Khat ω) beta - A⁻¹`. -/
theorem memLp_augInverse_sub_inv [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Ahat Khat : Ω → Matrix ι ι ℝ}
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 μ)
    (A : Matrix ι ι ℝ) (beta : ℝ) (i j : ι) :
    MemLp (fun ω ↦ (augInverse (Ahat ω) (Khat ω) beta - A⁻¹) i j) 2 μ := by
  simp_rw [augInverse_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((hAhat i j).sub ((hKhat i j).const_mul beta)).sub (memLp_const _)

/-- Expressing `fixedRhsError` as a quadratic form of the expected error matrix. -/
theorem fixedRhsError_eq_quadForm_expectedMatrix [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} {beta : ℝ}
    (hInt : ∀ i j, Integrable (fun ω ↦
      ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
        (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) i j) μ)
    (b : ι → ℝ) :
    fixedRhsError μ Ahat Khat A B beta b =
      quadForm (expectedMatrix μ (fun ω ↦
        (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
          (augInverse (Ahat ω) (Khat ω) beta - A⁻¹))) b := by
  rw [fixedRhsError_def, quadForm_expectedMatrix hInt]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [augApprox_sub, quadForm_transpose_mul_mul]

/-- Semi-Bayesian error functional $\mathcal{E}^{\mathrm{Bayes}}_{\mathbf{B}}
(\tilde{\mathbf{x}}_\beta) = \mathbb{E}_P \mathbb{E}_D [\|\tilde{\mathbf{x}}_\beta -
\mathbf{x}\|_{\mathbf{B}}^2]$ for `b` drawn from prior `P` on `EuclideanSpace ℝ ι`. -/
def bayesError [DecidableEq ι] [MeasurableSpace Ω] (P : Measure (EuclideanSpace ℝ ι))
    (D : Measure Ω) (Ahat Khat : Ω → Matrix ι ι ℝ) (A B : Matrix ι ι ℝ) (beta : ℝ) : ℝ :=
  ∫ b : EuclideanSpace ℝ ι, fixedRhsError D Ahat Khat A B beta b.ofLp ∂P

/-- Definitional expansion of `bayesError`. -/
theorem bayesError_def [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure (EuclideanSpace ℝ ι)) (D : Measure Ω) (Ahat Khat : Ω → Matrix ι ι ℝ)
    (A B : Matrix ι ι ℝ) (beta : ℝ) :
    bayesError P D Ahat Khat A B beta =
      ∫ b : EuclideanSpace ℝ ι, fixedRhsError D Ahat Khat A B beta b.ofLp ∂P := rfl

/-- When `B` is positive semidefinite, `bayesError` is nonnegative. -/
theorem bayesError_nonneg [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure (EuclideanSpace ℝ ι)) (D : Measure Ω) (Ahat Khat : Ω → Matrix ι ι ℝ)
    (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (beta : ℝ) :
    0 ≤ bayesError P D Ahat Khat A B beta := by
  rw [bayesError_def]
  exact integral_nonneg fun b ↦ fixedRhsError_nonneg D Ahat Khat A hB beta b.ofLp

/-- At `beta = 0`, `bayesError` is the semi-Bayesian naive error. -/
theorem bayesError_zero [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure (EuclideanSpace ℝ ι)) (D : Measure Ω) (Ahat Khat : Ω → Matrix ι ι ℝ)
    (A B : Matrix ι ι ℝ) :
    bayesError P D Ahat Khat A B 0 =
      ∫ b : EuclideanSpace ℝ ι, fixedRhsError D Ahat Khat A B 0 b.ofLp ∂P := rfl

end AugmentationDefs

/-! ### Autocorrelation Matrix, Integrability Helper, and Trace Duality -/

section AutoCorrelation

variable {Ω ι κ : Type*}

/-- Entrywise integrability of `(M ω)ᵀ * B * N ω` when `M` and `N` are entrywise $L^2$. -/
theorem integrable_transpose_mul_mul_of_memLp [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype κ] {M N : Ω → Matrix κ ι ℝ} (B : Matrix κ κ ℝ)
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 μ)
    (hN : ∀ i j, MemLp (fun ω ↦ N ω i j) 2 μ) (i j : ι) :
    Integrable (fun ω ↦ ((M ω)ᵀ * B * N ω) i j) μ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine integrable_finsetSum _ fun l _ ↦ ?_
  simp_rw [Finset.sum_mul]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have h1 : MemLp (fun ω ↦ M ω k i * B k l) 2 μ := (hM k i).mul_const (B k l)
  exact h1.integrable_mul (hN l j)

/-- Prior autocorrelation matrix $\mathbf{R} = \mathbb{E}_P[\mathbf{b}\mathbf{b}^T]$ of a
distribution `P` on `EuclideanSpace ℝ ι`. -/
def autoCorMatrix (P : Measure (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  secondMomentMatrix P id

/-- Definitional expansion of `autoCorMatrix`. -/
theorem autoCorMatrix_def (P : Measure (EuclideanSpace ℝ ι)) :
    autoCorMatrix P = secondMomentMatrix P id := rfl

/-- Entrywise evaluation of `autoCorMatrix`. -/
@[simp, grind =]
theorem autoCorMatrix_apply (P : Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    autoCorMatrix P i j = ∫ b : EuclideanSpace ℝ ι, b i * b j ∂P := rfl

/-- Every autocorrelation matrix is Hermitian (symmetric). -/
theorem isHermitian_autoCorMatrix (P : Measure (EuclideanSpace ℝ ι)) :
    (autoCorMatrix P).IsHermitian :=
  isHermitian_secondMomentMatrix P id

/-- Every autocorrelation matrix of a square-integrable distribution is PSD. -/
theorem posSemidef_autoCorMatrix [Fintype ι] {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) :
    (autoCorMatrix P).PosSemidef :=
  posSemidef_secondMomentMatrix hP

/-- The autocorrelation matrix of a centered Gaussian `multivariateGaussian 0 W` with PSD
covariance `W` equals `W`. -/
theorem autoCorMatrix_multivariateGaussian_zero [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) :
    autoCorMatrix (multivariateGaussian (0 : EuclideanSpace ℝ ι) W) = W := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) W
  rw [autoCorMatrix_def, secondMomentMatrix_eq_covMatrix_add_outer IsGaussian.memLp_two_id,
    Measure.map_id]
  have h0 : (0 : EuclideanSpace ℝ ι).ofLp = 0 := rfl
  simp only [id_eq, integral_id_multivariateGaussian, h0, Matrix.vecMulVec_zero, add_zero]
  ext i j
  rw [TauCeti.covMatrix_apply]
  exact covariance_eval_multivariateGaussian hW i j

/-- The autocorrelation matrix of the standard Gaussian on `EuclideanSpace ℝ ι` is `1`. -/
@[simp]
theorem autoCorMatrix_stdGaussian [Fintype ι] [DecidableEq ι] :
    autoCorMatrix (stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  rw [← multivariateGaussian_zero_one]
  exact autoCorMatrix_multivariateGaussian_zero Matrix.PosSemidef.one

/-- Expectation of a quadratic form against `P` equals the trace against `autoCorMatrix P`:
$\mathbb{E}_P[\mathbf{b}^T \mathbf{C} \mathbf{b}] = \mathrm{tr}(\mathbf{C} \mathbf{R})$. -/
theorem integral_quadForm_eq_trace_mul_autoCorMatrix [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P) (C : Matrix ι ι ℝ) :
    ∫ b : EuclideanSpace ℝ ι, quadForm C b.ofLp ∂P = (C * autoCorMatrix P).trace := by
  classical
  have h := integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hP hP 1 C
  rw [Matrix.transpose_one, Matrix.one_mul, ← secondMomentMatrix_eq_crossSecondMomentMatrix_self,
    ← autoCorMatrix_def] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin b = b := by
    ext i
    simp [Matrix.toEuclideanLin]
  simp only [id_eq, h1, quadForm_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

/-- Trace-quadratic-form duality: for PSD `W` and any square-integrable distribution `Q` with
autocorrelation `W`, $\mathrm{tr}(\mathbf{W}^{1/2} \mathbf{C} \mathbf{W}^{1/2}) =
\mathbb{E}_Q[\mathbf{q}^T \mathbf{C} \mathbf{q}]$. -/
theorem trace_conjSqrt_mul_eq_integral_quadForm [Fintype ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {Q : Measure (EuclideanSpace ℝ ι)}
    (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = W) (C : Matrix ι ι ℝ) :
    let _ : DecidableEq ι := Classical.decEq ι
    (CFC.sqrt W * C * CFC.sqrt W).trace =
      ∫ q : EuclideanSpace ℝ ι, quadForm C q.ofLp ∂Q := by
  dsimp only
  classical
  rw [hW.trace_sqrt_mul_mul_sqrt C, ← hQ, integral_quadForm_eq_trace_mul_autoCorMatrix hQ_mem C]

/-- Trace form of `bayesError`: $\mathcal{E}^{\mathrm{Bayes}}_{\mathbf{B}}
(\tilde{\mathbf{x}}_\beta) = \mathrm{tr}(\mathbb{E}_D[(\tilde{\mathbf{A}}_\beta^{-1} -
\mathbf{A}^{-1})^T \mathbf{B} (\tilde{\mathbf{A}}_\beta^{-1} - \mathbf{A}^{-1})] \mathbf{R})$.
-/
theorem bayesError_eq_trace_mul_autoCorMatrix [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P) {D : Measure Ω}
    {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} {beta : ℝ}
    (hInt : ∀ i j, Integrable (fun ω ↦
      ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
        (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) i j) D) :
    bayesError P D Ahat Khat A B beta =
      (expectedMatrix D (fun ω ↦
        (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
          (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) * autoCorMatrix P).trace := by
  rw [bayesError_def]
  simp_rw [fixedRhsError_eq_quadForm_expectedMatrix hInt]
  exact integral_quadForm_eq_trace_mul_autoCorMatrix hP _

/-- Symmetric square-root trace form of `bayesError`:
$\mathcal{E}^{\mathrm{Bayes}}_{\mathbf{B}}(\tilde{\mathbf{x}}_\beta) =
\mathbb{E}_D[\mathrm{tr}(\mathbf{R}^{1/2} (\tilde{\mathbf{A}}_\beta^{-1} - \mathbf{A}^{-1})^T
\mathbf{B} (\tilde{\mathbf{A}}_\beta^{-1} - \mathbf{A}^{-1}) \mathbf{R}^{1/2})]$. -/
theorem bayesError_eq_integral_trace_conjSqrt [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P) {D : Measure Ω}
    {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} {beta : ℝ}
    (hInt : ∀ i j, Integrable (fun ω ↦
      ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
        (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) i j) D) :
    bayesError P D Ahat Khat A B beta =
      ∫ ω, (CFC.sqrt (autoCorMatrix P) *
        ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
          (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) *
        CFC.sqrt (autoCorMatrix P)).trace ∂D := by
  rw [bayesError_eq_trace_mul_autoCorMatrix hP hInt,
    ← (posSemidef_autoCorMatrix hP).trace_sqrt_mul_mul_sqrt]
  have hIntL : ∀ i j, Integrable (fun ω ↦
      (CFC.sqrt (autoCorMatrix P) *
        ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
          (augInverse (Ahat ω) (Khat ω) beta - A⁻¹))) i j) D := by
    intro i j
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun l _ ↦ (hInt l j).const_mul _
  have hIntR : ∀ i j, Integrable (fun ω ↦
      (CFC.sqrt (autoCorMatrix P) *
        ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
          (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) *
        CFC.sqrt (autoCorMatrix P)) i j) D := by
    intro i j
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun l _ ↦ (hIntL i l).mul_const _
  rw [← expectedMatrix_mul_left _ _ hInt, ← expectedMatrix_mul_right _ _ hIntL,
    expectedMatrix_trace hIntR]

end AutoCorrelation

/-! ### Operator Inner Product, Operator Norm, and Operator Mean-Squared Error -/

section OperatorInnerProduct

variable {Ω ι : Type*} [Fintype ι]

/-- Weighted operator inner product
$\langle \mathbf{X}, \mathbf{Y} \rangle_{\mathbf{B}, \mathbf{R}} =
\mathrm{tr}(\mathbf{X}^T \mathbf{B} \mathbf{Y} \mathbf{R})$ (Section 5, lines 455–458). -/
def opInner (B R X Y : Matrix ι ι ℝ) : ℝ :=
  (Xᵀ * B * Y * R).trace

/-- Definitional expansion of `opInner`. -/
theorem opInner_def (B R X Y : Matrix ι ι ℝ) :
    opInner B R X Y = (Xᵀ * B * Y * R).trace := rfl

/-- Squared weighted operator norm
$\|\mathbf{X}\|_{\mathbf{B}, \mathbf{R}}^2 = \langle \mathbf{X}, \mathbf{X} \rangle_{\mathbf{B},
\mathbf{R}} = \mathrm{tr}(\mathbf{X}^T \mathbf{B} \mathbf{X} \mathbf{R})$. -/
def opNormSq (B R X : Matrix ι ι ℝ) : ℝ :=
  opInner B R X X

/-- Definitional expansion of `opNormSq`. -/
theorem opNormSq_def (B R X : Matrix ι ι ℝ) :
    opNormSq B R X = (Xᵀ * B * X * R).trace := rfl

/-- Symmetric square-root form of `opInner`: when `R` is PSD,
$\langle \mathbf{X}, \mathbf{Y} \rangle_{\mathbf{B}, \mathbf{R}} =
\mathrm{tr}(\mathbf{R}^{1/2} \mathbf{X}^T \mathbf{B} \mathbf{Y} \mathbf{R}^{1/2})$. -/
theorem opInner_eq_trace_conjSqrt {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (B X Y : Matrix ι ι ℝ) :
    let _ : DecidableEq ι := Classical.decEq ι
    opInner B R X Y = (CFC.sqrt R * Xᵀ * B * Y * CFC.sqrt R).trace := by
  dsimp only
  classical
  rw [opInner_def, ← hR.trace_sqrt_mul_mul_sqrt (Xᵀ * B * Y)]
  simp only [Matrix.mul_assoc]

/-- Symmetry of `opInner` when `B` and `R` are Hermitian. -/
theorem opInner_comm {B R : Matrix ι ι ℝ} (hB : B.IsHermitian) (hR : R.IsHermitian)
    (X Y : Matrix ι ι ℝ) :
    opInner B R X Y = opInner B R Y X := by
  have hBt : Bᵀ = B := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
  have hRt : Rᵀ = R := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.eq
  rw [opInner_def, opInner_def, ← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hBt, hRt, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm R]
  simp only [Matrix.mul_assoc]

/-- Left/right multiplication adjoint identity for `opInner`:
$\langle \mathbf{C} \mathbf{X} \mathbf{D}, \mathbf{Y} \rangle_{\mathbf{B}, \mathbf{R}} =
\langle \mathbf{X}, \mathbf{Y} \rangle_{\mathbf{C}^T \mathbf{B}, \mathbf{R} \mathbf{D}^T}$. -/
theorem opInner_mul_left_right (B R C D X Y : Matrix ι ι ℝ) :
    opInner B R (C * X * D) Y = opInner (Cᵀ * B) (R * Dᵀ) X Y := by
  rw [opInner_def, opInner_def]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Dᵀ]
  simp only [Matrix.mul_assoc]

/-- Pullback of `opNormSq` under two-sided multiplication `X ↦ C * X * D`:
$\|\mathbf{C} \mathbf{X} \mathbf{D}\|_{\mathbf{B}, \mathbf{R}}^2 =
\|\mathbf{X}\|_{\mathbf{C}^T \mathbf{B} \mathbf{C}, \mathbf{D} \mathbf{R} \mathbf{D}^T}^2$. -/
theorem opNormSq_mul_left_right (B R C D X : Matrix ι ι ℝ) :
    opNormSq B R (C * X * D) = opNormSq (Cᵀ * B * C) (D * R * Dᵀ) X := by
  rw [opNormSq_def, opNormSq_def]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Dᵀ]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- For PSD `B` and `R`, `opNormSq B R X` equals the squared Frobenius norm
$\|\mathbf{B}^{1/2} \mathbf{X} \mathbf{R}^{1/2}\|_F^2$. -/
theorem opNormSq_eq_frobeniusNorm_sq {B R : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hR : R.PosSemidef) (X : Matrix ι ι ℝ) :
    let _ : DecidableEq ι := Classical.decEq ι
    opNormSq B R X = ‖CFC.sqrt B * X * CFC.sqrt R‖ ^ 2 := by
  dsimp only
  classical
  have hSB_t : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hSR_t : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  rw [frobeniusNorm_sq_eq_trace_transpose_mul, opNormSq_def, ← opInner_def,
    opInner_eq_trace_conjSqrt hR]
  congr 1
  simp only [Matrix.transpose_mul, hSB_t, hSR_t, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt B) (CFC.sqrt B), CFC.sqrt_mul_sqrt_self B hB.nonneg]

/-- When `B` and `R` are PSD, `opNormSq B R X` is nonnegative. -/
theorem opNormSq_nonneg {B R : Matrix ι ι ℝ} (hB : B.PosSemidef) (hR : R.PosSemidef)
    (X : Matrix ι ι ℝ) :
    0 ≤ opNormSq B R X := by
  open scoped Matrix.Norms.Frobenius in
  rw [opNormSq_eq_frobeniusNorm_sq hB hR X]
  exact sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- For `B = 1` and `R = 1`, `opNormSq 1 1 X` equals the squared Frobenius norm `‖X‖ ^ 2`. -/
@[simp]
theorem opNormSq_one_one_eq_frobeniusNorm_sq [DecidableEq ι] (X : Matrix ι ι ℝ) :
    opNormSq (1 : Matrix ι ι ℝ) 1 X = ‖X‖ ^ 2 := by
  rw [opNormSq_def, Matrix.mul_one, Matrix.mul_one, frobeniusNorm_sq_eq_trace_transpose_mul]

/-- Operator mean-squared error
$\mathcal{E}_{\mathbf{B}, \mathbf{R}}(\hat{\mathbf{X}}) =
\mathbb{E}[\|\hat{\mathbf{X}} - \mathbf{X}\|_{\mathbf{B}, \mathbf{R}}^2]$ (Section 5, eq. (5.4),
line 464). -/
def opMSE [MeasurableSpace Ω] (D : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ)
    (X B R : Matrix ι ι ℝ) : ℝ :=
  ∫ ω, opNormSq B R (Xhat ω - X) ∂D

/-- Definitional expansion of `opMSE`. -/
theorem opMSE_def [MeasurableSpace Ω] (D : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ)
    (X B R : Matrix ι ι ℝ) :
    opMSE D Xhat X B R = ∫ ω, opNormSq B R (Xhat ω - X) ∂D := rfl

/-- When `B` and `R` are PSD, `opMSE` is nonnegative. -/
theorem opMSE_nonneg [MeasurableSpace Ω] (D : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ)
    (X : Matrix ι ι ℝ) {B R : Matrix ι ι ℝ} (hB : B.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ opMSE D Xhat X B R := by
  rw [opMSE_def]
  exact integral_nonneg fun ω ↦ opNormSq_nonneg hB hR (Xhat ω - X)

open scoped Matrix.Norms.Frobenius in
/-- For `B = 1` and `R = 1`, `opMSE` equals the expected squared Frobenius error. -/
theorem opMSE_one_one_eq_integral_frobeniusNorm_sq [DecidableEq ι] [MeasurableSpace Ω]
    (D : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (X : Matrix ι ι ℝ) :
    opMSE D Xhat X 1 1 = ∫ ω, ‖Xhat ω - X‖ ^ 2 ∂D := by
  rw [opMSE_def]
  simp_rw [opNormSq_one_one_eq_frobeniusNorm_sq]

/-- Bridge between `bayesError` and `opMSE`: for square-integrable prior `P` with autocorrelation
`R = autoCorMatrix P`, `bayesError P D Ahat Khat A B beta` equals the `(B, R)`-operator MSE of
`augInverse (Ahat ω) (Khat ω) beta` around `A⁻¹`. -/
theorem bayesError_eq_opMSE [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P) {D : Measure Ω}
    {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} {beta : ℝ}
    (hInt : ∀ i j, Integrable (fun ω ↦
      ((augInverse (Ahat ω) (Khat ω) beta - A⁻¹)ᵀ * B *
        (augInverse (Ahat ω) (Khat ω) beta - A⁻¹)) i j) D) :
    bayesError P D Ahat Khat A B beta =
      opMSE D (fun ω ↦ augInverse (Ahat ω) (Khat ω) beta) A⁻¹ B (autoCorMatrix P) := by
  rw [bayesError_eq_integral_trace_conjSqrt hP hInt, opMSE_def]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [opNormSq_def, ← (posSemidef_autoCorMatrix hP).trace_sqrt_mul_mul_sqrt]

end OperatorInnerProduct

end Papers.arxiv_2010_09656
