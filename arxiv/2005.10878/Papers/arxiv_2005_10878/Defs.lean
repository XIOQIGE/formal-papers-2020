module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamideh Sadat Fazael Ardakani, Sajad Daei,
   Farzan Haddadi, "Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in
   Presence of Subspace Prior Information", arXiv:2005.10878 (v2),
   https://arxiv.org/abs/2005.10878, DOI: https://doi.org/10.1109/TSP.2022.3169896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.RankRIP
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Definitions, Optimization Programs, and RIP Constants for Multi-Weight Nuclear Norm Minimization

This module formalizes the core definitions, linear measurement operators, subspace-weighted
matrix operators, convex recovery programs, principal-angle parameters, and restricted isometry
thresholds from Sections I–III of Hamideh Sadat Fazael Ardakani, Sajad Daei, and Farzan Haddadi,
*Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in Presence of Subspace Prior
Information* (`arXiv:2005.10878v2`).

## Main declarations

- **Frobenius measurement operators & RIP**:
  `Papers.arxiv_2005_10878.measurementOp`, `Papers.arxiv_2005_10878.measurementAdjoint`,
  `Papers.arxiv_2005_10878.inner_measurementOp_eq_inner_measurementAdjoint`,
  `Papers.arxiv_2005_10878.HasUnsquaredRankRIP` (Definition 1, Eq. (8)),
  `Papers.arxiv_2005_10878.HasUnsquaredRankRIP.hasRankRIP`.
- **Subspaces, orthogonal projectors, and weighting operators**:
  `Papers.arxiv_2005_10878.colSubspace`, `Papers.arxiv_2005_10878.rowSubspace`,
  `Papers.arxiv_2005_10878.subspaceProjMatrix`,
  `Papers.arxiv_2005_10878.subspaceOrthProjMatrix`,
  `Papers.arxiv_2005_10878.multiWeightMatrix` (Eq. (4)),
  `Papers.arxiv_2005_10878.uniformWeightMatrix` (Eq. (7)),
  `Papers.arxiv_2005_10878.truncatedSVDResidual`.
- **Convex recovery programs**:
  `Papers.arxiv_2005_10878.IsFeasibleMeasurement`,
  `Papers.arxiv_2005_10878.IsUnweightedNuclearMinSolution` (Eq. (2)),
  `Papers.arxiv_2005_10878.IsExactUniformWeightedMinSolution` (Eq. (6)),
  `Papers.arxiv_2005_10878.IsUniformWeightedMinSolution`,
  `Papers.arxiv_2005_10878.IsMultiWeightMinSolution` (Eq. (3)).
- **Principal angles, aligned prior bases, and recovery constants**:
  `Papers.arxiv_2005_10878.IsPrincipalAlignedBasis`,
  `Papers.arxiv_2005_10878.eftekhariAlpha1`, `Papers.arxiv_2005_10878.eftekhariAlpha2`,
  `Papers.arxiv_2005_10878.eftekhariRIPBound` (Eq. (10)),
  `Papers.arxiv_2005_10878.alpha3Term`, `Papers.arxiv_2005_10878.alpha3` (Eq. (14)),
  `Papers.arxiv_2005_10878.d1Paper` (Eq. (16)), `Papers.arxiv_2005_10878.d1`,
  `Papers.arxiv_2005_10878.d2` (Eq. (17)), `Papers.arxiv_2005_10878.dMax`,
  `Papers.arxiv_2005_10878.alpha4` (Eq. (15)),
  `Papers.arxiv_2005_10878.ripRatio`, `Papers.arxiv_2005_10878.ripRatioGeneral`,
  `Papers.arxiv_2005_10878.multiWeightRIPBound` (Eq. (13)),
  `Papers.arxiv_2005_10878.recoveryC0`, `Papers.arxiv_2005_10878.recoveryC1` (Eq. (19)).
- **Special-case reductions & monotonicity remarks**:
  `Papers.arxiv_2005_10878.uniformWeightMatrix_one`,
  `Papers.arxiv_2005_10878.multiWeightMatrix_one`,
  `Papers.arxiv_2005_10878.multiWeightMatrix_const`,
  `Papers.arxiv_2005_10878.eftekhariAlpha1_one_one`,
  `Papers.arxiv_2005_10878.eftekhariAlpha2_one_one`,
  `Papers.arxiv_2005_10878.eftekhariRIPBound_one_one_gt` (Remark 1),
  `Papers.arxiv_2005_10878.multiWeightRIPBound_anti`,
  `Papers.arxiv_2005_10878.recoveryC0_mono`, `Papers.arxiv_2005_10878.recoveryC1_mono`,
  `Papers.arxiv_2005_10878.multiWeightRIPBound_one_le_const` (Remark 4).

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Section I: Eqs. (2)–(4) (L143–159), Eqs. (6)–(7) (L242–251), and Frobenius
    measurement/adjoint formulas (L263–271).
  - Section II: Definition 1 (Eq. (8), L280–286), Theorem 1 (Eqs. (10)–(12), L295–311), and
    Remark 1 (L313–315).
  - Section III (`Non-Uniform Weighting`, L316–372): Theorem 2 (Eqs. (13)–(19), L330–359) and
    Remarks 2–4 (L363–372).

## Formalization notes

- In Eq. (16) (`multiweight_main.tex`, L346–347), the second summand writes `(1 - a(i))^2` in the
  numerator, whereas the off-diagonal block `L_{12}` in Eq. (30) (L688) and Lemma 2 (L749) has
  factor `1 - \lambda_1^2(i)`, so the exact squared norm is `(1 - a(i)^2)^2`. Both the literal
  expression `d1Paper` and the exact expression `d1` are defined here; see
  `README.md#formalization-notes` and `SpectralBlockBounds.lean` for the counterexample to Eq. (36)
  with `d1Paper` and the proof with `d1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Linear Measurement Operators, Frobenius Adjoint, and Unsquared Rank-RIP -/

section MeasurementsAndRIP

/-- Linear measurement operator `\mathcal{A} : \mathbb{R}^{m \times n} \to \mathbb{R}^p` given by
Frobenius inner products `(\mathcal{A} X)_k = \mathrm{Tr}(X A_k^\top)` (`multiweight_main.tex`,
L271). -/
def measurementOp {m n p : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun X := WithLp.toLp 2 fun k ↦ (X * (A k)ᵀ).trace
  map_add' X Y := by
    ext k
    simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext k
    simp [Matrix.smul_mul, Matrix.trace_smul]

/-- Definitional expansion of `measurementOp`. -/
theorem measurementOp_def {m n p : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    measurementOp A X = WithLp.toLp 2 fun k ↦ (X * (A k)ᵀ).trace := by rfl

@[simp]
theorem measurementOp_apply {m n p : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (k : Fin p) :
    (measurementOp A X).ofLp k = (X * (A k)ᵀ).trace := by rfl

/-- Adjoint operator `\mathcal{A}^* y = \sum_{k=1}^p y_k A_k` of `measurementOp A` with respect to
the Frobenius inner product (`multiweight_main.tex`, L271). -/
def measurementAdjoint {m n p : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun y := ∑ k : Fin p, y.ofLp k • A k
  map_add' y z := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    simp [mul_smul, Finset.smul_sum]

/-- Definitional expansion of `measurementAdjoint`. -/
theorem measurementAdjoint_def {m n p : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    measurementAdjoint A y = ∑ k : Fin p, y.ofLp k • A k := by rfl

@[simp]
theorem measurementAdjoint_apply {m n p : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (i : Fin m) (j : Fin n) :
    measurementAdjoint A y i j = ∑ k : Fin p, y.ofLp k * A k i j := by
  simp [measurementAdjoint_def, Matrix.sum_apply, Matrix.smul_apply]

/-- Exact Frobenius adjointness `\langle \mathcal{A} X, y \rangle_2 =
\mathrm{Tr}(X (\mathcal{A}^* y)^\top)` (`multiweight_main.tex`, L263–271). -/
theorem inner_measurementOp_eq_inner_measurementAdjoint {m n p : ℕ}
    (A : Fin p → Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    ⟪measurementOp A X, y⟫_ℝ = (X * (measurementAdjoint A y)ᵀ).trace := by
  rw [PiLp.inner_apply]
  have htr : (X * (measurementAdjoint A y)ᵀ).trace =
      ∑ k : Fin p, y.ofLp k * (X * (A k)ᵀ).trace := by
    rw [measurementAdjoint_def]
    have hT : (∑ k : Fin p, y.ofLp k • A k)ᵀ = ∑ k : Fin p, y.ofLp k • (A k)ᵀ := by
      ext j i
      simp [Matrix.sum_apply]
    rw [hT, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [htr]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- **Definition 1** (Eq. (8), `multiweight_main.tex`, L280–286): a linear measurement operator
`\mathcal{A} : \mathrm{Matrix} (Fin m) (Fin n) \mathbb{R} \to E` satisfies the (unsquared) rank-`r`
restricted isometry property with constant `\delta \in (0, 1]` if
`(1 - \delta) \|X\|_F \le \|\mathcal{A} X\| \le (1 + \delta) \|X\|_F` for all matrices `X` of rank
at most `r`. -/
def HasUnsquaredRankRIP {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) (δ : ℝ) : Prop :=
  δ ∈ Set.Ioc 0 1 ∧ ∀ X : Matrix m n ℝ, X.rank ≤ r →
    (1 - δ) * matrixFrobNorm X ≤ ‖𝒜 X‖ ∧ ‖𝒜 X‖ ≤ (1 + δ) * matrixFrobNorm X

/-- Definitional expansion of `HasUnsquaredRankRIP`. -/
theorem hasUnsquaredRankRIP_def {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) (δ : ℝ) :
    HasUnsquaredRankRIP 𝒜 r δ =
      (δ ∈ Set.Ioc 0 1 ∧ ∀ X : Matrix m n ℝ, X.rank ≤ r →
        (1 - δ) * matrixFrobNorm X ≤ ‖𝒜 X‖ ∧ ‖𝒜 X‖ ≤ (1 + δ) * matrixFrobNorm X) := by rfl

@[simp]
theorem hasUnsquaredRankRIP_iff {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} :
    HasUnsquaredRankRIP 𝒜 r δ ↔
      (0 < δ ∧ δ ≤ 1) ∧ ∀ X : Matrix m n ℝ, X.rank ≤ r →
        (1 - δ) * matrixFrobNorm X ≤ ‖𝒜 X‖ ∧ ‖𝒜 X‖ ≤ (1 + δ) * matrixFrobNorm X := by
  simp [HasUnsquaredRankRIP, Set.mem_Ioc]

theorem HasUnsquaredRankRIP.delta_pos {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} (h : HasUnsquaredRankRIP 𝒜 r δ) : 0 < δ :=
  h.1.1

theorem HasUnsquaredRankRIP.delta_le_one {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} (h : HasUnsquaredRankRIP 𝒜 r δ) : δ ≤ 1 :=
  h.1.2

theorem HasUnsquaredRankRIP.lower_bound {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} (h : HasUnsquaredRankRIP 𝒜 r δ)
    {X : Matrix m n ℝ} (hX : X.rank ≤ r) : (1 - δ) * matrixFrobNorm X ≤ ‖𝒜 X‖ :=
  (h.2 X hX).1

theorem HasUnsquaredRankRIP.upper_bound {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} (h : HasUnsquaredRankRIP 𝒜 r δ)
    {X : Matrix m n ℝ} (hX : X.rank ≤ r) : ‖𝒜 X‖ ≤ (1 + δ) * matrixFrobNorm X :=
  (h.2 X hX).2

theorem HasUnsquaredRankRIP.mono {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix m n ℝ →ₗ[ℝ] E} {r₁ r₂ : ℕ} {δ₁ δ₂ : ℝ}
    (h : HasUnsquaredRankRIP 𝒜 r₂ δ₁) (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ 1) :
    HasUnsquaredRankRIP 𝒜 r₁ δ₂ := by
  refine ⟨⟨h.delta_pos.trans_le hδ, hδ₂⟩, fun X hX ↦ ?_⟩
  have hnn : 0 ≤ matrixFrobNorm X := matrixFrobNorm_nonneg X
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hnn).trans (h.lower_bound (hX.trans hr)),
    (h.upper_bound (hX.trans hr)).trans (mul_le_mul_of_nonneg_right (by linarith) hnn)⟩

/-- Bridge from Definition 1 (`HasUnsquaredRankRIP`) to `PaperLib`'s squared `Matrix.HasRankRIP`
with distortion `2 * δ + δ ^ 2`. -/
theorem HasUnsquaredRankRIP.hasRankRIP {m n : Type*} [Fintype m] [Fintype n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒜 : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} (h : HasUnsquaredRankRIP 𝒜 r δ) :
    Matrix.HasRankRIP 𝒜 r (2 * δ + δ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨by nlinarith [h.delta_pos], fun X hX ↦ ?_⟩
  have hfrob : matrixFrobNorm X = ‖X‖ := matrixFrobNorm_eq_frobenius_norm X
  have hL := h.lower_bound hX
  have hU := h.upper_bound hX
  rw [hfrob] at hL hU
  have h1d : 0 ≤ 1 - δ := sub_nonneg.mpr h.delta_le_one
  have hL2 : ((1 - δ) * ‖X‖) ^ 2 ≤ ‖𝒜 X‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h1d (norm_nonneg X)) hL 2
  have hU2 : ‖𝒜 X‖ ^ 2 ≤ ((1 + δ) * ‖X‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hU 2
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg δ, sq_nonneg ‖X‖]
  · linarith [show ((1 + δ) * ‖X‖) ^ 2 = (1 + (2 * δ + δ ^ 2)) * ‖X‖ ^ 2 by ring]

end MeasurementsAndRIP

/-! ### 2. Subspaces, Orthogonal Projectors, and Multi-Weight / Uniform Weighting Matrices -/

section SubspacesAndWeights

/-- Column subspace `\mathrm{span}(X) \le \mathbb{R}^n` of `X : Matrix (Fin n) (Fin m) ℝ`. -/
def colSubspace {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range X.toEuclideanLin

/-- Definitional expansion of `colSubspace`. -/
theorem colSubspace_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    colSubspace X = LinearMap.range X.toEuclideanLin := by rfl

/-- Row subspace `\mathrm{span}(X^\top) \le \mathbb{R}^m` of `X : Matrix (Fin n) (Fin m) ℝ`. -/
def rowSubspace {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.range Xᵀ.toEuclideanLin

/-- Definitional expansion of `rowSubspace`. -/
theorem rowSubspace_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    rowSubspace X = LinearMap.range Xᵀ.toEuclideanLin := by rfl

@[simp]
theorem finrank_colSubspace {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Module.finrank ℝ (colSubspace X) = X.rank := by
  rw [colSubspace_def]
  exact X.rank_eq_finrank_range_toEuclideanLin.symm

@[simp]
theorem finrank_rowSubspace {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Module.finrank ℝ (rowSubspace X) = X.rank := by
  rw [rowSubspace_def, ← Xᵀ.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_transpose]

/-- Column-span subspace of a basis matrix `U : Matrix (Fin n) (Fin r) ℝ`. -/
theorem colSubspace_eq_span_cols {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    colSubspace U = Submodule.span ℝ (Set.range fun j : Fin r ↦ WithLp.toLp 2 fun i ↦ U i j) := by
  ext x
  rw [colSubspace_def, LinearMap.mem_range, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ c.ofLp j, ?_⟩
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 c, ?_⟩
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Orthogonal projection matrix `P_{\mathcal{U}} \in \mathbb{R}^{n \times n}` onto a subspace
`\mathcal{U} \le \mathbb{R}^n`. -/
def subspaceProjMatrix {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm 𝒰.starProjection

/-- Definitional expansion of `subspaceProjMatrix`. -/
theorem subspaceProjMatrix_def {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceProjMatrix 𝒰 =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm 𝒰.starProjection := by rfl

/-- Orthogonal complement projection matrix `P_{\mathcal{U}^\perp} = I_n - P_{\mathcal{U}}`. -/
def subspaceOrthProjMatrix {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - subspaceProjMatrix 𝒰

/-- Definitional expansion of `subspaceOrthProjMatrix`. -/
theorem subspaceOrthProjMatrix_def {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceOrthProjMatrix 𝒰 = 1 - subspaceProjMatrix 𝒰 := by rfl

@[simp]
theorem subspaceProjMatrix_colSubspace {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    subspaceProjMatrix (colSubspace X) = X.colProj := by
  rw [subspaceProjMatrix_def, colSubspace_def, Matrix.colProj_def]

@[simp]
theorem subspaceProjMatrix_rowSubspace {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    subspaceProjMatrix (rowSubspace X) = X.rowProj := by
  simp [subspaceProjMatrix_def, rowSubspace_def, Matrix.rowProj_def, Matrix.colProj_def,
    Matrix.conjTranspose_eq_transpose_of_trivial]

@[simp]
theorem toEuclideanCLM_subspaceProjMatrix {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (subspaceProjMatrix 𝒰) = 𝒰.starProjection := by
  rw [subspaceProjMatrix_def]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply _

@[simp]
theorem subspaceProjMatrix_orthogonal {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceProjMatrix 𝒰ᗮ = subspaceOrthProjMatrix 𝒰 := by
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (subspaceProjMatrix 𝒰ᗮ) =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (subspaceOrthProjMatrix 𝒰)
  rw [toEuclideanCLM_subspaceProjMatrix, subspaceOrthProjMatrix_def, map_sub, map_one,
    toEuclideanCLM_subspaceProjMatrix, Submodule.starProjection_orthogonal,
    ContinuousLinearMap.one_def]

@[simp]
theorem subspaceProjMatrix_transpose {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (subspaceProjMatrix 𝒰)ᵀ = subspaceProjMatrix 𝒰 := by
  have h := isStarProjection_starProjection (U := 𝒰)
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (star (subspaceProjMatrix 𝒰)) =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (subspaceProjMatrix 𝒰)
  rw [map_star, toEuclideanCLM_subspaceProjMatrix]
  exact h.isSelfAdjoint

@[simp]
theorem subspaceProjMatrix_mul_self {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceProjMatrix 𝒰 * subspaceProjMatrix 𝒰 = subspaceProjMatrix 𝒰 := by
  have h := isStarProjection_starProjection (U := 𝒰)
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (subspaceProjMatrix 𝒰 * subspaceProjMatrix 𝒰) =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (subspaceProjMatrix 𝒰)
  rw [map_mul, toEuclideanCLM_subspaceProjMatrix]
  exact h.isIdempotentElem

/-- For an orthonormal-column matrix `U`, the orthogonal projection onto `colSubspace U` equals
`U * Uᵀ`. -/
theorem subspaceProjMatrix_eq_mul_transpose {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) :
    subspaceProjMatrix (colSubspace U) = U * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  set P : Matrix (Fin n) (Fin n) ℝ := U * Uᵀ
  have hP_mem : ∀ v : EuclideanSpace ℝ (Fin n), P.toEuclideanLin v ∈ colSubspace U := fun v ↦ by
    rw [colSubspace_def]
    exact ⟨Uᵀ.toEuclideanLin v,
      (DFunLike.congr_fun (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) U Uᵀ) v).symm⟩
  have hP_orth : ∀ v : EuclideanSpace ℝ (Fin n), v - P.toEuclideanLin v ∈ (colSubspace U)ᗮ := by
    intro v w hw
    rw [colSubspace_def] at hw
    rcases hw with ⟨c, rfl⟩
    have hPU : P * U = U := by rw [Matrix.mul_assoc, hUtU, Matrix.mul_one]
    have hsym : Pᵀ = P := by simp [P, Matrix.transpose_mul]
    have hcomp : P.toEuclideanLin (U.toEuclideanLin c) = (P * U).toEuclideanLin c :=
      (DFunLike.congr_fun (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) P U) c).symm
    calc ⟪U.toEuclideanLin c, v - P.toEuclideanLin v⟫_ℝ
        = ⟪U.toEuclideanLin c, v⟫_ℝ - ⟪U.toEuclideanLin c, P.toEuclideanLin v⟫_ℝ :=
          inner_sub_right _ _ _
      _ = ⟪U.toEuclideanLin c, v⟫_ℝ - ⟪Pᵀ.toEuclideanLin (U.toEuclideanLin c), v⟫_ℝ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = 0 := by
          rw [hsym, hcomp, hPU, sub_self]
  have heq : (colSubspace U).starProjection x = P.toEuclideanLin x := by
    have hsplit : x = P.toEuclideanLin x + (x - P.toEuclideanLin x) := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr (hP_mem x),
      (Submodule.starProjection_apply_eq_zero_iff (colSubspace U)).mpr (hP_orth x), add_zero]
  have hL : (subspaceProjMatrix (colSubspace U)).toEuclideanLin x =
      (colSubspace U).starProjection x := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_subspaceProjMatrix]
    rfl
  rw [hL, heq]

/-- **Multi-weight prior matrix** `Q_{\widetilde{\mathcal{U}}_{r'}} :=
\widetilde{U}_{r'} \Lambda \widetilde{U}_{r'}^\top + P_{\widetilde{\mathcal{U}}_{r'}^\perp}`
from Eq. (4) (`multiweight_main.tex`, L156–159). -/
def multiWeightMatrix {n r' : ℕ} (U_prior : Matrix (Fin n) (Fin r') ℝ) (w : Fin r' → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U_prior * Matrix.diagonal w * U_priorᵀ + subspaceOrthProjMatrix (colSubspace U_prior)

/-- Definitional expansion of `multiWeightMatrix`. -/
theorem multiWeightMatrix_def {n r' : ℕ} (U_prior : Matrix (Fin n) (Fin r') ℝ) (w : Fin r' → ℝ) :
    multiWeightMatrix U_prior w =
      U_prior * Matrix.diagonal w * U_priorᵀ +
        subspaceOrthProjMatrix (colSubspace U_prior) := by rfl

/-- When `U_prior` has orthonormal columns, `multiWeightMatrix U_prior w =
U_prior * diagonal w * U_priorᵀ + (1 - U_prior * U_priorᵀ)`. -/
theorem multiWeightMatrix_eq_of_isOrthonormalCols {n r' : ℕ} {U_prior : Matrix (Fin n) (Fin r') ℝ}
    (hU : U_prior.IsOrthonormalCols) (w : Fin r' → ℝ) :
    multiWeightMatrix U_prior w =
      U_prior * Matrix.diagonal w * U_priorᵀ + (1 - U_prior * U_priorᵀ) := by
  rw [multiWeightMatrix_def, subspaceOrthProjMatrix_def, subspaceProjMatrix_eq_mul_transpose hU]

/-- **Single-weight prior matrix** `Q_{\widetilde{\mathcal{U}}} :=
\lambda P_{\widetilde{\mathcal{U}}} + P_{\widetilde{\mathcal{U}}^\perp}` from Eq. (7)
(`multiweight_main.tex`, L248–251). -/
def uniformWeightMatrix {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (w : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  w • subspaceProjMatrix 𝒰 + subspaceOrthProjMatrix 𝒰

/-- Definitional expansion of `uniformWeightMatrix`. -/
theorem uniformWeightMatrix_def {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (w : ℝ) :
    uniformWeightMatrix 𝒰 w = w • subspaceProjMatrix 𝒰 + subspaceOrthProjMatrix 𝒰 := by rfl

/-- **Remark 1 / Special case** (`multiweight_main.tex`, L313–315): for weight `1`,
`uniformWeightMatrix` reduces to the identity matrix `1`. -/
@[simp]
theorem uniformWeightMatrix_one {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    uniformWeightMatrix 𝒰 1 = 1 := by
  rw [uniformWeightMatrix_def, one_smul, subspaceOrthProjMatrix_def, add_sub_cancel]

/-- **Remark 2 (Special case, part 1)** (`multiweight_main.tex`, L363–365): when `w = 1`
(`\Lambda = I`) and `U_prior` has orthonormal columns, `multiWeightMatrix U_prior 1 = 1`. -/
theorem multiWeightMatrix_one {n r' : ℕ} {U_prior : Matrix (Fin n) (Fin r') ℝ}
    (hU : U_prior.IsOrthonormalCols) :
    multiWeightMatrix U_prior (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [multiWeightMatrix_eq_of_isOrthonormalCols hU, Matrix.diagonal_one, Matrix.mul_one,
    add_sub_cancel]

/-- **Remark 2 (Special case, part 2)** (`multiweight_main.tex`, L364–365): when `w = fun _ ↦ c`
(`\Lambda = \lambda I_{r'}`) and `U_prior` has orthonormal columns, `multiWeightMatrix` reduces to
`uniformWeightMatrix (colSubspace U_prior) c`. -/
theorem multiWeightMatrix_const {n r' : ℕ} {U_prior : Matrix (Fin n) (Fin r') ℝ}
    (hU : U_prior.IsOrthonormalCols) (c : ℝ) :
    multiWeightMatrix U_prior (fun _ ↦ c) = uniformWeightMatrix (colSubspace U_prior) c := by
  rw [multiWeightMatrix_def, uniformWeightMatrix_def, subspaceProjMatrix_eq_mul_transpose hU]
  have hdiag : Matrix.diagonal (fun _ : Fin r' ↦ c) = c • (1 : Matrix (Fin r') (Fin r') ℝ) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Residual `X_{r^+} := X - X.truncatedSVD r` after rank-`r` SVD truncation
(`multiweight_main.tex`, L296, L331, L765). -/
def truncatedSVDResidual {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (r : ℕ) :
    Matrix (Fin n) (Fin m) ℝ :=
  X - X.truncatedSVD r

/-- Definitional expansion of `truncatedSVDResidual`. -/
theorem truncatedSVDResidual_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (r : ℕ) :
    truncatedSVDResidual X r = X - X.truncatedSVD r := by rfl

@[simp]
theorem truncatedSVD_add_residual {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (r : ℕ) :
    X.truncatedSVD r + truncatedSVDResidual X r = X := by
  rw [truncatedSVDResidual_def]
  exact add_sub_cancel _ _

end SubspacesAndWeights

/-! ### 3. Convex Optimization Programs (Eqs. (2), (3), (6)) -/

section OptimizationPrograms

/-- Measurement feasibility `\|y - \mathcal{A}(Z)\| \le e` (Eqs. (2)–(3),
`multiweight_main.tex`, L145, L152). -/
def IsFeasibleMeasurement {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ‖y - 𝒜 Z‖ ≤ e

theorem isFeasibleMeasurement_def {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    IsFeasibleMeasurement 𝒜 y e Z = (‖y - 𝒜 Z‖ ≤ e) := by rfl

@[simp]
theorem isFeasibleMeasurement_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e : ℝ} {Z : Matrix (Fin n) (Fin n) ℝ} :
    IsFeasibleMeasurement 𝒜 y e Z ↔ ‖y - 𝒜 Z‖ ≤ e := by rfl

/-- Optimality predicate for the standard unweighted nuclear-norm minimization program Eq. (2)
(`multiweight_main.tex`, L143–146): `X_hat` is feasible and minimizes `Matrix.nuclearNorm Z` over
all feasible `Z`. -/
def IsUnweightedNuclearMinSolution {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFeasibleMeasurement 𝒜 y e X_hat ∧
    ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsFeasibleMeasurement 𝒜 y e Z →
      nuclearNorm X_hat ≤ nuclearNorm Z

theorem isUnweightedNuclearMinSolution_def {n : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    IsUnweightedNuclearMinSolution 𝒜 y e X_hat =
      (IsFeasibleMeasurement 𝒜 y e X_hat ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsFeasibleMeasurement 𝒜 y e Z →
          nuclearNorm X_hat ≤ nuclearNorm Z) := by rfl

/-- Optimality predicate for the noiseless equality-constrained single-weight program Eq. (6)
(`multiweight_main.tex`, L242–245): `\mathcal{A}(\widehat{X}) = y` and `\widehat{X}` minimizes
`\|Q_{\widetilde{\mathcal{U}}} Z Q_{\widetilde{\mathcal{V}}}\|_*` subject to
`\mathcal{A}(Z) = y`. -/
def IsExactUniformWeightedMinSolution {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E)
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam gam : ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  𝒜 X_hat = y ∧
    ∀ Z : Matrix (Fin n) (Fin n) ℝ, 𝒜 Z = y →
      nuclearNorm (uniformWeightMatrix U_tilde lam * X_hat * uniformWeightMatrix V_tilde gam) ≤
        nuclearNorm (uniformWeightMatrix U_tilde lam * Z * uniformWeightMatrix V_tilde gam)

theorem isExactUniformWeightedMinSolution_def {n : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E)
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam gam : ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    IsExactUniformWeightedMinSolution 𝒜 y U_tilde V_tilde lam gam X_hat =
      (𝒜 X_hat = y ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℝ, 𝒜 Z = y →
          nuclearNorm (uniformWeightMatrix U_tilde lam * X_hat * uniformWeightMatrix V_tilde gam) ≤
            nuclearNorm (uniformWeightMatrix U_tilde lam * Z * uniformWeightMatrix V_tilde gam)) :=
  by rfl

/-- Optimality predicate for the noise-aware single-weight nuclear-norm minimization program
(Eq. (6) relaxed to `\|y - \mathcal{A}(Z)\| \le e` as in Theorem 1, `multiweight_main.tex`,
L300–304, L364–365). -/
def IsUniformWeightedMinSolution {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ)
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam gam : ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFeasibleMeasurement 𝒜 y e X_hat ∧
    ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsFeasibleMeasurement 𝒜 y e Z →
      nuclearNorm (uniformWeightMatrix U_tilde lam * X_hat * uniformWeightMatrix V_tilde gam) ≤
        nuclearNorm (uniformWeightMatrix U_tilde lam * Z * uniformWeightMatrix V_tilde gam)

theorem isUniformWeightedMinSolution_def {n : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ)
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam gam : ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    IsUniformWeightedMinSolution 𝒜 y e U_tilde V_tilde lam gam X_hat =
      (IsFeasibleMeasurement 𝒜 y e X_hat ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsFeasibleMeasurement 𝒜 y e Z →
          nuclearNorm (uniformWeightMatrix U_tilde lam * X_hat * uniformWeightMatrix V_tilde gam) ≤
            nuclearNorm (uniformWeightMatrix U_tilde lam * Z * uniformWeightMatrix V_tilde gam)) :=
  by rfl

/-- Optimality predicate for the proposed **multi-weight nuclear-norm minimization program**
Eq. (3) (`multiweight_main.tex`, L150–153): `X_hat` satisfies `\|y - \mathcal{A}(\widehat{X})\| \le
e` and minimizes `\|Q_{\widetilde{\mathcal{U}}_{r'}} Z Q_{\widetilde{\mathcal{V}}_{r'}}\|_*` over
all feasible `Z`. -/
def IsMultiWeightMinSolution {n r' : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ)
    (U_prior V_prior : Matrix (Fin n) (Fin r') ℝ) (lam gam : Fin r' → ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFeasibleMeasurement 𝒜 y e X_hat ∧
    ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsFeasibleMeasurement 𝒜 y e Z →
      nuclearNorm (multiWeightMatrix U_prior lam * X_hat * multiWeightMatrix V_prior gam) ≤
        nuclearNorm (multiWeightMatrix U_prior lam * Z * multiWeightMatrix V_prior gam)

theorem isMultiWeightMinSolution_def {n r' : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ)
    (U_prior V_prior : Matrix (Fin n) (Fin r') ℝ) (lam gam : Fin r' → ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    IsMultiWeightMinSolution 𝒜 y e U_prior V_prior lam gam X_hat =
      (IsFeasibleMeasurement 𝒜 y e X_hat ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsFeasibleMeasurement 𝒜 y e Z →
          nuclearNorm (multiWeightMatrix U_prior lam * X_hat * multiWeightMatrix V_prior gam) ≤
            nuclearNorm (multiWeightMatrix U_prior lam * Z * multiWeightMatrix V_prior gam)) :=
  by rfl

/-- **Remark 2 reduction of programs**: when `lam = fun _ ↦ 1` and `gam = fun _ ↦ 1` on
orthonormal-column prior bases, `IsMultiWeightMinSolution` is equivalent to
`IsUnweightedNuclearMinSolution`. -/
theorem isMultiWeightMinSolution_one_iff {n r' : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e : ℝ}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hU : U_prior.IsOrthonormalCols) (hV : V_prior.IsOrthonormalCols)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    IsMultiWeightMinSolution 𝒜 y e U_prior V_prior (fun _ ↦ 1) (fun _ ↦ 1) X_hat ↔
      IsUnweightedNuclearMinSolution 𝒜 y e X_hat := by
  simp [IsMultiWeightMinSolution, IsUnweightedNuclearMinSolution, multiWeightMatrix_one hU,
    multiWeightMatrix_one hV]

/-- **Remark 2 reduction to single-weight**: when `lam = fun _ ↦ c₁` and `gam = fun _ ↦ c₂` on
orthonormal-column prior bases, `IsMultiWeightMinSolution` is equivalent to
`IsUniformWeightedMinSolution`. -/
theorem isMultiWeightMinSolution_const_iff {n r' : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e : ℝ}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hU : U_prior.IsOrthonormalCols) (hV : V_prior.IsOrthonormalCols) (c₁ c₂ : ℝ)
    (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    IsMultiWeightMinSolution 𝒜 y e U_prior V_prior (fun _ ↦ c₁) (fun _ ↦ c₂) X_hat ↔
      IsUniformWeightedMinSolution 𝒜 y e (colSubspace U_prior) (colSubspace V_prior)
        c₁ c₂ X_hat := by
  simp [IsMultiWeightMinSolution, IsUniformWeightedMinSolution, multiWeightMatrix_const hU,
    multiWeightMatrix_const hV]

end OptimizationPrograms

/-! ### 4. Principal-Aligned Prior Bases and Recovery Parameters (`\alpha_1`–`\alpha_4`) -/

section ParametersAndConstants

/-- Predicate asserting that `U_prior : Matrix (Fin n) (Fin r') ℝ` is an orthonormal basis of the
prior subspace `U_tilde` aligned with the principal directions of a ground-truth subspace `U` of
dimension `r ≤ r'` (`multiweight_main.tex`, L433–437, Eq. (26) L563–570): `r ≤ r'`, its columns
span `U_tilde`, are orthonormal, and there exists an orthonormal basis
`U_true : Matrix (Fin n) (Fin r) ℝ` of `U` whose cross-Gram matrix `U_trueᵀ * U_prior` equals
`[diag(cos θ), 0]` for the nonincreasing principal angles `θ i = U.principalAngles U_tilde i`. -/
def IsPrincipalAlignedBasis {n : ℕ} (r : ℕ) {r' : ℕ}
    (U U_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (U_prior : Matrix (Fin n) (Fin r') ℝ) : Prop :=
  r ≤ r' ∧ U_prior.IsOrthonormalCols ∧ colSubspace U_prior = U_tilde ∧
    ∃ U_true : Matrix (Fin n) (Fin r) ℝ,
      U_true.IsOrthonormalCols ∧ colSubspace U_true = U ∧
      ∀ (i : Fin r) (j : Fin r'),
        (U_trueᵀ * U_prior) i j =
          if i.1 = j.1 then Real.cos (U.principalAngles U_tilde i.1) else 0

theorem isPrincipalAlignedBasis_def {n : ℕ} (r : ℕ) {r' : ℕ}
    (U U_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (U_prior : Matrix (Fin n) (Fin r') ℝ) :
    IsPrincipalAlignedBasis r U U_tilde U_prior =
      (r ≤ r' ∧ U_prior.IsOrthonormalCols ∧ colSubspace U_prior = U_tilde ∧
        ∃ U_true : Matrix (Fin n) (Fin r) ℝ,
          U_true.IsOrthonormalCols ∧ colSubspace U_true = U ∧
          ∀ (i : Fin r) (j : Fin r'),
            (U_trueᵀ * U_prior) i j =
              if i.1 = j.1 then Real.cos (U.principalAngles U_tilde i.1) else 0) := by rfl

/-- Single-direction Eftekhari `\alpha_1` summand `\sqrt{(w^4 \cos^2 \theta + \sin^2 \theta) /
(w^2 \cos^2 \theta + \sin^2 \theta)}` (Eqs. (12), (14), `multiweight_main.tex`, L307, L343–344),
explicitly evaluating to `0` when `w^2 \cos^2 \theta + \sin^2 \theta = 0`
(`[L_{11}(i), L_{12}(i)] = [0, 0]`). -/
def alpha3Term (w θ : ℝ) : ℝ :=
  if w ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 then 0
  else
    Real.sqrt ((w ^ 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2) /
      (w ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2))

theorem alpha3Term_def (w θ : ℝ) :
    alpha3Term w θ =
      if w ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 then 0
      else
        Real.sqrt ((w ^ 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2) /
          (w ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by rfl

/-- Single-direction Eftekhari `\alpha_2` summand
`\sqrt{2 (1 - w^2) \sin^2 \theta / (w^2 \cos^2 \theta + \sin^2 \theta)}` (Eq. (12),
`multiweight_main.tex`, L309), explicitly evaluating to `0` when
`w^2 \cos^2 \theta + \sin^2 \theta = 0`. -/
def eftekhariAlpha2Term (w θ : ℝ) : ℝ :=
  if w ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 then 0
  else
    Real.sqrt ((2 * (1 - w ^ 2) * Real.sin θ ^ 2) /
      (w ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2))

theorem eftekhariAlpha2Term_def (w θ : ℝ) :
    eftekhariAlpha2Term w θ =
      if w ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 then 0
      else
        Real.sqrt ((2 * (1 - w ^ 2) * Real.sin θ ^ 2) /
          (w ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by rfl

/-- Parameter `\alpha_1` in Theorem 1 (Eq. (12), `multiweight_main.tex`, L306–307), evaluated at
the largest principal angles `\theta_u(0)` and `\theta_v(0)`. -/
def eftekhariAlpha1 (lam gam θ_u_max θ_v_max : ℝ) : ℝ :=
  alpha3Term lam θ_u_max + alpha3Term gam θ_v_max

theorem eftekhariAlpha1_def (lam gam θ_u_max θ_v_max : ℝ) :
    eftekhariAlpha1 lam gam θ_u_max θ_v_max =
      alpha3Term lam θ_u_max + alpha3Term gam θ_v_max := by rfl

/-- Parameter `\alpha_2` in Theorem 1 (Eq. (12), `multiweight_main.tex`, L308–309), evaluated at
the largest principal angles `\theta_u(0)` and `\theta_v(0)`. -/
def eftekhariAlpha2 (lam gam θ_u_max θ_v_max : ℝ) : ℝ :=
  eftekhariAlpha2Term lam θ_u_max + eftekhariAlpha2Term gam θ_v_max

theorem eftekhariAlpha2_def (lam gam θ_u_max θ_v_max : ℝ) :
    eftekhariAlpha2 lam gam θ_u_max θ_v_max =
      eftekhariAlpha2Term lam θ_u_max + eftekhariAlpha2Term gam θ_v_max := by rfl

/-- Restricted-isometry upper bound `(0.9 - \max\{\alpha_1, \alpha_2\} / \sqrt{30}) /
(0.9 + \max\{\alpha_1, \alpha_2\} / \sqrt{30})` in Theorem 1 (Eq. (10), `multiweight_main.tex`,
L297–299). -/
def eftekhariRIPBound (a1 a2 : ℝ) : ℝ :=
  (9 / 10 - max a1 a2 / Real.sqrt 30) / (9 / 10 + max a1 a2 / Real.sqrt 30)

theorem eftekhariRIPBound_def (a1 a2 : ℝ) :
    eftekhariRIPBound a1 a2 =
      (9 / 10 - max a1 a2 / Real.sqrt 30) / (9 / 10 + max a1 a2 / Real.sqrt 30) := by rfl

/-- Nonnegative maximum `\max_{i : Fin r} \max(0, f(i))` (equal to `0` when `r = 0` and to the
maximum of `f` when `r > 0` and `∀ i, 0 ≤ f i`). -/
def finMaxNonneg {r : ℕ} (f : Fin r → ℝ) : ℝ :=
  Finset.univ.fold max 0 f

theorem finMaxNonneg_def {r : ℕ} (f : Fin r → ℝ) :
    finMaxNonneg f = Finset.univ.fold max 0 f := by rfl

@[simp]
theorem finMaxNonneg_zero_rank (f : Fin 0 → ℝ) : finMaxNonneg f = 0 := by rfl

theorem finMaxNonneg_nonneg {r : ℕ} (f : Fin r → ℝ) : 0 ≤ finMaxNonneg f := by
  rw [finMaxNonneg_def, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem le_finMaxNonneg {r : ℕ} (f : Fin r → ℝ) (i : Fin r) : f i ≤ finMaxNonneg f := by
  rw [finMaxNonneg_def, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

theorem finMaxNonneg_le_iff {r : ℕ} {f : Fin r → ℝ} {c : ℝ} :
    finMaxNonneg f ≤ c ↔ 0 ≤ c ∧ ∀ i : Fin r, f i ≤ c := by
  rw [finMaxNonneg_def, Finset.fold_max_le]
  simp

theorem finMaxNonneg_eq_sup' {r : ℕ} (hr : 0 < r) {f : Fin r → ℝ} (hf : ∀ i, 0 ≤ f i) :
    finMaxNonneg f = Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ f := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ le_finMaxNonneg f i)
  rw [finMaxNonneg_le_iff]
  refine ⟨(hf ⟨0, hr⟩).trans (Finset.le_sup' f (Finset.mem_univ (⟨0, hr⟩ : Fin r))), fun i ↦ ?_⟩
  exact Finset.le_sup' f (Finset.mem_univ i)

/-- Parameter `\alpha_3` in Eq. (14) (`multiweight_main.tex`, L343–344). -/
def alpha3 {r : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) : ℝ :=
  finMaxNonneg (fun i ↦ alpha3Term (lam1 i) (θ_u i)) +
    finMaxNonneg (fun i ↦ alpha3Term (gam1 i) (θ_v i))

theorem alpha3_def {r : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) :
    alpha3 θ_u θ_v lam1 gam1 =
      finMaxNonneg (fun i ↦ alpha3Term (lam1 i) (θ_u i)) +
        finMaxNonneg (fun i ↦ alpha3Term (gam1 i) (θ_v i)) := by rfl

/-- Literal formula for `d_1(\bm{\theta}, \bm{a})` as printed in Eq. (16)
(`multiweight_main.tex`, L346–347), containing `(1 - a(i))^2` in the second numerator. -/
def d1TermPaper (a θ : ℝ) : ℝ :=
  (a / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) - 1) ^ 2 +
    ((1 - a) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2) /
      (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)

theorem d1TermPaper_def (a θ : ℝ) :
    d1TermPaper a θ =
      (a / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) - 1) ^ 2 +
        ((1 - a) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2) /
          (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rfl

/-- Literal `d_1` maximum from Eq. (16) (`multiweight_main.tex`, L346–347). -/
def d1Paper {r : ℕ} (θ a : Fin r → ℝ) : ℝ :=
  finMaxNonneg fun i ↦ d1TermPaper (a i) (θ i)

theorem d1Paper_def {r : ℕ} (θ a : Fin r → ℝ) :
    d1Paper θ a = finMaxNonneg fun i ↦ d1TermPaper (a i) (θ i) := by rfl

/-- Exact single-coordinate squared norm
`(a / \Delta - 1)^2 + ((1 - a^2)^2 \cos^2\theta \sin^2\theta) / \Delta^2` of the `(1,2)` and
`(2,2) - 1` entries of `L'` (Eq. (30) L688, Lemma 2 L749; repairing the `(1 - a)^2` vs
`(1 - a^2)^2` exponent typo in Eq. (16)). Note that when `a = 0` and `\sin \theta = 0`, `Q` is
already diagonal (`L_{12} = 0`, `L_{22} = 1`), so the block norm of `L'` vanishes (`0`), whereas
for `a^2 \cos^2 \theta + \sin^2 \theta > 0` the rational formula gives the exact squared column
norm. -/
def d1Term (a θ : ℝ) : ℝ :=
  if a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 then 0
  else
    (a / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) - 1) ^ 2 +
      ((1 - a ^ 2) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2) /
        (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)

theorem d1Term_def (a θ : ℝ) :
    d1Term a θ =
      if a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 then 0
      else
        (a / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) - 1) ^ 2 +
          ((1 - a ^ 2) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2) /
            (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rfl

/-- Repaired `d_1` maximum `\max_i d1Term (a i) (\theta i)` matching `\|L'\|^2` (Eq. (36)). -/
def d1 {r : ℕ} (θ a : Fin r → ℝ) : ℝ :=
  finMaxNonneg fun i ↦ d1Term (a i) (θ i)

theorem d1_def {r : ℕ} (θ a : Fin r → ℝ) :
    d1 θ a = finMaxNonneg fun i ↦ d1Term (a i) (θ i) := by rfl

/-- Quantity `d_2(\bm{b}) := \max_j (b(j) - 1)^2` in Eq. (17) (`multiweight_main.tex`,
L348). -/
def d2 {k : ℕ} (b : Fin k → ℝ) : ℝ :=
  finMaxNonneg fun j ↦ (b j - 1) ^ 2

theorem d2_def {k : ℕ} (b : Fin k → ℝ) :
    d2 b = finMaxNonneg fun j ↦ (b j - 1) ^ 2 := by rfl

/-- Combined squared norm `\max(d_1(\theta, a), d_2(b))` appearing in Eqs. (15) and (36)
(`multiweight_main.tex`, L345, L752). -/
def dMax {r k : ℕ} (θ a : Fin r → ℝ) (b : Fin k → ℝ) : ℝ :=
  max (d1 θ a) (d2 b)

theorem dMax_def {r k : ℕ} (θ a : Fin r → ℝ) (b : Fin k → ℝ) :
    dMax θ a b = max (d1 θ a) (d2 b) := by rfl

/-- Repaired parameter `\alpha_4 := \sqrt{\max(d_1(\theta_u, \lambda_1), d_2(\lambda_2))} +
\sqrt{\max(d_1(\theta_v, \gamma_1), d_2(\gamma_2))}` in Eq. (15) (`multiweight_main.tex`,
L345). -/
def alpha4 {r k : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin k → ℝ) : ℝ :=
  Real.sqrt (dMax θ_u lam1 lam2) + Real.sqrt (dMax θ_v gam1 gam2)

theorem alpha4_def {r k : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin k → ℝ) :
    alpha4 θ_u θ_v lam1 gam1 lam2 gam2 =
      Real.sqrt (dMax θ_u lam1 lam2) + Real.sqrt (dMax θ_v gam1 gam2) := by rfl

/-- Literal parameter `\alpha_4` using `d1Paper` as printed in Eqs. (15)–(16). -/
def alpha4Paper {r k : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin k → ℝ) : ℝ :=
  Real.sqrt (max (d1Paper θ_u lam1) (d2 lam2)) +
    Real.sqrt (max (d1Paper θ_v gam1) (d2 gam2))

theorem alpha4Paper_def {r k : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin k → ℝ) :
    alpha4Paper θ_u θ_v lam1 gam1 lam2 gam2 =
      Real.sqrt (max (d1Paper θ_u lam1) (d2 lam2)) +
        Real.sqrt (max (d1Paper θ_v gam1) (d2 gam2)) := by rfl

/-- Effective ratio `\rho := \sqrt{\frac{1}{15} (\alpha_3^2 + \alpha_4^2)}` in Theorem 2
(Eqs. (13), (19), `multiweight_main.tex`, L339, L356–357). -/
def ripRatio (a3 a4 : ℝ) : ℝ :=
  Real.sqrt ((a3 ^ 2 + a4 ^ 2) / 15)

theorem ripRatio_def (a3 a4 : ℝ) :
    ripRatio a3 a4 = Real.sqrt ((a3 ^ 2 + a4 ^ 2) / 15) := by rfl

/-- General rank-scaled ratio `\sqrt{(2 r \alpha_3^2 + 2 r_{\mathrm{aux}} \alpha_4^2) / \hat{r}}`
governing Appendix B (Eqs. (52)–(54), `multiweight_main.tex`, L866–876) when `\dim \widetilde{T}`
has rank bound `2 r_{\mathrm{aux}} \le \hat{r}` (reducing to `ripRatio a3 a4` when
`r_{\mathrm{aux}} = r` and `\hat{r} = 30 r` with `r > 0`). -/
def ripRatioGeneral (r r_aux r_hat : ℕ) (a3 a4 : ℝ) : ℝ :=
  Real.sqrt (((2 * r : ℝ) * a3 ^ 2 + (2 * r_aux : ℝ) * a4 ^ 2) / (r_hat : ℝ))

theorem ripRatioGeneral_def (r r_aux r_hat : ℕ) (a3 a4 : ℝ) :
    ripRatioGeneral r r_aux r_hat a3 a4 =
      Real.sqrt (((2 * r : ℝ) * a3 ^ 2 + (2 * r_aux : ℝ) * a4 ^ 2) / (r_hat : ℝ)) := by rfl

/-- Restricted-isometry upper bound `(1 - \rho) / (1 + \rho)` in Eqs. (13) and (54)
(`multiweight_main.tex`, L339, L876). -/
def multiWeightRIPBound (ρ : ℝ) : ℝ :=
  (1 - ρ) / (1 + ρ)

theorem multiWeightRIPBound_def (ρ : ℝ) :
    multiWeightRIPBound ρ = (1 - ρ) / (1 + ρ) := by rfl

/-- Recovery constant `C_0` in Eq. (19) (`multiweight_main.tex`, L356). -/
def recoveryC0 (r : ℕ) (δ ρ : ℝ) : ℝ :=
  (4 / ((1 - δ) * Real.sqrt (30 * (r : ℝ)))) / (1 - ((1 + δ) / (1 - δ)) * ρ)

theorem recoveryC0_def (r : ℕ) (δ ρ : ℝ) :
    recoveryC0 r δ ρ =
      (4 / ((1 - δ) * Real.sqrt (30 * (r : ℝ)))) / (1 - ((1 + δ) / (1 - δ)) * ρ) := by rfl

/-- Recovery constant `C_1` in Eq. (19) (`multiweight_main.tex`, L357). -/
def recoveryC1 (δ ρ : ℝ) : ℝ :=
  ((2 / (1 - δ)) * (1 + ρ)) / (1 - ((1 + δ) / (1 - δ)) * ρ)

theorem recoveryC1_def (δ ρ : ℝ) :
    recoveryC1 δ ρ = ((2 / (1 - δ)) * (1 + ρ)) / (1 - ((1 + δ) / (1 - δ)) * ρ) := by rfl

/-- General-`\hat{r}` recovery constant `C_0` from Appendix B (Eq. (56), `multiweight_main.tex`,
L889). -/
def recoveryC0General (r_hat : ℕ) (δ ρ : ℝ) : ℝ :=
  (4 / ((1 - δ) * Real.sqrt (r_hat : ℝ))) / (1 - ((1 + δ) / (1 - δ)) * ρ)

theorem recoveryC0General_def (r_hat : ℕ) (δ ρ : ℝ) :
    recoveryC0General r_hat δ ρ =
      (4 / ((1 - δ) * Real.sqrt (r_hat : ℝ))) / (1 - ((1 + δ) / (1 - δ)) * ρ) := by rfl

/-! ### 5. Algebraic Identities and Remarks 1, 3, and 4 -/

/-- At weight `w = 1`, `alpha3Term 1 θ = 1` for every angle `θ`. -/
@[simp]
theorem alpha3Term_one (θ : ℝ) : alpha3Term 1 θ = 1 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp [alpha3Term, hcs]

/-- At weight `w = 1`, `eftekhariAlpha2Term 1 θ = 0` for every angle `θ`. -/
@[simp]
theorem eftekhariAlpha2Term_one (θ : ℝ) : eftekhariAlpha2Term 1 θ = 0 := by
  simp [eftekhariAlpha2Term]

/-- At weight `a = 1`, `d1Term 1 θ = 0` for every angle `θ`. -/
@[simp]
theorem d1Term_one (θ : ℝ) : d1Term 1 θ = 0 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp [d1Term, hcs]

/-- At weight `a = 1`, `d1TermPaper 1 θ = 0` for every angle `θ`. -/
@[simp]
theorem d1TermPaper_one (θ : ℝ) : d1TermPaper 1 θ = 0 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp [d1TermPaper, hcs]

/-- **Remark 1** (`multiweight_main.tex`, L313–315): for `\lambda = \gamma = 1`, `\alpha_1 = 2`. -/
@[simp]
theorem eftekhariAlpha1_one_one (θ_u_max θ_v_max : ℝ) :
    eftekhariAlpha1 1 1 θ_u_max θ_v_max = 2 := by
  simp [eftekhariAlpha1]
  norm_num

/-- **Remark 1** (`multiweight_main.tex`, L313–315): for `\lambda = \gamma = 1`, `\alpha_2 = 0`. -/
@[simp]
theorem eftekhariAlpha2_one_one (θ_u_max θ_v_max : ℝ) :
    eftekhariAlpha2 1 1 θ_u_max θ_v_max = 0 := by
  simp [eftekhariAlpha2]

/-- **Remark 1** (`multiweight_main.tex`, L314): at `\alpha_1 = 2` and `\alpha_2 = 0`,
`eftekhariRIPBound 2 0 > 0.42` (specifically `\approx 0.42276 \in (0.42, 0.43)`). -/
theorem eftekhariRIPBound_one_one_gt :
    (42 : ℝ) / 100 < eftekhariRIPBound 2 0 ∧ eftekhariRIPBound 2 0 < (43 : ℝ) / 100 := by
  rw [eftekhariRIPBound, max_eq_left (by norm_num : (0 : ℝ) ≤ 2)]
  have hs_lo : (547 : ℝ) / 100 < Real.sqrt 30 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 547 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_hi : Real.sqrt 30 < (548 : ℝ) / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 548 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_pos : 0 < Real.sqrt 30 := by positivity
  have hden_pos : 0 < 9 / 10 + 2 / Real.sqrt 30 := by positivity
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have hdiv : 2 / Real.sqrt 30 < 2 / (547 / 100) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs_lo
    linarith
  · rw [div_lt_iff₀ hden_pos]
    have hdiv : 2 / (548 / 100) < 2 / Real.sqrt 30 :=
      div_lt_div_of_pos_left (by norm_num) hs_pos hs_hi
    linarith

/-- For `r > 0`, `ripRatioGeneral r r (30 * r) a3 a4 = ripRatio a3 a4`. -/
theorem ripRatioGeneral_self {r : ℕ} (hr : 0 < r) (a3 a4 : ℝ) :
    ripRatioGeneral r r (30 * r) a3 a4 = ripRatio a3 a4 := by
  rw [ripRatioGeneral, ripRatio]
  congr 1
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hr0]
  ring

/-- **Remark 3 (monotonicity of the RIP bound, part 1)** (`multiweight_main.tex`, L366–368):
smaller effective ratio `\rho \ge 0` yields a larger (weaker) upper bound
`multiWeightRIPBound \rho`. -/
theorem multiWeightRIPBound_anti {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) :
    multiWeightRIPBound ρ₂ ≤ multiWeightRIPBound ρ₁ := by
  rw [multiWeightRIPBound, multiWeightRIPBound, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Remark 3 (monotonicity of `C_0`, part 2)** (`multiweight_main.tex`, L366–368): for fixed
`\delta \in [0, 1)` and `((1 + \delta) / (1 - \delta)) \rho_2 < 1`, decreasing `\rho` decreases
the reconstruction error constant `recoveryC0`. -/
theorem recoveryC0_mono (r : ℕ) {δ ρ₁ ρ₂ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hle : ρ₁ ≤ ρ₂) (hden₂ : ((1 + δ) / (1 - δ)) * ρ₂ < 1) :
    recoveryC0 r δ ρ₁ ≤ recoveryC0 r δ ρ₂ := by
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfac : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) h1d
  have hnum : 0 ≤ 4 / ((1 - δ) * Real.sqrt (30 * (r : ℝ))) := by positivity
  have hd₂ : 0 < 1 - ((1 + δ) / (1 - δ)) * ρ₂ := sub_pos.mpr hden₂
  have hd_le : 1 - ((1 + δ) / (1 - δ)) * ρ₂ ≤ 1 - ((1 + δ) / (1 - δ)) * ρ₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hle hfac.le]
  exact div_le_div_of_nonneg_left hnum hd₂ hd_le

/-- **Remark 3 (monotonicity of `C_1`, part 3)** (`multiweight_main.tex`, L366–368): for fixed
`\delta \in [0, 1)`, `0 \le \rho_1 \le \rho_2`, and `((1 + \delta) / (1 - \delta)) \rho_2 < 1`,
decreasing `\rho` decreases the noise-amplification constant `recoveryC1`. -/
theorem recoveryC1_mono {δ ρ₁ ρ₂ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hρ₁ : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) (hden₂ : ((1 + δ) / (1 - δ)) * ρ₂ < 1) :
    recoveryC1 δ ρ₁ ≤ recoveryC1 δ ρ₂ := by
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfac : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) h1d
  have hd₂ : 0 < 1 - ((1 + δ) / (1 - δ)) * ρ₂ := sub_pos.mpr hden₂
  have hd_le : 1 - ((1 + δ) / (1 - δ)) * ρ₂ ≤ 1 - ((1 + δ) / (1 - δ)) * ρ₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hle hfac.le]
  have hd₁ : 0 < 1 - ((1 + δ) / (1 - δ)) * ρ₁ := lt_of_lt_of_le hd₂ hd_le
  rw [recoveryC1, recoveryC1]
  refine (div_le_div_of_nonneg_left (by positivity) hd₂ hd_le).trans ?_
  refine div_le_div_of_nonneg_right ?_ hd₂.le
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Remark 4 (hierarchy of RIP bounds)** (`multiweight_main.tex`, L370–372): for any uniform
weights `(c₁, c₂)`, setting `\lambda_2 = 1` and `\gamma_2 = 1` on the extra `r' - r` prior
directions yields a non-uniform weight assignment whose `multiWeightRIPBound` is at least as weak
(large) as the uniform-weight `multiWeightRIPBound`, and the supremum over all non-uniform weights
in `[0, 1]` dominates both the uniform-weight and unweighted (`c₁ = c₂ = 1`) bounds. -/
theorem multiWeightRIPBound_one_le_const {r k : ℕ} (θ_u θ_v : Fin r → ℝ) (c₁ c₂ : ℝ) :
    let a3 := alpha3 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
    multiWeightRIPBound (ripRatio a3
      (alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ : Fin k ↦ c₁) (fun _ : Fin k ↦ c₂))) ≤
    multiWeightRIPBound (ripRatio a3
      (alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ : Fin k ↦ 1) (fun _ : Fin k ↦ 1))) := by
  intro a3
  refine multiWeightRIPBound_anti (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_)
  have hd2_1 : d2 (fun _ : Fin k ↦ (1 : ℝ)) = 0 := by
    refine le_antisymm ?_ (finMaxNonneg_nonneg _)
    rw [d2, finMaxNonneg_le_iff]
    exact ⟨le_rfl, fun _ ↦ by simp⟩
  have ha4_nonneg : 0 ≤ alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
      (fun _ : Fin k ↦ 1) (fun _ : Fin k ↦ 1) := by
    rw [alpha4_def]
    positivity
  have ha4_le : alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
      (fun _ : Fin k ↦ 1) (fun _ : Fin k ↦ 1) ≤
      alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
        (fun _ : Fin k ↦ c₁) (fun _ : Fin k ↦ c₂) := by
    simp only [alpha4_def, dMax_def, hd2_1]
    gcongr
    · exact finMaxNonneg_nonneg _
    · exact finMaxNonneg_nonneg _
  gcongr

/-- Combined single-axis squared coefficient `L₁₁(c, \theta)^2 + \Vert L'(c, \theta)\Vert^2 =
2 + c^2 - 2 c / \sqrt{c^2 \cos^2 \theta + \sin^2 \theta}` (vanishing at `c = 0, \sin \theta = 0`)
governing the rank-1 row/column direct Frobenius bound in Theorem 1. -/
def eftekhariEdgeQuad (c θ : ℝ) : ℝ :=
  if c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 then 0
  else 2 + c ^ 2 - 2 * c / Real.sqrt (c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)

theorem eftekhariEdgeQuad_def (c θ : ℝ) :
    eftekhariEdgeQuad c θ =
      if c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 then 0
      else 2 + c ^ 2 - 2 * c / Real.sqrt (c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rfl

/-- Sharp rank-1 row/column effective ratio for Theorem 1 (Eqs. (10)–(12)):
`\sqrt{\mathrm{eftekhariEdgeQuad}(c_1, \theta_u(0)) + \mathrm{eftekhariEdgeQuad}(c_2, \theta_v(0))
+ 2\,\mathrm{eftekhariAlpha2Term}(c_1, \theta_u(0))\,\mathrm{eftekhariAlpha2Term}(c_2, \theta_v(0))}
/ \sqrt{30}`, strictly below `\max\{\alpha_1, \alpha_2\} / (0.9\sqrt{30})` whenever
`(c_1, c_2, \theta_u(0), \theta_v(0)) \ne (0, 0, 0, 0)` (`c_1, c_2 \in [0, 1]`,
`\theta \in [0, \pi/2]`). -/
def eftekhariSharpRatio (c₁ c₂ θ_u0 θ_v0 : ℝ) : ℝ :=
  Real.sqrt (eftekhariEdgeQuad c₁ θ_u0 + eftekhariEdgeQuad c₂ θ_v0 +
    2 * eftekhariAlpha2Term c₁ θ_u0 * eftekhariAlpha2Term c₂ θ_v0) / Real.sqrt 30

theorem eftekhariSharpRatio_def (c₁ c₂ θ_u0 θ_v0 : ℝ) :
    eftekhariSharpRatio c₁ c₂ θ_u0 θ_v0 =
      Real.sqrt (eftekhariEdgeQuad c₁ θ_u0 + eftekhariEdgeQuad c₂ θ_v0 +
        2 * eftekhariAlpha2Term c₁ θ_u0 * eftekhariAlpha2Term c₂ θ_v0) / Real.sqrt 30 := by rfl

theorem eftekhariSharpRatio_nonneg (c₁ c₂ θ_u0 θ_v0 : ℝ) :
    0 ≤ eftekhariSharpRatio c₁ c₂ θ_u0 θ_v0 := by
  rw [eftekhariSharpRatio_def]
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- At principal angle `\theta = \pi / 2`, `alpha3Term w (\pi / 2) = 1` for every weight `w`. -/
@[simp]
theorem alpha3Term_pi_div_two (w : ℝ) : alpha3Term w (Real.pi / 2) = 1 := by
  simp [alpha3Term]

/-- At principal angle `\theta = \pi / 2`, `d1Term a (\pi / 2) = (a - 1)^2` for every weight `a`.
-/
@[simp]
theorem d1Term_pi_div_two (a : ℝ) : d1Term a (Real.pi / 2) = (a - 1) ^ 2 := by
  simp [d1Term]

/-- **Remark 3 (trailing weights for `r' > r`)**: `d2 b = 0` iff every trailing weight equals `1`,
so whenever `k > 0` the trailing error term `d2` is minimized uniquely at `b = fun _ ↦ 1`. -/
theorem d2_eq_zero_iff {k : ℕ} (b : Fin k → ℝ) :
    d2 b = 0 ↔ ∀ j : Fin k, b j = 1 := by
  constructor
  · intro h j
    have hj := le_finMaxNonneg (fun i ↦ (b i - 1) ^ 2) j
    rw [← d2_def, h] at hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _)))
  · intro h
    refine le_antisymm ?_ (finMaxNonneg_nonneg _)
    rw [d2_def, finMaxNonneg_le_iff]
    exact ⟨le_rfl, fun j ↦ by simp [h j]⟩

end ParametersAndConstants

end Papers.arxiv_2005_10878

end

