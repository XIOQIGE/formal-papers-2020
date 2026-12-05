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

public import Papers.arxiv_2010_09656.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Loewner Order Inversion and Basic Fixed-RHS Operator Shifting

Formalization of Section 4 (Warm-up: Deterministic Right-Hand Side) and Appendix A (proof of
Lemma 4.1) of Philip A. Etter and Lexing Ying, *Operator Shifting for Noisy Elliptic Systems*
(`arXiv:2010.09656v5`):

1. Quadratic expansion `fixedRhsError_eq_quadratic` of the fixed-RHS error
   functional $\mathcal{E}_{\mathbf{B}}(\tilde{\mathbf{x}}_\beta)$ as a quadratic in $\beta$,
   the optimal shift factor `optAugFacFixed`, its `IsLeast` optimality
   (`isLeast_fixedRhsError_optAugFacFixed`), and the exact optimal error reduction
   `fixedRhsError_optAugFacFixed_eq`.
2. Loewner order inversion under expectation `loewner_inv_expectation` (Lemma 4.1,
   $\mathbb{E}[\hat{\mathbf{A}}] \preceq \mathbf{A} \implies \mathbf{A}^{-1} \preceq
   \mathbb{E}[\hat{\mathbf{A}}^{-1}]$), proved via the block Schur complement characterization of
   positive semidefiniteness.
3. Basic rank-one operator shifting `simple_operator_augmentation` (Theorem 4.2) with normalized
   shift $\hat{\mathbf{K}} = \|\mathbf{b}\|_2^{-2} \mathbf{b}\mathbf{b}^T \hat{\mathbf{A}}^{-1}$,
   proving $0 \le \mathcal{E}(\mathbf{b}^T \hat{\mathbf{A}}^{-1} \mathbf{b}) /
   \mathbb{E}[(\mathbf{b}^T \hat{\mathbf{A}}^{-1} \mathbf{b})^2] \le \beta^* \le 1$,
   optimality of $\beta^*$, absolute and relative error reduction inequalities, and the
   bias-variance decomposition `simple_operator_augmentation_bias_variance` (Subsection 4.1).

## Main declarations

- `optAugFacFixed`, `fixedRhsError_eq_quadratic`,
  `fixedRhsError_optAugFacFixed_eq`,
  `isLeast_fixedRhsError_optAugFacFixed`,
  `fixedRhsError_le_of_nonneg_le_optAugFacFixed`.
- `loewner_inv_expectation`,
  `inv_expectedMatrix_le_expectedMatrix_inv`.
- `integral_dotProduct_inv_mulVec_sq_pos`,
  `mse_eq_variance_add_bias_sq`,
  `simple_operator_augmentation`,
  `simple_operator_augmentation_bias_variance`.

## Source correspondence

- `ex_article.tex` (`arXiv:2010.09656v5`):
  Section 4 (lines 304–431), Lemma 4.1 (lines 346–355 and Appendix A lines 1675–1690),
  Theorem 4.2 (lines 406–416), and Subsection 4.1 bias-variance form (lines 421–426).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2010_09656

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]

/-! ### Section 4: Quadratic Expansion and Optimal Augmentation Factor -/

section Helpers

private lemma memLp_matrix_mulVec_apply {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 μ) (b : ι → ℝ) (i : ι) :
    MemLp (fun ω ↦ (M ω *ᵥ b) i) 2 μ := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun j _ ↦ (hM i j).mul_const (b j)

private lemma memLp_quadForm_mulVec {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 μ) (B : Matrix ι ι ℝ) (b : ι → ℝ) :
    Integrable (fun ω ↦ quadForm B (M ω *ᵥ b)) μ := by
  simp only [quadForm_def, dotProduct, Matrix.mulVec]
  exact integrable_finsetSum _ fun i _ ↦
    (memLp_matrix_mulVec_apply hM b i).integrable_mul
      (memLp_finsetSum _ fun j _ ↦ (memLp_matrix_mulVec_apply hM b j).const_mul (B i j))

private lemma memLp_dotProduct_mulVec {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 μ) (b : ι → ℝ) :
    MemLp (fun ω ↦ b ⬝ᵥ M ω *ᵥ b) 2 μ := by
  simp only [dotProduct]
  exact memLp_finsetSum _ fun i _ ↦ (memLp_matrix_mulVec_apply hM b i).const_mul (b i)

private lemma vecMulVec_mul_mulVec (b : ι → ℝ) (M : Matrix ι ι ℝ) :
    (Matrix.vecMulVec b b * M) *ᵥ b = (b ⬝ᵥ M *ᵥ b) • b := by
  rw [← mulVec_mulVec]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma dotProduct_transpose_mul_mul_mulVec' (M B N : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ ((Mᵀ * B * N) *ᵥ y) = (M *ᵥ x) ⬝ᵥ (B *ᵥ (N *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end Helpers

section QuadraticFixedRhs

variable [DecidableEq ι]

private lemma integrable_dotProduct_mulVec_diff {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ahat Khat : Ω → Matrix ι ι ℝ}
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 μ)
    (A B : Matrix ι ι ℝ) (b : ι → ℝ) :
    Integrable (fun ω ↦ b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b)) μ := by
  have hdiff : ∀ i j, MemLp (fun ω ↦ ((Ahat ω)⁻¹ - A⁻¹) i j) 2 μ := fun i j ↦
    (hAhat i j).sub (memLp_const _)
  have h1 (i : ι) : MemLp (fun ω ↦ (Khat ω *ᵥ b) i) 2 μ :=
    memLp_matrix_mulVec_apply hKhat b i
  have h2 (i : ι) : MemLp (fun ω ↦ (((Ahat ω)⁻¹ - A⁻¹) *ᵥ b) i) 2 μ :=
    memLp_matrix_mulVec_apply hdiff b i
  have hpt : (fun ω ↦ b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b)) =
      fun ω ↦ ∑ i : ι, (Khat ω *ᵥ b) i * ∑ j : ι, B i j * (((Ahat ω)⁻¹ - A⁻¹) *ᵥ b) j := by
    funext ω
    rw [dotProduct_transpose_mul_mul_mulVec']
    rfl
  rw [hpt]
  exact integrable_finsetSum _ fun i _ ↦
    (h1 i).integrable_mul (memLp_finsetSum _ fun j _ ↦ (h2 j).const_mul (B i j))

/-- Optimal fixed-RHS augmentation factor $\beta^* =
\frac{\mathbb{E}[\mathbf{b}^T \hat{\mathbf{K}}^T \mathbf{B} (\hat{\mathbf{A}}^{-1} -
\mathbf{A}^{-1}) \mathbf{b}]}{\mathbb{E}[\|\hat{\mathbf{K}}\mathbf{b}\|_{\mathbf{B}}^2]}$. -/
@[expose] def optAugFacFixed (μ : Measure Ω) (Ahat Khat : Ω → Matrix ι ι ℝ)
    (A B : Matrix ι ι ℝ) (b : ι → ℝ) : ℝ :=
  (∫ ω, b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) ∂μ) /
    ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ

/-- Definitional expansion of `optAugFacFixed`. -/
theorem optAugFacFixed_def (μ : Measure Ω) (Ahat Khat : Ω → Matrix ι ι ℝ)
    (A B : Matrix ι ι ℝ) (b : ι → ℝ) :
    optAugFacFixed μ Ahat Khat A B b =
      (∫ ω, b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) ∂μ) /
        ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ := rfl

/-- In the Euclidean norm `B = 1`, `optAugFacFixed` simplifies to the ratio with denominator
$\mathbb{E}[\|\hat{\mathbf{K}}\mathbf{b}\|_2^2]$. -/
theorem optAugFacFixed_one (μ : Measure Ω) (Ahat Khat : Ω → Matrix ι ι ℝ)
    (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    optAugFacFixed μ Ahat Khat A 1 b =
      (∫ ω, b ⬝ᵥ (((Khat ω)ᵀ * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) ∂μ) /
        ∫ ω, ‖WithLp.toLp 2 (Khat ω *ᵥ b)‖ ^ 2 ∂μ := by
  rw [optAugFacFixed_def]
  simp_rw [Matrix.mul_one, quadForm_one_eq_norm_sq]

/-- Quadratic expansion of the fixed-RHS error functional in the augmentation parameter `beta`:
$\mathcal{E}_{\mathbf{B}}(\tilde{\mathbf{x}}_\beta) =
\mathcal{E}_{\mathbf{B}}(\hat{\mathbf{x}}) - 2 \beta
\mathbb{E}[\mathbf{b}^T \hat{\mathbf{K}}^T \mathbf{B}
(\hat{\mathbf{A}}^{-1} - \mathbf{A}^{-1}) \mathbf{b}] +
\beta^2 \mathbb{E}[\|\hat{\mathbf{K}}\mathbf{b}\|_{\mathbf{B}}^2]$. -/
theorem fixedRhsError_eq_quadratic {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 μ)
    (beta : ℝ) (b : ι → ℝ) :
    fixedRhsError μ Ahat Khat A B beta b =
      fixedRhsError μ Ahat Khat A B 0 b -
        2 * beta * (∫ ω, b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) ∂μ) +
        beta ^ 2 * (∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ) := by
  have hdiff : ∀ i j, MemLp (fun ω ↦ ((Ahat ω)⁻¹ - A⁻¹) i j) 2 μ := fun i j ↦
    (hAhat i j).sub (memLp_const _)
  have hint0 : Integrable (fun ω ↦ quadForm B ((Ahat ω)⁻¹ *ᵥ b - A⁻¹ *ᵥ b)) μ := by
    simpa only [sub_mulVec] using memLp_quadForm_mulVec hdiff B b
  have hint1 : Integrable (fun ω ↦ b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b)) μ :=
    integrable_dotProduct_mulVec_diff hAhat hKhat A B b
  have hint2 : Integrable (fun ω ↦ quadForm B (Khat ω *ᵥ b)) μ :=
    memLp_quadForm_mulVec hKhat B b
  have hpt : (fun ω ↦ quadForm B (augApprox (Ahat ω) (Khat ω) beta b - A⁻¹ *ᵥ b)) =
      fun ω ↦ quadForm B ((Ahat ω)⁻¹ *ᵥ b - A⁻¹ *ᵥ b) -
        2 * beta * (b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b)) +
        beta ^ 2 * quadForm B (Khat ω *ᵥ b) := by
    funext ω
    have hvec : augApprox (Ahat ω) (Khat ω) beta b - A⁻¹ *ᵥ b =
        ((Ahat ω)⁻¹ *ᵥ b - A⁻¹ *ᵥ b) - beta • (Khat ω *ᵥ b) := by
      rw [augApprox_sub, augInverse_sub_inv, sub_mulVec, sub_mulVec, smul_mulVec]
    have hcross : ((Ahat ω)⁻¹ *ᵥ b - A⁻¹ *ᵥ b) ⬝ᵥ B *ᵥ (beta • (Khat ω *ᵥ b)) =
        beta * (b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b)) := by
      have hBt : Bᵀ = B := by simpa [conjTranspose_eq_transpose_of_trivial] using hB.eq
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul, ← sub_mulVec]
      congr 1
      rw [dotProduct_mulVec, ← mulVec_transpose, hBt, dotProduct_comm,
        dotProduct_transpose_mul_mul_mulVec']
    rw [hvec, quadForm_sub_vec hB, quadForm_smul_vec, hcross]
    ring
  have hint1' :
      Integrable (fun ω ↦ 2 * beta * b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b)) μ :=
    hint1.const_mul (2 * beta)
  have hint01 :
      Integrable (fun ω ↦ quadForm B ((Ahat ω)⁻¹ *ᵥ b - A⁻¹ *ᵥ b) -
        2 * beta * b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b)) μ :=
    hint0.sub hint1'
  have hint2' : Integrable (fun ω ↦ beta ^ 2 * quadForm B (Khat ω *ᵥ b)) μ :=
    hint2.const_mul (beta ^ 2)
  rw [fixedRhsError_def, fixedRhsError_zero, hpt,
    integral_add hint01 hint2', integral_sub hint0 hint1',
    integral_const_mul, integral_const_mul]

/-- Exact error value attained at the optimal augmentation factor `optAugFacFixed`. -/
theorem fixedRhsError_optAugFacFixed_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 μ)
    {b : ι → ℝ} (hdenom : 0 < ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ) :
    fixedRhsError μ Ahat Khat A B (optAugFacFixed μ Ahat Khat A B b) b =
      fixedRhsError μ Ahat Khat A B 0 b -
        (∫ ω, b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) ∂μ) ^ 2 /
          ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ := by
  rw [fixedRhsError_eq_quadratic hB hAhat hKhat _ b, optAugFacFixed_def]
  have hd : ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ ≠ 0 := hdenom.ne'
  field_simp [hd]
  ring

/-- `optAugFacFixed` minimizes the fixed-RHS error functional `beta ↦ fixedRhsError ... beta b`
over all `beta : ℝ`. -/
theorem isLeast_fixedRhsError_optAugFacFixed {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 μ)
    {b : ι → ℝ} (hdenom : 0 < ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ) :
    IsLeast (Set.range fun beta ↦ fixedRhsError μ Ahat Khat A B beta b)
      (fixedRhsError μ Ahat Khat A B (optAugFacFixed μ Ahat Khat A B b) b) := by
  refine ⟨⟨optAugFacFixed μ Ahat Khat A B b, rfl⟩, ?_⟩
  rintro _ ⟨beta, rfl⟩
  dsimp only
  rw [fixedRhsError_optAugFacFixed_eq hB hAhat hKhat hdenom,
    fixedRhsError_eq_quadratic hB hAhat hKhat beta b]
  set c₀ := fixedRhsError μ Ahat Khat A B 0 b
  set c₁ := ∫ ω, b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) ∂μ
  set c₂ := ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ
  have hsq : 0 ≤ c₂ * (beta - c₁ / c₂) ^ 2 := mul_nonneg hdenom.le (sq_nonneg _)
  have hid :
      c₀ - c₁ ^ 2 / c₂ + c₂ * (beta - c₁ / c₂) ^ 2 = c₀ - 2 * beta * c₁ + beta ^ 2 * c₂ := by
    field_simp [hdenom.ne']
    ring
  linarith [hid]

/-- Any augmentation factor `beta` in `[0, optAugFacFixed]` reduces the fixed-RHS error by at
least `beta ^ 2 * ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ`. -/
theorem fixedRhsError_le_of_nonneg_le_optAugFacFixed {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ahat Khat : Ω → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hAhat : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hKhat : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 μ)
    {b : ι → ℝ} (hdenom : 0 < ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ)
    {beta : ℝ} (h0 : 0 ≤ beta) (hopt : beta ≤ optAugFacFixed μ Ahat Khat A B b) :
    fixedRhsError μ Ahat Khat A B beta b ≤
      fixedRhsError μ Ahat Khat A B 0 b - beta ^ 2 * ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ := by
  rw [fixedRhsError_eq_quadratic hB hAhat hKhat beta b]
  rw [optAugFacFixed_def, le_div_iff₀ hdenom] at hopt
  have hmul : beta ^ 2 * ∫ ω, quadForm B (Khat ω *ᵥ b) ∂μ ≤
      beta * ∫ ω, b ⬝ᵥ (((Khat ω)ᵀ * B * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) ∂μ := by
    simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_left hopt h0
  linarith

end QuadraticFixedRhs

/-! ### Loewner Order Inversion Under Expectation -/

section LoewnerInversion

variable [DecidableEq ι]

/-- **Loewner Order Inversion** (`\label{lem:loewner}`):
If `A` is positive definite, `Ahat` is almost surely positive definite, and
$\mathbb{E}[\hat{\mathbf{A}}] \preceq \mathbf{A}$, then
$\mathbf{A}^{-1} \preceq \mathbb{E}[\hat{\mathbf{A}}^{-1}]$. -/
theorem loewner_inv_expectation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) μ)
    (hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) μ)
    (hle : expectedMatrix μ Ahat ≤ A) :
    A⁻¹ ≤ expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) := by
  let M : Ω → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fun ω ↦
    Matrix.fromBlocks (Ahat ω) (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)ᴴ (Ahat ω)⁻¹
  have hM_psd : ∀ᵐ ω ∂μ, (M ω).PosSemidef :=
    hAhat_ae.mono fun ω hω ↦
      (hω.posSemidef_fromBlocks_iff_quadOverLin_le (1 : Matrix ι ι ℝ) (Ahat ω)⁻¹).mpr (by simp)
  have hM_int : ∀ i j : ι ⊕ ι, Integrable (fun ω ↦ M ω i j) μ := by
    rintro (i | i) (j | j)
    · exact hAhat_int i j
    · exact integrable_const _
    · exact integrable_const _
    · exact hAhat_inv_int i j
  have hEM_psd : (expectedMatrix μ M).PosSemidef := posSemidef_expectedMatrix hM_int hM_psd
  have hEM_eq : expectedMatrix μ M =
      Matrix.fromBlocks (expectedMatrix μ Ahat) (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)ᴴ
        (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹)) := by
    simp only [M, expectedMatrix_fromBlocks, expectedMatrix_const]
  have hpad :
      (Matrix.fromBlocks (A - expectedMatrix μ Ahat) (0 : Matrix ι ι ℝ) 0 0).PosSemidef := by
    let P : Matrix ι (ι ⊕ ι) ℝ := Matrix.fromCols 1 0
    have hmul : Pᴴ * (A - expectedMatrix μ Ahat) * P =
        Matrix.fromBlocks (A - expectedMatrix μ Ahat) (0 : Matrix ι ι ℝ) 0 0 := by
      simp only [P, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one,
        conjTranspose_zero, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
        Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
      ext (i | i) (j | j) <;> rfl
    exact hmul ▸ (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same P
  have hblockA :
      (Matrix.fromBlocks A (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)ᴴ
        (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹))).PosSemidef := by
    have hsum : Matrix.fromBlocks A (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)ᴴ
          (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹)) =
        expectedMatrix μ M +
          Matrix.fromBlocks (A - expectedMatrix μ Ahat) (0 : Matrix ι ι ℝ) 0 0 := by
      rw [hEM_eq]
      ext (i | i) (j | j) <;> simp
    rw [hsum]
    exact hEM_psd.add hpad
  simpa only [quadOverLin_one_left] using
    (hA.posSemidef_fromBlocks_iff_quadOverLin_le (1 : Matrix ι ι ℝ)
      (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹))).mp hblockA

/-- Operator Jensen inequality for matrix inversion: on a probability space, an almost surely
positive definite integrable random matrix satisfies
$(\mathbb{E}[\hat{\mathbf{A}}])^{-1} \preceq \mathbb{E}[\hat{\mathbf{A}}^{-1}]$. -/
theorem inv_expectedMatrix_le_expectedMatrix_inv {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) μ)
    (hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) μ) :
    (expectedMatrix μ Ahat)⁻¹ ≤ expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) :=
  loewner_inv_expectation (posDef_expectedMatrix hAhat_int hAhat_ae) hAhat_ae hAhat_int
    hAhat_inv_int le_rfl

end LoewnerInversion

/-! ### Section 4: Basic Rank-One Operator Shifting (Theorem 4.2) -/

section SimpleAugmentation

variable [DecidableEq ι]

/-- Bias-variance decomposition of the scalar mean-squared error on a probability space:
$\mathbb{E}[(s - s_0)^2] = \mathrm{Var}(s) + (\mathbb{E}[s] - s_0)^2$. -/
theorem mse_eq_variance_add_bias_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Ω → ℝ} (hs : MemLp s 2 μ) (s₀ : ℝ) :
    ∫ ω, (s ω - s₀) ^ 2 ∂μ = Var[s; μ] + ((∫ ω, s ω ∂μ) - s₀) ^ 2 := by
  have hs_int : Integrable s μ := hs.integrable one_le_two
  have hs_sq_int : Integrable (fun ω ↦ s ω ^ 2) μ := hs.integrable_sq
  have hvar : Var[s; μ] = (∫ ω, s ω ^ 2 ∂μ) - (∫ ω, s ω ∂μ) ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hs
  have hsub_int : Integrable (fun ω ↦ s ω ^ 2 - 2 * s₀ * s ω) μ :=
    hs_sq_int.sub (hs_int.const_mul (2 * s₀))
  have hpt : (fun ω ↦ (s ω - s₀) ^ 2) = fun ω ↦ (s ω ^ 2 - 2 * s₀ * s ω) + s₀ ^ 2 :=
    funext fun ω ↦ by ring
  rw [hpt, integral_add hsub_int (integrable_const _),
    integral_sub hs_sq_int (hs_int.const_mul (2 * s₀)), integral_const_mul, integral_const,
    probReal_univ, one_smul, hvar]
  ring

/-- On a probability space, for a nonzero vector `b` and almost surely positive definite
`Ahat`, the second moment $\mathbb{E}[(\mathbf{b}^T \hat{\mathbf{A}}^{-1} \mathbf{b})^2]$ is
strictly positive. -/
theorem integral_dotProduct_inv_mulVec_sq_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ahat : Ω → Matrix ι ι ℝ} (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    {b : ι → ℝ} (hb : b ≠ 0) :
    0 < ∫ ω, (b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b) ^ 2 ∂μ := by
  have hs_memLp : MemLp (fun ω ↦ b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b) 2 μ :=
    memLp_dotProduct_mulVec hAhat_inv_memLp b
  have hs_sq_int : Integrable (fun ω ↦ (b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b) ^ 2) μ := hs_memLp.integrable_sq
  have hs_nn : 0 ≤ᵐ[μ] fun ω ↦ (b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b) ^ 2 :=
    .of_forall fun _ ↦ sq_nonneg _
  rw [integral_pos_iff_support_of_nonneg_ae hs_nn hs_sq_int]
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < (b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b) ^ 2 :=
    hAhat_ae.mono fun ω hω ↦
      sq_pos_of_pos (by simpa only [star_trivial] using hω.inv.dotProduct_mulVec_pos hb)
  set S : Set Ω := Function.support fun ω ↦ (b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b) ^ 2
  have hcompl : μ Sᶜ = 0 := by
    rw [ae_iff] at hpos_ae
    refine measure_mono_null (fun ω hω ↦ ?_) hpos_ae
    simp only [S, Set.mem_compl_iff, Function.mem_support, not_not] at hω
    change ¬0 < (b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b) ^ 2
    rw [hω]
    exact lt_irrefl 0
  have h1 : (1 : ENNReal) ≤ μ S := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ S + μ Sᶜ := by simpa only [Set.union_compl_self] using measure_union_le S Sᶜ
      _ = μ S := by rw [hcompl, add_zero]
  exact lt_of_lt_of_le zero_lt_one h1

/-- **Basic Rank-One Operator Shifting** (Theorem 4.2, `ex_article.tex:406-416`):
Under the standing assumptions of Section 3 (`A` positive definite, `Ahat` a.s. positive definite
with $\mathbb{E}[\hat{\mathbf{A}}] \preceq \mathbf{A}$ and entrywise $L^2$ inverse) and nonzero
right-hand side `b`, the normalized rank-one shift
$\hat{\mathbf{K}} = \|\mathbf{b}\|_2^{-2} \mathbf{b}\mathbf{b}^T \hat{\mathbf{A}}^{-1}$ has
optimal shift factor $\beta^* = \mathrm{optAugFacFixed}$ satisfying
$$0 \le \frac{\mathcal{E}(\mathbf{b}^T \hat{\mathbf{A}}^{-1} \mathbf{b})}
{\mathbb{E}[(\mathbf{b}^T \hat{\mathbf{A}}^{-1} \mathbf{b})^2]} \le \beta^* \le 1,$$
minimizing the $L^2$ fixed-RHS error, and achieving the optimal absolute and relative error
reduction bounds. -/
theorem simple_operator_augmentation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) μ)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hle : expectedMatrix μ Ahat ≤ A)
    {b : ι → ℝ} (hb : b ≠ 0) :
    let Khat : Ω → Matrix ι ι ℝ := fun ω ↦ (b ⬝ᵥ b)⁻¹ • (Matrix.vecMulVec b b * (Ahat ω)⁻¹)
    let s : Ω → ℝ := fun ω ↦ b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b
    let s₀ : ℝ := b ⬝ᵥ A⁻¹ *ᵥ b
    let mseS : ℝ := ∫ ω, (s ω - s₀) ^ 2 ∂μ
    let mseSNorm : ℝ :=
      ∫ ω, (s ω / Real.sqrt (b ⬝ᵥ b) - s₀ / Real.sqrt (b ⬝ᵥ b)) ^ 2 ∂μ
    let β_opt : ℝ := optAugFacFixed μ Ahat Khat A 1 b
    let E₀ : ℝ := fixedRhsError μ Ahat Khat A 1 0 b
    0 < ∫ ω, s ω ^ 2 ∂μ ∧
      0 ≤ mseS / ∫ ω, s ω ^ 2 ∂μ ∧
      mseS / ∫ ω, s ω ^ 2 ∂μ ≤ β_opt ∧
      β_opt ≤ 1 ∧
      IsLeast (Set.range fun beta ↦ fixedRhsError μ Ahat Khat A 1 beta b)
        (fixedRhsError μ Ahat Khat A 1 β_opt b) ∧
      fixedRhsError μ Ahat Khat A 1 β_opt b ≤
        E₀ - (b ⬝ᵥ b)⁻¹ * (mseS ^ 2 / ∫ ω, s ω ^ 2 ∂μ) ∧
      IsGreatest
        (Set.range fun beta ↦ (E₀ - fixedRhsError μ Ahat Khat A 1 beta b) / E₀)
        ((E₀ - fixedRhsError μ Ahat Khat A 1 β_opt b) / E₀) ∧
      (mseS / ∫ ω, s ω ^ 2 ∂μ) * (mseSNorm / E₀) ≤
        (E₀ - fixedRhsError μ Ahat Khat A 1 β_opt b) / E₀ := by
  intro Khat s s₀ mseS mseSNorm β_opt E₀
  have hnb_pos : 0 < b ⬝ᵥ b := by
    simpa only [star_trivial, one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hb
  have hs0_pos : 0 < s₀ := by
    simpa only [s₀, star_trivial] using hA.inv.dotProduct_mulVec_pos hb
  have hs_pos : 0 < ∫ ω, s ω ^ 2 ∂μ :=
    integral_dotProduct_inv_mulVec_sq_pos hAhat_ae hAhat_inv_memLp hb
  have hs_memLp : MemLp s 2 μ := memLp_dotProduct_mulVec hAhat_inv_memLp b
  have hs_int : Integrable s μ := hs_memLp.integrable one_le_two
  have hs_sq_int : Integrable (fun ω ↦ s ω ^ 2) μ := hs_memLp.integrable_sq
  have hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) μ := fun i j ↦
    (hAhat_inv_memLp i j).integrable one_le_two
  have hKhat_memLp : ∀ i j, MemLp (fun ω ↦ Khat ω i j) 2 μ := fun i j ↦ by
    have hraw : MemLp (fun ω ↦ (Matrix.vecMulVec b b * (Ahat ω)⁻¹) i j) 2 μ := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      exact memLp_finsetSum _ fun k _ ↦ by
        simpa only [mul_assoc] using ((hAhat_inv_memLp k j).const_mul (b k)).const_mul (b i)
    simpa only [Khat, Matrix.smul_apply, smul_eq_mul] using hraw.const_mul (b ⬝ᵥ b)⁻¹
  have hK_mul (ω : Ω) : Khat ω *ᵥ b = ((b ⬝ᵥ b)⁻¹ * s ω) • b := by
    simp only [Khat, smul_mulVec, vecMulVec_mul_mulVec, smul_smul]; rfl
  have hdenom_eq : ∫ ω, quadForm (1 : Matrix ι ι ℝ) (Khat ω *ᵥ b) ∂μ =
      (b ⬝ᵥ b)⁻¹ * ∫ ω, s ω ^ 2 ∂μ := by
    have hpt : (fun ω ↦ quadForm (1 : Matrix ι ι ℝ) (Khat ω *ᵥ b)) =
        fun ω ↦ (b ⬝ᵥ b)⁻¹ * s ω ^ 2 := funext fun ω ↦ by
      rw [hK_mul, quadForm_smul_vec, quadForm_one]
      field_simp [hnb_pos.ne']
    rw [hpt, integral_const_mul]
  have hdenom_pos : 0 < ∫ ω, quadForm (1 : Matrix ι ι ℝ) (Khat ω *ᵥ b) ∂μ := by
    rw [hdenom_eq]
    exact mul_pos (inv_pos.mpr hnb_pos) hs_pos
  have hnum_eq :
      ∫ ω, b ⬝ᵥ (((Khat ω)ᵀ * (1 : Matrix ι ι ℝ) * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) ∂μ =
        (b ⬝ᵥ b)⁻¹ * ((∫ ω, s ω ^ 2 ∂μ) - s₀ * ∫ ω, s ω ∂μ) := by
    have hpt (ω : Ω) :
        b ⬝ᵥ (((Khat ω)ᵀ * (1 : Matrix ι ι ℝ) * ((Ahat ω)⁻¹ - A⁻¹)) *ᵥ b) =
          (b ⬝ᵥ b)⁻¹ * (s ω ^ 2 - s₀ * s ω) := by
      rw [Matrix.mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hK_mul,
        smul_dotProduct, smul_eq_mul, sub_mulVec, dotProduct_sub]
      change ((b ⬝ᵥ b)⁻¹ * s ω) * (s ω - s₀) = (b ⬝ᵥ b)⁻¹ * (s ω ^ 2 - s₀ * s ω)
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub hs_sq_int (hs_int.const_mul s₀), integral_const_mul]
  have hβ_eq : β_opt = ((∫ ω, s ω ^ 2 ∂μ) - s₀ * ∫ ω, s ω ∂μ) / ∫ ω, s ω ^ 2 ∂μ := by
    change optAugFacFixed μ Ahat Khat A 1 b = _
    rw [optAugFacFixed_def, hnum_eq, hdenom_eq]
    have hinv_ne : (b ⬝ᵥ b)⁻¹ ≠ 0 := inv_ne_zero hnb_pos.ne'
    exact mul_div_mul_left _ _ hinv_ne
  have hloewner : A⁻¹ ≤ expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) :=
    loewner_inv_expectation hA hAhat_ae hAhat_int hAhat_inv_int hle
  have hs_le : s₀ ≤ ∫ ω, s ω ∂μ := by
    have hq := quadForm_mono hloewner b
    have hs_eq : (fun ω ↦ quadForm (Ahat ω)⁻¹ b) = s := funext fun ω ↦ quadForm_def _ _
    rwa [quadForm_def, quadForm_expectedMatrix hAhat_inv_int, hs_eq] at hq
  have hmse_eq : mseS = (∫ ω, s ω ^ 2 ∂μ) - 2 * s₀ * (∫ ω, s ω ∂μ) + s₀ ^ 2 := by
    have hsub_int : Integrable (fun ω ↦ s ω ^ 2 - 2 * s₀ * s ω) μ :=
      hs_sq_int.sub (hs_int.const_mul (2 * s₀))
    have hpt : (fun ω ↦ (s ω - s₀) ^ 2) = fun ω ↦ (s ω ^ 2 - 2 * s₀ * s ω) + s₀ ^ 2 :=
      funext fun ω ↦ by ring
    change ∫ ω, (s ω - s₀) ^ 2 ∂μ = _
    rw [hpt, integral_add hsub_int (integrable_const _),
      integral_sub hs_sq_int (hs_int.const_mul (2 * s₀)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have hmse_nn : 0 ≤ mseS := integral_nonneg fun _ ↦ sq_nonneg _
  have hmse_le_xi : mseS ≤ (∫ ω, s ω ^ 2 ∂μ) - s₀ * ∫ ω, s ω ∂μ := by
    rw [hmse_eq]
    nlinarith [mul_nonneg hs0_pos.le (sub_nonneg.mpr hs_le)]
  have hlow_nn : 0 ≤ mseS / ∫ ω, s ω ^ 2 ∂μ := div_nonneg hmse_nn hs_pos.le
  have hlow_le_opt : mseS / ∫ ω, s ω ^ 2 ∂μ ≤ β_opt := by
    rw [hβ_eq]
    exact div_le_div_of_nonneg_right hmse_le_xi hs_pos.le
  have hopt_le_one : β_opt ≤ 1 := by
    rw [hβ_eq, div_le_one hs_pos]
    have hprod_nn : 0 ≤ s₀ * ∫ ω, s ω ∂μ := mul_nonneg hs0_pos.le (hs0_pos.le.trans hs_le)
    linarith
  have hleast :
      IsLeast (Set.range fun beta ↦ fixedRhsError μ Ahat Khat A 1 beta b)
        (fixedRhsError μ Ahat Khat A 1 β_opt b) :=
    isLeast_fixedRhsError_optAugFacFixed Matrix.isHermitian_one hAhat_inv_memLp hKhat_memLp
      hdenom_pos
  have habs_red :
      fixedRhsError μ Ahat Khat A 1 β_opt b ≤
        E₀ - (b ⬝ᵥ b)⁻¹ * (mseS ^ 2 / ∫ ω, s ω ^ 2 ∂μ) := by
    rw [fixedRhsError_optAugFacFixed_eq Matrix.isHermitian_one hAhat_inv_memLp hKhat_memLp
      hdenom_pos, hnum_eq, hdenom_eq]
    set ξ := (∫ ω, s ω ^ 2 ∂μ) - s₀ * ∫ ω, s ω ∂μ
    have hsq : mseS ^ 2 ≤ ξ ^ 2 := by nlinarith
    have hsimp :
        ((b ⬝ᵥ b)⁻¹ * ξ) ^ 2 / ((b ⬝ᵥ b)⁻¹ * ∫ ω, s ω ^ 2 ∂μ) =
          (b ⬝ᵥ b)⁻¹ * (ξ ^ 2 / ∫ ω, s ω ^ 2 ∂μ) := by
      field_simp [hnb_pos.ne', hs_pos.ne']
    rw [hsimp]
    have hdiv : mseS ^ 2 / ∫ ω, s ω ^ 2 ∂μ ≤ ξ ^ 2 / ∫ ω, s ω ^ 2 ∂μ :=
      div_le_div_of_nonneg_right hsq hs_pos.le
    have hmul : (b ⬝ᵥ b)⁻¹ * (mseS ^ 2 / ∫ ω, s ω ^ 2 ∂μ) ≤
        (b ⬝ᵥ b)⁻¹ * (ξ ^ 2 / ∫ ω, s ω ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hnb_pos.le)
    linarith
  have hE0_nn : 0 ≤ E₀ := fixedRhsError_nonneg μ Ahat Khat A Matrix.PosSemidef.one 0 b
  have hgreatest :
      IsGreatest
        (Set.range fun beta ↦ (E₀ - fixedRhsError μ Ahat Khat A 1 beta b) / E₀)
        ((E₀ - fixedRhsError μ Ahat Khat A 1 β_opt b) / E₀) := by
    refine ⟨⟨β_opt, rfl⟩, ?_⟩
    rintro _ ⟨beta, rfl⟩
    have hle_b : fixedRhsError μ Ahat Khat A 1 β_opt b ≤
        fixedRhsError μ Ahat Khat A 1 beta b := hleast.2 ⟨beta, rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_left hle_b E₀) hE0_nn
  have hmseSNorm_eq : mseSNorm = (b ⬝ᵥ b)⁻¹ * mseS := by
    have hpt : (fun ω ↦ (s ω / Real.sqrt (b ⬝ᵥ b) - s₀ / Real.sqrt (b ⬝ᵥ b)) ^ 2) =
        fun ω ↦ (b ⬝ᵥ b)⁻¹ * (s ω - s₀) ^ 2 := funext fun ω ↦ by
      rw [← sub_div, div_pow, Real.sq_sqrt hnb_pos.le, div_eq_inv_mul]
    change ∫ ω, (s ω / Real.sqrt (b ⬝ᵥ b) - s₀ / Real.sqrt (b ⬝ᵥ b)) ^ 2 ∂μ = _
    rw [hpt, integral_const_mul]
  have hrel_red :
      (mseS / ∫ ω, s ω ^ 2 ∂μ) * (mseSNorm / E₀) ≤
        (E₀ - fixedRhsError μ Ahat Khat A 1 β_opt b) / E₀ := by
    have hnum_le : (b ⬝ᵥ b)⁻¹ * (mseS ^ 2 / ∫ ω, s ω ^ 2 ∂μ) ≤
        E₀ - fixedRhsError μ Ahat Khat A 1 β_opt b := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum_le hE0_nn
    rw [hmseSNorm_eq]
    have hrew : (mseS / ∫ ω, s ω ^ 2 ∂μ) * ((b ⬝ᵥ b)⁻¹ * mseS / E₀) =
        ((b ⬝ᵥ b)⁻¹ * (mseS ^ 2 / ∫ ω, s ω ^ 2 ∂μ)) / E₀ := by ring
    rwa [hrew]
  exact ⟨hs_pos, hlow_nn, hlow_le_opt, hopt_le_one, hleast, habs_red, hgreatest, hrel_red⟩

/-- Bias-variance form of the relative error reduction in Theorem 4.2 (Subsection 4.1,
`ex_article.tex:421-426`). -/
theorem simple_operator_augmentation_bias_variance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) μ)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hle : expectedMatrix μ Ahat ≤ A)
    {b : ι → ℝ} (hb : b ≠ 0) :
    let Khat : Ω → Matrix ι ι ℝ := fun ω ↦ (b ⬝ᵥ b)⁻¹ • (Matrix.vecMulVec b b * (Ahat ω)⁻¹)
    let s : Ω → ℝ := fun ω ↦ b ⬝ᵥ (Ahat ω)⁻¹ *ᵥ b
    let s₀ : ℝ := b ⬝ᵥ A⁻¹ *ᵥ b
    let mseSNorm : ℝ :=
      ∫ ω, (s ω / Real.sqrt (b ⬝ᵥ b) - s₀ / Real.sqrt (b ⬝ᵥ b)) ^ 2 ∂μ
    let β_opt : ℝ := optAugFacFixed μ Ahat Khat A 1 b
    let E₀ : ℝ := fixedRhsError μ Ahat Khat A 1 0 b
    ((Var[s; μ] + ((∫ ω, s ω ∂μ) - s₀) ^ 2) / ∫ ω, s ω ^ 2 ∂μ) * (mseSNorm / E₀) ≤
      (E₀ - fixedRhsError μ Ahat Khat A 1 β_opt b) / E₀ := by
  intro Khat s s₀ mseSNorm β_opt E₀
  have hmain := simple_operator_augmentation hA hAhat_ae hAhat_int hAhat_inv_memLp hle hb
  have hbv := mse_eq_variance_add_bias_sq (memLp_dotProduct_mulVec hAhat_inv_memLp b) s₀
  rw [← hbv]
  exact hmain.2.2.2.2.2.2.2

end SimpleAugmentation

end Papers.arxiv_2010_09656
