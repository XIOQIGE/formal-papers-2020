module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Cockayne, Ilse C. F. Ipsen, Chris J.
   Oates, Tim W. Reid, "Probabilistic Iterative Methods for Linear Systems", arXiv:2012.12615
   (v1), https://arxiv.org/abs/2012.12615v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FinCases

/-!
# Block Matrix Range and Kernel Identities for Partitioned Factorizations

This module formalizes the nonsingular matrix range-and-kernel invariance lemmas and the
block-partitioned matrix algebra (`partitionCols`, `partitionDiag`, `partitionRows`) underlying
Appendix A of Cockayne, Ipsen, Oates, and Reid (`arXiv:2012.12615v1`,
`supplement_text.tex`, lines 8–26), proved under standard Lean
axioms:

1. **Kernel and range invariance under multiplication by nonsingular matrices**:
   - `ker_mulVecLin_mul_of_isUnit`: left-multiplication of `W : Matrix n m ℝ` by a nonsingular
     square matrix `Y : Matrix n n ℝ` (`IsUnit Y`) preserves the null space
     `LinearMap.ker (Y * W).mulVecLin = LinearMap.ker W.mulVecLin`.
   - `range_mulVecLin_mul_of_isUnit`: right-multiplication of `Y : Matrix n m ℝ` by a nonsingular
     square matrix `W : Matrix m m ℝ` (`IsUnit W`) preserves the column space
     `LinearMap.range (Y * W).mulVecLin = LinearMap.range Y.mulVecLin`.
2. **Partitioned block factorizations, range and kernel identities, and counterexample**:
   - Column-block concatenation `partitionCols`
     ($\begin{bmatrix} \mathbf{Y}_1 & \mathbf{Y}_2 \end{bmatrix}$), upper-left block embedding
     `partitionDiag`
     ($\begin{bmatrix} \mathbf{\Omega}_{11} & \mathbf{0} \\ \mathbf{0} & \mathbf{0} \end{bmatrix}$),
     and row-block concatenation `partitionRows`
     ($\begin{bmatrix} \mathbf{W}_1^\top \\ \mathbf{W}_2^\top \end{bmatrix}$).
   - Fundamental block identities `partitionCols_mul_partitionDiag_mul_partitionRows`
     ($\mathbf{Y}\mathbf{\Omega}\mathbf{W} = \mathbf{Y}_1\mathbf{\Omega}_{11}\mathbf{W}_1^\top$),
     `partitionDiag_pow` ($\mathbf{\Omega}^m = \mathrm{diag}(\mathbf{\Omega}_{11}^m, \mathbf{0})$
     for $m \ge 1$), `partitionRows_mul_partitionCols_eq_one_iff`, and
     `partitionCols_mul_partitionRows`.
   - Range identities `range_partitionCols_mul_partitionDiag_mul_partitionRows` and
     `range_partition_of_isUnit`:
     $\mathrm{range}(\mathbf{Y}\mathbf{\Omega}\mathbf{W}) = \mathrm{range}(\mathbf{Y}_1)$ whenever
     $\mathbf{\Omega}_{11}$ is nonsingular and $\mathbf{W}_1^\top$ is surjective (in particular
     when $\mathbf{W}$ is nonsingular).
   - Kernel identities `ker_partitionCols_mul_partitionDiag_mul_partitionRows`,
     `ker_similarity_partition_eq_range_Y2`, `ker_transpose_similarity_partition_eq_range_W2`, and
     `ker_orthogonal_partition_eq_range_W2`: under similarity partitioning
     $\mathbf{W} = \mathbf{Y}^{-1}$,
     $\ker(\mathbf{Y}\mathbf{\Omega}\mathbf{W}) = \mathrm{range}(\mathbf{Y}_2)$ and
     $\ker((\mathbf{Y}\mathbf{\Omega}\mathbf{W})^\top) = \mathrm{range}(\mathbf{W}_2)$, whereas
     under orthogonal partitioning $\mathbf{W}^\top = \mathbf{W}^{-1}$,
     $\ker(\mathbf{Y}\mathbf{\Omega}\mathbf{W}) = \mathrm{range}(\mathbf{W}_2)$.
   - `exists_counterexample_lemma_diagRange_untransposed`: explicit $2 \times 2$ counterexample on
     `Fin 1 ⊕ Fin 1` with $\mathbf{W} = \mathbf{Y}^{-1}$, $\mathbf{\Omega}_{11} = \mathbf{I}_1$,
     and nonzero diagonal $\mathbf{\Omega}$ satisfying all stated assumptions of
      for which
     $\ker(\mathbf{Y}\mathbf{\Omega}\mathbf{W}) \neq \mathrm{range}(\mathbf{W}_2)$.

## Source correspondence

- `supplement_text.tex` (`arXiv:2012.12615v1`, Appendix A
  , lines 8–26):
  -  (`supplement_text.tex:8–11`):
    `ker_mulVecLin_mul_of_isUnit`, `range_mulVecLin_mul_of_isUnit`.
  -  (`supplement_text.tex:13–26`):
    `partitionCols`, `partitionDiag`, `partitionRows`,
    `partitionCols_mul_partitionDiag_mul_partitionRows`,
    `range_partitionCols_mul_partitionDiag_mul_partitionRows`, `range_partition_of_isUnit`,
    `ker_partitionCols_mul_partitionDiag_mul_partitionRows`,
    `ker_similarity_partition_eq_range_Y2`, `ker_transpose_similarity_partition_eq_range_W2`,
    `ker_orthogonal_partition_eq_range_W2`, `exists_counterexample_lemma_diagRange_untransposed`.

## Statement Notes

- **Statement note in  (`supplement_text.tex:13–26` in
  `arXiv:2012.12615v1`)**:
  The lemma states for partitioned nonsingular matrices
  $\mathbf{Y} = \begin{bmatrix} \mathbf{Y}_1 & \mathbf{Y}_2 \end{bmatrix}$ and
  $\mathbf{W} = \begin{bmatrix} \mathbf{W}_1^\top \\ \mathbf{W}_2^\top \end{bmatrix}$ and diagonal
  $\mathbf{\Omega} = \mathrm{diag}(\mathbf{\Omega}_{11}, \mathbf{0})$ that
  $\mathrm{range}(\mathbf{Y}\mathbf{\Omega}\mathbf{W}) = \mathrm{range}(\mathbf{Y}_1)$ and
  $\ker(\mathbf{Y}\mathbf{\Omega}\mathbf{W}) = \mathrm{range}(\mathbf{W}_2)$, omitting
  nonsingularity of $\mathbf{\Omega}_{11}$ and omitting either orthogonality of $\mathbf{W}$ or
  transposition in the kernel claim. Under similarity partitioning $\mathbf{W} = \mathbf{Y}^{-1}$
  (`supplement_text.tex:72, 95`), $\ker(\mathbf{Y}\mathbf{\Omega}\mathbf{W}) =
  \mathrm{range}(\mathbf{Y}_2)$ while $\ker((\mathbf{Y}\mathbf{\Omega}\mathbf{W})^\top) =
  \mathrm{range}(\mathbf{W}_2)$ (the transposed form actually used in ,
  `supplement_text.tex:78`). Both repaired identities and the $2 \times 2$ counterexample
  `exists_counterexample_lemma_diagRange_untransposed` are proved below.
-/

public section

namespace Papers.arxiv_2012_12615

open Matrix

private lemma isUnit_transpose_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) : IsUnit Mᵀ := by
  obtain ⟨u, rfl⟩ := hM
  exact ⟨⟨(u : Matrix α α ℝ)ᵀ, ((u⁻¹ : Units (Matrix α α ℝ)) : Matrix α α ℝ)ᵀ,
    by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩, rfl⟩

/-! ### 1. Kernel and range invariance under nonsingular matrix multiplication -/

section NonsingularMul

variable {n m : Type*}

/-- Left-multiplication of `W : Matrix n m ℝ` by a nonsingular square matrix `Y : Matrix n n ℝ`
preserves the kernel of the associated linear map. -/
theorem ker_mulVecLin_mul_of_isUnit [Fintype n] [DecidableEq n] [Fintype m]
    {Y : Matrix n n ℝ} (hY : IsUnit Y) (W : Matrix n m ℝ) :
    LinearMap.ker (Y * W).mulVecLin = LinearMap.ker W.mulVecLin := by
  obtain ⟨u, rfl⟩ := hY
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
  have h' := congrArg (↑u⁻¹ : Matrix n n ℝ).mulVec h
  simpa [mulVec_mulVec] using h'

/-- Right-multiplication of `Y : Matrix n m ℝ` by a nonsingular square matrix `W : Matrix m m ℝ`
preserves the range of the associated linear map. -/
theorem range_mulVecLin_mul_of_isUnit [Fintype m] [DecidableEq m]
    (Y : Matrix n m ℝ) {W : Matrix m m ℝ} (hW : IsUnit W) :
    LinearMap.range (Y * W).mulVecLin = LinearMap.range Y.mulVecLin := by
  obtain ⟨u, rfl⟩ := hW
  ext y
  simp only [LinearMap.mem_range, mulVecLin_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨(u : Matrix m m ℝ) *ᵥ x, by simpa [mulVec_mulVec] using hx⟩, ?_⟩
  rintro ⟨z, rfl⟩
  refine ⟨(↑u⁻¹ : Matrix m m ℝ) *ᵥ z, ?_⟩
  simp [mulVec_mulVec, Matrix.mul_assoc]

/-- If `f : V →ₗ[ℝ] W` and `g : U →ₗ[ℝ] V` is surjective, then `LinearMap.range (f ∘ₗ g) =
LinearMap.range f`. -/
theorem range_comp_of_surjective {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) {g : U →ₗ[ℝ] V} (hg : Function.Surjective g) :
    LinearMap.range (f ∘ₗ g) = LinearMap.range f := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.comp_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨g x, hx⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hg v
  exact ⟨x, hv⟩

/-- If `f : V →ₗ[ℝ] W` is injective and `g : U →ₗ[ℝ] V`, then `LinearMap.ker (f ∘ₗ g) =
LinearMap.ker g`. -/
theorem ker_comp_of_injective {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {f : V →ₗ[ℝ] W} (hf : Function.Injective f) (g : U →ₗ[ℝ] V) :
    LinearMap.ker (f ∘ₗ g) = LinearMap.ker g := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun h ↦ hf (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

/-- If `L * A = 1`, then `A.mulVecLin` is injective. -/
theorem injective_mulVecLin_of_mul_eq_one [Fintype n] [Fintype m] [DecidableEq m]
    {L : Matrix m n ℝ} {A : Matrix n m ℝ} (hLA : L * A = 1) :
    Function.Injective A.mulVecLin := by
  intro x y hxy
  have h := congrArg L.mulVec hxy
  simpa [mulVec_mulVec, hLA] using h

/-- If `A * R = 1`, then `A.mulVecLin` is surjective. -/
theorem surjective_mulVecLin_of_mul_eq_one [Finite n] [DecidableEq n] [Fintype m]
    {A : Matrix n m ℝ} {R : Matrix m n ℝ} (hAR : A * R = 1) :
    Function.Surjective A.mulVecLin := by
  have := Fintype.ofFinite n
  intro y
  refine ⟨R *ᵥ y, ?_⟩
  simp [mulVec_mulVec, hAR]

end NonsingularMul

/-! ### 2. Partitioned block matrices and multiplication identities -/

section PartitionedMatrices

variable {n m ι₁ ι₂ : Type*}

/-- Horizontal column-block concatenation
$\begin{bmatrix} \mathbf{Y}_1 & \mathbf{Y}_2 \end{bmatrix}$ of `Y₁ : Matrix n ι₁ ℝ` and
`Y₂ : Matrix n ι₂ ℝ` into `Matrix n (ι₁ ⊕ ι₂) ℝ`. -/
def partitionCols (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) : Matrix n (ι₁ ⊕ ι₂) ℝ :=
  Matrix.of fun i j ↦ Sum.casesOn j (Y₁ i) (Y₂ i)

/-- Definitional unfolding of `partitionCols`. -/
theorem partitionCols_def (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) :
    partitionCols Y₁ Y₂ = Matrix.of fun i j ↦ Sum.casesOn j (Y₁ i) (Y₂ i) := by
  rfl

/-- Left-block entry of `partitionCols`. -/
@[simp]
theorem partitionCols_apply_inl (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) (i : n) (j : ι₁) :
    partitionCols Y₁ Y₂ i (Sum.inl j) = Y₁ i j := by
  rfl

/-- Right-block entry of `partitionCols`. -/
@[simp]
theorem partitionCols_apply_inr (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) (i : n) (j : ι₂) :
    partitionCols Y₁ Y₂ i (Sum.inr j) = Y₂ i j := by
  rfl

/-- Block-diagonal embedding $\begin{bmatrix} \mathbf{\Omega}_{11} & \mathbf{0} \\
\mathbf{0} & \mathbf{0} \end{bmatrix}$ of `Ω₁₁ : Matrix ι₁ ι₁ ℝ` into
`Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ` with zero complementary blocks. -/
def partitionDiag (Ω₁₁ : Matrix ι₁ ι₁ ℝ) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  Matrix.fromBlocks Ω₁₁ 0 0 0

/-- Definitional unfolding of `partitionDiag`. -/
theorem partitionDiag_def (Ω₁₁ : Matrix ι₁ ι₁ ℝ) :
    partitionDiag (ι₂ := ι₂) Ω₁₁ = Matrix.fromBlocks Ω₁₁ 0 0 0 := by
  rfl

/-- Upper-left block entry of `partitionDiag`. -/
@[simp]
theorem partitionDiag_apply_inl_inl (Ω₁₁ : Matrix ι₁ ι₁ ℝ) (i j : ι₁) :
    partitionDiag (ι₂ := ι₂) Ω₁₁ (Sum.inl i) (Sum.inl j) = Ω₁₁ i j := by
  rfl

/-- Upper-right zero block entry of `partitionDiag`. -/
@[simp]
theorem partitionDiag_apply_inl_inr (Ω₁₁ : Matrix ι₁ ι₁ ℝ) (i : ι₁) (j : ι₂) :
    partitionDiag (ι₂ := ι₂) Ω₁₁ (Sum.inl i) (Sum.inr j) = 0 := by
  rfl

/-- Lower-left zero block entry of `partitionDiag`. -/
@[simp]
theorem partitionDiag_apply_inr_inl (Ω₁₁ : Matrix ι₁ ι₁ ℝ) (i : ι₂) (j : ι₁) :
    partitionDiag (ι₂ := ι₂) Ω₁₁ (Sum.inr i) (Sum.inl j) = 0 := by
  rfl

/-- Lower-right zero block entry of `partitionDiag`. -/
@[simp]
theorem partitionDiag_apply_inr_inr (Ω₁₁ : Matrix ι₁ ι₁ ℝ) (i j : ι₂) :
    partitionDiag (ι₂ := ι₂) Ω₁₁ (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- Transpose of `partitionDiag Ω₁₁`. -/
@[simp]
theorem transpose_partitionDiag (Ω₁₁ : Matrix ι₁ ι₁ ℝ) :
    (partitionDiag (ι₂ := ι₂) Ω₁₁)ᵀ = partitionDiag (ι₂ := ι₂) Ω₁₁ᵀ := by
  simp [partitionDiag, fromBlocks_transpose]

/-- `partitionDiag Ω₁₁` is a diagonal matrix if and only if `Ω₁₁` is a diagonal matrix. -/
@[simp]
theorem isDiag_partitionDiag_iff (Ω₁₁ : Matrix ι₁ ι₁ ℝ) :
    (partitionDiag (ι₂ := ι₂) Ω₁₁).IsDiag ↔ Ω₁₁.IsDiag := by
  refine ⟨fun h i j hij ↦ @h (Sum.inl i) (Sum.inl j) (by simpa using hij), fun h i j hij ↦ ?_⟩
  rcases i with i | i <;> rcases j with j | j
  · exact h (by simpa using hij)
  · rfl
  · rfl
  · rfl

/-- Vertical row-block concatenation $\begin{bmatrix} \mathbf{W}_1^\top \\
\mathbf{W}_2^\top \end{bmatrix}$ of the transposes of `W₁ : Matrix n ι₁ ℝ` and `W₂ : Matrix n ι₂ ℝ`
into `Matrix (ι₁ ⊕ ι₂) n ℝ`. -/
def partitionRows (W₁ : Matrix n ι₁ ℝ) (W₂ : Matrix n ι₂ ℝ) : Matrix (ι₁ ⊕ ι₂) n ℝ :=
  (partitionCols W₁ W₂)ᵀ

/-- Definitional unfolding of `partitionRows`. -/
theorem partitionRows_def (W₁ : Matrix n ι₁ ℝ) (W₂ : Matrix n ι₂ ℝ) :
    partitionRows W₁ W₂ = (partitionCols W₁ W₂)ᵀ := by
  rfl

/-- Top-block entry of `partitionRows`. -/
@[simp]
theorem partitionRows_apply_inl (W₁ : Matrix n ι₁ ℝ) (W₂ : Matrix n ι₂ ℝ) (i : ι₁) (j : n) :
    partitionRows W₁ W₂ (Sum.inl i) j = W₁ j i := by
  rfl

/-- Bottom-block entry of `partitionRows`. -/
@[simp]
theorem partitionRows_apply_inr (W₁ : Matrix n ι₁ ℝ) (W₂ : Matrix n ι₂ ℝ) (i : ι₂) (j : n) :
    partitionRows W₁ W₂ (Sum.inr i) j = W₂ j i := by
  rfl

/-- Transpose of `partitionRows W₁ W₂`. -/
@[simp]
theorem transpose_partitionRows (W₁ : Matrix n ι₁ ℝ) (W₂ : Matrix n ι₂ ℝ) :
    (partitionRows W₁ W₂)ᵀ = partitionCols W₁ W₂ := by
  rfl

/-- Transpose of `partitionCols Y₁ Y₂`. -/
@[simp]
theorem transpose_partitionCols (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) :
    (partitionCols Y₁ Y₂)ᵀ = partitionRows Y₁ Y₂ := by
  rfl

/-- Multiplying two upper-left block-diagonal matrices `partitionDiag Ω₁₁` and `partitionDiag Ω₁₁'`
multiplies their upper-left blocks. -/
@[simp]
theorem partitionDiag_mul_partitionDiag [Fintype ι₁] [Fintype ι₂]
    (Ω₁₁ Ω₁₁' : Matrix ι₁ ι₁ ℝ) :
    partitionDiag (ι₂ := ι₂) Ω₁₁ * partitionDiag (ι₂ := ι₂) Ω₁₁' =
      partitionDiag (ι₂ := ι₂) (Ω₁₁ * Ω₁₁') := by
  simp [partitionDiag, fromBlocks_multiply]

/-- For every positive exponent `m > 0`, the `m`-th power of `partitionDiag Ω₁₁` is
`partitionDiag (Ω₁₁ ^ m)`. -/
theorem partitionDiag_pow [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (Ω₁₁ : Matrix ι₁ ι₁ ℝ) {m : ℕ} (hm : 0 < m) :
    (partitionDiag (ι₂ := ι₂) Ω₁₁) ^ m = partitionDiag (ι₂ := ι₂) (Ω₁₁ ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (partitionDiag Ω₁₁) (k + 1), ih (Nat.succ_pos k),
      partitionDiag_mul_partitionDiag, ← pow_succ]

/-- Right-multiplying `partitionCols Y₁ Y₂` by `partitionDiag Ω₁₁` zeroes out the second column
block and multiplies the first by `Ω₁₁`. -/
@[simp]
theorem partitionCols_mul_partitionDiag [Fintype ι₁] [Fintype ι₂]
    (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) (Ω₁₁ : Matrix ι₁ ι₁ ℝ) :
    partitionCols Y₁ Y₂ * partitionDiag (ι₂ := ι₂) Ω₁₁ =
      partitionCols (Y₁ * Ω₁₁) (0 : Matrix n ι₂ ℝ) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Multiplying `partitionCols Y₁ Y₂` by `partitionRows W₁ W₂` expands to the sum of outer block
products `Y₁ * W₁ᵀ + Y₂ * W₂ᵀ`. -/
theorem partitionCols_mul_partitionRows [Fintype ι₁] [Fintype ι₂]
    (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) (W₁ : Matrix m ι₁ ℝ) (W₂ : Matrix m ι₂ ℝ) :
    partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = Y₁ * W₁ᵀ + Y₂ * W₂ᵀ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- The triple partitioned product
$\begin{bmatrix} \mathbf{Y}_1 & \mathbf{Y}_2 \end{bmatrix}
\begin{bmatrix} \mathbf{\Omega}_{11} & \mathbf{0} \\ \mathbf{0} & \mathbf{0} \end{bmatrix}
\begin{bmatrix} \mathbf{W}_1^\top \\ \mathbf{W}_2^\top \end{bmatrix}$
collapses to $\mathbf{Y}_1 \mathbf{\Omega}_{11} \mathbf{W}_1^\top$. -/
theorem partitionCols_mul_partitionDiag_mul_partitionRows [Fintype ι₁] [Fintype ι₂]
    (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) (Ω₁₁ : Matrix ι₁ ι₁ ℝ)
    (W₁ : Matrix m ι₁ ℝ) (W₂ : Matrix m ι₂ ℝ) :
    partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂ = Y₁ * Ω₁₁ * W₁ᵀ := by
  rw [partitionCols_mul_partitionDiag, partitionCols_mul_partitionRows, Matrix.zero_mul, add_zero]

/-- Multiplying `partitionRows W₁ W₂` by `partitionCols Y₁ Y₂` produces the `2 × 2` block matrix
`Matrix.fromBlocks (W₁ᵀ * Y₁) (W₁ᵀ * Y₂) (W₂ᵀ * Y₁) (W₂ᵀ * Y₂)`. -/
theorem partitionRows_mul_partitionCols [Fintype n]
    (W₁ : Matrix n ι₁ ℝ) (W₂ : Matrix n ι₂ ℝ) (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) :
    partitionRows W₁ W₂ * partitionCols Y₁ Y₂ =
      Matrix.fromBlocks (W₁ᵀ * Y₁) (W₁ᵀ * Y₂) (W₂ᵀ * Y₁) (W₂ᵀ * Y₂) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

/-- Biorthogonality characterization of `partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1` in terms of
the four block products `W₁ᵀ * Y₁ = 1`, `W₁ᵀ * Y₂ = 0`, `W₂ᵀ * Y₁ = 0`, and `W₂ᵀ * Y₂ = 1`. -/
theorem partitionRows_mul_partitionCols_eq_one_iff [Fintype n] [DecidableEq ι₁] [DecidableEq ι₂]
    (W₁ : Matrix n ι₁ ℝ) (W₂ : Matrix n ι₂ ℝ) (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) :
    partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1 ↔
      W₁ᵀ * Y₁ = 1 ∧ W₁ᵀ * Y₂ = 0 ∧ W₂ᵀ * Y₁ = 0 ∧ W₂ᵀ * Y₂ = 1 := by
  rw [partitionRows_mul_partitionCols, ← fromBlocks_one, fromBlocks_inj]

/-- Action of `partitionCols Y₁ Y₂` on a block vector `Sum.elim v₁ v₂`. -/
@[simp]
theorem partitionCols_mulVec_sumElim [Fintype ι₁] [Fintype ι₂]
    (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) (v₁ : ι₁ → ℝ) (v₂ : ι₂ → ℝ) :
    partitionCols Y₁ Y₂ *ᵥ Sum.elim v₁ v₂ = Y₁ *ᵥ v₁ + Y₂ *ᵥ v₂ := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Action of `partitionRows W₁ W₂` on a vector `x : n → ℝ`. -/
@[simp]
theorem partitionRows_mulVec [Fintype n]
    (W₁ : Matrix n ι₁ ℝ) (W₂ : Matrix n ι₂ ℝ) (x : n → ℝ) :
    partitionRows W₁ W₂ *ᵥ x = Sum.elim (W₁ᵀ *ᵥ x) (W₂ᵀ *ᵥ x) := by
  ext (i | i) <;> simp [mulVec, dotProduct]

end PartitionedMatrices

/-! ### 3. Range and kernel identities for partitioned matrix products and counterexample -/

section PartitionRangeKernel

variable {n m ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]

/-- If `IsUnit Ω₁₁` and `W₁ᵀ.mulVecLin` is surjective, then the column space of
`partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂` equals the column space of `Y₁`. -/
theorem range_partitionCols_mul_partitionDiag_mul_partitionRows [Fintype m]
    (Y₁ : Matrix n ι₁ ℝ) (Y₂ : Matrix n ι₂ ℝ) {Ω₁₁ : Matrix ι₁ ι₁ ℝ}
    {W₁ : Matrix m ι₁ ℝ} (W₂ : Matrix m ι₂ ℝ)
    (hΩ : IsUnit Ω₁₁) (hW₁ : Function.Surjective W₁ᵀ.mulVecLin) :
    LinearMap.range (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂).mulVecLin =
      LinearMap.range Y₁.mulVecLin := by
  rw [partitionCols_mul_partitionDiag_mul_partitionRows, mulVecLin_mul,
    range_comp_of_surjective _ hW₁, range_mulVecLin_mul_of_isUnit Y₁ hΩ]

/-- If `partitionRows W₁ W₂` is a unit in `Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ`, then `W₁ᵀ.mulVecLin`
is surjective. -/
theorem surjective_transpose_mulVecLin_of_isUnit_partitionRows [DecidableEq ι₂]
    {W₁ : Matrix (ι₁ ⊕ ι₂) ι₁ ℝ} {W₂ : Matrix (ι₁ ⊕ ι₂) ι₂ ℝ}
    (hW : IsUnit (partitionRows W₁ W₂)) :
    Function.Surjective W₁ᵀ.mulVecLin := by
  obtain ⟨u, hu⟩ := hW
  intro v₁
  refine ⟨(↑u⁻¹ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) *ᵥ Sum.elim v₁ 0, ?_⟩
  have hmul : partitionRows W₁ W₂ *ᵥ
      ((↑u⁻¹ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) *ᵥ Sum.elim v₁ 0) = Sum.elim v₁ 0 := by
    rw [← hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [partitionRows_mulVec] at hmul
  ext i
  exact congrFun (congrArg (fun f ↦ f ∘ Sum.inl) hmul) i

/-- If `partitionCols Y₁ Y₂` is a unit in `Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ`, then `Y₁.mulVecLin`
is injective. -/
theorem injective_mulVecLin_of_isUnit_partitionCols [DecidableEq ι₂]
    {Y₁ : Matrix (ι₁ ⊕ ι₂) ι₁ ℝ} {Y₂ : Matrix (ι₁ ⊕ ι₂) ι₂ ℝ}
    (hY : IsUnit (partitionCols Y₁ Y₂)) :
    Function.Injective Y₁.mulVecLin := by
  obtain ⟨u, hu⟩ := hY
  intro v₁ v₂ hv
  have hmul : partitionCols Y₁ Y₂ *ᵥ Sum.elim v₁ (0 : ι₂ → ℝ) =
      partitionCols Y₁ Y₂ *ᵥ Sum.elim v₂ (0 : ι₂ → ℝ) := by
    simp at hv
    simp [hv]
  have hinj : Sum.elim v₁ (0 : ι₂ → ℝ) = Sum.elim v₂ (0 : ι₂ → ℝ) := by
    have h' := congrArg (↑u⁻¹ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ).mulVec hmul
    simpa [← hu, mulVec_mulVec] using h'
  ext i
  exact congrFun (congrArg (fun f ↦ f ∘ Sum.inl) hinj) i

/-- Range identity for square partitioned matrices: when `Ω₁₁` and `partitionRows W₁ W₂` are
nonsingular, the range of `partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂` is
`LinearMap.range Y₁.mulVecLin`. -/
theorem range_partition_of_isUnit [DecidableEq ι₂]
    (Y₁ : Matrix (ι₁ ⊕ ι₂) ι₁ ℝ) (Y₂ : Matrix (ι₁ ⊕ ι₂) ι₂ ℝ)
    {Ω₁₁ : Matrix ι₁ ι₁ ℝ} {W₁ : Matrix (ι₁ ⊕ ι₂) ι₁ ℝ} {W₂ : Matrix (ι₁ ⊕ ι₂) ι₂ ℝ}
    (hΩ : IsUnit Ω₁₁) (hW : IsUnit (partitionRows W₁ W₂)) :
    LinearMap.range (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂).mulVecLin =
      LinearMap.range Y₁.mulVecLin :=
  range_partitionCols_mul_partitionDiag_mul_partitionRows Y₁ Y₂ W₂ hΩ
    (surjective_transpose_mulVecLin_of_isUnit_partitionRows hW)

/-- If `IsUnit Ω₁₁` and `Y₁.mulVecLin` is injective, then the kernel of
`partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂` equals
`LinearMap.ker W₁ᵀ.mulVecLin`. -/
theorem ker_partitionCols_mul_partitionDiag_mul_partitionRows [Fintype m]
    {Y₁ : Matrix n ι₁ ℝ} (Y₂ : Matrix n ι₂ ℝ) {Ω₁₁ : Matrix ι₁ ι₁ ℝ}
    (W₁ : Matrix m ι₁ ℝ) (W₂ : Matrix m ι₂ ℝ)
    (hΩ : IsUnit Ω₁₁) (hY₁ : Function.Injective Y₁.mulVecLin) :
    LinearMap.ker (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂).mulVecLin =
      LinearMap.ker W₁ᵀ.mulVecLin := by
  rw [partitionCols_mul_partitionDiag_mul_partitionRows, Matrix.mul_assoc, mulVecLin_mul,
    ker_comp_of_injective hY₁, ker_mulVecLin_mul_of_isUnit hΩ]

/-- Under similarity partitioning `partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1` and
`partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = 1` with `IsUnit Ω₁₁`, the kernel of
`partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂` equals
`LinearMap.range Y₂.mulVecLin`. -/
theorem ker_similarity_partition_eq_range_Y2 [Fintype n] [DecidableEq n] [DecidableEq ι₂]
    {Y₁ : Matrix n ι₁ ℝ} {Y₂ : Matrix n ι₂ ℝ} {Ω₁₁ : Matrix ι₁ ι₁ ℝ}
    {W₁ : Matrix n ι₁ ℝ} {W₂ : Matrix n ι₂ ℝ}
    (hWY : partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1)
    (hYW : partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = 1)
    (hΩ : IsUnit Ω₁₁) :
    LinearMap.ker (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂).mulVecLin =
      LinearMap.range Y₂.mulVecLin := by
  obtain ⟨hW₁Y₁, hW₁Y₂, _, _⟩ := (partitionRows_mul_partitionCols_eq_one_iff W₁ W₂ Y₁ Y₂).mp hWY
  have hsum : Y₁ * W₁ᵀ + Y₂ * W₂ᵀ = 1 := by
    rwa [← partitionCols_mul_partitionRows]
  rw [ker_partitionCols_mul_partitionDiag_mul_partitionRows Y₂ W₁ W₂ hΩ
    (injective_mulVecLin_of_mul_eq_one hW₁Y₁)]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, mulVecLin_apply]
  constructor
  · intro hx
    refine ⟨W₂ᵀ *ᵥ x, ?_⟩
    calc
      Y₂ *ᵥ (W₂ᵀ *ᵥ x) = Y₁ *ᵥ (W₁ᵀ *ᵥ x) + Y₂ *ᵥ (W₂ᵀ *ᵥ x) := by rw [hx, mulVec_zero, zero_add]
      _ = (Y₁ * W₁ᵀ + Y₂ * W₂ᵀ) *ᵥ x := by simp [add_mulVec, mulVec_mulVec]
      _ = x := by rw [hsum, one_mulVec]
  · rintro ⟨v, rfl⟩
    rw [mulVec_mulVec, hW₁Y₂, zero_mulVec]

/-- Under similarity partitioning `partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1` and
`partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = 1` with `IsUnit Ω₁₁`, the kernel of the transposed
product `(partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂)ᵀ` equals
`LinearMap.range W₂.mulVecLin`. -/
theorem ker_transpose_similarity_partition_eq_range_W2 [Fintype n] [DecidableEq n] [DecidableEq ι₂]
    {Y₁ : Matrix n ι₁ ℝ} {Y₂ : Matrix n ι₂ ℝ} {Ω₁₁ : Matrix ι₁ ι₁ ℝ}
    {W₁ : Matrix n ι₁ ℝ} {W₂ : Matrix n ι₂ ℝ}
    (hWY : partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1)
    (hYW : partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = 1)
    (hΩ : IsUnit Ω₁₁) :
    LinearMap.ker (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂)ᵀ.mulVecLin =
      LinearMap.range W₂.mulVecLin := by
  have htrans : (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂)ᵀ =
      partitionCols W₁ W₂ * partitionDiag Ω₁₁ᵀ * partitionRows Y₁ Y₂ := by
    simp only [transpose_mul, transpose_partitionRows, transpose_partitionDiag,
      transpose_partitionCols, Matrix.mul_assoc]
  have hYW' : partitionRows Y₁ Y₂ * partitionCols W₁ W₂ = 1 := by
    have h := congrArg Matrix.transpose hWY
    simpa using h
  have hWY' : partitionCols W₁ W₂ * partitionRows Y₁ Y₂ = 1 := by
    have h := congrArg Matrix.transpose hYW
    simpa using h
  rw [htrans]
  exact ker_similarity_partition_eq_range_Y2 hYW' hWY' (isUnit_transpose_of_isUnit hΩ)

/-- Under orthogonal row partitioning `partitionRows W₁ W₂ * partitionCols W₁ W₂ = 1` and
`partitionCols W₁ W₂ * partitionRows W₁ W₂ = 1`, if `Y₁.mulVecLin` is injective and `IsUnit Ω₁₁`,
then the kernel of `partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂` equals
`LinearMap.range W₂.mulVecLin`. -/
theorem ker_orthogonal_partition_eq_range_W2 [Fintype m] [DecidableEq m] [DecidableEq ι₂]
    {Y₁ : Matrix n ι₁ ℝ} (Y₂ : Matrix n ι₂ ℝ) {Ω₁₁ : Matrix ι₁ ι₁ ℝ}
    {W₁ : Matrix m ι₁ ℝ} {W₂ : Matrix m ι₂ ℝ}
    (hWtW : partitionRows W₁ W₂ * partitionCols W₁ W₂ = 1)
    (hWWt : partitionCols W₁ W₂ * partitionRows W₁ W₂ = 1)
    (hΩ : IsUnit Ω₁₁) (hY₁ : Function.Injective Y₁.mulVecLin) :
    LinearMap.ker (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂).mulVecLin =
      LinearMap.range W₂.mulVecLin := by
  rw [ker_partitionCols_mul_partitionDiag_mul_partitionRows Y₂ W₁ W₂ hΩ hY₁,
    ← ker_partitionCols_mul_partitionDiag_mul_partitionRows W₂ W₁ W₂ isUnit_one
      (injective_mulVecLin_of_mul_eq_one
        ((partitionRows_mul_partitionCols_eq_one_iff W₁ W₂ W₁ W₂).mp hWtW).1)]
  exact ker_similarity_partition_eq_range_Y2 hWtW hWWt isUnit_one

/-- Explicit $2 \times 2$ counterexample on `Fin 1 ⊕ Fin 1` showing that under the similarity
partitioning $\mathbf{W} = \mathbf{Y}^{-1}$ with nonsingular $\mathbf{Y}$ and $\mathbf{W}$,
nonzero diagonal $\mathbf{\Omega} = \mathrm{diag}(\mathbf{\Omega}_{11}, \mathbf{0})$, and
nonsingular $\mathbf{\Omega}_{11} = \mathbf{I}_1$, the untransposed kernel
$\ker(\mathbf{Y}\mathbf{\Omega}\mathbf{W})$ need not equal $\mathrm{range}(\mathbf{W}_2)$. -/
theorem exists_counterexample_lemma_diagRange_untransposed :
    ∃ (Y₁ Y₂ W₁ W₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) (Ω₁₁ : Matrix (Fin 1) (Fin 1) ℝ),
      partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = 1 ∧
      partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1 ∧
      partitionRows W₁ W₂ = (partitionCols Y₁ Y₂)⁻¹ ∧
      IsUnit (partitionCols Y₁ Y₂) ∧
      IsUnit (partitionRows W₁ W₂) ∧
      (partitionDiag (ι₂ := Fin 1) Ω₁₁).IsDiag ∧
      partitionDiag (ι₂ := Fin 1) Ω₁₁ ≠ 0 ∧
      IsUnit Ω₁₁ ∧
      LinearMap.ker (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂).mulVecLin ≠
        LinearMap.range W₂.mulVecLin := by
  let Y₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ Sum.casesOn i (fun _ ↦ 1) (fun _ ↦ 0)
  let Y₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun _ _ ↦ 1
  let W₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ Sum.casesOn i (fun _ ↦ 1) (fun _ ↦ -1)
  let W₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ Sum.casesOn i (fun _ ↦ 0) (fun _ ↦ 1)
  let Ω₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hYW : partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Y₁, Y₂, W₁, W₂, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWY : partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Y₁, Y₂, W₁, W₂, Matrix.mul_apply, Fintype.sum_sum_type]
  refine ⟨Y₁, Y₂, W₁, W₂, Ω₁₁, hYW, hWY, (Matrix.inv_eq_right_inv hYW).symm,
    ⟨⟨partitionCols Y₁ Y₂, partitionRows W₁ W₂, hYW, hWY⟩, rfl⟩,
    ⟨⟨partitionRows W₁ W₂, partitionCols Y₁ Y₂, hWY, hYW⟩, rfl⟩,
    ?_, ?_, isUnit_one, ?_⟩
  · rw [isDiag_partitionDiag_iff]
    exact isDiag_one
  · intro h0
    have h00 := congr_fun₂ h0 (Sum.inl 0) (Sum.inl 0)
    simp [Ω₁₁] at h00
  · intro h_eq
    let v : Fin 1 ⊕ Fin 1 → ℝ := fun _ ↦ 1
    have hv_ker : v ∈ LinearMap.ker
        (partitionCols Y₁ Y₂ * partitionDiag Ω₁₁ * partitionRows W₁ W₂).mulVecLin := by
      rw [ker_similarity_partition_eq_range_Y2 hWY hYW isUnit_one]
      refine ⟨fun _ ↦ 1, ?_⟩
      ext (i | i) <;> fin_cases i <;> simp [v, Y₂, mulVec, dotProduct]
    rw [h_eq] at hv_ker
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hv_ker
    have h0 := congrFun hc (Sum.inl 0)
    simp [v, W₂, mulVec, dotProduct] at h0

end PartitionRangeKernel

end Papers.arxiv_2012_12615
