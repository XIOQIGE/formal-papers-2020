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

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2012_12615.BlockRangeKernel

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Core Block Similarity Decomposition and Propagated Covariance Subspaces

This module formalizes the core-nilpotent index-`1` similarity block decomposition
(`CoreBlockDecomp`) of semisimple and diagonalizable matrices and the range, kernel, rank, and
projected positive-definiteness identities for propagated Gaussian covariances
$\mathbf{\Sigma}_m = \mathbf{G}^m \mathbf{\Sigma}_0 (\mathbf{G}^m)^\top$ from Appendix A Step 1
and the opening of Step 2 of Cockayne, Ipsen, Oates, and Reid (`arXiv:2012.12615v1`,
`supplement_text.tex`, lines 59–120), proved under standard Lean
axioms.

## Main declarations

- `CoreBlockDecomp`, `CoreBlockDecomp.pow_eq`, `CoreBlockDecomp.range_pow`,
  `CoreBlockDecomp.ker_pow`, `CoreBlockDecomp.ker_transpose_pow`,
  `CoreBlockDecomp.finrank_range_eq`, `CoreBlockDecomp.rank_eq`, `CoreBlockDecomp.card_eq_add`.
- `exists_coreBlockDecomp_of_basis_range`, `exists_coreBlockDecomp_of_disjoint_range_ker`,
  `disjoint_range_ker_of_isSemisimple`, `exists_coreBlockDecomp_of_isSemisimple`,
  `exists_coreBlockDecomp_of_isDiagonalizable`.
- `ker_mul_posDef_mul_transpose`, `range_mul_posDef_mul_transpose`,
  `posDef_transpose_mul_posDef_mul_of_injective`,
  `CoreBlockDecomp.range_pow_mul_posDef_mul_transpose_pow`,
  `CoreBlockDecomp.ker_pow_mul_posDef_mul_transpose_pow`,
  `CoreBlockDecomp.rank_pow_mul_posDef_mul_transpose_pow`,
  `CoreBlockDecomp.exists_isUnit_mul_of_range_eq_cov`,
  `CoreBlockDecomp.posDef_transpose_mul_cov_mul`,
  `CoreBlockDecomp.transpose_mul_pow_eq_zero_of_range_le_ker_cov`,
  `CoreBlockDecomp.exists_basis_matrices_cov`.

## Source correspondence

- `supplement_text.tex` (`arXiv:2012.12615v1`, lines 59–120):
  , , , , and
  .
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

/-! ### 1. Core block similarity decomposition and existence for semisimple matrices -/

section CoreBlockDecompSection

/-- A core block similarity decomposition of `G : Matrix n n ℝ` of rank `r` and nullity `k`,
consisting of partitioned basis blocks `Y₁ : Matrix n (Fin r) ℝ`, `Y₂ : Matrix n (Fin k) ℝ`,
dual basis blocks `W₁ : Matrix n (Fin r) ℝ`, `W₂ : Matrix n (Fin k) ℝ`, and a nonsingular core
block `Ω₁₁ : Matrix (Fin r) (Fin r) ℝ` satisfying `W * Y = 1`, `Y * W = 1`, and
`G = Y₁ * Ω₁₁ * W₁ᵀ`. -/
structure CoreBlockDecomp {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℝ) (r k : ℕ) where
  /-- Basis columns for the range space $\mathbf{Y}_1 \in \mathbb{R}^{n \times r}$. -/
  Y₁ : Matrix n (Fin r) ℝ
  /-- Basis columns for the null space $\mathbf{Y}_2 \in \mathbb{R}^{n \times k}$. -/
  Y₂ : Matrix n (Fin k) ℝ
  /-- Dual range-block columns $\mathbf{W}_1 \in \mathbb{R}^{n \times r}$. -/
  W₁ : Matrix n (Fin r) ℝ
  /-- Dual null-block columns $\mathbf{W}_2 \in \mathbb{R}^{n \times k}$. -/
  W₂ : Matrix n (Fin k) ℝ
  /-- Nonsingular core block $\mathbf{\Omega}_{11} \in \mathbb{R}^{r \times r}$. -/
  Ω₁₁ : Matrix (Fin r) (Fin r) ℝ
  /-- The core block $\mathbf{\Omega}_{11}$ is nonsingular. -/
  isUnit_Ω₁₁ : IsUnit Ω₁₁
  /-- Left inverse relation $\mathbf{W}\mathbf{Y} = \mathbf{I}_{r + k}$. -/
  partitionRows_mul_partitionCols : partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1
  /-- Right inverse relation $\mathbf{Y}\mathbf{W} = \mathbf{I}_n$. -/
  partitionCols_mul_partitionRows : partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = 1
  /-- Core factorization $\mathbf{G} = \mathbf{Y}_1 \mathbf{\Omega}_{11} \mathbf{W}_1^\top$. -/
  matrix_eq : G = Y₁ * Ω₁₁ * W₁ᵀ

namespace CoreBlockDecomp

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ} {r k : ℕ}

/-- Biorthogonality block identity `D.W₁ᵀ * D.Y₁ = 1`. -/
@[simp] theorem transpose_W₁_mul_Y₁ (D : CoreBlockDecomp G r k) : D.W₁ᵀ * D.Y₁ = 1 :=
  ((partitionRows_mul_partitionCols_eq_one_iff D.W₁ D.W₂ D.Y₁ D.Y₂).mp
    D.partitionRows_mul_partitionCols).1

/-- Biorthogonality block identity `D.W₁ᵀ * D.Y₂ = 0`. -/
@[simp] theorem transpose_W₁_mul_Y₂ (D : CoreBlockDecomp G r k) : D.W₁ᵀ * D.Y₂ = 0 :=
  ((partitionRows_mul_partitionCols_eq_one_iff D.W₁ D.W₂ D.Y₁ D.Y₂).mp
    D.partitionRows_mul_partitionCols).2.1

/-- Biorthogonality block identity `D.W₂ᵀ * D.Y₁ = 0`. -/
@[simp] theorem transpose_W₂_mul_Y₁ (D : CoreBlockDecomp G r k) : D.W₂ᵀ * D.Y₁ = 0 :=
  ((partitionRows_mul_partitionCols_eq_one_iff D.W₁ D.W₂ D.Y₁ D.Y₂).mp
    D.partitionRows_mul_partitionCols).2.2.1

/-- Biorthogonality block identity `D.W₂ᵀ * D.Y₂ = 1`. -/
@[simp] theorem transpose_W₂_mul_Y₂ (D : CoreBlockDecomp G r k) : D.W₂ᵀ * D.Y₂ = 1 :=
  ((partitionRows_mul_partitionCols_eq_one_iff D.W₁ D.W₂ D.Y₁ D.Y₂).mp
    D.partitionRows_mul_partitionCols).2.2.2

/-- Transposed biorthogonality block identity `D.Y₁ᵀ * D.W₁ = 1`. -/
@[simp] theorem transpose_Y₁_mul_W₁ (D : CoreBlockDecomp G r k) : D.Y₁ᵀ * D.W₁ = 1 := by
  rw [← transpose_transpose D.W₁, ← transpose_mul, D.transpose_W₁_mul_Y₁, transpose_one]
/-- Transposed biorthogonality block identity `D.Y₁ᵀ * D.W₂ = 0`. -/
@[simp] theorem transpose_Y₁_mul_W₂ (D : CoreBlockDecomp G r k) : D.Y₁ᵀ * D.W₂ = 0 := by
  rw [← transpose_transpose D.W₂, ← transpose_mul, D.transpose_W₂_mul_Y₁, transpose_zero]
/-- Transposed biorthogonality block identity `D.Y₂ᵀ * D.W₁ = 0`. -/
@[simp] theorem transpose_Y₂_mul_W₁ (D : CoreBlockDecomp G r k) : D.Y₂ᵀ * D.W₁ = 0 := by
  rw [← transpose_transpose D.W₁, ← transpose_mul, D.transpose_W₁_mul_Y₂, transpose_zero]
/-- Transposed biorthogonality block identity `D.Y₂ᵀ * D.W₂ = 1`. -/
@[simp] theorem transpose_Y₂_mul_W₂ (D : CoreBlockDecomp G r k) : D.Y₂ᵀ * D.W₂ = 1 := by
  rw [← transpose_transpose D.W₂, ← transpose_mul, D.transpose_W₂_mul_Y₂, transpose_one]

/-- Resolution of the identity `D.Y₁ * D.W₁ᵀ + D.Y₂ * D.W₂ᵀ = 1`. -/
theorem Y₁_mul_transpose_W₁_add_Y₂_mul_transpose_W₂ (D : CoreBlockDecomp G r k) :
    D.Y₁ * D.W₁ᵀ + D.Y₂ * D.W₂ᵀ = 1 := by
  rw [← Papers.arxiv_2012_12615.partitionCols_mul_partitionRows]
  exact D.partitionCols_mul_partitionRows

/-- Block-partitioned factorization of `G`. -/
theorem partition_eq (D : CoreBlockDecomp G r k) :
    partitionCols D.Y₁ D.Y₂ * partitionDiag D.Ω₁₁ * partitionRows D.W₁ D.W₂ = G := by
  rw [partitionCols_mul_partitionDiag_mul_partitionRows, ← D.matrix_eq]

/-- `D.Y₁.mulVecLin` is injective. -/
theorem injective_Y₁ (D : CoreBlockDecomp G r k) : Function.Injective D.Y₁.mulVecLin :=
  injective_mulVecLin_of_mul_eq_one D.transpose_W₁_mul_Y₁
/-- `D.Y₂.mulVecLin` is injective. -/
theorem injective_Y₂ (D : CoreBlockDecomp G r k) : Function.Injective D.Y₂.mulVecLin :=
  injective_mulVecLin_of_mul_eq_one D.transpose_W₂_mul_Y₂
/-- `D.W₁.mulVecLin` is injective. -/
theorem injective_W₁ (D : CoreBlockDecomp G r k) : Function.Injective D.W₁.mulVecLin :=
  injective_mulVecLin_of_mul_eq_one D.transpose_Y₁_mul_W₁
/-- `D.W₂.mulVecLin` is injective. -/
theorem injective_W₂ (D : CoreBlockDecomp G r k) : Function.Injective D.W₂.mulVecLin :=
  injective_mulVecLin_of_mul_eq_one D.transpose_Y₂_mul_W₂
/-- `D.W₁ᵀ.mulVecLin` is surjective. -/
theorem surjective_transpose_W₁ (D : CoreBlockDecomp G r k) :
    Function.Surjective D.W₁ᵀ.mulVecLin := surjective_mulVecLin_of_mul_eq_one D.transpose_W₁_mul_Y₁
/-- `D.W₂ᵀ.mulVecLin` is surjective. -/
theorem surjective_transpose_W₂ (D : CoreBlockDecomp G r k) :
    Function.Surjective D.W₂ᵀ.mulVecLin := surjective_mulVecLin_of_mul_eq_one D.transpose_W₂_mul_Y₂

/-- For every positive exponent `m > 0`, `G ^ m = D.Y₁ * (D.Ω₁₁ ^ m) * D.W₁ᵀ`. -/
theorem pow_eq (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) :
    G ^ m = D.Y₁ * (D.Ω₁₁ ^ m) * D.W₁ᵀ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction j with
  | zero => simp [D.matrix_eq]
  | succ j ih =>
    calc
      G ^ (j + 1 + 1) = G ^ (j + 1) * G := pow_succ G (j + 1)
      _ = D.Y₁ * D.Ω₁₁ ^ (j + 1) * D.W₁ᵀ * (D.Y₁ * D.Ω₁₁ * D.W₁ᵀ) :=
        congrArg₂ (· * ·) (ih (Nat.succ_pos j)) D.matrix_eq
      _ = D.Y₁ * D.Ω₁₁ ^ (j + 1) * (D.W₁ᵀ * D.Y₁) * D.Ω₁₁ * D.W₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = D.Y₁ * D.Ω₁₁ ^ (j + 1 + 1) * D.W₁ᵀ := by
        simp [D.transpose_W₁_mul_Y₁, Matrix.mul_assoc, ← pow_succ]

/-- For every positive exponent `m > 0`, `G ^ m` equals the partitioned product
`partitionCols D.Y₁ D.Y₂ * (partitionDiag D.Ω₁₁) ^ m * partitionRows D.W₁ D.W₂`. -/
theorem pow_eq_partition (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) :
    G ^ m = partitionCols D.Y₁ D.Y₂ * (partitionDiag D.Ω₁₁) ^ m * partitionRows D.W₁ D.W₂ := by
  rw [partitionDiag_pow D.Ω₁₁ hm, partitionCols_mul_partitionDiag_mul_partitionRows, D.pow_eq hm]

/-- A core block decomposition of `G` induces a core block decomposition of `G ^ m` for every
`m > 0` with the same basis blocks and core block `D.Ω₁₁ ^ m`. -/
def toPow (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) : CoreBlockDecomp (G ^ m) r k :=
  { D with Ω₁₁ := D.Ω₁₁ ^ m, isUnit_Ω₁₁ := D.isUnit_Ω₁₁.pow m, matrix_eq := D.pow_eq hm }

/-- For every `m > 0`, `LinearMap.range (G ^ m).mulVecLin = LinearMap.range D.Y₁.mulVecLin`. -/
theorem range_pow (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) :
    LinearMap.range (G ^ m).mulVecLin = LinearMap.range D.Y₁.mulVecLin := by
  rw [D.pow_eq hm, ← partitionCols_mul_partitionDiag_mul_partitionRows D.Y₁ D.Y₂ (D.Ω₁₁ ^ m)
    D.W₁ D.W₂]
  exact range_partitionCols_mul_partitionDiag_mul_partitionRows D.Y₁ D.Y₂ D.W₂
    (D.isUnit_Ω₁₁.pow m) D.surjective_transpose_W₁

/-- The column space of `G` is `LinearMap.range D.Y₁.mulVecLin`. -/
theorem range_eq (D : CoreBlockDecomp G r k) :
    LinearMap.range G.mulVecLin = LinearMap.range D.Y₁.mulVecLin := by
  simpa using D.range_pow Nat.one_pos

/-- For every `m > 0`, `LinearMap.ker (G ^ m).mulVecLin = LinearMap.range D.Y₂.mulVecLin`. -/
theorem ker_pow (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) :
    LinearMap.ker (G ^ m).mulVecLin = LinearMap.range D.Y₂.mulVecLin := by
  rw [D.pow_eq hm, ← partitionCols_mul_partitionDiag_mul_partitionRows D.Y₁ D.Y₂ (D.Ω₁₁ ^ m)
    D.W₁ D.W₂]
  exact ker_similarity_partition_eq_range_Y2 D.partitionRows_mul_partitionCols
    D.partitionCols_mul_partitionRows (D.isUnit_Ω₁₁.pow m)

/-- The null space of `G` is `LinearMap.range D.Y₂.mulVecLin`. -/
theorem ker_eq (D : CoreBlockDecomp G r k) :
    LinearMap.ker G.mulVecLin = LinearMap.range D.Y₂.mulVecLin := by simpa using D.ker_pow one_pos

/-- For every `m > 0`, `LinearMap.ker ((G ^ m)ᵀ).mulVecLin = LinearMap.range D.W₂.mulVecLin`. -/
theorem ker_transpose_pow (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) :
    LinearMap.ker ((G ^ m)ᵀ).mulVecLin = LinearMap.range D.W₂.mulVecLin := by
  rw [D.pow_eq hm, ← partitionCols_mul_partitionDiag_mul_partitionRows D.Y₁ D.Y₂ (D.Ω₁₁ ^ m)
    D.W₁ D.W₂]
  exact ker_transpose_similarity_partition_eq_range_W2 D.partitionRows_mul_partitionCols
    D.partitionCols_mul_partitionRows (D.isUnit_Ω₁₁.pow m)

/-- The null space of `Gᵀ` is `LinearMap.range D.W₂.mulVecLin`. -/
theorem ker_transpose_eq (D : CoreBlockDecomp G r k) :
    LinearMap.ker Gᵀ.mulVecLin = LinearMap.range D.W₂.mulVecLin := by
  simpa using D.ker_transpose_pow Nat.one_pos

/-- Dimension of the column space `LinearMap.range D.Y₁.mulVecLin` is `r`. -/
theorem finrank_range_Y₁ (D : CoreBlockDecomp G r k) :
    Module.finrank ℝ (LinearMap.range D.Y₁.mulVecLin) = r := by
  rw [LinearMap.finrank_range_of_inj D.injective_Y₁, Module.finrank_fin_fun]
/-- Dimension of the column space `LinearMap.range G.mulVecLin` equals `r`. -/
theorem finrank_range_eq (D : CoreBlockDecomp G r k) :
    Module.finrank ℝ (LinearMap.range G.mulVecLin) = r := by rw [D.range_eq, D.finrank_range_Y₁]
/-- Matrix rank of `G` equals the core dimension `r`. -/
theorem rank_eq (D : CoreBlockDecomp G r k) : G.rank = r := by rw [Matrix.rank, D.finrank_range_eq]
/-- Dimension of the null space `LinearMap.ker G.mulVecLin` equals `k`. -/
theorem finrank_ker_eq (D : CoreBlockDecomp G r k) :
    Module.finrank ℝ (LinearMap.ker G.mulVecLin) = k := by
  rw [D.ker_eq, LinearMap.finrank_range_of_inj D.injective_Y₂, Module.finrank_fin_fun]
/-- Rank-nullity identity `Fintype.card n = r + k` for any `CoreBlockDecomp G r k`. -/
theorem card_eq_add (D : CoreBlockDecomp G r k) : Fintype.card n = r + k := by
  have h := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [D.finrank_range_eq, D.finrank_ker_eq, Module.finrank_fintype_fun_eq_card] at h
  exact h.symm

/-- For every `m > 0`, `D.W₂ᵀ * G ^ m = 0`. -/
@[simp] theorem transpose_W₂_mul_pow (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) :
    D.W₂ᵀ * G ^ m = 0 := by
  rw [D.pow_eq hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.transpose_W₂_mul_Y₁,
    Matrix.zero_mul, Matrix.zero_mul]
/-- Left annihilation of `G` by `D.W₂ᵀ`: `D.W₂ᵀ * G = 0`. -/
@[simp] theorem transpose_W₂_mul_self (D : CoreBlockDecomp G r k) : D.W₂ᵀ * G = 0 := by
  simpa using D.transpose_W₂_mul_pow Nat.one_pos
/-- For every `m > 0`, `D.W₁ᵀ * G ^ m = D.Ω₁₁ ^ m * D.W₁ᵀ`. -/
@[simp] theorem transpose_W₁_mul_pow (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) :
    D.W₁ᵀ * G ^ m = D.Ω₁₁ ^ m * D.W₁ᵀ := by
  rw [D.pow_eq hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.transpose_W₁_mul_Y₁, Matrix.one_mul]
/-- Left intertwining of `G` by `D.W₁ᵀ`: `D.W₁ᵀ * G = D.Ω₁₁ * D.W₁ᵀ`. -/
@[simp] theorem transpose_W₁_mul_self (D : CoreBlockDecomp G r k) : D.W₁ᵀ * G = D.Ω₁₁ * D.W₁ᵀ := by
  simpa using D.transpose_W₁_mul_pow Nat.one_pos
/-- For every `m > 0`, `G ^ m * D.Y₂ = 0`. -/
@[simp] theorem pow_mul_Y₂ (D : CoreBlockDecomp G r k) {m : ℕ} (hm : 0 < m) :
    G ^ m * D.Y₂ = 0 := by
  rw [D.pow_eq hm, Matrix.mul_assoc (D.Y₁ * D.Ω₁₁ ^ m), D.transpose_W₁_mul_Y₂, Matrix.mul_zero]
/-- Right annihilation of `D.Y₂` by `G`: `G * D.Y₂ = 0`. -/
@[simp] theorem mul_Y₂ (D : CoreBlockDecomp G r k) : G * D.Y₂ = 0 := by
  simpa using D.pow_mul_Y₂ Nat.one_pos

end CoreBlockDecomp

private lemma range_mulVecLin_invtSubmodule {n : Type*} [Fintype n] (G : Matrix n n ℝ) :
    LinearMap.range G.mulVecLin ∈ Module.End.invtSubmodule G.mulVecLin := by
  rw [Module.End.mem_invtSubmodule]; intro x _; exact ⟨x, rfl⟩

/-- Given bases `bU : Module.Basis (Fin r) ℝ (LinearMap.range G.mulVecLin)` and
`bK : Module.Basis (Fin k) ℝ (LinearMap.ker G.mulVecLin)` for a square matrix `G : Matrix n n ℝ`
whose range and kernel are disjoint, there exists a `CoreBlockDecomp G r k` whose core block
`D.Ω₁₁` equals the matrix of the restricted endomorphism on `LinearMap.range G.mulVecLin` in `bU`.
-/
theorem exists_coreBlockDecomp_of_basis_range {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} {r k : ℕ}
    (hdisj : Disjoint (LinearMap.range G.mulVecLin) (LinearMap.ker G.mulVecLin))
    (hU : LinearMap.range G.mulVecLin ∈ Module.End.invtSubmodule G.mulVecLin)
    (bU : Module.Basis (Fin r) ℝ (LinearMap.range G.mulVecLin))
    (bK : Module.Basis (Fin k) ℝ (LinearMap.ker G.mulVecLin)) :
    ∃ D : CoreBlockDecomp G r k,
      D.Ω₁₁ = LinearMap.toMatrix bU bU (G.mulVecLin.restrict hU) := by
  let U : Submodule ℝ (n → ℝ) := LinearMap.range G.mulVecLin
  let K : Submodule ℝ (n → ℝ) := LinearMap.ker G.mulVecLin
  have hsup_top : U ⊔ K = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U K
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup
    exact hsup.trans (LinearMap.finrank_range_add_finrank_ker G.mulVecLin)
  have hCompl : IsCompl U K := ⟨hdisj, codisjoint_iff.mpr hsup_top⟩
  let b : Module.Basis (Fin r ⊕ Fin k) ℝ (n → ℝ) :=
    (bU.prod bK).map (Submodule.prodEquivOfIsCompl U K hCompl)
  have hb_inl : ∀ i : Fin r, b (Sum.inl i) = (bU i : n → ℝ) := fun i ↦ by simp [b]
  have hb_inr : ∀ j : Fin k, b (Sum.inr j) = (bK j : n → ℝ) := fun j ↦ by simp [b]
  let e₀ : Module.Basis n ℝ (n → ℝ) := Pi.basisFun ℝ n
  let Y₁ : Matrix n (Fin r) ℝ := Matrix.of fun a i ↦ b (Sum.inl i) a
  let Y₂ : Matrix n (Fin k) ℝ := Matrix.of fun a j ↦ b (Sum.inr j) a
  let W₁ : Matrix n (Fin r) ℝ := Matrix.of fun a i ↦ b.repr (e₀ a) (Sum.inl i)
  let W₂ : Matrix n (Fin k) ℝ := Matrix.of fun a j ↦ b.repr (e₀ a) (Sum.inr j)
  have hY_eq : partitionCols Y₁ Y₂ = e₀.toMatrix b := by
    ext a (i | j) <;> simp [Y₁, Y₂, Module.Basis.toMatrix_apply, e₀]
  have hW_eq : partitionRows W₁ W₂ = b.toMatrix e₀ := by
    ext (i | j) a <;> simp [W₁, W₂, Module.Basis.toMatrix_apply]
  have hYW : partitionCols Y₁ Y₂ * partitionRows W₁ W₂ = 1 := by
    rw [hY_eq, hW_eq, e₀.toMatrix_mul_toMatrix_flip b]
  have hWY : partitionRows W₁ W₂ * partitionCols Y₁ Y₂ = 1 := by
    rw [hW_eq, hY_eq, b.toMatrix_mul_toMatrix_flip e₀]
  obtain ⟨hW₁Y₁, _, hW₂Y₁, _⟩ := (partitionRows_mul_partitionCols_eq_one_iff W₁ W₂ Y₁ Y₂).mp hWY
  have hsum : Y₁ * W₁ᵀ + Y₂ * W₂ᵀ = 1 := by rwa [← partitionCols_mul_partitionRows]
  have hGY₂ : G * Y₂ = 0 := by
    apply Matrix.ext_of_mulVec_single; intro j
    have hcol : Y₂ *ᵥ Pi.single j 1 = (bK j : n → ℝ) := by
      ext a; rw [mulVec_single_one]; exact congrFun (hb_inr j) a
    rw [← mulVec_mulVec, hcol, zero_mulVec]; exact (bK j).2
  have hrange_Y₁ : LinearMap.range Y₁.mulVecLin = U := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : Y₁ *ᵥ v = ∑ i : Fin r, v i • (bU i : n → ℝ) := by
        ext a; simp [Y₁, mulVec, dotProduct, hb_inl, mul_comm]
      rw [mulVecLin_apply, hv]
      exact Submodule.sum_mem U fun i _ ↦ Submodule.smul_mem U (v i) (bU i).2
    · intro u hu
      refine ⟨bU.repr ⟨u, hu⟩, ?_⟩
      have hrepr : (∑ i : Fin r, (bU.repr ⟨u, hu⟩) i • (bU i : n → ℝ)) = u := by
        have hval := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
        rwa [Submodule.coe_sum] at hval
      ext a; simpa [Y₁, mulVec, dotProduct, hb_inl, mul_comm] using congrFun hrepr a
  have hW₂G : W₂ᵀ * G = 0 := by
    apply Matrix.ext_of_mulVec_single; intro a
    have hGa : G *ᵥ Pi.single a 1 ∈ LinearMap.range Y₁.mulVecLin := by
      rw [hrange_Y₁]; exact ⟨Pi.single a 1, rfl⟩
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hGa
    rw [mulVecLin_apply] at hv
    change (W₂ᵀ * G) *ᵥ Pi.single a 1 = 0 *ᵥ Pi.single a 1
    rw [← mulVec_mulVec, ← hv, mulVec_mulVec, hW₂Y₁, zero_mulVec, zero_mulVec]
  let Ω₁₁ : Matrix (Fin r) (Fin r) ℝ := W₁ᵀ * G * Y₁
  have hG_eq : G = Y₁ * Ω₁₁ * W₁ᵀ := by
    calc
      G = (Y₁ * W₁ᵀ + Y₂ * W₂ᵀ) * G * (Y₁ * W₁ᵀ + Y₂ * W₂ᵀ) := by
        rw [hsum, Matrix.one_mul, Matrix.mul_one]
      _ = (Y₁ * W₁ᵀ * G + Y₂ * (W₂ᵀ * G)) * (Y₁ * W₁ᵀ + Y₂ * W₂ᵀ) := by
        rw [Matrix.add_mul, Matrix.mul_assoc Y₂]
      _ = Y₁ * W₁ᵀ * G * Y₁ * W₁ᵀ + Y₁ * W₁ᵀ * (G * Y₂) * W₂ᵀ := by
        rw [hW₂G, Matrix.mul_zero, add_zero, Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = Y₁ * Ω₁₁ * W₁ᵀ := by
        rw [hGY₂, Matrix.mul_zero, Matrix.zero_mul, add_zero]; simp only [Ω₁₁, Matrix.mul_assoc]
  have hΩ_unit : IsUnit Ω₁₁ := by
    rw [← mulVec_injective_iff_isUnit]; intro v₁ v₂ hv
    have h0 : Ω₁₁ *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
    have hGY₁v : G *ᵥ (Y₁ *ᵥ (v₁ - v₂)) = 0 := by
      have h1 : Y₁ *ᵥ (Ω₁₁ *ᵥ (v₁ - v₂)) = 0 := by rw [h0, mulVec_zero]
      have h2 : Y₁ * Ω₁₁ = G * Y₁ := by
        calc
          Y₁ * Ω₁₁ = Y₁ * W₁ᵀ * G * Y₁ + Y₂ * (W₂ᵀ * G) * Y₁ := by
            rw [hW₂G, Matrix.mul_zero, Matrix.zero_mul, add_zero]; simp only [Ω₁₁, Matrix.mul_assoc]
          _ = (Y₁ * W₁ᵀ + Y₂ * W₂ᵀ) * G * Y₁ := by
            rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
          _ = G * Y₁ := by rw [hsum, Matrix.one_mul]
      rwa [mulVec_mulVec, h2, ← mulVec_mulVec] at h1
    have hY₁v_zero : Y₁ *ᵥ (v₁ - v₂) = 0 := by
      have hbot : U ⊓ K = ⊥ := disjoint_iff.mp hdisj
      exact (Submodule.mem_bot ℝ).mp
        (hbot ▸ Submodule.mem_inf.mpr ⟨hrange_Y₁ ▸ ⟨v₁ - v₂, rfl⟩, hGY₁v⟩)
    refine sub_eq_zero.mp ?_
    calc
      v₁ - v₂ = (W₁ᵀ * Y₁) *ᵥ (v₁ - v₂) := by rw [hW₁Y₁, one_mulVec]
      _ = W₁ᵀ *ᵥ (Y₁ *ᵥ (v₁ - v₂)) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hY₁v_zero, mulVec_zero]
  let S : Module.End ℝ U := G.mulVecLin.restrict hU
  have hΩ_mat : Ω₁₁ = LinearMap.toMatrix bU bU S := by
    ext i j
    have hGj : ∀ a : n, (G * Y₁) a j = (S (bU j) : n → ℝ) a := fun a ↦ by
      simp [Matrix.mul_apply, Y₁, hb_inl]; rfl
    have hsum_e₀ : (∑ a : n, (S (bU j) : n → ℝ) a • e₀ a) = (S (bU j) : n → ℝ) := by
      simpa [e₀] using e₀.sum_repr (S (bU j) : n → ℝ)
    have hrepr_u : b.repr (S (bU j) : n → ℝ) (Sum.inl i) = bU.repr (S (bU j)) i := by
      have hu_eq : (S (bU j) : n → ℝ) =
          (Submodule.prodEquivOfIsCompl U K hCompl) (S (bU j), 0) := by simp
      rw [hu_eq]; simp [b]
    let f : (n → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply (Sum.inl i)).comp b.repr.toLinearMap
    calc
      Ω₁₁ i j = ∑ a : n, (S (bU j) : n → ℝ) a * f (e₀ a) := by
        simp only [Ω₁₁, Matrix.mul_assoc, Matrix.mul_apply, transpose_apply, W₁, of_apply, hGj,
          mul_comm, f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply]
      _ = f (∑ a : n, (S (bU j) : n → ℝ) a • e₀ a) := by rw [map_sum]; simp [map_smul]
      _ = LinearMap.toMatrix bU bU S i j := by
        simp [f, hsum_e₀, hrepr_u, LinearMap.toMatrix_apply]
  exact ⟨⟨Y₁, Y₂, W₁, W₂, Ω₁₁, hΩ_unit, hWY, hYW, hG_eq⟩, hΩ_mat⟩

/-- Every square matrix `G : Matrix n n ℝ` whose range and kernel are disjoint admits a
`CoreBlockDecomp G r k` with `r = Module.finrank ℝ (LinearMap.range G.mulVecLin)` and
`k = Module.finrank ℝ (LinearMap.ker G.mulVecLin)`. -/
theorem exists_coreBlockDecomp_of_disjoint_range_ker {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ}
    (hdisj : Disjoint (LinearMap.range G.mulVecLin) (LinearMap.ker G.mulVecLin)) :
    Nonempty (CoreBlockDecomp G
      (Module.finrank ℝ (LinearMap.range G.mulVecLin))
      (Module.finrank ℝ (LinearMap.ker G.mulVecLin))) :=
  let ⟨D, _⟩ := exists_coreBlockDecomp_of_basis_range hdisj (range_mulVecLin_invtSubmodule G)
    (Module.finBasis ℝ _) (Module.finBasis ℝ _)
  ⟨D⟩

/-- For any semisimple matrix endomorphism `G.mulVecLin`, `LinearMap.range G.mulVecLin` and
`LinearMap.ker G.mulVecLin` are disjoint. -/
theorem disjoint_range_ker_of_isSemisimple {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hss : Module.End.IsSemisimple G.mulVecLin) :
    Disjoint (LinearMap.range G.mulVecLin) (LinearMap.ker G.mulVecLin) := by
  have hinv : LinearMap.ker G.mulVecLin ∈ Module.End.invtSubmodule G.mulVecLin := by
    rw [Module.End.mem_invtSubmodule]; intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    rw [LinearMap.mem_ker] at hx; rw [hx, map_zero]
  obtain ⟨C, hC_inv, hCompl⟩ := (Module.End.isSemisimple_iff.mp hss) _ hinv
  rw [disjoint_iff, Submodule.eq_bot_iff]; intro y hy
  obtain ⟨⟨x, rfl⟩, hGy⟩ := Submodule.mem_inf.mp hy
  have htop : x ∈ LinearMap.ker G.mulVecLin ⊔ C :=
    (codisjoint_iff.mp hCompl.codisjoint) ▸ Submodule.mem_top
  obtain ⟨xK, hxK, xC, hxC, rfl⟩ := Submodule.mem_sup.mp htop
  have hyC : G.mulVecLin (xK + xC) ∈ C := by
    rw [map_add, LinearMap.mem_ker.mp hxK, zero_add]
    rw [Module.End.mem_invtSubmodule] at hC_inv; exact hC_inv hxC
  have hbot : LinearMap.ker G.mulVecLin ⊓ C = ⊥ := disjoint_iff.mp hCompl.disjoint
  exact (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.mem_inf.mpr ⟨hGy, hyC⟩)

/-- Every square matrix `G : Matrix n n ℝ` whose linear endomorphism `G.mulVecLin` is semisimple
admits a `CoreBlockDecomp G r k` with `r = Module.finrank ℝ (LinearMap.range G.mulVecLin)` and
`k = Module.finrank ℝ (LinearMap.ker G.mulVecLin)`. -/
theorem exists_coreBlockDecomp_of_isSemisimple {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hss : Module.End.IsSemisimple G.mulVecLin) :
    Nonempty (CoreBlockDecomp G
      (Module.finrank ℝ (LinearMap.range G.mulVecLin))
      (Module.finrank ℝ (LinearMap.ker G.mulVecLin))) :=
  exists_coreBlockDecomp_of_disjoint_range_ker (disjoint_range_ker_of_isSemisimple hss)

/-- Every real diagonalizable matrix `G : Matrix n n ℝ` (`G.IsDiagonalizable`) admits a
`CoreBlockDecomp G r k` with `r = Module.finrank ℝ (LinearMap.range G.mulVecLin)` and
`k = Module.finrank ℝ (LinearMap.ker G.mulVecLin)`. -/
theorem exists_coreBlockDecomp_of_isDiagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.IsDiagonalizable) :
    Nonempty (CoreBlockDecomp G
      (Module.finrank ℝ (LinearMap.range G.mulVecLin))
      (Module.finrank ℝ (LinearMap.ker G.mulVecLin))) :=
  exists_coreBlockDecomp_of_isSemisimple hG.isDiagonalizable_toLin'.isSemisimple

end CoreBlockDecompSection

/-! ### 2. Propagated covariance range, kernel, rank, and projected positive-definiteness -/

section CovarianceSubspaces

/-- For any positive-definite matrix `S₀ : Matrix n n ℝ` and `M : Matrix m n ℝ`,
`LinearMap.ker (M * S₀ * Mᵀ).mulVecLin = LinearMap.ker Mᵀ.mulVecLin`. -/
theorem ker_mul_posDef_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) (M : Matrix m n ℝ) :
    LinearMap.ker (M * S₀ * Mᵀ).mulVecLin = LinearMap.ker Mᵀ.mulVecLin := by
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [← mulVec_mulVec, hx, mulVec_zero]⟩
  by_contra hne
  refine (hS₀.dotProduct_mulVec_pos hne).ne' ?_
  calc
    star (Mᵀ *ᵥ x) ⬝ᵥ (S₀ *ᵥ (Mᵀ *ᵥ x)) = (x ᵥ* M) ⬝ᵥ (S₀ *ᵥ (Mᵀ *ᵥ x)) := by
      rw [star_trivial, mulVec_transpose]
    _ = x ⬝ᵥ ((M * S₀ * Mᵀ) *ᵥ x) := by rw [← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = 0 := by rw [hx, dotProduct_zero]

/-- For any matrix `M : Matrix m n ℝ`, `LinearMap.range M.mulVecLin` and
`LinearMap.ker Mᵀ.mulVecLin` are disjoint. -/
theorem disjoint_range_mulVecLin_ker_transpose {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) :
    Disjoint (LinearMap.range M.mulVecLin) (LinearMap.ker Mᵀ.mulVecLin) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]; intro y hy
  obtain ⟨⟨v, rfl⟩, hMy⟩ := Submodule.mem_inf.mp hy
  simp only [LinearMap.mem_ker, mulVecLin_apply] at hMy ⊢
  refine dotProduct_self_eq_zero.mp ?_
  calc
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = (v ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ v) := by rw [vecMul_transpose]
    _ = v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) := by rw [← dotProduct_mulVec]
    _ = 0 := by rw [hMy, dotProduct_zero]

/-- For any positive-definite matrix `S₀ : Matrix n n ℝ` and `M : Matrix m n ℝ`,
`LinearMap.range (M * S₀ * Mᵀ).mulVecLin = LinearMap.range M.mulVecLin`. -/
theorem range_mul_posDef_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) (M : Matrix m n ℝ) :
    LinearMap.range (M * S₀ * Mᵀ).mulVecLin = LinearMap.range M.mulVecLin := by
  have hle : LinearMap.range (M * S₀ * Mᵀ).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(S₀ * Mᵀ) *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]⟩
  apply Submodule.eq_of_le_of_finrank_eq hle
  apply le_antisymm (Submodule.finrank_mono hle)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.ker Mᵀ.mulVecLin)
  rw [disjoint_iff.mp (disjoint_range_mulVecLin_ker_transpose M), finrank_bot, add_zero] at hsup
  have hle_top : Module.finrank ℝ ↥(LinearMap.range M.mulVecLin ⊔ LinearMap.ker Mᵀ.mulVecLin) ≤
      Module.finrank ℝ (m → ℝ) := Submodule.finrank_le _
  rw [hsup, ← LinearMap.finrank_range_add_finrank_ker (M * S₀ * Mᵀ).mulVecLin,
    ker_mul_posDef_mul_transpose hS₀ M] at hle_top
  exact Nat.le_of_add_le_add_right hle_top

/-- If `S₀ : Matrix n n ℝ` is positive definite and `W₁ : Matrix n ι₁ ℝ` has injective
`W₁.mulVecLin`, then `W₁ᵀ * S₀ * W₁` is positive definite. -/
theorem posDef_transpose_mul_posDef_mul_of_injective {n ι₁ : Type*} [Fintype n] [Fintype ι₁]
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) {W₁ : Matrix n ι₁ ℝ}
    (hW₁ : Function.Injective W₁.mulVecLin) : (W₁ᵀ * S₀ * W₁).PosDef := by
  simpa using hS₀.conjTranspose_mul_mul_same (hW₁ : Function.Injective W₁.mulVec)

namespace CoreBlockDecomp

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ} {r k : ℕ}

/-- For any positive-definite initial covariance `S₀ : Matrix n n ℝ` and step `m > 0`, the range
of the propagated covariance `G ^ m * S₀ * (G ^ m)ᵀ` equals `LinearMap.range D.Y₁.mulVecLin`. -/
theorem range_pow_mul_posDef_mul_transpose_pow (D : CoreBlockDecomp G r k)
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) {m : ℕ} (hm : 0 < m) :
    LinearMap.range (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin = LinearMap.range D.Y₁.mulVecLin := by
  rw [range_mul_posDef_mul_transpose hS₀, D.range_pow hm]
/-- For any positive-definite initial covariance `S₀ : Matrix n n ℝ` and step `m > 0`, the kernel
of the propagated covariance `G ^ m * S₀ * (G ^ m)ᵀ` equals `LinearMap.range D.W₂.mulVecLin`. -/
theorem ker_pow_mul_posDef_mul_transpose_pow (D : CoreBlockDecomp G r k)
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) {m : ℕ} (hm : 0 < m) :
    LinearMap.ker (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin = LinearMap.range D.W₂.mulVecLin := by
  rw [ker_mul_posDef_mul_transpose hS₀, D.ker_transpose_pow hm]
/-- For any positive-definite initial covariance `S₀ : Matrix n n ℝ` and step `m > 0`, the rank
of the propagated covariance `G ^ m * S₀ * (G ^ m)ᵀ` equals `r`. -/
theorem rank_pow_mul_posDef_mul_transpose_pow (D : CoreBlockDecomp G r k)
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) {m : ℕ} (hm : 0 < m) :
    (G ^ m * S₀ * (G ^ m)ᵀ).rank = r := by
  rw [Matrix.rank, D.range_pow_mul_posDef_mul_transpose_pow hS₀ hm, D.finrank_range_Y₁]
/-- The projected initial covariance `D.W₁ᵀ * S₀ * D.W₁` is positive definite whenever `S₀` is
positive definite. -/
theorem posDef_transpose_W₁_mul_posDef_mul_W₁ (D : CoreBlockDecomp G r k)
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) : (D.W₁ᵀ * S₀ * D.W₁).PosDef :=
  posDef_transpose_mul_posDef_mul_of_injective hS₀ D.injective_W₁

/-- The Gram matrix `D.Y₁ᵀ * D.Y₁` of the range basis block `D.Y₁` is positive definite. -/
theorem posDef_transpose_Y₁_mul_Y₁ (D : CoreBlockDecomp G r k) : (D.Y₁ᵀ * D.Y₁).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, transpose_mul], fun x hx ↦ ?_⟩
  have hYx : D.Y₁ *ᵥ x ≠ 0 := fun h0 ↦ hx (D.injective_Y₁ (by simpa using h0))
  have hdot : star x ⬝ᵥ ((D.Y₁ᵀ * D.Y₁) *ᵥ x) = (D.Y₁ *ᵥ x) ⬝ᵥ (D.Y₁ *ᵥ x) := by
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hdot]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hYx
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The Gram matrix `D.Y₁ᵀ * D.Y₁` is a unit in `Matrix (Fin r) (Fin r) ℝ`. -/
theorem isUnit_transpose_Y₁_mul_Y₁ (D : CoreBlockDecomp G r k) : IsUnit (D.Y₁ᵀ * D.Y₁) :=
  D.posDef_transpose_Y₁_mul_Y₁.isUnit

/-- If `R : Matrix n (Fin r) ℝ` has column space contained in `LinearMap.range D.Y₁.mulVecLin`,
then `R = D.Y₁ * (D.W₁ᵀ * R)`. -/
theorem eq_Y₁_mul_transpose_W₁_mul_of_range_le (D : CoreBlockDecomp G r k)
    {R : Matrix n (Fin r) ℝ}
    (hR : LinearMap.range R.mulVecLin ≤ LinearMap.range D.Y₁.mulVecLin) :
    R = D.Y₁ * (D.W₁ᵀ * R) := by
  apply Matrix.ext_of_mulVec_single; intro j
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp (hR ⟨Pi.single j 1, rfl⟩)
  simp only [mulVecLin_apply] at hu
  calc
    R *ᵥ Pi.single j 1 = D.Y₁ *ᵥ u := hu.symm
    _ = D.Y₁ *ᵥ ((D.W₁ᵀ * D.Y₁) *ᵥ u) := by rw [D.transpose_W₁_mul_Y₁, one_mulVec]
    _ = D.Y₁ *ᵥ (D.W₁ᵀ *ᵥ (D.Y₁ *ᵥ u)) := by rw [← mulVec_mulVec]
    _ = (D.Y₁ * (D.W₁ᵀ * R)) *ᵥ Pi.single j 1 := by
      rw [hu, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- If `R : Matrix n (Fin r) ℝ` has the same column space as `D.Y₁`, then `D.W₁ᵀ * R` is a unit
in `Matrix (Fin r) (Fin r) ℝ` and `R = D.Y₁ * (D.W₁ᵀ * R)`. -/
theorem isUnit_transpose_W₁_mul_of_range_eq (D : CoreBlockDecomp G r k)
    {R : Matrix n (Fin r) ℝ}
    (hR : LinearMap.range R.mulVecLin = LinearMap.range D.Y₁.mulVecLin) :
    IsUnit (D.W₁ᵀ * R) ∧ R = D.Y₁ * (D.W₁ᵀ * R) := by
  refine ⟨?_, D.eq_Y₁_mul_transpose_W₁_mul_of_range_le hR.le⟩
  have hcol : ∀ j : Fin r, ∃ c : Fin r → ℝ, R *ᵥ c = D.Y₁ *ᵥ Pi.single j 1 := fun j ↦ by
    have hj : D.Y₁ *ᵥ Pi.single j 1 ∈ LinearMap.range R.mulVecLin := hR ▸ ⟨Pi.single j 1, rfl⟩
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hj
    exact ⟨c, hc⟩
  choose c hc using hcol
  let C' : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ c j i
  have hRC' : R * C' = D.Y₁ := by
    apply Matrix.ext_of_mulVec_single; intro j
    have hC'j : C' *ᵥ Pi.single j 1 = c j := by ext i; rw [mulVec_single_one]; rfl
    rw [← mulVec_mulVec, hC'j, hc j]
  have hmul_one : (D.W₁ᵀ * R) * C' = 1 := by rw [Matrix.mul_assoc, hRC', D.transpose_W₁_mul_Y₁]
  exact ⟨⟨D.W₁ᵀ * R, C', hmul_one, mul_eq_one_comm.mp hmul_one⟩, rfl⟩

/-- For any `R : Matrix n (Fin r) ℝ` whose column space equals the range of the propagated
covariance `G ^ m * S₀ * (G ^ m)ᵀ` (with `S₀.PosDef` and `m > 0`), there exists a unit `C` with
`R = D.Y₁ * C`. -/
theorem exists_isUnit_mul_of_range_eq_cov (D : CoreBlockDecomp G r k)
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) {m : ℕ} (hm : 0 < m) {R : Matrix n (Fin r) ℝ}
    (hR : LinearMap.range R.mulVecLin = LinearMap.range (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin) :
    ∃ C : Matrix (Fin r) (Fin r) ℝ, IsUnit C ∧ R = D.Y₁ * C := by
  rw [D.range_pow_mul_posDef_mul_transpose_pow hS₀ hm] at hR
  obtain ⟨hU, hReq⟩ := D.isUnit_transpose_W₁_mul_of_range_eq hR
  exact ⟨D.W₁ᵀ * R, hU, hReq⟩

/-- For any `R : Matrix n (Fin r) ℝ` with `LinearMap.range R.mulVecLin =
LinearMap.range D.Y₁.mulVecLin` and any `m : ℕ`, the matrix `Rᵀ * D.Y₁ * D.Ω₁₁ ^ m` is a unit in
`Matrix (Fin r) (Fin r) ℝ`. -/
theorem isUnit_transpose_mul_Y₁_mul_Ω₁₁_pow (D : CoreBlockDecomp G r k)
    {R : Matrix n (Fin r) ℝ}
    (hR : LinearMap.range R.mulVecLin = LinearMap.range D.Y₁.mulVecLin) (m : ℕ) :
    IsUnit (Rᵀ * D.Y₁ * D.Ω₁₁ ^ m) := by
  obtain ⟨hU, hReq⟩ := D.isUnit_transpose_W₁_mul_of_range_eq hR
  have hRY₁ : Rᵀ * D.Y₁ = (D.W₁ᵀ * R)ᵀ * (D.Y₁ᵀ * D.Y₁) := by
    nth_rw 1 [hReq]; rw [transpose_mul, Matrix.mul_assoc]
  rw [hRY₁]
  exact ((isUnit_transpose_of_isUnit hU).mul D.isUnit_transpose_Y₁_mul_Y₁).mul (D.isUnit_Ω₁₁.pow m)

/-- For any `R : Matrix n (Fin r) ℝ` with `LinearMap.range R.mulVecLin =
LinearMap.range (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin` (where `S₀.PosDef` and `m > 0`), the projected
covariance `Rᵀ * (G ^ m * S₀ * (G ^ m)ᵀ) * R` is positive definite. -/
theorem posDef_transpose_mul_cov_mul (D : CoreBlockDecomp G r k)
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) {m : ℕ} (hm : 0 < m) {R : Matrix n (Fin r) ℝ}
    (hR : LinearMap.range R.mulVecLin = LinearMap.range (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin) :
    (Rᵀ * (G ^ m * S₀ * (G ^ m)ᵀ) * R).PosDef := by
  have hR' : LinearMap.range R.mulVecLin = LinearMap.range D.Y₁.mulVecLin := by
    rwa [← D.range_pow_mul_posDef_mul_transpose_pow hS₀ hm]
  let A : Matrix (Fin r) (Fin r) ℝ := Rᵀ * D.Y₁ * D.Ω₁₁ ^ m
  have hA_unit : IsUnit A := D.isUnit_transpose_mul_Y₁_mul_Ω₁₁_pow hR' m
  have hRG : Rᵀ * G ^ m = A * D.W₁ᵀ := by rw [D.pow_eq hm]; simp only [A, Matrix.mul_assoc]
  have hcov : Rᵀ * (G ^ m * S₀ * (G ^ m)ᵀ) * R = A * (D.W₁ᵀ * S₀ * D.W₁) * Aᵀ := by
    calc
      Rᵀ * (G ^ m * S₀ * (G ^ m)ᵀ) * R = (Rᵀ * G ^ m) * S₀ * (Rᵀ * G ^ m)ᵀ := by
        simp [Matrix.mul_assoc]
      _ = A * (D.W₁ᵀ * S₀ * D.W₁) * Aᵀ := by rw [hRG]; simp [Matrix.mul_assoc]
  rw [hcov, ← transpose_transpose A]
  exact posDef_transpose_mul_posDef_mul_of_injective
    (D.posDef_transpose_W₁_mul_posDef_mul_W₁ hS₀)
    (mulVec_injective_of_isUnit (isUnit_transpose_of_isUnit hA_unit))

/-- If `N : Matrix n ι₂ ℝ` has column space contained in `LinearMap.range D.W₂.mulVecLin`, then
`Nᵀ * D.Y₁ = 0`. -/
theorem transpose_mul_Y₁_eq_zero_of_range_le_W₂ (D : CoreBlockDecomp G r k)
    {ι₂ : Type*} [Fintype ι₂] {N : Matrix n ι₂ ℝ}
    (hN : LinearMap.range N.mulVecLin ≤ LinearMap.range D.W₂.mulVecLin) :
    Nᵀ * D.Y₁ = 0 := by
  classical
  have hY₁N : D.Y₁ᵀ * N = 0 := by
    apply Matrix.ext_of_mulVec_single; intro j
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (hN ⟨Pi.single j 1, rfl⟩)
    simp only [mulVecLin_apply] at hv
    rw [← mulVec_mulVec, ← hv, mulVec_mulVec, D.transpose_Y₁_mul_W₂, zero_mulVec, zero_mulVec]
  rw [← transpose_zero, ← hY₁N, transpose_mul, transpose_transpose]

/-- If `N : Matrix n ι₂ ℝ` has column space contained in the kernel of the propagated covariance
`G ^ m * S₀ * (G ^ m)ᵀ` (where `S₀.PosDef` and `m > 0`), then `Nᵀ * D.Y₁ = 0`. -/
theorem transpose_mul_Y₁_eq_zero_of_range_le_ker_cov (D : CoreBlockDecomp G r k)
    {ι₂ : Type*} [Fintype ι₂] {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) {m : ℕ} (hm : 0 < m)
    {N : Matrix n ι₂ ℝ}
    (hN : LinearMap.range N.mulVecLin ≤ LinearMap.ker (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin) :
    Nᵀ * D.Y₁ = 0 := by
  rw [D.ker_pow_mul_posDef_mul_transpose_pow hS₀ hm] at hN
  exact D.transpose_mul_Y₁_eq_zero_of_range_le_W₂ hN

/-- If `N : Matrix n ι₂ ℝ` has column space contained in the kernel of the propagated covariance
`G ^ m * S₀ * (G ^ m)ᵀ` (where `S₀.PosDef` and `m > 0`), then `Nᵀ * G ^ p = 0` for every
`p > 0` (and in particular `Nᵀ * G ^ m = 0`). -/
theorem transpose_mul_pow_eq_zero_of_range_le_ker_cov (D : CoreBlockDecomp G r k)
    {ι₂ : Type*} [Fintype ι₂] {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef) {m p : ℕ}
    (hm : 0 < m) (hp : 0 < p) {N : Matrix n ι₂ ℝ}
    (hN : LinearMap.range N.mulVecLin ≤ LinearMap.ker (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin) :
    Nᵀ * G ^ p = 0 := by
  rw [D.pow_eq hp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    D.transpose_mul_Y₁_eq_zero_of_range_le_ker_cov hS₀ hm hN, Matrix.zero_mul, Matrix.zero_mul]

/-- For `G : Matrix (Fin d) (Fin d) ℝ` with `D : CoreBlockDecomp G r (d - r)`, positive-definite
initial covariance `S₀`, and step `m > 0`, the blocks `R = D.Y₁ : Matrix (Fin d) (Fin r) ℝ` and
`N = D.W₂ : Matrix (Fin d) (Fin (d - r)) ℝ` have full column rank and span the range and kernel of
`G ^ m * S₀ * (G ^ m)ᵀ` respectively. -/
theorem exists_basis_matrices_cov {d r : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (D : CoreBlockDecomp G r (d - r)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    {m : ℕ} (hm : 0 < m) :
    LinearMap.range D.Y₁.mulVecLin = LinearMap.range (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin ∧
    LinearMap.range D.W₂.mulVecLin = LinearMap.ker (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin ∧
    ∃ (R : Matrix (Fin d) (Fin r) ℝ) (N : Matrix (Fin d) (Fin (d - r)) ℝ),
      R = D.Y₁ ∧ N = D.W₂ ∧
      Function.Injective R.mulVecLin ∧ Function.Injective N.mulVecLin ∧
      LinearMap.range R.mulVecLin = LinearMap.range (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin ∧
      LinearMap.range N.mulVecLin = LinearMap.ker (G ^ m * S₀ * (G ^ m)ᵀ).mulVecLin := by
  have hY₁ := (D.range_pow_mul_posDef_mul_transpose_pow hS₀ hm).symm
  have hW₂ := (D.ker_pow_mul_posDef_mul_transpose_pow hS₀ hm).symm
  exact ⟨hY₁, hW₂, D.Y₁, D.W₂, rfl, rfl, D.injective_Y₁, D.injective_W₂, hY₁, hW₂⟩

end CoreBlockDecomp

end CovarianceSubspaces

end Papers.arxiv_2012_12615
