module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, "Hierarchical Low-Rank
   Approximation of Regularized Wasserstein Distance", arXiv:2004.12511 (v1),
   https://arxiv.org/abs/2004.12511. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2004_12511.AsymptoticSmoothness
public import Papers.arxiv_2004_12511.Basic
public import Papers.arxiv_2004_12511.HierarchicalApprox
public import Papers.arxiv_2004_12511.KroneckerDecomp
public import Papers.arxiv_2004_12511.OptimalTransport

/-!
# Hierarchical Complexity Analysis, Algorithm 1, Section 4 Losses, and 2D Witness

This module formalizes Section 3.2.4 (recursive hierarchical matrix families, work recurrences,
and near-linear complexity bounds), Section 3.3 (Algorithm 1 for hierarchical low-rank Sinkhorn
divergence computation and its exactness), Section 4 (the three-pulse signal model and
sign-splitting Wasserstein and Sinkhorn loss functions), and a joint intended-domain 2D quadratic
non-vacuity witness for Mohammad Motamed, *Hierarchical Low-Rank Approximation of Regularized
Wasserstein Distance* (`arXiv:2004.12511v1`), all under standard Lean axioms.

## Main declarations

* **Recursive hierarchical matrix families**: `RankRBlock`, `NearDiagHMat`, `QuadtreeHMat`,
  their matrix realizations `toMatrix`, factored recursive matvecs `mulVec`/`matVec`/
  `matVecTranspose`, and exactness theorems `RankRBlock.mulVec_eq_toMatrix_mulVec`,
  `NearDiagHMat.matVec_eq_mulVec`, `NearDiagHMat.matVecTranspose_eq_mulVec`, and
  `QuadtreeHMat.matVec_eq_mulVec`.
* **Work recurrences and complexity bounds**: `workR`, `workN`, `workN_eq`, `workH`, `workH_eq`,
  `workHAsymp`, `workHAsymp_eq`, `workH_le_workHAsymp`, `workHAsymp_le_log_sq`, `workH_le_log_sq`,
  `optimalLocalRank_le_mul_log`, `workH_optimalLocalRank_le_log_sq`,
  `workHAsymp_optimalLocalRank_le_log_sq`, `sum_log_sq_le_sq_log_prod`,
  `step1_step2_cost_le_n_log_sq`, `overall_sinkhorn_cost_le_n_log_cube`,
  `kronMulVecCost_workH_optimalLocalRank_le_n_log_sq`, and
  `overall_sinkhorn_adaptive_hMatrix_cost_le_n_log_cube`.
* **Algorithm 1**: `mvm1`, `mvm2`, `mvm1_exact`, `mvm2_exact`, `algSinkhornInitU`,
  `algSinkhornInitV`, `algSinkhornStep`, `algSinkhornOutput`, `algSinkhornOutput_exact`, and
  `algSinkhornOutput_exact_of_fixedPoint`.
* **Section 4 signal model and sign-splitting losses**: `threePulseSignal`,
  `shiftedThreePulseSignal`, `posPartVec`, `negPartVec`, `normalizeNonnegVec`,
  `signSplitWassersteinLoss`, `signSplitSinkhornLoss`,
  `signSplitWassersteinLoss_le_signSplitSinkhornLoss`, `signSplitWassersteinLoss_self_eq_zero`,
  and `threePulseSignal_grid11_signSplitLoss_bounds`.
* **Joint intended-domain non-vacuity**: `exists_2d_quadratic_intended_domain_witness`,
  `exists_quadtreeHMat_depth_two_witness`, and
  `exists_quadtreeTwoBlockPartition_gaussian_frob_witness`.

## Source correspondence

* Section 3.2.4 (Eqs. (27)–(28), `Fast_Sink.tex`):
  `RankRBlock`, `NearDiagHMat`, `QuadtreeHMat`, `workR`, `workN`, `workH`, `workHAsymp`,
  `workHAsymp_le_log_sq`, `workH_le_log_sq`, `optimalLocalRank_le_mul_log`,
  `workH_optimalLocalRank_le_log_sq`, `sum_log_sq_le_sq_log_prod`, `step1_step2_cost_le_n_log_sq`,
  `overall_sinkhorn_cost_le_n_log_cube`, `kronMulVecCost_workH_optimalLocalRank_le_n_log_sq`,
  `overall_sinkhorn_adaptive_hMatrix_cost_le_n_log_cube`.
* Section 3.3 (Algorithm 1, `Fast_Sink.tex`): `mvm1`, `mvm2`, `mvm1_exact`,
  `mvm2_exact`, `algSinkhornInitU`, `algSinkhornInitV`, `algSinkhornStep`, `algSinkhornOutput`,
  `algSinkhornOutput_exact`, `algSinkhornOutput_exact_of_fixedPoint` (clarifying the standing
  symmetry assumption `hCsym` under which Algorithm 1's non-transposed `MVM1(Q_H, u)` call agrees
  with the transposed Sinkhorn update $Q^\top u$).
* Section 4 (Eqs. (29)–(30), `Fast_Sink.tex`): `threePulseSignal`,
  `shiftedThreePulseSignal`, `posPartVec`, `negPartVec`, `normalizeNonnegVec`,
  `signSplitWassersteinLoss`, `signSplitSinkhornLoss`,
  `signSplitWassersteinLoss_le_signSplitSinkhornLoss`, `signSplitWassersteinLoss_self_eq_zero`,
  `threePulseSignal_grid11_signSplitLoss_bounds`.

## Formalization notes

None specific to this module beyond the standing symmetry assumption `hCsym` clarified in
`algSinkhornOutput_exact_of_fixedPoint`; see `README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2004_12511

/-! ### Recursive Hierarchical Matrix Families and Exact Factored Matvec -/

section RecursiveHierarchicalMatrices

/-- Canonical equivalence splitting `Fin (2 ^ (q + 1))` into lower and upper halves of size
`2 ^ q`. -/
def finPowSuccEquiv (q : ℕ) : Fin (2 ^ (q + 1)) ≃ Fin (2 ^ q) ⊕ Fin (2 ^ q) :=
  (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm

/-- Definitional unfolding of `finPowSuccEquiv`. -/
theorem finPowSuccEquiv_def (q : ℕ) :
    finPowSuccEquiv q = (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm := by
  rfl

/-- Assemble four `2 ^ q × 2 ^ q` blocks into a `2 ^ (q + 1) × 2 ^ (q + 1)` matrix via
`finPowSuccEquiv`. -/
def blockTwoByTwo {q : ℕ} (A B C D : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ) :
    Matrix (Fin (2 ^ (q + 1))) (Fin (2 ^ (q + 1))) ℝ :=
  Matrix.reindex (finPowSuccEquiv q).symm (finPowSuccEquiv q).symm (Matrix.fromBlocks A B C D)

/-- Definitional unfolding of `blockTwoByTwo`. -/
theorem blockTwoByTwo_def {q : ℕ} (A B C D : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ) :
    blockTwoByTwo A B C D =
      Matrix.reindex (finPowSuccEquiv q).symm (finPowSuccEquiv q).symm
        (Matrix.fromBlocks A B C D) := by
  rfl

/-- Transpose of a $2 \times 2$ block matrix assembled by `blockTwoByTwo`. -/
theorem transpose_blockTwoByTwo {q : ℕ} (A B C D : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ) :
    (blockTwoByTwo A B C D)ᵀ = blockTwoByTwo Aᵀ Cᵀ Bᵀ Dᵀ := by
  rw [blockTwoByTwo_def, blockTwoByTwo_def, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]

/-- Exact block formula for multiplying `blockTwoByTwo A B C D` by a vector `z`. -/
theorem blockTwoByTwo_mulVec {q : ℕ} (A B C D : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ)
    (z : Fin (2 ^ (q + 1)) → ℝ) :
    blockTwoByTwo A B C D *ᵥ z =
      fun i ↦
        let z₀ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inl j))
        let z₁ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inr j))
        Sum.elim (A *ᵥ z₀ + B *ᵥ z₁) (C *ᵥ z₀ + D *ᵥ z₁) (finPowSuccEquiv q i) := by
  ext i
  rw [blockTwoByTwo_def, Matrix.mulVec, dotProduct]
  have hcomp :
      (∑ j : Fin (2 ^ (q + 1)),
          Matrix.reindex (finPowSuccEquiv q).symm (finPowSuccEquiv q).symm
            (Matrix.fromBlocks A B C D) i j * z j) =
        ∑ s : Fin (2 ^ q) ⊕ Fin (2 ^ q),
          Matrix.fromBlocks A B C D (finPowSuccEquiv q i) s *
            z ((finPowSuccEquiv q).symm s) := by
    rw [← Equiv.sum_comp (finPowSuccEquiv q).symm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hcomp, Fintype.sum_sum_type]
  cases h : finPowSuccEquiv q i with
  | inl i₀ =>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.mulVec, dotProduct]
  | inr i₁ =>
    simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mulVec, dotProduct]

/-- A concrete factored low-rank square matrix block $L R^\top$ of size $2^q \times 2^q$ with
factor width $r$ (hence rank at most $r$). -/
structure RankRBlock (r q : ℕ) where
  /-- Left factor $L \in \mathbb{R}^{2^q \times r}$. -/
  L : Matrix (Fin (2 ^ q)) (Fin r) ℝ
  /-- Right factor $R \in \mathbb{R}^{2^q \times r}$. -/
  R : Matrix (Fin (2 ^ q)) (Fin r) ℝ

/-- Dense matrix realization $L R^\top$ of a factored `RankRBlock`. -/
def RankRBlock.toMatrix {r q : ℕ} (B : RankRBlock r q) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ :=
  B.L * B.Rᵀ

/-- Definitional unfolding of `RankRBlock.toMatrix`. -/
theorem RankRBlock.toMatrix_def {r q : ℕ} (B : RankRBlock r q) :
    B.toMatrix = B.L * B.Rᵀ := by
  rfl

/-- Every `RankRBlock r q` realizes a matrix of rank at most $r$. -/
theorem RankRBlock.rank_toMatrix_le {r q : ℕ} (B : RankRBlock r q) :
    B.toMatrix.rank ≤ r := by
  rw [RankRBlock.toMatrix_def]
  calc
    (B.L * B.Rᵀ).rank ≤ B.L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
    _ = r := Fintype.card_fin r

/-- Factored matrix-vector product $L (R^\top z)$ for a `RankRBlock`. -/
def RankRBlock.mulVec {r q : ℕ} (B : RankRBlock r q) (z : Fin (2 ^ q) → ℝ) :
    Fin (2 ^ q) → ℝ :=
  B.L *ᵥ (B.Rᵀ *ᵥ z)

/-- Definitional unfolding of `RankRBlock.mulVec`. -/
theorem RankRBlock.mulVec_def {r q : ℕ} (B : RankRBlock r q) (z : Fin (2 ^ q) → ℝ) :
    B.mulVec z = B.L *ᵥ (B.Rᵀ *ᵥ z) := by
  rfl

/-- Exactness of the factored matvec `RankRBlock.mulVec`. -/
theorem RankRBlock.mulVec_eq_toMatrix_mulVec {r q : ℕ} (B : RankRBlock r q)
    (z : Fin (2 ^ q) → ℝ) :
    B.mulVec z = B.toMatrix *ᵥ z := by
  rw [RankRBlock.mulVec_def, RankRBlock.toMatrix_def]
  exact Matrix.mulVec_mulVec z B.L B.Rᵀ

/-- Factored transpose matrix-vector product $R (L^\top z)$ for a `RankRBlock`. -/
def RankRBlock.mulVecTranspose {r q : ℕ} (B : RankRBlock r q) (z : Fin (2 ^ q) → ℝ) :
    Fin (2 ^ q) → ℝ :=
  B.R *ᵥ (B.Lᵀ *ᵥ z)

/-- Definitional unfolding of `RankRBlock.mulVecTranspose`. -/
theorem RankRBlock.mulVecTranspose_def {r q : ℕ} (B : RankRBlock r q) (z : Fin (2 ^ q) → ℝ) :
    B.mulVecTranspose z = B.R *ᵥ (B.Lᵀ *ᵥ z) := by
  rfl

/-- Exactness of the factored transpose matvec `RankRBlock.mulVecTranspose`. -/
theorem RankRBlock.mulVecTranspose_eq_transpose_mulVec {r q : ℕ} (B : RankRBlock r q)
    (z : Fin (2 ^ q) → ℝ) :
    B.mulVecTranspose z = B.toMatrixᵀ *ᵥ z := by
  rw [RankRBlock.mulVecTranspose_def, RankRBlock.toMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  exact Matrix.mulVec_mulVec z B.R B.Lᵀ

/-- Recursive near-diagonal hierarchical matrix family $\mathcal{N}_q$ of size $2^q \times 2^q$
with local rank bound $r$: a scalar for $q = 0$, and a $2 \times 2$ block matrix with three
low-rank blocks ($\mathcal{R}_{q}$) and a recursive lower-left near-diagonal block
($\mathcal{N}_q$) for $q + 1$. -/
inductive NearDiagHMat (r : ℕ) : ℕ → Type
  /-- Base $1 \times 1$ scalar block at level $q = 0$. -/
  | scalar (a : ℝ) : NearDiagHMat r 0
  /-- Recursive $2 \times 2$ near-diagonal block at level $q + 1$. -/
  | block {q : ℕ} (topLeft topRight : RankRBlock r q) (botLeft : NearDiagHMat r q)
      (botRight : RankRBlock r q) : NearDiagHMat r (q + 1)

/-- Dense matrix realization of a `NearDiagHMat r q` as a `2 ^ q × 2 ^ q` matrix. -/
def NearDiagHMat.toMatrix {r : ℕ} : {q : ℕ} → NearDiagHMat r q →
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ
  | 0, .scalar a => Matrix.of fun _ _ ↦ a
  | _ + 1, .block tl tr bl br =>
      blockTwoByTwo tl.toMatrix tr.toMatrix bl.toMatrix br.toMatrix

/-- Realization of a scalar `NearDiagHMat`. -/
@[simp]
theorem NearDiagHMat.toMatrix_scalar {r : ℕ} (a : ℝ) :
    (NearDiagHMat.scalar (r := r) a).toMatrix = Matrix.of fun _ _ ↦ a := by
  rfl

/-- Realization of a recursive block `NearDiagHMat`. -/
@[simp]
theorem NearDiagHMat.toMatrix_block {r q : ℕ} (tl tr : RankRBlock r q)
    (bl : NearDiagHMat r q) (br : RankRBlock r q) :
    (NearDiagHMat.block tl tr bl br).toMatrix =
      blockTwoByTwo tl.toMatrix tr.toMatrix bl.toMatrix br.toMatrix := by
  rfl

/-- Recursive factored matrix-vector product for `NearDiagHMat`. -/
def NearDiagHMat.matVec {r : ℕ} : {q : ℕ} → NearDiagHMat r q →
    (Fin (2 ^ q) → ℝ) → (Fin (2 ^ q) → ℝ)
  | 0, .scalar a, z => fun _ ↦ a * z 0
  | q + 1, .block tl tr bl br, z =>
      let z₀ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inl j))
      let z₁ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inr j))
      let y₀ : Fin (2 ^ q) → ℝ := tl.mulVec z₀ + tr.mulVec z₁
      let y₁ : Fin (2 ^ q) → ℝ := bl.matVec z₀ + br.mulVec z₁
      fun i ↦ Sum.elim y₀ y₁ (finPowSuccEquiv q i)

/-- Scalar case of `NearDiagHMat.matVec`. -/
@[simp]
theorem NearDiagHMat.matVec_scalar {r : ℕ} (a : ℝ) (z : Fin (2 ^ 0) → ℝ) :
    (NearDiagHMat.scalar (r := r) a).matVec z = fun _ ↦ a * z 0 := by
  rfl

/-- Block case of `NearDiagHMat.matVec`. -/
@[simp]
theorem NearDiagHMat.matVec_block {r q : ℕ} (tl tr : RankRBlock r q)
    (bl : NearDiagHMat r q) (br : RankRBlock r q) (z : Fin (2 ^ (q + 1)) → ℝ) :
    (NearDiagHMat.block tl tr bl br).matVec z =
      fun i ↦
        let z₀ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inl j))
        let z₁ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inr j))
        Sum.elim (tl.mulVec z₀ + tr.mulVec z₁) (bl.matVec z₀ + br.mulVec z₁)
          (finPowSuccEquiv q i) := by
  rfl

/-- Exactness of `NearDiagHMat.matVec`: the recursive factored matvec equals dense
multiplication `N.toMatrix *ᵥ z`. -/
theorem NearDiagHMat.matVec_eq_mulVec {r : ℕ} : {q : ℕ} → (N : NearDiagHMat r q) →
    (z : Fin (2 ^ q) → ℝ) → N.matVec z = N.toMatrix *ᵥ z
  | 0, .scalar a, z => by
    ext i
    rw [NearDiagHMat.matVec_scalar, NearDiagHMat.toMatrix_scalar, Matrix.mulVec, dotProduct]
    simp
  | q + 1, .block tl tr bl br, z => by
    rw [NearDiagHMat.matVec_block, NearDiagHMat.toMatrix_block, blockTwoByTwo_mulVec]
    ext i
    dsimp only
    rw [tl.mulVec_eq_toMatrix_mulVec, tr.mulVec_eq_toMatrix_mulVec,
      bl.matVec_eq_mulVec, br.mulVec_eq_toMatrix_mulVec]

/-- Recursive factored transpose matrix-vector product for `NearDiagHMat`, evaluating
$N^\top z$ without forming dense blocks. -/
def NearDiagHMat.matVecTranspose {r : ℕ} : {q : ℕ} → NearDiagHMat r q →
    (Fin (2 ^ q) → ℝ) → (Fin (2 ^ q) → ℝ)
  | 0, .scalar a, z => fun _ ↦ a * z 0
  | q + 1, .block tl tr bl br, z =>
      let z₀ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inl j))
      let z₁ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inr j))
      let y₀ : Fin (2 ^ q) → ℝ := tl.mulVecTranspose z₀ + bl.matVecTranspose z₁
      let y₁ : Fin (2 ^ q) → ℝ := tr.mulVecTranspose z₀ + br.mulVecTranspose z₁
      fun i ↦ Sum.elim y₀ y₁ (finPowSuccEquiv q i)

/-- Scalar case of `NearDiagHMat.matVecTranspose`. -/
@[simp]
theorem NearDiagHMat.matVecTranspose_scalar {r : ℕ} (a : ℝ) (z : Fin (2 ^ 0) → ℝ) :
    (NearDiagHMat.scalar (r := r) a).matVecTranspose z = fun _ ↦ a * z 0 := by
  rfl

/-- Block case of `NearDiagHMat.matVecTranspose`. -/
@[simp]
theorem NearDiagHMat.matVecTranspose_block {r q : ℕ} (tl tr : RankRBlock r q)
    (bl : NearDiagHMat r q) (br : RankRBlock r q) (z : Fin (2 ^ (q + 1)) → ℝ) :
    (NearDiagHMat.block tl tr bl br).matVecTranspose z =
      fun i ↦
        let z₀ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inl j))
        let z₁ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inr j))
        Sum.elim (tl.mulVecTranspose z₀ + bl.matVecTranspose z₁)
          (tr.mulVecTranspose z₀ + br.mulVecTranspose z₁) (finPowSuccEquiv q i) := by
  rfl

/-- Exactness of `NearDiagHMat.matVecTranspose`: the recursive factored transpose matvec equals
`N.toMatrixᵀ *ᵥ z`. -/
theorem NearDiagHMat.matVecTranspose_eq_mulVec {r : ℕ} : {q : ℕ} → (N : NearDiagHMat r q) →
    (z : Fin (2 ^ q) → ℝ) → N.matVecTranspose z = N.toMatrixᵀ *ᵥ z
  | 0, .scalar a, z => by
    ext i
    rw [NearDiagHMat.matVecTranspose_scalar, NearDiagHMat.toMatrix_scalar, Matrix.mulVec,
      dotProduct]
    simp
  | q + 1, .block tl tr bl br, z => by
    rw [NearDiagHMat.matVecTranspose_block, NearDiagHMat.toMatrix_block,
      transpose_blockTwoByTwo, blockTwoByTwo_mulVec]
    ext i
    dsimp only
    rw [tl.mulVecTranspose_eq_transpose_mulVec, tr.mulVecTranspose_eq_transpose_mulVec,
      bl.matVecTranspose_eq_mulVec, br.mulVecTranspose_eq_transpose_mulVec]

/-- Recursive quadtree hierarchical matrix family $\mathcal{H}_q$ of size $2^q \times 2^q$ with
local rank bound $r$: a scalar at level $q = 0$, and at level $q + 1$ a $2 \times 2$ block matrix
with diagonal blocks in $\mathcal{H}_q$, upper-right block in $\mathcal{N}_q$, and lower-left
block equal to the transpose of a matrix in $\mathcal{N}_q$. -/
inductive QuadtreeHMat (r : ℕ) : ℕ → Type
  /-- Base $1 \times 1$ scalar block at level $q = 0$. -/
  | scalar (a : ℝ) : QuadtreeHMat r 0
  /-- Recursive $2 \times 2$ hierarchical block at level $q + 1$, where `botLeft` enters
  transposed ($\mathcal{N}_q^\top$). -/
  | block {q : ℕ} (topLeft : QuadtreeHMat r q) (topRight : NearDiagHMat r q)
      (botLeft : NearDiagHMat r q) (botRight : QuadtreeHMat r q) : QuadtreeHMat r (q + 1)

/-- Dense matrix realization of a `QuadtreeHMat r q` as a `2 ^ q × 2 ^ q` matrix. -/
def QuadtreeHMat.toMatrix {r : ℕ} : {q : ℕ} → QuadtreeHMat r q →
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ
  | 0, .scalar a => Matrix.of fun _ _ ↦ a
  | _ + 1, .block tl tr bl br =>
      blockTwoByTwo tl.toMatrix tr.toMatrix bl.toMatrixᵀ br.toMatrix

/-- Realization of a scalar `QuadtreeHMat`. -/
@[simp]
theorem QuadtreeHMat.toMatrix_scalar {r : ℕ} (a : ℝ) :
    (QuadtreeHMat.scalar (r := r) a).toMatrix = Matrix.of fun _ _ ↦ a := by
  rfl

/-- Realization of a recursive block `QuadtreeHMat`. -/
@[simp]
theorem QuadtreeHMat.toMatrix_block {r q : ℕ} (tl : QuadtreeHMat r q)
    (tr bl : NearDiagHMat r q) (br : QuadtreeHMat r q) :
    (QuadtreeHMat.block tl tr bl br).toMatrix =
      blockTwoByTwo tl.toMatrix tr.toMatrix bl.toMatrixᵀ br.toMatrix := by
  rfl

/-- Recursive factored matrix-vector product for `QuadtreeHMat`. -/
def QuadtreeHMat.matVec {r : ℕ} : {q : ℕ} → QuadtreeHMat r q →
    (Fin (2 ^ q) → ℝ) → (Fin (2 ^ q) → ℝ)
  | 0, .scalar a, z => fun _ ↦ a * z 0
  | q + 1, .block tl tr bl br, z =>
      let z₀ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inl j))
      let z₁ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inr j))
      let y₀ : Fin (2 ^ q) → ℝ := tl.matVec z₀ + tr.matVec z₁
      let y₁ : Fin (2 ^ q) → ℝ := bl.matVecTranspose z₀ + br.matVec z₁
      fun i ↦ Sum.elim y₀ y₁ (finPowSuccEquiv q i)

/-- Scalar case of `QuadtreeHMat.matVec`. -/
@[simp]
theorem QuadtreeHMat.matVec_scalar {r : ℕ} (a : ℝ) (z : Fin (2 ^ 0) → ℝ) :
    (QuadtreeHMat.scalar (r := r) a).matVec z = fun _ ↦ a * z 0 := by
  rfl

/-- Block case of `QuadtreeHMat.matVec`. -/
@[simp]
theorem QuadtreeHMat.matVec_block {r q : ℕ} (tl : QuadtreeHMat r q)
    (tr bl : NearDiagHMat r q) (br : QuadtreeHMat r q) (z : Fin (2 ^ (q + 1)) → ℝ) :
    (QuadtreeHMat.block tl tr bl br).matVec z =
      fun i ↦
        let z₀ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inl j))
        let z₁ : Fin (2 ^ q) → ℝ := fun j ↦ z ((finPowSuccEquiv q).symm (Sum.inr j))
        Sum.elim (tl.matVec z₀ + tr.matVec z₁) (bl.matVecTranspose z₀ + br.matVec z₁)
          (finPowSuccEquiv q i) := by
  rfl

/-- Exactness of `QuadtreeHMat.matVec`: the recursive hierarchical matvec equals dense
multiplication `H.toMatrix *ᵥ z`. -/
theorem QuadtreeHMat.matVec_eq_mulVec {r : ℕ} : {q : ℕ} → (H : QuadtreeHMat r q) →
    (z : Fin (2 ^ q) → ℝ) → H.matVec z = H.toMatrix *ᵥ z
  | 0, .scalar a, z => by
    ext i
    rw [QuadtreeHMat.matVec_scalar, QuadtreeHMat.toMatrix_scalar, Matrix.mulVec, dotProduct]
    simp
  | q + 1, .block tl tr bl br, z => by
    rw [QuadtreeHMat.matVec_block, QuadtreeHMat.toMatrix_block, blockTwoByTwo_mulVec]
    ext i
    dsimp only
    rw [tl.matVec_eq_mulVec, tr.matVec_eq_mulVec, bl.matVecTranspose_eq_mulVec,
      br.matVec_eq_mulVec]

end RecursiveHierarchicalMatrices

/-! ### Work Recurrences and Near-Linear Complexity Bounds -/

section WorkRecurrencesAndComplexity

/-- Cost $W_{\mathcal{R}}(q) = c \, r \, 2^q$ of multiplying a rank-$r$ matrix of size
$2^q \times 2^q$ by a vector. -/
def workR (c : ℝ) (r q : ℕ) : ℝ :=
  c * (r : ℝ) * (2 : ℝ) ^ q

/-- Definitional unfolding of `workR`. -/
theorem workR_def (c : ℝ) (r q : ℕ) :
    workR c r q = c * (r : ℝ) * (2 : ℝ) ^ q := by
  rfl

/-- Exact recursive cost $W_{\mathcal{N}}(q)$ of multiplying a matrix in $\mathcal{N}_q$ by a
vector: $W_{\mathcal{N}}(0) = 1$ and
$W_{\mathcal{N}}(q + 1) = W_{\mathcal{N}}(q) + 3 \, W_{\mathcal{R}}(q)$. -/
def workN (c : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | q + 1 => workN c r q + 3 * workR c r q

/-- Base case $W_{\mathcal{N}}(0) = 1$. -/
@[simp]
theorem workN_zero (c : ℝ) (r : ℕ) : workN c r 0 = 1 := by
  rfl

/-- Recursive step for `workN`. -/
@[simp]
theorem workN_succ (c : ℝ) (r q : ℕ) :
    workN c r (q + 1) = workN c r q + 3 * workR c r q := by
  rfl

/-- Closed-form solution of the near-diagonal work recurrence:
$W_{\mathcal{N}}(q) = 3 c r (2^q - 1) + 1$. -/
theorem workN_eq (c : ℝ) (r q : ℕ) :
    workN c r q = 3 * c * (r : ℝ) * ((2 : ℝ) ^ q - 1) + 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [workN_succ, ih, workR_def, pow_succ]
    ring

/-- Exact coupled recursive cost $W_{\mathcal{H}}(q)$ of multiplying a matrix in $\mathcal{H}_q$
by a vector: $W_{\mathcal{H}}(0) = 1$ and
$W_{\mathcal{H}}(q + 1) = 2 \, W_{\mathcal{H}}(q) + 2 \, W_{\mathcal{N}}(q)$. -/
def workH (c : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | q + 1 => 2 * workH c r q + 2 * workN c r q

/-- Base case $W_{\mathcal{H}}(0) = 1$. -/
@[simp]
theorem workH_zero (c : ℝ) (r : ℕ) : workH c r 0 = 1 := by
  rfl

/-- Recursive step for `workH`. -/
@[simp]
theorem workH_succ (c : ℝ) (r q : ℕ) :
    workH c r (q + 1) = 2 * workH c r q + 2 * workN c r q := by
  rfl

/-- Exact closed-form solution of the coupled hierarchical work recurrence:
$W_{\mathcal{H}}(q) = (1 + 3 c r q) 2^q - (6 c r - 2)(2^q - 1)$. -/
theorem workH_eq (c : ℝ) (r q : ℕ) :
    workH c r q =
      (1 + 3 * c * (r : ℝ) * (q : ℝ)) * (2 : ℝ) ^ q -
        (6 * c * (r : ℝ) - 2) * ((2 : ℝ) ^ q - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [workH_succ, ih, workN_eq, pow_succ, Nat.cast_succ]
    ring

/-- Asymptotic hierarchical work recurrence obtained by replacing $W_{\mathcal{N}}(q)$ with its
leading term $3 c r 2^q$: $W_{\mathcal{H}}^{\mathrm{asymp}}(0) = 1$ and
$W_{\mathcal{H}}^{\mathrm{asymp}}(q + 1) = 2 W_{\mathcal{H}}^{\mathrm{asymp}}(q) + 6 c r 2^q$. -/
def workHAsymp (c : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | q + 1 => 2 * workHAsymp c r q + 6 * c * (r : ℝ) * (2 : ℝ) ^ q

/-- Base case $W_{\mathcal{H}}^{\mathrm{asymp}}(0) = 1$. -/
@[simp]
theorem workHAsymp_zero (c : ℝ) (r : ℕ) : workHAsymp c r 0 = 1 := by
  rfl

/-- Recursive step for `workHAsymp`. -/
@[simp]
theorem workHAsymp_succ (c : ℝ) (r q : ℕ) :
    workHAsymp c r (q + 1) = 2 * workHAsymp c r q + 6 * c * (r : ℝ) * (2 : ℝ) ^ q := by
  rfl

/-- Exact closed-form solution of the asymptotic hierarchical work recurrence:
$W_{\mathcal{H}}^{\mathrm{asymp}}(q) = (1 + 3 c r q) 2^q$. -/
theorem workHAsymp_eq (c : ℝ) (r q : ℕ) :
    workHAsymp c r q = (1 + 3 * c * (r : ℝ) * (q : ℝ)) * (2 : ℝ) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [workHAsymp_succ, ih, pow_succ, Nat.cast_succ]
    ring

/-- Whenever $3 c r \ge 1$, the exact coupled recurrence `workH` is bounded above by the
asymptotic recurrence `workHAsymp`. -/
theorem workH_le_workHAsymp {c : ℝ} {r : ℕ} (hcr : 1 ≤ 3 * c * (r : ℝ)) (q : ℕ) :
    workH c r q ≤ workHAsymp c r q := by
  rw [workH_eq, workHAsymp_eq]
  have h1 : 0 ≤ 6 * c * (r : ℝ) - 2 := by linarith
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith

/-- One-dimensional hierarchical matvec complexity bound $\mathcal{O}(n_k \log^2 n_k)$:
for $n_k = 2^q$ with $q \ge 1$, $c > 0$, and logarithmic local rank $r \le C_r \log n_k$,
$W_{\mathcal{H}}^{\mathrm{asymp}}(q) \le C_1 n_k (\log n_k)^2$ with explicit constant
$C_1 = (\log 2)^{-2} + 3 c C_r / \log 2$. -/
theorem workHAsymp_le_log_sq {q n_k r : ℕ} (hq : 1 ≤ q) (hn : n_k = 2 ^ q)
    {c C_r : ℝ} (hc : 0 < c) (hr : (r : ℝ) ≤ C_r * Real.log (n_k : ℝ)) :
    workHAsymp c r q ≤
      (1 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) *
        (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 := by
  rw [workHAsymp_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hnk : (n_k : ℝ) = (2 : ℝ) ^ q := by rw [hn]; push_cast; rfl
  have hlog_nk : Real.log (n_k : ℝ) = (q : ℝ) * Real.log 2 := by rw [hnk, Real.log_pow]
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1_le : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * (Real.log (n_k : ℝ)) ^ 2 := by
    rw [hlog_nk, mul_pow, show 1 / (Real.log 2) ^ 2 * ((q : ℝ) ^ 2 * (Real.log 2) ^ 2) =
      (q : ℝ) ^ 2 by field_simp [hlog2.ne']]
    nlinarith
  have h2_le : 3 * c * (r : ℝ) * (q : ℝ) ≤
      (3 * c * C_r / Real.log 2) * (Real.log (n_k : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3 * c * (q : ℝ))
    have hq_eq : (q : ℝ) = Real.log (n_k : ℝ) / Real.log 2 := by
      rw [hlog_nk]; field_simp [hlog2.ne']
    have hrew : 3 * c * (q : ℝ) * (C_r * Real.log (n_k : ℝ)) =
        (3 * c * C_r / Real.log 2) * (Real.log (n_k : ℝ)) ^ 2 := by
      rw [hq_eq]; field_simp [hlog2.ne']
    linarith [show 3 * c * (r : ℝ) * (q : ℝ) = 3 * c * (q : ℝ) * (r : ℝ) by ring]
  rw [← hnk]
  have hsum : 1 + 3 * c * (r : ℝ) * (q : ℝ) ≤
      (1 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) * (Real.log (n_k : ℝ)) ^ 2 := by linarith
  linarith [mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg n_k),
    show ((1 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) * (Real.log (n_k : ℝ)) ^ 2) *
      (n_k : ℝ) = (1 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) *
      (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 by ring]

/-- One-dimensional hierarchical matvec complexity bound $\mathcal{O}(n_k \log^2 n_k)$ for the
exact coupled work recurrence `workH`: for $n_k = 2^q$ with $q \ge 1$, $c > 0$, and logarithmic
local rank $r \le C_r \log n_k$,
$W_{\mathcal{H}}(q) \le (3 / (\log 2)^2 + 3 c C_r / \log 2) n_k (\log n_k)^2$. -/
theorem workH_le_log_sq {q n_k r : ℕ} (hq : 1 ≤ q) (hn : n_k = 2 ^ q)
    {c C_r : ℝ} (hc : 0 < c) (hr : (r : ℝ) ≤ C_r * Real.log (n_k : ℝ)) :
    workH c r q ≤
      (3 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) *
        (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hnk : (n_k : ℝ) = (2 : ℝ) ^ q := by rw [hn]; push_cast; rfl
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hwork : workH c r q ≤ workHAsymp c r q + 2 * (n_k : ℝ) := by
    rw [workH_eq, workHAsymp_eq, hnk]
    have : 0 ≤ 6 * c * (r : ℝ) * ((2 : ℝ) ^ q - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h1_le)
    linarith
  have hasymp := workHAsymp_le_log_sq hq hn hc hr
  have hlog_ge : Real.log 2 ≤ Real.log (n_k : ℝ) := by
    rw [hnk, Real.log_pow]
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have h2_le : 2 * (n_k : ℝ) ≤ (2 / (Real.log 2) ^ 2) * (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 := by
    have hdiv : (1 : ℝ) ≤ (Real.log (n_k : ℝ)) ^ 2 / (Real.log 2) ^ 2 :=
      (one_le_div (sq_pos_of_pos hlog2)).mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * (n_k : ℝ))
    linarith [show 2 * (n_k : ℝ) * ((Real.log (n_k : ℝ)) ^ 2 / (Real.log 2) ^ 2) =
      (2 / (Real.log 2) ^ 2) * (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 by ring]
  have hsum :
      (1 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) * (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 +
        (2 / (Real.log 2) ^ 2) * (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 =
      (3 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) * (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 := by
    ring
  linarith

/-- Logarithmic upper bound on `optimalLocalRank` on dyadic grids $n_k = 2^q$ ($q \ge 1$):
absorbing the constant term via $\log 2 \le \log n_k$ gives
$\mathrm{optimalLocalRank}(\varepsilon_{\mathrm{TOL}}, C, \alpha, \eta, n_k) \le C_r \log n_k$. -/
theorem optimalLocalRank_le_mul_log {q n_k : ℕ} (hq : 1 ≤ q) (hn : n_k = 2 ^ q)
    {ε_tol C α η : ℝ} (hε : 0 < ε_tol) (hC : 0 < C)
    (hρ_pos : 0 < α * η / 4) (hρ_lt : α * η / 4 < 1) :
    ((optimalLocalRank ε_tol C α η n_k : ℕ) : ℝ) ≤
      ((max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) + 1) / Real.log 2 +
        1 / (-Real.log (α * η / 4))) * Real.log (n_k : ℝ) := by
  have hn_pos : 0 < n_k := by rw [hn]; positivity
  have hbase := optimalLocalRank_le_const_add_mul_log hε hC hn_pos hρ_pos hρ_lt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog_ge : Real.log 2 ≤ Real.log (n_k : ℝ) := by
    rw [show (n_k : ℝ) = (2 : ℝ) ^ q by rw [hn]; push_cast; rfl, Real.log_pow]
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  set A : ℝ := max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) + 1
  have hA : 0 ≤ A := by linarith [le_max_left (0 : ℝ) (Real.log (ε_tol / C) / Real.log (α * η / 4))]
  have hdiv := (le_div_iff₀ hlog2).mpr (mul_le_mul_of_nonneg_left hlog_ge hA)
  linarith [show A * Real.log (n_k : ℝ) / Real.log 2 =
    (A / Real.log 2) * Real.log (n_k : ℝ) by ring]

/-- One-dimensional hierarchical matvec complexity bound $\mathcal{O}(n_k \log^2 n_k)$ for `workH`
with adaptive Chebyshev local rank `optimalLocalRank`. -/
theorem workH_optimalLocalRank_le_log_sq {q n_k : ℕ} (hq : 1 ≤ q) (hn : n_k = 2 ^ q)
    {c ε_tol C α η : ℝ} (hc : 0 < c) (hε : 0 < ε_tol) (hC : 0 < C)
    (hρ_pos : 0 < α * η / 4) (hρ_lt : α * η / 4 < 1) :
    let C_r := (max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) + 1) / Real.log 2 +
      1 / (-Real.log (α * η / 4))
    workH c (optimalLocalRank ε_tol C α η n_k) q ≤
      (3 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) *
        (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 :=
  workH_le_log_sq hq hn hc (optimalLocalRank_le_mul_log hq hn hε hC hρ_pos hρ_lt)

/-- One-dimensional asymptotic hierarchical matvec complexity bound $\mathcal{O}(n_k \log^2 n_k)$
for `workHAsymp` with adaptive Chebyshev local rank `optimalLocalRank`. -/
theorem workHAsymp_optimalLocalRank_le_log_sq {q n_k : ℕ} (hq : 1 ≤ q) (hn : n_k = 2 ^ q)
    {c ε_tol C α η : ℝ} (hc : 0 < c) (hε : 0 < ε_tol) (hC : 0 < C)
    (hρ_pos : 0 < α * η / 4) (hρ_lt : α * η / 4 < 1) :
    let C_r := (max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) + 1) / Real.log 2 +
      1 / (-Real.log (α * η / 4))
    workHAsymp c (optimalLocalRank ε_tol C α η n_k) q ≤
      (1 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2) *
        (n_k : ℝ) * (Real.log (n_k : ℝ)) ^ 2 :=
  workHAsymp_le_log_sq hq hn hc (optimalLocalRank_le_mul_log hq hn hε hC hρ_pos hρ_lt)

/-- Sum of squares of nonnegative reals is bounded by the square of their sum. -/
private theorem sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, (f a) ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum_s : 0 ≤ ∑ b ∈ s, f b := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith [mul_nonneg hfa hsum_s]

/-- For positive integer grid sizes $n_1, \dots, n_d \ge 1$, the sum of squared logarithms is at
most the squared logarithm of their product:
$\sum_{k=1}^d (\log n_k)^2 \le (\log \prod_{k=1}^d n_k)^2$. -/
theorem sum_log_sq_le_sq_log_prod {d : ℕ} (n : Fin d → ℕ) (hn : ∀ k, 1 ≤ n k) :
    ∑ k : Fin d, (Real.log (n k : ℝ)) ^ 2 ≤
      (Real.log ((∏ k : Fin d, n k : ℕ) : ℝ)) ^ 2 := by
  have hlog_prod :
      Real.log ((∏ k : Fin d, n k : ℕ) : ℝ) = ∑ k : Fin d, Real.log (n k : ℝ) := by
    rw [Nat.cast_prod]
    exact Real.log_prod fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hn k))
  rw [hlog_prod]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun k _ ↦
    Real.log_nonneg (by exact_mod_cast hn k)

/-- Combined $d$-dimensional near-linear matvec complexity $\mathcal{O}(n \log^2 n)$: combining
Kronecker 1D reduction with $\mathcal{O}(n_k \log^2 n_k)$ 1D hierarchical matvec costs yields a
total cost at most $C_1 n (\log n)^2$ where $n = \prod_{k=1}^d n_k$. -/
theorem step1_step2_cost_le_n_log_sq {d : ℕ} (n : Fin d → ℕ) (hn : ∀ k, 1 ≤ n k)
    (cost1D : Fin d → ℝ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hcost : ∀ k, cost1D k ≤ C₁ * (n k : ℝ) * (Real.log (n k : ℝ)) ^ 2) :
    kronMulVecCost n cost1D ≤
      C₁ * ((∏ k : Fin d, n k : ℕ) : ℝ) *
        (Real.log ((∏ k : Fin d, n k : ℕ) : ℝ)) ^ 2 := by
  rw [kronMulVecCost_eq_sum_prod_erase]
  have hstep1 :
      ∑ k : Fin d, (∏ i ∈ Finset.univ.erase k, (n i : ℝ)) * cost1D k ≤
        ∑ k : Fin d, (∏ i ∈ Finset.univ.erase k, (n i : ℝ)) *
          (C₁ * (n k : ℝ) * (Real.log (n k : ℝ)) ^ 2) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_left (hcost k) ?_
    exact Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (n i)
  have hfactor :
      ∑ k : Fin d, (∏ i ∈ Finset.univ.erase k, (n i : ℝ)) *
          (C₁ * (n k : ℝ) * (Real.log (n k : ℝ)) ^ 2) =
        C₁ * ((∏ k : Fin d, n k : ℕ) : ℝ) * ∑ k : Fin d, (Real.log (n k : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hprod :
        (n k : ℝ) * ∏ i ∈ Finset.univ.erase k, (n i : ℝ) = ((∏ i : Fin d, n i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      exact Finset.mul_prod_erase Finset.univ (fun i ↦ (n i : ℝ)) (Finset.mem_univ k)
    calc
      (∏ i ∈ Finset.univ.erase k, (n i : ℝ)) * (C₁ * (n k : ℝ) * (Real.log (n k : ℝ)) ^ 2)
          = C₁ * ((n k : ℝ) * ∏ i ∈ Finset.univ.erase k, (n i : ℝ)) *
              (Real.log (n k : ℝ)) ^ 2 := by ring
      _ = C₁ * ((∏ i : Fin d, n i : ℕ) : ℝ) * (Real.log (n k : ℝ)) ^ 2 := by rw [hprod]
  have hcoeff : 0 ≤ C₁ * ((∏ k : Fin d, n k : ℕ) : ℝ) :=
    mul_nonneg hC₁ (Nat.cast_nonneg _)
  calc
    ∑ k : Fin d, (∏ i ∈ Finset.univ.erase k, (n i : ℝ)) * cost1D k
        ≤ C₁ * ((∏ k : Fin d, n k : ℕ) : ℝ) * ∑ k : Fin d, (Real.log (n k : ℝ)) ^ 2 :=
          hstep1.trans_eq hfactor
    _ ≤ C₁ * ((∏ k : Fin d, n k : ℕ) : ℝ) *
          (Real.log ((∏ k : Fin d, n k : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_log_sq_le_sq_log_prod n hn) hcoeff

/-- Overall near-linear Sinkhorn complexity bound $\mathcal{O}(n \log^3 n)$: after
$K \le C_K \log n$ iterations each bounded by `step1_step2_cost_le_n_log_sq`, the total cost is
at most $(C_K C_1) n (\log n)^3$. -/
theorem overall_sinkhorn_cost_le_n_log_cube {d : ℕ} (n : Fin d → ℕ) (hn : ∀ k, 1 ≤ n k)
    (cost1D : Fin d → ℝ) {C₁ C_K : ℝ} (hC₁ : 0 ≤ C₁)
    (hcost : ∀ k, cost1D k ≤ C₁ * (n k : ℝ) * (Real.log (n k : ℝ)) ^ 2)
    {K : ℕ} (hK : (K : ℝ) ≤ C_K * Real.log ((∏ k : Fin d, n k : ℕ) : ℝ)) :
    (K : ℝ) * kronMulVecCost n cost1D ≤
      (C_K * C₁) * ((∏ k : Fin d, n k : ℕ) : ℝ) *
        (Real.log ((∏ k : Fin d, n k : ℕ) : ℝ)) ^ 3 := by
  set N : ℝ := ((∏ k : Fin d, n k : ℕ) : ℝ)
  have hiter : kronMulVecCost n cost1D ≤ C₁ * N * (Real.log N) ^ 2 :=
    step1_step2_cost_le_n_log_sq n hn cost1D hC₁ hcost
  have hRHS_nonneg : 0 ≤ C₁ * N * (Real.log N) ^ 2 := by
    have hN : 0 ≤ N := Nat.cast_nonneg _
    positivity
  calc
    (K : ℝ) * kronMulVecCost n cost1D
        ≤ (K : ℝ) * (C₁ * N * (Real.log N) ^ 2) :=
          mul_le_mul_of_nonneg_left hiter (Nat.cast_nonneg K)
    _ ≤ (C_K * Real.log N) * (C₁ * N * (Real.log N) ^ 2) :=
          mul_le_mul_of_nonneg_right hK hRHS_nonneg
    _ = (C_K * C₁) * N * (Real.log N) ^ 3 := by ring

/-- End-to-end $d$-dimensional adaptive hierarchical matvec complexity $\mathcal{O}(n \log^2 n)$
composing `kronMulVecCost`, `workH`, and `optimalLocalRank` on dyadic grids $n_k = 2^{q_k}$. -/
theorem kronMulVecCost_workH_optimalLocalRank_le_n_log_sq {d : ℕ} (q n : Fin d → ℕ)
    (hq : ∀ k, 1 ≤ q k) (hn : ∀ k, n k = 2 ^ q k)
    {c ε_tol C α η : ℝ} (hc : 0 < c) (hε : 0 < ε_tol) (hC : 0 < C)
    (hρ_pos : 0 < α * η / 4) (hρ_lt : α * η / 4 < 1) :
    let C_r := (max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) + 1) / Real.log 2 +
      1 / (-Real.log (α * η / 4))
    let C₁ := 3 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2
    kronMulVecCost n (fun k ↦ workH c (optimalLocalRank ε_tol C α η (n k)) (q k)) ≤
      C₁ * ((∏ k : Fin d, n k : ℕ) : ℝ) *
        (Real.log ((∏ k : Fin d, n k : ℕ) : ℝ)) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hneg : 0 < -Real.log (α * η / 4) := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt)
  have hmax : (0 : ℝ) ≤ max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) := le_max_left _ _
  exact step1_step2_cost_le_n_log_sq n (fun k ↦ by rw [hn k]; exact Nat.one_le_two_pow) _
    (by positivity) fun k ↦ workH_optimalLocalRank_le_log_sq (hq k) (hn k) hc hε hC hρ_pos hρ_lt

/-- End-to-end $d$-dimensional adaptive hierarchical Sinkhorn complexity $\mathcal{O}(n \log^3 n)$
composing $K \le C_K \log n$ iterations of `kronMulVecCost`, `workH`, and `optimalLocalRank` on
dyadic grids $n_k = 2^{q_k}$. -/
theorem overall_sinkhorn_adaptive_hMatrix_cost_le_n_log_cube {d : ℕ} (q n : Fin d → ℕ)
    (hq : ∀ k, 1 ≤ q k) (hn : ∀ k, n k = 2 ^ q k)
    {c ε_tol C α η C_K : ℝ} (hc : 0 < c) (hε : 0 < ε_tol) (hC : 0 < C)
    (hρ_pos : 0 < α * η / 4) (hρ_lt : α * η / 4 < 1)
    {K : ℕ} (hK : (K : ℝ) ≤ C_K * Real.log ((∏ k : Fin d, n k : ℕ) : ℝ)) :
    let C_r := (max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) + 1) / Real.log 2 +
      1 / (-Real.log (α * η / 4))
    let C₁ := 3 / (Real.log 2) ^ 2 + 3 * c * C_r / Real.log 2
    (K : ℝ) * kronMulVecCost n (fun k ↦ workH c (optimalLocalRank ε_tol C α η (n k)) (q k)) ≤
      (C_K * C₁) * ((∏ k : Fin d, n k : ℕ) : ℝ) *
        (Real.log ((∏ k : Fin d, n k : ℕ) : ℝ)) ^ 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hneg : 0 < -Real.log (α * η / 4) := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt)
  have hmax : (0 : ℝ) ≤ max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) := le_max_left _ _
  exact overall_sinkhorn_cost_le_n_log_cube n (fun k ↦ by rw [hn k]; exact Nat.one_le_two_pow) _
    (by positivity)
    (fun k ↦ workH_optimalLocalRank_le_log_sq (hq k) (hn k) hc hε hC hρ_pos hρ_lt) hK

end WorkRecurrencesAndComplexity

/-! ### Hierarchical Low-Rank Sinkhorn Algorithm and Exactness -/

section HierarchicalSinkhornAlgorithm

universe u

/-- Kronecker-factored matrix-vector product procedure computing
$(Q_{\mathrm{H}}^{(d)} \otimes \dots \otimes Q_{\mathrm{H}}^{(1)}) z$ via `kronMulVec`. -/
def mvm1 {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (z : KronIdx d ι → ℝ) :
    KronIdx d ι → ℝ :=
  kronMulVec Q_H z

/-- Definitional unfolding of `mvm1`. -/
theorem mvm1_def {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (z : KronIdx d ι → ℝ) :
    mvm1 Q_H z = kronMulVec Q_H z := by
  rfl

/-- Sum-of-Kronecker-products matrix-vector product procedure computing
$\sum_{k=1}^d (A_k^{(d)} \otimes \dots \otimes A_k^{(1)}) z$, where $A_k^{(m)} =
\hat{Q}_{\mathrm{H}}^{(m)}$ for $k = m$ and $Q_{\mathrm{H}}^{(m)}$ otherwise. -/
def mvm2 {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H Qhat_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (z : KronIdx d ι → ℝ) :
    KronIdx d ι → ℝ :=
  ∑ k : Fin d, kronMulVec (fun m ↦ if k = m then Qhat_H m else Q_H m) z

/-- Definitional unfolding of `mvm2`. -/
theorem mvm2_def {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H Qhat_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (z : KronIdx d ι → ℝ) :
    mvm2 Q_H Qhat_H z =
      ∑ k : Fin d, kronMulVec (fun m ↦ if k = m then Qhat_H m else Q_H m) z := by
  rfl

/-- Exactness of `mvm1` when supplied with the exact 1D Gibbs kernels:
`mvm1` computes $Q z$ for the separable cost $C = C^{(d)} \oplus \dots \oplus C^{(1)}$. -/
theorem mvm1_exact {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (lam : ℝ) (z : KronIdx d ι → ℝ) :
    mvm1 (fun k ↦ gibbsKernel (C k) lam) z = gibbsKernel (kronSumOnes C) lam *ᵥ z := by
  rw [mvm1_def, gibbsKernel_kronSumOnes_mulVec]

/-- Exactness of `mvm2` when supplied with the exact 1D Gibbs and cost-weighted Gibbs kernels:
`mvm2` computes $\hat{Q} z$ for the separable cost $C = C^{(d)} \oplus \dots \oplus C^{(1)}$. -/
theorem mvm2_exact {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (lam : ℝ) (z : KronIdx d ι → ℝ) :
    mvm2 (fun k ↦ gibbsKernel (C k) lam) (fun k ↦ weightedGibbsKernel (C k) lam) z =
      weightedGibbsKernel (kronSumOnes C) lam *ᵥ z := by
  rw [mvm2_def, weightedGibbsKernel_kronSumOnes_mulVec]

/-- Initial uniform scaling vector $u^{(0)} = \mathbf{1}_n / n$ for the hierarchical Sinkhorn
loop. -/
noncomputable def algSinkhornInitU {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)] : KronIdx d ι → ℝ :=
  fun _ ↦ (1 : ℝ) / (Fintype.card (KronIdx d ι) : ℝ)

/-- Definitional unfolding of `algSinkhornInitU`. -/
theorem algSinkhornInitU_def {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)] :
    (algSinkhornInitU : KronIdx d ι → ℝ) =
      fun _ ↦ (1 : ℝ) / (Fintype.card (KronIdx d ι) : ℝ) := by
  rfl

/-- Pointwise evaluation of `algSinkhornInitU`. -/
@[simp]
theorem algSinkhornInitU_apply {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (i : KronIdx d ι) :
    algSinkhornInitU (d := d) (ι := ι) i = (1 : ℝ) / (Fintype.card (KronIdx d ι) : ℝ) := by
  rfl

/-- On a nonempty grid, every entry of `algSinkhornInitU` is strictly positive. -/
theorem algSinkhornInitU_pos {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    [∀ k : Fin d, Nonempty (ι k)] (i : KronIdx d ι) :
    0 < algSinkhornInitU (d := d) (ι := ι) i := by
  rw [algSinkhornInitU_apply]
  exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)

/-- On a nonempty grid, `algSinkhornInitU` belongs to the probability simplex. -/
theorem algSinkhornInitU_mem_probSimplex {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)] [∀ k : Fin d, Nonempty (ι k)] :
    (algSinkhornInitU : KronIdx d ι → ℝ) ∈ probSimplex (KronIdx d ι) := by
  rw [mem_probSimplex]
  refine ⟨fun i ↦ (algSinkhornInitU_pos i).le, ?_⟩
  simp only [algSinkhornInitU_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (KronIdx d ι) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hcard]

/-- Initial column scaling vector $v^{(0)} = g \oslash \mathrm{MVM1}(Q_{\mathrm{H}}, u^{(0)})$
for the hierarchical Sinkhorn loop. -/
noncomputable def algSinkhornInitV {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (g : KronIdx d ι → ℝ) :
    KronIdx d ι → ℝ :=
  fun i ↦ g i / mvm1 Q_H algSinkhornInitU i

/-- Definitional unfolding of `algSinkhornInitV`. -/
theorem algSinkhornInitV_def {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (g : KronIdx d ι → ℝ) :
    algSinkhornInitV Q_H g = fun i ↦ g i / mvm1 Q_H algSinkhornInitU i := by
  rfl

/-- Pointwise evaluation of `algSinkhornInitV`. -/
@[simp]
theorem algSinkhornInitV_apply {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (g : KronIdx d ι → ℝ) (i : KronIdx d ι) :
    algSinkhornInitV Q_H g i = g i / mvm1 Q_H algSinkhornInitU i := by
  rfl

/-- One iteration of the hierarchical Sinkhorn loop updating $(u, v)$ to
$(f \oslash \mathrm{MVM1}(Q_{\mathrm{H}}, v), g \oslash \mathrm{MVM1}(Q_{\mathrm{H}}, u))$.
Because the second update calls `mvm1 Q_H u` without transposing $Q_{\mathrm{H}}$, it coincides
with the transposed Sinkhorn update $g \oslash (Q^\top u)$ whenever the one-dimensional cost
matrices $C^{(k)}$ (and hence $Q$) are symmetric. -/
noncomputable def algSinkhornStep {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (f g : KronIdx d ι → ℝ)
    (uv : (KronIdx d ι → ℝ) × (KronIdx d ι → ℝ)) :
    (KronIdx d ι → ℝ) × (KronIdx d ι → ℝ) :=
  (fun i ↦ f i / mvm1 Q_H uv.2 i, fun i ↦ g i / mvm1 Q_H uv.1 i)

/-- Definitional unfolding of `algSinkhornStep`. -/
theorem algSinkhornStep_def {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (f g : KronIdx d ι → ℝ)
    (uv : (KronIdx d ι → ℝ) × (KronIdx d ι → ℝ)) :
    algSinkhornStep Q_H f g uv =
      (fun i ↦ f i / mvm1 Q_H uv.2 i, fun i ↦ g i / mvm1 Q_H uv.1 i) := by
  rfl

/-- First component update of `algSinkhornStep`. -/
@[simp]
theorem algSinkhornStep_fst_apply {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (f g : KronIdx d ι → ℝ)
    (uv : (KronIdx d ι → ℝ) × (KronIdx d ι → ℝ)) (i : KronIdx d ι) :
    (algSinkhornStep Q_H f g uv).1 i = f i / mvm1 Q_H uv.2 i := by
  rfl

/-- Second component update of `algSinkhornStep`. -/
@[simp]
theorem algSinkhornStep_snd_apply {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (f g : KronIdx d ι → ℝ)
    (uv : (KronIdx d ι → ℝ) × (KronIdx d ι → ℝ)) (i : KronIdx d ι) :
    (algSinkhornStep Q_H f g uv).2 i = g i / mvm1 Q_H uv.1 i := by
  rfl

/-- Output readout of the hierarchical Sinkhorn algorithm:
$(\mathrm{MVM2}(Q_{\mathrm{H}}, \hat{Q}_{\mathrm{H}}, v)^\top u)^{1/p}$. -/
noncomputable def algSinkhornOutput {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)]
    (Q_H Qhat_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (p : ℝ)
    (u v : KronIdx d ι → ℝ) : ℝ :=
  (dotProduct (mvm2 Q_H Qhat_H v) u) ^ (1 / p)

/-- Definitional unfolding of `algSinkhornOutput`. -/
theorem algSinkhornOutput_def {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (Q_H Qhat_H : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (p : ℝ)
    (u v : KronIdx d ι → ℝ) :
    algSinkhornOutput Q_H Qhat_H p u v =
      (dotProduct (mvm2 Q_H Qhat_H v) u) ^ (1 / p) := by
  rfl

/-- Exactness of `algSinkhornOutput`: with exact 1D Gibbs and weighted Gibbs kernels and an
exact scaling pair $(u, v)$ for $P_\lambda$, the algorithm readout equals the exact
$p$-Sinkhorn divergence $S_{p, \lambda}(f, g)$. -/
theorem algSinkhornOutput_exact {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)] [∀ k : Fin d, DecidableEq (ι k)]
    {C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ} {p lam : ℝ}
    {f g u v : KronIdx d ι → ℝ}
    (hP : regOptimalPlan (kronSumOnes C) lam f g =
      Matrix.diagonal u * gibbsKernel (kronSumOnes C) lam * Matrix.diagonal v) :
    algSinkhornOutput (fun k ↦ gibbsKernel (C k) lam)
      (fun k ↦ weightedGibbsKernel (C k) lam) p u v =
      sinkhornDivergence (kronSumOnes C) p lam f g := by
  rw [algSinkhornOutput_def, mvm2_exact, dotProduct_comm,
    sinkhornDivergence_eq_rpow_quadForm hP]

/-- Fixed-point exactness of the hierarchical Sinkhorn loop: for symmetric 1D costs $C^{(k)}$
(`hCsym`), calling `mvm1 Q_H u` without transposing $Q_{\mathrm{H}}$ coincides with the transposed
Sinkhorn update $Q^\top u$, so any strictly positive fixed point $(u, v)$ of `algSinkhornStep`
with exact 1D Gibbs kernels yields the exact $p$-Sinkhorn divergence via `algSinkhornOutput`. -/
theorem algSinkhornOutput_exact_of_fixedPoint {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)]
    {C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ} (hCsym : ∀ k, (C k)ᵀ = C k)
    {p lam : ℝ} (hlam : 0 < lam) {f g u v : KronIdx d ι → ℝ}
    (hf : f ∈ probSimplex (KronIdx d ι)) (hg : g ∈ probSimplex (KronIdx d ι))
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hfix : algSinkhornStep (fun k ↦ gibbsKernel (C k) lam) f g (u, v) = (u, v)) :
    algSinkhornOutput (fun k ↦ gibbsKernel (C k) lam)
      (fun k ↦ weightedGibbsKernel (C k) lam) p u v =
      sinkhornDivergence (kronSumOnes C) p lam f g := by
  classical
  have hne : Nonempty (KronIdx d ι) := by
    by_contra hempty
    have : IsEmpty (KronIdx d ι) := not_nonempty_iff.mp hempty
    have hsum := (mem_probSimplex.mp hf).2
    simp at hsum
  have hQsym : (gibbsKernel (kronSumOnes C) lam)ᵀ = gibbsKernel (kronSumOnes C) lam := by
    rw [transpose_gibbsKernel]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, kronSumOnes_apply, kronSumOnes_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrArg (fun M ↦ M (kronIdxEquivPi i k) (kronIdxEquivPi j k)) (hCsym k)
    simpa [Matrix.transpose_apply] using hk
  have hQv_pos : ∀ i, 0 < (gibbsKernel (kronSumOnes C) lam *ᵥ v) i := fun i ↦ by
    obtain ⟨j₀⟩ := hne
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (gibbsKernel_pos _ _ i j) (hv j))
      ⟨j₀, Finset.mem_univ j₀⟩
  have hQu_pos : ∀ i, 0 < (gibbsKernel (kronSumOnes C) lam *ᵥ u) i := fun i ↦ by
    obtain ⟨j₀⟩ := hne
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (gibbsKernel_pos _ _ i j) (hu j))
      ⟨j₀, Finset.mem_univ j₀⟩
  have hrow : (fun i ↦ u i * (gibbsKernel (kronSumOnes C) lam *ᵥ v) i) = f := by
    funext i
    have hi := congrFun (congrArg Prod.fst hfix) i
    rw [algSinkhornStep_fst_apply, mvm1_exact] at hi
    dsimp only at hi
    rw [← hi, div_mul_cancel₀ _ (hQv_pos i).ne']
  have hcol : (fun j ↦ v j * ((gibbsKernel (kronSumOnes C) lam)ᵀ *ᵥ u) j) = g := by
    funext j
    have hj := congrFun (congrArg Prod.snd hfix) j
    rw [algSinkhornStep_snd_apply, mvm1_exact] at hj
    dsimp only at hj
    rw [hQsym, ← hj, div_mul_cancel₀ _ (hQu_pos j).ne']
  have hP := regOptimalPlan_eq_of_scaling_eqns hlam hf hg hu hv hrow hcol
  exact algSinkhornOutput_exact hP

end HierarchicalSinkhornAlgorithm

/-! ### Three-Pulse Signal Model and Sign-Splitting Loss Functions -/

section SignalModelAndSignSplittingLosses

/-- The one-dimensional three-pulse signal
$f(x) = e^{-((x - 0.4)/\sigma)^2} - e^{-((x - 0.5)/\sigma)^2} + e^{-((x - 0.6)/\sigma)^2}$. -/
noncomputable def threePulseSignal (σ x : ℝ) : ℝ :=
  Real.exp (-((x - 0.4) / σ) ^ 2) - Real.exp (-((x - 0.5) / σ) ^ 2) +
    Real.exp (-((x - 0.6) / σ) ^ 2)

/-- Definitional unfolding of `threePulseSignal`. -/
theorem threePulseSignal_def (σ x : ℝ) :
    threePulseSignal σ x =
      Real.exp (-((x - 0.4) / σ) ^ 2) - Real.exp (-((x - 0.5) / σ) ^ 2) +
        Real.exp (-((x - 0.6) / σ) ^ 2) := by
  rfl

/-- The shifted three-pulse signal $g(x; s) = f(x - s)$. -/
noncomputable def shiftedThreePulseSignal (σ s x : ℝ) : ℝ :=
  threePulseSignal σ (x - s)

/-- Definitional unfolding of `shiftedThreePulseSignal`. -/
theorem shiftedThreePulseSignal_def (σ s x : ℝ) :
    shiftedThreePulseSignal σ s x = threePulseSignal σ (x - s) := by
  rfl

/-- At shift $s = 0$, the shifted three-pulse signal coincides with `threePulseSignal`. -/
@[simp]
theorem shiftedThreePulseSignal_zero (σ x : ℝ) :
    shiftedThreePulseSignal σ 0 x = threePulseSignal σ x := by
  rw [shiftedThreePulseSignal_def, sub_zero]

/-- Entrywise nonnegative positive part $f^+_i = \max(f_i, 0)$ of a signed vector. -/
def posPartVec {ι : Type*} (f : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (f i) 0

/-- Definitional unfolding of `posPartVec`. -/
theorem posPartVec_def {ι : Type*} (f : ι → ℝ) :
    posPartVec f = fun i ↦ max (f i) 0 := by
  rfl

/-- Pointwise evaluation of `posPartVec`. -/
@[simp]
theorem posPartVec_apply {ι : Type*} (f : ι → ℝ) (i : ι) :
    posPartVec f i = max (f i) 0 := by
  rfl

/-- Every entry of `posPartVec f` is nonnegative. -/
theorem posPartVec_nonneg {ι : Type*} (f : ι → ℝ) (i : ι) : 0 ≤ posPartVec f i := by
  rw [posPartVec_apply]
  exact le_max_right _ _

/-- Entrywise nonnegative negative part $f^-_i = \max(-f_i, 0)$ of a signed vector. -/
def negPartVec {ι : Type*} (f : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (-f i) 0

/-- Definitional unfolding of `negPartVec`. -/
theorem negPartVec_def {ι : Type*} (f : ι → ℝ) :
    negPartVec f = fun i ↦ max (-f i) 0 := by
  rfl

/-- Pointwise evaluation of `negPartVec`. -/
@[simp]
theorem negPartVec_apply {ι : Type*} (f : ι → ℝ) (i : ι) :
    negPartVec f i = max (-f i) 0 := by
  rfl

/-- Every entry of `negPartVec f` is nonnegative. -/
theorem negPartVec_nonneg {ι : Type*} (f : ι → ℝ) (i : ι) : 0 ≤ negPartVec f i := by
  rw [negPartVec_apply]
  exact le_max_right _ _

/-- Sign-splitting identity $f_i = f^+_i - f^-_i$. -/
theorem posPartVec_sub_negPartVec {ι : Type*} (f : ι → ℝ) (i : ι) :
    posPartVec f i - negPartVec f i = f i := by
  rw [posPartVec_apply, negPartVec_apply]
  rcases le_total (f i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

/-- Normalization of a nonnegative vector to unit total mass: $v \mapsto v / \sum_j v_j$. -/
noncomputable def normalizeNonnegVec {ι : Type*} [Fintype ι] (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ v i / ∑ j, v j

/-- Definitional unfolding of `normalizeNonnegVec`. -/
theorem normalizeNonnegVec_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    normalizeNonnegVec v = fun i ↦ v i / ∑ j, v j := by
  rfl

/-- Pointwise evaluation of `normalizeNonnegVec`. -/
@[simp]
theorem normalizeNonnegVec_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    normalizeNonnegVec v i = v i / ∑ j, v j := by
  rfl

/-- Any nonnegative vector with strictly positive total mass normalizes into the probability
simplex. -/
theorem normalizeNonnegVec_mem_probSimplex {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hsum : 0 < ∑ j, v j) :
    normalizeNonnegVec v ∈ probSimplex ι := by
  rw [mem_probSimplex]
  refine ⟨fun i ↦ div_nonneg (hv i) hsum.le, ?_⟩
  simp only [normalizeNonnegVec_apply, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Sign-splitting quadratic Wasserstein loss function comparing normalized positive and negative
parts separately:
$d_{\mathrm{W}}(f, g) = W_2(\tilde{f}^+, \tilde{g}^+) + W_2(\tilde{f}^-, \tilde{g}^-)$. -/
noncomputable def signSplitWassersteinLoss {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (f g : ι → ℝ) : ℝ :=
  wassersteinDist C 2 (normalizeNonnegVec (posPartVec f)) (normalizeNonnegVec (posPartVec g)) +
    wassersteinDist C 2 (normalizeNonnegVec (negPartVec f)) (normalizeNonnegVec (negPartVec g))

/-- Definitional unfolding of `signSplitWassersteinLoss`. -/
theorem signSplitWassersteinLoss_def {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (f g : ι → ℝ) :
    signSplitWassersteinLoss C f g =
      wassersteinDist C 2
          (normalizeNonnegVec (posPartVec f)) (normalizeNonnegVec (posPartVec g)) +
        wassersteinDist C 2
          (normalizeNonnegVec (negPartVec f)) (normalizeNonnegVec (negPartVec g)) := by
  rfl

/-- Nonnegativity of `signSplitWassersteinLoss` for any nonnegative cost matrix. -/
theorem signSplitWassersteinLoss_nonneg {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (f g : ι → ℝ) :
    0 ≤ signSplitWassersteinLoss C f g := by
  rw [signSplitWassersteinLoss_def]
  exact add_nonneg (wassersteinDist_nonneg hC 2 _ _) (wassersteinDist_nonneg hC 2 _ _)

/-- Sign-splitting quadratic Sinkhorn loss function comparing normalized positive and negative
parts separately:
$d_{\mathrm{S}}(f, g) = S_{2, \lambda}(\tilde{f}^+, \tilde{g}^+) +
S_{2, \lambda}(\tilde{f}^-, \tilde{g}^-)$. -/
noncomputable def signSplitSinkhornLoss {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (lam : ℝ) (f g : ι → ℝ) : ℝ :=
  sinkhornDivergence C 2 lam
      (normalizeNonnegVec (posPartVec f)) (normalizeNonnegVec (posPartVec g)) +
    sinkhornDivergence C 2 lam
      (normalizeNonnegVec (negPartVec f)) (normalizeNonnegVec (negPartVec g))

/-- Definitional unfolding of `signSplitSinkhornLoss`. -/
theorem signSplitSinkhornLoss_def {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (lam : ℝ) (f g : ι → ℝ) :
    signSplitSinkhornLoss C lam f g =
      sinkhornDivergence C 2 lam
          (normalizeNonnegVec (posPartVec f)) (normalizeNonnegVec (posPartVec g)) +
        sinkhornDivergence C 2 lam
          (normalizeNonnegVec (negPartVec f)) (normalizeNonnegVec (negPartVec g)) := by
  rfl

/-- Nonnegativity of `signSplitSinkhornLoss` for any nonnegative cost matrix. -/
theorem signSplitSinkhornLoss_nonneg {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (lam : ℝ) (f g : ι → ℝ) :
    0 ≤ signSplitSinkhornLoss C lam f g := by
  rw [signSplitSinkhornLoss_def]
  exact add_nonneg (sinkhornDivergence_nonneg hC 2 lam _ _)
    (sinkhornDivergence_nonneg hC 2 lam _ _)

/-- Comparison between the sign-splitting Wasserstein and Sinkhorn loss functions:
$d_{\mathrm{W}}(f, g) \le d_{\mathrm{S}}(f, g)$ whenever $\lambda > 0$, $C \ge 0$, and both
signals have strictly positive positive-part and negative-part total masses. -/
theorem signSplitWassersteinLoss_le_signSplitSinkhornLoss {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) {lam : ℝ} (hlam : 0 < lam)
    {f g : ι → ℝ}
    (hfp : 0 < ∑ i, posPartVec f i) (hfn : 0 < ∑ i, negPartVec f i)
    (hgp : 0 < ∑ i, posPartVec g i) (hgn : 0 < ∑ i, negPartVec g i) :
    signSplitWassersteinLoss C f g ≤ signSplitSinkhornLoss C lam f g := by
  rw [signSplitWassersteinLoss_def, signSplitSinkhornLoss_def]
  have hp2 : (0 : ℝ) < 2 := by norm_num
  exact add_le_add
    (wassersteinDist_le_sinkhornDivergence hC hp2 hlam
      (normalizeNonnegVec_mem_probSimplex (posPartVec_nonneg f) hfp)
      (normalizeNonnegVec_mem_probSimplex (posPartVec_nonneg g) hgp))
    (wassersteinDist_le_sinkhornDivergence hC hp2 hlam
      (normalizeNonnegVec_mem_probSimplex (negPartVec_nonneg f) hfn)
      (normalizeNonnegVec_mem_probSimplex (negPartVec_nonneg g) hgn))

/-- The sign-splitting quadratic Wasserstein loss vanishes identically on equal signals
($d_{\mathrm{W}}(f, f) = 0$) whenever $C \ge 0$ vanishes on the diagonal and both signed parts
of $f$ have strictly positive mass. -/
theorem signSplitWassersteinLoss_self_eq_zero {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hdiag : ∀ i, C i i = 0) {f : ι → ℝ}
    (hfp : 0 < ∑ i, posPartVec f i) (hfn : 0 < ∑ i, negPartVec f i) :
    signSplitWassersteinLoss C f f = 0 := by
  rw [signSplitWassersteinLoss_def,
    wassersteinDist_self_eq_zero hC hdiag (by norm_num : (0 : ℝ) < 2)
      (normalizeNonnegVec_mem_probSimplex (posPartVec_nonneg f) hfp),
    wassersteinDist_self_eq_zero hC hdiag (by norm_num : (0 : ℝ) < 2)
      (normalizeNonnegVec_mem_probSimplex (negPartVec_nonneg f) hfn),
    add_zero]

/-- Zero shift is a global minimizer of the sign-splitting Wasserstein loss:
$d_{\mathrm{W}}(f, f) \le d_{\mathrm{W}}(f, g)$ for every target signal $g$. -/
theorem signSplitWassersteinLoss_self_le {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hdiag : ∀ i, C i i = 0) {f : ι → ℝ}
    (hfp : 0 < ∑ i, posPartVec f i) (hfn : 0 < ∑ i, negPartVec f i) (g : ι → ℝ) :
    signSplitWassersteinLoss C f f ≤ signSplitWassersteinLoss C f g := by
  rw [signSplitWassersteinLoss_self_eq_zero hC hdiag hfp hfn]
  exact signSplitWassersteinLoss_nonneg hC f g

/-- Concrete uniform $11$-point grid instantiation of `threePulseSignal` and
`shiftedThreePulseSignal` with $\sigma = 0.05$, shift $s = 0.1$, quadratic grid cost
$C_{ij} = (x_i - x_j)^2$, and $\lambda = 50$: both signals have strictly positive positive-part
and negative-part total masses, and satisfy $d_{\mathrm{W}}(f, g) \le d_{\mathrm{S}}(f, g)$ and
$d_{\mathrm{W}}(f, f) = 0$. -/
theorem threePulseSignal_grid11_signSplitLoss_bounds :
    let x : Fin 11 → ℝ := fun i ↦ (i : ℝ) / 10
    let C : Matrix (Fin 11) (Fin 11) ℝ := Matrix.of fun i j ↦ (x i - x j) ^ 2
    let f : Fin 11 → ℝ := fun i ↦ threePulseSignal 0.05 (x i)
    let g : Fin 11 → ℝ := fun i ↦ shiftedThreePulseSignal 0.05 0.1 (x i)
    0 < ∑ i, posPartVec f i ∧ 0 < ∑ i, negPartVec f i ∧
    0 < ∑ i, posPartVec g i ∧ 0 < ∑ i, negPartVec g i ∧
    signSplitWassersteinLoss C f g ≤ signSplitSinkhornLoss C 50 f g ∧
    signSplitWassersteinLoss C f f = 0 := by
  intro x C f g
  have hval4 : 0 < threePulseSignal 0.05 0.4 := by
    rw [threePulseSignal_def]
    have hlt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos : 0 < Real.exp (-16) := Real.exp_pos _
    norm_num; linarith
  have hval5 : threePulseSignal 0.05 0.5 < 0 := by
    rw [threePulseSignal_def]
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hprod : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos _
    norm_num; nlinarith
  have hsum_pos {v : Fin 11 → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin 11) (hi : 0 < v i) :
      0 < ∑ j, v j :=
    lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ ↦ hv j) (Finset.mem_univ i))
  have hfp : 0 < ∑ i, posPartVec f i := hsum_pos (posPartVec_nonneg f) 4 <|
    lt_of_lt_of_le (by simpa [f, show x 4 = (0.4 : ℝ) by norm_num [x]] using hval4)
      (le_max_left _ _)
  have hfn : 0 < ∑ i, negPartVec f i := hsum_pos (negPartVec_nonneg f) 5 <|
    lt_of_lt_of_le (neg_pos.mpr (by simpa [f, show x 5 = (0.5 : ℝ) by norm_num [x]] using hval5))
      (le_max_left _ _)
  have hgp : 0 < ∑ i, posPartVec g i := hsum_pos (posPartVec_nonneg g) 5 <|
    lt_of_lt_of_le (by
      simpa [g, shiftedThreePulseSignal_def, show x 5 - 0.1 = (0.4 : ℝ) by norm_num [x]]
        using hval4) (le_max_left _ _)
  have hgn : 0 < ∑ i, negPartVec g i := hsum_pos (negPartVec_nonneg g) 6 <|
    lt_of_lt_of_le (neg_pos.mpr (by
      simpa [g, shiftedThreePulseSignal_def, show x 6 - 0.1 = (0.5 : ℝ) by norm_num [x]]
        using hval5)) (le_max_left _ _)
  have hC : ∀ i j, 0 ≤ C i j := fun i j ↦ sq_nonneg _
  exact ⟨hfp, hfn, hgp, hgn,
    signSplitWassersteinLoss_le_signSplitSinkhornLoss hC (by norm_num) hfp hfn hgp hgn,
    signSplitWassersteinLoss_self_eq_zero hC (fun i ↦ by simp [C]) hfp hfn⟩

end SignalModelAndSignSplittingLosses

/-! ### Joint Intended-Domain 2D Quadratic Non-Vacuity Witness -/

section IntendedDomainWitness

/-- Joint intended-domain non-vacuity witness on a genuine two-dimensional regular grid
`Fin 2 × Fin 2` ($n_1 = n_2 = 2, n = 4$) with distinct coordinate points $\{0, 1\}$, separable
quadratic $L^2$ cost $C = C^{(2)} \oplus C^{(1)}$, regularization $\lambda = 50$, order $p = 2$,
and distinct strictly positive probability vectors $f, g \in \Sigma_4$: jointly establishes
probability-simplex membership, strict positivity, $f \neq g$, separable Kronecker cost
decomposition, unit-constant Gaussian and weighted Gaussian asymptotic smoothness, Wasserstein
versus Sinkhorn dominance, exactness of `mvm1`/`mvm2`/`algSinkhornOutput` at a positive scaling
pair $(u, v)$, and the exact one-dimensional matvec counts. -/
theorem exists_2d_quadratic_intended_domain_witness :
    ∃ (x : ∀ _ : Fin 2, Fin 2 → ℝ)
      (C_k : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (f g u v : Fin 2 × Fin 2 → ℝ),
      (∀ k : Fin 2, Function.Injective (x k)) ∧
      (∀ k : Fin 2, C_k k = Matrix.of fun a b ↦ (x k a - x k b) ^ 2) ∧
      C = lpGridCost (d := 2) (ι := fun _ ↦ Fin 2) x x 2 ∧
      C = kronSumOnes (d := 2) (ι := fun _ ↦ Fin 2) C_k ∧
      f ∈ probSimplex (Fin 2 × Fin 2) ∧
      g ∈ probSimplex (Fin 2 × Fin 2) ∧
      (∀ i, 0 < f i) ∧
      (∀ i, 0 < g i) ∧
      f ≠ g ∧
      IsAsymptoticallySmoothWith (gaussianKernel 50) 1 2 0 0 ∧
      IsAsymptoticallySmoothWith (gaussianWeightedKernel 50) 1 2 0 0 ∧
      wassersteinDist C 2 f g ≤ sinkhornDivergence C 2 50 f g ∧
      (∀ z : Fin 2 × Fin 2 → ℝ,
        mvm1 (d := 2) (ι := fun _ ↦ Fin 2) (fun k ↦ gibbsKernel (C_k k) 50) z =
          gibbsKernel C 50 *ᵥ z) ∧
      (∀ z : Fin 2 × Fin 2 → ℝ,
        mvm2 (d := 2) (ι := fun _ ↦ Fin 2) (fun k ↦ gibbsKernel (C_k k) 50)
          (fun k ↦ weightedGibbsKernel (C_k k) 50) z = weightedGibbsKernel C 50 *ᵥ z) ∧
      (∀ i, 0 < u i) ∧
      (∀ i, 0 < v i) ∧
      regOptimalPlan C 50 f g = Matrix.diagonal u * gibbsKernel C 50 * Matrix.diagonal v ∧
      algSinkhornOutput (d := 2) (ι := fun _ ↦ Fin 2) (fun k ↦ gibbsKernel (C_k k) 50)
        (fun k ↦ weightedGibbsKernel (C_k k) 50) 2 u v =
          sinkhornDivergence C 2 50 f g ∧
      kronMulVecCount ![2, 2] 0 = 2 ∧
      kronMulVecCount ![2, 2] 1 = 2 := by
  let x : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ a ↦ (a : ℝ)
  let C_k : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ Matrix.of fun a b ↦ (x k a - x k b) ^ 2
  let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    lpGridCost (d := 2) (ι := fun _ ↦ Fin 2) x x 2
  let f : Fin 2 × Fin 2 → ℝ
    | (0, 0) => 1 / 8
    | (0, 1) => 3 / 8
    | (1, 0) => 1 / 4
    | (1, 1) => 1 / 4
  let g : Fin 2 × Fin 2 → ℝ
    | (0, 0) => 1 / 4
    | (0, 1) => 1 / 4
    | (1, 0) => 3 / 8
    | (1, 1) => 1 / 8
  have hx_inj : ∀ k : Fin 2, Function.Injective (x k) := fun _ a b hab ↦
    Fin.ext (Nat.cast_injective hab)
  have hC_eq : C = kronSumOnes (d := 2) (ι := fun _ ↦ Fin 2) C_k := by
    dsimp only [C]
    rw [lpGridCost_eq_kronSumOnes]
    congr 1; funext k; ext a b
    simp only [C_k, Matrix.of_apply, Real.rpow_two, sq_abs]
  have hC_nonneg : ∀ i j, 0 ≤ C i j := fun i j ↦ by
    have hval := kronSumOnes_apply (d := 2) (ι := fun _ ↦ Fin 2) C_k i j
    rw [hC_eq]
    change 0 ≤ kronSumOnes (d := 2) (ι := fun _ ↦ Fin 2) C_k i j
    rw [hval]
    exact Finset.sum_nonneg fun k _ ↦ by simp only [C_k, Matrix.of_apply]; exact sq_nonneg _
  have hf_pos : ∀ i, 0 < f i := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> norm_num [f]
  have hg_pos : ∀ i, 0 < g i := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> norm_num [g]
  have hf_mem : f ∈ probSimplex (Fin 2 × Fin 2) := by
    rw [mem_probSimplex]
    exact ⟨fun i ↦ (hf_pos i).le, by rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two, f]⟩
  have hg_mem : g ∈ probSimplex (Fin 2 × Fin 2) := by
    rw [mem_probSimplex]
    exact ⟨fun i ↦ (hg_pos i).le, by rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two, g]⟩
  have hfg_ne : f ≠ g := fun h ↦ by have h00 := congrFun h (0, 0); norm_num [f, g] at h00
  have hlam50 : (0 : ℝ) < 50 := by norm_num
  have hexp_ge : 9 / Real.exp 1 ≤ (50 : ℝ) := by
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
  obtain ⟨u, v, hu, hv, hP, _, _, _⟩ :=
    exists_pos_scaling_regOptimalPlan C hlam50 hf_mem hg_mem hf_pos hg_pos
  have hAlg :
      algSinkhornOutput (d := 2) (ι := fun _ ↦ Fin 2) (fun k ↦ gibbsKernel (C_k k) 50)
        (fun k ↦ weightedGibbsKernel (C_k k) 50) 2 u v =
          sinkhornDivergence C 2 50 f g := by
    let _ : DecidableEq (KronIdx 2 (fun _ ↦ Fin 2)) :=
      inferInstanceAs (DecidableEq (Fin 2 × Fin 2))
    rw [hC_eq] at hP ⊢
    exact algSinkhornOutput_exact (d := 2) (ι := fun _ ↦ Fin 2) hP
  refine ⟨x, C_k, C, f, g, u, v, hx_inj, fun _ ↦ rfl, rfl, hC_eq, hf_mem, hg_mem, hf_pos,
    hg_pos, hfg_ne, isAsymptoticallySmoothWith_gaussianKernel hlam50.le,
    isAsymptoticallySmoothWith_gaussianWeightedKernel_unit_of_ge hexp_ge,
    wassersteinDist_le_sinkhornDivergence hC_nonneg (by norm_num) hlam50 hf_mem hg_mem,
    fun z ↦ by rw [hC_eq]; exact mvm1_exact (d := 2) (ι := fun _ ↦ Fin 2) C_k 50 z,
    fun z ↦ by rw [hC_eq]; exact mvm2_exact (d := 2) (ι := fun _ ↦ Fin 2) C_k 50 z,
    hu, hv, hP, hAlg, by rw [kronMulVecCount_eq_prod_erase]; decide,
    by rw [kronMulVecCount_eq_prod_erase]; decide⟩

/-- Concrete non-degenerate depth-$2$ ($4 \times 4$, local rank $r = 1$) instantiation of the
recursive quadtree hierarchical matrix families `RankRBlock`, `NearDiagHMat`, and `QuadtreeHMat`:
constructs a symmetric $4 \times 4$ hierarchical matrix with nonzero diagonal blocks and nonzero
rank-$1$ far-field off-diagonal blocks, verifying exact factored matvec (`H.matVec z =
H.toMatrix *ᵥ z`), exact near-diagonal matvec, low-rank factorization bound, and nontrivial
off-diagonal entries. -/
theorem exists_quadtreeHMat_depth_two_witness :
    ∃ (R_far : RankRBlock 1 0) (N₁ : NearDiagHMat 1 1) (H₂ : QuadtreeHMat 1 2),
      R_far.toMatrix.rank ≤ 1 ∧
      (∀ z : Fin (2 ^ 1) → ℝ, N₁.matVec z = N₁.toMatrix *ᵥ z) ∧
      (∀ z : Fin (2 ^ 2) → ℝ, H₂.matVec z = H₂.toMatrix *ᵥ z) ∧
      H₂.toMatrix 0 0 = 1 ∧
      H₂.toMatrix 0 3 = 1 / 4 ∧
      H₂.toMatrix 3 0 = 1 / 4 ∧
      H₂.toMatrix 0 3 ≠ H₂.toMatrix 0 0 := by
  let R_far : RankRBlock 1 0 :=
    { L := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      R := Matrix.of fun _ _ ↦ (1 / 2 : ℝ) }
  let R_mid : RankRBlock 1 0 :=
    { L := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      R := Matrix.of fun _ _ ↦ (1 : ℝ) }
  let N₁ : NearDiagHMat 1 1 :=
    NearDiagHMat.block R_mid R_far (NearDiagHMat.scalar (1 / 2 : ℝ)) R_mid
  let H₁ : QuadtreeHMat 1 1 :=
    QuadtreeHMat.block (QuadtreeHMat.scalar (1 : ℝ)) (NearDiagHMat.scalar (1 / 2 : ℝ))
      (NearDiagHMat.scalar (1 / 2 : ℝ)) (QuadtreeHMat.scalar (1 : ℝ))
  let H₂ : QuadtreeHMat 1 2 := QuadtreeHMat.block H₁ N₁ N₁ H₁
  have h1_0 : finPowSuccEquiv 1 0 = Sum.inl 0 := by rw [finPowSuccEquiv_def]; decide
  have h1_3 : finPowSuccEquiv 1 3 = Sum.inr 1 := by rw [finPowSuccEquiv_def]; decide
  have h0_0 : finPowSuccEquiv 0 0 = Sum.inl 0 := by rw [finPowSuccEquiv_def]; decide
  have h0_1 : finPowSuccEquiv 0 1 = Sum.inr 0 := by rw [finPowSuccEquiv_def]; decide
  have h00 : H₂.toMatrix 0 0 = 1 := by
    simp [H₂, H₁, QuadtreeHMat.toMatrix_block, QuadtreeHMat.toMatrix_scalar,
      blockTwoByTwo_def, Matrix.reindex_apply, Matrix.submatrix_apply, h1_0, h0_0]
  have hN01 : N₁.toMatrix 0 1 = 1 / 4 := by
    simp [N₁, R_far, NearDiagHMat.toMatrix_block, RankRBlock.toMatrix_def,
      blockTwoByTwo_def, Matrix.reindex_apply, Matrix.submatrix_apply, h0_0, h0_1,
      Matrix.mul_apply, Function.swap]
    norm_num
  have h03 : H₂.toMatrix 0 3 = 1 / 4 := by
    simpa [H₂, QuadtreeHMat.toMatrix_block, blockTwoByTwo_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, h1_0, h1_3] using hN01
  have h30 : H₂.toMatrix 3 0 = 1 / 4 := by
    simpa [H₂, QuadtreeHMat.toMatrix_block, blockTwoByTwo_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, h1_0, h1_3] using hN01
  refine ⟨R_far, N₁, H₂, R_far.rank_toMatrix_le, N₁.matVec_eq_mulVec, H₂.matVec_eq_mulVec,
    h00, h03, h30, ?_⟩
  rw [h00, h03]; norm_num

/-- Concrete non-degenerate instantiation of `quadtreeTwoBlockPartition`, `hMatrix`, `hMatVec`,
and `frobenius_norm_sub_hMatrix_le_of_optimalLocalRank` on `Fin (2 * 2)` with separated points
`![0, 1, 4, 5]`, Gaussian kernel $\lambda = 50$, tolerance $\varepsilon_{\mathrm{TOL}} = 1/10$,
and adaptive Chebyshev order `optimalLocalRank`. -/
theorem exists_quadtreeTwoBlockPartition_gaussian_frob_witness :
    let P := quadtreeTwoBlockPartition 2 (by norm_num)
    let x : Fin (2 * 2) → ℝ := ![0, 1, 4, 5]
    let localOrder : Finset (Fin (2 * 2)) × Finset (Fin (2 * 2)) → ℕ :=
      fun _ ↦ optimalLocalRank (1 / 10) 2 2 (1 / 3) 4
    Function.Injective x ∧
    P.admissible.Nonempty ∧
    ‖kernelMatrix (gaussianKernel 50) x x -
        hMatrix P (gaussianKernel 50) x x localOrder‖ ≤ 1 / 10 ∧
    (∀ z, hMatVec P (gaussianKernel 50) x x localOrder z =
        hMatrix P (gaussianKernel 50) x x localOrder *ᵥ z) := by
  intro P x localOrder
  let I₀ : Finset (Fin (2 * 2)) := Finset.univ.filter fun i ↦ i.1 < 2
  let I₁ : Finset (Fin (2 * 2)) := Finset.univ.filter fun i ↦ 2 ≤ i.1
  have hI₀ : I₀ = {0, 1} := by decide
  have hI₁ : I₁ = {2, 3} := by decide
  have hP01 : I₀ ×ˢ I₁ = {(0, 2), (0, 3), (1, 2), (1, 3)} := by decide
  have hP10 : I₁ ×ˢ I₀ = {(2, 0), (2, 1), (3, 0), (3, 1)} := by decide
  have hPadm : P.admissible = {(I₀, I₁), (I₁, I₀)} :=
    quadtreeTwoBlockPartition_admissible 2 (by norm_num)
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hmin0 (h) : clusterMin x I₀ h = 0 := by rw [clusterMin_def]; simp [hI₀, x]
  have hmax0 (h) : clusterMax x I₀ h = 1 := by rw [clusterMax_def]; simp [hI₀, x]
  have hmin1 (h) : clusterMin x I₁ h = 4 := by rw [clusterMin_def]; simp [hI₁, x]; norm_num
  have hmax1 (h) : clusterMax x I₁ h = 5 := by rw [clusterMax_def]; simp [hI₁, x]; norm_num
  have hdist01 (h0 h1) : clusterDist x x I₀ I₁ h0 h1 = 3 := by
    rw [clusterDist_def]; simp [hP01, x]; norm_num
  have hdist10 (h1 h0) : clusterDist x x I₁ I₀ h1 h0 = 3 := by
    rw [clusterDist_def]; simp [hP10, x]; norm_num
  refine ⟨hx_inj, ⟨(I₀, I₁), by simp [hPadm]⟩, ?_,
    hMatVec_eq_mulVec P (gaussianKernel 50) x x localOrder⟩
  refine frobenius_norm_sub_hMatrix_le_of_optimalLocalRank P (gaussianKernel 50) x x localOrder
    (c₀ := 1) (α := 2) (β := 0) (s := 0) (by norm_num) (by decide) (by norm_num) (by norm_num)
    (isAsymptoticallySmoothWith_gaussianKernel (by norm_num)) fun B hB ↦ ?_
  rw [hPadm, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl
  · refine ⟨by rw [hmin0, hmax0]; norm_num, by rw [hdist01]; norm_num,
      Or.inl (Or.inl (by rw [hmax0, hmin1]; norm_num)),
      by rw [admissibilityRatio_def, clusterDiam_def, hmin0, hmax0, hdist01]; norm_num,
      by positivity, ?_⟩
    simp only [Real.rpow_zero, mul_one, Fintype.card_fin]
    rw [admissibilityRatio_def, clusterDiam_def, hmin0, hmax0, hdist01]
    simp [localOrder]
  · refine ⟨by rw [hmin1, hmax1]; norm_num, by rw [hdist10]; norm_num,
      Or.inl (Or.inr (by rw [hmax0, hmin1]; norm_num)),
      by rw [admissibilityRatio_def, clusterDiam_def, hmin1, hmax1, hdist10]; norm_num,
      by positivity, ?_⟩
    simp only [Real.rpow_zero, mul_one, Fintype.card_fin]
    rw [admissibilityRatio_def, clusterDiam_def, hmin1, hmax1, hdist10,
      show (5 - 4 : ℝ) / 3 = 1 / 3 by norm_num]
    simp [localOrder]

end IntendedDomainWitness

end Papers.arxiv_2004_12511
