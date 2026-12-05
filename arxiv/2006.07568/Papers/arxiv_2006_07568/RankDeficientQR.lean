module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Yi-yan Yao, "Primal-dual
   path-following methods and the trust-region updating strategy for linear programming with
   noisy data", arXiv:2006.07568, https://arxiv.org/abs/2006.07568. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR

/-!
# Rank-Revealing QR Preprocessing for Rank-Deficient Linear Programs

This module formalizes the rank-revealing QR preprocessing, least-squares constraint reduction,
consistent-system linear program equivalence, and KKT multiplier recovery developed in
Subsection 2.4 of Xin-long Luo and Yi-yan Yao, *"Primal-dual path-following methods and the
trust-region updating strategy for linear programming with noisy data"* (`arXiv:2006.07568`).

## Main declarations

- `Papers.arxiv_2006_07568.QRColumnPivot`,
  `Papers.arxiv_2006_07568.QRColumnPivot.r₁_isUpperTrapezoidal`,
  `Papers.arxiv_2006_07568.QRColumnPivot.q₁_isUnitaryCols`,
  `Papers.arxiv_2006_07568.QRColumnPivot.q₂_isUnitaryCols`,
  `Papers.arxiv_2006_07568.QRColumnPivot.q₂_transpose_mul_q₁`,
  `Papers.arxiv_2006_07568.QRColumnPivot.q₂_transpose_mul_A_perm`,
  `Papers.arxiv_2006_07568.QRColumnPivot.q₁_transpose_mul_A_perm`,
  `Papers.arxiv_2006_07568.QRColumnPivot.q₂_transpose_mul_A`,
  `Papers.arxiv_2006_07568.QRColumnPivot.proj_mul_A`,
  `Papers.arxiv_2006_07568.QRColumnPivot.factor_eq_mul_perm_transpose`,
  `Papers.arxiv_2006_07568.QRColumnPivot.transpose_factor_eq`,
  `Papers.arxiv_2006_07568.exists_qrColumnPivot`:
  rank-revealing QR factorization `A * P = Q₁ * R₁` with orthogonal complement `Q₂` and full row
  rank upper-trapezoidal `R₁`, together with constructive existence for every real matrix.
- `Papers.arxiv_2006_07568.norm_sq_mulVec_sub_eq_reduced`,
  `Papers.arxiv_2006_07568.exists_reduced_leastSquares_sol`,
  `Papers.arxiv_2006_07568.isLeastSquares_iff_reduced_eq`,
  `Papers.arxiv_2006_07568.isLeastSquares_iff_exists_reduced_sol`:
  Pythagorean least-squares splitting `‖A x - b‖² = ‖R₁ Pᵀ x - Q₁ᵀ b‖² + ‖Q₂ᵀ b‖²`, solvability
  of `R₁ x̃ = Q₁ᵀ b`, and equivalence of `min ‖A x - b‖²` with `R₁ x̃ = Q₁ᵀ b`, `x = P x̃`.
- `Papers.arxiv_2006_07568.q2_transpose_mulVec_eq_zero_of_consistent`,
  `Papers.arxiv_2006_07568.mulVec_eq_iff_reduced_of_consistent`,
  `Papers.arxiv_2006_07568.permMatrix_mulVec_nonneg_iff`,
  `Papers.arxiv_2006_07568.dotProduct_permMatrix_mulVec`,
  `Papers.arxiv_2006_07568.reducedLP_isPrimalFeasible_iff`,
  `Papers.arxiv_2006_07568.reducedLP_isPrimalOptimal_iff`:
  equivalence between the original standard-form LP and the reduced full-row-rank LP when
  `A x = b` is consistent.
- `Papers.arxiv_2006_07568.recoverKkt_general`,
  `Papers.arxiv_2006_07568.recoverKkt_of_consistent`,
  `Papers.arxiv_2006_07568.exists_qrColumnPivot_rank_deficient_witness`:
  recovery of dual feasibility, complementarity, nonnegativity, projected/exact primal feasibility,
  and primal–dual optimality from reduced KKT triples, plus a concrete `2 × 2` rank-1 noisy
  inconsistent witness.

## Source correspondence

Formalizes Subsection 2.4 (`ptctrlp_jcm.tex`, lines 633–730) of `arXiv:2006.07568`:
- Equation (36): `QRColumnPivot`, `exists_qrColumnPivot`, and orthogonal block identities.
- Equations (35)–(38): `norm_sq_mulVec_sub_eq_reduced`,
  `exists_reduced_leastSquares_sol`, `isLeastSquares_iff_reduced_eq`,
  `isLeastSquares_iff_exists_reduced_sol`.
- Equation (39): `q2_transpose_mulVec_eq_zero_of_consistent`,
  `mulVec_eq_iff_reduced_of_consistent`, `reducedLP_isPrimalFeasible_iff`,
  `reducedLP_isPrimalOptimal_iff`.
- Equations (40)–(44): `recoverKkt_general`, `recoverKkt_of_consistent`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_07568

/-! ### 1. Rank-Revealing Column-Pivoted QR Decomposition -/

/-- A rank-revealing column-pivoted QR decomposition of a real matrix `A : Matrix (Fin m) (Fin n) ℝ`
of rank `r = A.rank`: `A * P = Q₁ * R₁` where `[Q₁ | Q₂]` is an `m × m` orthogonal matrix,
`P` is an `n × n` column permutation matrix, and `R₁` is an `r × n` upper-trapezoidal matrix
of full row rank. -/
structure QRColumnPivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) where
  /-- Leading `m × r` column-orthonormal factor `Q₁` spanning the column space of `A`. -/
  q₁ : Matrix (Fin m) (Fin A.rank) ℝ
  /-- Trailing `m × (m - r)` column-orthonormal factor `Q₂` spanning the left nullspace of `A`. -/
  q₂ : Matrix (Fin m) (Fin (m - A.rank)) ℝ
  /-- Column permutation `perm` ordering leading independent columns first. -/
  perm : Equiv.Perm (Fin n)
  /-- Reduced `r × n` upper-trapezoidal factor `R₁` of full row rank `r = A.rank`. -/
  r₁ : Matrix (Fin A.rank) (Fin n) ℝ
  /-- Orthonormality `Q₁ᵀ * Q₁ = 1` of the columns of `Q₁`. -/
  q₁_ortho : q₁ᵀ * q₁ = 1
  /-- Orthonormality `Q₂ᵀ * Q₂ = 1` of the columns of `Q₂`. -/
  q₂_ortho : q₂ᵀ * q₂ = 1
  /-- Mutual orthogonality `Q₁ᵀ * Q₂ = 0` between `Q₁` and `Q₂`. -/
  q₁_transpose_mul_q₂ : q₁ᵀ * q₂ = 0
  /-- Orthogonal projector completeness `Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1`. -/
  proj_add_eq_one : q₁ * q₁ᵀ + q₂ * q₂ᵀ = 1
  /-- Upper-trapezoidal zero pattern `r₁ i j = 0` whenever `j < i`. -/
  r₁_upper : ∀ (i : Fin A.rank) (j : Fin n), (j : ℕ) < (i : ℕ) → r₁ i j = 0
  /-- Full row rank `A.rank` of the reduced upper-trapezoidal factor `R₁`. -/
  r₁_fullRowRank : r₁.HasFullRowRank
  /-- Column-pivoted QR factorization identity `A * P = Q₁ * R₁`. -/
  factor_eq : A * perm.permMatrix ℝ = q₁ * r₁

private lemma permMatrix_transpose_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

private lemma permMatrix_mul_transpose_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

private lemma permMatrix_transpose_mulVec_permMatrix_mulVec {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (σ.permMatrix ℝ)ᵀ *ᵥ (σ.permMatrix ℝ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, permMatrix_transpose_mul_self, Matrix.one_mulVec]

private lemma permMatrix_mulVec_permMatrix_transpose_mulVec {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    σ.permMatrix ℝ *ᵥ ((σ.permMatrix ℝ)ᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, permMatrix_mul_transpose_self, Matrix.one_mulVec]

namespace QRColumnPivot

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : QRColumnPivot A)

/-- The right factor `F.r₁` is upper trapezoidal. -/
theorem r₁_isUpperTrapezoidal : F.r₁.IsUpperTrapezoidal :=
  Matrix.isUpperTrapezoidal_iff.mpr fun i j hij ↦ F.r₁_upper i j hij

/-- The leading `A.rank` columns `F.q₁` are orthonormal (`F.q₁ᴴ * F.q₁ = 1`). -/
theorem q₁_isUnitaryCols : F.q₁.IsUnitaryCols :=
  Matrix.isUnitaryCols_iff.mpr (by simpa using F.q₁_ortho)

/-- The trailing `m - A.rank` columns `F.q₂` are orthonormal (`F.q₂ᴴ * F.q₂ = 1`). -/
theorem q₂_isUnitaryCols : F.q₂.IsUnitaryCols :=
  Matrix.isUnitaryCols_iff.mpr (by simpa using F.q₂_ortho)

/-- Orthogonality between `F.q₂` and `F.q₁`: `F.q₂ᵀ * F.q₁ = 0`. -/
@[simp] theorem q₂_transpose_mul_q₁ : F.q₂ᵀ * F.q₁ = 0 := by
  calc F.q₂ᵀ * F.q₁ = (F.q₁ᵀ * F.q₂)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = 0ᵀ := by rw [F.q₁_transpose_mul_q₂]
    _ = 0 := Matrix.transpose_zero

/-- The trailing orthogonal block `F.q₂` annihilates `A * P` on the left. -/
@[simp] theorem q₂_transpose_mul_A_perm : F.q₂ᵀ * (A * F.perm.permMatrix ℝ) = 0 := by
  rw [F.factor_eq, ← Matrix.mul_assoc, F.q₂_transpose_mul_q₁, Matrix.zero_mul]

/-- Left-multiplying `A * P` by `F.q₁ᵀ` recovers the full-row-rank upper factor `F.r₁`. -/
@[simp] theorem q₁_transpose_mul_A_perm : F.q₁ᵀ * (A * F.perm.permMatrix ℝ) = F.r₁ := by
  rw [F.factor_eq, ← Matrix.mul_assoc, F.q₁_ortho, Matrix.one_mul]

/-- The trailing orthogonal block `F.q₂` spans the left nullspace of `A`: `F.q₂ᵀ * A = 0`. -/
@[simp] theorem q₂_transpose_mul_A : F.q₂ᵀ * A = 0 := by
  calc F.q₂ᵀ * A = F.q₂ᵀ * (A * (F.perm.permMatrix ℝ * (F.perm.permMatrix ℝ)ᵀ)) := by
        rw [permMatrix_mul_transpose_self, Matrix.mul_one]
    _ = (F.q₂ᵀ * (A * F.perm.permMatrix ℝ)) * (F.perm.permMatrix ℝ)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [F.q₂_transpose_mul_A_perm, Matrix.zero_mul]

/-- Orthogonal projection onto `range F.q₁` fixes `A`: `F.q₁ * F.q₁ᵀ * A = A`. -/
@[simp] theorem proj_mul_A : F.q₁ * F.q₁ᵀ * A = A := by
  calc F.q₁ * F.q₁ᵀ * A = (1 - F.q₂ * F.q₂ᵀ) * A := by
        rw [← F.proj_add_eq_one, add_sub_cancel_right]
    _ = A - F.q₂ * (F.q₂ᵀ * A) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = A := by rw [F.q₂_transpose_mul_A, Matrix.mul_zero, sub_zero]

/-- Unpermuted factorization identity `A = F.q₁ * F.r₁ * Pᵀ`. -/
theorem factor_eq_mul_perm_transpose :
    A = F.q₁ * F.r₁ * (F.perm.permMatrix ℝ)ᵀ := by
  calc A = A * (F.perm.permMatrix ℝ * (F.perm.permMatrix ℝ)ᵀ) := by
        rw [permMatrix_mul_transpose_self, Matrix.mul_one]
    _ = (A * F.perm.permMatrix ℝ) * (F.perm.permMatrix ℝ)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = F.q₁ * F.r₁ * (F.perm.permMatrix ℝ)ᵀ := by rw [F.factor_eq]

/-- Transposed factorization identity `Aᵀ = P * F.r₁ᵀ * F.q₁ᵀ`. -/
theorem transpose_factor_eq :
    Aᵀ = F.perm.permMatrix ℝ * F.r₁ᵀ * F.q₁ᵀ := by
  calc Aᵀ = (F.q₁ * F.r₁ * (F.perm.permMatrix ℝ)ᵀ)ᵀ :=
        congrArg Matrix.transpose F.factor_eq_mul_perm_transpose
    _ = (F.perm.permMatrix ℝ)ᵀᵀ * (F.q₁ * F.r₁)ᵀ := Matrix.transpose_mul _ _
    _ = F.perm.permMatrix ℝ * (F.r₁ᵀ * F.q₁ᵀ) := by
        rw [Matrix.transpose_transpose, Matrix.transpose_mul]
    _ = F.perm.permMatrix ℝ * F.r₁ᵀ * F.q₁ᵀ := (Matrix.mul_assoc _ _ _).symm

end QRColumnPivot

/-- **Constructive existence of rank-revealing column-pivoted QR decomposition**: every real
matrix `A : Matrix (Fin m) (Fin n) ℝ` admits a `QRColumnPivot A` decomposition. -/
theorem exists_qrColumnPivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Nonempty (QRColumnPivot A) := by
  obtain ⟨Q, hQ, R, π, hR_trap, hR_zero, _, hR_unit, hA⟩ := Matrix.exists_cpqr_factorization A
  let q₁ : Matrix (Fin m) (Fin A.rank) ℝ := Q.submatrix id (Fin.castLE A.rank_le_height)
  let q₂ : Matrix (Fin m) (Fin (m - A.rank)) ℝ :=
    Q.submatrix id (fun t : Fin (m - A.rank) ↦ ⟨A.rank + t.1, by omega⟩)
  let r₁ : Matrix (Fin A.rank) (Fin n) ℝ := R.submatrix (Fin.castLE A.rank_le_height) id
  have hq₁ : q₁ᵀ * q₁ = 1 := by
    have h := Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup hQ A.rank_le_height
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hq₂ : q₂ᵀ * q₂ = 1 := by
    have h := Matrix.isUnitaryCols_submatrix_tail_of_mem_unitaryGroup hQ A.rank_le_height
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hq₁q₂ : q₁ᵀ * q₂ = 0 := by
    have h21 :=
      Matrix.conjTranspose_submatrix_tail_mul_castLE_of_mem_unitaryGroup hQ A.rank_le_height
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h21
    calc q₁ᵀ * q₂ = (q₂ᵀ * q₁)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [h21, Matrix.transpose_zero]
  have hproj : q₁ * q₁ᵀ + q₂ * q₂ᵀ = 1 := by
    have h :=
      Matrix.submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup hQ A.rank_le_height
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hr₁_upper : ∀ (i : Fin A.rank) (j : Fin n), (j : ℕ) < (i : ℕ) → r₁ i j = 0 :=
    fun i j hij ↦ (Matrix.isUpperTrapezoidal_iff.mp
      (hR_trap.submatrix_castLE_rows A.rank_le_height)) i j hij
  have hr₁_full : r₁.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    let R₁₁ : Matrix (Fin A.rank) (Fin A.rank) ℝ :=
      R.submatrix (Fin.castLE A.rank_le_height) (Fin.castLE A.rank_le_width)
    obtain ⟨z, hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hR_unit) y
    let x : Fin n → ℝ := fun j ↦ if hj : (j : ℕ) < A.rank then z ⟨j, hj⟩ else 0
    refine ⟨x, ?_⟩
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hsub : Finset.univ.image (Fin.castLE A.rank_le_width) ⊆
        (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective A.rank_le_width hab]
      have hterm : ∀ k : Fin A.rank,
          r₁ i (Fin.castLE A.rank_le_width k) * x (Fin.castLE A.rank_le_width k) =
            R₁₁ i k * z k := fun k ↦ by
        simp [r₁, R₁₁, x, k.isLt]
      simp_rw [hterm]
      exact congrFun hz i
    · intro j _ hj
      have hge : ¬ (j : ℕ) < A.rank := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [x, hge]
  have hQR : Q * R = q₁ * r₁ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE A.rank_le_height) ⊆
        (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective A.rank_le_height hab]
      rfl
    · intro l _ hl
      have hge : A.rank ≤ (l : ℕ) := by
        by_contra hlt
        exact hl (Finset.mem_image.mpr ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hR_zero l hge j, mul_zero]
  have hfac : A * π.permMatrix ℝ = q₁ * r₁ := by
    calc A * π.permMatrix ℝ = (Q * R * (π.permMatrix ℝ)ᴴ) * π.permMatrix ℝ := by rw [← hA]
      _ = Q * R * ((π.permMatrix ℝ)ᴴ * π.permMatrix ℝ) := Matrix.mul_assoc _ _ _
      _ = Q * R := by rw [Matrix.conjTranspose_permMatrix_mul, Matrix.mul_one]
      _ = q₁ * r₁ := hQR
  exact ⟨⟨q₁, q₂, π, r₁, hq₁, hq₂, hq₁q₂, hproj, hr₁_upper, hr₁_full, hfac⟩⟩

/-! ### 2. Least-Squares Constraint Reduction -/

private lemma piL2_norm_sq_eq_dotProduct {m : ℕ} (w : Fin m → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma piL2_norm_sq_eq_zero_iff {m : ℕ} (w : Fin m → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = 0 ↔ w = 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ congrArg (WithLp.toLp 2) h⟩

private lemma mulVec_dotProduct_mulVec {m k l : ℕ}
    (M : Matrix (Fin m) (Fin k) ℝ) (N : Matrix (Fin m) (Fin l) ℝ)
    (u : Fin k → ℝ) (v : Fin l → ℝ) :
    (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = u ⬝ᵥ ((Mᵀ * N) *ᵥ v) := by
  rw [dotProduct_comm (M *ᵥ u), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm, Matrix.mulVec_mulVec]

private lemma mulVec_eq_q₁_mulVec_r₁_mulVec_perm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) (x : Fin n → ℝ) :
    A *ᵥ x = F.q₁ *ᵥ (F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x)) := by
  calc A *ᵥ x = A *ᵥ (F.perm.permMatrix ℝ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x)) := by
        rw [permMatrix_mulVec_permMatrix_transpose_mulVec]
    _ = (A * F.perm.permMatrix ℝ) *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x) :=
        Matrix.mulVec_mulVec _ _ _
    _ = (F.q₁ * F.r₁) *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x) := by rw [F.factor_eq]
    _ = F.q₁ *ᵥ (F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x)) :=
        (Matrix.mulVec_mulVec _ _ _).symm

/-- **Orthogonal least-squares residual splitting**: for any `x : Fin n → ℝ` and `b : Fin m → ℝ`,
`‖A x - b‖₂² = ‖R₁ Pᵀ x - Q₁ᵀ b‖₂² + ‖Q₂ᵀ b‖₂²`. -/
theorem norm_sq_mulVec_sub_eq_reduced {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 =
      ‖WithLp.toLp 2 (F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x) - F.q₁ᵀ *ᵥ b)‖ ^ 2 +
        ‖WithLp.toLp 2 (F.q₂ᵀ *ᵥ b)‖ ^ 2 := by
  let u : Fin A.rank → ℝ := F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x) - F.q₁ᵀ *ᵥ b
  let v : Fin (m - A.rank) → ℝ := F.q₂ᵀ *ᵥ b
  have hAx := mulVec_eq_q₁_mulVec_r₁_mulVec_perm F x
  have hb : b = F.q₁ *ᵥ (F.q₁ᵀ *ᵥ b) + F.q₂ *ᵥ v := by
    calc b = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ b := (Matrix.one_mulVec b).symm
      _ = (F.q₁ * F.q₁ᵀ + F.q₂ * F.q₂ᵀ) *ᵥ b := by rw [F.proj_add_eq_one]
      _ = (F.q₁ * F.q₁ᵀ) *ᵥ b + (F.q₂ * F.q₂ᵀ) *ᵥ b := Matrix.add_mulVec _ _ _
      _ = F.q₁ *ᵥ (F.q₁ᵀ *ᵥ b) + F.q₂ *ᵥ v := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hres : A *ᵥ x - b = F.q₁ *ᵥ u + F.q₂ *ᵥ (-v) := by
    rw [hAx, hb]
    simp only [u, Matrix.mulVec_sub, Matrix.mulVec_neg]
    abel
  rw [piL2_norm_sq_eq_dotProduct, piL2_norm_sq_eq_dotProduct, piL2_norm_sq_eq_dotProduct, hres,
    add_dotProduct, dotProduct_add, dotProduct_add,
    mulVec_dotProduct_mulVec F.q₁ F.q₁ u u,
    mulVec_dotProduct_mulVec F.q₁ F.q₂ u (-v),
    mulVec_dotProduct_mulVec F.q₂ F.q₁ (-v) u,
    mulVec_dotProduct_mulVec F.q₂ F.q₂ (-v) (-v),
    F.q₁_ortho, F.q₁_transpose_mul_q₂, F.q₂_transpose_mul_q₁, F.q₂_ortho]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, add_zero, zero_add,
    neg_dotProduct, dotProduct_neg, neg_neg]
  rfl

/-- Because `F.r₁` has full row rank, the reduced least-squares equality system `F.r₁ x̃ = F.q₁ᵀ b`
always admits a solution `x̃ : Fin n → ℝ`. -/
theorem exists_reduced_leastSquares_sol {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) (b : Fin m → ℝ) :
    ∃ xTilde : Fin n → ℝ, F.r₁ *ᵥ xTilde = F.q₁ᵀ *ᵥ b :=
  F.r₁_fullRowRank.surjective_mulVec (F.q₁ᵀ *ᵥ b)

/-- **Least-squares equivalence (direct form)**: `x` minimizes `‖A x' - b‖₂²` over `ℝⁿ` if and
only if `F.r₁ *ᵥ (Pᵀ *ᵥ x) = F.q₁ᵀ *ᵥ b`. -/
theorem isLeastSquares_iff_reduced_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    (∀ x' : Fin n → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ x' - b)‖ ^ 2) ↔
      F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x) = F.q₁ᵀ *ᵥ b := by
  constructor
  · intro hmin
    obtain ⟨xTilde, hxTilde⟩ := exists_reduced_leastSquares_sol F b
    let x' := F.perm.permMatrix ℝ *ᵥ xTilde
    have hx' : F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x') = F.q₁ᵀ *ᵥ b := by
      dsimp [x']
      rw [permMatrix_transpose_mulVec_permMatrix_mulVec, hxTilde]
    have hle := hmin x'
    rw [norm_sq_mulVec_sub_eq_reduced F b x, norm_sq_mulVec_sub_eq_reduced F b x', hx', sub_self,
      WithLp.toLp_zero, norm_zero, zero_pow (by norm_num), zero_add] at hle
    have hsq0 :
        ‖WithLp.toLp 2 (F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x) - F.q₁ᵀ *ᵥ b)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp ((piL2_norm_sq_eq_zero_iff _).mp hsq0)
  · intro hred x'
    rw [norm_sq_mulVec_sub_eq_reduced F b x, norm_sq_mulVec_sub_eq_reduced F b x', hred, sub_self,
      WithLp.toLp_zero, norm_zero, zero_pow (by norm_num), zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- **Least-squares equivalence (permuted-variable form)**: `x` minimizes `‖A x' - b‖₂²` over `ℝⁿ`
if and only if `x = P *ᵥ x̃` for some `x̃` solving `F.r₁ *ᵥ x̃ = F.q₁ᵀ *ᵥ b`. -/
theorem isLeastSquares_iff_exists_reduced_sol {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    (∀ x' : Fin n → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ x' - b)‖ ^ 2) ↔
      ∃ xTilde : Fin n → ℝ, F.r₁ *ᵥ xTilde = F.q₁ᵀ *ᵥ b ∧ x = F.perm.permMatrix ℝ *ᵥ xTilde := by
  rw [isLeastSquares_iff_reduced_eq F]
  constructor
  · intro hred
    exact ⟨(F.perm.permMatrix ℝ)ᵀ *ᵥ x, hred,
      (permMatrix_mulVec_permMatrix_transpose_mulVec F.perm x).symm⟩
  · rintro ⟨xTilde, hxTilde, rfl⟩
    rw [permMatrix_transpose_mulVec_permMatrix_mulVec, hxTilde]

/-! ### 3. Consistent-System Linear Programming Reduction -/

/-- When `A x₀ = b` is consistent, `F.q₂ᵀ *ᵥ b = 0` and `F.q₁ *ᵥ (F.q₁ᵀ *ᵥ b) = b`. -/
theorem q2_transpose_mulVec_eq_zero_of_consistent {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) {b : Fin m → ℝ} (hcons : ∃ x₀ : Fin n → ℝ, A *ᵥ x₀ = b) :
    F.q₂ᵀ *ᵥ b = 0 ∧ F.q₁ *ᵥ (F.q₁ᵀ *ᵥ b) = b := by
  obtain ⟨x₀, rfl⟩ := hcons
  have hq2 : F.q₂ᵀ *ᵥ (A *ᵥ x₀) = 0 := by
    rw [Matrix.mulVec_mulVec, F.q₂_transpose_mul_A, Matrix.zero_mulVec]
  refine ⟨hq2, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, F.proj_mul_A]

/-- When `A x₀ = b` is consistent, `A *ᵥ x = b` is equivalent to the reduced full-row-rank
system `F.r₁ *ᵥ (Pᵀ *ᵥ x) = F.q₁ᵀ *ᵥ b`. -/
theorem mulVec_eq_iff_reduced_of_consistent {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) {b : Fin m → ℝ} (hcons : ∃ x₀ : Fin n → ℝ, A *ᵥ x₀ = b)
    (x : Fin n → ℝ) :
    A *ᵥ x = b ↔ F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x) = F.q₁ᵀ *ᵥ b := by
  have hAx := mulVec_eq_q₁_mulVec_r₁_mulVec_perm F x
  constructor
  · intro hx
    calc F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x)
        = (F.q₁ᵀ * F.q₁) *ᵥ (F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x)) := by
          rw [F.q₁_ortho, Matrix.one_mulVec]
      _ = F.q₁ᵀ *ᵥ (F.q₁ *ᵥ (F.r₁ *ᵥ ((F.perm.permMatrix ℝ)ᵀ *ᵥ x))) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = F.q₁ᵀ *ᵥ b := by rw [← hAx, hx]
  · intro hred
    rw [hAx, hred, (q2_transpose_mulVec_eq_zero_of_consistent F hcons).2]

/-- Permutation matrices preserve coordinatewise nonnegativity: `0 ≤ P *ᵥ x̃` iff `0 ≤ x̃`. -/
theorem permMatrix_mulVec_nonneg_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (xTilde : Fin n → ℝ) :
    (∀ i : Fin n, 0 ≤ (σ.permMatrix ℝ *ᵥ xTilde) i) ↔ ∀ i : Fin n, 0 ≤ xTilde i := by
  simp only [Matrix.permMatrix_mulVec, Function.comp_apply]
  exact ⟨fun h i ↦ by simpa using h (σ⁻¹ i), fun h i ↦ h (σ i)⟩

/-- Adjoint identity for permutation-matrix inner products: `c ⬝ᵥ (P *ᵥ x̃) = (Pᵀ *ᵥ c) ⬝ᵥ x̃`. -/
theorem dotProduct_permMatrix_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (c xTilde : Fin n → ℝ) :
    c ⬝ᵥ (σ.permMatrix ℝ *ᵥ xTilde) = ((σ.permMatrix ℝ)ᵀ *ᵥ c) ⬝ᵥ xTilde := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- When `A x₀ = b` is consistent, `P *ᵥ x̃` is primal feasible for `(A, b)` if and only if
`x̃` is primal feasible for `(F.r₁, F.q₁ᵀ *ᵥ b)`. -/
theorem reducedLP_isPrimalFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) {b : Fin m → ℝ} (hcons : ∃ x₀ : Fin n → ℝ, A *ᵥ x₀ = b)
    (xTilde : Fin n → ℝ) :
    LinearProgramming.IsPrimalFeasible A b (F.perm.permMatrix ℝ *ᵥ xTilde) ↔
      LinearProgramming.IsPrimalFeasible F.r₁ (F.q₁ᵀ *ᵥ b) xTilde := by
  rw [LinearProgramming.isPrimalFeasible_iff, LinearProgramming.isPrimalFeasible_iff,
    mulVec_eq_iff_reduced_of_consistent F hcons,
    permMatrix_transpose_mulVec_permMatrix_mulVec, permMatrix_mulVec_nonneg_iff]

/-- When `A x₀ = b` is consistent, `P *ᵥ x̃` is primal optimal for `(A, b, c)` if and only if
`x̃` is primal optimal for the reduced full-row-rank LP `(F.r₁, F.q₁ᵀ *ᵥ b, Pᵀ *ᵥ c)`. -/
theorem reducedLP_isPrimalOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) {b : Fin m → ℝ} (hcons : ∃ x₀ : Fin n → ℝ, A *ᵥ x₀ = b)
    (c xTilde : Fin n → ℝ) :
    LinearProgramming.IsPrimalOptimal A b c (F.perm.permMatrix ℝ *ᵥ xTilde) ↔
      LinearProgramming.IsPrimalOptimal F.r₁ (F.q₁ᵀ *ᵥ b)
        ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) xTilde := by
  let P := F.perm.permMatrix ℝ
  rw [LinearProgramming.isPrimalOptimal_iff, LinearProgramming.isPrimalOptimal_iff,
    reducedLP_isPrimalFeasible_iff F hcons]
  refine and_congr_right fun _ ↦ ⟨fun hopt xTilde' hxTilde' ↦ ?_, fun hopt x' hx' ↦ ?_⟩
  · rw [← dotProduct_permMatrix_mulVec, ← dotProduct_permMatrix_mulVec]
    exact hopt (P *ᵥ xTilde') ((reducedLP_isPrimalFeasible_iff F hcons xTilde').mpr hxTilde')
  · have hx'eq : x' = P *ᵥ (Pᵀ *ᵥ x') := by
      rw [Matrix.mulVec_mulVec, permMatrix_mul_transpose_self, Matrix.one_mulVec]
    rw [hx'eq] at hx' ⊢
    rw [dotProduct_permMatrix_mulVec, dotProduct_permMatrix_mulVec]
    exact hopt (Pᵀ *ᵥ x') ((reducedLP_isPrimalFeasible_iff F hcons (Pᵀ *ᵥ x')).mp hx')

/-! ### 4. KKT Solution Recovery and Rank-Deficient Witness -/

/-- **General KKT recovery (including inconsistent noisy data)**: given any solution `(x̃, ỹ, s̃)`
of the reduced KKT system `F.r₁ x̃ = F.q₁ᵀ b`, `F.r₁ᵀ ỹ + s̃ = Pᵀ c`, `x̃ * s̃ = 0`, `x̃ ≥ 0`,
`s̃ ≥ 0`, the recovered triple `(x, y, s) = (P x̃, F.q₁ ỹ, P s̃)` satisfies exact dual
feasibility `Aᵀ y + s = c`, complementary slackness `x * s = 0`, nonnegativity `(x, s) ≥ 0`, and
orthogonal-projection primal consistency `A x = F.q₁ (F.q₁ᵀ b)`. -/
theorem recoverKkt_general {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {xTilde : Fin n → ℝ} {yTilde : Fin A.rank → ℝ} {sTilde : Fin n → ℝ}
    (hP : F.r₁ *ᵥ xTilde = F.q₁ᵀ *ᵥ b)
    (hD : F.r₁ᵀ *ᵥ yTilde + sTilde = (F.perm.permMatrix ℝ)ᵀ *ᵥ c)
    (hC : xTilde * sTilde = 0)
    (hx : ∀ i : Fin n, 0 ≤ xTilde i) (hs : ∀ i : Fin n, 0 ≤ sTilde i) :
    Aᵀ *ᵥ (F.q₁ *ᵥ yTilde) + F.perm.permMatrix ℝ *ᵥ sTilde = c ∧
      (F.perm.permMatrix ℝ *ᵥ xTilde) * (F.perm.permMatrix ℝ *ᵥ sTilde) = 0 ∧
      ((∀ i : Fin n, 0 ≤ (F.perm.permMatrix ℝ *ᵥ xTilde) i) ∧
        ∀ i : Fin n, 0 ≤ (F.perm.permMatrix ℝ *ᵥ sTilde) i) ∧
      A *ᵥ (F.perm.permMatrix ℝ *ᵥ xTilde) = F.q₁ *ᵥ (F.q₁ᵀ *ᵥ b) := by
  let P := F.perm.permMatrix ℝ
  have hdual : Aᵀ *ᵥ (F.q₁ *ᵥ yTilde) + P *ᵥ sTilde = c := by
    calc Aᵀ *ᵥ (F.q₁ *ᵥ yTilde) + P *ᵥ sTilde
        = (P * F.r₁ᵀ * F.q₁ᵀ) *ᵥ (F.q₁ *ᵥ yTilde) + P *ᵥ sTilde := by
          rw [F.transpose_factor_eq]
      _ = P *ᵥ (F.r₁ᵀ *ᵥ ((F.q₁ᵀ * F.q₁) *ᵥ yTilde)) + P *ᵥ sTilde := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = P *ᵥ (F.r₁ᵀ *ᵥ yTilde) + P *ᵥ sTilde := by rw [F.q₁_ortho, Matrix.one_mulVec]
      _ = P *ᵥ (F.r₁ᵀ *ᵥ yTilde + sTilde) := (Matrix.mulVec_add _ _ _).symm
      _ = P *ᵥ (Pᵀ *ᵥ c) := by rw [hD]
      _ = c := by rw [Matrix.mulVec_mulVec, permMatrix_mul_transpose_self, Matrix.one_mulVec]
  have hcomp : (P *ᵥ xTilde) * (P *ᵥ sTilde) = 0 := by
    ext i
    simp only [P, Pi.mul_apply, Matrix.permMatrix_mulVec, Function.comp_apply, Pi.zero_apply]
    simpa using congrFun hC (F.perm i)
  have hnn : (∀ i : Fin n, 0 ≤ (P *ᵥ xTilde) i) ∧ ∀ i : Fin n, 0 ≤ (P *ᵥ sTilde) i :=
    ⟨(permMatrix_mulVec_nonneg_iff F.perm xTilde).mpr hx,
      (permMatrix_mulVec_nonneg_iff F.perm sTilde).mpr hs⟩
  have hprim : A *ᵥ (P *ᵥ xTilde) = F.q₁ *ᵥ (F.q₁ᵀ *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, F.factor_eq, ← Matrix.mulVec_mulVec, hP]
  exact ⟨hdual, hcomp, hnn, hprim⟩

/-- **Exact KKT recovery under consistent constraints**: when `A x₀ = b` is consistent, any
solution `(x̃, ỹ, s̃)` of the reduced KKT system lifts via `(x, y, s) = (P x̃, F.q₁ ỹ, P s̃)` to
a primal–dual optimal solution `(x, y)` of the original standard-form LP `(A, b, c)` satisfying
`A x = b`. -/
theorem recoverKkt_of_consistent {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : QRColumnPivot A) {b : Fin m → ℝ} (hcons : ∃ x₀ : Fin n → ℝ, A *ᵥ x₀ = b)
    (c : Fin n → ℝ) {xTilde : Fin n → ℝ} {yTilde : Fin A.rank → ℝ} {sTilde : Fin n → ℝ}
    (hP : F.r₁ *ᵥ xTilde = F.q₁ᵀ *ᵥ b)
    (hD : F.r₁ᵀ *ᵥ yTilde + sTilde = (F.perm.permMatrix ℝ)ᵀ *ᵥ c)
    (hC : xTilde * sTilde = 0)
    (hx : ∀ i : Fin n, 0 ≤ xTilde i) (hs : ∀ i : Fin n, 0 ≤ sTilde i) :
    A *ᵥ (F.perm.permMatrix ℝ *ᵥ xTilde) = b ∧
      LinearProgramming.IsPrimalOptimal A b c (F.perm.permMatrix ℝ *ᵥ xTilde) ∧
      LinearProgramming.IsDualOptimal A b c (F.q₁ *ᵥ yTilde) := by
  let P := F.perm.permMatrix ℝ
  obtain ⟨hdual, hcomp, ⟨hx_nn, hs_nn⟩, hprim⟩ := recoverKkt_general F b c hP hD hC hx hs
  have hAx : A *ᵥ (P *ᵥ xTilde) = b :=
    hprim.trans (q2_transpose_mulVec_eq_zero_of_consistent F hcons).2
  have hx_feas : LinearProgramming.IsPrimalFeasible A b (P *ᵥ xTilde) := ⟨hAx, hx_nn⟩
  have hslack : LinearProgramming.dualSlack A c (F.q₁ *ᵥ yTilde) = P *ᵥ sTilde := by
    rw [LinearProgramming.dualSlack_def, ← hdual, add_sub_cancel_left]
  have hy_feas : LinearProgramming.IsDualFeasible A c (F.q₁ *ᵥ yTilde) :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun j ↦ by
      rw [hslack]; exact hs_nn j
  have hcs : ∀ j : Fin n,
      LinearProgramming.dualSlack A c (F.q₁ *ᵥ yTilde) j * (P *ᵥ xTilde) j = 0 := fun j ↦ by
    rw [hslack, mul_comm]
    exact congrFun hcomp j
  exact ⟨hAx,
    LinearProgramming.isPrimalOptimal_of_complementary_slackness hx_feas hy_feas hcs,
    LinearProgramming.isDualOptimal_of_complementary_slackness hx_feas hy_feas hcs⟩

/-- **Concrete rank-deficient noisy LP witness**: the rank-1 matrix `A = [[0, 3], [0, 4]]` with
inconsistent noisy right-hand side `b = [71 / 25, 103 / 25]` admits an explicit `QRColumnPivot`
factorization with nontrivial column swap `Equiv.swap 0 1`, nonzero orthogonal residual
`F.q₂ᵀ *ᵥ b ≠ 0`, and global least-squares minimizer `x = [0, 1]`. -/
theorem exists_qrColumnPivot_rank_deficient_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (F : QRColumnPivot A)
      (x : Fin 2 → ℝ),
      A.rank = 1 ∧
      (¬ ∃ x₀ : Fin 2 → ℝ, A *ᵥ x₀ = b) ∧
      F.perm ≠ 1 ∧
      F.q₂ᵀ *ᵥ b ≠ 0 ∧
      (∀ x' : Fin 2 → ℝ,
        ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ x' - b)‖ ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![0, 4]]
  let b : Fin 2 → ℝ := ![71 / 25, 103 / 25]
  have hrank : A.rank = 1 := by
    have hvec : A = Matrix.vecMulVec ![3, 4] ![0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.vecMulVec_apply]
    have hle : A.rank ≤ 1 := hvec ▸ Matrix.rank_vecMulVec_le _ _
    have hpos : 0 < A.rank := by
      by_contra h0
      have hrank0 : A.rank = 0 := by omega
      have hrange : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrank0
      have hmem : A *ᵥ Pi.single 1 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single 1 1, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      have h01 := congrFun hmem 0
      simp [A, Matrix.mulVec, dotProduct] at h01
    omega
  have hmrank : 2 - A.rank = 1 := by omega
  let e₁ : Fin A.rank ≃ Fin 1 := finCongr hrank
  let e₂ : Fin (2 - A.rank) ≃ Fin 1 := finCongr hmrank
  let q₁ : Matrix (Fin 2) (Fin A.rank) ℝ :=
    Matrix.of fun i j ↦ (![![3 / 5], ![4 / 5]] : Matrix (Fin 2) (Fin 1) ℝ) i (e₁ j)
  let q₂ : Matrix (Fin 2) (Fin (2 - A.rank)) ℝ :=
    Matrix.of fun i j ↦ (![![-(4 / 5)], ![3 / 5]] : Matrix (Fin 2) (Fin 1) ℝ) i (e₂ j)
  let perm : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let r₁ : Matrix (Fin A.rank) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (![![5, 0]] : Matrix (Fin 1) (Fin 2) ℝ) (e₁ i) j
  have hq₁ : q₁ᵀ * q₁ = 1 := by
    ext i j
    have hij : i = j := e₁.injective (Subsingleton.elim _ _)
    subst hij
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two]
    simp [q₁]
    norm_num
  have hq₂ : q₂ᵀ * q₂ = 1 := by
    ext i j
    have hij : i = j := e₂.injective (Subsingleton.elim _ _)
    subst hij
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two]
    simp [q₂]
    norm_num
  have hq₁q₂ : q₁ᵀ * q₂ = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]
    simp [q₁, q₂]
    norm_num
  have hproj : q₁ * q₁ᵀ + q₂ * q₂ᵀ = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_equiv e₁ _ (fun k ↦ q₁ i (e₁.symm k) * q₁ j (e₁.symm k)) (fun k ↦ by simp),
      Fintype.sum_equiv e₂ _ (fun k ↦ q₂ i (e₂.symm k) * q₂ j (e₂.symm k)) (fun k ↦ by simp)]
    fin_cases i <;> fin_cases j <;> simp [q₁, q₂] <;> norm_num
  have hr₁_upper : ∀ (i : Fin A.rank) (j : Fin 2), (j : ℕ) < (i : ℕ) → r₁ i j = 0 := by
    intro i j hij
    have hi : (i : ℕ) = 0 := by omega
    omega
  have hr₁_full : r₁.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y (e₁.symm 0) / 5, 0], ?_⟩
    ext i
    have hi : i = e₁.symm 0 := e₁.injective (Subsingleton.elim _ _)
    subst hi
    simp [r₁, Matrix.mulVec, dotProduct]
    ring
  have hfac : A * perm.permMatrix ℝ = q₁ * r₁ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_equiv e₁ _ (fun k ↦ q₁ i (e₁.symm k) * r₁ (e₁.symm k) j) (fun k ↦ by simp)]
    fin_cases i <;> fin_cases j <;>
      simp [A, perm, q₁, r₁, Equiv.Perm.permMatrix, Equiv.swap_apply_def]
  let F : QRColumnPivot A :=
    ⟨q₁, q₂, perm, r₁, hq₁, hq₂, hq₁q₂, hproj, hr₁_upper, hr₁_full, hfac⟩
  let x : Fin 2 → ℝ := F.perm.permMatrix ℝ *ᵥ ![1, 0]
  refine ⟨A, b, F, x, hrank, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x₀, hx₀⟩
    have h0 := congrFun hx₀ 0
    have h1 := congrFun hx₀ 1
    simp [A, b, Matrix.mulVec, dotProduct] at h0 h1
    linarith
  · intro hperm
    have h0 := DFunLike.congr_fun hperm 0
    simp [F, perm] at h0
  · intro hq2b
    have h0 := congrFun hq2b (e₂.symm 0)
    simp [F, q₂, b, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  · rw [isLeastSquares_iff_reduced_eq F b x]
    have hx_perm : (F.perm.permMatrix ℝ)ᵀ *ᵥ x = ![1, 0] := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, permMatrix_transpose_mul_self, Matrix.one_mulVec]
    rw [hx_perm]
    ext i
    have hi : i = e₁.symm 0 := e₁.injective (Subsingleton.elim _ _)
    subst hi
    simp [F, r₁, q₁, b, Matrix.mulVec, dotProduct]
    norm_num

end Papers.arxiv_2006_07568
