module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Moucouf, S. Zriaa, "New approaches for
   solving linear confluent Vandermonde systems and inverse of their corresponding matrices via
   Taylor's expansion", arXiv:2010.03862 (v1), https://arxiv.org/abs/2010.03862. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionRegular
public import Papers.arxiv_2010_03862.HermiteBasis

/-!
# Explicit Inverse of Confluent Vandermonde Matrices, Linear Systems, and Companion Jordan Form

This module formalizes under standard Lean axioms the block confluent Vandermonde matrix, its
explicit closed-form inverse via Taylor expansion of generalized Hermite basis polynomials,
solution formulas for linear confluent Vandermonde systems, Jordan canonical form conjugation of
monic companion matrices, and generalized $\mathbf{r}_s$-confluent Vandermonde matrices:

1. The confluent Vandermonde matrix `confluentVandermonde`, the inverse block matrices
   `confluentInvBlock`, and the block-stacked inverse matrix `confluentVandermondeInv`.
2. Transposed change-of-basis identities between `hermiteFinBasis` and `canonicalDegreeLTBasis`,
   yielding the two-sided inverse identities, unit/determinant criteria, the explicit inverse
   theorem `(confluentVandermonde α m)⁻¹ = confluentVandermondeInv α m`, reindexed square inverses,
   and the polynomial matrix-vector identities connecting $(1, X, \ldots, X^{n-1})$ with the
   generalized Hermite basis polynomials.
3. Explicit closed-form solution equivalence `confluentVandermonde_system_iff` and matrix-vector
   representation `confluentVandermonde_system_eq_mulVec` for linear confluent Vandermonde systems,
   together with a counterexample `confluent_system_literal_exponent_counterexample` documenting the
   exponent typo in Equation (2.10).
4. The monic companion matrix `monicCompanion` via `Matrix.kostantCompanion` and the confluent
   Jordan form `confluentJordanForm` via `Matrix.upperBidiag`, the ring-general intertwining
   relation `monicCompanion_nodePoly_mul_confluentVandermonde`, and the conjugation identity
   `monicCompanion_nodePoly_eq_conj_confluentJordanForm`.
5. Generalized $\mathbf{r}_s$-confluent node blocks `rConfluentNodeBlock`, matrices
   `rConfluentVandermonde`, and explicit inverses `rConfluentVandermondeInv` with their two-sided
   inversion theorems.

## Main declarations

- `Papers.arxiv_2010_03862.confluentVandermonde`,
  `Papers.arxiv_2010_03862.confluentInvBlock`,
  `Papers.arxiv_2010_03862.confluentVandermondeInv`: confluent Vandermonde matrix and its
  explicit Maclaurin-expansion inverse blocks.
- `Papers.arxiv_2010_03862.transpose_toMatrix_hermiteFinBasis`,
  `Papers.arxiv_2010_03862.transpose_toMatrix_canonicalDegreeLTBasis_hermiteFinBasis`,
  `Papers.arxiv_2010_03862.confluentVandermonde_mul_inv`,
  `Papers.arxiv_2010_03862.confluentVandermondeInv_mul`,
  `Papers.arxiv_2010_03862.isUnit_confluentVandermonde`,
  `Papers.arxiv_2010_03862.det_confluentVandermonde_ne_zero`,
  `Papers.arxiv_2010_03862.confluentVandermonde_inv`,
  `Papers.arxiv_2010_03862.confluentVandermonde_reindex_inv`: change-of-basis and explicit
  inversion theorems for `confluentVandermonde`.
- `Papers.arxiv_2010_03862.confluentVandermonde_map_C_mulVec_hermiteBasisPoly`,
  `Papers.arxiv_2010_03862.confluentVandermondeInv_map_C_mulVec_X_pow`: polynomial matrix-vector
  identities between monomials and generalized Hermite basis polynomials.
- `Papers.arxiv_2010_03862.confluentVandermonde_system_iff`,
  `Papers.arxiv_2010_03862.confluentVandermonde_system_eq_mulVec`,
  `Papers.arxiv_2010_03862.confluent_system_literal_exponent_counterexample`: linear confluent
  Vandermonde system solver and counterexample for the literal exponent in Equation (2.10).
- `Papers.arxiv_2010_03862.monicCompanion`,
  `Papers.arxiv_2010_03862.charpoly_monicCompanion`,
  `Papers.arxiv_2010_03862.confluentJordanForm`,
  `Papers.arxiv_2010_03862.monicCompanion_nodePoly_mul_confluentVandermonde`,
  `Papers.arxiv_2010_03862.monicCompanion_nodePoly_eq_conj_confluentJordanForm`: companion matrix
  intertwining and Jordan canonical form conjugation.
- `Papers.arxiv_2010_03862.rConfluentNodeBlock`,
  `Papers.arxiv_2010_03862.rConfluentVandermonde`,
  `Papers.arxiv_2010_03862.rConfluentVandermondeInv`,
  `Papers.arxiv_2010_03862.rConfluentVandermonde_inv`: generalized
  $\mathbf{r}_s$-confluent Vandermonde matrices and their explicit inverses.

## Source correspondence

- `arXiv:2010.03862v1` (`main.tex`, lines 77–95):
  `confluentVandermonde`, `confluentVandermonde_apply_finSigmaFinEquiv`.
- `arXiv:2010.03862v1` (`main.tex`, lines 173–260, Theorem 2.4, eqs. (2.11)–(2.16)):
  `confluentInvBlock`, `confluentVandermondeInv`, `transpose_toMatrix_hermiteFinBasis`,
  `transpose_toMatrix_canonicalDegreeLTBasis_hermiteFinBasis`, `confluentVandermonde_mul_inv`,
  `confluentVandermondeInv_mul`, `isUnit_confluentVandermonde`,
  `det_confluentVandermonde_ne_zero`, `confluentVandermonde_inv`,
  `confluentVandermonde_reindex_inv`, `confluentVandermonde_map_C_mulVec_hermiteBasisPoly`,
  `confluentVandermondeInv_map_C_mulVec_X_pow`.
- `arXiv:2010.03862v1` (`main.tex`, lines 167–171 and 262–280, Corollary 2.5, eq. (2.10),
  eqs. (2.17)–(2.18)): `confluentVandermonde_system_iff`,
  `confluentVandermonde_system_eq_mulVec`, `confluent_system_literal_exponent_counterexample`.
- `arXiv:2010.03862v1` (`main.tex`, lines 367–387, Remark 2.8, eqs. (2.19)–(2.21)):
  `monicCompanion`, `monicCompanion_eq_of_sub_sum`, `charpoly_monicCompanion`,
  `confluentJordanForm`, `monicCompanion_nodePoly_mul_confluentVandermonde`,
  `monicCompanion_nodePoly_eq_conj_confluentJordanForm`.
- `arXiv:2010.03862v1` (`main.tex`, lines 389–404, Definition 2.9):
  `rConfluentNodeBlock`, `rConfluentNodeBlock_eq_mul_diagonal`, `rConfluentVandermonde`,
  `rConfluentVandermonde_eq_mul_diagonal`, `rConfluentVandermondeInv`,
  `rConfluentVandermonde_mul_inv`, `rConfluentVandermondeInv_mul`,
  `isUnit_rConfluentVandermonde`, `rConfluentVandermonde_inv`.

## Formalization Notes

- In `arXiv:2010.03862v1` (`main.tex`, line 169, Equation (2.10)),
  the exponent of $\alpha_j$ in the linear confluent Vandermonde system is printed as
  $\alpha_j^{r - j}$ rather than $\alpha_j^{r - k_j}$ (where $0 \le k_j \le m_j - 1$ is the
  derivative order indexing column $(j, k_j)$ of $V_G(P)$, matching Corollary 2.5 and the
  confluent block entry $\binom{r}{k_j} \alpha_j^{r - k_j}$ on line 88). Evaluating the literal
  exponent $r - j$ (using $1$-based node index $j \ge 1$ and $r = 0$) at $\mathbb{F} = \mathbb{Q}$,
  $\alpha = (2, 3)$, $m = (2, 1)$, and $u = (1, 0, 0)$ for the unique solution $x$ of the intended
  system gives $-19/18 \ne 1 = u_0$ (`confluent_system_literal_exponent_counterexample`). See
  `README.md` (`## Formalization Notes`) for details.
-/

public section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_2010_03862

/-! ### 1. Block confluent Vandermonde matrix and inverse blocks -/

section ConfluentVandermondeDefs

/-- The block confluent Vandermonde matrix $V_G(P) = (V_1 \mid \cdots \mid V_s)$ associated with
nodes $\alpha : \mathrm{Fin}\,s \to F$ and multiplicities $m : \mathrm{Fin}\,s \to \mathbb{N}$,
obtained by horizontally concatenating `confluentNodeBlock (∑ k, m k) (m k) (α k)` along
`finSigmaFinEquiv`. -/
def confluentVandermonde {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ) :
    Matrix (Fin (∑ k : Fin s, m k)) (Fin (∑ k : Fin s, m k)) F :=
  Matrix.of fun i c ↦
    confluentNodeBlock (∑ k : Fin s, m k) (m (finSigmaFinEquiv.symm c).1)
      (α (finSigmaFinEquiv.symm c).1) i (finSigmaFinEquiv.symm c).2

/-- Definitional unfolding of `confluentVandermonde`. -/
theorem confluentVandermonde_def {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) :
    confluentVandermonde α m = Matrix.of fun i c ↦
      confluentNodeBlock (∑ k : Fin s, m k) (m (finSigmaFinEquiv.symm c).1)
        (α (finSigmaFinEquiv.symm c).1) i (finSigmaFinEquiv.symm c).2 := by rfl

/-- Entry formula for `confluentVandermonde`. -/
theorem confluentVandermonde_apply {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (i c : Fin (∑ k : Fin s, m k)) :
    confluentVandermonde α m i c =
      confluentNodeBlock (∑ k : Fin s, m k) (m (finSigmaFinEquiv.symm c).1)
        (α (finSigmaFinEquiv.symm c).1) i (finSigmaFinEquiv.symm c).2 := by rfl

@[simp, grind =]
theorem confluentVandermonde_apply_finSigmaFinEquiv {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (i : Fin (∑ q : Fin s, m q)) (k : Fin s) (j : Fin (m k)) :
    confluentVandermonde α m i (finSigmaFinEquiv ⟨k, j⟩) =
      confluentNodeBlock (∑ q : Fin s, m q) (m k) (α k) i j := by
  rw [confluentVandermonde_apply, Equiv.symm_apply_apply]

/-- Unconditional binomial-power expression for `confluentVandermonde` at column index
`finSigmaFinEquiv ⟨k, j⟩`. -/
theorem confluentVandermonde_apply_finSigmaFinEquiv_eq_choose_mul_pow {F : Type*} [CommRing F]
    {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ) (i : Fin (∑ q : Fin s, m q)) (k : Fin s)
    (j : Fin (m k)) :
    confluentVandermonde α m i (finSigmaFinEquiv ⟨k, j⟩) =
      (i.val.choose j.val : F) * (α k) ^ (i.val - j.val) := by
  rw [confluentVandermonde_apply_finSigmaFinEquiv, confluentNodeBlock_apply_eq_choose_mul_pow]

/-- The $r$-th $m_r \times n$ block $\mathcal{L}_{r, m_r}$ of the explicit confluent Vandermonde
inverse, whose $(i, j)$ entry is $(j!)^{-1} (L_{r, i}[P])^{(j)}(0)$. -/
noncomputable def confluentInvBlock {F : Type*} [Field F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ)
    (r : Fin s) : Matrix (Fin (m r)) (Fin (∑ k : Fin s, m k)) F :=
  Matrix.of fun i j ↦
    ((j.val.factorial : F))⁻¹ *
      (Polynomial.derivative^[j.val] (hermiteBasisPoly α m r i.val)).eval 0

/-- Definitional unfolding of `confluentInvBlock`. -/
theorem confluentInvBlock_def {F : Type*} [Field F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ)
    (r : Fin s) :
    confluentInvBlock α m r = Matrix.of fun i j ↦
      ((j.val.factorial : F))⁻¹ *
        (Polynomial.derivative^[j.val] (hermiteBasisPoly α m r i.val)).eval 0 := by rfl

@[simp, grind =]
theorem confluentInvBlock_apply {F : Type*} [Field F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ)
    (r : Fin s) (i : Fin (m r)) (j : Fin (∑ k : Fin s, m k)) :
    confluentInvBlock α m r i j =
      ((j.val.factorial : F))⁻¹ *
        (Polynomial.derivative^[j.val] (hermiteBasisPoly α m r i.val)).eval 0 := by rfl

/-- Over a field of characteristic zero, the $(i, j)$ entry of `confluentInvBlock α m r` equals the
$j$-th coefficient of `hermiteBasisPoly α m r i.val`. -/
theorem confluentInvBlock_apply_eq_coeff {F : Type*} [Field F] [CharZero F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (r : Fin s) (i : Fin (m r)) (j : Fin (∑ k : Fin s, m k)) :
    confluentInvBlock α m r i j = (hermiteBasisPoly α m r i.val).coeff j.val := by
  rw [confluentInvBlock_apply, ← coeff_eq_inv_factorial_mul_iterDeriv_eval_zero]

/-- The explicit confluent Vandermonde inverse matrix obtained by vertically stacking the blocks
`confluentInvBlock α m r` along `finSigmaFinEquiv`. -/
noncomputable def confluentVandermondeInv {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) : Matrix (Fin (∑ k : Fin s, m k)) (Fin (∑ k : Fin s, m k)) F :=
  Matrix.of fun r c ↦
    confluentInvBlock α m (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2 c

/-- Definitional unfolding of `confluentVandermondeInv`. -/
theorem confluentVandermondeInv_def {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) :
    confluentVandermondeInv α m = Matrix.of fun r c ↦
      confluentInvBlock α m (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2 c := by rfl

/-- Entry formula for `confluentVandermondeInv`. -/
theorem confluentVandermondeInv_apply {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (r c : Fin (∑ k : Fin s, m k)) :
    confluentVandermondeInv α m r c =
      confluentInvBlock α m (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2 c := by rfl

@[simp, grind =]
theorem confluentVandermondeInv_apply_finSigmaFinEquiv {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (r : Fin s) (i : Fin (m r)) (j : Fin (∑ q : Fin s, m q)) :
    confluentVandermondeInv α m (finSigmaFinEquiv ⟨r, i⟩) j = confluentInvBlock α m r i j := by
  rw [confluentVandermondeInv_apply, Equiv.symm_apply_apply]

end ConfluentVandermondeDefs

/-! ### 2. Change-of-basis identities and explicit inversion of confluent Vandermonde matrices -/

section ConfluentInversion

private theorem finSigmaFinEquiv_trans_finCongr_rfl_symm {s : ℕ} {m : Fin s → ℕ}
    (p : (k : Fin s) × Fin (m k)) :
    (finSigmaFinEquiv.trans (finCongr (rfl : ∑ k : Fin s, m k = ∑ k : Fin s, m k))).symm
      (finSigmaFinEquiv p) = p := by
  simp

/-- The transpose of the change-of-basis matrix from `hermiteFinBasis α hα m hm rfl` to
`canonicalDegreeLTBasis F (∑ k, m k)` equals `confluentVandermonde α m`. -/
theorem transpose_toMatrix_hermiteFinBasis {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j) :
    ((hermiteFinBasis α hα m hm rfl).toMatrix
      (canonicalDegreeLTBasis F (∑ k : Fin s, m k)))ᵀ = confluentVandermonde α m := by
  ext i j
  obtain ⟨⟨k, l⟩, rfl⟩ := finSigmaFinEquiv.surjective j
  rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, hermiteFinBasis_repr_apply,
    finSigmaFinEquiv_trans_finCongr_rfl_symm, coe_canonicalDegreeLTBasis_apply,
    confluentVandermonde_apply_finSigmaFinEquiv, confluentNodeBlock_apply_eq_iterDeriv]

/-- The transpose of the change-of-basis matrix from `canonicalDegreeLTBasis F (∑ k, m k)` to
`hermiteFinBasis α hα m hm rfl` equals `confluentVandermondeInv α m`. -/
theorem transpose_toMatrix_canonicalDegreeLTBasis_hermiteFinBasis {F : Type*} [Field F]
    [CharZero F] {s : ℕ} {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ}
    (hm : ∀ j, 0 < m j) :
    ((canonicalDegreeLTBasis F (∑ k : Fin s, m k)).toMatrix
      (hermiteFinBasis α hα m hm rfl))ᵀ = confluentVandermondeInv α m := by
  ext i j
  obtain ⟨⟨r, k⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, canonicalDegreeLTBasis_repr_apply,
    coe_hermiteFinBasis_apply, finSigmaFinEquiv_trans_finCongr_rfl_symm,
    confluentVandermondeInv_apply_finSigmaFinEquiv, confluentInvBlock_apply_eq_coeff]

/-- Right-inverse identity $V_G(P) \, V_G^{-1}(P) = I_n$ over a field of characteristic zero with
distinct nodes $\alpha$ and positive multiplicities $m$. -/
theorem confluentVandermonde_mul_inv {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j) :
    confluentVandermonde α m * confluentVandermondeInv α m = 1 := by
  rw [← transpose_toMatrix_hermiteFinBasis hα hm,
    ← transpose_toMatrix_canonicalDegreeLTBasis_hermiteFinBasis hα hm,
    ← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]

/-- Left-inverse identity $V_G^{-1}(P) \, V_G(P) = I_n$ over a field of characteristic zero with
distinct nodes $\alpha$ and positive multiplicities $m$. -/
theorem confluentVandermondeInv_mul {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j) :
    confluentVandermondeInv α m * confluentVandermonde α m = 1 := by
  rw [← transpose_toMatrix_hermiteFinBasis hα hm,
    ← transpose_toMatrix_canonicalDegreeLTBasis_hermiteFinBasis hα hm,
    ← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]

/-- The confluent Vandermonde matrix `confluentVandermonde α m` is a unit over any field of
characteristic zero when the nodes $\alpha$ are distinct and all multiplicities $m_j$ are
positive. -/
theorem isUnit_confluentVandermonde {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j) :
    IsUnit (confluentVandermonde α m) :=
  ⟨⟨confluentVandermonde α m, confluentVandermondeInv α m,
    confluentVandermonde_mul_inv hα hm, confluentVandermondeInv_mul hα hm⟩, rfl⟩

/-- The determinant of `confluentVandermonde α m` is nonzero over a field of characteristic zero
when $\alpha$ is injective and all $m_j > 0$. -/
theorem det_confluentVandermonde_ne_zero {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j) :
    (confluentVandermonde α m).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (confluentVandermondeInv_mul hα hm)

/-- Explicit matrix inversion formula $(V_G(P))^{-1} = V_G^{-1}(P)$ over a field of
characteristic zero with distinct nodes $\alpha$ and positive multiplicities $m$. -/
theorem confluentVandermonde_inv {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j) :
    (confluentVandermonde α m)⁻¹ = confluentVandermondeInv α m :=
  Matrix.inv_eq_right_inv (confluentVandermonde_mul_inv hα hm)

private theorem matrix_reindex_mul {l l' R : Type*} [Fintype l] [Fintype l']
    [NonUnitalNonAssocSemiring R] (e : l ≃ l') (A B : Matrix l l R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)

private theorem matrix_reindex_one {l l' R : Type*} [DecidableEq l] [DecidableEq l'] [Zero R]
    [One R] (e : l ≃ l') :
    Matrix.reindex e e (1 : Matrix l l R) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Reindexed explicit matrix inversion formula for `confluentVandermonde α m` on `Fin n` when
$\sum_{k=0}^{s-1} m_k = n$. -/
theorem confluentVandermonde_reindex_inv {F : Type*} [Field F] [CharZero F] {s n : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j)
    (hn : ∑ k : Fin s, m k = n) :
    (Matrix.reindex (finCongr hn) (finCongr hn) (confluentVandermonde α m))⁻¹ =
      Matrix.reindex (finCongr hn) (finCongr hn) (confluentVandermondeInv α m) := by
  classical
  refine Matrix.inv_eq_right_inv ?_
  rw [matrix_reindex_mul, confluentVandermonde_mul_inv hα hm, matrix_reindex_one]

/-- Polynomial matrix-vector identity expressing $(1, X, \ldots, X^{n-1})^T$ as
$V_G(P)$ times the vector of generalized Hermite basis polynomials. -/
theorem confluentVandermonde_map_C_mulVec_hermiteBasisPoly {F : Type*} [Field F] [CharZero F]
    {s : ℕ} {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j) :
    (confluentVandermonde α m).map Polynomial.C *ᵥ
        (fun c ↦ hermiteBasisPoly α m (finSigmaFinEquiv.symm c).1
          (finSigmaFinEquiv.symm c).2.val) =
      fun r ↦ X ^ r.val := by
  funext r
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.map_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv]
  have hsum :
      (∑ p : (k : Fin s) × Fin (m k),
          C (confluentVandermonde α m r (finSigmaFinEquiv p)) *
            hermiteBasisPoly α m (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).1
              (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).2.val) =
        ∑ p : (k : Fin s) × Fin (m k),
          C (confluentVandermonde α m r (finSigmaFinEquiv p)) *
            hermiteBasisPoly α m p.1 p.2.val :=
    Finset.sum_congr rfl fun p _ ↦ by rw [Equiv.symm_apply_apply]
  rw [hsum, Fintype.sum_sigma]
  simp only [confluentVandermonde_apply_finSigmaFinEquiv, confluentNodeBlock_apply_eq_iterDeriv]
  have hmem : (X ^ r.val : F[X]) ∈ Polynomial.degreeLT F (∑ k : Fin s, m k) := by
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_X_pow_le r.val).trans_lt (Nat.cast_lt.mpr r.isLt)
  exact (eq_sum_hermiteBasisPoly hα hm hmem).symm

/-- Polynomial matrix-vector identity expressing the generalized Hermite basis polynomials as
$V_G^{-1}(P)$ times $(1, X, \ldots, X^{n-1})^T$ via Maclaurin expansion at $0$. -/
theorem confluentVandermondeInv_map_C_mulVec_X_pow {F : Type*} [Field F] [CharZero F]
    {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ) :
    (confluentVandermondeInv α m).map Polynomial.C *ᵥ
        (fun r : Fin (∑ k : Fin s, m k) ↦ X ^ r.val) =
      fun c ↦ hermiteBasisPoly α m (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2.val := by
  funext c
  obtain ⟨⟨j, k⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  rw [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.map_apply, confluentVandermondeInv_apply_finSigmaFinEquiv,
    confluentInvBlock_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ C (((i.factorial : F))⁻¹ *
      (Polynomial.derivative^[i] (hermiteBasisPoly α m j k.val)).eval 0) * X ^ i)]
  have hmem := hermiteBasisPoly_mem_degreeLT α m j k.isLt
  exact (eq_sum_iterDeriv_eval_zero_of_mem_degreeLT hmem).symm

end ConfluentInversion

/-! ### 3. Linear confluent Vandermonde systems and Equation (2.10) exponent discrepancy -/

section ConfluentSystems

private theorem confluentVandermonde_mulVec_finSigmaFinEquiv {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (x : (j : Fin s) → Fin (m j) → F)
    (r : Fin (∑ k : Fin s, m k)) :
    (confluentVandermonde α m *ᵥ
        (fun c ↦ x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)) r =
      ∑ j : Fin s, ∑ k : Fin (m j),
        x j k * (r.val.choose k.val : F) * (α j) ^ (r.val - k.val) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSigmaFinEquiv]
  have hsum :
      (∑ p : (k : Fin s) × Fin (m k),
          confluentVandermonde α m r (finSigmaFinEquiv p) *
            x (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).1
              (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).2) =
        ∑ p : (k : Fin s) × Fin (m k),
          confluentVandermonde α m r (finSigmaFinEquiv p) * x p.1 p.2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [Equiv.symm_apply_apply]
  rw [hsum, Fintype.sum_sigma]
  simp only [confluentVandermonde_apply_finSigmaFinEquiv_eq_choose_mul_pow]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem confluentVandermondeInv_mulVec_finSigmaFinEquiv {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (u : Fin (∑ q : Fin s, m q) → F)
    (j : Fin s) (k : Fin (m j)) :
    (confluentVandermondeInv α m *ᵥ u) (finSigmaFinEquiv ⟨j, k⟩) =
      (confluentInvBlock α m j *ᵥ u) k := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [confluentVandermondeInv_apply_finSigmaFinEquiv]

/-- Matrix-vector expression for the closed-form solution of a linear confluent Vandermonde system
in terms of the inverse block `confluentInvBlock α m j`. -/
theorem confluentVandermonde_system_eq_mulVec {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (u : Fin (∑ q : Fin s, m q) → F)
    (j : Fin s) (k : Fin (m j)) :
    (∑ i : Fin (∑ q : Fin s, m q),
        (u i / (i.val.factorial : F)) *
          (Polynomial.derivative^[i.val] (hermiteBasisPoly α m j k.val)).eval 0) =
      (confluentInvBlock α m j *ᵥ u) k := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [confluentInvBlock_apply, div_eq_mul_inv]
  ring

/-- Explicit solution equivalence for the linear confluent Vandermonde system over a field of
characteristic zero with distinct nodes $\alpha$ and positive multiplicities $m$. -/
theorem confluentVandermonde_system_iff {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j)
    (u : Fin (∑ k : Fin s, m k) → F) (x : (j : Fin s) → Fin (m j) → F) :
    (∀ r : Fin (∑ k : Fin s, m k),
        ∑ j : Fin s, ∑ k : Fin (m j),
          x j k * (r.val.choose k.val : F) * (α j) ^ (r.val - k.val) = u r) ↔
      ∀ (j : Fin s) (k : Fin (m j)),
        x j k = ∑ i : Fin (∑ q : Fin s, m q),
          (u i / (i.val.factorial : F)) *
            (Polynomial.derivative^[i.val] (hermiteBasisPoly α m j k.val)).eval 0 := by
  let xFlat : Fin (∑ k : Fin s, m k) → F :=
    fun c ↦ x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2
  have hsys :
      (∀ r : Fin (∑ k : Fin s, m k),
          ∑ j : Fin s, ∑ k : Fin (m j),
            x j k * (r.val.choose k.val : F) * (α j) ^ (r.val - k.val) = u r) ↔
        confluentVandermonde α m *ᵥ xFlat = u := by
    simp only [funext_iff, confluentVandermonde_mulVec_finSigmaFinEquiv, xFlat]
  have hinv :
      confluentVandermonde α m *ᵥ xFlat = u ↔ xFlat = confluentVandermondeInv α m *ᵥ u := by
    constructor
    · intro h
      have hmul := congrArg (confluentVandermondeInv α m *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, confluentVandermondeInv_mul hα hm, Matrix.one_mulVec] at hmul
    · intro h
      have hmul := congrArg (confluentVandermonde α m *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, confluentVandermonde_mul_inv hα hm, Matrix.one_mulVec] at hmul
  rw [hsys, hinv]
  constructor
  · intro h j k
    have hj := congrFun h (finSigmaFinEquiv ⟨j, k⟩)
    dsimp only [xFlat] at hj
    rw [Equiv.symm_apply_apply, confluentVandermondeInv_mulVec_finSigmaFinEquiv] at hj
    exact hj.trans (confluentVandermonde_system_eq_mulVec α m u j k).symm
  · intro h
    funext c
    obtain ⟨⟨j, k⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    dsimp only [xFlat]
    rw [Equiv.symm_apply_apply, confluentVandermondeInv_mulVec_finSigmaFinEquiv]
    exact (h j k).trans (confluentVandermonde_system_eq_mulVec α m u j k)

/-- Counterexample demonstrating that replacing the derivative-order exponent $\alpha_j^{r - k_j}$
by the node-index exponent $\alpha_j^{r - (j + 1)}$ ($1$-based $\alpha_j^{r - j}$) fails at
$r = 0$ even when all standing assumptions hold: over $\mathbb{Q}$ with $\alpha = (2, 3)$,
$m = (2, 1)$, and $u = (1, 0, 0)$, the unique solution $x$ of the intended confluent Vandermonde
system yields $-19/18 \ne 1 = u_0$. -/
theorem confluent_system_literal_exponent_counterexample :
    let α : Fin 2 → ℚ := ![2, 3]
    let m : Fin 2 → ℕ := ![2, 1]
    let u : Fin (∑ j : Fin 2, m j) → ℚ :=
      (![1, 0, 0] : Fin 3 → ℚ) ∘ Fin.cast (by decide)
    let x : (j : Fin 2) → Fin (m j) → ℚ := fun j k ↦ (confluentInvBlock α m j *ᵥ u) k
    Function.Injective α ∧ (∀ j : Fin 2, α j ≠ 0) ∧ (∀ j : Fin 2, 0 < m j) ∧
      (∀ r : Fin (∑ j : Fin 2, m j),
        ∑ j : Fin 2, ∑ k : Fin (m j),
          x j k * (r.val.choose k.val : ℚ) * (α j) ^ (r.val - k.val) = u r) ∧
      (∑ j : Fin 2, ∑ k : Fin (m j),
        x j k * ((0 : ℕ).choose k.val : ℚ) *
          (α j) ^ ((0 : ℤ) - ((j.val : ℤ) + 1))) ≠ u ⟨0, by decide⟩ := by
  intro α m u x
  have hα : Function.Injective α := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [α]
  have hα0 : ∀ j : Fin 2, α j ≠ 0 := fun j ↦ by fin_cases j <;> simp [α]
  have hm : ∀ j : Fin 2, 0 < m j := fun j ↦ by fin_cases j <;> decide
  have hsys :
      ∀ r : Fin (∑ j : Fin 2, m j),
        ∑ j : Fin 2, ∑ k : Fin (m j),
          x j k * (r.val.choose k.val : ℚ) * (α j) ^ (r.val - k.val) = u r := by
    rw [confluentVandermonde_system_iff hα hm u x]
    intro j k
    exact (confluentVandermonde_system_eq_mulVec α m u j k).symm
  refine ⟨hα, hα0, hm, hsys, ?_⟩
  have hsum2 : ∀ f : Fin (m 0) → ℚ,
      ∑ k : Fin (m 0), f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    fun f ↦ Fin.sum_univ_two (f : Fin 2 → ℚ)
  have hsum1 : ∀ f : Fin (m 1) → ℚ,
      ∑ k : Fin (m 1), f k = f ⟨0, by decide⟩ :=
    fun f ↦ Fin.sum_univ_one (f : Fin 1 → ℚ)
  have hr0 := hsys ⟨0, by decide⟩
  have hr1 := hsys ⟨1, by decide⟩
  have hr2 := hsys ⟨2, by decide⟩
  have hu0 : u ⟨0, by decide⟩ = 1 := rfl
  have hu1 : u ⟨1, by decide⟩ = 0 := rfl
  have hu2 : u ⟨2, by decide⟩ = 0 := rfl
  rw [hu0] at hr0
  rw [hu1] at hr1
  rw [hu2] at hr2
  simp only [Fin.sum_univ_two, hsum2, hsum1] at hr0 hr1 hr2
  dsimp only [α] at hr0 hr1 hr2
  norm_num at hr0 hr1 hr2
  have hx00 : x 0 ⟨0, by decide⟩ = -3 := by linarith
  have hx10 : x 1 ⟨0, by decide⟩ = 4 := by linarith
  rw [hu0]
  simp only [Fin.sum_univ_two, hsum2, hsum1]
  dsimp only [α]
  norm_num
  rw [hx00, hx10]
  norm_num

end ConfluentSystems

/-! ### 4. Companion matrix and confluent Jordan canonical form -/

section CompanionAndJordanForm

/-- The $n \times n$ companion matrix $C_P$ of a polynomial $P \in F[X]$, having `1` on the
superdiagonal and `-P.coeff j` along the bottom row ($j = 0, \ldots, n - 1$). -/
def monicCompanion {F : Type*} [CommRing F] (n : ℕ) (P : F[X]) : Matrix (Fin n) (Fin n) F :=
  Matrix.kostantCompanion (fun i : Fin n ↦ P.coeff (n - 1 - i.val))

/-- Definitional unfolding of `monicCompanion`. -/
theorem monicCompanion_def {F : Type*} [CommRing F] (n : ℕ) (P : F[X]) :
    monicCompanion n P =
      Matrix.kostantCompanion (fun i : Fin n ↦ P.coeff (n - 1 - i.val)) := by rfl

/-- Entry formula for `monicCompanion`. -/
theorem monicCompanion_apply {F : Type*} [CommRing F] (n : ℕ) (P : F[X]) (i j : Fin n) :
    monicCompanion n P i j =
      if i.val + 1 = j.val then 1 else if i.val + 1 = n then -P.coeff j.val else 0 := by
  rw [monicCompanion_def, Matrix.kostantCompanion_apply]
  have hrev : n - 1 - (Fin.rev j).val = j.val := by
    rw [Fin.val_rev]; have := j.isLt; omega
  rw [hrev]

@[simp, grind =]
theorem monicCompanion_apply_castSucc_succ {F : Type*} [CommRing F] {m : ℕ} (P : F[X])
    (i : Fin m) :
    monicCompanion (m + 1) P i.castSucc i.succ = 1 :=
  Matrix.kostantCompanion_apply_castSucc_succ _ i

/-- Superdiagonal entries of `monicCompanion n P` equal `1`. -/
theorem monicCompanion_apply_of_val_succ_eq {F : Type*} [CommRing F] {n : ℕ} (P : F[X])
    {i j : Fin n} (h : i.val + 1 = j.val) :
    monicCompanion n P i j = 1 :=
  Matrix.kostantCompanion_apply_of_val_succ_eq _ h

@[simp, grind =]
theorem monicCompanion_apply_last {F : Type*} [CommRing F] {m : ℕ} (P : F[X]) (j : Fin (m + 1)) :
    monicCompanion (m + 1) P (Fin.last m) j = -P.coeff j.val := by
  rw [monicCompanion_apply]
  have hj : m + 1 ≠ j.val := Nat.ne_of_gt j.isLt
  simp [hj]

/-- Entries of `monicCompanion n P` outside the superdiagonal and bottom row vanish. -/
theorem monicCompanion_apply_of_val_succ_lt {F : Type*} [CommRing F] {n : ℕ} (P : F[X])
    {i j : Fin n} (hi : i.val + 1 < n) (hij : i.val + 1 ≠ j.val) :
    monicCompanion n P i j = 0 :=
  Matrix.kostantCompanion_apply_of_val_succ_lt _ hi hij

/-- When $P(X) = X^n - \sum_{i=0}^{n-1} a_i X^{n - 1 - i}$, the bottom row of `monicCompanion n P`
reads $(a_{n-1}, a_{n-2}, \ldots, a_0)$. -/
theorem monicCompanion_eq_of_sub_sum {F : Type*} [CommRing F] {n : ℕ} (a : Fin n → F)
    {P : F[X]} (hP : P = X ^ n - ∑ i : Fin n, C (a i) * X ^ (n - 1 - i.val)) :
    monicCompanion n P = Matrix.of fun i j ↦
      if i.val + 1 = j.val then 1 else if i.val + 1 = n then a (Fin.rev j) else 0 := by
  ext i j
  rw [monicCompanion_apply, Matrix.of_apply]
  by_cases h1 : i.val + 1 = j.val
  · simp [h1]
  · by_cases h2 : i.val + 1 = n
    · simp only [h2, ↓reduceIte]
      have hcoeff : P.coeff j.val = -a (Fin.rev j) := by
        rw [hP, Polynomial.coeff_sub]
        have hjlt : j.val ≠ n := ne_of_lt j.isLt
        rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hjlt, zero_sub]
        change -(Polynomial.lcoeff F j.val
          (∑ i : Fin n, C (a i) * X ^ (n - 1 - i.val))) = -a (Fin.rev j)
        rw [map_sum]
        congr 1
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_boole]
        rw [Finset.sum_eq_single (Fin.rev j)]
        · have heq : n - 1 - (Fin.rev j).val = j.val := by
            rw [Fin.val_rev]; have := j.isLt; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heq.symm h]
        · intro k _ hk
          have hne : n - 1 - k.val ≠ j.val := by
            intro heq
            apply hk
            ext
            rw [Fin.val_rev]
            have := j.isLt
            have := k.isLt
            omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hcoeff, neg_neg]
    · simp [h1, h2]

/-- If `P` is monic of degree `n`, then the characteristic polynomial of `monicCompanion n P`
equals `P`. -/
theorem charpoly_monicCompanion {F : Type*} [CommRing F] {n : ℕ} {P : F[X]}
    (hP : P.Monic) (hdeg : P.natDegree = n) :
    (monicCompanion n P).charpoly = P := by
  rw [monicCompanion_def, Matrix.charpoly_kostantCompanion]
  have hrev : ∀ j : Fin n, P.coeff (n - 1 - (Fin.rev j).val) = P.coeff j.val := fun j ↦ by
    rw [Fin.val_rev]; have := j.isLt; congr 1; omega
  simp_rw [hrev]
  have hsum : P = ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ i := by
    have h := P.as_sum_range_C_mul_X_pow
    rwa [hdeg] at h
  conv_rhs => rw [hsum, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have hcn : P.coeff n = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]; exact hP.leadingCoeff
  rw [hcn, C_1, one_mul, add_comm]

/-- The confluent Jordan canonical form matrix $J$ associated with nodes $\alpha$ and
multiplicities $m$, formed as the block-diagonal direct sum of `Matrix.upperBidiag (fun _ ↦ α k)`
blocks along `finSigmaFinEquiv`. -/
def confluentJordanForm {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ) :
    Matrix (Fin (∑ k : Fin s, m k)) (Fin (∑ k : Fin s, m k)) F :=
  Matrix.of fun r c ↦
    let p := finSigmaFinEquiv.symm r
    let q := finSigmaFinEquiv.symm c
    if h : p.1 = q.1 then
      Matrix.upperBidiag (fun _ : Fin (m p.1) ↦ α p.1) p.2 (Fin.cast (congrArg m h.symm) q.2)
    else 0

/-- Definitional unfolding of `confluentJordanForm`. -/
theorem confluentJordanForm_def {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) :
    confluentJordanForm α m = Matrix.of fun r c ↦
      let p := finSigmaFinEquiv.symm r
      let q := finSigmaFinEquiv.symm c
      if h : p.1 = q.1 then
        Matrix.upperBidiag (fun _ : Fin (m p.1) ↦ α p.1) p.2 (Fin.cast (congrArg m h.symm) q.2)
      else 0 := by rfl

/-- Block-entry formula for `confluentJordanForm`. -/
theorem confluentJordanForm_apply_finSigmaFinEquiv {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (k₁ k₂ : Fin s) (i : Fin (m k₁)) (j : Fin (m k₂)) :
    confluentJordanForm α m (finSigmaFinEquiv ⟨k₁, i⟩) (finSigmaFinEquiv ⟨k₂, j⟩) =
      if h : k₁ = k₂ then
        Matrix.upperBidiag (fun _ : Fin (m k₁) ↦ α k₁) i (Fin.cast (congrArg m h.symm) j)
      else 0 := by
  rw [confluentJordanForm_def, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp, grind =]
theorem confluentJordanForm_apply_finSigmaFinEquiv_same {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (k : Fin s) (i j : Fin (m k)) :
    confluentJordanForm α m (finSigmaFinEquiv ⟨k, i⟩) (finSigmaFinEquiv ⟨k, j⟩) =
      Matrix.upperBidiag (fun _ : Fin (m k) ↦ α k) i j := by
  rw [confluentJordanForm_apply_finSigmaFinEquiv]
  split_ifs
  · rfl
  · contradiction

@[simp, grind =]
theorem confluentJordanForm_apply_finSigmaFinEquiv_of_ne {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) {k₁ k₂ : Fin s} (hk : k₁ ≠ k₂)
    (i : Fin (m k₁)) (j : Fin (m k₂)) :
    confluentJordanForm α m (finSigmaFinEquiv ⟨k₁, i⟩) (finSigmaFinEquiv ⟨k₂, j⟩) = 0 := by
  rw [confluentJordanForm_apply_finSigmaFinEquiv]
  split_ifs with h
  · exact absurd h hk
  · rfl

private theorem hasseDeriv_nodePoly_eval_eq_zero {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (k : Fin s) (j : Fin (m k)) :
    (Polynomial.hasseDeriv j.val (nodePoly α m)).eval (α k) = 0 := by
  rw [← Polynomial.taylor_coeff]
  have hdvd : X ^ m k ∣ Polynomial.taylor (α k) (nodePoly α m) := by
    have hpow := map_dvd (Polynomial.taylorAlgHom (α k)) (pow_X_sub_C_dvd_nodePoly α m k)
    simpa [Polynomial.taylor_X] using hpow
  exact Polynomial.X_pow_dvd_iff.mp hdvd j.val j.isLt

private theorem hasseDeriv_eval_eq_sum_choose {F : Type*} [CommRing F]
    {N : ℕ} {P : F[X]} (hP : P.Monic) (hdeg : P.natDegree = N) (a : F) (l : ℕ) :
    (Polynomial.hasseDeriv l P).eval a =
      (∑ r : Fin N, P.coeff r.val * ((r.val.choose l : F) * a ^ (r.val - l))) +
        (N.choose l : F) * a ^ (N - l) := by
  have hsum : P = ∑ r ∈ Finset.range (N + 1), C (P.coeff r) * X ^ r := by
    have h := P.as_sum_range_C_mul_X_pow
    rwa [hdeg] at h
  have hhd : Polynomial.hasseDeriv l P =
      ∑ r ∈ Finset.range (N + 1),
        C (P.coeff r) * Polynomial.hasseDeriv l (X ^ r) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]
  rw [hhd]
  have heval_sum :
      (∑ r ∈ Finset.range (N + 1), C (P.coeff r) * Polynomial.hasseDeriv l (X ^ r)).eval a =
        ∑ r ∈ Finset.range (N + 1), P.coeff r * (Polynomial.hasseDeriv l (X ^ r)).eval a := by
    change (Polynomial.evalRingHom a)
      (∑ r ∈ Finset.range (N + 1), C (P.coeff r) * Polynomial.hasseDeriv l (X ^ r)) = _
    rw [map_sum (Polynomial.evalRingHom a)]
    refine Finset.sum_congr rfl fun r _ ↦ by simp
  rw [heval_sum, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have hmono : ∀ r : ℕ, (Polynomial.hasseDeriv l (X ^ r : F[X])).eval a =
      (r.choose l : F) * a ^ (r - l) := fun r ↦ by
    have hXr : (X ^ r : F[X]) = Polynomial.monomial r 1 := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, C_1, one_mul]
    rw [hXr, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, mul_one]
  simp_rw [hmono]
  have hcN : P.coeff N = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]; exact hP.leadingCoeff
  rw [hcN, one_mul]

private theorem confluentVandermonde_mul_confluentJordanForm_apply {F : Type*} [CommRing F]
    {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ) (i : Fin (∑ q : Fin s, m q))
    (k : Fin s) (j : Fin (m k)) :
    (confluentVandermonde α m * confluentJordanForm α m) i (finSigmaFinEquiv ⟨k, j⟩) =
      ((i.val + 1).choose j.val : F) * (α k) ^ (i.val + 1 - j.val) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp only [confluentVandermonde_apply_finSigmaFinEquiv_eq_choose_mul_pow,
      confluentJordanForm_apply_finSigmaFinEquiv_same]
    by_cases hj0 : j.val = 0
    · rw [Finset.sum_eq_single j]
      · simp [hj0, Matrix.upperBidiag_apply_self, pow_succ]
      · intro l _ hlj
        have hne : l.val + 1 ≠ j.val := by omega
        rw [Matrix.upperBidiag_apply_of_ne _ hlj hne, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      let jPred : Fin (m k) := ⟨j.val - 1, by omega⟩
      have hpred_ne : jPred ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp [jPred] at this; omega
      have hsplit :
          (∑ l : Fin (m k),
              (i.val.choose l.val : F) * (α k) ^ (i.val - l.val) *
                Matrix.upperBidiag (fun _ : Fin (m k) ↦ α k) l j) =
            (i.val.choose jPred.val : F) * (α k) ^ (i.val - jPred.val) * 1 +
              (i.val.choose j.val : F) * (α k) ^ (i.val - j.val) * α k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jPred),
          Finset.sum_eq_single j]
        · rw [Matrix.upperBidiag_apply_of_val_succ_eq _ (by dsimp [jPred]; omega),
            Matrix.upperBidiag_apply_self]
        · intro l hl hlj
          have hne : l ≠ jPred := (Finset.mem_erase.mp hl).1
          have hsucc : l.val + 1 ≠ j.val := by
            intro h; apply hne; ext; dsimp [jPred]; omega
          rw [Matrix.upperBidiag_apply_of_ne _ hlj hsucc, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hpred_ne.symm, Finset.mem_univ j⟩) hmem
      rw [hsplit]
      have hj_eq : j.val = jPred.val + 1 := by dsimp [jPred]; omega
      rw [hj_eq, Nat.choose_succ_succ', Nat.cast_add]
      rcases lt_trichotomy i.val jPred.val with hlt | heq | hgt
      · have h1 : i.val.choose jPred.val = 0 := Nat.choose_eq_zero_of_lt hlt
        have h2 : i.val.choose (jPred.val + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]
      · have h2 : i.val.choose (i.val + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
        rw [← heq, Nat.choose_self, h2]
        simp
      · have hpow1 : i.val - jPred.val = i.val + 1 - (jPred.val + 1) := by omega
        have hpow2 : (α k) ^ (i.val - (jPred.val + 1)) * α k =
            (α k) ^ (i.val + 1 - (jPred.val + 1)) := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow1, mul_one, mul_assoc _ _ (α k), hpow2, ← add_mul]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [confluentJordanForm_apply_finSigmaFinEquiv_of_ne α m hk', mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Over any commutative ring `F`, the companion matrix of `nodePoly α m` intertwines
`confluentVandermonde α m` with `confluentJordanForm α m`:
$C_P \, V_G(P) = V_G(P) \, J$. -/
theorem monicCompanion_nodePoly_mul_confluentVandermonde {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) :
    monicCompanion (∑ k : Fin s, m k) (nodePoly α m) * confluentVandermonde α m =
      confluentVandermonde α m * confluentJordanForm α m := by
  rcases subsingleton_or_nontrivial F with hsub | hnontriv
  · exact Subsingleton.elim _ _
  ext i c
  obtain ⟨⟨k, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  rw [confluentVandermonde_mul_confluentJordanForm_apply]
  by_cases hi : i.val + 1 < ∑ q : Fin s, m q
  · let iSucc : Fin (∑ q : Fin s, m q) := ⟨i.val + 1, hi⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single iSucc]
    · rw [monicCompanion_apply_of_val_succ_eq _ (rfl : i.val + 1 = iSucc.val), one_mul,
        confluentVandermonde_apply_finSigmaFinEquiv_eq_choose_mul_pow]
    · intro r _ hr
      have hrne : i.val + 1 ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
      rw [monicCompanion_apply_of_val_succ_lt _ hi hrne, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hi_last : i.val + 1 = ∑ q : Fin s, m q := by have := i.isLt; omega
    rw [Matrix.mul_apply]
    have hrow : ∀ r : Fin (∑ q : Fin s, m q),
        monicCompanion (∑ q : Fin s, m q) (nodePoly α m) i r =
          -(nodePoly α m).coeff r.val := fun r ↦ by
      rw [monicCompanion_apply]
      have hne : i.val + 1 ≠ r.val := by have := r.isLt; omega
      split_ifs with h1
      · exact absurd h1 hne
      · rfl
    simp_rw [hrow, confluentVandermonde_apply_finSigmaFinEquiv_eq_choose_mul_pow, neg_mul,
      Finset.sum_neg_distrib]
    have hhd := hasseDeriv_eval_eq_sum_choose (monic_nodePoly α m) (natDegree_nodePoly α m)
      (α k) j.val
    rw [hasseDeriv_nodePoly_eval_eq_zero α m k j] at hhd
    have hneg : -(∑ r : Fin (∑ q : Fin s, m q), (nodePoly α m).coeff r.val *
        ((r.val.choose j.val : F) * (α k) ^ (r.val - j.val))) =
        ((∑ q : Fin s, m q).choose j.val : F) * (α k) ^ ((∑ q : Fin s, m q) - j.val) :=
      neg_eq_iff_add_eq_zero.mpr hhd.symm
    rw [hneg, hi_last]

/-- Jordan canonical form conjugation identity $C_P = V_G(P) \, J \, V_G^{-1}(P)$ for the
companion matrix of `nodePoly α m` over a field of characteristic zero with distinct nodes
$\alpha$ and positive multiplicities $m$. -/
theorem monicCompanion_nodePoly_eq_conj_confluentJordanForm {F : Type*} [Field F] [CharZero F]
    {s : ℕ} {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j) :
    monicCompanion (∑ k : Fin s, m k) (nodePoly α m) =
      confluentVandermonde α m * confluentJordanForm α m * (confluentVandermonde α m)⁻¹ := by
  rw [confluentVandermonde_inv hα hm, ← monicCompanion_nodePoly_mul_confluentVandermonde,
    Matrix.mul_assoc, confluentVandermonde_mul_inv hα hm, Matrix.mul_one]

/-- Over a nontrivial commutative ring, the characteristic polynomial of
`monicCompanion (∑ k, m k) (nodePoly α m)` equals `nodePoly α m`. -/
theorem charpoly_monicCompanion_nodePoly {F : Type*} [CommRing F] [Nontrivial F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) :
    (monicCompanion (∑ k : Fin s, m k) (nodePoly α m)).charpoly = nodePoly α m :=
  charpoly_monicCompanion (monic_nodePoly α m) (natDegree_nodePoly α m)

end CompanionAndJordanForm

/-! ### 5. Generalized $\mathbf{r}_s$-confluent Vandermonde matrices and their inverses -/

section RConfluentVandermonde

/-- The $n \times m$ generalized $\mathbf{r}$-confluent Vandermonde block $V_G^r((X - \alpha)^m)$
with entry $\binom{i}{j} \alpha^{r_j + i - j}$ for $j \le i$ and $0$ otherwise. -/
def rConfluentNodeBlock {F : Type*} [CommRing F] (n m : ℕ) (α : F) (r : Fin m → ℕ) :
    Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦
    if j.val ≤ i.val then (i.val.choose j.val : F) * α ^ (r j + i.val - j.val) else 0

/-- Definitional unfolding of `rConfluentNodeBlock`. -/
theorem rConfluentNodeBlock_def {F : Type*} [CommRing F] (n m : ℕ) (α : F) (r : Fin m → ℕ) :
    rConfluentNodeBlock n m α r = Matrix.of fun i j ↦
      if j.val ≤ i.val then (i.val.choose j.val : F) * α ^ (r j + i.val - j.val) else 0 := by rfl

@[simp, grind =]
theorem rConfluentNodeBlock_apply {F : Type*} [CommRing F] (n m : ℕ) (α : F) (r : Fin m → ℕ)
    (i : Fin n) (j : Fin m) :
    rConfluentNodeBlock n m α r i j =
      if j.val ≤ i.val then (i.val.choose j.val : F) * α ^ (r j + i.val - j.val) else 0 := by rfl

/-- Column-scaling factorization
$V_G^r((X - \alpha)^m) =
  V_G((X - \alpha)^m) \, \mathrm{diag}(\alpha^{r_0}, \ldots, \alpha^{r_{m-1}})$. -/
theorem rConfluentNodeBlock_eq_mul_diagonal {F : Type*} [CommRing F] (n m : ℕ) (α : F)
    (r : Fin m → ℕ) :
    rConfluentNodeBlock n m α r =
      confluentNodeBlock n m α * Matrix.diagonal (fun j ↦ α ^ r j) := by
  ext i j
  rw [rConfluentNodeBlock_apply, Matrix.mul_diagonal, confluentNodeBlock_apply]
  split_ifs with h
  · rw [mul_assoc, ← pow_add, show i.val - j.val + r j = r j + i.val - j.val by omega]
  · rw [zero_mul]

/-- The block $\mathbf{r}_s$-confluent Vandermonde matrix
$V_G^{\mathbf{r}_s}(P) =
  (V_G^{r_1}((X - \alpha_1)^{m_1}) \mid \cdots \mid V_G^{r_s}((X - \alpha_s)^{m_s}))$. -/
def rConfluentVandermonde {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ)
    (r : (k : Fin s) → Fin (m k) → ℕ) :
    Matrix (Fin (∑ k : Fin s, m k)) (Fin (∑ k : Fin s, m k)) F :=
  Matrix.of fun i c ↦
    rConfluentNodeBlock (∑ k : Fin s, m k) (m (finSigmaFinEquiv.symm c).1)
      (α (finSigmaFinEquiv.symm c).1) (r (finSigmaFinEquiv.symm c).1)
      i (finSigmaFinEquiv.symm c).2

/-- Definitional unfolding of `rConfluentVandermonde`. -/
theorem rConfluentVandermonde_def {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ) :
    rConfluentVandermonde α m r = Matrix.of fun i c ↦
      rConfluentNodeBlock (∑ k : Fin s, m k) (m (finSigmaFinEquiv.symm c).1)
        (α (finSigmaFinEquiv.symm c).1) (r (finSigmaFinEquiv.symm c).1)
        i (finSigmaFinEquiv.symm c).2 := by rfl

/-- Entry formula for `rConfluentVandermonde`. -/
theorem rConfluentVandermonde_apply {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ) (i c : Fin (∑ k : Fin s, m k)) :
    rConfluentVandermonde α m r i c =
      rConfluentNodeBlock (∑ k : Fin s, m k) (m (finSigmaFinEquiv.symm c).1)
        (α (finSigmaFinEquiv.symm c).1) (r (finSigmaFinEquiv.symm c).1)
        i (finSigmaFinEquiv.symm c).2 := by rfl

@[simp, grind =]
theorem rConfluentVandermonde_apply_finSigmaFinEquiv {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ)
    (i : Fin (∑ q : Fin s, m q)) (k : Fin s) (j : Fin (m k)) :
    rConfluentVandermonde α m r i (finSigmaFinEquiv ⟨k, j⟩) =
      rConfluentNodeBlock (∑ q : Fin s, m q) (m k) (α k) (r k) i j := by
  rw [rConfluentVandermonde_apply, Equiv.symm_apply_apply]

/-- Column-diagonal factorization $V_G^{\mathbf{r}_s}(P) = V_G(P) \, D_{\alpha, \mathbf{r}_s}$. -/
theorem rConfluentVandermonde_eq_mul_diagonal {F : Type*} [CommRing F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ) :
    rConfluentVandermonde α m r =
      confluentVandermonde α m *
        Matrix.diagonal (fun p ↦
          (α (finSigmaFinEquiv.symm p).1) ^
            (r (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)) := by
  ext i c
  obtain ⟨⟨k, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  rw [rConfluentVandermonde_apply_finSigmaFinEquiv, Matrix.mul_diagonal,
    confluentVandermonde_apply_finSigmaFinEquiv, Equiv.symm_apply_apply,
    rConfluentNodeBlock_eq_mul_diagonal, Matrix.mul_diagonal]

/-- Explicit inverse matrix $D_{\alpha, \mathbf{r}_s}^{-1} \, V_G^{-1}(P)$ for the
$\mathbf{r}_s$-confluent Vandermonde matrix `rConfluentVandermonde α m r`. -/
noncomputable def rConfluentVandermondeInv {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ) :
    Matrix (Fin (∑ k : Fin s, m k)) (Fin (∑ k : Fin s, m k)) F :=
  Matrix.diagonal (fun p ↦
      ((α (finSigmaFinEquiv.symm p).1) ^
        (r (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2))⁻¹) *
    confluentVandermondeInv α m

/-- Definitional unfolding of `rConfluentVandermondeInv`. -/
theorem rConfluentVandermondeInv_def {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ) :
    rConfluentVandermondeInv α m r =
      Matrix.diagonal (fun p ↦
          ((α (finSigmaFinEquiv.symm p).1) ^
            (r (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2))⁻¹) *
        confluentVandermondeInv α m := by rfl

/-- Entry formula for `rConfluentVandermondeInv`. -/
theorem rConfluentVandermondeInv_apply {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ) (p j : Fin (∑ k : Fin s, m k)) :
    rConfluentVandermondeInv α m r p j =
      ((α (finSigmaFinEquiv.symm p).1) ^
        (r (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2))⁻¹ *
        confluentInvBlock α m (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 j := by
  rw [rConfluentVandermondeInv_def, Matrix.diagonal_mul, confluentVandermondeInv_apply]

@[simp, grind =]
theorem rConfluentVandermondeInv_apply_finSigmaFinEquiv {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ)
    (k : Fin s) (i : Fin (m k)) (j : Fin (∑ q : Fin s, m q)) :
    rConfluentVandermondeInv α m r (finSigmaFinEquiv ⟨k, i⟩) j =
      ((α k) ^ (r k i))⁻¹ * confluentInvBlock α m k i j := by
  rw [rConfluentVandermondeInv_apply, Equiv.symm_apply_apply]

private theorem rDiag_mul_inv {F : Type*} [Field F] {s : ℕ} {α : Fin s → F}
    (hα0 : ∀ k, α k ≠ 0) (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ) :
    Matrix.diagonal (fun p ↦
        (α (finSigmaFinEquiv.symm p).1) ^
          (r (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)) *
      Matrix.diagonal (fun p ↦
        ((α (finSigmaFinEquiv.symm p).1) ^
          (r (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2))⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext p
  exact mul_inv_cancel₀ (pow_ne_zero _ (hα0 _))

private theorem rDiag_inv_mul {F : Type*} [Field F] {s : ℕ} {α : Fin s → F}
    (hα0 : ∀ k, α k ≠ 0) (m : Fin s → ℕ) (r : (k : Fin s) → Fin (m k) → ℕ) :
    Matrix.diagonal (fun p ↦
        ((α (finSigmaFinEquiv.symm p).1) ^
          (r (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2))⁻¹) *
      Matrix.diagonal (fun p ↦
        (α (finSigmaFinEquiv.symm p).1) ^
          (r (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext p
  exact inv_mul_cancel₀ (pow_ne_zero _ (hα0 _))

/-- Right-inverse identity for `rConfluentVandermonde α m r` over a field of characteristic zero
with nonzero distinct nodes $\alpha$ and positive multiplicities $m$. -/
theorem rConfluentVandermonde_mul_inv {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (hα0 : ∀ k, α k ≠ 0)
    {m : Fin s → ℕ} (hm : ∀ k, 0 < m k) (r : (k : Fin s) → Fin (m k) → ℕ) :
    rConfluentVandermonde α m r * rConfluentVandermondeInv α m r = 1 := by
  rw [rConfluentVandermonde_eq_mul_diagonal, rConfluentVandermondeInv_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), rDiag_mul_inv hα0 m r, Matrix.one_mul,
    confluentVandermonde_mul_inv hα hm]

/-- Left-inverse identity for `rConfluentVandermonde α m r` over a field of characteristic zero
with nonzero distinct nodes $\alpha$ and positive multiplicities $m$. -/
theorem rConfluentVandermondeInv_mul {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (hα0 : ∀ k, α k ≠ 0)
    {m : Fin s → ℕ} (hm : ∀ k, 0 < m k) (r : (k : Fin s) → Fin (m k) → ℕ) :
    rConfluentVandermondeInv α m r * rConfluentVandermonde α m r = 1 := by
  rw [rConfluentVandermonde_eq_mul_diagonal, rConfluentVandermondeInv_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (confluentVandermondeInv α m), confluentVandermondeInv_mul hα hm,
    Matrix.one_mul, rDiag_inv_mul hα0 m r]

/-- The $\mathbf{r}_s$-confluent Vandermonde matrix `rConfluentVandermonde α m r` is a unit when
$\alpha$ is injective and nonzero and all $m_k > 0$. -/
theorem isUnit_rConfluentVandermonde {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (hα0 : ∀ k, α k ≠ 0)
    {m : Fin s → ℕ} (hm : ∀ k, 0 < m k) (r : (k : Fin s) → Fin (m k) → ℕ) :
    IsUnit (rConfluentVandermonde α m r) :=
  ⟨⟨rConfluentVandermonde α m r, rConfluentVandermondeInv α m r,
    rConfluentVandermonde_mul_inv hα hα0 hm r, rConfluentVandermondeInv_mul hα hα0 hm r⟩, rfl⟩

/-- The determinant of `rConfluentVandermonde α m r` is nonzero when $\alpha$ is injective and
nonzero and all $m_k > 0$. -/
theorem det_rConfluentVandermonde_ne_zero {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (hα0 : ∀ k, α k ≠ 0)
    {m : Fin s → ℕ} (hm : ∀ k, 0 < m k) (r : (k : Fin s) → Fin (m k) → ℕ) :
    (rConfluentVandermonde α m r).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (rConfluentVandermondeInv_mul hα hα0 hm r)

/-- Explicit matrix inversion formula $(V_G^{\mathbf{r}_s}(P))^{-1} = D_{\alpha,
\mathbf{r}_s}^{-1} V_G^{-1}(P)$ over a field of characteristic zero with nonzero distinct nodes
$\alpha$ and positive multiplicities $m$. -/
theorem rConfluentVandermonde_inv {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (hα0 : ∀ k, α k ≠ 0)
    {m : Fin s → ℕ} (hm : ∀ k, 0 < m k) (r : (k : Fin s) → Fin (m k) → ℕ) :
    (rConfluentVandermonde α m r)⁻¹ = rConfluentVandermondeInv α m r :=
  Matrix.inv_eq_right_inv (rConfluentVandermonde_mul_inv hα hα0 hm r)

/-- Setting all shift exponents to zero reduces `rConfluentVandermonde` to
`confluentVandermonde`. -/
theorem rConfluentVandermonde_zero {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) :
    rConfluentVandermonde α m 0 = confluentVandermonde α m := by
  rw [rConfluentVandermonde_eq_mul_diagonal]
  simp

/-- Setting all shift exponents to zero reduces `rConfluentVandermondeInv` to
`confluentVandermondeInv`. -/
theorem rConfluentVandermondeInv_zero {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) :
    rConfluentVandermondeInv α m 0 = confluentVandermondeInv α m := by
  rw [rConfluentVandermondeInv_def]
  simp

end RConfluentVandermonde

end Papers.arxiv_2010_03862
