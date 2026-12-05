module

public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Papers.arxiv_2012_12705.Circulant
public import Papers.arxiv_2012_12705.HelmGraph

import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Special Laplacian Matrix of Even Helm Graphs

Construction and spectral-combinatorial properties of the special Laplacian matrix $\mathcal{L}$
associated with helm graphs $H_n$ obtained from wheel graphs $W_n$ on an even number of vertices
$n \ge 4$, following Goel (2021), *"On distance matrices of helm graphs obtained from wheel graphs
with an even number of vertices"* (`main.tex`).

We define both the block-indexed special Laplacian `SimpleGraph.helmSpecialLaplacianBlock` on
`(Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)` and its `Fin (2 * n - 1)`-reindexed counterpart
`SimpleGraph.helmSpecialLaplacian`, together with the rank-one perturbation vector
`SimpleGraph.helmVecU`, verify the explicit $7 \times 7$ and $11 \times 11$ matrices for $H_4$ and
$H_6$, establish the block completion-of-squares quadratic-form identity, and deduce positive
semidefiniteness, the exact one-dimensional kernel $\mathrm{span}\{\mathbf{1}\}$, zero row and
column sums, rank $2n - 2$, and the uniform cofactor/adjugate formula $2^{n - 3}$.

## Main declarations

* **Special Laplacian matrix and vector `u` (`SimpleGraph`)**:
  `SimpleGraph.helmSpecialLaplacianBlock`, `SimpleGraph.helmSpecialLaplacianBlock_def`,
  `SimpleGraph.helmSpecialLaplacianBlock_eq_wheelRimLaplacian`,
  `SimpleGraph.helmSpecialLaplacian`, `SimpleGraph.helmSpecialLaplacian_def`,
  `SimpleGraph.helmSpecialLaplacian_eq_reindex`, `SimpleGraph.reindex_symm_helmSpecialLaplacian`,
  `SimpleGraph.isSymm_helmSpecialLaplacianBlock`,
  `SimpleGraph.isHermitian_helmSpecialLaplacianBlock`,
  `SimpleGraph.isSymm_helmSpecialLaplacian`, `SimpleGraph.isHermitian_helmSpecialLaplacian`,
  `SimpleGraph.helmVecUBlock`, `SimpleGraph.helmVecUBlock_def`,
  `SimpleGraph.helmVecUBlock_inl_inl`, `SimpleGraph.helmVecUBlock_inl_inr`,
  `SimpleGraph.helmVecUBlock_inr`, `SimpleGraph.helmVecU`, `SimpleGraph.helmVecU_def`,
  `SimpleGraph.helmVecU_apply`, `SimpleGraph.helmVecU_comp_helmBlockEquiv`,
  `SimpleGraph.helmVecUBlock_comp_helmBlockEquiv_symm`,
  `SimpleGraph.one_dotProduct_helmVecUBlock`, `SimpleGraph.one_dotProduct_helmVecU`,
  `SimpleGraph.helmVecU_dotProduct_one`.
* **Explicit small special Laplacians (`SimpleGraph`)**:
  `SimpleGraph.helmFourExplicitTwoLap`, `SimpleGraph.helmFourExplicitTwoLap_def`,
  `SimpleGraph.helmSpecialLaplacian_four`, `SimpleGraph.helmSixExplicitTwoLap`,
  `SimpleGraph.helmSixExplicitTwoLap_def`, `SimpleGraph.helmSpecialLaplacian_six`.
* **Quadratic form, positive semidefiniteness, kernel, row/column sums, and rank (`SimpleGraph`)**:
  `SimpleGraph.dotProduct_helmSpecialLaplacianBlock_mulVec`,
  `SimpleGraph.posSemidef_helmSpecialLaplacianBlock`,
  `SimpleGraph.posSemidef_helmSpecialLaplacian`,
  `SimpleGraph.helmSpecialLaplacianBlock_mulVec_eq_zero_iff`,
  `SimpleGraph.helmSpecialLaplacian_mulVec_eq_zero_iff`,
  `SimpleGraph.helmSpecialLaplacianBlock_mulVec_one`,
  `SimpleGraph.helmSpecialLaplacian_mulVec_one`,
  `SimpleGraph.one_vecMul_helmSpecialLaplacian`,
  `SimpleGraph.sum_row_helmSpecialLaplacian`, `SimpleGraph.sum_col_helmSpecialLaplacian`,
  `SimpleGraph.ker_mulVecLin_helmSpecialLaplacian`, `SimpleGraph.rank_helmSpecialLaplacian`,
  `SimpleGraph.det_helmSpecialLaplacian`.
* **Uniform cofactor and adjugate formulas (`SimpleGraph`)**:
  `SimpleGraph.adjugate_helmSpecialLaplacianBlock_hub`,
  `SimpleGraph.cofactor_helmSpecialLaplacianBlock_hub`,
  `SimpleGraph.adjugate_helmSpecialLaplacianBlock`,
  `SimpleGraph.cofactor_helmSpecialLaplacianBlock`,
  `SimpleGraph.adjugate_helmSpecialLaplacian`, `SimpleGraph.cofactor_helmSpecialLaplacian`.

## Source correspondence

Anchored to `main.tex`:

* Section 2.1 and Eq. `(2)` (lines 217--240):
  `helmSpecialLaplacianBlock`, `helmSpecialLaplacianBlock_eq_wheelRimLaplacian`,
  `helmSpecialLaplacian`, `isSymm_helmSpecialLaplacianBlock`, `isSymm_helmSpecialLaplacian`,
  `isHermitian_helmSpecialLaplacian`.
* Section 3.2 (`H_4` and `H_6` explicit special Laplacians, lines 537--596, and vector `u` in
  Theorem 3, line 709, with `\mathbf{1}_m' u = 1`, line 770):
  `helmVecUBlock`, `helmVecU`, `helmVecU_comp_helmBlockEquiv`, `one_dotProduct_helmVecU`,
  `helmFourExplicitTwoLap`, `helmSpecialLaplacian_four`, `helmSixExplicitTwoLap`,
  `helmSpecialLaplacian_six`.
* Section 3.3, Theorem 4 (row and column sums zero and $\mathrm{rank}(\mathcal{L}) = m - 1$,
  lines 761--781): `helmSpecialLaplacian_mulVec_one`, `one_vecMul_helmSpecialLaplacian`,
  `sum_row_helmSpecialLaplacian`, `sum_col_helmSpecialLaplacian`,
  `ker_mulVecLin_helmSpecialLaplacian`, `rank_helmSpecialLaplacian`, `det_helmSpecialLaplacian`.
* Section 3.3, Theorem 5 ($\mathcal{L}$ is positive semidefinite, lines 783--797):
  `dotProduct_helmSpecialLaplacianBlock_mulVec`, `posSemidef_helmSpecialLaplacianBlock`,
  `posSemidef_helmSpecialLaplacian`, `helmSpecialLaplacianBlock_mulVec_eq_zero_iff`,
  `helmSpecialLaplacian_mulVec_eq_zero_iff`.
* Section 3.3, Theorem 6 (all cofactors of $\mathcal{L}$ equal $2^{n - 3}$, lines 799--825):
  `adjugate_helmSpecialLaplacianBlock_hub`, `cofactor_helmSpecialLaplacianBlock_hub`,
  `adjugate_helmSpecialLaplacianBlock`, `cofactor_helmSpecialLaplacianBlock`,
  `adjugate_helmSpecialLaplacian`, `cofactor_helmSpecialLaplacian`.

## Formalization notes

* In `main.tex` line 614 (`H_6` example), the displayed tuple for `u` has a missing comma
  `(-1,-1,-1-1,-1,-1,2,2,2,2,2)'` instead of `(-1,-1,-1,-1,-1,-1,2,2,2,2,2)'`; `helmVecU 6`
  produces the intended 11-entry vector.
* In the proof of Theorem 5 (`main.tex` lines 788--789), the projection onto
  $\{\mathbf{1}_m\}^\perp$ is written $I_m - J_m / n$ instead of $I_m - J_m / m$; our proof of
  `posSemidef_helmSpecialLaplacian` establishes positive semidefiniteness directly via the exact
  block quadratic-form completion of squares without Moore--Penrose pseudoinverses.
-/

@[expose] public section

open SimpleGraph
open scoped Matrix

namespace Papers.«arxiv_2012_12705»

/-! ### 1. Block and `Fin`-Indexed Special Laplacian Matrices and Vector `u` -/

section Definitions

/-- Block-indexed special Laplacian matrix on `(Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)` for the helm
graph $H_n$, combining the scaled `(hub ⊕ rim) ⊕ pendant` base matrix with the alternating chord
circulant sum on the `(n - 1) × (n - 1)` rim block. -/
noncomputable def helmSpecialLaplacianBlock (n : ℕ) :
    Matrix ((Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)) ((Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)) ℝ :=
  (1 / 2 : ℝ) • Matrix.fromBlocks
    (Matrix.fromBlocks (((n : ℝ) - 1) • (1 : Matrix Unit Unit ℝ))
      (-(Matrix.of fun _ _ ↦ (1 : ℝ))) (-(Matrix.of fun _ _ ↦ (1 : ℝ)))
      (((n : ℝ) + 1) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)))
    (Matrix.of (Sum.elim 0 fun i ↦ ((-2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) i))
    (Matrix.of fun i ↦ Sum.elim 0 (((-2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) i))
    ((2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) +
  ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
    ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) •
      Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 (helmChordCirculant (n - 1) k)) 0 0 0

/-- Definitional unfolding of `SimpleGraph.helmSpecialLaplacianBlock`. -/
theorem helmSpecialLaplacianBlock_def (n : ℕ) :
    helmSpecialLaplacianBlock n =
      (1 / 2 : ℝ) • Matrix.fromBlocks
        (Matrix.fromBlocks (((n : ℝ) - 1) • (1 : Matrix Unit Unit ℝ))
          (-(Matrix.of fun _ _ ↦ (1 : ℝ))) (-(Matrix.of fun _ _ ↦ (1 : ℝ)))
          (((n : ℝ) + 1) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)))
        (Matrix.of (Sum.elim 0 fun i ↦ ((-2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) i))
        (Matrix.of fun i ↦ Sum.elim 0 (((-2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) i))
        ((2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) +
      ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
        ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) •
          Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 (helmChordCirculant (n - 1) k)) 0 0 0 := rfl

/-- Simplified block decomposition of `SimpleGraph.helmSpecialLaplacianBlock n` expressing its
`(rim, rim)` block as `wheelRimLaplacian n + 1`. -/
theorem helmSpecialLaplacianBlock_eq_wheelRimLaplacian (n : ℕ) :
    helmSpecialLaplacianBlock n = Matrix.fromBlocks
      (Matrix.fromBlocks ((((n : ℝ) - 1) / 2) • (1 : Matrix Unit Unit ℝ))
        (-(1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1)
        (-(1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1)
        (wheelRimLaplacian n + 1))
      (Matrix.of (Sum.elim 0 fun i ↦ (-1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) i))
      (Matrix.of fun i ↦ Sum.elim 0 ((-1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) i))
      1 := by
  rw [helmSpecialLaplacianBlock_def, wheelRimLaplacian_def]
  ext x y
  rcases x with (⟨⟨⟩⟩ | i) | i <;> rcases y with (⟨⟨⟩⟩ | j) | j
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.sum_apply,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    ring
  · simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.sum_apply, smul_eq_mul]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
      Sum.elim_inr, Matrix.sum_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp [Matrix.sum_apply]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
      Sum.elim_inr, Matrix.sum_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.sum_apply,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Special Laplacian matrix on `Fin (2 * n - 1)` for the helm graph $H_n$, obtained for `1 ≤ n` by
reindexing `SimpleGraph.helmSpecialLaplacianBlock n` along `SimpleGraph.helmBlockEquiv` (and `0` at
`n = 0`). -/
noncomputable def helmSpecialLaplacian (n : ℕ) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℝ :=
  if h : 1 ≤ n then (helmSpecialLaplacianBlock n).reindex (helmBlockEquiv h) (helmBlockEquiv h)
  else 0

/-- Definitional unfolding of `SimpleGraph.helmSpecialLaplacian`. -/
theorem helmSpecialLaplacian_def (n : ℕ) :
    helmSpecialLaplacian n =
      if h : 1 ≤ n then (helmSpecialLaplacianBlock n).reindex (helmBlockEquiv h) (helmBlockEquiv h)
      else 0 := rfl

/-- For `1 ≤ n`, `SimpleGraph.helmSpecialLaplacian n` equals `helmSpecialLaplacianBlock n` reindexed
along `helmBlockEquiv hn`. -/
theorem helmSpecialLaplacian_eq_reindex {n : ℕ} (hn : 1 ≤ n) :
    helmSpecialLaplacian n =
      (helmSpecialLaplacianBlock n).reindex (helmBlockEquiv hn) (helmBlockEquiv hn) := by
  simp [helmSpecialLaplacian_def, hn]

/-- Reindexing `SimpleGraph.helmSpecialLaplacian n` back along `(helmBlockEquiv hn).symm` recovers
`helmSpecialLaplacianBlock n` for `1 ≤ n`. -/
theorem reindex_symm_helmSpecialLaplacian {n : ℕ} (hn : 1 ≤ n) :
    (helmSpecialLaplacian n).reindex (helmBlockEquiv hn).symm (helmBlockEquiv hn).symm =
      helmSpecialLaplacianBlock n := by
  rw [helmSpecialLaplacian_eq_reindex hn]
  ext x y
  simp

/-- The block special Laplacian `SimpleGraph.helmSpecialLaplacianBlock n` is symmetric for every
`n : ℕ`. -/
theorem isSymm_helmSpecialLaplacianBlock (n : ℕ) : (helmSpecialLaplacianBlock n).IsSymm := by
  rw [helmSpecialLaplacianBlock_eq_wheelRimLaplacian]
  ext x y
  rcases x with (⟨⟨⟩⟩ | i) | i <;> rcases y with (⟨⟨⟩⟩ | j) | j
  · rfl
  · simp
  · simp
  · simp
  · simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, (isSymm_wheelRimLaplacian n).apply i j, Matrix.one_apply, eq_comm]
  · simp [Matrix.one_apply, eq_comm]
  · simp
  · simp [Matrix.one_apply, eq_comm]
  · simp [Matrix.one_apply, eq_comm]

/-- The block special Laplacian `SimpleGraph.helmSpecialLaplacianBlock n` is Hermitian for every
`n : ℕ`. -/
theorem isHermitian_helmSpecialLaplacianBlock (n : ℕ) :
    (helmSpecialLaplacianBlock n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_helmSpecialLaplacianBlock n

/-- The special Laplacian `SimpleGraph.helmSpecialLaplacian n` is symmetric for every `n : ℕ`. -/
theorem isSymm_helmSpecialLaplacian (n : ℕ) : (helmSpecialLaplacian n).IsSymm := by
  rw [helmSpecialLaplacian_def]
  split_ifs with hn
  · exact (isSymm_helmSpecialLaplacianBlock n).submatrix _
  · exact Matrix.isSymm_zero

/-- The special Laplacian `SimpleGraph.helmSpecialLaplacian n` is Hermitian for every `n : ℕ`. -/
theorem isHermitian_helmSpecialLaplacian (n : ℕ) : (helmSpecialLaplacian n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_helmSpecialLaplacian n

/-- Block-indexed perturbation vector on `(Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)`, equal to
`(5 - n) / 4` on the hub, `-1 / 4` on rim vertices, and `1 / 2` on pendant vertices. -/
noncomputable def helmVecUBlock (n : ℕ) : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ (5 - (n : ℝ)) / 4) (fun _ ↦ -1 / 4)) (fun _ ↦ 1 / 2)

/-- Definitional unfolding of `SimpleGraph.helmVecUBlock`. -/
theorem helmVecUBlock_def (n : ℕ) :
    helmVecUBlock n =
      Sum.elim (Sum.elim (fun _ ↦ (5 - (n : ℝ)) / 4) (fun _ ↦ -1 / 4)) (fun _ ↦ 1 / 2) := rfl

/-- Evaluation of `SimpleGraph.helmVecUBlock` at the central hub `Sum.inl (Sum.inl u)`. -/
@[simp, grind =]
theorem helmVecUBlock_inl_inl (n : ℕ) (u : Unit) :
    helmVecUBlock n (Sum.inl (Sum.inl u)) = (5 - (n : ℝ)) / 4 := rfl

/-- Evaluation of `SimpleGraph.helmVecUBlock` at a rim vertex `Sum.inl (Sum.inr i)`. -/
@[simp, grind =]
theorem helmVecUBlock_inl_inr (n : ℕ) (i : Fin (n - 1)) :
    helmVecUBlock n (Sum.inl (Sum.inr i)) = -1 / 4 := rfl

/-- Evaluation of `SimpleGraph.helmVecUBlock` at a pendant vertex `Sum.inr i`. -/
@[simp, grind =]
theorem helmVecUBlock_inr (n : ℕ) (i : Fin (n - 1)) :
    helmVecUBlock n (Sum.inr i) = 1 / 2 := rfl

/-- Perturbation vector `u : Fin (2 * n - 1) → ℝ` with entries `(5 - n) / 4` at `0`, `-1 / 4` for
`0 < i < n`, and `1 / 2` for `n ≤ i`. -/
noncomputable def helmVecU (n : ℕ) : Fin (2 * n - 1) → ℝ :=
  fun i ↦ if i.val = 0 then (5 - (n : ℝ)) / 4 else if i.val < n then -1 / 4 else 1 / 2

/-- Definitional unfolding of `SimpleGraph.helmVecU`. -/
theorem helmVecU_def (n : ℕ) :
    helmVecU n =
      fun i ↦ if i.val = 0 then (5 - (n : ℝ)) / 4 else if i.val < n then -1 / 4 else 1 / 2 := rfl

/-- Coordinate evaluation of `SimpleGraph.helmVecU`. -/
@[simp, grind =]
theorem helmVecU_apply (n : ℕ) (i : Fin (2 * n - 1)) :
    helmVecU n i =
      if i.val = 0 then (5 - (n : ℝ)) / 4 else if i.val < n then -1 / 4 else 1 / 2 := rfl

/-- Pulling back `SimpleGraph.helmVecU n` along `helmBlockEquiv hn` yields
`SimpleGraph.helmVecUBlock n` for `1 ≤ n`. -/
theorem helmVecU_comp_helmBlockEquiv {n : ℕ} (hn : 1 ≤ n) :
    helmVecU n ∘ helmBlockEquiv hn = helmVecUBlock n := by
  ext x
  rcases x with (⟨⟨⟩⟩ | i) | i
  · simp
  · have hlt : i.val + 1 < n := by omega
    simp [hlt]
  · have hn0 : n ≠ 0 := by omega
    have hlt : ¬ n + i.val < n := by omega
    simp [hn0, hlt]

/-- Pulling back `SimpleGraph.helmVecUBlock n` along `(helmBlockEquiv hn).symm` yields
`SimpleGraph.helmVecU n` for `1 ≤ n`. -/
theorem helmVecUBlock_comp_helmBlockEquiv_symm {n : ℕ} (hn : 1 ≤ n) :
    helmVecUBlock n ∘ (helmBlockEquiv hn).symm = helmVecU n := by
  rw [← helmVecU_comp_helmBlockEquiv hn]
  ext i
  simp

/-- The entries of `SimpleGraph.helmVecUBlock n` sum to `1` (`1 ⬝ᵥ helmVecUBlock n = 1`) for
`1 ≤ n`. -/
theorem one_dotProduct_helmVecUBlock {n : ℕ} (hn : 1 ≤ n) :
    (1 : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ) ⬝ᵥ helmVecUBlock n = 1 := by
  simp only [dotProduct, Pi.one_apply, one_mul, Fintype.sum_sum_type, Finset.univ_unique,
    helmVecUBlock_inl_inl, helmVecUBlock_inl_inr, helmVecUBlock_inr, Finset.sum_const,
    Finset.card_singleton, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
  ring

/-- The entries of `SimpleGraph.helmVecU n` sum to `1` (`1 ⬝ᵥ helmVecU n = 1`) for `1 ≤ n`. -/
theorem one_dotProduct_helmVecU {n : ℕ} (hn : 1 ≤ n) :
    (1 : Fin (2 * n - 1) → ℝ) ⬝ᵥ helmVecU n = 1 := by
  have hsum :
      (1 : Fin (2 * n - 1) → ℝ) ⬝ᵥ helmVecU n =
        (1 : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ) ⬝ᵥ (helmVecU n ∘ helmBlockEquiv hn) := by
    simp only [dotProduct, Pi.one_apply, one_mul, Function.comp_apply]
    exact ((helmBlockEquiv hn).sum_comp (helmVecU n)).symm
  rw [hsum, helmVecU_comp_helmBlockEquiv hn, one_dotProduct_helmVecUBlock hn]

/-- Right dot-product identity `helmVecU n ⬝ᵥ 1 = 1` for `1 ≤ n`. -/
theorem helmVecU_dotProduct_one {n : ℕ} (hn : 1 ≤ n) :
    helmVecU n ⬝ᵥ (1 : Fin (2 * n - 1) → ℝ) = 1 := by
  rw [dotProduct_comm, one_dotProduct_helmVecU hn]

end Definitions

/-! ### 2. Explicit Special Laplacian Matrices for $H_4$ and $H_6$ -/

section SmallHelmLaplacians

/-- Explicit `7 × 7` integer matrix `2 • helmSpecialLaplacian 4` for the helm graph $H_4$. -/
def helmFourExplicitTwoLap : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i : Fin 7 ↦ match i with
    | 0 => ![3, -1, -1, -1, 0, 0, 0]
    | 1 => ![-1, 5, -1, -1, -2, 0, 0]
    | 2 => ![-1, -1, 5, -1, 0, -2, 0]
    | 3 => ![-1, -1, -1, 5, 0, 0, -2]
    | 4 => ![0, -2, 0, 0, 2, 0, 0]
    | 5 => ![0, 0, -2, 0, 0, 2, 0]
    | 6 => ![0, 0, 0, -2, 0, 0, 2]

/-- Definitional unfolding of `SimpleGraph.helmFourExplicitTwoLap`. -/
theorem helmFourExplicitTwoLap_def :
    helmFourExplicitTwoLap = Matrix.of fun i : Fin 7 ↦ match i with
      | 0 => ![3, -1, -1, -1, 0, 0, 0]
      | 1 => ![-1, 5, -1, -1, -2, 0, 0]
      | 2 => ![-1, -1, 5, -1, 0, -2, 0]
      | 3 => ![-1, -1, -1, 5, 0, 0, -2]
      | 4 => ![0, -2, 0, 0, 2, 0, 0]
      | 5 => ![0, 0, -2, 0, 0, 2, 0]
      | 6 => ![0, 0, 0, -2, 0, 0, 2] := rfl

/-- Explicit matrix identity `helmSpecialLaplacian 4 = (1 / 2) • helmFourExplicitTwoLap`
over `ℝ`. -/
theorem helmSpecialLaplacian_four :
    helmSpecialLaplacian 4 = (1 / 2 : ℝ) • helmFourExplicitTwoLap.map Int.cast := by
  have hrim : ∀ i j : Fin 3, (wheelRimLaplacian 4 + 1) i j =
      (Matrix.of fun r : Fin 3 ↦ match r with
        | 0 => ![(5 / 2 : ℝ), -1 / 2, -1 / 2]
        | 1 => ![-1 / 2, 5 / 2, -1 / 2]
        | 2 => ![-1 / 2, -1 / 2, 5 / 2]) i j := by
    intro i j
    rw [Matrix.add_apply, wheelRimLaplacian_def]
    have hIcc : Finset.Icc 1 (4 / 2 - 1) = {1} := by decide
    rw [hIcc, Finset.sum_singleton, helmChordCirculant_def, helmChordVec_three_one]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.rowCirculant_apply]
  ext u v
  obtain ⟨x, rfl⟩ := (helmBlockEquiv (by decide : 1 ≤ 4)).surjective u
  obtain ⟨y, rfl⟩ := (helmBlockEquiv (by decide : 1 ≤ 4)).surjective v
  rw [helmSpecialLaplacian_eq_reindex (by decide : 1 ≤ 4), Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    helmSpecialLaplacianBlock_eq_wheelRimLaplacian, helmFourExplicitTwoLap_def]
  rcases x with (⟨⟨⟩⟩ | i) | i <;> rcases y with (⟨⟨⟩⟩ | j) | j
  · norm_num [helmBlockEquiv_inl_inl]
  · fin_cases j <;> norm_num [helmBlockEquiv_inl_inl, helmBlockEquiv_inl_inr]
  · fin_cases j <;> norm_num [helmBlockEquiv_inl_inl, helmBlockEquiv_inr]
  · fin_cases i <;> norm_num [helmBlockEquiv_inl_inr, helmBlockEquiv_inl_inl]
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, hrim i j]
    fin_cases i <;> fin_cases j <;> norm_num [helmBlockEquiv_inl_inr]
  · fin_cases i <;> fin_cases j <;>
      norm_num [helmBlockEquiv_inl_inr, helmBlockEquiv_inr, Matrix.one_apply]
  · fin_cases i <;> norm_num [helmBlockEquiv_inr, helmBlockEquiv_inl_inl]
  · fin_cases i <;> fin_cases j <;>
      norm_num [helmBlockEquiv_inr, helmBlockEquiv_inl_inr, Matrix.one_apply]
  · fin_cases i <;> fin_cases j <;> norm_num [helmBlockEquiv_inr, Matrix.one_apply]

/-- Explicit `11 × 11` integer matrix `2 • helmSpecialLaplacian 6` for the helm graph $H_6$. -/
def helmSixExplicitTwoLap : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of fun i : Fin 11 ↦ match i with
    | 0 => ![5, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0]
    | 1 => ![-1, 7, -3, 1, 1, -3, -2, 0, 0, 0, 0]
    | 2 => ![-1, -3, 7, -3, 1, 1, 0, -2, 0, 0, 0]
    | 3 => ![-1, 1, -3, 7, -3, 1, 0, 0, -2, 0, 0]
    | 4 => ![-1, 1, 1, -3, 7, -3, 0, 0, 0, -2, 0]
    | 5 => ![-1, -3, 1, 1, -3, 7, 0, 0, 0, 0, -2]
    | 6 => ![0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0]
    | 7 => ![0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0]
    | 8 => ![0, 0, 0, -2, 0, 0, 0, 0, 2, 0, 0]
    | 9 => ![0, 0, 0, 0, -2, 0, 0, 0, 0, 2, 0]
    | 10 => ![0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 2]

/-- Definitional unfolding of `SimpleGraph.helmSixExplicitTwoLap`. -/
theorem helmSixExplicitTwoLap_def :
    helmSixExplicitTwoLap = Matrix.of fun i : Fin 11 ↦ match i with
      | 0 => ![5, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0]
      | 1 => ![-1, 7, -3, 1, 1, -3, -2, 0, 0, 0, 0]
      | 2 => ![-1, -3, 7, -3, 1, 1, 0, -2, 0, 0, 0]
      | 3 => ![-1, 1, -3, 7, -3, 1, 0, 0, -2, 0, 0]
      | 4 => ![-1, 1, 1, -3, 7, -3, 0, 0, 0, -2, 0]
      | 5 => ![-1, -3, 1, 1, -3, 7, 0, 0, 0, 0, -2]
      | 6 => ![0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0]
      | 7 => ![0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0]
      | 8 => ![0, 0, 0, -2, 0, 0, 0, 0, 2, 0, 0]
      | 9 => ![0, 0, 0, 0, -2, 0, 0, 0, 0, 2, 0]
      | 10 => ![0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 2] := rfl

/-- Explicit matrix identity `helmSpecialLaplacian 6 = (1 / 2) • helmSixExplicitTwoLap`
over `ℝ`. -/
theorem helmSpecialLaplacian_six :
    helmSpecialLaplacian 6 = (1 / 2 : ℝ) • helmSixExplicitTwoLap.map Int.cast := by
  have hrim : ∀ i j : Fin 5, (wheelRimLaplacian 6 + 1) i j =
      (Matrix.of fun r : Fin 5 ↦ match r with
        | 0 => ![(7 / 2 : ℝ), -3 / 2, 1 / 2, 1 / 2, -3 / 2]
        | 1 => ![-3 / 2, 7 / 2, -3 / 2, 1 / 2, 1 / 2]
        | 2 => ![1 / 2, -3 / 2, 7 / 2, -3 / 2, 1 / 2]
        | 3 => ![1 / 2, 1 / 2, -3 / 2, 7 / 2, -3 / 2]
        | 4 => ![-3 / 2, 1 / 2, 1 / 2, -3 / 2, 7 / 2]) i j := by
    intro i j
    rw [Matrix.add_apply, wheelRimLaplacian_def]
    have hIcc : Finset.Icc 1 (6 / 2 - 1) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), helmChordCirculant_def,
      helmChordCirculant_def, helmChordVec_five_one, helmChordVec_five_two]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.rowCirculant_apply]
  ext u v
  obtain ⟨x, rfl⟩ := (helmBlockEquiv (by decide : 1 ≤ 6)).surjective u
  obtain ⟨y, rfl⟩ := (helmBlockEquiv (by decide : 1 ≤ 6)).surjective v
  rw [helmSpecialLaplacian_eq_reindex (by decide : 1 ≤ 6), Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    helmSpecialLaplacianBlock_eq_wheelRimLaplacian, helmSixExplicitTwoLap_def]
  rcases x with (⟨⟨⟩⟩ | i) | i <;> rcases y with (⟨⟨⟩⟩ | j) | j
  · norm_num [helmBlockEquiv_inl_inl]
  · fin_cases j <;> norm_num [helmBlockEquiv_inl_inl, helmBlockEquiv_inl_inr]
  · fin_cases j <;> norm_num [helmBlockEquiv_inl_inl, helmBlockEquiv_inr]
  · fin_cases i <;> norm_num [helmBlockEquiv_inl_inr, helmBlockEquiv_inl_inl]
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, hrim i j]
    fin_cases i <;> fin_cases j <;> norm_num [helmBlockEquiv_inl_inr]
  · fin_cases i <;> fin_cases j <;>
      norm_num [helmBlockEquiv_inl_inr, helmBlockEquiv_inr, Matrix.one_apply]
  · fin_cases i <;> norm_num [helmBlockEquiv_inr, helmBlockEquiv_inl_inl]
  · fin_cases i <;> fin_cases j <;>
      norm_num [helmBlockEquiv_inr, helmBlockEquiv_inl_inr, Matrix.one_apply]
  · fin_cases i <;> fin_cases j <;> norm_num [helmBlockEquiv_inr, Matrix.one_apply]

end SmallHelmLaplacians

/-! ### 3. Quadratic Form, Positive Semidefiniteness, Kernel, Row/Column Sums, and Rank -/

section SpectralAndRank

private lemma helmSpecialLaplacianBlock_mulVec_hub (n : ℕ)
    (z : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ) (u : Unit) :
    (helmSpecialLaplacianBlock n *ᵥ z) (Sum.inl (Sum.inl u)) =
      (((n : ℝ) - 1) / 2) * z (Sum.inl (Sum.inl ())) -
        (1 / 2 : ℝ) * ((1 : Fin (n - 1) → ℝ) ⬝ᵥ fun i ↦ z (Sum.inl (Sum.inr i))) := by
  cases u
  rw [helmSpecialLaplacianBlock_eq_wheelRimLaplacian]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.of_apply, Sum.elim_inl, Pi.zero_apply, Pi.one_apply, smul_eq_mul,
    mul_one, zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

private lemma helmSpecialLaplacianBlock_mulVec_rim (n : ℕ)
    (z : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    (helmSpecialLaplacianBlock n *ᵥ z) (Sum.inl (Sum.inr i)) =
      -(1 / 2 : ℝ) * z (Sum.inl (Sum.inl ())) +
        (wheelRimLaplacian n *ᵥ fun j ↦ z (Sum.inl (Sum.inr j))) i +
        z (Sum.inl (Sum.inr i)) - z (Sum.inr i) := by
  rw [helmSpecialLaplacianBlock_eq_wheelRimLaplacian]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.of_apply,
    Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Sum.elim_inr, smul_eq_mul, mul_one,
    add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma helmSpecialLaplacianBlock_mulVec_pendant (n : ℕ)
    (z : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    (helmSpecialLaplacianBlock n *ᵥ z) (Sum.inr i) =
      -z (Sum.inl (Sum.inr i)) + z (Sum.inr i) := by
  rw [helmSpecialLaplacianBlock_eq_wheelRimLaplacian]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul,
    zero_add, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Exact block completion-of-squares identity for the quadratic form of
`SimpleGraph.helmSpecialLaplacianBlock n` for every even `n ≥ 4`. -/
theorem dotProduct_helmSpecialLaplacianBlock_mulVec {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (z : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ) :
    z ⬝ᵥ (helmSpecialLaplacianBlock n *ᵥ z) =
      ((fun i ↦ z (Sum.inl (Sum.inr i))) - z (Sum.inl (Sum.inl ())) • 1) ⬝ᵥ
        (wheelRimLaplacian n *ᵥ
          ((fun i ↦ z (Sum.inl (Sum.inr i))) - z (Sum.inl (Sum.inl ())) • 1)) +
      ((fun i ↦ z (Sum.inl (Sum.inr i))) - fun i ↦ z (Sum.inr i)) ⬝ᵥ
        ((fun i ↦ z (Sum.inl (Sum.inr i))) - fun i ↦ z (Sum.inr i)) := by
  set x₀ : ℝ := z (Sum.inl (Sum.inl ()))
  set x : Fin (n - 1) → ℝ := fun i ↦ z (Sum.inl (Sum.inr i))
  set y : Fin (n - 1) → ℝ := fun i ↦ z (Sum.inr i)
  have hlhs :
      z ⬝ᵥ (helmSpecialLaplacianBlock n *ᵥ z) =
        x₀ * ((((n : ℝ) - 1) / 2) * x₀ - (1 / 2 : ℝ) * ((1 : Fin (n - 1) → ℝ) ⬝ᵥ x)) +
          ((-(1 / 2 : ℝ) * x₀) * ((1 : Fin (n - 1) → ℝ) ⬝ᵥ x) +
            x ⬝ᵥ (wheelRimLaplacian n *ᵥ x) + x ⬝ᵥ x - x ⬝ᵥ y) +
          (-y ⬝ᵥ x + y ⬝ᵥ y) := by
    have hhub : z (Sum.inl (Sum.inl default)) = x₀ := rfl
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      helmSpecialLaplacianBlock_mulVec_hub, helmSpecialLaplacianBlock_mulVec_rim,
      helmSpecialLaplacianBlock_mulVec_pendant, hhub, x₀, x, y, Pi.one_apply, one_mul,
      Pi.neg_apply]
    simp only [mul_add, mul_sub, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  have h1Lx :
      (1 : Fin (n - 1) → ℝ) ⬝ᵥ (wheelRimLaplacian n *ᵥ x) =
        (1 / 2 : ℝ) * ((1 : Fin (n - 1) → ℝ) ⬝ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_wheelRimLaplacian n).eq,
      wheelRimLaplacian_mulVec_one hn heven, smul_dotProduct, smul_eq_mul]
  have h11 : (1 : Fin (n - 1) → ℝ) ⬝ᵥ (1 : Fin (n - 1) → ℝ) = (n : ℝ) - 1 := by
    simp [dotProduct, Nat.cast_sub (by omega : 1 ≤ n)]
  have hrhs1 :
      (x - x₀ • 1) ⬝ᵥ (wheelRimLaplacian n *ᵥ (x - x₀ • 1)) =
        x ⬝ᵥ (wheelRimLaplacian n *ᵥ x) - x₀ * ((1 : Fin (n - 1) → ℝ) ⬝ᵥ x) +
          (((n : ℝ) - 1) / 2) * x₀ ^ 2 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, wheelRimLaplacian_mulVec_one hn heven,
      sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, h1Lx, h11,
      dotProduct_comm x 1]
    simp only [smul_eq_mul]
    ring
  have hrhs2 : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]
    ring
  rw [hlhs, hrhs1, hrhs2, neg_dotProduct, dotProduct_comm y x]
  ring

/-- For every even `n ≥ 4`, the block special Laplacian `SimpleGraph.helmSpecialLaplacianBlock n`
is positive semidefinite. -/
theorem posSemidef_helmSpecialLaplacianBlock {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacianBlock n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_helmSpecialLaplacianBlock n)
    fun z ↦ ?_
  rw [star_trivial, dotProduct_helmSpecialLaplacianBlock_mulVec hn heven]
  have h1 :
      0 ≤ ((fun i ↦ z (Sum.inl (Sum.inr i))) - z (Sum.inl (Sum.inl ())) • 1) ⬝ᵥ
        (wheelRimLaplacian n *ᵥ
          ((fun i ↦ z (Sum.inl (Sum.inr i))) - z (Sum.inl (Sum.inl ())) • 1)) := by
    simpa only [star_trivial] using
      (posDef_wheelRimLaplacian hn heven).posSemidef.dotProduct_mulVec_nonneg _
  have h2 :
      0 ≤ ((fun i ↦ z (Sum.inl (Sum.inr i))) - fun i ↦ z (Sum.inr i)) ⬝ᵥ
        ((fun i ↦ z (Sum.inl (Sum.inr i))) - fun i ↦ z (Sum.inr i)) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  exact add_nonneg h1 h2

/-- For every even `n ≥ 4`, the special Laplacian `SimpleGraph.helmSpecialLaplacian n` is positive
semidefinite. -/
theorem posSemidef_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacian n).PosSemidef := by
  rw [helmSpecialLaplacian_eq_reindex (by omega : 1 ≤ n)]
  exact (posSemidef_helmSpecialLaplacianBlock hn heven).submatrix _

/-- For every even `n ≥ 4`, `SimpleGraph.helmSpecialLaplacianBlock n` annihilates `z` on the right
if and only if `z` is a scalar multiple of the all-ones vector. -/
theorem helmSpecialLaplacianBlock_mulVec_eq_zero_iff {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (z : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ) :
    helmSpecialLaplacianBlock n *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • 1 := by
  have hpsd := posSemidef_helmSpecialLaplacianBlock hn heven
  have hpd := posDef_wheelRimLaplacian hn heven
  rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial,
    dotProduct_helmSpecialLaplacianBlock_mulVec hn heven]
  set x₀ : ℝ := z (Sum.inl (Sum.inl ()))
  set x : Fin (n - 1) → ℝ := fun i ↦ z (Sum.inl (Sum.inr i))
  set y : Fin (n - 1) → ℝ := fun i ↦ z (Sum.inr i)
  refine ⟨fun h0 ↦ ⟨x₀, ?_⟩, ?_⟩
  · have h1_nonneg : 0 ≤ (x - x₀ • 1) ⬝ᵥ (wheelRimLaplacian n *ᵥ (x - x₀ • 1)) := by
      simpa only [star_trivial] using hpd.posSemidef.dotProduct_mulVec_nonneg (x - x₀ • 1)
    have h2_nonneg : 0 ≤ (x - y) ⬝ᵥ (x - y) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have h1_zero : (x - x₀ • 1) ⬝ᵥ (wheelRimLaplacian n *ᵥ (x - x₀ • 1)) = 0 := by linarith
    have h2_zero : (x - y) ⬝ᵥ (x - y) = 0 := by linarith
    have hx_eq : x - x₀ • 1 = 0 := by
      by_contra hne
      have hpos : 0 < (x - x₀ • 1) ⬝ᵥ (wheelRimLaplacian n *ᵥ (x - x₀ • 1)) := by
        simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hne
      linarith
    have hxy_eq : x - y = 0 := by
      refine dotProduct_star_self_eq_zero.mp ?_
      simpa only [star_trivial] using h2_zero
    have hx : x = x₀ • 1 := sub_eq_zero.mp hx_eq
    have hy : y = x₀ • 1 := (sub_eq_zero.mp hxy_eq).symm.trans hx
    ext w
    rcases w with (⟨⟨⟩⟩ | i) | i
    · simp [x₀]
    · exact congrFun hx i
    · exact congrFun hy i
  · rintro ⟨c, hz⟩
    have hx₀ : x₀ = c := by simp [x₀, hz]
    have hx : x = c • 1 := by ext i; simp [x, hz]
    have hy : y = c • 1 := by ext i; simp [y, hz]
    simp [hx₀, hx, hy]

/-- For every even `n ≥ 4`, `SimpleGraph.helmSpecialLaplacian n` annihilates `v` on the right if and
only if `v` is a scalar multiple of the all-ones vector. -/
theorem helmSpecialLaplacian_mulVec_eq_zero_iff {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (v : Fin (2 * n - 1) → ℝ) :
    helmSpecialLaplacian n *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • 1 := by
  have hn1 : 1 ≤ n := by omega
  let e := helmBlockEquiv hn1
  rw [helmSpecialLaplacian_eq_reindex hn1]
  have hmul :
      (helmSpecialLaplacianBlock n).reindex e e *ᵥ v =
        ((helmSpecialLaplacianBlock n) *ᵥ (v ∘ e)) ∘ e.symm := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
  rw [hmul]
  have hzero :
      ((helmSpecialLaplacianBlock n) *ᵥ (v ∘ e)) ∘ e.symm = 0 ↔
        (helmSpecialLaplacianBlock n) *ᵥ (v ∘ e) = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    ext x
    simpa using congrFun h (e x)
  rw [hzero, helmSpecialLaplacianBlock_mulVec_eq_zero_iff hn heven]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · ext k
    simpa using congrFun hc (e.symm k)
  · ext x
    simp [hc]

/-- Right all-ones kernel identity `helmSpecialLaplacianBlock n *ᵥ 1 = 0` for every even `n ≥ 4`. -/
theorem helmSpecialLaplacianBlock_mulVec_one {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSpecialLaplacianBlock n *ᵥ 1 = 0 :=
  (helmSpecialLaplacianBlock_mulVec_eq_zero_iff hn heven 1).mpr
    ⟨1, (one_smul ℝ (1 : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ)).symm⟩

/-- Right all-ones kernel identity `helmSpecialLaplacian n *ᵥ 1 = 0` for every even `n ≥ 4`. -/
theorem helmSpecialLaplacian_mulVec_one {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSpecialLaplacian n *ᵥ 1 = 0 :=
  (helmSpecialLaplacian_mulVec_eq_zero_iff hn heven 1).mpr
    ⟨1, (one_smul ℝ (1 : Fin (2 * n - 1) → ℝ)).symm⟩

/-- Left all-ones kernel identity `1 ᵥ* helmSpecialLaplacian n = 0` for every even `n ≥ 4`. -/
theorem one_vecMul_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (1 : Fin (2 * n - 1) → ℝ) ᵥ* helmSpecialLaplacian n = 0 := by
  rw [← Matrix.mulVec_transpose, (isSymm_helmSpecialLaplacian n).eq,
    helmSpecialLaplacian_mulVec_one hn heven]

/-- Every row of `SimpleGraph.helmSpecialLaplacian n` sums to zero for even `n ≥ 4`. -/
theorem sum_row_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (i : Fin (2 * n - 1)) :
    ∑ j, helmSpecialLaplacian n i j = 0 := by
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] using
    congrFun (helmSpecialLaplacian_mulVec_one hn heven) i

/-- Every column of `SimpleGraph.helmSpecialLaplacian n` sums to zero for even `n ≥ 4`. -/
theorem sum_col_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (j : Fin (2 * n - 1)) :
    ∑ i, helmSpecialLaplacian n i j = 0 := by
  simpa only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply] using
    congrFun (one_vecMul_helmSpecialLaplacian hn heven) j

/-- For every even `n ≥ 4`, the right kernel of `(helmSpecialLaplacian n).mulVecLin` is the line
spanned by the all-ones vector `1 : Fin (2 * n - 1) → ℝ`. -/
theorem ker_mulVecLin_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    LinearMap.ker (helmSpecialLaplacian n).mulVecLin =
      Submodule.span ℝ {(1 : Fin (2 * n - 1) → ℝ)} := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, helmSpecialLaplacian_mulVec_eq_zero_iff hn heven,
    Submodule.mem_span_singleton]
  simp [eq_comm]

/-- For every even `n ≥ 4`, `SimpleGraph.helmSpecialLaplacian n` has rank `2 * n - 2`. -/
theorem rank_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacian n).rank = 2 * n - 2 := by
  have hbal := (helmSpecialLaplacian n).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    ker_mulVecLin_helmSpecialLaplacian hn heven] at hbal
  have hone_ne : (1 : Fin (2 * n - 1) → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    norm_num at this
  rw [finrank_span_singleton hone_ne] at hbal
  omega

/-- For every even `n ≥ 4`, `SimpleGraph.helmSpecialLaplacian n` is singular (`det = 0`). -/
theorem det_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacian n).det = 0 := by
  rw [Matrix.det_eq_zero_iff_rank_lt_card, rank_helmSpecialLaplacian hn heven, Fintype.card_fin]
  omega

end SpectralAndRank

/-! ### 4. Uniform Cofactor and Adjugate Formulas -/

section Cofactors

/-- The `(hub, hub)` adjugate entry of `SimpleGraph.helmSpecialLaplacianBlock n` equals
`2 ^ (n - 3)` for every even `n ≥ 4`. -/
theorem adjugate_helmSpecialLaplacianBlock_hub {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacianBlock n).adjugate (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inl ())) =
      2 ^ (n - 3) := by
  let u₀ : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) := Sum.inl (Sum.inl ())
  let e : Unit ⊕ (Fin (n - 1) ⊕ Fin (n - 1)) ≃ (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) :=
    (Equiv.sumAssoc Unit (Fin (n - 1)) (Fin (n - 1))).symm
  let B₂₁ : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) Unit ℝ :=
    Matrix.of fun w _ ↦ helmSpecialLaplacianBlock n (e (Sum.inr w)) u₀
  let Q : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) (Fin (n - 1) ⊕ Fin (n - 1)) ℝ :=
    Matrix.fromBlocks (wheelRimLaplacian n + 1) (-1) (-1) 1
  rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self e]
  have hsub :
      ((helmSpecialLaplacianBlock n).updateRow u₀ (Pi.single u₀ 1)).submatrix e e =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 B₂₁ Q := by
    ext x y
    rcases x with ⟨⟩ | (i | i) <;> rcases y with ⟨⟩ | (j | j) <;>
      simp [e, u₀, B₂₁, Q, Matrix.updateRow_apply, helmSpecialLaplacianBlock_eq_wheelRimLaplacian,
        Matrix.one_apply]
  rw [hsub, Matrix.det_fromBlocks_one₁₁, Matrix.mul_zero, sub_zero]
  dsimp only [Q]
  rw [Matrix.det_fromBlocks_one₂₂, neg_mul_neg, one_mul, add_sub_cancel_right,
    det_wheelRimLaplacian hn heven]

/-- The `(hub, hub)` cofactor of `SimpleGraph.helmSpecialLaplacianBlock n` equals `2 ^ (n - 3)` for
every even `n ≥ 4`. -/
theorem cofactor_helmSpecialLaplacianBlock_hub {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacianBlock n).cofactor (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inl ())) =
      2 ^ (n - 3) := by
  rw [Matrix.cofactor_apply, adjugate_helmSpecialLaplacianBlock_hub hn heven]

/-- Every entry of the adjugate of `SimpleGraph.helmSpecialLaplacian n` equals `2 ^ (n - 3)` for
even `n ≥ 4`. -/
theorem adjugate_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (i j : Fin (2 * n - 1)) :
    (helmSpecialLaplacian n).adjugate i j = 2 ^ (n - 3) := by
  let A := helmSpecialLaplacian n
  have hcol_const : ∀ (k : Fin (2 * n - 1)) (r : Fin (2 * n - 1)),
      A.adjugate r k = A.adjugate ⟨0, by omega⟩ k := fun k r ↦ by
    have hmul : A *ᵥ (A.adjugate *ᵥ Pi.single k 1) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, det_helmSpecialLaplacian hn heven, zero_smul,
        Matrix.zero_mulVec]
    obtain ⟨c, hc⟩ := (helmSpecialLaplacian_mulVec_eq_zero_iff hn heven _).mp hmul
    have hr := congrFun hc r
    have h0 := congrFun hc ⟨0, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul] at hr h0
    exact hr.trans h0.symm
  have hsymm_adj : A.adjugate.IsSymm := (isSymm_helmSpecialLaplacian n).adjugate
  have hij : A.adjugate i j = A.adjugate ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    calc A.adjugate i j = A.adjugate ⟨0, by omega⟩ j := hcol_const j i
      _ = A.adjugate j ⟨0, by omega⟩ := hsymm_adj.apply j ⟨0, by omega⟩
      _ = A.adjugate ⟨0, by omega⟩ ⟨0, by omega⟩ := hcol_const ⟨0, by omega⟩ j
  have hn1 : 1 ≤ n := by omega
  have h00 : A.adjugate ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 ^ (n - 3) := by
    dsimp only [A]
    rw [helmSpecialLaplacian_eq_reindex hn1, Matrix.reindex_apply,
      Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, helmBlockEquiv_symm_zero hn1,
      adjugate_helmSpecialLaplacianBlock_hub hn heven]
  exact hij.trans h00

/-- Every cofactor of `SimpleGraph.helmSpecialLaplacian n` equals `2 ^ (n - 3)` for even `n ≥ 4`. -/
theorem cofactor_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (i j : Fin (2 * n - 1)) :
    (helmSpecialLaplacian n).cofactor i j = 2 ^ (n - 3) := by
  rw [Matrix.cofactor_eq_adjugate_of_isSymm (isSymm_helmSpecialLaplacian n),
    adjugate_helmSpecialLaplacian hn heven]

/-- Every entry of the adjugate of `SimpleGraph.helmSpecialLaplacianBlock n` equals `2 ^ (n - 3)`
for even `n ≥ 4`. -/
theorem adjugate_helmSpecialLaplacianBlock {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (x y : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)) :
    (helmSpecialLaplacianBlock n).adjugate x y = 2 ^ (n - 3) := by
  have hn1 : 1 ≤ n := by omega
  rw [← reindex_symm_helmSpecialLaplacian hn1, Matrix.reindex_apply,
    Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, Equiv.symm_symm,
    adjugate_helmSpecialLaplacian hn heven]

/-- Every cofactor of `SimpleGraph.helmSpecialLaplacianBlock n` equals `2 ^ (n - 3)` for even
`n ≥ 4`. -/
theorem cofactor_helmSpecialLaplacianBlock {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (x y : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)) :
    (helmSpecialLaplacianBlock n).cofactor x y = 2 ^ (n - 3) := by
  rw [Matrix.cofactor_eq_adjugate_of_isSymm (isSymm_helmSpecialLaplacianBlock n),
    adjugate_helmSpecialLaplacianBlock hn heven]

end Cofactors

end Papers.«arxiv_2012_12705»
