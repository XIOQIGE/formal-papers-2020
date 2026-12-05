module

public import Papers.arxiv_2012_12705.Circulant
public import Papers.arxiv_2012_12705.HelmGraph

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Block Distance Decompositions, Wheel Inverse, Schur Complement, and Helm Determinants

Block decompositions of the real all-pairs distance matrices of wheel graphs `W_n` and helm graphs
`H_n`, the special Laplacian matrix `\widetilde{L}` and inverse formula for even wheel distance
matrices, off-diagonal block product identities against the wheel-to-pendant distance block `Z`,
closed form and determinant of the Schur complement `\widetilde{M}`, and the determinant formula
`\det(D(H_n)) = 3(n - 1) 2^{n - 1}` (together with invertibility and the concrete `H_4` and `H_6`
evaluations), following Goel (2021), *"On distance matrices of helm graphs obtained from wheel
graphs with an even number of vertices"* (`main.tex`).

## Main declarations

- **Block distance matrix decompositions (`SimpleGraph`)**:
  `SimpleGraph.helmBlockZ`, `SimpleGraph.helmBlockZ_def`, `SimpleGraph.helmBlockZ_inl`,
  `SimpleGraph.helmBlockZ_inr`, `SimpleGraph.wheelGraphBlock_distanceMatrix_eq`,
  `SimpleGraph.wheelGraphFin_distanceMatrix_eq`, `SimpleGraph.helmGraphBlock_distanceMatrix_eq`,
  `SimpleGraph.helmGraph_distanceMatrix_eq`.
- **Wheel special Laplacian, rank-one vector, determinant, and inverse (`SimpleGraph`)**:
  `SimpleGraph.wheelSpecialLaplacianBlock`, `SimpleGraph.wheelSpecialLaplacianBlock_def`,
  `SimpleGraph.wheelSpecialLaplacianBlock_inl_inl`,
  `SimpleGraph.wheelSpecialLaplacianBlock_inl_inr`,
  `SimpleGraph.wheelSpecialLaplacianBlock_inr_inl`,
  `SimpleGraph.wheelSpecialLaplacianBlock_inr_inr`,
  `SimpleGraph.isSymm_wheelSpecialLaplacianBlock`, `SimpleGraph.wheelSpecialLaplacian`,
  `SimpleGraph.wheelSpecialLaplacian_def`, `SimpleGraph.wheelSpecialLaplacian_eq_reindex`,
  `SimpleGraph.isSymm_wheelSpecialLaplacian`, `SimpleGraph.wheelVecWBlock`,
  `SimpleGraph.wheelVecWBlock_def`, `SimpleGraph.wheelVecWBlock_inl`,
  `SimpleGraph.wheelVecWBlock_inr`, `SimpleGraph.wheelVecW`, `SimpleGraph.wheelVecW_def`,
  `SimpleGraph.wheelVecW_apply`, `SimpleGraph.wheelVecW_comp_wheelBlockEquiv`,
  `SimpleGraph.det_distanceMatrix_wheelGraphBlock`, `SimpleGraph.det_distanceMatrix_wheelGraphFin`,
  `SimpleGraph.isUnit_distanceMatrix_wheelGraphBlock`,
  `SimpleGraph.isUnit_distanceMatrix_wheelGraphFin`,
  `SimpleGraph.inv_distanceMatrix_wheelGraphBlock`, `SimpleGraph.inv_distanceMatrix_wheelGraphFin`.
- **Off-diagonal block products (`SimpleGraph`)**:
  `SimpleGraph.wheelVecWBlock_vecMul_helmBlockZ`,
  `SimpleGraph.helmBlockZ_transpose_mulVec_wheelVecWBlock`,
  `SimpleGraph.wheelSpecialLaplacianBlock_mul_helmBlockZ`,
  `SimpleGraph.inv_wheelGraphBlock_distanceMatrix_mul_helmBlockZ`,
  `SimpleGraph.helmBlockZ_transpose_mul_inv_mul_helmBlockZ`.
- **Helm Schur complement, determinant, invertibility, and base cases (`SimpleGraph`)**:
  `SimpleGraph.helmSchurComplement`, `SimpleGraph.helmSchurComplement_def`,
  `SimpleGraph.helmSchurComplement_eq`, `SimpleGraph.det_helmSchurComplement`,
  `SimpleGraph.det_distanceMatrix_helmGraphBlock`, `SimpleGraph.det_distanceMatrix_helmGraph`,
  `SimpleGraph.isUnit_distanceMatrix_helmGraph`, `SimpleGraph.det_distanceMatrix_helmGraph_four`,
  `SimpleGraph.det_distanceMatrix_helmGraph_six`.

## Source correspondence

Anchored to `main.tex`:

- Preliminary `(P7)`, Eq. `(1)` (Section 2, lines 186--193) and Section 3.1 (`M`, line 322):
  `helmBlockZ`, `wheelGraphBlock_distanceMatrix_eq`, `wheelGraphFin_distanceMatrix_eq`,
  `helmGraphBlock_distanceMatrix_eq`, `helmGraph_distanceMatrix_eq`.
- Section 3.1 (`H_4` and `H_6` determinant evaluations, lines 249--285):
  `det_distanceMatrix_helmGraph_four`, `det_distanceMatrix_helmGraph_six`.
- Theorem 1 and Eq. `(3)` (lines 328--342):
  `wheelSpecialLaplacianBlock`, `wheelSpecialLaplacian`, `isSymm_wheelSpecialLaplacian`,
  `wheelVecWBlock`, `wheelVecW`, `wheelVecW_comp_wheelBlockEquiv`,
  `inv_distanceMatrix_wheelGraphBlock`, `inv_distanceMatrix_wheelGraphFin`.
- Lemma 3 (parts i--iv, lines 344--466):
  `wheelVecWBlock_vecMul_helmBlockZ`, `helmBlockZ_transpose_mulVec_wheelVecWBlock`,
  `wheelSpecialLaplacianBlock_mul_helmBlockZ`, `inv_wheelGraphBlock_distanceMatrix_mul_helmBlockZ`,
  `helmBlockZ_transpose_mul_inv_mul_helmBlockZ`.
- Lemma 4 and Eq. `(8)` (parts i--ii, lines 469--510):
  `helmSchurComplement`, `helmSchurComplement_eq`, `det_helmSchurComplement`.
- Theorem 2, Eq. `(9)`, and Eq. `(10)` (lines 512--530):
  `det_distanceMatrix_wheelGraphBlock`, `det_distanceMatrix_wheelGraphFin`,
  `isUnit_distanceMatrix_wheelGraphBlock`, `isUnit_distanceMatrix_wheelGraphFin`,
  `det_distanceMatrix_helmGraphBlock`, `det_distanceMatrix_helmGraph`,
  `isUnit_distanceMatrix_helmGraph`.

## Formalization notes

None.
-/

@[expose] public section

open SimpleGraph
open scoped Matrix

namespace Papers.«arxiv_2012_12705»

/-! ### 1. Block Distance Matrix Decompositions -/

section BlockDistanceMatrices

/-- Off-diagonal `(Unit ⊕ Fin (n - 1)) × Fin (n - 1)` distance block `Z` between the wheel
subgraph (hub `Sum.inl ()` and rim `Sum.inr i`) and the pendant vertices of the helm graph: equal
to `2` on the hub row and `helmCycleCirculant (n - 1) + J` on the rim rows. -/
def helmBlockZ (n : ℕ) : Matrix (Unit ⊕ Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of (Sum.elim (fun (_ : Unit) (_ : Fin (n - 1)) ↦ (2 : ℝ))
    (helmCycleCirculant (n - 1) + Matrix.of fun _ _ ↦ 1))

/-- Definitional unfolding of `SimpleGraph.helmBlockZ`. -/
theorem helmBlockZ_def (n : ℕ) :
    helmBlockZ n = Matrix.of (Sum.elim (fun (_ : Unit) (_ : Fin (n - 1)) ↦ (2 : ℝ))
      (helmCycleCirculant (n - 1) + Matrix.of fun _ _ ↦ 1)) := rfl

/-- Hub-to-pendant entry `(Sum.inl u, j)` of `SimpleGraph.helmBlockZ n` equals `2`. -/
@[simp, grind =]
theorem helmBlockZ_inl (n : ℕ) (u : Unit) (j : Fin (n - 1)) :
    helmBlockZ n (Sum.inl u) j = 2 := rfl

/-- Rim-to-pendant entry `(Sum.inr i, j)` of `SimpleGraph.helmBlockZ n` equals
`helmCycleCirculant (n - 1) i j + 1`. -/
@[simp, grind =]
theorem helmBlockZ_inr (n : ℕ) (i j : Fin (n - 1)) :
    helmBlockZ n (Sum.inr i) j = helmCycleCirculant (n - 1) i j + 1 := rfl

/-- For `3 ≤ m`, the real distance matrix of `wheelGraphBlock m` decomposes into `(hub ⊕ rim)`
blocks with `0` at the hub, all-ones off-diagonal blocks, and `helmCycleCirculant m` on the rim. -/
theorem wheelGraphBlock_distanceMatrix_eq {m : ℕ} (hm : 3 ≤ m) :
    (wheelGraphBlock m).distanceMatrix ℝ =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) (helmCycleCirculant m) := by
  ext (⟨⟨⟩⟩ | i) (⟨⟨⟩⟩ | j)
  · simp
  · simp
  · simp
  · rw [distanceMatrix_apply, wheelGraphBlock_dist_inr_inr hm, Matrix.fromBlocks_apply₂₂,
      helmCycleCirculant_apply_eq_cycleGraph (by omega)]
    split_ifs <;> norm_num

/-- For `4 ≤ n`, the real distance matrix of `wheelGraphFin n` is the reindexing along
`wheelBlockEquiv` of the `(hub ⊕ rim)` block matrix built from `helmCycleCirculant (n - 1)`. -/
theorem wheelGraphFin_distanceMatrix_eq {n : ℕ} (hn : 4 ≤ n) :
    (wheelGraphFin n).distanceMatrix ℝ =
      (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) (helmCycleCirculant (n - 1))).reindex
        (wheelBlockEquiv (by omega)) (wheelBlockEquiv (by omega)) := by
  rw [← reindex_wheelBlockEquiv_distanceMatrix (by omega : 1 ≤ n) ℝ,
    wheelGraphBlock_distanceMatrix_eq (by omega : 3 ≤ n - 1)]

/-- For `4 ≤ n`, the real distance matrix of `helmGraphBlock (n - 1)` decomposes into `2 × 2`
blocks over `(wheel ⊕ pendant)` with top-left wheel distance matrix, off-diagonal blocks
`helmBlockZ n` and `(helmBlockZ n)ᵀ`, and bottom-right pendant block
`helmCycleCirculant (n - 1) + 2 • (J - 1)`. -/
theorem helmGraphBlock_distanceMatrix_eq {n : ℕ} (hn : 4 ≤ n) :
    (helmGraphBlock (n - 1)).distanceMatrix ℝ =
      Matrix.fromBlocks ((wheelGraphBlock (n - 1)).distanceMatrix ℝ) (helmBlockZ n)
        (helmBlockZ n)ᵀ
        (helmCycleCirculant (n - 1) + (2 : ℝ) • (Matrix.of (fun _ _ ↦ 1) - 1)) := by
  have hm : 3 ≤ n - 1 := by omega
  ext ((⟨⟨⟩⟩ | i) | i) ((⟨⟨⟩⟩ | j) | j)
  · simp
  · simp
  · simp
  · simp
  · simp [helmGraphBlock_dist_rim_rim hm, wheelGraphBlock_dist_inr_inr hm]
  · rw [distanceMatrix_apply, helmGraphBlock_dist_rim_pendant hm, helmGraphBlock_dist_rim_rim hm,
      Matrix.fromBlocks_apply₁₂, helmBlockZ_inr,
      helmCycleCirculant_apply_eq_cycleGraph (by omega)]
    push_cast
    split_ifs <;> norm_num
  · simp
  · rw [distanceMatrix_apply, helmGraphBlock_dist_pendant_rim hm, helmGraphBlock_dist_rim_rim hm,
      Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, helmBlockZ_inr,
      (isSymm_helmCycleCirculant (n - 1)).apply,
      helmCycleCirculant_apply_eq_cycleGraph (by omega)]
    push_cast
    split_ifs <;> norm_num
  · rw [distanceMatrix_apply, helmGraphBlock_dist_pendant_pendant hm,
      helmGraphBlock_dist_rim_rim hm, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      helmCycleCirculant_apply_eq_cycleGraph (by omega)]
    split_ifs <;> push_cast <;> norm_num

/-- For `4 ≤ n`, the real distance matrix of `helmGraph n` is the reindexing along
`helmBlockEquiv` of the three-tier `(hub ⊕ rim) ⊕ pendant` block distance matrix. -/
theorem helmGraph_distanceMatrix_eq {n : ℕ} (hn : 4 ≤ n) :
    (helmGraph n).distanceMatrix ℝ =
      (Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
          (Matrix.of fun _ _ ↦ 1) (helmCycleCirculant (n - 1)))
        (helmBlockZ n) (helmBlockZ n)ᵀ
        (helmCycleCirculant (n - 1) + (2 : ℝ) • (Matrix.of (fun _ _ ↦ 1) - 1))).reindex
        (helmBlockEquiv (by omega)) (helmBlockEquiv (by omega)) := by
  rw [← reindex_helmBlockEquiv_distanceMatrix (by omega : 1 ≤ n) ℝ,
    helmGraphBlock_distanceMatrix_eq hn,
    wheelGraphBlock_distanceMatrix_eq (by omega : 3 ≤ n - 1)]

end BlockDistanceMatrices

/-! ### 2. Wheel Special Laplacian, Rank-One Vector, Determinant, and Inverse -/

section WheelDeterminantAndInverse

/-- Block-indexed special Laplacian matrix `\widetilde{L}` for the wheel graph on
`Unit ⊕ Fin (n - 1)`, with hub entry `(n - 1) / 2`, hub-rim entries `-1 / 2`, and rim block
`wheelRimLaplacian n`. -/
noncomputable def wheelSpecialLaplacianBlock (n : ℕ) :
    Matrix (Unit ⊕ Fin (n - 1)) (Unit ⊕ Fin (n - 1)) ℝ :=
  Matrix.fromBlocks ((((n : ℝ) - 1) / 2) • 1) (-(1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1)
    (-(1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1) (wheelRimLaplacian n)

/-- Definitional unfolding of `SimpleGraph.wheelSpecialLaplacianBlock`. -/
theorem wheelSpecialLaplacianBlock_def (n : ℕ) :
    wheelSpecialLaplacianBlock n =
      Matrix.fromBlocks ((((n : ℝ) - 1) / 2) • 1) (-(1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1)
        (-(1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1) (wheelRimLaplacian n) := rfl

/-- Hub-to-hub entry `(Sum.inl u, Sum.inl v)` of `SimpleGraph.wheelSpecialLaplacianBlock n` equals
`(n - 1) / 2`. -/
@[simp, grind =]
theorem wheelSpecialLaplacianBlock_inl_inl (n : ℕ) (u v : Unit) :
    wheelSpecialLaplacianBlock n (Sum.inl u) (Sum.inl v) = ((n : ℝ) - 1) / 2 := by
  simp [wheelSpecialLaplacianBlock_def, Subsingleton.elim u v]

/-- Hub-to-rim entry `(Sum.inl u, Sum.inr j)` of `SimpleGraph.wheelSpecialLaplacianBlock n` equals
`-1 / 2`. -/
@[simp, grind =]
theorem wheelSpecialLaplacianBlock_inl_inr (n : ℕ) (u : Unit) (j : Fin (n - 1)) :
    wheelSpecialLaplacianBlock n (Sum.inl u) (Sum.inr j) = -(1 / 2 : ℝ) := by
  simp [wheelSpecialLaplacianBlock_def]

/-- Rim-to-hub entry `(Sum.inr i, Sum.inl v)` of `SimpleGraph.wheelSpecialLaplacianBlock n` equals
`-1 / 2`. -/
@[simp, grind =]
theorem wheelSpecialLaplacianBlock_inr_inl (n : ℕ) (i : Fin (n - 1)) (v : Unit) :
    wheelSpecialLaplacianBlock n (Sum.inr i) (Sum.inl v) = -(1 / 2 : ℝ) := by
  simp [wheelSpecialLaplacianBlock_def]

/-- Rim-to-rim entry `(Sum.inr i, Sum.inr j)` of `SimpleGraph.wheelSpecialLaplacianBlock n` equals
`wheelRimLaplacian n i j`. -/
@[simp, grind =]
theorem wheelSpecialLaplacianBlock_inr_inr (n : ℕ) (i j : Fin (n - 1)) :
    wheelSpecialLaplacianBlock n (Sum.inr i) (Sum.inr j) = wheelRimLaplacian n i j := rfl

/-- The block wheel special Laplacian `SimpleGraph.wheelSpecialLaplacianBlock n` is symmetric. -/
theorem isSymm_wheelSpecialLaplacianBlock (n : ℕ) : (wheelSpecialLaplacianBlock n).IsSymm := by
  ext (⟨⟨⟩⟩ | i) (⟨⟨⟩⟩ | j)
  · simp
  · simp
  · simp
  · simpa using (isSymm_wheelRimLaplacian n).apply i j

/-- `Fin n`-indexed special Laplacian matrix `\widetilde{L}` for the wheel graph `W_n`, defined by
reindexing `wheelSpecialLaplacianBlock n` along `wheelBlockEquiv` when `1 ≤ n` (`0` for `n = 0`). -/
noncomputable def wheelSpecialLaplacian (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if h : 1 ≤ n then
    (wheelSpecialLaplacianBlock n).reindex (wheelBlockEquiv h) (wheelBlockEquiv h)
  else 0

/-- Definitional unfolding of `SimpleGraph.wheelSpecialLaplacian`. -/
theorem wheelSpecialLaplacian_def (n : ℕ) :
    wheelSpecialLaplacian n =
      if h : 1 ≤ n then
        (wheelSpecialLaplacianBlock n).reindex (wheelBlockEquiv h) (wheelBlockEquiv h)
      else 0 := rfl

/-- For `1 ≤ n`, `wheelSpecialLaplacian n` equals `wheelSpecialLaplacianBlock n` reindexed along
`wheelBlockEquiv hn`. -/
theorem wheelSpecialLaplacian_eq_reindex {n : ℕ} (hn : 1 ≤ n) :
    wheelSpecialLaplacian n =
      (wheelSpecialLaplacianBlock n).reindex (wheelBlockEquiv hn) (wheelBlockEquiv hn) := by
  simp [wheelSpecialLaplacian_def, hn]

/-- The `Fin n`-indexed wheel special Laplacian `SimpleGraph.wheelSpecialLaplacian n` is
symmetric. -/
theorem isSymm_wheelSpecialLaplacian (n : ℕ) : (wheelSpecialLaplacian n).IsSymm := by
  rw [wheelSpecialLaplacian_def]
  split_ifs with h
  · exact (isSymm_wheelSpecialLaplacianBlock n).submatrix _
  · exact Matrix.isSymm_zero

/-- Block-indexed rank-one vector `w : Unit ⊕ Fin (n - 1) → ℝ` in the wheel distance inverse
formula, equal to `(5 - n) / 4` at the hub and `1 / 4` on the rim. -/
noncomputable def wheelVecWBlock (n : ℕ) : Unit ⊕ Fin (n - 1) → ℝ :=
  Sum.elim (fun _ ↦ (5 - (n : ℝ)) / 4) (fun _ ↦ 1 / 4)

/-- Definitional unfolding of `SimpleGraph.wheelVecWBlock`. -/
theorem wheelVecWBlock_def (n : ℕ) :
    wheelVecWBlock n = Sum.elim (fun _ ↦ (5 - (n : ℝ)) / 4) (fun _ ↦ 1 / 4) := rfl

/-- Hub coordinate `Sum.inl u` of `SimpleGraph.wheelVecWBlock n` equals `(5 - n) / 4`. -/
@[simp, grind =]
theorem wheelVecWBlock_inl (n : ℕ) (u : Unit) :
    wheelVecWBlock n (Sum.inl u) = (5 - (n : ℝ)) / 4 := rfl

/-- Rim coordinate `Sum.inr i` of `SimpleGraph.wheelVecWBlock n` equals `1 / 4`. -/
@[simp, grind =]
theorem wheelVecWBlock_inr (n : ℕ) (i : Fin (n - 1)) :
    wheelVecWBlock n (Sum.inr i) = 1 / 4 := rfl

/-- `Fin n`-indexed rank-one vector `w : Fin n → ℝ` in the wheel distance inverse formula, equal
to `(5 - n) / 4` at index `0` and `1 / 4` at positive indices. -/
noncomputable def wheelVecW (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then (5 - (n : ℝ)) / 4 else 1 / 4

/-- Definitional unfolding of `SimpleGraph.wheelVecW`. -/
theorem wheelVecW_def (n : ℕ) :
    wheelVecW n = fun i ↦ if i.val = 0 then (5 - (n : ℝ)) / 4 else 1 / 4 := rfl

/-- Coordinate evaluation of `SimpleGraph.wheelVecW n`. -/
@[simp, grind =]
theorem wheelVecW_apply (n : ℕ) (i : Fin n) :
    wheelVecW n i = if i.val = 0 then (5 - (n : ℝ)) / 4 else 1 / 4 := rfl

/-- Composing `wheelVecW n` with `wheelBlockEquiv hn` recovers `wheelVecWBlock n`. -/
theorem wheelVecW_comp_wheelBlockEquiv {n : ℕ} (hn : 1 ≤ n) :
    wheelVecW n ∘ wheelBlockEquiv hn = wheelVecWBlock n := by
  ext (⟨⟨⟩⟩ | i) <;> simp

/-- For every even `n ≥ 4`, the block wheel distance matrix
`(wheelGraphBlock (n - 1)).distanceMatrix ℝ` has determinant `1 - n`. -/
theorem det_distanceMatrix_wheelGraphBlock {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((wheelGraphBlock (n - 1)).distanceMatrix ℝ).det = 1 - (n : ℝ) := by
  let J₁₂ : Matrix Unit (Fin (n - 1)) ℝ := Matrix.of fun _ _ ↦ 1
  let J₂₁ : Matrix (Fin (n - 1)) Unit ℝ := Matrix.of fun _ _ ↦ 1
  let C : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    (2 : ℝ) • 1 + helmChordCirculant (n - 1) 1
  let U : Matrix (Unit ⊕ Fin (n - 1)) (Unit ⊕ Fin (n - 1)) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ (-2 : ℝ)) 1
  have hU_det : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hUM :
      U * (wheelGraphBlock (n - 1)).distanceMatrix ℝ =
        Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) J₁₂ J₂₁ (-C) := by
    rw [wheelGraphBlock_distanceMatrix_eq (by omega : 3 ≤ n - 1)]
    dsimp only [U, J₁₂, J₂₁, C]
    rw [Matrix.fromBlocks_multiply, two_smul_one_add_helmChordCirculant_one (by omega : 3 ≤ n - 1)]
    ext (⟨⟨⟩⟩ | i) (⟨⟨⟩⟩ | j)
    · simp
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Fintype.sum_unique, mul_one, one_mul, Matrix.neg_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
  have hodd : Odd (n - 1) := by
    obtain ⟨r, rfl⟩ := heven
    exact ⟨r - 1, by omega⟩
  have hnegC_det : (-C).det = -4 := by
    have hsmul : -C = (-1 : ℝ) • C := (neg_one_smul ℝ C).symm
    rw [hsmul, Matrix.det_smul, Fintype.card_fin, hodd.neg_one_pow,
      det_two_smul_one_add_helmChordCirculant_one hn heven]
    norm_num
  have hnegC_unit : IsUnit (-C).det := isUnit_iff_ne_zero.mpr (by linarith)
  let _ : Invertible (-C) := Matrix.invertibleOfIsUnitDet (-C) hnegC_unit
  have hC_one : (-C) *ᵥ (1 : Fin (n - 1) → ℝ) = (-4 : ℝ) • (1 : Fin (n - 1) → ℝ) := by
    dsimp only [C]
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      helmChordCirculant_mulVec_one le_rfl (by omega : 2 * 1 + 1 ≤ n - 1), ← add_smul, ← neg_smul]
    norm_num
  have hinv_one : (-C)⁻¹ *ᵥ (1 : Fin (n - 1) → ℝ) = (-1 / 4 : ℝ) • (1 : Fin (n - 1) → ℝ) := by
    have h1 : (1 : Fin (n - 1) → ℝ) = (-C) *ᵥ ((-1 / 4 : ℝ) • (1 : Fin (n - 1) → ℝ)) := by
      rw [Matrix.mulVec_smul, hC_one, smul_smul]
      norm_num
    conv_lhs => rw [h1]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (-C) hnegC_unit, Matrix.one_mulVec]
  have hschur :
      ((0 : Matrix Unit Unit ℝ) - J₁₂ * ⅟(-C) * J₂₁).det = ((n : ℝ) - 1) / 4 := by
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.det_unique]
    have hcol : (-C)⁻¹ * J₂₁ = Matrix.of fun (_ : Fin (n - 1)) (_ : Unit) ↦ (-1 / 4 : ℝ) := by
      ext i ⟨⟨⟩⟩
      simpa [J₂₁, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hinv_one i
    rw [Matrix.mul_assoc, hcol]
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply, J₁₂, Matrix.of_apply,
      one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  have hdet_UM : (U * (wheelGraphBlock (n - 1)).distanceMatrix ℝ).det = 1 - (n : ℝ) := by
    rw [hUM, Matrix.det_fromBlocks₂₂, hnegC_det, hschur]
    ring
  rw [Matrix.det_mul, hU_det, one_mul] at hdet_UM
  exact hdet_UM

/-- For every even `n ≥ 4`, the wheel distance matrix `(wheelGraphFin n).distanceMatrix ℝ` has
determinant `1 - n`. -/
theorem det_distanceMatrix_wheelGraphFin {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((wheelGraphFin n).distanceMatrix ℝ).det = 1 - (n : ℝ) := by
  rw [← reindex_wheelBlockEquiv_distanceMatrix (by omega : 1 ≤ n) ℝ, Matrix.det_reindex_self,
    det_distanceMatrix_wheelGraphBlock hn heven]

/-- For every even `n ≥ 4`, the block wheel distance matrix
`(wheelGraphBlock (n - 1)).distanceMatrix ℝ` is invertible. -/
theorem isUnit_distanceMatrix_wheelGraphBlock {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    IsUnit ((wheelGraphBlock (n - 1)).distanceMatrix ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_distanceMatrix_wheelGraphBlock hn heven]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- For every even `n ≥ 4`, the wheel distance matrix `(wheelGraphFin n).distanceMatrix ℝ` is
invertible. -/
theorem isUnit_distanceMatrix_wheelGraphFin {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    IsUnit ((wheelGraphFin n).distanceMatrix ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_distanceMatrix_wheelGraphFin hn heven]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem wheelSpecialLaplacianBlock_mul_distanceMatrix {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) :
    wheelSpecialLaplacianBlock n * (wheelGraphBlock (n - 1)).distanceMatrix ℝ =
      (2 : ℝ) • Matrix.vecMulVec (wheelVecWBlock n) 1 - (2 : ℝ) • 1 := by
  rw [wheelGraphBlock_distanceMatrix_eq (by omega : 3 ≤ n - 1), wheelSpecialLaplacianBlock_def,
    Matrix.fromBlocks_multiply]
  have h12 :
      ((((n : ℝ) - 1) / 2) • (1 : Matrix Unit Unit ℝ)) *
          (Matrix.of fun (_ : Unit) (_ : Fin (n - 1)) ↦ (1 : ℝ)) +
        (-(1 / 2 : ℝ) • Matrix.of fun (_ : Unit) (_ : Fin (n - 1)) ↦ (1 : ℝ)) *
          helmCycleCirculant (n - 1) =
      Matrix.of fun _ _ ↦ (5 - (n : ℝ)) / 2 := by
    ext ⟨⟨⟩⟩ j
    have hcol := congrFun (one_vecMul_helmCycleCirculant hn) j
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.smul_apply,
      smul_eq_mul, mul_one] at hcol
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, smul_eq_mul, mul_one, Fintype.sum_unique, ← Finset.mul_sum, hcol]
    ring
  have h21 :
      wheelRimLaplacian n * (Matrix.of fun (_ : Fin (n - 1)) (_ : Unit) ↦ (1 : ℝ)) =
        Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    ext i ⟨⟨⟩⟩
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (wheelRimLaplacian_mulVec_one hn heven) i
  have hJ :
      (-(1 / 2 : ℝ) • Matrix.of fun (_ : Fin (n - 1)) (_ : Unit) ↦ (1 : ℝ)) *
          (Matrix.of fun (_ : Unit) (_ : Fin (n - 1)) ↦ (1 : ℝ)) =
        -(1 / 2 : ℝ) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h12, h21, hJ, wheelRimLaplacian_mul_helmCycleCirculant hn heven]
  ext (⟨⟨⟩⟩ | i) (⟨⟨⟩⟩ | j)
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_zero, zero_add, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Matrix.sub_apply, Matrix.vecMulVec_apply, wheelVecWBlock_inl,
      Pi.one_apply, Matrix.one_apply_eq]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, wheelVecWBlock_inl, Pi.one_apply, mul_one, smul_eq_mul,
      Matrix.one_apply_ne (by simp : Sum.inl () ≠ Sum.inr j)]
    ring
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_zero, zero_add, Matrix.of_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, wheelVecWBlock_inr,
      Pi.one_apply, mul_one, smul_eq_mul,
      Matrix.one_apply_ne (by simp : Sum.inr i ≠ Sum.inl ())]
    ring
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.sub_apply, Matrix.vecMulVec_apply, wheelVecWBlock_inr, Pi.one_apply, mul_one,
      smul_eq_mul, Matrix.one_apply, Sum.inr.injEq]
    split_ifs <;> ring

private theorem wheelVecWBlock_vecMul_distanceMatrix {n : ℕ} (hn : 4 ≤ n) :
    wheelVecWBlock n ᵥ* (wheelGraphBlock (n - 1)).distanceMatrix ℝ =
      (((n : ℝ) - 1) / 4) • (1 : Unit ⊕ Fin (n - 1) → ℝ) := by
  rw [wheelGraphBlock_distanceMatrix_eq (by omega : 3 ≤ n - 1)]
  ext (⟨⟨⟩⟩ | j)
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      wheelVecWBlock_inl, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, zero_add,
      wheelVecWBlock_inr, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  · have hcol := congrFun (one_vecMul_helmCycleCirculant hn) j
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.smul_apply,
      smul_eq_mul, mul_one] at hcol
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      wheelVecWBlock_inl, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, mul_one, wheelVecWBlock_inr,
      Matrix.fromBlocks_apply₂₂, ← Finset.mul_sum, hcol, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    ring

/-- For every even `n ≥ 4`, the inverse of the block wheel distance matrix
`(wheelGraphBlock (n - 1)).distanceMatrix ℝ` equals
`-(1 / 2) • wheelSpecialLaplacianBlock n + (4 / (n - 1)) • vecMulVec w w`. -/
theorem inv_distanceMatrix_wheelGraphBlock {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((wheelGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ =
      -(1 / 2 : ℝ) • wheelSpecialLaplacianBlock n +
        (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelVecWBlock n) (wheelVecWBlock n) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    wheelSpecialLaplacianBlock_mul_distanceMatrix hn heven, Matrix.vecMulVec_mul,
    wheelVecWBlock_vecMul_distanceMatrix hn]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  field_simp
  ring

/-- For every even `n ≥ 4`, the inverse of the wheel distance matrix
`(wheelGraphFin n).distanceMatrix ℝ` equals
`-(1 / 2) • wheelSpecialLaplacian n + (4 / (n - 1)) • vecMulVec (wheelVecW n) (wheelVecW n)`. -/
theorem inv_distanceMatrix_wheelGraphFin {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((wheelGraphFin n).distanceMatrix ℝ)⁻¹ =
      -(1 / 2 : ℝ) • wheelSpecialLaplacian n +
        (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelVecW n) (wheelVecW n) := by
  have hn1 : 1 ≤ n := by omega
  let e := wheelBlockEquiv hn1
  let B := -(1 / 2 : ℝ) • wheelSpecialLaplacianBlock n +
    (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelVecWBlock n) (wheelVecWBlock n)
  have hBM : B * (wheelGraphBlock (n - 1)).distanceMatrix ℝ = 1 := by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_distanceMatrix_wheelGraphBlock hn heven)
    dsimp only [B]
    rw [← inv_distanceMatrix_wheelGraphBlock hn heven]
    exact Matrix.nonsing_inv_mul _ hunit
  have hre_left :
      B.reindex e e * (wheelGraphFin n).distanceMatrix ℝ = 1 := by
    rw [← reindex_wheelBlockEquiv_distanceMatrix hn1 ℝ]
    calc B.reindex e e * ((wheelGraphBlock (n - 1)).distanceMatrix ℝ).reindex e e
        = (B * (wheelGraphBlock (n - 1)).distanceMatrix ℝ).reindex e e := by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
          exact Equiv.sum_comp e.symm fun k ↦
            B (e.symm i) k * (wheelGraphBlock (n - 1)).distanceMatrix ℝ k (e.symm j)
      _ = (1 : Matrix _ _ ℝ).reindex e e := by rw [hBM]
      _ = 1 := by ext i j; simp [Matrix.one_apply]
  rw [Matrix.inv_eq_left_inv hre_left, wheelSpecialLaplacian_eq_reindex hn1]
  have hw : ∀ i : Fin n, wheelVecWBlock n (e.symm i) = wheelVecW n i := fun i ↦ by
    have h := congrFun (wheelVecW_comp_wheelBlockEquiv hn1) (e.symm i)
    simpa [Function.comp_apply, e] using h.symm
  ext i j
  simp [B, e, Matrix.vecMulVec_apply, hw]

end WheelDeterminantAndInverse

/-! ### 3. Off-Diagonal Block Products against `helmBlockZ` -/

section OffDiagonalProducts

/-- For `4 ≤ n`, multiplying `helmBlockZ n` on the left by the row vector `wheelVecWBlock n` gives
`((n + 3) / 4) • 1`. -/
theorem wheelVecWBlock_vecMul_helmBlockZ {n : ℕ} (hn : 4 ≤ n) :
    wheelVecWBlock n ᵥ* helmBlockZ n = (((n : ℝ) + 3) / 4) • (1 : Fin (n - 1) → ℝ) := by
  ext j
  have hcol := congrFun (one_vecMul_helmCycleCirculant hn) j
  simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.smul_apply,
    smul_eq_mul, mul_one] at hcol
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    wheelVecWBlock_inl, helmBlockZ_inl, wheelVecWBlock_inr, helmBlockZ_inr,
    ← Finset.mul_sum, Finset.sum_add_distrib, hcol, Finset.sum_const, Finset.card_univ,
    Fintype.card_unique, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul, mul_one,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

/-- Column-vector form of `wheelVecWBlock_vecMul_helmBlockZ`:
`(helmBlockZ n)ᵀ *ᵥ wheelVecWBlock n = ((n + 3) / 4) • 1` for `4 ≤ n`. -/
theorem helmBlockZ_transpose_mulVec_wheelVecWBlock {n : ℕ} (hn : 4 ≤ n) :
    (helmBlockZ n)ᵀ *ᵥ wheelVecWBlock n = (((n : ℝ) + 3) / 4) • (1 : Fin (n - 1) → ℝ) := by
  rw [Matrix.mulVec_transpose, wheelVecWBlock_vecMul_helmBlockZ hn]

/-- For every even `n ≥ 4`, multiplying `wheelSpecialLaplacianBlock n` by `helmBlockZ n` yields
`(5 - n) / 2` on the hub row and `-2 • 1 + (1 / 2) • J` on the rim block. -/
theorem wheelSpecialLaplacianBlock_mul_helmBlockZ {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    wheelSpecialLaplacianBlock n * helmBlockZ n =
      Matrix.of (Sum.elim (fun (_ : Unit) (_ : Fin (n - 1)) ↦ (5 - (n : ℝ)) / 2)
        ((-2 : ℝ) • 1 + (1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1 :
          Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) := by
  ext (⟨⟨⟩⟩ | i) j
  · change (wheelSpecialLaplacianBlock n * helmBlockZ n) (Sum.inl ()) j = (5 - (n : ℝ)) / 2
    have hcol := congrFun (one_vecMul_helmCycleCirculant hn) j
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.smul_apply,
      smul_eq_mul, mul_one] at hcol
    simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      wheelSpecialLaplacianBlock_inl_inl, helmBlockZ_inl, wheelSpecialLaplacianBlock_inl_inr,
      helmBlockZ_inr, ← Finset.mul_sum, Finset.sum_add_distrib, hcol, Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul,
      mul_one]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  · change (wheelSpecialLaplacianBlock n * helmBlockZ n) (Sum.inr i) j =
      ((-2 : ℝ) • 1 + (1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1 :
        Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) i j
    have hprod := congrFun (congrFun (wheelRimLaplacian_mul_helmCycleCirculant hn heven) i) j
    have hrow := congrFun (wheelRimLaplacian_mulVec_one hn heven) i
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul] at hprod
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply,
      smul_eq_mul] at hrow
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      wheelSpecialLaplacianBlock_inr_inl, helmBlockZ_inl, wheelSpecialLaplacianBlock_inr_inr,
      helmBlockZ_inr, mul_add, mul_one, Finset.sum_add_distrib, hprod, hrow,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring

/-- For every even `n ≥ 4`, `((wheelGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ * helmBlockZ n`
decomposes into a `(hub ⊕ rim)` block term plus `((n + 3) / (n - 1)) • vecMulVec w 1`. -/
theorem inv_wheelGraphBlock_distanceMatrix_mul_helmBlockZ {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((wheelGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ * helmBlockZ n =
      Matrix.of (Sum.elim (fun (_ : Unit) (_ : Fin (n - 1)) ↦ ((n : ℝ) - 5) / 4)
        (1 - (1 / 4 : ℝ) • Matrix.of fun _ _ ↦ 1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) +
      (((n : ℝ) + 3) / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelVecWBlock n) 1 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [inv_distanceMatrix_wheelGraphBlock hn heven, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, wheelVecWBlock_vecMul_helmBlockZ hn]
  ext (⟨⟨⟩⟩ | i) j
  · have hLZ : (wheelSpecialLaplacianBlock n * helmBlockZ n) (Sum.inl ()) j = (5 - (n : ℝ)) / 2 :=
      congrFun (congrFun (wheelSpecialLaplacianBlock_mul_helmBlockZ hn heven) (Sum.inl ())) j
    change (-(1 / 2 : ℝ)) * (wheelSpecialLaplacianBlock n * helmBlockZ n) (Sum.inl ()) j +
        (4 / ((n : ℝ) - 1)) *
          (wheelVecWBlock n (Sum.inl ()) * ((((n : ℝ) + 3) / 4) • (1 : Fin (n - 1) → ℝ)) j) =
      ((n : ℝ) - 5) / 4 +
        (((n : ℝ) + 3) / ((n : ℝ) - 1)) * (wheelVecWBlock n (Sum.inl ()) * 1)
    rw [hLZ]
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    field_simp
    ring
  · have hLZ :
        (wheelSpecialLaplacianBlock n * helmBlockZ n) (Sum.inr i) j =
          ((-2 : ℝ) • 1 + (1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1 :
            Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) i j :=
      congrFun (congrFun (wheelSpecialLaplacianBlock_mul_helmBlockZ hn heven) (Sum.inr i)) j
    change (-(1 / 2 : ℝ)) * (wheelSpecialLaplacianBlock n * helmBlockZ n) (Sum.inr i) j +
        (4 / ((n : ℝ) - 1)) *
          (wheelVecWBlock n (Sum.inr i) * ((((n : ℝ) + 3) / 4) • (1 : Fin (n - 1) → ℝ)) j) =
      (1 - (1 / 4 : ℝ) • Matrix.of fun _ _ ↦ 1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) i j +
        (((n : ℝ) + 3) / ((n : ℝ) - 1)) * (wheelVecWBlock n (Sum.inr i) * 1)
    rw [hLZ]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    field_simp
    ring

/-- For every even `n ≥ 4`, the quadratic block product
`(helmBlockZ n)ᵀ * ((wheelGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ * helmBlockZ n` equals
`helmCycleCirculant (n - 1) + (2 * (n + 1) / (n - 1)) • J`. -/
theorem helmBlockZ_transpose_mul_inv_mul_helmBlockZ {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmBlockZ n)ᵀ * ((wheelGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ * helmBlockZ n =
      helmCycleCirculant (n - 1) +
        (2 * ((n : ℝ) + 1) / ((n : ℝ) - 1)) • Matrix.of fun _ _ ↦ 1 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let A : Matrix (Unit ⊕ Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of (Sum.elim (fun (_ : Unit) (_ : Fin (n - 1)) ↦ ((n : ℝ) - 5) / 4)
      (1 - (1 / 4 : ℝ) • Matrix.of fun _ _ ↦ 1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ))
  have hMZ :
      ((wheelGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ * helmBlockZ n =
        A + (((n : ℝ) + 3) / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelVecWBlock n) 1 :=
    inv_wheelGraphBlock_distanceMatrix_mul_helmBlockZ hn heven
  have hA_inl : ∀ (u : Unit) (j : Fin (n - 1)), A (Sum.inl u) j = ((n : ℝ) - 5) / 4 :=
    fun _ _ ↦ rfl
  have hA_inr : ∀ i j : Fin (n - 1),
      A (Sum.inr i) j =
        (1 - (1 / 4 : ℝ) • Matrix.of fun _ _ ↦ 1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) i j :=
    fun _ _ ↦ rfl
  rw [Matrix.mul_assoc, hMZ, Matrix.mul_add, Matrix.mul_smul]
  have hZA :
      (helmBlockZ n)ᵀ * A =
        helmCycleCirculant (n - 1) + ((1 - (n : ℝ)) / 4) • Matrix.of fun _ _ ↦ 1 := by
    ext i j
    have hcol := congrFun (one_vecMul_helmCycleCirculant hn) i
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.smul_apply,
      smul_eq_mul, mul_one] at hcol
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, helmBlockZ_inl,
      hA_inl, helmBlockZ_inr, hA_inr, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
      Finset.sum_add_distrib, hcol, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul, Matrix.add_apply]
    rw [(isSymm_helmCycleCirculant (n - 1)).apply j i, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  have hZw :
      (helmBlockZ n)ᵀ * Matrix.vecMulVec (wheelVecWBlock n) (1 : Fin (n - 1) → ℝ) =
        (((n : ℝ) + 3) / 4) • Matrix.of fun _ _ ↦ 1 := by
    ext i j
    have hw := congrFun (wheelVecWBlock_vecMul_helmBlockZ hn) i
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at hw
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.one_apply,
      mul_one, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simpa only [mul_comm] using hw
  rw [hZA, hZw]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  field_simp
  ring

end OffDiagonalProducts

/-! ### 4. Schur Complement and Determinant of Even Helm Distance Matrices -/

section HelmSchurAndDeterminant

/-- Schur complement `\widetilde{M}` of the wheel distance submatrix `M` inside the block helm
distance matrix, defined on `Fin (n - 1)` by
`helmCycleCirculant (n - 1) + 2 • (J - 1) - Zᵀ * M⁻¹ * Z`. -/
noncomputable def helmSchurComplement (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  (helmCycleCirculant (n - 1) + (2 : ℝ) • (Matrix.of (fun _ _ ↦ 1) - 1)) -
    (helmBlockZ n)ᵀ * ((wheelGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ * helmBlockZ n

/-- Definitional unfolding of `SimpleGraph.helmSchurComplement`. -/
theorem helmSchurComplement_def (n : ℕ) :
    helmSchurComplement n =
      (helmCycleCirculant (n - 1) + (2 : ℝ) • (Matrix.of (fun _ _ ↦ 1) - 1)) -
        (helmBlockZ n)ᵀ * ((wheelGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ * helmBlockZ n := rfl

/-- For every even `n ≥ 4`, the Schur complement `helmSchurComplement n` simplifies to
`-2 • 1 - (4 / (n - 1)) • J`. -/
theorem helmSchurComplement_eq {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSchurComplement n =
      (-2 : ℝ) • 1 - (4 / ((n : ℝ) - 1)) • Matrix.of fun _ _ ↦ 1 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [helmSchurComplement_def, helmBlockZ_transpose_mul_inv_mul_helmBlockZ hn heven]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]
  field_simp
  ring

/-- For every even `n ≥ 4`, `(helmSchurComplement n).det = -3 * 2 ^ (n - 1)`. -/
theorem det_helmSchurComplement {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSchurComplement n).det = (-3 : ℝ) * 2 ^ (n - 1) := by
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := (-2 : ℝ) • 1
  let u : Fin (n - 1) → ℝ := (-4 / ((n : ℝ) - 1)) • 1
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hodd : Odd (n - 1) := by
    obtain ⟨r, rfl⟩ := heven
    exact ⟨r - 1, by omega⟩
  have hdecomp : helmSchurComplement n = A + Matrix.vecMulVec u 1 := by
    rw [helmSchurComplement_eq hn heven]
    ext i j
    simp only [A, u, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    ring
  have hA_inv : A⁻¹ = (-1 / 2 : ℝ) • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    dsimp only [A]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hA_det : A.det = -(2 ^ (n - 1) : ℝ) := by
    dsimp only [A]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, hodd.neg_one_pow]
    ring
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hA_det]
    have hpos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    linarith
  rw [hdecomp, Matrix.det_add_vecMulVec hA_unit u 1, hA_det, hA_inv]
  simp only [u, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec, dotProduct,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, one_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  field_simp
  ring

/-- For every even `n ≥ 4`, the block helm distance matrix
`(helmGraphBlock (n - 1)).distanceMatrix ℝ` has determinant `3 * (n - 1) * 2 ^ (n - 1)`. -/
theorem det_distanceMatrix_helmGraphBlock {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((helmGraphBlock (n - 1)).distanceMatrix ℝ).det = 3 * ((n : ℝ) - 1) * 2 ^ (n - 1) := by
  have hM_unit : IsUnit ((wheelGraphBlock (n - 1)).distanceMatrix ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_distanceMatrix_wheelGraphBlock hn heven)
  let _ : Invertible ((wheelGraphBlock (n - 1)).distanceMatrix ℝ) :=
    Matrix.invertibleOfIsUnitDet _ hM_unit
  rw [helmGraphBlock_distanceMatrix_eq hn, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    ← helmSchurComplement_def, det_distanceMatrix_wheelGraphBlock hn heven,
    det_helmSchurComplement hn heven]
  ring

/-- For every even `n ≥ 4`, the real distance matrix of `helmGraph n` has determinant
`3 * (n - 1) * 2 ^ (n - 1)`. -/
theorem det_distanceMatrix_helmGraph {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((helmGraph n).distanceMatrix ℝ).det = 3 * ((n : ℝ) - 1) * 2 ^ (n - 1) := by
  rw [← reindex_helmBlockEquiv_distanceMatrix (by omega : 1 ≤ n) ℝ, Matrix.det_reindex_self,
    det_distanceMatrix_helmGraphBlock hn heven]

/-- For every even `n ≥ 4`, the real distance matrix of `helmGraph n` is invertible. -/
theorem isUnit_distanceMatrix_helmGraph {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    IsUnit ((helmGraph n).distanceMatrix ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_distanceMatrix_helmGraph hn heven]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : 0 < (n : ℝ) - 1 := by linarith
  exact ne_of_gt (by positivity)

/-- Concrete evaluation `((helmGraph 4).distanceMatrix ℝ).det = 72` for the `7`-vertex helm graph
`H_4`. -/
theorem det_distanceMatrix_helmGraph_four :
    ((helmGraph 4).distanceMatrix ℝ).det = 72 := by
  rw [det_distanceMatrix_helmGraph (by decide) ⟨2, rfl⟩]
  norm_num

/-- Concrete evaluation `((helmGraph 6).distanceMatrix ℝ).det = 480` for the `11`-vertex helm graph
`H_6`. -/
theorem det_distanceMatrix_helmGraph_six :
    ((helmGraph 6).distanceMatrix ℝ).det = 480 := by
  rw [det_distanceMatrix_helmGraph (by decide) ⟨3, rfl⟩]
  norm_num

end HelmSchurAndDeterminant

end Papers.«arxiv_2012_12705»
