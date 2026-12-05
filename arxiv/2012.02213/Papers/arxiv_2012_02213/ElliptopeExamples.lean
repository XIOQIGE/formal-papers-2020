module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Caroline Klivans, and
Alice Paul, "Iterated Linear Optimization", arXiv:2012.02213 (v1),
https://arxiv.org/abs/2012.02213v1. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.Conic.Elliptope.Vertices
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2012_02213.IteratedOpt

import PaperLib.Optimization.Conic.SemidefiniteCone
import Papers.arxiv_2012_02213.ElliptopeFixedPoints

/-!
# Explicit Fixed-Point Classification in the Three-Dimensional Elliptope

This module formalizes the off-diagonal coordinate parameterization of `3 × 3` standardized
symmetric matrices, the inline diagonal-factor examples on `Matrix.SymmFrobenius.elliptope 3`,
and the complete classification of fixed points of iterated linear optimization in `elliptope 3`:

1. **Off-diagonal parameterization of `Fin 3` correlation matrices and inline diagonal-factor
   examples**: `symmFinThree x y z` parameterizes standardized `3 × 3` symmetric matrices by their
   upper-triangular off-diagonal triple. For `signedRankOneFinThree` and `symmFinThree 0 0 1`, we
   prove both the counterexamples refuting the inverted diagonal entries `diag(1/3, 1/3, 1/3)` and
   `diag(1, 1/2, 1/2)` and the repaired identities with `diag(3, 3, 3)` and non-scalar
   `diag(1, 2, 2)`.
2. **Complete classification of fixed points in `elliptope 3`**: constructs `l3VertexSet` (`4`
   irreducible rank-`1` geometric vertices), `l3ReducibleRankTwoSet` (`6` reducible rank-`2` vertex
   midpoints), and `l3IrreducibleRankTwoSet` (`4` irreducible rank-`2` regular extreme points, each
   attained as `Optimization.linOptSet (elliptope 3) M = {X}` at a positive-definite rank-`3`
   three-vertex barycenter `M ∉ intrinsicFrontier ℝ (elliptope 3)`). Together with the unique
   rank-`3` fixed point `one 3`, these exhaust all fixed points
   (`isLinOptFixedPt_elliptope_three_iff`), yielding `14` boundary (`rank < 3`) fixed points
   (`l3BoundaryFixedPtSet`), `15` total fixed points (`l3FixedPtSet`), and single-point convergence
   for every iterated sequence.

## Main declarations

* `Papers.arxiv_2012_02213.symmFinThree`,
  `Papers.arxiv_2012_02213.eq_symmFinThree_of_isStandardized`,
  `Papers.arxiv_2012_02213.signedRankOneFinThree_sq_ne_one_third_diagonal_mul`,
  `Papers.arxiv_2012_02213.signedRankOneFinThree_sq_eq_three_diagonal_mul`,
  `Papers.arxiv_2012_02213.symmFinThree_zero_zero_one_sq_ne_inv_diagonal_mul`,
  `Papers.arxiv_2012_02213.symmFinThree_zero_zero_one_sq_eq_diagonal_mul`,
  `Papers.arxiv_2012_02213.not_exists_const_one_two_two`.
* `Papers.arxiv_2012_02213.l3VertexSet`,
  `Papers.arxiv_2012_02213.mem_l3VertexSet_iff_isConvexVertex`,
  `Papers.arxiv_2012_02213.l3ReducibleRankTwoSet`,
  `Papers.arxiv_2012_02213.exists_vertex_midpoint_of_mem_l3ReducibleRankTwoSet`,
  `Papers.arxiv_2012_02213.l3IrreducibleRankTwoSet`,
  `Papers.arxiv_2012_02213.exists_three_vertex_avg_linOptSet_of_mem_l3IrreducibleRankTwoSet`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_three_iff`,
  `Papers.arxiv_2012_02213.l3BoundaryFixedPtSet`,
  `Papers.arxiv_2012_02213.card_l3BoundaryFixedPtSet`,
  `Papers.arxiv_2012_02213.l3FixedPtSet`, `Papers.arxiv_2012_02213.card_l3FixedPtSet`,
  `Papers.arxiv_2012_02213.finite_isLinOptFixedPt_elliptope_three`,
  `Papers.arxiv_2012_02213.exists_tendsto_mem_l3FixedPtSet_of_isLinOptIterSeq`.

## Source correspondence

Corresponds to `iteration.tex` (`arXiv:2012.02213v1`), Section 4:
* Off-diagonal `Fin 3` parameterization (lines 414–421) and Subsection 4.1 inline examples
  (lines 533–557): `symmFinThree`, `eq_symmFinThree_of_isStandardized`,
  `signedRankOneFinThree_sq_ne_one_third_diagonal_mul`,
  `signedRankOneFinThree_sq_eq_three_diagonal_mul`,
  `symmFinThree_zero_zero_one_sq_ne_inv_diagonal_mul`,
  `symmFinThree_zero_zero_one_sq_eq_diagonal_mul`, `not_exists_const_one_two_two`.
* Subsection 4.2,  (lines 671–758):
  `l3VertexSet`, `mem_l3VertexSet_iff_isConvexVertex`, `l3ReducibleRankTwoSet`,
  `exists_vertex_midpoint_of_mem_l3ReducibleRankTwoSet`, `l3IrreducibleRankTwoSet`,
  `exists_three_vertex_avg_linOptSet_of_mem_l3IrreducibleRankTwoSet`,
  `isLinOptFixedPt_elliptope_three_iff`, `l3BoundaryFixedPtSet`, `card_l3BoundaryFixedPtSet`,
  `l3FixedPtSet`, `card_l3FixedPtSet`, `finite_isLinOptFixedPt_elliptope_three`,
  `exists_tendsto_mem_l3FixedPtSet_of_isLinOptIterSeq`.

## Formalization Notes

* Statement discrepancy in the Subsection 4.1 inline diagonal-factor examples
  (`iteration.tex`, lines 533–557, `arXiv:2012.02213v1`): the
  displayed diagonal matrices invert the nonzero row-norm-squared entries `D_{i,i} = ∑_j X_{i,j}^2`.
  For `X = signedRankOneFinThree` (lines 534–544), `X ^ 2 = diag(3, 3, 3) * X` rather than
  `diag(1/3, 1/3, 1/3) * X` (`signedRankOneFinThree_sq_ne_one_third_diagonal_mul`,
  `signedRankOneFinThree_sq_eq_three_diagonal_mul`). For `X = symmFinThree 0 0 1` (lines 547–557),
  `X ^ 2 = diag(1, 2, 2) * X` rather than `diag(1, 1/2, 1/2) * X`
  (`symmFinThree_zero_zero_one_sq_ne_inv_diagonal_mul`,
  `symmFinThree_zero_zero_one_sq_eq_diagonal_mul`, `not_exists_const_one_two_two`).
* Enumeration note in  (`iteration.tex`, lines
  671–758, `arXiv:2012.02213v1`): the `14` matrices listed constitute the exact set of rank-`< 3`
  boundary fixed points of `elliptope 3`
  (`mem_l3BoundaryFixedPtSet_iff_isLinOptFixedPt_and_rank_lt`,
  `card_l3BoundaryFixedPtSet`), while `one 3 = symmFinThree 0 0 0` is the unique rank-`3` fixed
  point (`isLinOptFixedPt_elliptope_three_and_rank_eq_three_iff`), giving `15` fixed points in
  total (`isLinOptFixedPt_elliptope_three_iff`, `card_l3FixedPtSet`).
-/

@[expose] public section

open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2012_02213

open Optimization Matrix.SymmFrobenius
open scoped Matrix

/-! ### 1. `Fin 3` off-diagonal parameterization and Section 4.1 inline diagonal-factor examples -/

section SymmFinThreeAndInlineExamples

/-- Standardized `3 × 3` symmetric real matrix `[[1, x, y], [x, 1, z], [y, z, 1]]` bundled in
`Matrix.SymmFrobenius (Fin 3)` via its off-diagonal triple `(x, y, z)`. -/
def symmFinThree (x y z : ℝ) : Matrix.SymmFrobenius (Fin 3) :=
  ofIsSymm
    (Matrix.of fun i j : Fin 3 ↦
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then x
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then y
      else z)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- Definitional unfolding of `Papers.arxiv_2012_02213.symmFinThree`. -/
theorem symmFinThree_def (x y z : ℝ) :
    symmFinThree x y z =
      ofIsSymm
        (Matrix.of fun i j : Fin 3 ↦
          if i = j then 1
          else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then x
          else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then y
          else z)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp) :=
  rfl

@[simp, grind =]
theorem toMatrix_symmFinThree_apply (x y z : ℝ) (i j : Fin 3) :
    (symmFinThree x y z).toMatrix i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then x
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then y
      else z :=
  rfl

/-- Every `symmFinThree x y z` has unit diagonal entries (`IsStandardized`). -/
theorem isStandardized_toMatrix_symmFinThree (x y z : ℝ) :
    (symmFinThree x y z).toMatrix.IsStandardized :=
  fun _ ↦ by simp

/-- `Papers.arxiv_2012_02213.symmFinThree` is injective in all three off-diagonal coordinates. -/
theorem symmFinThree_injective {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h : symmFinThree x₁ y₁ z₁ = symmFinThree x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨by simpa using congrFun₂ (congrArg toMatrix h) 0 1,
    by simpa using congrFun₂ (congrArg toMatrix h) 0 2,
    by simpa using congrFun₂ (congrArg toMatrix h) 1 2⟩

@[simp, grind =]
theorem symmFinThree_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    symmFinThree x₁ y₁ z₁ = symmFinThree x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨symmFinThree_injective, fun ⟨hx, hy, hz⟩ ↦ by subst hx hy hz; rfl⟩

/-- Every standardized matrix `X : Matrix.SymmFrobenius (Fin 3)` is uniquely represented as
`symmFinThree (X.toMatrix 0 1) (X.toMatrix 0 2) (X.toMatrix 1 2)`. -/
theorem eq_symmFinThree_of_isStandardized {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X.toMatrix.IsStandardized) :
    X = symmFinThree (X.toMatrix 0 1) (X.toMatrix 0 2) (X.toMatrix 1 2) := by
  ext i j
  have h10 := X.toMatrix_apply_comm 1 0
  have h20 := X.toMatrix_apply_comm 2 0
  have h21 := X.toMatrix_apply_comm 2 1
  fin_cases i <;> fin_cases j <;> simp [hX 0, hX 1, hX 2, h10, h20, h21]

/-- The `3 × 3` identity matrix `one 3` equals `symmFinThree 0 0 0`. -/
theorem one_three_eq_symmFinThree : one 3 = symmFinThree 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `3 × 3` all-ones matrix `allOnes 3` equals `symmFinThree 1 1 1`. -/
theorem allOnes_three_eq_symmFinThree : allOnes 3 = symmFinThree 1 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The signed rank-one matrix `signedRankOneFinThree` equals `symmFinThree (-1) (-1) 1`. -/
theorem signedRankOneFinThree_eq_symmFinThree :
    signedRankOneFinThree = symmFinThree (-1) (-1) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `Fin 3` equicorrelation matrix `equicorrFinThree` equals
`symmFinThree (-1 / 2) (-1 / 2) (-1 / 2)`. -/
theorem equicorrFinThree_eq_symmFinThree :
    equicorrFinThree = symmFinThree (-1 / 2) (-1 / 2) (-1 / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma half_add_symmFinThree (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    (1 / 2 : ℝ) • (symmFinThree x₁ y₁ z₁ + symmFinThree x₂ y₂ z₂) =
      symmFinThree ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) ((z₁ + z₂) / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma symmFinThree_sq_eq_diagonal_mul_iff (x y z : ℝ) (d : Fin 3 → ℝ) :
    (symmFinThree x y z).toMatrix ^ 2 = Matrix.diagonal d * (symmFinThree x y z).toMatrix ↔
      1 + x ^ 2 + y ^ 2 = d 0 ∧ 1 + x ^ 2 + z ^ 2 = d 1 ∧ 1 + y ^ 2 + z ^ 2 = d 2 ∧
        2 * x + y * z = d 0 * x ∧ 2 * x + y * z = d 1 * x ∧
        2 * y + x * z = d 0 * y ∧ 2 * y + x * z = d 2 * y ∧
        2 * z + x * y = d 1 * z ∧ 2 * z + x * y = d 2 * z := by
  rw [← Matrix.ext_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h11, h22, h01, h10, h02, h20, h12, h21⟩ i j ↦ ?_⟩
  · have e (i j : Fin 3) := h i j
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three] at e
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have r := e 0 0; norm_num at r; linear_combination r
    · have r := e 1 1; norm_num at r; linear_combination r
    · have r := e 2 2; norm_num at r; linear_combination r
    · have r := e 0 1; norm_num at r; linear_combination r
    · have r := e 1 0; norm_num at r; linear_combination r
    · have r := e 0 2; norm_num at r; linear_combination r
    · have r := e 2 0; norm_num at r; linear_combination r
    · have r := e 1 2; norm_num at r; linear_combination r
    · have r := e 2 1; norm_num at r; linear_combination r
  · rw [sq, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num
    · linear_combination h00
    · linear_combination h01
    · linear_combination h02
    · linear_combination h10
    · linear_combination h11
    · linear_combination h12
    · linear_combination h20
    · linear_combination h21
    · linear_combination h22

/-- Counterexample to the inverted diagonal factor `D = (1 / 3) I` for `signedRankOneFinThree`:
`signedRankOneFinThree` belongs to `elliptope 3` and is block-irreducible, while
`signedRankOneFinThree.toMatrix ^ 2 ≠ Matrix.diagonal (fun _ ↦ 1 / 3) *
signedRankOneFinThree.toMatrix`. -/
theorem signedRankOneFinThree_sq_ne_one_third_diagonal_mul :
    signedRankOneFinThree ∈ elliptope 3 ∧
      signedRankOneFinThree.toMatrix.IsBlockIrreducible ∧
      signedRankOneFinThree.toMatrix ^ 2 ≠
        Matrix.diagonal (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) * signedRankOneFinThree.toMatrix := by
  have hV := isConvexVertex_elliptope_signedRankOneFinThree
  refine ⟨hV.mem, isBlockIrreducible_of_isConvexVertex_elliptope (by decide) hV, ?_⟩
  rw [ne_eq, signedRankOneFinThree_eq_symmFinThree, symmFinThree_sq_eq_diagonal_mul_iff]
  norm_num

/-- Repaired scalar diagonal-eigenmatrix identity for `signedRankOneFinThree`:
`signedRankOneFinThree.toMatrix ^ 2 = Matrix.diagonal (fun _ ↦ 3) *
signedRankOneFinThree.toMatrix` with `Matrix.diagonal (fun _ ↦ 3) = (3 : ℝ) • 1`. -/
theorem signedRankOneFinThree_sq_eq_three_diagonal_mul :
    signedRankOneFinThree.toMatrix ^ 2 =
        Matrix.diagonal (fun _ : Fin 3 ↦ (3 : ℝ)) * signedRankOneFinThree.toMatrix ∧
      Matrix.diagonal (fun _ : Fin 3 ↦ (3 : ℝ)) = (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨?_, by ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]⟩
  rw [signedRankOneFinThree_eq_symmFinThree, symmFinThree_sq_eq_diagonal_mul_iff]
  norm_num

/-- The reducible block-diagonal matrix `symmFinThree 0 0 1` (`diag(1, J_2)`) belongs to
`elliptope 3`. -/
theorem symmFinThree_zero_zero_one_mem_elliptope : symmFinThree 0 0 1 ∈ elliptope 3 := by
  have hmid : symmFinThree 0 0 1 =
      (1 / 2 : ℝ) • signedRankOneFinThree + (1 / 2 : ℝ) • allOnes 3 := by
    rw [← smul_add, signedRankOneFinThree_eq_symmFinThree, allOnes_three_eq_symmFinThree,
      half_add_symmFinThree]
    norm_num
  rw [hmid]
  exact convex_elliptope 3 isConvexVertex_elliptope_signedRankOneFinThree.mem
    (allOnes_mem_elliptope 3) (by positivity) (by positivity) (by norm_num)

/-- The block-diagonal matrix `symmFinThree 0 0 1` (`diag(1, J_2)`) is not block-irreducible. -/
theorem not_isBlockIrreducible_symmFinThree_zero_zero_one :
    ¬ (symmFinThree 0 0 1).toMatrix.IsBlockIrreducible := by
  rw [Matrix.isBlockIrreducible_iff_not_exists_partition]
  refine fun h ↦ h ⟨{0}, {1, 2}, ⟨0, rfl⟩, ⟨1, by simp⟩, by simp,
    by ext i; fin_cases i <;> simp, ?_⟩
  rintro i rfl j (rfl | rfl) <;> simp

/-- Counterexample to the inverted diagonal factor `D = diag(1, 1/2, 1/2)` for
`symmFinThree 0 0 1`: `(symmFinThree 0 0 1).toMatrix ^ 2 ≠ Matrix.diagonal ![1, 1/2, 1/2] *
(symmFinThree 0 0 1).toMatrix`. -/
theorem symmFinThree_zero_zero_one_sq_ne_inv_diagonal_mul :
    (symmFinThree 0 0 1).toMatrix ^ 2 ≠
      Matrix.diagonal ![1, (1 / 2 : ℝ), 1 / 2] * (symmFinThree 0 0 1).toMatrix := by
  rw [ne_eq, symmFinThree_sq_eq_diagonal_mul_iff]
  norm_num

/-- Repaired diagonal-eigenmatrix identity for `symmFinThree 0 0 1`:
`(symmFinThree 0 0 1).toMatrix ^ 2 = Matrix.diagonal ![1, 2, 2] * (symmFinThree 0 0 1).toMatrix`. -/
theorem symmFinThree_zero_zero_one_sq_eq_diagonal_mul :
    (symmFinThree 0 0 1).toMatrix ^ 2 =
      Matrix.diagonal ![1, (2 : ℝ), 2] * (symmFinThree 0 0 1).toMatrix := by
  rw [symmFinThree_sq_eq_diagonal_mul_iff]
  norm_num

/-- The diagonal entry vector `![1, 2, 2] : Fin 3 → ℝ` in
`symmFinThree_zero_zero_one_sq_eq_diagonal_mul` is not constant. -/
theorem not_exists_const_one_two_two :
    ¬ ∃ γ : ℝ, (![1, (2 : ℝ), 2] : Fin 3 → ℝ) = fun _ ↦ γ := by
  rintro ⟨γ, hγ⟩
  have h0 := congrFun hγ 0
  have h1 := congrFun hγ 1
  simp at h0 h1
  linarith

end SymmFinThreeAndInlineExamples

/-! ### 2. Complete classification of fixed points in `elliptope 3` -/

section ElliptopeThreeClassification

private def signFlip (s : Fin 3 → ℝ) (X : Matrix.SymmFrobenius (Fin 3)) :
    Matrix.SymmFrobenius (Fin 3) :=
  ofIsSymm (Matrix.diagonal s * X.toMatrix * Matrix.diagonal s) (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      X.transpose_toMatrix, Matrix.mul_assoc])

private lemma toMatrix_signFlip_apply (s : Fin 3 → ℝ) (X : Matrix.SymmFrobenius (Fin 3))
    (i j : Fin 3) :
    (signFlip s X).toMatrix i j = s i * X.toMatrix i j * s j := by
  simp [signFlip, Matrix.diagonal_mul, Matrix.mul_diagonal]

private lemma diagonal_mul_self_of_sign {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Matrix.diagonal s * Matrix.diagonal s = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin 3) (α := ℝ) with i
  rcases hs i with hi | hi <;> simp [hi]

private lemma signFlip_signFlip {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (X : Matrix.SymmFrobenius (Fin 3)) :
    signFlip s (signFlip s X) = X := by
  apply toMatrix_injective
  change Matrix.diagonal s * (Matrix.diagonal s * X.toMatrix * Matrix.diagonal s) *
    Matrix.diagonal s = X.toMatrix
  calc Matrix.diagonal s * (Matrix.diagonal s * X.toMatrix * Matrix.diagonal s) * Matrix.diagonal s
      = (Matrix.diagonal s * Matrix.diagonal s) * X.toMatrix *
          (Matrix.diagonal s * Matrix.diagonal s) := by simp only [Matrix.mul_assoc]
    _ = X.toMatrix := by rw [diagonal_mul_self_of_sign hs, Matrix.one_mul, Matrix.mul_one]

private lemma signFlip_injective {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Function.Injective (signFlip s) :=
  Function.LeftInverse.injective (signFlip_signFlip hs)

private lemma signFlip_add (s : Fin 3 → ℝ) (X Y : Matrix.SymmFrobenius (Fin 3)) :
    signFlip s (X + Y) = signFlip s X + signFlip s Y := by
  ext i j; simp [toMatrix_signFlip_apply]; ring

private lemma signFlip_smul (s : Fin 3 → ℝ) (c : ℝ) (X : Matrix.SymmFrobenius (Fin 3)) :
    signFlip s (c • X) = c • signFlip s X := by
  ext i j; simp [toMatrix_signFlip_apply]; ring

private lemma signFlip_sum {ι : Type*} (s : Fin 3 → ℝ) (I : Finset ι)
    (f : ι → Matrix.SymmFrobenius (Fin 3)) :
    signFlip s (∑ k ∈ I, f k) = ∑ k ∈ I, signFlip s (f k) := by
  classical
  induction I using Finset.induction_on with
  | empty => ext i j; simp [toMatrix_signFlip_apply]
  | insert a I ha ih => rw [Finset.sum_insert ha, signFlip_add, ih, Finset.sum_insert ha]

private lemma inner_signFlip_left (s : Fin 3 → ℝ) (X Y : Matrix.SymmFrobenius (Fin 3)) :
    ⟪signFlip s X, Y⟫_ℝ = ⟪X, signFlip s Y⟫_ℝ := by
  rw [inner_eq_sum, inner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [toMatrix_signFlip_apply]; ring

private lemma signFlip_mem_elliptope_iff {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {X : Matrix.SymmFrobenius (Fin 3)} :
    signFlip s X ∈ elliptope 3 ↔ X ∈ elliptope 3 := by
  have hm : ∀ {Z : Matrix.SymmFrobenius (Fin 3)}, Z ∈ elliptope 3 → signFlip s Z ∈ elliptope 3 := by
    intro Z hZ
    rw [mem_elliptope_iff_posSemidef_and_isStandardized]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hDT : (Matrix.diagonal s)ᴴ = Matrix.diagonal s := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.diagonal]
        · simp [Matrix.diagonal, hij, Ne.symm hij]
      have hd : (signFlip s Z).toMatrix =
          Matrix.diagonal s * Z.toMatrix * (Matrix.diagonal s)ᴴ := by
        rw [hDT]; rfl
      rw [hd]
      exact hZ.1.mul_mul_conjTranspose_same (Matrix.diagonal s)
    · rw [toMatrix_signFlip_apply, hZ.2 i]
      rcases hs i with hi | hi <;> simp [hi]
  exact ⟨fun h ↦ signFlip_signFlip hs X ▸ hm h, hm⟩

private lemma isBlockIrreducible_signFlip_iff {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {X : Matrix.SymmFrobenius (Fin 3)} :
    (signFlip s X).toMatrix.IsBlockIrreducible ↔ X.toMatrix.IsBlockIrreducible := by
  have hzero : ∀ i j, (signFlip s X).toMatrix i j = 0 ↔ X.toMatrix i j = 0 := fun i j ↦ by
    rw [toMatrix_signFlip_apply]
    have hsi : s i ≠ 0 := by rcases hs i with h | h <;> simp [h]
    have hsj : s j ≠ 0 := by rcases hs j with h | h <;> simp [h]
    simp [hsi, hsj]
  simp only [Matrix.isBlockIrreducible_iff_not_exists_partition, hzero]

private lemma rank_signFlip {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (X : Matrix.SymmFrobenius (Fin 3)) :
    (signFlip s X).toMatrix.rank = X.toMatrix.rank := by
  have hle : ∀ Y : Matrix.SymmFrobenius (Fin 3),
      (signFlip s Y).toMatrix.rank ≤ Y.toMatrix.rank := fun Y ↦ by
    have hd : (signFlip s Y).toMatrix = Matrix.diagonal s * Y.toMatrix * Matrix.diagonal s := rfl
    rw [hd]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm (hle X) (by simpa [signFlip_signFlip hs X] using hle (signFlip s X))

private lemma posDef_signFlip {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {X : Matrix.SymmFrobenius (Fin 3)} (hX : X.toMatrix.PosDef) :
    (signFlip s X).toMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (signFlip s X).isHermitian_toMatrix fun x hx ↦ ?_
  let y : Fin 3 → ℝ := fun i ↦ s i * x i
  have hy : y ≠ 0 := fun h0 ↦ hx <| funext fun i ↦ by
    have hsi : s i ≠ 0 := by rcases hs i with h | h <;> simp [h]
    exact (mul_eq_zero.mp (congrFun h0 i)).resolve_left hsi
  have heq : star x ⬝ᵥ ((signFlip s X).toMatrix *ᵥ x) = star y ⬝ᵥ (X.toMatrix *ᵥ y) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, toMatrix_signFlip_apply, y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact hX.dotProduct_mulVec_pos hy

private lemma mem_extremePoints_signFlip_iff {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {X : Matrix.SymmFrobenius (Fin 3)} :
    signFlip s X ∈ (elliptope 3).extremePoints ℝ ↔ X ∈ (elliptope 3).extremePoints ℝ := by
  have hm : ∀ {Z : Matrix.SymmFrobenius (Fin 3)},
      Z ∈ (elliptope 3).extremePoints ℝ → signFlip s Z ∈ (elliptope 3).extremePoints ℝ := by
    intro Z hZ
    rw [_root_.mem_extremePoints] at hZ ⊢
    refine ⟨(signFlip_mem_elliptope_iff hs).mpr hZ.1, fun Y₁ hY₁ Y₂ hY₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hseg' : Z ∈ openSegment ℝ (signFlip s Y₁) (signFlip s Y₂) :=
      ⟨a, b, ha, hb, hab, by
        have h := congrArg (signFlip s) hcomb
        rwa [signFlip_add, signFlip_smul, signFlip_smul, signFlip_signFlip hs] at h⟩
    obtain ⟨h₁, h₂⟩ := hZ.2 (signFlip s Y₁) ((signFlip_mem_elliptope_iff hs).mpr hY₁)
      (signFlip s Y₂) ((signFlip_mem_elliptope_iff hs).mpr hY₂) hseg'
    exact ⟨by simpa [signFlip_signFlip hs] using congrArg (signFlip s) h₁,
      by simpa [signFlip_signFlip hs] using congrArg (signFlip s) h₂⟩
  exact ⟨fun h ↦ signFlip_signFlip hs X ▸ hm h, hm⟩

private lemma isRegularExtremePt_signFlip_iff {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {X : Matrix.SymmFrobenius (Fin 3)} :
    Optimization.IsRegularExtremePt (elliptope 3) (signFlip s X) ↔
      Optimization.IsRegularExtremePt (elliptope 3) X := by
  rw [isRegularExtremePt_elliptope_iff, isRegularExtremePt_elliptope_iff,
    mem_extremePoints_signFlip_iff hs]
  refine and_congr_right fun _ ↦ ?_
  have h1 := (signFlip s X).toMatrix.mulVecLin.finrank_range_add_finrank_ker
  have h2 := X.toMatrix.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at h1 h2
  change (signFlip s X).toMatrix.rank +
    Module.finrank ℝ (LinearMap.ker (signFlip s X).toMatrix.mulVecLin) = 3 at h1
  change X.toMatrix.rank + Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = 3 at h2
  rw [rank_signFlip hs X] at h1
  omega

private lemma mem_linOptSet_signFlip_iff {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {M Y : Matrix.SymmFrobenius (Fin 3)} :
    Y ∈ Optimization.linOptSet (elliptope 3) (signFlip s M) ↔
      signFlip s Y ∈ Optimization.linOptSet (elliptope 3) M := by
  rw [Optimization.mem_linOptSet_iff, Optimization.mem_linOptSet_iff,
    ← signFlip_mem_elliptope_iff hs (X := Y)]
  refine and_congr_right fun _ ↦ ⟨fun h Z hZ ↦ ?_, fun h Z hZ ↦ ?_⟩
  · have h' := h (signFlip s Z) ((signFlip_mem_elliptope_iff hs).mpr hZ)
    rwa [inner_signFlip_left, inner_signFlip_left, signFlip_signFlip hs] at h'
  · rw [inner_signFlip_left, inner_signFlip_left]
    exact h (signFlip s Z) ((signFlip_mem_elliptope_iff hs).mpr hZ)

private lemma isLinOptFixedPt_signFlip_iff {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {X : Matrix.SymmFrobenius (Fin 3)} :
    IsLinOptFixedPt (elliptope 3) (signFlip s X) ↔
      IsLinOptFixedPt (elliptope 3) X := by
  rw [isLinOptFixedPt_iff, isLinOptFixedPt_iff,
    mem_linOptSet_signFlip_iff hs, signFlip_signFlip hs]

private lemma rank_eq_two_of_ker_eq_span {X : Matrix.SymmFrobenius (Fin 3)} {u : Fin 3 → ℝ}
    (hu : u ≠ 0) (hker : ∀ w, X.toMatrix *ᵥ w = 0 ↔ ∃ c : ℝ, c • u = w) :
    X.toMatrix.rank = 2 := by
  have hspan : LinearMap.ker X.toMatrix.mulVecLin = Submodule.span ℝ {u} := by
    ext w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    exact hker w
  have hfin : Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = 1 := by
    rw [hspan]; exact finrank_span_singleton hu
  have hrn := X.toMatrix.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  change X.toMatrix.rank + Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = 3 at hrn
  omega

/-- The `4`-element `Finset` of geometric vertices (irreducible rank-`1` fixed points) of
`elliptope 3`. -/
noncomputable def l3VertexSet : Finset (Matrix.SymmFrobenius (Fin 3)) :=
  (show ({symmFinThree (-1) (-1) 1, symmFinThree (-1) 1 (-1),
    symmFinThree 1 (-1) (-1), symmFinThree 1 1 1} :
      Set (Matrix.SymmFrobenius (Fin 3))).Finite by simp).toFinset

/-- Definitional unfolding of `Papers.arxiv_2012_02213.l3VertexSet`. -/
theorem l3VertexSet_def :
    l3VertexSet =
      (show ({symmFinThree (-1) (-1) 1, symmFinThree (-1) 1 (-1),
        symmFinThree 1 (-1) (-1), symmFinThree 1 1 1} :
          Set (Matrix.SymmFrobenius (Fin 3))).Finite by simp).toFinset :=
  rfl

@[simp, grind =]
theorem mem_l3VertexSet_iff {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ l3VertexSet ↔
      X = symmFinThree (-1) (-1) 1 ∨ X = symmFinThree (-1) 1 (-1) ∨
        X = symmFinThree 1 (-1) (-1) ∨ X = symmFinThree 1 1 1 := by
  simp [l3VertexSet]

/-- `l3VertexSet` has cardinality `4`. -/
theorem card_l3VertexSet : l3VertexSet.card = 4 := by
  classical
  have heq : l3VertexSet = {symmFinThree (-1) (-1) 1, symmFinThree (-1) 1 (-1),
      symmFinThree 1 (-1) (-1), symmFinThree 1 1 1} := by ext X; simp [mem_l3VertexSet_iff]
  rw [heq]
  repeat rw [Finset.card_insert_of_notMem (by norm_num [symmFinThree_inj])]
  simp

/-- Membership in `l3VertexSet` is equivalent to `Optimization.IsConvexVertex (elliptope 3) X`. -/
theorem mem_l3VertexSet_iff_isConvexVertex {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ l3VertexSet ↔ Optimization.IsConvexVertex (elliptope 3) X := by
  rw [mem_l3VertexSet_iff, isConvexVertex_elliptope_iff_exists_sign_outerSelf]
  refine ⟨?_, fun ⟨s, hs, hX⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨![1, -1, -1], fun i ↦ by fin_cases i <;> simp, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · refine ⟨![1, -1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · refine ⟨![1, 1, -1], fun i ↦ by fin_cases i <;> simp, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · refine ⟨![1, 1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hstd : X.toMatrix.IsStandardized := fun i ↦ by
      rw [hX, toMatrix_outerSelf_apply]
      rcases hs i with hi | hi <;> simp [hi]
    rw [eq_symmFinThree_of_isStandardized hstd]
    simp only [hX, toMatrix_outerSelf_apply, symmFinThree_inj]
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
      simp [h0, h1, h2]

/-- Every element of `l3VertexSet` is block-irreducible. -/
theorem isBlockIrreducible_of_mem_l3VertexSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3VertexSet) : X.toMatrix.IsBlockIrreducible :=
  isBlockIrreducible_of_isConvexVertex_elliptope (by decide)
    (mem_l3VertexSet_iff_isConvexVertex.mp hX)

/-- Every element of `l3VertexSet` has rank `1`. -/
theorem rank_eq_one_of_mem_l3VertexSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3VertexSet) : X.toMatrix.rank = 1 :=
  ((isConvexVertex_elliptope_iff_mem_and_rank_eq_one (by decide)).mp
    (mem_l3VertexSet_iff_isConvexVertex.mp hX)).2

/-- Every element of `l3VertexSet` is a fixed point of iterated linear optimization on
`elliptope 3`. -/
theorem isLinOptFixedPt_of_mem_l3VertexSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3VertexSet) : IsLinOptFixedPt (elliptope 3) X :=
  isLinOptFixedPt_iff_mem_convexNormalCone.mpr
    (ball_subset_convexNormalCone_of_isConvexVertex_elliptope
      (mem_l3VertexSet_iff_isConvexVertex.mp hX) (Metric.mem_ball_self zero_lt_one))

private lemma signFlip_mem_l3VertexSet {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {V : Matrix.SymmFrobenius (Fin 3)} (hV : V ∈ l3VertexSet) :
    signFlip s V ∈ l3VertexSet := by
  rw [mem_l3VertexSet_iff_isConvexVertex, isConvexVertex_elliptope_iff_exists_sign_outerSelf]
    at hV ⊢
  obtain ⟨t, ht, rfl⟩ := hV
  refine ⟨fun i ↦ s i * t i, fun i ↦ ?_, ?_⟩
  · rcases hs i with hi | hi <;> rcases ht i with hti | hti <;> simp [hi, hti]
  · ext i j; simp only [toMatrix_signFlip_apply, toMatrix_outerSelf_apply]; ring

/-- The `6`-element `Finset` of reducible rank-`2` fixed points (edge midpoints) of `elliptope 3`.
-/
noncomputable def l3ReducibleRankTwoSet : Finset (Matrix.SymmFrobenius (Fin 3)) :=
  (show ({symmFinThree 1 0 0, symmFinThree (-1) 0 0, symmFinThree 0 1 0,
    symmFinThree 0 (-1) 0, symmFinThree 0 0 1, symmFinThree 0 0 (-1)} :
      Set (Matrix.SymmFrobenius (Fin 3))).Finite by simp).toFinset

/-- Definitional unfolding of `Papers.arxiv_2012_02213.l3ReducibleRankTwoSet`. -/
theorem l3ReducibleRankTwoSet_def :
    l3ReducibleRankTwoSet =
      (show ({symmFinThree 1 0 0, symmFinThree (-1) 0 0, symmFinThree 0 1 0,
        symmFinThree 0 (-1) 0, symmFinThree 0 0 1, symmFinThree 0 0 (-1)} :
          Set (Matrix.SymmFrobenius (Fin 3))).Finite by simp).toFinset :=
  rfl

@[simp, grind =]
theorem mem_l3ReducibleRankTwoSet_iff {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ l3ReducibleRankTwoSet ↔
      X = symmFinThree 1 0 0 ∨ X = symmFinThree (-1) 0 0 ∨ X = symmFinThree 0 1 0 ∨
        X = symmFinThree 0 (-1) 0 ∨ X = symmFinThree 0 0 1 ∨ X = symmFinThree 0 0 (-1) := by
  simp [l3ReducibleRankTwoSet]

/-- `l3ReducibleRankTwoSet` has cardinality `6`. -/
theorem card_l3ReducibleRankTwoSet : l3ReducibleRankTwoSet.card = 6 := by
  classical
  have heq : l3ReducibleRankTwoSet = {symmFinThree 1 0 0, symmFinThree (-1) 0 0,
      symmFinThree 0 1 0, symmFinThree 0 (-1) 0, symmFinThree 0 0 1, symmFinThree 0 0 (-1)} := by
    ext X; simp [mem_l3ReducibleRankTwoSet_iff]
  rw [heq]
  repeat rw [Finset.card_insert_of_notMem (by norm_num [symmFinThree_inj])]
  simp

/-- Every matrix in `l3ReducibleRankTwoSet` is the midpoint `(1 / 2) • (V₁ + V₂)` of two distinct
vertices `V₁, V₂ ∈ l3VertexSet`. -/
theorem exists_vertex_midpoint_of_mem_l3ReducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3ReducibleRankTwoSet) :
    ∃ V₁ ∈ l3VertexSet, ∃ V₂ ∈ l3VertexSet, V₁ ≠ V₂ ∧ X = (1 / 2 : ℝ) • (V₁ + V₂) := by
  rcases mem_l3ReducibleRankTwoSet_iff.mp hX with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨symmFinThree 1 1 1, by simp, symmFinThree 1 (-1) (-1), by simp,
      by norm_num [symmFinThree_inj], by rw [half_add_symmFinThree]; norm_num⟩
  · exact ⟨symmFinThree (-1) (-1) 1, by simp, symmFinThree (-1) 1 (-1), by simp,
      by norm_num [symmFinThree_inj], by rw [half_add_symmFinThree]; norm_num⟩
  · exact ⟨symmFinThree 1 1 1, by simp, symmFinThree (-1) 1 (-1), by simp,
      by norm_num [symmFinThree_inj], by rw [half_add_symmFinThree]; norm_num⟩
  · exact ⟨symmFinThree (-1) (-1) 1, by simp, symmFinThree 1 (-1) (-1), by simp,
      by norm_num [symmFinThree_inj], by rw [half_add_symmFinThree]; norm_num⟩
  · exact ⟨symmFinThree 1 1 1, by simp, symmFinThree (-1) (-1) 1, by simp,
      by norm_num [symmFinThree_inj], by rw [half_add_symmFinThree]; norm_num⟩
  · exact ⟨symmFinThree (-1) 1 (-1), by simp, symmFinThree 1 (-1) (-1), by simp,
      by norm_num [symmFinThree_inj], by rw [half_add_symmFinThree]; norm_num⟩

/-- Every element of `l3ReducibleRankTwoSet` belongs to `elliptope 3`. -/
theorem mem_elliptope_of_mem_l3ReducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3ReducibleRankTwoSet) : X ∈ elliptope 3 := by
  obtain ⟨V₁, hV₁, V₂, hV₂, _, rfl⟩ := exists_vertex_midpoint_of_mem_l3ReducibleRankTwoSet hX
  rw [smul_add]
  exact convex_elliptope 3 (mem_l3VertexSet_iff_isConvexVertex.mp hV₁).mem
    (mem_l3VertexSet_iff_isConvexVertex.mp hV₂).mem (by positivity) (by positivity) (by norm_num)

/-- No element of `l3ReducibleRankTwoSet` is block-irreducible. -/
theorem not_isBlockIrreducible_of_mem_l3ReducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3ReducibleRankTwoSet) : ¬ X.toMatrix.IsBlockIrreducible := by
  rcases mem_l3ReducibleRankTwoSet_iff.mp hX with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Matrix.isBlockIrreducible_iff_not_exists_partition]
    refine fun h ↦ h ⟨{2}, {0, 1}, ⟨2, rfl⟩, ⟨0, by simp⟩, by simp,
      by ext i; fin_cases i <;> simp, by rintro i rfl j (rfl | rfl) <;> simp⟩
  · rw [Matrix.isBlockIrreducible_iff_not_exists_partition]
    refine fun h ↦ h ⟨{2}, {0, 1}, ⟨2, rfl⟩, ⟨0, by simp⟩, by simp,
      by ext i; fin_cases i <;> simp, by rintro i rfl j (rfl | rfl) <;> simp⟩
  · rw [Matrix.isBlockIrreducible_iff_not_exists_partition]
    refine fun h ↦ h ⟨{1}, {0, 2}, ⟨1, rfl⟩, ⟨0, by simp⟩, by simp,
      by ext i; fin_cases i <;> simp, by rintro i rfl j (rfl | rfl) <;> simp⟩
  · rw [Matrix.isBlockIrreducible_iff_not_exists_partition]
    refine fun h ↦ h ⟨{1}, {0, 2}, ⟨1, rfl⟩, ⟨0, by simp⟩, by simp,
      by ext i; fin_cases i <;> simp, by rintro i rfl j (rfl | rfl) <;> simp⟩
  · exact not_isBlockIrreducible_symmFinThree_zero_zero_one
  · rw [Matrix.isBlockIrreducible_iff_not_exists_partition]
    refine fun h ↦ h ⟨{0}, {1, 2}, ⟨0, rfl⟩, ⟨1, by simp⟩, by simp,
      by ext i; fin_cases i <;> simp, by rintro i rfl j (rfl | rfl) <;> simp⟩

/-- Every element of `l3ReducibleRankTwoSet` has rank `2`. -/
theorem rank_eq_two_of_mem_l3ReducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3ReducibleRankTwoSet) : X.toMatrix.rank = 2 := by
  have hmv (a b c : ℝ) (w : Fin 3 → ℝ) :
      (symmFinThree a b c).toMatrix *ᵥ w =
        ![w 0 + a * w 1 + b * w 2, a * w 0 + w 1 + c * w 2, b * w 0 + c * w 1 + w 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rcases mem_l3ReducibleRankTwoSet_iff.mp hX with rfl | rfl | rfl | rfl | rfl | rfl
  · refine rank_eq_two_of_ker_eq_span (u := ![1, -1, 0]) (fun h ↦ one_ne_zero (congrFun h 0))
      fun w ↦ ⟨fun hw ↦ ⟨w 0, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · rw [hmv] at hw; have h0 := congrFun hw 0; have h2 := congrFun hw 2; simp at h0 h2
      ext i; fin_cases i <;> simp <;> linarith
    · subst ht; rw [hmv]; ext i; fin_cases i <;> simp
  · refine rank_eq_two_of_ker_eq_span (u := ![1, 1, 0]) (fun h ↦ one_ne_zero (congrFun h 0))
      fun w ↦ ⟨fun hw ↦ ⟨w 0, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · rw [hmv] at hw; have h0 := congrFun hw 0; have h2 := congrFun hw 2; simp at h0 h2
      ext i; fin_cases i <;> simp <;> linarith
    · subst ht; rw [hmv]; ext i; fin_cases i <;> simp
  · refine rank_eq_two_of_ker_eq_span (u := ![1, 0, -1]) (fun h ↦ one_ne_zero (congrFun h 0))
      fun w ↦ ⟨fun hw ↦ ⟨w 0, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · rw [hmv] at hw; have h0 := congrFun hw 0; have h1 := congrFun hw 1; simp at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    · subst ht; rw [hmv]; ext i; fin_cases i <;> simp
  · refine rank_eq_two_of_ker_eq_span (u := ![1, 0, 1]) (fun h ↦ one_ne_zero (congrFun h 0))
      fun w ↦ ⟨fun hw ↦ ⟨w 0, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · rw [hmv] at hw; have h0 := congrFun hw 0; have h1 := congrFun hw 1; simp at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    · subst ht; rw [hmv]; ext i; fin_cases i <;> simp
  · refine rank_eq_two_of_ker_eq_span (u := ![0, 1, -1]) (fun h ↦ one_ne_zero (congrFun h 1))
      fun w ↦ ⟨fun hw ↦ ⟨w 1, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · rw [hmv] at hw; have h0 := congrFun hw 0; have h1 := congrFun hw 1; simp at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    · subst ht; rw [hmv]; ext i; fin_cases i <;> simp
  · refine rank_eq_two_of_ker_eq_span (u := ![0, 1, 1]) (fun h ↦ one_ne_zero (congrFun h 1))
      fun w ↦ ⟨fun hw ↦ ⟨w 1, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · rw [hmv] at hw; have h0 := congrFun hw 0; have h1 := congrFun hw 1; simp at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    · subst ht; rw [hmv]; ext i; fin_cases i <;> simp

/-- Every element of `l3ReducibleRankTwoSet` is a fixed point of iterated linear optimization on
`elliptope 3`. -/
theorem isLinOptFixedPt_of_mem_l3ReducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3ReducibleRankTwoSet) : IsLinOptFixedPt (elliptope 3) X := by
  rw [isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul
    (mem_elliptope_of_mem_l3ReducibleRankTwoSet hX)]
  rcases mem_l3ReducibleRankTwoSet_iff.mp hX with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨![2, 2, 1], (symmFinThree_sq_eq_diagonal_mul_iff _ _ _ _).mpr (by norm_num)⟩
  · exact ⟨![2, 2, 1], (symmFinThree_sq_eq_diagonal_mul_iff _ _ _ _).mpr (by norm_num)⟩
  · exact ⟨![2, 1, 2], (symmFinThree_sq_eq_diagonal_mul_iff _ _ _ _).mpr (by norm_num)⟩
  · exact ⟨![2, 1, 2], (symmFinThree_sq_eq_diagonal_mul_iff _ _ _ _).mpr (by norm_num)⟩
  · exact ⟨![1, 2, 2], symmFinThree_zero_zero_one_sq_eq_diagonal_mul⟩
  · exact ⟨![1, 2, 2], (symmFinThree_sq_eq_diagonal_mul_iff _ _ _ _).mpr (by norm_num)⟩

/-- The `4`-element `Finset` of irreducible rank-`2` fixed points (regular extreme points on the
puffed faces) of `elliptope 3`. -/
noncomputable def l3IrreducibleRankTwoSet : Finset (Matrix.SymmFrobenius (Fin 3)) :=
  (show ({symmFinThree (-1 / 2) (-1 / 2) (-1 / 2), symmFinThree (-1 / 2) (1 / 2) (1 / 2),
    symmFinThree (1 / 2) (-1 / 2) (1 / 2), symmFinThree (1 / 2) (1 / 2) (-1 / 2)} :
      Set (Matrix.SymmFrobenius (Fin 3))).Finite by simp).toFinset

/-- Definitional unfolding of `Papers.arxiv_2012_02213.l3IrreducibleRankTwoSet`. -/
theorem l3IrreducibleRankTwoSet_def :
    l3IrreducibleRankTwoSet =
      (show ({symmFinThree (-1 / 2) (-1 / 2) (-1 / 2), symmFinThree (-1 / 2) (1 / 2) (1 / 2),
        symmFinThree (1 / 2) (-1 / 2) (1 / 2), symmFinThree (1 / 2) (1 / 2) (-1 / 2)} :
          Set (Matrix.SymmFrobenius (Fin 3))).Finite by simp).toFinset :=
  rfl

@[simp, grind =]
theorem mem_l3IrreducibleRankTwoSet_iff {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ l3IrreducibleRankTwoSet ↔
      X = symmFinThree (-1 / 2) (-1 / 2) (-1 / 2) ∨ X = symmFinThree (-1 / 2) (1 / 2) (1 / 2) ∨
        X = symmFinThree (1 / 2) (-1 / 2) (1 / 2) ∨ X = symmFinThree (1 / 2) (1 / 2) (-1 / 2) := by
  simp [l3IrreducibleRankTwoSet]

/-- `l3IrreducibleRankTwoSet` has cardinality `4`. -/
theorem card_l3IrreducibleRankTwoSet : l3IrreducibleRankTwoSet.card = 4 := by
  classical
  have heq : l3IrreducibleRankTwoSet = {symmFinThree (-1 / 2) (-1 / 2) (-1 / 2),
      symmFinThree (-1 / 2) (1 / 2) (1 / 2), symmFinThree (1 / 2) (-1 / 2) (1 / 2),
      symmFinThree (1 / 2) (1 / 2) (-1 / 2)} := by ext X; simp [mem_l3IrreducibleRankTwoSet_iff]
  rw [heq]
  repeat rw [Finset.card_insert_of_notMem (by norm_num [symmFinThree_inj])]
  simp

private lemma exists_signFlip_equicorrFinThree_of_mem_l3IrreducibleRankTwoSet
    {X : Matrix.SymmFrobenius (Fin 3)} (hX : X ∈ l3IrreducibleRankTwoSet) :
    ∃ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ X = signFlip s equicorrFinThree := by
  rcases mem_l3IrreducibleRankTwoSet_iff.mp hX with rfl | rfl | rfl | rfl
  · refine ⟨![1, 1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix_signFlip_apply] <;> ring
  · refine ⟨![1, 1, -1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix_signFlip_apply] <;> ring
  · refine ⟨![1, -1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix_signFlip_apply] <;> ring
  · refine ⟨![-1, 1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix_signFlip_apply] <;> ring

/-- Every element of `l3IrreducibleRankTwoSet` belongs to `elliptope 3`. -/
theorem mem_elliptope_of_mem_l3IrreducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3IrreducibleRankTwoSet) : X ∈ elliptope 3 := by
  obtain ⟨s, hs, rfl⟩ := exists_signFlip_equicorrFinThree_of_mem_l3IrreducibleRankTwoSet hX
  exact (signFlip_mem_elliptope_iff hs).mpr equicorrFinThree_mem_elliptope

/-- Every element of `l3IrreducibleRankTwoSet` is block-irreducible. -/
theorem isBlockIrreducible_of_mem_l3IrreducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3IrreducibleRankTwoSet) : X.toMatrix.IsBlockIrreducible := by
  obtain ⟨s, hs, rfl⟩ := exists_signFlip_equicorrFinThree_of_mem_l3IrreducibleRankTwoSet hX
  rw [isBlockIrreducible_signFlip_iff hs, Matrix.isBlockIrreducible_iff_not_exists_partition]
  rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, _, _, hzero⟩
  have hab := hzero a ha b hb
  by_cases heq : a = b <;> simp [heq] at hab

/-- Every element of `l3IrreducibleRankTwoSet` has rank `2`. -/
theorem rank_eq_two_of_mem_l3IrreducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3IrreducibleRankTwoSet) : X.toMatrix.rank = 2 := by
  obtain ⟨s, hs, rfl⟩ := exists_signFlip_equicorrFinThree_of_mem_l3IrreducibleRankTwoSet hX
  rw [rank_signFlip hs]
  have hrn := equicorrFinThree.toMatrix.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  change equicorrFinThree.toMatrix.rank +
    Module.finrank ℝ (LinearMap.ker equicorrFinThree.toMatrix.mulVecLin) = 3 at hrn
  have hk := finrank_ker_equicorrFinThree
  omega

/-- Every element of `l3IrreducibleRankTwoSet` is a regular extreme point of `elliptope 3`. -/
theorem isRegularExtremePt_of_mem_l3IrreducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3IrreducibleRankTwoSet) :
    Optimization.IsRegularExtremePt (elliptope 3) X := by
  obtain ⟨s, hs, rfl⟩ := exists_signFlip_equicorrFinThree_of_mem_l3IrreducibleRankTwoSet hX
  exact (isRegularExtremePt_signFlip_iff hs).mpr isRegularExtremePt_elliptope_equicorrFinThree

/-- Every element of `l3IrreducibleRankTwoSet` is a fixed point of iterated linear optimization on
`elliptope 3`. -/
theorem isLinOptFixedPt_of_mem_l3IrreducibleRankTwoSet {X : Matrix.SymmFrobenius (Fin 3)}
    (hX : X ∈ l3IrreducibleRankTwoSet) :
    IsLinOptFixedPt (elliptope 3) X := by
  obtain ⟨s, hs, rfl⟩ := exists_signFlip_equicorrFinThree_of_mem_l3IrreducibleRankTwoSet hX
  rw [isLinOptFixedPt_signFlip_iff hs,
    isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul equicorrFinThree_mem_elliptope]
  refine ⟨fun _ ↦ 3 / 2, ?_⟩
  rw [equicorrFinThree_eq_symmFinThree, symmFinThree_sq_eq_diagonal_mul_iff]
  norm_num

/-- Every positive-definite matrix `M ∈ elliptope d` lies in the intrinsic (relative) interior
`intrinsicInterior ℝ (elliptope d)`. -/
theorem mem_intrinsicInterior_elliptope_of_posDef {d : ℕ} {M : Matrix.SymmFrobenius (Fin d)}
    (hM : M ∈ elliptope d) (hpd : M.toMatrix.PosDef) :
    M ∈ intrinsicInterior ℝ (elliptope d) := by
  rw [mem_intrinsicInterior]
  refine ⟨⟨M, subset_affineSpan ℝ _ hM⟩, mem_interior.mpr ?_, rfl⟩
  refine ⟨(↑) ⁻¹' interior (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))),
    ?_, isOpen_interior.preimage continuous_subtype_val,
    ProperCone.mem_interior_psdCone_iff.mpr hpd⟩
  intro y hy
  have hpsd : y.1.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp (interior_subset hy)
  have hvsub : y.1 - M ∈ hollowSubmodule d := by
    rw [← direction_affineSpan_elliptope d, ← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction y.2 (subset_affineSpan ℝ _ hM)
  refine ⟨hpsd, fun i ↦ ?_⟩
  have hi := mem_hollowSubmodule_iff.mp hvsub i
  rwa [map_sub, Matrix.sub_apply, hM.2 i, sub_eq_zero] at hi

/-- Every positive-definite matrix `M ∈ elliptope d` lies outside the intrinsic (relative) boundary
`intrinsicFrontier ℝ (elliptope d)`. -/
theorem notMem_intrinsicFrontier_elliptope_of_posDef {d : ℕ} {M : Matrix.SymmFrobenius (Fin d)}
    (hM : M ∈ elliptope d) (hpd : M.toMatrix.PosDef) :
    M ∉ intrinsicFrontier ℝ (elliptope d) := by
  obtain ⟨y, hy_int, hy_eq⟩ :=
    mem_intrinsicInterior.mp (mem_intrinsicInterior_elliptope_of_posDef hM hpd)
  rw [mem_intrinsicFrontier]
  rintro ⟨z, hz_fr, hz_eq⟩
  cases Subtype.ext (hy_eq.trans hz_eq.symm)
  exact hz_fr.2 hy_int

/-- Every irreducible rank-`2` fixed point `X ∈ l3IrreducibleRankTwoSet` equals the unique linear
support maximizer `Optimization.linOptSet (elliptope 3) M = {X}` for a `3`-vertex barycenter
`M = (1 / 3 : ℝ) • ∑ V ∈ S, V` (`S ⊆ l3VertexSet`, `S.card = 3`) satisfying `M ∈ elliptope 3`,
`M.toMatrix.PosDef`, `M.toMatrix.rank = 3`, and `M ∉ intrinsicFrontier ℝ (elliptope 3)`. -/
theorem exists_three_vertex_avg_linOptSet_of_mem_l3IrreducibleRankTwoSet
    {X : Matrix.SymmFrobenius (Fin 3)} (hX : X ∈ l3IrreducibleRankTwoSet) :
    ∃ S : Finset (Matrix.SymmFrobenius (Fin 3)),
      S ⊆ l3VertexSet ∧ S.card = 3 ∧
        let M : Matrix.SymmFrobenius (Fin 3) := (1 / 3 : ℝ) • ∑ V ∈ S, V
        M ∈ elliptope 3 ∧ M.toMatrix.PosDef ∧ M.toMatrix.rank = 3 ∧
          M ∉ intrinsicFrontier ℝ (elliptope 3) ∧
          Optimization.linOptSet (elliptope 3) M = {X} := by
  classical
  obtain ⟨s, hs, rfl⟩ := exists_signFlip_equicorrFinThree_of_mem_l3IrreducibleRankTwoSet hX
  let S₀ : Finset (Matrix.SymmFrobenius (Fin 3)) :=
    {symmFinThree (-1) (-1) 1, symmFinThree (-1) 1 (-1), symmFinThree 1 (-1) (-1)}
  have hS₀_sub : S₀ ⊆ l3VertexSet := by
    intro V hV
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with rfl | rfl | rfl <;> simp
  have hS₀_card : S₀.card = 3 := by
    dsimp only [S₀]
    repeat rw [Finset.card_insert_of_notMem (by norm_num [symmFinThree_inj])]
    simp
  let M₀ : Matrix.SymmFrobenius (Fin 3) := (1 / 3 : ℝ) • ∑ V ∈ S₀, V
  have hM₀_eq : M₀ = symmFinThree (-1 / 3) (-1 / 3) (-1 / 3) := by
    dsimp only [M₀, S₀]
    repeat rw [Finset.sum_insert (by norm_num [symmFinThree_inj])]
    rw [Finset.sum_singleton]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hM₀_pd : M₀.toMatrix.PosDef := by
    rw [hM₀_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (symmFinThree _ _ _).isHermitian_toMatrix
      fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ ((symmFinThree (-1 / 3) (-1 / 3) (-1 / 3)).toMatrix *ᵥ x) =
        ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
          ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2)) / 3 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        toMatrix_symmFinThree_apply]
      norm_num; ring
    have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle; apply hx
      ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    rw [hquad]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0)]
  have hM₀_mem : M₀ ∈ elliptope 3 :=
    ⟨hM₀_pd.posSemidef, hM₀_eq ▸ isStandardized_toMatrix_symmFinThree _ _ _⟩
  have hM₀_opt : Optimization.linOptSet (elliptope 3) M₀ = {equicorrFinThree} := by
    let u : Fin 3 → ℝ := fun _ ↦ 1
    have hinner_M₀ : ∀ Z ∈ elliptope 3,
        ⟪M₀, Z⟫_ℝ = 4 - (1 / 3 : ℝ) * (u ⬝ᵥ (Z.toMatrix *ᵥ u)) := fun Z hZ ↦ by
      have h10 := Z.toMatrix_apply_comm 1 0
      have h20 := Z.toMatrix_apply_comm 2 0
      have h21 := Z.toMatrix_apply_comm 2 1
      rw [hM₀_eq, inner_eq_sum, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, toMatrix_symmFinThree_apply, dotProduct, Matrix.mulVec, u,
        hZ.2 0, hZ.2 1, hZ.2 2, h10, h20, h21]
      norm_num; ring
    have hu_eq : u ⬝ᵥ (equicorrFinThree.toMatrix *ᵥ u) = 0 := by
      simp [u, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun Z hZ ↦ ?_⟩
    · rw [Optimization.mem_linOptSet_iff]
      refine ⟨equicorrFinThree_mem_elliptope, fun Z hZ ↦ ?_⟩
      rw [hinner_M₀ Z hZ, hinner_M₀ equicorrFinThree equicorrFinThree_mem_elliptope, hu_eq]
      have hnn : 0 ≤ u ⬝ᵥ (Z.toMatrix *ᵥ u) := by
        simpa [star_trivial] using hZ.1.dotProduct_mulVec_nonneg u
      linarith
    · rw [Optimization.mem_linOptSet_iff] at hZ
      have hZ_psd : Z.toMatrix.PosSemidef := hZ.1.1
      have hZ_std : Z.toMatrix.IsStandardized := hZ.1.2
      have hle := hZ.2 equicorrFinThree equicorrFinThree_mem_elliptope
      rw [hinner_M₀ Z hZ.1, hinner_M₀ equicorrFinThree equicorrFinThree_mem_elliptope, hu_eq]
        at hle
      have hnn : 0 ≤ u ⬝ᵥ (Z.toMatrix *ᵥ u) := by
        simpa [star_trivial] using hZ_psd.dotProduct_mulVec_nonneg u
      have huZ0 : ⟪Z, outerSelf (WithLp.toLp 2 u)⟫_ℝ = 0 := by
        rw [inner_outerSelf_right]; change u ⬝ᵥ (Z.toMatrix *ᵥ u) = 0; linarith
      have hprod := (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hZ_psd
        (posSemidef_toMatrix_outerSelf _)).mp huZ0
      have hmv : Z.toMatrix *ᵥ u = 0 := by
        ext i; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u] using congrFun₂ hprod i 0
      have r0 := congrFun hmv 0; have r1 := congrFun hmv 1; have r2 := congrFun hmv 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u, mul_one, Pi.zero_apply,
        hZ_std 0, hZ_std 1, hZ_std 2] at r0 r1 r2
      have h10 := Z.toMatrix_apply_comm 1 0
      have h20 := Z.toMatrix_apply_comm 2 0
      have h21 := Z.toMatrix_apply_comm 2 1
      rw [eq_symmFinThree_of_isStandardized hZ_std, equicorrFinThree_eq_symmFinThree,
        symmFinThree_inj]
      exact ⟨by linarith, by linarith, by linarith⟩
  let S : Finset (Matrix.SymmFrobenius (Fin 3)) := S₀.image (signFlip s)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_image.mp hV with ⟨W, hW, rfl⟩
    exact signFlip_mem_l3VertexSet hs (hS₀_sub hW)
  · rw [Finset.card_image_of_injective _ (signFlip_injective hs), hS₀_card]
  · dsimp only
    have hM_eq : (1 / 3 : ℝ) • ∑ V ∈ S, V = signFlip s M₀ := by
      dsimp only [S, M₀]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ signFlip_injective hs h), signFlip_smul, signFlip_sum]
    rw [hM_eq]
    have hM_mem : signFlip s M₀ ∈ elliptope 3 := (signFlip_mem_elliptope_iff hs).mpr hM₀_mem
    have hM_pd : (signFlip s M₀).toMatrix.PosDef := posDef_signFlip hs hM₀_pd
    have hM_rk : (signFlip s M₀).toMatrix.rank = 3 := by
      have hker0 : LinearMap.ker (signFlip s M₀).toMatrix.mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro w hw; by_contra hw0
        have hpos := hM_pd.dotProduct_mulVec_pos hw0
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
        rw [hw, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      have hrn := (signFlip s M₀).toMatrix.mulVecLin.finrank_range_add_finrank_ker
      rw [hker0, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
      exact hrn
    refine ⟨hM_mem, hM_pd, hM_rk, notMem_intrinsicFrontier_elliptope_of_posDef hM_mem hM_pd, ?_⟩
    ext Y
    rw [mem_linOptSet_signFlip_iff hs, hM₀_opt, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by simpa [signFlip_signFlip hs] using congrArg (signFlip s) h,
      fun h ↦ by subst h; exact signFlip_signFlip hs _⟩

/-- The `n × n` identity matrix `one n` is a fixed point of iterated linear optimization over
`elliptope n` for every `n : ℕ`. -/
theorem isLinOptFixedPt_elliptope_one (n : ℕ) :
    IsLinOptFixedPt (elliptope n) (one n) := by
  rw [isLinOptFixedPt_iff,
    linOptSet_elliptope_of_isDiag (by simp [toMatrix_one])]
  exact one_mem_elliptope n

/-- **Complete classification of fixed points in `elliptope 3`**: `X : Matrix.SymmFrobenius (Fin 3)`
is a fixed point of iterated linear optimization over `elliptope 3` if and only if `X = one 3`,
`X ∈ l3VertexSet`, `X ∈ l3ReducibleRankTwoSet`, or `X ∈ l3IrreducibleRankTwoSet`. -/
theorem isLinOptFixedPt_elliptope_three_iff {X : Matrix.SymmFrobenius (Fin 3)} :
    IsLinOptFixedPt (elliptope 3) X ↔
      X = one 3 ∨ X ∈ l3VertexSet ∨ X ∈ l3ReducibleRankTwoSet ∨ X ∈ l3IrreducibleRankTwoSet := by
  refine ⟨fun hfp ↦ ?_, ?_⟩
  · have hX : X ∈ elliptope 3 := hfp.mem
    obtain ⟨d, hsq⟩ := (isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul hX).mp hfp
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z, X = symmFinThree x y z :=
      ⟨_, _, _, eq_symmFinThree_of_isStandardized hX.2⟩
    obtain ⟨hd0, hd1, hd2, h01, h10, h02, h20, h12, _⟩ :=
      (symmFinThree_sq_eq_diagonal_mul_iff x y z d).mp hsq
    have e01 : 2 * x + y * z = (1 + x ^ 2 + y ^ 2) * x := by rw [hd0]; exact h01
    have e10 : 2 * x + y * z = (1 + x ^ 2 + z ^ 2) * x := by rw [hd1]; exact h10
    have e02 : 2 * y + x * z = (1 + x ^ 2 + y ^ 2) * y := by rw [hd0]; exact h02
    have e20 : 2 * y + x * z = (1 + y ^ 2 + z ^ 2) * y := by rw [hd2]; exact h20
    have e12 : 2 * z + x * y = (1 + x ^ 2 + z ^ 2) * z := by rw [hd1]; exact h12
    rw [one_three_eq_symmFinThree, mem_l3VertexSet_iff, mem_l3ReducibleRankTwoSet_iff,
      mem_l3IrreducibleRankTwoSet_iff]
    simp only [symmFinThree_inj]
    by_cases hx : x = 0
    · subst hx
      have hyz : y * z = 0 := by linear_combination e01
      rcases mul_eq_zero.mp hyz with rfl | rfl
      · by_cases hz : z = 0
        · exact Or.inl ⟨rfl, rfl, hz⟩
        · have hz2 : z ^ 2 = 1 :=
            sub_eq_zero.mp ((mul_eq_zero.mp
              (by linear_combination -e12 : (z ^ 2 - 1) * z = 0)).resolve_right hz)
          rcases sq_eq_one_iff.mp hz2 with rfl | rfl <;> norm_num
      · by_cases hy : y = 0
        · exact Or.inl ⟨rfl, hy, rfl⟩
        · have hy2 : y ^ 2 = 1 :=
            sub_eq_zero.mp ((mul_eq_zero.mp
              (by linear_combination -e02 : (y ^ 2 - 1) * y = 0)).resolve_right hy)
          rcases sq_eq_one_iff.mp hy2 with rfl | rfl <;> norm_num
    · by_cases hy : y = 0
      · subst hy
        have hz : z = 0 := (mul_eq_zero.mp (by linear_combination e20 : x * z = 0)).resolve_left hx
        subst hz
        have hx2 : x ^ 2 = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp
            (by linear_combination -e01 : (x ^ 2 - 1) * x = 0)).resolve_right hx)
        rcases sq_eq_one_iff.mp hx2 with rfl | rfl <;> norm_num
      · by_cases hz : z = 0
        · exfalso; subst hz; exact mul_ne_zero hx hy (by linear_combination e12)
        · have hyz_sq : y ^ 2 = z ^ 2 :=
            sub_eq_zero.mp ((mul_eq_zero.mp
              (by linear_combination e10 - e01 : (y ^ 2 - z ^ 2) * x = 0)).resolve_right hx)
          have hxz_sq : x ^ 2 = z ^ 2 :=
            sub_eq_zero.mp ((mul_eq_zero.mp
              (by linear_combination e20 - e02 : (x ^ 2 - z ^ 2) * y = 0)).resolve_right hy)
          have hr_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
          have hyz_rel : y * z = (2 * x ^ 2 - 1) * x := by
            linear_combination e01 + x * hyz_sq - x * hxz_sq
          have hr_poly : (4 * x ^ 2 - 1) * (x ^ 2 - 1) = 0 := by
            have hmul : x ^ 2 * ((4 * x ^ 2 - 1) * (x ^ 2 - 1)) = 0 := by
              calc x ^ 2 * ((4 * x ^ 2 - 1) * (x ^ 2 - 1))
                  = ((2 * x ^ 2 - 1) * x) ^ 2 - x ^ 2 * x ^ 2 := by ring
                _ = (y * z) ^ 2 - y ^ 2 * z ^ 2 := by
                    rw [← hyz_rel, hxz_sq, hyz_sq]
                _ = 0 := by ring
            exact (mul_eq_zero.mp hmul).resolve_left hr_ne
          rcases mul_eq_zero.mp hr_poly with hr4 | hr1
          · have hx_sq : x ^ 2 = 1 / 4 := by linarith
            have hy_sq : y ^ 2 = 1 / 4 := by linarith
            have hx_half : x = 1 / 2 ∨ x = -1 / 2 := by
              rcases mul_eq_zero.mp (by linear_combination hx_sq : (x - 1 / 2) * (x + 1 / 2) = 0)
                with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
            have hy_half : y = 1 / 2 ∨ y = -1 / 2 := by
              rcases mul_eq_zero.mp (by linear_combination hy_sq : (y - 1 / 2) * (y + 1 / 2) = 0)
                with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
            have hz_eq : z = -2 * x * y := by
              calc z = 4 * y ^ 2 * z := by rw [hy_sq]; ring
                _ = 4 * y * (y * z) := by ring
                _ = 4 * y * ((2 * (1 / 4) - 1) * x) := by rw [hyz_rel, hx_sq]
                _ = -2 * x * y := by ring
            rcases hx_half with rfl | rfl <;> rcases hy_half with rfl | rfl <;>
              (subst hz_eq; norm_num)
          · have hx_sq : x ^ 2 = 1 := by linarith
            have hy_sq : y ^ 2 = 1 := by linarith
            have hz_eq : z = x * y := by
              calc z = y ^ 2 * z := by rw [hy_sq]; ring
                _ = y * (y * z) := by ring
                _ = y * ((2 * 1 - 1) * x) := by rw [hyz_rel, hx_sq]
                _ = x * y := by ring
            rcases sq_eq_one_iff.mp hx_sq with rfl | rfl <;>
              rcases sq_eq_one_iff.mp hy_sq with rfl | rfl <;> (subst hz_eq; norm_num)
  · rintro (rfl | hV | hR | hI)
    · exact isLinOptFixedPt_elliptope_one 3
    · exact isLinOptFixedPt_of_mem_l3VertexSet hV
    · exact isLinOptFixedPt_of_mem_l3ReducibleRankTwoSet hR
    · exact isLinOptFixedPt_of_mem_l3IrreducibleRankTwoSet hI

/-- The `14`-element `Finset` of boundary (`rank < 3`) fixed points of `elliptope 3`. -/
noncomputable def l3BoundaryFixedPtSet : Finset (Matrix.SymmFrobenius (Fin 3)) :=
  (((l3VertexSet.finite_toSet.union l3ReducibleRankTwoSet.finite_toSet).union
    l3IrreducibleRankTwoSet.finite_toSet)).toFinset

/-- Definitional unfolding of `Papers.arxiv_2012_02213.l3BoundaryFixedPtSet`. -/
theorem l3BoundaryFixedPtSet_def :
    l3BoundaryFixedPtSet =
      (((l3VertexSet.finite_toSet.union l3ReducibleRankTwoSet.finite_toSet).union
        l3IrreducibleRankTwoSet.finite_toSet)).toFinset :=
  rfl

@[simp, grind =]
theorem mem_l3BoundaryFixedPtSet_iff {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ l3BoundaryFixedPtSet ↔
      X ∈ l3VertexSet ∨ X ∈ l3ReducibleRankTwoSet ∨ X ∈ l3IrreducibleRankTwoSet := by
  simp [l3BoundaryFixedPtSet, or_assoc]

/-- The boundary fixed-point set `l3BoundaryFixedPtSet` has exact cardinality `14`. -/
theorem card_l3BoundaryFixedPtSet : l3BoundaryFixedPtSet.card = 14 := by
  classical
  have heq : l3BoundaryFixedPtSet =
      (l3VertexSet ∪ l3ReducibleRankTwoSet) ∪ l3IrreducibleRankTwoSet := by
    ext X; simp [mem_l3BoundaryFixedPtSet_iff, or_assoc]
  have hd₁ : Disjoint l3VertexSet l3ReducibleRankTwoSet := by
    rw [Finset.disjoint_left]; intro X h₁ h₂
    have := rank_eq_one_of_mem_l3VertexSet h₁
    have := rank_eq_two_of_mem_l3ReducibleRankTwoSet h₂
    omega
  have hd₂ : Disjoint (l3VertexSet ∪ l3ReducibleRankTwoSet) l3IrreducibleRankTwoSet := by
    rw [Finset.disjoint_left]; intro X h₁₂ h₃
    rcases Finset.mem_union.mp h₁₂ with h₁ | h₂
    · have := rank_eq_one_of_mem_l3VertexSet h₁
      have := rank_eq_two_of_mem_l3IrreducibleRankTwoSet h₃
      omega
    · exact not_isBlockIrreducible_of_mem_l3ReducibleRankTwoSet h₂
        (isBlockIrreducible_of_mem_l3IrreducibleRankTwoSet h₃)
  rw [heq, Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁,
    card_l3VertexSet, card_l3ReducibleRankTwoSet, card_l3IrreducibleRankTwoSet]

/-- `l3BoundaryFixedPtSet` consists precisely of the fixed points of `elliptope 3` with rank
strictly less than `3`. -/
theorem mem_l3BoundaryFixedPtSet_iff_isLinOptFixedPt_and_rank_lt
    {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ l3BoundaryFixedPtSet ↔
      IsLinOptFixedPt (elliptope 3) X ∧ X.toMatrix.rank < 3 := by
  rw [isLinOptFixedPt_elliptope_three_iff, mem_l3BoundaryFixedPtSet_iff]
  refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hfp, hlt⟩ ↦ ?_⟩
  · rcases h with hV | hR | hI
    · rw [rank_eq_one_of_mem_l3VertexSet hV]; decide
    · rw [rank_eq_two_of_mem_l3ReducibleRankTwoSet hR]; decide
    · rw [rank_eq_two_of_mem_l3IrreducibleRankTwoSet hI]; decide
  · rcases hfp with rfl | hrest
    · rw [toMatrix_one, Matrix.rank_one, Fintype.card_fin] at hlt
      exact False.elim (Nat.lt_irrefl 3 hlt)
    · exact hrest

/-- The identity matrix `one 3` is the unique rank-`3` fixed point of `elliptope 3`. -/
theorem isLinOptFixedPt_elliptope_three_and_rank_eq_three_iff
    {X : Matrix.SymmFrobenius (Fin 3)} :
    IsLinOptFixedPt (elliptope 3) X ∧ X.toMatrix.rank = 3 ↔ X = one 3 := by
  refine ⟨fun ⟨hfp, hrk⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases isLinOptFixedPt_elliptope_three_iff.mp hfp with rfl | hV | hR | hI
    · rfl
    · have := rank_eq_one_of_mem_l3VertexSet hV; omega
    · have := rank_eq_two_of_mem_l3ReducibleRankTwoSet hR; omega
    · have := rank_eq_two_of_mem_l3IrreducibleRankTwoSet hI; omega
  · subst h
    exact ⟨isLinOptFixedPt_elliptope_one 3, by rw [toMatrix_one, Matrix.rank_one, Fintype.card_fin]⟩

/-- The `15`-element `Finset` of all fixed points of iterated linear optimization on `elliptope 3`.
-/
noncomputable def l3FixedPtSet : Finset (Matrix.SymmFrobenius (Fin 3)) :=
  (l3BoundaryFixedPtSet.finite_toSet.insert (one 3)).toFinset

/-- Definitional unfolding of `Papers.arxiv_2012_02213.l3FixedPtSet`. -/
theorem l3FixedPtSet_def :
    l3FixedPtSet = (l3BoundaryFixedPtSet.finite_toSet.insert (one 3)).toFinset :=
  rfl

@[simp, grind =]
theorem mem_l3FixedPtSet_iff {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ l3FixedPtSet ↔
      X = one 3 ∨ X ∈ l3VertexSet ∨ X ∈ l3ReducibleRankTwoSet ∨ X ∈ l3IrreducibleRankTwoSet := by
  simp [l3FixedPtSet]

/-- Membership in `l3FixedPtSet` is equivalent to `Papers.arxiv_2012_02213.IsLinOptFixedPt
(elliptope 3) X`. -/
theorem mem_l3FixedPtSet_iff_isLinOptFixedPt {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ l3FixedPtSet ↔ IsLinOptFixedPt (elliptope 3) X := by
  rw [mem_l3FixedPtSet_iff, isLinOptFixedPt_elliptope_three_iff]

/-- The full fixed-point set `l3FixedPtSet` of `elliptope 3` has exact cardinality `15`. -/
theorem card_l3FixedPtSet : l3FixedPtSet.card = 15 := by
  classical
  have heq : l3FixedPtSet = insert (one 3) l3BoundaryFixedPtSet := by
    ext X; simp [mem_l3FixedPtSet_iff, mem_l3BoundaryFixedPtSet_iff]
  have hnot : one 3 ∉ l3BoundaryFixedPtSet := by
    rw [mem_l3BoundaryFixedPtSet_iff_isLinOptFixedPt_and_rank_lt]
    rintro ⟨_, hlt⟩
    rw [toMatrix_one, Matrix.rank_one, Fintype.card_fin] at hlt
    exact Nat.lt_irrefl 3 hlt
  rw [heq, Finset.card_insert_of_notMem hnot, card_l3BoundaryFixedPtSet]

/-- The set of fixed points of iterated linear optimization on `elliptope 3` is finite. -/
theorem finite_isLinOptFixedPt_elliptope_three :
    {X : Matrix.SymmFrobenius (Fin 3) | IsLinOptFixedPt (elliptope 3) X}.Finite :=
  l3FixedPtSet.finite_toSet.subset fun _ hX ↦ mem_l3FixedPtSet_iff_isLinOptFixedPt.mpr hX

/-- Every iterated linear optimization sequence on `elliptope 3` converges to a single fixed point
in `l3FixedPtSet`. -/
theorem exists_tendsto_mem_l3FixedPtSet_of_isLinOptIterSeq
    {seq : ℕ → Matrix.SymmFrobenius (Fin 3)}
    (hseq : IsLinOptIterSeq (elliptope 3) seq) :
    ∃ X ∈ l3FixedPtSet, Filter.Tendsto seq Filter.atTop (nhds X) := by
  obtain ⟨X, hX, hlim⟩ := exists_tendsto_isLinOptFixedPt_of_finite
    (isCompact_elliptope 3) finite_isLinOptFixedPt_elliptope_three hseq
  exact ⟨X, mem_l3FixedPtSet_iff_isLinOptFixedPt.mpr hX, hlim⟩

end ElliptopeThreeClassification

end Papers.arxiv_2012_02213
