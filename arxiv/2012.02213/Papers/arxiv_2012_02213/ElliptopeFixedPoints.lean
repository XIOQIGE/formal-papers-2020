module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Caroline Klivans, and
Alice Paul, "Iterated Linear Optimization", arXiv:2012.02213 (v1),
https://arxiv.org/abs/2012.02213v1. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Elliptope.BlockIrreducible
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2012_02213.IteratedOpt

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Algebraic Characterization of Fixed Points in the Elliptope

This module formalizes the local optimality conditions, irreducible spectral characterization,
connected-component block reduction, and global diagonal-eigenmatrix characterization of fixed
points of iterated linear optimization on the symmetric matrix elliptope
`Matrix.SymmFrobenius.elliptope n`:

1. **Gram-vector optimality and diagonal eigenmatrix relation**:
   for `X ∈ Optimization.linOptSet (elliptope n) M` with unit-vector Gram representation
   `X_{i,j} = ⟪v_i, v_j⟫_ℝ`, each off-diagonal weighted sum `∑_{j ≠ i} M_{i,j} v_j` is a scalar
   multiple `α_i v_i` (`exists_offDiag_sum_eq_smul_of_mem_linOptSet_elliptope`), yielding the
   diagonal-eigenmatrix identity `M * X = Matrix.diagonal d * X` for all `M`
   (`exists_mul_eq_diagonal_mul_of_mem_linOptSet_elliptope`). When `M` is not diagonal
   (`¬ M.toMatrix.IsDiag`), the Gram vectors are linearly dependent and `X.toMatrix.rank < n`
   (`not_linearIndependent_and_rank_lt_of_mem_linOptSet_elliptope`), whereas for diagonal `M`
   every matrix in `elliptope n` is optimal (`linOptSet_elliptope_of_isDiag`), making
   `¬ M.toMatrix.IsDiag` both necessary and sufficient for strict rank drop
   (`forall_rank_lt_of_mem_linOptSet_elliptope_iff`, witnessed on `Fin 3` by
   `lem_local_part_b_counterexample_one_three`).
2. **Necessary diagonal-eigenmatrix condition and irreducible scalar reduction**:
   every fixed point `X` of iterated linear optimization on `elliptope n` satisfies
   `X ^ 2 = Matrix.diagonal (fun i ↦ ∑ j, X_{i,j} ^ 2) * X` with row sums of squares `≥ 1`
   (`sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt`, `exists_diagonal_sq_eq_of_isLinOptFixedPt`).
   When `X ∈ elliptope n` is block-irreducible and `X ^ 2 = Matrix.diagonal d * X`, the diagonal
   factor reduces to `γ • 1` with `1 ≤ γ`
   (`exists_const_ge_one_of_isBlockIrreducible_of_sq_eq_diagonal_mul`).
3. **Laurent–Poljak normal-cone counterexample without positive semidefiniteness**:
   `prop_laurent_counterexample_without_posSemidef` exhibits on `Fin 2` that `X = allOnes 2`,
   `g = 0`, `M = -outerSelf (WithLp.toLp 2 ![1, -1])`, and `Y = outerSelf (WithLp.toLp 2 ![1, -1])`
   satisfy `⟪X, M⟫_ℝ = 0` and `Y = diag(g) - M` while `Y` lies outside
   `VariationalAnalysis.convexNormalCone (elliptope 2) X`.
4. **Irreducible fixed-point spectral characterization**:
   every matrix in `elliptope n` (`0 < n`) has positive rank (`pos_rank_of_mem_elliptope`), and a
   block-irreducible `X ∈ elliptope n` of rank `s` is a fixed point if and only if
   `X = (n / s) • ∑ i, outerSelf (v i)` for an orthonormal family
   `v : Fin s → EuclideanSpace ℝ (Fin n)` satisfying `(n / s) * ∑ i, (v i)_j ^ 2 = 1` for all `j`
   (`isLinOptFixedPt_elliptope_iff_exists_orthonormal_sum`).
5. **Connected-component block reduction and global fixed-point characterization**:
   restricting `X ∈ elliptope n` to any connected component `C` of `X.toMatrix.offDiagSupportGraph`
   produces a symmetric, positive semidefinite, standardized, block-irreducible principal block
   that annihilates entries across distinct components and preserves `X ^ 2 = Matrix.diagonal d * X`
   (`connectedComponent_submatrix_props`, `connectedComponent_submatrix_sq_eq_diagonal_mul`,
   `isLinOptFixedPt_connectedComponent_submatrix`). Pasting the Laurent–Poljak decompositions across
   connected components proves that `X ∈ elliptope n` is a fixed point if and only if
   `X ^ 2 = Matrix.diagonal d * X` for some `d : Fin n → ℝ`
   (`isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul`).

## Main declarations

* `Papers.arxiv_2012_02213.exists_offDiag_sum_eq_smul_of_mem_linOptSet_elliptope`,
  `Papers.arxiv_2012_02213.not_linearIndependent_and_rank_lt_of_mem_linOptSet_elliptope`,
  `Papers.arxiv_2012_02213.linOptSet_elliptope_of_isDiag`,
  `Papers.arxiv_2012_02213.lem_local_part_b_counterexample_one_three`,
  `Papers.arxiv_2012_02213.forall_rank_lt_of_mem_linOptSet_elliptope_iff`,
  `Papers.arxiv_2012_02213.exists_mul_eq_diagonal_mul_of_mem_linOptSet_elliptope`.
* `Papers.arxiv_2012_02213.sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt`,
  `Papers.arxiv_2012_02213.exists_diagonal_sq_eq_of_isLinOptFixedPt`.
* `Papers.arxiv_2012_02213.exists_const_ge_one_of_isBlockIrreducible_of_sq_eq_diagonal_mul`.
* `Papers.arxiv_2012_02213.prop_laurent_counterexample_without_posSemidef`.
* `Papers.arxiv_2012_02213.pos_rank_of_mem_elliptope`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_iff_exists_orthonormal_sum`.
* `Papers.arxiv_2012_02213.toMatrix_eq_zero_of_mem_supp_of_notMem_supp`,
  `Papers.arxiv_2012_02213.toMatrix_eq_zero_of_connectedComponent_ne`,
  `Papers.arxiv_2012_02213.connectedComponent_submatrix_props`,
  `Papers.arxiv_2012_02213.connectedComponent_submatrix_sq_eq_diagonal_mul`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_connectedComponent_submatrix`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul`.

## Source correspondence

Corresponds to `iteration.tex` (`arXiv:2012.02213v1`), Section 4 and
Subsection 4.1 (, , lines 385–663):
* Definition 8 (lines 406–412) and unit-Gram representation (lines 444–449):
  `Matrix.SymmFrobenius.elliptope` and `Matrix.SymmFrobenius.mem_elliptope_iff_exists_unit_gram`
  (in `PaperLib.Optimization.Conic.Elliptope.NormalCone`).
*  (lines 452–486):
  `Papers.arxiv_2012_02213.exists_offDiag_sum_eq_smul_of_mem_linOptSet_elliptope` (part (a)),
  `Papers.arxiv_2012_02213.not_linearIndependent_and_rank_lt_of_mem_linOptSet_elliptope`,
  `Papers.arxiv_2012_02213.linOptSet_elliptope_of_isDiag`,
  `Papers.arxiv_2012_02213.lem_local_part_b_counterexample_one_three`, and
  `Papers.arxiv_2012_02213.forall_rank_lt_of_mem_linOptSet_elliptope_iff` (part (b) and
  sharpness),
  `Papers.arxiv_2012_02213.exists_mul_eq_diagonal_mul_of_mem_linOptSet_elliptope` (part (c)).
*  (lines 500–510):
  `Papers.arxiv_2012_02213.sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt`,
  `Papers.arxiv_2012_02213.exists_diagonal_sq_eq_of_isLinOptFixedPt`.
*  (lines 512–517):
  `Matrix.IsBlockIrreducible` (from `PaperLib.LinearAlgebra.Matrix.MMatrix`, with
  set-bipartition API in `PaperLib.LinearAlgebra.Matrix.Elliptope.BlockIrreducible`).
*  (lines 519–531):
  `Papers.arxiv_2012_02213.exists_const_ge_one_of_isBlockIrreducible_of_sq_eq_diagonal_mul`.
*  and kernel outer-product note (lines 562–570):
  `Matrix.SymmFrobenius.mem_convexNormalCone_elliptope_iff` and
  `Matrix.SymmFrobenius.posSemidef_and_inner_eq_zero_iff_exists_outerSelf_ker`
  (in `PaperLib.Optimization.Conic.Elliptope.NormalCone`), together with the counterexample
  `Papers.arxiv_2012_02213.prop_laurent_counterexample_without_posSemidef`.
*  (lines 571–610):
  `Papers.arxiv_2012_02213.pos_rank_of_mem_elliptope`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_iff_exists_orthonormal_sum`.
*  (lines 615–662):
  `Papers.arxiv_2012_02213.toMatrix_eq_zero_of_mem_supp_of_notMem_supp`,
  `Papers.arxiv_2012_02213.toMatrix_eq_zero_of_connectedComponent_ne`,
  `Papers.arxiv_2012_02213.connectedComponent_submatrix_props`,
  `Papers.arxiv_2012_02213.connectedComponent_submatrix_sq_eq_diagonal_mul`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_connectedComponent_submatrix`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul`.

## Formalization Notes

* Statement discrepancy in  part (b)
  (`iteration.tex`, lines 452–486, `arXiv:2012.02213v1`): when `M`
  is a diagonal matrix (`M.toMatrix.IsDiag`), the inner product `⟪M, Y⟫_ℝ` equals `M.toMatrix.trace`
  for every `Y ∈ elliptope n`, so `Optimization.linOptSet (elliptope n) M = elliptope n`
  (`linOptSet_elliptope_of_isDiag`); in particular, for `M = X = one 3` with orthonormal standard
  basis vectors `v i = EuclideanSpace.single i 1`, the vectors `v` are linearly independent and
  `(one 3).toMatrix.rank = 3` (`lem_local_part_b_counterexample_one_three`). Adding the
  non-diagonal hypothesis `¬ M.toMatrix.IsDiag` yields part (b)
  (`not_linearIndependent_and_rank_lt_of_mem_linOptSet_elliptope`) and is both necessary and
  sufficient (`forall_rank_lt_of_mem_linOptSet_elliptope_iff`), while parts (a) and (c) hold for
  all symmetric matrices `M`.
* Statement discrepancy in  (`iteration.tex`,
  lines 562–570, `arXiv:2012.02213v1`): the normal-cone decomposition `Y = D - M` with
  `⟪X, M⟫_ℝ = 0` (as well as the equivalence with outer-product sums over `ker X` on line 569)
  requires `M` to be positive semidefinite (`M.toMatrix.PosSemidef`), as in Proposition 2.3 of
  Laurent and Poljak (1995). Without `M.toMatrix.PosSemidef`,
  `prop_laurent_counterexample_without_posSemidef` shows on `Fin 2` that `X = allOnes 2`, `g = 0`,
  `M = -outerSelf (WithLp.toLp 2 ![1, -1])`, and `Y = outerSelf (WithLp.toLp 2 ![1, -1])` satisfy
  `⟪X, M⟫_ℝ = 0` and `Y = diag(g) - M` while
  `Y ∉ VariationalAnalysis.convexNormalCone (elliptope 2) X`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_02213

open Optimization Matrix.SymmFrobenius
open scoped Matrix

/-! ### 1. Local Gram-vector optimality and diagonal eigenmatrix relation -/

section LocalOptimality

private lemma inner_le_of_mem_linOptSet_elliptope {n : ℕ}
    {M X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ Optimization.linOptSet (elliptope n) M)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖v i‖ = 1)
    (hgram : ∀ i j, X.toMatrix i j = ⟪v i, v j⟫_ℝ) (i : Fin n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ⟪u, ∑ j ∈ Finset.univ.erase i, M.toMatrix i j • v j⟫_ℝ ≤
      ⟪v i, ∑ j ∈ Finset.univ.erase i, M.toMatrix i j • v j⟫_ℝ := by
  let v' : Fin n → EuclideanSpace ℝ (Fin n) := Function.update v i u
  have hv'_self : v' i = u := Function.update_self i u v
  have hv'_ne : ∀ k ≠ i, v' k = v k := fun k hk ↦ Function.update_of_ne hk u v
  have hunit' : ∀ k, ‖v' k‖ = 1 := fun k ↦ by
    by_cases hki : k = i
    · rw [hki, hv'_self]; exact hu
    · rw [hv'_ne k hki]; exact hunit k
  let Y : Matrix.SymmFrobenius (Fin n) :=
    ofIsSymm (Matrix.of fun k l ↦ ⟪v' k, v' l⟫_ℝ) (by ext k l; simp [real_inner_comm])
  have hY_apply : ∀ k l, Y.toMatrix k l = ⟪v' k, v' l⟫_ℝ := fun _ _ ↦ rfl
  have hY_mem : Y ∈ elliptope n :=
    mem_elliptope_iff_exists_unit_gram.mpr ⟨v', hunit', hY_apply⟩
  have hle : ⟪M, Y - X⟫_ℝ ≤ 0 := by
    rw [inner_sub_right, sub_nonpos]
    exact (Optimization.mem_linOptSet_iff.mp hX).2 Y hY_mem
  let w : EuclideanSpace ℝ (Fin n) := ∑ j ∈ Finset.univ.erase i, M.toMatrix i j • v j
  have hrow_i : ∑ l : Fin n, M.toMatrix i l * (Y - X).toMatrix i l = ⟪u - v i, w⟫_ℝ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hii : (Y - X).toMatrix i i = 0 := by
      rw [map_sub, Matrix.sub_apply, hY_apply, hgram i i, hv'_self,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hunit i, sub_self]
    rw [hii, mul_zero, zero_add, inner_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l ≠ i := Finset.ne_of_mem_erase hl
    rw [map_sub, Matrix.sub_apply, hY_apply, hgram i l, hv'_self, hv'_ne l hli,
      ← inner_sub_left, inner_smul_right]
  have hcol_i : ∑ k ∈ Finset.univ.erase i, ∑ l : Fin n, M.toMatrix k l * (Y - X).toMatrix k l =
      ⟪u - v i, w⟫_ℝ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [Finset.sum_eq_single i]
    · rw [map_sub, Matrix.sub_apply, hY_apply, hgram k i, hv'_ne k hki, hv'_self,
        M.toMatrix_apply_comm k i, real_inner_comm u (v k), real_inner_comm (v i) (v k),
        ← inner_sub_left, inner_smul_right]
    · intro l _ hli
      rw [map_sub, Matrix.sub_apply, hY_apply, hgram k l, hv'_ne k hki, hv'_ne l hli,
        sub_self, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hdiff : ⟪M, Y - X⟫_ℝ = 2 * ⟪u - v i, w⟫_ℝ := by
    rw [inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrow_i, hcol_i, two_mul]
  rw [hdiff, inner_sub_left] at hle
  linarith

/-- If `X` maximizes `Z ↦ ⟪M, Z⟫_ℝ` over `elliptope n` and has Euclidean unit-vector Gram
representation `X.toMatrix i j = ⟪v i, v j⟫_ℝ`, then there exist scalars `α : Fin n → ℝ` such that
`∑ j ∈ Finset.univ.erase i, M.toMatrix i j • v j = α i • v i` for every `i : Fin n`. -/
theorem exists_offDiag_sum_eq_smul_of_mem_linOptSet_elliptope {n : ℕ}
    {M X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ Optimization.linOptSet (elliptope n) M)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖v i‖ = 1)
    (hgram : ∀ i j, X.toMatrix i j = ⟪v i, v j⟫_ℝ) :
    ∃ α : Fin n → ℝ, ∀ i, ∑ j ∈ Finset.univ.erase i, M.toMatrix i j • v j = α i • v i := by
  refine ⟨fun i ↦ ‖∑ j ∈ Finset.univ.erase i, M.toMatrix i j • v j‖, fun i ↦ ?_⟩
  dsimp only
  set w : EuclideanSpace ℝ (Fin n) := ∑ j ∈ Finset.univ.erase i, M.toMatrix i j • v j
  by_cases hw : w = 0
  · rw [hw, norm_zero, zero_smul]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hge : ‖w‖ ≤ ⟪v i, w⟫_ℝ := by
      have h1 := inner_le_of_mem_linOptSet_elliptope hX hunit hgram i hu
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ hwn.ne'] at h1
      exact h1
    have hcs : ⟪v i, w⟫_ℝ ≤ ‖w‖ := by
      simpa [hunit i] using real_inner_le_norm (v i) w
    have hinner_eq : ⟪v i, w⟫_ℝ = ‖w‖ := le_antisymm hcs hge
    have hnorm_zero : ‖w - ‖w‖ • v i‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (v i) w, hinner_eq, norm_smul,
        Real.norm_of_nonneg hwn.le, hunit i, mul_one, sq]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))

/-- For any non-diagonal symmetric matrix `M` (`¬ M.toMatrix.IsDiag`) and any support maximizer
`X ∈ Optimization.linOptSet (elliptope n) M` with Euclidean unit-vector Gram representation
`X.toMatrix i j = ⟪v i, v j⟫_ℝ`, the vectors `v` are linearly dependent and `X.toMatrix.rank < n`.
-/
theorem not_linearIndependent_and_rank_lt_of_mem_linOptSet_elliptope {n : ℕ}
    {M X : Matrix.SymmFrobenius (Fin n)} (hM : ¬ M.toMatrix.IsDiag)
    (hX : X ∈ Optimization.linOptSet (elliptope n) M)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖v i‖ = 1)
    (hgram : ∀ i j, X.toMatrix i j = ⟪v i, v j⟫_ℝ) :
    ¬ LinearIndependent ℝ v ∧ X.toMatrix.rank < n := by
  have hex : ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ M.toMatrix i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hM fun i j hij ↦ hall i j hij
  obtain ⟨i₀, j₀, hij₀, hMij₀⟩ := hex
  obtain ⟨α, hα⟩ := exists_offDiag_sum_eq_smul_of_mem_linOptSet_elliptope hX hunit hgram
  let c : Fin n → ℝ := fun j ↦ if j = i₀ then -α i₀ else M.toMatrix i₀ j
  have hcj₀ : c j₀ ≠ 0 := by
    simpa [c, hij₀.symm] using hMij₀
  have hsum : ∑ j : Fin n, c j • v j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∑ j ∈ Finset.univ.erase i₀, c j • v j =
        ∑ j ∈ Finset.univ.erase i₀, M.toMatrix i₀ j • v j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [c, Finset.ne_of_mem_erase hj]
    rw [herase, hα i₀]
    simp [c]
  have hnot_li : ¬ LinearIndependent ℝ v := fun hli ↦
    hcj₀ (Fintype.linearIndependent_iff.mp hli c hsum j₀)
  refine ⟨hnot_li, ?_⟩
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i s ↦ (v i).ofLp s
  have hXB : X.toMatrix = B * Bᵀ := by
    ext i j
    rw [hgram i j, Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp [B, Matrix.transpose_apply, RCLike.inner_apply, mul_comm]
  have hker_mem : c ∈ LinearMap.ker Bᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext s
    have hs := congrFun (congrArg WithLp.ofLp hsum) s
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Matrix.mulVec, dotProduct]
    simpa [B, Matrix.transpose_apply, mul_comm] using hs
  have hker_ne : (⟨c, hker_mem⟩ : LinearMap.ker Bᵀ.mulVecLin) ≠ 0 := fun h0 ↦
    hcj₀ (congrFun (congrArg Subtype.val h0) j₀)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Bᵀ.mulVecLin) :=
    have : Nontrivial (LinearMap.ker Bᵀ.mulVecLin) := ⟨⟨⟨c, hker_mem⟩, 0, hker_ne⟩⟩
    Module.finrank_pos
  have hrk_null : Bᵀ.rank + Module.finrank ℝ (LinearMap.ker Bᵀ.mulVecLin) = n := by
    simpa [Matrix.rank, Module.finrank_pi] using Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  have hB_lt : B.rank < n := by
    rw [← Matrix.rank_transpose]
    omega
  exact lt_of_le_of_lt (hXB ▸ Matrix.rank_mul_le_left B Bᵀ) hB_lt

/-- When `M.toMatrix` is diagonal, every matrix in `elliptope n` maximizes `Z ↦ ⟪M, Z⟫_ℝ` over
`elliptope n`. -/
theorem linOptSet_elliptope_of_isDiag {n : ℕ} {M : Matrix.SymmFrobenius (Fin n)}
    (hM : M.toMatrix.IsDiag) :
    Optimization.linOptSet (elliptope n) M = elliptope n := by
  have hinner : ∀ Z ∈ elliptope n, ⟪M, Z⟫_ℝ = M.toMatrix.trace := fun Z hZ ↦ by
    rw [inner_eq_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diag_apply, hZ.2 i, mul_one]
    · intro j _ hji
      rw [hM hji.symm, zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  ext Y
  rw [Optimization.mem_linOptSet_iff]
  exact ⟨fun h ↦ h.1, fun hY ↦ ⟨hY, fun Z hZ ↦ by rw [hinner Z hZ, hinner Y hY]⟩⟩

/-- Concrete `Fin 3` counterexample to strict rank drop for diagonal objective matrices: for
`M = X = one 3` with standard orthonormal basis vectors `v i = EuclideanSpace.single i 1`,
`one 3 ∈ Optimization.linOptSet (elliptope 3) (one 3)` while `v` is linearly independent and
`(one 3).toMatrix` has full rank `3`. -/
theorem lem_local_part_b_counterexample_one_three :
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    one 3 ∈ Optimization.linOptSet (elliptope 3) (one 3) ∧
      (∀ i, ‖v i‖ = 1) ∧
      (∀ i j, (one 3).toMatrix i j = ⟪v i, v j⟫_ℝ) ∧
      LinearIndependent ℝ v ∧
      ¬ (one 3).toMatrix.rank < 3 := by
  dsimp only
  have horth : Orthonormal ℝ (fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have hone_opt : one 3 ∈ Optimization.linOptSet (elliptope 3) (one 3) := by
    rw [linOptSet_elliptope_of_isDiag (by simp [toMatrix_one])]
    exact one_mem_elliptope 3
  refine ⟨hone_opt, horth.1, fun i j ↦ ?_, horth.linearIndependent, ?_⟩
  · rw [toMatrix_one, Matrix.one_apply, orthonormal_iff_ite.mp horth i j]
  · rw [toMatrix_one, Matrix.rank_one, Fintype.card_fin]
    exact Nat.lt_irrefl 3

/-- Sharpness of `¬ M.toMatrix.IsDiag` for strict rank drop: every support maximizer
`X ∈ Optimization.linOptSet (elliptope n) M` satisfies `X.toMatrix.rank < n` if and only if
`M.toMatrix` is not diagonal. -/
theorem forall_rank_lt_of_mem_linOptSet_elliptope_iff {n : ℕ}
    {M : Matrix.SymmFrobenius (Fin n)} :
    (∀ X ∈ Optimization.linOptSet (elliptope n) M, X.toMatrix.rank < n) ↔ ¬ M.toMatrix.IsDiag := by
  refine ⟨fun hall hdiag ↦ ?_, fun hM X hX ↦ ?_⟩
  · have hone : one n ∈ Optimization.linOptSet (elliptope n) M := by
      rw [linOptSet_elliptope_of_isDiag hdiag]
      exact one_mem_elliptope n
    have hlt := hall (one n) hone
    rw [toMatrix_one, Matrix.rank_one, Fintype.card_fin] at hlt
    exact Nat.lt_irrefl n hlt
  · obtain ⟨v, hunit, hgram⟩ :=
      mem_elliptope_iff_exists_unit_gram.mp (Optimization.linOptSet_subset hX)
    exact (not_linearIndependent_and_rank_lt_of_mem_linOptSet_elliptope hM hX hunit hgram).2

/-- Diagonal-eigenmatrix optimality relation: for every symmetric matrix `M` and every support
maximizer `X ∈ Optimization.linOptSet (elliptope n) M`, there exists `d : Fin n → ℝ` such that
`M.toMatrix * X.toMatrix = Matrix.diagonal d * X.toMatrix`. -/
theorem exists_mul_eq_diagonal_mul_of_mem_linOptSet_elliptope {n : ℕ}
    {M X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ Optimization.linOptSet (elliptope n) M) :
    ∃ d : Fin n → ℝ, M.toMatrix * X.toMatrix = Matrix.diagonal d * X.toMatrix := by
  obtain ⟨v, hunit, hgram⟩ :=
    mem_elliptope_iff_exists_unit_gram.mp (Optimization.linOptSet_subset hX)
  obtain ⟨α, hα⟩ := exists_offDiag_sum_eq_smul_of_mem_linOptSet_elliptope hX hunit hgram
  refine ⟨fun i ↦ α i + M.toMatrix i i, ?_⟩
  ext i k
  have hsum_vec : ∑ j : Fin n, M.toMatrix i j • v j = (α i + M.toMatrix i i) • v i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hα i, ← add_smul, add_comm]
  calc (M.toMatrix * X.toMatrix) i k
      = ∑ j : Fin n, M.toMatrix i j * ⟪v j, v k⟫_ℝ := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hgram j k]
    _ = ⟪∑ j : Fin n, M.toMatrix i j • v j, v k⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left (v j) (v k) _).symm
    _ = (α i + M.toMatrix i i) * X.toMatrix i k := by
          rw [hsum_vec, real_inner_smul_left, hgram i k]
    _ = (Matrix.diagonal (fun i ↦ α i + M.toMatrix i i) * X.toMatrix) i k := by
          rw [Matrix.diagonal_mul]

end LocalOptimality

/-! ### 2. Necessary diagonal-eigenmatrix condition and irreducible scalar reduction -/

section NecessaryConditionAndIrreducible

/-- Every fixed point `X` of iterated linear optimization over `elliptope n` satisfies
`X.toMatrix ^ 2 = Matrix.diagonal (fun i ↦ ∑ j, X.toMatrix i j ^ 2) * X.toMatrix` with
`1 ≤ ∑ j, X.toMatrix i j ^ 2` for every `i : Fin n`. -/
theorem sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hX : IsLinOptFixedPt (elliptope n) X) :
    X.toMatrix ^ 2 = Matrix.diagonal (fun i ↦ ∑ j, X.toMatrix i j ^ 2) * X.toMatrix ∧
      ∀ i, 1 ≤ ∑ j, X.toMatrix i j ^ 2 := by
  have hX_mem : X ∈ elliptope n := hX.mem
  obtain ⟨d, hd⟩ :=
    exists_mul_eq_diagonal_mul_of_mem_linOptSet_elliptope (isLinOptFixedPt_iff.mp hX)
  have hsq : X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix := by
    rwa [sq]
  have hd_eq : d = fun i ↦ ∑ j, X.toMatrix i j ^ 2 := by
    ext i
    exact X.isSymm_toMatrix.diag_eq_sum_sq_of_sq_eq_diagonal_mul hX_mem.2 hsq i
  have hd_ge : ∀ i, 1 ≤ ∑ j, X.toMatrix i j ^ 2 := fun i ↦ by
    rw [← congrFun hd_eq i]
    exact X.isSymm_toMatrix.one_le_diag_of_sq_eq_diagonal_mul hX_mem.2 hsq i
  exact ⟨hd_eq ▸ hsq, hd_ge⟩

/-- Existential diagonal-eigenmatrix form for fixed points of iterated linear optimization over
`elliptope n`. -/
theorem exists_diagonal_sq_eq_of_isLinOptFixedPt {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hX : IsLinOptFixedPt (elliptope n) X) :
    ∃ d : Fin n → ℝ, X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix ∧
      (∀ i, d i = ∑ j, X.toMatrix i j ^ 2) ∧ ∀ i, 1 ≤ d i := by
  obtain ⟨hsq, hge⟩ := sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt hX
  exact ⟨fun i ↦ ∑ j, X.toMatrix i j ^ 2, hsq, fun _ ↦ rfl, hge⟩

/-- If `X ∈ elliptope n` is block-irreducible and satisfies
`X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix`, then `Matrix.diagonal d = γ • 1` and
`X.toMatrix ^ 2 = γ • X.toMatrix` for some `γ ≥ 1`. -/
theorem exists_const_ge_one_of_isBlockIrreducible_of_sq_eq_diagonal_mul {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} {d : Fin n → ℝ} (hX : X ∈ elliptope n)
    (hIrr : X.toMatrix.IsBlockIrreducible)
    (hsq : X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix) :
    ∃ γ : ℝ, 1 ≤ γ ∧ Matrix.diagonal d = γ • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      X.toMatrix ^ 2 = γ • X.toMatrix := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, le_rfl, Matrix.ext fun i ↦ Fin.elim0 i, Matrix.ext fun i ↦ Fin.elim0 i⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨γ, hγ, _, hdiag⟩ :=
      hIrr.exists_eq_const_of_sq_eq_diagonal_mul X.isSymm_toMatrix hX.2 hsq
    refine ⟨γ, hγ, hdiag, ?_⟩
    rw [hsq, hdiag, Matrix.smul_mul, Matrix.one_mul]

end NecessaryConditionAndIrreducible

/-! ### 3. Counterexample to the normal-cone decomposition without positive semidefiniteness -/

section NormalConeCounterexample

/-- Without requiring `M.toMatrix.PosSemidef`, the decomposition
`Y.toMatrix = Matrix.diagonal g - M.toMatrix` with `⟪X, M⟫_ℝ = 0` does not imply
`Y ∈ VariationalAnalysis.convexNormalCone (elliptope 2) X`: at `X = allOnes 2`, taking `g = 0`,
`M = -outerSelf (WithLp.toLp 2 ![1, -1])`, and `Y = outerSelf (WithLp.toLp 2 ![1, -1])` satisfies
`⟪X, M⟫_ℝ = 0` and `Y.toMatrix = Matrix.diagonal g - M.toMatrix`, while `Y` fails normal-cone
membership against `one 2 ∈ elliptope 2`. -/
theorem prop_laurent_counterexample_without_posSemidef :
    let X : Matrix.SymmFrobenius (Fin 2) := allOnes 2
    let g : Fin 2 → ℝ := 0
    let M : Matrix.SymmFrobenius (Fin 2) := -outerSelf (WithLp.toLp 2 ![1, -1])
    let Y : Matrix.SymmFrobenius (Fin 2) := outerSelf (WithLp.toLp 2 ![1, -1])
    X ∈ elliptope 2 ∧
      ⟪X, M⟫_ℝ = 0 ∧
      Y.toMatrix = Matrix.diagonal g - M.toMatrix ∧
      Y ∉ VariationalAnalysis.convexNormalCone (elliptope 2) X := by
  dsimp only
  refine ⟨allOnes_mem_elliptope 2, ?_, ?_, ?_⟩
  · rw [inner_neg_right, inner_eq_sum, Fin.sum_univ_two]
    simp [Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro hY
    have hle := (VariationalAnalysis.mem_convexNormalCone_iff.mp hY).2 (one 2) (one_mem_elliptope 2)
    rw [inner_eq_sum, Fin.sum_univ_two] at hle
    simp only [Fin.sum_univ_two, Fin.isValue, toMatrix_outerSelf_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub,
      Matrix.sub_apply, toMatrix_one, Matrix.one_apply, zero_ne_one, ↓reduceIte,
      one_ne_zero, toMatrix_allOnes_apply] at hle
    norm_num at hle

end NormalConeCounterexample

/-! ### 4. Spectral characterization of block-irreducible fixed points -/

section IrreducibleFixedPoints

/-- Every matrix `X ∈ elliptope n` over a nonempty index set (`0 < n`) has strictly positive
rank. -/
theorem pos_rank_of_mem_elliptope {n : ℕ} (hn : 0 < n) {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ elliptope n) : 0 < X.toMatrix.rank := by
  by_contra hnot
  have hrk0 : X.toMatrix.rank = 0 := Nat.eq_zero_of_not_pos hnot
  have hrange0 : LinearMap.range X.toMatrix.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hrk0
  have he0 : X.toMatrix *ᵥ Pi.single ⟨0, hn⟩ (1 : ℝ) = 0 := by
    have hmem : X.toMatrix *ᵥ Pi.single ⟨0, hn⟩ (1 : ℝ) ∈
        LinearMap.range X.toMatrix.mulVecLin := ⟨_, rfl⟩
    rwa [hrange0, Submodule.mem_bot] at hmem
  have h00 := congrFun he0 ⟨0, hn⟩
  simp [hX.2 ⟨0, hn⟩] at h00

private lemma exists_orthonormal_sum_of_sq_eq_smul {n s : ℕ} (hn : 0 < n)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ elliptope n) {γ : ℝ}
    (hsq : X.toMatrix ^ 2 = γ • X.toMatrix) (hs : X.toMatrix.rank = s) :
    ∃ v : Fin s → EuclideanSpace ℝ (Fin n),
      Orthonormal ℝ v ∧
        X = ((n : ℝ) / s) • ∑ i, outerSelf (v i) ∧
        ∀ j, ((n : ℝ) / s) * ∑ i, (v i).ofLp j ^ 2 = 1 := by
  classical
  have hs_pos : 0 < s := hs ▸ pos_rank_of_mem_elliptope hn hX
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  let hH : X.toMatrix.IsHermitian := X.isHermitian_toMatrix
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hH.eigenvectorBasis
  let ev : Fin n → ℝ := hH.eigenvalues
  have hev_or : ∀ k : Fin n, ev k = 0 ∨ ev k = γ := fun k ↦ by
    have hmv : X.toMatrix *ᵥ (b k).ofLp = ev k • (b k).ofLp := hH.mulVec_eigenvectorBasis k
    have hsq1 : (X.toMatrix ^ 2) *ᵥ (b k).ofLp = (ev k ^ 2) • (b k).ofLp := by
      rw [sq, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_smul, hmv, smul_smul, ← sq]
    have hsq2 : (X.toMatrix ^ 2) *ᵥ (b k).ofLp = (γ * ev k) • (b k).ofLp := by
      rw [hsq, Matrix.smul_mulVec, hmv, smul_smul]
    have hsub : (ev k ^ 2 - γ * ev k) • (b k).ofLp = 0 := by
      rw [sub_smul, ← hsq1, ← hsq2, sub_self]
    have hb_ne : (b k).ofLp ≠ 0 := fun h0 ↦
      b.orthonormal.ne_zero k ((WithLp.ofLp_eq_zero 2).mp h0)
    have hmul : ev k * (ev k - γ) = 0 := by
      have h0 := (smul_eq_zero.mp hsub).resolve_right hb_ne
      linarith
    rcases mul_eq_zero.mp hmul with h0 | hγk
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp hγk)
  have hspec : X = ∑ k : Fin n, ev k • outerSelf (b k) := by
    ext i j
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, map_sum, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal]
    change ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * ev k) *
        (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) k j =
      (ev k • outerSelf (b k)).toMatrix i j
    have hstar : (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) k j =
        (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) j k := rfl
    rw [hstar, hH.eigenvectorUnitary_apply, hH.eigenvectorUnitary_apply, map_smul,
      Matrix.smul_apply, toMatrix_outerSelf_apply, smul_eq_mul]
    ring
  let S := {k : Fin n // ev k ≠ 0}
  have hcard : Fintype.card S = s := hH.rank_eq_card_non_zero_eigs.symm.trans hs
  let e : Fin s ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin s → EuclideanSpace ℝ (Fin n) := fun i ↦ b (e i).1
  have hv_orth : Orthonormal ℝ v :=
    b.orthonormal.comp (fun i ↦ (e i).1) (Subtype.val_injective.comp e.injective)
  have hX_γ : X = γ • ∑ i : Fin s, outerSelf (v i) := by
    have hsum_e : γ • ∑ i : Fin s, outerSelf (v i) = ∑ u : S, ev u.1 • outerSelf (b u.1) := by
      rw [Finset.smul_sum, Equiv.sum_comp e (fun u : S ↦ γ • outerSelf (b u.1))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [(hev_or u.1).resolve_left u.2]
    have hcoe : ∑ u : S, ev u.1 • outerSelf (b u.1) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ev k ≠ 0), ev k • outerSelf (b k) :=
      (Finset.sum_subtype (Finset.univ.filter fun k : Fin n ↦ ev k ≠ 0)
        (fun _ ↦ by simp) (fun k ↦ ev k • outerSelf (b k))).symm
    rw [hsum_e, hcoe, hspec]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    rw [hk, zero_smul]
  have hdiag_γ : ∀ j : Fin n, γ * ∑ i : Fin s, (v i).ofLp j ^ 2 = 1 := fun j ↦ by
    have hj := congrFun₂ (congrArg toMatrix hX_γ) j j
    rw [hX.2 j, map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hj
    symm
    refine hj.trans (congrArg (γ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [toMatrix_outerSelf_apply, sq]
  have hγ_eq : γ = (n : ℝ) / s := by
    have hsum_n : (n : ℝ) = γ * s := by
      calc (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
        _ = ∑ j : Fin n, (γ * ∑ i : Fin s, (v i).ofLp j ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ (hdiag_γ j).symm
        _ = γ * ∑ j : Fin n, ∑ i : Fin s, (v i).ofLp j ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = γ * ∑ i : Fin s, ∑ j : Fin n, (v i).ofLp j ^ 2 := by rw [Finset.sum_comm]
        _ = γ * ∑ i : Fin s, ‖v i‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ = γ * ∑ _i : Fin s, (1 : ℝ) := by
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hv_orth.1 i, one_pow]
        _ = γ * s := by simp
    exact (eq_div_iff hs_ne).mpr hsum_n.symm
  rw [hγ_eq] at hX_γ
  exact ⟨v, hv_orth, hX_γ, fun j ↦ hγ_eq ▸ hdiag_γ j⟩

private lemma sq_sum_outerSelf_of_orthonormal {n s : ℕ} {v : Fin s → EuclideanSpace ℝ (Fin n)}
    (hv : Orthonormal ℝ v) :
    (∑ i : Fin s, outerSelf (v i)).toMatrix ^ 2 = (∑ i : Fin s, outerSelf (v i)).toMatrix := by
  have hmul : ∀ i l : Fin s,
      (outerSelf (v i)).toMatrix * (outerSelf (v l)).toMatrix =
        if i = l then (outerSelf (v i)).toMatrix else 0 := fun i l ↦ by
    ext a b
    rw [Matrix.mul_apply]
    have hinner : ∑ k : Fin n, (v i).ofLp k * (v l).ofLp k = if i = l then 1 else 0 := by
      rw [← orthonormal_iff_ite.mp hv i l, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [RCLike.inner_apply, mul_comm]
    calc ∑ k : Fin n, (outerSelf (v i)).toMatrix a k * (outerSelf (v l)).toMatrix k b
        = (v i).ofLp a * (v l).ofLp b * ∑ k : Fin n, (v i).ofLp k * (v l).ofLp k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [toMatrix_outerSelf_apply, toMatrix_outerSelf_apply]
            ring
      _ = (if i = l then (outerSelf (v i)).toMatrix else 0) a b := by
            rw [hinner]
            by_cases hil : i = l
            · subst hil; simp [toMatrix_outerSelf_apply]
            · simp [hil]
  rw [sq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  calc ∑ l : Fin s, (outerSelf (v i)).toMatrix * (outerSelf (v l)).toMatrix
      = ∑ l : Fin s, if i = l then (outerSelf (v i)).toMatrix else 0 :=
          Finset.sum_congr rfl fun l _ ↦ hmul i l
    _ = (outerSelf (v i)).toMatrix := by simp

/-- **Spectral characterization of block-irreducible fixed points**: for `0 < n` and a
block-irreducible matrix `X ∈ elliptope n` of rank `s`, `X` is a fixed point of iterated linear
optimization over `elliptope n` if and only if `X = ((n : ℝ) / s) • ∑ i, outerSelf (v i)` for an
orthonormal family `v : Fin s → EuclideanSpace ℝ (Fin n)` satisfying
`((n : ℝ) / s) * ∑ i, (v i).ofLp j ^ 2 = 1` for all `j : Fin n`. -/
theorem isLinOptFixedPt_elliptope_iff_exists_orthonormal_sum {n s : ℕ} (hn : 0 < n)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ elliptope n)
    (hIrr : X.toMatrix.IsBlockIrreducible) (hs : X.toMatrix.rank = s) :
    IsLinOptFixedPt (elliptope n) X ↔
      ∃ v : Fin s → EuclideanSpace ℝ (Fin n),
        Orthonormal ℝ v ∧
          X = ((n : ℝ) / s) • ∑ i, outerSelf (v i) ∧
          ∀ j, ((n : ℝ) / s) * ∑ i, (v i).ofLp j ^ 2 = 1 := by
  refine ⟨fun hfp ↦ ?_, fun ⟨v, hv, hX_eq, _⟩ ↦ ?_⟩
  · obtain ⟨hsq, _⟩ := sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt hfp
    obtain ⟨γ, _, _, hsq_γ⟩ :=
      exists_const_ge_one_of_isBlockIrreducible_of_sq_eq_diagonal_mul hX hIrr hsq
    exact exists_orthonormal_sum_of_sq_eq_smul hn hX hsq_γ hs
  · let c : ℝ := (n : ℝ) / s
    let P : Matrix.SymmFrobenius (Fin n) := ∑ i : Fin s, outerSelf (v i)
    have hsq_d : X.toMatrix ^ 2 = Matrix.diagonal (fun _ : Fin n ↦ c) * X.toMatrix := by
      calc X.toMatrix ^ 2
          = (c • P.toMatrix) * (c • P.toMatrix) := by rw [hX_eq, sq, map_smul]
        _ = c • (c • P.toMatrix ^ 2) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, ← sq]
        _ = c • X.toMatrix := by
            rw [sq_sum_outerSelf_of_orthonormal hv, ← map_smul, ← hX_eq]
        _ = Matrix.diagonal (fun _ : Fin n ↦ c) * X.toMatrix := by
            ext a b
            rw [Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
    let M : Matrix.SymmFrobenius (Fin n) :=
      ofIsSymm (Matrix.diagonal (fun _ : Fin n ↦ c) - X.toMatrix)
        ((Matrix.isSymm_diagonal _).sub X.isSymm_toMatrix)
    have hM_psd : M.toMatrix.PosSemidef :=
      X.isSymm_toMatrix.posSemidef_diagonal_sub_of_sq_eq_diagonal_mul hX.2 hsq_d
    have hXM : ⟪X, M⟫_ℝ = 0 := by
      rw [inner_eq_trace_mul, toMatrix_ofIsSymm, Matrix.mul_sub,
        X.isSymm_toMatrix.mul_diagonal_eq_diagonal_mul_of_sq_eq hsq_d, ← sq, hsq_d, sub_self,
        Matrix.trace_zero]
    rw [isLinOptFixedPt_iff_mem_convexNormalCone, mem_convexNormalCone_elliptope_iff]
    exact ⟨hX, fun _ ↦ c, M, hM_psd, hXM, by simp [M]⟩

end IrreducibleFixedPoints

/-! ### 5. Connected-component block reduction and global fixed-point characterization -/

section ConnectedComponentAndGlobalTheorem

/-- If `r` lies in a connected component `C` of `X.toMatrix.offDiagSupportGraph` and `s ∉ C.supp`,
then `X.toMatrix r s = 0`. -/
theorem toMatrix_eq_zero_of_mem_supp_of_notMem_supp {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    {C : SimpleGraph.ConnectedComponent X.toMatrix.offDiagSupportGraph} {r s : Fin n}
    (hr : r ∈ C.supp) (hs : s ∉ C.supp) : X.toMatrix r s = 0 := by
  by_contra hrs
  have hne : r ≠ s := fun heq ↦ hs (heq ▸ hr)
  have hadj : X.toMatrix.offDiagSupportGraph.Adj r s :=
    Matrix.offDiagSupportGraph_adj.mpr ⟨hne, Or.inl hrs⟩
  exact hs (C.mem_supp_of_adj_mem_supp hr hadj)

/-- Entries of `X.toMatrix` vanish between distinct connected components of
`X.toMatrix.offDiagSupportGraph`. -/
theorem toMatrix_eq_zero_of_connectedComponent_ne {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    {C₁ C₂ : SimpleGraph.ConnectedComponent X.toMatrix.offDiagSupportGraph} (hC : C₁ ≠ C₂)
    {r s : Fin n} (hr : r ∈ C₁.supp) (hs : s ∈ C₂.supp) : X.toMatrix r s = 0 :=
  toMatrix_eq_zero_of_mem_supp_of_notMem_supp hr fun hs₁ ↦
    hC (SimpleGraph.ConnectedComponent.eq_of_common_vertex hs₁ hs)

/-- For any `X ∈ elliptope n` and any connected component `C` of `X.toMatrix.offDiagSupportGraph`,
the principal submatrix `X.toMatrix.submatrix Subtype.val Subtype.val` on `C.supp` is symmetric,
positive semidefinite, standardized, and block-irreducible. -/
theorem connectedComponent_submatrix_props {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ elliptope n)
    (C : SimpleGraph.ConnectedComponent X.toMatrix.offDiagSupportGraph) [Fintype C.supp] :
    (X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val).IsSymm ∧
      (X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val).PosSemidef ∧
      (X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val).IsStandardized ∧
      (X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val).IsBlockIrreducible := by
  have hsymm : (X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val).IsSymm :=
    X.isSymm_toMatrix.submatrix Subtype.val
  refine ⟨hsymm, hX.1.submatrix Subtype.val, hX.2.submatrix Subtype.val, ?_⟩
  rw [Matrix.isBlockIrreducible_iff_connected_offDiagSupportGraph hsymm]
  have hgraph :
      (X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val).offDiagSupportGraph =
        C.toSimpleGraph := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    rw [Matrix.offDiagSupportGraph_adj, C.toSimpleGraph_adj hu hv,
      Matrix.offDiagSupportGraph_adj]
    simp [Matrix.submatrix_apply]
  rw [hgraph]
  exact C.connected_toSimpleGraph

/-- Restricting a diagonal-eigenmatrix relation `X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix`
to a connected component `C` of `X.toMatrix.offDiagSupportGraph` yields
`(X|_C) ^ 2 = Matrix.diagonal (d ∘ Subtype.val) * (X|_C)`. -/
theorem connectedComponent_submatrix_sq_eq_diagonal_mul {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    {d : Fin n → ℝ} (hsq : X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix)
    (C : SimpleGraph.ConnectedComponent X.toMatrix.offDiagSupportGraph) [Fintype C.supp] :
    (X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val) ^ 2 =
      Matrix.diagonal (d ∘ Subtype.val) *
        X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val := by
  classical
  ext u v
  rw [sq, Matrix.mul_apply, Matrix.diagonal_mul, Function.comp_apply, Matrix.submatrix_apply]
  simp only [Matrix.submatrix_apply]
  have hsub : ∑ w : C.supp, X.toMatrix u.1 w.1 * X.toMatrix w.1 v.1 =
      ∑ k ∈ Finset.univ.filter (· ∈ C.supp), X.toMatrix u.1 k * X.toMatrix k v.1 :=
    (Finset.sum_subtype (Finset.univ.filter (· ∈ C.supp)) (fun _ ↦ by simp)
      (fun k ↦ X.toMatrix u.1 k * X.toMatrix k v.1)).symm
  have hall : ∑ k ∈ Finset.univ.filter (· ∈ C.supp), X.toMatrix u.1 k * X.toMatrix k v.1 =
      ∑ k : Fin n, X.toMatrix u.1 k * X.toMatrix k v.1 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hk_not : k ∉ C.supp := by simpa using hk
    rw [toMatrix_eq_zero_of_mem_supp_of_notMem_supp u.2 hk_not, zero_mul]
  have hEntry : (X.toMatrix ^ 2) u.1 v.1 = d u.1 * X.toMatrix u.1 v.1 := by
    rw [hsq, Matrix.diagonal_mul]
  rw [hsub, hall, ← Matrix.mul_apply, ← sq, hEntry]

private lemma isLinOptFixedPt_elliptope_of_isBlockIrreducible_of_sq_eq_diagonal_mul {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ elliptope n)
    (hIrr : X.toMatrix.IsBlockIrreducible) {d : Fin n → ℝ}
    (hsq : X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix) :
    IsLinOptFixedPt (elliptope n) X := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨hX, fun Z _ ↦ by simp [Subsingleton.elim Z X]⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨γ, _, _, hsq_γ⟩ :=
      exists_const_ge_one_of_isBlockIrreducible_of_sq_eq_diagonal_mul hX hIrr hsq
    exact (isLinOptFixedPt_elliptope_iff_exists_orthonormal_sum hn_pos hX hIrr rfl).mpr
      (exists_orthonormal_sum_of_sq_eq_smul hn_pos hX hsq_γ rfl)

/-- If `X ∈ elliptope n` satisfies `X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix`, then for any
connected component `C` of `X.toMatrix.offDiagSupportGraph` and equivalence `e : Fin m ≃ C.supp`,
the bundled principal submatrix on `Fin m` belongs to `elliptope m`, is block-irreducible, and is a
fixed point of iterated linear optimization over `elliptope m`. -/
theorem isLinOptFixedPt_connectedComponent_submatrix {n m : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ elliptope n) {d : Fin n → ℝ}
    (hsq : X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix)
    (C : SimpleGraph.ConnectedComponent X.toMatrix.offDiagSupportGraph) (e : Fin m ≃ C.supp) :
    let X_C : Matrix.SymmFrobenius (Fin m) :=
      ofIsSymm (X.toMatrix.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e))
        (X.isSymm_toMatrix.submatrix _)
    X_C ∈ elliptope m ∧
      X_C.toMatrix.IsBlockIrreducible ∧
      IsLinOptFixedPt (elliptope m) X_C := by
  classical
  let _ : Fintype C.supp := Fintype.ofFinite C.supp
  dsimp only
  obtain ⟨_, hpsd, hstd, hirr⟩ := connectedComponent_submatrix_props hX C
  let X_C : Matrix.SymmFrobenius (Fin m) :=
    ofIsSymm (X.toMatrix.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e))
      (X.isSymm_toMatrix.submatrix _)
  have hsub_eq : X_C.toMatrix =
      (X.toMatrix.submatrix (Subtype.val : C.supp → Fin n) Subtype.val).submatrix e e := by
    ext i j; rfl
  have hXC_mem : X_C ∈ elliptope m := by
    rw [mem_elliptope_iff_posSemidef_and_isStandardized, hsub_eq]
    exact ⟨hpsd.submatrix e, hstd.submatrix e⟩
  have hXC_irr : X_C.toMatrix.IsBlockIrreducible := by
    rw [hsub_eq]
    exact hirr.submatrix_equiv e
  have hsq_C := connectedComponent_submatrix_sq_eq_diagonal_mul hsq C
  have hXC_sq : X_C.toMatrix ^ 2 = Matrix.diagonal (d ∘ Subtype.val ∘ e) * X_C.toMatrix := by
    ext i j
    rw [hsub_eq, sq, Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [Matrix.submatrix_apply, Function.comp_apply]
    rw [Equiv.sum_comp e (fun w : C.supp ↦ X.toMatrix (e i).1 w.1 * X.toMatrix w.1 (e j).1)]
    have hij := congrFun₂ hsq_C (e i) (e j)
    rw [sq, Matrix.mul_apply, Matrix.diagonal_mul] at hij
    simpa only [Matrix.submatrix_apply, Function.comp_apply] using hij
  exact ⟨hXC_mem, hXC_irr,
    isLinOptFixedPt_elliptope_of_isBlockIrreducible_of_sq_eq_diagonal_mul hXC_mem hXC_irr hXC_sq⟩

private lemma exists_normalCone_decomp_of_sq_eq_diagonal_mul {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ elliptope n) {d : Fin n → ℝ}
    (hsq : X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix) :
    ∃ (g : Fin n → ℝ) (M : Matrix.SymmFrobenius (Fin n)),
      M.toMatrix.PosSemidef ∧ ⟪X, M⟫_ℝ = 0 ∧
        X.toMatrix = Matrix.diagonal g - M.toMatrix := by
  classical
  let G := X.toMatrix.offDiagSupportGraph
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ C : G.ConnectedComponent, Fintype C.supp := fun C ↦ Fintype.ofFinite _
  let e : ∀ C : G.ConnectedComponent, Fin (Fintype.card C.supp) ≃ C.supp :=
    fun C ↦ (Fintype.equivFin C.supp).symm
  have hcomp_cone : ∀ C : G.ConnectedComponent,
      ∃ (g_C : Fin (Fintype.card C.supp) → ℝ)
        (M_C : Matrix.SymmFrobenius (Fin (Fintype.card C.supp))),
        M_C.toMatrix.PosSemidef ∧
        ⟪ofIsSymm (X.toMatrix.submatrix (Subtype.val ∘ e C) (Subtype.val ∘ e C))
            (X.isSymm_toMatrix.submatrix _), M_C⟫_ℝ = 0 ∧
        X.toMatrix.submatrix (Subtype.val ∘ e C) (Subtype.val ∘ e C) =
          Matrix.diagonal g_C - M_C.toMatrix := fun C ↦ by
    have hfp_C := (isLinOptFixedPt_connectedComponent_submatrix hX hsq C (e C)).2.2
    exact (mem_convexNormalCone_elliptope_iff.mp
      (isLinOptFixedPt_iff_mem_convexNormalCone.mp hfp_C)).2
  let g_C : ∀ C : G.ConnectedComponent, Fin (Fintype.card C.supp) → ℝ :=
    fun C ↦ (hcomp_cone C).choose
  let M_C : ∀ C : G.ConnectedComponent, Matrix.SymmFrobenius (Fin (Fintype.card C.supp)) :=
    fun C ↦ (hcomp_cone C).choose_spec.choose
  have hMC_spec : ∀ C : G.ConnectedComponent,
      (M_C C).toMatrix.PosSemidef ∧
      ⟪ofIsSymm (X.toMatrix.submatrix (Subtype.val ∘ e C) (Subtype.val ∘ e C))
          (X.isSymm_toMatrix.submatrix _), M_C C⟫_ℝ = 0 ∧
      X.toMatrix.submatrix (Subtype.val ∘ e C) (Subtype.val ∘ e C) =
        Matrix.diagonal (g_C C) - (M_C C).toMatrix :=
    fun C ↦ (hcomp_cone C).choose_spec.choose_spec
  let g : Fin n → ℝ := fun i ↦
    g_C (G.connectedComponentMk i) ((e (G.connectedComponentMk i)).symm ⟨i, rfl⟩)
  let M_entry : ∀ C : G.ConnectedComponent, C.supp → C.supp → ℝ :=
    fun C u v ↦ (M_C C).toMatrix ((e C).symm u) ((e C).symm v)
  let M_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if h : G.connectedComponentMk i = G.connectedComponentMk j then
      M_entry (G.connectedComponentMk i) ⟨i, rfl⟩ ⟨j, h.symm⟩
    else 0
  have hM_of_ne : ∀ {i j : Fin n}, G.connectedComponentMk i ≠ G.connectedComponentMk j →
      M_mat i j = 0 := fun {i j} hij ↦ by
    dsimp only [M_mat]
    rw [Matrix.of_apply, dite_eq_right_of_eq_false (eq_false hij)]
  have hM_entry_eq : ∀ (C : G.ConnectedComponent) (u v : C.supp),
      M_mat u.1 v.1 = M_entry C u v := fun C ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
    have h1 : G.connectedComponentMk i = C := hi
    have h2 : G.connectedComponentMk j = C := hj
    have hij : G.connectedComponentMk i = G.connectedComponentMk j := h1.trans h2.symm
    dsimp only [M_mat]
    rw [Matrix.of_apply, dite_eq_left_of_eq_true (eq_true hij)]
    cases h1
    rfl
  have hM_symm : M_mat.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    by_cases h : G.connectedComponentMk j = G.connectedComponentMk i
    · let C := G.connectedComponentMk j
      rw [hM_entry_eq C ⟨j, rfl⟩ ⟨i, h.symm⟩, hM_entry_eq C ⟨i, h.symm⟩ ⟨j, rfl⟩]
      exact (M_C C).toMatrix_apply_comm _ _
    · rw [hM_of_ne h, hM_of_ne (Ne.symm h)]
  let M : Matrix.SymmFrobenius (Fin n) := ofIsSymm M_mat hM_symm
  have hM_toMatrix : M.toMatrix = M_mat := rfl
  have hX_decomp : X.toMatrix = Matrix.diagonal g - M.toMatrix := by
    ext i j
    rw [Matrix.sub_apply, hM_toMatrix]
    by_cases h : G.connectedComponentMk i = G.connectedComponentMk j
    · let C := G.connectedComponentMk i
      have hi : i ∈ C.supp := rfl
      have hj : j ∈ C.supp := h.symm
      rw [hM_entry_eq C ⟨i, hi⟩ ⟨j, hj⟩]
      have hblock := congrFun₂ (hMC_spec C).2.2 ((e C).symm ⟨i, hi⟩) ((e C).symm ⟨j, hj⟩)
      simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply,
        Matrix.sub_apply] at hblock
      refine hblock.trans ?_
      congr 1
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal_apply_eq, g, C]
      · have hne_idx : (e C).symm ⟨i, hi⟩ ≠ (e C).symm ⟨j, hj⟩ := fun heq ↦
          hij (congrArg Subtype.val ((e C).symm.injective heq))
        simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hne_idx]
    · have hij : i ≠ j := fun heq ↦ h (congrArg G.connectedComponentMk heq)
      have hX0 : X.toMatrix i j = 0 :=
        toMatrix_eq_zero_of_connectedComponent_ne h (rfl : i ∈ (G.connectedComponentMk i).supp)
          (rfl : j ∈ (G.connectedComponentMk j).supp)
      rw [hX0, Matrix.diagonal_apply_ne _ hij, hM_of_ne h, sub_zero]
  let φ : ∀ C : G.ConnectedComponent, Fin (Fintype.card C.supp) ↪ Fin n :=
    fun C ↦ ⟨fun u ↦ (e C u).1, Subtype.val_injective.comp (e C).injective⟩
  have hfilter_eq : ∀ C : G.ConnectedComponent,
      Finset.univ.filter (fun i : Fin n ↦ G.connectedComponentMk i = C) =
        Finset.univ.map (φ C) := fun C ↦ by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, φ,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨(e C).symm ⟨i, hi⟩, by simp⟩, fun ⟨u, hu⟩ ↦ hu ▸ (e C u).2⟩
  have hM_psd : M.toMatrix.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨M.isHermitian_toMatrix, fun z ↦ ?_⟩
    rw [hM_toMatrix]
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    rw [← Finset.sum_fiberwise Finset.univ G.connectedComponentMk]
    refine Finset.sum_nonneg fun C _ ↦ ?_
    have hinner_C : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.connectedComponentMk i = C),
        z i * (∑ j : Fin n, M_mat i j * z j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ G.connectedComponentMk j = C),
            z i * M_mat i j * z j := fun i hi ↦ by
      have hiC : G.connectedComponentMk i = C := (Finset.mem_filter.mp hi).2
      rw [Finset.mul_sum]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm)
      have hjC : G.connectedComponentMk j ≠ C := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
      rw [hM_of_ne (fun heq ↦ hjC (heq.symm.trans hiC)), zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hinner_C, hfilter_eq C, Finset.sum_map]
    have hpsd_C := (hMC_spec C).1.dotProduct_mulVec_nonneg (fun u ↦ z (e C u).1)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc] at hpsd_C
    refine le_of_le_of_eq hpsd_C (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [φ, Function.Embedding.coeFn_mk]
    rw [hM_entry_eq C (e C u) (e C v)]
    simp [M_entry]
  have hXM : ⟪X, M⟫_ℝ = 0 := by
    rw [inner_eq_sum, hM_toMatrix,
      ← Finset.sum_fiberwise Finset.univ G.connectedComponentMk]
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    have hinner_C : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.connectedComponentMk i = C),
        (∑ j : Fin n, X.toMatrix i j * M_mat i j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ G.connectedComponentMk j = C),
            X.toMatrix i j * M_mat i j := fun i hi ↦ by
      have hiC : G.connectedComponentMk i = C := (Finset.mem_filter.mp hi).2
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hjC : G.connectedComponentMk j ≠ C := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
      rw [hM_of_ne (fun heq ↦ hjC (heq.symm.trans hiC)), mul_zero]
    rw [Finset.sum_congr rfl hinner_C, hfilter_eq C, Finset.sum_map]
    have h0_C := (hMC_spec C).2.1
    rw [inner_eq_sum] at h0_C
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans h0_C
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [φ, Function.Embedding.coeFn_mk]
    rw [hM_entry_eq C (e C u) (e C v)]
    simp [M_entry]
  exact ⟨g, M, hM_psd, hXM, hX_decomp⟩

/-- **Algebraic characterization of fixed points in the elliptope**: a matrix `X ∈ elliptope n` is
a fixed point of iterated linear optimization over `elliptope n` if and only if there exists
`d : Fin n → ℝ` such that `X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix`. -/
theorem isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ elliptope n) :
    IsLinOptFixedPt (elliptope n) X ↔
      ∃ d : Fin n → ℝ, X.toMatrix ^ 2 = Matrix.diagonal d * X.toMatrix := by
  refine ⟨fun hfp ↦ ?_, fun ⟨d, hsq⟩ ↦ ?_⟩
  · obtain ⟨hsq, _⟩ := sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt hfp
    exact ⟨fun i ↦ ∑ j, X.toMatrix i j ^ 2, hsq⟩
  · obtain ⟨g, M, hM_psd, hXM, hX_decomp⟩ :=
      exists_normalCone_decomp_of_sq_eq_diagonal_mul hX hsq
    rw [isLinOptFixedPt_iff_mem_convexNormalCone, mem_convexNormalCone_elliptope_iff]
    exact ⟨hX, g, M, hM_psd, hXM, hX_decomp⟩

end ConnectedComponentAndGlobalTheorem

end Papers.arxiv_2012_02213
