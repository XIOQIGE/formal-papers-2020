module

public import Papers.arxiv_2012_12705.EuclideanDistance
public import Papers.arxiv_2012_12705.Inverse

/-!
# Eigenvalue Interlacing for Distance and Special Laplacian Matrices of Even Helm Graphs

Complete spectral sign patterns and Cauchy eigenvalue interlacing between the special Laplacian
matrix $\mathcal{L}$ (`SimpleGraph.helmSpecialLaplacian n`), its Moore–Penrose pseudoinverse
$\mathcal{L}^\dagger$ (`(SimpleGraph.helmSpecialLaplacian n).pinv`), and the all-pairs shortest-path
distance matrix $D(H_n)$ (`(SimpleGraph.helmGraph n).distanceMatrix ℝ`) for helm graphs $H_n$ built
from wheel graphs $W_n$ on an even number of vertices $n \ge 4$, together with joint concrete
specializations on $H_4$ and $H_6$, following Goel (2021), *"On distance matrices of helm graphs
obtained from wheel graphs with an even number of vertices"*
(`main.tex`).

## Main declarations

* **Sorted eigenvalues of `helmSpecialLaplacian` and its Moore–Penrose pseudoinverse
  (`SimpleGraph`)**:
  `SimpleGraph.helmSpecialLaplacian_eigenvalues₀_last_eq_zero`,
  `SimpleGraph.helmSpecialLaplacian_eigenvalues₀_pos`,
  `SimpleGraph.pinv_helmSpecialLaplacian_eigenvalues₀_last_eq_zero`,
  `SimpleGraph.pinv_helmSpecialLaplacian_eigenvalues₀_eq_inv`.
* **Eigenvalue interlacing between `helmSpecialLaplacian` and `(helmGraph n).distanceMatrix ℝ`
  (`SimpleGraph`)**:
  `SimpleGraph.neg_two_div_helmSpecialLaplacian_eigenvalues₀_zero_neg`,
  `SimpleGraph.distanceMatrix_helmGraph_eigenvalues₀_succ_le_neg_two_div`,
  `SimpleGraph.neg_two_div_helmSpecialLaplacian_eigenvalues₀_le_distanceMatrix_eigenvalues₀`,
  `SimpleGraph.helmGraph_eigenvalues₀_interlacing`.
* **Concrete joint specializations for $H_4$ and $H_6$ (`SimpleGraph`)**:
  `SimpleGraph.helmGraph_four_main_results`,
  `SimpleGraph.helmGraph_six_main_results`.

## Source correspondence

Anchored to `main.tex`:

* Section 3.3, eigenvalue ordering of $\mathcal{L}$ and $\mathcal{L}^\dagger$ (lines 830--831 and
  838--839):
  `SimpleGraph.helmSpecialLaplacian_eigenvalues₀_last_eq_zero`,
  `SimpleGraph.helmSpecialLaplacian_eigenvalues₀_pos`,
  `SimpleGraph.pinv_helmSpecialLaplacian_eigenvalues₀_last_eq_zero`,
  `SimpleGraph.pinv_helmSpecialLaplacian_eigenvalues₀_eq_inv`.
* Section 3.3, interlacing theorem between the sorted eigenvalues of $\mathcal{L}$ and $D(H_n)$
  (lines 828--851):
  `SimpleGraph.neg_two_div_helmSpecialLaplacian_eigenvalues₀_zero_neg`,
  `SimpleGraph.distanceMatrix_helmGraph_eigenvalues₀_succ_le_neg_two_div`,
  `SimpleGraph.neg_two_div_helmSpecialLaplacian_eigenvalues₀_le_distanceMatrix_eigenvalues₀`,
  `SimpleGraph.helmGraph_eigenvalues₀_interlacing`.
* Sections 2--3.3, joint intended-domain witnesses for $H_4$ and $H_6$:
  `SimpleGraph.helmGraph_four_main_results`,
  `SimpleGraph.helmGraph_six_main_results`.

## Formalization notes

None.
-/

@[expose] public section

open SimpleGraph
open Module (finrank)
open scoped InnerProductSpace Matrix

namespace Papers.«arxiv_2012_12705»

/-! ### 1. Sorted Eigenvalues of `helmSpecialLaplacian` and its Moore–Penrose Pseudoinverse -/

section LaplacianAndPinvEigenvalues

/-- For every even `n ≥ 4`, the smallest sorted eigenvalue (at index `2 * n - 2`) of
`SimpleGraph.helmSpecialLaplacian n` is `0`. -/
theorem helmSpecialLaplacian_eigenvalues₀_last_eq_zero {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (isHermitian_helmSpecialLaplacian n).eigenvalues₀
      ⟨2 * n - 2, by rw [Fintype.card_fin]; omega⟩ = 0 :=
  (posSemidef_helmSpecialLaplacian hn heven).eigenvalues₀_eq_zero_of_rank_le
    (rank_helmSpecialLaplacian hn heven).le ⟨2 * n - 2, by rw [Fintype.card_fin]; omega⟩ le_rfl

/-- For every even `n ≥ 4`, the first `2 * n - 2` decreasingly sorted eigenvalues of
`SimpleGraph.helmSpecialLaplacian n` (all indices `k` with `k.val < 2 * n - 2`) are strictly
positive. -/
theorem helmSpecialLaplacian_eigenvalues₀_pos {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (k : Fin (Fintype.card (Fin (2 * n - 1)))) (hk : k.val < 2 * n - 2) :
    0 < (isHermitian_helmSpecialLaplacian n).eigenvalues₀ k := by
  have hpsd := posSemidef_helmSpecialLaplacian hn heven
  by_contra hnotpos
  have hk0 : (isHermitian_helmSpecialLaplacian n).eigenvalues₀ k = 0 :=
    le_antisymm (not_lt.mp hnotpos) (hpsd.eigenvalues₀_nonneg k)
  have htail : ∀ i : Fin (Fintype.card (Fin (2 * n - 1))), k.val ≤ (i : ℕ) →
      hpsd.isHermitian.eigenvalues₀ i = 0 := fun i hi ↦
    le_antisymm
      (((isHermitian_helmSpecialLaplacian n).eigenvalues₀_antitone
        (Fin.le_def.mpr hi)).trans_eq hk0)
      (hpsd.eigenvalues₀_nonneg i)
  have hrank : (helmSpecialLaplacian n).rank ≤ k.val :=
    (hpsd.rank_le_iff_eigenvalues₀_eq_zero k.val).mpr htail
  rw [rank_helmSpecialLaplacian hn heven] at hrank
  omega

private lemma helmSpecialLaplacian_mulVec_eigenvector {n : ℕ}
    (j : Fin (Fintype.card (Fin (2 * n - 1)))) :
    let hL := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_helmSpecialLaplacian n)
    helmSpecialLaplacian n *ᵥ (hL.eigenvectorBasis finrank_euclideanSpace j).ofLp =
      (isHermitian_helmSpecialLaplacian n).eigenvalues₀ j •
        (hL.eigenvectorBasis finrank_euclideanSpace j).ofLp := by
  intro hL
  have heig := congrArg WithLp.ofLp (hL.apply_eigenvectorBasis finrank_euclideanSpace j)
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.IsHermitian.eigenvalues₀] using heig

private lemma one_dotProduct_eigenvector_helmSpecialLaplacian_eq_zero {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) {j : Fin (Fintype.card (Fin (2 * n - 1)))} (hj : j.val < 2 * n - 2) :
    let hL := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_helmSpecialLaplacian n)
    (1 : Fin (2 * n - 1) → ℝ) ⬝ᵥ (hL.eigenvectorBasis finrank_euclideanSpace j).ofLp = 0 := by
  intro hL
  set v := (hL.eigenvectorBasis finrank_euclideanSpace j).ofLp
  have h1L : (1 : Fin (2 * n - 1) → ℝ) ⬝ᵥ (helmSpecialLaplacian n *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, one_vecMul_helmSpecialLaplacian hn heven, zero_dotProduct]
  rw [helmSpecialLaplacian_mulVec_eigenvector j, dotProduct_smul, smul_eq_mul] at h1L
  have hpos := helmSpecialLaplacian_eigenvalues₀_pos hn heven j hj
  exact (mul_eq_zero.mp h1L).resolve_left hpos.ne'

private lemma helmCenteringProj_mulVec_of_one_dotProduct_eq_zero {n : ℕ}
    {v : Fin (2 * n - 1) → ℝ} (hv : (1 : Fin (2 * n - 1) → ℝ) ⬝ᵥ v = 0) :
    helmCenteringProj n *ᵥ v = v := by
  have hsum : ∑ s : Fin (2 * n - 1), v s = 0 := by
    simpa only [dotProduct, Pi.one_apply, one_mul] using hv
  ext r
  simp only [Matrix.mulVec, dotProduct, helmCenteringProj_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hsum, mul_zero, sub_zero]

private lemma pinv_helmSpecialLaplacian_eigenvalues₀_eq_ite {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (k : Fin (Fintype.card (Fin (2 * n - 1)))) :
    (isHermitian_pinv_helmSpecialLaplacian n).eigenvalues₀ k =
      if k.val < 2 * n - 2 then
        1 / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
          ⟨2 * n - 3 - k.val, by have := Fintype.card_fin (2 * n - 1); omega⟩
      else 0 := by
  let N := Fintype.card (Fin (2 * n - 1))
  have hN : N = 2 * n - 1 := Fintype.card_fin _
  have hL := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_helmSpecialLaplacian n)
  have hP := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_pinv_helmSpecialLaplacian n)
  let b := hL.eigenvectorBasis finrank_euclideanSpace
  let σFun : Fin N → Fin N := fun i ↦
    if i.val < 2 * n - 2 then ⟨2 * n - 3 - i.val, by omega⟩
    else ⟨2 * n - 2, by omega⟩
  have hσ_invol : ∀ i : Fin N, σFun (σFun i) = i := fun i ↦ by
    have hi_lt : i.val < 2 * n - 1 := by omega
    by_cases h1 : i.val < 2 * n - 2
    · have hσ1 : (σFun i).val = 2 * n - 3 - i.val := by
        simp only [σFun, h1, ↓reduceIte]
      have h2 : (σFun i).val < 2 * n - 2 := by omega
      have hσ2 : σFun (σFun i) = ⟨2 * n - 3 - (σFun i).val, by omega⟩ := by
        simp only [σFun, h2, ↓reduceIte]
      rw [hσ2]
      ext
      dsimp only
      omega
    · have hσ1 : (σFun i).val = 2 * n - 2 := by
        simp only [σFun, h1, ↓reduceIte]
      have h2 : ¬ (σFun i).val < 2 * n - 2 := by omega
      have hσ2 : σFun (σFun i) = ⟨2 * n - 2, by omega⟩ := by
        simp only [σFun, h2, ↓reduceIte]
      rw [hσ2]
      ext
      dsimp only
      omega
  let σ : Fin N ≃ Fin N :=
    { toFun := σFun
      invFun := σFun
      left_inv := hσ_invol
      right_inv := hσ_invol }
  let w : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin (2 * n - 1))) := b.reindex σ
  let μ : Fin N → ℝ := fun i ↦
    if i.val < 2 * n - 2 then
      1 / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ ⟨2 * n - 3 - i.val, by omega⟩
    else 0
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    have hij_val : i.val ≤ j.val := Fin.le_def.mp hij
    dsimp only [μ]
    split_ifs with hj_lt hi_lt hi_lt
    · let i' : Fin N := ⟨2 * n - 3 - i.val, by omega⟩
      let j' : Fin N := ⟨2 * n - 3 - j.val, by omega⟩
      have hji : j' ≤ i' := Fin.le_def.mpr (by dsimp only [i', j']; omega)
      have hpos := helmSpecialLaplacian_eigenvalues₀_pos hn heven i' (by dsimp only [i']; omega)
      exact one_div_le_one_div_of_le hpos
        ((isHermitian_helmSpecialLaplacian n).eigenvalues₀_antitone hji)
    · omega
    · have hpos := helmSpecialLaplacian_eigenvalues₀_pos hn heven
        ⟨2 * n - 3 - i.val, by omega⟩ (by dsimp only; omega)
      exact le_of_lt (one_div_pos.mpr hpos)
    · exact le_rfl
  have hw : ∀ i : Fin N,
      Matrix.toEuclideanLin (helmSpecialLaplacian n).pinv (w i) = (μ i : ℝ) • w i := fun i ↦ by
    have hwi : w i = b (σFun i) := OrthonormalBasis.reindex_apply b σ i
    rw [hwi]
    apply WithLp.ofLp_injective
    rw [Matrix.toLpLin_apply, WithLp.ofLp_smul]
    dsimp only [σFun, μ]
    split_ifs with hi_lt
    · set j : Fin N := ⟨2 * n - 3 - i.val, by omega⟩
      have hj_lt : j.val < 2 * n - 2 := by dsimp only [j]; omega
      have horth := one_dotProduct_eigenvector_helmSpecialLaplacian_eq_zero hn heven hj_lt
      have hproj := helmCenteringProj_mulVec_of_one_dotProduct_eq_zero (n := n) horth
      have hPL := congrArg ((helmSpecialLaplacian n).pinv *ᵥ ·)
        (helmSpecialLaplacian_mulVec_eigenvector j)
      rw [Matrix.mulVec_mulVec, pinv_mul_helmSpecialLaplacian hn heven, hproj,
        Matrix.mulVec_smul] at hPL
      have hpos := helmSpecialLaplacian_eigenvalues₀_pos hn heven j hj_lt
      have hinv := congrArg ((1 / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ j) • ·) hPL
      rw [smul_smul, one_div_mul_cancel hpos.ne', one_smul] at hinv
      exact hinv.symm
    · set j : Fin N := ⟨2 * n - 2, by omega⟩
      have hLj : helmSpecialLaplacian n *ᵥ (b j).ofLp = 0 := by
        rw [helmSpecialLaplacian_mulVec_eigenvector j,
          helmSpecialLaplacian_eigenvalues₀_last_eq_zero hn heven, zero_smul]
      obtain ⟨c, hc⟩ := (helmSpecialLaplacian_mulVec_eq_zero_iff hn heven _).mp hLj
      rw [hc, Matrix.mulVec_smul, pinv_helmSpecialLaplacian_mulVec_one hn heven, smul_zero,
        zero_smul]
  have heq := hP.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hμ_anti hw
  simpa only [Matrix.IsHermitian.eigenvalues₀, μ, N] using congrFun heq k

/-- For every even `n ≥ 4`, the smallest sorted eigenvalue (at index `2 * n - 2`) of the
Moore–Penrose pseudoinverse `(helmSpecialLaplacian n).pinv` is `0`. -/
theorem pinv_helmSpecialLaplacian_eigenvalues₀_last_eq_zero {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (isHermitian_pinv_helmSpecialLaplacian n).eigenvalues₀
      ⟨2 * n - 2, by rw [Fintype.card_fin]; omega⟩ = 0 := by
  rw [pinv_helmSpecialLaplacian_eigenvalues₀_eq_ite hn heven]
  simp

/-- For every even `n ≥ 4` and `k < 2 * n - 2`, the `k`-th decreasingly sorted eigenvalue of the
Moore–Penrose pseudoinverse `(helmSpecialLaplacian n).pinv` equals the reciprocal of the
`(2 * n - 3 - k)`-th sorted eigenvalue of `helmSpecialLaplacian n`. -/
theorem pinv_helmSpecialLaplacian_eigenvalues₀_eq_inv {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {k : ℕ} (hk : k < 2 * n - 2) :
    (isHermitian_pinv_helmSpecialLaplacian n).eigenvalues₀
      ⟨k, by rw [Fintype.card_fin]; omega⟩ =
    1 / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
      ⟨2 * n - 3 - k, by rw [Fintype.card_fin]; omega⟩ := by
  rw [pinv_helmSpecialLaplacian_eigenvalues₀_eq_ite hn heven]
  simp [hk]

end LaplacianAndPinvEigenvalues

/-! ### 2. Cauchy Interlacing Between `helmSpecialLaplacian` and `(helmGraph n).distanceMatrix ℝ` -/

section EigenvalueInterlacing

/-- For every even `n ≥ 4`, `-2` divided by the largest sorted eigenvalue of
`helmSpecialLaplacian n` is strictly negative. -/
theorem neg_two_div_helmSpecialLaplacian_eigenvalues₀_zero_neg {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) :
    -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩ < 0 :=
  div_neg_of_neg_of_pos (by norm_num)
    (helmSpecialLaplacian_eigenvalues₀_pos hn heven ⟨0, by rw [Fintype.card_fin]; omega⟩
      (by dsimp only; omega))

private noncomputable def helmInterlacingDiag (n : ℕ) (hn : 4 ≤ n) : Fin (2 * n - 2) → ℝ :=
  fun j ↦ -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
    ⟨j.val, by have := Fintype.card_fin (2 * n - 1); omega⟩

private lemma isHermitian_diagonal_helmInterlacingDiag {n : ℕ} (hn : 4 ≤ n) :
    (Matrix.diagonal (helmInterlacingDiag n hn)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isSymm_diagonal _

private lemma antitone_helmInterlacingDiag {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    Antitone (helmInterlacingDiag n hn) := fun i j hij ↦ by
  let i' : Fin (Fintype.card (Fin (2 * n - 1))) :=
    ⟨i.val, by have := Fintype.card_fin (2 * n - 1); omega⟩
  let j' : Fin (Fintype.card (Fin (2 * n - 1))) :=
    ⟨j.val, by have := Fintype.card_fin (2 * n - 1); omega⟩
  have hij' : i' ≤ j' := Fin.le_def.mpr (Fin.le_def.mp hij)
  have hpos := helmSpecialLaplacian_eigenvalues₀_pos hn heven j' j.isLt
  have hle := (isHermitian_helmSpecialLaplacian n).eigenvalues₀_antitone hij'
  have hdiv : 1 / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ i' ≤
      1 / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ j' :=
    one_div_le_one_div_of_le hpos hle
  change -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ j' ≤
    -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ i'
  have h1 : -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ j' =
      -2 * (1 / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ j') := by ring
  have h2 : -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ i' =
      -2 * (1 / (isHermitian_helmSpecialLaplacian n).eigenvalues₀ i') := by ring
  linarith

private lemma eigenvalues_diagonal_helmInterlacingDiag {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (hF : finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2))) = 2 * n - 2) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_diagonal_helmInterlacingDiag hn)).eigenvalues hF =
      helmInterlacingDiag n hn := by
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_diagonal_helmInterlacingDiag hn)
  let eF := EuclideanSpace.basisFun (Fin (2 * n - 2)) ℝ
  have heF : ∀ j : Fin (2 * n - 2),
      Matrix.toEuclideanLin (Matrix.diagonal (helmInterlacingDiag n hn)) (eF j) =
        (helmInterlacingDiag n hn j : ℝ) • eF j := fun j ↦ by
    apply WithLp.ofLp_injective
    ext i
    simp only [eF, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply, PiLp.ofLp_single,
      Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij; ring
    · ring
  exact hS.eigenvalues_eq_of_eigenbasis hF eF (antitone_helmInterlacingDiag hn heven) heF

private lemma inner_distanceMatrix_eigenvector_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) (hmn : 2 * n - 2 ≤ Fintype.card (Fin (2 * n - 1)))
    (i j : Fin (2 * n - 2)) :
    let hL := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_helmSpecialLaplacian n)
    let b := hL.eigenvectorBasis finrank_euclideanSpace
    ⟪Matrix.toEuclideanLin ((helmGraph n).distanceMatrix ℝ) (b (Fin.castLE hmn j)),
        b (Fin.castLE hmn i)⟫_ℝ =
      if i = j then helmInterlacingDiag n hn i else 0 := by
  intro hL b
  set i' : Fin (Fintype.card (Fin (2 * n - 1))) := Fin.castLE hmn i
  set j' : Fin (Fintype.card (Fin (2 * n - 1))) := Fin.castLE hmn j
  have hi_lt : i'.val < 2 * n - 2 := i.isLt
  have hj_lt : j'.val < 2 * n - 2 := j.isLt
  have hj_orth : (1 : Fin (2 * n - 1) → ℝ) ⬝ᵥ (b j').ofLp = 0 :=
    one_dotProduct_eigenvector_helmSpecialLaplacian_eq_zero hn heven hj_lt
  have hvecMulVec_bj : Matrix.vecMulVec (helmVecU n) 1 *ᵥ (b j').ofLp = 0 := by
    have hsum : ∑ s : Fin (2 * n - 1), (b j').ofLp s = 0 := by
      simpa only [dotProduct, Pi.one_apply, one_mul] using hj_orth
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, Pi.zero_apply,
      mul_one, ← Finset.mul_sum, hsum, mul_zero]
  have hLD_bj :
      (helmSpecialLaplacian n * (helmGraph n).distanceMatrix ℝ) *ᵥ (b j').ofLp =
        (-2 : ℝ) • (b j').ofLp := by
    have hLD :
        helmSpecialLaplacian n * (helmGraph n).distanceMatrix ℝ =
          (2 : ℝ) • Matrix.vecMulVec (helmVecU n) 1 - (2 : ℝ) • 1 :=
      eq_sub_of_add_eq (helmSpecialLaplacian_mul_distanceMatrix_add_two hn heven)
    rw [hLD, Matrix.sub_mulVec, Matrix.smul_mulVec, hvecMulVec_bj, smul_zero, zero_sub,
      Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul]
  have hinner_D :
      ⟪Matrix.toEuclideanLin ((helmGraph n).distanceMatrix ℝ) (b j'), b i'⟫_ℝ =
        (b i').ofLp ⬝ᵥ ((helmGraph n).distanceMatrix ℝ *ᵥ (b j').ofLp) := by
    simp only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct]
  have hinner_b : (b i').ofLp ⬝ᵥ (b j').ofLp = if i = j then 1 else 0 := by
    have horth : ⟪b i', b j'⟫_ℝ = if i' = j' then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i' j'
    have hdot : ⟪b i', b j'⟫_ℝ = (b i').ofLp ⬝ᵥ (b j').ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    have hinj : (i' = j') ↔ (i = j) := (Fin.castLE_injective hmn).eq_iff
    rw [← hdot, horth]
    simp only [hinj]
  have hmul :
      (isHermitian_helmSpecialLaplacian n).eigenvalues₀ i' *
          ((b i').ofLp ⬝ᵥ ((helmGraph n).distanceMatrix ℝ *ᵥ (b j').ofLp)) =
        if i = j then -(2 : ℝ) else 0 := by
    calc (isHermitian_helmSpecialLaplacian n).eigenvalues₀ i' *
            ((b i').ofLp ⬝ᵥ ((helmGraph n).distanceMatrix ℝ *ᵥ (b j').ofLp))
        = ((isHermitian_helmSpecialLaplacian n).eigenvalues₀ i' • (b i').ofLp) ⬝ᵥ
            ((helmGraph n).distanceMatrix ℝ *ᵥ (b j').ofLp) := by
            rw [smul_dotProduct, smul_eq_mul]
      _ = (helmSpecialLaplacian n *ᵥ (b i').ofLp) ⬝ᵥ
            ((helmGraph n).distanceMatrix ℝ *ᵥ (b j').ofLp) := by
            rw [helmSpecialLaplacian_mulVec_eigenvector i']
      _ = (b i').ofLp ⬝ᵥ
            ((helmSpecialLaplacian n * (helmGraph n).distanceMatrix ℝ) *ᵥ (b j').ofLp) := by
            nth_rw 1 [← (isSymm_helmSpecialLaplacian n).eq]
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = (b i').ofLp ⬝ᵥ ((-2 : ℝ) • (b j').ofLp) := by rw [hLD_bj]
      _ = (-2 : ℝ) * ((b i').ofLp ⬝ᵥ (b j').ofLp) := by rw [dotProduct_smul, smul_eq_mul]
      _ = if i = j then -(2 : ℝ) else 0 := by
            rw [hinner_b]
            split_ifs <;> ring
  have hpos := helmSpecialLaplacian_eigenvalues₀_pos hn heven i' hi_lt
  rw [hinner_D]
  split_ifs with hij
  · simp only [hij, ↓reduceIte] at hmul
    exact eq_div_iff hpos.ne' |>.mpr (by linarith)
  · simp only [hij, ↓reduceIte] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'

private lemma exists_isometry_helmInterlacingDiag {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ∃ ι : EuclideanSpace ℝ (Fin (2 * n - 2)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n - 1)),
      ∀ x : EuclideanSpace ℝ (Fin (2 * n - 2)),
        ⟪Matrix.toEuclideanLin (Matrix.diagonal (helmInterlacingDiag n hn)) x, x⟫_ℝ =
          ⟪Matrix.toEuclideanLin ((helmGraph n).distanceMatrix ℝ) (ι x), ι x⟫_ℝ := by
  have hmn : 2 * n - 2 ≤ Fintype.card (Fin (2 * n - 1)) := by
    rw [Fintype.card_fin]; omega
  let hL := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_helmSpecialLaplacian n)
  let b := hL.eigenvectorBasis finrank_euclideanSpace
  let ι : EuclideanSpace ℝ (Fin (2 * n - 2)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n - 1)) :=
    b.repr.symm.toLinearIsometry.comp (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hmn))
  have hι_eq : ∀ x : EuclideanSpace ℝ (Fin (2 * n - 2)),
      ι x = ∑ j : Fin (2 * n - 2), x j • b (Fin.castLE hmn j) := fun x ↦ by
    rw [← b.sum_repr (ι x)]
    simp only [ι, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    have hsub :
        Finset.univ.map (Fin.castLEEmb hmn) ⊆
          (Finset.univ : Finset (Fin (Fintype.card (Fin (2 * n - 1))))) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearIsometry.piLpExtendByZero_apply_apply]
      rfl
    · intro a _ ha
      have hnot : ¬ a.val < 2 * n - 2 := fun hlt ↦
        ha (Finset.mem_map.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply]
      simp only [hnot, ↓reduceDIte, zero_smul]
  refine ⟨ι, fun x ↦ ?_⟩
  have hlhs :
      ⟪Matrix.toEuclideanLin (Matrix.diagonal (helmInterlacingDiag n hn)) x, x⟫_ℝ =
        ∑ j : Fin (2 * n - 2), x j * x j * helmInterlacingDiag n hn j := by
    simp only [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_diagonal,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hι_eq x, map_sum, sum_inner]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
  rw [map_smul, inner_smul_left, conj_trivial, inner_sum]
  have hinner_sum :
      (∑ i : Fin (2 * n - 2),
        ⟪Matrix.toEuclideanLin ((helmGraph n).distanceMatrix ℝ) (b (Fin.castLE hmn j)),
          x i • b (Fin.castLE hmn i)⟫_ℝ) =
        x j * helmInterlacingDiag n hn j := by
    have hcongr :
        (∑ i : Fin (2 * n - 2),
          ⟪Matrix.toEuclideanLin ((helmGraph n).distanceMatrix ℝ) (b (Fin.castLE hmn j)),
            x i • b (Fin.castLE hmn i)⟫_ℝ) =
          ∑ i : Fin (2 * n - 2), if i = j then x i * helmInterlacingDiag n hn i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right,
        inner_distanceMatrix_eigenvector_helmSpecialLaplacian hn heven hmn i j]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq' Finset.univ]
    simp
  rw [hinner_sum]
  simp [mul_assoc]

/-- Upper Cauchy interlacing bound between `helmSpecialLaplacian n` and
`(helmGraph n).distanceMatrix ℝ`: for every even `n ≥ 4` and `k < 2 * n - 2`, the `(k + 1)`-th
sorted eigenvalue of `(helmGraph n).distanceMatrix ℝ` is at most `-2` divided by the `k`-th sorted
eigenvalue of `helmSpecialLaplacian n`. -/
theorem distanceMatrix_helmGraph_eigenvalues₀_succ_le_neg_two_div {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) {k : ℕ} (hk : k < 2 * n - 2) :
    ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀
        ⟨k + 1, by rw [Fintype.card_fin]; omega⟩ ≤
      -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
        ⟨k, by rw [Fintype.card_fin]; omega⟩ := by
  have hmn : 2 * n - 2 ≤ Fintype.card (Fin (2 * n - 1)) := by
    rw [Fintype.card_fin]; omega
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_diagonal_helmInterlacingDiag hn)
  have hD := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ((helmGraph n).isHermitian_distanceMatrix ℝ)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 1))) = Fintype.card (Fin (2 * n - 1)) :=
    finrank_euclideanSpace
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2))) = 2 * n - 2 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨ι, hST⟩ := exists_isometry_helmInterlacingDiag hn heven
  let kF : Fin (2 * n - 2) := ⟨k, hk⟩
  have hle := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
    hD hS hE hF ι hST hmn kF
  rw [eigenvalues_diagonal_helmInterlacingDiag hn heven hF] at hle
  have hidx : Fin.cast (Nat.add_sub_of_le hmn)
      (kF.addNat (Fintype.card (Fin (2 * n - 1)) - (2 * n - 2))) =
      ⟨k + 1, by rw [Fintype.card_fin]; omega⟩ := by
    ext
    simp only [Fin.val_cast, Fin.val_addNat, kF, Fintype.card_fin]
    omega
  rw [hidx] at hle
  simpa only [Matrix.IsHermitian.eigenvalues₀, helmInterlacingDiag, kF] using hle

/-- Lower Cauchy interlacing bound between `helmSpecialLaplacian n` and
`(helmGraph n).distanceMatrix ℝ`: for every even `n ≥ 4` and `k < 2 * n - 2`, `-2` divided by the
`k`-th sorted eigenvalue of `helmSpecialLaplacian n` is at most the `k`-th sorted eigenvalue of
`(helmGraph n).distanceMatrix ℝ`. -/
theorem neg_two_div_helmSpecialLaplacian_eigenvalues₀_le_distanceMatrix_eigenvalues₀
    {n : ℕ} (hn : 4 ≤ n) (heven : Even n) {k : ℕ} (hk : k < 2 * n - 2) :
    -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
        ⟨k, by rw [Fintype.card_fin]; omega⟩ ≤
      ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀
        ⟨k, by rw [Fintype.card_fin]; omega⟩ := by
  have hmn : 2 * n - 2 ≤ Fintype.card (Fin (2 * n - 1)) := by
    rw [Fintype.card_fin]; omega
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_diagonal_helmInterlacingDiag hn)
  have hD := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ((helmGraph n).isHermitian_distanceMatrix ℝ)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 1))) = Fintype.card (Fin (2 * n - 1)) :=
    finrank_euclideanSpace
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 2))) = 2 * n - 2 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨ι, hST⟩ := exists_isometry_helmInterlacingDiag hn heven
  let kF : Fin (2 * n - 2) := ⟨k, hk⟩
  have hle := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
    hD hS hE hF ι hST hmn kF
  rw [eigenvalues_diagonal_helmInterlacingDiag hn heven hF] at hle
  simpa only [Matrix.IsHermitian.eigenvalues₀, helmInterlacingDiag, kF, Fin.castLE_mk] using hle

/-- Complete spectral sign pattern and eigenvalue interlacing theorem between
`(helmGraph n).distanceMatrix ℝ` and `helmSpecialLaplacian n` for every even `n ≥ 4`:
`D` has one positive eigenvalue and `2 * n - 2` negative eigenvalues, `helmSpecialLaplacian n` has
`2 * n - 2` positive eigenvalues and smallest eigenvalue `0`, and the negative eigenvalues of `D`
interlace the sequence `k ↦ -2 / λ_k`. -/
theorem helmGraph_eigenvalues₀_interlacing {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (0 < ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩) ∧
    (∀ k : Fin (Fintype.card (Fin (2 * n - 1))), 1 ≤ k.val →
        ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀ k < 0) ∧
    ((isHermitian_helmSpecialLaplacian n).eigenvalues₀
        ⟨2 * n - 2, by rw [Fintype.card_fin]; omega⟩ = 0) ∧
    (∀ k : Fin (Fintype.card (Fin (2 * n - 1))), k.val < 2 * n - 2 →
        0 < (isHermitian_helmSpecialLaplacian n).eigenvalues₀ k) ∧
    (-(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ < 0) ∧
    (∀ k : ℕ, (hk : k < 2 * n - 2) →
        ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀
          ⟨k + 1, by rw [Fintype.card_fin]; omega⟩ ≤
        -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩) ∧
    (∀ k : ℕ, 1 ≤ k → (hk : k < 2 * n - 2) →
        -(2 : ℝ) / (isHermitian_helmSpecialLaplacian n).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩ ≤
        ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩) :=
  ⟨distanceMatrix_helmGraph_eigenvalues₀_zero_pos hn,
   distanceMatrix_helmGraph_eigenvalues₀_neg hn heven,
   helmSpecialLaplacian_eigenvalues₀_last_eq_zero hn heven,
   helmSpecialLaplacian_eigenvalues₀_pos hn heven,
   neg_two_div_helmSpecialLaplacian_eigenvalues₀_zero_neg hn heven,
   fun _ hk ↦ distanceMatrix_helmGraph_eigenvalues₀_succ_le_neg_two_div hn heven hk,
   fun _ _ hk ↦ neg_two_div_helmSpecialLaplacian_eigenvalues₀_le_distanceMatrix_eigenvalues₀
     hn heven hk⟩

end EigenvalueInterlacing

/-! ### 3. Joint Concrete Specializations for $H_4$ and $H_6$ -/

section ConcreteSpecializations

/-- Joint concrete specialization for the `7`-vertex, `9`-edge helm graph $H_4$ (`n = 4`),
simultaneously certifying connectivity, edge count, distance determinant `72`, explicit inverse
`(1 / 18) • helmFourExplicitEighteenInv`, special Laplacian positive semidefiniteness, rank `6`,
uniform cofactor `2`, the Euclidean distance matrix property, and the full eigenvalue interlacing
chain. -/
theorem helmGraph_four_main_results :
    (helmGraph 4).Connected ∧
    (helmGraph 4).edgeFinset.card = 9 ∧
    ((helmGraph 4).distanceMatrix ℝ).det = 72 ∧
    ((helmGraph 4).distanceMatrix ℝ)⁻¹ = (1 / 18 : ℝ) • helmFourExplicitEighteenInv ∧
    (helmSpecialLaplacian 4).PosSemidef ∧
    (helmSpecialLaplacian 4).rank = 6 ∧
    (∀ i j : Fin 7, (helmSpecialLaplacian 4).cofactor i j = 2) ∧
    IsEuclideanDistanceMatrix ((helmGraph 4).distanceMatrix ℝ) ∧
    (0 < ((helmGraph 4).isHermitian_distanceMatrix ℝ).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; decide⟩) ∧
    (∀ k : Fin (Fintype.card (Fin 7)), 1 ≤ k.val →
        ((helmGraph 4).isHermitian_distanceMatrix ℝ).eigenvalues₀ k < 0) ∧
    ((isHermitian_helmSpecialLaplacian 4).eigenvalues₀
        ⟨6, by rw [Fintype.card_fin]; decide⟩ = 0) ∧
    (∀ k : Fin (Fintype.card (Fin 7)), k.val < 6 →
        0 < (isHermitian_helmSpecialLaplacian 4).eigenvalues₀ k) ∧
    (-(2 : ℝ) / (isHermitian_helmSpecialLaplacian 4).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; decide⟩ < 0) ∧
    (∀ k : ℕ, (hk : k < 6) →
        ((helmGraph 4).isHermitian_distanceMatrix ℝ).eigenvalues₀
          ⟨k + 1, by rw [Fintype.card_fin]; omega⟩ ≤
        -(2 : ℝ) / (isHermitian_helmSpecialLaplacian 4).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩) ∧
    (∀ k : ℕ, 1 ≤ k → (hk : k < 6) →
        -(2 : ℝ) / (isHermitian_helmSpecialLaplacian 4).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩ ≤
        ((helmGraph 4).isHermitian_distanceMatrix ℝ).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩) := by
  have hn : 4 ≤ 4 := le_rfl
  have heven : Even 4 := ⟨2, rfl⟩
  refine ⟨connected_helmGraph (by decide : 1 ≤ 4),
    (card_edgeFinset_helmGraph hn),
    det_distanceMatrix_helmGraph_four,
    inv_distanceMatrix_helmGraph_four,
    posSemidef_helmSpecialLaplacian hn heven,
    (rank_helmSpecialLaplacian hn heven),
    fun i j ↦ by
      rw [cofactor_helmSpecialLaplacian hn heven i j]
      norm_num,
    isEuclideanDistanceMatrix_distanceMatrix_helmGraph hn,
    helmGraph_eigenvalues₀_interlacing hn heven⟩

/-- Joint concrete specialization for the `11`-vertex, `15`-edge helm graph $H_6$ (`n = 6`),
simultaneously certifying connectivity, edge count, distance determinant `480`, explicit inverse
`(1 / 30) • helmSixExplicitThirtyInv`, special Laplacian positive semidefiniteness, rank `10`,
uniform cofactor `8`, the Euclidean distance matrix property, and the full eigenvalue interlacing
chain. -/
theorem helmGraph_six_main_results :
    (helmGraph 6).Connected ∧
    (helmGraph 6).edgeFinset.card = 15 ∧
    ((helmGraph 6).distanceMatrix ℝ).det = 480 ∧
    ((helmGraph 6).distanceMatrix ℝ)⁻¹ = (1 / 30 : ℝ) • helmSixExplicitThirtyInv ∧
    (helmSpecialLaplacian 6).PosSemidef ∧
    (helmSpecialLaplacian 6).rank = 10 ∧
    (∀ i j : Fin 11, (helmSpecialLaplacian 6).cofactor i j = 8) ∧
    IsEuclideanDistanceMatrix ((helmGraph 6).distanceMatrix ℝ) ∧
    (0 < ((helmGraph 6).isHermitian_distanceMatrix ℝ).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; decide⟩) ∧
    (∀ k : Fin (Fintype.card (Fin 11)), 1 ≤ k.val →
        ((helmGraph 6).isHermitian_distanceMatrix ℝ).eigenvalues₀ k < 0) ∧
    ((isHermitian_helmSpecialLaplacian 6).eigenvalues₀
        ⟨10, by rw [Fintype.card_fin]; decide⟩ = 0) ∧
    (∀ k : Fin (Fintype.card (Fin 11)), k.val < 10 →
        0 < (isHermitian_helmSpecialLaplacian 6).eigenvalues₀ k) ∧
    (-(2 : ℝ) / (isHermitian_helmSpecialLaplacian 6).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; decide⟩ < 0) ∧
    (∀ k : ℕ, (hk : k < 10) →
        ((helmGraph 6).isHermitian_distanceMatrix ℝ).eigenvalues₀
          ⟨k + 1, by rw [Fintype.card_fin]; omega⟩ ≤
        -(2 : ℝ) / (isHermitian_helmSpecialLaplacian 6).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩) ∧
    (∀ k : ℕ, 1 ≤ k → (hk : k < 10) →
        -(2 : ℝ) / (isHermitian_helmSpecialLaplacian 6).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩ ≤
        ((helmGraph 6).isHermitian_distanceMatrix ℝ).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩) := by
  have hn : 4 ≤ 6 := by decide
  have heven : Even 6 := ⟨3, rfl⟩
  refine ⟨connected_helmGraph (by decide : 1 ≤ 6),
    (card_edgeFinset_helmGraph hn),
    det_distanceMatrix_helmGraph_six,
    inv_distanceMatrix_helmGraph_six,
    posSemidef_helmSpecialLaplacian hn heven,
    (rank_helmSpecialLaplacian hn heven),
    fun i j ↦ by
      rw [cofactor_helmSpecialLaplacian hn heven i j]
      norm_num,
    isEuclideanDistanceMatrix_distanceMatrix_helmGraph hn,
    helmGraph_eigenvalues₀_interlacing hn heven⟩

end ConcreteSpecializations

end Papers.«arxiv_2012_12705»
