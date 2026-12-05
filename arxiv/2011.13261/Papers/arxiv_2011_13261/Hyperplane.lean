module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee, "A
   Pythagorean theorem for partitioned matrices", arXiv:2011.13261,
   https://arxiv.org/abs/2011.13261, DOI: https://doi.org/10.1090/proc/15677. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13261.Pythagorean

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Singular Values of Hyperplane Compressions (`arXiv:2011.13261`, Section 3 & Introduction)

Formalization of Section 3 and Introduction Corollary  of Jean-Christophe Bourin
and Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*
(`main.tex`): the singular-value version of Cauchy's interlacing
theorem for compressions onto hyperplanes `(ℂ ∙ h)ᗮ`, its normal-matrix specialization, exact
singular-value formulas for unitary matrices in arbitrary dimension and a sharpness witness on
`Fin 2`, and the variation bounds for block submatrices and hyperplane compressions.

## Main declarations

- `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_sq_bounds`,
  `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_bounds`: squared and unsquared
  singular-value Cauchy interlacing bounds for hyperplane compressions
  `hyperplaneCompression A (ℂ ∙ h)ᗮ`.
- `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_sq_bounds_of_isNormal`:
  normal-matrix specialization (`[IsStarNormal A]`).
- `Papers.arxiv_2011_13261.norm_inner_le_hyperplaneCompression_singularValues_unitary`: lower
  bound `|⟪h, V h⟫| ≤ σ_j(V_{(ℂ ∙ h)ᗮ})` for unitary `V` and `j + 1 < d`.
- `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_unitary_eq_one_of_lt`,
  `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_unitary_last`: exact unitary
  hyperplane compression singular values (`σ_j = 1` for `j + 2 < d` and `σ_{d-2} = |⟪h, V h⟫|`).
- `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_sharpness_fin_two`: concrete
  `2 × 2` unitary rotation witness attaining exact equality in the hyperplane lower bound with
  `0 < |⟪h, V h⟫| < 1`.
- `Papers.arxiv_2011_13261.singularValues_sq_sub_block_le`: singular-value variation bound
  `σ_j(A)² - σ_j(P.block A k)² ≤ ∑ l ≠ k, σ₀(P.block A l)²` for compatible block partitions.
- `Papers.arxiv_2011_13261.singularValues_sq_sub_hyperplaneCompression_le`: singular-value
  variation bound `σ_j(A)² - σ_j(A_{(ℂ ∙ h)ᗮ})² ≤ ‖A h‖² + ‖Aᴴ h‖² - |⟪h, A h⟫|²`.

## Source correspondence

- `main.tex`:
  - Section 1:
    `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_sq_bounds_of_isNormal`.
  - Section 3:
    `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_sq_bounds`.
  - Section 3 (line 377):
    `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_bounds`.
  - Section 3 (remark, lines 377–378):
    `Papers.arxiv_2011_13261.norm_inner_le_hyperplaneCompression_singularValues_unitary`,
    `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_unitary_eq_one_of_lt`,
    `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_unitary_last`,
    `Papers.arxiv_2011_13261.hyperplaneCompression_singularValues_sharpness_fin_two`.
  - Section 3:
    `Papers.arxiv_2011_13261.singularValues_sq_sub_block_le`.
  - Section 3:
    `Papers.arxiv_2011_13261.singularValues_sq_sub_hyperplaneCompression_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_13261

open Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Rank-One Column and Row Singular-Value Helpers -/

section Helpers

private lemma singularValues_one_col_sq {m : ℕ} (v : Matrix (Fin m) (Fin 1) ℂ) :
    v.toEuclideanLin.singularValues 0 ^ 2 = ∑ i : Fin m, ‖v i 0‖ ^ 2 := by
  have h1 := schattenNorm_two_sq v
  have h2 := schattenNorm_two_sq_eq_re_trace_conjTranspose_mul v
  rw [Fintype.card_fin, Fin.sum_univ_one] at h1
  change schattenNorm 2 v ^ 2 = v.toEuclideanLin.singularValues 0 ^ 2 at h1
  rw [← h1, h2, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma singularValues_one_col_one {m : ℕ} (v : Matrix (Fin m) (Fin 1) ℂ) :
    v.toEuclideanLin.singularValues 1 = 0 :=
  v.toEuclideanLin.singularValues_of_finrank_le (by simp)

private lemma singularValues_one_row_sq {m : ℕ} (w : Matrix (Fin 1) (Fin m) ℂ) :
    w.toEuclideanLin.singularValues 0 ^ 2 = ∑ j : Fin m, ‖w 0 j‖ ^ 2 := by
  have hadj : w.toEuclideanLin.singularValues 0 = wᴴ.toEuclideanLin.singularValues 0 := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [hadj, singularValues_one_col_sq wᴴ]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [conjTranspose_apply]

private lemma singularValues_one_row_one {m : ℕ} (w : Matrix (Fin 1) (Fin m) ℂ) :
    w.toEuclideanLin.singularValues 1 = 0 := by
  have hadj : w.toEuclideanLin.singularValues 1 = wᴴ.toEuclideanLin.singularValues 1 := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [hadj]
  exact singularValues_one_col_one wᴴ

private lemma norm_toEuclideanLin_sq_eq_re_inner_gram {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin d)) :
    ‖B.toEuclideanLin x‖ ^ 2 = RCLike.re ⟪x, (Bᴴ * B).toEuclideanLin x⟫_ℂ := by
  have hcomp : (Bᴴ * B).toEuclideanLin =
      LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact toLpLin_mul_same (p := 2) Bᴴ B
  rw [hcomp, LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

private lemma norm_inner_sq_le_norm_sq_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {h : EuclideanSpace ℂ (Fin d)} (hh : ‖h‖ = 1) :
    ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 ≤ ‖A.toEuclideanLin h‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [hh, one_mul] using norm_inner_le_norm h (A.toEuclideanLin h)) 2

private lemma norm_inner_sq_le_norm_sq_conjTranspose_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {h : EuclideanSpace ℂ (Fin d)} (hh : ‖h‖ = 1) :
    ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 ≤ ‖Aᴴ.toEuclideanLin h‖ ^ 2 := by
  have heq : ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ = ‖⟪h, Aᴴ.toEuclideanLin h⟫_ℂ‖ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← inner_conj_symm, RCLike.norm_conj]
  rw [heq]
  exact norm_inner_sq_le_norm_sq_apply Aᴴ hh

private lemma singularValues_unitary_eq_one {d : ℕ} (V : unitaryGroup (Fin d) ℂ)
    {k : ℕ} (hk : k < d) :
    (V : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin.singularValues k = 1 := by
  have hdiag : (V : Matrix (Fin d) (Fin d) ℂ) = (V : Matrix (Fin d) (Fin d) ℂ) *
      diagonal (fun _ : Fin d ↦ ((1 : ℝ) : ℂ)) * (1 : unitaryGroup (Fin d) ℂ) := by
    simp
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (V : Matrix (Fin d) (Fin d) ℂ) (fun _ ↦ 1) (fun _ ↦ zero_le_one) antitone_const
    V 1 hdiag ⟨k, hk⟩

private lemma singularValues_borderCol_sq_le {m : ℕ} (hm : 0 < m)
    (A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (j₀ j₁ j₂ : ℕ) :
    A'.toEuclideanLin.singularValues (j₀ + j₁ + j₂) ^ 2 ≤
      (A'.submatrix Fin.castSucc Fin.castSucc).toEuclideanLin.singularValues j₀ ^ 2 +
        (Matrix.of fun (_ : Fin 1) (c : Fin m) ↦
          A' (Fin.last m) c.castSucc).toEuclideanLin.singularValues j₁ ^ 2 +
        (Matrix.of fun (r : Fin (m + 1)) (_ : Fin 1) ↦
          A' r (Fin.last m)).toEuclideanLin.singularValues j₂ ^ 2 := by
  let idx : Fin 3 → ℕ := fun k ↦ if k = 0 then j₀ else if k = 1 then j₁ else j₂
  have hstep := singularValues_sq_le_sum_of_isRowOrColCompatible A'
    (BlockPartition.borderCol m hm) (Or.inr (BlockPartition.isColCompatible_borderCol m hm)) idx
  change A'.toEuclideanLin.singularValues (∑ k : Fin 3, idx k) ^ 2 ≤
    ∑ k : Fin 3, ((BlockPartition.borderCol m hm).block A' k).toEuclideanLin.singularValues
      (idx k) ^ 2 at hstep
  rw [show ∑ k : Fin 3, idx k = j₀ + j₁ + j₂ from by rw [Fin.sum_univ_three]; rfl,
    Fin.sum_univ_three] at hstep
  have h0 : (BlockPartition.borderCol m hm).block A' (0 : Fin 3) =
      A'.submatrix Fin.castSucc Fin.castSucc := BlockPartition.borderCol_block_zero hm A'
  have h1 : (BlockPartition.borderCol m hm).block A' (1 : Fin 3) =
      Matrix.of fun (_ : Fin 1) (c : Fin m) ↦ A' (Fin.last m) c.castSucc := by
    ext r c; exact BlockPartition.borderCol_block_one_apply hm A' r c
  have h2 : (BlockPartition.borderCol m hm).block A' (2 : Fin 3) =
      Matrix.of fun (r : Fin (m + 1)) (_ : Fin 1) ↦ A' r (Fin.last m) := by
    ext r c; exact BlockPartition.borderCol_block_two_apply hm A' r c
  exact hstep.trans_eq (by rw [h0, h1, h2]; rfl)

private lemma singularValues_borderRow_sq_le {m : ℕ} (hm : 0 < m)
    (A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (j₀ j₁ j₂ : ℕ) :
    A'.toEuclideanLin.singularValues (j₀ + j₁ + j₂) ^ 2 ≤
      (A'.submatrix Fin.castSucc Fin.castSucc).toEuclideanLin.singularValues j₀ ^ 2 +
        (Matrix.of fun (r : Fin m) (_ : Fin 1) ↦
          A' r.castSucc (Fin.last m)).toEuclideanLin.singularValues j₁ ^ 2 +
        (Matrix.of fun (_ : Fin 1) (c : Fin (m + 1)) ↦
          A' (Fin.last m) c).toEuclideanLin.singularValues j₂ ^ 2 := by
  let idx : Fin 3 → ℕ := fun k ↦ if k = 0 then j₀ else if k = 1 then j₁ else j₂
  have hstep := singularValues_sq_le_sum_of_isRowOrColCompatible A'
    (BlockPartition.borderRow m hm) (Or.inl (BlockPartition.isRowCompatible_borderRow m hm)) idx
  change A'.toEuclideanLin.singularValues (∑ k : Fin 3, idx k) ^ 2 ≤
    ∑ k : Fin 3, ((BlockPartition.borderRow m hm).block A' k).toEuclideanLin.singularValues
      (idx k) ^ 2 at hstep
  rw [show ∑ k : Fin 3, idx k = j₀ + j₁ + j₂ from by rw [Fin.sum_univ_three]; rfl,
    Fin.sum_univ_three] at hstep
  have h0 : (BlockPartition.borderRow m hm).block A' (0 : Fin 3) =
      A'.submatrix Fin.castSucc Fin.castSucc := BlockPartition.borderRow_block_zero hm A'
  have h1 : (BlockPartition.borderRow m hm).block A' (1 : Fin 3) =
      Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ A' r.castSucc (Fin.last m) := by
    ext r c; exact BlockPartition.borderRow_block_one_apply hm A' r c
  have h2 : (BlockPartition.borderRow m hm).block A' (2 : Fin 3) =
      Matrix.of fun (_ : Fin 1) (c : Fin (m + 1)) ↦ A' (Fin.last m) c := by
    ext r c; exact BlockPartition.borderRow_block_two_apply hm A' r c
  exact hstep.trans_eq (by rw [h0, h1, h2]; rfl)

end Helpers

/-! ### 2. Hyperplane Compression Interlacing and Normal / Unitary Corollaries -/

section HyperplaneInterlacing

/-- **Singular-value Cauchy interlacing for hyperplane compressions.** For any `d × d` complex
matrix `A`, unit vector `h`, and index `j : ℕ`, with
`β = min ‖A h‖² ‖Aᴴ h‖² - |⟪h, A h⟫|²`,
`σ_{j + 1}(A)² - β ≤ σ_j(A_{(ℂ ∙ h)ᗮ})² ≤ σ_j(A)²`. -/
theorem hyperplaneCompression_singularValues_sq_bounds {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (h : EuclideanSpace ℂ (Fin d)) (hh : ‖h‖ = 1) (j : ℕ) :
    let β := min (‖A.toEuclideanLin h‖ ^ 2) (‖Aᴴ.toEuclideanLin h‖ ^ 2) -
      ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2
    A.toEuclideanLin.singularValues (j + 1) ^ 2 - β ≤
        (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 ∧
      (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 ≤
        A.toEuclideanLin.singularValues j ^ 2 := by
  dsimp only
  refine ⟨?_, pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
    (singularValues_hyperplaneCompression_le A (ℂ ∙ h)ᗮ j) 2⟩
  rcases d with _ | m
  · simp [Subsingleton.elim h 0] at hh
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hsv0 : A.toEuclideanLin.singularValues (j + 1) = 0 :=
        A.toEuclideanLin.singularValues_of_finrank_le (by simp)
      have hβ_nn : 0 ≤ min (‖A.toEuclideanLin h‖ ^ 2) (‖Aᴴ.toEuclideanLin h‖ ^ 2) -
          ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 :=
        sub_nonneg.mpr (le_min (norm_inner_sq_le_norm_sq_apply A hh)
          (norm_inner_sq_le_norm_sq_conjTranspose_apply A hh))
      have hcomp_nn : 0 ≤ (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 := sq_nonneg _
      rw [hsv0]; linarith
    · obtain ⟨Q, hA'_sv, hcomp_sv, hcol_norm, hrow_norm, _⟩ :=
        exists_unitary_hyperplane_reduction A h hh
      set A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ * A * (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      have hbd_col :
          A.toEuclideanLin.singularValues (j + 1) ^ 2 -
              (‖Aᴴ.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) ≤
            (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 := by
        have hstep := singularValues_borderCol_sq_le hm A' j 0 1
        rw [add_zero, singularValues_one_row_sq, singularValues_one_col_one,
          zero_pow two_ne_zero, add_zero, hA'_sv, ← hcomp_sv] at hstep
        simp only [of_apply] at hstep; rw [hrow_norm] at hstep; linarith
      have hbd_row :
          A.toEuclideanLin.singularValues (j + 1) ^ 2 -
              (‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) ≤
            (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 := by
        have hstep := singularValues_borderRow_sq_le hm A' j 0 1
        rw [add_zero, singularValues_one_col_sq, singularValues_one_row_one,
          zero_pow two_ne_zero, add_zero, hA'_sv, ← hcomp_sv] at hstep
        simp only [of_apply] at hstep; rw [hcol_norm] at hstep; linarith
      rcases le_total (‖A.toEuclideanLin h‖ ^ 2) (‖Aᴴ.toEuclideanLin h‖ ^ 2) with hle | hle
      · rw [min_eq_left hle]; exact hbd_row
      · rw [min_eq_right hle]; exact hbd_col

/-- **Unsquared singular-value interlacing bounds for hyperplane compressions.** For any `d × d`
complex matrix `A`, unit vector `h`, and index `j : ℕ`, with
`β = min ‖A h‖² ‖Aᴴ h‖² - |⟪h, A h⟫|²`,
`σ_{j + 1}(A) - √β ≤ σ_j(A_{(ℂ ∙ h)ᗮ}) ≤ σ_j(A)`. -/
theorem hyperplaneCompression_singularValues_bounds {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (h : EuclideanSpace ℂ (Fin d)) (hh : ‖h‖ = 1) (j : ℕ) :
    let β := min (‖A.toEuclideanLin h‖ ^ 2) (‖Aᴴ.toEuclideanLin h‖ ^ 2) -
      ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2
    A.toEuclideanLin.singularValues (j + 1) - Real.sqrt β ≤
        (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ∧
      (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ≤
        A.toEuclideanLin.singularValues j := by
  dsimp only
  set β := min (‖A.toEuclideanLin h‖ ^ 2) (‖Aᴴ.toEuclideanLin h‖ ^ 2) -
    ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2
  set a := A.toEuclideanLin.singularValues (j + 1)
  set b := (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j
  refine ⟨?_, singularValues_hyperplaneCompression_le A (ℂ ∙ h)ᗮ j⟩
  have hβ_nn : 0 ≤ β :=
    sub_nonneg.mpr (le_min (norm_inner_sq_le_norm_sq_apply A hh)
      (norm_inner_sq_le_norm_sq_conjTranspose_apply A hh))
  have hsq : a ^ 2 - β ≤ b ^ 2 := (hyperplaneCompression_singularValues_sq_bounds A h hh j).1
  have hb_nn : 0 ≤ b := LinearMap.singularValues_nonneg _ _
  have hc_nn : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  rcases le_total a b with hab | hba
  · linarith
  · have hsub_sq : (a - b) ^ 2 ≤ (Real.sqrt β) ^ 2 := by
      rw [Real.sq_sqrt hβ_nn]
      nlinarith
    have hab_le : a - b ≤ Real.sqrt β := (sq_le_sq₀ (sub_nonneg.mpr hba) hc_nn).mp hsub_sq
    linarith

/-- **Normal-matrix hyperplane compression interlacing.** If `A` is normal (`[IsStarNormal A]`),
`‖h‖ = 1`, and `β = ‖A h‖² - |⟪h, A h⟫|²`, then for all `j : ℕ`,
`σ_{j + 1}(A)² - β ≤ σ_j(A_{(ℂ ∙ h)ᗮ})² ≤ σ_j(A)²`. -/
theorem hyperplaneCompression_singularValues_sq_bounds_of_isNormal {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) [IsStarNormal A]
    (h : EuclideanSpace ℂ (Fin d)) (hh : ‖h‖ = 1) (j : ℕ) :
    let β := ‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2
    A.toEuclideanLin.singularValues (j + 1) ^ 2 - β ≤
        (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 ∧
      (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 ≤
        A.toEuclideanLin.singularValues j ^ 2 := by
  have hA : Aᴴ * A = A * Aᴴ := (IsStarNormal.star_comm_self (x := A)).eq
  have hnorm_eq : ‖Aᴴ.toEuclideanLin h‖ ^ 2 = ‖A.toEuclideanLin h‖ ^ 2 := by
    rw [norm_toEuclideanLin_sq_eq_re_inner_gram Aᴴ h,
      norm_toEuclideanLin_sq_eq_re_inner_gram A h, conjTranspose_conjTranspose, hA]
  simpa only [hnorm_eq, min_self] using
    hyperplaneCompression_singularValues_sq_bounds A h hh j

/-- **Unitary hyperplane compression lower bound.** For any unitary `V : unitaryGroup (Fin d) ℂ`,
unit vector `h`, and `j + 1 < d`, `|⟪h, V h⟫| ≤ σ_j(V_{(ℂ ∙ h)ᗮ})`. -/
theorem norm_inner_le_hyperplaneCompression_singularValues_unitary {d : ℕ}
    (V : unitaryGroup (Fin d) ℂ) (h : EuclideanSpace ℂ (Fin d)) (hh : ‖h‖ = 1)
    (j : ℕ) (hj : j + 1 < d) :
    ‖⟪h, (V : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin h⟫_ℂ‖ ≤
      (hyperplaneCompression (V : Matrix (Fin d) (Fin d) ℂ) (ℂ ∙ h)ᗮ).singularValues j := by
  let M : Matrix (Fin d) (Fin d) ℂ := V
  have hMl : Mᴴ * M = 1 := mem_unitaryGroup_iff'.mp V.2
  have hMr : M * Mᴴ = 1 := mem_unitaryGroup_iff.mp V.2
  have hnormM : IsStarNormal M := ⟨hMl.trans hMr.symm⟩
  have hnorm : ‖M.toEuclideanLin h‖ ^ 2 = 1 := by
    rw [norm_toEuclideanLin_sq_eq_re_inner_gram M h, hMl, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, inner_self_eq_norm_sq, hh, one_pow]
  have hlo := (hyperplaneCompression_singularValues_sq_bounds_of_isNormal M h hh j).1
  rw [singularValues_unitary_eq_one V hj, hnorm, one_pow] at hlo
  have hsq : ‖⟪h, M.toEuclideanLin h⟫_ℂ‖ ^ 2 ≤
      (hyperplaneCompression M (ℂ ∙ h)ᗮ).singularValues j ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (LinearMap.singularValues_nonneg _ _)).mp hsq

private lemma inner_basisFun_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    ⟪EuclideanSpace.basisFun (Fin m) ℂ i,
      M.toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℂ j)⟫_ℂ = M i j := by
  rw [toEuclideanLin_eq_toLin_orthonormal, ← (EuclideanSpace.basisFun (Fin m) ℂ).coe_toBasis,
    Matrix.toLin_self, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, (EuclideanSpace.basisFun (Fin m) ℂ).coe_toBasis,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℂ).orthonormal]
    simp
  · intro x _ hxi
    rw [inner_smul_right, (EuclideanSpace.basisFun (Fin m) ℂ).coe_toBasis,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℂ).orthonormal]
    simp [Ne.symm hxi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma rankOneUpdate_conj_eq_diagonal {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (w : EuclideanSpace ℂ (Fin (m + 1)))
    (b : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
    (U : unitaryGroup (Fin (m + 1)) ℂ) {c : ℝ}
    (hG : ∀ x y, ⟪y, G.toEuclideanLin x⟫_ℂ = ⟪y, x⟫_ℂ - ⟪y, w⟫_ℂ * ⟪w, x⟫_ℂ)
    (hw_eq : w = (‖w‖ : ℂ) • b (Fin.last m)) (hw_sq : ‖w‖ ^ 2 = 1 - c)
    (hU : ∀ k, (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).toEuclideanLin
      (EuclideanSpace.basisFun (Fin (m + 1)) ℂ k) = b k) :
    let μ : Fin (m + 1) → ℝ := fun i ↦ if i = Fin.last m then c else 1
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ * G *
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      diagonal (fun i ↦ (μ i : ℂ)) := by
  intro μ
  ext i j'
  rw [← inner_basisFun_apply
    ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ * G *
      (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) i j',
    Matrix.mul_assoc]
  have hmul : ∀ X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      (X * Y).toEuclideanLin = X.toEuclideanLin ∘ₗ Y.toEuclideanLin :=
    fun X Y ↦ toLpLin_mul_same (p := 2) X Y
  rw [hmul, hmul, LinearMap.comp_apply, LinearMap.comp_apply,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    hU i, hU j', hG (b j') (b i), hw_eq, inner_smul_right, inner_smul_left,
    Complex.conj_ofReal]
  have hb_orth := orthonormal_iff_ite.mp b.orthonormal
  rw [hb_orth i j', hb_orth i (Fin.last m), hb_orth (Fin.last m) j']
  simp only [diagonal_apply, μ]
  by_cases hij : i = j'
  · subst hij
    by_cases him : i = Fin.last m
    · subst him
      simp only [↓reduceIte, mul_one]
      rw [← sq, ← Complex.ofReal_pow, hw_sq]
      push_cast; ring
    · simp only [↓reduceIte, him, Ne.symm him]
      norm_num
  · simp only [hij, ↓reduceIte]
    split_ifs with h1 h2
    · exact False.elim (hij (h1.trans h2))
    all_goals ring

private lemma unitary_hyperplaneCompression_singularValues_sq {m : ℕ}
    (V : unitaryGroup (Fin (m + 2)) ℂ) (h : EuclideanSpace ℂ (Fin (m + 2))) (hh : ‖h‖ = 1)
    {j : ℕ} (hj : j < m + 1) :
    (hyperplaneCompression (V : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
        (ℂ ∙ h)ᗮ).singularValues j ^ 2 =
      if j = m then ‖⟪h, (V : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ).toEuclideanLin h⟫_ℂ‖ ^ 2
        else 1 := by
  let Vm : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := V
  obtain ⟨Q, _, hcomp_sv, _, hrow_norm, _⟩ := exists_unitary_hyperplane_reduction Vm h hh
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
    (Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)ᴴ * Vm *
      (Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
  have hM_unit : M ∈ unitaryGroup (Fin (m + 2)) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem Q.2) V.2) Q.2
  have hMl : Mᴴ * M = 1 := mem_unitaryGroup_iff'.mp hM_unit
  have hVml : Vmᴴ * Vm = 1 := mem_unitaryGroup_iff'.mp V.2
  have hVmr : Vm * Vmᴴ = 1 := mem_unitaryGroup_iff.mp V.2
  have hnorm_Vhh : ‖Vmᴴ.toEuclideanLin h‖ ^ 2 = 1 := by
    rw [norm_toEuclideanLin_sq_eq_re_inner_gram Vmᴴ h, conjTranspose_conjTranspose, hVmr,
      toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq, hh, one_pow]
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := M.submatrix Fin.castSucc Fin.castSucc
  rw [hcomp_sv]
  let w : EuclideanSpace ℂ (Fin (m + 1)) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm fun r ↦ star (M (Fin.last (m + 1)) r.castSucc)
  have hw_sq : ‖w‖ ^ 2 = 1 - ‖⟪h, Vm.toEuclideanLin h⟫_ℂ‖ ^ 2 := by
    have hnorm : ‖w‖ ^ 2 = ∑ r : Fin (m + 1), ‖M (Fin.last (m + 1)) r.castSucc‖ ^ 2 := by
      simp [w, EuclideanSpace.norm_sq_eq]
    rw [hnorm, hrow_norm, hnorm_Vhh]
  have hc_le : ‖⟪h, Vm.toEuclideanLin h⟫_ℂ‖ ^ 2 ≤ 1 := by
    have hnn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    linarith
  have hw_apply (r : Fin (m + 1)) : w r = star (M (Fin.last (m + 1)) r.castSucc) := rfl
  have hBB_apply (i j' : Fin (m + 1)) :
      (Bᴴ * B) i j' = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i j' - w i * star (w j') := by
    have hij := congr_fun₂ hMl i.castSucc j'.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hij
    simp only [conjTranspose_apply, Matrix.one_apply, Fin.castSucc_inj] at hij
    rw [Matrix.mul_apply, Matrix.one_apply, hw_apply i, hw_apply j', star_star]
    simp only [B, submatrix_apply, conjTranspose_apply]
    exact eq_sub_of_add_eq hij
  have hBB_apply_vec (x : EuclideanSpace ℂ (Fin (m + 1))) :
      (Bᴴ * B).toEuclideanLin x = x - ⟪w, x⟫_ℂ • w := by
    ext r
    have hsum : ∑ c : Fin (m + 1), (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) r c * x c = x r := by
      simp [Matrix.one_apply]
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, hBB_apply, sub_mul,
      Finset.sum_sub_distrib, hsum, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, mul_assoc]
    congr 1
    rw [← Finset.mul_sum, mul_comm (w.ofLp r)]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hBB_inner (x y : EuclideanSpace ℂ (Fin (m + 1))) :
      ⟪y, (Bᴴ * B).toEuclideanLin x⟫_ℂ = ⟪y, x⟫_ℂ - ⟪y, w⟫_ℂ * ⟪w, x⟫_ℂ := by
    rw [hBB_apply_vec, inner_sub_right, inner_smul_right]
    ring
  rw [← singularValues_matrixAbs_sq B j, matrixAbs_sq]
  by_cases hw0 : w = 0
  · have hc_eq : ‖⟪h, Vm.toEuclideanLin h⟫_ℂ‖ ^ 2 = 1 := by
      rw [hw0, norm_zero, zero_pow two_ne_zero] at hw_sq
      linarith
    have hBB1 : Bᴴ * B = 1 := by ext i j'; simp [hBB_apply, hw0]
    rw [hBB1]
    have h1 := singularValues_unitary_eq_one (1 : unitaryGroup (Fin (m + 1)) ℂ) hj
    change (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).toEuclideanLin.singularValues j = 1 at h1
    rw [h1, hc_eq]
    split_ifs <;> rfl
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : EuclideanSpace ℂ (Fin (m + 1)) := (‖w‖⁻¹ : ℂ) • w
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, Complex.norm_real, inv_mul_cancel₀ hwnorm.ne']
    have hs : Orthonormal ℂ (({Fin.last m} : Set (Fin (m + 1))).domRestrict fun _ ↦ u) := by
      refine orthonormal_iff_ite.mpr fun a b ↦ ?_
      have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
      subst hab
      simp [inner_self_eq_norm_sq_to_K, hu]
    obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have hb_last : b (Fin.last m) = u := hb (Fin.last m) rfl
    have hw_eq : w = (‖w‖ : ℂ) • b (Fin.last m) := by
      rw [hb_last]
      simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hwnorm.ne')]
    let e := EuclideanSpace.basisFun (Fin (m + 1)) ℂ
    let U : unitaryGroup (Fin (m + 1)) ℂ :=
      ⟨(e.equiv b (Equiv.refl _)).toMatrix e.toBasis e.toBasis,
        (e.equiv b (Equiv.refl _)).toMatrix_mem_unitaryGroup e e⟩
    have hU_apply (k : Fin (m + 1)) :
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).toEuclideanLin (e k) = b k := by
      have hU_lin : (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).toEuclideanLin =
          (e.equiv b (Equiv.refl _)).toLinearEquiv.toLinearMap := by
        simp [U, e, toEuclideanLin_eq_toLin_orthonormal]
      rw [hU_lin]
      simp
    let μ : Fin (m + 1) → ℝ :=
      fun i ↦ if i = Fin.last m then ‖⟪h, Vm.toEuclideanLin h⟫_ℂ‖ ^ 2 else 1
    have hdiag_conj :
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ * (Bᴴ * B) *
            (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          diagonal (fun i ↦ (μ i : ℂ)) :=
      rankOneUpdate_conj_eq_diagonal (Bᴴ * B) w b U hBB_inner hw_eq hw_sq hU_apply
    have hdiag :
        Bᴴ * B =
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * diagonal (fun i ↦ (μ i : ℂ)) *
            ((star U : unitaryGroup (Fin (m + 1)) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
      have hUr : (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.2
      calc Bᴴ * B
          = ((U : Matrix _ _ ℂ) * (U : Matrix _ _ ℂ)ᴴ) * (Bᴴ * B) *
              ((U : Matrix _ _ ℂ) * (U : Matrix _ _ ℂ)ᴴ) := by
            rw [hUr, Matrix.one_mul, Matrix.mul_one]
        _ = (U : Matrix _ _ ℂ) * ((U : Matrix _ _ ℂ)ᴴ * (Bᴴ * B) * (U : Matrix _ _ ℂ)) *
              (U : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix _ _ ℂ) * diagonal (fun i ↦ (μ i : ℂ)) *
              ((star U : unitaryGroup (Fin (m + 1)) ℂ) :
                Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
            rw [hdiag_conj]; rfl
    have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by dsimp only [μ]; split_ifs <;> positivity
    have hμ_anti : Antitone μ := fun a b hab ↦ by
      dsimp only [μ]
      by_cases hb : b = Fin.last m
      · by_cases ha : a = Fin.last m
        · simp [ha, hb]
        · simp [ha, hb, hc_le]
      · have ha : a ≠ Fin.last m := fun h' ↦ hb (le_antisymm (Fin.le_last b) (h' ▸ hab))
        simp [ha, hb]
    have hsv := singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (Bᴴ * B) μ hμ_nn hμ_anti U (star U) hdiag ⟨j, hj⟩
    rw [hsv]
    dsimp only [μ, Vm]
    simp [Fin.ext_iff]

/-- **Unitary hyperplane compression singular values (`j + 2 < d`).** For any unitary
`V : unitaryGroup (Fin d) ℂ`, unit vector `h`, and `j + 2 < d`, `σ_j(V_{(ℂ ∙ h)ᗮ}) = 1`. -/
theorem hyperplaneCompression_singularValues_unitary_eq_one_of_lt {d : ℕ}
    (V : unitaryGroup (Fin d) ℂ) (h : EuclideanSpace ℂ (Fin d)) (hh : ‖h‖ = 1)
    {j : ℕ} (hj : j + 2 < d) :
    (hyperplaneCompression (V : Matrix (Fin d) (Fin d) ℂ) (ℂ ∙ h)ᗮ).singularValues j = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hsq := unitary_hyperplaneCompression_singularValues_sq V h hh (by omega : j < m + 1)
  simp only [show j ≠ m by omega, ↓reduceIte] at hsq
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) zero_le_one).mp
    (by simpa only [one_pow] using hsq)

/-- **Smallest unitary hyperplane compression singular value (`2 ≤ d`).** For any unitary
`V : unitaryGroup (Fin d) ℂ`, unit vector `h`, and `2 ≤ d`,
`σ_{d - 2}(V_{(ℂ ∙ h)ᗮ}) = |⟪h, V h⟫|`. -/
theorem hyperplaneCompression_singularValues_unitary_last {d : ℕ}
    (V : unitaryGroup (Fin d) ℂ) (h : EuclideanSpace ℂ (Fin d)) (hh : ‖h‖ = 1)
    (hd : 2 ≤ d) :
    (hyperplaneCompression (V : Matrix (Fin d) (Fin d) ℂ) (ℂ ∙ h)ᗮ).singularValues (d - 2) =
      ‖⟪h, (V : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin h⟫_ℂ‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hsq := unitary_hyperplaneCompression_singularValues_sq V h hh (j := m) (Nat.lt_succ_self m)
  simp only [↓reduceIte] at hsq
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (norm_nonneg _)).mp hsq

/-- **Sharpness witness on `Fin 2`.** The rational unitary rotation `[[3/5, -4/5], [4/5, 3/5]]`
and unit vector `e₁` satisfy `0 < |⟪h, V h⟫| = 3 / 5 < 1` and attain exact equality
`σ₀(V_{(ℂ ∙ h)ᗮ}) = |⟪h, V h⟫|` (equivalently `σ₁(V)² - β = σ₀(V_{(ℂ ∙ h)ᗮ})²`). -/
theorem hyperplaneCompression_singularValues_sharpness_fin_two :
    ∃ (V : unitaryGroup (Fin 2) ℂ) (h : EuclideanSpace ℂ (Fin 2)),
      ‖h‖ = 1 ∧
      0 < ‖⟪h, (V : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin h⟫_ℂ‖ ∧
      ‖⟪h, (V : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin h⟫_ℂ‖ < 1 ∧
      (hyperplaneCompression (V : Matrix (Fin 2) (Fin 2) ℂ) (ℂ ∙ h)ᗮ).singularValues 0 =
        ‖⟪h, (V : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin h⟫_ℂ‖ ∧
      let M : Matrix (Fin 2) (Fin 2) ℂ := V
      let β := min (‖M.toEuclideanLin h‖ ^ 2) (‖Mᴴ.toEuclideanLin h‖ ^ 2) -
        ‖⟪h, M.toEuclideanLin h⟫_ℂ‖ ^ 2
      M.toEuclideanLin.singularValues 1 ^ 2 - β =
        (hyperplaneCompression M (ℂ ∙ h)ᗮ).singularValues 0 ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (3 : ℂ) / 5
      | 0, 1 => -(4 : ℂ) / 5
      | 1, 0 => (4 : ℂ) / 5
      | 1, 1 => (3 : ℂ) / 5
  have hM_unit : M ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, map_ofNat] <;> norm_num
  let V : unitaryGroup (Fin 2) ℂ := ⟨M, hM_unit⟩
  let h : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
  have hh : ‖h‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 1
  obtain ⟨Q, _, hcomp_sv, hcol_norm, _, _⟩ := exists_unitary_hyperplane_reduction M h hh
  set M' : Matrix (Fin 2) (Fin 2) ℂ :=
    (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M * (Q : Matrix (Fin 2) (Fin 2) ℂ)
  have hMl : Mᴴ * M = 1 := mem_unitaryGroup_iff'.mp hM_unit
  have hMr : M * Mᴴ = 1 := mem_unitaryGroup_iff.mp hM_unit
  have hM'_unit : M' * M'ᴴ = 1 :=
    mem_unitaryGroup_iff.mp
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem Q.2) hM_unit) Q.2)
  have hnorm_Mh : ‖M.toEuclideanLin h‖ ^ 2 = 1 := by
    rw [norm_toEuclideanLin_sq_eq_re_inner_gram M h, hMl, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, inner_self_eq_norm_sq, hh, one_pow]
  have hnorm_Mhh : ‖Mᴴ.toEuclideanLin h‖ ^ 2 = 1 := by
    rw [norm_toEuclideanLin_sq_eq_re_inner_gram Mᴴ h, conjTranspose_conjTranspose, hMr,
      toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq, hh, one_pow]
  have hinner_val : ⟪h, M.toEuclideanLin h⟫_ℂ = (3 : ℂ) / 5 := by
    simp only [h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      toEuclideanLin, toLpLin_apply, mulVec, EuclideanSpace.basisFun_apply, Fin.isValue, M,
      of_apply]
    norm_num
  have hinner_norm : ‖⟪h, M.toEuclideanLin h⟫_ℂ‖ = 3 / 5 := by rw [hinner_val]; norm_num
  have hrow0 : ‖M' 0 0‖ ^ 2 + ‖M' 0 1‖ ^ 2 = 1 := by
    have hre := congrArg RCLike.re (congr_fun₂ hM'_unit 0 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply_eq,
      map_add, RCLike.one_re, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re] at hre
    exact hre
  have h01 : ‖M' 0 1‖ ^ 2 = 1 - ‖⟪h, M.toEuclideanLin h⟫_ℂ‖ ^ 2 := by
    rw [Fin.sum_univ_one, hnorm_Mh] at hcol_norm; exact hcol_norm
  have hcomp_sq : (hyperplaneCompression M (ℂ ∙ h)ᗮ).singularValues 0 ^ 2 =
      ‖⟪h, M.toEuclideanLin h⟫_ℂ‖ ^ 2 := by
    have h1x1 : (M'.submatrix Fin.castSucc Fin.castSucc).toEuclideanLin.singularValues 0 ^ 2 =
        ‖M' 0 0‖ ^ 2 := by rw [singularValues_one_col_sq, Fin.sum_univ_one]; rfl
    rw [hcomp_sv, h1x1]; linarith
  have hcomp_eq : (hyperplaneCompression M (ℂ ∙ h)ᗮ).singularValues 0 =
      ‖⟪h, M.toEuclideanLin h⟫_ℂ‖ :=
    (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (norm_nonneg _)).mp hcomp_sq
  refine ⟨V, h, hh, by rw [hinner_norm]; norm_num, by rw [hinner_norm]; norm_num, hcomp_eq, ?_⟩
  dsimp only [V]
  rw [singularValues_unitary_eq_one V (by omega : 1 < 2), hnorm_Mh, hnorm_Mhh, min_self, hcomp_sq]
  ring

end HyperplaneInterlacing

/-! ### 3. Singular-Value Variation Bounds -/

section VariationBounds

/-- **Block singular-value variation bound.** For a row- or column-compatible block partition
`P : BlockPartition d d'`, block index `k : Fin P.r`, and `j : ℕ`,
`σ_j(A)² - σ_j(P.block A k)² ≤ ∑ l ≠ k, σ₀(P.block A l)²`. -/
theorem singularValues_sq_sub_block_le {d d' : ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hP : P.IsRowCompatible ∨ P.IsColCompatible)
    (k : Fin P.r) (j : ℕ) :
    A.toEuclideanLin.singularValues j ^ 2 -
        (P.block A k).toEuclideanLin.singularValues j ^ 2 ≤
      ∑ l ∈ Finset.univ.erase k, (P.block A l).toEuclideanLin.singularValues 0 ^ 2 := by
  let idx : Fin P.r → ℕ := fun l ↦ if l = k then j else 0
  have hbound := singularValues_sq_le_sum_of_isRowOrColCompatible A P hP idx
  rw [show ∑ l : Fin P.r, idx l = j by simp [idx],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hbound
  have hrest :
      ∑ l ∈ Finset.univ.erase k, (P.block A l).toEuclideanLin.singularValues (idx l) ^ 2 =
        ∑ l ∈ Finset.univ.erase k, (P.block A l).toEuclideanLin.singularValues 0 ^ 2 :=
    Finset.sum_congr rfl fun l hl ↦ by simp [idx, (Finset.mem_erase.mp hl).1]
  simp only [idx, ↓reduceIte, hrest] at hbound; linarith

/-- **Hyperplane compression singular-value variation bound.** For any `d × d` complex matrix `A`,
unit vector `h`, and `j : ℕ`,
`σ_j(A)² - σ_j(A_{(ℂ ∙ h)ᗮ})² ≤ ‖A h‖² + ‖Aᴴ h‖² - |⟪h, A h⟫|²`. -/
theorem singularValues_sq_sub_hyperplaneCompression_le {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (h : EuclideanSpace ℂ (Fin d)) (hh : ‖h‖ = 1) (j : ℕ) :
    A.toEuclideanLin.singularValues j ^ 2 -
        (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 ≤
      ‖A.toEuclideanLin h‖ ^ 2 + ‖Aᴴ.toEuclideanLin h‖ ^ 2 -
        ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 := by
  rcases d with _ | m
  · simp [Subsingleton.elim h 0] at hh
  · obtain ⟨Q, hA'_sv, hcomp_sv, hcol_norm, hrow_norm, hcorner⟩ :=
      exists_unitary_hyperplane_reduction A h hh
    set A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ * A * (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0_sq : A.toEuclideanLin.singularValues 0 ^ 2 = ‖A.toEuclideanLin h‖ ^ 2 := by
        rw [← hA'_sv, singularValues_one_col_sq, Fin.sum_univ_one]
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hcol_norm
        change ‖A' (Fin.last 0) (Fin.last 0)‖ ^ 2 = _; linarith [hcorner, hcol_norm]
      have hsv_le : A.toEuclideanLin.singularValues j ^ 2 ≤ ‖A.toEuclideanLin h‖ ^ 2 :=
        (pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
          (A.toEuclideanLin.singularValues_antitone (Nat.zero_le j)) 2).trans_eq h0_sq
      have hcs := norm_inner_sq_le_norm_sq_conjTranspose_apply A hh
      have hcomp_nn : 0 ≤ (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues j ^ 2 := sq_nonneg _
      linarith
    · have hstep := singularValues_borderCol_sq_le hm A' j 0 0
      rw [add_zero, add_zero, singularValues_one_row_sq, singularValues_one_col_sq,
        Fin.sum_univ_castSucc, hA'_sv, ← hcomp_sv] at hstep
      simp only [of_apply] at hstep
      rw [hrow_norm, hcol_norm, hcorner] at hstep; linarith

end VariationBounds

end Papers.arxiv_2011_13261
