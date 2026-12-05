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

public import PaperLib.Analysis.Matrix.UnitaryOrbit.Polar
public import Papers.arxiv_2011_13261.Defs

import PaperLib.Analysis.Matrix.UnitaryOrbit.TraceWeyl
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# A Pythagorean Theorem for Partitioned Matrices (`arXiv:2011.13261`, Sections 1 & 2)

Formalization of Section 2 and the introductory trace-square identity of Jean-Christophe Bourin and
Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*
(`main.tex`): the trace-square identity for arbitrary block
partitions, the isometric Pythagorean decomposition of `|A|²` for row- or column-compatible
partitions, Weyl singular-value inequalities, three-block corollaries and Schatten trace-power
bounds, the direct-sum isometric and unitary-orbit averaging theorems, Bhatia–Kittaneh Schatten norm
inequalities for general compatible partitions, and Bhatia's uniform unitary-orbit average theorem
for positive semidefinite majorization.

## Main declarations

- `Papers.arxiv_2011_13261.trace_matrixAbs_sq_eq_sum`: trace-square identity
  `Tr(|A|²) = ∑ k, Tr(|P.block A k|²)` for arbitrary contiguous `BlockPartition`s.
- `Papers.arxiv_2011_13261.pythagorean_rectPartition`: isometric Pythagorean decomposition for
  row- or column-compatible `Papers.arxiv_2011_13261.RectPartition`s on arbitrary finite index
  types.
- `Papers.arxiv_2011_13261.pythagorean_blockPartition`: Pythagorean theorem for row- or
  column-compatible contiguous `Papers.arxiv_2011_13261.BlockPartition`s.
- `Papers.arxiv_2011_13261.singularValues_sq_le_sum_of_isRowOrColCompatible`: additive squared
  singular-value bound for row- or column-compatible block partitions.
- `Papers.arxiv_2011_13261.pythagorean_three_blocks`,
  `Papers.arxiv_2011_13261.singularValues_three_sq_le_three_blocks`: three-block Pythagorean
  decomposition and the abstract's `σ₃(A)² ≤ σ₂(A₀)² + σ₁(A₁)² + σ₀(A₂)²`.
- `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_le_sum_three_blocks`,
  `Papers.arxiv_2011_13261.schattenNorm_sq_le_sum_three_blocks`: three-block trace-power and
  Schatten `q`-norm (`q ≥ 2`) inequalities.
- `Papers.arxiv_2011_13261.directSumCol_matrixAbs_sq_eq_avg`,
  `Papers.arxiv_2011_13261.directSumCol_matrixAbs_sq_eq_avg_unitary`: direct-sum isometric
  average and padded unitary-orbit average for row- or column-compatible block partitions.
- `Papers.arxiv_2011_13261.schattenNorm_sq_bounds_of_ge_two`,
  `Papers.arxiv_2011_13261.schattenNorm_sq_bounds_of_lt_two`: Bhatia–Kittaneh two-sided
  Schatten `q`-norm bounds for `q ≥ 2` and `0 < q < 2`.
- `Papers.arxiv_2011_13261.posSemidef_eq_avg_unitaryGroup_of_majorizedBy`: uniform `n`-term
  unitary-orbit average for positive semidefinite spectral majorization.

## Source correspondence

- `main.tex`:
  - Abstract (line 72): `Papers.arxiv_2011_13261.singularValues_three_sq_le_three_blocks`.
  - Section 1 (line 96): `Papers.arxiv_2011_13261.trace_matrixAbs_sq_eq_sum`.
  - Section 2: `Papers.arxiv_2011_13261.pythagorean_rectPartition`,
    `Papers.arxiv_2011_13261.pythagorean_blockPartition`.
  - Section 2:
    `Papers.arxiv_2011_13261.singularValues_sq_le_sum_of_isRowOrColCompatible`.
  - Section 2: `Papers.arxiv_2011_13261.pythagorean_three_blocks`.
  - Section 2:
    `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_le_sum_three_blocks`,
    `Papers.arxiv_2011_13261.schattenNorm_sq_le_sum_three_blocks`.
  - Section 2 (, lines 357–361):
    `Papers.arxiv_2011_13261.directSumCol_matrixAbs_sq_eq_avg`,
    `Papers.arxiv_2011_13261.directSumCol_matrixAbs_sq_eq_avg_unitary`.
  - Section 2: `Papers.arxiv_2011_13261.schattenNorm_sq_bounds_of_ge_two`,
    `Papers.arxiv_2011_13261.schattenNorm_sq_bounds_of_lt_two`.
  - Section 2:
    `Papers.arxiv_2011_13261.posSemidef_eq_avg_unitaryGroup_of_majorizedBy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_13261

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-! ### 1. Pythagorean Theorem for Rectangle and Block Partitions -/

section Pythagorean

private lemma isometry_submatrix_left {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (e : β ≃ α) {W : Matrix α γ ℂ} (hW : Wᴴ * W = 1) :
    (W.submatrix e id)ᴴ * W.submatrix e id = 1 := by
  rw [← hW]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
  exact e.sum_comp fun r ↦ star (W r i) * W r j

private lemma exists_isometry_sum_equiv {α κ : Type*} {β : α → Type*} [Fintype α] [Fintype κ]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (e : (Σ i : α, β i) ≃ κ) {M : Matrix κ κ ℂ} (hM : M.PosSemidef) :
    ∃ W : ∀ i : α, Matrix κ (β i) ℂ,
      (∀ i, (W i)ᴴ * W i = 1) ∧
        M = ∑ i : α, W i * M.submatrix (fun x ↦ e ⟨i, x⟩) (fun x ↦ e ⟨i, x⟩) * (W i)ᴴ := by
  have hMe : (M.submatrix e e).PosSemidef := hM.submatrix e
  obtain ⟨W, hW_iso, hM_sum⟩ := hMe.exists_isometry_sum_sigma_diag
  refine ⟨fun i ↦ (W i).submatrix e.symm id, fun i ↦ isometry_submatrix_left e.symm (hW_iso i), ?_⟩
  have hsub := congrArg (fun X ↦ X.submatrix e.symm e.symm) hM_sum
  have hlhs : (M.submatrix e e).submatrix e.symm e.symm = M := by
    ext r c; simp
  rw [hlhs] at hsub
  refine hsub.trans ?_
  ext r c
  simp only [submatrix_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, id_eq]

private lemma pythagorean_rectPartition_colCompatible {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (P : RectPartition ι κ)
    (hr : 0 < P.r) (hcol : P.IsColCompatible) :
    ∃ U : ∀ k : Fin P.r, Matrix κ (P.colSet k) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
        A.matrixAbs ^ 2 =
          ∑ k : Fin P.r,
            U k *
              (A.submatrix (Subtype.val : P.rowSet k → ι)
                (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 *
              (U k)ᴴ := by
  obtain ⟨⟨i₀⟩, _⟩ := P.r_pos_iff.mp hr
  let colImg : Finset (Finset κ) := Finset.univ.image P.colSet
  let colIdx (k : Fin P.r) : colImg :=
    ⟨P.colSet k, Finset.mem_image_of_mem P.colSet (Finset.mem_univ k)⟩
  let eCol : (Σ C : colImg, C.1) ≃ κ := Equiv.ofBijective (fun s ↦ s.2.1) <| by
    refine ⟨?_, fun j ↦ ⟨⟨colIdx (P.blockOf i₀ j), ⟨j, P.col_mem_blockOf i₀ j⟩⟩, rfl⟩⟩
    rintro ⟨⟨C₁, hC₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨C₂, hC₂⟩, ⟨j₂, hj₂⟩⟩ hjeq
    dsimp only at hjeq; subst hjeq
    obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hC₁
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hC₂
    have hCeq : C₁ = C₂ := by
      rcases (P.isColCompatible_iff.mp hcol) k₁ k₂ with heq | hdisj
      · rw [← hk₁, ← hk₂, heq]
      · exact False.elim (Finset.disjoint_left.mp hdisj
          (by rw [hk₁]; exact hj₁) (by rw [hk₂]; exact hj₂))
    subst hCeq; rfl
  obtain ⟨W', hW'_iso, hAA_eq⟩ :=
    exists_isometry_sum_equiv eCol (posSemidef_conjTranspose_mul_self A)
  let U : ∀ k : Fin P.r, Matrix κ (P.colSet k) ℂ := fun k ↦ W' (colIdx k)
  refine ⟨U, fun k ↦ hW'_iso (colIdx k), ?_⟩
  rw [matrixAbs_sq, hAA_eq]
  have hdiag_split (C : colImg) :
      (Aᴴ * A).submatrix (fun x : C.1 ↦ eCol ⟨C, x⟩) (fun x : C.1 ↦ eCol ⟨C, x⟩) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.r ↦ colIdx k = C),
          (A.submatrix (Subtype.val : P.rowSet k → ι) (Subtype.val : C.1 → κ))ᴴ *
            A.submatrix (Subtype.val : P.rowSet k → ι) (Subtype.val : C.1 → κ) := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp C.2
    obtain ⟨j₀, hj₀⟩ := P.colSet_nonempty k₀
    have hj₀C : j₀ ∈ C.1 := hk₀ ▸ hj₀
    let K : Finset (Fin P.r) := Finset.univ.filter (fun k : Fin P.r ↦ colIdx k = C)
    have hdisj : Set.PairwiseDisjoint (K : Set (Fin P.r)) P.rowSet := fun k₁ hk₁ k₂ hk₂ hne ↦ by
      have hk₁C : P.colSet k₁ = C.1 := congrArg Subtype.val (Finset.mem_filter.mp hk₁).2
      have hk₂C : P.colSet k₂ = C.1 := congrArg Subtype.val (Finset.mem_filter.mp hk₂).2
      exact P.disjoint_rowSet_of_mem_colSet hne (hk₁C ▸ hj₀C) (hk₂C ▸ hj₀C)
    have hbiUnion : K.biUnion P.rowSet = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      let k := P.blockOf i j₀
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Subtype.ext ?_⟩, P.row_mem_blockOf i j₀⟩
      rcases (P.isColCompatible_iff.mp hcol) k k₀ with heq | hdj
      · exact heq.trans hk₀
      · exact False.elim (Finset.disjoint_left.mp hdj (P.col_mem_blockOf i j₀) hj₀)
    ext j₁ j₂
    simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply,
      show ∀ s : Σ C : colImg, C.1, eCol s = s.2.1 from fun _ ↦ rfl]
    rw [← hbiUnion, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun k _ ↦
      (Finset.sum_coe_sort (P.rowSet k) fun i ↦ star (A i j₁.1) * A i j₂.1).symm
  have hterm_eq (C : colImg) (k : Fin P.r) (hC : colIdx k = C) :
      W' C *
          ((A.submatrix (Subtype.val : P.rowSet k → ι) (Subtype.val : C.1 → κ))ᴴ *
            A.submatrix (Subtype.val : P.rowSet k → ι) (Subtype.val : C.1 → κ)) *
          (W' C)ᴴ =
        U k *
          (A.submatrix (Subtype.val : P.rowSet k → ι)
            (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 *
          (U k)ᴴ := by
    subst hC; rw [matrixAbs_sq]
  have hfiber :
      ∑ C : colImg,
          W' C * (Aᴴ * A).submatrix (fun x : C.1 ↦ eCol ⟨C, x⟩) (fun x : C.1 ↦ eCol ⟨C, x⟩) *
            (W' C)ᴴ =
        ∑ C : colImg, ∑ k ∈ Finset.univ.filter (fun k : Fin P.r ↦ colIdx k = C),
          U k *
            (A.submatrix (Subtype.val : P.rowSet k → ι)
              (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 *
            (U k)ᴴ :=
    Finset.sum_congr rfl fun C _ ↦ by
      rw [hdiag_split C, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ hterm_eq C k (Finset.mem_filter.mp hk).2
  rw [hfiber]
  exact Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_univ (colIdx k)) _

private lemma pythagorean_rectPartition_rowCompatible {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (P : RectPartition ι κ)
    (hr : 0 < P.r) (hrow : P.IsRowCompatible) :
    ∃ U : ∀ k : Fin P.r, Matrix κ (P.colSet k) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
        A.matrixAbs ^ 2 =
          ∑ k : Fin P.r,
            U k *
              (A.submatrix (Subtype.val : P.rowSet k → ι)
                (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 *
              (U k)ᴴ := by
  obtain ⟨_, ⟨j₀⟩⟩ := P.r_pos_iff.mp hr
  let rowImg : Finset (Finset ι) := Finset.univ.image P.rowSet
  let rowIdx (k : Fin P.r) : rowImg :=
    ⟨P.rowSet k, Finset.mem_image_of_mem P.rowSet (Finset.mem_univ k)⟩
  let fiber (R : rowImg) : Finset (Fin P.r) :=
    Finset.univ.filter (fun k : Fin P.r ↦ rowIdx k = R)
  have hrow_decomp (R : rowImg) :
      ∃ U_R : ∀ k : fiber R, Matrix κ (P.colSet k.1) ℂ,
        (∀ k, (U_R k)ᴴ * U_R k = 1) ∧
          (A.submatrix (Subtype.val : R.1 → ι) id)ᴴ * A.submatrix (Subtype.val : R.1 → ι) id =
            ∑ k : fiber R,
              U_R k *
                (A.submatrix (Subtype.val : P.rowSet k.1 → ι)
                  (Subtype.val : P.colSet k.1 → κ)).matrixAbs ^ 2 *
                (U_R k)ᴴ := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp R.2
    obtain ⟨i₀, hi₀⟩ := P.rowSet_nonempty k₀
    have hi₀R : i₀ ∈ R.1 := hk₀ ▸ hi₀
    let eR : (Σ k : fiber R, P.colSet k.1) ≃ κ := Equiv.ofBijective (fun s ↦ s.2.1) <| by
      refine ⟨?_, fun j ↦ ?_⟩
      · rintro ⟨⟨k₁, hk₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨j₂, hj₂⟩⟩ hjeq
        dsimp only at hjeq; subst hjeq
        have hk₁R : P.rowSet k₁ = R.1 := congrArg Subtype.val (Finset.mem_filter.mp hk₁).2
        have hk₂R : P.rowSet k₂ = R.1 := congrArg Subtype.val (Finset.mem_filter.mp hk₂).2
        have hkeq : k₁ = k₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (P.disjoint_colSet_of_mem_rowSet hne (hk₁R ▸ hi₀R) (hk₂R ▸ hi₀R)) hj₁ hj₂
        subst hkeq; rfl
      · let k := P.blockOf i₀ j
        have hk_mem : k ∈ fiber R := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, Subtype.ext ?_⟩
          rcases (P.isRowCompatible_iff.mp hrow) k k₀ with heq | hdj
          · exact heq.trans hk₀
          · exact False.elim (Finset.disjoint_left.mp hdj (P.row_mem_blockOf i₀ j) hi₀)
        exact ⟨⟨⟨k, hk_mem⟩, ⟨j, P.col_mem_blockOf i₀ j⟩⟩, rfl⟩
    let B : Matrix R.1 κ ℂ := A.submatrix Subtype.val id
    obtain ⟨W, hW_iso, hBB_eq⟩ :=
      exists_isometry_sum_equiv eR (posSemidef_conjTranspose_mul_self B)
    refine ⟨W, hW_iso, hBB_eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_)⟩
    have hdiag :
        (Bᴴ * B).submatrix (fun x : P.colSet k.1 ↦ eR ⟨k, x⟩)
            (fun x : P.colSet k.1 ↦ eR ⟨k, x⟩) =
          (A.submatrix (Subtype.val : P.rowSet k.1 → ι)
            (Subtype.val : P.colSet k.1 → κ)).matrixAbs ^ 2 := by
      rw [matrixAbs_sq]
      have hkR : P.rowSet k.1 = R.1 := congrArg Subtype.val (Finset.mem_filter.mp k.2).2
      ext j₁ j₂
      simp only [B, submatrix_apply, Matrix.mul_apply, conjTranspose_apply, id_eq,
        show ∀ s : Σ k : fiber R, P.colSet k.1, eR s = s.2.1 from fun _ ↦ rfl]
      rw [Finset.sum_coe_sort R.1 fun i ↦ star (A i j₁.1) * A i j₂.1,
        Finset.sum_coe_sort (P.rowSet k.1) fun i ↦ star (A i j₁.1) * A i j₂.1, hkR]
    rw [hdiag]
  choose U_R hU_R_iso hU_R_sum using hrow_decomp
  have hk_mem (k : Fin P.r) : k ∈ fiber (rowIdx k) := Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
  let U : ∀ k : Fin P.r, Matrix κ (P.colSet k) ℂ := fun k ↦ U_R (rowIdx k) ⟨k, hk_mem k⟩
  refine ⟨U, fun k ↦ hU_R_iso (rowIdx k) ⟨k, hk_mem k⟩, ?_⟩
  rw [matrixAbs_sq]
  have hAA_rows : Aᴴ * A =
      ∑ R : rowImg,
        (A.submatrix (Subtype.val : R.1 → ι) id)ᴴ * A.submatrix (Subtype.val : R.1 → ι) id := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset rowImg) (fun R : rowImg ↦ R.1) := by
      intro R₁ _ R₂ _ hne
      obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp R₁.2
      obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp R₂.2
      dsimp only [Function.onFun]
      rcases (P.isRowCompatible_iff.mp hrow) k₁ k₂ with heq | hdj
      · exact False.elim (hne (Subtype.ext (hk₁.symm.trans (heq.trans hk₂))))
      · rwa [← hk₁, ← hk₂]
    have hbiUnion : (Finset.univ : Finset rowImg).biUnion (fun R : rowImg ↦ R.1) = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨rowIdx (P.blockOf i j₀), P.row_mem_blockOf i j₀⟩
    ext c₁ c₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, submatrix_apply, id_eq]
    rw [← hbiUnion, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun R _ ↦
      (Finset.sum_coe_sort R.1 fun i ↦ star (A i c₁) * A i c₂).symm
  rw [hAA_rows]
  have hterm_eq (R : rowImg) (k : Fin P.r) (hk : k ∈ fiber R) :
      U_R R ⟨k, hk⟩ *
          (A.submatrix (Subtype.val : P.rowSet k → ι)
            (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 *
          (U_R R ⟨k, hk⟩)ᴴ =
        U k *
          (A.submatrix (Subtype.val : P.rowSet k → ι)
            (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 *
          (U k)ᴴ := by
    have hR : rowIdx k = R := (Finset.mem_filter.mp hk).2
    subst hR; rfl
  have hfiber :
      ∑ R : rowImg,
          (A.submatrix (Subtype.val : R.1 → ι) id)ᴴ * A.submatrix (Subtype.val : R.1 → ι) id =
        ∑ R : rowImg, ∑ k ∈ fiber R,
          U k *
            (A.submatrix (Subtype.val : P.rowSet k → ι)
              (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 *
            (U k)ᴴ :=
    Finset.sum_congr rfl fun R _ ↦ by
      rw [hU_R_sum R, ← Finset.sum_attach (fiber R)]
      exact Finset.sum_congr rfl fun k _ ↦ hterm_eq R k.1 k.2
  rw [hfiber]
  exact Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_univ (rowIdx k)) _

/-- **Pythagorean theorem for general rectangle partitions.** If `P : RectPartition ι κ` is row- or
column-compatible, then `|A|² = ∑ k, U k * |A_k|² * (U k)ᴴ` for some isometries
`U k : Matrix κ (P.colSet k) ℂ` (`(U k)ᴴ * U k = 1`). -/
theorem pythagorean_rectPartition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (P : RectPartition ι κ)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) :
    ∃ U : ∀ k : Fin P.r, Matrix κ (P.colSet k) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
        A.matrixAbs ^ 2 =
          ∑ k : Fin P.r,
            U k *
              (A.submatrix (Subtype.val : P.rowSet k → ι)
                (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 *
              (U k)ᴴ := by
  rcases Nat.eq_zero_or_pos P.r with hr0 | hrpos
  · have hfin (k : Fin P.r) : False := by have := k.isLt; omega
    refine ⟨fun k ↦ False.elim (hfin k), fun k ↦ False.elim (hfin k), ?_⟩
    have hnot : ¬ (Nonempty ι ∧ Nonempty κ) := by rw [← P.r_pos_iff]; omega
    rw [matrixAbs_sq, Finset.sum_eq_zero (fun k _ ↦ False.elim (hfin k))]
    ext c₁ c₂
    have hempty : IsEmpty ι := by by_contra hne; exact hnot ⟨not_isEmpty_iff.mp hne, ⟨c₁⟩⟩
    simp [Matrix.mul_apply]
  · rcases hP with hrow | hcol
    · exact pythagorean_rectPartition_rowCompatible A P hrpos hrow
    · exact pythagorean_rectPartition_colCompatible A P hrpos hcol

private def blockRowEquiv {d d' : ℕ} (P : BlockPartition d d') (k : Fin P.r) :
    Fin (P.rowLen k) ≃ P.rowFinset k where
  toFun i := ⟨P.rowEmb k i, by
    rw [P.mem_rowFinset_iff, Finset.mem_Ico, P.val_rowEmb_apply]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩⟩
  invFun i := ⟨(i.1 : ℕ) - P.rowStart k, by
    have hi := (P.mem_rowFinset_iff k i.1).mp i.2; rw [Finset.mem_Ico] at hi; omega⟩
  left_inv i := by ext; dsimp only; rw [P.val_rowEmb_apply]; omega
  right_inv i := by
    apply Subtype.ext; apply Fin.ext
    have hi := (P.mem_rowFinset_iff k i.1).mp i.2; rw [Finset.mem_Ico] at hi
    change P.rowStart k + ((i.1 : ℕ) - P.rowStart k) = (i.1 : ℕ); omega

private def blockColEquiv {d d' : ℕ} (P : BlockPartition d d') (k : Fin P.r) :
    Fin (P.colLen k) ≃ P.colFinset k :=
  blockRowEquiv P.transpose k

/-- **Trace-square identity for arbitrary block partitions.** For any `d × d'` complex matrix `A`
and any contiguous block partition `P : BlockPartition d d'`,
`Tr(|A|²) = ∑ k, Tr(|P.block A k|²)`. -/
theorem trace_matrixAbs_sq_eq_sum {d d' : ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') :
    (A.matrixAbs ^ 2).trace = ∑ k : Fin P.r, ((P.block A k).matrixAbs ^ 2).trace := by
  simp_rw [matrixAbs_sq]
  have huniv :
      Finset.univ.biUnion (fun k : Fin P.r ↦ P.rowFinset k ×ˢ P.colFinset k) = Finset.univ := by
    ext ⟨i, j⟩
    simpa only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_product, true_and, iff_true,
      BlockPartition.toRectPartition_r, BlockPartition.toRectPartition_rowSet,
      BlockPartition.toRectPartition_colSet] using P.toRectPartition.cover i j
  have hdisj :
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin P.r)) : Set (Fin P.r))
        (fun k ↦ P.rowFinset k ×ˢ P.colFinset k) :=
    fun k _ l _ hkl ↦ P.toRectPartition.pairwise_disjoint hkl
  calc (Aᴴ * A).trace
      = ∑ j : Fin d', ∑ i : Fin d, star (A i j) * A i j := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    _ = ∑ i : Fin d, ∑ j : Fin d', star (A i j) * A i j := Finset.sum_comm
    _ = ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d')), star (A p.1 p.2) * A p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin d × Fin d' ↦ star (A p.1 p.2) * A p.1 p.2)).symm
    _ = ∑ k : Fin P.r, ∑ p ∈ P.rowFinset k ×ˢ P.colFinset k, star (A p.1 p.2) * A p.1 p.2 := by
        rw [← huniv, Finset.sum_biUnion hdisj]
    _ = ∑ k : Fin P.r, ((P.block A k)ᴴ * P.block A k).trace := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_product, Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
          BlockPartition.block_apply]
        calc ∑ j ∈ P.colFinset k, ∑ i ∈ P.rowFinset k, star (A i j) * A i j
            = ∑ j : P.colFinset k, ∑ i : P.rowFinset k, star (A i.1 j.1) * A i.1 j.1 := by
              rw [← Finset.sum_coe_sort (P.colFinset k)]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_coe_sort (P.rowFinset k) _).symm
          _ = ∑ c : Fin (P.colLen k), ∑ r : Fin (P.rowLen k),
                star (A (P.rowEmb k r) (P.colEmb k c)) * A (P.rowEmb k r) (P.colEmb k c) := by
              rw [← (blockColEquiv P k).sum_comp]
              exact Finset.sum_congr rfl fun c _ ↦ ((blockRowEquiv P k).sum_comp _).symm

/-- **Pythagorean theorem for contiguous block partitions.** If `P : BlockPartition d d'` is row-
or column-compatible, there exist isometries `U k : Matrix (Fin d') (Fin (P.colLen k)) ℂ`
(`(U k)ᴴ * U k = 1`) such that `|A|² = ∑ k, U k * |P.block A k|² * (U k)ᴴ`. -/
theorem pythagorean_blockPartition {d d' : ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hP : P.IsRowCompatible ∨ P.IsColCompatible) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
        A.matrixAbs ^ 2 =
          ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ := by
  have hP' : P.toRectPartition.IsRowCompatible ∨ P.toRectPartition.IsColCompatible := hP
  obtain ⟨V, hV_iso, hV_sum⟩ := pythagorean_rectPartition A P.toRectPartition hP'
  let V' : ∀ k : Fin P.r, Matrix (Fin d') (P.colFinset k) ℂ := fun k ↦ V k
  have hV'_iso (k : Fin P.r) : (V' k)ᴴ * V' k = 1 := hV_iso k
  let U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ :=
    fun k ↦ (V' k).submatrix id (blockColEquiv P k)
  refine ⟨U, fun k ↦ ?_, ?_⟩
  · ext c₁ c₂
    have hij := congr_fun₂ (hV'_iso k) (blockColEquiv P k c₁) (blockColEquiv P k c₂)
    simpa only [U, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, (blockColEquiv P k).injective.eq_iff] using hij
  · rw [hV_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let B : Matrix (P.colFinset k) (P.colFinset k) ℂ :=
      (A.submatrix (Subtype.val : P.rowFinset k → Fin d)
        (Subtype.val : P.colFinset k → Fin d')).matrixAbs ^ 2
    change V' k * B * (V' k)ᴴ = U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ
    have hblock_gram :
        (P.block A k).matrixAbs ^ 2 = B.submatrix (blockColEquiv P k) (blockColEquiv P k) := by
      dsimp only [B]
      rw [matrixAbs_sq, matrixAbs_sq]
      ext c₁ c₂
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
      exact (blockRowEquiv P k).sum_comp fun r ↦
        star (A r.1 (blockColEquiv P k c₁).1) * A r.1 (blockColEquiv P k c₂).1
    rw [hblock_gram]
    ext r c
    simp only [U, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    have hinner (x : Fin (P.colLen k)) :
        ∑ y : Fin (P.colLen k),
            V' k r (blockColEquiv P k y) * B (blockColEquiv P k y) (blockColEquiv P k x) =
          ∑ y : P.colFinset k, V' k r y * B y (blockColEquiv P k x) :=
      (blockColEquiv P k).sum_comp fun y ↦ V' k r y * B y (blockColEquiv P k x)
    simp_rw [hinner]
    exact ((blockColEquiv P k).sum_comp fun x ↦
      (∑ y : P.colFinset k, V' k r y * B y x) * star (V' k c x)).symm

end Pythagorean

/-! ### 2. Weyl Singular-Value Bound and Three-Block Corollaries -/

section SingularValuesAndThreeBlocks

/-- **Additive squared singular-value inequality for compatible block partitions.** If
`P : BlockPartition d d'` is row- or column-compatible, then for every `j : Fin P.r → ℕ`,
`σ_{∑ k, j k}(A)² ≤ ∑ k, σ_{j k}(P.block A k)²`. -/
theorem singularValues_sq_le_sum_of_isRowOrColCompatible {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) (j : Fin P.r → ℕ) :
    A.toEuclideanLin.singularValues (∑ k, j k) ^ 2 ≤
      ∑ k, (P.block A k).toEuclideanLin.singularValues (j k) ^ 2 := by
  obtain ⟨U, hU, hpyth⟩ := pythagorean_blockPartition A P hP
  rw [← singularValues_matrixAbs_sq A (∑ k, j k), hpyth]
  calc (∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ).toEuclideanLin.singularValues
          (∑ k : Fin P.r, j k)
      ≤ ∑ k : Fin P.r,
          (U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ).toEuclideanLin.singularValues (j k) :=
        singularValues_sum_le Finset.univ
          (fun k ↦ U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ) j
    _ = ∑ k : Fin P.r, (P.block A k).toEuclideanLin.singularValues (j k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [singularValues_isometry_conj (hU k), singularValues_matrixAbs_sq]

/-- **Three-block Pythagorean theorem.** Every contiguous 3-block partition `P` of `A` admits
isometries `U k : Matrix (Fin d') (Fin (P.colLen k)) ℂ` with
`|A|² = ∑ k, U k * |P.block A k|² * (U k)ᴴ`. -/
theorem pythagorean_three_blocks {d d' : ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hr : P.r = 3) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
        A.matrixAbs ^ 2 =
          ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ :=
  pythagorean_blockPartition A P (P.isRowCompatible_or_isColCompatible_of_r_le_three hr.le)

/-- **Three-block singular-value inequality from the abstract:** for any 3-block partition `P` of
`A`, `σ₃(A)² ≤ σ₂(A₀)² + σ₁(A₁)² + σ₀(A₂)²` (in 0-based singular-value indexing). -/
theorem singularValues_three_sq_le_three_blocks {d d' : ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hr : P.r = 3) :
    A.toEuclideanLin.singularValues 3 ^ 2 ≤
      (P.block A (Fin.cast hr.symm 0)).toEuclideanLin.singularValues 2 ^ 2 +
        (P.block A (Fin.cast hr.symm 1)).toEuclideanLin.singularValues 1 ^ 2 +
        (P.block A (Fin.cast hr.symm 2)).toEuclideanLin.singularValues 0 ^ 2 := by
  let j : Fin P.r → ℕ := fun k ↦ (![2, 1, 0] : Fin 3 → ℕ) (Fin.cast hr k)
  have hsum_j : ∑ k : Fin P.r, j k = 3 := by
    rw [← (finCongr hr.symm).sum_comp]
    simp [j, Fin.sum_univ_three]
  have hbound := singularValues_sq_le_sum_of_isRowOrColCompatible A P
    (P.isRowCompatible_or_isColCompatible_of_r_le_three hr.le) j
  rw [hsum_j] at hbound
  refine hbound.trans_eq ?_
  rw [← (finCongr hr.symm).sum_comp, Fin.sum_univ_three]
  rfl

private lemma matrixAbs_sq_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) : (B.matrixAbs ^ 2).PosSemidef := by
  rw [matrixAbs_sq]; exact posSemidef_conjTranspose_mul_self B

private lemma matrixAbs_sq_rpow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) {p : ℝ} (hp : 0 ≤ p) :
    (B.matrixAbs ^ 2) ^ p = B.matrixAbs ^ (2 * p) := by
  rw [show B.matrixAbs ^ 2 = B.matrixAbs ^ (2 : ℝ) by rw [matrixAbs_sq, matrixAbs_rpow_two],
    CFC.rpow_rpow_of_exponent_nonneg _ 2 p zero_le_two hp (posSemidef_matrixAbs B).nonneg]

private lemma re_trace_matrixAbs_rpow_le_sum_of_isRowOrColCompatible {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) {p : ℝ} (hp : 1 ≤ p) :
    (RCLike.re (A.matrixAbs ^ (2 * p)).trace) ^ (1 / p) ≤
      ∑ k : Fin P.r, (RCLike.re ((P.block A k).matrixAbs ^ (2 * p)).trace) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨U, hU, hpyth⟩ := pythagorean_blockPartition A P hP
  let X : Fin P.r → Matrix (Fin d') (Fin d') ℂ := fun k ↦ U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ
  rw [← matrixAbs_sq_rpow A hp0.le, hpyth]
  refine (PosSemidef.re_trace_sum_rpow_one_div_le Finset.univ (X := X)
    (fun k _ ↦ (matrixAbs_sq_posSemidef (P.block A k)).mul_mul_conjTranspose_same (U k))
    hp).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [(matrixAbs_sq_posSemidef (P.block A k)).re_trace_rpow_isometry_conj (hU k) hp0,
    matrixAbs_sq_rpow _ hp0.le]

private lemma sum_re_trace_matrixAbs_rpow_le_of_isRowOrColCompatible {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑ k : Fin P.r, (RCLike.re ((P.block A k).matrixAbs ^ (2 * p)).trace) ^ (1 / p) ≤
      (RCLike.re (A.matrixAbs ^ (2 * p)).trace) ^ (1 / p) := by
  obtain ⟨U, hU, hpyth⟩ := pythagorean_blockPartition A P hP
  let X : Fin P.r → Matrix (Fin d') (Fin d') ℂ := fun k ↦ U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ
  rw [← matrixAbs_sq_rpow A hp0.le, hpyth]
  refine Eq.trans_le (Finset.sum_congr rfl fun k _ ↦ ?_)
    (PosSemidef.sum_re_trace_rpow_one_div_le Finset.univ (X := X)
      (fun k _ ↦ (matrixAbs_sq_posSemidef (P.block A k)).mul_mul_conjTranspose_same (U k)) hp0 hp1)
  rw [← matrixAbs_sq_rpow _ hp0.le,
    ← (matrixAbs_sq_posSemidef (P.block A k)).re_trace_rpow_isometry_conj (hU k) hp0]

private lemma schattenNorm_sq_eq_re_trace_rpow_half {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℂ) {q : ℝ} (hq : 0 < q) :
    schattenNorm q B ^ 2 = (RCLike.re (B.matrixAbs ^ (2 * (q / 2))).trace) ^ (1 / (q / 2)) := by
  have hp : 0 < q / 2 := half_pos hq
  rw [schattenNorm_sq_eq_schattenNorm_half_matrixAbs_sq hq B,
    schattenNorm_eq_re_trace_matrixAbs_rpow hp (B.matrixAbs ^ 2),
    (matrixAbs_sq_posSemidef B).matrixAbs_eq, matrixAbs_sq_rpow B hp.le]

/-- **Three-block trace-power inequality:** for any 3-block partition `P` of `A` and `1 ≤ p`,
`(re Tr(|A|^(2p)))^(1 / p) ≤ ∑ k, (re Tr(|P.block A k|^(2p)))^(1 / p)`. -/
theorem re_trace_matrixAbs_rpow_le_sum_three_blocks {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : P.r = 3)
    {p : ℝ} (hp : 1 ≤ p) :
    (RCLike.re (A.matrixAbs ^ (2 * p)).trace) ^ (1 / p) ≤
      ∑ k : Fin P.r, (RCLike.re ((P.block A k).matrixAbs ^ (2 * p)).trace) ^ (1 / p) :=
  re_trace_matrixAbs_rpow_le_sum_of_isRowOrColCompatible A P
    (P.isRowCompatible_or_isColCompatible_of_r_le_three hr.le) hp

/-- **Three-block Schatten norm inequality:** for any 3-block partition `P` of `A` and `2 ≤ q`,
`‖A‖_q² ≤ ∑ k, ‖P.block A k‖_q²`. -/
theorem schattenNorm_sq_le_sum_three_blocks {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : P.r = 3)
    {q : ℝ} (hq : 2 ≤ q) :
    schattenNorm q A ^ 2 ≤ ∑ k : Fin P.r, schattenNorm q (P.block A k) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hp : 1 ≤ q / 2 := by linarith
  rw [schattenNorm_sq_eq_re_trace_rpow_half A hq0]
  simp_rw [schattenNorm_sq_eq_re_trace_rpow_half _ hq0]
  exact re_trace_matrixAbs_rpow_le_sum_three_blocks A P hr hp

end SingularValuesAndThreeBlocks

/-! ### 3. Direct-Sum Isometric and Unitary-Orbit Averages -/

section DirectSumAverage

/-- **Direct-sum isometric average for compatible block partitions.** If `0 < P.r` and
`P : BlockPartition d d'` is row- or column-compatible, then there exist `P.r` isometries
`V j : Matrix (Fin (∑ k, P.colLen k)) (Fin d') ℂ` (`(V j)ᴴ * V j = 1`) such that
`⨁ k, |P.block A k|² = (1 / P.r) • ∑ j, V j * |A|² * (V j)ᴴ`. -/
theorem directSumCol_matrixAbs_sq_eq_avg {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : 0 < P.r)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) :
    ∃ V : Fin P.r → Matrix (Fin (∑ k, P.colLen k)) (Fin d') ℂ,
      (∀ j, (V j)ᴴ * V j = 1) ∧
        P.directSumCol (fun k ↦ (P.block A k).matrixAbs ^ 2) =
          (1 / (P.r : ℝ)) • ∑ j : Fin P.r, V j * A.matrixAbs ^ 2 * (V j)ᴴ := by
  obtain ⟨U, hU, hpyth⟩ := pythagorean_blockPartition A P hP
  have hcard : Fintype.card (Fin d') ≤ Fintype.card (Σ k : Fin P.r, Fin (P.colLen k)) := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using P.col_le_sum_colLen hr
  obtain ⟨W, hW_iso, hW_avg⟩ :=
    PosSemidef.exists_isometry_blockDiagonal'_eq_avg hr
      (fun k ↦ matrixAbs_sq_posSemidef (P.block A k)) hU hcard
  rw [← hpyth] at hW_avg
  let V : Fin P.r → Matrix (Fin (∑ k, P.colLen k)) (Fin d') ℂ :=
    fun j ↦ (W j).submatrix P.sigmaColEquiv.symm id
  refine ⟨V, fun j ↦ isometry_submatrix_left P.sigmaColEquiv.symm (hW_iso j), ?_⟩
  rw [P.directSumCol_def, hW_avg]
  ext r c
  simp only [V, submatrix_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, id_eq]

/-- **Unitary-orbit average restatement of the direct-sum theorem.** Under the hypotheses of
`directSumCol_matrixAbs_sq_eq_avg`, `⨁ k, |P.block A k|²` is the uniform average of `P.r`
unitary conjugates of `|A|² ⊕ 0` padded to size `∑ k, P.colLen k`. -/
theorem directSumCol_matrixAbs_sq_eq_avg_unitary {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : 0 < P.r)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) :
    let e : Fin d' ⊕ Fin ((∑ k, P.colLen k) - d') ≃ Fin (∑ k, P.colLen k) :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (P.col_le_sum_colLen hr)))
    ∃ U : Fin P.r → unitaryGroup (Fin (∑ k, P.colLen k)) ℂ,
      P.directSumCol (fun k ↦ (P.block A k).matrixAbs ^ 2) =
        (1 / (P.r : ℝ)) • ∑ j : Fin P.r,
          (U j : Matrix (Fin (∑ k, P.colLen k)) (Fin (∑ k, P.colLen k)) ℂ) *
            ((fromBlocks (A.matrixAbs ^ 2) 0 0
                (0 : Matrix (Fin ((∑ k, P.colLen k) - d'))
                  (Fin ((∑ k, P.colLen k) - d')) ℂ)).submatrix e.symm e.symm) *
            (U j : Matrix (Fin (∑ k, P.colLen k)) (Fin (∑ k, P.colLen k)) ℂ)ᴴ := by
  let s := Fin d' ⊕ Fin ((∑ k, P.colLen k) - d')
  let e : s ≃ Fin (∑ k, P.colLen k) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (P.col_le_sum_colLen hr)))
  obtain ⟨V, hV_iso, hV_avg⟩ := directSumCol_matrixAbs_sq_eq_avg A P hr hP
  have hext (j : Fin P.r) :
      ∃ W : unitaryGroup s ℂ,
        (W : Matrix s s ℂ).submatrix id Sum.inl = (V j).submatrix e id := by
    obtain ⟨W, hW_mem, hW_inl⟩ :=
      exists_mem_unitaryGroup_submatrix_inl_eq (isometry_submatrix_left e (hV_iso j))
    exact ⟨⟨W, hW_mem⟩, hW_inl⟩
  choose W hW_inl using hext
  let U : Fin P.r → unitaryGroup (Fin (∑ k, P.colLen k)) ℂ :=
    fun j ↦ ⟨(W j : Matrix s s ℂ).submatrix e.symm e.symm,
      submatrix_equiv_mem_unitary.mpr (W j).2⟩
  let M : Matrix s s ℂ :=
    fromBlocks (A.matrixAbs ^ 2) 0 0
      (0 : Matrix (Fin ((∑ k, P.colLen k) - d')) (Fin ((∑ k, P.colLen k) - d')) ℂ)
  refine ⟨U, hV_avg.trans (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))⟩
  have hW_conj : (W j : Matrix s s ℂ) * M * (W j : Matrix s s ℂ)ᴴ =
      (V j).submatrix e id * A.matrixAbs ^ 2 * ((V j).submatrix e id)ᴴ := by
    rw [← hW_inl j]; ext r c
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    rw [Fintype.sum_sum_type]
    have h1 (x : Fin d') : ∑ y : s, (W j : Matrix s s ℂ) r y * M y (Sum.inl x) =
        ∑ y : Fin d', (W j : Matrix s s ℂ) r (Sum.inl y) * (A.matrixAbs ^ 2) y x := by
      rw [Fintype.sum_sum_type]; simp [M, fromBlocks_apply₁₁, fromBlocks_apply₂₁]
    have h2 (x : Fin ((∑ k, P.colLen k) - d')) :
        ∑ y : s, (W j : Matrix s s ℂ) r y * M y (Sum.inr x) = 0 := by
      rw [Fintype.sum_sum_type]; simp [M, fromBlocks_apply₁₂, fromBlocks_apply₂₂]
    simp_rw [h1, h2, zero_mul, Finset.sum_const_zero, add_zero]
  have hsub_mul :
      (U j : Matrix (Fin (∑ k, P.colLen k)) (Fin (∑ k, P.colLen k)) ℂ) *
          (M.submatrix e.symm e.symm) *
          (U j : Matrix (Fin (∑ k, P.colLen k)) (Fin (∑ k, P.colLen k)) ℂ)ᴴ =
        ((W j : Matrix s s ℂ) * M * (W j : Matrix s s ℂ)ᴴ).submatrix e.symm e.symm := by
    dsimp only [U]
    rw [conjTranspose_submatrix, ← submatrix_mul_equiv _ _ _ e.symm,
      ← submatrix_mul_equiv _ _ _ e.symm]
  rw [show (fromBlocks (A.matrixAbs ^ 2) 0 0
      (0 : Matrix (Fin ((∑ k, P.colLen k) - d')) (Fin ((∑ k, P.colLen k) - d')) ℂ)) = M from rfl,
    hsub_mul, hW_conj]
  ext r c
  simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, id_eq, Equiv.apply_symm_apply]

end DirectSumAverage

/-! ### 4. Bhatia–Kittaneh Schatten Norm Inequalities -/

section BhatiaKittaneh

private lemma re_trace_directSumCol_rpow {d d' : ℕ} (P : BlockPartition d d')
    {B : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) ℂ}
    (hB : ∀ k, (B k).PosSemidef) {p : ℝ} (hp : 0 < p) :
    RCLike.re ((P.directSumCol B) ^ p).trace = ∑ k : Fin P.r, RCLike.re ((B k) ^ p).trace := by
  let E : Matrix (Fin (∑ k, P.colLen k)) (Σ k : Fin P.r, Fin (P.colLen k)) ℂ :=
    (1 : Matrix (Fin (∑ k, P.colLen k)) (Fin (∑ k, P.colLen k)) ℂ).submatrix id P.sigmaColEquiv
  have hE_apply (r : Fin (∑ k, P.colLen k)) (s : Σ k : Fin P.r, Fin (P.colLen k)) :
      E r s = if r = P.sigmaColEquiv s then 1 else 0 := by
    simp only [E, submatrix_apply, id_eq, Matrix.one_apply]
  have hE_iso : Eᴴ * E = 1 := by
    ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single (P.sigmaColEquiv x)]
    · simp only [conjTranspose_apply, hE_apply, ↓reduceIte, star_one, one_mul, Matrix.one_apply,
        P.sigmaColEquiv.injective.eq_iff]
    · intro r _ hr; simp only [conjTranspose_apply, hE_apply, hr, ↓reduceIte, star_zero, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hE_conj : E * blockDiagonal' B * Eᴴ = P.directSumCol B := by
    rw [P.directSumCol_def]; ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (P.sigmaColEquiv.symm c)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (P.sigmaColEquiv.symm r)]
      · simp only [conjTranspose_apply, hE_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul,
          star_one, mul_one, submatrix_apply]
      · intro s _ hs
        simp only [hE_apply, show r ≠ P.sigmaColEquiv s from
          fun h ↦ hs (P.sigmaColEquiv.symm_apply_eq.mpr h).symm, ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro s _ hs
      simp only [conjTranspose_apply, hE_apply, show c ≠ P.sigmaColEquiv s from
        fun h ↦ hs (P.sigmaColEquiv.symm_apply_eq.mpr h).symm, ↓reduceIte, star_zero, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hBD : (blockDiagonal' B).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_blockDiagonal'_iff.mpr fun k ↦ (hB k).isHermitian) fun v ↦ ?_
    have hquad : star v ⬝ᵥ (blockDiagonal' B *ᵥ v) =
        ∑ k : Fin P.r, star (fun j ↦ v ⟨k, j⟩) ⬝ᵥ (B k *ᵥ fun j ↦ v ⟨k, j⟩) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      rw [Finset.sum_eq_single k]
      · exact Finset.sum_congr rfl fun l _ ↦ by rw [blockDiagonal'_apply_eq]
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun l _ ↦ by rw [blockDiagonal'_apply_ne B j l hk'.symm, zero_mul]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ (hB k).dotProduct_mulVec_nonneg (fun j ↦ v ⟨k, j⟩)
  rw [← hE_conj, hBD.re_trace_rpow_isometry_conj hE_iso hp,
    PosSemidef.re_trace_blockDiagonal'_rpow hB hp]

private lemma re_trace_rpow_smul_isometry_conj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {B : Matrix n n ℂ} (hB : B.PosSemidef)
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 0 < p) :
    (RCLike.re ((c • (V * B * Vᴴ)) ^ p).trace) ^ (1 / p) =
      c * (RCLike.re (B ^ p).trace) ^ (1 / p) := by
  have hVBV : (V * B * Vᴴ).PosSemidef := hB.mul_mul_conjTranspose_same V
  have hsc (X : Matrix m m ℂ) (hX : X.PosSemidef) :
      (RCLike.re (X ^ p).trace) ^ (1 / p) = schattenNorm p X := by
    rw [schattenNorm_eq_re_trace_matrixAbs_rpow hp X, hX.matrixAbs_eq]
  rw [hsc _ (hVBV.smul hc), RCLike.real_smul_eq_coe_smul (K := ℂ), schattenNorm_smul hp,
    RCLike.norm_ofReal, abs_of_nonneg hc, ← hsc _ hVBV, hB.re_trace_rpow_isometry_conj hV hp]

private lemma re_trace_directSumCol_matrixAbs_sq_rpow {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') {q : ℝ} (hq : 0 < q) :
    (RCLike.re ((P.directSumCol (fun k ↦ (P.block A k).matrixAbs ^ 2)) ^ (q / 2)).trace) ^
        (1 / (q / 2)) =
      (∑ k : Fin P.r, (schattenNorm q (P.block A k) ^ 2) ^ (q / 2)) ^ (1 / (q / 2)) := by
  have hp : 0 < q / 2 := half_pos hq
  rw [re_trace_directSumCol_rpow P (fun k ↦ matrixAbs_sq_posSemidef (P.block A k)) hp]
  refine congrArg (· ^ (1 / (q / 2))) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hnn : 0 ≤ RCLike.re (((P.block A k).matrixAbs ^ 2) ^ (q / 2)).trace := by
    rw [matrixAbs_sq_rpow _ hp.le, re_trace_matrixAbs_rpow (by linarith)]
    exact Finsupp.sum_nonneg fun i _ ↦
      Real.rpow_nonneg ((P.block A k).toEuclideanLin.singularValues_nonneg i) _
  rw [schattenNorm_sq_eq_re_trace_rpow_half _ hq, ← matrixAbs_sq_rpow _ hp.le,
    ← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma rpow_mean_rescale {r : ℕ} (hr : 0 < r) {s t p : ℝ} (ht : 0 ≤ t) :
    (r : ℝ) ^ (1 / p) * ((r : ℝ)⁻¹ * s) = (r : ℝ) ^ (1 / p - 1) * s ∧
      (r : ℝ) ^ (1 / p) * ((r : ℝ)⁻¹ * t) ^ (1 / p) = t ^ (1 / p) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  refine ⟨by rw [← mul_assoc, Real.rpow_sub hr_pos, Real.rpow_one, ← div_eq_mul_inv], ?_⟩
  rw [Real.mul_rpow (inv_nonneg.mpr hr_pos.le) ht, Real.inv_rpow hr_pos.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hr_pos (1 / p)).ne', one_mul]

private lemma rpow_sub_one_mul_sum_le {r : ℕ} (hr : 0 < r) (a : Fin r → ℝ)
    (ha : ∀ k, 0 ≤ a k) {p : ℝ} (hp : 1 ≤ p) :
    (r : ℝ) ^ (1 / p - 1) * ∑ k : Fin r, a k ≤ (∑ k : Fin r, a k ^ p) ^ (1 / p) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hjensen := (convexOn_rpow hp).map_sum_le (fun _ _ ↦ inv_nonneg.mpr hr_pos.le)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hr_pos.ne']) (fun k _ ↦ ha k)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hsum_nn : 0 ≤ (r : ℝ)⁻¹ * ∑ k : Fin r, a k :=
    mul_nonneg (inv_nonneg.mpr hr_pos.le) (Finset.sum_nonneg fun k _ ↦ ha k)
  have hpow_nn : 0 ≤ ∑ k : Fin r, a k ^ p := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha k) p
  have h1 : (r : ℝ)⁻¹ * ∑ k : Fin r, a k ≤ ((r : ℝ)⁻¹ * ∑ k : Fin r, a k ^ p) ^ (1 / p) := by
    rw [show (r : ℝ)⁻¹ * ∑ k : Fin r, a k = (((r : ℝ)⁻¹ * ∑ k : Fin r, a k) ^ p) ^ (1 / p) by
      rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn p) hjensen (one_div_pos.mpr hp0).le
  have ⟨hl, hright⟩ := rpow_mean_rescale hr (s := ∑ k : Fin r, a k) (t := ∑ k : Fin r, a k ^ p)
    (p := p) hpow_nn
  rw [← hl, ← hright]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hr_pos (1 / p)).le

private lemma sum_rpow_one_div_le_rpow_sub_one_mul_sum {r : ℕ} (hr : 0 < r) (a : Fin r → ℝ)
    (ha : ∀ k, 0 ≤ a k) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ k : Fin r, a k ^ p) ^ (1 / p) ≤ (r : ℝ) ^ (1 / p - 1) * ∑ k : Fin r, a k := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hjensen := (Real.concaveOn_rpow hp0.le hp1).le_map_sum (fun _ _ ↦ inv_nonneg.mpr hr_pos.le)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hr_pos.ne']) (fun k _ ↦ ha k)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hsum_nn : 0 ≤ (r : ℝ)⁻¹ * ∑ k : Fin r, a k :=
    mul_nonneg (inv_nonneg.mpr hr_pos.le) (Finset.sum_nonneg fun k _ ↦ ha k)
  have hpow_nn : 0 ≤ ∑ k : Fin r, a k ^ p := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha k) p
  have h1 : ((r : ℝ)⁻¹ * ∑ k : Fin r, a k ^ p) ^ (1 / p) ≤ (r : ℝ)⁻¹ * ∑ k : Fin r, a k := by
    rw [show (r : ℝ)⁻¹ * ∑ k : Fin r, a k = (((r : ℝ)⁻¹ * ∑ k : Fin r, a k) ^ p) ^ (1 / p) by
      rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hr_pos.le) hpow_nn) hjensen
      (one_div_pos.mpr hp0).le
  have ⟨hl, hright⟩ := rpow_mean_rescale hr (s := ∑ k : Fin r, a k) (t := ∑ k : Fin r, a k ^ p)
    (p := p) hpow_nn
  rw [← hl, ← hright]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hr_pos (1 / p)).le

private lemma sum_avg_isometry_re_trace_rpow {d d' m r : ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (hr : 0 < r) (V : Fin r → Matrix (Fin m) (Fin d') ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1)
    {q : ℝ} (hq : 0 < q) :
    ∑ j : Fin r,
        (RCLike.re (((1 / (r : ℝ)) • (V j * A.matrixAbs ^ 2 * (V j)ᴴ)) ^ (q / 2)).trace) ^
          (1 / (q / 2)) =
      schattenNorm q A ^ 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hp0 : 0 < q / 2 := half_pos hq
  calc ∑ j : Fin r,
          (RCLike.re (((1 / (r : ℝ)) • (V j * A.matrixAbs ^ 2 * (V j)ᴴ)) ^ (q / 2)).trace) ^
            (1 / (q / 2))
      = ∑ _j : Fin r, (1 / (r : ℝ)) * schattenNorm q A ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [re_trace_rpow_smul_isometry_conj (matrixAbs_sq_posSemidef A) (hV j)
            (one_div_pos.mpr hr_pos).le hp0, matrixAbs_sq_rpow A hp0.le,
            ← schattenNorm_sq_eq_re_trace_rpow_half A hq]
    _ = schattenNorm q A ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_one_div_cancel hr_pos.ne', one_mul]

/-- **Bhatia–Kittaneh Schatten norm inequalities (`q ≥ 2`).** For `0 < P.r`, a row- or
column-compatible block partition `P : BlockPartition d d'`, and `2 ≤ q`,
`P.r ^ (2 / q - 1) * ∑ k, ‖P.block A k‖_q² ≤ ‖A‖_q² ≤ ∑ k, ‖P.block A k‖_q²`. -/
theorem schattenNorm_sq_bounds_of_ge_two {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : 0 < P.r)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) {q : ℝ} (hq : 2 ≤ q) :
    (P.r : ℝ) ^ (2 / q - 1) * ∑ k : Fin P.r, schattenNorm q (P.block A k) ^ 2 ≤
        schattenNorm q A ^ 2 ∧
      schattenNorm q A ^ 2 ≤ ∑ k : Fin P.r, schattenNorm q (P.block A k) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hp1 : 1 ≤ q / 2 := by linarith
  have hr_pos : (0 : ℝ) < P.r := Nat.cast_pos.mpr hr
  constructor
  · obtain ⟨V, hV_iso, hV_avg⟩ := directSumCol_matrixAbs_sq_eq_avg A P hr hP
    let X : Fin P.r → Matrix (Fin (∑ k, P.colLen k)) (Fin (∑ k, P.colLen k)) ℂ :=
      fun j ↦ (1 / (P.r : ℝ)) • (V j * A.matrixAbs ^ 2 * (V j)ᴴ)
    have hpsd (j : Fin P.r) : (X j).PosSemidef :=
      ((matrixAbs_sq_posSemidef A).mul_mul_conjTranspose_same (V j)).smul
        (one_div_pos.mpr hr_pos).le
    have hD_le :
        (RCLike.re ((P.directSumCol (fun k ↦ (P.block A k).matrixAbs ^ 2)) ^ (q / 2)).trace) ^
            (1 / (q / 2)) ≤ schattenNorm q A ^ 2 := by
      rw [show P.directSumCol (fun k ↦ (P.block A k).matrixAbs ^ 2) = ∑ j : Fin P.r, X j by
        simpa only [X, Finset.smul_sum] using hV_avg]
      exact (PosSemidef.re_trace_sum_rpow_one_div_le Finset.univ (X := X) (fun j _ ↦ hpsd j)
        hp1).trans_eq (sum_avg_isometry_re_trace_rpow A hr V hV_iso hq0)
    rw [re_trace_directSumCol_matrixAbs_sq_rpow A P hq0] at hD_le
    rw [show 2 / q - 1 = 1 / (q / 2) - 1 by ring]
    exact (rpow_sub_one_mul_sum_le hr (fun k ↦ schattenNorm q (P.block A k) ^ 2)
      (fun k ↦ sq_nonneg _) hp1).trans hD_le
  · rw [schattenNorm_sq_eq_re_trace_rpow_half A hq0]
    simp_rw [schattenNorm_sq_eq_re_trace_rpow_half _ hq0]
    exact re_trace_matrixAbs_rpow_le_sum_of_isRowOrColCompatible A P hP hp1

/-- **Bhatia–Kittaneh Schatten quasinorm inequalities (`0 < q < 2`).** For `0 < P.r`, a row- or
column-compatible block partition `P : BlockPartition d d'`, and `0 < q < 2`,
`∑ k, ‖P.block A k‖_q² ≤ ‖A‖_q² ≤ P.r ^ (2 / q - 1) * ∑ k, ‖P.block A k‖_q²`. -/
theorem schattenNorm_sq_bounds_of_lt_two {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : 0 < P.r)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    ∑ k : Fin P.r, schattenNorm q (P.block A k) ^ 2 ≤ schattenNorm q A ^ 2 ∧
      schattenNorm q A ^ 2 ≤
        (P.r : ℝ) ^ (2 / q - 1) * ∑ k : Fin P.r, schattenNorm q (P.block A k) ^ 2 := by
  have hp0 : 0 < q / 2 := half_pos hq0
  have hp1 : q / 2 ≤ 1 := by linarith
  have hr_pos : (0 : ℝ) < P.r := Nat.cast_pos.mpr hr
  constructor
  · rw [schattenNorm_sq_eq_re_trace_rpow_half A hq0]
    simp_rw [schattenNorm_sq_eq_re_trace_rpow_half _ hq0]
    exact sum_re_trace_matrixAbs_rpow_le_of_isRowOrColCompatible A P hP hp0 hp1
  · obtain ⟨V, hV_iso, hV_avg⟩ := directSumCol_matrixAbs_sq_eq_avg A P hr hP
    let X : Fin P.r → Matrix (Fin (∑ k, P.colLen k)) (Fin (∑ k, P.colLen k)) ℂ :=
      fun j ↦ (1 / (P.r : ℝ)) • (V j * A.matrixAbs ^ 2 * (V j)ᴴ)
    have hpsd (j : Fin P.r) : (X j).PosSemidef :=
      ((matrixAbs_sq_posSemidef A).mul_mul_conjTranspose_same (V j)).smul
        (one_div_pos.mpr hr_pos).le
    have hle_D :
        schattenNorm q A ^ 2 ≤
          (RCLike.re ((P.directSumCol (fun k ↦ (P.block A k).matrixAbs ^ 2)) ^ (q / 2)).trace) ^
            (1 / (q / 2)) := by
      rw [show P.directSumCol (fun k ↦ (P.block A k).matrixAbs ^ 2) = ∑ j : Fin P.r, X j by
        simpa only [X, Finset.smul_sum] using hV_avg,
        ← sum_avg_isometry_re_trace_rpow A hr V hV_iso hq0]
      exact PosSemidef.sum_re_trace_rpow_one_div_le Finset.univ (X := X) (fun j _ ↦ hpsd j) hp0 hp1
    rw [re_trace_directSumCol_matrixAbs_sq_rpow A P hq0] at hle_D
    rw [show 2 / q - 1 = 1 / (q / 2) - 1 by ring]
    exact hle_D.trans
      (sum_rpow_one_div_le_rpow_sub_one_mul_sum hr (fun k ↦ schattenNorm q (P.block A k) ^ 2)
        (fun k ↦ sq_nonneg _) hp0 hp1)

end BhatiaKittaneh

/-! ### 5. Uniform Unitary-Orbit Average under Positive Semidefinite Majorization -/

section Majorization

/-- **Uniform unitary-orbit average under positive semidefinite spectral majorization.** If
`0 < n` and `A, B : Matrix (Fin n) (Fin n) ℂ` are positive semidefinite with `A ≺ B`, then
`A = (1 / n) • ∑ i, U i * B * (U i)ᴴ` for some `U : Fin n → unitaryGroup (Fin n) ℂ`. -/
theorem posSemidef_eq_avg_unitaryGroup_of_majorizedBy {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hmaj : TauCeti.MajorizedBy
      (fun j : Fin n ↦ A.toEuclideanLin.singularValues j)
      (fun j : Fin n ↦ B.toEuclideanLin.singularValues j)) :
    ∃ U : Fin n → unitaryGroup (Fin n) ℂ,
      A = (1 / (n : ℝ)) • ∑ i : Fin n,
        (U i : Matrix (Fin n) (Fin n) ℂ) * B * (U i : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
  hA.exists_mem_unitaryGroup_eq_avg_of_majorizedBy hn hB hmaj

end Majorization

end Papers.arxiv_2011_13261
