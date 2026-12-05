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

import PaperLib.Analysis.Matrix.UnitaryOrbit.ConvexInequalities

/-!
# Four-Block Pythagorean Theorem and Power Inequalities (`arXiv:2011.13261`, Section 4)

Formalization of Section 4, Introduction Corollary , and the Abstract
three-block `√3` inequality of Jean-Christophe Bourin and Eun-Young Lee, *A Pythagorean theorem for
partitioned matrices* (`main.tex`).

## Main declarations

- `Papers.arxiv_2011_13261.pythagorean_four_blocks_rectPartition`,
  `Papers.arxiv_2011_13261.pythagorean_four_blocks`: unconditional Pythagorean decompositions
  for arbitrary 4-block rectangle and contiguous block partitions.
- `Papers.arxiv_2011_13261.rpow_pythagorean_ge`,
  `Papers.arxiv_2011_13261.rpow_pythagorean_le`: general `r`-block `p`-th power operator
  inequalities (`2 ≤ p` and `0 < p ≤ 2`) from a Pythagorean decomposition.
- `Papers.arxiv_2011_13261.rpow_four_blocks_ge`,
  `Papers.arxiv_2011_13261.rpow_four_blocks_le`: four-block `p`-th power operator inequalities
  with constant `2 ^ (2 - p)` for `2 < p` and `0 < p < 2`.
- `Papers.arxiv_2011_13261.matrixAbs_four_blocks_le_two_smul`,
  `Papers.arxiv_2011_13261.matrixAbs_four_blocks_sharpness`: four-block reverse-triangle-type
  modulus bound (`2`) and sharpness witness.
- `Papers.arxiv_2011_13261.matrixAbs_three_blocks_le_sqrt_three_smul`,
  `Papers.arxiv_2011_13261.matrixAbs_two_blocks_le_sqrt_two_smul`,
  `Papers.arxiv_2011_13261.matrixAbs_three_blocks_sharpness`,
  `Papers.arxiv_2011_13261.matrixAbs_two_blocks_sharpness`: three-block (`√3`) and two-block
  (`√2`) modulus bounds and sharpness witnesses on rank-one row partitions.
- `Papers.arxiv_2011_13261.fiveByFiveFourBlocks_pythagorean_and_matrixAbs_le`: non-vacuity
  witness on `Papers.arxiv_2011_13261.BlockPartition.fiveByFiveFourBlocks`.

## Source correspondence

- `main.tex`:
  - Abstract (line 68) & Section 4 Remark (lines 529–536):
    `Papers.arxiv_2011_13261.matrixAbs_three_blocks_le_sqrt_three_smul`,
    `Papers.arxiv_2011_13261.matrixAbs_two_blocks_le_sqrt_two_smul`,
    `Papers.arxiv_2011_13261.matrixAbs_three_blocks_sharpness`,
    `Papers.arxiv_2011_13261.matrixAbs_two_blocks_sharpness`.
  - Section 1 & Section 4 (lines 512–515):
    `Papers.arxiv_2011_13261.matrixAbs_four_blocks_le_two_smul`,
    `Papers.arxiv_2011_13261.matrixAbs_four_blocks_sharpness`.
  - Section 1 (line 100) & Section 4:
    `Papers.arxiv_2011_13261.pythagorean_four_blocks_rectPartition`,
    `Papers.arxiv_2011_13261.pythagorean_four_blocks`,
    `Papers.arxiv_2011_13261.fiveByFiveFourBlocks_pythagorean_and_matrixAbs_le`.
  - Section 4: `Papers.arxiv_2011_13261.rpow_pythagorean_ge`,
    `Papers.arxiv_2011_13261.rpow_pythagorean_le`,
    `Papers.arxiv_2011_13261.rpow_four_blocks_ge`,
    `Papers.arxiv_2011_13261.rpow_four_blocks_le`.

## Formalization Notes

- In `main.tex`,  (line 459) repeats `|B|^2` in place of
  `|C|^2, |D|^2`, and lines 523–525 write `V(f|B|^2V^*)` for `f(V|B|^2V^*)` and `\bM_d'` for
  `\bM_{d'}`; the statements themselves are unaffected.
-/

public section

namespace Papers.arxiv_2011_13261

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-! ### 1. Four-Block Pythagorean Theorem -/

section FourBlockPythagorean

private lemma isometry_submatrix_left {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (e : β ≃ α) {W : Matrix α γ ℂ} (hW : Wᴴ * W = 1) :
    (W.submatrix e id)ᴴ * W.submatrix e id = 1 := by
  rw [← hW]; ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
  exact e.sum_comp fun r ↦ star (W r i) * W r j

private lemma isometry_submatrix_right {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]
    (e : γ ≃ β) {W : Matrix α β ℂ} (hW : Wᴴ * W = 1) :
    (W.submatrix id e)ᴴ * W.submatrix id e = 1 := by
  ext c₁ c₂
  simpa only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply,
    e.injective.eq_iff] using congr_fun₂ hW (e c₁) (e c₂)

private lemma submatrix_right_mul_conj {α β γ : Type*} [Fintype β] [Fintype γ]
    (e : γ ≃ β) (M : Matrix α β ℂ) (B : Matrix β β ℂ) :
    M.submatrix id e * B.submatrix e e * (M.submatrix id e)ᴴ = M * B * Mᴴ := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv M B id e e,
    submatrix_mul_equiv (M * B) Mᴴ id e id]; rfl

private lemma skipBlockIdx_ne_self {r : ℕ} (k : Fin r) (m : Fin (r - 1)) :
    RectPartition.skipBlockIdx k m ≠ k := by
  let e := finCongr (Nat.sub_add_cancel k.pos)
  intro h; have h' := congrArg e.symm h
  change e.symm (e ((e.symm k).succAbove m)) = e.symm k at h'
  rw [e.symm_apply_apply] at h'; exact Fin.succAbove_ne _ _ h'

private lemma assemble_option_isometry_sum {κ : Type*} [Fintype κ] {r : ℕ}
    {C : Fin r → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (k₀ : Fin r) (B : ∀ k, Matrix (C k) (C k) ℂ)
    (U₀ : Matrix κ (C k₀) ℂ) (hU₀ : U₀ᴴ * U₀ = 1)
    (W : ∀ m : Fin (r - 1), Matrix κ (C (RectPartition.skipBlockIdx k₀ m)) ℂ)
    (hW : ∀ m, (W m)ᴴ * W m = 1) :
    ∃ U : ∀ k : Fin r, Matrix κ (C k) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      ∑ k, U k * B k * (U k)ᴴ =
        U₀ * B k₀ * U₀ᴴ + ∑ m, W m * B (RectPartition.skipBlockIdx k₀ m) * (W m)ᴴ := by
  let e0 := finCongr (Nat.sub_add_cancel k₀.pos)
  let e : Option (Fin (r - 1)) ≃ Fin r :=
    Equiv.ofBijective (Option.elim' k₀ (RectPartition.skipBlockIdx k₀)) <| by
      refine ⟨fun a b hab ↦ ?_, fun l ↦ ?_⟩
      · cases a <;> cases b
        · rfl
        · exact False.elim (skipBlockIdx_ne_self k₀ _ hab.symm)
        · exact False.elim (skipBlockIdx_ne_self k₀ _ hab)
        · exact congrArg some (Fin.succAbove_right_injective (e0.injective hab))
      · rcases eq_or_ne l k₀ with rfl | hlk
        · exact ⟨none, rfl⟩
        · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (show e0.symm l ≠ e0.symm k₀ from
            fun h ↦ hlk (e0.symm.injective h))
          exact ⟨some m, by change e0 ((e0.symm k₀).succAbove m) = l; rw [hm, e0.apply_symm_apply]⟩
  let F : ∀ o : Option (Fin (r - 1)), Matrix κ (C (e o)) ℂ | none => U₀ | some m => W m
  let U : ∀ k : Fin r, Matrix κ (C k) ℂ := fun k ↦ (e.apply_symm_apply k) ▸ F (e.symm k)
  have hU_eq (o : Option (Fin (r - 1))) : U (e o) = F o := by
    dsimp only [U]; have hsym := e.symm_apply_apply o
    generalize e.apply_symm_apply (e o) = h; revert h; rw [hsym]; intro h; rfl
  refine ⟨U, fun k ↦ ?_, (e.sum_comp _).symm.trans ?_⟩
  · obtain ⟨o, rfl⟩ := e.surjective k
    rw [hU_eq o]; cases o with | none => exact hU₀ | some m => exact hW m
  · rw [Fintype.sum_option]
    exact congrArg₂ (· + ·) (by rw [hU_eq none]; rfl)
      (Finset.sum_congr rfl fun m _ ↦ by rw [hU_eq (some m)]; rfl)

private lemma pythagorean_rectPartition_of_fullCol {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (P : RectPartition ι κ)
    (hr : P.r = 4) (k₀ : Fin P.r) (hk₀ : P.rowSet k₀ = Finset.univ) :
    ∃ U : ∀ k : Fin P.r, Matrix κ (P.colSet k) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      A.matrixAbs ^ 2 = ∑ k : Fin P.r, U k *
        (A.submatrix (Subtype.val : P.rowSet k → ι)
          (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 * (U k)ᴴ := by
  let κ' := {j : κ // j ∉ P.colSet k₀}
  let eSplit : P.colSet k₀ ⊕ κ' ≃ κ :=
    Equiv.mk (Sum.elim Subtype.val Subtype.val)
      (fun j ↦ if hj : j ∈ P.colSet k₀ then Sum.inl ⟨j, hj⟩ else Sum.inr ⟨j, hj⟩)
      (fun x ↦ by rcases x with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [hj])
      (fun j ↦ by by_cases hj : j ∈ P.colSet k₀ <;> simp [hj])
  let M : Matrix (P.colSet k₀ ⊕ κ') (P.colSet k₀ ⊕ κ') ℂ := (Aᴴ * A).submatrix eSplit eSplit
  have hM_eq : M = fromBlocks (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inl Sum.inr)
      (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr) := by
    ext r c; rcases r <;> rcases c <;> rfl
  have hM_psd : M.PosSemidef := (posSemidef_conjTranspose_mul_self A).submatrix eSplit
  rw [hM_eq] at hM_psd
  obtain ⟨W₁, W₂, hW₁, hW₂, hsplit⟩ := hM_psd.exists_isometry_sum_fromBlocks
  let U₀ := W₁.submatrix eSplit.symm id; let U' := W₂.submatrix eSplit.symm id
  let A₀ := A.submatrix (Subtype.val : P.rowSet k₀ → ι) (Subtype.val : P.colSet k₀ → κ)
  let A' : Matrix ι κ' ℂ := A.submatrix id Subtype.val
  have hU₀ := isometry_submatrix_left eSplit.symm hW₁
  have hU' := isometry_submatrix_left eSplit.symm hW₂
  have hA_split : A.matrixAbs ^ 2 = U₀ * A₀.matrixAbs ^ 2 * U₀ᴴ + U' * A'.matrixAbs ^ 2 * U'ᴴ := by
    have hM₁₁ : M.submatrix Sum.inl Sum.inl = A₀.matrixAbs ^ 2 := by
      rw [matrixAbs_sq]; ext c₁ c₂
      simp only [M, A₀, submatrix_apply, Matrix.mul_apply, conjTranspose_apply, eSplit,
        Equiv.coe_fn_mk, Sum.elim_inl]
      rw [Finset.sum_coe_sort (P.rowSet k₀) fun i ↦ star (A i c₁.1) * A i c₂.1, hk₀]
    have hM₂₂ : M.submatrix Sum.inr Sum.inr = A'.matrixAbs ^ 2 := by
      rw [matrixAbs_sq]; ext c₁ c₂; rfl
    have hsub := congrArg (fun X ↦ X.submatrix eSplit.symm eSplit.symm) (hM_eq.trans hsplit)
    rw [hM₁₁, hM₂₂, show M.submatrix eSplit.symm eSplit.symm = Aᴴ * A by ext r c; simp [M]] at hsub
    rw [matrixAbs_sq]; refine hsub.trans ?_; ext r c
    simp only [U₀, U', submatrix_apply, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
      id_eq]
  let P' := P.eraseFullColBlock k₀ hk₀
  obtain ⟨V, hV_iso, hV_sum⟩ := pythagorean_rectPartition A' P'
    (P'.isRowCompatible_or_isColCompatible_of_r_le_three (by rw [P.eraseFullColBlock_r, hr]))
  let eCol (m : Fin (P.r - 1)) : P.colSet (RectPartition.skipBlockIdx k₀ m) ≃ P'.colSet m :=
    Equiv.mk (fun j ↦ ⟨⟨j.1, fun hjk ↦ by
        obtain ⟨i, hi⟩ := P.rowSet_nonempty (RectPartition.skipBlockIdx k₀ m)
        exact skipBlockIdx_ne_self k₀ m
          (P.eq_of_mem_of_mem ⟨hi, j.2⟩ ⟨hk₀ ▸ Finset.mem_univ i, hjk⟩)⟩,
      Finset.mem_subtype.mpr j.2⟩) (fun j ↦ ⟨j.1.1, Finset.mem_subtype.mp j.2⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  let W (m : Fin (P.r - 1)) := (U' * V m).submatrix id (eCol m)
  have hW_iso (m : Fin (P.r - 1)) : (W m)ᴴ * W m = 1 := isometry_submatrix_right (eCol m) <| by
    calc (U' * V m)ᴴ * (U' * V m) = (V m)ᴴ * (U'ᴴ * U') * V m := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU', Matrix.mul_one, hV_iso m]
  let B (k : Fin P.r) :=
    (A.submatrix (Subtype.val : P.rowSet k → ι) (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2
  obtain ⟨U, hU_iso, hU_sum⟩ := assemble_option_isometry_sum k₀ B U₀ hU₀ W hW_iso
  refine ⟨U, hU_iso, ?_⟩
  rw [hU_sum, hA_split, hV_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg (U₀ * A₀.matrixAbs ^ 2 * U₀ᴴ + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  have hBm : B (RectPartition.skipBlockIdx k₀ m) =
      ((A'.submatrix (Subtype.val : P'.rowSet m → ι)
          (Subtype.val : P'.colSet m → κ')).matrixAbs ^ 2).submatrix (eCol m) (eCol m) := by
    dsimp only [B]; rw [matrixAbs_sq, matrixAbs_sq]; ext c₁ c₂; rfl
  change U' * (V m * (A'.submatrix (Subtype.val : P'.rowSet m → ι)
      (Subtype.val : P'.colSet m → κ')).matrixAbs ^ 2 * (V m)ᴴ) * U'ᴴ =
    W m * B (RectPartition.skipBlockIdx k₀ m) * (W m)ᴴ
  rw [hBm, show W m = (U' * V m).submatrix id (eCol m) from rfl,
    submatrix_right_mul_conj (eCol m) (U' * V m)]; simp only [conjTranspose_mul, Matrix.mul_assoc]

private lemma pythagorean_rectPartition_of_fullRow {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (P : RectPartition ι κ)
    (hr : P.r = 4) (k₀ : Fin P.r) (hk₀ : P.colSet k₀ = Finset.univ) :
    ∃ U : ∀ k : Fin P.r, Matrix κ (P.colSet k) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      A.matrixAbs ^ 2 = ∑ k : Fin P.r, U k *
        (A.submatrix (Subtype.val : P.rowSet k → ι)
          (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 * (U k)ᴴ := by
  let ι' := {i : ι // i ∉ P.rowSet k₀}
  let A₀ := A.submatrix (Subtype.val : P.rowSet k₀ → ι) (Subtype.val : P.colSet k₀ → κ)
  let A' : Matrix ι' κ ℂ := A.submatrix Subtype.val id
  let eCol₀ : κ ≃ P.colSet k₀ :=
    Equiv.mk (fun j ↦ ⟨j, hk₀ ▸ Finset.mem_univ j⟩) Subtype.val (fun _ ↦ rfl) (fun _ ↦ rfl)
  let U₀ : Matrix κ (P.colSet k₀) ℂ := (1 : Matrix κ κ ℂ).submatrix id eCol₀.symm
  have hU₀ : U₀ᴴ * U₀ = 1 := isometry_submatrix_right eCol₀.symm (by simp)
  have hA_split : A.matrixAbs ^ 2 = U₀ * A₀.matrixAbs ^ 2 * U₀ᴴ + A'.matrixAbs ^ 2 := by
    have hU₀_conj : U₀ * A₀.matrixAbs ^ 2 * U₀ᴴ = (A₀.matrixAbs ^ 2).submatrix eCol₀ eCol₀ := by
      have hA₀_eq : A₀.matrixAbs ^ 2 =
          ((A₀.matrixAbs ^ 2).submatrix eCol₀ eCol₀).submatrix eCol₀.symm eCol₀.symm := by
        ext c₁ c₂; simp [eCol₀]
      conv_lhs => rw [hA₀_eq]
      rw [submatrix_right_mul_conj eCol₀.symm (1 : Matrix κ κ ℂ)]; simp
    rw [hU₀_conj, matrixAbs_sq, matrixAbs_sq, matrixAbs_sq]; ext j₁ j₂
    simp only [A₀, A', Matrix.add_apply, submatrix_apply, Matrix.mul_apply, conjTranspose_apply,
      id_eq, eCol₀, Equiv.coe_fn_mk]
    rw [Finset.sum_coe_sort (P.rowSet k₀) fun i ↦ star (A i j₁) * A i j₂,
      ← Finset.sum_add_sum_compl (P.rowSet k₀) fun i ↦ star (A i j₁) * A i j₂]
    congr 1; rw [← Finset.sum_coe_sort (P.rowSet k₀)ᶜ fun i ↦ star (A i j₁) * A i j₂]
    exact (Equiv.mk (fun i : ↥(P.rowSet k₀)ᶜ ↦ (⟨i.1, Finset.mem_compl.mp i.2⟩ : ι'))
      (fun i ↦ ⟨i.1, Finset.mem_compl.mpr i.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)).sum_comp
      fun i : ι' ↦ star (A i.1 j₁) * A i.1 j₂
  let P' := P.eraseFullRowBlock k₀ hk₀
  obtain ⟨V, hV_iso, hV_sum⟩ := pythagorean_rectPartition A' P'
    (P'.isRowCompatible_or_isColCompatible_of_r_le_three (by rw [P.eraseFullRowBlock_r, hr]))
  let V' (m : Fin (P.r - 1)) : Matrix κ (P.colSet (RectPartition.skipBlockIdx k₀ m)) ℂ := V m
  let eRow (m : Fin (P.r - 1)) : P'.rowSet m ≃ P.rowSet (RectPartition.skipBlockIdx k₀ m) :=
    Equiv.mk (fun i ↦ ⟨i.1.1, Finset.mem_subtype.mp i.2⟩)
      (fun i ↦ ⟨⟨i.1, fun hik ↦ by
        obtain ⟨j, hj⟩ := P.colSet_nonempty (RectPartition.skipBlockIdx k₀ m)
        exact skipBlockIdx_ne_self k₀ m
          (P.eq_of_mem_of_mem ⟨i.2, hj⟩ ⟨hik, hk₀ ▸ Finset.mem_univ j⟩)⟩,
        Finset.mem_subtype.mpr i.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let B (k : Fin P.r) :=
    (A.submatrix (Subtype.val : P.rowSet k → ι) (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2
  obtain ⟨U, hU_iso, hU_sum⟩ := assemble_option_isometry_sum k₀ B U₀ hU₀ V' hV_iso
  refine ⟨U, hU_iso, ?_⟩
  rw [hU_sum, hA_split, hV_sum]
  refine congrArg (U₀ * A₀.matrixAbs ^ 2 * U₀ᴴ + ·)
    (Finset.sum_congr rfl fun (m : Fin (P.r - 1)) _ ↦ ?_)
  have hBm : (A'.submatrix (Subtype.val : P'.rowSet m → ι')
        (Subtype.val : P.colSet (RectPartition.skipBlockIdx k₀ m) → κ)).matrixAbs ^ 2 =
      B (RectPartition.skipBlockIdx k₀ m) := by
    dsimp only [B]; rw [matrixAbs_sq, matrixAbs_sq]; ext c₁ c₂
    simp only [A', Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact (eRow m).sum_comp fun i ↦ star (A i.1 c₁.1) * A i.1 c₂.1
  exact congrArg (fun X : Matrix (P.colSet (RectPartition.skipBlockIdx k₀ m))
      (P.colSet (RectPartition.skipBlockIdx k₀ m)) ℂ ↦ V' m * X * (V' m)ᴴ) hBm

/-- **Four-block Pythagorean theorem for general rectangle partitions.** For any 4-block rectangle
partition `P : RectPartition ι κ` of `A : Matrix ι κ ℂ`, there exist isometries
`U k : Matrix κ (P.colSet k) ℂ` (`(U k)ᴴ * U k = 1`) with `|A|² = ∑ k, U k * |A_k|² * (U k)ᴴ`. -/
theorem pythagorean_four_blocks_rectPartition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (P : RectPartition ι κ) (hr : P.r = 4) :
    ∃ U : ∀ k : Fin P.r, Matrix κ (P.colSet k) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      A.matrixAbs ^ 2 = ∑ k : Fin P.r, U k *
        (A.submatrix (Subtype.val : P.rowSet k → ι)
          (Subtype.val : P.colSet k → κ)).matrixAbs ^ 2 * (U k)ᴴ := by
  rcases P.four_block_dichotomy hr with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩ | hcompat
  · exact pythagorean_rectPartition_of_fullCol A P hr k₀ hk₀
  · exact pythagorean_rectPartition_of_fullRow A P hr k₀ hk₀
  · exact pythagorean_rectPartition A P hcompat

private def blockRowEquiv {d d' : ℕ} (P : BlockPartition d d') (k : Fin P.r) :
    Fin (P.rowLen k) ≃ P.rowFinset k :=
  Equiv.mk (fun i ↦ ⟨P.rowEmb k i, by
    rw [P.mem_rowFinset_iff, Finset.mem_Ico, P.val_rowEmb_apply]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩⟩)
    (fun i ↦ ⟨(i.1 : ℕ) - P.rowStart k, by
      have hi := (P.mem_rowFinset_iff k i.1).mp i.2; rw [Finset.mem_Ico] at hi; omega⟩)
    (fun i ↦ by ext; dsimp only; rw [P.val_rowEmb_apply]; omega)
    (fun i ↦ Subtype.ext <| Fin.ext <| by
      have hi := (P.mem_rowFinset_iff k i.1).mp i.2; rw [Finset.mem_Ico] at hi
      change P.rowStart k + ((i.1 : ℕ) - P.rowStart k) = (i.1 : ℕ); omega)

/-- **Four-block Pythagorean theorem.** For any contiguous 4-block partition
`P : BlockPartition d d'` of `A : Matrix (Fin d) (Fin d') ℂ`, there exist isometries
`U k : Matrix (Fin d') (Fin (P.colLen k)) ℂ` (`(U k)ᴴ * U k = 1`) such that
`|A|² = ∑ k, U k * |P.block A k|² * (U k)ᴴ`. -/
theorem pythagorean_four_blocks {d d' : ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hr : P.r = 4) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      A.matrixAbs ^ 2 = ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ := by
  obtain ⟨V, hV_iso, hV_sum⟩ := pythagorean_four_blocks_rectPartition A P.toRectPartition hr
  let eC (k : Fin P.r) : Fin (P.colLen k) ≃ P.colFinset k := blockRowEquiv P.transpose k
  let V' : ∀ k : Fin P.r, Matrix (Fin d') (P.colFinset k) ℂ := fun k ↦ V k
  let U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ := fun k ↦ (V' k).submatrix id (eC k)
  refine ⟨U, fun k ↦ isometry_submatrix_right (eC k) (hV_iso k), hV_sum.trans <|
    Finset.sum_congr rfl fun k _ ↦ ?_⟩
  let B := (A.submatrix (Subtype.val : P.rowFinset k → Fin d)
    (Subtype.val : P.colFinset k → Fin d')).matrixAbs ^ 2
  change V' k * B * (V' k)ᴴ = U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ
  have hgram : (P.block A k).matrixAbs ^ 2 = B.submatrix (eC k) (eC k) := by
    dsimp only [B]; rw [matrixAbs_sq, matrixAbs_sq]; ext c₁ c₂
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
    exact (blockRowEquiv P k).sum_comp fun r ↦ star (A r.1 (eC k c₁).1) * A r.1 (eC k c₂).1
  rw [hgram]; exact (submatrix_right_mul_conj (eC k) (V' k) B).symm

end FourBlockPythagorean

/-! ### 2. Operator Power Inequalities and Modulus Bounds -/

section PowerInequalities

private lemma matrixAbs_sq_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) : (B.matrixAbs ^ 2).PosSemidef :=
  matrixAbs_sq B ▸ posSemidef_conjTranspose_mul_self B

private lemma matrixAbs_sq_rpow_half {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) {p : ℝ} (hp : 0 ≤ p) : (B.matrixAbs ^ 2) ^ (p / 2) = B.matrixAbs ^ p := by
  rw [show B.matrixAbs ^ 2 = B.matrixAbs ^ (2 : ℝ) by rw [matrixAbs_sq, matrixAbs_rpow_two],
    CFC.rpow_rpow_of_exponent_nonneg _ 2 (p / 2) zero_le_two (by linarith)
      (posSemidef_matrixAbs B).nonneg, mul_div_cancel₀ p two_ne_zero]

private lemma pythagorean_avg_rpow_sides {d d' : ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hr : 0 < P.r)
    {U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ} (hU : ∀ k, (U k)ᴴ * U k = 1)
    (Λ : unitaryGroup (Fin d') ℂ) {p : ℝ} (hp0 : 0 < p) :
    (∀ k, ((Λ : Matrix (Fin d') (Fin d') ℂ) * U k)ᴴ *
        ((Λ : Matrix (Fin d') (Fin d') ℂ) * U k) = 1) ∧
      (P.r : ℝ) • (((1 / (P.r : ℝ)) • (A.matrixAbs ^ 2)) ^ (p / 2)) =
        ((P.r : ℝ) ^ (1 - p / 2)) • (A.matrixAbs ^ p) ∧
      (P.r : ℝ) • ((Λ : Matrix (Fin d') (Fin d') ℂ) * ((1 / (P.r : ℝ)) •
            ∑ k : Fin P.r, (U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ) ^ (p / 2)) *
          (Λ : Matrix (Fin d') (Fin d') ℂ)ᴴ) =
        ∑ k : Fin P.r, ((Λ : Matrix (Fin d') (Fin d') ℂ) * U k) * (P.block A k).matrixAbs ^ p *
          ((Λ : Matrix (Fin d') (Fin d') ℂ) * U k)ᴴ := by
  have hr_pos : (0 : ℝ) < P.r := Nat.cast_pos.mpr hr
  have hM := matrixAbs_sq_posSemidef A; have hc : (0 : ℝ) ≤ 1 / P.r := (one_div_pos.mpr hr_pos).le
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · calc ((Λ : Matrix (Fin d') (Fin d') ℂ) * U k)ᴴ * ((Λ : Matrix (Fin d') (Fin d') ℂ) * U k)
        = (U k)ᴴ * ((Λ : Matrix (Fin d') (Fin d') ℂ)ᴴ * (Λ : Matrix (Fin d') (Fin d') ℂ)) * U k :=
          by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp Λ.2, Matrix.mul_one, hU k]
  · have hsmul : ((1 / (P.r : ℝ)) • (A.matrixAbs ^ 2)) ^ (p / 2) =
        ((1 / (P.r : ℝ)) ^ (p / 2)) • ((A.matrixAbs ^ 2) ^ (p / 2)) := by
      have hcm : (1 / (P.r : ℝ)) • (A.matrixAbs ^ 2) =
          cfc (fun t : ℝ ↦ (1 / (P.r : ℝ)) * t) (A.matrixAbs ^ 2) := by
        rw [cfc_const_mul (1 / (P.r : ℝ)) (fun t : ℝ ↦ t) (A.matrixAbs ^ 2)
          continuous_id.continuousOn, cfc_id' ℝ (A.matrixAbs ^ 2) hM.isHermitian.isSelfAdjoint]
      rw [CFC.rpow_eq_cfc_real (hM.smul hc).nonneg, CFC.rpow_eq_cfc_real hM.nonneg, hcm,
        ← cfc_comp (fun t : ℝ ↦ t ^ (p / 2)) (fun t : ℝ ↦ (1 / (P.r : ℝ)) * t) (A.matrixAbs ^ 2)
          hM.isHermitian.isSelfAdjoint (Real.continuous_rpow_const (half_pos hp0).le).continuousOn
          (continuous_const_mul _).continuousOn,
        ← cfc_const_mul ((1 / (P.r : ℝ)) ^ (p / 2)) (fun t : ℝ ↦ t ^ (p / 2)) (A.matrixAbs ^ 2)
          (Real.continuous_rpow_const (half_pos hp0).le).continuousOn]
      exact cfc_congr fun x hx ↦ Real.mul_rpow hc (spectrum_nonneg_of_nonneg hM.nonneg hx)
    rw [hsmul, matrixAbs_sq_rpow_half A hp0.le, smul_smul]; congr 1
    rw [one_div, Real.inv_rpow hr_pos.le, Real.rpow_sub hr_pos, Real.rpow_one, ← div_eq_mul_inv]
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_one_div_cancel hr_pos.ne', one_smul,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(matrixAbs_sq_posSemidef (P.block A k)).rpow_isometry_conj (hU k) (half_pos hp0),
      matrixAbs_sq_rpow_half _ hp0.le]; simp only [conjTranspose_mul, Matrix.mul_assoc]

variable {d d' : ℕ}

/-- **General `r`-block power inequality (`p ≥ 2`).** If `0 < P.r` and `A` admits a Pythagorean
decomposition `|A|² = ∑ k, U k * |P.block A k|² * (U k)ᴴ`, then for `2 ≤ p` there exist isometries
`V k` with `P.r ^ (1 - p / 2) • |A| ^ p ≤ ∑ k, V k * |P.block A k| ^ p * (V k)ᴴ`. -/
theorem rpow_pythagorean_ge (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hr : 0 < P.r) {U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ}
    (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hpyth : A.matrixAbs ^ 2 = ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (V k)ᴴ * V k = 1) ∧
      ((P.r : ℝ) ^ (1 - p / 2)) • (A.matrixAbs ^ p) ≤
        ∑ k : Fin P.r, V k * (P.block A k).matrixAbs ^ p * (V k)ᴴ := by
  have hX (k : Fin P.r) := (matrixAbs_sq_posSemidef (P.block A k)).mul_mul_conjTranspose_same (U k)
  obtain ⟨Λ, hΛ⟩ := PosSemidef.exists_mem_unitaryGroup_avg_rpow_le hr hX (q := p / 2) (by linarith)
  rw [← hpyth] at hΛ
  have ⟨hiso, hl, hr'⟩ := pythagorean_avg_rpow_sides A P hr hU Λ (by linarith : 0 < p)
  refine ⟨fun k ↦ (Λ : Matrix (Fin d') (Fin d') ℂ) * U k, hiso, ?_⟩
  rw [← hl, ← hr', Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hΛ).smul (Nat.cast_nonneg P.r)

/-- **General `r`-block power inequality (`0 < p ≤ 2`).** If `0 < P.r` and `A` admits a Pythagorean
decomposition `|A|² = ∑ k, U k * |P.block A k|² * (U k)ᴴ`, then for `0 < p ≤ 2` there exist
isometries `V k` with `∑ k, V k * |P.block A k| ^ p * (V k)ᴴ ≤ P.r ^ (1 - p / 2) • |A| ^ p`. -/
theorem rpow_pythagorean_le (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hr : 0 < P.r) {U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ}
    (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hpyth : A.matrixAbs ^ 2 = ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (V k)ᴴ * V k = 1) ∧
      ∑ k : Fin P.r, V k * (P.block A k).matrixAbs ^ p * (V k)ᴴ ≤
        ((P.r : ℝ) ^ (1 - p / 2)) • (A.matrixAbs ^ p) := by
  have hX (k : Fin P.r) := (matrixAbs_sq_posSemidef (P.block A k)).mul_mul_conjTranspose_same (U k)
  obtain ⟨Λ, hΛ⟩ := PosSemidef.exists_mem_unitaryGroup_le_avg_rpow hr hX
    (q := p / 2) (half_pos hp0) (by linarith)
  rw [← hpyth] at hΛ
  have ⟨hiso, hl, hr'⟩ := pythagorean_avg_rpow_sides A P hr hU Λ hp0
  refine ⟨fun k ↦ (Λ : Matrix (Fin d') (Fin d') ℂ) * U k, hiso, ?_⟩
  rw [← hl, ← hr', Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hΛ).smul (Nat.cast_nonneg P.r)

private lemma four_rpow_one_sub_half (p : ℝ) : ((4 : ℕ) : ℝ) ^ (1 - p / 2) = (2 : ℝ) ^ (2 - p) := by
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- **Four-block power inequality (`p > 2`).** For any contiguous 4-block partition `P` of `A` and
`2 < p`, there exist isometries `U k` with `2 ^ (2 - p) • |A| ^ p ≤ ∑ k, U k * |A_k| ^ p * U kᴴ`. -/
theorem rpow_four_blocks_ge (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hr : P.r = 4) {p : ℝ} (hp : 2 < p) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      ((2 : ℝ) ^ (2 - p)) • (A.matrixAbs ^ p) ≤
        ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ p * (U k)ᴴ := by
  obtain ⟨W, hW, hpyth⟩ := pythagorean_four_blocks A P hr
  obtain ⟨V, hV, hle⟩ := rpow_pythagorean_ge A P (by omega) hW hpyth hp.le
  exact ⟨V, hV, by rwa [show (P.r : ℝ) ^ (1 - p / 2) = (2 : ℝ) ^ (2 - p) by
    rw [hr, four_rpow_one_sub_half]] at hle⟩

/-- **Four-block power inequality (`0 < p < 2`).** For any contiguous 4-block partition `P` of `A`
and `0 < p < 2`, there exist isometries `U k` with
`∑ k, U k * |P.block A k| ^ p * (U k)ᴴ ≤ 2 ^ (2 - p) • |A| ^ p`. -/
theorem rpow_four_blocks_le (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hr : P.r = 4) {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ p * (U k)ᴴ ≤
        ((2 : ℝ) ^ (2 - p)) • (A.matrixAbs ^ p) := by
  obtain ⟨W, hW, hpyth⟩ := pythagorean_four_blocks A P hr
  obtain ⟨V, hV, hle⟩ := rpow_pythagorean_le A P (by omega) hW hpyth hp0 hp2.le
  exact ⟨V, hV, by rwa [show (P.r : ℝ) ^ (1 - p / 2) = (2 : ℝ) ^ (2 - p) by
    rw [hr, four_rpow_one_sub_half]] at hle⟩

private lemma matrixAbs_le_sqrt_r_smul_of_pythagorean (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hr : 0 < P.r)
    {U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ} (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hpyth : A.matrixAbs ^ 2 = ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (V k)ᴴ * V k = 1) ∧
      ∑ k : Fin P.r, V k * (P.block A k).matrixAbs * (V k)ᴴ ≤
        Real.sqrt (P.r : ℝ) • A.matrixAbs := by
  obtain ⟨V, hV, hle⟩ := rpow_pythagorean_le A P hr hU hpyth zero_lt_one one_le_two
  have h1 (k : Fin P.r) : (P.block A k).matrixAbs ^ (1 : ℝ) = (P.block A k).matrixAbs :=
    CFC.rpow_one _ (posSemidef_matrixAbs _).nonneg
  simp_rw [h1] at hle
  rw [CFC.rpow_one _ (posSemidef_matrixAbs A).nonneg, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at hle
  exact ⟨V, hV, hle⟩

/-- **Four-block reverse-triangle-type modulus inequality.** For any contiguous 4-block partition
`P` of `A`, there exist isometries `U k` with `∑ k, U k * |P.block A k| * (U k)ᴴ ≤ 2 • |A|`. -/
theorem matrixAbs_four_blocks_le_two_smul (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hr : P.r = 4) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      ∑ k : Fin P.r, U k * (P.block A k).matrixAbs * (U k)ᴴ ≤ (2 : ℝ) • A.matrixAbs := by
  obtain ⟨W, hW, hpyth⟩ := pythagorean_four_blocks A P hr
  obtain ⟨U, hU, hle⟩ := matrixAbs_le_sqrt_r_smul_of_pythagorean A P (by omega) hW hpyth
  rw [show Real.sqrt (P.r : ℝ) = 2 by
    rw [hr, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hle
  exact ⟨U, hU, hle⟩

/-- **Three-block modulus inequality.** For any contiguous 3-block partition `P` of `A`, there
exist isometries `U k` with `∑ k, U k * |P.block A k| * (U k)ᴴ ≤ √3 • |A|`. -/
theorem matrixAbs_three_blocks_le_sqrt_three_smul (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hr : P.r = 3) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      ∑ k : Fin P.r, U k * (P.block A k).matrixAbs * (U k)ᴴ ≤ Real.sqrt 3 • A.matrixAbs := by
  obtain ⟨U, hU, hpyth⟩ := pythagorean_three_blocks A P hr
  obtain ⟨V, hV, hle⟩ := matrixAbs_le_sqrt_r_smul_of_pythagorean A P (by omega) hU hpyth
  exact ⟨V, hV, by rwa [show Real.sqrt (P.r : ℝ) = Real.sqrt 3 by rw [hr]; norm_num] at hle⟩

/-- **Two-block modulus inequality.** For any contiguous 2-block partition `P` of `A`, there exist
isometries `U k` with `∑ k, U k * |P.block A k| * (U k)ᴴ ≤ √2 • |A|`. -/
theorem matrixAbs_two_blocks_le_sqrt_two_smul (A : Matrix (Fin d) (Fin d') ℂ)
    (P : BlockPartition d d') (hr : P.r = 2) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      ∑ k : Fin P.r, U k * (P.block A k).matrixAbs * (U k)ᴴ ≤ Real.sqrt 2 • A.matrixAbs := by
  obtain ⟨U, hU, hpyth⟩ :=
    pythagorean_blockPartition A P (P.isRowCompatible_or_isColCompatible_of_r_le_three (by omega))
  obtain ⟨V, hV, hle⟩ := matrixAbs_le_sqrt_r_smul_of_pythagorean A P (by omega) hU hpyth
  exact ⟨V, hV, by rwa [show Real.sqrt (P.r : ℝ) = Real.sqrt 2 by rw [hr]; norm_num] at hle⟩

end PowerInequalities

/-! ### 3. Sharpness Witnesses and Non-Vacuity on `fiveByFiveFourBlocks` -/

section SharpnessAndWitnesses

private lemma re_trace_le_of_le {n : Type*} [Fintype n] {M₁ M₂ : Matrix n n ℂ} (h : M₁ ≤ M₂) :
    M₁.trace.re ≤ M₂.trace.re := by
  have h0 := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rwa [trace_sub, Complex.sub_re, sub_nonneg] at h0

private lemma allOnes_posSemidef (n : ℕ) : (Matrix.of fun (_ _ : Fin n) ↦ (1 : ℂ)).PosSemidef :=
  (show (Matrix.of fun (_ _ : Fin n) ↦ (1 : ℂ)) =
      (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℂ))ᴴ *
        Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℂ) by ext i j; simp [Matrix.mul_apply]) ▸
    posSemidef_conjTranspose_mul_self _

private lemma singleRows_allOnes_sharpness (n : ℕ) (hn : 0 < n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℂ) (P : BlockPartition n n), A.PosSemidef ∧ P.r = n ∧
      ∀ (c : ℝ) (U : ∀ k : Fin P.r, Matrix (Fin n) (Fin (P.colLen k)) ℂ),
        (∀ k, (U k)ᴴ * U k = 1) →
        ∑ k : Fin P.r, U k * (P.block A k).matrixAbs * (U k)ᴴ ≤ c • A.matrixAbs →
        Real.sqrt (n : ℝ) ≤ c := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  let v : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  have hA_psd : A.PosSemidef := allOnes_posSemidef n
  refine ⟨A, BlockPartition.singleRows hn, hA_psd, rfl, fun c U hU hle ↦ ?_⟩
  have htr_le := re_trace_le_of_le hle; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA_tr : A.trace = (n : ℂ) := by rw [trace]; simp [A]
  have hAA : A * A = (n : ℝ) • A := by ext i j; simp [A, Matrix.mul_apply, Complex.real_smul]
  have hv_abs : v.matrixAbs = ((1 / Real.sqrt (n : ℝ)) : ℝ) • A := by
    rw [matrixAbs_def]; refine CFC.sqrt_unique ?_ (hA_psd.smul (by positivity)).nonneg
    have hsq : (((1 / Real.sqrt (n : ℝ)) : ℝ) • A) * (((1 / Real.sqrt (n : ℝ)) : ℝ) • A) = A := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAA, smul_smul,
        show (1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) * (n : ℝ) = 1 by
          field_simp [Real.sqrt_ne_zero'.mpr hn_pos]; exact (Real.sq_sqrt hn_pos.le).symm, one_smul]
    refine hsq.trans ?_; ext i j; simp [A, v, Matrix.mul_apply]
  have htr_lhs : (∑ k : Fin (BlockPartition.singleRows (d := n) hn).r,
      U k * ((BlockPartition.singleRows hn).block A k).matrixAbs * (U k)ᴴ).trace.re =
      (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [trace_sum, Complex.re_sum]
    have hterm (k : Fin (BlockPartition.singleRows (d := n) hn).r) :
        (U k * ((BlockPartition.singleRows hn).block A k).matrixAbs * (U k)ᴴ).trace.re =
          Real.sqrt (n : ℝ) := by
      rw [Matrix.trace_mul_cycle, hU k, Matrix.one_mul]
      change (v.matrixAbs).trace.re = Real.sqrt (n : ℝ)
      rw [hv_abs, trace_smul, hA_tr, Complex.real_smul]; simp [div_mul_cancel₀ _ hn_pos.ne']
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, BlockPartition.singleRows_r,
      nsmul_eq_mul]
  have htr_rhs : (c • A.matrixAbs).trace.re = c * (n : ℝ) := by
    rw [hA_psd.matrixAbs_eq, trace_smul, hA_tr, Complex.real_smul]; simp
  rw [htr_lhs, htr_rhs] at htr_le; nlinarith

/-- **Sharpness of `2` for four-block partitions.** On the `2 × 2` PSD all-ones matrix partitioned
into four `1 × 1` blocks, `∑ k, U k * |P.block A k| * (U k)ᴴ ≤ c • |A|` implies `2 ≤ c`. -/
theorem matrixAbs_four_blocks_sharpness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (P : BlockPartition 2 2), A.PosSemidef ∧ P.r = 4 ∧
      ∀ (c : ℝ) (U : ∀ k : Fin P.r, Matrix (Fin 2) (Fin (P.colLen k)) ℂ),
        (∀ k, (U k)ᴴ * U k = 1) →
        ∑ k : Fin P.r, U k * (P.block A k).matrixAbs * (U k)ᴴ ≤ c • A.matrixAbs → 2 ≤ c := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  refine ⟨A, BlockPartition.grid (m := 2) (n := 1) Nat.one_pos, allOnes_posSemidef 2, rfl,
    fun c U hU hle ↦ ?_⟩
  have htr_le := re_trace_le_of_le hle
  have htr_lhs : (∑ k : Fin (BlockPartition.grid (m := 2) (n := 1) Nat.one_pos).r,
      U k * ((BlockPartition.grid (m := 2) (n := 1) Nat.one_pos).block A k).matrixAbs *
        (U k)ᴴ).trace.re = 4 := by
    rw [trace_sum, Complex.re_sum]
    have hterm (k : Fin (BlockPartition.grid (m := 2) (n := 1) Nat.one_pos).r) :
        (U k * ((BlockPartition.grid (m := 2) (n := 1) Nat.one_pos).block A k).matrixAbs *
          (U k)ᴴ).trace.re = 1 := by
      rw [Matrix.trace_mul_cycle, hU k, Matrix.one_mul]
      let B : Matrix (Fin 1) (Fin 1) ℂ :=
        (BlockPartition.grid (m := 2) (n := 1) Nat.one_pos).block A k
      change (B.matrixAbs).trace.re = 1
      rw [show B = 1 by ext i j; fin_cases i; fin_cases j; rfl, matrixAbs_one, trace_one]; simp
    simp_rw [hterm]; norm_num [BlockPartition.grid_r]
  have htr_rhs : (c • A.matrixAbs).trace.re = c * 2 := by
    rw [(allOnes_posSemidef 2).matrixAbs_eq, trace_smul,
      show A.trace = (2 : ℂ) by rw [trace]; simp [A], Complex.real_smul]; simp
  rw [htr_lhs, htr_rhs] at htr_le; linarith

/-- **Sharpness of `√3` for three-block partitions.** On the `3 × 3` PSD rank-one all-ones matrix
partitioned into its three rows, `∑ k, U k * |P.block A k| * (U k)ᴴ ≤ c • |A|` implies `√3 ≤ c`. -/
theorem matrixAbs_three_blocks_sharpness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (P : BlockPartition 3 3), A.PosSemidef ∧ P.r = 3 ∧
      ∀ (c : ℝ) (U : ∀ k : Fin P.r, Matrix (Fin 3) (Fin (P.colLen k)) ℂ),
        (∀ k, (U k)ᴴ * U k = 1) →
        ∑ k : Fin P.r, U k * (P.block A k).matrixAbs * (U k)ᴴ ≤ c • A.matrixAbs →
        Real.sqrt 3 ≤ c := by
  simpa only [Nat.cast_ofNat] using singleRows_allOnes_sharpness 3 (by decide)

/-- **Sharpness of `√2` for two-block partitions.** On the `2 × 2` PSD rank-one all-ones matrix
partitioned into its two rows, `∑ k, U k * |P.block A k| * (U k)ᴴ ≤ c • |A|` implies `√2 ≤ c`. -/
theorem matrixAbs_two_blocks_sharpness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (P : BlockPartition 2 2), A.PosSemidef ∧ P.r = 2 ∧
      ∀ (c : ℝ) (U : ∀ k : Fin P.r, Matrix (Fin 2) (Fin (P.colLen k)) ℂ),
        (∀ k, (U k)ᴴ * U k = 1) →
        ∑ k : Fin P.r, U k * (P.block A k).matrixAbs * (U k)ᴴ ≤ c • A.matrixAbs →
        Real.sqrt 2 ≤ c := by
  simpa only [Nat.cast_ofNat] using singleRows_allOnes_sharpness 2 (by decide)

/-- **Non-vacuity witness on `fiveByFiveFourBlocks`.** The `5 × 5` four-block partition is neither
row- nor column-compatible, yet every `5 × 5` complex matrix satisfies both the four-block
Pythagorean identity and the modulus bound with constant `2`. -/
theorem fiveByFiveFourBlocks_pythagorean_and_matrixAbs_le (A : Matrix (Fin 5) (Fin 5) ℂ) :
    ¬ BlockPartition.fiveByFiveFourBlocks.IsRowCompatible ∧
      ¬ BlockPartition.fiveByFiveFourBlocks.IsColCompatible ∧
      (∃ U : ∀ k : Fin BlockPartition.fiveByFiveFourBlocks.r,
          Matrix (Fin 5) (Fin (BlockPartition.fiveByFiveFourBlocks.colLen k)) ℂ,
        (∀ k, (U k)ᴴ * U k = 1) ∧ A.matrixAbs ^ 2 = ∑ k : Fin BlockPartition.fiveByFiveFourBlocks.r,
            U k * (BlockPartition.fiveByFiveFourBlocks.block A k).matrixAbs ^ 2 * (U k)ᴴ) ∧
      (∃ V : ∀ k : Fin BlockPartition.fiveByFiveFourBlocks.r,
          Matrix (Fin 5) (Fin (BlockPartition.fiveByFiveFourBlocks.colLen k)) ℂ,
        (∀ k, (V k)ᴴ * V k = 1) ∧ ∑ k : Fin BlockPartition.fiveByFiveFourBlocks.r,
            V k * (BlockPartition.fiveByFiveFourBlocks.block A k).matrixAbs * (V k)ᴴ ≤
              (2 : ℝ) • A.matrixAbs) :=
  ⟨BlockPartition.not_isRowCompatible_fiveByFiveFourBlocks,
    BlockPartition.not_isColCompatible_fiveByFiveFourBlocks,
    pythagorean_four_blocks A _ BlockPartition.fiveByFiveFourBlocks_r,
    matrixAbs_four_blocks_le_two_smul A _ BlockPartition.fiveByFiveFourBlocks_r⟩

end SharpnessAndWitnesses

end Papers.arxiv_2011_13261
