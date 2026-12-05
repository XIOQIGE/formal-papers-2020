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
public import Papers.arxiv_2012_02213.IteratedOpt

import Papers.arxiv_2012_02213.ElliptopeFixedPoints

/-!
# Attractive Fixed Points and Closest-Vertex Relaxation in the Elliptope

This module formalizes the Frobenius closest-vertex rounding relation, the norm-increasing curve
construction from non-vertex fixed points, the exact characterization of attractive fixed points
of iterated linear optimization on `Matrix.SymmFrobenius.elliptope n`, and off-diagonal
sign-pattern single-step stability:

1. **Closest-vertex Frobenius identity and SDP rounding relaxation**:
   expanding `‖X - Y‖ ^ 2 = ⟪X, X⟫_ℝ + ⟪Y, Y⟫_ℝ - 2 * ⟪X, Y⟫_ℝ` and specializing to geometric
   vertices `Y` (`⟪Y, Y⟫_ℝ = (n : ℝ) ^ 2`) reduces closest-vertex rounding from `X` to maximizing
   `Z ↦ ⟪X, Z⟫_ℝ`; hence any geometric vertex `Y ∈ Optimization.linOptSet (elliptope n) X` is a
   closest vertex of `elliptope n` to `X` (strictly closest when `linOptSet (elliptope n) X = {Y}`).
2. **Norm-increasing curve from non-vertex fixed points**:
   for any fixed point `X` of iterated linear optimization on `elliptope n` that is not a geometric
   vertex, choosing an off-diagonal non-`±1` entry `X_{i,j}` with minimal row sum of squares and
   rotating the `i`-th unit Gram vector toward `±v_j` produces a continuous curve
   `Xhat : ℝ → Matrix.SymmFrobenius (Fin n)` inside `elliptope n` with `Xhat 0 = X` whose squared
   Frobenius norm `⟪Xhat α, Xhat α⟫_ℝ` strictly increases on `Set.Icc (0 : ℝ) 1` and strictly
   exceeds `⟪X, X⟫_ℝ` for `α ∈ Set.Ioc (0 : ℝ) 1`.
3. **Characterization of attractive fixed points and sign-pattern stability**:
   `Papers.arxiv_2012_02213.IsAttractiveLinOptFixedPt (elliptope n) X` is equivalent to
   `Optimization.IsConvexVertex (elliptope n) X`, together with single-step convergence to a
   geometric vertex `X` from any initial point in `Metric.ball X 1` or any initial point strictly
   sharing the off-diagonal sign pattern of `X`.
4. **Joint `Fin 3` benchmark witnesses**:
   connecting convergence, algebraic fixed-point equations, norm-increasing perturbations, and
   attractiveness on `elliptope 3` via `Matrix.SymmFrobenius.signedRankOneFinThree` and
   `Matrix.SymmFrobenius.equicorrFinThree`.

## Main declarations

* `Papers.arxiv_2012_02213.norm_sub_sq_eq_inner`,
  `Papers.arxiv_2012_02213.norm_sub_sq_of_isConvexVertex_elliptope`,
  `Papers.arxiv_2012_02213.norm_sub_le_iff_inner_le_of_isConvexVertex_elliptope`,
  `Papers.arxiv_2012_02213.norm_sub_lt_iff_inner_lt_of_isConvexVertex_elliptope`,
  `Papers.arxiv_2012_02213.closest_isConvexVertex_of_mem_linOptSet_elliptope`,
  `Papers.arxiv_2012_02213.strict_closest_isConvexVertex_of_linOptSet_eq_singleton`.
* `Papers.arxiv_2012_02213.exists_norm_increasing_curve_of_not_isConvexVertex`.
* `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_elliptope_iff_isConvexVertex`,
  `Papers.arxiv_2012_02213.eq_of_isLinOptIterSeq_elliptope_of_mem_ball`,
  `Papers.arxiv_2012_02213.eq_of_isLinOptIterSeq_elliptope_of_offDiag_mul_pos`.
* `Papers.arxiv_2012_02213.signedRankOneFinThree_attractive_benchmark`,
  `Papers.arxiv_2012_02213.equicorrFinThree_nonattractive_regularExtremePt_benchmark`,
  `Papers.arxiv_2012_02213.equicorrFinThree_increase_and_iterated_linOpt_converges`.

## Source correspondence

Corresponds to `iteration.tex` (`arXiv:2012.02213v1`),
Subsection 4.3 (, lines 813–936):
* Closest-vertex identity and relaxation (lines 835–847):
  `Papers.arxiv_2012_02213.norm_sub_sq_eq_inner`,
  `Papers.arxiv_2012_02213.norm_sub_sq_of_isConvexVertex_elliptope`,
  `Papers.arxiv_2012_02213.norm_sub_le_iff_inner_le_of_isConvexVertex_elliptope`,
  `Papers.arxiv_2012_02213.norm_sub_lt_iff_inner_lt_of_isConvexVertex_elliptope`,
  `Papers.arxiv_2012_02213.closest_isConvexVertex_of_mem_linOptSet_elliptope`,
  `Papers.arxiv_2012_02213.strict_closest_isConvexVertex_of_linOptSet_eq_singleton`.
*  (lines 852–905):
  `Papers.arxiv_2012_02213.exists_norm_increasing_curve_of_not_isConvexVertex`.
*  and sign-pattern stability (lines 907–928):
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_elliptope_iff_isConvexVertex`,
  `Papers.arxiv_2012_02213.eq_of_isLinOptIterSeq_elliptope_of_mem_ball`,
  `Papers.arxiv_2012_02213.eq_of_isLinOptIterSeq_elliptope_of_offDiag_mul_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_02213

open Optimization Matrix.SymmFrobenius
open scoped Matrix

/-! ### 1. Closest-vertex Frobenius identity and SDP rounding relaxation -/

section ClosestVertex

/-- Frobenius norm-squared expansion `‖X - Y‖ ^ 2 = ⟪X, X⟫_ℝ + ⟪Y, Y⟫_ℝ - 2 * ⟪X, Y⟫_ℝ` on
`Matrix.SymmFrobenius (Fin n)`. -/
theorem norm_sub_sq_eq_inner {n : ℕ} (X Y : Matrix.SymmFrobenius (Fin n)) :
    ‖X - Y‖ ^ 2 = ⟪X, X⟫_ℝ + ⟪Y, Y⟫_ℝ - 2 * ⟪X, Y⟫_ℝ := by
  rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Frobenius squared-distance formula to a geometric vertex `Y` of `elliptope n`:
`‖X - Y‖ ^ 2 = ⟪X, X⟫_ℝ + (n : ℝ) ^ 2 - 2 * ⟪X, Y⟫_ℝ`. -/
theorem norm_sub_sq_of_isConvexVertex_elliptope {n : ℕ} (X : Matrix.SymmFrobenius (Fin n))
    {Y : Matrix.SymmFrobenius (Fin n)} (hY : Optimization.IsConvexVertex (elliptope n) Y) :
    ‖X - Y‖ ^ 2 = ⟪X, X⟫_ℝ + (n : ℝ) ^ 2 - 2 * ⟪X, Y⟫_ℝ := by
  rw [norm_sub_sq_eq_inner, inner_self_of_isConvexVertex_elliptope hY]

/-- Distance comparison to two geometric vertices `Y, Z` of `elliptope n`: `‖X - Y‖ ≤ ‖X - Z‖`
holds if and only if `⟪X, Z⟫_ℝ ≤ ⟪X, Y⟫_ℝ`. -/
theorem norm_sub_le_iff_inner_le_of_isConvexVertex_elliptope {n : ℕ}
    (X : Matrix.SymmFrobenius (Fin n)) {Y Z : Matrix.SymmFrobenius (Fin n)}
    (hY : Optimization.IsConvexVertex (elliptope n) Y)
    (hZ : Optimization.IsConvexVertex (elliptope n) Z) :
    ‖X - Y‖ ≤ ‖X - Z‖ ↔ ⟪X, Z⟫_ℝ ≤ ⟪X, Y⟫_ℝ := by
  have hsq : ‖X - Y‖ ≤ ‖X - Z‖ ↔ ‖X - Y‖ ^ 2 ≤ ‖X - Z‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hsq, norm_sub_sq_of_isConvexVertex_elliptope X hY,
    norm_sub_sq_of_isConvexVertex_elliptope X hZ]
  constructor <;> intro h <;> linarith

/-- Strict distance comparison to two geometric vertices `Y, Z` of `elliptope n`:
`‖X - Y‖ < ‖X - Z‖` holds if and only if `⟪X, Z⟫_ℝ < ⟪X, Y⟫_ℝ`. -/
theorem norm_sub_lt_iff_inner_lt_of_isConvexVertex_elliptope {n : ℕ}
    (X : Matrix.SymmFrobenius (Fin n)) {Y Z : Matrix.SymmFrobenius (Fin n)}
    (hY : Optimization.IsConvexVertex (elliptope n) Y)
    (hZ : Optimization.IsConvexVertex (elliptope n) Z) :
    ‖X - Y‖ < ‖X - Z‖ ↔ ⟪X, Z⟫_ℝ < ⟪X, Y⟫_ℝ := by
  have hsq : ‖X - Y‖ < ‖X - Z‖ ↔ ‖X - Y‖ ^ 2 < ‖X - Z‖ ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hsq, norm_sub_sq_of_isConvexVertex_elliptope X hY,
    norm_sub_sq_of_isConvexVertex_elliptope X hZ]
  constructor <;> intro h <;> linarith

/-- **Closest-vertex rounding via SDP relaxation**: if `Y ∈ Optimization.linOptSet (elliptope n) X`
is a geometric vertex of `elliptope n`, then `Y` minimizes Frobenius distance to `X` among all
geometric vertices of `elliptope n`. -/
theorem closest_isConvexVertex_of_mem_linOptSet_elliptope {n : ℕ}
    {X Y Z : Matrix.SymmFrobenius (Fin n)}
    (hY_opt : Y ∈ Optimization.linOptSet (elliptope n) X)
    (hY_vert : Optimization.IsConvexVertex (elliptope n) Y)
    (hZ_vert : Optimization.IsConvexVertex (elliptope n) Z) :
    ‖X - Y‖ ≤ ‖X - Z‖ := by
  rw [norm_sub_le_iff_inner_le_of_isConvexVertex_elliptope X hY_vert hZ_vert]
  exact (Optimization.mem_linOptSet_iff.mp hY_opt).2 Z hZ_vert.mem

/-- If `Optimization.linOptSet (elliptope n) X = {Y}` and `Y` is a geometric vertex of
`elliptope n`, then `Y` is strictly closer to `X` than every distinct geometric vertex `Z ≠ Y`. -/
theorem strict_closest_isConvexVertex_of_linOptSet_eq_singleton {n : ℕ}
    {X Y Z : Matrix.SymmFrobenius (Fin n)}
    (huniq : Optimization.linOptSet (elliptope n) X = {Y})
    (hY_vert : Optimization.IsConvexVertex (elliptope n) Y)
    (hZ_vert : Optimization.IsConvexVertex (elliptope n) Z) (hZY : Z ≠ Y) :
    ‖X - Y‖ < ‖X - Z‖ := by
  rw [norm_sub_lt_iff_inner_lt_of_isConvexVertex_elliptope X hY_vert hZ_vert]
  have hY_opt : Y ∈ Optimization.linOptSet (elliptope n) X := by
    rw [huniq]
    exact Set.mem_singleton Y
  have hle : ⟪X, Z⟫_ℝ ≤ ⟪X, Y⟫_ℝ :=
    (Optimization.mem_linOptSet_iff.mp hY_opt).2 Z hZ_vert.mem
  refine lt_of_le_of_ne hle fun heq ↦ hZY ?_
  have hZ_opt : Z ∈ Optimization.linOptSet (elliptope n) X := by
    rw [Optimization.mem_linOptSet_iff]
    refine ⟨hZ_vert.mem, fun W hW ↦ ?_⟩
    rw [heq]
    exact (Optimization.mem_linOptSet_iff.mp hY_opt).2 W hW
  rw [huniq, Set.mem_singleton_iff] at hZ_opt
  exact hZ_opt

end ClosestVertex

/-! ### 2. Norm-increasing curve from non-vertex fixed points -/

section NormIncreasingCurve

private lemma exists_offDiag_abs_lt_one_and_rowSumSq_le {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ elliptope n)
    (hnv : ¬ Optimization.IsConvexVertex (elliptope n) X) :
    ∃ i j : Fin n, i ≠ j ∧ |X.toMatrix i j| < 1 ∧
      (∑ l : Fin n, X.toMatrix i l ^ 2) ≤ ∑ l : Fin n, X.toMatrix j l ^ 2 := by
  have hex : ∃ i₀ j₀ : Fin n, X.toMatrix i₀ j₀ ≠ 1 ∧ X.toMatrix i₀ j₀ ≠ -1 := by
    by_contra hnot
    push Not at hnot
    apply hnv
    rw [isConvexVertex_elliptope_iff_forall_entry_eq_one_or_neg_one]
    refine ⟨hX, fun i j ↦ ?_⟩
    by_cases h1 : X.toMatrix i j = 1
    · exact Or.inl h1
    · exact Or.inr (hnot i j h1)
  obtain ⟨i₀, j₀, hne1, hnen1⟩ := hex
  have hne_idx : i₀ ≠ j₀ := by
    intro heq
    subst heq
    exact hne1 (hX.2 i₀)
  have hlt1 : |X.toMatrix i₀ j₀| < 1 := by
    refine lt_of_le_of_ne (abs_toMatrix_apply_le_one_of_mem_elliptope hX i₀ j₀) fun heq ↦ ?_
    rcases abs_eq (zero_le_one' ℝ) |>.mp heq with h1 | h1
    · exact hne1 h1
    · exact hnen1 h1
  by_cases hrow : (∑ l : Fin n, X.toMatrix i₀ l ^ 2) ≤ ∑ l : Fin n, X.toMatrix j₀ l ^ 2
  · exact ⟨i₀, j₀, hne_idx, hlt1, hrow⟩
  · refine ⟨j₀, i₀, hne_idx.symm, ?_, (not_le.mp hrow).le⟩
    rwa [X.toMatrix_apply_comm j₀ i₀]

private lemma quad_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (α : ℝ) :
    0 < (1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * c := by
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hid : (1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * c =
      (1 - α + α * c) ^ 2 + α ^ 2 * (1 - c ^ 2) := by ring
  rw [hid]
  by_cases hα : α = 0
  · subst hα
    norm_num
  · have hα2 : 0 < α ^ 2 := sq_pos_iff.mpr hα
    nlinarith [sq_nonneg (1 - α + α * c), mul_pos hα2 hc2]

private lemma div_quad_strictMonoOn {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    StrictMonoOn (fun α : ℝ ↦ α ^ 2 / ((1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * c))
      (Set.Icc (0 : ℝ) 1) := by
  intro α hα β hβ hlt
  have hqα : 0 < (1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * c := quad_pos hc0 hc1 α
  have hqβ : 0 < (1 - β) ^ 2 + β ^ 2 + 2 * β * (1 - β) * c := quad_pos hc0 hc1 β
  rw [div_lt_div_iff₀ hqα hqβ]
  have hid : β ^ 2 * ((1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * c) -
      α ^ 2 * ((1 - β) ^ 2 + β ^ 2 + 2 * β * (1 - β) * c) =
      (β - α) * (β * (1 - α) + α * (1 - β) + 2 * α * β * c) := by ring
  have hsub : 0 < β - α := sub_pos.mpr hlt
  have hβpos : 0 < β := lt_of_le_of_lt hα.1 hlt
  have h1αpos : 0 < 1 - α := sub_pos.mpr (lt_of_lt_of_le hlt hβ.2)
  have hterm1 : 0 < β * (1 - α) := mul_pos hβpos h1αpos
  have hterm2 : 0 ≤ α * (1 - β) := mul_nonneg hα.1 (sub_nonneg.mpr hβ.2)
  have hterm3 : 0 ≤ 2 * α * β * c :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα.1) hβpos.le) hc0
  have hprod : 0 < (β - α) * (β * (1 - α) + α * (1 - β) + 2 * α * β * c) :=
    mul_pos hsub (by linarith)
  linarith

private lemma inner_curve_sub_inner_self_eq {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hfp : IsLinOptFixedPt (elliptope n) X) {i j : Fin n}
    {σ : ℝ} (hσ2 : σ ^ 2 = 1) (hσc : σ * X.toMatrix i j = |X.toMatrix i j|)
    (α : ℝ) (hq_pos : 0 < (1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * |X.toMatrix i j|)
    {Xhat : Matrix.SymmFrobenius (Fin n)}
    (hXhat_diag : Xhat.toMatrix i i = 1)
    (hXhat_row : ∀ l ≠ i, Xhat.toMatrix i l =
      (√((1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * |X.toMatrix i j|))⁻¹ *
        ((1 - α) * X.toMatrix i l + α * (σ * X.toMatrix j l)))
    (hXhat_off : ∀ k l, k ≠ i → l ≠ i → Xhat.toMatrix k l = X.toMatrix k l) :
    ⟪Xhat, Xhat⟫_ℝ - ⟪X, X⟫_ℝ =
      2 * (((∑ l : Fin n, X.toMatrix j l ^ 2) - ∑ l : Fin n, X.toMatrix i l ^ 2) +
        (1 - |X.toMatrix i j| ^ 2)) *
        (α ^ 2 / ((1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * |X.toMatrix i j|)) := by
  let c : ℝ := |X.toMatrix i j|
  let q : ℝ := (1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * c
  let d : Fin n → ℝ := fun k ↦ ∑ l : Fin n, X.toMatrix k l ^ 2
  let s : Finset (Fin n) := Finset.univ.erase i
  have hX_mem : X ∈ elliptope n := hfp.mem
  have hdiff_sum : ⟪Xhat, Xhat⟫_ℝ - ⟪X, X⟫_ℝ =
      2 * ∑ l ∈ s, (Xhat.toMatrix i l ^ 2 - X.toMatrix i l ^ 2) := by
    rw [inner_eq_sum, inner_eq_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∀ k : Fin n, ∑ l : Fin n, Xhat.toMatrix k l * Xhat.toMatrix k l -
        ∑ l : Fin n, X.toMatrix k l * X.toMatrix k l =
        ∑ l : Fin n, (Xhat.toMatrix k l ^ 2 - X.toMatrix k l ^ 2) := fun k ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [hsplit]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrow_i : ∑ l : Fin n, (Xhat.toMatrix i l ^ 2 - X.toMatrix i l ^ 2) =
        ∑ l ∈ s, (Xhat.toMatrix i l ^ 2 - X.toMatrix i l ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hXhat_diag, hX_mem.2 i, one_pow,
        sub_self, zero_add]
    have hother : ∑ k ∈ s, ∑ l : Fin n, (Xhat.toMatrix k l ^ 2 - X.toMatrix k l ^ 2) =
        ∑ k ∈ s, (Xhat.toMatrix i k ^ 2 - X.toMatrix i k ^ 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [Finset.sum_eq_single i]
      · rw [Xhat.toMatrix_apply_comm k i, X.toMatrix_apply_comm k i]
      · intro l _ hli
        rw [hXhat_off k l hki hli, sub_self]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hrow_i, hother, two_mul]
  have hA : ∑ l ∈ s, X.toMatrix i l ^ 2 = d i - 1 := by
    have hsum := Finset.add_sum_erase Finset.univ (fun l ↦ X.toMatrix i l ^ 2) (Finset.mem_univ i)
    rw [hX_mem.2 i, one_pow] at hsum
    change 1 + ∑ l ∈ s, X.toMatrix i l ^ 2 = d i at hsum
    linarith
  have hsq_ij : (X.toMatrix ^ 2) i j = d i * X.toMatrix i j := by
    have hfp_sq := (sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt hfp).1
    have hij_entry := congrFun₂ hfp_sq i j
    rwa [Matrix.diagonal_mul] at hij_entry
  have hB : ∑ l ∈ s, X.toMatrix i l * (σ * X.toMatrix j l) = c * (d i - 1) := by
    have hmul_sum : ∑ l : Fin n, X.toMatrix i l * X.toMatrix j l = d i * X.toMatrix i j := by
      rw [← hsq_ij, sq, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [X.toMatrix_apply_comm j l]
    have hsplit_ij : ∑ l : Fin n, X.toMatrix i l * X.toMatrix j l =
        X.toMatrix i j + ∑ l ∈ s, X.toMatrix i l * X.toMatrix j l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hX_mem.2 i, one_mul,
        X.toMatrix_apply_comm j i]
    have hsum_ij : ∑ l ∈ s, X.toMatrix i l * X.toMatrix j l = (d i - 1) * X.toMatrix i j := by
      linarith
    calc ∑ l ∈ s, X.toMatrix i l * (σ * X.toMatrix j l)
        = σ * ∑ l ∈ s, X.toMatrix i l * X.toMatrix j l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = σ * ((d i - 1) * X.toMatrix i j) := by rw [hsum_ij]
      _ = (σ * X.toMatrix i j) * (d i - 1) := by ring
      _ = c * (d i - 1) := by rw [hσc]
  have hC : ∑ l ∈ s, (σ * X.toMatrix j l) ^ 2 = d j - c ^ 2 := by
    have hstep : ∑ l ∈ s, (σ * X.toMatrix j l) ^ 2 = ∑ l ∈ s, X.toMatrix j l ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow, hσ2, one_mul]
    have hsum := Finset.add_sum_erase Finset.univ (fun l ↦ X.toMatrix j l ^ 2) (Finset.mem_univ i)
    have hji2 : X.toMatrix j i ^ 2 = c ^ 2 := by
      rw [X.toMatrix_apply_comm j i]
      exact (sq_abs (X.toMatrix i j)).symm
    rw [hstep]
    change X.toMatrix j i ^ 2 + ∑ l ∈ s, X.toMatrix j l ^ 2 = d j at hsum
    linarith
  have hsq_inv : (√q)⁻¹ ^ 2 = q⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hq_pos.le]
  have hrow_new : ∑ l ∈ s, Xhat.toMatrix i l ^ 2 =
      q⁻¹ * ((1 - α) ^ 2 * (d i - 1) + 2 * α * (1 - α) * (c * (d i - 1)) +
        α ^ 2 * (d j - c ^ 2)) := by
    calc ∑ l ∈ s, Xhat.toMatrix i l ^ 2
        = ∑ l ∈ s, q⁻¹ * ((1 - α) ^ 2 * X.toMatrix i l ^ 2 +
            2 * α * (1 - α) * (X.toMatrix i l * (σ * X.toMatrix j l)) +
            α ^ 2 * (σ * X.toMatrix j l) ^ 2) := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [hXhat_row l (Finset.ne_of_mem_erase hl), mul_pow, hsq_inv]
            ring
      _ = q⁻¹ * ∑ l ∈ s, ((1 - α) ^ 2 * X.toMatrix i l ^ 2 +
            2 * α * (1 - α) * (X.toMatrix i l * (σ * X.toMatrix j l)) +
            α ^ 2 * (σ * X.toMatrix j l) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ = q⁻¹ * ((1 - α) ^ 2 * (∑ l ∈ s, X.toMatrix i l ^ 2) +
            2 * α * (1 - α) * (∑ l ∈ s, X.toMatrix i l * (σ * X.toMatrix j l)) +
            α ^ 2 * (∑ l ∈ s, (σ * X.toMatrix j l) ^ 2)) := by
            congr 1
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = q⁻¹ * ((1 - α) ^ 2 * (d i - 1) + 2 * α * (1 - α) * (c * (d i - 1)) +
            α ^ 2 * (d j - c ^ 2)) := by
            rw [hA, hB, hC]
  have hdiff_row : ∑ l ∈ s, (Xhat.toMatrix i l ^ 2 - X.toMatrix i l ^ 2) =
      ((d j - d i) + (1 - c ^ 2)) * (α ^ 2 / q) := by
    rw [Finset.sum_sub_distrib, hrow_new, hA]
    have hq_ne : q ≠ 0 := hq_pos.ne'
    field_simp [hq_ne]
    dsimp [q]
    ring
  rw [hdiff_sum, hdiff_row]
  ring

/-- **Norm-increasing curve from a non-vertex fixed point**: for any fixed point `X` of iterated
linear optimization over `elliptope n` that is not a geometric vertex, there exists a continuous
curve `Xhat : ℝ → Matrix.SymmFrobenius (Fin n)` lying in `elliptope n` on `Set.Icc 0 1` with
`Xhat 0 = X` such that `⟪X, X⟫_ℝ < ⟪Xhat α, Xhat α⟫_ℝ` for all `α ∈ Set.Ioc 0 1` and
`α ↦ ⟪Xhat α, Xhat α⟫_ℝ` is strictly increasing on `Set.Icc 0 1`. -/
theorem exists_norm_increasing_curve_of_not_isConvexVertex {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)}
    (hfp : IsLinOptFixedPt (elliptope n) X)
    (hnv : ¬ Optimization.IsConvexVertex (elliptope n) X) :
    ∃ Xhat : ℝ → Matrix.SymmFrobenius (Fin n),
      Continuous Xhat ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, Xhat α ∈ elliptope n) ∧
      Xhat 0 = X ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1, ⟪X, X⟫_ℝ < ⟪Xhat α, Xhat α⟫_ℝ) ∧
      StrictMonoOn (fun α ↦ ⟪Xhat α, Xhat α⟫_ℝ) (Set.Icc (0 : ℝ) 1) := by
  have hX_mem : X ∈ elliptope n := hfp.mem
  obtain ⟨i, j, _, hc_lt, hd_le⟩ := exists_offDiag_abs_lt_one_and_rowSumSq_le hX_mem hnv
  obtain ⟨v, hv_unit, hv_gram⟩ := mem_elliptope_iff_exists_unit_gram.mp hX_mem
  let σ : ℝ := if 0 ≤ X.toMatrix i j then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσc : σ * X.toMatrix i j = |X.toMatrix i j| := by
    dsimp [σ]
    split_ifs with hsign
    · rw [one_mul, abs_of_nonneg hsign]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hsign)]
  let w : EuclideanSpace ℝ (Fin n) := σ • v j
  have hw_unit : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσ_abs, hv_unit j, one_mul]
  let c : ℝ := |X.toMatrix i j|
  have hc0 : 0 ≤ c := abs_nonneg _
  have hvi_w : ⟪v i, w⟫_ℝ = c := by
    dsimp [w]
    rw [real_inner_smul_right, ← hv_gram i j, hσc]
  let q : ℝ → ℝ := fun α ↦ (1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * c
  have hq_pos : ∀ α, 0 < q α := quad_pos hc0 hc_lt
  have hq_cont : Continuous q := by fun_prop
  have hu_raw_sq : ∀ α, ‖(1 - α) • v i + α • w‖ ^ 2 = q α := fun α ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv_unit i,
      hw_unit, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      hvi_w]
    dsimp [q]
    ring
  let u : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun α ↦ (√(q α))⁻¹ • ((1 - α) • v i + α • w)
  have hu_unit : ∀ α, ‖u α‖ = 1 := fun α ↦ by
    have hsqrt_pos : 0 < √(q α) := Real.sqrt_pos.mpr (hq_pos α)
    have hnorm_raw : ‖(1 - α) • v i + α • w‖ = √(q α) := by
      rw [← hu_raw_sq α, Real.sqrt_sq (norm_nonneg _)]
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), hnorm_raw,
      inv_mul_cancel₀ hsqrt_pos.ne']
  have hu_cont : Continuous u := by
    have hinv_cont : Continuous fun α ↦ (√(q α))⁻¹ :=
      (hq_cont.sqrt).inv₀ fun α ↦ (Real.sqrt_pos.mpr (hq_pos α)).ne'
    have hvec_cont : Continuous fun α : ℝ ↦ (1 - α) • v i + α • w :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact hinv_cont.smul hvec_cont
  have hu_zero : u 0 = v i := by
    have hq0 : q 0 = 1 := by dsimp [q]; norm_num
    simp [u, hq0]
  let vhat : ℝ → Fin n → EuclideanSpace ℝ (Fin n) :=
    fun α k ↦ if k = i then u α else v k
  let Xhat : ℝ → Matrix.SymmFrobenius (Fin n) := fun α ↦
    ofIsSymm (Matrix.of fun k l ↦ ⟪vhat α k, vhat α l⟫_ℝ)
      (by ext k l; simp [real_inner_comm])
  have hXhat_apply : ∀ α k l, (Xhat α).toMatrix k l = ⟪vhat α k, vhat α l⟫_ℝ :=
    fun _ _ _ ↦ rfl
  have hXhat_mem : ∀ α, Xhat α ∈ elliptope n := fun α ↦
    mem_elliptope_iff_exists_unit_gram.mpr ⟨vhat α, fun k ↦ by
      by_cases hk : k = i
      · simp [vhat, hk, hu_unit α]
      · simp [vhat, hk, hv_unit k], fun k l ↦ hXhat_apply α k l⟩
  have hXhat_zero : Xhat 0 = X := by
    ext k l
    rw [hXhat_apply, hv_gram k l]
    have hvhat0 : ∀ m, vhat 0 m = v m := fun m ↦ by
      by_cases hm : m = i
      · rw [hm]; simp [vhat, hu_zero]
      · simp [vhat, hm]
    rw [hvhat0 k, hvhat0 l]
  have hXhat_repr : ∀ α, Xhat α =
      X + ∑ l ∈ Finset.univ.erase i, (⟪u α, v l⟫_ℝ - X.toMatrix i l) • symmSingle i l := by
    intro α
    ext a b
    rw [hXhat_apply, map_add, map_sum, Matrix.add_apply, Matrix.sum_apply]
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
    by_cases ha : a = i <;> by_cases hb : b = i
    · have hsum0 : ∑ l ∈ Finset.univ.erase i,
          (⟪u α, v l⟫_ℝ - X.toMatrix i l) * (symmSingle i l).toMatrix a b = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hli : l ≠ i := Finset.ne_of_mem_erase hl
          rw [ha, hb, toMatrix_symmSingle_apply_of_ne (Or.inr hli.symm) (Or.inl hli.symm),
            mul_zero]
      rw [hsum0, add_zero, ha, hb, hX_mem.2 i]
      simp [vhat, hu_unit α]
    · have hmem_b : b ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
      rw [Finset.sum_eq_single b]
      · rw [ha]
        simp [vhat, hb, toMatrix_symmSingle_apply_left]
      · intro l _ hlb
        rw [ha, toMatrix_symmSingle_apply_of_ne (Or.inr hlb.symm) (Or.inr hb), mul_zero]
      · intro hnot
        exact False.elim (hnot hmem_b)
    · have hmem_a : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      rw [Finset.sum_eq_single a]
      · rw [hb]
        simp [vhat, ha, toMatrix_symmSingle_apply_right, real_inner_comm (v a) (u α),
          X.toMatrix_apply_comm a i]
      · intro l _ hla
        rw [hb, toMatrix_symmSingle_apply_of_ne (Or.inl ha) (Or.inl hla.symm), mul_zero]
      · intro hnot
        exact False.elim (hnot hmem_a)
    · have hsum0 : ∑ l ∈ Finset.univ.erase i,
          (⟪u α, v l⟫_ℝ - X.toMatrix i l) * (symmSingle i l).toMatrix a b = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [toMatrix_symmSingle_apply_of_ne (Or.inl ha) (Or.inr hb), mul_zero]
      rw [hsum0, add_zero, hv_gram a b]
      simp [vhat, ha, hb]
  have hXhat_cont : Continuous Xhat := by
    have hsum_cont : Continuous fun α : ℝ ↦ X + ∑ l ∈ Finset.univ.erase i,
        (⟪u α, v l⟫_ℝ - X.toMatrix i l) • symmSingle i l := by
      fun_prop
    exact hsum_cont.congr fun α ↦ (hXhat_repr α).symm
  have hnorm_diff : ∀ α : ℝ, ⟪Xhat α, Xhat α⟫_ℝ - ⟪X, X⟫_ℝ =
      2 * (((∑ l : Fin n, X.toMatrix j l ^ 2) - ∑ l : Fin n, X.toMatrix i l ^ 2) +
        (1 - c ^ 2)) * (α ^ 2 / q α) := fun α ↦ by
    refine inner_curve_sub_inner_self_eq hfp hσ2 hσc α (hq_pos α) ?_ ?_ ?_
    · rw [hXhat_apply]
      simp [vhat, hu_unit α]
    · intro l hl
      rw [hXhat_apply]
      simp only [vhat, ↓reduceIte, hl, u, w, real_inner_smul_left, inner_add_left,
        hv_gram i l, hv_gram j l]
      dsimp [q]
    · intro k l hk hl
      rw [hXhat_apply, hv_gram k l]
      simp [vhat, hk, hl]
  have hcoef_pos : 0 < 2 * (((∑ l : Fin n, X.toMatrix j l ^ 2) -
      ∑ l : Fin n, X.toMatrix i l ^ 2) + (1 - c ^ 2)) := by
    have hd_diff : 0 ≤ (∑ l : Fin n, X.toMatrix j l ^ 2) - ∑ l : Fin n, X.toMatrix i l ^ 2 :=
      sub_nonneg.mpr hd_le
    have hc2_pos : 0 < 1 - c ^ 2 := by nlinarith
    linarith
  refine ⟨Xhat, hXhat_cont, fun α _ ↦ hXhat_mem α, hXhat_zero, fun α hα ↦ ?_, ?_⟩
  · have hpos_ratio : 0 < α ^ 2 / q α := div_pos (sq_pos_of_pos hα.1) (hq_pos α)
    linarith [hnorm_diff α, mul_pos hcoef_pos hpos_ratio]
  · intro α hα β hβ hlt
    have hmono := div_quad_strictMonoOn hc0 hc_lt hα hβ hlt
    have hmul_lt := mul_lt_mul_of_pos_left hmono hcoef_pos
    linarith [hnorm_diff α, hnorm_diff β]

end NormIncreasingCurve

/-! ### 3. Attractive fixed points and sign-pattern stability -/

section AttractiveFixedPoints

/-- Single-step convergence from the open unit Frobenius ball around a geometric vertex `X` of
`elliptope n`. -/
theorem eq_of_isLinOptIterSeq_elliptope_of_mem_ball {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} (hX : Optimization.IsConvexVertex (elliptope n) X)
    {seq : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hseq : IsLinOptIterSeq (elliptope n) seq)
    (h0 : ‖X - seq 0‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    seq k = X :=
  eq_of_isLinOptIterSeq_of_ball_linOptSet_eq_singleton zero_lt_one
    (fun _ hu ↦ linOptSet_elliptope_eq_singleton_of_mem_ball hX hu) hseq h0 hk

/-- Single-step convergence to a geometric vertex `X` of `elliptope n` from any initial point
`seq 0` strictly sharing the off-diagonal sign pattern of `X`. -/
theorem eq_of_isLinOptIterSeq_elliptope_of_offDiag_mul_pos {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} (hX : Optimization.IsConvexVertex (elliptope n) X)
    {seq : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hseq : IsLinOptIterSeq (elliptope n) seq)
    (h0 : ∀ i j, i ≠ j → 0 < (seq 0).toMatrix i j * X.toMatrix i j)
    {k : ℕ} (hk : 1 ≤ k) :
    seq k = X := by
  have hsucc : ∀ m : ℕ, seq (m + 1) = X := by
    intro m
    induction m with
    | zero =>
      have h1 := hseq.succ_mem_linOptSet 0
      rw [linOptSet_elliptope_eq_singleton_of_offDiag_mul_pos hX h0, Set.mem_singleton_iff] at h1
      exact h1
    | succ m ih =>
      have hm := hseq.succ_mem_linOptSet (m + 1)
      rw [ih, linOptSet_elliptope_eq_singleton_of_mem_ball hX (Metric.mem_ball_self zero_lt_one),
        Set.mem_singleton_iff] at hm
      exact hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hsucc m

/-- **Characterization of attractive fixed points of the elliptope**: a symmetric matrix
`X : Matrix.SymmFrobenius (Fin n)` is an attractive fixed point of iterated linear optimization over
`elliptope n` if and only if `X` is a geometric vertex of `elliptope n`. -/
theorem isAttractiveLinOptFixedPt_elliptope_iff_isConvexVertex {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} :
    IsAttractiveLinOptFixedPt (elliptope n) X ↔
      Optimization.IsConvexVertex (elliptope n) X := by
  refine ⟨fun hattr ↦ ?_, fun hX ↦ ?_⟩
  · have hfp : IsLinOptFixedPt (elliptope n) X := hattr.isLinOptFixedPt
    obtain ⟨_, ε, hε, hconv⟩ := hattr
    by_contra hnv
    obtain ⟨Xhat, hcont, hmem, h0, hinc, _⟩ :=
      exists_norm_increasing_curve_of_not_isConvexVertex hfp hnv
    have hnhds : ∀ᶠ α in nhds (0 : ℝ), Xhat α ∈ Metric.ball X ε :=
      (h0 ▸ hcont.continuousAt.tendsto).eventually (Metric.ball_mem_nhds X hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let α : ℝ := min 1 (δ / 2)
    have hα_pos : 0 < α := lt_min zero_lt_one (half_pos hδ)
    have hα_le : α ≤ 1 := min_le_left _ _
    have hα_lt_δ : α ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    let Y : Matrix.SymmFrobenius (Fin n) := Xhat α
    have hY_dist : ‖X - Y‖ < ε := by
      have hb : Y ∈ Metric.ball X ε := hball hα_lt_δ
      rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hb
    have hY_mem : Y ∈ elliptope n := hmem α ⟨hα_pos.le, hα_le⟩
    have hY_norm : ‖X‖ ^ 2 < ‖Y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hinc α ⟨hα_pos, hα_le⟩
    obtain ⟨seq, hseq0, hseq⟩ :=
      exists_isLinOptIterSeq_of_isCompact (isCompact_elliptope n) hY_mem
    have htend : Filter.Tendsto seq Filter.atTop (nhds X) :=
      hconv seq hseq (hseq0 ▸ hY_dist)
    have htend_sq : Filter.Tendsto (fun k ↦ ‖seq k‖ ^ 2) Filter.atTop (nhds (‖X‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto X).comp htend
    have hmono : ∀ k, ‖Y‖ ^ 2 ≤ ‖seq k‖ ^ 2 := fun k ↦ by
      rw [← hseq0]
      exact norm_sq_mono_of_isLinOptIterSeq hseq (Nat.zero_le k)
    have hle : ‖Y‖ ^ 2 ≤ ‖X‖ ^ 2 :=
      ge_of_tendsto htend_sq (Filter.Eventually.of_forall hmono)
    linarith
  · exact isAttractiveLinOptFixedPt_of_ball_linOptSet_eq_singleton zero_lt_one
      fun _ hu ↦ linOptSet_elliptope_eq_singleton_of_mem_ball hX hu

end AttractiveFixedPoints

/-! ### 4. Joint intended-domain non-vacuity benchmarks (`Fin 3`) -/

section Benchmarks

/-- Joint intended-domain benchmark for `signedRankOneFinThree` in `elliptope 3`: it is a
geometric vertex, an attractive fixed point of iterated linear optimization, and satisfies the
diagonal eigenmatrix identity `signedRankOneFinThree.toMatrix ^ 2 = Matrix.diagonal (fun _ ↦ 3) *
signedRankOneFinThree.toMatrix`. -/
theorem signedRankOneFinThree_attractive_benchmark :
    Optimization.IsConvexVertex (elliptope 3) signedRankOneFinThree ∧
      IsAttractiveLinOptFixedPt (elliptope 3) signedRankOneFinThree ∧
      signedRankOneFinThree.toMatrix ^ 2 =
        Matrix.diagonal (fun _ : Fin 3 ↦ (3 : ℝ)) * signedRankOneFinThree.toMatrix := by
  have hvert := isConvexVertex_elliptope_signedRankOneFinThree
  have hattr : IsAttractiveLinOptFixedPt (elliptope 3) signedRankOneFinThree :=
    isAttractiveLinOptFixedPt_elliptope_iff_isConvexVertex.mpr hvert
  have hsq_raw := (sq_eq_diagonal_sum_sq_mul_of_isLinOptFixedPt hattr.isLinOptFixedPt).1
  have hrow : (fun i : Fin 3 ↦ ∑ j : Fin 3, signedRankOneFinThree.toMatrix i j ^ 2) =
      fun _ ↦ (3 : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hrow] at hsq_raw
  exact ⟨hvert, hattr, hsq_raw⟩

/-- Joint intended-domain separation benchmark for `equicorrFinThree` in `elliptope 3`: it is a
fixed point of iterated linear optimization and a regular extreme point, yet neither a geometric
vertex nor an attractive fixed point. -/
theorem equicorrFinThree_nonattractive_regularExtremePt_benchmark :
    IsLinOptFixedPt (elliptope 3) equicorrFinThree ∧
      Optimization.IsRegularExtremePt (elliptope 3) equicorrFinThree ∧
      ¬ Optimization.IsConvexVertex (elliptope 3) equicorrFinThree ∧
      ¬ IsAttractiveLinOptFixedPt (elliptope 3) equicorrFinThree := by
  have hsq : equicorrFinThree.toMatrix ^ 2 =
      Matrix.diagonal (fun _ : Fin 3 ↦ (3 / 2 : ℝ)) * equicorrFinThree.toMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;> norm_num
  have hfp : IsLinOptFixedPt (elliptope 3) equicorrFinThree :=
    (isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul
      equicorrFinThree_mem_elliptope).mpr ⟨fun _ ↦ 3 / 2, hsq⟩
  have hreg : Optimization.IsRegularExtremePt (elliptope 3) equicorrFinThree :=
    isRegularExtremePt_elliptope_equicorrFinThree
  have hnv : ¬ Optimization.IsConvexVertex (elliptope 3) equicorrFinThree :=
    not_isConvexVertex_elliptope_equicorrFinThree
  have hnot_attr : ¬ IsAttractiveLinOptFixedPt (elliptope 3) equicorrFinThree := by
    rwa [isAttractiveLinOptFixedPt_elliptope_iff_isConvexVertex]
  exact ⟨hfp, hreg, hnv, hnot_attr⟩

/-- Joint dynamical benchmark at `equicorrFinThree`: the norm-increasing curve emits a point
`Y ∈ elliptope 3` with strictly larger Frobenius norm, and any iterated linear optimization
sequence starting at `Y` has cluster points consisting solely of fixed points of `elliptope 3`
none of which can equal `equicorrFinThree`. -/
theorem equicorrFinThree_increase_and_iterated_linOpt_converges :
    ∃ (Y : Matrix.SymmFrobenius (Fin 3)) (seq : ℕ → Matrix.SymmFrobenius (Fin 3)),
      Y ∈ elliptope 3 ∧
      ⟪equicorrFinThree, equicorrFinThree⟫_ℝ < ⟪Y, Y⟫_ℝ ∧
      seq 0 = Y ∧
      IsLinOptIterSeq (elliptope 3) seq ∧
      (∃ p, MapClusterPt p Filter.atTop seq) ∧
      (∀ p, MapClusterPt p Filter.atTop seq → IsLinOptFixedPt (elliptope 3) p) ∧
      ¬ Filter.Tendsto seq Filter.atTop (nhds equicorrFinThree) := by
  have hbench := equicorrFinThree_nonattractive_regularExtremePt_benchmark
  obtain ⟨Xhat, _, hmem, _, hinc, _⟩ :=
    exists_norm_increasing_curve_of_not_isConvexVertex hbench.1 hbench.2.2.1
  have hY_mem : Xhat 1 ∈ elliptope 3 := hmem 1 ⟨zero_le_one, le_rfl⟩
  have hY_inc : ⟪equicorrFinThree, equicorrFinThree⟫_ℝ < ⟪Xhat 1, Xhat 1⟫_ℝ :=
    hinc 1 ⟨zero_lt_one, le_rfl⟩
  obtain ⟨seq, hseq0, hseq⟩ :=
    exists_isLinOptIterSeq_of_isCompact (isCompact_elliptope 3) hY_mem
  obtain ⟨hcl_ne, _, hcl_fp⟩ :=
    iterated_linOpt_converges (isCompact_elliptope 3) hseq
  refine ⟨Xhat 1, seq, hY_mem, hY_inc, hseq0, hseq, hcl_ne, hcl_fp, fun htend ↦ ?_⟩
  have htend_sq : Filter.Tendsto (fun k ↦ ‖seq k‖ ^ 2) Filter.atTop
      (nhds (‖equicorrFinThree‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto equicorrFinThree).comp htend
  have hmono : ∀ k, ‖Xhat 1‖ ^ 2 ≤ ‖seq k‖ ^ 2 := fun k ↦ by
    rw [← hseq0]
    exact norm_sq_mono_of_isLinOptIterSeq hseq (Nat.zero_le k)
  have hle : ‖Xhat 1‖ ^ 2 ≤ ‖equicorrFinThree‖ ^ 2 :=
    ge_of_tendsto htend_sq (Filter.Eventually.of_forall hmono)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hle
  linarith

end Benchmarks

end Papers.arxiv_2012_02213
