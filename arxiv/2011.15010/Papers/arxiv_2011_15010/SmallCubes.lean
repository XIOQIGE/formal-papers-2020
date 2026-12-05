module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Yang, "A Problem of Erd\"{o}s
   Concerning Lattice Cubes", arXiv:2011.15010, https://arxiv.org/abs/2011.15010. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15010.LatticeCubeDefs
public import Papers.arxiv_2011_15010.ExactAlphas
public import Papers.arxiv_2011_15010.LargeKAlphas

import Mathlib.Tactic.Linarith

/-!
# Small Lattice Cubes: Exact Orders and Uniqueness for $N = 3$ and $N = 4$

This module formalizes the correspondence between two-dimensional $N \times N$ lattice grids and
$\{0, 1\}$-matrices, the exact order ($22$) and uniqueness up to symmetry of the
$3 \times 3 \times 3$ lattice cube, and the complete analysis of the $4 \times 4 \times 4$ lattice
cube ($49$, with $15$ removed vertices, unique up to symmetry, together with the $17$-vertex
inclusion-minimal hitting sets in the sub-regime where some layer contains at most $2$ removed
vertices), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_15010.indicatorMatrix2D`, `Papers.arxiv_2011_15010.supportGrid2D`,
  `Papers.arxiv_2011_15010.hitsAllRects2D_iff_hasNoZeroMinor_two`,
  `Papers.arxiv_2011_15010.minRectHittingCard_eq_alpha_two`,
  `Papers.arxiv_2011_15010.gridOrder2D_eq_sq_sub_alpha_two`
- `Papers.arxiv_2011_15010.minRectHittingCard_three`,
  `Papers.arxiv_2011_15010.gridOrder2D_three`,
  `Papers.arxiv_2011_15010.exists_perm_of_hitsAllRects2D_three`,
  `Papers.arxiv_2011_15010.minRectHittingCard_four`, `Papers.arxiv_2011_15010.gridOrder2D_four`,
  `Papers.arxiv_2011_15010.row_card_bounds_of_hitsAllRects2D_four`,
  `Papers.arxiv_2011_15010.col_card_bounds_of_hitsAllRects2D_four`
- `Papers.arxiv_2011_15010.rectDotCount`,
  `Papers.arxiv_2011_15010.two_le_rectDotCount_of_hitsAllBoxes3D`,
  `Papers.arxiv_2011_15010.one_le_card_sdiff_of_rectDotCount_eq_one`,
  `Papers.arxiv_2011_15010.two_le_card_sdiff_of_rectDotCount_eq_zero`
- `Papers.arxiv_2011_15010.hitting3Canonical`, `Papers.arxiv_2011_15010.config3Canonical`,
  `Papers.arxiv_2011_15010.minBoxHittingCard_three`, `Papers.arxiv_2011_15010.cubeOrder_three`,
  `Papers.arxiv_2011_15010.hittingEquiv_hitting3Canonical_of_card_eq_five`,
  `Papers.arxiv_2011_15010.configEquiv_of_isConfiguration3D_three`
- `Papers.arxiv_2011_15010.hitting4Canonical`, `Papers.arxiv_2011_15010.config4Canonical`,
  `Papers.arxiv_2011_15010.cubeOrder_four_ne_47`,
  `Papers.arxiv_2011_15010.minBoxHittingCard_four_ne_17`,
  `Papers.arxiv_2011_15010.minBoxHittingCard_four`, `Papers.arxiv_2011_15010.cubeOrder_four`,
  `Papers.arxiv_2011_15010.hittingEquiv_hitting4Canonical_of_card_eq_15`,
  `Papers.arxiv_2011_15010.configEquiv_of_isConfiguration3D_four`
- `Papers.arxiv_2011_15010.seventeen_le_card_of_hitsAllBoxes3D_of_layer_le_two`,
  `Papers.arxiv_2011_15010.IsMinimalBoxHitting3D`, `Papers.arxiv_2011_15010.IsMaximalBoxFree3D`,
  `Papers.arxiv_2011_15010.hitting4_17_edge`, `Papers.arxiv_2011_15010.hitting4_17_diag`,
  `Papers.arxiv_2011_15010.not_hittingEquiv_hitting4_17_edge_diag`,
  `Papers.arxiv_2011_15010.not_configEquiv_compl_hitting4_17_edge_diag`

## Source correspondence

- `part0.tex` (lines 1–5) and `partone.tex` (lines 319, 389):
  2D grid–matrix bridge (`indicatorMatrix2D`, `supportGrid2D`, `minRectHittingCard_eq_alpha_two`,
  `minRectHittingCard_three`, `gridOrder2D_three`, `minRectHittingCard_four`, `gridOrder2D_four`).
- `partone.tex`, `\label{lem:5}` (lines 274–281):
  `rectDotCount`, `two_le_rectDotCount_of_hitsAllBoxes3D`,
  `one_le_card_sdiff_of_rectDotCount_eq_one`, `two_le_card_sdiff_of_rectDotCount_eq_zero`.
- `partone.tex`, `\label{thm:1}` (lines 243–378):
  `hitting3Canonical`, `config3Canonical`, `minBoxHittingCard_three`, `cubeOrder_three`,
  `hittingEquiv_hitting3Canonical_of_card_eq_five`, `configEquiv_of_isConfiguration3D_three`.
- `partone.tex`, `\label{thm:2}` (lines 383–440):
  `hitting4Canonical`, `config4Canonical`, `minBoxHittingCard_four`, `cubeOrder_four`,
  `hittingEquiv_hitting4Canonical_of_card_eq_15`, `configEquiv_of_isConfiguration3D_four`,
  `seventeen_le_card_of_hitsAllBoxes3D_of_layer_le_two`, `hitting4_17_edge`, `hitting4_17_diag`.

## Formalization Notes

In `arXiv:2011.15010v1` (`partone.tex`, Table 1, line 409), the
fourth row of Z-layer counts `(3, 4, 4, 4)` prints the total as `19` rather than
`3 + 4 + 4 + 4 = 15`. Because a 15-vertex hitting set with layer profile `(3, 4, 4, 4)` along every
axis exists (`hitting4Canonical`), for `N = 4` (`\label{thm:2}`, lines 383–386) the minimum number
of removed vertices is `15` (`minBoxHittingCard_four`, `minBoxHittingCard_four_ne_17`), the order
of the $4 \times 4 \times 4$ lattice cube is `49` (`cubeOrder_four`, `cubeOrder_four_ne_47`), and
the 49-vertex configuration is unique up to `ConfigEquiv` (`configEquiv_of_isConfiguration3D_four`).
In the sub-regime where some layer contains at most `2` removed vertices, at least `17` removed
vertices are needed (`seventeen_le_card_of_hitsAllBoxes3D_of_layer_le_two`), and `hitting4_17_edge`
and `hitting4_17_diag` give two non-equivalent 17-vertex inclusion-minimal hitting sets (with
47-vertex inclusion-maximal box-free complements).
-/

@[expose] public section

open scoped Finset BigOperators Matrix

namespace Papers.arxiv_2011_15010

private lemma fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ k : Fin 3, P k
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
private lemma fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : Fin 4, P k
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
private def orderPair {N : ℕ} (a b : Fin N) : Fin N × Fin N := if a < b then (a, b) else (b, a)
private lemma orderPair_lt {N : ℕ} {a b : Fin N} (h : a ≠ b) :
    (orderPair a b).1 < (orderPair a b).2 := by
  dsimp [orderPair]; split_ifs with hab
  · exact hab
  · exact lt_of_le_of_ne (not_lt.mp hab) h.symm
private lemma orderPair_mem_iff {N : ℕ} (a b x : Fin N) :
    (x = (orderPair a b).1 ∨ x = (orderPair a b).2) ↔ (x = a ∨ x = b) := by
  dsimp [orderPair]; split_ifs <;> simp [or_comm]

/-! ### 1. Bridge Between Two-Dimensional Grids and $\{0, 1\}$-Matrices -/

/-- The $\{0, 1\}$-indicator matrix on `Fin N × Fin N` of a marked vertex set `M` in
`GridVertex N`. -/
def indicatorMatrix2D {N : ℕ} (M : Finset (GridVertex N)) : Matrix (Fin N) (Fin N) ℕ :=
  Matrix.of (fun i j ↦ if (i, j) ∈ M then 1 else 0)
theorem indicatorMatrix2D_def {N : ℕ} (M : Finset (GridVertex N)) :
    indicatorMatrix2D M = Matrix.of (fun i j ↦ if (i, j) ∈ M then 1 else 0) := rfl
@[simp, grind =] theorem indicatorMatrix2D_apply {N : ℕ} (M : Finset (GridVertex N))
    (i j : Fin N) : indicatorMatrix2D M i j = if (i, j) ∈ M then 1 else 0 := rfl

/-- The subset of `GridVertex N` where a matrix `A` has entry `1`. -/
def supportGrid2D {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) : Finset (GridVertex N) :=
  Finset.univ.filter (fun p ↦ A p.1 p.2 = 1)
theorem supportGrid2D_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) :
    supportGrid2D A = Finset.univ.filter (fun p ↦ A p.1 p.2 = 1) := rfl
@[simp, grind =] theorem mem_supportGrid2D {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    {p : GridVertex N} : p ∈ supportGrid2D A ↔ A p.1 p.2 = 1 := by simp [supportGrid2D]
@[simp] theorem supportGrid2D_indicatorMatrix2D {N : ℕ} (M : Finset (GridVertex N)) :
    supportGrid2D (indicatorMatrix2D M) = M := by ext ⟨i, j⟩; simp
@[simp] theorem card_supportGrid2D {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) :
    #(supportGrid2D A) = onesCount A := rfl
/-- Reconstructing the indicator matrix from the support of a $\{0, 1\}$-matrix yields `A`. -/
theorem indicatorMatrix2D_supportGrid2D {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    (hA : IsZeroOneMatrix A) : indicatorMatrix2D (supportGrid2D A) = A := by
  ext i j; cases hA i j with | inl h0 => simp [h0] | inr h1 => simp [h1]
/-- For every subset `M` of `GridVertex N`, `indicatorMatrix2D M` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_indicatorMatrix2D {N : ℕ} (M : Finset (GridVertex N)) :
    IsZeroOneMatrix (indicatorMatrix2D M) := by
  intro i j; rw [indicatorMatrix2D_apply]; split_ifs <;> simp
/-- The number of $1$-entries of `indicatorMatrix2D M` equals `#M`. -/
@[simp] theorem onesCount_indicatorMatrix2D {N : ℕ} (M : Finset (GridVertex N)) :
    onesCount (indicatorMatrix2D M) = #M := by
  rw [← card_supportGrid2D, supportGrid2D_indicatorMatrix2D]

/-- A subset `M` of `GridVertex N` hits all axis-aligned rectangles if and only if
`indicatorMatrix2D M` has no $2 \times 2$ all-zero submatrix. -/
theorem hitsAllRects2D_iff_hasNoZeroMinor_two {N : ℕ} (M : Finset (GridVertex N)) :
    HitsAllRects2D M ↔ HasNoZeroMinor 2 (indicatorMatrix2D M) := by
  rw [hitsAllRects2D_iff]; constructor
  · intro hM R C hR hC
    obtain ⟨i₁, i₂, hi, rfl⟩ := Finset.card_eq_two.mp hR
    obtain ⟨j₁, j₂, hj, rfl⟩ := Finset.card_eq_two.mp hC
    obtain ⟨⟨i, j⟩, hij⟩ :=
      hM (rectCorners i₁ i₂ j₁ j₂) (isRect2D_iff.mpr ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩)
    rw [Finset.mem_inter, mem_rectCorners] at hij
    exact ⟨i, by simpa using hij.1.1, j, by simpa using hij.1.2, by simp [hij.2]⟩
  · intro hA R hR; obtain ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩ := isRect2D_iff.mp hR
    obtain ⟨i, hiR, j, hjC, hne⟩ := hA {i₁, i₂} {j₁, j₂}
      (Finset.card_pair hi) (Finset.card_pair hj)
    have hmem : (i, j) ∈ M := by by_contra hnot; simp [hnot] at hne
    exact ⟨(i, j), Finset.mem_inter.mpr ⟨mem_rectCorners.mpr
      ⟨by simpa using hiR, by simpa using hjC⟩, hmem⟩⟩

/-- For $N \ge 2$, the minimum cardinality of a rectangle-hitting set in `GridVertex N` equals
$\alpha(2, N)$. -/
theorem minRectHittingCard_eq_alpha_two {N : ℕ} (hN : 2 ≤ N) :
    minRectHittingCard N = alpha 2 N := by
  apply le_antisymm
  · obtain ⟨A, h01, hA, hcnt⟩ := exists_isZeroOneMatrix_onesCount_eq_alpha (by omega) hN
    have hhit : HitsAllRects2D (supportGrid2D A) := by
      rw [hitsAllRects2D_iff_hasNoZeroMinor_two, indicatorMatrix2D_supportGrid2D h01]; exact hA
    exact hhit.minRectHittingCard_le_card.trans_eq (by rw [card_supportGrid2D, hcnt])
  · obtain ⟨M, hM, hcard⟩ := exists_hitsAllRects2D_card_eq_minRectHittingCard N
    exact (alpha_le_onesCount (isZeroOneMatrix_indicatorMatrix2D M)
      ((hitsAllRects2D_iff_hasNoZeroMinor_two M).mp hM)).trans_eq
      (by rw [onesCount_indicatorMatrix2D, hcard])

/-- For $N \ge 2$, the order of `GridVertex N` equals $N^2 - \alpha(2, N)$. -/
theorem gridOrder2D_eq_sq_sub_alpha_two {N : ℕ} (hN : 2 ≤ N) :
    gridOrder2D N = N ^ 2 - alpha 2 N := by
  have := gridOrder2D_le_sq N; have := minRectHittingCard_def N
  have := minRectHittingCard_eq_alpha_two hN; omega

/-- Minimum number of vertices needed to hit all rectangles in `GridVertex 3`. -/
@[simp] theorem minRectHittingCard_three : minRectHittingCard 3 = 3 := by
  rw [minRectHittingCard_eq_alpha_two (by decide),
    alpha_eq_two_mul_sub_add_one (by decide) (by decide) (by decide)]
/-- The order of the $3 \times 3$ lattice grid is $6$. -/
@[simp] theorem gridOrder2D_three : gridOrder2D 3 = 6 := by
  rw [gridOrder2D_eq_sq_sub_alpha_two (by decide),
    alpha_eq_two_mul_sub_add_one (by decide) (by decide) (by decide)]; decide

/-- Every $3$-element rectangle-hitting set in `GridVertex 3` has indicator matrix row-and-column
equivalent to the $3 \times 3$ identity matrix `diagOnesMatrix 3 3`. -/
theorem rowColEquiv_diagOnesMatrix_of_hitsAllRects2D_three {M : Finset (GridVertex 3)}
    (hM : HitsAllRects2D M) (hcard : #M = 3) :
    RowColEquiv (indicatorMatrix2D M) (diagOnesMatrix 3 3) :=
  rowColEquiv_diagOnesMatrix_of_onesCount_eq (k := 2) (n := 3) (by decide) (by decide) (by decide)
    (isZeroOneMatrix_indicatorMatrix2D M) ((hitsAllRects2D_iff_hasNoZeroMinor_two M).mp hM)
    (by rw [onesCount_indicatorMatrix2D, hcard])
private lemma ite_one_zero_eq_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then (1 : ℕ) else 0) = if Q then 1 else 0) : P ↔ Q := by split_ifs at h <;> simp_all

/-- Every $3$-element rectangle-hitting set in `GridVertex 3` is the graph of a permutation of
`Fin 3`, so each row and each column contains a unique marked vertex. -/
theorem exists_perm_of_hitsAllRects2D_three {M : Finset (GridVertex 3)}
    (hM : HitsAllRects2D M) (hcard : #M = 3) :
    ∃ σ : Equiv.Perm (Fin 3), M = Finset.univ.image (fun i ↦ (i, σ i)) := by
  obtain ⟨σ₁, τ₁, hsub⟩ := rowColEquiv_diagOnesMatrix_of_hitsAllRects2D_three hM hcard
  refine ⟨σ₁.symm.trans τ₁, ?_⟩; ext ⟨i, j⟩
  have hentry := congrFun (congrFun hsub (σ₁.symm i)) (τ₁.symm j)
  simp only [diagOnesMatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    indicatorMatrix2D_apply] at hentry
  have hiff := (ite_one_zero_eq_iff hentry).symm
  rw [and_iff_right (σ₁.symm i).2, Fin.val_inj] at hiff; rw [hiff, Finset.mem_image]
  constructor
  · intro h; exact ⟨i, Finset.mem_univ i, Prod.ext rfl (by simpa using congrArg τ₁ h)⟩
  · rintro ⟨a, -, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp

/-- Minimum number of vertices needed to hit all rectangles in `GridVertex 4`. -/
@[simp] theorem minRectHittingCard_four : minRectHittingCard 4 = 7 := by
  rw [minRectHittingCard_eq_alpha_two (by decide)]; exact alpha_even_mid (k := 2) (by decide)
/-- The order of the $4 \times 4$ lattice grid is $9$. -/
@[simp] theorem gridOrder2D_four : gridOrder2D 4 = 9 := by
  rw [gridOrder2D_eq_sq_sub_alpha_two (by decide)]
  have h : alpha 2 4 = 7 := alpha_even_mid (k := 2) (by decide); omega
/-- Every $7$-element rectangle-hitting set in `GridVertex 4` has indicator matrix row-and-column
equivalent to `evenMidMatrix 2`. -/
theorem rowColEquiv_evenMidMatrix_of_hitsAllRects2D_four {M : Finset (GridVertex 4)}
    (hM : HitsAllRects2D M) (hcard : #M = 7) :
    RowColEquiv (indicatorMatrix2D M) (evenMidMatrix 2) :=
  rowColEquiv_evenMidMatrix_of_onesCount_eq (k := 2) (by decide)
    (isZeroOneMatrix_indicatorMatrix2D M) ((hitsAllRects2D_iff_hasNoZeroMinor_two M).mp hM)
    (by rw [onesCount_indicatorMatrix2D, hcard])

private lemma card_filter_fst_eq_rowSum {N : ℕ} (M : Finset (GridVertex N)) (i : Fin N) :
    #(M.filter (fun p ↦ p.1 = i)) = rowSum (indicatorMatrix2D M) i := by
  rw [rowSum_eq_card_filter (isZeroOneMatrix_indicatorMatrix2D M) i]
  have himg : M.filter (fun p ↦ p.1 = i) =
      (Finset.univ.filter fun j : Fin N ↦ indicatorMatrix2D M i j = 1).image (fun j ↦ (i, j)) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      indicatorMatrix2D_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not, Prod.mk.injEq]
    exact ⟨fun ⟨hm, rfl⟩ ↦ ⟨v, hm, rfl, rfl⟩, fun ⟨_, hm, hu, rfl⟩ ↦ ⟨hu ▸ hm, hu.symm⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
private lemma card_filter_snd_eq_colSum {N : ℕ} (M : Finset (GridVertex N)) (j : Fin N) :
    #(M.filter (fun p ↦ p.2 = j)) = colSum (indicatorMatrix2D M) j := by
  rw [colSum_eq_card_filter (isZeroOneMatrix_indicatorMatrix2D M) j]
  have himg : M.filter (fun p ↦ p.2 = j) =
      (Finset.univ.filter fun i : Fin N ↦ indicatorMatrix2D M i j = 1).image (fun i ↦ (i, j)) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      indicatorMatrix2D_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not, Prod.mk.injEq]
    exact ⟨fun ⟨hm, rfl⟩ ↦ ⟨u, hm, rfl, rfl⟩, fun ⟨_, hm, rfl, hv⟩ ↦ ⟨hv ▸ hm, hv.symm⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
private lemma evenMidMatrix_two_rowSum_bounds :
    ∀ u : Fin 4, 1 ≤ rowSum (evenMidMatrix 2) u ∧ rowSum (evenMidMatrix 2) u ≤ 2 := by decide
private lemma evenMidMatrix_two_colSum_bounds :
    ∀ v : Fin 4, 1 ≤ colSum (evenMidMatrix 2) v ∧ colSum (evenMidMatrix 2) v ≤ 2 := by decide

/-- In any $7$-element rectangle-hitting set `M` of `GridVertex 4`, every row contains either $1$
or $2$ vertices of `M`. -/
theorem row_card_bounds_of_hitsAllRects2D_four {M : Finset (GridVertex 4)}
    (hM : HitsAllRects2D M) (hcard : #M = 7) (i : Fin 4) :
    1 ≤ #(M.filter (fun p ↦ p.1 = i)) ∧ #(M.filter (fun p ↦ p.1 = i)) ≤ 2 := by
  obtain ⟨σ, τ, hsub⟩ := rowColEquiv_evenMidMatrix_of_hitsAllRects2D_four hM hcard
  have hrow : rowSum (evenMidMatrix 2) (σ.symm i) = rowSum (indicatorMatrix2D M) i := by
    rw [hsub, rowSum_submatrix_perm, Equiv.apply_symm_apply]
  rw [card_filter_fst_eq_rowSum, ← hrow]; exact evenMidMatrix_two_rowSum_bounds (σ.symm i)

/-- In any $7$-element rectangle-hitting set `M` of `GridVertex 4`, every column contains either $1$
or $2$ vertices of `M`. -/
theorem col_card_bounds_of_hitsAllRects2D_four {M : Finset (GridVertex 4)}
    (hM : HitsAllRects2D M) (hcard : #M = 7) (j : Fin 4) :
    1 ≤ #(M.filter (fun p ↦ p.2 = j)) ∧ #(M.filter (fun p ↦ p.2 = j)) ≤ 2 := by
  obtain ⟨σ, τ, hsub⟩ := rowColEquiv_evenMidMatrix_of_hitsAllRects2D_four hM hcard
  have hcol : colSum (evenMidMatrix 2) (τ.symm j) = colSum (indicatorMatrix2D M) j := by
    rw [hsub, colSum_submatrix_perm, Equiv.apply_symm_apply]
  rw [card_filter_snd_eq_colSum, ← hcol]; exact evenMidMatrix_two_colSum_bounds (τ.symm j)

/-! ### 2. Projected Dot Counts and the $3 \times 3 \times 3$ Lattice Cube -/

/-- Number of marked vertices of `M` in `CubeVertex 3` whose projection along axis `a` lies in `R`
(counted with multiplicity across the three layers). -/
def rectDotCount (a : Axis) (R : Finset (GridVertex 3)) (M : Finset (CubeVertex 3)) : ℕ :=
  #(M.filter (fun p ↦ projAlongAxis a p ∈ R))
theorem rectDotCount_def (a : Axis) (R : Finset (GridVertex 3)) (M : Finset (CubeVertex 3)) :
    rectDotCount a R M = #(M.filter (fun p ↦ projAlongAxis a p ∈ R)) := rfl

/-- `rectDotCount a R M = 0` if and only if `R` is disjoint from the full side diagram of `M` along
axis `a`. -/
theorem rectDotCount_eq_zero_iff (a : Axis) (R : Finset (GridVertex 3))
    (M : Finset (CubeVertex 3)) : rectDotCount a R M = 0 ↔ R ∩ sideDiagram a Finset.univ M = ∅ := by
  rw [rectDotCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.eq_empty_iff_forall_notMem]; constructor
  · intro h q hq; rw [Finset.mem_inter, mem_sideDiagram] at hq
    obtain ⟨t, -, ht⟩ := hq.2; exact h ht (by simpa using hq.1)
  · intro h p hp hpR; exact h (projAlongAxis a p) (Finset.mem_inter.mpr ⟨hpR, mem_sideDiagram.mpr
      ⟨coord a p, Finset.mem_univ _, by simpa using hp⟩⟩)

/-- Every rectangle `R` in any side view of `CubeVertex 3` receives at least $2$ projected marked
points from any box-hitting set `M`. -/
theorem two_le_rectDotCount_of_hitsAllBoxes3D (a : Axis) {R : Finset (GridVertex 3)}
    (hR : IsRect2D R) {M : Finset (CubeVertex 3)} (hM : HitsAllBoxes3D M) :
    2 ≤ rectDotCount a R M := by
  by_contra! hlt; let F := M.filter (fun p ↦ projAlongAxis a p ∈ R)
  have hL : #(F.image (coord a)) ≤ 1 := Finset.card_image_le.trans (Nat.lt_succ_iff.mp hlt)
  have hcomp : 1 < #(Finset.univ \ F.image (coord a)) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp hcomp
  have hside := (hitsAllBoxes3D_iff_pairSideDiagram_of_axis a M).mp hM t₁ t₂ hne
  obtain ⟨q, hq⟩ := hitsAllRects2D_iff.mp hside R hR
  rw [Finset.mem_inter, mem_pairSideDiagram] at hq; rcases hq.2 with h₁ | h₂
  · exact (Finset.mem_sdiff.mp ht₁).2 (Finset.mem_image.mpr
      ⟨liftAlongAxis a t₁ q, Finset.mem_filter.mpr ⟨h₁, by simpa using hq.1⟩,
        coord_liftAlongAxis a t₁ q⟩)
  · exact (Finset.mem_sdiff.mp ht₂).2 (Finset.mem_image.mpr
      ⟨liftAlongAxis a t₂ q, Finset.mem_filter.mpr ⟨h₂, by simpa using hq.1⟩,
        coord_liftAlongAxis a t₂ q⟩)

private lemma rectDotCount_le_add_card_sdiff (a : Axis) (R : Finset (GridVertex 3))
    {M₀ M : Finset (CubeVertex 3)} : rectDotCount a R M ≤ rectDotCount a R M₀ + #(M \ M₀) := by
  have hinc : M.filter (fun p ↦ projAlongAxis a p ∈ R) ⊆
      M₀.filter (fun p ↦ projAlongAxis a p ∈ R) ∪ (M \ M₀) := fun p hp ↦ by
    rw [Finset.mem_filter] at hp; by_cases hp₀ : p ∈ M₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp₀, hp.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp.1, hp₀⟩)
  exact (Finset.card_le_card hinc).trans (Finset.card_union_le _ _)
/-- If `M₀ ⊆ M`, `M` hits all boxes in `CubeVertex 3`, and a rectangle `R` contains only $1$ dot
from `M₀`, then `M` contains at least $1$ additional vertex outside `M₀` (so `#M₀ + 1 ≤ #M`). -/
theorem one_le_card_sdiff_of_rectDotCount_eq_one {a : Axis} {R : Finset (GridVertex 3)}
    (hR : IsRect2D R) {M₀ M : Finset (CubeVertex 3)} (hsub : M₀ ⊆ M)
    (hM : HitsAllBoxes3D M) (hdot : rectDotCount a R M₀ = 1) : 1 ≤ #(M \ M₀) ∧ #M₀ + 1 ≤ #M := by
  have := two_le_rectDotCount_of_hitsAllBoxes3D a hR hM
  have := rectDotCount_le_add_card_sdiff a R (M₀ := M₀) (M := M)
  have := Finset.card_sdiff_add_card_eq_card hsub; omega
/-- If `M₀ ⊆ M`, `M` hits all boxes in `CubeVertex 3`, and a rectangle `R` is unmarked by `M₀`
(`rectDotCount a R M₀ = 0`), then `M` contains at least $2$ additional vertices outside `M₀`
(so `#M₀ + 2 ≤ #M`). -/
theorem two_le_card_sdiff_of_rectDotCount_eq_zero {a : Axis} {R : Finset (GridVertex 3)}
    (hR : IsRect2D R) {M₀ M : Finset (CubeVertex 3)} (hsub : M₀ ⊆ M)
    (hM : HitsAllBoxes3D M) (hdot : rectDotCount a R M₀ = 0) : 2 ≤ #(M \ M₀) ∧ #M₀ + 2 ≤ #M := by
  have := two_le_rectDotCount_of_hitsAllBoxes3D a hR hM
  have := rectDotCount_le_add_card_sdiff a R (M₀ := M₀) (M := M)
  have := Finset.card_sdiff_add_card_eq_card hsub; omega

/-- Canonical $5$-element box-hitting set in `CubeVertex 3`. -/
def hitting3Canonical : Finset (CubeVertex 3) :=
  {(0, (0, 0)), (0, (1, 1)), (1, (0, 1)), (1, (1, 0)), (2, (2, 2))}
/-- Canonical $22$-element box-free configuration in `CubeVertex 3`. -/
def config3Canonical : Finset (CubeVertex 3) := hitting3Canonicalᶜ
@[simp] theorem card_hitting3Canonical : #hitting3Canonical = 5 := by decide
@[simp] theorem card_config3Canonical : #config3Canonical = 22 := by decide

private lemma pairSideDiagram_comm {N : ℕ} (a : Axis) (t₁ t₂ : Fin N)
    (M : Finset (CubeVertex N)) : pairSideDiagram a t₂ t₁ M = pairSideDiagram a t₁ t₂ M := by
  ext q; simp [or_comm]
private def pairs3 : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 2)]
private lemma mem_pairs3_of_lt : ∀ i₁ i₂ : Fin 3, i₁ < i₂ → (i₁, i₂) ∈ pairs3 := by
  refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;> decide
private def hitsAllBoxes3Bool (M : Finset (CubeVertex 3)) : Bool :=
  pairs3.all fun p ↦ pairs3.all fun q ↦ pairs3.all fun r ↦
    decide ((p.1, q.1, r.1) ∈ M) || decide ((p.1, q.1, r.2) ∈ M) ||
    decide ((p.1, q.2, r.1) ∈ M) || decide ((p.1, q.2, r.2) ∈ M) ||
    decide ((p.2, q.1, r.1) ∈ M) || decide ((p.2, q.1, r.2) ∈ M) ||
    decide ((p.2, q.2, r.1) ∈ M) || decide ((p.2, q.2, r.2) ∈ M)
private lemma hitsAllBoxes3D_of_bool {M : Finset (CubeVertex 3)}
    (hb : hitsAllBoxes3Bool M = true) : HitsAllBoxes3D M := by
  rw [hitsAllBoxes3D_iff]; intro B hB
  obtain ⟨i₁, i₂, j₁, j₂, k₁, k₂, hi, hj, hk, rfl⟩ := isBox3D_iff.mp hB
  let pi := orderPair i₁ i₂; let pj := orderPair j₁ j₂; let pk := orderPair k₁ k₂
  have hbox : boxCorners pi.1 pi.2 pj.1 pj.2 pk.1 pk.2 = boxCorners i₁ i₂ j₁ j₂ k₁ k₂ := by
    ext x; simp [mem_boxCorners, pi, pj, pk, orderPair_mem_iff]
  rw [← hbox]; simp only [hitsAllBoxes3Bool, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hb
  rcases hb pi (mem_pairs3_of_lt _ _ (orderPair_lt hi))
    pj (mem_pairs3_of_lt _ _ (orderPair_lt hj))
    pk (mem_pairs3_of_lt _ _ (orderPair_lt hk)) with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
    exact ⟨_, Finset.mem_inter.mpr ⟨by simp, h⟩⟩

/-- `hitting3Canonical` meets every axis-aligned rectangular box in `CubeVertex 3`. -/
theorem hitsAllBoxes3D_hitting3Canonical : HitsAllBoxes3D hitting3Canonical :=
  hitsAllBoxes3D_of_bool (by decide)
/-- `config3Canonical` is box-free in `CubeVertex 3`. -/
theorem isBoxFree3D_config3Canonical : IsBoxFree3D config3Canonical :=
  isBoxFree3D_compl_iff.mpr hitsAllBoxes3D_hitting3Canonical
/-- Every box-hitting set in `CubeVertex 3` has cardinality at least $5$. -/
theorem five_le_card_of_hitsAllBoxes3D_three {M : Finset (CubeVertex 3)}
    (hM : HitsAllBoxes3D M) : 5 ≤ #M := by
  have hsum : #M = #(M ∩ layer .z 0) + #(M ∩ layer .z 1) + #(M ∩ layer .z 2) := by
    rw [card_eq_sum_card_inter_layer .z M, Fin.sum_univ_three]
  have h01 := minRectHittingCard_le_add_card_inter_layer_of_hitsAllBoxes3D hM .z
    (by decide : (0 : Fin 3) ≠ 1)
  have h02 := minRectHittingCard_le_add_card_inter_layer_of_hitsAllBoxes3D hM .z
    (by decide : (0 : Fin 3) ≠ 2)
  have h12 := minRectHittingCard_le_add_card_inter_layer_of_hitsAllBoxes3D hM .z
    (by decide : (1 : Fin 3) ≠ 2)
  rw [minRectHittingCard_three] at h01 h02 h12; omega
/-- Minimum number of vertices that must be removed from `CubeVertex 3` to hit every box is $5$. -/
@[simp] theorem minBoxHittingCard_three : minBoxHittingCard 3 = 5 := by
  apply le_antisymm
  · exact hitsAllBoxes3D_hitting3Canonical.minBoxHittingCard_le_card.trans_eq card_hitting3Canonical
  · obtain ⟨M, hM, hcard⟩ := exists_hitsAllBoxes3D_card_eq_minBoxHittingCard 3
    exact hcard ▸ five_le_card_of_hitsAllBoxes3D_three hM
/-- The order of the $3 \times 3 \times 3$ lattice cube is $22$. -/
@[simp] theorem cubeOrder_three : cubeOrder 3 = 22 := by
  have h := cubeOrder_add_minBoxHittingCard 3; rw [minBoxHittingCard_three] at h; omega
/-- `config3Canonical` is a maximum box-free configuration in `CubeVertex 3`. -/
theorem isConfiguration3D_config3Canonical : IsConfiguration3D config3Canonical :=
  isConfiguration3D_iff.mpr ⟨isBoxFree3D_config3Canonical,
    by rw [card_config3Canonical, cubeOrder_three]⟩

/-! #### Symmetry Helpers on Z-Slices -/

private lemma HittingEquiv.hitsAllBoxes3D {N : ℕ} {M₁ M₂ : Finset (CubeVertex N)}
    (h : HittingEquiv M₁ M₂) (h₁ : HitsAllBoxes3D M₁) : HitsAllBoxes3D M₂ := by
  have hc : ConfigEquiv (M₁ᶜ) (M₂ᶜ) := configEquiv_compl_iff.mpr h
  simpa using hc.hitsAllBoxes3D_compl (by simpa using h₁)
private lemma HittingEquiv.card_eq {N : ℕ} {M₁ M₂ : Finset (CubeVertex N)}
    (h : HittingEquiv M₁ M₂) : #M₁ = #M₂ := by
  rcases hittingEquiv_iff.mp h with ⟨g, -, rfl⟩; exact (Finset.card_map _).symm
private lemma mem_sideDiagram_z_singleton {N : ℕ} {M : Finset (CubeVertex N)} {k : Fin N}
    {q : GridVertex N} : q ∈ sideDiagram .z {k} M ↔ (q.1, q.2, k) ∈ M := by
  have hz : liftAlongAxis .z k q = (q.1, q.2, k) := rfl
  simp [hz]
private lemma ext_sideDiagram_z {N : ℕ} {M₁ M₂ : Finset (CubeVertex N)}
    (h : ∀ k : Fin N, sideDiagram .z {k} M₁ = sideDiagram .z {k} M₂) : M₁ = M₂ := by
  ext ⟨i, j, k⟩
  exact (mem_sideDiagram_z_singleton.symm.trans (Finset.ext_iff.mp (h k) (i, j))).trans
    mem_sideDiagram_z_singleton
private lemma pairSideDiagram_z_eq_union {N : ℕ} (k₁ k₂ : Fin N) (M : Finset (CubeVertex N)) :
    pairSideDiagram .z k₁ k₂ M = sideDiagram .z {k₁} M ∪ sideDiagram .z {k₂} M := by
  ext q; simp [mem_pairSideDiagram]
private lemma card_sideDiagram_z_singleton {N : ℕ} (M : Finset (CubeVertex N)) (k : Fin N) :
    #(sideDiagram .z {k} M) = #(M ∩ layer .z k) := by
  have himg : M ∩ layer .z k =
      (sideDiagram .z {k} M).image (fun q : GridVertex N ↦ (q.1, q.2, k)) := by
    ext ⟨i, j, k'⟩
    simp only [Finset.mem_inter, mem_layer, coord_z, Finset.mem_image, mem_sideDiagram_z_singleton,
      Prod.mk.injEq]
    exact ⟨fun ⟨hm, hk⟩ ↦ ⟨(i, j), hk ▸ hm, rfl, rfl, hk.symm⟩,
      fun ⟨⟨_, _⟩, hm, rfl, rfl, hk⟩ ↦ ⟨hk ▸ hm, hk.symm⟩⟩
  rw [himg, Finset.card_image_of_injective _
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)]
private lemma sideDiagram_z_map_coordPerm_z {N : ℕ} (M : Finset (CubeVertex N))
    (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    sideDiagram .z {k} (M.map (coordPerm .z σ).toEmbedding) = sideDiagram .z {σ.symm k} M := by
  ext ⟨i, j⟩; simp only [mem_sideDiagram_z_singleton, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨⟨_, _, _⟩, hp, heq⟩ ↦ by
      simp only [coordPerm_z_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩; simpa using hp,
    fun hp ↦ ⟨(i, j, σ.symm k), hp, by simp⟩⟩
private lemma sideDiagram_z_map_coordPerm_xy {N : ℕ} (M : Finset (CubeVertex N))
    (σx σy : Equiv.Perm (Fin N)) (k : Fin N) :
    sideDiagram .z {k} (M.map (coordPerm .x σx * coordPerm .y σy).toEmbedding) =
      (sideDiagram .z {k} M).map (Equiv.prodCongr σx σy).toEmbedding := by
  ext ⟨i, j⟩; simp only [mem_sideDiagram_z_singleton, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.Perm.coe_mul, Function.comp_apply, Equiv.prodCongr_apply]
  exact ⟨fun ⟨⟨i', j', _⟩, hp, heq⟩ ↦ by
      simp only [coordPerm_y_apply, coordPerm_x_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨(i', j'), hp, rfl⟩,
    fun ⟨⟨i', j'⟩, hp, heq⟩ ↦ by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨(i', j', k), hp, rfl⟩⟩
private lemma perm3_fix_two : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 →
    (Finset.univ.image (fun i : Fin 3 ↦ (i, σ i))).erase (2, 2) = {(0, 0), (1, 1)} ∨
      (Finset.univ.image (fun i : Fin 3 ↦ (i, σ i))).erase (2, 2) = {(0, 1), (1, 0)} := by decide
private lemma two_slice_three_choice {L : Finset (GridVertex 3)} (hcard : #L = 2)
    (hhit : HitsAllRects2D (L ∪ {(2, 2)})) : L = {(0, 0), (1, 1)} ∨ L = {(0, 1), (1, 0)} := by
  have hge := hhit.minRectHittingCard_le_card; rw [minRectHittingCard_three] at hge
  have hle : #(L ∪ {(2, 2)}) ≤ 3 := (Finset.card_union_le L {(2, 2)}).trans (by simp [hcard])
  have hu3 : #(L ∪ {(2, 2)}) = 3 := by omega
  have hnot22 : ((2 : Fin 3), (2 : Fin 3)) ∉ L := fun hmem ↦ by
    have hsub : L ∪ {(2, 2)} = L := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem)
    rw [hsub, hcard] at hu3; omega
  obtain ⟨σ, hσ⟩ := exists_perm_of_hitsAllRects2D_three hhit hu3
  have h22_mem : ((2 : Fin 3), (2 : Fin 3)) ∈ Finset.univ.image (fun i : Fin 3 ↦ (i, σ i)) :=
    hσ ▸ Finset.mem_union_right L (Finset.mem_singleton_self _)
  obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp h22_mem; rcases Prod.mk.inj hi' with ⟨rfl, hσ2⟩
  have hL_eq : L = (Finset.univ.image (fun i : Fin 3 ↦ (i, σ i))).erase (2, 2) := by
    rw [← hσ]; ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun hx ↦ ⟨fun h ↦ hnot22 (h ▸ hx), Or.inl hx⟩, fun ⟨hne, hx⟩ ↦ hx.resolve_right hne⟩
  exact hL_eq ▸ perm3_fix_two σ hσ2

/-- Every $5$-element box-hitting set in `CubeVertex 3` is equivalent under `cubeSymmGroup 3` to
`hitting3Canonical`. -/
theorem hittingEquiv_hitting3Canonical_of_card_eq_five {M : Finset (CubeVertex 3)}
    (hM : HitsAllBoxes3D M) (hcard : #M = 5) : HittingEquiv M hitting3Canonical := by
  have hsum : #(M ∩ layer .z 0) + #(M ∩ layer .z 1) + #(M ∩ layer .z 2) = 5 := by
    have h := card_eq_sum_card_inter_layer .z M; rw [Fin.sum_univ_three, hcard] at h; exact h.symm
  have h01 := minRectHittingCard_le_add_card_inter_layer_of_hitsAllBoxes3D hM .z
    (by decide : (0 : Fin 3) ≠ 1)
  have h02 := minRectHittingCard_le_add_card_inter_layer_of_hitsAllBoxes3D hM .z
    (by decide : (0 : Fin 3) ≠ 2)
  have h12 := minRectHittingCard_le_add_card_inter_layer_of_hitsAllBoxes3D hM .z
    (by decide : (1 : Fin 3) ≠ 2)
  rw [minRectHittingCard_three] at h01 h02 h12
  have hex : ∃ t₀ : Fin 3, #(M ∩ layer .z t₀) = 1 ∧
      ∀ t : Fin 3, t ≠ t₀ → #(M ∩ layer .z t) = 2 := by
    have hcases : (#(M ∩ layer .z 0) = 1 ∧ #(M ∩ layer .z 1) = 2 ∧ #(M ∩ layer .z 2) = 2) ∨
        (#(M ∩ layer .z 0) = 2 ∧ #(M ∩ layer .z 1) = 1 ∧ #(M ∩ layer .z 2) = 2) ∨
        (#(M ∩ layer .z 0) = 2 ∧ #(M ∩ layer .z 1) = 2 ∧ #(M ∩ layer .z 2) = 1) := by omega
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact ⟨0, ha, fin3_all (fun h ↦ absurd rfl h) (fun _ ↦ hb) (fun _ ↦ hc)⟩
    · exact ⟨1, hb, fin3_all (fun _ ↦ ha) (fun h ↦ absurd rfl h) (fun _ ↦ hc)⟩
    · exact ⟨2, hc, fin3_all (fun _ ↦ ha) (fun _ ↦ hb) (fun h ↦ absurd rfl h)⟩
  obtain ⟨t₀, ht₀1, ht₀2⟩ := hex
  let M₁ := M.map (layerSwap .z t₀ 2).toEmbedding
  have heq₁ : HittingEquiv M M₁ :=
    hittingEquiv_iff.mpr ⟨layerSwap .z t₀ 2, layerSwap_mem_cubeSymmGroup .z t₀ 2, rfl⟩
  have hM₁ : HitsAllBoxes3D M₁ := heq₁.hitsAllBoxes3D hM
  have hL₂_M₁ : #(sideDiagram .z {2} M₁) = 1 := by
    dsimp only [M₁]; rw [layerSwap_def, sideDiagram_z_map_coordPerm_z, Equiv.symm_swap,
      Equiv.swap_apply_right, card_sideDiagram_z_singleton, ht₀1]
  have hLt_M₁ : ∀ t : Fin 3, t ≠ 2 → #(sideDiagram .z {t} M₁) = 2 := fun t ht ↦ by
    dsimp only [M₁]; rw [layerSwap_def, sideDiagram_z_map_coordPerm_z, Equiv.symm_swap,
      card_sideDiagram_z_singleton]
    exact ht₀2 _ (fun h ↦ ht ((Equiv.swap t₀ 2).injective
      (h.trans (Equiv.swap_apply_right t₀ 2).symm)))
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := Finset.card_eq_one.mp hL₂_M₁
  let g₂ := coordPerm .x (Equiv.swap i₀ 2) * coordPerm .y (Equiv.swap j₀ 2)
  have hg₂_mem : g₂ ∈ cubeSymmGroup 3 :=
    (cubeSymmGroup 3).mul_mem (coordPerm_mem_cubeSymmGroup .x _) (coordPerm_mem_cubeSymmGroup .y _)
  let M₂ := M₁.map g₂.toEmbedding
  have heq₂ : HittingEquiv M M₂ := heq₁.trans (hittingEquiv_iff.mpr ⟨g₂, hg₂_mem, rfl⟩)
  have hM₂ : HitsAllBoxes3D M₂ := heq₂.hitsAllBoxes3D hM
  have hL₂ : sideDiagram .z {2} M₂ = {(2, 2)} := by
    dsimp only [M₂, g₂]; rw [sideDiagram_z_map_coordPerm_xy, hij₀]; simp
  have hLt_card : ∀ t : Fin 3, t ≠ 2 → #(sideDiagram .z {t} M₂) = 2 := fun t ht ↦ by
    dsimp only [M₂, g₂]; rw [sideDiagram_z_map_coordPerm_xy, Finset.card_map, hLt_M₁ t ht]
  have hhit_t2 : ∀ t : Fin 3, t ≠ 2 → HitsAllRects2D (sideDiagram .z {t} M₂ ∪ {(2, 2)}) :=
    fun t ht ↦ by
      rw [← hL₂, ← pairSideDiagram_z_eq_union]
      exact (hitsAllBoxes3D_iff_pairSideDiagram_of_axis .z M₂).mp hM₂ t 2 ht
  have hhit01 : HitsAllRects2D (sideDiagram .z {0} M₂ ∪ sideDiagram .z {1} M₂) := by
    rw [← pairSideDiagram_z_eq_union]
    exact (hitsAllBoxes3D_iff_pairSideDiagram_of_axis .z M₂).mp hM₂ 0 1 (by decide)
  have hne01 : sideDiagram .z {0} M₂ ≠ sideDiagram .z {1} M₂ := fun heq ↦ by
    have hge := hhit01.minRectHittingCard_le_card
    rw [heq, Finset.union_idempotent, hLt_card 1 (by decide), minRectHittingCard_three] at hge
    omega
  rcases two_slice_three_choice (hLt_card 0 (by decide)) (hhit_t2 0 (by decide)) with h0 | h0 <;>
    rcases two_slice_three_choice (hLt_card 1 (by decide)) (hhit_t2 1 (by decide)) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne01
  · have hM₂_eq : M₂ = hitting3Canonical :=
      ext_sideDiagram_z (fin3_all (by rw [h0]; decide) (by rw [h1]; decide) (by rw [hL₂]; decide))
    exact hM₂_eq ▸ heq₂
  · refine heq₂.trans (hittingEquiv_iff.mpr
      ⟨layerSwap .z 0 1, layerSwap_mem_cubeSymmGroup .z 0 1, ?_⟩)
    symm; apply ext_sideDiagram_z; refine fin3_all ?_ ?_ ?_
    · rw [layerSwap_def, sideDiagram_z_map_coordPerm_z, Equiv.symm_swap, Equiv.swap_apply_left, h1]
      decide
    · rw [layerSwap_def, sideDiagram_z_map_coordPerm_z, Equiv.symm_swap, Equiv.swap_apply_right, h0]
      decide
    · have hfix : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
      rw [layerSwap_def, sideDiagram_z_map_coordPerm_z, hfix, hL₂]; decide
  · exact absurd (h0.trans h1.symm) hne01

/-- Every configuration of the $3 \times 3 \times 3$ lattice cube is unique up to `ConfigEquiv`. -/
theorem configEquiv_of_isConfiguration3D_three {A₁ A₂ : Finset (CubeVertex 3)}
    (h₁ : IsConfiguration3D A₁) (h₂ : IsConfiguration3D A₂) : ConfigEquiv A₁ A₂ := by
  have h₁' : IsConfiguration3D (A₁ᶜᶜ) := by rwa [compl_compl]
  have h₂' : IsConfiguration3D (A₂ᶜᶜ) := by rwa [compl_compl]
  obtain ⟨hc₁, hcard₁⟩ := isConfiguration3D_compl_iff.mp h₁'
  obtain ⟨hc₂, hcard₂⟩ := isConfiguration3D_compl_iff.mp h₂'
  rw [minBoxHittingCard_three] at hcard₁ hcard₂; rw [← hittingEquiv_compl_iff]
  exact (hittingEquiv_hitting3Canonical_of_card_eq_five hc₁ hcard₁).trans
    (hittingEquiv_hitting3Canonical_of_card_eq_five hc₂ hcard₂).symm

/-! ### 3. The $4 \times 4 \times 4$ Lattice Cube: $15$-Point Counterexample, Order $49$, and
Uniqueness -/

private def pairs4 : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
private lemma mem_pairs4_of_lt : ∀ i₁ i₂ : Fin 4, i₁ < i₂ → (i₁, i₂) ∈ pairs4 := by
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> decide
private lemma ne_of_mem_pairs4 : ∀ a b : Fin 4, (a, b) ∈ pairs4 → a ≠ b := by
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> decide
private abbrev Grid4B := Fin 4 → Fin 4 → Bool
private def toGrid4B (M : Finset (GridVertex 4)) : Grid4B := fun i j ↦ decide ((i, j) ∈ M)
private lemma toGrid4B_injective {M₁ M₂ : Finset (GridVertex 4)}
    (h : toGrid4B M₁ = toGrid4B M₂) : M₁ = M₂ := by
  ext ⟨i, j⟩; simpa [toGrid4B] using congrFun (congrFun h i) j
private def orGrid4B (A B : Grid4B) : Grid4B := fun i j ↦ A i j || B i j
private lemma toGrid4B_union (M₁ M₂ : Finset (GridVertex 4)) :
    toGrid4B (M₁ ∪ M₂) = orGrid4B (toGrid4B M₁) (toGrid4B M₂) := by
  ext i j; simp [toGrid4B, orGrid4B]
private def hitsRects4B (A : Grid4B) : Bool :=
  pairs4.all fun p ↦ pairs4.all fun q ↦ A p.1 q.1 || A p.1 q.2 || A p.2 q.1 || A p.2 q.2
private def hitsAllRects4Bool (M : Finset (GridVertex 4)) : Bool := hitsRects4B (toGrid4B M)
private lemma hitsAllRects2D_iff_bool4 (M : Finset (GridVertex 4)) :
    HitsAllRects2D M ↔ hitsAllRects4Bool M = true := by
  rw [hitsAllRects2D_iff]; constructor
  · intro hM
    simp only [hitsAllRects4Bool, hitsRects4B, toGrid4B, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    intro ⟨a, b⟩ hp ⟨c, d⟩ hq
    obtain ⟨⟨u, v⟩, huv⟩ := hM (rectCorners a b c d)
      (isRect2D_iff.mpr ⟨a, b, c, d, ne_of_mem_pairs4 a b hp, ne_of_mem_pairs4 c d hq, rfl⟩)
    rw [Finset.mem_inter, mem_rectCorners] at huv
    rcases huv.1 with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [huv.2]
  · intro hb R hR; obtain ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩ := isRect2D_iff.mp hR
    let pi := orderPair i₁ i₂; let pj := orderPair j₁ j₂
    have hrect : rectCorners pi.1 pi.2 pj.1 pj.2 = rectCorners i₁ i₂ j₁ j₂ := by
      ext x; simp [mem_rectCorners, pi, pj, orderPair_mem_iff]
    rw [← hrect]; simp only [hitsAllRects4Bool, hitsRects4B, toGrid4B, List.all_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb pi (mem_pairs4_of_lt _ _ (orderPair_lt hi))
      pj (mem_pairs4_of_lt _ _ (orderPair_lt hj)) with ((h | h) | h) | h <;>
      exact ⟨_, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
private def hitsAllBoxes4Bool (M : Finset (CubeVertex 4)) : Bool :=
  pairs4.all fun r ↦ hitsAllRects4Bool (pairSideDiagram .z r.1 r.2 M)
private lemma hitsAllBoxes3D_of_bool4 {M : Finset (CubeVertex 4)}
    (hb : hitsAllBoxes4Bool M = true) : HitsAllBoxes3D M := by
  rw [hitsAllBoxes3D_iff_pairSideDiagram_of_axis .z]; intro t₁ t₂ ht
  simp only [hitsAllBoxes4Bool, List.all_eq_true] at hb
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact (hitsAllRects2D_iff_bool4 _).mpr (hb (t₁, t₂) (mem_pairs4_of_lt _ _ hlt))
  · rw [pairSideDiagram_comm]
    exact (hitsAllRects2D_iff_bool4 _).mpr (hb (t₂, t₁) (mem_pairs4_of_lt _ _ hgt))

/-- Canonical $15$-element box-hitting set in `CubeVertex 4` with layer counts `(3, 4, 4, 4)`
along every coordinate axis. -/
def hitting4Canonical : Finset (CubeVertex 4) :=
  {(0, (1, 2)), (0, (2, 1)), (0, (3, 3)), (1, (0, 0)), (1, (1, 1)),
   (1, (2, 3)), (1, (3, 2)), (2, (0, 0)), (2, (1, 3)), (2, (2, 2)),
   (2, (3, 1)), (3, (0, 1)), (3, (0, 2)), (3, (1, 0)), (3, (2, 0))}
/-- Canonical $49$-element box-free configuration in `CubeVertex 4`. -/
def config4Canonical : Finset (CubeVertex 4) := hitting4Canonicalᶜ
@[simp] theorem card_hitting4Canonical : #hitting4Canonical = 15 := by decide
@[simp] theorem card_config4Canonical : #config4Canonical = 49 := by decide
/-- `hitting4Canonical` hits all $216$ axis-aligned rectangular boxes in `CubeVertex 4`. -/
theorem hitsAllBoxes3D_hitting4Canonical : HitsAllBoxes3D hitting4Canonical :=
  hitsAllBoxes3D_of_bool4 (by decide)
/-- `config4Canonical` is a $49$-vertex box-free subset of `CubeVertex 4`. -/
theorem isBoxFree3D_config4Canonical : IsBoxFree3D config4Canonical :=
  isBoxFree3D_compl_iff.mpr hitsAllBoxes3D_hitting4Canonical
/-- At most $15$ vertices need to be removed from `CubeVertex 4` to destroy every box. -/
theorem minBoxHittingCard_four_le_fifteen : minBoxHittingCard 4 ≤ 15 :=
  hitsAllBoxes3D_hitting4Canonical.minBoxHittingCard_le_card.trans_eq card_hitting4Canonical
/-- The order of the $4 \times 4 \times 4$ lattice cube is at least $49$. -/
theorem fortyNine_le_cubeOrder_four : 49 ≤ cubeOrder 4 :=
  card_config4Canonical ▸ isBoxFree3D_config4Canonical.card_le_cubeOrder
/-- Counterexample witness: `cubeOrder 4 ≠ 47`. -/
theorem cubeOrder_four_ne_47 : cubeOrder 4 ≠ 47 := by have := fortyNine_le_cubeOrder_four; omega
/-- Counterexample witness: `minBoxHittingCard 4 ≠ 17`. -/
theorem minBoxHittingCard_four_ne_17 : minBoxHittingCard 4 ≠ 17 := by
  have := minBoxHittingCard_four_le_fifteen; omega

private lemma layer_sum_and_pairs_four {M : Finset (CubeVertex 4)} (hM : HitsAllBoxes3D M)
    (a : Axis) :
    #M = #(M ∩ layer a 0) + #(M ∩ layer a 1) + #(M ∩ layer a 2) + #(M ∩ layer a 3) ∧
      7 ≤ #(M ∩ layer a 0) + #(M ∩ layer a 1) ∧ 7 ≤ #(M ∩ layer a 0) + #(M ∩ layer a 2) ∧
      7 ≤ #(M ∩ layer a 0) + #(M ∩ layer a 3) ∧ 7 ≤ #(M ∩ layer a 1) + #(M ∩ layer a 2) ∧
      7 ≤ #(M ∩ layer a 1) + #(M ∩ layer a 3) ∧ 7 ≤ #(M ∩ layer a 2) + #(M ∩ layer a 3) := by
  refine ⟨by rw [card_eq_sum_card_inter_layer a M, Fin.sum_univ_four], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simpa [minRectHittingCard_four] using
      minRectHittingCard_le_add_card_inter_layer_of_hitsAllBoxes3D hM a (by decide)

/-- Sub-regime lower bound: if a box-hitting set `M` in `CubeVertex 4` has at most $2$ vertices in
some layer `layer a t₀`, then `17 ≤ #M`. -/
theorem seventeen_le_card_of_hitsAllBoxes3D_of_layer_le_two {M : Finset (CubeVertex 4)}
    (hM : HitsAllBoxes3D M) {a : Axis} {t₀ : Fin 4} (ht₀ : #(M ∩ layer a t₀) ≤ 2) : 17 ≤ #M := by
  obtain ⟨hsum, h01, h02, h03, h12, h13, h23⟩ := layer_sum_and_pairs_four hM a
  exact fin4_all (P := fun k ↦ #(M ∩ layer a k) ≤ 2 → 17 ≤ #M)
    (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega) t₀ ht₀
/-- Sharp lower bound: every box-hitting set in `CubeVertex 4` has cardinality at least $15$. -/
theorem fifteen_le_card_of_hitsAllBoxes3D_four {M : Finset (CubeVertex 4)}
    (hM : HitsAllBoxes3D M) : 15 ≤ #M := by
  obtain ⟨hsum, h01, h02, h03, h12, h13, h23⟩ := layer_sum_and_pairs_four hM .z; omega

/-- Layer-profile characterization: in any $15$-element box-hitting set `M` of `CubeVertex 4`,
along each axis `a` there is a unique layer containing $3$ vertices of `M`, and each of the other
three layers contains $4$ vertices of `M`. -/
theorem exists_unique_layer_card_three_of_card_eq_15 {M : Finset (CubeVertex 4)}
    (hM : HitsAllBoxes3D M) (hcard : #M = 15) (a : Axis) :
    ∃! t₀ : Fin 4, #(M ∩ layer a t₀) = 3 ∧ ∀ t : Fin 4, t ≠ t₀ → #(M ∩ layer a t) = 4 := by
  obtain ⟨hsum, h01, h02, h03, h12, h13, h23⟩ := layer_sum_and_pairs_four hM a
  have hcases :
      (#(M ∩ layer a 0) = 3 ∧ #(M ∩ layer a 1) = 4 ∧ #(M ∩ layer a 2) = 4 ∧ #(M ∩ layer a 3) = 4) ∨
      (#(M ∩ layer a 0) = 4 ∧ #(M ∩ layer a 1) = 3 ∧ #(M ∩ layer a 2) = 4 ∧ #(M ∩ layer a 3) = 4) ∨
      (#(M ∩ layer a 0) = 4 ∧ #(M ∩ layer a 1) = 4 ∧ #(M ∩ layer a 2) = 3 ∧ #(M ∩ layer a 3) = 4) ∨
      (#(M ∩ layer a 0) = 4 ∧ #(M ∩ layer a 1) = 4 ∧ #(M ∩ layer a 2) = 4 ∧ #(M ∩ layer a 3) = 3) :=
    by omega
  rcases hcases with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · refine ⟨0, ⟨ha, fin4_all (fun h ↦ absurd rfl h) (fun _ ↦ hb) (fun _ ↦ hc) (fun _ ↦ hd)⟩, ?_⟩
    refine fin4_all (fun _ ↦ rfl) ?_ ?_ ?_ <;> intro ⟨h, _⟩ <;> omega
  · refine ⟨1, ⟨hb, fin4_all (fun _ ↦ ha) (fun h ↦ absurd rfl h) (fun _ ↦ hc) (fun _ ↦ hd)⟩, ?_⟩
    refine fin4_all ?_ (fun _ ↦ rfl) ?_ ?_ <;> intro ⟨h, _⟩ <;> omega
  · refine ⟨2, ⟨hc, fin4_all (fun _ ↦ ha) (fun _ ↦ hb) (fun h ↦ absurd rfl h) (fun _ ↦ hd)⟩, ?_⟩
    refine fin4_all ?_ ?_ (fun _ ↦ rfl) ?_ <;> intro ⟨h, _⟩ <;> omega
  · refine ⟨3, ⟨hd, fin4_all (fun _ ↦ ha) (fun _ ↦ hb) (fun _ ↦ hc) (fun h ↦ absurd rfl h)⟩, ?_⟩
    refine fin4_all ?_ ?_ ?_ (fun _ ↦ rfl) <;> intro ⟨h, _⟩ <;> omega

/-- Minimum number of vertices that must be removed from `CubeVertex 4` to hit every box is $15$. -/
@[simp] theorem minBoxHittingCard_four : minBoxHittingCard 4 = 15 := by
  apply le_antisymm minBoxHittingCard_four_le_fifteen
  obtain ⟨M, hM, hcard⟩ := exists_hitsAllBoxes3D_card_eq_minBoxHittingCard 4
  exact hcard ▸ fifteen_le_card_of_hitsAllBoxes3D_four hM
/-- The order of the $4 \times 4 \times 4$ lattice cube is $49$. -/
@[simp] theorem cubeOrder_four : cubeOrder 4 = 49 := by
  have h := cubeOrder_add_minBoxHittingCard 4; rw [minBoxHittingCard_four] at h; omega
/-- `config4Canonical` is a maximum box-free configuration in `CubeVertex 4`. -/
theorem isConfiguration3D_config4Canonical : IsConfiguration3D config4Canonical :=
  isConfiguration3D_iff.mpr ⟨isBoxFree3D_config4Canonical,
    by rw [card_config4Canonical, cubeOrder_four]⟩

/-! #### Uniqueness of $15$-Element Box-Hitting Sets in `CubeVertex 4` -/

private def stdDiag3 : Finset (GridVertex 4) := {(0, 0), (1, 1), (2, 2)}
private def compD₁ : Finset (GridVertex 4) := {(0, 1), (1, 2), (2, 0), (3, 3)}
private def compD₂ : Finset (GridVertex 4) := {(0, 2), (1, 0), (2, 1), (3, 3)}
private def compE₀ : Finset (GridVertex 4) := {(1, 3), (2, 3), (3, 1), (3, 2)}
private def compE₁ : Finset (GridVertex 4) := {(0, 3), (2, 3), (3, 0), (3, 2)}
private def compE₂ : Finset (GridVertex 4) := {(0, 3), (1, 3), (3, 0), (3, 1)}
private def compE (c : Fin 3) : Finset (GridVertex 4) :=
  match c with | 0 => compE₀ | 1 => compE₁ | 2 => compE₂
private def mkGrid4B (p₁ p₂ p₃ p₄ : GridVertex 4) : Grid4B := fun i j ↦
  (decide (i = p₁.1) && decide (j = p₁.2)) || (decide (i = p₂.1) && decide (j = p₂.2)) ||
  (decide (i = p₃.1) && decide (j = p₃.2)) || (decide (i = p₄.1) && decide (j = p₄.2))
private def stdDiag3B : Grid4B := fun i j ↦
  (decide (i = 0) && decide (j = 0)) || (decide (i = 1) && decide (j = 1)) ||
  (decide (i = 2) && decide (j = 2))
private lemma toGrid4B_stdDiag3 : toGrid4B stdDiag3 = stdDiag3B := by decide
private lemma toGrid4B_quad (p₁ p₂ p₃ p₄ : GridVertex 4) :
    toGrid4B {p₁, p₂, p₃, p₄} = mkGrid4B p₁ p₂ p₃ p₄ := by
  rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩; rcases p₃ with ⟨_, _⟩; rcases p₄ with ⟨_, _⟩
  ext i j; simp [toGrid4B, mkGrid4B, Bool.decide_and, Bool.or_assoc]
private def validElevenB : Fin 11 → Grid4B
  | 0 => mkGrid4B (0, 1) (1, 2) (2, 0) (3, 3) | 1 => mkGrid4B (0, 1) (1, 3) (3, 0) (3, 3)
  | 2 => mkGrid4B (0, 2) (1, 0) (2, 1) (3, 3) | 3 => mkGrid4B (0, 2) (2, 3) (3, 0) (3, 3)
  | 4 => mkGrid4B (0, 3) (1, 0) (3, 1) (3, 3) | 5 => mkGrid4B (0, 3) (1, 3) (3, 0) (3, 1)
  | 6 => mkGrid4B (0, 3) (2, 0) (3, 2) (3, 3) | 7 => mkGrid4B (0, 3) (2, 3) (3, 0) (3, 2)
  | 8 => mkGrid4B (1, 2) (2, 3) (3, 1) (3, 3) | 9 => mkGrid4B (1, 3) (2, 1) (3, 2) (3, 3)
  | 10 => mkGrid4B (1, 3) (2, 3) (3, 1) (3, 2)
private def validElevenFinset (u : Fin 11) : Finset (GridVertex 4) :=
  Finset.univ.filter (fun p ↦ validElevenB u p.1 p.2 = true)
private lemma toGrid4B_validElevenFinset (u : Fin 11) :
    toGrid4B (validElevenFinset u) = validElevenB u := by
  ext i j; simp [toGrid4B, validElevenFinset]
private lemma validElevenFinset_0 : validElevenFinset 0 = compD₁ := by decide
private lemma validElevenFinset_2 : validElevenFinset 2 = compD₂ := by decide
private lemma validElevenFinset_5 : validElevenFinset 5 = compE₂ := by decide
private lemma validElevenFinset_7 : validElevenFinset 7 = compE₁ := by decide
private lemma validElevenFinset_10 : validElevenFinset 10 = compE₀ := by decide
private def offDiagCol (i : Fin 4) (t : Fin 3) : Fin 4 :=
  if t.1 < i.1 then ⟨t.1, by omega⟩ else ⟨t.1 + 1, by omega⟩
private lemma exists_offDiagCol : ∀ i j : Fin 4, j ≠ i → ∃ t : Fin 3, offDiagCol i t = j := by
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> decide
private lemma mem_stdDiag3_of_ne_three : ∀ u : Fin 4, u ≠ 3 → (u, u) ∈ stdDiag3 := by
  refine fin4_all ?_ ?_ ?_ ?_ <;> decide
private def gridEqB (A B : Grid4B) : Bool :=
  (List.finRange 4).all fun i ↦ (List.finRange 4).all fun j ↦ decide (A i j = B i j)
private lemma eq_of_gridEqB {A B : Grid4B} (h : gridEqB A B = true) : A = B := by
  ext i j; simp only [gridEqB, List.all_eq_true, decide_eq_true_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)
private lemma candB_1111 : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 4,
    let G := mkGrid4B (0, offDiagCol 0 t.1) (1, offDiagCol 1 t.2.1)
      (2, offDiagCol 2 t.2.2.1) (3, t.2.2.2)
    hitsRects4B (orGrid4B stdDiag3B G) = true →
      (List.finRange 11).any (fun u ↦ gridEqB G (validElevenB u)) = true := by decide
private lemma candB_0112 : ∀ t : Fin 3 × Fin 3, ∀ p ∈ pairs4,
    let G := mkGrid4B (1, offDiagCol 1 t.1) (2, offDiagCol 2 t.2) (3, p.1) (3, p.2)
    hitsRects4B (orGrid4B stdDiag3B G) = true →
      (List.finRange 11).any (fun u ↦ gridEqB G (validElevenB u)) = true := by decide
private lemma candB_1012 : ∀ t : Fin 3 × Fin 3, ∀ p ∈ pairs4,
    let G := mkGrid4B (0, offDiagCol 0 t.1) (2, offDiagCol 2 t.2) (3, p.1) (3, p.2)
    hitsRects4B (orGrid4B stdDiag3B G) = true →
      (List.finRange 11).any (fun u ↦ gridEqB G (validElevenB u)) = true := by decide
private lemma candB_1102 : ∀ t : Fin 3 × Fin 3, ∀ p ∈ pairs4,
    let G := mkGrid4B (0, offDiagCol 0 t.1) (1, offDiagCol 1 t.2) (3, p.1) (3, p.2)
    hitsRects4B (orGrid4B stdDiag3B G) = true →
      (List.finRange 11).any (fun u ↦ gridEqB G (validElevenB u)) = true := by decide

private lemma exists_validEleven_of_disjoint_stdDiag3 {S : Finset (GridVertex 4)}
    (hdisj : Disjoint stdDiag3 S) (hcard : #S = 4) (hhit : HitsAllRects2D (stdDiag3 ∪ S)) :
    ∃ u : Fin 11, S = validElevenFinset u := by
  have hd_card : #stdDiag3 = 3 := by decide
  have hu7 : #(stdDiag3 ∪ S) = 7 := by rw [Finset.card_union_of_disjoint hdisj]; omega
  let sr : Fin 4 → Finset (GridVertex 4) := fun i ↦ S.filter (fun p ↦ p.1 = i)
  have hS_bi : S = Finset.univ.biUnion sr := by ext ⟨i, j⟩; simp [sr]
  have hS_union : S = sr 0 ∪ (sr 1 ∪ (sr 2 ∪ sr 3)) := by
    ext ⟨i, j⟩; revert i; refine fin4_all ?_ ?_ ?_ ?_ <;> simp [sr]
  have hpart : ∀ a b : Fin 4, a ≠ b → Disjoint (sr a) (sr b) := fun a b hab ↦
    Finset.disjoint_left.mpr fun p hpa hpb ↦
      hab ((Finset.mem_filter.mp hpa).2.symm.trans (Finset.mem_filter.mp hpb).2)
  have hS_sum : #(sr 0) + #(sr 1) + #(sr 2) + #(sr 3) = 4 := by
    have hbi := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4)))
      (t := sr) (fun a _ b _ h ↦ hpart a b h)
    rw [← hS_bi, Fin.sum_univ_four, hcard] at hbi; exact hbi.symm
  have hrow_u : ∀ i : Fin 4, #((stdDiag3 ∪ S).filter (fun p ↦ p.1 = i)) =
      #(stdDiag3.filter (fun p ↦ p.1 = i)) + #(sr i) := fun i ↦ by
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj)
  have hb0 := row_card_bounds_of_hitsAllRects2D_four hhit hu7 0
  have hb1 := row_card_bounds_of_hitsAllRects2D_four hhit hu7 1
  have hb2 := row_card_bounds_of_hitsAllRects2D_four hhit hu7 2
  have hb3 := row_card_bounds_of_hitsAllRects2D_four hhit hu7 3
  rw [hrow_u 0, (by decide : #(stdDiag3.filter (fun p ↦ p.1 = 0)) = 1)] at hb0
  rw [hrow_u 1, (by decide : #(stdDiag3.filter (fun p ↦ p.1 = 1)) = 1)] at hb1
  rw [hrow_u 2, (by decide : #(stdDiag3.filter (fun p ↦ p.1 = 2)) = 1)] at hb2
  rw [hrow_u 3, (by decide : #(stdDiag3.filter (fun p ↦ p.1 = 3)) = 0)] at hb3
  have hex_off : ∀ i : Fin 4, i ≠ 3 → #(sr i) = 1 →
      ∃ t : Fin 3, sr i = {(i, offDiagCol i t)} := fun i hi1 hc1 ↦ by
    obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_eq_one.mp hc1
    have hmem : (u, v) ∈ sr i := huv.symm ▸ Finset.mem_singleton_self _
    have hS : (u, v) ∈ S := (Finset.mem_filter.mp hmem).1
    have hui : u = i := (Finset.mem_filter.mp hmem).2; subst hui
    obtain ⟨t, ht⟩ := exists_offDiagCol u v
      (fun h ↦ Finset.disjoint_left.mp hdisj (mem_stdDiag3_of_ne_three u hi1) (h ▸ hS))
    exact ⟨t, ht ▸ huv⟩
  have hex_row3_two : #(sr 3) = 2 → ∃ p ∈ pairs4, sr 3 = {(3, p.1), (3, p.2)} := fun hc2 ↦ by
    obtain ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, hne, hpair⟩ := Finset.card_eq_two.mp hc2
    have hm1 : (u₁, v₁) ∈ sr 3 := hpair.symm ▸ Finset.mem_insert_self _ _
    have hm2 : (u₂, v₂) ∈ sr 3 :=
      hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hu1 : u₁ = 3 := (Finset.mem_filter.mp hm1).2
    have hu2 : u₂ = 3 := (Finset.mem_filter.mp hm2).2; subst hu1 hu2
    rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext rfl h)) with hlt | hgt
    · exact ⟨(v₁, v₂), mem_pairs4_of_lt _ _ hlt, hpair⟩
    · refine ⟨(v₂, v₁), mem_pairs4_of_lt _ _ hgt, ?_⟩; rw [hpair]; ext x; simp [or_comm]
  have hbool : hitsRects4B (orGrid4B stdDiag3B (toGrid4B S)) = true := by
    simpa [hitsAllRects4Bool, toGrid4B_union, toGrid4B_stdDiag3] using
      (hitsAllRects2D_iff_bool4 _).mp hhit
  suffices hany : (List.finRange 11).any (fun u ↦ gridEqB (toGrid4B S) (validElevenB u)) = true by
    simp only [List.any_eq_true] at hany; obtain ⟨u, _, hu⟩ := hany
    exact ⟨u, toGrid4B_injective ((eq_of_gridEqB hu).trans (toGrid4B_validElevenFinset u).symm)⟩
  have hrc : (#(sr 0) = 1 ∧ #(sr 1) = 1 ∧ #(sr 2) = 1 ∧ #(sr 3) = 1) ∨
      (#(sr 0) = 0 ∧ #(sr 1) = 1 ∧ #(sr 2) = 1 ∧ #(sr 3) = 2) ∨
      (#(sr 0) = 1 ∧ #(sr 1) = 0 ∧ #(sr 2) = 1 ∧ #(sr 3) = 2) ∨
      (#(sr 0) = 1 ∧ #(sr 1) = 1 ∧ #(sr 2) = 0 ∧ #(sr 3) = 2) := by omega
  rcases hrc with ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩
  · obtain ⟨t0, ht0⟩ := hex_off 0 (by decide) c0; obtain ⟨t1, ht1⟩ := hex_off 1 (by decide) c1
    obtain ⟨t2, ht2⟩ := hex_off 2 (by decide) c2; obtain ⟨⟨u₃, v₃⟩, h3⟩ := Finset.card_eq_one.mp c3
    have hm3 : (u₃, v₃) ∈ sr 3 := by rw [h3]; simp
    have hu3 : u₃ = 3 := (Finset.mem_filter.mp hm3).2; subst hu3
    have hSeq : S = {(0, offDiagCol 0 t0), (1, offDiagCol 1 t1),
        (2, offDiagCol 2 t2), (3, v₃)} := by rw [hS_union, ht0, ht1, ht2, h3]; ext x; simp; tauto
    rw [hSeq, toGrid4B_quad] at hbool ⊢; exact candB_1111 (t0, (t1, (t2, v₃))) hbool
  · rw [Finset.card_eq_zero] at c0; obtain ⟨t1, ht1⟩ := hex_off 1 (by decide) c1
    obtain ⟨t2, ht2⟩ := hex_off 2 (by decide) c2; obtain ⟨p, hp, h3⟩ := hex_row3_two c3
    have hSeq : S = {(1, offDiagCol 1 t1), (2, offDiagCol 2 t2), (3, p.1), (3, p.2)} := by
      rw [hS_union, c0, ht1, ht2, h3]; ext x; simp; tauto
    rw [hSeq, toGrid4B_quad] at hbool ⊢; exact candB_0112 (t1, t2) p hp hbool
  · obtain ⟨t0, ht0⟩ := hex_off 0 (by decide) c0; rw [Finset.card_eq_zero] at c1
    obtain ⟨t2, ht2⟩ := hex_off 2 (by decide) c2; obtain ⟨p, hp, h3⟩ := hex_row3_two c3
    have hSeq : S = {(0, offDiagCol 0 t0), (2, offDiagCol 2 t2), (3, p.1), (3, p.2)} := by
      rw [hS_union, ht0, c1, ht2, h3]; ext x; simp; tauto
    rw [hSeq, toGrid4B_quad] at hbool ⊢; exact candB_1012 (t0, t2) p hp hbool
  · obtain ⟨t0, ht0⟩ := hex_off 0 (by decide) c0; obtain ⟨t1, ht1⟩ := hex_off 1 (by decide) c1
    rw [Finset.card_eq_zero] at c2; obtain ⟨p, hp, h3⟩ := hex_row3_two c3
    have hSeq : S = {(0, offDiagCol 0 t0), (1, offDiagCol 1 t1), (3, p.1), (3, p.2)} := by
      rw [hS_union, ht0, ht1, c2, h3]; ext x; simp; tauto
    rw [hSeq, toGrid4B_quad] at hbool ⊢; exact candB_1102 (t0, t1) p hp hbool

private def compatList : List (Fin 11 × Fin 11) :=
  [(0, 2), (0, 5), (0, 7), (0, 10), (2, 0), (2, 5), (2, 7), (2, 10),
   (5, 0), (5, 2), (7, 0), (7, 2), (10, 0), (10, 2)]
private lemma mem_compatList_of_hitsB : ∀ u₁ u₂ : Fin 11,
    hitsRects4B (orGrid4B (validElevenB u₁) (validElevenB u₂)) = true →
      (u₁, u₂) ∈ compatList := by decide
private lemma triangle_in_compatList : ∀ p ∈ compatList, ∀ u₃ : Fin 11,
    (p.1, u₃) ∈ compatList → (p.2, u₃) ∈ compatList →
      ({p.1, p.2, u₃} : Finset (Fin 11)) = {0, 2, 10} ∨
        ({p.1, p.2, u₃} : Finset (Fin 11)) = {0, 2, 7} ∨
        ({p.1, p.2, u₃} : Finset (Fin 11)) = {0, 2, 5} := by decide
private def hitting4Std : Finset (CubeVertex 4) :=
  {(0, (0, 0)), (1, (1, 0)), (2, (2, 0)), (0, (1, 1)), (1, (2, 1)),
   (2, (0, 1)), (3, (3, 1)), (0, (2, 2)), (1, (0, 2)), (2, (1, 2)),
   (3, (3, 2)), (0, (3, 3)), (1, (3, 3)), (3, (0, 3)), (3, (1, 3))}
private lemma sideDiagram_z_hitting4Std_0 : sideDiagram .z {0} hitting4Std = stdDiag3 := by decide
private lemma sideDiagram_z_hitting4Std_1 : sideDiagram .z {1} hitting4Std = compD₁ := by decide
private lemma sideDiagram_z_hitting4Std_2 : sideDiagram .z {2} hitting4Std = compD₂ := by decide
private lemma sideDiagram_z_hitting4Std_3 : sideDiagram .z {3} hitting4Std = compE₂ := by decide
private lemma map_swap_stdDiag3 : ∀ c : Fin 3,
    stdDiag3.map (Equiv.prodCongr (Equiv.swap c.castSucc 2)
      (Equiv.swap c.castSucc 2)).toEmbedding = stdDiag3 := by refine fin3_all ?_ ?_ ?_ <;> decide
private lemma map_swap_compE : ∀ c : Fin 3,
    (compE c).map (Equiv.prodCongr (Equiv.swap c.castSucc 2)
      (Equiv.swap c.castSucc 2)).toEmbedding = compE₂ := by refine fin3_all ?_ ?_ ?_ <;> decide
private lemma map_swap_pair_D : ∀ c : Fin 3,
    ({compD₁.map (Equiv.prodCongr (Equiv.swap c.castSucc 2)
        (Equiv.swap c.castSucc 2)).toEmbedding,
      compD₂.map (Equiv.prodCongr (Equiv.swap c.castSucc 2)
        (Equiv.swap c.castSucc 2)).toEmbedding} : Finset (Finset (GridVertex 4))) =
      {compD₁, compD₂} := by refine fin3_all ?_ ?_ ?_ <;> decide
private def xyAxis (b : Bool) : Axis := if b then .y else .x
private def xyProj {N : ℕ} (b : Bool) (r : GridVertex N) : Fin N := if b then r.2 else r.1

private lemma card_inter_xyLayer_eq_sum_zSlice {N : ℕ} (b : Bool) (M : Finset (CubeVertex N))
    (i : Fin N) : #(M ∩ layer (xyAxis b) i) =
      ∑ k : Fin N, #((sideDiagram .z {k} M).filter (fun r ↦ xyProj b r = i)) := by
  rw [card_eq_sum_card_inter_layer .z (M ∩ layer (xyAxis b) i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have himg : (M ∩ layer (xyAxis b) i) ∩ layer .z k =
      ((sideDiagram .z {k} M).filter (fun r ↦ xyProj b r = i)).image (fun r ↦ (r.1, r.2, k)) := by
    ext ⟨u, v, w⟩; cases b <;>
      simp only [xyAxis, xyProj, Bool.false_eq_true, ↓reduceIte, Finset.mem_inter, mem_layer,
        coord_x, coord_y, coord_z, Finset.mem_image, Finset.mem_filter, mem_sideDiagram_z_singleton,
        Prod.mk.injEq]
    · exact ⟨fun ⟨⟨hm, h1⟩, h2⟩ ↦ ⟨(u, v), ⟨h2 ▸ hm, h1⟩, rfl, rfl, h2.symm⟩,
        fun ⟨⟨_, _⟩, ⟨hm, h1⟩, rfl, rfl, h2⟩ ↦ ⟨⟨h2 ▸ hm, h1⟩, h2.symm⟩⟩
    · exact ⟨fun ⟨⟨hm, h1⟩, h2⟩ ↦ ⟨(u, v), ⟨h2 ▸ hm, h1⟩, rfl, rfl, h2.symm⟩,
        fun ⟨⟨_, _⟩, ⟨hm, h1⟩, rfl, rfl, h2⟩ ↦ ⟨⟨h2 ▸ hm, h1⟩, h2.symm⟩⟩
  rw [himg, Finset.card_image_of_injective _
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)]

private lemma distinct_xyProj_zSlice_zero {M₁ : Finset (CubeVertex 4)} (hM₁ : HitsAllBoxes3D M₁)
    (hcard₁ : #M₁ = 15)
    (hdisj : ∀ t : Fin 4, t ≠ 0 → Disjoint (sideDiagram .z {0} M₁) (sideDiagram .z {t} M₁) ∧
      #(sideDiagram .z {0} M₁ ∪ sideDiagram .z {t} M₁) = 7)
    (b : Bool) {p q : GridVertex 4} (hp : p ∈ sideDiagram .z {0} M₁)
    (hq : q ∈ sideDiagram .z {0} M₁) (hpq : xyProj b p = xyProj b q) : p = q := by
  by_contra hne
  have hge2 : 2 ≤ #((sideDiagram .z {0} M₁).filter (fun r ↦ xyProj b r = xyProj b p)) := by
    have hsub : ({p, q} : Finset (GridVertex 4)) ⊆
        (sideDiagram .z {0} M₁).filter (fun r ↦ xyProj b r = xyProj b p) := fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Finset.mem_filter.mpr ⟨hp, rfl⟩
      · rw [Finset.mem_singleton.mp hr]; exact Finset.mem_filter.mpr ⟨hq, hpq.symm⟩
    exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
  have hzero_t : ∀ t : Fin 4, t ≠ 0 →
      #((sideDiagram .z {t} M₁).filter (fun r ↦ xyProj b r = xyProj b p)) = 0 ∧
        #((sideDiagram .z {0} M₁).filter (fun r ↦ xyProj b r = xyProj b p)) = 2 := fun t ht ↦ by
    obtain ⟨hd, hu7⟩ := hdisj t ht
    have hhit : HitsAllRects2D (sideDiagram .z {0} M₁ ∪ sideDiagram .z {t} M₁) := by
      rw [← pairSideDiagram_z_eq_union]
      exact (hitsAllBoxes3D_iff_pairSideDiagram_of_axis .z M₁).mp hM₁ 0 t ht.symm
    have hb : #((sideDiagram .z {0} M₁ ∪ sideDiagram .z {t} M₁).filter
        (fun r ↦ xyProj b r = xyProj b p)) ≤ 2 := by
      cases b
      · exact (row_card_bounds_of_hitsAllRects2D_four hhit hu7 p.1).2
      · exact (col_card_bounds_of_hitsAllRects2D_four hhit hu7 p.2).2
    rw [Finset.filter_union, Finset.card_union_of_disjoint] at hb
    · omega
    · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd)
  have hle2 : #(M₁ ∩ layer (xyAxis b) (xyProj b p)) ≤ 2 := by
    rw [card_inter_xyLayer_eq_sum_zSlice, Fin.sum_univ_four]
    have := hzero_t 1 (by decide); have := hzero_t 2 (by decide); have := hzero_t 3 (by decide)
    omega
  have := seventeen_le_card_of_hitsAllBoxes3D_of_layer_le_two hM₁ hle2; omega

private lemma injective_vec4 {a₀ a₁ a₂ a₃ : Fin 4} (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂)
    (h03 : a₀ ≠ a₃) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    Function.Injective (![a₀, a₁, a₂, a₃] : Fin 4 → Fin 4) := by
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_
  exacts [fun _ ↦ rfl, fun h ↦ absurd h h01, fun h ↦ absurd h h02, fun h ↦ absurd h h03,
    fun h ↦ absurd h.symm h01, fun _ ↦ rfl, fun h ↦ absurd h h12, fun h ↦ absurd h h13,
    fun h ↦ absurd h.symm h02, fun h ↦ absurd h.symm h12, fun _ ↦ rfl, fun h ↦ absurd h h23,
    fun h ↦ absurd h.symm h03, fun h ↦ absurd h.symm h13, fun h ↦ absurd h.symm h23, fun _ ↦ rfl]

private lemma exists_perm_four_of_three_distinct {a₀ a₁ a₂ : Fin 4}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂) :
    ∃ σ : Equiv.Perm (Fin 4), σ a₀ = 0 ∧ σ a₁ = 1 ∧ σ a₂ = 2 := by
  have hcard3 : #({a₀, a₁, a₂} : Finset (Fin 4)) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hcomp : #(Finset.univ \ ({a₀, a₁, a₂} : Finset (Fin 4))) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hcard3]
  obtain ⟨a₃, ha₃⟩ := Finset.card_eq_one.mp hcomp
  have ha₃_not : a₃ ∉ ({a₀, a₁, a₂} : Finset (Fin 4)) :=
    (Finset.mem_sdiff.mp (ha₃ ▸ Finset.mem_singleton_self a₃)).2
  let e : Equiv.Perm (Fin 4) := Equiv.ofBijective ![a₀, a₁, a₂, a₃]
    (Finite.injective_iff_bijective.mp (injective_vec4 h01 h02 (fun h ↦ ha₃_not (by simp [h]))
      h12 (fun h ↦ ha₃_not (by simp [h])) (fun h ↦ ha₃_not (by simp [h]))))
  exact ⟨e.symm, e.symm_apply_eq.mpr rfl, e.symm_apply_eq.mpr rfl, e.symm_apply_eq.mpr rfl⟩

private lemma hittingEquiv_hitting4Std_of_card_eq_15 {M : Finset (CubeVertex 4)}
    (hM : HitsAllBoxes3D M) (hcard : #M = 15) : HittingEquiv M hitting4Std := by
  obtain ⟨t₀, ⟨ht₀3, ht₀4⟩, -⟩ := exists_unique_layer_card_three_of_card_eq_15 hM hcard .z
  let M₁ := M.map (layerSwap .z t₀ 0).toEmbedding
  have heq₁ : HittingEquiv M M₁ :=
    hittingEquiv_iff.mpr ⟨layerSwap .z t₀ 0, layerSwap_mem_cubeSymmGroup .z t₀ 0, rfl⟩
  have hM₁ : HitsAllBoxes3D M₁ := heq₁.hitsAllBoxes3D hM
  have hcard₁ : #M₁ = 15 := heq₁.card_eq.symm.trans hcard
  have hL₀_M₁ : #(sideDiagram .z {0} M₁) = 3 := by
    dsimp only [M₁]; rw [layerSwap_def, sideDiagram_z_map_coordPerm_z, Equiv.symm_swap,
      Equiv.swap_apply_right, card_sideDiagram_z_singleton, ht₀3]
  have hLt_M₁ : ∀ t : Fin 4, t ≠ 0 → #(sideDiagram .z {t} M₁) = 4 := fun t ht ↦ by
    dsimp only [M₁]; rw [layerSwap_def, sideDiagram_z_map_coordPerm_z, Equiv.symm_swap,
      card_sideDiagram_z_singleton]
    exact ht₀4 _ (fun h ↦ ht ((Equiv.swap t₀ 0).injective
      (h.trans (Equiv.swap_apply_right t₀ 0).symm)))
  have hdisj_M₁ : ∀ t : Fin 4, t ≠ 0 →
      Disjoint (sideDiagram .z {0} M₁) (sideDiagram .z {t} M₁) ∧
        #(sideDiagram .z {0} M₁ ∪ sideDiagram .z {t} M₁) = 7 := fun t ht ↦ by
    have hhit := (hitsAllBoxes3D_iff_pairSideDiagram_of_axis .z M₁).mp hM₁ 0 t ht.symm
    have hge := hhit.minRectHittingCard_le_card
    rw [minRectHittingCard_four, pairSideDiagram_z_eq_union] at hge
    have hu := Finset.card_union_add_card_inter (sideDiagram .z {0} M₁) (sideDiagram .z {t} M₁)
    rw [hL₀_M₁, hLt_M₁ t ht] at hu
    have hinter0 : #(sideDiagram .z {0} M₁ ∩ sideDiagram .z {t} M₁) = 0 := by omega
    exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0), by omega⟩
  obtain ⟨⟨x₀, y₀⟩, ⟨x₁, y₁⟩, ⟨x₂, y₂⟩, hp01, hp02, hp12, hL₀_eq⟩ :=
    Finset.card_eq_three.mp hL₀_M₁
  have mp₀ : (x₀, y₀) ∈ sideDiagram .z {0} M₁ := by rw [hL₀_eq]; simp
  have mp₁ : (x₁, y₁) ∈ sideDiagram .z {0} M₁ := by rw [hL₀_eq]; simp
  have mp₂ : (x₂, y₂) ∈ sideDiagram .z {0} M₁ := by rw [hL₀_eq]; simp
  obtain ⟨σx, hx0, hx1, hx2⟩ := exists_perm_four_of_three_distinct (a₀ := x₀) (a₁ := x₁) (a₂ := x₂)
    (fun h ↦ hp01 (distinct_xyProj_zSlice_zero hM₁ hcard₁ hdisj_M₁ false mp₀ mp₁ h))
    (fun h ↦ hp02 (distinct_xyProj_zSlice_zero hM₁ hcard₁ hdisj_M₁ false mp₀ mp₂ h))
    (fun h ↦ hp12 (distinct_xyProj_zSlice_zero hM₁ hcard₁ hdisj_M₁ false mp₁ mp₂ h))
  obtain ⟨σy, hy0, hy1, hy2⟩ := exists_perm_four_of_three_distinct (a₀ := y₀) (a₁ := y₁) (a₂ := y₂)
    (fun h ↦ hp01 (distinct_xyProj_zSlice_zero hM₁ hcard₁ hdisj_M₁ true mp₀ mp₁ h))
    (fun h ↦ hp02 (distinct_xyProj_zSlice_zero hM₁ hcard₁ hdisj_M₁ true mp₀ mp₂ h))
    (fun h ↦ hp12 (distinct_xyProj_zSlice_zero hM₁ hcard₁ hdisj_M₁ true mp₁ mp₂ h))
  let g₂ := coordPerm .x σx * coordPerm .y σy
  have hg₂_mem : g₂ ∈ cubeSymmGroup 4 :=
    (cubeSymmGroup 4).mul_mem (coordPerm_mem_cubeSymmGroup .x σx)
      (coordPerm_mem_cubeSymmGroup .y σy)
  let M₂ := M₁.map g₂.toEmbedding
  have heq₂ : HittingEquiv M M₂ := heq₁.trans (hittingEquiv_iff.mpr ⟨g₂, hg₂_mem, rfl⟩)
  have hM₂ : HitsAllBoxes3D M₂ := heq₂.hitsAllBoxes3D hM
  have hL₀_M₂ : sideDiagram .z {0} M₂ = stdDiag3 := by
    dsimp only [M₂, g₂]; rw [sideDiagram_z_map_coordPerm_xy, hL₀_eq]
    ext q; simp [stdDiag3, hx0, hx1, hx2, hy0, hy1, hy2]
  have hLt_valid : ∀ t : Fin 4, t ≠ 0 → ∃ u : Fin 11,
      sideDiagram .z {t} M₂ = validElevenFinset u := fun t ht ↦ by
    have hdisj : Disjoint stdDiag3 (sideDiagram .z {t} M₂) := by
      rw [← hL₀_M₂]; dsimp only [M₂, g₂]
      rw [sideDiagram_z_map_coordPerm_xy, sideDiagram_z_map_coordPerm_xy]
      refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
      rcases Finset.mem_map.mp hq1 with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_map.mp hq2 with ⟨r₂, hr₂, heq⟩
      exact Finset.disjoint_left.mp (hdisj_M₁ t ht).1 hr₁
        ((Equiv.prodCongr σx σy).injective heq ▸ hr₂)
    have hc4 : #(sideDiagram .z {t} M₂) = 4 := by
      dsimp only [M₂, g₂]; rw [sideDiagram_z_map_coordPerm_xy, Finset.card_map, hLt_M₁ t ht]
    have hhit : HitsAllRects2D (stdDiag3 ∪ sideDiagram .z {t} M₂) := by
      rw [← hL₀_M₂, ← pairSideDiagram_z_eq_union]
      exact (hitsAllBoxes3D_iff_pairSideDiagram_of_axis .z M₂).mp hM₂ 0 t ht.symm
    exact exists_validEleven_of_disjoint_stdDiag3 hdisj hc4 hhit
  obtain ⟨u₁, hu₁⟩ := hLt_valid 1 (by decide); obtain ⟨u₂, hu₂⟩ := hLt_valid 2 (by decide)
  obtain ⟨u₃, hu₃⟩ := hLt_valid 3 (by decide)
  have hcompat : ∀ a b : Fin 4, a ≠ b → ∀ ua ub : Fin 11,
      sideDiagram .z {a} M₂ = validElevenFinset ua →
        sideDiagram .z {b} M₂ = validElevenFinset ub → (ua, ub) ∈ compatList := by
    intro a b hab ua ub hua hub; apply mem_compatList_of_hitsB ua ub
    have hhit := (hitsAllBoxes3D_iff_pairSideDiagram_of_axis .z M₂).mp hM₂ a b hab
    rw [pairSideDiagram_z_eq_union, hua, hub, hitsAllRects2D_iff_bool4] at hhit
    simpa [hitsAllRects4Bool, toGrid4B_union, toGrid4B_validElevenFinset] using hhit
  have hc12 := hcompat 1 2 (by decide) u₁ u₂ hu₁ hu₂
  have hc13 := hcompat 1 3 (by decide) u₁ u₃ hu₁ hu₃
  have hc23 := hcompat 2 3 (by decide) u₂ u₃ hu₂ hu₃
  have hex_c : ∃ c : Fin 3,
      ({sideDiagram .z {1} M₂, sideDiagram .z {2} M₂, sideDiagram .z {3} M₂} :
        Finset (Finset (GridVertex 4))) = {compD₁, compD₂, compE c} := by
    rw [hu₁, hu₂, hu₃]
    rcases triangle_in_compatList (u₁, u₂) hc12 u₃ hc13 hc23 with h | h | h
    · exact ⟨0, by simpa [validElevenFinset_0, validElevenFinset_2, validElevenFinset_10, compE]
        using congrArg (Finset.image validElevenFinset) h⟩
    · exact ⟨1, by simpa [validElevenFinset_0, validElevenFinset_2, validElevenFinset_7, compE]
        using congrArg (Finset.image validElevenFinset) h⟩
    · exact ⟨2, by simpa [validElevenFinset_0, validElevenFinset_2, validElevenFinset_5, compE]
        using congrArg (Finset.image validElevenFinset) h⟩
  obtain ⟨c, htri⟩ := hex_c
  let τ := Equiv.swap c.castSucc (2 : Fin 4); let g₃ := coordPerm .x τ * coordPerm .y τ
  have hg₃_mem : g₃ ∈ cubeSymmGroup 4 :=
    (cubeSymmGroup 4).mul_mem (coordPerm_mem_cubeSymmGroup .x τ) (coordPerm_mem_cubeSymmGroup .y τ)
  let M₃ := M₂.map g₃.toEmbedding
  have heq₃ : HittingEquiv M M₃ := heq₂.trans (hittingEquiv_iff.mpr ⟨g₃, hg₃_mem, rfl⟩)
  have hL₀_M₃ : sideDiagram .z {0} M₃ = stdDiag3 := by
    dsimp only [M₃, g₃]; rw [sideDiagram_z_map_coordPerm_xy, hL₀_M₂, map_swap_stdDiag3]
  have htri_M₃ : ({sideDiagram .z {1} M₃, sideDiagram .z {2} M₃, sideDiagram .z {3} M₃} :
      Finset (Finset (GridVertex 4))) = {compD₁, compD₂, compE₂} := by
    let φ : Finset (GridVertex 4) → Finset (GridVertex 4) :=
      fun S ↦ S.map (Equiv.prodCongr τ τ).toEmbedding
    have himg := congrArg (Finset.image φ) htri
    simp only [Finset.image_insert, Finset.image_singleton, φ] at himg
    rw [← sideDiagram_z_map_coordPerm_xy M₂ τ τ 1, ← sideDiagram_z_map_coordPerm_xy M₂ τ τ 2,
      ← sideDiagram_z_map_coordPerm_xy M₂ τ τ 3, map_swap_compE c] at himg
    dsimp only [M₃, g₃]; rw [himg]
    have hp := map_swap_pair_D c; ext X; have hmem_pair := Finset.ext_iff.mp hp X
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_pair ⊢; tauto
  have hmem_tri : ∀ X ∈ ({compD₁, compD₂, compE₂} : Finset (Finset (GridVertex 4))),
      ∃ k ∈ ({1, 2, 3} : Finset (Fin 4)), sideDiagram .z {k} M₃ = X := fun X hX ↦ by
    rw [← htri_M₃] at hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩
    · exact ⟨3, by simp, rfl⟩
  obtain ⟨k₁, hk₁, hD₁⟩ := hmem_tri compD₁ (by simp)
  obtain ⟨k₂, hk₂, hD₂⟩ := hmem_tri compD₂ (by simp)
  obtain ⟨k₃, hk₃, hE₂⟩ := hmem_tri compE₂ (by simp)
  let fz : Fin 4 → Fin 4 := ![0, k₁, k₂, k₃]
  let σz : Equiv.Perm (Fin 4) :=
    (Equiv.ofBijective fz (Finite.injective_iff_bijective.mp (injective_vec4
      (fun h ↦ by subst h; simp at hk₁) (fun h ↦ by subst h; simp at hk₂)
      (fun h ↦ by subst h; simp at hk₃) (fun h ↦ (by decide : compD₁ ≠ compD₂) (hD₁ ▸ h ▸ hD₂))
      (fun h ↦ (by decide : compD₁ ≠ compE₂) (hD₁ ▸ h ▸ hE₂))
      (fun h ↦ (by decide : compD₂ ≠ compE₂) (hD₂ ▸ h ▸ hE₂))))).symm
  refine heq₃.trans (hittingEquiv_iff.mpr ⟨coordPerm .z σz, coordPerm_mem_cubeSymmGroup .z σz, ?_⟩)
  symm; apply ext_sideDiagram_z
  have hsymm : ∀ k : Fin 4, σz.symm k = fz k := Equiv.symm_symm_apply _
  refine fin4_all ?_ ?_ ?_ ?_
  · rw [sideDiagram_z_map_coordPerm_z, hsymm, sideDiagram_z_hitting4Std_0]; exact hL₀_M₃
  · rw [sideDiagram_z_map_coordPerm_z, hsymm, sideDiagram_z_hitting4Std_1]; exact hD₁
  · rw [sideDiagram_z_map_coordPerm_z, hsymm, sideDiagram_z_hitting4Std_2]; exact hD₂
  · rw [sideDiagram_z_map_coordPerm_z, hsymm, sideDiagram_z_hitting4Std_3]; exact hE₂

/-- Every $15$-element box-hitting set in `CubeVertex 4` is equivalent under `cubeSymmGroup 4` to
`hitting4Canonical`. -/
theorem hittingEquiv_hitting4Canonical_of_card_eq_15 {M : Finset (CubeVertex 4)}
    (hM : HitsAllBoxes3D M) (hcard : #M = 15) : HittingEquiv M hitting4Canonical :=
  (hittingEquiv_hitting4Std_of_card_eq_15 hM hcard).trans
    (hittingEquiv_hitting4Std_of_card_eq_15
      hitsAllBoxes3D_hitting4Canonical card_hitting4Canonical).symm

/-- Every configuration of the $4 \times 4 \times 4$ lattice cube is unique up to `ConfigEquiv`. -/
theorem configEquiv_of_isConfiguration3D_four {A₁ A₂ : Finset (CubeVertex 4)}
    (h₁ : IsConfiguration3D A₁) (h₂ : IsConfiguration3D A₂) : ConfigEquiv A₁ A₂ := by
  have h₁' : IsConfiguration3D (A₁ᶜᶜ) := by rwa [compl_compl]
  have h₂' : IsConfiguration3D (A₂ᶜᶜ) := by rwa [compl_compl]
  obtain ⟨hc₁, hcard₁⟩ := isConfiguration3D_compl_iff.mp h₁'
  obtain ⟨hc₂, hcard₂⟩ := isConfiguration3D_compl_iff.mp h₂'
  rw [minBoxHittingCard_four] at hcard₁ hcard₂; rw [← hittingEquiv_compl_iff]
  exact (hittingEquiv_hitting4Canonical_of_card_eq_15 hc₁ hcard₁).trans
    (hittingEquiv_hitting4Canonical_of_card_eq_15 hc₂ hcard₂).symm

/-! ### 4. Inclusion-Minimal $17$-Vertex Hitting Sets in the $\le 2$-Layer Sub-Regime -/

/-- Predicate stating that `M` is an inclusion-minimal box-hitting set in `CubeVertex N`. -/
def IsMinimalBoxHitting3D {N : ℕ} (M : Finset (CubeVertex N)) : Prop :=
  HitsAllBoxes3D M ∧ ∀ p ∈ M, ¬ HitsAllBoxes3D (M.erase p)
theorem isMinimalBoxHitting3D_def {N : ℕ} (M : Finset (CubeVertex N)) :
    IsMinimalBoxHitting3D M = (HitsAllBoxes3D M ∧ ∀ p ∈ M, ¬ HitsAllBoxes3D (M.erase p)) := rfl
theorem isMinimalBoxHitting3D_iff {N : ℕ} {M : Finset (CubeVertex N)} :
    IsMinimalBoxHitting3D M ↔ HitsAllBoxes3D M ∧ ∀ p ∈ M, ¬ HitsAllBoxes3D (M.erase p) := Iff.rfl

/-- Predicate stating that `A` is an inclusion-maximal box-free subset of `CubeVertex N`. -/
def IsMaximalBoxFree3D {N : ℕ} (A : Finset (CubeVertex N)) : Prop :=
  IsBoxFree3D A ∧ ∀ p ∉ A, ¬ IsBoxFree3D (insert p A)
theorem isMaximalBoxFree3D_def {N : ℕ} (A : Finset (CubeVertex N)) :
    IsMaximalBoxFree3D A = (IsBoxFree3D A ∧ ∀ p ∉ A, ¬ IsBoxFree3D (insert p A)) := rfl
theorem isMaximalBoxFree3D_iff {N : ℕ} {A : Finset (CubeVertex N)} :
    IsMaximalBoxFree3D A ↔ IsBoxFree3D A ∧ ∀ p ∉ A, ¬ IsBoxFree3D (insert p A) := Iff.rfl
@[simp, grind =] theorem isMaximalBoxFree3D_compl_iff {N : ℕ} {M : Finset (CubeVertex N)} :
    IsMaximalBoxFree3D (Mᶜ) ↔ IsMinimalBoxHitting3D M := by
  simp only [IsMaximalBoxFree3D, IsMinimalBoxHitting3D, isBoxFree3D_compl_iff, Finset.mem_compl,
    not_not]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ not_congr ?_
  have hcompl : (insert p (Mᶜ))ᶜ = M.erase p := by ext x; simp
  rw [← hitsAllBoxes3D_compl_iff, hcompl]

/-- Explicit $17$-element inclusion-minimal box-hitting set in `CubeVertex 4` whose $2$-point
Z-layer `z = 0` consists of two edge-adjacent vertices `(0, 0)` and `(0, 1)`. -/
def hitting4_17_edge : Finset (CubeVertex 4) :=
  {(0, (0, 0)), (0, (1, 0)), (1, (0, 1)), (1, (2, 1)), (2, (1, 1)), (2, (2, 1)),
   (3, (3, 1)), (1, (1, 2)), (1, (2, 2)), (2, (3, 2)), (3, (0, 2)), (3, (2, 2)),
   (1, (3, 3)), (2, (0, 3)), (2, (2, 3)), (3, (1, 3)), (3, (2, 3))}
/-- Explicit $17$-element inclusion-minimal box-hitting set in `CubeVertex 4` whose $2$-point
Z-layer `z = 0` consists of two diagonally opposite vertices `(0, 1)` and `(1, 0)`. -/
def hitting4_17_diag : Finset (CubeVertex 4) :=
  {(0, (1, 0)), (1, (0, 0)), (0, (0, 1)), (1, (2, 1)), (2, (1, 1)), (2, (2, 1)),
   (3, (3, 1)), (0, (0, 2)), (1, (3, 2)), (2, (2, 2)), (3, (1, 2)), (3, (3, 2)),
   (0, (2, 3)), (1, (1, 3)), (2, (3, 3)), (3, (0, 3)), (3, (2, 3))}
@[simp] theorem card_hitting4_17_edge : #hitting4_17_edge = 17 := by decide
@[simp] theorem card_hitting4_17_diag : #hitting4_17_diag = 17 := by decide
@[simp] theorem card_compl_hitting4_17_edge : #(hitting4_17_edgeᶜ) = 47 := by decide
@[simp] theorem card_compl_hitting4_17_diag : #(hitting4_17_diagᶜ) = 47 := by decide
/-- The bottom Z-layer `z = 0` meets `hitting4_17_edge` in $2$ vertices. -/
theorem card_zLayer_zero_hitting4_17_edge : #(hitting4_17_edge ∩ layer .z 0) = 2 := by decide
/-- The bottom Z-layer `z = 0` meets `hitting4_17_diag` in $2$ vertices. -/
theorem card_zLayer_zero_hitting4_17_diag : #(hitting4_17_diag ∩ layer .z 0) = 2 := by decide

private abbrev BoxSpec4 := Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4
private def boxCornersList {N : ℕ} (i₁ i₂ j₁ j₂ k₁ k₂ : Fin N) : List (CubeVertex N) :=
  [(i₁, j₁, k₁), (i₁, j₁, k₂), (i₁, j₂, k₁), (i₁, j₂, k₂),
   (i₂, j₁, k₁), (i₂, j₁, k₂), (i₂, j₂, k₁), (i₂, j₂, k₂)]
private lemma mem_boxCorners_iff_mem_list {N : ℕ} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin N} {p : CubeVertex N} :
    p ∈ boxCorners i₁ i₂ j₁ j₂ k₁ k₂ ↔ p ∈ boxCornersList i₁ i₂ j₁ j₂ k₁ k₂ := by
  rcases p with ⟨i, j, k⟩; simp [boxCornersList]; tauto
private def isUniqueBoxHit (M : Finset (CubeVertex 4)) (v : CubeVertex 4) (s : BoxSpec4) : Bool :=
  let (i₁, i₂, j₁, j₂, k₁, k₂) := s
  decide (i₁ < i₂) && decide (j₁ < j₂) && decide (k₁ < k₂) &&
  (boxCornersList i₁ i₂ j₁ j₂ k₁ k₂).all (fun p ↦ decide (p ∈ M → p = v))
private lemma not_hitsAllBoxes3D_erase_of_witness {M : Finset (CubeVertex 4)} {v : CubeVertex 4}
    {s : BoxSpec4} (hw : isUniqueBoxHit M v s = true) : ¬ HitsAllBoxes3D (M.erase v) := by
  rcases s with ⟨i₁, i₂, j₁, j₂, k₁, k₂⟩
  simp only [isUniqueBoxHit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  rcases hw with ⟨⟨⟨hi, hj⟩, hk⟩, hall⟩; intro hhit
  obtain ⟨p, hp⟩ := hitsAllBoxes3D_iff.mp hhit (boxCorners i₁ i₂ j₁ j₂ k₁ k₂)
    (isBox3D_iff.mpr ⟨i₁, i₂, j₁, j₂, k₁, k₂, ne_of_lt hi, ne_of_lt hj, ne_of_lt hk, rfl⟩)
  rw [Finset.mem_inter, mem_boxCorners_iff_mem_list, Finset.mem_erase] at hp
  exact hp.2.1 (hall p hp.1 hp.2.2)
private def bs (a b c d e f : Fin 4) : BoxSpec4 := (a, b, c, d, e, f)
private def witnessEdge : CubeVertex 4 → BoxSpec4
  | (0, 0, 0) => bs 0 1 0 2 0 3 | (0, 1, 0) => bs 0 1 1 2 0 3 | (1, 0, 1) => bs 0 1 0 1 1 3
  | (1, 1, 2) => bs 0 1 0 1 2 3 | (1, 2, 1) => bs 0 1 1 2 1 3 | (1, 2, 2) => bs 0 1 0 2 2 3
  | (1, 3, 3) => bs 0 1 0 3 2 3 | (2, 0, 3) => bs 0 2 0 1 2 3 | (2, 1, 1) => bs 0 2 0 1 1 2
  | (2, 2, 1) => bs 0 2 0 2 1 2 | (2, 2, 3) => bs 0 2 1 2 2 3 | (2, 3, 2) => bs 0 2 0 3 1 2
  | (3, 0, 2) => bs 0 3 0 1 1 2 | (3, 1, 3) => bs 0 3 0 1 1 3 | (3, 2, 2) => bs 0 3 1 2 1 2
  | (3, 2, 3) => bs 0 3 0 2 1 3 | (3, 3, 1) => bs 0 3 0 3 1 3 | _ => bs 0 1 0 1 0 1
private def witnessDiag : CubeVertex 4 → BoxSpec4
  | (0, 0, 1) => bs 0 1 0 3 1 3 | (0, 0, 2) => bs 0 2 0 1 2 3 | (0, 1, 0) => bs 0 1 1 2 0 2
  | (0, 2, 3) => bs 0 1 2 3 0 3 | (1, 0, 0) => bs 0 1 0 3 0 3 | (1, 1, 3) => bs 0 1 1 3 1 3
  | (1, 2, 1) => bs 0 1 1 2 1 2 | (1, 3, 2) => bs 0 1 1 3 1 2 | (2, 1, 1) => bs 0 2 1 3 1 2
  | (2, 2, 1) => bs 0 2 2 3 0 1 | (2, 2, 2) => bs 0 2 2 3 0 2 | (2, 3, 3) => bs 0 2 0 3 0 3
  | (3, 0, 3) => bs 0 3 0 3 0 3 | (3, 1, 2) => bs 0 3 1 2 1 2 | (3, 2, 3) => bs 1 3 2 3 0 3
  | (3, 3, 1) => bs 0 3 1 3 1 3 | (3, 3, 2) => bs 0 3 2 3 0 2 | _ => bs 0 1 0 1 0 1
private lemma witnessEdge_valid :
    ∀ v ∈ hitting4_17_edge, isUniqueBoxHit hitting4_17_edge v (witnessEdge v) = true := by decide
private lemma witnessDiag_valid :
    ∀ v ∈ hitting4_17_diag, isUniqueBoxHit hitting4_17_diag v (witnessDiag v) = true := by decide

/-- `hitting4_17_edge` is an inclusion-minimal box-hitting set in `CubeVertex 4`. -/
theorem isMinimalBoxHitting3D_hitting4_17_edge : IsMinimalBoxHitting3D hitting4_17_edge :=
  ⟨hitsAllBoxes3D_of_bool4 (by decide),
    fun v hv ↦ not_hitsAllBoxes3D_erase_of_witness (witnessEdge_valid v hv)⟩
/-- `hitting4_17_diag` is an inclusion-minimal box-hitting set in `CubeVertex 4`. -/
theorem isMinimalBoxHitting3D_hitting4_17_diag : IsMinimalBoxHitting3D hitting4_17_diag :=
  ⟨hitsAllBoxes3D_of_bool4 (by decide),
    fun v hv ↦ not_hitsAllBoxes3D_erase_of_witness (witnessDiag_valid v hv)⟩
/-- The $47$-element complement `hitting4_17_edgeᶜ` is an inclusion-maximal box-free subset of
`CubeVertex 4`. -/
theorem isMaximalBoxFree3D_compl_hitting4_17_edge : IsMaximalBoxFree3D (hitting4_17_edgeᶜ) :=
  isMaximalBoxFree3D_compl_iff.mpr isMinimalBoxHitting3D_hitting4_17_edge
/-- The $47$-element complement `hitting4_17_diagᶜ` is an inclusion-maximal box-free subset of
`CubeVertex 4`. -/
theorem isMaximalBoxFree3D_compl_hitting4_17_diag : IsMaximalBoxFree3D (hitting4_17_diagᶜ) :=
  isMaximalBoxFree3D_compl_iff.mpr isMinimalBoxHitting3D_hitting4_17_diag

/-- Number of coordinate layers `(a, t) : Axis × Fin 4` containing $2$ vertices of `M`. -/
def twoPointLayerCount (M : Finset (CubeVertex 4)) : ℕ :=
  #(Finset.univ.filter (fun p : Axis × Fin 4 ↦ #(M ∩ layer p.1 p.2) = 2))
theorem twoPointLayerCount_def (M : Finset (CubeVertex 4)) :
    twoPointLayerCount M =
      #(Finset.univ.filter (fun p : Axis × Fin 4 ↦ #(M ∩ layer p.1 p.2) = 2)) := rfl

private def axisEquivFin3 : Axis ≃ Fin 3 where
  toFun a := match a with | .x => 0 | .y => 1 | .z => 2
  invFun c := match c with | 0 => .x | 1 => .y | 2 => .z
  left_inv a := by cases a <;> rfl
  right_inv := fin3_all rfl rfl rfl
private lemma coord_eq_cubeVertexEquivFn {N : ℕ} (a : Axis) (p : CubeVertex N) :
    coord a p = cubeVertexEquivFn N p (axisEquivFin3 a) := by
  rcases p with ⟨_, _, _⟩; cases a <;> simp [axisEquivFin3]
private lemma card_map_wreathCubePerm_inter_layer {N : ℕ} (π : Equiv.Perm (Fin 3))
    (σ : Fin 3 → Equiv.Perm (Fin N)) (M : Finset (CubeVertex N)) (a : Axis) (t : Fin N) :
    #((M.map (wreathCubePerm π σ).toEmbedding) ∩ layer a t) =
      #(M ∩ layer (axisEquivFin3.symm (π (axisEquivFin3 a))) ((σ (axisEquivFin3 a)).symm t)) := by
  let g := wreathCubePerm π σ; let a' := axisEquivFin3.symm (π (axisEquivFin3 a))
  let t' := (σ (axisEquivFin3 a)).symm t
  have himg : (M.map g.toEmbedding) ∩ layer a t = (M ∩ layer a' t').map g.toEmbedding := by
    ext q; simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding, mem_layer]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hcoord⟩; refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rw [coord_eq_cubeVertexEquivFn, Equiv.apply_symm_apply]; apply (σ (axisEquivFin3 a)).injective
      rw [Equiv.apply_symm_apply, ← cubeVertexEquivFn_wreathCubePerm, ← coord_eq_cubeVertexEquivFn]
      exact hcoord
    · rintro ⟨p, ⟨hp, hcoord⟩, rfl⟩; refine ⟨⟨p, hp, rfl⟩, ?_⟩; dsimp only [g]
      rw [coord_eq_cubeVertexEquivFn, cubeVertexEquivFn_wreathCubePerm]
      have hp' : cubeVertexEquivFn N p (π (axisEquivFin3 a)) = t' := by
        rw [← Equiv.apply_symm_apply axisEquivFin3 (π (axisEquivFin3 a)),
          ← coord_eq_cubeVertexEquivFn]; exact hcoord
      dsimp only [t'] at hp'; rw [hp', Equiv.apply_symm_apply]
  rw [himg, Finset.card_map]

/-- `twoPointLayerCount` is invariant under cube symmetries (`HittingEquiv`). -/
theorem HittingEquiv.twoPointLayerCount_eq {M₁ M₂ : Finset (CubeVertex 4)}
    (h : HittingEquiv M₁ M₂) : twoPointLayerCount M₁ = twoPointLayerCount M₂ := by
  rcases hittingEquiv_iff.mp h with ⟨g, hg, rfl⟩
  obtain ⟨π, σ, rfl⟩ := (mem_cubeSymmGroup_iff g).mp hg
  symm; rw [twoPointLayerCount_def, twoPointLayerCount_def]
  let φ : Axis × Fin 4 → Axis × Fin 4 := fun q ↦
    (axisEquivFin3.symm (π (axisEquivFin3 q.1)), (σ (axisEquivFin3 q.1)).symm q.2)
  let ψ : Axis × Fin 4 → Axis × Fin 4 := fun q ↦
    let a := axisEquivFin3.symm (π.symm (axisEquivFin3 q.1)); (a, σ (axisEquivFin3 a) q.2)
  refine Finset.card_nbij' φ ψ ?_ ?_ (fun ⟨_, _⟩ _ ↦ by simp [φ, ψ]) (fun ⟨_, _⟩ _ ↦ by simp [φ, ψ])
  · intro ⟨a, t⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rwa [← card_map_wreathCubePerm_inter_layer π σ M₁ a t]
  · intro ⟨a', t'⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ψ] at hq ⊢
    rw [card_map_wreathCubePerm_inter_layer]; simpa using hq

private lemma twoPointLayerCount_eq_filter_card (M : Finset (CubeVertex 4)) :
    twoPointLayerCount M =
      #(Finset.univ.filter (fun p : Axis × Fin 4 ↦
        #(M.filter (fun q ↦ coord p.1 q = p.2)) = 2)) := by
  rw [twoPointLayerCount_def]; congr 1; ext ⟨a, t⟩
  have heq : M ∩ layer a t = M.filter (fun q ↦ coord a q = t) := by ext q; simp
  simp [heq]
@[simp] theorem twoPointLayerCount_hitting4_17_edge :
    twoPointLayerCount hitting4_17_edge = 2 := by rw [twoPointLayerCount_eq_filter_card]; decide
@[simp] theorem twoPointLayerCount_hitting4_17_diag :
    twoPointLayerCount hitting4_17_diag = 1 := by rw [twoPointLayerCount_eq_filter_card]; decide

/-- The two $17$-vertex inclusion-minimal box-hitting sets `hitting4_17_edge` and
`hitting4_17_diag` are not equivalent under `cubeSymmGroup 4`. -/
theorem not_hittingEquiv_hitting4_17_edge_diag :
    ¬ HittingEquiv hitting4_17_edge hitting4_17_diag := by
  intro h; have hc := h.twoPointLayerCount_eq
  rw [twoPointLayerCount_hitting4_17_edge, twoPointLayerCount_hitting4_17_diag] at hc; omega

/-- The two $47$-vertex inclusion-maximal box-free subsets `hitting4_17_edgeᶜ` and
`hitting4_17_diagᶜ` are not equivalent under `cubeSymmGroup 4`. -/
theorem not_configEquiv_compl_hitting4_17_edge_diag :
    ¬ ConfigEquiv (hitting4_17_edgeᶜ) (hitting4_17_diagᶜ) := by
  rw [configEquiv_compl_iff]; exact not_hittingEquiv_hitting4_17_edge_diag

end Papers.arxiv_2011_15010
