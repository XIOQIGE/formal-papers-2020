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

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Cubes, Cauchy-Schwarz Bounds, Symmetries, and Side Diagrams

Foundational definitions and structural lemmas for axis-aligned rectangular boxes in finite
three-dimensional $N \times N \times N$ lattice cubes and rectangles in two-dimensional
$N \times N$ grids, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_15010.GridVertex`, `Papers.arxiv_2011_15010.CubeVertex`
- `Papers.arxiv_2011_15010.rectCorners`, `Papers.arxiv_2011_15010.IsRect2D`,
  `Papers.arxiv_2011_15010.boxCorners`, `Papers.arxiv_2011_15010.IsBox3D`
- `Papers.arxiv_2011_15010.IsRectFree2D`, `Papers.arxiv_2011_15010.IsBoxFree3D`,
  `Papers.arxiv_2011_15010.HitsAllRects2D`, `Papers.arxiv_2011_15010.HitsAllBoxes3D`
- `Papers.arxiv_2011_15010.cubeOrder`, `Papers.arxiv_2011_15010.IsConfiguration3D`,
  `Papers.arxiv_2011_15010.minBoxHittingCard`, `Papers.arxiv_2011_15010.gridOrder2D`,
  `Papers.arxiv_2011_15010.minRectHittingCard`
- `Papers.arxiv_2011_15010.card_lt_sqrt_two_mul_rpow_of_isRectFree2D`,
  `Papers.arxiv_2011_15010.card_lt_two_mul_rpow_of_isBoxFree3D`,
  `Papers.arxiv_2011_15010.cubeOrder_lt_two_mul_rpow`,
  `Papers.arxiv_2011_15010.cubeOrder_isBigO`
- `Papers.arxiv_2011_15010.Axis`, `Papers.arxiv_2011_15010.layer`,
  `Papers.arxiv_2011_15010.IsLayer`, `Papers.arxiv_2011_15010.layerSwap`,
  `Papers.arxiv_2011_15010.cubeRotSymms`, `Papers.arxiv_2011_15010.cubeReflSymms`
- `Papers.arxiv_2011_15010.wreathCubePerm`, `Papers.arxiv_2011_15010.cubeSymmGroup`,
  `Papers.arxiv_2011_15010.mem_cubeSymmGroup_iff`,
  `Papers.arxiv_2011_15010.boxPreservingGroup`, `Papers.arxiv_2011_15010.ConfigEquiv`
- `Papers.arxiv_2011_15010.sideDiagram`, `Papers.arxiv_2011_15010.pairSideDiagram`,
  `Papers.arxiv_2011_15010.hitsAllBoxes3D_iff_forall_axis_pairSideDiagram`,
  `Papers.arxiv_2011_15010.hitsAllBoxes3D_iff_pairSideDiagram_of_axis`

## Source correspondence

- `partone.tex`, `\label{lem:1}` (lines 33–98):
  `card_lt_sqrt_two_mul_rpow_of_isRectFree2D`, `card_lt_two_mul_rpow_of_isBoxFree3D`,
  `cubeOrder_lt_two_mul_rpow`, `cubeOrder_isBigO`.
- `partone.tex`, lines 107–125 and 164:
  `IsConfiguration3D`, `cubeOrder`, `cubeOrder_two`, `minBoxHittingCard_two`,
  `card_configurations_two`, `configEquiv_of_isConfiguration3D_two`.
- `partone.tex`, `\label{lem:2}` (lines 143–162):
  `IsConfiguration3D.map_layerSwap`.
- `partone.tex`, `\label{lem:3}` (lines 166–176):
  `card_cubeRotSymms`, `IsConfiguration3D.map_of_mem_cubeRotSymms`.
- `partone.tex`, `\label{lem:4}` (lines 179–189):
  `card_cubeReflSymms`, `IsConfiguration3D.map_of_mem_cubeReflSymms`.
- `partone.tex`, lines 191–195 and 234–236:
  `cubeSymmGroup`, `boxPreservingGroup`, `cubeSymmGroup_le_boxPreservingGroup`,
  `mem_cubeSymmGroup_iff`, `ConfigEquiv`.
- `partone.tex`, `\label{lem:6}` (lines 298–315):
  `sideDiagram`, `pairSideDiagram`, `hitsAllBoxes3D_iff_forall_axis_pairSideDiagram`,
  `hitsAllBoxes3D_iff_pairSideDiagram_of_axis`.

## Formalization Notes

None.
-/

public section

open scoped Finset BigOperators Asymptotics

namespace Papers.arxiv_2011_15010

/-! ### 1. Grids, Rectangles, Boxes, Hitting Sets, Configurations, and Order -/

/-- A vertex of the two-dimensional $N \times N$ lattice grid. -/
abbrev GridVertex (N : ℕ) : Type := Fin N × Fin N

/-- A vertex of the three-dimensional $N \times N \times N$ lattice cube. -/
abbrev CubeVertex (N : ℕ) : Type := Fin N × Fin N × Fin N

private lemma card_pair_le_two {N : ℕ} (a b : Fin N) : #({a, b} : Finset (Fin N)) ≤ 2 :=
  (Finset.card_insert_le a {b}).trans (by simp)

/-- The corner finset $\{i_1, i_2\} \times \{j_1, j_2\}$ in `GridVertex N`. -/
@[expose] def rectCorners {N : ℕ} (i₁ i₂ j₁ j₂ : Fin N) : Finset (GridVertex N) :=
  ({i₁, i₂} : Finset (Fin N)) ×ˢ ({j₁, j₂} : Finset (Fin N))
theorem rectCorners_def {N : ℕ} (i₁ i₂ j₁ j₂ : Fin N) :
    rectCorners i₁ i₂ j₁ j₂ = ({i₁, i₂} : Finset (Fin N)) ×ˢ ({j₁, j₂} : Finset (Fin N)) := rfl
@[simp, grind =] theorem mem_rectCorners {N : ℕ} {i₁ i₂ j₁ j₂ : Fin N} {p : GridVertex N} :
    p ∈ rectCorners i₁ i₂ j₁ j₂ ↔ (p.1 = i₁ ∨ p.1 = i₂) ∧ (p.2 = j₁ ∨ p.2 = j₂) := by
  simp [rectCorners]

/-- When $i_1 \ne i_2$ and $j_1 \ne j_2$, `rectCorners i₁ i₂ j₁ j₂` has $4$ vertices. -/
theorem card_rectCorners_of_ne {N : ℕ} {i₁ i₂ j₁ j₂ : Fin N} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    #(rectCorners i₁ i₂ j₁ j₂) = 4 := by
  rw [rectCorners_def, Finset.card_product, Finset.card_pair hi, Finset.card_pair hj]

/-- `rectCorners i₁ i₂ j₁ j₂` has $4$ vertices if and only if $i_1 \ne i_2$ and $j_1 \ne j_2$. -/
theorem card_rectCorners_eq_four_iff {N : ℕ} {i₁ i₂ j₁ j₂ : Fin N} :
    #(rectCorners i₁ i₂ j₁ j₂) = 4 ↔ i₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ card_rectCorners_of_ne hi hj⟩
  rw [rectCorners_def, Finset.card_product] at h
  have := card_pair_le_two i₁ i₂; have := card_pair_le_two j₁ j₂
  exact ⟨fun hi ↦ by subst hi; simp at h; omega, fun hj ↦ by subst hj; simp at h; omega⟩

/-- Predicate stating that `R` is the $4$-vertex corner set of a non-degenerate axis-aligned
rectangle in `GridVertex N`. -/
def IsRect2D {N : ℕ} (R : Finset (GridVertex N)) : Prop :=
  ∃ i₁ i₂ j₁ j₂ : Fin N, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ R = rectCorners i₁ i₂ j₁ j₂
theorem isRect2D_iff {N : ℕ} {R : Finset (GridVertex N)} :
    IsRect2D R ↔ ∃ i₁ i₂ j₁ j₂ : Fin N, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ R = rectCorners i₁ i₂ j₁ j₂ := Iff.rfl

/-- Decidability of `IsRect2D`. -/
instance instDecidableIsRect2D {N : ℕ} (R : Finset (GridVertex N)) : Decidable (IsRect2D R) :=
  decidable_of_iff _ isRect2D_iff.symm

/-- Every axis-aligned rectangle in `GridVertex N` has $4$ vertices. -/
theorem IsRect2D.card_eq_four {N : ℕ} {R : Finset (GridVertex N)} (hR : IsRect2D R) : #R = 4 := by
  rcases hR with ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩; exact card_rectCorners_of_ne hi hj
/-- Every axis-aligned rectangle in `GridVertex N` is nonempty. -/
theorem IsRect2D.nonempty {N : ℕ} {R : Finset (GridVertex N)} (hR : IsRect2D R) : R.Nonempty :=
  Finset.card_pos.mp (by have := hR.card_eq_four; omega)

/-- The corner finset $\{i_1, i_2\} \times \{j_1, j_2\} \times \{k_1, k_2\}$ in `CubeVertex N`. -/
@[expose] def boxCorners {N : ℕ} (i₁ i₂ j₁ j₂ k₁ k₂ : Fin N) : Finset (CubeVertex N) :=
  ({i₁, i₂} : Finset (Fin N)) ×ˢ (({j₁, j₂} : Finset (Fin N)) ×ˢ ({k₁, k₂} : Finset (Fin N)))
theorem boxCorners_def {N : ℕ} (i₁ i₂ j₁ j₂ k₁ k₂ : Fin N) :
    boxCorners i₁ i₂ j₁ j₂ k₁ k₂ = ({i₁, i₂} : Finset (Fin N)) ×ˢ
      (({j₁, j₂} : Finset (Fin N)) ×ˢ ({k₁, k₂} : Finset (Fin N))) := rfl
@[simp, grind =] theorem mem_boxCorners {N : ℕ} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin N} {p : CubeVertex N} :
    p ∈ boxCorners i₁ i₂ j₁ j₂ k₁ k₂ ↔
      (p.1 = i₁ ∨ p.1 = i₂) ∧ (p.2.1 = j₁ ∨ p.2.1 = j₂) ∧ (p.2.2 = k₁ ∨ p.2.2 = k₂) := by
  simp [boxCorners]

/-- When each coordinate pair is distinct, `boxCorners i₁ i₂ j₁ j₂ k₁ k₂` has $8$ vertices. -/
theorem card_boxCorners_of_ne {N : ℕ} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin N}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) (hk : k₁ ≠ k₂) : #(boxCorners i₁ i₂ j₁ j₂ k₁ k₂) = 8 := by
  rw [boxCorners_def, Finset.card_product, Finset.card_product,
    Finset.card_pair hi, Finset.card_pair hj, Finset.card_pair hk]

/-- `boxCorners` has $8$ vertices if and only if each coordinate pair is distinct. -/
theorem card_boxCorners_eq_eight_iff {N : ℕ} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin N} :
    #(boxCorners i₁ i₂ j₁ j₂ k₁ k₂) = 8 ↔ i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ k₁ ≠ k₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj, hk⟩ ↦ card_boxCorners_of_ne hi hj hk⟩
  rw [boxCorners_def, Finset.card_product, Finset.card_product] at h
  have := card_pair_le_two i₁ i₂; have := card_pair_le_two j₁ j₂; have := card_pair_le_two k₁ k₂
  exact ⟨fun hi ↦ by subst hi; simp at h; nlinarith,
    fun hj ↦ by subst hj; simp at h; nlinarith, fun hk ↦ by subst hk; simp at h; nlinarith⟩

/-- Predicate stating that `B` is the $8$-vertex corner set of a non-degenerate axis-aligned
rectangular box in `CubeVertex N`. -/
def IsBox3D {N : ℕ} (B : Finset (CubeVertex N)) : Prop :=
  ∃ i₁ i₂ j₁ j₂ k₁ k₂ : Fin N, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ B = boxCorners i₁ i₂ j₁ j₂ k₁ k₂
theorem isBox3D_iff {N : ℕ} {B : Finset (CubeVertex N)} :
    IsBox3D B ↔ ∃ i₁ i₂ j₁ j₂ k₁ k₂ : Fin N,
      i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ B = boxCorners i₁ i₂ j₁ j₂ k₁ k₂ := Iff.rfl

/-- Decidability of `IsBox3D`. -/
instance instDecidableIsBox3D {N : ℕ} (B : Finset (CubeVertex N)) : Decidable (IsBox3D B) :=
  decidable_of_iff _ isBox3D_iff.symm

/-- Every axis-aligned rectangular box in `CubeVertex N` has $8$ vertices. -/
theorem IsBox3D.card_eq_eight {N : ℕ} {B : Finset (CubeVertex N)} (hB : IsBox3D B) : #B = 8 := by
  rcases hB with ⟨i₁, i₂, j₁, j₂, k₁, k₂, hi, hj, hk, rfl⟩
  exact card_boxCorners_of_ne hi hj hk
/-- Every axis-aligned rectangular box in `CubeVertex N` is nonempty. -/
theorem IsBox3D.nonempty {N : ℕ} {B : Finset (CubeVertex N)} (hB : IsBox3D B) : B.Nonempty :=
  Finset.card_pos.mp (by have := hB.card_eq_eight; omega)

/-- In `CubeVertex 2`, the unique rectangular box is `Finset.univ`. -/
theorem isBox3D_iff_eq_univ_two {B : Finset (CubeVertex 2)} : IsBox3D B ↔ B = Finset.univ := by
  refine ⟨fun hB ↦ Finset.eq_univ_of_card B (hB.card_eq_eight.trans (by decide)), ?_⟩
  rintro rfl; refine ⟨0, 1, 0, 1, 0, 1, by decide, by decide, by decide, ?_⟩
  ext ⟨i, j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Predicate stating that `S` contains no axis-aligned rectangle in `GridVertex N`. -/
def IsRectFree2D {N : ℕ} (S : Finset (GridVertex N)) : Prop :=
  ∀ R : Finset (GridVertex N), IsRect2D R → ¬ R ⊆ S
theorem isRectFree2D_iff {N : ℕ} {S : Finset (GridVertex N)} :
    IsRectFree2D S ↔ ∀ R : Finset (GridVertex N), IsRect2D R → ¬ R ⊆ S := Iff.rfl
/-- Decidability of `IsRectFree2D`. -/
instance instDecidableIsRectFree2D {N : ℕ} (S : Finset (GridVertex N)) :
    Decidable (IsRectFree2D S) := decidable_of_iff _ isRectFree2D_iff.symm

/-- Predicate stating that `A` contains no axis-aligned rectangular box in `CubeVertex N`. -/
def IsBoxFree3D {N : ℕ} (A : Finset (CubeVertex N)) : Prop :=
  ∀ B : Finset (CubeVertex N), IsBox3D B → ¬ B ⊆ A
theorem isBoxFree3D_iff {N : ℕ} {A : Finset (CubeVertex N)} :
    IsBoxFree3D A ↔ ∀ B : Finset (CubeVertex N), IsBox3D B → ¬ B ⊆ A := Iff.rfl
/-- Decidability of `IsBoxFree3D`. -/
instance instDecidableIsBoxFree3D {N : ℕ} (A : Finset (CubeVertex N)) :
    Decidable (IsBoxFree3D A) := decidable_of_iff _ isBoxFree3D_iff.symm

@[simp] theorem isRectFree2D_empty (N : ℕ) : IsRectFree2D (∅ : Finset (GridVertex N)) :=
  fun _ hR hsub ↦ hR.nonempty.ne_empty (Finset.subset_empty.mp hsub)
@[simp] theorem isBoxFree3D_empty (N : ℕ) : IsBoxFree3D (∅ : Finset (CubeVertex N)) :=
  fun _ hB hsub ↦ hB.nonempty.ne_empty (Finset.subset_empty.mp hsub)
/-- Any subset of a rectangle-free set in `GridVertex N` is rectangle-free. -/
theorem IsRectFree2D.subset {N : ℕ} {S₁ S₂ : Finset (GridVertex N)}
    (hS : IsRectFree2D S₂) (hsub : S₁ ⊆ S₂) : IsRectFree2D S₁ :=
  fun R hR hR₁ ↦ hS R hR (hR₁.trans hsub)
/-- Any subset of a box-free set in `CubeVertex N` is box-free. -/
theorem IsBoxFree3D.subset {N : ℕ} {A₁ A₂ : Finset (CubeVertex N)}
    (hA : IsBoxFree3D A₂) (hsub : A₁ ⊆ A₂) : IsBoxFree3D A₁ :=
  fun B hB hB₁ ↦ hA B hB (hB₁.trans hsub)

/-- Dual marked-point predicate stating that `M` meets every rectangle in `GridVertex N`. -/
def HitsAllRects2D {N : ℕ} (M : Finset (GridVertex N)) : Prop :=
  ∀ R : Finset (GridVertex N), IsRect2D R → (R ∩ M).Nonempty
theorem hitsAllRects2D_iff {N : ℕ} {M : Finset (GridVertex N)} :
    HitsAllRects2D M ↔ ∀ R : Finset (GridVertex N), IsRect2D R → (R ∩ M).Nonempty := Iff.rfl
/-- Decidability of `HitsAllRects2D`. -/
instance instDecidableHitsAllRects2D {N : ℕ} (M : Finset (GridVertex N)) :
    Decidable (HitsAllRects2D M) := decidable_of_iff _ hitsAllRects2D_iff.symm

/-- Dual marked-point predicate stating that `M` meets every rectangular box in `CubeVertex N`. -/
def HitsAllBoxes3D {N : ℕ} (M : Finset (CubeVertex N)) : Prop :=
  ∀ B : Finset (CubeVertex N), IsBox3D B → (B ∩ M).Nonempty
theorem hitsAllBoxes3D_iff {N : ℕ} {M : Finset (CubeVertex N)} :
    HitsAllBoxes3D M ↔ ∀ B : Finset (CubeVertex N), IsBox3D B → (B ∩ M).Nonempty := Iff.rfl
/-- Decidability of `HitsAllBoxes3D`. -/
instance instDecidableHitsAllBoxes3D {N : ℕ} (M : Finset (CubeVertex N)) :
    Decidable (HitsAllBoxes3D M) := decidable_of_iff _ hitsAllBoxes3D_iff.symm

private lemma inter_compl_nonempty_iff_not_subset {α : Type*} [Fintype α] [DecidableEq α]
    {R S : Finset α} : (R ∩ Sᶜ).Nonempty ↔ ¬ R ⊆ S := by simp [Finset.Nonempty, Finset.subset_iff]

@[simp, grind =] theorem hitsAllRects2D_compl_iff {N : ℕ} {S : Finset (GridVertex N)} :
    HitsAllRects2D (Sᶜ) ↔ IsRectFree2D S := by
  simp [HitsAllRects2D, IsRectFree2D, inter_compl_nonempty_iff_not_subset]
@[simp, grind =] theorem isRectFree2D_compl_iff {N : ℕ} {M : Finset (GridVertex N)} :
    IsRectFree2D (Mᶜ) ↔ HitsAllRects2D M := by rw [← hitsAllRects2D_compl_iff, compl_compl]
@[simp, grind =] theorem hitsAllBoxes3D_compl_iff {N : ℕ} {A : Finset (CubeVertex N)} :
    HitsAllBoxes3D (Aᶜ) ↔ IsBoxFree3D A := by
  simp [HitsAllBoxes3D, IsBoxFree3D, inter_compl_nonempty_iff_not_subset]
@[simp, grind =] theorem isBoxFree3D_compl_iff {N : ℕ} {M : Finset (CubeVertex N)} :
    IsBoxFree3D (Mᶜ) ↔ HitsAllBoxes3D M := by rw [← hitsAllBoxes3D_compl_iff, compl_compl]

private lemma card_univ_cubeVertex (N : ℕ) : #(Finset.univ : Finset (CubeVertex N)) = N ^ 3 := by
  simp [pow_three]
private lemma card_univ_gridVertex (N : ℕ) : #(Finset.univ : Finset (GridVertex N)) = N ^ 2 := by
  simp [sq]
private lemma card_compl_add_card_cube {N : ℕ} (A : Finset (CubeVertex N)) :
    #(Aᶜ) + #A = N ^ 3 := by rw [Finset.card_compl_add_card]; simp [pow_three]
private lemma card_compl_add_card_grid {N : ℕ} (S : Finset (GridVertex N)) :
    #(Sᶜ) + #S = N ^ 2 := by rw [Finset.card_compl_add_card]; simp [sq]

/-- The order of the $N \times N \times N$ cube: maximum cardinality of a box-free subset. -/
@[expose] def cubeOrder (N : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (CubeVertex N))).filter IsBoxFree3D).sup Finset.card
theorem cubeOrder_def (N : ℕ) : cubeOrder N =
    ((Finset.univ : Finset (Finset (CubeVertex N))).filter IsBoxFree3D).sup Finset.card := rfl

/-- Every box-free subset of `CubeVertex N` has cardinality at most `cubeOrder N`. -/
theorem IsBoxFree3D.card_le_cubeOrder {N : ℕ} {A : Finset (CubeVertex N)} (hA : IsBoxFree3D A) :
    #A ≤ cubeOrder N := Finset.le_sup (f := Finset.card) (by simp [hA])

/-- There exists a box-free subset of `CubeVertex N` achieving cardinality `cubeOrder N`. -/
theorem exists_isBoxFree3D_card_eq_cubeOrder (N : ℕ) :
    ∃ A : Finset (CubeVertex N), IsBoxFree3D A ∧ #A = cubeOrder N := by
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup _
    (⟨∅, by simp⟩ : ((Finset.univ : Finset (Finset (CubeVertex N))).filter IsBoxFree3D).Nonempty)
    Finset.card
  exact ⟨A, (Finset.mem_filter.mp hA).2, hcard.symm⟩

/-- The order `cubeOrder N` is at most the total number of cube vertices $N^3$. -/
theorem cubeOrder_le_pow (N : ℕ) : cubeOrder N ≤ N ^ 3 := by
  obtain ⟨A, -, hA⟩ := exists_isBoxFree3D_card_eq_cubeOrder N
  exact hA ▸ (Finset.card_le_univ A).trans_eq (card_univ_cubeVertex N)

/-- A configuration in `CubeVertex N` is a box-free subset of maximum cardinality `cubeOrder N`. -/
def IsConfiguration3D {N : ℕ} (A : Finset (CubeVertex N)) : Prop :=
  IsBoxFree3D A ∧ #A = cubeOrder N
theorem isConfiguration3D_iff {N : ℕ} {A : Finset (CubeVertex N)} :
    IsConfiguration3D A ↔ IsBoxFree3D A ∧ #A = cubeOrder N := Iff.rfl
/-- Decidability of `IsConfiguration3D`. -/
instance instDecidableIsConfiguration3D {N : ℕ} (A : Finset (CubeVertex N)) :
    Decidable (IsConfiguration3D A) := decidable_of_iff _ isConfiguration3D_iff.symm

/-- Every configuration in `CubeVertex N` is inclusion-maximal among box-free subsets. -/
theorem IsConfiguration3D.eq_of_subset {N : ℕ} {A A' : Finset (CubeVertex N)}
    (hA : IsConfiguration3D A) (hA' : IsBoxFree3D A') (hsub : A ⊆ A') : A' = A :=
  (Finset.eq_of_subset_of_card_le hsub (hA'.card_le_cubeOrder.trans_eq hA.2.symm)).symm

/-- Minimum number of vertices that must be removed from `CubeVertex N` to hit every box. -/
@[expose] def minBoxHittingCard (N : ℕ) : ℕ := N ^ 3 - cubeOrder N
theorem minBoxHittingCard_def (N : ℕ) : minBoxHittingCard N = N ^ 3 - cubeOrder N := rfl
/-- Complementary sum identity `cubeOrder N + minBoxHittingCard N = N ^ 3`. -/
theorem cubeOrder_add_minBoxHittingCard (N : ℕ) :
    cubeOrder N + minBoxHittingCard N = N ^ 3 := Nat.add_sub_of_le (cubeOrder_le_pow N)

/-- Every hitting set of all boxes in `CubeVertex N` has size at least `minBoxHittingCard N`. -/
theorem HitsAllBoxes3D.minBoxHittingCard_le_card {N : ℕ} {M : Finset (CubeVertex N)}
    (hM : HitsAllBoxes3D M) : minBoxHittingCard N ≤ #M := by
  rw [minBoxHittingCard_def]
  have := (isBoxFree3D_compl_iff.mpr hM).card_le_cubeOrder; have := card_compl_add_card_cube M
  omega

/-- There exists a box-hitting set in `CubeVertex N` of size `minBoxHittingCard N`. -/
theorem exists_hitsAllBoxes3D_card_eq_minBoxHittingCard (N : ℕ) :
    ∃ M : Finset (CubeVertex N), HitsAllBoxes3D M ∧ #M = minBoxHittingCard N := by
  obtain ⟨A, hA, hcard⟩ := exists_isBoxFree3D_card_eq_cubeOrder N
  refine ⟨Aᶜ, hitsAllBoxes3D_compl_iff.mpr hA, ?_⟩
  rw [minBoxHittingCard_def]; have := card_compl_add_card_cube A; omega

@[simp, grind =] theorem isConfiguration3D_compl_iff {N : ℕ} {M : Finset (CubeVertex N)} :
    IsConfiguration3D (Mᶜ) ↔ HitsAllBoxes3D M ∧ #M = minBoxHittingCard N := by
  rw [isConfiguration3D_iff, isBoxFree3D_compl_iff, minBoxHittingCard_def]
  have := card_compl_add_card_cube M; have := cubeOrder_le_pow N
  exact and_congr_right fun _ ↦ by omega

/-- The order of the $N \times N$ grid: maximum cardinality of a rectangle-free subset. -/
@[expose] def gridOrder2D (N : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (GridVertex N))).filter IsRectFree2D).sup Finset.card
theorem gridOrder2D_def (N : ℕ) : gridOrder2D N =
    ((Finset.univ : Finset (Finset (GridVertex N))).filter IsRectFree2D).sup Finset.card := rfl

/-- Every rectangle-free subset of `GridVertex N` has cardinality at most `gridOrder2D N`. -/
theorem IsRectFree2D.card_le_gridOrder2D {N : ℕ} {S : Finset (GridVertex N)}
    (hS : IsRectFree2D S) : #S ≤ gridOrder2D N := Finset.le_sup (f := Finset.card) (by simp [hS])

/-- There exists a rectangle-free subset of `GridVertex N` achieving `gridOrder2D N`. -/
theorem exists_isRectFree2D_card_eq_gridOrder2D (N : ℕ) :
    ∃ S : Finset (GridVertex N), IsRectFree2D S ∧ #S = gridOrder2D N := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup _
    (⟨∅, by simp⟩ : ((Finset.univ : Finset (Finset (GridVertex N))).filter IsRectFree2D).Nonempty)
    Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard.symm⟩

/-- The grid order `gridOrder2D N` is at most the total number of grid vertices $N^2$. -/
theorem gridOrder2D_le_sq (N : ℕ) : gridOrder2D N ≤ N ^ 2 := by
  obtain ⟨S, -, hS⟩ := exists_isRectFree2D_card_eq_gridOrder2D N
  exact hS ▸ (Finset.card_le_univ S).trans_eq (card_univ_gridVertex N)

/-- A two-dimensional configuration in `GridVertex N` is a maximum rectangle-free subset. -/
def IsConfiguration2D {N : ℕ} (S : Finset (GridVertex N)) : Prop :=
  IsRectFree2D S ∧ #S = gridOrder2D N
theorem isConfiguration2D_iff {N : ℕ} {S : Finset (GridVertex N)} :
    IsConfiguration2D S ↔ IsRectFree2D S ∧ #S = gridOrder2D N := Iff.rfl
/-- Decidability of `IsConfiguration2D`. -/
instance instDecidableIsConfiguration2D {N : ℕ} (S : Finset (GridVertex N)) :
    Decidable (IsConfiguration2D S) := decidable_of_iff _ isConfiguration2D_iff.symm

/-- Minimum number of vertices that must be removed from `GridVertex N` to hit every rectangle. -/
@[expose] def minRectHittingCard (N : ℕ) : ℕ := N ^ 2 - gridOrder2D N
theorem minRectHittingCard_def (N : ℕ) : minRectHittingCard N = N ^ 2 - gridOrder2D N := rfl

/-- Every rectangle-hitting set in `GridVertex N` has size at least `minRectHittingCard N`. -/
theorem HitsAllRects2D.minRectHittingCard_le_card {N : ℕ} {M : Finset (GridVertex N)}
    (hM : HitsAllRects2D M) : minRectHittingCard N ≤ #M := by
  rw [minRectHittingCard_def]
  have := (isRectFree2D_compl_iff.mpr hM).card_le_gridOrder2D; have := card_compl_add_card_grid M
  omega

/-- There exists a rectangle-hitting set in `GridVertex N` of size `minRectHittingCard N`. -/
theorem exists_hitsAllRects2D_card_eq_minRectHittingCard (N : ℕ) :
    ∃ M : Finset (GridVertex N), HitsAllRects2D M ∧ #M = minRectHittingCard N := by
  obtain ⟨S, hS, hcard⟩ := exists_isRectFree2D_card_eq_gridOrder2D N
  refine ⟨Sᶜ, hitsAllRects2D_compl_iff.mpr hS, ?_⟩
  rw [minRectHittingCard_def]; have := card_compl_add_card_grid S; omega

@[simp, grind =] theorem isConfiguration2D_compl_iff {N : ℕ} {M : Finset (GridVertex N)} :
    IsConfiguration2D (Mᶜ) ↔ HitsAllRects2D M ∧ #M = minRectHittingCard N := by
  rw [isConfiguration2D_iff, isRectFree2D_compl_iff, minRectHittingCard_def]
  have := card_compl_add_card_grid M; have := gridOrder2D_le_sq N
  exact and_congr_right fun _ ↦ by omega

/-! #### Exact values for the $2 \times 2 \times 2$ lattice cube -/

/-- A subset of `CubeVertex 2` is box-free if and only if it has at most $7$ vertices. -/
theorem isBoxFree3D_two_iff {A : Finset (CubeVertex 2)} : IsBoxFree3D A ↔ #A ≤ 7 := by
  have huniv : #(Finset.univ : Finset (CubeVertex 2)) = 8 := by decide
  refine ⟨fun hA ↦ ?_, fun hle B hB hsub ↦ ?_⟩
  · have hne : A ≠ Finset.univ := fun h ↦
      hA Finset.univ (isBox3D_iff_eq_univ_two.mpr rfl) (h ▸ Finset.Subset.rfl)
    have hlt : #A < 8 := huniv ▸ Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    omega
  · have hge : 8 ≤ #A := huniv ▸ Finset.card_le_card ((isBox3D_iff_eq_univ_two.mp hB) ▸ hsub)
    omega

/-- The order of the $2 \times 2 \times 2$ lattice cube is $7$. -/
@[simp] theorem cubeOrder_two : cubeOrder 2 = 7 := by
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := exists_isBoxFree3D_card_eq_cubeOrder 2
    exact hcard ▸ isBoxFree3D_two_iff.mp hA
  · let A₀ : Finset (CubeVertex 2) := {((0 : Fin 2), (0 : Fin 2), (0 : Fin 2))}ᶜ
    have hcard : #A₀ = 7 := by decide
    exact hcard ▸ (isBoxFree3D_two_iff.mpr (by omega : #A₀ ≤ 7)).card_le_cubeOrder

/-- Removing $1$ vertex destroys the unique rectangular box in `CubeVertex 2`. -/
@[simp] theorem minBoxHittingCard_two : minBoxHittingCard 2 = 1 := by simp [minBoxHittingCard]
/-- A subset of `CubeVertex 2` is a configuration if and only if it has $7$ vertices. -/
theorem isConfiguration3D_two_iff {A : Finset (CubeVertex 2)} : IsConfiguration3D A ↔ #A = 7 := by
  rw [isConfiguration3D_iff, isBoxFree3D_two_iff, cubeOrder_two]; omega

/-- The $2 \times 2 \times 2$ lattice cube has $8$ distinct configurations. -/
theorem card_configurations_two :
    #((Finset.univ : Finset (Finset (CubeVertex 2))).filter IsConfiguration3D) = 8 := by
  have himg : ((Finset.univ : Finset (Finset (CubeVertex 2))).filter IsConfiguration3D) =
      (Finset.univ : Finset (CubeVertex 2)).image (fun p ↦ ({p} : Finset (CubeVertex 2))ᶜ) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isConfiguration3D_two_iff,
      Finset.mem_image]
    have := card_compl_add_card_cube A
    refine ⟨fun _ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : #(Aᶜ) = 1)
      exact ⟨p, by rw [← hp, compl_compl]⟩
    · subst hp; have := card_compl_add_card_cube ({p} : Finset (CubeVertex 2))
      have : #({p} : Finset (CubeVertex 2)) = 1 := Finset.card_singleton p; omega
  rw [himg, Finset.card_image_of_injective]
  · decide
  · exact fun _ _ hpq ↦ Finset.singleton_injective (by simpa using congrArg Compl.compl hpq)

/-! ### 2. Iterated Cauchy-Schwarz $O(N^{11/4})$ Upper Bound -/

private lemma univ_eq_offDiag_union_diag (N : ℕ) : (Finset.univ : Finset (Fin N × Fin N)) =
    (Finset.univ : Finset (Fin N)).offDiag ∪ (Finset.univ : Finset (Fin N)).diag := by
  ext ⟨a, b⟩; by_cases h : a = b <;> simp [h]
private lemma disjoint_offDiag_diag_univ (N : ℕ) :
    Disjoint (Finset.univ : Finset (Fin N)).offDiag (Finset.univ : Finset (Fin N)).diag :=
  Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦
    (Finset.mem_offDiag.mp h₁).2.2 (Finset.mem_diag.mp h₂).2

private lemma card_grid_eq_sum_row {N : ℕ} (B : Finset (GridVertex N)) :
    #B = ∑ i : Fin N, #(Finset.univ.filter (fun j : Fin N ↦ (i, j) ∈ B)) := by
  have hB : #B = #(Finset.univ.filter (fun p : GridVertex N ↦ p ∈ B)) := by simp
  rw [hB, Finset.card_filter, Fintype.sum_prod_type]; simp_rw [Finset.card_filter]

private lemma sum_sq_row_eq_pairs {N : ℕ} (B : Finset (GridVertex N)) :
    ∑ i : Fin N, #(Finset.univ.filter (fun j : Fin N ↦ (i, j) ∈ B)) ^ 2 =
      ∑ q : Fin N × Fin N,
        #(Finset.univ.filter (fun i : Fin N ↦ (i, q.1) ∈ B ∧ (i, q.2) ∈ B)) := by
  have hsq : ∀ i : Fin N, #(Finset.univ.filter (fun j : Fin N ↦ (i, j) ∈ B)) ^ 2 =
      ∑ q : Fin N × Fin N, if (i, q.1) ∈ B ∧ (i, q.2) ∈ B then 1 else 0 := fun i ↦ by
    rw [sq, ← Finset.card_product, ← Finset.card_filter]; congr 1; ext ⟨j₁, j₂⟩; simp
  simp_rw [hsq]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ (Finset.card_filter _ _).symm

private lemma card_sq_lt_two_mul_cube_of_isRectFree2D {N : ℕ} {B : Finset (GridVertex N)}
    (hN : 1 ≤ N) (hB : IsRectFree2D B) : (#B) ^ 2 < 2 * N ^ 3 := by
  let r : Fin N → ℕ := fun i ↦ #(Finset.univ.filter (fun j : Fin N ↦ (i, j) ∈ B))
  have hcs : (#B) ^ 2 ≤ (∑ i : Fin N, (r i) ^ 2) * N := by
    have h1 : (#B) ^ 2 = (∑ i : Fin N, r i * 1) ^ 2 := by simp [r, card_grid_eq_sum_row B]
    exact h1 ▸ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r (fun _ ↦ 1)).trans_eq (by simp)
  have hpair : ∑ i : Fin N, (r i) ^ 2 ≤ (N * N - N) + N * N := by
    rw [sum_sq_row_eq_pairs, univ_eq_offDiag_union_diag N,
      Finset.sum_union (disjoint_offDiag_diag_univ N)]
    refine add_le_add ((Finset.sum_le_sum (g := fun _ ↦ 1) fun q hq ↦ ?_).trans_eq
      (by simp [Finset.offDiag_card]))
      ((Finset.sum_le_sum (g := fun _ ↦ N) fun _ _ ↦
        (Finset.card_le_univ _).trans_eq (by simp)).trans_eq (by simp))
    rw [Finset.card_le_one]; intro i₁ hi₁ i₂ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    by_contra hne
    apply hB (rectCorners i₁ i₂ q.1 q.2)
      ⟨i₁, i₂, q.1, q.2, hne, (Finset.mem_offDiag.mp hq).2.2, rfl⟩
    rintro ⟨u, v⟩ huv; rcases mem_rectCorners.mp huv with ⟨rfl | rfl, rfl | rfl⟩
    exacts [hi₁.1, hi₁.2, hi₂.1, hi₂.2]
  have hlt : ((N * N - N) + N * N) * N < 2 * N ^ 3 := by
    have : (N * N - N + N * N) * N + N * N = 2 * N ^ 3 := by zify [Nat.le_mul_self N]; ring
    have : 0 < N * N := Nat.mul_pos (by omega) (by omega); omega
  exact lt_of_le_of_lt (hcs.trans (Nat.mul_le_mul_right N hpair)) hlt

/-- Any rectangle-free subset `B` of `GridVertex N` ($N \ge 1$) satisfies
$|B| < \sqrt{2}\, N^{3/2}$. -/
theorem card_lt_sqrt_two_mul_rpow_of_isRectFree2D {N : ℕ} {B : Finset (GridVertex N)}
    (hN : 1 ≤ N) (hB : IsRectFree2D B) : (#B : ℝ) < Real.sqrt 2 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 * (N : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hnat : ((#B : ℝ)) ^ 2 < 2 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_sq_lt_two_mul_cube_of_isRectFree2D hN hB
  have hrhs_sq : (Real.sqrt 2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 2 * (N : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul hN0]; norm_num
  nlinarith

/-- For every $N \ge 1$, the 2D grid order satisfies `gridOrder2D N < √2 * N ^ (3 / 2)`. -/
theorem gridOrder2D_lt_sqrt_two_mul_rpow {N : ℕ} (hN : 1 ≤ N) :
    (gridOrder2D N : ℝ) < Real.sqrt 2 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨B, hB, hcard⟩ := exists_isRectFree2D_card_eq_gridOrder2D N
  exact hcard ▸ card_lt_sqrt_two_mul_rpow_of_isRectFree2D hN hB

/-- The two-dimensional grid order satisfies `gridOrder2D N = O(N ^ (3 / 2))` as `N → ∞`. -/
theorem gridOrder2D_isBigO :
    (fun N : ℕ ↦ (gridOrder2D N : ℝ)) =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((3 : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 2) (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (gridOrder2D_lt_sqrt_two_mul_rpow hN).le

private def zSlice2D {N : ℕ} (A : Finset (CubeVertex N)) (k : Fin N) : Finset (GridVertex N) :=
  Finset.univ.filter (fun p : GridVertex N ↦ (p.1, p.2, k) ∈ A)

private lemma isRectFree2D_inter_zSlice2D {N : ℕ} {A : Finset (CubeVertex N)} (hA : IsBoxFree3D A)
    {k₁ k₂ : Fin N} (hk : k₁ ≠ k₂) : IsRectFree2D (zSlice2D A k₁ ∩ zSlice2D A k₂) := by
  rintro R ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩ hsub
  apply hA (boxCorners i₁ i₂ j₁ j₂ k₁ k₂) ⟨i₁, i₂, j₁, j₂, k₁, k₂, hi, hj, hk, rfl⟩
  intro ⟨i, j, k⟩ hmem; rw [mem_boxCorners] at hmem
  have hij := hsub ((mem_rectCorners (p := (i, j))).mpr ⟨hmem.1, hmem.2.1⟩)
  simp only [Finset.mem_inter, zSlice2D, Finset.mem_filter, Finset.mem_univ, true_and] at hij
  rcases hmem.2.2 with rfl | rfl; exacts [hij.1, hij.2]

private lemma card_cube_eq_sum_fiber {N : ℕ} (A : Finset (CubeVertex N)) :
    #A = ∑ p : GridVertex N, #(Finset.univ.filter (fun k : Fin N ↦ (p.1, p.2, k) ∈ A)) := by
  have hA : #A = #(Finset.univ.filter (fun x : CubeVertex N ↦ x ∈ A)) := by simp
  rw [hA, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.card_filter]

private lemma sum_sq_fiber_eq_zSlice_pairs {N : ℕ} (A : Finset (CubeVertex N)) :
    ∑ p : GridVertex N, #(Finset.univ.filter (fun k : Fin N ↦ (p.1, p.2, k) ∈ A)) ^ 2 =
      ∑ q : Fin N × Fin N, #(zSlice2D A q.1 ∩ zSlice2D A q.2) := by
  have hsq : ∀ p : GridVertex N,
      #(Finset.univ.filter (fun k : Fin N ↦ (p.1, p.2, k) ∈ A)) ^ 2 =
        ∑ q : Fin N × Fin N, if p ∈ zSlice2D A q.1 ∩ zSlice2D A q.2 then 1 else 0 := fun p ↦ by
    rw [sq, ← Finset.card_product, ← Finset.card_filter]; congr 1; ext ⟨k₁, k₂⟩; simp [zSlice2D]
  simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.card_filter]; congr 1; ext x; simp

/-- Any box-free subset `A` of `CubeVertex N` ($N \ge 1$) satisfies $|A| < 2\, N^{11/4}$. -/
theorem card_lt_two_mul_rpow_of_isBoxFree3D {N : ℕ} {A : Finset (CubeVertex N)}
    (hN : 1 ≤ N) (hA : IsBoxFree3D A) : (#A : ℝ) < 2 * (N : ℝ) ^ ((11 : ℝ) / 4) := by
  let c : GridVertex N → ℕ := fun p ↦ #(Finset.univ.filter (fun k : Fin N ↦ (p.1, p.2, k) ∈ A))
  have hcs_nat : (#A) ^ 2 ≤
      (∑ q : Fin N × Fin N, #(zSlice2D A q.1 ∩ zSlice2D A q.2)) * N ^ 2 := by
    rw [← sum_sq_fiber_eq_zSlice_pairs]
    have h1 : (#A) ^ 2 = (∑ p : GridVertex N, c p * 1) ^ 2 := by simp [c, card_cube_eq_sum_fiber A]
    rw [h1]; refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun _ ↦ 1)).trans_eq ?_
    have hc : ∑ _p : GridVertex N, (1 : ℕ) ^ 2 = N ^ 2 := by simp [sq]
    rw [hc]
  have hcs : (#A : ℝ) ^ 2 ≤
      (∑ q : Fin N × Fin N, (#(zSlice2D A q.1 ∩ zSlice2D A q.2) : ℝ)) * (N : ℝ) ^ 2 := by
    exact_mod_cast hcs_nat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hoff : ∑ q ∈ (Finset.univ : Finset (Fin N)).offDiag,
      (#(zSlice2D A q.1 ∩ zSlice2D A q.2) : ℝ) ≤ Real.sqrt 2 * (N : ℝ) ^ ((7 : ℝ) / 2) := by
    refine (Finset.sum_le_sum fun q hq ↦ (card_lt_sqrt_two_mul_rpow_of_isRectFree2D hN
      (isRectFree2D_inter_zSlice2D hA (Finset.mem_offDiag.mp hq).2.2)).le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hle : (#(Finset.univ : Finset (Fin N)).offDiag : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast (by simp [Finset.offDiag_card, sq] :
        #(Finset.univ : Finset (Fin N)).offDiag ≤ N ^ 2)
    refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]; norm_num
  have hdiag : ∑ q ∈ (Finset.univ : Finset (Fin N)).diag,
      (#(zSlice2D A q.1 ∩ zSlice2D A q.2) : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 2) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (N : ℝ) ^ 2) fun _ _ ↦ by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (card_univ_gridVertex N)).trans ?_
    rw [Finset.sum_const, Finset.diag_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    exact h3 ▸ Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hsum_le : ∑ q : Fin N × Fin N, (#(zSlice2D A q.1 ∩ zSlice2D A q.2) : ℝ) ≤
      (Real.sqrt 2 + 1) * (N : ℝ) ^ ((7 : ℝ) / 2) := by
    rw [univ_eq_offDiag_union_diag N, Finset.sum_union (disjoint_offDiag_diag_univ N)]; linarith
  have hsq_le : (#A : ℝ) ^ 2 ≤ (Real.sqrt 2 + 1) * (N : ℝ) ^ ((11 : ℝ) / 2) :=
    (hcs.trans (mul_le_mul_of_nonneg_right hsum_le (by positivity))).trans_eq
      (by rw [mul_assoc, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]; norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrpow_pos : 0 < (N : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
  have hrhs_nonneg : 0 ≤ 2 * (N : ℝ) ^ ((11 : ℝ) / 4) := by positivity
  have hrhs_sq : (2 * (N : ℝ) ^ ((11 : ℝ) / 4)) ^ 2 = 4 * (N : ℝ) ^ ((11 : ℝ) / 2) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((11 : ℝ) / 4)) 2, ← Real.rpow_mul hNpos.le]
    norm_num
  nlinarith

/-- For every $N \ge 1$, $\mathrm{cubeOrder}(N) < 2\, N^{11/4}$. -/
theorem cubeOrder_lt_two_mul_rpow {N : ℕ} (hN : 1 ≤ N) :
    (cubeOrder N : ℝ) < 2 * (N : ℝ) ^ ((11 : ℝ) / 4) := by
  obtain ⟨A, hA, hcard⟩ := exists_isBoxFree3D_card_eq_cubeOrder N
  exact hcard ▸ card_lt_two_mul_rpow_of_isBoxFree3D hN hA

/-- The order of the $N \times N \times N$ lattice cube is $O(N^{11/4})$ as $N \to \infty$. -/
theorem cubeOrder_isBigO :
    (fun N : ℕ ↦ (cubeOrder N : ℝ)) =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((11 : ℝ) / 4)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (cubeOrder_lt_two_mul_rpow hN).le

/-! ### 3. Coordinate Axes, Layers, Cube Symmetries $G$, and Box-Preserving Group $H$ -/

/-- The three coordinate axes of the three-dimensional lattice cube. -/
inductive Axis : Type
  /-- The first (`x`) coordinate axis. -/
  | x
  /-- The second (`y`) coordinate axis. -/
  | y
  /-- The third (`z`) coordinate axis. -/
  | z
  deriving DecidableEq

/-- Explicit `Fintype` instance on `Axis` with universe `{Axis.x, Axis.y, Axis.z}`. -/
instance instFintypeAxis : Fintype Axis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> simp

@[simp] theorem card_axis : Fintype.card Axis = 3 := rfl

/-- Extract the coordinate of `p : CubeVertex N` along axis `a`. -/
@[expose] def coord {N : ℕ} (a : Axis) (p : CubeVertex N) : Fin N :=
  match a with | .x => p.1 | .y => p.2.1 | .z => p.2.2
@[simp, grind =] theorem coord_x {N : ℕ} (p : CubeVertex N) : coord .x p = p.1 := rfl
@[simp, grind =] theorem coord_y {N : ℕ} (p : CubeVertex N) : coord .y p = p.2.1 := rfl
@[simp, grind =] theorem coord_z {N : ℕ} (p : CubeVertex N) : coord .z p = p.2.2 := rfl

/-- Two vertices of `CubeVertex N` are equal when their coordinates agree along every axis. -/
theorem CubeVertex.ext_coord {N : ℕ} {p q : CubeVertex N}
    (h : ∀ a : Axis, coord a p = coord a q) : p = q := by
  rcases p with ⟨_, _, _⟩; rcases q with ⟨_, _, _⟩
  exact Prod.ext (h .x) (Prod.ext (h .y) (h .z))

/-- Canonical bijection between `CubeVertex N` and `Fin 3 → Fin N`. -/
@[expose] def cubeVertexEquivFn (N : ℕ) : CubeVertex N ≃ (Fin 3 → Fin N) where
  toFun p c := match c with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  invFun v := (v 0, v 1, v 2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv v := by ext c; fin_cases c <;> rfl
@[simp, grind =] theorem cubeVertexEquivFn_zero {N : ℕ} (p : CubeVertex N) :
    cubeVertexEquivFn N p 0 = p.1 := rfl
@[simp, grind =] theorem cubeVertexEquivFn_one {N : ℕ} (p : CubeVertex N) :
    cubeVertexEquivFn N p 1 = p.2.1 := rfl
@[simp, grind =] theorem cubeVertexEquivFn_two {N : ℕ} (p : CubeVertex N) :
    cubeVertexEquivFn N p 2 = p.2.2 := rfl
theorem cubeVertexEquivFn_symm_apply {N : ℕ} (v : Fin 3 → Fin N) :
    (cubeVertexEquivFn N).symm v = (v 0, v 1, v 2) := rfl

/-- The X-layer $\{p \in \mathrm{CubeVertex}(N) \mid p_1 = i\}$ parallel to the $yz$-plane. -/
@[expose] def xLayer {N : ℕ} (i : Fin N) : Finset (CubeVertex N) :=
  Finset.univ.filter (fun p ↦ p.1 = i)
/-- The Y-layer $\{p \in \mathrm{CubeVertex}(N) \mid p_2 = j\}$ parallel to the $xz$-plane. -/
@[expose] def yLayer {N : ℕ} (j : Fin N) : Finset (CubeVertex N) :=
  Finset.univ.filter (fun p ↦ p.2.1 = j)
/-- The Z-layer $\{p \in \mathrm{CubeVertex}(N) \mid p_3 = k\}$ parallel to the $xy$-plane. -/
@[expose] def zLayer {N : ℕ} (k : Fin N) : Finset (CubeVertex N) :=
  Finset.univ.filter (fun p ↦ p.2.2 = k)
/-- The layer along axis `a` at coordinate index `t`. -/
@[expose] def layer {N : ℕ} (a : Axis) (t : Fin N) : Finset (CubeVertex N) :=
  match a with | .x => xLayer t | .y => yLayer t | .z => zLayer t

@[simp, grind =] theorem mem_xLayer {N : ℕ} {i : Fin N} {p : CubeVertex N} :
    p ∈ xLayer i ↔ p.1 = i := by simp [xLayer]
@[simp, grind =] theorem mem_yLayer {N : ℕ} {j : Fin N} {p : CubeVertex N} :
    p ∈ yLayer j ↔ p.2.1 = j := by simp [yLayer]
@[simp, grind =] theorem mem_zLayer {N : ℕ} {k : Fin N} {p : CubeVertex N} :
    p ∈ zLayer k ↔ p.2.2 = k := by simp [zLayer]
@[simp, grind =] theorem layer_x {N : ℕ} (i : Fin N) : layer .x i = xLayer i := rfl
@[simp, grind =] theorem layer_y {N : ℕ} (j : Fin N) : layer .y j = yLayer j := rfl
@[simp, grind =] theorem layer_z {N : ℕ} (k : Fin N) : layer .z k = zLayer k := rfl
@[simp, grind =] theorem mem_layer {N : ℕ} {a : Axis} {t : Fin N} {p : CubeVertex N} :
    p ∈ layer a t ↔ coord a p = t := by cases a <;> simp

/-- Predicate stating that `L` is a two-dimensional $N \times N$ layer in `CubeVertex N`. -/
def IsLayer {N : ℕ} (L : Finset (CubeVertex N)) : Prop := ∃ (a : Axis) (t : Fin N), L = layer a t
theorem isLayer_iff {N : ℕ} {L : Finset (CubeVertex N)} :
    IsLayer L ↔ ∃ (a : Axis) (t : Fin N), L = layer a t := Iff.rfl
/-- Decidability of `IsLayer`. -/
instance instDecidableIsLayer {N : ℕ} (L : Finset (CubeVertex N)) : Decidable (IsLayer L) :=
  decidable_of_iff _ isLayer_iff.symm

private def offAxisWitness {N : ℕ} (a : Axis) (t s : Fin N) : CubeVertex N :=
  match a with | .x => (t, s, s) | .y => (s, t, s) | .z => (s, s, t)

/-- For every $N \ge 2$, there are $3N$ distinct layers in the $N \times N \times N$ cube. -/
theorem card_isLayer {N : ℕ} (hN : 2 ≤ N) :
    #((Finset.univ : Finset (Finset (CubeVertex N))).filter IsLayer) = 3 * N := by
  have himg : ((Finset.univ : Finset (Finset (CubeVertex N))).filter IsLayer) =
      (Finset.univ : Finset (Axis × Fin N)).image (fun q ↦ layer q.1 q.2) := by
    ext L; simp [IsLayer, eq_comm]
  rw [himg, Finset.card_image_of_injective]
  · simp [card_axis]
  · rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ heq; dsimp only at heq
    by_cases ha : a₁ = a₂
    · subst ha
      have hmem : (t₁, t₁, t₁) ∈ layer a₁ t₁ := by cases a₁ <;> simp
      rw [heq] at hmem; have ht : t₁ = t₂ := by cases a₁ <;> simpa using hmem
      simp [ht]
    · exfalso
      let s : Fin N := if t₂.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hs : s ≠ t₂ := fun hst ↦ by
        have hv := congrArg Fin.val hst; dsimp [s] at hv; split_ifs at hv with ht2 <;> simp_all
      have hp₁ : offAxisWitness a₁ t₁ s ∈ layer a₁ t₁ := by cases a₁ <;> simp [offAxisWitness]
      rw [heq, mem_layer] at hp₁
      have hp₂ : coord a₂ (offAxisWitness a₁ t₁ s) = s := by
        cases a₁ <;> cases a₂ <;> simp_all [offAxisWitness]
      exact hs (hp₂ ▸ hp₁)

/-- Partitioning a subset `M` of `CubeVertex N` into layers along axis `a` sums its size. -/
theorem card_eq_sum_card_inter_layer {N : ℕ} (a : Axis) (M : Finset (CubeVertex N)) :
    #M = ∑ t : Fin N, #(M ∩ layer a t) := by
  have hpart : M = Finset.univ.biUnion (fun t : Fin N ↦ M ∩ layer a t) := by ext p; simp
  conv_lhs => rw [hpart]
  refine Finset.card_biUnion fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  simp only [Finset.mem_inter, mem_layer] at hp₁ hp₂; exact hne (hp₁.2.symm.trans hp₂.2)

/-- Order-reversing involution `i ↦ N - 1 - i` on `Fin N`. -/
@[expose] def finRev {N : ℕ} : Equiv.Perm (Fin N) where
  toFun i := ⟨N - 1 - i.1, by omega⟩
  invFun i := ⟨N - 1 - i.1, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega
@[simp, grind =] theorem val_finRev {N : ℕ} (i : Fin N) : (finRev i).1 = N - 1 - i.1 := rfl
@[simp, grind =] theorem finRev_finRev {N : ℕ} (i : Fin N) : finRev (finRev i) = i :=
  finRev.left_inv i
@[simp] theorem finRev_symm {N : ℕ} : (@finRev N).symm = finRev := rfl

/-- Wreath-product permutation of `CubeVertex N` sending `p` (via `cubeVertexEquivFn N`) to
`fun c ↦ σ c (p (π c))`. -/
@[expose] def wreathCubePerm {N : ℕ} (π : Equiv.Perm (Fin 3))
    (σ : Fin 3 → Equiv.Perm (Fin N)) : Equiv.Perm (CubeVertex N) :=
  (cubeVertexEquivFn N).trans <|
    (({ toFun := fun v c ↦ σ c (v (π c))
        invFun := fun w d ↦ (σ (π.symm d)).symm (w (π.symm d))
        left_inv := fun v ↦ by ext d; simp
        right_inv := fun w ↦ by ext c; simp } : Equiv.Perm (Fin 3 → Fin N)).trans
      (cubeVertexEquivFn N).symm)
@[simp, grind =] theorem cubeVertexEquivFn_wreathCubePerm {N : ℕ} (π : Equiv.Perm (Fin 3))
    (σ : Fin 3 → Equiv.Perm (Fin N)) (p : CubeVertex N) (c : Fin 3) :
    cubeVertexEquivFn N (wreathCubePerm π σ p) c = σ c (cubeVertexEquivFn N p (π c)) := by
  simp [wreathCubePerm]
@[simp] theorem wreathCubePerm_one_one {N : ℕ} :
    wreathCubePerm (1 : Equiv.Perm (Fin 3)) (1 : Fin 3 → Equiv.Perm (Fin N)) = 1 := by
  ext ⟨_, _, _⟩ : 1; rfl

/-- Composition formula for wreath-product permutations of `CubeVertex N`. -/
theorem wreathCubePerm_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin 3))
    (σ₁ σ₂ : Fin 3 → Equiv.Perm (Fin N)) : wreathCubePerm π₁ σ₁ * wreathCubePerm π₂ σ₂ =
      wreathCubePerm (π₂ * π₁) (fun c ↦ σ₁ c * σ₂ (π₁ c)) := by
  ext p : 1; apply (cubeVertexEquivFn N).injective; ext c; simp

/-- Inverse formula for a wreath-product permutation of `CubeVertex N`. -/
theorem wreathCubePerm_inv {N : ℕ} (π : Equiv.Perm (Fin 3)) (σ : Fin 3 → Equiv.Perm (Fin N)) :
    (wreathCubePerm π σ)⁻¹ = wreathCubePerm π⁻¹ (fun c ↦ (σ (π⁻¹ c))⁻¹) := by
  rw [inv_eq_iff_mul_eq_one, wreathCubePerm_mul]
  have hσ : (fun c ↦ σ c * (σ (π⁻¹ (π c)))⁻¹) = 1 := by ext c x; simp
  rw [inv_mul_cancel, hσ, wreathCubePerm_one_one]

/-- Apply a permutation `σ : Equiv.Perm (Fin N)` to the coordinate along axis `a`. -/
@[expose] def coordPerm {N : ℕ} (a : Axis) (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (CubeVertex N) :=
  match a with
  | .x => Equiv.prodCongr σ (Equiv.refl _)
  | .y => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl _))
  | .z => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) σ)
@[simp, grind =] theorem coordPerm_x_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j k : Fin N) :
    coordPerm .x σ (i, j, k) = (σ i, j, k) := rfl
@[simp, grind =] theorem coordPerm_y_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j k : Fin N) :
    coordPerm .y σ (i, j, k) = (i, σ j, k) := rfl
@[simp, grind =] theorem coordPerm_z_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j k : Fin N) :
    coordPerm .z σ (i, j, k) = (i, j, σ k) := rfl
@[simp] theorem coordPerm_one {N : ℕ} (a : Axis) : coordPerm a (1 : Equiv.Perm (Fin N)) = 1 := by
  ext ⟨_, _, _⟩ : 1; cases a <;> rfl
/-- Applying `σ₁ * σ₂` along axis `a` factors as `coordPerm a σ₁ * coordPerm a σ₂`. -/
theorem coordPerm_mul {N : ℕ} (a : Axis) (σ₁ σ₂ : Equiv.Perm (Fin N)) :
    coordPerm a (σ₁ * σ₂) = coordPerm a σ₁ * coordPerm a σ₂ := by
  ext ⟨_, _, _⟩ : 1; cases a <;> rfl
/-- Expressing `coordPerm a σ` as a wreath-product permutation with trivial axis permutation. -/
theorem coordPerm_eq_wreathCubePerm {N : ℕ} (a : Axis) (σ : Equiv.Perm (Fin N)) :
    coordPerm a σ = wreathCubePerm 1 (match a with
      | .x => fun c ↦ if c = 0 then σ else 1
      | .y => fun c ↦ if c = 1 then σ else 1
      | .z => fun c ↦ if c = 2 then σ else 1) := by
  ext ⟨_, _, _⟩ : 1; apply (cubeVertexEquivFn N).injective; ext c : 1
  cases a <;> fin_cases c <;> rfl

/-- Transposition of two parallel layers `t₁` and `t₂` along axis `a`. -/
@[expose] def layerSwap {N : ℕ} (a : Axis) (t₁ t₂ : Fin N) : Equiv.Perm (CubeVertex N) :=
  coordPerm a (Equiv.swap t₁ t₂)
theorem layerSwap_def {N : ℕ} (a : Axis) (t₁ t₂ : Fin N) :
    layerSwap a t₁ t₂ = coordPerm a (Equiv.swap t₁ t₂) := rfl

/-- Signed axis permutation of `[0, N - 1]^3`, permuting axes via `π` and reversing axis `c`
via `finRev` when `flips c = true`. -/
@[expose] def signedCubePerm {N : ℕ} (π : Equiv.Perm (Fin 3)) (flips : Fin 3 → Bool) :
    Equiv.Perm (CubeVertex N) :=
  wreathCubePerm π (fun c ↦ if flips c then finRev else 1)
theorem signedCubePerm_def {N : ℕ} (π : Equiv.Perm (Fin 3)) (flips : Fin 3 → Bool) :
    signedCubePerm (N := N) π flips =
      wreathCubePerm π (fun c ↦ if flips c then finRev else 1) := rfl

private lemma cubeVertexEquivFn_const {N : ℕ} (z : Fin N) (d : Fin 3) :
    cubeVertexEquivFn N (z, z, z) d = z := by fin_cases d <;> rfl

/-- For `N ≥ 2`, distinct pairs `(π, flips)` yield distinct signed permutations of the cube. -/
theorem signedCubePerm_injective {N : ℕ} (hN : 2 ≤ N) : Function.Injective
    (fun p : Equiv.Perm (Fin 3) × (Fin 3 → Bool) ↦ signedCubePerm (N := N) p.1 p.2) := by
  rintro ⟨π₁, flips₁⟩ ⟨π₂, flips₂⟩ heq
  let z : Fin N := ⟨0, by omega⟩; let o : Fin N := ⟨N - 1, by omega⟩
  have hzo : z ≠ o := fun h ↦ by have hv := congrArg Fin.val h; dsimp [z, o] at hv; omega
  have hrev_z : finRev z = o := by ext; dsimp [finRev, z, o]
  have hflips : flips₁ = flips₂ := by
    ext c
    have hc := congrArg (fun f : Equiv.Perm (CubeVertex N) ↦
      cubeVertexEquivFn N (f (z, z, z)) c) heq
    simp only [signedCubePerm, cubeVertexEquivFn_wreathCubePerm, cubeVertexEquivFn_const] at hc
    cases h₁ : flips₁ c <;> cases h₂ : flips₂ c
    · rfl
    · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, hrev_z, Equiv.Perm.coe_one, id_eq] at hc
      exact False.elim (hzo hc)
    · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, hrev_z, Equiv.Perm.coe_one, id_eq] at hc
      exact False.elim (hzo hc.symm)
    · rfl
  subst hflips
  have hπ : π₁ = π₂ := by
    ext c : 1
    let v : Fin 3 → Fin N := fun d ↦ if d = π₁ c then o else z
    have hc := congrArg (fun f : Equiv.Perm (CubeVertex N) ↦
      cubeVertexEquivFn N (f ((cubeVertexEquivFn N).symm v)) c) heq
    simp only [signedCubePerm, cubeVertexEquivFn_wreathCubePerm, Equiv.apply_symm_apply] at hc
    have hv_eq : v (π₁ c) = v (π₂ c) := (if flips₁ c then finRev else 1).injective hc
    dsimp [v] at hv_eq; split_ifs at hv_eq with h₁ h₂ h₂
    exacts [h₂.symm, False.elim (hzo hv_eq.symm), False.elim (h₁ rfl), False.elim (h₁ rfl)]
  subst hπ; rfl

/-- Parameter configurations `(π, flips)` for the $24$ proper rotational symmetries of the cube. -/
@[expose] def cubeRotConfigs : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :=
  Finset.univ.filter (fun p ↦
    Equiv.Perm.sign p.1 = (-1 : ℤˣ) ^ #(Finset.univ.filter (fun c : Fin 3 ↦ p.2 c = true)))
/-- There are $24$ rotational parameter configurations in `cubeRotConfigs`. -/
theorem card_cubeRotConfigs : #cubeRotConfigs = 24 := by decide

/-- The $24$ rotational symmetries of the $N \times N \times N$ lattice cube. -/
@[expose] def cubeRotSymms (N : ℕ) : Finset (Equiv.Perm (CubeVertex N)) :=
  cubeRotConfigs.image (fun p ↦ signedCubePerm p.1 p.2)

/-- For every $N \ge 2$, `cubeRotSymms N` consists of $24$ distinct permutations. -/
theorem card_cubeRotSymms {N : ℕ} (hN : 2 ≤ N) : #(cubeRotSymms N) = 24 := by
  rw [cubeRotSymms, Finset.card_image_of_injective _ (signedCubePerm_injective hN),
    card_cubeRotConfigs]

/-- Parameter configurations `(π, flips)` for the $10$ reflectional symmetries of the cube
(the identity together with the $3$ coordinate-plane and $6$ diagonal-plane reflections). -/
@[expose] def cubeReflConfigs : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :=
  {(1, fun _ ↦ false)} ∪
    (Finset.univ.image (fun c₀ : Fin 3 ↦ (1, fun c ↦ decide (c = c₀)))) ∪
    (((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun q ↦ q.1 < q.2)).image
      (fun q ↦ (Equiv.swap q.1 q.2, fun _ ↦ false))) ∪
    (((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun q ↦ q.1 < q.2)).image
      (fun q ↦ (Equiv.swap q.1 q.2, fun c ↦ decide (c = q.1 ∨ c = q.2))))
/-- There are $10$ reflectional parameter configurations in `cubeReflConfigs`. -/
theorem card_cubeReflConfigs : #cubeReflConfigs = 10 := by decide

/-- The $10$ reflectional symmetries of the $N \times N \times N$ lattice cube. -/
@[expose] def cubeReflSymms (N : ℕ) : Finset (Equiv.Perm (CubeVertex N)) :=
  cubeReflConfigs.image (fun p ↦ signedCubePerm p.1 p.2)

/-- For every $N \ge 2$, `cubeReflSymms N` consists of $10$ distinct permutations. -/
theorem card_cubeReflSymms {N : ℕ} (hN : 2 ≤ N) : #(cubeReflSymms N) = 10 := by
  rw [cubeReflSymms, Finset.card_image_of_injective _ (signedCubePerm_injective hN),
    card_cubeReflConfigs]

/-- Generating set of cube symmetries: layer swaps, cube rotations, and cube reflections. -/
def cubeSymmGenerators (N : ℕ) : Set (Equiv.Perm (CubeVertex N)) :=
  {f | ∃ (a : Axis) (t₁ t₂ : Fin N), f = layerSwap a t₁ t₂} ∪
    (cubeRotSymms N : Set (Equiv.Perm (CubeVertex N))) ∪
    (cubeReflSymms N : Set (Equiv.Perm (CubeVertex N)))

/-- The symmetry group $G$ of `CubeVertex N` generated by layer swaps, rotations, and
reflections. -/
def cubeSymmGroup (N : ℕ) : Subgroup (Equiv.Perm (CubeVertex N)) :=
  Subgroup.closure (cubeSymmGenerators N)

/-- Every parallel-layer transposition `layerSwap a t₁ t₂` belongs to `cubeSymmGroup N`. -/
theorem layerSwap_mem_cubeSymmGroup {N : ℕ} (a : Axis) (t₁ t₂ : Fin N) :
    layerSwap a t₁ t₂ ∈ cubeSymmGroup N :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨a, t₁, t₂, rfl⟩))
/-- Every rotational symmetry of the cube belongs to `cubeSymmGroup N`. -/
theorem mem_cubeSymmGroup_of_mem_cubeRotSymms {N : ℕ} {f : Equiv.Perm (CubeVertex N)}
    (hf : f ∈ cubeRotSymms N) : f ∈ cubeSymmGroup N := Subgroup.subset_closure (Or.inl (Or.inr hf))
/-- Every reflectional symmetry of the cube belongs to `cubeSymmGroup N`. -/
theorem mem_cubeSymmGroup_of_mem_cubeReflSymms {N : ℕ} {f : Equiv.Perm (CubeVertex N)}
    (hf : f ∈ cubeReflSymms N) : f ∈ cubeSymmGroup N := Subgroup.subset_closure (Or.inr hf)

/-- Any coordinate permutation `coordPerm a σ` along axis `a` belongs to `cubeSymmGroup N`. -/
theorem coordPerm_mem_cubeSymmGroup {N : ℕ} (a : Axis) (σ : Equiv.Perm (Fin N)) :
    coordPerm a σ ∈ cubeSymmGroup N := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [coordPerm_one]; exact (cubeSymmGroup N).one_mem
  | swap_mul τ x y _ ih =>
    rw [coordPerm_mul, ← layerSwap_def]
    exact (cubeSymmGroup N).mul_mem (layerSwap_mem_cubeSymmGroup a x y) ih

private lemma swap_mem_cubeReflConfigs_of_lt {c₁ c₂ : Fin 3} (hlt : c₁ < c₂) :
    (Equiv.swap c₁ c₂, fun _ : Fin 3 ↦ false) ∈ cubeReflConfigs := by
  simp only [cubeReflConfigs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨(c₁, c₂), hlt, rfl⟩)

private lemma axisSwap_mem_cubeSymmGroup {N : ℕ} {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    wreathCubePerm (N := N) (Equiv.swap c₁ c₂) 1 ∈ cubeSymmGroup N := by
  have hcfg : (Equiv.swap c₁ c₂, fun _ : Fin 3 ↦ false) ∈ cubeReflConfigs := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact swap_mem_cubeReflConfigs_of_lt hlt
    · exact Equiv.swap_comm c₂ c₁ ▸ swap_mem_cubeReflConfigs_of_lt hgt
  exact mem_cubeSymmGroup_of_mem_cubeReflSymms (Finset.mem_image.mpr ⟨_, hcfg, rfl⟩)

private lemma wreathCubePerm_one_mem_cubeSymmGroup {N : ℕ} (π : Equiv.Perm (Fin 3)) :
    wreathCubePerm (N := N) π 1 ∈ cubeSymmGroup N := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [wreathCubePerm_one_one]; exact (cubeSymmGroup N).one_mem
  | swap_mul τ c₁ c₂ hne ih =>
    have hmul : wreathCubePerm (N := N) (Equiv.swap c₁ c₂ * τ) 1 =
        wreathCubePerm τ 1 * wreathCubePerm (Equiv.swap c₁ c₂) 1 := by
      ext p : 1; apply (cubeVertexEquivFn N).injective; ext c : 1; simp
    exact hmul ▸ (cubeSymmGroup N).mul_mem ih (axisSwap_mem_cubeSymmGroup hne)

/-- Complete characterization of `cubeSymmGroup N`: a permutation of `CubeVertex N` belongs to
$G$ if and only if it is a wreath-product symmetry `wreathCubePerm π σ`. -/
theorem mem_cubeSymmGroup_iff {N : ℕ} (f : Equiv.Perm (CubeVertex N)) :
    f ∈ cubeSymmGroup N ↔
      ∃ (π : Equiv.Perm (Fin 3)) (σ : Fin 3 → Equiv.Perm (Fin N)), f = wreathCubePerm π σ := by
  constructor
  · let W : Subgroup (Equiv.Perm (CubeVertex N)) :=
      { carrier := {g | ∃ π σ, g = wreathCubePerm π σ}
        one_mem' := ⟨1, 1, wreathCubePerm_one_one.symm⟩
        mul_mem' := fun ⟨π₁, σ₁, h₁⟩ ⟨π₂, σ₂, h₂⟩ ↦
          ⟨π₂ * π₁, fun c ↦ σ₁ c * σ₂ (π₁ c), h₁ ▸ h₂ ▸ wreathCubePerm_mul π₁ π₂ σ₁ σ₂⟩
        inv_mem' := fun ⟨π, σ, h⟩ ↦ ⟨π⁻¹, fun c ↦ (σ (π⁻¹ c))⁻¹, h ▸ wreathCubePerm_inv π σ⟩ }
    have hle : cubeSymmGroup N ≤ W := by
      rw [cubeSymmGroup, Subgroup.closure_le]
      rintro g ((⟨a, t₁, t₂, rfl⟩ | hg) | hg)
      · exact ⟨1, _, coordPerm_eq_wreathCubePerm a (Equiv.swap t₁ t₂)⟩
      · rcases Finset.mem_image.mp hg with ⟨⟨π, _⟩, -, rfl⟩; exact ⟨π, _, rfl⟩
      · rcases Finset.mem_image.mp hg with ⟨⟨π, _⟩, -, rfl⟩; exact ⟨π, _, rfl⟩
    exact fun hf ↦ hle hf
  · rintro ⟨π, σ, rfl⟩
    have hfac : wreathCubePerm π σ = wreathCubePerm 1 σ * wreathCubePerm π 1 := by
      ext p : 1; apply (cubeVertexEquivFn N).injective; ext c : 1; simp
    have h1σ : wreathCubePerm 1 σ =
        coordPerm .x (σ 0) * (coordPerm .y (σ 1) * coordPerm .z (σ 2)) := by
      ext ⟨_, _, _⟩ : 1; apply (cubeVertexEquivFn N).injective; ext c : 1; fin_cases c <;> rfl
    rw [hfac, h1σ]
    exact (cubeSymmGroup N).mul_mem
      ((cubeSymmGroup N).mul_mem (coordPerm_mem_cubeSymmGroup .x (σ 0))
        ((cubeSymmGroup N).mul_mem (coordPerm_mem_cubeSymmGroup .y (σ 1))
          (coordPerm_mem_cubeSymmGroup .z (σ 2))))
      (wreathCubePerm_one_mem_cubeSymmGroup π)

private lemma map_one_perm {α : Type*} (S : Finset α) :
    S.map (1 : Equiv.Perm α).toEmbedding = S := by ext x; simp [Equiv.Perm.one_def]
private lemma map_mul_perm {α : Type*} (S : Finset α) (f g : Equiv.Perm α) :
    S.map (f * g).toEmbedding = (S.map g.toEmbedding).map f.toEmbedding := by
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨g x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
private lemma map_inv_map_perm {α : Type*} (S : Finset α) (f : Equiv.Perm α) :
    (S.map f.toEmbedding).map f⁻¹.toEmbedding = S := by
  rw [← map_mul_perm, inv_mul_cancel, map_one_perm]

/-- Predicate stating that `f` maps every $8$-vertex rectangular box in `CubeVertex N` to a box. -/
def IsBoxPreserving {N : ℕ} (f : Equiv.Perm (CubeVertex N)) : Prop :=
  ∀ B : Finset (CubeVertex N), IsBox3D B → IsBox3D (B.map f.toEmbedding)
theorem isBoxPreserving_iff {N : ℕ} {f : Equiv.Perm (CubeVertex N)} :
    IsBoxPreserving f ↔ ∀ B : Finset (CubeVertex N), IsBox3D B → IsBox3D (B.map f.toEmbedding) :=
  Iff.rfl

/-- Every wreath-product permutation of `CubeVertex N` is box-preserving. -/
theorem isBoxPreserving_wreathCubePerm {N : ℕ} (π : Equiv.Perm (Fin 3))
    (σ : Fin 3 → Equiv.Perm (Fin N)) : IsBoxPreserving (wreathCubePerm π σ) := by
  rintro B ⟨i₁, i₂, j₁, j₂, k₁, k₂, hi, hj, hk, rfl⟩
  let u₁ : Fin 3 → Fin N := ![i₁, j₁, k₁]; let u₂ : Fin 3 → Fin N := ![i₂, j₂, k₂]
  have hne : ∀ d : Fin 3, u₁ d ≠ u₂ d := fun d ↦ by fin_cases d <;> assumption
  have hi' := (σ 0).injective.ne (hne (π 0))
  have hj' := (σ 1).injective.ne (hne (π 1))
  have hk' := (σ 2).injective.ne (hne (π 2))
  refine ⟨σ 0 (u₁ (π 0)), σ 0 (u₂ (π 0)), σ 1 (u₁ (π 1)), σ 1 (u₂ (π 1)),
    σ 2 (u₁ (π 2)), σ 2 (u₂ (π 2)), hi', hj', hk', Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro q hq; rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
    rw [mem_boxCorners] at hp ⊢
    have hp_fn : ∀ d : Fin 3, cubeVertexEquivFn N p d = u₁ d ∨
        cubeVertexEquivFn N p d = u₂ d := fun d ↦ by fin_cases d; exacts [hp.1, hp.2.1, hp.2.2]
    have hcoord : ∀ c : Fin 3,
        cubeVertexEquivFn N (wreathCubePerm π σ p) c = σ c (u₁ (π c)) ∨
          cubeVertexEquivFn N (wreathCubePerm π σ p) c = σ c (u₂ (π c)) := fun c ↦ by
      rw [cubeVertexEquivFn_wreathCubePerm]; rcases hp_fn (π c) with h | h <;> simp [h]
    exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
  · rw [Finset.card_map, card_boxCorners_of_ne hi hj hk, card_boxCorners_of_ne hi' hj' hk']

/-- The subgroup $H$ of `Equiv.Perm (CubeVertex N)` consisting of all box-preserving vertex
bijections. -/
def boxPreservingGroup (N : ℕ) : Subgroup (Equiv.Perm (CubeVertex N)) where
  carrier := {f | IsBoxPreserving f}
  one_mem' B hB := by rwa [map_one_perm]
  mul_mem' {f g} hf hg B hB := by rw [map_mul_perm]; exact hf _ (hg B hB)
  inv_mem' {f} hf := by
    let boxes : Finset (Finset (CubeVertex N)) := Finset.univ.filter IsBox3D
    let φ : Finset (CubeVertex N) → Finset (CubeVertex N) := fun B ↦ B.map f.toEmbedding
    have hsub : boxes.image φ ⊆ boxes := fun B' hB' ↦ by
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      simp only [boxes, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢; exact hf B hB
    have heq : boxes.image φ = boxes := Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective boxes (Finset.map_injective f.toEmbedding)).ge
    intro B hB
    have hmem : B ∈ boxes.image φ := by rw [heq]; simp [boxes, hB]
    rcases Finset.mem_image.mp hmem with ⟨B', hB', rfl⟩
    simp only [boxes, Finset.mem_filter, Finset.mem_univ, true_and] at hB'
    simpa [φ, map_inv_map_perm] using hB'
@[simp, grind =] theorem mem_boxPreservingGroup_iff {N : ℕ} {f : Equiv.Perm (CubeVertex N)} :
    f ∈ boxPreservingGroup N ↔ IsBoxPreserving f := Iff.rfl

/-- Every cube symmetry in $G$ is box-preserving ($G \le H$). -/
theorem cubeSymmGroup_le_boxPreservingGroup (N : ℕ) :
    cubeSymmGroup N ≤ boxPreservingGroup N := by
  intro f hf; rcases (mem_cubeSymmGroup_iff f).mp hf with ⟨π, σ, rfl⟩
  exact isBoxPreserving_wreathCubePerm π σ

/-- The inverse of a box-preserving permutation of `CubeVertex N` is box-preserving. -/
theorem IsBoxPreserving.inv {N : ℕ} {f : Equiv.Perm (CubeVertex N)} (hf : IsBoxPreserving f) :
    IsBoxPreserving f⁻¹ := (boxPreservingGroup N).inv_mem hf
/-- Every box-preserving permutation maps a box-free subset of `CubeVertex N` to a box-free set. -/
theorem IsBoxPreserving.map_isBoxFree3D {N : ℕ} {f : Equiv.Perm (CubeVertex N)}
    (hf : IsBoxPreserving f) {A : Finset (CubeVertex N)} (hA : IsBoxFree3D A) :
    IsBoxFree3D (A.map f.toEmbedding) := by
  intro B hB hsub; apply hA (B.map f⁻¹.toEmbedding) (hf.inv B hB)
  have hmap := (Finset.map_subset_map (f := f⁻¹.toEmbedding)).mpr hsub
  rwa [map_inv_map_perm] at hmap

/-- Every box-preserving permutation sends a configuration to a configuration. -/
theorem IsBoxPreserving.map_isConfiguration3D {N : ℕ} {f : Equiv.Perm (CubeVertex N)}
    (hf : IsBoxPreserving f) {A : Finset (CubeVertex N)} (hA : IsConfiguration3D A) :
    IsConfiguration3D (A.map f.toEmbedding) :=
  ⟨hf.map_isBoxFree3D hA.1, (Finset.card_map _).trans hA.2⟩

/-- Permuting any two parallel layers along any axis sends a configuration to a configuration. -/
theorem IsConfiguration3D.map_layerSwap {N : ℕ} {A : Finset (CubeVertex N)}
    (hA : IsConfiguration3D A) (a : Axis) (t₁ t₂ : Fin N) :
    IsConfiguration3D (A.map (layerSwap a t₁ t₂).toEmbedding) :=
  (cubeSymmGroup_le_boxPreservingGroup N
    (layerSwap_mem_cubeSymmGroup a t₁ t₂)).map_isConfiguration3D hA

/-- Every rotational symmetry of the cube sends a configuration to a configuration. -/
theorem IsConfiguration3D.map_of_mem_cubeRotSymms {N : ℕ} {A : Finset (CubeVertex N)}
    (hA : IsConfiguration3D A) {f : Equiv.Perm (CubeVertex N)} (hf : f ∈ cubeRotSymms N) :
    IsConfiguration3D (A.map f.toEmbedding) :=
  (cubeSymmGroup_le_boxPreservingGroup N
    (mem_cubeSymmGroup_of_mem_cubeRotSymms hf)).map_isConfiguration3D hA

/-- Every reflectional symmetry of the cube sends a configuration to a configuration. -/
theorem IsConfiguration3D.map_of_mem_cubeReflSymms {N : ℕ} {A : Finset (CubeVertex N)}
    (hA : IsConfiguration3D A) {f : Equiv.Perm (CubeVertex N)} (hf : f ∈ cubeReflSymms N) :
    IsConfiguration3D (A.map f.toEmbedding) :=
  (cubeSymmGroup_le_boxPreservingGroup N
    (mem_cubeSymmGroup_of_mem_cubeReflSymms hf)).map_isConfiguration3D hA

/-- Equivalence of subsets of `CubeVertex N` under the action of `cubeSymmGroup N`. -/
def ConfigEquiv {N : ℕ} (A₁ A₂ : Finset (CubeVertex N)) : Prop :=
  ∃ g ∈ cubeSymmGroup N, A₂ = A₁.map g.toEmbedding
theorem configEquiv_iff {N : ℕ} {A₁ A₂ : Finset (CubeVertex N)} :
    ConfigEquiv A₁ A₂ ↔ ∃ g ∈ cubeSymmGroup N, A₂ = A₁.map g.toEmbedding := Iff.rfl

/-- Dual symmetry equivalence of box-hitting (marked) vertex sets under `cubeSymmGroup N`. -/
def HittingEquiv {N : ℕ} (M₁ M₂ : Finset (CubeVertex N)) : Prop :=
  ∃ g ∈ cubeSymmGroup N, M₂ = M₁.map g.toEmbedding
theorem hittingEquiv_iff {N : ℕ} {M₁ M₂ : Finset (CubeVertex N)} :
    HittingEquiv M₁ M₂ ↔ ∃ g ∈ cubeSymmGroup N, M₂ = M₁.map g.toEmbedding := Iff.rfl

private lemma compl_map_perm {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (g : Equiv.Perm α) : (S.map g.toEmbedding)ᶜ = Sᶜ.map g.toEmbedding := by
  ext y; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hy ↦ ⟨g.symm y, fun hs ↦ hy ⟨g.symm y, hs, by simp⟩, by simp⟩,
    fun ⟨x, hx, hgy⟩ ⟨x', hx', hgx⟩ ↦ hx (g.injective (hgx.trans hgy.symm) ▸ hx')⟩

/-- Reflexivity of symmetry equivalence `ConfigEquiv` on subsets of `CubeVertex N`. -/
@[refl] theorem ConfigEquiv.refl {N : ℕ} (A : Finset (CubeVertex N)) : ConfigEquiv A A :=
  ⟨1, (cubeSymmGroup N).one_mem, (map_one_perm A).symm⟩
/-- Symmetry of `ConfigEquiv` on subsets of `CubeVertex N`. -/
@[symm] theorem ConfigEquiv.symm {N : ℕ} {A₁ A₂ : Finset (CubeVertex N)}
    (h : ConfigEquiv A₁ A₂) : ConfigEquiv A₂ A₁ := by
  rcases h with ⟨g, hg, rfl⟩
  exact ⟨g⁻¹, (cubeSymmGroup N).inv_mem hg, (map_inv_map_perm A₁ g).symm⟩
/-- Transitivity of `ConfigEquiv` on subsets of `CubeVertex N`. -/
theorem ConfigEquiv.trans {N : ℕ} {A₁ A₂ A₃ : Finset (CubeVertex N)}
    (h₁₂ : ConfigEquiv A₁ A₂) (h₂₃ : ConfigEquiv A₂ A₃) : ConfigEquiv A₁ A₃ := by
  rcases h₁₂ with ⟨g₁, hg₁, rfl⟩; rcases h₂₃ with ⟨g₂, hg₂, rfl⟩
  exact ⟨g₂ * g₁, (cubeSymmGroup N).mul_mem hg₂ hg₁, (map_mul_perm A₁ g₂ g₁).symm⟩
/-- `ConfigEquiv` is an equivalence relation on subsets of `CubeVertex N`. -/
theorem equivalence_configEquiv (N : ℕ) : Equivalence (@ConfigEquiv N) :=
  ⟨ConfigEquiv.refl, ConfigEquiv.symm, ConfigEquiv.trans⟩

/-- Reflexivity of symmetry equivalence `HittingEquiv` on subsets of `CubeVertex N`. -/
@[refl] theorem HittingEquiv.refl {N : ℕ} (M : Finset (CubeVertex N)) : HittingEquiv M M :=
  ConfigEquiv.refl M
/-- Symmetry of `HittingEquiv` on subsets of `CubeVertex N`. -/
@[symm] theorem HittingEquiv.symm {N : ℕ} {M₁ M₂ : Finset (CubeVertex N)}
    (h : HittingEquiv M₁ M₂) : HittingEquiv M₂ M₁ := ConfigEquiv.symm h
/-- Transitivity of `HittingEquiv` on subsets of `CubeVertex N`. -/
theorem HittingEquiv.trans {N : ℕ} {M₁ M₂ M₃ : Finset (CubeVertex N)}
    (h₁₂ : HittingEquiv M₁ M₂) (h₂₃ : HittingEquiv M₂ M₃) : HittingEquiv M₁ M₃ :=
  ConfigEquiv.trans h₁₂ h₂₃

@[simp, grind =] theorem hittingEquiv_compl_iff {N : ℕ} {A₁ A₂ : Finset (CubeVertex N)} :
    HittingEquiv (A₁ᶜ) (A₂ᶜ) ↔ ConfigEquiv A₁ A₂ := by
  refine ⟨fun ⟨g, hg, heq⟩ ↦ ?_, fun ⟨g, hg, h⟩ ↦ ⟨g, hg, h ▸ compl_map_perm A₁ g⟩⟩
  have hc := congrArg Compl.compl heq
  rw [compl_compl, compl_map_perm, compl_compl] at hc; exact ⟨g, hg, hc⟩
@[simp, grind =] theorem configEquiv_compl_iff {N : ℕ} {M₁ M₂ : Finset (CubeVertex N)} :
    ConfigEquiv (M₁ᶜ) (M₂ᶜ) ↔ HittingEquiv M₁ M₂ := by
  rw [← hittingEquiv_compl_iff, compl_compl, compl_compl]

/-- `IsConfiguration3D` is invariant under cube symmetry equivalence `ConfigEquiv`. -/
theorem ConfigEquiv.isConfiguration3D_iff {N : ℕ} {A₁ A₂ : Finset (CubeVertex N)}
    (h : ConfigEquiv A₁ A₂) : IsConfiguration3D A₁ ↔ IsConfiguration3D A₂ :=
  ⟨fun h₁ ↦ by
     rcases h with ⟨g, hg, rfl⟩
     exact (cubeSymmGroup_le_boxPreservingGroup N hg).map_isConfiguration3D h₁,
   fun h₂ ↦ by
     rcases h.symm with ⟨g, hg, rfl⟩
     exact (cubeSymmGroup_le_boxPreservingGroup N hg).map_isConfiguration3D h₂⟩

/-- If `ConfigEquiv A₁ A₂` and `A₁ᶜ` hits all boxes, then `A₂ᶜ` also hits all boxes. -/
theorem ConfigEquiv.hitsAllBoxes3D_compl {N : ℕ} {A₁ A₂ : Finset (CubeVertex N)}
    (h : ConfigEquiv A₁ A₂) (h₁ : HitsAllBoxes3D (A₁ᶜ)) : HitsAllBoxes3D (A₂ᶜ) := by
  rw [hitsAllBoxes3D_compl_iff] at h₁ ⊢
  rcases h with ⟨g, hg, rfl⟩; exact (cubeSymmGroup_le_boxPreservingGroup N hg).map_isBoxFree3D h₁

/-- All $8$ configurations of `CubeVertex 2` are equivalent under `cubeSymmGroup 2`. -/
theorem configEquiv_of_isConfiguration3D_two {A₁ A₂ : Finset (CubeVertex 2)}
    (h₁ : IsConfiguration3D A₁) (h₂ : IsConfiguration3D A₂) : ConfigEquiv A₁ A₂ := by
  rw [isConfiguration3D_two_iff] at h₁ h₂
  have := card_compl_add_card_cube A₁; have := card_compl_add_card_cube A₂
  obtain ⟨⟨i₁, j₁, k₁⟩, hp₁⟩ := Finset.card_eq_one.mp (by omega : #(A₁ᶜ) = 1)
  obtain ⟨⟨i₂, j₂, k₂⟩, hp₂⟩ := Finset.card_eq_one.mp (by omega : #(A₂ᶜ) = 1)
  rw [← hittingEquiv_compl_iff, hp₁, hp₂]
  let g := layerSwap .x i₁ i₂ * (layerSwap .y j₁ j₂ * layerSwap .z k₁ k₂)
  refine ⟨g, (cubeSymmGroup 2).mul_mem (layerSwap_mem_cubeSymmGroup .x i₁ i₂)
    ((cubeSymmGroup 2).mul_mem (layerSwap_mem_cubeSymmGroup .y j₁ j₂)
      (layerSwap_mem_cubeSymmGroup .z k₁ k₂)), ?_⟩
  have hgp : g (i₁, j₁, k₁) = (i₂, j₂, k₂) := by simp [g, layerSwap, Equiv.Perm.mul_def]
  simp [hgp]

/-! ### 4. Orthogonal Projections, Side Diagrams, and Pairwise Layer Characterization -/

/-- Orthogonal projection of a cube vertex onto `GridVertex N` along axis `a` (`Axis.x` views
from the right, `Axis.y` from the front, and `Axis.z` from the top). -/
@[expose] def projAlongAxis {N : ℕ} (a : Axis) (p : CubeVertex N) : GridVertex N :=
  match a with | .x => (p.2.1, p.2.2) | .y => (p.1, p.2.2) | .z => (p.1, p.2.1)
@[simp, grind =] theorem projAlongAxis_x {N : ℕ} (i j k : Fin N) :
    projAlongAxis .x (i, j, k) = (j, k) := rfl
@[simp, grind =] theorem projAlongAxis_y {N : ℕ} (i j k : Fin N) :
    projAlongAxis .y (i, j, k) = (i, k) := rfl
@[simp, grind =] theorem projAlongAxis_z {N : ℕ} (i j k : Fin N) :
    projAlongAxis .z (i, j, k) = (i, j) := rfl

/-- Reconstruct a cube vertex from its coordinate `t` along axis `a` and projection `q`. -/
@[expose] def liftAlongAxis {N : ℕ} (a : Axis) (t : Fin N) (q : GridVertex N) : CubeVertex N :=
  match a with | .x => (t, q.1, q.2) | .y => (q.1, t, q.2) | .z => (q.1, q.2, t)
@[simp, grind =] theorem coord_liftAlongAxis {N : ℕ} (a : Axis) (t : Fin N) (q : GridVertex N) :
    coord a (liftAlongAxis a t q) = t := by cases a <;> rfl
@[simp, grind =] theorem projAlongAxis_liftAlongAxis {N : ℕ} (a : Axis) (t : Fin N)
    (q : GridVertex N) : projAlongAxis a (liftAlongAxis a t q) = q := by cases a <;> rfl
@[simp, grind =] theorem liftAlongAxis_coord_projAlongAxis {N : ℕ} (a : Axis)
    (p : CubeVertex N) : liftAlongAxis a (coord a p) (projAlongAxis a p) = p := by
  rcases p with ⟨_, _, _⟩; cases a <;> rfl

/-- The side diagram obtained by projecting the marked vertices of `M` lying in the parallel
layers indexed by `I` along axis `a` onto `GridVertex N`. -/
@[expose] def sideDiagram {N : ℕ} (a : Axis) (I : Finset (Fin N))
    (M : Finset (CubeVertex N)) : Finset (GridVertex N) :=
  (M.filter (fun p ↦ coord a p ∈ I)).image (projAlongAxis a)
theorem sideDiagram_def {N : ℕ} (a : Axis) (I : Finset (Fin N)) (M : Finset (CubeVertex N)) :
    sideDiagram a I M = (M.filter (fun p ↦ coord a p ∈ I)).image (projAlongAxis a) := rfl
/-- Expressing `sideDiagram a I M` as the projection of `M` intersected with the union of layers. -/
theorem sideDiagram_eq_image_inter_biUnion {N : ℕ} (a : Axis) (I : Finset (Fin N))
    (M : Finset (CubeVertex N)) :
    sideDiagram a I M = (M ∩ I.biUnion (layer a)).image (projAlongAxis a) :=
  congrArg (Finset.image (projAlongAxis a)) (by ext p; simp)
@[simp, grind =] theorem mem_sideDiagram {N : ℕ} {a : Axis} {I : Finset (Fin N)}
    {M : Finset (CubeVertex N)} {q : GridVertex N} :
    q ∈ sideDiagram a I M ↔ ∃ t ∈ I, liftAlongAxis a t q ∈ M := by
  simp only [sideDiagram, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨p, ⟨hp, ht⟩, hq⟩ ↦ ⟨coord a p, ht, by simpa [← hq] using hp⟩,
    fun ⟨t, ht, hmem⟩ ↦ ⟨liftAlongAxis a t q, ⟨hmem, by simpa using ht⟩, by simp⟩⟩

/-- The side diagram of two parallel layers `t₁` and `t₂` along axis `a`. -/
@[expose] def pairSideDiagram {N : ℕ} (a : Axis) (t₁ t₂ : Fin N)
    (M : Finset (CubeVertex N)) : Finset (GridVertex N) :=
  sideDiagram a {t₁, t₂} M
theorem pairSideDiagram_def {N : ℕ} (a : Axis) (t₁ t₂ : Fin N) (M : Finset (CubeVertex N)) :
    pairSideDiagram a t₁ t₂ M = sideDiagram a {t₁, t₂} M := rfl
@[simp, grind =] theorem mem_pairSideDiagram {N : ℕ} {a : Axis} {t₁ t₂ : Fin N}
    {M : Finset (CubeVertex N)} {q : GridVertex N} :
    q ∈ pairSideDiagram a t₁ t₂ M ↔ liftAlongAxis a t₁ q ∈ M ∨ liftAlongAxis a t₂ q ∈ M := by
  simp [pairSideDiagram]

/-- The cardinality of `pairSideDiagram a t₁ t₂ M` is at most the sum of its two layer sizes. -/
theorem card_pairSideDiagram_le {N : ℕ} (a : Axis) (t₁ t₂ : Fin N) (M : Finset (CubeVertex N)) :
    #(pairSideDiagram a t₁ t₂ M) ≤ #(M ∩ layer a t₁) + #(M ∩ layer a t₂) := by
  have hsub : M.filter (fun p ↦ coord a p ∈ ({t₁, t₂} : Finset (Fin N))) ⊆
      (M ∩ layer a t₁) ∪ (M ∩ layer a t₂) := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_inter, mem_layer] at hp ⊢
    exact hp.2.imp (fun h ↦ ⟨hp.1, h⟩) (fun h ↦ ⟨hp.1, h⟩)
  exact Finset.card_image_le.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))

private def liftBoxAlongAxis {N : ℕ} (a : Axis) (t₁ t₂ u₁ u₂ v₁ v₂ : Fin N) :
    Finset (CubeVertex N) :=
  match a with
  | .x => boxCorners t₁ t₂ u₁ u₂ v₁ v₂
  | .y => boxCorners u₁ u₂ t₁ t₂ v₁ v₂
  | .z => boxCorners u₁ u₂ v₁ v₂ t₁ t₂
private lemma mem_liftBoxAlongAxis {N : ℕ} {a : Axis} {t₁ t₂ u₁ u₂ v₁ v₂ : Fin N}
    {p : CubeVertex N} : p ∈ liftBoxAlongAxis a t₁ t₂ u₁ u₂ v₁ v₂ ↔
      (coord a p = t₁ ∨ coord a p = t₂) ∧ projAlongAxis a p ∈ rectCorners u₁ u₂ v₁ v₂ := by
  rcases p with ⟨i, j, k⟩; cases a <;> simp [liftBoxAlongAxis] <;> tauto
private lemma isBox3D_liftBoxAlongAxis {N : ℕ} {a : Axis} {t₁ t₂ u₁ u₂ v₁ v₂ : Fin N}
    (ht : t₁ ≠ t₂) (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) :
    IsBox3D (liftBoxAlongAxis a t₁ t₂ u₁ u₂ v₁ v₂) := by
  cases a
  exacts [⟨t₁, t₂, u₁, u₂, v₁, v₂, ht, hu, hv, rfl⟩, ⟨u₁, u₂, t₁, t₂, v₁, v₂, hu, ht, hv, rfl⟩,
    ⟨u₁, u₂, v₁, v₂, t₁, t₂, hu, hv, ht, rfl⟩]

private lemma liftBoxAlongAxis_inter_nonempty_iff {N : ℕ} (a : Axis)
    (t₁ t₂ u₁ u₂ v₁ v₂ : Fin N) (M : Finset (CubeVertex N)) :
    (liftBoxAlongAxis a t₁ t₂ u₁ u₂ v₁ v₂ ∩ M).Nonempty ↔
      (rectCorners u₁ u₂ v₁ v₂ ∩ pairSideDiagram a t₁ t₂ M).Nonempty := by
  constructor
  · rintro ⟨p, hp⟩; rw [Finset.mem_inter, mem_liftBoxAlongAxis] at hp
    refine ⟨projAlongAxis a p, Finset.mem_inter.mpr ⟨hp.1.2, mem_pairSideDiagram.mpr ?_⟩⟩
    have heq := liftAlongAxis_coord_projAlongAxis a p
    rcases hp.1.1 with ht | ht <;> [left; right] <;> (rw [ht] at heq; exact heq.symm ▸ hp.2)
  · rintro ⟨q, hq⟩; rw [Finset.mem_inter, mem_pairSideDiagram] at hq
    rcases hq.2 with h₁ | h₂ <;> [refine ⟨liftAlongAxis a t₁ q, ?_⟩;
      refine ⟨liftAlongAxis a t₂ q, ?_⟩]
    · exact Finset.mem_inter.mpr ⟨mem_liftBoxAlongAxis.mpr ⟨by simp, by simpa using hq.1⟩, h₁⟩
    · exact Finset.mem_inter.mpr ⟨mem_liftBoxAlongAxis.mpr ⟨by simp, by simpa using hq.1⟩, h₂⟩

/-- Along any fixed viewing axis `a` (right, front, or top), a marked set `M` hits every
axis-aligned rectangular box in `CubeVertex N` if and only if for every pair of distinct layers
`t₁ ≠ t₂` along `a`, their side diagram hits every rectangle in `GridVertex N`. -/
theorem hitsAllBoxes3D_iff_pairSideDiagram_of_axis {N : ℕ} (a : Axis)
    (M : Finset (CubeVertex N)) : HitsAllBoxes3D M ↔
      ∀ t₁ t₂ : Fin N, t₁ ≠ t₂ → HitsAllRects2D (pairSideDiagram a t₁ t₂ M) := by
  constructor
  · rintro hM t₁ t₂ ht R ⟨u₁, u₂, v₁, v₂, hu, hv, rfl⟩
    rw [← liftBoxAlongAxis_inter_nonempty_iff]; exact hM _ (isBox3D_liftBoxAlongAxis ht hu hv)
  · rintro hside B ⟨i₁, i₂, j₁, j₂, k₁, k₂, hi, hj, hk, rfl⟩
    cases a
    · change (liftBoxAlongAxis .x i₁ i₂ j₁ j₂ k₁ k₂ ∩ M).Nonempty
      rw [liftBoxAlongAxis_inter_nonempty_iff]; exact hside i₁ i₂ hi _ ⟨j₁, j₂, k₁, k₂, hj, hk, rfl⟩
    · change (liftBoxAlongAxis .y j₁ j₂ i₁ i₂ k₁ k₂ ∩ M).Nonempty
      rw [liftBoxAlongAxis_inter_nonempty_iff]; exact hside j₁ j₂ hj _ ⟨i₁, i₂, k₁, k₂, hi, hk, rfl⟩
    · change (liftBoxAlongAxis .z k₁ k₂ i₁ i₂ j₁ j₂ ∩ M).Nonempty
      rw [liftBoxAlongAxis_inter_nonempty_iff]; exact hside k₁ k₂ hk _ ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩

/-- A marked set `M` hits every axis-aligned rectangular box in `CubeVertex N` if and only if
for every pair of distinct parallel layers along every coordinate axis, their side diagram hits
every rectangle in `GridVertex N`. -/
theorem hitsAllBoxes3D_iff_forall_axis_pairSideDiagram {N : ℕ} (M : Finset (CubeVertex N)) :
    HitsAllBoxes3D M ↔
      ∀ (a : Axis) (t₁ t₂ : Fin N), t₁ ≠ t₂ → HitsAllRects2D (pairSideDiagram a t₁ t₂ M) :=
  ⟨fun hM a ↦ (hitsAllBoxes3D_iff_pairSideDiagram_of_axis a M).mp hM,
   fun hall ↦ (hitsAllBoxes3D_iff_pairSideDiagram_of_axis .x M).mpr (hall .x)⟩

/-- For any box-hitting set `M` and distinct parallel layers, their sizes sum to at least
`minRectHittingCard N`. -/
theorem minRectHittingCard_le_add_card_inter_layer_of_hitsAllBoxes3D {N : ℕ}
    {M : Finset (CubeVertex N)} (hM : HitsAllBoxes3D M) (a : Axis) {t₁ t₂ : Fin N} (ht : t₁ ≠ t₂) :
    minRectHittingCard N ≤ #(M ∩ layer a t₁) + #(M ∩ layer a t₂) :=
  ((hitsAllBoxes3D_iff_pairSideDiagram_of_axis a M).mp hM t₁ t₂ ht).minRectHittingCard_le_card.trans
    (card_pairSideDiagram_le a t₁ t₂ M)

end Papers.arxiv_2011_15010
