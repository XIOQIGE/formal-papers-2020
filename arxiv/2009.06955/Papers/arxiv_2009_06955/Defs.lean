module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "The achromatic number of
   $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd", arXiv:2009.06955,
   https://arxiv.org/abs/2009.06955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AchromaticNumber
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Complete Coloring Matrices $\mathcal{M}(p, q, C)$ and Matrix Invariants

This module formalizes the matrix encoding $\mathcal{M}(p, q, C)$ of proper complete vertex
colorings of $K_p \square K_q$, the equivalence with complete colorings of
`completeGraph (Fin p) □ completeGraph (Fin q)`, permutation/relabeling symmetries, and all
frequency, excess, row-intersection, and column-coverage invariants from Sections 1 and 3 of
Mirko Horňák, *"The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"*
(`arXiv:2009.06955`).

## Main declarations

- **Matrix class $\mathcal{M}(p, q, C)$**: `IsRowBased`, `IsColumnBased`, `IsGoodPair`,
  `IsProperCompleteMatrix`, `CompleteColoringMatrix`.
- **Equivalence & symmetries**: `exists_isComplete_coloring_boxProd_iff`,
  `completeColorable_boxProd_iff_nonempty`, `reindexMatrix`, `mapMatrix`,
  `IsProperCompleteMatrix.reindex`, `IsProperCompleteMatrix.map`, `exists_perm_diag_eq`.
- **Frequency, excess & row/column sets**: `rowColors`, `colColors`, `rowSet`, `frq`, `minFrq`,
  `colorSetOfFrq`, `cardColorSetOfFrq`, `colorSetGeFrq`, `cardColorSetGeFrq`,
  `rowColorsOfFrq`, `rowCardOfFrq`, `rowColorsGeFrq`, `rowCardGeFrq`,
  `colColorsOfFrq`, `colCardOfFrq`, `colColorsGeFrq`, `colCardGeFrq`,
  `commonRowColors`, `commonRowCard`, `pairRowCard`, `tripleRowCard`, `quadRowCard`,
  `commonRowGeThree`, `commonRowGeThreeCard`, `commonColTwo`, `commonColTwoCard`,
  `starRowColors`, `starRowCard`, `coveredCols`, `coveredColsCard`,
  `colorExcess`, `matrixExcess`.
- **Double-counting & invariance API**: `sum_cardColorSetOfFrq`, `sum_mul_cardColorSetOfFrq`,
  `cardColorSetOfFrq_eq_sum_powersetCard`, `rowCardOfFrq_eq_sum_powersetCard`,
  `rowCardOfFrq_two_eq_sum`, `two_mul_cardColorSetOfFrq_two_eq_sum`,
  `starRowCard_eq_sum`, and reindexing invariance lemmas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2009.06955`):
- Section 1 (Proposition 2): `IsProperCompleteMatrix`, `CompleteColoringMatrix`,
  `exists_isComplete_coloring_boxProd_iff`.
- Section 1 (Proposition 3): `reindexMatrix`, `mapMatrix`, `IsProperCompleteMatrix.reindex`,
  `IsProperCompleteMatrix.map`.
- Section 1 & Section 3 (definitions, lines 107–136 and 168–194): `frq`, `minFrq`,
  `colorSetOfFrq`, `cardColorSetOfFrq`, `colorSetGeFrq`, `cardColorSetGeFrq`, `rowColors`,
  `colColors`, `rowCardOfFrq`, `rowCardGeFrq`, `colCardOfFrq`, `colCardGeFrq`,
  `commonRowColors`, `commonRowCard`, `commonRowGeThree`, `commonRowGeThreeCard`,
  `commonColTwo`, `commonColTwoCard`, `starRowColors`, `starRowCard`, `rowSet`,
  `coveredCols`, `coveredColsCard`, `colorExcess`, `matrixExcess`.
-/

public section

namespace Papers.arxiv_2009_06955

open SimpleGraph Finset

/-! ### 1. Complete Coloring Matrices $\mathcal{M}(p, q, C)$ -/

section MatrixClass

variable {p q : ℕ} {C D : Type*}

/-- Two colors `α, β` form a **row-based** pair in `M` if they both occur in the same row. -/
@[expose] def IsRowBased (M : Matrix (Fin p) (Fin q) C) (α β : C) : Prop :=
  ∃ (i : Fin p) (j₁ j₂ : Fin q), M i j₁ = α ∧ M i j₂ = β

/-- Definitional expansion of `IsRowBased`. -/
theorem isRowBased_def (M : Matrix (Fin p) (Fin q) C) (α β : C) :
    IsRowBased M α β = (∃ (i : Fin p) (j₁ j₂ : Fin q), M i j₁ = α ∧ M i j₂ = β) :=
  rfl

/-- Logical characterization of `IsRowBased`. -/
@[simp, grind =]
theorem isRowBased_iff (M : Matrix (Fin p) (Fin q) C) (α β : C) :
    IsRowBased M α β ↔ ∃ (i : Fin p) (j₁ j₂ : Fin q), M i j₁ = α ∧ M i j₂ = β :=
  Iff.rfl

/-- `IsRowBased` is symmetric in `α` and `β`. -/
theorem IsRowBased.symm {M : Matrix (Fin p) (Fin q) C} {α β : C} (h : IsRowBased M α β) :
    IsRowBased M β α :=
  let ⟨i, j₁, j₂, h₁, h₂⟩ := h
  ⟨i, j₂, j₁, h₂, h₁⟩

/-- Two colors `α, β` form a **column-based** pair in `M` if they both occur in the same column. -/
@[expose] def IsColumnBased (M : Matrix (Fin p) (Fin q) C) (α β : C) : Prop :=
  ∃ (j : Fin q) (i₁ i₂ : Fin p), M i₁ j = α ∧ M i₂ j = β

/-- Definitional expansion of `IsColumnBased`. -/
theorem isColumnBased_def (M : Matrix (Fin p) (Fin q) C) (α β : C) :
    IsColumnBased M α β = (∃ (j : Fin q) (i₁ i₂ : Fin p), M i₁ j = α ∧ M i₂ j = β) :=
  rfl

/-- Logical characterization of `IsColumnBased`. -/
@[simp, grind =]
theorem isColumnBased_iff (M : Matrix (Fin p) (Fin q) C) (α β : C) :
    IsColumnBased M α β ↔ ∃ (j : Fin q) (i₁ i₂ : Fin p), M i₁ j = α ∧ M i₂ j = β :=
  Iff.rfl

/-- `IsColumnBased` is symmetric in `α` and `β`. -/
theorem IsColumnBased.symm {M : Matrix (Fin p) (Fin q) C} {α β : C} (h : IsColumnBased M α β) :
    IsColumnBased M β α :=
  let ⟨j, i₁, i₂, h₁, h₂⟩ := h
  ⟨j, i₂, i₁, h₂, h₁⟩

/-- A pair of colors `α, β` is **good** in `M` if it is either row-based or column-based. -/
@[expose] def IsGoodPair (M : Matrix (Fin p) (Fin q) C) (α β : C) : Prop :=
  IsRowBased M α β ∨ IsColumnBased M α β

/-- Definitional expansion of `IsGoodPair`. -/
theorem isGoodPair_def (M : Matrix (Fin p) (Fin q) C) (α β : C) :
    IsGoodPair M α β = (IsRowBased M α β ∨ IsColumnBased M α β) :=
  rfl

/-- Logical characterization of `IsGoodPair`. -/
@[simp, grind =]
theorem isGoodPair_iff (M : Matrix (Fin p) (Fin q) C) (α β : C) :
    IsGoodPair M α β ↔ IsRowBased M α β ∨ IsColumnBased M α β :=
  Iff.rfl

/-- `IsGoodPair` is symmetric in `α` and `β`. -/
theorem IsGoodPair.symm {M : Matrix (Fin p) (Fin q) C} {α β : C} (h : IsGoodPair M α β) :
    IsGoodPair M β α :=
  h.elim (fun hr ↦ Or.inl hr.symm) (fun hc ↦ Or.inr hc.symm)

/-- A `p × q` matrix `M` over `C` belongs to $\mathcal{M}(p, q, C)$ (`IsProperCompleteMatrix M`)
if every row has pairwise distinct entries, every column has pairwise distinct entries, and every
pair of distinct colors `α ≠ β` is good in `M`. -/
@[expose] def IsProperCompleteMatrix (M : Matrix (Fin p) (Fin q) C) : Prop :=
  (∀ i : Fin p, Function.Injective (fun j ↦ M i j)) ∧
    (∀ j : Fin q, Function.Injective (fun i ↦ M i j)) ∧
    (∀ α β : C, α ≠ β → IsGoodPair M α β)

/-- Definitional expansion of `IsProperCompleteMatrix`. -/
theorem isProperCompleteMatrix_def (M : Matrix (Fin p) (Fin q) C) :
    IsProperCompleteMatrix M =
      ((∀ i : Fin p, Function.Injective (fun j ↦ M i j)) ∧
        (∀ j : Fin q, Function.Injective (fun i ↦ M i j)) ∧
        (∀ α β : C, α ≠ β → IsGoodPair M α β)) :=
  rfl

/-- Logical characterization of `IsProperCompleteMatrix`. -/
@[simp, grind =]
theorem isProperCompleteMatrix_iff (M : Matrix (Fin p) (Fin q) C) :
    IsProperCompleteMatrix M ↔
      (∀ i : Fin p, Function.Injective (fun j ↦ M i j)) ∧
        (∀ j : Fin q, Function.Injective (fun i ↦ M i j)) ∧
        (∀ α β : C, α ≠ β → IsGoodPair M α β) :=
  Iff.rfl

/-- Row injectivity of a matrix in $\mathcal{M}(p, q, C)$. -/
theorem IsProperCompleteMatrix.row_injective {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (i : Fin p) : Function.Injective (fun j ↦ M i j) :=
  hM.1 i

/-- Column injectivity of a matrix in $\mathcal{M}(p, q, C)$. -/
theorem IsProperCompleteMatrix.col_injective {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (j : Fin q) : Function.Injective (fun i ↦ M i j) :=
  hM.2.1 j

/-- Pairwise goodness of distinct colors in a matrix in $\mathcal{M}(p, q, C)$. -/
theorem IsProperCompleteMatrix.good_pair {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) {α β : C} (hab : α ≠ β) : IsGoodPair M α β :=
  hM.2.2 α β hab

/-- The set $\mathcal{M}(p, q, C)$ of proper complete `p × q` coloring matrices with palette `C`. -/
abbrev CompleteColoringMatrix (p q : ℕ) (C : Type*) :=
  {M : Matrix (Fin p) (Fin q) C // IsProperCompleteMatrix M}

/-- Proposition 2 (`\label{general}`): For `p, q ≥ 1` and a palette `C` (which is automatically
finite when inhabited by a complete coloring), `K_p □ K_q` admits a proper complete vertex
coloring with palette `C` if and only if $\mathcal{M}(p, q, C)$ is nonempty. -/
theorem exists_isComplete_coloring_boxProd_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (C : Type*) :
    (∃ f : (completeGraph (Fin p) □ completeGraph (Fin q)).Coloring C,
      SimpleGraph.Coloring.IsComplete f) ↔
      Nonempty (CompleteColoringMatrix p q C) := by
  have : Nonempty (Fin p × Fin q) := ⟨(⟨0, hp⟩, ⟨0, hq⟩)⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    let M : Matrix (Fin p) (Fin q) C := fun i j ↦ f (i, j)
    refine ⟨⟨M, ?_, ?_, ?_⟩⟩
    · intro i j₁ j₂ heq
      by_contra hne
      have hadj : (completeGraph (Fin p) □ completeGraph (Fin q)).Adj (i, j₁) (i, j₂) :=
        boxProd_adj_right.mpr hne
      exact f.valid hadj heq
    · intro j i₁ i₂ heq
      by_contra hne
      have hadj : (completeGraph (Fin p) □ completeGraph (Fin q)).Adj (i₁, j) (i₂, j) :=
        boxProd_adj_left.mpr hne
      exact f.valid hadj heq
    · intro α β hab
      obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hadj, h₁, h₂⟩ := hf.forall_adj hab
      rcases boxProd_adj.mp hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr ⟨j₁, i₁, i₂, h₁, h₂⟩
      · exact Or.inl ⟨i₁, j₁, j₂, h₁, h₂⟩
  · rintro ⟨⟨M, hM⟩⟩
    have hvalid : ∀ {u v : Fin p × Fin q},
        (completeGraph (Fin p) □ completeGraph (Fin q)).Adj u v → M u.1 u.2 ≠ M v.1 v.2 := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hadj
      rcases boxProd_adj.mp hadj with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
      · exact fun heq ↦ hi ((hM.col_injective j₁) heq)
      · exact fun heq ↦ hj ((hM.row_injective i₁) heq)
    let f : (completeGraph (Fin p) □ completeGraph (Fin q)).Coloring C :=
      _root_.SimpleGraph.Coloring.mk (fun x ↦ M x.1 x.2) hvalid
    refine ⟨f, (SimpleGraph.Coloring.isComplete_iff_forall_adj_of_nonempty f).mpr
      fun α β hab ↦ ?_⟩
    rcases hM.good_pair hab with ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
    · have hj : j₁ ≠ j₂ := fun heq ↦ hab (h₁.symm.trans (heq ▸ h₂))
      exact ⟨(i, j₁), (i, j₂), boxProd_adj_right.mpr hj, h₁, h₂⟩
    · have hi : i₁ ≠ i₂ := fun heq ↦ hab (h₁.symm.trans (heq ▸ h₂))
      exact ⟨(i₁, j), (i₂, j), boxProd_adj_left.mpr hi, h₁, h₂⟩

/-- Corollary of Proposition 2: `K_p □ K_q` is completely `k`-colorable iff
$\mathcal{M}(p, q, \mathrm{Fin}\, k)$ is nonempty (for `p, q ≥ 1`). -/
theorem completeColorable_boxProd_iff_nonempty {p q k : ℕ} (hp : 0 < p) (hq : 0 < q) :
    CompleteColorable (completeGraph (Fin p) □ completeGraph (Fin q)) k ↔
      Nonempty (CompleteColoringMatrix p q (Fin k)) :=
  exists_isComplete_coloring_boxProd_iff hp hq (Fin k)

/-! ### 2. Row/Column Permutations and Palette Relabeling (Proposition `\label{wlog}`) -/

/-- Permute rows and columns of `M` by `ρ` and `σ`: `(reindexMatrix M ρ σ) i j = M (ρ i) (σ j)`. -/
@[expose] def reindexMatrix (M : Matrix (Fin p) (Fin q) C) (ρ : Equiv.Perm (Fin p))
    (σ : Equiv.Perm (Fin q)) : Matrix (Fin p) (Fin q) C :=
  fun i j ↦ M (ρ i) (σ j)

/-- Definitional expansion of `reindexMatrix`. -/
theorem reindexMatrix_def (M : Matrix (Fin p) (Fin q) C) (ρ : Equiv.Perm (Fin p))
    (σ : Equiv.Perm (Fin q)) :
    reindexMatrix M ρ σ = fun i j ↦ M (ρ i) (σ j) :=
  rfl

/-- Evaluation of `reindexMatrix` at entry `(i, j)`. -/
@[simp]
theorem reindexMatrix_apply (M : Matrix (Fin p) (Fin q) C) (ρ : Equiv.Perm (Fin p))
    (σ : Equiv.Perm (Fin q)) (i : Fin p) (j : Fin q) :
    reindexMatrix M ρ σ i j = M (ρ i) (σ j) :=
  rfl

/-- Relabel entries of `M` along a bijection `π : C ≃ D`: `(mapMatrix M π) i j = π (M i j)`. -/
@[expose] def mapMatrix (M : Matrix (Fin p) (Fin q) C) (π : C ≃ D) : Matrix (Fin p) (Fin q) D :=
  fun i j ↦ π (M i j)

/-- Definitional expansion of `mapMatrix`. -/
theorem mapMatrix_def (M : Matrix (Fin p) (Fin q) C) (π : C ≃ D) :
    mapMatrix M π = fun i j ↦ π (M i j) :=
  rfl

/-- Evaluation of `mapMatrix` at entry `(i, j)`. -/
@[simp]
theorem mapMatrix_apply (M : Matrix (Fin p) (Fin q) C) (π : C ≃ D) (i : Fin p) (j : Fin q) :
    mapMatrix M π i j = π (M i j) :=
  rfl

/-- Proposition 3 (`\label{wlog}`, part 1): Row and column permutations preserve
$\mathcal{M}(p, q, C)$. -/
theorem IsProperCompleteMatrix.reindex {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) :
    IsProperCompleteMatrix (reindexMatrix M ρ σ) := by
  refine ⟨fun i j₁ j₂ h ↦ σ.injective (hM.row_injective (ρ i) h),
    fun j i₁ i₂ h ↦ ρ.injective (hM.col_injective (σ j) h), fun α β hab ↦ ?_⟩
  rcases hM.good_pair hab with ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
  · exact Or.inl ⟨ρ.symm i, σ.symm j₁, σ.symm j₂, by simpa using h₁, by simpa using h₂⟩
  · exact Or.inr ⟨σ.symm j, ρ.symm i₁, ρ.symm i₂, by simpa using h₁, by simpa using h₂⟩

/-- Proposition 3 (`\label{wlog}`, part 2): Bijective palette relabeling maps
$\mathcal{M}(p, q, C)$ into $\mathcal{M}(p, q, D)$. -/
theorem IsProperCompleteMatrix.map {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (π : C ≃ D) :
    IsProperCompleteMatrix (mapMatrix M π) := by
  refine ⟨fun i j₁ j₂ h ↦ hM.row_injective i (π.injective h),
    fun j i₁ i₂ h ↦ hM.col_injective j (π.injective h), fun d₁ d₂ hne ↦ ?_⟩
  have hne' : π.symm d₁ ≠ π.symm d₂ := fun h ↦ hne (π.symm.injective h)
  rcases hM.good_pair hne' with ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
  · exact Or.inl ⟨i, j₁, j₂, by simp [h₁], by simp [h₂]⟩
  · exact Or.inr ⟨j, i₁, i₂, by simp [h₁], by simp [h₂]⟩

end MatrixClass

/-! ### 3. Frequency, Excess, Row-Intersection, and Column-Coverage Invariants -/

section Invariants

variable {p q : ℕ} {C : Type*}

/-- The set of colors appearing in row `i` of `M`: $\mathbb{R}(i)$. -/
def rowColors [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (i : Fin p) : Finset C :=
  univ.image (fun j ↦ M i j)

@[simp]
theorem mem_rowColors_iff [DecidableEq C] {M : Matrix (Fin p) (Fin q) C} {i : Fin p} {γ : C} :
    γ ∈ rowColors M i ↔ ∃ j : Fin q, M i j = γ := by
  simp [rowColors]

/-- Every row of `M ∈ M(p, q, C)` contains `q` distinct colors. -/
theorem card_rowColors [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (i : Fin p) :
    (rowColors M i).card = q := by
  rw [rowColors, card_image_of_injective _ (hM.row_injective i), card_univ, Fintype.card_fin]

/-- The set of colors appearing in column `j` of `M`: $\mathbb{C}(j)$. -/
def colColors [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (j : Fin q) : Finset C :=
  univ.image (fun i ↦ M i j)

@[simp]
theorem mem_colColors_iff [DecidableEq C] {M : Matrix (Fin p) (Fin q) C} {j : Fin q} {γ : C} :
    γ ∈ colColors M j ↔ ∃ i : Fin p, M i j = γ := by
  simp [colColors]

/-- Every column of `M ∈ M(p, q, C)` contains `p` distinct colors. -/
theorem card_colColors [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (j : Fin q) :
    (colColors M j).card = p := by
  rw [colColors, card_image_of_injective _ (hM.col_injective j), card_univ, Fintype.card_fin]

/-- The set of row indices in which color `γ` appears: $\mathbb{R}(\gamma)$. -/
def rowSet [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (γ : C) : Finset (Fin p) :=
  univ.filter (fun i ↦ γ ∈ rowColors M i)

@[simp]
theorem mem_rowSet_iff [DecidableEq C] {M : Matrix (Fin p) (Fin q) C} {γ : C} {i : Fin p} :
    i ∈ rowSet M γ ↔ ∃ j : Fin q, M i j = γ := by
  simp [rowSet]

/-- The **frequency** $\mathrm{frq}(\gamma)$ of color `γ` in `M`, defined as the number of rows
in which `γ` appears (which equals the number of matrix entries equal to `γ` when rows have
distinct entries). -/
def frq [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (γ : C) : ℕ :=
  (rowSet M γ).card

/-- Definitional expansion of `frq`. -/
theorem frq_def [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (γ : C) :
    frq M γ = (rowSet M γ).card := by
  rw [frq]

/-- For `M ∈ M(p, q, C)`, `frq M γ` equals the total number of positions `(i, j)` with
`M i j = γ`. -/
theorem frq_eq_card_positions [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (γ : C) :
    frq M γ = (univ.filter (fun x : Fin p × Fin q ↦ M x.1 x.2 = γ)).card := by
  rw [frq_def]
  refine Finset.card_bij (fun i hi ↦ (i, (mem_rowSet_iff.mp hi).choose)) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and]
    exact (mem_rowSet_iff.mp hi).choose_spec
  · intro i₁ _ i₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨i, j⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    have hi : i ∈ rowSet M γ := mem_rowSet_iff.mpr ⟨j, h⟩
    refine ⟨i, hi, Prod.ext rfl ?_⟩
    exact hM.row_injective i ((mem_rowSet_iff.mp hi).choose_spec.trans h.symm)

/-- The **frequency** $\mathrm{frq}(M)$ of a matrix `M` over a nonempty finite palette `C`: the
minimum of $\mathrm{frq}(\gamma)$ over `γ ∈ C`. -/
def minFrq [Fintype C] [Nonempty C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) : ℕ :=
  univ.inf' univ_nonempty (frq M)

/-- Definitional expansion of `minFrq`. -/
theorem minFrq_def [Fintype C] [Nonempty C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) :
    minFrq M = univ.inf' univ_nonempty (frq M) := by
  rw [minFrq]

/-- `minFrq M ≤ frq M γ` for every color `γ : C`. -/
theorem minFrq_le [Fintype C] [Nonempty C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (γ : C) : minFrq M ≤ frq M γ :=
  inf'_le (f := frq M) (mem_univ γ)

/-- There exists a color `γ : C` attaining `frq M γ = minFrq M`. -/
theorem exists_frq_eq_minFrq [Fintype C] [Nonempty C] [DecidableEq C]
    (M : Matrix (Fin p) (Fin q) C) :
    ∃ γ : C, frq M γ = minFrq M := by
  obtain ⟨γ, _, hγ⟩ := exists_mem_eq_inf' univ_nonempty (frq M)
  exact ⟨γ, hγ.symm.trans (minFrq_def M).symm⟩

/-- `C_l`: the set of `l`-colors (colors of frequency `l`). -/
def colorSetOfFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ) : Finset C :=
  univ.filter (fun γ ↦ frq M γ = l)

@[simp]
theorem mem_colorSetOfFrq_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {l : ℕ} {γ : C} :
    γ ∈ colorSetOfFrq M l ↔ frq M γ = l := by
  simp [colorSetOfFrq]

/-- `c_l = |C_l|`: the number of `l`-colors. -/
def cardColorSetOfFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ) : ℕ :=
  (colorSetOfFrq M l).card

theorem cardColorSetOfFrq_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ) :
    cardColorSetOfFrq M l = (colorSetOfFrq M l).card := by
  rw [cardColorSetOfFrq]

/-- `C_{l+}`: the set of colors of frequency at least `l`. -/
def colorSetGeFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ) : Finset C :=
  univ.filter (fun γ ↦ l ≤ frq M γ)

@[simp]
theorem mem_colorSetGeFrq_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {l : ℕ} {γ : C} :
    γ ∈ colorSetGeFrq M l ↔ l ≤ frq M γ := by
  simp [colorSetGeFrq]

/-- `c_{l+} = |C_{l+}|`: the number of colors of frequency at least `l`. -/
def cardColorSetGeFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ) : ℕ :=
  (colorSetGeFrq M l).card

theorem cardColorSetGeFrq_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ) :
    cardColorSetGeFrq M l = (colorSetGeFrq M l).card := by
  rw [cardColorSetGeFrq]

/-- `R_l(i) = C_l ∩ R(i)`: the `l`-colors appearing in row `i`. -/
def rowColorsOfFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (i : Fin p) : Finset C :=
  colorSetOfFrq M l ∩ rowColors M i

@[simp]
theorem mem_rowColorsOfFrq_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {l : ℕ} {i : Fin p} {γ : C} :
    γ ∈ rowColorsOfFrq M l i ↔ frq M γ = l ∧ γ ∈ rowColors M i := by
  simp [rowColorsOfFrq]

/-- `r_l(i) = |R_l(i)|`. -/
def rowCardOfFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (i : Fin p) : ℕ :=
  (rowColorsOfFrq M l i).card

theorem rowCardOfFrq_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (i : Fin p) :
    rowCardOfFrq M l i = (rowColorsOfFrq M l i).card := by
  rw [rowCardOfFrq]

/-- `R_{l+}(i) = C_{l+} ∩ R(i)`: the colors of frequency `≥ l` appearing in row `i`. -/
def rowColorsGeFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (i : Fin p) : Finset C :=
  colorSetGeFrq M l ∩ rowColors M i

@[simp]
theorem mem_rowColorsGeFrq_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {l : ℕ} {i : Fin p} {γ : C} :
    γ ∈ rowColorsGeFrq M l i ↔ l ≤ frq M γ ∧ γ ∈ rowColors M i := by
  simp [rowColorsGeFrq]

/-- `r_{l+}(i) = |R_{l+}(i)|`. -/
def rowCardGeFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (i : Fin p) : ℕ :=
  (rowColorsGeFrq M l i).card

theorem rowCardGeFrq_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (i : Fin p) :
    rowCardGeFrq M l i = (rowColorsGeFrq M l i).card := by
  rw [rowCardGeFrq]

/-- `C_l(j) = C_l ∩ C(j)`: the `l`-colors appearing in column `j`. -/
def colColorsOfFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (j : Fin q) : Finset C :=
  colorSetOfFrq M l ∩ colColors M j

@[simp]
theorem mem_colColorsOfFrq_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {l : ℕ} {j : Fin q} {γ : C} :
    γ ∈ colColorsOfFrq M l j ↔ frq M γ = l ∧ γ ∈ colColors M j := by
  simp [colColorsOfFrq]

/-- `c_l(j) = |C_l(j)|`. -/
def colCardOfFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (j : Fin q) : ℕ :=
  (colColorsOfFrq M l j).card

theorem colCardOfFrq_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (j : Fin q) :
    colCardOfFrq M l j = (colColorsOfFrq M l j).card := by
  rw [colCardOfFrq]

/-- `C_{l+}(j) = C_{l+} ∩ C(j)`: the colors of frequency `≥ l` appearing in column `j`. -/
def colColorsGeFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (j : Fin q) : Finset C :=
  colorSetGeFrq M l ∩ colColors M j

@[simp]
theorem mem_colColorsGeFrq_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {l : ℕ} {j : Fin q} {γ : C} :
    γ ∈ colColorsGeFrq M l j ↔ l ≤ frq M γ ∧ γ ∈ colColors M j := by
  simp [colColorsGeFrq]

/-- `c_{l+}(j) = |C_{l+}(j)|`. -/
def colCardGeFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (j : Fin q) : ℕ :=
  (colColorsGeFrq M l j).card

theorem colCardGeFrq_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (l : ℕ)
    (j : Fin q) :
    colCardGeFrq M l j = (colColorsGeFrq M l j).card := by
  rw [colCardGeFrq]

/-- `R(A) = ⋂_{l ∈ A} (C_{|A|} ∩ R(l))`: the set of `|A|`-colors appearing in all rows of `A`. -/
def commonRowColors [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (A : Finset (Fin p)) : Finset C :=
  (colorSetOfFrq M A.card).filter (fun γ ↦ ∀ i ∈ A, γ ∈ rowColors M i)

@[simp]
theorem mem_commonRowColors_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {A : Finset (Fin p)} {γ : C} :
    γ ∈ commonRowColors M A ↔ frq M γ = A.card ∧ ∀ i ∈ A, γ ∈ rowColors M i := by
  simp [commonRowColors]

/-- A color `γ` belongs to `R(A)` iff `rowSet M γ = A` (so `R(A)` is the fiber of `rowSet M`
over `A`). -/
theorem mem_commonRowColors_iff_rowSet_eq [Fintype C] [DecidableEq C]
    {M : Matrix (Fin p) (Fin q) C} {A : Finset (Fin p)} {γ : C} :
    γ ∈ commonRowColors M A ↔ rowSet M γ = A := by
  rw [mem_commonRowColors_iff, frq_def]
  refine ⟨fun ⟨hcard, hsub⟩ ↦ ?_, fun heq ↦ ?_⟩
  · exact (Finset.eq_of_subset_of_card_le (fun i hi ↦ by
      rw [mem_rowSet_iff]
      exact mem_rowColors_iff.mp (hsub i hi)) hcard.le).symm
  · refine ⟨by rw [heq], fun i hi ↦ ?_⟩
    rw [← heq] at hi
    exact mem_rowColors_iff.mpr (mem_rowSet_iff.mp hi)

/-- `r(A) = |R(A)|`. -/
def commonRowCard [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (A : Finset (Fin p)) : ℕ :=
  (commonRowColors M A).card

theorem commonRowCard_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (A : Finset (Fin p)) :
    commonRowCard M A = (commonRowColors M A).card := by
  rw [commonRowCard]

/-- `r(i, k) = r({i, k})`: number of 2-colors appearing in rows `i` and `k`. -/
def pairRowCard [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i k : Fin p) : ℕ :=
  commonRowCard M {i, k}

theorem pairRowCard_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i k : Fin p) :
    pairRowCard M i k = commonRowCard M {i, k} := by
  rw [pairRowCard]

/-- `r(i, j, k) = r({i, j, k})`: number of 3-colors appearing in rows `i, j, k`. -/
def tripleRowCard [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j k : Fin p) : ℕ :=
  commonRowCard M {i, j, k}

theorem tripleRowCard_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j k : Fin p) :
    tripleRowCard M i j k = commonRowCard M {i, j, k} := by
  rw [tripleRowCard]

/-- `r(i, j, k, l) = r({i, j, k, l})`: number of 4-colors appearing in rows `i, j, k, l`. -/
def quadRowCard [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j k l : Fin p) : ℕ :=
  commonRowCard M {i, j, k, l}

theorem quadRowCard_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j k l : Fin p) :
    quadRowCard M i j k l = commonRowCard M {i, j, k, l} := by
  rw [quadRowCard]

/-- `R_{3+}(i, j) = C_{3+} ∩ R(i) ∩ R(j)`. -/
def commonRowGeThree [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j : Fin p) : Finset C :=
  colorSetGeFrq M 3 ∩ rowColors M i ∩ rowColors M j

@[simp]
theorem mem_commonRowGeThree_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {i j : Fin p} {γ : C} :
    γ ∈ commonRowGeThree M i j ↔ 3 ≤ frq M γ ∧ γ ∈ rowColors M i ∧ γ ∈ rowColors M j := by
  simp only [commonRowGeThree, mem_inter, mem_colorSetGeFrq_iff]
  tauto

/-- `r_{3+}(i, j) = |R_{3+}(i, j)|`. -/
def commonRowGeThreeCard [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j : Fin p) : ℕ :=
  (commonRowGeThree M i j).card

theorem commonRowGeThreeCard_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j : Fin p) :
    commonRowGeThreeCard M i j = (commonRowGeThree M i j).card := by
  rw [commonRowGeThreeCard]

/-- `C(m, n) = C_2 ∩ C(m) ∩ C(n)`. -/
def commonColTwo [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (m n : Fin q) : Finset C :=
  colorSetOfFrq M 2 ∩ colColors M m ∩ colColors M n

@[simp]
theorem mem_commonColTwo_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {m n : Fin q} {γ : C} :
    γ ∈ commonColTwo M m n ↔ frq M γ = 2 ∧ γ ∈ colColors M m ∧ γ ∈ colColors M n := by
  simp only [commonColTwo, mem_inter, mem_colorSetOfFrq_iff]
  tauto

/-- `c(m, n) = |C(m, n)|`. -/
def commonColTwoCard [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (m n : Fin q) : ℕ :=
  (commonColTwo M m n).card

theorem commonColTwoCard_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (m n : Fin q) :
    commonColTwoCard M m n = (commonColTwo M m n).card := by
  rw [commonColTwoCard]

/-- `R^*(B) = ⋃_{l = 2}^{|B|} ⋃_{A ∈ powersetCard l B} R(A)`. -/
def starRowColors [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (B : Finset (Fin p)) : Finset C :=
  (Icc 2 B.card).biUnion (fun l ↦ (B.powersetCard l).biUnion (commonRowColors M))

/-- `r^*(B) = |R^*(B)|`. -/
def starRowCard [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (B : Finset (Fin p)) : ℕ :=
  (starRowColors M B).card

theorem starRowCard_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (B : Finset (Fin p)) :
    starRowCard M B = (starRowColors M B).card := by
  rw [starRowCard]

/-- Membership in `R^*(B)` means `2 ≤ frq M γ ≤ B.card` and `rowSet M γ ⊆ B`. -/
theorem mem_starRowColors_iff [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {B : Finset (Fin p)} {γ : C} :
    γ ∈ starRowColors M B ↔ 2 ≤ frq M γ ∧ rowSet M γ ⊆ B := by
  rw [starRowColors]
  simp only [mem_biUnion, mem_Icc, mem_powersetCard, mem_commonRowColors_iff_rowSet_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, ⟨hl2, _⟩, A, ⟨hAB, hcard⟩, hrow⟩
    exact ⟨by rw [frq_def, hrow, hcard]; exact hl2, hrow ▸ hAB⟩
  · rintro ⟨hfrq, hsub⟩
    refine ⟨(rowSet M γ).card, ⟨hfrq, card_le_card hsub⟩, rowSet M γ, ⟨hsub, rfl⟩, rfl⟩

/-- `r^*(B)` decomposes as the disjoint sum `∑_{l = 2}^{|B|} ∑_{A ∈ powersetCard l B} r(A)`. -/
theorem starRowCard_eq_sum [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (B : Finset (Fin p)) :
    starRowCard M B = ∑ l ∈ Icc 2 B.card, ∑ A ∈ B.powersetCard l, commonRowCard M A := by
  rw [starRowCard_def, starRowColors, card_biUnion]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [card_biUnion]
    · refine sum_congr rfl fun A _ ↦ (commonRowCard_def M A).symm
    · intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro γ h₁ h₂
      rw [mem_commonRowColors_iff_rowSet_eq] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  · intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h₁ h₂
    simp only [mem_biUnion, mem_powersetCard, mem_commonRowColors_iff_rowSet_eq] at h₁ h₂
    obtain ⟨A₁, ⟨_, hc₁⟩, hr₁⟩ := h₁
    obtain ⟨A₂, ⟨_, hc₂⟩, hr₂⟩ := h₂
    exact hne (hc₁.symm.trans (congrArg Finset.card (hr₁.symm.trans hr₂) |>.trans hc₂))

/-- The set of columns covered by `A ⊆ C`: `Cov(A) = {j : Fin q | colColors M j ∩ A ≠ ∅}`. -/
def coveredCols [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (A : Finset C) : Finset (Fin q) :=
  univ.filter (fun j ↦ (colColors M j ∩ A).Nonempty)

@[simp]
theorem mem_coveredCols_iff [DecidableEq C] {M : Matrix (Fin p) (Fin q) C} {A : Finset C}
    {j : Fin q} :
    j ∈ coveredCols M A ↔ ∃ i : Fin p, M i j ∈ A := by
  rw [coveredCols, mem_filter]
  simp only [mem_univ, true_and, Finset.Nonempty, mem_inter, mem_colColors_iff]
  exact ⟨fun ⟨γ, ⟨i, hi⟩, hγ⟩ ↦ ⟨i, hi ▸ hγ⟩, fun ⟨i, hi⟩ ↦ ⟨M i j, ⟨i, rfl⟩, hi⟩⟩

/-- `cov(A) = |Cov(A)|`. -/
def coveredColsCard [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (A : Finset C) : ℕ :=
  (coveredCols M A).card

theorem coveredColsCard_def [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (A : Finset C) :
    coveredColsCard M A = (coveredCols M A).card := by
  rw [coveredColsCard]

/-- For `M ∈ M(p, q, C)` and a single color `γ`, `(coveredCols M {γ}).card = frq M γ`. -/
theorem coveredColsCard_singleton [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (γ : C) :
    coveredColsCard M {γ} = frq M γ := by
  rw [coveredColsCard_def, frq_def]
  refine Finset.card_bij (fun j hj ↦ (mem_coveredCols_iff.mp hj).choose) ?_ ?_ ?_
  · intro j hj
    have h := (mem_coveredCols_iff.mp hj).choose_spec
    rw [mem_singleton] at h
    exact mem_rowSet_iff.mpr ⟨j, h⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    let i₁ := (mem_coveredCols_iff.mp hj₁).choose
    let i₂ := (mem_coveredCols_iff.mp hj₂).choose
    have h₁ : M i₁ j₁ = γ := by simpa [i₁] using (mem_coveredCols_iff.mp hj₁).choose_spec
    have h₂ : M i₂ j₂ = γ := by simpa [i₂] using (mem_coveredCols_iff.mp hj₂).choose_spec
    have hi_eq : i₁ = i₂ := heq
    rw [← hi_eq] at h₂
    exact hM.row_injective i₁ (h₁.trans h₂.symm)
  · intro i hi
    obtain ⟨j, hj⟩ := mem_rowSet_iff.mp hi
    have hj_cov : j ∈ coveredCols M {γ} := mem_coveredCols_iff.mpr ⟨i, by simp [hj]⟩
    refine ⟨j, hj_cov, ?_⟩
    let i' := (mem_coveredCols_iff.mp hj_cov).choose
    have hspec : M i' j = γ := by simpa [i'] using (mem_coveredCols_iff.mp hj_cov).choose_spec
    exact hM.col_injective j (hspec.trans hj.symm)

/-- The **excess** `exc(γ) = l(p + q - l - 1) - (|C| - 1)` of a color `γ` of frequency
`l = frq M γ`. -/
def colorExcess [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (γ : C) : ℤ :=
  (frq M γ : ℤ) * ((p : ℤ) + (q : ℤ) - (frq M γ : ℤ) - 1) - ((Fintype.card C : ℤ) - 1)

/-- Definitional expansion of `colorExcess`. -/
theorem colorExcess_def [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (γ : C) :
    colorExcess M γ =
      (frq M γ : ℤ) * ((p : ℤ) + (q : ℤ) - (frq M γ : ℤ) - 1) - ((Fintype.card C : ℤ) - 1) := by
  rw [colorExcess]

/-- The **excess** `exc(M)` of a matrix `M` over a nonempty finite palette `C`: the minimum of
`exc(γ)` over `γ ∈ C`. -/
def matrixExcess [Fintype C] [Nonempty C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) : ℤ :=
  univ.inf' univ_nonempty (colorExcess M)

/-- Definitional expansion of `matrixExcess`. -/
theorem matrixExcess_def [Fintype C] [Nonempty C] [DecidableEq C]
    (M : Matrix (Fin p) (Fin q) C) :
    matrixExcess M = univ.inf' univ_nonempty (colorExcess M) := by
  rw [matrixExcess]

/-! ### 4. Double-Counting Identities and Symmetry Invariance -/

/-- Every color `γ : C` has frequency `frq M γ ≤ p`. -/
theorem frq_le_rows [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) (γ : C) :
    frq M γ ≤ p := by
  simpa [frq] using card_le_univ (rowSet M γ)

/-- Partition of `C` by color frequency: `∑_{l = 0}^p c_l = |C|`. -/
theorem sum_cardColorSetOfFrq [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C) :
    ∑ l ∈ Icc 0 p, cardColorSetOfFrq M l = Fintype.card C := by
  have hpart : (Icc 0 p).biUnion (colorSetOfFrq M) = univ := by
    ext γ
    simp only [mem_biUnion, mem_Icc, zero_le, true_and, mem_colorSetOfFrq_iff, mem_univ, iff_true]
    exact ⟨frq M γ, frq_le_rows M γ, rfl⟩
  have hdisj : (Icc 0 p : Set ℕ).PairwiseDisjoint (colorSetOfFrq M) := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h₁ h₂
    rw [mem_colorSetOfFrq_iff] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  calc
    ∑ l ∈ Icc 0 p, cardColorSetOfFrq M l = ((Icc 0 p).biUnion (colorSetOfFrq M)).card := by
      simp_rw [cardColorSetOfFrq_def]
      exact (card_biUnion hdisj).symm
    _ = Fintype.card C := by rw [hpart, card_univ]

/-- Total entry count in `M ∈ M(p, q, C)`: `∑_{l = 0}^p l * c_l = p * q`. -/
theorem sum_mul_cardColorSetOfFrq [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) :
    ∑ l ∈ Icc 0 p, l * cardColorSetOfFrq M l = p * q := by
  have hsum : ∑ l ∈ Icc 0 p, l * cardColorSetOfFrq M l = ∑ γ : C, frq M γ := by
    calc
      ∑ l ∈ Icc 0 p, l * cardColorSetOfFrq M l
          = ∑ l ∈ Icc 0 p, ∑ _γ ∈ colorSetOfFrq M l, l := by
            refine sum_congr rfl fun l _ ↦ ?_
            rw [cardColorSetOfFrq_def, sum_const, smul_eq_mul, mul_comm]
      _ = ∑ l ∈ Icc 0 p, ∑ γ ∈ colorSetOfFrq M l, frq M γ := by
            refine sum_congr rfl fun l _ ↦ sum_congr rfl fun γ hγ ↦ ?_
            exact (mem_colorSetOfFrq_iff.mp hγ).symm
      _ = ∑ γ ∈ (Icc 0 p).biUnion (colorSetOfFrq M), frq M γ := by
            refine (sum_biUnion ?_).symm
            intro l₁ _ l₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro γ h₁ h₂
            rw [mem_colorSetOfFrq_iff] at h₁ h₂
            exact hne (h₁.symm.trans h₂)
      _ = ∑ γ : C, frq M γ := by
            have hpart : (Icc 0 p).biUnion (colorSetOfFrq M) = univ := by
              ext γ
              simp only [mem_biUnion, mem_Icc, zero_le, true_and, mem_colorSetOfFrq_iff,
                mem_univ, iff_true]
              exact ⟨frq M γ, frq_le_rows M γ, rfl⟩
            rw [hpart]
  rw [hsum]
  calc
    ∑ γ : C, frq M γ
        = ∑ γ : C, (univ.filter (fun x : Fin p × Fin q ↦ M x.1 x.2 = γ)).card :=
          sum_congr rfl fun γ _ ↦ frq_eq_card_positions hM γ
    _ = ∑ γ : C, ∑ x : Fin p × Fin q, if M x.1 x.2 = γ then 1 else 0 := by
          refine sum_congr rfl fun γ _ ↦ ?_
          simp only [card_filter]
    _ = ∑ x : Fin p × Fin q, ∑ γ : C, if M x.1 x.2 = γ then 1 else 0 := sum_comm
    _ = ∑ _x : Fin p × Fin q, 1 := by simp
    _ = p * q := by simp

/-- `c_l = ∑_{A ∈ powersetCard l univ} r(A)`. -/
theorem cardColorSetOfFrq_eq_sum_powersetCard [Fintype C] [DecidableEq C]
    (M : Matrix (Fin p) (Fin q) C) (l : ℕ) :
    cardColorSetOfFrq M l = ∑ A ∈ univ.powersetCard l, commonRowCard M A := by
  have hpart : (univ.powersetCard l).biUnion (commonRowColors M) = colorSetOfFrq M l := by
    ext γ
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and,
      mem_commonRowColors_iff_rowSet_eq, mem_colorSetOfFrq_iff, frq_def]
    exact ⟨fun ⟨A, hcard, hrow⟩ ↦ hrow ▸ hcard, fun hcard ↦ ⟨rowSet M γ, hcard, rfl⟩⟩
  have hdisj :
      ((univ.powersetCard l : Finset (Finset (Fin p))) : Set (Finset (Fin p))).PairwiseDisjoint
        (commonRowColors M) := by
    intro A₁ _ A₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h₁ h₂
    rw [mem_commonRowColors_iff_rowSet_eq] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [cardColorSetOfFrq_def, ← hpart, card_biUnion hdisj]
  simp_rw [commonRowCard_def]

/-- `r_l(i)` equals `∑_{A ∈ powersetCard l univ, i ∈ A} r(A)`. -/
theorem rowCardOfFrq_eq_sum_powersetCard [Fintype C] [DecidableEq C]
    (M : Matrix (Fin p) (Fin q) C) (l : ℕ) (i : Fin p) :
    rowCardOfFrq M l i =
      ∑ A ∈ (univ.powersetCard l).filter (fun A ↦ i ∈ A), commonRowCard M A := by
  have hpart :
      ((univ.powersetCard l).filter (fun A ↦ i ∈ A)).biUnion (commonRowColors M) =
        rowColorsOfFrq M l i := by
    ext γ
    simp only [mem_biUnion, mem_filter, mem_powersetCard, subset_univ, true_and,
      mem_commonRowColors_iff_rowSet_eq, mem_rowColorsOfFrq_iff,
      frq_def, mem_rowColors_iff, ← mem_rowSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, ⟨hcard, hiA⟩, hrow⟩
      exact ⟨hrow ▸ hcard, hrow ▸ hiA⟩
    · rintro ⟨hcard, hi⟩
      exact ⟨rowSet M γ, ⟨hcard, hi⟩, rfl⟩
  have hdisj :
      (((univ.powersetCard l).filter (fun A ↦ i ∈ A)) : Set (Finset (Fin p))).PairwiseDisjoint
        (commonRowColors M) := by
    intro A₁ _ A₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h₁ h₂
    rw [mem_commonRowColors_iff_rowSet_eq] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [rowCardOfFrq_def, ← hpart, card_biUnion hdisj]
  simp_rw [commonRowCard_def]

/-- `r_2(i) = ∑_{k ≠ i} r(i, k)`. -/
theorem rowCardOfFrq_two_eq_sum [Fintype C] [DecidableEq C]
    (M : Matrix (Fin p) (Fin q) C) (i : Fin p) :
    rowCardOfFrq M 2 i = ∑ k ∈ univ.erase i, pairRowCard M i k := by
  rw [rowCardOfFrq_eq_sum_powersetCard]
  refine Finset.sum_bij (fun A hA ↦ ?_) ?_ ?_ ?_ ?_
  · have hcard : A.card = 2 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have hi : i ∈ A := (mem_filter.mp hA).2
    have h1 : (A.erase i).card = 1 := by rw [card_erase_of_mem hi, hcard]
    exact (card_eq_one.mp h1).choose
  · intro A hA
    have hcard : A.card = 2 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have hi : i ∈ A := (mem_filter.mp hA).2
    have h1 : (A.erase i).card = 1 := by rw [card_erase_of_mem hi, hcard]
    let k := (card_eq_one.mp h1).choose
    have hspec : A.erase i = {k} := (card_eq_one.mp h1).choose_spec
    have hk_mem : k ∈ A.erase i := by rw [hspec]; exact mem_singleton_self k
    exact mem_erase.mpr ⟨(mem_erase.mp hk_mem).1, mem_univ _⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have hcard₁ : A₁.card = 2 := (mem_powersetCard.mp (mem_filter.mp hA₁).1).2
    have hi₁ : i ∈ A₁ := (mem_filter.mp hA₁).2
    have h1₁ : (A₁.erase i).card = 1 := by rw [card_erase_of_mem hi₁, hcard₁]
    have hcard₂ : A₂.card = 2 := (mem_powersetCard.mp (mem_filter.mp hA₂).1).2
    have hi₂ : i ∈ A₂ := (mem_filter.mp hA₂).2
    have h1₂ : (A₂.erase i).card = 1 := by rw [card_erase_of_mem hi₂, hcard₂]
    have he₁ : A₁.erase i = A₂.erase i := by
      rw [(card_eq_one.mp h1₁).choose_spec, (card_eq_one.mp h1₂).choose_spec, heq]
    rw [← insert_erase hi₁, ← insert_erase hi₂, he₁]
  · intro k hk
    have hki : k ≠ i := (mem_erase.mp hk).1
    have hA : {i, k} ∈ (univ.powersetCard 2).filter (fun A ↦ i ∈ A) := by
      simp [mem_powersetCard, card_pair hki.symm]
    refine ⟨{i, k}, hA, ?_⟩
    have hcard : ({i, k} : Finset (Fin p)).card = 2 := card_pair hki.symm
    have hi : i ∈ ({i, k} : Finset (Fin p)) := mem_insert_self i {k}
    have h1 : (({i, k} : Finset (Fin p)).erase i).card = 1 := by rw [card_erase_of_mem hi, hcard]
    have hspec := (card_eq_one.mp h1).choose_spec
    have hk_in : k ∈ ({i, k} : Finset (Fin p)).erase i := by simp [hki]
    rw [hspec, mem_singleton] at hk_in
    exact hk_in.symm
  · intro A hA
    have hcard : A.card = 2 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have hi : i ∈ A := (mem_filter.mp hA).2
    have h1 : (A.erase i).card = 1 := by rw [card_erase_of_mem hi, hcard]
    let k := (card_eq_one.mp h1).choose
    have hspec : A.erase i = {k} := (card_eq_one.mp h1).choose_spec
    have hA_eq : A = {i, k} := by
      calc
        A = insert i (A.erase i) := (insert_erase hi).symm
        _ = insert i {k} := by rw [hspec]
        _ = {i, k} := rfl
    rw [pairRowCard_def, ← hA_eq]

/-- Handshaking sum for 2-colors: `2 * c_2 = ∑_{i : Fin p} r_2(i)`. -/
theorem two_mul_cardColorSetOfFrq_two_eq_sum [Fintype C] [DecidableEq C]
    (M : Matrix (Fin p) (Fin q) C) :
    2 * cardColorSetOfFrq M 2 = ∑ i : Fin p, rowCardOfFrq M 2 i := by
  calc
    2 * cardColorSetOfFrq M 2
        = ∑ _γ ∈ colorSetOfFrq M 2, 2 := by
          rw [cardColorSetOfFrq_def, sum_const, smul_eq_mul, mul_comm]
    _ = ∑ γ ∈ colorSetOfFrq M 2, (rowSet M γ).card := by
          refine sum_congr rfl fun γ hγ ↦ ?_
          exact (mem_colorSetOfFrq_iff.mp hγ).symm
    _ = ∑ γ ∈ colorSetOfFrq M 2, ∑ i : Fin p, if γ ∈ rowColors M i then 1 else 0 := by
          refine sum_congr rfl fun γ _ ↦ ?_
          rw [rowSet]
          simp only [card_filter]
    _ = ∑ i : Fin p, ∑ γ ∈ colorSetOfFrq M 2, if γ ∈ rowColors M i then 1 else 0 := sum_comm
    _ = ∑ i : Fin p, rowCardOfFrq M 2 i := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [rowCardOfFrq_def, rowColorsOfFrq, ← filter_mem_eq_inter, card_filter]

/-- `r_2(i) + r_{3+}(i) = q` whenever `c_1 = 0` and `M ∈ M(p, q, C)`. -/
theorem rowCardOfFrq_two_add_geThree_eq [Fintype C] [DecidableEq C]
    {M : Matrix (Fin p) (Fin q) C} (hM : IsProperCompleteMatrix M)
    (hc1 : cardColorSetOfFrq M 1 = 0) (i : Fin p) :
    rowCardOfFrq M 2 i + rowCardGeFrq M 3 i = q := by
  have hdisj : Disjoint (rowColorsOfFrq M 2 i) (rowColorsGeFrq M 3 i) := by
    rw [Finset.disjoint_left]
    intro γ h₂ h₃
    simp only [mem_rowColorsOfFrq_iff, mem_rowColorsGeFrq_iff] at h₂ h₃
    omega
  have hunion : rowColorsOfFrq M 2 i ∪ rowColorsGeFrq M 3 i = rowColors M i := by
    ext γ
    simp only [mem_union, mem_rowColorsOfFrq_iff, mem_rowColorsGeFrq_iff]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hγ ↦ ?_⟩
    have hfrq_pos : 1 ≤ frq M γ := card_pos.mpr ⟨i, mem_rowSet_iff.mpr (mem_rowColors_iff.mp hγ)⟩
    have hfrq_ne1 : frq M γ ≠ 1 := by
      intro h1
      have hmem : γ ∈ colorSetOfFrq M 1 := mem_colorSetOfFrq_iff.mpr h1
      rw [cardColorSetOfFrq_def, card_eq_zero] at hc1
      rw [hc1] at hmem
      exact notMem_empty γ hmem
    rcases lt_or_ge (frq M γ) 3 with hlt | hge
    · exact Or.inl ⟨by omega, hγ⟩
    · exact Or.inr ⟨hge, hγ⟩
  rw [rowCardOfFrq_def, rowCardGeFrq_def, ← card_union_of_disjoint hdisj, hunion,
    card_rowColors hM i]

/-- Reindexing invariance of `rowColors`. -/
@[simp]
theorem rowColors_reindexMatrix [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (i : Fin p) :
    rowColors (reindexMatrix M ρ σ) i = rowColors M (ρ i) := by
  ext γ
  simp only [mem_rowColors_iff, reindexMatrix_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Reindexing invariance of `colColors`. -/
@[simp]
theorem colColors_reindexMatrix [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (j : Fin q) :
    colColors (reindexMatrix M ρ σ) j = colColors M (σ j) := by
  ext γ
  simp only [mem_colColors_iff, reindexMatrix_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨ρ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨ρ.symm i, by simpa using hi⟩⟩

/-- Reindexing invariance of `rowSet`. -/
@[simp]
theorem rowSet_reindexMatrix [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (γ : C) :
    rowSet (reindexMatrix M ρ σ) γ = (rowSet M γ).map ρ.symm.toEmbedding := by
  ext i
  rw [rowSet, mem_filter]
  simp only [mem_univ, true_and, rowColors_reindexMatrix, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨ρ i, by rw [rowSet, mem_filter]; exact ⟨mem_univ _, h⟩, ρ.symm_apply_apply i⟩,
    fun ⟨x, hx, hxi⟩ ↦ by
      rw [rowSet, mem_filter] at hx
      rw [← hxi, ρ.apply_symm_apply]
      exact hx.2⟩

/-- Reindexing invariance of `frq`. -/
@[simp]
theorem frq_reindexMatrix [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (γ : C) :
    frq (reindexMatrix M ρ σ) γ = frq M γ := by
  rw [frq_def, frq_def, rowSet_reindexMatrix, card_map]

/-- Reindexing invariance of `commonRowCard`. -/
theorem commonRowCard_reindexMatrix [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (A : Finset (Fin p)) :
    commonRowCard (reindexMatrix M ρ σ) A = commonRowCard M (A.map ρ.toEmbedding) := by
  have heq : commonRowColors (reindexMatrix M ρ σ) A = commonRowColors M (A.map ρ.toEmbedding) := by
    ext γ
    simp only [mem_commonRowColors_iff_rowSet_eq, rowSet_reindexMatrix]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h]
      ext i
      simp
    · rw [h]
      ext i
      simp
  rw [commonRowCard_def, commonRowCard_def, heq]

/-- Reindexing invariance of `pairRowCard`. -/
theorem pairRowCard_reindexMatrix [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (i k : Fin p) :
    pairRowCard (reindexMatrix M ρ σ) i k = pairRowCard M (ρ i) (ρ k) := by
  rw [pairRowCard_def, pairRowCard_def, commonRowCard_reindexMatrix]
  congr 1
  ext x
  simp

/-- Reindexing invariance of `starRowCard`. -/
theorem starRowCard_reindexMatrix [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (B : Finset (Fin p)) :
    starRowCard (reindexMatrix M ρ σ) B = starRowCard M (B.map ρ.toEmbedding) := by
  have heq : starRowColors (reindexMatrix M ρ σ) B = starRowColors M (B.map ρ.toEmbedding) := by
    ext γ
    simp only [mem_starRowColors_iff, frq_reindexMatrix, rowSet_reindexMatrix]
    refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi' : ρ.symm i ∈ (rowSet M γ).map ρ.symm.toEmbedding :=
        mem_map.mpr ⟨i, hi, rfl⟩
      exact mem_map.mpr ⟨ρ.symm i, h hi', ρ.apply_symm_apply i⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
      obtain ⟨y, hy, hyx⟩ := mem_map.mp (h hx)
      have hyx' : ρ y = x := by simpa using hyx
      simpa [← hyx'] using hy
  rw [starRowCard_def, starRowCard_def, heq]

private lemma exists_perm_of_injective {l p : ℕ} (hl : l ≤ p) (f : Fin l → Fin p)
    (hf : Function.Injective f) :
    ∃ ρ : Equiv.Perm (Fin p), ∀ (t : ℕ) (ht_p : t < p) (ht_l : t < l),
      ρ ⟨t, ht_p⟩ = f ⟨t, ht_l⟩ := by
  classical
  let S : Finset (Fin p) := univ.image f
  have hS_card : S.card = l := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  let g : Fin l → {x : Fin p // x ∈ S} := fun k ↦ ⟨f k, mem_image_of_mem f (mem_univ k)⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun a b h ↦ hf (Subtype.ext_iff.mp h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    exact ⟨k, rfl⟩
  let e₁ : Fin l ≃ {x : Fin p // x ∈ S} := Equiv.ofBijective g hg_bij
  have hSc_card : Fintype.card {x : Fin p // x ∉ S} = p - l := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hS_fintype : Fintype.card {x : Fin p // x ∈ S} = l := by
      rw [← Fintype.card_fin l]
      exact (Fintype.card_congr e₁).symm
    rw [hS_fintype]
  let e₂ : Fin (p - l) ≃ {x : Fin p // x ∉ S} := (Fintype.equivFinOfCardEq hSc_card).symm
  let eSum : Fin l ⊕ Fin (p - l) ≃ Fin p :=
    (e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ S))
  let eFin : Fin l ⊕ Fin (p - l) ≃ Fin p :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hl))
  refine ⟨eFin.symm.trans eSum, fun t ht_p ht_l ↦ ?_⟩
  have hFin : eFin (Sum.inl ⟨t, ht_l⟩) = ⟨t, ht_p⟩ := by
    ext
    simp [eFin]
  rw [Equiv.trans_apply, ← hFin, Equiv.symm_apply_apply]
  rfl

/-- Diagonal placement lemma (used in Lemma `\label{bgen}`): for `M ∈ M(p, q, C)` and a color
`γ` of frequency `l = frq M γ`, there exist permutations `ρ` of rows and `σ` of columns such that
`(reindexMatrix M ρ σ) ⟨t, ht_p⟩ ⟨t, ht_q⟩ = γ` for all `t < l`. -/
theorem exists_perm_diag_eq [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (γ : C) :
    ∃ (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)),
      ∀ (t : ℕ) (ht_p : t < p) (ht_q : t < q),
        t < frq M γ → reindexMatrix M ρ σ ⟨t, ht_p⟩ ⟨t, ht_q⟩ = γ := by
  classical
  let l := frq M γ
  have hcardR : (rowSet M γ).card = l := (frq_def M γ).symm
  let eR : Fin l ≃ {i : Fin p // i ∈ rowSet M γ} :=
    (Finset.equivFinOfCardEq hcardR).symm
  let rFn : Fin l → Fin p := fun k ↦ (eR k).1
  have hrFn_inj : Function.Injective rFn := fun k₁ k₂ h ↦ eR.injective (Subtype.ext h)
  let cFn : Fin l → Fin q := fun k ↦ (mem_rowSet_iff.mp (eR k).2).choose
  have hcFn_spec : ∀ k : Fin l, M (rFn k) (cFn k) = γ :=
    fun k ↦ (mem_rowSet_iff.mp (eR k).2).choose_spec
  have hcFn_inj : Function.Injective cFn := by
    intro k₁ k₂ heq
    have h1 := hcFn_spec k₁
    have h2 := hcFn_spec k₂
    rw [heq] at h1
    exact hrFn_inj (hM.col_injective (cFn k₂) (h1.trans h2.symm))
  have hl_le_p : l ≤ p := by
    simpa [l] using Fintype.card_le_of_injective rFn hrFn_inj
  have hl_le_q : l ≤ q := by
    simpa [l] using Fintype.card_le_of_injective cFn hcFn_inj
  obtain ⟨ρ, hρ⟩ := exists_perm_of_injective hl_le_p rFn hrFn_inj
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective hl_le_q cFn hcFn_inj
  refine ⟨ρ, σ, fun t ht_p ht_q htl ↦ ?_⟩
  rw [reindexMatrix_apply, hρ t ht_p htl, hσ t ht_q htl, hcFn_spec]

end Invariants

end Papers.arxiv_2009_06955
