module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjun Liu, Leroy Chew, Marijn Heule,
   "Avoiding Monochromatic Rectangles Using Shift Patterns", arXiv:2012.12582 (v1),
   https://arxiv.org/abs/2012.12582. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2012_12582.Defs
public import Papers.arxiv_2012_12582.GridSymmetries

import Mathlib.Data.List.Nodup

/-!
# Classification of $Grid(4, 4, 2)$ and Shift Pattern on $Grid(10, 10, 3)$

Concrete grid witnesses, exact classification and enumeration of $Grid(4, 4, 2)$, and the
size-4 shift-pattern isomorphism on $Grid(10, 10, 3)$ for `arXiv:2012.12582v1`,
*Avoiding Monochromatic Rectangles Using Shift Patterns* by Zhenjun Liu, Leroy Chew, and Marijn
Heule.

## Main declarations

- `grid442Rep1`, `grid442Rep2`, `grid442Rep3`: canonical representatives of $Grid(4, 4, 2)$
- `isRectFreeColoring_grid442Rep1`, `isRectFreeColoring_grid442Rep2`,
  `isRectFreeColoring_grid442Rep3`: rectangle-freeness of the three representatives
- `not_gridIso_grid442Rep1_grid442Rep2`, `not_gridIso_grid442Rep1_grid442Rep3`,
  `not_gridIso_grid442Rep2_grid442Rep3`: pairwise non-isomorphism
- `grid442_classification`: every rectangle-free 2-coloring of $G_{4, 4}$ is isomorphic to one of
  the three representatives
- `card_grid442_eq`: exact count of 840 rectangle-free 2-colorings of $G_{4, 4}$
- `grid1010Rep`, `grid1010Shift`: canonical representative and size-4 right-shift coloring of
  $G_{10, 10}$ with 3 colors
- `isRectFreeColoring_grid1010Rep`, `isRectFreeColoring_grid1010Shift`, `gridIso_grid1010`,
  `hasGridRightShift_grid1010Shift`, `exists_grid1010_leftShift`, `exists_grid1010_bothShift`

## Source correspondence

- `section:class`, `figure:4_4_2_reprs` (`main.tex:899-970`): 840 solutions and 3 isomorphism
  classes for $Grid(4, 4, 2)$.
- `section:class`, `section:pattern`, `figure:shift_iso`, `table:10_10_3`
  (`main.tex:972, 980, 1235-1253`): $Grid(10, 10, 3)$ representative, isomorphism to the size-4
  shift coloring, and satisfiability of size-4 left/both shift constraints.

## Formalization Notes

None in this module; see `Papers/arxiv_2012_12582/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2012_12582

public section

/-! ### 1. Representatives of $Grid(4, 4, 2)$ and pairwise non-isomorphism -/

/-- First canonical representative of $Grid(4, 4, 2)$ (white = `0`, red = `1`). -/
@[expose] def grid442Rep1 : GridColoring 4 4 2 := fun p ↦
  let rows : List (List (Fin 2)) :=
    [ [1, 0, 0, 1],
      [1, 0, 1, 0],
      [0, 1, 0, 0],
      [0, 1, 1, 1] ]
  (rows.getD p.1.1 []).getD p.2.1 0

/-- Second canonical representative of $Grid(4, 4, 2)$ (white = `0`, red = `1`). -/
@[expose] def grid442Rep2 : GridColoring 4 4 2 := fun p ↦
  let rows : List (List (Fin 2)) :=
    [ [1, 0, 0, 1],
      [1, 0, 1, 0],
      [1, 1, 0, 0],
      [0, 1, 1, 1] ]
  (rows.getD p.1.1 []).getD p.2.1 0

/-- Third canonical representative of $Grid(4, 4, 2)$ (white = `0`, red = `1`). -/
@[expose] def grid442Rep3 : GridColoring 4 4 2 := fun p ↦
  let rows : List (List (Fin 2)) :=
    [ [1, 0, 1, 0],
      [1, 1, 0, 0],
      [0, 1, 0, 1],
      [0, 0, 1, 1] ]
  (rows.getD p.1.1 []).getD p.2.1 0

/-- `grid442Rep1` is a rectangle-free 2-coloring of $G_{4, 4}$. -/
theorem isRectFreeColoring_grid442Rep1 : IsRectFreeColoring grid442Rep1 :=
  isRectFreeColoring_of_rowColorPairs grid442Rep1 (by decide)

/-- `grid442Rep2` is a rectangle-free 2-coloring of $G_{4, 4}$. -/
theorem isRectFreeColoring_grid442Rep2 : IsRectFreeColoring grid442Rep2 :=
  isRectFreeColoring_of_rowColorPairs grid442Rep2 (by decide)

/-- `grid442Rep3` is a rectangle-free 2-coloring of $G_{4, 4}$. -/
theorem isRectFreeColoring_grid442Rep3 : IsRectFreeColoring grid442Rep3 :=
  isRectFreeColoring_of_rowColorPairs grid442Rep3 (by decide)

private def colorCard {n k : ℕ} (χ : GridColoring n n k) (c : Fin k) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ χ p = c).card

private lemma colorCard_colorPerm {n k : ℕ} (π : Equiv.Perm (Fin k)) (χ : GridColoring n n k)
    (c : Fin k) : colorCard (colorPerm π χ) c = colorCard χ (π⁻¹ c) := by
  simp only [colorCard, colorPerm_apply]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Equiv.eq_symm_apply π).symm

private lemma colorCard_rowPerm {n k : ℕ} (ρ : Equiv.Perm (Fin n)) (χ : GridColoring n n k)
    (c : Fin k) : colorCard (rowPerm ρ χ) c = colorCard χ c := by
  simp only [colorCard, rowPerm_apply]
  refine Finset.card_bij (fun p _ ↦ (ρ p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (ρ.injective h1) h2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(ρ⁻¹ p.1, p.2), ?_, by simp⟩
    simp [hp]

private lemma colorCard_colPerm {n k : ℕ} (γ : Equiv.Perm (Fin n)) (χ : GridColoring n n k)
    (c : Fin k) : colorCard (colPerm γ χ) c = colorCard χ c := by
  simp only [colorCard, colPerm_apply]
  refine Finset.card_bij (fun p _ ↦ (p.1, γ p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (γ.injective h2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(p.1, γ⁻¹ p.2), ?_, by simp⟩
    simp [hp]

private lemma colorCard_transpose {n k : ℕ} (χ : GridColoring n n k) (c : Fin k) :
    colorCard (transposeColoring χ) c = colorCard χ c := by
  simp only [colorCard, transposeColoring_apply]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h2 h1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(p.2, p.1), by simp [hp], rfl⟩

private lemma exists_colorCard_eq_of_gridIso {n k : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (h : GridIso χ₁ χ₂) (c : Fin k) : ∃ c' : Fin k, colorCard χ₂ c = colorCard χ₁ c' := by
  rw [gridIso_def] at h
  induction h generalizing c with
  | refl => exact ⟨c, rfl⟩
  | tail _ hstep ih =>
    rw [gridSymStep_iff] at hstep
    rcases hstep with ⟨π, rfl⟩ | ⟨ρ, rfl⟩ | ⟨γ, rfl⟩ | rfl
    · obtain ⟨c', hc'⟩ := ih (π⁻¹ c)
      exact ⟨c', by rw [colorCard_colorPerm, hc']⟩
    · obtain ⟨c', hc'⟩ := ih c
      exact ⟨c', by rw [colorCard_rowPerm, hc']⟩
    · obtain ⟨c', hc'⟩ := ih c
      exact ⟨c', by rw [colorCard_colPerm, hc']⟩
    · obtain ⟨c', hc'⟩ := ih c
      exact ⟨c', by rw [colorCard_transpose, hc']⟩

private def AllLinesBalanced (χ : GridColoring 4 4 2) : Prop :=
  (∀ (i : Fin 4) (c : Fin 2), (Finset.univ.filter fun j : Fin 4 ↦ χ (i, j) = c).card = 2) ∧
  (∀ (j : Fin 4) (c : Fin 2), (Finset.univ.filter fun i : Fin 4 ↦ χ (i, j) = c).card = 2)

private lemma allLinesBalanced_colorPerm {χ : GridColoring 4 4 2} (π : Equiv.Perm (Fin 2))
    (hb : AllLinesBalanced χ) : AllLinesBalanced (colorPerm π χ) := by
  refine ⟨fun i c ↦ ?_, fun j c ↦ ?_⟩
  · have heq : (Finset.univ.filter fun j : Fin 4 ↦ colorPerm π χ (i, j) = c) =
        Finset.univ.filter fun j : Fin 4 ↦ χ (i, j) = π⁻¹ c := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, colorPerm_apply]
      exact (Equiv.eq_symm_apply π).symm
    rw [heq]; exact hb.1 i (π⁻¹ c)
  · have heq : (Finset.univ.filter fun i : Fin 4 ↦ colorPerm π χ (i, j) = c) =
        Finset.univ.filter fun i : Fin 4 ↦ χ (i, j) = π⁻¹ c := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, colorPerm_apply]
      exact (Equiv.eq_symm_apply π).symm
    rw [heq]; exact hb.2 j (π⁻¹ c)

private lemma allLinesBalanced_rowPerm {χ : GridColoring 4 4 2} (ρ : Equiv.Perm (Fin 4))
    (hb : AllLinesBalanced χ) : AllLinesBalanced (rowPerm ρ χ) := by
  refine ⟨fun i c ↦ ?_, fun j c ↦ ?_⟩
  · simpa only [rowPerm_apply] using hb.1 (ρ i) c
  · have hbij : (Finset.univ.filter fun i : Fin 4 ↦ rowPerm ρ χ (i, j) = c).card =
        (Finset.univ.filter fun i : Fin 4 ↦ χ (i, j) = c).card := by
      refine Finset.card_bij (fun i _ ↦ ρ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPerm_apply] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h; exact ρ.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨ρ⁻¹ i, by simp [hi], by simp⟩
    rw [hbij]; exact hb.2 j c

private lemma allLinesBalanced_colPerm {χ : GridColoring 4 4 2} (γ : Equiv.Perm (Fin 4))
    (hb : AllLinesBalanced χ) : AllLinesBalanced (colPerm γ χ) := by
  refine ⟨fun i c ↦ ?_, fun j c ↦ ?_⟩
  · have hbij : (Finset.univ.filter fun j : Fin 4 ↦ colPerm γ χ (i, j) = c).card =
        (Finset.univ.filter fun j : Fin 4 ↦ χ (i, j) = c).card := by
      refine Finset.card_bij (fun j _ ↦ γ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, colPerm_apply] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h; exact γ.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨γ⁻¹ j, by simp [hj], by simp⟩
    rw [hbij]; exact hb.1 i c
  · simpa only [colPerm_apply] using hb.2 (γ j) c

private lemma allLinesBalanced_transpose {χ : GridColoring 4 4 2}
    (hb : AllLinesBalanced χ) : AllLinesBalanced (transposeColoring χ) := by
  refine ⟨fun i c ↦ ?_, fun j c ↦ ?_⟩
  · simpa only [transposeColoring_apply] using hb.2 i c
  · simpa only [transposeColoring_apply] using hb.1 j c

private lemma allLinesBalanced_of_gridIso {χ₁ χ₂ : GridColoring 4 4 2} (h : GridIso χ₁ χ₂)
    (hb : AllLinesBalanced χ₁) : AllLinesBalanced χ₂ := by
  rw [gridIso_def] at h
  induction h with
  | refl => exact hb
  | tail _ hstep ih =>
    rw [gridSymStep_iff] at hstep
    rcases hstep with ⟨π, rfl⟩ | ⟨ρ, rfl⟩ | ⟨γ, rfl⟩ | rfl
    · exact allLinesBalanced_colorPerm π ih
    · exact allLinesBalanced_rowPerm ρ ih
    · exact allLinesBalanced_colPerm γ ih
    · exact allLinesBalanced_transpose ih

/-- `grid442Rep1` and `grid442Rep2` are not isomorphic (color counts `{8, 8}` vs `{7, 9}`). -/
theorem not_gridIso_grid442Rep1_grid442Rep2 : ¬ GridIso grid442Rep1 grid442Rep2 := by
  intro h
  obtain ⟨c', hc'⟩ := exists_colorCard_eq_of_gridIso h 0
  have h0 : colorCard grid442Rep2 0 = 7 := by decide
  have h1 : colorCard grid442Rep1 0 = 8 := by decide
  have h2 : colorCard grid442Rep1 1 = 8 := by decide
  fin_cases c'
  · change colorCard grid442Rep2 0 = colorCard grid442Rep1 0 at hc'; omega
  · change colorCard grid442Rep2 0 = colorCard grid442Rep1 1 at hc'; omega

/-- `grid442Rep2` and `grid442Rep3` are not isomorphic (color counts `{7, 9}` vs `{8, 8}`). -/
theorem not_gridIso_grid442Rep2_grid442Rep3 : ¬ GridIso grid442Rep2 grid442Rep3 := by
  intro h
  obtain ⟨c', hc'⟩ := exists_colorCard_eq_of_gridIso (gridIso_symm h) 0
  have h0 : colorCard grid442Rep2 0 = 7 := by decide
  have h1 : colorCard grid442Rep3 0 = 8 := by decide
  have h2 : colorCard grid442Rep3 1 = 8 := by decide
  fin_cases c'
  · change colorCard grid442Rep2 0 = colorCard grid442Rep3 0 at hc'; omega
  · change colorCard grid442Rep2 0 = colorCard grid442Rep3 1 at hc'; omega

/-- `grid442Rep1` and `grid442Rep3` are not isomorphic (`grid442Rep3` has all rows and columns
balanced, whereas `grid442Rep1` has a weight-1 row). -/
theorem not_gridIso_grid442Rep1_grid442Rep3 : ¬ GridIso grid442Rep1 grid442Rep3 := by
  intro h
  have h3 : AllLinesBalanced grid442Rep3 := by
    refine ⟨?_, ?_⟩ <;> decide
  have h1 : AllLinesBalanced grid442Rep1 := allLinesBalanced_of_gridIso (gridIso_symm h) h3
  have hrow := h1.1 2 1
  have hval : (Finset.univ.filter fun j : Fin 4 ↦ grid442Rep1 (2, j) = 1).card = 1 := by decide
  omega

/-! ### 2. Exact classification and enumeration of $Grid(4, 4, 2)$ -/

private def rowBit (r : Fin 16) (j : Fin 4) : Fin 2 :=
  ⟨(r.1 / 2 ^ j.1) % 2, Nat.mod_lt _ (by omega)⟩

private def encodeRow (f : Fin 4 → Fin 2) : Fin 16 :=
  ⟨(f 0).1 + 2 * (f 1).1 + 4 * (f 2).1 + 8 * (f 3).1, by
    have h0 := (f 0).isLt; have h1 := (f 1).isLt
    have h2 := (f 2).isLt; have h3 := (f 3).isLt
    omega⟩

private lemma rowBit_encodeRow (f : Fin 4 → Fin 2) (j : Fin 4) :
    rowBit (encodeRow f) j = f j := by
  have h0 := (f 0).isLt; have h1 := (f 1).isLt
  have h2 := (f 2).isLt; have h3 := (f 3).isLt
  fin_cases j <;> ext <;> simp [rowBit, encodeRow] <;> omega

private lemma encodeRow_rowBit (r : Fin 16) : encodeRow (rowBit r) = r := by
  revert r; decide

private def grid442ToTuple (χ : GridColoring 4 4 2) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  (encodeRow (fun j ↦ χ (0, j)), encodeRow (fun j ↦ χ (1, j)),
   encodeRow (fun j ↦ χ (2, j)), encodeRow (fun j ↦ χ (3, j)))

private def tupleToGrid442 (t : Fin 16 × Fin 16 × Fin 16 × Fin 16) : GridColoring 4 4 2 :=
  fun p ↦ match p.1.1 with
    | 0 => rowBit t.1 p.2
    | 1 => rowBit t.2.1 p.2
    | 2 => rowBit t.2.2.1 p.2
    | _ => rowBit t.2.2.2 p.2

private def grid442Equiv : GridColoring 4 4 2 ≃ Fin 16 × Fin 16 × Fin 16 × Fin 16 where
  toFun := grid442ToTuple
  invFun := tupleToGrid442
  left_inv χ := by
    funext ⟨i, j⟩
    fin_cases i <;> exact rowBit_encodeRow _ j
  right_inv t := by
    rcases t with ⟨r0, r1, r2, r3⟩
    simp only [grid442ToTuple, tupleToGrid442]
    exact Prod.ext (encodeRow_rowBit r0)
      (Prod.ext (encodeRow_rowBit r1)
        (Prod.ext (encodeRow_rowBit r2) (encodeRow_rowBit r3)))

private lemma tupleToGrid442_grid442ToTuple (χ : GridColoring 4 4 2) :
    tupleToGrid442 (grid442ToTuple χ) = χ :=
  grid442Equiv.symm_apply_apply χ

private def rowCompat (a b : Fin 16) : Bool :=
  (List.finRange 4).all fun j₁ ↦
    (List.finRange 4).all fun j₂ ↦
      !(decide (j₁ < j₂) && (rowBit a j₁ == rowBit a j₂) &&
        (rowBit a j₁ == rowBit b j₁) && (rowBit a j₁ == rowBit b j₂))

private lemma rowCompat_iff (a b : Fin 16) :
    rowCompat a b = true ↔
      ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
        rowBit a j₁ = rowBit a j₂ → rowBit a j₁ = rowBit b j₁ → rowBit a j₁ ≠ rowBit b j₂ := by
  revert a b; decide

private lemma rowCompat_symm (a b : Fin 16) : rowCompat a b = rowCompat b a := by
  revert a b; decide

private def isValidTuple (t : Fin 16 × Fin 16 × Fin 16 × Fin 16) : Prop :=
  rowCompat t.1 t.2.1 = true ∧ rowCompat t.1 t.2.2.1 = true ∧ rowCompat t.1 t.2.2.2 = true ∧
  rowCompat t.2.1 t.2.2.1 = true ∧ rowCompat t.2.1 t.2.2.2 = true ∧
  rowCompat t.2.2.1 t.2.2.2 = true

private lemma isRectFreeColoring_tupleToGrid442_iff (t : Fin 16 × Fin 16 × Fin 16 × Fin 16) :
    IsRectFreeColoring (tupleToGrid442 t) ↔ isValidTuple t := by
  rcases t with ⟨r0, r1, r2, r3⟩
  rw [isRectFreeColoring_iff]
  simp only [isValidTuple, rowCompat_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j₁ j₂ hne h1 h2; exact h (by decide : (0 : Fin 4) ≠ 1) hne h1 h2
    · intro j₁ j₂ hne h1 h2; exact h (by decide : (0 : Fin 4) ≠ 2) hne h1 h2
    · intro j₁ j₂ hne h1 h2; exact h (by decide : (0 : Fin 4) ≠ 3) hne h1 h2
    · intro j₁ j₂ hne h1 h2; exact h (by decide : (1 : Fin 4) ≠ 2) hne h1 h2
    · intro j₁ j₂ hne h1 h2; exact h (by decide : (1 : Fin 4) ≠ 3) hne h1 h2
    · intro j₁ j₂ hne h1 h2; exact h (by decide : (2 : Fin 4) ≠ 3) hne h1 h2
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩ a c b d hac hbd h1 h2 h3
    have symm : ∀ x y : Fin 16,
        (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
          rowBit x j₁ = rowBit x j₂ → rowBit x j₁ = rowBit y j₁ → rowBit x j₁ ≠ rowBit y j₂) →
        (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
          rowBit y j₁ = rowBit y j₂ → rowBit y j₁ = rowBit x j₁ → rowBit y j₁ ≠ rowBit x j₂) := by
      intro x y hxy j₁ j₂ hne e1 e2 e3
      exact hxy j₁ j₂ hne (e2.symm.trans e3) e2.symm (e2.symm.trans e1)
    fin_cases a <;> fin_cases c
    all_goals first
      | exact hac rfl
      | exact h01 b d hbd h1 h2 h3
      | exact h02 b d hbd h1 h2 h3
      | exact h03 b d hbd h1 h2 h3
      | exact h12 b d hbd h1 h2 h3
      | exact h13 b d hbd h1 h2 h3
      | exact h23 b d hbd h1 h2 h3
      | exact symm r0 r1 h01 b d hbd h1 h2 h3
      | exact symm r0 r2 h02 b d hbd h1 h2 h3
      | exact symm r0 r3 h03 b d hbd h1 h2 h3
      | exact symm r1 r2 h12 b d hbd h1 h2 h3
      | exact symm r1 r3 h13 b d hbd h1 h2 h3
      | exact symm r2 r3 h23 b d hbd h1 h2 h3

private def valid442List : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun r0 ↦
    let c1 := (List.finRange 16).filter (rowCompat r0)
    c1.flatMap fun r1 ↦
      let c2 := c1.filter (rowCompat r1)
      c2.flatMap fun r2 ↦
        (c2.filter (rowCompat r2)).map fun r3 ↦ (r0, r1, r2, r3)

private lemma mem_valid442List_iff (t : Fin 16 × Fin 16 × Fin 16 × Fin 16) :
    t ∈ valid442List ↔ isValidTuple t := by
  rcases t with ⟨r0, r1, r2, r3⟩
  simp only [valid442List, isValidTuple, List.mem_flatMap, List.mem_filter, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨a0, a1, h01, a2, ⟨h02, h12⟩, a3, ⟨⟨h03, h13⟩, h23⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    exact ⟨h01, h02, h03, h12, h13, h23⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩
    exact ⟨r0, r1, h01, r2, ⟨h02, h12⟩, r3, ⟨⟨h03, h13⟩, h23⟩, rfl⟩

private lemma nodup_valid442List : valid442List.Nodup := by
  unfold valid442List
  rw [List.nodup_flatMap]
  refine ⟨fun r0 _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun r1 _ ↦ ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun r2 _ ↦ ?_, ?_⟩
      · exact ((((List.nodup_finRange 16).filter _).filter _).filter _).map
          (fun a b h ↦ by cases h; rfl)
      · exact (((List.nodup_finRange 16).filter _).filter _).imp fun hne t ht₁ ht₂ ↦ by
          simp only [List.mem_map] at ht₁ ht₂
          rcases ht₁ with ⟨_, _, rfl⟩
          rcases ht₂ with ⟨_, _, heq⟩
          cases heq
          exact hne rfl
    · exact ((List.nodup_finRange 16).filter _).imp fun hne t ht₁ ht₂ ↦ by
        simp only [List.mem_flatMap, List.mem_map] at ht₁ ht₂
        rcases ht₁ with ⟨_, _, _, _, rfl⟩
        rcases ht₂ with ⟨_, _, _, _, heq⟩
        cases heq
        exact hne rfl
  · exact (List.nodup_finRange 16).imp fun hne t ht₁ ht₂ ↦ by
      simp only [List.mem_flatMap, List.mem_map] at ht₁ ht₂
      rcases ht₁ with ⟨_, _, _, _, _, _, rfl⟩
      rcases ht₂ with ⟨_, _, _, _, _, _, heq⟩
      cases heq
      exact hne rfl

private def compatCountFromRow (r0 : Fin 16) : ℕ :=
  let c1 := (List.finRange 16).filter (rowCompat r0)
  (c1.map fun r1 ↦
    let c2 := c1.filter (rowCompat r1)
    (c2.map fun r2 ↦ (c2.filter (rowCompat r2)).length).sum).sum

private lemma length_valid442List_eq_sum :
    valid442List.length = ((List.finRange 16).map compatCountFromRow).sum := by
  simp only [valid442List, List.length_flatMap, List.length_map]
  rfl

private lemma compatCountFromRow_val (r0 : Fin 16) :
    compatCountFromRow r0 =
      if r0 = 0 ∨ r0 = 15 then 0
      else if r0 = 1 ∨ r0 = 2 ∨ r0 = 4 ∨ r0 = 8 ∨ r0 = 7 ∨ r0 = 11 ∨ r0 = 13 ∨ r0 = 14 then 24
      else 108 := by
  fin_cases r0 <;> decide

private lemma length_valid442List : valid442List.length = 840 := by
  rw [length_valid442List_eq_sum]
  have hmap : (List.finRange 16).map compatCountFromRow =
      [0, 24, 24, 108, 24, 108, 108, 24, 24, 108, 108, 24, 108, 24, 24, 0] := by
    have hv : ∀ r : Fin 16, compatCountFromRow r =
        if r = 0 ∨ r = 15 then 0
        else if r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 14 then 24
        else 108 := compatCountFromRow_val
    simp only [List.finRange_succ, List.finRange_zero, Nat.reduceAdd,
      Fin.isValue, List.map_cons, List.map_nil, hv]
    decide
  rw [hmap]
  decide

/-- Exact enumeration of $Grid(4, 4, 2)$: there are precisely 840 rectangle-free 2-colorings of
$G_{4, 4}$. -/
theorem card_grid442_eq :
    Fintype.card {χ : GridColoring 4 4 2 // IsRectFreeColoring χ} = 840 := by
  classical
  have heq : Fintype.card {χ : GridColoring 4 4 2 // IsRectFreeColoring χ} =
      Fintype.card {t : Fin 16 × Fin 16 × Fin 16 × Fin 16 // isValidTuple t} := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨χ, hχ⟩ ↦
          ⟨grid442Equiv χ, (isRectFreeColoring_tupleToGrid442_iff _).mp
            (by change IsRectFreeColoring (tupleToGrid442 (grid442ToTuple χ))
                rw [tupleToGrid442_grid442ToTuple]
                exact hχ)⟩
        invFun := fun ⟨t, ht⟩ ↦
          ⟨tupleToGrid442 t, (isRectFreeColoring_tupleToGrid442_iff t).mpr ht⟩
        left_inv := fun ⟨χ, _⟩ ↦ Subtype.ext (grid442Equiv.symm_apply_apply χ)
        right_inv := fun ⟨t, _⟩ ↦ Subtype.ext (grid442Equiv.apply_symm_apply t) }
  rw [heq]
  have hfinset : (Finset.univ.filter fun t : Fin 16 × Fin 16 × Fin 16 × Fin 16 ↦
      isValidTuple t) = valid442List.toFinset := by
    ext t
    simp [mem_valid442List_iff]
  rw [Fintype.card_subtype, hfinset, List.toFinset_card_of_nodup nodup_valid442List,
    length_valid442List]

private def rowWeight (r : Fin 16) : ℕ :=
  (rowBit r 0).1 + (rowBit r 1).1 + (rowBit r 2).1 + (rowBit r 3).1

private lemma no_weight_zero_or_four (r0 r1 r2 : Fin 16)
    (h01 : rowCompat r0 r1 = true) (h02 : rowCompat r0 r2 = true)
    (h12 : rowCompat r1 r2 = true) :
    rowWeight r0 ≠ 0 ∧ rowWeight r0 ≠ 4 := by
  revert r0 r1 r2; decide

private lemma normalize_weight_three (r : Fin 16) (hw : rowWeight r = 3) :
    ∃ γ : Equiv.Perm (Fin 4), encodeRow (fun j ↦ rowBit r (γ j)) = 7 := by
  have hcases : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 14 := by
    revert r hw; decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨Equiv.swap 2 3, by decide⟩
  · exact ⟨Equiv.swap 1 3, by decide⟩
  · exact ⟨Equiv.swap 0 3, by decide⟩

private lemma normalize_weight_two (r : Fin 16) (hw : rowWeight r = 2) :
    ∃ γ : Equiv.Perm (Fin 4), encodeRow (fun j ↦ rowBit r (γ j)) = 3 := by
  have hcases : r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 9 ∨ r = 10 ∨ r = 12 := by
    revert r hw; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨Equiv.swap 1 2, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide⟩
  · exact ⟨Equiv.swap 1 3, by decide⟩
  · exact ⟨Equiv.swap 0 3, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩

private def mkPerm4 (f g : Fin 4 → Fin 4) (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin 4) where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf

private def perm4OfList (l linv : List (Fin 4))
    (hl : ∀ i : Fin 4, linv.getD (l.getD i.1 0).1 0 = i)
    (hr : ∀ i : Fin 4, l.getD (linv.getD i.1 0).1 0 = i) : Equiv.Perm (Fin 4) :=
  mkPerm4 (fun i ↦ l.getD i.1 0) (fun i ↦ linv.getD i.1 0) hl hr

private lemma gridIso_rowPerm_tuple {χ : GridColoring 4 4 2} (ρ : Equiv.Perm (Fin 4)) :
    GridIso χ (rowPerm ρ χ) :=
  gridIso_of_perms 1 ρ 1 false (by funext ⟨i, j⟩; simp)

private lemma gridIso_colPerm_tuple {χ : GridColoring 4 4 2} (γ : Equiv.Perm (Fin 4)) :
    GridIso χ (colPerm γ χ) :=
  gridIso_of_perms 1 1 γ false (by funext ⟨i, j⟩; simp)

private lemma gridIso_colorPerm_tuple {χ : GridColoring 4 4 2} (π : Equiv.Perm (Fin 2)) :
    GridIso χ (colorPerm π χ) :=
  gridIso_of_perms π 1 1 false (by funext ⟨i, j⟩; simp)

private lemma gridIso_transpose_tuple {χ : GridColoring 4 4 2} :
    GridIso χ (transposeColoring χ) :=
  gridIso_of_perms 1 1 1 true (by funext ⟨i, j⟩; simp)

private lemma gridIso_of_rowCol_apply {n k : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (ρ γ : Equiv.Perm (Fin n)) (h : ∀ p : Fin n × Fin n, χ₂ p = χ₁ (ρ p.1, γ p.2)) :
    GridIso χ₁ χ₂ := by
  refine gridIso_of_perms 1 ρ γ false ?_
  funext ⟨i, j⟩
  simp [h (i, j)]

private lemma case1_pair_info (a b : Fin 16)
    (h0a : rowCompat 7 a = true) (h0b : rowCompat 7 b = true) (hab : rowCompat a b = true) :
    (a = 4 ∨ a = 12 ∨ a = 2 ∨ a = 10 ∨ a = 1 ∨ a = 9) ∧ a.1 % 8 ≠ b.1 % 8 := by
  revert a b; decide

private lemma case1_ordered_iso (r1 r2 r3 : Fin 16)
    (h1 : r1 = 4 ∨ r1 = 12) (h2 : r2 = 2 ∨ r2 = 10) (h3 : r3 = 1 ∨ r3 = 9)
    (hvalid : isValidTuple (7, r1, r2, r3)) :
    GridIso (tupleToGrid442 (7, r1, r2, r3)) grid442Rep1 ∨
    GridIso (tupleToGrid442 (7, r1, r2, r3)) grid442Rep2 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · exfalso; exact absurd hvalid.2.2.2.1 (by decide)
  · exfalso; exact absurd hvalid.2.2.2.1 (by decide)
  · exfalso; exact absurd hvalid.2.2.2.2.1 (by decide)
  · left
    refine gridIso_of_rowCol_apply
      (perm4OfList [2, 3, 1, 0] [3, 2, 0, 1] (by decide) (by decide))
      (perm4OfList [3, 2, 0, 1] [2, 3, 1, 0] (by decide) (by decide)) ?_
    decide
  · exfalso; exact absurd hvalid.2.2.2.2.2 (by decide)
  · left
    refine gridIso_of_rowCol_apply
      (perm4OfList [1, 3, 2, 0] [3, 0, 2, 1] (by decide) (by decide))
      (perm4OfList [3, 1, 0, 2] [2, 1, 3, 0] (by decide) (by decide)) ?_
    decide
  · left
    refine gridIso_of_rowCol_apply
      (perm4OfList [1, 2, 3, 0] [3, 0, 1, 2] (by decide) (by decide))
      (perm4OfList [3, 0, 1, 2] [1, 2, 3, 0] (by decide) (by decide)) ?_
    decide
  · right
    refine gridIso_of_rowCol_apply
      (perm4OfList [1, 2, 3, 0] [3, 0, 1, 2] (by decide) (by decide))
      (perm4OfList [3, 0, 1, 2] [1, 2, 3, 0] (by decide) (by decide)) ?_
    decide

private lemma tupleToGrid442_row_eq (r0 r1 r2 r3 : Fin 16) (i j : Fin 4) :
    tupleToGrid442 (r0, r1, r2, r3) (i, j) =
      rowBit (match i.1 with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3) j := by
  fin_cases i <;> rfl

private lemma rowPerm_tuple4 (r0 r1 r2 r3 s1 s2 s3 : Fin 16)
    (l linv : List (Fin 4))
    (hl : ∀ i : Fin 4, linv.getD (l.getD i.1 0).1 0 = i)
    (hr : ∀ i : Fin 4, l.getD (linv.getD i.1 0).1 0 = i)
    (h0 : l.getD 0 0 = 0)
    (h1 : (match (l.getD 1 0).1 with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3) = s1)
    (h2 : (match (l.getD 2 0).1 with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3) = s2)
    (h3 : (match (l.getD 3 0).1 with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3) = s3) :
    rowPerm (perm4OfList l linv hl hr) (tupleToGrid442 (r0, r1, r2, r3)) =
      tupleToGrid442 (r0, s1, s2, s3) := by
  funext ⟨i, j⟩
  rw [rowPerm_apply]
  fin_cases i
  · change tupleToGrid442 (r0, r1, r2, r3) (l.getD 0 0, j) = rowBit r0 j
    rw [h0]; rfl
  · change tupleToGrid442 (r0, r1, r2, r3) (l.getD 1 0, j) = rowBit s1 j
    rw [tupleToGrid442_row_eq, h1]
  · change tupleToGrid442 (r0, r1, r2, r3) (l.getD 2 0, j) = rowBit s2 j
    rw [tupleToGrid442_row_eq, h2]
  · change tupleToGrid442 (r0, r1, r2, r3) (l.getD 3 0, j) = rowBit s3 j
    rw [tupleToGrid442_row_eq, h3]

private lemma case1_from_row0_eq_7 (r1 r2 r3 : Fin 16)
    (hvalid : isValidTuple (7, r1, r2, r3)) :
    GridIso (tupleToGrid442 (7, r1, r2, r3)) grid442Rep1 ∨
    GridIso (tupleToGrid442 (7, r1, r2, r3)) grid442Rep2 := by
  have hi12 := case1_pair_info r1 r2 hvalid.1 hvalid.2.1 hvalid.2.2.2.1
  have hi13 := case1_pair_info r1 r3 hvalid.1 hvalid.2.2.1 hvalid.2.2.2.2.1
  have hi23 := case1_pair_info r2 r3 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.2.2
  have hi32 := case1_pair_info r3 r2 hvalid.2.2.1 hvalid.2.1
    (by rw [rowCompat_symm]; exact hvalid.2.2.2.2.2)
  have hmod : ∀ x : Fin 16,
      (x = 4 ∨ x = 12 ∨ x = 2 ∨ x = 10 ∨ x = 1 ∨ x = 9) →
      (x.1 % 8 = 4 ∧ (x = 4 ∨ x = 12)) ∨
      (x.1 % 8 = 2 ∧ (x = 2 ∨ x = 10)) ∨
      (x.1 % 8 = 1 ∧ (x = 1 ∨ x = 9)) := by
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  have hm1 := hmod r1 hi12.1
  have hm2 := hmod r2 hi23.1
  have hm3 := hmod r3 hi32.1
  have h12ne := hi12.2
  have h13ne := hi13.2
  have h23ne := hi23.2
  have apply_perm : ∀ (l linv : List (Fin 4))
      (hl : ∀ i : Fin 4, linv.getD (l.getD i.1 0).1 0 = i)
      (hr : ∀ i : Fin 4, l.getD (linv.getD i.1 0).1 0 = i)
      (s1 s2 s3 : Fin 16),
      rowPerm (perm4OfList l linv hl hr) (tupleToGrid442 (7, r1, r2, r3)) =
        tupleToGrid442 (7, s1, s2, s3) →
      (s1 = 4 ∨ s1 = 12) → (s2 = 2 ∨ s2 = 10) → (s3 = 1 ∨ s3 = 9) →
      GridIso (tupleToGrid442 (7, r1, r2, r3)) grid442Rep1 ∨
      GridIso (tupleToGrid442 (7, r1, r2, r3)) grid442Rep2 := by
    intro l linv hl hr s1 s2 s3 heq hs1 hs2 hs3
    have hiso : GridIso (tupleToGrid442 (7, r1, r2, r3)) (tupleToGrid442 (7, s1, s2, s3)) :=
      heq ▸ gridIso_rowPerm_tuple (perm4OfList l linv hl hr)
    have hrf : IsRectFreeColoring (tupleToGrid442 (7, s1, s2, s3)) :=
      hiso.isRectFree ((isRectFreeColoring_tupleToGrid442_iff _).mpr hvalid)
    have hvs : isValidTuple (7, s1, s2, s3) :=
      (isRectFreeColoring_tupleToGrid442_iff _).mp hrf
    rcases case1_ordered_iso s1 s2 s3 hs1 hs2 hs3 hvs with h | h
    · exact Or.inl (gridIso_trans hiso h)
    · exact Or.inr (gridIso_trans hiso h)
  rcases hm1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
    rcases hm2 with ⟨e2, h2⟩ | ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
    rcases hm3 with ⟨e3, h3⟩ | ⟨e3, h3⟩ | ⟨e3, h3⟩
  all_goals first
    | omega
    | exact apply_perm [0, 1, 2, 3] [0, 1, 2, 3] (by decide) (by decide) r1 r2 r3
        (rowPerm_tuple4 7 r1 r2 r3 r1 r2 r3 _ _ _ _ rfl rfl rfl rfl) h1 h2 h3
    | exact apply_perm [0, 1, 3, 2] [0, 1, 3, 2] (by decide) (by decide) r1 r3 r2
        (rowPerm_tuple4 7 r1 r2 r3 r1 r3 r2 _ _ _ _ rfl rfl rfl rfl) h1 h3 h2
    | exact apply_perm [0, 2, 1, 3] [0, 2, 1, 3] (by decide) (by decide) r2 r1 r3
        (rowPerm_tuple4 7 r1 r2 r3 r2 r1 r3 _ _ _ _ rfl rfl rfl rfl) h2 h1 h3
    | exact apply_perm [0, 3, 1, 2] [0, 2, 3, 1] (by decide) (by decide) r3 r1 r2
        (rowPerm_tuple4 7 r1 r2 r3 r3 r1 r2 _ _ _ _ rfl rfl rfl rfl) h3 h1 h2
    | exact apply_perm [0, 2, 3, 1] [0, 3, 1, 2] (by decide) (by decide) r2 r3 r1
        (rowPerm_tuple4 7 r1 r2 r3 r2 r3 r1 _ _ _ _ rfl rfl rfl rfl) h2 h3 h1
    | exact apply_perm [0, 3, 2, 1] [0, 3, 2, 1] (by decide) (by decide) r3 r2 r1
        (rowPerm_tuple4 7 r1 r2 r3 r3 r2 r1 _ _ _ _ rfl rfl rfl rfl) h3 h2 h1

private lemma case1_of_row_weight_ne_two {χ : GridColoring 4 4 2} (hχ : IsRectFreeColoring χ)
    (i₀ : Fin 4) (hne : rowWeight (encodeRow (fun j ↦ χ (i₀, j))) ≠ 2) :
    GridIso χ grid442Rep1 ∨ GridIso χ grid442Rep2 := by
  set χ₁ := rowPerm (Equiv.swap 0 i₀) χ
  have hiso₁ : GridIso χ χ₁ := gridIso_rowPerm_tuple (Equiv.swap 0 i₀)
  have hrf₁ : IsRectFreeColoring χ₁ := hiso₁.isRectFree hχ
  set t₁ := grid442ToTuple χ₁
  have hvalid₁ : isValidTuple t₁ :=
    (isRectFreeColoring_tupleToGrid442_iff t₁).mp
      (by rw [tupleToGrid442_grid442ToTuple]; exact hrf₁)
  have hrow0 : t₁.1 = encodeRow (fun j ↦ χ (i₀, j)) := by
    simp [t₁, grid442ToTuple, χ₁, rowPerm_apply]
  have hne0 : rowWeight t₁.1 ≠ 2 := hrow0 ▸ hne
  have h04 := no_weight_zero_or_four t₁.1 t₁.2.1 t₁.2.2.1
    hvalid₁.1 hvalid₁.2.1 hvalid₁.2.2.2.1
  have hle4 : rowWeight t₁.1 ≤ 4 := by
    have h0 := (rowBit t₁.1 0).isLt; have h1 := (rowBit t₁.1 1).isLt
    have h2 := (rowBit t₁.1 2).isLt; have h3 := (rowBit t₁.1 3).isLt
    simp only [rowWeight]; omega
  have hw13 : rowWeight t₁.1 = 1 ∨ rowWeight t₁.1 = 3 := by omega
  have hstep2 : ∃ χ₂ : GridColoring 4 4 2, GridIso χ₁ χ₂ ∧
      rowWeight (encodeRow (fun j ↦ χ₂ (0, j))) = 3 := by
    rcases hw13 with hw1 | hw3
    · refine ⟨colorPerm (Equiv.swap 0 1) χ₁, gridIso_colorPerm_tuple _, ?_⟩
      have heq : encodeRow (fun j ↦ colorPerm (Equiv.swap 0 1) χ₁ (0, j)) =
          encodeRow (fun j ↦ Equiv.swap 0 1 (rowBit t₁.1 j)) := by
        congr 1; funext j; simp [t₁, grid442ToTuple, rowBit_encodeRow]
      rw [heq]
      have hflip : ∀ r : Fin 16, rowWeight r = 1 →
          rowWeight (encodeRow (fun j ↦ Equiv.swap 0 1 (rowBit r j))) = 3 := by
        decide
      exact hflip t₁.1 hw1
    · exact ⟨χ₁, gridIso_refl χ₁, hw3⟩
  obtain ⟨χ₂, hiso₂, hw3⟩ := hstep2
  obtain ⟨γ, hγ⟩ := normalize_weight_three (encodeRow (fun j ↦ χ₂ (0, j))) hw3
  set χ₃ := colPerm γ χ₂
  have hiso₃ : GridIso χ₂ χ₃ := gridIso_colPerm_tuple γ
  have hiso : GridIso χ χ₃ := gridIso_trans hiso₁ (gridIso_trans hiso₂ hiso₃)
  have hrf₃ : IsRectFreeColoring χ₃ := hiso.isRectFree hχ
  set t₃ := grid442ToTuple χ₃
  have ht₃_eq : tupleToGrid442 t₃ = χ₃ := tupleToGrid442_grid442ToTuple χ₃
  have hvalid₃ : isValidTuple t₃ :=
    (isRectFreeColoring_tupleToGrid442_iff t₃).mp (ht₃_eq.symm ▸ hrf₃)
  have hr0_eq : t₃.1 = 7 := by
    have h1 : t₃.1 = encodeRow (fun j ↦ χ₃ (0, j)) := rfl
    have h2 : (fun j ↦ χ₃ (0, j)) =
        (fun j ↦ rowBit (encodeRow (fun j' ↦ χ₂ (0, j'))) (γ j)) := by
      funext j; simp [χ₃, colPerm_apply, rowBit_encodeRow]
    rw [h1, h2, hγ]
  rcases t₃ with ⟨r0, r1, r2, r3⟩
  dsimp only at hr0_eq
  subst hr0_eq
  rcases case1_from_row0_eq_7 r1 r2 r3 hvalid₃ with h | h
  · exact Or.inl (gridIso_trans hiso (ht₃_eq ▸ h))
  · exact Or.inr (gridIso_trans hiso (ht₃_eq ▸ h))

private lemma case2_base_iso1 :
    GridIso (tupleToGrid442 (3, 12, 5, 10)) grid442Rep3 := by
  refine gridIso_of_rowCol_apply
    (perm4OfList [0, 2, 1, 3] [0, 2, 1, 3] (by decide) (by decide))
    (perm4OfList [0, 2, 1, 3] [0, 2, 1, 3] (by decide) (by decide)) ?_
  decide

private lemma case2_base_iso2 :
    GridIso (tupleToGrid442 (3, 12, 9, 6)) grid442Rep3 := by
  have hcol : colPerm (Equiv.swap 2 3) (tupleToGrid442 (3, 12, 9, 6)) =
      tupleToGrid442 (3, 12, 5, 10) := by
    funext ⟨i, j⟩
    rw [colPerm_apply]
    revert i j
    decide
  exact gridIso_trans (hcol ▸ gridIso_colPerm_tuple (Equiv.swap 2 3)) case2_base_iso1

private lemma case2_triples (r1 r2 r3 : Fin 16)
    (hw1 : rowWeight r1 = 2) (hw2 : rowWeight r2 = 2) (hw3 : rowWeight r3 = 2)
    (hvalid : isValidTuple (3, r1, r2, r3))
    (hc : ∀ j : Fin 4,
      (rowBit 3 j).1 + (rowBit r1 j).1 + (rowBit r2 j).1 + (rowBit r3 j).1 = 2) :
    ((r1, r2, r3) = (12, 5, 10) ∨ (r1, r2, r3) = (12, 10, 5) ∨
     (r1, r2, r3) = (5, 12, 10) ∨ (r1, r2, r3) = (10, 12, 5) ∨
     (r1, r2, r3) = (5, 10, 12) ∨ (r1, r2, r3) = (10, 5, 12)) ∨
    ((r1, r2, r3) = (12, 9, 6) ∨ (r1, r2, r3) = (12, 6, 9) ∨
     (r1, r2, r3) = (9, 12, 6) ∨ (r1, r2, r3) = (6, 12, 9) ∨
     (r1, r2, r3) = (9, 6, 12) ∨ (r1, r2, r3) = (6, 9, 12)) := by
  have hmem : ∀ r : Fin 16, rowWeight r = 2 → rowCompat 3 r = true →
      r = 12 ∨ r = 5 ∨ r = 10 ∨ r = 9 ∨ r = 6 := by
    decide
  have h1 := hmem r1 hw1 hvalid.1
  have h2 := hmem r2 hw2 hvalid.2.1
  have h3 := hmem r3 hw3 hvalid.2.2.1
  have hcheck : ∀ a b c : Fin 16,
      (a = 12 ∨ a = 5 ∨ a = 10 ∨ a = 9 ∨ a = 6) →
      (b = 12 ∨ b = 5 ∨ b = 10 ∨ b = 9 ∨ b = 6) →
      (c = 12 ∨ c = 5 ∨ c = 10 ∨ c = 9 ∨ c = 6) →
      (∀ j : Fin 4, (rowBit 3 j).1 + (rowBit a j).1 + (rowBit b j).1 + (rowBit c j).1 = 2) →
      ((a, b, c) = (12, 5, 10) ∨ (a, b, c) = (12, 10, 5) ∨
       (a, b, c) = (5, 12, 10) ∨ (a, b, c) = (10, 12, 5) ∨
       (a, b, c) = (5, 10, 12) ∨ (a, b, c) = (10, 5, 12)) ∨
      ((a, b, c) = (12, 9, 6) ∨ (a, b, c) = (12, 6, 9) ∨
       (a, b, c) = (9, 12, 6) ∨ (a, b, c) = (6, 12, 9) ∨
       (a, b, c) = (9, 6, 12) ∨ (a, b, c) = (6, 9, 12)) := by
    intro a b c ha hb hc' hsum
    have h4 :
        (rowBit 3 0).1 + (rowBit a 0).1 + (rowBit b 0).1 + (rowBit c 0).1 = 2 ∧
        (rowBit 3 1).1 + (rowBit a 1).1 + (rowBit b 1).1 + (rowBit c 1).1 = 2 ∧
        (rowBit 3 2).1 + (rowBit a 2).1 + (rowBit b 2).1 + (rowBit c 2).1 = 2 ∧
        (rowBit 3 3).1 + (rowBit a 3).1 + (rowBit b 3).1 + (rowBit c 3).1 = 2 :=
      ⟨hsum 0, hsum 1, hsum 2, hsum 3⟩
    revert a b c ha hb hc' h4
    decide
  exact hcheck r1 r2 r3 h1 h2 h3 hc

private lemma case2_from_balanced {χ : GridColoring 4 4 2} (hχ : IsRectFreeColoring χ)
    (hrows : ∀ i : Fin 4, rowWeight (encodeRow (fun j ↦ χ (i, j))) = 2)
    (hcols : ∀ j : Fin 4, rowWeight (encodeRow (fun i ↦ χ (i, j))) = 2) :
    GridIso χ grid442Rep3 := by
  obtain ⟨γ, hγ⟩ := normalize_weight_two (encodeRow (fun j ↦ χ (0, j))) (hrows 0)
  set χ₁ := colPerm γ χ
  have hiso₁ : GridIso χ χ₁ := gridIso_colPerm_tuple γ
  have hrf₁ : IsRectFreeColoring χ₁ := hiso₁.isRectFree hχ
  set t := grid442ToTuple χ₁
  have ht_eq : tupleToGrid442 t = χ₁ := tupleToGrid442_grid442ToTuple χ₁
  have hvalid : isValidTuple t :=
    (isRectFreeColoring_tupleToGrid442_iff t).mp (ht_eq.symm ▸ hrf₁)
  have hr0 : t.1 = 3 := by
    have h1 : t.1 = encodeRow (fun j ↦ χ₁ (0, j)) := rfl
    have h2 : (fun j ↦ χ₁ (0, j)) =
        (fun j ↦ rowBit (encodeRow (fun j' ↦ χ (0, j'))) (γ j)) := by
      funext j; simp [χ₁, colPerm_apply, rowBit_encodeRow]
    rw [h1, h2, hγ]
  have hrw : ∀ i : Fin 4, rowWeight (encodeRow (fun j ↦ χ₁ (i, j))) = 2 := by
    intro i
    have hcard : ∀ f : Fin 4 → Fin 2,
        rowWeight (encodeRow f) = (Finset.univ.filter fun j : Fin 4 ↦ f j = 1).card := by
      intro f
      simp only [rowWeight, rowBit_encodeRow]
      have hsum : (Finset.univ.filter fun j : Fin 4 ↦ f j = 1).card =
          ∑ j : Fin 4, (f j).1 := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (f j).1 = 0 ∨ (f j).1 = 1 := by have := (f j).isLt; omega
        rcases hj with h0 | h1
        · have hfz : f j = 0 := Fin.ext h0
          simp [hfz]
        · have hfo : f j = 1 := Fin.ext h1
          simp [hfo]
      rw [hsum, Fin.sum_univ_four]
    rw [hcard]
    have hbij : (Finset.univ.filter fun j : Fin 4 ↦ χ₁ (i, j) = 1).card =
        (Finset.univ.filter fun j : Fin 4 ↦ χ (i, j) = 1).card := by
      refine Finset.card_bij (fun j _ ↦ γ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ₁, colPerm_apply] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h; exact γ.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hinv : γ (γ⁻¹ j) = j := by simp
        refine ⟨γ⁻¹ j, ?_, hinv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ₁, colPerm_apply]
        rw [hinv]
        exact hj
    rw [hbij, ← hcard]; exact hrows i
  have hcw : ∀ j : Fin 4, (rowBit t.1 j).1 + (rowBit t.2.1 j).1 +
      (rowBit t.2.2.1 j).1 + (rowBit t.2.2.2 j).1 = 2 := by
    intro j
    have h0 := hcols (γ j)
    simp only [rowWeight, rowBit_encodeRow] at h0
    simpa [t, grid442ToTuple, χ₁, colPerm_apply, rowBit_encodeRow] using h0
  have hw1 : rowWeight t.2.1 = 2 := by simpa [t, grid442ToTuple] using hrw 1
  have hw2 : rowWeight t.2.2.1 = 2 := by simpa [t, grid442ToTuple] using hrw 2
  have hw3 : rowWeight t.2.2.2 = 2 := by simpa [t, grid442ToTuple] using hrw 3
  rcases t with ⟨r0, r1, r2, r3⟩
  dsimp only at hr0 hcw hw1 hw2 hw3
  subst hr0
  have htriples := case2_triples r1 r2 r3 hw1 hw2 hw3 hvalid hcw
  have finish1 : ∀ (l linv : List (Fin 4))
      (hl : ∀ i : Fin 4, linv.getD (l.getD i.1 0).1 0 = i)
      (hr : ∀ i : Fin 4, l.getD (linv.getD i.1 0).1 0 = i),
      rowPerm (perm4OfList l linv hl hr) (tupleToGrid442 (3, r1, r2, r3)) =
        tupleToGrid442 (3, 12, 5, 10) → GridIso χ grid442Rep3 := by
    intro l linv hl hr heq
    exact gridIso_trans hiso₁ (gridIso_trans (ht_eq ▸ heq ▸
      gridIso_rowPerm_tuple (perm4OfList l linv hl hr)) case2_base_iso1)
  have finish2 : ∀ (l linv : List (Fin 4))
      (hl : ∀ i : Fin 4, linv.getD (l.getD i.1 0).1 0 = i)
      (hr : ∀ i : Fin 4, l.getD (linv.getD i.1 0).1 0 = i),
      rowPerm (perm4OfList l linv hl hr) (tupleToGrid442 (3, r1, r2, r3)) =
        tupleToGrid442 (3, 12, 9, 6) → GridIso χ grid442Rep3 := by
    intro l linv hl hr heq
    exact gridIso_trans hiso₁ (gridIso_trans (ht_eq ▸ heq ▸
      gridIso_rowPerm_tuple (perm4OfList l linv hl hr)) case2_base_iso2)
  rcases htriples with (h | h | h | h | h | h) | (h | h | h | h | h | h) <;>
    rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
    rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
  · exact finish1 [0, 1, 2, 3] [0, 1, 2, 3] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish1 [0, 1, 3, 2] [0, 1, 3, 2] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish1 [0, 2, 1, 3] [0, 2, 1, 3] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish1 [0, 2, 3, 1] [0, 3, 1, 2] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish1 [0, 3, 1, 2] [0, 2, 3, 1] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish1 [0, 3, 2, 1] [0, 3, 2, 1] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish2 [0, 1, 2, 3] [0, 1, 2, 3] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish2 [0, 1, 3, 2] [0, 1, 3, 2] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish2 [0, 2, 1, 3] [0, 2, 1, 3] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish2 [0, 2, 3, 1] [0, 3, 1, 2] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish2 [0, 3, 1, 2] [0, 2, 3, 1] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  · exact finish2 [0, 3, 2, 1] [0, 3, 2, 1] (by decide) (by decide)
      (rowPerm_tuple4 3 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl)

/-- Exact classification of $Grid(4, 4, 2)$: every rectangle-free 2-coloring of $G_{4, 4}$ is
isomorphic to `grid442Rep1`, `grid442Rep2`, or `grid442Rep3`. -/
theorem grid442_classification (χ : GridColoring 4 4 2) (hχ : IsRectFreeColoring χ) :
    GridIso χ grid442Rep1 ∨ GridIso χ grid442Rep2 ∨ GridIso χ grid442Rep3 := by
  by_cases hrows : ∀ i : Fin 4, rowWeight (encodeRow (fun j ↦ χ (i, j))) = 2
  · by_cases hcols : ∀ j : Fin 4, rowWeight (encodeRow (fun i ↦ χ (i, j))) = 2
    · exact Or.inr (Or.inr (case2_from_balanced hχ hrows hcols))
    · push Not at hcols
      obtain ⟨j₀, hj₀⟩ := hcols
      have htr : IsRectFreeColoring (transposeColoring χ) :=
        isRectFreeColoring_transposeColoring hχ
      have hj₀' : rowWeight (encodeRow (fun j ↦ transposeColoring χ (j₀, j))) ≠ 2 := by
        simpa [transposeColoring_apply] using hj₀
      rcases case1_of_row_weight_ne_two htr j₀ hj₀' with h | h
      · exact Or.inl (gridIso_trans gridIso_transpose_tuple h)
      · exact Or.inr (Or.inl (gridIso_trans gridIso_transpose_tuple h))
  · push Not at hrows
    obtain ⟨i₀, hi₀⟩ := hrows
    rcases case1_of_row_weight_ne_two hχ i₀ hi₀ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-! ### 3. $Grid(10, 10, 3)$ representative and size-4 shift coloring -/

/-- Canonical representative of $Grid(10, 10, 3)$ (`figure:shift_iso`, left). -/
@[expose] def grid1010Rep : GridColoring 10 10 3 := fun p ↦
  let rows : List (List (Fin 3)) :=
    [ [1, 0, 0, 1, 2, 0, 2, 2, 1, 0],
      [2, 1, 1, 2, 2, 0, 0, 0, 2, 1],
      [0, 2, 1, 1, 2, 2, 0, 1, 0, 0],
      [0, 0, 1, 2, 0, 1, 2, 0, 1, 2],
      [2, 2, 0, 1, 1, 1, 2, 0, 0, 1],
      [1, 2, 2, 2, 0, 0, 1, 2, 0, 1],
      [0, 1, 2, 0, 2, 0, 1, 1, 1, 2],
      [1, 1, 2, 0, 1, 2, 2, 0, 2, 0],
      [2, 0, 1, 0, 1, 2, 1, 2, 0, 2],
      [1, 2, 0, 0, 0, 1, 0, 1, 2, 2] ]
  (rows.getD p.1.1 []).getD p.2.1 0

/-- Isomorphic coloring of $Grid(10, 10, 3)$ exhibiting size-4 right-shift subgrids
(`figure:shift_iso`, right). -/
@[expose] def grid1010Shift : GridColoring 10 10 3 := fun p ↦
  let rows : List (List (Fin 3)) :=
    [ [1, 2, 0, 1, 2, 2, 0, 0, 0, 1],
      [1, 1, 2, 0, 0, 2, 2, 0, 1, 0],
      [0, 1, 1, 2, 0, 0, 2, 2, 0, 1],
      [2, 0, 1, 1, 2, 0, 0, 2, 1, 0],
      [2, 2, 0, 0, 1, 0, 2, 1, 2, 1],
      [0, 2, 2, 0, 1, 1, 0, 2, 1, 2],
      [0, 0, 2, 2, 2, 1, 1, 0, 2, 1],
      [2, 0, 0, 2, 0, 2, 1, 1, 1, 2],
      [0, 1, 0, 1, 1, 2, 1, 2, 2, 0],
      [1, 0, 1, 0, 2, 1, 2, 1, 0, 2] ]
  (rows.getD p.1.1 []).getD p.2.1 0

/-- `grid1010Rep` is a rectangle-free 3-coloring of $G_{10, 10}$. -/
theorem isRectFreeColoring_grid1010Rep : IsRectFreeColoring grid1010Rep :=
  isRectFreeColoring_of_rowColorPairs grid1010Rep (by decide)

/-- `grid1010Shift` is a rectangle-free 3-coloring of $G_{10, 10}$. -/
theorem isRectFreeColoring_grid1010Shift : IsRectFreeColoring grid1010Shift :=
  isRectFreeColoring_of_rowColorPairs grid1010Shift (by decide)

/-- $G_{10, 10}$ is 3-colorable without monochromatic rectangles. -/
theorem isGridColorable_10_10_3 : IsGridColorable 10 10 3 :=
  (isGridColorable_iff 10 10 3).mpr ⟨grid1010Rep, isRectFreeColoring_grid1010Rep⟩

private def rp78Perm : Equiv.Perm (Fin 10) where
  toFun i := ([0, 2, 9, 3, 5, 8, 7, 1, 6, 4] : List (Fin 10)).getD i.1 0
  invFun i := ([0, 7, 1, 3, 9, 4, 8, 6, 5, 2] : List (Fin 10)).getD i.1 0
  left_inv := by decide
  right_inv := by decide

private def cp78Perm : Equiv.Perm (Fin 10) where
  toFun j := ([3, 7, 5, 8, 6, 4, 1, 9, 2, 0] : List (Fin 10)).getD j.1 0
  invFun j := ([9, 6, 8, 0, 5, 2, 4, 1, 3, 7] : List (Fin 10)).getD j.1 0
  left_inv := by decide
  right_inv := by decide

/-- `grid1010Rep` and `grid1010Shift` are isomorphic via explicit row and column permutations. -/
theorem gridIso_grid1010 : GridIso grid1010Rep grid1010Shift :=
  gridIso_of_rowCol_apply rp78Perm cp78Perm (by decide)

/-- Every complete $4 \times 4$ subgrid of `grid1010Shift` has the right-shift pattern. -/
theorem hasGridRightShift_grid1010Shift : HasGridRightShift 4 grid1010Shift := by
  rw [hasGridRightShift_iff]
  intro br bc
  rw [hasSubgridRightShiftAt_iff]
  intro hr hc r c
  have hbr : br = 0 ∨ br = 1 := by omega
  have hbc : bc = 0 ∨ bc = 1 := by omega
  rcases hbr with rfl | rfl <;> rcases hbc with rfl | rfl <;>
    revert hr hc r c <;> decide

/-- There exists a rectangle-free 3-coloring of $G_{10, 10}$ with size-4 left-shift subgrids
(matching the `sat` entry for subgrid size 4 in `table:10_10_3`). -/
theorem exists_grid1010_leftShift :
    ∃ χ : GridColoring 10 10 3, IsRectFreeColoring χ ∧ HasGridLeftShift 4 χ := by
  refine ⟨rowPerm (blockRowNegPerm 10 4)⁻¹ grid1010Shift,
    isRectFreeColoring_rowPerm _ isRectFreeColoring_grid1010Shift, ?_⟩
  rw [hasGridLeftShift_iff_rowPerm_rightShift]
  have hcancel : rowPerm (blockRowNegPerm 10 4)
      (rowPerm (blockRowNegPerm 10 4)⁻¹ grid1010Shift) = grid1010Shift := by
    funext ⟨i, j⟩
    simp
  rw [hcancel]
  exact hasGridRightShift_grid1010Shift

/-- There exists a rectangle-free 3-coloring of $G_{10, 10}$ with size-4 left-or-right-shift
subgrids (matching the `sat` entry for subgrid size 4 in `table:10_10_3`). -/
theorem exists_grid1010_bothShift :
    ∃ χ : GridColoring 10 10 3, IsRectFreeColoring χ ∧ HasGridBothShift 4 χ := by
  refine ⟨grid1010Shift, isRectFreeColoring_grid1010Shift, ?_⟩
  rw [hasGridBothShift_iff]
  intro br bc
  exact Or.inr ((hasGridRightShift_iff 4 grid1010Shift).mp hasGridRightShift_grid1010Shift br bc)

end

end Papers.arxiv_2012_12582
