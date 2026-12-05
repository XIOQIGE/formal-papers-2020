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

public import Papers.arxiv_2012_12582.Defs
public import Papers.arxiv_2012_12582.GridSymmetries

import Mathlib.Data.Finset.Card

/-!
# Rectangle-Free 4-Colorings of the 18x18 Grid and Shift-Pattern Non-Isomorphism

Explicit 4-colorings of $G_{18, 18}$ from `arXiv:2012.12582v1` (*Avoiding Monochromatic
Rectangles Using Shift Patterns* by Zhenjun Liu, Leroy Chew, and Marijn Heule), together with
machine-checked proofs of rectangle-freeness, rotational symmetry, subgrid/midgrid shift
properties, isomorphism between Steinbach's coloring and its 3-subgrid shift form, and
non-isomorphism with the new 3-subgrid / 9-midgrid shift solution.

## Main declarations

- `steinbachGrid18`, `rot90Perm`, `steinbachGrid18_rot90`, `isRectFreeColoring_steinbachGrid18`
- `steinbachShiftGrid18`, `rp12Perm`, `cp12Perm`, `gridIso_steinbachGrid18_shift`,
  `isRectFreeColoring_steinbachShiftGrid18`, `hasGridBothShift_steinbachShiftGrid18`
- `midgridShiftGrid18`, `isRectFreeColoring_midgridShiftGrid18`,
  `hasGridLeftShift_midgridShiftGrid18`, `hasGridMidgridLeftShift_midgridShiftGrid18`
- `GridIso.minRowColAgree`, `not_gridIso_steinbachGrid18_midgridShiftGrid18`

## Source correspondence

- `figure: steinbach_sol` (`main.tex:73-749`): Steinbach et al.'s 4-coloring of $G_{18, 18}$ with
  90-degree rotational color symmetry and its isomorphic 3-subgrid both-shift form
  (`main.tex:1254`).
- `figure:18_18_4_3` (`main.tex:1375-1714`): 4-coloring of $G_{18, 18}$ with 3-subgrid left shifts
  and 9-midgrid left shifts, proven non-isomorphic to Steinbach's coloring (`main.tex:1377`).

## Formalization Notes

None in this module; all verified under standard Lean axioms.
-/

namespace Papers.arxiv_2012_12582

public section

/-! ### 1. Steinbach et al.'s 4-coloring of $G_{18, 18}$ and 90-degree symmetry -/

private def steinbachGrid18Table : Vector (Vector (Fin 4) 18) 18 :=
  #v[
    #v[0, 1, 1, 0, 3, 3, 3, 0, 2, 0, 0, 2, 3, 2, 1, 2, 3, 1],
    #v[2, 0, 3, 3, 3, 2, 2, 1, 3, 0, 1, 1, 0, 0, 1, 2, 1, 2],
    #v[1, 1, 2, 2, 0, 0, 3, 1, 3, 1, 0, 3, 0, 2, 3, 3, 0, 2],
    #v[0, 0, 2, 1, 3, 2, 0, 1, 0, 3, 3, 2, 1, 3, 2, 3, 0, 1],
    #v[1, 3, 1, 2, 2, 3, 2, 2, 3, 0, 1, 2, 1, 3, 0, 1, 0, 0],
    #v[2, 3, 3, 0, 0, 1, 1, 1, 0, 3, 2, 2, 2, 0, 3, 1, 3, 0],
    #v[1, 0, 2, 1, 1, 1, 2, 3, 2, 2, 0, 3, 2, 3, 1, 0, 3, 0],
    #v[3, 0, 3, 2, 0, 1, 3, 0, 1, 1, 1, 0, 2, 3, 2, 2, 2, 1],
    #v[3, 3, 0, 2, 3, 2, 1, 0, 1, 2, 2, 3, 1, 0, 1, 0, 0, 3],
    #v[1, 2, 2, 3, 2, 3, 1, 0, 0, 3, 2, 3, 0, 1, 0, 2, 1, 1],
    #v[3, 0, 0, 0, 1, 0, 2, 3, 3, 3, 2, 1, 3, 2, 0, 1, 2, 1],
    #v[2, 1, 2, 3, 1, 0, 1, 2, 0, 0, 1, 0, 3, 3, 3, 0, 2, 3],
    #v[2, 1, 3, 1, 2, 0, 0, 0, 1, 2, 3, 3, 3, 2, 2, 1, 1, 0],
    #v[2, 2, 3, 2, 1, 3, 0, 3, 2, 1, 0, 0, 1, 0, 0, 3, 1, 3],
    #v[3, 2, 1, 0, 1, 3, 0, 1, 1, 2, 3, 2, 0, 1, 3, 0, 2, 2],
    #v[0, 2, 1, 1, 0, 2, 1, 2, 3, 1, 3, 1, 2, 2, 0, 0, 3, 3],
    #v[0, 3, 0, 3, 2, 2, 3, 3, 2, 1, 3, 0, 0, 1, 1, 1, 2, 0],
    #v[3, 1, 0, 3, 0, 1, 0, 2, 2, 0, 2, 1, 1, 1, 2, 3, 3, 2]
  ]

/-- Steinbach et al.'s rectangle-free 4-coloring of $G_{18, 18}$ (`figure: steinbach_sol`, left),
with color encoding `0 = white, 1 = red, 2 = cyan, 3 = gold`. -/
def steinbachGrid18 : GridColoring 18 18 4 :=
  fun p ↦ (steinbachGrid18Table[p.1.1])[p.2.1]

/-- Cyclic 4-color permutation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` realizing 90-degree clockwise rotation of
colors on `steinbachGrid18`. -/
def rot90Perm : Equiv.Perm (Fin 4) where
  toFun c := c + 1
  invFun c := c - 1
  left_inv c := by fin_cases c <;> decide
  right_inv c := by fin_cases c <;> decide

/-- Explicit evaluation of `rot90Perm`. -/
@[simp, grind =]
theorem rot90Perm_apply (c : Fin 4) : rot90Perm c = c + 1 := by
  rfl

/-- Rotating `steinbachGrid18` clockwise by 90 degrees around the center shifts every color
cyclically by `rot90Perm` (`main.tex:749`). -/
theorem steinbachGrid18_rot90 (i j : Fin 18) :
    steinbachGrid18 (j, ⟨17 - i.1, by omega⟩) = rot90Perm (steinbachGrid18 (i, j)) := by
  revert i j
  decide

private def colorZeroPairs {m n k : ℕ} [NeZero k] (χ : GridColoring m n k) (j₁ : Fin n) :
    List (Fin n) :=
  (List.finRange m).flatMap fun i ↦
    if χ (i, j₁) == 0 then
      (List.finRange n).filter fun j₂ ↦ decide (j₁ < j₂) && (χ (i, j₂) == 0)
    else []

private lemma le_sum_map_of_mem {α : Type*} (f : α → ℕ) {x : α} :
    ∀ {l : List α}, x ∈ l → f x ≤ (l.map f).sum
  | [], h => by simp at h
  | _ :: ys, h => by
    simp only [List.mem_cons] at h
    rw [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (le_sum_map_of_mem f h).trans (Nat.le_add_left _ _)

private lemma two_le_sum_map_of_nodup {α : Type*} (f : α → ℕ)
    {a c : α} (hac : a ≠ c) (ha1 : 1 ≤ f a) (hc1 : 1 ≤ f c) :
    ∀ {l : List α}, l.Nodup → a ∈ l → c ∈ l → 2 ≤ (l.map f).sum := by
  intro l hnd ha hc
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at ha hc
    rw [List.map_cons, List.sum_cons]
    rcases ha with rfl | ha <;> rcases hc with rfl | hc
    · exact absurd rfl hac
    · have := hc1.trans (le_sum_map_of_mem f hc)
      omega
    · have := ha1.trans (le_sum_map_of_mem f ha)
      omega
    · have := ih hnd.2 ha hc
      omega

private theorem no_zero_rect_of_nodup_colorZeroPairs {m n k : ℕ} [NeZero k]
    (χ : GridColoring m n k) (hnd : ∀ j₁ : Fin n, (colorZeroPairs χ j₁).Nodup)
    {a r : Fin m} {b d : Fin n} (har : a ≠ r) (hbd : b ≠ d)
    (hab : χ (a, b) = 0) (had : χ (a, d) = 0)
    (hrb : χ (r, b) = 0) (hrd : χ (r, d) = 0) : False := by
  suffices hordered : ∀ {j₁ j₂ : Fin n}, j₁ < j₂ →
      χ (a, j₁) = 0 → χ (a, j₂) = 0 → χ (r, j₁) = 0 → χ (r, j₂) = 0 → False by
    rcases lt_or_gt_of_ne hbd with hlt | hlt
    · exact hordered hlt hab had hrb hrd
    · exact hordered hlt had hab hrd hrb
  intro j₁ j₂ hj₁₂ ha1 ha2 hr1 hr2
  have hcnt : (colorZeroPairs χ j₁).count j₂ ≤ 1 :=
    (List.nodup_iff_count_le_one.mp (hnd j₁)) j₂
  rw [colorZeroPairs, List.count_flatMap] at hcnt
  let f : Fin m → ℕ := List.count j₂ ∘ fun i ↦
    if χ (i, j₁) == 0 then
      (List.finRange n).filter fun x ↦ decide (j₁ < x) && (χ (i, x) == 0)
    else []
  change ((List.finRange m).map f).sum ≤ 1 at hcnt
  have hf_pos : ∀ i : Fin m, χ (i, j₁) = 0 → χ (i, j₂) = 0 → 1 ≤ f i := by
    intro i hi1 hi2
    dsimp [f]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (beq_iff_eq.mpr hi1) hn)]
    exact Nat.succ_le_of_lt
      (List.count_pos_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange j₂, by simp [hj₁₂, hi2]⟩))
  have h2 := two_le_sum_map_of_nodup f har (hf_pos a ha1 ha2) (hf_pos r hr1 hr2)
    (List.nodup_finRange m) (List.mem_finRange a) (List.mem_finRange r)
  omega

private theorem steinbachGrid18_nodup_colorZeroPairs :
    ∀ j₁ : Fin 18, (colorZeroPairs steinbachGrid18 j₁).Nodup := by
  decide

/-- Steinbach et al.'s 4-coloring of $G_{18, 18}$ is rectangle-free (`figure: steinbach_sol`). -/
theorem isRectFreeColoring_steinbachGrid18 : IsRectFreeColoring steinbachGrid18 := by
  have hrot1 : ∀ i j : Fin 18,
      steinbachGrid18 (j, ⟨17 - i.1, by omega⟩) = steinbachGrid18 (i, j) + 1 := fun i j ↦ by
    simpa [rot90Perm_apply] using steinbachGrid18_rot90 i j
  have hrot2 : ∀ i j : Fin 18,
      steinbachGrid18 (⟨17 - i.1, by omega⟩, ⟨17 - j.1, by omega⟩) =
        steinbachGrid18 (i, j) + 2 := fun i j ↦ by
    calc
      steinbachGrid18 (⟨17 - i.1, by omega⟩, ⟨17 - j.1, by omega⟩)
          = steinbachGrid18 (j, ⟨17 - i.1, by omega⟩) + 1 := by
        simpa using hrot1 j ⟨17 - i.1, by omega⟩
      _ = (steinbachGrid18 (i, j) + 1) + 1 := by rw [hrot1 i j]
      _ = steinbachGrid18 (i, j) + 2 := by rw [add_assoc]; rfl
  have hrot3 : ∀ i j : Fin 18,
      steinbachGrid18 (⟨17 - j.1, by omega⟩, i) = steinbachGrid18 (i, j) + 3 := fun i j ↦ by
    have hi : (⟨17 - (⟨17 - i.1, by omega⟩ : Fin 18).1, by omega⟩ : Fin 18) = i := by
      ext; dsimp; omega
    calc
      steinbachGrid18 (⟨17 - j.1, by omega⟩, i)
          = steinbachGrid18 (⟨17 - i.1, by omega⟩, ⟨17 - j.1, by omega⟩) + 1 := by
        simpa [hi] using hrot1 ⟨17 - i.1, by omega⟩ ⟨17 - j.1, by omega⟩
      _ = (steinbachGrid18 (i, j) + 2) + 1 := by rw [hrot2 i j]
      _ = steinbachGrid18 (i, j) + 3 := by rw [add_assoc]; rfl
  have h0rect : ∀ {a c b d : Fin 18}, a ≠ c → b ≠ d →
      steinbachGrid18 (a, b) = 0 → steinbachGrid18 (a, d) = 0 →
      steinbachGrid18 (c, b) = 0 → steinbachGrid18 (c, d) = 0 → False :=
    fun hac hbd ↦
      no_zero_rect_of_nodup_colorZeroPairs steinbachGrid18
        steinbachGrid18_nodup_colorZeroPairs hac hbd
  rw [isRectFreeColoring_iff]
  intro a c b d hac hbd habd hacb hacd
  have hne : ∀ (r₁ r₂ c₁ c₂ : Fin 18), r₁ ≠ r₂ → c₁ ≠ c₂ →
      (⟨17 - r₁.1, by omega⟩ : Fin 18) ≠ ⟨17 - r₂.1, by omega⟩ ∧
      (⟨17 - c₁.1, by omega⟩ : Fin 18) ≠ ⟨17 - c₂.1, by omega⟩ := by
    intro r₁ r₂ c₁ c₂ hr hc
    constructor <;> intro h <;> have h' := congrArg Fin.val h <;> dsimp at h'
    · exact hr (Fin.ext (by omega))
    · exact hc (Fin.ext (by omega))
  have hc : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases hc (steinbachGrid18 (a, b)) with hval | hval | hval | hval
  · exact h0rect hac hbd hval (habd.symm.trans hval) (hacb.symm.trans hval) (hacd.symm.trans hval)
  · have ⟨hac', hbd'⟩ := hne a c b d hac hbd
    have h0' : steinbachGrid18 (⟨17 - b.1, by omega⟩, a) = 0 := by
      rw [hrot3 a b, hval]; decide
    have h1' : steinbachGrid18 (⟨17 - d.1, by omega⟩, a) = 0 := by
      rw [hrot3 a d, ← habd, hval]; decide
    have h2' : steinbachGrid18 (⟨17 - b.1, by omega⟩, c) = 0 := by
      rw [hrot3 c b, ← hacb, hval]; decide
    have h3' : steinbachGrid18 (⟨17 - d.1, by omega⟩, c) = 0 := by
      rw [hrot3 c d, ← hacd, hval]; decide
    exact h0rect hbd' hac h0' h2' h1' h3'
  · have ⟨hac', hbd'⟩ := hne a c b d hac hbd
    have h0' : steinbachGrid18 (⟨17 - a.1, by omega⟩, ⟨17 - b.1, by omega⟩) = 0 := by
      rw [hrot2 a b, hval]; decide
    have h1' : steinbachGrid18 (⟨17 - a.1, by omega⟩, ⟨17 - d.1, by omega⟩) = 0 := by
      rw [hrot2 a d, ← habd, hval]; decide
    have h2' : steinbachGrid18 (⟨17 - c.1, by omega⟩, ⟨17 - b.1, by omega⟩) = 0 := by
      rw [hrot2 c b, ← hacb, hval]; decide
    have h3' : steinbachGrid18 (⟨17 - c.1, by omega⟩, ⟨17 - d.1, by omega⟩) = 0 := by
      rw [hrot2 c d, ← hacd, hval]; decide
    exact h0rect hac' hbd' h0' h1' h2' h3'
  · have ⟨hac', hbd'⟩ := hne a c b d hac hbd
    have h0' : steinbachGrid18 (b, ⟨17 - a.1, by omega⟩) = 0 := by
      rw [hrot1 a b, hval]; decide
    have h1' : steinbachGrid18 (d, ⟨17 - a.1, by omega⟩) = 0 := by
      rw [hrot1 a d, ← habd, hval]; decide
    have h2' : steinbachGrid18 (b, ⟨17 - c.1, by omega⟩) = 0 := by
      rw [hrot1 c b, ← hacb, hval]; decide
    have h3' : steinbachGrid18 (d, ⟨17 - c.1, by omega⟩) = 0 := by
      rw [hrot1 c d, ← hacd, hval]; decide
    exact h0rect hbd hac' h0' h2' h1' h3'

/-! ### 2. Isomorphic 3-subgrid both-shift form of Steinbach's coloring -/

private def steinbachShiftGrid18Table : Vector (Vector (Fin 4) 18) 18 :=
  #v[
    #v[0, 2, 2, 1, 3, 3, 1, 3, 1, 0, 2, 1, 3, 0, 2, 1, 2, 0],
    #v[2, 0, 2, 3, 1, 3, 1, 1, 3, 1, 0, 2, 0, 2, 3, 2, 0, 1],
    #v[2, 2, 0, 3, 3, 1, 3, 1, 1, 2, 1, 0, 2, 3, 0, 0, 1, 2],
    #v[3, 1, 1, 0, 2, 2, 3, 3, 1, 1, 2, 0, 2, 0, 1, 2, 0, 3],
    #v[1, 3, 1, 2, 0, 2, 3, 1, 3, 2, 0, 1, 1, 2, 0, 3, 2, 0],
    #v[1, 1, 3, 2, 2, 0, 1, 3, 3, 0, 1, 2, 0, 1, 2, 0, 3, 2],
    #v[3, 3, 1, 1, 1, 3, 0, 2, 2, 2, 3, 0, 0, 1, 2, 2, 1, 0],
    #v[1, 3, 3, 1, 3, 1, 2, 0, 2, 3, 0, 2, 2, 0, 1, 0, 2, 1],
    #v[3, 1, 3, 3, 1, 1, 2, 2, 0, 0, 2, 3, 1, 2, 0, 1, 0, 2],
    #v[0, 3, 2, 3, 2, 0, 2, 1, 0, 2, 0, 0, 3, 1, 1, 1, 3, 3],
    #v[2, 0, 3, 2, 0, 3, 1, 0, 2, 0, 2, 0, 1, 3, 1, 3, 1, 3],
    #v[3, 2, 0, 0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 1, 3, 3, 3, 1],
    #v[1, 0, 2, 2, 3, 0, 0, 2, 3, 1, 3, 3, 2, 0, 0, 1, 1, 3],
    #v[0, 2, 1, 0, 2, 3, 3, 0, 2, 3, 1, 3, 0, 2, 0, 1, 3, 1],
    #v[2, 1, 0, 3, 0, 2, 2, 3, 0, 3, 3, 1, 0, 0, 2, 3, 1, 1],
    #v[3, 2, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 3, 3, 1, 2, 0, 0],
    #v[2, 0, 3, 0, 2, 1, 3, 2, 0, 1, 3, 1, 3, 1, 3, 0, 2, 0],
    #v[0, 3, 2, 1, 0, 2, 0, 3, 2, 1, 1, 3, 1, 3, 3, 0, 0, 2]
  ]

/-- The isomorphic 3-subgrid shift form of Steinbach et al.'s coloring (`figure: steinbach_sol`,
right; `main.tex:1254`). -/
def steinbachShiftGrid18 : GridColoring 18 18 4 :=
  fun p ↦ (steinbachShiftGrid18Table[p.1.1])[p.2.1]

private def rp12Table : Vector (Fin 18) 18 :=
  #v[4, 7, 14, 15, 12, 1, 6, 9, 17, 8, 11, 0, 13, 3, 10, 5, 16, 2]

private def rp12InvTable : Vector (Fin 18) 18 :=
  #v[11, 5, 17, 13, 0, 15, 6, 1, 9, 7, 14, 10, 4, 12, 2, 3, 16, 8]

private def cp12Table : Vector (Fin 18) 18 :=
  #v[16, 11, 3, 0, 5, 13, 10, 8, 2, 9, 7, 15, 1, 14, 6, 12, 4, 17]

private def cp12InvTable : Vector (Fin 18) 18 :=
  #v[3, 12, 8, 2, 16, 4, 14, 10, 7, 9, 6, 1, 15, 5, 13, 11, 0, 17]

/-- Row permutation witnessing `GridIso steinbachGrid18 steinbachShiftGrid18`. -/
def rp12Perm : Equiv.Perm (Fin 18) where
  toFun i := rp12Table[i.1]
  invFun i := rp12InvTable[i.1]
  left_inv := by decide
  right_inv := by decide

/-- Column permutation witnessing `GridIso steinbachGrid18 steinbachShiftGrid18`. -/
def cp12Perm : Equiv.Perm (Fin 18) where
  toFun j := cp12Table[j.1]
  invFun j := cp12InvTable[j.1]
  left_inv := by decide
  right_inv := by decide

/-- Steinbach et al.'s coloring is isomorphic to `steinbachShiftGrid18` via row permutation
`rp12Perm` and column permutation `cp12Perm` (`figure: steinbach_sol`, `main.tex:1254`). -/
theorem gridIso_steinbachGrid18_shift : GridIso steinbachGrid18 steinbachShiftGrid18 := by
  refine gridIso_of_perms 1 rp12Perm cp12Perm false ?_
  funext ⟨i, j⟩
  simp only [Bool.false_eq_true, ↓reduceIte, rowPerm_apply, colPerm_apply, colorPerm_apply,
    Equiv.Perm.coe_one, id_eq]
  revert i j
  decide

/-- `steinbachShiftGrid18` is a rectangle-free 4-coloring of $G_{18, 18}$. -/
theorem isRectFreeColoring_steinbachShiftGrid18 : IsRectFreeColoring steinbachShiftGrid18 :=
  gridIso_steinbachGrid18_shift.isRectFree isRectFreeColoring_steinbachGrid18

private theorem hasGridBothShift_three_of_fin6 {k : ℕ} (χ : GridColoring 18 18 k)
    (h : ∀ br bc : Fin 6,
      (∀ r c : Fin 3,
        χ (⟨br.1 * 3 + r.1, by omega⟩, ⟨bc.1 * 3 + c.1, by omega⟩) =
        χ (⟨br.1 * 3, by omega⟩, ⟨bc.1 * 3 + (c + r).1, by omega⟩)) ∨
      (∀ r c : Fin 3,
        χ (⟨br.1 * 3 + r.1, by omega⟩, ⟨bc.1 * 3 + c.1, by omega⟩) =
        χ (⟨br.1 * 3, by omega⟩, ⟨bc.1 * 3 + (c - r).1, by omega⟩))) :
    HasGridBothShift 3 χ := by
  rw [hasGridBothShift_iff]
  intro br bc
  by_cases hbr : br < 6
  · by_cases hbc : bc < 6
    · rcases h ⟨br, hbr⟩ ⟨bc, hbc⟩ with hL | hR
      · left
        rw [hasSubgridLeftShiftAt_iff]
        intro _ _ r c
        exact hL r c
      · right
        rw [hasSubgridRightShiftAt_iff]
        intro _ _ r c
        exact hR r c
    · left
      rw [hasSubgridLeftShiftAt_iff]
      intro _ hc; omega
  · left
    rw [hasSubgridLeftShiftAt_iff]
    intro hr; omega

/-- Every $3 \times 3$ subgrid of `steinbachShiftGrid18` has either a left-shift or a right-shift
pattern (`figure: steinbach_sol`, `main.tex:1254`). -/
theorem hasGridBothShift_steinbachShiftGrid18 : HasGridBothShift 3 steinbachShiftGrid18 := by
  apply hasGridBothShift_three_of_fin6
  decide

/-! ### 3. New 3-subgrid / 9-midgrid left-shift 4-coloring of $G_{18, 18}$ -/

private def midgridShiftGrid18Table : Vector (Vector (Fin 4) 18) 18 :=
  #v[
    #v[2, 2, 0, 0, 3, 0, 1, 2, 3, 2, 3, 0, 1, 2, 1, 1, 3, 3],
    #v[2, 0, 2, 3, 0, 0, 2, 3, 1, 3, 0, 2, 2, 1, 1, 3, 3, 1],
    #v[0, 2, 2, 0, 0, 3, 3, 1, 2, 0, 2, 3, 1, 1, 2, 3, 1, 3],
    #v[0, 3, 0, 1, 2, 3, 2, 2, 0, 1, 2, 1, 1, 3, 3, 2, 3, 0],
    #v[3, 0, 0, 2, 3, 1, 2, 0, 2, 2, 1, 1, 3, 3, 1, 3, 0, 2],
    #v[0, 0, 3, 3, 1, 2, 0, 2, 2, 1, 1, 2, 3, 1, 3, 0, 2, 3],
    #v[1, 2, 3, 2, 2, 0, 0, 3, 0, 1, 3, 3, 2, 3, 0, 1, 2, 1],
    #v[2, 3, 1, 2, 0, 2, 3, 0, 0, 3, 3, 1, 3, 0, 2, 2, 1, 1],
    #v[3, 1, 2, 0, 2, 2, 0, 0, 3, 3, 1, 3, 0, 2, 3, 1, 1, 2],
    #v[1, 3, 1, 3, 3, 0, 2, 0, 1, 0, 1, 3, 1, 2, 2, 0, 2, 0],
    #v[3, 1, 1, 3, 0, 3, 0, 1, 2, 1, 3, 0, 2, 2, 1, 2, 0, 0],
    #v[1, 1, 3, 0, 3, 3, 1, 2, 0, 3, 0, 1, 2, 1, 2, 0, 0, 2],
    #v[3, 3, 0, 2, 0, 1, 1, 3, 1, 1, 2, 2, 0, 2, 0, 0, 1, 3],
    #v[3, 0, 3, 0, 1, 2, 3, 1, 1, 2, 2, 1, 2, 0, 0, 1, 3, 0],
    #v[0, 3, 3, 1, 2, 0, 1, 1, 3, 2, 1, 2, 0, 0, 2, 3, 0, 1],
    #v[2, 0, 1, 1, 3, 1, 3, 3, 0, 0, 2, 0, 0, 1, 3, 1, 2, 2],
    #v[0, 1, 2, 3, 1, 1, 3, 0, 3, 2, 0, 0, 1, 3, 0, 2, 2, 1],
    #v[1, 2, 0, 1, 1, 3, 0, 3, 3, 0, 0, 2, 3, 0, 1, 2, 1, 2]
  ]

/-- The 3-subgrid / 9-midgrid left-shift 4-coloring of $G_{18, 18}$ (`figure:18_18_4_3`,
`main.tex:1375-1714`), with color encoding `0 = white, 1 = red, 2 = cyan, 3 = darkblue`. -/
def midgridShiftGrid18 : GridColoring 18 18 4 :=
  fun p ↦ (midgridShiftGrid18Table[p.1.1])[p.2.1]

/-- `midgridShiftGrid18` is a rectangle-free 4-coloring of $G_{18, 18}$ (`figure:18_18_4_3`). -/
theorem isRectFreeColoring_midgridShiftGrid18 : IsRectFreeColoring midgridShiftGrid18 :=
  isRectFreeColoring_of_rowColorPairs midgridShiftGrid18 (by decide)

private theorem hasGridLeftShift_three_of_fin6 {k : ℕ} (χ : GridColoring 18 18 k)
    (h : ∀ (br bc : Fin 6) (r c : Fin 3),
      χ (⟨br.1 * 3 + r.1, by omega⟩, ⟨bc.1 * 3 + c.1, by omega⟩) =
      χ (⟨br.1 * 3, by omega⟩, ⟨bc.1 * 3 + (c + r).1, by omega⟩)) :
    HasGridLeftShift 3 χ := by
  rw [hasGridLeftShift_iff]
  intro br bc
  rw [hasSubgridLeftShiftAt_iff]
  intro hr hc r c
  exact h ⟨br, by omega⟩ ⟨bc, by omega⟩ r c

/-- Every $3 \times 3$ subgrid of `midgridShiftGrid18` has the left-shift pattern
(`figure:18_18_4_3`, `main.tex:1375`). -/
theorem hasGridLeftShift_midgridShiftGrid18 : HasGridLeftShift 3 midgridShiftGrid18 := by
  apply hasGridLeftShift_three_of_fin6
  decide

private theorem hasGridMidgridLeftShift_three_nine_of_fin2 {k : ℕ} (χ : GridColoring 18 18 k)
    (h : ∀ (mr mc : Fin 2) (sr sc i j : Fin 3),
      χ (⟨(mr.1 * 3 + sr.1) * 3 + i.1, by omega⟩,
         ⟨(mc.1 * 3 + sc.1) * 3 + j.1, by omega⟩) =
      χ (⟨(mr.1 * 3) * 3 + i.1, by omega⟩,
         ⟨(mc.1 * 3 + (sc + sr).1) * 3 + j.1, by omega⟩)) :
    HasGridMidgridLeftShift 3 9 χ := by
  rw [hasGridMidgridLeftShift_iff]
  intro mr mc
  rw [hasMidgridLeftShiftAt_iff]
  intro _ hr hc sr sc i j
  exact h ⟨mr, by omega⟩ ⟨mc, by omega⟩ sr sc i j

/-- Every $9 \times 9$ midgrid of `midgridShiftGrid18` has the left-shift pattern on its
$3 \times 3$ subgrids (`figure:18_18_4_3`, `main.tex:1375`). -/
theorem hasGridMidgridLeftShift_midgridShiftGrid18 :
    HasGridMidgridLeftShift 3 9 midgridShiftGrid18 := by
  apply hasGridMidgridLeftShift_three_nine_of_fin2
  decide

/-! ### 4. Non-isomorphism invariant and separation of the two $G_{18, 18}$ solutions -/

/-- Number of columns in which rows `r₁` and `r₂` of `χ` receive the same color. -/
def rowAgreeCount {m n k : ℕ} (χ : GridColoring m n k) (r₁ r₂ : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ χ (r₁, j) = χ (r₂, j)).card

/-- Number of rows in which columns `c₁` and `c₂` of `χ` receive the same color. -/
def colAgreeCount {m n k : ℕ} (χ : GridColoring m n k) (c₁ c₂ : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ χ (i, c₁) = χ (i, c₂)).card

/-- Definitional unfolding of `rowAgreeCount`. -/
theorem rowAgreeCount_def {m n k : ℕ} (χ : GridColoring m n k) (r₁ r₂ : Fin m) :
    rowAgreeCount χ r₁ r₂ = (Finset.univ.filter fun j : Fin n ↦ χ (r₁, j) = χ (r₂, j)).card := by
  rfl

/-- Definitional unfolding of `colAgreeCount`. -/
theorem colAgreeCount_def {m n k : ℕ} (χ : GridColoring m n k) (c₁ c₂ : Fin n) :
    colAgreeCount χ c₁ c₂ = (Finset.univ.filter fun i : Fin m ↦ χ (i, c₁) = χ (i, c₂)).card := by
  rfl

private theorem rowAgreeCount_colorPerm {m n k : ℕ} (π : Equiv.Perm (Fin k))
    (χ : GridColoring m n k) (r₁ r₂ : Fin m) :
    rowAgreeCount (colorPerm π χ) r₁ r₂ = rowAgreeCount χ r₁ r₂ := by
  simp only [rowAgreeCount_def, colorPerm_apply, π.injective.eq_iff]

private theorem colAgreeCount_colorPerm {m n k : ℕ} (π : Equiv.Perm (Fin k))
    (χ : GridColoring m n k) (c₁ c₂ : Fin n) :
    colAgreeCount (colorPerm π χ) c₁ c₂ = colAgreeCount χ c₁ c₂ := by
  simp only [colAgreeCount_def, colorPerm_apply, π.injective.eq_iff]

private theorem rowAgreeCount_rowPerm {m n k : ℕ} (ρ : Equiv.Perm (Fin m))
    (χ : GridColoring m n k) (r₁ r₂ : Fin m) :
    rowAgreeCount (rowPerm ρ χ) r₁ r₂ = rowAgreeCount χ (ρ r₁) (ρ r₂) := by
  simp only [rowAgreeCount_def, rowPerm_apply]

private theorem colAgreeCount_rowPerm {m n k : ℕ} (ρ : Equiv.Perm (Fin m))
    (χ : GridColoring m n k) (c₁ c₂ : Fin n) :
    colAgreeCount (rowPerm ρ χ) c₁ c₂ = colAgreeCount χ c₁ c₂ := by
  simp only [colAgreeCount_def, rowPerm_apply]
  refine Finset.card_bij (fun i _ ↦ ρ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact ρ.injective h
  · intro i hi
    refine ⟨ρ⁻¹ i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa using hi

private theorem rowAgreeCount_colPerm {m n k : ℕ} (γ : Equiv.Perm (Fin n))
    (χ : GridColoring m n k) (r₁ r₂ : Fin m) :
    rowAgreeCount (colPerm γ χ) r₁ r₂ = rowAgreeCount χ r₁ r₂ := by
  simp only [rowAgreeCount_def, colPerm_apply]
  refine Finset.card_bij (fun j _ ↦ γ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact γ.injective h
  · intro j hj
    refine ⟨γ⁻¹ j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

private theorem colAgreeCount_colPerm {m n k : ℕ} (γ : Equiv.Perm (Fin n))
    (χ : GridColoring m n k) (c₁ c₂ : Fin n) :
    colAgreeCount (colPerm γ χ) c₁ c₂ = colAgreeCount χ (γ c₁) (γ c₂) := by
  simp only [colAgreeCount_def, colPerm_apply]

private theorem rowAgreeCount_transpose {m n k : ℕ} (χ : GridColoring m n k) (r₁ r₂ : Fin n) :
    rowAgreeCount (transposeColoring χ) r₁ r₂ = colAgreeCount χ r₁ r₂ := by
  simp only [rowAgreeCount_def, colAgreeCount_def, transposeColoring_apply]

private theorem colAgreeCount_transpose {m n k : ℕ} (χ : GridColoring m n k) (c₁ c₂ : Fin m) :
    colAgreeCount (transposeColoring χ) c₁ c₂ = rowAgreeCount χ c₁ c₂ := by
  simp only [rowAgreeCount_def, colAgreeCount_def, transposeColoring_apply]

/-- A uniform lower bound `d` on pairwise agreements between distinct rows and between distinct
columns is invariant under `GridIso`. -/
theorem GridIso.minRowColAgree {n k d : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (hiso : GridIso χ₁ χ₂)
    (hrow : ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → d ≤ rowAgreeCount χ₁ r₁ r₂)
    (hcol : ∀ c₁ c₂ : Fin n, c₁ ≠ c₂ → d ≤ colAgreeCount χ₁ c₁ c₂) :
    (∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → d ≤ rowAgreeCount χ₂ r₁ r₂) ∧
    (∀ c₁ c₂ : Fin n, c₁ ≠ c₂ → d ≤ colAgreeCount χ₂ c₁ c₂) := by
  rw [gridIso_def] at hiso
  induction hiso with
  | refl => exact ⟨hrow, hcol⟩
  | tail _ hstep ih =>
    rcases ih with ⟨ihr, ihc⟩
    rw [gridSymStep_iff] at hstep
    rcases hstep with ⟨π, rfl⟩ | ⟨ρ, rfl⟩ | ⟨γ, rfl⟩ | rfl
    · exact ⟨fun r₁ r₂ h ↦ by rw [rowAgreeCount_colorPerm]; exact ihr r₁ r₂ h,
             fun c₁ c₂ h ↦ by rw [colAgreeCount_colorPerm]; exact ihc c₁ c₂ h⟩
    · exact ⟨fun r₁ r₂ h ↦ by rw [rowAgreeCount_rowPerm]; exact ihr _ _ (ρ.injective.ne h),
             fun c₁ c₂ h ↦ by rw [colAgreeCount_rowPerm]; exact ihc c₁ c₂ h⟩
    · exact ⟨fun r₁ r₂ h ↦ by rw [rowAgreeCount_colPerm]; exact ihr r₁ r₂ h,
             fun c₁ c₂ h ↦ by rw [colAgreeCount_colPerm]; exact ihc _ _ (γ.injective.ne h)⟩
    · exact ⟨fun r₁ r₂ h ↦ by rw [rowAgreeCount_transpose]; exact ihc r₁ r₂ h,
             fun c₁ c₂ h ↦ by rw [colAgreeCount_transpose]; exact ihr c₁ c₂ h⟩

private theorem steinbachGrid18_minRowAgree :
    ∀ r₁ r₂ : Fin 18, r₁ ≠ r₂ → 3 ≤ rowAgreeCount steinbachGrid18 r₁ r₂ := by
  simp only [rowAgreeCount_def]
  decide

private theorem steinbachGrid18_minColAgree :
    ∀ c₁ c₂ : Fin 18, c₁ ≠ c₂ → 3 ≤ colAgreeCount steinbachGrid18 c₁ c₂ := by
  simp only [colAgreeCount_def]
  decide

private theorem midgridShiftGrid18_rowAgree_0_5 :
    rowAgreeCount midgridShiftGrid18 0 5 = 2 := by
  rw [rowAgreeCount_def]
  decide

/-- The 3-subgrid / 9-midgrid left-shift coloring `midgridShiftGrid18` is not isomorphic to
Steinbach et al.'s coloring `steinbachGrid18` (`main.tex:1377`): every pair of distinct rows or
distinct columns in `steinbachGrid18` agrees in at least 3 positions, whereas rows `0` and `5` of
`midgridShiftGrid18` agree in only 2 columns. -/
theorem not_gridIso_steinbachGrid18_midgridShiftGrid18 :
    ¬ GridIso steinbachGrid18 midgridShiftGrid18 := by
  intro hiso
  have hbound := (hiso.minRowColAgree steinbachGrid18_minRowAgree steinbachGrid18_minColAgree).1
    0 5 (by decide)
  rw [midgridShiftGrid18_rowAgree_0_5] at hbound
  omega

end

end Papers.arxiv_2012_12582
