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

public import Papers.arxiv_2012_12582.GridSymmetries
public import Papers.arxiv_2012_12582.NecessaryConditions

/-!
# Large Grid Constructions and Shift-Pattern Solutions

Explicit rectangle-free grid colorings and color distribution solutions from Sections 4.4 and 5 of
`arXiv:2012.12582v1` (*Avoiding Monochromatic Rectangles Using Shift Patterns* by Zhenjun Liu,
Leroy Chew, and Marijn Heule), verified under standard Lean axioms.

## Main declarations

- `grid24x24`, `isRectFreeColoring_grid24x24`, `hasGridLeftShift_grid24x24`,
  `hasGridMidgridBothShift_grid24x24`, `grid24x24_diag_equal`, `grid24x24_antiDiag_equal`
- `grid25x25Sub6`, `isRectFreeColoring_grid25x25Sub6`, `hasGridLeftShift_grid25x25Sub6`,
  `grid25x25Sub6_diag_pair_equal`
- `grid25x25Sub8`, `isRectFreeColoring_grid25x25Sub8`, `hasGridLeftShift_grid25x25Sub8`
- `table25ColorDist`, `isColorDistributionSolution_table25ColorDist`
- `topSquarePart`, `grid6x4`, `grid12x9`, `grid30x25`, `isGridColorable_30_25_5`,
  `isGridColorable_25_30_5` and their rectangle-freeness, top-square left-shift, uniform subgrid
  color count, and monochromatic bottom stripe theorems

## Source correspondence

- `figure:24_24_5_6` (`main.tex:1375`, `2488-3075`): 5-coloring of $G_{24, 24}$ with 4-subgrid
  left shifts, 12-midgrid both-direction shifts, and diagonal/anti-diagonal block equality.
- `figure: 25_25_5_6and8` (`main.tex:3077-4358`, `4445`): 5-colorings of $G_{25, 25}$ with
  6-subgrid and 8-subgrid left shifts, including diagonal block pair equality for size 6.
- `table:25_25_5_5` (`main.tex:4367-4441`): explicit color distribution solution for $G_{25, 25}$
  with 5-subgrid shifts.
- `figure: k2` (`main.tex:752, 4463-5383`): $k$-colorings of $G_{k^2 + k, k^2}$ for
  $k \in \{2, 3, 5\}$ (and transposed $G_{25, 30}$) with shifted $k$-subgrids on the
  $k^2 \times k^2$ part, uniform color counts per subgrid, and monochromatic stripes on the
  bottom $k$ rows.

## Formalization Notes

None in this module; all results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_12582

public section

/-! ### 0. Decidable reduction helpers for shift and block patterns -/

private theorem hasGridLeftShift_of_fin {m n k z : ℕ} (hz : 0 < z) (χ : GridColoring m n k)
    (h : ∀ (br : Fin (m / z)) (bc : Fin (n / z)) (r c : Fin z),
      χ (⟨br.1 * z + r.1, by
            have h1 : (br.1 + 1) * z ≤ m :=
              (Nat.mul_le_mul_right z br.isLt).trans (Nat.div_mul_le_self m z)
            have hr := r.isLt
            nlinarith⟩,
         ⟨bc.1 * z + c.1, by
            have h1 : (bc.1 + 1) * z ≤ n :=
              (Nat.mul_le_mul_right z bc.isLt).trans (Nat.div_mul_le_self n z)
            have hc := c.isLt
            nlinarith⟩) =
      χ (⟨br.1 * z, by
            have h1 : (br.1 + 1) * z ≤ m :=
              (Nat.mul_le_mul_right z br.isLt).trans (Nat.div_mul_le_self m z)
            nlinarith⟩,
         ⟨bc.1 * z + (c + r).1, by
            have h1 : (bc.1 + 1) * z ≤ n :=
              (Nat.mul_le_mul_right z bc.isLt).trans (Nat.div_mul_le_self n z)
            have hcr := (c + r).isLt
            nlinarith⟩)) :
    HasGridLeftShift z χ := by
  rw [hasGridLeftShift_iff]
  intro br bc
  rw [hasSubgridLeftShiftAt_iff]
  intro hr hc r c
  have hbr : br < m / z := by
    have hle : br + 1 ≤ m / z := (Nat.le_div_iff_mul_le hz).mpr (by nlinarith)
    omega
  have hbc : bc < n / z := by
    have hle : bc + 1 ≤ n / z := (Nat.le_div_iff_mul_le hz).mpr (by nlinarith)
    omega
  exact h ⟨br, hbr⟩ ⟨bc, hbc⟩ r c

private theorem hasMidgridLeftShiftAt_of_check {m n k z M mr mc : ℕ}
    (hM : z ∣ M) (hr : mr * M + M ≤ m) (hc : mc * M + M ≤ n) (χ : GridColoring m n k)
    (h : ∀ (sr sc : Fin (M / z)) (i j : Fin z),
      χ (⟨(mr * (M / z) + sr.1) * z + i.1, by
            have := sr.isLt; have := i.isLt
            have hMz : (M / z) * z = M := Nat.div_mul_cancel hM
            nlinarith⟩,
         ⟨(mc * (M / z) + sc.1) * z + j.1, by
            have := sc.isLt; have := j.isLt
            have hMz : (M / z) * z = M := Nat.div_mul_cancel hM
            nlinarith⟩) =
      χ (⟨(mr * (M / z)) * z + i.1, by
            have := sr.isLt; have := i.isLt
            have hMz : (M / z) * z = M := Nat.div_mul_cancel hM
            nlinarith⟩,
         ⟨(mc * (M / z) + (sc + sr).1) * z + j.1, by
            have := (sc + sr).isLt; have := j.isLt
            have hMz : (M / z) * z = M := Nat.div_mul_cancel hM
            nlinarith⟩)) :
    HasMidgridLeftShiftAt z M mr mc χ := by
  rw [hasMidgridLeftShiftAt_iff]
  intro _ _ _ sr sc i j
  exact h sr sc i j

private theorem hasMidgridRightShiftAt_of_check {m n k z M mr mc : ℕ}
    (hM : z ∣ M) (hr : mr * M + M ≤ m) (hc : mc * M + M ≤ n) (χ : GridColoring m n k)
    (h : ∀ (sr sc : Fin (M / z)) (i j : Fin z),
      χ (⟨(mr * (M / z) + sr.1) * z + i.1, by
            have := sr.isLt; have := i.isLt
            have hMz : (M / z) * z = M := Nat.div_mul_cancel hM
            nlinarith⟩,
         ⟨(mc * (M / z) + sc.1) * z + j.1, by
            have := sc.isLt; have := j.isLt
            have hMz : (M / z) * z = M := Nat.div_mul_cancel hM
            nlinarith⟩) =
      χ (⟨(mr * (M / z)) * z + i.1, by
            have := sr.isLt; have := i.isLt
            have hMz : (M / z) * z = M := Nat.div_mul_cancel hM
            nlinarith⟩,
         ⟨(mc * (M / z) + (sc - sr).1) * z + j.1, by
            have := (sc - sr).isLt; have := j.isLt
            have hMz : (M / z) * z = M := Nat.div_mul_cancel hM
            nlinarith⟩)) :
    HasMidgridRightShiftAt z M mr mc χ := by
  rw [hasMidgridRightShiftAt_iff]
  intro _ _ _ sr sc i j
  exact h sr sc i j

private theorem hasMidgridLeftShiftAt_vacuous {m n k z M mr mc : ℕ} (χ : GridColoring m n k)
    (h : ¬ (mr * M + M ≤ m ∧ mc * M + M ≤ n)) :
    HasMidgridLeftShiftAt z M mr mc χ := by
  rw [hasMidgridLeftShiftAt_iff]
  intro _ hr hc
  exact False.elim (h ⟨hr, hc⟩)

/-! ### 1. 5-coloring of $G_{24, 24}$ with 4-subgrids and 12-midgrids (`figure:24_24_5_6`) -/

/-- Matrix table for the 5-coloring `grid24x24` (`figure:24_24_5_6`). -/
@[expose] def grid24x24Table : Vector (Vector (Fin 5) 24) 24 :=
  #v[
    #v[1, 4, 0, 2, 3, 3, 2, 2, 0, 3, 1, 4, 0, 4, 1, 2, 0, 4, 1, 3, 3, 0, 4, 1],
    #v[4, 0, 2, 1, 3, 2, 2, 3, 3, 1, 4, 0, 4, 1, 2, 0, 4, 1, 3, 0, 0, 4, 1, 3],
    #v[0, 2, 1, 4, 2, 2, 3, 3, 1, 4, 0, 3, 1, 2, 0, 4, 1, 3, 0, 4, 4, 1, 3, 0],
    #v[2, 1, 4, 0, 2, 3, 3, 2, 4, 0, 3, 1, 2, 0, 4, 1, 3, 0, 4, 1, 1, 3, 0, 4],
    #v[0, 3, 1, 4, 1, 4, 0, 2, 3, 3, 2, 2, 0, 4, 1, 3, 3, 0, 4, 1, 0, 4, 1, 2],
    #v[3, 1, 4, 0, 4, 0, 2, 1, 3, 2, 2, 3, 4, 1, 3, 0, 0, 4, 1, 3, 4, 1, 2, 0],
    #v[1, 4, 0, 3, 0, 2, 1, 4, 2, 2, 3, 3, 1, 3, 0, 4, 4, 1, 3, 0, 1, 2, 0, 4],
    #v[4, 0, 3, 1, 2, 1, 4, 0, 2, 3, 3, 2, 3, 0, 4, 1, 1, 3, 0, 4, 2, 0, 4, 1],
    #v[3, 3, 2, 2, 0, 3, 1, 4, 1, 4, 0, 2, 3, 0, 4, 1, 0, 4, 1, 2, 0, 4, 1, 3],
    #v[3, 2, 2, 3, 3, 1, 4, 0, 4, 0, 2, 1, 0, 4, 1, 3, 4, 1, 2, 0, 4, 1, 3, 0],
    #v[2, 2, 3, 3, 1, 4, 0, 3, 0, 2, 1, 4, 4, 1, 3, 0, 1, 2, 0, 4, 1, 3, 0, 4],
    #v[2, 3, 3, 2, 4, 0, 3, 1, 2, 1, 4, 0, 1, 3, 0, 4, 2, 0, 4, 1, 3, 0, 4, 1],
    #v[2, 0, 4, 1, 1, 2, 0, 4, 3, 0, 4, 1, 1, 4, 0, 2, 0, 3, 1, 4, 3, 3, 2, 2],
    #v[0, 4, 1, 2, 2, 0, 4, 1, 0, 4, 1, 3, 4, 0, 2, 1, 3, 1, 4, 0, 3, 2, 2, 3],
    #v[4, 1, 2, 0, 0, 4, 1, 2, 4, 1, 3, 0, 0, 2, 1, 4, 1, 4, 0, 3, 2, 2, 3, 3],
    #v[1, 2, 0, 4, 4, 1, 2, 0, 1, 3, 0, 4, 2, 1, 4, 0, 4, 0, 3, 1, 2, 3, 3, 2],
    #v[1, 2, 0, 4, 3, 0, 4, 1, 2, 0, 4, 1, 3, 3, 2, 2, 1, 4, 0, 2, 0, 3, 1, 4],
    #v[2, 0, 4, 1, 0, 4, 1, 3, 0, 4, 1, 2, 3, 2, 2, 3, 4, 0, 2, 1, 3, 1, 4, 0],
    #v[0, 4, 1, 2, 4, 1, 3, 0, 4, 1, 2, 0, 2, 2, 3, 3, 0, 2, 1, 4, 1, 4, 0, 3],
    #v[4, 1, 2, 0, 1, 3, 0, 4, 1, 2, 0, 4, 2, 3, 3, 2, 2, 1, 4, 0, 4, 0, 3, 1],
    #v[3, 0, 4, 1, 2, 0, 4, 1, 1, 2, 0, 4, 0, 3, 1, 4, 3, 3, 2, 2, 1, 4, 0, 2],
    #v[0, 4, 1, 3, 0, 4, 1, 2, 2, 0, 4, 1, 3, 1, 4, 0, 3, 2, 2, 3, 4, 0, 2, 1],
    #v[4, 1, 3, 0, 4, 1, 2, 0, 0, 4, 1, 2, 1, 4, 0, 3, 2, 2, 3, 3, 0, 2, 1, 4],
    #v[1, 3, 0, 4, 1, 2, 0, 4, 4, 1, 2, 0, 4, 0, 3, 1, 2, 3, 3, 2, 2, 1, 4, 0]
  ]

/-- Explicit 5-coloring of $G_{24, 24}$ with 4-subgrids, 12-midgrids, and equal diagonal and
anti-diagonal 4-subgrids (`figure:24_24_5_6`, `main.tex:1375, 2488-3075`), with color encoding
`0 = white, 1 = red, 2 = cyan, 3 = gold, 4 = darkblue`. -/
@[expose] def grid24x24 : GridColoring 24 24 5 :=
  fun p ↦ (grid24x24Table[p.1.1])[p.2.1]

/-- `grid24x24` is a rectangle-free 5-coloring of $G_{24, 24}$ (`figure:24_24_5_6`). -/
theorem isRectFreeColoring_grid24x24 : IsRectFreeColoring grid24x24 := by
  refine isRectFreeColoring_of_rowColorPairs grid24x24 fun c j₁ ↦ ?_
  fin_cases c <;> revert j₁ <;> decide

/-- Every $4 \times 4$ subgrid of `grid24x24` has the left-shift pattern (`figure:24_24_5_6`). -/
theorem hasGridLeftShift_grid24x24 : HasGridLeftShift 4 grid24x24 := by
  refine hasGridLeftShift_of_fin (by decide) grid24x24 ?_
  decide

/-- Every $12 \times 12$ midgrid of `grid24x24` has a shift pattern on 4-subgrids: right-shift on
midgrids `(0, 0)` and `(1, 1)`, and left-shift on midgrids `(0, 1)` and `(1, 0)`
(`figure:24_24_5_6`, `main.tex:1375`). -/
theorem hasGridMidgridBothShift_grid24x24 : HasGridMidgridBothShift 4 12 grid24x24 := by
  rw [hasGridMidgridBothShift_iff]
  intro mr mc
  match mr, mc with
  | 0, 0 =>
    right
    exact hasMidgridRightShiftAt_of_check (by decide) (by omega) (by omega) grid24x24 (by decide)
  | 0, 1 =>
    left
    exact hasMidgridLeftShiftAt_of_check (by decide) (by omega) (by omega) grid24x24 (by decide)
  | 1, 0 =>
    left
    exact hasMidgridLeftShiftAt_of_check (by decide) (by omega) (by omega) grid24x24 (by decide)
  | 1, 1 =>
    right
    exact hasMidgridRightShiftAt_of_check (by decide) (by omega) (by omega) grid24x24 (by decide)
  | mr + 2, _ =>
    left
    exact hasMidgridLeftShiftAt_vacuous grid24x24 (by omega)
  | _, mc + 2 =>
    left
    exact hasMidgridLeftShiftAt_vacuous grid24x24 (by omega)

/-- All six main-diagonal $4 \times 4$ subgrids of `grid24x24` coincide with block `(0, 0)`
(`figure:24_24_5_6`, `main.tex:1375`). -/
theorem grid24x24_diag_equal (b : Fin 6) (r c : Fin 4) :
    grid24x24 (⟨b.1 * 4 + r.1, by omega⟩, ⟨b.1 * 4 + c.1, by omega⟩) =
    grid24x24 (⟨r.1, by omega⟩, ⟨c.1, by omega⟩) := by
  revert b r c
  decide

/-- All six anti-diagonal $4 \times 4$ subgrids of `grid24x24` coincide with block `(0, 5)`
(`figure:24_24_5_6`, `main.tex:1375`). -/
theorem grid24x24_antiDiag_equal (b : Fin 6) (r c : Fin 4) :
    grid24x24 (⟨b.1 * 4 + r.1, by omega⟩, ⟨(5 - b.1) * 4 + c.1, by omega⟩) =
    grid24x24 (⟨r.1, by omega⟩, ⟨20 + c.1, by omega⟩) := by
  revert b r c
  decide

/-! ### 2. 5-coloring of $G_{25, 25}$ with 6-subgrids (`figure: 25_25_5_6and8`, left) -/

/-- Matrix table for `grid25x25Sub6` (`figure: 25_25_5_6and8`, left). -/
@[expose] def grid25x25Sub6Table : Vector (Vector (Fin 5) 25) 25 :=
  #v[
    #v[2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 0, 4, 1, 3, 4, 0, 1, 0, 0, 3, 1, 2, 4, 3, 4],
    #v[3, 3, 1, 1, 2, 2, 4, 2, 0, 0, 4, 2, 3, 4, 0, 1, 0, 1, 3, 1, 2, 4, 3, 0, 0],
    #v[3, 1, 1, 2, 2, 3, 2, 0, 0, 4, 2, 4, 4, 0, 1, 0, 1, 3, 1, 2, 4, 3, 0, 3, 1],
    #v[1, 1, 2, 2, 3, 3, 0, 0, 4, 2, 4, 2, 0, 1, 0, 1, 3, 4, 2, 4, 3, 0, 3, 1, 4],
    #v[1, 2, 2, 3, 3, 1, 0, 4, 2, 4, 2, 0, 1, 0, 1, 3, 4, 0, 4, 3, 0, 3, 1, 2, 0],
    #v[2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 0, 0, 1, 3, 4, 0, 1, 3, 0, 3, 1, 2, 4, 1],
    #v[4, 3, 0, 0, 4, 3, 2, 3, 3, 1, 1, 2, 1, 2, 0, 3, 4, 2, 0, 1, 0, 4, 2, 1, 1],
    #v[3, 0, 0, 4, 3, 4, 3, 3, 1, 1, 2, 2, 2, 0, 3, 4, 2, 1, 1, 0, 4, 2, 1, 0, 4],
    #v[0, 0, 4, 3, 4, 3, 3, 1, 1, 2, 2, 3, 0, 3, 4, 2, 1, 2, 0, 4, 2, 1, 0, 1, 0],
    #v[0, 4, 3, 4, 3, 0, 1, 1, 2, 2, 3, 3, 3, 4, 2, 1, 2, 0, 4, 2, 1, 0, 1, 0, 1],
    #v[4, 3, 4, 3, 0, 0, 1, 2, 2, 3, 3, 1, 4, 2, 1, 2, 0, 3, 2, 1, 0, 1, 0, 4, 4],
    #v[3, 4, 3, 0, 0, 4, 2, 2, 3, 3, 1, 1, 2, 1, 2, 0, 3, 4, 1, 0, 1, 0, 4, 2, 0],
    #v[0, 1, 0, 1, 2, 4, 0, 3, 4, 2, 1, 3, 4, 2, 4, 0, 0, 3, 4, 3, 3, 1, 1, 2, 2],
    #v[1, 0, 1, 2, 4, 0, 3, 4, 2, 1, 3, 0, 2, 4, 0, 0, 3, 4, 3, 3, 1, 1, 2, 4, 2],
    #v[0, 1, 2, 4, 0, 1, 4, 2, 1, 3, 0, 3, 4, 0, 0, 3, 4, 2, 3, 1, 1, 2, 4, 3, 2],
    #v[1, 2, 4, 0, 1, 0, 2, 1, 3, 0, 3, 4, 0, 0, 3, 4, 2, 4, 1, 1, 2, 4, 3, 3, 2],
    #v[2, 4, 0, 1, 0, 1, 1, 3, 0, 3, 4, 2, 0, 3, 4, 2, 4, 0, 1, 2, 4, 3, 3, 1, 2],
    #v[4, 0, 1, 0, 1, 2, 3, 0, 3, 4, 2, 1, 3, 4, 2, 4, 0, 0, 2, 4, 3, 3, 1, 1, 2],
    #v[4, 2, 0, 3, 1, 2, 4, 3, 1, 0, 1, 0, 2, 2, 1, 1, 3, 4, 4, 2, 4, 0, 0, 3, 3],
    #v[2, 0, 3, 1, 2, 4, 3, 1, 0, 1, 0, 4, 2, 1, 1, 3, 4, 2, 2, 4, 0, 0, 3, 4, 3],
    #v[0, 3, 1, 2, 4, 2, 1, 0, 1, 0, 4, 3, 1, 1, 3, 4, 2, 2, 4, 0, 0, 3, 4, 2, 3],
    #v[3, 1, 2, 4, 2, 0, 0, 1, 0, 4, 3, 1, 1, 3, 4, 2, 2, 1, 0, 0, 3, 4, 2, 4, 3],
    #v[1, 2, 4, 2, 0, 3, 1, 0, 4, 3, 1, 0, 3, 4, 2, 2, 1, 1, 0, 3, 4, 2, 4, 0, 3],
    #v[2, 4, 2, 0, 3, 1, 0, 4, 3, 1, 0, 1, 4, 2, 2, 1, 1, 3, 3, 4, 2, 4, 0, 0, 3],
    #v[1, 0, 4, 1, 0, 4, 0, 4, 1, 0, 4, 1, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]
  ]

/-- Explicit 5-coloring of $G_{25, 25}$ with 6-subgrid left shifts (`figure: 25_25_5_6and8`, left;
`main.tex:3077-3717, 4445`). -/
@[expose] def grid25x25Sub6 : GridColoring 25 25 5 :=
  fun p ↦ (grid25x25Sub6Table[p.1.1])[p.2.1]

/-- `grid25x25Sub6` is a rectangle-free 5-coloring of $G_{25, 25}$ (`figure: 25_25_5_6and8`). -/
theorem isRectFreeColoring_grid25x25Sub6 : IsRectFreeColoring grid25x25Sub6 := by
  refine isRectFreeColoring_of_rowColorPairs grid25x25Sub6 fun c j₁ ↦ ?_
  fin_cases c <;> revert j₁ <;> decide

/-- Every complete $6 \times 6$ subgrid of `grid25x25Sub6` has the left-shift pattern
(`figure: 25_25_5_6and8`, left). -/
theorem hasGridLeftShift_grid25x25Sub6 : HasGridLeftShift 6 grid25x25Sub6 := by
  refine hasGridLeftShift_of_fin (by decide) grid25x25Sub6 ?_
  decide

/-- The diagonal $6 \times 6$ subgrids of `grid25x25Sub6` satisfy block `(0, 0) = (1, 1)` and
block `(2, 2) = (3, 3)` (`main.tex:4445`). -/
theorem grid25x25Sub6_diag_pair_equal (r c : Fin 6) :
    grid25x25Sub6 (⟨r.1, by omega⟩, ⟨c.1, by omega⟩) =
      grid25x25Sub6 (⟨6 + r.1, by omega⟩, ⟨6 + c.1, by omega⟩) ∧
    grid25x25Sub6 (⟨12 + r.1, by omega⟩, ⟨12 + c.1, by omega⟩) =
      grid25x25Sub6 (⟨18 + r.1, by omega⟩, ⟨18 + c.1, by omega⟩) := by
  revert r c
  decide

/-! ### 3. 5-coloring of $G_{25, 25}$ with 8-subgrids (`figure: 25_25_5_6and8`, right) -/

/-- Matrix table for `grid25x25Sub8` (`figure: 25_25_5_6and8`, right). -/
@[expose] def grid25x25Sub8Table : Vector (Vector (Fin 5) 25) 25 :=
  #v[
    #v[4, 0, 0, 3, 2, 4, 3, 1, 1, 4, 0, 4, 2, 0, 3, 2, 1, 2, 2, 3, 3, 4, 4, 0, 1],
    #v[0, 0, 3, 2, 4, 3, 1, 4, 4, 0, 4, 2, 0, 3, 2, 1, 2, 2, 3, 3, 4, 4, 0, 1, 1],
    #v[0, 3, 2, 4, 3, 1, 4, 0, 0, 4, 2, 0, 3, 2, 1, 4, 2, 3, 3, 4, 4, 0, 1, 2, 1],
    #v[3, 2, 4, 3, 1, 4, 0, 0, 4, 2, 0, 3, 2, 1, 4, 0, 3, 3, 4, 4, 0, 1, 2, 2, 1],
    #v[2, 4, 3, 1, 4, 0, 0, 3, 2, 0, 3, 2, 1, 4, 0, 4, 3, 4, 4, 0, 1, 2, 2, 3, 1],
    #v[4, 3, 1, 4, 0, 0, 3, 2, 0, 3, 2, 1, 4, 0, 4, 2, 4, 4, 0, 1, 2, 2, 3, 3, 1],
    #v[3, 1, 4, 0, 0, 3, 2, 4, 3, 2, 1, 4, 0, 4, 2, 0, 4, 0, 1, 2, 2, 3, 3, 4, 1],
    #v[1, 4, 0, 0, 3, 2, 4, 3, 2, 1, 4, 0, 4, 2, 0, 3, 0, 1, 2, 2, 3, 3, 4, 4, 1],
    #v[0, 4, 2, 2, 1, 1, 3, 1, 4, 4, 3, 3, 1, 0, 0, 2, 4, 0, 3, 2, 0, 3, 2, 1, 0],
    #v[4, 2, 2, 1, 1, 3, 1, 0, 4, 3, 3, 1, 0, 0, 2, 4, 0, 3, 2, 0, 3, 2, 1, 4, 2],
    #v[2, 2, 1, 1, 3, 1, 0, 4, 3, 3, 1, 0, 0, 2, 4, 4, 3, 2, 0, 3, 2, 1, 4, 0, 0],
    #v[2, 1, 1, 3, 1, 0, 4, 2, 3, 1, 0, 0, 2, 4, 4, 3, 2, 0, 3, 2, 1, 4, 0, 3, 2],
    #v[1, 1, 3, 1, 0, 4, 2, 2, 1, 0, 0, 2, 4, 4, 3, 3, 0, 3, 2, 1, 4, 0, 3, 2, 0],
    #v[1, 3, 1, 0, 4, 2, 2, 1, 0, 0, 2, 4, 4, 3, 3, 1, 3, 2, 1, 4, 0, 3, 2, 0, 2],
    #v[3, 1, 0, 4, 2, 2, 1, 1, 0, 2, 4, 4, 3, 3, 1, 0, 2, 1, 4, 0, 3, 2, 0, 3, 0],
    #v[1, 0, 4, 2, 2, 1, 1, 3, 2, 4, 4, 3, 3, 1, 0, 0, 1, 4, 0, 3, 2, 0, 3, 2, 2],
    #v[0, 4, 2, 3, 3, 0, 1, 2, 2, 2, 3, 4, 1, 3, 4, 0, 0, 2, 1, 1, 4, 1, 3, 0, 4],
    #v[4, 2, 3, 3, 0, 1, 2, 0, 2, 3, 4, 1, 3, 4, 0, 2, 2, 1, 1, 4, 1, 3, 0, 0, 3],
    #v[2, 3, 3, 0, 1, 2, 0, 4, 3, 4, 1, 3, 4, 0, 2, 2, 1, 1, 4, 1, 3, 0, 0, 2, 4],
    #v[3, 3, 0, 1, 2, 0, 4, 2, 4, 1, 3, 4, 0, 2, 2, 3, 1, 4, 1, 3, 0, 0, 2, 1, 3],
    #v[3, 0, 1, 2, 0, 4, 2, 3, 1, 3, 4, 0, 2, 2, 3, 4, 4, 1, 3, 0, 0, 2, 1, 1, 4],
    #v[0, 1, 2, 0, 4, 2, 3, 3, 3, 4, 0, 2, 2, 3, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 3],
    #v[1, 2, 0, 4, 2, 3, 3, 0, 4, 0, 2, 2, 3, 4, 1, 3, 3, 0, 0, 2, 1, 1, 4, 1, 4],
    #v[2, 0, 4, 2, 3, 3, 0, 1, 0, 2, 2, 3, 4, 1, 3, 4, 0, 0, 2, 1, 1, 4, 1, 3, 3],
    #v[3, 0, 3, 0, 3, 0, 3, 0, 1, 1, 1, 1, 1, 1, 1, 1, 4, 2, 4, 2, 4, 2, 4, 2, 0]
  ]

/-- Explicit 5-coloring of $G_{25, 25}$ with 8-subgrid left shifts (`figure: 25_25_5_6and8`,
right; `main.tex:3718-4358, 4445`). -/
@[expose] def grid25x25Sub8 : GridColoring 25 25 5 :=
  fun p ↦ (grid25x25Sub8Table[p.1.1])[p.2.1]

/-- `grid25x25Sub8` is a rectangle-free 5-coloring of $G_{25, 25}$ (`figure: 25_25_5_6and8`). -/
theorem isRectFreeColoring_grid25x25Sub8 : IsRectFreeColoring grid25x25Sub8 := by
  refine isRectFreeColoring_of_rowColorPairs grid25x25Sub8 fun c j₁ ↦ ?_
  fin_cases c <;> revert j₁ <;> decide

/-- Every complete $8 \times 8$ subgrid of `grid25x25Sub8` has the left-shift pattern
(`figure: 25_25_5_6and8`, right). -/
theorem hasGridLeftShift_grid25x25Sub8 : HasGridLeftShift 8 grid25x25Sub8 := by
  refine hasGridLeftShift_of_fin (by decide) grid25x25Sub8 ?_
  decide

/-! ### 4. Color distribution solution for $G_{25, 25}$ with 5-subgrids (`table:25_25_5_5`) -/

/-- Color-count matrix table for `table25ColorDist` (`table:25_25_5_5`). -/
@[expose] def table25ColorDistTable : Vector (Vector (Vector ℕ 5) 5) 5 :=
  #v[
    #v[#v[2, 1, 0, 1, 1], #v[1, 0, 2, 2, 0], #v[1, 2, 1, 1, 0],
       #v[0, 1, 0, 2, 1], #v[1, 1, 2, 0, 2]],
    #v[#v[1, 0, 2, 2, 1], #v[0, 2, 1, 0, 2], #v[2, 1, 1, 0, 1],
       #v[1, 2, 1, 1, 0], #v[2, 0, 0, 1, 1]],
    #v[#v[1, 1, 0, 0, 2], #v[1, 1, 0, 2, 1], #v[0, 1, 1, 0, 2],
       #v[2, 0, 2, 1, 1], #v[0, 2, 2, 1, 0]],
    #v[#v[1, 2, 1, 0, 1], #v[2, 0, 2, 0, 1], #v[0, 1, 2, 2, 1],
       #v[0, 1, 0, 1, 2], #v[2, 1, 0, 2, 0]],
    #v[#v[0, 1, 2, 2, 0], #v[1, 2, 0, 1, 1], #v[2, 0, 0, 2, 1],
       #v[2, 1, 2, 0, 1], #v[0, 1, 1, 1, 2]]
  ]

/-- Explicit $5 \times 5 \times 5$ color distribution solution for $G_{25, 25}$ with 5-subgrid
shifts (`table:25_25_5_5`, `main.tex:4368-4441`). -/
@[expose] def table25ColorDist : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  fun c i j ↦ ((table25ColorDistTable[c.1])[i.1])[j.1]

/-- `table25ColorDist` satisfies all necessary color distribution constraints for $G_{25, 25}$
with 5-subgrid shifts (`table:25_25_5_5`, `main.tex:4367-4441`). -/
theorem isColorDistributionSolution_table25ColorDist :
    IsColorDistributionSolution 5 5 5 5 table25ColorDist := by
  rw [isColorDistributionSolution_def]
  refine ⟨by decide, fun _ ↦ by decide, fun hev _ ↦ by exfalso; exact (by decide : ¬ Even 5) hev,
    by decide, fun _ ↦ by decide, fun hev _ ↦ by exfalso; exact (by decide : ¬ Even 5) hev,
    by decide⟩

/-! ### 5. Solutions of $G_{k^2 + k, k^2}$ for $k \in \{2, 3, 5\}$ (`figure: k2`) -/

/-- Upper $k^2 \times k^2$ square subgrid of a coloring of $G_{k^2 + k, k^2}$. -/
@[expose] def topSquarePart {k : ℕ} (χ : GridColoring (k * k + k) (k * k) k) :
    GridColoring (k * k) (k * k) k :=
  fun p ↦ χ (⟨p.1.1, by omega⟩, p.2)

/-- Definitional evaluation of `topSquarePart`. -/
@[simp, grind =]
theorem topSquarePart_apply {k : ℕ} (χ : GridColoring (k * k + k) (k * k) k)
    (p : Fin (k * k) × Fin (k * k)) :
    topSquarePart χ p = χ (⟨p.1.1, by omega⟩, p.2) := by
  rfl

/-- Matrix table for `grid6x4` (`figure: k2`, right). -/
@[expose] def grid6x4Table : Vector (Vector (Fin 2) 4) 6 :=
  #v[
    #v[0, 1, 1, 0],
    #v[1, 0, 0, 1],
    #v[1, 0, 1, 0],
    #v[0, 1, 0, 1],
    #v[0, 0, 1, 1],
    #v[1, 1, 0, 0]
  ]

/-- Explicit 2-coloring of $G_{6, 4}$ with shifted 2-subgrids on the upper $4 \times 4$ square and
monochromatic bottom stripes (`figure: k2`, right; `main.tex:4463, 5348-5383`). -/
@[expose] def grid6x4 : GridColoring 6 4 2 :=
  fun p ↦ (grid6x4Table[p.1.1])[p.2.1]

/-- `grid6x4` is a rectangle-free 2-coloring of $G_{6, 4}$ (`figure: k2`, right). -/
theorem isRectFreeColoring_grid6x4 : IsRectFreeColoring grid6x4 := by
  refine isRectFreeColoring_of_rowColorPairs grid6x4 fun c j₁ ↦ ?_
  revert c j₁
  decide

/-- The upper $4 \times 4$ part of `grid6x4` has 2-subgrid left shifts (`figure: k2`, right). -/
theorem hasGridLeftShift_topSquarePart_grid6x4 :
    HasGridLeftShift 2 (topSquarePart (k := 2) grid6x4) := by
  refine hasGridLeftShift_of_fin (by decide) (topSquarePart (k := 2) grid6x4) ?_
  decide

/-- Every color occurs exactly once in the first row of every $2 \times 2$ subgrid of
`topSquarePart (k := 2) grid6x4` (`main.tex:4463`). -/
theorem subgridFirstRowCount_topSquarePart_grid6x4 (c i j : Fin 2) :
    subgridFirstRowCount (z := 2) (topSquarePart (k := 2) grid6x4) c i j = 1 := by
  rw [subgridFirstRowCount_eq]
  revert c i j
  decide

/-- The bottom 2 rows of `grid6x4` form monochromatic stripes (`figure: k2`, right). -/
theorem hasMonochromaticBottomStripes_grid6x4 :
    HasMonochromaticBottomStripes (k := 2) grid6x4 := by
  rw [hasMonochromaticBottomStripes_iff]
  refine ⟨1, ?_⟩
  simp only [Equiv.Perm.coe_one, id_eq]
  decide

/-- Matrix table for `grid12x9` (`figure: k2`, middle). -/
@[expose] def grid12x9Table : Vector (Vector (Fin 3) 9) 12 :=
  #v[
    #v[1, 2, 0, 2, 0, 1, 0, 1, 2],
    #v[2, 0, 1, 0, 1, 2, 1, 2, 0],
    #v[0, 1, 2, 1, 2, 0, 2, 0, 1],
    #v[2, 1, 0, 0, 2, 1, 1, 0, 2],
    #v[1, 0, 2, 2, 1, 0, 0, 2, 1],
    #v[0, 2, 1, 1, 0, 2, 2, 1, 0],
    #v[1, 0, 2, 1, 0, 2, 1, 0, 2],
    #v[0, 2, 1, 0, 2, 1, 0, 2, 1],
    #v[2, 1, 0, 2, 1, 0, 2, 1, 0],
    #v[0, 0, 0, 1, 1, 1, 2, 2, 2],
    #v[1, 1, 1, 2, 2, 2, 0, 0, 0],
    #v[2, 2, 2, 0, 0, 0, 1, 1, 1]
  ]

/-- Explicit 3-coloring of $G_{12, 9}$ with shifted 3-subgrids on the upper $9 \times 9$ square
and monochromatic bottom stripes (`figure: k2`, middle; `main.tex:4463, 5232-5347`). -/
@[expose] def grid12x9 : GridColoring 12 9 3 :=
  fun p ↦ (grid12x9Table[p.1.1])[p.2.1]

/-- `grid12x9` is a rectangle-free 3-coloring of $G_{12, 9}$ (`figure: k2`, middle). -/
theorem isRectFreeColoring_grid12x9 : IsRectFreeColoring grid12x9 := by
  refine isRectFreeColoring_of_rowColorPairs grid12x9 fun c j₁ ↦ ?_
  revert c j₁
  decide

/-- The upper $9 \times 9$ part of `grid12x9` has 3-subgrid left shifts (`figure: k2`, middle). -/
theorem hasGridLeftShift_topSquarePart_grid12x9 :
    HasGridLeftShift 3 (topSquarePart (k := 3) grid12x9) := by
  refine hasGridLeftShift_of_fin (by decide) (topSquarePart (k := 3) grid12x9) ?_
  decide

/-- Every color occurs exactly once in the first row of every $3 \times 3$ subgrid of
`topSquarePart (k := 3) grid12x9` (`main.tex:4463`). -/
theorem subgridFirstRowCount_topSquarePart_grid12x9 (c i j : Fin 3) :
    subgridFirstRowCount (z := 3) (topSquarePart (k := 3) grid12x9) c i j = 1 := by
  rw [subgridFirstRowCount_eq]
  revert c i j
  decide

/-- The bottom 3 rows of `grid12x9` form monochromatic stripes (`figure: k2`, middle). -/
theorem hasMonochromaticBottomStripes_grid12x9 :
    HasMonochromaticBottomStripes (k := 3) grid12x9 := by
  rw [hasMonochromaticBottomStripes_iff]
  refine ⟨1, ?_⟩
  simp only [Equiv.Perm.coe_one, id_eq]
  decide

/-- Matrix table for `grid30x25` (`figure: k2`, left). -/
@[expose] def grid30x25Table : Vector (Vector (Fin 5) 25) 30 :=
  #v[
    #v[1, 2, 4, 3, 0, 3, 4, 0, 2, 1, 0, 3, 1, 4, 2, 4, 1, 2, 0, 3, 2, 0, 3, 1, 4],
    #v[2, 4, 3, 0, 1, 4, 0, 2, 1, 3, 3, 1, 4, 2, 0, 1, 2, 0, 3, 4, 0, 3, 1, 4, 2],
    #v[4, 3, 0, 1, 2, 0, 2, 1, 3, 4, 1, 4, 2, 0, 3, 2, 0, 3, 4, 1, 3, 1, 4, 2, 0],
    #v[3, 0, 1, 2, 4, 2, 1, 3, 4, 0, 4, 2, 0, 3, 1, 0, 3, 4, 1, 2, 1, 4, 2, 0, 3],
    #v[0, 1, 2, 4, 3, 1, 3, 4, 0, 2, 2, 0, 3, 1, 4, 3, 4, 1, 2, 0, 4, 2, 0, 3, 1],
    #v[3, 4, 2, 1, 0, 2, 0, 4, 3, 1, 4, 1, 3, 0, 2, 0, 2, 1, 4, 3, 1, 3, 0, 2, 4],
    #v[4, 2, 1, 0, 3, 0, 4, 3, 1, 2, 1, 3, 0, 2, 4, 2, 1, 4, 3, 0, 3, 0, 2, 4, 1],
    #v[2, 1, 0, 3, 4, 4, 3, 1, 2, 0, 3, 0, 2, 4, 1, 1, 4, 3, 0, 2, 0, 2, 4, 1, 3],
    #v[1, 0, 3, 4, 2, 3, 1, 2, 0, 4, 0, 2, 4, 1, 3, 4, 3, 0, 2, 1, 2, 4, 1, 3, 0],
    #v[0, 3, 4, 2, 1, 1, 2, 0, 4, 3, 2, 4, 1, 3, 0, 3, 0, 2, 1, 4, 4, 1, 3, 0, 2],
    #v[4, 1, 3, 2, 0, 0, 3, 2, 4, 1, 1, 0, 4, 3, 2, 2, 4, 0, 1, 3, 3, 2, 1, 0, 4],
    #v[1, 3, 2, 0, 4, 3, 2, 4, 1, 0, 0, 4, 3, 2, 1, 4, 0, 1, 3, 2, 2, 1, 0, 4, 3],
    #v[3, 2, 0, 4, 1, 2, 4, 1, 0, 3, 4, 3, 2, 1, 0, 0, 1, 3, 2, 4, 1, 0, 4, 3, 2],
    #v[2, 0, 4, 1, 3, 4, 1, 0, 3, 2, 3, 2, 1, 0, 4, 1, 3, 2, 4, 0, 0, 4, 3, 2, 1],
    #v[0, 4, 1, 3, 2, 1, 0, 3, 2, 4, 2, 1, 0, 4, 3, 3, 2, 4, 0, 1, 4, 3, 2, 1, 0],
    #v[2, 3, 1, 4, 0, 4, 2, 3, 0, 1, 3, 4, 0, 1, 2, 1, 0, 4, 2, 3, 0, 1, 2, 3, 4],
    #v[3, 1, 4, 0, 2, 2, 3, 0, 1, 4, 4, 0, 1, 2, 3, 0, 4, 2, 3, 1, 1, 2, 3, 4, 0],
    #v[1, 4, 0, 2, 3, 3, 0, 1, 4, 2, 0, 1, 2, 3, 4, 4, 2, 3, 1, 0, 2, 3, 4, 0, 1],
    #v[4, 0, 2, 3, 1, 0, 1, 4, 2, 3, 1, 2, 3, 4, 0, 2, 3, 1, 0, 4, 3, 4, 0, 1, 2],
    #v[0, 2, 3, 1, 4, 1, 4, 2, 3, 0, 2, 3, 4, 0, 1, 3, 1, 0, 4, 2, 4, 0, 1, 2, 3],
    #v[0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4],
    #v[1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0],
    #v[2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1],
    #v[3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2],
    #v[4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3],
    #v[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4],
    #v[1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0],
    #v[2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    #v[3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2],
    #v[4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3]
  ]

/-- Explicit 5-coloring of $G_{30, 25}$ with shifted 5-subgrids on the upper $25 \times 25$ square
and monochromatic bottom stripes (`figure: k2`, left; `main.tex:4463, 4470-5231`). -/
@[expose] def grid30x25 : GridColoring 30 25 5 :=
  fun p ↦ (grid30x25Table[p.1.1])[p.2.1]

/-- `grid30x25` is a rectangle-free 5-coloring of $G_{30, 25}$ (`figure: k2`, left). -/
theorem isRectFreeColoring_grid30x25 : IsRectFreeColoring grid30x25 := by
  refine isRectFreeColoring_of_rowColorPairs grid30x25 fun c j₁ ↦ ?_
  fin_cases c <;> revert j₁ <;> decide

/-- The $30 \times 25$ grid $G_{30, 25}$ is 5-colorable (`figure: k2`, left). -/
theorem isGridColorable_30_25_5 : IsGridColorable 30 25 5 :=
  (isGridColorable_iff 30 25 5).mpr ⟨grid30x25, isRectFreeColoring_grid30x25⟩

/-- The $25 \times 30$ grid $G_{25, 30}$ is 5-colorable (`main.tex:752`), obtained by transposing
`grid30x25`. -/
theorem isGridColorable_25_30_5 : IsGridColorable 25 30 5 :=
  (isGridColorable_iff 25 30 5).mpr
    ⟨transposeColoring grid30x25,
      isRectFreeColoring_transposeColoring isRectFreeColoring_grid30x25⟩

/-- The upper $25 \times 25$ part of `grid30x25` has 5-subgrid left shifts
(`figure: k2`, left). -/
theorem hasGridLeftShift_topSquarePart_grid30x25 :
    HasGridLeftShift 5 (topSquarePart (k := 5) grid30x25) := by
  refine hasGridLeftShift_of_fin (by decide) (topSquarePart (k := 5) grid30x25) ?_
  decide

/-- Every color occurs exactly once in the first row of every $5 \times 5$ subgrid of
`topSquarePart (k := 5) grid30x25` (`main.tex:4463`). -/
theorem subgridFirstRowCount_topSquarePart_grid30x25 (c i j : Fin 5) :
    subgridFirstRowCount (z := 5) (topSquarePart (k := 5) grid30x25) c i j = 1 := by
  rw [subgridFirstRowCount_eq]
  revert c i j
  decide

/-- The bottom 5 rows of `grid30x25` form monochromatic stripes (`figure: k2`, left). -/
theorem hasMonochromaticBottomStripes_grid30x25 :
    HasMonochromaticBottomStripes (k := 5) grid30x25 := by
  rw [hasMonochromaticBottomStripes_iff]
  refine ⟨1, ?_⟩
  simp only [Equiv.Perm.coe_one, id_eq]
  decide

end

end Papers.arxiv_2012_12582
