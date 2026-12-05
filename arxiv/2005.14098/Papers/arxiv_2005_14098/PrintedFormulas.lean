module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohei Nishikawa, Takahisa Toda, "Exact
   Method for Generating Strategy-Solvable Sudoku Clues", arXiv:2005.14098,
   https://arxiv.org/abs/2005.14098, DOI: https://doi.org/10.3390/a13070171. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_14098.CSPEncoding

/-!
# Counterexamples for Printed Formula Typos in Section 4

This module provides compiling, standard-Lean-axioms counterexamples accompanying the
`## Formalization Notes` section of `Papers/arxiv_2005_14098/README.md` for two minor printed
typos in Section 4 of Kohei Nishikawa and Takahisa Toda, *Exact Method for Generating
Strategy-Solvable Sudoku Clues* (`arXiv:2005.14098`):

1. **Formula `eq:lc` (`main.tex:545`)**: the display prints `\bigvee_{(i',j') \in A \setminus B}
   \lnot Y(i',j',n,k-1)` whereas the definition of locked candidates in Section 2.2
   (`main.tex:223`) requires that *no* cell in $A \setminus B$ has $n$ as a candidate
   (`\bigwedge`). Under the literal `\bigvee`, even the full $9 \times 9$ clue grid
   `S = Finset.univ` is unsatisfiable for every `K ≥ 1`.
2. **Formula `eq:s2-1` (`main.tex:527`)**: the disjunction subscript prints `0 \le i, j < 9`
   instead of `1 \le n' \le 9` for the fixed cell `(i, j)` (`main.tex:524`). Reading the
   disjunction literally over all grid cells renders even `S = Finset.univ` unsatisfiable for
   every `K : ℕ`.

## Main results

* `literal_eq_lc_unsat_full_grid`: literal `\bigvee` in `eq:lc` makes `S = Finset.univ`
  unsatisfiable for all `K ≥ 1` on $9 \times 9$ Sudoku.
* `literal_eq_s2_1_unsat_full_grid`: literal all-cell disjunction in `eq:s2-1` makes
  `S = Finset.univ` unsatisfiable for all `K` on $9 \times 9$ Sudoku.
-/

public section

namespace Papers.arxiv_2005_14098

open Finset Cslib.Logic.PL

/-- Literal printed variant of `lockedCandDefConstraints` using `\bigvee` (`CSPRel.iffAnyFalse`)
as printed in `eq:lc` (`main.tex:545`) instead of `\bigwedge` (`main.tex:223`). -/
def lockedCandDefConstraintsLiteral (m K : ℕ) (cfg : StrategyConfig) :
    CSP (CSPRel m) (CSPVar m K) :=
  if cfg.useLockedCandidates then
    (List.finRange K).flatMap fun k ↦
      (allLockedPairs m).flatMap fun p ↦
        (allDigits m).map fun n ↦
          ⟨.iffAnyFalse,
            .z (.lockedCand p.1 p.2 n k) ::
              (sdiffCells m p.1 p.2).map fun c' ↦ .y c' n k.castSucc⟩
  else []

/-- Literal printed `sscCSP` variant using `\bigvee` in `eq:lc` (`main.tex:545`). -/
def sscCSPLiteralLC (m K : ℕ) (cfg : StrategyConfig) (S : Finset (Cell m)) :
    CSP (CSPRel m) (CSPVar m K) :=
  initConstraints m K S ++
  yBoolConstraints m K ++
  gridStateConstraints m K ++
  step0YConstraints m K ++
  lockedCandDefConstraintsLiteral m K cfg ++
  ((List.finRange K).flatMap fun k ↦
    (allCells m).flatMap fun c ↦
      cellStepConstraints m K cfg c k) ++
  finalConstraints m K

/-- Row 0 and block `(0, 0)` of a $9 \times 9$ Sudoku grid intersect in exactly `3` cells. -/
private theorem card_inter_row0_block00 :
    ((SudokuGroup.row (0 : Fin 9)).cells ∩
      (SudokuGroup.block (0 : Fin 3) (0 : Fin 3)).cells).card = 3 := by
  have hEq :
      (SudokuGroup.row (0 : Fin 9)).cells ∩
          (SudokuGroup.block (0 : Fin 3) (0 : Fin 3)).cells =
        {(⟨0, by decide⟩, ⟨0, by decide⟩),
         (⟨0, by decide⟩, ⟨1, by decide⟩),
         (⟨0, by decide⟩, ⟨2, by decide⟩)} := by
    ext ⟨r, c⟩
    simp only [Finset.mem_inter, SudokuGroup.mem_cells_row, SudokuGroup.mem_cells_block,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨hr, _, hc⟩
      have hrv : r.val = 0 := hr
      have hcv : c.val < 3 := by omega
      omega
    · rintro (⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hr, hc⟩) <;>
        exact ⟨hr, by omega, by omega⟩
  rw [hEq]
  decide

/-- **Counterexample for literal `eq:lc` (`main.tex:545`)**: under the printed `\bigvee`
quantifier in `eq:lc`, for standard $9 \times 9$ Sudoku (`m = 3`) and any horizon `K ≥ 1`,
even the full clue grid `S = Finset.univ` (which is trivially strategy-solvable via
`strategySolvableClues_univ 3 paperStrategies`) yields an **unsatisfiable** CSP. -/
theorem literal_eq_lc_unsat_full_grid {K : ℕ} (hK : 1 ≤ K) :
    ¬ (sscCSPLiteralLC 3 K paperStrategies Finset.univ).Satisfiable (cspSem 3) := by
  rintro ⟨σ, heval⟩
  unfold sscCSPLiteralLC at heval
  simp only [csp_eval_append] at heval
  have hinit0 : ∀ c : Cell 3, σ (.x c 0) ≠ 0 :=
    fun c ↦ ((eval_initConstraints_iff Finset.univ σ).mp heval.1.1.1.1.1.1).1 c (Finset.mem_univ c)
  rcases (eval_gridStateConstraints_iff σ).mp heval.1.1.1.1.2 with ⟨hs1, hs2d, hs2g⟩
  have hstep0 := (eval_step0YConstraints_iff σ).mp heval.1.1.1.2
  have hlc_all := (csp_eval_eq_true_iff _ _ _).mp heval.1.1.2
  have hcells_all := (csp_eval_eq_true_iff _ _ _).mp heval.1.2
  let A : SudokuGroup 3 := .row 0
  let B : SudokuGroup 3 := .block 0 0
  let c₀ : Cell 3 := (⟨1, by decide⟩, ⟨0, by decide⟩)
  let c₁ : Cell 3 := (⟨0, by decide⟩, ⟨3, by decide⟩)
  let c₂ : Cell 3 := (⟨0, by decide⟩, ⟨4, by decide⟩)
  have hinter : (A.cells ∩ B.cells).card = 3 := card_inter_row0_block00
  have hc₀BA : c₀ ∈ B.cells \ A.cells := by
    rw [Finset.mem_sdiff]
    simp [A, B, c₀]
  have hc₁AB : c₁ ∈ A.cells \ B.cells := by
    rw [Finset.mem_sdiff]
    simp [A, B, c₁]
  have hc₂AB : c₂ ∈ A.cells \ B.cells := by
    rw [Finset.mem_sdiff]
    simp [A, B, c₂]
  have hA1 : c₁ ∈ A.cells := (Finset.mem_sdiff.mp hc₁AB).1
  have hA2 : c₂ ∈ A.cells.erase c₁ := by
    rw [Finset.mem_erase]
    exact ⟨by decide, (Finset.mem_sdiff.mp hc₂AB).1⟩
  let d : Fin (3 ^ 2) := (σ (.x c₀ 0)).pred (hinit0 c₀)
  have hfd : σ (.x c₀ 0) = d.succ := (Fin.succ_pred _ (hinit0 c₀)).symm
  -- At least one of `c₁, c₂` in row 0 does not hold `d.succ`.
  have hnot_both : σ (.x c₁ 0) ≠ d.succ ∨ σ (.x c₂ 0) ≠ d.succ := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    rcases hs1 0 c₁ with ⟨n, hn⟩
    have hy0 : (σ (.y c₁ n 0)).val = 0 := by
      rw [hstep0 c₁ n]
      by_cases hnd : n = d
      · rw [hnd]
        right
        exact ⟨A, hA1, (hs2g 0 c₁ d A hA1).mpr ⟨c₂, hA2, h2⟩⟩
      · left
        exact (hs2d 0 c₁ n).mpr
          ⟨hinit0 c₁, by rw [h1]; exact fun h ↦ hnd (Fin.succ_injective _ h).symm⟩
    omega
  -- Therefore some `c' ∈ A \ B` has `¬ Y(c', d, 0)`.
  have hex_y0 : ∃ c' ∈ A.cells \ B.cells, (σ (.y c' d 0)).val = 0 := by
    have hcell_y0 : ∀ c' : Cell 3, σ (.x c' 0) ≠ d.succ → (σ (.y c' d 0)).val = 0 := by
      intro c' hne
      rw [hstep0 c' d]
      exact Or.inl ((hs2d 0 c' d).mpr ⟨hinit0 c', hne⟩)
    rcases hnot_both with h1 | h2
    · exact ⟨c₁, hc₁AB, hcell_y0 c₁ h1⟩
    · exact ⟨c₂, hc₂AB, hcell_y0 c₂ h2⟩
  -- At step `k = 0` (`0 → 1`), literal `\bigvee` in `eq:lc` fires for `(A, B, d)`.
  let k0 : Fin K := ⟨0, hK⟩
  have hlc_fire : (σ (.z (.lockedCand A B d k0))).val = 1 := by
    have hc := hlc_all
      ⟨.iffAnyFalse,
        .z (.lockedCand A B d k0) :: (sdiffCells 3 A B).map fun c' ↦ .y c' d k0.castSucc⟩ (by
      unfold lockedCandDefConstraintsLiteral
      simp only [paperStrategies_useLockedCandidates, ↓reduceIte, List.mem_flatMap, List.mem_map]
      exact ⟨k0, List.mem_finRange k0, (A, B), mem_allLockedPairs.mpr hinter, d,
        mem_allDigits d, rfl⟩)
    rw [eval_iffAnyFalse] at hc
    rcases hex_y0 with ⟨c', hc'AB, hy0⟩
    exact hc.mpr ⟨.y c' d k0.castSucc,
      List.mem_map.mpr ⟨c', mem_sdiffCells.mpr hc'AB, rfl⟩, hy0⟩
  have hcell1 : (cellStepConstraints 3 K paperStrategies c₀ k0).eval (cspSem 3) σ = true := by
    rw [csp_eval_eq_true_iff]
    intro constr hmem
    exact hcells_all constr (List.mem_flatMap.mpr ⟨k0, List.mem_finRange k0,
      List.mem_flatMap.mpr ⟨c₀, mem_allCells c₀, hmem⟩⟩)
  -- Digit `d` persists at `c₀` into step `1`: `σ (.x c₀ k0.succ) = d.succ`.
  have hx1 : σ (.x c₀ k0.succ) = d.succ := by
    rcases eval_cellStepConstraints_extract paperStrategies σ c₀ k0 hcell1 d with
      ⟨hxp, hxv, _⟩
    exact hxv.mpr ⟨.z (.xPrev c₀ d k0), mem_xZVars_xPrev paperStrategies c₀ d k0, hxp.mpr hfd⟩
  -- Yet `eq:s1` requires some candidate `n` at `(c₀, 1)`.
  rcases hs1 k0.succ c₀ with ⟨n, hn⟩
  rcases eval_cellStepConstraints_extract paperStrategies σ c₀ k0 hcell1 n with ⟨_, _, hy1⟩
  have hy0 : (σ (.y c₀ n k0.succ)).val = 0 := by
    apply hy1.mpr
    by_cases hnd : n = d
    · rw [hnd]
      exact ⟨.z (.lockedCand A B d k0),
        mem_yZVarsStep_lockedCand paperStrategies paperStrategies_useLockedCandidates
          c₀ d k0 A B hinter hc₀BA, hlc_fire⟩
    · refine ⟨.z (.s2Digit c₀ n k0.succ), mem_yZVarsStep_s2Digit paperStrategies c₀ n k0,
        (hs2d k0.succ c₀ n).mpr ?_⟩
      exact ⟨by rw [hx1]; exact Fin.succ_ne_zero d,
        by rw [hx1]; exact fun h ↦ hnd (Fin.succ_injective _ h).symm⟩
  omega

/-- Literal printed variant of `gridStateConstraints` using `0 ≤ i, j < 9` (disjunction over
all cells in the grid) in `eq:s2-1` (`main.tex:527`). -/
def gridStateConstraintsLiteralS2 (m K : ℕ) : CSP (CSPRel m) (CSPVar m K) :=
  (List.finRange (K + 1)).flatMap fun k ↦
    ((allCells m).map fun c ↦
        ⟨.anyTrue, (allDigits m).map fun n ↦ .y c n k⟩) ++
    ((allCellDigits m).map fun p ↦
        ⟨.iffAnyCellEqOther p.2,
          .z (.s2Digit p.1 p.2 k) :: (allCells m).map fun c' ↦ .x c' k⟩) ++
    ((allCellDigits m).flatMap fun p ↦
        (groupsContaining m p.1).map fun G ↦
          ⟨.iffAnyEqDigit p.2,
            .z (.s2Group p.1 p.2 G k) :: (groupOtherCells m G p.1).map fun c' ↦ .x c' k⟩)

/-- Literal printed `sscCSP` variant using all-cell disjunction in `eq:s2-1` (`main.tex:527`). -/
def sscCSPLiteralS2 (m K : ℕ) (cfg : StrategyConfig) (S : Finset (Cell m)) :
    CSP (CSPRel m) (CSPVar m K) :=
  initConstraints m K S ++
  yBoolConstraints m K ++
  gridStateConstraintsLiteralS2 m K ++
  step0YConstraints m K ++
  transitionConstraints m K cfg ++
  finalConstraints m K

/-- **Counterexample for literal `eq:s2-1` (`main.tex:527`)**: reading the disjunction index
`0 ≤ i, j < 9` in `eq:s2-1` literally as ranging over all cells of the $9 \times 9$ grid,
for any horizon `K : ℕ`, even the full clue grid `S = Finset.univ` is **unsatisfiable**. -/
theorem literal_eq_s2_1_unsat_full_grid (K : ℕ) :
    ¬ (sscCSPLiteralS2 3 K paperStrategies Finset.univ).Satisfiable (cspSem 3) := by
  rintro ⟨σ, heval⟩
  unfold sscCSPLiteralS2 at heval
  simp only [csp_eval_append] at heval
  have hinit0 : ∀ c : Cell 3, σ (.x c 0) ≠ 0 :=
    fun c ↦ ((eval_initConstraints_iff Finset.univ σ).mp heval.1.1.1.1.1).1 c (Finset.mem_univ c)
  have hgrid := (csp_eval_eq_true_iff _ _ _).mp heval.1.1.1.2
  have hstep0 := (eval_step0YConstraints_iff σ).mp heval.1.1.2
  have hs1_at : ∀ c : Cell 3, ∃ n : Fin 9, (σ (.y c n 0)).val = 1 := by
    intro c
    have hc := hgrid ⟨.anyTrue, (allDigits 3).map fun n ↦ .y c n 0⟩ (by
      unfold gridStateConstraintsLiteralS2
      rw [List.mem_flatMap]
      refine ⟨0, List.mem_finRange _, ?_⟩
      simp only [List.mem_append, List.mem_map]
      left; left; exact ⟨c, mem_allCells c, rfl⟩)
    rw [eval_anyTrue] at hc
    rcases hc with ⟨v, hv, hval⟩
    rcases List.mem_map.mp hv with ⟨n, _, rfl⟩
    exact ⟨n, hval⟩
  have hs2d_lit : ∀ (c : Cell 3) (n : Fin 9),
      (σ (.z (.s2Digit c n 0))).val = 1 ↔
        ∃ c' : Cell 3, σ (.x c' 0) ≠ 0 ∧ σ (.x c' 0) ≠ n.succ := by
    intro c n
    have hc := hgrid
      ⟨.iffAnyCellEqOther n,
        .z (.s2Digit c n 0) :: (allCells 3).map fun c' ↦ .x c' 0⟩ (by
      unfold gridStateConstraintsLiteralS2
      rw [List.mem_flatMap]
      refine ⟨0, List.mem_finRange _, ?_⟩
      simp only [List.mem_append, List.mem_map]
      left; right; exact ⟨(c, n), mem_allCellDigits _, rfl⟩)
    rw [eval_iffAnyCellEqOther] at hc
    simpa using hc
  let c₁ : Cell 3 := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let c₂ : Cell 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let A : SudokuGroup 3 := .row 0
  have hA1 : c₁ ∈ A.cells := by simp [A, c₁]
  have hA2 : c₂ ∈ A.cells.erase c₁ := by
    rw [Finset.mem_erase]
    exact ⟨by decide, by simp [A, c₂]⟩
  have hne12 : σ (.x c₁ 0) ≠ σ (.x c₂ 0) := by
    intro heq
    rcases hs1_at c₁ with ⟨n, hn⟩
    have hy0 : (σ (.y c₁ n 0)).val = 0 := by
      rw [hstep0 c₁ n]
      by_cases hxn : σ (.x c₁ 0) = n.succ
      · right
        have hg := hgrid
          ⟨.iffAnyEqDigit n,
            .z (.s2Group c₁ n A 0) :: (groupOtherCells 3 A c₁).map fun x ↦ .x x 0⟩ (by
          unfold gridStateConstraintsLiteralS2
          rw [List.mem_flatMap]
          refine ⟨0, List.mem_finRange _, ?_⟩
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          right; exact ⟨(c₁, n), mem_allCellDigits _, A, mem_groupsContaining.mpr hA1, rfl⟩)
        rw [eval_iffAnyEqDigit] at hg
        exact ⟨A, hA1, hg.mpr ⟨.x c₂ 0,
          List.mem_map.mpr ⟨c₂, mem_groupOtherCells.mpr hA2, rfl⟩, heq.symm.trans hxn⟩⟩
      · left
        exact (hs2d_lit c₁ n).mpr ⟨c₁, hinit0 c₁, hxn⟩
    omega
  rcases hs1_at c₁ with ⟨n, hn⟩
  have hex_other : ∃ c' : Cell 3, σ (.x c' 0) ≠ 0 ∧ σ (.x c' 0) ≠ n.succ := by
    by_cases h1 : σ (.x c₁ 0) = n.succ
    · exact ⟨c₂, hinit0 c₂, fun h2 ↦ hne12 (h1.trans h2.symm)⟩
    · exact ⟨c₁, hinit0 c₁, h1⟩
  have hy0 : (σ (.y c₁ n 0)).val = 0 :=
    (hstep0 c₁ n).mpr (Or.inl ((hs2d_lit c₁ n).mpr hex_other))
  omega

end Papers.arxiv_2005_14098
