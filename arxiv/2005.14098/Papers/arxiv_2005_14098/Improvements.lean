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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Improvements, Minimum Strategy-Solvable Sudoku, and Concrete Witnesses

This module formalizes Sections 5 and 6 of Kohei Nishikawa and Takahisa Toda,
*Exact Method for Generating Strategy-Solvable Sudoku Clues* (`arXiv:2005.14098`), together with
concrete non-degenerate $9 \times 9$ witnesses for the main theorems:

* **Section 5.1 (`main.tex:563-569`)**: Reduction of constraint size (`reducedSSCCSP`),
  eliminating step-`k ≥ 1` strategy constraints and final-state checks on clue cells `c ∈ S`
  while retaining step-`0` `eq:s1`/`eq:s2-1`/`eq:s2-2` on all cells, proved equisatisfiable
  with `sscCSP` (`reducedSSCCSP_satisfiable_iff_sscCSP`, `reducedSSCCSP_nine_equisatisfiable`).
* **Section 5.2 (`main.tex:571-598`)**: The incremental approach (`incrementalSSC`,
  Algorithm 1 ), proved sound and complete for `kMin ≤ kMax` and
  `m ^ 6 - m ^ 4 + 1 ≤ kMax` (`incrementalSSC_exact`, `incrementalSSC_nine_exact`), plus a
  concrete small-horizon (`K = 1`) incomplete satisfiable instance
  (`small_K_incomplete_csp_witness`).
* **Section 6 (`main.tex:600-622`)**: Application to the strategy-solvable minimum Sudoku
  problem (`minCluesCSP`, `minStrategySolvableClues`), proved exact for threshold testing
  (`minCluesCSP_satisfiable_iff_le_min`, `minCluesCSP_nine_satisfiable_iff_le_min`) and
  decremental search (`minStrategySolvableClues_eq_of_first_unsat`).
* **Non-degenerate $9 \times 9$ witnesses**: a 78-clue $9 \times 9$ puzzle solved in `2`
  genuine naked-single steps with a strict candidate drop `g₀ ≠ g₁`
  (`twoStepNineWitness_exists`, `twoStepNineWitness_solvable`,
  `minStrategySolvableClues_nine_le_78`), witnessing non-vacuity of `prop_bound_nine`,
  `strategySolvable_isProperSudoku`, `sscCSP_nine_satisfiable_iff`,
  `reducedSSCCSP_nine_equisatisfiable`, `incrementalSSC_nine_exact`, and `minCluesCSP`.
-/

public section

namespace Papers.arxiv_2005_14098

open Finset Cslib.Logic.PL

/-! ### Section 5.1: Reduction of Constraint Size (`main.tex:563-569`) -/

/-- Non-clue cells of the `m ^ 2 × m ^ 2` grid. -/
def nonClueCells (m : ℕ) (S : Finset (Cell m)) : List (Cell m) :=
  (allCells m).filter fun c ↦ decide (c ∉ S)

/-- Membership in `nonClueCells m S`. -/
@[simp]
theorem mem_nonClueCells {m : ℕ} {S : Finset (Cell m)} {c : Cell m} :
    c ∈ nonClueCells m S ↔ c ∉ S := by
  simp [nonClueCells]

/-- Non-clue cell-digit pairs. -/
def nonClueCellDigits (m : ℕ) (S : Finset (Cell m)) : List (Cell m × Fin (m ^ 2)) :=
  (nonClueCells m S).flatMap fun c ↦ (allDigits m).map fun n ↦ (c, n)

/-- Membership in `nonClueCellDigits m S`. -/
@[simp]
theorem mem_nonClueCellDigits {m : ℕ} {S : Finset (Cell m)} {p : Cell m × Fin (m ^ 2)} :
    p ∈ nonClueCellDigits m S ↔ p.1 ∉ S := by
  rcases p with ⟨c, n⟩
  simp [nonClueCellDigits]

/-- Step-`0` `eq:s1`, `eq:s2-1`, `eq:s2-2` constraints for ALL cells (including clue cells,
as required in `main.tex:569`). -/
def step0GridStateConstraints (m K : ℕ) : CSP (CSPRel m) (CSPVar m K) :=
  ((allCells m).map fun c ↦
      ⟨.anyTrue, (allDigits m).map fun n ↦ .y c n 0⟩) ++
  ((allCellDigits m).map fun p ↦
      ⟨.iffAnyEqOther p.2, [.z (.s2Digit p.1 p.2 0), .x p.1 0]⟩) ++
  ((allCellDigits m).flatMap fun p ↦
      (groupsContaining m p.1).map fun G ↦
        ⟨.iffAnyEqDigit p.2,
          .z (.s2Group p.1 p.2 G 0) :: (groupOtherCells m G p.1).map fun c' ↦ .x c' 0⟩)

/-- Step-`k + 1` `eq:s1`, `eq:s2-1`, `eq:s2-2` constraints restricted to non-clue cells `c ∉ S`
(`main.tex:565-569`). -/
def nonClueStepGridConstraints (m K : ℕ) (S : Finset (Cell m)) : CSP (CSPRel m) (CSPVar m K) :=
  (List.finRange K).flatMap fun k ↦
    ((nonClueCells m S).map fun c ↦
        ⟨.anyTrue, (allDigits m).map fun n ↦ .y c n k.succ⟩) ++
    ((nonClueCellDigits m S).map fun p ↦
        ⟨.iffAnyEqOther p.2, [.z (.s2Digit p.1 p.2 k.succ), .x p.1 k.succ]⟩) ++
    ((nonClueCellDigits m S).flatMap fun p ↦
        (groupsContaining m p.1).map fun G ↦
          ⟨.iffAnyEqDigit p.2,
            .z (.s2Group p.1 p.2 G k.succ) ::
              (groupOtherCells m G p.1).map fun c' ↦ .x c' k.succ⟩)

/-- Clue-cell persistence constraints `X(c, k + 1) = X(c, k)` and `Y(c, n, k + 1) = Y(c, n, k)`
replacing full transition constraints on clue cells (`main.tex:566-567`). -/
def cluePersistConstraints (m K : ℕ) (S : Finset (Cell m)) : CSP (CSPRel m) (CSPVar m K) :=
  (List.finRange K).flatMap fun k ↦
    ((allCells m).filter fun c ↦ decide (c ∈ S)).flatMap fun c ↦
      [⟨.eqVar, [.x c k.succ, .x c k.castSucc]⟩] ++
        (allDigits m).map fun n ↦ ⟨.eqVar, [.y c n k.succ, .y c n k.castSucc]⟩

/-- Reduced final-state filter constraints omitting clue cells (`main.tex:568`). -/
def reducedFinalConstraints (m K : ℕ) (S : Finset (Cell m)) : CSP (CSPRel m) (CSPVar m K) :=
  (List.finRange K).map fun k ↦
    ⟨.finalCheck (nonClueCellDigits m S).length,
      (nonClueCellDigits m S).map (fun p ↦ .y p.1 p.2 k.castSucc) ++
      (nonClueCellDigits m S).map (fun p ↦ .y p.1 p.2 k.succ) ++
      (nonClueCells m S).map (fun c ↦ .x c k.succ)⟩

/-- Section 5.1 reduced CSP (`main.tex:563-569`): eliminates step `k ≥ 1` strategy and
final-state constraints on clue cells `c ∈ S` while keeping step-`0` state-of-grid constraints
on all cells. -/
def reducedSSCCSP (m K : ℕ) (cfg : StrategyConfig) (S : Finset (Cell m)) :
    CSP (CSPRel m) (CSPVar m K) :=
  initConstraints m K S ++
  yBoolConstraints m K ++
  step0GridStateConstraints m K ++
  step0YConstraints m K ++
  nonClueStepGridConstraints m K S ++
  cluePersistConstraints m K S ++
  lockedCandDefConstraints m K cfg ++
  ((List.finRange K).flatMap fun k ↦
    (nonClueCells m S).flatMap fun c ↦
      cellStepConstraints m K cfg c k) ++
  reducedFinalConstraints m K S

/-- Every satisfying assignment of the full `sscCSP` directly satisfies `reducedSSCCSP`
(for any horizon `K`). -/
theorem eval_reducedSSCCSP_of_sscCSP {m K : ℕ} (cfg : StrategyConfig) (S : Finset (Cell m))
    (σ : CSPVar m K → Fin (m ^ 2 + 1))
    (hfull : (sscCSP m K cfg S).eval (cspSem m) σ = true) :
    (reducedSSCCSP m K cfg S).eval (cspSem m) σ = true := by
  rcases (eval_sscCSP_iff cfg S σ).mp hfull with ⟨hinit, hcore⟩
  rcases (eval_sscCoreCSP_parts cfg σ).mp hcore with
    ⟨hybool, hgrid, hstep0, hlc, hcells, hfin⟩
  rcases (eval_initConstraints_iff S σ).mp hinit with ⟨hS1, hS2⟩
  rcases extractStates_spec cfg σ hcore with ⟨hg0, hseq, _⟩
  have hI0 : IsInitialState S (extractStates cfg σ hcore 0) := by
    rw [isInitialState_iff]
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, hg0⟩
    · rw [extractStates_f]; exact hS1 c hc
    · rw [extractStates_f]; exact hS2 c hc
  have hy_le := (eval_yBoolConstraints_iff σ).mp hybool
  rcases (eval_gridStateConstraints_iff σ).mp hgrid with ⟨hs1, hs2d, hs2g⟩
  have hfin_iff := (eval_finalConstraints_iff σ).mp hfin
  have hclue_inv : ∀ c ∈ S, ∀ k : Fin K,
      σ (.x c k.succ) = σ (.x c k.castSucc) ∧
      ∀ n : Fin (m ^ 2), σ (.y c n k.succ) = σ (.y c n k.castSucc) := by
    intro c hc k
    have h1 := clue_cell_invariant_of_transitionSeq (strategyStepRel m cfg) hI0 hseq hc k.succ
    have h2 := clue_cell_invariant_of_transitionSeq (strategyStepRel m cfg) hI0 hseq hc k.castSucc
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [← extractStates_f cfg σ hcore k.succ c, ← extractStates_f cfg σ hcore k.castSucc c]
      exact h1.1.trans h2.1.symm
    have hmem : n ∈ (extractStates cfg σ hcore k.succ).g c ↔
        n ∈ (extractStates cfg σ hcore k.castSucc).g c := by
      rw [h1.2, h2.2]
    rw [mem_extractStates_g, mem_extractStates_g] at hmem
    have hle1 := hy_le c n k.succ
    have hle2 := hy_le c n k.castSucc
    exact Fin.ext (by omega)
  unfold reducedSSCCSP
  simp only [csp_eval_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hinit, hybool⟩, ?_⟩, hstep0⟩, ?_⟩, ?_⟩, hlc⟩, ?_⟩, ?_⟩
  -- `step0GridStateConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold step0GridStateConstraints at hmem
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hmem
    rcases hmem with (⟨c, _, rfl⟩ | ⟨⟨c, n⟩, _, rfl⟩) | ⟨⟨c, n⟩, _, G, hG, rfl⟩
    · rw [eval_anyTrue]
      rcases hs1 0 c with ⟨n, hn⟩
      exact ⟨.y c n 0, List.mem_map.mpr ⟨n, mem_allDigits n, rfl⟩, hn⟩
    · exact (eval_iffAnyEqOther σ n _ _).mpr (hs2d 0 c n)
    · rw [eval_iffAnyEqDigit]
      simpa using hs2g 0 c n G (mem_groupsContaining.mp hG)
  -- `nonClueStepGridConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold nonClueStepGridConstraints at hmem
    rcases List.mem_flatMap.mp hmem with ⟨k, _, hpart⟩
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hpart
    rcases hpart with (⟨c, _, rfl⟩ | ⟨⟨c, n⟩, _, rfl⟩) | ⟨⟨c, n⟩, _, G, hG, rfl⟩
    · rw [eval_anyTrue]
      rcases hs1 k.succ c with ⟨n, hn⟩
      exact ⟨.y c n k.succ, List.mem_map.mpr ⟨n, mem_allDigits n, rfl⟩, hn⟩
    · exact (eval_iffAnyEqOther σ n _ _).mpr (hs2d k.succ c n)
    · rw [eval_iffAnyEqDigit]
      simpa using hs2g k.succ c n G (mem_groupsContaining.mp hG)
  -- `cluePersistConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold cluePersistConstraints at hmem
    rcases List.mem_flatMap.mp hmem with ⟨k, _, hc1⟩
    rcases List.mem_flatMap.mp hc1 with ⟨c, hcS, hc2⟩
    have hc : c ∈ S := by simpa using hcS
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hc2
    rcases hc2 with rfl | ⟨n, _, rfl⟩
    · exact (eval_eqVar σ _ _).mpr (hclue_inv c hc k).1
    · exact (eval_eqVar σ _ _).mpr ((hclue_inv c hc k).2 n)
  -- non-clue `cellStepConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    rcases List.mem_flatMap.mp hmem with ⟨k, _, hc1⟩
    rcases List.mem_flatMap.mp hc1 with ⟨c, _, hc2⟩
    exact (csp_eval_eq_true_iff _ _ _).mp (hcells k c) constr hc2
  -- `reducedFinalConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold reducedFinalConstraints at hmem
    rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩
    simp only [Constraint.eval, List.map_append, List.map_map]
    have hlen :
        ((nonClueCellDigits m S).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length =
          ((nonClueCellDigits m S).map (σ ∘ fun p ↦ .y p.1 p.2 k.succ)).length := by simp
    have hlen_eq : (nonClueCellDigits m S).length =
        ((nonClueCellDigits m S).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length := by simp
    rw [hlen_eq, cspSem_finalCheck_append _ _ _ hlen]
    intro hlist x hx
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    apply hfin_iff k
    · intro c' n'
      by_cases hc' : c' ∈ S
      · exact ((hclue_inv c' hc' k).2 n').symm
      · rcases List.mem_iff_getElem.mp (mem_nonClueCellDigits.mpr hc' : (c', n') ∈ _) with
          ⟨idx, hlt, hget⟩
        have hcongr := congrArg (fun l ↦ l[idx]?) hlist
        simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
          Option.some.injEq, hget] at hcongr
        exact hcongr

/-- **Section 5.1 Soundness (`main.tex:563-569`)**: for `1 ≤ m` and `K ≥ m ^ 6 - m ^ 4 + 1`,
every satisfying assignment of `reducedSSCCSP m K cfg S` yields a valid strategy-solvable
initial state for clue set `S`. -/
theorem strategySolvableClues_of_reducedSSCCSP {m K : ℕ}
    (hK : m ^ 6 - m ^ 4 + 1 ≤ K) (cfg : StrategyConfig) (S : Finset (Cell m))
    (hsat : (reducedSSCCSP m K cfg S).Satisfiable (cspSem m)) :
    StrategySolvableClues (strategyStepRel m cfg) S := by
  rcases hsat with ⟨σ, heval⟩
  unfold reducedSSCCSP at heval
  simp only [csp_eval_append] at heval
  rcases (eval_initConstraints_iff S σ).mp heval.1.1.1.1.1.1.1.1 with ⟨hS1, hS2⟩
  have hy_le := (eval_yBoolConstraints_iff σ).mp heval.1.1.1.1.1.1.1.2
  have hgrid0 := (csp_eval_eq_true_iff _ _ _).mp heval.1.1.1.1.1.1.2
  have hstep0 := (eval_step0YConstraints_iff σ).mp heval.1.1.1.1.1.2
  have hgrid_nc := (csp_eval_eq_true_iff _ _ _).mp heval.1.1.1.1.2
  have hclue_p := (csp_eval_eq_true_iff _ _ _).mp heval.1.1.1.2
  have hlc_iff := (eval_lockedCandDefConstraints_iff cfg σ).mp heval.1.1.2
  have hnc_steps := (csp_eval_eq_true_iff _ _ _).mp heval.1.2
  have hrfin := (csp_eval_eq_true_iff _ _ _).mp heval.2
  -- Raw `f` and `g` extracted at every step `k : Fin (K + 1)`.
  let fOf : Fin (K + 1) → Cell m → Fin (m ^ 2 + 1) := fun k c ↦ σ (.x c k)
  let gOf : Fin (K + 1) → Cell m → Finset (Fin (m ^ 2)) :=
    fun k c ↦ Finset.univ.filter fun n : Fin (m ^ 2) ↦ (σ (.y c n k)).val = 1
  have hnotmem : ∀ (k : Fin (K + 1)) (c : Cell m) (n : Fin (m ^ 2)),
      n ∉ gOf k c ↔ (σ (.y c n k)).val = 0 := by
    intro k c n
    simp only [gOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := hy_le c n k
    omega
  -- Step-0 grid constraints.
  have hs1_0 : ∀ c : Cell m, (gOf 0 c).Nonempty := by
    intro c
    have hc := hgrid0 ⟨.anyTrue, (allDigits m).map fun n ↦ .y c n 0⟩ (by
      unfold step0GridStateConstraints
      simp only [List.mem_append, List.mem_map]
      left; left; exact ⟨c, mem_allCells c, rfl⟩)
    rw [eval_anyTrue] at hc
    rcases hc with ⟨v, hv, hval⟩
    rcases List.mem_map.mp hv with ⟨n, _, rfl⟩
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hval⟩⟩
  have hs2d_0 : ∀ (c : Cell m) (n : Fin (m ^ 2)),
      (σ (.z (.s2Digit c n 0))).val = 1 ↔ fOf 0 c ≠ 0 ∧ fOf 0 c ≠ n.succ := by
    intro c n
    have hc := hgrid0 ⟨.iffAnyEqOther n, [.z (.s2Digit c n 0), .x c 0]⟩ (by
      unfold step0GridStateConstraints
      simp only [List.mem_append, List.mem_map]
      left; right; exact ⟨(c, n), mem_allCellDigits _, rfl⟩)
    exact (eval_iffAnyEqOther σ n _ _).mp hc
  have hs2g_0 : ∀ (c : Cell m) (n : Fin (m ^ 2)) (G : SudokuGroup m), c ∈ G.cells →
      ((σ (.z (.s2Group c n G 0))).val = 1 ↔ ∃ c' ∈ G.cells.erase c, fOf 0 c' = n.succ) := by
    intro c n G hcG
    have hc := hgrid0 ⟨.iffAnyEqDigit n,
        .z (.s2Group c n G 0) :: (groupOtherCells m G c).map fun x ↦ .x x 0⟩ (by
      unfold step0GridStateConstraints
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      right; exact ⟨(c, n), mem_allCellDigits _, G, mem_groupsContaining.mpr hcG, rfl⟩)
    rw [eval_iffAnyEqDigit] at hc
    simpa [fOf] using hc
  have hs2_0 : ∀ (c : Cell m) (n : Fin (m ^ 2)), n ∉ gOf 0 c ↔ S2Antecedent (fOf 0) c n := by
    intro c n
    rw [hnotmem 0 c n, hstep0 c n, s2Antecedent_iff_groups]
    constructor
    · rintro (hd | ⟨G, hcG, hg⟩)
      · rcases (hs2d_0 c n).mp hd with ⟨h0, hne⟩
        left
        refine ⟨(fOf 0 c).pred h0, ?_, (Fin.succ_pred _ h0).symm⟩
        intro hEq; exact hne (by rw [← Fin.succ_pred (fOf 0 c) h0, hEq])
      · exact Or.inr ⟨G, hcG, (hs2g_0 c n G hcG).mp hg⟩
    · rintro (⟨n', hne, hfc⟩ | ⟨G, hcG, c', hc', hfc'⟩)
      · left
        exact (hs2d_0 c n).mpr ⟨by rw [hfc]; exact Fin.succ_ne_zero n',
          by rw [hfc]; exact fun h ↦ hne (Fin.succ_injective _ h)⟩
      · exact Or.inr ⟨G, hcG, (hs2g_0 c n G hcG).mpr ⟨c', hc', hfc'⟩⟩
  -- Clue-cell constancy across all steps `k : Fin (K + 1)`.
  have hclue_eq : ∀ c ∈ S, ∀ k : Fin (K + 1),
      fOf k c = fOf 0 c ∧ gOf k c = gOf 0 c := by
    intro c hc k
    induction k using Fin.induction with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      have hx : σ (.x c j.succ) = σ (.x c j.castSucc) := by
        have hc' := hclue_p ⟨.eqVar, [.x c j.succ, .x c j.castSucc]⟩ (by
          unfold cluePersistConstraints
          rw [List.mem_flatMap]
          refine ⟨j, List.mem_finRange j, List.mem_flatMap.mpr ⟨c, by simp [hc], ?_⟩⟩
          simp)
        exact (eval_eqVar σ _ _).mp hc'
      have hy : ∀ n : Fin (m ^ 2), σ (.y c n j.succ) = σ (.y c n j.castSucc) := by
        intro n
        have hc' := hclue_p ⟨.eqVar, [.y c n j.succ, .y c n j.castSucc]⟩ (by
          unfold cluePersistConstraints
          rw [List.mem_flatMap]
          refine ⟨j, List.mem_finRange j, List.mem_flatMap.mpr ⟨c, by simp [hc], ?_⟩⟩
          simp)
        exact (eval_eqVar σ _ _).mp hc'
      refine ⟨hx.trans ih.1, ?_⟩
      rw [← ih.2]
      ext n
      simp only [gOf, Finset.mem_filter, Finset.mem_univ, true_and, hy n]
  -- Non-clue step-`k + 1` specifications.
  have hnc_spec : ∀ (k : Fin K) (c : Cell m), c ∉ S →
      (gOf k.succ c).Nonempty ∧
      (∀ n : Fin (m ^ 2),
        fOf k.succ c = n.succ ↔
          fOf k.castSucc c = n.succ ∨
            (cfg.useNakedSingles = true ∧ NakedSingleCond (gOf k.castSucc) c n) ∨
            (cfg.useHiddenSingles = true ∧ HiddenSingleCond (gOf k.castSucc) c n)) ∧
      (∀ n : Fin (m ^ 2),
        n ∉ gOf k.succ c ↔
          n ∉ gOf k.castSucc c ∨
            S2Antecedent (fOf k.succ) c n ∨
            (cfg.useLockedCandidates = true ∧ LockedCandidateCond (gOf k.castSucc) c n)) := by
    intro k c hc
    have hs1k : (gOf k.succ c).Nonempty := by
      have hc' := hgrid_nc ⟨.anyTrue, (allDigits m).map fun n ↦ .y c n k.succ⟩ (by
        unfold nonClueStepGridConstraints
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_finRange k, ?_⟩
        simp only [List.mem_append, List.mem_map]
        left; left; exact ⟨c, mem_nonClueCells.mpr hc, rfl⟩)
      rw [eval_anyTrue] at hc'
      rcases hc' with ⟨v, hv, hval⟩
      rcases List.mem_map.mp hv with ⟨n, _, rfl⟩
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hval⟩⟩
    have hs2dk : ∀ n : Fin (m ^ 2),
        (σ (.z (.s2Digit c n k.succ))).val = 1 ↔
          σ (.x c k.succ) ≠ 0 ∧ σ (.x c k.succ) ≠ n.succ := by
      intro n
      have hc' := hgrid_nc ⟨.iffAnyEqOther n, [.z (.s2Digit c n k.succ), .x c k.succ]⟩ (by
        unfold nonClueStepGridConstraints
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_finRange k, ?_⟩
        simp only [List.mem_append, List.mem_map]
        left; right; exact ⟨(c, n), mem_nonClueCellDigits.mpr hc, rfl⟩)
      exact (eval_iffAnyEqOther σ n _ _).mp hc'
    have hs2gk : ∀ (n : Fin (m ^ 2)) (G : SudokuGroup m), c ∈ G.cells →
        ((σ (.z (.s2Group c n G k.succ))).val = 1 ↔
          ∃ c' ∈ G.cells.erase c, σ (.x c' k.succ) = n.succ) := by
      intro n G hcG
      have hc' := hgrid_nc ⟨.iffAnyEqDigit n,
          .z (.s2Group c n G k.succ) :: (groupOtherCells m G c).map fun x ↦ .x x k.succ⟩ (by
        unfold nonClueStepGridConstraints
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_finRange k, ?_⟩
        simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        right; exact ⟨(c, n), mem_nonClueCellDigits.mpr hc, G, mem_groupsContaining.mpr hcG, rfl⟩)
      rw [eval_iffAnyEqDigit] at hc'
      simpa using hc'
    have hcell_eval : (cellStepConstraints m K cfg c k).eval (cspSem m) σ = true := by
      rw [csp_eval_eq_true_iff]
      intro constr hmem
      exact hnc_steps constr (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_flatMap.mpr ⟨c, mem_nonClueCells.mpr hc, hmem⟩⟩)
    rcases eval_cellStepConstraints_spec cfg σ c k hy_le hs2dk hs2gk
      (fun hu A B n hinter ↦ hlc_iff hu k A B n hinter) hcell_eval with ⟨hxsp, hysp⟩
    exact ⟨hs1k, hxsp, hysp⟩
  -- Monotonicity of `gOf` and `fOf` across all cells.
  have hg_mono : ∀ (k : Fin K) (c : Cell m), gOf k.succ c ⊆ gOf k.castSucc c := by
    intro k c n hn
    by_cases hc : c ∈ S
    · have h1 := (hclue_eq c hc k.succ).2
      have h2 := (hclue_eq c hc k.castSucc).2
      rwa [h1, ← h2] at hn
    · by_contra hnot
      exact ((hnc_spec k c hc).2.2 n).mpr (Or.inl hnot) hn
  have hf_mono : ∀ (k : Fin K) (c : Cell m) (n : Fin (m ^ 2)),
      fOf k.castSucc c = n.succ → fOf k.succ c = n.succ := by
    intro k c n hfc
    by_cases hc : c ∈ S
    · rw [(hclue_eq c hc k.succ).1, ← (hclue_eq c hc k.castSucc).1]
      exact hfc
    · exact ((hnc_spec k c hc).2.1 n).mpr (Or.inl hfc)
  -- `gOf k` is nonempty at every cell and step.
  have hs1_all : ∀ (k : Fin (K + 1)) (c : Cell m), (gOf k c).Nonempty := by
    intro k c
    refine Fin.cases (hs1_0 c) (fun j ↦ ?_) k
    by_cases hc : c ∈ S
    · rw [(hclue_eq c hc j.succ).2]; exact hs1_0 c
    · exact (hnc_spec j c hc).1
  -- Step-`k` satisfies `S2` on every cell (clue and non-clue alike!).
  have hs2_all : ∀ (k : Fin (K + 1)) (c : Cell m) (n : Fin (m ^ 2)),
      S2Antecedent (fOf k) c n → n ∉ gOf k c := by
    intro k c n hant
    refine Fin.cases ((hs2_0 c n).mpr) (fun j ↦ ?_) k hant
    intro hantj
    by_cases hc : c ∈ S
    · rw [(hclue_eq c hc j.succ).2]
      have h0c : fOf 0 c ≠ 0 := hS1 c hc
      let d : Fin (m ^ 2) := (fOf 0 c).pred h0c
      have hfd : fOf 0 c = d.succ := (Fin.succ_pred _ h0c).symm
      have hfdj : fOf j.succ c = d.succ := (hclue_eq c hc j.succ).1.trans hfd
      by_cases hnd : n = d
      · rw [hnd] at hantj ⊢
        rw [s2Antecedent_iff] at hantj
        rcases hantj with ⟨_, hne⟩ | ⟨c', hne, hG, hfc'⟩
        · exact (hne hfdj).elim
        · by_cases hc' : c' ∈ S
          · rw [(hclue_eq c' hc' j.succ).1] at hfc'
            exact (hs2_0 c d).mpr (s2Antecedent_of_peer hne hG hfc')
          · -- Non-clue peer `c'`: `d ∉ gOf 0 c'`, so `d ∉ gOf j.succ c'`, contradicting `hfc'`.
            have hn0 : d ∉ gOf 0 c' :=
              (hs2_0 c' d).mpr (s2Antecedent_of_peer hne.symm (inSameGroup_symm hG) hfd)
            have hnj : ∀ t : Fin (K + 1), d ∉ gOf t c' := by
              intro t
              induction t using Fin.induction with
              | zero => exact hn0
              | succ r ih => exact fun hm ↦ ih (hg_mono r c' hm)
            rcases (hnc_spec j c' hc').1 with ⟨n', hn'⟩
            by_cases heq : n' = d
            · exact (hnj j.succ (heq ▸ hn')).elim
            · exact (((hnc_spec j c' hc').2.2 n').mpr
                (Or.inr (Or.inl (s2Antecedent_of_ne_digit (Ne.symm heq) hfc'))) hn').elim
      · exact (hs2_0 c n).mpr (s2Antecedent_of_ne_digit (Ne.symm hnd) hfd)
    · exact ((hnc_spec j c hc).2.2 n).mpr (Or.inr (Or.inl hantj))
  -- Assemble the genuine `GridState m` sequence `seq`.
  let seq : Fin (K + 1) → GridState m := fun k ↦
    { f := fOf k, g := gOf k, s1 := hs1_all k, s2 := hs2_all k }
  -- Candidate counts drop strictly when `g` changes, so `K ≥ m^6 - m^4 + 1` forces stuttering.
  have hex_stutter : ∃ s₀ : Fin K, (seq s₀.castSucc).g = (seq s₀.succ).g := by
    by_contra hall
    push Not at hall
    have hdrop : ∀ i : Fin (K + 1), (seq i).candidateCount + i.val ≤ (seq 0).candidateCount := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ j ih =>
        have hlt : (seq j.succ).candidateCount < (seq j.castSucc).candidateCount :=
          GridState.candidateCount_lt_of_subset_ne (hg_mono j) (hall j)
        have hval : j.succ.val = j.castSucc.val + 1 := by simp
        omega
    have hlast := hdrop (Fin.last K)
    have hlo := (seq (Fin.last K)).pow_four_le_candidateCount
    have hhi := (seq 0).candidateCount_le_pow_six
    simp only [Fin.val_last] at hlast
    omega
  rcases hex_stutter with ⟨s₀, hgs₀⟩
  -- At `s₀.succ`, `reducedFinalConstraints` forces every non-clue cell to be nonzero,
  -- and clue cells are nonzero by `hclue_eq` + `hS1`, so `seq s₀.succ` is a final state!
  have hFs₀ : IsFinalState (seq s₀.succ) := by
    rw [isFinalState_iff]
    intro c
    by_cases hc : c ∈ S
    · change fOf s₀.succ c ≠ 0
      rw [(hclue_eq c hc s₀.succ).1]
      exact hS1 c hc
    · have hfc := hrfin
        ⟨.finalCheck (nonClueCellDigits m S).length,
          (nonClueCellDigits m S).map (fun p ↦ .y p.1 p.2 s₀.castSucc) ++
          (nonClueCellDigits m S).map (fun p ↦ .y p.1 p.2 s₀.succ) ++
          (nonClueCells m S).map (fun c' ↦ .x c' s₀.succ)⟩ (by
        unfold reducedFinalConstraints
        exact List.mem_map.mpr ⟨s₀, List.mem_finRange s₀, rfl⟩)
      simp only [Constraint.eval, List.map_append, List.map_map] at hfc
      have hlen :
          ((nonClueCellDigits m S).map (σ ∘ fun p ↦ .y p.1 p.2 s₀.castSucc)).length =
            ((nonClueCellDigits m S).map (σ ∘ fun p ↦ .y p.1 p.2 s₀.succ)).length := by simp
      have hlen_eq : (nonClueCellDigits m S).length =
          ((nonClueCellDigits m S).map (σ ∘ fun p ↦ .y p.1 p.2 s₀.castSucc)).length := by simp
      rw [hlen_eq, cspSem_finalCheck_append _ _ _ hlen] at hfc
      have hlist : (nonClueCellDigits m S).map (σ ∘ fun p ↦ .y p.1 p.2 s₀.castSucc) =
          (nonClueCellDigits m S).map (σ ∘ fun p ↦ .y p.1 p.2 s₀.succ) := by
        apply List.map_congr_left
        rintro ⟨c', n'⟩ _
        dsimp only [Function.comp_apply]
        have hmem : n' ∈ gOf s₀.castSucc c' ↔ n' ∈ gOf s₀.succ c' := by
          change n' ∈ (seq s₀.castSucc).g c' ↔ n' ∈ (seq s₀.succ).g c'
          rw [hgs₀]
        simp only [gOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have h1 := hy_le c' n' s₀.castSucc
        have h2 := hy_le c' n' s₀.succ
        exact Fin.ext (by omega)
      exact hfc hlist (σ (.x c s₀.succ)) (List.mem_map.mpr ⟨c, mem_nonClueCells.mpr hc, rfl⟩)
  -- Extract the valid Sudoku matrix `M` from `seq s₀.succ`.
  let M := (seq s₀.succ).toSolutionMatrix hFs₀
  have hM : M.IsSudokuMatrixFinSq := corollary_final_state_is_sudoku_solution _ hFs₀
  have hM_mem : ∀ (t : Fin (K + 1)), t ≤ s₀.succ → ∀ c : Cell m, M c.1 c.2 ∈ gOf t c := by
    have hmono_le : ∀ {a b : Fin (K + 1)}, a ≤ b → ∀ c, gOf b c ⊆ gOf a c := by
      intro a b hab
      induction b using Fin.induction with
      | zero =>
        have ha : a = 0 := Fin.ext (Nat.le_zero.mp hab)
        subst ha; exact fun _ ↦ Subset.rfl
      | succ r ih =>
        by_cases heq : a = r.succ
        · subst heq; exact fun _ ↦ Subset.rfl
        · have hle : a ≤ r.castSucc := by
            have hlt : a.val < r.val + 1 := lt_of_le_of_ne hab (fun h ↦ heq (Fin.ext h))
            change a.val ≤ r.val; omega
          exact fun c ↦ Subset.trans (hg_mono r c) (ih hle c)
    intro t ht c
    exact hmono_le ht c
      ((seq s₀.succ).mem_g_of_f_eq_succ
        ((seq s₀.succ).toSolutionMatrix_apply hFs₀ c.1 c.2).symm)
  -- Build the valid transition sequence of length `s₀.val + 1` up to `seq s₀.succ`.
  let k' : ℕ := s₀.val + 1
  let seq' : Fin (k' + 1) → GridState m := fun i ↦ seq ⟨i.val, by omega⟩
  rw [strategySolvableClues_iff]
  refine ⟨seq' 0, (isStrategySolvable_iff _ _).mpr ⟨k', seq', rfl, ?_, ?_, ?_⟩⟩
  · rw [sudokuModel_I, Set.mem_ofPred_eq, isInitialState_iff]
    exact ⟨hS1, hS2, hs2_0⟩
  · rw [sudokuModel_F, Set.mem_ofPred_eq]
    have hEq : seq' (Fin.last k') = seq s₀.succ := congrArg seq (Fin.ext rfl)
    rw [hEq]; exact hFs₀
  · rw [sudokuModel_R, isTransitionSeq_iff]
    intro r
    let j : Fin K := ⟨r.val, by omega⟩
    have hj_le : j.castSucc ≤ s₀.succ := by
      change r.val ≤ s₀.val + 1; omega
    have h1 : seq' r.castSucc = seq j.castSucc := by simp [seq', j]
    have h2 : seq' r.succ = seq j.succ := by simp [seq', j]
    rw [h1, h2, strategyStepRel_rel_iff]
    constructor
    · intro c n
      by_cases hc : c ∈ S
      · have hfeq : fOf j.succ c = fOf j.castSucc c :=
          (hclue_eq c hc j.succ).1.trans (hclue_eq c hc j.castSucc).1.symm
        have hMc : fOf j.succ c = (M c.1 c.2).succ := by
          have hfeq_s0 : fOf j.succ c = fOf s₀.succ c :=
            (hclue_eq c hc j.succ).1.trans (hclue_eq c hc s₀.succ).1.symm
          exact hfeq_s0.trans ((seq s₀.succ).toSolutionMatrix_apply hFs₀ c.1 c.2).symm
        constructor
        · intro hf; exact Or.inl (hfeq.symm.trans hf)
        · rintro (hf | ⟨_, hns⟩ | ⟨_, hhs⟩)
          · exact hfeq.trans hf
          · have hmem : M c.1 c.2 ∈ gOf j.castSucc c := hM_mem j.castSucc hj_le c
            have hEq : M c.1 c.2 = n := by
              by_contra hne
              exact (nakedSingleCond_iff _ _ _).mp hns (M c.1 c.2) hne hmem
            change fOf j.succ c = n.succ
            rw [hMc, hEq]
          · rcases (hiddenSingleCond_iff _ _ _).mp hhs with ⟨G, hcG, hhs_g⟩
            rcases isSudokuMatrixFinSq_exists_in_group hM G n with ⟨c₀, hc₀G, hMc₀⟩
            have hc₀mem : n ∈ gOf j.castSucc c₀ := hMc₀ ▸ hM_mem j.castSucc hj_le c₀
            have hcEq : c₀ = c := by
              by_contra hne
              exact hhs_g c₀ (Finset.mem_erase.mpr ⟨hne, hc₀G⟩) hc₀mem
            change fOf j.succ c = n.succ
            rw [hMc, ← hcEq, hMc₀]
      · exact (hnc_spec j c hc).2.1 n
    · intro c n
      by_cases hc : c ∈ S
      · have hgeq : gOf j.succ c = gOf j.castSucc c :=
          (hclue_eq c hc j.succ).2.trans (hclue_eq c hc j.castSucc).2.symm
        have hMc : fOf j.succ c = (M c.1 c.2).succ :=
          ((hclue_eq c hc j.succ).1.trans (hclue_eq c hc s₀.succ).1.symm).trans
            ((seq s₀.succ).toSolutionMatrix_apply hFs₀ c.1 c.2).symm
        constructor
        · intro hnot
          left
          change n ∉ gOf j.castSucc c
          rw [← hgeq]
          exact hnot
        · rintro (hnot | hs2 | ⟨_, hlc⟩)
          · change n ∉ gOf j.succ c
            rw [hgeq]
            exact hnot
          · exact (seq j.succ).s2 c n hs2
          · rcases (lockedCandidateCond_iff _ _ _).mp hlc with ⟨A, B, _, hcBA, hlc_g⟩
            rcases isSudokuMatrixFinSq_exists_in_group hM A n with ⟨c₀, hc₀A, hMc₀⟩
            have hc₀mem : n ∈ gOf j.castSucc c₀ := hMc₀ ▸ hM_mem j.castSucc hj_le c₀
            have hc₀B : c₀ ∈ B.cells := by
              by_contra hnotB
              exact hlc_g c₀ (Finset.mem_sdiff.mpr ⟨hc₀A, hnotB⟩) hc₀mem
            rcases Finset.mem_sdiff.mp hcBA with ⟨hcB, hcnotA⟩
            have hne : c₀ ≠ c := fun h ↦ hcnotA (h ▸ hc₀A)
            have hnd : M c.1 c.2 ≠ n := fun h ↦
              isSudokuMatrixFinSq_ne_of_inSameGroup hM (inSameGroup_of_mem B hc₀B hcB) hne
                (hMc₀.trans h.symm)
            exact (seq j.succ).s2 c n (s2Antecedent_of_ne_digit hnd hMc)
      · exact (hnc_spec j c hc).2.2 n

/-- **Section 5.1 Equisatisfiability Theorem (`main.tex:563-569`)**: for `1 ≤ m` and
`K ≥ m ^ 6 - m ^ 4 + 1`, the clue-reduced CSP `reducedSSCCSP` is equisatisfiable with the
full CSP `sscCSP` (and equivalent to `StrategySolvableClues`). -/
theorem reducedSSCCSP_satisfiable_iff_sscCSP {m K : ℕ} (hm : 1 ≤ m)
    (hK : m ^ 6 - m ^ 4 + 1 ≤ K) (cfg : StrategyConfig) (S : Finset (Cell m)) :
    (reducedSSCCSP m K cfg S).Satisfiable (cspSem m) ↔
      (sscCSP m K cfg S).Satisfiable (cspSem m) := by
  constructor
  · intro hred
    exact (sscCSP_satisfiable_iff_strategySolvable hm hK cfg S).mpr
      (strategySolvableClues_of_reducedSSCCSP hK cfg S hred)
  · rintro ⟨σ, heval⟩
    exact ⟨σ, eval_reducedSSCCSP_of_sscCSP cfg S σ heval⟩

/-- Section 5.1 equisatisfiability specialized to $9 \times 9$ Sudoku (`m = 3`, `K = 649`). -/
theorem reducedSSCCSP_nine_equisatisfiable (S : Finset (Cell 3)) :
    (reducedSSCCSP 3 649 paperStrategies S).Satisfiable (cspSem 3) ↔
      (sscCSP 3 649 paperStrategies S).Satisfiable (cspSem 3) :=
  reducedSSCCSP_satisfiable_iff_sscCSP (by decide) (by decide) paperStrategies S

/-! ### Section 5.2: Incremental Approach — Algorithm 1 (, `main.tex:571-598`) -/

/-- A complete CSP solver oracle for `sscCSP m K cfg S` across step horizons `K`
(`main.tex:136`, `main.tex:586-598`). -/
structure CompleteCSPSolver (m : ℕ) (cfg : StrategyConfig) (S : Finset (Cell m)) : Type where
  /-- Returns a satisfying assignment for horizon `K`, or `none` if unsatisfiable. -/
  solve : (K : ℕ) → Option (CSPVar m K → Fin (m ^ 2 + 1))
  /-- Soundness: every returned assignment satisfies `sscCSP m K cfg S`. -/
  sound : ∀ K σ, solve K = some σ → (sscCSP m K cfg S).eval (cspSem m) σ = true
  /-- Completeness: `none` implies `sscCSP m K cfg S` is unsatisfiable. -/
  complete : ∀ K, solve K = none → ¬ (sscCSP m K cfg S).Satisfiable (cspSem m)

/-- Every `(m, cfg, S)` admits a `CompleteCSPSolver` (non-vacuity of the oracle interface). -/
theorem nonempty_completeCSPSolver (m : ℕ) (cfg : StrategyConfig) (S : Finset (Cell m)) :
    Nonempty (CompleteCSPSolver m cfg S) := by
  classical
  refine ⟨⟨fun K ↦ if h : (sscCSP m K cfg S).Satisfiable (cspSem m) then some h.choose else none,
    ?_, ?_⟩⟩
  · intro K σ h
    by_cases hsat : (sscCSP m K cfg S).Satisfiable (cspSem m)
    · simp only [hsat, ↓reduceDIte, Option.some.injEq] at h
      exact h ▸ hsat.choose_spec
    · simp [hsat] at h
  · intro K h
    by_cases hsat : (sscCSP m K cfg S).Satisfiable (cspSem m)
    · simp [hsat] at h
    · exact hsat

/-- Output of Algorithm 1 (, `main.tex:586-598`). -/
inductive IncrementalResult (m : ℕ) : Type
  /-- The clue position set is proved strategy-unsolvable (`return UNSAT`). -/
  | unsat
  /-- Strategy-solvable Sudoku clues found in the initial grid (`return Sudoku clues`). -/
  | sat (clues : Cell m → Fin (m ^ 2 + 1))
  /-- Horizon upper bound `K_max` reached without termination. -/
  | exhausted

/-- Inner loop of Algorithm 1 (, `main.tex:589-596`), iterating `K` upward
for `fuel` steps starting at `kCur`. -/
def incrementalLoop {m : ℕ} {cfg : StrategyConfig} {S : Finset (Cell m)}
    (solver : CompleteCSPSolver m cfg S) (kCur fuel : ℕ) : IncrementalResult m :=
  match fuel with
  | 0 => .exhausted
  | fuel' + 1 =>
    match solver.solve kCur with
    | none => .unsat
    | some σ =>
      if ∀ c : Cell m, σ (.x c (Fin.last kCur)) ≠ 0 then
        .sat (fun c ↦ σ (.x c 0))
      else
        incrementalLoop solver (kCur + 1) fuel'

/-- **Algorithm 1** (, `main.tex:586-598`): incremental approach for SSC over
`K = kMin, …, kMax`. -/
def incrementalSSC {m : ℕ} {cfg : StrategyConfig} {S : Finset (Cell m)}
    (solver : CompleteCSPSolver m cfg S) (kMin kMax : ℕ) : IncrementalResult m :=
  incrementalLoop solver kMin (kMax + 1 - kMin)

/-- Soundness of `.unsat` returned by `incrementalLoop`. -/
private theorem incrementalLoop_sound_unsat {m : ℕ} (hm : 1 ≤ m)
    {cfg : StrategyConfig} {S : Finset (Cell m)}
    (solver : CompleteCSPSolver m cfg S) (kCur fuel : ℕ)
    (hres : incrementalLoop solver kCur fuel = .unsat) :
    ¬ StrategySolvableClues (strategyStepRel m cfg) S := by
  induction fuel generalizing kCur with
  | zero => simp [incrementalLoop] at hres
  | succ fuel' ih =>
    unfold incrementalLoop at hres
    cases hsol : solver.solve kCur with
    | none =>
      have hunsat : ¬ (sscCSP m kCur cfg S).Satisfiable (cspSem m) :=
        solver.complete kCur hsol
      intro hcl
      let Kbig := max kCur (m ^ 6 - m ^ 4 + 1)
      have hsat_big : (sscCSP m Kbig cfg S).Satisfiable (cspSem m) :=
        (sscCSP_satisfiable_iff_strategySolvable hm (le_max_right _ _) cfg S).mpr hcl
      exact hunsat (sscCSP_satisfiable_antitone hm (le_max_left _ _) cfg S hsat_big)
    | some σ =>
      simp only [hsol] at hres
      split_ifs at hres
      exact ih (kCur + 1) hres

/-- Soundness of `.sat clues` returned by `incrementalLoop`. -/
private theorem incrementalLoop_sound_sat {m : ℕ}
    {cfg : StrategyConfig} {S : Finset (Cell m)}
    (solver : CompleteCSPSolver m cfg S) (kCur fuel : ℕ)
    {clues : Cell m → Fin (m ^ 2 + 1)}
    (hres : incrementalLoop solver kCur fuel = .sat clues) :
    ∃ q₀ : GridState m, q₀.f = clues ∧
      IsStrategySolvable (sudokuModel (strategyStepRel m cfg) S) q₀ := by
  induction fuel generalizing kCur with
  | zero => simp [incrementalLoop] at hres
  | succ fuel' ih =>
    unfold incrementalLoop at hres
    cases hsol : solver.solve kCur with
    | none => simp [hsol] at hres
    | some σ =>
      simp only [hsol] at hres
      split_ifs at hres with hcomp
      · cases hres
        have heval := solver.sound kCur σ hsol
        have hcore := ((eval_sscCSP_iff cfg S σ).mp heval).2
        refine ⟨extractStates cfg σ hcore 0,
          funext fun c ↦ extractStates_f cfg σ hcore 0 c,
          strategySolvable_of_csp_completed cfg S σ heval hcomp⟩
      · exact ih (kCur + 1) hres

/-- Termination without `.exhausted` once the horizon interval reaches `m ^ 6 - m ^ 4 + 1`. -/
private theorem incrementalLoop_ne_exhausted {m : ℕ}
    {cfg : StrategyConfig} {S : Finset (Cell m)}
    (solver : CompleteCSPSolver m cfg S) (kCur fuel : ℕ)
    (hreach : m ^ 6 - m ^ 4 + 1 < kCur + fuel) (hpos : 0 < fuel) :
    incrementalLoop solver kCur fuel ≠ .exhausted := by
  induction fuel generalizing kCur with
  | zero => omega
  | succ fuel' ih =>
    unfold incrementalLoop
    cases hsol : solver.solve kCur with
    | none => simp
    | some σ =>
      simp only
      split_ifs with hcomp
      · simp
      · by_cases hbig : m ^ 6 - m ^ 4 + 1 ≤ kCur
        · exfalso
          have heval := solver.sound kCur σ hsol
          have hcore := ((eval_sscCSP_iff cfg S σ).mp heval).2
          have hfin := final_state_of_sscCoreCSP_large_K hbig cfg σ hcore
          exact hcomp (fun c ↦ by
            rw [← extractStates_f cfg σ hcore (Fin.last kCur) c]
            exact (isFinalState_iff _).mp hfin c)
        · exact ih (kCur + 1) (by omega) (by omega)

/-- **Soundness of UNSAT for Algorithm 1 (, `main.tex:586-598`)**. -/
theorem incrementalSSC_sound_unsat {m : ℕ} (hm : 1 ≤ m)
    {cfg : StrategyConfig} {S : Finset (Cell m)}
    (solver : CompleteCSPSolver m cfg S) (kMin kMax : ℕ)
    (hres : incrementalSSC solver kMin kMax = .unsat) :
    ¬ StrategySolvableClues (strategyStepRel m cfg) S :=
  incrementalLoop_sound_unsat hm solver kMin (kMax + 1 - kMin) hres

/-- **Soundness of SAT for Algorithm 1 (, `main.tex:586-598`)**: returned
clues belong to a genuinely strategy-solvable initial state. -/
theorem incrementalSSC_sound_sat {m : ℕ}
    {cfg : StrategyConfig} {S : Finset (Cell m)}
    (solver : CompleteCSPSolver m cfg S) (kMin kMax : ℕ)
    {clues : Cell m → Fin (m ^ 2 + 1)}
    (hres : incrementalSSC solver kMin kMax = .sat clues) :
    ∃ q₀ : GridState m, q₀.f = clues ∧
      IsStrategySolvable (sudokuModel (strategyStepRel m cfg) S) q₀ :=
  incrementalLoop_sound_sat solver kMin (kMax + 1 - kMin) hres

/-- **Exactness of Algorithm 1 (, `main.tex:581-598`)**: whenever
`1 ≤ m`, `kMin ≤ kMax`, and `m ^ 6 - m ^ 4 + 1 ≤ kMax`, Algorithm 1 never exhausts and
decides `StrategySolvableClues` exactly. -/
theorem incrementalSSC_exact {m : ℕ} (hm : 1 ≤ m)
    {cfg : StrategyConfig} {S : Finset (Cell m)}
    (solver : CompleteCSPSolver m cfg S) {kMin kMax : ℕ}
    (hle : kMin ≤ kMax) (hmax : m ^ 6 - m ^ 4 + 1 ≤ kMax) :
    (StrategySolvableClues (strategyStepRel m cfg) S ↔
      ∃ clues, incrementalSSC solver kMin kMax = .sat clues) ∧
    (¬ StrategySolvableClues (strategyStepRel m cfg) S ↔
      incrementalSSC solver kMin kMax = .unsat) := by
  have hne : incrementalSSC solver kMin kMax ≠ .exhausted :=
    incrementalLoop_ne_exhausted solver kMin (kMax + 1 - kMin) (by omega) (by omega)
  constructor
  · constructor
    · intro hsol
      cases hres : incrementalSSC solver kMin kMax with
      | unsat => exact (incrementalSSC_sound_unsat hm solver kMin kMax hres hsol).elim
      | sat clues => exact ⟨clues, rfl⟩
      | exhausted => exact (hne hres).elim
    · rintro ⟨clues, hres⟩
      rcases incrementalSSC_sound_sat solver kMin kMax hres with ⟨q₀, _, hq₀⟩
      exact (strategySolvableClues_iff _ _).mpr ⟨q₀, hq₀⟩
  · constructor
    · intro hnosol
      cases hres : incrementalSSC solver kMin kMax with
      | unsat => rfl
      | sat clues =>
        rcases incrementalSSC_sound_sat solver kMin kMax hres with ⟨q₀, _, hq₀⟩
        exact (hnosol ((strategySolvableClues_iff _ _).mpr ⟨q₀, hq₀⟩)).elim
      | exhausted => exact (hne hres).elim
    · exact incrementalSSC_sound_unsat hm solver kMin kMax

/-- Specialization of Algorithm 1 exactness to $9 \times 9$ Sudoku (`K_max ≥ 649`). -/
theorem incrementalSSC_nine_exact {S : Finset (Cell 3)}
    (solver : CompleteCSPSolver 3 paperStrategies S) {kMin kMax : ℕ}
    (hle : kMin ≤ kMax) (hmax : 649 ≤ kMax) :
    (StrategySolvableClues (strategyStepRel 3 paperStrategies) S ↔
      ∃ clues, incrementalSSC solver kMin kMax = .sat clues) ∧
    (¬ StrategySolvableClues (strategyStepRel 3 paperStrategies) S ↔
      incrementalSSC solver kMin kMax = .unsat) :=
  incrementalSSC_exact (by decide) solver hle hmax

/-! ### Section 6: Application — Strategy-Solvable Minimum Sudoku (`main.tex:600-622`) -/

/-- Variable alphabet for the Section 6 minimum-clue CSP: `CSPVar m K` plus `0/1` indicator
variables `U(i, j)` for each cell (`main.tex:611`). -/
public abbrev MinCSPVar (m K : ℕ) : Type := CSPVar m K ⊕ Cell m

/-- Boolean-domain constraints `U(i, j) ∈ {0, 1}` (`main.tex:611`). -/
def uBoolConstraints (m K : ℕ) : CSP (CSPRel m) (MinCSPVar m K) :=
  (allCells m).map fun c ↦ ⟨.isBool, [.inr c]⟩

/-- Indicator linking constraints `U(i, j) = 1 ↔ X(i, j, 0) ≠ 0` (`main.tex:613`). -/
def uDefConstraints (m K : ℕ) : CSP (CSPRel m) (MinCSPVar m K) :=
  (allCells m).map fun c ↦ ⟨.iffNeZero, [.inr c, .inl (.x c 0)]⟩

/-- Cardinality constraint `∑ U(i, j) ≤ θ` (`main.tex:617`). -/
def uSumConstraint (m K θ : ℕ) : CSP (CSPRel m) (MinCSPVar m K) :=
  [⟨.sumLe θ, (allCells m).map Sum.inr⟩]

/-- Section 6 modified CSP (`main.tex:609-619`) for testing whether there exist at most `θ`
strategy-solvable Sudoku clues. -/
def minCluesCSP (m K θ : ℕ) (cfg : StrategyConfig) : CSP (CSPRel m) (MinCSPVar m K) :=
  (sscCoreCSP m K cfg).relabel Sum.inl ++
  uBoolConstraints m K ++
  uDefConstraints m K ++
  uSumConstraint m K θ

/-- The minimum number of clues of any strategy-solvable `m ^ 2 × m ^ 2` Sudoku under `cfg`
(`main.tex:601`). -/
noncomputable def minStrategySolvableClues (m : ℕ) (cfg : StrategyConfig) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Cell m), S.card = k ∧ StrategySolvableClues (strategyStepRel m cfg) S}

/-- The set of solvable clue counts is always nonempty (witnessed by `Finset.univ`). -/
theorem solvableClueCounts_nonempty (m : ℕ) (cfg : StrategyConfig) :
    {k : ℕ | ∃ S : Finset (Cell m), S.card = k ∧
      StrategySolvableClues (strategyStepRel m cfg) S}.Nonempty :=
  ⟨(Finset.univ : Finset (Cell m)).card, Finset.univ, rfl, strategySolvableClues_univ m cfg⟩

/-- Upper bound: `minStrategySolvableClues m cfg ≤ m ^ 4` (`≤ 81` for $9 \times 9$). -/
theorem minStrategySolvableClues_le_pow_four (m : ℕ) (cfg : StrategyConfig) :
    minStrategySolvableClues m cfg ≤ m ^ 4 := by
  have hmem : m ^ 4 ∈ {k : ℕ | ∃ S : Finset (Cell m), S.card = k ∧
      StrategySolvableClues (strategyStepRel m cfg) S} := by
    refine ⟨Finset.univ, ?_, strategySolvableClues_univ m cfg⟩
    simp [Fintype.card_prod, Fintype.card_fin]
    ring
  exact Nat.sInf_le hmem

/-- Lower bound: for `2 ≤ m`, at least `1` clue is required. -/
theorem one_le_minStrategySolvableClues {m : ℕ} (hm : 2 ≤ m) (cfg : StrategyConfig) :
    1 ≤ minStrategySolvableClues m cfg := by
  have hne := solvableClueCounts_nonempty m cfg
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨S, hcard, hsol⟩
  by_contra hlt
  have h0 : S.card = 0 := by
    rw [hcard]
    unfold minStrategySolvableClues at hlt
    omega
  have hEmpty : S = ∅ := Finset.card_eq_zero.mp h0
  rw [hEmpty] at hsol
  exact not_strategySolvableClues_empty hm cfg hsol

/-- Helper: sum of `0/1` indicators over `allCells m` equals the cardinality of the set of
cells where the indicator is `1`. -/
private theorem sum_allCells_indicator {m : ℕ} (u : Cell m → Fin (m ^ 2 + 1))
    (hbool : ∀ c : Cell m, (u c).val ≤ 1) :
    ((allCells m).map fun c ↦ (u c).val).sum =
      (Finset.univ.filter fun c : Cell m ↦ (u c).val = 1).card := by
  have hnodup : (allCells m).Nodup := nodup_allCells m
  have htoFinset : (allCells m).toFinset = Finset.univ := by
    ext c; simp
  have hsum : ((allCells m).map fun c ↦ (u c).val).sum =
      ∑ c ∈ (allCells m).toFinset, (u c).val :=
    (List.sum_toFinset _ hnodup).symm
  rw [hsum, htoFinset, Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hle := hbool c
  by_cases h1 : (u c).val = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]; omega

/-- **Section 6 Exact Characterization Theorem (`main.tex:609-620`)**: for `1 ≤ m` and
`K ≥ m ^ 6 - m ^ 4 + 1`, `minCluesCSP m K θ cfg` is satisfiable iff there exists a clue
position set `S` of size `≤ θ` that is strategy-solvable. -/
theorem minCluesCSP_satisfiable_iff {m K θ : ℕ} (hm : 1 ≤ m)
    (hK : m ^ 6 - m ^ 4 + 1 ≤ K) (cfg : StrategyConfig) :
    (minCluesCSP m K θ cfg).Satisfiable (cspSem m) ↔
      ∃ S : Finset (Cell m), S.card ≤ θ ∧ StrategySolvableClues (strategyStepRel m cfg) S := by
  constructor
  · rintro ⟨τ, heval⟩
    unfold minCluesCSP at heval
    simp only [csp_eval_append, CSP.eval_relabel] at heval
    have hcore : (sscCoreCSP m K cfg).eval (cspSem m) (τ ∘ Sum.inl) = true := heval.1.1.1
    have hubool := (csp_eval_eq_true_iff _ _ _).mp heval.1.1.2
    have hudef := (csp_eval_eq_true_iff _ _ _).mp heval.1.2
    have husum := (csp_eval_eq_true_iff _ _ _).mp heval.2
    have hu_le : ∀ c : Cell m, (τ (.inr c)).val ≤ 1 := fun c ↦
      (eval_isBool τ _).mp (hubool _ (List.mem_map.mpr ⟨c, mem_allCells c, rfl⟩))
    have hu_iff : ∀ c : Cell m, (τ (.inr c)).val = 1 ↔ τ (.inl (.x c 0)) ≠ 0 := fun c ↦
      (eval_iffNeZero τ _ _).mp (hudef _ (List.mem_map.mpr ⟨c, mem_allCells c, rfl⟩))
    have hsum_le : ((allCells m).map fun c ↦ (τ (.inr c)).val).sum ≤ θ := by
      have hc := (eval_sumLe τ θ _).mp (husum _ (List.mem_singleton.mpr rfl))
      simpa [List.map_map, Function.comp_def] using hc
    let S : Finset (Cell m) := Finset.univ.filter fun c : Cell m ↦ (τ (.inr c)).val = 1
    have hScard : S.card ≤ θ := by
      rw [← sum_allCells_indicator (fun c ↦ τ (.inr c)) hu_le]
      exact hsum_le
    refine ⟨S, hScard, ?_⟩
    rw [← sscCSP_satisfiable_iff_strategySolvable hm hK cfg S]
    refine ⟨τ ∘ Sum.inl, (eval_sscCSP_iff cfg S _).mpr ⟨?_, hcore⟩⟩
    rw [eval_initConstraints_iff]
    constructor
    · intro c hc
      have h1 : (τ (.inr c)).val = 1 := (Finset.mem_filter.mp hc).2
      exact (hu_iff c).mp h1
    · intro c hc
      by_contra hne
      have h1 : (τ (.inr c)).val = 1 := (hu_iff c).mpr hne
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1⟩)
  · rintro ⟨S, hScard, hsol⟩
    rcases (sscCSP_satisfiable_iff_strategySolvable hm hK cfg S).mpr hsol with ⟨σ, heval⟩
    rcases (eval_sscCSP_iff cfg S σ).mp heval with ⟨hinit, hcore⟩
    rcases (eval_initConstraints_iff S σ).mp hinit with ⟨hS1, hS2⟩
    let τ : MinCSPVar m K → Fin (m ^ 2 + 1) :=
      Sum.elim σ (fun c ↦ boolToFin hm (decide (c ∈ S)))
    refine ⟨τ, ?_⟩
    unfold minCluesCSP
    simp only [csp_eval_append, CSP.eval_relabel]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have hcomp : τ ∘ Sum.inl = σ := funext fun _ ↦ rfl
      rw [hcomp]; exact hcore
    · rw [csp_eval_eq_true_iff]
      intro constr hmem
      rcases List.mem_map.mp hmem with ⟨c, _, rfl⟩
      exact (eval_isBool τ _).mpr (boolToFin_val_le_one hm _)
    · rw [csp_eval_eq_true_iff]
      intro constr hmem
      rcases List.mem_map.mp hmem with ⟨c, _, rfl⟩
      rw [eval_iffNeZero]
      simp only [τ, Sum.elim_inr, Sum.elim_inl, boolToFin_val_eq_one_iff, decide_eq_true_eq]
      exact ⟨hS1 c, fun hne ↦ by by_contra hnot; exact hne (hS2 c hnot)⟩
    · rw [csp_eval_eq_true_iff]
      intro constr hmem
      rcases List.mem_singleton.mp hmem with rfl
      rw [eval_sumLe]
      simp only [List.map_map, Function.comp_def, τ, Sum.elim_inr]
      rw [sum_allCells_indicator (fun c ↦ boolToFin hm (decide (c ∈ S)))
        (fun c ↦ boolToFin_val_le_one hm _)]
      have hfilt : (Finset.univ.filter fun c : Cell m ↦
          (boolToFin hm (decide (c ∈ S))).val = 1) = S := by
        ext c; simp
      rw [hfilt]
      exact hScard

/-- **Threshold Monotonicity (`main.tex:621`)**: `minCluesCSP m K θ cfg` is satisfiable iff
`minStrategySolvableClues m cfg ≤ θ`. -/
theorem minCluesCSP_satisfiable_iff_le_min {m K θ : ℕ} (hm : 1 ≤ m)
    (hK : m ^ 6 - m ^ 4 + 1 ≤ K) (cfg : StrategyConfig) :
    (minCluesCSP m K θ cfg).Satisfiable (cspSem m) ↔
      minStrategySolvableClues m cfg ≤ θ := by
  rw [minCluesCSP_satisfiable_iff hm hK cfg]
  constructor
  · rintro ⟨S, hScard, hsol⟩
    have hle : minStrategySolvableClues m cfg ≤ S.card :=
      Nat.sInf_le ⟨S, rfl, hsol⟩
    exact le_trans hle hScard
  · intro hle
    rcases Nat.sInf_mem (solvableClueCounts_nonempty m cfg) with ⟨S, hcard, hsol⟩
    exact ⟨S, hcard.symm ▸ hle, hsol⟩

/-- Specialization of `minCluesCSP_satisfiable_iff_le_min` to $9 \times 9$ Sudoku
(`m = 3`, `K = 649`). -/
theorem minCluesCSP_nine_satisfiable_iff_le_min (θ : ℕ) :
    (minCluesCSP 3 649 θ paperStrategies).Satisfiable (cspSem 3) ↔
      minStrategySolvableClues 3 paperStrategies ≤ θ :=
  minCluesCSP_satisfiable_iff_le_min (by decide) (by decide) paperStrategies

/-- **Decreasing-$\theta$ Search Correctness (`main.tex:621`)**: when decreasing `θ` one by
one, the first threshold `θ` where `minCluesCSP m K θ cfg` becomes unsatisfiable identifies
`minStrategySolvableClues m cfg = θ + 1`. -/
theorem minStrategySolvableClues_eq_of_first_unsat {m K θ : ℕ} (hm : 1 ≤ m)
    (hK : m ^ 6 - m ^ 4 + 1 ≤ K) (cfg : StrategyConfig)
    (hsat : (minCluesCSP m K (θ + 1) cfg).Satisfiable (cspSem m))
    (hunsat : ¬ (minCluesCSP m K θ cfg).Satisfiable (cspSem m)) :
    minStrategySolvableClues m cfg = θ + 1 := by
  have hle : minStrategySolvableClues m cfg ≤ θ + 1 :=
    (minCluesCSP_satisfiable_iff_le_min hm hK cfg).mp hsat
  have hgt : ¬ minStrategySolvableClues m cfg ≤ θ :=
    fun h ↦ hunsat ((minCluesCSP_satisfiable_iff_le_min hm hK cfg).mpr h)
  omega

/-! ### Non-Degenerate $9 \times 9$ Witnesses & Small-`K` Incomplete Model (`main.tex:574-579`) -/

/-- A concrete 78-clue $9 \times 9$ clue-position set obtained from `flatCyclicSudokuMatrix 3`
by removing three cells `(0, 0)`, `(0, 1)`, and `(3, 0)`. -/
def witnessClueSetNine : Finset (Cell 3) :=
  ((Finset.univ.erase (⟨0, by decide⟩, ⟨0, by decide⟩)).erase
    (⟨0, by decide⟩, ⟨1, by decide⟩)).erase (⟨3, by decide⟩, ⟨0, by decide⟩)

/-- `witnessClueSetNine` has cardinality `78` (three empty cells in a $9 \times 9$ grid). -/
theorem card_witnessClueSetNine : witnessClueSetNine.card = 78 := by
  unfold witnessClueSetNine
  have h1 : (⟨0, by decide⟩, ⟨1, by decide⟩) ∈
      (Finset.univ : Finset (Cell 3)).erase (⟨0, by decide⟩, ⟨0, by decide⟩) := by
    rw [Finset.mem_erase]
    exact ⟨by decide, Finset.mem_univ _⟩
  have h2 : (⟨3, by decide⟩, ⟨0, by decide⟩) ∈
      ((Finset.univ : Finset (Cell 3)).erase (⟨0, by decide⟩, ⟨0, by decide⟩)).erase
        (⟨0, by decide⟩, ⟨1, by decide⟩) := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨by decide, by decide, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  have huniv : (Finset.univ : Finset (Cell 3)).card = 81 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  omega

/-- Helper evaluating entries of `flatCyclicSudokuMatrix 3` at our three witness cells. -/
private theorem flatCyclic_three_witness_entries :
    flatCyclicSudokuMatrix 3 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    flatCyclicSudokuMatrix 3 ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
    flatCyclicSudokuMatrix 3 ⟨3, by decide⟩ ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
  have hM := flatCyclicSudokuMatrix_apply 3
  have heq0 : (Matrix.sudokuBlockEquiv 3).symm ⟨0, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩) :=
    (Matrix.sudokuBlockEquiv 3).symm_apply_eq.mpr
      (Fin.ext (by rw [Matrix.sudokuBlockEquiv_apply_val]; rfl))
  have heq1 : (Matrix.sudokuBlockEquiv 3).symm ⟨1, by decide⟩ = (⟨0, by decide⟩, ⟨1, by decide⟩) :=
    (Matrix.sudokuBlockEquiv 3).symm_apply_eq.mpr
      (Fin.ext (by rw [Matrix.sudokuBlockEquiv_apply_val]; rfl))
  have heq3 : (Matrix.sudokuBlockEquiv 3).symm ⟨3, by decide⟩ = (⟨1, by decide⟩, ⟨0, by decide⟩) :=
    (Matrix.sudokuBlockEquiv 3).symm_apply_eq.mpr
      (Fin.ext (by rw [Matrix.sudokuBlockEquiv_apply_val]; rfl))
  refine ⟨?_, ?_, ?_⟩
  · rw [hM, heq0, Matrix.cyclicSudokuMatrix_apply]
    exact Fin.ext (by rw [Matrix.sudokuBlockEquiv_apply_val]; rfl)
  · rw [hM, heq0, heq1, Matrix.cyclicSudokuMatrix_apply]
    exact Fin.ext (by rw [Matrix.sudokuBlockEquiv_apply_val]; rfl)
  · rw [hM, heq3, heq0, Matrix.cyclicSudokuMatrix_apply]
    exact Fin.ext (by rw [Matrix.sudokuBlockEquiv_apply_val]; rfl)

/-- **Non-degenerate 2-step $9 \times 9$ witness**: starting from `witnessClueSetNine` (78 clues
from `flatCyclicSudokuMatrix 3`), the initial grid `q₀` is solved under `nakedSinglesOnly` in
exactly `2` steps `q₀ → q₁ → q₂`, with a **strict candidate drop** `q₀.g ≠ q₁.g`,
`¬ IsFinalState q₀`, `¬ IsFinalState q₁`, and `IsFinalState q₂`. -/
theorem twoStepNineWitness_exists :
    ∃ (seq : Fin 3 → GridState 3),
      IsInitialState witnessClueSetNine (seq 0) ∧
      IsTransitionSeq (strategyStepRel 3 nakedSinglesOnly) 2 seq ∧
      (seq 0).g ≠ (seq 1).g ∧
      ¬ IsFinalState (seq 0) ∧
      (seq 1).f (⟨0, by decide⟩, ⟨0, by decide⟩) = 0 ∧
      ¬ IsFinalState (seq 1) ∧
      IsFinalState (seq 2) := by
  let M := flatCyclicSudokuMatrix 3
  have hM : M.IsSudokuMatrixFinSq := isSudokuMatrixFinSq_flatCyclicSudokuMatrix 3
  let c00 : Cell 3 := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let c01 : Cell 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let c30 : Cell 3 := (⟨3, by decide⟩, ⟨0, by decide⟩)
  let d0 : Fin 9 := ⟨0, by decide⟩
  let d1 : Fin 9 := ⟨1, by decide⟩
  have hEnt := flatCyclic_three_witness_entries
  have hM00 : M c00.1 c00.2 = d0 := hEnt.1
  have hM01 : M c01.1 c01.2 = d1 := hEnt.2.1
  have hM30 : M c30.1 c30.2 = d1 := hEnt.2.2
  have hc00_not : c00 ∉ witnessClueSetNine := by simp [witnessClueSetNine, c00]
  have hc01_not : c01 ∉ witnessClueSetNine := by simp [witnessClueSetNine, c01]
  have hc30_not : c30 ∉ witnessClueSetNine := by simp [witnessClueSetNine, c30]
  have hmem_S_iff : ∀ c : Cell 3, c ∈ witnessClueSetNine ↔ c ≠ c00 ∧ c ≠ c01 ∧ c ≠ c30 := by
    intro c
    simp only [witnessClueSetNine, Finset.mem_erase, Finset.mem_univ, and_true, c00, c01, c30]
    tauto
  let S₁ : Finset (Cell 3) := Finset.univ.erase c00
  let q₀ := initialStateOfMatrix M hM witnessClueSetNine
  let q₁ := initialStateOfMatrix M hM S₁
  let q₂ := gridStateOfSudokuMatrix M hM
  -- Key candidate facts at `q₀`:
  -- 1. `d1 ∈ q₀.g c00` (so `c00` has at least two candidates `d0` and `d1`, NOT a naked single!).
  have hd1_in_q0 : d1 ∈ q₀.g c00 := by
    rw [mem_initialStateOfMatrix_g]
    intro hant
    rw [s2Antecedent_iff] at hant
    rcases hant with ⟨h0, _⟩ | ⟨c', hne, hG, hfc'⟩
    · simp [hc00_not] at h0
    · by_cases hc'S : c' ∈ witnessClueSetNine
      · simp only [initialStateOfMatrix_f, hc'S, ↓reduceIte] at hfc'
        have hMc' : M c'.1 c'.2 = d1 := Fin.succ_injective _ hfc'
        rw [inSameGroup_iff] at hG
        rcases hG with hr | hc | ⟨hb1, hb2⟩
        · -- Same row as `c00` (row 0): unique `d1` is `c01 ∉ S`.
          have hEq : c' = c01 := by
            have hcol : c'.2 = c01.2 := hM.row_injective c'.1 (by
              have hr01 : c'.1 = c01.1 := hr.symm
              rw [hMc', hr01, ← hM01])
            exact Prod.ext hr.symm hcol
          exact hc01_not (hEq ▸ hc'S)
        · -- Same col as `c00` (col 0): unique `d1` is `c30 ∉ S`.
          have hEq : c' = c30 := by
            have hrow : c'.1 = c30.1 := hM.col_injective c'.2 (by
              change M c'.1 c'.2 = M c30.1 c'.2
              have hc30 : c'.2 = c30.2 := hc.symm
              rw [hMc', hc30, ← hM30])
            exact Prod.ext hrow hc.symm
          exact hc30_not (hEq ▸ hc'S)
        · -- Same block `(0, 0)` as `c00`: unique `d1` is `c01 ∉ S` (both in block `(0,0)`).
          have hG01 : InSameGroup c' c01 := by
            rw [inSameGroup_iff]
            right; right
            have h01_1 : c01.1.val / 3 = c00.1.val / 3 := by decide
            have h01_2 : c01.2.val / 3 = c00.2.val / 3 := by decide
            exact ⟨hb1.symm.trans h01_1.symm, hb2.symm.trans h01_2.symm⟩
          have hEq : c' = c01 := by
            by_contra hne01
            exact isSudokuMatrixFinSq_ne_of_inSameGroup hM hG01 hne01 (hMc'.trans hM01.symm)
          exact hc01_not (hEq ▸ hc'S)
      · simp only [initialStateOfMatrix_f, hc'S, ↓reduceIte] at hfc'
        exact Fin.succ_ne_zero d1 hfc'.symm
  -- 2. `d0 ∈ q₀.g c00`.
  have hcon0 : ConsistentWithSolution M q₀ :=
    consistentWithSolution_of_isInitialState hM
      (isInitialState_initialStateOfMatrix M hM witnessClueSetNine)
      (extendsPartialGrid_initialStateOfMatrix M hM witnessClueSetNine)
  have hd0_in_q0 : d0 ∈ q₀.g c00 := hM00 ▸ hcon0.mem_g c00
  -- 3. `NakedSingleCond q₀.g c01 d1` (col 1 has all 8 other digits placed in `witnessClueSetNine`).
  have hns_c01 : NakedSingleCond q₀.g c01 d1 := by
    rw [nakedSingleCond_iff]
    intro n' hne
    rw [mem_initialStateOfMatrix_g, not_not]
    rcases isSudokuMatrixFinSq_exists_in_group hM (.col c01.2) n' with ⟨c', hc'G, hMc'⟩
    have hc'col : c'.2 = c01.2 := (SudokuGroup.mem_cells_col _ _).mp hc'G
    have hne_c01 : c' ≠ c01 := fun h ↦ hne (hMc'.symm.trans (by rw [h, hM01]))
    have hc'S : c' ∈ witnessClueSetNine := by
      rw [hmem_S_iff]
      refine ⟨fun h ↦ by have := congrArg Prod.snd h; simp [c00, c01] at hc'col this; omega,
        hne_c01,
        fun h ↦ by have := congrArg Prod.snd h; simp [c30, c01] at hc'col this; omega⟩
    exact s2Antecedent_of_peer hne_c01 (inSameGroup_of_mem (.col c01.2) (by simp) hc'G)
      (by simp [hc'S, hMc'])
  -- 4. `NakedSingleCond q₀.g c30 d1` (row 3 has all 8 other digits placed in `witnessClueSetNine`).
  have hns_c30 : NakedSingleCond q₀.g c30 d1 := by
    rw [nakedSingleCond_iff]
    intro n' hne
    rw [mem_initialStateOfMatrix_g, not_not]
    rcases isSudokuMatrixFinSq_exists_in_group hM (.row c30.1) n' with ⟨c', hc'G, hMc'⟩
    have hc'row : c'.1 = c30.1 := (SudokuGroup.mem_cells_row _ _).mp hc'G
    have hne_c30 : c' ≠ c30 := fun h ↦ hne (hMc'.symm.trans (by rw [h, hM30]))
    have hc'S : c' ∈ witnessClueSetNine := by
      rw [hmem_S_iff]
      refine ⟨fun h ↦ by have := congrArg Prod.fst h; simp [c00, c30] at hc'row this; omega,
        fun h ↦ by have := congrArg Prod.fst h; simp [c01, c30] at hc'row this; omega,
        hne_c30⟩
    exact s2Antecedent_of_peer hne_c30 (inSameGroup_of_mem (.row c30.1) (by simp) hc'G)
      (by simp [hc'S, hMc'])
  -- 5. `d1 ∉ q₁.g c00` (eliminated by `c01` in `S₁`), and `NakedSingleCond q₁.g c00 d0`.
  have hns_c00_q1 : NakedSingleCond q₁.g c00 d0 := by
    rw [nakedSingleCond_iff]
    intro n' hne
    rw [mem_initialStateOfMatrix_g, not_not]
    rcases isSudokuMatrixFinSq_exists_in_group hM (.row c00.1) n' with ⟨c', hc'G, hMc'⟩
    have hne_c00 : c' ≠ c00 := fun h ↦ hne (hMc'.symm.trans (by rw [h, hM00]))
    have hc'S1 : c' ∈ S₁ := Finset.mem_erase.mpr ⟨hne_c00, Finset.mem_univ c'⟩
    exact s2Antecedent_of_peer hne_c00 (inSameGroup_of_mem (.row c00.1) (by simp) hc'G)
      (by simp [hc'S1, hMc'])
  have hd1_not_q1 : d1 ∉ q₁.g c00 := (nakedSingleCond_iff _ _ _).mp hns_c00_q1 d1 (by decide)
  -- Transition 0 → 1: `q₀ R q₁`.
  have hrel01 : (strategyStepRel 3 nakedSinglesOnly).rel q₀ q₁ := by
    rw [strategyStepRel_rel_iff]
    constructor
    · intro c n
      simp only [nakedSinglesOnly_useNakedSingles, nakedSinglesOnly_useHiddenSingles, true_and,
        Bool.false_eq_true, false_and, or_false]
      by_cases hc0 : c = c00
      · subst hc0
        have hnot1 : q₁.f c00 ≠ n.succ := by
          simp only [q₁, initialStateOfMatrix_f, S₁, Finset.mem_erase, ne_eq, not_true_eq_false,
            false_and, ↓reduceIte]
          exact (Fin.succ_ne_zero n).symm
        have hnot0 : q₀.f c00 ≠ n.succ := by
          simp only [q₀, initialStateOfMatrix_f, hc00_not, ↓reduceIte]
          exact (Fin.succ_ne_zero n).symm
        have hnotns : ¬ NakedSingleCond q₀.g c00 n := by
          intro hns
          by_cases hnd : n = d0
          · exact (nakedSingleCond_iff _ _ _).mp hns d1 (by rw [hnd]; decide) hd1_in_q0
          · exact (nakedSingleCond_iff _ _ _).mp hns d0 (Ne.symm hnd) hd0_in_q0
        tauto
      · by_cases hc1 : c = c01
        · subst hc1
          have hf1 : q₁.f c01 = d1.succ := by
            have hc01_S1 : c01 ∈ S₁ := Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c01⟩
            simp only [q₁, initialStateOfMatrix_f, hc01_S1, ↓reduceIte, hM01]
          constructor
          · intro hf
            have hEq : n = d1 := Fin.succ_injective _ (hf.symm.trans hf1)
            exact Or.inr (hEq ▸ hns_c01)
          · rintro (hf0 | hns)
            · simp only [q₀, initialStateOfMatrix_f, hc01_not, ↓reduceIte] at hf0
              exact (Fin.succ_ne_zero n hf0.symm).elim
            · have hEq : n = d1 := by
                by_contra hne
                exact (nakedSingleCond_iff _ _ _).mp hns d1 (Ne.symm hne) (hM01 ▸ hcon0.mem_g c01)
              rw [hf1, hEq]
        · by_cases hc3 : c = c30
          · subst hc3
            have hf1 : q₁.f c30 = d1.succ := by
              have hc30_S1 : c30 ∈ S₁ := Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c30⟩
              simp only [q₁, initialStateOfMatrix_f, hc30_S1, ↓reduceIte, hM30]
            constructor
            · intro hf
              have hEq : n = d1 := Fin.succ_injective _ (hf.symm.trans hf1)
              exact Or.inr (hEq ▸ hns_c30)
            · rintro (hf0 | hns)
              · simp only [q₀, initialStateOfMatrix_f, hc30_not, ↓reduceIte] at hf0
                exact (Fin.succ_ne_zero n hf0.symm).elim
              · have hEq : n = d1 := by
                  by_contra hne
                  exact (nakedSingleCond_iff _ _ _).mp hns d1 (Ne.symm hne)
                    (hM30 ▸ hcon0.mem_g c30)
                rw [hf1, hEq]
          · have hcS : c ∈ witnessClueSetNine := (hmem_S_iff c).mpr ⟨hc0, hc1, hc3⟩
            have hcS1 : c ∈ S₁ := Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩
            have hf0 : q₀.f c = (M c.1 c.2).succ := by simp [q₀, hcS]
            have hf1 : q₁.f c = (M c.1 c.2).succ := by simp [q₁, hcS1]
            constructor
            · intro hf; exact Or.inl (hf0.trans (hf1.symm.trans hf))
            · rintro (hf | hns)
              · exact hf1.trans (hf0.symm.trans hf)
              · have hEq : M c.1 c.2 = n := by
                  by_contra hne
                  exact (nakedSingleCond_iff _ _ _).mp hns (M c.1 c.2) hne
                    (q₀.mem_g_of_f_eq_succ hf0)
                rw [hf1, hEq]
    · intro c n
      simp only [nakedSinglesOnly_useLockedCandidates, Bool.false_eq_true, false_and, or_false]
      rw [mem_initialStateOfMatrix_g, mem_initialStateOfMatrix_g, not_not, not_not]
      constructor
      · intro h1; exact Or.inr h1
      · rintro (h0 | h1)
        · rw [s2Antecedent_iff] at h0 ⊢
          rcases h0 with ⟨h0f, hne⟩ | ⟨c', hne, hG, hfc'⟩
          · left
            have hcS : c ∈ witnessClueSetNine := by
              by_contra hnot; simp [hnot] at h0f
            have hcS1 : c ∈ S₁ :=
              Finset.mem_erase.mpr ⟨((hmem_S_iff c).mp hcS).1, Finset.mem_univ c⟩
            have hEq : q₁.f c = q₀.f c := by simp [q₁, q₀, hcS, hcS1]
            rw [hEq]; exact ⟨h0f, hne⟩
          · right
            have hc'S : c' ∈ witnessClueSetNine := by
              by_contra hnot
              simp only [initialStateOfMatrix_f, hnot, ↓reduceIte] at hfc'
              exact Fin.succ_ne_zero n hfc'.symm
            have hc'S1 : c' ∈ S₁ :=
              Finset.mem_erase.mpr ⟨((hmem_S_iff c').mp hc'S).1, Finset.mem_univ c'⟩
            have hEq : q₁.f c' = q₀.f c' := by simp [q₁, q₀, hc'S, hc'S1]
            exact ⟨c', hne, hG, hEq.trans hfc'⟩
        · exact h1
  -- Transition 1 → 2: `q₁ R q₂`.
  have hcon1 : ConsistentWithSolution M q₁ :=
    consistentWithSolution_of_isInitialState hM
      (isInitialState_initialStateOfMatrix M hM S₁)
      (extendsPartialGrid_initialStateOfMatrix M hM S₁)
  have hrel12 : (strategyStepRel 3 nakedSinglesOnly).rel q₁ q₂ := by
    rw [strategyStepRel_rel_iff]
    constructor
    · intro c n
      simp only [nakedSinglesOnly_useNakedSingles, nakedSinglesOnly_useHiddenSingles, true_and,
        Bool.false_eq_true, false_and, or_false]
      by_cases hc0 : c = c00
      · subst hc0
        have hf2 : q₂.f c00 = d0.succ := by simp [q₂, hM00]
        constructor
        · intro hf
          have hEq : n = d0 := Fin.succ_injective _ (hf.symm.trans hf2)
          exact Or.inr (hEq ▸ hns_c00_q1)
        · rintro (hf1 | hns)
          · simp only [q₁, initialStateOfMatrix_f, S₁, Finset.mem_erase, ne_eq, not_true_eq_false,
              false_and, ↓reduceIte] at hf1
            exact (Fin.succ_ne_zero n hf1.symm).elim
          · have hEq : n = d0 := by
              by_contra hne
              exact (nakedSingleCond_iff _ _ _).mp hns d0 (Ne.symm hne) (hM00 ▸ hcon1.mem_g c00)
            rw [hf2, hEq]
      · have hcS1 : c ∈ S₁ := Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩
        have hf1 : q₁.f c = (M c.1 c.2).succ := by simp [q₁, hcS1]
        have hf2 : q₂.f c = (M c.1 c.2).succ := by simp [q₂]
        constructor
        · intro hf; exact Or.inl (hf1.trans (hf2.symm.trans hf))
        · rintro (hf | hns)
          · exact hf2.trans (hf1.symm.trans hf)
          · have hEq : M c.1 c.2 = n := by
              by_contra hne
              exact (nakedSingleCond_iff _ _ _).mp hns (M c.1 c.2) hne (q₁.mem_g_of_f_eq_succ hf1)
            rw [hf2, hEq]
    · intro c n
      simp only [nakedSinglesOnly_useLockedCandidates, Bool.false_eq_true, false_and, or_false]
      have hI2 := (isInitialState_iff _ _).mp (isInitialState_univ_gridStateOfSudokuMatrix M hM)
      constructor
      · intro hnot
        exact Or.inr ((hI2.2.2 c n).mp hnot)
      · rintro (hnot1 | hs2)
        · rw [mem_initialStateOfMatrix_g, not_not, s2Antecedent_iff] at hnot1
          apply q₂.s2 c n
          rw [s2Antecedent_iff]
          rcases hnot1 with ⟨h0f, hne⟩ | ⟨c', hne, hG, hfc'⟩
          · have hcS1 : c ∈ S₁ := by by_contra hnot; simp [hnot] at h0f
            have hEq : q₂.f c = q₁.f c := by simp [q₂, q₁, hcS1]
            exact Or.inl (hEq ▸ ⟨h0f, hne⟩)
          · have hc'S1 : c' ∈ S₁ := by
              by_contra hnot
              simp only [initialStateOfMatrix_f, hnot, ↓reduceIte] at hfc'
              exact Fin.succ_ne_zero n hfc'.symm
            have hEq : q₂.f c' = q₁.f c' := by simp [q₂, q₁, hc'S1]
            exact Or.inr ⟨c', hne, hG, hEq.trans hfc'⟩
        · exact q₂.s2 c n hs2
  let seq : Fin 3 → GridState 3 := ![q₀, q₁, q₂]
  refine ⟨seq, isInitialState_initialStateOfMatrix M hM witnessClueSetNine, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTransitionSeq_iff]
    intro s
    fin_cases s
    · exact hrel01
    · exact hrel12
  · intro hgEq
    have hmem : d1 ∈ q₁.g c00 := by
      change d1 ∈ (seq 1).g c00
      rw [← hgEq]
      exact hd1_in_q0
    exact hd1_not_q1 hmem
  · intro hF0
    exact ((isFinalState_iff _).mp hF0 c00) (by simp [seq, q₀, hc00_not])
  · simp [seq, q₁, S₁, c00]
  · intro hF1
    exact ((isFinalState_iff _).mp hF1 c00) (by simp [seq, q₁, S₁])
  · exact isFinalState_gridStateOfSudokuMatrix M hM

/-- `witnessClueSetNine` (78 clues in $9 \times 9$) is genuinely strategy-solvable under
`nakedSinglesOnly`. -/
theorem twoStepNineWitness_solvable :
    StrategySolvableClues (strategyStepRel 3 nakedSinglesOnly) witnessClueSetNine := by
  rcases twoStepNineWitness_exists with ⟨seq, hI0, hseq, _, _, _, _, hF2⟩
  rw [strategySolvableClues_iff]
  refine ⟨seq 0, (isStrategySolvable_iff _ _).mpr ⟨2, seq, rfl, ?_, ?_, ?_⟩⟩
  · rw [sudokuModel_I, Set.mem_ofPred_eq]; exact hI0
  · rw [sudokuModel_F, Set.mem_ofPred_eq]; exact hF2
  · rw [sudokuModel_R]; exact hseq

/-- Strict upper bound `minStrategySolvableClues 3 nakedSinglesOnly ≤ 78` (`< 81`) witnessed
by the 2-step 78-clue $9 \times 9$ puzzle. -/
theorem minStrategySolvableClues_nine_le_78 :
    minStrategySolvableClues 3 nakedSinglesOnly ≤ 78 :=
  Nat.sInf_le ⟨witnessClueSetNine, card_witnessClueSetNine, twoStepNineWitness_solvable⟩

/-- **Small-`K` incomplete satisfiable CSP witness (`main.tex:574-579`)**: at small horizon
`K = 1`, `sscCSP 3 1 nakedSinglesOnly witnessClueSetNine` admits a satisfying assignment whose
step-`1` grid is **not** completed (empty at cell `(0, 0)`), demonstrating why Algorithm 1
must check completion at step `K` before returning clues. -/
theorem small_K_incomplete_csp_witness :
    ∃ σ : CSPVar 3 1 → Fin (3 ^ 2 + 1),
      (sscCSP 3 1 nakedSinglesOnly witnessClueSetNine).eval (cspSem 3) σ = true ∧
      σ (.x (⟨0, by decide⟩, ⟨0, by decide⟩) (Fin.last 1)) = 0 := by
  rcases twoStepNineWitness_exists with ⟨seq, hI0, hseq, hg01, _, hf10, _, _⟩
  rw [isInitialState_iff] at hI0
  rw [isTransitionSeq_iff] at hseq
  let seq1 : Fin 2 → GridState 3 := ![seq 0, seq 1]
  have hseq1 : IsTransitionSeq (strategyStepRel 3 nakedSinglesOnly) 1 seq1 := by
    rw [isTransitionSeq_iff]
    intro s
    fin_cases s
    exact hseq 0
  have hfin1 : ∀ k : Fin 1,
      (seq1 k.castSucc).g = (seq1 k.succ).g → IsFinalState (seq1 k.succ) := by
    intro k hg
    fin_cases k
    exact (hg01 hg).elim
  refine ⟨assignOfSeq (by decide) seq1,
    (eval_sscCSP_iff nakedSinglesOnly witnessClueSetNine _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [eval_initConstraints_iff]
    simp only [assignOfSeq_x]
    exact ⟨hI0.1, hI0.2.1⟩
  · exact eval_sscCoreCSP_assignOfSeq (by decide) nakedSinglesOnly seq1 hI0.2.2 hseq1 hfin1
  · rw [assignOfSeq_x]
    exact hf10

end Papers.arxiv_2005_14098
