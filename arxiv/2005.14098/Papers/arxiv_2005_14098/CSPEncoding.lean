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

public import Papers.arxiv_2005_14098.CSPAlphabet

import Mathlib.Tactic.Tauto

/-!
# Exact CSP Encoding for Strategy-Solvable Sudoku Clues

This module formalizes Section 4 of Kohei Nishikawa and Takahisa Toda,
*Exact Method for Generating Strategy-Solvable Sudoku Clues* (`arXiv:2005.14098`),
encoding Formulas `eq:init1`–`eq:lc` (`main.tex:407-550`) as a `Cslib.Logic.PL.CSP` instance
over `CSPRel m` and `CSPVar m K`.

## Main definitions

* `sscCoreCSP`, `initConstraints`, `sscCSP`: modular `Cslib.Logic.PL.CSP` encoding of
  Formulas `eq:init1`–`eq:lc` (`main.tex:407-550`), with the sharp repairs of the two printed
  formula typos (`eq:s2-1` at `main.tex:527` and `eq:lc` at `main.tex:545`).
* `extractStates`, `assignOfSeq`: bidirectional maps between satisfying CSP assignments and
  strategy-transition `GridState` trajectories.

## Main results

* `extractStates_spec`, `eval_sscCoreCSP_assignOfSeq`: exact structural correspondence between
  `sscCoreCSP` models and valid strategy-transition trajectories.
* `sscCSP_satisfiable_iff_strategySolvable`, `sscCSP_nine_satisfiable_iff`,
  `sscCSP_nine_satisfiable_iff_exact`: Section 4.4 equivalence (`main.tex:553`) showing that
  the CSP with horizon `K ≥ m ^ 6 - m ^ 4 + 1` (`K = 649` for $9 \times 9$) is satisfiable
  if and only if the clue positions `S` admit strategy-solvable Sudoku clues.
* `sscCSP_satisfiable_antitone`, `sscCSP_unsat_mono`: unsatisfiability propagation to larger
  step horizons (`main.tex:584`).
-/

public section

namespace Papers.arxiv_2005_14098

open Finset Cslib.Logic.PL

/-! ### Modular CSP Construction (Formulas 1–12) -/

/-- `Z`-variables registered in Formula (3) (`eq:xvar`) for `(c, n)` at step `k + 1`. -/
def xZVars (m K : ℕ) (cfg : StrategyConfig) (c : Cell m) (n : Fin (m ^ 2)) (k : Fin K) :
    List (CSPVar m K) :=
  [.z (.xPrev c n k)] ++
    (if cfg.useNakedSingles then [.z (.nakedSingle c n k)] else []) ++
    (if cfg.useHiddenSingles then
      (groupsContaining m c).map fun G ↦ .z (.hiddenSingle c n G k)
    else [])

/-- `Z`-variables registered in Formula (5) (`eq:yvar`) for `(c, n)` at step `0`. -/
def yZVarsZero (m K : ℕ) (c : Cell m) (n : Fin (m ^ 2)) : List (CSPVar m K) :=
  [.z (.s2Digit c n 0)] ++
    (groupsContaining m c).map fun G ↦ .z (.s2Group c n G 0)

/-- `Z`-variables registered in Formula (5) (`eq:yvar`) for `(c, n)` at step `k + 1`. -/
def yZVarsStep (m K : ℕ) (cfg : StrategyConfig) (c : Cell m) (n : Fin (m ^ 2)) (k : Fin K) :
    List (CSPVar m K) :=
  [.z (.yPrev c n k), .z (.s2Digit c n k.succ)] ++
    (groupsContaining m c).map (fun G ↦ .z (.s2Group c n G k.succ)) ++
    (if cfg.useLockedCandidates then
      (lockedPairsFor m c).map fun p ↦ .z (.lockedCand p.1 p.2 n k)
    else [])

/-- Boolean-domain constraints forcing every `Y`-variable to take values in `{0, 1}`. -/
def yBoolConstraints (m K : ℕ) : CSP (CSPRel m) (CSPVar m K) :=
  (List.finRange (K + 1)).flatMap fun k ↦
    (allCellDigits m).map fun p ↦ ⟨.isBool, [.y p.1 p.2 k]⟩

/-- Initial-state constraints (`eq:init1` at `main.tex:411` and `eq:init2` at
`main.tex:415`). -/
def initConstraints (m K : ℕ) (S : Finset (Cell m)) : CSP (CSPRel m) (CSPVar m K) :=
  (allCells m).map fun c ↦
    if c ∈ S then ⟨.neZero, [.x c 0]⟩ else ⟨.eqZero, [.x c 0]⟩

/-- Grid-state constraints `eq:s1` (`main.tex:521`), repaired `eq:s2-1` (`main.tex:527`),
and `eq:s2-2` (`main.tex:535`) for all steps `k ∈ {0, …, K}`. -/
def gridStateConstraints (m K : ℕ) : CSP (CSPRel m) (CSPVar m K) :=
  (List.finRange (K + 1)).flatMap fun k ↦
    ((allCells m).map fun c ↦
        ⟨.anyTrue, (allDigits m).map fun n ↦ .y c n k⟩) ++
    ((allCellDigits m).map fun p ↦
        ⟨.iffAnyEqOther p.2, [.z (.s2Digit p.1 p.2 k), .x p.1 k]⟩) ++
    ((allCellDigits m).flatMap fun p ↦
        (groupsContaining m p.1).map fun G ↦
          ⟨.iffAnyEqDigit p.2,
            .z (.s2Group p.1 p.2 G k) :: (groupOtherCells m G p.1).map fun c' ↦ .x c' k⟩)

/-- Step-`0` `Y`-variable constraints (`eq:yvar` at `k = 0`, `main.tex:418`, `main.tex:443`). -/
def step0YConstraints (m K : ℕ) : CSP (CSPRel m) (CSPVar m K) :=
  (allCellDigits m).map fun p ↦
    ⟨.notBoolIffOr, .y p.1 p.2 0 :: yZVarsZero m K p.1 p.2⟩

/-- Locked-candidate definition constraints (`eq:lc`, repaired `main.tex:545`, shared across
`B \ A` per `main.tex:549`) for all steps `k + 1`. -/
def lockedCandDefConstraints (m K : ℕ) (cfg : StrategyConfig) :
    CSP (CSPRel m) (CSPVar m K) :=
  if cfg.useLockedCandidates then
    (List.finRange K).flatMap fun k ↦
      (allLockedPairs m).flatMap fun p ↦
        (allDigits m).map fun n ↦
          ⟨.iffAllFalse,
            .z (.lockedCand p.1 p.2 n k) ::
              (sdiffCells m p.1 p.2).map fun c' ↦ .y c' n k.castSucc⟩
  else []

/-- Per-cell `X`- and `Y`-transition constraints (`eq:xvar`, `eq:xvar_prev`, `eq:f`, `eq:hs`,
`eq:yvar`, `eq:yvar_prev`) at cell `c` and step `k + 1`. -/
def cellStepConstraints (m K : ℕ) (cfg : StrategyConfig) (c : Cell m) (k : Fin K) :
    CSP (CSPRel m) (CSPVar m K) :=
  ((allDigits m).map fun n ↦
      ⟨.iffEqDigit n, [.z (.xPrev c n k), .x c k.castSucc]⟩) ++
  (if cfg.useNakedSingles then
    (allDigits m).map fun n ↦
      ⟨.iffAllFalse,
        .z (.nakedSingle c n k) :: (otherDigits m n).map fun n' ↦ .y c n' k.castSucc⟩
  else []) ++
  (if cfg.useHiddenSingles then
    (allDigits m).flatMap fun n ↦
      (groupsContaining m c).map fun G ↦
        ⟨.iffAllFalse,
          .z (.hiddenSingle c n G k) ::
            (groupOtherCells m G c).map fun c' ↦ .y c' n k.castSucc⟩
  else []) ++
  ((allDigits m).map fun n ↦
      ⟨.eqDigitIffOr n, .x c k.succ :: xZVars m K cfg c n k⟩) ++
  ((allDigits m).map fun n ↦
      ⟨.iffNotBool, [.z (.yPrev c n k), .y c n k.castSucc]⟩) ++
  ((allDigits m).map fun n ↦
      ⟨.notBoolIffOr, .y c n k.succ :: yZVarsStep m K cfg c n k⟩)

/-- All transition constraints across steps `k ∈ {0, …, K - 1}` and all cells. -/
def transitionConstraints (m K : ℕ) (cfg : StrategyConfig) : CSP (CSPRel m) (CSPVar m K) :=
  lockedCandDefConstraints m K cfg ++
    (List.finRange K).flatMap fun k ↦
      (allCells m).flatMap fun c ↦
        cellStepConstraints m K cfg c k

/-- Final-state filter constraints (`eq:final`, `main.tex:469-470`) for all steps `k + 1`. -/
def finalConstraints (m K : ℕ) : CSP (CSPRel m) (CSPVar m K) :=
  (List.finRange K).map fun k ↦
    ⟨.finalCheck (allCellDigits m).length,
      (allCellDigits m).map (fun p ↦ .y p.1 p.2 k.castSucc) ++
      (allCellDigits m).map (fun p ↦ .y p.1 p.2 k.succ) ++
      (allCells m).map (fun c ↦ .x c k.succ)⟩

/-- The strategy-transition CSP core without the initial clue-position constraints
(`eq:init1`–`eq:init2`), reused by both Section 4 (`sscCSP`) and Section 6 (`minCluesCSP`). -/
def sscCoreCSP (m K : ℕ) (cfg : StrategyConfig) : CSP (CSPRel m) (CSPVar m K) :=
  yBoolConstraints m K ++
  gridStateConstraints m K ++
  step0YConstraints m K ++
  transitionConstraints m K cfg ++
  finalConstraints m K

/-- Complete Section 4 CSP encoding (`main.tex:407-558`) for the Strategy-solvable Sudoku Clues
problem with grid block order `m`, step horizon `K`, strategy selection `cfg`, and clue
position set `S`. -/
def sscCSP (m K : ℕ) (cfg : StrategyConfig) (S : Finset (Cell m)) :
    CSP (CSPRel m) (CSPVar m K) :=
  initConstraints m K S ++ sscCoreCSP m K cfg

/-! ### Extraction & Construction Between CSP Assignments and Grid-State Sequences -/

/-- Extract a sequence of `GridState m` from a satisfying assignment of `sscCoreCSP`. -/
def extractStates {m K : ℕ} (cfg : StrategyConfig)
    (σ : CSPVar m K → Fin (m ^ 2 + 1))
    (hcore : (sscCoreCSP m K cfg).eval (cspSem m) σ = true) :
    Fin (K + 1) → GridState m := fun k ↦
  { f := fun c ↦ σ (.x c k)
    g := fun c ↦ Finset.univ.filter fun n : Fin (m ^ 2) ↦ (σ (.y c n k)).val = 1
    s1 := by
      intro c
      have hgrid : (gridStateConstraints m K).eval (cspSem m) σ = true := by
        simp only [sscCoreCSP, csp_eval_append] at hcore
        exact hcore.1.1.1.2
      rw [csp_eval_eq_true_iff] at hgrid
      have hs1c : Constraint.eval (cspSem m) σ
          ⟨.anyTrue, (allDigits m).map fun n ↦ .y c n k⟩ = true := by
        apply hgrid
        unfold gridStateConstraints
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_finRange k, ?_⟩
        simp only [List.mem_append, List.mem_map]
        left; left
        exact ⟨c, mem_allCells c, rfl⟩
      rw [eval_anyTrue] at hs1c
      rcases hs1c with ⟨v, hv, hval⟩
      rw [List.mem_map] at hv
      rcases hv with ⟨n, _, rfl⟩
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hval⟩⟩
    s2 := by
      intro c n hant
      have hcore' := hcore
      simp only [sscCoreCSP, csp_eval_append] at hcore'
      have hgrid := (csp_eval_eq_true_iff _ _ _).mp hcore'.1.1.1.2
      have hstep0 := (csp_eval_eq_true_iff _ _ _).mp hcore'.1.1.2
      have htrans := (csp_eval_eq_true_iff _ _ _).mp hcore'.1.2
      have hz_or : (σ (.z (.s2Digit c n k))).val = 1 ∨
          ∃ G ∈ groupsContaining m c, (σ (.z (.s2Group c n G k))).val = 1 := by
        rw [s2Antecedent_iff_groups] at hant
        rcases hant with ⟨n', hne, hfc⟩ | ⟨G, hcG, c', hc', hfc'⟩
        · left
          have hc := hgrid ⟨.iffAnyEqOther n, [.z (.s2Digit c n k), .x c k]⟩ (by
            unfold gridStateConstraints
            rw [List.mem_flatMap]
            refine ⟨k, List.mem_finRange k, ?_⟩
            simp only [List.mem_append, List.mem_map]
            left; right
            exact ⟨(c, n), mem_allCellDigits _, rfl⟩)
          exact (eval_iffAnyEqOther σ n _ _).mp hc |>.mpr
            ⟨by rw [hfc]; exact Fin.succ_ne_zero n',
             by rw [hfc]; exact fun h ↦ hne (Fin.succ_injective _ h)⟩
        · right
          refine ⟨G, mem_groupsContaining.mpr hcG, ?_⟩
          have hc := hgrid
            ⟨.iffAnyEqDigit n,
              .z (.s2Group c n G k) :: (groupOtherCells m G c).map fun x ↦ .x x k⟩ (by
            unfold gridStateConstraints
            rw [List.mem_flatMap]
            refine ⟨k, List.mem_finRange k, ?_⟩
            simp only [List.mem_append, List.mem_flatMap, List.mem_map]
            right
            exact ⟨(c, n), mem_allCellDigits _, G, mem_groupsContaining.mpr hcG, rfl⟩)
          rw [eval_iffAnyEqDigit] at hc
          exact hc.mpr ⟨.x c' k,
            List.mem_map.mpr ⟨c', mem_groupOtherCells.mpr hc', rfl⟩, hfc'⟩
      have hy0 : (σ (.y c n k)).val = 0 := by
        revert hz_or
        refine Fin.cases ?_ ?_ k
        · intro hz0
          have hyc := hstep0 ⟨.notBoolIffOr, .y c n 0 :: yZVarsZero m K c n⟩ (by
            unfold step0YConstraints
            exact List.mem_map.mpr ⟨(c, n), mem_allCellDigits _, rfl⟩)
          rw [eval_notBoolIffOr] at hyc
          apply hyc.mpr
          rcases hz0 with hz1 | ⟨G, hG, hz2⟩
          · exact ⟨.z (.s2Digit c n 0), by simp [yZVarsZero], hz1⟩
          · exact ⟨.z (.s2Group c n G 0), by simp [yZVarsZero, mem_groupsContaining.mp hG], hz2⟩
        · intro k' hzk
          have hyc := htrans ⟨.notBoolIffOr, .y c n k'.succ :: yZVarsStep m K cfg c n k'⟩ (by
            unfold transitionConstraints
            rw [List.mem_append]
            right
            rw [List.mem_flatMap]
            refine ⟨k', List.mem_finRange k', List.mem_flatMap.mpr ⟨c, mem_allCells c, ?_⟩⟩
            unfold cellStepConstraints
            simp only [List.mem_append, List.mem_map]
            right
            exact ⟨n, mem_allDigits n, rfl⟩)
          rw [eval_notBoolIffOr] at hyc
          apply hyc.mpr
          rcases hzk with hz1 | ⟨G, hG, hz2⟩
          · exact ⟨.z (.s2Digit c n k'.succ), by simp [yZVarsStep], hz1⟩
          · exact ⟨.z (.s2Group c n G k'.succ),
              by simp [yZVarsStep, mem_groupsContaining.mp hG], hz2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega }

/-- Helper: for a Boolean value `v` with `v.val ≤ 1`, `v.val = 0 ↔ v.val ≠ 1`. -/
private theorem val_eq_zero_iff_ne_one {m : ℕ} {v : Fin (m ^ 2 + 1)} (hv : v.val ≤ 1) :
    v.val = 0 ↔ v.val ≠ 1 := by
  omega

/-- Extracted states from any satisfying assignment of `sscCoreCSP` form a valid transition
sequence whose initial state has exact $S_2$-complement candidates and whose stuttering steps
are final states. -/
theorem extractStates_spec {m K : ℕ} (cfg : StrategyConfig)
    (σ : CSPVar m K → Fin (m ^ 2 + 1))
    (hcore : (sscCoreCSP m K cfg).eval (cspSem m) σ = true) :
    let seq := extractStates cfg σ hcore
    (∀ (c : Cell m) (n : Fin (m ^ 2)), n ∉ (seq 0).g c ↔ S2Antecedent (seq 0).f c n) ∧
    IsTransitionSeq (strategyStepRel m cfg) K seq ∧
    (∀ k : Fin K, (seq k.castSucc).g = (seq k.succ).g → IsFinalState (seq k.succ)) := by
  intro seq
  have hcore' := hcore
  simp only [sscCoreCSP, csp_eval_append] at hcore'
  have hybool := (csp_eval_eq_true_iff _ _ _).mp hcore'.1.1.1.1
  have hgrid := (csp_eval_eq_true_iff _ _ _).mp hcore'.1.1.1.2
  have hstep0 := (csp_eval_eq_true_iff _ _ _).mp hcore'.1.1.2
  have htrans := (csp_eval_eq_true_iff _ _ _).mp hcore'.1.2
  have hfinal := (csp_eval_eq_true_iff _ _ _).mp hcore'.2
  have hy_le : ∀ (c : Cell m) (n : Fin (m ^ 2)) (k : Fin (K + 1)), (σ (.y c n k)).val ≤ 1 := by
    intro c n k
    have hc := hybool ⟨.isBool, [.y c n k]⟩ (by
      unfold yBoolConstraints
      rw [List.mem_flatMap]
      exact ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨(c, n), mem_allCellDigits _, rfl⟩⟩)
    exact (eval_isBool σ _).mp hc
  have hnotmem_iff : ∀ (c : Cell m) (n : Fin (m ^ 2)) (k : Fin (K + 1)),
      n ∉ (seq k).g c ↔ (σ (.y c n k)).val = 0 := by
    intro c n k
    simp only [seq, extractStates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (val_eq_zero_iff_ne_one (hy_le c n k)).symm
  have hs2d_iff : ∀ (c : Cell m) (n : Fin (m ^ 2)) (k : Fin (K + 1)),
      (σ (.z (.s2Digit c n k))).val = 1 ↔ (seq k).f c ≠ 0 ∧ (seq k).f c ≠ n.succ := by
    intro c n k
    have hc := hgrid ⟨.iffAnyEqOther n, [.z (.s2Digit c n k), .x c k]⟩ (by
      unfold gridStateConstraints
      rw [List.mem_flatMap]
      refine ⟨k, List.mem_finRange k, ?_⟩
      simp only [List.mem_append, List.mem_map]
      left; right
      exact ⟨(c, n), mem_allCellDigits _, rfl⟩)
    exact (eval_iffAnyEqOther σ n _ _).mp hc
  have hs2g_iff : ∀ (c : Cell m) (n : Fin (m ^ 2)) (G : SudokuGroup m) (_ : c ∈ G.cells)
      (k : Fin (K + 1)),
      (σ (.z (.s2Group c n G k))).val = 1 ↔ ∃ c' ∈ G.cells.erase c, (seq k).f c' = n.succ := by
    intro c n G hcG k
    have hc := hgrid
      ⟨.iffAnyEqDigit n,
        .z (.s2Group c n G k) :: (groupOtherCells m G c).map fun x ↦ .x x k⟩ (by
      unfold gridStateConstraints
      rw [List.mem_flatMap]
      refine ⟨k, List.mem_finRange k, ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      right
      exact ⟨(c, n), mem_allCellDigits _, G, mem_groupsContaining.mpr hcG, rfl⟩)
    rw [eval_iffAnyEqDigit] at hc
    simpa [seq, extractStates] using hc
  have hs2_iff_z : ∀ (c : Cell m) (n : Fin (m ^ 2)) (k : Fin (K + 1)),
      S2Antecedent (seq k).f c n ↔
        (σ (.z (.s2Digit c n k))).val = 1 ∨
          ∃ G : SudokuGroup m, c ∈ G.cells ∧ (σ (.z (.s2Group c n G k))).val = 1 := by
    intro c n k
    rw [s2Antecedent_iff_groups]
    constructor
    · rintro (⟨n', hne, hfc⟩ | ⟨G, hcG, c', hc', hfc'⟩)
      · left
        rw [hs2d_iff]
        exact ⟨by rw [hfc]; exact Fin.succ_ne_zero n',
          by rw [hfc]; exact fun h ↦ hne (Fin.succ_injective _ h)⟩
      · right
        exact ⟨G, hcG, (hs2g_iff c n G hcG k).mpr ⟨c', hc', hfc'⟩⟩
    · rintro (hd | ⟨G, hcG, hg⟩)
      · left
        rcases (hs2d_iff c n k).mp hd with ⟨h0, hne⟩
        refine ⟨((seq k).f c).pred h0, ?_, (Fin.succ_pred _ h0).symm⟩
        intro hEq
        apply hne
        rw [← Fin.succ_pred ((seq k).f c) h0, hEq]
      · right
        rcases (hs2g_iff c n G hcG k).mp hg with ⟨c', hc', hfc'⟩
        exact ⟨G, hcG, c', hc', hfc'⟩
  -- Part 1: step-0 candidate characterization
  refine ⟨?_, ?_, ?_⟩
  · intro c n
    rw [hnotmem_iff c n 0, hs2_iff_z c n 0]
    have hyc := hstep0 ⟨.notBoolIffOr, .y c n 0 :: yZVarsZero m K c n⟩ (by
      unfold step0YConstraints
      exact List.mem_map.mpr ⟨(c, n), mem_allCellDigits _, rfl⟩)
    rw [eval_notBoolIffOr] at hyc
    rw [hyc]
    constructor
    · rintro ⟨v, hv, hval⟩
      simp only [yZVarsZero, List.mem_append, List.mem_singleton, List.mem_map,
        mem_groupsContaining] at hv
      rcases hv with rfl | ⟨G, hcG, rfl⟩
      · exact Or.inl hval
      · exact Or.inr ⟨G, hcG, hval⟩
    · rintro (hd | ⟨G, hcG, hg⟩)
      · exact ⟨.z (.s2Digit c n 0), by simp [yZVarsZero], hd⟩
      · exact ⟨.z (.s2Group c n G 0), by simp [yZVarsZero, hcG], hg⟩
  -- Part 2: `IsTransitionSeq`
  · rw [isTransitionSeq_iff]
    intro k
    rw [strategyStepRel_rel_iff]
    have hcell : ∀ c : Cell m,
        ∀ constr ∈ cellStepConstraints m K cfg c k, Constraint.eval (cspSem m) σ constr = true := by
      intro c constr hmem
      apply htrans
      unfold transitionConstraints
      rw [List.mem_append]
      right
      rw [List.mem_flatMap]
      exact ⟨k, List.mem_finRange k, List.mem_flatMap.mpr ⟨c, mem_allCells c, hmem⟩⟩
    constructor
    · intro c n
      have hxprev : (σ (.z (.xPrev c n k))).val = 1 ↔ (seq k.castSucc).f c = n.succ := by
        have hc := hcell c ⟨.iffEqDigit n, [.z (.xPrev c n k), .x c k.castSucc]⟩ (by
          unfold cellStepConstraints
          simp)
        exact (eval_iffEqDigit σ n _ _).mp hc
      have hns : cfg.useNakedSingles = true →
          ((σ (.z (.nakedSingle c n k))).val = 1 ↔ NakedSingleCond (seq k.castSucc).g c n) := by
        intro hu
        have hc := hcell c
          ⟨.iffAllFalse,
            .z (.nakedSingle c n k) :: (otherDigits m n).map fun n' ↦ .y c n' k.castSucc⟩ (by
          unfold cellStepConstraints
          simp [hu])
        rw [eval_iffAllFalse] at hc
        rw [hc, nakedSingleCond_iff]
        simp only [List.mem_map, mem_otherDigits, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact forall_congr' fun n' ↦ imp_congr_right fun _ ↦ (hnotmem_iff c n' k.castSucc).symm
      have hhs : cfg.useHiddenSingles = true → ∀ G : SudokuGroup m, c ∈ G.cells →
          ((σ (.z (.hiddenSingle c n G k))).val = 1 ↔
            ∀ c' ∈ G.cells.erase c, n ∉ (seq k.castSucc).g c') := by
        intro hu G hcG
        have hc := hcell c
          ⟨.iffAllFalse,
            .z (.hiddenSingle c n G k) ::
              (groupOtherCells m G c).map fun c' ↦ .y c' n k.castSucc⟩ (by
          unfold cellStepConstraints
          simp only [hu, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; left; right
          exact ⟨n, mem_allDigits n, G, mem_groupsContaining.mpr hcG, rfl⟩)
        rw [eval_iffAllFalse] at hc
        rw [hc]
        simp only [List.mem_map, mem_groupOtherCells, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact forall_congr' fun c' ↦ imp_congr_right fun _ ↦ (hnotmem_iff c' n k.castSucc).symm
      have hxvar := hcell c ⟨.eqDigitIffOr n, .x c k.succ :: xZVars m K cfg c n k⟩ (by
        unfold cellStepConstraints
        simp)
      rw [eval_eqDigitIffOr] at hxvar
      change σ (.x c k.succ) = n.succ ↔ _
      rw [hxvar]
      constructor
      · rintro ⟨v, hv, hval⟩
        simp only [xZVars, List.mem_append, List.mem_singleton] at hv
        rcases hv with (rfl | hvns) | hvhs
        · exact Or.inl (hxprev.mp hval)
        · by_cases hu : cfg.useNakedSingles = true
          · simp only [hu, ↓reduceIte, List.mem_singleton] at hvns
            subst hvns
            exact Or.inr (Or.inl ⟨hu, (hns hu).mp hval⟩)
          · simp [hu] at hvns
        · by_cases hu : cfg.useHiddenSingles = true
          · simp only [hu, ↓reduceIte, List.mem_map, mem_groupsContaining] at hvhs
            rcases hvhs with ⟨G, hcG, rfl⟩
            exact Or.inr (Or.inr
              ⟨hu, (hiddenSingleCond_iff _ _ _).mpr ⟨G, hcG, (hhs hu G hcG).mp hval⟩⟩)
          · simp [hu] at hvhs
      · rintro (hf | ⟨hu, hns_c⟩ | ⟨hu, hhs_c⟩)
        · exact ⟨.z (.xPrev c n k), by simp [xZVars], hxprev.mpr hf⟩
        · exact ⟨.z (.nakedSingle c n k), by simp [xZVars, hu], (hns hu).mpr hns_c⟩
        · rcases (hiddenSingleCond_iff _ _ _).mp hhs_c with ⟨G, hcG, hhs_g⟩
          exact ⟨.z (.hiddenSingle c n G k), by simp [xZVars, hu, hcG], (hhs hu G hcG).mpr hhs_g⟩
    · intro c n
      have hyprev : (σ (.z (.yPrev c n k))).val = 1 ↔ n ∉ (seq k.castSucc).g c := by
        have hc := hcell c ⟨.iffNotBool, [.z (.yPrev c n k), .y c n k.castSucc]⟩ (by
          unfold cellStepConstraints
          simp)
        rw [hnotmem_iff c n k.castSucc]
        exact (eval_iffNotBool σ _ _).mp hc
      have hlc : cfg.useLockedCandidates = true → ∀ A B : SudokuGroup m,
          (A.cells ∩ B.cells).card = m →
          ((σ (.z (.lockedCand A B n k))).val = 1 ↔
            ∀ c' ∈ A.cells \ B.cells, n ∉ (seq k.castSucc).g c') := by
        intro hu A B hinter
        have hc : Constraint.eval (cspSem m) σ
            ⟨.iffAllFalse,
              .z (.lockedCand A B n k) ::
                (sdiffCells m A B).map fun c' ↦ .y c' n k.castSucc⟩ = true := by
          apply htrans
          unfold transitionConstraints
          rw [List.mem_append]
          left
          unfold lockedCandDefConstraints
          simp only [hu, ↓reduceIte, List.mem_flatMap, List.mem_map]
          exact ⟨k, List.mem_finRange k, (A, B), mem_allLockedPairs.mpr hinter, n,
            mem_allDigits n, rfl⟩
        rw [eval_iffAllFalse] at hc
        rw [hc]
        simp only [List.mem_map, mem_sdiffCells, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact forall_congr' fun c' ↦ imp_congr_right fun _ ↦ (hnotmem_iff c' n k.castSucc).symm
      have hyvar := hcell c ⟨.notBoolIffOr, .y c n k.succ :: yZVarsStep m K cfg c n k⟩ (by
        unfold cellStepConstraints
        simp)
      rw [eval_notBoolIffOr] at hyvar
      rw [hnotmem_iff c n k.succ, hyvar, hs2_iff_z c n k.succ]
      constructor
      · rintro ⟨v, hv, hval⟩
        simp only [yZVarsStep, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, mem_groupsContaining] at hv
        rcases hv with ((rfl | rfl) | ⟨G, hcG, rfl⟩) | hvlc
        · exact Or.inl (hyprev.mp hval)
        · exact Or.inr (Or.inl (Or.inl hval))
        · exact Or.inr (Or.inl (Or.inr ⟨G, hcG, hval⟩))
        · by_cases hu : cfg.useLockedCandidates = true
          · simp only [hu, ↓reduceIte, List.mem_map, mem_lockedPairsFor] at hvlc
            rcases hvlc with ⟨⟨A, B⟩, ⟨hinter, hcBA⟩, rfl⟩
            exact Or.inr (Or.inr ⟨hu, (lockedCandidateCond_iff _ _ _).mpr
              ⟨A, B, hinter, hcBA, (hlc hu A B hinter).mp hval⟩⟩)
          · simp [hu] at hvlc
      · rintro (hprev | (hs2d | ⟨G, hcG, hs2g⟩) | ⟨hu, hlc_c⟩)
        · exact ⟨.z (.yPrev c n k), by simp [yZVarsStep], hyprev.mpr hprev⟩
        · exact ⟨.z (.s2Digit c n k.succ), by simp [yZVarsStep], hs2d⟩
        · exact ⟨.z (.s2Group c n G k.succ), by simp [yZVarsStep, hcG], hs2g⟩
        · rcases (lockedCandidateCond_iff _ _ _).mp hlc_c with ⟨A, B, hinter, hcBA, hlc_g⟩
          exact ⟨.z (.lockedCand A B n k),
            by simp [yZVarsStep, hu, hinter, Finset.mem_sdiff.mp hcBA],
            (hlc hu A B hinter).mpr hlc_g⟩
  -- Part 3: final-state filter (`eq:final`)
  · intro k hg
    have hfc := hfinal
      ⟨.finalCheck (allCellDigits m).length,
        (allCellDigits m).map (fun p ↦ .y p.1 p.2 k.castSucc) ++
        (allCellDigits m).map (fun p ↦ .y p.1 p.2 k.succ) ++
        (allCells m).map (fun c ↦ .x c k.succ)⟩ (by
      unfold finalConstraints
      exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    simp only [Constraint.eval, List.map_append, List.map_map] at hfc
    have hlen :
        ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length =
          ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.succ)).length := by
      simp
    have hlen_eq : (allCellDigits m).length =
        ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length := by
      simp
    rw [hlen_eq, cspSem_finalCheck_append _ _ _ hlen] at hfc
    have hyEq : (allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc) =
        (allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.succ) := by
      apply List.map_congr_left
      rintro ⟨c, n⟩ _
      dsimp only [Function.comp_apply]
      have hmem : n ∈ (seq k.castSucc).g c ↔ n ∈ (seq k.succ).g c := by rw [hg]
      have h1 := hy_le c n k.castSucc
      have h2 := hy_le c n k.succ
      have hiff : (σ (.y c n k.castSucc)).val = 1 ↔ (σ (.y c n k.succ)).val = 1 := by
        simpa [seq, extractStates] using hmem
      exact Fin.ext (by omega)
    rw [isFinalState_iff]
    intro c
    exact hfc hyEq (σ (.x c k.succ)) (List.mem_map.mpr ⟨c, mem_allCells c, rfl⟩)

/-- Canonical CSP assignment built from a transition sequence `seq : Fin (K + 1) → GridState m`
(requires `1 ≤ m`). -/
def assignOfSeq {m K : ℕ} (hm : 1 ≤ m) (seq : Fin (K + 1) → GridState m) :
    CSPVar m K → Fin (m ^ 2 + 1)
  | .x c k => (seq k).f c
  | .y c n k => boolToFin hm (decide (n ∈ (seq k).g c))
  | .z (.xPrev c n k) => boolToFin hm (decide ((seq k.castSucc).f c = n.succ))
  | .z (.nakedSingle c n k) => boolToFin hm (decide (NakedSingleCond (seq k.castSucc).g c n))
  | .z (.hiddenSingle c n G k) =>
      boolToFin hm (decide (∀ c' ∈ G.cells.erase c, n ∉ (seq k.castSucc).g c'))
  | .z (.yPrev c n k) => boolToFin hm (decide (n ∉ (seq k.castSucc).g c))
  | .z (.s2Digit c n k) =>
      boolToFin hm (decide ((seq k).f c ≠ 0 ∧ (seq k).f c ≠ n.succ))
  | .z (.s2Group c n G k) =>
      boolToFin hm (decide (∃ c' ∈ G.cells.erase c, (seq k).f c' = n.succ))
  | .z (.lockedCand A B n k) =>
      boolToFin hm (decide (∀ c' ∈ A.cells \ B.cells, n ∉ (seq k.castSucc).g c'))

/-- Value of `assignOfSeq` on an `X`-variable. -/
@[simp]
theorem assignOfSeq_x {m K : ℕ} (hm : 1 ≤ m) (seq : Fin (K + 1) → GridState m)
    (c : Cell m) (k : Fin (K + 1)) :
    assignOfSeq hm seq (.x c k) = (seq k).f c := by rfl

/-- Any valid transition sequence whose initial state has exact $S_2$-complement candidates
and whose stuttering steps are final states satisfies `sscCoreCSP`. -/
theorem eval_sscCoreCSP_assignOfSeq {m K : ℕ} (hm : 1 ≤ m) (cfg : StrategyConfig)
    (seq : Fin (K + 1) → GridState m)
    (hg0 : ∀ (c : Cell m) (n : Fin (m ^ 2)), n ∉ (seq 0).g c ↔ S2Antecedent (seq 0).f c n)
    (hseq : IsTransitionSeq (strategyStepRel m cfg) K seq)
    (hfin : ∀ k : Fin K, (seq k.castSucc).g = (seq k.succ).g → IsFinalState (seq k.succ)) :
    (sscCoreCSP m K cfg).eval (cspSem m) (assignOfSeq hm seq) = true := by
  let σ := assignOfSeq hm seq
  rw [isTransitionSeq_iff] at hseq
  simp only [sscCoreCSP, csp_eval_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  -- 1. `yBoolConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold yBoolConstraints at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨k, _, hc⟩
    rw [List.mem_map] at hc
    rcases hc with ⟨⟨c, n⟩, _, rfl⟩
    rw [eval_isBool]
    simp [assignOfSeq]
  -- 2. `gridStateConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold gridStateConstraints at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨k, _, hpart⟩
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hpart
    rcases hpart with (⟨c, _, rfl⟩ | ⟨⟨c, n⟩, _, rfl⟩) | ⟨⟨c, n⟩, _, G, _, rfl⟩
    · rw [eval_anyTrue]
      rcases (seq k).s1 c with ⟨n, hn⟩
      exact ⟨.y c n k, List.mem_map.mpr ⟨n, mem_allDigits n, rfl⟩, by simp [assignOfSeq, hn]⟩
    · rw [eval_iffAnyEqOther]
      simp [assignOfSeq]
    · rw [eval_iffAnyEqDigit]
      simp [assignOfSeq]
  -- 3. `step0YConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold step0YConstraints at hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨c, n⟩, _, rfl⟩
    rw [eval_notBoolIffOr]
    simp only [assignOfSeq, boolToFin_val_eq_zero_iff, decide_eq_false_iff_not]
    rw [hg0 c n, s2Antecedent_iff_groups]
    constructor
    · rintro (⟨n', hne, hfc⟩ | ⟨G, hcG, c', hc', hfc'⟩)
      · refine ⟨.z (.s2Digit c n 0), by simp [yZVarsZero], ?_⟩
        simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq]
        exact ⟨by rw [hfc]; exact Fin.succ_ne_zero n',
          by rw [hfc]; exact fun h ↦ hne (Fin.succ_injective _ h)⟩
      · refine ⟨.z (.s2Group c n G 0), by simp [yZVarsZero, hcG], ?_⟩
        simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq]
        exact ⟨c', hc', hfc'⟩
    · rintro ⟨v, hv, hval⟩
      simp only [yZVarsZero, List.mem_append, List.mem_singleton, List.mem_map,
        mem_groupsContaining] at hv
      rcases hv with rfl | ⟨G, hcG, rfl⟩
      · simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
        left
        refine ⟨((seq 0).f c).pred hval.1, ?_, (Fin.succ_pred _ hval.1).symm⟩
        intro hEq
        exact hval.2 (by rw [← Fin.succ_pred ((seq 0).f c) hval.1, hEq])
      · simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
        exact Or.inr ⟨G, hcG, hval⟩
  -- 4. `transitionConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold transitionConstraints at hmem
    rw [List.mem_append] at hmem
    rcases hmem with hlc_mem | hcell_mem
    · unfold lockedCandDefConstraints at hlc_mem
      by_cases hu : cfg.useLockedCandidates = true
      · simp only [hu, ↓reduceIte, List.mem_flatMap, List.mem_map] at hlc_mem
        rcases hlc_mem with ⟨k, _, ⟨A, B⟩, _, n, _, rfl⟩
        rw [eval_iffAllFalse]
        simp only [List.mem_map, mem_sdiffCells, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, assignOfSeq, boolToFin_val_eq_one_iff,
          boolToFin_val_eq_zero_iff, decide_eq_true_eq, decide_eq_false_iff_not]
      · simp [hu] at hlc_mem
    · rw [List.mem_flatMap] at hcell_mem
      rcases hcell_mem with ⟨k, _, hc_mem⟩
      rw [List.mem_flatMap] at hc_mem
      rcases hc_mem with ⟨c, _, hstep⟩
      have hrel := (strategyStepRel_rel_iff cfg _ _).mp (hseq k)
      unfold cellStepConstraints at hstep
      simp only [List.mem_append] at hstep
      rcases hstep with (((((hxprev | hns) | hhs) | hxvar) | hyprev) | hyvar)
      · rw [List.mem_map] at hxprev
        rcases hxprev with ⟨n, _, rfl⟩
        rw [eval_iffEqDigit]
        simp [assignOfSeq]
      · by_cases hu : cfg.useNakedSingles = true
        · simp only [hu, ↓reduceIte, List.mem_map] at hns
          rcases hns with ⟨n, _, rfl⟩
          rw [eval_iffAllFalse]
          simp only [List.mem_map, mem_otherDigits, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, assignOfSeq, boolToFin_val_eq_one_iff,
            boolToFin_val_eq_zero_iff, decide_eq_true_eq, decide_eq_false_iff_not,
            nakedSingleCond_iff]
        · simp [hu] at hns
      · by_cases hu : cfg.useHiddenSingles = true
        · simp only [hu, ↓reduceIte, List.mem_flatMap, List.mem_map] at hhs
          rcases hhs with ⟨n, _, G, _, rfl⟩
          rw [eval_iffAllFalse]
          simp only [List.mem_map, mem_groupOtherCells, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, assignOfSeq, boolToFin_val_eq_one_iff,
            boolToFin_val_eq_zero_iff, decide_eq_true_eq, decide_eq_false_iff_not]
        · simp [hu] at hhs
      · rw [List.mem_map] at hxvar
        rcases hxvar with ⟨n, _, rfl⟩
        rw [eval_eqDigitIffOr]
        simp only [assignOfSeq]
        rw [hrel.1 c n]
        constructor
        · rintro (hf | ⟨hu, hns_c⟩ | ⟨hu, hhs_c⟩)
          · exact ⟨.z (.xPrev c n k), by simp [xZVars], by simp [hf]⟩
          · exact ⟨.z (.nakedSingle c n k), by simp [xZVars, hu], by simp [hns_c]⟩
          · rcases (hiddenSingleCond_iff _ _ _).mp hhs_c with ⟨G, hcG, hhs_g⟩
            refine ⟨.z (.hiddenSingle c n G k), by simp [xZVars, hu, hcG], ?_⟩
            simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq]
            exact hhs_g
        · rintro ⟨v, hv, hval⟩
          simp only [xZVars, List.mem_append, List.mem_singleton] at hv
          rcases hv with (rfl | hvns) | hvhs
          · simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
            exact Or.inl hval
          · by_cases hu : cfg.useNakedSingles = true
            · simp only [hu, ↓reduceIte, List.mem_singleton] at hvns
              subst hvns
              simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
              exact Or.inr (Or.inl ⟨hu, hval⟩)
            · simp [hu] at hvns
          · by_cases hu : cfg.useHiddenSingles = true
            · simp only [hu, ↓reduceIte, List.mem_map, mem_groupsContaining] at hvhs
              rcases hvhs with ⟨G, hcG, rfl⟩
              simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
              exact Or.inr (Or.inr ⟨hu, (hiddenSingleCond_iff _ _ _).mpr ⟨G, hcG, hval⟩⟩)
            · simp [hu] at hvhs
      · rw [List.mem_map] at hyprev
        rcases hyprev with ⟨n, _, rfl⟩
        rw [eval_iffNotBool]
        simp [assignOfSeq]
      · rw [List.mem_map] at hyvar
        rcases hyvar with ⟨n, _, rfl⟩
        rw [eval_notBoolIffOr]
        simp only [assignOfSeq, boolToFin_val_eq_zero_iff, decide_eq_false_iff_not]
        rw [hrel.2 c n, s2Antecedent_iff_groups]
        constructor
        · rintro (hprev | (⟨n', hne, hfc⟩ | ⟨G, hcG, c', hc', hfc'⟩) | ⟨hu, hlc_c⟩)
          · exact ⟨.z (.yPrev c n k), by simp [yZVarsStep], by simp [hprev]⟩
          · refine ⟨.z (.s2Digit c n k.succ), by simp [yZVarsStep], ?_⟩
            simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq]
            exact ⟨by rw [hfc]; exact Fin.succ_ne_zero n',
              by rw [hfc]; exact fun h ↦ hne (Fin.succ_injective _ h)⟩
          · refine ⟨.z (.s2Group c n G k.succ), by simp [yZVarsStep, hcG], ?_⟩
            simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq]
            exact ⟨c', hc', hfc'⟩
          · rcases (lockedCandidateCond_iff _ _ _).mp hlc_c with ⟨A, B, hinter, hcBA, hlc_g⟩
            refine ⟨.z (.lockedCand A B n k),
              by simp [yZVarsStep, hu, hinter, Finset.mem_sdiff.mp hcBA], ?_⟩
            simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq]
            exact hlc_g
        · rintro ⟨v, hv, hval⟩
          simp only [yZVarsStep, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_groupsContaining] at hv
          rcases hv with ((rfl | rfl) | ⟨G, hcG, rfl⟩) | hvlc
          · simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
            exact Or.inl hval
          · simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
            right; left; left
            refine ⟨((seq k.succ).f c).pred hval.1, ?_, (Fin.succ_pred _ hval.1).symm⟩
            intro hEq
            exact hval.2 (by rw [← Fin.succ_pred ((seq k.succ).f c) hval.1, hEq])
          · simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
            exact Or.inr (Or.inl (Or.inr ⟨G, hcG, hval⟩))
          · by_cases hu : cfg.useLockedCandidates = true
            · simp only [hu, ↓reduceIte, List.mem_map, mem_lockedPairsFor] at hvlc
              rcases hvlc with ⟨⟨A, B⟩, ⟨hinter, hcBA⟩, rfl⟩
              simp only [boolToFin_val_eq_one_iff, decide_eq_true_eq] at hval
              exact Or.inr (Or.inr ⟨hu,
                (lockedCandidateCond_iff _ _ _).mpr ⟨A, B, hinter, hcBA, hval⟩⟩)
            · simp [hu] at hvlc
  -- 5. `finalConstraints`
  · rw [csp_eval_eq_true_iff]
    intro constr hmem
    unfold finalConstraints at hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨k, _, rfl⟩
    simp only [Constraint.eval, List.map_append, List.map_map]
    have hlen :
        ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length =
          ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.succ)).length := by
      simp
    have hlen_eq : (allCellDigits m).length =
        ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length := by
      simp
    rw [hlen_eq, cspSem_finalCheck_append _ _ _ hlen]
    intro hyEq x hx
    have hgEq : (seq k.castSucc).g = (seq k.succ).g := by
      funext c
      ext n
      have hidx : σ (.y c n k.castSucc) = σ (.y c n k.succ) := by
        have hmem_cd : (c, n) ∈ allCellDigits m := mem_allCellDigits (c, n)
        rcases List.mem_iff_getElem.mp hmem_cd with ⟨idx, hidx_lt, hget⟩
        have hcongr := congrArg (fun l ↦ l[idx]?) hyEq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hidx_lt, Option.map_some,
          Option.some.injEq, hget] at hcongr
        exact hcongr
      have hv := congrArg Fin.val hidx
      have hiff : (σ (.y c n k.castSucc)).val = 1 ↔ (σ (.y c n k.succ)).val = 1 := by rw [hv]
      simpa [σ, assignOfSeq] using hiff
    have hfk : IsFinalState (seq k.succ) := hfin k hgEq
    rw [List.mem_map] at hx
    rcases hx with ⟨c, _, rfl⟩
    exact (isFinalState_iff _).mp hfk c

/-- Helper: `initConstraints m K S` holds iff `σ (.x c 0) ≠ 0` on `S` and `= 0` off `S`. -/
theorem eval_initConstraints_iff {m K : ℕ} (S : Finset (Cell m))
    (σ : CSPVar m K → Fin (m ^ 2 + 1)) :
    (initConstraints m K S).eval (cspSem m) σ = true ↔
      (∀ c ∈ S, σ (.x c 0) ≠ 0) ∧ (∀ c ∉ S, σ (.x c 0) = 0) := by
  rw [csp_eval_eq_true_iff]
  unfold initConstraints
  simp only [List.mem_map, mem_allCells, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · have hc' := h c; simp only [hc, ↓reduceIte] at hc'; exact (eval_neZero σ _).mp hc'
    · have hc' := h c; simp only [hc, ↓reduceIte] at hc'; exact (eval_eqZero σ _).mp hc'
  · rintro ⟨h1, h2⟩ c
    by_cases hc : c ∈ S
    · simp only [hc, ↓reduceIte]; exact (eval_neZero σ _).mpr (h1 c hc)
    · simp only [hc, ↓reduceIte]; exact (eval_eqZero σ _).mpr (h2 c hc)

/-- Decomposition of `sscCSP` evaluation into initial constraints and the strategy core. -/
theorem eval_sscCSP_iff {m K : ℕ} (cfg : StrategyConfig) (S : Finset (Cell m))
    (σ : CSPVar m K → Fin (m ^ 2 + 1)) :
    (sscCSP m K cfg S).eval (cspSem m) σ = true ↔
      (initConstraints m K S).eval (cspSem m) σ = true ∧
        (sscCoreCSP m K cfg).eval (cspSem m) σ = true := by
  unfold sscCSP
  exact csp_eval_append (cspSem m) σ (initConstraints m K S) (sscCoreCSP m K cfg)

/-- **Soundness of a completed CSP model (any horizon `K`)**: if an assignment `σ` satisfies
`sscCSP m K cfg S` and its step-`K` grid is completed (`∀ c, σ (.x c (Fin.last K)) ≠ 0`),
then the extracted initial state is strategy-solvable in `K` steps. -/
theorem strategySolvable_of_csp_completed {m K : ℕ} (cfg : StrategyConfig)
    (S : Finset (Cell m)) (σ : CSPVar m K → Fin (m ^ 2 + 1))
    (heval : (sscCSP m K cfg S).eval (cspSem m) σ = true)
    (hcomp : ∀ c : Cell m, σ (.x c (Fin.last K)) ≠ 0) :
    IsStrategySolvable (sudokuModel (strategyStepRel m cfg) S)
      (extractStates cfg σ ((eval_sscCSP_iff cfg S σ).mp heval).2 0) := by
  rcases (eval_sscCSP_iff cfg S σ).mp heval with ⟨hinit, hcore⟩
  rcases (eval_initConstraints_iff S σ).mp hinit with ⟨hS1, hS2⟩
  rcases extractStates_spec cfg σ hcore with ⟨hg0, hseq, _⟩
  rw [isStrategySolvable_iff]
  refine ⟨K, extractStates cfg σ hcore, rfl, ?_, ?_, ?_⟩
  · rw [sudokuModel_I, Set.mem_ofPred_eq, isInitialState_iff]
    exact ⟨hS1, hS2, hg0⟩
  · rw [sudokuModel_F, Set.mem_ofPred_eq, isFinalState_iff]
    exact hcomp
  · simpa [sudokuModel_R] using hseq

/-- **Automatic completion at horizon `K ≥ m ^ 6 - m ^ 4 + 1` (`K ≥ 649` for `m = 3`)**:
every satisfying assignment of `sscCoreCSP` at horizon `K ≥ m ^ 6 - m ^ 4 + 1` ends in a
completed final state (`main.tex:477-482`). -/
theorem final_state_of_sscCoreCSP_large_K {m K : ℕ} (hK : m ^ 6 - m ^ 4 + 1 ≤ K)
    (cfg : StrategyConfig) (σ : CSPVar m K → Fin (m ^ 2 + 1))
    (hcore : (sscCoreCSP m K cfg).eval (cspSem m) σ = true) :
    IsFinalState (extractStates cfg σ hcore (Fin.last K)) := by
  rcases extractStates_spec cfg σ hcore with ⟨_, hseq, hfin⟩
  rcases exists_stutter_le_bound (strategyStepRel m cfg) hK _ hseq with ⟨s₀, hg₀⟩
  have hfs₀ : IsFinalState (extractStates cfg σ hcore s₀.succ) := hfin s₀ hg₀
  have hlast := stutter_propagates (strategyStepRel m cfg) _ hseq s₀ hg₀ (Fin.last K) (by
    change s₀.val + 1 ≤ K
    exact s₀.isLt)
  rw [hlast]
  exact hfs₀

/-- **Main Equivalence Theorem (Section 4.4, `main.tex:553`)** for general block order `m ≥ 1`
and horizon `K ≥ m ^ 6 - m ^ 4 + 1`: the CSP instance `sscCSP m K cfg S` is satisfiable
if and only if the clue positions `S` admit strategy-solvable Sudoku clues. -/
theorem sscCSP_satisfiable_iff_strategySolvable {m K : ℕ} (hm : 1 ≤ m)
    (hK : m ^ 6 - m ^ 4 + 1 ≤ K) (cfg : StrategyConfig) (S : Finset (Cell m)) :
    (sscCSP m K cfg S).Satisfiable (cspSem m) ↔
      StrategySolvableClues (strategyStepRel m cfg) S := by
  constructor
  · rintro ⟨σ, heval⟩
    have hcore := ((eval_sscCSP_iff cfg S σ).mp heval).2
    have hcomp : ∀ c : Cell m, σ (.x c (Fin.last K)) ≠ 0 :=
      (isFinalState_iff _).mp (final_state_of_sscCoreCSP_large_K hK cfg σ hcore)
    exact (strategySolvableClues_iff _ _).mpr
      ⟨extractStates cfg σ hcore 0, strategySolvable_of_csp_completed cfg S σ heval hcomp⟩
  · intro hsol
    rw [strategySolvableClues_iff] at hsol
    rcases hsol with ⟨q₀, hq₀⟩
    rw [strategySolvable_iff_bounded] at hq₀
    rcases hq₀ with ⟨k, seq, hk, h0, hI, hF, hseq⟩
    simp only [sudokuModel_I, sudokuModel_F, sudokuModel_R, Set.mem_ofPred_eq] at hI hF hseq
    rw [isInitialState_iff] at hI
    rw [isTransitionSeq_iff] at hseq
    have hkK : k ≤ K := le_trans hk hK
    -- Pad `seq` of length `k ≤ K` to length `K` by repeating the final state `seq (Fin.last k)`.
    let pad : Fin (K + 1) → GridState m :=
      fun i ↦ if hi : i.val ≤ k then seq ⟨i.val, by omega⟩ else seq (Fin.last k)
    have hpad0 : pad 0 = q₀ := by
      simp only [pad, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact h0
    have hpad_seq : IsTransitionSeq (strategyStepRel m cfg) K pad := by
      rw [isTransitionSeq_iff]
      intro s
      by_cases hs : s.val + 1 ≤ k
      · have hs0 : s.val ≤ k := by omega
        have h1 : pad s.castSucc = seq ⟨s.val, by omega⟩ := by simp [pad, hs0]
        have h2 : pad s.succ = seq ⟨s.val + 1, by omega⟩ := by simp [pad, hs]
        rw [h1, h2]
        exact hseq ⟨s.val, by omega⟩
      · by_cases hs0 : s.val ≤ k
        · have hEq : s.val = k := by omega
          have h1 : pad s.castSucc = seq (Fin.last k) := by
            simp only [pad, Fin.val_castSucc, hs0, ↓reduceDIte]
            congr 1; exact Fin.ext hEq
          have h2 : pad s.succ = seq (Fin.last k) := by simp [pad, hs]
          rw [h1, h2]
          exact strategyStepRel_refl_of_isFinalState cfg hF
        · have h1 : pad s.castSucc = seq (Fin.last k) := by simp [pad, hs0]
          have h2 : pad s.succ = seq (Fin.last k) := by simp [pad, hs]
          rw [h1, h2]
          exact strategyStepRel_refl_of_isFinalState cfg hF
    have hpad_fin : ∀ s : Fin K,
        (pad s.castSucc).g = (pad s.succ).g → IsFinalState (pad s.succ) := by
      intro s hg
      have hlast : pad (Fin.last K) = pad s.succ :=
        stutter_propagates (strategyStepRel m cfg) pad hpad_seq s hg (Fin.last K) (by
          change s.val + 1 ≤ K; exact s.isLt)
      rw [← hlast]
      by_cases hKk : K ≤ k
      · have hEq : K = k := by omega
        have hp : pad (Fin.last K) = seq (Fin.last k) := by
          simp only [pad, Fin.val_last, hKk, ↓reduceDIte]
          congr 1; exact Fin.ext hEq
        rw [hp]; exact hF
      · have hp : pad (Fin.last K) = seq (Fin.last k) := by simp [pad, hKk]
        rw [hp]; exact hF
    refine ⟨assignOfSeq hm pad, (eval_sscCSP_iff cfg S _).mpr ⟨?_, ?_⟩⟩
    · rw [eval_initConstraints_iff]
      simp only [assignOfSeq_x, hpad0]
      exact ⟨hI.1, hI.2.1⟩
    · refine eval_sscCoreCSP_assignOfSeq hm cfg pad ?_ hpad_seq hpad_fin
      simpa [hpad0] using hI.2.2

/-- **Main Equivalence Theorem (Section 4.4, `main.tex:553`)**, specialized to standard
$9 \times 9$ Sudoku (`m = 3`), horizon `K = 649`, and the paper's three strategies
(naked singles, hidden singles, locked candidates). -/
theorem sscCSP_nine_satisfiable_iff (S : Finset (Cell 3)) :
    (sscCSP 3 649 paperStrategies S).Satisfiable (cspSem 3) ↔
      StrategySolvableClues (strategyStepRel 3 paperStrategies) S :=
  sscCSP_satisfiable_iff_strategySolvable (by decide) (by decide) paperStrategies S

/-- **Main Equivalence Theorem (Section 4.4, `main.tex:553`)** stated directly against the
exact Section 2.2 strategy transition relation `exactStrategyStepRel 3 paperStrategies`. -/
theorem sscCSP_nine_satisfiable_iff_exact (S : Finset (Cell 3)) :
    (sscCSP 3 649 paperStrategies S).Satisfiable (cspSem 3) ↔
      StrategySolvableClues (exactStrategyStepRel 3 paperStrategies) S :=
  (sscCSP_nine_satisfiable_iff S).trans
    (strategySolvableClues_strategyStepRel_iff_exact (by decide) paperStrategies S)

/-! ### Restriction Across Horizons (Section 5.2, `main.tex:584`) & Component Accessors -/

/-- **Horizon Antitonicity of Satisfiability (`main.tex:584`)**: if `sscCSP` is satisfiable at
horizon `K₂`, then it is satisfiable at every smaller horizon `K₁ ≤ K₂`. -/
theorem sscCSP_satisfiable_antitone {m K₁ K₂ : ℕ} (hm : 1 ≤ m) (hK : K₁ ≤ K₂)
    (cfg : StrategyConfig) (S : Finset (Cell m))
    (hsat : (sscCSP m K₂ cfg S).Satisfiable (cspSem m)) :
    (sscCSP m K₁ cfg S).Satisfiable (cspSem m) := by
  rcases hsat with ⟨σ, heval⟩
  rcases (eval_sscCSP_iff cfg S σ).mp heval with ⟨hinit, hcore⟩
  rcases (eval_initConstraints_iff S σ).mp hinit with ⟨hS1, hS2⟩
  rcases extractStates_spec cfg σ hcore with ⟨hg0, hseq, hfin⟩
  rw [isTransitionSeq_iff] at hseq
  let seq₁ : Fin (K₁ + 1) → GridState m :=
    fun i ↦ extractStates cfg σ hcore (Fin.castLE (Nat.add_le_add_right hK 1) i)
  refine ⟨assignOfSeq hm seq₁, (eval_sscCSP_iff cfg S _).mpr ⟨?_, ?_⟩⟩
  · rw [eval_initConstraints_iff]
    exact ⟨hS1, hS2⟩
  · refine eval_sscCoreCSP_assignOfSeq hm cfg seq₁ hg0 ?_ ?_
    · rw [isTransitionSeq_iff]
      intro s
      exact hseq (Fin.castLE hK s)
    · intro s hg
      exact hfin (Fin.castLE hK s) hg

/-- **Unsatisfiability Propagation (`main.tex:584`)**: once `sscCSP` is unsatisfiable at
horizon `K₁`, it remains unsatisfiable at every larger horizon `K₂ ≥ K₁`. -/
theorem sscCSP_unsat_mono {m K₁ K₂ : ℕ} (hm : 1 ≤ m) (hK : K₁ ≤ K₂)
    (cfg : StrategyConfig) (S : Finset (Cell m))
    (hunsat : ¬ (sscCSP m K₁ cfg S).Satisfiable (cspSem m)) :
    ¬ (sscCSP m K₂ cfg S).Satisfiable (cspSem m) :=
  fun hsat ↦ hunsat (sscCSP_satisfiable_antitone hm hK cfg S hsat)

/-- Placed digit of `extractStates` at `(c, k)` equals `σ (.x c k)`. -/
@[simp]
theorem extractStates_f {m K : ℕ} (cfg : StrategyConfig)
    (σ : CSPVar m K → Fin (m ^ 2 + 1))
    (hcore : (sscCoreCSP m K cfg).eval (cspSem m) σ = true)
    (k : Fin (K + 1)) (c : Cell m) :
    (extractStates cfg σ hcore k).f c = σ (.x c k) := by rfl

/-- Candidate membership of `extractStates` at `(c, n, k)` holds iff `(σ (.y c n k)).val = 1`. -/
theorem mem_extractStates_g {m K : ℕ} (cfg : StrategyConfig)
    (σ : CSPVar m K → Fin (m ^ 2 + 1))
    (hcore : (sscCoreCSP m K cfg).eval (cspSem m) σ = true)
    (k : Fin (K + 1)) (c : Cell m) (n : Fin (m ^ 2)) :
    n ∈ (extractStates cfg σ hcore k).g c ↔ (σ (.y c n k)).val = 1 := by
  simp [extractStates]

/-- Characterization of `yBoolConstraints` evaluation. -/
theorem eval_yBoolConstraints_iff {m K : ℕ} (σ : CSPVar m K → Fin (m ^ 2 + 1)) :
    (yBoolConstraints m K).eval (cspSem m) σ = true ↔
      ∀ (c : Cell m) (n : Fin (m ^ 2)) (k : Fin (K + 1)), (σ (.y c n k)).val ≤ 1 := by
  rw [csp_eval_eq_true_iff]
  unfold yBoolConstraints
  constructor
  · intro h c n k
    exact (eval_isBool σ _).mp (h _ (List.mem_flatMap.mpr
      ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨(c, n), mem_allCellDigits _, rfl⟩⟩))
  · intro h constr hmem
    rcases List.mem_flatMap.mp hmem with ⟨k, _, hc⟩
    rcases List.mem_map.mp hc with ⟨⟨c, n⟩, _, rfl⟩
    exact (eval_isBool σ _).mpr (h c n k)

/-- Characterization of `gridStateConstraints` evaluation. -/
theorem eval_gridStateConstraints_iff {m K : ℕ} (σ : CSPVar m K → Fin (m ^ 2 + 1)) :
    (gridStateConstraints m K).eval (cspSem m) σ = true ↔
      (∀ (k : Fin (K + 1)) (c : Cell m), ∃ n : Fin (m ^ 2), (σ (.y c n k)).val = 1) ∧
      (∀ (k : Fin (K + 1)) (c : Cell m) (n : Fin (m ^ 2)),
        (σ (.z (.s2Digit c n k))).val = 1 ↔ σ (.x c k) ≠ 0 ∧ σ (.x c k) ≠ n.succ) ∧
      (∀ (k : Fin (K + 1)) (c : Cell m) (n : Fin (m ^ 2)) (G : SudokuGroup m), c ∈ G.cells →
        ((σ (.z (.s2Group c n G k))).val = 1 ↔
          ∃ c' ∈ G.cells.erase c, σ (.x c' k) = n.succ)) := by
  rw [csp_eval_eq_true_iff]
  unfold gridStateConstraints
  constructor
  · intro h
    refine ⟨fun k c ↦ ?_, fun k c n ↦ ?_, fun k c n G hcG ↦ ?_⟩
    · have hc := h ⟨.anyTrue, (allDigits m).map fun n ↦ .y c n k⟩ (by
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_finRange k, ?_⟩
        simp only [List.mem_append, List.mem_map]
        left; left; exact ⟨c, mem_allCells c, rfl⟩)
      rw [eval_anyTrue] at hc
      rcases hc with ⟨v, hv, hval⟩
      rcases List.mem_map.mp hv with ⟨n, _, rfl⟩
      exact ⟨n, hval⟩
    · have hc := h ⟨.iffAnyEqOther n, [.z (.s2Digit c n k), .x c k]⟩ (by
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_finRange k, ?_⟩
        simp only [List.mem_append, List.mem_map]
        left; right; exact ⟨(c, n), mem_allCellDigits _, rfl⟩)
      exact (eval_iffAnyEqOther σ n _ _).mp hc
    · have hc := h ⟨.iffAnyEqDigit n,
          .z (.s2Group c n G k) :: (groupOtherCells m G c).map fun x ↦ .x x k⟩ (by
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_finRange k, ?_⟩
        simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        right; exact ⟨(c, n), mem_allCellDigits _, G, mem_groupsContaining.mpr hcG, rfl⟩)
      rw [eval_iffAnyEqDigit] at hc
      simpa using hc
  · rintro ⟨h1, h2, h3⟩ constr hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨k, _, hpart⟩
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hpart
    rcases hpart with (⟨c, _, rfl⟩ | ⟨⟨c, n⟩, _, rfl⟩) | ⟨⟨c, n⟩, _, G, hG, rfl⟩
    · rw [eval_anyTrue]
      rcases h1 k c with ⟨n, hn⟩
      exact ⟨.y c n k, List.mem_map.mpr ⟨n, mem_allDigits n, rfl⟩, hn⟩
    · exact (eval_iffAnyEqOther σ n _ _).mpr (h2 k c n)
    · rw [eval_iffAnyEqDigit]
      simpa using h3 k c n G (mem_groupsContaining.mp hG)

/-- Characterization of `step0YConstraints` evaluation. -/
theorem eval_step0YConstraints_iff {m K : ℕ} (σ : CSPVar m K → Fin (m ^ 2 + 1)) :
    (step0YConstraints m K).eval (cspSem m) σ = true ↔
      ∀ (c : Cell m) (n : Fin (m ^ 2)),
        (σ (.y c n 0)).val = 0 ↔
          (σ (.z (.s2Digit c n 0))).val = 1 ∨
            ∃ G : SudokuGroup m, c ∈ G.cells ∧ (σ (.z (.s2Group c n G 0))).val = 1 := by
  rw [csp_eval_eq_true_iff]
  unfold step0YConstraints
  have hz_iff : ∀ (c : Cell m) (n : Fin (m ^ 2)),
      (∃ v ∈ yZVarsZero m K c n, (σ v).val = 1) ↔
        (σ (.z (.s2Digit c n 0))).val = 1 ∨
          ∃ G : SudokuGroup m, c ∈ G.cells ∧ (σ (.z (.s2Group c n G 0))).val = 1 := by
    intro c n
    constructor
    · rintro ⟨v, hv, hval⟩
      simp only [yZVarsZero, List.mem_append, List.mem_singleton, List.mem_map,
        mem_groupsContaining] at hv
      rcases hv with rfl | ⟨G, hcG, rfl⟩
      · exact Or.inl hval
      · exact Or.inr ⟨G, hcG, hval⟩
    · rintro (hd | ⟨G, hcG, hg⟩)
      · exact ⟨.z (.s2Digit c n 0), by simp [yZVarsZero], hd⟩
      · exact ⟨.z (.s2Group c n G 0), by simp [yZVarsZero, hcG], hg⟩
  constructor
  · intro h c n
    have hc := (eval_notBoolIffOr σ _ _).mp
      (h _ (List.mem_map.mpr ⟨(c, n), mem_allCellDigits _, rfl⟩))
    exact hc.trans (hz_iff c n)
  · intro h constr hmem
    rcases List.mem_map.mp hmem with ⟨⟨c, n⟩, _, rfl⟩
    exact (eval_notBoolIffOr σ _ _).mpr ((h c n).trans (hz_iff c n).symm)

/-- Evaluation of `cellStepConstraints` implies `eq:xvar`, `eq:xvar_prev`, and `eq:yvar`. -/
theorem eval_cellStepConstraints_extract {m K : ℕ} (cfg : StrategyConfig)
    (σ : CSPVar m K → Fin (m ^ 2 + 1)) (c : Cell m) (k : Fin K)
    (h : (cellStepConstraints m K cfg c k).eval (cspSem m) σ = true) (n : Fin (m ^ 2)) :
    ((σ (.z (.xPrev c n k))).val = 1 ↔ σ (.x c k.castSucc) = n.succ) ∧
    (σ (.x c k.succ) = n.succ ↔ ∃ v ∈ xZVars m K cfg c n k, (σ v).val = 1) ∧
    ((σ (.y c n k.succ)).val = 0 ↔ ∃ v ∈ yZVarsStep m K cfg c n k, (σ v).val = 1) := by
  rw [csp_eval_eq_true_iff] at h
  refine ⟨?_, ?_, ?_⟩
  · exact (eval_iffEqDigit σ n _ _).mp (h _ (by unfold cellStepConstraints; simp))
  · exact (eval_eqDigitIffOr σ n _ _).mp (h _ (by unfold cellStepConstraints; simp))
  · exact (eval_notBoolIffOr σ _ _).mp (h _ (by unfold cellStepConstraints; simp))

/-- Membership of `xPrev` in `xZVars`. -/
theorem mem_xZVars_xPrev {m K : ℕ} (cfg : StrategyConfig) (c : Cell m)
    (n : Fin (m ^ 2)) (k : Fin K) :
    CSPVar.z (.xPrev c n k) ∈ xZVars m K cfg c n k := by
  simp [xZVars]

/-- Membership of `s2Digit` in `yZVarsStep`. -/
theorem mem_yZVarsStep_s2Digit {m K : ℕ} (cfg : StrategyConfig) (c : Cell m)
    (n : Fin (m ^ 2)) (k : Fin K) :
    CSPVar.z (.s2Digit c n k.succ) ∈ yZVarsStep m K cfg c n k := by
  simp [yZVarsStep]

/-- Membership of `lockedCand` in `yZVarsStep`. -/
theorem mem_yZVarsStep_lockedCand {m K : ℕ} (cfg : StrategyConfig)
    (hu : cfg.useLockedCandidates = true)
    (c : Cell m) (n : Fin (m ^ 2)) (k : Fin K) (A B : SudokuGroup m)
    (hinter : (A.cells ∩ B.cells).card = m) (hcBA : c ∈ B.cells \ A.cells) :
    CSPVar.z (.lockedCand A B n k) ∈ yZVarsStep m K cfg c n k := by
  simp [yZVarsStep, hu, hinter, Finset.mem_sdiff.mp hcBA]

/-- Decompose evaluation of `sscCoreCSP` into its five constituent constraint lists. -/
theorem eval_sscCoreCSP_parts {m K : ℕ} (cfg : StrategyConfig)
    (σ : CSPVar m K → Fin (m ^ 2 + 1)) :
    (sscCoreCSP m K cfg).eval (cspSem m) σ = true ↔
      (yBoolConstraints m K).eval (cspSem m) σ = true ∧
      (gridStateConstraints m K).eval (cspSem m) σ = true ∧
      (step0YConstraints m K).eval (cspSem m) σ = true ∧
      (lockedCandDefConstraints m K cfg).eval (cspSem m) σ = true ∧
      (∀ (k : Fin K) (c : Cell m),
        (cellStepConstraints m K cfg c k).eval (cspSem m) σ = true) ∧
      (finalConstraints m K).eval (cspSem m) σ = true := by
  unfold sscCoreCSP transitionConstraints
  simp only [csp_eval_append]
  have hflat :
      CSP.eval (cspSem m) σ ((List.finRange K).flatMap fun k ↦
          (allCells m).flatMap fun c ↦ cellStepConstraints m K cfg c k) =
          true ↔
        ∀ (k : Fin K) (c : Cell m),
          (cellStepConstraints m K cfg c k).eval (cspSem m) σ = true := by
    constructor
    · intro h k c
      rw [csp_eval_eq_true_iff] at h ⊢
      intro constr hc
      exact h constr (List.mem_flatMap.mpr
        ⟨k, List.mem_finRange k, List.mem_flatMap.mpr ⟨c, mem_allCells c, hc⟩⟩)
    · intro h
      rw [csp_eval_eq_true_iff]
      intro constr hmem
      rcases List.mem_flatMap.mp hmem with ⟨k, _, hk⟩
      rcases List.mem_flatMap.mp hk with ⟨c, _, hc⟩
      exact (csp_eval_eq_true_iff _ _ _).mp (h k c) constr hc
  rw [hflat]
  tauto

/-- Characterization of `lockedCandDefConstraints` evaluation. -/
theorem eval_lockedCandDefConstraints_iff {m K : ℕ} (cfg : StrategyConfig)
    (σ : CSPVar m K → Fin (m ^ 2 + 1)) :
    (lockedCandDefConstraints m K cfg).eval (cspSem m) σ = true ↔
      cfg.useLockedCandidates = true →
        ∀ (k : Fin K) (A B : SudokuGroup m) (n : Fin (m ^ 2)),
          (A.cells ∩ B.cells).card = m →
          ((σ (.z (.lockedCand A B n k))).val = 1 ↔
            ∀ c' ∈ A.cells \ B.cells, (σ (.y c' n k.castSucc)).val = 0) := by
  rw [csp_eval_eq_true_iff]
  unfold lockedCandDefConstraints
  by_cases hu : cfg.useLockedCandidates = true
  · simp only [hu, ↓reduceIte, true_implies]
    constructor
    · intro h k A B n hinter
      have hc := h _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_flatMap.mpr ⟨(A, B), mem_allLockedPairs.mpr hinter,
          List.mem_map.mpr ⟨n, mem_allDigits n, rfl⟩⟩⟩)
      rw [eval_iffAllFalse] at hc
      rw [hc]
      simp only [List.mem_map, mem_sdiffCells, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
    · intro h constr hmem
      rcases List.mem_flatMap.mp hmem with ⟨k, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨⟨A, B⟩, hAB, h2⟩
      rcases List.mem_map.mp h2 with ⟨n, _, rfl⟩
      rw [eval_iffAllFalse]
      simp only [List.mem_map, mem_sdiffCells, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact h k A B n (mem_allLockedPairs.mp hAB)
  · simp [hu]

/-- Characterization of `finalConstraints` evaluation. -/
theorem eval_finalConstraints_iff {m K : ℕ} (σ : CSPVar m K → Fin (m ^ 2 + 1)) :
    (finalConstraints m K).eval (cspSem m) σ = true ↔
      ∀ k : Fin K,
        (∀ (c : Cell m) (n : Fin (m ^ 2)), σ (.y c n k.castSucc) = σ (.y c n k.succ)) →
          ∀ c : Cell m, σ (.x c k.succ) ≠ 0 := by
  rw [csp_eval_eq_true_iff]
  unfold finalConstraints
  constructor
  · intro h k hyEq c
    have hc := h _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    simp only [Constraint.eval, List.map_append, List.map_map] at hc
    have hlen :
        ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length =
          ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.succ)).length := by simp
    have hlen_eq : (allCellDigits m).length =
        ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length := by simp
    rw [hlen_eq, cspSem_finalCheck_append _ _ _ hlen] at hc
    have hlist : (allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc) =
        (allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.succ) :=
      List.map_congr_left fun ⟨c', n'⟩ _ ↦ hyEq c' n'
    exact hc hlist (σ (.x c k.succ)) (List.mem_map.mpr ⟨c, mem_allCells c, rfl⟩)
  · intro h constr hmem
    rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩
    simp only [Constraint.eval, List.map_append, List.map_map]
    have hlen :
        ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length =
          ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.succ)).length := by simp
    have hlen_eq : (allCellDigits m).length =
        ((allCellDigits m).map (σ ∘ fun p ↦ .y p.1 p.2 k.castSucc)).length := by simp
    rw [hlen_eq, cspSem_finalCheck_append _ _ _ hlen]
    intro hlist x hx
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    apply h k
    · intro c' n'
      rcases List.mem_iff_getElem.mp (mem_allCellDigits (c', n')) with ⟨idx, hlt, hget⟩
      have hcongr := congrArg (fun l ↦ l[idx]?) hlist
      simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
        Option.some.injEq, hget] at hcongr
      exact hcongr

/-- Complete cell-level transition characterization for `cellStepConstraints` at `(c, k)`. -/
theorem eval_cellStepConstraints_spec {m K : ℕ} (cfg : StrategyConfig)
    (σ : CSPVar m K → Fin (m ^ 2 + 1)) (c : Cell m) (k : Fin K)
    (hy_le : ∀ (c' : Cell m) (n' : Fin (m ^ 2)) (t : Fin (K + 1)), (σ (.y c' n' t)).val ≤ 1)
    (hs2d : ∀ n : Fin (m ^ 2),
      (σ (.z (.s2Digit c n k.succ))).val = 1 ↔ σ (.x c k.succ) ≠ 0 ∧ σ (.x c k.succ) ≠ n.succ)
    (hs2g : ∀ (n : Fin (m ^ 2)) (G : SudokuGroup m), c ∈ G.cells →
      ((σ (.z (.s2Group c n G k.succ))).val = 1 ↔
        ∃ c' ∈ G.cells.erase c, σ (.x c' k.succ) = n.succ))
    (hlc : cfg.useLockedCandidates = true → ∀ (A B : SudokuGroup m) (n : Fin (m ^ 2)),
      (A.cells ∩ B.cells).card = m →
      ((σ (.z (.lockedCand A B n k))).val = 1 ↔
        ∀ c' ∈ A.cells \ B.cells, (σ (.y c' n k.castSucc)).val = 0))
    (hstep : (cellStepConstraints m K cfg c k).eval (cspSem m) σ = true) :
    let gOf : Fin (K + 1) → Cell m → Finset (Fin (m ^ 2)) :=
      fun t c' ↦ Finset.univ.filter fun n : Fin (m ^ 2) ↦ (σ (.y c' n t)).val = 1
    (∀ n : Fin (m ^ 2),
      σ (.x c k.succ) = n.succ ↔
        σ (.x c k.castSucc) = n.succ ∨
          (cfg.useNakedSingles = true ∧ NakedSingleCond (gOf k.castSucc) c n) ∨
          (cfg.useHiddenSingles = true ∧ HiddenSingleCond (gOf k.castSucc) c n)) ∧
    (∀ n : Fin (m ^ 2),
      n ∉ gOf k.succ c ↔
        n ∉ gOf k.castSucc c ∨
          S2Antecedent (fun c' ↦ σ (.x c' k.succ)) c n ∨
          (cfg.useLockedCandidates = true ∧ LockedCandidateCond (gOf k.castSucc) c n)) := by
  intro gOf
  rw [csp_eval_eq_true_iff] at hstep
  have hnotmem : ∀ (c' : Cell m) (n' : Fin (m ^ 2)) (t : Fin (K + 1)),
      n' ∉ gOf t c' ↔ (σ (.y c' n' t)).val = 0 := by
    intro c' n' t
    simp only [gOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := hy_le c' n' t
    omega
  constructor
  · intro n
    have hxp := (eval_iffEqDigit σ n (.z (.xPrev c n k)) (.x c k.castSucc)).mp
      (hstep _ (by unfold cellStepConstraints; simp))
    have hxv := (eval_eqDigitIffOr σ n (.x c k.succ) (xZVars m K cfg c n k)).mp
      (hstep _ (by unfold cellStepConstraints; simp))
    have hns : cfg.useNakedSingles = true →
        ((σ (.z (.nakedSingle c n k))).val = 1 ↔ NakedSingleCond (gOf k.castSucc) c n) := by
      intro hu
      have hc := (eval_iffAllFalse σ (.z (.nakedSingle c n k))
        ((otherDigits m n).map fun n' ↦ .y c n' k.castSucc)).mp
        (hstep _ (by unfold cellStepConstraints; simp [hu]))
      rw [hc, nakedSingleCond_iff]
      simp only [List.mem_map, mem_otherDigits, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact forall_congr' fun n' ↦ imp_congr_right fun _ ↦ (hnotmem c n' k.castSucc).symm
    have hhs : cfg.useHiddenSingles = true → ∀ G : SudokuGroup m, c ∈ G.cells →
        ((σ (.z (.hiddenSingle c n G k))).val = 1 ↔
          ∀ c' ∈ G.cells.erase c, n ∉ gOf k.castSucc c') := by
      intro hu G hcG
      have hc := (eval_iffAllFalse σ (.z (.hiddenSingle c n G k))
        ((groupOtherCells m G c).map fun c' ↦ .y c' n k.castSucc)).mp (hstep _ (by
        unfold cellStepConstraints
        simp only [hu, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_map]
        left; left; left; right
        exact ⟨n, mem_allDigits n, G, mem_groupsContaining.mpr hcG, rfl⟩))
      rw [hc]
      simp only [List.mem_map, mem_groupOtherCells, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact forall_congr' fun c' ↦ imp_congr_right fun _ ↦ (hnotmem c' n k.castSucc).symm
    rw [hxv]
    constructor
    · rintro ⟨v, hv, hval⟩
      simp only [xZVars, List.mem_append, List.mem_singleton] at hv
      rcases hv with (rfl | hvns) | hvhs
      · exact Or.inl (hxp.mp hval)
      · by_cases hu : cfg.useNakedSingles = true
        · simp only [hu, ↓reduceIte, List.mem_singleton] at hvns
          subst hvns
          exact Or.inr (Or.inl ⟨hu, (hns hu).mp hval⟩)
        · simp [hu] at hvns
      · by_cases hu : cfg.useHiddenSingles = true
        · simp only [hu, ↓reduceIte, List.mem_map, mem_groupsContaining] at hvhs
          rcases hvhs with ⟨G, hcG, rfl⟩
          exact Or.inr (Or.inr
            ⟨hu, (hiddenSingleCond_iff _ _ _).mpr ⟨G, hcG, (hhs hu G hcG).mp hval⟩⟩)
        · simp [hu] at hvhs
    · rintro (hf | ⟨hu, hns_c⟩ | ⟨hu, hhs_c⟩)
      · exact ⟨.z (.xPrev c n k), by simp [xZVars], hxp.mpr hf⟩
      · exact ⟨.z (.nakedSingle c n k), by simp [xZVars, hu], (hns hu).mpr hns_c⟩
      · rcases (hiddenSingleCond_iff _ _ _).mp hhs_c with ⟨G, hcG, hhs_g⟩
        exact ⟨.z (.hiddenSingle c n G k), by simp [xZVars, hu, hcG], (hhs hu G hcG).mpr hhs_g⟩
  · intro n
    have hyp := (eval_iffNotBool σ (.z (.yPrev c n k)) (.y c n k.castSucc)).mp
      (hstep _ (by unfold cellStepConstraints; simp))
    have hyv := (eval_notBoolIffOr σ (.y c n k.succ) (yZVarsStep m K cfg c n k)).mp
      (hstep _ (by unfold cellStepConstraints; simp))
    rw [hnotmem c n k.succ, hyv, hnotmem c n k.castSucc, s2Antecedent_iff_groups]
    constructor
    · rintro ⟨v, hv, hval⟩
      simp only [yZVarsStep, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, mem_groupsContaining] at hv
      rcases hv with ((rfl | rfl) | ⟨G, hcG, rfl⟩) | hvlc
      · exact Or.inl (hyp.mp hval)
      · rcases (hs2d n).mp hval with ⟨h0, hne⟩
        right; left; left
        refine ⟨(σ (.x c k.succ)).pred h0, ?_, (Fin.succ_pred _ h0).symm⟩
        intro hEq
        exact hne (by rw [← Fin.succ_pred (σ (.x c k.succ)) h0, hEq])
      · exact Or.inr (Or.inl (Or.inr ⟨G, hcG, (hs2g n G hcG).mp hval⟩))
      · by_cases hu : cfg.useLockedCandidates = true
        · simp only [hu, ↓reduceIte, List.mem_map, mem_lockedPairsFor] at hvlc
          rcases hvlc with ⟨⟨A, B⟩, ⟨hinter, hcBA⟩, rfl⟩
          refine Or.inr (Or.inr ⟨hu, (lockedCandidateCond_iff _ _ _).mpr ⟨A, B, hinter, hcBA, ?_⟩⟩)
          intro c' hc'
          exact (hnotmem c' n k.castSucc).mpr ((hlc hu A B n hinter).mp hval c' hc')
        · simp [hu] at hvlc
    · rintro (hprev | (⟨n', hne, hfc⟩ | ⟨G, hcG, c', hc', hfc'⟩) | ⟨hu, hlc_c⟩)
      · exact ⟨.z (.yPrev c n k), by simp [yZVarsStep], hyp.mpr hprev⟩
      · refine ⟨.z (.s2Digit c n k.succ), by simp [yZVarsStep], (hs2d n).mpr ?_⟩
        exact ⟨by rw [hfc]; exact Fin.succ_ne_zero n',
          by rw [hfc]; exact fun h ↦ hne (Fin.succ_injective _ h)⟩
      · exact ⟨.z (.s2Group c n G k.succ), by simp [yZVarsStep, hcG],
          (hs2g n G hcG).mpr ⟨c', hc', hfc'⟩⟩
      · rcases (lockedCandidateCond_iff _ _ _).mp hlc_c with ⟨A, B, hinter, hcBA, hlc_g⟩
        refine ⟨.z (.lockedCand A B n k),
          by simp [yZVarsStep, hu, hinter, Finset.mem_sdiff.mp hcBA],
          (hlc hu A B n hinter).mpr ?_⟩
        intro c' hc'
        exact (hnotmem c' n k.castSucc).mp (hlc_g c' hc')

end Papers.arxiv_2005_14098
