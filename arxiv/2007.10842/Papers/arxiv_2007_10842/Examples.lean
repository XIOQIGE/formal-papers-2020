module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cezar-Constantin Andrici, Ştefan Ciobâcă,
   "Who Verifies the Verifiers? A Computer-Checked Implementation of the DPLL Algorithm in
   Dafny", arXiv:2007.10842, https://arxiv.org/abs/2007.10842. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_10842.Solver

/-!
# Example 1, Figure 1 Layered Trace, and Non-Vacuity Witnesses (`arXiv:2007.10842`, Section 2)

This module formalizes Example 1 (`\label{theexample}`, `main.tex` lines 317–327) and the
three-layer assignments trace of Figure 1 (`\label{fig:stackpresentation}`, lines 393–417) of
Andrici and Ciobâcă (`arXiv:2007.10842`), together with a concrete non-degenerate unsatisfiable
3-variable formula and an unconditional joint-hypothesis non-vacuity witness inhabiting all
preconditions of the main data-structure and solver specification theorems.

## Main definitions

* `Papers.arxiv_2007_10842.exampleFormulaClauses`: the 7-variable, 5-clause CNF formula from
  Example 1 (`main.tex` lines 317–325).
* `Papers.arxiv_2007_10842.exampleWitness`: the 7-variable satisfying assignment
  `(true, false, false, true, true, false, true)` (`main.tex` line 326).
* `Papers.arxiv_2007_10842.figure1FinalState`: the 3-layer `FormulaState` obtained by
  deciding `x₁ := true` (triggering unit propagation of `¬x₂` and `¬x₃`), `x₄ := true`, and
  `x₅ := true` (Figure 1, lines 393–417).
* `Papers.arxiv_2007_10842.unsatFormulaClauses`: a concrete 3-variable, 4-clause unsatisfiable
  CNF formula exercising both unit propagation and backtracking.

## Main results

* `Papers.arxiv_2007_10842.example_satisfiable`, `example_solveMOMS_isSat`: verification of
  Example 1 and solver execution.
* `Papers.arxiv_2007_10842.figure1_trace_layers`: exact verification of all three decision
  layers, clause satisfaction, and unset tail variables `x₆, x₇` in Figure 1.
* `Papers.arxiv_2007_10842.unsatFormula_solveMOMS_eq_unsat`: concrete `UNSAT` verification.
* `Papers.arxiv_2007_10842.joint_nonvacuity_witness`: unconditional non-degenerate joint
  inhabitation of all preconditions of `increaseDecisionLevel_spec`, `setVariable_spec`,
  `setLiteral_spec`, `revertLastDecisionLevel_spec`, `stepWith_spec`, `solveWith_spec`,
  `dpllRecursive_isSat_iff`, and `valid_fitsInt32`.
-/

public section

namespace Papers.arxiv_2007_10842

open Cslib.Logic.PL FormulaState

/-! ### Example 1 (`\label{theexample}`, `main.tex` lines 317–327) -/

/-- The 7-variable, 5-clause formula of Example 1 (`main.tex` lines 317–325):
`(x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ ¬x₂) ∧ (x₂ ∨ ¬x₃) ∧ (x₂ ∨ x₄ ∨ x₅) ∧ (x₅ ∨ x₆ ∨ x₇)`. -/
@[expose] def exampleFormulaClauses : List (List ℤ) :=
  [[1, 2, 3], [-1, -2], [2, -3], [2, 4, 5], [5, 6, 7]]

/-- The truth assignment `(true, false, false, true, true, false, true)` witnessing
satisfiability of Example 1 (`main.tex` line 326). -/
@[expose] def exampleWitness : ℕ → Bool
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => true
  | 4 => true
  | 5 => false
  | 6 => true
  | _ => false

/-- Every literal in `exampleFormulaClauses` is valid for 7 variables. -/
theorem exampleFormulaClauses_valid :
    ∀ c ∈ exampleFormulaClauses, ∀ ℓ ∈ c, validLiteral 7 ℓ := by
  decide

/-- Example 1 (`\label{theexample}`, `main.tex` lines 317–327): `exampleWitness` satisfies
`toCNF exampleFormulaClauses`. -/
theorem example_eval_witness :
    (toCNF exampleFormulaClauses).eval exampleWitness = true := by
  decide

/-- Example 1 (`\label{theexample}`, `main.tex` lines 317–327): the 7-variable, 5-clause
formula is satisfiable. -/
theorem example_satisfiable : (toCNF exampleFormulaClauses).Satisfiable :=
  ⟨exampleWitness, example_eval_witness⟩

/-- The verified MOMS DPLL solver decides Example 1 as `SAT`. -/
theorem example_solveMOMS_isSat :
    (solveFormulaMOMS 7 exampleFormulaClauses).isSat = true :=
  (solveFormulaMOMS_isSat_iff exampleFormulaClauses_valid).mpr example_satisfiable

/-- The verified first-unset-literal DPLL solver decides Example 1 as `SAT`. -/
theorem example_solveFirst_isSat :
    (solveFormulaFirst 7 exampleFormulaClauses).isSat = true :=
  (solveFormulaWith_spec isValidLiteralSelector_chooseLiteralFirst
    exampleFormulaClauses_valid).2.2.mpr example_satisfiable

/-! ### Figure 1 (`\label{fig:stackpresentation}`, `main.tex` lines 393–417) -/

/-- State after Layer 0 of Figure 1: deciding `x₁ := true`, triggering unit propagation of
`¬x₂` (`x₂ := false`) and `¬x₃` (`x₃ := false`). -/
@[expose] def figure1Layer0State : FormulaState :=
  ((FormulaState.init 7 exampleFormulaClauses).increaseDecisionLevel).setLiteral 1 true

/-- State after Layer 1 of Figure 1: deciding `x₄ := true`. -/
@[expose] def figure1Layer1State : FormulaState :=
  (figure1Layer0State.increaseDecisionLevel).setLiteral 4 true

/-- Final state of Figure 1 after Layer 2 (`x₅ := true`), satisfying all 5 clauses while
leaving `x₆` and `x₇` unset. -/
@[expose] def figure1FinalState : FormulaState :=
  (figure1Layer1State.increaseDecisionLevel).setLiteral 5 true

private def fig1Step0 : FormulaState :=
  (FormulaState.init 7 exampleFormulaClauses).increaseDecisionLevel

private def fig1Layer0Raw : FormulaState :=
  ((fig1Step0.setVariable 0 true).setVariable 1 false).setVariable 2 false

private def fig1Layer1Raw : FormulaState :=
  (fig1Layer0Raw.increaseDecisionLevel).setVariable 3 true

private def fig1FinalRaw : FormulaState :=
  (fig1Layer1Raw.increaseDecisionLevel).setVariable 4 true

private theorem figure1Layer0State_eq : figure1Layer0State = fig1Layer0Raw := by
  have h1 : (fig1Step0.setVariable 0 true).findUnitLiteral? = some (-2) := by decide
  have hlt1 : (fig1Step0.setVariable 0 true).countUnset < fig1Step0.countUnset := by decide
  have h2 : ((fig1Step0.setVariable 0 true).setVariable 1 false).findUnitLiteral? = some (-3) := by
    decide
  have hlt2 : ((fig1Step0.setVariable 0 true).setVariable 1 false).countUnset <
      (fig1Step0.setVariable 0 true).countUnset := by decide
  have h3 : fig1Layer0Raw.findUnitLiteral? = none := by decide
  change fig1Step0.setLiteral 1 true = fig1Layer0Raw
  rw [setLiteral]
  change (match (fig1Step0.setVariable 0 true).findUnitLiteral? with
    | none => fig1Step0.setVariable 0 true
    | some u =>
      if _ : (fig1Step0.setVariable 0 true).countUnset < fig1Step0.countUnset then
        (fig1Step0.setVariable 0 true).setLiteral u true
      else fig1Step0.setVariable 0 true) = fig1Layer0Raw
  rw [h1]
  simp only [hlt1, ↓reduceDIte]
  rw [setLiteral]
  change (match ((fig1Step0.setVariable 0 true).setVariable 1 false).findUnitLiteral? with
    | none => (fig1Step0.setVariable 0 true).setVariable 1 false
    | some u =>
      if _ : ((fig1Step0.setVariable 0 true).setVariable 1 false).countUnset <
          (fig1Step0.setVariable 0 true).countUnset then
        ((fig1Step0.setVariable 0 true).setVariable 1 false).setLiteral u true
      else (fig1Step0.setVariable 0 true).setVariable 1 false) = fig1Layer0Raw
  rw [h2]
  simp only [hlt2, ↓reduceDIte]
  rw [setLiteral]
  change (match fig1Layer0Raw.findUnitLiteral? with
    | none => fig1Layer0Raw
    | some u =>
      if _ : fig1Layer0Raw.countUnset <
          ((fig1Step0.setVariable 0 true).setVariable 1 false).countUnset then
        fig1Layer0Raw.setLiteral u true
      else fig1Layer0Raw) = fig1Layer0Raw
  rw [h3]

private theorem figure1Layer1State_eq : figure1Layer1State = fig1Layer1Raw := by
  have h1 : fig1Layer1Raw.findUnitLiteral? = none := by decide
  change (figure1Layer0State.increaseDecisionLevel).setLiteral 4 true = fig1Layer1Raw
  rw [figure1Layer0State_eq, setLiteral]
  change (match fig1Layer1Raw.findUnitLiteral? with
    | none => fig1Layer1Raw
    | some u =>
      if _ : fig1Layer1Raw.countUnset < fig1Layer0Raw.increaseDecisionLevel.countUnset then
        fig1Layer1Raw.setLiteral u true
      else fig1Layer1Raw) = fig1Layer1Raw
  rw [h1]

private theorem figure1FinalState_eq : figure1FinalState = fig1FinalRaw := by
  have h1 : fig1FinalRaw.findUnitLiteral? = none := by decide
  change (figure1Layer1State.increaseDecisionLevel).setLiteral 5 true = fig1FinalRaw
  rw [figure1Layer1State_eq, setLiteral]
  change (match fig1FinalRaw.findUnitLiteral? with
    | none => fig1FinalRaw
    | some u =>
      if _ : fig1FinalRaw.countUnset < fig1Layer1Raw.increaseDecisionLevel.countUnset then
        fig1FinalRaw.setLiteral u true
      else fig1FinalRaw) = fig1FinalRaw
  rw [h1]

/-- Validity of `figure1Layer0State`. -/
theorem figure1Layer0State_valid : figure1Layer0State.Valid := by
  have h0 := init_valid exampleFormulaClauses_valid
  have hinc := increaseDecisionLevel_spec h0 (by decide)
    (fun h ↦ by rw [init_decisionLevel] at h; omega)
  have hlit : validLiteral fig1Step0.variablesCount 1 := by decide
  have hunset : fig1Step0.litVal 1 = -1 := by decide
  have hdl : 0 ≤ fig1Step0.decisionLevel := by decide
  exact (setLiteral_spec fig1Step0 hinc.1 hlit hunset hdl true).1

/-- Validity of `figure1Layer1State`. -/
theorem figure1Layer1State_valid : figure1Layer1State.Valid := by
  have h0 := figure1Layer0State_valid
  have hdl_lt : figure1Layer0State.decisionLevel <
      (figure1Layer0State.variablesCount : ℤ) - 1 := by
    rw [figure1Layer0State_eq]; decide
  have htop : figure1Layer0State.decisionLevel > -1 →
      figure1Layer0State.traceDLStart[figure1Layer0State.decisionLevel.toNat]?.getD 0 <
        figure1Layer0State.traceDLEnd[figure1Layer0State.decisionLevel.toNat]?.getD 0 := by
    rw [figure1Layer0State_eq]; intro _; decide
  have hinc := increaseDecisionLevel_spec h0 hdl_lt htop
  have hlit : validLiteral figure1Layer0State.increaseDecisionLevel.variablesCount 4 := by
    rw [figure1Layer0State_eq]; decide
  have hunset : figure1Layer0State.increaseDecisionLevel.litVal 4 = -1 := by
    rw [figure1Layer0State_eq]; decide
  have hdl : 0 ≤ figure1Layer0State.increaseDecisionLevel.decisionLevel := by
    rw [figure1Layer0State_eq]; decide
  exact (setLiteral_spec _ hinc.1 hlit hunset hdl true).1

/-- Validity of `figure1FinalState`. -/
theorem figure1FinalState_valid : figure1FinalState.Valid := by
  have h0 := figure1Layer1State_valid
  have hdl_lt : figure1Layer1State.decisionLevel <
      (figure1Layer1State.variablesCount : ℤ) - 1 := by
    rw [figure1Layer1State_eq]; decide
  have htop : figure1Layer1State.decisionLevel > -1 →
      figure1Layer1State.traceDLStart[figure1Layer1State.decisionLevel.toNat]?.getD 0 <
        figure1Layer1State.traceDLEnd[figure1Layer1State.decisionLevel.toNat]?.getD 0 := by
    rw [figure1Layer1State_eq]; intro _; decide
  have hinc := increaseDecisionLevel_spec h0 hdl_lt htop
  have hlit : validLiteral figure1Layer1State.increaseDecisionLevel.variablesCount 5 := by
    rw [figure1Layer1State_eq]; decide
  have hunset : figure1Layer1State.increaseDecisionLevel.litVal 5 = -1 := by
    rw [figure1Layer1State_eq]; decide
  have hdl : 0 ≤ figure1Layer1State.increaseDecisionLevel.decisionLevel := by
    rw [figure1Layer1State_eq]; decide
  exact (setLiteral_spec _ hinc.1 hlit hunset hdl true).1

/-- Figure 1 (`\label{fig:stackpresentation}`, `main.tex` lines 393–417): executing the paper's
decision sequence `x₁ := true`, `x₄ := true`, `x₅ := true` produces the exact three layers
`{(x₁, true), (x₂, false), (x₃, false)}`, `{(x₄, true)}`, `{(x₅, true)}`, satisfies all 5
clauses (`isEmpty = true`), and leaves `x₆` and `x₇` unset. -/
theorem figure1_trace_layers :
    figure1FinalState.Valid ∧
    figure1FinalState.decisionLevel = 2 ∧
    figure1FinalState.getDecisionLevel 0 = {(0, true), (1, false), (2, false)} ∧
    figure1FinalState.getDecisionLevel 1 = {(3, true)} ∧
    figure1FinalState.getDecisionLevel 2 = {(4, true)} ∧
    figure1FinalState.isEmpty = true ∧
    figure1FinalState.truthAssignment[5]?.getD (-1) = -1 ∧
    figure1FinalState.truthAssignment[6]?.getD (-1) = -1 := by
  refine ⟨figure1FinalState_valid, by rw [figure1FinalState_eq]; decide, ?_, ?_, ?_,
    by rw [figure1FinalState_eq]; decide,
    by rw [figure1FinalState_eq]; decide,
    by rw [figure1FinalState_eq]; decide⟩
  · rw [figure1FinalState_eq]
    ext p
    rw [mem_getDecisionLevel_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hlo : fig1FinalRaw.traceDLStart[0]?.getD 0 = 0 := by decide
    have hhi : fig1FinalRaw.traceDLEnd[0]?.getD 0 = 3 := by decide
    rw [hlo, hhi]
    constructor
    · rintro ⟨i, _, hi, rfl⟩
      rcases i with _ | _ | _ | i
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (by decide))
      · omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, by decide, by decide⟩
  · rw [figure1FinalState_eq]
    ext p
    rw [mem_getDecisionLevel_iff]
    simp only [Finset.mem_singleton]
    have hlo : fig1FinalRaw.traceDLStart[1]?.getD 0 = 3 := by decide
    have hhi : fig1FinalRaw.traceDLEnd[1]?.getD 0 = 4 := by decide
    rw [hlo, hhi]
    constructor
    · rintro ⟨i, hge, hlt, rfl⟩
      have : i = 3 := by omega
      subst this; decide
    · rintro rfl
      exact ⟨3, by decide, by decide, by decide⟩
  · rw [figure1FinalState_eq]
    ext p
    rw [mem_getDecisionLevel_iff]
    simp only [Finset.mem_singleton]
    have hlo : fig1FinalRaw.traceDLStart[2]?.getD 0 = 4 := by decide
    have hhi : fig1FinalRaw.traceDLEnd[2]?.getD 0 = 5 := by decide
    rw [hlo, hhi]
    constructor
    · rintro ⟨i, hge, hlt, rfl⟩
      have : i = 4 := by omega
      subst this; decide
    · rintro rfl
      exact ⟨4, by decide, by decide, by decide⟩

/-! ### Non-degenerate UNSAT witness -/

/-- A 3-variable, 4-clause unsatisfiable CNF formula `(x₁ ∨ x₂) ∧ (¬x₁ ∨ x₂) ∧ (¬x₂ ∨ x₃) ∧
(¬x₂ ∨ ¬x₃)`. -/
@[expose] def unsatFormulaClauses : List (List ℤ) :=
  [[1, 2], [-1, 2], [-2, 3], [-2, -3]]

/-- Every literal in `unsatFormulaClauses` is valid for 3 variables. -/
theorem unsatFormulaClauses_valid :
    ∀ c ∈ unsatFormulaClauses, ∀ ℓ ∈ c, validLiteral 3 ℓ := by
  decide

/-- `unsatFormulaClauses` is unsatisfiable. -/
theorem unsatFormula_not_satisfiable : ¬ (toCNF unsatFormulaClauses).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have h1 := hσ [(0, true), (1, true)] (by decide)
  have h2 := hσ [(0, false), (1, true)] (by decide)
  have h3 := hσ [(1, false), (2, true)] (by decide)
  have h4 := hσ [(1, false), (2, false)] (by decide)
  cases h0 : σ 0 <;> cases h1v : σ 1 <;> cases h2v : σ 2 <;>
    simp [Clause.eval, Literal.eval, h0, h1v, h2v] at h1 h2 h3 h4

/-- The verified MOMS DPLL solver returns `.unsat` on `unsatFormulaClauses`. -/
theorem unsatFormula_solveMOMS_eq_unsat :
    solveFormulaMOMS 3 unsatFormulaClauses = .unsat := by
  cases hres : solveFormulaMOMS 3 unsatFormulaClauses with
  | unsat => rfl
  | sat tau =>
    exfalso
    have hsat := (solveFormulaMOMS_isSat_iff unsatFormulaClauses_valid).mp (by simp [hres])
    exact unsatFormula_not_satisfiable hsat

/-! ### Unconditional joint-hypothesis non-vacuity witness -/

/-- Unconditional joint-hypothesis non-vacuity witness on the 7-variable, 5-clause mid-search
state `figure1Layer0State`: simultaneously inhabits all preconditions of
`increaseDecisionLevel_spec`, `setVariable_spec`, `setLiteral_spec`,
`revertLastDecisionLevel_spec`, `stepWith_spec`, `solveWith_spec`, `dpllRecursive_isSat_iff`,
and `valid_fitsInt32`, with a non-trivial partial assignment (3 variables set at decision
level 0, 4 variables unset, neither satisfied nor conflicted). -/
theorem joint_nonvacuity_witness :
    ∃ s : FormulaState,
      s.Valid ∧
      FitsInt32 s ∧
      s.variablesCount = 7 ∧
      s.clauses.length = 5 ∧
      0 ≤ s.decisionLevel ∧
      s.decisionLevel < (s.variablesCount : ℤ) - 1 ∧
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 ∧
      s.hasEmptyClause = false ∧
      s.isEmpty = false ∧
      validVariable s.variablesCount 3 ∧
      s.truthAssignment[3]?.getD (-1) = -1 ∧
      validLiteral s.variablesCount 4 ∧
      s.litVal 4 = -1 := by
  have hvars : figure1Layer0State.variablesCount = 7 := by rw [figure1Layer0State_eq]; decide
  have hcls : figure1Layer0State.clauses = exampleFormulaClauses := by
    rw [figure1Layer0State_eq]; decide
  have hfits : FitsInt32 figure1Layer0State := by
    refine valid_fitsInt32 figure1Layer0State_valid (by rw [hvars]; omega)
      (by rw [hcls]; change (5 : ℤ) < 2 ^ 31; omega) ?_
    rw [hcls]
    intro c hc
    have hle : c.length ≤ 3 := by
      simp only [exampleFormulaClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
    omega
  refine ⟨figure1Layer0State, figure1Layer0State_valid, hfits, hvars,
    by rw [figure1Layer0State_eq]; decide,
    by rw [figure1Layer0State_eq]; decide,
    by rw [figure1Layer0State_eq]; decide,
    by rw [figure1Layer0State_eq]; decide,
    by rw [figure1Layer0State_eq]; decide,
    by rw [figure1Layer0State_eq]; decide,
    by rw [hvars]; change (3 : ℕ) < 7; omega,
    by rw [figure1Layer0State_eq]; decide,
    by rw [figure1Layer0State_eq]; decide,
    by rw [figure1Layer0State_eq]; decide⟩

end Papers.arxiv_2007_10842
