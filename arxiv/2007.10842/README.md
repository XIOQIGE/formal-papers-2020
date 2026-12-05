# Who Verifies the Verifiers? A Computer-Checked Implementation of the DPLL Algorithm in Dafny

Lean 4 formalization of Cezar-Constantin Andrici and Ștefan Ciobâcă, *Who Verifies the Verifiers? A Computer-Checked Implementation of the DPLL Algorithm in Dafny* (`arXiv:2007.10842`). All formalizable definitions, data-structure invariants, imperative-style state operations, heuristics, solver correctness/termination theorems, machine-integer overflow bounds, and worked examples from the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Who Verifies the Verifiers? A Computer-Checked Implementation of the DPLL Algorithm in Dafny*
- **Author(s)**: Cezar-Constantin Andrici, Ștefan Ciobâcă
- **Copyright**: Copyright © 2020 Cezar-Constantin Andrici, Ștefan Ciobâcă (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.10842 (`arXiv:2007.10842`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

This package formalizes all mathematical and verification content of `arXiv:2007.10842` (Sections 1–3 and 6):

- **Propositional CNF semantics & canonical upstream bridge**: Signed DIMACS integer literals (`±(v + 1)`) are translated directly into canonical `Cslib.Logic.PL.Literal ℕ`, `Cslib.Logic.PL.Clause ℕ`, `Cslib.Logic.PL.CNF ℕ`, `Cslib.Logic.PL.CNF.eval`, and `Cslib.Logic.PL.CNF.Satisfiable` from `CslibFrontier.Logics.Propositional.CNF`. The verified MOMS DPLL solver is also proved equivalent to `Cslib.Algorithms.Lean.DPLL.solve` (via `Cslib.Algorithms.Lean.DPLL.isSat_solve_iff`) from `CslibFrontier.Algorithms.Lean.DPLL`.
- **Imperative data structures & class invariants (Section 3.1, Figure 2)**: All 13 fields of `trait DataStructures` (`FormulaState`) and all class invariant blocks (`ValidClauses`, `ValidAssignmentTrace`, `ValidTruthAssignment`, `ValidLiteralsCount`, `ValidLiteralsToClauses`, combined in `FormulaState.Valid`).
- **State-mutating operations (Section 3.2 & Section 6)**: Full Hoare specifications (`requires`/`modifies`/`ensures`/`decreases`) of `increaseDecisionLevel`, `setVariable`, `setLiteral` (with recursive unit propagation), `removeLastVariable` (Section 6 item 1, *Conclusion and Further Work*), `revertCurrentLayer`, and `revertLastDecisionLevel`.
- **Branching heuristics (Section 1)**: Sound selector interface `IsValidLiteralSelector`, first-unset-literal selector `chooseLiteralFirst`, and the verified Hooker–Vinay MOMS heuristic `chooseLiteralMOMS`.
- **DPLL search & verification (Section 2 Algorithm 1, Section 3.3, Figure 3)**: Mutually recursive `solveWith` / `stepWith` with all Figure 3 intermediate flowchart propositions, end-to-end soundness, completeness, and termination (`solveFormulaMOMS_isSat_iff`, `solveFormulaMOMS_sat`), direct functional Algorithm 1 (`dpllRecursive_isSat_iff`, which operates on `FormulaState` at `decisionLevel ≥ 0` and hence `variablesCount ≥ 1`, whereas the main verified solver `solveFormulaMOMS_isSat_iff` covers all `n : ℕ` including `n = 0`), and signed 32-bit machine-integer bounds (`valid_fitsInt32`).
- **Worked examples & non-vacuity (Section 2)**: Example 1, the exact three-layer trace of Figure 1, a concrete unsatisfiable 3-variable instance, and an unconditional joint-hypothesis non-vacuity witness (`joint_nonvacuity_witness`).

Out of formalization scope: the unverified DIMACS I/O parser/C# wrapper and the empirical BenchExec runtime benchmarks in Section 4 (`main.tex` lines 975–1236) contain no mathematical claims to prove.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2007_10842.Semantics` | DIMACS literal encoding, bridge to `Cslib.Logic.PL.CNF`, partial-assignment counters, `Extends`, `isSatisfiableExtend`, branching and unit-forcing laws |
| `Papers.arxiv_2007_10842.DataStructures` | 13-field `FormulaState` (Figure 2), `FormulaState.Valid` invariants (Section 3.1), `FormulaState.init`, and Figure 3 query invariants (`hasEmptyClause`, `isEmpty`, `findUnitLiteral?`) |
| `Papers.arxiv_2007_10842.Operations` | Verified implementations and full Hoare specs of `increaseDecisionLevel`, `setVariable`, `setLiteral`, `removeLastVariable`, `revertCurrentLayer`, and `revertLastDecisionLevel` |
| `Papers.arxiv_2007_10842.Heuristics` | `IsValidLiteralSelector`, `chooseLiteralFirst`, and Hooker–Vinay MOMS heuristic `chooseLiteralMOMS` |
| `Papers.arxiv_2007_10842.Solver` | Mutually recursive `solveWith` / `stepWith`, `solveFormulaMOMS`, equivalence with `Cslib.Algorithms.Lean.DPLL.solve`, Algorithm 1 `dpllRecursive`, and `Int32.t` overflow bounds |
| `Papers.arxiv_2007_10842.Examples` | Example 1, Figure 1 3-layer trace, concrete UNSAT witness, and unconditional `joint_nonvacuity_witness` |
| `Papers.arxiv_2007_10842` | Public re-export umbrella for the package |

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2007_10842` |
| :--- | :--- |
| Section 1 item 1, signed 32-bit `Int32.t` bounds (lines 274–277) | `Int32Range`, `FitsInt32`, `valid_fitsInt32` |
| Section 1, Hooker–Vinay MOMS branching heuristic (lines 296–299) | `IsValidLiteralSelector`, `chooseLiteralMOMS`, `isValidLiteralSelector_chooseLiteralMOMS`, `chooseLiteralMOMS_score_ge`, `chooseLiteralFirst` |
| Section 2, Example 1 (lines 317–327) | `exampleFormulaClauses`, `exampleWitness`, `example_eval_witness`, `example_satisfiable`, `example_solveMOMS_isSat`, `example_solveFirst_isSat` |
| Section 2, Algorithm 1 (lines 334–361) | `propagateUnitsLoop`, `propagateUnitsLoop_spec`, `dpllRecursive`, `dpllRecursive_isSat_iff` |
| Section 2, Figure 1 layered trace (lines 393–417) | `figure1Layer0State`, `figure1Layer1State`, `figure1FinalState`, `figure1_trace_layers` |
| Section 3.1, Figure 2 `trait DataStructures` (lines 452–474) | `FormulaState`, `FormulaState.init`, `FormulaState.init_valid` |
| Section 3.1, `valid()` class invariants (lines 514–600) | `FormulaState.ValidClauses`, `FormulaState.ValidAssignmentTrace`, `FormulaState.ValidTruthAssignment`, `FormulaState.ValidLiteralsCount`, `FormulaState.ValidLiteralsToClauses`, `FormulaState.Valid` |
| Section 3.2.1, `increaseDecisionLevel` & `getDecisionLevel` (lines 620–646) | `FormulaState.getDecisionLevel`, `FormulaState.increaseDecisionLevel`, `FormulaState.increaseDecisionLevel_spec` |
| Section 3.2.2, `setVariable` (lines 648–695) | `FormulaState.setVariable`, `FormulaState.setVariable_spec` |
| Section 3.2.3, `setLiteral`, `convertLVtoVI`, `getLiteralValue`, unit propagation (lines 697–745) | `convertLVtoBool`, `convertLVtoVI`, `getLiteralValue`, `FormulaState.findUnitLiteral?`, `FormulaState.findUnitLiteral?_some_spec`, `FormulaState.setLiteral`, `FormulaState.setLiteral_spec` |
| Section 3.2.4 & Section 6 item 1, `revertLastDecisionLevel` via `removeLastVariable` (lines 746–772, 1244–1251) | `FormulaState.removeLastVariable`, `FormulaState.removeLastVariable_spec`, `FormulaState.revertCurrentLayer`, `FormulaState.revertLastDecisionLevel`, `FormulaState.revertLastDecisionLevel_spec` |
| Section 3.3 & Figure 3, `isSatisfiableExtend`, `solve`, `step`, flowchart assertions (`propunsat`, `prop1`, `propfstsat`, `prop2`, `prop3`, `prop4`, `propsndsat`, `propfinal`, lines 781–974) | `isSatisfiableExtend`, `FormulaState.not_isSatisfiableExtend_of_hasEmptyClause`, `FormulaState.falseLiteralsCount_lt_length_of_not_hasEmptyClause`, `FormulaState.eval_completeAssignment_of_isEmpty`, `FormulaState.exists_unset_literal_of_not_hasEmptyClause_of_not_isEmpty`, `solveWith`, `stepWith`, `SolvePost`, `StepPost`, `solveWith_spec`, `stepWith_spec`, `solveFormulaWith_spec`, `solveFormulaMOMS_isSat_iff`, `solveFormulaMOMS_sat`, `solveFormulaMOMS_eq_cslib_dpll` |

## Formalization Notes

All compiled mathematical definitions, invariants, operations, and theorems in `arXiv:2007.10842` hold faithfully without repair. Three faithful representation choices bridge Dafny's imperative object model into pure functional Lean 4:

1. **Pure state-passing for `modifies this`**: Each mutating method in Sections 3.2–3.3 (`increaseDecisionLevel`, `setVariable`, `setLiteral`, `removeLastVariable`, `revertLastDecisionLevel`, `step`, `solve`) is formalized as a pure function returning the updated `FormulaState` (or `SatResult × FormulaState`), with every `requires`, `ensures`, frame condition, and `decreases` termination measure proved explicitly.
2. **Non-negative index/counter types with `Int32.t` overflow theorem**: Fields representing non-negative counts or array indices (`variablesCount`, `traceVariable`, `traceDLStart`, `traceDLEnd`, `trueLiteralsCount`, `falseLiteralsCount`, and occurrence-list indices) are typed in `ℕ` to avoid partial integer-to-natural casts, while `decisionLevel : ℤ`, `clauses : List (List ℤ)`, and `truthAssignment : Array ℤ` retain the paper's exact signed encodings (`-1`/`0`/`1` and `±(v + 1)`). Theorem `valid_fitsInt32` verifies that every scalar, literal, index, and counter stays within signed 32-bit bounds `[-2^31, 2^31 - 1]` whenever `variablesCount`, `clauses.length`, and all clause lengths are `< 2^31`.
3. **Literal multiplicity in clauses**: When updating `trueLiteralsCount` and `falseLiteralsCount` along `positiveLiteralsToClauses` and `negativeLiteralsToClauses`, `setVariable` and `removeLastVariable` add or subtract `c.count lit`. On duplicate-free clauses (`c.count lit = 1`), this reduces identically to `±1`, while strictly generalizing the invariant to arbitrary clause lists without requiring an extra duplicate-free precondition.
