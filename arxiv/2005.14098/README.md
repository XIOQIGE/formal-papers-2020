# Exact Method for Generating Strategy-Solvable Sudoku Clues (`arXiv:2005.14098`)

Lean 4 formalization of Kohei Nishikawa and Takahisa Toda, *Exact Method for Generating Strategy-Solvable Sudoku Clues* (`arXiv:2005.14098`, DOI `10.3390/a13070171`).

Every mathematical definition, proposition, corollary, strategy specification, CSP encoding equivalence, constraint-size reduction, incremental algorithm correctness theorem, and minimum-clue application in Sections 1–6 is formalized in `namespace Papers.arxiv_2005_14098` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Section 7 presents empirical solver timing benchmarks (`Sugar 2.3.3` and `MiniSat 2.0`), which are outside the scope of formal mathematical theorems.

## Source & Attribution

- **Title**: *Exact Method for Generating Strategy-Solvable Sudoku Clues*
- **Author(s)**: Kohei Nishikawa, Takahisa Toda
- **Copyright**: Copyright © 2020 Kohei Nishikawa, Takahisa Toda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.14098 (`arXiv:2005.14098`); DOI: https://doi.org/10.3390/a13070171
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview & Upstream Reuse

The entry point is `Papers/arxiv_2005_14098.lean`, which re-exports six submodules under `namespace Papers.arxiv_2005_14098`:

- `Papers/arxiv_2005_14098/Defs.lean`: General $m^2 \times m^2$ (and $9 \times 9$) Sudoku cells, groups, partial grids, proper Sudoku, grid states ($S_1, S_2$), state transition relations and models, Definitions 3.1–3.2 (strategy-solvability and SSC), Proposition 1, Corollary 1, Proposition 2, and the exact horizon bound $K = m^6 - m^4 + 1$ ($649$ for $9 \times 9$).
- `Papers/arxiv_2005_14098/Strategies.lean`: Concrete solving strategies (Naked Singles, Hidden Singles, Locked Candidates), transition-relation proofs, determinism, properness (unique Sudoku solution), and equivalence between the CSP-formula guards and exact Section 2.2 guards.
- `Papers/arxiv_2005_14098/CSPAlphabet.lean`: Finite CSP variable alphabet (`X`, `Y`, `Z`), relation tags, and computable semantics over `Fin (m ^ 2 + 1)`.
- `Papers/arxiv_2005_14098/CSPEncoding.lean`: Full Section 4 CSP encoding (`sscCSP`), soundness and completeness (`sscCSP_satisfiable_iff_strategySolvable`, `sscCSP_nine_satisfiable_iff`), and horizon monotonicity (`sscCSP_satisfiable_antitone`, `sscCSP_unsat_mono`).
- `Papers/arxiv_2005_14098/PrintedFormulas.lean`: Compiling standard-Lean-axioms counterexamples for two printed typographical discrepancies in Section 4 (`eq:lc` and `eq:s2-1`).
- `Papers/arxiv_2005_14098/Improvements.lean`: Section 5.1 clue-cell constraint reduction (`reducedSSCCSP`), Section 5.2 incremental Algorithm 1 (`incrementalSSC`), Section 6 minimum strategy-solvable Sudoku (`minCluesCSP`, `minStrategySolvableClues`), and concrete non-degenerate $9 \times 9$ 2-step witnesses.

The formalization directly reuses upstream canonical carriers and theorems from `PaperLib`, `Cslib`, and `CslibFrontier`:

- `PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration`: `Matrix.IsSudokuMatrixFinSq`, `Matrix.sudokuBlockEquiv`, `Matrix.cyclicSudokuMatrix`, `Matrix.isSudokuMatrix_cyclicSudokuMatrix`, `Matrix.isSudokuMatrixFinSq_reindex_sudokuBlockEquiv_iff`.
- `PaperLib.Combinatorics.Hypergraph.CriticalSets`: `Hypergraph.sudokuHypergraph`, `Hypergraph.isUniform_sudokuHypergraph`.
- `Cslib.Foundations.Semantics.LTS.Basic`: `Cslib.LTS`, `Cslib.LTS.MTr` (via `StateTransitionRelation.toLTS`).
- `CslibFrontier.Logics.Propositional.CSP`: `Cslib.Logic.PL.Constraint`, `Cslib.Logic.PL.CSP`, `CSP.eval`, `CSP.Satisfiable`, `CSP.relabel`, `CSP.eval_relabel`.

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2005_14098.*`) | Notes |
| :--- | :--- | :--- |
| §2.1 Sudoku grid, groups, proper Sudoku (`L176-194`) | `Cell`, `SudokuGroup`, `InSameGroup`, `ExtendsPartialGrid`, `IsProperSudoku`, `SudokuGroup.coe_cells_mem_sudokuHypergraph`, `SudokuGroup.exists_group_of_mem_sudokuHypergraph` | General $m^2 \times m^2$ bridged to `Matrix.IsSudokuMatrixFinSq` and `Hypergraph.sudokuHypergraph` |
| §2.2 Strategies: Naked Singles, Hidden Singles, Locked Candidates (`L195-231`) | `StrategyConfig`, `paperStrategies`, `NakedSingleCond`, `ExactNakedSingleCond`, `HiddenSingleCond`, `ExactHiddenSingleCond`, `LockedCandidateCond`, `strategyStepRel`, `exactStrategyStepRel` | Covers all subsets of strategies; proves determinism and properness (`strategySolvable_isProperSudoku`) |
| §3 Grid states $(f, g)$, $S_1, S_2$, initial & final states (`L250-296`) | `S2Antecedent`, `GridState`, `IsInitialState`, `IsFinalState`, `StateTransitionRelation`, `StateTransitionModel`, `sudokuModel`, `StateTransitionRelation.toLTS` | Monotonicity and stuttering property (`L281`) built into `StateTransitionRelation`; bridged to `Cslib.LTS` |
| Definition 3.1 (, `L297-300`) | `IsTransitionSeq`, `IsStrategySolvable` | Exact formalization of strategy-solvability |
| Definition 3.2 SSC (`L302-305`) | `HasStrategySolvableState`, `StrategySolvableClues` | Strategy-solvable Sudoku Clues decision/search problem |
| Proposition 1 (, `L326-337`) | `prop_state`, `prop_state_nine` | Proved for general $m^2 \times m^2$ and specialized to $9 \times 9$ |
| Corollary 1 (`L339-347`) | `corollary_final_state_is_sudoku_solution`, `corollary_final_state_is_sudoku_solution_nine`, `final_state_existsUnique_digit_in_group` | Final state `GridState.toSolutionMatrix` satisfies `Matrix.IsSudokuMatrixFinSq` |
| Proposition 2 (, `L351-361`) | `prop_bound`, `prop_bound_nine`, `strategySolvable_iff_bounded`, `strategySolvable_nine_iff_bounded` | Strict drop bound $k \le m^6 - m^4$ ($k \le 648$ for $9 \times 9$) and bounded-horizon equivalence $K = m^6 - m^4 + 1$ ($649$, `L477-482`) |
| §4.1–4.4 CSP encoding (`eq:init1`–`eq:lc`, `L383-559`) | `CSPVar`, `CSPRel`, `cspSem`, `sscCoreCSP`, `initConstraints`, `sscCSP`, `sscCSP_satisfiable_iff_strategySolvable`, `sscCSP_nine_satisfiable_iff`, `sscCSP_nine_satisfiable_iff_exact`, `isStrategySolvable_strategyStepRel_iff_exact` | Instantiates `Cslib.Logic.PL.CSP`; proves Hidden Single relaxation equivalence (`L508`) and repaired `eq:s2-1`/`eq:lc` |
| §5.1 Reduction of constraint size (`L563-569`) | `reducedSSCCSP`, `eval_reducedSSCCSP_of_sscCSP`, `strategySolvableClues_of_reducedSSCCSP`, `reducedSSCCSP_satisfiable_iff_sscCSP`, `reducedSSCCSP_nine_equisatisfiable` | Retains step-0 `eq:s2-1`/`eq:s2-2` on all cells (`L569`); equisatisfiable for all `StrategyConfig` |
| §5.2 Incremental approach & Algorithm 1 (, `L571-598`) | `sscCSP_satisfiable_antitone`, `sscCSP_unsat_mono`, `CompleteCSPSolver`, `nonempty_completeCSPSolver`, `incrementalSSC`, `incrementalSSC_sound_unsat`, `incrementalSSC_sound_sat`, `incrementalSSC_exact`, `incrementalSSC_nine_exact`, `small_K_incomplete_csp_witness` | Exact decision correctness for $K_{\min} \le K_{\max}$ and $K_{\max} \ge m^6 - m^4 + 1$ ($649$), plus $K = 1$ incomplete satisfiable witness |
| §6 Minimum strategy-solvable Sudoku (`L600-622`) | `MinCSPVar`, `minCluesCSP`, `minStrategySolvableClues`, `minCluesCSP_satisfiable_iff`, `minCluesCSP_satisfiable_iff_le_min`, `minCluesCSP_nine_satisfiable_iff_le_min`, `minStrategySolvableClues_eq_of_first_unsat`, `one_le_minStrategySolvableClues`, `minStrategySolvableClues_le_pow_four`, `minStrategySolvableClues_nine_le_78` | Exact threshold characterization and decremental-$\theta$ search correctness |
| Non-degenerate $9 \times 9$ witnesses | `witnessClueSetNine`, `card_witnessClueSetNine`, `twoStepNineWitness_exists`, `twoStepNineWitness_solvable` | Concrete 78-clue $9 \times 9$ grid solved in 2 steps with strict candidate drop $g_0 \ne g_1$ |

## Formalization Notes

1. **Index range in Formula `eq:s2-1` (`main.tex:527`, `arXiv:2005.14098`)**: The preceding prose (`main.tex:524`) specifies that for each fixed cell $(i, j)$, digit $n$, and step $k$, the auxiliary variable records whether some digit $n' \ne n$ ($1 \le n' \le 9$) is placed in cell $(i, j)$ at step $k$. In display `eq:s2-1` (`main.tex:527`), the disjunction subscript is printed as $n \ne n',\, 0 \le i, j < 9$ instead of $n \ne n',\, 1 \le n' \le 9$. Interpreting the disjunction literally over all cells $(i, j)$ of the grid makes even the trivially solvable full clue grid $S = \mathrm{univ}$ unsatisfiable for every horizon $K$, as verified under standard Lean axioms by `Papers.arxiv_2005_14098.literal_eq_s2_1_unsat_full_grid` (contrasting with `Papers.arxiv_2005_14098.strategySolvableClues_univ`). Our main encoding `Papers.arxiv_2005_14098.gridStateConstraints` follows the intended prose specification (`main.tex:524`) and yields the full equivalence theorems in `CSPEncoding.lean`.
2. **Quantifier connective in Formula `eq:lc` (`main.tex:545`, `arXiv:2005.14098`)**: Section 2.2 (`main.tex:222-223`) defines locked candidates for intersecting groups $A, B$ ($|A \cap B| = 3$) by requiring that *no* cell $(i', j') \in A \setminus B$ has $n$ as a candidate ($\bigwedge_{(i', j') \in A \setminus B} \lnot Y(i', j', n, k-1)$). Display `eq:lc` (`main.tex:545`) prints $\bigvee$ in place of $\bigwedge$. Under a literal disjunction, even the full clue grid $S = \mathrm{univ}$ becomes unsatisfiable for every $K \ge 1$, as verified under standard Lean axioms by `Papers.arxiv_2005_14098.literal_eq_lc_unsat_full_grid`. Our main encoding `Papers.arxiv_2005_14098.lockedCandDefConstraints` uses the conjunction specified in Section 2.2, restoring full soundness and completeness.
3. **Section 7 empirical benchmarks (`main.tex:623-700`)**: Section 7 reports experimental runtimes comparing the direct and incremental encodings on `Sugar 2.3.3` and `MiniSat 2.0`, along with counts of generated puzzles. These empirical timing observations are not formal theorems and are not formalized.
