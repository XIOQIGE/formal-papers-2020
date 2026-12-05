# Tailoring Term Truncations for Electronic Structure Calculations Using a Linear Combination of Unitaries (`arXiv:2007.11624`)

Lean 4 formalization of the mathematical results in Richard Meister, Simon C. Benjamin, and
Earl T. Campbell, *"Tailoring Term Truncations for Electronic Structure Calculations Using a Linear
Combination of Unitaries"* (`arXiv:2007.11624`, DOI `10.22331/q-2022-02-02-637`).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2007_11624`, with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Tailoring Term Truncations for Electronic Structure Calculations Using a Linear Combination of Unitaries*
- **Author(s)**: Richard Meister, Simon C. Benjamin, Earl T. Campbell
- **Copyright**: Copyright © 2020 Richard Meister, Simon C. Benjamin, Earl T. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.11624 (`arXiv:2007.11624`); DOI: https://doi.org/10.22331/q-2022-02-02-637
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

The formalization covers all analytical definitions, equations, greedy insertion rules, lemmas,
and corollaries in `main.tex` (Sections 2–3 and Appendix B,
Lemmas 1–6 and 8, Corollaries 7, 9, and 10; empirical molecular benchmark plots and tables in
Sections 3–4 are numerical experiments rather than mathematical claims).

Upstream canonical carriers reused from `Mathlib` and `CslibFrontier`:

- Complex Hilbert spaces, bounded linear operators `ℋ →L[ℂ] ℋ`, Hilbert-space adjoints
  `ContinuousLinearMap.adjoint`, unitaries `unitary (ℋ →L[ℂ] ℋ)`, and operator exponentials
  `NormedSpace.exp` (`Mathlib.Analysis.InnerProductSpace.Adjoint`,
  `Mathlib.Analysis.Normed.Algebra.Exponential`).
- Computational basis kets `Cslib.Quantum.ket` and bipartite product states
  `Cslib.Quantum.prodState` (`CslibFrontier.Foundations.Quantum.Measurement`,
  `CslibFrontier.Foundations.Quantum.Bipartite`), bridged via `ancSysEquivProdState`.
- Stirling's factorial bound `Stirling.le_log_factorial_stirling` and standard asymptotics
  `Asymptotics.IsEquivalent`, `Asymptotics.IsTheta`, `Asymptotics.IsBigO`.

### Module Overview

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2007_11624/Defs.lean) | `LCUHamiltonian`, generalized `Truncation`, `timeEvolution`, `truncatedEvolution`, `normConst`, `fullErrorBound`, `errorBound`, `amplifiedOp`, `stepError`, and existence/uniqueness of `t_{L_vec}` (`existsUnique_timeStep`). |
| [Circuit.lean](Papers/arxiv_2007_11624/Circuit.lean) | Bipartite ancilla-system Hilbert space `AncSys`, `ancSysEquivProdState`, LCU walk `lcuWalk`, Householder unitary state preparation (`exists_unitary_prepare`), **Lemma 1** (`obliviousAmplitudeAmplification_pow`, `ampEfficiency_lt_one_of_ge_three`, `ampEfficiency_one_lt_two`, `ampEfficiency_two_lt_bound`, `fullTaylorTail_ampNormConst_one_lt`), **Lemma 2** (`lemma_action_A_op`, `lemma_action_A`, `lemma_action_A_lcu`), and Hilbert-space contraction bound `norm_amplifiedOp_le_one`. |
| [GateConstruction.lean](Papers/arxiv_2007_11624/GateConstruction.lean) | Multi-register ancilla `RegAnc`, factorized `tensorPrepare` (`P⋆`), controlled `controlledPrepare` (`P`), `regSelectBranch`, and **Lemma 3** (`lemma_p_star_operator`, `lemma_p_star`, `lemma_p_star_proj`, `exists_unitary_p_star`). |
| [ErrorBounds.lean](Papers/arxiv_2007_11624/ErrorBounds.lean) | Exact partial-order Taylor error bound (`norm_timeEvolution_sub_truncatedEvolution_le`), **Lemma 4** (`amplifiedOp_sub_unitary_eq`, `lemma_delta_L_of_le_one_third`, `lemma_delta_L`, and literal-statement counterexample `lemma_delta_L_literal_counterexample`), and **Lemma 5** (`lemma_error_repetitions`, `lemma_error_repetitions_totalTime`, `lemma_error_repetitions_general`). |
| [ErrorScaling.lean](Papers/arxiv_2007_11624/ErrorScaling.lean) | **Lemma 6** (`fullErrorBound_ge_term`, `fullErrorBound_le_two_mul_term`, `lt_log_inv_fullErrorBound`, `half_mul_log_le_log_inv_fullErrorBound`, `log_inv_fullErrorBound_le_five_mul_log`, `lemma_error_bound_isEquivalent`, `lemma_error_bound_isTheta`, `lemma_error_bound`) and **Corollary 7** (`fullOrderOfError`, `fullComplexity`, `coroll_epsilon_complexity_bounds`, `coroll_epsilon_complexity_isTheta`, `coroll_epsilon_complexity`). |
| [Greedy.lean](Papers/arxiv_2007_11624/Greedy.lean) | Greedy insertion gain (`LCUHamiltonian.insertionGain`, `normConst_inc_sub_eq_insertionGain`, `errorBound_sub_inc_eq_insertionGain`, `insertionGain_eq_tsum`), greedy schedule (`LCUHamiltonian.greedyTruncation`), Section 3 uniform-weight equivalence (`greedyTruncation_uniform_eq_full`), and uniform-weight global optimality (`errorBound_full_le_of_uniform`). |
| [Complexity.lean](Papers/arxiv_2007_11624/Complexity.lean) | **Lemma 8** (`minErrorBound`, `lemma_error_bound_eps_L_strict_sandwich`, `lemma_error_bound_eps_L`, `minErrorBound_uniform_eq_fullErrorBound`, `minErrorBound_dominant_bound`, `tendsto_minErrorBound_dominant`), **Corollary 9** (`modifiedComplexity`, `coroll_modified_complexity`, `coroll_modified_complexity_strict_lt`, `coroll_modified_complexity_isBigO`), **Corollary 10** (`totalComplexity`, `coroll_total_error_complexity`, `coroll_total_error_complexity_operator_error`), and concrete non-commuting Pauli Hamiltonian joint witness (`pauliTwoTerm_joint_witness`). |

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (in `Papers.arxiv_2007_11624`) |
| :--- | :--- |
| Section 2.1, Eq. (1)–(6) (`main.tex:88–103`) | `LCUHamiltonian`, `Truncation`, `LCUHamiltonian.hamiltonian`, `LCUHamiltonian.timeEvolution`, `LCUHamiltonian.truncatedEvolution`, `LCUHamiltonian.normConst` |
| Section 2.2, Eq. (7)–(13) (`main.tex:120–172`) | `lcuWalk`, `lcuWalk_proj_ancKet`, `lcuWalk_block_encoding`, `ampQ`, `ampA`, `obliviousAmplitudeAmplification_eq_exact`, `existsUnique_timeStep`, `timeStepInfty_le_of_normConst_eq_two` |
| Section 2.3 (`main.tex:174–215`) | `RegAnc`, `regZero`, `regSelectBranch`, `tensorPrepare`, `controlledPrepare` |
| Section 2.4 (`main.tex:231–250`) | `LCUHamiltonian.errorBound`, `LCUHamiltonian.stepError`, `norm_timeEvolution_sub_truncatedEvolution_timeStepInfty_le` |
| Section 2.5, Eq. (17) (`main.tex:252–258`) | `LCUHamiltonian.insertionGain`, `LCUHamiltonian.errorBound_sub_inc_eq_insertionGain`, `LCUHamiltonian.insertionGain_eq_tsum`, `LCUHamiltonian.greedyTruncation` |
| Section 3 uniform-weight observation (`main.tex:261`) | `LCUHamiltonian.greedyTruncation_uniform_eq_full`, `LCUHamiltonian.errorBound_full_le_of_uniform` |
| Appendix B, Lemma 1 (`lemma:amp`, `main.tex:1016–1038`) | `obliviousAmplitudeAmplification_pow`, `ampNormConst`, `ampNormConst_one`, `ampNormConst_isEquivalent`, `ampEfficiency`, `ampEfficiency_lt_one_of_ge_three`, `ampEfficiency_one_lt_two`, `ampEfficiency_two_lt_bound`, `fullTaylorTail_ampNormConst_one_lt` |
| Appendix B, Lemma 2 (`lemma:action_A`, `main.tex:1040–1057`) | `lemma_action_A_op`, `lemma_action_A`, `lemma_action_A_lcu`, `norm_amplifiedOp_le_one` |
| Appendix B, Lemma 3 (`lemma:p_star`, `main.tex:1060–1083`) | `lemma_p_star_operator`, `lemma_p_star`, `lemma_p_star_proj`, `exists_unitary_p_star` |
| Appendix B, Lemma 4 (`lemma:delta_L`, `main.tex:1085–1122`) | `amplifiedOp_sub_unitary_eq`, `lemma_delta_L_of_le_one_third`, `lemma_delta_L`, `lemma_delta_L_literal_counterexample` (see Formalization Notes) |
| Appendix B, Lemma 5 (`lemma:error_repetitions`, `main.tex:1124–1135`) | `norm_pow_sub_pow_le_mul_of_norm_le_one`, `lemma_error_repetitions`, `lemma_error_repetitions_totalTime`, `lemma_error_repetitions_general` |
| Appendix B, Lemma 6 (`lemma:error_bound`, `main.tex:1137–1157`) | `fullErrorBound_le_paper_bound`, `lt_log_inv_fullErrorBound`, `half_mul_log_le_log_inv_fullErrorBound`, `log_inv_fullErrorBound_le_five_mul_log`, `lemma_error_bound_isEquivalent`, `lemma_error_bound_isTheta`, `lemma_error_bound` |
| Appendix B, Corollary 7 (`coroll:epsilon_complexity`, `main.tex:1159–1178`) | `fullOrderOfError`, `fullComplexity`, `fullOrderOfError_bounds`, `coroll_epsilon_complexity_bounds`, `coroll_epsilon_complexity_isTheta`, `coroll_epsilon_complexity` |
| Appendix B, Lemma 8 (`lemma:error_bound_eps_L`, `main.tex:1180–1187`) | `LCUHamiltonian.minErrorBound`, `lemma_error_bound_eps_L_strict_sandwich`, `lemma_error_bound_eps_L`, `LCUHamiltonian.minErrorBound_uniform_eq_fullErrorBound`, `LCUHamiltonian.minErrorBound_dominant_bound`, `tendsto_minErrorBound_dominant` |
| Appendix B, Corollary 9 (`coroll:modified_complexity`, `main.tex:1189–1197`) | `LCUHamiltonian.modifiedComplexity`, `LCUHamiltonian.modifiedComplexity_sandwich`, `LCUHamiltonian.coroll_modified_complexity_strict_lt`, `coroll_modified_complexity`, `coroll_modified_complexity_isBigO` |
| Appendix B, Corollary 10 (`coroll:total_error_complexity`, `main.tex:1199–1207`) | `LCUHamiltonian.totalComplexity`, `coroll_total_error_complexity`, `coroll_total_error_complexity_operator_error` |

## Formalization Notes

- **Lemma 4 (`lemma:delta_L`, `main.tex:1085–1122`, `arXiv:2007.11624`)**:
  The displayed statement of Lemma 4 at `main.tex:1088` writes the unqualified bound
  `δ_{L_vec}(t_∞) ≤ ε_{L_vec}`, whereas Section 2.4 (`main.tex:240`) explicitly qualifies this
  relation as holding "up to order `ε_{L_vec}`" and the proof of Lemma 4 itself (`main.tex:1119`)
  concludes `δ_n ≤ ε_n + O(ε_n²)`. As a literal inequality without the quadratic remainder,
  `δ_{L_vec}(t_∞) ≤ ε_{L_vec}` does not hold even for non-scalar multi-term Hamiltonians with a
  non-empty truncation in the small-error regime (`ε_{L_vec} < 1 / 3`): for `H = I + Z` on `ℂ²`
  (`L = 2`, distinct unitaries `I ≠ Z`, `α_0 = α_1 = 1`) and the first-order full truncation
  `τ = Truncation.full 2 1` (`τ.entry 0 = 2 > 0`, `τ.cost = 2`), we have
  `ε_1 = 1 - log 2 ≈ 0.3069 < 1 / 3` while `δ_1(t_∞) ≥ ‖(U - Ã_1) |0⟩‖ ≈ 0.3362 > ε_1`. This is
  formally witnessed under standard Lean axioms by
  `Papers.arxiv_2007_11624.lemma_delta_L_literal_counterexample` in
  [ErrorBounds.lean](Papers/arxiv_2007_11624/ErrorBounds.lean). Following the paper's own proof at `main.tex:1111–1119`,
  we prove the exact algebraic identity (`amplifiedOp_sub_unitary_eq`) and the explicit
  quadratic-remainder bounds `δ_{L_vec}(t_∞) ≤ ε_{L_vec} + 4 ε_{L_vec}²` whenever
  `ε_{L_vec} ≤ 1 / 3` (`lemma_delta_L_of_le_one_third`) and
  `δ_{L_vec}(t_∞) ≤ ε_{L_vec} + 15 ε_{L_vec}²` unconditionally for every Hamiltonian and every
  truncation (`lemma_delta_L`), which suffices for all downstream applications in Corollary 10
  (`coroll_total_error_complexity_operator_error`).
