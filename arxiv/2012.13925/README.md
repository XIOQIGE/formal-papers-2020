# Certified Quantum Computation in Isabelle/HOL (`arXiv:2012.13925`)

Lean 4 (`v4.36.0`) formalization of **Anthony Bordg, Hanna Lachnitt, and Yijun He**,
*"Certified Quantum Computation in Isabelle/HOL"* (`arXiv:2012.13925`, published in
*Journal of Automated Reasoning*, DOI `10.1007/s10817-020-09584-7`), proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Certified Quantum Computation in Isabelle/HOL*
- **Author(s)**: Anthony Bordg, Hanna Lachnitt, Yijun He
- **Copyright**: Copyright © 2020 Anthony Bordg, Hanna Lachnitt, Yijun He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13925v1 (`arXiv:2012.13925v1`); DOI: https://doi.org/10.1007/s10817-020-09584-7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2012_13925` and are exported via
`Papers/arxiv-2012.13925.lean`. The formalization builds directly on canonical quantum
computation carriers from `Mathlib` (`Matrix.unitaryGroup`, `Matrix.kronecker`,
`NormedSpace.exp` on `Matrix`) and `CslibFrontier` (`Cslib.Quantum.Qubits`,
`Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.prodState`,
`Cslib.Quantum.bell`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.Gate.cnotMatrix`,
`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ`,
`Cslib.Quantum.Gate.phaseT`, `Cslib.Quantum.hadamardTransform`,
`Cslib.Quantum.inner_eq_zero_or_eq_of_unitary_clone`, `Cslib.Quantum.teleportation`,
`Cslib.Quantum.deutschJozsa_separation`, and `Cslib.BitString.IsBalanced`).

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv-2012.13925/StatesGates.lean` | Sections 2–3 (`main.tex:117-334`) | `n`-qubit states (`QuantumState`, `stateQbit`), ket/bra matrices, unitary iff length-preserving, Hadamard, `cNOT`, Kronecker products of gates, Pauli/`S`/`T` gates, Bell states `|β₀₀⟩..|β₁₁⟩`, and entanglement |
| `Papers/arxiv-2012.13925/Measurements.lean` | Section 4 (`main.tex:335-402`) | `selectIndex`, `prob0`, `prob1`, `postMeas0`, `postMeas1`, normalization, 1- and 2-qubit partial measurement formulas, and Bell-state measurement correlations |
| `Papers/arxiv-2012.13925/NoCloning.lean` | Section 5.1 (`main.tex:408-450`) | `QuantumMachine`, `‖v‖² = ⟨v \| v⟩`, Cauchy–Schwarz inequality, No-Cloning Theorem (`no_cloning`), non-existence of universal cloners, and a CNOT computational-basis witness |
| `Papers/arxiv-2012.13925/Teleportation.lean` | Section 5.2 (`main.tex:451-490`) | Quantum teleportation protocol, uniform 2-bit Alice outcomes, explicit Bob corrections `{I, X, Z, ZX}`, and full 3-qubit state factorization `|a, b⟩ ⊗ |φ⟩` |
| `Papers/arxiv-2012.13925/DeutschJozsa.lean` | Section 5.3 (`main.tex:491-569`) | Coherent XOR oracle `U_f`, Deutsch's algorithm (`n = 1`), general `n`-qubit Deutsch–Jozsa algorithm, exact `n = 1` coincidence, and classical `2^{n-1} + 1` query lower bound |
| `Papers/arxiv-2012.13925/PrisonersDilemma.lean` | Section 5.4 (`main.tex:570-655`) | Eisert–Wilkens–Lewenstein Quantum Prisoner's Dilemma, `Û(θ, φ) ∈ SU(2)`, `Ĵ(γ) = exp(i γ D̂ ⊗ D̂ / 2)`, closed-form final state, payoffs, Nash equilibrium `(D̂, D̂)` at `γ = 0`, failure of `(D̂, D̂)` at `γ = π / 2`, and Nash + Pareto-optimal `(Q̂, Q̂)` at `γ = π / 2` |
| `Papers/arxiv-2012.13925/UnfairPrisonersDilemma.lean` | Section 6 (`main.tex:656-706`) | Unfair Quantum Prisoner's Dilemma: Equations (1)–(2), maximally entangled formulas `$_A = 3 - 2 sin θ` and `$_B = (1 + sin θ) / 2`, refutation of Eisert–Wilkens–Lewenstein's "miracle move" claim via Bob's "down-to-earth" move `Ê = Û(π / 2, 0)`, strict optimality of `Ê` on `[0, π]`, and complete `4 × 3` payoff table |

## Statement Correspondence

Every mathematical definition, lemma, and theorem presented in `main.tex`
is mapped 1-to-1 below:

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2012_13925.*`) |
| :--- | :--- |
| `locale state`, `def state_qbit`, `lem_state_to_state_qbit` (L147–163) | `QuantumState`, `stateQbit`, `QuantumState.mem_stateQbit`, `zero_not_mem_stateQbit` |
| `def ket_vec`, `def bra`, 1-/2-qubit normalization (L134–170, L205–218) | `ketCol`, `braRow`, `norm_superposition_oneQubit_iff`, `norm_superposition_twoQubit_iff` |
| `locale gate`, `lem_unitary_is_length_preserving` (L188–198) | `QuantumGate`, `unitary_is_length_preserving` |
| `lem_dagger_of_mat_on_ket`, `lem_length_preserving_is_unitary` (L202–228) | `dagger_of_mat_on_ket`, `dagger_of_toEuclideanCLM_ketCol`, `length_preserving_is_unitary` |
| `def H`, `lem_H_is_gate`, `lem_dagger_of_H`, basis action (L232–259) | `hadamardGate`, `hadamardGate_mem_unitaryGroup`, `hadamardGate_isHermitian`, `hadamardGate_ket0`, `hadamardGate_ket1`, `hadamardGate_superposition` |
| `def CNOT`, `lem_CNOT_is_gate`, basis action, Bell prep (L266–295) | `ket0_prodState_ket1`, `cnotGate`, `cnotGate_mem_unitaryGroup`, `cnotGate_isHermitian`, `cnotGate_ket`, `cnot_hadamard_ket00` |
| `lem_tensor_gate` (L298–301) | `kronecker_mem_unitaryGroup` |
| `def Bell_states`, `def prod_state`, `def entangled`, `lem_bell00_is_entangled2` (L306–331) | `bell00`, `bell01`, `bell10`, `bell11`, `IsProductState`, `IsEntangled`, `bell00_isEntangled`, `bell01_isEntangled`, `bell10_isEntangled`, `bell11_isEntangled` |
| Pauli `X, Y, Z`, `S`, `T` gates (L333) | `pauliXGate`, `pauliYGate`, `pauliZGate`, `phaseSGate`, `phaseSGate_mem_unitaryGroup`, `phaseTGate`, `phaseTGate_mem_unitaryGroup`, `phaseT_eq_submatrix_phaseTGate` |
| `def select_index`, `def prob0`, `def prob1`, `def post_meas0`, `def post_meas1` (L339–398) | `selectIndex`, `selectIndexNat`, `selectIndexNat_eq_selectIndex`, `prob0`, `prob1`, `prob0_add_prob1_of_norm`, `postMeas0`, `postMeas1`, `norm_postMeas0`, `norm_postMeas1`, `prob0_oneQubit`, `prob1_oneQubit`, `prob0_twoQubit_fst`, `prob1_twoQubit_fst`, `postMeas0_twoQubit_fst`, `postMeas1_twoQubit_fst` |
| Bell-state measurement probabilities and correlations (L400–401) | `bell00_single_meas_probs`, `bell01_single_meas_probs`, `bell10_single_meas_probs`, `bell11_single_meas_probs`, `bell00_correlated`, `bell10_correlated`, `bell01_anticorrelated`, `bell11_anticorrelated` |
| `locale quantum_machine`, `lem_cpx_vec_length_inner_prod`, `lem_cauchy_schwarz_ineq`, `thm_no_cloning` (L410–449) | `QuantumMachine`, `norm_sq_eq_inner_self`, `cauchy_schwarz_ineq`, `no_cloning`, `not_exists_universal_cloner`, `cnot_clones_computational_basis` |
| `def alice_out`, `def bob`, `lem_teleportation` (L454–488) | `teleportInitialState`, `alicePreMeasState`, `bobCorrection`, `bobCorrection_cases`, `bobDecode`, `teleportation_alice_uniform`, `teleportation_bob_qubit`, `teleportation_full_state`, `teleportation_exists_factor`, `teleportation_protocol` |
| `locale deutsch`, `def deutsch_algo`, `thm_deutsch_algo_is_correct`, `lem_deutsch_algo_eval_is_sum_mod_2` (L494–532) | `deutschOracle`, `deutschAlgo`, `deutschProb0`, `deutschProb1`, `deutschProb1_eq_xor`, `deutschProb0_eq_const`, `deutsch_algo_is_correct` |
| `locale bob_fun`, `locale jozsa`, `def jozsa_algo`, `thm_jozsa_algo_is_correct`, classical query bound (L535–568) | `IsConstant`, `xorOracle`, `xorOracle_ket`, `deutschJozsaAlgo`, `deutschJozsaProbZero`, `deutschJozsaProbZero_eq`, `deutschJozsa_is_correct`, `deutschJozsa_n_one_eq_deutsch`, `deutschJozsa_classical_lower_bound` |
| `locale prisoner`, `Û(θ, φ)`, `abbreviation J`, `lem_equation_one`, `def alice_payoff/bob_payoff` (L574–623) | `IsValidStrategy`, `strategyMatrix`, `strategyMatrix_mem_unitaryGroup`, `strategyMatrix_det`, `cooperateMat`, `defectMat`, `quantumMoveMat`, `entanglingOp`, `entanglingOp_mem_unitaryGroup`, `entanglingOp_eq_exp`, `finalState`, `finalState_apply_ff`, `finalState_apply_ft`, `finalState_apply_tf`, `finalState_apply_tt`, `alicePayoff`, `bobPayoff` |
| `def is_nash_eq`, `def is_pareto_opt`, `lem_separable_case_DD_is_nash_eq`, `lem_max_entangled_DD_is_not_nash_eq`, `lem_max_entangled_QQ_is_nash_eq`, `lem_max_entangled_QQ_is_pareto_optimal` (L627–651) | `IsNashEq`, `IsParetoOpt`, `separable_case_DD_is_nash_eq`, `max_entangled_DD_is_not_nash_eq`, `max_entangled_QQ_payoffs`, `max_entangled_QQ_is_nash_eq`, `max_entangled_QQ_is_pareto_optimal` |
| Unfair QPD Equations (1)–(2), `γ = π / 2` formulas, miracle-move refutation, `Ê = Û(π / 2, 0)` optimality, `4 × 3` payoff table (L660–702) | `miracleMat`, `downToEarthMat`, `downToEarthMat_apply`, `alicePayoff_miracle_classical`, `bobPayoff_miracle_classical`, `alicePayoff_max_entangled_miracle_classical`, `bobPayoff_max_entangled_miracle_classical`, `payoff_diff_max_entangled_miracle_classical`, `payoff_diff_min_at_downToEarth`, `miracle_vs_downToEarth_payoffs`, `not_miracle_move_guarantees_three`, `downToEarth_optimal_classical_response`, `downToEarth_strictly_better_classical_response`, `unfair_payoff_table` |

All mathematical definitions, equations, and theorems stated in `main.tex`
(including Equations (1)–(2) and all 12 entries of the Section 6 payoff table refuting
Eisert–Wilkens–Lewenstein's "miracle move" claim) are formalized verbatim without source
modifications; the Isabelle/HOL screenshot figures under `screenshots/` referenced by `main.tex`
are not bundled in the staged source archive.
