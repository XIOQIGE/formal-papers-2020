# Benchmarking 16-Element Quantum Search Algorithms on Superconducting Quantum Processors (`arXiv:2007.06539`)

Lean 4 formalization of the mathematical definitions, theoretical search-algorithm analyses, topology-aware circuit decompositions, partial-uncompute oracle identities, and end-to-end 5-qubit IBM Q Vigo benchmark circuits from Jan Gwinner, Marcin Briański, Wojciech Burkot, Łukasz Czerwiński, and Vladyslav Hlembotskyi, *"Benchmarking 16-element quantum search algorithms on superconducting quantum processors"* (`arXiv:2007.06539`).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of the canonical `Cslib.Quantum` and `Cslib.Circuits.Frontier` circuit framework (`cslib-frontier`).

## Source & Attribution

- **Title**: *Benchmarking 16-element quantum search algorithms on superconducting quantum processors*
- **Author(s)**: Jan Gwinner, Marcin Briański, Wojciech Burkot, Łukasz Czerwiński, Vladyslav Hlembotskyi
- **Copyright**: Copyright © 2020 Jan Gwinner, Marcin Briański, Wojciech Burkot, Łukasz Czerwiński, Vladyslav Hlembotskyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.06539 (`arXiv:2007.06539`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves under standard Lean axioms every formalizable mathematical definition, theoretical probability formula, circuit equivalence, `CNOT` gate count, coupling-graph compliance property, partial-uncompute invariance theorem, and full-space entanglement claim in `main.tex` (`arXiv:2007.06539`):

- **Formalized in full**: Definition 1 (`def:Drzewker`, recursive $D_j$ circuits), upstream Grover/BBBV complexity recalls, bitwise XOR oracle-alignment invariance, exact amplitude and measurement distributions for general $k$-qubit partial diffusion and two-block $D_2([k_1, k_2])$ schedules (including $D_2(4,3)$ and all 4-qubit benchmark algorithms), the success-probability hierarchy and modified-state counts, bipartite non-separability across all nontrivial bipartitions of the 4-qubit search space, native-`CNOT` decompositions of `SWAP` (`3`), `CZ` (`1`), Margolus (`3`), naïve vs. simplified line-topology `CCZ` (`12` vs. `8`), adjacent (`1`), separated (`7` vs. `3` with `q_1 = |0⟩` sharpness), and 3-qubit line (`10`) diffusors, IBM Q Vigo `14`-`CNOT` full and `11`-`CNOT` partial-uncompute 4-qubit oracles, and all five end-to-end 5-qubit IBM Q Vigo benchmark circuits (`12`, `24`, `26`, `28`, and `38` `CNOT`s).
- **Outside formal proof scope (empirical hardware measurements)**: Measured IBM Q processor shot counts, RMS error bars, execution times, and logistic/fixed-fidelity curve fits reported in Tables 1–2, Figures `fig:grover 4qubit`, `Fig:various`, `fig:efficiency`, and Appendix C (`Error Mitigation`) are experimental observations from physical hardware runs rather than mathematical theorems. The definition of the efficiency ratio $R = p_{\text{actual}} / p_{\text{theoretical}}$ (`efficiencyRatio`) and classical random baseline $1/16 = 6.25\%$ (`classicalRandomProb_four`) are formalized.

## Upstream Declarations Reused

The formalization builds directly on canonical `Mathlib` and `cslib-frontier` (`Cslib.Quantum`, `Cslib.Circuits.Frontier`) carriers and theorems without duplicating them:

- `Cslib.Quantum.Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Circuit.matrix`, `Circuit.eval`, `Circuit.run`, `Circuit.mapWires`, `place`, `unitaryEquiv`, `ket`, `measureProb` (`CslibFrontier.Computability.Circuit.Quantum.Basic`)
- `Cslib.Quantum.hadamardGate`, `pauliXGate`, `pauliZGate`, `cnotGate`, `phaseTGate`, `phaseGate`, `phaseShiftGate` (`CslibFrontier.Computability.Circuit.Quantum.Basic`, `PhaseGates`)
- `Cslib.Quantum.grover`, `grover_success`, `card_sub_two_le`, `regProb_run_grover` (`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`)
- `Cslib.Circuits.Frontier.twoQubitCount`, `TwoLocal`, `AllBondRankTwo`, `cnot_hasBondRankTwo` (`CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit`)
- `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Basic`)

## Module Structure

All declarations live in `namespace Papers.arxiv_2007_06539` and are re-exported by [`Papers/arxiv_2007_06539.lean`](Papers/arxiv_2007_06539/):

- [`Defs.lean`](Papers/arxiv_2007_06539/Defs.lean): wire embeddings, `uniformState`, `hadamardLayer`, `phaseOracleGate`, `singlePhaseOracle`, `diffusionGate`, `bitFlipGate`, recursive `drzewkerUnitary` and `drzewkerSchedule` (Definition 1), elementary gates (`phaseTdagGate`, `u3Gate`, `ryGate`, `swapGate`, `czGate`, `cczGate`, `ccczGate`, `margolusGate`), IBM Q Vigo coupling graph `vigoGraph`, `IsTopologyAware`, `IsNativeCnotTopologyAware`, `marginalProb`, `efficiencyRatio`, and `classicalRandomProb`.
- [`SearchAlgorithms.lean`](Papers/arxiv_2007_06539/SearchAlgorithms.lean): upstream Grover/BBBV recalls (`grover_query_complexity_upper`, `quantum_search_query_lower_bound`, `grover_sixteen_one_iter_regProb`), bitwise XOR oracle alignment (`evalSearchSchedule_prob_xor_alignment`, `average_xor_shifted_prob_eq`), general partial-diffusion and two-block `D_2([k₁, k₂])` formulas, `drzewker43_query_count_and_prob`, 4-qubit theoretical distributions, probability hierarchy, modified-state counts, and all-bipartition entanglement proofs.
- [`CircuitIdentities.lean`](Papers/arxiv_2007_06539/CircuitIdentities.lean): native-`CNOT` `SWAP` (`3`), `CZ` (`1`), Margolus (`3`), naïve (`12`) vs. simplified (`8`) line-topology `CCZ` (`ccz_cnot_reduction`), wire-lifting lemmas, `xMaskCircuit`, and `neg_diffusionGate_eq_hadamard_x_mcz`.
- [`Diffusors.lean`](Papers/arxiv_2007_06539/Diffusors.lean): `diffusorAdjCircuit` (`1` `CNOT`), `diffusorSeparatedNaiveCircuit` (`7` `CNOT`s) vs. `diffusorSeparatedImprovedCircuit` (`3` `CNOT`s) with `diffusorSeparated_cnot_reduction` and sharpness counterexample `diffusorSeparatedImproved_ne_at_ancilla_one`, and `diffusor3LineAncillaCircuit` (`10` `CNOT`s).
- [`VigoOracles.lean`](Papers/arxiv_2007_06539/VigoOracles.lean): IBM Q Vigo embeddings, `ccczWithAncillaCircuit` (`14` `CNOT`s), `oracleWithAncillaCircuit` (`14` `CNOT`s, oracle-independent), `oraclePartialCircuit` (`11` `CNOT`s), `oracleSecondCallUncomputeCircuit` (`11` `CNOT`s), `partialUncompute_marginal_eq_full`, and `twoCall_partialUncompute_cnot_savings`.
- [`VigoBenchmarks.lean`](Papers/arxiv_2007_06539/VigoBenchmarks.lean): end-to-end 5-qubit IBM Q Vigo circuits (`vigoTwoQubitDiffusorCircuit`, `vigoThreeQubitDiffusorCircuit`, `vigoTwoStepD2Circuit`, `vigoGroverFourQubitCircuit`, `vigoFullD2Circuit`), master summary theorem `vigo_benchmark_summary`, and non-degenerate joint witness `vigo_benchmark_nondegenerate_witness`.

## Source-to-Lean Mapping

All Lean declarations below reside in `namespace Papers.arxiv_2007_06539`.

| Source reference (`main.tex`) | Mathematical content | Lean declaration(s) |
| :--- | :--- | :--- |
| §1 (`main.tex:158, 169`) | Grover $O(\sqrt{N})$ upper bound, BBBV $\Omega(\sqrt{N})$ lower bound, classical random probability $1/16$ | `grover_query_complexity_upper`, `quantum_search_query_lower_bound`, `classicalRandomProb_four` |
| §2 (`main.tex:303`) | Bitwise XOR alignment $y \oplus x$ yields oracle-independent distributions | `evalSearchSchedule_prob_xor_alignment`, `drzewkerUnitary_prob_xor_alignment`, `average_xor_shifted_prob_eq` |
| §2 (`main.tex:197, 322`) | Single 4-qubit Grover iteration theoretical distribution (`121/256`, `484/1024`) | `grover_sixteen_one_iter_regProb`, `grover4State_prob`, `grover4State_marked_counts` |
| §2 (`Fig:various`, `main.tex:324–736, 780–786`) | Theoretical distributions of 4-qubit benchmarks, efficiency ratio $R$, probability comparisons, affected-state fractions (`4, 8, 16, 16`), full-space entanglement | `singleStepPartialDiffuser_prob`, `partial2State_prob`, `partial3State_prob`, `twoStepD2State_prob`, `fullD2State_prob`, `efficiencyRatio`, `twoStepD2_eq_partial3_gt_partial2`, `search_successProb_hierarchy`, `modified_state_counts`, `grover4State_entangled_all_bipartitions`, `twoStepD2State_entangled_all_bipartitions` |
| §3 Definition 1 (`def:Drzewker`, `main.tex:795–808`) | Recursive $D_j$ search circuit family for partition $\overline{k} = (k_1, \dots, k_m)$ and $2^j - 1$ oracle queries | `drzewkerUnitary`, `drzewkerSchedule`, `evalSearchSchedule_drzewkerSchedule`, `length_drzewkerSchedule` |
| §3 (`fig:drzewker`, `main.tex:869–883`) | $D_2$ for $\overline{k} = (4, 3)$ on 7 qubits (`3` queries, `7921/32768`) | `twoBlockStep1_apply`, `twoBlockStep2_apply`, `twoBlockStep3_apply`, `drzewker43_query_count_and_prob` |
| §3 (`fig:moracle`, `main.tex:730, 815, 885–935`) | Full (`14` `CNOT`s) vs. partial-uncompute (`11` `CNOT`s) 4-qubit oracles and marginal equivalence | `ccczWithAncillaCircuit`, `oracleWithAncillaCircuit`, `oraclePartialCircuit`, `oracleSecondCallUncomputeCircuit`, `partialUncompute_marginal_eq_full`, `twoCall_partialUncompute_cnot_savings` |
| §3 & App. B (`fig:topology`, `fig:figa_zmakiem`, `main.tex:936–966`) | IBM Q Vigo coupling graph and 28-`CNOT` 4-qubit Grover circuit | `vigoGraph`, `IsNativeCnotTopologyAware`, `vigoGroverFourQubitCircuit`, `vigoGroverFourQubitCircuit_twoQubitCount`, `vigoGroverFourQubitCircuit_topologyAware`, `vigoGroverFourQubitCircuit_prob` |
| App. B (`fig:margolus`, `main.tex:959, 970, 982–992`) | Native-`CNOT` `SWAP` (`3`), `CZ` (`1`), and Margolus (`3`) decompositions | `swapCnotCircuit_matrix`, `czCnotCircuit_matrix`, `margolusCircuit_matrix`, `margolusGate_eval_ket_ancilla_zero` |
| App. B (`fig:swap`, `fig:swap_simplified_better`, `main.tex:972–975, 994–1016`) | Naïve (`12` `CNOT`s) vs. simplified (`8` `CNOT`s) line-topology `CCZ` | `cczNaiveCircuit_matrix`, `cczSimplifiedCircuit_matrix`, `ccz_cnot_reduction` |
| App. B (`fig:better_diffusor`, `main.tex:976, 1017–1036`) | Adjacent (`1`), separated naïve (`7`) vs. ancilla-assisted (`3`) 2-qubit diffusors + `q_1 = |0⟩` sharpness, and 3-qubit line diffusor (`10`) | `diffusorAdjCircuit_eval`, `diffusorSeparatedNaiveCircuit_eval`, `diffusorSeparatedImprovedCircuit_eval`, `diffusorSeparated_cnot_reduction`, `diffusorSeparatedImproved_ne_at_ancilla_one`, `diffusor3LineAncillaCircuit_eval` |
| §2–3 (`Fig:various`, `fig:efficiency`, `main.tex:733, 845–854`) | All 5 compiled IBM Q Vigo benchmark circuits (`12, 24, 26, 28, 38` `CNOT`s) + joint witness | `vigoTwoQubitDiffusorCircuit`, `vigoThreeQubitDiffusorCircuit`, `vigoTwoStepD2Circuit`, `vigoGroverFourQubitCircuit`, `vigoFullD2Circuit`, `vigo_benchmark_summary`, `vigo_benchmark_nondegenerate_witness` |
