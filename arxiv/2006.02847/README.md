# Quantum Markov Chain Semantics for Quip-E Programs (`arXiv:2006.02847`)

Lean 4 (`v4.36.0`) formalization of Linda Anticoli and Leonardo Taglialegne,
*Quantum Markov Chain Semantics for Quip-E Programs* (`arXiv:2006.02847`).

All definitions, structural operational semantics rules, theorems, and Section 3.1 examples are
formalized in `namespace Papers.arxiv_2006_02847` and proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Markov Chain Semantics for Quip-E Programs*
- **Author(s)**: Linda Anticoli, Leonardo Taglialegne
- **Copyright**: Copyright © 2020 Linda Anticoli, Leonardo Taglialegne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.02847 (`arXiv:2006.02847`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

This formalization covers all mathematical definitions, structural operational semantics rules,
theorems, and self-contained translation examples in Sections 2 and 3 of `main.tex`
(`main.tex:113-766`). Section 4 and Appendices A–B describe the Haskell/Elm `Entangλe`
implementation and empirical QPMC tool runs referencing external `.hs`, `.qpmc`, and image files
not bundled in the LaTeX source, and contain no additional mathematical theorems.

Canonical upstream carriers reused directly:

- `Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap` (`CompletelyPositiveMap`, `→CP`) and
  `TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap` (`TauCeti.IsNPositive`) for completely
  positive superoperators $\mathcal{S}(\mathcal{H})$ and $\mathcal{S}^{\mathcal{I}}(\mathcal{H})$.
- `Mathlib.Analysis.CStarAlgebra.Matrix` and `Mathlib.Analysis.Matrix.Order` for the finite-dimensional
  C*-algebra and Loewner order on `Matrix ι ι ℂ`.
- `CslibFrontier.Foundations.Quantum.DensityMatrix` (`Cslib.Quantum.IsDensityMatrix`, `pureState`)
  and `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Cslib.Quantum.Qubits`, `Gate`,
  `PlacedGate`, `Gate.not`, `Gate.hadamard`).
- `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `MTr`, `CanReach`) for the Quip-E
  structural operational semantics.

## Module Structure

- `Papers/arxiv_2006_02847/Superoperator.lean`: finite-dimensional superoperators `SuperOp`,
  trace-preserving and trace-nonincreasing predicates (`TraceNonincreasingSuperOp`), trace-probability
  preorder (`SuperOp.Le`, `Ge`, `Equiv`), Kraus conjugation, unitary/placed-gate channels,
  single-qubit projective measurement channels `measSuperOp`, Pauli-$X$ and reset channels
  (`resetSuperOp_singleQubit_eq`, `pauliXSuperOp_comp_resetSuperOp_singleQubit_eq`), and
  `measSuperOp_add_ne_id`.
- `Papers/arxiv_2006_02847/QMC.lean`: unbundled `QuantumTransitionSystem`, `IsQMC`, `removeSelfLoops`,
  `IsAcyclic`, `pathSuperOp`, bundled `QuantumMarkovChain` (Definition 2.1), QCTL grammar
  (`QCTLComp`, `QCTLStateFormula`, `QCTLPathFormula`, Definition 2.2), and `qeval` / `qprob`.
- `Papers/arxiv_2006_02847/QuipE.lean`: Quip-E `Body` and tail-recursive `Program` syntax,
  Table 1 structural operational semantics (`Step`, `quipELTS`), decreasing weight (`Step.weight_lt`),
  acyclicity outside empty-body states (`not_mtr_self_of_isSome`, `Step.self_iff`), reachability
  of empty-body states (`exists_canReach_none`), outgoing-transition classification
  (`step_outgoing_cases`, `step_unique_label`), and finiteness of reachable configurations
  (`finite_canReach`).
- `Papers/arxiv_2006_02847/Semantics.lean`: `ReachableState`, Definition 3.1 (`quantumChain`),
  Lemma 3.1 (`quantumChain_isQMC`, `quantumChainQMC`), Definition 3.2 (`bodyChain`, `bodyQMC`),
  Definition 3.3 (`bodyQuasiQMC`, `bodyQuasiQMC_isAcyclic`, `bodyQuasiQMC_not_isQMC`),
  Definition 3.4 (`programChain`), and Theorem 3.1 (`programChain_isQMC`, `programQMC`).
- `Papers/arxiv_2006_02847/Examples.lean`: all five Section 3.1 translation examples
  (`exampleReset_transitions`, `exampleReset_state_mem`, `exampleHadamardMeas_transitions`,
  `exampleTwoMeas_transitions`, `exampleCond_transitions`, `exampleLoopProg_witness`), plus
  QCTL/`qprob` witnesses (`exampleQCTLFormula`, `exampleQProb_zeroState`).
- `Papers/arxiv_2006_02847.lean`: top-level umbrella re-exporting all submodules.

## Main Results Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2006_02847.*`) |
| :--- | :--- |
| §2.1.2 Superoperators & measurement channels (`main.tex:161-190`) | `SuperOp`, `SuperOp.conj`, `SuperOp.IsTracePreserving`, `isTracePreserving_sum_conj`, `isTraceNonincreasing_conj_of_sum_eq_one`, `unitarySuperOp` |
| §2.2 Quip-E grammar & `trc_C` (`main.tex:251-272`) | `Body`, `Program` |
| §2.2 Reset semantics (`main.tex:287-291`) | `resetSuperOp_singleQubit_eq`, `pauliXSuperOp_comp_resetSuperOp_singleQubit_eq` |
| §2.3 Trace-nonincreasing superoperators & $\lesssim$ (`main.tex:309-319`) | `TraceNonincreasingSuperOp`, `TraceNonincreasingSuperOp.trace_re_mem_Icc`, `SuperOp.Le`, `SuperOp.Ge`, `SuperOp.Equiv` |
| Definition 2.1 (`\label{qmcdef}`, `main.tex:323-332`) | `QuantumMarkovChain`, `QuantumTransitionSystem.IsQMC` |
| Definition 2.2 QCTL (`main.tex:341-348`) & `qeval`/`qprob` (`main.tex:356-359`) | `QCTLComp`, `QCTLStateFormula`, `QCTLPathFormula`, `qeval`, `qprob`, `qprob_mem_Icc` |
| §3 Table 1 Operational Semantics (`\label{table}`, `main.tex:394-434`) | `Step`, `quipELTS`, `step_outgoing_cases`, `step_unique_label`, `finite_canReach` |
| Definition 3.1 $QC(s)$ (`main.tex:443-452`) | `ReachableState`, `quantumChain` |
| Lemma 3.1 (`\label{pqc}`, `main.tex:454-479`) | `quantumChain_isQMC`, `quantumChainQMC` |
| Definition 3.2 $QC(\texttt{Body\_C})$ (`main.tex:482-484`) | `bodyChain`, `bodyChain_isQMC`, `bodyQMC` |
| Acyclicity outside empty-body states (`main.tex:487`) | `not_mtr_self_of_isSome`, `Step.self_iff` |
| Definition 3.3 $QC^-(\texttt{Body\_C})$ (`main.tex:489-492`) | `bodyQuasiQMC`, `bodyQuasiQMC_isAcyclic`, `bodyQuasiQMC_not_isQMC` |
| Definition 3.4 $QC(\texttt{trc\_C})$ (`main.tex:494-504`) | `programChain` |
| Theorem 3.1 (`main.tex:506-513`) | `programChain_isQMC`, `programQMC` |
| §3.1 Examples 5–9 (`main.tex:523-766`) | `exampleReset_transitions`, `exampleHadamardMeas_transitions`, `exampleTwoMeas_transitions`, `exampleCond_transitions`, `exampleLoopProg_witness` |

## Formalization Notes

- **Proof of Lemma 3.1 (`main.tex:464`, `arXiv:2006.02847`)**: In case (2) of the proof of
  Lemma 3.1, the paper states that the projector completeness identity $\sum_i M_i^k = \mathbb{I}$
  lifts to the superoperator equality $\sum_i \mathcal{M}_i^k = \mathcal{I}$. For any $n$-qubit
  register with $n \ge 1$, the sum $\mathcal{M}_0^k + \mathcal{M}_1^k$ is the computational-basis
  dephasing superoperator $\rho \mapsto M_0^k \rho M_0^k + M_1^k \rho M_1^k$, which zeroes
  off-diagonal coherences on $|+\rangle\langle+|$ and therefore differs from the identity
  superoperator $\mathcal{I}$ (proved in `Papers.arxiv_2006_02847.measSuperOp_add_ne_id`). The
  statement of Lemma 3.1 itself holds unconditionally because $\mathcal{M}_0^k + \mathcal{M}_1^k$
  is trace-preserving via $(M_0^k)^\dagger M_0^k + (M_1^k)^\dagger M_1^k = I$
  (`Papers.arxiv_2006_02847.isTracePreserving_measSuperOp_add`), which is all that Definition 2.1
  requires.
- **Sequential induction index in Lemma 3.1 (`main.tex:472`, `arXiv:2006.02847`)**: In case (6) of
  the proof of Lemma 3.1, the sequential rules of Table 1 (`main.tex:416-421`) decompose the first
  component `Body_C_1` of `Body_C_1 Body_C_2`, so the structural induction proceeds on `Body_C_1`
  (formalized via `Papers.arxiv_2006_02847.step_outgoing_cases`).
