# Formalization of `arXiv:2004.04170`

Lean 4 (`v4.36.0`) formalization of Kianna Wan, *"Exponentially faster implementations of Select(H) for fermionic Hamiltonians"* (`arXiv:2004.04170`, DOI `10.22331/q-2021-01-12-380`).

## Source & Attribution

- **Title**: *Exponentially faster implementations of Select(H) for fermionic Hamiltonians*
- **Author(s)**: Kianna Wan
- **Copyright**: Copyright © 2020 Kianna Wan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.04170 (`arXiv:2004.04170`); DOI: https://doi.org/10.22331/q-2021-01-12-380
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For any second-quantized Hermitian even-degree fermionic Hamiltonian $H$ on $n$ spin-orbitals in which every term involves at most $k$ distinct spin-orbitals, we formalize:

1. An ancilla-free layered Clifford+$T$ quantum circuit model built on `Cslib.Quantum` and `CslibFrontier.Computability.Circuit.Quantum`, tracking exact $T$-count, $T$-depth, Clifford-count, and Clifford-depth.
2. Exact Clifford+$T$ decompositions of `CCZ`, Toffoli ($T$-count $7$, $T$-depth $4$), Fredkin/`CSWAP`, phase-incorrect `CSWAP*` ($T$-count $4$, $T$-depth $4$ via $A = S^\dagger H T H S = e^{i(\pi/8)Y}$), and dirty-ancilla `C³Z`.
3. Ancilla-free logarithmic-depth gadgets: tree fanout CNOT, logarithmic-depth `Ladder` (Appendix A.3), multi-target controlled-`SWAP` toggle trick (Appendix A.1), parallel `CSWAP*` layers (Appendix A.2), `SwapUp` ($T$-count $\le 14(n-1)$, $T$-depth $\le 16\lceil\log_2 n\rceil$), and `SwapUp*` (exact $T$-count $4(n-1)$, exact $T$-depth $4\lceil\log_2 n\rceil$).
4. Jordan–Wigner creation, annihilation, and number operators, canonical anticommutation relations (CAR), hopping/pairing expansions, multi-pair `Ladder` conjugation, and CAR-based nonnegative LCU decomposition of arbitrary even-degree $k$-spin-orbital Hermitian fermionic Hamiltonians.
5. All six Table 1 circuit primitives (`Inject(Z)`, `Inject*(Z)`, `Inject-Select(Q)`, `Inject-Select*(Q)`, `Inject-Select(P)`, `Inject-Select*(P)`) together with their controlled variants.
6. Quadratic (`§2.1–§2.2`) and general-$k$ (`§2.3`) ancilla-free `Select(H)` circuits, the headline theorem `selectH_main_result`, asymptotic `Asymptotics.IsBigO` scaling theorems for fixed $k$ ($O(n)$ $T$- and Clifford-count, $O(\log n)$ $T$-depth, $O((\log n)^2)$ Clifford-depth), and concrete non-degenerate $k=2$ ($n=4$) and $k=4$ ($n=6$) Hamiltonian witnesses.

## Upstream Library Reuse

This formalization builds directly on upstream `Mathlib`, `Cslib`, and `CslibFrontier` declarations:

- `Cslib.Quantum`: `Gate`, `Qubits`, `ket`, `ket_apply`, `unitaryEquiv`, `unitaryEquiv_apply`, `Gate.hadamard`, `Gate.not`, `Gate.pauliZ`, `Gate.cnot`, `Gate.phaseT`
- `Cslib.Computability.Circuit.Quantum` / `CslibFrontier.Computability.Circuit.Quantum`: `PlacedGate`, `Circuit`, `Circuit.matrix`, `Circuit.eval`, `Circuit.IsOver`, `Circuit.mapWires`, `place`, `AgreeOff`, and `GateMatrix` lemmas
- `CslibFrontier.Foundations.Data.Nat.LogTwoRpow`: `Nat.clog_le_two_mul_logb` (used in the `O(\log n)` and `O((\log n)^2)` `Asymptotics.IsBigO` proofs)
- `Mathlib`: `Matrix`, `Matrix.unitaryGroup`, `Asymptotics.IsBigO`, `Real.log`, `Real.logb`, `Complex.exp`

## Module Structure

All public declarations live in `namespace Papers.arxiv_2004_04170` and are re-exported by `Papers/arxiv_2004_04170.lean`.

| Module | Contents |
|---|---|
| `CliffordT.lean` | Layered ancilla-free Clifford+$T$ circuits, gate algebra, and exact cost/depth metrics |
| `ParallelCircuits.lean` | Disjoint-wire commutativity, parallel layer merging (`parZip2`, `parCopies`), basis evaluation |
| `Decompositions.lean` | Exact Clifford+$T$ `CCZ`, Toffoli, `CSWAP`, `CSWAP*` ($A = e^{i(\pi/8)Y}$), and `C³Z` circuits |
| `FanoutCnot.lean` | Ancilla-free $O(\log m)$-depth binary-tree fanout CNOT circuit |
| `Ladder.lean` | Cascade `Ladder`, $O(\log n)$-depth suffix-XOR `logDepthLadderCircuit`, `Ladder` conjugation |
| `ToggleCSwap.lean` | Multi-target controlled-`SWAP` toggle trick (`toggleParallelCSwapCircuit`) |
| `JordanWigner.lean` | Jordan–Wigner operators, CAR identities, hopping/pairing expansions, Pauli strings |
| `ParallelCSwapStar.lean` | Ancilla-free parallel phase-incorrect `CSWAP*` layers (`parallelCSwapStarCircuit`) |
| `SwapUp.lean` | Ancilla-free `SwapUp` and phase-incorrect `SwapUp*` circuits with exact/bounded costs |
| `Fermionic.lean` | `FermionicHamiltonian`, CAR-based nonnegative LCU decomposition, `selectUnitary` |
| `InjectZ.lean` | `Select(Q)`, `Select(P)`, `Inject(Z)`, `Inject*(Z)`, controlled variants, Table 1 Rows 1–2 |
| `InjectSelect.lean` | `Inject-Select(Q)`, `Inject-Select*(Q)`, `Inject-Select(P)`, `Inject-Select*(P)`, Table 1 Rows 3–6 |
| `QuadraticSelect.lean` | Quadratic `Select(H)` circuits (§2.1–§2.2) and controlled quadratic `Select*(H)` |
| `SelectCircuit.lean` | General-$k$ `Select(H)` circuit (§2.3), exact costs, $k = 2$ (Footnote 7) and $k = 4$ corollaries |
| `MainResult.lean` | `selectH_main_result`, `Asymptotics.IsBigO` scaling theorems, non-degenerate $k = 2, 4$ witnesses |

## Correspondence with `main.tex`

All equation numbers and labels refer to `main.tex`.

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2004_04170.*`) |
|---|---|
| Abstract & §1 Main result (ll. 71, 97) | `selectH_main_result`, `selectKCircuit_tCount_isBigO`, `selectKCircuit_cliffordCount_isBigO`, `selectKCircuit_tDepth_isBigO`, `selectKCircuit_cliffordDepth_isBigO` |
| Eq. (1) `\label{selHdef}` (l. 90): $\textsc{Select}(H)$ | `selectUnitary`, `selectUnitary_eval_ket`, `eq_selectUnitary_of_eval_basis` |
| Eqs. (2)–(3) `\label{jw1}`, `\label{jw2}` (ll. 130–131): JW hopping & pairing | `jwAnnihilate`, `jwCreate`, `jw_car_aa`, `jw_car_cc`, `jw_car_ac`, `jw_hopping_eq`, `jw_pairing_eq` |
| Eq. (4) `\label{selH2}` (l. 138): quadratic $\textsc{Select}(H)$ spec | `quadTermUnitary`, `quadTermUnitary_eval_ket`, `selectQuadraticCircuit_eval_ket` |
| Eqs. (5)–(6) `\label{identity1}`, `\label{identity2}` (ll. 142–168): `Ladder` conjugation | `ladder_conj_z_pair`, `pauliY_mul_pauliZ`, `neg_pauliX_mul_pauliZ` |
| Eq. (7) `\label{SelQP}` (l. 180): $\textsc{Select}(Q)$, $\textsc{Select}(P)$ | `selectQCircuit`, `selectQCircuit_eval_ket`, `selectQ1Circuit`, `selectPCircuit`, `selectPCircuit_eval_ket` |
| Eq. (8) `\label{swapup}` (l. 189): $\textsc{SwapUp}$ spec | `swapUpCircuit`, `swapUpPerm`, `swapUpPerm_zero`, `swapUpCircuit_eval_ket` |
| Eq. (9) `\label{InjU}` (l. 192): $\textsc{Inject}(U)$ & $\textsc{Inject}(Z)$ | `injectCircuit`, `injectZCircuit`, `injectZCircuit_eval_ket` |
| Eq. (10) `\label{InjSelQ}` (l. 207): $\textsc{Inject-Select}(Q)$, $\textsc{Inject-Select}(P)$ | `injectSelectQCircuit`, `injectSelectQCircuit_eval_ket`, `injectSelectPCircuit`, `injectSelectPCircuit_eval_ket` |
| Eq. (11) `\label{selHcircuit0}` (l. 223): quadratic $\textsc{Select}(H)$ circuit | `selectQuadraticCircuit`, `selectQuadraticCircuit_eval_ket`, `selectQuadraticCircuit_costs` |
| Eq. (12) `\label{ladder}` (l. 236): cascade `Ladder` | `ladderCircuit`, `ladderCircuit_eval_ket`, `ladderCircuit_cliffordCount`, `ladderCircuit_cliffordDepth` |
| Table 1 `\label{table:costs}` Rows 1–2 (ll. 252–253): $\textsc{Inject}(Z)$ / $\textsc{Inject}^*(Z)$ | `table1_injectZ`, `table1_injectZStar`, `ctrlInjectZStarCircuit`, `ctrlInjectZStarCircuit_costs` |
| Table 1 `\label{table:costs}` Rows 3–4 (ll. 254–255): $\textsc{Inject-Select}(Q)$ / $\textsc{Inject-Select}^*(Q)$ | `table1_injectSelectQ`, `table1_injectSelectQStar`, `ctrlInjectSelectQStarCircuit`, `ctrlInjectSelectQStarCircuit_costs` |
| Table 1 `\label{table:costs}` Rows 5–6 (ll. 256–257): $\textsc{Inject-Select}(P)$ / $\textsc{Inject-Select}^*(P)$ | `table1_injectSelectP`, `table1_injectSelectPStar`, `ctrlInjectSelectPStarCircuit`, `ctrlInjectSelectPStarCircuit_costs` |
| §2.2 (ll. 274–293): $\textsc{SwapUp}^*$, $\textsc{Inject}^*(Z)$, $\textsc{Inject-Select}^*(Q/P)$, $48(n-1)$ quadratic circuit | `swapUpStarCircuit_eq_diag_mul_swapUp`, `injectZStarCircuit_matrix_eq`, `injectSelectQStarCircuit_eval_ket`, `injectSelectPStarCircuit_eval_ket`, `selectQuadraticStarCircuit`, `selectQuadraticStarCircuit_eval_ket`, `selectQuadraticStarCircuit_costs`, `ctrlSelectQuadraticStarCircuit` |
| Eq. (13) `\label{identity4}` (l. 304): multi-pair `Ladder` conjugation | `ladder_conj_z_pairs` |
| Eq. (14) `\label{number_operators}` (l. 319): $n_p = (I - Z_p)/2$ | `jwNumber`, `jwNumber_eq` |
| §2.3 & Eq. (15) `\label{hi}` (ll. 296–349): general-$k$ LCU & $\textsc{Select}(H)$ circuit | `FermionicHamiltonian`, `fermionicHamiltonian_lcu_decomp`, `selectKRegWidth`, `encodeCanonicalTerm`, `selectKCircuit`, `selectKCircuit_eval_canonicalTerm`, `selectKCircuit_costs`, `selectKCircuit_k4_costs` |
| Footnote 7 (l. 349): $k = 2$ exact constants ($64(n-1)+28$, $64\lceil\log_2 n\rceil+16$) | `selectKCircuit_k2_costs`, `witness_quadratic_hamiltonian`, `witness_quartic_hamiltonian` |
| Appendix A.1 Eq. (16) `\label{toggle}` (ll. 365–375): toggle trick & fanout CNOT | `fanoutCnotCircuit`, `fanoutCnotCircuit_eval_ket`, `toggleParallelCSwapCircuit`, `toggleParallelCSwapCircuit_eval_ket` |
| Appendix A.1 Eq. (17) `\label{swapup_circuit}` (ll. 377–405): $\textsc{SwapUp}$ circuit & costs | `toffoliCircuit`, `cswapCircuit`, `swapUpCircuit`, `swapUpCircuit_tCount_le`, `swapUpCircuit_tDepth_le`, `swapUpCircuit_cliffordCount_le`, `swapUpCircuit_cliffordDepth_le` |
| Appendix A.2 (ll. 407–416): `CSWAP*` ($A = e^{i(\pi/8)Y}$) & $\textsc{SwapUp}^*$ | `gateACircuit`, `gateACircuit_matrix_eq_exp_Y`, `cswapStarCircuit`, `cswapStarCircuit_matrix`, `parallelCSwapStarCircuit`, `swapUpStarCircuit`, `swapUpStarCircuit_tCount`, `swapUpStarCircuit_tDepth` |
| Appendix A.3 (ll. 418–434): $O(\log n)$-depth `Ladder` tree | `logDepthLadderCircuit`, `logDepthLadderCircuit_eval_ket`, `logDepthLadderCircuit_matrix_eq_ladderCircuit`, `logDepthLadderCircuit_cliffordCount_le`, `logDepthLadderCircuit_cliffordDepth_le` |

## Verification

Build and check the package with:

```bash
lake build
lake exe module-system Papers.arxiv_2004_04170
lake exe axioms --module Papers.arxiv_2004_04170
lake exe runLinter --no-build
```
