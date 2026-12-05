# Quantum Hoare Type Theory (`arXiv:2012.02154v1`)

Lean 4 (`v4.36.0`) formalization of Kartik Singhal, *Quantum Hoare Type Theory* (`arXiv:2012.02154v1`, 2020), covering Floyd–Hoare logic, classical Hoare Type Theory, Unruh's quantum relational/ghost-variable logic, the QHTT monad and syntactic calculus with type soundness, and verified quantum programming examples (Bell-state preparation, monolithic and modular quantum teleportation, Deutsch's algorithm, and fair coin toss).

## Source & Attribution

- **Title**: *Quantum Hoare Type Theory*
- **Author(s)**: Kartik Singhal
- **Copyright**: Copyright © 2020 Kartik Singhal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02154v1 (`arXiv:2012.02154v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

Root export module: `Papers/arxiv_2012_02154.lean` (namespace `Papers.arxiv_2012_02154`).

| Module | Paper Section(s) | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2012_02154/Defs.lean` | §2.3, §2.4 (Defs. 2.1–2.2), Table 1 | Quantum register states `QState`, basis states (`ket0`, `ket1`, `ketPlus`, `ketMinus`, `bell00`), all 7 Table 1 gates (`I`, `X`, `Y`, `Z`, `H`, `CX`, `CZ`), Unruh quantum predicates `QProp`, `stateSpan`, and `unitaryImage`. |
| `Papers/arxiv_2012_02154/HoareLogic.lean` | §2.1, §2.2 | Classical Floyd–Hoare logic (`ImpCmd`, `HoareTriple`, `HoareDeriv`, soundness and completeness `hoareDeriv_iff_hoareTriple`, bridge to `Cslib.DataStructure.StateTransitionSpec.Hoare`) and classical Hoare Type Theory (`ST`, `GhostST`, monad laws). |
| `Papers/arxiv_2012_02154/QuantumLogic.lean` | §2.4 | Register splitting (`splitRegEquiv`, `splitState`, `embedProd`, `placeOn`), lifted subspace predicates (`memSubspace`) with Quantum Frame Law, `stateEq`, `quantumEq` (`≡_q`), `classicalEq` (`≡_{cl}`), ghost predicates (`IsSeparableOn`, `IsClassicalOn`, `uniformWithGhost`), and separation witnesses (`quantum_logic_witnesses`). |
| `Papers/arxiv_2012_02154/QHTT.lean` | §3.1, §3.2, App. A–B | Single-/two-qubit placement (`stateEq1`, `stateEq2`, `place1`, `place2`), primitive operations (`initIso`, `measPurify`, `ctrl1On`) with Deferred Measurement Equivalence (`deferred_measurement_equiv`), QHTT monads (`QST`, `GhostQST`, monad laws), and deeply embedded syntax/statics (`QTyp`, `ValidType`, `QComp`, `QCompTyping`) with type soundness (`qcomp_type_soundness`). |
| `Papers/arxiv_2012_02154/Examples.lean` | §3.3.1–§3.3.3, Figs. 1–2 | Bell-state preparation (`bell00QST`, `bell00Comp_typing`, `bell00Circuit_run`), monolithic teleportation (`teleportQST`, `teleportQST_classical`, `teleportQST_entangled`), Born-rule recalls, and compositional modular teleportation (`aliceQST`, `bobQST`, `modularTeleport_correct`). |
| `Papers/arxiv_2012_02154/Algorithms.lean` | §3.3.4, §4, Fig. 3 | Higher-order Deutsch's algorithm (`deutschOracle`, `IsDeutschOracle`, `deutschQST`, `deutschQST_constant`, `deutschQST_balanced`, sharpness `deutsch_basis_subspace_spec_insufficient`, query-complexity recall) and fair coin toss (`coinTossQST`, `coinToss_measure_uniform`, `coinToss_purified_uniformWithGhost`, `ketPlus_pureState_ne_maxMixed`). |

## Mapping to Source Paper (`main.tex`)

| Paper Item (`main.tex`) | Formalized Declaration(s) (`Papers.arxiv_2012_02154.*`) |
| :--- | :--- |
| §2.1 Floyd–Hoare logic, rules & `{x=1} x:=5 {x>0}` (`main.tex:250-291`) | `ImpCmd`, `HoareTriple`, `HoareDeriv`, `hoareDeriv_iff_hoareTriple`, `hoareDeriv_to_cslibHoare`, `example_assign_five_deriv` |
| §2.2 Hoare Type Theory `ST` monad & ghost variables (`main.tex:292-316`) | `ST`, `GhostST`, `ST.ret`, `ST.bind`, `ST.conseq`, `ST.bind_ret_left`, `ST.bind_ret_right`, `ST.bind_assoc`, `assignFiveST` |
| §2.3 Qubit states, normalization, Table 1 gates & Bell state (`main.tex:318-438`, Table 1) | `QState`, `qubit_superposition`, `qubit_norm_eq_one_iff`, `gateI`, `gateX`, `gateY`, `gateZ`, `gateH`, `gateCX`, `gateCZ`, `gateH_ket0`, `gateH_ket1`, `gateCX_ketPlus_ket0`, `bell00_measure_probs`, `bell00_not_separable` |
| §2.4 Defs. 2.1–2.2 Quantum predicates & span (`main.tex:443-458`) | `QProp`, `isClosed_qProp`, `qProp_trivial_bounds`, `stateSpan`, `stateSpan_is_smallest_closed`, `qProp_sup_eq_span_union`, `mem_span_singleton_iff_global_phase` |
| §2.4 Register predicates `∈_q`, `=_q`, `≡_q`, `≡_{cl}` (`main.tex:459-470`) | `memSubspace`, `unitaryImage_placeOn_memSubspace`, `unitaryImage_placeOn_memSubspace_disjoint`, `stateEq`, `quantumEq`, `classicalEq`, `classicalEq_le_quantumEq` |
| §2.4 Ghost predicates `sep`, `class`, `uniform` (`main.tex:471-478`) | `addGhost`, `IsSeparableOn`, `isSeparableOn_iff`, `IsClassicalOn`, `isClassicalOn_iff`, `isClassicalOn_implies_isSeparableOn`, `uniformWithGhost`, `uniformWithGhost_measure_eq_uniform`, `quantum_logic_witnesses` |
| §3.1 QHTT primitives (`init`, `meas`, `apply`, `ctrl1`) & deferred measurement (`main.tex:502-540`) | `initIso`, `initIso_strongestPost`, `measPurify`, `measPurify_strongestPost`, `measPurify_isClassical`, `ctrl1On`, `deferred_measurement_equiv` |
| §3.1–3.2 & App. A–B `QST`/`GhostQST`, syntax, statics & soundness (`main.tex:541-595, 745-809`) | `QST`, `GhostQST`, `QST.bind_ret_left`, `QST.bind_ret_right`, `QST.bind_assoc`, `QTyp`, `ValidType`, `QGate1`, `QGate2`, `QComp`, `QComp.eval`, `QCompTyping`, `qcomp_type_soundness`, `QCompTyping.toQST` |
| §3.3.1 Bell state preparation (Figure 1, `main.tex:600-625`) | `bell00QST`, `bell00QST_eval_apply`, `bell00Comp`, `bell00Comp_typing`, `bell00Circuit`, `bell00Circuit_run` |
| §3.3.2 Quantum teleportation (Figure 2, `main.tex:626-653`) | `teleportIso`, `teleportIso_apply`, `teleportQST`, `teleportQST_classical`, `teleportQST_entangled`, `teleportation_born_recall`, `teleportation_entangled_born_recall` |
| §3.3.3 Modular teleportation with classical control (`main.tex:654-679`) | `aliceIso`, `aliceIso_spec`, `aliceQST`, `bobQST`, `modularTeleport_correct` |
| §3.3.4 Deutsch's algorithm (Figure 3, `main.tex:680-700`) | `deutschOracle`, `IsDeutschOracle`, `isDeutschOracle_deutschOracle`, `deutschOracle_on_plus_minus`, `deutschQST`, `deutschQST_constant`, `deutschQST_balanced`, `deutsch_basis_subspace_spec_insufficient`, `deutsch_cslib_recall` |
| §4 Fair coin toss & uniformity (`main.tex:706-709`) | `coinTossQST`, `coinToss_measure_uniform`, `coinToss_purified_uniformWithGhost`, `ketPlus_pureState_ne_maxMixed` |

## Upstream Declarations Reused

This formalization builds directly on Mathlib and `CslibFrontier` / `Cslib` carriers and theorems:

- `Cslib.DataStructure.StateTransitionSpec.Hoare` (classical Hoare-triple bridge in `HoareLogic.lean`)
- `Cslib.Quantum.{ket, measure, prodState, condState, postMeasure, bell, bell_apply, maxEntangled, pauliX, pauliY, pauliZ, pureState, onFirst, onSecond}`
- `Cslib.Quantum.{unitaryEquiv, place, PlacedGate, Circuit, Gate.hadamard, Gate.cnot, controlled}`
- `Cslib.Quantum.{teleportState, teleportCorrection, teleportCorrection_postMeasure, teleportation, teleportation_entangled}`
- `Cslib.Quantum.deutschJozsa_regProb_eq_bitVal`

## Formalization Notes

- **Source TeX scope and semantics**: The `arXiv:2012.02154v1` TeX source contains `main.tex` without the external Ott/code-listing files (`htt.ott.tex`, `bell00.qh`, `teleport.qh`, `teleport2.qh`, `deutsch.qh`, `cointoss.qh`); all inline `quantikz` circuits, Table 1 gate definitions, Unruh logic definitions, QHTT primitive types, typing-rule names, and example derivations in `main.tex` are formalized. As noted in `main.tex:724, 773`, precise definitions of quantum separating conjunction (`*`), magic wand (`⊸`), and a mechanized soundness proof are left as future work in the source paper; we realize QHTT over a finite-dimensional Hilbert-space linear-isometry semantics with disjoint-register framing (`memSubspace`, `unitaryImage_placeOn_memSubspace_disjoint`), proving Deferred Measurement Equivalence (`deferred_measurement_equiv`) and syntactic type soundness (`qcomp_type_soundness`).
- **Higher-order Deutsch oracle phase coherence (`main.tex:681`)**: Specifying the black-box oracle `U_f` purely via four separate basis-state subspace triples `∀ x y, U |x, y⟩ ∈ span {|x, y ⊕ f(x)⟩}` permits basis-dependent relative phases (which do not preserve interference on `|+⟩ ⊗ |-⟩`). In `deutsch_basis_subspace_spec_insufficient`, we verify that for the constant function `f = fun _ => false`, the unitary `U = Z ⊗ I` satisfies all four basis-state subspace triples yet causes Deutsch's circuit `(H ⊗ I) U (|+⟩ ⊗ |-⟩)` to output `|1⟩ ⊗ |-⟩` instead of `|0⟩ ⊗ |-⟩`. Requiring a single coherent global phase across computational-basis states (`IsDeutschOracle`) yields a sound higher-order specification satisfied by `deutschOracle f` and verified in `deutschQST_constant` / `deutschQST_balanced`.
- **Coin-toss coherence vs. Unruh's `uniform(q)` (`main.tex:474, 706`)**: Measuring the pure superposition `|+⟩` in the computational basis yields the uniform distribution (`coinToss_measure_uniform`), yet before measurement decoherence its density matrix `|+⟩⟨+|` differs from the maximally mixed state `(1/2) I` (`ketPlus_pureState_ne_maxMixed`). After isometric measurement purification (`CX` copying `|+⟩` into an entangled ghost qubit `e`), the joint state `(q, e) = |β₀₀⟩` satisfies Unruh's entangled-ghost predicate `uniform(q)` (`coinToss_purified_uniformWithGhost`), whose measurement marginal is provably uniform (`uniformWithGhost_measure_eq_uniform`).
