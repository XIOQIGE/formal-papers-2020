# An Extended Quantum Process Algebra (eQPAlg) Approach for Distributed Quantum Systems

Lean 4 (`v4.36.0`) formalization of Salman Haider and Syed Asad Raza Kazmi,
*An extended quantum process algebra (eQPAlg) approach for distributed quantum systems*
(`arXiv:2001.04249v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using canonical carriers from `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *An extended quantum process algebra (eQPAlg) approach for distributed quantum systems*
- **Author(s)**: Salman Haider, Syed Asad Raza Kazmi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2001.04249v1 (`arXiv:2001.04249v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, operational semantics rules, quantum
teleportation constructions, meta-theorems, and example derivations in the compiled source
`main.tex` of `arXiv:2001.04249v1`:

- **Section 2 (Preliminaries, `main.tex:99-278`)** — `Papers/arxiv_2001_04249/QuantumPrelims.lean`:
  qubits (`|0⟩`, `|1⟩`, `|+⟩`, `|-⟩`), Bell states (`|Φ⁺⟩`, `|α₁₁⟩ = (|01⟩ - |10⟩)/√2`),
  Hadamard, CNOT, phase-shift (`R_φ`), and Pauli (`I`, `X`, `Y`, `Z`) operators, density matrices,
  Kraus-complete measurement operator families (`∑_m M_m† M_m = I`), separability/entanglement,
  and multi-qubit finite-register operations (`applyGate1`, `applyGate2`, `embedState1`,
  `embedState2`, `adjoinQubit`, `traceOutQubit`, `projectQubit`).
- **Section 3.1 (eQPAlg Syntax & Specifications, `main.tex:288-354`)** —
  `Papers/arxiv_2001_04249/Syntax.lean`: full grammar of eQPAlg processes, actions, variable
  declarations, process environments, and specifications, variable substitution `P{v/x}`, free
  quantum variables `qv(P)`, and Theorems 1–2 characterizing implementable specifications and
  programs (`program_toSpecification_implementable`, `implementable_iff_exists_program`).
- **Section 3.2 (Distributed & Shared Quantum Systems, `main.tex:355-419`)** —
  `Papers/arxiv_2001_04249/DistributedSystems.lean`: disjoint variable ownership
  (`DistributedPartition`), tensor-product composition of local unitaries and local POVM
  measurements, conditional entanglement effects on `|Φ⁺⟩`, quantum no-signaling invariance of
  unconditioned reduced states, and Theorem 3 (`theorem_distributed_and_shared`).
- **Section 4 (Formal Analysis of Quantum Teleportation, `main.tex:420-532`)** —
  `Papers/arxiv_2001_04249/Teleportation.lean`: `BuildEPR` preparation of `|Φ⁺⟩`
  (`buildEPRState_eq_bell`, `buildEPRProc_exec`), standard single-qubit and entangled
  teleportation directly reusing `Cslib.Quantum.teleportation` and
  `Cslib.Quantum.teleportation_entangled`, exact teleportation correctness for the paper's literal
  `P^{Alice}` / `Q^{Bob}` ordering (`paperTeleportation_correct`), full 8-step operational
  execution of `QCOM = (P^{Alice} ∥ Q^{Bob}) \ {g₁, g₂}` in `eqpalgLTS`
  (`qcomProc_teleport_exec`), and specification implementability (`teleportSpec_implementable`).
- **Section 5.1–5.3 (Operational Semantics & Communication Rules, `main.tex:533-623`)** —
  `Papers/arxiv_2001_04249/Semantics.lean`: structural operational semantics as a `Cslib.LTS`
  (`eqpalgLTS`) with `Cslib.HasTau` for `C-IN`, `C-OUT`, `C-COM`, `Q-IN1`, `Q-IN2`, `Q-OUT`,
  `Q-COM`, unitaries, measurements, parallel composition, sequential composition, restriction, and
  process calls; determinism and image-finiteness (`eqpalgLTS_imageFinite`) contrasted with
  non-image-finiteness of the naive entangled input rule (`naiveEntangledLTS_not_imageFinite`);
  and entanglement loss under legacy partial-trace `Q-OUT` vs preservation under improved `Q-OUT`
  (`oldQOut_loses_bell_entanglement_vs_improved_qOut`).
- **Section 5.4 (Examples & Non-Vacuity Witnesses, `main.tex:624-706`)** —
  `Papers/arxiv_2001_04249/Examples.lean`: Theorems 4, 5, and 6 (`theorem_T1`, `theorem_T2`,
  `theorem_T3`), including entanglement generation from separable `|-⟩ ⊗ |1⟩` to entangled
  `|α₁₁⟩`, together with unconditional non-degenerate witnesses on concrete multi-qubit registers
  (`witness_T1`, `witness_T2`, `witness_T3`, `witness_teleport_complex_qubit`,
  `witness_strictCCom_blocked`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2001_04249.*`) |
| :--- | :--- |
| §2 Quantum gates, states & measurements (`L105-278`) | `ket0`, `ket1`, `ketPlus`, `ketMinus`, `ketAlpha11`, `phaseShiftMatrix`, `pauliI`, `pauliY`, `pauliYPaper`, `MeasurementOps`, `hadamardMatrix_conj_ket1`, `cnotMatrix_conj_ketMinus_ket1` |
| §3.1 eQPAlg syntax (`L288-346`) | `VarType`, `VarDecl`, `ClassicalExpr`, `CommAction`, `Action`, `Process`, `SpecOp`, `SpecTerm` |
| Theorem 1 & Theorem 2: Specification / Program (`L349-354`) | `Specification`, `Specification.Implementable`, `Program`, `program_toSpecification_implementable`, `implementable_iff_exists_program` |
| Theorem 3: Distributed & Shared systems (`L376-381`) | `theorem_distributed_and_shared`, `bell_postMeasure_eq`, `bell_local_unitary_flips_conditional_partner`, `distributed_local_unitary_no_signaling` |
| §3.2.1–3.2.2 Distributed operations & measurement (`L382-419`) | `distributed_unitary_prodState`, `distributed_unitary_comm`, `distributed_unitary_density_kronecker`, `distributed_povm_prob_prodState`, `MeasurementOps.kronecker` |
| §4.1 Teleportation specification (`L437-445`) | `teleportSpec`, `teleportSpec_implementable` |
| §4.2 `BuildEPR` (`L488-503`) | `buildEPRState_eq_bell`, `buildEPR_density_eq`, `buildEPRProc`, `buildEPRProc_exec` |
| §4.2 `P^{Alice}`, `Q^{Bob}`, `QCOM`, `Teleport` (`L448-531`) | `aliceProc`, `bobProc`, `qcomProc`, `teleportProc`, `teleportation_correct`, `teleportation_entangled_correct`, `paperTeleportation_correct`, `qcomProc_teleport_exec` |
| §5.2 `C-IN`, `C-OUT`, `C-COM` (`L540-563`) | `Tr.cIn`, `Tr.cOut`, `Tr.cComL`, `Tr.cComR`, `cIn_preserves_quantum_state`, `cCom_preserves_quantum_state`, `strictCCom_blocked_when_env_differs` |
| §5.3 `Q-IN1`, `Q-IN2`, `Q-OUT`, `Q-COM` (`L564-623`) | `Tr.qIn1`, `Tr.qIn2`, `Tr.qOut`, `Tr.qComL`, `Tr.qComR`, `eqpalgLTS`, `eqpalgLTS_imageFinite` |
| §5.3.2 Non-image-finiteness of naive entangled input (`L582-593`) | `NaiveEntangledTr`, `naiveEntangledLTS`, `naiveEntangledLTS_not_imageFinite` |
| §5.3.3 Legacy partial-trace `Q-OUT` vs improved `Q-OUT` (`L597-615`) | `QuantumContext.oldQOut`, `oldQOut_loses_bell_entanglement_vs_improved_qOut` |
| Theorem 4 (`T₁`, `L630-648`) | `theorem_T1`, `witness_T1` |
| Theorem 5 (`T₂`, `L649-677`) | `theorem_T2`, `witness_T2` |
| Theorem 6 (`T₃`, `L678-706`) | `theorem_T3`, `ketAlpha11_not_separable`, `witness_T3` |

## Upstream Carriers Reused

- `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.ImageFinite`, `Cslib.LTS.DeterministicStateLabel`,
  `Cslib.HasTau` (`Cslib.Foundations.Semantics.LTS.{Basic,HasTau}`)
- `Cslib.Quantum.IsDensityMatrix`, `pureState`, `partialTraceLeft`, `partialTraceRight`,
  `partialTraceLeft_conj_unitary`, `partialTraceLeft_measure`,
  `partialTraceLeft_pureState_maxEntangled` (`CslibFrontier.Foundations.Quantum.DensityMatrix`)
- `Cslib.Quantum.bell`, `maxEntangled`, `ket`, `measure`, `prodState`, `condState`,
  `postMeasure`, `onFirst`, `onSecond`, `pauliX`, `pauliZ`, `POVM`, `POVM.kronecker`
  (`CslibFrontier.Foundations.Quantum.*`)
- `Cslib.Quantum.Gate.hadamardMatrix`, `cnotMatrix`, `Cslib.Quantum.teleportation`,
  `Cslib.Quantum.teleportation_entangled`
  (`CslibFrontier.Computability.Circuit.Quantum.{GateMatrix,Teleportation}`)

## Formalization Notes

1. **`C-IN` classical store update vs. unchanged-context `C-COM` (`main.tex:547,559-560`, `arXiv:2001.04249v1`)**:
   In `main.tex:547`, rule `C-IN` updates the classical store from `C = ⟨s, q = ρ, f⟩` to
   `C' = ⟨s, q = ρ, f ∪ {x ↦ v}⟩` (leaving the quantum register `q` and density matrix `ρ`
   unchanged), whereas rule `C-COM` at `main.tex:559-560` writes the same context symbol `C` in
   both the input premise and the conclusion. Because `C' ≠ C` whenever `f(x) ≠ some v`, requiring
   literally unchanged `C` in the `C-IN` premise prevents synchronization whenever `x` is unset or
   holds a different value (`Papers.arxiv_2001_04249.strictCCom_blocked_when_env_differs` and
   concrete witness `Papers.arxiv_2001_04249.witness_strictCCom_blocked`). In `Tr.cComL` and
   `Tr.cComR`, the receiver's updated classical store `C'` is propagated while preserving the
   quantum register and density operator identically (`cCom_preserves_quantum_state`), matching
   the intended statement at `main.tex:563` that the quantum state remains unchanged.

2. **Quantum no-signaling scope of Theorem 3 ("Shared", `main.tex:376-378`, `arXiv:2001.04249v1`)**:
   Theorem 3 states informally that on a shared entangled system `|Φ⁺⟩`, an operation by `P` on
   `ψ₀` affects `Q`'s `ψ₁` state. In quantum mechanics, `P`'s local operations and measurements
   genuinely alter `Q`'s *conditional* post-measurement states and joint correlations
   (`bell_postMeasure_false_ne_true`, `bell_local_unitary_flips_conditional_partner`), whereas
   `Q`'s *unconditioned* marginal reduced density matrix `Tr_P(ρ)` is strictly invariant under all
   local unitaries and non-selective measurements by `P` (`distributed_local_unitary_no_signaling`,
   `distributed_local_measure_no_signaling`). Both facts are formalized side by side in
   `theorem_distributed_and_shared`.

3. **Minor notation clarifications and TeX side-condition typo repairs (`arXiv:2001.04249v1`)**:
   - In `main.tex:249`, Pauli `Y` is specified by `Y|0⟩ = -i|1⟩`, `Y|1⟩ = i|0⟩` (the negative of
     the standard convention `Y|0⟩ = i|1⟩`, `Y|1⟩ = -i|0⟩`); both are Hermitian unitaries and are
     formalized as `pauliY` and `pauliYPaper`.
   - In `P^{Alice}` (`main.tex:452-456`), the input bindings assign `x = |φ₀⟩, y = |ψ⟩` and apply
     `CNOT[x, y]` then `H[x]`; interpreting Bob's `Z[r].X[s].|φ₁⟩` (`main.tex:477`) in eQPAlg
     prefix order (`Z^r` followed by `X^s`, i.e., `X^s Z^r`) recovers `|ψ⟩` identically across all
     four outcomes (`paperTeleportation_correct` and `qcomProc_teleport_exec`), alongside standard
     order (`teleportation_correct`).
   - In `Q-IN1` and `Q-IN2` (`main.tex:571,580`), the side conditions write `x ∈ q` on the formal
     input binder `x`, which is inconsistent with binding a freshly received qubit `v` into `x`;
     `Tr.qIn1` and `Tr.qIn2` drop `x ∈ q` while retaining `x ∈ C.declVars` (with `v ∉ C.qvars` in
     `Tr.qIn1` and `v ∈ C.qvars`, `v ∉ (g?x.P).freeQVars` in `Tr.qIn2`).
   - In Theorems 4–6 (`main.tex:635,657,687`), the side condition is printed as the garbled
     freshness expression `y ∉ q - (g!x.…)`; `theorem_T1`, `theorem_T2`, and `theorem_T3` enforce
     the paper's intended `Q-IN2` precondition `y ∈ C.declVars`, `x ∈ C.qvars`, and
     `x ∉ qv(g?y.…)` (formalized as `x ∉ (g?y.…).freeQVars`).
   - Across `Q-IN1`/`Q-IN2` (`main.tex:571-580`) and Theorems 4–6 (`main.tex:638-705`), the input
     binder `y` is substituted by the received qubit `x` in the continuation (`P'{x/y}`), `Q-IN1`
     adjoins the fresh qubit `v ∉ q`, `T₃` assumes distinct qubits `x ≠ z` with `y ≠ z`, and the
     post-CNOT entangled state `|α₁₁⟩ = (|01⟩ - |10⟩)/√2` occupies the two-qubit register `(x, z)`
     (`main.tex:705`; `main.tex:700` abbreviates the subscript as `x`).
