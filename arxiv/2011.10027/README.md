# Contextual Subspace Variational Quantum Eigensolver (`arXiv:2011.10027`)

Lean 4 (`v4.36.0`) formalization of William M. Kirby, Andrew Tranter, and Peter J. Love, *"Contextual Subspace Variational Quantum Eigensolver"* (*Quantum* 5, 456 (2021), `arXiv:2011.10027v3`, DOI `10.22331/q-2021-05-14-456`).

All mathematical definitions, lemmas, theorems, corollaries, structural constructions, and worked-example identities in `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2011_10027` with zero `sorry`s. The numerical Monte Carlo histograms and molecular-Hamiltonian benchmark plots in Section 2.4 (Fig. 1), Section 3.2 (Figs. 2–4), and Appendix B.2 (Fig. 5) are empirical simulations and are outside the deductive scope of the formalization.

## Source & Attribution

- **Title**: *Contextual Subspace Variational Quantum Eigensolver*
- **Author(s)**: William M. Kirby, Andrew Tranter, Peter J. Love
- **Copyright**: Copyright © 2021 William M. Kirby, Andrew Tranter, Peter J. Love (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10027 (`arXiv:2011.10027v3`); *Quantum* 5, 456 (2021), DOI: https://doi.org/10.22331/q-2021-05-14-456
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`: `QubitHilbert`, `PauliOp`, `PauliOp.ofLocalFactors`, `PauliOp.toMatrix`, `PauliOp.toLin`, `PauliOp.symplecticVec`, `PauliOp.symplecticInner`, `PauliOp.symplecticBilin`, `PauliOp.nondegenerate_symplecticBilin`, `PauliOp.commute_iff_symplecticInner_eq_zero`, `PauliOp.trace_toMatrix`.
- `PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh`: `PaperLib.Matrix.IsHermitian.minEigenval`, `maxEigenval`, `rayleighQuot`, `minEigenval_mul_sq_norm_le_re_inner`, `exists_unit_eigenvector_minEigenval`.
- `CslibFrontier.Foundations.Quantum.DensityMatrix`: `Cslib.Quantum.IsDensityMatrix`, `pureState`, `isDensityMatrix_pureState`, `IsDensityMatrix.conj_unitary`.

## Module Structure

- `Papers/arxiv_2011_10027.lean`: public export umbrella importing all submodules.
- `Papers/arxiv_2011_10027/PauliAlgebra.lean`: signed and unsigned multi-qubit Pauli algebra, Pauli Hamiltonians, Rayleigh/density-matrix variational bounds, and **Lemma A.1** (Appendix A).
- `Papers/arxiv_2011_10027/Noncontextual.lean`: **Definitions 1–4**, canonical generating sets (`NoncontextualGenerators`, parameter bound $M + N \le 2n + 1$), and classical noncontextual states (`NoncontextualState`, classical objective function in Appendix C).
- `Papers/arxiv_2011_10027/KirbyLove.lean`: Kirby–Love commutation-transitivity characterization of noncontextuality via Peres–Mermin obstruction, existence of canonical generating sets, and counterexample + sharp repairs for the second sentence of Definition 4.
- `Papers/arxiv_2011_10027/QuantumCorrection.lean`: contextual projectors and subspaces, **Theorem 1**, **Corollary 1**, and **Corollary 2**.
- `Papers/arxiv_2011_10027/Diagonalization.lean`: Pauli rotations, **Lemma A.2** (Appendix A), Section 2.1 unitary partitioning, and full contextual subspace diagonalization.
- `Papers/arxiv_2011_10027/SubspaceRestriction.lean`: Section 2.2 Hamiltonian restriction to $n_2 = n - |G|$ qubits (Eq. (12)), Section 2.3 ansatz consistency, and Section 3.1 / Appendix B.1 CS-VQE truncation, monotonicity, full-VQE limit, and freed-term characterization.
- `Papers/arxiv_2011_10027/Example.lean`: Section 2.4 worked 3-qubit example (Eqs. (13)–(19)), Theorem 1 pure-state simultaneous-vanishing counterexample, and intended-domain joint-hypothesis non-vacuity witnesses for all headline results.

## Coverage Map (`main.tex`)

| Paper item (`main.tex:line`) | Lean declaration(s) in `Papers.arxiv_2011_10027` |
| :--- | :--- |
| Definition 1 (closure under inference within $\mathcal{S}$, `main.tex:116-119`; formalized in Appendix C Eq. (58)) | `IsClosedUnderInferenceWithin`, `isClosedUnderInferenceWithin_iff` |
| Definition 2 (`main.tex:777-780`, Appendix C) | `ClosureUnderInference`, `closureUnderInference`, `closureUnderInference_idem` |
| Definition 3 (noncontextuality, `main.tex:781-784`, Appendix C) | `IsConsistentValuation`, `IsNoncontextual`, `isNoncontextual_iff_commute_transitive` |
| Definition 4 (`main.tex:805-808`, Appendix C) | `IsIndependent`, `NoncontextualGenerators.isIndependent_generatorSet`, `isIndependent_iff_commuting_prod_of_commuting`, `isIndependent_iff_commuting_prod_of_singleton_cliques`, `not_independent_iff_commuting_prod_example` |
| Kirby–Love decomposition & parameter bound (`main.tex:108, 786-852`) | `NoncontextualGenerators`, `exists_noncontextualGenerators`, `NoncontextualGenerators.card_params_le` ($M + N \le 2n + 1$), `NoncontextualState`, `NoncontextualState.objFn` (classical objective function, Appendix C) |
| Lemma A.1 (`main.tex:447-452`, Appendix A) | `blochball_eigenvalues`, `blochball_mixed`, `blochball_pure`, `stateExpect_rotatedAnticommutingOp_eq_one_iff`, `pureExpect_rotatedAnticommutingOp_eq_one_iff` |
| Theorem 1 (`main.tex:167-171`, Appendix A `main.tex:470-569`) | `null_exp_thm` (simultaneous density-matrix form), `null_exp_thm_pure_single` (per-operator pure-state form), `no_simultaneous_pure_null_exp_example` |
| Corollary 1 (`main.tex:175-182`) | `no_qc_no_exp`, `no_qc_no_exp_of_finrank_one` |
| Corollary 2 (`main.tex:184-193`) | `noncon_variational_noncontextual`, `noncon_variational_contextual_subspace` |
| Lemma A.2 (`main.tex:572-681`, Appendix A) | `pauliPiHalfRotation`, `pauliPiHalfConj`, `pauliPiHalfSeq`, `diagonalize_commuting_paulis` |
| Section 2.1 unitary partitioning & full diagonalization (`main.tex:200-217`) | `pauliRotList`, `unitary_partitioning_rotation`, `full_contextual_subspace_diagonalization` |
| Section 2.2 Hamiltonian restriction (`main.tex:219-264`, Eq. (12)) | `card_remQubits`, `embedSubspace`, `mem_range_embedSubspace_iff`, `restrictPauli`, `fixedQubitSign`, `pureExpect_embedSubspace_of_anticommute`, `toEuclideanLin_embedSubspace_of_commute`, `restrictHamiltonian`, `pureExpect_embedSubspace_hamiltonian`, `card_terms_restrictHamiltonian_le` |
| Section 2.3 ansatz preparation (`main.tex:265-272`) | `ansatz_consistent_iff` |
| Section 2.4 worked 3-qubit example (`main.tex:274-320`, Eqs. (13)–(19)) | `exampleSnc`, `exampleSc`, `exampleGen`, `exampleGen_closure_eq`, `exampleSnc_isNoncontextual`, `exampleSnc_closed_within`, `exampleSnc_universalCommuting`, `example_finrank_contextualSubspace`, `example_restrictHamiltonian_toMatrix`, `example_rotatedOp_embedSubspace` |
| Section 3.1 & Appendix B.1 CS-VQE (`main.tex:341-357, 707-741`, Eq. (53)) | `truncateGenerators`, `truncateState`, `card_truncateGenerators_G`, `card_expanded_qubits`, `truncate_preserves_closed_under_inference`, `truncate_support_characterization`, `contextualSubspace_le_truncate`, `csvqe_energy_monotone`, `csvqe_strict_improvement`, `csvqe_full_vqe_limit`, `freed_terms_characterization` |

## Formalization Notes

1. **Independence characterization in Definition 4 (`main.tex:807`, `arXiv:2011.10027`):** The first sentence of Definition 4 defines a set $\mathcal{R}$ of Pauli operators to be independent if no $A \in \mathcal{R}$ lies in $\overline{\mathcal{R} \setminus \{A\}}$, while the second sentence states that this is equivalent to requiring that no commuting subset of $\mathcal{R}$ has its product in $\mathcal{R}$. In general, this equivalence requires an extra structural hypothesis: when a noncontextual set contains multi-element cliques, an element of $\mathcal{R}$ can be inferred in two commuting steps even though no single commuting subset of $\mathcal{R}$ multiplies to it. We formalize a concrete 3-qubit noncontextual counterexample in `Papers.arxiv_2011_10027.not_independent_iff_commuting_prod_example` ($\mathcal{R} = \{XII, XZI, YII, YIZ, IZZ\}$, where $IZZ$ is inferred via $(XII)(XZI) = IZI$ followed by $(YII)(YIZ) = IIZ$ and $(IZI)(IIZ) = IZZ$, yet no commuting subset of $\mathcal{R} \setminus \{IZZ\}$ has product $IZZ$). We also prove the two sharp sufficient regimes used in the paper: for any pairwise commuting set (`Papers.arxiv_2011_10027.isIndependent_iff_commuting_prod_of_commuting`) and for any noncontextual set whose non-universal cliques are singletons, which covers every canonical generating set $G \cup \{A_1, \dots, A_N\}$ (`Papers.arxiv_2011_10027.isIndependent_iff_commuting_prod_of_singleton_cliques`).

2. **Density-matrix vs. pure-state scope of Theorem 1 (`main.tex:167-171`, Appendix A `main.tex:470-569`, `arXiv:2011.10027`):** Theorem 1 states that for any noncontextual state $(\vec{q}, \vec{r})$ on $\mathcal{S}_{\mathrm{nc}}$, there exists a quantum state consistent with $(\vec{q}, \vec{r})$ on $\mathcal{S}_{\mathrm{nc}}$ in which every $P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$ has expectation value $0$. For a single quantum state working *simultaneously* for all $P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$, this holds for the maximally mixed density matrix `contextualMixedState` supported on the contextual subspace (`Papers.arxiv_2011_10027.null_exp_thm`), which suffices for Corollaries 1 and 2 (`no_qc_no_exp`, `noncon_variational_noncontextual`, `noncon_variational_contextual_subspace`). The Appendix A pure-state construction produces a pure state for one operator $P$ at a time (`Papers.arxiv_2011_10027.null_exp_thm_pure_single`, which also handles the $k = 0$ zero-eigenvalue branch omitted in Appendix A's division by $k$), and in general no single *pure* state simultaneously annihilates all $P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$. We prove this directly on the paper's own Section 2.4 example Eq. (13) (`exampleState0` with $q_1 = +1$ and $\vec{r} = (1, 0, 0, 0, 0)$) in `Papers.arxiv_2011_10027.pureExpect_sq_sum_exampleState0` and `Papers.arxiv_2011_10027.no_simultaneous_pure_null_exp_example`: every consistent unit pure state satisfies $\langle IIX \rangle^2 + \langle IIY \rangle^2 + \langle IIZ \rangle^2 = 1$.
