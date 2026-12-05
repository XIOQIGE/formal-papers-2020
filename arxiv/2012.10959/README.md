# Physical Implementability of Linear Maps and Its Application in Error Mitigation

Lean 4 formalization of **Jiaqing Jiang, Kun Wang, and Xin Wang**, *"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*, `arXiv:2012.10959v1` (*Quantum* **5**, 600 (2021)).

All definitions, intermediate constructions, lemmas, propositions, theorems, corollaries, and proofs in the compiled paper (Sections 2–4 and Appendices A–B, including Figure 1) are formalized inside `namespace Papers.arxiv_2012_10959` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses.

## Formalization Notes

**Paper**: Jiaqing Jiang, Kun Wang, and Xin Wang, *"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*, `arXiv:2012.10959v1` (published in *Quantum* **5**, 600 (2021), DOI: `10.22331/q-2021-12-07-600`).

---

### 1. Proof of Lemma 12 (, Case 2 dual variable $N_A$)

- **Source location**: `channel-mitigation.tex`, lines 1225–1228 (`arXiv:2012.10959v1`, Section 3.5, proof of Lemma 12, Case 2: $N > 1/2$).
- **Observation**: The statement of Lemma 12 ($\gamma(\mathcal{A}_{y,N}^{-1}) = \frac{1 + |y - 2Ny|}{1 - y}$ for $y \in [0, 1)$ and $N \in [0, 1]$) holds as stated. In Case 2 ($N > 1/2$) of its proof, lines 1212–1228 specify the dual SDP triple $(M_{AB}, N_A, K_A)$ as
  $$M_{AB} = \begin{bmatrix} 1 & 0 & 1 & 0 \\ 0 & -1 & 0 & 1 \\ 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \end{bmatrix}, \qquad K_A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}, \qquad N_A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}.$$
  With this printed matrix $N_A$, the dual semidefinite constraint $M_{AB} + N_A \otimes I_B \ge 0$ in Eq. `(8)` is not satisfied: in the computational basis $(|00\rangle, |01\rangle, |10\rangle, |11\rangle)$,
  $$M_{AB} + N_A \otimes I_B = \begin{bmatrix} 2 & 0 & 2 & 0 \\ 0 & 0 & 0 & 2 \\ 2 & 0 & 0 & 0 \\ 0 & 2 & 0 & 0 \end{bmatrix},$$
  and for $v = (0, 1, 0, -1)^T$, $v^\dagger (M_{AB} + N_A \otimes I_B) v = -4 < 0$ (independently of $y \in [0, 1)$ and $N \in (1/2, 1]$).
- **Formalized counterexample**: `Papers.arxiv_2012_10959.not_posSemidef_gad_case2_source_dual_slack` and `Papers.arxiv_2012_10959.not_isDualSDPFeasible_gad_case2_source_dual` in `Papers/arxiv_2012_10959/AmplitudeDamping.lean`.
- **Resolution**: Flipping the off-diagonal sign in $N_A$ to
  $$N_A = \begin{bmatrix} 1 & -1 \\ -1 & 0 \end{bmatrix}$$
  (`Papers.arxiv_2012_10959.gadCase2N`) preserves Hermiticity and $\mathrm{Tr}(N_A) = 1$, yields $M_{AB} + N_A \otimes I_B = \mathrm{diag}(2, 0, 0, 0) \ge 0$ (`Papers.arxiv_2012_10959.isDualSDPFeasible_gadCase2`), and leaves the dual objective $\mathrm{Tr}[M_{AB} J_{\mathcal{A}_{y,N}^{-1}}] = \frac{1 - y + 2Ny}{1 - y}$ and Lemma 12 (`Papers.arxiv_2012_10959.gamma_gadInverseChannel`) unchanged.

## Source & Attribution

- **Title**: *Physical Implementability of Linear Maps and Its Application in Error Mitigation*
- **Author(s)**: Jiaqing Jiang, Kun Wang, Xin Wang
- **Copyright**: Copyright © 2020 Jiaqing Jiang, Kun Wang, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10959 (`arXiv:2012.10959v1`); DOI: https://doi.org/10.22331/q-2021-12-07-600; Quantum 5, 600 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2012_10959.lean`: Umbrella module re-exporting all formalization modules below.
- `Papers/arxiv_2012_10959/Defs.lean`: Section 2.1 linear superoperator predicates (`IsHP`, `IsPositive`, `IsCP`, `IsTP`, `IsTN`, `IsCPTP`, `IsCPTN`, `IsHPTP`), bridges to `Matrix.IsCompletelyPositive`, `Matrix.IsTracePreserving`, and `Matrix.IsCPTP`, standard channels (`unitaryChannel`, `constantChannel`, `completelyDepolarizingChannel`), and Section 3.1 physical implementability (`quasiprobCostSet`, `gamma`, `nu`).
- `Papers/arxiv_2012_10959/Choi.lean`: Section 2.1 Choi–Jamiołkowski isomorphism (`choiOp`, `ofChoiOp`, `choiEquiv`) and Choi characterizations of CP/TP/TN/HP/CPTP/CPTN/HPTP maps, superoperator tensor product (`tensorMap`), and Section 2.2 invertible CPTP maps and **Property 1** (`isHP_inverse_of_isHP`, `isTP_inverse_of_isTP`, `isHPTP_inverse_of_isCPTP`).
- `Papers/arxiv_2012_10959/TwoChannel.lean`: Section 3.2 **Lemma 2** (`exists_two_cptp_decomp_of_isHPTP`), **Theorem 3** (`gamma_eq_sInf_twoChannelCostSet`, `nu_eq_logb_sInf_twoChannelCostSet`), primal and dual SDP formulations (`primalSDPSet`, `dualSDPSet`, `dualSDPIneqSet`), weak SDP duality, Appendix B (`dualSDPIneqSet_eq_dualSDPSet`), and **Lemma 4** (`gamma_eq_sInf_twoCPTNChannelCostSet`, `nu_eq_logb_sInf_twoCPTNChannelCostSet`).
- `Papers/arxiv_2012_10959/StrongDuality.lean`: Section 3.2 Slater strict feasibility on Hermitian semidefinite cones, strong SDP duality (`gamma_eq_sSup_dualSDPSet`, `nu_eq_logb_sSup_dualSDPSet`), and optimal primal, dual, and quasiprobability decomposition attainment (`exists_primal_sdp_optimal`, `exists_dual_sdp_optimal`, `exists_optimal_two_cptp_decomp`, `exists_optimal_quasiprob_decomp`).
- `Papers/arxiv_2012_10959/Properties.lean`: Section 3.3 **Lemma 5** (`nu_eq_zero_iff_isCPTP`), **Theorem 6** (`nu_tensorMap`), **Theorem 7** (`nu_comp_le`), **Corollary 8** (`nu_unitary_comp_comp_unitary`), **Theorem 9** (`nu_superchannel_le`, `nu_superchannelOfPrePost_le`, and Figure 1 circuit realization `superchannelOfPrePost`), and Section 3.4 **Theorem 10** (`bound_traceNorm`).
- `Papers/arxiv_2012_10959/AmplitudeDamping.lean`: Section 3.5 qubit amplitude damping and generalized amplitude damping channels and their inverse maps, **Theorem 11** (`nu_adInverseChannel`, `traceNorm_choiOp_adInverseChannel`, `tendsto_nu_adInverseChannel_sub_logb_traceNorm`, `tendsto_gamma_adInverseChannel_div_traceNorm`), and **Lemma 12** (`gamma_gadInverseChannel`, `nu_gadInverseChannel`), together with the Case 2 dual variable counterexample and repair documented in `## Formalization Notes`.
- `Papers/arxiv_2012_10959/MixedUnitary.lean`: Section 3.5 mixed unitary maps, **Theorem 13** (`traceNorm_choiOp_mixedUnitaryMap`, `nu_mixedUnitaryMap`), qudit Weyl–Heisenberg depolarizing channel and **Lemma 14** (`nu_depolarizingInverseChannel`), and qubit Pauli-$Z$ dephasing channel, **Lemma 15** (`nu_dephasingInverseChannel`), and qudit dephasing remark (`not_isHermitian_quditPhase_of_two_lt`).
- `Papers/arxiv_2012_10959/ErrorMitigation.lean`: Section 4 probabilistic error cancellation protocol (`mitigationRoundPMF`, `mitigationRoundRV`, `mitigationSampleMeasure`, `mitigationEstimator`), **Lemma 16** (`mitigationEstimator_unbiased`), Hoeffding concentration and sample complexity (`mitigationEstimator_hoeffding_bound`, `mitigationEstimator_sample_complexity`, `mitigationEstimator_sample_complexity_logb`), and noisy-gate decomposition (`noisy_gate_decomposition`).
- `Papers/arxiv_2012_10959/Robustness.lean`: Appendix A robustness of physical implementability (`robustness`), primal, simplified-primal, and simplified-dual SDP characterizations (`robustness_eq_sInf_robustnessPrimalSDPSet`, `robustness_eq_sInf_robustnessSimplifiedPrimalSet`, `robustness_eq_sSup_robustnessDualSet`), and **Theorem A.2** (`two_rpow_nu_eq_two_mul_robustness_add_one`).

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2012.10959v1`) | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| Section 2.1 & Section 3.1 (`eq:implementability`) | `Defs.lean`, `Choi.lean` | `IsCPTP`, `IsCPTN`, `IsHPTP`, `choiOp`, `ofChoiOp`, `quasiprobCostSet`, `gamma`, `nu` |
| Property 1 (`pro:hermitian`, Section 2.2) | `Choi.lean` | `isHP_inverse_of_isHP`, `isTP_inverse_of_isTP`, `isHPTP_inverse_of_isCPTP` |
| Lemma 2 (`lem:N2`, Section 3.2) | `TwoChannel.lean` | `exists_two_cptp_decomp_of_isHPTP` |
| Theorem 3 (`thm:N2`, `eq:N2`, Section 3.2) | `TwoChannel.lean`, `StrongDuality.lean` | `nu_eq_logb_sInf_twoChannelCostSet`, `exists_optimal_two_cptp_decomp` |
| Primal & Dual SDPs (`eq:r-SDP-Prime`, `eq:r-SDP-Dual`, Appendix B) | `TwoChannel.lean`, `StrongDuality.lean` | `gamma_eq_sInf_primalSDPSet`, `gamma_eq_sSup_dualSDPSet`, `dualSDPIneqSet_eq_dualSDPSet` |
| Lemma 4 (`lem:N2-sub`, `eq:N2-sub`, Section 3.2) | `TwoChannel.lean` | `gamma_eq_sInf_cptnPrimalSDPSet`, `nu_eq_logb_sInf_twoCPTNChannelCostSet` |
| Lemma 5 (`lemma:faithfulness`, Section 3.3) | `Properties.lean` | `nu_eq_zero_iff_isCPTP`, `gamma_eq_one_iff_isCPTP` |
| Theorem 6 (`thm:additivity`, Section 3.3) | `Properties.lean` | `gamma_tensorMap`, `nu_tensorMap` |
| Theorem 7 (`thm:composition-subadditivity`, Section 3.3) | `Properties.lean` | `gamma_comp_le`, `nu_comp_le` |
| Corollary 8 (`lemma:unitary invariance`, Section 3.3) | `Properties.lean` | `gamma_unitary_comp_comp_unitary`, `nu_unitary_comp_comp_unitary` |
| Theorem 9 & Figure 1 (`thm:Monotonicity`, `eq:superchannel`, Section 3.3) | `Properties.lean` | `IsSuperchannel`, `superchannelOfPrePost`, `isSuperchannel_superchannelOfPrePost`, `nu_superchannel_le`, `nu_superchannelOfPrePost_le` |
| Theorem 10 (`thm:boundtracenorm`, Section 3.4) | `Properties.lean` | `traceNorm_choiOp_div_card_le_gamma`, `gamma_le_traceNorm_choiOp`, `bound_traceNorm` |
| Theorem 11 (`thm:AD channel`, Section 3.5) | `AmplitudeDamping.lean` | `nu_adInverseChannel`, `traceNorm_choiOp_adInverseChannel`, `tendsto_nu_adInverseChannel_sub_logb_traceNorm`, `tendsto_gamma_adInverseChannel_div_traceNorm` |
| Lemma 12 (`lemma:generalized AD`, Section 3.5) | `AmplitudeDamping.lean` | `gamma_gadInverseChannel`, `nu_gadInverseChannel` (see `## Formalization Notes` for Case 2 dual matrix repair) |
| Theorem 13 (`lem:unital`, Section 3.5) | `MixedUnitary.lean` | `traceNorm_choiOp_mixedUnitaryMap`, `gamma_mixedUnitaryMap`, `nu_mixedUnitaryMap` |
| Lemma 14 (`lemma:depolarizing`, Section 3.5) | `MixedUnitary.lean` | `gamma_depolarizingInverseChannel`, `nu_depolarizingInverseChannel` |
| Lemma 15 & Qudit Remark (`lemma:dephasing`, Section 3.5) | `MixedUnitary.lean` | `gamma_dephasingInverseChannel`, `nu_dephasingInverseChannel`, `not_isHermitian_quditPhase_of_two_lt` |
| Lemma 16 & Hoeffding Bound (`lemma:unbiased`, `eq:number of copies`, Section 4.1) | `ErrorMitigation.lean` | `mitigationEstimator_unbiased`, `mitigationEstimator_hoeffding_bound`, `mitigationEstimator_sample_complexity`, `noisy_gate_decomposition` |
| Appendix A & Theorem A.2 (`sec:robustness`) | `Robustness.lean` | `robustness`, `robustness_eq_sSup_robustnessDualSet`, `gamma_eq_two_mul_robustness_add_one`, `two_rpow_nu_eq_two_mul_robustness_add_one` |
