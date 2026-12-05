# Formalization of *Contextuality in Entanglement-Assisted One-Shot Classical Communication*

Lean 4 formalization of Shiv Akshar Yadavalli and Ravi Kunjwal, *"Contextuality in
entanglement-assisted one-shot classical communication"* (`arXiv:2006.00469v4`, compiled source
`ctxvsccarxivv6.tex`, published in *Quantum* **6**, 839 (2022), DOI
`10.22331/q-2022-10-13-839`).

## Scope

- **Coverage**: Formalizes the mathematical definitions, constructions, lemmas, propositions,
  theorems, corollaries, and proofs across Sections 2–7 and Appendices A–F of
  `ctxvsccarxivv6.tex` (`arXiv:2006.00469v4`), including the diagrammatic content from
  `PMsetup.pdf`, `generalprotocol.png`, `prevedelchannel.png`, and `kschannelencoding.png`.
- **Formalization notes & Adjusted formulations**: Boundary cases, mathematical counterexamples,
  and explicit formalization side conditions identified while formalizing `ctxvsccarxivv6.tex` are
  documented with machine-checked witnesses and adjusted statements in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2006_00469/Defs.lean) | Sec. 2.1–2.2, 3–5, 7 | `channelHypergraph`, `confusabilityGraph`, `IsEncoding`, `AdmitsZeroErrorCode`, `AdmitsZeroErrorCode.card_le_indepNum`, `IsKSColourable`, `IsKSChannel`, `AdmitsKSSet`, `OperationalPM`, `OntologicalModel`, `IsPrepNoncontextual`, `IsMeasNoncontextual`, `ProtocolData`, `QuantumRealization`, `BipartiteBehavior`, `IsNoSignalling`, `IsLocallyCausal`, `nonlocalGameWinProb`, `bellLocalMaxWinProb` |
| [`GeneralProtocol.lean`](Papers/arxiv_2006_00469/GeneralProtocol.lean) | Sec. 3–5, App. A–B | Steered states & protocol marginals, classical/PNC/LC bounds (`pnc_oneShotSuccess_le_classicalMaxSuccess`, `pnc_saturation_iff`, `pnc_saturation_unique`, `oneShotSuccess_le_classicalMaxSuccess_of_isLocallyCausal`), App. A (`isLocallyCausal_of_isPrepNoncontextual_bob`), Prop. 1 (`nonlocalgamexistence_protocol`, `nonlocalgamexistence_quantumRealization`), Thm. 1 (`isomorphism_of_isNoSignalling`, `isomorphism_quantumRealization`, `isomorphism_quantumTriplet`) |
| [`Prevedel.lean`](Papers/arxiv_2006_00469/Prevedel.lean) | Sec. 6, App. C–D | 1-bit complete-confusability theorem (`classicalMaxSuccess_uniform_bool_lt_one_iff_confusabilityGraph_eq_top`), `isKSChannel_of_confusabilityGraph_eq_top`, `not_admitsKSSet_of_confusabilityGraph_eq_top`, `prevedelChannel` (`S_Cl = 5/6`, `not_admitsZeroErrorCode_prevedel`, `isKSChannel_prevedelChannel`, `not_admitsKSSet_prevedelChannel`), POVM Tsirelson bound `1 / 3 + (2 + √2) / 6` (`prevedelQuantumSuccess_le_tsirelson`) and Bell-state attainment (`prevedelQuantumSuccess_optimal_eq`), PR-box `= 1`, App. D nonlocal game |
| [`CIGContextuality.lean`](Papers/arxiv_2006_00469/CIGContextuality.lean) | Sec. 7.1–7.2, App. E | `guessingSuccess`, `IsCIGKernel`, `IsNormalizedOnDotted`, `completedScenarioHypergraph`, `cig_success_eq_add` (`S = Corr + S_imperf`), `cig_success_bounds_corr`, `etaMin_le_etaMax_le_one`, `ncMaxSuccess_eq_classicalCIGMaxSuccess`, `pnc_mnc_cig_bound`, `exists_pnc_mnc_model_realizing`, `weightedMaxPredictability` (`β(Γ, p)`), `ncMaxSuccess_le_etaMax_add_beta`, Special Case 1 (`quantum_advantage_of_corr_gt_beta_of_uniform_eta`), repaired Special Case 2 (`quantum_advantage_of_sImperf_eq_zero_of_etaMax_eq_zero`) |
| [`CLM10.lean`](Papers/arxiv_2006_00469/CLM10.lean) | Sec. 7.2 | Peres 24-ray `clm10Channel` and `clm10Encoding`, `clm10_isKSChannel` (9-edge parity), `clm10_indepNum_eq_five`, `clm10_classicalMaxSuccess_eq` (`17 / 18`), `clm10_admitsKSSet`, ideal 2-ququart realization `clm10IdealQR` (`S = Corr = 1`, `S_imperf = 0`, `IsCIGKernel`, `IsNormalizedOnDotted`) |
| [`CLM10Bounds.lean`](Papers/arxiv_2006_00469/CLM10Bounds.lean) | Sec. 7.2–7.3, App. E | Completed scenario `clm10Gamma` (`clm10Gamma_admitsKSSet`), LP-dual proof of `clm10_beta_eq_two_thirds` (`2 / 3`), `clm10_ncMaxSuccess_eq_seven_ninths` (`7 / 9`), witnesses and counterexamples `clm10_etaMin_eq_etaMax`, `clm10_ideal_sImperf_zero_and_beta_lt_ncMaxSuccess`, `clm10_pB_refutes_sfncorr_lt`, `clm10_pB_refutes_sfncorr_gt`, `clm10_pB_refutes_sClCIG_eq_sNC`, and positive KS-basis-set & joint-hypothesis non-vacuity witnesses |
| [`ConwayKochen.lean`](Papers/arxiv_2006_00469/ConwayKochen.lean) | Sec. 7.3, App. F | `IsKSBasisSet`, `IsOrthogonalKSBasisSet`, `indepNum_lt_card_of_isKSBasisSet`, `CK31` (`ck31_ksUncolourable`, `ck31_indepNum_eq_11`, `ck31_max_disjoint_complete_bases_eq_7`, `ck31_erratum_L824_analysis`, `ck31_sample12_13_ksColourable`), `CK55` (`ck55_admitsKSSet`, `ck55_ksUncolourable`, `ck55_indepNum_eq_25`, `ck55_max_disjoint_complete_bases_eq_13`, `not_every_ksSet_admits_ksBasisSet`) |

## Formalization Notes

Formalization notes documented while formalizing Shiv Akshar Yadavalli and Ravi Kunjwal,
*"Contextuality in entanglement-assisted one-shot classical communication"*
(`arXiv:2006.00469v4`, compiled source `ctxvsccarxivv6.tex`). Each item below is accompanied by
machine-checked witnesses and adjusted Lean formulations under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Boundary Equality `η_min = η_max = 1 / 3` (`ctxvsccarxivv6.tex:476,589-591`)

- **Paper Statement**: `ctxvsccarxivv6.tex:476` writes `0 < η_min ≤ η_max < 1` in general
  (in earlier preprint versions this appeared as strict `0 < η_min < η_max < 1`).
- **Boundary Witness**: On the Section 7.2 working example (`clm10Channel`, `clm10Encoding`), every
  distinct pair within each message subset `{X_m}` shares one solid hyperedge, so
  `η(x, x') = 1 / 3` uniformly and `η_min = η_max = 1 / 3`
  (`Papers.arxiv_2006_00469.clm10_etaMin_eq_etaMax`).
- **General Formalization**: For any discrete Markov kernel `N` and encoding `enc` over a finite
  input alphabet `X`, `Papers.arxiv_2006_00469.etaMin_le_etaMax_le_one` establishes the general
  non-strict chain `0 ≤ η_min ≤ η_max ≤ 1`.

### 2. Channel Hypergraph `H(N)` vs. Completed Scenario `Γ` (`ctxvsccarxivv6.tex:465-470,545-555,564-570`)

- **Compiled Claim**: Several derivations in Section 7.2 refer to probabilistic models on the channel
  hypergraph `H(N)` (whose hyperedges are only the solid supports `X_y`) when establishing
  Eq. (39) (`Corr + η_min (1 - Corr) ≤ S ≤ Corr + η_max (1 - Corr)`) and Eq. (49)
  (`S_NC^max = S_Cl(CIG)^max`), without explicitly imposing dotted-edge normalization
  `∑_{x' ∈ X_m} q(m, x, x') = 1`.
- **Counterexample**: Defining `clm10PB x = 1/2` for `x < 12` and `0` for `12 ≤ x < 24` gives a
  valid probabilistic model on `H(clm10Channel)` (`clm10PB_isHypergraphProbModel_channel`, where
  every solid 4-ray basis has sum `1`), while its dotted-basis sums are `[2, 2, 2, 0, 0, 0] ≠ 1`
  (`clm10PB_not_isHypergraphProbModel_gamma`):
  - Under the point-mass prior `p(3) = 1`, `S = 0 < 1/3 = Corr + η_min (1 - Corr)`
    (`Papers.arxiv_2006_00469.clm10_pB_refutes_sfncorr_lt`).
  - Under the point-mass prior `p(0) = 1`, `S = 1 > 2/3 = Corr + η_max (1 - Corr)`
    (`Papers.arxiv_2006_00469.clm10_pB_refutes_sfncorr_gt`).
  - Under the uniform prior on `{0, 1}`, optimizing over `P(H(N))` yields
    `S_Cl(CIG)_{H(N)} = 1 > 5/6 = S_NC^max(Γ)`
    (`Papers.arxiv_2006_00469.clm10_pB_refutes_sClCIG_eq_sNC`).
- **Formalization**: Imposing explicit dotted-edge normalization `IsNormalizedOnDotted enc q` makes
  Eq. (39) (`cig_success_bounds_corr`) and Special Case 1
  (`guessingSuccess_eq_eta_add_corr_of_uniform_eta`) hold unconditionally, and evaluating
  probabilistic models on the completed scenario `Γ = completedScenarioHypergraph N enc` (combining
  `{X_y}_{y ∈ Y}` and `{X_m}_{m ∈ Msg}`) restores Eq. (49)
  (`ncMaxSuccess_eq_classicalCIGMaxSuccess`) and the noncontextual derivation
  (`isHypergraphProbModel_onticVertexResponse`, `pnc_mnc_cig_bound`).

### 3. Implication `S_imperf = 0 ⇒ S_NC^max ≤ β(Γ, p)` (`ctxvsccarxivv6.tex:593,845`)

- **Compiled Claim**: Appendix E (Special Case 2, `ctxvsccarxivv6.tex:845`) asserts that when
  `S_imperf = 0`, one has `S = Corr` and `S_NC^max ≤ β(Γ, {p(m)}_m)`.
- **Counterexample**: The ideal 2-ququart Bell-state realization `clm10IdealQR` over `clm10Channel`
  and uniform message prior satisfies `S_imperf = 0`, `Corr = 1`, and `S = 1`, yet on the
  completed scenario `clm10Gamma` one has `β(Γ, uniform_6) = 2/3 < 7/9 = S_NC^max(Γ, uniform_6)`
  because `η_max = 1/3 > 0`. Verified in
  `Papers.arxiv_2006_00469.clm10_ideal_sImperf_zero_and_beta_lt_ncMaxSuccess`.
- **Formalization**: `S_imperf = 0` yields `S = Corr` (`guessingSuccess_eq_corr_of_sImperf_eq_zero`),
  and `S_NC^max ≤ β(Γ, p)` requires either the channel-level condition `η_max = 0`
  (`Papers.arxiv_2006_00469.ncMaxSuccess_le_beta_of_etaMax_eq_zero`) or assuming `S_NC^max ≤ β(Γ, p)`
  directly, yielding the repaired quantum-advantage theorems
  `Papers.arxiv_2006_00469.quantum_advantage_of_sImperf_eq_zero` and
  `Papers.arxiv_2006_00469.quantum_advantage_of_sImperf_eq_zero_of_etaMax_eq_zero`.

### 4. Disjoint Basis Collections in `CK31` (`ctxvsccarxivv6.tex:849,928,937`)

- **Compiled Claim**: Appendix F.1 (`ctxvsccarxivv6.tex:849`) states that in `CK31`, *"the only
  disjoint basis sets of size greater than 11 are those of size 12 and 13"*, in a context trying to
  build a KS-uncolourable disjoint basis set from `CK31`.
- **Analysis & Witnesses**:
  - Among the `17` complete orthogonal 3-vector bases (`c17`) of `CK31`, the maximum pairwise
    disjoint collection size is `7`, not `12` or `13`
    (`Papers.arxiv_2006_00469.ck31_max_disjoint_complete_bases_eq_7`).
  - Over the combined `37` bases `c17 ∪ i20` (where `i20` consists of `20` incomplete 2-vector
    orthogonal pairs), the maximum disjoint size is indeed `13`, and every disjoint collection of
    size `12` or `13` necessarily contains incomplete 2-vector bases from `i20`
    (`Papers.arxiv_2006_00469.ck31_erratum_L824_analysis`).
  - Explicit size-12 and size-13 disjoint collections from `c17 ∪ i20` have KS-colourable induced
    subhypergraphs (`c17 = 1`, `i20 ≤ 1`;
    `Papers.arxiv_2006_00469.ck31_sample12_13_ksColourable`) and admit independent transversals
    when lifted to the completed `CK55` basis set
    (`Papers.arxiv_2006_00469.ck31_sample12_13_indepTransversal_in_ck55`).
- **Minor Prose Typo (`ctxvsccarxivv6.tex:928`)**: Appendix F.2 writes *"17 newly complete bases"*
  before listing the `20` bases `nc20`, matching `37 = 17 + 20` at `ctxvsccarxivv6.tex:937`
  (`ck55Basis`).

### 5. Formalization Conventions and Repaired Side Conditions

- **Zero-error code capacity (`Defs.lean`, `Prevedel.lean`, `CLM10Bounds.lean`)**:
  `AdmitsZeroErrorCode N enc` requires an injective message selector `f : Msg → X` with
  `∀ m, f m ∈ enc m` whose image is independent in `confusabilityGraph N`
  (`AdmitsZeroErrorCode.card_le_indepNum`, `not_admitsZeroErrorCode_prevedel`,
  `clm10_subencoding_admitsZeroErrorCode`).
- **1-bit complete-confusability and KS-channel hypotheses (`Prevedel.lean`)**:
  `classicalMaxSuccess_lt_one_iff_confusabilityGraph_eq_top` and
  `classicalMaxSuccess_lt_one_iff_indepNum_eq_one` require a strictly positive message prior
  (`∀ m, 0 < p m`), and `isKSChannel_of_confusabilityGraph_eq_top` /
  `not_admitsKSSet_of_confusabilityGraph_eq_top` take the explicit non-degeneracy hypotheses that
  `channelHypergraph N` has a nonempty edge set (`E(channelHypergraph N).Nonempty`) and empty
  total edge intersection (`⋂₀ E(channelHypergraph N) = ∅`).
- **Positive-probability support guard in PNC saturation (`GeneralProtocol.lean`)**:
  In `pnc_saturation_unique` (Section 4.2, Eq. (12), `ctxvsccarxivv6.tex:238`), the conclusions
  `p(λ | m, x) = δ_{λ, λ_max}` and `p(m' | y, m, x) = p(m' | y, λ_max)` are explicitly restricted
  to message-input pairs satisfying `0 < P.aliceProb m x`, since zero-probability conditional
  distributions are arbitrary.
- **Fractional nonlocal-game payoffs (`Defs.lean`, `GeneralProtocol.lean`)**:
  `NonlocalGame` allows real payoffs `payoff : S → T → A → B → ℝ` in `[0, 1]` rather than
  restricting to `{0, 1}`-valued predicates, allowing `channelNonlocalGame` (Eq. (17),
  `ctxvsccarxivv6.tex:288-293`) to instantiate Proposition 1 uniformly for arbitrary priors and
  channels.

## Source & Attribution

- **Title**: *Contextuality in entanglement-assisted one-shot classical communication*
- **Author(s)**: Shiv Akshar Yadavalli, Ravi Kunjwal
- **Copyright**: Copyright © 2020 Shiv Akshar Yadavalli, Ravi Kunjwal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.00469 (`arXiv:2006.00469v4`); DOI: https://doi.org/10.22331/q-2022-10-13-839; Quantum 6, 839 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (and the formalization notes in this
  README) are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.
