# NP-Completeness, Proof Systems, and Disjoint NP-Pairs (`lipics-stacs-2020-9`)

Lean 4 formalization of the complexity-theoretic characterizations and relativized oracle
separations from *NP-Completeness, Proof Systems, and Disjoint NP-Pairs* (LIPIcs STACS 2020,
Article 9), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on top of the multi-tape oracle Turing machine, `ProofSystem`, `PromiseProblem`,
and complexity-class infrastructure of `CslibFrontier`.

## Source & Attribution

- **Title**: *NP-Completeness, Proof Systems, and Disjoint NP-Pairs*
- **Author(s)**: Titus Dose, Christian Glaßer
- **Copyright**: Copyright © Titus Dose and Christian Glaßer (retained under CC BY 3.0).
- **Source**: `lipics-stacs-2020-9`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2020.9; LIPIcs STACS 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.lipics_stacs_2020_9` and are re-exported by
`Papers/lipics_stacs_2020_9.lean`.

| Source item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Proposition 3 (downward closure of optimal / p-optimal proof systems under $\le_{\mathrm{m}}^{\mathrm{p},O}$) | `exists_pOptimal_of_reducible`, `exists_optimal_of_reducible` | `ProofSystems.lean` |
| Corollary 4 (completeness transfers optimality across $\mathrm{coNP}^O$) | `forall_coNP_has_pOptimal_of_complete`, `forall_coNP_has_optimal_of_complete` | `ProofSystems.lean` |
| Equation (1) (Razborov's canonical pair: $\mathrm{H}_{\mathrm{opps}}^O \Rightarrow \mathrm{H}_{\mathrm{cpair}}^O$) | `canonicalPair`, `canonicalPair_disjNPComplete`, `hasCompleteDisjNPWithOracle_of_hasOptimalPPSWithOracle` | `ProofSystems.lean` |
| Theorem 8 (characterizations of $\mathrm{H}_{\mathrm{union}}$ for length-increasing $\le_{\mathrm{m,li}}^{\mathrm{p}}$-complete sets) | `theorem_8_tfae` | `Unions.lean` |
| Theorem 9 (characterizations of $\mathrm{H}_{\mathrm{union}}$ for $\le_{\mathrm{m}}^{\mathrm{p}}$-complete sets) | `theorem_9_tfae` | `Unions.lean` |
| Theorem 10 (characterizations of $\mathrm{H}_{\mathrm{union}}$ for $\le_{\mathrm{m}}^{\mathrm{io\text{-}p/poly}}$-complete sets) | `theorem_10_tfae`, `section3_1_imp_section3_2`, `section3_2_imp_section3_3` | `Unions.lean` |
| Theorem 11 (oracle with $\neg\mathrm{H}_{\mathrm{cpair}}$, $\neg\mathrm{H}_{\mathrm{opps}}$, $\neg\mathrm{H}_{\mathrm{union}}$, complete sets for $\mathrm{UP}$ and $\mathrm{NP}\cap\mathrm{coNP}$, and $\mathrm{P}\ne\mathrm{UP}\ne\mathrm{NP}$; Pudlák's question) | `theorem_11`, `theorem_11_pudlak_corollaries` | `OracleUP.lean` |
| Claim 13 (universal $\mathrm{NP}^O$-complete sets $K^O$ and $K_{\mathrm{or}}^O$, and $v$-word existence) | `K_npCompleteWithOracle`, `K_or_npCompleteWithOracle`, `exists_vWord` | `UniversalOracle.lean` |
| Claims 14–17 (prefix stability, $V_1$-disjointness, finite-extension lemma) | `claim_14_eval`, `claim_14_K_or`, `claim_15_V1_disjoint`, `claim_16_between`, `claim_17_1a`, `claim_17_3b`, `claim_17_4_prime`, `claim_17_4_three` | `OracleOptimalUnionStage.lean`, `OracleOptimalUnionExt.lean` |
| Claims 18–21 & Theorem 12 (oracle with $\mathrm{H}_{\mathrm{union}}$, $\mathrm{P}$-optimal proof systems, $\mathrm{H}_{\mathrm{opps}}$, $\mathrm{H}_{\mathrm{cpair}}$, and $\mathrm{NEE}\cap\mathrm{TALLY}\not\subseteq\mathrm{coNEE}$, $\mathrm{NEE}\cap\mathrm{TALLY}\not\subseteq\mathrm{EE}$) | `claim_18`, `claim_19`, `claim_20`, `claim_21`, `unionClosedNPCWithOracle_oracleOptUnion`, `hasPOptimalPPSWithOracle_oracleOptUnion`, `tallyNEELang_notMem_coNEEWithOracle`, `tallyNEELang_notMem_EEWithOracle`, `theorem_12` | `OracleOptimalUnion.lean` |
| Theorem 22 (oracle with $\neg\mathrm{H}_{\mathrm{cpair}}$, $\neg\mathrm{H}_{\mathrm{opps}}$, and disjoint $\mathrm{NP}^O$-complete sets whose union is not $\mathrm{NP}^O$-complete) | `theorem_22` | `OracleFurther22.lean` |
| Theorem 23 (oracle with $\neg\mathrm{H}_{\mathrm{cpair}}$, $\neg\mathrm{H}_{\mathrm{opps}}$, and $\mathrm{H}_{\mathrm{union}}$) | `theorem_23` | `OracleFurther23.lean` |

## Module Structure

- `Papers/lipics_stacs_2020_9.lean` — Umbrella module re-exporting all submodules.
- `Papers/lipics_stacs_2020_9/Defs.lean` — Relativized proof systems, optimality, disjoint
  $\mathrm{NP}$-pairs, hard sets $f_q$, p-producibility, $\le_{\mathrm{m,li}}^{\mathrm{p}}$,
  $\le_{\mathrm{m}}^{\mathrm{io\text{-}p/poly}}$, total binary propositional formula encodings
  (`BoolSAT`, `BoolTAUT`), and double-exponential oracle classes (`EEWithOracle`, `NEEWithOracle`,
  `coNEEWithOracle`).
- `Papers/lipics_stacs_2020_9/ProofSystems.lean` — Polynomial-time formula operations,
  $\mathrm{NP}$/$\mathrm{coNP}$-completeness of `BoolSAT`/`BoolTAUT`, Proposition 3, Corollary 4,
  and Razborov's canonical disjoint $\mathrm{NP}^O$-pair (Equation 1).
- `Papers/lipics_stacs_2020_9/Unions.lean` — Theorems 8, 9, and 10 characterizing $\mathrm{H}_{\mathrm{union}}$
  and its length-increasing and $\mathrm{io\text{-}p/poly}$ variants.
- `Papers/lipics_stacs_2020_9/OracleInfra.lean` — Clocked oracle transducers (`OracleCandidate`),
  clocked $\mathrm{NP}^O$ verifiers (`NPCandidate`), enumerable machine families, and query-locality
  lemmas over multi-tape oracle Turing machines.
- `Papers/lipics_stacs_2020_9/UniversalOracle.lean` — Universal $\mathrm{NP}^O$-complete languages
  `K` and `K_or`, self-delimiting machine descriptions, and Claim 13.
- `Papers/lipics_stacs_2020_9/OracleUPHelpers.lean`, `OracleUPRackoffAlgo.lean`,
  `OracleUPRackoff.lean`, `OracleUP.lean` — Stage construction and Rackoff-style double-counting
  argument proving Theorem 11 and Pudlák's corollaries.
- `Papers/lipics_stacs_2020_9/OracleOptimalUnionDefs.lean`, `OracleOptimalUnionStage.lean`,
  `OracleOptimalUnionExt.lean`, `OracleOptimalUnion.lean` — Prime-power encoding, $t$-valid finite
  oracle extensions (Claims 14–17), and full proof of Theorem 12 (Claims 18–21, $\mathrm{P}^O$-optimal
  proof system, $\mathrm{H}_{\mathrm{union}}^O$, and $\mathrm{NEE}^O \cap \mathrm{TALLY}$ separations).
- `Papers/lipics_stacs_2020_9/OracleFurther22.lean` — Oracle construction for Theorem 22.
- `Papers/lipics_stacs_2020_9/OracleFurther23.lean` — Oracle construction for Theorem 23.

## Formalization Notes

- **Complexity-theoretic carrier**: All complexity classes (`NP`, `coNP`, `NPWithOracle`,
  `UPWithOracle`, `ComputableInPolyTime`, `ComputableInPolyTimeWithOracle`, `ProofSystem`,
  `PromiseProblem`, `TALLY`) are built directly on the multi-tape oracle Turing machine model in
  `CslibFrontier`, with binary strings `List Bool` as the canonical word carrier (`encBits`).
- **Tautology and SAT encodings**: In Theorems 8–10, propositional formulas are represented by
  total binary encodings (`BoolSAT`, `BoolTAUT`) backed by quantifier-free `QBF ℕ` formulas from
  `CslibFrontier`, supporting polynomial-time negation, disjunction, and length-increasing padding.
