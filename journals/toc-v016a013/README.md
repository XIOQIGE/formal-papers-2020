# Monotone Circuit Lower Bounds from Resolution (`toc-v016a013`)

Lean 4 (`v4.36.0`) formalization of *Monotone Circuit Lower Bounds from Resolution* by Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (*Theory of Computing*, Vol. 16, Article 13, 2020, pp. 1–30, `doi:10.4086/toc.2020.v016a013`).

All main theorems, lifting lemmas, model equivalences, translations, applications, and unconditional non-degenerate non-vacuity witnesses are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Monotone Circuit Lower Bounds from Resolution*
- **Author(s)**: Ankit Garg, Mika Göös, Pritish Kamath, Dmitry Sokolov
- **Copyright**: Copyright © Ankit Garg, Mika Göös, Pritish Kamath, Dmitry Sokolov (retained under CC BY 3.0).
- **Source**: `toc-v016a013`; DOI: https://doi.org/10.4086/toc.2020.v016a013; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

Every declaration lives inside `namespace Papers.toc_v016a013` and is re-exported from [Papers/toc-v016a013.lean](Papers/toc_v016a013/).

| Paper Item | Lean Declaration (`Papers.toc_v016a013.*`) | Module |
| :--- | :--- | :--- |
| Search problems, mKW, CNF search, Index composition | `SearchProblem`, `mKWSearch`, `cnfSearch`, `composeInd` | [Defs.lean](Papers/toc_v016a013/Defs.lean) |
| $\mathcal{F}$-DAGs, $\mathcal{G}$-refutations, Rectangles, Triangles, Conjunctions | `FDAG`, `GRefutation`, `Rectangles`, `Triangles`, `ConjunctionsOfWidth`, `rectDAG`, `triDAG`, `conjDAG`, `conjWidth` | [Defs.lean](Papers/toc_v016a013/Defs.lean) |
| Definitions 4.1–4.2 ($\delta$-dense, $\rho$-like, $\rho$-structured) | `IsDeltaDense`, `isDeltaDense_iff_minEntropy`, `IsRhoLike`, `IsRhoStructured` | [Defs.lean](Papers/toc_v016a013/Defs.lean) |
| Section 2 model bridges & Eq. (2.1) | `FDAG.toGRefutation`, `GRefutation.toFDAG`, `conjDAG_le_pow_conjWidth`, `exists_rectDAG_of_monotoneCircuit`, `exists_monotoneCircuit_of_rectDAG`, `rectDAG_le_of_protocolFamily_dag` | [Models.lean](Papers/toc_v016a013/Models.lean) |
| Resolution width/size $\leftrightarrow$ Conjunction-DAGs; Cutting Planes $\to$ Triangle-DAGs | `refutableInWidth_iff_exists_conjDAG`, `refutableInSize_iff_exists_conjDAG`, `triDAG_bipartition_le_of_cuttingPlanes` | [ProofSystems.lean](Papers/toc_v016a013/ProofSystems.lean) |
| Fact 7.1, Claims 9.1–9.2, Lemmas 4.4 & 4.3 | `fact_7_1_minEntropy_cond`, `claim_9_1`, `claim_9_2`, `lemma_4_4`, `lemma_4_3` | [RowFullRange.lean](Papers/toc_v016a013/RowFullRange.lean) |
| Claim 7.2, Rectangle Scheme, Lemma 4.5 | `claim_7_2_dense`, `claim_7_2_tail_card`, `rectScheme`, `lemma_4_5` | [RectangleScheme.lean](Papers/toc_v016a013/RectangleScheme.lean) |
| **Theorem 3.1** (Rectangle-DAG lifting from conjunction width) | `conjWidth_le_of_rectDAG`, `theorem_3_1` | [RectangleLifting.lean](Papers/toc_v016a013/RectangleLifting.lean) |
| Column Cleanup, Claim 7.3, Triangle Scheme, Lemma 7.4 | `columnCleanup`, `claim_7_3_empty_or_heavy`, `claim_7_3_card`, `triStep`, `lemma_7_4` | [TriangleScheme.lean](Papers/toc_v016a013/TriangleScheme.lean) |
| Lemma 7.5 & **Lemma 6.1** (Triangle Lemma) | `lemma_7_5`, `lemma_6_1` | [TriangleLemma.lean](Papers/toc_v016a013/TriangleLemma.lean) |
| **Theorem 3.3** (Triangle-DAG lifting from conjunction width) | `conjWidth_le_of_triDAG`, `theorem_3_3` | [TriangleLifting.lean](Papers/toc_v016a013/TriangleLifting.lean) |
| Section 8 translations & **Corollary 3.4** (Cutting Planes from Resolution width) | `certComplexity`, `unaryLiftedCNF`, `triDAG_composeInd_le_unaryLifted`, `corollary_3_4`, `exists_mKW_reduction_of_cover`, `exists_mKW_of_composeInd_cnf` | [Translations.lean](Papers/toc_v016a013/Translations.lean) |
| **Corollary 3.2** (Exponential monotone circuit lower bound for `3XOR-SAT`) | `threeXorSat`, `monotone_threeXorSat`, `exists_deg3_expander_multigraph`, `corollary_3_2` | [ApplicationsXorSat.lean](Papers/toc_v016a013/ApplicationsXorSat.lean) |
| Expander graph PHP & linear Resolution width lower bound | `BipartitePHP`, `exists_expander_bipartitePHP`, `duplicatorStrategy_ontoFuncGraphPHP` | [GraphPHP.lean](Papers/toc_v016a013/GraphPHP.lean) |
| Nullstellensatz refutation of graph PHP & unary-lifting | `ns_refutableInDegree_ontoFuncGraphPHP`, `bsTree`, `ns_refutableInDegree_unaryLifted`, `ns_refutableInDegree_rename` | [NullstellensatzLifting.lean](Papers/toc_v016a013/NullstellensatzLifting.lean) |
| **Corollary 3.5** ($O(\log N)$-degree Nullstellensatz vs. $2^{N^{\Omega(1)}}$ Cutting Planes) | `corollary_3_5` | [ApplicationsNS.lean](Papers/toc_v016a013/ApplicationsNS.lean) |
| Joint non-vacuity witnesses | `witness_isRhoStructured_nondegenerate`, `witness_theorem_3_1_nondegenerate`, `witness_theorem_3_3_nondegenerate`, `witness_corollary_3_4_nondegenerate` | [Witnesses.lean](Papers/toc_v016a013/Witnesses.lean) |

## Upstream Libraries Reused

This formalization builds directly on canonical definitions and theorems from `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Circuits & Boolean analysis**: `Cslib.Circuits.Circuit`, `Cslib.Circuits.Monotone.signature`, `Cslib.Circuits.Monotone.interpretation`, `Cslib.BitString.chi`, `Cslib.BitString.fourierCoeff`, `Cslib.BitString.bias`, `Cslib.BitString.mem_support_of_sum_abs_bias_lt_one`, and the Level-$k$ Fourier inequality `Cslib.BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow`.
- **Communication & probability**: `Cslib.Communication.Lifting.ind`, `Cslib.Communication.Protocol`, `Cslib.Communication.ExceedsAt`, `Cslib.Probability.PMF.minEntropy`, and `PMF.uniformOfFinset`.
- **Propositional proof complexity**: `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.CNF.RefutableInWidth`, `Cslib.Logic.PL.CNF.RefutableInSize`, `Cslib.Logic.PL.CNF.DuplicatorStrategy`, `Cslib.Logic.PL.Tseitin.exists_expander_tseitinFormula`, `Cslib.Logic.PL.CuttingPlanes.RefutableInSize`, `Cslib.Logic.PL.NS.RefutableInDegree`, and `Cslib.Logic.PL.CNF.toBoolPolys`.

## Proof Architecture Notes

- **Direct proof of Claim 9.1**: The cited Fourier calculation `[22, Lem. 8, Eq. 4]` is proved directly in [RowFullRange.lean](Papers/toc_v016a013/RowFullRange.lean) from `Cslib.BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow` under standard Lean axioms.
- **Elementary potential proof of Lemma 7.5**: Rather than invoking continuous calculus for the triangle weight inequality, [TriangleLemma.lean](Papers/toc_v016a013/TriangleLemma.lean) gives a direct telescoping row-potential proof (`rowPotential`) showing `∑_x w_T(x) ≤ |X|`.
- **Deterministic degree-3 and bipartite PHP expanders**: [ApplicationsXorSat.lean](Papers/toc_v016a013/ApplicationsXorSat.lean) constructs degree-3 expander multigraphs by replacing each vertex of the degree-$\le 120$ expander from `Tseitin.exists_expander_tseitinFormula` with a 120-vertex path, and [GraphPHP.lean](Papers/toc_v016a013/GraphPHP.lean) constructs expander bipartite PHP instances by combining that multigraph with a 2-edge path, establishing linear Resolution width via matching-freedom closure (`nbhd_freePigeons_card_le`) and `CNF.DuplicatorStrategy`.
- **Unary + binary-search CNF lifting**: In [Translations.lean](Papers/toc_v016a013/Translations.lean) and [ApplicationsNS.lean](Papers/toc_v016a013/ApplicationsNS.lean), `unaryLiftedCNF m F` uses $N = 3 m n$ Boolean variables (explicitly encoding the unary step bits $x'_i$ alongside the selector variables $x_i$ and Bob's $y_i$) with clause width $\max(2k, 3)$, enabling an explicit binary-search partition of unity (`bsTree`) of degree $\le \lceil \log_2 m \rceil$ over every commutative ring $R$ in `corollary_3_5`.
