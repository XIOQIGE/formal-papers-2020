# Switching for Small Strongly Regular Graphs

## Source & Attribution

- **Title**: *Switching for Small Strongly Regular Graphs*
- **Author(s)**: Ferdinand Ihringer
- **Copyright**: Copyright © 2020–2022 Ferdinand Ihringer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.08390 (`arXiv:2012.08390`, compiled source `paper_all_srgs_v16.tex`, 2022 revision); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves all mathematical theorems, lemmas, and seed-graph strong-regularity constructions in Sections 1–3 of `arXiv:2012.08390` (`paper_all_srgs_v16.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.

- **Included**:
  - Spectral parameter invariance for cospectral strongly regular graphs and strong regularity preservation under cospectrality (Section 1).
  - Godsil–McKay (GM) switching (Theorem 1) and Wang–Qiu–Hu (WQH) switching (Theorem 2) via explicit symmetric orthogonal involutions, plus parameter preservation for primitive SRGs (Section 1).
  - Munemasa's isomorphism lemma (Lemma 3) showing that `(2, 2, n - 4)` WQH switching and `(4, n - 4)` GM switching yield isomorphic graphs, together with a concrete non-trivial switching witness on `T(6)` (`SRG(15, 8, 4, 4)`).
  - Correctness and parameter invariance for the iterative BFS switching closure in Algorithm 1 (Section 2), exact non-identity conditions `(C)` and `(E)`, equivalence between union regularity and bipartite regularity in Section 2.2, and all incremental degree-spread pruning inequalities.
  - Strong regularity proofs for all geometric and algebraic seed families in Section 3: Steiner triple system block graphs `STS(19)` (`SRG(57, 24, 11, 9)`) and `STS(21)` (`SRG(70, 27, 12, 9)`), symplectic graphs `Sp(6, 2)` (`SRG(63, 30, 13, 15)`) and `Sp(4, 4)` (`SRG(85, 20, 3, 5)`), bilinear forms graphs `Bilin(2, 3, 2)` (`SRG(64, 21, 8, 6)`) and `Bilin(2, 2, 3)` (`SRG(81, 32, 13, 12)`), quadratic-form graphs `VO^-(6, 2)` (`SRG(64, 27, 10, 12)`), `VO^+(6, 2)` (`SRG(64, 28, 12, 12)`), `VNO^+(4, 3)` (`SRG(81, 24, 9, 6)`), and `VNO^-(4, 3)` (`SRG(81, 30, 9, 12)`), `(K_5 - e)`-freeness and complement `(K_7 - e)`-freeness of `VO^-(6, 2)` witnessing `R(K_5 - e, K_7 - e) ≥ 65`, the dual hyperoval generalized quadrangle `GQ(5, 3)` (`SRG(96, 20, 4, 4)`), `Haemers(4)` (`SRG(96, 19, 2, 4)`), and the clique/coclique necessary conditions for partial geometries `pg(6, 4, 3)`, `pg(6, 6, 4)`, and `pg(5, 5, 2)`.
- **Out of scope (empirical enumeration data)**:
  - Exhaustive computer-search graph counts, canonical-form tables, and automorphism-group distributions computed externally via `nauty-traces`, `cliquer`, and `SageMath` in Sections 2 and 3.
- **Statement discrepancies**:
  - Three quadratic-form formulas written in Sections 3.5, 3.6, 3.8, and 3.9 have minor typographic discrepancies in the compiled source; compiling counterexamples and repaired constructions are documented in [Formalization Notes](#formalization-notes). (In addition, Table 1 row `(85, 30, 3, 5)` prints `30` in place of the true valency `20` of `Sp(4, 4)` proved in Section 3.11.)

## Section-to-Module Map

| Source section | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 1 (p. 2) | `Papers/arxiv-2012.08390/CospectralSRG.lean` | `isSRGWith_param_eq_of_areCospectral`, `isSRGWith_of_areCospectral` |
| Section 1 (Theorem 1, Theorem 2) & Sections 2.1–2.2 | `Papers/arxiv-2012.08390/Switching.lean` | `gmSwitch`, `IsGMValid`, `gm_switching_areCospectral`, `wqhSwitch`, `IsWQHValid`, `isWQHValid_iff_bipartiteRegular`, `wqh_switching_areCospectral` |
| Section 1 (Lemma 3) & Section 2.2 | `Papers/arxiv-2012.08390/MunemasaAndPruning.lean` | `gm_switching_isSRGWith`, `wqh_switching_isSRGWith`, `gm_wqh_isomorphic_of_card_four`, `induced_deg_spread_le_sub`, `bipartite_deg_right_eq_of_regular`, `bipartite_deg_left_spread_le` |
| Section 2 (Algorithm 1) | `Papers/arxiv-2012.08390/CospectralSRG.lean` | `iterSwitchStep`, `iterSwitchClosure`, `mem_iterSwitchClosure_iff_reachable`, `isSRGWith_of_mem_iterSwitchClosure` |
| Sections 3.2, 3.4, 3.7, 3.10 | `Papers/arxiv-2012.08390/SteinerAndBilinearSeeds.lean` | `steinerBlockGraph`, `isSRGWith_steinerBlockGraph`, `isSRGWith_steinerBlockGraph_sts19`, `isSRGWith_steinerBlockGraph_sts21`, `pg_6_6_4_compl_has_seventy_cocliques`, `bilinGraph`, `bilinGraph_subspace_characterization`, `isSRGWith_bilinGraph`, `isSRGWith_bilinGraph_2_3_2`, `isSRGWith_bilinGraph_2_2_3` |
| Sections 3.3 & 3.11 | `Papers/arxiv-2012.08390/SymplecticSeeds.lean` | `symplecticAltForm`, `symplecticGraph`, `isSRGWith_symplecticGraph`, `isSRGWith_symplecticGraph_6_2`, `isSRGWith_symplecticGraph_4_4`, `pg_6_4_3_has_fortyfive_cliques` |
| Sections 3.5 & 3.6 | `Papers/arxiv-2012.08390/QuadraticFormSeeds.lean` | `cayleyDiffGraph`, `isSRGWith_cayleyDiffGraph`, `voMinusSixTwoGraph`, `isSRGWith_voMinusSixTwoGraph`, `voPlusSixTwoGraph`, `isSRGWith_voPlusSixTwoGraph` |
| Sections 3.8 & 3.9 | `Papers/arxiv-2012.08390/VnoQuadraticSeeds.lean` | `vnoPlusFourThreeGraph`, `isSRGWith_vnoPlusFourThreeGraph`, `vnoMinusFourThreeGraph`, `isSRGWith_vnoMinusFourThreeGraph`, `pg_5_5_2_has_eightyone_cliques` |
| Section 3.5 (`R(K_5 - e, K_7 - e)`) | `Papers/arxiv-2012.08390/QuadraticFormRamsey.lean` | `voMinusSixTwoGraph_k5_sub_edge_free`, `voMinusSixTwoGraph_compl_k7_sub_edge_free` |
| Sections 3.12 & 3.13 | `Papers/arxiv-2012.08390/QuadrangleAndHaemersSeeds.lean` | `t2StarBlocks`, `isGeneralizedQuadrangle_t2Star`, `isGeneralizedQuadrangle_t2StarDual`, `isSRGWith_gq53`, `haemersFourGraph`, `isSRGWith_haemersFourGraph` |
| Sections 3.5, 3.6, 3.8, 3.9 (Errata) | `Papers/arxiv-2012.08390/ErrataCounterexamples.lean` | `not_isSRGWith_voMinusLiteral`, `not_isSRGWith_voPlusLiteral_zero`, `not_isSRGWith_voPlusLiteral_one`, `not_isSRGWith_vnoIndef_81_24_9_6`, `not_isSRGWith_vnoSum_81_30_9_12` |

## Formalization Notes

This document records three typographic discrepancies in the quadratic-form formulas of Ferdinand Ihringer, *Switching for Small Strongly Regular Graphs* (`arXiv:2012.08390`, compiled source `paper_all_srgs_v16.tex`), together with compiling counterexamples on `Fin 6 → ZMod 2` and `Fin 4 → ZMod 3` in [`ErrataCounterexamples.lean`](Papers/arxiv_2012_08390/ErrataCounterexamples.lean) and repaired constructions in [`QuadraticFormSeeds.lean`](Papers/arxiv_2012_08390/QuadraticFormSeeds.lean) and [`VnoQuadraticSeeds.lean`](Papers/arxiv_2012_08390/VnoQuadraticSeeds.lean).

### 1. Diagonal Tail in the Formula for `VO^-(6, 2)` (Section 3.5, lines 647–651)

- **Source statement**: For $q = 2$, Section 3.5 writes
  $$Q(x) = \alpha x_1^2 + \beta x_1 x_2 + x_2^2 + \dots + x_{2d}^2$$
  with $(\alpha, \beta) = (1, 1)$ on $\mathbb{F}_2^{2d}$ and defines $VO^-(2d, q)$ by joining distinct $x, y$ with $Q(x - y) = 0$.
- **Discrepancy**: Over $\mathbb{F}_2$, $x_i^2 = x_i$ for all $x_i \in \mathbb{F}_2$, so the literal expression for $d = 3$ simplifies to the affine-type form
  $$Q_{\mathrm{lit}}^-(x) = x_1 + x_1 x_2 + x_2 + x_3 + x_4 + x_5 + x_6,$$
  which vanishes on $31$ nonzero vectors of $\mathbb{F}_2^6$. Thus the resulting graph is $31$-regular rather than an $\mathrm{SRG}(64, 27, 10, 12)$. The standard elliptic quadratic form in characteristic $2$ uses hyperbolic pairs $x_3 x_4 + x_5 x_6$ in place of $x_3^2 + x_4^2 + x_5^2 + x_6^2$:
  $$Q^-(x) = x_1^2 + x_1 x_2 + x_2^2 + x_3 x_4 + x_5 x_6.$$
- **Counterexample & repair**:
  - Disproof: `Papers.arxiv_2012_08390.not_isSRGWith_voMinusLiteral` in [`ErrataCounterexamples.lean`](Papers/arxiv_2012_08390/ErrataCounterexamples.lean) proves `¬voMinusLiteralGraph.IsSRGWith 64 27 10 12`.
  - Repair: `Papers.arxiv_2012_08390.isSRGWith_voMinusSixTwoGraph` in [`QuadraticFormSeeds.lean`](Papers/arxiv_2012_08390/QuadraticFormSeeds.lean) proves `voMinusSixTwoGraph.IsSRGWith 64 27 10 12`.

### 2. Diagonal Form in the Formula for `VO^+(6, 2)` (Section 3.6, lines 714–716)

- **Source statement**: Section 3.6 defines $VO^+(2d, q)$ by the same template as Section 3.5 with $(\alpha, \beta) = (1, 0)$ for $q = 2$.
- **Discrepancy**: Setting $(\alpha, \beta) = (1, 0)$ in the literal formula yields
  $$Q_{\mathrm{lit}}^+(x) = x_1^2 + x_2^2 + x_3^2 + x_4^2 + x_5^2 + x_6^2 = x_1 + x_2 + x_3 + x_4 + x_5 + x_6$$
  over $\mathbb{F}_2$, a linear functional taking the value $0$ on $31$ nonzero vectors and the value $1$ on $32$ vectors. Neither $Q_{\mathrm{lit}}^+(x - y) = 0$ ($31$-regular) nor $Q_{\mathrm{lit}}^+(x - y) = 1$ ($32$-regular) produces an $\mathrm{SRG}(64, 28, 12, 12)$. The hyperbolic quadratic form on $\mathbb{F}_2^6$ is
  $$Q^+(x) = x_1 x_2 + x_3 x_4 + x_5 x_6,$$
  with adjacency defined by $Q^+(x - y) = 1$ (which has $28$ nonzero solutions in $\mathbb{F}_2^6$).
- **Counterexamples & repair**:
  - Disproofs: `Papers.arxiv_2012_08390.not_isSRGWith_voPlusLiteral_zero` and `Papers.arxiv_2012_08390.not_isSRGWith_voPlusLiteral_one` in [`ErrataCounterexamples.lean`](Papers/arxiv_2012_08390/ErrataCounterexamples.lean) prove that neither `voPlusLiteralZeroGraph` nor `voPlusLiteralOneGraph` is an $\mathrm{SRG}(64, 28, 12, 12)$.
  - Repair: `Papers.arxiv_2012_08390.isSRGWith_voPlusSixTwoGraph` in [`QuadraticFormSeeds.lean`](Papers/arxiv_2012_08390/QuadraticFormSeeds.lean) proves `voPlusSixTwoGraph.IsSRGWith 64 28 12 12`.

### 3. Transposed Quadratic Forms for `VNO^+(4, 3)` and `VNO^-(4, 3)` (Sections 3.8–3.9, lines 867 & 935)

- **Source statement**: Section 3.8 defines $VNO^+(4, 3)$ (parameters $(81, 24, 9, 6)$) via $Q(x) = x_1^2 - x_2^2 + x_3^2 + x_4^2 = 1$, and Section 3.9 defines $VNO^-(4, 3)$ (parameters $(81, 30, 9, 12)$) via $Q(x) = x_1^2 + x_2^2 + x_3^2 + x_4^2 = 1$.
- **Discrepancy**: Over $\mathbb{F}_3$, the two quadratic forms are transposed between the two sections:
  - $Q^+(x) = x_1^2 + x_2^2 + x_3^2 + x_4^2$ has discriminant $+1 \equiv 1 \pmod 3$ (a square in $\mathbb{F}_3$), and $Q^+(v) = 1$ has $24$ solutions in $\mathbb{F}_3^4$, yielding $VNO^+(4, 3) = \mathrm{SRG}(81, 24, 9, 6)$.
  - $Q^-(x) = x_1^2 - x_2^2 + x_3^2 + x_4^2$ has discriminant $-1 \equiv 2 \pmod 3$ (a non-square in $\mathbb{F}_3$), and $Q^-(v) = 1$ has $30$ solutions in $\mathbb{F}_3^4$, yielding $VNO^-(4, 3) = \mathrm{SRG}(81, 30, 9, 12)$.
- **Counterexamples & repairs**:
  - Disproofs: `Papers.arxiv_2012_08390.not_isSRGWith_vnoIndef_81_24_9_6` and `Papers.arxiv_2012_08390.not_isSRGWith_vnoSum_81_30_9_12` in [`ErrataCounterexamples.lean`](Papers/arxiv_2012_08390/ErrataCounterexamples.lean) prove that the transposed forms produce $30$-regular and $24$-regular graphs respectively.
  - Repairs: `Papers.arxiv_2012_08390.isSRGWith_vnoPlusFourThreeGraph` (`SRG(81, 24, 9, 6)`) and `Papers.arxiv_2012_08390.isSRGWith_vnoMinusFourThreeGraph` (`SRG(81, 30, 9, 12)`) in [`VnoQuadraticSeeds.lean`](Papers/arxiv_2012_08390/VnoQuadraticSeeds.lean).
