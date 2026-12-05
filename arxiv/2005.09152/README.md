# Formalization of *Lasso formulation of the shortest path problem* (`arXiv:2005.09152v1`)

This directory contains a Lean 4 formalization of Anqi Dong, Amirhossein Taghvaei, and
Tryphon T. Georgiou, *"Lasso formulation of the shortest path problem"* (`arXiv:2005.09152v1`,
arXiv math.OC, 2020-05-18).

All declarations live inside `namespace Papers.arxiv_2005_09152` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

## Source & Attribution

- **Title**: *Lasso formulation of the shortest path problem*
- **Author(s)**: Anqi Dong, Amirhossein Taghvaei, Tryphon T. Georgiou
- **Copyright**: Copyright © 2020 Anqi Dong, Amirhossein Taghvaei, Tryphon T. Georgiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.09152 (`arXiv:2005.09152v1`, submitted 2020-05-18); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records six localized typographical or algebraic discrepancies observed while
formalizing Anqi Dong, Amirhossein Taghvaei, and Tryphon T. Georgiou, *"Lasso formulation of
the shortest path problem"* (`arXiv:2005.09152v1`, `main-ArXiv.tex`).
In each case, the paper's headline mathematical claims hold after substituting the exact
intermediate expression, and the literal printed expression is shown not to hold as stated by an
explicit theorem in `namespace Papers.arxiv_2005_09152` proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Reduced Matrix `J` in Lemma 2.1 (`main-ArXiv.tex:450-451`)

- **Source text (Lemma 2.1, `main-ArXiv.tex:450-451`)**: After partitioning out
  the root vertex `1` of an `n`-vertex tree, the paper writes the `(n - 1) × (n - 1)` matrix
  `J = I - (1 / n) 𝟙 𝟙ᵀ` (where `𝟙 ∈ ℝ^{n-1}` is the all-ones vector of length `n - 1`) and
  describes `J` as *"an orthogonal projection with null space spanned by `𝟙`"*.
- **Observation**: Because `𝟙` has dimension `n - 1` while the denominator is `n`, for every
  `n > 1` we have `J 𝟙 = (1 / n) 𝟙 ≠ 0` and `J² = I - ((n + 1) / n²) 𝟙 𝟙ᵀ ≠ J`. Equation (1)
  itself (`D⁺ = [-n⁻¹ P 𝟙 | P J]`) remains completely valid because `J` is the `(n - 1) × (n - 1)`
  principal submatrix of the `n × n` centering projection `I_n - n⁻¹ 𝟙_n 𝟙_nᵀ`.
- **Lean theorems (`Papers/arxiv_2005_09152/TreePseudoinverse.lean`)**:
  - `Papers.arxiv_2005_09152.reducedJ_mulVec_ones`: proves `(reducedJ V r *ᵥ 1) v = |V|⁻¹`.
  - `Papers.arxiv_2005_09152.reducedJ_mulVec_ones_ne_zero`: proves `reducedJ V r *ᵥ 1 ≠ 0` for
    `1 < Fintype.card V`.
  - `Papers.arxiv_2005_09152.reducedJ_mul_reducedJ_ne`: proves `reducedJ V r * reducedJ V r ≠
    reducedJ V r` for `1 < Fintype.card V`.
  - `Papers.arxiv_2005_09152.incidenceMatrix_pinv_block_eq`: verifies that Equation (1) holds.

---

### 2. Two-Tree Joining Time Formula Equation (15) (`main-ArXiv.tex:978-980,983`)

- **Source text (Section 5, Equation (15), `main-ArXiv.tex:978-980,983`)**:
  - Line 978 (`T_k^{(s)} × Ω` branch): prints the denominator as
    `|T_k^{(s)}| l_{v₂}^{(s)} - ∑_{v ∈ T_k^{(s)}} l_v^{(s)}`, substituting the global shortest-path
    distance `l_{v₂}^{(s)}` instead of `l_{v₁}^{(s)} + w(v₁, v₂)`.
  - Line 979 (`T_k^{(t)} × Ω` branch): prints `|T_k^{(t)}| l_{v₂}^{(s)} - ∑_{v ∈ T_k^{(t)}} l_v^{(t)}`,
    using `l_{v₂}^{(s)}` instead of `l_{v₁}^{(t)} + w(v₁, v₂)`.
  - Lines 980, 983 (`T_k^{(s)} × T_k^{(t)}` branch): prints
    `γ = |T_k^{(s)}| |T_k^{(t)}| l_t^{(s)} - |T_k^{(t)}| ∑_{T_k^{(s)}} l_v^{(s)} - |T_k^{(s)}| ∑_{T_k^{(t)}} l_v^{(t)}`,
    substituting `l_t^{(s)} = d(s, t)` rather than the path length `l_{v₁}^{(s)} + w(v₁, v₂) + l_{v₂}^{(t)}`
    through the candidate bridge edge `(v₁, v₂)` (these match only on edges along an optimal
    `s`-`v₂` or `s`-`t` path).
- **Lean counterexamples & repair (`Counterexamples.lean`, `TwoTreesLars.lean`, `LarsStepBounds.lean`)**:
  - `Papers.arxiv_2005_09152.twoTreesJoin_tsOmega_refutation`: on Nicholson's graph Step 0, edge `(0, 2)`
    (using `0`-indexed `Fin 9`), `twoTreesJoinLiteralTsOmega` equals `1 / 4` whereas the true joining
    time is `1 / 6`.
  - `Papers.arxiv_2005_09152.twoTreesJoin_ttOmega_refutation`: on Nicholson Step 0, edge `(5, 8)`,
    `twoTreesJoinLiteralTtOmega` equals `1 / 6` whereas the true joining time is `1 / 2`.
  - `Papers.arxiv_2005_09152.twoTreesJoin_bridge_refutation`: on Nicholson Step 3, non-optimal bridge
    `(1, 4)`, `twoTreesJoinLiteralBridge` equals `7 / 47` whereas the true joining time is `7 / 71`.
  - Repaired closed-form definition: `Papers.arxiv_2005_09152.twoTreesJoinVal`, proved equal to
    `larsJoinTime` in `Papers.arxiv_2005_09152.twoTrees_larsJoinTime_eq_twoTreesJoinVal`.

---

### 3. Section 5(a) Joining-Time Maximum Display (`main-ArXiv.tex:1007`)

- **Source text (Section 5(a), `main-ArXiv.tex:1007`)**: The second term of the displayed maximum for
  `max t_{j,k}^{join}` is written as
  `1 / (|T_k^{(t)}| l_{v_{min}^{(t)}} - ∑_{v ∈ T_k^{(s)}} l_v^{(s)})`, subtracting
  `∑_{v ∈ T_k^{(s)}} l_v^{(s)}` rather than `∑_{v ∈ T_k^{(t)}} l_v^{(t)}` (and omitting the
  root superscript on `l_{v_{min}^{(t)}} = d_t(u) + w(u, v)`).
- **Lean counterexample (`Papers/arxiv_2005_09152/Counterexamples.lean`)**:
  - `Papers.arxiv_2005_09152.sec5a_display_refutation`: on Nicholson Step 1
    (`Ts = {0}`, `Tt = {5, 7, 8}`), for the minimizing `Tt × Ω` edge `(4, 7)`,
    `sec5aLiteralSecondTerm` equals `1 / 9` whereas the true joining time is `1 / 5`.

---

### 4. Post-Connection Crossing Ratio Equation (17) (`main-ArXiv.tex:1154`)

- **Source text (Section 5(c), Equation (17), `main-ArXiv.tex:1154`)**: For edges
  `e_j ∈ A_{k+1} ∩ p_{s,t}` after the two trees connect, the paper expresses the crossing ratio
  `a_j^{(k+1)} / b_j^{(k+1)}` in terms of unsigned shortest-path distances `l_v^{(s)} = d_s(v)`
  rather than the signed potential vector `(D_{A_{k+1}}⁺)ᵀ W s_{k+1}` (`singleTreeSignedPot`),
  whose orientation flips on the `t`-side of the connecting bridge `e*`.
- **Lean counterexample & repair (`Counterexamples.lean`, `LarsFormulas.lean`, `LarsPostConn.lean`)**:
  - `Papers.arxiv_2005_09152.postConnCross_refutation`: on Nicholson Step 4 (edge `(0, 1)`),
    `postConnCrossLiteralRatio` evaluates to `1 / 5` whereas the true ratio `larsA / larsB` equals `7 / 32`.
  - Exact identity: `Papers.arxiv_2005_09152.singleTree_larsA_div_larsB`.

---

### 5. Section 5(c) Crossing-Ratio Expansion (`main-ArXiv.tex:1159-1160`)

- **Source text (Section 5(c), `main-ArXiv.tex:1159-1160`)**: Expanding `(|T_k^{(s)}| + |T_k^{(t)}|) /
  (a_j^{(k+1)} / b_j^{(k+1)})` for `e_j ∈ A_k^{(s)}`, the printed display inherits the Equation (17)
  potential substitution and prints
  `γ + |T_k^{(s)}| ∑_{R_j^{(s)}} l_v^{(s)} - |R_j^{(s)}| ∑_{T_k^{(s)}} l_v^{(s)} - |T_k^{(t)}| ∑_{R_j^{(s)}} l_v^{(t)} + |R_j^{(s)}| ∑_{T_k^{(t)}} l_v^{(t)}`.
- **Observation & Lean counterexample (`Counterexamples.lean`, `LarsPostConn.lean`)**:
  - `Papers.arxiv_2005_09152.sec5c_display_refutation`: on the minimal 4-vertex tree
    `tree4Graph` (satisfying Assumption A1 via `tree4_hasUniqueShortestPaths`) with `s = 0`,
    `t = 2`, `Ts = {0, 1, 3}`, `Tt = {2}`, and edge `(0, 1)`, `sec5cLiteralDisplay` evaluates
    to `3` while the true reciprocal ratio equals `5`.
  - Section 5(c)'s main claim—that crossing does not occur post-connection and the LARS path
    terminates immediately (`λ_{k+2} = 0`)—still holds and is proved in `LarsPostConn.lean`
    (`postConn_larsNextBreak_eq_zero`) by convex interpolation of the active-edge trajectory
    between `λ = 0` and `λ = λ_{k+1}`.

---

### 6. Mixed Dual-Variable Scaling in Section 6 ADMM Updates Equation (20) (`main-ArXiv.tex:1492-1498`)

- **Source text (Section 6, Equation (20), `main-ArXiv.tex:1492-1498`)**: After defining the
  scaled dual variable `v := u / ρ`, the `β`-update is written in scaled-dual form
  `β^{k+1} = (Qᵀ Q + ρ I)⁻¹ (Qᵀ y + ρ (α^k - v^k))`, while the `α`- and `v`-updates mix in
  unscaled-style factors `α^{k+1} = S_{λ/ρ}(β^{k+1} + ρ⁻¹ v^k)` and
  `v^{k+1} = v^k + ρ (β^{k+1} - α^{k+1})` (and line 1510 prints `w^k` in place of `v^k` in
  InADMM's `h^k`).
- **Observation & Lean counterexample (`Papers/arxiv_2005_09152/ProximalADMM.lean`)**:
  - Under the scaled dual variable `v = u / ρ`, the consistent scaled-dual updates are
    `α^{k+1} = S_{λ/ρ}(β^{k+1} + v^k)` and `v^{k+1} = v^k + (β^{k+1} - α^{k+1})`, formalized in
    `Papers.arxiv_2005_09152.lassoAdmmStep` and proved to share exact fixed points with Lasso
    minimizers and satisfy residual/objective convergence.
  - `Papers.arxiv_2005_09152.exists_literalMixedAdmmStep_fixedPoint_not_minimizer`: on the
    complete graph on `Fin 2` with unit weights, `s = 0`, `t = 1`, `λ = 1`, and `ρ = 2`, the
    literal mixed-scaling operator `literalMixedAdmmStep` fixes `(0, 0, 1)` even though `β = 0`
    is strictly suboptimal relative to `β = 1 / 2`.

## Scope & Coverage

- **Formalized results**: Every formal definition, lemma, algorithm, counterexample, worked example,
  and theorem from Sections 2–6 and Appendices A–C of `main-ArXiv.tex`
  is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
  - Tree path matrices and Moore–Penrose pseudoinverses (Definition 2.1, Lemma 2.1, Eq. (1), Appendices A–B).
  - Dijkstra's algorithm (Algorithm 1, Section 2.3) and shortest-path tree invariants.
  - Linear programming relaxation (Eqs. (3)–(4)), integrality under unique shortest paths, virtual-edge cycle
    interpretation (Remark 3.1), KKT optimality (Eqs. (5)–(9)) and Tibshirani equicorrelation
    uniqueness (Sections 3.1–3.3, 4.1, Lemma 3.2 / Appendix C).
  - LARS regularization path (Algorithm 2, Section 4.2, Eqs. (10)–(14)), Nicholson's 9-vertex example (Section 4.3,
    Figure 1), and the full bidirectional Dijkstra–LARS equivalence, cycle-free growth (Remark 5.1,
    "No cycles"), post-connection termination, and `λ → 0⁺` shortest-path recovery (Section 5, Eqs. (15)–(18)).
  - Non-uniqueness counterexample `C₄` without Assumption A1 (`HasUniqueShortestPaths`, Remark 3.3).
  - Proximal ADMM splitting (Eqs. (19)–(20)), Woodbury identity (Eq. (21)), InADMM rewrite, `2|E|` sparsity of `Q`, and
    fixed-point / residual / objective convergence (Section 6).
- **Localized formalization notes**: Six typographical or formula discrepancies in the preprint
  (affecting secondary descriptions or intermediate display equations while leaving the paper's
  headline claims intact) are documented with concrete counterexamples and amended formulations
  in `## Formalization Notes`.
- **Empirical and informal prose exclusions**:
  - Remark 3.3 (`main-ArXiv.tex:663-666`): the informal generic perturbation note is
    prose commentary; the deterministic necessity of Assumption A1 is formalized via the `C₄`
    counterexample in `Counterexamples.lean`.
  - Section 6.1 Random Graph (`main-ArXiv.tex:1691-1713`) and Section 6.2 Intelligent Scissors
    (`main-ArXiv.tex:1715-1785`): empirical numerical experiments and convergence plots containing
    no mathematical theorem statements.
  - Section 7 Conclusion (`main-ArXiv.tex:2111-2114`): summary prose.

## Canonical Upstream Carriers

- Graphs, trees, acyclicity, walks, paths, trails: `Mathlib.Combinatorics.SimpleGraph.*`
  (`SimpleGraph`, `IsTree`, `IsAcyclic`, `Walk`, `Walk.IsPath`, `Walk.IsTrail`).
- Edge orientations: `PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic`
  (`SimpleGraph.EdgeOrientation`).
- Positive edge weights and shortest-path distances: `PaperLib.Combinatorics.WeightedGraph.Metric`
  (`SimpleGraph.IsPosEdgeWeight`, `Walk.weight`, `weightedDist`).
- Weighted graph Laplacian: `PaperLib.Combinatorics.MatrixTree.Laplacian`
  (`SimpleGraph.weightedLapMatrix`).
- Moore–Penrose pseudoinverse and Woodbury identity:
  `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` (`Matrix.pinv`, `Matrix.IsMoorePenroseInverse`)
  and `PaperLib.LinearAlgebra.Matrix.Woodbury`.
- Lasso objective and soft-thresholding:
  `PaperLib.Optimization.Sparse.TikhonovLasso` (`Optimization.weightedLassoObj`,
  `Optimization.IsWeightedLassoMin`, `Optimization.vecSoftThreshold`) and
  `PaperLib.Statistics.HighDimensional.SoftThresholding` (`Real.softThreshold`).
- Augmented Lagrangian and ADMM convergence:
  `PaperLib.Optimization.ADMM.AdmmSplitting` (`Optimization.admmCompositeObj`,
  `Optimization.augLagrangian`, `Optimization.admmStep`,
  `Optimization.admmStep_eq_self_iff_isAugLagSaddlePoint`, `Optimization.tendsto_admmStep_*`).

## Module Map

| Module | Sections / Contents |
|:--- |:--- |
| `Defs.lean` | Sec. 2.1, 3.1–3.3 (Eqs. (3), (5)): `incidenceMatrix` (`D` on `SimpleGraph.EdgeOrientation`), `Q = D W⁻¹`, `demandVec`, `walkIncidence`, `HasUniqueShortestPaths`, `lassoObj`, `IsLassoMinimizer` |
| `TreePseudoinverse.lean` | Sec. 2.1 (Def. 2.1, Lemma 2.1, Eq. (1)), Sec. 3.3, App. A–B: `treePathMatrix`, `D⁺ = [-n⁻¹ P 𝟙 \| P J]`, `J` formalization note, `activeIncidence`, block pseudoinverses |
| `TreePotentials.lean` | Sec. 5, App. A–B: `treeDist`, `treeSubtree` (`R_e`), `treeAwaySign`, path-matrix potential identities |
| `LPAndKKT.lean` | Sec. 3.1 (Remark 3.1, Eq. (4)), Sec. 3.3, Sec. 4.1 (Eqs. (6)–(9)), App. C: `virtualEdgeMatrix`, LP relaxation & integrality, KKT iff, Tibshirani Lemma 2 uniqueness |
| `Dijkstra.lean` | Sec. 2.3 (Alg. 1), Sec. 5: `dijkstraSeq` / `dijkstraVisited` / `dijkstraDist`, correctness, `IsShortestPathTree`, frontier minimization |
| `LarsFormulas.lean` | Sec. 4.2 (Alg. 2, Eqs. (10)–(14)), Sec. 5(c): `larsA`, `larsB`, `larsBeta`, joining/crossing times, active equicorrelation, `singleTreeSignedPot`, Eq. (17) |
| `TwoTreesLars.lean` | Sec. 5, App. A–B: `twoTreesSign`, `twoTrees_Qa_sub_y`, `twoTrees_Qb`, closed-form two-tree Eq. (15) and Eq. (16) |
| `LarsTwoTreeState.lean` | Sec. 5: `TwoTreeInv`, `PostConnInv`, `tsFrontDen`, `bridgeDen`, `twoTreesJoinVal`, `twoTreesNextJoin`, Step 0 (`A = ∅`) |
| `LarsStepBounds.lean` | Sec. 5(a)–(b): zero crossing time, `larsNextBreak = twoTreesNextJoin`, KKT optimality and uniqueness on `(λ_{k+1}, λ_k]` |
| `LarsDijkstraStep.lean` | Sec. 2.3, Sec. 5: threshold attainment, `MsNext + MtNext ≤ d(s, t)`, `twoTreeInv_step`, Dijkstra prefix alignment |
| `LarsPostConn.lean` | Sec. 5(c): `postConnSign`, merged spanning tree, zero crossing/joining post-connection, uniqueness on `(0, λ_{K+1}]`, `0⁺` convergence |
| `MainTheorems.lean` | Sec. 3.2, 3.3 (Lemma 3.2), Sec. 5 (Remark 5.1): `twoTrees_no_cycles`, `lasso_unique_of_hasUniqueShortestPaths`, `lars_dijkstra_correspondence`, `lasso_tendsto_shortestPath` |
| `NicholsonGraph.lean` | Sec. 4.3, Fig. 1: 9-vertex Nicholson graph, Assumption A1 verification, Steps 1–3 SPTs, Step 0 (`λ₁ = 1/2`) |
| `NicholsonSteps.lean` | Sec. 4.3, Fig. 1(b)–(d): Nicholson LARS breakpoints `λ₂ = 1/3`, `λ₃ = 1/5`, `λ₄ = 7/47` |
| `Examples.lean` | Sec. 4.3, Fig. 1(e)–(g): Nicholson Step 4 post-connection solution path, `λ₅ = 0` termination, and `0-1-2-5-8` recovery |
| `Counterexamples.lean` | Sec. 3.3 (Remark 3.3, `C₄`) and formalization note counterexamples: non-uniqueness without A1; refutations of literal Eq. (15), Sec. 5(a), Eq. (17), and Sec. 5(c) |
| `ProximalADMM.lean` | Sec. 6 (Eqs. (19)–(21)): variable splitting, Augmented Lagrangian, Woodbury Eq. (21), InADMM, `2\|E\|` sparsity, ADMM fixed points & convergence, mixed-scaling formalization note |

## Headline Declarations

- `Papers.arxiv_2005_09152.incidenceMatrix_pinv_block_eq`: block formula for `D⁺` on any rooted tree (Lemma 2.1, Eq. (1)).
- `Papers.arxiv_2005_09152.dijkstra_terminates_correct`: finite termination and exact distance correctness of Algorithm 1.
- `Papers.arxiv_2005_09152.lp_unique_minimizer_of_unique_shortestPath`: exact integer recovery of the LP relaxation Eq. (4) under unique shortest path.
- `Papers.arxiv_2005_09152.isLassoMinimizer_iff_isLassoKKT`: first-order KKT equivalence (Eqs. (6)–(9)) for the Lasso formulation Eq. (5).
- `Papers.arxiv_2005_09152.lasso_unique_of_hasUniqueShortestPaths`: Lemma 3.2 (Appendix C) global uniqueness of the Lasso minimizer for all `λ > 0` under Assumption A1.
- `Papers.arxiv_2005_09152.twoTrees_no_cycles`: Remark 5.1 ("No cycles") proving vanishing intra-tree/outer joining times, unique frontier join targets, and active-graph acyclicity.
- `Papers.arxiv_2005_09152.lars_dijkstra_correspondence`: Section 5 equivalence between the LARS regularization path and bidirectional Dijkstra shortest-path trees, including Step 0, strict growth, zero crossing, merged-tree termination `λ_{K+2} = 0`, interval-wise KKT uniqueness, and `λ → 0⁺` shortest-path limit.
- `Papers.arxiv_2005_09152.lasso_tendsto_shortestPath`: global `λ → 0⁺` convergence of any Lasso minimizer trajectory to `W x^{(p)}` under Assumption A1 (valid for both `s = t` and `s ≠ t`).
- `Papers.arxiv_2005_09152.nicholson_step4_tendsto_shortestPath`: full Section 4.3 / Figure 1 verification on Nicholson's 9-vertex graph.
- `Papers.arxiv_2005_09152.cycle4_lasso_nonunique`: non-uniqueness of Lasso minimizers on `C₄` for every `λ ∈ (0, 1)` when Assumption A1 fails (Remark 3.3).
- `Papers.arxiv_2005_09152.lassoAdmmStep_fixedPoint_implies_isLassoMinimizer`,
  `Papers.arxiv_2005_09152.tendsto_lassoAdmmStep_primal_residual`,
  `Papers.arxiv_2005_09152.tendsto_lassoAdmmStep_fit_diff`: Section 6 ADMM optimality and convergence guarantees alongside Woodbury (`woodbury_lasso_identity`, Eq. (21)) and InADMM (`inadmm_beta_update_eq`).
