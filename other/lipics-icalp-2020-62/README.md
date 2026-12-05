# $d$-To-1 Hardness of Coloring $3$-Colorable Graphs with $O(1)$ Colors

Complete Lean 4 (`v4.36.0`) formalization of Venkatesan Guruswami and Sai Sandeep,
*"$d$-To-1 Hardness of Coloring $3$-Colorable Graphs with $O(1)$ Colors"*
(LIPIcs ICALP 2020, DOI `10.4230/LIPIcs.ICALP.2020.62`), verified unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the open Exact $d$-to-1 and
$d$-to-$d$ Conjectures formulated explicitly as `Prop` hypotheses.

## Source & Attribution

- **Title**: *$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors*
- **Author(s)**: Venkatesan Guruswami and Sai Sandeep
- **Copyright**: Copyright © Venkatesan Guruswami and Sai Sandeep (retained under CC BY 3.0).
- **Source**: `lipics-icalp-2020-62`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62; LIPIcs ICALP 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.lipics_icalp_2020_62.ExactDTo1Conjecture` (Conjecture 3, simple bipartite exact $d$-to-1 Label Cover)
  - `Papers.lipics_icalp_2020_62.MultigraphExactDTo1Conjecture` (Section 2.1 / Section 4 multigraph exact $d$-to-1 Label Cover)
  - `Papers.lipics_icalp_2020_62.DToDConjecture` (Conjecture 4, $d$-to-$d$ Label Cover)

Every supporting external theorem cited by the paper—Sinkhorn–Knopp / Csima–Datta symmetric matrix
scaling, 1D and generalized two-function Borell inequalities, the vector-valued Bonami
fourth-moment inequality and $C^3$ Lindeberg invariance principle, the Dinur–Mossel–Regev
noise-correlation theorem (Theorem 7), the symmetric chain decomposition and Poljak–Rödl
arc-graph coloring reductions (Lemma 8), and the polynomial-time reduction from Conjecture 3 to
Conjecture 4—is proved in full under standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/lipics_icalp_2020_62.lean` | Root re-export barrel |
| `Papers/lipics_icalp_2020_62/MarkovChain.lean` | Symmetric Markov chain spectral radius and **Lemma 10** (`exists_disjoint_symmetric_markovChain`, `exists_disjoint_symmetric_markovChain_one`) |
| `Papers/lipics_icalp_2020_62/GaussianOU.lean` | Bivariate Gaussian quadrant probabilities, Stein identities, and 1D Ornstein–Uhlenbeck heat flow |
| `Papers/lipics_icalp_2020_62/Borell.lean` | 1D and generalized product two-function Borell inequalities (`twoFunctionBorellInequality_fin_one`, `gaussianQuadrant_neg_le_integral_mul`) |
| `Papers/lipics_icalp_2020_62/Fourier.lean` | Product orthonormal Fourier analysis, tensor Markov operators, **Definition 5** (`lowDegInfluence`), and **Lemma 6** (`lowDegInfluence_groupFunc_le`) |
| `Papers/lipics_icalp_2020_62/VecBonami.lean` | Vector-valued multilinear polynomials and the fourth-moment Bonami inequality (`integral_vecPolyEval_pow_four_le`) |
| `Papers/lipics_icalp_2020_62/Invariance.lean` | Vector-valued $C^3$ Lindeberg invariance principle (`vecPolyEval_invariance_C3`) and smooth `[0, 1]`-distance test functions (`smoothDist01Sq`) |
| `Papers/lipics_icalp_2020_62/NoiseCorrelation.lean` | **Theorem 7** (`dinur_mossel_regev_theorem`, Dinur–Mossel–Regev noise correlation) |
| `Papers/lipics_icalp_2020_62/ArcColoring.lean` | Symmetric chain decomposition (`exists_comparable_partition_poljakRodlB`), Poljak–Rödl arc-graph reductions (`arcGraph`, `arcGraph2`), and **Lemma 8** (`gapColoring_three_npHard_of_exists_q`) |
| `Papers/lipics_icalp_2020_62/LabelCover.lean` | **Definition 2**, **Conjecture 3** (`ExactDTo1Conjecture`, `MultigraphExactDTo1Conjecture`), **Conjecture 4** (`DToDConjecture`), Conjecture 3 → Conjecture 4 reduction (`multigraphExactDTo1Conjecture_imp_dToDConjecture`), and **Section 4** (`multigraphExactDTo1Conjecture_succ`) |
| `Papers/lipics_icalp_2020_62/Main.lean` | Long Code reduction (`longCodeGraph`), **Theorem 9** (`theorem9_gapColoringIndepSet_two_mul`, `theorem9_gapColoringIndepSet`), **Theorem 1** (`theorem1_threeColoring_npHard`, `theorem1_threeColoring_npHard_of_multigraph`), and non-vacuity witnesses |

## Main Results Index

| Paper Item | Lean Declaration (`Papers.lipics_icalp_2020_62.*`) |
| :--- | :--- |
| Theorem 1 | `theorem1_threeColoring_npHard`, `theorem1_threeColoring_npHard_of_multigraph` |
| Definition 2 | `IsExactDTo1`, `IsExactDTo1Instance`, `GapExactDTo1`, `GapMultigraphExactDTo1` |
| Conjecture 3 | `ExactDTo1Conjecture`, `MultigraphExactDTo1Conjecture` |
| Conjecture 4 | `dToDRel`, `DToDConstraint`, `dToDEval`, `IsTValidLabeling`, `isatVal`, `GapDToDLabelCover`, `DToDConjecture` |
| Conjecture 3 → 4 | `exactDTo1Conjecture_imp_dToDConjecture`, `multigraphExactDTo1Conjecture_imp_dToDConjecture` |
| Definition 5 | `lowDegInfluence`, `sum_lowDegInfluence_le` |
| Lemma 6 | `groupFunc`, `lowDegInfluence_groupFunc_le` |
| Theorem 7 | `dinur_mossel_regev_theorem` |
| Lemma 8 | `GapColoring`, `poljakRodlB`, `arcGraph`, `arcGraph2`, `gapColoring_three_npHard_of_exists_q` |
| Theorem 9 | `GapColoringIndepSet`, `longCodeGraph`, `theorem9_gapColoringIndepSet_two_mul`, `theorem9_gapColoringIndepSet` |
| Lemma 10 | `exists_disjoint_symmetric_markovChain`, `exists_disjoint_symmetric_markovChain_one` |
| Section 4 | `extendDTo1`, `liftDTo1Graph`, `multigraphExactDTo1Conjecture_succ` |

## Upstream Infrastructure Reused

- **Mathlib**: finite measure theory, Gaussian measures, calculus and derivatives, real matrix
  spectral theory (`Matrix.IsHermitian.eigenvectorBasis`), doubly stochastic matrices, simple
  graphs, and `Finset`/`Fintype` combinatorics.
- **Cslib / CslibFrontier**: multi-tape polynomial-time computability (`ComputableInPolyTime`,
  `fun_prop` list and binary/unary arithmetic combinators), promise and gap problems
  (`PromiseProblem`, `PromiseProblem.PolyTimeReducible`, `PromiseProblem.NPHard`,
  `PromiseProblem.gapMax`), encoded constraint graphs and Label Cover (`Cslib.PCP.Encoded.Graph`,
  `GapLabelCover`, `projectionEval`), graph coloring and independent sets (`Cslib.Complexity.Graph`,
  `KColoring`, `Graph.indepNum`), bivariate Gaussian correlation and Borell reduction
  (`correlatedGaussian`, `TwoFunctionBorellInequality`, `gaussianQuadrant`), and Lindeberg
  smooth-test / moving-average calculus (`SmoothTests`, `PiUpdate`, `LipschitzSmoothing`).

## Formalization Notes

- **Label-set size bound in Section 3.3 (Proof of Theorem 9):** In the proof of Theorem 9
  (`paper.md`, Section 3.3), each vertex $w \in Z$ is assigned
  $L(w) = \{ i \in [dR] : I_i^{\le d k}(g_w) \ge \delta / d \}$. Because the sum of degree-$(dk)$
  influences is bounded by $dk$, Markov's inequality gives
  $|L(w)| \le \frac{dk}{\delta / d} = \frac{d^2 k}{\delta}$ (rather than the $kd/\delta$ written in
  the prose summary). Setting $t = \lfloor d^2 k / \delta \rfloor + 1$ satisfies Conjecture 4's
  universal quantification over $t \in \mathbb{N}$ and proves Theorem 9 verbatim.
- **Base case $d = 1$ in Theorem 9:** As noted in Section 3.2 of the paper, Lemma 10 gives a
  disjoint-support symmetric Markov chain on $[q]^d$ with $r(T) < 1$ for $d \ge 2$ and $q \ge 2d$
  (matching $q = 2d$ in `theorem9_gapColoringIndepSet_two_mul`), whereas for $d = 1$ the companion
  non-bipartite chain from Dinur–Mossel–Regev has $(q, d) = (3, 1)$
  (`exists_disjoint_symmetric_markovChain_one`), yielding the unified `theorem9_gapColoringIndepSet`
  and `theorem1_threeColoring_npHard` for all $d \ge 1$.
- **Soundness phrasing in Section 4:** In Section 4's informal summary, item 2 writes "violates at
  least $\epsilon$" while the soundness proof immediately below proves the intended statement: if no
  labeling satisfies more than an $\epsilon$ fraction of constraints in $G$, then no labeling
  satisfies more than a $2\epsilon$ fraction in $G'$. Calling the $d$-to-1 hypothesis at $\epsilon / 2$
  yields `multigraphExactDTo1Conjecture_succ` for every $\epsilon \in (0, 1)$.
- **Loopless $d$-to-$d$ constraint graphs:** `GapDToDLabelCover` enforces looplessness
  (`∀ e ∈ g.edges, e.src ≠ e.dst`), matching the paper's simple graph model `(V, E)` and satisfied
  by the `dTo1ToDToDGraph` reduction from Conjecture 3; this guarantees every edge generated by
  `longCodeGraph` connects distinct vertices in the undirected `Cslib.Complexity.Graph`.
- **Promise disjointness in `GapColoringIndepSet`:** `GapColoringIndepSet q ε` requires nonempty
  vertex sets (`0 < G.vertices`) and uses `min ε (1 / (q : ℝ))` for the no-instance independent-set
  threshold. This ensures that for all `ε > 0`, any `q`-colorable graph (which necessarily has
  `G.indepNum ≥ G.vertices / q`) cannot lie in the no-instance class, maintaining disjoint yes/no
  promise sets across all `ε > 0`.
- **Simple directed `(src, dst)` pairs and decoupled labelings in `IsSimpleBipartite`:**
  `IsSimpleBipartite` enforces `Nodup` on directed `(src, dst)` endpoint pairs, while
  `Encoded.Graph.toGraph projectionEval` decouples source and target labelings per vertex; this makes
  simple constraint graphs polynomial-time equivalent to simple bipartite constraint graphs for
  `ExactDTo1Conjecture` without requiring an explicit disjoint `X`/`Y` vertex bipartition.
