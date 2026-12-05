# Network Robustness via Global k-cores (`arXiv:2012.10036`)

Lean 4 formalization of all definitions, observations, theorems, and corollaries in
*Network Robustness via Global k-cores* (compiled manuscript title: *Network Robustness via Global
Coreness*) by Palash Dey, Suman Kalyan Maity, Sourav Medya, and Arlei Silva (`arXiv:2012.10036v1`).

All formal proofs in `Papers/arxiv_2012_10036/` are complete, `sorry`-free, and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorem axioms. Two statement-level refinements discovered during formalization—for Theorem 4
(inapproximability exponent regime) and Observation 3 (multi-node vs. single-node pruning)—are
documented in [Formalization Notes](#formalization-notes) alongside compiling counterexample and
sharp-repair theorems.

## Source & Attribution

- **Title**: *Network Robustness via Global k-cores* (compiled manuscript title: *Network Robustness via Global Coreness*)
- **Author(s)**: Palash Dey, Suman Kalyan Maity, Sourav Medya, Arlei Silva
- **Copyright**: Copyright © 2020 Palash Dey, Suman Kalyan Maity, Sourav Medya, Arlei Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10036 (`arXiv:2012.10036v1`); arXiv:2012.10036
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **`PaperLib.Combinatorics.SimpleGraph.Degeneracy`**: `SimpleGraph.degeneracy`,
  `SimpleGraph.IsSubgraphDegenerate`, `SimpleGraph.degeneracy_le_iff_of_finite`,
  `SimpleGraph.isSubgraphDegenerate_iff_forall_induce`, `SimpleGraph.degeneracy_bot`.
- **`CslibFrontier` (`Cslib.Complexity`)**:
  - Graph & problem encodings: `Cslib.Complexity.Graph`, `Cslib.Complexity.SetCover`,
    `Cslib.Complexity.VertexCover`, `Cslib.Complexity.WCS` (weft-2 Boolean circuits).
  - Complexity classes & reductions: `P`, `NP`, `FPT`, `DecidableInExpTime`, `WHard`, `WClass`,
    `NPHard`, `PolyTimeReducible`, `FPTReducible`, `PromiseProblem`, `PromiseP`, `PromiseNPHard`,
    `ComputableInPolyTime`, `PolyBounded`.

## Paper-to-Lean Mapping

Every compiled mathematical definition, observation, theorem, and corollary in
`main.tex` maps 1:1 to declarations inside
`namespace Papers.arxiv_2012_10036` (exported via `Papers/arxiv_2012_10036.lean`):

| Paper item (`main.tex`) | Module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Def. 1: $k$-Core (`L307-309`) | `Defs` | `kCoreStep`, `kCoreVerts`, `kCore`, `le_card_filter_adj_kCoreVerts`, `subset_kCoreVerts_of_minDegree` | Faithful |
| Def. 2: Coreness (`L310-312`) | `Defs` | `coreness`, `mem_kCoreVerts_iff_le_coreness`, `coreness_le_degree` | Faithful |
| Def. 3: Degeneracy (`L313-315`) | `Defs` | `SimpleGraph.degeneracy` (`PaperLib`), `degeneracy_eq_sup_coreness`, `kCoreVerts_nonempty_iff_le_degeneracy` | Faithful |
| Def. 4: TMCV (`L336-337`) | `Defs` | `deleteGraph`, `affectedVertices`, `tmcvObj`, `tmcvOpt`, `TMCVInstance`, `TMCVDecisionInstance`, `TMCV`, `TMCV_mem_NP`, `tmcv_nonvacuity_k4` | Faithful |
| Set Cover (`L413-415`) | `SetCoverW2Hard` | `Cslib.Complexity.SetCover` (`CslibFrontier`), `SetCover_npHard`, `SetCover_w2Hard` | Faithful |
| Theorem 1 (`L427-460`) | `ParameterizedHardness`, `SetCoverGadget` | `tmcv_w2Hard_of_degeneracy`, `tmcv_w2Hard` | Faithful |
| Corollary 2 (`L465-471`) | `ParameterizedHardness`, `ParaNP` | `tmcv_degeneracy_npHard`, `tmcv_degeneracy_three_npHard`, `tmcv_paraNPHard_degeneracy` | Faithful |
| Theorem 3 (`L495-515`) | `MaxDegreeHardness`, `MaxDegreeGadget`, `SubcubicVertexCover` | `tmcv_maxDegree_le_six_npHard`, `tmcv_paraNPHard_maxDegree` | Faithful |
| Observation 1 (`L520-523`) | `ParameterizedHardness` | `tmcv_decidableInExpTime_numCandidates`, `tmcv_mem_FPT_numCandidates` | Faithful |
| Theorem 4 (`L530-555`) | `Inapproximability`, `InapproxGadget` | Disproof for `l₁ > 1, l₂ > 1`: `tmcv_polyTime_approx_of_ge_one`, `gapTMCV_mem_PromiseP_of_gt_one`, `gapTMCV_not_npHard_of_gt_one`; sharp repair (`0 < l₁ + l₂ < 1`): `gapTMCV_npHard_of_add_lt_one`, `gapTMCV_nonvacuous` | Repaired (see below) |
| Theorem 5 (`L573-620`) | `DegeneracyOne`, `ForestDP` | `forestDP_eq_opt`, `computableInPolyTime_forestDP`, `tmcv_degeneracy_le_one_mem_P`, `tmcv_degeneracy_one_mem_P`, `tmcv_degeneracy_le_one_mem_PromiseP`, `tmcv_degeneracy_one_mem_PromiseP`, `tmcv_degeneracy_one_nonvacuous` | Faithful |
| Observation 2 (`L708-710`) | `Observations` | `observation_2_coreness_unchanged`, `observation_2_affected_le_coreness` | Faithful |
| Observation 3 (`L712-714`) | `Observations` | `observation_3_single_node_pruning` (`|B| = 1`); `observation_3_multi_node_counterexample` (`Fin 14`, `b = 7`) | Refined (see below) |

## Module Structure

- `Papers/arxiv_2012_10036.lean`: top-level umbrella re-exporting all 15 submodules.
- `Papers/arxiv_2012_10036/Defs.lean`: $k$-cores, coreness, degeneracy equivalences, TMCV objective
  and decision problem, executable polynomial-time evaluators, `TMCV_mem_NP`, and `K₄` non-vacuity.
- `Papers/arxiv_2012_10036/ParaNP.lean`: `ParaNP`, `ParaNPHard`, and the bounded-slice reduction
  criterion `paraNPHard_of_bounded_polyTimeHard`.
- `Papers/arxiv_2012_10036/Observations.lean`: Observations 2 and 3 (single-node pruning theorem
  and 14-vertex multi-node counterexample).
- `Papers/arxiv_2012_10036/CircuitNorm.lean`, `OrPi2SetCover.lean`, `SetCoverW2Hard.lean`:
  unconditional self-contained proof of `SetCover_npHard` and `SetCover_w2Hard` from weft-2
  weighted circuit satisfiability (`WCS`).
- `Papers/arxiv_2012_10036/SetCoverGadget.lean`, `ParameterizedHardness.lean`: Theorem 1,
  Corollary 2, and Observation 1.
- `Papers/arxiv_2012_10036/SubcubicVertexCover.lean`, `MaxDegreeGadget.lean`,
  `MaxDegreeHardness.lean`: self-contained NP-hardness of subcubic `VertexCover` (`Δ ≤ 3`) and
  Theorem 3 (`Δ ≤ 6` NP-hardness and para-NP-hardness in `Δ`).
- `Papers/arxiv_2012_10036/InapproxGadget.lean`, `Inapproximability.lean`: Theorem 4 (`gapTMCV`
  disproof for `l₁ > 1, l₂ > 1` via executable `1/n`-approximation and sharp NP-hardness repair
  for `0 < l₁ + l₂ < 1`).
- `Papers/arxiv_2012_10036/ForestDP.lean`, `DegeneracyOne.lean`: Theorem 5 (bottom-up leaf-peeling
  forest DP, exact optimality `forestDP_eq_opt`, polynomial-time computability, and `P`/`PromiseP`
  membership for `D(G) ≤ 1` and `D(G) = 1`).

## Formalization Notes

### 1. Theorem 4 (`main.tex:530-555`, `arXiv:2012.10036v1`)

The compiled statement of Theorem 4 asserts that TMCV is NP-hard to approximate within factor
$m^{-l_1} n^{-l_2}$ even when $D(G) \ge 3$ for any constants $l_1 > 1$ and $l_2 > 1$.

- **Why the literal exponent range `l₁ > 1, l₂ > 1` is easy in polynomial time**: For any TMCV
  instance with $n = |V(G)|$ vertices and optimal value $\mathrm{opt} > 0$, some vertex $v$ loses
  coreness under an optimal deletion set $B^*$, which requires removing at least one neighbor of
  $v$ in the $C(v, G)$-core. Selecting up to $b$ candidate neighbors of $v$ inside that core yields
  an explicit polynomial-time feasible deletion set `tmcvOneOverNApprox` whose objective is at
  least $1 \ge \mathrm{opt} / n$. Since $m^{-l_1} n^{-l_2} \le n^{-1}$ whenever $l_1 \ge 0$ and
  $l_2 \ge 1$ (strictly so when $l_1 > 0$ or $l_2 > 1$ on graphs with $D(G) \ge 3$, which have
  $n \ge 4$ and $m \ge 6$), this polynomial-time algorithm achieves a strictly better approximation
  ratio than $m^{-l_1} n^{-l_2}$ and decides `gapTMCV l₁ l₂` in polynomial time.
  - Formalized under standard Lean axioms in `Papers/arxiv_2012_10036/Inapproximability.lean`:
    `Papers.arxiv_2012_10036.tmcv_polyTime_approx_of_ge_one`,
    `Papers.arxiv_2012_10036.gapTMCV_mem_PromiseP_of_gt`,
    `Papers.arxiv_2012_10036.gapTMCV_mem_PromiseP_of_gt_one`,
    `Papers.arxiv_2012_10036.P_eq_NP_of_gapTMCV_npHard_of_gt_one`, and
    `Papers.arxiv_2012_10036.gapTMCV_not_npHard_of_gt_one` (with intended-domain non-vacuity
    witness `Papers.arxiv_2012_10036.gapTMCV_nonvacuous`).
- **Sharp repair (`0 ≤ l₁, 0 ≤ l₂, 0 < l₁ + l₂ < 1`)**: The paper's gadget idea (padding a
  degeneracy-3 prism-minus-edge component of polynomial size $|\mathcal{T}|$) works for every pair
  of nonnegative constants with $l_1 + l_2 < 1$, where the size of the padded graph grows
  polynomially in the input size while the yes/no gap exceeds $m^{l_1} n^{l_2}$.
  - Formalized under standard Lean axioms in `Papers/arxiv_2012_10036/Inapproximability.lean`:
    `Papers.arxiv_2012_10036.gapTMCV_npHard_of_add_lt_one` (the exact endpoint $l_1 = l_2 = 0$
    is covered by `Papers.arxiv_2012_10036.tmcv_degeneracy_three_npHard`).

### 2. Observation 3 (`main.tex:712-714`, `arXiv:2012.10036v1`)

Observation 3 states in the context of the Adaptive High Disruption (AHDR) greedy heuristic that a
candidate node $v$ can be pruned from $\Gamma$ whenever $C(u, G) > C(v, G)$ for all $u \in N(v)$.

- **Valid for single-vertex deletions ($|B| = 1$)**: Removing $v$ alone affects zero vertices, as
  used by one-step greedy evaluation in AHDR; proved unconditionally in
  `Papers.arxiv_2012_10036.observation_3_single_node_pruning`.
- **Counterexample for general budgets ($|B| \ge 2$)**: Deleting higher-coreness vertices first
  can drop the coreness of neighbors of $v$ down to $C(v, G)$, after which deleting $v$ breaks a
  remaining $2$-core cycle and strictly increases the number of affected vertices. We prove a
  concrete 14-vertex counterexample with budget $b = 7$ (strictly lowering `tmcvOpt` when $v$ is
  pruned from $\Gamma$) under standard Lean axioms in
  `Papers.arxiv_2012_10036.observation_3_multi_node_counterexample`.

### 3. Minor Proof & Notation Clarifications

- **Exact affected-vertex counts in Theorems 1 and 3 (`main.tex:453-459`, `507-513`)**: Because the
  deleted vertices $P_{i,1} \in B$ are excluded from $V \setminus B$ in Definition 4, each deleted
  4-clique contributes $3$ affected vertices rather than $4$, giving exact thresholds $3b + mn$ in
  Theorem 1 (together with the closing cycle edge $(Q_{j,m}, Q_{j,1})$ stated in the prose at
  `main.tex:435`) and $3b + 2n$ in Theorem 3. Both reductions are formalized with these exact
  counts in `SetCoverGadget.lean` and `MaxDegreeGadget.lean`.
- **Degeneracy notation in Theorem 5 (`main.tex:571-577`)**: The theorem line writes `$D(v, G) = 1$`
  where the surrounding sentence (`main.tex:571`) and proof (`main.tex:577`) specify graph
  degeneracy $D(G) = 1$. `DegeneracyOne.lean` proves polynomial-time solvability both for all
  forests (`D(G) ≤ 1`) and for exact degeneracy `D(G) = 1`, handling isolated vertices and
  arbitrary candidate subsets $\Gamma \subseteq V$ without restriction.
