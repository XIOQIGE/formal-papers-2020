# Domination Broadcast on Cycle, Sunlet, and Extended Sunlet Graphs (`arXiv:2011.14993v1`)

Lean 4 formalization of Sivakorn Sanguanmoo, *"Domination broadcast: A case study on a combination of cycle graph and sunlet graph"* (`arXiv:2011.14993v1`, 2020), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of Sivakorn Sanguanmoo, *"Domination broadcast: A case study on a combination of cycle graph and sunlet graph"*, `arXiv:2011.14993v1` (2020).

### 1. Section 4, Corollary 3 (`main.tex`, lines 196–199) — Single-vertex boundary case

- **Source statement** (`arXiv:2011.14993v1`, `main.tex`, line 196): *"For every graph $G$, $\gamma_b(G) \le \mathrm{rad}(G)$."*
- **Note**: Under Definitions 5–6 (`main.tex`, lines 107–117), an active broadcast vertex must carry a positive integer signal strength $m \ge 1$, while a vertex with $f(u) = 0$ is not a broadcast vertex and transmits no signal (matching Corollary 4 and Definition 10 on `main.tex` lines 201–207, where $\gamma_b(P_1) = 1$). On the connected single-vertex path graph $P_1$ (`SimpleGraph.pathGraph 1`), the sole vertex has eccentricity $0$ and thus $\mathrm{rad}(P_1) = 0$, whereas $\gamma_b(P_1) = 1 > 0 = \mathrm{rad}(P_1)$. In the broadcast domination literature (Dunbar et al., *Discrete Appl. Math.* 154 (2006), 59–75), the inequality $\gamma_b(G) \le \mathrm{rad}(G)$ assumes $|V(G)| \ge 2$.
- **Lean counterexample**: `Papers.arxiv_2011_14993.not_broadcastNumber_le_natRadius_pathGraph_one` (and `Papers.arxiv_2011_14993.not_broadcastNumber_le_natRadius_of_unique`) in `Papers/arxiv_2011_14993/Broadcast.lean`.
- **Amended statements**: `Papers.arxiv_2011_14993.coe_broadcastNumber_le_radius` and `Papers.arxiv_2011_14993.broadcastNumber_le_natRadius` prove $\gamma_b(G) \le \mathrm{rad}(G)$ for every finite graph with at least two vertices (`[Nontrivial V]`), and `Papers.arxiv_2011_14993.broadcastNumber_le_max_one_natRadius` proves the unrestricted bound $\gamma_b(G) \le \max(1, \mathrm{rad}(G))$ for every connected finite graph.

### 2. Section 4, Definition 10, fifth bullet (`main.tex`, lines 212–216) — Station index in $P_{3k+2}$

- **Source statement** (`arXiv:2011.14993v1`, `main.tex`, line 212): *"if $n = 3k + 2$ where $k$ is a natural number, then let $P_2$ be a broadcast vertex with a strength $2$, and let $P_7, P_{10}, \dots, P_{3k+1}$ be broadcast vertices with a strength $1$."* Line 216 states that the resulting pattern is a $\gamma_b$-dominating broadcast function of $P_n$.
- **Note**: For every positive integer $k \ge 1$ ($n = 5, 8, 11, \dots$), placing the strength-$2$ station at the second vertex $P_2$ covers $\{P_1, P_2, P_3, P_4\}$, while the strength-$1$ stations $P_7, P_{10}, \dots, P_{3k+1}$ cover $\{P_6, \dots, P_{3k+2}\}$, leaving the fifth vertex $P_5$ at distance $|5 - 2| = 3 > 2$ from $P_2$ and distance at least $7 - 5 = 2 > 1$ from $P_7, P_{10}, \dots, P_{3k+1}$. Thus $P_5$ receives no signal under the literal $P_2$ placement.
- **Lean counterexample**: `Papers.arxiv_2011_14993.not_receivesSignal_rawBullet5PathBroadcast_four` and `Papers.arxiv_2011_14993.not_isDominatingBroadcast_rawBullet5PathBroadcast` in `Papers/arxiv_2011_14993/PathCycle.lean` (verified on `SimpleGraph.pathGraph (3 * k + 2)` for every $k \ge 1$).
- **Amended definition and theorem**: Placing the strength-$2$ station at the third vertex $P_3$ instead of $P_2$ covers $\{P_1, P_2, P_3, P_4, P_5\}$ while $\{P_7, P_{10}, \dots, P_{3k+1}\}$ cover $\{P_6, \dots, P_{3k+2}\}$, giving an optimal dominating broadcast of cost $k + 1 = \lceil n / 3 \rceil$ that also satisfies the two-sided phantom-vertex reach bound (`Papers.arxiv_2011_14993.standardPathBroadcast`, `Papers.arxiv_2011_14993.IsStandardPathPattern`, `Papers.arxiv_2011_14993.isOptimalBroadcast_of_isStandardPathPattern`, and `Papers.arxiv_2011_14993.neg_one_le_and_le_of_receivesSignal_extendPathBroadcastToInt` in `Papers/arxiv_2011_14993/PathCycle.lean`).

## Source & Attribution

- **Title**: *Domination broadcast: A case study on a combination of cycle graph and sunlet graph*
- **Author(s)**: Sivakorn Sanguanmoo
- **Copyright**: Copyright © 2020 Sivakorn Sanguanmoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.14993 (`arXiv:2011.14993v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, claims, corollaries, main theorems, concrete figure benchmarks, and cited external prerequisites in `arXiv:2011.14993v1` (Sections 1–6) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2011_14993` on Mathlib's `SimpleGraph` infrastructure (`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.hasse`, `SimpleGraph.edist`, `SimpleGraph.dist`, `SimpleGraph.eccent`, `SimpleGraph.radius`, `SimpleGraph.diam`, and `SimpleGraph.center`), with zero external axioms beyond Lean's standard kernel axioms:

- **Dominating and efficient broadcasts on general graphs**: signal reception guarded by extended graph distance `SimpleGraph.edist`, dominating broadcasts, total strength cost, broadcast domination number $\gamma_b(G)$, optimal ($\gamma_b$-dominating) broadcasts, efficient broadcasts, Erwin's theorem that every finite simple graph admits an optimal efficient broadcast, the radius bound $\gamma_b(G) \le \mathrm{rad}(G)$ for nontrivial graphs (and $\gamma_b(G) \le \max(1, \mathrm{rad}(G))$ in general), and antitonicity under edge addition.
- **Path and cycle graphs**: exact closed-ball cardinalities, Dunbar et al.'s path formula $\gamma_b(P_n) = \lceil n / 3 \rceil$, standard path broadcast patterns and their two-sided phantom-vertex reach bound in the infinite path $\mathrm{hasse}(\mathbb{Z})$, and Theorem 1 ($\gamma_b(C_n) = \lceil n / 3 \rceil$ for $n \ge 3$).
- **Sunlet, extended sunlet, and generalized sunlet graphs**: canonical graph carriers $S_n$ (`sunletGraph`), $S_m^n$ (`extSunletGraph`), and generalized sunlet graphs with variable branch lengths (`genSunletGraph`), exact pairwise distances, Corollary 2 ($\mathrm{rad}(S_m^n) = \lfloor m / 2 \rfloor + n$ for $m \ge 3$), complete classification of efficient broadcasts on $S_n$ and Theorem 2 ($\gamma_b(S_n) = \lceil (n + 1) / 2 \rceil$ for $n \ge 3$), Theorem 3 ($\gamma_b(S_3^m) = m + 1$ for all $m \in \mathbb{N}$), and Theorem 4 ($\gamma_b(S_m^n) = n + \lfloor m / 2 \rfloor = \mathrm{rad}(S_m^n)$ for all $m \ge 3$ and $n \ge 1$) via Claims 2–6 and the branch-shifting transformation $\Phi$.

Two minor boundary/indexing discrepancies in Section 4 (Corollary 3 on single-vertex graphs and the fifth bullet of Definition 10 on $P_{3k+2}$) are documented with counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (Terms 1–4, Figure 1); Section 3.2 (Definitions 5–9, Figures 6–8); Section 4 (Corollaries 1, 3, 5) | `Papers/arxiv_2011_14993/Broadcast.lean` | `natEccent`, `natRadius`, `fig1Graph`, `ReceivesSignal`, `IsDominatingBroadcast`, `broadcastCost`, `broadcastNumber`, `IsOptimalBroadcast`, `IsEfficientBroadcast`, `fig7Graph`, `exists_isEfficientBroadcast_isOptimalBroadcast`, `coe_broadcastNumber_le_radius`, `broadcastNumber_le_natRadius`, `broadcastNumber_le_max_one_natRadius`, `broadcastNumber_sup_fromEdgeSet_singleton_le` |
| Section 3.1 (Definitions 1–4, Figures 2–5); Section 4 (Corollary 2, Figures 10–11); Section 6 (Discussion, Figure 31) | `Papers/arxiv_2011_14993/SunletMetric.lean` | `pathDist`, `cycleDist`, `sunletGraph`, `extSunletGraph`, `IsBaseVertex`, `IsPendantVertex`, `IsLeafVertex`, `branchSet`, `sunletGraphIsoExtSunletOne`, `cycleGraphIsoExtSunletZero`, `extSunletDist`, `radius_extSunletGraph`, `center_extSunletGraph`, `radius_sunletGraph`, `genSunletGraph` |
| Section 4 (Figure 9, Corollary 4, Definition 10, Figure 12); Section 5 (Theorem 1, Figures 13–17) | `Papers/arxiv_2011_14993/PathCycle.lean` | `standardPathBroadcast`, `IsStandardPathPattern`, `broadcastNumber_pathGraph`, `extendPathBroadcastToInt`, `neg_one_le_and_le_of_receivesSignal_extendPathBroadcastToInt`, `ceil_div_three_le_sum_of_subpath_domination`, `cycleOptimalBroadcast`, `broadcastNumber_cycleGraph`, `fig9Broadcast` |
| Section 4 (Corollary 2 `ℕ` bridges); Section 5 (Theorem 2, Claim 1, Figures 18–20; Theorem 3, Figures 21–22) | `Papers/arxiv_2011_14993/SunletBroadcast.lean` | `natRadius_extSunletGraph`, `natRadius_sunletGraph`, `isEfficientBroadcast_sunletGraph_classification`, `existsUnique_pos_of_isOptimalBroadcast_isEfficientBroadcast_sunletGraph`, `broadcastNumber_sunletGraph`, `broadcastNumber_extSunletGraph_three` |
| Section 5 (Theorem 4, Claims 2–6, algorithm $\Phi$, invariance $V$, Figures 23–30) | `Papers/arxiv_2011_14993/ExtendedSunlet.lean` | `IsBaseUniqueOptimal`, `IsBaseStationOptimal`, `IsValidPhiState`, `contractExtSunletBranch`, `not_exists_nonBase_eq_baseDist_of_two_lt`, `phiShiftBranch`, `exists_isValidPhiState_and_isBaseStationOptimal`, `apply_inl_lt_of_two_le_card_baseStations`, `sunletBranchAux_pair_le`, `sunletExtremalG_le_add_two`, `broadcastNumber_extSunletGraph`, `isOptimalBroadcast_extSunletGraph_single_inl` |
| Umbrella re-export | `Papers/arxiv_2011_14993.lean` | Public re-export of all modules above |
