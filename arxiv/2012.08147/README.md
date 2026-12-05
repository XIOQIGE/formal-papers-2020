# On Competition Indices and Periods of Multipartite Tournaments

Formalization in Lean 4 of Ji-Hwan Jung, Suh-Ryung Kim, and Hyesun Yoon, *On competition indices and periods of multipartite tournaments* (`arXiv:2012.08147v1`).

## Source & Attribution

- **Title**: *On competition indices and periods of multipartite tournaments*
- **Author(s)**: Ji-Hwan Jung, Suh-Ryung Kim, Hyesun Yoon
- **Copyright**: Copyright © 2020 Ji-Hwan Jung, Suh-Ryung Kim, Hyesun Yoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.08147 (`arXiv:2012.08147v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2012.08147v1` (`main.tex`), translating definitions, theorems, and proofs into Lean 4 (with formal repairs documented under `## Formalization Notes` below). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, and corollaries in Sections 1–5 of the compiled source (`main.tex`, lines 108–1212; ignoring `%`-commented draft blocks) are formalized unconditionally in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 5, two discrepancies in the quoted Theorem 5.1 (, citing Ahn 1999) are repaired in `TournamentStepGraphs.lean` and accompanied by concrete finite counterexamples on `Fin 4` and `Fin 5`; see `## Formalization Notes` below.

## Formalization Notes

All notes below refer to the compiled source of `arXiv:2012.08147v1` (`main.tex`, lines 108–1212).

### Section 5 — Theorem 5.1 (, lines 989–1014)

The paper quotes Theorem 5.1 from Ahn (1999) (`\cite{Ahn1999m}`) to classify $C^m(D)$ for a tournament $D$ of order $n$ with nondecreasing score sequence $(s_1, \dots, s_n)$ (0-indexed in Lean as `s_0 ≤ s_1 ≤ ... ≤ s_{n-1}`). Two statement discrepancies arise in parts (i) and (ii):

1. **Part (i) (`C^2(D)`, lines 993–1002) omits the case $s_1 = s_2 = s_3 = 1$ (0-indexed: `s_0 = s_1 = s_2 = 1`)**:
   - **Discrepancy**: Part (i) splits the regime $s_1 = s_2 = 1$ only into $s_3 \ge 2$ (yielding $K_n - P_3$ or $K_n - P_4$), leaving out $s_1 = s_2 = s_3 = 1$ (which occurs whenever $n \ge 4$ and three vertices of score $1$ form a directed $3$-cycle beaten by all remaining vertices). In that case, $C^2(D) = K_n - C_3$ (just as in parts (ii) and (iii)).
   - **Witness**: `Papers.arxiv_2012_08147.ahn_tournament_part_one_missing_case_witness` (`Papers/arxiv_2012_08147/TournamentStepGraphs.lean`) constructs a $4$-vertex tournament on `Fin 4` with score sequence `(1, 1, 1, 3)` and proves $C^2(D) = K_4 - C_3$.
   - **Repaired statement**: `Papers.arxiv_2012_08147.stepCompetitionGraph_two_of_isTournament` includes the explicit branch `3 ≤ n → s_0 = 1 ∧ s_1 = 1 ∧ s_2 = 1 → ∃ f : Fin 3 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.cycleGraph 3) f`.

2. **Part (ii) (`C^3(D)`, lines 1003–1008) overstates $C^3(D) = K_n - P_2$ for $s_1 = s_2 = 1, s_3 \ge 2$**:
   - **Discrepancy**: Part (ii) states that $C^3(D) = K_n - P_2$ whenever $s_1 = s_2 = 1$ and $s_3 \ge 2$ (0-indexed: `s_0 = s_1 = 1` and `2 ≤ s_2`). However, when $n \ge 5$ and either $s_3 \ge 3$ or $s_4 \ge 3$ (0-indexed: `3 ≤ s_2 ∨ 3 ≤ s_3`), the two score-$1$ vertices $a \to b$ and the unique out-neighbor $y$ of $b$ already share a $3$-step common prey, yielding $C^3(D) = K_n$ instead of $K_n - P_2$. (Note that $s_1 = s_2 = 1$ and $s_3 \ge 2$ excludes $n = 3$ by total arc count $\binom{3}{2} = 3 < 4$, and at $n = 4$ forces $(s_1, s_2, s_3, s_4) = (1, 1, 2, 2)$.)
   - **Witness**: `Papers.arxiv_2012_08147.ahn_tournament_part_two_counterexample` (`Papers/arxiv_2012_08147/TournamentStepGraphs.lean`) constructs a $5$-vertex tournament on `Fin 5` with score sequence `(1, 1, 2, 3, 3)` (`s_0 = s_1 = 1`, `s_2 = 2`) and proves $C^3(D) = K_5$ and `¬ ∃ f : Fin 2 ↪ Fin 5, stepCompetitionGraph D 3 = topMinusCopy (SimpleGraph.pathGraph 2) f`.
   - **Repaired statement**: `Papers.arxiv_2012_08147.stepCompetitionGraph_three_of_isTournament` splits the $s_1 = s_2 = 1, s_3 \ge 2$ regime sharply into $n \ge 4$ with $s_3 = s_4 = 2$ (yielding $K_n - P_2$) and $n \ge 5$ with $s_3 \ge 3 \lor s_4 \ge 3$ (yielding $K_n$).

## Module Structure

| Section / Topic | Module(s) | Main Contents |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2012_08147.lean` | Public re-export of all 10 submodules |
| Section 1: Competition graphs & row graphs | `CompetitionGraph.lean` | `IsPrey`, `IsPredator`, `IsStepPrey`, `stepDigraph`, `competitionGraph`, `stepCompetitionGraph`, `cliqueOn`, `rowGraph`, Boolean matrix equivalence, `cindex`, `cperiod`, sinkless monotonicity & `cperiod = 1` |
| Section 2: Acyclic multipartite tournaments | `AcyclicMultipartite.lean` | Sink-sequence acyclicity, walk-length spectra, `cperiod = 1` & `cindex ≤ ζ + 1`, sink-sequence partition iff characterization, `ζ ≥ k - 1`, `cindex ∈ {ζ, ζ + 1}` dichotomy for `k ≥ 3` |
| Section 3: Walk types & Goddard–Kubicki–Oellermann–Tian | `DirectedCycleTypes.lean` | Three-cycle existence from three-part cycles, `IsDirectedHole`, `IsFourHole`, `IsWalkTypeOne`, `IsWalkTypeTwo`, length ≥ `|V|` classification |
| Section 3: Modular walk pumping | `DirectedCyclePumping.lean` | Type 1 pumping (`+ 3m`), Type 2 pumping (`+ 2m`), $F(2, 3) = 1$, mixed and uniform walk-length pumping |
| Section 3: Multipartite tournaments with sinks & cycles | `DirectedCycles.lean` | Non-emptiness of $C^m(D)$, Type 1 / Type 2 vertex dichotomy, `cperiod ≤ 3` (and `cperiod ≤ 2` for `k = 2`), tightness witnesses (`cperiod = 3, 2, 1`) |
| Section 4: Cycle existence & pancyclicity | `MultipartiteCyclePancyclicity.lean` | Complete Lean proofs of Bondy's cycle theorem (1976) and Volkmann's vertex-pancyclicity theorem (2007) for longest cycle length $k$ |
| Section 4: Primitive digraphs | `PrimitiveMultipartite.lean` | `IsPrimitiveDigraph`, `primExponent`, `C^m(D) = ⊤` for $m \ge \exp(D)$, `cindex ≤ exp(D)`, `cperiod = 1`, $F(3,\ldots,k)$, exponent & `cindex` bounds |
| Section 5: Tournament basics & sinks | `Tournaments.lean` | `IsScoreSequence`, `scoreSequence`, `k = n` equivalence with tournaments, `topMinusCopy`, unique tournament sink, acyclic iff `ζ = n - 1`, full $C^m(D)$, `cperiod = 1`, and `cindex = ζ` for tournaments with sinks |
| Section 5: Edge-deletion & low-step helpers | `TournamentStepHelpers.lean` | `topMinusCopy` characterizations for paths and $C_3$, low-step (`m = 2, 3`) tournament adjacency and $K_n - C_3$ / $K_n - P_2$ structural lemmas |
| Section 5: Theorem 5.1 classification & witnesses | `TournamentStepGraphs.lean` | Complete repaired classification of $C^2(D)$, $C^3(D)$, and $C^m(D)$ ($m \ge 4$) for tournaments, plus `Fin 4` and `Fin 5` witnesses |
