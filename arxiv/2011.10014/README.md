# Approximate Bipartite Vertex Cover in the CONGEST Model (`arXiv:2011.10014`)

Complete, `sorry`-free Lean 4 formalization of all 12 compiled theorems and lemmas of Salwa Faour
and Fabian Kuhn, *Approximate Bipartite Vertex Cover in the CONGEST Model* (`arXiv:2011.10014`),
proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Approximate Bipartite Vertex Cover in the CONGEST Model*
- **Author(s)**: Salwa Faour, Fabian Kuhn
- **Copyright**: Copyright © 2020 Salwa Faour, Fabian Kuhn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10014 (`arXiv:2011.10014`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization models synchronous deterministic (`CongestProtocol B I S O`) and randomized
(`RandCongestProtocol B I S R O`) distributed protocols with `B`-bit edge messages on port-numbered
simple graphs (`Cslib.Distributed.LocalGraph.PortProtocol` and `ProbComp`), with explicit
`O(log n)`-bit node identifiers (`ValidIDs c_id uid`, meaning injective IDs bounded by
`(n + 2) ^ c_id`) and bandwidth `B ≤ (c_id + 4) · ⌈log₂(n + 2)⌉`. Every external subroutine cited
by the paper — exact and approximate bipartite matching, deterministic and randomized maximal
matching, Linial/Cole–Vishkin symmetry breaking and degree-2 fractional matching rounding,
Miller–Peng–Xu (MPX) exponentially shifted clustering, and weighted Rozhoň–Ghaffari cluster
growing — is proved from first principles under standard Lean axioms.

### Upstream Reuse

- **`Mathlib`**: `SimpleGraph` (`IsBipartite`, `Connected`, `diam`, `edist`, `IsMatching`,
  `IsVertexCover`, `vertexCoverNum`, `matchingNum`, `Walk`), `Nat.clog`, harmonic bounds, real
  logarithm and exponential inequalities.
- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.KonigEgervary` (Kőnig–Egerváry duality
  `IsBipartite.exists_isMatching_isVertexCover_card_eq` and `matchingNum_eq_vertexCoverNum`).
- **`Cslib` & `CslibFrontier`**: `Cslib.Distributed.LocalGraph.PortProtocol`, `PortNumbering`,
  Cole–Vishkin coloring (`CslibFrontier.Computability.Distributed.LocalGraph.Coloring`), Berge's
  augmenting-path characterization and symmetric difference
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.{Berge,SymmDiff}`), iterated logarithm
  (`CslibFrontier.Foundations.Data.Nat.LogStar`), and discrete probabilistic computations
  (`Cslib.Probability.PMF`, `CslibFrontier.Languages.Probabilistic.{Basic,SampleEach}`,
  `CslibFrontier.Probability.PMF.{Bind,Event,Expect,Map,Markov}`,
  `CslibFrontier.Probability.Product`).

## Claim-by-Claim Correspondence

All 12 compiled theorem and lemma environments in `main.tex` are
formalized in `namespace Papers.arxiv_2011_10014` and jointly witnessed on concrete
non-degenerate bipartite graphs (`C_4`, `P_4`, `P_6`) in `Witnesses.lean`.

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 1.1 `thm:exact` (`main.tex:301`) | `Papers.arxiv_2011_10014.thm_exact` (`ExactMVC.lean`) | Source: bipartite `n`-node graph `G` in `CONGEST`. Lean: `n c_id : ℕ`, any finite `n`-node bipartite `G`, port numbering `N`, `ValidIDs c_id uid`. | Source: deterministic `O(OPT · log OPT)`-round `CONGEST` exact MVC. Lean: `B ≤ (c_id + 4) · clog₂(n + 2)` protocol terminating by `T ≤ 288 · (OPT · clog₂(OPT + 2) + 1)` with valid cover of exact cardinality `optMVC G` for all `r ≥ T`. | `CongestProtocol`, `PortNumbering`, `ValidIDs`, `SimpleGraph.IsBipartite`, `SimpleGraph.IsVertexCover`, `optMVC` (via `KonigEgervary`). | Exact Kőnig BFS + Ahmadi–Kuhn–Oshman `CONGEST` maximum matching proved from scratch; witnessed on `C_4` (`optMVC = 2`) in `witness_thm_exact`. | `FAITHFUL` |
| Theorem 1.2 `thm:randomized` (`main.tex:313`) | `Papers.arxiv_2011_10014.thm_randomized` (`RandomizedMVC.lean`) | Source: `ε ∈ (0, 1]`, bipartite `n`-node graph `G`. Lean: `n c_id : ℕ`, `0 < ε`, `ε ≤ 1`, any finite `n`-node bipartite `G`, `N`, `ValidIDs c_id uid`. | Source: randomized `CONGEST` algorithm computing a vertex cover of expected size `≤ (1 + ε) · OPT` in `O(log n / ε³)` rounds w.h.p. Lean: worst-case `T ≤ 2500000 · clog₂(n + 2) / ε³` rounds, valid cover on every execution in support, and expected cover size `≤ (1 + ε) · optMVC G`. | `RandCongestProtocol`, `ProbComp.eval`, `SimpleGraph.IsVertexCover`, `optMVC`. | Strict worst-case round bound (stronger than w.h.p. runtime) + unconditional cover validity; witnessed on `C_4` in `witness_thm_randomized`. | `GENERALIZES` |
| Theorem 1.3 `thm:deterministic` (`main.tex:319`) | `Papers.arxiv_2011_10014.thm_deterministic` (`DeterministicMVC.lean`) | Source: `ε ∈ (0, 1]`, bipartite `n`-node graph `G`. Lean: `n c_id : ℕ`, `0 < ε`, `ε ≤ 1`, any finite `n`-node bipartite `G`, `N`, `ValidIDs c_id uid`. | Source: deterministic `poly(log n / ε)`-round `CONGEST` `(1 + ε)`-approximate MVC. Lean: `B ≤ (c_id + 4) · clog₂(n + 2)`, `T ≤ 33000000 · (c_id + 4)^5 · clog₂(n + 2)^7 / ε³`, `IsApproxMVC G (1 + ε) C`. | `CongestProtocol`, `ValidIDs`, `IsApproxMVC`, `detMVCMainProtocol`. | Full 3-stage composition of deterministic maximal matching, Lemma 4.3, and Lemma 4.1; witnessed on `C_4` in `witness_thm_deterministic`. | `FAITHFUL` |
| Lemma 3.1 `lemma:diameter1` (`main.tex:413`) | `Papers.arxiv_2011_10014.lemma_diameter1` (`DiameterApprox.lean`) | Source: bipartite `G` of diameter `D`, subgraph `G'`, `k ≥ 1`, matching `M` of `G'` with no augmenting path of length `≤ 2k - 1`. Lean: exact match (`1 ≤ k`, `G.Connected`, `G.diam ≤ D`, `G.IsBipartite`, `M.IsMatching`, `HasNoShortAugmentingPath M (2k - 1)`). | Source: deterministic `O(D + k)`-round `CONGEST` `(1 + 1/k)`-approximate MVC of `G'`. Lean: `T ≤ 3 · (D + k)`, `IsApproxMVC G'.spanningCoe (1 + 1 / k) C` and `C ⊆ G'.verts`. | `LocalMatchingInput`, `HasNoShortAugmentingPath`, `IsApproxMVC`. | Exact `k`-layer alternating BFS and best-layer selection; witnessed on `C_4` (`D = 2, k = 1`) in `witness_lemma_diameter1`. | `FAITHFUL` |
| Theorem 3.1 `approxMVC:rand` (`main.tex:519`) | `Papers.arxiv_2011_10014.approxMVC_rand` (`ApproxMVCRand.lean`) | Source: bipartite `G` of diameter `D`, subgraph `G'`, `ε ∈ (0, 1]`. Lean: exact match plus explicit `c_id` and high-probability exponent `c : ℕ`. | Source: randomized `O(D + log n / ε³)`-round `CONGEST` `(1 + ε)`-approximate MVC of `G'` w.h.p. Lean: `T ≤ 5·D + 9000·(c + 6)·clog₂(n + 2) / ε³`, valid cover in `G'.verts` on every outcome, failure probability `≤ (n + 2)⁻ᶜ`. | `RandCongestProtocol`, `LocalSubgraphInput`, `IsApproxMVC`, `PMF.toOuterMeasure`. | Self-contained randomized push-relabel matching + Lemma 3.1; witnessed on `P_4 ⊆ C_4` in `witness_approxMVC_rand`. | `FAITHFUL` |
| Lemma 3.2 `lemma:pathcounting` (`main.tex:572`) | `Papers.arxiv_2011_10014.lemma_pathcounting` (`PathCounting.lean`) | Source: bipartite `H` of max degree `≤ Δ`, matching `M`, no augmenting path shorter than odd `d`. Lean: exact match (`d % 2 = 1`, `side`, `hbip`, `hΔ`, `IsValidPortMatching`, `HasNoShorterAugPath H side M d`). | Source: deterministic `O(d²)`-round `CONGEST` algorithm counting shortest length-`d` augmenting paths through each vertex. Lean: `2d² + d` rounds, `⌈log₂(Δ + 2)⌉`-bit messages, exact output `augPathCount H side M d u`. | `PathCountInput`, `IsValidPortMatching`, `HasNoShorterAugPath`, `augPathCount`. | Exact forward/backward dynamic-programming counts in `CONGEST`; witnessed on `P_4 ⊆ C_4` (`d = 3`) in `witness_path_lemmas`. | `FAITHFUL` |
| Lemma 3.3 `lemma:onephase` (`main.tex:607`) | `Papers.arxiv_2011_10014.lemma_onephase` (`PathCovering.lean`) | Source: bipartite `H` of max degree `≤ Δ`, `(1 - δ)`-approx matching `M`, no augmenting path shorter than odd `d`. Lean: exact match (`IsApproxMatching H.spanningCoe (1 - δ) M`, `HasNoShorterAugPath H side M d`). | Source: deterministic `O(d⁴ log Δ)`-round `CONGEST` algorithm computing matching-closed `S_H` with `S_H.card ≤ 2(d + 3)(1 + d ln Δ) δ · OPT` removing all length-`≤ d` augmenting paths. Lean: exact match with explicit round bound `≤ (d·clog₂(Δ+1)+1)·((d+3)/2)·(2d²+d+2)`. | `IsMatchingClosed`, `deleteVertsSubgraph`, `deleteVertsMatching`, `HasNoShorterAugPath`. | Harmonic greedy path-covering analysis proved via Mathlib harmonic bounds; witnessed on `P_4 ⊆ C_4` in `witness_path_lemmas`. | `FAITHFUL` |
| Lemma 3.4 `lemma:S1bound` (`main.tex:700`) | `Papers.arxiv_2011_10014.lemma_S1bound` (`PathCovering.lean`) | Source: bipartite `H` of max degree `≤ Δ`, `(1 - δ)`-approx matching `M`, `k ≥ 1`. Lean: exact match (`1 ≤ k`, `IsApproxMatching H.spanningCoe (1 - δ) M`). | Source: deterministic `O(k⁵ log Δ)`-round `CONGEST` algorithm computing matching-closed `S_1` of size `≤ 4k(k + 1)(1 + 2k ln Δ) δ · OPT` with no augmenting path of length `≤ 2k - 1` remaining. Lean: exact match with explicit round bound. | `IsMatchingClosed`, `HasNoShortAugmentingPath`, `multiStageProtocol`. | Multi-stage composition of Lemma 3.3 over `d = 1, 3, ..., 2k - 1`; witnessed on `P_4 ⊆ C_4` in `witness_path_lemmas`. | `FAITHFUL` |
| Theorem 3.2 `approxMVC:det` (`main.tex:717`) | `Papers.arxiv_2011_10014.approxMVC_det` (`MaximalMatchingDet.lean`) | Source: bipartite `G` of diameter `D`, subgraph `G'`, `ε ∈ (0, 1]`. Lean: exact match (`G.Connected`, `G.diam ≤ D`, `G.IsBipartite`, `0 < ε`, `ε ≤ 1`). | Source: deterministic `O(D + log⁴ n / ε⁸)`-round `CONGEST` `(1 + ε)`-approximate MVC of `G'`. Lean: `T ≤ 5·D + 1000000·(c_id + 4)·clog₂(n + 2)⁴ / ε³`, `IsApproxMVC G'.spanningCoe (1 + ε) C` and `C ⊆ G'.verts`. | `CongestProtocol`, `LocalSubgraphInput`, `IsApproxMVC`, `detMaximalMatchingProtocol`. | Improves `1/ε⁸` to `1/ε³` via deterministic push-relabel + `O((c_id + 4) log⁴ n)` maximal matching (Cole–Vishkin + degree-2 rounding); witnessed on `P_4 ⊆ C_4` in `witness_approxMVC_det`. | `GENERALIZES` |
| Lemma 4.1 `approxMVC:givenclustering` (`main.tex:776`) | `Papers.arxiv_2011_10014.approxMVC_givenclustering_det` (`ClusteringGivenDet.lean`), `approxMVC_givenclustering_rand` (`ClusteringGiven.lean`) | Source: bipartite `G`, maximal matching `M`, `(1 - η)`-dense `3`-hop separated `(c, d)`-routable clustering w.r.t. `M` (`c, d > 0`, `η, ψ ∈ (0, 1]`). Lean: exact match (`IsMaximalMatching`, `RoutableClustering G c d`, `IsLambdaDense`, `IsHopSeparated G 3`, `RealizesRoutableClustering`). | Source: `(1 + 2η + ψ)`-approx MVC deterministically in `O(c · (d + poly(log n / ψ)))` rounds and randomized in `O(c · (d + log n / ψ³))` rounds w.h.p. Lean: exact match with explicit TDM congestion simulation (`simClusterDet` / `simClusterRand`). | `GivenClusteringInput`, `matchingEdgeWeight`, `RoutableClustering`, `RealizesRoutableClustering`, `IsApproxMVC`. | Both deterministic and randomized halves formalized with exact `(c + 1)`-slot TDM simulation; witnessed on `P_6` with 2-cluster clustering in `witness_approxMVC_givenclustering`. | `FAITHFUL` |
| Lemma 4.2 `clustering:rand` (`main.tex:872`) | `Papers.arxiv_2011_10014.clustering_rand` (`ClusteringRand.lean`) | Source: weighted bipartite `G` with nonnegative edge weights `w`, `λ ∈ (0, 1]`. Lean: any finite `n`-node graph (`n > 0`, bipartiteness not required), `w ≥ 0`, `0 < lam ≤ 1`. | Source: randomized `O(log n / λ)`-round `CONGEST` `3`-hop separated `(1, O(log n / λ))`-routable clustering (w.h.p.) that is `(1 - λ)`-dense in expectation. Lean: `T ≤ 124·clog₂(n + 2) / lam`, probability-1 `(1, d)`-routability (`d ≤ 120·clog₂(n + 2) / lam`), and expected clustered weight `≥ (1 - lam)·W`. | `RandCongestProtocol`, `RoutableClustering`, `IsHopSeparated`, `totalEdgeWeight`, `clusteredEdgeWeight`. | Generalizes beyond bipartite graphs with probability-1 routability via truncated-geometric MPX; witnessed on `P_6` in `witness_clustering_lemmas`. | `GENERALIZES` |
| Lemma 4.3 `clustering:det` (`main.tex:972`) | `Papers.arxiv_2011_10014.clustering_det` (`ClusteringDetProto.lean`) | Source: weighted bipartite `G` with `w(e) ∈ {0, 1}`, `λ ∈ (0, 1]`. Lean: any finite `n`-node graph (`n > 0`, bipartiteness not required), `w(e) ∈ {0, 1}`, `0 < lam ≤ 1`. | Source: deterministic `poly(log n / λ)`-round `CONGEST` `(1 - λ)`-dense, `3`-hop separated, `(O(log n), O(log³ n / λ))`-routable clustering. Lean: `c ≤ 2(c_id + 1)clog₂(n + 2)`, `d ≤ 20(c_id + 1)²clog₂(n + 2)³ / lam`, `T ≤ 1270(c_id + 1)⁵clog₂(n + 2)⁷ / lam²`. | `WeightedClusterInput`, `mkWeightedClusterInput`, `RoutableClustering`, `IsLambdaDense`, `IsHopSeparated`, `RealizesRoutableClustering`. | Full weighted Rozhoň–Ghaffari 1-color-class cluster growing with parallel TDM convergecast/broadcast; generalizes beyond bipartite graphs; witnessed on `P_6` in `witness_clustering_lemmas`. | `GENERALIZES` |

## Module Structure

- **Model & Primitives**: `Model.lean`, `Primitives.lean`, `MatchingHelpers.lean`, `CongestChunk.lean`.
- **Exact Bipartite MVC (Theorem 1.1)**: `BfsAugmentDefs.lean`, `BfsAugment.lean`, `KonigBfs.lean`, `ExactMVCDefs.lean`, `ExactMVC.lean`.
- **Diameter-Dependent Approximate MVC (Lemma 3.1, Theorem 3.1)**: `DiameterApprox.lean`, `PushRelabelCore.lean`, `PushRelabel.lean`, `PushRelabelRand.lean`, `MaximalMatchingRand.lean`, `ApproxMVCRand.lean`.
- **Augmenting-Path Counting & Covering (Lemmas 3.2–3.4)**: `PathCountingCore.lean`, `PathCounting.lean`, `PathCoveringDefs.lean`, `PathCoveringCore.lean`, `PathCovering.lean`.
- **Deterministic Maximal Matching & Diameter-Dependent MVC (Theorem 3.2)**: `Deg2RulingCore.lean`, `Deg2Ruling.lean`, `Deg2SegmentCutCore.lean`, `Deg2SegmentCut.lean`, `Deg2RoundingCore.lean`, `Deg2Rounding.lean`, `MaximalMatchingDetCore.lean`, `MaximalMatchingDetLevel.lean`, `MaximalMatchingDet.lean`.
- **Clustering Reduction & Low-Diameter Clusterings (Lemmas 4.1–4.3)**: `ClusteringGivenCore.lean`, `ClusteringGivenDet.lean`, `ClusteringGiven.lean`, `ClusteringRandGeom.lean`, `ClusteringRandCore.lean`, `ClusteringRand.lean`, `ClusteringDetDefs.lean`, `ClusteringDetCore.lean`, `ClusteringDetStep.lean`, `ClusteringDetProto.lean`.
- **Main Polylogarithmic Algorithms (Theorems 1.2 & 1.3)**: `RandomizedMVC.lean`, `DeterministicMVC.lean`.
- **Joint Non-Vacuity Witnesses & Entry Point**: `Witnesses.lean`, `Papers/arxiv_2011_10014.lean`.
