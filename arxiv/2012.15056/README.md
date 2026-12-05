# Improved Approximation Algorithms for Weighted Edge Coloring of Graphs (`arXiv:2012.15056`)

Lean 4 formalization of Debarsho Sannyasi, *"Improved Approximation Algorithms for Weighted Edge
Coloring of Graphs"* (`arXiv:2012.15056v1`). Every compiled definition, algorithm, lemma, corollary,
tightness construction, and theorem in the source paper (`main.tex`) is formalized
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s,
including compiling counterexamples and sharp repairs for three statement refinements detailed in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Improved Approximation Algorithms for Weighted Edge Coloring of Graphs*
- **Author(s)**: Debarsho Sannyasi
- **Copyright**: © Debarsho Sannyasi
- **Source**: https://arxiv.org/abs/2012.15056 (`arXiv:2012.15056v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

This formalization builds directly on canonical upstream carriers and results rather than
duplicating them:

- **`PaperLib`**: `Combinatorics.Multigraph` (`PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic`)
  for undirected multigraphs, incidence, looplessness, and underlying simple graphs.
- **`TauCeti`**: block-cut forest theory (`TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest`)
  for leaf-block peeling in the offline simple-graph cycle-bounded coloring proofs (`CycleBounds.lean`).
- **`Cslib`**: `Cslib.Algorithms.Lean.BinPacking.IsPacking` and
  `Cslib.Algorithms.Lean.BinPacking.length_nextFit_lt` bridged in `Defs.lean`
  (`isRealPacking_of_cslibIsPacking`) and recalled in `BinPacking.lean` (`lemma_nextFit_cslib_int`).
- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`,
  `SimpleGraph.Walk.IsCycle`, `SimpleGraph.ConnectedComponent`, `Filter.Tendsto`, and real/finite
  summation infrastructure.

## Module Structure

All declarations live in `namespace Papers.arxiv_2012_15056` and are exported via
`Papers/arxiv_2012_15056.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Unit edge weights, `CanPackInBins`, `IsRealPacking`, `minBins`, `UndirectedMultigraph`, `IsProperWeightedColoring`, `HasVertexBinBound`, `HasMaxSimpleDegree`, `ColorStatus`, `HasEdgeDisjointCycles`, `HasMaxCyclesPerEdge`. |
| `BinPacking.lean` | Real-valued NEXT-FIT and HARMONIC₁₂ bin packing: Lemma 1, Lemma 2 (closed bound, `+ 12` total bound, and counterexample to unshifted `1.693m`), Lemma 3, and Corollary 1. |
| `OnlineColoring.lean` | Algorithms 1 and 2, Lemma 4, Theorem 1 (NEXT-FIT `4m + 2t` and HARMONIC₁₂ `1.693 · 2m + 24t`), and Corollary 2 (asymptotic competitive ratio `< 3.39` when `t = o(m)`). |
| `TightnessConstruction.lean`, `Tightness.lean` | Section 3.3 tightness family: NEXT-FIT lower bound converging to `4`, HARMONIC₁₂ lower bound converging to `71/21 ≈ 3.38095`, and sharp upper limit `782/231 < 3.386`. |
| `CycleBounds.lean`, `OfflineSimpleForest.lean`, `OfflineSimple.lean` | Block-cut peeling and offline simple-graph coloring: forests (`m` colors), general `y`-cycle bound (`m + y` colors), and Theorem 2 for edge-disjoint cycles (`m + 1` colors). |
| `OfflineMultigraphTreeCore.lean`, `OfflineMultigraphTree.lean` | Algorithms 3 and 4 (FIFO BFS on multi-graph trees and forests): Theorem 3 NEXT-FIT (`2m` colors), HARMONIC₁₂ sharp repair (`⌊(391/231)m⌋ + 23` and `1.693m + 23`), and large-`m` recovery (`1.693m + 12` for `m ≥ 30615`). |
| `OfflineMultigraphTreeCounterexample.lean` | Explicit 4-vertex, 104-edge multi-graph tree counterexample (`m = 12`) showing Algorithm 4 uses `34 > 1.693 · 12 + 12 = 32.316` colors. |
| `Witnesses.lean` | Unconditional non-degenerate joint-hypothesis witnesses for Theorems 1, 2, Section 4.1 (`y = 2`), and Theorem 3. |

## Formalization Notes

During formalization of `arXiv:2012.15056v1` (`main.tex`), three
statement refinements surfaced and were verified with explicit compiling counterexamples and sharp
repaired theorems under standard Lean axioms:

1. **Lemma 2 (Section 2.2, `main.tex:158-161`) — closed vs. total HARMONIC₁₂ bins**:
   The Lee–Lee (1985) weighting function for `M = 12` satisfies `∑ w_H(x) ≤ 391/231 ≈ 1.69264 < 1.693`
   per unit bin, which unconditionally bounds the number of **closed** bins by `(391/231)m ≤ 1.693m`
   (`lemma_harmonic12_closed_bound`, `lemma_harmonic12_closed_bound_decimal`). Counting the up to
   `12` active open bins adds an additive `+ 12` term (`lemma_harmonic12_total_bound`:
   `harmonic12TotalCount l ≤ (391/231)m + 12`). Without the additive constant, total bins can
   exceed `1.693m`: `harmonic12_total_exceeds_mul_counterexample` exhibits a single-bin (`m = 1`)
   input list of 8 items from 8 distinct harmonic classes requiring `8 > 1.693 · 1` total bins.
   Because Corollary 1, Lemma 4, and Theorem 1 use
   only the closed-bin bound (counting open bins explicitly via `12t` and `24t`), all Section 3
   online coloring results hold verbatim with no change to their conclusions.

2. **Section 3.3 tightness construction (`main.tex:301-314`) — exact asymptotic ceiling for Algorithm 2**:
   The prose in Section 3.3 states an example using `3.386m - ε` colors by assuming `1.693m` closed
   bins per vertex. However, because `391/231 ≈ 1.69264 < 1.693`, Algorithm 2 itself obeys the
   unconditional upper bound `(782/231)m + 24t` (`theorem_onlineHarmonic12_coloring`), whose
   asymptotic ratio as `t / m → 0` is strictly below `3.386` (`theorem_harmonic12_ratio_lt_3386`,
   `782/231 ≈ 3.38528 < 3.386`). Following the paper's exact hub-and-pairs construction blueprint
   (`TightnessConstruction.lean`), we formalize a tight NEXT-FIT family whose ratio converges to
   `4` (`theorem_tightness_nextFit`, `corollary_tightness_nextFit_ratio`) and a HARMONIC₁₂ family
   whose ratio converges to `71/21 ≈ 3.38095 > 3.38` (`theorem_tightness_harmonic12`,
   `corollary_tightness_harmonic12_ratio`).

3. **Theorem 3 / Algorithm 4 (`main.tex:338-340`, `371-385`) — open-bin carryover in multi-graph trees**:
   Algorithm 3 (NEXT-FIT) carries over `1` open bin from the parent bundle and uses at most `2m`
   colors unconditionally on every finite multi-graph tree or forest
   (`theorem_treeBFS_nextFit`, `theorem_offline_multigraphTree_nextFit`). In Algorithm 4
   (HARMONIC₁₂), each of the `12` harmonic classes can have a partially filled first color inherited
   from the parent bundle as well as an active open color at the end of processing child bundles.
   Summing the weighting bound across all `12` classes yields an additive constant of `+ 23` rather
   than `+ 12`. `theorem_offline_multigraphTree_harmonic12_counterexample` exhibits a concrete
   4-vertex, 104-edge multi-graph tree (`m = 12`, `ε = 1/10000`) on which Algorithm 4 assigns
   `34` distinct colors (`0..33`) to edges incident to a single vertex, exceeding
   `1.693 · 12 + 12 = 32.316`. We prove the sharp unconditional bound
   `⌊(391/231)m⌋ + 23 ≤ 1.693m + 23` (`theorem_treeBFS_harmonic12_repaired`,
   `theorem_offline_multigraphTree_harmonic12_repaired`,
   `theorem_offline_multigraphTree_harmonic12_decimal`) and recover the paper's exact inequality
   `1.693m + 12` for all `m ≥ 30615` (`theorem_offline_multigraphTree_harmonic12_large_m`).

## Correspondence Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1 (`main.tex:168-170`) & problem setup (`main.tex:75-78, 94-98`) | `IsUnitWeight`, `IsUnitEdgeWeight`, `CanPackInBins`, `minBins`, `UndirectedMultigraph`, `IsProperWeightedColoring`, `HasVertexBinBound`, `HasMaxSimpleDegree`, `IsProperSimpleWeightedColoring`, `HasSimpleVertexBinBound` | General finite undirected simple graph (`SimpleGraph V`) or multigraph (`Combinatorics.Multigraph V E`) with edge weights in `[0, 1]` and vertex bin bound `m`; Lean matches 1:1 with universe-polymorphic `V : Type u`, `E : Type v`. | Defines unit edge weights, vertex unit-bin packing bound `m`, proper weighted edge coloring (`∑ w(e) ≤ 1` per vertex and color), and max simple neighbor count `t`. | Canonical `Mathlib` `SimpleGraph`, `PaperLib` `Combinatorics.Multigraph`, and `Cslib` `BinPacking.IsPacking` bridge (`isRealPacking_of_cslibIsPacking`). | Verified non-vacuous on genuine multigraphs and simple graphs in `Witnesses.lean`; real sums totalized cleanly on finite incidence finsets; no surrogate carriers. | `FAITHFUL` |
| Definition 2 (`main.tex:172-177`) | `ColorStatus`, `OnlineState`, `OnlineState.status` | Online coloring state over finite loopless multigraph `G` with item classes `κ` (`Unit` for NEXT-FIT, `Fin 12` for HARMONIC₁₂). | Classifies every palette color at a vertex as `openColor`, `closedColor`, or `emptyColor`, matching open/closed/empty colors between adjacent vertices. | `OnlineState` tracking irrevocable `colorOf`, per-pair-class `openColor`, `openLoad`, and per-vertex `usedColors`. | Exact match to single open color per neighbor (NEXT-FIT) and `12` open colors per neighbor (HARMONIC₁₂); non-vacuously exercised in `Witnesses.lean`. | `FAITHFUL` |
| Lemma 1 (`main.tex:146-152`) | `lemma_nextFit_bound`, `lemma_nextFit_lt`, `lemma_nextFit_cslib_int` | Source: item weights in `[0, 1]` packable in `m` unit bins. Lean: `IsUnitWeightList l`, `IsRealPacking l Q`, `Q.length ≤ m` (plus `1 ≤ m` only in `lemma_nextFit_lt` for strict `< 2 * m`); `lemma_nextFit_cslib_int` recalls `Cslib.Algorithms.Lean.BinPacking.length_nextFit_lt`. | `(nextFit l).length ≤ 2 * m - 1` (and `< 2 * m` for `1 ≤ m`). | Real-valued `nextFit` and `IsRealPacking` (`BinPacking.lean`, `Defs.lean`) plus `Cslib` `BinPacking.length_nextFit_lt`. | Exact 1:1 statement; `m = 0` holds unconditionally since `Q.length = 0` forces `l = []`; checked for empty and nonempty lists. | `FAITHFUL` |
| Lemma 2 (`main.tex:158-161`) | `lemma_harmonic12_closed_bound`, `lemma_harmonic12_closed_bound_decimal`, `lemma_harmonic12_total_bound`, `harmonic12_total_exceeds_mul_counterexample` | Source: item weights in `[0, 1]` packable in `m` unit bins under HARMONIC₁₂. Lean: `IsUnitWeightList l`, `IsRealPacking l Q`, `Q.length ≤ m`. | Closed bins satisfy `harmonic12ClosedCount l ≤ (391/231)m ≤ 1.693m`; total bins satisfy `≤ (391/231)m + 12`; explicit `m = 1` counterexample shows total bins can equal `8 > 1.693 · 1`. | `harmonicClass`, `harmonicWeight`, `harmonic12ClosedCount`, `harmonic12TotalCount`, `IsRealPacking`. | Proves Lee–Lee weighting bound `391/231` unconditionally from scratch under standard Lean axioms; counterexample verified with zero extra assumptions. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 3 (`main.tex:229-237`) | `lemma_typedNextFit_closed_bound`, `lemma_typedNextFit_open_bound`, `lemma_typedNextFit_bound` | Source: items in `[0, 1]` partitioned into `t` types, optimal packing `m`, incompatible types cannot share a bin. Lean: `IsUnitWeightList`, `IsRealPacking`, `Q.length ≤ m`, `t` types in `S : Finset τ` with `S.card ≤ t`. | At most `2m - 1` closed bins, at most `t` open bins (exact equality when every type is nonempty), and at most `2m - 1 + t` total bins. | `typedNextFitClosedCount`, `typedNextFitOpenCount`, `typedNextFitTotalCount`, `nextFit`. | Matches paper's type-ordered reduction to Lemma 1; holds unconditionally for all `m : ℕ` including `m = 0`. | `FAITHFUL` |
| Corollary 1 (`main.tex:239-241`) | `corollary_typedHarmonic12_bound`, `corollary_typedHarmonic12_bound_decimal` | Same typed online bin-packing setup as Lemma 3, using HARMONIC₁₂ (`M = 12`). | At most `(391/231)m ≤ 1.693m` closed bins, at most `12t` open bins, and at most `(391/231)m + 12t ≤ 1.693m + 12t` total bins. | `typedHarmonic12ClosedCount`, `typedHarmonic12OpenCount`, `typedHarmonic12TotalCount`, `harmonicClass`. | Uses closed-bin Lemma 2 (`lemma_harmonic12_closed_bound`), so the bound holds with zero additive slack beyond `12t`. | `FAITHFUL` |
| Algorithms 1 & 2 (`main.tex:188-219`) & Lemma 4 (`main.tex:247-255`) | `onlineNextFitRun`, `onlineNextFitColoring`, `onlineHarmonic12Run`, `onlineHarmonic12Coloring`, `lemma_onlineNextFit_closed_bound`, `lemma_onlineHarmonic12_closed_bound` | Finite loopless multigraph `G`, unit weights `w`, vertex bin bound `m`, `Nodup` edge arrival prefix `pref`. | Irrevocable online coloring choosing the least color empty at both endpoints (`leastNotIn`); at every vertex and prefix, closed bins are `≤ 2m - 1` (NEXT-FIT) and `≤ (391/231)m` (HARMONIC₁₂). | `onlineRun`, `onlineStep`, `leastNotIn`, `OnlineState.closedColors`, `Combinatorics.Multigraph`. | Irrevocability proved via `onlineRun_colorOf_append`; looplessness matches undirected edge `e = (u, v)` with distinct endpoints; non-vacuous in `witness_theorem1_online`. | `FAITHFUL` |
| Theorem 1 (`main.tex:259-282`) | `theorem_onlineNextFit_coloring`, `theorem_onlineNextFit_palette`, `theorem_onlineHarmonic12_coloring`, `theorem_onlineHarmonic12_palette` | Finite loopless multigraph `G`, `IsUnitEdgeWeight w`, `HasVertexBinBound G w m`, `HasMaxSimpleDegree G t`, complete `Nodup` edge arrival list `arr`. | Both Algorithm 1 and Algorithm 2 produce proper weighted colorings using `< 4m + 2t` colors (in fact `col e + 2 ≤ 2(2m - 1 + t)`) for NEXT-FIT and `col e + 1 ≤ (782/231)m + 24t ≤ 1.693 · 2m + 24t` for HARMONIC₁₂. | `IsProperWeightedColoring`, `onlineNextFitColoring`, `onlineHarmonic12Coloring`, `HasVertexBinBound`, `HasMaxSimpleDegree`. | Verified 1:1 against `#check @decl`; zero invented binders; joint non-vacuity proved on a parallel-edge multigraph in `witness_theorem1_online`. | `FAITHFUL` |
| Corollary 2 (`main.tex:284-287`) | `corollary_asymptotic_competitive_ratio` | Sequences `m t : ℕ → ℕ` with `0 < m k` and `t k / m k → 0` (`t = o(m)`). | Normalized upper-bound ratios converge to `1.693 · 2 < 3.39` (HARMONIC₁₂, eventually `< 3.39`) and `4` (NEXT-FIT). | `Filter.Tendsto`, `Filter.atTop`, `nhds`. | Exact asymptotic limit statement matching `main.tex:284-287`. | `FAITHFUL` |
| Section 3.3 Tightness of Analysis (`main.tex:298-314`) | `theorem_tightness_nextFit`, `corollary_tightness_nextFit_ratio`, `theorem_tightness_harmonic12`, `corollary_tightness_harmonic12_ratio`, `theorem_harmonic12_ratio_lt_3386` | Parametric hub-and-pairs loopless multigraph family `tightGraph k nPair nHub` with `t(k) = k = o(m(k))` (`m(k) ~ k²`). | NEXT-FIT attains ratio converging to `4`; HARMONIC₁₂ attains ratio converging to `71/21 ≈ 3.38095 > 3.38`; and `theorem_harmonic12_ratio_lt_3386` proves Algorithm 2's asymptotic ratio is strictly `< 3.386` (since `782/231 ≈ 3.38528`). | `tightGraph`, `tightWeight`, `tightArrival`, `onlineNextFitColoring`, `onlineHarmonic12Coloring`. | Executes the exact online algorithms (`onlineNextFitColoring` / `onlineHarmonic12Coloring`) on concrete finite multigraphs; documents why `3.386` exceeds the `782/231` upper bound. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 4.1 Simple Tree/Forest (`main.tex:326-328`) | `theorem_offline_simple_forest` | Finite acyclic simple graph (`G.IsAcyclic`), unit edge weights on `G.edgeSet`, `HasSimpleVertexBinBound G w m`. | Existence of proper weighted coloring `col` using `< m` colors on every edge of `G`. | `SimpleGraph.IsAcyclic`, `IsProperSimpleWeightedColoring`, `HasSimpleVertexBinBound`. | Proves full forest case (multi-component generalization of simple trees) via component decomposition and BFS/inductive packing extension. | `GENERALIZES` |
| Theorem 2 (`main.tex:320-322`) | `theorem_offline_simple_edgeDisjointCycles` | Finite simple graph `G`, unit weights on `G.edgeSet`, `HasSimpleVertexBinBound G w m`, `HasEdgeDisjointCycles G`. | Existence of proper weighted coloring `col` using `< m + 1` colors on every edge of `G`. | `SimpleGraph`, `HasEdgeDisjointCycles`, `IsProperSimpleWeightedColoring`, `HasSimpleVertexBinBound`, `TauCeti` block-cut forest. | Verified `HasEdgeDisjointCycles` equivalent to pairwise disjointness of `simpleCycleEdgeSets`; non-vacuous on 5-vertex bowtie graph in `witness_theorem2_edgeDisjointCycles`. | `FAITHFUL` |
| Section 4.1 `y`-Cycle Generalization (`main.tex:332`) | `theorem_offline_simple_cycles_per_edge` | Finite simple graph `G`, unit weights on `G.edgeSet`, `HasSimpleVertexBinBound G w m`, `HasMaxCyclesPerEdge G y`. | Existence of proper weighted coloring `col` using `< m + y` colors on every edge of `G`. | `HasMaxCyclesPerEdge`, `cyclesContaining`, `simpleCycleEdgeSets`, `TauCeti` block-cut forest (`CycleBounds.lean`). | Handles `y = 0`, `m = 0`, `m = 1`, and disconnected components cleanly; non-vacuous on 4-vertex diamond `K₄ - e` (`y = 2`) in `witness_section41_twoCyclesPerEdge`. | `FAITHFUL` |
| Theorem 3 & Algorithm 3 — NEXT-FIT (`main.tex:338-340, 353-368`) | `alg3Run`, `theorem_treeBFS_nextFit`, `theorem_offline_multigraphTree_nextFit` | Finite loopless multi-graph tree (`IsMultigraphTree G`) or forest (`IsMultigraphForest G`), `IsUnitEdgeWeight w`, `HasVertexBinBound G w m`. | Algorithm 3 produces a proper weighted coloring using `< 2 * m` colors on every edge (extending componentwise to forests). | `IsMultigraphTree`, `IsMultigraphForest`, `IsValidTreeTraversal`, `alg3Run`, `IsProperWeightedColoring`. | Executes exact FIFO BFS Algorithm 3; handles multi-component forests; non-vacuous on parallel-edge multigraph tree in `witness_theorem3_multigraphTree`. | `GENERALIZES` |
| Theorem 3 & Algorithm 4 — HARMONIC₁₂ (`main.tex:338-340, 371-385`) | `alg4Run`, `theorem_offline_multigraphTree_harmonic12_counterexample`, `theorem_treeBFS_harmonic12_repaired`, `theorem_offline_multigraphTree_harmonic12_repaired`, `theorem_offline_multigraphTree_harmonic12_decimal`, `theorem_offline_multigraphTree_harmonic12_large_m` | Finite loopless multi-graph tree/forest `G`, `IsUnitEdgeWeight w`, `HasVertexBinBound G w m` (plus `30615 ≤ m` for the large-`m` recovery). | Disproves literal `1.693m + 12` for Algorithm 4 via explicit `m = 12` 4-vertex multigraph tree (`34 > 32.316`); proves sharp repaired bound `⌊(391/231)m⌋ + 23 ≤ 1.693m + 23` for all `m` and `1.693m + 12` for all `m ≥ 30615`. | `IsMultigraphTree`, `IsMultigraphForest`, `IsValidTreeTraversal`, `alg4Run`, `harmonicClass`. | Counterexample verified under all hypotheses of Algorithm 4 with zero extra assumptions; sharp repair and large-`m` corollary proved constructively via Algorithm 4. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
