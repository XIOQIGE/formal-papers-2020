# The Connected Domination Number of Grids (`arXiv:2011.11328v1`)

Lean 4 formalization of Adarsh Srinivasan and N S Narayanaswamy, *The Connected Domination Number
of Grids* (`arXiv:2011.11328v1`), stated on canonical `Combinatorics.Grid.rectGridGraph` and
`SimpleGraph.IsConnectedDominatingSet` / `SimpleGraph.connectedDominationNumber` carriers and proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

All compiled claims in `paper.tex` (`arXiv:2011.11328v1`) are
formalized. Four local statement discrepancies in the preprint (minor index typo in $D_2$, omitted
corner count term in , and implicit acyclicity assumptions in  and the
Bends Lemma) are documented with verified counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes); every main theorem (`Eq. (1)`, `Bound 1`, `Bound 2`, `Main Theorem`, and
Section 2.3 gap bounds) holds unconditionally for all grids $G_{n,m}$ with $n, m \ge 4$.

## Source & Attribution

- **Title**: *The Connected Domination Number of Grids*
- **Author(s)**: Adarsh Srinivasan, N S Narayanaswamy
- **Copyright**: Copyright © 2020 Adarsh Srinivasan, N S Narayanaswamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11328 (`arXiv:2011.11328v1`); arXiv cs.DM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2011_11328.lean`](Papers/arxiv_2011_11328/): Root umbrella re-exporting all eight
  modules in namespace `Papers.arxiv_2011_11328`.
- [`Defs.lean`](Papers/arxiv_2011_11328/Defs.lean): Canonical grid embedding `gridAmbientEmbed` into
  `rectGridGraph (n + 2) (m + 2)`, `gridBoundary`, `gridCorners`, `excess`, `cornerCount`,
  `vertexLoss`, `loss`, `inducedGraph`, `leafCount`, `IsBend`, `bendCount`, `degThreeCount`,
  `degFourCount`, and induced-subgraph specializations.
- [`UpperBounds.lean`](Papers/arxiv_2011_11328/UpperBounds.lean): Fujie's vertical- and horizontal-rung connected
  dominating sets `fujieD1` and `fujieD2`, transpose equivalence `fujieD2_eq_map_fujieD1`, exact
  cardinalities, `errata_fujieD2_counterexample`, Eq. (1), Section 2.3
  Tables 1–2 (`paperApproxLower`), and ceiling-removal gap bounds.
- [`LossAndCorners.lean`](Papers/arxiv_2011_11328/LossAndCorners.lean): Handshake identities/inequalities
  (`handshake_tree`, `handshake_connected_le`, `handshake_induced`), grid reflection symmetries
  `rowReflectIso`/`colReflectIso`, corner-free minimum CDS reduction `exists_cornerFree_min_cds`,
  and exact identity `bnd_exact_identity` (plus `errata_bnd_counterexample`).
- [`ExcessBasic.lean`](Papers/arxiv_2011_11328/ExcessBasic.lean): Disjoint corner closed-neighborhood balls,
  `four_le_excess_of_isDominatingSet`, and `excess_add_leafCount_ge_six_of_five_le` for `5 ≤ n, m`.
- [`ExcessBounds.lean`](Papers/arxiv_2011_11328/ExcessBounds.lean): Complete four-row/four-column boundary-band dichotomy
  `excess_add_leafCount_ge_six_or_fullBand` for `4 ≤ n, m` when `inducedLeafCount S ≤ 1`.
- [`SpanningSegments.lean`](Papers/arxiv_2011_11328/SpanningSegments.lean): Maximal horizontal and vertical line segments
  (`horizSegments`, `vertSegments`), `spanning_segments_of_connected`, join lower bound
  `joins_ge_min_div_three`, repaired tree bends lemma `bends_ge_of_isTree`, and
  `errata_bends_counterexample`.
- [`LossLowerBound.lean`](Papers/arxiv_2011_11328/LossLowerBound.lean): Diagonal-corner local-graph acyclicity argument
  proving repaired `loss_ge_of_isTree`, `errata_main_loss_counterexample`,
  `parametrized_bound_one_tree`, `parametrized_bound_one_induced`, and Bound 1
  (`card_ge_bound_one`, `connectedDominationNumber_ge_bound_one`).
- [`MainTheorem.lean`](Papers/arxiv_2011_11328/MainTheorem.lean): Parametrized Bounds 2–3,
  Theorem Bound 2 (`card_ge_bound_two`, `connectedDominationNumber_ge_bound_two`), Theorem Main
  Theorem (, `loss_add_excess_ge_main`, `card_ge_main_bound`,
  `connectedDominationNumber_ge_main_bound`), and joint non-vacuity check `nonvacuity_grid_7_11`.

## Paper Result Correspondence

| Source Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| §1.1 (`paper.tex:60-64`, `136-138`) | `gridAmbientEmbed`, `excess`, `loss`, `leafCount`, `IsBend`, `bendCount` | `Defs.lean` |
| §2.1 Eq. (1) (, `paper.tex:69-86`) & Fig. 1 | `fujieD1`, `fujieD2`, `errata_fujieD2_counterexample`, `connectedDominationNumber_rectGridGraph_le_fujie` | `UpperBounds.lean` |
| Lemma  (`paper.tex:139-149`) | `handshake_tree`, `handshake_connected_le`, `handshake_induced` | `LossAndCorners.lean` |
| Corner-free min CDS (`paper.tex:151-157`) | `exists_cornerFree_min_cds` | `LossAndCorners.lean` |
| Lemma  (`paper.tex:158-165`) | `bnd_exact_identity`, `bnd_of_cornerFree`, `bnd_le`, `errata_bnd_counterexample` | `LossAndCorners.lean` |
| Lemma  (`paper.tex:166-230`) & Fig. 2 | `four_le_excess_of_isDominatingSet`, `loss_ge_of_isTree`, `errata_main_loss_counterexample` | `ExcessBasic.lean`, `LossLowerBound.lean` |
| Parametrized bound 1 (`paper.tex:232-237`) | `parametrized_bound_one_tree`, `parametrized_bound_one_induced` | `LossLowerBound.lean` |
| Theorem Bound 1 (`paper.tex:239-251`) | `card_ge_bound_one`, `connectedDominationNumber_ge_bound_one` | `LossLowerBound.lean` |
| Spanning segments (`paper.tex:252-258`) | `spanning_segments_of_connected`, `spanning_segments_induced` | `SpanningSegments.lean` |
| Lemma  (`paper.tex:260-268`) | `joins_ge_min_div_three`, `joins_induced_ge_min_div_three` | `SpanningSegments.lean` |
| Lemma  (`paper.tex:270-280`) | `parametrized_bound_two_tree`, `parametrized_bound_two_induced` | `MainTheorem.lean` |
| Lemma  (`paper.tex:281-294`) | `parametrized_bound_three_tree`, `parametrized_bound_three_induced` | `MainTheorem.lean` |
| Theorem Bound 2 (`paper.tex:296-309`) | `card_ge_bound_two`, `connectedDominationNumber_ge_bound_two` | `MainTheorem.lean` |
| Bends Lemma (`paper.tex:311-393`) & Fig. 3 | `bends_ge_of_isTree`, `bends_ge_of_isTree_induced`, `errata_bends_counterexample` | `SpanningSegments.lean` |
| Main Theorem  (`paper.tex:395-406`) | `loss_add_excess_ge_main`, `card_ge_main_bound`, `connectedDominationNumber_ge_main_bound` | `MainTheorem.lean` |
| §2.3 Tables 1–2 & gaps (`paper.tex:407-441`) | `paperApproxLower`, `cast_card_fujieD1_*`, `cast_card_fujieD2_*`, `mainLower_lt_paperApproxLower_add_two` | `UpperBounds.lean` |

## Upstream Canonical Carriers

- `Combinatorics.Grid.rectGridGraph`, `rectGridDist`, `rectGridSwapIso` (`PaperLib.Combinatorics.Grid.RectGrid`)
- `SimpleGraph.IsDominatingSet`, `closedNeighborFinset`, `finsetClosedNeighborFinset` (`PaperLib.Combinatorics.Domination.Basic`)
- `SimpleGraph.IsConnectedDominatingSet`, `connectedDominationNumber` (`PaperLib.Combinatorics.Domination.StepDomination`)
- `SimpleGraph.IsTree`, `IsAcyclic`, `sum_degrees_eq_twice_card_edges` (`Mathlib.Combinatorics.SimpleGraph.*`)

## Verification Notes

All declarations in `Papers.arxiv_2011_11328` typecheck with zero `sorry`s and depend solely on
the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Formalization Notes

This file records minor local statement discrepancies observed in
`paper.tex` (`arXiv:2011.11328v1`) together with verified Lean 4
counterexamples and sharp repairs under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). None of these items affects the validity of the paper's main upper and lower bounds
(`Eq. (1)`, `Bound 1`, `Bound 2`, `Main Theorem`, and the Section 2.3 gap comparisons), all of
which hold unconditionally for every $n, m \ge 4$.

### 1. Construction $D_2$ Index Typo (`paper.tex:80`)

- **Compiled statement**: In the vertex list defining Fujie's second connected dominating set $D_2$
  (`paper.tex:76-82`), line 80 lists `(3,2),(4,2),...,(m-2,2)`.
- **Discrepancy**: The upper endpoint swaps the grid dimensions $n$ and $m$. When $m > n$ (for
  example on $G_{7,11}$ in Figure 1, , `paper.tex:88-130`), $(m - 2, 2) = (9, 2)$
  lies outside the vertex set $[7] \times [11]$. When $4 \le m < n$ (for example on $G_{8,5}$),
  using `m - 2` keeps the coordinates in range of $[n] \times [m]$ but omits the bridge vertices
  `(m - 1, 2), ..., (n - 2, 2)`, leaving the vertex set disconnected (and not a CDS, with
  cardinality strictly below $2m + (n - 4) + \lfloor (n - 4)/3 \rfloor (m - 2)$).
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_11328.errata_fujieD2_counterexample` on $G_{8,5}$
    (specialized from `Papers.arxiv_2011_11328.errata_fujieD2_counterexample_of_lt` for all
    $4 \le m < n$).
  - Repair: Using `(n - 2, 2)` matches Figure 1 (`paper.tex:125-126`), the Eq. (1) cardinality
    bound (, `paper.tex:85`), and transpose symmetry with $D_1$. Formalized in
    `Papers.arxiv_2011_11328.fujieD2` and verified via
    `Papers.arxiv_2011_11328.fujieD2_eq_map_fujieD1`.

### 2. Omitted Corner-Free Hypothesis in Lemma  (`paper.tex:158-160`)

- **Compiled statement**: Lemma  states `For a CDS S of G: nm = 5|S| - \ell(S) - e(S)`.
- **Discrepancy**: While the proof (`paper.tex:164`) notes "As no point in $S$ is a corner point of
  $G$ (see previous lemma)", the lemma statement itself omits the corner-free hypothesis. Each
  corner of $G_{n,m}$ belonging to $S$ contributes two boundary cells outside $G_{n,m}$ in $G'$
  rather than one, so for $S = \mathrm{Finset.univ}$ on $G_{4,4}$ one has $nm = 16 < 20 =
  5|S| - \ell(S) - e(S)$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_11328.errata_bnd_counterexample`.
  - Exact identity (`2 ≤ n, m`, arbitrary dominating set `S`):
    `Papers.arxiv_2011_11328.bnd_exact_identity`
    (`n * m + cornerCount n m S + loss n m S + excess n m S = 5 * S.card`).
  - Corner-free equality: `Papers.arxiv_2011_11328.bnd_of_cornerFree`.
  - General inequality (sufficient for all downstream lower bounds without assuming corner-freeness):
    `Papers.arxiv_2011_11328.bnd_le`.

### 3. Implicit Acyclicity Hypothesis in Lemma  (`paper.tex:223-225`)

- **Compiled statement**: Lemma  states
  `\ell(S) \ge 2|S| - l + d_2 + 3d_3 + 6d_4` and `e(S) \ge 4` for $m, n \ge 4$, where $l, d_2,
  d_3, d_4$ are counted in the induced subgraph $G[S]$.
- **Discrepancy**: The excess bound `4 ≤ excess n m S` holds unconditionally for all dominating sets
  when $n, m \ge 4$ (`Papers.arxiv_2011_11328.four_le_excess_of_isDominatingSet`). However, the
  loss bound fails when $G[S]$ contains cycles (even for a corner-free minimum-size connected
  dominating set): on $G_{4,5}$, the corner-free $9$-vertex CDS
  `{(1,0), (2,0), (1,1), (2,1), (1,2), (0,3), (1,3), (2,3), (3,3)}` contains a $4$-cycle of bends
  and has $l = 2$, $d_2 = 3$, $d_3 = 2$, $d_4 = 0$, $e(S) \ge 4$, giving $\ell(S) \le 21 < 25 =
  2|S| - l + d_2 + 3d_3 + 6d_4$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_11328.errata_main_loss_counterexample`.
  - Sharp repair: the inequality holds for any spanning tree `T ≤ inducedGraph S`
    (`Papers.arxiv_2011_11328.loss_ge_of_isTree`, `Papers.arxiv_2011_11328.loss_ge_of_isTree_sub`)
    and for `inducedGraph S` whenever `(inducedGraph S).IsTree`
    (`Papers.arxiv_2011_11328.loss_ge_of_isTree_induced`). All downstream bounds
    (`parametrized_bound_one_induced`, `card_ge_bound_one`, `parametrized_bound_two_induced`,
    `parametrized_bound_three_induced`, `card_ge_bound_two`, `card_ge_main_bound`) follow
    unconditionally by passing to a spanning tree `T ≤ inducedGraph S`.

### 4. Implicit Acyclicity Hypothesis in the Bends Lemma (`paper.tex:311-313`)

- **Compiled statement**: The unnumbered Bends Lemma (`paper.tex:311-313`) states that for any CDS
  $S$ of $G_{n,m}$, the number of bends satisfies `d_2 \ge 2(\lceil \min\{m,n\}/3 \rceil - l + 1)`.
- **Discrepancy**: Its proof (`paper.tex:315`) invokes "the number of vertices of degree $3$ has to be
  at least $l - 2$" and then writes "at most $(l - 2) - t_3$ [vertical lines] contain vertices of
  degree $3$" (`paper.tex:387`), applying the reverse bound $d_3 + 2d_4 \le l - 2$. That equality
  holds for trees (`Papers.arxiv_2011_11328.handshake_tree`) but reverses for cyclic connected
  graphs, where $l \le d_3 + 2d_4 + 2$ (`Papers.arxiv_2011_11328.handshake_connected_le`). On
  $G_{4,4}$, the corner-free $4 \times 2$ central block `{(i, 1), (i, 2) | 0 ≤ i < 4}` is a CDS
  with $l = 0$ and $d_2 = 4 < 6 = 2(\lceil 4/3 \rceil - 0 + 1)$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_11328.errata_bends_counterexample`.
  - Sharp repair: the bound holds for any spanning tree `T ≤ inducedGraph S`
    (`Papers.arxiv_2011_11328.bends_ge_of_isTree`,
    `Papers.arxiv_2011_11328.intCast_bends_ge_of_isTree`) and when `(inducedGraph S).IsTree`
    (`Papers.arxiv_2011_11328.bends_ge_of_isTree_induced`). Combined with the spanning-tree form
    of  and the `4`-row/`4`-column boundary dichotomy
    (`Papers.arxiv_2011_11328.excess_add_leafCount_ge_six_or_fullBand`), both Parametrized Bound 3
    (`Papers.arxiv_2011_11328.parametrized_bound_three_induced`) and the Main Theorem
    (`Papers.arxiv_2011_11328.card_ge_main_bound`) hold unconditionally for every CDS of
    `rectGridGraph n m` (`4 ≤ n, m`).
