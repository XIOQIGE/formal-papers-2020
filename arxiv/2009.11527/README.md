# `arxiv-2009.11527`: The Elser Nuclei Sum Revisited

Complete Lean 4 formalization of Darij Grinberg, *The Elser nuclei sum revisited*
(`arXiv:2009.11527v9`, Discrete Mathematics & Theoretical Computer Science, vol. 23 no. 1, 2021,
dmtcs:7012), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *The Elser nuclei sum revisited*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2009.11527 (`arXiv:2009.11527v9`); DOI: https://doi.org/10.46298/dmtcs.7012; Discrete Mathematics & Theoretical Computer Science, vol. 23 no. 1, Combinatorics (June 3, 2021) dmtcs:7012
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, proposition, theorem, corollary, worked example, and remark in
  `elsersum-journal.tex` is formalized in `namespace Papers.arxiv_2009_11527`
  using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Graph`, `Digraph`,
  `PreAbstractSimplicialComplex`, `AbstractSimplicialComplex`, `Set.IsQuasiClosureOp`,
  `Set.IsAntimatroidal`, `Set.IsBooleanIntervalPartition`, `Set.IsAcyclicMatching`,
  `PreAbstractSimplicialComplex.Collapsible`, `ContractibleSpace`).
- A minor self-loop edge case in Example 4.16 (`exa.antimat.linesearch`) and the remark after
  Theorem 4.18 is documented in [Formalization Notes](#formalization-notes) together with formally verified
  counterexamples on the 1-vertex bouquet and sharp repairs via walk-blocking (general
  multigraphs) and loopless path-blocking.

## Module Map

### Paper Modules (`Papers/arxiv_2009_11527/`)

- [`Papers/arxiv_2009_11527.lean`](Papers/arxiv_2009_11527/): Top-level umbrella re-exporting all
  seven modules below.
- [`Defs.lean`](Papers/arxiv_2009_11527/Defs.lean): Set-theoretic covering relations (`SetCovers`, `FinsetCovers`),
  involutions, complete matchings, sign-reversing alternating-sum cancellation (Section 2.1,
  Definitions 2.1–2.4, Lemmas 2.5 and 2.12), multigraph edge paths, infection, pandemic subsets,
  nuclei, edge shades (Section 1, Definition 2.6, Lemmas 2.8–2.9), and abstract shade maps and
  duality (Definitions 4.2, 4.6, 4.8, Proposition 4.7, Lemmas 4.23 and 4.31).
- [`ElserSum.lean`](Papers/arxiv_2009_11527/ElserSum.lean): Sign-reversing matching engine, edge-shade alternating sums
  (Theorems 2.10 and 2.11), Elser's pandemic sum and parity corollaries (Theorem 1.2), bijection
  between connected nuclei containing $v$ and pandemic edge subsets (Remark 1.4), and worked
  examples including the 6-vertex multigraph and 4-cycle counterexample to naive vertex
  reachability (Examples 1.1, 1.3, 2.7, Remark 1.5).
- [`VertexAndVariants.lean`](Papers/arxiv_2009_11527/VertexAndVariants.lean): Vertex-infection variant (Example 3.1,
  Theorem 3.2), directed and hybrid multigraphs (`HybridGraph`), endpoint-infection and
  source-infection cancellation theorems, and the 1-edge target-infection counterexample
  (Section 3).
- [`ShadeMaps.lean`](Papers/arxiv_2009_11527/ShadeMaps.lean): Abstract shade-map alternating-sum theorem (Theorem 4.3),
  equivalent axiom characterizations (Propositions 4.4 and 4.5), monotonicity duality
  (Proposition 4.7), explicit non-monotone/non-antitone shade map on `Fin 3`, and poset,
  affine convex-combination, and conic-combination examples (Examples 4.9–4.11).
- [`Antimatroids.lean`](Papers/arxiv_2009_11527/Antimatroids.lean): Convex geometries, poset/interval/affine/line-search
  antimatroids (Definition 4.12, Examples 4.13–4.16, plus bouquet self-loop counterexample and
  walk/loopless repairs), ghost-element bijection (Proposition 4.17), antimatroid shade
  construction (Theorem 4.18, Lemmas 4.19–4.20), inverse reconstruction (Propositions 4.21–4.24),
  and classification of inclusion-reversing and inclusion-preserving shade maps (Theorem 4.25).
- [`BooleanPartitions.lean`](Papers/arxiv_2009_11527/BooleanPartitions.lean): Boolean interval partitions, $3^{|E|}$
  interval count, `Fin 3` 4- and 5-block examples (Definition 4.26, Example 4.27), forward and
  inverse constructions (Theorems 4.28 and 4.30, Lemmas 4.29 and 4.32), and the cryptomorphism
  between shade maps and Boolean interval partitions on finite ground sets (Theorem 4.33).
- [`Topology.lean`](Papers/arxiv_2009_11527/Topology.lean): Simplicial complexes of non-infecting edge sets
  (Proposition 5.2), explicit $K_4$ simplicial-complex example (Example 5.3), acyclic matchings
  and discrete Morse collapsibility for multigraph edge/vertex shades and arbitrary
  inclusion-preserving shade maps (Definition 5.4, Theorems 5.5 and 5.7, Lemma 5.6), Kozlov
  collapsibility, contractibility, and reduced Euler characteristic corollaries on finite ground
  sets, combinatorial Alexander duals, and multi-vertex complexes $\mathcal{A}_U$ (Section 6).

### Companion `PaperLib` Modules

- `PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseMatching`: Downward-closed set
  families, acyclic matchings, and discrete Morse collapsibility on `Set E` and `Finset E`.
- `PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseCollapse`: Equivalence between
  discrete Morse collapsibility and Kozlov elementary simplicial collapsibility on finite
  `PreAbstractSimplicialComplex`, with contractibility and reduced Euler characteristic
  corollaries.
- `PaperLib.Combinatorics.GraphConvexity.Antimatroid`: Quasi-closure operators, grounded
  closure operators, antimatroidal (anti-exchange) axiom, ghost-element bijections, and
  poset/affine/finite antimatroid APIs.
- `PaperLib.Combinatorics.SetFamily.BooleanIntervalPartition`: Boolean intervals `[U, V]` in
  `Set E`, Boolean interval partitions, interval-convex equivalence relations, and $3^{|E|}$
  cardinality formulas.

## Formalization Notes

Target source: Darij Grinberg, *The Elser nuclei sum revisited*, `arXiv:2009.11527v9`
(Discrete Mathematics & Theoretical Computer Science, vol. 23 no. 1, 2021, dmtcs:7012;
`elsersum-journal.tex`).

### 1. Self-loops in Example 4.16 (`exa.antimat.linesearch`) and the remark after Theorem 4.18

- **Location**: `elsersum-journal.tex:958-971`
  (`exa.antimat.linesearch`) and `elsersum-journal.tex:1035-1040` (remark following
  `thm.antimat.Shade`), `arXiv:2009.11527v9`.
- **Literal statement under Section 1 conventions**: In Section 1
  (`elsersum-journal.tex:87-90`), a "graph" is explicitly a finite undirected multigraph that
  may have self-loops and parallel edges. Example 4.16 defines $F \subseteq E$ to block an edge
  $e \in E$ if every *path* of $\Gamma$ containing $v$ and $e$ contains at least one edge of $F$,
  sets $\tau(F) = \{e \in E \mid F \text{ blocks } e\}$, and claims that $\tau$ is a grounded
  closure operator whenever $\Gamma$ is connected; the remark after Theorem 4.18 further claims
  that applying Theorem 4.18 to $\tau$ recovers $\operatorname{Shade}(E \setminus F)$ from
  Definition 2.6.
- **Discrepancy and verified counterexample**: Under the standard vertex-simple notion of a path
  (`Graph.Walk.IsPath`), no path traverses a self-loop. On the connected 1-vertex, 1-loop
  multigraph $\Gamma = \mathrm{bouquet}((), \{()\})$ with root $v = ()$, the self-loop is
  vacuously blocked by $\varnothing$, so $\tau(\varnothing) = E \neq \varnothing$ and $\tau$ is
  not a grounded closure operator; moreover, the induced antimatroid shade at $\varnothing$
  differs from $\operatorname{dualShade}(\operatorname{edgeShadeSub} \Gamma\, v)(\varnothing)$.
  - Formalized counterexamples (standard Lean axioms):
    - `Papers.arxiv_2009_11527.connected_bouquet_unit`
    - `Papers.arxiv_2009_11527.lineSearchPathClosure_bouquet_empty`
    - `Papers.arxiv_2009_11527.not_isClosureOp_lineSearchPathClosure_bouquet`
    - `Papers.arxiv_2009_11527.antimatroidShade_lineSearchPathClosure_bouquet_ne`
- **Repairs formalized in Lean**: Both claims hold verbatim under either of two sharp
  formulations, and both are proved in `Papers/arxiv_2009_11527/Antimatroids.lean`:
  1. **Walk-blocking on arbitrary multigraphs (including self-loops)**, using walks containing
     $v$ and $e$ (`Papers.arxiv_2009_11527.lineSearchWalkClosure`):
     - `Papers.arxiv_2009_11527.isClosureOp_lineSearchWalkClosure` (assuming `Γ.Connected` and
       `v ∈ V(Γ)`),
     - `Papers.arxiv_2009_11527.antimatroidShade_lineSearchWalkClosure` (for any multigraph
       `Γ` and root `v`), which directly yields Lemma 2.9 via
       `Papers.arxiv_2009_11527.isShadeMap_edgeShadeSub_of_antimatroidShade`.
  2. **Path-blocking on loopless multigraphs** (`[Γ.Loopless]`):
     - `Papers.arxiv_2009_11527.lineSearchPathClosure_eq_lineSearchWalkClosure`,
     - `Papers.arxiv_2009_11527.isClosureOp_lineSearchPathClosure` (assuming `Γ.Connected`,
       `[Γ.Loopless]`, and `v ∈ V(Γ)`),
     - `Papers.arxiv_2009_11527.antimatroidShade_lineSearchPathClosure`.
