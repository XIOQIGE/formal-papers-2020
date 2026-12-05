# Vertex-Domatic, Edge-Domatic and Total Domatic Number of Uniform Hypergraphs (`arXiv:2009.02783v1`)

* **Author**: Smruti Prava Dash
* **Title**: *Vertex-Domatic, Edge-Domatic and Total Domatic Number of Uniform Hypergraphs*
* **Source**: [`arXiv:2009.02783v1`](https://arxiv.org/abs/2009.02783) (`main.tex`)
* **Axiom status**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Smruti Prava Dash, *"Vertex-Domatic, Edge-Domatic and Total Domatic Number of Uniform Hypergraphs"*
(`arXiv:2009.02783v1`, file `main.tex`), together with the compiling counterexamples and repaired
results formalized in `Papers/arxiv_2009_02783/`.

---

### 1. Unbalanced Complete Bipartite Edge-Domatic Lower Bound (Section 3, Theorem 3.3 Case 3, lines 260 & 292–304)

- **Source location**: `main.tex`, Section 3, Theorem 3.3, Case 3 (lines 260 and 292–304):
  > *"$\mathrm{ed}(H) \ge \frac{|E|}{2 \cdot \frac{\min(|X|, |Y|)}{r}}$, if $|X| = k_1 r$ and $|Y| = k_2 r$, $k_1 \neq k_2$."*
- **Nature of discrepancy**: The proof constructs a single edge-dominating set $C$ of size
  $2 k_1$ covering $X$ (assuming $k_1 < k_2$) by reusing the same $r$-element subset of $Y$ across
  all $k_1$ blocks of $X$. However, when $r \ge 3$, partitioning all hyperedges into such sets of
  size $2 k_1$ is impossible in general because hyperedges with $|e \cap X| < |e \cap Y|$ outnumber
  those with $|e \cap X| > |e \cap Y|$: every $2$-element edge-dominating set in $K_{3,6}^{(3)}$
  must contain at least one $(2,1)$-hyperedge (since two $(1,2)$-hyperedges cover at most $2$
  vertices in $X$ and $4$ vertices in $Y$, leaving an uncovered $(1,2)$-hyperedge), and there are
  only $18$ hyperedges of profile $(2,1)$ out of $63$ total hyperedges.
- **Counterexample & formal verification**:
  - `Papers.arxiv_2009_02783.completeBipartiteUniform_fin_three_six_counterexample` in
    `Papers/arxiv_2009_02783/EdgeDomatic.lean` proves on the canonical complete bipartite
    $3$-uniform hypergraph $H = K_{3, 6}^{(3)}$ ($r = 3$, $k_1 = 1$, $k_2 = 2$, $k_1 \neq k_2$)
    that $|E(H)| = 63$ and $\mathrm{ed}(H) = 27$, whereas the claimed lower bound evaluates to
    $\lfloor 63 / 2 \rfloor = 31$ (and $63 / 2$ over $\mathbb{Q}$), with $27 < 31$.
  - Adjusted formulations formalized in `Papers/arxiv_2009_02783/EdgeDomatic.lean`:
    `size_le_min_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform` proves the cyclic-orbit
    general lower bound $|E(H)| \le \min(|X|, |Y|) \cdot \mathrm{ed}(H)$ (and
    `edgeDomaticNumber_ge_of_isCompleteBipartiteUniform_mul_ranks` gives
    $\mathrm{ed}(H) \ge \lfloor |E(H)| / (\min(k_1, k_2) r) \rfloor$); furthermore,
    `edgeDomaticNumber_of_isCompleteBipartiteUniform_two_mul_ranks` proves that the Case 3 formula
    holds with equality at $r = 2$, where $\mathrm{ed}(H) = |E(H)| / (2 \min(k_1, k_2)) = \max(|X|, |Y|)$.

---

### 2. Total Edge-Domatic Number of Equipartite Even $3$-Uniform Complete Bipartite Hypergraphs at $k = 2$ (Section 4, Lemma 4.4, lines 438–452)

- **Source location**: `main.tex`, Section 4, fourth result / Lemma 4.4 (lines 438–452):
  > *"The total edge-domatic number of a complete bipartite $3$-uniform hypergraph $H(X, Y, E)$ with even number of vertices in each subset and $|X| = |Y| = k$ is $\frac{|E|}{k/2}$."*
- **Nature of discrepancy**: The proof relies on the partition of $E(H)$ from Section 3 into
  star-matching classes of size $k / 2$ sharing a common apex vertex. When $k = 2$, however, each
  class has size $k / 2 = 1$ (a singleton $\{e\}$), which is edge-dominating but cannot be total
  edge-dominating because hyperedge adjacency in total edge domination requires a distinct
  neighbor $f \neq e$ (matching Zelinka's definition and line 417 of `main.tex`). Every total
  edge-dominating set has cardinality at least $2$, so $2\,\mathrm{ed}_t(H) \le |E(H)|$.
- **Counterexample & formal verification**:
  - `Papers.arxiv_2009_02783.completeBipartiteUniform_fin_two_three_counterexample` in
    `Papers/arxiv_2009_02783/TotalEdgeDomatic.lean` proves on $H = K_{2, 2}^{(3)}$ ($|X| = |Y| = 2$,
    even) that $|E(H)| = 4$ and $\mathrm{ed}(H) = 4$, while $\mathrm{ed}_t(H) = 2 \neq 4 = 4 / (2 / 2)$.
  - Adjusted formulations formalized in `Papers/arxiv_2009_02783/TotalEdgeDomatic.lean`:
    `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even` proves
    $\mathrm{ed}_t(H) = |E(H)| / (k / 2) = 2k(k - 1)$ for all even $k \ge 4$, and
    `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_two_le` proves the unified
    exact formula $\mathrm{ed}_t(H) = |E(H)| / \max(2, k / 2)$ for all even $k \ge 2$.

## Source & Attribution

- **Title**: *Vertex-Domatic, Edge-Domatic and Total Domatic Number of Uniform Hypergraphs*
- **Author(s)**: Smruti Prava Dash
- **Copyright**: Copyright © 2020 Smruti Prava Dash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.02783 (`arXiv:2009.02783v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers all 12 mathematical lemmas and theorems in Sections 2–4 of `main.tex` (`arXiv:2009.02783v1`; Section 1 gives introductory definitions and Section 5 is a concluding remark) on canonical `Hypergraph` carriers (`PaperLib.Combinatorics.Hypergraph.Domatic`, `PaperLib.Combinatorics.Hypergraph.CompleteBipartite`, `PaperLib.Combinatorics.Hypergraph.Baranyai`), together with simple-graph domatic foundations (`PaperLib.Combinatorics.Domination.Domatic`):

* **Unconditional Baranyai factorization**: Both the classical 1-factorization of $K_V^{(r)}$ (`Hypergraph.exists_oneFactorization_completeUniform`) and its balanced bipartite cross-edge refinement (`Hypergraph.exists_bipartite_baranyai_factorization`) are proved under standard Lean axioms from the integer-rounding circulation theorem.
* **True claims & generalizations**: Lemma 3.1 and Lemma 4.1 are generalized by dropping the unused non-isolated-vertex hypothesis; Theorem 3.2 extends to all $1 \le r \le n$ with $r \mid n$; Theorem 2.1 and Theorem 2.2 include exact `↔` rank characterizations and $r = 2$ sharpness witnesses; Theorem 4.3 proves the cyclic complement-shift 2-factorization for $|X| = |Y| = r$.
* **Statement discrepancies repaired with counterexamples**: Two compiled statements fail as stated: Theorem 3.3 Case 3 (`main.tex:260`) holds at $r = 2$ but fails in general for $r \ge 3$ unbalanced parts (refuted at $r = 3, k_1 = 1, k_2 = 2$ by `completeBipartiteUniform_fin_three_six_counterexample` with $\mathrm{ed}(K_{3,6}^{(3)}) = 27 < 31 = \lfloor 63/2 \rfloor$, and repaired via the cyclic-orbit bound $\mathrm{ed}(H) \ge \lfloor |E(H)| / (\min(k_1, k_2) r) \rfloor$ and exact $r = 2$ equality), while Lemma 4.4 (`main.tex:438`) fails specifically at $k = 2$ (refuted by `completeBipartiteUniform_fin_two_three_counterexample` with $\mathrm{ed}_t(K_{2,2}^{(3)}) = 2 \neq 4$, and repaired for all even $k \ge 4$ and in unified form $|E(H)| / \max(2, k/2)$ for all even $k \ge 2$; see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex:116–161`) | Vertex/total vertex and edge/total edge domination sets, domatic partitions, and domatic numbers $d, d_t, \mathrm{ed}, \mathrm{ed}_t$ | `PaperLib.Combinatorics.Hypergraph.Domatic` (`IsDominatingSet`, `IsTotalDominatingSet`, `IsDomaticPartition`, `domaticNumber`, `IsTotalDomaticPartition`, `totalDomaticNumber`, `IsEdgeDominatingSet`, `IsTotalEdgeDominatingSet`, `IsEdgeDomaticPartition`, `edgeDomaticNumber`, `IsTotalEdgeDomaticPartition`, `totalEdgeDomaticNumber`) |
| Section 2, Theorem 2.1 (`main.tex:165–187`) | Complete $r$-uniform hypergraphs: $d(H) = n$ and $d_t(H) = \lfloor n / 2 \rfloor$ | `Papers.arxiv_2009_02783.VertexDomatic` (`domatic_and_totalDomatic_of_isCompleteUniform`, `domatic_and_totalDomatic_completeUniform`, `domatic_and_totalDomatic_isCompleteUniform_iff`) |
| Section 2, Theorem 2.2 (`main.tex:189–203`) | Complete bipartite $r$-uniform hypergraphs ($3 \le r \le n$): $d(H) = n$ and $d_t(H) = \lfloor n / 2 \rfloor$ | `Papers.arxiv_2009_02783.VertexDomatic` (`domatic_and_totalDomatic_of_isCompleteBipartiteUniform`, `domatic_and_totalDomatic_completeBipartiteUniform`, `domatic_and_totalDomatic_isCompleteBipartiteUniform_iff`) |
| Section 3, Lemma 3.1 (`main.tex:208–217`) | $r$-uniform hypergraphs with $r > \lfloor n / 2 \rfloor$: $\mathrm{ed}(H) = m$ | `Papers.arxiv_2009_02783.EdgeDomatic` (`edgeDomaticNumber_eq_size_of_isUniform_div_two_lt`) |
| Section 3, Theorem 3.2 (`main.tex:220–252`) | Complete $r$-uniform hypergraphs: $\mathrm{ed}(H) = \binom{n}{r}$ for $r > \lfloor n / 2 \rfloor$ and $\binom{n}{r} / (n / r)$ for $r \mid n$ | `Papers.arxiv_2009_02783.EdgeDomatic` (`edgeDomaticNumber_of_isCompleteUniform_gt`, `edgeDomaticNumber_of_isCompleteUniform_dvd`, `edgeDomaticNumber_of_isCompleteUniform`) |
| Section 3, Theorem 3.3 (`main.tex:255–305`) | Complete bipartite $r$-uniform hypergraphs: Cases 1–2, Case 3 counterexample at $r=3, k_1=1, k_2=2$, and cyclic-orbit / $r=2$ repairs | `Papers.arxiv_2009_02783.EdgeDomatic` (`edgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank`, `edgeDomaticNumber_ge_of_isCompleteBipartiteUniform_mul_rank`, `completeBipartiteUniform_fin_three_six_counterexample`, `size_le_min_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform`, `edgeDomaticNumber_of_isCompleteBipartiteUniform_two`) |
| Section 3, Lemma 3.4 (`main.tex:335–359`) | Complete bipartite $3$-uniform hypergraphs with $|X| = |Y| = k$ even: $\mathrm{ed}(H) = |E| / (k / 2)$ | `Papers.arxiv_2009_02783.EdgeDomaticBipartite` (`exists_starMatching_partition_isCompleteBipartiteUniform_three`, `div_two_le_ncard_of_isEdgeDominatingSet_three`, `edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even`) |
| Section 3, Lemma 3.5 (`main.tex:361–371`) | $\delta$-regular complete bipartite $r$-uniform hypergraphs with $|X| = |Y| = r$: $\mathrm{ed}(H) = \delta$ | `Papers.arxiv_2009_02783.EdgeDomaticBipartite` (`size_eq_two_mul_of_isCompleteBipartiteUniform_degree_eq`, `degree_of_isCompleteBipartiteUniform_eq_rank`, `edgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform`) |
| Section 4, Lemma 4.1 (`main.tex:377–390`) | $r$-uniform hypergraphs with $r > \lfloor n / 2 \rfloor$: $\mathrm{ed}_t(H) = \lfloor m / 2 \rfloor$ | `Papers.arxiv_2009_02783.TotalEdgeDomatic` (`exists_pair_isTotalEdgeDomaticPartition_of_isUniform_div_two_lt`, `totalEdgeDomaticNumber_eq_size_div_two_of_isUniform_div_two_lt`) |
| Section 4, Theorem 4.2 (`main.tex:392–400`) | Complete $r$-uniform hypergraphs with $r > \lfloor n / 2 \rfloor$: $\mathrm{ed}_t(H) = \lfloor \binom{n}{r} / 2 \rfloor$ | `Papers.arxiv_2009_02783.TotalEdgeDomatic` (`totalEdgeDomaticNumber_of_isCompleteUniform_gt`, `completeUniform_totalEdgeDomaticNumber_gt`) |
| Section 4, Theorem 4.3 (`main.tex:404–419`) | Complete bipartite $r$-uniform hypergraphs with $|X| = |Y| = r$: $\mathrm{ed}_t(H) = |E| / 2$ | `Papers.arxiv_2009_02783.TotalEdgeDomatic` (`exists_pair_isTotalEdgeDomaticPartition_eq_rank`, `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank`) |
| Section 4, Lemma 4.4 (`main.tex:438–452`) | Complete bipartite $3$-uniform hypergraphs with $|X| = |Y| = k$ even: $k = 2$ counterexample and $k \ge 4$ / $\max(2, k/2)$ repairs | `Papers.arxiv_2009_02783.TotalEdgeDomatic` (`completeBipartiteUniform_fin_two_three_counterexample`, `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even`, `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_two_le`) |
| Section 4, Lemma 4.5 (`main.tex:454–462`) | $\delta$-regular complete bipartite $r$-uniform hypergraphs with $|X| = |Y| = r$: $\mathrm{ed}_t(H) = \delta$ | `Papers.arxiv_2009_02783.TotalEdgeDomatic` (`totalEdgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform`, `totalEdgeDomaticNumber_eq_choose_sub_one_of_isCompleteBipartiteUniform`) |
