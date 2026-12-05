# A Characterization of Graphs with Regular Distance-$2$ Graphs (`arXiv:2005.14121v6`)

Lean 4 formalization of `arXiv:2005.14121` (`arXiv:2005.14121v6`) inside
`namespace Papers.arxiv_2005_14121`, proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms, zero external megatheorems, and zero
unproved conjecture hypotheses.

## Formalization Notes

Source: Elisabeth Gaar and Daniel Krenn, *"A characterization of graphs with regular distance-$2$
graphs"*, `arXiv:2005.14121v6` (`https://arxiv.org/abs/2005.14121`, DOI:
`https://doi.org/10.1016/j.dam.2022.09.020`, *Discrete Applied Mathematics* 324 (2023), 181–218),
compiled from `metamour-graphs.tex` and `figures-2mmr.tex`.

All main classification and enumeration results of the paper — including Theorem 3.1,
Theorem 3.5, Theorem 3.13, their corollaries, and all counting sequences
— hold as stated. During the formalization under standard Lean axioms, three minor statement
discrepancies in intermediate or auxiliary formulations were identified, verified by explicit
counterexamples on finite simple graphs satisfying all standing assumptions, and formalized in both
their intended and exact forms.

---

### 1. Theorem 3.9 (`metamour-graphs.tex:1339–1349`) and Corollary 3.10 (`metamour-graphs.tex:1356–1364`)

#### Source wording
- **Theorem 3.9** (`metamour-graphs.tex:1339–1349`): *"Let $G$ be a connected graph with $n$
  vertices. Then the maximum metamour-degree of $G$ is $1$ if and only if either (a)
  $G \in \{K_1, K_2, P_4\}$ or (b) $n \ge 3$ and $G = K_n - \mu$ for some matching $\mu$ of
  $K_n$ holds."*
- **Corollary 3.10** (`metamour-graphs.tex:1356–1364`): *"A connected graph with $n \ge 5$ vertices
  has the property that every vertex has at most one metamour if and only if its complement equals
  its metamour graph and this graph has maximum degree $1$."*

#### Note
Section 3.3 studies connected graphs in which *every vertex has at most one metamour* (i.e.,
maximum metamour-degree at most $1$).
- In **Theorem 3.9**, the left-hand side writes maximum metamour-degree $= 1$ rather than $\le 1$,
  while the right-hand side includes $K_1$, $K_2$, and $K_n - \mu$ for an arbitrary (possibly
  empty) matching $\mu$ of $K_n$. Taking $n = 3$ and $\mu = \emptyset$ gives $G = K_3$, which is
  connected on $3$ vertices and equals $K_3 - \emptyset$, yet every vertex of $K_3$ has
  metamour-degree $0$, so its maximum metamour-degree is $0 \ne 1$ (and similarly for $K_1$ and
  $K_2$).
- Symmetrically, in **Corollary 3.10**, the left-hand side requires every vertex to have *at most
  one* metamour ($\le 1$), while the right-hand side requires the metamour graph $M = \overline{G}$
  to have maximum degree $= 1$ (reflecting the prose remark at `metamour-graphs.tex:1365–1366`
  grouping empty and non-empty matchings together). For $G = K_5$, $G$ is connected on $5 \ge 5$
  vertices and every vertex has $0 \le 1$ metamours, yet $M = \overline{K_5}$ is edgeless and has
  maximum degree $0 \ne 1$.

#### Formalized resolution and counterexamples (`Papers/arxiv_2005_14121/MaxDegreeOne.lean`)
- **Counterexamples**:
  - `Papers.arxiv_2005_14121.not_literal_thm_max1mm_top_three` (on $G = K_3$, `Fin 3`)
  - `Papers.arxiv_2005_14121.not_literal_cor_max1mm_complement_top_five` (on $G = K_5$, `Fin 5`)
- **Amended theorems**:
  - `Papers.arxiv_2005_14121.maxMetamourDegree_le_one_iff` (characterizing
    `maxMetamourDegree G ≤ 1`, matching the proof in Section 8 and the counting sequence
    $m_{\le 1}(n)$ of Corollary 3.11) and `Papers.arxiv_2005_14121.maxMetamourDegree_eq_one_iff`
    (characterizing `maxMetamourDegree G = 1`, excluding $K_1, K_2$ and requiring $\mu \ne \emptyset$).
  - `Papers.arxiv_2005_14121.forall_metamourDegree_le_one_iff_compl` (with
    `(metamourGraph G).maxDegree ≤ 1`) and
    `Papers.arxiv_2005_14121.maxMetamourDegree_eq_one_iff_compl` (with
    `(metamourGraph G).maxDegree = 1`).

---

### 2. Theorem 3.20 (`metamour-graphs.tex:1757–1819`)

#### Source wording
For a connected graph $G$ with maximum metamour-degree $k$ and metamour graph $M$:
1. Items **(b)** and **(c)** (`metamour-graphs.tex:1766–1781`) case-split on whether the induced
   subgraph $G[V(M_i)]$ is connected for some single connected component $M_i \in \mathcal{C}(M)$,
   and item **(c)** asserts that if no $G[V(M_i)]$ is connected, then $\lvert\mathcal{C}(M)\rvert = 2$.
2. Item **(c)(v)** (`metamour-graphs.tex:1804–1808`) states: *"If two vertices of different
   connected components $G_i$ and $G_j$ of $G^M$ have a common neighbor in $G$, then every vertex
   of $G_i$ is a metamour of every vertex of $G_j$."*
3. Item **(c)(vi)** (`metamour-graphs.tex:1810–1816`) states: *"If a connected component $G_i$ of
   $G^M$ is adjacent in $G$ to another connected component $G_j$ consisting of $k - d$ vertices for
   some $d \ge 0$, then the neighbors (in $G$) of vertices of $G_i$ are in at most $d + 2$
   (including $G_j$) connected components."*

#### Note
1. **Single metamour component vs. metamour-respecting cut in (b)/(c)**: In Section 5
   (`metamour-graphs.tex:2044–2391`), the proof actually partitions $V(G) = V' \sqcup V^\ast$ along a
   non-trivial union of connected components of $M$ (`IsMetamourCut G U`). When
   $\lvert\mathcal{C}(M)\rvert \ge 3$, every single component $G[V(M_i)]$ can be disconnected even
   though $G = \overline{M_1} \nabla \dots \nabla \overline{M_t}$ belongs to the join family: on
   $G = K_{3,3,3} = \overline{C_3} \nabla \overline{C_3} \nabla \overline{C_3}$ ($n = 9$, $k = 2$),
   $G$ is connected and $2$-metamour-regular, $M = C_3 \sqcup C_3 \sqcup C_3$ is disconnected, and
   each $G[V(M_i)] = \overline{C_3}$ is edgeless (disconnected), yet
   $\lvert\mathcal{C}(M)\rvert = 3 \ne 2$ (while the two-component union $V(M_1) \cup V(M_2)$
   induces $K_{3,3}$, which is connected).
2. **Non-adjacency in (c)(v) and self-exclusion in (c)(vi)**: On the exceptional
   $2$-metamour-regular graph $H_{4,4}^a$ ($n = 8$, $k = 2$), which satisfies Theorem 3.20(c):
   - Two distinct connected components $G_1 = \{0, 1\}$ and $G_2 = \{2, 3\}$ of $G^M$ are adjacent
     (hence completely adjacent) in $H_{4,4}^a$, and $0 \in V(G_1)$ and $2 \in V(G_2)$ share the
     common neighbor $1$ in $H_{4,4}^a$, yet $0$ and $2$ are adjacent in $H_{4,4}^a$ and therefore
     not metamours. Item (c)(v) requires $G_i$ and $G_j$ not to be adjacent in $G$
     (`¬SetAdj G C₁.supp C₂.supp`).
   - For $G_2 = \{2, 3\}$ (which has internal edge $\{2, 3\}$ in $H_{4,4}^a$) and adjacent
     component $G_1 = \{0, 1\}$ of size $2 = 2 - 0$ ($d = 0$), vertices of $G_2$ have neighbors in
     $G_1$, in $\{4, 5\}$, and (via the internal edge $\{2, 3\}$) in $G_2$ itself — three
     components of $G^M$ in total unless $G_2$ itself is excluded (`C ≠ C₁`, i.e., counting *other*
     connected components of $G^M$ adjacent to $G_i$).

#### Formalized resolution and counterexamples (`Papers/arxiv_2005_14121/ComponentTrichotomy.lean`, `Papers/arxiv_2005_14121/TwoRegular.lean`)
- **Counterexamples**:
  - `Papers.arxiv_2005_14121.not_literal_thm_kmmr_single_component_three_three_three` (on
    $K_{3,3,3} = \mathrm{cycleComplJoin}\;![3, 3, 3]$ in `TwoRegular.lean`)
  - `Papers.arxiv_2005_14121.not_literal_thm_kmmr_adj_common_neighbor_graphH44a` (on $H_{4,4}^a$
    in `TwoRegular.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2005_14121.metamourGraph_component_trichotomy` and
    `Papers.arxiv_2005_14121.metamourGraph_eq_compl_trichotomy` (formulating the split in (b)/(c)
    via `IsMetamourCut G U`, together with the equivalence
    `two_components_and_forall_not_connected_iff_forall_isMetamourCut` when
    $\lvert\mathcal{C}(M)\rvert = 2$),
  - `Papers.arxiv_2005_14121.componentCutGraph_isMetamour_of_common_neighbor` (with
    `¬SetAdj G C₁.supp C₂.supp`), and
  - `Papers.arxiv_2005_14121.componentCutGraph_card_setAdj_le` (counting components `C ≠ C₁`
    satisfying `SetAdj G C₁.supp C.supp`).

---

### 3. Proposition 9.7 (`metamour-graphs.tex:5454–5478`)

#### Source wording
*"Let $G$ be a connected $2$-metamour-regular graph with $n$ vertices. Suppose statement (c) of
Theorem 3.20 is satisfied. Then $n \ge 6$ and one of (a) $G = C_n$ and $n$ is even, or (b)
$G \in \{H_{4,4}^a, H_{4,4}^b, H_{4,4}^c, H_{4,3}^a, H_{4,3}^b, H_{4,3}^c, H_{4,3}^d, H_{3,3}^a,
H_{3,3}^b, H_{3,3}^c, H_{3,3}^d, H_{3,3}^e\}$ holds."*

#### Note
Within the proof of Proposition 9.7 itself, Claims C (`metamour-graphs.tex:5603`), G
(`metamour-graphs.tex:5886`), and I (`metamour-graphs.tex:6027`) explicitly derive the three
two-component cycle-complement joins $\overline{C_4} \nabla \overline{C_4}$,
$\overline{C_4} \nabla \overline{C_3}$, and $\overline{C_3} \nabla \overline{C_3}$ ($K_{3,3}$),
each of which has a disconnected metamour graph with two components ($C_4 \sqcup C_4$,
$C_4 \sqcup C_3$, $C_3 \sqcup C_3$) whose vertex sets induce disconnected subgraphs
($\overline{C_4}$ and $\overline{C_3}$) in $G$, so every metamour-respecting cut induces a
disconnected subgraph. Those three graphs are omitted from the displayed conclusion of Proposition
9.7 (though they belong to family (a) of the main Theorem 3.13, so Theorem 3.13 itself is
unaffected). In particular, $G = K_{3,3} = \overline{C_3} \nabla \overline{C_3}$ is connected and
$2$-metamour-regular on $6$ vertices and satisfies all hypotheses of Theorem 3.20(c), yet is
isomorphic neither to $C_6$ nor to any of the $17$ exceptional graphs.

#### Formalized resolution and counterexample (`Papers/arxiv_2005_14121/DisconnectedMetamour.lean`)
- **Counterexample**:
  - `Papers.arxiv_2005_14121.not_literal_pro_2mmr_metamour_graph_not_cn_cycleComplJoin_three_three`
    (on $K_{3,3} = \mathrm{cycleComplJoin}\;![3, 3]$)
- **Amended theorems**:
  - `Papers.arxiv_2005_14121.disconnected_metamourGraph_cut_classification` and
    `Papers.arxiv_2005_14121.disconnected_metamourGraph_two_components_classification`
    (including `cycleComplJoin ![4, 4]`, `cycleComplJoin ![4, 3]`, and `cycleComplJoin ![3, 3]`),
  - `Papers.arxiv_2005_14121.disconnected_metamourGraph_ne_compl_classification` (showing that
    excluding $M = \overline{G}$, i.e. `metamourGraph G ≠ Gᶜ`, yields precisely the even cycles
    and the $12$ disconnected-metamour exceptional graphs).

## Source & Attribution

- **Title**: *A characterization of graphs with regular distance-$2$ graphs*
- **Author(s)**: Elisabeth Gaar, Daniel Krenn
- **Copyright**: Copyright © 2020 Elisabeth Gaar, Daniel Krenn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.14121 (`arXiv:2005.14121`, `arXiv:2005.14121v6`); DOI: https://doi.org/10.1016/j.dam.2022.09.020; *Discrete Applied Mathematics*, Volume 324, 15 January 2023, Pages 181–218
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a simple graph $G = (V, E)$, two vertices are *metamours* if they lie at distance $2$ in $G$
(equivalently, they are distinct, non-adjacent, and share at least one common neighbor). The
*metamour graph* (distance-$2$ graph) $M = G_2$ has vertex set $V$ and edges between metamours, and
$G$ is *$k$-metamour-regular* if $M$ is $k$-regular.

This formalization covers all definitions, observations, lemmas, propositions, theorems,
corollaries, remarks, exceptional graphs, and unlabeled counting sequences in Sections 2–9 of the
paper (Section 10 consists of open problems for $k \ge 3$ and random graph models):

- **Foundations and joins (Sections 2 & 4)**: metamours and `metamourGraph G := G.distGraph 2` on
  Mathlib's `SimpleGraph V`, metamour-degree, $k$-metamour-regularity, graph joins and cycle
  complement joins (`componentComplJoin`, `cycleComplJoin`), component-cut graphs
  (`componentCutGraph`), diameter/degree/join equivalences for $M = \overline{G}$ (Propositions
  2.6, 2.10, 2.12, 2.13), and unlabeled isomorphism-class counting carriers (`UnlabeledGraph n`).
- **$0$- and $1$-metamour-regular graphs and maximum metamour-degree $\le 1$ (Sections 3.1–3.3 &
  6–8)**: complete-graph characterization of connected $0$-metamour-regular graphs (Theorem 3.1),
  partition bijection $m'_{=0}(n) = p(n)$, and displayed sequence for $1 \le n \le 15$
  (Corollaries 3.2–3.3); $P_4$ and $K_{2m} - \mu$ (perfect matching $\mu$) characterization of
  connected $1$-metamour-regular graphs (Proposition 3.4, Theorem 3.5, Corollary 3.6), closed
  formulas for $m_{=1}(n)$ (Corollary 3.7), Euler-transform sequence $m'_{=1}(2n)$ for
  $1 \le n \le 18$, and unlabeled bijection equating $m'_{=1}(2n)$ to the total multiplicity of
  part $2$ across all integer partitions of $n + 2$ with parts $\ge 2$ (Corollary 3.8);
  characterizations, counting formula $m_{\le 1}(n) = \lfloor n/2 \rfloor + 1$ ($n \ge 5$), and
  Euler-transform sequence $m'_{\le 1}(n)$ for $1 \le n \le 13$ for graphs with maximum
  metamour-degree at most $1$ (Theorem 3.9, Corollaries 3.10–3.11).
- **General $k$-metamour-regular structure (Sections 3.5 & 5)**: generic construction
  $G = \overline{M_1} \nabla \dots \nabla \overline{M_t}$ (Proposition 3.19), metamour-respecting
  cut trichotomy and structural properties of $G^M$ when $M$ has two components (Theorem 3.20), and
  join consequence for $\lvert\mathcal{C}(M)\rvert \ge 3$ (Corollary 3.21).
- **Complete characterization and enumeration of $2$-metamour-regular graphs (Sections 3.4 & 9,
  Figures 3.2–3.6)**:
  - All $17$ exceptional connected $2$-metamour-regular graphs of orders $6$, $7$, and $8$
    ($H_6^{a..c}$, $H_{3,3}^{a..e}$, $H_7^{a,b}$, $H_{4,3}^{a..d}$, $H_{4,4}^{a..c}$), their
    connectivity, $2$-metamour-regularity, diameter, and pairwise non-isomorphism.
  - Connected-metamour analysis (Section 9.1): non-Hamiltonian longest-cycle analysis yielding
    $H_6^a, H_6^b, H_7^a$ (Lemma 9.1), Hamiltonian fellow/opponent analysis yielding $H_7^b$ when
    an intermediate degree $3 \le \deg_G(v) \le n - 4$ occurs (Lemma 9.2), uniform extreme degrees
    $n - 3$ and $2$ (Lemmas 9.3–9.4), mixed degrees $\{2, n - 3\}$ yielding $C_5$ or $H_6^c$
    (Lemma 9.5), and the connected-metamour classification (Proposition 9.6).
  - Disconnected-metamour two-component analysis (Section 9.2, Proposition 9.7) yielding even
    cycles $C_n$, the $12$ disconnected-metamour exceptional graphs, and the two-component joins
    $\overline{C_4} \nabla \overline{C_4}$, $\overline{C_4} \nabla \overline{C_3}$,
    $\overline{C_3} \nabla \overline{C_3}$.
  - Main Theorem 3.13 (`isMetamourRegular_two_iff`), Remark 3.14, Corollaries 3.15–3.17 (for
    $n \ge 9$, connected $2$-metamour-regularity is equivalent to being $2$-regular or
    $(n - 3)$-regular), Corollary 3.18 ($m_{=2}(n) = p_3(n) + 1$ for $n \ge 9$ and exact values for
    $1 \le n \le 20$), and the Euler-transform unlabeled sequence $m'_{=2}(n)$ for
    $1 \le n \le 18$.

Minor statement discrepancies in Theorem 3.9, Corollary 3.10, Theorem 3.20, and Proposition 9.7
(none affecting the main $2$-metamour-regular Theorem 3.13) are documented with explicit
counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2005_14121/Defs.lean`](Papers/arxiv_2005_14121/Defs.lean): metamours (`IsMetamour`, `metamourGraph`),
  metamour-degree (`metamourDegree`, `maxMetamourDegree`, `IsMetamourRegular`), edge matchings via
  `SimpleGraph.IsMatchingSet` and `IsPerfectEdgeMatching`, joins of complements
  (`componentComplJoin`, `cycleComplJoin`), `componentCutGraph`, foundational equivalences
  (Sections 2 & 4), and unlabeled graph counting definitions (`UnlabeledGraph`,
  `countConnectedMetamourRegular`, `countMetamourRegular`, `countConnectedAtMostOneMetamour`,
  `countAtMostOneMetamour`).
- [`Papers/arxiv_2005_14121/ExceptionalGraphs.lean`](Papers/arxiv_2005_14121/ExceptionalGraphs.lean): definitions and
  structural/isomorphism invariants of all $17$ exceptional $2$-metamour-regular graphs
  (`IsExceptionalTwoMetamourGraph`, `exceptionalClasses6`, `exceptionalClasses7`,
  `exceptionalClasses8`).
- [`Papers/arxiv_2005_14121/OneRegular.lean`](Papers/arxiv_2005_14121/OneRegular.lean): $0$-metamour-regular and
  $1$-metamour-regular characterizations and unlabeled counting bijections (Sections 3.1, 3.2, 6,
  and 7).
- [`Papers/arxiv_2005_14121/MaxDegreeOne.lean`](Papers/arxiv_2005_14121/MaxDegreeOne.lean): characterizations, complement
  criteria, counterexamples, and unlabeled enumeration for connected graphs with maximum
  metamour-degree at most $1$ (Sections 3.3 and 8).
- [`Papers/arxiv_2005_14121/ComponentTrichotomy.lean`](Papers/arxiv_2005_14121/ComponentTrichotomy.lean): cycle-component
  characterization of $2$-metamour-regularity, generic complement-join construction, metamour-cut
  trichotomy, and component-cut graph structure (Sections 3.4, 3.5, and 5).
- [`Papers/arxiv_2005_14121/NonHamiltonianCycle.lean`](Papers/arxiv_2005_14121/NonHamiltonianCycle.lean): longest-cycle
  analysis for non-Hamiltonian connected $2$-metamour-regular graphs with connected metamour graph
  (Section 9.1, Lemma 9.1: `nonHamiltonian_metamourGraph_cycle_iso`).
- [`Papers/arxiv_2005_14121/HamiltonianFellows.lean`](Papers/arxiv_2005_14121/HamiltonianFellows.lean): fellow/opponent
  decomposition along a Hamiltonian metamour cycle and classification of graphs with an
  intermediate vertex degree $3 \le \deg_G(v) \le n - 4$ as $H_7^b$ (Section 9.1, Lemma 9.2:
  `hamiltonian_intermediate_degree_iso_graphH7b`).
- [`Papers/arxiv_2005_14121/HamiltonianDegrees.lean`](Papers/arxiv_2005_14121/HamiltonianDegrees.lean): uniform and mixed
  extreme degrees $\{2, n - 3\}$, tree exclusion, and full connected-metamour classification
  (Section 9.1, Lemmas 9.3–9.5 and Proposition 9.6:
  `connected_metamourGraph_two_regular_classification`).
- [`Papers/arxiv_2005_14121/DisconnectedMetamour.lean`](Papers/arxiv_2005_14121/DisconnectedMetamour.lean): case analysis
  of disconnected two-component metamour graphs via $G^M$ configurations (Section 9.2, Proposition
  9.7: `disconnected_metamourGraph_cut_classification`,
  `disconnected_metamourGraph_ne_compl_classification`).
- [`Papers/arxiv_2005_14121/TwoRegular.lean`](Papers/arxiv_2005_14121/TwoRegular.lean): main Theorem 3.13
  (`isMetamourRegular_two_iff`), Remark 3.14, Corollaries 3.15–3.17
  (`isMetamourRegular_two_iff_of_nine_le`, `isMetamourRegular_two_iff_isRegularOfDegree_of_nine_le`,
  `metamourGraph_lt_compl_two_regular_tfae`), and Theorem 3.20 counterexamples (Sections 3.4 and
  9.3).
- [`Papers/arxiv_2005_14121/TwoRegularCounting.lean`](Papers/arxiv_2005_14121/TwoRegularCounting.lean): integer partitions
  with parts $\ge 3$ (`countPartitionsAtLeastThree`), `cycleComplJoin` isomorphism classification
  (`nonempty_cycleComplJoin_iso_iff`), and Corollary 3.18
  (`countConnectedMetamourRegular_two_of_nine_le`, `countConnectedMetamourRegular_two_table`).
- [`Papers/arxiv_2005_14121/EulerTables.lean`](Papers/arxiv_2005_14121/EulerTables.lean): component-multiset Euler-transform
  bijections, general Euler-transform identities, and display tables for $m'_{=0}(n)$,
  $m'_{=1}(2n)$, $m'_{\le 1}(n)$, and $m'_{=2}(n)$ (`countMetamourRegular_eq_eulerTransform`,
  `countMetamourRegular_one_two_mul_eq_eulerTransform`, `countAtMostOneMetamour_eq_eulerTransform`,
  `countMetamourRegular_zero_table`, `countMetamourRegular_one_two_mul_table`,
  `countAtMostOneMetamour_table`, `countMetamourRegular_two_table`).
