# Minimal Prime Graphs of Finite Solvable Groups (`arXiv:2011.10403`)

## Formalization Notes

All items below refer to the compiled LaTeX source `Graph_Theory.tex` of `arXiv:2011.10403v1` (submitted 2020-11-20). Each item is paired with a compiling Lean 4 counterexample on genuine finite simple graphs in `Papers/arxiv_2011_10403/Errata.lean` and a sharp amended theorem in the corresponding section module.

### 1. Lemma 2.4 (`Graph_Theory.tex:369–371`)

- **Compiled statement**: "Let $\Gamma$ be a MCPG with $n$ vertices. Then for any subgraph $\Lambda$ which satisfies (i), (ii), **or** (iii) on $n$ vertices, $\Lambda = \Gamma$."
- **Note**: The connective "or" in the statement is a typographical slip for "and" (as confirmed by the accompanying remark on minimality in the poset of connected prime graphs and the proof on lines 373–376). Under literal disjunction, the edgeless spanning subgraph $\Lambda = \bot$ of $\Gamma = B_{1,1} = K_2$ satisfies both (ii) ($\overline{\Lambda} = K_2$ is triangle-free) and (iii) ($\overline{\Lambda}$ is $3$-colorable), yet $\Lambda \ne \Gamma$.
- **Lean counterexample**: `Papers.arxiv_2011_10403.counterexample_lemma_2_4_disjunction` (`Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2011_10403.eq_of_le_of_isMCPG` (`MinimalPrimeGraphs.lean`), requiring conjunction of (i), (ii), and (iii).

### 2. Theorem 3.6(3) (`Graph_Theory.tex:505–513, 519`)

- **Compiled statement**: Item (3) states $\mathcal{C} \to \mathcal{G}$, and the following paragraph (line 519) deduces that "any MCPG can be used to generate a graph in $\mathcal{G}$."
- **Note**: Every minimal prime graph has chromatic number $3$ in its complement (and contains an induced $5$-cycle), hence has at least $5$ vertices. Consequently, $B_{1,1} \in \mathcal{C}$ (2 vertices) and $B_{2,1} \in \mathcal{C}$ (3 vertices) cannot generate any graph in $\mathcal{G}$ (which would have 3 or 4 vertices). As already noted in Lemma 3.4 (line 451) and line 486, the universal generation statement $\Gamma \in \mathcal{C} \implies \exists \Gamma^* \in \mathcal{G}$ holds precisely when $|V(\Gamma)| \ge 4$ (equivalently, $B_{m,n}$ with $m \ge n \ge 2$).
- **Lean counterexamples**: `Papers.arxiv_2011_10403.counterexample_theorem_3_6_bridge_one_one` and `Papers.arxiv_2011_10403.counterexample_theorem_3_6_bridge_two_one` (`Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2011_10403.generation_classification` (and `exists_isMCPGBridge_generates_isMPG` for the existential reading) in `Generation.lean`.

### 3. Lemma 4.6 (`Graph_Theory.tex:637–639`) and Theorem 4.7(iii) (`Graph_Theory.tex:648–656`)

- **Compiled statement**: For a connected prime graph $\Gamma$, $\mathrm{diam}(\Gamma) = 3$ if and only if every sequence of edge removals from $\Gamma$ to an MCPG ends in a complete bridge graph.
- **Note**: The forward implication ($\Rightarrow$) holds (and is the direction proved on lines 640–644), but the converse ($\Leftarrow$) fails. In addition to small graphs on $2, 3, 4$ vertices (where no minimal prime graph exists), consider the $5$-vertex connected non-complete solvable prime graph $\Gamma$ obtained from $B_{3,2}$ by adding one extra edge at a bridge vertex (equivalently, a universal vertex `0` joined to two disjoint edges `1–2` and `3–4`, so $\overline{\Gamma} = C_4 \sqcup \{0\}$). Since `0` is universal and `1 ≁ 3`, $\mathrm{diam}(\Gamma) = 2 \ne 3$; yet every triangle-free supergraph of $C_4 \sqcup \{0\}$ remains $2$-colorable, so no spanning subgraph of $\Gamma$ is a minimal prime graph and every MCPG spanning subgraph of $\Gamma$ belongs to $\mathcal{C}$.
- **Lean counterexample**: `Papers.arxiv_2011_10403.counterexample_lemma_4_6_converse` on `diameterTwoCounterexample` (`Errata.lean`).
- **Amended theorems**: `Papers.arxiv_2011_10403.forall_isMCPG_le_isMCPGBridge_of_ediam_eq_three` (valid forward direction), `ediam_eq_three_iff_of_connected_prime`, and `diameter_classification` (`Diameter.lean`), characterizing $\mathrm{diam}(\Gamma) = 3$ sharply via `HasDiameterThreeCliqueBipartition` (a bipartition into two cliques each containing a vertex non-adjacent to the opposite clique).

### 4. Theorem 5.4 (`Graph_Theory.tex:785–787`)

- **Compiled statement**: "Let $\Gamma$ be a solvable group prime graph. Then $\Gamma$ is not Hamiltonian if and only if it is disconnected with 2 complete components, or contains a complete bridge graph and any extra edges share the same bridge vertex."
- **Note**: The converse fails on the complete graph $K_3$ (a solvable prime graph on $3$ vertices): $K_3$ contains the spanning complete bridge graph $B_{2,1} \in \mathcal{C}$, and its unique extra edge shares the degree-$1$ bridge vertex of $B_{2,1}$, yet $K_3$ is Hamiltonian. More generally, when one clique of $B_{m,n}$ has size $n = 1$, adding an edge incident to that singleton bridge vertex does not preserve a cut-vertex and yields a Hamiltonian cycle. The equivalence holds cleanly on all graphs with $|V(\Gamma)| \ge 4$, and for all $|V(\Gamma)| \ge 2$ when the $2$- and $3$-vertex cases $B_{1,1}$ and $B_{2,1}$ (with no extra edges) are separated from $B_{m,n}$ with $m \ge n \ge 2$.
- **Lean counterexample**: `Papers.arxiv_2011_10403.counterexample_theorem_5_4_complete_three` (`Errata.lean`).
- **Amended theorems**: `Papers.arxiv_2011_10403.not_isHamiltonian_iff_of_isSolvablePrimeGraph` (all $|V| \ge 2$) and `not_isHamiltonian_iff_of_isSolvablePrimeGraph_four_le` ($|V| \ge 4$) in `Hamiltonian.lean`.

### 5. Figure 6 (`Graph_Theory.tex:842–869`)

- **Compiled diagram & caption**: Figure 6 draws an $8$-vertex, $14$-edge graph with edge list `{n1/n2, n2/n3, n3/n4, n4/n5, n5/n1, n4/n6, n5/n6, n3/n6, n2/n7, n3/n7, n4/n7, n5/n7, n2/n8, n3/n8}` and caption *"A non-reseminant minimal prime graph, on 8 vertices."*
- **Note**: The prose at line 840 correctly states that an $8$-vertex non-reseminant minimal prime graph exists (e.g., the complement of the $8$-vertex Wagner graph, which has $16$ edges and is $4$-regular). However, the literal TikZ edge list in Figure 6 has only $14$ edges and omits all edges among the four vertices `{n1, n6, n7, n8}`, which therefore form a $4$-clique in the complement. Consequently, the depicted graph is neither triangle-free nor $3$-colorable in its complement, so it is not a solvable prime graph and not a minimal prime graph.
- **Lean verification**: `Papers.arxiv_2011_10403.figureSixGraph` and `counterexample_figure_6_not_solvablePrimeGraph` (`Errata.lean`) verify that the $14$-edge Figure 6 graph contains the complement $4$-clique `{n1, n6, n7, n8}` and fails `IsSolvablePrimeGraph` and `IsMPG`.
- **Valid witness**: `Papers.arxiv_2011_10403.wagnerComplGraph` (`isMPG_wagnerComplGraph`, `isBaseGraph_wagnerComplGraph`, `not_isReseminant_wagnerComplGraph` in `Reseminant.lean`) provides a valid $8$-vertex non-reseminant minimal prime graph.

### 6. Section 7 floor-formula vertex-count indexing (`Graph_Theory.tex:974–979`)

- **Compiled statement**: Line 974 cites Corollary 7.7 and lines 975–978 state that $\lfloor n^4 / 240 + n^3 / 24 + 5 n^2 / 24 + (n / 16)(-1)^n + 25 n / 48 \rfloor + 1$ counts the number of reseminant graphs "on $n$ vertices."
- **Note**: The formula is equivalent to Corollary 7.8 (rather than Corollary 7.7) and uses the same index $n$ as Corollary 7.8, namely the number of duplicated vertices, so it counts reseminant graphs on $n + 5$ vertices rather than $n$ vertices. For example, at $n = 5$ the formula evaluates to $16$ (the number of reseminant graphs on $10$ vertices), whereas on $5$ vertices there is only $1$ reseminant graph ($C_5$).
- **Lean verification**: `Papers.arxiv_2011_10403.counterexample_kolenbrander_indexing` (`Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2011_10403.card_reseminantIsoClass_eq_floor` (`ReseminantCount.lean`), proving the identity for `ReseminantIsoClass (cycleGraph 5) n` ($n + 5$ vertices) for all $n \in \mathbb{N}$.

### 7. Corollaries 8.2 and 8.3 (`Graph_Theory.tex:1010–1024`)

- **Compiled statements**:
  - Corollary 8.2: $|\tilde{\mathcal{G}}_k \setminus \mathcal{G}_k| = \lfloor \frac{k-1}{2} \rfloor$.
  - Corollary 8.3: $|\hat{\mathcal{G}}_k \setminus \mathcal{G}_k| = \lfloor \frac{k-1}{2} \rfloor - 1$ for $k > 3$, and $\lfloor \frac{k-1}{2} \rfloor$ for $k \le 3$.
- **Note**: The proof of Corollary 8.2 (line 1014) restricts to pairs $(a, b)$ with $a + b = k$ and $a \ne b$, inadvertently omitting equal-component graphs $K_{k/2} \sqcup K_{k/2}$ when $k$ is even (and similarly omitting $B_{k/2, k/2}$ in Corollary 8.3, as well as $B_{1,1}$ at $k = 2$). For example, at $k = 2$, $K_1 \sqcup K_1 \in \tilde{\mathcal{G}}_2 \setminus \mathcal{G}_2$ and $B_{1,1} \in \hat{\mathcal{G}}_2 \setminus \mathcal{G}_2$ give count $1 \ne 0 = \lfloor 1/2 \rfloor$; at $k = 4$, $\{K_3 \sqcup K_1, K_2 \sqcup K_2\}$ gives $|\tilde{\mathcal{G}}_4 \setminus \mathcal{G}_4| = 2 \ne 1 = \lfloor 3/2 \rfloor$, and $\{B_{2,2}\}$ gives $|\hat{\mathcal{G}}_4 \setminus \mathcal{G}_4| = 1 \ne 0 = \lfloor 3/2 \rfloor - 1$. Both formulas undercount by $1$ for every even $k \ge 2$.
- **Lean counterexamples**: `Papers.arxiv_2011_10403.counterexample_corollary_8_2_even` and `Papers.arxiv_2011_10403.counterexample_corollary_8_3_even` (`Errata.lean`).
- **Amended theorems**: `Papers.arxiv_2011_10403.card_pdmpgDiffMPGClass` ($|\tilde{\mathcal{G}}_k \setminus \mathcal{G}_k| = \lfloor k / 2 \rfloor$), `card_mcpgDiffMPGClass_of_two_or_three` ($1$ for $k \in \{2, 3\}$), and `card_mcpgDiffMPGClass_of_four_le` ($\lfloor k / 2 \rfloor - 1$ for $k \ge 4$) in `Asymptotics.lean`.

## Source & Attribution

- **Title**: *Minimal Prime Graphs of Finite Solvable Groups*
- **Author(s)**: Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, Dawei Shen
- **Copyright**: Copyright © 2020 Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, Dawei Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10403v1 (`arXiv:2011.10403v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization verifies all compiled definitions, lemmas, propositions, theorems, corollaries, examples, remarks, and the open conjecture statement of `arXiv:2011.10403` (`Graph_Theory.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or megatheorems.

Following the paper's purely graph-theoretic framework (motivated by the theorem of Gruber, Keller, Lewis, Naughton, and Strasser, *J. Algebra* 442 (2015), 397–422, characterizing prime graphs of finite solvable groups as finite simple graphs whose complements are triangle-free and $3$-colorable), Sections 2–8 are formalized on Mathlib's `SimpleGraph` using `IsSolvablePrimeGraph G := Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3`. External graph-theoretic facts cited from Gruber et al. (2015) and Lucido (1999) — namely vertex-duplication preservation of minimal prime graphs, chromatic number $3$ of minimal prime graph complements, existence of an induced $5$-cycle in every minimal prime graph, and the diameter bound $\mathrm{diam}(\Gamma) \le 3$ — are proved directly in Lean under standard Lean axioms. In Section 9, Maslova's Conjecture is stated directly on the Gruenberg–Kegel prime graph `Monoid.primeGraph` and `Group.IsSolvable` via `Group.MaslovaConjecture` (`PaperLib.GroupTheory.Order.MaslovaConjecture`).

Seven compiled-source discrepancies (in Lemma 2.4, Theorem 3.6(3), Lemma 4.6 / Theorem 4.7(iii), Theorem 5.4, Figure 6, the Section 7 floor-formula vertex-count indexing, and Corollaries 8.2–8.3) are documented in `## Formalization Notes`, accompanied by compiling Lean counterexamples in `Errata.lean` and sharp amended theorems or valid witnesses in the corresponding modules.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module (`Papers.arxiv_2011_10403`) |
|:--- |:--- |:--- |
| Sections 2, 3, 8 (Definitions) | Solvable prime graphs, MCPGs ($\hat{\mathcal{G}}$), MPGs ($\mathcal{G}$), complete bridge graphs $B_{m,n}$ ($\mathcal{C}$), PDMPGs ($\tilde{\mathcal{G}}$), maximal triangle-free $3$-colorable graphs ($\mathcal{H}$), generation, duplication | `Defs.lean` |
| Section 2 & Section 8 (Core) | Lemmas 2.1, 2.2, 2.4; Theorem 2.3 ($\hat{\mathcal{G}} \setminus \mathcal{G} = \mathcal{C}$); Corollary 2.5; Proposition 8.4; Lemmas 8.5, 8.6; Theorem 8.7; induced $C_5$ theorem | `MinimalPrimeGraphs.lean` |
| Section 3 | Lemmas 3.1, 3.2, 3.4, 3.5; Corollary 3.3; Theorem 3.6 (generation between $\mathcal{G}$ and $\mathcal{C}$) | `Generation.lean` |
| Section 4 | Proposition 4.1; Lemmas 4.2, 4.5, 4.6; Theorems 4.3, 4.7; Corollary 4.4 (diameter bounds and classification) | `Diameter.lean` |
| Section 5 | Propositions 5.1, 5.2 (Hamiltonian path count $(m-1)!(n-1)!$ on $B_{m,n}$); Theorems 5.3, 5.4 (Hamiltonicity of MPGs and non-Hamiltonian classification) | `Hamiltonian.lean` |
| Section 6 | Lemmas 6.1, 6.2; Theorem 6.3 (self-complementary MCPGs are $B_{2,2}$ and $C_5$) | `SelfComplementary.lean` |
| Section 7 (Structure) | Twins, clusters, base graphs, Example 7.1 ($C_5$ and $D_{10}$), Proposition 7.2, Lemmas 7.3–7.5, Theorem 7.6, Corollary 7.7, $8$-vertex non-reseminant MPG | `Reseminant.lean` |
| Section 7 (Enumeration) | Corollary 7.8 (Cauchy–Frobenius count of reseminant graphs on $n + 5$ vertices) and equivalence with the Kolenbrander–Stroud–Wu floor formula | `ReseminantCount.lean` |
| Sections 8 & 9 | Lemma 8.1; Corollaries 8.2, 8.3; Remark (Grötzsch and $12$-vertex witnesses); Lemma 8.8 ($2^{n^2/8 + o(n^2)}$ lower bound); Maslova's Conjecture | `Asymptotics.lean`, `PaperLib/GroupTheory/Order/MaslovaConjecture.lean` |
| Formalization notes & Witnesses | Compiling counterexamples for `## Formalization Notes` and joint intended-domain non-vacuity checks | `Errata.lean` |

## Shared Canonical Declarations

- `PaperLib.GroupTheory.Order.MaslovaConjecture` (`Group.MaslovaConjecture`): canonical universe-polymorphic predicate for Maslova's Conjecture on `Monoid.primeGraph` and `Group.IsSolvable`.
- Reused upstream carriers: `SimpleGraph`, `SimpleGraph.Iso.compl`, `SimpleGraph.closedNeighborSet`, `SimpleGraph.ediam`, `SimpleGraph.IsHamiltonian`, `SimpleGraph.HasHamiltonianPath`, `SimpleGraph.IsSelfComplementary`, `SimpleGraph.grotzschGraph`, `SimpleGraph.isBipartite_iff_forall_isCycle_even`, `Monoid.primeGraph`, and `DihedralGroup 5`.
