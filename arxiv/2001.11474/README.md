# Formalization of `arxiv-2001.11474`: *On the Ramsey–Turán Density of Triangles*

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization using strictly standard Lean axioms of:

> Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, *On the Ramsey–Turán density of triangles* (`arXiv:2001.11474v2`, `main.tex`).

## Formalization Notes

Source paper: Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, *On the Ramsey–Turán density of triangles* (`arXiv:2001.11474v2`, `main.tex`).

### 1. Boundary Emptiness of $\mathcal{E}(n, s)$ at $(n, s) = (3, 1)$ in Lemma 2.9

1. **Exact source location**: Lemma 2.9 (Eq. (2.1)), `main.tex`, lines 1160–1169 (with proof on lines 1171–1188):
   > Given two integers $n \ge 0$ and $s \in \bigl[\frac{1}{3} n, \frac{1}{2} n\bigr]$, there exists a graph $G \in \mathcal{E}(n, s)$ containing two disjoint independent sets $A$ and $B$ of size $\lvert A \rvert = \lvert B \rvert = s$ having subsets $A' \subseteq B$ and $B' \subseteq A$ with $\lvert A' \rvert = \lvert B' \rvert = 3s - n$ and $K(A', A) \cup K(B', B) \subseteq E(G)$.

2. **Mathematical counterexample**: Take $(n, s) = (3, 1)$. Then $n = 3 \ge 0$ and $s = 1 \in \bigl[\frac{1}{3} \cdot 3, \frac{1}{2} \cdot 3\bigr] = \bigl[1, \frac{3}{2}\bigr]$, so $(3, 1)$ satisfies every stated hypothesis of Lemma 2.9. However, by Ramsey's base identity $R(3, 2) = 3$, every $3$-vertex graph either contains a triangle ($K_3$) or has an independent set of size at least $2$: if any two vertices are non-adjacent they form an independent $2$-set, whereas if all $\binom{3}{2} = 3$ pairs are adjacent the graph is $K_3$. Consequently, no triangle-free graph on $3$ vertices has independence number $\alpha(G) \le 1$, so the extremal family $\mathcal{E}(n, s)$ (defined on `main.tex` lines 394–400 as the triangle-free $n$-vertex graphs with $\alpha(G) \le s$ attaining $\mathrm{ex}_3(n, s)$) is empty at $(n, s) = (3, 1)$. (Similarly, at $(n, s) = (6, 2)$ on the lower endpoint $s = \frac{1}{3} n$, $R(3, 3) = 6$ forces $\mathcal{E}(6, 2) = \emptyset$.) The paper's proof on line 1172 begins with *"Let $G' \in \mathcal{E}(n, s)$ and"*, tacitly assuming $\mathcal{E}(n, s) \neq \emptyset$. By contrast, for $n = 0$ ($s = 0$) and for every $s \in \bigl(\frac{1}{3} n, \frac{1}{2} n\bigr]$, triangle-free blow-ups of the Andrásfai graphs $\Gamma_k$ (Fact 1.5, for $s < \frac{1}{2} n$) and balanced complete bipartite graphs (for $s = \frac{1}{2} n$) witness $\mathcal{E}(n, s) \neq \emptyset$ unconditionally. Both downstream applications of Lemma 2.9 in the paper — Theorem 1.1 (`main.tex` line 1241, where $\frac{2}{5} n \le s \le \frac{1}{2} n$, plus $n = s = 0$) and Theorem 3.9 (`main.tex` line 1647, where $\frac{1}{3} n < \frac{3}{8} n < s < \frac{2}{5} n < \frac{1}{2} n$) — lie outside the degenerate boundary, so all subsequent theorems in the paper remain unaffected.

3. **Lean 4 counterexample and formalization**: Committed in `Papers/arxiv_2001_11474/StrengthenedAndrasfai.lean` as `Papers.arxiv_2001_11474.not_exists_isRamseyTuranExtremal_symmetrized_cores_three_one` (lines 117–133), which proves simultaneously that $(1 : \mathbb{R}) \in \bigl[\frac{1}{3} \cdot \lvert \mathrm{Fin}\, 3 \rvert, \frac{1}{2} \cdot \lvert \mathrm{Fin}\, 3 \rvert\bigr]$ and that no extremal graph $G \in \mathcal{E}(3, 1)$ with the claimed sets $A, B, A', B'$ exists (building on `SimpleGraph.not_exists_cliqueFree_three_indepNum_le_one_fin_three` in `PaperLib/Combinatorics/RamseyTuran/Defs.lean` and `SimpleGraph.not_exists_isRamseyTuranExtremal_three_fin_three_one` in `PaperLib/Combinatorics/RamseyTuran/Extremal.lean`).

4. **Sharp amended theorems**: Committed in `Papers/arxiv_2001_11474/StrengthenedAndrasfai.lean`:
   * `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Icc` (lines 139–160): proves the exact closed-interval conclusion for all finite vertex types $V$ and all $s \in \bigl[\frac{1}{3} n, \frac{1}{2} n\bigr]$ under the sharp necessary and sufficient admissibility condition `(hne : ∃ G₀ : SimpleGraph V, G₀.CliqueFree 3 ∧ G₀.indepNum ≤ s)`.
   * `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Ioc` (lines 166–185): proves the unconditional existential conclusion for all finite vertex types $V$ and all $s \in \bigl(\frac{1}{3} n, \frac{1}{2} n\bigr]$ with no extra hypotheses (used in the proof of Theorem 3.9, with the $n = s = 0$ case handled separately in Theorem 1.1).

## Source & Attribution

- **Title**: *On the Ramsey-Turán density of triangles*
- **Author(s)**: Tomasz Łuczak, Joanna Polcyn, Christian Reiher
- **Copyright**: Copyright © 2020 Tomasz Łuczak, Joanna Polcyn, Christian Reiher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.11474 (`arXiv:2001.11474v2`); DOI: https://doi.org/10.1007/s00493-021-4340-0; Combinatorica 42 (2022) no.1, 115-136
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For integers $n \ge s \ge 0$, let $\mathrm{ex}_3(n, s)$ (`SimpleGraph.ramseyTuranNumber 3 n s`) denote the maximum number of edges in an $n$-vertex triangle-free simple graph $G$ with independence number $\alpha(G) \le s$, and for $\alpha \in [0, 1]$ let
$$f_3(\alpha) = \lim_{n \to \infty} \binom{n}{2}^{-1} \mathrm{ex}_3\bigl(n, \lfloor \alpha n \rfloor\bigr)$$
(`SimpleGraph.ramseyTuranDensity 3 α`) be the triangle Ramsey–Turán density. Andrásfai (1962) established $\mathrm{ex}_3(n, s) = n^2 - 4ns + 5s^2$ for $s \in \bigl[\frac{2}{5} n, \frac{1}{2} n\bigr]$ (`SimpleGraph.ramseyTuranNumber_three_eq_of_mem_pentagon`) and $f_3(\alpha) = 2 - 8\alpha + 10\alpha^2$ for $\alpha \in \bigl[\frac{2}{5}, \frac{1}{2}\bigr]$ (`SimpleGraph.ramseyTuranDensity_three_eq_of_mem_pentagon`) via unbalanced blow-ups of $C_5$.

This formalization establishes all results of `arxiv-2001.11474`:

1. **Global Wagner Upper Bound & Equality on $\bigl[\frac{3}{8} n, \frac{2}{5} n\bigr]$** (Theorem 1.2, Theorem 3.9, Eq. (3.6)): For all $n, s \in \mathbb{N}$,
   $$\mathrm{ex}_3(n, s) \le g_3(n, s) = 3n^2 - 15ns + 20s^2$$
   (`Papers.arxiv_2001_11474.ramseyTuranNumber_three_le_wagner`), with equality whenever $\frac{3}{8} n \le s \le \frac{2}{5} n$ (`Papers.arxiv_2001_11474.ramseyTuranNumber_three_eq_of_mem_wagner`), attained by explicit blow-ups of the $8$-vertex cubic Wagner graph $\Gamma_3$ (`SimpleGraph.andrasfaiGraph 3`) with three independent fibers of size $2n - 5s$ and five independent fibers of size $3s - n$ (`Papers.arxiv_2001_11474.exists_isBlowup_andrasfaiGraph_three_isRamseyTuranExtremal`).
2. **Ramsey–Turán Density on $\bigl[\frac{3}{8}, \frac{2}{5}\bigr]$ and $\bigl[\frac{3}{8}, 1\bigr]$** (Theorem 1.2): For every $\alpha \in \bigl[\frac{3}{8}, \frac{2}{5}\bigr]$,
   $$f_3(\alpha) = 6 - 30\alpha + 40\alpha^2$$
   (`Papers.arxiv_2001_11474.ramseyTuranDensity_three_eq_of_mem_wagner`), confirming the piecewise Andrásfai density formula $f_3(\alpha) = f_*(\alpha)$ across $\alpha \in \bigl[\frac{3}{8}, 1\bigr]$ (`Papers.arxiv_2001_11474.ramseyTuranDensity_three_eq_andrasfaiDensity_of_three_eighths_le`).
3. **Strengthened Andrásfai Pentagon Inequality & Three-Independent-Set Machinery** (Sections 2, 3.1, 3.2): Generalised Zykov symmetrisation (`SimpleGraph.genZykovSymm`), matchability and vertex isolation (`SimpleGraph.IsMatchableInto`, `SimpleGraph.isolateSet`), the strengthened Andrásfai pentagon bound under local high-degree matchability (Proposition 3.2, `Papers.arxiv_2001_11474.card_edgeFinset_le_pentagon_of_isMatchableInto`), and the disjoint and intersecting three-independent-set Wagner bounds (Lemmas 3.4 and 3.7, `Papers.arxiv_2001_11474.card_edgeFinset_le_wagner_of_disjoint_three_indepSets` and `Papers.arxiv_2001_11474.card_edgeFinset_le_wagner_of_inter_three_indepSets`).

## Module Architecture

### Paper Modules (`Papers/arxiv_2001_11474/`)
* `Papers/arxiv_2001_11474/StrengthenedAndrasfai.lean`: Lemma 2.9 (Eq. (2.1), with $(3, 1)$ disproof and sharp amended theorems), Lemma 3.1, single-core proof of Theorem 1.1 (Eq. (3.1)), Proposition 3.2, Eq. (3.2), Claim 3.3, and `Fin 7` witness.
* `Papers/arxiv_2001_11474/ThreeSets.lean`: Lemma 3.4, Claim 3.5, Claim 3.6 & Eq. (3.3), Lemma 3.7, Eqs. (3.4)–(3.5), Claim 3.8, and `Fin 8` Wagner witnesses.
* `Papers/arxiv_2001_11474/WagnerBound.lean`: Theorem 3.9 & Eqs. (3.6)–(3.7), Theorem 1.2, Figure 1.2 extremal Wagner blow-ups, `[3 / 8, 1]` corollaries, and `(8, 3)` / `(13, 5)` evaluations.

### Imported Shared Ramsey–Turán Modules (`PaperLib/Combinatorics/RamseyTuran/` & `PaperLib/Combinatorics/Andrasfai/`)
* `PaperLib/Combinatorics/Andrasfai/Basic.lean`: Andrásfai graphs $\Gamma_k$ (`SimpleGraph.andrasfaiGraph`), triangle-freeness, independence numbers, and independent intervals.
* `PaperLib/Combinatorics/RamseyTuran/Defs.lean`: `SimpleGraph.ramseyTuranNumber`, `SimpleGraph.IsRamseyTuranExtremal`, `SimpleGraph.ramseyTuranDensity`, Erdős–Hajnal–Sós–Szemerédi limit existence (`SimpleGraph.tendsto_ramseyTuranDensity`), exact Turán regime (`SimpleGraph.ramseyTuranNumber_eq_turanNumber_of_le_mul`, `SimpleGraph.ramseyTuranDensity_eq_of_inv_le`), and triangle-free degree/edge bounds.
* `PaperLib/Combinatorics/RamseyTuran/QuadraticBound.lean`: `SimpleGraph.andrasfaiQuad`, `SimpleGraph.andrasfaiExtremalBound`, `SimpleGraph.andrasfaiDensityPiece`, `SimpleGraph.andrasfaiDensity`, blow-up lower bounds on $\Gamma_k$ (Fact 1.5, `SimpleGraph.andrasfaiQuad_le_ramseyTuranNumber_three`, `SimpleGraph.ramseyTuranDensity_three_critical`), Fact 2.6 (`SimpleGraph.ramseyTuranNumber_three_le_andrasfaiQuad_of_notMem_Ioo`), Corollary 2.7 (`SimpleGraph.isLeast_andrasfaiQuad_Ici_two`), and the open conjectures `SimpleGraph.AndrasfaiRamseyTuranConjecture` and `SimpleGraph.AndrasfaiRamseyTuranDensityConjecture`.
* `PaperLib/Combinatorics/RamseyTuran/Symmetrization.lean`: `SimpleGraph.Subgraph.IsBipartiteMatchingBetween`, `SimpleGraph.Subgraph.IsMaxBipartiteMatchingBetween`, `SimpleGraph.IsMatchableInto`, Fact 2.1, Lemma 2.2 (`SimpleGraph.isolateSet`), Fact 2.3, Fact 2.4 (`SimpleGraph.genZykovSymm`), and Lemma 2.5 (`SimpleGraph.indepNum_genZykovSymm_eq`).
* `PaperLib/Combinatorics/RamseyTuran/Extremal.lean`: Lemma 2.8 (`SimpleGraph.IsRamseyTuranExtremal.exists_disjoint_isIndepSet_card_eq`), symmetrised extremal cores, pentagon core bound, and Theorem 1.1 (`SimpleGraph.ramseyTuranNumber_three_eq_of_mem_pentagon`, `SimpleGraph.ramseyTuranDensity_three_eq_of_mem_pentagon`).

## Conditional Hypotheses

* **Open conjectures as `Prop` definitions**: Conjecture 1.4 (`SimpleGraph.AndrasfaiRamseyTuranConjecture`) and Conjecture 1.6 (`SimpleGraph.AndrasfaiRamseyTuranDensityConjecture`) are open conjectures stated in Subsection 1.3 of the source paper ($s > n / 3$, $\alpha \in (1 / 3, 1]$). They are defined as `Prop` predicates in `PaperLib.Combinatorics.RamseyTuran.QuadraticBound`, with their conditional implication `SimpleGraph.AndrasfaiRamseyTuranConjecture.ramseyTuranDensity_eq` proved explicitly under `(hconj : AndrasfaiRamseyTuranConjecture)`; neither conjecture is assumed on any unconditional theorem of the paper.
