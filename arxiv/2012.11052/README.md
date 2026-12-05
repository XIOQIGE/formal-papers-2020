# A Note on Fractional Covers of a Graph (`arXiv:2012.11052`)

Complete, `sorry`-free Lean 4 formalization of John Baptist Gauci and Jean Paul Zerafa's paper
*A note on fractional covers of a graph* (`arXiv:2012.11052`, *Art Discrete Appl. Math.* **6**(1),
P1.06, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A note on fractional covers of a graph*
- **Author(s)**: John Baptist Gauci, Jean Paul Zerafa (Department of Mathematics, University of Malta)
- **Copyright**: Copyright © 2020 John Baptist Gauci, Jean Paul Zerafa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11052 (`arXiv:2012.11052`, initially submitted 2020-12-20; formalized from the staged manuscript `Manuscript.tex`); DOI: https://doi.org/10.26493/2590-9770.1398.fe9; *Art Discrete Appl. Math.* **6**(1), P1.06 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

Let $G$ be a finite simple graph and let $\mathbb{F}$ be an isomorphism-closed class of simple
graphs. Following Bosica and Tardif (2015), a *fractional $\mathbb{F}$-cover* of $G$ assigns a
weight $f(H) \in [0, 1]$ to each induced subgraph $H \in \mathbb{F}(G)$ so that every vertex
$v \in V(G)$ receives total weight at least $1$, and the *fractional $\mathbb{F}$-cover number*
$\mathbb{F}\text{-cover}_{\mathrm{f}}(G)$ is the minimum weight over all fractional
$\mathbb{F}$-covers of $G$.

Every theorem, lemma, corollary, remark, and concrete example in `Manuscript.tex` is proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2012_11052`, with zero additional axioms:

1. **Fractional $\mathbb{F}$-covers and homomorphism monotonicity (Sections 1–2)**:
   compactness attainment of $\mathbb{F}\text{-cover}_{\mathrm{f}}(G)$, the $k = 1$ coincidences
   $\chi_{\mathrm{f}}(G) = \mathbb{I}\text{-cover}_{\mathrm{f}}(G) = \mathbb{C}_1\text{-cover}_{\mathrm{f}}(G) = \mathbb{K}_1\text{-cover}_{\mathrm{f}}(G)$,
   Bosica–Tardif monotonicity and scaling inequalities for $\mathbb{C}_k$- and $\mathbb{K}_k$-covers,
   separation of $\mathbb{K}_2$ and $\mathbb{C}_2$ on $C_5$, homomorphism pullback monotonicity for
   general graph classes (, in both extended-real and feasible real
   formulations), and unconditional homomorphism monotonicity
   $\mathbb{K}_k\text{-cover}_{\mathrm{f}}(G_1) \le \mathbb{K}_k\text{-cover}_{\mathrm{f}}(G_2)$ for
   all $k \ge 1$.
2. **Vertex-transitive graphs, $n$-colorable graphs, and $a:b$-colorable / Kneser bounds (Section 3)**:
   the automorphism-averaging identity
   $\mathbb{K}_k\text{-cover}_{\mathrm{f}}(G) = |V(G)| / \beta_k(G)$ on vertex-transitive graphs, both proofs of the sharp bound
   $\mathbb{K}_k\text{-cover}_{\mathrm{f}}(G) \le n / k$ for $n$-colorable graphs, Lovász and Erdős–Ko–Rado evaluations on the Kneser graph
   $\mathrm{KG}(a, b)$, sub-Kneser and hitting-star lower bounds on $\beta_k(\mathrm{KG}(a, b))$, an unconditional proof via Gallai–Edmonds decomposition of the 1959
   Erdős–Gallai matching theorem ($b = 2$) establishing $\beta_2(\mathrm{KG}(6, 2)) = 10$ and
   $\beta_2(\mathrm{KG}(10, 2)) = 17$, upper bounds on
   $\mathbb{K}_k\text{-cover}_{\mathrm{f}}(G)$ and $\omega(G) \le \lfloor a / b \rfloor$ for
   $a:b$-colorable graphs, and recovery of the $n$-colorable
   bound at $a = n, b = 1$. The open 1965 Erdős Matching Conjecture is bridged to `Finset.ErdosMatchingConjecture` and assumed
   only as an explicit hypothesis on the two conditional exact Kneser cover corollaries.
3. **Co-normal product non-monotonicity and Section 4 problems (Sections 2 & 4)**:
   exact structural evaluation of Bosica's tuple
   $\big(k \cdot \mathbb{K}_k\text{-cover}_{\mathrm{f}}(C_5 * C_5)\big)_{1 \le k \le 5} = (25 / 4, 5, 75 / 14, 5, 5)$
   refuting monotonicity of scaled $\mathbb{K}_k$-cover sequences, the universal lower bound
   $\omega(G) \le k \cdot \mathbb{K}_k\text{-cover}_{\mathrm{f}}(G)$ and sandwich
   $\omega(G) \le \chi_{\mathrm{f}}(G) \le \chi(G)$, formalization of the monotonicity and constancy
   problems, and an unconditional proof
   answering the closing question of Section 4 affirmatively: every finite perfect graph (and in
   particular every complete or bipartite graph) has constant scaled $(k + 1)$-clique-free cover
   sequence identically equal to $\omega(G)$.

## Section-to-Module Mapping

| Paper Section / Result (`Manuscript.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2012_11052`) |
|:--- |:--- |:--- |
| §1 | [`FractionalCovers.lean`](Papers/arxiv_2012_11052/FractionalCovers.lean) | `InGraphClass`, `indepGraphClass`, `cliqueFreeGraphClass`, `colorableGraphClass`, `classSubgraphs`, `IsFractionalClassCover`, `fractionalClassCoverENNReal`, `fractionalClassCoverNum`, `exists_min_fractionalClassCover`, `fractionalCliqueFreeCover`, `fractionalColorableCover`, `fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber`, `fractionalColorableCover_one_eq_fractionalChromaticNumber` |
| §2 | [`FractionalCovers.lean`](Papers/arxiv_2012_11052/FractionalCovers.lean) | `fractionalColorableCover_anti`, `mul_fractionalColorableCover_mono`, `cycleGraph_five_mem_cliqueFree_two_not_colorable_two`, `fractionalCliqueFreeCover_le_fractionalColorableCover`, `fractionalCliqueFreeCover_anti`, `homPreimageFinset`, `fractionalClassCoverENNReal_le_of_hom`, `fractionalClassCoverNum_le_of_hom`, `fractionalCliqueFreeCover_le_of_hom` |
| §3 Part A | [`FractionalCovers.lean`](Papers/arxiv_2012_11052/FractionalCovers.lean) | `maxCliqueFreeCard`, `maxCliqueFreeCard_one`, `maxCliqueFreeCard_cliqueNum`, `fractionalCliqueFreeCover_eq_div_of_isVertexTransitive`, `fractionalCliqueFreeCover_top`, `fractionalCliqueFreeCover_le_div_of_colorable`, `fractionalCliqueFreeCover_le_div_of_colorable_le` |
| §3 Part B | [`KneserBounds.lean`](Papers/arxiv_2012_11052/KneserBounds.lean) | `kneserGraph_isVertexTransitive`, `fractionalCliqueFreeCover_kneserGraph_le_lovasz`, `fractionalCliqueFreeCover_one_kneserGraph`, `maxCliqueFreeCard_kneserGraph_eq_erdosMatchingExtremal`, `kneserGraphSubEmbedding`, `kneserStarSubgraph`, `erdosMatchingConjectureAt_two`, `maxCliqueFreeCard_two_kneserGraph_six_two`, `maxCliqueFreeCard_two_kneserGraph_ten_two`, `max_choose_le_maxCliqueFreeCard_kneserGraph`, `erdosMatchingConjecture_iff_paper`, `fractionalCliqueFreeCover_one_le_of_multiColorable`, `fractionalCliqueFreeCover_le_of_multiColorable`, `fractionalCliqueFreeCover_bounds_of_multiColorable`, `cliqueNum_le_div_of_multiColorable`, `fractionalCliqueFreeCover_le_div_of_colorable_via_multiColorable` |
| §2 ($C_5 * C_5$) & §4 | [`MonotonicityProblems.lean`](Papers/arxiv_2012_11052/MonotonicityProblems.lean) | `coNormalProd`, `cliqueNum_coNormalProd_cycleGraph_five`, `maxCliqueFreeCard_coNormalProd_cycleGraph_five`, `scaledCliqueFreeCovers_coNormalProd_cycleGraph_five`, `cliqueNum_le_mul_fractionalCliqueFreeCover`, `cliqueNum_le_fractionalChromaticNumber_and_le_chromaticNumber`, `IsMonotoneScaledCoverClass`, `IsConstantScaledCoverClass`, `not_hasMonotoneScaledCovers_coNormalProd_cycleGraph_five`, `fractionalChromaticNumber_eq_cliqueNum_of_hasConstantScaledCovers`, `isConstantScaledCoverClass_completeGraphClass`, `isConstantScaledCoverClass_bipartiteGraphClass`, `isConstantScaledCoverClass_perfectGraphClass` |
| Root umbrella module | [`Papers/arxiv_2012_11052.lean`](Papers/arxiv_2012_11052/) | Re-exports `FractionalCovers`, `KneserBounds`, and `MonotonicityProblems` |
