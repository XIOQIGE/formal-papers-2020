# On $k$-rainbow domination in middle graphs (`arXiv:2011.08635v1`)

Lean 4 formalization of Kijung Kim's paper *"On $k$-rainbow domination in middle graphs"*
(`arXiv:2011.08635v1`) inside `namespace Papers.arxiv_2011_08635` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms.

## Source & Attribution

- **Title**: *On $k$-rainbow domination in middle graphs*
- **Author(s)**: Kijung Kim
- **Copyright**: Copyright © 2020 Kijung Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08635 (`arXiv:2011.08635v1`); arXiv cs.DM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every compiled definition, observation, lemma, proposition, and theorem in `arXiv:2011.08635v1`
is formalized on canonical `SimpleGraph` carriers (`SimpleGraph.middleGraph`,
`SimpleGraph.IsRainbowDomFun`, `SimpleGraph.rainbowDomNumber`,
`SimpleGraph.rainbowDomaticNumber`, `SimpleGraph.matchingNumber`, `SimpleGraph.IsTree`,
`SimpleGraph.starGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.pathGraph`, and
`SimpleGraph.cycleGraph`) under standard Lean axioms:

1. **Section 1 — Middle $k$-rainbow domination (`Defs.lean`, `SpecialTrees.lean`)**:
   - Middle $k$-rainbow dominating functions (`IsMiddleRainbowDomFun`), weight
     (`middleRainbowDomWeight`), middle $k$-rainbow domination number
     (`middleRainbowDomNumber`), and the identity $\gamma_{rk}^\star(G) = \gamma_{rk}(M(G))$
     (`middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph`).
   - Exact evaluations $\gamma_{r3}^\star(K_{1,n-1}) = n + 1$ (`middleRainbowDomNumber_starGraph`)
     and $\gamma_{r3}^\star(DS_{p,q}) = p + q + 3$ (`middleRainbowDomNumber_doubleStar`).
2. **Section 2 — General bounds (`GeneralBounds.lean`, `VertexDeletion.lean`, `TreeOrder.lean`)**:
   - Observation 2.1 (`prop:lower-bound`):
     `le_middleRainbowDomNumber_of_le_card_add_card_edgeSet` ($\gamma_{rk}^\star(G) \ge k$ when
     $|V(G)| + |E(G)| \ge k$).
   - Proposition 2.2 (`prop:3rain`): `middleRainbowDomNumber_three_eq_three_iff`
     ($\gamma_{r3}^\star(G) = 3 \iff G \cong \overline{K_3} \text{ or } G \cong P_2$ for
     $|V(G)| \ge 2$).
   - Theorem 2.3 (`thm:del-vertex`): `middleRainbowDomNumber_induce_compl_bounds`
     ($\gamma_{rk}^\star(G) - \min\{\Delta(G) + 1, k\} \le \gamma_{rk}^\star(G - v) \le
     \gamma_{rk}^\star(G)$).
   - Theorem 2.4 (`thm:add-edge12`): `middleRainbowDomNumber_sup_edge_bounds` and
     `middleRainbowDomNumber_deleteEdges_bounds`.
   - Theorem 2.5 (`thm:tree-order`): `two_mul_middleRainbowDomNumber_le_three_mul_card_of_isTree`
     and `middleRainbowDomNumber_le_three_mul_card_div_two_of_isTree`
     ($2\gamma_{r3}^\star(T) \le 3n$ for every tree $T$ of order $n \ge 3$).
3. **Section 3 — Paths, cycles, and complete graphs (`PathBounds.lean`, `CycleBounds.lean`,
   `CliqueBounds.lean`)**:
   - Proposition 3.1 (`prop:path`): `middleRainbowDomNumber_pathGraph` for $P_n$ ($n \ge 2$).
   - Proposition 3.2 (`prop:cycle`): `middleRainbowDomNumber_cycleGraph` for $C_n$ ($n \ge 3$).
   - Proposition 3.3 (`prop:Kn`): `middleRainbowDomNumber_top` and
     `middleRainbowDomNumber_top_fin` for $K_n$ ($n \ge 2$).
4. **Section 4 — Matching-number bounds for trees (`TreeMatchingBounds.lean`)**:
   - Theorem 4.1 (`thm:simple-upper`): `middleRainbowDomNumber_three_le_card_add_matchingNumber`
     ($\gamma_{r3}^\star(G) \le |V(G)| + \alpha'(G)$ for every finite simple graph $G$).
   - Lemma 4.2 (`lem:sum`): `three_le_card_path_end_of_isMiddleRainbowDomFun`.
   - Theorem 4.3 (`thm:trees`):
     `five_mul_matchingNumber_le_two_mul_middleRainbowDomNumber_of_isTree`
     ($5\alpha'(T) \le 2\gamma_{r3}^\star(T)$ for every finite tree $T$).
5. **Section 5 — $3$-rainbow domatic numbers of middle graphs (`RainbowDomatic.lean`)**:
   - Theorems 5.1 & 5.2 (`upb`, `upb2`): `rainbowDomNumber_mul_rainbowDomaticNumber_le_card`,
     `middleRainbowDomNumber_mul_rainbowDomaticNumber_middleGraph_le`,
     `rainbowDomaticNumber_le_minDegree_add_self`, and
     `rainbowDomaticNumber_middleGraph_le_minDegree_add`.
   - Proposition 5.3 (`dr3:path-even`): `rainbowDomaticNumber_middleGraph_pathGraph_even`
     ($d_{r3}(M(P_n)) = 4$ for even $n \ge 4$).
   - Proposition 5.4 (`dr3:cycle1`): `rainbowDomaticNumber_middleGraph_cycleGraph`
     ($d_{r3}(M(C_n)) = 4$ for $n \ge 4$).

## Module Map

| Source Section (`arXiv:2011.08635v1`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (Definitions & Remark) | `Papers/arxiv_2011_08635/Defs.lean` | `IsMiddleRainbowDomFun`, `middleRainbowDomWeight`, `middleRainbowDomNumber`, $\gamma_{rk}^\star(G) = \gamma_{rk}(M(G))$ |
| Section 1, 2, 4 (Stars & Double Stars) | `Papers/arxiv_2011_08635/SpecialTrees.lean` | Exact values $\gamma_{r3}^\star(K_{1,n-1})$ and $\gamma_{r3}^\star(DS_{p,q})$ |
| Section 2 (`prop:lower-bound`, `prop:3rain`, `thm:add-edge12`) | `Papers/arxiv_2011_08635/GeneralBounds.lean` | Order-plus-size lower bound, characterization of $\gamma_{r3}^\star(G) = 3$, edge perturbation bounds |
| Section 2 (`thm:del-vertex`) | `Papers/arxiv_2011_08635/VertexDeletion.lean` | Vertex-deletion sensitivity bounds |
| Section 2 (`thm:tree-order`) | `Papers/arxiv_2011_08635/TreeOrder.lean` | Upper bound $2\gamma_{r3}^\star(T) \le 3n$ for trees of order $n \ge 3$ |
| Section 3 (`prop:path`) | `Papers/arxiv_2011_08635/PathBounds.lean` | Exact formula for $\gamma_{r3}^\star(P_n)$ ($n \ge 2$) |
| Section 3 (`prop:cycle`) | `Papers/arxiv_2011_08635/CycleBounds.lean` | Exact formula for $\gamma_{r3}^\star(C_n)$ ($n \ge 3$) |
| Section 3 (`prop:Kn`) | `Papers/arxiv_2011_08635/CliqueBounds.lean` | Exact formula for $\gamma_{r3}^\star(K_n)$ ($n \ge 2$) |
| Section 4 (`thm:simple-upper`, `lem:sum`, `thm:trees`) | `Papers/arxiv_2011_08635/TreeMatchingBounds.lean` | Upper and lower bounds in terms of $\alpha'(T)$ |
| Section 5 (`upb`, `upb2`, `dr3:path-even`, `dr3:cycle1`) | `Papers/arxiv_2011_08635/RainbowDomatic.lean` | Product/degree bounds and $d_{r3}(M(P_n)) = d_{r3}(M(C_n)) = 4$ |
| Umbrella | `Papers/arxiv_2011_08635.lean` | Re-exports all modules of `Papers.arxiv_2011_08635` |

### Shared Upstream Foundations Added

- `PaperLib/Combinatorics/SimpleGraph/MiddleGraph.lean`: Hamada–Yoshimura middle graph
  `SimpleGraph.middleGraph`, line-graph embedding, monotonicity, isomorphisms, degree formulas,
  and $\delta(M(G)) = \delta(G)$.
- `PaperLib/Combinatorics/Domination/RainbowDomination.lean`: Brešar–Henning–Rall $k$-rainbow
  domination (`SimpleGraph.IsRainbowDomFun`, `SimpleGraph.rainbowDomNumber`) and
  Sheikholeslami–Volkmann $k$-rainbow domatic number (`SimpleGraph.IsRainbowDomFamily`,
  `SimpleGraph.rainbowDomaticNumber`) with product and minimum-degree bounds.
