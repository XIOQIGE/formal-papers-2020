# Saturation Numbers for Minors (`arXiv:2012.03155v1`)

Lean 4 formalization of Max Aires, *Saturation Numbers for Minors* (`arXiv:2012.03155v1`, 2020).

All declarations live in `namespace Papers.arxiv_2012_03155`, are exported through
`Papers/arxiv_2012_03155.lean`, and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

## Scope & Summary

Every compiled theorem, proposition, corollary, and mathematical remark in
`main.tex` is formalized on canonical `SimpleGraph`,
`SimpleGraph.IsMinor`, `SimpleGraph.familySat`, `SimpleGraph.IsVertexConnected`,
`SimpleGraph.generalizedPetersenGraph`, and `SimpleGraph.IsWagnerPlanar` carriers:

- **Introductory bounds & observations (`main.tex:28`)**:
  - `intro_lower_bound`: $\mathrm{sat}(n, \mathcal{M}(H)) \ge \frac{1}{2}(n - 1)$ for connected
    $H$ on $|V(H)| \ge 3$ vertices.
  - `minorSat_not_monotone_of_subgraph`: subgraph non-monotonicity witnessed by
    $K_{3,3} \le K^6$ at $n = 16$.
- **Theorem 2.1 (`main.tex:39-47`, see `## Formalization Notes`)**:
  - Part 1 counterexamples at $n = 4, 5$ for $H = K^4$ (`counterexample_theorem_2_1_fin4`,
    `not_theorem_2_1_part1_fin4`, `counterexample_theorem_2_1_fin5`,
    `not_theorem_2_1_part1_fin5`) and sharp repairs for all $n \ge 4$ (`theorem_2_1_part1_sharp`),
    all $n \ge 6$ (`theorem_2_1_part1_ge_six`, `theorem_2_1_part1_ge_six_real`), and all
    $n \ge 4$ with $|V(H)| \ge 5$ (`theorem_2_1_part1_card_ge_five`).
  - Part 2 (`theorem_2_1_part2`): $\mathrm{sat}(n, \mathcal{M}(H)) \ge 2n$ for all $n \ge 5$ when
    $H$ is triangle-free with $\delta(H) \ge 4$.
  - Necessity of triangle-freeness for $5 \le \delta(H) \le 7$ (`main.tex:49`):
    `triangleFree_necessary_k6`, `triangleFree_necessary_k7`, `triangleFree_necessary_k8`.
- **Theorem 2.2 & Corollary (`main.tex:53-69`)**:
  - `theorem_2_2`: general upper bound for connected $H$ with $d = \delta(H) \ge 3$ and
    $s = |V(H)|$.
  - `corollary_2_2_linear`: $\mathrm{sat}(n, \mathcal{M}(H)) \le \delta(H)\, n + O(1)$.
- **Wagner's Theorem & $K_{3,3}$ Saturation (`main.tex:33, 71`)**:
  - `isWagnerK33Constructible_of_isMinorSaturated_k33` and
    `not_isMinor_k33_of_isWagnerK33Constructible`: Wagner's 1937 characterization of edge-maximal
    $K_{3,3}$-minor-free graphs as edge-clique-sums of $K^5$ and maximal planar graphs, proved
    completely under standard Lean axioms.
  - `wagner_k33_edge_lower_bound`, `minorSat_k33_lower`, `minorSat_k33_upper`, and
    `minorSat_k33_asymptotic`: $\mathrm{sat}(n, \mathcal{M}(K_{3,3})) = \frac{9}{4} n + O(1)$,
    matching Theorem 2.2.
- **Proposition 2.3 (`main.tex:75-83`)**:
  - `proposition_2_3`, `proposition_2_3_real`: $\mathrm{sat}(n, \mathcal{M}(K_{1,r})) \le n + O_r(1)$
    for every $r \ge 1$.
- **Theorem 2.4 & Exact Values (`main.tex:87-149, 183`)**:
  - `isMinorSaturated_gp_8_3`, `isMinorSaturated_gp_13_5`, `isMinorSaturated_gp_19_7`:
    $G(8, 3)$, $G(13, 5)$, and $G(19, 7)$ are $\mathcal{M}(K^r)$-saturated for $r = 6, 7, 8$.
  - `theorem_2_4_k6`, `theorem_2_4_k7`, `theorem_2_4_k8`:
    $\mathrm{sat}(n, \mathcal{M}(K^6)) \le \frac{23}{14} n + O(1)$,
    $\mathrm{sat}(n, \mathcal{M}(K^7)) \le \frac{19}{12} n + O(1)$,
    $\mathrm{sat}(n, \mathcal{M}(K^8)) \le \frac{14}{9} n + O(1)$.
  - `minorSat_16_k6_eq`, `minorSat_26_k7_eq`, `minorSat_38_k8_eq`:
    $\mathrm{sat}(16, \mathcal{M}(K^6)) = 24$, $\mathrm{sat}(26, \mathcal{M}(K^7)) = 39$,
    $\mathrm{sat}(38, \mathcal{M}(K^8)) = 57$.

Section 3 (`Conclusion`, `main.tex:186-189`) consists of comparative remarks and open questions
with no new theorem claims.

## Formalization Notes

1. **Theorem 2.1, Part 1 (`main.tex:39`, `arXiv:2012.03155v1`): small-$n$ boundary cases for
   $H = K^4$**:
   - **Compiled statement** (`main.tex:39`): If $H$ has $\delta(H) \ge 3$ then
     $\mathrm{sat}(n, \mathcal{M}(H)) \ge \frac{3}{2} n$ for all $n \ge 4$.
   - **Counterexamples**: For $H = K^4$ (which is connected and $3$-regular, so $\delta(K^4) = 3$),
     the literal inequality fails at $n = 4$ and $n = 5$:
     - At $n = 4$, $K^4 - e$ is $\mathcal{M}(K^4)$-saturated with $5$ edges, giving
       $\mathrm{sat}(4, \mathcal{M}(K^4)) \le 5 < 6 = \frac{3}{2} \cdot 4$
       (`Papers.arxiv_2012_03155.counterexample_theorem_2_1_fin4`,
       `Papers.arxiv_2012_03155.not_theorem_2_1_part1_fin4`).
     - At $n = 5$, the $2$-tree $K_2 + \overline{K_3}$ is $\mathcal{M}(K^4)$-saturated with $7$ edges,
       giving $\mathrm{sat}(5, \mathcal{M}(K^4)) \le 7 < \frac{15}{2} = \frac{3}{2} \cdot 5$
       (`Papers.arxiv_2012_03155.counterexample_theorem_2_1_fin5`,
       `Papers.arxiv_2012_03155.not_theorem_2_1_part1_fin5`).
   - **Cause**: In `main.tex:44`, deleting a simplicial degree-$2$ vertex $v$ from a counterexample
     with $n \ge 4$ vertices and $m < \frac{3}{2} n$ edges yields an $\mathcal{M}(H)$-saturated
     graph $G - v$ on $n - 1$ vertices with $m - 2 < \frac{3}{2}(n - 1)$ edges. At $n = 4$, $G - v$
     has $3$ vertices, falling below the base threshold $n \ge 4$ ($K_3$ is
     $\mathcal{M}(K^4)$-saturated with $3$ edges, matching $\mathrm{sat}(n, \mathcal{M}(K^4)) =
     2n - 3 < \frac{3}{2} n$ for $n \in \{4, 5\}$).
   - **Sharp repairs proved in `Papers/arxiv_2012_03155/LowerBounds.lean`**:
     - `Papers.arxiv_2012_03155.theorem_2_1_part1_sharp`:
       $\mathrm{sat}(n, \mathcal{M}(H)) \ge \min\!\left(\frac{3}{2} n,\, 2n - 3\right)$ for all
       $n \ge 4$ and nonempty finite $H$ with $\delta(H) \ge 3$.
     - `Papers.arxiv_2012_03155.theorem_2_1_part1_ge_six` /
       `Papers.arxiv_2012_03155.theorem_2_1_part1_ge_six_real`:
       $\mathrm{sat}(n, \mathcal{M}(H)) \ge \frac{3}{2} n$ for all $n \ge 6$ and nonempty finite $H$
       with $\delta(H) \ge 3$.
     - `Papers.arxiv_2012_03155.theorem_2_1_part1_card_ge_five`:
       $\mathrm{sat}(n, \mathcal{M}(H)) \ge \frac{3}{2} n$ for all $n \ge 4$ when $|V(H)| \ge 5$ and
       $\delta(H) \ge 3$.

     Theorem 2.1 Part 2 (`main.tex:39-40`) holds as stated (`Papers.arxiv_2012_03155.theorem_2_1_part2`).

2. **Proof of Theorem 2.4 (`main.tex:145`, `arXiv:2012.03155v1`): vertex-move target in $G(13, 5)$**:
   - In `main.tex:145`, the text states that moving $y_4$ from $A_2$ to $A_7$ leaves
     $A_2 \setminus \{y_4\} = \{x_9, y_9, y_1\}$ and $A_7 = \{x_7, y_7, y_{12}\}$ as the unique
     non-adjacent pair of branch sets. Because $y_4$ is adjacent to $y_9 \in A_2 \setminus \{y_4\}$,
     moving $y_4$ to $A_7$ leaves the edge $y_9 y_4$ between those two sets. Moving $y_4$ from
     $A_2$ to $A_6$ instead connects $A_6 \cup \{y_4\}$ to $A_7$ (via $y_4 y_{12}$) and leaves
     $A_2 \setminus \{y_4\}$ and $A_7$ as the unique non-adjacent pair, eliminating $y_9 y_7 \cong
     y_0 y_2$ and $y_9 y_{12} \cong y_0 y_3$. Theorem 2.4 holds as stated and is proved in
     `Papers/arxiv_2012_03155/GeneralizedPetersen.lean` (`isMinorSaturated_gp_13_5`,
     `theorem_2_4_k7`).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2012_03155.lean` | Root export umbrella |
| `Papers/arxiv_2012_03155/Basic.lean` | `minorFamily`, `IsMinorSaturated`, `minorSat`, clique-sum minor preservation, `gluedCopies`, remainder padding, `intro_lower_bound` |
| `Papers/arxiv_2012_03155/LowerBounds.lean` | Theorem 2.1 Part 1 counterexamples and sharp repairs; Theorem 2.1 Part 2 |
| `Papers/arxiv_2012_03155/UpperBound.lean` | Theorem 2.2 construction and linear corollary |
| `Papers/arxiv_2012_03155/StarBound.lean` | Proposition 2.3 (`K_{1,r}`) |
| `Papers/arxiv_2012_03155/GeneralizedPetersen.lean` | Theorem 2.4 (`G(8,3)`, `G(13,5)`, `G(19,7)`) and small-$n$ upper bounds |
| `Papers/arxiv_2012_03155/WagnerK33Planar.lean` | Maximal Wagner-planar edge count ($3n - 6$) and triangular face extension |
| `Papers/arxiv_2012_03155/WagnerK33K5Top.lean` | Combinatorial $K_5$-minor / $K_{3,3}$-minor topological dichotomy |
| `Papers/arxiv_2012_03155/WagnerK33Decomp.lean` | 3-connected $K_{3,3}$-minor-free dichotomy (planar or $K_5$) |
| `Papers/arxiv_2012_03155/WagnerK33.lean` | Wagner's 1937 decomposition theorem and potential lower bound `9n ≤ 4 sat(n, M(K_{3,3})) + 15` |
| `Papers/arxiv_2012_03155/Corollaries.lean` | $\mathrm{sat}(n, \mathcal{M}(K_{3,3})) = \frac{9}{4}n + O(1)$, exact values for $K^6, K^7, K^8$, necessity of triangle-freeness, subgraph non-monotonicity |

## Source & Attribution

- **Title**: *Saturation Numbers for Minors*
- **Author(s)**: Max Aires
- **Copyright**: Copyright © 2020 Max Aires (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03155 (`arXiv:2012.03155v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
