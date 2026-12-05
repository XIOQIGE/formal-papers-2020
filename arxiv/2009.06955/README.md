# Formalization of `arXiv:2009.06955`

Lean 4 formalization of Mirko Horňák, *"The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"* (`arXiv:2009.06955`).

## Formalization Notes

Paper: Mirko Horňák, *"The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"*, `arXiv:2009.06955` (`main.tex`).

None.

## Source & Attribution

- **Title**: *The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd*
- **Author(s)**: Mirko Horňák
- **Copyright**: Copyright © 2020 Mirko Horňák (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.06955 (`arXiv:2009.06955`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The **achromatic number** $\mathrm{achr}(G)$ of a finite simple graph $G$ is the maximum number of colors in a proper complete vertex coloring of $G$ (a proper vertex coloring in which every pair of distinct colors appears across at least one edge). The main theorem proves that for every odd integer $q \ge 41$,

$$\mathrm{achr}(K_6 \square K_q) = 2q + 3.$$

Every definition, construction, lemma, proposition, corollary, claim, and theorem in `main.tex` (all 22 numbered statements) is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Module Map

- **`Papers/arxiv_2009_06955/Defs.lean`**: Matrix class $\mathcal{M}(p, q, C)$ (`IsRowBased`, `IsColumnBased`, `IsGoodPair`, `IsProperCompleteMatrix`, `CompleteColoringMatrix`), equivalence with complete colorings of `completeGraph (Fin p) □ completeGraph (Fin q)` (Proposition 2), row/column permutation and palette relabeling symmetries (Proposition 3), frequency/excess/row-intersection/column-coverage invariants, and double-counting identities.
- **`Papers/arxiv_2009_06955/LowerBound.lean`**: Explicit $6 \times q$ proper complete coloring matrix `lowerBoundMatrix` for odd $q \ge 7$ proving $\mathrm{achr}(K_6 \square K_q) \ge 2q + 3$ (Proposition 4).
- **`Papers/arxiv_2009_06955/AuxiliaryBounds.lean`**: General frequency, excess, and palette-size bounds (Lemmas 5–7) and the general upper bound $\mathrm{achr}(K_6 \square K_q) \le 2q + 7$ for $q \ge 7$ (Corollary 8).
- **`Papers/arxiv_2009_06955/GraphComponents.lean`**: Eight-way structural classification `classify_graph_six` of simple graphs on `Fin 6` with maximum vertex degree at most $2$ (`6K_1`, `K_2` component, `K_3` component, `2P_3`, single path `P_p`, `C_4 ⊔ 2K_1`, `C_5 ⊔ K_1`, or `C_6`), plus component predicates `HasPathGeThreeComponent` and `HasC4Component`.
- **`Papers/arxiv_2009_06955/MatrixProperties.lean`**: Auxiliary graph `auxGraph M` and structural properties of hypothetical matrices $M \in \mathcal{M}(6, q, C)$ with $|C| = 2q + s$ ($7 \le q$, $1 \le s \le 7$; Claims 1–6).
- **`Papers/arxiv_2009_06955/SmallComponents.lean`**: Proof that $\Delta(G) \le 2$ (Claim 7) and elimination of $K_2$ and $K_3$ components in `auxGraph M` for odd $q \ge 41$ and $|C| = 2q + 4$ (Claims 8–9).
- **`Papers/arxiv_2009_06955/ForbiddenPathsCycles.lean`**: Elimination of $2P_3$, single paths $P_p$ ($3 \le p \le 6$), $C_4 \sqcup 2K_1$, $C_5 \sqcup K_1$, and $C_6$ in `auxGraph M` for $q \ge 41$ and $|C| = 2q + 4$ (Claims 10–13 cases).
- **`Papers/arxiv_2009_06955/MainTheorem.lean`**: Full component exclusions `not_hasPathGeThreeComponent_auxGraph` (Claim 10) and `not_hasC4Component_auxGraph` (Claim 11), and proof of Theorem 9 (`achromaticNumber_completeGraph_six_boxProd_eq` and `achromaticNumber_completeGraph_boxProd_eq_of_card_eq`) combining the lower bound, Harary–Hedetniemi–Prins interpolation, component classification, and elimination of all non-edgeless auxiliary graphs.

### Reusable `PaperLib` Modules

- **`PaperLib/Combinatorics/SimpleGraph/AchromaticNumber.lean`**: Complete proper vertex colorings (`SimpleGraph.Coloring.IsComplete`), complete $k$-colorability (`SimpleGraph.CompleteColorable`), and the achromatic number (`SimpleGraph.achromaticNumber : ℕ∞`).
- **`PaperLib/Combinatorics/SimpleGraph/AchromaticInterpolation.lean`**: Harary–Hedetniemi–Prins (1967) Homomorphism Interpolation Theorem (`SimpleGraph.completeColorable_of_chromaticNumber_le_of_le_achromaticNumber`, Theorem 1) and exact small-graph evaluations ($C_4$, $P_4$, $K_3$).

## Statement Correspondence

| Source Item (`main.tex`) | Lean Declaration | Module |
| --- | --- | --- |
| Theorem 1 | `SimpleGraph.completeColorable_of_chromaticNumber_le_of_le_achromaticNumber` | `PaperLib.Combinatorics.SimpleGraph.AchromaticInterpolation` |
| Proposition 2 | `exists_isComplete_coloring_boxProd_iff`, `completeColorable_boxProd_iff_nonempty` | `Papers.arxiv_2009_06955.Defs` |
| Proposition 3 | `IsProperCompleteMatrix.reindex`, `IsProperCompleteMatrix.map` | `Papers.arxiv_2009_06955.Defs` |
| Proposition 4 | `achromaticNumber_completeGraph_six_boxProd_ge` | `Papers.arxiv_2009_06955.LowerBound` |
| Lemma 5 | `frq_le_min`, `zero_le_colorExcess`, `card_le_mul_div_of_frq_eq_minFrq` | `Papers.arxiv_2009_06955.AuxiliaryBounds` |
| Lemma 6 | `colorExcess_le_of_frq_le`, `matrixExcess_eq_colorExcess_of_frq_eq_minFrq` | `Papers.arxiv_2009_06955.AuxiliaryBounds` |
| Lemma 7 | `achromaticNumber_completeGraph_boxProd_le` | `Papers.arxiv_2009_06955.AuxiliaryBounds` |
| Corollary 8 | `achromaticNumber_completeGraph_six_boxProd_le` | `Papers.arxiv_2009_06955.AuxiliaryBounds` |
| Claim 1 (1–9) | `cardColorSetOfFrq_one_eq_zero` … `pairRowCard_le_eight_sub` | `Papers.arxiv_2009_06955.MatrixProperties` |
| Claim 2 | `pairRowCard_add_commonRowGeThreeCard_le` | `Papers.arxiv_2009_06955.MatrixProperties` |
| Claim 3 | `commonRowCard_le_starRowCard`, `starRowCard_le_two_mul_card` | `Papers.arxiv_2009_06955.MatrixProperties` |
| Claim 4 | `tripleRowCard_le_nine` | `Papers.arxiv_2009_06955.MatrixProperties` |
| Claim 5 | `le_forty_sub_five_mul_of_four_le_degree` | `Papers.arxiv_2009_06955.MatrixProperties` |
| Claim 6 | `le_tripleRowCard_add_twenty_four` | `Papers.arxiv_2009_06955.MatrixProperties` |
| Claim 7 | `max_degree_auxGraph_le_two` | `Papers.arxiv_2009_06955.SmallComponents` |
| Claim 8 | `not_hasK2Component_auxGraph` | `Papers.arxiv_2009_06955.SmallComponents` |
| Claim 9 | `not_hasK3Component_auxGraph` | `Papers.arxiv_2009_06955.SmallComponents` |
| Claim 10 | `not_hasPathGeThreeComponent_auxGraph` (via `not_isTwoP3_auxGraph`, `not_isSinglePath_auxGraph`) | `Papers.arxiv_2009_06955.MainTheorem` (`ForbiddenPathsCycles`) |
| Claim 11 | `not_hasC4Component_auxGraph` (via `not_isC4PlusTwoK1_auxGraph`) | `Papers.arxiv_2009_06955.MainTheorem` (`ForbiddenPathsCycles`) |
| Claim 12 | `not_isC5PlusK1_auxGraph` | `Papers.arxiv_2009_06955.ForbiddenPathsCycles` |
| Claim 13 | `not_isC6_auxGraph` | `Papers.arxiv_2009_06955.ForbiddenPathsCycles` |
| Theorem 9 | `achromaticNumber_completeGraph_six_boxProd_eq`, `achromaticNumber_completeGraph_boxProd_eq_of_card_eq` | `Papers.arxiv_2009_06955.MainTheorem` |
