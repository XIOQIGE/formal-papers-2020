# Avoiding Monochromatic Rectangles Using Shift Patterns (`arXiv:2012.12582v1`)

Formalization in Lean 4 of Zhenjun Liu, Leroy Chew, and Marijn J. H. Heule, *Avoiding Monochromatic Rectangles Using Shift Patterns* (`arXiv:2012.12582v1`), inside `namespace Papers.arxiv_2012_12582`.

## Source & Attribution

- **Title**: *Avoiding Monochromatic Rectangles Using Shift Patterns*
- **Author(s)**: Zhenjun Liu, Leroy Chew, Marijn J. H. Heule
- **Copyright**: Copyright © 2020 Zhenjun Liu, Leroy Chew, Marijn J. H. Heule (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12582 (`arXiv:2012.12582v1`); arXiv cs.DM, math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- Every compiled definition, proposition, corollary, remark, and concrete grid construction from `main.tex` (`arXiv:2012.12582v1`) is formalized and machine-checked with zero `sorry`s and zero `native_decide`, alongside counterexamples and repaired formulations for six source discrepancies noted below under `## Formalization Notes`.
- Conjecture 10 in Section 5.2.1 (`BothShiftsImpliesOneShiftConjecture`) is formulated as an explicit `Prop` predicate with its row-reversal equivalence (`bothShiftsImpliesOneShift_rightShift_equiv`).
- Conjecture 11 in Section 5.2.2 (`PrimeGridBalancedShiftConjecture`) is formulated as a `Prop` predicate and proved unconditionally for all primes $k$ (`primeGridBalancedShiftConjecture_holds`, `isGridColorable_sq_add_of_prime`), alongside the unconditional extension theorem (`isGridColorable_sq_add_of_balanced`) and the verified explicit instances $k \in \{2, 3, 5\}$.
- Empirical SAT/SMT solver runtimes, thread settings, and unsatisfied-clause counts (`CaDiCaL`, `YalSAT`/`PalSAT`, `Shatter`, `Bliss`, `Z3`) are experimental observations rather than mathematical theorems; for the $G_{26, 26}$ color-distribution search in Section 5.1.1, $z = 26$ and $z = 13$ impossibility are proved unconditionally in Lean (`no_shift_26_coloring_26_26`, `no_colorDist_2_2_5_13`, `no_singleShift_13_coloring_26_26`), and $z = 2$ structural bounds (`colorDist_13_13_5_2_bounds`) are established directly.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses**: `BothShiftsImpliesOneShiftConjecture` (Section 5.2.1 Conjecture 10, passed as a `Prop` hypothesis in `bothShiftsImpliesOneShift_rightShift_equiv`). Section 5.2.2 Conjecture 11 (`PrimeGridBalancedShiftConjecture`) is proved unconditionally (`primeGridBalancedShiftConjecture_holds`).

## Module Architecture

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2012_12582.lean`](Papers/arxiv_2012_12582/) | Public entrypoint re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2012_12582/Defs.lean) | Grid colorings, `HasMonochromaticRect`, `IsRectFreeColoring`, `IsGridColorable`, symmetries, `GridIso`, shifts, midgrids, stripes |
| [`GridSymmetries.lean`](Papers/arxiv_2012_12582/GridSymmetries.lean) | `Finset.IsRectFree` bridge, `rowColorPairs`, `GridIso` equivalence/normal form, `blockRowNegPerm`, transpose invariance, `topTwoRows`, matrix equiv |
| [`GraphIsomorphism.lean`](Papers/arxiv_2012_12582/GraphIsomorphism.lean) | Rook graph $K_n \mathbin{\square} K_n$, chessboard bridge, Section 3 Propositions 2 & 3 |
| [`SatEncoding.lean`](Papers/arxiv_2012_12582/SatEncoding.lean) | `BooleanFunction.CNF` encodings (Eqs. 1–2, equality-clause, both-direction, and `mapVars` row-0 substitution) & soundness/completeness |
| [`SmallGrids.lean`](Papers/arxiv_2012_12582/SmallGrids.lean) | $Grid(4, 4, 2)$ representatives, classification, count `840`; $Grid(10, 10, 3)$ size-4 shift iso |
| [`NecessaryConditions.lean`](Papers/arxiv_2012_12582/NecessaryConditions.lean) | Fenner et al. prime-power threshold & $G_{5,5}, G_{11,11}$ bounds; Section 4.3 Proposition 4, Corollary 5, Propositions 6–8, Remark 9 ($G_{16, 16}$) |
| [`GridConstructions18.lean`](Papers/arxiv_2012_12582/GridConstructions18.lean) | Steinbach $18 \times 18$ (90° symmetry), shifted $18 \times 18$, new $18 \times 18$ midgrid & non-isomorphism |
| [`GridConstructionsLarge.lean`](Papers/arxiv_2012_12582/GridConstructionsLarge.lean) | $G_{24, 24}$ (`4`/`12`), $G_{25, 25}$ (`6`/`8`), Table 2, $G_{6, 4}$, $G_{12, 9}$, $G_{30, 25}$, $G_{25, 30}$ |
| [`Errata.lean`](Papers/arxiv_2012_12582/Errata.lean) | Machine-checked counterexamples and witnesses for six source discrepancies in `arXiv:2012.12582v1` |
| [`OpenProblems.lean`](Papers/arxiv_2012_12582/OpenProblems.lean) | Section 5.1.1 ($G_{26, 26}$), Section 5.1.3 ($z = 3$), Conjectures 10 & 11, $G_{k^2+k, k^2}$ stripe extension, prime Conjecture 11 proof |

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Mathematical Content | Formal Declaration(s) |
| --- | --- | --- |
| Figure 1 (`L73-749, 1254`) | Steinbach $18 \times 18$, 90° symmetry, shift isomorphism | `steinbachGrid18`, `steinbachGrid18_rot90`, `steinbachShiftGrid18`, `gridIso_steinbachGrid18_shift`, `hasGridBothShift_steinbachShiftGrid18` |
| Section 1 (`L743-745, 752`) | Fenner et al. $G_{k^2 + k, k^2}$ threshold, $G_{m, k}$ colorability, $G_{25, 30}$ | `isGridColorable_sq_add_of_isPrimePow`, `not_isGridColorable_of_gt_sq_add`, `fenner_rectFree_grid_threshold`, `isGridColorable_cols_eq`, `isGridColorable_25_30_5` |
| Section 2 (`L768-771`) | $G_{m, n}$, monochromatic rectangle, $k$-colorable, shift patterns | `GridColoring`, `HasMonochromaticRect`, `IsRectFreeColoring`, `IsGridColorable`, `isRectFreeColoring_iff_colorClass_isRectFree` |
| Eqs. (1)–(2) (`L778-786`) | Preliminary CNF coloring encoding | `gridColoringCNF`, `satisfiable_gridColoringCNF_iff` |
| Section 3 (`L808`) | Maximality of $G_{4, 4}$ (2 colors) and $G_{10, 10}$ (3 colors) | `not_isGridColorable_5_5_2`, `not_isGridColorable_11_11_3` |
| Definition 1 (`L811-821`) | Symmetries (*) and isomorphism $E$ | `GridSymStep`, `GridIso`, `equivalence_gridIso`, `gridIso_iff_exists_perms` |
| Propositions 2–3 (`L831-897`) | Rook-graph isomorphism characterization | `rookBoxGraph`, `rookGraphSquare_iso_rookBoxGraph`, `gridIso_of_coloredGraphIso`, `gridIso_iff_coloredGraphIsoUpToColorPerm` |
| Figure 2 (`L899-970`) | $Grid(4, 4, 2)$: 3 classes, 840 solutions | `grid442Rep1`, `grid442Rep2`, `grid442Rep3`, `grid442_classification`, `card_grid442_eq` |
| Figure 4, Table 1 (`L972-1253`) | $Grid(10, 10, 3)$ isomorphism & 4-shift; row-reversal | `grid1010Rep`, `grid1010Shift`, `gridIso_grid1010`, `hasGridRightShift_grid1010Shift`, `hasGridLeftShift_iff_rowPerm_rightShift` |
| Section 4.2 (`L1257-1272`) | Equality-clause, both-shift, and row-0 direct CNFs | `gridLeftShiftEqualCNF`, `satisfiable_gridLeftShiftEqualCNF_iff`, `gridBothShiftCNF`, `satisfiable_gridBothShiftCNF_iff`, `directLeftShiftCNF`, `satisfiable_directLeftShiftCNF_iff` |
| Proposition 4 & Corollary 5 (`L1276-1286`) | Single-subgrid impossibility for $k^2 < n < k^2 + k$ | `no_shift_coloring_between_sq_and_add`, `subgrid_size_le_or_ge_of_shift` |
| Propositions 6–8 (`L1290-1372`) | Subgrid count constraints & row-vector duals | `subgridFirstRowCount`, `sum_subgridFirstRowCount_eq`, `sum_sq_sub_le_of_odd`, `sum_sq_sub_le_of_even`, `dotProduct_subgridFirstRowCount_le`, `sum_row_sq_sub_le_*`, `row_dotProduct_subgridFirstRowCount_le` |
| Remark 9 (`L1369-1371`) | $G_{16, 16}$ uniform distribution insufficiency | `IsColorDistributionSolution`, `uniformColorDist_4_4_4_4_valid`, `no_rightShift_coloring_16_uniform`, `no_leftShift_coloring_16_uniform` |
| Figure 5 (`L1375-1714`) | New $18 \times 18$ (3-subgrid / 9-midgrid), non-isomorphism | `midgridShiftGrid18`, `hasGridLeftShift_midgridShiftGrid18`, `hasGridMidgridLeftShift_midgridShiftGrid18`, `not_gridIso_steinbachGrid18_midgridShiftGrid18` |
| Figure 6 (`L1716-2481`) | Printed diagram discrepancy vs Figure 9 | `figure30x25Errata`, `hasMonochromaticRect_figure30x25Errata`, `grid30x25` |
| Figure 7 (`L2488-3075`) | $G_{24, 24}$ with 4-subgrids, 12-midgrids, diag/anti-diag | `grid24x24`, `hasGridLeftShift_grid24x24`, `hasGridMidgridBothShift_grid24x24`, `grid24x24_diag_equal`, `grid24x24_antiDiag_equal` |
| Figure 8 (`L3077-4358`) | $G_{25, 25}$ with 6- and 8-subgrids | `grid25x25Sub6`, `grid25x25Sub6_diag_pair_equal`, `grid25x25Sub8` |
| Section 5.1.1 (`L4361-4363`) | $G_{26, 26}$ shift partition impossibility/bounds | `no_shift_26_coloring_26_26`, `no_colorDist_2_2_5_13`, `no_singleShift_13_coloring_26_26`, `colorDist_13_13_5_2_bounds` |
| Table 2 (`L4367-4441`) | Non-uniform color distribution solution for $G_{25, 25}$ | `table25ColorDist`, `isColorDistributionSolution_table25ColorDist` |
| Section 5.1.3 (`L4450`) | Two-row completeness for $z = 3$ (fails $z \in \{4, 6\}$) | `rectFree_topTwoRows_iff_of_z3`, `subgrid2RowZ4`, `subgrid2RowZ6` |
| Section 5.2.1 Conjecture 10 (`L4457-4459`) | Both-direction shifts imply one-direction shifts | `BothShiftsImpliesOneShiftConjecture`, `bothShiftsImpliesOneShift_rightShift_equiv` |
| Section 5.2.2 Conjecture 11 & Figure 9 (`L4461-5383`) | Balanced $G_{k^2, k^2}$, $G_{k^2 + k, k^2}$ stripe extension, prime Conjecture 11 proof, $k \in \{2, 3, 5\}$ | `HasBalancedSquareShift`, `HasBalancedSquareBothShift`, `exists_balancedSquareShift_iff_singleDir`, `PrimeGridBalancedShiftConjecture`, `extendWithBottomStripes_isRectFree`, `isGridColorable_sq_add_of_balanced`, `isGridColorable_sq_add_of_primeGridConjecture`, `primeBalancedGrid`, `primeGridBalancedShift_of_prime`, `primeGridBalancedShiftConjecture_holds`, `isGridColorable_sq_add_of_prime`, `grid6x4`, `grid12x9`, `grid30x25`, `primeGridBalancedShift_2`, `primeGridBalancedShift_3`, `primeGridBalancedShift_5` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2012.12582v1`), six localized source discrepancies were identified, documented with machine-checked counterexamples under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2012_12582/Errata.lean), and paired with the intended repaired formulations in [`SatEncoding.lean`](Papers/arxiv_2012_12582/SatEncoding.lean), [`NecessaryConditions.lean`](Papers/arxiv_2012_12582/NecessaryConditions.lean), [`GridConstructionsLarge.lean`](Papers/arxiv_2012_12582/GridConstructionsLarge.lean), and [`OpenProblems.lean`](Papers/arxiv_2012_12582/OpenProblems.lean):

1. **$G_{k^2+k, k}$ written instead of $G_{k^2+k, k^2}$ (`main.tex:745, 4461-4468`)**:
   - Section 1 (`main.tex:745`) writes "for each prime power $k$, a $k^2 + k$ by $k$ grid is $k$-colorable but adding a row makes it not $k$-colorable," and Section 5.2.2 (`main.tex:4461-4468`) repeatedly writes $G_{k^2+k, k}$ (including Conjecture 11's conclusion).
   - Every $m \times k$ grid $G_{m, k}$ is trivially $k$-colorable (`erratum_k_sq_add_by_k_colorable` for $G_{7, 2}$; `erratum_all_rows_by_k_colorable` for all $m, k$), and for $k \ge 2$ we have $\neg (k^2 \le k)$ (`erratum_sq_part_impossible_in_k_cols`), so a $k^2 \times k^2$ subgrid cannot fit inside $k$ columns.
   - The intended grid throughout is $G_{k^2+k, k^2}$ (matching Figure 9 at `main.tex:5381`), for which both Fenner et al.'s prime-power threshold (`fenner_rectFree_grid_threshold`) and the Conjecture 11 stripe extension (`isGridColorable_sq_add_of_balanced`, `isGridColorable_sq_add_of_prime`) are proved.

2. **Swapped summation bounds and missing outer quantifiers in Eq. (2) (`main.tex:784`)**:
   - Eq. (2) omits the outer conjunction $\bigwedge_{i \in [m]} \bigwedge_{j \in [n]}$ and writes $\bigwedge_{m_1=1}^{m-j}\bigwedge_{n_1=1}^{n-i}$ over $(\bar{a}^{c}_{i,j} \vee \bar{a}^{c}_{i+n_1,j} \vee \bar{a}^{c}_{i,j+m_1} \vee \bar{a}^{c}_{i+n_1,j+m_1})$.
   - On $G_{4, 2}$ at $(i, j) = (1, 1)$, $m_1 = 3 \le 4 - 1$ places $j + m_1 = 4 > 2$ out of bounds (`erratum_eq2_out_of_bounds`). Conversely, on $G_{2, 4}$, the swapped bound skips the rectangle between columns $1$ and $3$ (`erratum_eq2_allZero2x4_missed`), and even with outer quantifiers over all $(i, j)$ the swapped formula accepts the rectangle-containing 2-coloring `colParity2x4` (`erratum_eq2_swappedClauses_unsound`).
   - Repaired in `rectFreeClauses` / `satisfiable_gridColoringCNF_iff` (`SatEncoding.lean`) by prepending outer quantifiers over `(i, j)` and using $1 \le n_1 \le m - 1 - i$ and $1 \le m_1 \le n - 1 - j$.

3. **Off-by-one upper bounds in `LeftOrRightShift` (`main.tex:1266`)**:
   - `main.tex:1266` writes $\bigwedge_{r+1\le p \le r+b} \bigwedge_{c\le q \le c+b}$, which includes the boundary row $p = r + b$ and column $q = c + b$ of adjacent subgrids and exceeds grid dimensions at the boundary (`erratum_leftOrRightShift_oob`).
   - On `shiftBoundaryExample4x4` (a rectangle-free 3-coloring of $G_{4, 4}$ with 2-subgrid left shifts), cell $(2, 0)$ differs in color from $(0, 0)$ (`erratum_leftOrRightShift_boundary_ne`) and makes the literal boundary clauses unsatisfiable for all flag choices (`erratum_leftOrRightShift_literal_unsat`).
   - Repaired in `leftOrRightShiftBlockCNF` / `satisfiable_gridBothShiftCNF_iff` (`SatEncoding.lean`) using strict upper bounds $p < r + b$ and $q < c + b$.

4. **Column-vector dimension and sum upper bound written $y$ instead of $x$ (`main.tex:1294, 1313-1315`)**:
   - For $G_{xz, yz}$ divided into $x \times y$ subgrids of size $z \times z$, `main.tex:1294` writes the column vector $\mathbf{v}_{c, j}$ with bottom entry $v_{c, y, j}$ instead of $v_{c, x, j}$, and Proposition 7 (`main.tex:1313, 1315`) sums $i = 1, \dots, y$ instead of $i = 1, \dots, x$.
   - On the $G_{9, 3}$ counterexample `asymRightShift9x3` ($x = 3, y = 1, z = 3$), the truncated sum over $i < y = 1$ evaluates to $0 \le 2$ (`erratum_asymRightShift9x3_y_trunc_le`), whereas the full $x$-sum evaluates to $4 > 2$ (`erratum_asymRightShift9x3_x_sum_gt`) and the grid contains a monochromatic rectangle (`hasMonochromaticRect_asymRightShift9x3`).
   - Repaired by summing over $i \in [x]$ in `sum_sq_sub_le_of_odd` and `sum_sq_sub_le_of_even` (`NecessaryConditions.lean`).

5. **Monochromatic rectangles in Figure 6 (`main.tex:1716-2481`)**:
   - The TikZ matrix printed in Figure 6 (`figure30x25Errata`) contains monochromatic rectangles, e.g., the four cyan (`2`) cells at $(0, 0), (0, 9), (9, 0), (9, 9)$ (`hasMonochromaticRect_figure30x25Errata`, `not_isRectFreeColoring_figure30x25Errata`). In fact, every $5 \times 5$ block of `figure30x25Errata` (including the sixth block-row) has a 5-subgrid left shift (`hasGridLeftShift_figure30x25Errata`) with $v_{c,i,j} = 1$ (`subgridFirstRowCount_figure30x25Errata`), so any two block-columns have scalar product $6 > 5$, violating Proposition 8 (`no_rectFree_30_25_leftShift_uniform`).
   - The valid rectangle-free 5-coloring of $G_{30, 25}$ printed later in Figure 9 (`main.tex:4470-5231`) is formalized and verified as `grid30x25` (`isRectFreeColoring_grid30x25` in `GridConstructionsLarge.lean`).

6. **Two-row partial-shift completeness fails for $z \in \{4, 6\}$ (`main.tex:4450`)**:
   - Section 5.1.3 (`main.tex:4450`) states that for subgrid sizes $z \in \{3, 4, 6\}$, any monochromatic rectangle in a complete $z \times z$ subgrid already appears in its first two rows.
   - While 2-row completeness holds for $z = 3$ (`rectFree_topTwoRows_iff_of_z3` in `OpenProblems.lean`), it fails for $z = 4$ (`subgrid2RowZ4`, rectangle-free top two rows in `isRectFreeColoring_topTwoRows_subgrid2RowZ4`, monochromatic rectangle at $(0, 0), (0, 2), (2, 0), (2, 2)$ in `hasMonochromaticRect_subgrid2RowZ4`) and for $z = 6$ (`subgrid2RowZ6`, rectangle-free top two rows in `isRectFreeColoring_topTwoRows_subgrid2RowZ6`, monochromatic rectangle at $(0, 0), (0, 3), (3, 0), (3, 3)$ in `hasMonochromaticRect_subgrid2RowZ6`).
   - Repaired by restricting the 2-row partial-shift completeness statement to $z \le 3$ (`rectFree_topTwoRows_iff_of_z3`).
