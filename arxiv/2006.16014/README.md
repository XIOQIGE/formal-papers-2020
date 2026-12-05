# Bishop Independence on the Surface of a Square Prism

Lean 4 formalization of **Bishop Independence on the Surface of a Square Prism** by Liam H. Harris, Stephanie Perkins, and Paul A. Roach (`arXiv:2006.16014v1`).

## Formalization Notes

All file names, line numbers, and labels below refer to the compiled LaTeX source `Ind_SqPrism_Pre_Sub.tex` (`arXiv:2006.16014v1`).

### 1. Odd-`k` Mixed-Parity Construction (`con_BishInd:nevenmkodd`, lines 159–162)

For `k` odd, `n` even, and `m = k * n + r` odd (so `r` is odd with `1 ≤ r < n`), Construction `con_BishInd:nevenmkodd` places bishops in the `(n + r + 1) / 2`-th column of a chosen `n × m` rectangular face and places two bishops on each adjacent `n × n` square face *"in those cells in the column closest to the chosen `n × m` face"* among the four intersection cells of the open diagonals.

**Discrepancy.** Measuring the `(n + r + 1) / 2`-th column from the left (`z = 0`) end produces an independent set when `k ≡ 1 (mod 4)`, because the two rays emerging from the central column travel `k * n` columns to the opposite square face and arrive with the relative orientation matching the closest intersection column. However, increasing `m` by `2 * n` adds half a lateral perimeter (`2 * n` out of `4 * n`), rotating the arriving rays by `180°` around the prism axis. Thus when `k ≡ 3 (mod 4)`, the literal closest-column placement on the far `n × n` face collides diagonally with the bishop nearest the center of the chosen rectangular column (and measuring the column from the right end `z = m - 1` produces a symmetric collision on the left `n × n` face).

**Verified counterexamples and adjusted formulation (`ConstructionsMixed.lean`).**
- `not_isIndepSet_literalPlacementEvenNOddMK_two_seven` and `not_isIndepSet_literalPlacementEvenNOddMKRight_two_seven` witness collisions on the `2 × 2 × 7` square prism (`k = 3`, `r = 1`) for both left-end and right-end column indexing.
- `not_isIndepSet_literalPlacementEvenNOddMK_four_thirteen` and `not_isIndepSet_literalPlacementEvenNOddMKRight_four_thirteen` witness collisions on the `4 × 4 × 13` square prism (`k = 3`, `r = 1`), where the four open-diagonal intersection cells form a non-corner interior `2 × 2` grid.
- `placementEvenNOddMK` (`card_placementEvenNOddMK`, `isIndepSet_placementEvenNOddMK`) selects the closest intersection column on `rightSq` when `(m / n) % 4 = 1` (agreeing verbatim with `literalPlacementEvenNOddMK` via `placementEvenNOddMK_eq_literal_of_mod_four_eq_one`) and selects the farther open-diagonal intersection column `x = (n - m % n - 1) / 2` on `rightSq` when `(m / n) % 4 = 3`, yielding an independent placement of `2 * n + 3 - r` bishops for every odd `k` (`1 ≤ n ≤ m`).

### 2. Even-`k` Mixed-Parity Construction (`con_BishInd:nkevenmodd`, lines 173–176)

For `k` even (`k ≥ 2` under `n ≤ m`), `n` even, and `m = k * n + r` odd (`r` odd, `1 ≤ r < n`), Construction `con_BishInd:nkevenmodd` places bishops in the `(2 * n + r + 1) / 2`-th column of a chosen `n × m` rectangular face and places two bishops in the open-diagonal intersection column closest to that rectangular face on each adjacent `n × n` square face (plus `2 * r - 2` interior bishops on one `n × n` face).

**Discrepancy.** By the same `180°` half-perimeter shift per increment of `k` by `2`, choosing the closest intersection column on both `n × n` faces produces an independent set when `k ≡ 2 (mod 4)`, whereas when `k ≡ 0 (mod 4)` (including `k = 4`), the bishops placed in the closest column of the far `n × n` face collide diagonally with the central column bishop (under either left-end or right-end column indexing).

**Verified counterexamples and adjusted formulation (`ConstructionsMixed.lean`).**
- `not_isIndepSet_literalPlacementEvenNKEvenMOdd_two_nine` and `not_isIndepSet_literalPlacementEvenNKEvenMOddRight_two_nine` witness collisions on the `2 × 2 × 9` square prism (`k = 4`, `r = 1`) for both left-end and right-end column indexing.
- `not_isIndepSet_literalPlacementEvenNKEvenMOdd_four_seventeen` and `not_isIndepSet_literalPlacementEvenNKEvenMOddRight_four_seventeen` witness collisions on the `4 × 4 × 17` square prism (`k = 4`, `r = 1`) with a non-corner interior `2 × 2` intersection grid.
- `placementEvenNKEvenMOdd` (`card_placementEvenNKEvenMOdd`, `isIndepSet_placementEvenNKEvenMOdd`) selects the closest intersection column on `rightSq` when `(m / n) % 4 = 2` (agreeing verbatim with `literalPlacementEvenNKEvenMOdd` via `placementEvenNKEvenMOdd_eq_literal_of_mod_four_eq_two`) and selects the farther open-diagonal intersection column `x = (n - m % n - 1) / 2` on `rightSq` when `(m / n) % 4 = 0` (together with the `2 * r - 2` interior bishops on `leftSq`), yielding an independent placement of `n + 3 + r` bishops for every even `k ≥ 2` (`1 ≤ n ≤ m`).

### 3. Proof-Text Typo in `thm_BishInd:SquarePrisim` (line 241)

In the proof of Theorem `thm_BishInd:SquarePrisim` (`Ind_SqPrism_Pre_Sub.tex`, line 241), for `n` and `m = k * n + r` even, the closing sentence reads: *"hence an upper bound on the maximum number of bishops that can be placed independently on the board is $|\mathfrak{P}|$ which is $2n-r$ for $k$ odd and $n-r$ for $k$ even."*

**Discrepancy.** Summing the cycle-set counts given earlier in the same sentence for `k` even—namely `2` sets of the first kind each contributing `(n - r) / 2` odd-numbered diagonals and `4` sets of the second kind each contributing `r / 2` odd-numbered diagonals (`0 < r < n`)—gives `|\mathfrak{P}| = 2 * ((n - r) / 2) + 4 * (r / 2) = n + r`, matching both Construction `con_BishInd:nmevenB` (`n + r`) and the sixth case of the theorem statement (`thm_BishInd:SquarePrisim`, line 229). Thus `"n - r"` in the proof text is a sign typo for `n + r`.

**Verified counterexample and proved bound (`Diagonals.lean`, `MainTheorem.lean`).**
- `not_indepNum_le_sub_mod_six_fourteen` proves `¬ (squarePrismBishopGraph 6 14).indepNum ≤ 6 - 14 % 6` (specifically `(squarePrismBishopGraph 6 14).indepNum = 8 > 4 = 6 - 2`).
- `indepNum_squarePrismBishopGraph_le_even_even` and `card_parity_true_diagLabel_even_even` prove the sharp upper bound `n + m % n` (`= n + r`) when `Even n`, `Even m`, and `Even (m / n)`.

## Source & Attribution

- **Title**: *Bishop Independence on the Surface of a Square Prism*
- **Author(s)**: Liam H. Harris, Stephanie Perkins, Paul A. Roach
- **Copyright**: Copyright © 2020 Liam H. Harris, Stephanie Perkins, Paul A. Roach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.16014 (`arXiv:2006.16014v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standing dimension hypotheses**: Following Section 1 of `arXiv:2006.16014v1` (`Ind_SqPrism_Pre_Sub.tex`, line 47), the exact six-case independence formula (`indepNum_squarePrismBishopGraph_eq` / `indepNum_squarePrismBishopGraph_mul_add_eq`) and the `4n`-periodicity equality (`indepNum_squarePrismBishopGraph_add_four_mul`) are proved for all non-degenerate square prisms satisfying `1 ≤ n` and `n ≤ m`. The diagonal-count classification (`card_open_maximalDiagonal`, `card_maximalDiagonal`), closed-diagonal square-face traversal (`closed_maximalDiagonal_passes_both_square_faces`), upper bounds (`indepNum_squarePrismBishopGraph_le`, `indepNum_squarePrismBishopGraph_le_even_even`), and `4n × 4n` band-insertion monotonicity (`embedding_squarePrismBishopGraph_add_four_mul`, `indepNum_squarePrismBishopGraph_le_add_four_mul`) hold for all `1 ≤ n` and `1 ≤ m`.
- **Formalization notes and repairs**: Two mixed-parity constructions (`con_BishInd:nevenmkodd` and `con_BishInd:nkevenmodd`) require selecting the farther open-diagonal intersection column on the opposite square face for half of the congruence classes of `k = m / n` modulo `4`, and the proof of `thm_BishInd:SquarePrisim` contains a sign typo (`n - r` in place of `n + r` for even `k`). See `## Formalization Notes` for details, compiling counterexamples, and verified repairs.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2006_16014/Defs.lean) | Prism faces and unit squares (`PrismFace`, `PrismSquare`), 3D lattice corners and parity (`squareCorners`, `vertexParity`), `localDiagGraph`, `sameFaceLocalDiagGraph`, `IsDiagonal`, `MaximalDiagonal`, `BoundedDiagonal`, `IsClosed`/`IsOpen`, `squarePrismBishopGraph` ($B^3_{n, n, m}$), diagonal non-self-crossing, and diagonal-counting upper bounds. |
| [RayDynamics.lean](Papers/arxiv_2006_16014/RayDynamics.lean) | Cyclic perimeter indexing `rectByPerim`, `IsCuboidCorner`, `stepAcross`, vertex degree bounds, 2-regularity criterion for closed maximal diagonals, and open-diagonal corner characterization. |
| [DiagLabels.lean](Papers/arxiv_2006_16014/DiagLabels.lean) | Canonical finite index type `DiagLabel n m`, exact open (`12`) and total counts, even-case $\mathfrak{P}$-parity count, closed-form square-to-label map `diagId`, step-invariance lemmas, and surjectivity. |
| [Diagonals.lean](Papers/arxiv_2006_16014/Diagonals.lean) | Equivalence `MaximalDiagonal n m ≃ DiagLabel n m`, Lemma `lemma_BishInd:SquareFace` (`closed_maximalDiagonal_passes_both_square_faces`), Lemma `lem_BishInd:SquarePrisim` upper bounds, and the even-even $\mathfrak{P}$-parity upper bound. |
| [OddBelt.lean](Papers/arxiv_2006_16014/OddBelt.lean) | Equatorial and meridian belt parametrizations (`leftH`, `rightH`, `rightV`) and shared `diagId` evaluations for odd `n`. |
| [ConstructionsOddK.lean](Papers/arxiv_2006_16014/ConstructionsOddK.lean) | Construction `con_BishInd:nkodd` (`Odd n`, `Odd (m / n)`, `n ≤ m`): `placementOddNK`, exact cardinality `2n + 4` (`r = 0`) / `2n + 3 - r` (`r > 0`), and independence proof. |
| [ConstructionsOddEven.lean](Papers/arxiv_2006_16014/ConstructionsOddEven.lean) | Construction `con_BishInd:noddkeven` (`Odd n`, `Even (m / n)`, `n ≤ m`): `placementOddNEvenK`, exact cardinality `n + 5` (`r = 0`) / `n + 3 + r` (`r > 0`), and independence proof. |
| [ConstructionsEven.lean](Papers/arxiv_2006_16014/ConstructionsEven.lean) | Constructions `con_BishInd:nmevenA` and `con_BishInd:nmevenB` (`Even n`, `Even m`, `1 ≤ n ≤ m`): `placementEvenNOddK` (`2n - r`), `placementEvenNEvenK` (`n + r`), independence proofs, and `6×6×8` / `6×6×14` benchmarks. |
| [ConstructionsMixed.lean](Papers/arxiv_2006_16014/ConstructionsMixed.lean) | Literal placements and genuine-carrier counterexamples (`2×2×7`, `4×4×13`, `2×2×9`, `4×4×17`) for `con_BishInd:nevenmkodd` and `con_BishInd:nkevenmodd`, plus repaired independent placements `placementEvenNOddMK` (`2n + 3 - r`) and `placementEvenNKEvenMOdd` (`n + 3 + r`). |
| [MainTheorem.lean](Papers/arxiv_2006_16014/MainTheorem.lean) | Lemma `lemma_BishInd:Expand2` (`4n × 4n` band-insertion embedding and `4n`-periodicity), Theorem `thm_BishInd:SquarePrisim` (`indepNum_squarePrismBishopGraph_eq` and `indepNum_squarePrismBishopGraph_mul_add_eq`), concrete benchmarks for all six figure dimensions (`6×6×8`, `6×6×14`, `6×6×9`, `6×6×15`, `5×5×7`, `5×5×12`) and `2×2×7` / `2×2×9`, and the `6×6×14` proof-text typo counterexample. |
