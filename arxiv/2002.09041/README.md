# Compressed Data Structures for Binary Relations in Practice (`arXiv:2002.09041`)

Lean 4 (`v4.36.0`) formalization of the mathematical data structures, compressed neighborhood query
algorithms, and compressed set-operation algorithms from *Compressed Data Structures for Binary
Relations in Practice* (`arXiv:2002.09041`).

## Scope & Verification Summary

- **Formalized scope**: All mathematical definitions, compact data structures, compressed query
  algorithms, and compressed set-operation algorithms in Sections 1–3 (`main.tex:57-545`), together
  with the `isRelated-True` leaf-depth observation in Section 4.3.2 (`main.tex:823-826`):
  - Abstract binary relations, neighborhood queries, binary matrix operations, and bitmap
    `rank1`/`select1` primitives (`Defs.lean`).
  - Binary Relation Wavelet Trees (BRWTs): canonical bijection with binary matrices, exact
    level-order node characterization, level-width bounds and Figure 1 witness
    (`levelWidth = 11 > 8`), and all four compressed neighborhood queries (`BRWTQueries.lean`).
  - Algorithm 1 (`UnionBRWT`): queue-based breadth-first union over flat BFS bitmaps, including
    termination, queue safety, and bit-for-bit correctness (`BRWTUnion.lean`).
  - Algorithm 4 (`Skip`) and `Copy`: pointer-based subtree traversal, worst-case node-visit bound
    $2^{d+1} - 1$ with tightness witness, and exact prefix invariants (`BRWTSkipCopy.lean`).
  - Algorithms 2–3 (`IntersectBRWT`, `Intersect`) and Table 1 (`Difference`, `Symmetric
    difference`): unified depth-first bit-for-bit correctness over heap-indexed BRWTs
    (`BRWTDepthFirst.lean`).
  - Section 2.1 $k^2$-trees and $k^2$-tree1s: canonical bijections, direct compressed queries and
    set operations, quantitative space separation on all-ones matrices (`1` node vs.
    $\sum_{i=0}^{h} k^{2i}$ nodes), and a joint non-degenerate Figure 1 witness suite
    (`K2Tree.lean`).
- **Outside formal scope**: Section 4 empirical benchmarks, dataset statistics, and runtime/memory
  measurements (`main.tex:546-1121`), as well as the external SIMD/integer-coding compression
  schemes (QMX, Rice-runs) reviewed in Section 2.3 (`main.tex:198-216`).
- **Verification**: All theorems are proved unconditionally under standard Lean axioms with zero
  `sorry`s and zero megatheorem axioms. Four minor pseudocode discrepancies in the compiled LaTeX
  of Algorithm 1, Algorithm 4, and Table 1 are witnessed by compiling counterexample theorems and
  resolved by minimal repairs (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Compressed Data Structures for Binary Relations in Practice*
- **Author(s)**: Carlos Quijada-Fuentes, Miguel R. Penabad, Susana Ladra, Gilberto Gutiérrez
- **Copyright**: Copyright © 2020 Carlos Quijada-Fuentes, Miguel R. Penabad, Susana Ladra, Gilberto Gutiérrez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.09041 (`arXiv:2002.09041`); DOI: https://doi.org/10.1109/ACCESS.2020.2970983
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview & Source Correspondence

All declarations live in `namespace Papers.arxiv_2002_09041` and are exported via
`Papers/arxiv_2002_09041.lean`.

| Compiled source (`main.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| §1 binary relations & queries (`57-105`) | `Defs.lean` | `isRelated`, `successors`, `predecessors`, `rangeNeighborhood`, `BinMatrix`, `rank1`, `select1`, `rank1_select1`, `select1_rank1` |
| §2.2 BRWT & serializations (`166-196, 254-260, 345-350`) | `Defs.lean` | `BRWTTree`, `BRWTTree.IsValid`, `buildBRWT`, `decodeBRWT`, `flattenBFS`, `toHeapBitmaps`, `flatMap_toHeapBitmaps_eq_flattenBFS` |
| §2.2 BRWT canonicality & level width (`166-196, 234-235`) | `BRWTQueries.lean` | `buildBRWT_isValid`, `decodeBRWT_buildBRWT`, `buildBRWT_decodeBRWT`, `levelNodes_buildBRWT_getElem`, `levelWidth_buildBRWT_le`, `levelWidth_one_of_isValid`, `exists_levelWidth_gt_width` |
| §1 & §4.3.2 BRWT queries (`72-80, 121-124, 823-826`) | `BRWTQueries.lean` | `brwtIsRelated_buildBRWT`, `brwtIsRelatedSteps_eq_of_true`, `mem_brwtSuccessors_iff`, `mem_brwtPredecessors_iff`, `mem_brwtRangeNeighborhood_iff` |
| §3.1 Algorithm 1 `UnionBRWT` (`237-314`) | `BRWTUnion.lean` | `unionBRWTLiteral`, `unionBRWTLiteral_underflows_on_valid_brwt`, `unionBRWT`, `unionBRWT_correct` |
| §3.2 Algorithm 4 `Skip` & `Copy` (`317-355, 446-484`) | `BRWTSkipCopy.lean` | `skipBRWTLiteral`, `skipBRWTLiteral_corrupts_pointers`, `skipBRWT`, `skipVisits_le_numNodes`, `exists_skipVisits_eq_numNodes`, `copyBRWT`, `skipAux_spec`, `copyAux_spec` |
| §3.2 Algorithms 2–3 `Intersect` & Table 1 `Difference`/`SymmDiff` (`360-543`) | `BRWTDepthFirst.lean` | `intersectBRWT`, `differenceBRWT`, `symmDiffBRWT`, `differenceBRWTLiteral_corrupts_brwt`, `symmDiffBRWTLiteral_corrupts_brwt`, `dfsSetOpBRWT_correct`, `intersectBRWT_correct`, `differenceBRWT_correct`, `symmDiffBRWT_correct` |
| §2.1 $k^2$-tree, $k^2$-tree1 & Figure 1 (`136-164, 169-190, 234-235`) | `K2Tree.lean` | `K2Tree`, `decodeK2Tree_buildK2Tree`, `buildK2Tree_decodeK2Tree`, `K2Tree1`, `decodeK2Tree1_buildK2Tree1`, `buildK2Tree1_decodeK2Tree1`, `nodeCount_buildK2Tree_allOnes`, `nodeCount_buildK2Tree1_allOnes`, `nodeCount_buildK2Tree1_lt_buildK2Tree_allOnes`, `fig1MatrixA_root_bitmaps_and_levelWidth`, `fig1_joint_nonvacuity` |

## Formalization Notes

During formalization of the compiled pseudocode in `main.tex` (`arXiv:2002.09041`), four
localized transcription slips were identified in the published pseudocode of Algorithms 1 and 4 and
Table 1. Each discrepancy is witnessed by a compiling counterexample theorem on valid BRWTs under
standard Lean axioms, and the corresponding repaired algorithm is proved bit-for-bit correct:

1. **Algorithm 1 (`UnionBRWT`), line 38 (`main.tex:307`)**: The printed leaf-delimiter guard reads
   `if (!isLeaf(pA) ∨ !isLeaf(pB)) ∧ children > 0 then Q_l.Insert(<0,0>)`. Because `pA` and `pB`
   have already been incremented across the last internal node's `b_r` into the leaf segment by the
   time line 38 executes, both `isLeaf(pA)` and `isLeaf(pB)` evaluate to `true` at the end of the
   last internal node. Consequently the final `<0,0>` delimiter is omitted and `Q_l.Remove()` on
   line 34 (`main.tex:303`) underflows an empty queue on the last leaf.
   - *Counterexample*: `Papers.arxiv_2002_09041.unionBRWTLiteral_underflows_on_valid_brwt` (valid
     height-1 BRWTs with 4 rows and 2 columns, returning `none` for every fuel bound).
   - *Repair & proof*: Checking `children > 0` alone (since `children` is incremented only when the
     internal-node guard on line 21 holds) restores the delimiter; proved bit-for-bit correct in
     `Papers.arxiv_2002_09041.unionBRWT_correct`. (Similarly, the loop ranges `0 ... numOfObjects`
     in Algorithms 1 and 2 at `main.tex:273, 371` are interpreted as the `numOfObjects` columns
     `0 ..< numOfObjects`.)

2. **Algorithm 4 (`Skip`), line 10 (`main.tex:460`)**: After computing
   `idCh_right <- (idNode + 2) * 2` on line 9 (`main.tex:459`), line 10 calls
   `Skip(X, pX, idCh_left)` rather than `Skip(X, pX, idCh_right)`.
   - *Counterexample*: `Papers.arxiv_2002_09041.skipBRWTLiteral_corrupts_pointers` (on a valid
     height-1 BRWT with empty left leaf and nonempty right leaf, literal `Skip` advances the left
     child pointer to `1` past length `0` while leaving the right child pointer at `0`).
   - *Repair & proof*: Recursing on `idCh_right` restores the exact pointer-advancement invariant,
     proved in `Papers.arxiv_2002_09041.skipAux_spec`.

3. **Table 1 (`Difference`), lines 496–504 (`main.tex:502, 504`)**: The right-child recursive call
   at `main.tex:502` omits parameter `R` in `RecDifference(...)` (similarly, `Intersect` at
   `main.tex:409` and `RecSymmDiff` at `main.tex:527` also omit `R` in their right-child recursive
   calls), and the `bA_2 = 1, bB_2 = 0` branch at `main.tex:504` calls
   `Copy(A, pA, R, idCh_right)` without setting `kr <- 1` (whereas the symmetric left-child branch
   at `main.tex:496` sets `kl <- 1`). Leaving `kr = 0` records a `0` bit in the parent's `b_r` even
   though a column was copied into the right child, violating the BRWT `rank1`/width invariant and
   dropping right-half entries.
   - *Counterexample*: `Papers.arxiv_2002_09041.differenceBRWTLiteral_corrupts_brwt` (on valid
     height-1 BRWTs, the literal output has `R[1] = [false]` with `0` ones while `R[4] = [true]`
     has length `1`).
   - *Repair & proof*: Passing `R` and setting `kr <- 1` after right-child `Copy` yields exact
     bit-for-bit correctness, proved in `Papers.arxiv_2002_09041.differenceBRWT_correct`.

4. **Table 1 (`Symmetric difference`), lines 519–531 (`main.tex:519, 521, 529, 531`)**: All four
   `Copy` branches omit setting `kl <- 1` (left child) or `kr <- 1` (right child), causing the same
   parent-bitmap/child-length mismatch and dropped entries.
   - *Counterexample*: `Papers.arxiv_2002_09041.symmDiffBRWTLiteral_corrupts_brwt` (on valid
     height-1 BRWTs, the literal output has `R[1] = [false]` with `0` ones while `R[4] = [true]`
     has length `1`).
   - *Repair & proof*: Setting `kl <- 1` after left-child `Copy` and `kr <- 1` after right-child
     `Copy` yields exact bit-for-bit correctness, proved in
     `Papers.arxiv_2002_09041.symmDiffBRWT_correct`.
