# Rainbow and Monochromatic Circuits and Cuts in Binary Matroids (`arXiv:2012.05037v1`)

Lean 4 formalization of **Kristóf Bérczi** and **Tamás Schwarcz**, *Rainbow and monochromatic circuits and cuts in binary matroids* (`arXiv:2012.05037v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Rainbow and monochromatic circuits and cuts in binary matroids*
- **Author(s)**: Kristóf Bérczi, Tamás Schwarcz
- **Copyright**: Copyright © 2020 Kristóf Bérczi, Tamás Schwarcz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05037 (`arXiv:2012.05037v1`, formalized version `arXiv:2012.05037v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, lemma, corollary, and open conjecture in `binary_matroids.tex` (`arXiv:2012.05037v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems:

1. **Background results (Section 2)**:
   - Tutte's excluded-minor characterization of binary matroids (: a finite matroid is binary if and only if it has no $U_{2,4}$-minor, `Matroid.isBinary_iff_not_hasIsoMinor_unif_two_four`).
   - Lucas's weak-map decomposition theorem for rank-preserving reductions of binary matroids (: both the proper-flat form `Matroid.IsBinary.exists_proper_isFlat_isRankPreservingReduction` under looplessness and `Matroid.IsBinary.exists_nonempty_isFlat_isRankPreservingReduction`), together with the equivalence between rainbow circuit-free colorings and reductions to unit-capacity partition matroids.
2. **Standard colorings, binary alternatives, and characterization of binary matroids (Section 3)**:
   - Equivalent characterizations of standard colorings (, `standardPartition_tfae` and `isStandardColoring_tfae`) via prefix cuts, prefix ranks, closed prefix unions, and parallel classes in contractions.
   - The rainbow-circuit / monochromatic-cut and rainbow-cut / monochromatic-circuit alternatives for binary matroids and their color-class corollaries.
   - Restriction and flat-minor permanence of standard/non-standard colorings and the converse characterization of binary matroids as precisely the finite loopless matroids whose rank-preserving rainbow circuit-free colorings are all standard.
3. **Locally strongly base-orderable basis pairs, covering numbers, and graphic matroids (Section 4)**:
   - Greene and Magnanti's partition basis exchange theorem and the characterization of locally strongly base-orderable basis pairs in binary matroids via standard colorings of $M / (B_1 \cap B_2)$ with color classes of size two.
   - The Bérczi–Schwarcz–Yamaguchi partition-reduction conjecture (, stated as the `Prop` definition `Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture`), construction of $2$-coverable binary matroids forcing arbitrarily large color classes in any rank-preserving rainbow circuit-free coloring, general circuit-family bounds on color counts, and the explicit bipartite chain-tail cographic family $G^j_q$ establishing the $\lceil \frac{6}{7} r \rceil$ rank-loss bound (`\corrank`).
   - $(2, 3)$-sparsity of simple graphs admitting rainbow circuit-free colorings with color classes of size at most two, complete characterization of $(2, 3)$-tight graphs admitting such colorings via Henneberg `(H0)` operations from $K_2$ (`\thmho`), and the $3$-prism counterexample showing that the converse of Theorem 9 fails.

### Routine Formalization Conventions

- **Standing finite and loopless assumptions**: Following Section 1 (p. 2: *"every matroid considered in the paper is assumed to be loopless without explicitly mentioning this"*) and Section 2 (finite ground sets), theorems are stated on `Matroid α` with explicit `[M.Finite]`, `[M.Loopless]` (where needed), and `[M.Nonempty]` (when asserting existence of a cut or color class on the ground set).
- **Arithmetic and index bounds**: In , the circuit-intersection bound $|\{C \in \mathcal{C} : |X \cap C| \ge 2\}| \le i - 1$ is stated for $1 \le i \le g - 1$ (sizes of nonempty color classes), avoiding the vacuous $i = 0$ bound $0 \le -1$. In `\thmho`, the edge count $|E| = 2|V| - 3$ is expressed over $\mathbb{Z}$ (`(Nat.card G.edgeSet : ℤ) = 2 * (Fintype.card V : ℤ) - 3`, alongside an explicit `2 ≤ Fintype.card V` natural-number variant) so truncated subtraction on $\mathbb{N}$ does not admit degenerate $|V| \le 1$ graphs.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Sections 1–2 | `PaperLib/Combinatorics/MatroidColoring/RankPreservingReduction.lean` | Reusable rank-preserving matroid reductions, Lucas's proper-flat binary decomposition, Greene–Magnanti partition basis exchange, and the Bérczi–Schwarcz–Yamaguchi partition-reduction conjecture |
| Sections 1, 2, 3.1, 3.3, 4.2 | `Papers/arxiv_2012_05037/Basic.lean` | Rainbow/monochromatic colorings, unit-capacity partition-matroid reduction correspondence, standard colorings, minor lemmas, non-binary Tutte lifting, and circuit-family color bounds |
| Section 4.2 (, `\corrank`) | `Papers/arxiv_2012_05037/RankLossGraph.lean` | Binary/simple/cographic infrastructure on `SimpleGraph.graphicMatroid` and the explicit bipartite chain-tail graph $G^j_q$, spanning-tree partition, $2$-vertex-connectivity, and cut family $\mathcal{C}$ |
| Sections 3.2, 3.3, 4.1, 4.2 (, , , , , , `\corrank`) | `Papers/arxiv_2012_05037/BinaryColoring.lean` | Binary rainbow/monochromatic alternatives, standard-coloring characterization of binary matroids, locally strongly base-orderable basis pairs, high-cogirth $2$-coverable binary matroids, and $\lceil \frac{6}{7} r \rceil$ rank loss |
| Section 4.3 (`\thmho`) | `Papers/arxiv_2012_05037/HennebergZero.lean` | Induced graphic-matroid contractions, Henneberg `(H0)` constructibility and vertex-ordering equivalence, forward direction of Theorem 10 (`\thmho`), and the $3$-prism Laman counterexample |
| Section 4.3 (, `\thmho`) | `Papers/arxiv_2012_05037/GraphicSparsity.lean` | Parallel-contraction characterization for $k \cdot r$-element binary matroids, $(2, 3)$-sparsity under multiplicity-$2$ colorings, Henneberg `(H0)` characterization, and non-converse witness |
| Umbrella | `Papers/arxiv_2012_05037.lean` | Top-level re-export of `Papers.arxiv_2012_05037` |
