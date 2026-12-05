# Formalization of `arXiv:2011.13261`

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of *A Pythagorean theorem for partitioned matrices*
(`arXiv:2011.13261`, `main.tex`).

## Formalization Notes

- **Corollary  (`main.tex`, line 582)**:
  The text prints $U_k \in \mathbb{M}_{d, n_k}$, whereas $|A_k| \in \mathbb{M}_{m_k}$ requires
  $U_k \in \mathbb{M}_{d, m_k}$ (matching Theorem , line 555); formalized with
  `U k : Matrix (Fin d) (Fin (P.colLen k)) ℂ` in `cfc_matrixAbs_le_sum_of_concave_sqrt` and
  `cfc_matrixAbs_le_sum_of_concave_sqrt_rect`.
- **Corollary  (`main.tex`, lines 643–645)**:
  The text defines $r_k$ as the norm of the $k$-th row of $A$, while the displayed inequality prints
  $c_k^p$ (column norm as in Corollary ). Both the row-norm and column-norm lower
  bounds hold mathematically and both are proved (`matrixAbs_rpow_ge_sum_rowNorm_rankOneProj` and
  `matrixAbs_rpow_ge_sum_colNorm_rankOneProj`).

Source: `main.tex` (`arXiv:2011.13261`; Jean-Christophe Bourin
and Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*).

### 1. Endpoint condition `0 ≤ s ≤ 1` in Corollary  (`0 < s ≤ 1` required)

1. **Source location**: `main.tex`, Section 5, Corollary
    (lines 636–640):
   > Let $\mathbb{A} \in \mathbb{M}_{mn}$ be partitioned into a family of $m \times m$ blocks
   > $A_{i,j} \in \mathbb{M}_{n, n}$, let $0 \le s \le 1$ and $p \ge 2$. Then,
   > $\{ \mathrm{Tr}\, |\mathbb{A}|^{ps} \}^{1/s} \ge \sum_{i,j=1}^m \{ \mathrm{Tr}\, |A_{i,j}|^{ps} \}^{1/s}$.

2. **Note**: At $s = 0$, the exponent $1 / s$ is undefined over $\mathbb{R}$, and the
   left-hand side $\{ \mathrm{Tr}\, |\mathbb{A}|^{ps} \}^{1/s}$ does not admit a finite real
   continuous extension as $s \to 0^+$ when $\mathrm{rank}(\mathbb{A}) \ge 2$: for $m = 2$,
   $n = 1$, $p = 2$, and the invertible positive-definite identity matrix
   $\mathbb{A} = I_2 \in \mathbb{M}_2(\mathbb{C})$, the right-hand side equals $2$ for every
   $s > 0$ whereas the left-hand side equals $2^{1/s}$ and diverges to $+\infty$ as $s \to 0^+$.

3. **Compiling Lean witness**:
   `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_grid_unbounded_at_zero` in
   `Papers/arxiv_2011_13261/ConvexConcave.lean` proves on $\mathbb{A} = I_2$ (`A.PosDef`) using
   strictly positive exponents $0 < s \le 1$ that the sum of block trace powers equals $2$ for
   every $s > 0$ while $(\mathrm{Re}\,\mathrm{Tr}(|\mathbb{A}|^{2s}))^{1/s}$ is unbounded above
   on $(0, 1]$ as $s \to 0^+$.

4. **Sharp amended theorem**:
   `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_ge_sum_grid` in
   `Papers/arxiv_2011_13261/ConvexConcave.lean` proves the inequality for every $0 < s \le 1$ and
   $p \ge 2$.

## Source & Attribution

- **Title**: *A Pythagorean theorem for partitioned matrices*
- **Author(s)**: Jean-Christophe Bourin, Eun-Young Lee
- **Copyright**: Copyright © 2024 Jean-Christophe Bourin, Eun-Young Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.13261 (`arXiv:2011.13261`); DOI: https://doi.org/10.1090/proc/15677; Proceedings of the American Mathematical Society (Rank #83)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Shared Matrix-Analysis Foundations (`PaperLib.Analysis.Matrix.UnitaryOrbit.*`)
- `PaperLib/Analysis/Matrix/UnitaryOrbit/Polar.lean`: right matrix modulus `Matrix.matrixAbs`,
  isometric CFC intertwining, tall polar decomposition and Gram conjugation, Bourin–Lee positive
  semidefinite block decompositions, roots-of-unity pinching and direct-sum averages, and Bhatia's
  uniform unitary-orbit average under spectral majorization.
- `PaperLib/Analysis/Matrix/UnitaryOrbit/TraceWeyl.lean`: isometric and block-diagonal
  trace-power invariance, Loewner trace-power monotonicity, Peierls–Bogoliubov trace-power
  concavity, superadditivity ($0 < s \le 1$) and subadditivity ($s \ge 1$) of
  $(\mathrm{Re}\,\mathrm{Tr}(A^s))^{1/s}$, and Weyl additive singular-value inequalities.
- `PaperLib/Analysis/Matrix/UnitaryOrbit/ConvexInequalities.lean`: spectral intertwining,
  monotone/antitone CFC eigenvalue sorting, Bourin–Lee weighted-average unitary-orbit inequalities,
  Aujla–Bourin convex sum inequalities, and concave unitary-orbit sum inequalities.

### Paper Formalization (`Papers.arxiv_2011_13261`)
- `Papers/arxiv_2011_13261/RectPartition.lean`: combinatorial rectangle partitions
  `Papers.arxiv_2011_13261.RectPartition`, row/column compatibility, full-block erasure,
  3-block compatibility, and 4-block dichotomy.
- `Papers/arxiv_2011_13261/Defs.lean`: contiguous submatrix partitions
  `Papers.arxiv_2011_13261.BlockPartition`, block-column direct sums, grid/column/row/border/
  padded constructors, the `5 × 5` four-block non-compatible example, and hyperplane compressions
  `Papers.arxiv_2011_13261.hyperplaneCompression`.
- `Papers/arxiv_2011_13261/Pythagorean.lean`: introductory trace-square identity, ,
  , , , , ,
  , and .
- `Papers/arxiv_2011_13261/Hyperplane.lean`: squared and unsquared ,
  , exact unitary hyperplane compression singular values and `Fin 2` sharpness,
  , and .
- `Papers/arxiv_2011_13261/FourBlocks.lean`: , ,
  , the 3-block ($\sqrt{3}$) and 2-block ($\sqrt{2}$) bounds, sharpness
  witnesses, and a `fiveByFiveFourBlocks` witness.
- `Papers/arxiv_2011_13261/ConvexConcave.lean`: ,  (compatible,
  3-block, and 4-block), , , and –.
- `Papers/arxiv_2011_13261.lean`: paper umbrella re-exporting all six submodules.
- `## Formalization Notes`: endpoint condition `0 < s ≤ 1` in  with
  compiling Lean witnesses.
