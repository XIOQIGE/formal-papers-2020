# Schur Polynomials through Lindström Gessel Viennot Lemma (`arXiv:2003.09215v1`)

Lean 4 formalization of Rui Xiong's preprint [*Schur Polynomials through Lindström Gessel Viennot Lemma*](https://arxiv.org/abs/2003.09215) (`arXiv:2003.09215v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

All line references below refer to the compiled source file
`SchurPolynomialsThroughLGVLemma.tex` of Rui Xiong,
*Schur Polynomials through Lindström Gessel Viennot Lemma* (`arXiv:2003.09215v1`).
Concrete machine-checked counterexamples on genuine carriers for each item are formalized in
`Papers/arxiv_2003_09215/Errata.lean`.

1. **Jacobi–Trudi determinant index (`lines 41, 80, and 101`, )**:
   The text writes $S_\lambda = \det(h_{\lambda_i + i - j})$ rather than
   $S_\lambda = \det(h_{\lambda_i - i + j})$. For $n = 2$, $\lambda = (1, 0)$, and $x = (1, 1)$,
   evaluating `TauCeti.hsymmInt` gives
   $\begin{pmatrix} h_1 & h_0 \\ h_1 & h_0 \end{pmatrix} =
   \begin{pmatrix} 2 & 1 \\ 2 & 1 \end{pmatrix}$ of determinant $0$, whereas
   $\begin{pmatrix} h_1 & h_2 \\ h_{-1} & h_0 \end{pmatrix} =
   \begin{pmatrix} 2 & 3 \\ 0 & 1 \end{pmatrix}$ has determinant $2 = S_{(1,0)}(1,1)$
   (`erratum_jacobiTrudi_index_counterexample`).

2. **Main Lemma inductive diagram arc label (`lines 123–126`)**:
   In the commutative diagram above line 128 (under $m, n > 1$), the horizontal arc
   $(m - 1, n) \to (m, n)$ is labeled $x_m - x_{m+n-1}$ instead of $x_n - x_{m+n-1}$ (which is
   used on line 129 and matches the edge-weight formula $x_j - x_{i+j}$ on line 110). For
   $m = 3$, $n = 2$, and $x = (2, 1, 0, \dots)$, the edge weight `mainWeight x (2, 2) (3, 2)` is
   $x_2 - x_4 = 1$, whereas $x_3 - x_4 = 0$, giving $e(a, b') (x_3 - x_4) + e(a, b'') = 2 \ne 4 =
   e(a, b)$ (`erratum_mainLemma_diagram_label_counterexample`).

3. **Section 3 Step 1 weight-coincidence region (`line 191`)**:
   The text states that after setting $0 = x_{n+1} = x_{n+2} = \cdots$, the edge weights of
   Section 2 coincide with those of Section 1 on $\{(i, j) : i + j \ge n\}$. Because horizontal
   edges $(i, j) \to (i + 1, j)$ have weight $x_j - x_{i+j}$, vanishing of $x_{i+j}$ requires
   $i + j \ge n + 1$; at $n = 2$ and $x = (0, 1, 0, \dots)$, the vertex $(1, 1)$ satisfies
   $1 + 1 = 2 \ge n$, yet `mainWeight x (1, 1) (2, 1) = -1 \ne 0 = jacobiTrudiWeight x (1, 1) (2, 1)`
   (`erratum_step1_region_bound_counterexample`).

4. **Cauchy identity upper horizontal edge weight (`line 233`)**:
   On rows $j \ge n + 1$, the horizontal edge $(i + 1, j) \to (i, j)$ is assigned weight
   $y_{2n - j} - y_{i + 2n - j}$ rather than $y_{2n + 1 - j} - y_{i + 2n + 1 - j}$. At $n = 2$,
   $x = (1, 1, 0, \dots)$, and $y = (1, 3, 0, \dots)$, the printed formula evaluates to
   $y_1 - y_2 = -2 \ne 3 = \text{cauchyWeight}$ at $(i, j) = (1, 3)$, and at $j = 2n = 4$ it
   accesses $y_0$, giving $y_0 - y_1 = -1 \ne -2 = \text{cauchyWeight}$
   (`erratum_cauchy_upper_weight_counterexample`).

5. **Factorial Schur tableau shift index (`line 265`)**:
   Under standard row-column cell coordinates $(i, j) \in \lambda$ (and writing $T$ rather than $A$
   on line 266), the text writes $x_{T(i, j)} - a_{T(i, j) + i - j}$ instead of
   $x_{T(i, j)} - a_{T(i, j) + j - i}$. For $n = 2$, $\lambda = (1, 1)$, $v = (5, 7)$, and
   $a(k) = k$, `TauCeti.BoundedSSYT 2 \lambda` has a unique inhabitant ($T(0, 0) = 1$, $T(1, 0) = 2$
   in 1-indexed letters), yielding $16$ under $T(i, j) + i - j$ whereas `factorialSchurPoly`
   (using $T(i, j) + j - i$) yields $24$, matching
   $\det[(v_i \mid a)^{\lambda_j + n - 1 - j}] / \det(v_i^{n - 1 - j})$
   (`erratum_factorialSchur_index_counterexample`).

6. **Dual Cauchy graph orientation, boundary exponent, and sign factor (`lines 280–296`)**:
   * Lines 280–287 define $V = \{1, \ldots, m + n\} \times \{1, \ldots, m + n - 1\}$ with sources
     $(1, 1), \dots, (1, n)$ and $(m + n, n), \dots, (m + n, m + n - 1)$ and targets
     $(1, n), \dots, (m + n, n)$ — colliding at both $(1, n)$ and $(m + n, n)$, leaving the upper
     row range $[n + 1, m + n - 1]$ empty when $m = 1$, and orienting upper horizontal arcs
     $(i, j) \to (i + 1, j)$ rather than $(i - 1, j)$ down to cut row $n + 1$ in an
     $(n + m + 1)$-row grid.
   * Line 293 writes $(-y_n)^{m+n-1}$ in the first $y$-column of $(*)$ instead of $(-y_1)^{m+n-1}$:
     at $n = m = 2$, $x = (1, 2)$, $y = (3, 5)$, entry `(.inr 1, .inr 0)` of `dualCauchyStarMatrix`
     equals $(-3)^3 = -27$, whereas $(-y_2)^3 = -125$.
   * Lines 290–296 omit the factor $(-1)^{mn}$ on $\det(*)$: for $m = n = 1$ and $x_1 = y_1 = 1$,
     `det (dualCauchyStarMatrix ![1] ![1]) = -2`, whereas
     `(-1)^(1 * 1) * (-2) = 2 = ∑_{μ ⊆ 1×1} s_μ(x) s_{μ'}(y)`
     (`erratum_dualCauchy_sign_and_setup_counterexample`).

7. **Newton interpolation target vertex, divided-difference domain, and example (`lines 309–317, 326, and 334`)**:
   * Lines 309 and 317 place the target at $N = (n, n)$ with $a_i = (i, 1)$ instead of
     $(n + 1, n)$ with $a_k = (k + 1, 1)$: for $n = 1$, $x_0 = 2$, $x_1 = x_2 = 0$,
     $e((1, 0), (1, 1)) = 1 \ne 2 = x_0^1$, whereas $e((1, 0), (2, 1)) = x_0 - x_1 = 2$.
   * Line 326 claims that $e((i, j), b)$ corresponds to a divided difference of $x^n$ for every
     $0 \le i, j \le n$. At $i = 0$ (for $0 < n$), $e((0, j), (n + 1, n)) = 0$ identically because
     every horizontal arc out of column $0$ has weight $x_j - x_{0 + j} = 0$, and for
     $i + j \ge n + 3$ (e.g., $n = 3$, $(i, j) = (3, 3)$) the interval $[j, i + j - 1]$ contains
     at least two indices $\ge n + 1$ where $x_{n+1} = x_{n+2} = \cdots = 0$, leaving classical
     distinct-node divided differences undefined while complete homogeneous evaluation
     `Finset.completeHomog (Finset.Icc j (i + j - 1)) x (n + 1 - i)` remains valid throughout
     $1 \le i \le n + 1$, $0 \le j \le n$.
   * Line 334 writes $\diamondsuit = \frac{x_2^2 - x_3^n}{x_2 - x_3}$ with numerator $x_2^2$ instead
     of $x_2^n$ (`erratum_newton_endpoint_and_diamond_counterexample`).

## Source & Attribution

- **Title**: *Schur Polynomials through Lindstr\"om Gessel Viennot Lemma*
- **Author(s)**: Rui Xiong
- **Copyright**: Copyright © 2020 Rui Xiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.09215 (`arXiv:2003.09215v1`, `SchurPolynomialsThroughLGVLemma.tex`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2003.09215v1` (`SchurPolynomialsThroughLGVLemma.tex`, lines 1–344).
- **Namespace & Carriers**: Every declaration sits inside `namespace Papers.arxiv_2003_09215`, stated directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Digraph`, `TauCeti.ArrowWalk`, `TauCeti.PathTuple`, `YoungDiagram`, `TauCeti.BoundedSSYT`, `TauCeti.diagramSchurPoly`, `TauCeti.schurPoly`, `TauCeti.hsymmInt`, `TauCeti.alternant`, `Matrix.vandermonde`, `Matrix.cauchySubMatrix`, `Finset.completeHomog`, `Finset.dividedDiffEval`, `PowerSeries`).
- **Newton divided-difference scope (`line 326`)**: The lattice-path sum `e((i, j), (n + 1, n))` is identified via `Finset.completeHomog` for all `1 ≤ i ≤ n + 1`, `0 ≤ j ≤ n` (`latticePathWeightSum_mainWeight_eq_completeHomog`) and via `Finset.dividedDiffEval` throughout the non-confluent distinct-node range `i + j ≤ n + 1` (`1 ≤ i ≤ n + 1`, `0 ≤ j ≤ n`), while column `i = 0` vanishes identically (`latticePathWeightSum_mainWeight_zero_fst`) and `i + j ≥ n + 3` enters the tail `x_{n+1} = x_{n+2} = ⋯ = 0`.

## Section-to-Module Map

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1 (, lines 44–61) & Section 2 (Main Lemma, , lines 107–150) | `Digraph` / box LGV bridges, planar lattice digraph, antidiagonal & row cuts, `mainWeight` path sum `(x_t - x_{n+1})⋯(x_t - x_{m+n-1})` and specialization `x_t^{m-1}` | [`LatticeGraph.lean`](Papers/arxiv_2003_09215/LatticeGraph.lean) |
| Section 2 (, lines 155–171) & Section 3 Step 2 (`eq. (3)`, lines 193–200) | Planar antidiagonal crossing lemmas, Vandermonde determinant via LGV, Step 2 transition matrix determinant | [`Vandermonde.lean`](Papers/arxiv_2003_09215/Vandermonde.lean) |
| Section 1 (, lines 71–105) & Section 3 Step 1 (`eq. (1)`, lines 179–192) | Jacobi–Trudi identity `S_λ = det(h_{\lambda_i - i + j})` via LGV and `BoundedSSYT` bijection, Step 1 vertical-prefix shift reduction | [`JacobiTrudiLGV.lean`](Papers/arxiv_2003_09215/JacobiTrudiLGV.lean) |
| Section 3 Main Theorem (`eqs. (2), (4)`, lines 173–219) | Step 2 matrix factorization, Step 3 path evaluation, Jacobi bialternant formula (division-free & field quotient) and `TauCeti` equivalence | [`BialternantLGV.lean`](Papers/arxiv_2003_09215/BialternantLGV.lean) |
| Section 4 (, lines 229–239) | Double-strip Cauchy digraph `cauchyDigraph`, edge weights `cauchyWeight`, upper-strip reflection, and cut decomposition along `y = n + 1/2` | [`CauchyGraph.lean`](Papers/arxiv_2003_09215/CauchyGraph.lean) |
| Section 4 (, lines 221–259) | LGV order-preservation & Young-diagram cut factorization on `cauchyCutoffDigraph`, Cauchy identity (`PowerSeries`, degree `d`, normed-field cutoff limit), and Cauchy determinant | [`CauchyIdentityLGV.lean`](Papers/arxiv_2003_09215/CauchyIdentityLGV.lean) |
| Section 5 (*Factorial Schur polynomials*, lines 262–268) | Shifted falling factorials, diagonal-shift factorial Schur polynomials `S_λ(x \| a)`, bialternant quotient formula via LGV | [`FactorialSchur.lean`](Papers/arxiv_2003_09215/FactorialSchur.lean) |
| Section 5 (*Dual Cauchy identity*, lines 272–303) | Repaired `(n + m + 1)`-row dual Cauchy digraph, walk decompositions, `(n + m) × (n + m)` matrix `(*)` determinant, and LGV proof of `∏(1 + x_i y_j) = ∑ S_λ(x) S_{λ'}(y)` | [`DualCauchyGraph.lean`](Papers/arxiv_2003_09215/DualCauchyGraph.lean), [`DualCauchyMatrix.lean`](Papers/arxiv_2003_09215/DualCauchyMatrix.lean), [`DualCauchyLGV.lean`](Papers/arxiv_2003_09215/DualCauchyLGV.lean) |
| Section 5 (*Newton interpolation formula*, lines 306–335) | Row `y = 0 → 1` cut, `i = 0` vanishing, complete homogeneous / Lagrange divided-difference identification (`j = 0` and `j ≥ 1`), Newton divided-difference expansion for `x_0^n` | [`NewtonInterpolation.lean`](Papers/arxiv_2003_09215/NewtonInterpolation.lean) |
| Formalization notes witnesses | Machine-checked counterexamples on genuine carriers for the seven source discrepancies in `arXiv:2003.09215v1` | [`Errata.lean`](Papers/arxiv_2003_09215/Errata.lean) & `## Formalization Notes` |
