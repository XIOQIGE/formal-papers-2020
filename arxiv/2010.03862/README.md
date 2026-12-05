# Explicit Inverse of Confluent and Usual Vandermonde Matrices via Taylor's Expansion

Lean 4 formalization of **New approaches for solving linear confluent Vandermonde systems and
inverse of their corresponding matrices via Taylor's expansion** by **Mohammed Mouçouf** and
**Said Zriaa** (`arXiv:2010.03862v1`).

## Formalization Notes

The notes below record three minor statement and typographical discrepancies observed while
formalizing *New approaches for solving linear confluent Vandermonde systems and inverse of their
corresponding matrices via Taylor's expansion* by Mohammed Mouçouf and Said Zriaa
(`arXiv:2010.03862v1`, `main.tex`). None of these discrepancies
affect the validity of the paper's main inversion theorems once the intended index bounds and
exponents are stated explicitly.

---

### 1. Node-Dependent Derivative-Order Bound in the Hermite Kronecker Delta Identity

- **Source location (`arXiv:2010.03862v1`)**: Section 2, `main.tex`,
  line 71, and proof of Theorem 2.2, lines 147–148.
- **Note**: Line 71 states that the generalized Hermite polynomials $L_{j k_j}(x)[P]$
  satisfy
  $$L_{j k_j}^{(l)}(\alpha_i)[P] = l! \, \delta_{i j} \, \delta_{l k_j}$$
  without specifying an upper bound on the derivative order $l$, and lines 147–148 apply this
  identity at an arbitrary node $x = \alpha_r$ for all
  $l \le \max(m_1 - 1, m_2 - 1, \ldots, m_s - 1)$. At node $\alpha_i$, the factor
  $(x - \alpha_i)^{m_i}$ divides $L_{j k_j}(x)[P]$ for $i \ne j$ (and divides
  $L_{i k_i}(x)[P] - (x - \alpha_i)^{k_i}$ for $i = j$) up to multiplicity $m_i$, so the Kronecker
  delta identity holds for $0 \le l < m_i$. When the multiplicities are unequal and
  $m_i \le l \le \max_q (m_q - 1)$, $L_{j k_j}^{(l)}(\alpha_i)[P]$ can be nonzero. Restricting $l$
  at each node $\alpha_r$ to $0 \le l < m_r$ immediately completes the proof of Theorem 2.2.
- **Counterexample in Lean**: `Papers.arxiv_2010_03862.iterDeriv_hermiteBasisPoly_eval_counterexample`
  in `Papers/arxiv_2010_03862/HermiteBasis.lean`. Over $\mathbb{F} = \mathbb{Q}$ (characteristic
  zero) with distinct nodes $\alpha = (0, 1)$ and positive multiplicities $m = (3, 1)$, taking
  $j = 0$, $k = 0$, $i = 1$, and $l = 1 \le \max(3 - 1, 1 - 1) = 2$ gives
  $L_{0, 0}(x)[P] = 1 - x^3$ and $(L_{0, 0}[P])^{(1)}(\alpha_1) = -3 \ne 0$.
- **Amended statement in Lean**: `Papers.arxiv_2010_03862.iterDeriv_hermiteBasisPoly_eval`
  (with hypothesis `hl : l < m i`) and `Papers.arxiv_2010_03862.hermiteBasis` in
  `Papers/arxiv_2010_03862/HermiteBasis.lean`.

---

### 2. Exponent Typo in the Linear Confluent Vandermonde System

- **Source location (`arXiv:2010.03862v1`)**: Section 2, Equation (2.10) (`main.tex`, line 169).
- **Note**: Equation (2.10) writes the linear confluent Vandermonde system as
  $$\sum_{j=1}^{s} \sum_{k_j=0}^{m_j - 1} x_{j k_j} \binom{r}{k_j} \alpha_j^{r - j} = u_r, \quad 0 \le r \le n - 1,$$
  printing the exponent of $\alpha_j$ as $r - j$ (using the node index $j$) rather than
  $r - k_j$ (using the derivative-order column index $k_j$, matching the confluent block entry
  $\binom{i - 1}{j - 1} \alpha_k^{i - j}$ on line 88 and the solution formula of Corollary 2.5 on
  lines 262–280).
- **Counterexample in Lean**: `Papers.arxiv_2010_03862.confluent_system_literal_exponent_counterexample`
  in `Papers/arxiv_2010_03862/ConfluentInverse.lean`. Over $\mathbb{F} = \mathbb{Q}$ with distinct
  nonzero nodes $\alpha = (2, 3)$, positive multiplicities $m = (2, 1)$, and right-hand side
  $u = (1, 0, 0)$, the unique solution $x$ given by Corollary 2.5 satisfies the intended confluent
  Vandermonde system with $\alpha_j^{r - k_j}$ for all $0 \le r \le 2$, whereas evaluating the
  printed $1$-based sum with $\alpha_j^{r - j}$ at $r = 0$ gives $-19/18 \ne 1 = u_0$.
- **Amended statement in Lean**: `Papers.arxiv_2010_03862.confluentVandermonde_system_iff` and
  `Papers.arxiv_2010_03862.confluentVandermonde_system_eq_mulVec` in
  `Papers/arxiv_2010_03862/ConfluentInverse.lean`.

---

### 3. Intermediate Quadratic Coefficient Display in Example 3.5

- **Source location (`arXiv:2010.03862v1`)**: Section 3, Example 3.5,
  `main.tex`, line 573.
- **Note**: When expanding the fourth Lagrange basis polynomial
  $$s_4(x)[P] = \frac{(x - \alpha_1)(x - \alpha_2)(x - \alpha_3)}{(\alpha_4 - \alpha_1)(\alpha_4 - \alpha_2)(\alpha_4 - \alpha_3)}$$
  in the canonical basis of $\mathbb{F}_3[x]$, line 573 prints the quadratic numerator term as
  $-(\alpha_1 + \alpha_2 + \alpha_4) x^2$ instead of $-(\alpha_1 + \alpha_2 + \alpha_3) x^2$. The
  resulting inverse matrix $K^{-1}$ displayed immediately afterwards on line 582 already uses the
  true $(4, 3)$ entry
  $\frac{-(\alpha_1 + \alpha_2 + \alpha_3)}{(\alpha_4 - \alpha_1)(\alpha_4 - \alpha_2)(\alpha_4 - \alpha_3)}$.
- **Counterexample in Lean**: `Papers.arxiv_2010_03862.exampleUsual_s4_display_typo_counterexample`
  in `Papers/arxiv_2010_03862/UsualVandermonde.lean`. Over $\mathbb{Q}$ at the pairwise distinct
  nodes $\alpha = (1, 2, 3, 4)$, the $x^2$-coefficient of $s_4(x)$ equals $-1$, whereas the printed
  intermediate expression evaluates to $-7/6 \ne -1$.
- **Amended statement in Lean**: `Papers.arxiv_2010_03862.exampleUsual_lagrangeBasis_three` and
  `Papers.arxiv_2010_03862.exampleUsualMatrix_inv` in
  `Papers/arxiv_2010_03862/UsualVandermonde.lean`.

## Source & Attribution

- **Title**: *New approaches for solving linear confluent Vandermonde systems and inverse of their corresponding matrices via Taylor's expansion*
- **Author(s)**: Mohammed Mouçouf, Said Zriaa (M. Moucouf, S. Zriaa)
- **Copyright**: Copyright © 2020 M. Moucouf, S. Zriaa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.03862 (`arXiv:2010.03862v1`, submitted 2020-10-08); arXiv math.RA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, corollaries, mathematical remarks, and symbolic worked
examples in `arXiv:2010.03862v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture
hypotheses. All paper-specific declarations reside in `namespace Papers.arxiv_2010_03862` across
the four modules under `Papers/arxiv_2010_03862/`:

- **Polynomial and rational-function carriers**: bounded-degree polynomial spaces are modeled as
  `Polynomial.degreeLT F n` with bases of type `Module.Basis ι F (Polynomial.degreeLT F n)`,
  rational reciprocals $g_j(x) = P_j(x)^{-1}$ and partial fractions are modeled in `RatFunc F`
  using formal rational-function differentiation `RatFunc.deriv` and evaluation `RatFunc.eval`, and
  Lagrange interpolation polynomials are connected directly to `Lagrange.basis`.
- **Matrix and companion-Jordan carriers**: confluent, two-node, $\mathbf{r}_s$-confluent, and
  usual Vandermonde matrices are modeled as `Matrix` objects over fields of characteristic zero
  (and over general commutative rings or arbitrary fields wherever the algebra permits, such as
  Proposition 2.1, companion-matrix intertwining, and the elementary symmetric Vandermonde inverse
  formula). Companion matrices and Jordan blocks are modeled via `Matrix.kostantCompanion` and
  `Matrix.upperBidiag`.
- **Routine formalization conventions**: $1$-based matrix and node indices in the paper are
  represented using $0$-based `Fin` types (`Fin s`, `Fin (m j)`, `Fin (∑ k, m k)`). In Remark 2.3,
  the partition-of-unity identity $\sum_{j=1}^s L_{j, 0}(x)[R] = 1$ and the resulting proper
  partial-fraction expansion of $1 / R(x)$ include the explicit nonemptiness hypothesis `0 < s`
  (ensuring $\deg R = \sum_j m_j \ge 1$ so $1 \in \mathbb{F}_{n-1}[x]$). Three minor statement/display
  discrepancies in `arXiv:2010.03862v1` are documented with compiling counterexamples and repaired
  theorems in `## Formalization Notes`.

## Module Structure & Source Mapping

| Source section (`arXiv:2010.03862v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2, Eqs. (2.1)–(2.8), Prop. 2.1, Thm. 2.2, Rem. 2.3 | `Papers/arxiv_2010_03862/HermiteBasis.lean` | `shiftedMonomialBasis`, `singleConfluentVandermonde`, `singleConfluentVandermonde_inv`, `nodePoly`, `cofactorPoly`, `invCofactorRatFunc`, `hermiteBasisPoly`, `iterDeriv_hermiteBasisPoly_eval`, `hermiteBasis`, `eq_sum_hermiteBasisPoly`, `sum_hermiteBasisPoly_zero_eq_one`, `inv_nodePoly_eq_sum_partialFractions`, `hermiteBasisPoly_ones_eq_lagrangeBasis` |
| §2, Eq. (2.10), Thm. 2.4, Cor. 2.5, Rem. 2.8, Def. 2.9 | `Papers/arxiv_2010_03862/ConfluentInverse.lean` | `confluentVandermonde`, `confluentInvBlock`, `confluentVandermondeInv`, `confluentVandermonde_inv`, `confluentVandermonde_system_iff`, `monicCompanion`, `confluentJordanForm`, `monicCompanion_nodePoly_eq_conj_confluentJordanForm`, `rConfluentVandermonde`, `rConfluentVandermonde_inv` |
| §2, Cor. 2.6, Ex. 2.7, Ex. 2.10 & benchmark | `Papers/arxiv_2010_03862/TwoNodeExamples.lean` | `hermiteBasisPoly_twoNode_first`, `hermiteBasisPoly_twoNode_second`, `twoNodeConfluentVandermonde`, `twoNodeInvBlockA`, `twoNodeInvBlockB`, `twoNodeConfluentVandermondeInv`, `twoNodeConfluentVandermonde_inv`, `exampleConfluentMatrix_inv`, `exampleRConfluentMatrix_inv`, `threeNode_confluent_benchmark_rat` |
| §3, Eqs. (3.1)–(3.8), Cor. 3.1, Rem. 3.2, Prop. 3.3, Ex. 3.5 | `Papers/arxiv_2010_03862/UsualVandermonde.lean` | `usualVandermonde`, `elemSymmNodes`, `elemSymmDeleted`, `usualVandermonde_inv_apply_eq_elemSymmDeleted`, `usualVandermondeInv`, `usualVandermonde_inv`, `monicCompanion_prod_mulVec_vandermondeCol`, `monicCompanion_prod_eq_conj_diagonal`, `usualVandermonde_system_iff`, `exampleUsualMatrix_inv` |
