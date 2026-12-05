# Fixed points of a random restricted growth sequence (`arXiv:2012.06891v2`)

Lean 4 formalization of Toufik Mansour and Reza Rastegar, *Fixed points of a random restricted
growth sequence* (`arXiv:2012.06891v2`, `math.CO`, submitted 2020-12-12, updated 2021-06-24),
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on typographical and notational discrepancies observed while formalizing Toufik Mansour and
Reza Rastegar, *Fixed points of a random restricted growth sequence* (`arXiv:2012.06891v2`,
`main.tex`, updated 2021-06-24).

### 1. Secondary Display in the Definition of $R(x, y; q)$ (`main.tex`, Section 1.1, Equation (3), line 236)

- **Source location**: `main.tex` (`arXiv:2012.06891v2`), Section 1.1, Equation (3),
  line 236:
  $$R(x,y;q):=\sum_{n\geq0}([x^n]Q(x,y;q))\frac{x^n}{n!}
  = \sum_{k\geq1} y^k \sum_{n\geq 0} \frac{x^n}{n!} B_n E(\mathcal{F}_n\mid\pi_{(n)}\in\mathcal{R}_{n,k}).$$
- **Note**: The primary Borel definition $\sum_{n\ge 0}([x^n]Q(x,y;q))\frac{x^n}{n!}$ agrees
  with Theorem 1.1 and the initial conditions $R(0, y; q) = R(x, 0; q) = 1$
  (`main.tex:345`). By contrast, the secondary display on the right-hand side of line 236 differs
  from the primary definition in three respects:
  1. It omits the $k = 0$ contribution (`Q_0(x; q) = 1`), so the literal secondary sum evaluates to
     $0$ at $x = 0$ (since $\mathcal{R}_{0,k} = \emptyset$ for all $k \ge 1$), whereas $R(0, y; q) = 1$.
  2. It writes the conditional expectation of $\mathcal{F}_n$ instead of $q^{\mathcal{F}_n}$,
     removing all dependence on $q$.
  3. It multiplies by the Bell number $B_n = |\mathcal{R}_n|$ rather than the Stirling number of
     the second kind $S_{n,k} = |\mathcal{R}_{n,k}|$, whereas
     $P(\pi_{(n)} \in \mathcal{R}_{n,k}) = S_{n,k} / B_n$ yields
     $B_n E(q^{\mathcal{F}_n}\mathbf{1}_{\{\pi_{(n)} \in \mathcal{R}_{n,k}\}}) =
     S_{n,k} E(q^{\mathcal{F}_n} \mid \pi_{(n)} \in \mathcal{R}_{n,k})$.
- **Formalization & Counterexample**:
  - Formalization of the primary definition: `egfFixedPoints` and `egfFixedPointsComplex` in
    `Papers.arxiv_2012_06891.Basic`.
  - Literal secondary expression and discrepancies in `Papers.arxiv_2012_06891.Errata`:
    `errata236LiteralRHS`, `errata236LiteralRHS_zero_left`,
    `errata236_counterexample_zero` (`egfFixedPoints 0 1 2 ≠ errata236LiteralRHS 0 1`, since
    $1 \neq 0$), `errata236_q_dependence` (`egfFixedPoints 1 1 2 ≠ egfFixedPoints 1 1 3`),
    `errata236_not_constant_in_q`, and `bell_two_ne_stirlingSecond_two_one` ($B_2 = 2 \neq 1 = S_{2,1}$).
  - Sharp amended identity: `egfFixedPoints_repaired_eq`, `egfFixedPoints_repaired_zero_zero`, and
    `egfFixedPoints_repaired_term_zero` in `Papers.arxiv_2012_06891.Errata`.

### 2. Nonemptiness of $\mathcal{R}_{0,0}$ (`main.tex`, Section 1.1, line 249)

- **Source location**: `main.tex` (`arXiv:2012.06891v2`), Section 1.1, line 249:
  > Recall that $\mathcal{R}_{n,0}$ is an empty set for $n\geq 0$.
- **Note**: For $n \ge 1$, every restricted growth sequence of length $n$ has $\pi_1 = 1$
  (or $\pi(0) = 0$ in $0$-based indexing), so at least one block is present and
  $\mathcal{R}_{n,0} = \emptyset$. However, at $n = 0$, the empty sequence of length $0$ satisfies
  the restricted growth condition vacuously and has $0$ blocks ($S_{0,0} = 1$), so
  $\mathcal{R}_{0,0}$ is a singleton rather than empty. This is also needed for $Q_0(x; q) = 1$
  (`main.tex:330`), $R_0(x, y) = 1$ (`main.tex:253`), and $R(0, y; q) = 1$ (`main.tex:345`).
- **Formalization & Counterexample**:
  - `rgsWithBlocks_zero_zero_eq_singleton` (`rgsWithBlocks 0 0 = {constZeroRGS 0}`),
    `rgsWithBlocks_zero_zero_nonempty`, `card_rgsWithBlocks_zero_zero`, and the exact threshold
    characterization `rgsWithBlocks_zero_right_eq_empty_iff` (`rgsWithBlocks n 0 = ∅ ↔ 1 ≤ n`)
    in `Papers.arxiv_2012_06891.Errata` (alongside `rgsWithBlocks_zero_right_of_pos` in
    `Papers.arxiv_2012_06891.Basic`).

### 3. Omitted $1 / n!$ Factor in the Displayed Definition of $R_m(x, y)$ (`main.tex`, Section 1.1, line 251)

- **Source location**: `main.tex` (`arXiv:2012.06891v2`), Section 1.1, unnumbered display at line
  251:
  $$R_m(x,y) :=\sum_{n\geq0}\sum_{k=0}^n \sum_{\substack{\pi\in\mathcal{R}_{n,k}\\ \mathcal{F}_\pi=m}}x^ny^k.$$
- **Note**: Line 249 describes $R_m(x, y)$ as the *exponential generating function* for the
  number of sequences in $\mathcal{R}_{n,k}$ with $m$ fixed points, and Corollary 1.2 (`main.tex:254-260`)
  matches the $[q^m]$ coefficient of $R(x, y; q)$, which carries the factor $\frac{x^n}{n!}$. In the
  displayed definition at line 251, $1 / n!$ is omitted. Without $1 / n!$, the literal series does
  not converge at $(m, x, y) = (1, 1, 1)$ because the constant sequence $\pi \equiv 1$ (in
  $1$-based indexing) belongs to $\mathcal{R}_{n,1}$ and has $\mathcal{F}_\pi = 1$ for every
  $n \ge 1$, giving terms bounded below by $1$.
- **Formalization & Counterexample**:
  - Amended definition, summability, series decomposition $R(x, y; q) = \sum_{m=0}^\infty R_m(x, y) q^m$,
    $R_0(x, y) = 1$, and Corollary 1.2: `egfFixedPointsSlice`, `summable_egfFixedPointsSlice`,
    `egfFixedPointsSlice_zero`, `hasSum_egfFixedPointsSlice`, and `egfFixedPointsSlice_eq_sub_integral`
    in `Papers.arxiv_2012_06891.FixedPointSlices`.
  - Divergence counterexample and repaired summability in `Papers.arxiv_2012_06891.Errata`:
    `errata251LiteralTerm`, `one_le_errata251LiteralTerm_one`,
    `errata251_literal_not_summable` (`¬ Summable (errata251LiteralTerm 1 1 1)`),
    `errata251RepairedTerm`, `summable_errata251RepairedTerm`, and `errata251_repaired_summable`.

## Source & Attribution

- **Title**: *Fixed points of a random restricted growth sequence*
- **Author(s)**: Toufik Mansour, Reza Rastegar
- **Copyright**: Copyright © 2020 Toufik Mansour, Reza Rastegar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.06891v2 (`arXiv:2012.06891v2`); arXiv math.CO
  (submitted 2020-12-12, updated 2021-06-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Overview

This formalization covers all definitions, generating-function equations, probabilistic constructions,
theorems, corollaries, and proofs of `arXiv:2012.06891v2` (`main.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Combinatorial foundations (`PaperLib.Combinatorics.Enumerative.RestrictedGrowth` and
  `Basic.lean`)**: $0$-based and $1$-based restricted growth sequences $\mathcal{R}_n$, canonical
  bijection with finite set partitions (`Finpartition`), Bell and Stirling enumeration, Dobiński's
  identity (Equation (1)) and shifted Bell identities (Equation (6)), fixed points $\mathcal{F}_\pi$,
  maximal record-prefix characterization, block slices $\mathcal{R}_{n,k}$, uniform probability mass
  functions $\pi_{(n,k)}$ and $\pi_{(n)}$, ordinary/exponential generating functions $Q_k(X; q)$
  (Equation (2)), $Q(X, Y; q)$, $R(x, y; q)$ (Equation (3)), total fixed-points EGF $T(x)$
  (Equation (4)), and shifted Dobiński series $\Theta_n(t)$ (Equation (6)).
- **Word decomposition & block OGF recurrence (`WordDecomp.lean`, `BlockOGF.lean`)**: exact
  word factorization of $\mathcal{R}_{n,k}$ by $\mathcal{F}_\pi = i$, slice cardinalities,
  rational closed forms for $Q_k(X; q)$ in `PowerSeries ℂ` and on the convergence disk $k\|x\| < 1$,
  and the linear recurrence `(1 - k X) Q_k(X; q) - X Q_{k-1}(X; q) = q^{k-1}(q - 1) X^k`
  (Equation (8)).
- **Bivariate PDE, Theorem 1.1 & fixed-point slices (`BivariateEGF.lean`,
  `FixedPointSlices.lean`)**: bivariate PDE for $Q(X, Y; q)$ in `MvPowerSeries (Fin 2) ℂ`
  (Equation (9)), PDE and boundary conditions for $R(x, y; q)$, integral representation of
  $R(x, y; q)$ (Theorem 1.1), specializations at $q = 1$ and $q = 0$, power-series slice
  decomposition $R(x, y; q) = \sum_{m \ge 0} R_m(x, y) q^m$, $R_0(x, y) = 1$, and Corollary 1.2's
  integral formula for $R_m(x, y)$ ($m \ge 1$).
- **Expected fixed points via $T(x)$ (`ExpectedFixedPoints.lean`)**: integral formula for $T(x)$,
  inductive higher-derivative expansion (Equation (10)) with coefficients $a_{m,i}$ satisfying
  Equation (11), partial-fraction decomposition of the column generating functions $a_i(x)$, and
  Corollary 1.3 (Equation (5)).
- **Stam's urn model & Theorem 1.4 (`StamUrn.lean`, `Distribution.lean`)**: Stam's random box-count
  law $\mu_n$ and sequential ball-placement model, conditional Markov transitions and closed-form
  Stirling distribution for occupied boxes $N_i$ (Equation (12)), stepwise box-label conditional
  distribution, equivalence with the uniform law on $\mathcal{R}_n$, $\mathcal{J}$ characterization
  of $\mathcal{F}_n$, full proof of Theorem 1.4 (Equations (7) and (13)–(15)), and the final
  remark combinatorial identity equating Equations (5) and (7).

Note on non-mathematical figure: Figure 1 (`main.tex:214-226`) displays an
empirical simulation histogram over $20{,}000$ sampled sequences at $n = 50$ and $n = 200$ (with no
accompanying image files in the source archive) and is outside the scope of mathematical theorems.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable foundations | `PaperLib.Combinatorics.Enumerative.RestrictedGrowth` | `Combinatorics.RestrictedGrowthSeq`, `Finpartition.equivRestrictedGrowthSeq`, `Combinatorics.RestrictedGrowthSeq.card_eq_bell`, `Combinatorics.RestrictedGrowthSeq.card_filter_numBlocks_eq_stirlingSecond`, `Real.hasSum_pow_div_factorial_bell`, `Real.hasSum_sub_factorial_pow_bell` |
| Section 1 & Section 1.1 (Equations (1)–(4), (6)) | `Papers.arxiv_2012_06891.Basic` | `IsFixedPoint`, `numFixedPoints`, `maxRecordPrefixLen`, `numFixedPoints_eq_maxRecordPrefixLen`, `rgsWithBlocks`, `uniformRGSBlockPMF`, `uniformRGSPMF`, `fixedPointCountPMF`, `expectedFixedPoints`, `condExpPowFixedPoints`, `ogfFixedPointsBlock`, `ogfFixedPointsBivariate`, `egfFixedPoints`, `egfTotalFixedPoints`, `thetaBell` |
| Section 2 (word decomposition) | `Papers.arxiv_2012_06891.WordDecomp` | `rgsWordEval`, `card_rgsWithBlocks_filter_numFixedPoints_eq_self`, `mem_rgsWithBlocks_and_numFixedPoints_eq_self_iff`, `mem_rgsWithBlocks_and_numFixedPoints_iff_wordDecomp`, `card_rgsWithBlocks_filter_succ_blocks` |
| Section 2 (Equation (8)) | `Papers.arxiv_2012_06891.BlockOGF` | `ogfFixedPointsBlockSlice`, `ogfFixedPointsBlockSlice_self`, `ogfFixedPointsBlockSlice_eq_of_lt`, `ogfFixedPointsBlock_eq`, `ogfFixedPointsBlockSeries_eq`, `ogfFixedPointsBlock_recurrence` |
| Theorem 1.1, Section 2 (Equation (9)) | `Papers.arxiv_2012_06891.BivariateEGF` | `ogfFixedPointsBivariate_pde`, `ogfFixedPointsCoeffX_recurrence`, `egfFixedPoints_pde`, `egfFixedPoints_zero_left`, `egfFixedPoints_zero_mid`, `egfFixedPoints_eq_exp_add_integral`, `egfFixedPoints_one_right`, `egfFixedPoints_zero_right` |
| Corollary 1.2 | `Papers.arxiv_2012_06891.FixedPointSlices` | `egfFixedPointsSlice`, `egfFixedPointsSlice_zero`, `hasSum_egfFixedPointsSlice`, `egfFixedPointsSlice_eq_sub_integral` |
| Corollary 1.3 (Equation (5)), Section 2 (Equations (10), (11)) | `Papers.arxiv_2012_06891.ExpectedFixedPoints` | `egfTotalFixedPoints_eq_integral`, `derivCoeff`, `derivCoeff_recurrence`, `iteratedDeriv_egfTotalFixedPoints_eq_sum_add_integral`, `derivCoeffOGF_eq_sum_partial_fractions`, `derivCoeff_eq_sum_choose`, `expectedFixedPoints_eq_div_bell_mul_iteratedDeriv`, `expectedFixedPoints_eq_alternating_sum` |
| Section 3 (Equation (12)) | `Papers.arxiv_2012_06891.StamUrn` | `stamBoxWeight`, `hasSum_stamBoxWeight`, `stamBoxPMF`, `ballPlacementPMF`, `stamOccupiedCount`, `stamRGS`, `stamLabel`, `numFixedPoints_stamRGS_eq_sup_occupied`, `numFixedPoints_stamRGS_eq_sup_strictMono_label`, `condProbOccupied_recurrence`, `condProbOccupied_eq_stirling_mul_factorial_div`, `condProbLabelGivenOccupied_eq`, `stamAlgorithmPMF_eq_uniformRGSPMF` |
| Theorem 1.4 (Equation (7)), Section 3 (Equations (13)–(15)), final remark | `Papers.arxiv_2012_06891.Distribution` | `condProbFixedPoints`, `hasSum_stamBoxWeight_mul_condProbFixedPoints`, `toReal_fixedPointCountPMF_one`, `toReal_fixedPointCountPMF_of_lt`, `toReal_fixedPointCountPMF_self`, `toReal_fixedPointCountPMF_eq`, `expectedFixedPoints_eq_thetaBell_sum`, `sum_choose_thetaBell_eq_alternating_sum_sub` |
| Formalization notes & concrete checks | `Papers.arxiv_2012_06891.Errata` | `errata236LiteralRHS`, `errata236_counterexample_zero`, `errata236_q_dependence`, `egfFixedPoints_repaired_eq`, `rgsWithBlocks_zero_zero_eq_singleton`, `errata251_literal_not_summable`, `errata251_repaired_summable`, `concrete_rgs_distribution_witness` |
| Umbrella re-export | `Papers.arxiv_2012_06891` | Re-exports all nine paper modules above |
