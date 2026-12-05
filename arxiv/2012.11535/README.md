# $p$-Adic Fractal Strings of Arbitrary Rational Dimensions and Cantor Strings (`arXiv:2012.11535v1`)

Lean 4 formalization of Michel L. Lapidus, Hùng Lũ', and Machiel van Frankenhuijsen,
*"$p$-adic fractal strings of arbitrary rational dimensions and Cantor strings"*
(`arXiv:2012.11535v1`), exported via `Papers/arxiv_2012_11535.lean` inside
`namespace Papers.arxiv_2012_11535`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Michel L. Lapidus, Hùng Lũ', and Machiel van Frankenhuijsen, *"$p$-adic fractal strings of
arbitrary rational dimensions and Cantor strings"*, `arXiv:2012.11535v1`
(`main.tex`), together with the counterexamples and repaired
statements verified under standard Lean axioms in `Papers/arxiv_2012_11535/`.

### 1. Iterated Function System Indexing ($\in S$ vs. $\notin S$) in Section 3

- **Source location**: `arXiv:2012.11535v1`, Section 3 (`main.tex`, lines 296–298 and
  400–404) and Subsection 3.1 (`main.tex`, lines 458–461).
- **Statement in source**: The iterated function system of similarity contraction mappings on
  $\mathbb{Z}_p$ is written with digit-block translations indexed by omitted blocks $a + bp \notin S$
  (and $a_M \notin S$ for $m$-digit blocks).
- **Discrepancy and counterexamples**: In the construction (lines 294–296) and in Section 4,
  Lemma 4.6 (`main.tex`, lines 699–703), the omitted blocks $\notin S$ form the first-generation
  balls of the fractal string $\mathcal{L}_p$, whereas the recursive similarity contractions act on
  the retained blocks $\in S$. For $p = 3$ and the diagonal subset $S = \{0, 4, 8\} \subseteq
  \mathrm{Fin}(9)$, indexing the iterated function system over $S^{\mathrm{c}}$ (of cardinality $6$)
  produces a compact attractor of upper box-counting dimension $\frac{\log 6}{2 \log 3} \ne
  \frac{1}{2}$
  (`Papers.arxiv_2012_11535.upperBoxDim_digitSubsetCompact_compl_diagonalDigitSet_three_ne`), and
  applying those omitted-block contractions to the support of the diagonal string in $\mathbb{Z}_3$
  does not reproduce that support
  (`Papers.arxiv_2012_11535.iUnion_image_compl_diagonalDigitSet_three_support_ne`, witnessed by
  $13 = 4 + 9 \cdot 1 \in \mathbb{Z}_3$).
- **Formalized statement**: `Papers.arxiv_2012_11535.digitSubsetIFS` indexes the similarity
  contractions over $s \in S$, yielding the compact Hutchinson attractor
  `Papers.arxiv_2012_11535.attractor_digitSubsetIFS` of box-counting dimension
  $\frac{\log |S|}{m \log p}$ and the self-similar union decomposition
  `Papers.arxiv_2012_11535.preimage_coe_support_digitSubsetString_eq_union` of the string support
  into first-generation balls $c + p^m \mathbb{Z}_p$ ($c \notin S$) together with the retained
  branch images $\varphi_s(\mathcal{L}_{p,m,S})$ ($s \in S$).

### 2. Upper Bound $v \le p^2$ in Corollary 3.2 and Boundary Cases $D \in \{0, 1\}$ in Theorem 3.3

- **Source location**: `arXiv:2012.11535v1`, Section 3, Corollary 3.2 (`main.tex`,
  lines 338–364) and Theorem 3.3 (, `main.tex`, lines 388–420).
- **Statement in source**:
  1. Corollary 3.2 states that for every positive integer $v$ and prime $p$, there exists a
     $p$-adic fractal string $\mathcal{L}_p$ of Minkowski–Bouligand dimension
     $D = \frac{1}{2}\log_p v$ (proved via a subset $S$ of two-digit blocks of cardinality $v$).
  2. Theorem 3.3 states that for every prime $p$ and rational $D = \frac{k}{m} \in [0, 1]$, there
     exists a self-similar $p$-adic fractal string $\mathcal{L}_p$ of dimension $D$ and oscillatory
     period $\mathbf{p} = \frac{2\pi}{m \log p}$.
- **Discrepancy and counterexamples**:
  1. Every $p$-adic fractal string has Minkowski–Bouligand dimension at most $1$
     (`Papers.arxiv_2012_11535.BallFamily.IsFractalString.minkowskiDim_le_one`), so for
     $v > p^2$ (where $\frac{1}{2}\log_p v > 1$) no $p$-adic fractal string of dimension
     $\frac{1}{2}\log_p v$ exists
     (`Papers.arxiv_2012_11535.not_exists_fractalString_half_log_dim_of_gt`).
  2. Every self-similar $p$-adic fractal string in $\mathbb{Z}_p$ satisfies strict bounds
     $0 < D < 1$
     (`Papers.arxiv_2012_11535.BallFamily.IsSelfSimilar.minkowskiDim_pos_and_lt_one`), ruling out
     self-similarity at the endpoints $D = 0$
     (`Papers.arxiv_2012_11535.not_exists_selfSimilar_minkowskiDim_zero`, consistent with
     Remark 4.2 on line 533 and Section 5 on line 840) and $D = 1$
     (`Papers.arxiv_2012_11535.not_exists_selfSimilar_minkowskiDim_one`). Furthermore, because a
     meromorphic geometric zeta function of a $p$-adic fractal string has no poles in
     $\mathrm{Re}(s) \ge 1$
     (`Papers.arxiv_2012_11535.BallFamily.not_mem_complexDimensions_of_re_ge_one`), no $p$-adic
     fractal string of dimension $1$ admits an oscillatory period
     (`Papers.arxiv_2012_11535.not_exists_hasOscillatoryPeriod_minkowskiDim_one`).
- **Formalized statement**:
  1. `Papers.arxiv_2012_11535.exists_fractalString_half_log_dim_iff` establishes for $v \ge 1$
     that a $p$-adic fractal string of dimension $\frac{\log v}{2 \log p}$ exists if and only if
     $v \le p^2$, with oscillatory period $\pi / \log p$ for $1 \le v < p^2$
     (`Papers.arxiv_2012_11535.exists_fractalString_half_log_dim`) and realized at $v = p^2$ by
     the concentric norm-shell string `Papers.arxiv_2012_11535.unitDimShellString`.
  2. `Papers.arxiv_2012_11535.exists_selfSimilar_rat_dim` establishes self-similar strings in
     $\mathbb{Z}_p$ with oscillatory period $\frac{2\pi}{m \log p}$ for all $1 \le k < m$;
     `Papers.arxiv_2012_11535.exists_fractalString_rat_dim_lt_one` covers $0 \le k < m$ with
     oscillatory period $\frac{2\pi}{m \log p}$; and
     `Papers.arxiv_2012_11535.exists_fractalString_rat_dim` realizes every rational dimension
     $k / m \in [0, 1]$ ($0 \le k \le m$, $m \ge 1$) by a $p$-adic fractal string in $\mathbb{Z}_p$.

### 3. Symmetric Partial Sums and Jump-Scale Midpoints in Subsection 4.1

- **Source location**: `arXiv:2012.11535v1`, Subsection 4.1 (`main.tex`, lines 608–615 and
  645–654).
- **Statement in source**: For sufficiently small $\varepsilon > 0$, the inner-tube volumes
  $V_{\mathcal{CS}_p}(\varepsilon)$ and $V_{\mathcal{L}_p}(\varepsilon)$ are expressed as two-sided
  series $\sum_{n \in \mathbb{Z}}$ over the complex dimensions $D + i n \mathbf{p}$.
- **Discrepancy and counterexamples**: Because the $n$-th mode decays as $O(|n|^{-1})$, the family
  over $\mathbb{Z}$ is not unconditionally summable for any $\varepsilon > 0$
  (`Papers.arxiv_2012_11535.not_summable_digitSubsetWaveTerm`), so convergence must be taken via
  symmetric partial sums $\sum_{n = -K}^K$. Moreover, at every discrete jump scale
  $\varepsilon = p^{-Nm}$ ($N \ge 1$, which lies in $(0, 1)$ and tends to $0$ as $N \to \infty$),
  the step-function inner-tube volume $V_{\mathcal{L}}(p^{-Nm}) = p^{-1}(|S|/p^m)^N$ is
  left-continuous whereas the symmetric Fourier partial sums converge to the jump midpoint
  $\frac{1 + p^m / |S|}{2} V_{\mathcal{L}}(p^{-Nm}) > V_{\mathcal{L}}(p^{-Nm})$
  (`Papers.arxiv_2012_11535.tendsto_sum_digitSubsetWaveTerm_of_eq_pow`,
  `Papers.arxiv_2012_11535.tubeVolume_lt_midpoint_of_eq_pow`, and
  `Papers.arxiv_2012_11535.not_tendsto_sum_digitSubsetWaveTerm_tubeVolume_of_eq_pow`).
- **Formalized statement**: For every $\varepsilon \in (0, 1)$ outside the discrete jump set
  $\{p^{-Nm} \mid N \in \mathbb{N}\}$, the symmetric partial sums $\sum_{n = -K}^K$ converge to
  $V_{\mathcal{L}}(\varepsilon)$ as $K \to \infty$
  (`Papers.arxiv_2012_11535.tendsto_sum_digitSubsetWaveTerm_of_ne_pow` and
  `Papers.arxiv_2012_11535.tendsto_waveSeries_cantorString_of_two_lt`).

### 4. Base-$p$ Exponent Shift ($p^{-(i+1)}$ vs. $p^{-i}$) for $\mathcal{C}_p^* \subseteq [0, 1]$

- **Source location**: `arXiv:2012.11535v1`, Subsection 4.2 (, `main.tex`,
  lines 725–730).
- **Statement in source**: The archimedean base-$p$ Cantor set $\mathcal{C}_p^* \subseteq [0, 1]$ is
  written as $\{a_0 + a_1 p^{-1} + a_2 p^{-2} + \cdots \mid a_i \in \{0, 2, \dots, p - 1\}\}$.
- **Discrepancy and counterexample**: With unshifted exponents $p^{-i}$ starting at $i = 0$, taking
  $a_0 = 2$ and $a_i = 0$ for $i \ge 1$ gives $\sum_{i=0}^\infty a_i p^{-i} = 2 \notin [0, 1]$ for
  every $p > 2$ (`Papers.arxiv_2012_11535.exists_unshifted_even_base_series_not_mem_Icc`).
- **Formalized statement**: Indexing the fractional base-$p$ expansion as
  $\sum_{i=0}^\infty a_i p^{-(i+1)}$ (`Papers.arxiv_2012_11535.evenDigitRealEval` and
  `Papers.arxiv_2012_11535.archimedeanCantorSet`, matching the ternary expansion on line 154)
  places $\mathcal{C}_p^*$ inside $[0, 1]$, recovers the classical ternary Cantor set at $p = 3$
  (`Papers.arxiv_2012_11535.archimedeanCantorSet_three_eq_cantorSet`), induces the homeomorphism
  $\mathcal{C}_p^* \simeq_t \mathcal{C}_p$
  (`Papers.arxiv_2012_11535.archimedeanCantorHomeomorphPadic`), and decomposes
  $\mathcal{CS}_p^* = [0, 1] \setminus \mathcal{C}_p^*$ into open intervals of lengths $p^{-(n+1)}$
  with multiplicities $\frac{p - 1}{2}\bigl(\frac{p + 1}{2}\bigr)^n$ matching $\mathcal{CS}_p$
  (`Papers.arxiv_2012_11535.cantorComponentEquivBall`).

### 5. Adèlic Product Metric and Simultaneous vs. Single-Prime Contractions in Theorem 4.8

- **Source location**: `arXiv:2012.11535v1`, Subsection 4.3 (`main.tex`, lines 763–785,
  proof of Theorem 4.8).
- **Statement in source**: The adèlic iterated function system $\Phi = \{\Phi_2, \Phi_3, \dots\}$ is
  described via single-prime branch families $\Phi_p$ acting trivially at all primes $q \ne p$,
  asserted to be a contraction in the Hausdorff metric induced by $\prod_{p=2}^\infty |\cdot|_p$ on
  $\mathbb{A}_0$ and to satisfy $\Phi(\prod_p \mathcal{C}_p) = \prod_p \Phi_p(\mathcal{C}_p)$.
- **Discrepancy and counterexamples**: On $\prod_p \mathbb{Z}_p \subseteq \mathbb{A}_0$, the
  multiplicative product $\prod_p |x_p|_p$ vanishes on nonzero non-units and violates the triangle
  inequality
  (`Papers.arxiv_2012_11535.exists_integralFiniteAdeles_ne_zero_norm_eq_zero_and_not_subadditive`).
  Moreover, while single-prime branches fixing $q \ne p$ satisfy union invariance
  (`Papers.arxiv_2012_11535.iUnion_image_adelicSinglePrimeIFS` and
  `Papers.arxiv_2012_11535.iUnion₂_image_adelicSinglePrimeIFS`), no single-prime branch is a
  strict metric contraction on $\prod_p \mathbb{Z}_p$
  (`Papers.arxiv_2012_11535.not_contractingWith_adelicSinglePrimeIFS`).
- **Formalized statement**: Endowing $\prod_p \mathbb{Z}_p$ with the product-topology-compatible
  compact ultrametric `Papers.arxiv_2012_11535.AdelicIntSpace`
  ($d(x, y) = \sup_p p^{-1}\|x_p - y_p\|_p$) and using the simultaneous product branches
  `Papers.arxiv_2012_11535.adelicProductIFS` yields a strict $(1 / 2)$-contraction
  `Papers.arxiv_2012_11535.contractingWith_adelicHutchinsonOp` on nonempty compact subsets whose
  action satisfies $\Phi(\prod_p A_p) = \prod_p \Phi_p(A_p)$
  (`Papers.arxiv_2012_11535.iUnion_image_adelicProductIFS_pi`) with unique compact fixed point
  $\mathcal{C}_{\mathbb{A}_0}$ (`Papers.arxiv_2012_11535.adelicCantor_selfSimilar`).

### 6. Restricted vs. Unrestricted Adèlic Euler Product in Section 5

- **Source location**: `arXiv:2012.11535v1`, Section 5 (`main.tex`, lines 825–839).
- **Statement in source**: For $p$-adic Euler strings $\mathcal{E}_p = \bigcup_{n=0}^\infty (a_n +
  p^n \mathbb{Z}_p)$ with $\zeta_{\mathcal{E}_p}(s) = (1 - p^{-s})^{-1}$, the Cartesian product
  $\prod_{p \in \mathcal{P}} \mathcal{E}_p$ is described directly as a subset of $\mathbb{A}_0$.
- **Discrepancy and counterexamples**: Any $p$-adic fractal string with ball volumes $p^{-n}$
  ($n \ge 0$) has normalized additive Haar volume $\sum_{n=0}^\infty p^{-n} = \frac{p}{p - 1} > 1 =
  \mu_p(\mathbb{Z}_p)$, so $\mathcal{E}_p \not\subseteq \mathbb{Z}_p$
  (`Papers.arxiv_2012_11535.not_support_subset_closedBall_zero_one_of_euler_volumes` and
  `Papers.arxiv_2012_11535.not_support_eulerString_subset_closedBall_zero_one`), and the
  unrestricted Cartesian product $\prod_{p \in \mathcal{P}} \mathcal{E}_p$ contains sequences with
  $\|x_p\|_p > 1$ at every prime $p$, violating the cofinite integrality condition of $\mathbb{A}_0$
  (`Papers.arxiv_2012_11535.exists_pi_eulerString_not_cofinite_integral`).
- **Formalized statement**: Restricting to $\mathbb{A}_0$ defines
  `Papers.arxiv_2012_11535.adelicEulerString`
  ($\{x \in \mathbb{A}_0 \mid \forall p,\; x_p \in \mathcal{E}_p\}$), which partitions into pairwise
  disjoint compact-open adèlic balls `Papers.arxiv_2012_11535.adelicEulerComponent` indexed by
  $N \in \mathbb{N}_+$ of global volume $\prod_p p^{-v_p(N)} = N^{-1}$
  (`Papers.arxiv_2012_11535.adelicEulerString_eq_iUnion_adelicEulerComponent` and
  `Papers.arxiv_2012_11535.tprod_ballVolume_eulerString_factorization`), matching both the Euler
  product and the Dirichlet series of $\zeta(s)$
  (`Papers.arxiv_2012_11535.tprod_eulerZeta_eq_riemannZeta` and
  `Papers.arxiv_2012_11535.tsum_tprod_ballVolume_eulerString_cpow_eq_riemannZeta`).

## Source & Attribution

- **Title**: *$p$-adic fractal strings of arbitrary rational dimensions and Cantor strings*
- **Author(s)**: Michel L. Lapidus, Hùng Lũ', Machiel van Frankenhuijsen
- **Copyright**: Copyright © 2020 Michel L. Lapidus, Hùng Lũ', Machiel van Frankenhuijsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11535 (`arXiv:2012.11535v1`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, and quantitative
remarks in `arXiv:2012.11535v1` (Sections 2–5) are formalized on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers ($\mathbb{Q}_p$, $\mathbb{Z}_p$, normalized additive Haar measure
`TauCeti.localAddHaar ℚ_[p]`, `IsDedekindDomain.FiniteAdeleRing ℤ ℚ`,
`IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ`, `NumberField.AdeleRing ℤ ℚ`,
Hutchinson iterated function systems, metric box-counting dimensions,
meromorphic orders, simple-pole residues, symmetric Dini Fourier partial sums, and `riemannZeta`)
and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external axioms or unproved hypotheses. Expository prose in Section 1, the open research questions
at the end of Subsection 3.1, and the outlook in Section 6 are non-theorem commentary. Statement
discrepancies in the preprint together with formalized counterexamples and adjusted formulations are
documented in `## Formalization Notes`.

## Module Map

| Module | Sections | Summary |
|:--- |:--- |:--- |
| `ValuationsAndExpansions.lean` | §2, §3 | Archimedean and $p$-adic logarithmic valuations on $\mathbb{Q}$, Ostrowski's theorem, Artin–Whaples sum and product formulas, unit-ball subring $\mathbb{Z}_p \subseteq \mathbb{Q}_p$, total disconnectedness of $\mathbb{Z}_p$, and unique base-$p$ power-series and Laurent expansions. |
| `AdelicPreliminaries.lean` | §2 | Ring and topological decompositions of $\mathbb{A}_0$ and $\mathbb{A}_{\mathbb{Q}} \simeq \mathbb{R} \times \mathbb{A}_0$, compact ultrametric integral adèles $\prod_p \mathbb{Z}_p$, Tate's basic open compact balls $\prod_p p^{r_p}\mathbb{Z}_p$, and cofinite prime-power convergence lemmas. |
| `PadicFractalStrings.lean` | §2–§4.1 | Normalized additive Haar ball measures on $\mathbb{Q}_p$, `BallFamily`, `IsFractalString`, inner $\varepsilon$-tubes, Minkowski–Bouligand dimension bounds $0 \le D \le 1$, Minkowski measurability, and Cesàro average Minkowski content. |
| `ComplexDimensions.lean` | §3–§4 | Meromorphic geometric zeta functions, complex dimensions, oscillatory periods, similarity contractions on $\mathbb{Z}_p$, and strict bounds $0 < D < 1$ for self-similar $p$-adic fractal strings. |
| `DigitSubsetCompact.lean` | §3–§4.2 | Base-$p^m$ block digits, $m$-digit subset iterated function systems, Hutchinson attractors in $\mathbb{Z}_p$, exact upper and lower box-counting dimensions $\frac{\log |S|}{m \log p}$, and box-counting dimension $1$ of $\mathbb{Z}_p$. |
| `DigitSubsetString.lean` | §3–§4.2 | Complementary $m$-digit subset $p$-adic fractal strings $\mathcal{L}_{p,m,S}$, self-similar union decomposition, Haar measure $1$, self-similarity iff $2 \le |S|$, diagonal dimension-$1/2$ string, and $p$-adic Cantor sets $\mathcal{C}_p$ and strings $\mathcal{CS}_p$. |
| `ArchimedeanCantorSmith.lean` | §4.2, §4.4 | Archimedean base-$p$ Cantor sets $\mathcal{C}_p^*$ and strings $\mathcal{CS}_p^*$ in $[0, 1]$, Smith's general Cantor sets $\mathcal{C}_m$ and strings $\mathcal{CS}_m$ ($m > 2$), specialization to `cantorSet` at $p = 3$ / $m = 3$, and $\zeta_{\mathcal{CS}_m}(s) = (m^s + 1 - m)^{-1}$. |
| `DigitSubsetZeta.lean` | §3, §4, §4.2 | Closed-form geometric zeta functions, simple-pole residues, diagonal dimension-$1/2$ theorem, norm-shell dimension-$1$ string, rational and logarithmic dimension realizations across $[0, 1]$, $2$-adic and odd-prime $p$-adic Cantor string theorems, and $\mathcal{C}_p^* \simeq_t \mathcal{C}_p$. |
| `WaveAndMinkowskiContent.lean` | §4, §4.1 | Prime-limit asymptotics $D_{\mathcal{CS}_p} \to 1$ and $2\pi/\log p \to 0$, step-function tube volumes, Minkowski non-measurability, average Minkowski content and residue identities, and symmetric Dini Fourier geometric-wave tube formulas off and at jump scales. |
| `AdelicSelfSimilarStrings.lean` | §2, §3.1, §4.3, §4.4 | Connectedness contrast between $\mathbb{A}_0$ and $\mathbb{A}_{\mathbb{Q}}$, simultaneous product Hutchinson contractions on $\prod_p \mathbb{Z}_p$, $\mathcal{L}_{1/2}$, $\mathcal{CS}_{\mathbb{A}_0}$ and $\mathcal{C}_{\mathbb{A}_0}$, $\mathcal{CS}_{\mathbb{A}}$, and $s = 1$ convergence characterizations of their global zeta products. |
| `PadicEulerString.lean` | §5 | $p$-adic Euler strings $\mathcal{E}_p$, Haar volume $p/(p-1)$, dimension $0$, non-self-similarity, $\zeta_{\mathcal{E}_p}(s) = (1 - p^{-s})^{-1}$, simple-pole residues $1/\log p$, and Haar-volume obstruction $\mathcal{E}_p \not\subseteq \mathbb{Z}_p$ and $\prod_p \mathcal{E}_p \not\subseteq \mathbb{A}_0$. |
| `AdelicEulerStrings.lean` | §5, §5.1 | Restricted adèlic Euler string $\mathcal{E}_{\mathbb{A}_0} \subseteq \mathbb{A}_0$, $\mathbb{N}_+$-indexed compact-open components of global volume $N^{-1}$, Euler product and Dirichlet series identification with $\zeta(s)$, harmonic string measure $h$, and $\mathcal{E}_{\mathbb{A}}$ with $\zeta(s)^2$. |
