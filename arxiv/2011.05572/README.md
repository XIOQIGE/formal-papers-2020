# Euler Characteristic of the Space of Real Multivariate Irreducible Polynomials (`arXiv:2011.05572v1`)

- **Title**: *Euler characteristic of the space of real multivariate irreducible polynomials*
- **Author**: Trevor Hyde
- **Publication**: *Proceedings of the American Mathematical Society* (2022-03-07), DOI: `https://doi.org/10.1090/proc/15849`
- **Source**: `arXiv:2011.05572v1` (`https://arxiv.org/abs/2011.05572`, submitted `2020-11-09`, `main.tex`)
- **Upstream License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`)
- **Formalization Namespace**: `Papers.arxiv_2011_05572`

## Scope and Overview

This formalization covers all compiled definitions, lemmas, propositions, theorems, and examples in `main.tex` (`arXiv:2011.05572v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. All item numbers below follow the compiled `amsart` numbering under `\setcounter{section}{1}`:

1. **Polynomial spaces and unique factorization stratification** (`Definition 2.1`, `Equation (2.1)`, `Lemma 3.2`): models $\mathrm{Poly}_{\le d, n}(K)$ as the projectivization $\mathbb{P}_K(K[x_1, \dots, x_n]_{\le d}) \simeq_t \mathbb{P}^{\binom{d+n}{n}-1}(K)$, defines the open degree-$d$ locus $\mathrm{Poly}_{d, n}(K)$ and irreducible locus $\mathrm{Irr}_{d, n}(K)$, and proves the UFD stratum homeomorphisms $\mathrm{Poly}_{d, n}(K) = \bigsqcup_{\mu \vdash d} \prod_{j=1}^d \mathrm{Sym}^{m_j(\mu)}(\mathrm{Irr}_{j, n}(K))$.
2. **Higher necklace polynomials and the Higher Cyclotomic Identity** (`Equations (2.2)–(2.3)`, `Definition 2.2`, `Lemma 2.3`, `Theorem 2.4`, `Theorem 1.6`): defines $P_{d, n}(x), M_{d, n}(x) \in \mathbb{Q}[x]$, establishes finite-field point counts $|\mathrm{Poly}_{d, n}(\mathbb{F}_q)| = P_{d, n}(q)$ and $|\mathrm{Irr}_{d, n}(\mathbb{F}_q)| = M_{d, n}(q)$, and proves $\sum_{d \ge 0} P_{d, n}(x) t^d = \prod_{j \ge 1} (1 - t^j)^{-M_{j, n}(x)}$ in $\mathbb{Q}[x]\llbracket t \rrbracket$.
3. **Semialgebraic geometry and compactly supported Euler characteristics** (`Definition 3.1`, `Lemma 3.3`, `Equation (3.1)`, `Theorem 3.4`, `Theorem 1.4`): embeds $\mathrm{Poly}_{\le d, n}(\mathbb{R})$ and $\mathrm{Poly}_{\le d, n}(\mathbb{C})$ as compact semialgebraic sets via projector embeddings, establishes local closedness and semialgebraicity of $\mathrm{Poly}_{d, n}(K)$ and $\mathrm{Irr}_{d, n}(K)$ ($K \in \{\mathbb{R}, \mathbb{C}\}$), applies closed–open scissor additivity and Macdonald's symmetric-power formula to the UFD stratification, and proves $\chi_c(\mathrm{Irr}_{d, n}(\mathbb{R})) = M_{d, n}(-1)$ and $\chi_c(\mathrm{Irr}_{d, n}(\mathbb{C})) = M_{d, n}(1)$.
4. **Balanced base-$p$ expansions and cyclotomic evaluations** (`Definition 4.1`, `Lemma 4.2`, `Theorem 4.4`, `Theorem 1.5`, `Lemma 4.5`, `Lemma 4.6`, `Proposition 4.7`): proves existence and uniqueness of balanced base-$b$ expansions via base-$b$ digits in $\{0, b - 1\}$, establishes Lucas's congruence and the $p$-complementarity dichotomy for $\binom{d+n}{n} \bmod p$, evaluates $M_{d, n}(\zeta_p)$ at primitive $p$-th roots of unity (implying eventual divisibility by $\Phi_p(x)$), and evaluates $M_{d, n}(1)$.
5. **Main theorems and explicit examples** (`Theorem 1.1`, `Theorem 5.1`, `Proposition 5.2`, `Example 1.2`, `Example 1.3`, `Example 4.3`): deduces the closed formula for $\chi_c(\mathrm{Irr}_{d, n}(\mathbb{R}))$ from the balanced binary expansion of $n$, computes $\chi_c(\mathrm{Irr}_{d, n}(\mathbb{C}))$, and verifies the explicit examples $n = 13$, $n = 1$ (via explicit cell homeomorphisms $\mathrm{Irr}_{1, 1}(\mathbb{R}) \simeq_t \mathbb{R}$, $\mathrm{Irr}_{2, 1}(\mathbb{R}) \simeq_t \mathbb{R}^2$, $\mathrm{Irr}_{d, 1}(\mathbb{R}) = \emptyset$ for $d > 2$), and $n = 55$.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
| --- | --- | --- |
| Def. 2.1, Eq. (2.1), Lem. 3.2 | `Papers/arxiv_2011_05572/PolySpace.lean` | `PolyLe`, `Poly`, `Irr`, `polyLeHomeomorphProjectivization`, `poly_eq_compl_range_polyLeInclusion`, `factorDegrees` |
| Sec. 3 (semialgebraic models of $\mathrm{Poly}_{\le d, n}$, $\mathrm{Poly}_{d, n}$, $\mathrm{Irr}_{d, n}$) | `Papers/arxiv_2011_05572/PolySemialgebraic.lean` | `realProjectorEmbed`, `complexProjectorEmbed`, `isSemialgebraic_realProjectorEmbed_poly`, `isSemialgebraic_realProjectorEmbed_compl_irr` |
| Eq. (2.1) (topological UFD strata) | `Papers/arxiv_2011_05572/PolyStratification.lean` | `ufdStratum`, `ufdStratum_indiscrete`, `ufdDecompositionEquiv`, `ufdStratumEquiv`, `ufdStratumHomeomorph` |
| Def. 4.1, Lem. 4.2, Ex. 4.3, Lem. 4.5, Lem. 4.6 | `Papers/arxiv_2011_05572/BalancedBase.lean` | `IsBalancedBaseExpansion`, `HasBalancedBaseExpansion`, `balancedCoeff`, `hasBalancedBaseExpansion_iff_digits`, `existsUnique_isBalancedBinaryExpansion`, `lucas_choose_modEq`, `geom_sum_choose_add_eq_ite` |
| Sec. 2 (Eqs. (2.2)–(2.3), Thm. 2.4, Thm. 1.6), Thm. 4.4, Thm. 1.5, Prop. 4.7 | `Papers/arxiv_2011_05572/HigherNecklace.lean` | `polyCountPoly`, `higherNecklacePoly`, `higher_cyclotomic_identity`, `card_irr_eq_eval_higherNecklacePoly`, `aeval_primitiveRoot_higherNecklacePoly_pow`, `eventually_cyclotomic_dvd_higherNecklacePoly`, `eval_one_higherNecklacePoly` |
| Ex. 1.3 ($n = 1$) | `Papers/arxiv_2011_05572/ExampleUnivariate.lean` | `irrOneOneRealHomeomorph`, `irrTwoOneRealHomeomorph`, `irr_gt_two_one_real_eq_empty`, `compactSupportEulerChar_irr_one_var_real` |
| Def. 3.1, Lem. 3.3, Eq. (3.1) | `Papers/arxiv_2011_05572/PolyEuler.lean` | `isLocallyClosedSemialgebraic_poly_real`, `isLocallyClosedSemialgebraic_irr_real`, `compactSupportEulerChar_poly_real_eq_eval`, `compactSupportEulerChar_poly_complex_eq_eval` |
| Sec. 3 (irreducible-factor filtration) | `Papers/arxiv_2011_05572/PolyFactorFilter.lean` | `CompTuple`, `mulTuple`, `polyFactorFilter`, `isClosed_polyFactorFilter_union_compl`, `isSemialgebraic_realProjectorEmbed_polyFactorFilter_union_compl` |
| Thm. 3.4 proof (UFD stratification scissor additivity) | `Papers/arxiv_2011_05572/PolyEulerStratification.lean` | `compactSupportEulerChar_poly_real_eq_partition_sum`, `compactSupportEulerChar_poly_complex_eq_partition_sum` |
| Thm. 1.1, Ex. 1.2 ($n = 13$), Thm. 1.4, Thm. 3.4, Thm. 5.1, Prop. 5.2 | `Papers/arxiv_2011_05572/MainResults.lean` | `eulerChar_irr_real_eq_eval_higherNecklacePoly`, `eulerChar_irr_complex_eq_eval_higherNecklacePoly`, `eulerChar_irr_real_eq_balancedCoeff`, `eulerChar_irr_13_real`, `eulerChar_irr_complex_eq_ite` |
| Formalization notes counterexamples | `Papers/arxiv_2011_05572/Counterexamples.lean` | `not_finite_compactSupportCohomology_nat_zero`, `chiC_topologistsSineCurve_ne_add`, `prod_k_ge_1_ne_one_div_one_sub_t` |

## Formalization Notes

Source: Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*, *Proceedings of the American Mathematical Society* (2022-03-07), `arXiv:2011.05572v1` (`main.tex`).

### 1. Finite-dimensionality in Definition 3.1 (`main.tex:320-326`)

- **Source statement**: Definition 3.1 defines a topological space $X$ to be *tame* if the compactly supported singular cohomology $H_c^k(X, \mathbb{Q})$ vanishes for all but finitely many $k$, and sets $\chi_c(X) := \sum_{k \ge 0} (-1)^k \dim_{\mathbb{Q}} H_c^k(X, \mathbb{Q})$.
- **Note**: Vanishing of $H_c^k(X, \mathbb{Q})$ for sufficiently large $k$ does not ensure that $\dim_{\mathbb{Q}} H_c^k(X, \mathbb{Q})$ is finite in lower degrees. For the discrete space $\mathbb{N}$ (locally compact and Hausdorff), $H_c^k(\mathbb{N}, \mathbb{Q}) = 0$ for every $k \ge 1$, whereas $H_c^0(\mathbb{N}, \mathbb{Q}) \cong \bigoplus_{n \in \mathbb{N}} \mathbb{Q}$ is infinite-dimensional; moreover, $\mathbb{N} \cong \{\ast\} \sqcup \mathbb{N}$, so no finite integer invariant can satisfy disjoint-union additivity on all spaces whose compactly supported cohomology vanishes in large degrees.
- **Counterexample**: Formalized in `Papers/arxiv_2011_05572/Counterexamples.lean` via `Papers.arxiv_2011_05572.isZero_compactSupportCohomology_nat_succ`, `Papers.arxiv_2011_05572.not_finite_compactSupportCohomology_nat_zero`, and `Papers.arxiv_2011_05572.nonempty_homeomorph_unit_sum_nat`.
- **Resolution**: `TopCat.IsCohomologicallyTame` requires both that $H_c^k(X; \mathbb{Q})$ is finite-dimensional over $\mathbb{Q}$ for every $k \in \mathbb{N}$ and that $H_c^k(X; \mathbb{Q}) = 0$ for all sufficiently large $k$. All spaces considered in the paper satisfy this stronger condition.

### 2. Scope of closed–open additivity in Lemma 3.3 (`main.tex:344-364`)

- **Source statement**: Lemma 3.3 states additivity under disjoint unions (and invokes closed–open scissor additivity $\chi_c(X) = \chi_c(Z) + \chi_c(X \setminus Z)$ in its proof on `main.tex:368-374` and `main.tex:376-382`), multiplicativity under products, and Macdonald's symmetric-power formula $\chi_c(\mathrm{Sym}^m X) = \binom{\chi_c(X) + m - 1}{m}$ for arbitrary tame spaces $X$ and $Y$.
- **Note**: For singular cohomology with compact supports (Hatcher, p. 243, as cited in Definition 3.1), closed–open scissor additivity $\chi_c(X) = \chi_c(Z) + \chi_c(X \setminus Z)$ can fail even for compact Hausdorff spaces whose compactly supported cohomology is finite-dimensional in every degree and vanishes in all positive degrees. For the closed topologist's sine curve
  \[
    S := \bigl\{(x, \sin(1/x)) : x \in (0, 1]\bigr\} \cup \bigl(\{0\} \times [-1, 1]\bigr) \subseteq \mathbb{R}^2
  \]
  and its closed vertical segment $Z := \{0\} \times [-1, 1]$ with open complement $U := S \setminus Z \cong (0, 1]$, all three spaces have finite-dimensional $H_c^k(-; \mathbb{Q})$ vanishing for $k \ge 1$, with $\chi_c(S) = 2$, $\chi_c(Z) = 1$, and $\chi_c(U) = 0$, so $\chi_c(S) = 2 \neq 1 + 0 = \chi_c(Z) + \chi_c(U)$.
- **Counterexample**: Formalized in `Papers/arxiv_2011_05572/Counterexamples.lean` via `Papers.arxiv_2011_05572.isCompact_topologistsSineCurve`, `Papers.arxiv_2011_05572.chiC_topologistsSineCurve`, `Papers.arxiv_2011_05572.chiC_sineSegment`, `Papers.arxiv_2011_05572.chiC_sineGraph`, and `Papers.arxiv_2011_05572.chiC_topologistsSineCurve_ne_add`.
- **Resolution**: In `PaperLib/AlgebraicTopology/CompactSupport/Semialgebraic.lean`, `PaperLib/AlgebraicTopology/CompactSupport/Macdonald.lean`, and `Papers/arxiv_2011_05572/PolyEuler.lean`, Lemma 3.3 is formalized for locally closed semialgebraic spaces (`TopCat.IsLocallyClosedSemialgebraic`, spaces homeomorphic to $S \setminus T$ with $S \subseteq \mathbb{R}^n$ compact semialgebraic and $T \subseteq S$ closed semialgebraic), alongside Hausdorff `TopCat.IsCohomologicallyTame` for disjoint sums. This class contains all affine and projective spaces over $\mathbb{R}$ and $\mathbb{C}$ as well as $\mathrm{Poly}_{\le d, n}(K)$, $\mathrm{Poly}_{d, n}(K)$, and $\mathrm{Irr}_{d, n}(K)$ for $K \in \{\mathbb{R}, \mathbb{C}\}$, and is closed under disjoint unions, products, locally closed semialgebraic decompositions, and symmetric powers.

### 3. Index notation in Definition 4.1 (`main.tex:435-439`) and Theorem 4.4 proof (`main.tex:604`, `main.tex:612`)

- **Source statement**:
  1. Definition 4.1 writes a balanced base-$b$ expansion of $n \ge 1$ as $n = b^{k_{2m}} - b^{k_{2m-1}} + \cdots + b^{k_2} - b^{k_1}$ (`main.tex:437`) while specifying $0 \le k_0 < k_1 < \cdots < k_{2m}$ (`main.tex:439`, which would have $2m + 1$ terms), and states $n \ge 1$ (`main.tex:435`) whereas Lemma 4.2 (`main.tex:444`) applies to $n \ge 0$.
  2. In the proof of Theorem 4.4, the product factorization of $(1 - t)^{-1}$ (`main.tex:604`) and the resulting product (`main.tex:612`) are indexed over $k \ge 1$ rather than $k \ge 0$, omitting the $k = 0$ factor $\frac{1 - t^p}{1 - t}$ (so that for $p = 2$, the $k \ge 1$ product has $t^1$-coefficient $0$ instead of $1$).
- **Counterexample**: For $p = 2$, the inequality $\prod_{k \ge 1} \frac{1 - t^{2^{k+1}}}{1 - t^{2^k}} \neq (1 - t)^{-1}$ in $\mathbb{Q}\llbracket t \rrbracket$ and the equality for $k \ge 0$ are formalized in `Papers/arxiv_2011_05572/Counterexamples.lean` as `Papers.arxiv_2011_05572.prod_k_ge_1_ne_one_div_one_sub_t` and `Papers.arxiv_2011_05572.prod_k_ge_0_eq_one_div_one_sub_t`.
- **Resolution**: `Papers.arxiv_2011_05572.IsBalancedBaseExpansion` uses 0-based strictly increasing sequences $0 \le k_0 < k_1 < \cdots < k_{2m - 1}$ of even length $2m$ (allowing $m = 0$ for $n = 0$), and the proof of `Papers.arxiv_2011_05572.aeval_primitiveRoot_higherNecklacePoly_pow` indexes the base-$p$ digit product over $k \ge 0$.

## Source & Attribution

- **Title**: *Euler characteristic of the space of real multivariate irreducible polynomials*
- **Creator**: Trevor Hyde
- **Copyright**: Copyright © 2020 Trevor Hyde
- **Identifier & Links**: `arXiv:2011.05572v1` (`https://arxiv.org/abs/2011.05572`), published in *Proceedings of the American Mathematical Society* (2022-03-07), DOI `https://doi.org/10.1090/proc/15849`
- **Upstream License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`, legal code at `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Modifications & Adaptation**: This AI-generated Lean 4 formalization (`Papers/arxiv_2011_05572/*.lean` and `README.md`) is an adapted work translating the mathematical definitions, statements, and proofs of `main.tex` (`arXiv:2011.05572v1`) into Lean 4 (licensed under Apache-2.0).
- **Disclaimer & Non-Endorsement**: Distributed without warranties under the terms of `https://creativecommons.org/licenses/by/4.0/legalcode`; no endorsement by Trevor Hyde or the *Proceedings of the American Mathematical Society* is implied.
