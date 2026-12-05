# Higher-Order Commuting Difference Operators of Type $A$ (`arXiv:2012.03135`)

Lean 4 formalization of Masatoshi Noumi and Ayako Sano, *"An infinite family of higher-order difference operators that commute with Ruijsenaars operators of type A"*, `arXiv:2012.03135` (DOI: [`10.1007/s11005-021-01435-9`](https://doi.org/10.1007/s11005-021-01435-9)).

## Formalization Notes

Formalization of Masatoshi Noumi and Ayako Sano, *"An infinite family of higher-order difference operators that commute with Ruijsenaars operators of type A"*, `arXiv:2012.03135` (DOI: `10.1007/s11005-021-01435-9`), uncovered seven literal formula discrepancies in `main.tex`. Each item below cites the compiled source location, states the discrepancy and verified mathematical statement, and provides a compiling counterexample theorem (proved strictly under standard Lean axioms) alongside the repaired Lean theorem inside `namespace Papers.arxiv_2012_03135`.

### 1. Sign of $[3\kappa]D_3$ in the $l = 3$ Wronski Recurrence — eq. (1.18), `main.tex:287`

- **Compiled statement (`main.tex:287`, `arXiv:2012.03135`)**: The third line of equation (1.18) prints
  $$[3\delta]H_3 - [\kappa + 2\delta]D_1 H_2 + [2\kappa + \delta]D_2 H_1 + [3\kappa]D_3 = 0.$$
- **Discrepancy and repair**: In Theorem 1.2 / eq. (1.14), the $r = 3$, $s = 0$ summand has $(-1)^3 = -1$, so the final term is $-[3\kappa]D_3$ (which agrees with $+\frac{[3\kappa]}{[3\delta]}D_3$ in eq. (1.19), line 310).
- **Counterexample (`f = id`, `n = 3`, `δ = 1`, `κ = 2`)**: `Papers.arxiv_2012_03135.not_wronski_recurrence_three_literal_plus` (`Papers/arxiv_2012_03135/ExplicitRelations.lean`).
- **Verified formula**: `Papers.arxiv_2012_03135.wronski_recurrence_three` (`Papers/arxiv_2012_03135/WronskiRecurrence.lean`).

### 2. Numerator Factor of $D_2 D_1$ in $H_3$ — eq. (1.19), `main.tex:302`

- **Compiled statement (`main.tex:302`, `arXiv:2012.03135`)**: The $D_2 D_1$ term in equation (1.19) prints
  $$-\frac{[2\kappa][\kappa + \delta]}{[2\delta][3\delta]}D_2 D_1.$$
- **Discrepancy and repair**: Solving eq. (1.18) recursively via $[\kappa + 2\delta] D_1 H_2$ (equivalently, specializing Proposition 1.4 /  at composition $(2, 1)$) produces $[\kappa + 2\delta]$ rather than $[\kappa + \delta]$ in the numerator, i.e., $-\frac{[2\kappa][\kappa + 2\delta]}{[2\delta][3\delta]}D_2 D_1$.
- **Counterexample (`f = id`, `n = 3`, `δ = 1`, `κ = 2`)**: `Papers.arxiv_2012_03135.not_higherRuijsenaarsOp_three_literal_kappa_add_delta` (`Papers/arxiv_2012_03135/ExplicitRelations.lean`).
- **Verified formula**: `Papers.arxiv_2012_03135.higherRuijsenaarsOp_three` (`Papers/arxiv_2012_03135/WronskiRecurrence.lean`).

### 3. Bottom-Left Entry $D_l^{(1)}$ vs. $D_l^{(l)}$ in the Hessenberg Matrix — eq. (3.4), `main.tex:831`

- **Compiled statement (`main.tex:831`, `arXiv:2012.03135`)**: The explicit $l \times l$ Hessenberg matrix in equation (3.4) prints $D_l^{(1)}$ in its $(l, 1)$ bottom-left position.
- **Discrepancy and repair**: For $l \ge 2$, $D_l^{(1)}$ falls outside the index range $0 \le r \le l$ of eq. (3.1), and evaluating the coefficient formula $\frac{[r\kappa + (l-r)\delta]}{[l\delta]}D_r$ with $r = l$ and $l$-parameter $1$ disagrees with the $(l, 1)$ entry $D_l^{(l)}$ specified by $\det(D_{i-j+1}^{(i)})_{i,j=1}^l$ on line 835 and Proposition 1.3.
- **Counterexample (`f = id`, `n = 2`, `l = 2`, `δ = 1`, `κ = 2`)**: `Papers.arxiv_2012_03135.not_higherRuijsenaarsOp_two_eq_det_literal_bottom_left` (`Papers/arxiv_2012_03135/ExplicitRelations.lean`).
- **Verified formula**: `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_det` and `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_det_rescaled` (`Papers/arxiv_2012_03135/ExplicitRelations.lean`).

### 4. Power of $z$ in the Trigonometric $\delta$-Shifted Factorial — eq. (5.1), `main.tex:983`

- **Compiled statement (`main.tex:983`, `arXiv:2012.03135`)**: With $[x] = e(x/2) - e(-x/2)$, $z = e(x)$, and $q = e(\delta)$, equation (5.1) prints
  $$[x]_k = (-1)^k q^{-\frac{1}{2}\binom{k}{2}} z^{-\frac{1}{2}} (z; q)_k.$$
- **Discrepancy and repair**: Since each factor $[x + j\delta] = -z^{-1/2} q^{-j/2} (1 - q^j z)$ contributes $z^{-1/2}$, the $k$-fold product carries $z^{-k/2}$ rather than $z^{-1/2}$.
- **Counterexamples (`Im(δ) > 0`)**: `Papers.arxiv_2012_03135.not_thetaShiftFac_trigTheta_literal_half` ($k = 0$, $x = 1/3$, $\delta = i$) and `Papers.arxiv_2012_03135.not_thetaShiftFac_trigTheta_literal_half_two` ($k = 2$, $x = 1/4$, $\delta = i$) (`Papers/arxiv_2012_03135/TrigonometricOperators.lean`).
- **Verified formula**: `Papers.arxiv_2012_03135.thetaShiftFac_trigTheta` (`Papers/arxiv_2012_03135/TrigonometricOperators.lean`).

### 5. Normalization Exponent of $t$ Relating $D_r^x$ and $\mathcal{D}_r^z$ — eq. (5.2), `main.tex:1000`

- **Compiled statement (`main.tex:1000`, `arXiv:2012.03135`)**: Equation (5.2) prints $D_r^x = t^{-\frac{1}{2} r(n - r)} \mathcal{D}_r^z$.
- **Discrepancy and repair**: Because $\mathcal{D}_r^z$ in eq. (5.3) carries an explicit prefactor $t^{\binom{r}{2}}$ while the $r(n - r)$ pairwise ratios $\frac{[x_i - x_j + \kappa]}{[x_i - x_j]} = t^{-1/2} \frac{t z_i - z_j}{z_i - z_j}$ produce $t^{-r(n - r)/2}$, compensating for $t^{\binom{r}{2}}$ yields $t^{-\frac{1}{2} r(n - r) - \binom{r}{2}} = t^{-\frac{1}{2} r(n - 1)}$.
- **Counterexample (`n = 2`, `r = 2`, `δ = i`, `κ = 1/3`)**: `Papers.arxiv_2012_03135.not_ruijsenaarsOp_trigTheta_literal_exponent` (`Papers/arxiv_2012_03135/TrigonometricOperators.lean`).
- **Verified formula**: `Papers.arxiv_2012_03135.ruijsenaarsOp_trigTheta_eq` (`Papers/arxiv_2012_03135/TrigonometricOperators.lean`).

### 6. Sign of the $q$-Exponent Relating $H_l^x$ and $\mathcal{H}_l^z$ — eq. (5.2), `main.tex:1002`

- **Compiled statement (`main.tex:1002`, `arXiv:2012.03135`)**: Equation (5.2) prints $H_l^x = q^{-\frac{1}{2} l} t^{-\frac{1}{2} l n} \mathcal{H}_l^z$.
- **Discrepancy and repair**: The difference-product ratio $\Delta(x + \mu\delta)/\Delta(x)$ contributes $q^{-\frac{1}{2}(n - 1)l}$, whereas the $n^2$ ratios of $\delta$-shifted factorials in $H_\mu(x)$ contribute $q^{+\frac{1}{2} nl} t^{-\frac{1}{2} nl}$; combining both gives $q^{+\frac{1}{2} l} t^{-\frac{1}{2} ln} \mathcal{H}_l^z$.
- **Counterexample (`n = 1`, `l = 1`, `δ = i`, `κ = 1/3`)**: `Papers.arxiv_2012_03135.not_higherRuijsenaarsOp_trigTheta_literal_exponent` (`Papers/arxiv_2012_03135/TrigonometricOperators.lean`).
- **Verified formula**: `Papers.arxiv_2012_03135.higherRuijsenaarsOp_trigTheta_eq` (`Papers/arxiv_2012_03135/TrigonometricOperators.lean`).

### 7. Missing $(-u)^{|I|}$ Factor in the Subset Expansion of $\mathcal{D}^z(u)$ — eq. (5.7), `main.tex:1046`

- **Compiled statement (`main.tex:1046`, `arXiv:2012.03135`)**: The right-hand side of equation (5.7) prints
  $$\mathcal{D}^z(u) = \sum_{r=0}^n (-u)^r \mathcal{D}_r^z = \sum_{I \subseteq \{1,\ldots,n\}} t^{\binom{|I|}{2}} \prod_{i \in I;\, j \notin I} \frac{t z_i - z_j}{z_i - z_j} T_{q,z}^{\epsilon_I},$$
  omitting $(-u)^{|I|}$.
- **Discrepancy and repair**: Grouping $\mathcal{D}^z(u) = \sum_{r=0}^n (-u)^r \mathcal{D}_r^z$ by subset cardinality $r = |I|$ attaches the formal monomial $(-u)^{|I|}$ to each subset $I \subseteq \{1, \ldots, n\}$.
- **Counterexample (`n = 2`, `q = 1/2`, `t = 1/3`)**: `Papers.arxiv_2012_03135.not_trigRuijsenaarsGenSeries_eq_sum_powerset_unweighted` (`Papers/arxiv_2012_03135/TrigonometricOperators.lean`).
- **Verified formula**: `Papers.arxiv_2012_03135.trigRuijsenaarsGenSeries_eq_sum_powerset` (`Papers/arxiv_2012_03135/TrigonometricOperators.lean`).

## Source & Attribution

- **Title**: *An infinite family of higher-order difference operators that commute with Ruijsenaars operators of type A*
- **Author(s)**: Masatoshi Noumi, Ayako Sano
- **Copyright**: Copyright © 2021 Masatoshi Noumi, Ayako Sano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03135 (`arXiv:2012.03135`); DOI: https://doi.org/10.1007/s11005-021-01435-9; Letters in Mathematical Physics (Rank #110)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations live in `namespace Papers.arxiv_2012_03135` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or megatheorems. Every compiled mathematical definition, construction, lemma, proposition, theorem, and trigonometric specialization in Sections 1–5 of `main.tex` is formalized on canonical shared carriers (`Complex.IsHirotaEntire`, `Complex.RegularShiftLocus`, `RuijsenaarsMacdonald.ShiftDiffOp`, `RuijsenaarsMacdonald.frobeniusMatrix`, `RuijsenaarsMacdonald.kajiharaNoumi_duality`, `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, and Macdonald polynomial bases), together with concrete elliptic, rational/gamma, and trigonometric non-vacuity witnesses. Seven literal formula discrepancies in `main.tex` are disproved via compiling counterexamples and repaired in `## Formalization Notes`.

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers/arxiv_2012_03135.lean`](Papers/arxiv_2012_03135/) | Root export umbrella for all paper modules |
| [`Defs.lean`](Papers/arxiv_2012_03135/Defs.lean) | Ruijsenaars operators $D_r^x$, algebra $\mathcal{R} = \mathbb{C}[D_1,\ldots,D_n]$, higher-order operators $H_l^x$ |
| [`Commutativity.lean`](Papers/arxiv_2012_03135/Commutativity.lean) | Pairwise commutativity $D_r D_s = D_s D_r$ (eq. (1.5)) and `CommRing` structure on $\mathcal{R}$ |
| [`KeyIdentity.lean`](Papers/arxiv_2012_03135/KeyIdentity.lean) | Functional key identity (Lemma 2.3 / eq. (2.14)) and Frobenius determinant $\lambda \to 0$ derivation (Remark 2.4) |
| [`WronskiCoefficient.lean`](Papers/arxiv_2012_03135/WronskiCoefficient.lean) | Product expansion of $D_r H_s$ (2.5), coefficient factorization (2.7)–(2.9), and subset sum vanishing (2.6) |
| [`WronskiRecurrence.lean`](Papers/arxiv_2012_03135/WronskiRecurrence.lean) | Wronski-type recurrence (Thms 1.2 / 2.1), $H_l \in \mathcal{R}$ and commutativity (Thms 1.1 / 2.2), and $H_1, H_2, H_3$ |
| [`ExplicitRelations.lean`](Papers/arxiv_2012_03135/ExplicitRelations.lean) | Rescaled operators $D_r^{(l)}$, Hessenberg determinants (Prop. 1.3), composition/chain formulas (Prop. 1.4), and witnesses |
| [`KernelIdentities.lean`](Papers/arxiv_2012_03135/KernelIdentities.lean) | Meromorphic gamma shift `IsMeromorphicHirotaGamma`, Cauchy `(DD)`/`(HH)` and dual Cauchy `(HD)` identities (Thm 1.5, Sec. 4) |
| [`TrigonometricOperators.lean`](Papers/arxiv_2012_03135/TrigonometricOperators.lean) | Trigonometric specialization $\theta$, multiplicative operators $\mathcal{D}_r^z, \mathcal{H}_l^z$, bridge (5.2), Wronski recurrence (5.5), series eq. (5.18) |
| [`TrigonometricMacdonald.lean`](Papers/arxiv_2012_03135/TrigonometricMacdonald.lean) | Symmetric-polynomial restriction, Macdonald diagonalization (5.6)–(5.15), and analytic series $\mathcal{H}^z(u) P_\lambda(z)$ (5.17) |
| [`KajiharaEuler.lean`](Papers/arxiv_2012_03135/KajiharaEuler.lean) | Kajihara's unequal-rank multiple $q$-hypergeometric Euler transformation formula (5.24) |
| [`TrigonometricKernels.lean`](Papers/arxiv_2012_03135/TrigonometricKernels.lean) | Trigonometric Cauchy/dual Cauchy kernels and unequal-rank `(DD)` and `(HH)` identities |
| [`TrigonometricDualKernel.lean`](Papers/arxiv_2012_03135/TrigonometricDualKernel.lean) | Trigonometric dual Cauchy kernel `(HD)` identity across $\|u\| < 1$ and unequal-rank / resonant witnesses |

## Correspondence to Compiled Source

| Source Item (`main.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Section 1, eqs. (1.1)–(1.4), $D_r^x$, $\mathcal{R}$ (`lines 85–136`) | `ruijsenaarsCoeff`, `ruijsenaarsOp`, `ruijsenaarsOp_zero`, `ruijsenaarsOp_gt`, `ruijsenaarsSubalgebra` |
| Section 1, eq. (1.5), $D_r D_s = D_s D_r$ (`lines 120–132`) | `ruijsenaarsOp_mul_comm`, `ruijsenaarsSubalgebra_mul_comm`, `ruijsenaarsSubalgebraCommRing` |
| Section 1, eqs. (1.6)–(1.8), $H_l^x$ (`lines 138–169`) | `higherCoeff`, `higherCoeff_eq_explicit`, `higherRuijsenaarsOp`, `higherRuijsenaarsOp_eq_explicit` |
| **Theorem 1.1 / 2.2** (, `lines 170–178, 414–421`) | `higherRuijsenaarsOp_mem_ruijsenaarsSubalgebra`, `ruijsenaarsOp_mul_higherRuijsenaarsOp_comm`, `higherRuijsenaarsOp_mul_comm` |
| **Theorem 1.2 / 2.1** (, , `lines 247–254, 403–410`) | `wronski_recurrence`, `wronski_recurrence_antidiagonal` |
| Low-order cases $l = 1, 2, 3$ (`lines 281–314`) | `wronski_recurrence_{one,two,three}`, `higherRuijsenaarsOp_{one,two,three}` |
| **Proposition 1.3** (, `lines 319–332`, Sec. 3 `lines 780–851`) | `rescaledRuijsenaarsOp`, `wronskiSystemMatrix_mulVec`, `higherRuijsenaarsOp_eq_det`, `ruijsenaarsOp_eq_det` |
| **Proposition 1.4** (, `lines 334–346`, Sec. 3 `lines 853–883`) | `higherRuijsenaarsOp_eq_sum_compositions`, `higherRuijsenaarsOp_eq_sum_chains`, `higherRuijsenaarsOp_eq_sum_chains_reverse` |
| **Theorem 1.5** & Section 4 (`lines 188–235, 350–374, 885–970`) | `IsMeromorphicHirotaGamma`, `cauchyKernel`, `ruijsenaarsOp_cauchyKernel_eq`, `higherRuijsenaarsOp_cauchyKernel_eq`, `dualCauchyKernel`, `higherRuijsenaarsOp_dualCauchyKernel_eq` |
| Section 2, eqs. (2.3)–(2.13) (`lines 424–575`) | `ruijsenaarsCoeff_eq_diffProd_div`, `higherCoeff_eq_swap`, `ruijsenaarsOp_mul_higherRuijsenaarsOp_eq`, `ruijsenaarsCoeff_mul_higherCoeff_shift`, `sum_subset_ruijsenaarsCoeff_mul_higherCoeff_eq_zero` |
| **Lemma 2.3** (, `lines 577–677`) | `hirota_key_identity`, `hirota_key_identity_cleared`, `hirota_key_identity_subset_cleared` |
| **Remark 2.4**, eqs. (2.17)–(2.22) (`lines 681–778`) | `hirota_frobeniusMatrix_det_eq`, `hirota_frobenius_shift_generating_eq`, `hirota_frobenius_shift_eval_neg_one`, `hirota_frobenius_entry_tendsto`, `hirota_frobenius_lhs_tendsto_zero`, `hirota_frobenius_limit_identity_from_frobenius`, `hirota_frobenius_limit_identity` |
| Section 5, eqs. (5.1)–(5.5) (`lines 973–1025`) | `trigExp`, `trigTheta`, `thetaShiftFac_trigTheta`, `trigRuijsenaarsOp`, `trigHigherOp`, `ruijsenaarsOp_trigTheta_eq`, `higherRuijsenaarsOp_trigTheta_eq`, `trig_wronski_recurrence`, `trigHigherOp_mem_trigRuijsenaarsSubalgebra` |
| Section 5, eqs. (5.6)–(5.18) (`lines 1026–1123`) | `trigRuijsenaarsGenSeries`, `trigHigherGenSeries`, `trigGenSeries_qdiff_eq`, `evalHom_trigRuijsenaarsOp_macdonaldSymmPoly`, `trigRuijsenaarsGen_macdonaldSymmPoly`, `evalHom_trigHigherOp_macdonaldSymmPoly`, `macdonaldHWeight_eq_qPochhammer_div_smul_macdonaldSymmPoly`, `hasSum_trigHigherOp_macdonaldSymmPoly`, `tsum_trigHigherOp_macdonaldSymmPoly` |
| Section 5, eq. (5.24) (`lines 1159–1190`) | `kajiharaTrigTerm`, `kajihara_trig_balanced_degree_eq`, `kajihara_trig_degree_eq`, `kajihara_euler_transformation` |
| Section 5, eqs. (5.19)–(5.23), (5.25) (`lines 1124–1202`) | `trigCauchyKernel`, `trigDualCauchyKernel`, `trigCauchyKernel_DD_eq`, `trigCauchyKernel_HH_eq`, `trigDualCauchyKernel_HD_eq` |
| Non-vacuity witnesses | `jacobiOddTheta_higherRuijsenaarsOp_two_eq_det`, `cauchyKernel_gamma_witness`, `dualCauchyKernel_jacobiOddTheta_witness`, `trigMacdonald_fin2_witness`, `trigKernel_unequal_rank_witness`, `trigDualCauchyKernel_HD_resonance_witness` |

## Domain Assumptions and Typesetting Normalizations

* **Nonvanishing denominator loci**: Operators $H_l^x$ require $[m\delta] \ne 0$ ($1 \le m \le l$) because $[\delta]_{\mu_i}$ appears in the diagonal $i = j$ denominators of $H_\mu(x)$; the converse Hessenberg determinant formula in Proposition 1.3 additionally requires $[m\kappa] \ne 0$ ($1 \le m \le l$). In Section 5, multiplicative parameters satisfy $q \ne 0$, $1 - q^m \ne 0$ (or $|q| < 1$), and $q$-Pochhammer/kernel denominators are guarded explicitly.
* **Syntactic and variable-name typos normalized silently in `main.tex`**: minor index/variable misprints in `main.tex` that do not affect the mathematical statements once read in context are normalized directly in the formalization—specifically `r = 0,1,\ldots,r` for `n` (`line 203`), `\mathbb{N}^m` for `\mathbb{N}^n` when $m=n$ (`lines 210, 218`), `i_r \le m` for `n` (`line 258`), `r = 01,2,\ldots` (`line 316`), `H_=` for `H_l =` (`line 436`), omitted `\delta` in `H_{\lambda-\epsilon_I}(x+\epsilon_I)` (`lines 460, 465, 497`), `\lambda_i\delta` for `\lambda_j\delta` (`line 518`, corrected on `line 531`), `m` for `n` (`line 559`), `w_l` for `w_k` (`line 645`), swapped `i \notin I; j \in I` in (2.16) (`line 666`), product subscript `j \in \{1,\ldots,n\}` with summand `w_k` (`lines 696, 725, 747, 772`), `k_i` for `\kappa` (`line 936`, corrected on `line 957`), `T_{q,x}^\mu` / `P_\lambda(x)` for `z`-variables (`lines 1018, 1109, 1114`), `\mathcal{D}^z(z)` for `\mathcal{D}^z(u)` (`line 1053`), `r+s=0` for `r+s=l` (`line 1066`), and `(tu\xi;q)_\infty` for `(tu\xi_i;q)_\infty` (`line 1085`). Substantive algebraic discrepancies in displayed formulas are documented with compiling counterexamples in `## Formalization Notes`.
