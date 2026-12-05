# Linearized Trinomials with Maximum Kernel (`arXiv:2012.14861`)

This directory contains a complete Lean 4 formalization of *Linearized trinomials with maximum
kernel* by Paolo Santonastaso and Ferdinando Zullo (`arXiv:2012.14861`). All definitions, lemmas,
propositions, theorems, corollaries, and proofs from the compiled paper are formalized inside
`namespace Papers.arxiv_2012_14861` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with formal counterexamples and repairs for five minor local typos
documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Linearized trinomials with maximum kernel*
- **Author(s)**: Paolo Santonastaso, Ferdinando Zullo
- **Copyright**: Copyright © 2022 Paolo Santonastaso, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14861 (`arXiv:2012.14861`, 2020; journal version 2022); DOI: https://doi.org/10.1016/j.jpaa.2021.106842; Journal of Pure and Applied Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv-2012.14861.lean` | Top-level umbrella re-exporting all eight modules |
| `Papers/arxiv-2012.14861/Defs.lean` | Galois generators, finite-field norms/sub-norms, $\sigma$-linearized polynomials and trinomials, $\sigma$-companion matrices, $M_{l,k}$, $c_{j,t}^k$, $z_{j,i}^k$, and closed-form sums |
| `Papers/arxiv-2012.14861/MaxKernel.lean` | Theorems 1.1 and 1.2 (norm and companion-matrix maximum-kernel criteria) and Lemma 2.2 |
| `Papers/arxiv-2012.14861/Recursion.lean` | Propositions 3.1, 3.2, 3.3, multi-index expansions of $c_{j,t}^k$, and Lemma 3.5 |
| `Papers/arxiv-2012.14861/MainTheorems.lean` | Corollary 3.4, Theorem 1.4, Corollary 4.1, Theorem 1.3, and Theorem 2.1 |
| `Papers/arxiv-2012.14861/NewFamily.lean` | Theorem 5.1, Lemma 5.2 (+ counterexample), Remark 5.3, and Lemma 5.4 |
| `Papers/arxiv-2012.14861/DegreeThreeFour.lean` | Propositions 6.1 and 6.2 (+ counterexamples for the $n = 3$ and $n = 14$ typos) |
| `Papers/arxiv-2012.14861/RankMetricCodes.lean` | Corollaries 7.1, 7.2, and 7.3 (+ counterexample at $n = d$) using `RankMetric.IsMRD` |
| `Papers/arxiv-2012.14861/QuasiSubfieldAndCyclicCodes.lean` | Proposition 7.4, Conjecture 7.5, Definition 7.6, Propositions 7.7–7.10 (+ non-divisibility theorem for Prop. 7.9), and Corollary 7.11 |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) (`Papers.arxiv_2012_14861.*`) |
| --- | --- | --- |
| Theorem 1.1 (`Gow`) | `main.tex:145–151` | `finrank_ker_sigmaPolyEval_le`, `norm_eq_of_finrank_ker_sigmaPolyEval_eq` |
| Theorem 1.2 (`th:maxker`) | `main.tex:156–179` | `finrank_ker_eq_iff_companionProd_eq_one`, `companionProd_eq_one_iff_mulVec_e0` |
| Theorem 1.3 (`th:mainMcG`) | `main.tex:185–195` | `mainMcG_part_a`, `mainMcG_part_b`, `mainMcG_part_b_norm`, `mainMcG_part_c` |
| Theorem 1.4 (`th:main`) | `main.tex:199–212` | `finrank_ker_sigmaTrinomial_eq_iff_trinomialC`, `finrank_ker_sigmaTrinomial_eq_iff_closedSum`, `finrank_ker_sigmaTrinomial_powFrobenius_eq_iff_closedSum` |
| Theorem 2.1 (`McGuireMullers=1`) | `main.tex:232–242` | `mcGuireMuller_part_a`, `mcGuireMuller_part_b`, `mcGuireMuller_part_c` |
| Lemma 2.2 (`lemma:LTZ`) | `main.tex:247–251` | `finrank_inter_le_of_coprime` |
| Proposition 3.1 (`prop:recursive`) | `main.tex:297–305` | `companionProd_trinomial_apply`, `trinomialM_rec` |
| Proposition 3.2 (`propM1`) | `main.tex:369–373` | `trinomialM_zero_eq_zero_of_mem_range` |
| Proposition 3.3 (`prop:Mlk`) | `main.tex:381–390` | `trinomialM_small_cases` |
| Corollary 3.4 (`systemsplit`) | `main.tex:404–409` | `finrank_ker_sigmaTrinomial_eq_iff_trinomialM` |
| Eq. (5)–(6) (`expressionMk`, `eqckjt`) | `main.tex:457–488` | `trinomialM_eq_sum_trinomialC`, `trinomialC_eq_csum`, `trinomialC_eq_closedSum` |
| Lemma 3.5 (`trianglepascal`) | `main.tex:496–511` | `trinomialZ_comm_step`, `trinomialC_eq_choose_mul_trinomialZ`, `trinomialM_eq_sum_choose_trinomialZ` |
| Corollary 4.1 (`cor:neccond`) | `main.tex:688–696` | `trinomialC_d_sub_one_zero`, `trinomialC_d_sub_one_self`, `necessary_conditions_of_max_kernel` |
| Theorem 5.1 (`zullopaultheo`) | `main.tex:705–714` | `finrank_ker_sigmaTrinomial_eq_of_newFamily`, `finrank_ker_sigmaTrinomial_eq_of_newFamily_of_even_card` |
| Lemma 5.2 (`finalteorecurs`) | `main.tex:716–724` | `comm_of_newFamily_b`, `comm_shift_of_newFamily_b`, `newFamily_b_step` (repaired; counterexample `finalteorecurs_literal_counterexample`) |
| Remark 5.3 (`expressionznd2`) | `main.tex:760–771` | `trinomialZ_newFamily_rec`, `trinomialC_newFamily_eq_choose_mul_z` |
| Lemma 5.4 (`lemma:ci,jfin`) | `main.tex:775–781` | `trinomialC_newFamily_one`, `trinomialC_newFamily_ge_two` |
| Proposition 6.1 (`prop:d=3`) | `main.tex:872–891` | `prop_d3_le_five`, `prop_d3_three_or_six` (repaired; counterexample `prop_d3_three_literal_norm6_counterexample`), `prop_d3_seven`, `prop_d3_eight` |
| Proposition 6.2 (`prop:d=4`) | `main.tex:964–992` | `prop_d4_le_eleven`, `prop_d4_four_eight_twelve`, `prop_d4_thirteen`, `prop_d4_fourteen` (repaired; counterexample `prop_d4_fourteen_literal_counterexample`), `prop_d4_fifteen` |
| Corollary 7.1 (`cor:C3n`) | `main.tex:1105–1113` | `cor_C3n_four_five`, `cor_C3n_six`, `cor_C3n_seven`, `cor_C3n_eight` |
| Corollary 7.2 | `main.tex:1134–1148` | `cor_C4n_five_to_eleven`, `cor_C4n_eight_twelve`, `cor_C4n_thirteen`, `cor_C4n_fifteen` |
| Corollary 7.3 | `main.tex:1152–1163` | `cor_Cdn_not_dvd`, `cor_Cdn_dvd` (repaired; counterexample `cor_Cdn_dvd_eq_counterexample`), `cor_Cdn_plus_one`, `cor_Cdn_sq_sub_one` |
| Proposition 7.4 (`quasisubfield`) | `main.tex:1173–1182` | `IsQuasiSubfieldPoly`, `isQuasiSubfieldPoly_newFamily` |
| Conjecture 7.5 (`conj`) | `main.tex:1206–1208` | `TrautmannCyclicCodeConjecture` |
| Definition 7.6 (`gap`) | `main.tex:1220–1222` | `subspaceGap` |
| Proposition 7.7 (`prop:gap`) | `main.tex:1226–1232` | `subspaceDist_ge_two_mul_min_gap`, `subspacePolynomial_cyclicShift`, `subspaceGap_cyclicShift`, `card_cyclicOrbit_ge_of_coeff_ne_zero` |
| Proposition 7.8 (`prop:costrcycl`) | `main.tex:1236–1239` | `prop_cyclicCode_mcGuireMuller` |
| Proposition 7.9 | `main.tex:1247–1251` | `prop_cyclicCode_newFamily` (repaired; non-divisibility `prop_cyclicCode_newFamily_literal_not_dvd`) |
| Proposition 7.10 | `main.tex:1255–1257` | `prop_cyclicCode_degreeThree` |
| Corollary 7.11 | `main.tex:1267–1269` | `cor_newSolutions_trautmannConjecture` |

## Formalization Notes

Six local statement discrepancies in `main.tex` are logged below with verified
counterexamples/non-divisibility proofs and sharp repairs (alongside routine convention
clarifications in Theorem 2.1):
1. Lemma 5.2 (`main.tex:723`): sign typo $b^{-\sigma^{u-1}}$ vs. $b^{\sigma^{u-1}}$.
2. Proposition 6.1 (`main.tex:876`): $\mathrm{N}_{q^6/q^3}(a) = 1$ vs. $\mathrm{N}_{q^n/q^3}(a) = 1$ at $n = 3$.
3. Proposition 6.2 (`main.tex:978`): $a^{1+\sigma} b^{\sigma^6+\sigma^3} = -b$ vs. $a^{1+\sigma} b^{\sigma^{10}+\sigma^7+\sigma^4} = -b$ at $n = 14$.
4. Corollary 7.3 (`main.tex:1156`): $d \le n$ vs. $d < n$ for $D = (q^n - 1)^2 / (q^d - 1)$.
5. Proposition 7.7(1) (`main.tex:1228`): omitted distinctness/positivity guard $U \ne V$ and $1 \le k$ in $d(U, V) \ge 2 \min(\mathrm{gap}(U), \mathrm{gap}(V))$.
6. Proposition 7.9 (`main.tex:1250`): non-integral exponent $(q^{k^2} - q)/(q^k - 1)$ vs. $(q^{k^2} - q^k)/(q^k - 1)$.

The following minor local statement discrepancies were identified in the compiled LaTeX source
`main.tex` (`arXiv:2012.14861`, Paolo Santonastaso and Ferdinando
Zullo, *Linearized trinomials with maximum kernel*, DOI `10.1016/j.jpaa.2021.106842`). Each is
locally repairable while preserving all downstream proofs and conclusions in full.

---

### 1. Lemma 5.2 (`main.tex:723`) — Sign typo in the exponent of $b$

- **Compiled statement**: For $r \in \{1, \dots, d - 1\}$ and $u \le r - 1$,
  $$b^{\sigma^{d(r-u)+u-1}} a^{-\sum_{i=1}^{r-u} \sigma^{id+(u-1)}}
    = a^{-\sigma^u} b^{-\sigma^{u-1}} a^{-\sum_{i=1}^{r-u-1}\sigma^{id+u}}.$$
- **Discrepancy**: The factor $b^{-\sigma^{u-1}}$ on the right-hand side has an extraneous minus
  sign; both the paper's own proof (`main.tex:750`) and its application in the proof of
  Theorem 5.1 (`main.tex:830`) use $b^{\sigma^{u-1}}$.
- **Counterexample**: Proved in
  `Papers.arxiv_2012_14861.finalteorecurs_literal_counterexample` over
  $\mathbb{F}_{2^{15}} / \mathbb{F}_2$ ($d = 4$, $n = 15$, $r = 2$, $u = 1$) for a primitive
  element $a \in \mathbb{F}_{2^{15}}^\times$ (satisfying $N_{2^{15}/2}(a) = 1$) and
  $b = a^{-(\sigma^4 + \sigma^8 + \sigma^{12})}$, where $b \neq b^{-1}$.
- **Repair**: Replace $b^{-\sigma^{u-1}}$ with $b^{\sigma^{u-1}}$, proved in
  `Papers.arxiv_2012_14861.newFamily_b_step`.

---

### 2. Proposition 6.1 (bullet 2, `main.tex:876`) — Relative norm index at $n = 3$

- **Compiled statement**: "if $n \in \{3, 6\}$ then $\dim_{\mathbb{F}_q}(\ker(L(x))) = 3$ if and
  only if $b = 0$ and $\mathrm{N}_{q^6/q^3}(a) = 1$."
- **Discrepancy**: The relative norm $\mathrm{N}_{q^6/q^3}(a) = 1$ (exponent $q^3 + 1$) is a typo
  for $\mathrm{N}_{q^n/q^3}(a) = 1$, which specializes to $a = 1$ at $n = 3$ and to
  $\mathrm{N}_{q^6/q^3}(a) = 1$ at $n = 6$.
- **Counterexample**: Proved in
  `Papers.arxiv_2012_14861.prop_d3_three_literal_norm6_counterexample` over
  $\mathbb{F}_{3^3} / \mathbb{F}_3$ ($n = 3$, $q = 3$) with $a = -1$ and $b = 0$: here
  $a^{3^3 + 1} = (-1)^{28} = 1$, yet $L(x) = -x - x^{\sigma^3} = -2x$ has kernel dimension $0 \neq 3$.
- **Repair**: Replace $\mathrm{N}_{q^6/q^3}(a) = 1$ with $\mathrm{N}_{q^n/q^3}(a) = 1$, proved in
  `Papers.arxiv_2012_14861.prop_d3_three_or_six` and
  `Papers.arxiv_2012_14861.prop_d3_three`.

---

### 3. Proposition 6.2 (bullet 4, `main.tex:978`) — Missing factor and shifted exponents at $n = 14$

- **Compiled statement**: For $n = 14$, the second equation of the characterization system is
  written $a^{1+\sigma} b^{\sigma^6 + \sigma^3} = -b$.
- **Discrepancy**: In Theorem 1.4 (`main.tex:204–205`) with $d = 4$, $g = 2$, $t = 3$, the
  left-hand side is $c_{3,3}^{11} = b^{\sigma^{10} + \sigma^7 + \sigma^4}$ and the right-hand side
  is $-b a^{-1-\sigma}$, giving $a^{1+\sigma} b^{\sigma^{10} + \sigma^7 + \sigma^4} = -b$.
- **Counterexample**: Proved in
  `Papers.arxiv_2012_14861.prop_d4_fourteen_literal_counterexample` over
  $\mathbb{F}_{2^{14}} / \mathbb{F}_2$ with $a = b = \omega \in \mathbb{F}_4 \setminus \mathbb{F}_2$
  ($\omega^2 + \omega + 1 = 0$): here $\dim_{\mathbb{F}_2}(\ker L) = 4$, yet
  $a^{1+\sigma} b^{\sigma^6 + \sigma^3} = 1 \neq \omega = -b$.
- **Repair**: Replace $a^{1+\sigma} b^{\sigma^6 + \sigma^3} = -b$ with
  $a^{1+\sigma} b^{\sigma^{10} + \sigma^7 + \sigma^4} = -b$, proved in
  `Papers.arxiv_2012_14861.prop_d4_fourteen`.

---

### 4. Corollary 7.3 (bullet 2, `main.tex:1156`, under standing $d \le n$ at `main.tex:1127`) — Boundary case $n = d$

- **Compiled statement**: With $d \le n$ (`main.tex:1127`), "If $n \le d(d-1)$ and $d \mid n$, then
  $D = \frac{(q^n - 1)^2}{q^d - 1}$", where $D$ is the number of codewords of weight $n - d$ in
  $\mathcal{C}_{d,n,\sigma} = \langle x, x^\sigma, x^{\sigma^d} \rangle_{\mathbb{F}_{q^n}}$.
- **Discrepancy**: When $n = d$, weight $n - d = 0$ is attained only by the zero codeword, so
  $D = 1$, whereas $\frac{(q^d - 1)^2}{q^d - 1} = q^d - 1 > 1$. Moreover, $\sigma^d = \mathrm{id}$
  at $n = d$, so $\mathcal{C}_{d,d,\sigma}$ collapses to $\langle x, x^\sigma \rangle_{\mathbb{F}_{q^d}}$.
- **Counterexample**: Proved in
  `Papers.arxiv_2012_14861.cor_Cdn_dvd_eq_counterexample` over
  $\mathbb{F}_{2^3} / \mathbb{F}_2$ ($d = n = 3$), where $D = 1 \neq 7 = \frac{(2^3 - 1)^2}{2^3 - 1}$.
- **Repair**: Require $d < n \le d(d - 1)$ and $d \mid n$, proved in
  `Papers.arxiv_2012_14861.cor_Cdn_dvd`.

---

### 5. Proposition 7.7(1) (`main.tex:1228`) — Omitted distinctness and positivity guards

- **Compiled statement**: "If $U, V \in \mathcal{G}_q(n, k)$, then $d(U, V) \ge 2 \min(\mathrm{gap}(U), \mathrm{gap}(V))$."
- **Discrepancy**: When $U = V$, the subspace distance is $d(U, U) = 0$, whereas $2 \min(\mathrm{gap}(U), \mathrm{gap}(U)) = 2 \mathrm{gap}(U)$ can be strictly positive (for instance, whenever $k \ge 2$ and $\mathrm{gap}(U) \ge 1$). In addition, $1 \le k$ is needed so that the subspace polynomial has at least one lower-degree nonzero coefficient ($X$) when defining $\mathrm{gap}$.
- **Repair**: Add the hypotheses $1 \le k$ and $U \ne V$, proved in `Papers.arxiv_2012_14861.subspaceDist_ge_two_mul_min_gap`.

---

### 6. Proposition 7.9 (`main.tex:1250`) — Non-integral exponent in $b$

- **Compiled statement**: For $k$ and $q$ powers of $2$ and $n = k^2 - 1$, the hypothesis writes
  $b = a^{-\frac{q^{k^2} - q}{q^k - 1}}$.
- **Discrepancy**: Comparing with Theorem 5.1 (`main.tex:711`) and Proposition 7.4
  (`main.tex:1179`), the numerator should be $q^{k^2} - q^k = q^k(q^{k(k-1)} - 1)$ rather than
  $q^{k^2} - q$. For all integers $q \ge 2$ and $k \ge 2$, $q^k - 1$ never divides $q^{k^2} - q$,
  so the literal fraction is never an integer.
- **Discrepancy proof**: Proved in
  `Papers.arxiv_2012_14861.prop_cyclicCode_newFamily_literal_not_dvd`: for all $q \ge 2$ and
  $k \ge 2$, $(q^k - 1) \nmid (q^{k^2} - q)$, whereas
  $(q^k - 1) \sum_{i=1}^{k-1} q^{ik} = q^{k^2} - q^k$.
- **Repair**: Replace $b = a^{-\frac{q^{k^2} - q}{q^k - 1}}$ with
  $b = a^{-\frac{q^{k^2} - q^k}{q^k - 1}} = \left(\prod_{i=1}^{k-1} a^{q^{ik}}\right)^{-1}$,
  proved in `Papers.arxiv_2012_14861.prop_cyclicCode_newFamily`.

---

### Note on Theorem 2.1(a)–(b) (`main.tex:235–236`)

- In Theorem 2.1(a) (`mcGuireMuller_part_a`), "splits completely" is formalized as `Separable ∧ Splits` (since $X^{q^d} - b X^q - a X$ is inseparable when $a = 0$).
- In Theorem 2.1(b) (`mcGuireMuller_part_b`), the omitted `= 1` in $a^{1+q^d+\cdots+q^{(i-1)d}} = 1$ is restored.
