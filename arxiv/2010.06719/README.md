# Convergent Series of Integers with Missing Digits (`arXiv:2010.06719v2`)

Formalization in Lean 4 (`module` system) of:

> Melvyn B. Nathanson, *Convergent series of integers with missing digits*,
> *The Ramanujan Journal* **58** (2022), 667–676.
> DOI: [`10.1007/s11139-021-00444-5`](https://doi.org/10.1007/s11139-021-00444-5),
> arXiv: [`2010.06719v2`](https://arxiv.org/abs/2010.06719v2) (December 16, 2020 manuscript).

## Source & Attribution

- **Title**: *Convergent series of integers with missing digits*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2020 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.06719v2 (`arXiv:2010.06719v2`, December 16, 2020); DOI: https://doi.org/10.1007/s11139-021-00444-5; *The Ramanujan Journal* **58** (2022), 667–676
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Formalization target: Melvyn B. Nathanson, *Convergent series of integers with missing digits*,
*The Ramanujan Journal* **58** (2022), 667–676 (`arXiv:2010.06719v2`, December 16, 2020),
compiled TeX in `main.tex` (lines 1–607, stopping at `\end{document}`).

---

### 1. Strict Inequality in Chernoff's Lower-Tail Bound at Zero Mean

- **Source location**: `arXiv:2010.06719v2` (`main.tex`), Section 2, Theorem 3 (Chernoff,
  lines 206–224), and Appendix (lines 488–516).
- **Note**:
  Theorem 3 assumes only $p_0, p_1, \dots, p_{m-1} \in [0, 1]$ and $0 < \delta < 1$, and asserts
  the strict inequality
  $$\Pr(X \le (1 - \delta)\mu) < e^{-\mu \delta^2 / 2}, \qquad \mu = \sum_{i=0}^{m-1} p_i.$$
  When $p_i = 0$ for all $i = 0, \dots, m - 1$ (which is permitted by $p_i \in [0, 1]$), we have
  $\mu = 0$ and $X = 0$ almost surely, so $(1 - \delta)\mu = 0$ and
  $$\Pr(X \le (1 - \delta)\mu) = \Pr(X \le 0) = 1 = e^{0} = e^{-\mu \delta^2 / 2},$$
  contradicting the strict inequality $<$. In the Appendix proof, the logarithmic bound
  $-\delta - (1 - \delta)\log(1 - \delta) < -\delta^2 / 2$ (Equation (14), lines 497–512) is
  strict, but multiplying by $\mu = 0$ on line 506 produces $0 = 0$ rather than strict inequality
  on line 515.
- **Lean counterexample**:
  In [`Papers/arxiv_2010_06719/Chernoff.lean`](Papers/arxiv_2010_06719/Chernoff.lean),
  `Papers.arxiv_2010_06719.not_chernoff_bernoulli_lower_lt` constructs the product probability
  space `Fin 2 → ℝ` with measure `Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℝ), 0, (0 : unitInterval))`,
  coordinate random variables `X i ω := ω i`, parameters `p _ := 0`, and `δ := 1 / 2`, verifies
  every hypothesis of Theorem 3 (`IsProbabilityMeasure`, `iIndepFun`, Bernoulli laws with
  `p i ∈ [0, 1]`, `P.real {ω | X i ω = 1} = p i`, `P.real {ω | X i ω = 0} = 1 - p i`, and
  `0 < δ < 1`), and proves
  `¬ (P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} < Real.exp (-(∑ i, p i) * δ ^ 2 / 2))`.
  The universally quantified form has a counterexample formalized in
  `Papers.arxiv_2010_06719.not_forall_chernoff_bernoulli_lower_lt`.
- **Amended Lean statements**:
  - **Strict bound under positive mean**:
    `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_lt_of_pos` adds the sharp hypothesis
    `0 < ∑ i, p i` ($\mu > 0$), under which the strict inequality $<$ holds as proved in the
    Appendix.
  - **General non-strict bound**: `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_le` holds for
    all `p i ∈ [0, 1]` (including `∑ i, p i = 0`) and all `0 ≤ δ` with non-strict `≤`.

---

### 2. Boundary Step in the Proof of Theorem 4 at $\lambda = 0$

- **Source location**: `arXiv:2010.06719v2` (`main.tex`), Section 2, proof of Theorem 4
  (lines 342–359).
- **Statement discrepancy (proof boundary note)**:
  Theorem 4 explicitly assumes $0 \le \lambda < 1/d$ (Equation (6), line 234). In the proof,
  lines 342–349 assert
  $$0 < \lambda d_m^* \le \lambda d < 1 \qquad\text{and}\qquad 0 < 1 - \lambda d_m^* = \delta < 1$$
  to invoke Chernoff's inequality at $\delta = 1 - \lambda d_m^*$. At the allowed endpoint
  $\lambda = 0$, we have $\lambda d_m^* = 0$ and $\delta = 1$, so neither $0 < \lambda d_m^*$ nor
  $\delta < 1$ holds, and the strict inequality on line 357 does not follow from the $0 < \delta < 1$
  Chernoff lemma. The statement of Theorem 4 and the block cardinality inequality (Equation (10))
  remain valid at $\lambda = 0$: when $\lambda = 0$, the event $\{X \le 0\}$ satisfies
  $\Pr(X \le 0) \le e^{-\mu} \le e^{-m/(2d)} = e^{-(1 - 0 \cdot d)^2 m / (2d)}$ because
  $\mu \ge m/d \ge m/(2d)$ gives $-\mu \le -m/(2d)$.
- **Lean verification and repair**:
  In [`Papers/arxiv_2010_06719/MissingDigitsSeries.lean`](Papers/arxiv_2010_06719/MissingDigitsSeries.lean),
  `Papers.arxiv_2010_06719.not_zero_lt_mul_harmonicMean_at_zero` verifies that under every
  standing and local assumption of Theorem 4 (`hgd : Nat.GAdic.IsBoundedQuotients g d`, valid
  proper nonempty subsets `U i ⊂ [0, d_i)`, `0 < m`), the harmonic mean satisfies
  `0 < d_m^* ≤ d` and `¬ (0 < (0 : ℝ) * d_m^*)`, while the block estimate at `λ = 0` holds
  nonetheless.
  In `Papers.arxiv_2010_06719.card_boundedMissingDigitSet_inter_block_le` (and hence in
  `boundedMissingDigitSet_rpow_summable_of_lt`, `boundedMissingDigitSet_exists_rpow_summable`,
  and the Corollary 1 abscissa bounds), the `λ = 0` case is handled separately via the zero-hit
  Chernoff bound `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_zero` from
  [`Papers/arxiv_2010_06719/Chernoff.lean`](Papers/arxiv_2010_06719/Chernoff.lean), while
  `0 < λ < 1/d` uses `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_lt_of_pos`.

## Scope

- **Compiled source coverage**: Covers all definitions, theorems, and proof steps in Sections 1–2
  and the Appendix of `main.tex` (up to `\end{document}` at line 607):
  - **$\mathcal{G}$-adic foundations** (`PaperLib.NumberTheory.GAdic.Basic`): mixed-radix
    divisibility chains $1 = g_0 \mid g_1 \mid \cdots$, quotient bases $d_i = g_{i+1}/g_i$,
    bounded-quotient sequences, $\mathcal{G}$-adic digits, prefix evaluation, block decomposition,
    cylinder bijection, $\mathcal{G}$-adic length, unique positive-integer representations, and
    standard base-$b$, alternating $(2, 3)$-adic, and factorial bridges.
  - **Section 1 (Kempner's theorem, Hardy–Wright Theorem 144, Theorem 1 / Lubeck–Ponomarenko,
    Theorem 2)**: decimal and base-$g$ Kempner convergence ($A_{10,9}$ and $A_{g,c}$), the full
    base-$g$ and decimal Lubeck–Ponomarenko dichotomy across all $\lambda \ge 0$ (strictly
    generalizing $0 < \lambda < 1$, including the $\lambda = 0$ and binary $g = 2, c = 1$ edge
    cases), and Nathanson's $\mathcal{G}$-adic missing-digit convergence/divergence criteria
    (Equations (4)–(5)).
  - **Section 2 & Appendix (Theorem 3 / Chernoff, Theorem 4, Corollary 1)**: exponential Markov
    inequality (Equations (12)–(13)), Bernoulli MGF bound, logarithmic convexity inequality
    (Equation (14)), non-strict and positive-mean strict lower-tail Chernoff inequalities,
    $\mathcal{G}$-adic prefix digit independence, block cardinality upper bound (Equation (10))
    for $A_{\mathcal{G},\mathcal{U}}^{(\lambda)}$ across $0 \le \lambda < 1/d$, summability of
    $\sum_{a \in A_{\mathcal{G},\mathcal{U}}^{(\lambda)}} a^{-\sigma}$ for
    $\sigma > 1 - (1 - \lambda d)^2 / (2 d \log d)$, and the explicit upper bound
    $\sigma_c = \sigma_a \le 1 - (1 - \lambda d)^2 / (2 d \log d)$ on the abscissae of ordinary
    and absolute convergence.
- **Open scope (Section 3)**: Section 3 ("Open problems", Problems 1–4, lines 406–431) poses four
  unsolved research questions (improving/computing $\sigma_c$, the $\lambda \ge 1/d$ $\mathcal{G}$-adic
  regime, unbounded quotient bases $d_i$, and Hausdorff dimension interpretations); these are open
  problems rather than proved results in the paper.
- **Source boundary notes**: Two boundary discrepancies in the source text and proof (Theorem 3's
  strict inequality at zero mean, and Theorem 4's proof asserting $0 < \lambda d_m^*$ at
  $\lambda = 0$) are documented with formal Lean counterexamples and amended bounds in
  `## Formalization Notes`.

## Module Inventory

| Module | Source Coverage | Key Exported Declarations |
|:--- |:--- |:--- |
| `PaperLib.NumberTheory.GAdic.Basic` | $\mathcal{G}$-adic numeration prelims (Sec. 1, Equations (1)–(3), lines 134–166) | `Nat.GAdic.IsSeq`, `Nat.GAdic.quotBase`, `Nat.GAdic.IsBoundedQuotients`, `Nat.GAdic.digit`, `Nat.GAdic.evalPrefix`, `Nat.GAdic.block`, `Nat.GAdic.finEquiv`, `Nat.GAdic.len`, `Nat.GAdic.IsSeq.existsUnique_pos_representation`, `Nat.GAdic.powSeq`, `Nat.GAdic.alternatingSeq` |
| [`Papers.arxiv_2010_06719.Chernoff`](Papers/arxiv_2010_06719/Chernoff.lean) | Sec. 2 Theorem 3 & Appendix (Equations (12)–(14), lines 206–226, 435–517) | `Papers.arxiv_2010_06719.markov_exp_neg_tail_le`, `Papers.arxiv_2010_06719.bernoulli_mgf_eq`, `Papers.arxiv_2010_06719.chernoff_appendix_log_ineq`, `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_le`, `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_lt_of_pos`, `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_zero`, `Papers.arxiv_2010_06719.not_chernoff_bernoulli_lower_lt`, `Papers.arxiv_2010_06719.exists_nontrivial_chernoff_bernoulli_witness` |
| [`Papers.arxiv_2010_06719.HarmonicCriteria`](Papers/arxiv_2010_06719/HarmonicCriteria.lean) | Sec. 1 Theorem 2 (Equations (4)–(5), lines 171–192) | `Papers.arxiv_2010_06719.countingFn`, `Papers.arxiv_2010_06719.gAdicMissingDigitSet`, `Papers.arxiv_2010_06719.gAdicMissingDigitSet_summable`, `Papers.arxiv_2010_06719.gAdicMissingDigitSet_not_summable`, `Papers.arxiv_2010_06719.exists_alternatingSeq_missingDigitSet_summable_witness`, `Papers.arxiv_2010_06719.exists_alternatingSeq_missingDigitSet_not_summable_witness` |
| [`Papers.arxiv_2010_06719.MissingDigitsSeries`](Papers/arxiv_2010_06719/MissingDigitsSeries.lean) | Sec. 1 Kempner & Theorem 1, Sec. 2 Theorem 4 & Corollary 1 (Equations (6)–(11), lines 99–132, 230–401) | `Papers.arxiv_2010_06719.boundedMissingDigitSet`, `Papers.arxiv_2010_06719.kempnerSet`, `Papers.arxiv_2010_06719.boundedFrequencySet`, `Papers.arxiv_2010_06719.iIndepFun_digit_uniformOfFinset`, `Papers.arxiv_2010_06719.card_boundedMissingDigitSet_inter_block_le`, `Papers.arxiv_2010_06719.boundedMissingDigitSet_rpow_summable_of_lt`, `Papers.arxiv_2010_06719.boundedMissingDigitSet_exists_rpow_summable`, `Papers.arxiv_2010_06719.abscissaOfConv_boundedMissingDigitSet_le`, `Papers.arxiv_2010_06719.abscissaOfAbsConv_boundedMissingDigitSet_le`, `Papers.arxiv_2010_06719.kempner_summable`, `Papers.arxiv_2010_06719.kempner_decimal_nine_summable`, `Papers.arxiv_2010_06719.lubeckPonomarenko_base`, `Papers.arxiv_2010_06719.lubeckPonomarenko_decimal`, `Papers.arxiv_2010_06719.exists_joint_gAdic_missingDigits_witness` |
