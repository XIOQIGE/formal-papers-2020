# On the Monotonicity of Tail Probabilities (`arXiv:2011.11795v2`)

## Source & Attribution

- **Title**: *On the monotonicity of tail probabilities* (arXiv metadata title: *Some inequalities on Binomial and Poisson probabilities*)
- **Author(s)**: Robbert Fokkink, Symeon Papavassiliou, Christos Pelekis
- **Copyright**: Copyright © 2020 Robbert Fokkink, Symeon Papavassiliou, Christos Pelekis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11795 (`arXiv:2011.11795v2`); arXiv math.PR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of Robbert Fokkink, Symeon Papavassiliou, and Christos Pelekis, *"On the monotonicity of tail probabilities"* (`arXiv:2011.11795v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axiomatic assumptions.

All random variables, independence hypotheses, expectations, and distributions are modeled directly on Mathlib measure-theoretic probability spaces `(Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)`, `ProbabilityTheory.IndepFun` / `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.poissonMeasure`, and `ProbabilityTheory.binomial`:

1. **General tail comparison (Sections 1–2)**: For independent $\mathbb{N}$-valued random variables $S$ and $X$ where $S$ is unimodal and right-skewed with mode $s$ and $X$ is left-loaded with integer mean $m$ ($1 \le m \le s$), the tail probability satisfies $\mathbb{P}(S + X \ge s + m) \le \mathbb{P}(S \ge s)$ (Theorem 1.1), deduced from the tail-balance series identity $\sum_{i=1}^m (\mathbb{P}(X \le m - i) - \mathbb{P}(X \ge m + i)) = \sum_{i \ge m + 1} \mathbb{P}(X \ge m + i) \ge 0$ (Lemma 2.1).
2. **Independent Poisson sums (Section 3)**: Verification of right-skewness (Lemma 3.3), the strict Simmons-type inequality $\mathbb{P}(X \le m - 1) > \mathbb{P}(X \ge m + 1)$ (Lemma 3.2), the boundary bound $\mathbb{P}(X \ge 2m) \ge \mathbb{P}(X = 0)$ for $m \ge 3$ (Lemma 3.4), and left-loadedness (Lemma 3.5), yielding tail monotonicity $\mathbb{P}(\sum_{i=1}^k X_i \ge \sum_{i=1}^k \lambda_i) \ge \mathbb{P}(\sum_{i=1}^{k+1} X_i \ge \sum_{i=1}^{k+1} \lambda_i)$ whenever $X_i \sim \mathrm{Poi}(\lambda_i)$ are independent with positive integer means satisfying $\sum_{i=1}^k \lambda_i \ge \lambda_{k+1}$ (Theorem 3.1), together with Teicher's inequality (Eq. (2)).
3. **Independent Binomial sums and resolution of Section 4 conjectures (Section 4)**: Full proof of the Jogdeo–Samuels binomial tail monotonicity inequality (Theorem 4.1) and the Chaundy–Bullard inequality (Eq. (1)) for all positive integers $n \ge m \ge 1$, together with unconditional affirmative proofs under standard Lean axioms of both Section 4 left-loadedness conjectures: every $X \sim \mathrm{Bin}(n, m / n)$ with $n > 2m$ and every $X \sim \mathrm{Poi}(m)$ with $m \ge 1$ satisfies both Condition $(L_1)$ and Condition $(L_2)$.

## Formalization Notes

- Sequences $\{X_i\}_{i \ge 1}$ and $\{\lambda_i\}_{i \ge 1}$ in Theorems 3.1 and 4.1 are indexed in Lean on `ℕ` starting at `0`, so the partial sums of the first $k$ and $k + 1$ terms ($k \ge 1$) are written over `Finset.range k` and `Finset.range (k + 1)`.
- In the prose of Section 4 (`main.tex`, lines 434–458), the references to `Condition $(S_1)$` and `Condition $(S_2)$` correspond to `Condition $(L_1)$` and `Condition $(L_2)$` of Definition 2, and the remark on line 434 for $S \sim \mathrm{Bin}(nk, m / n)$ ($n \ge 2m$) refers to right-skewness in the sense of Definition 1, formalized as `isRightSkewedWithMode_of_hasLaw_binomial`.

## Section-to-Module Mapping

| Source item (`main.tex`) | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Eq. (1) | `BinomialTailMonotonicity.lean` | `Papers.arxiv_2011_11795.binomial_tail_inv_antitone` |
| Eq. (2) | `PoissonTailMonotonicity.lean` | `Papers.arxiv_2011_11795.poissonMeasure_tail_self_antitone` |
| Definition 1 | `GeneralTailComparison.lean` | `Papers.arxiv_2011_11795.IsUnimodalWithMode`, `Papers.arxiv_2011_11795.IsRightSkewedWithMode` |
| Definition 2 | `GeneralTailComparison.lean` | `Papers.arxiv_2011_11795.tailBalanceTerm`, `Papers.arxiv_2011_11795.IsLeftLoadedL1`, `Papers.arxiv_2011_11795.IsLeftLoadedL2`, `Papers.arxiv_2011_11795.IsLeftLoadedWithMean` |
| Theorem 1.1 | `GeneralTailComparison.lean` | `Papers.arxiv_2011_11795.measureReal_add_ge_le_of_rightSkewed_of_leftLoaded` |
| Lemma 2.1 | `GeneralTailComparison.lean` | `Papers.arxiv_2011_11795.summable_measureReal_ge_add`, `Papers.arxiv_2011_11795.sum_tailBalanceTerm_eq_tsum`, `Papers.arxiv_2011_11795.sum_tailBalanceTerm_nonneg` |
| Theorem 3.1 | `PoissonTailMonotonicity.lean` | `Papers.arxiv_2011_11795.measureReal_sum_ge_le_of_iIndepFun_poissonMeasure` |
| Lemma 3.2 | `PoissonTailMonotonicity.lean` | `Papers.arxiv_2011_11795.measureReal_ge_add_one_lt_le_sub_one_of_hasLaw_poissonMeasure` |
| Lemma 3.3 | `PoissonTailMonotonicity.lean` | `Papers.arxiv_2011_11795.isRightSkewedWithMode_of_hasLaw_poissonMeasure` |
| Lemma 3.4 | `PoissonTailMonotonicity.lean` | `Papers.arxiv_2011_11795.measureReal_eq_zero_le_ge_two_mul_of_hasLaw_poissonMeasure` |
| Lemma 3.5 | `PoissonTailMonotonicity.lean` | `Papers.arxiv_2011_11795.isLeftLoadedWithMean_of_three_le_of_hasLaw_poissonMeasure`, `Papers.arxiv_2011_11795.isLeftLoadedWithMean_of_hasLaw_poissonMeasure` |
| Theorem 4.1 | `BinomialTailMonotonicity.lean` | `Papers.arxiv_2011_11795.measureReal_sum_ge_le_of_iIndepFun_binomial` |
| Conjecture 4.2 (proved) | `BinomialTailMonotonicity.lean` | `Papers.arxiv_2011_11795.isLeftLoadedL2_of_hasLaw_binomial` |
| Conjecture 4.3 (Poisson `(L_2)`, proved) | `PoissonTailMonotonicity.lean` | `Papers.arxiv_2011_11795.isLeftLoadedL2_of_hasLaw_poissonMeasure` |
