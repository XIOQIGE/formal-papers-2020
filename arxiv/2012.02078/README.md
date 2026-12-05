# Extremal Problems for GCDs (`arXiv:2012.02078`)

Lean 4 formalization of Ben Green and Aled Walker, *Extremal problems for GCDs*.

## Formalization Notes

### 1. Omitted nonnegativity hypothesis $0 \leq \lambda$ in Lemma 2.1 (Section 2, lines 161–166)

1. **Source location**: `main.tex` (`arXiv:2012.02078`, updated 2020-12-16; DOI `10.1017/s0963548321000092`), Section 2, Lemma 2.1 (lines 161–166).
2. **Counterexample explanation**: Lemma 2.1 assumes $c \leq 1$, $\lambda \leq \frac{4}{5}$, a finitely-supported probability measure $\mu$ on $\mathbb{Z}^2$, and nonnegative unit sequences $x, y \in \ell^{q'}(\mathbb{Z})$ ($q = 2 + \varepsilon$, $q' = \frac{2 + \varepsilon}{1 + \varepsilon}$ for $\varepsilon \in (0, 1)$) satisfying
   $$\mu(i, j) \leq c \lambda^{|i - j|} x_i y_j \qquad \text{for all } (i, j) \in \mathbb{Z}^2,$$
   and concludes that $c \geq \frac{1}{9}$ and $\sum_{|i - k| + |j - k| \geq 2} \mu(i, j) \ll \lambda^{q + \varepsilon}$ for some $k \in \mathbb{Z}$.
   Because the nonnegativity hypothesis $0 \leq \lambda$ is omitted from the stated hypotheses, negative values $\lambda < 0$ are permitted. Taking $\varepsilon = \frac{1}{2}$ (so $q' = \frac{5}{3}$), $c = \frac{1}{100} \leq 1$, $\lambda = -2 \leq \frac{4}{5}$, the finitely-supported Dirac probability measure $\mu = \delta_{(0, 20)}$ on $\mathbb{Z}^2$, and $x = y = 2^{-3/5}(e_0 + e_{20})$ (which have nonnegative entries and $\|x\|_{\ell^{5/3}} = \|y\|_{\ell^{5/3}} = 1$), the bound $\mu(0, 20) = 1 \leq \frac{1}{100} \cdot (-2)^{20} \cdot 2^{-6/5} = \frac{1048576}{100} \cdot 2^{-6/5}$ holds while all off-support point masses are $0$ and $(i - j)$ is even on $\{0, 20\}^2$ (making $(-2)^{|i - j|} x_i y_j \geq 0$ everywhere), yet $c = \frac{1}{100} < \frac{1}{9}$. (Additionally, $\lambda^{q + \varepsilon}$ is not a real power of a negative base without $0 \leq \lambda$.) Adding the missing assumption $0 \leq \lambda$ repairs Lemma 2.1 (matching its intended application in Section 3 with $\lambda = p^{-1/q} \geq 0$).
3. **Compiling Lean counterexample** (`Papers/arxiv-2012.02078/Concentration.lean`):
   - `Papers.arxiv_2012_02078.erratum_conc_lem_neg_lambda`
4. **Sharp amended theorems** (`Papers/arxiv-2012.02078/Concentration.lean` and
   `PaperLib/Analysis/SequenceSpace/DiagonalConcentration.lean`):
   - `SequenceSpace.diagonalConcentration_inv_nine_le`
   - `SequenceSpace.diagonalConcentration_of_isProbabilityMeasure`
   - `SequenceSpace.diagonalConcentration_of_three_halves_le`
   - `SequenceSpace.diagonalConcentration_finset`
   - `Papers.arxiv_2012_02078.conc_lem`
   - `Papers.arxiv_2012_02078.conc_lem_finset`

### 2. Rescaling-closed minimality domain in Propositions 1.2 and 3.1 (Sections 1 and 3)

In `main.tex`, Theorem 1.1 is stated for $X, Y, D \in [1, \infty)$ with $D \leq \min(X, Y)$. In Section 3 (Proposition 3.1), the fiber rescaling sets $X' = X / p^i$, $Y' = Y / p^j$, and $D' = D / p^{\min(i, j)}$ on $\bar{A}_i = p^{-i} A_i$ and $\bar{B}_j = p^{-j} B_j$, which can exit $[1, \infty)$ and violate $D' \leq \min(X', Y')$ (for instance, when $i > j = 0$, $X' = X / p^i$ can drop below $D' = D$). To keep the induction hypothesis closed under fiber rescaling, the Lean formalization states the minimality hypothesis `hmin` in Propositions 1.2 and 3.1 (`minimal_counterexample`, `minimal_counterexample_p`, and their `_pos` variants) over the rescaling-closed domain $0 < X', Y', D'$ (matching `mainthm_pos`), while keeping Theorem 1.1 (`mainthm`) exact over $1 \leq X, Y, D$ and $D \leq \min(X, Y)$.

## Source & Attribution

- **Title**: *Extremal problems for GCDs*
- **Author(s)**: Ben Green, Aled Walker
- **Copyright**: Copyright © 2021 Ben Green, Aled Walker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02078 (`arXiv:2012.02078`, updated 2020-12-16); DOI: https://doi.org/10.1017/s0963548321000092; Combinatorics, Probability and Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 1–5 of `main.tex` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

- **Section 1** (`main.tex`, lines 106–128): Theorem 1.1 (`mainthm`, plus scale-free `mainthm_pos` and explicit threshold `mainthm_at_threshold`), Remarks 1–5 (`mainthm_crude`, `mainthm_diag`, `tight_delta_one_example`, `tight_delta_lt_one_example`, `chase_diag_delta_one`, `mainthm_prefix_intervals`), and a joint intended-domain non-vacuity witness (`mainthm_witness`). Remark 2's passing pointer to Chow's construction in Koukoulopoulos–Maynard (Section 15) is an external literature citation rather than a theorem of this paper.
- **Section 2** (`main.tex`, lines 155–200): Lemma 2.1 (`conc_lem` and finite-support form `conc_lem_finset`), derived from the reusable $\ell^p$-dominated diagonal concentration theorem (`SequenceSpace.diagonalConcentration_of_isProbabilityMeasure`). As documented in `## Formalization Notes`, the statement of Lemma 2.1 in `main.tex` omits the hypothesis $0 \le \lambda$ (which holds in the Section 3 application $\lambda = p^{-1/q}$); `conc_lem` includes $0 \le \lambda$ and generalizes to arbitrary probability measures on $\mathbb{Z}^2$, while `erratum_conc_lem_neg_lambda` gives a compiling counterexample when $0 \le \lambda$ is omitted.
- **Section 3** (`main.tex`, lines 205–238): Propositions 3.1 and 1.2 (`minimal_counterexample_p`, `minimal_counterexample`) via shared local/global $p$-adic concentration engines (`local_conc_of_pair_bounds`, `global_conc_of_local`).
- **Section 4** (`main.tex`, lines 244–283): Valuation defects (`defectPlus`, `defectMinus`, `defect`), the multiplicative identity Eq. (4.2) (`defect_mul_defect_eq_div_gcd_sq`), Lemma 4.1 (`card_defect_le`), and Proposition 1.3 (`not_counterexample` and `not_counterexample_pos`).
- **Section 5** (`main.tex`, lines 284–299): Theorem 5.1 (`squarefree_mainthm`), the deduction of Theorem 1.1 for square-free sets (`mainthm_of_squarefree`), the non-square-free counterexample `nonSquarefreeSet` (`nonSquarefreeSet_ratio_le`, `nonSquarefreeSet_card_ge_log`, `nonSquarefreeSet_refutes_squarefree_bound`), and a joint non-vacuity witness (`squarefree_mainthm_witness`).

## Repository Layout

| File | Mathematical Contents |
|:--- |:--- |
| [`PaperLib/Analysis/SequenceSpace/DiagonalConcentration.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SequenceSpace/DiagonalConcentration.lean) | Diagonal concentration for $\ell^p$-dominated probability measures on $\mathbb{Z}^2$ ($1 < p < 2$) and discrete weight bridges |
| [`Concentration.lean`](Papers/arxiv_2012_02078/Concentration.lean) | Section 2: Lemma 2.1, discrete specialization, Dirac witness, and $\lambda < 0$ formalization note counterexample |
| [`PrimesAndDefect.lean`](Papers/arxiv_2012_02078/PrimesAndDefect.lean) | Sections 1 & 4: prime supports, valuation defects, Eq. (4.2), Lemma 4.1, Proposition 1.3 |
| [`MinimalCounterexample.lean`](Papers/arxiv_2012_02078/MinimalCounterexample.lean) | Section 3: prime threshold, $p$-rescaling, local/global concentration engines, Propositions 3.1 and 1.2 |
| [`MainTheorem.lean`](Papers/arxiv_2012_02078/MainTheorem.lean) | Section 1: Theorem 1.1, Remarks 1–5, and joint non-vacuity witness |
| [`SquareFree.lean`](Papers/arxiv_2012_02078/SquareFree.lean) | Section 5: Theorem 5.1, deduction of Theorem 1.1, and non-square-free counterexample |
| [`../arxiv-2012.02078.lean`](Papers/arxiv_2012_02078/) | Top-level export module for `Papers.arxiv_2012_02078` |
