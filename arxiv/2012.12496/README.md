# Active Sampling for Accelerated MRI with Low-Rank Tensors (`arXiv:2012.12496v2`)

## Source & Attribution

- **Title**: *Active Sampling for Accelerated MRI with Low-Rank Tensors*
- **Author(s)**: Zichang He, Bo Zhao, Zheng Zhang
- **Copyright**: Copyright © 2020 Zichang He, Bo Zhao, Zheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12496 (`arXiv:2012.12496v2`, updated 2021-05-22); arXiv cs.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, optimization formulations, active sampling rules, and theoretical results in `arXiv:2012.12496v2` (`main.tex`, compiling `introduction.tex`, `preliminary.tex`, `active_strategy.tex`, `numerical_result.tex`, and `conclusion.tex`) inside `namespace Papers.arxiv_2012_12496`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Formalized mathematical content**:
  - Multilinear tensor unfolding/folding (`Unfold_k`, `Fold_k`), Frobenius norm, overlapped tensor nuclear norm completion (Eq. 1), the variable-splitting reformulation (Eq. 2) with exact minimizer equivalence and existence, and finite-step observation-set convergence of the active tensor completion loop (`Figure/framework.png`).
  - Query-by-Committee greedy element selection, data-consistent mode-$k$ low-rank approximations (Eq. 3), committee expectation and predictive variance tensor (Eq. 4), the error–variance decomposition Lemma 1 (Eq. 5) $\mu_{\mathrm{rec}} = \sum_{n=1}^N w_n \mu_n - \mu$, thin-SVD normalized left/right and mode-averaged leverage scores (Eqs. 6–8), the four greedy utility measures (`Var`, `Lev`, `Var + Lev`, `Var × Lev`), additive pattern-constrained and batch active sampling (Eq. 9), and Cartesian fiber specialization.
  - $k$-space relative error (`k-test`), mean square error (`MSE`), signal-to-error ratio (`SER`), and peak signal-to-noise ratio (`PSNR`) (originating from commented-out `numerical_result.tex:30-35` in `v2` rather than active `Eqs. (9)–(10)`), error monotonicity theorems, and an end-to-end $2 \times 2 \times 2$ concrete verification theorem.
- **Empirical evaluations**: MATLAB runtime experiments and numerical tables/plots on the $256 \times 256 \times 256$ brain MRI dataset in Section IV (`numerical_result.tex`, Figs. 2–3) are empirical benchmarks rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2012_12496.lean` — Root export module for `Papers.arxiv_2012_12496`.
- `Papers/arxiv_2012_12496/TensorCompletion.lean` — Section II (`preliminary.tex`): multilinear folding/unfolding, overlapped nuclear norm tensor completion (Eq. 1), variable-splitting equivalence and minimizer existence (Eq. 2), and iterative active acquisition convergence (Fig. 1).
- `Papers/arxiv_2012_12496/ActiveSampling.lean` — Section III (`active_strategy.tex`): Query-by-Committee element selection, mode approximations (Eq. 3), predictive variance (Eq. 4), the error–variance Lemma 1 (Eq. 5), leverage scores (Eqs. 6–8), the four utility strategies (`Var`, `Lev`, `Var + Lev`, `Var × Lev`), and pattern-constrained / batch active sampling (Eq. 9).
- `Papers/arxiv_2012_12496/EvaluationMetrics.lean` — Section IV (`numerical_result.tex`): `k-test`, `MSE`, `SER`, and `PSNR` (from commented-out `numerical_result.tex:30-35`), error-monotonicity theorems, and a concrete $2 \times 2 \times 2$ verification witness.

## Formalization Notes

- **Weight normalization in Lemma 1 (Eq. 5)**: The theorem `totalEnsembleError_eq_sum_sub_totalPredictiveVariance` explicitly includes the standing expectation normalization hypothesis $\sum_{k=1}^d w_k = 1$ (instantiated in the paper by the ADMM uniform weights $w_n = 1/N$). The Lean statement also aligns the minor index typo in the source ($\mu_i$ vs. $\mu_n$) to a consistent mode index $n$, matching $\mu_{\mathrm{rec}} = \sum_{n=1}^N w_n \mu_n - \mu$. Moreover, `totalPredictiveVariance` is defined as the algebraic entry sum $\sum_\xi V(\xi)$, which coincides with $\|\mathrm{vec}(\mathcal{V})\|_1$ whenever $0 \le w_k$ for all $k$.
- **Weighted generalization of Eqs. (1)–(2)**: In the `v2` manuscript, Eqs. (1)–(2) are stated in unweighted form ($\alpha_k = 1$). The formalization parameterizes the overlapped tensor nuclear norm and variable-splitting objective by arbitrary positive mode weights $\alpha : \mathrm{Fin}\,d \to \mathbb{R}$ (`0 < \alpha k`), which specializes directly to the active unweighted `v2` Eqs. (1)–(2) at $\alpha_k = 1$ as well as the commented weighted formulation.
- **Max-normalization for Methods 3–4 (`Var + Lev`, `Var × Lev`)**: Because the paper specifies "normalized variance and leverage scores" for Methods 3–4 without fixing a specific normalization rule, `normalizeUtility` uses max-normalization $U / \max_\xi U(\xi)$ (guarded to $0$ when $\max_\xi U(\xi) \le 0$), scaling nonnegative utility tensors into $[0, 1]$.
- **Commented-out `v2` status of `SER` and `PSNR`**: The `k-test`, `MSE`, `SER`, and `PSNR` metric definitions and monotonicity theorems in `EvaluationMetrics.lean` correspond to formulas located in commented-out lines `numerical_result.tex:30-35` of the `v2` source rather than active numbered equations in the compiled PDF.
