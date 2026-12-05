# Degenerate Polyexponential Functions and Degenerate Bell Polynomials (`arXiv:2002.02665`)

Lean 4 formalization of Taekyun Kim and Dae San Kim, *"Degenerate polyexponential functions and degenerate Bell polynomials"* (`arXiv:2002.02665`, *Journal of Mathematical Analysis and Applications*, DOI `10.1016/j.jmaa.2020.124017`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

**Scope summary**: All sound definitions, constructions, Section 2 results (eqs. (15)–(34), Theorem 1, Lemma 2, Theorems 3–6, Theorems 8–14, including adjusted formulations for `main.tex:225`, `main.tex:502`, and explicit convergence/pole domains), and Section 3 results (eqs. (54)–(63) and repaired `main.tex:554`) are proved in full. **Corollary 7** (`main.tex:350-355`, Eq. (38)) is false as a general identity and is formally refuted under standard Lean axioms (alongside sharp proofs of the valid $x = 0$ and terminating $\lambda = 1 / m$, $m < \|\delta\|$ subcases); no downstream theorem in `arXiv:2002.02665` depends on Corollary 7.

## Formalization Notes

The notes below record mathematical discrepancies and omitted convergence hypotheses found while formalizing Taekyun Kim and Dae San Kim, *"Degenerate polyexponential functions and degenerate Bell polynomials"* (`arXiv:2002.02665`, *Journal of Mathematical Analysis and Applications*, `main.tex`). All counterexamples and amended identities are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Corollary 7 (`main.tex:350-355`, Eq. (38)) — Divergent Series Expansion

**Compiled statement (`main.tex:350-355`)**:
For $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(\delta) > 0$, the paper states
$$e_\lambda(x, \delta \mid s) = e_\lambda(x) \sum_{n=0}^{\infty} \binom{-s}{n} \frac{1}{\delta^{s+n}} \mathrm{Bel}_{n,\lambda}(x).$$

**Statement discrepancy**:
The derivation in eq. (38) (`main.tex:344-348`) expands $(1 + k/\delta)^{-s} = \sum_{n=0}^{\infty} \binom{-s}{n}(k/\delta)^n$ for every $k \in \mathbb{N}$ and interchanges the outer sum over $k$ with the inner sum over $n$. However, the binomial expansion of $(1 + k/\delta)^{-s}$ converges only when $k < \|\delta\|$, and for generic $(\lambda, x)$ the coefficients $\mathrm{Bel}_{n,\lambda}(x)$ grow faster than $C \|\delta\|^n$ for every $\delta \in \mathbb{C}$ (super-exponentially at $\lambda = 0, x = 1$, and like $n! / R^n$ whenever the generating function $e_\lambda(x e^t) e_\lambda^{-1}(x)$ has finite radius of analyticity $R < \infty$, e.g. at $\lambda = -1, x = 1/2$ with $R = \ln 2$, or $\lambda = 2, x = 1/4$ with $R = \sqrt{(\ln 2)^2 + \pi^2}$). Consequently, the right-hand side diverges for every $\delta$ with $\mathrm{Re}(\delta) > 0$.

**Formalized refutations and valid subcases**:
- Refuted universally under all standing and local regularity hypotheses in `Papers.arxiv_2002_02665.corollary7_false` (complex) and `Papers.arxiv_2002_02665.corollary7_real_false` (positive real parameters $\lambda, x, \delta, s > 0$).
- Explicit divergence and inequality witnesses for every $\delta$ with $\mathrm{Re}(\delta) > 0$: `cor7_disproof_zero_forall_delta` / `cor7_disproof_zero` ($\lambda = 0, x = 1$), `cor7_disproof_neg_one_forall_delta` / `cor7_disproof_neg_one` ($\lambda = -1, x = 1/2$), and `cor7_disproof_two_forall_delta` / `cor7_disproof_two` ($\lambda = 2, x = 1/4$).
- Standing-hypothesis non-vacuity: `Papers.arxiv_2002_02665.standingHypotheses_nonvacuous`.
- Sharp valid special cases: when $x = 0$ (`degPolyExp_zero_eq_newDegBellPoly_series`), or when $\lambda = 1/m$ ($m \in \mathbb{N}_{\ge 1}$) with $m < \|\delta\|$ and $1 + x/m \in \mathrm{slitPlane}$ (`degPolyExp_eq_newDegBellPoly_series_of_inv_nat`, `degPolyExp_eq_cDegExp_mul_tsum_of_inv_nat`), the $k$-sum terminates at $k \le m < \|\delta\|$ and the identity holds.
- Downstream results not formalized (depend on refuted Corollary 7): None (no subsequent theorem, lemma, or identity in `arXiv:2002.02665` uses Corollary 7).

### 2. Unnumbered Display at `main.tex:502` — Missing Factor $x$

**Compiled statement (`main.tex:502`)**:
For $p \ge 2$, the paper prints
$$\mathrm{Bel}_{p,\lambda}(x) = \frac{x e_\lambda^{-1}(x)}{1 + \lambda x} e_\lambda(x, 1 \mid 1 - p) - \frac{\lambda}{1 + \lambda x} \sum_{l=0}^{p-2} \binom{p-1}{l} \mathrm{Bel}_{l+1,\lambda}(x).$$

**Statement discrepancy**:
Comparing with the preceding line eq. (53) (`main.tex:498`),
$$e_\lambda(x, 1 \mid 1 - p) x e_\lambda^{-1}(x) = (1 + \lambda x)\mathrm{Bel}_{p,\lambda}(x) + \lambda x \sum_{l=0}^{p-2} \binom{p-1}{l} \mathrm{Bel}_{l+1,\lambda}(x),$$
the second numerator omits the factor $x$.

**Counterexample and repair**:
- Counterexample: `Papers.arxiv_2002_02665.line502_counterexample` ($\lambda = 1, x = 1/2, p = 2$: the printed RHS evaluates to $2/9$, whereas $\mathrm{Bel}_{2,1}(1/2) = 1/3$).
- Adjusted formulation: `Papers.arxiv_2002_02665.newDegBellPoly_eq_sub_degPolyExp` restores the factor $x$ in $\frac{\lambda x}{1 + \lambda x}$ (with $x \neq 0$ and $1 + \lambda x \neq 0$).

### 3. Unnumbered Display at `main.tex:554` — Shifted Summation Index Range

**Compiled statement (`main.tex:554`)**:
For positive integer $n$ and nonnegative integer $p$, the paper prints
$$\sum_{k=0}^{n-1} (k)_{p,\lambda} = \frac{1}{p+1} \sum_{l=0}^{p} \binom{p+1}{l} (n)_{l,\lambda} \beta_{p+1-l,\lambda}.$$

**Statement discrepancy**:
Substituting the binomial expansion $\beta_{p+1,\lambda}(n) = \sum_{l=0}^{p+1} \binom{p+1}{l} (n)_{l,\lambda} \beta_{p+1-l,\lambda}$ into eq. (63) cancels the $l = 0$ term $\beta_{p+1,\lambda}$ and retains $1 \le l \le p+1$ (including $l = p+1$). The printed range $0 \le l \le p$ inaccurately includes $\beta_{p+1,\lambda}$ ($l = 0$) and omits $(n)_{p+1,\lambda}$ ($l = p+1$).

**Counterexample and repair**:
- Counterexample: `Papers.arxiv_2002_02665.line554_counterexample` ($n = 2, p = 1$: at $\lambda = 0$ the LHS is $1$ while the printed RHS is $-11/12$; at $\lambda = 1$ the LHS is $1$ while the printed RHS is $0$).
- Adjusted formulations: `Papers.arxiv_2002_02665.sum_degenerateDescFactorial_eq_sum_choose` (using `Finset.Icc 1 (p + 1)`) and `Papers.arxiv_2002_02665.sum_degenerateDescFactorial_eq_sum_range_choose` (re-indexed as $\sum_{l=0}^{p} \binom{p+1}{l} (n)_{p+1-l,\lambda} \beta_{l,\lambda}$).

### 4. Unnumbered Display at `main.tex:225` — Integrand Argument Typo

**Compiled statement (`main.tex:225`)**:
The display writes $e_\lambda(x, \delta \mid p + 1) = \frac{1}{x^\delta}\int_0^x t^{\delta-1} e_\lambda(x, \delta \mid p)\,dt$, placing the constant upper limit $x$ inside the integrand instead of the integration variable $t$.

**Counterexample and repair**:
- Counterexample: `Papers.arxiv_2002_02665.line225_typo_counterexample` ($\lambda = 0, \delta = 1, p = 0, x = 1$: the printed RHS evaluates to $e$, whereas $e_0(1, 1 \mid 1) = e - 1$).
- Adjusted formulation: `Papers.arxiv_2002_02665.degPolyExp_succ_eq_integral` (and $\delta = 1$ case `degPolyExp_one_succ_eq_integral`) with integrand $t^{\delta - 1} e_\lambda(t, \delta \mid p)$ for $x > 0$ and $\mathrm{Re}(\delta) > 0$.

### 5. Omitted Convergence, Pole, and Branch Hypotheses

1. **Convergence radius of $e_\lambda(x, \delta \mid s)$ (`main.tex:137-282, 311-348, 480-503`)**: The ratio of consecutive terms in $\sum_{n=0}^{\infty} \frac{(1)_{n,\lambda}}{n!(n+\delta)^s} x^n$ has modulus $\to \|\lambda x\|$, so the series converges across all $x$ only when $\lambda = 0$ or when the series terminates ($\lambda = 1/m$ for $m \in \mathbb{N}_{\ge 1}$), and otherwise requires $\|\lambda x\| < 1$. Counterexample outside this disk: `thm1_divergence_counterexample` ($\lambda = -1, x = 2, \delta = 1$). Lemma 2 (`main.tex:185-190`) and `main.tex:502` also require $x \neq 0$ and $1 + \lambda \neq 0$ (or $1 + \lambda x \neq 0$), and the generating-function identities for $\mathrm{Bel}_{n,\lambda}(x)$ require $\lambda = 0$ or $1 + \lambda x \in \mathrm{slitPlane}$.
2. **Asymptotic limit of $d_\lambda(\delta, x)$ (`main.tex:157`)**: $\lim_{x \to \infty} d_\lambda(\delta, x) = \Gamma_{-\lambda}(\delta)$ requires $\lambda \le 0$ and (when $\lambda < 0$) $\mathrm{Re}(\delta) < (-\lambda)^{-1}$ (`tendsto_incompleteDegGamma_atTop`). Counterexample when $\mathrm{Re}(\delta) \ge (-\lambda)^{-1}$: `line157_divergence_counterexample` ($\lambda = -1, \delta = 1$, where $d_{-1}(1, x) = \ln(1 + x) \to +\infty$).
3. **Theorem 4 Taylor expansion (`main.tex:273-282`)**: Expanding $e_\lambda(x, \delta - z \mid s)$ about $z = 0$ requires $\|z\| < \|\delta\|$ (present in Theorem 3 at `main.tex:243`, omitted in Theorem 4) to avoid the pole at $\delta - z = 0$ (`hasSum_degPolyExp_sub`, `hasSum_degPolyExp_sub_nat`).
4. **Theorem 5 Hankel representation (`main.tex:311-320`)**: For non-terminating $\lambda \neq 0$, integrating $e_\lambda(x e^t)$ along a Hankel contour of inner radius $\kappa > 0$ requires $\|\lambda x\| e^\kappa < 1$ so that $1 + \lambda x e^t \neq 0$ and the power series converges uniformly on the contour (`degPolyExp_eq_hankelBranchIntegral`, `exists_pos_degPolyExp_eq_hankelBranchIntegral`, `degPolyExp_nat_eq_hankelBranchIntegral`).
5. **Degenerate Lerch, Hurwitz, and Riemann zeta functions (`main.tex:505-538`, Eqs. (54)–(60))**: The series $\Phi_\lambda(x, s, \delta) = \sum_{n=0}^{\infty} \frac{(1)_{n,\lambda}}{(n+\delta)^s} x^n$ diverges for all $x \neq 0$ whenever $\lambda \notin \{0\} \cup \{1/m : m \in \mathbb{N}_{\ge 1}\}$ (`degLerchZeta_divergence_neg_one`), and at $\lambda = 0$ converges when $\|x\| < 1$ or ($\|x\| \le 1$ and $\mathrm{Re}(s) > 1$) (`degLerchZeta_divergence_zero_outside_disk`). Accordingly, the Laplace representation (eq. (54)) is formalized at $\lambda = 0$ and $\lambda = 1/m$, and the limits $\lambda \to 0$ (`main.tex:514, 530`) are formalized along $\lambda = 1/m$ as $m \to \infty$ (`tendsto_degLerchZeta_inv_nat`, `tendsto_degHurwitzZeta_inv_nat`, `tendsto_degRiemannZeta_inv_nat`).

### 6. Minor Typographical Notes in Compiled TeX

For traceability against `main.tex` (with no impact on the formalized Lean statements): `main.tex:75` prints $k!$ instead of $l!$; `main.tex:114` prints $(x)_{b,\lambda}$ instead of $(x)_{n,\lambda}$; `main.tex:314` prints $e_\lambda e(xe^t)$ instead of $e_\lambda(xe^t)$; `main.tex:351` includes an unused quantifier $n \ge 0$; `main.tex:461` writes $dt$ instead of $dx$ in the $x$-integral; and `main.tex:475-477` writes $\delta^{n-k}$ for $\delta^{p-k}$ and omits $(x)$ in $\mathrm{Bel}_{k,\lambda}$ in intermediate proof lines before stating Theorem 14 cleanly at `main.tex:483`.

## Source & Attribution

- **Title**: *Degenerate polyexponential functions and degenerate Bell polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2002.02665 (`arXiv:2002.02665`); DOI: https://doi.org/10.1016/j.jmaa.2020.124017; Journal of Mathematical Analysis and Applications (Rank #118)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Corollary 7** (`main.tex:350-355`, Eq. (38), `arXiv:2002.02665`): Formally refuted under standard Lean axioms by `Papers.arxiv_2002_02665.corollary7_false` (general complex parameters under `0 < δ.re`, `0 < s.re`, `lam ≠ 0`, `x ≠ 0`, `‖lam * x‖ < 1`, `1 + lam * x ∈ Complex.slitPlane`), `Papers.arxiv_2002_02665.corollary7_real_false` (positive real parameters `0 < lam`, `0 < x`, `0 < δ`, `0 < s`, `|lam * x| < 1`, `0 < 1 + lam * x`), `Papers.arxiv_2002_02665.cor7_disproof_zero_forall_delta` / `Papers.arxiv_2002_02665.cor7_disproof_zero` ($\lambda = 0, x = 1$), `Papers.arxiv_2002_02665.cor7_disproof_neg_one_forall_delta` / `Papers.arxiv_2002_02665.cor7_disproof_neg_one` ($\lambda = -1, x = 1/2$), and `Papers.arxiv_2002_02665.cor7_disproof_two_forall_delta` / `Papers.arxiv_2002_02665.cor7_disproof_two` ($\lambda = 2, x = 1/4$), with standing-hypothesis non-vacuity verified in `Papers.arxiv_2002_02665.standingHypotheses_nonvacuous`. Corollary 7 claimed that for $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(\delta) > 0$, $e_\lambda(x, \delta \mid s) = e_\lambda(x) \sum_{n=0}^{\infty} \binom{-s}{n} \frac{1}{\delta^{s+n}} \mathrm{Bel}_{n,\lambda}(x)$; however, the termwise binomial expansion of $(1 + k / \delta)^{-s}$ diverges whenever $k \ge \|\delta\|$, and for generic $(\lambda, x)$ the coefficients $\mathrm{Bel}_{n,\lambda}(x)$ grow super-exponentially (or as $n! / R^n$ when $e_\lambda(x e^t) e_\lambda^{-1}(x)$ has finite convergence radius $R < \infty$), causing the series to diverge for every $\delta$ with $\mathrm{Re}(\delta) > 0$. Sharp valid subcases are proved in `Papers.arxiv_2002_02665.degPolyExp_zero_eq_newDegBellPoly_series` ($x = 0$) and `Papers.arxiv_2002_02665.degPolyExp_eq_newDegBellPoly_series_of_inv_nat` ($\lambda = 1 / m$, $m \ge 1$, $m < \|\delta\|$). See `## Formalization Notes` for details.

Downstream results not formalized (depend on refuted Corollary 7): None (no subsequent theorem, lemma, or identity in `arXiv:2002.02665` relies on Corollary 7; Theorems 8–14 and all Section 3 results are formalized in full).

## Module Map

| File | Contents |
|:--- |:--- |
| [Papers/arxiv_2002_02665.lean](Papers/arxiv_2002_02665/) | Root export module re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2002_02665/Defs.lean) | Core definitions (`cDegExp`, `polyExp`, `degPolyExp`, `newDegBellPoly`, `newDegBellNum`), series convergence, and domain guards |
| [PolyExp.lean](Papers/arxiv_2002_02665/PolyExp.lean) | Section 2: `degGamma`, `incompleteDegGamma`, `degEin`, `eulerOp`, eq. (15), Theorem 1, Lemma 2, and Theorems 3–5 |
| [DegBell.lean](Papers/arxiv_2002_02665/DegBell.lean) | Section 2: eq. (35), Theorem 6 (Dobinski), valid Corollary 7 subcases, Theorems 8–14, and repaired `main.tex:502` |
| [ZetaAndSums.lean](Papers/arxiv_2002_02665/ZetaAndSums.lean) | Section 3: `degLerchZeta`, `degHurwitzZeta`, `degRiemannZeta`, Laplace transforms, $\lambda = 1/m \to 0$ limits, degenerate Bernoulli bridge, eqs. (61)–(63), and repaired `main.tex:554` |
| [ErrataCounterexamples.lean](Papers/arxiv_2002_02665/ErrataCounterexamples.lean) | Standing-hypothesis non-vacuity, Corollary 7 refutations, and counterexamples to printed discrepancies and divergent regimes |

Reusable prerequisite module introduced in the shared library:
- `PaperLib.Analysis.Contour.HankelGamma`: oriented branch-cut Hankel contour integrals (`Complex.hankelBranchIntegral`, `Complex.IsHankelBranchIntegrable`), Cauchy loop-radius invariance, and reciprocal Gamma / logarithmic Hankel evaluations.
