# Exponential and Hypoexponential Distributions: Some Characterizations (`arXiv:2012.08498v1`)

Lean 4 formalization of George P. Yanev, *"Exponential and Hypoexponential Distributions: Some Characterizations"*, `arXiv:2012.08498v1`, `DOI: 10.3390/math8122207`, *Mathematics* 2020, 8, 2207.

## Formalization Notes

1. **Section 3, Proof of Theorem 3 (referred to in the proof header as Theorem 2), inductive step following Eq. `(28)` (`main.tex`, line 526)**:
   - **Compiled claim in `arXiv:2012.08498v1`**: In the inductive step for $k = r + 1$ ($r \ge 2$), the text states:
     > "Therefore, $q_{r+1} = d_{r+1} a_{r+1} = 0$ and, since $d_{r+1} < 0$, we have $a_{r+1} = 0$, which completes the induction proof."
   - **Mathematical issue**: By Lemma 2(iii) (Eq. `(10)`), for every $k \ge 1$ (including $k = r + 1 \ge 2$) and distinct positive weights $\mu_1, \dots, \mu_n$ ($\lambda_j = 1/\mu_j > 0$),
     $$d_{r+1} = \sum_{j=1}^n \frac{\ell_j}{\mu_j}\mu_j^{r+1} = \sum_{j=1}^n \ell_j \mu_j^r = \sum_{j=1}^n \frac{\ell_j}{\lambda_j^r} > 0,$$
     so $d_{r+1}$ is strictly positive rather than negative (and in Eq. `(28)` on line 508, the left-hand side $-q_k$ has the opposite sign from line 521).
   - **Counterexample**: Formalized in `Papers.arxiv_2012_08498.erratum_sec3_d_pos_counterexample` (`Papers/arxiv-2012.08498/Characterizations.lean`): for $n = 2$, $\mu = (1, 1/2)$ ($\lambda = (1, 2)$), and $r = 2$ ($k = r + 1 = 3$), we have $d_3 = 2 \cdot 1^2 + (-1) \cdot (1/2)^2 = 7/4 > 0$.
   - **Formalization**: Because $d_{r+1} > 0$ implies $d_{r+1} \neq 0$ (`sum_lagrangeWeight_div_pow_ge` in `LagrangeWeights.lean`), $d_{r+1} a_{r+1} = 0$ still forces $a_{r+1} = 0$, so Theorem 3 and its proof remain valid (`analytic_eq_one_add_id_of_lagrange_prod_eq_neg_id` in `LeibnizRecursion.lean`).

## Source & Attribution

- **Title**: *Exponential and Hypoexponential Distributions: Some Characterizations*
- **Author(s)**: George P. Yanev
- **Copyright**: Copyright © 2020 George P. Yanev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.08498 (`arXiv:2012.08498v1`); DOI: https://doi.org/10.3390/math8122207; Mathematics 2020, 8, 2207
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are placed inside `namespace Papers.arxiv_2012_08498` and re-exported by [`Papers/arxiv-2012.08498.lean`](Papers/arxiv_2012_08498/).
- **Canonical Carriers**: Exponential and hypoexponential probability measures and densities use `ProbabilityTheory.expMeasure`, `ProbabilityTheory.exponentialPDFReal`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`, `ProbabilityTheory.cdf`, `ProbabilityTheory.mgf`, `TauCeti.Probability.hypoexponentialMeasure`, `TauCeti.Probability.hypoexponentialPDFReal`, and `TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq`.

## Module Map

| Module | Role |
|:--- |:--- |
| [`LagrangeWeights.lean`](Papers/arxiv_2012_08498/LagrangeWeights.lean) | Lagrange interpolation basis weights $\ell_j$, polynomial degree identities (Lemma 2(i)–(ii)), strict positivity $\sum_{j=1}^n \ell_j / \lambda_j^k > 0$ via complete homogeneous symmetric polynomials (Lemma 2(iii)), and the harmonic specialization $\mu_j = 1/j$. |
| [`LaplaceTransforms.lean`](Papers/arxiv_2012_08498/LaplaceTransforms.lean) | Cramér's condition, Laplace transform $\varphi(t) = \mathbb{E}[e^{-tX}]$, analyticity on $(-t_0, \infty)$, strict positivity of $-\varphi'(0)$, survival-function Laplace transform $\int_0^\infty e^{-sx}(1 - F(x))\,dx = (1 - \varphi(s))/s$, uniqueness via Laplace determinacy, and distinct-rate hypoexponential density for $\sum_{i=1}^n \mu_i X_i$. |
| [`LeibnizRecursion.lean`](Papers/arxiv_2012_08498/LeibnizRecursion.lean) | Multinomial Leibniz rule (Eq. `(8)`), higher derivatives of $\prod_{i=1}^n \psi(\mu_i t)$ at $t = 0$ (Lemma 1, Eq. `(9)`), and power-series induction solving the reciprocal Laplace-transform functional equations for Theorem 1 and Theorem 3. |
| [`Characterizations.lean`](Papers/arxiv_2012_08498/Characterizations.lean) | Theorem 1 (Eq. `(2)`), Corollary 2 (Eq. `(5)`; Corollary 1 in prose), Arnold–Villaseñor $n = 2$ specialization, Theorem 3 (Eq. `(6)`; Theorem 2 in prose), Corollary 4 (Eq. `(7)`; Corollary 2 in prose), `iff` characterizations, joint non-vacuity witness, and the Section 3 formalization note counterexample. |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2012.08498v1`) | Lean Declaration (`Papers.arxiv_2012_08498`) |
|:--- |:--- |
| Section 1, Eqs. `(1)`–`(3)` (distinct-rate hypoexponential density of $S_n = \sum_{i=1}^n \mu_i X_i$) | `hasLaw_sum_const_mul_expMeasure_withDensity` |
| Section 1, Eq. `(2)` & Theorem 1 (characterization of $\mathrm{Exp}(r)$ via Lagrange-weighted density) | `theorem1_exponential_of_linComb_density` |
| Section 4, Concluding Remarks (`iff` extension of Theorem 1) | `theorem1_iff_exponential` |
| Section 1, Eq. `(5)` & Corollary 2 (Corollary 1 in prose; harmonic weights $\mu_j = 1/j$) | `corollary1_exponential_of_harmonic_density`, `corollary1_iff_exponential` |
| Section 4, Concluding Remarks (Arnold–Villaseñor $n = 2$ case) | `arnoldVillasenor_two_vars_iff` |
| Section 1, Eq. `(6)` & Theorem 3 (Theorem 2 in prose; characterization of $\mathrm{Exp}(1)$ via survival-function density) | `theorem2_unit_exponential_of_survival_density`, `theorem2_iff_unit_exponential` |
| Section 1, Eq. `(7)` & Corollary 4 (Corollary 2 in prose; harmonic weights $\mu_j = 1/j$ for $\mathrm{Exp}(1)$) | `corollary2_unit_exponential_of_harmonic_survival_density`, `corollary2_iff_unit_exponential` |
| Section 2, Eq. `(8)` (multinomial Leibniz rule) | `multinomial_leibniz_prod` |
| Section 2, Lemma 1, Eq. `(9)` ($k$-th derivative of $\prod_{i=1}^n \psi(\mu_i t)$ at $t = 0$) | `iteratedDeriv_prod_comp_const_mul_zero` |
| Section 2, Lemma 2(i)–(iii), Eq. `(10)` (Lagrange weight sums and positivity) | `sum_lagrangeWeight_eq_one`, `sum_lagrangeWeight_mul_pow_eq_zero`, `sum_lagrangeWeight_div_pow_eq_sum_piAntidiag`, `sum_lagrangeWeight_div_pow_ge`, `sum_lagrangeWeight_div_pow_eq_iff` |
| Section 3, Eqs. `(11)`–`(23)` (induction for Theorem 1) | `analytic_eq_one_add_mul_of_lagrange_prod_eq_one` |
| Section 3, Eqs. `(24)`–`(28)` (survival integral & induction for Theorem 3) | `integral_exp_neg_mul_survival`, `analytic_eq_one_add_id_of_lagrange_prod_eq_neg_id` |
| Joint non-vacuity check on `(Fin 2 → ℝ, Measure.pi (fun _ => expMeasure 1))` | `joint_hypotheses_nonvacuous_expMeasure` |
