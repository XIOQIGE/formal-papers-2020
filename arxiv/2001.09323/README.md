# An Identity for Generalized Bernoulli Polynomials (`arXiv:2001.09323v1`)

Lean 4 formalization of Redha Chellal, Farid Bencherif, and Mohamed Mehbali, *"Une identité pour les polynômes de Bernoulli généralisés"* (*Identity for generalized Bernoulli polynomials*).

## Formalization Notes

Source file checked: `An_identity_for_generalized_bernoulli_polynomials.tex` (`arXiv:2001.09323v1`, 2020-01-25).

The following eight printed equations in `arXiv:2001.09323v1` differ from the identities established by the paper's derivations. None of the Section 2 or Section 3 discrepancies are invoked in the proofs of Section 4.

### 1. Section 2, unnumbered classical Bernoulli polynomial sum (line 313)

- **Printed statement**: $\sum_{k=0}^{n} \binom{n}{k} B_k(x) = B_n(x) + x^n$.
- **Note**: Expanding $(e^t - 1) \sum_{n=0}^{\infty} B_n(x) \frac{t^n}{n!} = t e^{tx}$ yields $B_n(x + 1) - B_n(x) = n x^{n-1}$ rather than $x^n$.
- **Counterexample**: `Papers.arxiv_2001_09323.counterexample_sum_choose_bernoulli_poly_printed` in [`GeneralizedBernoulli.lean`](Papers/arxiv_2001_09323/GeneralizedBernoulli.lean), witnessed at $n = 1, x = 2$.
- **Formalized statement**: `Papers.arxiv_2001_09323.sum_choose_aeval_bernoulli_eq` proving $\sum_{k=0}^{n} \binom{n}{k} B_k(x) = B_n(x) + n x^{n-1}$.

### 2. Section 3, Aïder–Bencherif formula  and  (lines 342–351)

- **Printed statement**: For odd $r$ and integer $m \ge 1$,
  $$S_{n,n,r}^{(1)}(m, 0, 0) = \sum_{k=1}^{m-1} q_k(m, r, n),$$
  with middle term $\frac{r+1}{2} \binom{n+r}{\frac{r+1}{2}}^2 (k(m - k))^{n + \frac{r-1}{2}}$ in $q_k(m, r, n)$.
- **Note**: First, for odd $r$, the factor $k^{n + (r-1)/2} (k - m)^{n + (r-1)/2}$ carries the sign $(-1)^{n + (r-1)/2}$ when rewritten as $(k(m - k))^{n + (r-1)/2}$. Second, the two equal sums in $S_{n,n,r}^{(1)}(m, 0, 0)$ add with coefficient $(-1)^{2n+r+1} = +1$, so $S_{n,n,r}^{(1)}(m, 0, 0)$ equals $2 \sum_{k=1}^{m-1} q_k^{\mathrm{rep}}(m, r, n)$ (twice the single sum on the left-hand side of ).
- **Counterexample**: `Papers.arxiv_2001_09323.counterexample_ges1_printed` in [`Retrospective.lean`](Papers/arxiv_2001_09323/Retrospective.lean), witnessing both discrepancies at $n = 2, r = 3, m = 2$.
- **Amended theorems**: `Papers.arxiv_2001_09323.gessel_aider_bencherif_single_sum` and `Papers.arxiv_2001_09323.bernoulliSum_aider_bencherif_eq_two_mul`.

### 3. Section 3, classical Bernoulli recurrence (line 401)

- **Printed statement**: $B_{2n} = \frac{-1}{n+1} \sum_{k=0}^{2n-1} \binom{2n+1}{j} B_j$ for $n \ge 1$.
- **Note**: The denominator of the leading fraction is $2n + 1$ rather than $n + 1$ (and the summation index printed as $k = 0$ corresponds to $j = 0$, matching $0 \le j \le 2n - 1$ in the surrounding prose).
- **Counterexample**: `Papers.arxiv_2001_09323.counterexample_bernoulli_two_mul_printed_coeff` in [`Retrospective.lean`](Papers/arxiv_2001_09323/Retrospective.lean), witnessed at $n = 1$.
- **Formalized statement**: `Papers.arxiv_2001_09323.bernoulli_two_mul_eq_neg_inv_sum`.

### 4. Section 3, Gessel–Kaneko generalization  (lines 498–502)

- **Printed statement**: $(n + 1) S_{n,n+1,1}^{(1)}(m, 0, 0) := \sum_{k=0}^{n+1} m^{n+1-k} \binom{n+1}{k}(n+k+1) B_{n+k} = \sum_{k=1}^{m-1} p_k(m, 1, n)$.
- **Note**: The single sum $\sum_{k=0}^{n+1} m^{n+1-k} \binom{n+1}{k}(n+k+1) B_{n+k}$ equals both $(n + 1) S_{n,n+1,0}^{(1)}(m, 0, 0)$ (with third subscript $r = 0$) and $\frac{1}{2} S_{n,n,1}^{(1)}(m, 0, 0)$, rather than $(n + 1) S_{n,n+1,1}^{(1)}(m, 0, 0)$.
- **Counterexample**: `Papers.arxiv_2001_09323.counterexample_t24_lhs_index_printed` in [`Retrospective.lean`](Papers/arxiv_2001_09323/Retrospective.lean), witnessed at $n = 1, m = 2$.
- **Formalized statement**: `Papers.arxiv_2001_09323.gessel_kaneko_generalization`.

### 5. Section 3, Chen–Sun $r = 3$ formula  (lines 511–525)

- **Printed statement**: $S_{n,n,3}^{(1)}(m, 0, 0) := \sum_{k=0}^{n+3} m^{n+3-k} \binom{n+3}{k} \binom{n+k+3}{3} B_{n+k} = \sum_{k=1}^{m-1} p_k(m, 3, n)$, defining $p_k(m, 3, n)$ in terms of $q_k(m, 3, n)$ from .
- **Note**: This equation inherits both discrepancies of  and  at $r = 3$: the single sum equals $\frac{1}{2} S_{n,n,3}^{(1)}(m, 0, 0)$, and $q_k(m, 3, n)$ requires the sign $(-1)^{n+1}$ on its middle term.
- **Counterexample**: `Papers.arxiv_2001_09323.counterexample_c1_printed` in [`Retrospective.lean`](Papers/arxiv_2001_09323/Retrospective.lean), witnessed at $n = 2, m = 2$.
- **Amended theorems**: `Papers.arxiv_2001_09323.chen_sun_r_three_single_sum` and `Papers.arxiv_2001_09323.chen_sun_r_three_bernoulliSum`.

### 6. Section 4.3, `Corollaire 3` (lines 739–750)

- **Printed statement**: Under $x + y + z = \alpha$ and $r \ge 1$, the right-hand side prints
  $$(-1)^n \binom{\ell + n + 2r}{r} \bigl(B_{n+\ell+1}^{(\alpha)}(x + y) - B_{n+\ell+1}^{(\alpha)}(y)\bigr).$$
- **Note**: Extracting the top $k = n + r$ and $k = \ell + r$ terms from  gives polynomial degree index $n + \ell + r$ rather than $n + \ell + 1$ (which agree when $r = 1$).
- **Counterexample**: `Papers.arxiv_2001_09323.counterexample_corollaire_three_printed` in [`Applications.lean`](Papers/arxiv_2001_09323/Applications.lean), witnessed at $\alpha = 1, x = 1, y = 1, z = -1, n = 1, \ell = 1, r = 2$.
- **Formalized statement**: `Papers.arxiv_2001_09323.corollaire_three_repaired`.

### 7. Section 4.3, `Corollaire 4` (lines 758–767)

- **Printed statement**: For $r \ge 1$, the right-hand side prints $(-1)^n \binom{n + \ell + 2r}{r} (n + \ell + 1) t^{n+\ell}$.
- **Note**: Applying $B_d(t + 1) - B_d(t) = d t^{d-1}$ at the exact degree $d = n + \ell + r$ from `Corollaire 3` yields $(n + \ell + r) t^{n+\ell+r-1}$ rather than $(n + \ell + 1) t^{n+\ell}$ (which agree at $r = 1$).
- **Counterexample**: `Papers.arxiv_2001_09323.counterexample_corollaire_four_printed` in [`Applications.lean`](Papers/arxiv_2001_09323/Applications.lean), witnessed at $t = 1, n = 1, \ell = 1, r = 2$.
- **Formalized statement**: `Papers.arxiv_2001_09323.corollaire_four_repaired`.

### 8. Section 4.4, `Corollaire 6` equation  (lines 798–800)

- **Printed statement**: For odd $r$,
  $$\sum_{k=0}^{n+r} \binom{n+r}{k} \binom{n+k+r}{r} \frac{B_{n+k}(x)}{2^k (1 - x)^{n+k-1}} = (-1)^{n + \frac{r+1}{2}} \frac{r + 1}{2^{n+r}} \binom{n + r}{\frac{r+1}{2}}.$$
- **Note**: Dividing the proof's intermediate equation (lines 816–821) by $2 \cdot 2^{n+r} (1 - x)^{2n+r-1}$ yields $(-1)^{n + \frac{r-1}{2}} \frac{r + 1}{2^{n+r+1}} \binom{n + r}{\frac{r+1}{2}}$ (assuming $x \ne 1$). The printed right-hand side reverses the sign and omits a factor of $1/2$, whereas equation  on lines 803–805 records the exact sign and power of $2$.
- **Counterexample**: `Papers.arxiv_2001_09323.counterexample_corollaire_six_cor1_printed` in [`Applications.lean`](Papers/arxiv_2001_09323/Applications.lean), witnessed at $x = 0, n = 1, r = 1$.
- **Formalized statement**: `Papers.arxiv_2001_09323.corollaire_six_cor1_repaired`.

## Source & Attribution

- **Title**: *Identity for generalized Bernoulli polynomials*
- **Author(s)**: Redha Chellal, Farid Bencherif, Mohamed Mehbali
- **Copyright**: Copyright © 2020 Redha Chellal, Farid Bencherif, Mohamed Mehbali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.09323 (`arXiv:2001.09323v1`, version `arXiv:2001.09323v1`, submitted 2020-01-25); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Scope**: Complete formalization of all compiled mathematical definitions, lemmas, theorems, and corollaries in Sections 1, 2, 3, and 4 (including Applications 1–4) of `An_identity_for_generalized_bernoulli_polynomials.tex` (`arXiv:2001.09323v1`).
- **Namespace**: All declarations live in `namespace Papers.arxiv_2001_09323`.
- **Canonical carriers**: Reuses `bernoulliPowerSeries`, `Polynomial.bernoulli`, and `_root_.bernoulli` from Mathlib; formal power-series logarithms and binomial series from `TauCeti.RingTheory.PowerSeries.Log`; and `Polynomial.IsAppellSequence`, `Polynomial.fwdDiffLinearMap`, `higherOrderBernoulli`, and `Polynomial.higherOrderBernoulli` from `PaperLib`.
- **Statement discrepancies**: Eight printed formula discrepancies (one in Section 2, four in Section 3, and three in Section 4) are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`. In Application 4, division by $(1 - x)^{n+k-1}$ explicitly assumes `x ≠ 1`.

## Section-to-Module Mapping

| Source section & labels | Module | Key declarations |
|:--- |:--- |:--- |
| §1 & §2 (, , , , , , , , , –, line 313) | [`GeneralizedBernoulli.lean`](Papers/arxiv_2001_09323/GeneralizedBernoulli.lean) | `bernoulliPowerSeriesPow`, `genBernoulliPoly`, `genBernoulliNum`, `bernoulliSum`, `isAppellSequence_genBernoulliPoly`, `umbralBernoulliOp`, `umbralBernoulliOp_X_add_C_pow`, `derivative_comp_umbralBernoulliOp`, `umbralBernoulliOp_comp_fwdDiffLinearMap`, `sum_choose_aeval_bernoulli_eq`, `counterexample_sum_choose_bernoulli_poly_printed` |
| §4 Main Theorem (, , line 614), §4.1 Application 1, & §4.2 Application 2 (`Corollaire 1`, , Nielsen, Agoh) | [`MainIdentity.lean`](Papers/arxiv_2001_09323/MainIdentity.lean) | `main_identity_poly`, `main_identity_eval`, `bernoulliSum_main_identity`, `application_one_gessel_poly`, `application_one_gessel_poly_eval`, `bernoulliSum_one_shifted_eq`, `corollaire_one_nielsen_agoh_poly`, `nielsen_identity_eval`, `agoh_derivative_expansion_poly`, `agoh_identity_eval` |
| §4.3 Application 3 (`Corollaire 2`–`5`: , , , Neto, Sun, Chen, Wu–Sun–Pan, ) & §4.4 Application 4 (`Corollaire 6`: , , Chang–Ha) | [`Applications.lean`](Papers/arxiv_2001_09323/Applications.lean) | `bernoulliSum_eq_zero_of_add_eq`, `corollaire_two_s1`, `corollaire_two_s2`, `corollaire_two_s4_nat`, `corollaire_two_s4_int`, `corollaire_three_repaired`, `corollaire_four_repaired`, `corollaire_five_s20`, `corollaire_six_cor1_repaired`, `corollaire_six_fi2`, `corollaire_six_fi2_rat`, `app4_chang_ha_cor1b`, `non_integer_complex_order_benchmark` |
| §1 & §3 Retrospective (, , , , , , , , , line 401, Vassilev–Missana, Neto, , , , ) | [`Retrospective.lean`](Papers/arxiv_2001_09323/Retrospective.lean) | `bernoulliSum_one_one_zero_zero`, `gessel_bernoulliSum_formula`, `gessel_bernoulliSum_reflected`, `gessel_odd_bernoulli_sum`, `sum_Ico_zpow_sub_zpow_eq_zero_of_even`, `gessel_aider_bencherif_single_sum`, `bernoulliSum_aider_bencherif_eq_two_mul`, `lucas_bernoulli_identity`, `kaneko_bernoulli_recurrence`, `bernoulli_two_mul_eq_neg_inv_sum`, `vassilev_missana_identity`, `retro_neto_identity`, `gessel_r_zero_bernoulliSum`, `gessel_kaneko_generalization`, `chen_sun_r_three_single_sum`, `chen_sun_r_three_bernoulliSum` |
| Paper entry module | [`../arxiv-2001.09323.lean`](Papers/arxiv_2001_09323/) | Re-exports all four modules |
