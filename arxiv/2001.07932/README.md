# Lean 4 Formalization of *A new goodness of fit test for normal distribution based on Stein's characterization*

Lean 4 formalization of Sudheesh K. Kattumannil's paper *A new goodness of fit test for normal distribution based on Stein's characterization* (`arXiv:2001.07932v4`, November 2023), verified against Lean v4.36.0 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `admit`s, and zero custom axioms.

## Source & Attribution

* **Source paper**: Adapted from Sudheesh K. Kattumannil, *A new goodness of fit test for normal distribution based on Stein's characterization*, `arXiv:2001.07932v4` (source file `Skk_22_November_2023.tex`, submitted January 2020, revised November 2023), https://arxiv.org/abs/2001.07932.
* **Source license**: Original paper copyright © 2020–2023 Sudheesh K. Kattumannil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications**: AI-generated Lean 4 translation and formal verification of the paper's mathematical statements, proofs, and asymptotic analysis (formalization code licensed under Apache-2.0). No endorsement by the original author is implied.

## Scope

This package formalizes the complete theoretical core of Section 1 and Section 2 of `arXiv:2001.07932v4`:

1. **Stein's identity and Theorem 1**: Characterization of the centered normal family $N(0, \sigma^2)$ ($\sigma^2 > 0$) via the variance-normalized zero-bias functional $e_X(x) = \frac{1}{\sigma^2}\mathbb{E}[X(X - x)\mathbf{1}(X \le x)]$ (in measure, random-variable, and existential forms).
2. **Departure measures and Equations (1)–(5)**: Identities relating $\Delta^*(F) = \int (e_X(x) - F(x))\,\mathrm{d}F(x)$ and $\Delta(F) = \frac{\Delta_1(F)}{2\sigma^2} - \frac{1}{2}$, unbiasedness of the degree-$2$ U-statistics $\widehat{\Delta}_1$ and $S^2$, the order-statistic representation of $\widehat{\Delta}$ (Equation (5)), exact vanishing $\Delta^*(F) = \Delta(F) = 0$ across the entire null family $H_0 = \{N(0, \sigma^2) : \sigma^2 > 0\}$, and a formal counterexample to the Section 2 line 90 claim that $\Delta^*(F) \neq 0$ under all alternatives $H_1$.
3. **Scale invariance and Remark 1**: Exact positive-scale invariance of $\widehat{\Delta}$, location-shift decomposition of $\widehat{\Delta}_1$, exact positive-affine invariance of the centered statistic $\widehat{\Delta}(X - \bar{X})$, and exact finite-sample pivotality across all composite normal laws $N(\mu, \sigma^2)$ ($\sigma^2 > 0$).
4. **Consistency, Theorem 2, and Corollaries 1–2 (Equations (6)–(10))**: Weak consistency of $\widehat{\Delta}_1$, $S^2$, and $\widehat{\Delta}$; conditional projection identities (Equations (6)–(9)) and Theorem 2's central limit theorem for $\sqrt{n}(\widehat{\Delta}_1 - \Delta_1(F))$ under explicit $L^4$ and zero-mean hypotheses; the exact repaired central limit theorem for $\sqrt{n}(\widehat{\Delta} - \Delta(F))$ via the combined U-statistic kernel $h_{\mathrm{eff}}$ (with non-degenerate positive limit variance under $H_0$); and formal refutations of the asymptotic variances $\sigma_1^2/\sigma^4$ and $\sigma_0^2$ stated in Corollaries 1 and 2 (Equation (10)).

Section 3 (Monte Carlo power simulations and real-data examples) is empirical and outside the scope of formal proof.

## Module Architecture

All declarations live in `namespace Papers.arxiv_2001_07932` across four modules in `Papers/arxiv_2001_07932/`:

* `Defs.lean`: Core definitions (`steinEvalFn`, `steinDepartureStar`, `steinKernel`, `steinDeltaOne`, `steinDeparture`, `steinUStatOne`, `steinDeltaHat`, `varianceKernel`, `steinEffectiveKernel`, `absDiffKernel`, and asymptotic variance functionals) plus kernel symmetry, measurability, and $L^1$/$L^2$ moment bounds.
* `Characterization.lean`: Stein's identity, Theorem 1 (general variance $\sigma^2 > 0$), Equations (1)–(5), U-statistic unbiasedness, null vanishing across $H_0$, and the symmetric-law / $\mathrm{Uniform}(-\sqrt{3}, \sqrt{3})$ counterexample to Section 2 line 90.
* `LocationScaleRemark.lean`: Positive-scale invariance of `steinDeltaHat`, location-shift expansion of `steinUStatOne`, positive-affine invariance of `steinDeltaHat ∘ centerVec`, and exact finite-sample composite-normal pivotality (Remark 1).
* `AsymptoticsAndJel.lean`: Weak consistency, Equations (6)–(9), Theorem 2, the exact repaired CLT for Corollaries 1–2 (`corollary_1_repaired`, `corollary_2_repaired`), strict positivity of the true null asymptotic variance, and formal refutations of the claimed variances in Corollaries 1–2. *(The module filename is retained for package-layout compatibility; jackknife empirical likelihood was removed by the author in v4.)*

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2001.07932v4`) | Lean Declaration (`Papers.arxiv_2001_07932`) | Status |
| :--- | :--- | :--- |
| Section 1 (Stein's identity) | `stein_identity_iff`, `stein_identity_rv_iff` | Proved |
| Section 2, line 73 ($e_X(x)$) | `steinEvalFn`, `steinEvalFn_map` | Defined |
| Theorem 1 (normal characterization) | `theorem_1_measure`, `theorem_1_rv`, `theorem_1_exists_gaussianReal` | Proved |
| Section 2, lines 88–90 ($\Delta^*(F) = 0$ on $H_0$) | `steinDepartureStar_gaussianReal_zero`, `steinDeparture_gaussianReal_zero` | Proved |
| Section 2, line 90 ($\Delta^*(F) \neq 0$ on $H_1$) | `steinDepartureStar_eq_zero_of_symmetric`, `refute_line_90_uniform_witness` | Refuted (see Notes) |
| Equations (1)–(4) | `eq_1_steinDepartureStar`, `eq_2_half_min_sq`, `eq_3_prod_lt`, `eq_asymmetric_steinDepartureStar`, `eq_4_steinDepartureStar_eq_steinDeparture` | Proved |
| Section 2, lines 117–121 ($\widehat{\Delta}_1$, $S^2$, $\widehat{\Delta}$) | `integral_steinUStatOne_eq_steinDeltaOne`, `integral_unbiasedSampleVariance_pi_eq_variance`, `steinDeltaHat_tendstoInProbability` | Proved |
| Equation (5) (order-statistic formula) | `eq_5_steinDeltaHat_eq_orderStatistic` | Proved |
| Remark 1 ($Y_i = X_i - \bar{X}$ invariance & pivotality) | `steinDeltaHat_const_mul`, `steinDeltaHat_centerVec_affine`, `map_steinDeltaHat_centerVec_gaussianReal` | Proved |
| Equations (6)–(9) (Hoeffding projection) | `eq_8_cond_exp_min_sq`, `eq_9_cond_exp_mul`, `eq_9_cond_exp_mul_of_mean_zero`, `refute_eq_9_nonzero_mean`, `steinSigmaOneSq_eq_variance_formula`, `steinSigmaOneSq_eq_steinVarFormula_of_mean_zero` | Repaired (see Notes) |
| Theorem 2 (CLT for $\widehat{\Delta}_1$) | `theorem_2_general`, `theorem_2` | Repaired (see Notes) |
| Corollary 1 (CLT for $\widehat{\Delta}$) | `corollary_1_repaired`, `steinClaimedAsympVar_eq_steinTrueAsympVar_add_half`, `refute_corollary_1` | Refuted & repaired (see Notes) |
| Corollary 2 & Equation (10) (null CLT for $\widehat{\Delta}$) | `corollary_2_repaired`, `steinTrueAsympVar_gaussianReal_zero_one_pos`, `steinClaimedNullVar_eq_steinTrueAsympVar_add_half`, `refute_corollary_2` | Refuted & repaired (see Notes) |

## Formalization Notes

During formalization of `arXiv:2001.07932v4` (`Skk_22_November_2023.tex`), we documented three mathematical points where the formal Lean statements require explicit hypotheses or corrections relative to the manuscript text:

1. **Alternative-hypothesis non-vanishing of $\Delta^*(F)$ (Section 2, line 90)**:
   While $\Delta^*(F) = \Delta(F) = 0$ indeed holds for every centered normal distribution $N(0, \sigma^2)$ with $\sigma^2 > 0$ (`steinDepartureStar_gaussianReal_zero`), the converse claim that $\Delta^*(F) \neq 0$ for every non-normal distribution $F \notin H_0$ does not hold in general. By the antithetic identity $h(a, b) + h(-a, -b) = (a - b)^2$ (`steinKernel_add_neg`), every symmetric continuous distribution with mean $0$ and finite positive variance satisfies $\Delta_1(F) = \sigma^2$ and hence $\Delta^*(F) = \Delta(F) = 0$ (`steinDepartureStar_eq_zero_of_symmetric`). In particular, `refute_line_90_uniform_witness` verifies that $\mathrm{Uniform}(-\sqrt{3}, \sqrt{3})$ is continuous, mean-zero, unit-variance, and non-normal, yet has $\Delta^*(F) = \Delta(F) = 0$. Consequently, the integrated departure $\Delta^*(F)$ detects asymmetry or departures in $\mathbb{E}[\min(X_1, X_2)^2 - X_1 X_2] / \sigma^2$, rather than characterizing normality on its own.

2. **Moment and centering hypotheses in Theorem 2 and Equation (9) (Section 2, lines 149–169)**:
   Theorem 2's proof applies Hoeffding's degree-$2$ U-statistic central limit theorem to $\widehat{\Delta}_1$ and simplifies $\mathbb{E}[X_1 X_2 \mid X_1 = x] = 0$ in Equation (9). Two implicit hypotheses are made explicit in Lean:
   * Finite fourth moment (`MemLp id 4 μ`), which ensures `steinKernel ∈ L^2(μ^{\otimes 2})` for the U-statistic CLT (`theorem_2_general`).
   * Zero mean ($\mathbb{E}[X] = 0$), which is needed for Equation (9) and the simplified Equation (6) variance expression (`eq_9_cond_exp_mul_of_mean_zero`, `steinSigmaOneSq_eq_steinVarFormula_of_mean_zero`, `theorem_2`). For general mean $\mu = \mathbb{E}[X]$, $\mathbb{E}[X_1 X_2 \mid X_1 = x] = \mu x$ (`eq_9_cond_exp_mul`), and `refute_eq_9_nonzero_mean` records the concrete witness $N(1, 1)$ at $x = 2$ where $\mathbb{E}[X_1 X_2 \mid X_1 = 2] = 2 \neq 0$.

3. **Asymptotic variance of the studentized statistic $\widehat{\Delta}$ in Corollaries 1 and 2 / Equation (10) (Section 2, lines 170–178)**:
   Corollaries 1 and 2 deduce $\sqrt{n}(\widehat{\Delta} - \Delta(F)) \xrightarrow{d} N(0, \sigma_1^2 / \sigma^4)$ (and $\sigma_0^2 = \sigma_1^2/\sigma^4$ under $H_0$ in Equation (10)) by invoking Slutsky's theorem with $S^2 \xrightarrow{p} \sigma^2$ in $\widehat{\Delta} = \frac{\widehat{\Delta}_1}{2 S^2} - \frac{1}{2}$. Because $\sqrt{n}(S^2 - \sigma^2)$ is $O_p(1)$ rather than $o_p(1)$, replacing $\sigma^2$ by $S^2$ contributes a first-order influence term:
   $$\widehat{\Delta} - \Delta(F) = \frac{\widehat{U}_{\mathrm{eff}}}{2 S^2}, \qquad h_{\mathrm{eff}}(x_1, x_2) = h(x_1, x_2) - \frac{\Delta_1(F)}{\sigma^2} \frac{(x_1 - x_2)^2}{2}.$$
   Applying Hoeffding's U-statistic CLT to $h_{\mathrm{eff}}$ together with Slutsky's theorem on $2 S^2 \xrightarrow{p} 2\sigma^2$ yields the exact repaired limit law $\sqrt{n}(\widehat{\Delta} - \Delta(F)) \xrightarrow{d} N(0, \mathrm{steinTrueAsympVar}(F))$ (`corollary_1_repaired`, `corollary_2_repaired`), with strictly positive limit variance under $N(0, 1)$ (`steinTrueAsympVar_gaussianReal_zero_one_pos`). Under every null law $N(0, \sigma^2)$ ($\sigma^2 > 0$), the projection of $h_{\mathrm{eff}}$ is odd whereas the sample-variance projection $(x^2 - \sigma^2)/2$ is even; orthogonality gives the exact identity
   $$\frac{\sigma_1^2}{\sigma^4} = \mathrm{steinTrueAsympVar}(N(0, \sigma^2)) + \frac{1}{2}$$
   (`steinClaimedNullVar_eq_steinTrueAsympVar_add_half`), yielding formal refutations of Corollaries 1 and 2 across all $N(0, \sigma^2)$ with $\sigma^2 > 0$ (`refute_corollary_1`, `refute_corollary_2`).

## Building

From a workspace configured with `PaperLib` and `TauCeti` on Lean v4.36.0:

```bash
LEAN_NUM_THREADS=1 lake build Papers
```
