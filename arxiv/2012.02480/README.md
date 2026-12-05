# An Integral Representation for the Lambert $W$ Function

Lean 4 formalization of **István Mező**, *"An integral representation for the Lambert $W$ function"*, `arXiv:2012.02480v2`.

## Source & Attribution

- **Title**: *An integral representation for the Lambert W function*
- **Author(s)**: István Mező
- **Copyright**: Copyright © 2020 István Mező (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02480 (`arXiv:2012.02480v2`); arXiv math.CA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical statement in `arXiv:2012.02480v2` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproven hypotheses. All paper-specific declarations reside inside `namespace Papers.arxiv_2012_02480`, building on the principal and lower real Lambert $W$ branches (`Real.lambertW`, `Real.lambertWNeg`, `Real.lambertWSeriesTerm`) and Mathlib's Gamma, complex-analytic, and Lebesgue integration libraries.

- **Nuttall–Bouwkamp Integral (Eq. (1), )**: Proved for all real $\nu \ge 0$ (`nuttall_bouwkamp_integral`), rather than being assumed as an external input. For $0 < \nu < 1$, we deform the contour $\gamma(t) = t \cot t + i t$ in the open upper half-plane onto a horizontal line just above $\mathbb{R}$, pass to the boundary by dominated convergence, and combine the resulting Laplace–Gamma integral with Euler's reflection formula $\Gamma(\nu)\Gamma(1 - \nu) = \pi / \sin(\pi \nu)$; holomorphic continuation on $\{s \in \mathbb{C} : \mathrm{Re}\,s > 0\}$ extends the evaluation to all $\nu > 0$.
- **Series Derivation and Analytic Continuation of the $W_0$ Integral (Eqs. (2)–(4), , , )**: Section 2 of `arXiv:2012.02480v2` derives the integral representation of $W_0(x)$ by termwise integration of the Maclaurin series on $|x| < 1 / e$ (with $x^\nu$ restored in the intermediate unnumbered display on line 50) and notes on lines 53–54 that $x = 1$ in Equation (4) lies outside the disk of convergence of that power series. We formalize both the Section 2 series interchange on $|x| < 1 / e$ (`lambertW_eq_integral_of_abs_lt`) and the holomorphic continuation of the complex integral `complexLambertWIntegral` across the cut plane $\mathbb{C} \setminus (-\infty, -e^{-1}]$ (`complexLambertWIntegral_mul_exp`), deducing Equation (3) on the entire real branch domain $x \ge -e^{-1}$ (`lambertW_eq_integral`, including the branch point $x = -e^{-1}$ via monotone convergence) and Equation (4) at $x = 1$ (`omegaConstant_eq_integral`, `lambertW_one_eq_integral`).

## Module Map

| Source Location (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2012_02480`) |
|:--- |:--- |:--- |
| Section 1, Eq. (1) | `Papers/arxiv_2012_02480/NuttallBouwkamp.lean` | `nuttallBouwkampKernel`, `strictAntiOn_nuttallBouwkampKernel`, `nuttallBouwkampKernel_lt_exp_one`, `intervalIntegrable_nuttallBouwkampKernel_rpow`, `nuttall_bouwkamp_integral`, `nuttall_bouwkamp_integral_nat` |
| Section 1, Eq. (2) | `Papers/arxiv_2012_02480/LambertWIntegral.lean` | `summable_lambertW_taylor`, `hasSum_lambertW_taylor`, `lambertW_eq_tsum_taylor` |
| Section 1, Eq. (3) & Section 2 | `Papers/arxiv_2012_02480/LambertWIntegral.lean` | `nuttall_bouwkamp_term_eq_taylor_term`, `lambertW_eq_integral_of_abs_lt`, `lambertWCutPlane`, `complexLambertWIntegral`, `analyticOnNhd_complexLambertWIntegral`, `complexLambertWIntegral_mul_exp`, `intervalIntegrable_log_one_add_mul`, `lambertW_eq_integral` |
| Section 1, Eq. (4) | `Papers/arxiv_2012_02480/LambertWIntegral.lean` | `omegaConstant`, `omegaConstant_mul_exp`, `omegaConstant_pos`, `omegaConstant_lt_one`, `intervalIntegrable_log_one_add`, `lambertW_one_eq_integral`, `omegaConstant_eq_integral` |
| Umbrella export | `Papers/arxiv_2012_02480.lean` | Re-exports `NuttallBouwkamp` and `LambertWIntegral` |
