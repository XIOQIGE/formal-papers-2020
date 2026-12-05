# Uniform estimates for almost primes over finite fields (`arXiv:2008.05778`)

Complete Lean 4 formalization of *Uniform estimates for almost primes over finite fields* by Dor Elboim and Ofir Gorodetsky, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Uniform estimates for almost primes over finite fields*
- **Author(s)**: Dor Elboim, Ofir Gorodetsky
- **Copyright**: Copyright © 2022 Dor Elboim, Ofir Gorodetsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.05778 (`arXiv:2008.05778`); DOI: https://doi.org/10.1090/proc/15870; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, lemmas, propositions, theorems, and corollaries of Elboim and Gorodetsky (`arXiv:2008.05778`) are formalized inside `namespace Papers.arxiv_2008_05778`, using canonical `Mathlib` and `TauCeti` carriers (`TauCeti.orbitCount`, `ProbabilityTheory.uniformOn`, `Nat.stirlingFirst`, `Polynomial.ascPochhammer`, `Polynomial.monicIrreduciblesOfDegree`, `UniqueFactorizationMonoid.normalizedFactors`, `ProbabilityTheory.poissonMeasure`, `MeasureTheory.tvDist`, `Complex.Gamma`, `TauCeti.logGamma`, `Stirling.stirlingSeq`, `circleIntegral`, and `TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_starConvex`).

| Paper Result | Lean Declaration | Module |
|---|---|---|
| Corollary 1.1 (`cor:pointwise`) | `corollary_pointwise` | `MainTheorem.lean` |
| Corollary 1.2 (`cor:tv`) | `corollary_tv`, `corollary_tv_measure` | `Corollaries.lean` |
| Theorem 1.3 (`thm:pointwise`) | `theorem_pointwise` | `MainTheorem.lean` |
| Section 2.1 (`eq:ppt`) | `nat_mul_monicIrreducibleCount_le`, `nat_mul_monicIrreducibleCount_sub_pow_bound` | `Combinatorics.lean` |
| Lemma 2.1 (`lem:hq convergence`) | `tendstoUniformlyOn_HFunc_of_isCompact`, `analyticOnNhd_HFunc` | `GeneratingFunctions.lean` |
| Lemma 2.2 (generating functions) | `permGenFun_eq_one_sub_cpow`, `polyGenFun_eq_one_sub_cpow_mul_HFunc` | `GeneratingFunctions.lean` |
| Lemma 2.3 (`lem:deriv2`) | `lemma_deriv2` | `GeneratingFunctions.lean` |
| Lemma 2.4 (`lem:h size`) | `lemma_h_size_ge_one`, `lemma_h_size_unit_interval` | `GeneratingFunctions.lean` |
| Lemma 2.5 (`lem:poiss`) | `lemma_poiss_tail` | `Combinatorics.lean` |
| Lemma 2.6 (`lem:gamma`) | `differentiable_invZGamma`, `lemma_gamma` | `GammaAndIntegrals.lean` |
| Lemma 2.7 (`lem:binom and gamma`) | `lemma_binom_and_gamma` | `GammaAndIntegrals.lean` |
| Lemma 2.8 (`lem:3integrals`) | `lemma_3integrals_one`, `lemma_3integrals_gamma`, `lemma_3integrals_vanish` | `GammaAndIntegrals.lean` |
| Proposition 2.9 (`prop:I integral`) | `prop_I_integral` | `KeyholeContour.lean` |
| Hwang's asymptotic formula (eq. (1.5)) | `hwang_probPermCycleCount`, `probPermCycleCount_equiv_poissonProb` | `MainTheorem.lean` |

## Module Structure

- `Papers/arxiv_2008_05778/Defs.lean` — Core objects ($\mathcal{M}_{n,q}$, $\Omega(f)$, $\pi_q(d)$, $\mu_{K,n}$, $\mu_{\Omega,n}$, $d_{\mathrm{TV}}$, $F$, $F_q$, $H_q$, $h_q$, $G$, $\binom{n+z-1}{n}$, and keyhole contour $\gamma$).
- `Papers/arxiv_2008_05778/Combinatorics.lean` — Prime polynomial counts, Stirling–cycle-count bijection, permutation and polynomial moments/variances (including Turán's bound for $\Omega(f_n)$), and Poisson tail and local Stirling bounds.
- `Papers/arxiv_2008_05778/GeneratingFunctions.lean` — Uniform convergence and analyticity of $H_q$, generating function identities on $A$, partial derivative bounds on $H_q$, lower bounds on $h_q$, and fixed-$n$ $O_n(1/q)$ comparison.
- `Papers/arxiv_2008_05778/GammaAndIntegrals.lean` — Growth bounds for $1/\Gamma(z+1)$, uniform Stirling approximation for $\binom{n+z-1}{n}$, saddle-point circle integrals, and Hwang's asymptotic formula.
- `Papers/arxiv_2008_05778/KeyholeContour.lean` — Keyhole contour geometry, Cauchy integral formula on the slit ball, and Proposition 2.9.
- `Papers/arxiv_2008_05778/MainTheorem.lean` — Proofs of Theorem 1.3 and Corollary 1.1.
- `Papers/arxiv_2008_05778/Corollaries.lean` — Proof of Corollary 1.2 (both sum form and `MeasureTheory.tvDist` form) and joint non-vacuity check on `ZMod 2`.
