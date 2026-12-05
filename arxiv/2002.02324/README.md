# Formalization of *Poisson summation formulas involving the sum-of-squares function* (`arxiv-2002.02324`)

Complete Lean 4 formalization of Nir Lev and Gilad Reti, *Poisson summation formulas involving the sum-of-squares function* (`arXiv:2002.02324v2`, `main.tex`), organized under `Papers.arxiv_2002_02324`.

## Source & Attribution

- **Title**: *Poisson summation formulas involving the sum-of-squares function*
- **Author(s)**: Nir Lev, Gilad Reti
- **Source**: [https://arxiv.org/abs/2002.02324](https://arxiv.org/abs/2002.02324) (latest arXiv record: [`arXiv:2002.02324v2`](https://arxiv.org/abs/2002.02324v2), 2021-10-22; source manuscript dated December 12, 2020)
- **Copyright**: Copyright © 2020–2021 Nir Lev, Gilad Reti (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2002_02324/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Module Overview

| Module | Scope & Main Results |
|:--- |:--- |
| `Papers/arxiv_2002_02324/Defs.lean` | Normalization constants `Papers.arxiv_2002_02324.alphaCoeff` ($\alpha_k$) and `Papers.arxiv_2002_02324.betaCoeff` ($\beta_{j,k}$, Eq. (2.4)), Bessel polynomials `Papers.arxiv_2002_02324.besselTheta` ($\theta_n$) and explicit coefficient formula (Remark 4.6), sum-of-$k$-squares representation count `Papers.arxiv_2002_02324.sumOfSquaresCount` ($r_k(n)$, Eq. (1.3)), polynomial shell-sum bounds, radial shell partition identities over $\mathbb{Z}^k$, and Schwartz rapid-decay summability along $\pm\sqrt{n+1}$. |
| `Papers/arxiv_2002_02324/HadamardRadial.lean` | Tempered and classical distribution parity (`Papers.arxiv_2002_02324.IsEvenTempered`, `Papers.arxiv_2002_02324.IsOddTempered`), Schwartz Hadamard division continuous linear map `Papers.arxiv_2002_02324.hadamardCLM` (Lemma 3.1, Eq. (3.1)), radial Schwartz lifting continuous linear map `Papers.arxiv_2002_02324.radialSchwartzCLM` (Lemma 3.2, Eq. (3.2)), odd-part radialization `Papers.arxiv_2002_02324.oddPartRadialCLM`, and Fourier derivative relation Eq. (5.4). |
| `Papers/arxiv_2002_02324/RadialFourier.lean` | Unit-sphere surface measure `Papers.arxiv_2002_02324.sphereSurfaceMeasure` and Fourier transform `Papers.arxiv_2002_02324.sphereSurfaceFourier`, Bessel representation, two-step radial recurrence (Lemma 4.2, Eq. (4.2) for all $k \ge 5$), odd-dimensional sphere surface Fourier transform (Theorem 4.4, Eq. (4.9)) and Bessel-polynomial identity (Remark 4.6, Eq. (4.12)), and odd-dimensional radial Schwartz Fourier transform (Theorem 4.1, Eq. (4.1), Remark 4.3, Eq. (4.8), plus Meyer's $k = 3$ formula). |
| `Papers/arxiv_2002_02324/LocallyFiniteAtomic.lean` | Locally finite sets `Papers.arxiv_2002_02324.IsLocallyFiniteSet`, shifted Dirac derivatives `Papers.arxiv_2002_02324.temperedDeltaDeriv` and `Papers.arxiv_2002_02324.complexDeltaDeriv`, origin derivative separator test functions, locally finite atomic distributions `Papers.arxiv_2002_02324.atomicDistribution`, radial classical distributions `Papers.arxiv_2002_02324.radialSigmaDist` and `Papers.arxiv_2002_02324.radialDualDist` with `dsupport` bounds, and modulated-shifted integer lattice Dirac combs `Papers.arxiv_2002_02324.modulatedShiftedComb` with multidimensional Poisson duality. |
| `Papers/arxiv_2002_02324/GeneralPoisson.lean` | Radial projection continuous linear map `Papers.arxiv_2002_02324.radialSigmaTemperedCLM`, general odd-dimensional radial Poisson summation with and without origin mass (Theorem 5.1, Theorem 2.3), modulated-shifted lattice corollary (Corollary 2.4), joint distributional continuity in $(\eta, \xi)$, and off-lattice non-vacuity witnesses (`Papers.arxiv_2002_02324.halfShiftVec`, `Papers.arxiv_2002_02324.quarterInvDimVec`). |
| `Papers/arxiv_2002_02324/SumOfSquaresPoisson.lean` | Classical 1D Poisson summation (Eq. (1.1)), concrete sum-of-$k$-squares distribution `Papers.arxiv_2002_02324.sumOfSquaresSigmaDist` ($\sigma_k$, Eq. (2.1)) and dual distribution `Papers.arxiv_2002_02324.sumOfSquaresDualDist` (Eq. (2.5), Eq. (5.10)), odd-dimensional Fourier identity `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist` (Theorem 5.2), five-squares and Guinand three-squares specializations (Theorem 2.1, Eqs. (2.2)–(2.3), Eqs. (1.2) and (1.4)), non-self-duality for odd $k > 3$, general odd-$k$ Schwartz summation formula `Papers.arxiv_2002_02324.deriv_zero_add_tsum_sumOfSquaresCount_odd` (Theorem 2.2), punctured off-lattice limits as $(\eta, \xi) \to (0, 0)$ (Section 2.6), and `Papers.arxiv_2002_02324.oddGaussianSchwartz` joint non-vacuity witnesses. |

## Formalization Notes

None.
