# A Randomised Trapezoidal Quadrature (`arXiv:2011.15086v3`)

Formalization in Lean 4 of Yue Wu, *A randomised trapezoidal quadrature* (`arXiv:2011.15086v3`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor typographical and notational discrepancies identified in Yue Wu, *A randomised trapezoidal quadrature* (`arXiv:2011.15086v3`, `main_v3.tex`) during formalization in Lean 4, together with how each statement is formulated accurately in the Lean modules.

### 1. Boundary Case $\sigma = 1$ in the Fractional Sobolev Norm (Section 1, p. 2)

- **Source text**: The displayed Sobolev–Slobodeckij norm $\|g\|_{W^{\sigma,p}(0,T)}$ in Eq. (3) is stated for $\sigma \in (1, 2)$, whereas Theorems 3.1 and 3.2 state $\sigma \ge 1$ (covering the integer-order space $W^{1,p}(0,T)$). At $\sigma = 1$, the Slobodeckij exponent $1 + (\sigma - 1)p = 1$ would make the double integral $\iint |g'(t) - g'(s)|^p / |t - s|\,dt\,ds$ diverge for generic $g' \in L^p(0,T)$.
- **Formalization**: `HasFracSobolevReg` and `fracSobolevNorm` in `Papers/arxiv_2011_15086/Defs.lean` include the Slobodeckij double integral strictly when $1 < \sigma$ (`if 1 < σ then ... else 0`), reducing to the standard $W^{1,p}(0,T)$ norm at $\sigma = 1$.

### 2. Sign and Factor Typographical Slips in Intermediate Identities (Sections 3.1–3.2)

- **Source text**:
  1. In Eq. (7) (Section 3.1), a factor of $\frac{1}{2}$ appears in front of $\int_{t_i}^{t_{i+1}} \int_{t_{i+1/2}}^t \dot{g}(r)\,dr\,dt$, whereas $\int_{t_i}^{t_{i+1}} (g(t) - g(t_{i+1/2}))\,dt = \int_{t_i}^{t_{i+1}} \int_{t_{i+1/2}}^t \dot{g}(r)\,dr\,dt$ has coefficient $1$.
  2. In Eq. (8) (Section 3.1), $E_2^{i,i+1}$ is defined with a leading $+$ sign although $I[g] - Q_h[g] = \sum_{i=0}^{N-1} (E_1^{i,i+1} + E_2^{i,i+1})$ requires the opposite sign.
  3. In Eq. (9) (Section 3.1), an outer summation $\sum_{i=0}^{N-1}$ is repeated inside the single-subinterval identity for $E_1^{i,i+1}$.
  4. In Section 3.1 (in the $\sigma > 1$ estimate following Eq. (10)), the final norm is written $\|g\|_{W^{1,p}}$ rather than $\|g\|_{W^{\sigma,p}}$.
  5. In Eq. (21) (Section 3.2), the integrand difference is written $\dot{g}(s) - \dot{g}(r)$ rather than $\dot{g}(r) - \dot{g}(s)$.
- **Formalization**: Each subinterval identity (`ctqSubintervalE1_eq_iterated_sub`, `ctqSubintervalE2_eq_iterated_sub`, `rtqMidpointError1_eq_double_integral`, `rtqMidpointError2_eq_double_integral`) is stated and proved with the exact signs, prefactors, and $\|g\|_{W^{\sigma,p}(0,T)}$ norm.

### 3. Exponent Parameter, Quantifier Repetition, and Integrability Condition in Theorem 3.3 (Section 3.2, Eq. (22))

- **Source text**:
  1. In Eq. (22), the convergence rate exponent is printed as $\frac{1}{2} + \gamma - \epsilon$, where $\gamma$ is a typographical carryover from Kruse–Wu (2017) for the Sobolev regularity order $\sigma$.
  2. In the statement of Theorem 3.3, the clause *"such that for all $\omega \in A$ and $m \ge m_0(\omega)$"* appears both before and after *"for every $\epsilon \in (0, \frac{1}{2})$"*.
  3. In the proof of Theorem 3.3, applying Markov's inequality at a fixed integrability exponent $p \in [2, \infty)$ gives $P(\max_{n \le N_{h_m}} \|E_m^n\| > h_m^{1/2 + \sigma - \epsilon}) \lesssim h_m^{p \epsilon}$, which is not summable for an arbitrary summable step-size sequence $(h_m) \subset (0, 1)$ unless $p \epsilon \ge 1$ (`erratum3_markov_exponent_not_summable` in `Papers/arxiv_2011_15086/ErrataCounterexamples.lean`). However, because the bounded uniform perturbations have sub-Gaussian tails, the theorem statement itself holds as stated for every $\epsilon \in (0, 1/2)$ at any fixed $p \ge 2$.
- **Formalization**: `randomisedTrapezoidal_almost_sure_convergence` and `randomisedTrapezoidal_almost_sure_convergence_Ioo` in `Papers/arxiv_2011_15086/AlmostSureConvergence.lean` establish the rate $h_m^{1/2 + \sigma - \epsilon}$ with measurable $m_0^\epsilon : \Omega \to \mathbb{N}$ and $A_\epsilon \in \mathcal{F}$ ($P(A_\epsilon) = 1$) for every $\epsilon \in (0, 1/2)$ at any fixed $p \ge 2$ via sub-Gaussian concentration.

### 4. Sobolev Regularity Range for $g_\gamma(t) = t^\gamma$ in Example 1 (Section 3.3)

- **Source text**: Section 3.3, Example 1 writes "$g_\gamma \in W^{\sigma,2}(0,T)$, for all $\epsilon \in (1, \frac{1}{2}+\gamma)$", using $\epsilon$ in place of $\sigma$ and omitting the standing upper bound $\sigma < 2$ from Eq. (3).
- **Formalization**: `example1_hasFracSobolevReg` in `Papers/arxiv_2011_15086/Examples.lean` proves $g_\gamma \in W^{\sigma, 2}(0, 1)$ under the exact condition $\sigma \in [1, \min(2, \gamma + 1/2))$ for every $\gamma > 1$.

### 5. Brownian Bridge Endpoint Weights and Standing $p \ge 2$ Convention in Example 2 (Section 3.3)

- **Source text**:
  1. In Section 3.3, Example 2, the Brownian bridge conditional mean at $(j + \tau_j) h_{\mathrm{ref}}$ is written $\bar{\tau}_j B((j+1) h_{\mathrm{ref}}) + \tau_j B(j h_{\mathrm{ref}})$, swapping the endpoint weights $\bar{\tau}_j = 1 - \tau_j$ and $\tau_j$. The linear interpolant between $B(j h_{\mathrm{ref}})$ and $B((j+1) h_{\mathrm{ref}})$ at $(j + \tau_j) h_{\mathrm{ref}}$ is $(1 - \tau_j) B(j h_{\mathrm{ref}}) + \tau_j B((j+1) h_{\mathrm{ref}})$.
  2. Example 2 also writes $g_B \in W^{3/2 - \epsilon, p}$ for $p > 1$, whereas the standing assumption in Section 1 (Eq. (3)) and Theorems 3.2–3.3 is $p \in [2, \infty)$.
- **Formalization**: `isPreBrownianReal_brownianBridge_decomp` in `Papers/arxiv_2011_15086/Examples.lean` uses the corrected linear interpolant $(1 - u) B(j h_{\mathrm{ref}}) + u B((j+1) h_{\mathrm{ref}})$, and `isBrownianReal_ae_integratedBrownian_hasFracSobolevReg` establishes almost sure regularity $g_B \in W^{\sigma, p}(0, T)$ for $\sigma \in [1, 3/2)$ under the standing convention $p \in [2, \infty)$.

## Source & Attribution

- **Title**: *A randomised trapezoidal quadrature*
- **Author(s)**: Yue Wu
- **Copyright**: Copyright © 2020 Yue Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.15086v3 (`arXiv:2011.15086v3`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical and probabilistic definitions, intermediate estimates, and main theorems of `arXiv:2011.15086v3` (`main_v3.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Discrete-time Hilbert-space Burkholder–Davis–Gundy inequality** (Section 2, Theorem 2.1): formalized in `PaperLib.Probability.Martingale.BurkholderLower.TwoSided` (`MeasureTheory.Martingale.two_sided_bdg_norm` and `MeasureTheory.two_sided_bdg_indep_partialSum`) for arbitrary real Hilbert spaces and all exponents $p \in (1, \infty)$.
- **Classical trapezoidal quadrature error bound** (Section 3.1, Theorem 3.1, Eq. (5)): establishes $\|I[g] - Q_h[g]\| \le 3 T^{1 - 1/p} h^\sigma \|g\|_{W^{\sigma,p}(0, T; \mathbb{R}^d)}$ for $g \in W^{\sigma, p}(0, T; \mathbb{R}^d)$ with $\sigma \in [1, 2)$ and $p \in [2, \infty)$.
- **Randomised trapezoidal quadrature unbiasedness and $L^p$ error bound** (Section 3.2, Theorem 3.2, Eq. (13)): proves $RQ_h^{\tau, n}[g] \in L^p(\Omega; \mathbb{R}^d)$, unbiasedness $\mathbb{E}[RQ_h^{\tau, n}[g]] = I^n[g]$, the discrete martingale structure of the stopped error process, and the maximal and terminal $L^p$ bounds $\|I[g] - RQ_h^{\tau, N}[g]\|_{L^p(\Omega; \mathbb{R}^d)} \le C_p T^{(p-2)/(2p)} h^{1/2 + \sigma} \|g\|_{W^{\sigma, p}(0, T; \mathbb{R}^d)}$, improving the convergence order by $1/2$.
- **Almost sure pathwise convergence** (Section 3.2, Theorem 3.3, Eq. (22)): proves that for any summable step-size sequence $(h_m)_{m \in \mathbb{N}} \subset (0, 1)$, the maximal pathwise error over $n \le \lfloor T / h_m \rfloor$ is bounded by $h_m^{1/2 + \sigma - \epsilon}$ for all sufficiently large $m \ge m_0^\epsilon(\omega)$ almost surely.
- **Analytical identities and Sobolev witnesses for numerical examples** (Section 3.3, Examples 1 and 2, Eqs. (23)–(25)): proves the exact integral and fractional Sobolev regularity $g_\gamma \in W^{\sigma, 2}(0, 1)$ for $g_\gamma(t) = t^\gamma$ (with explicit witnesses at $\gamma \in \{5/4, 3/2, 7/4\}$), almost sure integrated Brownian regularity $g_B \in W^{\sigma, p}(0, T)$ for $\sigma \in [1, 3/2)$ and $p \ge 2$, the telescoping and Euler expansions for CTQ/RTQ on $g_B(t) = \int_0^t B(s)\,ds$, Brownian bridge interpolation, and the coarse-grid $\mathcal{U}(0, 1)$ resampling law invariance when $h = 2 h_{\mathrm{ref}}$.

Empirical Monte Carlo convergence rates, floating-point wall-clock timings, and figure plots in Section 3.3 are numerical illustrations rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2011_15086.lean`: top-level import umbrella exporting all paper modules.
- `Papers/arxiv_2011_15086/Defs.lean`: uniform partition definitions (`gridStep`, `gridNode`, `gridMidpoint`), integrals and quadrature rules (`exactIntegral`, `partialIntegral`, `stepPartialIntegral`, `classicalTrapezoidal`, `randomisedTrapezoidal`, `stepRandomisedTrapezoidal`), i.i.d. uniform predicate (`IsIIDUniformUnit`), fractional Sobolev regularity and norm (`HasFracSobolevReg`, `fracSobolevNorm`), and Hölder inequalities.
- `Papers/arxiv_2011_15086/ClassicalTrapezoidal.lean`: midpoint decomposition and $O(h^\sigma)$ error bound for classical trapezoidal quadrature.
- `Papers/arxiv_2011_15086/RandomisedTrapezoidalMartingale.lean`: pushforward expectation identities, $L^p$ integrability, unbiasedness, discrete-time error martingale, BDG maximal bound, and $\sigma = 1$ quadratic-sum estimate.
- `Papers/arxiv_2011_15086/RandomisedTrapezoidal.lean`: symmetric midpoint decomposition for $\sigma \in (1, 2)$ and $O(h^{1/2 + \sigma})$ maximal and terminal $L^p$ error bounds.
- `Papers/arxiv_2011_15086/AlmostSureConvergence.lean`: Borel–Cantelli almost sure pathwise convergence for summable step-size sequences.
- `Papers/arxiv_2011_15086/Examples.lean`: analytical formulas, Sobolev regularity proofs, Brownian bridge decomposition, and coarse-grid uniform resampling for Examples 1 and 2.
- `Papers/arxiv_2011_15086/ErrataCounterexamples.lean`: machine-checked counterexamples on genuine carriers backing `## Formalization Notes`.

## Main Theorems

| Paper reference (`main_v3.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2, Theorem 2.1 | `MeasureTheory.Martingale.two_sided_bdg_norm`, `MeasureTheory.two_sided_bdg_indep_partialSum` |
| Section 3.1, Theorem 3.1 (Eq. (5)) | `Papers.arxiv_2011_15086.classicalTrapezoidal_error_bound`, `classicalTrapezoidal_error_bound_exists_const` |
| Section 3.2, Theorem 3.2 (Eq. (13)) | `Papers.arxiv_2011_15086.randomisedTrapezoidal_memLp`, `randomisedTrapezoidal_unbiased`, `randomisedTrapezoidal_max_lp_bound`, `randomisedTrapezoidal_lp_bound`, `exists_randomisedTrapezoidal_lp_bound` |
| Section 3.2, Theorem 3.3 (Eq. (22)) | `Papers.arxiv_2011_15086.randomisedTrapezoidal_almost_sure_convergence`, `randomisedTrapezoidal_almost_sure_convergence_Ioo` |
| Section 3.3, Example 1 (Eq. (23)) | `Papers.arxiv_2011_15086.example1_exactIntegral`, `example1_hasFracSobolevReg` |
| Section 3.3, Example 2 (Eqs. (24)–(25)) | `Papers.arxiv_2011_15086.holderOnWith_hasFracSobolevReg`, `isBrownianReal_ae_integratedBrownian_hasFracSobolevReg`, `example2_ctq_telescoping`, `example2_ctq_euler_formula`, `example2_rtq_decomposition`, `example2_rtq_trapezoidal_approx`, `isPreBrownianReal_brownianBridge_decomp`, `example2_coarse_uniform_resampling` |
