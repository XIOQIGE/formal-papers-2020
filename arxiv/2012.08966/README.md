# Limit Distribution of the Least Squares Estimator with Observations Sampled at Random Times Driven by Standard Brownian Motion (`arXiv:2012.08966v1`)

## Formalization Notes

The notes below record discrepancies in `RandomTimes-ARXIV.tex` (`arXiv:2012.08966v1`, 2020-12-16) identified during formalization, along with the exact amended statements and compiling counterexamples in `Papers/arxiv-2012.08966/`.

1. **Missing $1/N$ factor and $Y_{\tau_{i+1}}$ vs. $\Delta W_{\tau_{i+1}}$ in Equation (8) (line 438)**
   - **Compiled source**: Line 438 (Equation (8)) writes
     $$A_N = \sum_{i=0}^{N_\alpha - 1} \tau_{i+1} Y_{\tau_{i+1}},$$
     whereas line 432 (Equation (7)) defines $\hat{a}_N - a = A_N / D_N$ with $A_N = \frac{1}{N} \sum_{i=0}^{N_\alpha - 1} \tau_{i+1} \Delta W_{\tau_{i+1}}$.
   - **Formal resolution**: `numStat` (`Papers/arxiv-2012.08966/Defs.lean`) uses the consistent definition from Equation (7) (line 432). In `Papers/arxiv-2012.08966/ErrataAndWitnesses.lean`, `erratum_AD_unscaled_obs_identity` proves the exact algebraic identity
     $$\sum_{i=0}^{m-1} \tau_{i+1} Y_{\tau_{i+1}} = a N D_N + N A_N,$$
     showing that for $a \neq 0$ the unscaled observation sum diverges at rate $a(\alpha^3 / 3)N$ rather than equalizing $A_N$.

2. **Missing $\alpha^3$ factor in Proposition 2 (line 488)**
   - **Compiled source**: Proposition 2 (lines 486–489) states $\lim_{N \to \infty} \mathbb{E}[(Q_N - \frac{1}{3})^2] = 0$ without restricting to $\alpha = 1$, even though lines 474 and 480–484 define $Q_N$ for general $\alpha \in (0, 1]$ and line 510 invokes Proposition 2 to conclude that $Q_N \to \alpha^3 / 3$ in $L^2(\Omega)$.
   - **Formal resolution**: For general $\alpha \in (0, 1]$, $Q_N \to \alpha^3 / 3$ in $L^2(\Omega)$ (`integral_sq_bracketStat_sub_tendsto_zero_jittered` in `Jittered.lean` and `integral_sq_bracketStat_sub_tendsto_zero_renewal` in `Renewal.lean`), reducing to $1/3$ when $\alpha = 1$. In `ErrataAndWitnesses.lean`, `erratum_L2_conv_alpha_lt_one` proves that for every $0 < \alpha < 1$,
     $$\lim_{N \to \infty} \mathbb{E}\!\left[\left(Q_N - \frac{1}{3}\right)^2\right] = \frac{(1 - \alpha^3)^2}{9} > 0.$$

3. **Non-Gaussian intermediate equality preceding Equation (13) (line 537)**
   - **Compiled source**: The unnumbered display on line 537 (preceding Equation (13)) writes $\mathbb{E}[h(N A_N)] = \mathbb{E}[h(\sqrt{\mathbb{E}[(N A_N)^2]}\, Z)]$ with $Z \sim \mathcal{N}(0, 1)$ for general test functions $h$ in the jittered sampling case ($\alpha = 1$). Because $Q_N$ is random with $\mathrm{Var}(Q_N) > 0$ for $N \ge 2$, conditioning on $\nu$ gives $\mathbb{E}[h(N A_N)] = \mathbb{E}[h(\sqrt{Q_N}\, Z)]$ (a Gaussian scale mixture, not a pure Gaussian with deterministic variance $\mathbb{E}[Q_N]$).
   - **Formal resolution**: `ErrataAndWitnesses.lean` (`erratum_non_gaussian_fourth_moment`) proves that for $N = 2$ and any jittered sampling model, $\mathbb{E}[(2 A_2)^4] = 3 \mathbb{E}[Q_2^2] > 3 (\mathbb{E}[Q_2])^2 = \mathbb{E}[(\sqrt{\mathbb{E}[(2 A_2)^2]}\, Z)^4]$. `Jittered.lean` (`map_mul_numStat_eq_gaussianScaleMixture_jittered`, `exists_const_abs_integral_sub_gaussian_le_jittered`) and `Renewal.lean` (`map_mul_numStat_eq_gaussianScaleMixture_renewal`, `exists_const_abs_integral_sub_gaussian_le_renewal`) establish the exact Gaussian scale mixture representation and prove the 1-Wasserstein bound $|\mathbb{E}[h(N A_N)] - \mathbb{E}[h(\sigma_0 Z)]| \le C / N$ (JS) and $\le C / \sqrt{N}$ (RS) for 1-Lipschitz $h$.

4. **Denominator power in Equation (18) (line 815)**
   - **Compiled source**: Line 815 (Equation (18)) writes
     $$E_N^{(9)} = \frac{1}{N^3} \sum_{j=0}^{N-2} c_1 \frac{1}{N^2} = c_1 \frac{1}{(N-1)^4},$$
     whereas summing $N - 1$ identical terms $c_1 / N^5$ yields $c_1 (N - 1) / N^5$.
   - **Formal resolution**: `JitteredBracket.lean` proves the exact identity $E_N^{(9)} = c_1 (N - 1) / N^5$ as part of the exact second-moment formula for $N A_N$, which still satisfies $E_N^{(9)} = O(N^{-4}) = o(N^{-2})$ as needed for Lemma 1.

5. **Overall factor of $2$ in the diagonal bracket second moment in Equation (36) (line 1018)**
   - **Compiled source**: Line 1018 (Equation (36)) writes
     $$Q_N^{(I)} - Q_N^{(II)} + Q_N^{(III)} = \frac{1}{N^6} \sum_{j=0}^{N_\alpha - 1} [j^4 + 18 j^3 + 119 j^2 + 342 j + 360],$$
     omitting an overall factor of $2$ (for instance, at $m = N = 1$, $Q_1^{(I)} - Q_1^{(II)} + Q_1^{(III)} = \mathbb{E}[\tau_1^6] = 6! = 720$, whereas the expression on line 1018 evaluates to $360$).
   - **Formal resolution**: `RenewalMoments.lean` (`integral_bracketStat_diag_eq_renewal` and `integral_sq_bracketStat_eq_renewal`) proves the exact identity with the factor of $2$:
     $$Q_N^{(I)} - Q_N^{(II)} + Q_N^{(III)} = \frac{2}{N^6} \sum_{j=0}^{m-1} (j^4 + 18 j^3 + 119 j^2 + 342 j + 360),$$
     which remains $O(1/N)$ and preserves Proposition 2.

## Source & Attribution

- **Title**: *Limit distribution of the least square estimator with observations sampled at random times driven by standard Brownian motion*
- **Author(s)**: Tania Roa, Soledad Torres, Ciprian Tudor
- **Copyright**: Copyright © 2020 Tania Roa, Soledad Torres, Ciprian Tudor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.08966v1 (`arXiv:2012.08966v1`, 2020-12-16); arXiv `math.ST` (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the mathematical definitions, lemmas, propositions, theorems, and appendix moment/density calculations** in `RandomTimes-ARXIV.tex` (Sections 1–4 and the Appendix), across both random sampling schemes:

- **Jittered sampling (JS)**: observation times $\tau_{i,N} = \frac{i}{N} + \nu_{i,N}$ with independent symmetric perturbations $\nu_{i,N}$ supported on $[-\frac{1}{2N}, \frac{1}{2N}]$ and $\mathbb{E}[\nu_{i,N}^2] = c_1 / N^2$.
- **Renewal sampling (RS)**: observation times $\tau_{j,N} = \sum_{i=1}^j t_{i,N}$ where $(t_{i,N})_{i \ge 1}$ are i.i.d. $\mathrm{Exp}(N)$ inter-arrival times.

All theorems and lemmas in `Papers.arxiv_2012_08966` are proved unconditionally from the paper's stated hypotheses **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized pillars.

Section 5 (`\section{Simulation study}`) of `RandomTimes-ARXIV.tex` consists solely of numerical Monte Carlo experiments ($N = 5000$, $10\,000$ replications) and contains no mathematical theorems.

## Module Map

All declarations live in `namespace Papers.arxiv_2012_08966` and are re-exported by `Papers/arxiv-2012.08966.lean`:

- **`Papers/arxiv-2012.08966/Defs.lean`**: Core drift-estimation definitions (`regObs`, `lse`, `numStat`, `denomStat`, `bracketStat`, `obsCount`, `stepIntegrand`), exact algebraic decomposition `lse_sub_eq_div`, sampling predicates (`IsJitteredNoise`, `IsRenewalIncrements`), and observation-time processes (`jitteredTime`, `renewalTime`).
- **`Papers/arxiv-2012.08966/StoppedBrownian.lean`**: Conditional Brownian increment calculus on a random increasing grid $\tau_0 \le \tau_1 \le \cdots \le \tau_m$ independent of standard Brownian motion $W$: second-moment identity $\mathbb{E}[(\sum c_{i+1} \Delta W_{\tau_{i+1}})^2] = \mathbb{E}[\sum c_{i+1}^2 \Delta \tau_{i+1}]$, general $2k$-th moment identity $\mathbb{E}[(\sum c_{i+1} \Delta W_{\tau_{i+1}})^{2k}] = (2k-1)!!\,\mathbb{E}[(\sum c_{i+1}^2 \Delta \tau_{i+1})^k]$, characteristic function $\mathbb{E}[e^{i\xi S_m}] = \mathbb{E}[e^{-\xi^2 Q_m / 2}]$, and Central Limit Theorem (`tendstoInDistribution_stoppedIncSum_of_tendsto_L2`) when $Q_m \to v_0$ in $L^2$.
- **`Papers/arxiv-2012.08966/JitteredBracket.lean`**: Exact first and second moment expansions and $O(1/N^2)$ $L^2$ convergence rate for the conditional quadratic variation bracket $Q_N$ under jittered sampling.
- **`Papers/arxiv-2012.08966/Jittered.lean`**: Jittered sampling exit probabilities (Section 2.2), almost-sure denominator limit $D_N \to \alpha^3 / 3$ (Proposition 1), bracket $L^2$ convergence (Proposition 2), numerator $L^2$ convergence (Lemma 1), $L^4$ concentration and strong consistency $\hat{a}_N \to a$ a.s. (Section 4), asymptotic normality $N A_N \Rightarrow \mathcal{N}(0, \alpha^3 / 3)$ (Proposition 3) and $N(\hat{a}_N - a) \Rightarrow \mathcal{N}(0, 3/\alpha^3)$ (Theorem 1), $L^2([0, 1] \times \Omega)$ step-integrand convergence (Remark), and a 1-Wasserstein bound $O(1/N)$ via Gaussian scale mixtures.
- **`Papers/arxiv-2012.08966/ErrataAndWitnesses.lean`**: Non-degenerate joint probability space inhabitation (`exists_joint_jittered_renewal_brownian_model`) carrying standard Brownian motion $W$, uniform jittered perturbations $\nu$, and exponential renewal inter-arrivals $t$ mutually independent, together with compiling counterexamples for the compiled statement discrepancies documented in `## Formalization Notes`.
- **`Papers/arxiv-2012.08966/RenewalDensities.lean`**: Exact 2-, 3-, and 4-point joint densities of renewal arrival times $\tau_{j,N}$ and inter-arrival increments (Table 5 of Section 6.2).
- **`Papers/arxiv-2012.08966/RenewalMoments.lean`**: Stopped-grid bridge (`renewalCoeff`, `renewalGrid`), exact Gamma/Exponential block moments (Equations (20), (21), (36), (42)), and the $O(1/N)$ $L^2$ bracket convergence rate (`integral_sq_bracketStat_sub_le_renewal`).
- **`Papers/arxiv-2012.08966/RenewalDenomConcentration.lean`**: Fourth-moment concentration bound $\mathbb{E}[(D_N - \mathbb{E}[D_N])^4] \le C / N^2$ for the renewal sampling denominator $D_N$.
- **`Papers/arxiv-2012.08966/Renewal.lean`**: Renewal sampling exit probabilities via Berry–Esseen and Chebyshev (Section 2.2), almost-sure denominator convergence $D_N \to \alpha^3 / 3$ (Proposition 1), $L^2$ bracket and numerator convergence (Proposition 2 and Lemma 1), $L^4$ concentration and strong consistency $\hat{a}_N \to a$ a.s. (Section 4), asymptotic normality $N A_N \Rightarrow \mathcal{N}(0, \alpha^3 / 3)$ (Proposition 3) and $N(\hat{a}_N - a) \Rightarrow \mathcal{N}(0, 3/\alpha^3)$ (Theorem 1), $L^2([0, 1] \times \Omega)$ step-integrand convergence, and a $O(1/\sqrt{N})$ 1-Wasserstein bound to $\mathcal{N}(0, 1/3)$.
