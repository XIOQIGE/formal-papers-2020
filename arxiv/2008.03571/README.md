# Differential Diffusion Model with Two Equilibrium States (`arXiv:2008.03571`)

Lean 4 formalization of D. Koroliouk and V. S. Koroliuk, *"Differential diffusion model with two equilibrium states"* (`arXiv:2008.03571`, *Kibernetika i sistemnyi analiz*, 2017, no. 6, 107–117). All declarations are isolated in `namespace Papers.arxiv_2008_03571` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source (`Paper_21_EN_1.tex`, lines 69–763) of D. Koroliouk and V. S. Koroliuk, *"Differential diffusion model with two equilibrium states"* (`arXiv:2008.03571`). Every discrepancy is shown not to hold as stated by an explicit Lean 4 counterexample on canonical mathematical carriers in `Papers/arxiv_2008_03571/ErrataCounterexamples.lean` (as well as companion lemmas in the corresponding section modules) and repaired in the main theorem statements.

### 1. Binary Regression Function of Increments: Sign and Scale Factor (Eq. (0.14) vs. Eq. (2.4))

- **Source location**: Introduction, Eq. (0.14) (`Paper_21_EN_1.tex:164`), vs. Section 2, Eq. (2.4) (`Paper_21_EN_1.tex:259-260`).
- **Note**: Eq. (0.14) defines the binary regression function of increments by
  $$V_0(c) := -[V^+(p_+) - V^-(p_-)], \qquad p_\pm = \frac{1}{2}[1 \pm c],$$
  where $V^\pm(p_\pm) = \mp V p_\pm(1 - p_\pm)(p_\pm - \pi_\pm)(p_\pm - \pi_\mp)$ with $\pi_+ + \pi_- = 1$ and $\pi = \pi_+ - \pi_-$. Substituting $p_\pm = \frac{1}{2}(1 \pm c)$ gives
  $$V_0(c) = \frac{V}{8}(1 - c^2)(c + \pi)(c - \pi),$$
  whereas Eq. (2.4) prints $V_0(c) = -(V/4)(1 - c^2)(c + \pi)(c - \pi)$, differing by both a minus sign and a factor of $2$. With the minus sign of Eq. (2.4), the difference evolution equation $\Delta C(k + 1) = -V_0(C(k))$ reverses the stability of $\pi$ and $-\pi$.
- **Lean counterexamples**:
  - `erratum1_binaryDrift_ne_paperRawBinaryDrift` (`ErrataCounterexamples.lean`): at $\pi_+ = 3/4$, $\pi_- = 1/4$, $V = 4$, $c = 0$, Eq. (0.14) gives `binaryDrift = -1/8` whereas Eq. (2.4) gives `paperRawBinaryDrift = 1/4`.
  - `erratum1_paperRawBinaryDrift_neg_on_lower_zone` (`ErrataCounterexamples.lean`) and `paperRawBinaryEvol_strictAnti_of_mem_Ioo` (`DifferenceEvolution.lean`): for all $0 < \pi_- < \pi_+ < 1$ ($\pi_+ + \pi_- = 1$) and $V > 0$, `paperRawBinaryDrift` has the opposite sign of `binaryDrift` on $(-1, -\pi)$ and $(-\pi, \pi)$.
- **Amended formalization**: `binaryDrift` is defined from Eq. (0.14) and proved equal to `(V / 8) * (1 - c ^ 2) * (c + π) * (c - π)` in `binaryDrift_eq` (`StimulationRestraint.lean`).

### 2. Frequency Difference Evolution: Endpoint `P₊(0) = 1`, `P₋` Basin, and Step-Size Bound `V ≤ 4` (Theorem 2.1, Eqs. (2.7)–(2.9))

- **Source location**: Section 2, Theorem 2.1, Eqs. (2.7)–(2.9) (`Paper_21_EN_1.tex:288-301`).
- **Note**:
  1. Eq. (2.7) states $\lim_{k\to\infty} P_\pm(k) = \pi_\pm$ for $\pi_- < P_\pm(0) \le 1$. Because $V^\pm(1) = 0$, any trajectory starting at the upper endpoint $P_\pm(0) = 1$ stays identically equal to $1 \ne \pi_\pm$.
  2. By the conservation law $P_+(k) + P_-(k) = 1$ and $\pi_+ + \pi_- = 1$, $P_-(k) = 1 - P_+(k)$ converges to $\pi_- = 1 - \pi_+$ precisely when $0 < P_-(0) < \pi_+$ (equivalently $\pi_- < P_+(0) < 1$), whereas for $\pi_+ < P_-(0) < 1$ (equivalently $0 < P_+(0) < \pi_-$) it converges to $1$ (as in Eq. (2.9)).
  3. Theorem 2.1 omits an upper bound on $V > 0$; for large $V$, a single discrete Euler step $P_+(k + 1) = P_+(k) + V^+(P_+(k))$ can escape $[0, 1]$ and diverge.
- **Lean counterexamples**:
  - `erratum2_freqEvolPlus_one_ne_piPlus` (`ErrataCounterexamples.lean`) and `freqEvolPlus_one_not_tendsto_piPlus`, `freqEvolMinus_one_not_tendsto_piMinus` (`DifferenceEvolution.lean`): for $\pi_+ = 3/4$, $\pi_- = 1/4$, $V = 2$, $P_\pm(0) = 1$ satisfies $\pi_- < 1 \le 1$ yet stays constant at $1$.
  - `erratum2_freqEvolMinus_upper_basin_tendsto_one` (`ErrataCounterexamples.lean`): for $P_-(0) = 7/8 \in (\pi_-, 1]$, $P_-(k) \to 1 \ne 1/4$.
  - `erratum2_large_V_escapes_unit_interval` and `erratum2_large_V_jumps_below_zero` (`ErrataCounterexamples.lean`): for $\pi_+ = 3/4$, $\pi_- = 1/4$, $V = 64$, $P_+(0) = 3/8 \in (\pi_-, \pi_+)$ jumps to $69/64 > 1$ at step $1$ and diverges to $+\infty$, while $P_+(0) = 1/8 \in (0, \pi_-)$ jumps to $-27/64 < 0$.
- **Amended formalization**: `thm2_1_attractive_plus` ($0 < P_+(0) < 1$), `thm2_1_attractive_minus` ($0 < P_-(0) < \pi_+$), `thm2_1_repulsive_plus` ($0 < P_+(0) < \pi_-$), and `thm2_1_repulsive_minus` ($\pi_+ < P_-(0) < 1$) under $0 < V \le 4$ (`DifferenceEvolution.lean`).

### 3. Binary Difference Evolution: Repulsive Zone Interval and Limit (Theorem 2.2, Eq. (2.11))

- **Source location**: Section 2, Theorem 2.2, Eq. (2.11) (`Paper_21_EN_1.tex:305-317`).
- **Note**: Under the standing assumption $\pi = \pi_+ - \pi_- > 0$ (`Paper_21_EN_1.tex:214`), $-\pi < 0$, so the interval $0 < C(0) < -\pi$ in Eq. (2.11) is empty. On the intended lower zone $-1 < C(0) < -\pi$ of Eq. (2.6), $C(k) = 2P_+(k) - 1$ satisfies $V_0(C(k)) > 0$, decreases monotonically, and converges to the boundary absorption equilibrium $-1$ rather than $0$.
- **Lean counterexamples**:
  - `erratum3_empty_source_interval` (`ErrataCounterexamples.lean`): proves $\neg \exists c \in \mathbb{R},\ 0 < c \land c < -\pi$ whenever $0 < \pi_- < \pi_+$.
  - `erratum3_repulsive_binaryEvol_tendsto_neg_one` (`ErrataCounterexamples.lean`) and `binaryEvol_repulsive_not_tendsto_zero` (`DifferenceEvolution.lean`): for $\pi_+ = 3/4$, $\pi_- = 1/4$, $V = 2$, $C(0) = -3/4 \in (-1, -\pi)$, $C(k) \to -1 \ne 0$.
- **Amended formalization**: `thm2_2_repulsive` proves $\lim_{k\to\infty} C(k) = -1$ for $-1 < C(0) < -\pi$ and $0 < V \le 4$ (`DifferenceEvolution.lean`).

### 4. Conditional Expectation Sign in Frequency Representation (Eqs. (4.8) and (6.6))

- **Source location**: Section 4, Eq. (4.8) (`Paper_21_EN_1.tex:401`), and Section 6, Eq. (6.6) (`Paper_21_EN_1.tex:566`).
- **Note**: Eqs. (4.8) and (6.6) print $V_\pm(p_\pm) := p_\pm \mp V^\pm(p_\pm)$ with $\mp$ rather than $+$. Taking the upper sign gives $V_+(p_+) = p_+ - V^+(p_+)$, which violates both the conservation identity $V_+(p_+) + V_-(p_-) = 1$ (for $p_+ + p_- = 1$) and the defining relation $E[\delta_n^+(k + 1) \mid S_N^+(k) = p_+] = p_+ + V^+(p_+)$ from Eqs. (0.12) and (4.9).
- **Lean counterexamples**:
  - `erratum4_paperRawCondMean_violates_balance` (`ErrataCounterexamples.lean`): at $\pi_+ = 3/4$, $\pi_- = 1/4$, $V = 2$, $p_+ = p_- = 1/2$, $(p_+ - V^+(p_+)) + (p_- + V^-(p_-)) = 15/16 \ne 1$.
  - `erratum4_paperRawCondMeanPlus_ne_expectation` (`ErrataCounterexamples.lean`): on a Bernoulli space with success probability $V_+(1/2) = 17/32$, the sample indicator expectation equals $17/32 \ne 15/32$.
- **Amended formalization**: `freqCondMeanPlus` and `freqCondMeanMinus` are defined by $p_\pm + V^\pm(p_\pm)$ and proved to satisfy `freqCondMeanPlus_add_freqCondMeanMinus` (`StimulationRestraint.lean`).

### 5. Stochastic Approximation Step-Size Sum, Classifiers, Lyapunov Condition, and Repulsive Limit (Section 5, Eqs. (5.1), (5.3), (5.5), (5.7), (5.9), (5.11))

- **Source location**: Section 5, Eq. (5.1) (`Paper_21_EN_1.tex:455`), Remark 5.1 Eq. (5.3) (`Paper_21_EN_1.tex:469`), Eqs. (5.4)–(5.5) (`Paper_21_EN_1.tex:477-481`), Theorem 5.1 Eq. (5.7) (`Paper_21_EN_1.tex:489`), Theorem 5.2 Eq. (5.9) (`Paper_21_EN_1.tex:507`), and Eq. (5.11) (`Paper_21_EN_1.tex:524`).
- **Note**:
  1. Eq. (5.1) writes $\sum_{k=1}^\infty a_k^2 = a \sum_{k=1}^\infty k^{-2} = a \pi^2 / 6$ with $a$ instead of $a^2$.
  2. Remark 5.1 Eq. (5.3) swaps the drift and diffusion second-moment terms in $E[(\Delta\alpha_N(k + 1))^2 \mid \alpha_N(k) = c]$, writing $a_k^2[\sigma^2(c) + V_0^2(c)/N]$ instead of $a_k^2[V_0^2(c) + \sigma^4(c)/N]$.
  3. Eq. (5.5) claims $\Lambda_+(c) < 0$ on all of $(-\pi, 1)$, whereas $\Lambda_+(c) = -(V/4)(1 - c^2)(c - \pi)$ is strictly positive on $(-1, \pi)$ and strictly negative only on $(\pi, 1)$; meanwhile $\Lambda_-(c) < 0$ on $(-\pi, 1)$ and controls the drift term of $L_\alpha (c - \pi)^2$ in Eq. (5.11).
  4. Theorem 5.1 Eq. (5.7) combines $\Lambda_0(c) \ge 0$ with $\sup_{1/h \le |c - c_0| \le h} \Lambda_0(c)(c - c_0) < 0$; whenever $c > c_0$ lies in that annulus, $\Lambda_0(c) \ge 0$ and $c - c_0 > 0$ imply $\Lambda_0(c)(c - c_0) \ge 0$.
  5. Theorem 5.2(II) Eq. (5.9) prints $P\lim_{k\to\infty} \alpha_N(k) = 0$ on $-1 < \alpha_N(0) < -\pi$; since $V_0(0) = -(V/8)\pi^2 < 0$ and $V_0(c) > 0$ on $(-1, -\pi)$, trajectories on $[-1, -\pi)$ drift toward $-1$ rather than $0$.
- **Lean counterexamples**:
  - `erratum5_stepSize_sq_tsum_ne` (`ErrataCounterexamples.lean`) and `tsum_saStepSize_sq_two` (`StochasticApproximation.lean`).
  - `remark5_1_secondMoment_ne` (`StochasticApproximation.lean`).
  - `erratum5_paperAttrClassifier_pos_at_zero` (`ErrataCounterexamples.lean`).
  - `erratum5_nonneg_lyapunov_unsatisfiable` and `erratum5_nonneg_lyapunov_unsatisfiable_of_interior` (`ErrataCounterexamples.lean`).
  - `erratum5_repulsive_zero_noise_sa_tendsto_neg_one` (`ErrataCounterexamples.lean`) and `thm3_2_repulsive_not_tendsto_zero` (`EquilibriumClassification.lean`).
- **Amended formalization**: `tsum_saStepSize_sq`, `condExp_dmdIncrement_sq_eq`, `repClassifier_neg_of_mem_Ioo`, `dmdGenerator_sq_sub_pi`, `thm3_1_nevelson_hasminskii_projected`, `thm3_1_nevelson_hasminskii_event` (`StochasticApproximation.lean`), and `thm3_2_repulsive_projected`, `thm3_2_repulsive_in_measure`, `thm3_2_repulsive_event` (`EquilibriumClassification.lean`).

### 6. Discrete-Continuous Diffusion Scaling and Dynkin Integral Upper Limit (Section 7, Eqs. (7.1), (7.4), (7.6)–(7.7))

- **Source location**: Section 7, Definition 7.1 Eq. (7.1) (`Paper_21_EN_1.tex:627-628`), Eq. (7.4) (`Paper_21_EN_1.tex:649`), Theorem 7.1 Eq. (7.6) (`Paper_21_EN_1.tex:662`), and Eq. (7.7) (`Paper_21_EN_1.tex:668-669`).
- **Note**:
  1. Eq. (7.4) writes $E[(\Delta\mu_N(t + 1/N))^2 \mid \zeta_N(t) = c] = 1 - V^2(c) = \sigma^2(c)$ (the variance of $\sqrt{N}\Delta\mu_N$, as in Eq. (6.15)) while Eq. (7.1) multiplies $\Delta\mu_N(t + 1/N)$ by $\sigma(\zeta_N(t)) / \sqrt{N}$. Combining both formulas yields conditional step variance $\sigma^4(c) / N$ and diffusion coefficient $\sigma^4(c)$ in Eq. (7.6) rather than $\sigma^2(c)$; standardized unit-variance innovations $\eta_{N, k}$ (matching $\sqrt{N}\Delta\mu_N / \sigma(\zeta_N)$) are required for the second-order term $\frac{1}{2}\sigma^2(c)\varphi''(c)$ in Eq. (7.6).
  2. Eq. (7.7) writes the Dynkin compensator integral upper limit as $\int_0^{N[t/N]} L_\zeta^{(N)}\varphi(\zeta_N(s))\,ds$. For $0 \le t < N$, $N\lfloor t / N \rfloor = 0$ even when $t \ge 1/N$, so the process fails to be a martingale; the grid-aligned upper limit is $\lfloor Nt \rfloor / N$.
- **Lean counterexamples**:
  - `erratum6_unstandardized_diffusion_coeff_ne` and `erratum6_unstandardized_diffusion_coeff_ne_of_mem_Ioo` (`ErrataCounterexamples.lean`), and `rawDiscreteGenerator_tendsto` (`DiffusionApproximation.lean`).
  - `erratum6_dynkin_upper_limit_ne` (`ErrataCounterexamples.lean`) and `not_martingale_paperEq7_7_dynkinProcess` (`DiffusionApproximation.lean`).
- **Amended formalization**: `discreteDiffChain`, `thm6_1_generator_convergence`, and `martingale_discreteDynkinProcess` (`DiffusionApproximation.lean`), leading to `thm6_1_exists_subseq_martingale_problem` and `thm6_1_tendstoInDistribution_of_unique` (`DiffusionWeakConvergence.lean`).

## Source & Attribution

- **Title**: *Differential diffusion model with two equilibrium states*
- **Author(s)**: D. Koroliouk, V. S. Koroliuk
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2008.03571 (`arXiv:2008.03571`); Kibernetika i sistemnyi analiz, 2017, n.6, 107-117
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Axioms**: Every theorem in `Papers/arxiv_2008_03571` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Sections 1–6**: Complete formalization of the linear frequency fluctuations, outer equilibria, nonlinear frequency and binary regression functions of increments (RFIs), deterministic difference evolution equations (Theorems 2.1 and 2.2), economic relative-capital corollaries (Section 3), statistical experiments and conditional martingale moments (Definition 0.1 and Section 4), stochastic approximation and equilibrium basin classification via Nevelson–Hasminskii (Theorems 5.1 and 5.2, Section 5), and conditional central limit theorems and normal-approximated difference stochastic equations (Theorem 6.1 and Proposition 6.1, Section 6), together with explicit non-vacuity witnesses on canonical product and Markov-chain probability spaces.
- **Section 7 (Diffusion Approximation)**: Formalizes the discrete-continuous time difference stochastic equation scheme, conditional moments, normalized discrete generator convergence on $C^3_b(\mathbb{R})$, grid-aligned Dynkin martingale characterization, polygonal path tightness on $C(\mathbb{R}_{\ge 0}, \mathbb{R})$, almost-sure $[-1, 1]$ path-support confinement, and unconditional existence of subsequential Stroock–Varadhan martingale-problem limits (`thm6_1_exists_subseq_martingale_problem`, realized on a Rademacher product space in `exists_thm6_1_witness`). Full-sequence weak and finite-dimensional convergence (`thm6_1_tendstoInDistribution_of_unique`, `thm6_1_tendstoInDistribution_fdd_of_unique`, `thm6_1_unclamped_tendstoInDistribution_of_unique`, `thm6_1_unclamped_tendstoInDistribution_fdd_of_unique`) is proved conditionally on uniqueness in law for the bounded degenerate diffusion martingale problem on $[-1, 1]$.
- **Source Statement Discrepancies**: Six sign, scaling, boundary, or conditioning discrepancies in the printed formulas of `arXiv:2008.03571` are amended in the main theorems and refuted via explicit Lean counterexamples in `Papers/arxiv_2008_03571/ErrataCounterexamples.lean`; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Introduction & Section 1 | Eqs. (0.12)–(0.14), (1.1)–(1.3) | `Papers/arxiv_2008_03571/StimulationRestraint.lean` | `freqFluctPlus`, `freqFluctMinus`, `outerEquilPlus`, `outerEquilMinus`, `freqDriftPlus`, `freqDriftMinus`, `binaryDrift`, `freqCondMeanPlus`, `binaryCondMean`, `binaryDiffCoeffSq`, `binaryDiffCoeff` |
| Sections 2 & 3 | Def. 2.1, Thms. 2.1–2.2, Eqs. (2.1)–(3.2) | `Papers/arxiv_2008_03571/DifferenceEvolution.lean` | `freqEvolPlus`, `freqEvolMinus`, `binaryEvol`, `thm2_1_attractive_plus`, `thm2_1_attractive_minus`, `thm2_1_repulsive_plus`, `thm2_1_repulsive_minus`, `thm2_2_attractive`, `thm2_2_repulsive`, `econ_capital_reduction`, `econ_capital_growth`, `econ_impoverishment` |
| Introduction & Section 4 | Def. 0.1, Def. 4.1, Eqs. (0.1)–(0.4), (4.1)–(4.16) | `Papers/arxiv_2008_03571/StochasticModel.lean` | `sampleIndPlus`, `empBinaryAvg`, `empFreqPlus`, `freqMartDiffPlus`, `binaryMartDiff`, `isMartingaleDifference_freqMartDiffPlus`, `condExp_freqMartDiffPlus_sq`, `condExp_binaryMartDiff_sq`, `seTransitionKernel`, `exists_statisticalExperiment_witness` |
| Section 5 (SA & Generators) | Rmk. 5.1, Thm. 5.1, Eqs. (5.1)–(5.7), (5.10)–(5.11) | `Papers/arxiv_2008_03571/StochasticApproximation.lean` | `saStepSize`, `tsum_saStepSize_sq`, `dmdIter`, `projDmdIter`, `condExp_dmdIncrement_eq`, `condExp_dmdIncrement_sq_eq`, `attrClassifier`, `repClassifier`, `dmdGenerator_sq_sub_pi`, `dmdGenerator_sq_add_pi`, `thm3_1_nevelson_hasminskii_projected`, `thm3_1_nevelson_hasminskii_event` |
| Section 5 (Zone Classification) | Thm. 5.2, Eqs. (5.8)–(5.9) | `Papers/arxiv_2008_03571/EquilibriumClassification.lean` | `thm3_2_attractive_projected`, `thm3_2_attractive_in_measure`, `thm3_2_attractive_event`, `thm3_2_repulsive_projected`, `thm3_2_repulsive_in_measure`, `thm3_2_repulsive_event`, `exists_thm3_2_witness` |
| Section 6 | Thm. 6.1, Prop. 6.1, Eqs. (6.1)–(6.17) | `Papers/arxiv_2008_03571/NormalApproximation.lean` | `condNormFreqMartDiff`, `condNormBinaryMartDiff`, `thm4_1_freq_clt`, `thm4_1_binary_clt`, `exists_thm4_1_witness`, `normalApproxFreqPlus`, `normalApproxBinary`, `prop6_1_normal_dse_condMoments`, `exists_prop6_1_witness` |
| Section 7 (Discrete DSE & Generator) | Def. 7.1, Eqs. (7.1)–(7.11) | `Papers/arxiv_2008_03571/DiffusionApproximation.lean` | `gridStage`, `gridTime`, `gridFiltration`, `discreteDiffChain`, `polygonalDiffPath`, `condExp_discreteDiffChain_inc`, `condExp_discreteDiffChain_inc_sq`, `discreteGenerator`, `thm6_1_generator_convergence`, `martingale_discreteDynkinProcess` |
| Section 7 (Tightness & Support) | Thm. 7.1, Eqs. (7.1)–(7.6) | `Papers/arxiv_2008_03571/MartingaleProblemLimit.lean`, `Papers/arxiv_2008_03571/PathSupportConfinement.lean` | `clampedDiscreteDiffChain`, `polygonalDiffPath_clamped`, `thm6_1_polygonal_tightness`, `thm6_1_unclamped_polygonal_tightness`, `clampedItoGen_bounded_and_lipschitz`, `ae_mem_Icc_of_subseq` |
| Section 7 (Martingale Problem & Weak Limit) | Thm. 7.1, Eqs. (7.5)–(7.6), (7.12)–(7.13) | `Papers/arxiv_2008_03571/ClampedMartingaleProblem.lean`, `Papers/arxiv_2008_03571/DiffusionWeakConvergence.lean` | `thm6_1_clamped_martingale_problem_of_subseq`, `thm6_1_martingale_problem_of_subseq`, `thm6_1_exists_subseq_martingale_problem`, `thm6_1_tendstoInDistribution_of_unique`, `thm6_1_tendstoInDistribution_fdd_of_unique`, `exists_thm6_1_witness` |
| All Sections (Counterexamples) | Discrepancies in Eqs. (0.14)–(7.7) | `Papers/arxiv_2008_03571/ErrataCounterexamples.lean` | `erratum1_*` through `erratum6_*` |
