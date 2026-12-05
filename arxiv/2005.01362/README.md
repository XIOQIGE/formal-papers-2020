# Formalization of *Uncertainty quantification in the stochastic block model with an unknown number of classes* (`arXiv:2005.01362v1`)

This directory contains a complete, `sorry`-free Lean 4 formalization of the finite-sample and asymptotic results in J. van Waaij and B. J. K. Kleijn, *"Uncertainty quantification in the stochastic block model with an unknown number of classes"*, `arXiv:2005.01362v1`, built under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Formalization Notes

The notes below record exact discrepancies and explicit finite-sample hypotheses observed while formalizing J. van Waaij and B. J. K. Kleijn, *"Uncertainty quantification in the stochastic block model with an unknown number of classes"* (`arXiv:2005.01362v1`, `hierarchicalprior.tex`). Every nontrivial boundary case below is accompanied by a compiling Lean witness on canonical carriers as well as the verified statement formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Stirling upper bound at the boundary $\ell = n$

- **Source location**: `arXiv:2005.01362v1`, `hierarchicalprior.tex`, Section 3, Equation (5) (line 736).
- **Source statement**: States $V(n, \ell) \le \frac{1}{2} \binom{n}{\ell} \ell^{n - \ell} \le \frac{1}{2} e^{\ell} n^{\ell} \ell^{n - 2\ell}$ without stating $\ell < n$.
- **Note**: At $\ell = n \ge 1$, the Stirling number of the second kind satisfies $V(n, n) = 1$, whereas $\frac{1}{2} \binom{n}{n} n^{n - n} = \frac{1}{2} < 1$.
- **Witness (`BalancedPartitions.lean`)**: `stirlingSecond_self_gt_half_choose_mul_pow` proves $(n.\mathrm{stirlingSecond}\ n : \mathbb{R}) > \frac{1}{2} \binom{n}{n} n^0$ for every $n \ge 1$.
- **Verified formalization**:
  - `stirlingSecond_le_half_choose_mul_pow` and `stirlingSecond_le_half_exp_mul_zpow` prove both inequalities for $1 \le \ell < n$.
  - `card_thetaAtLevel_balancedClassSizes_le` proves $|\Theta_{n,\ell}| \le \frac{1}{2} e^{2 n \log L}$ for all $1 \le \ell \le L \le n$ with $n \ge 4$ and $L \ge 2$ (including the $\ell = n$ boundary case, where $|\Theta_{n,n}| \le 1 < \frac{1}{2} e^{2 n \log L}$).

### 2. Finite-sample non-emptiness of the balanced class-size model

- **Source location**: `arXiv:2005.01362v1`, `hierarchicalprior.tex`, Section 3.1, Example 3.3, Equation (9) (lines 767–770), inherited by Examples 3.4–3.6, 4.4–4.6, 5.3–5.4, 5.6, and 6.2–6.4.
- **Source statement**: Takes $\mathcal{L}_n = \{1, \dots, L_n\}$ with $2 \le L_n \le n$ and defines $\Theta_{n,\ell}$ via the class-size band $n / \ell - \frac{n}{4 L_n^2} \le m_{n,\ell,i} \le n / \ell + \frac{n}{4 L_n^2}$.
- **Note**: When $n < 4 L_n^2$, the band half-width $n / (4 L_n^2)$ can fall below $1/2$, so no integer block-size vector exists near a non-integer ratio $n / \ell$. For example, at $n = 5$ and $L_n = \ell = 3$, the interval $[5/3 - 5/36, 5/3 + 5/36] = [55/36, 65/36] \subset (1, 2)$ contains no integer, making $\Theta_{5,3}$ empty and preventing $\mathcal{L}_5 = \{1, 2, 3\}$.
- **Witness (`BalancedPartitions.lean`)**: `balancedClassSizes_five_three_three_eq_empty` proves `balancedClassSizes 5 3 3 = ∅`.
- **Verified formalization**: `nonempty_balancedClassSizes_of_four_mul_sq_le` and `activeLevels_balancedClassSizes_eq` establish $\mathcal{L}_n = \{1, \dots, L_n\}$ under the explicit finite-sample hypothesis $4 L_n^2 \le n$ (which guarantees band half-width $\ge 1$, so the Euclidean-division block-size vector with entries $\lfloor n / \ell \rfloor$ and $\lfloor n / \ell \rfloor + 1$ always lies inside the band). This guard is inherited by the non-asymptotic statements for Examples 3.4–3.6, 4.4–4.6, 5.3–5.4, 5.6, and 6.2–6.4, and holds automatically for all sufficiently large $n$ in every asymptotic regime considered in the paper.

### 3. Upper bound on $r_n(\theta, \eta)$ across different class counts ($\ell \le \ell'$)

- **Source location**: `arXiv:2005.01362v1`, `hierarchicalprior.tex`, Appendix B.2, Lemma B.5 (lines 1586–1589).
- **Source statement**: For $\ell \le \ell'$, $\theta \in \Theta_{\bm{m}_{n,\ell}}$, and $\eta \in \Theta_{\bm{\tilde{m}}_{n,\ell'}}$, asserts $r_n(\theta, \eta) \le m_{n,\ell,\ell}/2 \le m_{n,\ell,\max}/2$ without assuming a bound on block sizes of $\eta$.
- **Note**: The proof requires $|A \cap B| > m_{n,\ell,\max}/2$ to be impossible for more than one block $A$ intersecting a common block $B$, which fails when $\eta$ has a block larger than $m_{n,\ell,\max}$.
- **Witness (`PartitionDistances.lean`)**: `exists_partMaxMismatch_gt_half_maxClassSize` constructs $n = 8$, $\ell = 2 \le 3 = \ell'$, $\bm{m} = (4, 4)$, $\bm{\tilde{m}} = (1, 1, 6)$, $A_1 = \{0, 1, 2, 3\}$, $A_2 = \{4, 5, 6, 7\}$, and $B_1 = \{0, 1, 2, 4, 5, 6\}$, $B_2 = \{3\}$, $B_3 = \{7\}$, for which $r_8(P, Q) = 3 > 2 = m_{8,2,\max}/2$.
- **Verified formalization**:
  - `partMaxMismatch_le_half_of_card_le` proves $r_n(P, Q) \le M_0 / 2$ whenever all blocks of both $P$ and $Q$ have cardinality $\le M_0$.
  - `partMaxMismatch_le_half_maxClassSize` proves $r_n(P, Q) \le m_{n,\ell,\max} / 2$ for $P, Q \in \Theta_{n,\ell}$.
  - `partMaxMismatch_le_half_maxClassSize_of_isOrdered` proves $r_n(P, Q) \le m_{n,\ell,\max} / 2$ for $\ell \le \ell'$ under `IsOrderedBlockSizes` (Assumption 2.1).

### 4. Sparse-regime product-absorption and Kesten–Stigum neighborhood inequalities

- **Source location**: `arXiv:2005.01362v1`, `hierarchicalprior.tex`, Section 3.1 (Examples 3.5 and 3.6, lines 819, 847–853), Section 4.1 (Examples 4.5 and 4.6, lines 1013–1020, 1083–1097), Section 5 (Example 5.4, line 1153), Section 5.1 (Example 5.6, line 1190), and Section 6.1 (Examples 6.3 and 6.4, lines 1279–1306).
- **Notes**:
  1. **Direction of inequality in Example 4.6 (line 1087)**: Line 1087 prints $P_{\theta_{0,n}} \Pi_n(B_{n,\delta_n n} \mid X^n) \le 1 - \dots$ instead of $\ge 1 - \dots$. In `NeighborhoodConcentration.lean`, `exists_sbmPosterior_hammingBall_gt_printed_le_bound` shows that the printed $\le$ direction fails on a concrete Kesten–Stigum SBM ($n = 200$, $L = 2$, $\delta = 1$), where $B_{n,n} = \Theta_n$ has expected posterior mass $1$ strictly exceeding the printed right-hand side.
  2. **Sufficient condition in Example 4.6 (Equation (21), lines 1082–1084 and 1092–1095)**: Lines 1092–1095 state that Equation (21) holds for $\delta_n := 2(L-1)e^{2 - (c_n^{1/2}-d_n^{1/2})^2/(16L^2(L-1))}$ whenever $(c_n^{1/2}-d_n^{1/2})^2 \to \infty$. However, the left-hand side of Equation (21) equals $1$ while the right-hand side is $\sqrt{2L(L-1)/(\delta_n n)}$, so the inequality requires $\delta_n n \ge 2L(L-1)$ (which fails when $(c_n^{1/2}-d_n^{1/2})^2$ diverges faster than $16 L^2 (L - 1) \log n$). In `NeighborhoodConcentration.lean`, `not_eventually_ks_sufficient_condition_of_fast_divergence` constructs an explicit sequence ($L = 2$, $(c_n^{1/2} - d_n^{1/2})^2 = 128 \log(n + 2) \to \infty$) violating Equation (21) for all sufficiently large $n$. Nevertheless, the resulting Hamming-ball contraction bound on line 1096 (`integral_sbmPosterior_hammingBall_ks_ge_delta_rate`) holds unconditionally via Hamming-ring summation.
  3. **Printed `+` sign in Example 5.4 (line 1153)**: Line 1153 prints $(\sqrt{a_n} + \sqrt{b_n})^2$ in the model-selection exponential where Example 4.5 has $(\sqrt{a_n} - \sqrt{b_n})^2$. Both the intended difference form (`prob_mem_credibleSet_ch_sub_ge`) and the literal printed sum form (`prob_mem_credibleSet_ch_add_ge`) are proved true in `CredibleCoverage.lean`, the latter via the sharpened $\sqrt{e}$ within-level bound `integral_sbmPosterior_singleton_ch_ge_sharp`.
  4. **Explicit finite-sample product-absorption conditions (Examples 3.5, 3.6, 4.5, 4.6, 5.4, 5.6, 6.3, and 6.4)**: Non-asymptotic bounds in Sections 3–6 include the explicit finite-$n$ inequalities $a_n b_n \log n / (4n) \le \frac{1}{4}(\sqrt{a_n} - \sqrt{b_n})^2$ (Chernoff–Hellinger), $c_n d_n / (4n) \le \frac{1}{4}(\sqrt{c_n} - \sqrt{d_n})^2$ or $\le \frac{1}{14}(\sqrt{c_n} - \sqrt{d_n})^2$ (Kesten–Stigum), and $48 L_n^2 (L_n - 1) \le (\sqrt{a_n} - \sqrt{b_n})^2$ (ensuring $\log(2n)/\log n \le 3/2$ for $n \ge 16$), all of which hold automatically for large $n$ under the paper's asymptotic assumptions.
  5. **Other minor notation notes**:
     - Example 3.5 (line 834) writes $\Pi(\Theta_{\bm m_{n,\ell_0}}^c \mid X^n)$ as a subscript slip for $\Pi(\Theta_{n,\ell_0}^c \mid X^n)$ (cf. Examples 3.4 and 3.6, lines 797 and 851).
     - Section 4 (line 910) defines $W_{n,\ell_0,k_n}$ up to $\lfloor m_{n,\ell \wedge \ell_0,\max}/2 \rfloor$ with an unbound $\ell$ (rectified on line 915 to $\lfloor m_{n,\ell_0,\max}/2 \rfloor$).
     - Proposition 4.1 holds for all active $\ell_0 \ge 1$ and $k \in \mathbb{N}$; Corollary 4.3 holds with prefactor $1$ (`integral_sbmPosterior_erase_le_sharp`) as well as $2$.
     - Definition 2.3 (partial recovery, line 580) states $s_n / n \ge a_n > 1 / L_n$ for $n \ge 1$ (`RecoversPartially` incorporates the $1 \le n$ domain condition directly, and `recoversPartially_sbmBallEstimator_ks` instantiates `RecoversPartially` in the Kesten–Stigum phase).

## Source & Attribution

- **Title**: *Uncertainty quantification in the stochastic block model with an unknown number of classes*
- **Author(s)**: J. van Waaij, B. J. K. Kleijn
- **Copyright**: Copyright © 2020 J. van Waaij, B. J. K. Kleijn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.01362 (`arXiv:2005.01362v1`); arXiv math.ST (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2005.01362v1` (`hierarchicalprior.tex`).
- **Open conjectures**: None assumed.
- **Formalization notes & non-vacuity**: All compiled definitions, lemmas, propositions, theorems, corollaries, and phased examples are formalized faithfully inside `namespace Papers.arxiv_2005_01362`. Several side conditions omitted or reversed in the original TeX statements are documented in `## Formalization Notes` with compiling Lean witnesses on canonical carriers, alongside sharpened/amended theorems. Non-vacuity of the main hypotheses in all three sparsity regimes (dense, Chernoff–Hellinger, and Kesten–Stigum) is witnessed on nontrivial 2-class balanced block partitions under both hierarchical and uniform priors.

## Module Architecture

| Module | Contents | Source coverage |
|:--- |:--- |:--- |
| [LabelPartitions.lean](Papers/arxiv_2005_01362/LabelPartitions.lean) | Class assignment vectors, ordered block sizes, permutation quotient `LabelClass`, bijection with `Finpartition`, `partTheta` | Section 2 |
| [PosteriorDisintegration.lean](Papers/arxiv_2005_01362/PosteriorDisintegration.lean) | Prior predictive, disintegration `IsPosteriorVersion`, Kleijn's lemma, positive priors, Hellinger affinity, analytic bounds | Appendix A, Sections 2–3, Appendix C |
| [BlockSampling.lean](Papers/arxiv_2005_01362/BlockSampling.lean) | Active levels, block-size ordering and half-balance assumptions, `sbmMeasure`, Erdős–Rényi specialization, recovery definitions | Section 2 |
| [CredibleTesting.lean](Papers/arxiv_2005_01362/CredibleTesting.lean) | Posterior Markov bound, credible-to-confidence coverage (`IsConfidenceRegion`), posterior-odds testing bounds | Sections 5–6 |
| [BalancedPartitions.lean](Papers/arxiv_2005_01362/BalancedPartitions.lean) | Rennie–Dobson Stirling bounds (with $\ell = n$ witness) and `balancedClassSizes` model family (with finite-sample emptiness witness) | Section 3, Example 3.3 |
| [PairDiscrepancy.lean](Papers/arxiv_2005_01362/PairDiscrepancy.lean) | Pair discrepancy sets $D_{1,n}, D_{2,n}$, product-binomial laws, likelihood-ratio factorization, Hellinger tests | Appendix B |
| [DiscrepancyBounds.lean](Papers/arxiv_2005_01362/DiscrepancyBounds.lean) | Cross-level discrepancy lower bound and tightness witness, `sbmPosterior`, Proposition 2.5 | Section 2, Appendix B |
| [PartitionDistances.lean](Papers/arxiv_2005_01362/PartitionDistances.lean) | Partition distances $r_n, m_n$, metric equivalence, discrepancy lower bounds, $r_n$ block-size upper bound (+ witness) | Section 4, Appendix B |
| [MismatchRings.lean](Papers/arxiv_2005_01362/MismatchRings.lean) | Mismatch rings $V_{n,\ell,k}$, exterior sets $W_{n,\ell_0,k_n}$, Hamming rings/balls, ring bounds, enlarged credible coverage | Section 4, Section 5.1, Appendix B.2 |
| [ClassSelection.lean](Papers/arxiv_2005_01362/ClassSelection.lean) | Class-number posterior consistency (hierarchical & uniform priors) in dense, Chernoff–Hellinger, and Kesten–Stigum phases | Section 3 |
| [PointConcentration.lean](Papers/arxiv_2005_01362/PointConcentration.lean) | Within-level posterior contraction (Corollary 4.3), point concentration, MAP exact recovery in dense & CH phases | Section 4, Section 4.1 |
| [OddsTesting.lean](Papers/arxiv_2005_01362/OddsTesting.lean) | Class-count posterior-odds tests (including Erdős–Rényi vs. SBM at $\ell_0 = 1$), Type I/II error and power across phases | Section 6.1 |
| [CredibleCoverage.lean](Papers/arxiv_2005_01362/CredibleCoverage.lean) | Modal credible sets, dense & CH frequentist coverage bounds, and concrete joint non-vacuity witnesses across all phases | Section 5 |
| [NeighborhoodConcentration.lean](Papers/arxiv_2005_01362/NeighborhoodConcentration.lean) | Kesten–Stigum neighborhood concentration, enlarged credible coverage, almost-exact/partial recovery, and KS witnesses | Section 4.1, Section 5.1 |

## Verification

Verified on Lean `v4.36.0` (`module` system) with zero `sorry`s, zero linter warnings, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:
- `lake build --no-ansi -q Papers_arxiv_2005_01362`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2005_01362`
- `lake exe axioms --module Papers.arxiv_2005_01362`
