# The Mean and Variance in Coupons Required to Complete a Collection

Formalization in Lean 4 of Rohit Pandey's preprint *"The mean and variance in coupons required to complete a collection"* (`arXiv:2003.04720v1`), verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `coupon_collectors.tex` of Rohit Pandey, *"The mean and variance in coupons required to complete a collection"* (`arXiv:2003.04720v1`, 2020-03-08). Each item documents a mathematical discrepancy between the stated formula in `arXiv:2003.04720v1` and the true identity on the canonical coupon-collector probability space, together with a compiling Lean 4 counterexample and the repaired formalization.

---

### 1. General Variance Formula: Omitted Factor of `2`

- **Source location**: Theorem 4 (, lines 105–113) and Eq. `\ref{final_var}` (lines 390–394) in `arXiv:2003.04720v1`.
- **Note**: In Section 4.3, Eq. `\ref{e_xsq_gen}` (line 362) derives
  $$\frac{E(X^2)}{2} = \sum \frac{1}{p_j^2} - \sum_{i < j} \frac{1}{(p_i + p_j)^2} + \dots + (-1)^{n-1} \frac{1}{(p_1 + \dots + p_n)^2},$$
  so $E(X^2)$ equals **twice** that alternating sum. When substituting Eq. `\ref{e_xsq_gen}` into Eq. `\ref{gen_var}` ($V(N) = E(X^2) - E(N) - E(N)^2$, line 385), Theorem 4 and Eq. `\ref{final_var}` omit the factor of `2` in front of the squared-reciprocal alternating sum.
- **Lean counterexample**: `Papers.arxiv_2003_04720.thm_p4_unmultiplied_ne` (`Papers/arxiv_2003_04720/PoissonMoments.lean`): for $n = 2$ and `uniformSimplex 2` ($p_0 = p_1 = 1/2$), the unmultiplied expression evaluates to $(4 + 4 - 1) - 3^2 - 3 = -5 < 0$, whereas $\mathrm{Var}(N) = 2$.
- **Amended formalization**: `Papers.arxiv_2003_04720.variance_collectionTime_eq_alternating_sum` and `Papers.arxiv_2003_04720.variance_collectionTime_eq_alternating_sum_card` (`Papers/arxiv_2003_04720/PoissonMoments.lean`), including the leading factor `2` (under the standard positive-weight domain hypothesis `∀ j : Fin n, 0 < p.weights j`).

---

### 2. Unequal-Probability Expectation Formula: Trailing Index and Cross-Reference Labels

- **Source location**: Theorem 3 (, lines 99–103) and theorem cross-references at lines 139, 148, 166, 208, 252, 280, 288, and 388 in `arXiv:2003.04720v1`.
- **Note**:
  1. In lines 99–103, the alternating sum over nonempty subsets is written with an unbound trailing index $m$ in the final term $(-1)^{m-1} \frac{1}{p_1 + \dots + p_m}$ instead of $n$ (and for intermediate subset sizes $k$, the sum runs over all $\binom{n}{k}$ subsets of size $k$ rather than a single tuple).
  2. In the preamble (lines 87–103), Theorem 2 (, titled "Expression for P2") states the variance for equal probabilities (Problem P3) while Theorem 3 (, titled "Expression for P3") states the expectation for unequal probabilities (Problem P2); consequently, the cross-references at lines 139, 148, 166, 208, 252, 280, 288, and 388 swap `\ref{thm:p2}` and `\ref{thm:p3}`.
- **Lean counterexample**: `Papers.arxiv_2003_04720.thm_p3_trailing_index_ne` (`Papers/arxiv_2003_04720/MaxMins.lean`): for $n = 3$ and `uniformSimplex 3` ($p_0 = p_1 = p_2 = 1/3$), $\mathbb{E}[N] = 11/2$, whereas evaluating the trailing term with $m = 2$ gives $3 \ne 11/2$ (with pairwise terms included) or $15/2 \ne 11/2$ (without intermediate terms).
- **Amended formalization**: `Papers.arxiv_2003_04720.integral_collectionTime_eq_alternating_sum` and `Papers.arxiv_2003_04720.integral_collectionTime_eq_alternating_sum_card` (`Papers/arxiv_2003_04720/MaxMins.lean`), and `Papers.arxiv_2003_04720.integral_poissonTotalTime_eq` (`Papers/arxiv_2003_04720/PoissonEmbedding.lean`).

---

### 3. Stage Waiting-Time Indexing in the Geometric-Sum Decomposition

- **Source location**: Section 1.1 (, lines 123 and 131) in `arXiv:2003.04720v1`.
- **Note**: Defining $N_m$ as the number of draws required to advance from $m$ distinct collected coupons to $m + 1$ distinct coupons requires $m \in \{0, 1, \dots, n - 1\}$, so that $N = \sum_{m=0}^{n-1} N_m$ (with $N_0 = 1$ deterministically and success probability $\frac{n - m}{n} > 0$ at stage $m$). Lines 123 and 131 instead sum over $m = 1, \dots, n$ ($N = \sum_{m=1}^n N_m$ and $\sum_{m=1}^n \frac{n}{n - m}$), which omits the $m = 0$ stage ($N_0 = 1$) and extends up to $m = n$ where the success probability $\frac{n - m}{n}$ vanishes (line 131 also omits the summation sign on $E(N_m)$).
- **Lean counterexamples**: `Papers.arxiv_2003_04720.stageWait_sum_one_based_trunc_ne` and `Papers.arxiv_2003_04720.stageWait_sum_one_based_pointwise_ne` (`Papers/arxiv_2003_04720/GeometricSum.lean`): at $n = 2$ under `uniformSimplex 2`, summing the well-defined stages $m \in \{1, \dots, n - 1\} = \{1\}$ omits $N_0 = 1$ and yields expectation $2 \ne 3 = \mathbb{E}[N]$, and likewise fails pathwise ($1 \ne 2$) on the alternating sequence $\omega(k) = k \bmod 2$.
- **Amended formalization**: `Papers.arxiv_2003_04720.collectionTime_eq_sum_range_stageWait` and `Papers.arxiv_2003_04720.integral_collectionTime_uniform_eq_harmonic` (`Papers/arxiv_2003_04720/GeometricSum.lean`), indexing stages by `m ∈ Finset.range n` (`Fin n`).

---

### 4. Non-Strict Pairwise Index Inequalities in Maximum-of-Minimums Expansion

- **Source location**: Section 2.1, Eq. `\ref{max_mins}` (line 157) in `arXiv:2003.04720v1`.
- **Note**: The inclusion-exclusion expansion of $N = \max_{1 \le j \le n} N_j$ writes the second-order sum as $\sum_{1 \le j \le k \le n} \min(N_j, N_k)$ with non-strict inequality $j \le k$ rather than strict $1 \le j < k \le n$ (and similarly for higher-order terms), which includes diagonal terms $j = k$ with negative sign.
- **Lean counterexample**: `Papers.arxiv_2003_04720.max_mins_nonstrict_ne` (`Papers/arxiv_2003_04720/MaxMins.lean`): for $n = 2$ on the alternating sequence $\omega(r) = r \bmod 2$, $\mathrm{collectionTime}(\omega) = 2$, whereas summing over all pairs $j \le k$ gives $1 + 2 - (1 + 1 + 2) = -1 \ne 2$.
- **Amended formalization**: `Papers.arxiv_2003_04720.collectionTime_eq_sum_powerset_subsetFirstHit` and `Papers.arxiv_2003_04720.collectionTime_eq_sum_powersetCard_subsetFirstHit` (`Papers/arxiv_2003_04720/MaxMins.lean`), summing over nonempty subsets $S \subseteq \mathrm{Fin}\,n$.

---

### 5. Reversed Sign in the State-Recurrence Waiting-Time Difference

- **Source location**: Section 3 (, line 174) in `arXiv:2003.04720v1`.
- **Note**: With $T_m$ denoting the remaining number of draws needed to complete the collection starting from $m$ distinct collected coupons ($T_0 = N$, $T_n = 0$), $T_m$ decreases as $m$ increases: $T_m = N_m + T_{m+1}$, hence $N_m = T_m - T_{m+1}$. Line 174 writes $N_m = T_{m+1} - T_m$, which negates $N_m$ and has expectation $-\frac{n}{n - m} < 0$.
- **Lean counterexample**: `Papers.arxiv_2003_04720.remainingTime_reversed_diff_ne` (`Papers/arxiv_2003_04720/Recurrence.lean`): at $n = 2, m = 0$ under `uniformSimplex 2`, $\mathbb{E}[T_1 - T_0] = -1 \ne 1$.
- **Amended formalization**: `Papers.arxiv_2003_04720.integral_remainingTime_sub` (`Papers/arxiv_2003_04720/Recurrence.lean`), proving $\mathbb{E}[T_m] - \mathbb{E}[T_{m+1}] = \frac{n}{n - m}$.

---

### 6. Sign and Missing Factor of `n` in the Uniform Continuous-Time Expectation Sum

- **Source location**: Section 4.2, Eq. `\ref{gen_expectn}` (line 297) in `arXiv:2003.04720v1`.
- **Note**: Substituting $p_j = \frac{1}{n}$ into the alternating subset sum yields $\sum_{\emptyset \ne S} \frac{(-1)^{|S|-1}}{|S|/n} = n \sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k}$. Eq. `\ref{gen_expectn}` (line 297) instead writes $E(X) = \sum_{k=1}^n (-1)^k \frac{\binom{n}{k}}{k}$, having sign $(-1)^k$ instead of $(-1)^{k-1}$ and omitting the factor $n$ (which is restored later in line 337).
- **Lean counterexample**: `Papers.arxiv_2003_04720.eq_gen_expectn_counterexample` (`Papers/arxiv_2003_04720/PoissonMoments.lean`): at $n = 2$ under `uniformSimplex 2`, $\sum_{k=1}^2 (-1)^k \frac{\binom{2}{k}}{k} = -3/2 \ne 3 = \mathbb{E}[X]$.
- **Amended formalization**: `Papers.arxiv_2003_04720.integral_poissonTotalTime_uniform` (`Papers/arxiv_2003_04720/PoissonMoments.lean`), proving $\mathbb{E}[X] = n H_n$.

---

### 7. Strict vs. Nondecreasing Index Inequalities in the Binomial-Harmonic Identity

- **Source location**: Section 4.2 Proposition (lines 303–306) and Eq. `\ref{binom_sum}` (lines 331–333) in `arXiv:2003.04720v1`.
- **Note**: For integers $n \ge 1$ and $r \ge 0$, the alternating binomial sum $\sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k^r}$ equals the multiple reciprocal sum over **nondecreasing** $r$-tuples $1 \le i_1 \le i_2 \le \dots \le i_r \le n$ (agreeing with $\sum_{k=1}^n \sum_{j=1}^k \frac{1}{jk}$ derived at line 328 for $r = 2$). Lines 305 and 332 write strict inequalities $i_1 < i_2 < \dots < i_r$ without index bounds.
- **Lean counterexample**: `Papers.arxiv_2003_04720.alternating_binomial_reciprocal_strict_ne` (`Papers/arxiv_2003_04720/PoissonMoments.lean`, wrapping `Harmonic.sum_neg_one_pow_mul_choose_div_sq_two_ne_strict`): at $n = 2, r = 2$, $\sum_{k=1}^2 (-1)^{k-1} \frac{\binom{2}{k}}{k^2} = 7/4$, whereas the strictly increasing pair sum over $1 \le i_1 < i_2 \le 2$ equals $1/2 \ne 7/4$.
- **Amended formalization**: `Papers.arxiv_2003_04720.alternating_binomial_reciprocal_eq` (`Papers/arxiv_2003_04720/PoissonMoments.lean`) and `Harmonic.sum_neg_one_pow_mul_choose_div_pow_real` (`PaperLib/Combinatorics/Enumerative/BinomialHarmonic.lean`), summing over `Harmonic.nondecreasingIccTuples n r`.

## Source & Attribution

- **Title**: *The mean and variance in coupons required to complete a collection*
- **Author(s)**: Rohit Pandey
- **Copyright**: Copyright © 2020 Rohit Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.04720 (`arXiv:2003.04720v1`, 2020-03-08); arXiv math.PR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

The preprint studies the number of random draws $N$ needed to collect all $n$ distinct coupon types when coupon $j$ is drawn independently on each trial with probability $p_j > 0$ ($\sum_{j=1}^n p_j = 1$), both in the equal-probability case $p_j = 1/n$ and in the general unequal-probability case.

- **Covered Results**: All four main theorems in `arXiv:2003.04720v1` (repaired where needed; see `## Formalization Notes`), all four proof approaches across Sections 1–4, the cumulative distribution function of the continuous-time Poisson collection time in Section 4, and the alternating binomial-harmonic summation proposition are formalized in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Author-Derived Results**: While the introduction lists six motivating questions (P1–P6), the preprint itself states and derives formulas exclusively for P1–P4 (expectation and variance in the equal- and unequal-probability regimes) together with the continuous-time collection-time distribution function; discrete probability mass function formulas for $N$ (P5–P6) are never stated or derived in the preprint.

## Module Structure & Source Correspondence

| Module | Source Section (`arXiv:2003.04720v1`) | Main Lean Declarations (`Papers.arxiv_2003_04720`) |
|:--- |:--- |:--- |
| [Model.lean](Papers/arxiv_2003_04720/Model.lean) | Problem Setup (lines 70–83) | `uniformSimplex`, `couponLaw`, `collectionTime`, `firstHit`, `subsetFirstHit`, `collectionTime_eq_sup'_firstHit`, `subsetFirstHit_eq_inf'_firstHit`, `hasLaw_subsetFirstHit_sub_one`, `memLp_collectionTime_two` |
| [GeometricSum.lean](Papers/arxiv_2003_04720/GeometricSum.lean) | Section 1: Sum of Geometric RVs (lines 115–145) | `stageHit`, `stageWait`, `collectionTime_eq_sum_range_stageWait`, `couponLaw_uniform_stageWait_eq_succ`, `map_stageWait_sub_one_eq_pi`, `iIndepFun_stageWait`, `integral_collectionTime_uniform_eq_harmonic`, `variance_collectionTime_uniform_eq` |
| [MaxMins.lean](Papers/arxiv_2003_04720/MaxMins.lean) | Section 2: Maximum of Minimums (lines 99–103, 146–164) | `collectionTime_eq_sum_powerset_subsetFirstHit`, `collectionTime_eq_sum_powersetCard_subsetFirstHit`, `integral_collectionTime_eq_alternating_sum`, `integral_collectionTime_eq_alternating_sum_card`, `integral_collectionTime_uniform_via_maxMins` |
| [Recurrence.lean](Papers/arxiv_2003_04720/Recurrence.lean) | Section 3: State Recurrence (lines 165–256) | `remainingFrom`, `remainingTime`, `remainingFrom_step`, `identDistrib_remainingTime_step`, `integral_remainingTime_step`, `integral_sq_remainingTime_step`, `integral_remainingTime_zero`, `variance_remainingTime_zero_recurrence`, `variance_remainingTime_zero_eq` |
| [PoissonEmbedding.lean](Papers/arxiv_2003_04720/PoissonEmbedding.lean) | Section 4: Poisson Embedding (lines 258–290, 353–365) | `poissonCouponLaw`, `poissonFirstHit`, `poissonTotalTime`, `poissonTotalTime_eq_sup'_poissonFirstHit`, `integral_exp_neg_sum_poissonFirstHit`, `identDistrib_poissonFirstHit_pi`, `iIndepFun_poissonFirstHit`, `hasLaw_inf'_poissonFirstHit`, `cdf_poissonTotalTime_eq`, `integral_poissonTotalTime_eq`, `integral_sq_poissonTotalTime_eq` |
| [PoissonMoments.lean](Papers/arxiv_2003_04720/PoissonMoments.lean) | Section 4 & General Variance (lines 105–113, 290–419) | `condExp_poissonTotalTime`, `integral_poissonTotalTime_eq_integral_collectionTime`, `variance_poissonTotalTime_eq`, `integral_condVar_poissonTotalTime`, `variance_collectionTime_eq_alternating_sum`, `alternating_binomial_reciprocal_eq`, `integral_poissonTotalTime_uniform`, `integral_sq_poissonTotalTime_uniform`, `variance_collectionTime_uniform_via_poisson`, `uniform_mean_and_variance_consistent` |

Reusable finite lattice maximum-of-minimums identities and alternating binomial-harmonic identities are housed in `PaperLib.Combinatorics.Enumerative.BinomialHarmonic` (`Finset.sup'_eq_sum_powerset_inf'_real`, `Finset.sup'_eq_sum_powersetCard_inf'`, `Harmonic.sum_neg_one_pow_mul_choose_div_pow_real`, `Harmonic.sum_neg_one_pow_mul_choose_div_eq_harmonic`, `Harmonic.sum_neg_one_pow_mul_choose_div_sq_eq`, `Harmonic.two_mul_sum_Icc_inv_mul_eq`).

## Non-Vacuity & Cross-Method Verification

To confirm that all theorem hypotheses are jointly satisfiable on non-degenerate probability spaces and that closed-form expressions match exact computations, [GeometricSum.lean](Papers/arxiv_2003_04720/GeometricSum.lean) and [PoissonMoments.lean](Papers/arxiv_2003_04720/PoissonMoments.lean) establish:

- **Symmetric `n = 2` witness (`uniformSimplex 2`, weights `(1/2, 1/2)`)**: `integral_collectionTime_uniform_two` ([GeometricSum.lean](Papers/arxiv_2003_04720/GeometricSum.lean)) proves $\mathbb{E}[N] = 3$ and `variance_collectionTime_uniform_two` ([PoissonMoments.lean](Papers/arxiv_2003_04720/PoissonMoments.lean)) proves $\mathrm{Var}(N) = 2$.
- **Asymmetric `n = 2` witness (`asymmetricTwoSimplex`, weights `(1/3, 2/3)`)**: `asymmetricTwoSimplex_pos` verifies strict positivity of all weights, `integral_collectionTime_asymmetricTwo` proves $\mathbb{E}[N] = 7/2$, and `variance_collectionTime_asymmetricTwo` proves $\mathrm{Var}(N) = 19/4$ ([PoissonMoments.lean](Papers/arxiv_2003_04720/PoissonMoments.lean)).
- **Cross-method consistency**: `uniform_mean_and_variance_consistent` ([PoissonMoments.lean](Papers/arxiv_2003_04720/PoissonMoments.lean)) verifies agreement among the geometric-sum, maximum-of-minimums, state-recurrence, and Poisson-embedding formulas for all $n \ge 1$.
