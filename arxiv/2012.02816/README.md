# MCMC Confidence Intervals and Biases (`arXiv:2012.02816v2`)

Lean 4 formalization of *MCMC Confidence Intervals and Biases* by Yu Hang Jiang, Tong Liu, Zhiya
Lou, Jeffrey S. Rosenthal, Shanshan Shangguan, Fei Wang, and Zixuan Wu (`arXiv:2012.02816v2`).

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing `arXiv:2012.02816v2`
(*MCMC Confidence Intervals and Biases* by Yu Hang Jiang, Tong Liu, Zhiya Lou, Jeffrey S.
Rosenthal, Shanshan Shangguan, Fei Wang, and Zixuan Wu).

---

### 1. Section 3, Corollary 1 (`confbias.tex`, lines 344–363, `arXiv:2012.02816v2`)

#### Source statement and proof step

In `confbias.tex` (`arXiv:2012.02816v2`, Section 3, lines 344–363),
the prose preceding Corollary 1 states:

> "If the chain is in stationarity, or at least reaches stationarity within $n$ iterations, then
> the bias is zero, and we obtain:"

Corollary 1 then states that if $n \in \mathbb{N}$ is a fixed time "such that the chain is in
stationarity after $n$ steps" and $n\,\mathrm{Var}(e_n) \le B^2$ for some $B > 0$, then for any
$\alpha \in (0, 1)$ the interval
$$I_n := \left(e_n - n^{-1/2}\alpha^{-1/2}B,\; e_n + n^{-1/2}\alpha^{-1/2}B\right)$$
satisfies $P[\pi(h) \in I_n] \ge 1 - \alpha$. Its proof argues that by this stationarity
assumption $|\mathrm{E}(e_n) - \pi(h)| = 0$, so Theorem 2 applies with $C = 0$. (In Section 7,
`confbias.tex` line 981, the summary instead describes this case as assuming "that the chain starts
in stationarity.")

#### Note

Because the estimator $e_n = \frac{1}{n}\sum_{i=1}^n h(X_i)$ (`confbias.tex`, line 165) averages
over all steps $i = 1, \dots, n$ without discarding burn-in, reaching the stationary distribution
at time $n$ ($\mathcal{L}(X_n) = \pi$, so that the shifted trajectory $(X_{n+k})_{k \ge 0}$ has the
stationary path law) does not imply $\mathrm{E}[h(X_i)] = \pi(h)$ for $1 \le i \le n - 1$, nor does
it force $|\mathrm{E}(e_n) - \pi(h)| = 0$ or $P[\pi(h) \in I_n] \ge 1 - \alpha$.

#### Counterexample on genuine carriers (`NonAsymptotic.lean`)

In `Papers/arxiv_2012_02816/NonAsymptotic.lean`,
`Papers.arxiv_2012_02816.corollary1_after_n_steps_counterexample` constructs a Markov chain on `Fin 11`
(`corollary1CounterexampleKernel`) with stationary probability measure
$$\pi = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1$$
(`corollary1CounterexamplePi`) and bounded measurable observable $h(0) = 0$, $h(x) = 1$ for
$x \neq 0$ (`corollary1CounterexampleObs`), where states $0$ and $1$ transition to $\pi$ in one
step and each state $k \in \{2, \dots, 10\}$ transitions deterministically to $k - 1$:

- Every standing assumption of Section 2 holds: `corollary1CounterexampleKernel` is a Markov
  kernel leaving $\pi$ invariant (`corollary1CounterexampleKernel_invariant`), $\pi$-irreducible
  (`isIrreducible_corollary1CounterexampleKernel`), polynomially ergodic of order $1$
  (`isPolynomiallyErgodic_corollary1CounterexampleKernel`), and total-variation ergodic
  (`isErgodicMarkovChain_corollary1CounterexampleKernel`), reaching exact stationarity from every
  initial state in at most $10$ steps (`corollary1CounterexampleKernel_pow_eq_pi`).
- Started from $X_0 = 10$ at $n = 10$, the chain is in exact stationarity after $10$ steps:
  $\mathcal{L}(X_{10}) = \pi$ (`corollary1CounterexampleKernel_pow_ten_comp`) and the shifted path
  $(X_{10+k})_{k \ge 0}$ has the exact stationary path law (`corollary1Counterexample_map_shift_ten`).
- Under $X_0 = 10$, $X_i = 10 - i \ge 1$ almost surely for $1 \le i \le 9$ while $X_{10} \sim \pi$,
  so $e_{10} = \frac{9 + h(X_{10})}{10}$ almost surely, giving $10\,\mathrm{Var}(e_{10}) = \frac{1}{40} = B^2$
  with $B = \frac{1}{2\sqrt{10}} > 0$ (`corollary1Counterexample_evariance_le`).
- At significance level $\alpha = \frac{1}{20} = 0.05 \in (0, 1)$, the half-width is
  $10^{-1/2}\alpha^{-1/2}B = \frac{\sqrt{5}}{10} < 0.4$, whereas $e_{10} \ge \frac{9}{10}$ almost
  surely and $\pi(h) = \frac{1}{2}$. Hence $P_{10}[\pi(h) \in I_{10}] = 0 < \frac{19}{20} = 1 - \alpha$.

#### Amended statements (`NonAsymptotic.lean`)

Both natural intended formulations are proved in `Papers/arxiv_2012_02816/NonAsymptotic.lean`:

1. **Stationary marginals across the averaged window (including stationary initialization)**:
   `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_stationary_ci_ge` proves $P[\pi(h) \in I_n] \ge 1 - \alpha$
   whenever $\mathcal{L}(X_i) = \pi$ for all $1 \le i \le n$, and
   `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_stationary_init_ci_ge` specializes this to chains
   started in stationarity ($X_0 \sim \pi$, matching Section 7, `confbias.tex` line 981).
2. **Post-burn-in estimator after reaching stationarity**:
   `Papers.arxiv_2012_02816.measureReal_mcmcBurnInEstimator_ci_ge` proves that if the chain reaches
   stationarity after $m$ burn-in steps ($\mathcal{L}(X_m) = \pi$), then the $n$-sample post-burn-in
   estimator $\frac{1}{n}\sum_{i=1}^n h(X_{m+i})$ (`Papers.arxiv_2012_02816.mcmcBurnInEstimator`) has
   zero bias and satisfies $P[\pi(h) \in I_{m,n}] \ge 1 - \alpha$.

## Source & Attribution

- **Title**: *MCMC Confidence Intervals and Biases*
- **Authors**: Yu Hang Jiang, Tong Liu, Zhiya Lou, Jeffrey S. Rosenthal, Shanshan Shangguan,
  Fei Wang, and Zixuan Wu
- **Copyright**: Copyright © 2020 Yu Hang Jiang, Tong Liu, Zhiya Lou, Jeffrey S. Rosenthal,
  Shanshan Shangguan, Fei Wang, and Zixuan Wu (retained under the source license)
- **Source**: https://arxiv.org/abs/2012.02816 (`arXiv:2012.02816v2`, June 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind; see
  Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2012_02816/`,
  together with `Papers/arxiv_2012_02816.lean`, and `README.md`, are an AI-generated
  formalization adapted from the source preprint. Mathematical definitions, theorem statements,
  examples, and proofs have been translated into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, corollary, example, and quantitative remark in Sections 2–5 of `arXiv:2012.02816v2`
is formalized in standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external axiomatized pillars or conditional conjecture hypotheses (Section 6, Numerical Examples,
added in `v2` at `confbias.tex` lines 663–972, is a 0-theorem empirical simulation section excluded
from formalization):

- **Arbitrary measurable state spaces**: Homogeneous Markov chains are modeled via transition
  kernels `ProbabilityTheory.Kernel X X`, path measures `TauCeti.Probability.markovChainLaw`, and
  `[0, 1]`-normalized total-variation distance `ProbabilityTheory.probTvDist` on arbitrary
  measurable spaces `[MeasurableSpace X]`, without requiring topological, standard-Borel,
  countability, reversibility, or central-limit-theorem assumptions.
- **Asymptotic confidence intervals without CLTs (Sections 2 & 5)**: Stationary asymptotic
  conservative confidence intervals are transferred to $\pi$-almost-every initial state $X_0 = x$
  (Theorem 5) via a path-shift decomposition and total-variation contraction on path space, yielding
  asymptotic conservative $(1 - \alpha)$ confidence intervals from a stationary variance bound
  $\limsup_{n \to \infty} n\,\mathrm{Var}_\pi(e_n) \le B^2$ alone (Theorem 1), together with the
  95% specialization $(e_n - 4.48 B / \sqrt{n},\, e_n + 4.48 B / \sqrt{n})$ at $\alpha = 0.05$ and
  $\epsilon = 0.001$.
- **Non-asymptotic confidence intervals (Section 3)**: Fixed-$n$ conservative $(1 - \alpha)$
  confidence intervals from joint variance and bias bounds (Theorem 2), stationary and post-burn-in
  zero-bias specializations alongside a finite-state counterexample for the literal "after $n$
  steps" phrasing of Corollary 1 (see `## Formalization Notes`), and fixed-$n$ first-moment Markov confidence
  intervals with monotonically shrinking widths (Theorem 3).
- **Order of MCMC bias and polynomial ergodicity (Section 4)**: Construction and analysis of the
  countable-state Markov chain on $\mathbb{N}$ whose bias has exact order $\Theta(n^{-1/2})$ — so
  the bias is $O(1/\sqrt{n})$ but neither $o(1/\sqrt{n})$ nor $O(1/n)$ — while being polynomially
  ergodic of order $m = 1/2$ and no order $m > 1/2$ (Example 1), proof that polynomial ergodicity
  of any order $m > 1/2$ ensures $|\mathrm{Bias}(e_n)| = o(n^{-1/2})$ for bounded measurable
  functionals (Theorem 4), and the explicit $n = 100$ numerical confidence interval from the
  Section 4 remark.
- **Continuous-state-space non-vacuity witness**: An atomless, temporally correlated Markov chain
  on $\mathbb{R}$ (`lazyUnitRefreshKernel` with invariant law Lebesgue measure on $[0, 1]$ and
  positive lag-1 autocovariance $\frac{1}{8}$) simultaneously inhabits the hypotheses of Theorems
  1–5 and the amended Corollary 1.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Contents |
|:--- |:--- |:--- |
| Sections 2, 4, 5 (standing setup & definitions) | `Papers/arxiv_2012_02816/Defs.lean` | `mcmcEstimator`, `mcmcBurnInEstimator`, `mcmcBias`, `mul_evariance_le_ofReal_sq_iff`, `IsErgodicMarkovChain`, `IsPolynomiallyErgodic`, `probTvDist_markovChainLaw_le` |
| Section 2 (Theorem 1 & 95% example) and Section 5 (Theorem 5) | `Papers/arxiv_2012_02816/Asymptotic.lean` | `ae_liminf_measureReal_mcmcEstimator_nonstationary_ci_ge`, `liminf_measureReal_mcmcEstimator_stationary_asymp_ci_ge`, `ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge`, `ae_liminf_measureReal_mcmcEstimator_ninetyFive_ci_ge`, `exists_continuous_correlated_mcmc_witness` |
| Section 3 (Theorem 2, Corollary 1, Theorem 3) | `Papers/arxiv_2012_02816/NonAsymptotic.lean` | `theorem2Delta`, `theorem2HalfWidth`, `measureReal_mcmcEstimator_theorem2_ci_ge`, `measureReal_mcmcEstimator_stationary_ci_ge`, `measureReal_mcmcBurnInEstimator_ci_ge`, `corollary1_after_n_steps_counterexample`, `measureReal_mcmcEstimator_l1_ci_ge`, `antitone_and_tendsto_l1_ci_halfWidth` |
| Section 4 (Example 1, Definition, Theorem 4, Remark) | `Papers/arxiv_2012_02816/BiasOrder.lean` | `example1Kernel`, `example1Obs`, `pow_example1Kernel_one`, `tendsto_probTvDist_pow_example1Kernel_comp`, `isPolynomiallyErgodic_example1Kernel_half`, `not_isPolynomiallyErgodic_example1Kernel_of_gt_half`, `one_div_sqrt_succ_le_mcmcBias_example1`, `mcmcBias_example1_le_two_div_sqrt`, `isBigO_mcmcBias_example1_inv_sqrt`, `not_isLittleO_mcmcBias_example1_inv_sqrt`, `not_isBigO_mcmcBias_example1_inv_nat`, `abs_mcmcBias_le_of_probTvDist_rpow_bound`, `isLittleO_abs_mcmcBias_of_isPolynomiallyErgodic`, `measureReal_mcmcEstimator_remark_hundred_ge` |
| Paper umbrella | `Papers/arxiv_2012_02816.lean` | Re-exports `Defs`, `NonAsymptotic`, `BiasOrder`, and `Asymptotic` |
