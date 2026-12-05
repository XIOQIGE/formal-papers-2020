# Kingman's model with random mutation probabilities: convergence and condensation I (`arXiv:2001.07033v1`)

## Source & Attribution

- **Title**: *Kingman's model with random mutation probabilities: convergence and condensation I*
- **Author(s)**: Linglong Yuan
- **Copyright**: Copyright © 2020 Linglong Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.07033 (`arXiv:2001.07033v1`); arXiv math.PR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, constructions, intermediate lemmas, propositions, theorems, corollaries, remarks, and examples in Linglong Yuan, *Kingman's model with random mutation probabilities: convergence and condensation I* (`arXiv:2001.07033v1`, 2020-01-20), inside `namespace Papers.arxiv_2001_07033`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Basic.lean`](Papers/arxiv_2001_07033/Basic.lean): Fitness space `[0, 1]`, size-biased transform, deterministic Kingman step, power-tilted mutant measures, forward recursion (`Eq. (1)`, `Eq. (2)`, `Eq. (3)`), cumulative distribution function, upper truncation, random forward process (`Eq. (5)`), invariant measures, and Bose–Einstein condensation predicate.
- [`MeasureOrder.lean`](Papers/arxiv_2001_07033/MeasureOrder.lean): Componentwise orderings `u ≤_a v` and `u ≤_{a-} v`, first-order stochastic dominance, distributional couplings, total variation monotonicity (`Section 4.1–4.2`), and mean-fitness bounds (`Lemma 4`).
- [`ForwardDecomposition.lean`](Papers/arxiv_2001_07033/ForwardDecomposition.lean): Initial/mutant decomposition `P_n = \mathcal{M}_n + \mathcal{W}_n` (`Eq. (12)`), comparison estimates (`Eq. (36)`), stationarity and `Lemma 3` wrappers under invariant laws, and Lévy–Prokhorov weak-convergence tools (`Section 4.2, 4.6, 4.7`).
- [`BackwardSequence.lean`](Papers/arxiv_2001_07033/BackwardSequence.lean): Quenched backward recursion, limiting distribution `\mathcal{I}_{j,h}`, and support properties (`Lemma 1`, `Remark 8`).
- [`QuenchedExpansion.lean`](Papers/arxiv_2001_07033/QuenchedExpansion.lean): Exact series expansion for `\mathcal{I}_{j,h}` and atom mass at `h` (`Proposition 1`, `Eq. (25)`–`Eq. (33)`).
- [`QuenchedComparison.lean`](Papers/arxiv_2001_07033/QuenchedComparison.lean): Monotonicity and strict comparison of quenched limits across `S_Q ≤ h < h' ≤ 1` (`Corollary 1`).
- [`ErgodicStationary.lean`](Papers/arxiv_2001_07033/ErgodicStationary.lean): Stationarity, ergodicity, zero–one atom dichotomy, and backward/forward identity in law (`Lemma 2`, `Corollary 2`, `Remark 10`, `Corollary 3`, `Remark 11`).
- [`UpperBoundedExpectation.lean`](Papers/arxiv_2001_07033/UpperBoundedExpectation.lean): Extended-real expectation `\mathbb{E}[X] ∈ [-∞, ∞)` for random variables bounded above (`Section 4.4.2`).
- [`LogRatioBounds.lean`](Papers/arxiv_2001_07033/LogRatioBounds.lean): Logarithmic ratio identities and moment bounds for `\ln(h(1 - \beta_1)/m(\mathcal{I}_{0,h}))` (`Corollary 4` parts 1–3).
- [`SupSupportLogRatio.lean`](Papers/arxiv_2001_07033/SupSupportLogRatio.lean): Logarithmic ratio expectation at `h = S_Q` and the non-positive regime (`Corollary 4` part 4, `Remark 12`).
- [`CriticalAndInvariant.lean`](Papers/arxiv_2001_07033/CriticalAndInvariant.lean): Condensation phase transition criterion (`Theorem 3`, `Remark 3`) and lower bound `S_\nu ≥ S_Q` for invariant measures (`Lemma 3`).
- [`DeterministicKingman.lean`](Papers/arxiv_2001_07033/DeterministicKingman.lean): Fixed-mutation Kingman operator monotonicity, invariant measures, and non-condensation regimes (`Theorem 1`, `Appendix A`).
- [`KingmanEquilibrium.lean`](Papers/arxiv_2001_07033/KingmanEquilibrium.lean): Equilibrium measure `\mu^*` and critical threshold in the deterministic model (`Theorem 1`).
- [`KingmanSubcriticalConvergence.lean`](Papers/arxiv_2001_07033/KingmanSubcriticalConvergence.lean): Total-variation convergence to `\mu^*` in the deterministic non-condensation regime (`Theorem 1`-1).
- [`KingmanSupercriticalConvergence.lean`](Papers/arxiv_2001_07033/KingmanSupercriticalConvergence.lean): Weak convergence and condensation in the deterministic supercritical regime (`Theorem 1`-2).
- [`InvariantUniqueness.lean`](Papers/arxiv_2001_07033/InvariantUniqueness.lean): Uniqueness in law of invariant measures with fixed essential supremum (`Corollary 5`).
- [`RandomWeakConvergenceCases.lean`](Papers/arxiv_2001_07033/RandomWeakConvergenceCases.lean): Weak convergence `P_n \Rightarrow \mathcal{I}_{0,h}` when `\mathbb{P}(\mathcal{I}_{0,h}(\{h\}) = 0) = 1` or `\mathbb{P}(P_0(\{h\}) > 0) = 1` (`Theorem 2` Cases 2 and 3).
- [`TruncationMonotonicity.lean`](Papers/arxiv_2001_07033/TruncationMonotonicity.lean): Upper-truncation coupling, invariance of `\mathcal{I}_{0,h}`, and almost-sure continuity of `m(\mathcal{I}_{0,h_k})` (`Section 4.7`).
- [`RandomWeakConvergence.lean`](Papers/arxiv_2001_07033/RandomWeakConvergence.lean): Full weak convergence `P_n \Rightarrow \mathcal{I}_{0,h}` and distributional invariance in `P_0` (`Theorem 2`, `Section 2.3`, `Section 4.7`).
- [`BoundaryCases.lean`](Papers/arxiv_2001_07033/BoundaryCases.lean): Weak convergence in the boundary case `Q = \delta_0` (`Section 2.3`) and support dichotomy of `\mathcal{I}_{0,h}` (`Remark 2`).
- [`CompoundInvariant.lean`](Papers/arxiv_2001_07033/CompoundInvariant.lean): Characterization of invariant measures with deterministic essential supremum (`Lemma 6`) and ergodic/compound decomposition of general invariant measures (`Theorem 4`).
- [`Example1.lean`](Papers/arxiv_2001_07033/Example1.lean): Two-point mutation law `Q = \delta_c`, distributional fixed-point equation, condensation criterion, and uniqueness (`Example 1`).
- [`Errata.lean`](Papers/arxiv_2001_07033/Errata.lean): Formalized counterexamples to `Lemma 5` and the unqualified statement of `Corollary 1` (see `## Formalization Notes` below).

## Formalization Notes

This section documents mathematical boundary refinements made during formalization of Linglong Yuan, *Kingman's model with random mutation probabilities: convergence and condensation I* (`arXiv:2001.07033v1`, 2020-01-20), together with formalized counterexamples in [`Errata.lean`](Papers/arxiv_2001_07033/Errata.lean) and sharp repaired statements in [`Basic.lean`](Papers/arxiv_2001_07033/Basic.lean), [`QuenchedComparison.lean`](Papers/arxiv_2001_07033/QuenchedComparison.lean), [`SupSupportLogRatio.lean`](Papers/arxiv_2001_07033/SupSupportLogRatio.lean), [`CriticalAndInvariant.lean`](Papers/arxiv_2001_07033/CriticalAndInvariant.lean), [`ForwardDecomposition.lean`](Papers/arxiv_2001_07033/ForwardDecomposition.lean), [`InvariantUniqueness.lean`](Papers/arxiv_2001_07033/InvariantUniqueness.lean), and [`CompoundInvariant.lean`](Papers/arxiv_2001_07033/CompoundInvariant.lean).

### 1. Section 4.8, Lemma 5 (Weak continuity of `S_{(\cdot)}`) (`main.tex:986`)

- **Statement**: Lemma 5 states that the essential-supremum functional $S_{(\cdot)} : \mathcal{M}_1([0, 1]) \to [0, 1]$ (`supSupport`) is continuous with respect to the topology of weak convergence on $\mathcal{M}_1([0, 1])$.
- **Note**: `supSupport` is lower semicontinuous with respect to weak convergence, and hence Borel measurable, which is all that the proof of Theorem 4 requires. However, `supSupport` fails to be upper semicontinuous or continuous: for the sequence
  $$u_n = \Bigl(1 - \frac{1}{n + 2}\Bigr)\delta_0 + \frac{1}{n + 2}\delta_1,$$
  $u_n \to \delta_0$ weakly as $n \to \infty$ (in total variation and Lévy–Prokhorov distance), whereas $S_{u_n} = 1$ for every $n \in \mathbb{N}$ while $S_{\delta_0} = 0$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2001_07033.not_continuous_supSupport` in [`Errata.lean`](Papers/arxiv_2001_07033/Errata.lean).
  - Repaired statements: `Papers.arxiv_2001_07033.lowerSemicontinuous_supSupport` and `Papers.arxiv_2001_07033.measurable_supSupport` in [`Basic.lean`](Papers/arxiv_2001_07033/Basic.lean).

### 2. Section 4.3.1, Corollary 1 (Comparison of top-atom masses across $S_Q \le h < h' \le 1$) (`main.tex:530`)

- **Statement**: For $S_Q \le h < h' \le 1$, Corollary 1 asserts that $\mathcal{G}_j(h) \le \mathcal{G}_j'(h')$ for every $j \ge 0$, and that strict inequality $\mathcal{G}_j(h) < \mathcal{G}_j'(h')$ holds whenever $\mathcal{G}_0'(h') > 0$.
- **Boundary conditions**:
  1. **Boundary atom at $h = S_Q$**: When $h = S_Q < h'$, if $Q(\{S_Q\}) > 0$ and $\mathcal{G}_0'(h') = 0$ (for example, $Q = \delta_{1/2}$, $h = 1/2$, $h' = 1$, and $b_m = 3/4$ for all $m \ge 1$), then $\mathcal{G}_0(1/2) \ge Q(\{1/2\}) = 1 > 0 = \mathcal{G}_0'(1)$, violating $\mathcal{G}_0(h) \le \mathcal{G}_0'(h')$. Unconditionally, $\mathcal{G}_j' \le_{h-} \mathcal{G}_j$ and $G_{j,h} \le G_{j,h'} = \mathcal{G}_j'(h')$ hold for all $S_Q \le h < h'$, so $\mathcal{G}_j(h) \le \mathcal{G}_j'(h')$ holds whenever $Q(\{h\}) = 0$ (in particular, for every $h \in (S_Q, h']$).
  2. **Degenerate tail mutation sequence**: Even when $Q(\{h\}) = 0$ and $\mathcal{G}_0'(h') > 0$, if $b_m = 0$ for all $m \ge j + 2$ (for example, $Q = \delta_{1/4}$, $h = 1/2$, $h' = 1$, and $b_m = 0$ for all $m$), then $\mathcal{G}_0 = \delta_{1/2}$ and $\mathcal{G}_0' = \delta_1$, giving $\mathcal{G}_0(1/2) = 1 = \mathcal{G}_0'(1)$. Strict inequality $\mathcal{G}_j(h) < \mathcal{G}_j'(h')$ requires the additional condition $\exists m,\; b_{m+j+2} > 0$ (equivalently, $\mathcal{G}_{j+1}'([0, h)) > 0$).
- **Lean declarations**:
  - Counterexamples: `Papers.arxiv_2001_07033.not_quenchedLimit_singleton_le_at_supSupport` and `Papers.arxiv_2001_07033.not_quenchedLimit_singleton_lt_of_zero_mutation` in [`Errata.lean`](Papers/arxiv_2001_07033/Errata.lean).
  - Repaired statements: `Papers.arxiv_2001_07033.quenchedMass_le_of_lt`, `Papers.arxiv_2001_07033.quenchedLimit_singleton_le_of_lt`, and `Papers.arxiv_2001_07033.quenchedLimit_singleton_strict_lt_of_pos` in [`QuenchedComparison.lean`](Papers/arxiv_2001_07033/QuenchedComparison.lean).

### 3. Section 4.4.2, Corollary 4 Part 4 (Strict negativity at $h = S_Q$ when $Q(\{S_Q\}) > 0$) (`main.tex:693`)

- **Statement**: Corollary 4 part 4 asserts that if $h = S_Q$ and $Q(\{S_Q\}) > 0$, then $\mathbb{E}[\ln(S_Q(1 - \beta)/\int y\,\mathcal{I}(dy))] < 0$ and $I = 0$ almost surely.
- **Note**: Under the degenerate mutation law $\mathcal{L} = \delta_0$ ($\beta = 0$ almost surely), no mutation occurs: $\mathcal{I}_Q = \delta_{S_Q}$ almost surely, $I = 1$, and the log-ratio expectation is $0$ rather than strictly negative. Adding the non-degeneracy hypothesis $\mathcal{L} \neq \delta_0$ (`hℒ0 : ℒ ≠ diracLaw 0`) restores both conclusions. Meanwhile, the weak bound in Remark 12 (`expectation_scaledLog_supSupport_nonpos`, $\le 0$) holds unconditionally across all $\mathcal{L}$.
- **Lean declaration**: `Papers.arxiv_2001_07033.expectation_scaledLog_neg_of_atom_supSupport` in [`SupSupportLogRatio.lean`](Papers/arxiv_2001_07033/SupSupportLogRatio.lean).

### 4. Section 4.6, Lemma 3 (Mean fitness and log-ratio bounds for invariant measures) (`main.tex:834`)

- **Statement**: Lemma 3 asserts that every invariant measure $\nu$ satisfies $\int y\,Q(dy) \le \mathbb{E}[\int y\,\nu(dy)] \le 1$ and $\mathbb{E}[\ln((1 - \beta)/\int y\,\nu(dy))] \in [-\infty, -\ln \int y\,Q(dy)]$.
- **Note**: The source proof divides through by $\mathbb{E}[\beta]$ (`main.tex:841-844`), implicitly assuming $\mathcal{L} \neq \delta_0$. When $\mathcal{L} = \delta_0$, every deterministic Dirac law $\nu = \delta_a$ with $0 < a < \int y\,Q(dy)$ is invariant yet satisfies $\mathbb{E}[\int y\,\nu(dy)] = a < \int y\,Q(dy)$ and $\mathbb{E}[\ln((1 - \beta)/\int y\,\nu(dy))] = -\ln a > -\ln \int y\,Q(dy)$. The Lean theorems explicitly state `hℒ0 : ℒ ≠ diracLaw 0` (equivalently $\mathbb{E}[\beta] > 0$).
- **Lean declarations**: `Papers.arxiv_2001_07033.meanFitness_invariantMeasure_bounds` and `Papers.arxiv_2001_07033.expectation_log_ratio_invariantMeasure_bounds` in [`CriticalAndInvariant.lean`](Papers/arxiv_2001_07033/CriticalAndInvariant.lean) (and wrappers in [`ForwardDecomposition.lean`](Papers/arxiv_2001_07033/ForwardDecomposition.lean)).

### 5. Section 4.6, Corollary 5 (Uniqueness of invariant measures supported on $[0, S_Q]$) (`main.tex:848`)

- **Statement**: Corollary 5 asserts that $\mathcal{I}_Q$ is the unique (in distribution) invariant measure supported on $[0, S_Q]$.
- **Note**: When $\mathcal{L} = \delta_0$, any probability measure supported on $[0, S_Q]$—in particular every $\delta_a$ with $0 \le a \le S_Q$—is invariant, so uniqueness fails if $S_Q > 0$. Requiring $\mathcal{L} \neq \delta_0$ (`hℒ0 : ℒ ≠ diracLaw 0`) ensures $S_\nu = S_Q$ almost surely via Lemma 3 and yields distributional uniqueness.
- **Lean declaration**: `Papers.arxiv_2001_07033.unique_invariantMeasure_on_Iic_supSupport` in [`InvariantUniqueness.lean`](Papers/arxiv_2001_07033/InvariantUniqueness.lean).

### 6. Section 3.3, Theorem 4 (Compoundness of invariant measures) (`main.tex:397`)

- **Statement**: Theorem 4 asserts that for every invariant measure $\nu$, the conditional distribution $(\nu \mid S_\nu)$ equals the law of $\mathcal{I}_{0, S_\nu}$ almost surely and satisfies $S_\nu \ge S_Q$ almost surely.
- **Note**: When $\mathcal{L} = \delta_0$, any deterministic Dirac measure $\nu = \delta_a$ with $0 < a < S_Q$ is invariant with $S_\nu = a < S_Q$, whereas $\mathcal{I}_{0, h}$ requires $h \ge S_Q$. Adding $\mathcal{L} \neq \delta_0$ (`hℒ0 : ℒ ≠ diracLaw 0`) excludes this degenerate regime so that $S_\nu \in [S_Q, 1]$ almost surely and the compound decomposition holds.
- **Lean declaration**: `Papers.arxiv_2001_07033.compoundness_invariantMeasure` in [`CompoundInvariant.lean`](Papers/arxiv_2001_07033/CompoundInvariant.lean).
