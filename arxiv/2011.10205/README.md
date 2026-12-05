# Virtues of Patience in Strategic Queuing Systems (`arxiv-2011.10205`)

Complete Lean 4 formalization of Jason Gaitonde and Éva Tardos, *Virtues of Patience in Strategic
Queuing Systems* (`arXiv:2011.10205v1`). Every definition, lemma, proposition, theorem, corollary,
and example in the compiled source paper is formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Virtues of Patience in Strategic Queuing Systems*
- **Author(s)**: Jason Gaitonde, Eva Tardos
- **Copyright**: Copyright © 2020 Jason Gaitonde, Eva Tardos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10205 (`arXiv:2011.10205v1`); arXiv cs.GT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom footprint:** Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only across
  all modules in `Papers/arxiv-2011.10205/` and the reusable probability leaves added in
  `PaperLib/Probability/`.
- **Refinements documented:** Five statements in `arXiv:2011.10205v1` require minor hypothesis or
  statement refinements to hold as stated under the paper's standing assumptions; each has both a
  verified counterexample on genuine domain objects and the sharp repaired theorem under
  [Formalization Notes](#formalization-notes).

## Formalization Notes

1. **Section 3.2, Lemma 3.2 (`main.tex:402-422`, `arXiv:2011.10205v1`):**
   The lemma states that if two minimizing subsets $S, S' \subseteq [n] \setminus U_{k-1}$ at step
   $k$ are disjoint, then queues in $S$ and $S'$ send packets to disjoint subsets of servers,
   deduced from $f(S' \mid S \cup U_{k-1}) = f(S' \mid U_{k-1})$. That equality characterizes
   disjoint server support across servers with strictly positive priority-discounted service rate
   $\mu_j \prod_{i \in U_{k-1}} (1 - p_{ij}) > 0$; when a higher-priority queue in $U_{k-1}$
   sends probability mass $1$ to a server $j$, queues in $S$ and $S'$ may both assign positive mass
   to server $j$. Counterexample on a valid centrally feasible $3$-queue, $3$-server system with
   strictly positive server rates $\mu = (1, 1, 1/4)$:
   `Papers.arxiv_2011_10205.exists_disjoint_minimizers_overlapping_zero_discounted_server`
   (`RateProperties.lean`). Sharp repaired statement:
   `Papers.arxiv_2011_10205.IsRatioMinimizer.disjoint_server_support` (`RateProperties.lean`).

2. **Section 4, Proposition 4.2 and Appendix C, Proposition C.1 and Lemma C.1 (`main.tex:584-597,1022-1049`, `arXiv:2011.10205v1`):**
   Both results state window maximum-age upper bounds using the group clearance ratio $f_s$ on the
   algorithm's groups $S_s$, relying on $f(I \mid U_{s-1}) \ge f_s$ for every nonempty
   $I \subseteq [n] \setminus U_{s-1}$. When the truncated algorithm (`algGroups`) halts early
   because every remaining subset has clearance ratio at least $1$, it lumps the remaining queues
   into one terminal group whose aggregate clearance ratio can strictly exceed
   $\min_{\emptyset \ne I \subseteq [n] \setminus U_{s-1}} f(I \mid U_{s-1})$, causing the upper
   bound $(1 - (1 - \epsilon) f_s) w$ to fail with non-vanishing probability. Counterexample on a
   valid centrally feasible $2$-queue, $2$-server system with $\mu = (1, 4/5)$ and
   $\lambda = (7/10, 1/10)$ (lumped ratio $9/4$ vs. minimum clearance ratio $8/7$):
   `Papers.arxiv_2011_10205.exists_algGroups_terminal_lumping_upperbound_counterexample`
   (`WindowBounds.lean`). Sharp repaired statements:
   `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound`,
   `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_minClearRatio`, and
   `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_algGroups_of_lt_one`
   (`WindowBounds.lean`).

3. **Section 4, Theorem 4.4 and Appendix C, Theorem C.3 (`main.tex:756-759,1350-1361`, `arXiv:2011.10205v1`):**
   The theorem asserts strong stability for each queue in a group $S_k$ output by the algorithm
   whenever $f_k > 1$. Under early termination (`algGroups`), the lumped terminal set can have
   aggregate clearance ratio $f_k > 1$ while containing a critical sub-queue of clearance ratio
   $1$ whose second age moment is unbounded. Counterexample on a valid centrally feasible
   $2$-queue, $2$-server system with $\mu = (1, 1/2)$ and $\lambda = (1/2, 1/4)$ where
   `algGroups` outputs `[Finset.univ]` with ratio $2 > 1$:
   `Papers.arxiv_2011_10205.exists_algGroups_terminal_lumping_not_stronglyStable`
   (`Convergence.lean`). Sharp repaired statements on `fullGroups`:
   `Papers.arxiv_2011_10205.isStronglyStable_of_fullGroups_one_lt`,
   `Papers.arxiv_2011_10205.isStronglyStable_mem_fullGroups_of_one_lt`, and
   `Papers.arxiv_2011_10205.isQueueStronglyStable_of_one_lt_minClearRatio`
   (`Convergence.lean`).

4. **Appendix A, Lemma A.2 (Azuma–Hoeffding Lemma, `main.tex:914-925`, `arXiv:2011.10205v1`):**
   The denominator in the printed tail bound omits the square on $\|B_k - A_k\|_\infty$, writing
   $\sum_{k=1}^n \|B_k - A_k\|_\infty$ instead of $\sum_{k=1}^n \|B_k - A_k\|_\infty^2$.
   Counterexample on fair-coin `Bool`:
   `Papers.arxiv_2011_10205.exists_martingale_diff_violating_unsquared_azuma`
   (`ProbabilityTools.lean`). Repaired statement:
   `Papers.arxiv_2011_10205.azuma_hoeffding_predictable` (`ProbabilityTools.lean`).

5. **Appendix A, Theorem A.2 (Pemantle–Rosenthal Theorem, `main.tex:956-973`, `arXiv:2011.10205v1`):**
   The restated theorem omits an initial-state condition on $X_0$ (or $X_1$): without controlling
   $\mathbb{E}[X_0^p]$, the $r$-th moment can be made arbitrarily large or infinite at every step
   while satisfying both negative-drift and conditional $p$-th increment-moment hypotheses.
   Counterexamples:
   `Papers.arxiv_2011_10205.exists_neg_drift_unbounded_without_init_control` and
   `Papers.arxiv_2011_10205.exists_neg_drift_infinite_moment_all_steps`
   (`ProbabilityTools.lean`). Repaired statement:
   `Papers.arxiv_2011_10205.pemantle_rosenthal_uniform_moment` (`ProbabilityTools.lean`, proved
   from `PaperLib.Probability.Martingale.NegativeDriftMoments`).

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2011_10205` across the modules in
`Papers/arxiv_2011_10205/`:

| Module | Contents | Paper Reference |
| --- | --- | --- |
| `Defs.lean` | Mediant inequalities, simplex strategy profiles, centralized feasibility, discounted service, bottleneck partitions (`fullGroups`, `algGroups`), `patientRate`, Nash equilibria, and PoA definitions | Section 2, Section 3.1, Fact 2.1 |
| `RateProperties.lean` | Fractional decomposition, submodularity of expected clearances, closure and disjoint server support of minimizers, strict monotonicity of group rates, joint continuity of `patientRate` | Section 3.2 (Fact 3.1, Lemmas 3.1–3.3, Theorem 3.1) |
| `Equilibria.lean` | Quasiconvexity along simplex lines, convexity and compactness of best-response sets, pure Nash equilibrium existence via Kakutani's fixed-point theorem, Example 1.1 | Section 1.1 (Example 1.1), Section 3.3 (Lemma 3.4, Corollary 3.2, Theorem 3.3) |
| `QueuingModel.lean` | Deferred-decisions sample space `QueueSampleSpace`, product measure `queueMeasure`, filtration `queueFiltration`, `queueTimestamp`, `queueAge`, stability and strong stability, conditional clearance bounds | Section 2.1 (Definition 2.1) |
| `ProbabilityTools.lean` | First Borel–Cantelli, predictable Azuma–Hoeffding, Witt shifted-geometric concentration, uniform maximal shifted-geometric bounds, Pemantle–Rosenthal uniform moment bounds | Appendix A (Lemmas A.1–A.3, Proposition A.1, Theorem A.2) |
| `LevelPartition.lean` | Pairwise mass-shift marginal clearance criterion, level-block partition of maximally tight subsets, and the 4-queue, 3-server equilibrium witness | Section 5 (Proposition 5.3, Figure 1) |
| `PriceOfAnarchy.lean` | Equilibrium clearance-ratio lower bound, stability under `e / (e - 1)` capacity slack, symmetric uniform Nash tightness, and exact global price of anarchy `e / (e - 1)` | Section 5 (Theorem 5.1, Corollary 5.2) |
| `WindowDecrease.lean` | General adapted window age-decrease engine under stretched-exponential block-clearance and gap tails | Appendix C (Lemma C.1) |
| `WindowBounds.lean` | Inductive window maximum-age upper bounds for `fullGroups` and non-terminal `algGroups`, plus terminal-lumping counterexample | Section 4 (Proposition 4.2), Appendix C (Proposition C.1, Lemma C.1) |
| `WindowLowerBounds.lean` | Uniform overshoot moment bounds and separated weighted-sum age lower bounds for `S_1` and lower groups `S_{s+1}` | Section 4 (Proposition 4.3), Appendix C (Proposition C.2) |
| `AdaptedQueuing.lean` | General `EnvSampleSpace` and `IsAdaptedQueuingSystem` interface, filtration measurability, conditional independence, and memoryless geometric overshoot bounds | Section 2.1 |
| `AdaptedDrift.lean` | Adapted gap lower tails and Pemantle–Rosenthal strong-stability wrapper from stretched-exponential window tails | Section 2.1, Appendix C |
| `CriticalDrift.lean` | Impossibility of bounded `L²` queue ages under critical conditional clearance rates `E[∑_{i ∈ K} W_{s,i} | ℱ_s] ≤ λ(K)` | Section 2.1, Section 4 |
| `FeasibilityAndLearning.lean` | Centralized feasibility equivalence (sufficiency via deterministic oldest-first scheduling, necessity for arbitrary adapted policies) | Section 2.1 (Theorem 2.1) |
| `NoRegretLearning.lean` | Adaptive window no-regret strong stability (`HasWindowNoRegret`, unconditional stochastic witness, Theorem 2.2) under factor-of-2 capacity slack | Section 2.1 (Theorem 2.2) |
| `Convergence.lean` | Almost sure asymptotic convergence `T_t^i / t → r_i(p)`, pathwise/deterministic Nash equivalence, Example 1.1 game stability, pathwise PoA bridge and stability under `e / (e - 1)` slack, and strong stability for supercritical bottleneck groups | Section 1.1 (Example 1.1, Theorems 1.1–1.2), Section 2.2, Section 4 (Theorems 4.1 and 4.4), Section 5 (Corollary 5.2), Appendix C (Theorem C.3) |

Reusable probability foundations extracted during this formalization live in:
- `PaperLib/Probability/Distributions/ShiftedGeometricTail.lean` (shifted geometric measure on `ℕ`, Witt 2013 tail bounds, Etemadi maximal inequality, and uniform maximal shifted-geometric concentration)
- `PaperLib/Probability/Martingale/NegativeDriftMoments.lean` (Pemantle–Rosenthal 1999 uniform `L^r` moment bounds under negative drift)

## Key Theorems

- **Almost sure asymptotic convergence** (`Convergence.lean`):
  `Papers.arxiv_2011_10205.tendsto_queueAge_div_patientRate_ae` (Section 4, Theorem 4.1)
- **Continuity and pure Nash equilibrium existence** (`RateProperties.lean`, `Equilibria.lean`, `Convergence.lean`):
  `Papers.arxiv_2011_10205.continuous_patientRate`,
  `Papers.arxiv_2011_10205.IsValidSystemParams.exists_isPatientRateNash`,
  `Papers.arxiv_2011_10205.IsValidSystemParams.exists_isPatientGameNash`
- **Price of anarchy `e / (e - 1)` and equilibrium stability** (`PriceOfAnarchy.lean`, `Convergence.lean`):
  `Papers.arxiv_2011_10205.clearRatio_nextBottleneckSet_ge_ebound1RHS`,
  `Papers.arxiv_2011_10205.isQueueStable_of_isPatientGameNash_of_e_majorizes_le`,
  `Papers.arxiv_2011_10205.patientQueuingPoA_eq`,
  `Papers.arxiv_2011_10205.patientQueuingGamePoA_eq`
- **Strong stability for supercritical bottleneck groups** (`Convergence.lean`):
  `Papers.arxiv_2011_10205.isStronglyStable_of_fullGroups_one_lt`,
  `Papers.arxiv_2011_10205.isQueueStronglyStable_of_one_lt_minClearRatio`
- **Centralized feasibility and adaptive no-regret learning** (`FeasibilityAndLearning.lean`, `NoRegretLearning.lean`):
  `Papers.arxiv_2011_10205.isCentrallyFeasible_iff_exists_stronglyStable_envPolicy`,
  `Papers.arxiv_2011_10205.exists_nontrivial_hasWindowNoRegret_witness`,
  `Papers.arxiv_2011_10205.isStronglyStableProcess_of_hasWindowNoRegret_of_two_majorizes`
