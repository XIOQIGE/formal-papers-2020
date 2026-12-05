# Learning to Predict Synchronization of Coupled Oscillators on Randomly Generated Graphs

Lean 4 formalization of the mathematical definitions, lemmas, quantitative formulas, dynamical
sharpness results, and counterexamples in:

- Hardeep Bassi, Richard P. Yim, Joshua Vendrow, Rohith Koduluka, Cherlin Zhu, and Hanbaek Lyu,
  *"Learning to predict synchronization of coupled oscillators on randomly generated graphs"*,
  `arXiv:2012.14048` (`arXiv:2012.14048v2`, `math.DS`, 2020, revised 2022-08-23),
  https://arxiv.org/abs/2012.14048.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled source of Hardeep Bassi,
Richard P. Yim, Joshua Vendrow, Rohith Koduluka, Cherlin Zhu, and Hanbaek Lyu, *"Learning to
predict synchronization of coupled oscillators on randomly generated graphs"*,
`arXiv:2012.14048v2` (`arxiv.tex`), together with compiling counterexamples and the amended
statements proved in `Papers/arxiv_2012_14048/` under standard Lean axioms.

---

### 1. Converse of the Greenberg–Hastings Synchronization Remark (SI, `arxiv.tex` line 731)

- **Source location**: Supplementary Information, "Three models for coupled oscillators",
  immediately after eq. (4) (`arxiv.tex`, line 731):
  > *"For GHM, note that $X_s$ is synchronized if and only if $X_t \equiv 0$ for all
  > $t \ge s + \kappa$."*
- **Mathematical issue**: The forward implication holds (`ghmTrajectory_eq_zero_of_isSynchronized`
  and `ghmTrajectory_eq_zero_of_isSynchronized_add_kappa`), because any constant coloring advances
  uniformly to $0$ within at most $\kappa - 1$ steps and $0$ is absorbing for $\kappa \ge 2$. The
  converse implication fails at any fixed time $s$ whenever $\kappa \ge 3$ and $|V| \ge 2$: a
  non-constant configuration containing only rested vertices ($0$) and late-refractory vertices
  (such as $\kappa - 1 \equiv -1 \pmod{\kappa}$) has no excited vertices ($1$), so the refractory
  vertices step to $0$ while the rested vertices remain at $0$, reaching $X_t \equiv 0$ for all
  $t \ge s + 1$ (and hence all $t \ge s + \kappa$) even though $X_s$ is not synchronized.
- **Compiling counterexamples**:
  - `Papers.arxiv_2012_14048.ghm_sync_iff_zero_converse_counterexample` (`GreenbergHastings.lean`):
    on any simple graph $G$ with `[Nontrivial V]` and any $\kappa \ge 3$, $X_0$ assigning $-1$ to
    one vertex and $0$ elsewhere satisfies $\neg\,\mathrm{IsSynchronized}(X_0)$ yet
    $X_t = 0$ for all $t \ge 1$ (and all $t \ge \kappa$).
  - `Papers.arxiv_2012_14048.ghm_sync_iff_zero_converse_counterexample_pathTwo_five`
    (`GreenbergHastings.lean`): on the connected path `SimpleGraph.pathGraph 2` with the paper's
    standing parameter $\kappa = 5$, $X_0 = (4, 0)$ is not synchronized yet $X_t = 0$ for all
    $t \ge 1$ and $t \ge 5$.
- **Formalized statement**: Eventual synchronization is equivalent to eventual all-zero extinction:
  `Papers.arxiv_2012_14048.isEventuallySynchronized_ghmTrajectory_iff_eventually_zero` proves
  that for every graph $G$ and $\kappa \ge 2$, $(X_t)_{t \ge 0}$ is eventually synchronized if and
  only if $\exists t_0,\; \forall t \ge t_0,\; X_t = 0$.

---

### 2. Newman–Watts–Strogatz Shortcut Probability and Non-Neighbor Count (Methods, `arxiv.tex` line 318)

- **Source location**: Methods, "Generating the dynamics datasets" (`arxiv.tex`, line 318):
  > *"Namely, we start from a cycle of $n$ nodes, where each node is connected to its $k$ nearest
  > neighbors. Then we attempt to add a new edge between each initial non-edge $(u,v)$ with
  > probability $p/(n-k-3)$ independently $M$ times. The number of new edges added in this process
  > follows the binomial distribution with $\binom{n}{2} - \frac{nk}{2}$ trials with success
  > probability $\left(1 - \left(1-\frac{p}{n-k-1} \right) \right)^{M}\approx pm/(n-k-1)$."*
- **Mathematical issue**:
  1. In the printed success probability $(1 - (1 - r))^M$ (with $r = p / (n - k - 1)$), the
     exponent $M$ is placed outside the outer parentheses rather than on $(1 - r)$, so the printed
     expression simplifies algebraically to $r^M$ instead of the complement probability
     $1 - (1 - r)^M$ of at least one success in $M$ independent $\mathrm{Bernoulli}(r)$ trials
     as described in the same paragraph (`arxiv.tex`, line 318).
  2. In a $k$-regular initial circulant ring ($k = 2m < n$), each vertex has $n - k - 1$
     non-neighbors rather than $n - k - 3$, so the prose per-pass probability $p / (n - k - 3)$
     differs from the denominator $n - k - 1$ used in the subsequent Binomial formula.
- **Compiling counterexamples**:
  - `Papers.arxiv_2012_14048.nws_printed_prob_eq_pow` and
    `Papers.arxiv_2012_14048.nws_printed_prob_ne_true_prob` (`PredictionAndRandomGraphs.lean`):
    $(1 - (1 - r))^M = r^M < 1 - (1 - r)^M$ for all $r \in (0, 1)$ and $M \ge 2$.
  - `Papers.arxiv_2012_14048.nws_erratum_witness_n15` (`PredictionAndRandomGraphs.lean`):
    concrete dataset parameter specialization $n = 15$, $k = 2$ ($m = 1$), $p = 0.65$, $M = 2$
    giving $(1 - (1 - r))^2 < 1 - (1 - r)^2$.
  - `Papers.arxiv_2012_14048.circulantRingGraph_card_nonNeighbors` and
    `Papers.arxiv_2012_14048.nws_nonNeighbor_denom_ne` (`PredictionAndRandomGraphs.lean`): every
    vertex in `circulantRingGraph n m` ($2m < n$) has $n - 2m - 1$ non-neighbors, and
    $p / (n - 2m - 3) \ne p / (n - 2m - 1)$ whenever $2m + 3 < n$ and $p \ne 0$.
- **Formalized statement**: `Papers.arxiv_2012_14048.nwsExpectedEdges_eq` and
  `Papers.arxiv_2012_14048.nwsExpectedEdges_bounds` prove the exact Binomial expected edge count
  $nm + \frac{n(n - 2m - 1)}{2}\bigl(1 - (1 - \frac{p}{n - 2m - 1})^M\bigr)$ and explicit
  non-asymptotic upper/lower bounds around $nm + \frac{npM}{2}$, while
  `nws_linear_vs_quadratic_diff` records the exact $\frac{n(2m + 1)pM}{2(n - 2m - 1)}$ difference
  between $\frac{n^2 p M}{2(n - 2m - 1)}$ and $\frac{npM}{2}$.

---

### 3. "Ring" vs. "Path" Terminology for GHM Extinction (Figure 3 Caption & SI Heading, `arxiv.tex` lines 289, 752)

- **Source location**: Figure 3 caption (`arxiv.tex`, line 289: *"for the GHM model we
  compare rings (synchronizing) vs complete graphs (non-synchronizing)"*) and the Supplementary
  Information subsection heading (`arxiv.tex`, line 752: *"A simple lemma about Greenberg-Hastings
  model on a ring"*), whereas the subsection text at `arxiv.tex` line 276 and the SI Lemma itself
  at `arxiv.tex` line 755 state the result on a **path** of $n$ nodes.
- **Mathematical issue**: On a ring (`SimpleGraph.cycleGraph N`), the $\kappa$-color
  Greenberg–Hastings model ($\kappa \ge 3$) does **not** always converge to the all-zero
  configuration or synchronize: whenever $\kappa \mid N$ (including the paper's 30-node, 5-color
  setting $N = 30, \kappa = 5$), the rotating wave $X_0(i) = -i \bmod \kappa$ shifts periodically
  around the cycle with period $\kappa$ and never synchronizes, and even on `cycleGraph κ`
  ($\kappa \ge 5$) the open-half-circle initial state $(2, 1, 0, \dots, 0)$ launches a permanent
  non-synchronizing wave.
- **Compiling counterexamples**:
  - `Papers.arxiv_2012_14048.not_isEventuallySynchronized_ghmTrajectory_cycleWaveInit` and
    `Papers.arxiv_2012_14048.ghm_cycleGraph_thirty_five_nonSync`
    (`GreenbergHastingsExtinction.lean`): on the connected 30-node ring `cycleGraph 30` with
    $\kappa = 5$, `ghmCycleWaveInit 5 30` is 5-periodic, nonzero at $t = 35 = 30 + 5$, and never
    synchronizes.
  - `Papers.arxiv_2012_14048.ghm_halfCircle_failure_five` (`GreenbergHastings.lean`): on
    `cycleGraph 5` with $\kappa = 5$, $(2, 1, 0, 0, 0)$ is discrete half-circle concentrated under
    the geometric arc-length open half-circle condition ($2d < \kappa$,
    `isDiscreteHalfCircle_ghmHalfCircleWaveInit`) yet never synchronizes; for the literal
    "$< \kappa/2$ consecutive integers" condition, the same wave family `ghmHalfCircleWaveInit`
    satisfies both conditions and fails to synchronize for all $\kappa \ge 7$
    (`ghmHalfCircleWaveInit_lt_half_consecutive`,
    `not_isEventuallySynchronized_ghmTrajectory_halfCircleWave`).
- **Formalized statement**: Universal finite-time extinction holds on path graphs (and more generally
  all finite acyclic graphs): `Papers.arxiv_2012_14048.ghm_acyclic_extinguishes`,
  `ghm_pathGraph_extinguishes_sharp`, `ghm_pathGraph_extinguishes`, and
  `ghm_pathGraph_thirty_five_extinguishes`.

---

### 4. Unqualified Complete-Graph Kuramoto Synchronization Prose (Methods, `arxiv.tex` line 276)

- **Source location**: Methods, "An illustrative example" (`arxiv.tex`, line 276):
  > *"Namely, it is well-known that coupled Kuramoto oscillators (with identical intrinsic
  > frequencies) on a complete graph will always synchronize..."*
- **Mathematical issue**: Global synchronization on the complete graph $K_n$ ($n \ge 2$) holds for
  *almost all* initial phase configurations (and unconditionally from open half-circle initial
  configurations), not from *every* initial configuration: the uniformly spaced splay configuration
  $\theta_0(j) = 2\pi j / n$ (`Dynamics.kuramotoTwistedCycle n`) has vanishing order parameter
  $R(\theta_0) = 0$ and is an exact stationary equilibrium of both the continuous-time Kuramoto ODE
  and the forward-Euler discretization for every coupling $K$ and step size $h$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2012_14048.kuramoto_top_nonSync_counterexample` and
    `Papers.arxiv_2012_14048.kuramoto_top_thirty_nonSync_counterexample`
    (`ConcentrationAndTopologies.lean`): for every $n \ge 2$ (and specifically $n = 30$, $K = 2$,
    $h = 0.05$), `kuramotoTwistedCycle n` on `(⊤ : SimpleGraph (Fin n))` is fixed for all $t \in
    \mathbb{R}$ and $k \in \mathbb{N}$ and is not synchronized.
- **Amended statements**: Open half-circle initial configurations synchronize unconditionally for
  every coupling $K > 0$ on every finite connected graph under the continuous-time Kuramoto flow
  (`concentrationPrinciple_kuramotoFlow`), and under forward-Euler discretization whenever the
  admissible step-size stability condition $h K \Delta(G) < 1$ holds
  (`concentrationPrinciple_kuramotoEuler`). On `(⊤ : SimpleGraph V)`, the squared order-parameter
  potential $P(\theta) = \frac{1}{2} n^2 R(\theta)^2$ satisfies $\frac{d}{dt} P(\theta(t)) \ge 0$
  for $K \ge 0$ (`hasDerivAt_kuramotoOrderPotential`, `kuramotoOrderPotential_mono`) with global
  maximum $\frac{1}{2}|V|^2$ attained if and only if the configuration is synchronized
  (`kuramotoOrderPotential_eq_half_card_sq_iff`).

## Source & Attribution

- **Title**: *Learning to predict synchronization of coupled oscillators on randomly generated graphs*
- **Author(s)**: Hardeep Bassi, Richard P. Yim, Joshua Vendrow, Rohith Koduluka, Cherlin Zhu, Hanbaek Lyu
- **Copyright**: Copyright © 2020 Hardeep Bassi, Richard P. Yim, Joshua Vendrow, Rohith Koduluka, Cherlin Zhu, Hanbaek Lyu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14048 (`arXiv:2012.14048`, `arXiv:2012.14048v2`, revised 2022-08-23); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

Every theorem in `Papers/arxiv_2012_14048/` and in the companion coupled-oscillator modules
`PaperLib.Dynamics.CoupledOscillator.{PhaseConfig,Firefly,Kuramoto}` is proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` pillars
and zero unproved conjecture or preprint hypotheses.

This formalization covers the mathematical definitions, lemmas, quantitative derivations,
algorithmic decision rules, and counterexamples proved or formulated in the compiled preprint
(`arxiv.tex`):

- Continuous-time and forward-Euler Kuramoto dynamics on `SimpleGraph V` and
  `AddCircle (2 * Real.pi)` (SI eqs. (1)–(2)), $\kappa$-color Firefly Cellular Automata (FCA) and
  centered colorings on `ZMod κ` (SI eq. (3)), and the $\kappa$-color Greenberg–Hastings model
  (GHM, SI eq. (4)), together with absorbing-synchronization indicator convergence as $T \to \infty$
  (Problem Statement, `arxiv.tex` line 159).
- The Concentration Principle on arbitrary finite connected graphs: unconditional asymptotic
  synchronization for continuous-time Kuramoto dynamics ($K > 0$), asymptotic synchronization for
  forward-Euler Kuramoto dynamics under the admissible step-size stability condition
  $h K \Delta(G) < 1$ (`concentrationPrinciple_kuramotoEuler`), finite-time synchronization for
  $\kappa$-color FCA ($\kappa \ge 3$), failure of open half-circle concentration for GHM on cycles,
  and the adjusted GHM concentration rule (Methods, `arxiv.tex` lines 232–238).
- The Supplementary Information main Lemma proving universal finite-time extinction of the
  $\kappa$-color Greenberg–Hastings model ($\kappa \ge 3$) on `pathGraph n` ($n \ge 1$) by
  iteration $n + \kappa$ (sharpened to $n + \kappa - 2$ and generalized to arbitrary finite acyclic
  graphs `G.IsAcyclic`), together with sharpness witnesses at $\kappa = 2$ and $t = n + \kappa - 3$
  (SI, `arxiv.tex` lines 755–761).
- Quantitative analysis of the baseline synchronization predictor — exact expected accuracy
  $\frac{1}{2} + \frac{x\alpha}{2} = x\alpha + \frac{1 - \alpha + (1 - x)\alpha}{2}$, balanced
  specialization $\frac{1}{2} + \frac{x}{4}$, expected recall $\frac{1 + x}{2}$, expected precision
  $\frac{\alpha(1 + x)}{1 + \alpha x} \ge \alpha$, and monotonicity in the observation horizon $r$
  — as well as the Algorithm 1 ensemble subgraph aggregation rule (`arxiv.tex` lines 239–244,
  430–447, 548).
- Exact degree, edge, non-neighbor, non-edge, and Binomial expected edge count formulas for the
  multi-pass Newman–Watts–Strogatz random graph process $\mathrm{NWS}(n, k, p, M)$ built on the
  $k$-nearest-neighbor circulant ring (`SimpleGraph.circulantGraph`), non-asymptotic linear and
  Bonferroni bounds, and exact comparisons with the formulas printed in Methods (`arxiv.tex`
  line 318).
- Illustrative 30-node topology contrasts ($K_{30}$, $C_{30}$, and $P_{30}$ with exact five-feature
  separation), complete-graph Kuramoto order-parameter gradient-flow monotonicity and splay
  equilibria, ring non-synchronizing waves for KM, FCA, and GHM, star-tree degree sharpness
  obstruction `fca_starGraph_nonSync` on `SimpleGraph.starGraph` $K_{1,\kappa}$ ($\Delta(T) = \kappa$),
  partial-observation subgraph non-sufficiency on 600-node connected graphs for Question Q3
  (`arxiv.tex` lines 455, 518, 532), and the GraphLRCN color displacement matrix encoding
  $\Delta(X)$ (SI eq. (5), `arxiv.tex` lines 814–818).

External background theorems merely cited in prose without proof in `arxiv.tex` — notably Lyu's
(2015) sufficiency theorem that $\kappa$-color FCA ($\kappa \in \{3, 4, 5, 6\}$) synchronizes from
every initial coloring on finite trees with $\Delta(T) < \kappa$ (for which this formalization
proves the $\Delta(T) = \kappa$ sharpness obstruction `fca_starGraph_nonSync` and the 30-node ring
non-synchronizing wave `fca_cycleGraph_thirty_five_nonSync`), Gravner–Lyu–Sivakoff's (2018)
3-color conservative-field classification, and Kassabov–Strogatz–Townsend's (2021) dense-graph
almost-everywhere Kuramoto synchronization theorem — as well as empirical simulation tables,
cross-validation accuracy/precision/recall plots for RF/GB/FFNN/LRCN classifiers, and
gradient-boosting Gini feature-importance boxplots (Tables 1–3, Figures 1–8, and SI Figures 1–5)
are outside the formalized theorem scope. Four mathematical discrepancies in the compiled preprint
are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

### Shared Coupled-Oscillator Library (`PaperLib/Dynamics/CoupledOscillator/`)

- `PaperLib/Dynamics/CoupledOscillator/PhaseConfig.lean`: `Dynamics.IsSynchronized`,
  `Dynamics.restrictPhase`, `Dynamics.subgraphPhase`, `Dynamics.IsEventuallySynchronized`,
  `Dynamics.syncIndicator`, `Dynamics.eventuallySyncIndicator`,
  `Dynamics.tendsto_syncIndicator_atTop`, continuous and discrete open half-circle concentration
  (`Dynamics.IsHalfCircleConcentrated`, `Dynamics.IsDiscreteHalfCircle`), and edge displacement
  matrices (`Dynamics.cyclicDist`, `Dynamics.colorDisplacementMatrix`,
  `Dynamics.colorDisplacementZModMatrix`, `Dynamics.circleDisplacementMatrix`).
- `PaperLib/Dynamics/CoupledOscillator/Firefly.lean`: $\kappa$-color Firefly Cellular Automata
  (`Dynamics.fcaBlinkColor`, `Dynamics.fcaIsInhibited`, `Dynamics.fcaStep`,
  `Dynamics.fcaTrajectory`, `Dynamics.fcaCentered`), integer-lift Lyapunov contraction and
  finite-time synchronization on connected graphs under discrete open half-circle concentration
  (`Dynamics.isSynchronized_fcaTrajectory_of_isDiscreteHalfCircle`,
  `Dynamics.isEventuallySynchronized_fcaTrajectory_of_isDiscreteHalfCircle`), and $(\kappa + 1)$-periodic
  non-synchronizing traveling waves on `SimpleGraph.cycleGraph N`.
- `PaperLib/Dynamics/CoupledOscillator/Kuramoto.lean`: graph Kuramoto vector fields, global
  Picard–Lindelöf ODE flows and forward-Euler discretizations on $\mathbb{R}^V$ and
  `AddCircle (2 * Real.pi)` (`Dynamics.kuramotoVectorField`, `Dynamics.IsKuramotoSolution`,
  `Dynamics.kuramotoFlow`, `Dynamics.kuramotoFlowCircle`, `Dynamics.kuramotoEulerTrajectory`,
  `Dynamics.kuramotoEulerTrajectoryCircle`), rotating-frame equivalence, phase conservation,
  continuous-time and forward-Euler half-circle synchronization
  (`Dynamics.kuramotoFlowCircle_halfCircle_sync`,
  `Dynamics.kuramotoEulerTrajectoryCircle_halfCircle_sync`), and twisted/splay equilibria
  `Dynamics.kuramotoTwistedCycle` on $K_n$ and $C_n$.

### Paper Formalization (`Papers/arxiv_2012_14048/`, `namespace Papers.arxiv_2012_14048`)

- `Papers/arxiv_2012_14048.lean`: umbrella module re-exporting all paper modules.
- `Papers/arxiv_2012_14048/GreenbergHastings.lean`: $\kappa$-color Greenberg–Hastings dynamics
  (`ghmIsExcited`, `ghmStep`, `ghmTrajectory`), absorbing quiescence and synchronized extinction
  (`ghmTrajectory_eq_zero_of_isSynchronized`,
  `isEventuallySynchronized_ghmTrajectory_iff_eventually_zero`), converse counterexamples
  (`ghm_sync_iff_zero_converse_counterexample`,
  `ghm_sync_iff_zero_converse_counterexample_pathTwo_five`), and failure of discrete half-circle
  concentration on cycles (`not_isEventuallySynchronized_ghmTrajectory_halfCircleWave`,
  `ghm_halfCircle_failure_five`).
- `Papers/arxiv_2012_14048/GreenbergHastingsExtinction.lean`: non-backtracking excitation walks
  (`exists_nonbacktracking_excitation_walk`), universal finite-time extinction on finite acyclic
  graphs (`ghm_acyclic_extinguishes`) and path graphs (`ghm_pathGraph_extinguishes_sharp`,
  `ghm_pathGraph_extinguishes`, `ghm_pathGraph_thirty_five_extinguishes`), sharpness witnesses at
  $\kappa = 2$ (`ghm_pathGraph_two_kappa_two_oscillates`) and $t = n + \kappa - 3$
  (`ghm_pathGraph_threshold_sharp`), and non-synchronizing periodic waves on complete graphs
  (`ghmTrajectory_top_of_surjective`, `ghm_top_thirty_five_nonSync`) and cycle graphs
  (`ghmTrajectory_cycleWaveInit`, `ghm_cycleGraph_thirty_five_nonSync`).
- `Papers/arxiv_2012_14048/PredictionAndRandomGraphs.lean`: baseline predictor accuracy, recall,
  precision, and horizon monotonicity (`baselineExpectedAccuracy_eq`,
  `baselineExpectedAccuracy_eq_paper_form`, `baselineExpectedAccuracy_balanced`,
  `baselineExpectedRecall_eq`, `baselineExpectedPrecision_eq`,
  `baselineExpectedAccuracy_mono_horizon`); Algorithm 1 ensemble rule (`ensembleScore`,
  `ensemblePredict`, `ensemblePredict_half_eq_one_iff`); and $\mathrm{NWS}(n, k, p, M)$ circulant
  ring bridge (`circulantRingGraph_eq_circulantGraph`), expected edge count (`nwsExpectedEdges_eq`,
  `nwsExpectedEdges_bounds`), and printed-formula comparison witnesses (`nws_printed_prob_eq_pow`,
  `nws_printed_prob_ne_true_prob`, `nws_erratum_witness_n15`, `nws_nonNeighbor_denom_ne`).
- `Papers/arxiv_2012_14048/ConcentrationAndTopologies.lean`: Concentration Principles across KM,
  FCA, and GHM (`concentrationPrinciple_kuramotoFlow`, `concentrationPrinciple_kuramotoEuler`,
  `concentrationPrinciple_fca`, `concentrationPrinciple_ghm`), concrete dataset instantiations of
  `baselineExpectedAccuracy_eq` (`baselineExpectedAccuracy_fca_dataset`,
  `baselineExpectedAccuracy_ghm_dataset`, `baselineExpectedAccuracy_kuramotoEuler_dataset`,
  `baseline_balanced_thirty_node_ghm_witness`), complete-graph Kuramoto order-parameter gradient
  flow (`kuramotoOrderPotential_eq_orderParam_sq`, `hasDerivAt_kuramotoOrderPotential`,
  `kuramotoOrderPotential_mono`) and splay equilibrium counterexample
  (`kuramoto_top_nonSync_counterexample`), star-tree degree sharpness for FCA
  (`fca_starGraph_nonSync`), and five-statistic separation of $K_{30}$, $C_{30}$, and $P_{30}$
  (`illustrative_thirty_node_graph_features`).
- `Papers/arxiv_2012_14048/SubgraphAndDisplacement.lean`: Question Q3 local-concentration
  non-sufficiency on 600-node connected graphs (`kuramoto_q3_local_conc_not_global_sync_600`,
  `twinBlowupGraph`, `fca_q3_local_sync_not_global_sync_600`,
  `ghm_q3_local_sync_not_global_sync_600`) and GraphLRCN displacement matrix properties
  (`colorDisplacement_properties`, `circleDisplacement_properties`,
  `colorDisplacement_fcaCentered_eq`, `colorDisplacement_relabeling_eq_zero_iff`).
