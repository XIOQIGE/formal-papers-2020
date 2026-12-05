# Formalization of `arXiv:2012.11261`

## Formalization Notes

The notes below record statement discrepancies and missing technical hypotheses identified while formalizing the compiled LaTeX source (`bare_jrnl.tex`, `arXiv:2012.11261`, updated 2022-05-31) of Tongxin Li, Bo Sun, Yue Chen, Zixin Ye, Steven H. Low, and Adam Wierman, *"Learning-Based Predictive Control via Real-Time Aggregate Flexibility"*. All notes refer specifically to `arXiv:2012.11261` (2022-05-31 revision). Each discrepancy is backed by a compiling counterexample in `Papers/arxiv-2012.11261/ErrataCounterexamples.lean` under standard Lean axioms.

---

### 1. Slicewise vs. Joint Borel Measurability of Time-Coupling Constraints (`ass:1`, `lemma:measurability`)

- **Source (`arXiv:2012.11261`)**: `bare_jrnl.tex`, Assumption 1 (`ass:1`, lines 639–642), Lemma 1 (`lemma:measurability`, lines 949–952), and Appendix A (`app:measurability`, lines 1900–1915).
- **Note**: Assumption 1 states that the dynamics $f_t$ are Borel measurable and that the "time-varying and time-coupling sets $\{\mathsf{U}_t : t \in [T]\}$ and $\{\mathsf{X}_t : t \in [T]\}$ are Borel sets in $\mathbb{R}$ and $\mathbb{R}^m$." When $\mathsf{X}_t$ and $\mathsf{U}_t$ depend only on $t$ (time-varying, history-independent), Borel measurability of $\mathsf{S}$ follows directly (`lemma_measurability_timeVarying`). However, when $\mathsf{X}_t$ or $\mathsf{U}_t$ are time-coupling (depending on past states/actions $(x_{<t}, u_{<t})$), requiring merely that each fixed fiber $\mathsf{X}_t(x_{<t}, u_{<t})$ and $\mathsf{U}_t(x_{<t}, u_{<t})$ be a Borel set in $\mathbb{R}^m$ or $\mathbb{R}$ does not imply that $\mathsf{S}$ is Borel measurable; joint Borel measurability of the constraint graphs in the product space is needed.
- **Counterexample**: `erratum_slicewise_borel_not_measurable` (`ErrataCounterexamples.lean`) constructs a compact action space $\mathsf{U} = [0, 1]$, initial state $x_0 = 0$, constant Borel dynamics preserving state constraints, and a two-stage time-coupling action constraint $\mathsf{U}_t(x_{<t}, u_{<t}) \subseteq \mathsf{U}$ whose every fiber is Borel (`[0, 1]` or `∅`) with nonempty feasible set, yet whose feasible sets (`feasibleSet` and `feasibleSetOffline`) fail to be Borel measurable (by pulling back a non-Borel subset of $[0, 1]$ constructed by a cardinality argument).
- **Formalized refinement**: `lemma_measurability` and `lemma_measurability_offline` (`Measurability.lean`) assume joint Borel measurability of the time-coupling constraint graphs $\{(x_{<t}, u_{<t}, x_t) \mid x_t \in \mathsf{X}_t(x_{<t}, u_{<t})\}$ and $\{(x_{<t}, u_{<t}, u_t) \mid u_t \in \mathsf{U}_t(x_{<t}, u_{<t})\}$, while `lemma_measurability_timeVarying` covers the history-independent case directly. Both state-constraint horizon conventions ($t \in \{0, \dots, T\}$ including the terminal state $x_T$, matching Appendix A, and $t \in \{0, \dots, T-1\}$, matching `eq:offline_2`–`eq:offline_3`) are formalized.

---

### 2. Codomain of Continuous Flexibility-Feedback Densities (`sec:def_of_feedback`)

- **Source (`arXiv:2012.11261`)**: `bare_jrnl.tex`, Section III-A (`sec:def_of_feedback`, lines 965–979).
- **Note**: Section III-A defines the feedback space $\mathsf{P}$ as probability density functions $p_t(\cdot) : \mathsf{U} \to [0, 1]$ satisfying $\int_{u \in \mathsf{U}} p(u)\,\mathrm{d}u = 1$. While discrete probability mass functions take values in $[0, 1]$, a continuous probability density on an interval or feasible slice of Lebesgue measure strictly less than $1$ must exceed $1$ on a set of positive measure; in particular, if $\mu(\mathsf{U}) < 1$, no function $p : \mathsf{U} \to [0, 1]$ can integrate to $1$.
- **Counterexample**: `erratum_density_exceeds_one` (`ErrataCounterexamples.lean`) shows that for the compact action space $\mathsf{U} = [0, 1/2]$ with $T = 1$ and $\mathsf{S} = \mathsf{U}^1$, the explicit MEF density evaluates to $p_1^*(1/4) = 2 > 1$, and no function $p : \mathbb{R} \to [0, 1]$ supported on $\mathsf{U}$ satisfies $\int p = 1$.
- **Formalized refinement**: `IsValidCondDensity` (`Defs.lean`) requires nonnegativity ($0 \le p_t(u \mid u_{<t})$) and unit integral, with codomain $[0, \infty)$. In the discrete setting (`DiscreteMEF.lean`), `discreteMef_le_one` verifies $0 \le p_t^*(u \mid u_{<t}) \le 1$.

---

### 3. Zero-Measure Prefix Slices and Monotonicity in Corollary III.1(2) (`coro:property`, Remark 4)

- **Source (`arXiv:2012.11261`)**: `bare_jrnl.tex`, Remark 4 (following Lemma 2, lines 1138–1139) and Corollary III.1(2) (`coro:property`, lines 1180–1187).
- **Note**: Remark 4 (following Lemma 2) states that whenever $\mu(\mathsf{S}(u_{<t})) = 0$, the numerator $\mu(\mathsf{S}((u_{<t}, u)))$ must also be zero, and sets $p_t^*(u \mid u_{<t}) = 0$ in this case. In continuous Euclidean space, Tonelli's theorem implies $\mu(\mathsf{S}((u_{<t}, u))) = 0$ for *Lebesgue-almost every* $u \in \mathbb{R}$, not pointwise for every $u \in \mathbb{R}$: a null $(T - t + 1)$-dimensional prefix section can still contain a lower-dimensional fiber of positive $(T - t)$-dimensional measure. On such a null prefix $u_{<t}$, setting $p_t^*(u \mid u_{<t}) = 0$ makes $p_t^*(u_t \mid u_{<t}) = p_t^*(u_t' \mid u_{<t}) = 0$ even when $\mu(\mathsf{S}((u_{<t}, u_t))) < \mu(\mathsf{S}((u_{<t}, u_t')))$, so Corollary III.1(2) requires the prefix section to have positive finite measure. (Line 1186 of `bare_jrnl.tex` also has a minor typographical stray bar `|\mathsf{S}((u_{<t}, u_t))`.)
- **Counterexample**: `erratum_zero_denom_nonzero_numer_and_coro1` (`ErrataCounterexamples.lean`) constructs the compact Borel set `spikeSet3D` $= [0, 1]^3 \cup (\{2\} \times \{0\} \times [0, 1]) \subseteq [0, 2]^3$ of volume $1$. At prefix $u_{<2} = (2)$, the 2D section has measure $\mu(\mathsf{S}(2)) = 0$, yet the 1D sub-section at $u_2 = 0$ has measure $\mu(\mathsf{S}(2, 0)) = 1 > 0$ while $\mu(\mathsf{S}(2, 1)) = 0$. Consequently, $p_2^*(1 \mid 2) = 0 \ge 0 = p_2^*(0 \mid 2)$ holds while $\mu(\mathsf{S}(2, 1)) < \mu(\mathsf{S}(2, 0))$.
- **Formalized refinement**: `ae_volume_subsequentSet_snoc_eq_zero` (`MaxEntropyFeedback.lean`) proves the almost-everywhere form of the remark, and `coro_property_flexibility` / `coro_property_flexibility_of_volume_lt_top` add the positive finite-measure prefix hypothesis $0 < \mu(\mathsf{S}(u_{<t})) < \infty$. In the discrete setting (`DiscreteMEF.lean`), `discrete_coro_property_flexibility` holds unconditionally because $|\mathsf{S}(u_{<t})| = 0$ forces $|\mathsf{S}((u_{<t}, u))| = 0$ for every $u$.

---

### 4. Measure-Zero Feasible Trajectories in the Penalized Equivalence (`lemma:connection`)

- **Source (`arXiv:2012.11261`)**: `bare_jrnl.tex`, Lemma 3 (`lemma:connection`, lines 1449–1456) and Appendix E (`app:proof_connection`, lines 1974–2001).
- **Note**: Lemma 3 asserts that for every $\beta > 0$, the offline problem $\inf_{u \in \mathsf{S}} \sum_{t=1}^T c_t(u_t)$ is equivalent to the unconstrained minimization $\inf_{u \in \mathsf{U}^T} \sum_{t=1}^T (c_t(u_t) - \beta \log p_t^*(u_t \mid u_{<t}))$. In the continuous setting, the telescoping product $\prod_{t=1}^T p_t^*(u_t \mid u_{<t})$ equals $1 / \mu(\mathsf{S})$ on the positive-section core `positiveCore S` (trajectories $u \in \mathsf{S}$ for which every strict prefix has positive finite subsequent volume), and vanishes on $\mathsf{S} \setminus \mathrm{positiveCore}(\mathsf{S})$, where the penalized objective takes the value $+\infty$. If $\mathsf{S}$ contains measure-zero components (such as an isolated feasible point) where the cost is strictly lower than on `positiveCore S`, the penalized infimum can be strictly larger than $\inf_{u \in \mathsf{S}} \sum_t c_t(u_t) + \beta \log \mu(\mathsf{S})$.
- **Counterexample**: `erratum_lemma_connection_isolated_point` (`ErrataCounterexamples.lean`) considers the compact Borel set `isolatedPointSet2D` $= [0, 1]^2 \cup \{(2, 2)\} \subseteq [0, 2]^2$ ($\mu(\mathsf{S}) = 1$) with smooth strictly convex costs $c_t(u) = (u - 2)^2$. The offline constrained infimum is $0$ (attained at $(2, 2)$), whereas for every $\beta > 0$ the unconstrained MEF-penalized infimum over $[0, 2]^2$ equals $2 > 0 + \beta \log 1$.
- **Formalized refinement**: `lemma_connection_inf_positiveCore` and `lemma_connection_isMinOn_positiveCore` (`PenalizedControl.lean`) establish exact equivalence between the unconstrained MEF-penalized problem and minimization over `positiveCore S` (up to the constant shift $\beta \log \mu(\mathsf{S})$) for every $\beta > 0$. Full equivalence with $\mathsf{S}$ is recovered whenever `positiveCore S = S` (`lemma_connection_of_eq_positiveCore`), when $\mathsf{S}$ is open (`lemma_connection_of_isOpen`), or when $\mathsf{S} \subseteq \overline{\mathrm{positiveCore}(\mathsf{S})}$ and the stage costs $c_t$ are continuous (`lemma_connection_inf_of_dense`, instantiated on `unitDisk2D` in `JointWitness.lean`). In the discrete setting (`discrete_lemma_connection`), every feasible point has positive counting measure and the equivalence holds on all of $\mathsf{S}$ for every $\beta > 0$.

---

### 5. Additional Hypotheses Required for Existence of Optimal PPC Tuning Parameters (`ass:2`, `thm:optimality`)

- **Source (`arXiv:2012.11261`)**: `bare_jrnl.tex`, Assumption 2 (`ass:2`, lines 1530–1533), Theorem V.1 (`thm:optimality`, lines 1537–1540), Equation (19) (`eq:sc1`, lines 1886–1890), and Appendix F (`app:proof_optimality`, lines 2003–2051).
- **Note**: Theorem V.1 asserts that under Assumptions 1 and 2 (differentiable strictly convex $c_t : \mathbb{R} \to \mathbb{R}_+$ and differentiable strictly log-concave $\mu(\mathsf{S}(u_{\le t}))$ for all $t \in [T]$), there exist tuning parameters $b_1, \dots, b_T$ (used as positive weights $\beta_t = b_t > 0$ in Algorithm 2, derived via $b_t = f'(u_t^*) / g'(u_t^*)$ in Appendix F) such that PPC generates the offline optimal trajectory $u^*$. Four distinct obstructions show that additional structural and first-order conditions are necessary:
  1. **Terminal slice ($t = T$)**: The terminal subsequent set $\mathsf{S}(u_{\le T}) \subseteq \mathbb{R}^0$ has 0-dimensional measure equal to $\mathbf{1}_{\mathsf{S}}(u) \in \{0, 1\}$, so $\log \mu(\mathsf{S}(u_{\le T}))$ vanishes on $\mathsf{S}$ and cannot be strictly concave on any subset $D \subseteq \mathsf{S}$ containing two distinct feasible points; equivalently, the multiplicative strict log-concavity inequality fails for every pair $u, v \in \mathsf{S}$ (`erratum_terminal_not_strictly_log_concave`). The log-concavity assumption therefore applies only to non-terminal stages $t < T$, while the final stage requires convexity of the terminal feasible slice (implied by convexity of $\mathsf{S}$).
  2. **Boundary offline optimum with zero slice measure**: Even on the compact convex unit disk `unitDisk2D` $= \{u \in \mathbb{R}^2 \mid u_0^2 + u_1^2 \le 1\}$ (whose non-terminal slice volume $2\sqrt{1 - u_0^2}$ is smooth and strictly log-concave on $(-1, 1)$) with smooth strictly convex nonnegative quadratic costs $c_0(u) = (u - 2)^2$, $c_1(u) = u^2$, the unique offline optimum $u^* = (1, 0)$ lies on the boundary where $\mu(\mathsf{S}(1)) = 0$. This makes $p_0^*(1) = 0$, so in Algorithm 2's positive-barrier regime $b_0 > 0$ the stage-0 PPC objective evaluates to $+\infty$ at $u_0^* = 1$ (while on $\mathsf{U} = \mathbb{R}$ at $b_0 = 0$, $c_0(2) = 0 < 1 = c_0(1)$); hence no vector $b \in \mathbb{R}^2$ with $b_0 > 0$ realizes $u^*$ on any $\mathsf{U} \supseteq (-1, 1)$, and no vector with $b_0 \ge 0$ realizes $u^*$ on $\mathsf{U} = \mathbb{R}$ (`erratum_thm_optimality_boundary_optimum`).
  3. **Stationary flexibility ($g_t'(u_t^*) = 0$ with $c_t'(u_t^*) \neq 0$)**: On the compact convex sheared disk `shearedDisk2D` $= \{u \in \mathbb{R}^2 \mid u_0^2 + (u_1 - u_0)^2 \le 1\}$ (which has the exact same smooth strictly log-concave slice volume $2\sqrt{1 - u_0^2}$ on $(-1, 1)$) with $c_0(u) = (u + 2)^2$ and $c_1(u) = (u - 3)^2$, the unique offline optimum is $u^* = (0, 1) \in \mathrm{positiveCore}(\mathrm{shearedDisk2D})$. Here $g_0'(0) = 0$ while $c_0'(0) = 4 \neq 0$, so $c_0'(0) + b_0 g_0'(0) = 4 \neq 0$ for every $b_0 \in \mathbb{R}$, and no vector $b \in \mathbb{R}^2$ (of any sign) realizes $u^*$ (`erratum_thm_optimality_stationary_flexibility`).
  4. **Opposite-sign gradient ratio ($f_t'(u_t^*) / g_t'(u_t^*) < 0$, i.e. $c_t'(u_t^*) g_t'(u_t^*) > 0$)**: On `shearedDisk2D` with $c_0(u) = (u - 1/5)^2$ and $c_1(u) = (u - 3)^2$, the unique offline optimum is $u^* = (3/5, 7/5) \in \mathrm{positiveCore}(\mathrm{shearedDisk2D})$ with $c_0'(3/5) = 4/5 > 0$ and $g_0'(3/5) = 15/16 > 0$. No $b_0 \ge 0$ satisfies first-order stationarity $c_0'(3/5) + b_0 g_0'(3/5) = 0$, while any $b_0 < 0$ inverts the logarithmic barrier so that the PPC objective diverges to $-\infty$ as $u_0 \to 1^-$; hence no vector $b \in \mathbb{R}^2$ of any sign realizes $u^*$ (`erratum_thm_optimality_opposite_sign`).
- **Formalized refinement**: `thm_optimality` (`PenalizedControl.lean`) assumes $u^* \in \mathrm{positiveCore}(\mathsf{S})$, convexity of $\mathsf{S}$, finite positive-volume slices along $u^*$, differentiability and strict convexity of $g_t = -\log \mu(\mathsf{S}(u^*_{<t}, \cdot))$ on the open positive-slice domain for non-terminal steps $t < T$, differentiability of the cost-to-go $f_t$ at $u_t^*$, and the first-order sign-alignment condition ($f_t'(u_t^*) / g_t'(u_t^*) > 0$ or $f_t'(u_t^*) = g_t'(u_t^*) = 0$). Under these hypotheses it proves existence of strictly positive $b_t > 0$ matching $b_t = f_t'(u_t^*) / g_t'(u_t^*)$ whenever $g_t'(u_t^*) \neq 0$ such that $u^*$ is the unique PPC trajectory. Additionally, `exists_pos_ppc_tuning_iff` proves that $c_t'(u_t^*) g_t'(u_t^*) < 0 \lor (c_t'(u_t^*) = 0 \land g_t'(u_t^*) = 0)$ at every non-terminal step is both necessary and sufficient for positive PPC tuning parameters to exist.
- **Minor proof-text notes**: In Appendix B (`app:proof_MEF`, lines 1929 and 1934), $\log$ is omitted before $\mu(\mathsf{S}(u))$ and $\mu(\mathsf{S})$; in Appendix F (`app:proof_optimality`, lines 2011–2013 and Equation (19), `eq:sc1`, line 1887), the weight $\beta$ is omitted on intermediate lines and $u^*_{t-k:t-1}$ appears in place of $u^*_{<t}$. The formal proofs maintain the exact logarithm, weighting, and full-history conditioning throughout.

## Source & Attribution

- **Title**: *Learning-Based Predictive Control via Real-Time Aggregate Flexibility*
- **Author(s)**: Tongxin Li, Bo Sun, Yue Chen, Zixin Ye, Steven H. Low, Adam Wierman
- **Copyright**: Copyright © 2020 Tongxin Li, Bo Sun, Yue Chen, Zixin Ye, Steven H. Low, Adam Wierman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11261 (`arXiv:2012.11261`, updated 2022-05-31); DOI: https://doi.org/10.1109/TSG.2021.3094719; arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory provides a Lean 4 formalization of the mathematical theory in the compiled LaTeX source (`bare_jrnl.tex`, `arXiv:2012.11261`, updated 2022-05-31) of *"Learning-Based Predictive Control via Real-Time Aggregate Flexibility"*.

- **Formalized scope**: Every formal mathematical definition, lemma, corollary, theorem, analytical remark, and worked example in Sections II, III, and V (and Appendices A–F) is formalized inside `namespace Papers.arxiv_2012_11261`:
  - Borel measurability of feasible action trajectory sets and subsequent slices (Lemma 1) and compactness/measurability of the multi-EV charging model (Section II-E).
  - Continuous-action maximum entropy feedback (MEF), its conditional differential entropy chain rule, explicit ratio characterization, attainment of system capacity $\log \mu(\mathsf{S})$, and a.e. uniqueness (Definition III.1, Lemma 2, Remark 4 on null sections, and Corollary III.1).
  - Discrete-action counterparts of MEF, optimality, feasibility/flexibility, penalized equivalence, and PPC feasibility (Remark 1), together with exact verification of all 14 conditional probabilities and total entropy $\log 3$ in the three-slot EV toy example (Example III.1 and Figure 2).
  - Equivalence of MEF-penalized unconstrained minimization and offline constrained optimization (Lemma 3), feasibility of Penalized Predictive Control (Corollary V.1), and existence/uniqueness of positive PPC tuning parameters realizing an offline optimal trajectory (Theorem V.1) together with an exact necessary-and-sufficient first-order criterion.
- **Out of mathematical scope**: Section IV (Soft Actor-Critic reinforcement learning heuristics for estimating MEF) and Section VI (numerical EV charging simulations and empirical plots) describe algorithmic training and experimental evaluation rather than mathematical theorems, and are not formalized.
- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms.
- **Statement refinements**: Several statements in `arXiv:2012.11261` require explicit regularity, measurability, or boundary hypotheses to hold universally in the continuous setting. Each refinement is documented in `## Formalization Notes` with a corresponding compiling counterexample in `ErrataCounterexamples.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2012.11261.lean` | Root export re-exporting all seven submodules. |
| `Papers/arxiv-2012.11261/Defs.lean` | Trajectory splitting equivalences, Lebesgue measure preservation, Tonelli recursions for subsequent feasible sets, MEF densities, conditional differential entropy, `positiveCore`, PPC objectives, and cost-to-go. |
| `Papers/arxiv-2012.11261/Measurability.lean` | Lemma 1 (`lemma:measurability`) for general time-coupling and time-varying dynamics, subsequent-slice measurability, and the Section II-E EV charging aggregator model. |
| `Papers/arxiv-2012.11261/MaxEntropyFeedback.lean` | Definition III.1, Lemma 2 (`lemma:explicit`) upper bound, attainment, and a.e. uniqueness, Corollary III.1 (`coro:property`), and the a.e. zero-section remark (Remark 4). |
| `Papers/arxiv-2012.11261/DiscreteMEF.lean` | Remark 1 discrete MEF theory (`discrete_lemma_explicit`, `discrete_coro_property_*`, `discrete_lemma_connection`, `discrete_corollary_feasibility`) and Example III.1 / Figure 2 (`toyFeasibleSet`, all 14 `toy_mef_*` entries, `toy_mef_total_entropy`). |
| `Papers/arxiv-2012.11261/PenalizedControl.lean` | Lemma 3 (`lemma:connection`), Corollary V.1 (`corollary:feasibility`), Theorem V.1 (`thm:optimality`), and `exists_pos_ppc_tuning_iff`. |
| `Papers/arxiv-2012.11261/ErrataCounterexamples.lean` | Explicit disk slice-volume calculus and compiling counterexamples for the five formalization notes in `## Formalization Notes`. |
| `Papers/arxiv-2012.11261/JointWitness.lean` | Intended-domain joint instantiation (`unitDisk2D_joint_witness`) on a two-stage dynamical system realizing the unit disk. |

## Source-to-Lean Map (`arXiv:2012.11261`)

All declarations reside in `namespace Papers.arxiv_2012_11261`.

| Source item (`bare_jrnl.tex`) | Lean declaration(s) |
|:--- |:--- |
| Dynamics & feasible set (`eq:system`, `eq:offline_1`–`eq:offline_3`, `ass:1`) | `stateTraj`, `feasibleSet`, `feasibleSetOffline`, `subsequentSet` (`Defs.lean`) |
| Section II-E EV charging example (`sec:example`, `eq:ev_transition_a`–`eq:ev`) | `evStateUpdate`, `evStateTraj`, `evPolicyTransition`, `evScheduleFeasible`, `evFeasibleActionSet`, `isCompact_evFeasibleActionSet`, `measurableSet_evFeasibleActionSet` (`Measurability.lean`) |
| Lemma 1 (`lemma:measurability`, Appendix `app:measurability`) | `lemma_measurability`, `lemma_measurability_offline`, `lemma_measurability_timeVarying`, `lemma_measurability_subsequent` (`Measurability.lean`) |
| Definition III.1 (`def:MEF`, `eq:af1`–`eq:af3`) | `mefDensity`, `IsValidCondDensity`, `condDiffEntropy`, `jointDensity`, `jointMeasure` (`Defs.lean`) |
| Remark 1 (`remark:action_space`) | `discreteSubsequentSet`, `discreteMef`, `IsValidDiscreteCond`, `discreteCondEntropy`, `discrete_chain_rule`, `discrete_lemma_explicit`, `discrete_coro_property_feasibility`, `discrete_coro_property_flexibility`, `discrete_lemma_connection`, `discrete_corollary_feasibility` (`DiscreteMEF.lean`) |
| Example III.1 & Figure 2 (`example:toy`, `Figs/toy_example.png`) | `toyFeasibleSet`, `toyFeasibleSet_card`, `toy_mef_0_0` … `toy_mef_2_11_1`, `toy_mef_total_entropy` (`DiscreteMEF.lean`) |
| Lemma 2 (`lemma:explicit`, `eq:optimal`, Appendix `app:proof_MEF`) | `isValidCondDensity_mefDensity`, `sum_condDiffEntropy_eq_relDiffEntropy`, `lemma_explicit_relDiffEntropy_le`, `lemma_explicit_relDiffEntropy_eq_iff`, `lemma_explicit_relDiffEntropy_mef`, `lemma_explicit_upper_bound`, `lemma_explicit_mef_attains`, `lemma_explicit_unique_ae` (`MaxEntropyFeedback.lean`) |
| Remark 4 (zero-measure denominators, `bare_jrnl.tex` L1138–1139) | `ae_volume_subsequentSet_snoc_eq_zero` (`MaxEntropyFeedback.lean`) |
| Corollary III.1 (`coro:property`, Appendix `app:proof_feasibility`) | `mem_positiveCore_of_mefDensity_pos`, `coro_property_feasibility`, `coro_property_flexibility`, `coro_property_flexibility_of_volume_lt_top` (`MaxEntropyFeedback.lean`) |
| Lemma 3 (`lemma:connection`, `eq:unconstrained`, Appendix `app:proof_connection`) | `lemma_connection_inf_positiveCore`, `lemma_connection_isMinOn_positiveCore`, `lemma_connection_of_eq_positiveCore`, `lemma_connection_of_isOpen`, `lemma_connection_inf_of_dense` (`PenalizedControl.lean`) |
| Corollary V.1 (`corollary:feasibility`, Algorithm 2 `eq:PPC`) | `ppcStageObj`, `IsPPCTrajectory` (`Defs.lean`), `mem_positiveCore_of_isPPCTrajectory`, `corollary_feasibility`, `corollary_feasibility_of_volume_lt_top` (`PenalizedControl.lean`) |
| Assumption 2 & Theorem V.1 (`ass:2`, `thm:optimality`, Appendix `app:proof_optimality`) | `negLogSubVol`, `costToGo`, `costToGoReal` (`Defs.lean`), `thm_optimality`, `exists_pos_ppc_tuning_iff` (`PenalizedControl.lean`) |

## Intended-Domain Verification

`Papers/arxiv-2012.11261/JointWitness.lean` (`unitDisk2D_joint_witness`) constructs a concrete two-stage dynamical system `diskDyn` ($x_{t+1} = x_t + u_t^2$, $x_t \le 1$) whose feasible action set is the closed unit disk `unitDisk2D`, with quadratic stage costs $c_0(u) = (u - 3/2)^2$ and $c_1(u) = (u - 2)^2$ and unique offline optimum $u^* = (3/5, 4/5)$. It jointly discharges all hypotheses of `lemma_measurability_timeVarying`, `isValidCondDensity_mefDensity`, `lemma_explicit_mef_attains`, `lemma_connection_inf_of_dense`, `corollary_feasibility`, and `thm_optimality`, yielding the explicit positive PPC tuning parameter $b_0 = 48 / 25$.

## Building

```bash
lake build
```
