# Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple Dispatchers

Formalization in Lean 4 of Xingyu Zhou, Ness Shroff, and Adam Wierman,
*Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple Dispatchers* (`arXiv:2002.08908v1`).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source of
Xingyu Zhou, Ness Shroff, and Adam Wierman, *Asymptotically Optimal Load Balancing in Large-scale
Heterogeneous Systems with Multiple Dispatchers* (`arXiv:2002.08908v1`), together with explicit
counterexamples and the amended statements proved in this formalization.

### 1. Definitions 5 and 6 (`model.tex:105–111`): Tilted and $\delta$-Tilted Preferences

**Source statement (`model.tex:105–111`).**
Definition 5 states that a dispatching strategy at dispatcher $m$ is tilted if there exists a single
$k \in \{2, \dots, N\}$ such that for all $t$, $\Delta_n^m(t) \ge 0$ for all $n \le k$ and
$\Delta_n^m(t) \le 0$ for all $n \ge k$. Definition 6 unconditionally requires $\Delta_1^m(t) \ge \delta$
and $\Delta_N^m(t) \le -\delta$ for all $t$.

**Issue.**
1. Overlapping inequalities $n \le k$ and $n \ge k$ force $\Delta_k^m(t) = 0$ identically, whereas
   L-JSQ (`main.tex:55–60`) has $\Delta_k^m(t) = -\mu_{\sigma_t(k)}/\mu_\Sigma < 0$ for $k \ge 2$ on
   $N = 2$ servers with distinct estimates `![0, 1]`. Moreover, a time-independent $k$ excludes L-JBA
   (`main.tex:62–66`), whose sign-change index $|\{n : \widetilde{Q}_n^m \le \bar{Q}^m\}|$ depends on
   the local estimates (`![0, 0, 3]` vs `![0, 2, 2]` on $N = 3$ servers).
2. Unconditionally requiring $\Delta_1^m(t) \ge \delta > 0$ fails for L-JBA when all local estimates
   are equal (e.g., `est = 0`), where every server lies at or below average and $\Delta_n^m = 0$.

**Lean counterexamples (`Examples.lean`).**
- `not_isLiteralOverlapTiltedAt_ljsq`: `¬ (ljsqCanonical 1 2).IsLiteralOverlapTiltedAt μ 0` for
  any positive service rates `μ 0, μ 1 > 0`.
- `not_isLiteralOverlapTiltedAt_ljba`: `¬ (ljbaStrategy 1 3 (fun _ ↦ 1) ...).IsLiteralOverlapTiltedAt (fun _ ↦ 1) 0`.
- `not_isUnconditionalDeltaTiltedAt_ljba`: `¬ ∃ δ, (ljbaStrategy 1 2 (fun _ ↦ 1) ...).IsUnconditionalDeltaTiltedAt (fun _ ↦ 1) 0 δ`.

**Repair (`Defs.lean`, `Examples.lean`).**
`DispatchStrategy.IsTiltedAt` splits at $n < k$ versus $k \le n$ with an estimate-dependent
threshold $k \in \{1, \dots, N-1\}$ (`0`-indexed, corresponding to $2 \le k \le N$), and
`DispatchStrategy.IsDeltaTiltedAt` requires $\Delta_0^m \ge \delta$ and $\Delta_{N-1}^m \le -\delta$
whenever $\min_n \widetilde{Q}_n^m < \max_n \widetilde{Q}_n^m$. This preserves all drift bounds
(`sum_est_mul_dispatchBeta_nonpos`, `sum_est_sub_avg_mul_dispatchBeta_le`), Theorems 1–2, and all
three flagship dispatching strategies (`ljsqStrategy_isDeltaTilted`, `ljbaStrategy_isDeltaTilted`,
`lpodStrategy_isDeltaTilted`).

---

### 2. Pull-Update Triggering (`main.tex:83–89`)

**Source statement (`main.tex:83–89`).**
Pull-Update is phrased as triggering "if there are completed tasks" at server $n$.

**Issue.**
If triggering requires actual completed tasks $0 < \min(Q_n + A_n, S_n)$ rather than offered service
$0 < S_n$, an initially empty idle server receiving no arrivals during slot $t$ never completes an
actual task and therefore never reports its queue length (`0`) to dispatchers. At `initLEDState 1 2`
under `ljsqCanonical 1 2` (which sends all arrivals to server `0`), server `1` has update probability
`0`, violating Eq. (5) / Eq. (6).

**Lean counterexamples (`Examples.lean`).**
- `updateProb_pullUpdateActual_eq_zero`: `updateProb sys ⟨ljsqCanonical 1 2, pullUpdateActualStrategy 1 2 pHat hp0 hp1⟩ (initLEDState 1 2) 0 1 = 0`.
- `not_hasUniformUpdateProb_pullUpdateActual`: `¬ ∃ p, HasUniformUpdateProb sys ⟨ljsqCanonical 1 2, pullUpdateActualStrategy 1 2 pHat hp0 hp1⟩ p`.

**Repair (`Examples.lean`).**
`pullUpdateStrategy` triggers whenever server $n$ offers positive service (`0 < serv n`), matching
idle-server notifications when `nextQueue = 0`. Both `hasUniformUpdateProb_pullUpdate` and
`hasZeroQueueUpdateStep_pullUpdate` then hold unconditionally.

---

### 3. Irreducibility Under Push-Update Without Idle Synchronization (`main.tex:15–24, 32–41`, `proof.tex:31`)

**Source statement (`main.tex:15–24, 32–41`, `proof.tex:31`).**
Theorems 1 and 2 assume only `IsTilted` / `IsDeltaTilted`, Eq. (1) ($\mathbb{P}(A^m > 0) \ge p_0$),
$\mathbb{P}(A_\Sigma = 0) > 0$, light-tailed moments, and uniform update probability `HasUniformUpdateProb`.
The proof (`proof.tex:31`) asserts irreducibility of $Z(t) = (\mathbf{Q}(t), m(t))$ on the reachable
state space from `initLEDState = (0, 0)`.

**Issue.**
Push-Update only updates local estimates on slots with positive arrivals at dispatcher $m$
(`0 < arr m`). If all positive-probability arrivals at dispatcher $m$ have batch size $\ge 2$ while
per-server service is bounded by $1$ (e.g., Bernoulli), every slot in which a local estimate is
updated ends with queue length $\ge 1$ at the destination server, while slots with zero arrivals
drain queues without updating estimates. Thus, once a non-zero estimate is recorded, the chain can
never return to `(0, 0)`, so `initLEDState` is transient on `ReachableState` and the policy fails
positive recurrence and stability.

**Lean counterexamples (`Throughput.lean`, `Examples.lean`, `DelayOptimality.lean`).**
On `sysBatch2 : LoadBalancingSystem 1 2` (arrivals `0` w.p. `3/5` and `2` w.p. `2/5`; Bernoulli(`9/10`)
service at each of `2` servers, so slack `ε = 1 > 0`) and L-JSQ + Push-Update `polBatch2`:
- `sysBatch2_slack_pos`: `0 < sysBatch2.slack`.
- `polBatch2_isTilted`: `polBatch2.dispatch.IsTilted sysBatch2.serviceMean`.
- `polBatch2_hasUniformUpdateProb`: `HasUniformUpdateProb sysBatch2 polBatch2 (2 / 5)`.
- `exists_reachable_not_reaches_init_sysBatch2`: there exists `z ∈ ReachableSet sysBatch2 polBatch2`
  that cannot reach `initLEDState 1 2`.
- `polBatch2_not_isStableWithFiniteMoments`: `¬ IsStableWithFiniteMoments sysBatch2 polBatch2`.

**Repair (`Model.lean`, `Throughput.lean`, `DelayOptimality.lean`).**
The explicit primitive condition `HasZeroQueueUpdateStep sys pol` (every `(0, est)` admits a positive-probability
slot keeping queues at `0` while updating any `(m, n)`) restores irreducibility and aperiodicity on
`ReachableState` (`isIrreducible_restrictedKernel`, `isAperiodic_restrictedKernel`), Theorems 1–2
(`thm_throughput`, `thm_delay`), and holds for Push-Update whenever single-arrival or sufficiently
large service-completion events have positive support (`hasZeroQueueUpdateStep_pushUpdate`, as in the
single-arrival witnesses `concreteHeavyTrafficFamily` and `homogHeavyTrafficFamily`), as well as
unconditionally for Pull-Update (`hasZeroQueueUpdateStep_pullUpdate`).

---

### 4. Additive Constant in Lemma 4 (`proof.tex:254`, `appendix.tex:48, 117`)

**Source statement (`proof.tex:248–255`, `appendix.tex:117`).**
Lemma 4 states that under $\delta$-tilted dispatching and uniform update probability $p$, for all $T \ge 3$,
$$\sum_{t=t_0}^{t_0+T-1} \mathbb{E}\!\left[\sum_{n=1}^N \sum_{m=1}^M \left(\widetilde{Q}_n^m(t) - \bar{Q}^m(t)\right)\beta_n^m(t)\lambda_m \;\middle|\; Z\right] \le -\frac{\lambda_\Sigma \delta p^2}{\sqrt{N}}\|\mathbf{Q}_{\perp}(t_0)\| + 3(\mu_\Sigma)^2 p^2.$$

**Issue.**
In `appendix.tex:44–48`, step (b) of Eq.  drops $\widetilde{Q}_{\min}^m(t_0+1) - \widetilde{Q}_{\max}^m(t_0+2)$ from the conditioned expectation via the claim $\widetilde{Q}_{\min}^m(t_0+1) \le \widetilde{Q}_{\max}^m(t_0+1) \le \widetilde{Q}_{\max}^m(t_0+2)$, arguing that a local estimate decreases only on an update while overlooking that an update **can** occur during slot $t_0+1$ and set $\widetilde{Q}_n^m(t_0+2) = Q_n(t_0+2) < \widetilde{Q}_{\max}^m(t_0+1)$ (furthermore, the final constant $3(\mu_\Sigma)^2 p^2$ scales down by $p^2$ even though the uncompensated term does not vanish with $p$). On the explicit $M = 1, N = 2$ L-JSQ + Pull-Update system `erratumNegDriftSys` ($\lambda_\Sigma = 1/100$, $\mu_0 = \mu_1 = 1/100$, $\delta = 1/2$, $p = 1/10000$) from the reachable state `erratumNegDriftState` with `Q = (1, 0)` (`fun n ↦ if n = 0 then 1 else 0`) and `Q̃ = (0, 0)`, the zero-, one-, and two-step expectations ($t \in \{0, 1, 2\}$, $T = 3$) all equal `0`, while the right-hand side with $3\mu_\Sigma^2 p^2$ evaluates to $-13/10^{12} < 0$.

**Lean counterexample (`NegDriftErratum.lean`).**
- `erratumNegDrift_counterexample`: exhibits `erratumNegDriftSys`, `erratumNegDriftPol`, and reachable
  state `erratumNegDriftState` satisfying `0 ≤ slack`, `IsDeltaTilted (1 / 2)`, and
  `HasUniformUpdateProb (1 / 10000)` where the Lemma 4 three-step inequality with `3 * μ_Σ ^ 2 * p ^ 2`
  strictly fails (`LHS = 0 > -13 / 10 ^ 12 = RHS`).

**Repair (`DriftLemmas.lean`).**
In `two_step_estSpread_le` and `lem_neg_drift`, the missing constant contribution from
two-step queue updates is bounded unconditionally by `4 * μ_Σ ^ 2` (replacing `3 * μ_Σ ^ 2 * p ^ 2`),
which suffices for Proposition 1 (`prop_state_space_collapse`) and Theorem 2 (`thm_delay`).

---

### 5. Typographical Display Note on Lemma 5 (`proof.tex:277, 288–289`, `appendix.tex:137`)

In `proof.tex:277`, the displayed statement of Lemma 5 prints $\|\mathbf{Q}(t_0)\|$ in the linear
term $\epsilon\sqrt{N}T\|\mathbf{Q}(t_0)\|$, whereas the proof in `appendix.tex:137` establishes
the sharper bound with $\|\mathbf{Q}_\perp(t_0)\|$ and `proof.tex:289` substitutes
$\|\mathbf{Q}_\perp(t_0)\|$ into the perpendicular drift bound. Both `lem_Qservice_perp` and the
corollary `lem_Qservice` (via $\|\mathbf{Q}_\perp(t_0)\| \le \|\mathbf{Q}(t_0)\|$) are proved
in `DriftLemmas.lean`.

## Source & Attribution

- **Title**: *Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple Dispatchers*
- **Author(s)**: Xingyu Zhou, Ness Shroff, Adam Wierman
- **Copyright**: Copyright © 2020 Xingyu Zhou, Ness Shroff, Adam Wierman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.08908 (`arXiv:2002.08908v1`); arXiv cs.PF (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Formalized mathematical scope**: Every formal definition, lemma, proposition, theorem, and policy example in `model.tex`, `main.tex`, `proof.tex`, and `appendix.tex` of `arXiv:2002.08908v1` (Definitions 1–6, Push-Update, Pull-Update, Lemmas 1–6 with Lemma 2 generalized in `PaperLib.Probability.MarkovChain.HajekDrift`, Claim 1, Proposition 1, Theorems 1–2, L-JSQ, L-JBA, L-Pod, and all six combined policies L-JSQ-Push, L-JSQ-Pull, L-JBA-Push, L-JBA-Pull, L-Pod-Push, L-Pod-Pull, together with joint non-vacuity witnesses on heterogeneous and homogeneous `M = 2, N = 3` heavy-traffic families).
- **Formalization notes & repairs**: Minor hypotheses and constants needed for validity under the paper's standing assumptions are documented with Lean counterexamples and repaired proofs in `## Formalization Notes`.
- **Outside scope**: Qualitative insights, numerical simulation plots (`fig:insight1`, `fig:insight2`), and open-problem discussion in `discussion.tex` are not theorem statements and are omitted.

## Module Guide

| Module | Main Formalized Content |
| --- | --- |
| [`Papers/arxiv_2002_08908.lean`](Papers/arxiv_2002_08908/) | Top-level re-export of all paper modules |
| [`Defs.lean`](Papers/arxiv_2002_08908/Defs.lean) | Queue geometry (`queueVec`, `queuePar`, `queuePerp`), work-conserving dynamics (`nextQueue`, `unusedService`), `DispatchStrategy`, `IsTilted`, `IsDeltaTilted` |
| [`SystemModel.lean`](Papers/arxiv_2002_08908/SystemModel.lean) | `LoadBalancingSystem` (light-tailed MGF bounds, positive arrival probabilities, means, variances, capacity slack) and `PMF.pi` / witness PMF bridges |
| [`Model.lean`](Papers/arxiv_2002_08908/Model.lean) | `LEDPolicy`, `ledKernel`, `restrictedKernel`, `HasUniformUpdateProb`, `HasZeroQueueUpdateStep`, `IsStableWithFiniteMoments`, `HeavyTrafficFamily`, `IsThroughputOptimalOn`, `IsHeavyTrafficDelayOptimal` |
| [`Examples.lean`](Papers/arxiv_2002_08908/Examples.lean) | `ljsqStrategy`, `ljbaStrategy`, `lpodStrategy`, `pushUpdateStrategy`, `pullUpdateStrategy`, formalization notes counterexamples for Definitions 5–6 and Pull-Update, `concreteHeavyTrafficFamily` (`M = 2, N = 3` heterogeneous) |
| [`Throughput.lean`](Papers/arxiv_2002_08908/Throughput.lean) | Lemma 3 (`lem_boundness`), Foster–Lyapunov positive recurrence, Theorem 1 (`thm_throughput`, `isThroughputOptimalOn_of_tilted`), batch-2 Push-Update irreducibility counterexample |
| [`DriftLemmas.lean`](Papers/arxiv_2002_08908/DriftLemmas.lean) | Claim 1 (`clm_bound`), perpendicular MGF bounds, Lemma 4 (`lem_neg_drift` with repaired `4 μ_Σ^2`), Lemma 5 (`lem_Qservice_perp`, `lem_Qservice`) |
| [`NegDriftErratum.lean`](Papers/arxiv_2002_08908/NegDriftErratum.lean) | Explicit counterexample `erratumNegDrift_counterexample` to the `3 μ_Σ^2 p^2` constant in Lemma 4 |
| [`CollapseCoupling.lean`](Papers/arxiv_2002_08908/CollapseCoupling.lean) | Update-tracking augmented coupling `augKernel` and multi-step estimation/spread decay bounds |
| [`StateSpaceCollapse.lean`](Papers/arxiv_2002_08908/StateSpaceCollapse.lean) | Proposition 1 (`prop_state_space_collapse`) via multi-step perpendicular drift and `PaperLib.Probability.MarkovChain.HajekDrift` |
| [`LowerBoundAndUnused.lean`](Papers/arxiv_2002_08908/LowerBoundAndUnused.lean) | `IsStationaryStep`, `ledStepMeasure`, Lemma 6 (`lem_unused_service`), Lemma 1 (`lem_lower_bound`) |
| [`DelayOptimality.lean`](Papers/arxiv_2002_08908/DelayOptimality.lean) | `tendsto_heavyTraffic_queueL1`, Theorem 2 (`thm_delay`), batch-2 instability (`polBatch2_not_isStableWithFiniteMoments`), all 6 flagship policies and heterogeneous/homogeneous non-vacuity witnesses |
