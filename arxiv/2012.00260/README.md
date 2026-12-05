# Near-Optimal Control Strategy in Leader-Follower Networks (`arXiv:2012.00260v1`)

Lean 4 formalization of Mohammad M. Baharloo, Jalal Arabneydi, and Amir G. Aghdam, *Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for Linear Quadratic Mean-Field Teams* (`arXiv:2012.00260v1`, 2020).

## Formalization Notes

The notes below record mathematical discrepancies and standing-assumption adjustments identified in the compiled LaTeX source (`Finalextended.tex`, `arXiv:2012.00260v1`) of Mohammad M. Baharloo, Jalal Arabneydi, and Amir G. Aghdam, *Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for Linear Quadratic Mean-Field Teams*, together with compiling counterexamples and adjusted formulations in `Papers/arxiv_2012_00260/`.

---

### 1. Unstated Decoupled-Leader Hypothesis $D^0_t = 0$ in Lemma 3 and Theorem 1

- **Source location**: `Finalextended.tex` (`arXiv:2012.00260v1`), Section III, Lemma 3 (lines 345–361) and Theorem 1 (lines 601–625).
- **Statement in source**: Lemma 3 asserts that for general leader-follower models satisfying Assumptions 1–3, the performance discrepancy admits the pure quadratic representation
  $$J_T(\mathbf{g}^*_\varepsilon) - J_T^* = \mathbb{E}\!\left[\sum_{t=1}^T \begin{bmatrix} e^0_t \\ e_t \\ \zeta_t \end{bmatrix}^\top \tilde{Q}_t \begin{bmatrix} e^0_t \\ e_t \\ \zeta_t \end{bmatrix}\right],$$
  and Theorem 1 concludes $J_T(\mathbf{g}^*_\varepsilon) - J_T^* = \frac{1}{n}\big(\mathrm{tr}(\Sigma^{(0)}_x \tilde{M}_1) + \sum_{t=1}^{T-1}\mathrm{tr}(\Sigma^{(0)}_w \tilde{M}_{t+1})\big)$ for the block-diagonal error covariance matrices $\Sigma^{(0)}_x = \mathrm{diag}(0, \Sigma_x \otimes \mathbf{1}_{2\times 2})$ and $\Sigma^{(0)}_w = \mathrm{diag}(0, \Sigma_w \otimes \mathbf{1}_{2\times 2})$.
- **Note**: In the proof of Lemma 3 (line 599), the cross-terms between $(x^0_t, z_t)$ and $(e^0_t, e_t, \zeta_t)$ vanish because $(e^0_t, e_t, \zeta_t)$ depends only on the follower primitives $(x^i_1, w^i_s)_{i \in \mathbb{N}_n,\, s < t}$, whereas $(x^0_t, z_t)$ depends only on the leader primitives $(x^0_1, w^0_s)_{s < t}$. When the mean-field coupling matrix $D^0_t$ in the leader dynamics $x^0_{t+1} = A^0_t x^0_t + B^0_t u^0_t + D^0_t \bar{x}_t + w^0_t$ is nonzero, $x^0_{t+1}$ and $z_{t+1}$ directly incorporate the empirical follower mean $\bar{x}_t$, which is correlated with $(e^0_{t+1}, e_{t+1}, \zeta_{t+1})$. Consequently, the cross-terms do not vanish in general when $D^0_t \neq 0$, and the right-hand side of the Theorem 1 trace formula can even become negative (whereas $J_T(\mathbf{g}^*_\varepsilon) - J_T^* \ge 0$ always holds by global optimality of $J_T^*$).
- **Counterexample**: In `Papers/arxiv_2012_00260/Counterexamples.lean`, `Papers.arxiv_2012_00260.coupledCounterexampleModel` constructs an explicit scalar $T = 2$ leader-follower model with $D^0_1 = 1 \neq 0$ satisfying all standing positivity and noise assumptions (`SatisfiesPosAssump 2`, `SatisfiesNoiseAssump`, `IsPrimitiveIndep`). Theorem `Papers.arxiv_2012_00260.coupledCounterexample_refutes_unguarded_lemma3_and_theorem1` proves that for every $n > 0$:
  $$J_2(\mathbf{g}^*_\varepsilon) - J_2^* = \frac{7}{12n} > 0, \qquad \text{whereas} \qquad \frac{1}{n}\Big(\mathrm{tr}(\Sigma^{(0)}_x \tilde{M}_1) + \mathrm{tr}(\Sigma^{(0)}_w \tilde{M}_2)\Big) = -\frac{19}{12n} < 0.$$
- **Formalization**:
  1. When $D^0_t = 0$ for all $1 \le t \le T - 1$ (which holds automatically in the leaderless specialization of Remark 3 / Corollary 1 and in coupled-cost models with $D^0_t = 0$), $(x^0_t, z_t)$ is measurable with respect to the leader primitives alone and is independent of $(e^0_t, e_t, \zeta_t)$. Lemma 3 and Theorem 1 hold verbatim under this hypothesis (`Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_eq_tildeQ_of_d0_eq_zero` and `Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_eq_trace_tildeM_of_d0_eq_zero` in `Papers/arxiv_2012_00260/DecoupledErrorCost.lean`).
  2. For arbitrary $D^0_t$ (including $D^0_t \neq 0$ as in Example 1), the exact performance discrepancy is governed by the follower-mean discrepancy $\zeta_t = \bar{x}_t - z_t$ alone via the positive-semidefinite Lyapunov recursion $\hat{M}_t = \hat{A}_t^\top \hat{M}_{t+1} \hat{A}_t + \hat{Q}_t$ (`Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_eq_hatQ`, `Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_eq_trace_hatM`, and `Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_nonneg` in `Papers/arxiv_2012_00260/PerformanceGap.lean`), which still yields the $O(1/n)$ near-optimality bound of Theorem 2 (`Papers.arxiv_2012_00260.proposedStrategy_isEpsOptimalStrategyFamily` in `Papers/arxiv_2012_00260/MainTheorems.lean`).

---

### 2. Individual-Follower vs. Mean-Field Consensus as $n \to \infty$ in Corollary 1

- **Source location**: `Finalextended.tex` (`arXiv:2012.00260v1`), Section III, Corollary 1 (lines 662–665).
- **Statement in source**: Corollary 1 states that in a leaderless multi-agent network with $x^0_{t+1} = x^0_t = \bar{x}_1$ (or $x^0_{t+1} = x^0_t = \mu_x$), the decentralized follower strategy steers *all the followers* to $\bar{x}_1$ (respectively, to $\mu_x$) as $n \to \infty$ (for a fixed finite horizon $T$).
- **Note**: Under Assumption 1 ($R_t \succ 0$), every follower control gain $\breve{L}_t$ and $\bar{L}^{2,2}_t$ is bounded uniformly in $n$, and each follower $i$ is initialized independently with variance $\Sigma_x$ and driven by independent local process noise $w^i_t$ with variance $\Sigma_w$. Consequently, for any fixed finite horizon $T$ (in particular $T = 2$), the individual deviation $x^i_2 - x^0_2$ retains strictly positive $O(1)$ variance as $n \to \infty$ and does not converge to $0$ in $L^2$ or in probability; rather, it is the *empirical mean field* $\bar{x}_t = \frac{1}{n}\sum_{i=1}^n x^i_t$ that tracks the reference trajectory at rate $O(1/n)$ (and converges almost surely to $\mu_x$ at $t = 1$ by the strong law of large numbers).
- **Counterexample**: In `Papers/arxiv_2012_00260/Counterexamples.lean`, `Papers.arxiv_2012_00260.leaderlessCounterexampleModel` constructs an explicit scalar $T = 2$ leaderless model satisfying `IsLeaderless 2`, `SatisfiesPosAssump 2`, and `SatisfiesNoiseAssump` with $\Sigma_x = 1$ and $\Sigma_w = 0$. Theorems `Papers.arxiv_2012_00260.leaderlessCounterexampleMean_not_tendsto_l2` and `Papers.arxiv_2012_00260.leaderlessCounterexampleEmp_not_tendsto_l2` (together with their in-measure counterparts) prove that for every $n > 0$ and every follower $i \in \mathrm{Fin}\,n$:
  $$\mathbb{E}\big[(x^i_2 - \mu_x)^2\big] = \frac{1}{9}, \qquad \mathbb{E}\big[(x^i_2 - \bar{x}_1)^2\big] = \frac{1}{9}\Big(1 - \frac{1}{n}\Big) \xrightarrow{n \to \infty} \frac{1}{9} > 0.$$
- **Formalization**: In `Papers/arxiv_2012_00260/Leaderless.lean`, `Papers.arxiv_2012_00260.leaderless_proposedStrategy_isEpsOptimal` establishes $O(1/n)$ team-cost near-optimality of the communication-free strategy, `Papers.arxiv_2012_00260.leaderless_slln_empMean_tendsto_ae` proves almost-sure convergence $\bar{x}_1(\omega) \to \mu_x$ as $n \to \infty$ via the strong law of large numbers, and `Papers.arxiv_2012_00260.leaderless_meanField_tracking_cov_bound` proves the $O(1/n)$ reference-substitution covariance bound $\mathrm{Cov}_P(\bar{x}_1 - \mu_x) = n^{-1}\Sigma_x$.

---

### 3. Zero-Mean Leader Noise and $L^2$ Leader Regularity (`SatisfiesNoiseAssump`)

- **Source location**: `Finalextended.tex` (`arXiv:2012.00260v1`), Section III, Assumption 2, Problem 1, and Theorem 2.
- **Note**: Assumption 2 specifies that the followers' initial states $x^i_1$ are i.i.d. with mean $\mu_x$ and finite covariance $\Sigma_x$, and that the followers' local noises $w^i_t$ are i.i.d. with zero mean and finite covariance $\Sigma_w$, without explicitly imposing $\mathbb{E}[w^0_t] = 0$ or $L^2$ integrability on the leader primitives $(x^0_1, w^0_t)$. When $\mathbb{E}[w^0_t] \neq 0$, a constant offset in $u^0_t$ can strictly reduce the team cost below the zero-bias linear feedback law in eqs. (13)–(14), breaking global optimality of $J_T^*$.
- **Formalization**: `Papers.arxiv_2012_00260.SatisfiesNoiseAssump` in `Papers/arxiv_2012_00260/Defs.lean` explicitly includes zero-mean leader noise $\mathbb{E}[w^0_t] = 0$ and $L^2$ regularity of $x^0_1$ and $w^0_t$, which are necessary for the finite-horizon stochastic LQR completion of squares and global optimality of `optimalTeamCost` (`Papers.arxiv_2012_00260.optimalTeamCost_le_teamCost`).

---

### 4. Positive-Definite Leader Control Weight $R^0_t \succ 0$ in Remark 3 and Example 2

- **Source location**: `Finalextended.tex` (`arXiv:2012.00260v1`), Section II, Remark 3, and Section IV, Example 2.
- **Note**: Both Remark 3 and Example 2 set $R^0_t = 0$ together with $B^0_t = 0$, $D^0_t = 0$, and $Q^0_t = 0$ to specialize to a leaderless network. Literally setting $R^0_t = 0$ contradicts Assumption 1 ($R^0_t \succ 0$) and makes the Riccati control Hessian $\bar{B}_t^\top \bar{M}_{t+1} \bar{B}_t + \bar{R}_t$ singular. Because $B^0_t = 0$, any positive-definite $R^0_t \succ 0$ already forces the leader feedback gains $\bar{L}^{1,1}_t = 0$, $\bar{L}^{1,2}_t = 0$ and leader action $u^0_t = 0$ identically while keeping the Riccati recursion well-posed.
- **Formalization**: `Papers.arxiv_2012_00260.LeaderFollowerModel.IsLeaderless` in `Papers/arxiv_2012_00260/Leaderless.lean` drops the condition $R^0_t = 0$ (retaining $B^0_t = 0$, $D^0_t = 0$, $Q^0_t = 0$ alongside Assumption 1's $R^0_t \succ 0$), and `Papers.arxiv_2012_00260.example2Model` in `Papers/arxiv_2012_00260/Examples.lean` replaces $R^0_t = 0$ with an arbitrary parameter $r_0 > 0$ (while keeping the unstated initial follower covariance $\Sigma_x$ explicit).

---

### 5. Leader-History-Dependent Admissible Strategies (`DecentralizedStrategy`) and Assumption 3

- **Source location**: `Finalextended.tex` (`arXiv:2012.00260v1`), Section II, eqs. (3)–(4) and Problem 1; Section III, Assumption 3 and eqs. (18)–(20).
- **Note**: Equations (3)–(4) state memoryless decentralized control laws $u^0_t = g^0_t(x^0_t)$ and $u^i_t = g^i_t(x^i_t, x^0_t)$. However, the proposed strategy in eqs. (18)–(20) uses the auxiliary mean-field estimate $z_t$, which is initialized at $z_1 = \mu_x$ and propagated recursively via $z_{t+1} = (A_t + B_t \bar{L}^{2,2}_t + D_t) z_t + (B_t \bar{L}^{2,1}_t + E_t) x^0_t$, and therefore depends on the leader-state history $x^0_{1:t}$ rather than only on $x^0_t$. In addition, Assumption 3 enumerates the $n$-independent model matrices but inadvertently omits $P_t$ and $H_t$ from that list.
- **Formalization**: `Papers.arxiv_2012_00260.DecentralizedStrategy` in `Papers/arxiv_2012_00260/Defs.lean` extends the admissible strategy class from memoryless eqs. (3)–(4) to measurable leader-history-dependent decentralized laws, ensuring that the proposed $z_t$-based strategy in eqs. (18)–(20) is admissible (`Papers.arxiv_2012_00260.isAdmissibleStrategy_proposedStrategy`) under the same $n$-link leader-to-follower communication topology (Remark 1) and global optimality lower bound (`Papers.arxiv_2012_00260.optimalTeamCost_le_teamCost`). All model matrices in `LeaderFollowerModel`, including $P_t$ and $H_t$, are independent of $n$.

## Source & Attribution

- **Title**: *Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for Linear Quadratic Mean-Field Teams*
- **Author(s)**: Mohammad M. Baharloo, Jalal Arabneydi, Amir G. Aghdam
- **Copyright**: Copyright © 2020 Mohammad M. Baharloo, Jalal Arabneydi, Amir G. Aghdam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.00260 (`arXiv:2012.00260v1`, carrying the banner *Proceedings of IEEE Conference on Decision and Control, 2018*); arXiv `math.OC` (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations are placed strictly inside `namespace Papers.arxiv_2012_00260`, exported via `Papers/arxiv_2012_00260.lean`, and proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes & adjusted formulations**: Mathematical discrepancies and standing-assumption adjustments in `arXiv:2012.00260v1` (`Finalextended.tex`) are documented in `## Formalization Notes`, with counterexamples in `Papers/arxiv_2012_00260/Counterexamples.lean` and adjusted formulations across the submodules:
  1. Lemma 3 and Theorem 1 omit the decoupled-leader condition $D^0_t = 0$: when $D^0_t \neq 0$, the cross-terms between $(x^0_t, z_t)$ and $(e^0_t, e_t, \zeta_t)$ do not vanish in general and the decoupled trace formula can even become negative (`coupledCounterexample_refutes_unguarded_lemma3_and_theorem1`), whereas Lemma 3 and Theorem 1 hold verbatim when $D^0_t = 0$ (`DecoupledErrorCost.lean`), and the exact positive-semidefinite discrepancy identity in terms of $\zeta_t = \bar{x}_t - z_t$ holds for all $D^0_t$ (`PerformanceGap.lean`), preserving the $O(1/n)$ near-optimality bound of Theorem 2 (`MainTheorems.lean`).
  2. Corollary 1 claims individual follower convergence $x^i_t \to \bar{x}_1$ (or $\mu_x$) as $n \to \infty$ at fixed horizon $T$: under Assumption 1 ($R_t \succ 0$), individual follower states retain $O(1)$ variance at fixed $T$ (`leaderlessCounterexampleMean_not_tendsto_l2`, `leaderlessCounterexampleEmp_not_tendsto_l2`), whereas the empirical mean field $\bar{x}_t$ tracks the reference at rate $O(1/n)$ and $\bar{x}_1(\omega) \to \mu_x$ almost surely by the strong law of large numbers (`Leaderless.lean`).
  3. Standing assumptions are made mathematically complete by including zero-mean leader noise $\mathbb{E}[w^0_t] = 0$ and $L^2$ leader regularity in `SatisfiesNoiseAssump`, keeping $R^0_t \succ 0$ in `IsLeaderless` (Remark 3) and `example2Model` (Example 2), allowing leader-history recall in `DecentralizedStrategy` so the $z_t$-based strategy in eqs. (18)–(20) is admissible, and keeping $P_t, H_t$ independent of $n$ in `LeaderFollowerModel`.
- **Boundary**: Numerical Monte Carlo simulation plots (Figures 1–2 of Section IV) are empirical illustrations rather than mathematical theorems; the system models, positivity/leaderless verifications, and near-optimality instantiations for Examples 1 and 2 are formalized in `Examples.lean`.

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2012_00260.lean`](Papers/arxiv_2012_00260/) | Root umbrella re-exporting all 10 submodules |
| [`Papers/arxiv_2012_00260/StochasticLQR.lean`](Papers/arxiv_2012_00260/StochasticLQR.lean) | $L^2$ bilinear expectation helpers, ensemble-mean SLLN/covariance lemmas, backward Lyapunov recursion `lyapunovBackwardTV`, and finite-horizon stochastic LQR completion of squares |
| [`Papers/arxiv_2012_00260/Defs.lean`](Papers/arxiv_2012_00260/Defs.lean) | `LeaderFollowerModel`, star communication graph & Remark 1 (`leaderFollowerStarGraph`), primitive random variables, admissible decentralized/memoryless strategies, stage/process/team costs, and $\varepsilon(n)$-optimality |
| [`Papers/arxiv_2012_00260/ErrorDynamics.lean`](Papers/arxiv_2012_00260/ErrorDynamics.lean) | Riccati gains ($\breve{L}_t, \bar{L}_t$), globally optimal & proposed decentralized strategies, error coordinates ($e^0_t, e_t, \zeta_t, \breve{x}^i_t, \breve{u}^i_t$), coupled/decoupled Lyapunov matrices ($\hat{M}_t, \tilde{M}_t$), and Lemmas 1 & 2 |
| [`Papers/arxiv_2012_00260/Counterexamples.lean`](Papers/arxiv_2012_00260/Counterexamples.lean) | Explicit $T = 2$ counterexamples refuting unguarded Lemma 3 / Theorem 1 when $D^0_1 \neq 0$ and individual-follower $L^2$/in-measure convergence in Corollary 1 |
| [`Papers/arxiv_2012_00260/NearOptimality.lean`](Papers/arxiv_2012_00260/NearOptimality.lean) | Orthogonal cost decomposition (`stageCost_eq_bar_add_breve`), $L^2$ bounds (`isAdmissibleStrategy_proposedStrategy`, `memLp_opt_all`), and past-vs-step measurability/independence lemmas |
| [`Papers/arxiv_2012_00260/PerformanceGap.lean`](Papers/arxiv_2012_00260/PerformanceGap.lean) | Exact performance discrepancy identity $J_T(\mathbf{g}^*_\varepsilon) - J_T^* = \mathbb{E}[\sum_{t=1}^T \zeta_t^\top \hat{Q}_t \zeta_t] = n^{-1}\mathrm{tr}(\Sigma_x \hat{M}_1) + n^{-1}\sum_{t=1}^{T-1}\mathrm{tr}(\Sigma_w \hat{M}_{t+1}) \ge 0$ for arbitrary $D^0_t$ |
| [`Papers/arxiv_2012_00260/DecoupledErrorCost.lean`](Papers/arxiv_2012_00260/DecoupledErrorCost.lean) | Leader-vs-follower independence and exact error cost representations (Lemma 3 and Theorem 1) under $D^0_t = 0$ |
| [`Papers/arxiv_2012_00260/MainTheorems.lean`](Papers/arxiv_2012_00260/MainTheorems.lean) | Global optimality $J_T^* \le J_T(\mathbf{g})$ over all admissible decentralized strategies and $O(1/n)$ near-optimality (Theorem 2, general and decoupled) |
| [`Papers/arxiv_2012_00260/Leaderless.lean`](Papers/arxiv_2012_00260/Leaderless.lean) | Communication-free leaderless specialization (Remark 3) and mean-field consensus / SLLN bounds (Corollary 1) |
| [`Papers/arxiv_2012_00260/Examples.lean`](Papers/arxiv_2012_00260/Examples.lean) | System models, joint positivity/leaderless verifications, and near-optimality instantiations for Examples 1 and 2 (Section IV) |

## Paper-to-Lean Correspondence

| Paper Result (`Finalextended.tex`) | Lean Declaration (`namespace Papers.arxiv_2012_00260`) |
| --- | --- |
| Remark 1 (minimal star-graph edges $n$) | `leaderFollowerStarGraph`, `connected_leaderFollowerStarGraph`, `ncard_edgeSet_leaderFollowerStarGraph`, `le_ncard_edgeSet_of_connected` |
| Lemma 1 (error recursion) | `errLeader_succ_eq`, `errOptMean_succ_eq`, `errPropMean_succ_eq`, `errVec_succ_eq` |
| Lemma 2 (follower mean-deviation equality) | `breveX_eq_breveS`, `breveU_eq_breveV` |
| Lemma 3 (error cost quadratic form, $D^0_t = 0$) | `teamCost_sub_optimalTeamCost_eq_tildeQ_of_d0_eq_zero` |
| Theorem 1 (error cost trace formula, $D^0_t = 0$) | `teamCost_sub_optimalTeamCost_eq_trace_tildeM_of_d0_eq_zero` |
| Exact performance discrepancy (general $D^0_t$) | `teamCost_sub_optimalTeamCost_eq_hatQ`, `teamCost_sub_optimalTeamCost_eq_trace_hatM`, `teamCost_sub_optimalTeamCost_nonneg` |
| Theorem 2 (global optimality & $O(1/n)$ near-optimality) | `optimalTeamCost_le_teamCost`, `proposedStrategy_isEpsOptimalStrategyFamily`, `proposedStrategy_isEpsOptimalStrategyFamily_of_d0_eq_zero` |
| Remark 3 (leaderless vanishing gains & trajectory) | `leaderless_barB_eq`, `leaderless_barQ_eq`, `leaderless_barL11_eq_zero`, `leaderless_barL12_eq_zero`, `leaderless_propLeaderControl_eq_zero`, `leaderless_propLeaderState_eq` |
| Corollary 1 (leaderless $O(1/n)$ optimality & SLLN) | `leaderless_proposedStrategy_isEpsOptimal`, `leaderless_slln_empMean_tendsto_ae`, `leaderless_meanField_tracking_cov_bound` |
| Section IV, Example 1 ($n = 1000, T = 40$) | `example1Model`, `satisfiesPosAssump_example1Model`, `example1_nearOptimality` |
| Section IV, Example 2 ($n = 100, T = 40$) | `example2Model`, `isLeaderless_example2Model`, `satisfiesPosAssump_example2Model`, `example2_nearOptimality` |
