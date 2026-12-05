# Asymmetric Information Acquisition Games (`arXiv:2009.02053v1`)

Lean 4 formalization of Vartika Singh and Veeraruna Kavitha, *"Asymmetric Information Acquisition
Games"* (`arXiv:2009.02053v1`, https://arxiv.org/abs/2009.02053), verified in `namespace
Papers.arxiv_2009_02053` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero custom axioms or external megatheorems.

## Formalization Notes

The notes below record four statement discrepancies identified during the Lean 4 formalization of
Vartika Singh and Veeraruna Kavitha, *"Asymmetric Information Acquisition Games"*
(`arXiv:2009.02053v1`, https://arxiv.org/abs/2009.02053). Each item cites the compiled LaTeX
source, explains the mathematical mechanism, states the exact formalized counterpart, and points
to an explicit compiling counterexample in `Papers/arxiv_2009_02053/Errata.lean` constructed on a
valid multi-player acquisition game (`AcquisitionGameParams` satisfying `IsValidGameParams`) under
standard Lean axioms.

---

### 1. Post-Lock-1 Optimizer Uniqueness Boundaries in Theorem 6 (`ReducedGame.tex:116-138`)

- **Source statement**: Theorem 6(ii) (`ReducedGame.tex:128-136`) asserts unconditionally that for
  any starting epoch $t \in [0, T]$, the backward-recursive post-lock-1 threshold profile
  $\bm{\theta}_{-1}^{i*} = (\theta_2^{i*}, \dots, \theta_M^{i*})$ defined in Eq. (17) is the unique
  maximizer of $\gamma_2^i(\bm{\theta}_{-1}^i; t)$, i.e. $\Upsilon_2^{i*}(t) = \bar{\Upsilon}_2^i(t)$
  is attained uniquely at $\bm{\theta}_{-1}^{i*}$.
- **Boundary behavior**: Attainment $\Upsilon_2^{i*}(t) = \bar{\Upsilon}_2^i(t)$ holds
  unconditionally (`Thm_Upsilon_two_part2`), whereas uniqueness of the maximizing thresholds
  requires two boundary conditions:
  1. **Critical reward $c_k^i = \nu$**: When $M = 2$ and $c_2^i = \nu$, the stage-2 integrand
     $(c_2^i - \nu)\beta^i e^{-\beta^i s}$ vanishes identically, so $\theta_2^{i*} = 0$ and every
     threshold $\theta_2 \in [0, T]$ attains $\gamma_2^i(\theta_2; 0) = 0 = \Upsilon_2^{i*}(0)$.
  2. **Starting epoch $t \ge \theta_k^{i*}$**: Even when $c_k^i \ne \nu$ (for instance $c_2^i < \nu$,
     where $\theta_2^{i*} = 0$), at any starting epoch $t \in (0, T]$ the truncated threshold
     control $\Gamma_{\theta_2; t}$ is identically zero on $[t, T]$ for every $\theta_2 \in [0, t]$,
     so every $\theta_2 \in [0, t]$ attains $\gamma_2^i(\theta_2; t) = 0 = \Upsilon_2^{i*}(t)$.
- **Formalized statements**:
  - `Papers.arxiv_2009_02053.Thm_Upsilon_two_part1` and
    `Papers.arxiv_2009_02053.Thm_Upsilon_two_part2` (`ReducedGame.lean`): unconditional
    strict decrease on $[0, \theta_k^{i*}]$, vanishing on $[\theta_k^{i*}, T]$, and attainment
    $\Upsilon_2^{i*}(t) = \bar{\Upsilon}_2^i(t)$ for all $t \in [0, T]$.
  - `Papers.arxiv_2009_02053.Thm_Upsilon_two_unique` (`ReducedGame.lean`): uniqueness of the
    maximizing thresholds for any starting epoch $0 \le t$ satisfying `t < thetaOptPost p i k` and
    `lockReward p i k ≠ p.tradeoff` for all $1 \le k < M$.
  - Counterexamples: `Papers.arxiv_2009_02053.erratum_thm6_nonunique_at_critical_reward`
    (`erratumThm6CriticalGame`: $n = 2$, $M = 2$, $T = 2$, $\nu = 1$, $\beta^i = 1$,
    $c_1^i = 2$, $c_2^i = 1$) and
    `Papers.arxiv_2009_02053.erratum_thm6_nonunique_past_threshold`
    (`erratumThm6PastThresholdGame`: $n = 2$, $M = 2$, $T = 4$, $\nu = 2$, $\beta^i = 1$,
    $c_1^i = 3$, $c_2^i = 1$, evaluated at $t = 1$).

---

### 2. Sign Condition for Concavity of $\gamma^i(\theta_1^i; \theta_1^{-i})$ in Eq. (18) (`ReducedGame.tex:322-326`)

- **Source statement**: After computing
  $$\frac{\partial \gamma^i}{\partial \theta_1^i}
    = \Big( (c_1^i + \Upsilon_2^{i*}(\theta_1^i)) \prod_{j \ne i} e^{-\beta^j (\theta_1^i \wedge \theta_1^j)}
      - \nu \Big) \beta^i e^{-\beta^i \theta_1^i}$$
  in Eq. (18), `ReducedGame.tex:323-325` concludes that because the derivative is a product of
  decreasing functions, it is strictly decreasing in $\theta_1^i$, making
  $\theta_1^i \mapsto \gamma^i(\theta_1^i; \theta_1^{-i})$ a strictly concave function on $[0, T]$.
- **Boundary behavior**: The bracketed marginal net reward
  $w_i(t) - \nu := (c_1^i + \Upsilon_2^{i*}(t)) \prod_{j \ne i} e^{-\beta^j (t \wedge \theta_1^j)} - \nu$
  is antitone in $t$, and $\beta^i e^{-\beta^i t} > 0$ is strictly decreasing in $t$. However,
  when $w_i(t) - \nu < 0$ (for example when $c_1^i + \Upsilon_2^{i*}(0) < \nu$), multiplying a
  negative non-increasing function by the positive strictly decreasing exponential
  $\beta^i e^{-\beta^i t}$ produces a strictly *increasing* derivative, so $\gamma^i$ is strictly
  convex rather than concave on $[0, T]$. Notice that global optimality of the threshold
  $\theta_1^{i*} = \inf \{ t \in [0, T] : w_i(t) \le \nu \}$ relies only on the single-crossing
  sign change of $w_i(t) - \nu$, not on global concavity of $\gamma^i$.
- **Formalized statements**:
  - `Papers.arxiv_2009_02053.isReducedGameBestResponse_of_oneDim` (`ReducedGame.lean`): proves
    global optimality of the threshold best response directly from antitonicity of the stage-0
    weight without assuming concavity.
  - Counterexample: `Papers.arxiv_2009_02053.erratum_nonConcaveGame_deriv_strictMonoOn` and
    `Papers.arxiv_2009_02053.erratum_reducedOneDimPayoff_not_concaveOn` (`Errata.lean`,
    `erratumNonConcaveGame`: $n = 2$, $M = 1$, $T = 2$, $\nu = 2$, $\beta^i = 1$, $c_1^i = 1$).

---

### 3. Non-Degeneracy Conditions for Uniqueness of Pure Nash Equilibrium in Theorem 7 and Eq. (19) (`ReducedGame.tex:327-337`)

- **Source statement**: Theorem 7 (`ReducedGame.tex:327-337`) states unconditionally that the
  reduced game $G$ admits a unique pure Nash equilibrium, given by the post-lock-1 thresholds of
  Theorem 6 together with the unique solution of the stage-0 fixed-point equation Eq. (19).
- **Boundary behavior**: While the coupled stage-0 fixed-point system Eq. (19) always admits a
  **unique** solution $\bm{\theta}_1^* \in [0, T]^n$ for every valid game
  (`existsUnique_isLockZeroFixedPoint`), and pairing $\bm{\theta}_1^*$ with Theorem 6's
  post-lock-1 thresholds always yields a pure Nash equilibrium of both $G$ and the full stochastic
  game (`thm_unique_NE_existence`), pure Nash equilibria of $G$ need not be unique in degenerate
  regimes — even when $c_1^i > \nu$:
  - In a symmetric 2-player, 1-lock game ($M = 1$) with $c_1^1 = c_1^2 = 2$, $\nu = 1$,
    $\beta^1 = \beta^2 = 1$, and $T = 5$, the unique solution of Eq. (19) is
    $(\log 2, \log 2)$. Yet the asymmetric profile $(\log 2, 5)$ is *also* a pure Nash equilibrium
    of both $G$ and the full stochastic game: against $\theta_1^2 = 5$, player 1's marginal weight
    is $2 e^{-t}$, crossing $\nu = 1$ uniquely at $t = \log 2$; against $\theta_1^1 = \log 2$,
    player 2's marginal weight $2 e^{-(t \wedge \log 2)}$ equals $\nu = 1$ identically on the flat
    plateau $[\log 2, 5]$, so $\theta_1^2 = 5$ attains the exact same maximum payoff as
    $\theta_1^2 = \log 2$.
  - When $M > 1$ and $c_2^i > \nu$ for all $i$, $\Upsilon_2^{i*}(t)$ is strictly decreasing on
    $[0, T]$, which eliminates this flat plateau and forces $\theta_1^i = \theta_1^{i*}$ at every
    pure Nash equilibrium of $G$ (`lockZeroThresholds_eq_of_isReducedGameNashEquilibrium`); full
    uniqueness across post-lock-1 coordinates then also requires $\theta_1^{i*} > 0$ (ensured by
    $c_1^i + \Upsilon_2^{i*}(0) > \nu$) and $c_k^i > \nu$ for $k \ge 2$ so lock 2 is reached with
    positive probability.
- **Formalized statements**:
  - `Papers.arxiv_2009_02053.existsUnique_isLockZeroFixedPoint` and
    `Papers.arxiv_2009_02053.thm_unique_NE_existence` (`NashEquilibrium.lean`): unconditional
    existence and uniqueness of the Eq. (19) fixed point and pure Nash equilibrium
    sufficiency in both $G$ and the full game.
  - `Papers.arxiv_2009_02053.lockZeroThresholds_eq_of_isReducedGameNashEquilibrium` and
    `Papers.arxiv_2009_02053.thm_unique_NE` (`NashEquilibrium.lean`): sharp uniqueness of pure
    Nash equilibrium in $G$ under $M > 1$, $c_k^i > \nu$ ($k \ge 2$), and
    $c_1^i + \Upsilon_2^{i*}(0) > \nu$.
  - Counterexample: `Papers.arxiv_2009_02053.erratum_thm7_multiple_reduced_and_full_NE`
    (`Errata.lean`, `erratumMultipleNEGame`: $n = 2$, $M = 1$, $T = 5$, $\nu = 1$, $\beta^i = 1$,
    $c_1^i = 2$, exhibiting distinct equilibria `symNEProfile = (log 2, log 2)` and
    `asymNEProfile = (log 2, 5)` in both the reduced and full games).

---

### 4. Top-Player ($i = n - 1$) Boundary in the Monotone-Reward Recursion Eq. (20) (`ReducedGame.tex:427-433`)

- **Source statement**: For players ordered by decreasing rewards ($c_k^i \ge c_k^{i+1}$ for each
  $i$, with $c_M^n \ge M\nu$, equal maximum rates $\beta$, and
  $\bar{c}_1^m := \sum_{l=1}^M c_l^m$), Eq. (20) writes the backward recursion
  $$\theta_1^{(n-i)*} = \frac{-\log\!\left(\frac{\nu}{\bar{c}_1^{n-i} - (M-1)\nu}\right) - \beta \sum_{j=n-i+1}^n \theta_1^{j*}}{(n - i - 1)\beta}$$
  and states (`ReducedGame.tex:431-432`) that this solution is exact when $M = 1$.
- **Boundary behavior**: At the final step $i = n - 1$ (corresponding to the highest-reward player
  $n - i = 1$, with $\bar{c}_1^1 = c_1^1$ when $M = 1$), all $n - 1$ higher-indexed (lower-reward)
  opponents have already stopped by $\theta_1^{2*}$, so zero opponents remain active on
  $(\theta_1^{2*}, T]$ and the formula denominator $(n - i - 1)\beta = 0$ vanishes while the
  numerator equals $\log(c_1^1 / c_1^2) > 0$ whenever $c_1^1 > c_1^2 > \nu$. Because player 1 faces
  constant survival probability $\prod_{j \ge 2} e^{-\beta \theta_1^{j*}} = \nu / c_1^2$ on
  $[\theta_1^{2*}, T]$, player 1's marginal net reward on $[\theta_1^{2*}, T]$ is
  $(c_1^1 / c_1^2 - 1)\nu$: when $c_1^1 > c_1^2$ it stays strictly positive up to $T$, so the true
  equilibrium threshold saturates the horizon bound $\theta_1^{1*} = T$ (and when $c_1^1 = c_1^2$,
  the threshold is $\theta_1^{2*}$).
- **Formalized statements**:
  - `Papers.arxiv_2009_02053.monotoneLockZeroThreshold`,
    `Papers.arxiv_2009_02053.monotoneLockZeroThresholdTop`,
    `Papers.arxiv_2009_02053.monotoneLockZeroProfile_fixedPoint`,
    `Papers.arxiv_2009_02053.monotoneLockZeroProfile_isReducedGameNashEquilibrium`, and
    `Papers.arxiv_2009_02053.monotoneLockZeroProfile_isFullGameNashEquilibrium`
    (`SpecialCases.lean`): formalize the recursion for $m \ge 1$ (one-indexed $2 \le m \le n$)
    together with the exact top-player value ($T$ when $c_1^0 > c_1^1$, $\theta_1^{1*}$ when
    $c_1^0 = c_1^1$), proving exact fixed-point and reduced/full-game Nash equilibrium properties
    for $M = 1$.
  - Counterexample:
    `Papers.arxiv_2009_02053.erratum_eqn_NE_large_T_top_player_zero_denom` (`Errata.lean`,
    `erratumMonotoneTopPlayerGame`: $n = 2$, $M = 1$, $T = 5$, $\nu = 1$, $\beta = 1$,
    $c_1^0 = 3 > c_1^1 = 2 > 1$, proving $(n - i - 1)\beta = 0$,
    $-\log(\nu / c_1^0) - \beta \log(c_1^1 / \nu) = \log(3 / 2) > 0$, and uniqueness of
    `IsReducedGameNashEquilibrium` at `monotoneTopNEProfile = (5, log 2)`).

## Source & Attribution

- **Title**: *Asymmetric Information Acquisition Games*
- **Author(s)**: Vartika Singh, Veeraruna Kavitha
- **Copyright**: Copyright © 2020 Vartika Singh, Veeraruna Kavitha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.02053 (`arXiv:2009.02053v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and analytical special
cases in the compiled LaTeX source (`CDC_Partial_2M_Locks.tex`, `ReducedGame.tex`,
`kav_appendix.tex`, and `Appendix_2M_locks.tex`) under standard Lean axioms:

1. **Stochastic Acquisition Game & Trajectory Disintegration** (`Model.lean`, `ContactTime.lean`,
   `TrajectoryPayoff.lean`):
   - $n$-player, $M$-lock ordered information acquisition games (`AcquisitionGameParams`,
     `IsValidGameParams`) over finite horizon $[0, T]$ with heterogeneous maximum Poisson contact
     rates $\beta^i > 0$, heterogeneous nonnegative lock rewards $c_k^i \ge 0$, and effort-cost
     trade-off parameter $\nu > 0$.
   - Non-homogeneous Poisson contact epochs (`contactTime`) constructed on the product exponential
     probability space `GameSampleSpace` (`MeasureTheory.Measure.pi` over
     `TauCeti.Probability.expMeasure 1`), survival functions, expected acquisition costs
     $1 - e^{-\bar{a}_k^i(T)}$, sequential decision states `decisionStateProcess`, Fubini
     disintegration of the full-game expected payoff (`acquisitionGamePayoff_eq_sum_stageUtility`),
     and constrained best responses / pure Nash equilibria (`GameTheory.IsBestResponseOn`,
     `GameTheory.IsNashEquilibriumOn`).
2. **Threshold Dominance, Single-Stage HJB Viscosity Theory & Dynamic Programming**
   (`StochasticDominance.lean`, `StageControl.lean`, `StageValueRegularity.lean`,
   `HamiltonJacobi.lean`, `HamiltonJacobiComparison.lean`, `DPVerification.lean`,
   `BellmanVerification.lean`, `BestResponseDP.lean`):
   - Effort-matched threshold dominance (Lemma 1, `lemma_earlier_control`) via `ProbabilityTheory.cdf`.
   - Initial-state factorization (Lemma 3, `lemma_3`), explicit threshold optimizer
     `optimalStageThreshold`, closed-form stage value `stageValueFun_eq_closedFormValue`, dynamic
     programming principle `stageValueFun_dpp`, and start-time monotonicity (Lemma 2,
     `stageValueFun_antitoneOn`, `dpValueFun_antitoneOn`).
   - Evolutive Hamilton–Jacobi–Bellman viscosity solution existence, polynomial-barrier comparison
     principle on $[0, T] \times \mathbb{R}$, uniqueness, Lipschitz regularity, and optimal control
     attainment (Theorem 3, `thm_existance`, built on `TauCeti.PDE.TouchesEvoFromAboveOn` and
     `TauCeti.PDE.TouchesEvoFromBelowOn`).
   - Full multi-stage Bellman verification (`dpValueFun_eq_sSup_acquisitionGamePayoff`), existence
     of threshold ($T$-) and $M$-thresholds ($MT$-) best responses (Theorems 1 and 2,
     `Thm_threshold_policy`, `thm_monotonocity_of_thrshold`), time-coincidence of optimal stage
     controls (Theorem 4, `theoerem_coincidence`), and finite $M$-policy open-loop generation
     (Corollary 5, `cor_finite_collection`).
3. **Reduced Game $G$, Equilibrium Fixed-Point System & Special Cases** (`ReducedGame.lean`,
   `NashEquilibrium.lean`, `SpecialCases.lean`, `Errata.lean`):
   - Strategic equivalence between $MT$-equilibria of the full stochastic game and pure Nash
     equilibria of the finite-dimensional reduced game $G$ on $[0, T]^M$
     (`isFullGameNashEquilibrium_mtStrategy_iff_reduced`).
   - Backward-recursive post-lock-1 optimal thresholds $\theta_k^{i*}$ and continuation values
     $\bar{\Upsilon}_k^i(t) = \Upsilon_k^{i*}(t)$, strict monotonicity, and sharp uniqueness
     (Theorem 6, `Thm_Upsilon_two_part1`, `Thm_Upsilon_two_part2`, `Thm_Upsilon_two_unique`).
   - Unconditional existence and uniqueness of the coupled stage-0 fixed point Eq. (19) proved
     constructively via an active-set water-filling recursion
     (`existsUnique_isLockZeroFixedPoint`), pure Nash equilibrium sufficiency in both $G$ and the
     full stochastic game (`thm_unique_NE_existence`), and sharp uniqueness of pure Nash
     equilibrium in $G$ (Theorem 7, `thm_unique_NE`).
   - Symmetric large-$T$ continuation and equilibrium limits, monotone-reward closed-form recursion
     and exact single-lock equilibrium (Eq. (20)), intended-domain non-vacuity witness
     (`concreteTwoLockAsymmetricGame`), and compiling boundary counterexamples documented in
     `## Formalization Notes`.

Section 5 (`ReducedGame.tex:436-578`, *Numerical Examples*) discusses illustrative parameter plots
whose analytical threshold and equilibrium properties are covered by `NashEquilibrium.lean` and
`SpecialCases.lean`.

## Module Overview

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_2009_02053/Model.lean` | Game parameters, admissible/threshold/$MT$ strategies, survival & stage utilities |
| `Papers/arxiv_2009_02053/ContactTime.lean` | Exponential-clock contact epochs, survival law, and expected effort cost |
| `Papers/arxiv_2009_02053/StochasticDominance.lean` | Lemma 1: effort-matched threshold stochastic dominance |
| `Papers/arxiv_2009_02053/TrajectoryPayoff.lean` | Decision state process, Fubini payoff disintegration, full-game best responses & NE |
| `Papers/arxiv_2009_02053/StageControl.lean` | Single-stage optimal control, Lemma 3, closed-form value, DPP, and Lemma 2 |
| `Papers/arxiv_2009_02053/StageValueRegularity.lean` | Smooth space-time extension and Lipschitz regularity of `stageValueFun` |
| `Papers/arxiv_2009_02053/HamiltonJacobi.lean` | HJB Hamiltonian and viscosity solution verification |
| `Papers/arxiv_2009_02053/HamiltonJacobiComparison.lean` | Polynomial-barrier HJB comparison principle, uniqueness, and Theorem 3 |
| `Papers/arxiv_2009_02053/DPVerification.lean` | Multi-stage DP recursion, stagewise Theorem 3 & Lemma 2, stage-0 Bellman identity |
| `Papers/arxiv_2009_02053/BellmanVerification.lean` | Stage-$(m+1)$ Bellman induction and full-game DP verification |
| `Papers/arxiv_2009_02053/BestResponseDP.lean` | Theorems 1, 2, 4 and Corollary 5 |
| `Papers/arxiv_2009_02053/ReducedGame.lean` | Reduced game $G$, full-to-reduced NE equivalence, and Theorem 6 |
| `Papers/arxiv_2009_02053/NashEquilibrium.lean` | Eq. (19) fixed-point existence/uniqueness and Theorem 7 |
| `Papers/arxiv_2009_02053/SpecialCases.lean` | Symmetric large-$T$ limits, monotone-reward closed form, and non-vacuity witness |
| `Papers/arxiv_2009_02053/Errata.lean` | Compiling counterexamples on valid games accompanying `## Formalization Notes` |

## Source-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) (`Papers.arxiv_2009_02053`) |
|:--- |:--- |:--- |
| Full-game payoff disintegration | Eq. (7) (`CDC_Partial_2M_Locks.tex:222-225`) | `acquisitionGamePayoff_eq_sum_stageUtility` |
| Theorem 1 | `CDC_Partial_2M_Locks.tex:272-277` | `Thm_threshold_policy` |
| Theorem 2 | `CDC_Partial_2M_Locks.tex:281-284` | `thm_monotonocity_of_thrshold` |
| Theorem 3 | `CDC_Partial_2M_Locks.tex:387-395` | `thm_existance`, `dpStage_thm3` |
| DP verification remark | Eq. (8) (`CDC_Partial_2M_Locks.tex:327-332`, `398-400`) | `acquisitionGamePayoff_le_dpValueFun`, `acquisitionGamePayoff_eq_dpValueFun_of_stageOptimal`, `dpValueFun_eq_sSup_acquisitionGamePayoff` |
| Lemma 1 | `CDC_Partial_2M_Locks.tex:405-416` | `lemma_earlier_control` |
| Lemma 2 | `CDC_Partial_2M_Locks.tex:424-430` | `stageValueFun_antitoneOn`, `dpValueFun_antitoneOn` |
| Theorem 4 | `CDC_Partial_2M_Locks.tex:488-493` | `theoerem_coincidence` |
| Corollary 5 | `CDC_Partial_2M_Locks.tex:527-537` | `cor_finite_collection` |
| Lemma 3 | `Appendix_2M_locks.tex:409-432` | `lemma_3`, `stageControlObjective_eq_mul_exp`, `stageValueFun_eq_mul_exp`, `isOptimalStageControl_iff_zero` |
| Reduced-to-full NE equivalence | `ReducedGame.tex:45-64` | `isFullGameBestResponse_mtStrategy_iff_reduced`, `isFullGameNashEquilibrium_mtStrategy_iff_reduced` |
| Theorem 6 | Eq. (17) (`ReducedGame.tex:116-138`) | `Thm_Upsilon_two_part1`, `Thm_Upsilon_two_part2`, `Thm_Upsilon_two_unique` |
| Stage-0 fixed-point system | Eq. (19) (`ReducedGame.tex:327-337`) | `existsUnique_isLockZeroFixedPoint`, `thm_unique_NE_existence` |
| Theorem 7 | `ReducedGame.tex:327-337` | `thm_unique_NE`, `lockZeroThresholds_eq_of_isReducedGameNashEquilibrium` |
| Symmetric large-$T$ asymptotics | `ReducedGame.tex:342-378` | `thetaOptPost_symGameParams_two`, `barUpsilon_symGameParams_two`, `asymptoticUpsilon_eq_sum_sub`, `tendsto_barUpsilon_symGameParams`, `symLockZeroThreshold_isFullGameNashEquilibrium`, `tendsto_symLockZeroThreshold` |
| Monotone-reward closed form & $M=1$ NE | Eq. (20) (`ReducedGame.tex:381-433`) | `monotoneLockZeroThreshold_step`, `monotoneLockZeroThreshold_antitone`, `monotoneLockZeroProfile_fixedPoint`, `monotoneLockZeroProfile_isReducedGameNashEquilibrium`, `monotoneLockZeroProfile_isFullGameNashEquilibrium`, `tendsto_barUpsilon_of_gt_tradeoff` |

## Verification

```bash
lake build --no-ansi -q
lake exe runLinter --no-build Papers_arxiv_2009_02053
lake exe module-system Papers_arxiv_2009_02053
lake exe axioms --module Papers.arxiv_2009_02053.NashEquilibrium
```
