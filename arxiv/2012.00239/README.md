# Optimal Distributed Control for Leader-Follower Networks (`arXiv:2012.00239v1`)

## Formalization Notes

The notes below record statement discrepancies and formalization conventions identified while formalizing Jalal Arabneydi, Mohammad M. Baharloo, and Amir G. Aghdam, *"Optimal Distributed Control for Leader-Follower Networks: A Scalable Design"* (`arXiv:2012.00239v1`, 2020-11-30; source file `final1.tex`). Each substantive note below is accompanied by a machine-checked Lean counterexample in [Examples.lean](Papers/arxiv_2012_00239/Examples.lean).

---

### 1. Section IV, Assumption 3: Deviation Detectability Pair

- **Source statement** (`final1.tex`, lines 309–311): Assumption 3 requires that $(\sqrt{\beta} A, \sqrt{\beta} B)$ and $(\sqrt{\beta} \bar A, \sqrt{\beta} \bar B)$ be stabilizable, and that $(\sqrt{\beta} A, Q^{1/2})$ and $(\sqrt{\beta} \bar A, \bar Q^{1/2})$ be detectable.
- **Note**: Under the mean-field/deviation decoupling of Section III (Eq. (8)) and the deviation algebraic Riccati equation (Eq. (9)), the state weight of the deviation subsystem is $Q + P + H$, not $Q$. Assumption 2 (`final1.tex`, line 190) only requires $Q + P + H \succeq 0$ and $\bar Q \succeq 0$; it does not require $P + H \succeq 0$. Consequently, when $P + H$ cancels unstable directions observed by $Q^{1/2}$, the pair $(\sqrt{\beta} A, Q^{1/2})$ can be detectable while $(\sqrt{\beta} A, (Q + P + H)^{1/2})$ fails to be detectable. In that regime, the zero-initialized value-iteration limit `infBreveM` solves the deviation ARE (`IsPaperBreveARE`) without stabilizing the closed-loop deviation dynamics, and the ARE can admit multiple positive-semidefinite solutions.
- **Machine-checked counterexample** (`Examples.lean`, Section 3): For scalar `Fin 1` matrices at $\beta = 1/4$ with $A = 4$, $B = 2$, $Q = 1$, $P = 0$, $H = -1$, $R = 1$, $A^0 = D^0 = D = E = 0$, $B^0 = Q^0 = R^0 = 1$:
  - `erratum1_posWeights` verifies Assumption 2 (`IsPositiveStageWeights`), with $Q + P + H = 0$.
  - `erratum1_paperAssumptions` verifies literal Assumption 3 (`IsPaperInfiniteAssumptions`): $(\tfrac{1}{2} \cdot 4, 1)$ is detectable.
  - `erratum1_not_repaired` proves that `(√(1/4) • A, (Q + P + H)^{1/2}) = (2, 0)` fails detectability (`¬ IsRepairedInfiniteAssumptions`).
  - `erratum1_infBreveM_eq_zero`, `erratum1_zero_isPaperBreveARE`, and `erratum1_infBreveM_not_stabilizing` show that `infBreveM = 0` solves `IsPaperBreveARE` yet yields the unstable closed-loop matrix `!![2]`, whereas `!![3]` is a distinct stabilizing positive-semidefinite solution (`erratum1_three_isPaperBreveARE`, `erratum1_three_stabilizing`).
- **Resolution in Lean**: `InfiniteHorizon.lean` formalizes both the literal `IsPaperInfiniteAssumptions` (using `CFC.sqrt Q`) and the repaired `IsRepairedInfiniteAssumptions` (using `CFC.sqrt (Q + P + H)`). Existence and uniqueness of the stabilizing ARE solution (`existsUnique_stabilizing_paperBreveARE`) and Theorem 2 optimality (`InfiniteHorizonDiscounted.lean`, `ErgodicOptimality.lean`) are proved under `IsRepairedInfiniteAssumptions`. (Note that when $P \succeq 0$ and $H \succeq 0$, detectability of $(\sqrt{\beta} A, Q^{1/2})$ does imply detectability of $(\sqrt{\beta} A, (Q + P + H)^{1/2})$.)

---

### 2. Section IV, Unnumbered $J_\infty$ Objective and Theorem 2: Unaveraged Undiscounted Sum at $\beta = 1$

- **Source statement** (`final1.tex`, lines 301–308 and 321–338): For $\beta \in (0, 1]$, the unnumbered $J_\infty$ display in Section IV defines
  $$J_\infty = \mathbb{E}\Bigg[\sum_{t=1}^\infty \beta^{t-1}\Big(\text{stage cost at } t\Big)\Bigg],$$
  calling $\beta = 1$ the infinite-horizon undiscounted cost, and Theorem 2 states optimality of the stationary feedback strategy across $\beta \in (0, 1]$.
- **Note**: In the stochastic setting with persistent additive noise ($w^0_t, w^i_t$ having strictly positive steady-state variance), every measurable strategy incurs stage cost bounded below by a positive constant at every step $t \ge 1$. At $\beta = 1$, the unaveraged infinite series in $J_\infty$ diverges to $+\infty$ (`⊤`) for *every* admissible policy, so minimizing $J_\infty$ directly cannot distinguish the optimal feedback strategy from any other policy unless one replaces the unaveraged sum by the long-run ergodic average cost $\limsup_{T \to \infty} \frac{1}{T} J_T$ (or assumes summable noise variance as in the discounted case).
- **Machine-checked counterexample** (`Examples.lean`, Section 3): For the `n = 2`, scalar `Fin 1` system at $\beta = 1$ with $A^0 = D^0 = A = D = E = P = H = 0$, $B^0 = B = Q^0 = Q = R^0 = R = 1$, and i.i.d. $\mathcal{N}(0, 1)$ primitive noises (`erratum2A0`–`erratum2W`):
  - `erratum2_isPrimitiveNoise`, `erratum2_isPositiveStageWeights`, `erratum2_paperAssumptions`, and `erratum2_repairedAssumptions` prove that Assumptions 1, 2, literal Assumption 3, and amended Assumption 3 all hold.
  - `erratum2_infiniteCost_eq_top` and `erratum2_decentralizedInfiniteCost_eq_top` prove that for *every* measurable centralized strategy `g : CentralizedStrategy 2 (Fin 1) (Fin 1)` (and every measurable decentralized strategy, including `infOptimalStrategy`), the unaveraged $\beta = 1$ cost `centralizedInfiniteCostENNReal` ($J_\infty$) equals `⊤`.
- **Resolution in Lean**:
  - `InfiniteHorizonDiscounted.lean` proves Theorem 2 for `0 < β` under summable discounted primitive noise second moments (which holds automatically for any `β ∈ (0, 1)` when primitive noise second moments are uniformly bounded, see `_of_bounded`).
  - `ErgodicOptimality.lean` proves Theorem 2 at `β = 1` unconditionally for the standard ergodic average-cost functionals `centralizedErgodicCostENNReal` / `centralizedErgodicCost` (`limsup` of `T⁻¹ * J_T`) over all measurable centralized and decentralized strategies under uniformly bounded primitive noise second moments.

---

### 3. Minor Notational & Statement Notes (Non-Substantive)

- **Assumption 1 (`IsPrimitiveNoise`) implicit stochastic-LQR conventions**: Assumption 1 (`final1.tex`, lines 176–178) states only that the initial states and noise processes are mutually independent in time. Following standard stochastic-LQR conventions, `IsPrimitiveNoise` in `Basic.lean` additionally records measurability of the initial states and additive noises, finite second moments (`MemLp 2`), and zero-mean additive noises ($\mathbb{E}[w^0_t] = 0$, $\mathbb{E}[w^i_t] = 0$).
- **Theorem 1 (`final1.tex`, line 212) gain index range**: Theorem 1 writes $\{\breve L_t, \bar L_t\}_{t=1}^{T-1}$, whereas the sum in Problem 1 (Eq. (5)) runs over $t \in \mathbb{N}_T = \{1, \dots, T\}$. Since the terminal Riccati matrices vanish ($\breve M_{T+1} = 0$, $\bar M_{T+1} = 0$), the gains at the final stage $t = T$ (index `T - 1` in 0-based `ℕ`) are identically zero (`breveGain_last`, `barGain_last` in `FiniteHorizon.lean`). Applying the gain formula over all `t ∈ Finset.range T` yields zero optimal control at the terminal stage, which is consistent with $R^0_{T-1}, R_{T-1} \succ 0$ and zero terminal value-to-go.
- **Theorem 1 and Theorem 2 uniqueness scope**: Theorem 1 asserts that the optimal strategy is "linear and unique", while Theorem 2 uses the definite article ("the optimal control strategy"). In general stochastic LQR, if the closed-loop state distribution is supported on a proper subspace or event, two feedback laws that differ only outside the support of $(x^0_t, x_t)$ produce identical trajectories and identical costs. Accordingly, uniqueness holds almost everywhere along closed-loop trajectories at every stage (`centralizedFiniteCostENNReal_eq_optimal_iff`, `optimal_state_ae_eq_of_cost_eq`, and their infinite-horizon counterparts in `InfiniteHorizonDiscounted.lean`). For Theorem 2, this uniqueness holds in the discounted/summable-noise regime (`InfiniteHorizonDiscounted.lean`) rather than in the ergodic average-cost formulation (`ErgodicOptimality.lean`), where finite-horizon transient differences vanish under $\limsup_{T \to \infty} \frac{1}{T} J_T$.
- **Corollary 1 (`final1.tex`, line 294) square-dimension requirement and dummy summation index**: Inverting $\breve L_t \in \mathbb{R}^{d_u \times d_x}$ and $\bar L^{1,1}_t \in \mathbb{R}^{d_u \times d_x}$ in Corollary 1 implicitly requires square state and action dimensions ($d_x = d_u$), formalized via a common dimension type `d` in `FiniteHorizonConsensus.lean`, with invertibility required only on non-terminal stages `t + 1 < T` (since terminal gains vanish). In addition, the second sum in the formula for $u^i_t$ reuses $i$ as a dummy index: $\sum_{i=1}^n \lambda_t (x^0_t - x^i_t)$; in `FiniteHorizonConsensus.lean` (`consensusStrategy`), a fresh summation index `j` is used so `i` remains the fixed follower index.

## Source & Attribution

- **Title**: *Optimal Distributed Control for Leader-Follower Networks: A Scalable Design*
- **Author(s)**: Jalal Arabneydi, Mohammad M. Baharloo, Amir G. Aghdam
- **Copyright**: Copyright © 2020 Jalal Arabneydi, Mohammad M. Baharloo, Amir G. Aghdam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.00239 (`arXiv:2012.00239v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, assumptions, theorems, corollaries, remarks, and numerical example of `arXiv:2012.00239v1` (`final1.tex`) inside `namespace Papers.arxiv_2012_00239`.

- **Canonical carriers**: Built directly on `Matrix.PosDef` / `Matrix.PosSemidef`, `MeasureTheory`, `ProbabilityTheory.iIndepFun` / `IndepFun`, `Measure.infinitePi`, `TauCeti.Analysis.Matrix.Sqrt`, `TauCeti.Analysis.Matrix.QuadraticBounds`, and the Riccati/DARE APIs in `PaperLib.Optimization.Control.Riccati.{Basic,InfiniteHorizon}`.
- **Time-indexing convention**: Discrete stages $t \in \{1, \dots, T\}$ (and $t \ge 1$ in the infinite-horizon objective) are zero-indexed in `ℕ` as `t ∈ Finset.range T` (so initial conditions sit at `t = 0`, state updates take `x_{t+1} = ...`, and discounted weights are `β ^ t`).
- **Statement refinements**: Two mathematical refinements in Section IV (deviation detectability with `(Q + P + H)^{1/2}` instead of `Q^{1/2}` in Assumption 3, and ergodic average cost at `β = 1` instead of the divergent unaveraged sum in $J_\infty$) are documented together with compiling Lean counterexamples in `## Formalization Notes`.
- **Numerical simulation figures**: Figures 1 and 2 in Section V of the preprint illustrate simulated sample paths of Example 1; the Example 1 model, Assumptions 1–2 and amended Assumption 3, Theorem 1 at `T = 80`, and Theorem 2 ergodic optimality at `β = 1` are formalized rigorously in `Examples.lean`.

## Module Overview

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| [Papers/arxiv_2012_00239.lean](Papers/arxiv_2012_00239/) | Top-level re-export umbrella | `arXiv:2012.00239v1` |
| [Basic.lean](Papers/arxiv_2012_00239/Basic.lean) | Mean-field/deviation isomorphism (`meanFieldEquiv`), dynamics (1)–(2), decentralized/centralized strategies (3)–(4), stage/finite-horizon cost (5), Remark 1 leaderless reduction (`referenceLeaderTraj`), block matrices ($\bar A_t, \bar B_t, \bar Q_t, \bar R_t$), Assumptions 1–2 (`IsPrimitiveNoise`, `IsPositiveStageWeights`), decoupled identities (8), $L^2$/`ℝ≥0∞` cost finiteness & Tonelli bridges | Section II, Section III (Assumptions 1–2, Remark 1, Eqs. (1)–(5), Eq. (8)) |
| [FiniteHorizon.lean](Papers/arxiv_2012_00239/FiniteHorizon.lean) | Backward Riccati recursions (`breveRiccati`, `barRiccati`), gains (`breveGain`, `barGain`, `barGain11`–`barGain22`), `finiteOptimalStrategy`, `finiteOptimalCostReal` | Section III (Eqs. (6)–(7) and gains) |
| [FiniteHorizonOptimality.lean](Papers/arxiv_2012_00239/FiniteHorizonOptimality.lean) | Completion-of-squares decomposition, finite-horizon global optimality over measurable centralized and decentralized strategies, and almost-everywhere uniqueness along trajectories | Section III, Theorem 1 |
| [FiniteHorizonConsensus.lean](Papers/arxiv_2012_00239/FiniteHorizonConsensus.lean) | Consensus gains (`consensusAlpha`–`consensusLambda`), `consensusStrategy`, measurability, cost equivalence, and optimality under invertibility of $\bar L^{1,1}_t$ and $\breve L_t$ | Section III, Corollary 1 & Remark 2 |
| [InfiniteHorizon.lean](Papers/arxiv_2012_00239/InfiniteHorizon.lean) | Infinite-horizon discounted & ergodic objectives, AREs (`IsPaperBreveARE`, `IsPaperBarARE`), stationary gains (`infBreveGain`, `infBarGain`), literal vs. amended Assumption 3 (`IsPaperInfiniteAssumptions`, `IsRepairedInfiniteAssumptions`), stabilizing DARE existence/uniqueness, `infOptimalStrategy`, Schur-stable second-moment trajectory bounds | Section IV (unnumbered $J_\infty$ objective, Eqs. (9)–(10), Assumption 3) |
| [InfiniteHorizonOptimality.lean](Papers/arxiv_2012_00239/InfiniteHorizonOptimality.lean) | Single-step and telescoping completion-of-squares identities (`infStageQuadValue`, `infStageGap`), closed-loop $L^2$ stability and cost summability for `infOptimalStrategy`, and detectable stage-cost moment bounds | Section IV, Theorem 2 (completion-of-squares & detectability estimates) |
| [InfiniteHorizonDiscounted.lean](Papers/arxiv_2012_00239/InfiniteHorizonDiscounted.lean) | Infinite-horizon optimality & almost-everywhere uniqueness for $0 < \beta$ under summable discounted noise second moments, plus automatic bounded-noise specializations for $\beta \in (0, 1)$ | Section IV, Theorem 2 ($0 < \beta$) |
| [ErgodicOptimality.lean](Papers/arxiv_2012_00239/ErgodicOptimality.lean) | Unconditional $\beta = 1$ ergodic average-cost optimality over all measurable centralized and decentralized strategies under uniformly bounded noise second moments, plus Cesàro specializations | Section IV, Theorem 2 ($\beta = 1$ ergodic formulation) |
| [Examples.lean](Papers/arxiv_2012_00239/Examples.lean) | Section V Example 1 (`n = 100` followers, $T = 80$ and $\beta = 1$ on `Measure.infinitePi`), coupled `Fin 2` witness (`n = 3`, $D^0, D, E, H \ne 0$, $T = 2$) for Corollary 1, and Section IV counterexamples (`erratum1_*`, `erratum2_*`) | Section V (Example 1), Section III (Corollary 1), Section IV (`## Formalization Notes`) |
