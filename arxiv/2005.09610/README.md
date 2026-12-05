# Free2Shard: Adaptive-Adversary-Resistant Sharding via Dynamic Self Allocation (`arXiv:2005.09610v1`)

Lean 4 formalization of *Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self Allocation* (`arXiv:2005.09610v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All sound mathematical definitions, information-theoretic limits, baseline bounds (Proposition 3.1), deterministic Blackwell convergence (Theorem 3.2), distributed randomized `F2S-dist` guarantees (Theorem 3.3, `N < K`, minority-honest `γ = 0.1`), and asynchronous rotation bounds are formalized and proved in `Papers/arxiv_2005_09610/`. One compiled claim—Proposition 3.4 (`dynamicSA.tex:272-277`)—is **irreparably false** as stated and is formally **refuted** under standard Lean axioms (`Papers.arxiv_2005_09610.prop_advlatency_refuted`, `Papers.arxiv_2005_09610.prop_advlatency_not_O_log_div_K`); no downstream theorem in the paper depends on Proposition 3.4.

---

## Source & Attribution

- **Title**: *Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self Allocation*
- **Author(s)**: Ranvir Rana, Sreeram Kannan, David Tse, Pramod Viswanath
- **Copyright**: Copyright © 2020 Ranvir Rana, Sreeram Kannan, David Tse, Pramod Viswanath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.09610 (`arXiv:2005.09610v1`); arXiv cs.CR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

- **Proposition 3.4 (`dynamicSA.tex:272-277`)** (proof in `proofs.tex:220-235`, `arXiv:2005.09610v1`): formally refuted by `Papers.arxiv_2005_09610.prop_advlatency_refuted` (and companions `Papers.arxiv_2005_09610.prop_advlatency_not_O_log_div_K`, `Papers.arxiv_2005_09610.prop_advlatency_refuted_any_subset_adv`, `Papers.arxiv_2005_09610.prop_advlatency_refuted_scoreFn`, and `Papers.arxiv_2005_09610.prop_advlatency_refuted_avg_adv` in `LatencyAdversaryRefutation.lean`), paired with standing-hypothesis non-vacuity witness `Papers.arxiv_2005_09610.latencyAdversary_standing_nonempty`. At round $t = 1 \le \tau$ (0-indexed round `0`), the periodic latency-bounded adversary spreads budget $\beta$ uniformly over $\lfloor K / \log K \rfloor$ shards; under `staticUniformPolicy`, every shard receives honest fraction at least $\frac{\gamma}{\gamma + 2\beta \log K} = \Theta(1 / \log K)$, which strictly exceeds $C \frac{\log K}{K}$ for every $C > 0$ and all sufficiently large $K$ (see [Formalization Notes](#formalization-notes) below).

Downstream dependents of refuted Proposition 3.4: None (every other compiled theorem and proposition in `arXiv:2005.09610v1` is independent of Proposition 3.4 and is proved in `Papers/arxiv_2005_09610/`).

---

## Formalization Notes

This section documents verified mathematical discrepancies and typographical slips in the compiled LaTeX source of `arXiv:2005.09610v1` (*Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self Allocation*, Ranvir Rana, Sreeram Kannan, David Tse, and Pramod Viswanath), together with formal Lean 4 counterexamples, disproofs, and repaired statements in `Papers.arxiv_2005_09610` (all proved under standard Lean axioms).

### 1. Refuted Claim: Proposition 3.4 (`dynamicSA.tex:272-277`, `proofs.tex:220-235`)

- **Compiled statement**: Consider a periodic adversary with period length $\tau = \frac{\log K}{\log \log K}$ that in each round $t \in \{1, \dots, \tau\}$ allocates its power $\beta$ uniformly over the $K (\frac{1}{\log K})^t$ worst-performing shards. Proposition 3.4 asserts that for *any* honest policy, the worst-case shard's honest node fraction is less than $O\left(\frac{\log K}{K}\right)$ for all rounds $t \le \tau$.
- **Why it does not hold**: At round $t = 1 \le \tau$ (0-indexed round `0` in Lean), the adversary spreads its entire budget $\beta$ across $m = \lfloor K / \log K \rfloor$ shards, so each targeted shard receives adversarial power at most $\beta / \lfloor K / \log K \rfloor \le \frac{2\beta \log K}{K}$ (and untargeted shards receive $0$). Under the static uniform honest policy (`staticUniformPolicy`, $\gamma_i = \gamma / K$), *every* shard achieves honest fraction
  $$r_i(1) \ge \frac{\gamma / K}{\gamma / K + 2\beta \log K / K} = \frac{\gamma}{\gamma + 2\beta \log K} = \Theta\!\left(\frac{1}{\log K}\right),$$
  which strictly exceeds $C \frac{\log K}{K}$ for every $C > 0$ and all sufficiently large $K$.
- **Proof discrepancy in `proofs.tex:227-235`**:
  - `proofs.tex:227-228` applies a Markov inequality over the subset $S_1$ of size $K / \log K$ to deduce $\text{median} \le \frac{(1 - \beta) \log K}{K}$, which omits the factor of $2$ and ignores the remaining $K - |S_1|$ shards.
  - `proofs.tex:230, 232` claims $\frac{K}{2 \log K} \le \frac{K}{(\log K)^2}$ for $K > e^2$. In fact, for $K > e^2$ we have $\log K > 2$, so $(\log K)^2 > 2 \log K$ and the inequality reverses: $\frac{K}{(\log K)^2} < \frac{K}{2 \log K}$.
- **Formal Lean 4 verification (`LatencyAdversaryRefutation.lean`)**:
  - `Papers.arxiv_2005_09610.prop_advlatency_refuted`: for all standing parameters $0 < \gamma, \beta$ with $\gamma + \beta = 1$, every $C > 0$, and every $K_0$, there exists $K \ge K_0$ with $1 \le \tau = \max(1, \lfloor \log K / \log \log K \rfloor)$ where `staticUniformPolicy` beats $C \frac{\log K}{K}$ at round `1` (both time-averaged and instantaneous worst shard) against `latencyBoundedAdv`.
  - `Papers.arxiv_2005_09610.prop_advlatency_refuted_any_subset_adv`, `prop_advlatency_refuted_scoreFn`, and `prop_advlatency_refuted_avg_adv`: extend the refutation uniformly across arbitrary tie-breaking / scoring rules and cumulative-average scoring.
  - `Papers.arxiv_2005_09610.prop_advlatency_not_O_log_div_K`: explicit negation of the universal $O(\log K / K)$ bound over all honest policies and rounds $1 \le t \le \tau$.
  - `Papers.arxiv_2005_09610.erratum_proofs_log_sq_ineq_lt` and `erratum_proofs_log_sq_ineq_false`: formal proof that $K / (\log K)^2 < K / (2 \log K)$ for all $K > e^2$.
  - `Papers.arxiv_2005_09610.latencyAdversary_standing_nonempty`: standing-hypothesis non-vacuity witness at $(K = 16, \gamma = 1/2, \beta = 1/2, \tau = 2)$.
- **Downstream impact**: None. No other theorem, proposition, or corollary in `arXiv:2005.09610v1` depends on Proposition 3.4.

### 2. Repairable Discrepancies and Typos (Statements Proved via Repaired Bounds)

#### 2.1 Simple DSA (Proposition 3.1: `dynamicSA.tex:65-70`, `proofs.tex:5-62`)

- **Comparison step in `proofs.tex:41`**: Writes
  $$\frac{\gamma}{6\beta} a_{t-1} + \frac{\gamma}{6K} + \frac{\gamma a_t}{3\beta} + \frac{\gamma}{3K} \le \left(\frac{\gamma}{2\beta} a_{t-1} + \frac{\gamma}{2K}\right) + a_t,$$
  which uses $\frac{\gamma}{3\beta} \le 1$ (valid only when $\gamma \le 3\beta$, i.e., $\beta \ge 1/4$ when $\gamma + \beta = 1$). For $\gamma > 3\beta$, the inequality can fail.
  - **Lean witness**: `Papers.arxiv_2005_09610.erratum_dsa1_comparison_false` (`SimpleDSA.lean`) exhibits $K = 3$, $\gamma = 9/10$, $\beta = 1/10$, $a_{t-1} = (0, 1/10, 0)$, $a_t = (1/10, 0, 0)$, where the left-hand side is $9/20$ and the right-hand side is $5/20$.
- **Lower envelope on `b_t` (`proofs.tex:49`)**: Lists the cyclic sequence $\ell, \ell r, \dots, \ell r^\tau, 0, \ell, \ell r, \dots$ with reset value $0$. Because $b_t = \frac{\gamma}{2\beta} a_t + \frac{\gamma}{2K}$ and $a_t \ge 0$, every round satisfies $b_t \ge \ell = \frac{\gamma}{2K} > 0$ when $\gamma > 0$.
  - **Lean witness**: `Papers.arxiv_2005_09610.erratum_dsa1_reset_zero_false` (`SimpleDSA.lean`) proves `dsaLower K γ ≤ gameHonest ... ≠ 0` at every round.
- **Proof typos in `dynamicSA.tex` and `proofs.tex`**:
  - `dynamicSA.tex:18, 29, 65` and `proofs.tex:11, 13, 37, 45` write $\psi(K)$, $\psi_{f_t}(K)$, $\phi(K)$ where horizon $T$ ($\psi(T)$, $\psi_{f_t}(T)$, $\phi(T)$) is meant, and `dynamicSA.tex:65` implicitly requires large $T$ relative to $K$.
  - `proofs.tex:22` writes "$\tau$ consecutive $g$-good instances" where "$g$-bad instances" is intended (`simpleDSA_bad_run_bound`).
  - `proofs.tex:50` takes $\tau = \log_r(u/\ell)$ without rounding to an integer, and lines 52–56 implicitly specialize $\omega = 2\beta/\gamma = 2$ ($\gamma = \beta = 1/2$).
- **Repair**: `Papers.arxiv_2005_09610.cyclicShardZeroAdv`, `simpleDSA_upper_bound_finite`, and `simpleDSA_upper_bound_asymptotic` prove the $O(\log \log K / \log K)$ upper bound directly for all $\gamma > 0, \beta > 0$ using valid reset $b_t = \ell$ ($a_t = 0$), bypassing the comparison in `proofs.tex:41`.

#### 2.2 Deterministic Free2Shard (Theorem 3.2: `dynamicSA.tex:97-181`)

- **Intermediate step norm bound (`dynamicSA.tex:173`)**: Asserts $\lVert \boldsymbol{r(t+1)} - \boldsymbol{\pi_{C_\gamma}(t)} \rVert_2^2 \le \gamma^2 K$. Whenever $\gamma < 1/2$, a shard receiving honest allocation $> 0$ and zero adversarial allocation attains $r_i(t+1) = 1$, while $\pi_{C_\gamma}(t)_i \le 1/2$ if $\bar{r}_i(t) \le \gamma$, giving a single-coordinate squared difference $(1 - \gamma)^2 > \gamma^2$.
  - **Lean witness**: `Papers.arxiv_2005_09610.erratum_tfp_norm_sq_bound_false` (`Free2ShardDSA.lean`) exhibits $K = 2, \gamma = 1/4, \beta = 3/4, t = 0$ with the adversary concentrating on shard `1`, yielding $r_0(1) = 1$, $\pi_{C_\gamma}(0)_0 = 1/4$, and $\lVert r(1) - \pi_{C_\gamma}(0) \rVert^2 \ge 9/16 > 2/16 = \gamma^2 K$.
- **Proof typos (`dynamicSA.tex:143, 180`)**: Line 143 prints `t_2 d^2_t` for `t^2 d^2_t`; line 180 prints $\psi_{f_t^{\textit{F2S}}}(T) \le \gamma(1 - \sqrt{K/T})$, reversing the $\ge$ sign proved in Theorem 3.2.
- **Repair**: Theorem 3.2 itself is true as stated (`Papers.arxiv_2005_09610.thm_tfp`). Instead of bounding $\lVert r(t+1) - \pi_{C_\gamma}(t) \rVert^2$, `Free2ShardDSA.lean` proves `f2s_step_separating_ineq` and a coordinatewise step bound (`f2s_distSq_step_le`) showing $(t+1)^2 d_{t+1}^2 - t^2 d_t^2 \le \gamma^2 K$ directly via Cauchy–Schwarz and careful truncation on coordinates with $r_j > \gamma$.

#### 2.3 Distributed Free2Shard (Theorem 3.3: `dynamicSA.tex:193-261`, `proofs.tex:64-218`, `engine_scalability.tex:70`, `systemView.tex:24`)

- **Unnormalized Binomial parameter (`dynamicSA.tex:200`)**: States $\Gamma_i(t) \sim \frac{1}{N} \mathrm{Binomial}(n, \gamma_i(t))$ with $n = \gamma N$. That law has expectation $\frac{n}{N} \gamma_i(t) = \gamma \gamma_i(t) \ne \gamma_i(t)$ when $\gamma < 1$. Because $n$ honest nodes sample from the simplex weights $\gamma_i(t) / \gamma$, the correct marginal distribution is $\mathrm{Binomial}(n, \gamma_i(t) / \gamma)$ (`shardCountMeasure_marginal`), giving $\mathbb{E}[\Gamma_i(t)] = \gamma_i(t)$ (`integral_shardEmpPower`).
  - **Lean witness**: `Papers.arxiv_2005_09610.erratum_dynamicSA_line200_binomial_param_false` (`StochasticProcess.lean`).
- **Inverted normalization factor (`dynamicSA.tex:212`)**: Writes $h = (1 - s e^{-n \frac{q}{(1+2q)s}(-c + c \log c + 1)}) \frac{cs}{K(1-2q)}\gamma$ with $1 - 2q$ in the denominator instead of $1 + 2q$ (or the exact factor $1 + q/\gamma$). When $q = 1/4, s = K > 0, \gamma = 1/2$, $\frac{1}{1-2q}\frac{s}{K}\gamma = 1 > \gamma$, exceeding the information-theoretic ceiling in `dynamicSA.tex:35-57`.
  - **Lean witness**: `Papers.arxiv_2005_09610.erratum_dynamicSA_line212_factor_false` (`StrategySpace.lean`).
- **Domain restriction $\gamma \ge 1/2$ in the $1/(1+2q)$ bound (`proofs.tex:112, 118, 131, 161`, cf. `systemView.tex:24`)**: Replaces the exact projection factor $\frac{1}{1 + q/\gamma}$ by $\frac{1}{1 + 2q} = 1 - 2b$ (with $q = b/(1 - 2b)$), asserting $\frac{q/s}{1 + q/\gamma} \ge \frac{q/s}{1 + 2q} \ge \frac{b}{s}$. This requires $\gamma \ge 1/2$ (`distAlloc_floor_ge_iff_half_le`) and fails in the small-minority regime $\gamma < 1/2$ emphasized in `systemView.tex:24` (e.g., $\gamma = 1/10$).
  - **Lean witness**: `Papers.arxiv_2005_09610.erratum_proofs_line112_small_gamma_false` (`StrategySpace.lean`) proves that at $\gamma = 1/10, q = 1/10, b = 1/12$, $\frac{1}{1 + q/\gamma} = 1/2 < 5/6 = \frac{1}{1+2q}$ and $\frac{q/s}{1+q/\gamma} < b/s$ for every $s > 0$.
  - **Repair**: Formalizations keep the exact normalization `1 / (1 + q / γ)` in `modified_strategy_space_ineq` and `hRepaired`, and give the sharp parameterization $q = \frac{\gamma b}{\gamma - b}$ ($0 \le b < \gamma$) in `distAlloc_floor_eq_of_repaired_q` and `hRepaired_eq_of_repaired_q`, recovering the $\gamma = 0.1$ minority-honest guarantee unconditionally in `cor_small_minority_gamma_01`.
- **Conservative $b/K$ vs $b/s$ typo (`proofs.tex:132-133, 142`)**: Lines 132–133 write $b/K$ instead of $b/s$, even though line 142 relies on the $b/s$ exponent (`erratum_proofs_line132_typo`, `StochasticProcess.lean`).
- **Intermediate step bound (`proofs.tex:192`) and intermediate $d_T^2$ bound (`dynamicSA.tex:234, 241`, `proofs.tex:200, 217`) — while Theorem 3.3 (`dynamicSA.tex:205-211`) holds as stated**:
  - `proofs.tex:192` asserts $\lVert \boldsymbol{r(t+1)} - \boldsymbol{\pi_{C_h}(t)} \rVert_2^2 \le h^2 K$, which fails whenever $h < 1/2$ (e.g. a shard reaches fraction $1$, giving $(1 - h)^2 > h^2$) or when $\bar{r}_i(t) > h$ and $r_i(t+1) = 0$ (`erratum_proofs_line192_norm_sq_false`).
  - Propagating $h^2 K$ into the intermediate trajectory bound yields $d^2_T \le h^2 \frac{K}{T} + 4 h s \sqrt{\frac{2}{T}\log\frac{2}{\delta}}$ (`dynamicSA.tex:234, 241`, `proofs.tex:200, 217`), which still fails when $s T < K$, even under the valid target-fraction regime $0 < h \le h_{\mathrm{repaired}}$: at least $K - s T$ shards receive zero honest nodes across all $T$ rounds, so $d_T^2 \ge (K - s T) h^2$ almost surely; for $K = 400000, s = 1, T = 200000, n = 100, \gamma = 1/2, \beta = 1/2, q = 1/2, c = 1/2, \delta = 1/2, h = 1 / 6400000$ (which satisfies $0 < h \le h_{\mathrm{repaired}}$), $(K - s T) h^2 = 200000 h^2$ strictly exceeds $h^2 \frac{K}{T} + 4 h s \sqrt{\frac{2}{T}\log\frac{2}{\delta}}$ (`erratum_thm_tfpproj_h_sq_bound_false`).
  - **Exact validity of Theorem 3.3**: Theorem 3.3 (`dynamicSA.tex:205-211`) itself holds **as stated** with the exact $h^2 \frac{K}{T}$ term for all $0 \le h \le h_{\mathrm{repaired}}$ (`Papers.arxiv_2005_09610.thm_tfpproj` in `DistributedDSA.lean`). When the claimed lower bound is nonpositive, it holds trivially from nonnegativity of honest fractions; when it is strictly positive, the at-most-$s$ shards in `topSSet` contribute at most $1$ each while all remaining $K - |S_t|$ shards receive zero honest power and contribute at most $h^2$, giving $d_T^2 \le h^2 \frac{K}{T} + \frac{s}{T} + \sum_{t=0}^{T-1} D_t$ almost surely (`trajDistSq_ae_le_h_sq_add_s_div_T`). Positivity of $h - \sqrt{h^2 \frac{K}{T} + \varepsilon}$ implies $\frac{s}{T} < \frac{\varepsilon}{16} \le \frac{\varepsilon}{2}$, which is absorbed by half of the Azuma–Hoeffding slack (`azuma_weightedMartDiff_half_tail_le` bounds $\mathbb{P}(\sum D_t \ge \varepsilon/2) \le \delta / 2 \le \delta$).
  - **Lean witnesses**: `Papers.arxiv_2005_09610.erratum_proofs_line192_norm_sq_false` and `Papers.arxiv_2005_09610.erratum_thm_tfpproj_h_sq_bound_false` (`DistributedDSA.lean`).
- **Typo $\gamma$ for $h$ (`dynamicSA.tex:242-243`)**: Writes $d_T \ge (\gamma - \min_i \bar{r}_i(T))^+$ and $\min_i \bar{r}_i(T) \ge \gamma - d_T$ where $h$ is the target-set coordinate (`erratum_dynamicSA_line242_typo`, `DistributedDSA.lean`).
- **Additional minor notation typos**:
  - `proofs.tex:148`: omits the factor $s/K$ before restoring it at line 150.
  - `proofs.tex:166`: writes $\pi_{C_h}(t)_i = h I_{\{\bar{r}_i(t) < h\}} + \bar{r}_i(t) I_{\{\bar{r}_i(t) < h\}}$ (second indicator should be $\bar{r}_i(t) \ge h$), and line 167 omits the positive part $(\cdot)_+$ in $u_i(t) = (h - \bar{r}_i(t))$.
  - `proofs.tex:186`: prints $t_2 d_t^2$ for $t^2 d_t^2$.
  - `proofs.tex:193-194`: prints extra closing parentheses and writes $\pi_{C_h}(t)$ on the left-hand side of line 194 instead of $u(t) \cdot \pi_{C_h}(t) = h \sum_i u_i(t)$.
  - `proofs.tex:207, 212`: prints $\lVert \sum Y_t \rVert$ for $|\sum_{t=1}^{T-1} \frac{t}{T} Y_t|$ (missing the $\frac{t}{T}$ weights present in line 200).
  - `dynamicSA.tex:193`: writes $q/(1+2q)s$ without parentheses around $(1+2q)s$; `engine_scalability.tex:70` similarly writes $q/(1+2q)K$ and omits the $\gamma$-dependence.
  - `dynamicSA.tex:259-260`: line 259 writes $h \ge \frac{a}{\log N}\frac{N}{K}$ omitting $\gamma$ (restored in line 261), and line 260 sets $s = \frac{N}{4\log N}$, which in the finite-node regime $n = \gamma N$ makes $s \exp\!\left(-n \frac{b_{\mathrm{eff}}}{s}(-c + c\log c + 1)\right) > 1$ (`hRepaired < 0`) when $\gamma \le 1/2$ (`erratum_dynamicSA_line260_s_too_large` witnesses $N = 1024, \gamma = 1/4, n = 256$ for all $q \ge 0, 0 < c < 1$). Choosing $s = \lfloor \gamma n / (24 \log N) \rfloor$ yields `hRepaired ≥ (1/768) * γ^3 * (N / (K * log N))` and worst-shard guarantee `(1/1536) * γ^3 * (N / (K * log N))` genuinely for $n \le N < K$ (`cor_N_lt_K_regime`, `cor_N_lt_K_regime_floor`).

### 3. Non-Theorem System & Empirical Sections

- Descriptive architecture/survey prose (`intro.tex`, `background2.tex`), coded Merkle tree / interactive fraud-proof protocol descriptions and $o(1)$ resource-overhead discussion (`engine_scalability.tex`), numerical simulations (`dynamicSA.tex:264-338`), qualitative systems/incentives/PoS-PoW remarks (`systemView.tex`), and the VRF background note (`appendix.tex`) are prose/empirical rather than formal theorems, while the mathematical claims referenced in those sections (the information-theoretic ceiling `eq_info_theoretic_1_policy`, static $O(1/K)$ vulnerability, the finite-node ceiling `eq_info_theoretic_2`, `cor_N_lt_K_regime`, `cor_small_minority_gamma_01`, and asynchronous rotation Jensen bounds) are formalized.

---

## Module Architecture & Source Mapping

Root umbrella: [`Papers/arxiv_2005_09610.lean`](Papers/arxiv_2005_09610/) (all declarations reside in `namespace Papers.arxiv_2005_09610`).

1. **[`Defs.lean`](Papers/arxiv_2005_09610/Defs.lean)** — *Core Game and Target Geometry* (`dynamicSA.tex:9-34, 109-132`, `proofs.tex:163-175`):
   - Allocation simplices `IsHonestAlloc`, `IsSubHonestAlloc`, `IsAdvAlloc`, `IsSubAdvAlloc`, `uniformAlloc`.
   - Sequential game `HonestPolicy`, `SubHonestPolicy`, `AdvStrategy`, `playGame`, `gameWorstAvgFrac`, `policyWorstCaseValue` ($\psi_{f_t}(T)$), `optValue` ($\psi(T)$).
   - Euclidean target box `targetSet` ($C_h = [h, 1]^K \subseteq \mathbb{R}^K$), `projTargetSet`, `shortfallVec`, `distSqTargetSet`, and `standing_game_nonempty`.

2. **[`InfoLimits.lean`](Papers/arxiv_2005_09610/InfoLimits.lean)** — *Information-Theoretic Limits & Asynchronous Rotation* (`dynamicSA.tex:35-57, 247-257`, `systemView.tex:16-20`):
   - `eq_info_theoretic_1_policy` and `eq_info_theoretic_1_optValue` (information-theoretic ceiling, Section 3.1).
   - Static uniform `O(1/K)` throughput suppression (`concentratedAdvStrategy`, `staticUniform_worstCase_le`).
   - Finite-`N` (`N < K`) active-shard limits `IsSupportBoundedPolicy`, `finiteN_sum_avgHonestFrac_le` (finite-node sum bound, Section 3.4), `eq_info_theoretic_2`, `eq_info_theoretic_2_discrete`.
   - Asynchronous $\Delta$-block periodic rotation Jensen inequality (`convexOn_div_add_left`, `async_rotation_jensen`, `async_rotation_block_avg_ge`, `async_rotation_policy_worst_block_avg_ge`) and `infoLimits_nonempty`.

3. **[`SimpleDSA.lean`](Papers/arxiv_2005_09610/SimpleDSA.lean)** — *Simple DSA Policy (Proposition 3.1)* (`dynamicSA.tex:59-72`, `proofs.tex:5-62`):
   - Policy `simpleDSAPolicy` (Section 3.2) and envelopes `dsaLower`, `dsaUpper`.
   - Finite and asymptotic lower bounds `simpleDSA_lower_bound_finite`, `simpleDSA_lower_bound_half` ($0.14 / \log_2(3K)$), `simpleDSA_lower_bound_asymptotic` ($\Omega(1/\log K)$).
   - Repaired upper bounds `cyclicShardZeroAdv`, `simpleDSA_upper_bound_finite`, `simpleDSA_upper_bound_asymptotic` ($O(\log\log K / \log K)$), discrepancy witnesses `erratum_dsa1_comparison_false` / `erratum_dsa1_reset_zero_false`, and `simpleDSA_nonempty`.

4. **[`Free2ShardDSA.lean`](Papers/arxiv_2005_09610/Free2ShardDSA.lean)** — *Deterministic Free2Shard Policy (Theorem 3.2)* (`dynamicSA.tex:88-183`):
   - `f2sPolicy` (Section 3.3) and hyperplane separation `f2s_hyperplane_sep`, `f2sPolicy_hyperplane_sep` (Section 3.3).
   - Counterexample `erratum_tfp_norm_sq_bound_false` to `dynamicSA.tex:173`.
   - Repaired step analysis `f2s_step_separating_ineq`, `f2s_distSq_step_le`, `f2s_distSq_le`, main theorem `thm_tfp`, threshold corollaries `thm_tfp_threshold` / `thm_tfp_threshold_paper`, and `f2s_nonempty`.

5. **[`StrategySpace.lean`](Papers/arxiv_2005_09610/StrategySpace.lean)** — *Strategy Space Inequalities & Top-`s` Allocations* (`dynamicSA.tex:189-225`, `proofs.tex:66-120`):
   - Cauchy–Schwarz adversarial lower bound `sum_weighted_honestFrac_ge_sq` and attainability `sum_weighted_honestFrac_attainable`.
   - Top-`s` truncation `topSSet`, `truncShortfall`, `f2sTopSAlloc`, `eqn_ssi1` (Section 3.4).
   - Floored distributed allocation `f2sDistAlloc` (Section 3.4), `modified_strategy_space_ineq` (with exact `1/(1 + q/γ)` factor), `distAlloc_floor_eq_of_repaired_q`, `distAlloc_floor_ge_iff_half_le`, discrepancy witnesses `erratum_dynamicSA_line212_factor_false` / `erratum_proofs_line112_small_gamma_false`, and `strategySpace_nonempty`.

6. **[`StochasticProcess.lean`](Papers/arxiv_2005_09610/StochasticProcess.lean)** — *Multinomial Sampling & Stochastic SSI* (`dynamicSA.tex:199-229`, `proofs.tex:122-158`):
   - Multinomial simplex measure `allocToSimplex`, `shardCountMeasure`, `shardEmpPower`, unbiasedness `integral_shardEmpPower` (via `TauCeti.Probability.multinomialMeasure`), and discrepancy witness `erratum_dynamicSA_line200_binomial_param_false`.
   - Chernoff lower-tail bounds `klDivFrac_ge_mul`, `shardEmpPower_lower_tail_le`, union bound `shardCountMeasure_goodShardEvent_ge`, sample complexity `eqn_klogk`, `hRepaired`, `stochastic_strategy_space_ineq_iInf`, `stochastic_strategy_space_ineq`, `erratum_proofs_line132_typo`, and `stochasticProcess_nonempty`.

7. **[`DistributedProcess.lean`](Papers/arxiv_2005_09610/DistributedProcess.lean)** — *Ionescu–Tulcea Trajectory Process* (`dynamicSA.tex:189-203`):
   - `DistState`, `RandAdvStrategy`, `uniformRandAdvStrategy`, `distKernel`, and `distTrajMeasure` (`Kernel.trajMeasure`).
   - Trajectory observables `trajHist`, `trajAvgFracFull`, `trajWorstAvgFrac`, `trajDistSq`, and almost-sure invariants `ae_sum_distState_eq` and `ae_not_mem_topSSet_eq_zero`.

8. **[`DistributedBlackwell.lean`](Papers/arxiv_2005_09610/DistributedBlackwell.lean)** — *Blackwell Step, Martingale Decomposition & Azuma Tail* (`proofs.tex:163-218`):
   - Hyperplane identity `dot_projTargetSet_shortfall` and coordinatewise step bounds `distSq_step_bound`, `distSq_step_bound_of_support`.
   - Bounded martingale difference sequence `stepCondExp`, `stepMartDiff`, `weightedMartDiff` (`weightedMartDiff_stronglyMeasurable`, `abs_weightedMartDiff_ae_le`, `weightedMartDiff_condExp_ae_zero`).
   - Trajectory bounds `trajDistSq_le_add_sum_weightedMartDiff`, `trajDistSq_ae_le_h_sq_add_s_div_T`, and Azuma–Hoeffding tail bounds `azuma_weightedMartDiff_half_tail_le`, `azuma_weightedMartDiff_tail_le`.

9. **[`DistributedDSA.lean`](Papers/arxiv_2005_09610/DistributedDSA.lean)** — *Exact Theorem 3.3, Scaling Corollaries & Step-Bound Witnesses* (`dynamicSA.tex:205-261`, `proofs.tex:192-218`, `systemView.tex:24`):
   - Exact high-probability guarantee `thm_tfpproj` (with $h^2 K / T$) and unit-bounded corollary `thm_tfpproj_unit`.
   - Scaling corollaries `cor_small_minority_gamma_01` ($\gamma = 1/10$) and `cor_N_lt_K_regime` / `cor_N_lt_K_regime_floor` ($n \le N < K$, within $O(\gamma^2/\log N)$ of $\gamma N / K$).
   - Discrepancy witnesses `erratum_proofs_line192_norm_sq_false`, `erratum_thm_tfpproj_h_sq_bound_false` (under valid $0 < h \le h_{\mathrm{repaired}}$), `erratum_dynamicSA_line242_typo`, `erratum_dynamicSA_line260_s_too_large`, and `distributedDSA_nonempty`.

10. **[`LatencyAdversaryRefutation.lean`](Papers/arxiv_2005_09610/LatencyAdversaryRefutation.lean)** — *Formal Refutation of Proposition 3.4* (`dynamicSA.tex:271-277`, `proofs.tex:220-235`):
    - Periodic adversary `advTargetCount`, `latencyPeriod`, `worstShardsAtRound`, `latencyBoundedAdv`, `latencyBoundedAvgAdv`.
    - Standard-Lean-axioms disproofs `prop_advlatency_refuted`, `prop_advlatency_refuted_any_subset_adv`, `prop_advlatency_refuted_scoreFn`, `prop_advlatency_refuted_avg_adv`, `prop_advlatency_not_O_log_div_K`, algebraic refutation `erratum_proofs_log_sq_ineq_false`, and non-vacuity witness `latencyAdversary_standing_nonempty`.

---

## Building and Checking

```bash
lake build
```
