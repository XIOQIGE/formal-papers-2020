# Hierarchical Coupled Driving-and-Charging Model of Electric Vehicles, Stations and Grid Operators

## Formalization Notes

This section documents mathematical statements in Benoît Sohet, Yezekael Hayel, Olivier Beaude, and
Alban Jeandin, *Hierarchical coupled driving-and-charging model of electric vehicles, stations and
grid operators* (`arXiv:2012.06392v2`, `Main.tex`), that fail as
stated under the paper's standing assumptions, together with concrete formalized counterexamples
and sharp amended theorems in `Papers/arxiv-2012.06392/`.

### 1. Proposition 1 (`prop:Beckman`, eq. (13), `Main.tex` lines 535–554)

- **Printed statement**: The Beckmann potential in the display following eq. (13) (`Main.tex`
  lines 545–552) sums the linear term $x_{s,r}(t_{i_r} + \ell_{s,r}\lambda_{s,r})$ only over the
  set $\mathcal{S} = \{(e_j, r_S) \text{ s.t. } i_r \notin \mathcal{H}_{\text{cso}},\, (g, r),\,
  (e_1, r_H)\}$, thereby omitting the public-transport fare term
  $\sum_{i_r \in \mathcal{H}_{\text{cso}}} (x_{e_0, r_S} + x_{e_1, r_S})\, t_{i_r}$ for EVs
  charging at CSO hubs.
- **Counterexample**: When $t_i \neq 0$ at a CSO hub $i \in \mathcal{H}_{\text{cso}}$, a global
  minimizer of the printed potential `beckmannPrinted` fails to satisfy the Wardrop equilibrium
  conditions. Formalized on a concrete two-hub, single-arc `CoupledModel` in
  `Papers.arxiv_2012_06392.printed_beckmann_minimizer_not_wardrop`
  (`Papers/arxiv-2012.06392/Counterexamples.lean`), where routing all EV demand to CSO hub $0$
  with $t_0 = 10$ globally minimizes `beckmannPrinted (1 / 10)` yet is neither a Wardrop
  equilibrium nor a minimizer of the repaired potential.
- **Formalization**: Include the public-transport fare sum $\sum_{(s,r)} x_{s,r}\, t_{i_r}$ over
  all vehicle-path keys $(s, r)$ (`CoupledModel.beckmann`). The repaired potential coincides with
  the printed formula whenever $t_i = 0$ on CSO hubs
  (`CoupledModel.beckmannPrinted_eq_beckmann_of_ptFare_zero`) and yields exact equivalence between
  local/global minimizers and Wardrop equilibria for all $\alpha \ge 0$
  (`CoupledModel.isLocalMinOn_beckmann_iff_isWardropEquilibrium`,
  `CoupledModel.exists_wardropEquilibrium`).

### 2. Lemma 1 (`lem:increasing`, `Main.tex` lines 998–1008) and Proposition 2 (`prop:WE_same_costs`, `Main.tex` lines 561–570)

- **Printed statements**:
  1. Lemma 1 claims that for every $\alpha \in \mathcal{A} = [0, \overline{\alpha}]$, the LMP
     function $\lambda_i^\alpha(L_i) = 2\alpha \frac{L_i + L_{i, t_0}^0}{t_0(L_i)}$ is strictly
     increasing (its proof asserts $2\alpha / t_0(L_i) > 0$ on line 1003, and line 1007 also omits
     the factor $2\alpha$ when equating the one-sided limits to $\ell_{i,t}^0$ instead of
     $2\alpha\,\ell_{i,t}^0$).
  2. Proposition 2 claims that for every $\alpha \in \mathcal{A} = [0, \overline{\alpha}]$, any
     two Wardrop equilibria $\bm{x}, \bm{y}$ satisfy both $x_a = y_a$ for every arc $a$ and
     $L_i(\bm{x}) = L_i(\bm{y})$ for every CSO hub $i \in \mathcal{H}_{\text{cso}}$.
- **Counterexamples**: At $\alpha = 0 \in \mathcal{A}$, $\lambda_i^0 \equiv 0$ is identically zero
  and therefore not strictly increasing (`Papers.arxiv_2012_06392.not_strictMonoOn_lmpPrice_zero`
  in `Papers/arxiv-2012.06392/WaterFilling.lean`). Consequently, EVs face zero charging price at
  every CSO hub regardless of load, and equilibrium charging needs at CSO hubs are not unique:
  `Papers.arxiv_2012_06392.prop2_counterexample_at_alpha_zero`
  (`Papers/arxiv-2012.06392/Counterexamples.lean`) exhibits a concrete two-CSO-hub `CoupledModel`
  with two Wardrop equilibria at $\alpha = 0$ having distinct hub-$0$ charging needs ($1$ vs. $0$).
- **Adjusted formulations**:
  1. `lmpPrice_monotoneOn` (monotone for all $\alpha \ge 0$), `lmpPrice_strictMonoOn` (strictly
     increasing for $\alpha > 0$), and `wfLevel_at_delta` (showing the breakpoint value of
     $\lambda_i^\alpha$ is $2\alpha\,\ell_{i,t}^0$) in `WaterFilling.lean`.
  2. `CoupledModel.wardropEquilibrium_arcFlow_unique` (arc flows and BPR delays unique for all
     $\alpha \ge 0$) and `CoupledModel.wardropEquilibrium_hubChargingNeed_unique` (CSO hub
     charging needs and LMP prices unique for all $\alpha > 0$) in `Beckmann.lean`.

### 3. Proposition 3 (`prop:mistros`, Algorithm 1, Appendix C, `Main.tex` lines 726–765, 1045–1090)

Three distinct boundary/tolerance issues arise in the printed statement of Proposition 3 for
Algorithm 1:

1. **Discontinuity at $\alpha = 0$ (`Main.tex` line 1051)**: The proof invokes the maximum theorem
   and Proposition 2 to assert that $\alpha \mapsto \bm{L}^*(\alpha)$ is single-valued and
   continuous on $\mathcal{A} = [0, \overline{\alpha}]$. Because Proposition 2 fails at $\alpha = 0$,
   a Wardrop equilibrium selector on $[0, \overline{\alpha}]$ can jump discontinuously at
   $\alpha = 0$. Formalized in
   `Papers.arxiv_2012_06392.we_selector_discontinuous_at_alpha_zero`
   (`Papers/arxiv-2012.06392/Counterexamples.lean`), where $L_0^*(\alpha) = 1$ for every
   $\alpha > 0$ while $L_0^*(0) = 0$ is realized by a Wardrop equilibrium at $\alpha = 0$.
   - **Formalization**: Restrict the CSO domain to a compact positive interval
     $[\alpha_{\min}, \overline{\alpha}]$ with $0 < \alpha_{\min} \le \overline{\alpha}$, on which
     `CoupledModel.continuousOn_eqChargingNeed`, `CoupledModel.continuousOn_csoObjEq`, and
     `CoupledModel.continuousOn_csoOptVal` hold unconditionally.
2. **Immediate termination at $K = 0$ (`Main.tex` lines 727–739)**: The `while` loop in
   Algorithm 1 tests $\Pi_{\text{mid}}(\alpha_k, P_k) < \Pi_{\text{mid}}(\overline{\alpha}_k, P_k)
   - \varepsilon_{\text{mid}}$ starting at $k = 0$. If the arbitrary initial pair $(P_0, \alpha_0)$
   already satisfies $\Pi_{\text{mid}}(\alpha_0, P_0) \ge \Pi_{\text{mid}}(\overline{\alpha}_0, P_0)
   - \varepsilon_{\text{mid}}$, the loop body never executes and Algorithm 1 outputs the
   unoptimized initial point $(P_0, \alpha_0)$, which need not maximize $\Pi_{\text{up}}$.
   Formalized in `Papers.arxiv_2012_06392.mitsos_zero_stop_not_isBilevelEpsSol`
   (`Papers/arxiv-2012.06392/MitsosAbstract.lean`) and on a coupled model in
   `Papers.arxiv_2012_06392.mitsos_immediate_stop_not_sol`
   (`Papers/arxiv-2012.06392/Counterexamples.lean`).
   - **Formalization**: Require at least one relaxation step ($K \ge 1$), as established in
     `mitsos_finite_termination` and `CoupledModel.trilevel_mitsos_convergence`.
3. **Cut-tolerance gap ($\varepsilon_{\text{mid}}/3$ vs. $\varepsilon_{\text{mid}}$, `Main.tex` lines 678–684, 719, 733–734, 763)**:
   Step (i) of Algorithm 1 enforces the relaxed cuts
   $\Pi_{\text{mid}}(\alpha, P) \ge \Pi_{\text{mid}}(\overline{\alpha}_l, P) - \varepsilon_{\text{mid}}/3$,
   whereas the target bilevel problem (20) uses the looser feasibility tolerance
   $\Pi_{\text{mid}}(\alpha, P) \ge \Pi_{\text{mid}}^*(P) - \varepsilon_{\text{mid}}$.
   Because a point that is $\varepsilon_{\text{mid}}$-feasible for (20) need not satisfy the
   tighter $(\varepsilon_{\text{mid}}/3)$-cut, the output $(P_K, \alpha_K)$ at stopping step
   $K \ge 1$ can be strictly suboptimal over the full $\varepsilon_{\text{mid}}$-feasible set of
   (20), even when the algorithm does not stop at $K = 0$. Formalized abstractly in
   `Papers.arxiv_2012_06392.mitsos_pos_stop_not_isBilevelEpsSol`
   (`Papers/arxiv-2012.06392/MitsosAbstract.lean`) and on `epsGapModel` in
   `Papers.arxiv_2012_06392.mitsos_eps_third_not_eps_sol_model`
   (`Papers/arxiv-2012.06392/Counterexamples.lean`): on `epsGapModel` with $\alpha_{\min} = 5$,
   $\overline{\alpha} = 10$, $\varepsilon_{\text{mid}} = 3$, and $P_0 = 2$, every iterate $K \ge 1$
   attains $\Pi_{\text{up}} \le 96/7$, whereas the $3$-feasible point $(2, 7)$ attains $120/7$.
   - **Formalization**: At any stopping iteration $K \ge 1$, the output $(P_K, \alpha_K)$ is
     $\varepsilon_{\text{mid}}$-feasible for (20) and dominates (maximizes $\Pi_{\text{up}}$
     against) every $(\varepsilon_{\text{mid}}/3)$-feasible point, and in particular every exact
     ($0$-feasible) bilevel solution (`mitsos_output_feasible_and_dominates`,
     `CoupledModel.trilevel_mitsos_convergence`, `CoupledModel.trilevel_mitsos_output_at_stop`).

## Source & Attribution

- **Title**: *Hierarchical coupled driving-and-charging model of electric vehicles, stations and grid operators*
- **Author(s)**: Benoît Sohet, Yezekael Hayel, Olivier Beaude, Alban Jeandin
- **Copyright**: Copyright © 2021 Benoît Sohet, Yezekael Hayel, Olivier Beaude, Alban Jeandin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.06392 (`arXiv:2012.06392v2`); DOI: https://doi.org/10.1109/TSG.2021.3107896; IEEE Transactions on Smart Grid, vol. 12, no. 6, pp. 5146-5157, Nov. 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and formalization notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical model, definitions, lemma, and propositions of
Sohet, Hayel, Beaude, and Jeandin (`arXiv:2012.06392v2`) in Lean 4 inside
`namespace Papers.arxiv_2012_06392`.

- **Canonical carriers**: Road BPR delays reuse `Optimization.bprLatency` from
  `PaperLib.Optimization.PiecewiseLinear.Epigraph`, the variational inequality formulation
  reuses `GameTheory.IsVariationalInequalitySol` from
  `PaperLib.Optimization.GameTheory.VariationalInequality`, flow vectors live in
  `EuclideanSpace ℝ (FlowKey Path)`, and Bus Injection Model equations use `ℂ`.
- **Scope**: All mathematical definitions (Sections II–IV), Lemma 1 (Appendix B), Proposition 1
  (Section III / Appendix A), Proposition 2 (Section III / Appendix B), and Proposition 3
  (Section IV / Appendix C) are formalized in full, together with adjusted formulations and concrete
  counterexamples documented in `## Formalization Notes`. Section V consists of numerical Sioux Falls / IEEE
  33-bus case-study simulations and plots (non-theorem empirical experiments), which are outside
  the theorem-proving scope; the underlying Bus Injection Model equation and simulated-annealing
  acceptance kernel are formalized directly.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2012.06392.lean` | Umbrella export importing all six leaf modules |
| `Papers/arxiv-2012.06392/WaterFilling.lean` | Water-filling charging optimization (eqs. (6)–(9)), exact derivative of $G_i^*$, LMP continuity/monotonicity, strict monotonicity for $\alpha > 0$ (Lemma 1 repaired), and counterexample at $\alpha = 0$ |
| `Papers/arxiv-2012.06392/MitsosAbstract.lean` | Abstract iterative bounding algorithm (Algorithm 1), Berge continuity of $\Pi_{\mathrm{mid}}^*$, finite termination, dominance over $(\varepsilon/3)$-feasible and exact solutions, and simulated-annealing acceptance probability (eq. (23)) |
| `Papers/arxiv-2012.06392/Model.lean` | Multiclass coupled routing-charging-grid model (`CoupledModel`), BPR latency, feasible flow polytope, Wardrop equilibrium (Definition 1), pro-rata supply cost $C_{i,t}$ (eq. (10)), Bus Injection Model (eq. (11)), ENO objective (eq. (12)), and CSO revenue/objective (eqs. (15)–(16)) |
| `Papers/arxiv-2012.06392/Beckmann.lean` | Variational inequality (Definition 2) and Smith equivalence, repaired and printed Beckmann potentials (eq. (13)), KKT/convexity characterization and existence of Wardrop equilibria (Proposition 1), and uniqueness of arc flows and CSO hub charging needs (Proposition 2) |
| `Papers/arxiv-2012.06392/TrilevelConvergence.lean` | Berge continuity of equilibrium arc flows ($\alpha \ge 0$) and CSO charging needs ($\alpha > 0$), continuity of equilibrium CSO/ENO objectives, existence of $\varepsilon$-optimal bilevel solutions, and finite-step convergence of Algorithm 1 (Proposition 3 repaired) |
| `Papers/arxiv-2012.06392/Counterexamples.lean` | Full multiclass non-vacuity witness (`nonvacuity_trilevel_witness`) and concrete `CoupledModel` counterexamples certifying the sharpness of each repair in `## Formalization Notes` |

## Summary of Main Formalized Results

| Paper Reference (`arXiv:2012.06392v2`) | Lean Declaration (`Papers.arxiv_2012_06392.*`) | Notes |
|:--- |:--- |:--- |
| Definition 1 (Wardrop Equilibrium, Sec. II-A) | `IsWardropEquilibrium` | Exact multiclass OD-path equilibrium |
| Water-filling optimality (eqs. (6)–(8), Sec. II-B) | `wfValue_le_sum_sq`, `wfValue_eq_sum_sq_iff` | Exact quadratic minimization on nonnegative profiles |
| LMP derivative identity (eq. (9), Sec. II-B) | `hasDerivAt_wfValue`, `hasDerivWithinAt_mul_wfValue` | $\alpha \frac{d}{dL} G_i^*(L) = \lambda_i(\alpha, L)$ |
| Bus Injection Model (eq. (11), Sec. II-C) | `busInjectionPower`, `SatisfiesBusInjectionModel` | Exact complex power-flow balance |
| Proposition 1 (Beckmann potential & WE existence, Sec. III) | `isLocalMinOn_beckmann_iff_isWardropEquilibrium`, `exists_wardropEquilibrium` | Repaired Beckmann potential including all PT fares; see `## Formalization Notes` (Item 1) |
| Lemma 1 (LMP monotonicity, App. B) | `lmpPrice_continuousOn`, `lmpPrice_monotoneOn`, `lmpPrice_strictMonoOn` | Strict monotonicity for $\alpha > 0$; see `## Formalization Notes` (Item 2) |
| Definition 2 & Smith equivalence (App. B) | `isWardropEquilibrium_iff_vi` | Uses `GameTheory.IsVariationalInequalitySol` |
| Proposition 2 (WE uniqueness, Sec. III / App. B) | `wardropEquilibrium_arcFlow_unique`, `wardropEquilibrium_hubChargingNeed_unique` | Arc flows unique for $\alpha \ge 0$; CSO charging needs unique for $\alpha > 0$; see `## Formalization Notes` (Item 2) |
| Proposition 3 (Algorithm 1 convergence, Sec. IV / App. C) | `trilevel_mitsos_convergence`, `trilevel_mitsos_output_at_stop`, `trilevel_mitsos_first_stop` | Finite termination at $K \ge 1$ on $[\alpha_{\min}, \overline{\alpha}]$ ($\alpha_{\min} > 0$), $\varepsilon$-feasible and dominating all $(\varepsilon/3)$-feasible and exact solutions; see `## Formalization Notes` (Item 3) |
| Simulated annealing kernel (eq. (23), Sec. IV-B) | `saCooling`, `saAcceptProb`, `saAcceptProb_mem_Ioc`, `saAcceptProb_eq_one_of_ge`, `saAcceptProb_antitone_of_lt` | Acceptance probability, bounds, and monotonicity for nonzero reference value |
