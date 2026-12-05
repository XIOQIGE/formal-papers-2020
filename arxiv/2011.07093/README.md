# Interdicting Restructuring Networks with Applications in Illicit Trafficking (`arXiv:2011.07093v4`)

Lean 4 formalization of the mathematical definitions, formulations, structural flow-preservation
results, dual reformulations, per-plan and rational partial-information master problems,
decision-dependent column-and-constraint generation (C&CG) algorithm, and illicit-network modeling
constructions of `arXiv:2011.07093v4` (updated 2022-12-02), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Interdicting Restructuring Networks with Applications in Illicit Trafficking*
- **Author(s)**: Daniel Kosmas, Thomas C. Sharkey, John E. Mitchell, Kayse Lee Maass, Lauren Martin
- **Copyright**: Copyright © 2020 Daniel Kosmas, Thomas C. Sharkey, John E. Mitchell, Kayse Lee Maass, Lauren Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07093 (`arXiv:2011.07093v4`, submitted 2020-11-13, updated 2022-12-02); arXiv `math.OC`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record minor typographical index corrections and explicit modeling conventions
used while formalizing Kosmas, Sharkey, Mitchell, Maass, and Martin, *Interdicting Restructuring
Networks with Applications in Illicit Trafficking* (`arXiv:2011.07093v4`, updated 2022-12-02). All
mathematical claims in `arXiv:2011.07093v4` hold as intended under these conventions.

### 1. Per-plan projection constraints Eqs. (16)–(21) (`main.tex:458-468`)

- **Index alignment in Eqs. (17)–(18)** (`main.tex:459-460`): The displayed incoming-arc
  inequalities write $\delta_i^{\text{in}, k}$ instead of $\delta_j^{\text{in}, k}$ and sum over
  $j : (i, j) \in A^R$ instead of $i : (i, j) \in A^R$, whereas the accompanying prose
  (`main.tex:465-468`) and the symmetric outgoing Eqs. (20)–(21) use node $j$ for incoming arcs and
  node $i$ for outgoing arcs. `IsPerPlanProjectionFeasible` (`PerPlanMaster.lean`) adopts the
  intended per-node indices.
- **Zero-denominator form of Eqs. (18) and (21)** (`main.tex:460, 463`): To avoid dividing by zero
  when a node $j$ (or $i$) has no restructured arcs in a previously visited plan $z^k$,
  `IsPerPlanProjectionFeasible` writes Eqs. (18) and (21) in cross-multiplied form
  $(\sum_{i : (i, j) \in A^R} z^{\text{in}, k}_{ij}) \delta^{\text{in}, k}_j \le
  \sum_{i : (i, j) \in A^R} z^{\text{in}, k}_{ij} w^{\text{in}, k}_{ij}$ (and symmetrically for
  `out`). `isPerPlanProjectionFeasible_div_iff` proves equivalence with the divided expression
  whenever the denominator is positive, while allowing $\delta = 1$ cleanly when the denominator is
  zero (`main.tex:467`).
- **Floor-linearization tolerance $\gamma > 0$ in Eqs. (16) and (19)** (`main.tex:458, 461`):
  Enforcing $\kappa = \lfloor q \sum y_h \rfloor$ across fractional products requires
  $0 < \gamma \le 1 - \operatorname{fract}(q \sum y_h)$ for every $y \in Y$ and non-terminal node.
  `IsValidFloorEps` records this bound explicitly, and `exists_isValidFloorEps` proves that such a
  strictly positive $\gamma$ always exists on any finite network.

### 2. Section 4.1 rational shared-$w$ constraints Eqs. (25)–(26) (`main.tex:573-574`)

- **Index alignment**: Eq. (25) displays $a_i, b_i$ instead of $a_j, b_j$ for the incoming node $j$,
  and Eq. (26) repeats the incoming parent sum $\{l : (l, j) \in A\}$ instead of the outgoing child
  sum $\{h : (i, h) \in A\}$. `IsRationalSharedWFeasible` (`PerPlanMaster.lean`) uses the intended
  node-matched parameters and neighbor sums (`a j, b j` over incoming parents of $j$ in Eq. (25);
  `a i, b i` over outgoing children of $i$ in Eq. (26)).

### 3. Standing network and boundary conventions (`main.tex:83, 125-134, 327-411, 523-553`)

- **Positive restructurable arc capacities in Lemma 1** (`main.tex:83, 178-187, 779-791`): The
  necessity (converse) direction of Lemma 1 requires $u^R_{ij} > 0$, which is stated explicitly as
  `0 < N.restCap e` in `maxFlowVal_noRestructuring_lt_singleArc` and `maxFlowVal_singleArc_eq_iff`.
- **Uncapacitated terminals and terminal restructuring** (`main.tex:83, 125-134, 372`):
  `ParticipantNetwork.toRestructuringNetwork` places the terminals at `source = (P.source, true)`
  and `sink = (P.sink, false)`, making maximum flow strictly independent of `nodeCap` at $s$ and $t$
  (`maxFlowVal_toRestructuringNetwork_indep_terminalCap`). Model (1) (`main.tex:125`) writes
  $\sum_{(s, i) \in A} x_{si}$ while Eq. (24) (`main.tex:524`) writes
  $\sum_{(s, j) \in A \cup A^R} x_{sj}$ (accommodating supplier promotion $z^{\text{in}}_{sj}$ in
  `main.tex:372`), and Algorithm 1 Step 2 (`main.tex:547`) uses the circulation notation $x_{ts} < U$
  (`main.tex:134`) for the optimal response flow value. `NoTerminalRestructuring` records the
  standing convention that `zIn` targets non-terminal nodes $j \in N \setminus \{s, t\}$ and `zOut`
  originates at non-terminal nodes $i \in N \setminus \{s, t\}$.
- **Potential gauge $\pi_s = 1, \pi_t = 0$ in dual formulations Eqs. (13)–(15) and (22)–(23)**
  (`main.tex:327-411, 473-508`): Our dual predicates enforce $\pi_s = 1$ and $\pi_t = 0$ explicitly
  (proved equivalent to shift-invariant potentials via `IsShiftInvariantDualFeasible` in
  `DualFormulations.lean`), handling general directed multigraphs including direct $(s, t)$ arcs
  uniformly.

## Scope

- **Carriers**: All networks, flows, circulations, residual networks, augmenting walks, minimum
  `(s, t)`-cuts, and vertex-splitting reductions are built directly on `TauCeti.Combinatorics.Network`
  (`TauCeti.Network`, `TauCeti.Flow`, `TauCeti.ReturnHom`, `TauCeti.ResidualHom`,
  `TauCeti.PositiveReachable`, `TauCeti.TerminalCut.IsMinimum`, `TauCeti.SplitHom`). Every Lean
  declaration in this formalization resides inside `namespace Papers.arxiv_2011_07093`.
- **Coverage**: Every mathematical definition, lemma, theorem, optimization formulation, algorithm,
  and modeling reduction in `arXiv:2011.07093v4` (`main.tex` Sections 2–5 and Appendix A) is
  formalized. Empirical AMPL/Gurobi solver timings, synthetic drug-trafficking case-study tables,
  and benchmark plots in Sections 5–6 (`main.tex:635-770`) are computational experiments rather than
  mathematical theorems and are outside the scope of deductive formalization.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2011_07093/Defs.lean` | `RestructuringNetwork`, `CombinedHom`, `InterdictionPlan`, `RestructuringPlan`, `effectiveCap`, `interdictedCap`, `maxFlowVal`, strong max-flow/min-cut duality, monotonicity, and flow lifting/restriction. |
| `Papers/arxiv_2011_07093/Bilevel.lean` | Return-arrow circulation Model (1), defender subproblem Eq. (24) (`optResponseVal`), `bilevelOptVal`, `mfnipOptVal`, Definition 1 (`IsMonotonicRestructuring`), and Definition 2 (`IsFeasibleCutSolution`, `IsActiveFeasibleCutSolution`). |
| `Papers/arxiv_2011_07093/FlowPreservation.lean` | Auxiliary residual network $D_f$ (`residualAuxCap`), minimum cut $[U, \bar{U}]$ (`residualSourceFinset`), bi-directional Lemma 1 (`maxFlowVal_singleArc_eq_iff`, Appendix A), Theorem 1 Parts 1 and 2 (`maxFlowVal_eq_of_no_completing_subset`, sharpness `maxFlowVal_noRestructuring_lt_of_completesSimpleSTPath`), and Section 2.2 flow-increase / MFNIP-suboptimality witness. |
| `Papers/arxiv_2011_07093/DualFormulations.lean` | Trilevel dual Eq. (13) (`tlforigOptVal`), linearized dual Eq. (14) (`tlfOptVal`), cut-solution conversions, inner LP strong duality, Theorem 2 (`tlforigOptVal_eq_tlfOptVal`, `tlfOptVal_eq_bilevelOptVal`), and full-enumeration Eq. (15) (`tlfFEOptVal`). |
| `Papers/arxiv_2011_07093/PartialInfo.lean` | Generic single-mode partial-information sub-plan projection `projectPlan`, Big-$M$ eligibility indicators (`IsBigMFeasible`, `IsCompatibleBigM`), partial-information LP duality, and single-mode full/partial master formulations. |
| `Papers/arxiv_2011_07093/Algorithm.lean` | Generic single-mode decision-dependent C&CG (`IsCncgRun`, `cncgRun`), finite convergence bound, $\varepsilon$-optimality, zero-tolerance convergence, and concrete decision-dependent model `demoNetwork_nonvacuous`. |
| `Papers/arxiv_2011_07093/IllicitNetworks.lean` | Uncapacitated-terminal vertex splitting (`ParticipantNetwork`, `SplitRestHom`, `maxFlowVal_toRestructuringNetwork_indep_terminalCap`), Section 3.1 attacker set Eqs. (2)–(4) (`illicitInterdictionSet`), Section 3.2 bidirectional defender set Eqs. (5)–(12) (`IsFeasibleTwoModePlan`, `illicitRestructuringSet`, Definition 1 monotonicity), two-mode duals Eqs. (13)–(15) & Theorem 2 (`twoModeTlfOptVal_eq_bilevelOptVal`, `twoModeTlfFEOptVal_eq_bilevelOptVal`), and Section 5 Eq. (27) full-plan indicator (`twoModeFullPlanFeasibleConstraint`, `min_twoModeFullPlanFeasible_iff`). |
| `Papers/arxiv_2011_07093/PerPlanMaster.lean` | Section 4 per-plan projection constraints Eqs. (16)–(21) (`IsValidFloorEps`, `exists_isValidFloorEps`, `IsPerPlanProjectionFeasible`, `projectTwoMode_eq_self_of_feasible`, `exists_perPlanProjection_feasible_in_Z`), master problems Eqs. (22)–(23) and Theorem 3 (`perPlanPEwPOptVal_le_perPlanFEwPOptVal`, `perPlanFEwPOptVal_eq_bilevelOptVal`), Section 4.1 rational shared-$w$ constraints Eqs. (25)–(26) (`IsRationalSharedWFeasible`, `rationalPEwPOptVal_le_rationalFEwPOptVal`, `rationalFEwPOptVal_eq_bilevelOptVal`), and 5-node hierarchical witnesses (`exists_nondegenerate_perPlan_illicitNetwork`, `exists_nondegenerate_rational_illicitNetwork`). |
| `Papers/arxiv_2011_07093/TwoModeAlgorithm.lean` | Algorithm 1 and Theorem 4 directly on `v4`'s two-mode per-plan master Eq. (23) (`IsPerPlanCncgRun`, `perPlanCncgRun`, `perPlanCncg_terminates_le_card`, `perPlanCncgRun_converges_zero_tol`) and on Section 4.1's rational shared-$w$ master Eqs. (25)–(26) (`IsRationalCncgRun`, `rationalCncgRun`, `rationalCncg_terminates_le_card`, `rationalCncgRun_converges_zero_tol`). |

## Source-to-Lean Correspondence

| Source item (`arXiv:2011.07093v4`, `main.tex`) | Key Lean declarations (`Papers.arxiv_2011_07093`) |
|:--- |:--- |
| Model (1) circulation & uncapacitated terminals (`main.tex:124-134`) | `RestructuringNetwork.IsRawModel1Circulation`, `RestructuringNetwork.IsModel1Circulation`, `RestructuringNetwork.sSup_model1Circulation_eq_maxFlowVal`, `RestructuringNetwork.jointModel1_sSup_eq_optResponseVal`, `RestructuringNetwork.bilevelOptVal`, `ParticipantNetwork.maxFlowVal_toRestructuringNetwork_indep_terminalCap` |
| Section 2.2 flow increase & MFNIP comparison (`main.tex:141-172`) | `RestructuringNetwork.mfnipOptVal_le_bilevelOptVal_of_zero_mem`, `exists_flowIncrease_and_mfnipSuboptimal` |
| Auxiliary network $D_f$ & cut $[U, \bar{U}]$ (`main.tex:175-177`) | `RestructuringNetwork.residualAuxCap`, `RestructuringNetwork.residualSourceSet`, `RestructuringNetwork.residualSourceFinset`, `RestructuringNetwork.isMinimum_interdictedCap_residualSourceFinset` |
| Lemma 1 & Appendix A (`main.tex:178-187, 779-791`) | `RestructuringNetwork.maxFlowVal_singleArc_eq_of_sinkside`, `RestructuringNetwork.maxFlowVal_singleArc_eq_of_sourceside`, `RestructuringNetwork.maxFlowVal_singleArc_eq_of_crosscut`, `RestructuringNetwork.maxFlowVal_noRestructuring_lt_singleArc`, `RestructuringNetwork.maxFlowVal_singleArc_eq_iff` |
| Theorem 1 Parts 1 and 2 (`main.tex:192-199`) | `RestructuringNetwork.maxFlowVal_eq_of_sinkside_or_sourceside`, `RestructuringNetwork.optResponseVal_eq_of_sinkside_or_sourceside`, `RestructuringNetwork.CompletesSimpleSTPath`, `RestructuringNetwork.maxFlowVal_eq_of_no_completing_subset`, `RestructuringNetwork.optResponseVal_eq_of_no_completing_subset`, `RestructuringNetwork.maxFlowVal_noRestructuring_lt_of_completesSimpleSTPath` |
| Section 3.1 attacker constraints Eqs. (2)–(4) (`main.tex:212-224`) | `IsFeasibleNodeInterdiction`, `illicitInterdictionSet`, `nodeInterdictionPlan` |
| Section 3.2 defender constraints Eqs. (5)–(12) (`main.tex:235-308`) | `TwoModePlan`, `IsFeasibleTwoModePlan`, `twoModeFeasibleSet`, `illicitRestructuringSet` |
| Definition 1: monotonic $Z(y)$ (`main.tex:317-321`) | `IsMonotonicRestructuring`, `isMonotonicRestructuring_illicitRestructuringSet` |
| Trilevel dual Eq. (13) & Definition 2 (`main.tex:327-349`) | `RestructuringNetwork.IsTlforigDualFeasible`, `RestructuringNetwork.tlforigOptVal`, `RestructuringNetwork.IsFeasibleCutSolution`, `RestructuringNetwork.tlforigOptVal_eq_bilevelOptVal` |
| Linearized dual Eq. (14) & Theorem 2 (`main.tex:357-390`) | `RestructuringNetwork.IsTlfDualFeasible`, `RestructuringNetwork.tlfOptVal`, `RestructuringNetwork.tlforigOptVal_eq_tlfOptVal`, `RestructuringNetwork.tlfOptVal_eq_bilevelOptVal`, `ParticipantNetwork.IsTwoModeTlfDualFeasible`, `ParticipantNetwork.twoModeTlfOptVal_eq_bilevelOptVal` |
| Full enumeration Eq. (15) (`main.tex:398-410`) | `RestructuringNetwork.tlfFEOptVal_eq_bilevelOptVal`, `ParticipantNetwork.twoModeTlfFEOptVal_eq_bilevelOptVal` |
| Per-plan projection Eqs. (16)–(21) (`main.tex:458-468`) | `IsValidFloorEps`, `exists_isValidFloorEps`, `IsPerPlanProjectionFeasible`, `isPerPlanProjectionFeasible_div_iff`, `IsPerPlanProjectionFeasible.kappaIn_eq_floor`, `IsPerPlanProjectionFeasible.kappaOut_eq_floor`, `IsPerPlanProjectionFeasible.projectTwoMode_eq_self_of_feasible`, `exists_perPlanProjection_feasible_in_Z` |
| Master problems Eqs. (22)–(23) & Theorem 3 (`main.tex:473-514`) | `ParticipantNetwork.IsPerPlanFEwPFeasible`, `ParticipantNetwork.perPlanFEwPOptVal`, `ParticipantNetwork.IsPerPlanPEwPFeasible`, `ParticipantNetwork.perPlanPEwPOptVal`, `ParticipantNetwork.perPlanPEwPOptVal_le_perPlanFEwPOptVal`, `ParticipantNetwork.perPlanFEwPOptVal_eq_bilevelOptVal`, `ParticipantNetwork.perPlanFEwPOptVal_eq_tlfFEOptVal`, `exists_nondegenerate_perPlan_illicitNetwork` |
| Subproblem Eq. (24), Algorithm 1, & Theorem 4 (`main.tex:523-562`) | `RestructuringNetwork.optResponseVal`, `TwoModeCncgIterate`, `TwoModeCncgTrace`, `ParticipantNetwork.IsPerPlanCncgRun`, `ParticipantNetwork.perPlanCncgRun`, `ParticipantNetwork.perPlanCncg_terminates_le_card`, `ParticipantNetwork.IsPerPlanCncgRun.eps_optimal`, `ParticipantNetwork.IsPerPlanCncgRun.converges_zero_tol`, `ParticipantNetwork.perPlanCncgRun_converges_zero_tol`, `RestructuringNetwork.IsCncgRun`, `RestructuringNetwork.cncgRun_converges_zero_tol` |
| Section 4.1 rational shared-$w$ Eqs. (25)–(26) (`main.tex:568-578`) | `IsRationalSharedWFeasible`, `minRationalW`, `isRationalSharedWFeasible_iff`, `ParticipantNetwork.rationalPEwPOptVal_le_rationalFEwPOptVal`, `ParticipantNetwork.rationalFEwPOptVal_eq_bilevelOptVal`, `ParticipantNetwork.rationalFEwPOptVal_eq_perPlanFEwPOptVal`, `ParticipantNetwork.IsRationalCncgRun`, `ParticipantNetwork.rationalCncgRun_converges_zero_tol`, `exists_nondegenerate_rational_illicitNetwork` |
| Section 5 Eq. (27) full-plan indicator $f^k$ (`main.tex:610-628`) | `twoModeFullPlanFeasibleConstraint`, `min_twoModeFullPlanFeasible_iff`, `fullPlanFeasibleConstraint`, `min_fullPlanFeasible_iff` |
