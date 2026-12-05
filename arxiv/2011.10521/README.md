# Zero Queueing for Multi-Server Jobs (`arXiv:2011.10521v2`)

Lean 4 formalization of Weina Wang, Qiaomin Xie, and Mor Harchol-Balter, *"Zero Queueing for Multi-Server Jobs"* (`arXiv:2011.10521v2`, submitted 2020-11-20, updated 2021-02-04).

All definitions, lemmas, theorems, claims, and non-vacuity witnesses are verified in Lean 4 (`namespace Papers.arxiv_2011_10521`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Zero Queueing for Multi-Server Jobs*
- **Author(s)**: Weina Wang, Qiaomin Xie, Mor Harchol-Balter
- **Copyright**: Copyright © 2020 Weina Wang, Qiaomin Xie, Mor Harchol-Balter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10521 (`arXiv:2011.10521v2`); arXiv cs.PF (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Standard Lean axioms only**: Every result in `Papers.arxiv_2011_10521` and its supporting `PaperLib` library modules (`PaperLib.Probability.MarkovProcess.UniformizedDrift`, `PaperLib.Probability.MarkovProcess.UniformizedErgodicity`, and `PaperLib.Probability.PointProcess.CenteredPoissonMaximal`) relies exclusively on standard Lean axioms.
- **Remark 1 open conjecture**: The proved parts of Remark 1—the iterated weak limit $\lim_{t \to \infty} \lim_{n \to \infty} X^{(n)}(t)/\lambda^{(n)} = (1/\mu_i)_i$ (Eq. (20)) and fixed-$n$ ergodic convergence in total variation and weak topology—are proved unconditionally as `transient_iterated_limit` and `fixed_n_tendsto_tvDist_stationary`. The open stationary limit-interchange conjecture $\lim_{n \to \infty} \lim_{t \to \infty} X^{(n)}(t)/\lambda^{(n)} = (1/\mu_i)_i$ (Eq. (21)) is formalized explicitly as the `Prop` definition `StationaryFluidLimitConjecture` (together with `stationaryFluidLimitConjecture_iff`), not as an axiom.
- **Empirical simulations (Section 7)**: Numerical Monte-Carlo experiments (Simulation Sets I–III and Table 2 in `simulations.tex`) are empirical plots and tables rather than mathematical theorems; the parameter specification and theoretical guarantees for Set I at $n = 1024$ are verified concretely by `simulationSetI_1024_witness`.

## Module Map

- `Papers/arxiv_2011_10521/Defs.lean` — Multi-server FCFS queueing model `MultiServerFCFS`, FCFS prefix/queue decomposition (`servicePrefix`, `queuedList`), Figure 2 verification (`figure2_multiserver_example`), CTMC jump rates `qRate`, uniformized kernel `unifKernel`, irreducibility/aperiodicity, and queueing probability bound Eq. (3) (`queueingProb_le`).
- `Papers/arxiv_2011_10521/FluidModel.lean` — Measurable integral Gronwall inequality via Picard iteration (`le_mul_exp_of_le_add_mul_intervalIntegral`), fluid ODE (`fluidDrift`, `fluidSolution`, `fluidVecSolution`), closed-form solution (`fluidSolutionClosedForm`, `fluidSolution_eq_closedForm`), convergence to $(1/\mu_i)_i$, and Claim 1 algebraic saturation margin (`claimAlpha`, `claimDelta`, `sum_mul_le_one_of_abs_sub_fluidSolution_le`).
- `Papers/arxiv_2011_10521/DiminishingQueueing.lean` — Expected-work Lyapunov potential `lyapunovG`, drift bound (Lemma 5.1), positive recurrence (Theorem 4.1), Hajek/BGT drift bounds (Lemma 5.2), steady-state integrability (Lemma 5.3) and state-space-collapse moment bound (Lemma 5.4), diminishing queueing upper bound and limit (Theorem 4.2), scaling-regime Regions 1–4 (Figure 3), and concrete witnesses (`simulationSetI_1024_witness`, `region4_nontrivial_bound_witness`).
- `Papers/arxiv_2011_10521/CouplingStep.lean` — Uniformized one-step coupling `(uStep, yStep)` on `List (Fin K) × (Fin K → ℕ)` with exact `unifKernel` marginal law (`map_uStep_eq_unifKernel`) and below-capacity count invariance (`coupledStep_snd_eq_classCount`).
- `Papers/arxiv_2011_10521/Coupling.lean` — Continuous-time coupled Poisson-clocked probability measure `coupledMeasure`, coupled FCFS trajectory `coupledFCFS`, auxiliary decoupled `M/M/(n / m_i)` queue-length process `auxQueue`, exact `ctmcKernel` marginal law (`map_coupledFCFS_eq_ctmcKernel`), and pathwise coupling until capacity saturation (`ae_coupledFCFS_eq_auxQueue_of_forall_sum_mul_le`).
- `Papers/arxiv_2011_10521/CouplingFiltration.lean` — Conditional-expectation set-integral bounds, four-factor filtration independence (`indepFun_past_future_step`), Poisson exponential tail moments, and compensator regularity for state-dependent mark counts.
- `Papers/arxiv_2011_10521/CouplingConcentration.lean` — Maximal Bennett concentration on `[0, T]` via dyadic exponential supermartingales for `coupledArrCount` (`coupledArrCount_maximal_bennett`) and `coupledDepCount` (`coupledDepCount_maximal_bennett`).
- `Papers/arxiv_2011_10521/TransientAnalysis.lean` — Kurtz centered integral representation (`auxQueueScaled_eq_integral`), Step 1 deviation bound (`auxQueue_finite_time_deviation_le`), Claim 1 and Step 2 coupling bound (`claim1_coupledFCFS_eq_auxQueue`, `coupledFCFS_ne_auxQueue_prob_le`), Theorem 4.3 (`transient_fluid_approximation`), Remark 1 (`transient_iterated_limit`, `fixed_n_tendsto_tvDist_stationary`, `StationaryFluidLimitConjecture`), and joint three-class witness (`transientAnalysis_threeClass_witness`).

## Source-to-Lean Correspondence (`arXiv:2011.10521v2`)

| Compiled source item (`arXiv:2011.10521v2`) | Lean declaration(s) in `Papers.arxiv_2011_10521` |
|:--- |:--- |
| Model, Figure 2, Eq. (3) (`model.tex:112`, `introduction.tex:24`) | `MultiServerFCFS`, `servicePrefix`, `queuedList`, `figure2_multiserver_example`, `qRate`, `unifKernel (qRate Q) Q.unifRate`, `queueingProb`, `queueingProb_le` |
| Theorem 4.1, Eq. (4) (`results.tex:8`, `diminishing.tex:101`) | `stability_condition` |
| Theorem 4.2, Eqs. (5)–(6) (`results.tex:19`, `diminishing.tex:113`) | `diminishing_queueing_upper_bound`, `diminishing_queueing_limit` |
| Joint scaling Regions 1–4, Figure 3 (`introduction.tex:78-106`) | `scaling_regime_diminishing`, `region1_constant_constant`, `region2_constant_scaling`, `region3_heavy_constant`, `region4_joint_scaling` |
| Lemma 5.1, Eqs. (9)–(12) (`diminishing.tex:36,67,91`) | `lyapunovG`, `driftBoundH`, `ctmcDrift_lyapunovG_eq`, `drift_lyapunovG_le` |
| Lemma 5.2 (`diminishing.tex:155`) | `bounds_via_drift` |
| Lemma 5.3 (`diminishing.tex:180`) | `stationary_lyapunovG_lt_top` |
| Lemma 5.4, Eq. (14) (`diminishing.tex:208`) | `stationary_ssc_bound` |
| Fluid ODE, Eqs. (7), (15)–(16) (`results.tex:35`, `process-level.tex:20,25`) | `fluidDrift`, `fluidVecDrift`, `fluidSolution`, `fluidVecSolution`, `fluidSolutionClosedForm`, `fluidSolution_eq_closedForm`, `tendsto_fluidSolution_atTop`, `tendsto_fluidVecSolution_atTop` |
| Claim 1, Eq. (25) (`proof_process_level.tex:78-85`) | `claimAlpha`, `claimDelta`, `claimAlpha_lt_one`, `claimDelta_pos`, `sum_mul_le_one_of_abs_sub_fluidSolution_le`, `claim1_coupledFCFS_eq_auxQueue` |
| Theorem 4.3, Eq. (8) (`results.tex:43`, `process-level.tex:55-89`, `proof_process_level.tex:3-108`) | `transient_fluid_approximation_exists`, `transient_fluid_approximation`, `transientAnalysis_threeClass_witness` |
| Remark 1, Eqs. (20)–(21) (`process-level.tex:93-116`) | `transient_pointwise_in_probability`, `transient_pointwise_weak`, `transient_iterated_limit`, `fixed_n_tendsto_tvDist_stationary`, `StationaryFluidLimitConjecture`, `stationaryFluidLimitConjecture_iff` |
