# Optimal Policies for a Pandemic: A Stochastic Game Approach and a Deep Learning Algorithm

Lean 4 formalization of the mathematical model, Hamilton–Jacobi–Bellman (HJB) and Feynman–Kac PDE reductions, Enhanced Deep Fictitious Play variational and algorithmic framework, and COVID-19 case-study analysis in `arXiv:2012.06745v1`.

## Formalization Notes

The notes below record two minor mathematical discrepancies identified in the compiled source `main.tex` (`arXiv:2012.06745v1`) during formalization, together with compiling Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2012_06745`.

### 1. Compartment Conservation Law Normalization (`Section 2, Assumption 4, line 243`)

- **Source statement**: Line 203 defines $S^n_t, E^n_t, I^n_t, R^n_t$ as the *proportions* of population in the four compartments of region $n$ at time $t$ (and the cost functional `\eqref{def:J}`, line 212, multiplies these proportions by the regional population $P^n$). Item 4 of the model assumptions (line 243) states:
  $$S^n_t + E^n_t + I^n_t + R^n_t = P^n.$$
- **Note**: Summing the SDEs `\eqref{def:St}`–`\eqref{def:Rt}` (lines 205–208) cancels all drift and diffusion terms identically, so $S^n_t + E^n_t + I^n_t + R^n_t$ is almost surely constant in time and equal to its initial value $S^n_0 + E^n_0 + I^n_0 + R^n_0$. When initialized as population proportions summing to $1$, the conserved sum is $1$ rather than $P^n$, which disagrees with $P^n$ whenever $P^n \neq 1$ (for instance, in the NY-NJ-PA case study where $P^1 = 19.54$, $P^2 = 8.91$, $P^3 = 12.81$).
- **Lean counterexample and repair (`Papers/arxiv_2012_06745/Model.lean`)**:
  - Conservation law: `Papers.arxiv_2012_06745.seir_conservation_law` and `Papers.arxiv_2012_06745.seir_conservation_one`.
  - Disproof when $P^n \neq 1$: `Papers.arxiv_2012_06745.seir_assumption4_false_of_ne_one`, instantiated on admissible multi-region stochastic SEIR solutions in `Papers.arxiv_2012_06745.seirWitness_infectiveDecay` and `Papers.arxiv_2012_06745.seirWitness_stochasticExp`.

### 2. 1-Based Block Index Formula in Vector Drift (`Appendix A.1, \eqref{app:Xt}, line 548`)

- **Source statement**: In Appendix A.1 (lines 534–549), the $N$ regions are indexed by $\mathcal{N} = \{1, 2, \ldots, N\}$ and the stacked vector $x \in \mathbb{R}^{3N}$ is partitioned into three blocks $j \in \mathcal{N}$, $j \in \mathcal{N} + N$, and $j \in \mathcal{N} + 2N$. For the exposed and infectious blocks, the drift formula `\eqref{app:Xt}` (line 548) writes the corresponding region index as
  $$j' = j \bmod N.$$
- **Note**: For $j = 2N \in \mathcal{N} + N$ and $j = 3N \in \mathcal{N} + 2N$, $j \bmod N = 0 \notin \{1, \ldots, N\}$, which falls outside the 1-based region index set $\mathcal{N}$ (and corresponds to the last region $N$ rather than $0$).
- **Lean counterexample and repair (`Papers/arxiv_2012_06745/CaseStudy.lean`)**:
  - Disproof of raw $j \bmod N$: `Papers.arxiv_2012_06745.appA1RawIndex_not_mem_Icc_of_dvd`, with concrete instances `Papers.arxiv_2012_06745.appA1RawIndex_counterexample_one` ($N = 1$, $j \in \{2, 3\}$) and `Papers.arxiv_2012_06745.appA1RawIndex_counterexample_nyNjPa` ($N = 3$, $j \in \{6, 9\}$).
  - Repaired index and drift identity: `Papers.arxiv_2012_06745.appA1CorrectedIndex` ($j' = ((j - 1) \bmod N) + 1 \in \{1, \ldots, N\}$, `appA1CorrectedIndex_mem_Icc`, `appA1CorrectedIndex_block_eq`) and `Papers.arxiv_2012_06745.appA1RepairedDrift_eq_seirDrift`.

## Source & Attribution

- **Title**: *Optimal Policies for a Pandemic: A Stochastic Game Approach and a Deep Learning Algorithm*
- **Author(s)**: Yao Xuan, Robert Balkin, Jiequn Han, Ruimeng Hu, Hector D. Ceniceros
- **Copyright**: Copyright © 2020 Yao Xuan, Robert Balkin, Jiequn Han, Ruimeng Hu, Hector D. Ceniceros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.06745 (`arXiv:2012.06745v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, counterexamples, and amended statements in `Papers.arxiv_2012_06745` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  1. Multi-region travel-induced infection flux and reduction to the effective transmission matrix $\beta^{nk}$, remainder bounds, dominance thresholds, and lockdown attenuation (`Transmission.lean`).
  2. Multi-region stochastic SEIR differential game on `MultiWienerSpace (Fin (2 * N))`, equivalence between componentwise and vector SDE formulations, compartment proportion conservation law, redundancy of the removed compartment $R^n$, Markovian Nash equilibrium characterization via `GameTheory.IsNashEquilibriumOn`, and non-degenerate process witnesses (`Model.lean`).
  3. Coupled and decoupled HJB PDE operators, quadratic decomposition of the lockdown Hamiltonian, closed-form optimal lockdown control $\ell^{n,m+1}$ and uniqueness on $[0, 1]$, exposed-vs-susceptible value sensitivity, and exact equivalence with the semilinear Feynman–Kac PDE (`EquilibriumHJB.lean`).
  4. Continuous-time and Euler–Maruyama discrete Enhanced Deep Fictitious Play variational objectives, Feynman–Kac zero-loss optimality, $\tau = 0$ degeneration to original deep fictitious play, $\tanh$/sigmoid neural network admissibility and differentiability on `NeuralNetwork.ANN` and `Real.sigmoid`, Algorithm 1 stage iteration, and $\Theta(M^2) \to \Theta(M)$ evaluation / $\Theta(M) \to \mathcal{O}(1)$ memory complexity reductions (`DeepFictitiousPlay.lean`).
  5. NY-NJ-PA COVID-19 case-study parameters, comparative statics in death-attention weight $a$ and compliance $\theta$, existence of multiple Nash equilibria in a continuous-action two-region two-step discrete SEIR game, and Lean 4 counterexamples and amended statements for two minor formula discrepancies (`CaseStudy.lean` and `## Formalization Notes`).
- **Completeness & numerical figures**: Every mathematical definition, model derivation, PDE reduction, algorithmic specification, and analytical claim in `arXiv:2012.06745v1` is formalized (the paper contains no formal theorem environments; its convergence remark cites Han–Hu–Long (2021) for the original DFP setting and leaves extending that convergence analysis to future work). The empirical SGD plots in Figures 1–8 are numerical experiments and are complemented here by exact analytical comparative statics, equilibrium multiplicity results, and explicit trajectory witnesses.

## Module Overview

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2012_06745.lean` | Package root | Re-exports all paper modules under `namespace Papers.arxiv_2012_06745` |
| `Papers/arxiv_2012_06745/Transmission.lean` | Sec. 2 (`S`), Sec. 4.1–4.2, App. A.3 | `travelFluxRate`, `scaledTravelFluxRate`, `effectiveTransmissionRate`, `effectiveLockdownRate`, `scaledTravelFluxRate_sub_effective_ne`, `effectiveTransmissionRate_mul_lt_self`, `nyNjPa_effectiveTransmissionRate_dominance` |
| `Papers/arxiv_2012_06745/Model.lean` | Sec. 2 (`\eqref{def:St}`–`\eqref{def:cost}`, Def. 2.1), App. A.1 | `SeirParams`, `IsAdmissibleSeirParams`, `seirDrift`, `seirDiffusion`, `seirRunningCost`, `IsSeirComponentProcess`, `IsSeirVectorProcess`, `seir_conservation_law`, `seir_conservation_one`, `seir_assumption4_false_of_ne_one`, `IsSeirMarkovianNashEquilibrium`, `seirWitness_stochasticExp` |
| `Papers/arxiv_2012_06745/EquilibriumHJB.lean` | Sec. 2 (`\eqref{def:HJB}`), Sec. 3 (`\eqref{def:HJB-DFP}`–`\eqref{def:PDE-FK}`), App. A.2 | `seirHamiltonian`, `seirHamiltonianNoHealth`, `seirDiffusionGenerator`, `seirHJBResidual`, `seirDecoupledHJBResidual`, `seirHamiltonianNoHealth_eq_quadratic`, `dfpOptimalLockdown`, `dfpOptimalLockdown_isMinOn`, `dfpOptimalLockdown_unique_min`, `partial_e_sub_partial_s_nonneg_of_diff_le`, `dfpFkDrift`, `dfpFkDriver`, `seirDecoupledHJB_eq_feynmanKacPDE` |
| `Papers/arxiv_2012_06745/DeepFictitiousPlay.lean` | Sec. 3.1–3.2 (Alg. 1, `\eqref{def:varitional_problem}`, `\eqref{eq:cost_discrete}`–`\eqref{eq:discrete_y}`), App. B.1 | `edfpContinuousLoss`, `edfpContinuousLoss_eq_zero_of_feynmanKac`, `TimePartition`, `edfpDiscreteForward`, `edfpDiscreteBackward`, `edfpDiscreteLoss`, `edfpDiscretePathLoss_eq_zero_iff`, `edfpNetwork3`, `seirValueNetwork`, `seirValueNetwork_differentiable_state`, `seirPolicyNetwork`, `seirPolicyNetwork_mem_admissibleMarkovStrategySet`, `edfpRun_fixed_point`, `enhancedDfpCumulativeCalls_lt_original`, `enhancedDfpMemoryNetworks_lt_original` |
| `Papers/arxiv_2012_06745/CaseStudy.lean` | Sec. 4.1–4.2, App. A.1, App. B.3 | `nyNjPaParams`, `seirExpectedCost_mono_deathWeight`, `seirExpectedCost_diff_deathWeight_threshold`, `seirExpectedCost_theta_zero_le_zero_lockdown`, `target_attenuation_lockdown_lt`, `exists_multiple_discreteSeirNashEquilibria`, `appA1RawIndex_not_mem_Icc_of_dvd`, `appA1RepairedDrift_eq_seirDrift` |
| `## Formalization Notes` | Sec. 2 (Assumption 4), App. A.1 (`\eqref{app:Xt}`) | Statement discrepancies, compiling counterexamples, and amended statements |
