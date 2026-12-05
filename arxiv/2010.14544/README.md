# arXiv:2010.14544v1: The Fundamental Equations of Change in Statistical Ensembles and Biological Populations

Lean 4 formalization of Steven A. Frank and Frank J. Bruggeman, *"The fundamental equations of change in statistical ensembles and biological populations"* (`arXiv:2010.14544v1`, *Entropy* 22(12):1395, 2020), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *The fundamental equations of change in statistical ensembles and biological populations*
- **Author(s)**: Steven A. Frank, Frank J. Bruggeman
- **Copyright**: Copyright © 2020 Steven A. Frank, Frank J. Bruggeman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.14544 (`arXiv:2010.14544v1`); DOI: https://doi.org/10.3390/e22121395; arXiv q-bio.PE (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All formal mathematical definitions, equations, equivalences, differential limits, information-geometric identities, and d'Alembert force decompositions in `natPhys.tex` (`arXiv:2010.14544v1`, lines 76–163) are formalized in Lean 4 inside `namespace Papers.arxiv_2010_14544` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers for finite probability distributions (`ProbabilityTheory.IsProbDist`, `PMF`), expectation and Shannon entropy (`InformationTheory.surprisal`, `InformationTheory.pmfShannonEntropyReal`, `InformationTheory.shannonEntropyReal`), statistical covariance and variance (`ProbabilityTheory.covariance`, `ProbabilityTheory.variance`), Euclidean geometry (`EuclideanSpace ℝ X`), and quadratic-mean parametric score and Fisher information (`InformationTheory.HasScoreAt`, `InformationTheory.fisherInfo`).

Explicit scope boundaries:
- Historical, biological, and qualitative commentary referencing outside works (such as non-moment statistics like the harmonic mean noted in closing prose) lies outside the formal theorem scope.
- The discrete covariance and conservation identities require the standing absolute-continuity condition $p_i = 0 \implies p'_i = 0$ (whose necessity is proved in `exists_dot_ne_covariance_without_support`).
- The iterated relative differential $\mathbf{N} = \mathrm{d}\ln \boldsymbol{\phi} = \mathrm{d}\ln^2 \mathbf{p}$ is formalized via the logarithmic derivative $\dot{\phi}_i / \phi_i = \frac{\mathrm{d}}{\mathrm{d}t}\ln \lvert \phi_i \rvert$ under $\dot{p}_i(t) \ne 0$, because total probability conservation prevents $\phi_i(t) > 0$ from holding simultaneously for all states (`not_forall_pos_relativeRate`) and $\dot{p}_i(t) = 0$ breaks the inertial work identity (`exists_inertial_identity_counterexample_of_zero_deriv`).
- For a two-state probability simplex (`Fin 2`), total probability conservation gives the binary force balance $F_0 + N_0 = F_1 + N_1$ (`dalembert_binary_force_eq`), while coordinatewise $(F_i + N_i)\dot{p}_i = \ddot{p}_i$ (`dalembert_component_balance`) vanishes precisely when $\ddot{p}_i = 0$.

## Module Map

| File | Module | Contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2010_14544.lean](Papers/arxiv_2010_14544/) | `Papers.arxiv_2010_14544` | Public umbrella re-exporting all three submodules |
| [PriceEquation.lean](Papers/arxiv_2010_14544/PriceEquation.lean) | `Papers.arxiv_2010_14544.PriceEquation` | Discrete expectations, Shannon entropy of surprisal, Price equation, covariance form, discrete canonical conservation |
| [MomentDynamics.lean](Papers/arxiv_2010_14544/MomentDynamics.lean) | `Papers.arxiv_2010_14544.MomentDynamics` | Surprisal rate, Nicholson et al. moment dynamics, differential limit of the Price equation, continuous canonical conservation |
| [FisherAndDAlembert.lean](Papers/arxiv_2010_14544/FisherAndDAlembert.lean) | `Papers.arxiv_2010_14544.FisherAndDAlembert` | Direct force, Fisher metric identity and `InformationTheory.fisherInfo` bridge, inertial force, generalized d'Alembert principle |

## Main Formalized Results

1. **Expectation and Shannon entropy of surprisal** (`natPhys.tex`, lines 80, 104):
   - `discreteMean_eq_integral_toMeasure`, `discreteMean_surprisal_eq_pmfShannonEntropyReal`, `integral_surprisal_eq_shannonEntropyReal`.
2. **Abstract discrete Price equation & covariance equivalence** (`natPhys.tex`, , lines 108–114):
   - `price_equation`, `price_equation_integral`, `dot_eq_covariance_fitnessExcess`, `price_equation_covariance`.
3. **Discrete canonical conservation Price equation** (`natPhys.tex`, , lines 118–122):
   - `mean_fitnessExcess_eq_zero`, `delta_mean_fitnessExcess_eq_zero`, `canonical_price_equation_discrete`, `canonical_price_equation_variance`.
4. **Nicholson et al. moment dynamics & differential limit** (`natPhys.tex`, , lines 77–80, 116):
   - `hasDerivAt_surprisal`, `integral_surprisalRate_eq_zero`, `nicholson_moment_equation`, `nicholson_moment_equation_integral`.
   - `tendsto_inv_mul_fitnessExcess`, `tendsto_price_selection_term`, `tendsto_price_intrinsic_term`, `tendsto_price_equation_diffQuot`.
   - `canonical_price_equation_continuous`, `canonical_price_equation_continuous_variance`.
5. **Fisher information metric & generalized d'Alembert principle** (`natPhys.tex`, lines 132–156):
   - `dot_directForce_eq_norm_sq`, `dot_directForce_eq_variance_surprisalRate`, `hasScoreAt_of_probDist_path`, `toReal_fisherInfo_eq_norm_sq`, `toReal_fisherInfo_toPMF_toMeasure`.
   - `hasDerivAt_log_abs_eq_relDerivVal`, `hasDerivAt_log_abs_relativeRate`, `dot_inertialForce_eq`, `dalembert_principle`, `dalembert_component_balance`, `dalembert_unconditional`, `dalembert_binary_force_eq`.
6. **Joint non-vacuity and sharpness witnesses**:
   - `exists_price_equation_nontrivial`, `exists_dot_ne_covariance_without_support`, `exists_moment_dynamics_nontrivial`, `exists_fisher_dalembert_nontrivial`, `exists_inertial_identity_counterexample_of_zero_deriv`, `not_forall_pos_relativeRate`.
