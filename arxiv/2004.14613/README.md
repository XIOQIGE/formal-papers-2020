# `arXiv:2004.14613` — Beta Laguerre Processes in a High Temperature Regime

Lean 4 formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms or `megatheorem`s) of Hoang Dung Trinh and Khanh Duy Trinh, *Beta Laguerre processes in a high temperature regime* (`main.tex`). All declarations in `Papers/arxiv_2004_14613/` are isolated inside `namespace Papers.arxiv_2004_14613`.

## Formalization Notes

Statement discrepancies and typographical notes for Hoang Dung Trinh and Khanh Duy Trinh, *Beta Laguerre processes in a high temperature regime* (`arXiv:2004.14613`, `main.tex`).

### 1. Typographical discrepancy in the fourth limiting moment example ($m_4(t)$)

1. **Source location**: `main.tex`, Section 3.3, lines 620–627 (specifically line 625, the formula for $m_4(t)$ in the example $\alpha = 1$, $c = 1$, $\mu_0 = \delta_1$, i.e., $a_k = 1$ for all $k \ge 1$).
2. **Mathematical counterexample**: The paper prints
   $$m_4(t) = 96 - 592 e^{-t} + 256 e^{-2t} + 112 e^{-3t} - 71 e^{-4t}.$$
   Evaluating the printed expression at $t = 0$ gives $96 - 592 + 256 + 112 - 71 = -199 \neq 1 = a_4$. From the self-convolutive recurrence $C_{k,0} = (\alpha + k - 1) C_{k-1,0} + c \sum_{i=0}^{k-1} C_{i,0} C_{k-i-1,0}$ with $\alpha = c = 1$ and $C_{0,0} = 1$, $C_{1,0} = 2$, $C_{2,0} = 8$, $C_{3,0} = 44$, the true stationary fourth moment is
   $$C_{4,0} = (1 + 3)\cdot 44 + (1\cdot 44 + 2\cdot 8 + 8\cdot 2 + 44\cdot 1) = 176 + 120 = 296 \neq 96.$$
   Indeed, $296 - 592 + 256 + 112 - 71 = 1 = a_4$, and the paper's own subsequent formula for $m_5(t)$ on line 626 computes $C_{5,0} = 5 \cdot 296 + (1\cdot 296 + 2\cdot 44 + 8\cdot 8 + 44\cdot 2 + 296\cdot 1) = 1480 + 832 = 2312$, confirming that $96$ is a missing-digit misprint for $296$.
3. **Compiling Lean counterexample**: `Papers.arxiv_2004_14613.stationaryMoment_one_one_four` and `Papers.arxiv_2004_14613.errata_example_m4_constant_term_ne_96` in `Papers/arxiv_2004_14613/MomentODE.lean` prove `stationaryMoment 1 1 4 = 296`, `limitMomentCoeff 1 1 (fun _ ↦ 1) 4 0 = 296 ≠ 96`, and `∀ t : ℝ, limitMoment 1 1 (fun _ ↦ 1) 4 t ≠ 96 - 592 * Real.exp (-t) + 256 * Real.exp (-2 * t) + 112 * Real.exp (-3 * t) - 71 * Real.exp (-4 * t)`.
4. **Formalized statement**: `Papers.arxiv_2004_14613.limitMoment_one_one_const_one_4` in `Papers/arxiv_2004_14613/MomentODE.lean` proves the exact identity `limitMoment 1 1 (fun _ ↦ 1) 4 t = 296 - 592 * Real.exp (-t) + 256 * Real.exp (-2 * t) + 112 * Real.exp (-3 * t) - 71 * Real.exp (-4 * t)`, alongside `limitMoment_one_one_const_one_1`, `_2`, `_3`, and `_5` matching the remaining four formulas verbatim.

### 2. Typographical discrepancy in the initial condition of $\psi$ in Lemma B.1

1. **Source location**: `main.tex`, Appendix B, Lemma B.1, line 739.
2. **Mathematical counterexample**: The comparison equation prints $\psi'(t) = -k \psi(t) + G(t)$, $\psi(t) = \phi_0$ instead of the initial condition $\psi(0) = \phi_0$. Taking $\psi(t) \equiv \phi_0$ identically for all $t$ contradicts $\psi'(t) = -k \psi(t) + G(t)$ whenever $G(t) \neq k \phi_0$ (for instance $k = 1$, $\phi_0 = 0$, $G(t) = 1$ gives $0 = \psi'(t) = 1$, contradiction).
3. **Compiling Lean counterexample**: `Papers.arxiv_2004_14613.errata_lem_ODE1_const_psi_false` in `Papers/arxiv_2004_14613/MomentODE.lean` proves `¬ ∃ ψ : ℝ → ℝ, (∀ t : ℝ, HasDerivAt ψ (-1 * ψ t + 1) t) ∧ (∀ t : ℝ, ψ t = 0)`.
4. **Formalized statement**: `Papers.arxiv_2004_14613.odeFirstOrderSol_mono_of_le` and `Papers.arxiv_2004_14613.le_odeFirstOrderSol_of_hasDerivAt_le` in `Papers/arxiv_2004_14613/MomentODE.lean` formalize the intended initial-value comparison principle with initial condition $\psi(0) = \psi_0 \ge \phi_0 = \phi(0)$ (strictly generalizing $\psi(0) = \phi_0$).

### 3. Additional minor typographical notes (no theorem repair needed)

* `main.tex`, line 228 (Introduction): prints $(\mu_t^{(N)})_{1 \le t \le T}$ for $(\mu_t^{(N)})_{0 \le t \le T}$ (correctly written as $0 \le t \le T$ on lines 218, 227, 228, and in Theorem 3.6 on line 636).
* `main.tex`, line 279 (Section 2.1): prints $\{\pm e\}_{i=1}^N$ for $\{\pm e_i\}_{i=1}^N$.
* `main.tex`, line 328 (Section 2.2): prints $\{\lambda_i(t)\}_{i \le 1 \le N}$ for $\{\lambda_i(t)\}_{1 \le i \le N}$.

## Source & Attribution

- **Title**: *Beta Laguerre processes in a high temperature regime*
- **Author(s)**: Hoang Dung Trinh, Khanh Duy Trinh
- **Copyright**: Copyright © 2021 Hoang Dung Trinh, Khanh Duy Trinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.14613 (`arXiv:2004.14613`, submitted 2020-04-30, updated 2021-03-24); DOI: https://doi.org/10.1016/j.spa.2021.03.002; *Stochastic Processes and their Applications* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All theorems, lemmas, propositions, and explicit examples in `arXiv:2004.14613` (Sections 1–3 and Appendices A–B) are formalized under standard Lean axioms:

- Theorem 1.1, together with the logarithmic initial bound (Equation (4)), the limiting integro-differential equation (Equation (5)), its Stieltjes transform PDE (Remark 3.1), and the stationary equilibrium witness $\mu_t \equiv \nu_{\alpha, c}$, is proved directly in `LimitingEquationBasis.lean`, `LimitingEquationCutoff.lean`, `LimitingEquationReduction.lean`, `LimitingEquationWitness.lean`, `EmpiricalTestMartingale.lean`, and `TightnessLimitingEq.lean` in both $C([0, T], \mathcal{P}(\mathbb{R}))$ and $C([0, T], \mathcal{P}(\mathbb{R}_{\ge 0}))$ (and connected to **H1**–**H2** as in Section 3.1).
- The moment method (Theorem 3.2, Lemma 3.4, Lemma 3.5, Theorem 3.6, and arrows `(i)` and `(ii)` of Diagram (6)) and Appendix A–B results (Theorem A.1, Lemma A.2, Lemma B.1, Lemma B.2) are formalized unconditionally in `EmpiricalMomentSDE.lean`, `MomentODE.lean`, `JacobiEquilibrium.lean`, `ProcessConvergence.lean`, and `PaperLib/Probability/Moments/CarlemanMethod.lean`.
- In Subsection 3.4, the cited Ismail–Letessier–Valent (1988) Tricomi confluent hypergeometric formula for the Stieltjes transform of $\nu_{\alpha, c}$ is proved on the left half-plane $\mathrm{Re}\,z < 0$ in `TricomiStieltjes.lean` (the cited explicit density formula and the cited Section 2.1 Rösler–Voit transition density / Dunkl kernel formula are background remarks not proved in the paper).

## Module Map

### Shared `PaperLib` Foundations

| Module | Summary |
|:--- |:--- |
| `PaperLib/Probability/Moments/CarlemanMethod.lean` | Univariate moment determinacy on closed sets (`MeasureTheory.IsMomentDeterminateOn`, `MeasureTheory.IsMomentDeterminate`), Hamburger and Stieltjes Carleman criteria, Billingsley's unrestricted method of moments (`Theorem 30.2`), and Appendix A (Theorem A.1 and Lemma A.2) process-level method of moments in the uniform Lévy–Prokhorov metric on $C(K, \mathcal{P}(\mathbb{R}))$. |

### Paper Modules (`Papers/arxiv_2004_14613/`)

| Module | Paper correspondence | Key Lean declarations (`Papers.arxiv_2004_14613.*`) |
|:--- |:--- |:--- |
| `BetaLaguerreProcess.lean` | Sections 1–2 (Equations (1)–(3), $W_B$, Equation (8)) | `weylChamberB`, `strictWeylChamberB`, `betaLaguerreEnsembleMeasure`, `empiricalMeasureOfFintype_apply_Iio_zero`, `integral_pow_empiricalMeasureOfFintype`, `empiricalMoment`, `empiricalMoment_mul_le`, `IsRadialDunklTypeBProcess`, `IsBetaLaguerreProcess`, `isBetaLaguerreProcess_half_sq_of_isRadialDunklTypeBProcess` |
| `BetaLaguerreWitness.lean` | Sections 2.1–2.2 non-vacuity witnesses (`N = 1`) | `exists_nontrivial_isRadialDunklTypeBProcess`, `exists_nontrivial_isBetaLaguerreProcess` |
| `EmpiricalMomentSDE.lean` | Sections 3.2–3.3 (Equation (5), Equation (11), Remark 3.1, Equations (13)–(16), Lemma 3.4) | `dividedDiff`, `symmetrized_interaction_sum`, `betaLaguerre_ito_formula_empirical`, `SatisfiesBetaLaguerreLimitingEq`, `resolventTransform_pde_integral_of_limitingEq`, `hasDerivAt_resolventTransform_of_limitingEq`, `integrable_empiricalMoment_of_isBetaLaguerreProcess`, `betaLaguerre_moment_integral_form`, `integral_sq_betaLaguerreMomentMartingale`, `explicit_solution_of_integral_form`, `uniform_bound_expected_empiricalMoment`, `tendsto_prob_sSup_betaLaguerreMomentMartingale` |
| `MomentODE.lean` | Section 3.1 (Equations (4) and (10)), Section 3.3 (Equation (12), Lemma 3.5, 5-moment example), Appendix B (Lemmas B.1–B.2) | `odeFirstOrderSol`, `odeFirstOrderSol_mono_of_le`, `errata_lem_ODE1_const_psi_false`, `odeConstForcingSol`, `sSup_odeFirstOrderSol_const_eq`, `stationaryMoment`, `limitMoment`, `hasDerivAt_limitMoment_succ`, `limitMoment_eq_sum_exp`, `tendsto_limitMoment_atTop`, `momentBoundSeq`, `limitMoment_le_momentBoundSeq`, `SatisfiesMomentBoundCarleman`, `satisfiesCarlemanSeries_sqrt_limitMoment`, `limitMoment_one_one_const_one_1`, `limitMoment_one_one_const_one_2`, `limitMoment_one_one_const_one_3`, `limitMoment_one_one_const_one_4`, `limitMoment_one_one_const_one_5`, `errata_example_m4_constant_term_ne_96` |
| `JacobiEquilibrium.lean` | Subsection 3.4 (Jacobi matrix $J_{\alpha, c}$, Equation (17)) | `laguerreBidiag`, `laguerreJacobi`, `laguerreJacobi_eq_tridiag`, `jacobiMoment`, `selfConvolutiveMoment`, `jacobiMoment_eq_selfConvolutiveMoment`, `jacobiMoment_hankel_nonneg`, `jacobiMoment_shifted_hankel_nonneg`, `laguerreEquilibriumMeasure`, `integral_pow_laguerreEquilibriumMeasure`, `isMomentDeterminateOn_Ici_laguerreEquilibriumMeasure` |
| `TricomiStieltjes.lean` | Subsection 3.4 (Tricomi Stieltjes transform of $\nu_{\alpha, c}$ on $\mathrm{Re}\,z < 0$) | `tricomiStieltjes`, `tricomiStieltjes_riccati_ode`, `tendsto_mul_tricomiStieltjes_neg_ofReal_atTop`, `eq_of_riccati_ode_of_tendsto_zero`, `resolventTransform_laguerreEquilibriumMeasure_neg_ofReal`, `kummerU_mul_resolventTransform_laguerreEquilibriumMeasure`, `resolventTransform_laguerreEquilibriumMeasure_eq_tricomiStieltjes` |
| `ProcessConvergence.lean` | Sections 3.1, 3.3, 3.4 (**H1**, **H2**, Theorem 3.2, Theorem 3.6, Diagram (6) arrows `(i)` and `(ii)`) | `SatisfiesMomentH1`, `SatisfiesMomentH1Process`, `bddAbove_integral_log_one_add_of_H1`, `exists_tendsto_initial_empiricalMeasure_of_H1_H2`, `tendsto_prob_empiricalMomentPath`, `tendsto_prob_empiricalMomentPath_of_H1`, `existsUnique_limitMeasure_of_H1_H2`, `tendsto_prob_empiricalMeasureLPPath`, `tendsto_prob_empiricalMeasureLPPath_of_H1`, `tendsto_atTop_laguerreEquilibriumMeasure_of_moments`, `tendsto_prob_empiricalMeasureLPPath_and_atTop_equilibrium` |
| `LimitingEquationBasis.lean` | Section 1 (Theorem 1.1) & Section 3.2 (exponential test basis, Lévy–Prokhorov separation, and limiting residual continuity) | `expBasis`, `isBoundedC2LinearWeighted_expBasis`, `eq_of_forall_integral_expBasis_eq`, `exists_finset_expBasis_bound_levyProkhorov`, `dividedDiff_eq_integral_deriv`, `limitingEqOperator`, `limitingEqResidual`, `lpPathToCurve`, `satisfiesBetaLaguerreLimitingEq_iff_residual`, `continuous_limitingEqResidual_path` |
| `LimitingEquationCutoff.lean` | Section 3.2 (Equation (5) linearity and spatial/derivative cutoff bounds for bounded $C^2$ tests) | `dividedDiff_zero`, `dividedDiff_const_mul`, `dividedDiff_add`, `dividedDiff_sub`, `isBoundedC2LinearWeighted_zero`, `isBoundedC2LinearWeighted_const_mul`, `isBoundedC2LinearWeighted_add`, `isBoundedC2LinearWeighted_sub`, `isBoundedC2LinearWeighted_finsetSum`, `limitingEqOperator_components_integrable`, `limitingEqOperator_zero`, `limitingEqOperator_const_mul`, `limitingEqOperator_add`, `limitingEqResidual_zero`, `limitingEqResidual_const_mul`, `limitingEqResidual_add`, `limitingEqResidual_sub`, `limitingEqResidual_finsetSum`, `abs_limitingEqResidual_le_of_nonneg_bounds`, `abs_limitingEqResidual_le_of_cutoff` |
| `LimitingEquationReduction.lean` | Sections 1 & 3.2 (Weierstrass–Hermite countable reduction of Equation (5) to `expBasis`) | `satisfiesBetaLaguerreLimitingEq_of_expBasis` |
| `LimitingEquationWitness.lean` | Section 3.2 (Remark 3.1 Stieltjes PDE) & Section 3.4 (stationary equilibrium witness $\nu_{\alpha, c}$) | `limitingEqOperator_laguerreEquilibriumMeasure_expBasis`, `satisfiesBetaLaguerreLimitingEq_const_laguerreEquilibriumMeasure`, `resolventTransform_stationary_pde_laguerreEquilibriumMeasure`, `not_satisfiesBetaLaguerreLimitingEq_const_diracProba_zero`, `satisfiesBetaLaguerreLimitingEq_const_diracProba_zero_iff` |
| `EmpiricalTestMartingale.lean` | Sections 1 & 3.1–3.2 (Equations (4) and (11), empirical test-function martingale & sublevel compactness) | `empiricalTestIntegrand`, `empiricalTestMartingale`, `integral_sq_sSup_empiricalTestMartingale_le`, `smoothLogOneAdd`, `logTightSublevel`, `isCompact_logTightSublevel`, `tendsto_prob_sSup_limitingEqResidual_empiricalMeasureLPPath`, `exists_prob_bound_sSup_log_empiricalMeasure`, `tendsto_prob_empiricalMeasureLPPath_and_limitingEq_of_H1` |
| `TightnessLimitingEq.lean` | Section 1 (Theorem 1.1) & Section 3.1 (tightness and subsequential-limit characterization) | `pathLPHomeomorph`, `pathToCurve`, `empiricalMeasurePath`, `empiricalMeasurePathLaw`, `empiricalMeasureNNPath`, `empiricalMeasureNNPathLaw`, `isClosed_setOf_satisfiesBetaLaguerreLimitingEq`, `isTightMeasureSet_and_subseq_limitingEq_of_log_bdd`, `isTight_and_subseq_limitingEq_of_tendsto_init`, `isTight_and_subseq_limitingEq_nnreal_of_tendsto_init`, `isTight_and_subseq_limitingEq_of_H1_H2` |

## Verification

- **Axioms**: Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms or `megatheorem`s).
- **Formalization notes**: See `## Formalization Notes`.
