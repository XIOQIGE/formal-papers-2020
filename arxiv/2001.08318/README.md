# Consistent Discretization of a Class of Predefined-Time Stable Systems (`arXiv:2001.08318v1`)

## Formalization Notes

### 1. Missing strict positivity $\kappa'(r) > 0$ on $\mathbb{R}_{\ge 0}$ in Remark 3, Eq. (1), and Remark 5

- **Source location (`arXiv:2001.08318v1`)**:
  - Section 2.1, Remark 3 (`main.tex`, lines 92–93): *"Let $\kappa \in \mathcal{K}^1$ be continuously differentiable on its domain. In this case, there exists a continuous function $\Phi:\mathbb{R}_{\geq 0}\to\mathbb{R}_+$ such that $\kappa(r)=\int_{0}^{r}\Phi(z)\text{d}z$."* (where $\mathbb{R}_+ = (0, \infty)$ in the paper's notation).
  - Section 2.2, Eq. (1) and Remark 5 (`main.tex`, lines 108–111 and 153):
    $$\dot{x} = - \frac{1}{\rho_1 (1-\rho_2)} \frac{\kappa(|x|)^{\rho_2}}{\kappa'(|x|)}\operatorname{sgn}(x), \quad x(0) = x^0,$$
    assuming only that *"$\kappa \in \mathcal{K}^1$ is continuously differentiable"*, and asserting in Remark 5 that *"the right-hand side of (1) is continuous and non-Lipschitz if $0 < \rho_2 < 1$, and discontinuous if $\rho_2 = 0$"*.
- **Note**: Continuous differentiability and strict monotonicity of $\kappa \in \mathcal{K}^1$ on $[0, \infty)$ imply $\kappa'(r) \ge 0$, not $\kappa'(r) > 0$. Whenever $\kappa'(r_0) = 0$ at some $r_0 \ge 0$, no continuous strictly positive density $\Phi : [0, \infty) \to (0, \infty)$ satisfies $\kappa(r) = \int_0^r \Phi(z)\,dz$, and the factor $1/\kappa'(|x|)$ in Eq. (1) divides by zero at $|x| = r_0$ even when $0 < \rho_2 < 1$.
- **Lean counterexamples (`Papers/arxiv_2001_08318/ContinuousSystem.lean`)**:
  1. Using the regularized incomplete beta example $\kappa(r) = I(2, 1, \frac{r}{r+1}) = \left(\frac{r}{r+1}\right)^2 \in \mathcal{K}^1$ from Example 4(v) (`ODE.betaClassKOne 2 1`, which is smooth on $[0, \infty)$ with $\kappa'(r) = 2r/(r+1)^3$ vanishing at $r = 0$):
     - `Papers.arxiv_2001_08318.not_exists_pos_density_betaClassKOne_two_one` proves that no continuous function $\Phi : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with $\Phi(z) > 0$ for all $z \ge 0$ satisfies $\kappa(r) = \int_0^r \Phi(z)\,dz$ on $[0, \infty)$.
     - `Papers.arxiv_2001_08318.ptsysVectorField_betaClassKOne_two_one_of_ne_zero` and `Papers.arxiv_2001_08318.not_exists_tendsto_nhdsNE_zero_ptsysVectorField_beta_two_one` prove that for $\rho_1 = 1$ and $\rho_2 = 1/2 \in (0, 1)$, away from $0$ the right-hand side equals $-(|x| + 1)^2\operatorname{sgn}(x)$, which tends to $-1$ as $x \to 0^+$ and $+1$ as $x \to 0^-$ (`tendsto_ptsysVectorField_beta_two_one_nhdsGT`, `tendsto_ptsysVectorField_beta_two_one_nhdsLT`) and therefore admits no continuous extension at $x = 0$, contradicting Remark 5.
  2. Using $\kappa(r) = \frac{r^3 + 3r}{(r + 1)^3} \in \mathcal{K}^1$ (`ODE.classKOneDeg`, which is smooth on $[0, \infty)$ with $\kappa'(r) = 3(r - 1)^2 / (r + 1)^4 \le \kappa'(0) = 3$ vanishing at $r = 1$):
     - `Papers.arxiv_2001_08318.tendsto_abs_ptsysVectorField_classKOneDeg_nhdsNE_one` and `Papers.arxiv_2001_08318.not_exists_tendsto_nhdsNE_one_ptsysVectorField_classKOneDeg` prove that for every $\rho_1 > 0$ and $\rho_2 < 1$ (including all $0 < \rho_2 < 1$), the magnitude of the right-hand side of Eq. (1) diverges to $+\infty$ as $x \to 1$ ($x \ne 1$) and admits no finite limit at $x = 1$.
- **Amended statements**:
  - `ODE.IsClassKOne.exists_pos_density_iff` (`PaperLib/Analysis/ODE/ClassKOne.lean`) characterizes the existence of a continuous strictly positive density $\Phi$ on $[0, \infty)$ by the condition $\forall r \ge 0,\ 0 < \kappa'(r)$.
  - `Papers.arxiv_2001_08318.continuous_ptsysVectorField_of_pos_exp`, `Papers.arxiv_2001_08318.isAutFilippovSol_ptsysClosedSol`, `Papers.arxiv_2001_08318.eq_ptsysClosedSol_of_isAutFilippovSol`, and `Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField` (`Papers/arxiv_2001_08318/ContinuousSystem.lean`) establish the continuity, solution uniqueness, and predefined-time stability results under the sharp hypothesis $\forall r \ge 0,\ 0 < \kappa'(r)$ (which is also explicitly used in Section 4.1 via $(\kappa'(|x|))^{-1}$ in Eq. (10)).

## Source & Attribution

- **Title**: *Consistent Discretization of a Class of Predefined-Time Stable Systems*
- **Author(s)**: Esteban Jiménez-Rodríguez, Rodrigo Aldana-López, Juan D. Sánchez-Torres, David Gómez-Gutiérrez, Alexander G. Loukianov
- **Copyright**: Copyright © 2020 Esteban Jiménez-Rodríguez, Rodrigo Aldana-López, Juan D. Sánchez-Torres, David Gómez-Gutiérrez, Alexander G. Loukianov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.08318 (`arXiv:2001.08318v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and analytical examples of `arXiv:2001.08318v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Class $\mathcal{K}^1$ comparison functions and continuous-time predefined-time stability (Section 2 & Appendix A)**:
   - Formalization of class $\mathcal{K}^1$ functions (`ODE.IsClassKOne`), their bijectivity onto $[0, 1)$ (`ODE.IsClassKOne.orderIso`, `ODE.IsClassKOne.homeomorph`), signed powers (`ODE.signedClassKOnePow`), signum resolvents (`ODE.signumResolvent`), and all five canonical examples from Example 4 (`ODE.arctanClassKOne`, `ODE.ratClassKOne`, `ODE.expClassKOne`, `ODE.gammaClassKOne`, `ODE.betaClassKOne`).
   - Filippov differential-inclusion model (`ptsysSetField`), closed-form trajectories (`ptsysClosedSol`), uniqueness and forward well-posedness (`isAutFilippovSol_ptsysClosedSol`, `eq_ptsysClosedSol_of_isAutFilippovSol`, `isForwardWellPosedFilippov_ptsysSetField`), exact settling-time evaluation $T(x^0) = \rho_1 \kappa(|x^0|)^{1-\rho_2} < \rho_1$ (`sysSettlingTime_ptsysSetField`, `sysSettlingTime_ptsysSetField_lt`, `sSup_range_sysSettlingTime_ptsysSetField`), Lyapunov/finite-time/fixed-time/predefined-time stability (`isLyapunovStableOrigin_ptsysSetField`, `isFiniteTimeStableOrigin_ptsysSetField`, `isFixedTimeStableOrigin_ptsysSetField`, `isPredefinedTimeStableOn_ptsysSetField`), continuity and non-Lipschitzness (`continuous_ptsysVectorField_of_pos_exp`, `not_lipschitzOnWith_nhds_zero_ptsysVectorField`), and the singularity counterexamples (`## Formalization Notes`).
2. **Exact discretization and implicit-Euler equivalence (Section 3)**:
   - Direct discrete-time update (`exactDiscreteStep`, `exactDiscreteSeq`), exact state-matching at sampling instants $x_k = x(kh)$ (`exactDiscreteSeq_eq_ptsysClosedSol`, `exactDiscreteSeq_eq_filippovSol`, Theorem 6), and the uniform ceiling bound $x_k = 0$ for all $k \ge \lceil \rho_1 / h \rceil$ (`exactDiscreteSeq_eq_zero_of_ceil_le`, Corollary 7).
   - Nonlinear state transformation $w = y_{\rho_2}(x) = \kappa(|x|)^{1-\rho_2}\operatorname{sgn}(x)$ (`transformedSetField`, `isAutFilippovSol_signedClassKOnePow_ptsysClosedSol`), equivalence with implicit-Euler soft thresholding (`isImplicitEulerTransformedStep_iff_eq_softThreshold`, `isImplicitEulerTransformedStep_signedClassKOnePow_iff`), explicit-Euler chattering near the origin (Remark 9, `explicitEulerTransformedSeq_chattering`), and the arctangent benchmark comparison for $h = 0.02$ and $h = 0.0651318636497$ (Example 8).
3. **Consistent discretization for perturbed systems (Section 4 & Appendix B)**:
   - Discrete-time comparison principle (Appendix B, Lemma 13, `discrete_comparison_le_of_monotone`).
   - Continuous-time predefined-time stabilization under bounded matched perturbations $|\Delta(t, x)| \le \delta \le \rho_3$ (`kappa_abs_le_of_perturbedClosedLoopSol`, `perturbedClosedLoopSol_eq_zero_of_settling_le`, `perturbedClosedLoopSol_eq_zero_of_ge`).
   - Implicit-Euler consistent discretization (`perturbedDiscreteStep`, `perturbedDiscreteSeq`, `perturbedDiscreteStep_iff_isImplicitEulerPerturbedStep`), trajectory dominance $|x_k| \le u_k$ and uniform ceiling bound $x_k = 0$ for all $k \ge \lceil \rho_1 / h \rceil$ (Proposition 10, `abs_perturbedDiscreteSeq_le_exactDiscreteSeq`, `perturbedDiscreteSeq_eq_zero_of_ceil_le`), and the sinusoidally perturbed arctangent benchmark $\Delta(t, x) = \sin(10\pi t)$ (Example 11, `exampleThreePerturbedSeq_eq_zero`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2001_08318.*`) |
| --- | --- | --- |
| Section 2.1 (Def. 1, Rems. 2–3, Ex. 4) | `PaperLib/Analysis/ODE/ClassKOne.lean` | `ODE.IsClassKOne`, `ODE.IsClassKOne.orderIso`, `ODE.IsClassKOne.homeomorph`, `ODE.IsClassKOne.exists_pos_density_iff`, `ODE.arctanClassKOne`, `ODE.ratClassKOne`, `ODE.expClassKOne`, `ODE.gammaClassKOne`, `ODE.betaClassKOne` |
| Appendix A (Eq. (A.1), Def. 12 & stability defs) | `PaperLib/Analysis/ODE/FilippovStability.lean` | `ODE.IsLyapunovStableOrigin`, `ODE.IsFiniteTimeStableOrigin`, `ODE.IsFixedTimeStableOrigin`, `ODE.IsPredefinedTimeStableOn` |
| Section 2.2 (Eqs. (1)–(2), Rem. 5) & Formalization notes | `Papers/arxiv_2001_08318/ContinuousSystem.lean` | `ptsysVectorField`, `ptsysSetField`, `ptsysClosedSol`, `isAutFilippovSol_ptsysClosedSol`, `eq_ptsysClosedSol_of_isAutFilippovSol`, `sysSettlingTime_ptsysSetField`, `isPredefinedTimeStableOn_ptsysSetField`, `continuous_ptsysVectorField_of_pos_exp`, `not_lipschitzOnWith_nhds_zero_ptsysVectorField`, `not_exists_tendsto_nhdsNE_zero_ptsysVectorField_beta_two_one`, `tendsto_abs_ptsysVectorField_classKOneDeg_nhdsNE_one` |
| Section 3.1 (Eqs. (3)–(7), Thm. 6, Cor. 7, Ex. 8) | `Papers/arxiv_2001_08318/ExactDiscretization.lean` | `exactDiscreteStep`, `exactDiscreteSeq`, `exactDiscreteSeq_eq_ptsysClosedSol`, `exactDiscreteSeq_eq_filippovSol`, `exactDiscreteSeq_eq_zero_of_ceil_le`, `exampleTwoExactSeq_eq_zero_of_small_step`, `exampleTwoExactSeq_eq_zero_of_large_step`, `exampleTwoExplicitEuler_overshoot` |
| Section 3.2 (Eq. (8), Rem. 9) | `Papers/arxiv_2001_08318/ExactDiscretization.lean` | `transformedSetField`, `isAutFilippovSol_signedClassKOnePow_ptsysClosedSol`, `isImplicitEulerTransformedStep_iff_eq_softThreshold`, `isImplicitEulerTransformedStep_signedClassKOnePow_iff`, `explicitEulerTransformedSeq_chattering` |
| Appendix B (Lem. 13) | `Papers/arxiv_2001_08318/PerturbedControl.lean` | `discrete_comparison_le_of_monotone` |
| Section 4.1 (Eqs. (9)–(10)) | `Papers/arxiv_2001_08318/PerturbedControl.lean` | `perturbedControlInput`, `perturbedClosedLoopSetField`, `kappa_abs_le_of_perturbedClosedLoopSol`, `perturbedClosedLoopSol_eq_zero_of_settling_le`, `perturbedClosedLoopSol_eq_zero_of_ge` |
| Section 4.2 (Eqs. (11)–(13), Prop. 10, Ex. 11) | `Papers/arxiv_2001_08318/PerturbedControl.lean` | `perturbedDiscreteStep`, `perturbedDiscreteSeq`, `perturbedDiscreteStep_iff_isImplicitEulerPerturbedStep`, `abs_perturbedDiscreteSeq_le_exactDiscreteSeq`, `perturbedDiscreteSeq_eq_zero_of_ceil_le`, `exampleThreePerturbedSeq_eq_zero` |
