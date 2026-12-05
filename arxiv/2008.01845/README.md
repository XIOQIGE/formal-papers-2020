# M-current Induced Bogdanov–Takens Bifurcation and Switching of Neuron Excitability Class

## Formalization Notes

The following three statement discrepancies were identified while formalizing the compiled source `AC_II__R1.tex` of Isam Al-Darabsah and Sue Ann Campbell, *M-current Induced Bogdanov-Takens Bifurcation and Switching of Neuron Excitability Class* (`arXiv:2008.01845v1`). Each item below is accompanied by a compiling counterexample built from a positive-conductance, smooth, strictly monotonic logistic neuron model satisfying all standing assumptions of Section 2, together with the sharp amended theorem.

---

### 1. Theorem 3.1 (Section 3, lines 365–377 and proof lines 419–484)

- **Source statement (`arXiv:2008.01845v1`, Theorem 3.1)**: Assuming an equilibrium $E^* = (V^*, w_\infty(V^*), a_\infty(V^*))$ satisfies Eq. (6) ($I_\infty'(V^*) = 0$) and Eq. (7)
  $$1 + \frac{r^2}{C_M^2} \frac{\partial f_1}{\partial w} \frac{\partial f_2}{\partial V} + \frac{1}{C_M^2} (\partial_a^{f_1})^T \tau^2 (\partial_V^{f_3}) = 0,$$
  the theorem concludes that $E^*$ is an ordinary Bogdanov–Takens point of codimension 2 (defined on line 361 as an equilibrium whose zero eigenvalue has algebraic multiplicity 2 and geometric multiplicity 1).
- **Note**: Equations (6) and (7) are necessary and sufficient for $\Delta(0) = \Delta'(0) = 0$ and $\dim \ker A = 1$, which implies that $\lambda = 0$ has geometric multiplicity 1 and algebraic multiplicity **at least 2**, and that a length-2 Jordan chain $(q_0, q_1, p_0, p_1)$ exists. However, for $N \ge 4$ (at least two ionic gating variables alongside $w$), these two equations do not rule out $\Delta''(0) = 0$, in which case $\lambda = 0$ has algebraic multiplicity $\ge 3$ and no biorthogonal length-2 Jordan quadruple exists (because $p_1^T q_1 = 0$ identically).
  Exact algebraic multiplicity 2 holds if and only if the additional non-degeneracy condition $\Delta_2''(0) \ne 0$, i.e.
  $$\frac{r^3}{C_M^3} \frac{\partial f_1}{\partial w} \frac{\partial f_2}{\partial V} + \frac{1}{C_M^3} (\partial_a^{f_1})^T \tau^3 (\partial_V^{f_3}) \ne 0,$$
  is also satisfied. (When $N = 3$, i.e. a single ionic gating variable beside $w$, this non-degeneracy holds automatically whenever $C_M, r, \tau > 0$ and $\partial f_1 / \partial V < 0$, proved in `ConductanceModel.btNonDegeneracy_of_unique`.)
- **Compiling counterexample**: `Papers.arxiv_2008_01845.tripleZeroModel` (`Models.lean`) and `Papers.arxiv_2008_01845.tripleZeroModel_counterexample_BTpoint` (`BiophysicalExamples.lean`). This four-dimensional model ($N = 4$, `ι = Fin 2`) has all conductances strictly positive ($g_L = 5/8$, $g_M = 1/4$, $g_0 = 1/4$, $g_1 = 1/4$), positive constant time constants ($r = 1/2$, $\tau_0 = 1/3$, $\tau_1 = 1$), and $C^\infty$ strictly increasing logistic activations in $(0, 1)$. At $V^* = 0$, both Eq. (6) and Eq. (7) hold, yet the Jacobian characteristic polynomial is $\lambda^3(\lambda + 7)$, so $\lambda = 0$ has algebraic multiplicity $3 \ne 2$ (`tripleZeroModel_rootMultiplicity_eq_three`) and no biorthogonal length-2 Jordan quadruple exists (`tripleZeroModel_not_isBiorthogonal`).
- **Formalized statement**: `Papers.arxiv_2008_01845.ConductanceModel.theorem_BTpoint` (`BogdanovTakens.lean`), which proves that $E^*$ is an ordinary BT point (exact algebraic multiplicity 2 and geometric multiplicity 1) if and only if $I_\infty(V^*) = 0$, `btConA1`, `btConA2`, and `btNonDegeneracy` all hold.

---

### 2. Remark 3.1 (Section 3, lines 487–494)

- **Source statement (`arXiv:2008.01845v1`, Remark 3.1)**: The remark states that adding the biorthogonality condition $p_i^T q_j = \delta_{ij}$ ($i, j \in \{0, 1\}$) guarantees the uniqueness of the generalized eigenvectors $q_0, q_1, p_0, p_1$ of $A$.
- **Note**: First, existence of a biorthogonal quadruple requires the non-degeneracy condition $\Delta_2''(0) \ne 0$ from Item 1 (`exists_biorthogonal_jordanQuadruple_arrowMatrix_iff`). Second, even at an ordinary BT point where $\Delta_2''(0) \ne 0$, the equations $A q_0 = 0$, $A q_1 = q_0$, $A^T p_1 = 0$, $A^T p_0 = p_1$, and $p_i^T q_j = \delta_{ij}$ do not determine $(q_0, q_1, p_0, p_1)$ uniquely: for any nonzero scalar $c \in \mathbb{R}^\times$ and any $s \in \mathbb{R}$, the two-parameter transformation
  $$(q_0, q_1, p_0, p_1) \longmapsto \bigl(c q_0,\; c(q_1 + s q_0),\; c^{-1}(p_0 - s p_1),\; c^{-1} p_1\bigr)$$
  preserves all Jordan-chain equations and all four biorthogonality equations (`isJordanQuadruple_isBiorthogonal_symmetry`).
- **Compiling counterexample**: `Papers.arxiv_2008_01845.ordinaryBTModel_counterexample_remark31` and `ordinaryBTModel_counterexample_remark31_shift` (`BiophysicalExamples.lean`), exhibiting distinct biorthogonal length-2 Jordan quadruples for the ordinary BT point of the positive-conductance three-dimensional logistic model `ordinaryBTModel` (characteristic polynomial $\lambda^2(\lambda + 5/2)$).
- **Formalized statement**: `Papers.arxiv_2008_01845.unique_biorthogonal_jordanQuadruple_of_fixed_coords` (`BogdanovTakens.lean`) and the second clause of `ConductanceModel.theorem_BTpoint`, proving that specifying two additional normalization coordinates (such as $q_{01} \ne 0$ and $q_{11} \in \mathbb{R}$) together with biorthogonality $p_i^T q_j = \delta_{ij}$ determines $(q_0, q_1, p_0, p_1)$ uniquely.

---

### 3. Theorem 3.2 (Section 3.1, lines 545–588)

- **Source statement (`arXiv:2008.01845v1`, Theorem 3.2)**: Assuming $V^*$ is an ordinary BT point and Eq. (20) holds ($I_\infty''(V^*) = 0$), the theorem concludes that $\alpha_2 = 0$ **and $\beta_2 \ne 0$**. In the proof (lines 585–587), the authors note that $A h_{20} = -G(q_0, q_0)$ is consistent by Fredholm solvability and has infinitely many solutions, and conclude that $h_{20}$ can be chosen so that $\beta_2 = p_1^T G(q_0, q_1) - p_1^T h_{20} \ne 0$.
- **Note**: While $\alpha_2 = \frac{1}{2} p_{11} q_{01}^2 I_\infty''(V^*)$ indeed gives the exact equivalence $\alpha_2 = 0 \iff I_\infty''(V^*) = 0$ (`ConductanceModel.alpha2_eq_zero_iff`), the scalar $p_1^T h_{20}$ is **invariant** across all solutions $h_{20}$ of Eq. (19): because $A^T p_0 = p_1$,
  $$p_1^T h_{20} = p_0^T A h_{20} = 2 \alpha_2 (p_0^T q_1) - p_0^T G(q_0, q_0)$$
  (`ConductanceModel.dotProduct_p1_h20_eq`). Equivalently, any two solutions of $A h_{20} = -G(q_0, q_0)$ differ by a multiple of $q_0 \in \ker A$, and $p_1^T q_0 = 0$. Consequently, $\beta_2 = p_1^T G(q_0, q_1) + p_0^T G(q_0, q_0)$ is independent of $h_{20}$ (`ConductanceModel.beta2_eq_kuznetsov`, `beta2_invariant_under_h20`), and its vanishing or non-vanishing is independent of the choice of biorthogonal Jordan quadruple as well (`beta2_covariant_of_biorthogonal_jordanQuadruple`). Therefore, $I_\infty''(V^*) = 0$ does not imply $\beta_2 \ne 0$; rather, $\beta_2 \ne 0$ is an independent non-degeneracy condition (when both $\alpha_2 = 0$ and $\beta_2 = 0$, a higher-codimension degeneracy occurs).
- **Compiling counterexample**: `Papers.arxiv_2008_01845.degenerateBTCModel` (`Models.lean`) and `Papers.arxiv_2008_01845.degenerateBTCModel_counterexample_BTCpoint` (`CuspExamples.lean`). This three-dimensional model ($N = 3$, `ι = Fin 1`) has strictly positive conductances ($g_L = 98/195$, $g_M = 3/5$, $g_0 = 15/26$), positive constant time constants ($r = 2$, $\tau_0 = 1$), and $C^\infty$ strictly increasing logistic activations in $(0, 1)$. At $V^* = 0$, it is an ordinary BT point (characteristic polynomial $\lambda^2(\lambda + 5/2)$, `degenerateBTCModel_isOrdinaryBTPoint`), satisfies $I_\infty''(0) = 0$ (`degenerateBTCModel_deriv2_I_inf`), admits biorthogonal Jordan quadruples and solutions $h_{20}$ (`degenerateBTCModel_exists_biorthogonal_and_h20`), and yet satisfies $\alpha_2 = 0$ **and** $\beta_2 = 0$ for every biorthogonal Jordan quadruple and every solution $h_{20}$ of $A h_{20} = 2 \alpha_2 q_1 - G(q_0, q_0)$.
- **Formalized statement**: `Papers.arxiv_2008_01845.ConductanceModel.theorem_BTCpoint` (`BogdanovTakensCusp.lean`), proving that at an ordinary BT point, for every biorthogonal Jordan quadruple and every solution $h_{20}$ of Eq. (19), $\alpha_2 = 0 \iff I_\infty''(V^*) = 0$, and $(\alpha_2 = 0 \land \beta_2 \ne 0) \iff (I_\infty''(V^*) = 0 \land p_1^T G(q_0, q_1) + p_0^T G(q_0, q_0) \ne 0)$. (The positive witness `case1BTCModel_case1_BTC` in `CuspExamples.lean` verifies joint satisfiability of the amended hypotheses.)

---

### Minor Typographical Notes in Intermediate Derivations

For completeness, several minor typographical slips in intermediate display lines of `AC_II__R1.tex` do not affect the truth of the corresponding theorem statements and were silently corrected in the formal proofs:
- Line 343 writes $g_M m_\infty(V^*)$ where $g_M w_\infty(V^*) V_K$ is meant (the limit $\lim_{V^* \to \pm\infty} U(V^*) = \pm\infty$ holds as claimed).
- Lines 407 and 423 write $C_M r$ and $C_M \partial_a^{f_1^T} \tau$ where $r / C_M$ and $(1 / C_M) \partial_a^{f_1^T} \tau$ are meant (already written correctly on line 414).
- Line 452 writes $A q_0 = q_1$ and $A^T p_1 = p_0$ where $A q_1 = q_0$ and $A^T p_0 = p_1$ are meant (already written correctly on line 430), and line 458 writes $I_{N-3}$ for the $(N - 2) \times (N - 2)$ identity matrix.
- In the proof of Theorem 3.2, line 562 writes $\partial_{aa}^{f_1}$ as diagonal (whereas cross-partials such as $\partial^2 f_1 / \partial m \partial h$ are nonzero in general, e.g., in Example 3), line 559 contains an extra factor of $C_M^2 / r$ and line 572 contains an extra factor of $C_M$, and line 565 omits the factor $1/2$ in $\alpha_2$; the chain-rule proof in `BogdanovTakensCusp.lean` establishes the exact identity $\alpha_2 = \frac{1}{2} p_{11} q_{01}^2 I_\infty''(V^*)$ for arbitrary $C^2$ ionic currents $I_{\mathrm{ion}}(V, a)$ with full Hessian $D^2 f_1$.
- Line 747 refers to the intersection of Eqs. (7) and (20) for the Cusp point, whereas Section 4 (Eq. (25)) correctly uses Eqs. (6) and (20).

## Source & Attribution

- **Title**: *M-current Induced Bogdanov-Takens Bifurcation and Switching of Neuron Excitability Class*
- **Author(s)**: Isam Al-Darabsah, Sue Ann Campbell
- **Copyright**: Copyright © 2020 Isam Al-Darabsah, Sue Ann Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.01845 (`arXiv:2008.01845v1`); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the analytical dynamical-systems results in `arXiv:2008.01845v1` (`AC_II__R1.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized analytical scope**: All mathematical definitions, derivations, theorems, and remarks in Sections 2, 3, 3.1, and 4 — namely the general conductance-based neuron ODE with M-current and its capacitance time-rescaling, steady-state $I\text{--}V$ curve and existence of equilibria, Jacobian and Schur-complement characteristic polynomial analysis, necessary and sufficient conditions for an ordinary Bogdanov–Takens (BT) point (Theorem 3.1, with sharp non-degeneracy repair), generalized eigenvector Jordan chains and biorthogonality analysis (Remark 3.1), normal form quadratic coefficients $\alpha_2, \beta_2$ and Fredholm solvability/invariance of $h_{20}$ (Theorem 3.2, with sharp non-degeneracy repair), explicit algebraic parameterizations for BT, Cusp (CP), and Bogdanov–Takens–Cusp (BTC) bifurcations in $(I_{\mathrm{app}}, g_M, g_L)$ as well as Remark 4.1 ($g_L = 0$ and varying $C_M$), and the general downward monotonicity of the first-condition curve in $g_L$ discussed in Sections 5 and 7.
- **Concrete models & intended-domain verification**: Exact Appendix definitions of the Wang–Buzsáki (Example 1), Stiefel (Example 2), and Reduced Traub–Miles (Example 3) models; formal proof of regularity, equilibrium existence, and strict downward $g_L$-monotonicity for the Stiefel model; closed-form positive-conductance logistic neuron models witnessing non-degenerate ordinary BT ($\alpha_2 \ne 0, \beta_2 \ne 0$) and genuine Case-1 BTC ($\alpha_2 = 0, \beta_2 \ne 0$); and compiling positive-conductance counterexamples for the three statement discrepancies documented in `## Formalization Notes`.
- **Numerical / computational material outside scope**: The `MATCONT` numerical continuation curves, approximate floating-point bifurcation coordinates, frequency–current ($F/I$) curves, and numerical simulations of two synaptically coupled neurons in Sections 5 and 6 (Figures 1–14) are computational studies and are not formally verified here.

## Section-to-Module Mapping

| Source Section (`arXiv:2008.01845v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (Eqs. (1)–(4)) | `Defs.lean` | `IonicChannel`, `ionicCurrentOfChannels`, `ConductanceModel`, `vectorField`, `unscaledVectorField`, `hasDerivAt_time_rescale`, `I_inf`, `U_func`, `vectorField_eq_zero_iff` |
| Sec. 2.1 (Equilibria, $\lim_{V \to \pm\infty} U(V) = \pm\infty$, existence) | `Equilibria.lean` | `U_func_channel_decomp`, `tendsto_U_func_atTop`, `tendsto_U_func_atBot`, `exists_I_inf_eq_zero`, `exists_equilibrium`, `exists_equilibrium_positive_conductances` |
| Sec. 3 (Theorem 3.1, Eqs. (6)–(8), Eqs. (13)–(16), Remark 3.1) | `BogdanovTakens.lean` | `arrowMatrix`, `det_arrowMatrix_sub_smul`, `charpoly_arrowMatrix`, `rootMultiplicity_zero_eq_two_iff`, `jacobianMatrix_equilibriumState`, `deriv_I_inf_eq_btConA1_alther`, `theorem_BTpoint`, `isJordanQuadruple_isBiorthogonal_symmetry`, `unique_biorthogonal_jordanQuadruple_of_fixed_coords`, `btNonDegeneracy_of_unique` |
| Sec. 3.1 (Eqs. (18)–(20), Theorem 3.2) | `BogdanovTakensCusp.lean` | `dotProduct_hessianMatrix_mulVec`, `quadraticMap_eq_iteratedFDeriv`, `second_deriv_vectorField_comp_equilibriumState`, `alpha2_eq`, `alpha2_eq_zero_iff`, `exists_h20_solution`, `dotProduct_p1_h20_eq`, `beta2_eq_kuznetsov`, `beta2_invariant_under_h20`, `beta2_covariant_of_biorthogonal_jordanQuadruple`, `theorem_BTCpoint` |
| Sec. 4 (Eqs. (21)–(25), Remark 4.1) & Sec. 5/7 $g_L$-monotonicity | `Equilibria.lean`, `BogdanovTakensCusp.lean` | `deriv_I_inf_eq_param1`, `btConA2_iff_param2`, `deriv2_I_inf_eq_param3`, `exists_bt_params`, `exists_cusp_params`, `exists_btc_params`, `exists_bt_params_zero_gL`, `exists_cusp_params_zero_gL`, `exists_btc_params_vary_CM`, `gMCurve_strictAnti_in_gL`, `exists_ordinary_bt_of_compatibility`, `exists_btc_alpha2_zero_of_compatibility` |
| Sec. 5, Appendix, intended-domain witnesses & formalization notes counterexamples | `Models.lean`, `BiophysicalExamples.lean`, `CuspExamples.lean` | `logisticSigmoid`, `wangBuzsakiModel`, `stiefelModel`, `rtmModel`, `stiefelModel_exists_equilibrium`, `stiefelModel_gMCurve_strictAnti_in_gL`, `ordinaryBTModel_nondegenerate_BT`, `case1BTCModel_case1_BTC`, `tripleZeroModel_counterexample_BTpoint`, `ordinaryBTModel_counterexample_remark31`, `degenerateBTCModel_counterexample_BTCpoint` |

## Verification

All modules build cleanly with zero `sorry`s and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
