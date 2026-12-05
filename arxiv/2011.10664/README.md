# An Accurate Numerical Method and Algorithm for Constructing Solutions of Chaotic Systems (`arXiv:2011.10664v1`)

## Formalization Notes

Source file: `Pchelintsev_article_2020.tex` (Alexander N. Pchelintsev, *An Accurate Numerical Method and Algorithm for Constructing Solutions of Chaotic Systems*, `arXiv:2011.10664v1`, 2020-11-21; *Journal of Applied Nonlinear Dynamics* 9(2) (2020) 207–221, DOI `10.5890/JAND.2020.06.004`).

---

### Note 1: Induced $\ell^1$ Operator Norm of $Q_5$ in Section 5

1. **Source location (`Pchelintsev_article_2020.tex`, `arXiv:2011.10664v1`, Section 5, lines 682–691 and 708)**:
   - Lines 682–691 define the $6 \times 6$ matrix $Q_5$ whose nonzero entries are $(Q_5)_{1,4} = 1$, $(Q_5)_{2,5} = -0.28$, $(Q_5)_{2,6} = -0.5 H$, $(Q_5)_{3,5} = -0.5 H$, and $(Q_5)_{3,6} = 0.002$ (1-based indexing).
   - Line 708 states:
     $$\|Q_5\| = \|Q_5\|_1 = \max\{0.5 H + 0.002,\: 1\}.$$

2. **Mathematical explanation**:
   - The induced $\ell^1$ matrix norm $\|M\|_1 = \max_j \sum_i |M_{i,j}|$ is the maximum absolute column sum.
   - Columns $1, 2, 3$ of $Q_5$ vanish, column $4$ has absolute sum $|1| = 1$, column $5$ has absolute sum $|-0.28| + |-0.5 H| = 0.5|H| + 0.28$, and column $6$ has absolute sum $|-0.5 H| + |0.002| = 0.5|H| + 0.002$.
   - Line 708 uses column $6$'s sum $0.5 H + 0.002$ and omits column $5$'s sum $0.5 H + 0.28$, which strictly exceeds $0.5 H + 0.002$ for all $H \ge 0$ (and exceeds $1$ whenever $H > 1.44$). In particular, at the paper's parameter $H = 3$, $\|Q_5\|_1 = 1.78 \neq 1.502$.
   - Because $\|Q_4\|_1 = H + 2 > \max\{0.5 H + 0.28, 1\}$ for all $H \ge 0$, the downstream constant $\mu = 6 \max_{p=1,\dots,6} \|Q_p\|_1 = 6(H + 2)$ (line 711) and step-length formula $\Delta t$ remain completely unaffected.

3. **Compiling Lean counterexample (`Papers/arxiv-2011.10664/ExtendedVariational.lean`)**:
   - `Papers.arxiv_2011_10664.extTumorQuad5_paper_formula_counterexample`: proves under the standing parameter assumptions $(0 \le 0.7,\ 1 < 3,\ 0 < 5)$ that `l1MatrixNorm (extTumorQuad5 3) = 1.78`, `max (0.5 * 3 + 0.002) 1 = 1.502`, hence `l1MatrixNorm (extTumorQuad5 3) ≠ max (0.5 * 3 + 0.002) 1`, and universally `∀ H > 1.44, max (0.5 * H + 0.002) 1 < l1MatrixNorm (extTumorQuad5 H)`.

4. **Amended statements (`Papers/arxiv-2011.10664/ExtendedVariational.lean`)**:
   - `Papers.arxiv_2011_10664.l1MatrixNorm_extTumorQuad5`: proves `l1MatrixNorm (extTumorQuad5 H) = max (0.5 * H + 0.28) 1` for all $0 \le H$.
   - `Papers.arxiv_2011_10664.extTumorODE_mu_eq`: confirms `(extTumorODE N H I).mu = 6 * (H + 2)` holds unchanged for all $0 \le H$.

---

### Note 2: Placement of Log-Norm Accumulation in Step 5 of the Modified Benettin Algorithm

1. **Source location (`Pchelintsev_article_2020.tex`, `arXiv:2011.10664v1`, Section 5, Step 5 at lines 766–770 vs. Steps 6–10 at lines 771–774 and 917–940)**:
   - Lines 766–770 print Step 5 *before* the Gram–Schmidt projections in Steps 7 and 9:
     > 5. **If** $k \neq 0$ **then** $\lambda_1 := \lambda_1 + \ln |Z^{(k)}_{(1)}|$, $\lambda_2 := \lambda_2 + \ln |Z^{(k)}_{(2)}|$, $\lambda_3 := \lambda_3 + \ln |Z^{(k)}_{(3)}|$;
   - Lines 917–940 then perform Gram–Schmidt orthogonalization and normalization on $Z^{(k)}_{(2)}$ and $Z^{(k)}_{(3)}$.

2. **Mathematical explanation**:
   - By QR factorization and Hadamard's inequality, the Euclidean volume of the parallelepiped spanned by $Z^{(k)}_{(1)}, Z^{(k)}_{(2)}, Z^{(k)}_{(3)}$ equals the product of the *post-orthogonalization* norms $\|u^{(k)}_1\| \cdot \|u^{(k)}_2\| \cdot \|u^{(k)}_3\|$, not the raw pre-projection norms $|Z^{(k)}_{(1)}| \cdot |Z^{(k)}_{(2)}| \cdot |Z^{(k)}_{(3)}|$.
   - Whenever two vectors of $Z^{(k)}$ have a nonzero inner product (as occurs generically after evolving an orthonormal frame under a non-scalar linearized flow), accumulating $\ln |Z^{(k)}_{(m)}|$ before Steps 7 and 9 strictly overestimates the Liouville volume-expansion rate $\frac{1}{T}\int_0^T \mathrm{tr}\, DF(Y(t))\,\mathrm{d}t$.
   - Accumulating $\ln \|u^{(k)}_m\|$ *after* the orthogonal projections of Steps 7 and 9 and immediately before normalizing each vector restores exact agreement with Liouville's trace identity $\lambda_1 + \lambda_2 + \lambda_3 = \frac{1}{T}\int_0^T \mathrm{tr}\, DF(Y(t))\,\mathrm{d}t$ (and matches the numerical exponent sums in Tables 5 and 6 to six significant digits).

3. **Compiling Lean counterexample (`Papers/arxiv-2011.10664/ModifiedBenettin.lean`)**:
   - `Papers.arxiv_2011_10664.sum_benettinExponentsPrintedRaw_gt_trace_counterexample`: constructs an explicit run on the paper's exact parameters $N = 5,\ H = 3,\ I = 0.7$ ($0 \le I,\ 1 < H,\ 0 < N$), equilibrium trajectory $Y(t) = 0$ inside $B_a(R)$, $T = 1$, $M = 1$, and Table 4 Group I initial frame `table4GroupI`, proving that the evolved frame `Z₁` is linearly independent with `inner ℝ (Z₁ 0) (Z₁ 1) ≠ 0`, so the literal printed Step 5 sum strictly exceeds the exact Jacobian trace $2N + 4 - 2I = 12.6$, whereas `benettinExponentsGS` equals $12.6$ identically.

4. **Amended theorems (`Papers/arxiv-2011.10664/BenettinGramSchmidt.lean` and `Papers/arxiv-2011.10664/ModifiedBenettin.lean`)**:
   - `Papers.arxiv_2011_10664.sum_gsOrthLogStretch_lt_sum_rawLogStretch_iff`: exact Hadamard strictness characterization for 3D frames.
   - `Papers.arxiv_2011_10664.sum_benettinExponentsGS_eq_mean_trace` and `Papers.arxiv_2011_10664.fgbfiVariationalStep_sum_benettinExponentsGS_eq_mean_trace`: proves that post-orthogonalization accumulation preserves linear independence at every step and satisfies $\sum_{m=1}^3 \lambda_m = T^{-1} \int_0^T \mathrm{tr}\, DF(Y(s))\,\mathrm{d}s$ unconditionally for every solution $Y$ on $[0, T]$ and every linearly independent initial frame $Z^{(0)}$.

## Source & Attribution

- **Title:** *An Accurate Numerical Method and Algorithm for Constructing Solutions of Chaotic Systems*
- **Author:** Alexander N. Pchelintsev (Department of Higher Mathematics, Tambov State Technical University)
- **Source:** `Pchelintsev_article_2020.tex` (`arXiv:2011.10664v1`, 2020-11-21, <https://arxiv.org/abs/2011.10664>; *Journal of Applied Nonlinear Dynamics* 9(2) (2020) 207–221, DOI `10.5890/JAND.2020.06.004`)
- **Copyright:** Copyright © 2020 Alexander N. Pchelintsev (retained by the copyright holder under CC BY 4.0)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** This Lean 4 formalization (`Papers/arxiv-2011.10664.lean` and `Papers/arxiv-2011.10664/*.lean`), and `README.md` constitute an AI-generated adapted work translating the mathematical statements, algorithms, and proofs of `arXiv:2011.10664v1` into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

- **Umbrella module:** `Papers.arxiv_2011_10664` (`Papers/arxiv-2011.10664.lean`)

## Scope

All formalizable definitions, convergence and uniqueness theorems, recurrence identities, step-length bounds, algorithmic termination and error-control guarantees, variational differential bridges, Gram–Schmidt and Liouville trace identities, initial perturbation frames, and amended statement formulations across Sections 1–5 of `arXiv:2011.10664v1` (stopping strictly at `\end{document}`) are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero custom axioms. External high-precision numerical trajectory runs reported in Section 4 (`Tables 1–3`, `Figs. 2–4`) and Section 5 (`Tables 5–6`, `M = 20000`) are floating-point experimental outputs not re-executed inside Lean, whereas the analytical formulas for $\rho(t)$, $\varepsilon^{\{\mathrm{rk4}\}}$, Table 4 determinants, $D_{KY}$ on Table 5/6 Group I, and both Section 4 parameter regimes are formally verified. Two mathematical discrepancies in Section 5 are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Organization

All declarations live in `namespace Papers.arxiv_2011_10664` across eight modules:

- `QuadraticODE.lean` — Induced $\ell^1$ vector and matrix operator norms (`l1VecNorm`, `l1MatrixNorm`), general $d$-dimensional vector-quadratic autonomous ODEs (`QuadraticODE`), local Lipschitz estimates, recursive Taylor power-series coefficients (`QuadraticODE.powerCoeff`), the Lozi–Pogonin–Pchelintsev step-length formula $\Delta t = (h_2 + \delta)^{-1}$, and Taylor partial and infinite sums (`QuadraticODE.partialSum`, `QuadraticODE.seriesSum`).
- `QuadraticPowerSeries.lean` — Lozi–Pogonin–Pchelintsev coefficient majorant, absolute summability on $h_2(x_0)|t| < 1$, geometric tail bounds, exact termwise differentiation solving the ODE, Grönwall IVP uniqueness, time-shift gluing, and exact forward-backward reversibility, plus a scalar Riccati benchmark.
- `BenettinGramSchmidt.lean` — Section 5 Steps 6–10 explicit 3D Euclidean Gram–Schmidt orthonormalization (`gsOrthFrame`, `gsUnitFrame`), upper-triangular QR determinant/volume identity, strict Hadamard inequality between orthogonalized and raw vector norms, Liouville's Wronskian determinant-trace theorem (`det_eq_exp_integral_trace_mul_det`), exact determinants and linear independence of the four Table 4 frames (`table4GroupI`–`IV`), and the 3D Kaplan–Yorke dimension (`kaplanYorkeDim3`).
- `TumorGrowthModel.lean` — Section 2 3D tumor-growth ODE (`tumorRHS`), matrix-quadratic decomposition (`tumorLinMatrix`, `tumorQuad1`–`tumorQuad3`, `tumorODE`), exact Cauchy-product sums `tumorR1`–`tumorR5` and recurrence `tumorRecCoeff`, exact $\ell^1$ matrix norms and $\mu = 3H$ for $I \ge 0, H > 1, N > 0$, step-length bounds, local convergence/uniqueness, hyperplane invariance, and Section 4 experimental initial values (`exp1Init`, `exp2Init`).
- `FGBFIAlgorithm.lean` — Section 3 bounding ball `attractorBall`, uniform step lower bound (`QuadraticODE.minBallStep`), 14-step forward/backward FGBFI algorithm (`fgbfiRunFrom`, `fgbfiTrace`, `fgbfiFinalState`) with well-founded termination (`fgbfi_terminates`), convergence-disk admissibility, and exact piecewise trajectory matching and reversibility.
- `FGBFIErrorBounds.lean` — Adaptive polynomial truncation (`QuadraticODE.truncationDeg`), discrete Grönwall $\varepsilon_R$ return convergence (`fgbfi_polynomial_forward_backward_return`), Section 4 Euclidean return distance `trajectoryDist` and explicit 4th-order Runge–Kutta comparison error `rk4TerminalError`, and nonlinear 1D/3D witnesses.
- `ExtendedVariational.lean` — Section 5 Jacobian matrix (`tumorJacobian`) and genuine Fréchet derivative bridge (`hasFDerivAt_tumorRHS`, `fderiv_tumorRHS_apply`), 6D extended quadratic ODE (`extTumorODE`), exact $\ell^1$ norms of $Q_4, Q_5, Q_6$ with the repaired `Q₅` formula (`l1MatrixNorm_extTumorQuad5`) and Note 1 counterexample, `μ = 6 * (H + 2)` invariance (`extTumorODE_mu_eq`), extended recurrence `extTumorR6`–`extTumorR12`, Step 11 base-component independence (`projBase_extTumorODE_seriesSum_eq`, `projBase_extTumorODE_solution_eq_of_same_base`, `fgbfi_extTumorODE_projBase_eq`), and global linear variational existence/uniqueness (`existsUnique_variational_solution`).
- `ModifiedBenettin.lean` — Section 5 15-step Modified Benettin Algorithm (`benettinStep`, `fgbfiVariationalStep`, `benettinExponentsGS`, `benettinExponentsPrintedRaw`), repaired finite-time Liouville trace sum theorem (`sum_benettinExponentsGS_eq_mean_trace`, `fgbfiVariationalStep_sum_benettinExponentsGS_eq_mean_trace`), exact origin equilibrium Lyapunov spectrum (`benettinExponentsGS_at_origin_eq`), Note 2 counterexample on `table4GroupI` (`sum_benettinExponentsPrintedRaw_gt_trace_counterexample`), and joint experimental-regime non-vacuity (`joint_experimental_regimes_nonvacuous`).

## Source-to-Lean Correspondence

| Source Item (`Pchelintsev_article_2020.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 1 & 2, Eq. (2) (L204–222, L257–296) | `QuadraticODE`, `QuadraticODE.rhs`, `tumorLinMatrix`, `tumorQuad1`–`3`, `tumorODE_rhs_eq_tumorRHS` | Faithful |
| Sec. 2, Eq. (1) (L237–250) | `tumorRHS`, `tumorRHS_zero`, `tumorRHS_apply_zero_of_eq_zero` | Faithful |
| Sec. 2, Eqs. (3)–(4) (L298–334) | `QuadraticODE.powerCoeff`, `tumorR1`–`tumorR5`, `tumorRecCoeff`, `tumorODE_powerCoeff_eq_tumorRecCoeff` | Faithful |
| Sec. 2, Matrix norms, $\mu=3H$, Eq. (5) (L349–378) | `l1MatrixNorm_tumorLinMatrix`, `l1MatrixNorm_tumorQuad1`–`3`, `tumorODE_mu_eq`, `tumor_step_params_eq`, `tumor_powerSeries_hasDerivAt`, `tumor_powerSeries_unique` | Faithful |
| Sec. 3, Ball $B_a$ & 14-step FGBFI algorithm (L384–463) | `attractorBall`, `QuadraticODE.minBallStep`, `fgbfiRunFrom`, `fgbfiFinalState`, `fgbfi_terminates`, `fgbfi_signedDt_le_stepLength`, `fgbfi_exact_matches_ode_solution` | Faithful |
| Sec. 3, Return criterion $\varepsilon_R$ & truncation (L468–486) | `QuadraticODE.truncationDeg`, `fgbfi_polynomial_step_error`, `fgbfi_global_error_le`, `fgbfi_forward_backward_return_bound`, `fgbfi_polynomial_forward_backward_return` | Faithful |
| Sec. 4, Regimes, $\rho(t)$, RK4 $\varepsilon^{\{\mathrm{rk4}\}}$ (L488–595) | `exp1Init`, `exp2Init`, `trajectoryDist`, `trajectoryDist_fin_three`, `autonomousRK4Trajectory`, `rk4TerminalError`, `rk4TerminalError_fin_three` | Faithful |
| Sec. 5, Linearization & Fréchet derivative (L630–651) | `tumorJacobian`, `tumorLinearizedRHS`, `hasFDerivAt_tumorRHS`, `fderiv_tumorRHS_apply` | Faithful |
| Sec. 5, 6D matrices $A, Q_1$–$Q_6$ (L653–704) | `stack6`, `projBase`, `projVar`, `extTumorLinMatrix`, `extTumorQuad1`–`6`, `extTumorODE`, `extTumorODE_rhs_eq_stack6` | Faithful |
| Sec. 5, Norm `‖Q₄‖₁`, `‖Q₆‖₁`, $\mu = 6(H+2)$ (L705–713) | `l1MatrixNorm_extTumorQuad4`, `l1MatrixNorm_extTumorQuad6`, `extTumorODE_mu_eq` | Faithful |
| Sec. 5, Norm `‖Q₅‖₁ = max{0.5H+0.002, 1}` (L708) | `l1MatrixNorm_extTumorQuad5`, `extTumorQuad5_paper_formula_counterexample` | Repaired (see `## Formalization Notes`) |
| Sec. 5, Extended recurrence $r_6$–$r_{12}$ & Step 11 (L715–746, L942–954) | `extTumorR6`–`extTumorR12`, `extTumorODE_powerCoeff_succ_three`–`five`, `projBase_extTumorODE_seriesSum_eq`, `fgbfi_extTumorODE_projBase_eq` | Faithful |
| Sec. 5, Modified Benettin Step 5 order (L766–770, L917–940) | `benettinExponentsGS`, `benettinExponentsPrintedRaw`, `sum_benettinExponentsGS_eq_mean_trace`, `sum_benettinExponentsPrintedRaw_gt_trace_counterexample` | Repaired (see `## Formalization Notes`) |
| Sec. 5, Steps 6–10 Gram–Schmidt & Table 4 (L771–887, L917–940) | `gsOrthFrame`, `gsUnitFrame`, `abs_det_frameMatrix_eq_prod_norm_gsOrth`, `table4GroupI`–`IV`, `linearIndependent_table4GroupI`–`IV` | Faithful |
| Sec. 5, Tables 5–6 Kaplan–Yorke dimension (L890–915, L970) | `kaplanYorkeDim3`, `kaplanYorkeDim3_nonneg_and_le_three`, `kaplanYorkeDim3_table5_groupI`, `kaplanYorkeDim3_table6_groupI` | Faithful |
