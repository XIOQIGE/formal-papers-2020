# Ginzburg–Landau Energy and Placement of Singularities in Generated Cross Fields

Lean 4 formalization of the mathematical definitions, analytical constructions, and theorems of
*Ginzburg-Landau energy and placement of singularities in generated cross fields*
(`arXiv:2010.16381`, submitted `2020-10-30`).

## Formalization Notes

All references below refer to the compiled LaTeX source
`plos_latex_template.tex` of `arXiv:2010.16381` (submitted
`2020-10-30`). Every discrepancy noted here is accompanied by a compiling Lean counterexample on
the actual geometric or analytic objects of the paper, together with the repaired formal
statement.

---

### 1. Orientation dependence of the Brouwer degree along a closed curve

- **Source location**: Section 2.1 (*Brouwer degree*), `plos_latex_template.tex`, line 661.
- **Note**: After defining $\deg(v, \gamma) = \frac{1}{2\pi}\int_\gamma d\theta(v)$
  (`\eqref{eq:brouwerdeg}`, line 652), the text remarks that the Brouwer degree "is independent of
  the orientation of $\gamma$." In fact, reversing the orientation of $\gamma$ negates the line
  integral and hence negates the degree: $\deg(v, \gamma^{-1}) = -\deg(v, \gamma)$.
- **Formal counterexample**: `Papers.arxiv_2010_16381.erratum_loopDegree_orientation_reversal`
  (`CrossField.lean`). For the smooth unit-circle loop `unitCircleLoop` and the identity field
  $v(z) = z$, the counterclockwise degree is $+1$ whereas the reversed-orientation degree is
  $-1 \ne +1$.
- **Formalized statement**: `Papers.arxiv_2010_16381.loopBrouwerDegree_symm` (`CrossField.lean`).

---

### 2. Sign of clockwise internal-hole degrees in planar index conservation

- **Source location**: Section 2.4 (*The topological constraint for planar vector fields on smooth
  domains*), `plos_latex_template.tex`, lines 1060–1090 (`\eqref{eq:IndexVecField}`).
- **Note**: With $\Gamma_{\mathrm{ext}}$ oriented counterclockwise and internal holes
  $\Gamma_k$ oriented clockwise (lines 1060–1063), a field normal to $\partial G$ has
  $\deg(v, \Gamma_{\mathrm{ext}}) = 1$ and $\deg(v, \Gamma_k) = -1$ (lines 1082–1083). However,
  `\eqref{eq:IndexVecField}` (lines 1086–1088) prints
  $\deg(v, \Gamma_{\mathrm{ext}}) = \sum_i \mathrm{index}(P_i) + \sum_{k=1}^{N_{\mathrm{int}}} \deg(v, \Gamma_k)$
  with a plus sign, which evaluates to $1 = (1 - N_{\mathrm{int}}) - N_{\mathrm{int}}$ instead of
  $1 = (1 - N_{\mathrm{int}}) + N_{\mathrm{int}}$. With clockwise internal holes, the identity has a
  minus sign:
  $\deg(v, \Gamma_{\mathrm{ext}}) = \sum_i \mathrm{index}(P_i) - \sum_{k=1}^{N_{\mathrm{int}}} \deg(v, \Gamma_k)$
  (equivalently, $\deg(v, \Gamma_{\mathrm{ext}}) + \sum_k \deg(v, \Gamma_k) = \sum_i \mathrm{index}(P_i)$);
  the plus sign holds when internal holes are instead oriented counterclockwise.
- **Formal counterexample**: `Papers.arxiv_2010_16381.erratum_section24_clockwise_hole_sign`
  (`CrossField.lean`). On the annulus $G = B(0, 1) \setminus B(0, 1/2)$ with the nowhere-vanishing
  field $g(z) = z$, $\deg(g, \Gamma_{\mathrm{ext}}) = 1$ and the clockwise inner-circle degree is
  $\deg(g, \Gamma_1) = -1$, while the interior zero sum is $0$, giving $1 \ne 0 + (-1)$ and
  $1 = 0 - (-1)$.
- **Amended statements**: `circleDegree_eq_sum_interior_index_add_sum_hole_circleDegree`
  (counterclockwise holes) and `circleDegree_eq_sum_interior_index_sub_sum_cw_hole_circleDegree`
  (clockwise holes) (`CrossField.lean`).

---

### 3. Extra Euler characteristic factor in the global perforation constraint

- **Source location**: Section 3.1.3 (*Definition of the constraint for holed singularities*),
  `plos_latex_template.tex`, lines 1596–1597 (`\eqref{eq:generalConstraint}`) and line 1612.
- **Note**: Equation `\eqref{eq:generalConstraint}` writes
  $\sum_{j=1}^N \deg(u, \gamma_j) = \chi \deg(g, \partial G)$, inserting an extra factor of
  $\chi$ in front of the fourth-power boundary degree $\deg(g, \partial G)$. As established in
  `\eqref{eq:fourSing}` (line 1181), $\deg(g, \partial G)$ already equals $4\chi = 4 - 4 N_{\mathrm{int}}$,
  so the sum of interior fourth-power degrees equals $\deg(g, \partial G)$ directly without an
  additional factor of $\chi$.
- **Formal counterexample**: `Papers.arxiv_2010_16381.erratum_section313_constraint_chi_factor`
  (`PerforationConstraint.lean`). On the 2-hole perforated unit disk
  $B(0, 1) \setminus (B(1/2, 1/4) \cup B(-1/2, 1/4))$ ($\chi = 1 - 2 = -1$), the continuous
  fourth-power cross-field representation $g(z) = ((z - 1/2)(z + 1/2)\overline{z})^4$ has boundary
  fourth-power degrees $4$ on $\partial B(0, 1)$ and $4$ on each hole $\partial B(\pm 1/2, 1/4)$,
  giving total oriented boundary degree $\deg(g, \partial G) = 4 - 8 = -4$ matching the interior
  index sum $-4$ at $z = 0$, whereas $\chi \deg(g, \partial G) = (-1)(-4) = 4 \ne -4$.
- **Formalized statement**: `Papers.arxiv_2010_16381.crossField_total_index_eq_four_sub_four_mul`
  (`CrossField.lean`).

---

### 4. Sign and factor-of-two normalization in the discrete perforation quadratic form $x^T M x$

- **Source location**: Section 3.1.3, `plos_latex_template.tex`, lines 1602–1619, Table at lines
  1755–1777, and lines 1780–1788.
- **Note**: Two conventions combine in the printed discrete constraint
  $x^T M x = 2\pi \deg(u, \gamma_i)$:
  1. Defining $\phi = \arctan(v_1 / v_2)$ (lines 1603, 1618) yields
     $d\phi = v_2\,dv_1 - v_1\,dv_2 = -d\varphi$ relative to the standard counterclockwise polar
     angle $\varphi = \mathrm{atan2}(v_2, v_1)$ (where $d\varphi = v_1\,dv_2 - v_2\,dv_1$).
  2. The centered-difference angle sum
     $\sum_i (\Delta \phi)^{i,i+1} = \frac{1}{2}\sum_i \bigl(v_2^i (v_1^{i+1} - v_1^{i-1}) - v_1^i (v_2^{i+1} - v_2^{i-1})\bigr)$
     carries a factor $\frac{1}{2}$ that is omitted in the $\pm 1$ entries of $M$, so that
     $x^T M x = 2 \sum_i (\Delta \phi)^{i,i+1}$.
  Consequently, for a uniformly sampled unit winding field of counterclockwise degree $d$ on an
  $m$-gon, $x^T M x = -2m \sin(2\pi d / m) \to -4\pi d$ as $m \to \infty$ rather than $+2\pi d$.
- **Formal counterexample**:
  `Papers.arxiv_2010_16381.erratum_section313_quadratic_factor_two_and_sign`
  (`PerforationConstraint.lean`). For $d = 1$ on an octagon ($m = 8$),
  $x^T M x = -8\sqrt{2} < 0$, and as $m \to \infty$, $x^T M x \to -4\pi \ne 2\pi$.
- **Amended statements**: `unitCircle_standardAngleForm_eq_deriv`,
  `dotProduct_perforationMatrix_mulVec_eq_two_mul`, and
  `tendsto_quadForm_perforationMatrix_uniformWinding` (`PerforationConstraint.lean`).

---

### 5. Missing Lagrange multiplier $\lambda_i$ in the spatial Hessian block

- **Source location**: Section 3.1.3, `plos_latex_template.tex`, lines 1788, 1794, 1804, and 1813.
- **Note**: For the constraint term $C_{\gamma_i}(x, \lambda_i) = \lambda_i (x^T M x - 2\pi d)$
  (line 1788), the first derivative is correctly written $\partial C_{\gamma_i}/\partial x = 2\lambda_i M x$
  (line 1794), but the second derivative omits $\lambda_i$, printing
  $\partial^2 C_{\gamma_i}/\partial x^2 = 2M$ (line 1804) and top-left Hessian block $K + 2M$
  (line 1813) instead of $2\lambda_i M$ and $K + 2\lambda_i M$.
- **Formal counterexample**:
  `Papers.arxiv_2010_16381.erratum_section313_hessian_missing_lambda`
  (`PerforationConstraint.lean`). On the 5-node perforation matrix `perforationMatrix 5`, both
  $(2\lambda) M \ne 2M$ and the exact Fréchet derivative of $\nabla_x C_{\gamma_i}$ differs from
  $2M$ for every $\lambda \ne 1$.
- **Amended statements**: `hasFDerivAt_gradX_lagrangeConstraint_x` and `perforationHessian`
  (`PerforationConstraint.lean`).

---

### 6. Missing kinetic-energy factor $1/2$ in the printed Section 3.2 interior singular energy

- **Source location**: Section 3.2 (*Ginzburg-Landau energy for piecewise-smooth closed
  boundaries*), `plos_latex_template.tex`, lines 2122–2131, compared against Appendix Section 5.1,
  lines 2824–2960.
- **Note**: Section 3.2 includes the kinetic-energy factor $1/2$ in the boundary corner
  energy $(\pi - \alpha_i - 2\pi k_i)^2 / (2\alpha_i)$ (line 2115), but omits the corresponding
  factor $1/2$ in the printed interior energy formula
  $\frac{1}{2\pi}\sum_j (2\pi |l_j|)^2 = 2\pi \sum_j l_j^2$ (lines 2122, 2130). In contrast,
  Appendix Section 5.1 divides by $\pi$ and minimizes
  $\sum_i \frac{(1/2 - \alpha_i/(2\pi) - k_i)^2}{\alpha_i/(2\pi)} + \sum_j |l_j|^2$, which
  corresponds to the consistent interior energy $\frac{1}{4\pi}\sum_j (2\pi |l_j|)^2 = \pi \sum_j l_j^2$
  (factor $1/2$ applied to full-circle sectors $\alpha = 2\pi$). Under the unhalved Section 3.2
  formula, Theorems 3.2.1–3.2.3 do not hold.
- **Formal counterexample**: `Papers.arxiv_2010_16381.erratum_section32_interior_factor_two`
  (`BoundaryRanges.lean`). For a single corner $\alpha = 9\pi/10$ and $\chi = 1$, the
  configuration $k = 1/4$, $l = [1/4, 1/4, 1/4]$ ($\sum k_i = 1/4 < 1 = \chi$) is globally
  optimal under the unhalved printed objective `boundarySingularEnergy + printedInteriorSingularEnergy`,
  yet violates the Theorem 3.2.2 upper bound $k \le 5/8 - (7/8)(9/20) = 37/160 < 1/4$.
- **Amended statements**: `interiorSingularEnergy`, `totalSingularEnergy_eq_pi_mul_appendix`,
  `optimal_balanced_bounds`, `optimal_scarce_bounds`, and `optimal_excess_bounds`
  (`BoundarySingularities.lean`).

---

### 7. Membership of $3\pi/4$ in the excess-regime $k = 1/4$ angle interval

- **Source location**: Section 3.2 (*Optimality conditions*, after Theorem 3.2.3),
  `plos_latex_template.tex`, lines 2207–2211.
- **Note**: Immediately after displaying the excess-regime $k = 1/4$ interval
  $\frac{2\pi}{9} \le \alpha_f \le \frac{2\pi}{3}$ (line 2209), line 2211 states: "Note in
  particular that the heuristic classical limit angle of $3\pi/4$ belongs to that interval."
  However, $3\pi/4 > 2\pi/3$ (indeed $3\pi/4 = 9\pi/12 > 8\pi/12 = 2\pi/3$), so $3\pi/4$ lies in
  the $k = 0$ excess interval $[2\pi/3, 10\pi/9]$ rather than in $[2\pi/9, 2\pi/3]$.
- **Formal counterexample**: `Papers.arxiv_2010_16381.erratum_excess_three_pi_div_four_not_mem`
  (`BoundaryRanges.lean`), proving $3\pi/4 \notin [2\pi/9, 2\pi/3]$ and
  $3\pi/4 \in (2\pi/3, 10\pi/9)$.
- **Amended statements**: `excess_zero_iff` and `excess_quarter_iff` (`BoundaryRanges.lean`).

---

### 8. Reversed inequality direction in the Appendix Section 5.1.2 derivation

- **Source location**: Appendix Section 5.1.2 (*Demonstration of Theorem 3.2.2*, ),
  `plos_latex_template.tex`, lines 2870–2903.
- **Note**: The derivation writes the optimality comparison with $\le$ instead of $\ge$
  (comparing perturbed energy $\le$ optimal energy, lines 2871–2900), arriving at line 2902:
  $\frac{1}{8} \le \pm\bigl(\frac{1}{2} + \frac{\alpha_f}{2\pi}(\frac{1}{8} - 1) - k_f\bigr)$,
  which is unsatisfiable for every $(\alpha_f, k_f)$ because a real number $x$ cannot satisfy both
  $x \ge 1/8$ and $-x \ge 1/8$. The next line (line 2905) then switches to the correct bound
  $-\frac{1}{8} \le \frac{1}{2} + \frac{\alpha_f}{2\pi}(\frac{1}{8} - 1) - k_f \le \frac{1}{8}$,
  recovering the valid statement of Theorem 3.2.2.
- **Formal counterexample**: `Papers.arxiv_2010_16381.erratum_demo_rare_reversed_inequality`
  (`BoundaryRanges.lean`), proving that the pair of inequalities at line 2902 has no real solution
  for any $(\alpha, k)$, and that on the equilateral triangle corner $\alpha = \pi/3$, $k = 1/4$
  (optimal in the scarce regime), both branches fail.
- **Amended proof**: `Papers.arxiv_2010_16381.optimal_scarce_bounds`
  (`BoundarySingularities.lean`).

## Source & Attribution

- **Title**: *Ginzburg-Landau energy and placement of singularities in generated cross fields*
- **Author(s)**: Alexis Macq, Maxence Reberol, François Henrotte, Pierre-Alexandre Beaufort, Alexandre Chemin, Jean-François Remacle, Jean Van Schaftingen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2010.16381 (`arXiv:2010.16381`); arXiv math.NA (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All analytical definitions, formulas, constructions, and
  theorems in the compiled preprint `plos_latex_template.tex`
  (Sections 2.1–2.6, 3.1.3, 3.2, 4.2, 4.3, and Appendix Section 5.1), including all three
  numbered theorems:
  - **Theorem 3.2.1**: `optimal_balanced_bounds`
  - **Theorem 3.2.2**: `optimal_scarce_bounds`
  - **Theorem 3.2.3**: `optimal_excess_bounds`
- **Out-of-scope empirical/background material**: Numerical finite-element discretizations,
  meshing experiments, and PDE solver plots (Sections 2.7–2.8, 3.1.2, and 4.1), together with the
  asymptotic $\varepsilon \to 0$ Ginzburg–Landau PDE convergence theorem cited as background from
  Bethuel–Brezis–Hélein, are not formalized.
- **Source discrepancies**: Eight sign, normalization, or algebraic discrepancies in the compiled
  source `arXiv:2010.16381` are documented with compiling Lean counterexamples and repaired
  statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.5 (Cross fields, Brouwer degree, singularity index, planar Poincaré–Hopf) | `Papers/arxiv_2010_16381/CrossField.lean` | `UnitCross`, `unitCrossMulEquivCircle`, `boundaryAlignment_iff_pow_four_eq`, `loopBrouwerDegree`, `loopBrouwerDegree_eq_integral_deriv_div_two_pi`, `circleDegree_pow_four`, `source_index`, `sink_index`, `vortex_index`, `saddle_index`, `surfaceEulerChar`, `circleDegree_eq_sum_interior_index_add_sum_hole_circleDegree`, `circleDegree_eq_sum_interior_index_sub_sum_cw_hole_circleDegree`, `crossField_total_index_eq_four_sub_four_mul` |
| Section 3.1.3 (Perforation constraint, centered differences, symmetric matrix $M$, Newton–Raphson Hessian) | `Papers/arxiv_2010_16381/PerforationConstraint.lean` | `hasDerivAt_arctan_div_first`, `unitCircle_angleForm_eq_neg_deriv`, `centeredAngleStep`, `discreteHoleAngleSum`, `perforationMatrix`, `perforationMatrix_isSymm`, `dotProduct_perforationMatrix_mulVec_eq_two_mul`, `perforationMatrix_five_table_entries`, `tendsto_quadForm_perforationMatrix_uniformWinding`, `lagrangeConstraint`, `hasFDerivAt_lagrangeConstraint_x`, `hasFDerivAt_gradX_lagrangeConstraint_x`, `perforationLagrangian`, `perforationHessian`, `perforationHessianReg` |
| Section 3.2 & Appendix Section 5.1 (Piecewise-smooth singular energy, Theorems 3.2.1–3.2.3, global existence & sufficiency) | `Papers/arxiv_2010_16381/BoundarySingularities.lean` | `IsQuarterInt`, `cornerSingularEnergy`, `boundarySingularEnergy`, `interiorSingularEnergy`, `quarter_pi_mul_abs_sum_le_interiorSingularEnergy`, `exists_minimal_interior_list`, `totalSingularEnergy`, `reducedSingularEnergy`, `IsOptimalSingularConfig`, `optimal_balanced_bounds`, `optimal_scarce_bounds`, `optimal_excess_bounds`, `exists_isOptimalSingularConfig`, `isOptimalSingularConfig_of_scarce_bounds`, `isOptimalSingularConfig_of_excess_bounds` |
| Section 3.2 & Appendix Section 5.1 (Corner-angle ranges, partitions of $(0, 2\pi]$, regime monotonicity, polygon witnesses) | `Papers/arxiv_2010_16381/BoundaryRanges.lean` | `balanced_bounds_iff`, `scarce_bounds_iff`, `excess_bounds_iff`, `balanced_zero_iff`, `balanced_quarter_iff`, `scarce_partition_cover`, `scarce_partition_disjoint`, `excess_partition_cover`, `excess_partition_disjoint`, `scarce_bounds_imp_balanced_bounds`, `excess_bounds_imp_balanced_bounds`, `excess_le_scarce_of_quarterInt`, `regime_switch_moves_toward_chi`, `square_optimal_balanced_witness`, `triangle_optimal_scarce_witness`, `pentagon_optimal_excess_witness`, `hexagon_optimal_excess_witness` |
| Section 4.2 (Generalized Poincaré–Hopf theorem for $M$-directional fields and boundary valence) | `Papers/arxiv_2010_16381/GeneralizedPoincareHopf.lean` | `MDirectionalUnit`, `mDirectionalMulEquivCircle`, `cornerSingularityMult`, `minimalTurnMod`, `boundaryValence`, `smoothTangentIntegral`, `boundaryValence_add_smoothTangentIntegral_eq`, `generalizedPoincareHopf_disk`, `exists_smoothedBoundaryMap_and_lift`, `generalizedPoincareHopf_perforated`, `generalizedPoincareHopf_perforated_circularHoles`, `threshold_three_pi_div_four_flat`, `threshold_three_pi_div_four_sharp`, `unitSquare_valence_and_index`, `equilateralTriangle_valence_and_index`, `regularPentagon_valence_and_index`, `regularHexagon_valence_and_index`, `fig16TopHexagon_valence_and_index`, `fig16BottomHexagon_valence_and_index`, `fig17PerforatedHexagon_valence_and_index`, `fig17PerforatedHexagon_witness` |
| Sections 2.6.1 & 4.3 (Harmonic conjugates, unit-disk Neumann potential, renormalized Ginzburg–Landau energy) | `Papers/arxiv_2010_16381/HarmonicConjugate.lean` | `planarGrad`, `rotGrad`, `differentiableAt_complex_iff_cauchyRiemann`, `cauchyRiemann_grad_orthogonal_and_norm_eq`, `exists_harmonicConjugate_on_ball`, `diskNeumannAtom`, `diskNeumannPotential`, `harmonicOnNhd_diskNeumannPotential`, `harmonicAt_diskNeumannPotential_sub_log`, `diskNeumannPotential_neumann_eq_one_iff`, `exists_local_phase_of_diskNeumannPotential`, `diskRenormalizedEnergy`, `tendsto_diskRenormalizedEnergy_coalesce_same_sign`, `tendsto_diskRenormalizedEnergy_coalesce_opp_sign`, `tendsto_diskRenormalizedEnergy_boundary`, `fourSymmetricVortices`, `diskRenormalizedEnergy_fourSymmetricVortices` |

All declarations live in `namespace Papers.arxiv_2010_16381` and are re-exported by the root
umbrella module `Papers/arxiv_2010_16381.lean`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2010_16381'
lake exe axioms --module 'Papers.arxiv_2010_16381'
```
