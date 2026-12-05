# Formalization of *A general class of $C^1$ smooth rational splines: Application to construction of exact ellipses and ellipsoids* (`arXiv:2012.03229v2`)

Lean 4 formalization of Hendrik Speleers and Deepesh Toshniwal, *A general class of $C^1$ smooth
rational splines: Application to construction of exact ellipses and ellipsoids* (`arXiv:2012.03229v2`,
initial version `2020-12-06`; compiled bundle `main_rev.tex` / `sections_2col_rev/`). All paper
declarations reside inside `namespace Papers.arxiv_2012_03229` and are proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *A general class of $C^1$ smooth rational splines: Application to construction of exact ellipses and ellipsoids*
- **Author(s)**: Hendrik Speleers, Deepesh Toshniwal
- **Copyright**: Copyright © 2020 Hendrik Speleers, Deepesh Toshniwal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03229 (`arXiv:2012.03229v2`, initial v1 dated `2020-12-06`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Source discrepancies and repairs**: Three mathematical discrepancies found in Section 3
  (`sections_2col_rev/conics_3d.tex`) have both formalized genuine-carrier counterexamples and
  sharp repaired theorems with all downstream claims proved (see [Formalization Notes](#formalization-notes)):
  1. **Duplicate row in $\bar{\mathbf{D}}$** (`conics_3d.tex:404`): $\bar{D}_{n^s+\kappa, j} := \bar{M}^{-1}_{2j}$
     disproved by `erratum_polarDBar_buggy` and `erratum_polarDBar_buggy_example`; repaired via
     `polarDBar` ($\bar{M}^{-1}_{3j}$, 0-based row `2`) in `PolarRefinement.lean`.
  2. **Missing factor $\sqrt{3}/18$ in $\det(\bar{\mathbf{M}})$** (`conics_3d.tex:435`,
     Remark 3.7 / `rmk:choice-D`): disproved by `erratum_polarMBar_det_example` ($\sqrt{3}/18 < 0.1 < 0.86$);
     repaired via `polarMBarOfAngles_det`, `sin_optimal_gt_point86`, and `polarMBar_optimal_det`
     ($1/12 \le \det(\bar{\mathbf{M}})$ for $n^s \ge 3$) in `PolarRefinement.lean`.
  3. **Unconditional polar-map orientation and pushforward regularity** (`conics_3d.tex:157-159`,
     Remark 3.1 / `rmk:polar-local`; `conics_3d.tex:263-265`, Theorem 3.2 / `thm:polar_properties`):
     disproved by the three-segment asymmetric-weight counterexample `err3SegS`
     (`erratum_polarMap_degenerate_ray`, `erratum_polarMap_det_zero_ray`,
     `erratum_polarMap_not_regular`, `erratum_polar_properties_needs_regularity` in
     `PolarErrata.lean`); repaired with explicit `IsRegularPolarMap` / `IsRegularTopPolarMap`
     hypotheses in `PolarSplines.lean`, verified for all `(2,2)`, `(2,3)`, and `(3,3)` ellipsoids
     in `EllipsoidRegularity.lean`.
- **Illustrative figures and concluding remark**: Figures `fig:mds_example`, `fig:polarMap`,
  `fig:ellipsoid`, and `fig:sphere-deformed` (`conics_3d.tex:706-710`, accompanied by the closing
  remark `conics_3d.tex:697-704`) visually illustrate the multi-degree basis setup, polar map,
  exact/perturbed ellipsoids, and deformed-sphere surface refinement covered algebraically by the
  refinement and ellipsoid modules (`PolarRefinement.lean`, `Ellipsoids3D.lean`).

## Module Map

### Shared Mathematical Infrastructure (`PaperLib`)

- `PaperLib/NumericalAnalysis/Approximation/NurbsSmoothness.lean`: Closed-interval clamped
  B-splines (`BSpline.clampedZBasis`) and NURBS (`NURBS.clampedBasisClosed`), knot-multiplicity
  continuity, `ContDiffOn ℝ 1` on `Set.Icc a b` for `p ≥ 2`, Piegl–Tiller endpoint derivative
  formulas, linear independence on `Set.Icc a b`, and $C^1$ interval gluing
  (`BSpline.contDiffOn_Icc_union_of_derivWithin_eq`).
- `PaperLib/Geometry/Euclidean/Barycentric.lean`: Reused canonical `EuclideanGeometry`
  barycentric coordinate infrastructure for the equilateral source triangle `△`.

### Paper Formalization (`Papers/arxiv_2012_03229.lean` & `Papers/arxiv_2012_03229/`)

| Module | Paper Sections / Labels | Main Contents |
| :--- | :--- | :--- |
| `DtaExtraction.lean` | §1.1 `def:dasExtraction`, §2.1 `eq:knotVector`, `eq:C1-end` | `IsDtaMatrix`, `dtaExtraction_properties`, `NurbsSegment`, `NurbsSegment.IsC1`, endpoint derivatives |
| `PiecewiseNurbs.lean` | §2.2 `eq:phi`, `eq:mdbC1Extraction` | `cumDim`, `etaTotal`, `composedDomain`, `piecewiseBasis`, `extractInterior`, `extractMat`, `extractMatPer` |
| `MultiSegmentDta.lean` | §2.2–2.3 `eq:mdbC1Extraction-inv` | Right inverses `extractInteriorInv`, `extractMatInv`, `extractMatPerInv`; `isDtaMatrix_extractMat*` |
| `G1Continuity.lean` | §2.2 Remark 2.5 (`rem:geometric-continuity`) | $G^1$ extraction matrices `extractMatG1*`, DTA compatibility, collinear left/right tangent ratio |
| `MdbSplines.lean` | §2.2 `eq:mdbExtraction`, `eq:C1-condition` | `mdbSplineSpace`, `mdbPeriodicSplineSpace`, `mdbSplineBasis`, `mdbPeriodicBasis`, `IsC1JoinCoeffs` |
| `MdbContinuity.lean` | §2.2 Theorem 2.2 (`thm:univariate_dta_compatibility`), Remark 2.4 (`rmk:simple-betas`), `eq:mdbControlPointExtraction` | Transpose invariance, spanning, `thm_univariate_dta_compatibility*`, symmetric `β` and control-point extraction |
| `UnivariateRefinement.lean` | §2.3 `eq:two-representations`, `eq:ref-system`, Remark 2.6 (`rmk:choice-G`) | `refinementMat`, right-inverse independence, `moorePenroseRightInv`, Böhm knot insertion (`segInsertKnot`) |
| `Ellipses2D.lean` | §2.4 `eq:ellipse`, `eq:conic2-perturb`, `ssec:ellipse2`, `rmk:verification`, Example 2.8 (`ex:ellipse_2`), `ssec:ellipse3`, Example 2.9 (`ex:ellipse_3`), `ssec:ellipse322`, Example 2.11 (`ex:ellipse_322`), Table 1 (`tab:conic-sections`, 2D) | Exact `IsExactEllipse` theorems, $C^1$ regularity of exact and perturbed curves for deg `2`, deg `3`, multi-deg `(3,2,2)`, circles `(1,1)` and ellipses `(1,1/2)` |
| `TensorProductBasis.lean` | §3.1 `sec:polar_map` | `tpDomain`, `tpPairToFin`, `tpBasis`, nonnegativity, partition of unity, `ContDiffOn ℝ 1`, `LinearIndependent`, boundary derivatives |
| `PolarMaps.lean` | §3.1 `eq:rho`, `eq:theta`, `eq:degenMap`, `eq:degenEdge*`, `eq:C1-constraints*`, §3.2 `△` | `polarMap`, `topPolarMap`, `IsPolarC1Bottom`, `IsPolarC1Top`, equilateral `triBaryCoord` and disk enclosure |
| `PolarExtraction.lean` | §3.2 `eq:polarExtraction`, `eq:polarC1Extraction*`, `eq:polarControlPointExtraction` | `exchangeMat`, `polarBarE`, `polarTopBarE`, `polarSingleE`, `polarDoubleE`, `IsDtaMatrix`, coplanarity |
| `PolarExtension.lean` | §3.1–3.2 `IsRegularPolarMap` | Periodic $C^1$ extension, mixed partial calculus, pole MVT bounds, `polarImage`, `UniqueDiffOn`, local preimage $C^1$ |
| `PolarTopMap.lean` | §3.1.2 `sec:pole-double` | Top polar extension `topPolarMapExt`, top-pole MVT bounds, `IsRegularTopPolarMap`, `UniqueDiffOn` on `topPolarImage` |
| `PolarPushforwardCore.lean` | §3.1–3.2 | Unified `genPreimage`, `genPushforward`, pullback compatibility, away-from-pole `HasFDerivWithinAt` & continuity |
| `PolarPushforwardPole.lean` | §3.1–3.2 `eq:C1-constraints*`, Theorem 3.2 (`thm:polar_properties`) | At-pole `HasFDerivWithinAt` and derivative continuity via determinant cancellation, `contDiffOn_genPushforward` |
| `PolarPushforward.lean` | §3.1–3.2 | `polarPushforward`, `topPolarPushforward`, pullback equations, `contDiffOn_*Pushforward_of_isPolarC1*` |
| `PolarSplines.lean` | §3.2 Theorem 3.2 (`thm:polar_properties`), Corollary 3.4 (`col:polar_properties_pullback`), Corollary 3.6 (double-pole) | `polarSinglePushBasis`, `polarDoublePushBasis*`, `ContDiffOn ℝ 1` under regularity, 2D injective pole tangent planes |
| `PolarRefinement.lean` | §3.3 `sec:refinement-surfaces`, `eq:polarC1Extraction-inv`, `eq:ref-system-polar`, Remark 3.7 (`rmk:choice-D`) | `polarMBar`, `polarMBarInv`, repaired `polarDBar`, Errata #1 & #2 disproofs, `optimalPolarIndex`, `polarSingle_refinement`, `polarDouble_refinement` |
| `EllipsoidPolarMaps.lean` | §3.4 `eq:ellipsoid`, `eq:conic3-perturb`, `eq:matH-ellipsoid`, `eq:matE-ellipsoid` | `IsExactEllipsoid`, `perturbedCtrlPts3D`, radial/angular criteria `isRegularPolarMap_of_rad_ang`, extraction operators |
| `EllipsoidRadialReg.lean` | §3.4 | Piecewise derivative bridges and radial derivative lower bounds (`√2/6` and `1/3`) |
| `EllipsoidRegularity.lean` | §3.4 | `IsRegularPolarMap` and `IsRegularTopPolarMap` proofs for `(2,2)`, `(2,3)`, and `(3,3)` ellipsoids |
| `PolarErrata.lean` | §3.1 Remark 3.1 (`rmk:polar-local`), §3.2 Theorem 3.2 (`thm:polar_properties`) | Counterexample `err3SegS` (`erratum_polarMap_degenerate_ray`, `erratum_polarMap_det_zero_ray`, `erratum_polar_properties_needs_regularity`) |
| `Ellipsoids3D.lean` | §3.4 `ssec:ellipsoid22`, Example 3.8 (`ex:ellipsoid_22`), `ssec:ellipsoid23`, Example 3.9 (`ex:ellipsoid_23`), `ssec:ellipsoid33`, Example 3.10 (`ex:ellipsoid_33`), Table 1 (`tab:conic-sections`, 3D) | Exact ellipsoid identities, $C^1$ regularity & 2D pole tangent planes (exact and perturbed), NURBS extraction, sphere `(1,1,1)` and ellipsoid `(1,1/2,1/3)` examples |

## Verification

Built cleanly with zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) via:

- `lake build PaperLib.NumericalAnalysis.Approximation.NurbsSmoothness`
- `lake exe runLinter --no-build PaperLib.NumericalAnalysis.Approximation.NurbsSmoothness`
- `lake exe module-system Papers.arxiv_2012_03229 PaperLib.NumericalAnalysis.Approximation.NurbsSmoothness`
- `lake exe axioms --module Papers.arxiv_2012_03229` and `lake exe axioms --module PaperLib.NumericalAnalysis.Approximation.NurbsSmoothness`

## Formalization Notes

This section documents mathematical discrepancies identified in Hendrik Speleers and Deepesh
Toshniwal, *A general class of $C^1$ smooth rational splines: Application to construction of exact
ellipses and ellipsoids* (`arXiv:2012.03229v2`, initial version `2020-12-06`), referencing the
compiled LaTeX source bundle in `arXiv:2012.03229`. Each item below is a
repairable discrepancy with a formalized genuine-carrier counterexample, an exact repaired
statement, and verified downstream theorems under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Duplicate Row Index in Reduced Polar Right Inverse $\bar{\mathbf{D}}$ (`sections_2col_rev/conics_3d.tex:404`, `arXiv:2012.03229v2`)

- **Source statement**: In the definition of the sparse right inverse
  $\bar{\mathbf{D}} \in \mathbb{R}^{2n^s \times 3}$ of $\bar{\mathbf{E}}$ (Section 3.3), row
  $n^s + \kappa$ is written as
  $\bar{D}_{n^s+\kappa, j} := \bar{M}^{-1}_{2j}$ (duplicating row index $2$, i.e. 0-based row `1`,
  from $\bar{D}_{n^s+\iota, j} := \bar{M}^{-1}_{2j}$).
- **Why it fails**: Repeating the second row of $\bar{\mathbf{M}}^{-1}$ causes
  $\bar{\mathbf{D}}$ to have rank at most $2$, so $\bar{\mathbf{E}}\bar{\mathbf{D}}$ has rank at
  most $2$ and can never equal $\mathbf{I}_3$.
- **Counterexample (Lean)**: `Papers.arxiv_2012_03229.polarDBarBuggy` literally transcribes the
  source formula; `Papers.arxiv_2012_03229.erratum_polarDBar_buggy` proves
  `(polarBarE nS * polarDBarBuggy nS ι κ).rank ≤ 2` and `polarBarE nS * polarDBarBuggy nS ι κ ≠ 1`
  for all `nS` and `ι, κ : Fin nS`, and `Papers.arxiv_2012_03229.erratum_polarDBar_buggy_example`
  exhibits the concrete instance `nS = 4`, `ι = 1`, `κ = 0` where all standing hypotheses hold.
- **Sharp repair & downstream results**: `Papers.arxiv_2012_03229.polarDBar` assigns the third
  row $\bar{M}^{-1}_{3j}$ (0-based row `2`) at row $n^s + \kappa$. With this correction,
  `Papers.arxiv_2012_03229.polarBarE_mul_polarDBar`,
  `Papers.arxiv_2012_03229.polarSingleE_mul_polarSingleD`,
  `Papers.arxiv_2012_03229.polarDoubleE_mul_polarDoubleD`,
  `Papers.arxiv_2012_03229.polarSingle_refinement`, and
  `Papers.arxiv_2012_03229.polarDouble_refinement` hold unconditionally whenever
  $\sin(\theta_\kappa - \theta_\iota) \neq 0$ (`Papers/arxiv_2012_03229/PolarRefinement.lean`).

### 2. Missing Constant Factor $\sqrt{3}/18$ in $\det(\bar{\mathbf{M}})$ (`sections_2col_rev/conics_3d.tex:435`, Remark 3.7 / `rmk:choice-D`, `arXiv:2012.03229v2`)

- **Source statement**: Remark 3.7 (`rmk:choice-D`) writes
  $\det(\bar{\mathbf{M}}) = \sin(\theta_\kappa - \theta_\iota) \ge 0.86$ for the optimal choice
  $\iota = \kappa + \lfloor n^s/4 + 1/2 \rfloor$ (modulo $n^s$, $n^s \ge 3$).
- **Why it fails**: Because $\bar{\mathbf{M}} = \mathbf{T}_{\triangle} \mathbf{A}(\theta_\iota, \theta_\kappa)$
  where the equilateral triangle barycentric matrix `polarTriMat` has determinant $\sqrt{3}/18$, the
  exact determinant is
  $\det(\bar{\mathbf{M}}) = \frac{\sqrt{3}}{18}\sin(\theta_\kappa - \theta_\iota)$, which is always
  strictly below $0.1$ (hence $< 0.86$).
- **Counterexample (Lean)**: `Papers.arxiv_2012_03229.erratum_polarMBar_det_example` checks
  `nS = 4`, `κ = 0`, `ι = optimalPolarIndex 4 κ = 1`, proving
  `Real.sin (polarAngle 4 κ - polarAngle 4 ι) = 1 ≥ 0.86` while
  `(polarMBar 4 ι κ).det = Real.sqrt 3 / 18 < 1 / 10 < 0.86`.
- **Sharp repair & downstream results**: `Papers.arxiv_2012_03229.polarTriMat_det`,
  `Papers.arxiv_2012_03229.polarMBarOfAngles_det`,
  `Papers.arxiv_2012_03229.sqrt_three_div_two_le_sin_optimal`,
  `Papers.arxiv_2012_03229.sin_optimal_gt_point86` (`0.86 < sin (θ_κ - θ_ι)`), and
  `Papers.arxiv_2012_03229.polarMBar_optimal_det`
  (`1 / 12 ≤ (polarMBar nS (optimalPolarIndex nS κ) κ).det` and `0 < det` for all `3 ≤ nS`)
  prove that the optimal choice still guarantees non-singularity and uniform invertibility
  (`Papers/arxiv_2012_03229/PolarRefinement.lean`).

### 3. Unconditional Polar-Map Orientation and Pushforward Regularity (`sections_2col_rev/conics_3d.tex:157-159, 263-265`, Remark 3.1 / `rmk:polar-local` and Theorem 3.2 / `thm:polar_properties`, `arXiv:2012.03229v2`)

- **Source statement**: Remark 3.1 (`rmk:polar-local`, `conics_3d.tex:157-159`) states literally
  that the choices of $\theta_i, \rho_j, \hat{\theta}_i, \hat{\rho}_j$ ensure that the polar maps
  $F$ and $\hat{F}$ are orientation-preserving (with the surrounding Section 3.1 discussion
  assuming regularity and local injectivity of $F$ on the parameter domain); Theorem 3.2
  (`thm:polar_properties`, `conics_3d.tex:263-265`) states that the pushed-forward polar basis
  functions $N_l^{pol}$ on $\Omega^{pol}$ are well-defined and $C^1$ smooth without an explicit
  regularity assumption on $F$.
- **Why it fails**: Because the angular curve $C(s) = \sum_i B_i^s(s) (\cos \theta_i, \sin \theta_i)$
  depends on non-uniform rational weights across segments, $C(s_0)$ can vanish even when
  $n^s \ge 3$ and all $B_i^s$ are $C^1$ smooth. Along such a ray $s = s_0$,
  $F(s_0, t) = r(t) C(s_0) = (0, 0)$ collapses every $t$-coordinate to the origin with vanishing
  Jacobian determinant, violating orientation preservation, local injectivity, and single-valued
  pushforward well-definedness.
- **Counterexample (Lean)**: In `Papers/arxiv_2012_03229/PolarErrata.lean`,
  `Papers.arxiv_2012_03229.err3SegS` constructs $m = 3$ quadratic Bézier NURBS segments with
  weights $[1, 1/4, 1]$ on segment $0$ and $[1, 5/4, 1]$ on segments $1, 2$ (`err3SegS_isC1`,
  `etaTotal_err3SegS`, `err3SegS_mdbPeriodicBasis_half`). For any radial spline `segT`:
  - `Papers.arxiv_2012_03229.erratum_polarMap_degenerate_ray` proves
    `polarMap err3SegS segT _ (1/2, t) = 0` and `topPolarMap err3SegS segT _ (1/2, t) = 0` for all `t`.
  - `Papers.arxiv_2012_03229.erratum_polarMap_det_zero_ray` proves that both $t$-partial
    derivatives and the Jacobian determinants `polarDet` vanish along the entire ray $s = 1/2$,
    disproving Remark 3.1 (`rmk:polar-local`).
  - `Papers.arxiv_2012_03229.erratum_polarMap_not_regular` and
    `Papers.arxiv_2012_03229.erratum_polar_properties_needs_regularity` pair `err3SegS` with
    `ellipsoid22SegT` (satisfying all $C^1$ and dimension bounds), showing `(1/2, 0)` and `(1/2, 2)`
    both map to `0` while `polarSingleBasis ... l0` takes distinct values `1/3` and `0`, so no
    pushed-forward basis function $N_l^{pol}$ on `polarImage` can satisfy $N_l^{pol} \circ F = N_l$.
- **Sharp repair & downstream results**: Adding the explicit polar-map regularity predicates
  `IsRegularPolarMap` (`PolarExtension.lean`) and `IsRegularTopPolarMap` (`PolarTopMap.lean`)
  repairs Theorem 3.2 (`thm_polar_properties`), Corollary 3.4 (`col_polar_properties_pullback`),
  and Corollary 3.6 (`col_polarDouble_properties_pullback`) (`PolarSplines.lean`).
  `EllipsoidRegularity.lean` verifies both predicates (`isRegularPolarMap_ellipsoid{22,23,33}`,
  `isRegularTopPolarMap_ellipsoid{22,23,33}`) for all three exact ellipsoid configurations
  `(2,2)`, `(2,3)`, and `(3,3)`, completing the $C^1$ pushforward regularity proofs in
  `Ellipsoids3D.lean`.
