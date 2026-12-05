# Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System (`arXiv:2011.06143v1`)

Lean 4 formalization of the mathematical theory, numerical scheme, weak local residual (WLR) a posteriori error estimator, and benchmark initial-boundary setups from:

> Yekaterina Epshteyn and Thuong Nguyen, *"Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System"*, `arXiv:2011.06143v1` (`arXiv:2011.06143v1`, submitted November 11, 2020).

## Formalization Notes

Source: Yekaterina Epshteyn and Thuong Nguyen, *"Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System"*, `arXiv:2011.06143v1` (`arXiv:2011.06143v1`, submitted November 11, 2020; compiled source `paper_Epshteyn_Nguyen.tex`).

Below we record four minor typographical and boundary-clipping discrepancies encountered when formalizing the compiled manuscript under standard Lean axioms, together with their mechanized counterexamples on genuine triangular-grid shallow-water carriers and their corresponding adjusted formulations in `namespace Papers.arxiv_2011_06143`.

### 1. Unclipped Draining Time-Step Ratio on Fully Flooded Cells (Section 2, lines 682–687)

- **Compiled source statement**: Immediately after defining the cell draining ratio
  $$\Delta t_j^{\mathrm{drain}} := \frac{|T_j|\,\bar{h}_j^n}{\sum_{k=1}^3 \max(0, H^{(1)}_{jk})}$$
  (lines 682–684), line 686 states: *"Notice that, for fully flooded cells $\Delta t_j^{\mathrm{drain}} = \Delta t$, while for dry cells $\Delta t_j^{\mathrm{drain}} = 0$."*
- **Note**: The displayed quotient is independent of the reference step $\Delta t$. On a strictly wet, fully flooded triangle with positive net outflow $\sum_{k=1}^3 \max(0, H^{(1)}_{jk}) > 0$ and any $\Delta t > 0$ satisfying the strict CFL condition `(2.8)`, the quotient is strictly larger than $\Delta t$ rather than equal to $\Delta t$.
- **Mechanized counterexample**: `Papers.arxiv_2011_06143.erratum1_drainingStepRatio_gt_dt_counterexample` (`Papers/arxiv_2011_06143/CentralUpwindScheme.lean`) exhibits the unit right triangle with uniform strictly wet flow ($g = 1$, $B = 0$, $h = 1$, $u = 1$, $v = 0$) and $\Delta t = 1/100$ satisfying `SatisfiesCellCFL`, positive `cellOutflow`, and `dt < drainingStepRatio`.
- **Formalization**: Under the CFL condition `(2.8)` on any fully flooded cell with affine nonnegative midpoint depths, $\Delta t \le \Delta t_j^{\mathrm{drain}}$ holds universally, so the edge-clipped step `(2.9)` satisfies $\min(\Delta t, \Delta t_j^{\mathrm{drain}}) = \Delta t$; see `Papers.arxiv_2011_06143.dt_le_drainingStepRatio_of_cfl`, `Papers.arxiv_2011_06143.min_dt_drainingStepRatio_eq_dt_of_cfl`, and `Papers.arxiv_2011_06143.drainingStep_eq_dt_of_cfl` (`Papers/arxiv_2011_06143/CentralUpwindScheme.lean`).

### 2. Time-Index Superscript in Case 2 Coarsening Projection (Section 3.2, lines 992–1001)

- **Compiled source statement**: After evolving cell averages from $t^n$ to $\bar{\bm{U}}^{n+1}$ at $t^{n+1}$ (lines 979–983), Case 2 (lines 992–1001) writes the conservative coarsening average on $T_j^{n+1, \mathcal{M}_{n+1}}$ as
  $$\bar{U}_j^{n+1} = \frac{1}{|T_j^{n+1,\mathcal{M}_{n+1}}|} \sum_{s=1}^S \bar{U}_{j_s}^n |T_{j_s}^{n,\mathcal{M}_n}|$$
  with superscript $n$ rather than $n+1$ on the right-hand side.
- **Note**: Weighting the pre-evolution averages $\bar{U}_{j_s}^n$ instead of the evolved averages $\bar{U}_{j_s}^{n+1}$ does not conserve the evolved cell integral $\sum_{s=1}^S |T_{j_s}^{n,\mathcal{M}_n}| \bar{U}_{j_s}^{n+1}$ whenever the net flux into the coarsened patch over $[t^n, t^{n+1}]$ is nonzero.
- **Mechanized counterexamples**: `Papers.arxiv_2011_06143.erratum2_coarsen_oldTime_violates_conservation_evolved` (and `Papers.arxiv_2011_06143.erratum2_coarsen_oldTime_violates_conservation` in `Papers/arxiv_2011_06143/AdaptiveTimeEvolution.lean`) evolves wet states $\bar{U}_{j_s}^n = (1, 0, 0)^\top$ (`0 < waterDepth`) on a 1-to-4 midpoint refinement `regularChild T` via `adaptiveSSPRK2Step` and `adaptiveEulerStage` with `centralUpwindFlux`, `drainingStep`, `edgeDrainingStep`, and `wellBalancedSource` under a strictly CFL-admissible positive local time step `dt_l > 0` (`SatisfiesCellCFL`) with nonzero boundary mass inflow, proving `triArea T • projectCoarsen T (regularChild T) U_n ≠ ∑ s : Fin 4, triArea (regularChild T s) • U_np1 s`.
- **Formalization**: Using the evolved averages $\bar{U}_{j_s}^{n+1}$ (`projectCoarsen`) conserves total mass and momentum, preserves water-depth nonnegativity, and preserves lake-at-rest states; see `Papers.arxiv_2011_06143.projectCoarsen_conserves`, `Papers.arxiv_2011_06143.projectCoarsen_depth_nonneg`, and `Papers.arxiv_2011_06143.projectCoarsen_const` (`Papers/arxiv_2011_06143/AdaptiveTimeEvolution.lean`).

### 3. Nonnegative vs. Positive Integer in Cell-Level Assignment `(3.1)` (Section 3.3, lines 1043–1058)

- **Compiled source statement**: Section 3.3 groups cells into levels $l = 0, 1, \dots, L$ (line 1043) and defines the reference time step on the coarsest level $l = 0$ (line 1058), while line 1047 specifies that a cell belongs to level $l$ *"if $l$ is the smallest positive integer satisfying"* `(3.1)`,
  $$2^l \ge \frac{\max_j (\min_k r_{jk})}{\min_k r_{jk}}.$$
- **Note**: Restricting $l$ to positive integers ($l \ge 1$) assigns even the coarsest cells (where the altitude ratio is $1 = 2^0$) to level $l = 1$ and leaves level $l = 0$ empty on every nonempty mesh.
- **Mechanized counterexamples**: `Papers.arxiv_2011_06143.erratum3_positiveCellLevel_ne_zero`, `Papers.arxiv_2011_06143.erratum3_coarsest_cell_gets_level_one`, and `Papers.arxiv_2011_06143.erratum3_mesh_level_zero_empty` (`Papers/arxiv_2011_06143/AdaptiveTimeEvolution.lean`).
- **Formalization**: Defining $l \in \mathbb{N}$ as the smallest nonnegative integer satisfying `(3.1)` (`cellLevel r_max r_j := Nat.clog 2 ⌈r_max / r_j⌉₊`) places all coarsest cells at $l = 0$ and establishes the local CFL bound on every level $l \ge 0$; see `Papers.arxiv_2011_06143.cellLevel_le_iff`, `Papers.arxiv_2011_06143.cellLevel_eq_zero_iff`, and `Papers.arxiv_2011_06143.localTimeStep_satisfiesCellCFL` (`Papers/arxiv_2011_06143/AdaptiveTimeEvolution.lean`).

### 4. Final-Substep Clipping for Local Time-Step Synchronization `(3.4)` (Section 3.3, lines 1079–1090)

- **Compiled source statement**: Lines 1079–1086 assume an integer substep count $\mathcal{P}_l$ on each level $l \ge 1$ such that $[t^n, t^{n+1}] = \bigcup_{p=0}^{\mathcal{P}_l - 1} [t_l^{n,p}, t_l^{n,p+1}]$ with $t_l^{n,0} = t^n$, $t_l^{n, \mathcal{P}_l} = t^{n+1}$, and $t_l^{n,p+1} - t_l^{n,p} = \Delta t_l^{n,p}$ given by `(3.4)`,
  $$\Delta t_l^{n,p} = \frac{2^{-l} \Delta t}{\max(\mu_l^{n,p}, 1)}.$$
- **Note**: While $\mathcal{P}_l = 2^l$ synchronizes at $t^{n+1}$ whenever $\mu_l^{n,p} \le 1$ for all $p$ (`sum_localTimeStep_eq_dt_of_le_one`), an intermediate wave-speed increase $\mu_l^{n,p} > 1$ followed by $\mu_l^{n,p'} \le 1$ yields fractional step sums that step strictly across $t^{n+1}$ unless the final substep is capped at the remaining interval $t^{n+1} - t_l^{n,p}$.
- **Mechanized counterexamples**: `Papers.arxiv_2011_06143.erratum4_unclipped_localTimeStep_no_sync` and `Papers.arxiv_2011_06143.erratum4_unclipped_localTimeStep_no_sync_evolved` (`Papers/arxiv_2011_06143/AdaptiveTimeEvolution.lean`) show on level $l = 1$ with $\mu_1^{n,0} = 2$ and $\mu_1^{n,p} = 1$ ($p \ge 1$) that cumulative unclipped steps jump from $\frac{3}{4}\Delta t$ to $\frac{5}{4}\Delta t$, so no $P \in \mathbb{N}$ equals $\Delta t$.
- **Formalization**: Capping each substep at $\min(\Delta t_l^{n,p}, t^{n+1} - t_l^{n,p})$ (`clippedLocalTimeStep`, `clippedTimeGrid`) preserves `SatisfiesCellCFL` on every substep and guarantees finite-step synchronization $t_l^{n, P} = t^{n+1}$ whenever $\mu_l^{n,p}$ is uniformly bounded above; see `Papers.arxiv_2011_06143.clippedLocalTimeStep_satisfiesCellCFL` and `Papers.arxiv_2011_06143.clippedTimeGrid_sync_exists` (`Papers/arxiv_2011_06143/AdaptiveTimeEvolution.lean`).

## Source & Attribution

- **Title**: *Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System*
- **Author(s)**: Yekaterina Epshteyn, Thuong Nguyen
- **Copyright**: Copyright © 2020 Yekaterina Epshteyn, Thuong Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06143 (`arXiv:2011.06143v1`, `arXiv:2011.06143v1`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems live in `namespace Papers.arxiv_2011_06143` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

- **Formalized mathematical content**:
  - **Sections 1 & 2 (Continuous 2-D Saint-Venant PDE & Eigenstructure)**: Conservative `(h, u, v)` and equilibrium `(w = h + B, hu, hv)` balance systems, equivalence on strictly wet states, lake-at-rest hydrostatic steady states, Fréchet directional flux Jacobian $J_{jk}$, characteristic polynomial factorization, linear independence of right eigenvectors, and real hyperbolic wave speeds $\lambda_\pm = u_n \pm \sqrt{g h}$.
  - **Sections 2 & 3.2 (Unstructured Triangular Grids & Refinement)**: Geometry on `Affine.Triangle ℝ Vec2` (areas, barycenters, edge lengths/midpoints, outward unit normals with closed-loop identity $\sum_k \ell_{jk} \bm{n}_{jk} = \bm{0}$, altitudes), 2-D Lebesgue measure and affine quadrature on `T.closedInterior`, $3 \times 3$-determinant piecewise linear bottom topography $\widetilde{B}$ and conforming edge continuity, 1-to-4 midpoint `regularChild` refinement, 1-to-2 hanging-node `bisectChild` bisection, and 1-to-3 `wetDryChild` interface refinement together with its small-altitude and obtuse-angle degeneration theorem (Fig. 3.5).
  - **Section 2 (Semi-Discrete Central-Upwind Scheme & Draining Time Step)**: Piecewise linear and wet/dry water-surface reconstructions `(2.4)`–`(2.6)`, one-sided propagation speeds `(2.7)`, central-upwind flux `(2.3)` and Remark 2.1 small-speed fallback, edge skew-symmetry and discrete global conservation, CFL condition `(2.8)`, draining time steps `(2.9)` with forward-Euler water-depth nonnegativity, and well-balanced geometric source quadrature `(2.10)`–`(2.11)` preserving lake-at-rest steady states.
  - **Sections 3.1–3.3 (Adaptive Time Evolution & Conservative Remeshing)**: Altitude-ratio cell levels `(3.1)`, reference and local time steps `(3.2)`–`(3.4)` with proof of the local CFL condition on every cell level and clipped finite-step synchronization, adaptive second-order SSPRK2 `(3.5a)`–`(3.5b)` connected to `heunStep` (`heunTableau_isOrderTwo`) with water-depth nonnegativity and lake-at-rest preservation, Remark 3.1 inter-level linear time interpolation, and Cases 1–3 conservative cell-average projections across coarsening and refinement.
  - **Sections 3.4 & 4.3 (Weak Mass Conservation, Manning Friction & WLR Error Estimator)**: Weak integral mass conservation `(3.6)` and classical-to-weak soundness via the compactly supported divergence theorem, Manning bottom-friction momentum equations with mechanical energy dissipation, temporal and spatial hat test functions `(3.7)`–`(3.10)`, exact space-time Bochner integral derivation of the closed-form WLR indicator `(3.12) = (3.13)`, cell indicator `(3.14)` and tolerance `(3.15)` via `FiniteElement.maxIndicator` and `FiniteElement.globalThresholdMark`, lake-at-rest and closed-star steady-flow vanishing, jump sensitivity, and multi-level WLR vs. surface-gradient flagging.
  - **Section 4 (Benchmark Configurations & End-to-End Synthesis)**: Uniform `2 × N × N` rectangular triangulations `rectUniformTriMesh`, velocity desingularization, Examples 1–3 bottom topographies and initial states (submerged humps, wet/dry island shoreline, and three-obstacle dam break), and end-to-end joint instantiation on a non-degenerate mesh.
- **Empirical boundary**: Floating-point numerical time-marching plots and experimental $L^1$-error / $\mathcal{R}_{\mathrm{CPU}}$ timing tables in Section 4 (`Tables 4.1–4.5`, `Figures 4.2–4.18`) are empirical simulation outputs rather than mathematical theorems; the analytical benchmark configurations and discrete structural invariants they test are formalized in `NumericalBenchmarks.lean`.
- **Statement discrepancies**: Four minor typographical and boundary-clipping notes in Sections 2, 3.2, and 3.3 are documented with mechanized counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2011_06143/SaintVenantSystem.lean` | Conservative and equilibrium 2-D Saint-Venant systems `(1.1)` & `(2.1)`, lake-at-rest steady states, Fréchet directional flux Jacobian $J_{jk}$, and hyperbolic eigenstructure `(2.7)`. |
| `Papers/arxiv_2011_06143/WeakMassAndManning.lean` | Weak integral mass conservation `(3.6)` with classical-to-weak soundness, plus Manning bottom-friction shallow-water system and mechanical energy dissipation (Section 4.3). |
| `Papers/arxiv_2011_06143/TriangularGrid.lean` | Planar triangle geometry on `Affine.Triangle ℝ Vec2`, outward normals, altitudes, 2-D Lebesgue affine quadrature, determinant topography $\widetilde{B}$, and 1-to-4 / 1-to-2 / 1-to-3 adaptive refinement primitives (Sections 2 & 3.2). |
| `Papers/arxiv_2011_06143/CentralUpwindScheme.lean` | Wet/dry surface reconstruction `(2.4)`–`(2.6)`, one-sided speeds `(2.7)`, central-upwind flux `(2.3)` & Remark 2.1 fallback, CFL `(2.8)` & draining step `(2.9)` positivity, and well-balanced source quadrature `(2.10)`–`(2.11)`. |
| `Papers/arxiv_2011_06143/AdaptiveTimeEvolution.lean` | Cell levels `(3.1)`, reference/local time steps `(3.2)`–`(3.4)` & local CFL, adaptive SSPRK2 `(3.5a)`–`(3.5b)` bridged to `heunStep`, Remark 3.1 time interpolation, and Cases 1–3 conservative mesh projections. |
| `Papers/arxiv_2011_06143/ErrorEstimator.lean` | Temporal/spatial hat functions `(3.7)`–`(3.10)`, space-time Bochner integral proof of `(3.12) = (3.13)`, cell indicator `(3.14)` & tolerance `(3.15)`, closed-star steady vanishing, and multi-level marking. |
| `Papers/arxiv_2011_06143/NumericalBenchmarks.lean` | Uniform `2 × N × N` rectangular triangulations, velocity desingularization, Examples 1–3 topographies & initial conditions, and end-to-end joint instantiation. |
| `Papers/arxiv_2011_06143.lean` | Root umbrella re-exporting all seven modules of the formalization. |
