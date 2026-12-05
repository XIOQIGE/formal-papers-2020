# Robotic Following of Flexible Extended Objects: Relevant Technical Facts on the Kinematics of a Moving Continuum

Lean 4 formalization of A. S. Matveev and V. V. Magerkin, *"Robotic Following of Flexible Extended Objects: Relevant Technical Facts on the Kinematics of a Moving Continuum"* (`arXiv:2012.13240v1`).

## Formalization Notes

### 1. Missing Spatial-Density Factor $\rho = \|\nabla F\|$ in Equation (3.28) (Section 3, Theorem 3.3)

- **Location**: `tech.tex` (`arXiv:2012.13240v1`), Section 3, Theorem 3.3, equation (3.28) (lines 1163–1165).
- **Note**: The theorem statement prints
  $$\ddot{f} = v \langle N, \boldsymbol{u}\rangle - \mathbf{II}[\mathscr{V}; \mathscr{V}] + 2[\vec{\omega}, \mathscr{V}, N] - \alpha + \dot{f}^\rho \Big[\dot{f}^\rho n_\rho - 2\langle \nabla\!\!\nabla \rho, \mathscr{V}\rangle + 2 g_\rho \Big],$$
  which omits the multiplicative spatial-density factor $\rho = \|\nabla F(\boldsymbol{r}(t), t)\|$ on the right-hand side. In the proof immediately following (`tech.tex`, lines 1226–1237), the authors compute $\ddot{f}/\rho$ and obtain the right-hand side above for $\ddot{f}/\rho$, so the true identity is $\ddot{f} = \rho (\dots)$.
- **Formalization & Counterexample**:
  - Amended statement proved in `Papers.arxiv_2012_13240.thm_veloc_ddot2_repaired` and `Papers.arxiv_2012_13240.thm_veloc` (`Papers/arxiv-2012.13240/Section2/IsosurfaceKinematics.lean`).
  - Explicit counterexample proved in `Papers.arxiv_2012_13240.counterexample_ddot2_unscaled` (`Papers/arxiv-2012.13240/Section2/IsosurfaceKinematics.lean`): taking the linear field $F(\boldsymbol{q}, t) = 2\langle \boldsymbol{q}, \boldsymbol{e}_2\rangle$ (so $\rho = 2 \neq 1$, $N = \boldsymbol{e}_2$, $\lambda = \alpha = g_\rho = n_\rho = 0$, $\vec{\omega} = 0$, $\nabla\!\!\nabla\rho = 0$, $\mathbf{II} = 0$), vertical unit vector $\boldsymbol{h} = \boldsymbol{e}_0$, and circular unit-speed trajectory $\boldsymbol{r}(t) = \sin t\,\boldsymbol{e}_0 + (1 - \cos t)\,\boldsymbol{e}_2$ ($v = 1$, $\boldsymbol{e}(t) = \cos t\,\boldsymbol{e}_0 + \sin t\,\boldsymbol{e}_2$, $\boldsymbol{u}(t) = -\sin t\,\boldsymbol{e}_0 + \cos t\,\boldsymbol{e}_2$) on $\mathbb{R}^3 \times \mathbb{R}$, all hypotheses of Theorem 3.3 hold everywhere, while at $t = 0$ we have $\ddot{f}(0) = 2$ whereas the unscaled right-hand side of equation (3.28) evaluates to $1 \neq 2$.

## Source & Attribution

- **Title**: *Robotic Following of Flexible Extended Objects: Relevant Technical Facts on the Kinematics of a Moving Continuum*
- **Author(s)**: A. S. Matveev, V. V. Magerkin
- **Copyright**: Copyright © 2020 A. S. Matveev, V. V. Magerkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13240 (`arXiv:2012.13240v1`); arXiv cs.RO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, and theorem across Sections 2, 3, and 4 of `tech.tex` (`arXiv:2012.13240v1`, lines 135–1344) is formalized in `namespace Papers.arxiv_2012_13240` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Statement discrepancy repaired**: In Section 3 (Theorem 3.3, equation (3.28), `tech.tex` line 1163), the printed expression for the second time derivative $\ddot{f}$ of the field along a robot trajectory omits the leading spatial-density factor $\rho = \|\nabla F\|$ that appears in the proof (`tech.tex` line 1226, where $\ddot{f}/\rho$ is computed). We prove the corrected formula $\ddot{f} = \rho(\dots)$ (`thm_veloc_ddot2_repaired`) and formalize an explicit counterexample (`counterexample_ddot2_unscaled`) showing that the unscaled formula fails whenever $\rho \neq 1$; see `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv-2012.13240.lean`](Papers/arxiv_2012_13240/): Umbrella module importing all eight formalization leaves.
- **Section 2 — Moving Planar Curves**:
  - [`Section1/CurveDefs.lean`](Papers/arxiv_2012_13240/Section1/CurveDefs.lean): Lagrangian moving Jordan curve system (Assumption 2.1), derivative bounds (Assumption 2.2), signed and unsigned distance, nearest-point projection, orientation-normalized Frenet–Serret frame and curvature, angular velocity/acceleration (equations (2.5)–(2.6)), stretch rate (equation (2.7)), operational zone (equation (2.3)), focal condition (Assumption 2.3), and a breathing-circle witness (`breathingCircleSystem`).
  - [`Section1/CurveProjection.lean`](Papers/arxiv_2012_13240/Section1/CurveProjection.lean): Joint continuity of unsigned and signed distances (Theorem 2.1(i)), continuity of nearest-point projection on unique-nearest-point loci (Theorem 2.1(ii)), local $C^2$ parameter lifting via the implicit function theorem (Theorem 2.1(iii)), and $C^2$ regularity on operational zones.
  - [`Section1/CurveKinematics.lean`](Papers/arxiv_2012_13240/Section1/CurveKinematics.lean): Time derivative of curve projection (equation (2.14)), arc-length stretch rate (equation (2.15)), curvature rate (equation (2.16)), normal velocity evolution (equation (2.17)), and stretch/angular-velocity formulas (Theorem 2.2, equation (2.18)).
  - [`Section1/RobotKinematics.lean`](Papers/arxiv_2012_13240/Section1/RobotKinematics.lean): Local $W^{2,1}_{\mathrm{loc}}$ regularity and kinematics of the projected point (Theorem 2.3, equations (2.24)–(2.27)) and robot velocity/acceleration decomposition in the moving Frenet frame (Theorem 2.4, equations (2.29)–(2.33)).
  - [`Section1/ArcLength.lean`](Papers/arxiv_2012_13240/Section1/ArcLength.lean): First and second time derivatives of the signed arc length between two robots' projections (Theorem 2.5, equations (2.38)–(2.40)) and a two-robot operational-zone witness.
- **Section 3 — Time-Varying 3D Isosurfaces**:
  - [`Section2/IsosurfaceDefs.lean`](Papers/arxiv_2012_13240/Section2/IsosurfaceDefs.lean): Euclidean 3-space cross/triple-product calculus, working zone (equation (3.2)), non-singular $C^2$ field assumption (Assumption 3.1), surge-speed robot kinematics (equation (3.1)), moving horizontal/normal frame, nearest-intersection maps via the implicit function theorem, and field kinematic invariants (Theorem 3.1, equations (3.12)–(3.14)).
  - [`Section2/IsosurfaceKinematics.lean`](Papers/arxiv_2012_13240/Section2/IsosurfaceKinematics.lean): Spatial derivatives of front velocity and unit normal (Theorem 3.2, equations (3.17)–(3.19)), robot kinematic formulas relative to moving isosurfaces (Theorem 3.3, equations (3.22)–(3.27)), repaired $\ddot{f}$ identity (`thm_veloc_ddot2_repaired`), and counterexample (`counterexample_ddot2_unscaled`).
- **Section 4 — Filippov Comparison for Discontinuous ODEs**:
  - [`Section3/DiscontinuousComparison.lean`](Papers/arxiv_2012_13240/Section3/DiscontinuousComparison.lean): One-sided limits and sliding threshold assumption (Assumption 4.1), Filippov differential inclusions (equations (4.1)–(4.3)), forward-trapping half-axes (Lemma 4.1), sliding-mode persistence, and the four-case Filippov comparison theorem (Theorem 4.1) with a concrete sliding witness.
