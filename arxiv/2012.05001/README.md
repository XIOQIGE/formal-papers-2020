# Dual Perspective Method for Solving the Point in a Polygon Problem

Lean 4 formalization of *Dual perspective method for solving the point in a polygon problem*
by Karim M. Ali and Amr Guaily (`arXiv:2012.05001`), proved strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *Dual perspective method for solving the point in a polygon problem*
- **Author(s)**: Karim M. Ali, Amr Guaily
- **Copyright**: Copyright © 2020 Karim M. Ali, Amr Guaily (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05001 (`arXiv:2012.05001`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algebraic criteria, geometric theorems,
exact test-case analyses, and slender-polygon analyses in `arXiv:2012.05001`. Section 4's
empirical FORTRAN timing measurements and log-log plots are experimental benchmarks rather than
mathematical theorems; Equation (7) (`eqn:time`) defining the averaged single-query runtime is
formalized.

All polygon, Jordan-curve, winding-number, and number-theoretic objects reuse canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Polygon ℂ n`, `TauCeti.SimplePolygon ℝ ℂ`,
`TauCeti.IsJordanCurve`, `TauCeti.Contour.jordanSign`, `TauCeti.jordanInside`,
`TauCeti.jordanOutside`, `TauCeti.Green.triangleDet`, and `Mathlib.NumberTheory.Niven`).

### Module Structure

- `Papers/arxiv_2012_05001/Defs.lean`:
  - Planar vector operations (`vec2`, `crossZ`, `dot2`), edge midpoint `edgeMidpoint`, outward
    normal `outwardNormal`, Equation (1) (`vertexCross`), Equation (2) (`sideScalar`) with
    midpoint independence (`sideScalar_eq_sub_start`, `sideScalar_eq_sub_end`).
  - Table 1 (`tab:class`, `main.tex:80-120`) counterclockwise exterior angle `exteriorAngle` and
    exact 7-case algebraic correspondence (`crossZ_pos_iff_exteriorAngle`,
    `crossZ_neg_iff_exteriorAngle`, `exteriorAngle_eq_pi_iff`, `exteriorAngle_cases_table1`).
  - Algorithm 1 (`alg:algAll`, `main.tex:387-444`): `edgePerspective`, `combinePerspectives`,
    `dualPerspectiveAt`, linear-scan `closestVertexIndex` (`isClosestVertex_closestVertexIndex`),
    and `dualPerspectiveMethod`, together with exact algebraic characterizations
    (`dualPerspectiveAt_on_parent_edges` — checking `onEdge` before dismissed-edge fallback so
    points on either parent edge at straight-angle vertices return `onPolygon` —
    `not_both_dismissed_of_isClosestVertex`, and `dualPerspectiveAt_cases_of_not_pos_ray`).
- `Papers/arxiv_2012_05001/JordanCorrectness.lean`:
  - Absolute continuity and Jordan orientation sign `±1` for canonical boundary parametrizations
    of arbitrary `TauCeti.SimplePolygon ℝ ℂ` (`absolutelyContinuousOnInterval_boundaryParam`,
    `jordanSign_boundaryParam_eq_one_or_neg_one`), plus normal-crossing identification via
    `TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan`
    (`eventually_mem_jordanInside_and_jordanOutside_of_edgeInterior`).
  - **Edge-interior visibility soundness** (`edgeNormal_correct_of_visible`) and **global
    Jordan-curve soundness of Algorithm 1 under visibility**
    (`dualPerspectiveAt_correct_of_visible`, `dualPerspectiveMethod_correct_of_visible`) for all
    positively oriented simple polygons (convex and non-convex).
  - **Globally exact last-intersection repair** (`repairedDualPerspective`,
    `repairedDualPerspective_correct`) valid for every positively oriented simple polygon and every
    point $p \in \mathbb{C}$.
- `Papers/arxiv_2012_05001/TestSquare.lean`:
  - **Section 3 test square (`fig:cases` (a), `main.tex:156, 168`)**: `testSquare`,
    `testSquare_positivelyOriented`, `mem_testSquare_jordanInside_iff`, and global exactness of
    unmodified Algorithm 1 for every point $p \in \mathbb{C}$
    (`testSquare_dualPerspectiveMethod_exact`).
- `Papers/arxiv_2012_05001/GridIntersections.lean`:
  - **Niven's theorem for `Real.tan`** (`niven_tan`, `niven_tan_four_mul_int`, `tan_rat_pi_iff`)
    derived from `Mathlib.NumberTheory.Niven`.
  - **Section 3 circular-sectors grid intersections** (Equations (3)–(6), `main.tex:183-204`):
    `alpha_eq_of_grid_and_seg`, `nine_dvd_of_rational_on_sector_line`,
    `sector_ray_meets_annulus_grid_iff`, and `sector_line_eq_tan_iff`.
  - **Section 4 timing average identity** (Equation (7), `main.tex:211`): `singleQueryTime_eq_sum`.
- `Papers/arxiv_2012_05001/SlenderCounterexamples.lean`:
  - Slender convex triangle counterexample to unguarded Algorithm 1
    (`obtuseTriangle_algorithm1_misclassifies`).
  - Acute/right convex non-crossing theorem (`no_slender_crossing_of_acute_or_right_convex`,
    `mem_jordanInside_of_acute_or_right_closest_vertex`).
  - 9-vertex simple-polygon counterexample to Section 5 Remedy 2 (`remedy2_misclassifies`).
- `Papers/arxiv_2012_05001.lean`: top-level re-export module.

## Formalization Notes

All statements below refer to `main.tex` (`arXiv:2012.05001`) and
are accompanied by compiling theorems proved under standard Lean axioms.

1. **Section 5 Remedy 2 (`main.tex:378`) and sharp globally-exact repair**:
   When the segment $[v_c, p]$ from the closest vertex $v_c$ intersects a polygon edge $e$, Section
   5 proposes updating the anchor vertex to the closer endpoint of the edge whose intersection with
   $[v_c, p]$ is closest to $p$ and resuming Algorithm 1 normally. On a non-convex simple polygon,
   the updated vertex's segment to $p$ can still be obstructed by another edge, causing
   misclassification. `Papers.arxiv_2012_05001.remedy2_misclassifies` gives an explicit
   9-vertex positively oriented simple polygon (`remedy2Poly`) and interior point $p = (100, 10)
   \in \mathrm{jordanInside}(\partial P)$ with unique closest vertex $v_3 = (100, -10)$, unique
   segment-boundary intersection $(100, 0)$ on $e_0 = [(0,0), (1000,0)]$, and strictly closer
   endpoint $v_0 = (0, 0)$, where `remedy2ClassifyAtEdge` outputs `.outside`. The sharp one-pass
   repair `Papers.arxiv_2012_05001.repairedDualPerspective` uses the last boundary intersection
   $f$ along $[v_c, p]$ directly (applying edge perspective when $f$ lies in an edge interior and
   `dualPerspectiveAt` when $f$ is a vertex) and is proved globally exact for every positively
   oriented simple polygon and every $p \in \mathbb{C}$ in
   `Papers.arxiv_2012_05001.repairedDualPerspective_correct`.

2. **Section 5 angle regime for slender-polygon failure (`main.tex:374`)**:
   Unguarded Algorithm 1 can indeed fail when $[v_c, p]$ crosses another polygon edge — even for a
   slender convex obtuse triangle (`Papers.arxiv_2012_05001.obtuseTriangle_algorithm1_misclassifies`,
   where $\pi < \psi < 3\pi/2$). However, the text on `main.tex:374` identifies the failing case as
   $\psi > 3\pi/2$ in Table 1 (acute convex interior angle $< \pi/2$, $c < 0$,
   $\mathbf{A}_1 \cdot \mathbf{A}_2 > 0$) with both parent edges classifying $p$ as inside. By a
   circle-chord argument (`Papers.arxiv_2012_05001.no_slender_crossing_of_acute_or_right_convex`),
   no edge of a simple polygon can cross $(v_c, p)$ under those hypotheses whenever
   $\psi \ge 3\pi/2$, so $p$ is necessarily in `jordanInside`
   (`Papers.arxiv_2012_05001.mem_jordanInside_of_acute_or_right_closest_vertex`). Slender
   misclassification of an exterior point as interior occurs instead at obtuse convex
   ($\pi < \psi < 3\pi/2$) or reflex ($\psi < \pi$) closest vertices.

3. **Section 3 tangent rationality remark and coordinate singularities (`main.tex:196-201`)**:
   In summarizing Calcut's theorem (`main.tex:199`), $\tan(k\pi/r)$ is also rational when $r = 1$
   ($\tan(k\pi) = 0$; `Papers.arxiv_2012_05001.tan_pi_div_one_rational`), and undefined when
   $r = 2$ with $k$ odd ($\cos(k\pi/2) = 0$). Likewise, Equation (5) divides by $\tan 0 = 0$ on the
   horizontal rays $\gamma \in \{0, 4\}$, and Equations (4) and (6) evaluate $\tan(\pm \pi/2)$ on
   the vertical rays $\gamma \in \{2, 6\}$. Using the singularity-free polar equation
   $x \sin(\beta\pi/36) = y \cos(\beta\pi/36)$,
   `Papers.arxiv_2012_05001.sector_ray_meets_annulus_grid_iff` proves that a five-degree ray
   $\theta = \beta\pi/36$ ($\beta \in \{0, \dots, 71\}$) meets the $201 \times 201$ annulus grid if
   and only if $\beta = 9\gamma$ ($\gamma \in \{0, \dots, 7\}$), agreeing with Equation (6) on all
   non-vertical rays (`Papers.arxiv_2012_05001.sector_line_eq_tan_iff`).
