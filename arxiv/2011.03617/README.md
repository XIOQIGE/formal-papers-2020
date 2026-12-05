# A Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes

Lean 4 formalization of Herbert Edelsbrunner and Georg Osang, *"A Simple Algorithm for
Higher-order Delaunay Mosaics and Alpha Shapes"* (`arXiv:2011.03617`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external megatheorem axioms.

## Source & Attribution

- **Title**: *A Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes*
- **Author(s)**: Herbert Edelsbrunner, Georg Osang
- **Copyright**: Copyright (c) 2020 Herbert Edelsbrunner and Georg Osang
- **Source**: https://arxiv.org/abs/2011.03617 (`arXiv:2011.03617`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, propositions, lemmas, theorems, and algorithm
correctness results from `main.tex` (`arXiv:2011.03617`) on
canonical `Mathlib` and `PaperLib` Euclidean carriers (`EuclideanSpace ℝ (Fin d)`,
`EuclideanGeometry.Sphere`, `EuclideanSpace.InCrescentGeneralPosition`, `LocallyFinite`, and
`convexHull`):

- **Section 2 (Definitions)**: Order-$k$ Voronoi tessellations, rhomboid tilings $\mathrm{Rho}(A)$,
  tangent hyperplane arrangements $\mathrm{Arr}(A)$, and **Proposition 1 (`prop:RhomboidTiling`)**.
- **Section 3 (Combinatorial Properties)**: Aurenhammer's Laguerre power-diagram equivalence,
  **Lemma 2 (`lem:xinxon`)**, **Lemma 3 (`lem:identify_generation`)**, **Lemma 4 (`lem:pbad`)**,
  and **Theorem 5 (`thm:orderk-vertices`)**.
- **Section 4 (Algorithm)**: Functional state-machine formalization and exactness proofs for
  **Algorithm 1 (`alg:okdel2`)** (both as written for $d \ge 2, 1 \le k < \#A$, and repaired for
  all $d \ge 1, 1 \le k \le \#A$).
- **Section 5 (Experimental Results, `sec:experimental`, `main.tex:785-1038`)**: Consists solely
  of empirical timing/memory plots and implementation benchmarks; it contains no mathematical
  theorems to formalize.
- **Section 6 (Order-$k$ Alpha Shapes, `sec:alphashapes`, `main.tex:1042-1193`)**:
  Existence and uniqueness of $S_{\min}(\rho)$, **Lemma 6 (`lem:rhomboid_radius`)**, the
  **Unlabeled Interval-Vertex Lemma**, and the **Section 6 Interval Algorithm** (including the
  barycentric circumsphere sign identity, KKT optimality characterization, and decreasing-dimension
  upper-bound invariance).

Four boundary-case and scaling clarifications identified during formalization are documented in
`## Formalization Notes` below, each accompanied by compiling counterexamples and sharp repairs
under standard Lean axioms.

## Module Structure

- `Papers/arxiv_2011_03617.lean`: Top-level re-export umbrella.
- `Papers/arxiv_2011_03617/Defs.lean`: Core definitions and semantic API lemmas.
- `Papers/arxiv_2011_03617/RhomboidTiling.lean`: Proposition 1 (Parts 1 & 2) and sphere–arrangement
  duality.
- `Papers/arxiv_2011_03617/Combinatorial.lean`: Lemmas 2, 3, 4, and the rhomboid form of Theorem 5.
- `Papers/arxiv_2011_03617/VertexTheorem.lean`: The $d$-cell form of Theorem 5 via Minkowski gauge
  and pointed recession-cone connectedness, plus boundary counterexamples.
- `Papers/arxiv_2011_03617/PowerDiagram.lean`: Aurenhammer's power-diagram equivalence for
  barycentric weighted Voronoi cells.
- `Papers/arxiv_2011_03617/Algorithm.lean`: Weighted Delaunay triangulation specification,
  first-generation filtering, and Algorithm 1 (`alg:okdel2`) exactness and boundary counterexamples.
- `Papers/arxiv_2011_03617/AlphaShapes.lean`: Existence/uniqueness of $S_{\min}(\rho)$, Lemma 6,
  mixed-scaling counterexample, and the Unlabeled Interval-Vertex Lemma.
- `Papers/arxiv_2011_03617/IntervalAlgorithm.lean`: Barycentric circumsphere sign identity, KKT
  characterization, Section 6 interval algorithm exactness, decreasing-dimension upper-bound
  invariance, and right-triangle counterexample.
- `Papers/arxiv_2011_03617/Witnesses.lean`: Concrete non-degenerate unconditional joint-hypothesis
  witnesses on `witnessConfig4 = {(0, 0), (4, 0), (2, 3), (2, 1)} ⊂ ℝ²`.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2011_03617.*`) | Notes |
| :--- | :--- | :--- |
| Section 2 defs (`L308-378`) | `IsLocallyFinite`, `InGeneralPosition`, `orderVoronoiDomain`, `Rhomboid`, `Rhomboid.geom`, `Rhomboid.sliceVertices`, `IsOrderKVertex`, `IsOrderKDCell` | Canonical `Mathlib` & `PaperLib` carriers |
| Proposition 1, Part 1 (`prop:RhomboidTiling`, `L379-384`) | `isRealizedBySphere_iff_arrOpenCell_nonempty`, `Rhomboid.isFace_iff_arrCell_subset`, `Rhomboid.card_faces_eq_three_pow`, `Rhomboid.finrank_geom_add_finrank_arrCell` | Order-reversing duality, $3^{\dim \rho}$ faces, dimension duality |
| Proposition 1, Part 2 (`prop:RhomboidTiling`, `L384-387`) | `Rhomboid.geom_inter_depthHyperplane_eq`, `Rhomboid.card_sliceVertices`, `rhomboidEmbedVertex_fst_eq_smul_barycenter`, `Rhomboid.mem_sliceVertices_iff_mem_orderVoronoiDomain`, `fst_image_arrCell_chamber_eq_orderVoronoiDomain` | Hypersimplex slicing, $k$-scaling, exact duality with $\mathrm{Vor}_k(A)$ |
| Aurenhammer power diagram (`L448-458, 722-727`) | `powerDist_barycenter_eq`, `exists_isOrderKVertex_mem_orderVoronoiDomain`, `weightedVoronoiCell_barycenter_eq_orderVoronoiDomain` | Holds for all locally finite $A$ and $1 \le k \le \#A$ |
| Lemma 2 (`lem:xinxon`, `L488-514`) | `lem_xinxon`, `Rhomboid.inter_sliceVertices_eq`, `Rhomboid.biUnion_sliceVertices_sdiff_eq` | Sharp repair + counterexamples for $g \in \{0, \#A_{\mathrm{on}}\}$ (Note 1) |
| Lemma 3 (`lem:identify_generation`, `L541-558`) | `lem_identify_generation`, `isFirstGenDCell_iff_card_inter_eq` | Both rhomboid-level and cell-level equivalences |
| Lemma 4 (`lem:pbad`, `L617-634`) | `every_hyperplane_isLid_depth_one`, `lem_pbad` | Proved for all locally finite $A$ without general position |
| Theorem 5 (`thm:orderk-vertices`, `L642-665`) | `exists_twoRhomboid_of_isOrderKVertex`, `Rhomboid.exists_topRhomboid_isFace`, `thm_orderk_vertices_rhomboid`, `thm_orderk_vertices_dCell` | Sharp repairs + counterexamples for $d = 1$ and $k = \#A$ (Note 2) |
| Algorithm 1 (`alg:okdel2`, `L700-748`) | `IsWeightedDelaunayTriangulation`, `filter_firstGen_eq_firstGenDCells`, `algOkDel2`, `algOkDel2_correct`, `algOkDel2Repaired`, `algOkDel2Repaired_correct` | Exact as written for $d \ge 2, 1 \le k < \#A$; repaired for all $d \ge 1, 1 \le k \le \#A$ (Note 2) |
| Lemma 6 (`lem:rhomboid_radius`, `L1096-1119`) | `exists_isSmallestConstrainedSphere`, `unique_isSmallestConstrainedSphere`, `lem_rhomboid_radius`, `halfSqRadiusFun_eq_sqRadiusFun` | Both consistent scalings + mixed-scaling counterexample (Note 3) |
| Unlabeled Lemma (`L1145-1172`) | `isRealizingSphere_of_isRadiusUpperBound`, `minSphere_eq_circumsphere_of_isRadiusUpperBound`, `lem_interval_vertex` | Circumsphere identity and constant-radius interval `[v, ρ]` |
| Section 6 Interval Algorithm (`L1174-1193`) | `two_mul_norm_sq_circumcenter_sub_eq`, `isSmallestConstrainedSphere_circumsphere_iff`, `intervalAlgorithm_correct`, `topRhomboid_isRadiusUpperBound`, `isRadiusUpperBound_of_not_in_higher_interval` | Exact under circumcenter general position + right-triangle counterexample (Note 4) |
| Joint non-vacuity witnesses | `witnessConfig4`, `inGeneralPosition_witnessConfig4`, `joint_witness_all_headlines` | Unconditional non-degenerate `4`-point planar witness |

## Formalization Notes

1. **Non-trivial slice condition in Lemma 2 (`lem:xinxon`, `main.tex:488-514`, `arXiv:2011.03617`)**:
   The stated recovery formulas $A_{\mathrm{in}}(\rho) = \bigcap V(\sigma)$ and
   $A_{\mathrm{on}}(\rho) = \bigcup V(\sigma) \setminus A_{\mathrm{in}}(\rho)$ hold for every
   non-trivial slice ($1 \le g < \#A_{\mathrm{on}}(\rho)$, in particular for every $d$-cell slice
   used in Algorithm 1) as well as for $0$-rhomboids ($A_{\mathrm{on}}(\rho) = \emptyset$), as
   proved in `Papers.arxiv_2011_03617.lem_xinxon`. At the two degenerate vertex slices of a
   positive-dimensional rhomboid ($g = 0$ and $g = \#A_{\mathrm{on}}(\rho)$), the formulas do not
   recover $A_{\mathrm{on}}(\rho)$ and $A_{\mathrm{in}}(\rho)$, respectively: on
   $A = \{0, 2\} \subset \mathbb{R}^1$ with $\rho = (\emptyset, \{0, 2\})$,
   `Papers.arxiv_2011_03617.counterexample_lem_xinxon_gen_zero` shows
   $\bigcup V_0(\rho) \setminus A_{\mathrm{in}}(\rho) = \emptyset \ne A_{\mathrm{on}}(\rho)$, and
   `Papers.arxiv_2011_03617.counterexample_lem_xinxon_gen_top` shows
   $\bigcap V_2(\rho) = \{0, 2\} \ne \emptyset = A_{\mathrm{in}}(\rho)$.

2. **Dimension and top-order boundary conditions in Theorem 5 (`thm:orderk-vertices`, `main.tex:642-665`) and Algorithm 1 (`alg:okdel2`, `main.tex:737`, `arXiv:2011.03617`)**:
   The literal wording of Theorem 5 states that for $k \ge 2$, every vertex $Q$ of $\mathrm{Del}_k(A)$
   is a vertex of some $d$-cell of generation $g \ge 2$. When $d = 1$ (no $1$-cell has generation
   $g \ge 2$, since generation $2$ of a $2$-rhomboid is a $0$-cell) or when $k = \#A$ (so
   $A \setminus Q = \emptyset$ and $\mathrm{Del}_{\#A}(A)$ consists solely of the vertex $A$ with
   no $d$-cells), no such $d$-cell exists. This is witnessed by
   `Papers.arxiv_2011_03617.counterexample_orderk_vertices_dim_one` ($A = \{0, 1, 2\} \subset \mathbb{R}^1, k = 2$)
   and `Papers.arxiv_2011_03617.counterexample_orderk_vertices_eq_card`
   ($A = \mathrm{crescentWitness3} \subset \mathbb{R}^2, k = 3$), and for Algorithm 1's loop
   `for g from 2 to d` by `Papers.arxiv_2011_03617.counterexample_algOkDel2_dim_one` and
   `Papers.arxiv_2011_03617.counterexample_algOkDel2_eq_card`. Two complementary sharp repairs
   are proved:
   - For $d \ge 2$, $\#A \ge d + 1$ in general position, and $A \setminus Q \ne \emptyset$
     ($1 \le k < \#A$ for finite $A$), the $d$-cell statement holds verbatim
     (`Papers.arxiv_2011_03617.thm_orderk_vertices_dCell`) and literal Algorithm 1 is exact
     (`Papers.arxiv_2011_03617.algOkDel2_correct`).
   - For all $d \ge 1$, $\#A \ge d + 1$ in general position, and all $1 \le k \le \#A$, every
     order-$k$ vertex ($k \ge 2$) belongs to a $(d+1)$-rhomboid at generation $2 \le g \le d + 1$
     (`Papers.arxiv_2011_03617.thm_orderk_vertices_rhomboid`), and additionally inserting the
     generation-$(d+1)$ vertex $A_{\mathrm{in}}(\rho) \cup A_{\mathrm{on}}(\rho)$ into
     $V(\mathrm{Del}_{j+d}(A))$ makes Algorithm 1 exact in all dimensions and orders
     (`Papers.arxiv_2011_03617.algOkDel2Repaired_correct`).

3. **Paraboloid normalization consistency in Lemma 6 (`lem:rhomboid_radius`, `main.tex:582-585, 1081-1119`, `arXiv:2011.03617`)**:
   Section 3 defines tangent hyperplanes $f_a(x) = 2\langle x, a\rangle - \|a\|^2$ tangent to the
   paraboloid $z = \|x\|^2$, whereas Section 6 switches to the half-scaled paraboloid
   $P_t(x) = \frac{1}{2}(\|x\|^2 - t)$ from `[EdOs18]` (tangent to $h_a(x) = \langle x, a\rangle - \frac{1}{2}\|a\|^2$).
   Under either consistent normalization (with downward drops $t \ge 0$), Lemma 6 holds identically
   (`Papers.arxiv_2011_03617.lem_rhomboid_radius` and
   `Papers.arxiv_2011_03617.halfSqRadiusFun_eq_sqRadiusFun`). Mixing Section 3's arrangement
   cells directly with Section 6's half-scaled paraboloid gives the wrong value, as witnessed by
   `Papers.arxiv_2011_03617.counterexample_lem_rhomboid_radius_mixed_scaling` on
   $A = \{1, 3\} \subset \mathbb{R}^1$ ($t = -2 \ne 1 = r(S_{\min}(\rho))^2$).

4. **Circumcenter general position in the Section 6 Interval Algorithm (`main.tex:1174-1193`, `arXiv:2011.03617`)**:
   The interval algorithm classifies each $a \in A_{\mathrm{on}}(\rho)$ as strictly outside or
   strictly inside $S_a = \mathrm{circumsphere}(A_{\mathrm{on}}(\rho) \setminus \{a\})$. By
   `Papers.arxiv_2011_03617.two_mul_norm_sq_circumcenter_sub_eq`, $a \in S_a$ occurs iff the
   barycentric coordinate $\lambda_a$ of the circumcenter of $A_{\mathrm{on}}(\rho)$ vanishes.
   Without excluding $\lambda_a = 0$, a right triangle $A = \{(0, 0), (2, 0), (0, 2)\} \subset \mathbb{R}^2$
   satisfies affine and spherical general position yet yields two distinct lower-bound vertices
   with the same smallest constrained sphere and radius
   (`Papers.arxiv_2011_03617.counterexample_right_triangle_nonunique_interval_vertex`). Under
   circumcenter general position ($\forall a \in A_{\mathrm{on}}(\rho),\, a \notin S_a$), the
   algorithm uniquely identifies the exact constant-radius interval $[v, \rho]$
   (`Papers.arxiv_2011_03617.intervalAlgorithm_correct`).
