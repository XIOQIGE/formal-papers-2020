# Interpretable Image Clustering via Diffeomorphism-Aware $K$-Means

Lean 4 formalization of the mathematical theory of **Deformation-Invariant $K$-Means (DI $K$-Means)**
from `arXiv:2012.09743v1`.

## Formalization Notes

The notes below record minor statement and display-formula discrepancies observed while formalizing the
compiled LaTeX source (`cvpr.tex` and `appendix.tex`) of `arXiv:2012.09743v1` (*Interpretable Image
Clustering via Diffeomorphism-Aware $K$-Means*, Romain Cosentino, Randall Balestriero, Yanis
Bahroun, Anirvan Sengupta, Richard Baraniuk, and Behnaam Aazhang).

### 1. Unit-Sphere Centroid Update, Nonvanishing Aligned Mean, and Lagrangian Cross-Term Sign

- **Source location**: `cvpr.tex`, lines 452–461 (Section 3.2, Proposition 1, Eq. (4)),
  lines 465–479 (Algorithm 1), and `appendix.tex`, lines 42–59 (Section 7.2, Proof of Proposition 1, Eq. (7)),
  in `arXiv:2012.09743v1`.
- **Note**:
  1. Under the unit-norm constraint $\|\mu_k\|_2 = 1$ of Eq. (2) (`cvpr.tex:362, 452`,
     `appendix.tex:46`), the proportionality relation
     $$\mu_k^\star \propto \frac{1}{|C_k|} \sum_{i : x_i \in C_k} \mathrm{TPS}_\ell(x_i; \nu_{i,k}^\star)$$
     in Proposition 1, Eq. (4) uniquely characterizes the unit-sphere minimizer only
     when the aligned cluster mean $\bar{m}_k = \frac{1}{|C_k|} \sum_{i : x_i \in C_k} \mathrm{TPS}_\ell(x_i; \nu_{i,k}^\star)$
     is nonzero and the proportionality factor is strictly positive ($c = \|\bar{m}_k\|_2^{-1} > 0$).
     When $\bar{m}_k \ne 0$, the antipodal unit vector $-\|\bar{m}_k\|_2^{-1} \bar{m}_k$ also
     satisfies $\mu \propto \bar{m}_k$ ($c < 0$) and lies on the unit sphere, yet maximizes rather
     than minimizes the within-cluster distortion. When $\bar{m}_k = 0$, $\bar{m}_k$ is infeasible
     on the unit sphere and every unit vector achieves the same objective value, so the minimizer
     is not unique. (Algorithm 1 in `cvpr.tex:465-479` outputs the unnormalized Euclidean average
     $\bar{m}_k$ directly.)
  2. In the Lagrangian gradient calculation in the proof (`appendix.tex:55-57`), the cross-term is
     printed with a plus sign,
     $$2(|C_k| + \lambda)\mu_k + 2 \sum_{i : x_i \in C_k} \mathrm{TPS}_\ell(x_i, \nu^\star),$$
     rather than the minus sign $- 2 \sum_{i : x_i \in C_k} \mathrm{TPS}_\ell(x_i, \nu^\star)$
     obtained from differentiating $\|\mathrm{TPS}_\ell(x_i, \nu^\star) - \mu_k\|_2^2$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2012_09743.tps_centroid_errata_witnesses` (on $2 \times 2$ images under
    `tpsFlatTransform` for any invertible source landmark grid `ν_s`, including the $4$-landmark
    `squareGridLandmarks`), as well as
    `Papers.arxiv_2012_09743.errata_lagrangian_grad_sign_counterexample`,
    `Papers.arxiv_2012_09743.errata_negative_proportionality_maximizes`, and
    `Papers.arxiv_2012_09743.errata_zero_aligned_mean_nonunique_on_sphere`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2012_09743.sphericalAlignedCentroid_optimality`,
    `Papers.arxiv_2012_09743.tps_sphericalAlignedCentroid_optimality`, and
    `Papers.arxiv_2012_09743.eq_sphericalAlignedCentroid_of_isMinOn_deformationSqDist`
    (unit-sphere existence, positive proportionality, and uniqueness under $\bar{m}_k \ne 0$);
  - `Papers.arxiv_2012_09743.alignedClusterObjective_eq_mean_iff` (unconstrained Algorithm 1
    mean optimality);
  - `Papers.arxiv_2012_09743.hasFDerivAt_centroidLagrangian` (exact Fréchet derivative).

### 2. Zero-Distance Characterization and Non-Group Orbit Asymmetry of the TPS Similarity

- **Source location**: `appendix.tex`, lines 13–35 (Section 7.1, Proposition 2 and item 2), in
  `arXiv:2012.09743v1`.
- **Note**: Item 2 (`appendix.tex:34`) writes
  $$\min_{\nu \in \mathbb{R}^{2\ell}} \|\mathrm{TPS}_\ell(x, \nu) - \mu\| = 0 \iff \exists \nu \in \mathbb{R}^{2\ell},\; x = \mathrm{TPS}_\ell(x, \nu) \iff x \sim_{\mathrm{TPS}_\ell} \mu$$
  (printing $x$ rather than $\mu$ on the left-hand side of $x = \mathrm{TPS}_\ell(x, \nu)$) and
  treats $\sim_{\mathrm{TPS}_\ell}$ as a symmetric orbit equivalence relation. Over an unbounded
  parameter space, vanishing of the infimum characterizes membership in the topological closure
  $\mu \in \overline{\mathcal{O}(x)}$ rather than attainment in $\mathcal{O}(x)$ unless the orbit
  is closed or the landmark domain is compact. Furthermore, because TPS coordinate maps combined
  with bilinear grid resampling do not form a group, the orbit membership relation
  $\mu \in \mathcal{O}(x)$ is not symmetric: on $2 \times 2$ images with non-collinear landmarks,
  a nonzero image $x_1$ can be mapped exactly onto the zero image $x_0$ by an off-grid affine
  translation ($x_0 \in \mathcal{O}(x_1)$ and $d(x_1, x_0) = 0$), whereas $x_1 \notin \mathcal{O}(x_0)$
  and $d(x_0, x_1) = 1$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2012_09743.tpsDist_nonSeparation_and_asymmetry` (valid for any invertible
    source grid, including the $4$-landmark `squareGridLandmarks` via
    `isUnit_tpsSaddleMatrix_dist_and_planarL1Dist_squareGridLandmarks`) and
    `Papers.arxiv_2012_09743.tpsDist_nonSeparation_and_asymmetry_stdTriangle`,
  - `Papers.arxiv_2012_09743.exists_deformationDist_zero_notMem_orbit` and
    `Papers.arxiv_2012_09743.exists_nonGroup_orbit_not_symm`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2012_09743.tpsDist_isPremetric_and_eq_zero_iff`,
    `Papers.arxiv_2012_09743.tpsDist_isPremetric_squareGridLandmarks`,
    `Papers.arxiv_2012_09743.tpsDist_isPremetric_stdTriangleLandmarks`,
    `Papers.arxiv_2012_09743.deformationDist_eq_zero_iff_mem_closure`,
    `Papers.arxiv_2012_09743.deformationDist_eq_zero_iff_mem_orbit_of_isClosed`, and
    `Papers.arxiv_2012_09743.exists_isMinOn_tpsSqDist`.

### 3. Bilinear Interpolation Display Formula Exponents

- **Source location**: `appendix.tex`, lines 228–235 (Section 10, unnumbered bilinear
  interpolation display), in `arXiv:2012.09743v1`.
- **Note**: Under the single-argument Kronecker delta $\delta(z) = [z = 0]$ used in the
  displayed resampling formula for $\Gamma[(u_k', v_l'), x_1]$ (`appendix.tex:230-235`), the
  factors
  $$(u_k' - \lfloor u_k' \rfloor)^{\delta(t)} (v_l' - \lfloor v_l' \rfloor)^{\delta(h)} (1 - (v_l' - \lfloor v_l' \rfloor))^{\delta(t-1)} (1 - (u_k' - \lfloor u_k' \rfloor))^{\delta(h-1)}$$
  pair $(1 - \Delta v)$ with the horizontal offset $t$ and $(1 - \Delta u)$ with the vertical
  offset $h$ and swap $\delta(t) = 1 - t$ with $\delta(t-1) = t$ relative to nodal grid
  interpolation. On $2 \times 2$ images, this literal Kronecker-delta formula
  (`paperLiteralBilinearInterp`) evaluates to $91/100 \ne 1$ on the constant-$1$ image at
  $(u', v') = (3/2, 6/5) \in [1, 2]^2$ and to $0 \ne 1$ on the basis image $e_{(0,0)}$ at its own
  grid node $(1, 1)$, whereas standard bilinear corner weighting
  $\Delta u^t \Delta v^h (1 - \Delta u)^{1-t} (1 - \Delta v)^{1-h}$ (`bilinearInterp`) preserves
  constant images on $[1, W] \times [1, H]$ and reproduces all nodal pixel intensities.
- **Counterexample in Lean**:
  - `Papers.arxiv_2012_09743.paperLiteralBilinearInterp_const_ne_one`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2012_09743.bilinearInterp`,
    `Papers.arxiv_2012_09743.sum_bilinearCornerWeight`,
    `Papers.arxiv_2012_09743.bilinearInterp_pixelCoord`, and
    `Papers.arxiv_2012_09743.bilinearInterp_const`.

## Source & Attribution

- **Title**: *Interpretable Image Clustering via Diffeomorphism-Aware K-Means*
- **Author(s)**: Romain Cosentino, Randall Balestriero, Yanis Bahroun, Anirvan Sengupta, Richard Baraniuk, Behnaam Aazhang
- **Copyright**: Copyright © 2020 Romain Cosentino, Randall Balestriero, Yanis Bahroun, Anirvan Sengupta, Richard Baraniuk, Behnaam Aazhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.09743 (`arXiv:2012.09743v1`); arXiv cs.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, proofs, Thin-Plate Spline (TPS) interpolation and
bilinear image-resampling equations, quasipseudosemimetric and diffeomorphism-invariance analyses,
spherical and unconstrained Fréchet centroid updates, alternating-minimization Lloyd descent
guarantees, computational complexity bounds, and permutation-invariant clustering-accuracy
characterizations in `arXiv:2012.09743v1` (`cvpr.tex` and `appendix.tex`) are formalized inside
`namespace Papers.arxiv_2012_09743` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no open-conjecture
hypotheses.

Empirical benchmark evaluations, neural-network baseline architectures, hyperparameter sweep grids,
dataset accuracy tables, and t-SNE / centroid visualizations (`cvpr.tex` Secs. 4.2–5 and
`appendix.tex` Secs. 8–9, 11–12) are experimental studies outside the formal mathematical scope.
Minor statement and display-formula refinements (unit-sphere centroid non-degeneracy, positive
proportionality, Lagrangian gradient sign, TPS orbit closure and non-group asymmetry, and swapped
complement exponents in the displayed bilinear interpolation formula) are documented with concrete
counterexamples in `## Formalization Notes`, while non-collinear source landmark unisolvence for
$\mathcal{L}^{-1}$ (`isUnit_tpsSaddleMatrix_dist_iff_isPolyUnisolventOn` and
`not_isUnit_tpsSaddleMatrix_of_collinear`) is formalized in `Papers.arxiv_2012_09743.ThinPlateSpline`.

## Section-to-Module Mapping

| Source section (`arXiv:2012.09743v1`) | Lean module | Key formalized declarations |
|:--- |:--- |:--- |
| `cvpr.tex` Sec. 2.1 — Transformation groups $\mathrm{Aff}(\mathbb{R}^2)$ ($6$ parameters), $\mathrm{Diff}(\mathbb{R}^2)$, and nonlinearity of coordinate shifts in image space | `Papers.arxiv_2012_09743.DIKMeans`, `Papers.arxiv_2012_09743.SimilarityInvariance` | `PlanarDiffeo`, `PlanarAffine`, `planarAffineLinearEquiv`, `finrank_planarAffineMap`, `imageCoordShift`, `not_isLinear_imageCoordShift` |
| `cvpr.tex` Sec. 2.2 (Eq. (1)) & `appendix.tex` Sec. 10 (Eqs. (9)–(12) and bilinear display) — Thin-Plate Spline variational objective, radial basis profile $U(r) = r^2\log(r^2)$, saddle-point system $\mathcal{L}$, exact interpolation, affine reproduction, $\ell = 4$ non-affine bending, and bilinear resampling $\Gamma$ | `Papers.arxiv_2012_09743.ThinPlateSpline`, `Papers.arxiv_2012_09743.DIKMeans` | `tpsProfile`, `tpsProfile_eq_two_mul_polyharmonicProfile`, `planarL1Dist`, `tpsBendingEnergy`, `tpsRegularizedObjective`, `isMinOn_tpsRegularizedObjective_affine`, `tpsSaddleMatrix`, `tpsCoordMap`, `tpsCoordMap_landmark`, `tpsCoordMap_affine_eq`, `isUnit_tpsSaddleMatrix_dist_iff_isPolyUnisolventOn`, `tpsCoordMap_dist_eq_polyharmonicInterpolant`, `squareGridLandmarks`, `squareShearLandmarks`, `isUnit_tpsSaddleMatrix_dist_and_planarL1Dist_squareGridLandmarks`, `nonAffine_tpsCoordMap_squareGridLandmarks`, `bilinearInterp`, `bilinearInterp_pixelCoord`, `bilinearInterp_const`, `tpsTransform`, `tpsFlatTransform` |
| `cvpr.tex` Sec. 3.1 (Eqs. (2)–(3)) — DI $K$-means partition distortion objective, unit-sphere centroids, and nearest-centroid Voronoi assignment | `Papers.arxiv_2012_09743.SimilarityInvariance`, `Papers.arxiv_2012_09743.CentroidClustering`, `Papers.arxiv_2012_09743.DIKMeans` | `IsUnitSphereCentroids`, `deformationSqDist`, `diPartitionDistortion`, `diPartitionDistortion_voronoiCluster_le`, `tpsSqDist`, `tpsSqDist_def` |
| `cvpr.tex` Sec. 3.2 (Proposition 1, Eq. (4), Algorithms 1 & 2) & `appendix.tex` Sec. 7.2 (Eq. (7)) — Unconstrained and spherical Fréchet centroid updates, Lagrangian derivative, envelope optimality, and alternating Lloyd descent | `Papers.arxiv_2012_09743.CentroidClustering`, `Papers.arxiv_2012_09743.DIKMeans` | `alignedClusterMean`, `alignedClusterObjective_eq_mean_add`, `alignedClusterObjective_eq_mean_iff`, `hasFDerivAt_centroidLagrangian`, `sphericalAlignedCentroid`, `sphericalAlignedCentroid_optimality`, `eq_sphericalAlignedCentroid_of_isMinOn_deformationSqDist`, `tps_sphericalAlignedCentroid_optimality`, `diUnconstrainedStep`, `diSphericalStep`, `antitone_diJointDistortion_unconstrained_iterate`, `antitone_diJointDistortion_spherical_iterate`, `tps_antitone_diJointDistortion_spherical_iterate`, `tps_diKMeans_squareGrid_witness`, `tps_diKMeans_squareGrid_dist_and_planarL1Dist_witness` |
| `cvpr.tex` Sec. 3.3 (`cvpr.tex:516-525`) — Parameter space dimension $2\ell N K$ and $(\ell + 3)$-block single-pair / precomputed / full-epoch time complexity $O(NK(\ell^3 + \ell n))$ | `Papers.arxiv_2012_09743.CentroidClustering` | `diModelParamCount`, `finrank_tpsFlatParamTable`, `finrank_tpsLandmarkTable`, `card_tpsSaddleIndex`, `tpsSingleEvalCost`, `tpsSingleEvalCost_eq_card`, `tpsPrecomputedEvalCost`, `diEpochCost`, `diPrecomputedEpochCost`, `tpsPrecomputedEvalCost_and_diEpochCost_le`, `isBigO_tps_and_diEpochCost` |
| `cvpr.tex` Sec. 4.1 (Eq. (5)) — Permutation-invariant clustering accuracy and Hungarian maximum-weight bipartite assignment | `Papers.arxiv_2012_09743.CentroidClustering` | `confusionCount`, `clusteringAccuracy`, `clusteringAccuracy_comp_left`, `clusteringAccuracy_comp_right`, `clusteringAccuracy_eq_one_iff`, `clusteringAccuracy_eq_one_iff_clusterFiber_eq`, `exists_optimal_hungarian_clusteringAccuracy` |
| `appendix.tex` Sec. 7.1 (Proposition 2, Definition 1, Eq. (6)) — TPS orbit $\mathcal{O}(x)$, quasipseudosemimetric / premetric properties, asymmetry, three-orbit triangle-inequality failure, and Jacobian-normalized $L^2(\mathbb{R}^2)$ symmetrization | `Papers.arxiv_2012_09743.SimilarityInvariance`, `Papers.arxiv_2012_09743.DIKMeans` | `deformationOrbit`, `tpsOrbit`, `deformationDist`, `tpsDist`, `isPremetric_deformationDist`, `tpsDist_isPremetric_and_eq_zero_iff`, `tpsDist_isPremetric_squareGridLandmarks`, `tpsDist_nonSeparation_and_asymmetry`, `tpsDist_threeOrbit_triangle_failure`, `orbitDist_triangle_of_mem_orbit_all`, `orbitDist_triangle_of_mem_orbit_first_third`, `orbitDist_triangle_of_mem_orbit_left`, `exists_orbitDist_asymmetric`, `exists_orbitDist_triangle_failure`, `jacobianNormalizedL2`, `isometry_jacobianNormalizedL2`, `isPseudometric_jacobianNormalizedOrbitDist` |
| `appendix.tex` Sec. 7.3 (Definition 2, Eq. (8), Proposition 3) — Group-action invariance of $\inf_{g \in G} \|g \star x - \mu\|$ and minimizer shift for $\mathrm{Diff}(\mathbb{R}^2)$ and $\mathrm{Aff}(\mathbb{R}^2)$ | `Papers.arxiv_2012_09743.SimilarityInvariance` | `IsActionInvariantSimilarity`, `orbitDist`, `isActionInvariant_orbitDist`, `isActionInvariant_orbitSqDist`, `isMinOn_orbitDist_shift`, `planarDiffeoSampleDist`, `planarAffineSampleDist`, `isActionInvariant_planarDiffeoSampleDist`, `isActionInvariant_planarAffineSampleDist`, `isActionInvariant_planarDiffeoOrbitDist`, `isActionInvariant_planarAffineOrbitDist` |
