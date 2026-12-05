# Farthest Sampling Segmentation of Triangulated Surfaces (`arXiv:2012.00478v1`)

Lean 4 formalization of the mathematical definitions, constructions, propositions, lemmas, remarks,
and segmentation evaluation metrics from **Victoria Hernández-Mederos, Dimas Martínez-Morera,
Jorge Estrada-Sarlabous, and Valia Guerra-Ones**, *"Farthest sampling segmentation of triangulated
surfaces"* (`arXiv:2012.00478v1`).

## Source & Attribution

- **Title**: *Farthest sampling segmentation of triangulated surfaces*
- **Authors**: Victoria Hernández-Mederos, Dimas Martínez-Morera (Dimas Martínez), Jorge Estrada-Sarlabous, Valia Guerra-Ones
- **Copyright**: Copyright © 2020 Victoria Hernández-Mederos, Dimas Martínez-Morera, Jorge Estrada-Sarlabous, Valia Guerra-Ones (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2012.00478 (`arXiv:2012.00478v1`, submitted 2020-12-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0 International license (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2012_00478.lean` and `Papers/arxiv_2012_00478/*.lean`) and companion documentation (`Papers/arxiv_2012_00478/README.md`) constitute an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2012.00478v1`. Mathematical definitions, statements, and proofs have been translated and structured in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, equation, proposition, lemma, and remark in `arXiv:2012.00478v1`
is formalized inside `namespace Papers.arxiv_2012_00478` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture hypotheses:

- **Section 2 (Distance and affinity matrices)**: 3D geometrically embedded triangulated surfaces
  (`TriangulatedSurface` in `EuclideanSpace ℝ (Fin 3)` with injective face vertex triples, unit
  normals orthogonal to face edges, face barycenters, and derived shared-edge `dualGraph`),
  concrete 4-face regular tetrahedron instantiation (`tetrahedronSurface`) bridged to
  `DiscreteConformal.tetrahedronSurface`, pairwise local face distances (`angularFaceDist`,
  `barycenterFaceDist`, intrinsic two-triangle geodesic distance `sharedEdgeGeodesicDist`,
  `sdfFaceDist`, and `productFaceDist`), $\varepsilon$-regularized positive dual-graph edge
  weights (`regDualWeight`), shortest-path distance matrix $D = (d_{ij})$ (`dualDistMatrix`) via
  `SimpleGraph.weightedDist` with metric space axioms and shortest-path attainment, mean-distance
  scale $\sigma = \frac{1}{n^2}\sum_{i,j} d_{ij}$ (`meanDistSigma`), Gaussian kernel affinity
  matrix $W_{ij} = e^{-d_{ij}/(2\sigma^2)}$ (`fullAffinityMatrix`), diagonal degree matrix
  $M = \mathrm{diag}(m_{ii})$ (`affinityDegreeMatrix`), and normalized affinity matrices $M^{-1}W$
  (`nonsymmNormAffinity`) and $Q = M^{-1/2}WM^{-1/2}$ (`symmNormAffinity`).
- **Section 3 (Low dimensional embeddings for clustering)**: Spectral rank-$k$ approximation
  $E^k = \widetilde{U}^k (\widetilde{U}^k)^T = U^k (U^k)^+ W$ (`spectralApprox`),
  Mirsky–Eckart–Young Frobenius best rank-$k$ approximation over `X : Matrix n (Fin k) ℝ`
  (`frobenius_norm_sub_spectralApprox_topEigen_eq_truncatedSVD`), block-permuted affinity matrix
  $W_P = P W P^T = \begin{bmatrix} A & B \\ B^T & C \end{bmatrix}$ (`permutedMatrix`), Nyström
  approximated eigenvectors $N^k = \begin{bmatrix} U_A \\ B^T U_A \Lambda_A^{-1} \end{bmatrix}$
  (`nystromApproxEigen`), Nyström permuted approximation
  $\widetilde{W}_P = N^k \Lambda_A (N^k)^T = \begin{bmatrix} A & B \\ B^T & B^T A^{-1} B \end{bmatrix}$
  (`nystromPermApprox`) bridged to `Matrix.nystromApprox`, **Proposition 1** proving the
  orthogonal range-projector equality $(W^k)(W^k)^+ = (P^T N^k)(P^T N^k)^+$
  (`proposition1_nystrom_projector_eq`), **Remark 1** proving $H^k = W^k (W^k)^+ W = F^k$
  (`sampleColProj_eq_nystromProj`), and statistical leverage scores
  $\pi_j = \frac{1}{k}\sum_{i=1}^k (v_i^j)^2$ (`normalizedLeverageScore`) with probability
  normalization $\sum_{j=1}^n \pi_j = 1$, descending-order top-$k$ column selection
  (`topLeverageCols`), and leverage column projection $G^k = C^k (C^k)^+ W$ (`leverageProj`).
- **Section 4 (Farthest sampling mesh segmentation method, FSS)**: Greedy max-min farthest-point
  sampling $j_l \in \arg\max_{1 \le i \le n} \min_{1 \le r \le l-1} x_{i,r}$ (`IsFPSample`,
  `greedyFPSample`), sampled distance matrix $X$ (`sampledDistMatrix`), empirical scale $\sigma_k$
  (`sampledSigma`) with $k$-independent bounds (`exists_sampledSigma_bounds`), sampled affinity
  matrix $W^k$ (`fssAffinityMatrix`), max-min radius
  $\beta_l = \max_{1 \le i \le n} \min_{1 \le r \le l} x_{i,r}$ (`fpBeta`) with nonnegativity,
  monotone decrease $\beta_{l+1} \le \beta_l$ (`fpBeta_anti`), positivity of $\beta_1$
  (`fpBeta_one_pos`), conditional-probability range $1 - \beta_l / \beta_1 \in [0, 1]$
  (`one_sub_fpBeta_div_mem_Icc`), prefix landmark distinctness while $\beta_l > 0$, full-sample
  vanishing $\beta_n = 0$ (`IsFPSample.fpBeta_card_eq_zero`) and bijectivity
  (`IsFPSample.bijective_at_card`), minimal threshold sample size $k(\epsilon)$
  (`selectSampleSize`), **Lemma 1** (coherence and polarization bounds for close and far-away
  faces at both fixed scale `fss_coherence_polarization` and empirical scale
  `fss_coherence_polarization_empirical`), **Lemma 2** (initial-face stability under matched
  landmarks in $L^\infty$ for all $1 \le k \le n$ and exact Euclidean $L^2$ row-difference equality
  at $k = n$; see `## Formalization Notes` below for the note on the unmatched same-index step),
  $\ell_2$ row normalization onto $\mathbb{S}^{k-1}$ (`normalizeRow`), and the exact $O(kn)$
  distance-evaluation count $\sum_{l=1}^k (n - l) = \frac{1}{2} k(2n - k - 1)$
  (`sum_dist_evals_eq`).
- **Section 5 (Quantitative evaluation metrics)**: Frobenius absolute approximation error
  $\|W - A^k\|_F$ (`frobeniusAbsError`, including equality of the FSS and Nyström error curves
  `frobeniusAbsError_sampleColProj_eq_nystromProj` and the Eckart–Young lower bound), cosine
  distance on $\mathbb{S}^{k-1}$ (`cosineDist`), and the Rand and Jaccard segmentation similarity
  indexes ($RI$, $JI$) and distances ($d_R = 1 - RI$, $d_J = 1 - JI$), including their $[0, 1]$
  bounds, symmetry, reflexivity, partition-equality characterizations
  (`randIndex_eq_one_iff_jaccardIndex_eq_one`), and the metric triangle inequalities
  (`randDist_triangle`, `jaccardDist_triangle`). Empirical benchmark plots and visual mesh
  renderings on external Princeton Segmentation Benchmark `.off` files in Section 5 are
  experimental illustrations rather than deductive claims beyond these formal error and similarity
  metrics.

## Module Structure

| Module | Paper Sections | Description |
| :--- | :--- | :--- |
| `Papers/arxiv_2012_00478/Defs.lean` | Sections 2.1, 5.2 | 3D geometrically embedded triangulated surfaces, derived dual graph, regular tetrahedron mesh, and angular, barycenter, intrinsic two-triangle geodesic, SDF, and product face distances |
| `Papers/arxiv_2012_00478/DistanceAffinity.lean` | Sections 2.1, 2.2 | $\varepsilon$-regularized dual-graph shortest-path metric $D$, mean-distance scale $\sigma$, Gaussian affinity $W$, degree matrix $M$, normalized affinities $M^{-1}W$ and $Q = M^{-1/2}WM^{-1/2}$, and end-to-end tetrahedron pipelines |
| `Papers/arxiv_2012_00478/SpectralEmbedding.lean` | Sections 3.1, 3.2, 5.1 | Column-space range projector, spectral rank-$k$ approximation $E^k$, Eckart–Young optimality, normalized statistical leverage scores $\pi_j$, descending top-$k$ column selection, leverage projection $G^k$, and Frobenius error $\|W - A^k\|_F$ |
| `Papers/arxiv_2012_00478/NystromProjection.lean` | Sections 3.1, 5.1 | Block-permuted affinity matrix $W_P$, Nyström approximation $N^k$ and $\widetilde{W}_P$, Proposition 1 ($(W^k)(W^k)^+ = (P^T N^k)(P^T N^k)^+$), Remark 1 ($H^k = F^k$), and Frobenius error equality |
| `Papers/arxiv_2012_00478/FarthestSampling.lean` | Sections 4.1, 4.2, 5.1 | Greedy farthest-point sampling, sampled matrices $X$ and $W^k$, empirical scale $\sigma_k$ bounds, max-min radius $\beta_l$, stopping rule $k(\varepsilon)$, and Lemma 1 (coherence and polarization) |
| `Papers/arxiv_2012_00478/StabilityAndEvaluation.lean` | Sections 4.2, 4.3, 5.2, 5.3 | Lemma 2 (initial-face stability and counterexample on `tetrahedronSurface`), row normalization onto $\mathbb{S}^{k-1}$, distance count $\frac{1}{2}k(2n - k - 1)$, cosine distance, and Rand/Jaccard similarity indexes and distances |
| `Papers/arxiv_2012_00478.lean` | All sections | Top-level paper umbrella module re-exporting all declarations |

## Formalization Notes

### Section 4.2, Proof of Lemma 2 (`main.tex:522-538`, `arXiv:2012.00478v1`): Matched vs. Unmatched Landmark Index

- **Source location**: Section 4.2 (*Coherence and stability of FSS*), unnumbered second lemma
  (Lemma 2, `main.tex:522-538`, `arXiv:2012.00478v1`).
- **Mathematical observation**: For two farthest-point samples
  $\mathcal{X}_{\mathcal{F}}^k = \{j_1, \dots, j_k\}$ and
  $\overline{\mathcal{X}}_{\mathcal{F}}^k = \{\overline{j}_1, \dots, \overline{j}_k\}$ of size $k$
  with distinct initial faces $j_1 \ne \overline{j}_1$ and joint max-min radius
  $\widetilde{\beta}_k = \max\{\beta_k, \overline{\beta}_k\}$, the proof (`main.tex:528-535`) writes
  $d_{i, j_r} \le \widetilde{\beta}_k$, $d_{l, \overline{j}_r} \le \widetilde{\beta}_k$, and
  $|d_{i, j_r} - d_{i, \overline{j}_r}| \le \widetilde{\beta}_k$ at the same column index $r$.
  However, by Eq. `(17)` (, `main.tex:459-462`),
  $\beta_k = \max_{1 \le i \le n} \min_{1 \le r \le k} d_{i, j_r}$ bounds the distance from each
  face to its *nearest* landmark in the sample rather than to every landmark, and the two samples
  order their landmarks differently because $j_1 \ne \overline{j}_1$. Even at full sample coverage
  $k = n$ where $\widetilde{\beta}_n = 0$, at $r = 1$ and $i = j_1$ one has
  $|d_{j_1, j_1} - d_{j_1, \overline{j}_1}| = d_{j_1, \overline{j}_1} > 0 = \widetilde{\beta}_n$.
- **Lean counterexample**:
  `Papers.arxiv_2012_00478.exists_same_index_fpSample_gt_tildeBeta_tetrahedron`
  (`Papers/arxiv_2012_00478/StabilityAndEvaluation.lean`) exhibits the 4-face regular tetrahedron
  `tetrahedronSurface` on `Fin 4` (dual graph $K_4$, angular edge distance $4/3$) and two greedy
  farthest-point samples $j_1, j_2$ starting at distinct faces $j_1(0) = 0$ and $j_2(0) = 1$, for
  which $\widetilde{\beta}_4 = 0$ while $|D(0, j_1(0)) - D(0, j_2(0))| = 4/3 > \widetilde{\beta}_4$.
- **Formalized repairs (`Papers/arxiv_2012_00478/StabilityAndEvaluation.lean`)**:
  1. **Matched-landmark and uniform ($L^\infty$) stability for all $1 \le k \le n$**: Applying the
     definition of $\overline{\beta}_k$ to $j_r$ guarantees for every $r \in \{1, \dots, k\}$ a
     matched index $r' \in \{1, \dots, k\}$ with $d(j_r, \overline{j}_{r'}) \le \widetilde{\beta}_k$
     (`Papers.arxiv_2012_00478.exists_landmark_dist_le_tildeBeta`), yielding
     $|d_{i, j_r} - d_{i, \overline{j}_{r'}}| \le \widetilde{\beta}_k$ and
     $\big||d_{i, j_r} - d_{l, j_r}| - |d_{i, \overline{j}_{r'}} - d_{l, \overline{j}_{r'}}|\big| \le 2\widetilde{\beta}_k$
     (`Papers.arxiv_2012_00478.abs_dist_sub_le_tildeBeta`) and uniform $L^\infty$ row-difference
     stability (`Papers.arxiv_2012_00478.abs_sup_abs_dist_sub_le_two_mul_tildeBeta`,
     `Papers.arxiv_2012_00478.abs_sup_abs_sampledAffinityMatrix_sub_le`).
  2. **Exact Euclidean ($L^2$) row-difference equality at $k = n$**: At $k = n = |F|$
     ($\widetilde{\beta}_n = 0$), both samples are bijections onto $F$
     (`Papers.arxiv_2012_00478.IsFPSample.bijective_at_card`), their empirical scales agree
     ($\sigma_n = \overline{\sigma}_n$, `Papers.arxiv_2012_00478.sampledSigma_eq_at_card`), and
     the rows of $W^n$ and $\overline{W}^n$ are coordinate permutations of each other, giving
     $\|W^n_{l,\cdot} - W^n_{i,\cdot}\|_2 - \|\overline{W}^n_{l,\cdot} - \overline{W}^n_{i,\cdot}\|_2 = 0$
     (`Papers.arxiv_2012_00478.norm_fssAffinityMatrix_row_sub_eq_at_card`,
     `Papers.arxiv_2012_00478.lemma2_initial_face_stability`).
