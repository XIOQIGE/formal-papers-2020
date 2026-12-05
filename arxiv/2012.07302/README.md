# Torsion of digraphs and path complexes (`arXiv:2012.07302v1`)

Lean 4 formalization of Alexander Grigor'yan, Yong Lin, and Shing-Tung Yau, *"Torsion of digraphs
and path complexes"* (`arXiv:2012.07302v1`, `Torsione.tex`).

## Scope & Overview

This package formalizes all results in `Torsione.tex` (`arXiv:2012.07302v1`)
under standard Lean axioms on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero
`sorry`s and zero custom axioms:

- **Hodge theory & Reidemeister/analytic torsion of finite chain complexes (Section 3):**
  Hodge-Laplace operator `Δ_p`, harmonicity characterization (`∂u = 0` and `∂*u = 0`), Hodge
  orthogonal decomposition `Ω_p = B_p ⊕ B'_p ⊕ ℋ_p`, harmonic homology isomorphism `H_p ≅ ℋ_p`,
  minimal-norm harmonic representatives, positive and metric Reidemeister torsion `τ(C, ω, h)` and
  `τ(C, ι)`, basis-change and metric-rescaling laws, spectral zeta function `ζ_p(s)` and analytic
  torsion `T(C, ι)`, and the finite-dimensional Ray-Singer equivalence `τ(C, ι) = T(C, ι)`.
- **Path-complex torsion & Section 3.3 digraph examples:**
  Specialization to GLMY path complexes (`PathHomology.PathComplex`), factorial rescaling between
  standard and normalized torsions (`τ'` vs. `τ`, `T'` vs. `T`), digraph-isomorphism invariance,
  and explicit calculations for edgeless digraphs (`O`, `D`), line digraphs (`τ = √m`), the
  transitive triangle (`τ = √3`, `τ' = √(3/2)`), the square (`τ = 2√2`, `τ' = 2`), the
  non-invariance of torsion under the covering map `squareDigraph → lineDigraph 3`, and general
  non-triangle, non-square `m`-vertex cyclic digraphs (`τ = m`) including the concrete `m = 3, 4, 6`
  instances of Figure 4.
- **Cartesian box products (Section 4):**
  Normalized adjoint boundary and Hodge Laplacian Leibniz rules (`∂*(u × v)` and `Δ(u × v)`),
  closed/coclosed eigenspace decomposition `E_p(λ) = E'_p(λ) ⊕ E''_p(λ)`, isometry
  `λ^{-1/2} ∂ : E''_p(λ) ≃ₗᵢ E'_{p-1}(λ)`, alternating eigenspace multiplicity vanishing,
  normalized torsion product formula `log T'(Z) = χ(Y) log T'(X) + χ(X) log T'(Y)`, iterated box
  powers `X^{□ n}`, standard torsion product formula with binomial correction terms, and explicit
  computations for cyclic box powers `G^{□ n}`, `n`-cubes `I^{□ n}`, and the triangular prism
  `I □ Y` (`T' = √3`, `T = 4`).
- **Joins of path complexes and digraphs (Section 5):**
  Standard adjoint boundary and Hodge Laplacian additivity on joins (`∂*(u * v)` and `Δ(u * v)`),
  reduced analytic torsion `T̃(P)` and `T(P) = √|V| T̃(P)`, reduced and standard join torsion
  formulas, iterated join powers `X^{* n}` for `χ(X) ∈ {0, 1, 2}`, and explicit computations for
  `(n - 1)`-simplices `O^{* n}` (`T = √n`), `(n - 1)`-spheres `D^{* n}`, and cyclic join powers
  `G^{* n}` (`T = √n · m^{(n+1)/2}`).

## Module Map

All declarations in `Papers/arxiv_2012_07302/` live in `namespace Papers.arxiv_2012_07302` and
are re-exported by [`Papers/arxiv_2012_07302.lean`](Papers/arxiv_2012_07302/).

### Paper-Specific Modules (`Papers/arxiv_2012_07302/`)

| Module | Lean File | Content |
| :--- | :--- | :--- |
| `Papers.arxiv_2012_07302.HodgeTheory` | [HodgeTheory.lean](Papers/arxiv_2012_07302/HodgeTheory.lean) | Section 3.1: Hodge Laplacian `Δ_p`, harmonic characterization, Hodge decomposition, `H_p ≅ ℋ_p`, minimal-norm remark |
| `Papers.arxiv_2012_07302.ReidemeisterTorsion` | [ReidemeisterTorsion.lean](Papers/arxiv_2012_07302/ReidemeisterTorsion.lean) | Section 3.2: Reidemeister torsion `τ(C, ω, h)`, metric torsion `τ(C, ι)`, basis invariance & metric rescaling |
| `Papers.arxiv_2012_07302.AnalyticTorsion` | [AnalyticTorsion.lean](Papers/arxiv_2012_07302/AnalyticTorsion.lean) | Sections 3.4, 4.4, 5.4: spectral zeta `ζ_p(s)`, analytic torsion `T(C, ι)`, Ray-Singer theorem `τ = T`, spectral Künneth engine |
| `Papers.arxiv_2012_07302.PathTorsion` | [PathTorsion.lean](Papers/arxiv_2012_07302/PathTorsion.lean) | Sections 3.2, 3.4, 4.4, 5.4: path-complex standard/normalized/reduced torsions, isometry invariance, `boxPow` & `joinPow` |
| `Papers.arxiv_2012_07302.ProductTorsion` | [ProductTorsion.lean](Papers/arxiv_2012_07302/ProductTorsion.lean) | Sections 4.3-4.4: box-product `∂*` and `Δ` Leibniz rules, homology Künneth rank formula, normalized & standard box-product/power torsion theorems |
| `Papers.arxiv_2012_07302.JoinTorsion` | [JoinTorsion.lean](Papers/arxiv_2012_07302/JoinTorsion.lean) | Sections 5.3-5.4: join `∂*` and `Δ` formulas, `T = √|V| T̃`, reduced & standard join/join-power torsion theorems |
| `Papers.arxiv_2012_07302.BasicExamples` | [BasicExamples.lean](Papers/arxiv_2012_07302/BasicExamples.lean) | Sections 3.3 & 5.4: edgeless digraphs (`O`, `D`), general line digraphs (Example 3.9), `intervalDigraph` `I` |
| `Papers.arxiv_2012_07302.TriangleSquareExamples` | [TriangleSquareExamples.lean](Papers/arxiv_2012_07302/TriangleSquareExamples.lean) | Section 3.3: `triangleDigraph` (Example 3.10), `squareDigraph` (Example 3.11), covering-map non-invariance remark |
| `Papers.arxiv_2012_07302.CyclicExamples` | [CyclicExamples.lean](Papers/arxiv_2012_07302/CyclicExamples.lean) | Section 3.3: general non-triangle, non-square `cyclicDigraph m dir` (Example 3.12) and Figure 4 (`m = 3, 4, 6`) |
| `Papers.arxiv_2012_07302.CubeSphereExamples` | [CubeSphereExamples.lean](Papers/arxiv_2012_07302/CubeSphereExamples.lean) | Sections 4.4 & 5.4: `n`-cube `I^{□ n}` (Example 4.14), `(n - 1)`-simplex `O^{* n}` (Example 5.10), `(n - 1)`-sphere `D^{* n}` (Example 5.11) |
| `Papers.arxiv_2012_07302.CyclicProductJoinExamples` | [CyclicProductJoinExamples.lean](Papers/arxiv_2012_07302/CyclicProductJoinExamples.lean) | Sections 4.4 & 5.4: cyclic box power `G^{□ n}` (Example 4.13), prism `I □ Y` (Example 4.16), cyclic join power `G^{* n}` (Example 5.12) |

### Shared Reusable Foundations (`PaperLib/Combinatorics/Digraph/`)

Paper-independent definitions and theorems for GLMY path complexes, inner product structures,
Cartesian box products, and joins are placed in `PaperLib`:

- `PaperLib.Combinatorics.Digraph.PathComplex` (boundary operator, regular elementary paths, path complexes, digraph path complex `Digraph.pathComplex`)
- `PaperLib.Combinatorics.Digraph.PathHomology` (`∂`-invariant subspaces `Ω_p`, chain complex, augmented chain complex, path homology `H_p`, reduced Euler characteristic)
- `PaperLib.Combinatorics.Digraph.PathInnerProduct` (standard and normalized inner product structures on `Ω_p` and `Ω̃_p`, isometric functoriality)
- `PaperLib.Combinatorics.Digraph.PathBoxAlternation`, `PathBoxComplex`, `PathBoxProduct`, `PathBoxKunneth` (step-like paths, elevation `L(z)`, cross product `u × v`, box product `P(X) □ P(Y)`, `P(X □ Y) = P(X) □ P(Y)`, Eilenberg-Zilber / Künneth chain homotopy equivalence)
- `PaperLib.Combinatorics.Digraph.PathJoin`, `PathJoinComplex`, `PathJoinProduct`, `PathJoinKunneth` (path join `u * v`, join `P(X) * P(Y)`, `P(X * Y) = P(X) * P(Y)`, augmented join Künneth equivalence)

## Source Correspondence (`Torsione.tex`, `arXiv:2012.07302v1`)

| Source item (`Torsione.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2, Defs. 2.1-2.5 | `PathHomology.RegularPath`, `PathHomology.PathComplex`, `Digraph.pathComplex`, `PathHomology.PathComplex.invariantSubmodule`, `PathHomology.PathComplex.pathHomology` |
| Section 3.1, Def. 3.1 | `Papers.arxiv_2012_07302.boundaryAdjoint`, `coboundaryMap`, `hodgeLaplacian` |
| Section 3.1, Lemma 3.2 | `Papers.arxiv_2012_07302.mem_harmonicSubspace_iff` |
| Section 3.1, Lemma 3.3 | `Papers.arxiv_2012_07302.hodge_decomposition`, `hodge_decomposition_sup` |
| Section 3.1, Cor. 3.4 | `Papers.arxiv_2012_07302.harmonicHomologyEquiv`, `finrank_harmonicSubspace`, `cyclesSubspace_eq_sup` |
| Section 3.1, Remark 3.5 | `Papers.arxiv_2012_07302.norm_harmonic_le_of_homology`, `norm_harmonic_eq_iff_of_homology` |
| Section 3.2, Def. 3.6 | `Papers.arxiv_2012_07302.reidemeisterTorsion`, `reidemeisterTorsion_pos` |
| Section 3.2, Lemma 3.7 | `Papers.arxiv_2012_07302.log_reidemeisterTorsion_eq_sum`, `log_reidemeisterTorsion_basis_change`, `metricReidemeisterTorsion_eq_of_orthonormal` |
| Section 3.2, Cor. 3.8 & eqs. (3.11)-(3.12) | `Papers.arxiv_2012_07302.metricReidemeisterTorsion_rescale`, `metricReidemeisterTorsion_const_rescale`, `pathNormReidemeisterTorsion_eq_std_mul_prod`, `pathNormReidemeisterTorsion_eq_std_mul_partial_sums` |
| Section 3.3, Example 3.9 (Fig. 1) | `Papers.arxiv_2012_07302.lineDigraph`, `pathStdReidemeisterTorsion_lineDigraph`, `pathStdAnalyticTorsion_lineDigraph`, `pathNormReidemeisterTorsion_lineDigraph`, `pathNormAnalyticTorsion_lineDigraph` |
| Section 3.3, Example 3.10 (Fig. 2) | `Papers.arxiv_2012_07302.triangleDigraph`, `pathStdReidemeisterTorsion_triangleDigraph`, `pathStdAnalyticTorsion_triangleDigraph`, `pathNormReidemeisterTorsion_triangleDigraph`, `pathNormAnalyticTorsion_triangleDigraph` |
| Section 3.3, Example 3.11 (Fig. 3) | `Papers.arxiv_2012_07302.squareDigraph`, `squareIsoIntervalBoxSq`, `pathStdReidemeisterTorsion_squareDigraph`, `pathStdAnalyticTorsion_squareDigraph`, `pathNormReidemeisterTorsion_squareDigraph`, `pathNormAnalyticTorsion_squareDigraph` |
| Section 3.3, Covering-map remark | `Papers.arxiv_2012_07302.squareToLine3`, `squareToLine3_surjective`, `squareToLine3_map_adj`, `finrank_homology_triangleDigraph_eq_squareDigraph`, `pathStdReidemeisterTorsion_squareDigraph_ne_line3`, `pathStdReidemeisterTorsion_triangleDigraph_ne_squareDigraph` |
| Section 3.3, Example 3.12 (Fig. 4) | `Papers.arxiv_2012_07302.cyclicDigraph`, `pathStdReidemeisterTorsion_cyclicDigraph`, `pathStdAnalyticTorsion_cyclicDigraph`, `pathNormReidemeisterTorsion_cyclicDigraph`, `pathNormAnalyticTorsion_cyclicDigraph`, `pathStdReidemeisterTorsion_cyclic3`, `pathStdReidemeisterTorsion_cyclic4_alt`, `pathStdReidemeisterTorsion_cyclic6_alt` |
| Section 3.4, Def. 3.13 | `Papers.arxiv_2012_07302.spectralZeta`, `logAnalyticTorsion`, `analyticTorsion` |
| Section 3.4, Theorem 3.14 | `Papers.arxiv_2012_07302.metricReidemeisterTorsion_eq_analyticTorsion`, `pathStdReidemeisterTorsion_eq_analytic`, `pathNormReidemeisterTorsion_eq_analytic` |
| Section 4.1-4.2, Defs. 4.1-4.5 & Künneth (Fig. 5) | `PathHomology.PathComplex.boxProd`, `Digraph.pathComplex_boxProd`, `Papers.arxiv_2012_07302.boxChainMul`, `finrank_homology_boxProd`, `finrank_pathHomology_boxProd` |
| Section 4.3, Lemma 4.6 | `Papers.arxiv_2012_07302.coboundaryMap_boxChainMul`, `coboundaryMap_boxChainMul_ofNat` |
| Section 4.3, Lemma 4.7 | `Papers.arxiv_2012_07302.hodgeLaplacian_boxChainMul` |
| Section 4.4, Theorem 4.8 | `Papers.arxiv_2012_07302.logPathNormAnalyticTorsion_boxProd`, `pathNormAnalyticTorsion_boxProd`, `pathNormReidemeisterTorsion_boxProd`, `logPathNormAnalyticTorsion_digraph_boxProd`, `pathNormAnalyticTorsion_digraph_boxProd` |
| Section 4.4, Lemmas 4.9-4.11 | `Papers.arxiv_2012_07302.laplacianEigenspace_eq_sup_of_ne_zero`, `coclosedToClosedEquiv`, `finsum_negOnePow_finrank_laplacianEigenspace_eq_zero` |
| Section 4.4, Cor. 4.12 | `Papers.arxiv_2012_07302.logPathNormAnalyticTorsion_boxPow`, `pathNormAnalyticTorsion_boxPow`, `logPathNormAnalyticTorsion_digraphBoxPow`, `pathNormAnalyticTorsion_digraphBoxPow` |
| Section 4.4, Example 4.13 | `Papers.arxiv_2012_07302.finrank_invariantSubmodule_cyclicBoxPow`, `finrank_homology_cyclicBoxPow`, `pathNormAnalyticTorsion_cyclicBoxPow`, `pathStdAnalyticTorsion_cyclicBoxPow`, `pathStdAnalyticTorsion_cyclicBoxPow_two` |
| Section 4.4, Example 4.14 | `Papers.arxiv_2012_07302.finrank_invariantSubmodule_cubeDigraph`, `finrank_homology_cubeDigraph`, `pathNormAnalyticTorsion_cubeDigraph`, `pathStdAnalyticTorsion_cubeDigraph` |
| Section 4.4, Cor. 4.15 | `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_boxProd`, `logPathStdAnalyticTorsion_boxProd_finsum`, `logPathStdAnalyticTorsion_digraph_boxProd` |
| Section 4.4, Example 4.16 | `Papers.arxiv_2012_07302.pathNormAnalyticTorsion_prismDigraph`, `pathNormReidemeisterTorsion_prismDigraph`, `logPathStdAnalyticTorsion_prismDigraph`, `pathStdAnalyticTorsion_prismDigraph`, `pathStdReidemeisterTorsion_prismDigraph` |
| Section 5.1-5.2, Defs. 5.1-5.3 & augmented join | `PathHomology.PathComplex.augmentedChainComplex`, `PathHomology.PathComplex.join`, `Digraph.pathComplex_join` |
| Section 5.3, Lemma 5.4 | `Papers.arxiv_2012_07302.boundaryMap_augChainJoin`, `coboundaryMap_augChainJoin` |
| Section 5.3, Lemma 5.5 | `Papers.arxiv_2012_07302.hodgeLaplacian_augChainJoin` |
| Section 5.4, Lemma 5.6 | `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_eq_std_sub`, `pathStdAnalyticTorsion_eq_sqrt_card_mul_reduced` |
| Section 5.4, Theorem 5.7 | `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_join`, `logPathReducedAnalyticTorsion_digraph_join` |
| Section 5.4, Cor. 5.8 | `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_join`, `logPathStdAnalyticTorsion_digraph_join` |
| Section 5.4, Cor. 5.9 | `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_joinPow`, `logPathStdAnalyticTorsion_joinPow`, `logPathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_zero`, `pathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_one`, `logPathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_two` |
| Section 5.4, Example 5.10 | `Papers.arxiv_2012_07302.pointDigraph`, `pathStdAnalyticTorsion_simplexDigraph`, `pathStdReidemeisterTorsion_simplexDigraph`, `pathStdAnalyticTorsion_simplexDigraph_three` |
| Section 5.4, Example 5.11 | `Papers.arxiv_2012_07302.twoPointDigraph`, `logPathStdAnalyticTorsion_sphereDigraph`, `pathStdAnalyticTorsion_sphereDigraph`, `pathStdReidemeisterTorsion_sphereDigraph` |
| Section 5.4, Example 5.12 | `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_cyclicJoinPow`, `pathStdAnalyticTorsion_cyclicJoinPow`, `pathStdReidemeisterTorsion_cyclicJoinPow` |

## Formalization Notes

All compiled definitions, lemmas, propositions, theorems, corollaries, and examples in
`Torsione.tex` (`arXiv:2012.07302v1`) hold as formalized on the canonical shared carriers in
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

- Minor typographical slips in the source preprint—such as `P(Z) = P(X) □ P(Z)` in place of
  `P(X) □ P(Y)` in Theorem 4.8 and Corollary 4.15, `P(Z) = P(X) * P(Z)` in place of
  `P(X) * P(Y)` in Section 5, and `dim H_0 = 0` in place of `dim H_p = 0` for `p ≥ 1` in
  Example 3.11—are read with their intended symbols.
- For Lemma 5.6, Corollary 5.8, and Corollary 5.9 on general path complexes, the standing Section 2
  convention `V = P_0` is stated explicitly as `P.allowed 0 = Set.univ` (and discharged
  automatically for digraph path complexes).

## Source & Attribution

- **Title:** *Torsion of digraphs and path complexes*
- **Author(s) / Creator(s):** Alexander Grigor'yan, Yong Lin, Shing-Tung Yau
- **Copyright:** Copyright © 2020 Alexander Grigor'yan, Yong Lin, Shing-Tung Yau (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2012.07302 (`arXiv:2012.07302v1`; `math.CO`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** Adapted work consisting of an AI-generated Lean 4 formalization and accompanying documentation translated and formalized from the `arXiv:2012.07302v1` preprint. No endorsement by the original authors is implied.
