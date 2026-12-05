# A Note on John Simplex with Positive Dilation (`arXiv:2012.03427v1`)

Lean 4 formalization of Zhou Lu's preprint *A Note on John Simplex with Positive Dilation* (`arXiv:2012.03427v1`).

## Formalization Notes

All items below refer to the compiled source `main.tex` of Zhou Lu, *A Note on John Simplex with Positive Dilation* (`arXiv:2012.03427v1`). Compiling formal witnesses and amended statements are collected in [`Errata.lean`](Papers/arxiv_2012_03427/Errata.lean) (and [`MaxVolumeSimplex.lean`](Papers/arxiv_2012_03427/MaxVolumeSimplex.lean) / [`LowerBound.lean`](Papers/arxiv_2012_03427/LowerBound.lean)).

### 1. Full affine-span hypothesis in Section 2, Lemma 2.5 (`main.tex:77-79`)

- **Compiled statement**: "Let $T$ be the MVS with vertices in $X$, then $X$ is contained in a translate of $-d T$."
- **Note**: Under Definition 2.3 (`main.tex:61-63`), a maximum volume simplex maximizes `d`-dimensional Euclidean measure among simplices with vertices in `X`. When `X ⊂ ℝ^d` lies in a proper affine subspace (`affineSpan ℝ X ≠ ⊤`), every `(d + 1)`-tuple in `X` has zero `d`-dimensional volume, so any degenerate tuple—including the constant tuple `v _ = 0` giving `T = {0}`—satisfies the MVS definition, even though no translate of `-d • {0} = {0}` can contain a non-singleton set `X`.
- **Lean counterexample**: `Papers.arxiv_2012_03427.degenerate_segment_counterexample_lem1` and `Papers.arxiv_2012_03427.degenerate_segment_affineSpan_ne_top` in [`Errata.lean`](Papers/arxiv_2012_03427/Errata.lean) verify this on the compact, convex, connected, nontrivial planar segment `X = segment ℝ (-e₀) e₀ ⊂ ℝ²` (`[-1, 1] × {0}`), together with the discrete witness `exists_isMaxVolSimplex_not_subset_vadd_neg_dim_smul` in [`MaxVolumeSimplex.lean`](Papers/arxiv_2012_03427/MaxVolumeSimplex.lean).
- **Formalized statement**: Adding `affineSpan ℝ X = ⊤` yields the valid `-d` covering lemma (`IsMaxVolSimplex.subset_vadd_neg_dim_smul` and `exists_isMaxVolSimplex_subset_vadd_neg_dim_smul_of_affineSpan_eq_top`). Note that the main positive-dilation result (Theorem 3.1, `exists_simplex_subset_vadd_add_two_smul` in [`UpperBound.lean`](Papers/arxiv_2012_03427/UpperBound.lean)) holds unconditionally for every nonempty compact `X ⊂ ℝ^d` without requiring `affineSpan ℝ X = ⊤`, by working inside `affineSpan ℝ X`.

### 2. Case 6 extended vertex `D'` (`main.tex:156`)

- **Compiled statement**: In Case 6 (`T = △ADE`, with `A = (-1, 0)` and `D = (ε + δ, 1)`), line 156 writes `D' = (1 + 2ε + 2δ, 1)` when extending `AD` by factor `2` from `A`.
- **Note**: `A + 2(D - A) = (-1, 0) + 2(1 + ε + δ, 1) = (1 + 2ε + 2δ, 2)`, so the second coordinate is `2` rather than `1`. The slope `(2 - ε) / (ε + δ)` of line `D'E'` immediately used in equation `(4)` (`main.tex:165`) agrees with `(1 + 2ε + 2δ, 2)`.
- **Lean witness and correction**: `Papers.arxiv_2012_03427.case6_extended_DPrime_eq` and `Papers.arxiv_2012_03427.case6_extended_DPrime_ne_typo` against `paperCase6DPrimeTypo` in [`Errata.lean`](Papers/arxiv_2012_03427/Errata.lean).

### 3. Case 6 horizontal intercept simplification (`main.tex:175-177`)

- **Compiled statement**: Lines 175–177 simplify
  $$(2 - 2\varepsilon - \frac{2}{\frac{2 - \varepsilon}{\varepsilon + \delta} + 1 - \varepsilon}) \times \frac{1 + \frac{(\varepsilon + \delta)(1 - \varepsilon)}{2 - \varepsilon}}{1 - \varepsilon} = 2 + \frac{(\varepsilon + \delta)(1 - \varepsilon)}{2 - \varepsilon} - \frac{2(\varepsilon + \delta)}{(1 - \varepsilon)(2 - \varepsilon)} = 2 - \frac{(\varepsilon + \delta)(1 + 2\varepsilon - \varepsilon^2)}{(1 - \varepsilon)(2 - \varepsilon)} < 2.$$
- **Note**: Expanding the product from line 175 into line 176 omits a factor of `2` on the middle term `(ε + δ)(1 - ε) / (2 - ε)`. The exact value is
  $$2 + \frac{2(\varepsilon + \delta)(1 - \varepsilon)}{2 - \varepsilon} - \frac{2(\varepsilon + \delta)}{(1 - \varepsilon)(2 - \varepsilon)} = 2 - \frac{2\varepsilon(\varepsilon + \delta)}{1 - \varepsilon},$$
  which exceeds the printed formula on line 177 by `(ε + δ)(1 - ε) / (2 - ε) > 0` for all `ε ∈ (0, 1)` and `δ > 0`.
- **Lean witness and repair**: `Papers.arxiv_2012_03427.paperCase6Line176_eq_line177`, `case6Intercept_sub_paperCase6Line177`, `case6Intercept_ne_paperCase6Line177`, and the explicit evaluation `case6Intercept_witness_quarter_eighth` (`7 / 4` vs `89 / 56` at `ε = 1/4, δ = 1/8`) in [`Errata.lean`](Papers/arxiv_2012_03427/Errata.lean). The amended formula `2 - 2ε(ε + δ) / (1 - ε)` still satisfies `< 2` for all `ε ∈ (0, 1)` and `δ > 0` (`case6_intercept_formula`, `case6_intercept_lt_two` in [`LowerBound.lean`](Papers/arxiv_2012_03427/LowerBound.lean); `case6_intercept_repaired_lt_two` in [`Errata.lean`](Papers/arxiv_2012_03427/Errata.lean)), so Theorem 4.1 holds as stated.

## Source & Attribution

- **Title**: *A Note on John Simplex with Positive Dilation*
- **Author(s)**: Zhou Lu
- **Copyright**: Copyright © 2020 Zhou Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03427v1 (`arXiv:2012.03427v1`); arXiv math.MG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in the compiled source `main.tex` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, custom axioms, or external oracle hypotheses:

- **Background Löwner ellipsoid theorem (Section 2)**: proved from first principles in [`Background.lean`](Papers/arxiv_2012_03427/Background.lean), including existence, uniqueness, contact-point decomposition, and the `1 / d` inner-ball inclusion in `EuclideanSpace ℝ (Fin d)`.
- **Maximum volume simplex and negative dilation (Section 2)**: existence for nonempty compact sets, barycentric coordinate bounds, `-d` covering under full affine span (`affineSpan ℝ X = ⊤`), and the `d²` positive-dilation corollary in [`MaxVolumeSimplex.lean`](Papers/arxiv_2012_03427/MaxVolumeSimplex.lean).
- **Tight `(d + 2)` positive-dilation upper bound (Section 3)**: formalized unconditionally for all nonempty compact sets `X ⊆ ℝ^d` (including lower-dimensional sets where `affineSpan ℝ X ≠ ⊤`) alongside the slab intersection `X ⊆ \hat{T} = T' ∩ \tilde{T} ⊆ T'` and the 3D regular tetrahedron cone-waste illustration in [`UpperBound.lean`](Papers/arxiv_2012_03427/UpperBound.lean).
- **Planar `> 2` lower bound (Section 4)**: formalized across the full open parameter region `ε ∈ (0, 1)`, `δ > 0`, `ε + δ < 1 / 2` and all `3`-tuples of vertices (including degenerate triples and reflection-symmetric pairs) in [`LowerBound.lean`](Papers/arxiv_2012_03427/LowerBound.lean).
- **Statement and computation notes**: three discrepancies in `main.tex` are documented in `## Formalization Notes` with compiling counterexamples and amended statements in [`Errata.lean`](Papers/arxiv_2012_03427/Errata.lean).

## Module Overview & Source Correspondence

| Source (`main.tex`) | Module | Key Lean Declarations (`Papers.arxiv_2012_03427.*`) |
|:--- |:--- |:--- |
| Sec. 2, Thm (`lines 45–50`): minimal-volume enclosing ellipsoid `x + (1/d) T B_d ⊂ X ⊂ x + T B_d` | [`Background.lean`](Papers/arxiv_2012_03427/Background.lean) | `IsMinimalVolumeEnclosingEllipsoid`, `IsAffineLoewnerPosition`, `loewnerContactSet`, `existsUnique_isMinimalVolumeEnclosingEllipsoid`, `isMinimalVolumeEnclosingEllipsoid_inclusion`, `loewner_ellipsoid_sandwich_euclidean` |
| Sec. 2, Defns & Prop (`lines 53–73`): simplex, MVS, existence on compact sets | [`MaxVolumeSimplex.lean`](Papers/arxiv_2012_03427/MaxVolumeSimplex.lean) | `IsMaxVolSimplex`, `isMaxVolSimplex_iff_volumeReal`, `isMaxVolSimplex_iff_abs_det_vertexDiffLinearMap`, `exists_isMaxVolSimplex` |
| Sec. 2, Lem 2.5 (`lines 77–79`) & `d²` bound (`lines 81, 94`) | [`MaxVolumeSimplex.lean`](Papers/arxiv_2012_03427/MaxVolumeSimplex.lean) | `IsMaxVolSimplex.abs_coord_le_one_of_affineSpan_eq_top`, `IsMaxVolSimplex.subset_vadd_neg_dim_smul`, `IsMaxVolSimplex.subset_vadd_sq_dim_smul` |
| Sec. 3, 3D regular tetrahedron (`lines 96–102`) & eq. `(2)` (`lines 115–119`) | [`UpperBound.lean`](Papers/arxiv_2012_03427/UpperBound.lean) | `slabTilde`, `slabPrime`, `slabHat`, `reflectedVertex`, `slabPrime_eq_vadd_add_two_smul`, `IsMaxVolSimplex.subset_slabHat_and_slabPrime_of_affineSpan_eq_top`, `dim_three_centroid_zero_slab_and_waste`, `regTetrahedron3_slab_and_waste` |
| Sec. 3, Thm 3.1 (`lines 106–120`): `(d + 2) T` covering for any compact `X` | [`UpperBound.lean`](Papers/arxiv_2012_03427/UpperBound.lean) | `exists_simplex_subset_vadd_add_two_smul`, `degenerate_segment_theorem_3_1` |
| Sec. 4, Thm 4.1 (`lines 125–183`): planar 5-point counterexample for `2 T` | [`LowerBound.lean`](Papers/arxiv_2012_03427/LowerBound.lean) | `counterexampleSet`, `reflectX`, `case1_not_covered`–`case6_not_covered`, `case6_intercept_formula`, `case6_intercept_lt_two`, `counterexampleSet_not_covered_two_smul`, `exists_compact_not_covered_two_smul_triangle` |
| Formalization notes & repairs | [`Errata.lean`](Papers/arxiv_2012_03427/Errata.lean) | `degenerate_segment_counterexample_lem1`, `exists_isMaxVolSimplex_subset_vadd_neg_dim_smul_of_affineSpan_eq_top`, `case6_extended_DPrime_ne_typo`, `case6Intercept_ne_paperCase6Line177`, `case6_intercept_repaired_lt_two` |
