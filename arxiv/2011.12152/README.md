# A Solution to Two Old Problems by Menger Concerning Angle Spaces (`arXiv:2011.12152v3`)

Lean 4 formalization of *A solution to two old problems by Menger concerning angle spaces* by
Luis Felipe Prieto-Martínez (`arXiv:2011.12152v3`, updated 2021-11-10), built on shared carriers
in [`PaperLib.Geometry.Metric.AngleSpace`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Metric/AngleSpace.lean),
[`PaperLib.Geometry.Metric.EuclideanEmbedding`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Metric/EuclideanEmbedding.lean),
and [`PaperLib.Geometry.Metric.MetricBetweenness`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Metric/MetricBetweenness.lean).

## Source & Attribution

- **Title**: *A solution to two old problems by Menger concerning angle spaces*
- **Author(s)**: Luis Felipe Prieto-Martínez
- **Copyright**: Copyright © 2021 Luis Felipe Prieto-Martínez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12152 (`arXiv:2011.12152v3`); arXiv math.MG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 10 (`manuscript.tex:885–887`) is formalized conditionally using `Metric.InscribedSquareAngleConjecture` as an explicit `Prop` hypothesis binder (`inscribedSquare_of_homeomorphic_conformal_jordanCurve`, `inscribedSquare_of_conformal_jordanCurve`), alongside the unconditional unit-circle verification `inscribedSquare_unitCircle_verified`.

## Scope

All compiled definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2011.12152v3`
(`manuscript.tex`) are formalized in `Papers.arxiv_2011_12152`
under standard Lean axioms. Open Problems 1 and 2 (Menger's problems from Section 1) are resolved
by Theorems 6 and 9 (with sharp repaired characterizations documented below), Conjecture 10 is
stated conditionally on `Metric.InscribedSquareAngleConjecture`, and open Problems 11–13
(`manuscript.tex:904–919`) are open research questions rather than proved claims.

## Formalization Notes

All mathematical claims of `arXiv:2011.12152v3` (`manuscript.tex`)
are faithfully formalized; the literal source formulations below are accompanied by standard Lean
disproofs and sharp repaired theorems:

1. **Law of Cosines sign typo in  (`manuscript.tex:153`, `arXiv:2011.12152v3`)**:
   Equation  prints $+ 2 \cdot d(A,C) \cdot d(A,B) \cdot \cos \angle(B,A,C)$
   instead of $- 2 \cdot d(A,C) \cdot d(A,B) \cdot \cos \angle(B,A,C)$. Disproved for the Euclidean
   plane by `Papers.arxiv_2011_12152.ec_equation_typo_counterexample` (`Trigon.lean`); the
   remainder of the paper uses the true cosine formula (`-`), matching
   `Metric.AngleSpace.IsEuclideanCompatibleDist`.
2. **Trivial angle spaces (`manuscript.tex:276`, `arXiv:2011.12152v3`)**:
   Section 3 asserts *"Trivial angle spaces obviously admit infinitely many Euclidean-compatible
   distance functions."* This fails for uncountable non-second-countable linear orders such as
   `ℝ ×ₗ ℝ` (`lexRealAngleSpace`), which satisfies `(EC1)`–`(EC4)` and global compatibility
   (`lexRealAngleSpace_satisfies_AD`) yet admits no Euclidean-compatible metric at all
   (`Papers.arxiv_2011_12152.not_exists_euclideanCompatible_metric_lexReal`,
   `Papers.arxiv_2011_12152.lexReal_satisfies_AD_and_cosDet_not_conformal`), while finite
   trivial spaces do admit non-proportional compatible metrics
   (`trivialAngleSpace_exists_nonProportional_metrics`, `trivial_fin4_satisfies_AD_nonunique`).
3. **Lemma 5 converse (, `manuscript.tex:284–300`, `arXiv:2011.12152v3`)**:
   Necessity of `(EC1)` (`angle_sum_eq_pi_of_isEuclideanCompatible_trigon`) and the Law of Sines
   (`law_of_sines_trigon`) holds. However, the `"Moreover..."` equivalence at `manuscript.tex:296–297`
   omits `(EC1)` and compatibility of betweenness on collinear triples. Both omissions are
   disproved (`Papers.arxiv_2011_12152.lemm_nec_lawOfSines_without_ec1_counterexample`,
   `Papers.arxiv_2011_12152.lemm_nec_lawOfSines_collinear_counterexample`), and sharp repaired
   equivalences are proved in `isEuclideanCompatibleMetric_iff_lawOfSines_of_isEuclidean_of_between_iff`
   and `isEuclideanCompatibleMetric_iff_lawOfSines_and_between_of_isEuclidean`
   (`ThreeAndFourPointCharacterization.lean`).
4. **Theorem 9 (, `manuscript.tex:829–849`, `arXiv:2011.12152v3`)**:
   The stated 4-point metrizability + `AdjacentAnglesProperty` criterion for conformal embeddability
   into $\mathbb E^2$ omits three conditions:
   - non-triviality `S.IsNonTrivial` (`Papers.arxiv_2011_12152.theo_en_v3_trivial_lexReal_counterexample`),
   - the 5-point (`D_4 = 0`, 5-tuple Gram determinant) condition ruling out non-Euclidean 5-point
     extensions with $D_4 < 0$ (`Papers.arxiv_2011_12152.theo_en_v3_omitted_5pt_counterexample`,
     and `theo_en_omitted_n3_counterexample` for general $\mathbb E^n$), and
   - non-vacuity on 3-point spaces where 4-point quantification is vacuous even if `(EC1)` fails
     (`Papers.arxiv_2011_12152.theo_en_v3_trigon_vacuous_counterexample`).
   (In addition, lines `manuscript.tex:846–848` write `\angle(X_1, X_2, X_3)` in place of
   `\angle(X_1, X_0, X_3)`.) Sharp repaired equivalences are proved as
   `exists_conformalEmbedding_euclideanTwo_iff_of_isNonTrivial` (`≥ 4` points, adding
   `S.IsNonTrivial` and 5-point `det (angleCosMatrix S x₀ x) = 0`),
   `exists_conformalEmbedding_euclideanTwo_iff_of_card_le_four` (`≤ 4` points, requiring
   `S.IsNonTrivial` and `S.IsEuclidean`), `exists_conformalEmbedding_euclideanSpace_iff_of_fourPointSubspaces`,
   and `exists_conformalEmbedding_euclideanSpace_iff_of_isNonTrivial`.
5. **Stewart criterion in Section 5 (`manuscript.tex:873–874`, `arXiv:2011.12152v3`)**:
   The criterion contains the literal typo `"D is between B, D"` instead of `"D is between B, C"`
   (`satisfiesStewartLiteralTypo_stewartCounterexample`), and excludes only collinearity of
   `{A, B, C}` rather than requiring `IsStrongBetweenness` (disproved on `fourCycleMetricSpace`
   via `satisfiesStewartTriangleCondition_fourCycleMetricSpace` and
   `not_exists_euclideanCompatible_angleSpace_fourCycleMetricSpace`). Sharp equivalences are
   proved in `exists_euclideanCompatible_angleSpace_iff_stewartTriangle_of_isStrongBetweenness`
   and `exists_euclideanCompatible_angleSpace_iff_unrestrictedStewart` (`Basic.lean`).
6. **Definition 3 vs. Definition 4 and Theorem 6 proof details (`manuscript.tex:198–245, 380–595`)**:
   Definition 3 puts `(B4)` as strong transitivity (`IsBetweennessV3`) rather than Menger's inner
   transitivity (`IsPseudometricBetweenness`), and `isPseudometricBetweenness_of_isBetweennessV3_of_isAngleFunction`
   shows that any angle function (Definition 4) recovers pseudometric betweenness. In Theorem 6, Claims 1 and 2 in `manuscript.tex:483–595` omit verifying `{A,C,D,E}` and
   `{A,C,D,E,F}`; `Fin5Metrizability.lean`, `GlobalCompatibility.lean`, and
   `FourPointCharacterization.lean` supply the complete formal proof.

## Paper-to-Lean Correspondence

| Paper item (`manuscript.tex`) | Description | Lean declaration(s) |
| --- | --- | --- |
| Eq. (1)–(2) (, `eq.ec`) | Angle-space & compatibility definitions,  typo | `Metric.AngleSpace`, `Metric.AngleSpace.IsEuclideanCompatibleMetric`, `ec_equation_typo_counterexample` |
| Problem 1 | Menger conformal embedding problem in $\mathbb E^2$ / $\mathbb E^n$ | Resolved by `exists_conformalEmbedding_euclideanSpace_iff_of_fourPointSubspaces`, `exists_conformalEmbedding_euclideanTwo_iff_of_isNonTrivial` |
| Problem 2 | Menger Euclidean-compatible metric problem | Resolved by `exists_euclideanCompatible_metric_iff_of_isNonTrivial`, `exists_euclideanCompatible_metric_iff_of_fourPointSubspaces` |
| Def. 3 (`sect.b`, `198–214`) | Betweenness relation `(B1)`–`(B4)` | `IsBetweennessV3`, `isPseudometricBetweenness_of_isBetweennessV3_of_isAngleFunction`, `isStrongBetweenness_of_isBetweennessV3_of_isAngleFunction` |
| Def. 4 | Angle function `(A1)`–`(A3)` & induced angle space | `Metric.IsAngleFunction`, `angleSpaceOfV3Betweenness`, `angleSpaceOfPseudometricBetweenness` |
| Sec. 3 (`276`), trivial spaces | Non-uniqueness on finite trivial spaces & `lexReal` counterexample | `trivialAngleSpace_exists_nonProportional_metrics`, `trivial_fin4_satisfies_AD_nonunique`, `not_exists_euclideanCompatible_metric_lexReal` |
| Lemma 5 | Trigon `(EC1)` & Law of Sines + repaired converse | `angle_sum_eq_pi_of_isEuclideanCompatible_trigon`, `law_of_sines_trigon`, `lemm_nec_lawOfSines_*_counterexample`, `isEuclideanCompatibleMetric_iff_lawOfSines_and_between_of_isEuclidean` |
| Theorem 6 | Four-point characterization, Claims 1–3, & uniqueness up to scale | `exists_euclideanCompatible_metric_iff_of_fourPointSubspaces`, `exists_euclideanCompatible_metric_fin5_all_of_fourPointSubspaces`, `exists_euclideanCompatible_metric_fin6_all_of_fourPointSubspaces`, `exists_euclideanCompatible_metric_iff_of_isNonTrivial` |
| Prop. 7 `(a)` (`608–647`) | 3-point Euclidean compatibility iff `(EC1)` | `exists_euclideanCompatible_metric_trigon_iff` |
| Prop. 7 `(b)` (`608–647`) | 4-point degenerate compatibility iff `(EC1) + (EC2)` | `exists_euclideanCompatible_metric_degenerate_tetragon_iff`, `exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac` |
| Prop. 7 `(c)` (`608–647`) | Non-collinear compatibility iff `(EC1) + (EC3) + (EC4)` | `exists_euclideanCompatible_metric_tetragon_iff_ec1_ec3_ec4`, `exists_euclideanCompatible_metric_iff_ec1_ec3_ec4_of_noCollinear` |
| Theorem 8 (, `eq.cosenoso`) | Morgan's Gram-determinant isometric embedding theorem (`n + 1`, `n + 2`) & cosine Gram matrix | `exists_isometry_euclideanSpace_iff`, `Metric.exists_isometry_euclideanSpace_iff`, `det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix` |
| Theorem 9 | Planar conformal embeddability (`AdjacentAnglesProperty`, repairs, disproofs) | `det_angleCosMatrix_fin3_eq_zero_iff_adjacentAnglesProperty`, `theo_en_v3_*_counterexample`, `exists_conformalEmbedding_euclideanTwo_iff_of_isNonTrivial`, `exists_conformalEmbedding_euclideanTwo_iff_of_card_le_four` |
| Sec. 5 $\mathbb E^n$ remark (`891`) | General-dimension $\mathbb E^n$ conformal embeddability characterization | `exists_conformalEmbedding_euclideanSpace_iff_of_isEuclideanCompatible`, `exists_conformalEmbedding_euclideanSpace_iff_of_card_le`, `exists_conformalEmbedding_euclideanSpace_iff_of_isNonTrivial`, `exists_conformalEmbedding_euclideanSpace_iff_of_fourPointSubspaces` |
| Sec. 5 Stewart criterion (`873–874`) | Dual metric condition for compatibility with an angle space | `exists_euclideanCompatible_angleSpace_iff_stewartTriangle_of_isStrongBetweenness`, `exists_euclideanCompatible_angleSpace_iff_unrestrictedStewart`, `stewartCounterexampleMetric`, `satisfiesStewartTriangleCondition_fourCycleMetricSpace` |
| Conjecture 10 (`885–887`) | Inscribed square conjecture in angle spaces | `Metric.InscribedSquareAngleConjecture`, `inscribedSquare_unitCircle_verified`, `inscribedSquare_of_conformal_jordanCurve`, `inscribedSquare_of_homeomorphic_conformal_jordanCurve` |
| Problems 11–13 (`904–919`) | Open characterization problems ($S^1$, $S^2 \subset \mathbb E^3$, $\mathbb H^2$) | Open research problems |

## Module Map

- `Papers/arxiv_2011_12152.lean`: Root export module importing all 14 paper modules.
- `Papers/arxiv_2011_12152/Basic.lean`: Betweenness relation (`IsBetweennessV3`), angle-function conversions, trivial-space non-proportionality, and Stewart metric compatibility criteria + counterexamples.
- `Papers/arxiv_2011_12152/Trigon.lean`: Trigon angle sum, Law of Sines, existence/uniqueness on 3-point spaces, and  sign counterexample.
- `Papers/arxiv_2011_12152/TetragonDegenerate.lean`: `noDistanceTetragonAngleSpace` and Second Axiom of Collinearity (`SatisfiesSecondAxiomOfCollinearity`, `(EC2)`).
- `Papers/arxiv_2011_12152/TetragonMetrizability.lean`: `TetragonVertexCondition`, `SatisfiesTetragonMetrizability` (`(EC3)`), and non-collinear tetragon uniqueness.
- `Papers/arxiv_2011_12152/PropagatedDist.lean`: `NotAllCollinear4` and `propagatedDist` properties and positivity/symmetry/reciprocity theorems.
- `Papers/arxiv_2011_12152/PentagonHexagon.lean`: `PentagonCondition`, `HexagonCondition`, and internal global-compatibility gluing invariants (`SatisfiesGlobalCompatibilityI`, `SatisfiesGlobalCompatibilityII`).
- `Papers/arxiv_2011_12152/Fin5Cases.lean`: Five-point nondegenerate and four-collinear gluing cases (`fin5SymmDist`, `exists_metric_fin5_of_nondegenerate`, `exists_metric_fin5_of_four_collinear_canon`).
- `Papers/arxiv_2011_12152/Fin5Metrizability.lean`: Five-point Euclidean metrizability from `(EC1)`–`(EC3)` (`exists_metric_fin5_of_not_all_collinear`).
- `Papers/arxiv_2011_12152/GlobalCompatibility.lean`: Six-point metrizability, inductive `n`-point metrizability, and equivalence of the internal gluing conditions `SatisfiesGlobalCompatibilityI` and `SatisfiesGlobalCompatibilityII`.
- `Papers/arxiv_2011_12152/EuclideanCompatibility.lean`: Theorem 6 (`(A)`–`(D)` formulation), `angleSpaceOfLinearOrder`, and `lexRealAngleSpace` counterexamples.
- `Papers/arxiv_2011_12152/ConformalEmbedding.lean`: `angleCosMatrix`, `exists_conformalEmbedding_euclideanSpace_iff_of_isNonTrivial`, general-`n` counterexample `theo_en_omitted_n3_counterexample`, and unit-circle inscribed square.
- `Papers/arxiv_2011_12152/ThreeAndFourPointCharacterization.lean`: Lemma 5 counterexamples/repairs, Proposition 7 `(a)`–`(c)` (`TetragonEC4Condition`, `SatisfiesTetragonEC4`), and `threeAndFourPoint_witness_euclideanTwo`.
- `Papers/arxiv_2011_12152/FourPointCharacterization.lean`: Direct four-point subspace/pullback characterization via 5-point and 6-point gluing, including general Claims 1–2 (`exists_euclideanCompatible_metric_fin5_all_of_fourPointSubspaces`, `exists_euclideanCompatible_metric_fin6_all_of_fourPointSubspaces`) and `fourPointCharacterization_witness_euclideanTwo`.
- `Papers/arxiv_2011_12152/PlanarConformalEmbedding.lean`: `AdjacentAnglesProperty`, `3 × 3` cosine determinant equivalence,  counterexamples and sharp $\mathbb E^2$ characterizations, `planarConformalEmbedding_witness_euclideanTwo`, and homeomorphic Jordan-curve inscribed square corollary.

## Verification Commands

```bash
LEAN_NUM_THREADS=1 lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2011_12152'
```
