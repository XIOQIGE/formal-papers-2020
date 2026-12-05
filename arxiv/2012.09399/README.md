# Extended Cyclic Codes, Maximal Arcs and Ovoids (`arXiv:2012.09399`)

## Source & Attribution

- **Title**: *Extended cyclic codes, maximal arcs and ovoids*
- **Author(s)**: Kanat Abdukhalikov, Duy Ho
- **Copyright**: Copyright © 2020 Kanat Abdukhalikov, Duy Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.09399 (`arXiv:2012.09399v2`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, constructions, intermediate lemmas, propositions, and theorems in the compiled source `main.tex` (`arXiv:2012.09399v2`, lines 1–845) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems. All declarations live strictly inside `namespace Papers.arxiv_2012_09399`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.LinearCode`, `TauCeti.IsCyclicCode`, `TauCeti.cyclicCodeOfGenPoly`, `TauCeti.parityExtension`, `TauCeti.IsPermutationEquivalent`, `TauCeti.IsMonomialEquivalent`, `TauCeti.IsMDS`, `TauCeti.PointMultiset`, `TauCeti.multisetOfCols`, `Submodule.euclideanDual`, `Set.hammingMinDist`, `Projectivization`, `QuadraticForm`, `Projectivization.ellipticFourForm`, `Projectivization.IsPartialOvoid`).

Note that `max_arc` strictly generalizes Theorem 3 of `arXiv:2012.09399v2` (`main.tex` L443–448) by dropping the hypothesis '$q$ is a power of $t$' and deriving it from the code parameters and extended-cyclic structure. One boundary discrepancy in the source—the omitted `q ≠ 2` guard in Section 5's elliptic-quadric ovoid claim and Theorem 5 (`q = 2`)—is documented with a compiling boundary witness and repaired formulation in [Formalization Notes](#formalization-notes).

## Module Map

Umbrella module: [`Papers/arxiv-2012.09399.lean`](Papers/arxiv_2012_09399/) (`'Papers.arxiv_2012_09399'`).

| Module | Contents | `main.tex` correspondence |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2012_09399/Defs.lean) | Polar setup (`unitCircle`, `kfProjEquiv`, `affineToProj3`), arcs, maximal arcs, ovals, hyperovals, `k`-caps, ovoids, quadrics, `pointSetCode`, `IsExtendedCyclicCode`, `IsOvoidCode` | Sections 2–5 |
| [`PolarGeometry.lean`](Papers/arxiv_2012_09399/PolarGeometry.lean) | Polar coordinates `x = λ u`, `F ∩ S = {1}`, `PG(2, q)` point/line counting, `S ∪ {0}` hyperoval and regular hyperoval | Section 2 |
| [`ProjectiveCodes.lean`](Papers/arxiv_2012_09399/ProjectiveCodes.lean) | Point-set code equivalences, Lemma 1, projectivity ↔ `d^⊥ ≥ 3`, `basisEvalMatrix`, `polarEvalMatrix`, `extPolarEvalMatrix` | Section 2 & shared eval bridge |
| [`CyclicStructure.lean`](Papers/arxiv_2012_09399/CyclicStructure.lean) | Cyclic generator/check polynomial extraction, char-`2` odd-length squarefreeness, quadratic and quartic splitting towers | Shared cyclic/field tower tools |
| [`Hyperovals.lean`](Papers/arxiv_2012_09399/Hyperovals.lean) | Ding's forward code sequence, Theorem 1, Problem 12.2 (`¬ IsExtendedCyclicCode`), `q = 4` witnesses | Section 3 |
| [`DennistonArcs.lean`](Papers/arxiv_2012_09399/DennistonArcs.lean) | Maximal-arc bounds/divisibility, Theorem 2 (`dennistonProjSet_eq_polarDennistonArc`), Denniston characterization (`Equation (1)`) | Section 4 |
| [`CyclicDenniston.lean`](Papers/arxiv_2012_09399/CyclicDenniston.lean) | Group `G = G₁ × G₂` regular action, `IsCyclicDennistonMaximalArc`, polar `N`-th roots presentation, De Winter et al. forward code | Section 4 |
| [`MaximalArcPolar.lean`](Papers/arxiv_2012_09399/MaximalArcPolar.lean) | Dual bound `d^⊥ ≥ 2`, irreducible check-poly factorization, odd punctured length, polar evaluation representation | Section 4 (Theorem 3 setup) |
| [`MaximalArcCodes.lean`](Papers/arxiv_2012_09399/MaximalArcCodes.lean) | Dual projectivity (`ext_max_arc`, `codenonprojective`), generalized Theorem 3 (`max_arc`), `q = 16, t = 4` witnesses | Section 4 (Theorem 3, L443–448) |
| [`EllipticQuadrics.lean`](Papers/arxiv_2012_09399/EllipticQuadrics.lean) | Hyperbolic vs elliptic quadrics, `(q^2 + 1)`-cap & `q ≠ 2` ovoid, `quadricNormTraceForm`, Theorem 4 | Section 5 |
| [`OvoidCodes.lean`](Papers/arxiv_2012_09399/OvoidCodes.lean) | `d^⊥ ≥ 4`, `(q^2 + 1)`-cap & plane-intersection laws, Theorem 5 (`q ≠ 2` guarded), forward code, `q = 2` and `q = 4` witnesses | Section 5 (Theorem 5, L698–702) |

## Source-to-Lean Result Correspondence

All names below live inside `namespace Papers.arxiv_2012_09399`:

- **Section 2 (Preliminaries)**:
  - Unique polar coordinates, `F ∩ S = {1}`, `S ∪ {0}` regular hyperoval: `existsUnique_polarRep`, `inter_range_algebraMap_unitCircle`, `isHyperoval_affineToProj3_unitCircle_insert_zero`, `isRegularHyperoval_affineToProj3_unitCircle_insert_zero` (`PolarGeometry.lean`).
  - Lemma 1 & projectivity iff `d^⊥ ≥ 3`: `lemma_main_multiset`, `isArc_of_isPointSetCode`, `isProjective_iff_three_le_hammingMinDist_euclideanDual` (`ProjectiveCodes.lean`).
- **Section 3 (Extended cyclic codes and hyperovals)**:
  - Ding Theorems 12.25–12.26 sequence: `ding_exists_unitCircle_generator`, `ding_minpoly_unitCircle_generator`, `ding_subfield_subcode_iff`, `ding_forward_sequence`, `ding_dual_parityExtension_isExtendedCyclicCode` (`Hyperovals.lean`).
  - Theorem 1: `ext_mds_regular_hyperoval` (`Hyperovals.lean`).
  - Problem 12.2: `not_isExtendedCyclicCode_of_isHyperoval_not_isRegularHyperoval` (`Hyperovals.lean`).
  - Witnesses: `exists_ext_mds_witness`, `exists_ext_mds_witness_q4`, `exists_not_isMDS_fin_six_q4` (`Hyperovals.lean`).
- **Section 4 (Extended cyclic codes and maximal arcs)**:
  - Maximal arc bounds & divisibility: `arc_card_le`, `maximalArc_line_inter_eq_zero_or`, `dvd_card_of_isMaximalArc`, `isHyperoval_iff_isMaximalArc_two` (`DennistonArcs.lean`).
  - Equation (1) (Denniston characterization): `denniston_addSubgroup_maximalArc`, `denniston_maximalArc_iff` (`DennistonArcs.lean`).
  - Theorem 2 (Equation (2), polar presentation): `dennistonSet_eq_polarDennistonSet`, `dennistonProjSet_eq_polarDennistonArc` (`DennistonArcs.lean`).
  - Cyclic Denniston group & arc: `dennistonGroup_action_regular`, `isMaximalArc_of_isCyclicDennistonMaximalArc`, `polarDennistonSet_subfield_eq_insert_zero`, `isCyclicDennistonMaximalArc_polar`, `cyclic_denniston_forward_code` (`CyclicDenniston.lean`).
  - Unconditional dual projectivity (`d^⊥ ≥ 3`) and projective-code characterization: `codenonprojective`, `three_le_hammingMinDist_euclideanDual_of_max_arc_params`, `ext_max_arc` (`MaximalArcCodes.lean`).
  - Theorem 3 (`main.tex` L443–448, strictly generalized without assuming '$q$ is a power of $t$'): `max_arc` (`MaximalArcCodes.lean`).
  - Witnesses: `exists_max_arc_witness_q16_t4`, `exists_not_isMaximalArc_fin52_q16` (`MaximalArcCodes.lean`).
- **Section 5 (Cyclic codes and ovoids)**:
  - Quadric cardinalities, caps, and `q ≠ 2` ovoids (`main.tex` L615–620, L651): `ncard_hyperbolicQuadric`, `ellipticQuadForm_isPartialOvoid`, `ncard_ellipticQuadric`, `isKCap_ellipticQuadric`, `isOvoid_ellipticQuadric` (`EllipticQuadrics.lean`).
  - Theorem 4: `quadricNormTraceForm`, `quadricNormTraceForm_nondegenerate`, `zeroSet_quadricNormTraceForm`, `isEllipticQuadric_quadricNormTraceForm`, `isEllipticQuadric_unitCircle_tower`, `isKCap_unitCircle_tower`, `isOvoid_unitCircle_tower`, `ncard_unitCircle_eq` (`EllipticQuadrics.lean`).
  - Theorem 5 (`main.tex` L698–702) & forward construction: `cyclic_ovoid_ellipticQuadric`, `cyclic_ovoidCode_of_ne_two`, `cyclic_ellipticQuadric_forward_code` (`OvoidCodes.lean`).
  - Witnesses: `exists_cyclic_ovoid_witness_q2`, `not_isOvoidCode_q2_witness`, `exists_cyclic_ovoid_witness_q4` (`OvoidCodes.lean`).

## Build & Check

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2012_09399'
```

## Formalization Notes

### 1. Omitted `q ≠ 2` condition in Section 5's elliptic-quadric ovoid claim and Theorem 5 (`main.tex` L651, L698–702)

- **Compiled location**: `main.tex` (`arXiv:2012.09399v2`), Section 5, L651 ("The elliptic quadric in $PG(3,q)$ is an ovoid.") and Theorem 5 at L698–702.
- **Discrepancy**: At L615–620, Section 5 defines an *ovoid* in $PG(3, q)$ specifically as a $(q^2 + 1)$-cap with $q \neq 2$, and defines an *ovoid code* as a linear $[q^2 + 1, 4]$-code whose generator-matrix columns form an ovoid in $PG(3, q)$. Both L651 and Theorem 5 (L698–702) state the ovoid / ovoid-code conclusion without restating the $q \neq 2$ hypothesis.
- **Boundary example (`q = 2`)**: Over $F = \mathbb{F}_2 = \mathrm{ZMod}\ 2$, we have $q^2 + 1 = 5$ and $q^2 - q = 2$. The single parity-check code $C = \{c \in \mathbb{F}_2^5 \mid \sum_i c_i = 0\}$ is a cyclic $[5, 4, 2]$-code over $\mathbb{F}_2$ satisfying every stated hypothesis of Theorem 5. It is indeed obtained from an elliptic quadric ($5$-cap) in $PG(3, 2)$ (`exists_cyclic_ovoid_witness_q2`), yet it is not an ovoid code because $q = 2$ is excluded by the definition of an ovoid at L615–617.
- **Compiling certificate**: `Papers.arxiv_2012_09399.not_isOvoidCode_q2_witness` (`OvoidCodes.lean`).
- **Repair**: The geometric construction (`IsEllipticQuadric F QSet`, `IsKCap F (q^2 + 1) QSet`, `plane_inter_ellipticQuadric_card`, `IsPointSetCode C QSet`, and monomial equivalence to `pointSetCode QSet`) is proved unconditionally for all finite fields $F$ of characteristic $2$, while the `IsOvoid` / `IsOvoidCode` conclusions carry the hypothesis `Fintype.card F ≠ 2` (`isOvoid_ellipticQuadric`, `isOvoid_unitCircle_tower`, `cyclic_ovoid_ellipticQuadric`, and `cyclic_ovoidCode_of_ne_two`).
