# Formalization of `arXiv:2003.02596v1`: Diminished Fermat-type arrangements and unexpected curves

Lean 4 formalization of Jakub Kabat and Beata Strycharz-Szemberg, *Diminished Fermat-type
arrangements and unexpected curves* (`arXiv:2003.02596v1`, 2020-03-05; published in *Comptes
Rendus. Mathématique*, DOI `10.5802/crmath.77`, 2020-09-14), formalized from
`Diminished_Fermat.tex`.

## Formalization Notes

Three minor boundary and proof-step adjustments arise when formalizing `Diminished_Fermat.tex`
(`arXiv:2003.02596v1`) verbatim. Each boundary or proof-step distinction is documented with
compiling genuine-carrier counterexamples in `Papers/arxiv_2003_02596/Errata.lean`, and the main
theorems are formalized cleanly under their sharp hypotheses.

### 1. Boundary Condition `m ≥ 2` in `S_m = W_m ∪ X` (Section 3, `Diminished_Fermat.tex:321-323`)

- **Source statement**: Section 3 defines `F_m = (x^m - y^m)(y^m - z^m)(z^m - x^m)` and states
  without restricting `m` that the singular point set `S_m` of this line arrangement equals
  `W_m ∪ X`, where `X = {X₁, X₂, X₃}` are the three coordinate points.
- **Boundary behavior at `m = 1`**: For `m = 1`, `F₁ = (x - y)(y - z)(z - x)` consists of three
  lines `(x = y)`, `(y = z)`, and `(z = x)` meeting concurrently at `[1 : 1 : 1]`. Hence
  `S₁ = W₁ = {[1 : 1 : 1]}` and none of the coordinate points `X₁ = (1 : 0 : 0)`,
  `X₂ = (0 : 1 : 0)`, or `X₃ = (0 : 0 : 1)` lie on two or more lines of the arrangement.
- **Counterexamples (`Papers/arxiv_2003_02596/Errata.lean`)**:
  - `erratumA_X1_notMem_fermatSingularPoints_one`, `erratumA_X2_notMem_fermatSingularPoints_one`,
    `erratumA_X3_notMem_fermatSingularPoints_one`
  - `erratumA_fermatSingularPoints_one_ne` (`fermatSingularPoints 1 1 ≠ fermatGrid 1 ∪ coordPoints`)
  - `erratumA_fermatSingularPoints_one_nonempty` (`[1 : 1 : 1] ∈ fermatSingularPoints 1 1`)
- **Formalized statement (`Papers/arxiv_2003_02596/Arrangements.lean`)**: `fermatSingularPoints_eq`
  proves `S_m = W_m ∪ X` for all `2 ≤ m`, while `fermatSingularPoints_one` proves `S₁ = W₁`. (Note
  that `S_{2m} = W_{2m} ∪ X` and `Z_m = S_{2m} \ W_m` hold for all `1 ≤ m`.)

### 2. Boundary Condition `m ≥ 2` in Section 3.1 Dual System and Lemma 9 (`Diminished_Fermat.tex:362-382`)

- **Source statement**: Section 3.1 states without an explicit lower bound on `m` that
  `γ_{m, Q}(a : b : c)` defines a degree-`(2m - 1)` curve of multiplicity `3` at a general point
  `Q`, and Lemma 9 (`Diminished_Fermat.tex:377-382`) states that `Λ_m = ⟨u₁, ..., u₆⟩` is
  base-point-free.
- **Boundary behavior at `m = 1`**: When `m = 1`, the linear system `Λ₁` consists of linear forms
  (`2m - 1 = 1`), where `[I_Q^3]₁ = {0}` has dimension `0`. Furthermore:
  1. Every member of `Λ₁` vanishes at `[1 : 1 : 1]`, so `Λ₁` is not base-point-free;
  2. `u₁ = c - a = u₃` (`dualGenPoly 1` is linearly dependent), and likewise the primary generators
     `zGenPoly 1` satisfy `h₁ + h₃ - h₅ = 0`;
  3. The 9-term BMSS dual polynomial `bmssDualPoly 1 w` vanishes identically for every `w`;
  4. `Λ₁` does not admit a member of multiplicity `3` at any point.
- **Counterexamples (`Papers/arxiv_2003_02596/Errata.lean` and `UnexpectedCurves.lean`)**:
  - `erratumB_basePoint_one_mem_idealZeroLocus`, `erratumB_not_dualLinearSystem_one_basePointFree`,
    and `not_isBasePointFreeHomogeneous_dualGenPoly_one`
  - `erratumB_bmssDualPoly_one_eq_zero`
  - `erratumB_not_admitsUnexpectedMember_dualLinearSystem_one`
  - `erratumB_not_linearIndependent_dualGenPoly_one`, `erratumB_not_linearIndependent_zGenPoly_one`
- **Formalized statement (`Papers/arxiv_2003_02596/DualLinearSystem.lean`)**:
  `bmssDualPoly_mem_fatPointIdeal`, `admitsUnexpectedMember_dualLinearSystem`,
  `dualLinearSystem_basePointFree`, and `idealZeroLocus_dualLinearSystem` are proved under `2 ≤ m`.
  (Theorem 8 in `Diminished_Fermat.tex:345-347` restricts to `m ≥ 3`, and
  `hasUnexpectedCurve_diminishedPoints` generalizes it to `m ≥ 2`.)

### 3. Generator Choice in the Proof of Lemma 2 and Lemma 7 (`Diminished_Fermat.tex:224-233`, `:340-342`)

- **Source proof step**: Lemma 1 (`Diminished_Fermat.tex:192-196`) and Lemma 6 (`:326-330`) give
  generators `f₁ = x^{2m} - y^{2m}`, `f₂ = x^{2m} - z^{2m}`, `f₃ = (x^m + z^m)(y^m + z^m)` for
  `I(Y_m)`. In the proof of Lemma 2 (`:224-233`, referenced by Lemma 7 at `:340-342`), the text
  writes `F = α f₁ + β f₂ + γ f₃` (Eq. (3)) and deduces from `F ∈ I(X)` at `X₁ = (1 : 0 : 0)` that
  `β(1 : 0 : 0) = 0` (Eq. (4), `β = y β₁ + z β₂`), and at `X₃ = (0 : 0 : 1)` that
  `(-α + γ - β)(0 : 0 : 1) = 0` (Eq. (5)), whereas the substitution display at `:238` uses
  `y^{2m} - z^{2m}` in place of `f₁ = x^{2m} - y^{2m}`.
- **Note**: With `f₁ = x^{2m} - y^{2m}`, evaluating at `X₁ = (1 : 0 : 0)` gives
  `(α + β)(1, 0, 0) = 0`, which does not force `β(1, 0, 0) = 0` or `β ∈ (y, z)`. Specifically,
  for every `m ≥ 1`, `α = -x`, `β = x`, `γ = 0` yields `α f₁ + β f₂ + γ f₃ = h₁ ∈ I(Z_m)` with
  `β(1, 0, 0) = 1 ≠ 0` and `β ∉ (y, z)`; likewise `α = z`, `β = -z`, `γ = -z` yields an element
  of `I(Z_m)` with `(-α + γ - β)(0, 0, 1) = -1 ≠ 0`.
- **Counterexamples (`Papers/arxiv_2003_02596/Errata.lean`)**:
  - `erratumC_beta_eval_X1_ne_zero` and `erratumC_three_beta_eval_X1_ne_zero`
  - `erratumC_neg_alpha_add_gamma_sub_beta_eval_X3_ne_zero`
- **Formalized proof (`Papers/arxiv_2003_02596/VanishingIdeals.lean`)**: `span_yGenPoly_eq_alt`
  proves `Ideal.span {f₁, f₂, f₃} = Ideal.span {y^{2m} - z^{2m}, x^{2m} - z^{2m}, (x^m + z^m)(y^m + z^m)}`,
  after which evaluating at `X₁, X₂, X₃` yields `β ∈ (y, z)`, `α ∈ (x, z)`, and
  `-α + γ - β ∈ (x, y)` cleanly, proving `vanishingIdeal_diminishedPoints_eq_span` for all `1 ≤ m`
  and `vanishingIdeal_diminishedPoints_three` at `m = 3`.

## Source & Attribution

- **Title**: *Diminished Fermat-type arrangements and unexpected curves*
- **Author(s)**: Jakub Kabat, Beata Strycharz-Szemberg
- **Copyright**: Copyright © 2020 Jakub Kabat, Beata Strycharz-Szemberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.02596v1 (`arXiv:2003.02596v1`, 2020-03-05; published in
  *Comptes Rendus. Mathématique*, DOI `10.5802/crmath.77`, 2020-09-14).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries in
`Diminished_Fermat.tex` (`arXiv:2003.02596v1`) are formalized and verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized megatheorems or
conjecture hypotheses. Three source boundary and proof-step adjustments (explicit `2 ≤ m`
conditions in Section 3 and Section 3.1 / Lemma 9, and the basis-switch step in the proofs of
Lemma 2 and Lemma 7) are documented with compiling genuine-carrier counterexamples in
`Papers/arxiv_2003_02596/Errata.lean` and formalized under their sharp hypotheses
(`## Formalization Notes`). The paper's closing open research prompt (Problem 10, asking for
further examples of base-point-free linear systems admitting high-multiplicity members at a general
point) and the informal remark regarding the companion surface in Section 2.1 are not formal
mathematical claims and are noted here for reference.

## Module Structure

All modules live under `namespace Papers.arxiv_2003_02596`:

- `Papers/arxiv_2003_02596/Arrangements.lean`: Fermat cubic `x³ + y³ + z³`, Hessian `xyz` and
  Hessian determinant, `9` inflection points `A₁, ..., A₉`, tangent lines `ℓ₁, ..., ℓ₉`, product
  formula `g₃`, arrangement `L₃` and its double and triple points, general Fermat arrangements
  `F_m`, grids `W_m`, diminished sets `Y_m` and `Z_m`, and dual/unexpected curve polynomials.
- `Papers/arxiv_2003_02596/VanishingIdeals.lean`: Homogeneous vanishing ideals `I(W_m)`, `I(Y_m)`,
  `I(X)`, and `I(Z_m)`, complete-intersection height/rank proofs for `W_m`, almost complete
  intersection proofs for `Y_m`, generator linear independence, and independent degree-`7`
  conditions for `Z₃`.
- `Papers/arxiv_2003_02596/DualLinearSystem.lean`: Base-point-freeness and `6`-dimensionality of
  `Λ_m` (and `Λ = Λ₃`) for `2 ≤ m`, BMSS dual expansion, second-order partial-derivative vanishing,
  fat-point membership `[I_P^3]_{2m+1}` / `[I_Q^3]_{2m-1}`, and unexpected triple-point membership
  in `Λ_m`.
- `Papers/arxiv_2003_02596/UnexpectedCurves.lean`: Explicit degree-`7` and degree-`5` formulas,
  `U(2m + 1, 3)` for `m ≥ 2` (covering `m ≥ 3` and `m = 3`), `L₃` singular-point bridge,
  degree-`5`/`9` independent-condition boundary checks, sharpness at `m = 1`, and joint
  non-vacuity witnesses.
- `Papers/arxiv_2003_02596/Errata.lean`: Compiling genuine-carrier counterexamples for the three
  source boundary and proof-step notes documented in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Compiled source item | Lean declaration(s) |
|:--- |:--- |
| Section 1 (`U(2; d, m)` / `U(d, m)`) | `Projectivization.HasUnexpectedHypersurface`, `Projectivization.HasUnexpectedCurve` |
| Section 2 Fermat cubic, Hessian, `A₁..A₉`, `ℓ₁..ℓ₉`, Eq. (1), `L₃` | `fermatCubic`, `hessianDet_fermatCubic`, `range_inflectionPoint_eq_idealZeroLocus`, `tangentLineForm_is_tangent`, `prod_tangentLineForm`, `L3_card`, `mem_coordPoints_iff_lineCount_L3_eq_three`, `setOf_lineCount_L3_eq_two`, `setOf_two_le_lineCount_L3_eq_diminishedPoints_three` |
| Lemma 1 | `vanishingIdeal_diminishedGrid_three`, `isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid_three`, `vanishingIdeal_fermatGrid_eq_span`, `not_isAlmostCompleteIntersection_vanishingIdeal_fermatGrid`, `fermatGrid_six_ncard`, `fermatGrid_three_ncard` |
| Eq. (2) and Lemma 2 | `diminishedPoints`, `vanishingIdeal_diminishedPoints_eq_inf`, `vanishingIdeal_diminishedPoints_three` (repaired proof via `span_yGenPoly_eq_alt`; counterexample `erratumC_three_beta_eval_X1_ne_zero`) |
| Corollary 3 | `imposesIndependentConditions_diminishedPoints_three` |
| Theorem 4 and Eq. (6) | `unexpectedCurvePoly_three_eq`, `hasUnexpectedCurve_diminishedPoints_three` |
| Section 2.1 BMSS dual and Lemma 5 | `eval_unexpectedCurvePoly_eq_eval_bmssDualPoly`, `bmssDualPoly_three_eq`, `bmssDualPoly_mem_fatPointIdeal`, `dualLinearSystem_three_basePointFree`, `idealZeroLocus_dualLinearSystem_three`, `admitsUnexpectedMember_dualLinearSystem_three` |
| Section 3 General arrangements `F_m`, `S_m`, `W_m`, `Y_m`, `Z_m` | `prod_fermatLineForm`, `fermatSingularPoints_eq` (`2 ≤ m`), `fermatSingularPoints_one` (`m = 1` boundary; `erratumA_*`), `vanishingIdeal_fermatGrid_eq_span`, `diminishedPoints_eq_fermatSingularPoints_sdiff`, `diminishedGrid_ncard`, `diminishedPoints_ncard` |
| Lemma 6 | `vanishingIdeal_diminishedGrid_eq_span`, `isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid` |
| Lemma 7 | `vanishingIdeal_diminishedPoints_eq_span` (`1 ≤ m`, via `span_yGenPoly_eq_alt`; counterexamples `erratumC_*`), `linearIndependent_zGenPoly` (`2 ≤ m`; `erratumB_not_linearIndependent_zGenPoly_one`), `finrank_idealHomogPiece_vanishingIdeal_diminishedPoints` |
| Theorem 8 (`m ≥ 3`) | `hasUnexpectedCurve_diminishedPoints_ge_three` (generalized in `hasUnexpectedCurve_diminishedPoints` for `m ≥ 2`) |
| Section 3.1 BMSS dual and Lemma 9 | `bmssDualPoly_eq_sum_zGenPoly_mul_dualGenPoly`, `bmssDualPoly_mem_fatPointIdeal`, `dualLinearSystem_basePointFree`, `idealZeroLocus_dualLinearSystem`, `admitsUnexpectedMember_dualLinearSystem` (`2 ≤ m`; `m = 1` counterexamples `erratumB_*` and `not_isBasePointFreeHomogeneous_dualGenPoly_one`) |
