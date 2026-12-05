# On Separation of Level Sets for a Pair of Quadratic Functions (`arXiv:2012.10308`)

Complete Lean 4 formalization of every mathematical definition, example, figure, lemma,
proposition, theorem, and corollary in H.-Q. Nguyen, Y.-C. Chu, and R.-L. Sheu, *On Separation of
level sets for a pair of quadratic functions* (`arXiv:2012.10308`, compiled source
`Sep-level_20210105.tex`).

All declarations live strictly inside `namespace Papers.arxiv_2012_10308`, use canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (including `Matrix.inhomogQuad`,
`Matrix.IsNullspaceMatrix`, `Matrix.pinv`, `_root_.sigNeg` / `_root_.sigPos`,
`Matrix.IsHermitian.eigenvalues`, and `ConnectedComponents`), and are proved **under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero external `megatheorem` axioms and
zero `sorry`s.

## Source & Attribution

- **Title**: *On Separation of level sets for a pair of quadratic functions*
- **Author(s)**: Huu-Quang Nguyen, Ya-Chi Chu, Ruey-Lin Sheu
- **Copyright**: Copyright © 2020 Huu-Quang Nguyen, Ya-Chi Chu, Ruey-Lin Sheu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10308 (`arXiv:2012.10308`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Complete compiled coverage**: Covers Sections 1 and 2 of `Sep-level_20210105.tex` in full.
  Section 3 (*Discussion*) consists solely of informal outlook prose with no mathematical claims.
- **Canonical quadratic representation**: Quadratic functions on `Fin n → ℝ` are represented via
  `Matrix.inhomogQuad A a a₀` with `A.IsSymm`.
- **Non-affine hypothesis in Theorem **: Following the paper's terminology
  distinguishing genuinely quadratic functions (`A ≠ 0`, `B ≠ 0`) from affine functions (as made
  explicit in the proof of  and in ),
  `mutual_separation_of_quad` takes `B ≠ 0` explicitly (`A ≠ 0` is deduced from separation when `g`
  is continuous).
- **Minor typographical notes in **: In `Sep-level_20210105.tex` lines 602
  and 609, `(V^T A V^T)^\dagger` is a typographical extra transpose matching `(V^T A V)^\dagger`
  in equation `(2.23)` of the paper's proof (line 629); line 627 `\preceq 0` in the proof of `(c)`
  matches `V^T A V \succeq 0` in statement `(c)`. The formalization proves the well-typed
  `(Vᵀ * A * V).pinv` and `0 ≤ Vᵀ * A * V` statements matching statement `(c)`.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers.arxiv_2012_10308` | Umbrella module exporting all submodules |
| `Papers.arxiv_2012_10308.Defs` | `Separates`, `IsNonConstantQuad`, `canonicalForm1`–`5`, elementary properties, IVT lemma, sign-change criterion |
| `Papers.arxiv_2012_10308.Examples` | Figures 1–2, Example 1.2, and Example 1.3 |
| `Papers.arxiv_2012_10308.CanonicalForms` | `HasAffineScaledForm`, inertia bounds, diagonalization, reduction to forms `(1.4)`–`(1.8)` |
| `Papers.arxiv_2012_10308.CanonicalLevelSets` | Connectedness and two-component classification of `{< 0}`, `{≤ 0}`, `{= 0}` for canonical forms `(1.4)`–`(1.8)` |
| `Papers.arxiv_2012_10308.LevelSetTopology` | , , , component-count consequences |
| `Papers.arxiv_2012_10308.HyperplaneReduction` | Theorem  and Remark 2.4 |
| `Papers.arxiv_2012_10308.LinearQuadraticCondition` | `SepLQCond` and Lemma  |
| `Papers.arxiv_2012_10308.CheckableCriteria` | Eigenvalue inertia counts, nullspace matrix existence, Corollary  |
| `Papers.arxiv_2012_10308.MutualSeparation` | Theorem , Corollary , non-vacuity witnesses |

## Source Correspondence

| Source item (`Sep-level_20210105.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition  | `Separates`, `separates_def`, `separates_iff` |
| Section 1 properties | `Separates.disjoint_zeroSet`, `Separates.zeroSet_subset_compl`, `Separates.twoSidedSlater`, `Separates.not_isPreconnected`, `Separates.sign_components`, `Separates.natCard_connectedComponents_eq_two_of_zeroSet`, `Separates.sign_on_connectedComponents_of_zeroSet` |
| Figure 1 (, L107, L144–169) | `fig1F`, `fig1G`, `fig1_separates_lt`, `fig1_isPreconnected_eq`, `fig1_not_separates_eq` |
| Figure 2 (, L107, L171–198) | `fig2F`, `fig2G`, `fig2_zeroSet_subset_lt`, `fig2_not_separates_lt`, `fig2_separates_eq` |
| Example 1.2 (unlabeled, L204–205) | `example1F`, `example1G`, `example1G_mat_ne_zero`, `example1G_eq_shift`, `example1_zeroSet_f`, `example1_separates_eq` |
| Example 1.3 (, , L211–289) | `example2F`, `example2G`, `example2_zeroSet_disjoint`, `example2_separates_fg`, `example2_separates_gf`, `example2_mutual_separation` |
| Proposition  | `separates_linear_comb` |
| Canonical forms `(1.4)`–`(1.8)` (–) | `canonicalForm1`–`canonicalForm5`, `exists_canonicalForm_of_isNonConstantQuad` |
| Lemma  | `ivt_sign_of_isPreconnected` |
| Lemma  | `not_isPreconnected_lt_iff_canonicalForm1`, `exists_two_components_lt_of_not_isPreconnected`, `natCard_connectedComponents_lt_le_two`, `natCard_connectedComponents_lt_eq_two_iff`, `not_isPreconnected_le_iff_canonicalForm1`, `exists_two_components_le_of_not_isPreconnected`, `natCard_connectedComponents_le_le_two`, `natCard_connectedComponents_le_eq_two_iff` |
| Remark  | `not_both_hasAffineScaledForm_canonicalForm1_one`, `isPreconnected_neg_le_of_not_isPreconnected_le`, `isPreconnected_le_of_not_isPreconnected_ge`, `not_both_not_isPreconnected_le_ge` |
| Lemma  | `not_isPreconnected_eq_iff_le_or_ge`, `not_isPreconnected_eq_iff_canonicalForm1`, `exists_two_components_eq_of_not_isPreconnected`, `natCard_connectedComponents_eq_le_two`, `natCard_connectedComponents_eq_eq_two_iff` |
| Proposition  | `separates_zeroSet_iff` |
| Theorem  | `separation_reduce_linear` |
| Remark 2.4 (unlabeled, L533–535) | `neg_smul_add_eq_affine_of_eq_smul` |
| Lemma  | `SepLQCond`, `sepLQCond_of_separates`, `separation_LQ_condition_iff`, `separates_zeroSet_iff_separates_le_or_neg_le` |
| Corollary  | `sigNeg_eq_card_eigenvalues_neg`, `sigPos_eq_card_eigenvalues_pos`, `exists_nullspaceBasis_of_ne_zero`, `separates_affine_iff_checkable_of_basis`, `separates_affine_iff_checkable`, `checkable_nonvacuity_witness` |
| Theorem  | `mutual_separation_of_quad` |
| Corollary  | `two_sides_linear_comb_quad`, `two_sides_linear_comb_affine_left`, `two_sides_linear_comb_affine_right`, `two_sides_linear_comb`, `two_sides_linear_comb_quad_witness`, `two_sides_linear_comb_affine_witness` |
