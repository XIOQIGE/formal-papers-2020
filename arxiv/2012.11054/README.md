# Invariant Conformal Killing-Yano $2$-Forms on Five-Dimensional Lie Groups

Lean 4 formalization of `arXiv:2012.11054v1` (*"Invariant Conformal Killing-Yano $2$-forms on five
dimensional Lie Groups"*, Andrea Cecilia Herrera and Marcos Origlia, 2020) in
`namespace Papers.arxiv_2012_11054`, proved under standard Lean axioms.

## Formalization Notes

This note records minor typographical and parameter-domain discrepancies encountered while
formalizing *Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups*
(`arXiv:2012.11054v1`, Andrea Cecilia Herrera and Marcos Origlia, 2020) in Lean 4, together with
the compiled Lean 4 counterexample theorems and corresponding formalized statements.

### 1. Section 3, Example 1 (`main.tex` line 425)

- **Printed formula**: On the $4$-dimensional metric Lie algebra
  $(\mathbb{R} \times \mathfrak{e}(2), \langle\cdot,\cdot\rangle_t)$ with orthogonal basis
  $\{e_1, f_1, e_2, f_2\}$ of squared norms $t > 0$, Example 1 writes
  $S e_1 = f_1,\; S e_2 = a_2 f_2$ for nonzero $a_1, a_2 \in \mathbb{R}$ and then states
  $[e_1, f_1]_\mu = 2 t a_1^{-1} \xi$ and $\omega = a_1 t\, e^1 \wedge f^1 + a_2 t\, e^2 \wedge f^2$.
- **Note**: Under $\mu(x, y) = -2\langle S^{-1} x, y\rangle$, setting $S e_1 = f_1$ yields
  $[e_1, f_1]_\mu = 2 t \xi$ rather than $2 t a_1^{-1} \xi$ whenever $a_1 \neq 1$; the factor
  $a_1$ was omitted in $S e_1 = a_1 f_1$.
- **Compiled Lean 4 verification**:
  - Counterexample at $t = 1, (a_1, a_2) = (2, 1)$:
    `Papers.arxiv_2012_11054.example1_printed_coeff_counterexample`.
  - Formalized Example 1 with $S e_1 = a_1 f_1, S e_2 = a_2 f_2$:
    `Papers.arxiv_2012_11054.example1_brackets` and
    `Papers.arxiv_2012_11054.example1_twoForm`.

### 2. Section 3, Theorem 3.2 and Table 1 (`main.tex` lines 591, 604)

- **Printed parameter conditions**: Theorem 3.2 states that every $5$-dimensional metric Lie
  algebra admitting a strict CKY tensor with central associated vector is isometrically isomorphic
  to one and only one of the metric Lie algebras in Table 1, where Row 7
  ($\mathfrak{d}'_{4,\delta/2} \oplus_\mu \mathbb{R}\xi$) lists $\delta > 0,\; c \neq 0$ (with
  $\|e_i\|^2 = \|f_i\|^2 = t$, forcing $t > 0$) and Row 8
  ($\mathbb{R}^4 \oplus_\mu \mathbb{R}\xi$) lists $a_1, a_2 > 0$.
- **Note**:
  1. In Row 7, replacing $c$ by $-c$ negates $S$ and $\mu$, and the map fixing $\mathfrak{h}$ and
     sending $\xi \mapsto -\xi$ is an isometric Lie isomorphism between the parameter values $c$
     and $-c$.
  2. In Row 8, swapping $(e_1, f_1) \leftrightarrow (e_2, f_2)$ is an isometric Lie isomorphism
     between $(a_1, a_2)$ and $(a_2, a_1)$.
- **Compiled Lean 4 verification**:
  - Isometric symmetries and concrete non-uniqueness witnesses:
    `Papers.arxiv_2012_11054.table1Row7_isIsometricLieIsomorphic_neg_c`,
    `Papers.arxiv_2012_11054.counterexample_table1Row7_neg_c_nonunique`,
    `Papers.arxiv_2012_11054.table1Row8_isIsometricLieIsomorphic_swap`, and
    `Papers.arxiv_2012_11054.counterexample_table1Row8_swap_nonunique`.
  - Sharp intra-row uniqueness on $c > 0$ (Row 7) and $0 < a_2 \le a_1$ (Row 8) in Theorem 3.2:
    `Papers.arxiv_2012_11054.table1Row7_isIsometricLieIsomorphic_iff`,
    `Papers.arxiv_2012_11054.table1Row8_isIsometricLieIsomorphic_iff`, and
    `Papers.arxiv_2012_11054.centerDimOne_classification_5d`.

### 3. Section 5.1, Table 3 (`main.tex` lines 1308, 1332)

- **Printed formula**: In Table 3, the strict CKY $2$-forms on
  $(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})$ ($0 < r < s$, Row 2)
  and $(\mathbb{R}^2 \times \mathfrak{sl}(2,\mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})$
  ($0 < s < r$, Row 3) print the $x^* \wedge y^*$ coefficient as
  $-\frac{2(s^2 + 2r^2)}{s(s^2 - r^2)^3}$.
- **Note**: Pulling back the canonical strict CKY $2$-form on $\mathfrak{g}_{r,s}$ along the
  explicit isometric Lie isomorphism of Section 5.1 yields the $x^* \wedge y^*$ coefficient
  $-\frac{2(s^4 + 2r^4)}{s(s^2 - r^2)^3}$ (matching $r = s$ at $s^4 + 2r^4$ vs. $s^2 + 2r^2$ only
  when $r = s = 1$). For general parameters, the printed $2$-form does not satisfy the CKY
  equation.
- **Compiled Lean 4 verification**:
  - Counterexamples on `r2Su2Lie 1 2` ($r = 1, s = 2$) and `r2Sl2Lie 2 1` ($r = 2, s = 1$):
    `Papers.arxiv_2012_11054.table3_row2_printed_not_cky` and
    `Papers.arxiv_2012_11054.table3_row3_printed_not_cky`.
  - Pullback formulas and Theorem 5.4 classification with `r2Su2CKYForm` and `r2Sl2CKYForm`:
    `Papers.arxiv_2012_11054.r2Su2ToGrsEquiv_pullback_grsCKYForm`,
    `Papers.arxiv_2012_11054.r2Sl2ToGrsEquiv_pullback_grsCKYForm`, and
    `Papers.arxiv_2012_11054.higherCenter_classification_5d`.

## Source & Attribution

- **Title**: *Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups*
- **Author(s)**: Andrea Cecilia Herrera, Marcos Origlia
- **Copyright**: Copyright © 2020 Andrea Cecilia Herrera, Marcos Origlia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11054 (`arXiv:2012.11054v1`); arXiv math.DG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

The paper classifies $5$-dimensional real metric Lie algebras $(\mathfrak{g}, \langle\cdot,\cdot\rangle)$
admitting left-invariant strict conformal Killing-Yano (CKY) $2$-forms (equivalently, skew-symmetric
endomorphisms $T : \mathfrak{g} \to \mathfrak{g}$ satisfying
$(\nabla_x T)y + (\nabla_y T)x = 2\langle x, y\rangle \xi - \langle \xi, x\rangle y - \langle \xi, y\rangle x$
with $\xi \neq 0$) according to the center $\mathfrak{z}$ of $\mathfrak{g}$, and computes the full
vector spaces $\mathcal{CKY}^2(\mathfrak{g})$, $\mathcal{KY}^2(\mathfrak{g})$,
$*\mathcal{KY}^2(\mathfrak{g})$, and $\mathcal{CKY}^3(\mathfrak{g})$ across all resulting families:

1. **Central associated vector ($\xi \in \mathfrak{z}$, $\dim \mathfrak{z} = 1$, Section 3)**:
   Via the Andrada–Dotti central extension correspondence (Theorem 3.1), `[ABM, Lemma 3.7]`, and the
   classification of $4$-dimensional metric Lie algebras carrying invertible parallel skew-symmetric
   endomorphisms (`[Herrera, Section 3]`, proved directly here), Theorem 3.2 classifies all such
   $5$-dimensional metric Lie algebras into eight pairwise non-isometric families (Table 1) and
   establishes explicit isometric Lie equivalences to the eight `[AFV]` models
   $\mathfrak{g}_3, \mathfrak{g}_2, \mathfrak{g}_8^{1/\lambda}, \mathfrak{g}_4, \mathfrak{g}_5,
   \mathfrak{g}_6, \mathfrak{g}_7^\delta, \mathfrak{h}_5$ (Table 2), together with their Sasakian
   specializations and unimodularity properties (Remark 3.1).
2. **Higher-dimensional center ($\dim \mathfrak{z} > 1$, Sections 4–5)**:
   When $\dim \mathfrak{z} > 1$, Proposition 4.4 reduces the strict CKY equations on
   $\dim \mathfrak{z} > 1$ to the explicit inner-product and bracket system of Lemma 4.3,
   Lemma 5.1 rules out $\dim \mathfrak{z} = 3$ (and $\dim \mathfrak{z} \ge 4$ forces $\mathfrak{g}$
   to be abelian, contradicting Lemma 2.3), and Theorem 5.4 proves $\dim \mathfrak{z} = 2$ and
   classifies all solutions into the two-parameter model $\mathfrak{g}_{r,s}$ ($r, s > 0$) and hence
   into the three pairwise non-isometric unimodular non-Sasakian families
   $(L_{5,9}, \langle\cdot,\cdot\rangle_r)$,
   $(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})$ ($0 < r < s$), and
   $(\mathbb{R}^2 \times \mathfrak{sl}(2,\mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})$
   ($0 < s < r$) of Table 3.
3. **Full CKY $2$-form and $3$-form spaces (Section 6)**:
   On $5$-dimensional central extensions ($\xi \in \mathfrak{z}$), Proposition 6.1 and Theorem 6.2
   establish $\mathcal{KY}^2(\mathfrak{g}) = 0$,
   $*\mathcal{KY}^2(\mathfrak{g}) = \mathcal{CKY}^2(\mathfrak{g})$, and
   $\dim \mathcal{CKY}^2(\mathfrak{g}) = 1$. When $\dim \mathfrak{z} > 1$, Propositions 6.3–6.4,
   Theorem 6.5, Corollary 6.6, and Remarks 6.3 and 6.5 prove
   $\mathcal{KY}^2(\mathfrak{g}) = 0$, $*\mathcal{KY}^2(\mathfrak{g}) = 0$, and
   $\dim \mathcal{CKY}^2(\mathfrak{g}) = 1$ (so
   $\mathcal{CKY}^2(\mathfrak{g}) \neq \mathcal{KY}^2(\mathfrak{g}) + *\mathcal{KY}^2(\mathfrak{g})$,
   as emphasized in Remark 6.3, and analogously for $3$-forms via Hodge star duality) and compute
   all spaces explicitly for the three Table 3 families.

## Source-to-Lean Correspondence

| Paper Reference | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| §1 Eq. `(1)`, `CKY` / `KY` / `*KY` $p$-forms | `Defs.lean` | `IsCKYForm`, `IsKYForm`, `IsStarKYForm`, `ckyFormSubmodule`, `kyFormSubmodule`, `starKyFormSubmodule` |
| §2 Eq. `(3)`–`(4)` | `CKYTensors.lean` | `IsCKYWith`, `IsCKY`, `IsKY`, `IsStrictCKY`, `ckyVector`, `isCKY_iff_mem_ckyFormSubmodule` |
| §2 Hodge star duality & smooth Lie group left-invariant bridge | `GeneralStructure.lean` | `ckyFormHodgeStarEquiv`, `kyFormHodgeStarEquiv`, `starKyFormHodgeStarEquiv`, `leftInvariantTwoFormOfEnd`, `leftInvariantTwoFormOfEnd_isLeftInvariant` |
| §2 Prop. 2.1, Thm. 2.2, Rem. 2.1, Lem. 2.3 | `GeneralStructure.lean` | `IsCKYWith.eq_ckyVector`, `IsCKYWith.apply_eq_zero`, `IsCKYWith.ker_eq_span`, `IsCKYWith.restrictOrthogonalEquiv`, `IsCKYWith.odd_finrank`, `IsCKYWith.metricLeviCivita_self`, `IsStrictCKY.unitRescale`, `IsCKYWith.exists_mem_commutator_inner_ne_zero` |
| §3 Eq. `(5)`, Thm. 3.1, `[ABM, Lem. 3.7]`, Eq. `(6)` | `CentralExtension.lean` | `CentralExtLieAlgebra`, `centralExtEnd_isCKYWith`, `centralExtEquivOfCenter_isIsometricLieEquiv`, `center_eq_span_of_isCKYWith`, `IsKY.isParallelEnd_of_finrank_eq_four`, `centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds` |
| §3 `[Herrera, §3]` $4$D parallel skew-symmetric classification | `FourDimKahler.lean`, `FourDimParallel.lean` | `FourDimAdaptedBasis`, `IsFourDimParallelClass`, `exists_fourDimParallelBasis`, `isFourDimParallelClass_iff` |
| §3 Example 1, Table 1, Rem. 3.1 (Sasakian) | `CenterDimOneModels.lean` | `Table1Row1`–`Table1Row8`, `table1Row1_twoForm`–`table1Row8_twoForm`, `example1_brackets`, `example1_twoForm`, `table1Row1_isSasakianMetricLieAlgebra`–`table1Row8_isSasakianMetricLieAlgebra` |
| §3 Thm. 3.2 pairwise non-isometry & parameter uniqueness | `CenterDimOneBaseInvariants.lean`, `CenterDimOneInvariants.lean`, `CenterDimOne.lean` | `table1Row1_isIsometricLieIsomorphic_iff`–`table1Row8_isIsometricLieIsomorphic_iff`, `centerDimOne_classification_5d`, `centerDimOne_classification_5d_twoForm`, `centerDimOne_classification_5d_converse` |
| §3 Table 2 & Rem. 3.1 unimodularity | `CenterDimOneTable2.lean`, `CenterDimOne.lean` | `g3Lie`–`h5Lie`, `table1_table2_correspondence`, `g3Lie_isUnimodular`, `h5Lie_isUnimodular`, `g2Lie_not_isUnimodular`–`g7Lie_not_isUnimodular` |
| §4 Lem. 4.1, Lem. 4.2, Lem. 4.3, Prop. 4.4 | `GeneralStructure.lean`, `HigherCenterGeneral.lean` | `IsSasakianMetricLieAlgebra.finrank_center_le_one`, `IsCKYWith.mem_center_orthogonal`, `IsCKYWith.not_mapsTo_center`, `isCKYWith_of_center_equations`, `isStrictCKY_of_center_equations_unit` |
| §5 Lem. 5.1, Lem. 5.2, Lem. 5.3 | `HigherCenterGeneral.lean`, `HigherCenterGrs.lean` | `not_exists_isStrictCKY_of_finrank_center_eq_three`, `grsLie`, `exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie`, `isUnimodular_of_exists_isStrictCKY`, `isStrictCKY_unique_up_to_smul`, `grsLie_isIsometricLieIsomorphic_iff` |
| §5.1 Models $L_{5,9}$, $\mathbb{R}^2 \times \mathfrak{su}(2)$, $\mathbb{R}^2 \times \mathfrak{sl}(2,\mathbb{R})$, Rem. 5.2, Table 3, Rem. 5.3, Thm. 5.4 | `HigherCenterModels.lean`, `HigherCenterClassification.lean` | `l59Lie`, `r2Su2Lie`, `r2Sl2Lie`, `r2Su2Lie_inner_Z1_X_ne_zero`, `r2Sl2Lie_inner_Z1_X_ne_zero`, `l59CKYForm`, `r2Su2CKYForm`, `r2Sl2CKYForm`, `l59Lie_not_isSasakianMetricLieAlgebra`, `r2Su2Lie_not_isSasakianMetricLieAlgebra`, `r2Sl2Lie_not_isSasakianMetricLieAlgebra`, `higherCenter_classification_5d`, `higherCenter_classification_5d_converse` |
| §6 Prop. 6.1, Thm. 6.2, Rem. 6.1 | `CentralExtensionRigidity.lean`, `CenterDimOne.lean` | `IsCKYWith.isClosedForm_of_mem_center_dim_five`, `ckySpace_dim_five_of_isCKYWith_center`, `ckySpace_dim_five_of_strictCKY_center`, `table1_ckySpace`, `mem_center_of_isCKYWith_center_dim_five` |
| §6 Prop. 6.3, Prop. 6.4, Thm. 6.5, Rem. 6.3, Cor. 6.6, Rem. 6.5 | `VectorSpaceCKY.lean`, `HigherCenterTable3Spaces.lean` | `not_isClosedForm_of_isStrictCKY_higher_center`, `grsLie_isKY_eq_zero`, `grsLie_isParallelEnd_eq_zero`, `ckySpace_dim_five_of_isStrictCKY_higher_center`, `cky3Space_dim_five_of_isStrictCKY_higher_center`, `table3_ckySpace_two_and_three_forms` |

## Statement Discrepancies

Minor typographical and parameter-domain discrepancies in Example 1 (`main.tex` line 425), Table 1
Rows 7–8 (`main.tex` lines 591, 604), and Table 3 Rows 2–3 (`main.tex` lines 1308, 1332) are
documented in `README.md` (`## Formalization Notes`) together with compiled counterexamples
(`example1_printed_coeff_counterexample`, `counterexample_table1Row7_neg_c_nonunique`,
`counterexample_table1Row8_swap_nonunique`, `table3_row2_printed_not_cky`, and
`table3_row3_printed_not_cky`).
