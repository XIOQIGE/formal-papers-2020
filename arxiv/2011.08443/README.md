# Advanced Refinements of Numerical Radius Inequalities

Lean 4 formalization of *Advanced Refinements of Numerical Radius Inequalities* (`arXiv:2011.08443v1`) by Farzaneh Pouladi Najafabadi and Hamid Reza Moradi.

## Formalization Notes

### 1. Theorem 2.1 (eq. (2.1)): Infimum vs. Minimum Attainment over `[0, 1]`

- **Source location**: `main.tex` (`arXiv:2011.08443v1`), Section 2, Theorem 2.1 (eq. (2.1)).
- **Note**: The source paper states
  $$\omega(A) \le \frac{1}{2} \min_{0 \le v \le 1} \left\| |A|^{2(1-v)} + |A^*|^{2v} \right\|$$
  for every bounded linear operator $A \in \mathbb{B}(\mathscr{H})$, obtaining the minimum over $v \in [0, 1]$ from the fixed-$v$ inequality eq. (2.2) without checking that the minimum is attained.
- **Mathematical explanation**: Under the standard unital continuous functional calculus convention $|T|^0 = I$ (which the paper uses in Lemma 1.2 and in the proof of Corollary 2.1 for $\||A|^{2(1-v)}\| = \|A\|^{2(1-v)}$ and $\||A^*|^{2v}\| = \|A\|^{2v}$ across $0 \le v \le 1$), the operator power $v \mapsto |T|^{2v}$ can jump at $v = 0$ when $0 \in \sigma(|T|)$. Specifically, for the $3 \times 3$ weighted shift operator on $\mathbb{C}^3$ (`EuclideanSpace ℂ (Fin 3)`) given by
  $$A = \begin{bmatrix} 0 & 1 & 0 \\ 0 & 0 & \tfrac{1}{2} \\ 0 & 0 & 0 \end{bmatrix},$$
  the moduli are $|A| = \mathrm{diag}(0, 1, \tfrac{1}{2})$ and $|A^*| = \mathrm{diag}(1, \tfrac{1}{2}, 0)$. For every $v \in (0, 1)$,
  $$\left\| |A|^{2(1-v)} + |A^*|^{2v} \right\| = \max\!\left(1,\, 1 + 4^{-v},\, 4^{-(1-v)}\right) = 1 + 4^{-v} > \frac{5}{4},$$
  whereas at both endpoints $v \in \{0, 1\}$ the unital convention $|T|^0 = I$ yields
  $$\left\| |A|^2 + I \right\| = \left\| I + |A^*|^2 \right\| = 2.$$
  Consequently, $\inf_{0 \le v \le 1} \||A|^{2(1-v)} + |A^*|^{2v}\| = 5/4$, while every $v \in [0, 1]$ produces a value strictly greater than $5/4$, so no minimum over $[0, 1]$ exists for this operator.
- **Lean counterexample**: `Papers.arxiv_2011_08443.exists_not_isMinOn_norm_rpow_modulus_add_finThree` in `Papers/arxiv_2011_08443/LinearRefinements.lean` proves both that `sInf` over `Set.Icc 0 1` equals `5 / 4` and that no `v₀ ∈ Set.Icc 0 1` minimizes the function on `[0, 1]`.
- **Amended formalization and attainment conditions**:
  - `Papers.arxiv_2011_08443.numericalRadius_le_half_sInf_norm_rpow_modulus_add` proves the sharp bound with `sInf` over `Set.Icc 0 1` in place of `\min`.
  - `Papers.arxiv_2011_08443.isMinOn_norm_rpow_modulus_add_of_isStarNormal` proves attainment at `v = 1 / 2` (with value `2 * ‖A‖`) whenever `IsStarNormal A`.
  - `Papers.arxiv_2011_08443.exists_isMinOn_norm_rpow_modulus_add_of_isUnit` proves attainment on `Set.Icc 0 1` whenever `A` is invertible (`IsUnit A`).

## Source & Attribution

- **Title**: *Advanced Refinements of Numerical Radius Inequalities*
- **Authors**: Farzaneh Pouladi Najafabadi and Hamid Reza Moradi
- **Copyright**: Copyright © 2020 Farzaneh Pouladi Najafabadi and Hamid Reza Moradi (retained under the source license; no separate copyright string appears in `main.tex`).
- **Source**: [https://arxiv.org/abs/2011.08443v1](https://arxiv.org/abs/2011.08443v1) (`arXiv:2011.08443v1`, submitted 2020-11-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and adaptations are provided without warranties of any kind (see Section 5 of the CC BY 4.0 license).
- **Modifications / Adaptation Notice**: `Papers/arxiv_2011_08443.lean`, `Papers/arxiv_2011_08443/*.lean`, and `Papers/arxiv_2011_08443/README.md` are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable theorems, propositions, lemmas, corollaries, remarks, and numerical examples from Sections 1–2 of `main.tex` (`arXiv:2011.08443v1`) are formalized on genuine bounded Hilbert-space operators `H →L[ℂ] H` and `EuclideanSpace ℂ (Fin 3)` under standard Lean axioms.
- **Theorem 2.1 infimum repair**: In eq. (2.1), the paper writes $\min_{0 \le v \le 1} \||A|^{2(1-v)} + |A^*|^{2v}\|$, which is not always attained under unital functional calculus $|T|^0 = I$ for non-invertible operators (see `## Formalization Notes`). The formalization proves the sharp infimum statement using `sInf` over `Set.Icc 0 1`, together with attainment proofs for normal and invertible operators and a compiling `3 × 3` counterexample to general attainment.
- **Routine explicit hypotheses**: The Section 1 monotone functional-calculus norm identity `ContinuousLinearMap.norm_cfc_modulus_of_monotoneOn` explicitly includes `[Nontrivial H]` and `ContinuousOn f (Set.Ici 0)` (needed when $f(0) > 0$ on $\{0\}$ and for continuous functional calculus). Theorem 2.2 (`Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_cfc_pow_four_add`) omits the redundant nonnegativity condition on `f, g` since the squared functional-calculus terms are automatically positive.

## Section-to-Module Mapping

| Source item (`arXiv:2011.08443v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Sec. 1 remark (`‖f(|A|)‖ = f(‖A‖)`) | `ContinuousLinearMap.norm_cfc_modulus_of_monotoneOn` | `PaperLib.Analysis.PositiveOperator.Basic` |
| Sec. 1 eq. (1.1) norm equivalence & equalities | `ContinuousLinearMap.half_opNorm_le_numericalRadius`, `ContinuousLinearMap.numericalRadius_le_opNorm`, `Papers.arxiv_2011_08443.numericalRadius_eq_opNorm_of_isStarNormal`, `Papers.arxiv_2011_08443.numericalRadius_eq_half_opNorm_of_sq_eq_zero` | `PaperLib.Analysis.InnerProductSpace.NumericalRange`, `Papers.arxiv_2011_08443.Preliminaries` |
| Sec. 1 eq. (1.2) (Berger's power inequality) | `Papers.arxiv_2011_08443.numericalRadius_pow_le` | `Papers.arxiv_2011_08443.Preliminaries` |
| Sec. 1 eq. (1.3), eq. (1.5) | `Papers.arxiv_2011_08443.numericalRadius_le_half_add_sqrt_norm_sq`, `Papers.arxiv_2011_08443.numericalRadius_sq_le_half_norm_modulus_sq_add` | `Papers.arxiv_2011_08443.Preliminaries` |
| Sec. 1 eq. (1.4) | `ContinuousLinearMap.numericalRadius_le_half_norm_modulus_add` | `PaperLib.Analysis.InnerProductSpace.KatoInequality` |
| Sec. 1 eq. (1.6) | `Papers.arxiv_2011_08443.quarter_norm_modulus_sq_add_le_numericalRadius_sq` | `Papers.arxiv_2011_08443.Preliminaries` |
| Sec. 1 Lemma 1.1 | `ContinuousLinearMap.norm_add_le_half_add_sqrt_of_nonneg`, `ContinuousLinearMap.norm_modulus_sq_add_adjoint_modulus_sq_le` | `PaperLib.Analysis.PositiveOperator.Basic` |
| Sec. 1 Lemma 1.2 | `ContinuousLinearMap.norm_inner_le_norm_cfc_modulus_mul`, `Papers.arxiv_2011_08443.norm_inner_le_sqrt_re_inner_rpow_modulus_mul` | `PaperLib.Analysis.InnerProductSpace.KatoInequality`, `Papers.arxiv_2011_08443.Preliminaries` |
| Sec. 2 Theorem 2.1 (eq. (2.1), eq. (2.2)) | `Papers.arxiv_2011_08443.numericalRadius_le_half_norm_rpow_modulus_add_sub`, `Papers.arxiv_2011_08443.numericalRadius_le_half_sInf_norm_rpow_modulus_add`, `Papers.arxiv_2011_08443.isMinOn_norm_rpow_modulus_add_of_isStarNormal`, `Papers.arxiv_2011_08443.exists_isMinOn_norm_rpow_modulus_add_of_isUnit`, `Papers.arxiv_2011_08443.exists_not_isMinOn_norm_rpow_modulus_add_finThree` | `Papers.arxiv_2011_08443.LinearRefinements` |
| Sec. 2 Example 2.1 | `Papers.arxiv_2011_08443.ex21Operator`, `Papers.arxiv_2011_08443.ex21Operator_def`, `Papers.arxiv_2011_08443.ex21Operator_apply`, `Papers.arxiv_2011_08443.ex21_half_norm_modulus_add`, `Papers.arxiv_2011_08443.ex21_half_sInf_norm_rpow_modulus_add`, `Papers.arxiv_2011_08443.ex21_strict_refinement` | `Papers.arxiv_2011_08443.LinearRefinements` |
| Sec. 2 Corollary 2.1 & Remark 2.1 | `Papers.arxiv_2011_08443.numericalRadius_le_quarter_add_sqrt_rpow_modulus`, `Papers.arxiv_2011_08443.numericalRadius_le_half_add_norm_rpow_half_le_sq` | `Papers.arxiv_2011_08443.LinearRefinements` |
| Sec. 2 Theorem 2.2 (eqs. (2.3)–(2.5)) | `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_cfc_pow_four_add` | `Papers.arxiv_2011_08443.QuadraticRefinements` |
| Sec. 2 Remark 2.2 & Remark 2.3 (eq. (2.7)) | `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_rpow_modulus_add`, `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_modulus_sq_add`, `Papers.arxiv_2011_08443.numericalRadius_sq_eq_quarter_norm_modulus_sq_add_of_isStarNormal` | `Papers.arxiv_2011_08443.QuadraticRefinements` |
| Sec. 2 Corollary 2.2 (eq. (2.8), eq. (2.9)) | `Papers.arxiv_2011_08443.norm_modulus_comp_adjoint_modulus_add_le`, `Papers.arxiv_2011_08443.numericalRadius_le_half_sqrt_norm_modulus_sq_add` | `Papers.arxiv_2011_08443.QuadraticRefinements` |
| Sec. 2 Remark 2.4 (eq. (2.10)) & Remark 2.5 | `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_modulus_sq_add_le_numericalRadius`, `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_modulus_sq_add_add_numericalRadius_sq` | `Papers.arxiv_2011_08443.QuadraticRefinements` |
| Sec. 2 Proposition 2.1 (eq. (2.11)) | `Papers.arxiv_2011_08443.norm_add_le_sqrt_norm_modulus_sq_add` | `Papers.arxiv_2011_08443.QuadraticRefinements` |
| Sec. 2 Theorem 2.3 (eqs. (2.13)–(2.14)) | `Papers.arxiv_2011_08443.quarter_norm_modulus_sq_add_le_half_sqrt_numericalRadius_pow_four` | `Papers.arxiv_2011_08443.QuadraticRefinements` |
