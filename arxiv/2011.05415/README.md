# Formalization of `arXiv:2011.05415`

Lean 4 formalization of Piotr Miska, *A note on $p$-adic denseness of quotients of values of quadratic forms* (`arXiv:2011.05415`).

## Formalization Notes

No statement discrepancies were found in any compiled theorem, lemma, corollary, or remark of Piotr Miska, *A note on $p$-adic denseness of quotients of values of quadratic forms* (`arXiv:2011.05415`, `main.tex`). Every stated result holds as written and is formalized without modifying its mathematical hypotheses or conclusions (Theorem 1, Remark 1, Theorem 2, and Remark 3 hold identically for $n = 0$ as well as $n \ge 1$, so the Lean statements omit the redundant `0 < n` guard).

### Minor Typographical Notes in Proofs

For reference, the following minor typographical slips appear inside prose proofs of `main.tex` without affecting any theorem statement or proof validity:

1. **Proof of Lemma 4 (`main.tex`, line 142)**: writes $\mathbb{Q}_2^*/(\mathbb{Q}_2^*)^2$ where $\mathbb{Q}_p^*/(\mathbb{Q}_p^*)^2$ is intended (the order is $4$ for $p > 2$ and $8$ for $p = 2$).
2. **Proof of Lemma 4 (`main.tex`, line 144)**: in the $p = 2$ case of $n = 2$, writes "two quadratic classes" where "four quadratic classes" is intended (as immediately used in the four enumerated cases of lines 146–149).
3. **Proof of Theorem 1 (`main.tex`, lines 161–165)**: line 161 omits "not" in the $n = 1$ summary sentence ("$R(Q(\mathbb{Z}^n))$ is [not] dense in $\mathbb{Q}_p$"), and lines 161–164 abbreviate $b^2 - 4ac$ as $b^2 - ac$ and omit the normalizing factor $p^{-\nu_p(b^2 - 4ac)}$ in the closing recap (both are written in full in the statement of Theorem 1 at lines 74–78).
4. **Proof of Theorem 2 (`main.tex`, line 182)**: in the converse sentence writes "$\mathbb{N} \cap Q(\mathbb{Z}^n) \neq \varnothing$ or $R(Q(\mathbb{Z}^n))$ is dense" where "$\mathbb{N}_+ \cap Q(\mathbb{Z}^n) \neq \varnothing$ and $R(Q(\mathbb{Z}^n))$ is dense" is intended, and at line 187 evaluates $\nu_p(2 B(\mathbf{x}, \mathbf{z}) + p^k Q(\mathbf{z})) = \nu_p(2 B(\mathbf{x}, \mathbf{z}))$ tacitly assuming $2 B(\mathbf{x}, \mathbf{z}) \neq 0$ (when $2 B(\mathbf{x}, \mathbf{z}) = 0$, the valuation is $2k + \nu_p(Q(\mathbf{z}))$, which still tends to $+\infty$).

## Source & Attribution

- **Title**: *A note on $p$-adic denseness of quotients of values of quadratic forms*
- **Author(s)**: Piotr Miska
- **Copyright**: Copyright © 2020 Piotr Miska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05415 (`arXiv:2011.05415`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled theorem, lemma, corollary, and remark in `main.tex` is formalized and proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Quadratic forms are represented on the canonical Mathlib carrier `QuadraticForm R (Fin n → R)` (bridged via an explicit `R`-linear isomorphism `quadraticFormEquivHomogeneousMvPolynomial` to `MvPolynomial.homogeneousSubmodule (Fin n) R 2`), $p$-adic fields and integers on Mathlib's `ℚ_[p]` and `ℤ_[p]`, and local square-class groups and Hilbert-symbol invariants on `TauCeti`'s `SquareClassGroup ℚ_[p]`, `hilbertSymbolForm`, and local quadratic-form representation theorems. All declarations live inside `namespace Papers.arxiv_2011_05415`.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2011_05415`) |
|:--- |:--- |
| Section 1, quotient set $R(A)$ (lines 64–65) | `ratioSet` (`Defs.lean`) |
| Section 1, quadratic forms & nonsingularity (line 62) | `quadraticFormEquivHomogeneousMvPolynomial`, `nondegenerate_iff_det_toMatrix'_ne_zero`, `nondegenerate_int_iff_nondegenerate_padic` (`Defs.lean`) |
| Theorem 1 (, lines 73–79) | `dense_ratioSet_int_iff`, `dense_ratioSet_int_binary_iff`, `dense_ratioSet_mvPolynomial_int_iff` (`MainTheorem.lean`) |
| Lemma 1 (, lines 85–92) | `dense_ratioSet_tfae`, `dense_ratioSet_nat_iff_padicInt`, `dense_ratioSet_int_iff_padicInt`, `dense_ratioSet_nat_iff_int` (`DensityReduction.lean`) |
| Lemma 2 (, lines 98–100) | `ratioSet_padic_eq_ratioSet_padicInt` (`DensityReduction.lean`) |
| Corollary 1 (, lines 109–111) | `ratioSet_padicInt_eq_univ_of_isotropic`, `dense_ratioSet_int_of_isotropic` (`DensityReduction.lean`) |
| Lemma 3 (, lines 119–125) | `range_diff_zero_eq_biUnion_squareClassCoset`, `ratioSet_range_diff_zero_eq_biUnion_squareClassCoset`, `dense_ratioSet_int_iff_ratioSet_padic_eq_univ`, `ratioSet_padic_eq_univ_iff_forall_squareClass` (`DensityReduction.lean`) |
| Lemma 4 (, lines 135–137) | `dense_ratioSet_int_iff_three_le_of_anisotropic` (`MainTheorem.lean`), `ratioSet_range_eq_univ_iff_three_le_of_anisotropic` (`AnisotropicRatioSet.lean`) |
| Section 2 Remark ($\mathbb{Q}_p$ coefficients, lines 169–171) | `dense_ratioSet_padic_iff`, `dense_ratioSet_padic_fin_two_iff`, `dense_ratioSet_padic_fin_two_iff_valuation` (`MainTheorem.lean`) |
| Theorem 2 (, lines 177–179) | `dense_ratioSet_nonneg_int_iff`, `dense_ratioSet_pos_int_iff`, `dense_ratioSet_nonneg_nat_iff`, `dense_ratioSet_pos_nat_iff` (`NonnegativeValues.lean`) |
| Section 3 Remark 1 ($Q = -X_1 X_2$, lines 194–196) | `negMulBinaryForm`, `negMulBinaryForm_pos_inter_nat_eq_empty`, `negMulBinaryForm_pos_inter_int_nonempty`, `dense_ratioSet_pos_int_negMulBinaryForm`, `not_dense_ratioSet_nonneg_nat_negMulBinaryForm` (`MainTheorem.lean`) |
| Section 3 Remark 2 ($\mathbb{Q}$ coefficients, lines 198–200) | `dense_ratioSet_nonneg_rat_int_iff`, `dense_ratioSet_pos_rat_int_iff`, `dense_ratioSet_nonneg_rat_nat_iff`, `dense_ratioSet_pos_rat_nat_iff` (`NonnegativeValues.lean`) |

## Modules

- `Papers/arxiv_2011_05415.lean`: umbrella entry point re-exporting all five modules.
- `Papers/arxiv_2011_05415/Defs.lean`: ratio sets, coordinate base change, nondegeneracy bridges, binary discriminant, and the homogeneous degree-$2$ multivariate-polynomial isomorphism.
- `Papers/arxiv_2011_05415/DensityReduction.lean`: continuity of $p$-adic quadratic forms, Lemmas 1–3, Corollary 1, and openness of quadratic classes in $\mathbb{Q}_p$.
- `Papers/arxiv_2011_05415/AnisotropicRatioSet.lean`: square-class counting and sumset arguments for anisotropic forms, binary isotropy via discriminant squareness, and explicit $p$-adic squareness criteria.
- `Papers/arxiv_2011_05415/NonnegativeValues.lean`: Theorem 2 and the rational-coefficient remark on quotients of nonnegative and positive integer values.
- `Papers/arxiv_2011_05415/MainTheorem.lean`: Lemma 4, Theorem 1 (in `QuadraticForm` and `MvPolynomial` forms), the $\mathbb{Q}_p$-coefficient remark, the $Q = -X_1 X_2$ separating example, and concrete intended-domain witnesses.
