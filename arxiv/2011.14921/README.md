# A Nice Involution for Multivariable Polynomial Rings (`arXiv:2011.14921`)

## Source & Attribution

- **Title**: *A nice involution for multivariable polynomial rings*
- **Author(s)**: Wiland Schmale
- **Copyright**: Copyright © 2020 Wiland Schmale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.14921 (`arXiv:2011.14921`); arXiv math.AC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, recursive determinant identities, proofs, and the main
involution theorem of Wiland Schmale's preprint (`main.tex`) for an
arbitrary commutative ring $R$ and number of variables $n \ge 1$ (and trivially $n = 0$ as well).
All declarations are proved in Lean 4 using only standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`), with no external axioms or `sorry`s.

## Module Map

All paper-specific definitions and theorems live in `namespace Papers.arxiv_2011_14921` and are
re-exported by `Papers/arxiv_2011_14921.lean`:

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2011_14921/ToeplitzMatrix.lean` | Banded Toeplitz matrices $T(k)$, modified first-column matrices, principal minors $m_k = \det T(k)$, and low-order formulas | `toeplitzEntry`, `toeplitzMat`, `firstColToeplitzMat`, `varSeq`, `toeplitzMatrix`, `firstColMatrix`, `minorPoly`, `toeplitzMatrix_eq_submatrix_castLE`, `minorPoly_one_eq_X`, `minorPoly_two_eq_X`, `minorPoly_three_eq_X` |
| `Papers/arxiv_2011_14921/Recursions.lean` | First-column determinant expansion by row-0 Laplace expansion, mutual recursions (1) and (2), and sharpness checks | `det_firstColToeplitzMat`, `det_firstColMatrix`, `det_toeplitzMat_eq_sum`, `seq_eq_sum_det_toeplitzMat`, `minorPoly_eq_sum`, `varSeq_eq_sum`, `minorPoly_zero_ne_sum_Icc_zero`, `exists_seq_ne_sum_of_zero_ne_one` |
| `Papers/arxiv_2011_14921/Involution.lean` | Substitution endomorphism $\varphi(x_k) = m_k$, inductive involution proof, algebra equivalence, and nontriviality witnesses | `toeplitzPhi`, `toeplitzPhiRingHom`, `toeplitzPhi_varSeq`, `toeplitzPhi_minorPoly`, `toeplitzPhi_comp_self`, `toeplitzPhi_involutive`, `toeplitzPhiEquiv`, `toeplitzPhi_ne_id_of_two_le` |
