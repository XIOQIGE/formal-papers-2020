# Translation-Invariant Interpolation of Parametric Dictionaries

Formalization in Lean 4 of Frédéric Champagnat and Cédric Herzet, *Translation-invariant interpolation of parametric dictionaries* (`arXiv:2011.14452v1`).

## Source & Attribution

- **Title**: Translation-invariant interpolation of parametric dictionaries
- **Authors**: Frédéric Champagnat and Cédric Herzet
- **Copyright**: Copyright © 2020 Frédéric Champagnat and Cédric Herzet (retained under the source license)
- **Source**: https://arxiv.org/abs/2011.14452 (`arXiv:2011.14452v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of the CC BY 4.0 license at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint, translating its mathematical statements and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, equations, and theorems in Sections I–II of `arXiv:2011.14452v1` (`itwist20iti.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s (the paper's compiled text contains Sections I–II and Theorem 1 only; Eq. (3) is an introductory motivational example and the closing reference to an illustrative Gaussian dictionary experiment has no numerical figures or tables in the preprint):

- **Section I (Parametric dictionaries & low-rank approximations, Eqs. (1)–(2), (4))**: unit-norm dictionaries (`Papers.arxiv_2011_14452.IsUnitNormOn`), translation-invariant inner products (`Papers.arxiv_2011_14452.IsTranslationInvariantOn`), continuous unit-norm translation-invariant dictionaries (`Papers.arxiv_2011_14452.IsParametricDictionary`), and finite rank-$K$ linear approximations (`Papers.arxiv_2011_14452.lowRankAtom`).
- **Section II (Problem statement, remarks, Main Question & Theorem 1, Eqs. (5)–(12))**: exact node interpolation (`Papers.arxiv_2011_14452.InterpolatesOn`), raised-cosine translation-invariant inner-product kernels (`Papers.arxiv_2011_14452.raisedCosineKernel`, `Papers.arxiv_2011_14452.HasRaisedCosineInnerOn`), rank-parity zero-frequency consistency (`Papers.arxiv_2011_14452.IsConsistentDCWeight`), Gram matrices (`Papers.arxiv_2011_14452.gramMatrix`), the closed-form polar construction (`Papers.arxiv_2011_14452.polarCoeff`, `Papers.arxiv_2011_14452.polarBasisVec`, `Papers.arxiv_2011_14452.polarApproxAtom`), both implications and full equivalence of Theorem 1 (`Papers.arxiv_2011_14452.polar_decomposition_forward`, `Papers.arxiv_2011_14452.polar_decomposition_converse`, `Papers.arxiv_2011_14452.exists_lowRankAtom_of_gram_eq`, `Papers.arxiv_2011_14452.polar_decomposition_iff`), and structural properties (continuity, translation invariance, global unit-norm preservation, strict positivity of harmonic weights, and positive semidefiniteness of the induced raised-cosine kernel).
- **Intended-domain witnesses & hypothesis sharpness**: constructive 2D-parameter / higher-dimensional Hilbert-space dictionaries for both even rank ($K = 2, L = 1, \lambda_0 = 0$) and odd rank ($K = 3, L = 1, \lambda_0 = 1/3 > 0$), together with counterexamples demonstrating necessity of the even-rank zero-DC condition and node linear independence.

## Module Structure

| Module | Source Correspondence | Summary |
|:--- |:--- |:--- |
| `Papers.arxiv_2011_14452.Defs` | Section I (Eqs. (1)–(2), (4)), Section II (Eqs. (5)–(9), Section II remarks on translation invariance and positive semidefiniteness) | Parametric dictionary predicates, low-rank approximations, raised-cosine kernels, DC-weight parity consistency, Gram matrices, and positive-semidefiniteness lemmas |
| `Papers.arxiv_2011_14452.PolarDecomposition` | Section II (Main Question, Theorem 1, Eqs. (10)–(12)) | Closed-form construction of basis vectors and harmonic coefficients, forward and converse directions of Theorem 1, full equivalence, and structural corollaries |
| `Papers.arxiv_2011_14452.Witnesses` | Sections I–II (Theorem 1, Eqs. (7), (8), (10)) | Intended-domain 2D-parameter witnesses for even ($K=2$) and odd ($K=3$) ranks and sharpness counterexamples |
