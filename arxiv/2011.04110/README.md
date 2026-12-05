# Constituents of Graded Lie Algebras of Maximal Class and Chain Lengths of Thin Lie Algebras

Lean 4 formalization of Sandro Mattarei, *Constituents of graded Lie algebras of maximal class and chain lengths of thin Lie algebras*, `arXiv:2011.04110v1` (*Commun. Algebra* 50 (2022), 726–739).

## Source & Attribution

- **Title**: *Constituents of graded Lie algebras of maximal class and chain lengths of thin Lie algebras*
- **Author(s)**: Sandro Mattarei
- **Copyright**: Copyright © 2020 Sandro Mattarei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.04110 (`arXiv:2011.04110v1`); Commun. Algebra 50 (2022), 726-739
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in `Chain_lengths.tex` (`arXiv:2011.04110v1`) are formalized in `namespace Papers.arxiv_2011_04110` on Mathlib's `GradedLieAlgebra` and `LieModule.lowerCentralSeries` carriers under standard Lean axioms.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2011_04110.lean`](Papers/arxiv_2011_04110/) | Top-level module re-exporting all formalization submodules. |
| [`Preliminaries.lean`](Papers/arxiv_2011_04110/Preliminaries.lean) | Iterated Lie brackets (`iterBracket`), generalized Jacobi identity (`generalized_jacobi`, Eq. (1)), prime-power binomial congruences (`first_chain_odd_cases`, Lemma 1 / `\ref{lemma:first_chain}` / Eq. (2)), and Lucas-type binomial identities (`signed_choose_symm_prime_pow`, Eq. (3)). |
| [`GradedDefinitions.lean`](Papers/arxiv_2011_04110/GradedDefinitions.lean) | Graded Lie algebras of maximal class (`IsGradedLieAlgebraOfMaximalClass`), diamonds (`IsDiamond`), thin Lie algebras (`IsThinLieAlgebra`), second diamond degree (`secondDiamondDegree`), metabelianity (`IsMetabelian`, `IsQuotientLCSMetabelian`), lower central series compatibility, and two-step centralizer bases (Section 1). |
| [`Constituents.lean`](Papers/arxiv_2011_04110/Constituents.lean) | Constituent lengths (`firstConstituentLength`, `constituentLength`), lower bound `constituentLength_ge_half` (Lemma 3 / `\ref{lemma:constituent_bound}`), first constituent lengths (`first_constituent_length`, Theorem 4 / `\ref{thm:first_constituent}`), and general constituent lengths (`any_constituent_length`, Theorem 5 / `\ref{thm:any_constituent}`) in positive characteristic (Sections 2–3). |
| [`ThinDiamonds.lean`](Papers/arxiv_2011_04110/ThinDiamonds.lean) | Standard thin bases (`IsStandardThinBasis`), parity and bracket identities at the second diamond, chain-length parameter bounds, and second diamond degree possibilities (`second_diamond_degree_cases` and `second_diamond_degree_char_two`, Theorem 6 / `\ref{thm:first_chain}` / Section 4). |
| [`ChainLengths.lean`](Papers/arxiv_2011_04110/ChainLengths.lean) | Chain lengths and bounds when $L / L^k$ is metabelian (`secondDiamondChainLength_eq_pred_of_two_mul_sub_one_of_odd_char`, `secondDiamondChainLength_bounds_of_char_two`, `secondDiamondChainLength_bounds_of_prime_pow`, `secondDiamondChainLength_eq_two_of_eq_five`, Section 4 `\ref{sec:second_diamond}` lines 818–852). |
| [`Examples.lean`](Papers/arxiv_2011_04110/Examples.lean) | Concrete infinite-dimensional filiform graded Lie algebra of maximal class (`FiliformMaxClass`) over arbitrary fields, $\mathbb{Q}$, and $\mathbb{F}_3$. |

## Main Formalized Results

- **Lemma 1 (`\ref{lemma:first_chain}`)**: `Papers.arxiv_2011_04110.first_chain_odd_cases` (`Preliminaries.lean`)
- **Lemma 3 (`\ref{lemma:constituent_bound}`)**: `Papers.arxiv_2011_04110.constituentLength_ge_half` (`Constituents.lean`)
- **Theorem 4 (`\ref{thm:first_constituent}`)**: `Papers.arxiv_2011_04110.first_constituent_length` and `Papers.arxiv_2011_04110.exists_first_constituent_length` (`Constituents.lean`)
- **Theorem 5 (`\ref{thm:any_constituent}`)**: `Papers.arxiv_2011_04110.any_constituent_length` (`Constituents.lean`)
- **Theorem 6 (`\ref{thm:first_chain}`)**: `Papers.arxiv_2011_04110.second_diamond_degree_cases` and `Papers.arxiv_2011_04110.second_diamond_degree_char_two` (`ThinDiamonds.lean`)
- **Section 4 Chain-Length Bounds (`\ref{sec:second_diamond}`, lines 818–852)**: `Papers.arxiv_2011_04110.secondDiamondChainLength_eq_pred_of_two_mul_sub_one_of_odd_char`, `Papers.arxiv_2011_04110.secondDiamondChainLength_bounds_of_char_two`, `Papers.arxiv_2011_04110.secondDiamondChainLength_bounds_of_prime_pow`, and `Papers.arxiv_2011_04110.secondDiamondChainLength_eq_two_of_eq_five` (`ChainLengths.lean`)
