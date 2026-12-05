# Class groups of real cyclotomic fields (`arXiv:2011.07409v1`)

Lean 4 formalization of *Class groups of real cyclotomic fields* by Mohit Mishra, Rene Schoof, and Lawrence C. Washington (`arXiv:2011.07409v1`; *Monatshefte für Mathematik*, 2021, DOI `10.1007/s00605-020-01499-0`).

## Scope

Every numbered theorem, lemma, proposition, and corollary of the paper—including both independent proofs of Theorem 1—is formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no megatheorem dependencies. In addition, the external results of Yamamoto (1970) / Weinberger (1973) (odd-order elements in class groups of real quadratic fields) and Uchida (1974) ($2$-power-order elements in class groups of cyclic cubic fields) invoked in Section 3 are proved from scratch under standard Lean axioms.

In Section 4 (*Remarks*), the field embeddings $\mathbb{Q}(\sqrt{105}) \hookrightarrow \mathbb{Q}(\zeta_{420})^+$, $\mathbb{Q}(\sqrt{55}) \hookrightarrow \mathbb{Q}(\zeta_{220})^+$, the irreducibility and square discriminant $1456^2 = (4 \cdot 91)^2$ of $x^3 - 44x^2 + 524x - 944$, and the general norm non-surjectivity theorem when $q \mid h(F)$ and $h(E) = 1$ are formally proved; the cited numerical class-number evaluations from J. C. Miller's thesis (2015) and F. van der Linden's tables (1982) are not recomputed in Lean.

## Source Correspondence

| Paper result | Compiled source location | Lean declaration (`Papers.arxiv_2011_07409.*`) |
|---|---|---|
| **Theorem 1** | Section 1 (`main.tex:67–69`) | `thm1` |
| **Theorem 1 (First proof, pairwise non-containing)** | Section 1 (`main.tex:74–75`), Section 3 (`main.tex:146–170`) | `thm1_first_proof` |
| **Theorem 1 (Second proof, unramified at $S$)** | Section 1 (`main.tex:75–77`), Section 6 (`main.tex:333–340`) | `thm1_second_proof_unramified_at`, `thm1_second_proof` |
| **Lemma 2** | Section 2 (`main.tex:81–98`) | `lemma2_classGroup_compositum_contains`, `exists_compositum_subgroup_pi_zmod` |
| **Proposition 3** | Section 2 (`main.tex:100–142`) | `prop3_surjective_relNorm_qPrimary`, `prop3_surjective_relNorm_qPrimary_hom` |
| **Yamamoto–Weinberger (cited)** | Section 3 (`main.tex:152–153`) | `exists_infinitely_many_realQuadratic_classGroup_element_order` |
| **Uchida (cited)** | Section 3 (`main.tex:159`) | `exists_infinitely_many_cyclicCubic_classGroup_element_order_pow_two` |
| **Section 4 Remarks (i)–(iii)** | Section 4 (`main.tex:172–186`) | `nonempty_algHom_sqrt105_realCyclotomic420`, `nonempty_algHom_sqrt55_realCyclotomic220`, `cubic91Poly`, `irreducible_cubic91Poly`, `discr_cubic91Poly`, `not_surjective_relNorm_qPart_of_classNumber_eq_one_of_dvd` |
| **Theorem 4** | Section 5 (`main.tex:192–194`, `226–232`) | `thm4_pow_finrank_mem_range_relNorm`, `thm4_exponent_quotient_range_relNorm_dvd` |
| **Proposition 5** | Section 5 (`main.tex:199–220`) | `prop5_gal_maxAbelianFiniteUnramifiedExt_pow_eq_one`, `prop5_exponent_gal_maxAbelianFiniteUnramifiedExt_dvd` |
| **Corollary 6** | Section 5 (`main.tex:221–225`) | `cor6_gal_maxAbelianUnramifiedExt_pow_eq_one`, `cor6_exponent_gal_maxAbelianUnramifiedExt_dvd` |
| **Proposition 7** | Section 6 (`main.tex:283–306`) | `prop7_tateCohomology_negOne_classGroup_subquotient`, `prop7_classGroup_subquotient` |
| **Corollary 8** | Section 6 (`main.tex:314–331`) | `cor8_classGroup_cyclotomicField_subgroup` |
| **Corollary 9** | Section 6 (`main.tex:333–340`) | `cor9_classGroup_realCyclotomicField_subgroup` |

## Module Structure

- `Papers/arxiv_2011_07409/RealCyclotomic.lean`: maximal real cyclotomic fields $\mathbb{Q}(\zeta_n)^+$, Galois group $(\mathbb{Z}/n\mathbb{Z})^\times / \{\pm 1\}$, degree $\varphi(n)/2$, and unramifiedness away from $n$.
- `Papers/arxiv_2011_07409/FieldExtensions.lean`: Lemma 2 on class groups of linearly disjoint Galois composita and its finite-family generalization.
- `Papers/arxiv_2011_07409/CyclotomicNorms.lean`: genus-theoretic exponent bounds (Proposition 5, Corollary 6), norm-image exponent theorem (Theorem 4), and $q$-primary norm surjectivity (Proposition 3).
- `Papers/arxiv_2011_07409/Remarks.lean`: Section 4 sharpness examples for Proposition 3.
- `Papers/arxiv_2011_07409/YamamotoRealQuadratic.lean`: self-contained proof of the Yamamoto–Weinberger theorem on real quadratic fields with prescribed odd-order ideal classes.
- `Papers/arxiv_2011_07409/UchidaCubic.lean`: self-contained proof of Uchida's theorem on cyclic cubic fields with prescribed $2$-power-order ideal classes.
- `Papers/arxiv_2011_07409/IdelicCohomologyDiagram.lean`: diagrams (1) and (2) in Tate cohomology and Dirichlet unit-rank bounds.
- `Papers/arxiv_2011_07409/TateNakayamaSchur.lean`: Tate–Nakayama isomorphism $\widehat{H}^{-1}(G, C_K) \simeq H_2(G, \mathbb{Z})$ and semilocal idele cohomology generator bounds.
- `Papers/arxiv_2011_07409/LocalSchurRank.lean`: local Schur multiplier rank bounds over $\mathbb{Q}_v$ ($r_v \le 1$ for odd $v$, $r_2 \le 3$).
- `Papers/arxiv_2011_07409/CohomologyClassGroup.lean`: Proposition 7, Corollary 8, and Corollary 9.
- `Papers/arxiv_2011_07409/MainTheorem.lean`: both independent proofs of Theorem 1 (Sections 3 and 6).

## Source & Attribution

- **Title**: *Class groups of real cyclotomic fields*
- **Author(s)**: Mohit Mishra, Rene Schoof, Lawrence C. Washington
- **Copyright**: Copyright © 2021 Mohit Mishra, Rene Schoof, Lawrence C. Washington (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07409 (`arXiv:2011.07409v1`); DOI: https://doi.org/10.1007/s00605-020-01499-0; *Monatshefte für Mathematik* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Mohit Mishra, Rene Schoof, Lawrence C. Washington, *Class groups of real cyclotomic fields*, `arXiv:2011.07409v1` (*Monatshefte für Mathematik*, 2021, DOI `10.1007/s00605-020-01499-0`).

- **Corollary 9 (distinctness of the primes $p_1, \dots, p_t$)**: In `main.tex` (Section 6, line 333), the statement of Corollary 9 writes that $f$ is "the product of $t$ primes that are congruent to $1$ modulo $2M$", without repeating the word "distinct" that appears in Corollary 8 (`main.tex`, line 314) and is used in the proof's Chinese remainder theorem decomposition of $(\mathbb{Z}/f\mathbb{Z})^\times / \{\pm 1\}$ (`main.tex`, lines 337–339). Without pairwise distinctness the conclusion does not hold in general (for instance, taking $p_1 = \dots = p_t = 5$ gives a cyclic Galois group $(\mathbb{Z}/5^t\mathbb{Z})^\times / \{\pm 1\}$). Accordingly, `cor9_classGroup_realCyclotomicField_subgroup` includes the hypothesis `(hp_inj : Function.Injective p)`.
