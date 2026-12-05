# Formalization of `arXiv:2012.11173v1`: *Zeros of hypergeometric functions in the $p$-adic setting*

Complete Lean 4 formalization of Neelam Saikia, *Zeros of hypergeometric functions in the $p$-adic setting*, The Ramanujan Journal (2022), DOI `10.1007/s11139-022-00646-5`, [`arXiv:2012.11173v1`](https://arxiv.org/abs/2012.11173v1).

## Source & Attribution

- **Title**: *Zeros of hypergeometric functions in the $p$-adic setting*
- **Author(s)**: Neelam Saikia
- **Copyright**: Copyright © 2022 Neelam Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11173v1 (`arXiv:2012.11173v1`); DOI: https://doi.org/10.1007/s11139-022-00646-5; The Ramanujan Journal (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in this formalization are proved unconditionally inside `namespace Papers.arxiv_2012_11173` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero open-conjecture assumptions. In particular, the Gross–Koblitz formula (Theorem 4.6), Morita's multiplication formula (eq. `(4.10)`), and the Hasse–Davenport product relation (Theorem 4.4 / eq. `(4.7)`) are proved completely under standard Lean axioms.

Every compiled definition, lemma, proposition, theorem, and corollary from `main.tex` (`arXiv:2012.11173v1`) is formalized. Remarks 2.4, 3.3, and 3.5 share the theorem counter in `main.tex` and consist of informal commentary (mentioning Artin's primitive root conjecture in Section 2, an open irreducibility question in Section 3, and a comparison between Corollary 3.4 and Corollary 2.9).

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2012_11173.lean`](Papers/arxiv_2012_11173/) | Root export umbrella | Re-exports all four paper modules |
| [`Papers/arxiv_2012_11173/Defs.lean`](Papers/arxiv_2012_11173/Defs.lean) | Def 1.1, `${_nG_n}(t)$`, `${_n\widetilde{G}_n}(t)$`, Sec. 3–5 auxiliary objects (incl. eq. `(4.5)`) | `padicHypergeom`, `padicG`, `padicGTilde`, `polyFTilde`, `betaFactor`, `alphaConst`, `deltaIndicator`, `greeneBinom`, `charSumB`, `charSumA` |
| [`Papers/arxiv_2012_11173/Preliminaries.lean`](Papers/arxiv_2012_11173/Preliminaries.lean) | Section 4 (Lemmas 4.1–4.3, Thm 4.4 / eq. `(4.7)`, eqs `(4.8)`–`(4.9)`, Prop 4.5, Thm 4.6, eqs `(4.10)`–`(4.12)`, eq. `(5.16)`, Lemma 4.7) | `sum_mulChar_eq_ite`, `gaussSum_mul_gaussSum_inv`, `jacobiSum_eq_gaussSum_div_add`, `prod_gaussSum_hasseDavenport`, `gaussSum_mul_quadraticChar_hasseDavenport`, `pow_div_gcd_eq_one_iff_exists_pow_eq`, `card_filter_pow_eq_zmod_of_pow_eq_one`, `grossKoblitz_gaussSum`, `moritaGamma_mul_formula`, `floor_mul_div_sub_one`, `floor_half_sub_mul_div_sub_one`, `floor_neg_two_mul_div_sub_one` |
| [`Papers/arxiv_2012_11173/FamilyG.lean`](Papers/arxiv_2012_11173/FamilyG.lean) | Section 2 & Section 5 (Props 5.1–5.2, Thm 2.1, Cor 2.2, Thm 2.3, Cors 2.5–2.10) | `charSumB_eq_of_exists_pow`, `charSumB_eq_mul_padicG`, `padicG_eq_sum_of_pow_div_gcd`, `padicG_eq_zero_of_pow_div_gcd_ne_one`, `padicG_mem_Icc`, `padicG_three_eq_zero_iff_of_mod_three_eq_one`, `padicG_three_eq_zero_iff_of_mod_three_ne_one`, `padicG_three_one`, `padicG_three_of_mod_three_eq_one`, `padicG_three_of_mod_three_eq_two`, `padicG_eq_zero_of_even_ne_one`, `padicG_one_ne_zero_of_even`, `padicG_ne_zero_of_odd_ne_one`, `padicG_one_eq_zero_of_odd`, `infinite_primes_padicG_one_eq_zero_of_odd`, `padicG_of_odd_coprime`, `infinite_primes_padicG_neg_one_eq_zero_of_even`, `padicG_prime_sub_one_eq`, `nonVacuity_padicG_witnesses` |
| [`Papers/arxiv_2012_11173/FamilyGTilde.lean`](Papers/arxiv_2012_11173/FamilyGTilde.lean) | Section 3 & Section 5 (Props 5.3–5.4, Thm 3.1, Cor 3.2 (1)–(4), Cor 3.4) | `charSumA_eq`, `charSumA_eq_mul_padicGTilde`, `padicGTilde_eq`, `padicGTilde_three_one`, `padicGTilde_three_eq_zero_of_irreducible`, `padicGTilde_three_of_unique_root`, `padicGTilde_three_of_three_roots`, `padicGTilde_eq_zero_iff_of_even`, `padicGTilde_ne_zero_of_even`, `nonVacuity_padicGTilde_witnesses` |
