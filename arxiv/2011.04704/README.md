# Domain Semirings United (`arXiv:2011.04704`)

Lean 4 (`v4.36.0`) formalization of Uli Fahrenberg, Christian Johansen, Georg Struth, and Krzysztof Ziemiański, *Domain Semirings United* (`arXiv:2011.04704`). Every definition, lemma, proposition, theorem, corollary, concrete model, and counterexample in the compiled preprint (`main.tex`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Domain Semirings United*
- **Author(s)**: Uli Fahrenberg, Christian Johansen, Georg Struth, Krzysztof Ziemiański
- **Copyright**: Copyright © 2020 Uli Fahrenberg, Christian Johansen, Georg Struth, Krzysztof Ziemiański (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.04704 (`arXiv:2011.04704`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2011_04704` and are re-exported by `Papers/arxiv_2011_04704.lean`. The formalization builds directly on Mathlib's canonical `IdemSemiring`, `Semiring`, `BooleanAlgebra`, `CompleteLattice`, `CompleteBooleanAlgebra`, `Order.Frame`, `IsQuantale`, `GaloisConnection`, `SetRel`, and `Quiver.Path` carriers.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2011_04704/Defs.lean` | Core algebraic structures: `subidentities`, `domSet`, `maxTestSet`, `IsTestAlgebra`, `IsFullDioid`, `IsTestDioidWithPredomain`, `IsTestDioidWithDomain`, `IsDomainSemiring`, `IsAntidomainSemiring`, `BooleanMonoid`, `UnitalQuantale`, `BooleanQuantale`, `IsDomainQuantale`, and dioid induction lemmas. |
| `Papers/arxiv_2011_04704/DomainOps.lean` | Section 2 (*Domain Axioms for Semirings*): Lemmas 2.2, 2.3, 2.5, 2.7, 2.11, 2.13, 2.14, Propositions 2.6 and 2.10, weak locality, domain-algebra distributive lattice structure, and fullness characterizations. |
| `Papers/arxiv_2011_04704/Coincidence.lean` | Sections 3–4 (*Coincidence Result* and *Examples*): Propositions 3.1 and 3.4, Corollary 3.2, Lemma 3.3, Theorem 3.5, Corollary 4.1, finite boolean monoids as boolean quantales, completeness of `Q₁`, and meet-based fullness. |
| `Papers/arxiv_2011_04704/DomainQuantales.lean` | Section 5 (*Domain Quantales*): `domSetCompleteLattice`, `domSetFrame`, Lemma 5.2, and the explicit adjunction predomain `adjPredomain` on boolean quantales with uniqueness. |
| `Papers/arxiv_2011_04704/ModelsAndExamples.lean` | Binary relations (`RelQuantale`), directed-graph finite paths (`PathQuantale`), Examples 2.9, 2.15, and 3.6, weakness and restrictiveness proofs for `d(x) = 1 ⊓ x * ⊤`, empty-inf and sup-noncoincidence witnesses, and joint non-vacuity. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2011_04704.*`) |
| :--- | :--- |
| Def. 2.1 (`main.tex:192-197`, test dioid) | `IsTestAlgebra` |
| Full dioid (`main.tex:188-190`) | `IsFullDioid`, `isFullDioid_iff_isTestAlgebra_subidentities`, `isFullDioid_iff_complemented` |
| Lemma 2.2 (`P:test-meet`, `main.tex:201-203`) | `testAlgebra_mul_eq_inf`, `testAlgebra_mul_isGLB` |
| Lemma 2.3 (`P:galois-aux`, `main.tex:205-211`) | `testAlgebra_le_mul_iff_compl_mul_eq_zero`, `testAlgebra_le_mul_iff_le_mul_top` |
| Def. 2.4 (`D:domain1`, `main.tex:213-225`) | `IsTestDioidWithPredomain`, `IsTestDioidWithDomain` |
| Weak locality (`main.tex:227-229`) | `IsTestDioidWithPredomain.weak_locality`, `IsTestDioidWithDomain.dom_mul_dom` |
| Lemma 2.5 (`P:old-d-props`, `main.tex:235-253`) | `testDioidWithPredomain_iff_lla`, `testDioidWithPredomain_iff_dAdj`, `testDioidWithPredomain_iff_galoisConnection` |
| Prop. 2.6 (`P:old-d-semiring-bool`, `main.tex:260-263`) | `IsTestDioidWithDomain.testAlgebra_eq_maxTestSet`, `IsTestDioidWithDomain.testAlgebra_isGreatest` |
| Lemma 2.7 (`P:old-d-fix`, `main.tex:268-270`) | `IsTestDioidWithDomain.testAlgebra_eq_domSet_eq_range` |
| Def. 2.8 (`main.tex:274-285`, domain semiring) | `IsDomainSemiring`, `IsDomainSemiring.add_idem`, `IsDomainSemiring.toIdemSemiring` |
| Example 2.9 (`ex:lattice1`, `main.tex:303-307`) | `example_lattice1` |
| Prop. 2.10 (`P:max-ds`, `main.tex:309-312`) | `IsDomainSemiring.maxTestSet_subset_domSet`, `IsDomainSemiring.testAlgebra_subset_domSet` |
| Lemma 2.11 (`P:d-adj`, `main.tex:322-332`) | `IsDomainSemiring.dAdj`, `IsDomainSemiring.galoisConnection` |
| Def. 2.12 (`D:antidom`, `main.tex:339-347`) | `IsAntidomainSemiring`, `IsAntidomainSemiring.add_idem`, `IsAntidomainSemiring.toIdemSemiring` |
| Lemma 2.13 (`P:ad-testd`, `main.tex:357-360`) | `IsAntidomainSemiring.toTestDioidWithDomain`, `IsAntidomainSemiring.toTestDioidWithDomain_semiring` |
| Lemma 2.14 (`P:dom-ad`, `main.tex:366-374`) | `IsDomainSemiring.toAntidomainSemiring` |
| Example 2.15 (`ex:lattice2`, `main.tex:375-384`) | `example_lattice2` |
| Prop. 3.1 (`P:tdd-ds`, `main.tex:410-422`) | `IsTestDioidWithDomain.toDomainSemiring`, `IsTestDioidWithDomain.toAntidomainSemiring` |
| Cor. 3.2 (`P:fds-tdd-cor`, `main.tex:432-445`) | `fullDioid_lla_iff_predomain` |
| Lemma 3.3 (`P:fds-tdd-lem`, `main.tex:446-458`) | `fullDioid_of_lla_isTestDioidWithPredomain` |
| Prop. 3.4 (`P:fds-tdd`, `main.tex:460-470`) | `IsDomainSemiring.toTestDioidWithDomain_of_full` |
| Theorem 3.5 (`P:main-thm`, `main.tex:476-479`) | `fullTestDioid_domain_iff_domainSemiring`, `fullDioid_exists_testDioidWithDomain_iff_domainSemiring` |
| Example 3.6 (`ex:locality`, `main.tex:502-510`) | `LocalityEx.example_locality` |
| Boolean monoid & Cor. 4.1 (`P:main-thm-cor1`, `main.tex:521-539`) | `BooleanMonoid`, `BooleanMonoid.isFullDioid`, `booleanMonoid_domain_iff_domainSemiring` |
| Quantales & boolean quantales (`main.tex:541-568`) | `UnitalQuantale`, `BooleanQuantale`, `BooleanMonoid.toBooleanQuantaleOfFintype`, `BooleanQuantale.subidentitiesCompleteBooleanAlgebra`, `booleanQuantale_domain_iff_domainSemiring`, `UnitalQuantale.isFullDioid_of_antidomain_dom_inf_one` |
| Def. 5.1 (`main.tex:591-594`, domain quantale) | `IsDomainQuantale` |
| Lemma 5.2 (`P:d-props-quantale`, `main.tex:600-630`) | `IsDomainQuantale.dom_sSup_domSet`, `IsDomainQuantale.dom_sInf_le`, `IsDomainQuantale.dom_mul_sInf` |
| Empty-inf counterexample (`main.tex:632-642`) | `RelQuantale.relQuantale_dom_mul_sInf_empty_ne` |
| Completeness of `Q_d` (`main.tex:644-649`) | `IsDomainQuantale.domSetCompleteLattice`, `IsDomainQuantale.domSetFrame`, `OmegaPlusTwo.omegaDom_sup_noncoincidence` |
| Adjunction predomain on boolean quantales (`main.tex:650-661`) | `BooleanQuantale.adjPredomain`, `BooleanQuantale.adjPredomain_dAdj`, `BooleanQuantale.adjPredomain_isTestDioidWithPredomain`, `BooleanQuantale.eq_adjPredomain_of_dAdj` |
| Weakness & restrictiveness of `d(x) = 1 ⊓ x * ⊤` (`main.tex:665-692`) | `RelIdWeakEx.example_relId_too_weak`, `RelQuantale.relDom_eq_one_inf_mul_top`, `PathQuantale.pathDom_ne_one_inf_mul_top`, `PathQuantale.exists_pathDom_ne_one_inf_mul_top` |

## Formalization Notes

1. **Suprema in `Q` versus `Q_d` (`main.tex:603, 611–613, 646–648`, `arXiv:2011.04704`)**: As explicitly stated in the proof of Lemma 5.2(1) (`main.tex:611–613`), in an arbitrary domain quantale `(Q, d)` the supremum `⨆ X` is taken in `Q` whereas `⨆ d(X)` is taken in the complete lattice `Q_d` (`IsDomainQuantale.dom_sSup_domSet`, with `sSup_{Q_d} S = d (sSup_Q S)`). In the remark at `main.tex:646–648`, the identity `d (⨆ d(X)) = ⨆ d(X)` holds when `⨆` is taken in `Q_d` (and also in `Q` for every full domain quantale, `IsDomainQuantale.dom_sSup_of_full`), whereas for ambient suprema in `Q` the image `d(X)` need not have its ambient sup inside `Q_d` — matching the following sentence at `main.tex:647–648` ("Yet the sups and infs in `Q_d` need not coincide with those in `Q`") and witnessed formally by `Papers.arxiv_2011_04704.OmegaPlusTwo.omegaDom_sup_noncoincidence`.
2. **Example cross-reference (`main.tex:495`, `arXiv:2011.04704`)**: The remark at `main.tex:495` cites Example 2.15 when noting that `x ≤ 1 → d(x) = x` does not suffice to make `S_d` boolean in arbitrary domain semirings. Consistent with `main.tex:396–398`, it is Example 2.9 (formalized as `Papers.arxiv_2011_04704.example_lattice1`, with `d = id`) that satisfies `x ≤ 1 → d(x) = x` while having non-boolean `S_d`, whereas Example 2.15 (`Papers.arxiv_2011_04704.example_lattice2`) has boolean `S_d = {0, 1} ⊂ S₁`.
3. **Self-contained proofs of cited preliminaries**: All properties cited from Desharnais–Möller–Struth (2006) and Desharnais–Struth (2011) (including Lemmas 2.2, 2.3, 2.5, 2.7, 2.13, Proposition 2.10, and the derivation of `(d1)–(d5)` in Proposition 3.1) are proved directly under standard Lean axioms.
