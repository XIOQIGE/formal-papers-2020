# Pumping Lemmas for Weighted Automata (`arXiv:2001.06272`)

Complete Lean 4 (`v4.36.0`) formalization of *Pumping lemmas for weighted automata* by Agnishom Chattopadhyay, Filip Mazowiecki, Anca Muscholl, and Cristian Riveros (`arXiv:2001.06272`). All five pumping lemmas, all supporting lemmas and claims, all concrete separating examples over $\mathbb{N}_{+,\times}$, $\mathbb{N}_{\min,+}$, and $\mathbb{N}_{\max,+}$, and both Section 7 strict expressiveness hierarchies (`U-WA ⊊ FA-WA ⊊ PA-WA ⊊ WA` and `U-WA ⊊ ℕ_{+,×}`) are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Pumping lemmas for weighted automata*
- **Author(s)**: Agnishom Chattopadhyay, Filip Mazowiecki, Anca Muscholl, Cristian Riveros
- **Copyright**: Copyright © 2020 Agnishom Chattopadhyay, Filip Mazowiecki, Anca Muscholl, Cristian Riveros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.06272 (`arXiv:2001.06272`); arXiv:2001.06272
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Modules

All declarations live in `namespace Papers.arxiv_2001_06272` and are exported through `Papers/arxiv_2001_06272.lean`:

| Module | Contents |
| :--- | :--- |
| `Semirings.lean` | `MaxPlusNat`, `BoolSR`, `BoolInf`, and canonical support semiring homomorphisms (`minPlusToBool`, `maxPlusToBool`, `natInfToBoolInf`) |
| `Defs.lean` | `WeightedAutomaton`, `wordMatrix`, `eval`, accepting runs, `IsTrim`, ambiguity classes (`IsUnambiguous`, `IsFinitelyAmbiguous`, `IsPolynomiallyAmbiguous`), recognizability predicates, `PumpingRep`, `PumpingRefinement`, `IsPartition`, `IsSelectionSet`, `HasLinearSlope`, `IsLinearRefinement`, `pumpSlope`, `IsDecomposable` |
| `Monoids.lean` | Finite Ramsey bound `ramseyBound`, Lemma 2.1 (`lemma_ramsey`, `exists_idempotent_word_factor`), matrix idempotency predicates, and automaton trimming (`trim`, `exists_trim_equiv`) |
| `Decomposition.lean` | Section 2.1 embeddings of unambiguous min-plus and max-plus automata into $\mathbb{N}_{+,\times}$, plus Weber's decomposition of finitely ambiguous weighted automata into finite sums of unambiguous automata |
| `NatSemiring.lean` | Section 3 pumping lemma for $\mathbb{N}_{+,\times}$ (Theorem 3.1, Lemmas 3.2–3.3, Remark 3.4) |
| `FiniteMin.lean` | Section 4 pumping lemma for finite-min / FA-WA over $\mathbb{N}_{\min,+}$ (Theorem 4.1, Lemma 4.2) |
| `PolyTools.lean` | Polynomial growth threshold $\varphi$ (`exists_phi_for_poly`), selection-set covering (`exists_selectionSet_covering`), and the EDA non-looping criterion (`no_nontrivial_cycle_of_polyAmbiguous`) |
| `PolyMatrix.lean` | Lemma 5.2 (`polymatrix_minPlus`, `polymatrix_maxPlus`): eventual affine periodicity of powers of idempotent matrices over $\mathbb{N}_{\min,+}$ and $\mathbb{N}_{\max,+}$ |
| `RunAbstractions.lean` | Run-abstraction decomposition (`runAbstractions`, `eval_pumpWordMulti_eq_sum_runAbstractions`) and polynomial upper bound on run-abstraction counts (`card_runAbstractions_le_poly`) |
| `PolyMinPlus.lean` | Section 5 pumping lemma for PA-WA over $\mathbb{N}_{\min,+}$ (Theorem 5.1) |
| `MaxPlus.lean` | Section 6 pumping lemmas for FA-WA and PA-WA over $\mathbb{N}_{\max,+}$ (Theorems 6.1, 6.3; Claims 6.2, 6.4) |
| `ExampleUtils.lean` | Shared alphabets (`TwoLetter`, `ThreeLetter`), monotonicity PA-WA criterion, `#`-iteration combinator (`hashIter`, `eval_hashIter`), linear upper bounds over $\mathbb{N}_{\min,+}$ and $\mathbb{N}_{\max,+}$, and `expTwo` ($2^{|w|}$) |
| `ExamplesMinPlus.lean` | Examples `f₁` (`ex:in_unambiguous`, `ex:unambiguous_ok`), `f₂` (`ex:min-letter`, `ex:unambiguous`), and `f₃` (`ex:min-a_to_b`, `ex:finite-min`) |
| `ExamplesMinPlusPoly.lean` | Examples `f₄` (`ex:min-b-substrings`, `ex:finite-min2`), `f₅` (`ex:no-poly-ambiguous`, `ex:polynomial`), `f₆` (`ex:polynomial2`), and `strict_hierarchy_minPlus` |
| `ExamplesMaxPlus.lean` | Linear-slope helpers, `g₂`, and `g₃` (`ex:max-a_to_b`) |
| `ExamplesMaxPlusPoly.lean` | `g₄`, `g₅` (`ex:polymax1`), `g₆` (`ex:polymax2`), `strict_hierarchy_maxPlus`, and joint-hypothesis non-vacuity witnesses for all headline theorems |

## Statement Fidelity Table

| Source Item | TeX Location | Lean Declaration (`Papers.arxiv_2001_06272.*`) | Module | Status | Hypotheses Match | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 2.1 linear growth & $2^{\|w\|}$ separation | `main.tex:398` | `exists_linear_bound_minPlus`, `exists_linear_bound_maxPlus`, `expTwo_isRecognisableNatInf`, `expTwo_not_isRecognisableMinPlus`, `expTwo_not_isRecognisableMaxPlus` | `ExampleUtils.lean` | Proved | Exact | Proved for any `[Finite α]` alphabet; `expTwo` over `{a, b}` |
| Section 2.1 U-WA $\subseteq \mathbb{N}_{+,\times}$ | `main.tex:410` | `unambiguous_minPlus_isRecognisableNatInf`, `unambiguous_maxPlus_isRecognisableNatInf` | `Decomposition.lean` | Proved | Exact | Explicit 4-component construction (`edgeWeightAuto`, `initWeightAuto`, `finalWeightAuto`, `rejectInfAuto`) |
| Example 2.2 (`ex:in_unambiguous`) | `main.tex:572` | `f₁`, `f₁_isUnambiguousMinPlus`, `f₁_isRecognisableNatInf` | `ExamplesMinPlus.lean` | Proved | Exact | 3-state unambiguous automaton `W₁` |
| Example 2.3 (`ex:min-letter`) | `main.tex:584` | `f₂`, `W₂`, `f₂_isFinitelyAmbiguousMinPlus` | `ExamplesMinPlus.lean` | Proved | Exact | 2-state FA-WA `W₂` |
| Example 2.4 (`ex:min-a_to_b`) | `main.tex:593` | `f₃`, `f₃_isPolynomiallyAmbiguousMinPlus` | `ExamplesMinPlus.lean` | Proved | Exact | 2-state monotone PA-WA `W₃` |
| Example 2.5 (`ex:min-b-substrings`) | `main.tex:604` | `f₄`, `W₄`, `f₄_isPolynomiallyAmbiguousMinPlus` | `ExamplesMinPlusPoly.lean` | Proved | Exact | 4-state monotone PA-WA `W₄` |
| Example 2.6 (`ex:no-poly-ambiguous`) | `main.tex:611` | `f₅`, `f₅_isRecognisableMinPlus` | `ExamplesMinPlusPoly.lean` | Proved | Exact | Via `hashIter W₂` |
| Lemma 2.1 (`lemma:ramsey`) | `main.tex:632` | `lemma_ramsey`, `exists_idempotent_word_factor` | `Monoids.lean` | Proved | Exact | Explicit `ramseyBound` via multicolor Ramsey induction |
| Theorem 3.1 (Pumping over $\mathbb{N}_{+,\times}$) | `main.tex:673` | `pumping_natInf` | `NatSemiring.lean` | Proved | Exact | Full proof including `∞` handling (`exists_finite_init_trans_natInf`) |
| Example 3.2 (`ex:unambiguous`) | `main.tex:687` | `f₂_not_isRecognisableNatInf`, `f₂_not_isUnambiguousMinPlus` | `ExamplesMinPlus.lean` | Proved | Exact | Application of Theorem 3.1 |
| Example 3.3 (`ex:unambiguous_ok`) | `main.tex:698` | `f₁_pumping_example` | `ExamplesMinPlus.lean` | Proved | Exact | Direct verification of dichotomy for `f₁` with $N = 1$ |
| Lemma 3.2 (`lemma:equiv-pos`) | `main.tex:708` | `equivBoolInf_pos_iff`, `equivBoolInf_pos_iff_full`, `equivBoolInf_eq_top_iff_full` | `NatSemiring.lean` | Proved | Exact | Support equivalence over `BoolInf` |
| Lemma 3.3 (`lemma:nat-idempotent`) | `main.tex:737` | `nat_idempotent_dichotomy` | `NatSemiring.lean` | Proved | Exact | Strict-increase vs. constancy dichotomy for idempotent `D` |
| Remarks 3.4–3.5 | `main.tex:798` | `nat_idempotent_dichotomy_invariance` | `NatSemiring.lean` | Proved | Exact | Invariance under `BoolInf`-equivalent vectors |
| Section 4 Weber decomposition | `main.tex:820` | `finitelyAmbiguous_eq_sum_unambiguous`, `finitelyAmbiguous_minPlus_isFiniteMin` | `Decomposition.lean` | Proved | Exact | Self-contained proof of Weber (1990) decomposition |
| Theorem 4.1 (`theorem:some_min`) | `main.tex:853` | `pumping_finiteMin` | `FiniteMin.lean` | Proved | Exact | Finite-min pumping lemma; applies to FA-WA via `finitelyAmbiguous_minPlus_isFiniteMin` |
| Example 4.2 (`ex:finite-min`) | `main.tex:873` | `f₃_not_isFiniteMinRecognisable`, `f₃_not_isFinitelyAmbiguousMinPlus` | `ExamplesMinPlus.lean` | Proved | Exact | Application of Theorem 4.1 |
| Example 4.3 (`ex:finite-min2`) | `main.tex:880` | `f₄_not_isFiniteMinRecognisable`, `f₄_not_isFinitelyAmbiguousMinPlus` | `ExamplesMinPlusPoly.lean` | Proved | Exact | Application of Theorem 4.1 |
| Lemma 4.2 (Plus-only pumping) | `main.tex:923` | `plus_only_pump_strict` | `FiniteMin.lean` | Proved | Exact | Strict increase when pumping all `+`-labeled factors |
| Theorem 5.1 (PA-WA over $\mathbb{N}_{\min,+}$) | `main.tex:981` | `pumping_polyAmbiguous_minPlus` | `PolyMinPlus.lean` | Proved | Exact | Full proof via `PolyTools`, `PolyMatrix`, `RunAbstractions` |
| Example 5.2 (`ex:polynomial`) | `main.tex:1005` | `f₅_not_isPolynomiallyAmbiguousMinPlus` | `ExamplesMinPlusPoly.lean` | Proved | Exact | Application of Theorem 5.1 |
| Example 5.3 (`ex:polynomial2`) | `main.tex:1018` | `f₆`, `f₆_isRecognisableMinPlus`, `f₆_not_isPolynomiallyAmbiguousMinPlus` | `ExamplesMinPlusPoly.lean` | Proved | Exact | Via `hashIter W₄` and Theorem 5.1 |
| Lemma 5.2 (`lemma:polymatrix`) | `main.tex:1043` | `polymatrix_minPlus`, `polymatrix_maxPlus` | `PolyMatrix.lean` | Proved | Exact | Proved for both $\mathbb{N}_{\min,+}$ and $\mathbb{N}_{\max,+}$ via skeleton compression |
| Theorem 6.1 (`thm:fin_max_plus`) | `main.tex:1239` | `pumping_finAmbiguous_maxPlus` | `MaxPlus.lean` | Proved | Exact | Proved for all $n$ (strictly strengthening $n \ge N$) |
| Example 6.2 (`ex:max-a_to_b`) | `main.tex:1263` | `g₃`, `W₃Max`, `g₃_isPolynomiallyAmbiguousMaxPlus`, `g₃_not_isFinitelyAmbiguousMaxPlus` | `ExamplesMaxPlus.lean` | Proved | Exact | Application of Theorem 6.1 |
| Example 6.3 (longest `b`-block) | `main.tex:1289` | `g₄`, `W₄Max`, `g₄_isPolynomiallyAmbiguousMaxPlus`, `g₄_not_isFinitelyAmbiguousMaxPlus` | `ExamplesMaxPlusPoly.lean` | Proved | Exact | Application of Theorem 6.1 |
| Claims 6.2 & 6.4 (`clm`, `clm2`) | `main.tex:1335` | `maxPlus_linear_refinement_and_decomposable` | `MaxPlus.lean` | Proved | Exact | Unified dominance characterization of decomposability |
| Theorem 6.3 (`thm:poly_max_plus`) | `main.tex:1371` | `pumping_polyAmbiguous_maxPlus` | `MaxPlus.lean` | Proved | Exact | Full proof via `PolyMatrix`, `RunAbstractions`, `PolyTools` |
| Example 6.5 (`ex:polymax1`) | `main.tex:1389` | `g₅`, `g₅_isRecognisableMaxPlus`, `g₅_not_isPolynomiallyAmbiguousMaxPlus` | `ExamplesMaxPlusPoly.lean` | Proved | Exact | Via `hashIter W₂Max` and Theorem 6.3 |
| Example 6.6 (`ex:polymax2`) | `main.tex:1404` | `g₆`, `g₆_isRecognisableMaxPlus`, `g₆_not_isPolynomiallyAmbiguousMaxPlus` | `ExamplesMaxPlusPoly.lean` | Proved | Exact | Via `hashIter W₃Max` and Theorem 6.3 |
| Section 7 strict hierarchies | `main.tex:1494` | `strict_hierarchy_minPlus`, `strict_hierarchy_maxPlus` | `ExamplesMinPlusPoly.lean`, `ExamplesMaxPlusPoly.lean` | Proved | Exact | Full `U-WA ⊊ FA-WA ⊊ PA-WA ⊊ WA` and `U-WA ⊊ ℕ_{+,×}` over both $\mathbb{N}_{\min,+}$ and $\mathbb{N}_{\max,+}$ |

## Verification

Verified inside this workspace with:

- `lake build`
- `lake exe module-system Papers.arxiv_2001_06272`
- `lake exe axioms --module Papers.arxiv_2001_06272`
- `lake exe runLinter --no-build`
- `cscc-unit verify --slug arxiv-2001.06272 --no-bundle`
