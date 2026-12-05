# Extensions of $\omega$-Regular Languages (`arXiv:2002.09393`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Mikołaj Bojańczyk, Edon Kelmendi,
Rafał Stefański, and Georg Zetzsche, *"Extensions of $\omega$-Regular Languages"*
(`arXiv:2002.09393`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero megatheorems. All declarations live under
`namespace Papers.arxiv_2002_09393` and are exported via `Papers/arxiv_2002_09393.lean`.

## Source & Attribution

- **Title**: *Extensions of $\omega$-Regular Languages*
- **Author(s)**: Mikołaj Bojańczyk, Edon Kelmendi, Rafał Stefański, Georg Zetzsche
- **Copyright**: Copyright © 2020 Mikołaj Bojańczyk, Edon Kelmendi, Rafał Stefański, Georg Zetzsche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.09393 (`arXiv:2002.09393`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results (1:1 Mapping to Source)

All line references are to the compiled LaTeX source `main.tex`
(`arXiv:2002.09393`). Every Lean declaration below lives in `namespace Papers.arxiv_2002_09393`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1 (`L147–L150`): `MSO+L`, closure under Boolean ops, letter-to-letter maps/preimages, and Büchi's theorem | `MSOPlusLFormula`, `MSOPlusLDefinable`, `msoDefinable_iff_isRegular`, `msoPlusLDefinable_iff_closure`, `msoPlusLDefinable_trans` | `Logic.lean`, `BuchiMSO.lean`, `IntroExamples.lean` |
| Example 1.1 (`ex:singleton`, `L154–L160`): singleton `L = {w}` adds unary predicate `w` | `MSOPlusUnaryDefinable`, `msoPlusSingleton_iff_msoPlusUnary` | `IntroExamples.lean` |
| Example 1.2 (`ex:u-language`, `L162–L168`): `MSO+U` vs `MSO+langU` | `MSOPlusUFormula`, `MSOPlusUDefinable`, `langU`, `langUStrict`, `msoPlusUDefinable_iff_msoPlusLangUDefinable` | `Defs.lean`, `Logic.lean`, `MSOPlusU.lean` |
| Example 1.3 (`ex:ultimately-periodic`, `L170–L176`): ultimately periodic words `P`, `MSO+U ⊆ MSO+P`, undecidability of `MSO+P` | `langP`, `langU_definable_in_msoPlusP`, `msoPlusP_of_msoPlusLangU`, `undecidable_msoPlusP` | `Defs.lean`, `IntroExamples.lean`, `Undecidability.lean` |
| Neutral letter (`L178–L182`) | `HasNeutralLetter`, `HasNeutralLetter.cons_iff`, `HasNeutralLetter.insert_at_iff` | `Defs.lean` |
| **Theorem 1.4 (`th:mso el`, `L184–L188`)**: undecidability of `MSO+L` for non-regular `L` with a neutral letter | `not_exists_decider_msoPlusL`, `undecidable_msoPlusL`, `undecidable_msoPlusL_sat` | `Undecidability.lean` |
| Example 1.5 (`ex:u-neutral`, `L190–L193`): neutral-letter padding `U'`, equivalence `MSO+U = MSO+langU = MSO+langU'`, undecidability | `langU'`, `hasNeutralLetter_langU'`, `msoPlusLangUDefinable_iff_msoPlusLangU'Definable`, `msoPlusUDefinable_iff_msoPlusLangU'Definable`, `undecidable_msoPlusLangU'` | `Defs.lean`, `MSOPlusU.lean`, `Undecidability.lean` |
| **Theorem 2.1 (`thm:finite`, `L206–L213`)**: Boolean-closed full trios of finite words containing a non-regular language contain the arithmetic hierarchy | `InArithmeticHierarchy`, `IsFullTrio`, `IsBooleanClosed`, `eqLenLang_mem_of_nonRegular`, `re_mem_of_eqLenLang`, `arithmeticHierarchy_subset_of_booleanClosedFullTrio`, `inArithmeticHierarchy_of_isSigma`, `inArithmeticHierarchy_of_isPi`, `mem_of_booleanClosedFullTrio_of_isSigma` | `Defs.lean`, `FiniteFullTriosBase.lean`, `FiniteFullTriosEqLen.lean`, `FiniteFullTriosGrid.lean`, `FiniteFullTrios.lean` |
| Section 3 right-congruence invariance (`L260–L269`) | `omegaRightCongruence`, `finite_quotient_omegaRightCongruence_of_msoPlusLDefinable`, `finite_quotient_omegaRightCongruence_langU` | `Congruences.lean`, `RightCongruenceRemarks.lean` |
| Section 3 counterexamples (`L264–L278`): prime-period language & Arnold congruence on `U` | `primePeriodicLang`, `subsingleton_quotient_omegaRightCongruence_primePeriodicLang`, `not_isRegular_primePeriodicLang`, `arnoldCongruence`, `finite_quotient_arnoldCongruence_langU`, `not_isRegular_langU`, `not_isRegular_langUStrict` | `Congruences.lean` |
| **Theorem 3.1 (`thm:omega-congruence`, `L282–L290`)**: `ω`-regularity iff existence of a finite-index `ω`-congruence | `IsConcatCongruence`, `RecognizesOmegaLang`, `IsOmegaCongruence`, `isRegular_iff_exists_finiteIndex_omegaCongruence` | `Congruences.lean` |
| **Lemma 3.2 (`lem:congruence`, `L302–L304`)**: eliminating concatenation-congruence condition (1) | `exists_omegaCongruence_of_recognizes`, `isRegular_iff_exists_finiteIndex_recognizes` | `Congruences.lean` |
| **Definition 4.1 (`L365–L394`) & Lemma 4.2 (`lem:congruence-game`, `L397–L402`)**: congruence game and characterization of `U` | `DuplicatorWins`, `duplicatorWins_iff_mem_langU`, `CongGameSem`, `congGameSem_iff_mem_langU` | `CongruenceGame.lean` |
| **Corollary 4.3 (`cor:u`, `L427–L429`)**: `MSO+U ⊆ MSO+L` whenever `L` is non-regular with a neutral letter | `langU_definable_in_msoPlusL`, `langUStrict_definable_in_msoPlusL`, `msoPlusLDefinable_of_msoPlusLangU`, `msoPlusU_subset_msoPlusL` | `CongruenceGameFormula.lean`, `MSOPlusU.lean` |
| **Theorem 5.1 (`thm:full trios`, `L453–L464`)**: Boolean-closed full trios of words of length `≤ ω` contain loop representations of the arithmetic hierarchy | `WordLeOmega`, `LangLeOmega`, `homLeOmega`, `IsFullTrioLeOmega`, `IsBooleanClosedLeOmega`, `loopRep`, `markedLoopRep`, `markedLoopRep_mem_of_booleanClosedFullTrioLeOmega`, `loopRep_mem_of_booleanClosedFullTrioLeOmega`, `loopRep_mem_of_booleanClosedFullTrioLeOmega_of_isSigma` | `Defs.lean`, `OmegaFullTrios.lean` |
| Section 5 right-congruence remark (`L477–L483`): `finRightCongrLeOmegaClass` is a proper Boolean-closed full trio containing `U` with only regular finite parts | `leOmegaRightCongruence`, `finRightCongrLeOmegaClass`, `isFullTrioLeOmega_finRightCongrLeOmegaClass`, `isBooleanClosedLeOmega_finRightCongrLeOmegaClass`, `langU_mem_finRightCongrLeOmegaClass`, `isRegular_finPart_of_mem_finRightCongrLeOmegaClass`, `eqLenLang_notMem_finRightCongrLeOmegaClass` | `RightCongruenceRemarks.lean` |
| Section 5 pure `ω`-language analog (`L485–L490`) | `omegaHomImage`, `omegaHomPreimage`, `IsFullTrioOmega`, `IsBooleanClosedOmega`, `markedLoopRep_mem_of_booleanClosedFullTrioOmega`, `loopRep_infPart_mem_of_booleanClosedFullTrioOmega` | `OmegaFullTrios.lean` |
| Cited upstream results (proved unconditionally in Lean) | Büchi's theorem (`msoDefinable_iff_isRegular`); BPT (2016) Theorem 1.1 (`not_exists_decider_msoPlusU`, `undecidable_msoPlusU`); BPT (2016) Lemma 3.2 (`exists_msoPlusU_padded_markedLoopRep`) | `BuchiMSO.lean`, `UndecidabilityU.lean`, `MarkedLoopComplete.lean` |
| Non-degenerate joint-hypothesis non-vacuity witnesses | `nonvacuity_thm_1_4`, `nonvacuity_thm_2_1`, `nonvacuity_thm_3_1`, `nonvacuity_lem_3_2`, `nonvacuity_lem_4_2`, `nonvacuity_cor_4_3`, `nonvacuity_thm_5_1`, `nonvacuity_thm_5_1_omega` | `RightCongruenceRemarks.lean` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.ωSequence`, `Cslib.ωLanguage`, `Cslib.ωLanguage.IsRegular`, `Cslib.Language.IsRegular`, `Cslib.Language.Hom`, `Cslib.Automata.NA.Buchi`, `Cslib.Automata.DA.Buchi`, `Cslib.Automata.NA.FinAcc`, `Cslib.Computability.Languages.Congruences.BuchiCongruence`, and `Cslib.Foundations.Combinatorics.InfiniteGraphRamsey`.
- **`TauCeti`**: `TauCeti.ArithmeticalHierarchy.IsSigma` and `TauCeti.ArithmeticalHierarchy.IsPi` (linked directly to `InArithmeticHierarchy` via `inArithmeticHierarchy_of_isSigma` and `inArithmeticHierarchy_of_isPi`, yielding direct `IsSigma` corollaries of Theorems 2.1 and 5.1).
- **`Mathlib`**: `Language`, `TM0.Machine`, `Computable`, `ComputablePred`, `REPred`, `Primrec`, `Primcodable`, `Fintype`, `Finite`, and `Filter.atTop`.

## Module Structure

- `Papers/arxiv_2002_09393.lean`: root umbrella importing all 29 submodules.
- `Defs.lean`, `Logic.lean`: `WordLeOmega`, `LangLeOmega`, `concatSeq`, `HasNeutralLetter`, `langU`/`langUStrict`/`langP`/`langU'`, `InArithmeticHierarchy`, `IsFullTrio*`, `loopRep`/`markedLoopRep`, and syntax/semantics of `MSO`, `MSO+L`, and `MSO+U`.
- `Congruences.lean`, `BuchiMSO.lean`, `IntroExamples.lean`: Theorem 3.1, Lemma 3.2, Section 3 counterexamples, Büchi's theorem, `MSO+L` closure equivalence, and Examples 1.1 and 1.3.
- `CongruenceGame.lean`, `CongruenceGameFormula.lean`, `UnbCountBetween.lean`, `UnbCountBetweenFormula.lean`, `MSOPlusU.lean`: Definition 4.1, Lemma 4.2, `MSO+L` definability of `U`, `MSO+U = MSO+langU = MSO+langU'` (Examples 1.2 & 1.5), and Corollary 4.3.
- `LocalGrid.lean`, `VectorSequences.lean`, `RowMatch.lean`, `RowMatchFormula.lean`, `GridFormulaCore.lean`, `GridFormulaSoundness.lean`, `GridFormula.lean`, `Undecidability.lean`, `UndecidabilityU.lean`: full unconditional proof of BPT (2016) Theorem 1.1 (undecidability of `MSO+U` via vector-sequence encoding of halting `TM0` computation grids) and Theorem 1.4 (`th:mso el`).
- `MarkedLoopFormula.lean`, `MarkedLoopSoundness.lean`, `MarkedLoopPad.lean`, `MarkedLoopComplete.lean`: full unconditional proof of BPT (2016) Lemma 3.2 (padded `MSO+U` definability of `markedLoopRep L` for every RE language `L`).
- `FiniteFullTriosBase.lean`, `FiniteFullTriosEqLen.lean`, `FiniteFullTriosGrid.lean`, `FiniteFullTrios.lean`: Theorem 2.1 (`thm:finite`) — `{a^n b^n}` construction from any non-regular language via Myhill–Nerode equivalence, `TM0` grid simulation for all RE languages, and arithmetic-hierarchy induction.
- `OmegaFullTrios.lean`: Theorem 5.1 (`thm:full trios`) for `LangLeOmega` and its pure `ω`-language analog.
- `RightCongruenceRemarks.lean`: Section 3 and Section 5 right-congruence invariance remarks (with `finRightCongrLeOmegaClass` and `finRightCongrOmegaClass` as proper Boolean-closed full trios) and unconditional non-degenerate joint-hypothesis non-vacuity witnesses for all headline theorems.

## Implementation Notes

- **Two formulations of `U`**: Example 1.2 (`main.tex` line 165) writes $U = \{a^{k_1} b a^{k_2} b \cdots : \limsup k_i = \infty\}$ (requiring infinitely many $b$'s, formalized as `langUStrict`), whereas Section 4 (`main.tex` line 359) describes $U$ as words with unbounded $a$-blocks (formalized as `langU`). As witnessed by `const_true_mem_langU` and `const_true_notMem_langUStrict`, the two differ at $a^\omega$; both are proved non-regular (`not_isRegular_langU`, `not_isRegular_langUStrict`) and definable in `MSO+L` (`langU_definable_in_msoPlusL`, `langUStrict_definable_in_msoPlusL`), and `MSO+U` is equivalent to `MSO+langU` (`msoPlusUDefinable_iff_msoPlusLangUDefinable`).
- **Separator-marked loop representations in Theorem 5.1**: Because bare loop representations $\{w v^\omega : w \in \Sigma^*, v \in L\}$ are not disjoint on complementary languages (for instance, $a^\omega = (aa)^\omega$ lies in both $\mathrm{loopRep}(\{a\})$ and $\mathrm{loopRep}(\{a\}^c)$), the induction in `OmegaFullTrios.lean` carries separator-marked loop representations `markedLoopRep L = {w (# v)^ω : w ∈ (Option α)^*, v ∈ L}` (whose repeating period `v` is uniquely determined, `markedLoopRep_period_eq`, yielding exact complementation `markedLoopRep_compl`), and then erases `#` (`markedLoopRep_erase_eq_loopRep`) to obtain the exact `loopRep L` statement of Theorem 5.1.
- **Unconditional proofs of cited theorems**: Rather than axiomatizing any external result, Büchi's theorem (`msoDefinable_iff_isRegular`), the undecidability of `MSO+U` (Bojańczyk–Parys–Toruńczyk 2016, Theorem 1.1), and the padded `MSO+U` encoding of RE loop languages (Bojańczyk–Parys–Toruńczyk 2016, Lemma 3.2) are proved completely from scratch in Lean under standard Lean axioms.
