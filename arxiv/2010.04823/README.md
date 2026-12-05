# Formalization of *On some representations of context-free languages* (`arXiv:2010.04823`)

## Source & Attribution

- **Title**: *On some representations of context-free languages*
- **Author(s)**: Krasimir Yordzhev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2010.04823 (`arXiv:2010.04823`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, theorems, and examples in Krasimir Yordzhev, *On some representations of context-free languages* (`arXiv:2010.04823`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in Lean 4 (`v4.36.0`).

The paper characterizes $\varepsilon$-free context-free languages in two ways using the product monoid $W = \Sigma^* \times T$, where $T = \langle \mathcal{N} \cup \mathcal{N}' \mid AA' = \varepsilon \rangle$:

1. **Transition diagrams (Section 2, Definition 1 & Theorem 1):** Given an $\varepsilon$-free grammar $\Gamma$ in Chomsky normal form, a labeled directed graph $G_\Gamma$ on $V = \mathcal{N} \cup \{Z\}$ is constructed whose walks from $A \in \mathcal{N}$ to $Z$ with monoid label $\langle \alpha, \varepsilon \rangle$ correspond exactly to words $\alpha \in L(\Gamma, A)$.
2. **Converse diagram characterization & automaton generators (Section 3, Theorem 2, Definitions 2–4 & Theorem 3):** Conversely, every finite admissible transition diagram $H$ generates a context-free language $L(H, S)$, and every nondeterministic finite automaton generator $\mathcal{Y} = \langle \Sigma, \mathcal{N}, Z, V, S, W, \delta, \lambda \rangle$ generates an $\varepsilon$-free context-free language $L(\mathcal{Y})$.

## Upstream Carriers Reused

- `Mathlib.Computability.ContextFreeGrammar` (`ContextFreeGrammar`, `ContextFreeRule`, `Language.IsContextFree`)
- `Mathlib.Computability.Language` (`Language`, `Symbol`)
- `Mathlib.Computability.DFA` (`DFA`, `Language.IsRegular`)
- `Mathlib.Algebra.FreeMonoid.Basic` (`FreeMonoid`)
- `Mathlib.Algebra.PresentedMonoid.Basic` (`PresentedMonoid`)
- `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `Cslib.LTS.MTr`)
- `CslibFrontier.Computability.Languages.ChomskyNormalForm` (`Cslib.ChomskyNormalFormGrammar`, `Cslib.ChomskyNormalFormRule`, `derives_iff_of_ne_nil`, `derives_nil_iff`)
- `CslibFrontier.Foundations.Computability.ContextFreeGrammar` (`ContextFreeGrammar.Derives.append`, `Derives.append_split`, `derives_nonterminal_iff`)

## Modules

- [`Papers/arxiv_2010_04823.lean`](Papers/arxiv_2010_04823/): Public umbrella module re-exporting all submodules.
- [`Papers/arxiv_2010_04823/Monoid.lean`](Papers/arxiv_2010_04823/Monoid.lean): Defining relations `dyckRel`, monoids `DyckMonoid` ($T$) and `LabelMonoid` ($W = \Sigma^* \times T$), canonical arc labels (`termLabel`, `pushLabel`, `popLabel`), word-problem resolution via a faithful stack-reduction monoid action, functorial equivalences (`dyckCongr`, `labelCongr`), and the Dyck first-return split (`dyck_first_return_split`).
- [`Papers/arxiv_2010_04823/GraphRep.lean`](Papers/arxiv_2010_04823/GraphRep.lean): Grammar languages `cnfLanguageFrom`, walk labels `HasWalkWithLabel`, `diagramLanguage`, Definition 1 (`grammarDiagram`), admissibility predicates (`IsValidDiagram`, `IsMatchedDiagram`, `IsStrictTheorem2Diagram`), Theorem 1 (`theorem1_mem_cnfLanguageFrom_iff`, `theorem1_cnfLanguageFrom_eq_diagramLanguage`), and Example 1 (`exampleGrammar`, `zeroOneLanguage`, context-freeness and non-regularity).
- [`Papers/arxiv_2010_04823/Automata.lean`](Papers/arxiv_2010_04823/Automata.lean): Grammar reconstruction (`diagramRules`, `diagramToCNFGrammar`), Theorem 2 (`theorem2_diagramLanguage_isContextFree` and specializations), Definition 2 (`CFGAutomaton`), Definition 3 (`CFGAutomaton.GeneratesWord`), Definition 4 (`CFGAutomaton.language`), Theorem 3 (`theorem3_automaton_language_isContextFree`), the free-end variant (`theorem3_freeEnd_isContextFree`), and non-degenerate witnesses (`exampleAutomaton`, `binaryPlusGrammar`, `strictWitness_nonvacuous`).

## Correspondence with `arXiv:2010.04823`

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2010_04823.*`) |
| :--- | :--- |
| Section 2, eqs. (1)–(4) (`main.tex:88-112`) | `dyckRel`, `DyckMonoid`, `dyckPush`, `dyckPop`, `LabelMonoid`, `termLabel`, `pushLabel`, `popLabel` |
| Definition 1 (, `main.tex:113-136`) | `grammarDiagram`, `grammarDiagram_tr_term_iff`, `grammarDiagram_tr_node_iff` |
| Theorem 1 (, `main.tex:139-141`) | `theorem1_mem_cnfLanguageFrom_iff`, `theorem1_cnfLanguageFrom_eq_diagramLanguage`, `theorem1_language_eq_diagramLanguage` |
| Example 1 (`main.tex:188-197`) | `ExampleNT`, `exampleGrammar`, `zeroOneLanguage`, `exampleGrammar_language`, `exampleGrammar_diagramLanguage`, `zeroOneLanguage_isContextFree`, `zeroOneLanguage_not_isRegular` |
| Theorem 2 (, `main.tex:203-215`) | `diagramToCNFGrammar`, `diagramLanguage_eq_cnfLanguageFrom_of_isValid`, `grammarDiagram_diagramToCNFGrammar_eq_of_isMatched`, `theorem2_diagramLanguage_isContextFree`, `theorem2_diagramLanguage_isContextFree_of_matched`, `theorem2_diagramLanguage_isContextFree_of_strict` |
| Definition 2 (, `main.tex:227-258`) | `CFGAutomaton`, `CFGAutomaton.IsMatched`, `CFGAutomaton.IsStrictDef2`, `CFGAutomaton.toDiagram`, `CFGAutomaton.ofCNFGrammar` |
| Definition 3 (, `main.tex:260-274`) | `CFGAutomaton.GeneratesWord`, `CFGAutomaton.GeneratesWordFreeEnd` |
| Definition 4 (, `main.tex:276-278`) & $\varepsilon$-free remark (`main.tex:280`) | `CFGAutomaton.language`, `CFGAutomaton.nil_notMem_language`, `CFGAutomaton.language_eq_diagramLanguage` |
| Theorem 3 (`main.tex:282-284`) | `theorem3_automaton_language_isContextFree`, `theorem3_freeEnd_isContextFree` |

## Formalization Notes

Every theorem and example in `arXiv:2010.04823` holds unconditionally under standard Lean axioms. The following clarifications record exact conventions and minor typographical/quantifier details in `main.tex`:

1. **Product monoid notation (`main.tex:104`, `main.tex:107`):** Equation (3) prints $W = \Sigma \times T$ immediately before specifying $\{ \langle \alpha, \omega \rangle \mid \alpha \in \Sigma^*, \omega \in T \}$, and the next line writes "In $B$ we define" for $W$; we formalize $W = \Sigma^* \times T$ (`LabelMonoid T N := FreeMonoid T × DyckMonoid N`).
2. **Quantifier scope in Theorem 2(b) (`main.tex:208`) and Definition 2(2) (`main.tex:254`):** Read literally with universal quantification over all $A, B, C \in \mathcal{N}$, Theorem 2(b) states that an arc $\overrightarrow{AB}$ labeled $\langle \varepsilon, C \rangle$ exists iff $\overrightarrow{ZC}$ labeled $\langle \varepsilon, C' \rangle$ exists. As verified by `exampleGrammar_diagram_not_strictTheorem2`, the transition diagram $G_\Gamma$ of Example 1 satisfies the intended existential pairing `IsMatchedDiagram` (so `grammarDiagram (diagramToCNFGrammar H S) = H` holds by `grammarDiagram_diagramToCNFGrammar_eq_of_isMatched`) while failing the literal universal condition `IsStrictTheorem2Diagram`. We prove Theorem 2 (`theorem2_diagramLanguage_isContextFree`) and Theorem 3 (`theorem3_automaton_language_isContextFree`) under the strictly weaker arc-shape hypothesis `IsValidDiagram` (and `CFGAutomaton`), which subsumes `IsMatchedDiagram`, `IsStrictTheorem2Diagram`, and `CFGAutomaton.IsStrictDef2` alike; `strictWitness_nonvacuous` exhibits a concrete two-nonterminal witness satisfying the literal universal conditions as well.
3. **Run acceptance in Definition 3 (`main.tex:260-274`):** Equations (12)–(13) print `$w_2 = \lambda(A_1, A_2)$` (for `$\in$`) and `$w_k \in \langle \alpha, \varepsilon \rangle$` (for the monoid product `$w_1 \circ w_2 \circ \cdots \circ w_k = \langle \alpha, \varepsilon \rangle$`), and equation (11) omits the final-state constraint `$A_k = Z$` despite Definition 2 naming $Z$ the final state and Theorem 3's proof (`main.tex:286`) identifying $L(\mathcal{Y})$ with $L(G_\mathcal{Y}, S)$. In `CFGAutomaton.GeneratesWord` we include `$A_k = Z$` and the product `$w_1 \circ \cdots \circ w_k = \langle \alpha, \varepsilon \rangle$`, yielding exact equality `CFGAutomaton.language_eq_diagramLanguage` and Theorem 3. We additionally formalize the variant without `$A_k = Z$` (`CFGAutomaton.languageFreeEnd`): `exampleAutomaton_freeEnd_ne_language` proves that `[0]` enters `exampleAutomaton.languageFreeEnd` while `[0] ∉ exampleAutomaton.language = {0^n 1^n | n ≥ 1}`, and `theorem3_freeEnd_isContextFree` proves that `Y.languageFreeEnd` is nonetheless still $\varepsilon$-free and context-free.
4. **Dyck cancellation step in Theorem 1 (`main.tex:179-184`):** In the sufficiency proof of Theorem 1, $C \omega_1 C' \omega_2 = \varepsilon$ implies $\omega_1 = \omega_2 = \varepsilon$ for pure-push words $\omega_1, \omega_2 \in \mathcal{N}^*$ (`dyckPush_mul_dyckPop_eq_one_iff`), while for general walks containing nested pop arcs the split must be taken at the *first* return to empty stack; `dyck_first_return_split` performs this exact first-return decomposition unconditionally.
