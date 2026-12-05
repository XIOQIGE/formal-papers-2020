# Quantum Epistemology and Constructivism (`arXiv:2009.00321v2`)

## Source & Attribution

- **Title**: *Quantum epistemology and constructivism*
- **Author(s)**: Patrick Fraser, Nuriya Nurgalieva, Lídia del Rio
- **Copyright**: Copyright © 2020–2023 Patrick Fraser, Nuriya Nurgalieva, Lídia del Rio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.00321 (`arXiv:2009.00321v2`, submitted 2020-09-01, updated 2023-07-29); DOI: https://doi.org/10.1007/s10992-023-09717-4; arXiv quant-ph
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, lemmas, theorems, and corollaries of `arXiv:2009.00321v2` (*Quantum epistemology and constructivism* by Patrick Fraser, Nuriya Nurgalieva, and Lídia del Rio) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization implements:

1. The multi-modal epistemic language $\mathcal{L} = \{\{K_\alpha\}_{\alpha \in A}, \Box, \Diamond, \neg, \to, \land, \lor\}$, the four constructivist schemas **CONST**, **KCONT**, **DIST**, and **NCK**, the theories $\Gamma_{\mathrm{Const}}$ and $\Gamma_{\mathrm{Const}}^+$, and the minimal intuitionistic/quantum-logic-compatible proof system $\Sigma$ (containing only `DNI`, `TNE`, `CND`, `CI`, `CE`, Contraposition, Propositional Identity, and Modus Ponens, with no modal axioms or necessitation).
2. Fitch's knowability paradox (Theorem 3) in both its intuitionistic $\Sigma$-derivation and its classical extension, together with a three-element Gödel Heyting-algebra separation proving that classical Fitch is unprovable in $\Sigma$ even from $\Gamma_{\mathrm{Const}}^+$, plus Appendix A Lemmas 1–3.
3. A self-contained four-qubit Hardy-state formalization of the Frauchiger–Renner theorem (Theorem 1) directly coupled to the Born-rule post-selection probability $1/12$ and Lüders conditional probability-one inferences, retaining the possibility modality $\Diamond$ in **EQ** ($p \to \Diamond K_\alpha p$), together with three pairwise sharpness witnesses.
4. The main syntactic incompatibility result (Theorem 2) in minimal $\Sigma$ and its quantum-epistemic consequence (Corollary 1) in both syntactic and coupled Hardy-state model forms.

## Formalization Notes

1. **Lemma 3 (`arxiv.tex:292-310`) — Enriched Theory Hypothesis ($\Gamma_{\mathrm{Const}}^+$ vs. $\Gamma_{\mathrm{Const}}$)**:
   - **Location in `arXiv:2009.00321v2`**: Appendix A, Lemma 3 (`arxiv.tex:293`) prints the premise set as $\Gamma_{\mathrm{Const}} \cup \{(\neg\neg K_\alpha \phi) \land (\neg\neg K_\alpha \psi)\} \vdash \neg\neg K_\alpha(\phi \land \psi)$, whereas Step 4 of the proof (`arxiv.tex:301`) invokes the conjunctive distribution schema **DIST**, which lies in $\Gamma_{\mathrm{Const}}^+ \setminus \Gamma_{\mathrm{Const}}$.
   - **Countermodel**: [`note_lem_negneg_dist_requires_dist`](Papers/arxiv_2009_00321/EpistemicLogic.lean) constructs a Boolean Heyting valuation showing that $\Gamma_{\mathrm{Const}} \cup \mathbf{NCK} \cup \{(\neg\neg K_\alpha p) \land (\neg\neg K_\alpha q)\} \nvdash_\Sigma \neg\neg K_\alpha(p \land q)$ for arbitrary agents $\alpha$ and atoms $p, q$.
   - **Resolution**: We prove both the minimal-premise statement [`lem_negneg_dist_of_dist`](Papers/arxiv_2009_00321/EpistemicLogic.lean) (using **DIST** alone) and the enriched-constructivism statement [`lem_negneg_dist`](Papers/arxiv_2009_00321/EpistemicLogic.lean) (over $\Gamma_{\mathrm{Const}}^+$), matching how Lemma 3 is invoked at Steps 13 and 22 of the proof of Theorem 2 (`arxiv.tex:351, 361`).

2. **Theorem 2, EC Case Step 2 (`arxiv.tex:340`) — Double-Negated Conjunction Elimination in $\Sigma$**:
   - **Location in `arXiv:2009.00321v2`**: In Appendix A's proof of Theorem 2 for a counter-instance of **EC**, Step 2 (`arxiv.tex:340`) cites **CND** in the reverse direction $\neg\neg(\phi \land \psi) \to (\neg\neg\phi \land \neg\neg\psi)$, whereas **CND** (`arxiv.tex:233`) is posited as $(\neg\neg\phi \land \neg\neg\psi) \to \neg\neg(\phi \land \psi)$.
   - **Resolution**: No change to $\Sigma$ or to the statement of Theorem 2 is required. Both $\neg\neg(\phi \land \psi) \vdash_\Sigma \neg\neg\phi$ and $\neg\neg(\phi \land \psi) \vdash_\Sigma \neg\neg\psi$ are directly derivable in $\Sigma$ from **CE**, two applications of Contraposition, and Modus Ponens ([`sigmaDerives_double_neg_and_left`](Papers/arxiv_2009_00321/EpistemicLogic.lean), [`sigmaDerives_double_neg_and_right`](Papers/arxiv_2009_00321/EpistemicLogic.lean), [`sigmaDerives_double_neg_and_elim`](Papers/arxiv_2009_00321/EpistemicLogic.lean)).

3. **Theorem 1 (`arxiv.tex:168-185`) — Self-Contained Four-Qubit Realization**:
   - **Location in `arXiv:2009.00321v2`**: Section 2.1 states Theorem 1 by citing Frauchiger and Renner (2018) and re-expressing the no-go conclusion in $\mathcal{L}$ via the atomic axioms **EQ** ($p \to \Diamond K_\alpha p$), **ES**, and **EC**.
   - **Resolution**: Rather than postulating Theorem 1 as an external axiom, [`FrauchigerRenner.lean`](Papers/arxiv_2009_00321/FrauchigerRenner.lean) formalizes the four-qubit Hardy state $|\psi\rangle_{RASB}$ (`FRHilbert`, `hardyState`), proves $P(u = \mathrm{ok}, w = \mathrm{ok}) = 1/12 > 0$ (`bornProb_uOk_wOk`) and the three Lüders conditional probability-one inferences (`bornCondProbOne_uOk_bOne`, `bornCondProbOne_bOne_aOne`, `bornCondProbOne_aOne_wFail`), and proves Theorem 1 (`frauchiger_renner_nogo`) and its counter-instance corollary (`frauchiger_renner_exists_counterinstance`) for any `EpistemicModel` satisfying `RealizesQuantumProtocol hardyState M`.

## Module Map

- [`Papers/arxiv_2009_00321/EpistemicLogic.lean`](Papers/arxiv_2009_00321/EpistemicLogic.lean): Multi-modal language `Formula`, schemas `constAxiom`/`kcontAxiom`/`distAxiom`/`nckAxiom`, theories `gammaConst`/`gammaConstPlus` (with `gammaConstPlus_sdiff_gammaConst`), minimal proof system `SigmaDerives` and `SigmaInconsistent`, classical extension `SigmaClassDerives`, Theorem 3 (`thm_fitch_intuitionistic`, `thm_fitch_classical`, `not_sigmaDerives_classical_fitch`), Heyting soundness (`sigmaDerives_heyting_sound`, `sigma_gammaConstPlus_consistent`), and Appendix A Lemmas 1–3 (`lem_neg_phi`, `lem_K_KK`, `lem_negneg_dist_of_dist`, `lem_negneg_dist`, `note_lem_negneg_dist_requires_dist`).
- [`Papers/arxiv_2009_00321/QuantumLogic.lean`](Papers/arxiv_2009_00321/QuantumLogic.lean): Pure-Mathlib projective Born probability (`bornProb`, `bornProb_span_singleton`), Lüders conditional probability one (`BornCondProbOne`, `bornCondProbOne_iff_ratio_eq_one`), mutual exclusivity (`MutuallyExclusive`), and Birkhoff–von Neumann subspace operations (`qNeg`, `qAnd`, `qOr`, `qNeg_antitone`, `qNeg_qNeg_eq_self`).
- [`Papers/arxiv_2009_00321/FrauchigerRenner.lean`](Papers/arxiv_2009_00321/FrauchigerRenner.lean): Atomic axioms `eqAxiom`/`esAxiom`/`ecAxiom` and counter-instances `negEQ`/`negES`/`negEC`, four-qubit Hardy state `FRHilbert`/`hardyState`, Born probability `bornProb_uOk_wOk = 1/12`, Lüders conditional probability-one theorems (`bornCondProbOne_uOk_bOne`, `bornCondProbOne_bOne_aOne`, `bornCondProbOne_aOne_wFail`), `EpistemicModel` with pointwise soundness of $\Sigma$, `RealizesQuantumProtocol`, Theorem 1 (`frauchiger_renner_nogo`, `frauchiger_renner_exists_counterinstance`), and three pairwise sharpness witnesses (`exists_realizesFR_eq_es_dist_nck`, `exists_realizesFR_eq_ec`, `exists_realizesFR_es_ec`).
- [`Papers/arxiv_2009_00321/NoGoTheorem.lean`](Papers/arxiv_2009_00321/NoGoTheorem.lean): Theorem 2 (`thm_counterinstance_EQ_inconsistent`, `thm_counterinstance_ES_inconsistent`, `thm_counterinstance_EC_inconsistent`, `thm_our_result`, `thm_counterinstance_inconsistent_gammaConstPlus`), Corollary 1 (`cor_Q_or_C_false`, `cor_Q_or_C_false_of_subset`, `cor_Q_or_C_false_model`), and syntactic non-vacuity witness (`exists_consistent_quantum_epistemology_dist_nck`).

## Paper-to-Lean Correspondence

| Paper Location (`arxiv.tex`) | Paper Statement | Lean Declaration(s) |
| --- | --- | --- |
| Sec. 1.1 (`arxiv.tex:139-150`) | Language $\mathcal{L}$, schemas **CONST**, **KCONT**, **DIST**, **NCK**, theories $\Gamma_{\mathrm{Const}} \subseteq \Gamma_{\mathrm{Const}}^+$ | `Papers.arxiv_2009_00321.Formula`, `constAxiom`, `kcontAxiom`, `distAxiom`, `nckAxiom`, `gammaConst`, `gammaConstPlus`, `gammaConstPlus_sdiff_gammaConst` |
| Sec. 2.1 (`arxiv.tex:168-185`) | Theorem 1 (Frauchiger–Renner) and atomic axioms **EQ**, **ES**, **EC** | `Papers.arxiv_2009_00321.eqAxiom`, `esAxiom`, `ecAxiom`, `frauchiger_renner_nogo`, `frauchiger_renner_exists_counterinstance`, `bornProb_uOk_wOk` |
| Sec. 2.2 (`arxiv.tex:190-192`), App. A (`arxiv.tex:314-368`) | Theorem 2 (syntactic inconsistency of $\neg\mathbf{EQ}$, $\neg\mathbf{ES}$, $\neg\mathbf{EC}$ with **CONST**, $\Gamma_{\mathrm{Const}}^+ \setminus \Gamma_{\mathrm{Const}}$, $\Gamma_{\mathrm{Const}}^+$ in $\Sigma$) | `Papers.arxiv_2009_00321.thm_counterinstance_EQ_inconsistent`, `thm_counterinstance_ES_inconsistent`, `thm_counterinstance_EC_inconsistent`, `thm_our_result`, `thm_counterinstance_inconsistent_gammaConstPlus` |
| Sec. 2.2 (`arxiv.tex:196-198`) | Corollary 1 (if quantum epistemology satisfies **DIST** and **NCK**, it is inconsistent with $\Gamma_{\mathrm{Const}}$ and one of **Q** or **C** fails) | `Papers.arxiv_2009_00321.cor_Q_or_C_false`, `cor_Q_or_C_false_of_subset`, `cor_Q_or_C_false_model` |
| Sec. 3 (`arxiv.tex:207-211`), App. A (`arxiv.tex:242-255`) | Theorem 3 (Fitch's knowability paradox: intuitionistic derivation in $\Sigma$, classical derivation, and intuitionistic non-derivability of classical Fitch) | `Papers.arxiv_2009_00321.thm_fitch_intuitionistic`, `thm_fitch_classical`, `not_sigmaDerives_classical_fitch` |
| App. A (`arxiv.tex:228-240`) | Minimal proof system $\Sigma$ and Heyting-algebra soundness / consistency of $\Gamma_{\mathrm{Const}}^+$ | `Papers.arxiv_2009_00321.SigmaDerives`, `SigmaInconsistent`, `sigmaDerives_heyting_sound`, `sigma_gammaConstPlus_consistent` |
| App. A (`arxiv.tex:259-272`) | Lemma 1 ($\Gamma_{\mathrm{Const}} \cup \{\neg K_\alpha \phi\} \vdash_\Sigma \neg \phi$) | `Papers.arxiv_2009_00321.lem_neg_phi` |
| App. A (`arxiv.tex:274-290`) | Lemma 2 ($\Gamma_{\mathrm{Const}} \cup \{\neg\neg K_\beta \phi\} \vdash_\Sigma \neg\neg K_\alpha K_\beta \phi$) | `Papers.arxiv_2009_00321.lem_K_KK` |
| App. A (`arxiv.tex:292-310`) | Lemma 3 ($\Gamma_{\mathrm{Const}}^+ \cup \{(\neg\neg K_\alpha \phi) \land (\neg\neg K_\alpha \psi)\} \vdash_\Sigma \neg\neg K_\alpha(\phi \land \psi)$) | `Papers.arxiv_2009_00321.lem_negneg_dist_of_dist`, `lem_negneg_dist`, `note_lem_negneg_dist_requires_dist` |
