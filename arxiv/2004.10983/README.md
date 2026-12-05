# Introduction to Universal Algebra and Clones (`arXiv:2004.10983v1`)

Lean 4 formalization of Soichiro Fujii, *Introduction to universal algebra and clones*
(`arXiv:2004.10983v1`), covering all definitions, running examples, propositions, theorems,
footnotes, and proofs in the compiled manuscript (`ms.tex`,
lines 1–1341 up to `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

- **Source**: Soichiro Fujii, *Introduction to universal algebra and clones*, `arXiv:2004.10983v1`
  (`ms.tex`, lines 1–1341 up to `\end{document}`).

None.

## Source & Attribution

- **Title**: *Introduction to universal algebra and clones*
- **Author(s)**: Soichiro Fujii
- **Copyright**: Copyright © 2020 Soichiro Fujii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.10983 (`arXiv:2004.10983v1`); arXiv math.HO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes the complete compiled paper (`ms.tex`, Sections 1–3, lines 1–1341),
  including all definitions, proofs, running group-presentation examples, and footnotes.
  Uncompiled post-`\end{document}` draft material (lines 1343–1511) is excluded.

## Module Structure

- [`Papers/arxiv_2004_10983.lean`](Papers/arxiv_2004_10983/): Root umbrella importing all paper
  modules below.
- [`Papers/arxiv_2004_10983/UniversalAlgebra.lean`](Papers/arxiv_2004_10983/UniversalAlgebra.lean) (Section 2):
  - $\mathbb{N}$-graded sets, morphisms, subsets, products, equivalence relations, and quotients
    (`GradedSet`, `GradedElem`, `GradedMap`, `GradedSubset`, `GradedProd`, `GradedEquivRel`,
    `GradedQuot`).
  - Functional signatures bridged to `FirstOrder.Language` (`signatureLanguage`), $\Sigma$-algebras
    allowing empty carriers (`mkSigmaAlgebra`, `emptySigmaAlgebra`), and $\Sigma$-homomorphisms
    (`mkSigmaHom`).
  - $\Sigma$-terms (`SigmaTerm`), term interpretation (`interpTerm`), equational presentations
    (`EqPresentation`), models (`IsPresModel`), and semantic consequence (`SemConseq`).
  - Inductive proof-tree equational logic (`EqProof`, `DerivesEq`) and equivalence with Birkhoff's
    calculus (`derivesEq_iff_derives`).
  - Syntactic quotient term models (`FreePresModel`), soundness and completeness of equational logic
    (`eq_logic_soundness`, `eq_logic_completeness`, `eq_logic_sound_and_complete`), and the free
    model universal property (`freeModel_universal`, `freeModelHomEquiv`).
- [`Papers/arxiv_2004_10983/GroupPresentations.lean`](Papers/arxiv_2004_10983/GroupPresentations.lean) (Sections 2–3):
  - The group signature $\Sigma^{\mathrm{Grp}}$ (`GrpOp`, `grpSig`) and exact correspondence between
    `Group` and $\Sigma^{\mathrm{Grp}}$-models of $\langle \Sigma^{\mathrm{Grp}} \mid E^{\mathrm{Grp}} \rangle$
    (`grpPres`, `groupToSigmaAlgebra`, `sigmaAlgebraToGroup`, `groupHomEquivSigmaHom`).
  - Syntactic and semantic derivations of left unit, left inverse, double inverse, and
    anti-homomorphism of inverse from right unit, right inverse, and associativity (Footnote 1).
  - Equivalence of the redundant presentation
    $\langle \Sigma^{\mathrm{Grp}'} \mid E^{\mathrm{Grp}'} \rangle$ (`grpPres'`,
    `isPresModel_grpPres'_iff`, `derivesEq_grpPres'_iff`).
  - The two-unit presentation $\langle \Sigma^{\mathrm{Grp}''} \mid E^{\mathrm{Grp}''} \rangle$
    (`grpPres''`) and the strict isomorphism of categories over `Type` commuting with
    `CategoryTheory.forget` (`grpPresCatIsoGrpPres''Cat`, Footnote 4).
- [`Papers/arxiv_2004_10983/Clones.lean`](Papers/arxiv_2004_10983/Clones.lean) (Section 3):
  - Built on the reusable abstract clone library
    [`PaperLib/Algebra/Clone/Abstract.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Universal/Clone/Abstract.lean)
    (`Algebra.AbstractClone`, `endClone`, `Hom`, `Equiv`, `ModelType`, `prod`, `ulift`).
  - Free term clones $\mathsf{T}(\Sigma)$ (`termClone`, `freeCloneEta`, `freeCloneLift`,
    `freeClone_universal`, `freeCloneHomEquiv`) and term interpretation as a clone homomorphism
    (`interpTermCloneHom`).
  - Quotient clones $\mathsf{T}^{\langle \Sigma \mid E \rangle}$ (`quotientClone`,
    `quotientCloneMk`, `quotientCloneLift`, `quotientClone_universal`, `quotientCloneHomEquiv`).
  - Equivalence between $\langle \Sigma \mid E \rangle$-models and
    $\mathsf{T}^{\langle \Sigma \mid E \rangle}$-models (`presModelEquivCloneModel`,
    `presModelHomEquivCloneModelHom`), and canonical presentation of any abstract clone
    (`cloneKernelPresentation`, `clonePresentationEquiv`).
  - Clone-valued semantics (`CloneSatisfies`, `CloneSemConseq`), soundness and completeness
    (`abst_soundness`, `abst_completeness`, `abst_sound_and_complete`), and the canonical
    embedding into a product of endomorphism clones (`cloneEmbedding`, `cloneEmbedding_injective`,
    `eq_logic_completeness_via_cloneEmbedding`, Footnote 6).
