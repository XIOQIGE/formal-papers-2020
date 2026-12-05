# Implicative Algebras II: Completeness w.r.t. Set-Based Triposes (`arXiv:2011.09085v1`)

## Source & Attribution

- **Title**: *Implicative algebras II: completeness w.r.t. Set-based triposes*
- **Author(s)**: Alexandre Miquel
- **Copyright**: Copyright © 2020 Alexandre Miquel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09085 (`arXiv:2011.09085v1`); arXiv math.LO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes Miquel's completeness theorem for $\mathbf{Set}$-based triposes: every $\mathbf{Set}$-based tripos $\mathsf{P} : \mathbf{Set}^{\mathrm{op}} \to \mathbf{HA}$ (in `Type u`, formalized via `CategoryTheory.IsSetTripos P`) is naturally isomorphic to the implicative tripos induced by an implicative algebra $(\mathcal{A}, \preccurlyeq, \to, S)$ constructed from a generic predicate $\mathrm{tr}_{\Sigma} \in \mathsf{P}(\Sigma)$. Combining this with Miquel's realization of classical implicative algebras as abstract Krivine structures proves that every classical $\mathbf{Set}$-based tripos $\mathsf{P} : \mathbf{Set}^{\mathrm{op}} \to \mathbf{BA}$ is naturally isomorphic to a Krivine tripos.

All definitions, intermediate propositions, lemmas, theorems, corollaries, and joint non-vacuity benchmarks compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Paper Formalization (`Papers/arxiv_2011_09085/`)
- `Papers/arxiv_2011_09085.lean`: Root module exporting all six paper modules.
- `Papers/arxiv_2011_09085/Adjunctions.lean`: Section 1.1 (`intro.tex`) — cartesian conventions (`TermObj`, `termMap`, `prodPair`), covariant quantifier functors `∃, ∀ : Type u ⥤ PartOrd.{u}`, Pitts' product Beck–Chevalley pullback, Heyting/poset tripos isomorphisms (`IsTriposIso`, `natIso_equiv_orderIsoFamily`), join/bottom and meet/top preservation, and `simplAdj_*` (`l:SimplAdj`).
- `Papers/arxiv_2011_09085/Anatomy.lean`: Sections 2.1–2.4 (`anatomy.tex`) — decoding map `decode`, naturality, non-uniqueness of generic predicates, connective/unit codes (`dand`, `dor`, `dimp`, `dbot`, `dtop`; `connSigma`, `unitSigma`), quantifier codes (`MemRel`, `dbigvee`, `dbigwedge`; `quantSigma`), pseudo-filter `pseudoFilter` (`orderPhi`), and non-Heyting code witness (`exists_non_idempotent_codes`).
- `Papers/arxiv_2011_09085/QuantifierProps.lean`: Section 2.5 (`anatomy.tex`) — merging nested quantifications (`mergeQuantSigma`), right-distributivity of `ḋ⋀` over `ḋ→` (`distrForallImp`, `distrForallImp_family`), and domain monotonicity/antitonicity on `InclRel` (`subQuantSigma`, `subQuantSigma_family`).
- `Papers/arxiv_2011_09085/AtomsAndStructure.lean`: Sections 3.1–3.3 (`impalg.tex`) — inductive atoms `Atom Sigma`, preorder `AtomLe`, `phi0` and surjectivity, `ImpCarrier` (`UpperSet (Atom Sigma)` under reverse inclusion), `ImplicativeAlgebra.ImplicativeStructure (ImpCarrier htr)`, conversions `phi`, `psi`, generic predicate `trA`, `cdecode`, and commutative conversion diagrams (`commDiagrams_phi_psi`).
- `Papers/arxiv_2011_09085/ExtractedAlgebra.lean`: Sections 3.4–3.6 (`impalg.tex`) — universal quantification and implication in `ImpCarrier` (`quantA0`, `quantA`, `impTech`, `impA0`, `impA`), extracted separator `extractedSeparator`, `isSeparator_extractedSeparator`, entailment characterization `characSeparA`, and classical separator transfer (`isClassicalSeparator_extractedSeparator`).
- `Papers/arxiv_2011_09085/MainTheorem.lean`: Section 1.2 and Sections 3.7–3.8 (`intro.tex`, `impalg.tex`) — fiberwise/natural isomorphism `extractedFiberOrderIso` and `extractedTriposIso`, Theorem 1.1 (`setTripos_iso_implicativeTripos`), Corollary 3.16 (`classicalSetTripos_iso_krivineTripos`, `classicalBoolTripos_iso_krivineBoolTripos`), and joint non-vacuity checks (`finThreeFrame_implicativeTripos_nontrivial_nonclassical`, `powerSetBool_krivineTripos_nontrivial`).

### Supporting General Theory (`PaperLib/`)
- `PaperLib/CategoryTheory/Logic/SetTripos.lean`: Universe-polymorphic `CategoryTheory.IsSetTripos`, `CategoryTheory.IsClassicalSetTripos`, Beck–Chevalley mate duality, Peirce's law characterization, Boolean lifting (`SetTripos.boolNatIsoOfHeytIso`), and the quantifier adjoint calculus.
- `PaperLib/CategoryTheory/Logic/SetTriposModels.lean`: Equivalence bridge between `CategoryTheory.IsSetTripos` and Lawvere hyperdoctrines (`CategoryTheory.Hyperdoctrine`), classical power-set tripos (`powerSetBoolFunctor`, `powerSetFunctor`, `instIsSetTriposPowerSetBoolFunctorCompForget`), complete Heyting algebra tripos (`frameFunctor`), and three-element chain non-classical separation (`finThreeFrameFunctor`).
- `PaperLib/Logic/ProofTheory/ImplicativeAlgebra/Basic.lean`: `ImplicativeAlgebra.ImplicativeStructure`, combinators (`kComb`, `sComb`, `ccComb`, `iComb`, `churchAnd`, `churchOr`), `ImplicativeAlgebra.CombExpr` bracket abstraction, `ImplicativeAlgebra.IsSeparator`, `ImplicativeAlgebra.IsClassicalSeparator`, and `Order.Frame` models.
- `PaperLib/Logic/ProofTheory/ImplicativeAlgebra/ImplicativeTripos.lean`: Indexed entailment `Entails`, fiber quotient `FiberQuot` (`HeytingAlgebra` and `BooleanAlgebra`), quantifiers, Beck–Chevalley, generic predicate, and `triposFunctor` / `boolTriposFunctor`.
- `PaperLib/Logic/ProofTheory/ImplicativeAlgebra/Krivine.lean`: `Krivine.AbstractKrivineStructure`, falsity values `FalsityVal`, Krivine tripos, and Miquel's realization isomorphism (`triposIsoKrivineTripos`, `boolTriposIsoKrivineBoolTripos`).

## Verification Scope

All declarations in `Papers.arxiv_2011_09085` and the supporting `PaperLib` modules depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Joint non-vacuity is verified on both the intuitionistic three-element localic tripos `SetTripos.finThreeFrameFunctor` (producing a nontrivial, non-classical implicative tripos) and the classical power-set tripos `SetTripos.powerSetBoolFunctor` (producing a nontrivial Boolean Krivine tripos).
