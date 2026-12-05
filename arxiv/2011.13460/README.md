# A Generalization of Whyburn's Theorem, and Aperiodicity for Abelian $C^*$-Inclusions

Lean 4 formalization of **Vrej Zarikian**, *"A Generalization of Whyburn's Theorem, and Aperiodicity for Abelian $C^*$-Inclusions"*, `arXiv:2011.13460v1` (`arXiv:2011.13460v1`, submitted 22 November 2020).

## Formalization Notes

Source formalized: Vrej Zarikian, *A Generalization of Whyburn's Theorem, and Aperiodicity for Abelian $C^*$-Inclusions*, `arXiv:2011.13460v1` (`arXiv:2011.13460v1`, submitted 22 November 2020).

None.

## Source & Attribution

- **Title**: *A Generalization of Whyburn's Theorem, and Aperiodicity for Abelian C\*-Inclusions*
- **Author(s)**: Vrej Zarikian
- **Copyright**: Copyright © 2020 Vrej Zarikian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.13460 (`arXiv:2011.13460v1`, version `arXiv:2011.13460v1`); arXiv math.OA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, example, and proof in `arXiv:2011.13460v1` is formalized inside `namespace Papers.arxiv_2011_13460` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero conditional hypotheses.

Reusable paper-independent mathematical foundations added in `PaperLib/` (also proved under standard Lean axioms):

- `PaperLib.Topology.Baire.Quasicontinuous`: quasiopen sets (`TopologicalSpace.IsQuasiopen`), Kempisty's intersection algebra, quasicontinuous maps (`TopologicalSpace.IsQuasicontinuous`), and quasicontinuous right inverses of irreducible continuous surjections (`TopologicalSpace.IsIrreducibleMap.exists_isQuasicontinuous_rightInverse`).
- `PaperLib.Analysis.OperatorSpace.ChoiEffros`: bundled unital completely positive idempotents (`CompletelyPositiveMap.UCPIdempotent`), the Choi–Effros $C^*$-algebra (`UCPIdempotent.ChoiEffros`) with spectral and matrix order compatibility, and the Kadison–Choi UCP isomorphism theorem (`CompletelyPositiveMap.starAlgEquivOfUCPBijective`).
- `PaperLib.Analysis.CStarAlgebra.StoneNakano`: the Stone–Nakano Dedekind completeness theorem for $C(Z, \mathbb{R})$ on extremally disconnected compact Hausdorff spaces, Riesz–Kantorovich UCP extension into $C(Z, \mathbb{C})$, and rigidity of the Gleason-cover $C^*$-embedding (`ContinuousMap.gleasonCoverStarAlgHom_rigid_cp`).
- `PaperLib.Analysis.OperatorSpace.InjectiveEnvelope`: Hamana's injective envelope of a unital $C^*$-algebra (`CStarAlgebra.InjectiveEnvelope`, `CStarAlgebra.injectiveEnvelopeHom`), uniqueness up to unique $\star$-isomorphism, and the Gleason-cover identification `CStarAlgebra.commInjectiveEnvelopeEquiv` for commutative unital $C^*$-algebras.

## Module Map

| Module | Source sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2011_13460/Preliminaries.lean` | Sections 1–3 (`main.tex:86–215`) | `IsAlmostOneToOne`, `IsMinimalSurjectingClosed`, `surjectingClosedCore`, Proposition 2.1 (`exists_isMinimalSurjectingClosed`), Proposition 2.2 (`existsUnique_isMinimalSurjectingClosed_iff`), and Theorem 3.3 (`exists_quasicontinuous_selection`). |
| `Papers/arxiv_2011_13460/GeneralizedWhyburn.lean` | Sections 1, 4 & 5 (`main.tex:96–141, 216–293`) | Lemma 4.1 (`upperSemicontinuous_diam_fiber`), Theorem 4.2 (`generalized_whyburn`), Whyburn's theorem (`whyburn_irreducible_iff_isAlmostOneToOne`), Example 1.1 (`LShapedSpace`, `lShapedProj`), and Example 5.1 (`SplitIntervalSpace`, `splitIntervalProj`). |
| `Papers/arxiv_2011_13460/PseudoExpectation.lean` | Section 6 (`main.tex:143–153, 295–314`) | `HasPureExtensionProperty`, `HasAlmostExtensionProperty`, `PseudoExpectation`, `HasUniquePseudoExpectation`, Gelfand–Naimark dictionary (`hasAlmostExtensionProperty_iff_dense_singleton_fibers`), Pitts–Zarikian characterization (`hasUniquePseudoExpectation_iff_existsUnique_minimal`, `exists_unique_pseudoExpectation_starAlgHom`), `splitIntervalInclusion`, and separable abelian equivalence (`hasAlmostExtensionProperty_iff_hasUniquePseudoExpectation_of_separable`). |
| `Papers/arxiv_2011_13460/AperiodicBimodule.lean` | Section 6 (`main.tex:315–342`) | Definition 6.1 (`IsNonzeroHereditary`, `IsAperiodicBimodule`, `InclusionQuotient`, `IsAperiodicInclusion`, `isAperiodicInclusion_iff`), `IdealBimodule`, exact-sequence criterion (`isAperiodicInclusion_of_ideal_and_quotient`), and Gleason-cover aperiodicity (`isAperiodicInclusion_gleasonCoverStarAlgHom`). |
| `Papers/arxiv_2011_13460/Aperiodicity.lean` | Section 6 (`main.tex:145–152, 331–353`) | `isAperiodicInclusion_injectiveEnvelopeHom`, Theorem 6.2 (`aperiodic_iff_hasUniquePseudoExpectation`), separable abelian TFAE (`separable_abelian_inclusion_tfae`), and separating abelian $C^*$-inclusions (`isAperiodicInclusion_splitIntervalInclusion`, `lShapedInclusion`). |
| `Papers/arxiv_2011_13460.lean` | All sections | Top-level umbrella module re-exporting all formalization modules. |
