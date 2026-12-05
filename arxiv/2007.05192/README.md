# Negation and Implication in Partition Logic (`arXiv:2007.05192v1`)

Lean 4 formalization of **David Ellerman**, *Negation and Implication in Partition Logic*
(`arXiv:2007.05192v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Negation and Implication in Partition Logic*
- **Author(s)**: David Ellerman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2007.05192 (`arXiv:2007.05192v1`); arXiv math.LO (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization is an AI-generated adaptation of the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, worked examples, figures (Figures 1–3), theorems, corollaries, and
mathematical arguments in Sections 2–7 of `arXiv:2007.05192v1` are formalized inside
`namespace Papers.arxiv_2007_05192` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses.

Partitions in the refinement partial order ($\mathbf{0} = \bot$ indiscrete, $\mathbf{1} = \top$
discrete, $\sigma \precsim \pi$ as $\sigma \le \pi$) are represented on the canonical upstream
carrier `(Setoid.Partitions U)ᵒᵈ` (`Mathlib.Order.Setoid.Partition`), equivalence relations on
`Setoid U`, graphs and connected components on `SimpleGraph U`, propositional formulas and
intuitionistic provability/validity on `IntFormula`, `HeytingValid`, and `IntProvable`
(`PaperLib.Logic.Intuitionistic.Intermediate`), and lattice/bounded-lattice terms and Whitman
partition embeddings on `LatticeTerm` and `LatticeTerm.evalBounded`
(`PaperLib.Order.Partition.WhitmanEmbedding`).

## Module Map

- [`Papers/arxiv_2007_05192/Defs.lean`](Papers/arxiv_2007_05192/Defs.lean) — Section 2 and Section 3 core definitions and
  lattice API: blocks, equivalence relations, irreflexive/symmetric/anti-transitive partition
  relations (`IsPartitionRel`), `dit` and `indit`, the order isomorphism `partitionRelOrderIso`,
  blockwise partition implication `partImp`, absolute negation `absNeg`, and relative
  `π`-negation `relNeg`.
- [`Papers/arxiv_2007_05192/CommonDits.lean`](Papers/arxiv_2007_05192/CommonDits.lean) — Section 3 graph-complement
  connectivity (`connected_compl_equivRelGraph_of_ne_univ`, `equivRelSet_union_eq_univ_iff`), the
  Common-Dits Theorem (`common_dits`) and its three-element witness (`exists_common_dit_witness`,
  Figure 1), two-block atomic partitions and their equivalence with `IsAtom`
  (`isAtomicPartition_iff_isAtom`), and absolute negation (`absNeg_of_ne_bot`, `absNeg_bot`).
- [`Papers/arxiv_2007_05192/ImplicationCharacterizations.lean`](Papers/arxiv_2007_05192/ImplicationCharacterizations.lean)
  — Section 4 equivalent characterizations of `partImp`: adjunctive (`dit_inter_subset_dit_iff_le_partImp`,
  `dit_partImp_eq_sUnion`), graph-theoretic via connected components (`boolOpGraph`, `graphBoolOp`,
  `impGraph`, `ofSetoid_reachableSetoid_impGraph_eq`, plus Example 2 / Figure 2 on `Fin 4`), and
  partition-interior (`equivClosure`, `relInterior`, `not_isPartitionRel_dit_inter_fin3`,
  `dit_partImp_eq_relInterior`, `dit_sup_eq_union`, `dit_inf_eq_relInterior_inter`).
- [`Papers/arxiv_2007_05192/BooleanCore.lean`](Papers/arxiv_2007_05192/BooleanCore.lean) — Section 5 indicator-function
  characterization of `relNeg`, triple `π`-negation, join/meet of `π`-negations, `IsPiRegular`,
  the Boolean algebra `BooleanCore π`, the two-element Boolean algebra
  `booleanCoreBotOrderIsoBool` for absolute negations, and the order isomorphisms
  `nonSingletonBlocksOrderIso` ($\wp(\pi_{ns}) \cong \mathcal{B}_\pi$) and
  `powersetBlocksOrderIsoProd` ($\wp(\pi) \cong \mathcal{B}_\pi \times \prod_{\{u\} \in \pi} 2$).
- [`Papers/arxiv_2007_05192/RelativeNegation.lean`](Papers/arxiv_2007_05192/RelativeNegation.lean) — Section 5
  non-singleton block characterizations, universal property of double `π`-negation as `π`-closure
  (`double_relNeg_le_iff_of_isPiRegular`), excluded-middle `π`-density in `⊤`
  (`relNeg_sup_relNeg_eq_self`, `double_relNeg_sup_relNeg_eq_top`), `Fin 3` witness that
  excluded middle need be neither `⊤` nor `π`-regular, and the meet decomposition
  `sup_eq_inf_sup_relNeg_double_relNeg`.
- [`Papers/arxiv_2007_05192/ValidFormulas.lean`](Papers/arxiv_2007_05192/ValidFormulas.lean) — Section 6 formula
  evaluation (`evalPart`, `evalSubset`), subset vs. partition vs. open-set validity, Boole's
  `U = 1` theorem (`isSubsetTautology_iff_punit`, `isSubsetTautology_iff_bool`),
  `piFinTwoOrderIsoPowersetUnit` ($\Pi(2) \cong \wp(1)$), strict inclusion via `lemFormula`, the
  single `π`-negation transform (`piNegTransform`,
  `isPartitionTautology_piNegTransform_iff_isSubsetTautology`), and weak excluded middle.
- [`Papers/arxiv_2007_05192/Distributivity.lean`](Papers/arxiv_2007_05192/Distributivity.lean) — Section 6 and Section 7:
  `Π(3)` enumeration and non-distributivity (`fin3_partition_cases`,
  `piThreeAB_sup_inf_ne_sup_inf_sup`, Figure 3), two-way non-inclusion between partition logic and
  intuitionistic logic (`incomparable_partition_and_intuitionistic_tautologies`), distributivity of
  `[π, ⊤]` across `BooleanCore π` (`sup_inf_relNeg_distrib`, `inf_sup_relNeg_distrib`), modus
  ponens and its equivalence-relation difference dual (`equivDiff_sup_equivDiff_eq_bot`), and
  Whitman bounded-lattice equational completeness for lattice-only partition tautologies and
  identities (`isPartitionTautology_boundedLatticeTermToFormula_iff`,
  `isPartitionTautology_biimp_boundedLatticeTermToFormula_iff`).

## Formalization Notes

Source: David Ellerman, *Negation and Implication in Partition Logic*, `arXiv:2007.05192v1`.
