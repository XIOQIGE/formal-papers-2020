# Contact Join-Semilattices (`arXiv:2012.00148`)

Lean 4 formalization of Tatyana Ivanova, *Contact join-semilattices* (*Studia Logica*, 2022,
DOI `10.1007/s11225-022-09994-1`, `arXiv:2012.00148`), built directly from
`main.tex` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalizing `main.tex` (*"Contact join-semilattices"*, Tatyana
Ivanova, *Studia Logica*, 2022) revealed one boundary discrepancy between Section 3/7 (which allow
one-element `0 = 1` models) and the nonempty-universe assertions in Theorems 5.6 and 6.8. Note
that this discrepancy cannot be dismissed as a tacit `0 ≠ 1` standing convention because Section 7's
Completeness Theorem strictly requires `0 = 1` models to be valid CJSs.

### 1. Theorem 5.6 (`main.tex` lines 459–477) — Empty Set vs. `Nonempty W` for `0 = 1`

- **Compiled statement**: For every contact join-semilattice $\underline{B}$, there exists a
  **nonempty** set $W$ and an isomorphic embedding of $\underline{B}$ into the standard
  set-theoretical CJS $2^W$ (with $0 = \emptyset$, $1 = W$, $+ = \cup$, $C = \text{overlap}$).
- **Note**: Definition 3.1 (`main.tex` line 188) defines a CJS by axioms `(1)–(10)`, `(14)`,
  and `(15)` without assuming `0 ≠ 1`. Moreover, Section 7's Completeness Theorem (Theorem 7.1,
  `main.tex` lines 605–612) states that a quantifier-free formula $\varphi$ is provable in logic $L$
  (whose non-logical axioms are `(1)–(10)`, `(14)`, `(15)`) iff $\varphi$ holds in all CJSs iff it
  holds in all finite CJSs of size $\le 2^n + 1$. Because $\neg(1 \le 0)$ fails in the one-element
  algebra `PUnit` (`0 = 1`), $\neg(1 \le 0)$ is not a theorem of $L$
  (`ContactFormula.not_lProves_neg_one_le_zero`), so `PUnit` must be admitted as a valid CJS.
  However, every clan $\Gamma$ satisfies $1 \in \Gamma$ and $0 \notin \Gamma$ (Definition 5.1), so
  $Clans(\underline{B}) = \emptyset$ when $0 = 1$. In fact, for any nonempty $W$, no map
  $h : B \to \mathcal{P}(W)$ can satisfy both $h(0) = \emptyset$ and $h(1) = W$ when $0 = 1$,
  because $\emptyset \neq W$.
- **Lean counterexample (`CjsRepresentation.lean`)**:
  `IsContactJoinSemilattice.punit_not_exists_nonempty_set_embedding` proves
  `IsContactJoinSemilattice PUnit` together with
  `¬ ∃ (W : Type*) (_ : Nonempty W) (h : PUnit → Set W), h ⊥ = ∅ ∧ h ⊤ = Set.univ`.
- **Amended formal statements (`CjsRepresentation.lean`)**:
  1. `IsContactJoinSemilattice.exists_set_cjs_embedding`: unconditional isomorphic embedding into
     `(Set (ContactClan B), ⊆, ∅, univ, ∪, OverlapContact)` allowing `ContactClan B = ∅` when
     `0 = 1` (for `PUnit`, `Set Empty ≃ PUnit` yields an isomorphism).
  2. `IsContactJoinSemilattice.exists_nonempty_set_cjs_embedding`: retains `Nonempty W` under the
     sharp hypothesis `[Nontrivial B]` (matching `IsContactJoinSemilattice.nonempty_contactClan_iff_nontrivial`).

### 2. Theorem 6.8 (`main.tex` lines 547–564) — Empty Frame vs. Nonempty Relational System `(W, R)` for `0 = 1`

- **Compiled statement**: For every distributive contact join-semilattice $\underline{B}$, there
  exists a relational system $(W, R)$ with $R$ reflexive and symmetric (defined in Section 2,
  `main.tex` line 119, as having a **nonempty** carrier set $W$) and an isomorphic embedding of
  $\underline{B}$ into the relational contact algebra of all subsets of $W$.
- **Note**: As in Definition 3.1, Definition 3.3 (`main.tex` line 209) imposes
  axioms `(1)–(13)` and `(ad)` without assuming `0 ≠ 1`. The one-element algebra `PUnit` (with empty
  contact) is a DCJS (`punit_isDistribContactJoinSemilattice`), for which $AP(\underline{B}) = \emptyset$
  (every abstract point requires $1 \in U$ and $0 \notin U$) and no bounded map into $\mathcal{P}(W)$
  exists for any nonempty $W$.
- **Lean counterexample (`DcjsRepresentation.lean`)**:
  `IsDistribContactJoinSemilattice.punit_not_exists_nonempty_rel_embedding` proves
  `IsDistribContactJoinSemilattice PUnit` together with
  `¬ ∃ (W : Type*) (_ : Nonempty W) (_ : W → W → Prop) (h : PUnit → Set W), h ⊥ = ∅ ∧ h ⊤ = Set.univ`.
- **Amended formal statements (`DcjsRepresentation.lean`)**:
  1. `IsDistribContactJoinSemilattice.exists_rel_dcjs_embedding`: unconditional isomorphic embedding
     into `(Set (AbstractPoint B), RelContact AbstractPoint.contactRel)` allowing `AbstractPoint B = ∅`
     when `0 = 1`.
  2. `IsDistribContactJoinSemilattice.exists_nonempty_rel_dcjs_embedding`: retains `Nonempty W`
     under `[Nontrivial B]` (matching `AbstractPoint.nonempty_iff_nontrivial`).

*(Note: Theorems 5.7 and 6.9 do not require $X$ to be nonempty
and hold unconditionally without restriction: on `PUnit`, `TopologicalSpace.RegularCloseds Empty`
is itself a one-element space isomorphic to `PUnit`.)*

## Source & Attribution

- **Title**: *Contact join-semilattices*
- **Author(s)**: Tatyana Ivanova
- **Copyright**: Copyright © 2020 Tatyana Ivanova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.00148 (`arXiv:2012.00148`, submitted 2020-11-30, updated 2021-03-09); DOI: https://doi.org/10.1007/s11225-022-09994-1; Studia Logica, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, lemmas, propositions, corollaries, and
theorems in Sections 2–7 of the paper (Section 8 lists open future research directions in prose).
All paper-specific Lean declarations reside inside `namespace Papers.arxiv_2012_00148`:

- **Section 2 (Preliminaries)**: Relational and topological Boolean contact algebras (`ContactRel`,
  `IsContactAlgebra`, `relSubalgebra`, `TopologicalSpace.RegularCloseds`), join-semilattices
  with zero (`SemilatticeSup.ofOrderBotAxioms`), distributive join-semilattices `(ad)`
  (`IsDistribJoinSemilattice`), join-semilattice ideals, dual ideals (`Order.PFilter`), prime ideals,
  and Grätzer's Prime Ideal Separation Theorem (`IsDistribJoinSemilattice.exists_prime_ideal_disjoint`).
- **Section 3 (Contact Join-Semilattices and DCJS)**: Infinitary axiom schemas `(14) A^1_{m,i}`
  and `(15) A_{n,i}` (`AxiomA1`, `AxiomA`), contact join-semilattices (`IsContactJoinSemilattice`),
  distributive contact join-semilattices (`IsDistribContactJoinSemilattice`), remark derivations
  (`A^1_{1,1} ↔ (C2)`, `A^1_{1,2} → (11)`, `A_{1,1} → (13)`), finite join decomposition `(d_n)` and
  common refinement, and proof that every DCJS is a CJS.
- **Section 4 (Standard Models & Separating Examples)**: Inclusion `IsContactAlgebra → DCJS → CJS`
  (`isContactAlgebra_toIsDistribContactJoinSemilattice`), set-theoretical and relational CJS/DCJS
  structures on bounded union-closed families (`BoundedSupSubalgebra`), topological CJS/DCJS
  structures on families of regular closed sets, and explicit seven-element set-theoretical and
  discrete-topological CJS examples failing `(ad)`.
- **Section 5 (Representation Theorems for CJS)**: Contact clans (`ContactClan`), point clans
  (`set_pointClan`), finite-join clan-extension invariants (`ClanExtensibleOn`), Zorn separation
  lemmas (`exists_clan_mem_of_contact`, `exists_clan_mem_notMem`), set-theoretical representation
  into `Set (ContactClan B)` (with the `[Nontrivial B]` boundary analysis on `PUnit` documented in
  `## Formalization Notes`), and topological representation into `TopologicalSpace.RegularCloseds X` for a
  compact, semiregular, $T_0$ space `X` via the Dimov–Vakarelov theorem (`PaperLib.Order.BooleanAlgebra.ContactAlgebra`).
- **Section 6 (Representation Theorems for DCJS)**: Abstract points (`AbstractPoint`), prime-ideal
  duality (`AbstractPoint.ofPrimeIdeal`), clan decomposition into pairwise-contact abstract points,
  both clan-based and direct Grätzer-separation proofs of abstract-point separation and relational
  contact preservation, relational representation into `(AbstractPoint B, AbstractPoint.contactRel)`
  (with the `[Nontrivial B]` boundary analysis on `PUnit`), and topological representation into
  `TopologicalSpace.RegularCloseds X`.
- **Section 7 (Quantifier-Free Logic `L`)**: Syntax and semantics (`ContactTerm`, `ContactAtom`,
  `ContactFormula`), Hilbert calculus `LProves` over `(1)–(10), (14), (15)`, quotient model
  `ContactFormula.TermQuotient`, six-way completeness `List.TFAE` equivalence (`LProves φ`,
  semantic entailment, topological validity, DCJS validity, CJS validity, and finite CJS validity of
  size `≤ 2^n + 1`), computable decision procedure `decideLProves` yielding `DecidablePred LProves`,
  and concrete provability/unprovability witnesses (including `not_lProves_neg_one_le_zero` in
  `PUnit`, showing why `0 = 1` models belong to the semantics of `L` and CJS).

## Module Map

| Module / Companion Library | Content |
|:--- |:--- |
| `PaperLib.Order.Lattice.DistribJoinSemilattice` | Grätzer join-semilattice axioms, `(ad)` refinement, prime ideal separation theorem |
| `PaperLib.Order.BooleanAlgebra.ContactAlgebra` | `ContactRel`, `IsContactAlgebra`, `ContactClan`, Dimov–Vakarelov topological representation |
| `PaperLib.Logic.ProofTheory.HilbertCompleteness` | Classical `PropForm` Hilbert calculus and completeness |
| `Papers.arxiv_2012_00148.Defs` | Boolean subalgebra contact, `BoundedSupSubalgebra`, `AxiomA1`, `AxiomA`, `IsContactJoinSemilattice`, `IsDistribContactJoinSemilattice`, `AbstractPoint` |
| `Papers.arxiv_2012_00148.Basic` | Section 3 remark derivations, `(d_n)`, common refinement, `DCJS → CJS`, substructure permanence |
| `Papers.arxiv_2012_00148.Examples` | Section 4 standard set/relational/topological models, 7-element CJS-not-DCJS witnesses, `PUnit` |
| `Papers.arxiv_2012_00148.CjsRepresentation` | Section 5 point clans, `ClanExtensibleOn`, Zorn separation lemmas, set & topological representations |
| `Papers.arxiv_2012_00148.DcjsRepresentation` | Section 6 `AbstractPoint` theory, clan & direct relational representations, topological representation |
| `Papers.arxiv_2012_00148.QuantifierFreeLogic` | Section 7 language $\mathcal{L}$, logic $L$, `TermQuotient`, Theorem 7.1 `completeness_tfae`, Corollary 7.2 `decidableLProves` |

## Verification Summary

All paper modules and supporting library modules compile cleanly with zero warnings, zero `sorry`s,
and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
`## Formalization Notes` for the `0 = 1` nonempty-universe boundary note on Theorems 5.6 and 6.8.
