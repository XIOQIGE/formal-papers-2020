# Formalization of *On a connection between fuzzy subgroups and $F$-inverse covers of inverse monoids* (`arXiv:2011.06924v1`)

## Source & Attribution

- **Title**: *On a connection between fuzzy subgroups and $F$-inverse covers of inverse monoids*
- **Author(s)**: Elton Pasku
- **Copyright**: Copyright © 2020 Elton Pasku (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06924 (`arXiv:2011.06924v1`); arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository directory contains a Lean 4 formalization of the definitions, constructions, and theorems in Sections 1–3 of Elton Pasku's paper *On a connection between fuzzy subgroups and $F$-inverse covers of inverse monoids* (`arXiv:2011.06924v1`, 2020), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, the formalization covers:

1. **Dual premorphisms and Petrich's Theorem VII.6.11 (Section 1)**:
   - Dual premorphisms $\psi : H \to M$ from a group $H$ to an inverse monoid $M$, together with automatic identity preservation $\psi(1_H) = 1_M$ under the covering hypothesis $\forall u \in M,\; \exists h \in H,\; u \le \psi(h)$.
   - Both the forward and converse directions of Petrich's Theorem VII.6.11 (`Theorem 1.1`): the construction $F = \{(u, h) \in M \times H \mid u \le \psi(h)\}$ is an $F$-inverse monoid with $\sigma$-maxima $(\psi(h), h)$, maximal group quotient $F/\sigma \simeq^* H$, and surjective idempotent-separating projection $F \to^* M$; conversely, every $F$-inverse cover of $M$ over $H$ arises up to isomorphism in this way.
2. **The categories $\mathfrak{F}\mathfrak{G}$ and $\mathfrak{F}\mathfrak{C}$ (Section 2)**:
   - Rosenfeld's fuzzy subgroups $\mu : G \to [0, 1]$, their triple representation $(G, \mu, U)$ with $U \subseteq [0, 1]$ and surjective $\mu : G \to U$, the commutative idempotent inverse monoid structure on $(U, \wedge, \mu(1))$, and the equivalence between order-preserving top-preserving maps $U \to V$ and monoid homomorphisms $(U, \wedge) \to^* (V, \wedge)$.
   - Category instances (`CategoryTheory.Category`) for the category $\mathfrak{F}\mathfrak{G}$ of fuzzy subgroups and the category $\mathfrak{F}\mathfrak{C}$ of $F$-inverse covers of inverse monoids.
3. **The covering inverse monoid $\mathfrak{C}(G, \mu, U)$, Clifford structure, and the embedding $\Omega : \mathfrak{F}\mathfrak{G} \to \mathfrak{F}\mathfrak{C}$ (Section 3)**:
   - Explicit characterizations of the idempotents $\{(u, 1)\}$, natural partial order, and $\sigma$-classes of $\mathfrak{C}(G, \mu, U)$.
   - Proof that $\mathfrak{C}(G, \mu, U)$ is a Clifford monoid, Green's $\mathcal{H}$ and $\mathcal{R}$ relations coincide, and each maximal subgroup $H_{(u, 1)}$ is group-isomorphic via $(u, h) \mapsto h$ to Das's level subgroup $\mu_u = \{h \in G \mid u \le \mu(h)\} \le G$.
   - Construction of the functor $\Omega : \mathfrak{F}\mathfrak{G} \to \mathfrak{F}\mathfrak{C}$ and proof of the main theorem (`Theorem 3.1`): $\Omega$ is full and faithful (`CategoryTheory.Functor.Full`, `CategoryTheory.Functor.Faithful`, `CategoryTheory.Functor.FullyFaithful`), recovers isomorphism classes (`omegaFunctor_iso_iff`), and uniquely determines $\mu$ on fixed carriers.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`Theorem 1.1`) | `Papers.arxiv_2011_06924.PetrichCover` | `IsDualPremorphism`, `IsIdempotentSeparatingHom`, `PetrichCover`, `petrichCover_isFInverseCover`, `exists_dualPremorphism_mulEquiv_petrichCover` |
| Section 1–2 ($\mathfrak{F}\mathfrak{G}$, $\mathfrak{F}\mathfrak{C}$) | `Papers.arxiv_2011_06924.Categories` | `IsFuzzySubgroup`, `FuzzySubgroupObj`, `FuzzySubgroupHom`, `fuzzyValHomEquivMonoidHom`, `IsSigmaMaxPreserving`, `FInverseCoverObj`, `FInverseCoverHom` |
| Section 3 (Clifford & $\mu_u$) | `Papers.arxiv_2011_06924.CoveringMonoid` | `CoveringInverseMonoid`, `coveringCoverObj`, `isCliffordSemigroup_covering`, `greenH_iff_greenR_of_isCliffordSemigroup`, `levelSubgroup`, `maximalSubgroupMulEquivLevelSubgroup` |
| Section 3 (`Theorem 3.1`) | `Papers.arxiv_2011_06924.Embedding` | `omegaFunctor`, `instFaithfulOmegaFunctor`, `instFullOmegaFunctor`, `omegaFullyFaithful`, `omegaFunctor_iso_iff`, `exampleFuzzySubgroupZMod4` |
