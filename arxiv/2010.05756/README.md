# Generalized Groups and Module Groupoids (`arXiv:2010.05756v1`)

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of P. G. Romeo and Sneha K K, *"Generalized Groups and Module Groupoids"* (`arXiv:2010.05756v1`).

## Formalization Notes

The notes below record source-text discrepancies in `main.tex` (`arXiv:2010.05756v1`) encountered during formalization, together with their formal resolutions.

### 1. Definition 2: Connected Groupoid Condition (`main.tex`, Section 2, line 115)

- **Source statement**: Definition 2 defines a groupoid $\mathcal{G}$ to be *connected* if $\mathcal{G}(a, a) \neq \phi$ for each object $a \in V(\mathcal{G})$.
- **Note**: In every category or groupoid $\mathcal{G}$, the identity morphism $1_a$ already lies in $\mathcal{G}(a, a)$, so $\mathcal{G}(a, a) \neq \emptyset$ holds automatically for every groupoid, including disconnected ones. The standard condition intended by the subsequent development (Section 2.2, lines 322 and 353, which requires a morphism between arbitrary pairs of objects $a, b \in V(\mathcal{G})$) is $\mathcal{G}(a, b) \neq \emptyset$ for all $a, b \in V(\mathcal{G})$.
- **Formal disproof & resolution**:
  - `Papers.arxiv_2010_05756.not_connected_of_nonempty_endomorphisms` (`Papers/arxiv_2010_05756/GeneralizedGroups.lean`) provides a formal counterexample to the literal implication on the discrete two-object groupoid over `Bool` (`true` and `false` both have nonempty endomorphism hom-sets via `𝟙`, while `true ⟶ false` is empty).
  - `Papers.arxiv_2010_05756.nonempty_coherentArrows` (`Papers/arxiv_2010_05756/ConnectedGroupoids.lean`) uses the standard connectedness hypothesis `∀ a b : V, Nonempty (a ⟶ b)`.

## Source & Attribution

- **Title**: Generalized groups and module groupoids
- **Authors**: P. G. Romeo, Sneha K K
- **Version & URL**: `arXiv:2010.05756v1` (<https://arxiv.org/abs/2010.05756>)
- **Copyright**: Copyright (c) 2020 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization is an adapted work (AI-generated translation and formalization of the mathematical definitions, statements, and proofs from `main.tex`). No endorsement by the original authors is implied.

## Module Structure

- [`Papers.arxiv_2010_05756.Defs`](Papers/arxiv_2010_05756/Defs.lean): Additive generalized groups via `IsGeneralizedGroup (Multiplicative M)`, local identities `AddGeneralizedGroup.localId`, local inverses `AddGeneralizedGroup.neg`, normality and generalized subgroups, generalized rings (`GeneralizedRing`), left generalized $R$-modules (`GeneralizedModule`), generalized module homomorphisms (`GenModuleHom`), generalized submodules (`IsGenSubmodule`, `GenSubmodule`), total arrows of a groupoid (`GrpdArrow`), generalized group groupoids (`GeneralizedGroupGroupoid`), and generalized module groupoids (`GeneralizedModuleGroupoid`, `GenModuleGroupoidHom`).
- [`Papers.arxiv_2010_05756.GeneralizedGroups`](Papers/arxiv_2010_05756/GeneralizedGroups.lean): Groups as one-object groupoids (`singleObjGroupoid`), pair groupoid composition (`pairGroupoidComp`), the category of small groupoids (`GrpdCategory`), rectangular bands as normal generalized groups (`RectBand`, `RectBand.isNormal`, `RectBand.toReesMatrix`), complete digraphs without multiple edges (`CompleteDigraphEdge`), upper-row $2 \times 2$ matrix generalized groups over a field and over $\mathbb{R}$ (`TopRowMat`, `TopRowMat.localId_eq`, `TopRowMat.inv_eq`, `TopRowMat.localId_mul`, `TopRowMat.isNormal`, `exists_localId_ne_topRowMat_real`), homomorphism preservation (`genGroupHom_preserves`), the category $GG$ (`GenGroupCat`), and the pair generalized group groupoid $G \times G$ (`instGeneralizedGroupGroupoidCodiscrete`).
- [`Papers.arxiv_2010_05756.ConnectedGroupoids`](Papers/arxiv_2010_05756/ConnectedGroupoids.lean): Normal additive generalized group structure $\mathcal{G}^*$ on a thin connected groupoid (`ThinConnectedGrpd`), symmetric coherent transition arrows $h_{ab}$ in an arbitrary nonempty connected groupoid (`CoherentArrows`, `nonempty_coherentArrows`, `CoherentConnectedGrpd`), and the generalized ring $S \times S$ (`RectBandRing`, instantiated at $\mathbb{R}^2$).
- [`Papers.arxiv_2010_05756.GeneralizedModules`](Papers/arxiv_2010_05756/GeneralizedModules.lean): Fibered generalized $R$-modules $M \times M$ and their $R$-module fibers $M_x$ (`FiberedGenMod`, `FiberedGenMod.Fiber`, instantiated at $\mathbb{R}$), preservation of local identities and local inverses under scalar action (`GeneralizedModule.localId_smul`, `GeneralizedModule.neg_smul`), the trivial submodule $e(M)$ of local identities (`localIdSubmodule`), kernel and image generalized submodules (`GenModuleHom.ker`, `GenModuleHom.range`), cyclic generalized $R$-modules as ordinary $R$-modules (`cyclic_add_comm`, `cyclicToAddCommGroup`, `cyclicToModule`), and Cartesian products of generalized $R$-modules (`Prod.instGeneralizedModule`).
- [`Papers.arxiv_2010_05756.ModuleGroupoids`](Papers/arxiv_2010_05756/ModuleGroupoids.lean): The category $\mathcal{GM}$ of generalized $R$-modules (`GenModuleCat`), the pair generalized module groupoid $M \times M$ (`instGeneralizedModuleGroupoidCodiscrete`), the category $\mathcal{GMG}$ of generalized $R$-module groupoids (`GenModuleGroupoidCat`), the pair functor $F : \mathcal{GM} \to \mathcal{GMG}$ (`pairFunctor`), and arbitrary indexed products $\prod_{i \in I} M_i$ of generalized $R$-module groupoids (`Pi.instGeneralizedGroupGroupoid`, `Pi.instGeneralizedModuleGroupoid`).

## Source Correspondence (`main.tex`)

| Paper Item | Source Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Examples 1–2 (group as one-object groupoid) | Section 2, lines 105–110, 118–120 | `singleObjGroupoid` |
| Definition 2 (groupoid & connected groupoid) | Section 2, lines 112–116 | `CategoryTheory.Groupoid`, `not_connected_of_nonempty_endomorphisms` (see `## Formalization Notes`) |
| Example 3 (pair groupoid $X \times X$) | Section 2, lines 121–127 | `pairGroupoidComp`, `CategoryTheory.Codiscrete` |
| Definition 3 & category $\mathbf{Gpd}$ | Section 2, lines 128–144 | `CategoryTheory.Functor`, `GrpdCategory` |
| Definitions 4–6 (generalized group, normal, subgroup) | Section 2.1, lines 158–180 | `IsGeneralizedGroup`, `GeneralizedGroup.IsNormal`, `GeneralizedGroup.IsSubgroup` |
| Theorem 1 (rectangular band as normal generalized group) | Section 2.1, lines 182–201 | `RectBand`, `RectBand.instIsGeneralizedGroup`, `RectBand.isNormal`, `RectBand.toReesMatrix` |
| Example 4 (complete digraph without multiple edges) | Section 2.1, lines 202–225 | `CompleteDigraphEdge`, `completeDigraphEdge_isNormal` |
| Example 5 (upper-row $2 \times 2$ matrix generalized group) | Section 2.1, lines 227–244 | `TopRowMat`, `TopRowMat.localId_eq`, `TopRowMat.inv_eq`, `TopRowMat.localId_mul`, `TopRowMat.isNormal`, `exists_localId_ne_topRowMat_real` |
| Definition 7, Theorem 2 & category $GG$ | Section 2.1, lines 246–264 | `genGroupHom_preserves`, `GenGroupCat` |
| Definition 8 (generalized group groupoid) | Section 2.1, lines 266–295 | `GrpdArrow`, `GeneralizedGroupGroupoid` |
| Example 6 (pair generalized group groupoid $G \times G$) | Section 2.1, lines 296–312 | `instGeneralizedGroupGroupoidCodiscrete` |
| Thin connected groupoid $\mathcal{G}^*$ | Section 2.2, lines 316–349 | `ThinConnectedGrpd`, `ThinConnectedGrpd.localId_eq`, `ThinConnectedGrpd.neg_eq`, `ThinConnectedGrpd.isNormal` |
| Connected groupoid with coherent transitions $h_{ab}$ | Section 2.2, lines 351–393 | `CoherentArrows`, `nonempty_coherentArrows`, `CoherentConnectedGrpd`, `CoherentConnectedGrpd.localId_mk`, `CoherentConnectedGrpd.neg_mk` |
| Definition 9 (generalized ring) | Section 2.2, lines 397–407 | `GeneralizedRing`, `GeneralizedRing.localId_mul` |
| Example 7 (generalized ring $S \times S$ and $\mathbb{R}^2$) | Section 2.2, lines 408–412 | `RectBandRing`, `RectBandRing.instGeneralizedRing` |
| Definition 10 (generalized $R$-module) | Section 3, lines 417–433 | `GeneralizedModule` |
| Proposition 1 & Example 8 ($M \times M$ and fibers $M_x$) | Section 3, lines 434–520 | `FiberedGenMod`, `FiberedGenMod.instGeneralizedModule`, `FiberedGenMod.Fiber`, `FiberedGenMod.Fiber.instModule` |
| Theorem 3 ($e(r \cdot m) = r \cdot e(m)$ and $-(r \cdot m) = r \cdot (-m)$) | Section 3, lines 521–545 | `GeneralizedModule.localId_smul`, `GeneralizedModule.neg_smul` |
| Definitions 11–12 (generalized module hom & submodule) | Section 3, lines 547–560 | `GenModuleHom`, `IsGenSubmodule`, `GenSubmodule` |
| Proposition 2 & Remark ($e(M)$ and $M$ as submodules) | Section 3, lines 562–581 | `localIdSubmodule`, `GenSubmodule.top` |
| Theorem 4 (kernel and image generalized submodules) | Section 3, lines 583–631 | `GenModuleHom.ker`, `GenModuleHom.range` |
| Theorem 5 (cyclic generalized $R$-modules are $R$-modules) | Section 3, lines 633–647 | `cyclic_add_comm`, `cyclicToAddCommGroup`, `cyclicToModule` |
| Note 6 (category $\mathcal{GM}$) | Section 3, lines 648–653 | `GenModuleCat` |
| Result 7 (Cartesian product $M \times N$ of generalized modules) | Section 3, lines 654–660 | `Prod.instGeneralizedModule` |
| Definition 13 (generalized module groupoid) | Section 3, lines 662–676 | `GeneralizedModuleGroupoid` |
| Example 9 (pair generalized module groupoid $M \times M$) | Section 3, lines 678–700 | `instGeneralizedModuleGroupoidCodiscrete` |
| Definition 14 & category $\mathcal{GMG}$ | Section 3, lines 702–710 | `GenModuleGroupoidHom`, `GenModuleGroupoidCat` |
| Proposition 3 (pair functor $F : \mathcal{GM} \to \mathcal{GMG}$) | Section 3, lines 711–741 | `pairFunctor` |
| Proposition 4 (arbitrary products $\prod_{i \in I} M_i$) | Section 3, lines 743–780 | `Pi.instGeneralizedGroupGroupoid`, `Pi.instGeneralizedModuleGroupoid` |
