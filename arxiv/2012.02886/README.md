# Formalization of `arXiv:2012.02886v1` — *A category theory approach using preradicals to model information flows in networks*

## Formalization Notes

Formalized source: Sebastian Pardo G. and Gabriel A. Silva, *A category theory approach using
preradicals to model information flows in networks*,
[`arXiv:2012.02886v1`](https://arxiv.org/abs/2012.02886), `main.tex`.

---

### Note 1: Empty-Subset Boundary (`l = 0`) in Corollary 4.4

1. **Source location**: `main.tex` (`arXiv:2012.02886v1`),
   Section 4, Corollary 4.4, lines 411–418.
2. **Mathematical issue**: Corollary 4.4 states that for a commutative $G$-module $M$ on a DAG
   with $n$ sources and $m$ sinks, the persistence of sources
   $W_{s_{i_1}}, \dots, W_{s_{i_l}}$ for $0 \le l < n$ equals
   $\alpha_{\underline{M}}^{\lim(M)}(\mathrm{colim}(M))$ restricted to morphisms
   $f : \lim(M) \to \mathrm{colim}(M)$ factoring through some $\eta_{s_{i_j}}$ with
   $j \in \{1, \dots, l\}$. When $l = 0$, the source subset $T = \emptyset$ is empty, so there are
   no factorized morphisms; the restricted sum evaluates to $\{0\} = \bot \le \mathrm{colim}(M)$.
   On any connected multi-source DAG with $n \ge 2$ sources and $P(M) \neq \{0\}$ (for instance, the
   2-source, 2-sink hourglass $0 \to 2 \leftarrow 1$, $2 \to 3$, $2 \to 4$ over $\mathbb{Q}$ with
   vertex modules $\mathbb{Q}$ and identity edge maps), $P(M) \cong \mathbb{Q} \neq \{0\}$.
   Restricting to $1 \le l < n$ (nonempty source subsets) makes the statement true.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2012_02886.sourceSubset_diagramAlphaRestricted_empty`
     (`Papers/arxiv-2012.02886/MultiSourcePersistence.lean`)
   - `Papers.arxiv_2012_02886.exists_multiSource_empty_subset_ne_persistence`
     (`Papers/arxiv-2012.02886/MultiSourcePersistence.lean`)
4. **Sharp amended theorem**:
   - `Papers.arxiv_2012_02886.corollary_sourceSubset_persistence_eq`
     (`Papers/arxiv-2012.02886/MultiSourcePersistence.lean`, assuming `T.Nonempty`)
   - `Papers.arxiv_2012_02886.sinkSubset_persistence_eq`
     (`Papers/arxiv-2012.02886/MultiSourcePersistence.lean`, dual nonempty sink subset)

---

### Internal Notation and Implicit-Assumption Notes

These minor typographical slips and tacit standing assumptions in `arXiv:2012.02886v1` do not
affect the intended mathematical statements and are resolved consistently across the formalization:

- **Covariant arrow direction in Definition 2.3** (`main.tex`, line 121): writes
  $f_e : W_v \to W_u$ for $e = (u, v)$, whereas lines 111, 130, 139, 156, and Section 4 all use
  the covariant direction $f_e : W_u \to W_v$ formalized in `CommutativeGModule`.
- **Weak connectivity for $\varphi_M : \lim(M) \to \mathrm{colim}(M)$** (`main.tex`, lines
  171–179, 384–418): lines 171–179 implicitly require the underlying DAG to be nonempty and weakly
  connected so that $\pi_v \gg \iota_v$ is independent of $v \in V$. On a disconnected 2-vertex
  graph over $\mathbb{Q}$, `not_limit_π_comp_colimit_ι_eq_bot_fin_two` (`Preliminaries.lean`)
  verifies that $\pi_0 \gg \iota_0 \neq \pi_1 \gg \iota_1$; `persistenceMap` and Propositions
  4.1, 4.3, and Corollary 4.4 explicitly assume `[Nonempty V]` and
  `D.toSimpleGraphInclusive.Preconnected`.
- **Finiteness hypothesis `[Finite V]` in Propositions 4.1, 4.3, and Corollary 4.4** (`main.tex`,
  lines 285–317, 384–418): source/sink reachability (used to factor cones through sources and
  cocones through sinks, and to obtain limiting source cones and colimiting sink cocones) fails on
  infinite acyclic DAGs. Accordingly, Propositions 4.1, 4.3, and Corollary 4.4 explicitly assume
  `[Finite V]` alongside `[Nonempty V]` and `D.toSimpleGraphInclusive.Preconnected`.
- **Binary meet notation** (`main.tex`, line 221): displays $(\sigma \wedge \tau)(M) =
  \sigma(M) \cap \sigma(M)$ instead of $\sigma(M) \cap \tau(M)$ (cf. line 233);
  `preradicalDiagram_inf_obj` (`Preradicals.lean`) uses `σ (F.obj j) ⊓ τ (F.obj j)`.
- **Standard persistence interval index** (`main.tex`, line 323): Proposition 4.2(1) writes
  $\{X_i, \dots, X_p\}$ in prose while evaluating $H_k(X_{i+p})$ on lines 323, 330, 332, and 617;
  `chainInterval n i p` (`SingleSourcePersistence.lean`) formalizes $\{j \mid i \le j \le i + p\}$.
- **Proper-subset wording before Corollary 4.4** (`main.tex`, line 411): introduces "a proper
  subset of sinks" before giving the source-subset formula $W_{s_{i_1}}, \dots, W_{s_{i_l}}$;
  `MultiSourcePersistence.lean` proves both `corollary_sourceSubset_persistence_eq` and
  `sinkSubset_persistence_eq`.
- **Projection subscript in Section 5** (`main.tex`, line 535): writes
  $\sum_{r=1}^2 (h_r \circ \rho_1)(\lim(A))$ instead of $\rho_n$ (cf. Figure 1 on line 522 and
  lines 536, 541–542); `sourceProductFlow_iSup_eq_range` (`InformationFlow.lean`) uses
  `LinearMap.proj i` uniformly.

## Source & Attribution

- **Title**: *A category theory approach using preradicals to model information flows in networks*
- **Author(s)**: Sebastian Pardo G., Gabriel A. Silva
- **Copyright**: Copyright © 2020 Sebastian Pardo G., Gabriel A. Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02886 (`arXiv:2012.02886v1`); arXiv math.CT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Shared Foundations

- **Source file**: `main.tex` (`arXiv:2012.02886v1`)
- **Root module**: `Papers.arxiv_2012_02886` ([`Papers/arxiv-2012.02886.lean`](Papers/arxiv_2012_02886/))
- **Axiom profile**: Complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero external axiomatized theorems and zero open-conjecture hypotheses.
- **Reused upstream foundations**:
  - `Mathlib`: `CategoryTheory.Paths`, `ModuleCat`, `AlgebraicTopology.singularHomologyFunctor`, `DirectSum.toModule`, `LinearMap`, `Module.finrank`.
  - `TauCeti`: `TauCeti.OrderedSimplicialChain`, ordered simplicial boundary and homology (`TauCeti.AlgebraicTopology.SimplicialComplex.*`).
  - `PaperLib`:
    - `PaperLib.CategoryTheory.Abelian.ModulePreradical` (`ModuleCat.ModulePreradical`, complete lattice operations, product `comp`, colon `colon`, quotient naturality, abelian correspondence, `torsionPreradical`/`imagePreradical` API)
    - `PaperLib.CategoryTheory.Abelian.PreradicalGenerators` (`ModuleCat.alphaPreradical`, `ModuleCat.omegaPreradical`, Galois adjunctions, prototype generation, generalized direct-sum commutation)
    - `PaperLib.CategoryTheory.Abelian.Preradical`
    - `PaperLib.Combinatorics.Digraph.Acyclic`
    - `PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare`
- **Scope note**: Section 1 (motivation/examples) and Section 6 (concluding discussion) contain narrative context rather than formal theorems; all mathematical definitions, constructions, examples, propositions, corollaries, diagrams, and Appendix A constructions in Sections 2–5 and Appendix A are formalized (with Corollary 4.4's `l = 0` boundary case disproved and sharpened to nonempty subsets in `## Formalization Notes`).

## Module Breakdown

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv-2012.02886/Preliminaries.lean`](Papers/arxiv_2012_02886/Preliminaries.lean) | 1,099 | Section 2 & Appendix A: graph filtrations, quiver representations, `CommutativeGModule`, limits/colimits, `persistenceMap`, `persistence`, ordered simplicial homology & persistence groups |
| [`Papers/arxiv-2012.02886/DiagramPreradicals.lean`](Papers/arxiv_2012_02886/DiagramPreradicals.lean) | 901 | Section 3 `2`-torsion Example & Section 4 diagram-restricted $\alpha/\omega$ operators: `diagramAlphaRestricted`, `diagramAlpha`, `diagramOmegaRestricted`, `diagramOmega`, `twoTorsionPreradical`, and concrete `ℤ`/`ZMod 4`/`ℚ` witnesses |
| [`Papers/arxiv-2012.02886/Preradicals.lean`](Papers/arxiv_2012_02886/Preradicals.lean) | 957 | Section 3: `2`-torsion restriction maps, categorical & module preradicals, diagram actions, lattice/product/colon evolution, $\alpha/\omega$ prototype generation, Prop. 3.2 direct-sum commutation |
| [`Papers/arxiv-2012.02886/SingleSourcePersistence.lean`](Papers/arxiv_2012_02886/SingleSourcePersistence.lean) | 791 | Section 4: Chambers–Letscher Lemma 3.3 limit/colimit cones, Prop. 4.1, Prop. 4.2 standard & multidimensional persistence and rank invariant |
| [`Papers/arxiv-2012.02886/MultiSourcePersistence.lean`](Papers/arxiv_2012_02886/MultiSourcePersistence.lean) | 797 | Section 4: cone/cocone source-sink factorization, $\delta$ and $\underline{M}$, extended DAG & Prop. 4.3, Cor. 4.4 + `l = 0` formalization note, $\omega$ indirect persistence |
| [`Papers/arxiv-2012.02886/InformationFlow.lean`](Papers/arxiv_2012_02886/InformationFlow.lean) | 1,056 | Section 5: multi-arrow quiver paths, single-preradical & multi-preradical direct-sum aggregation, Figure 1 multi-connection flow & source subsets |
| [`Papers/arxiv-2012.02886.lean`](Papers/arxiv_2012_02886/) | 131 | Top-level paper module re-exporting all six submodules |

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Def. 2.1 (lines 95–101) | `Preliminaries.lean` | `GraphFiltration`, `GraphFiltration.ofMonotone`, `GraphFiltration.toTopDiagram`, `GraphFiltration.isCommutativeTop_ofMonotone` |
| Sec. 2, Def. 2.2–2.4, Cond. (lines 106–132) | `Preliminaries.lean` | `IsCommutativeRep`, `DagVertex`, `CommutativeGModule`, `GraphFiltration.singularHomologyRep`, `GraphFiltration.persistenceGModule` |
| Sec. 2, Limits, Colimits, Def. 2.5 (lines 134–181) | `Preliminaries.lean` | `isConnected_paths_of_preconnected`, `limit_π_comp_colimit_ι_eq`, `persistenceMap`, `persistence`, `not_limit_π_comp_colimit_ι_eq_bot_fin_two` |
| App. A (lines 608–618) | `Preliminaries.lean` | `simplicialInclusion`, `simplicialCycles`, `simplicialBoundaries`, `orderedSimplicialHomologyFunctor`, `orderedSimplicialChainComplexHomologyEquiv_naturality`, `simplicialPersistenceGroup`, `orderedSimplicialHomologyFunctor_map_range`, `simplicialFiltrationGModule`, `simplicialFiltrationGModuleNatIso` |
| Sec. 3, `2`-torsion Example (lines 187–202) | `DiagramPreradicals.lean` & `Preradicals.lean` | `twoTorsionPreradical`, `twoTorsionPreradical_colon_strict_chain`, `twoTorsionPreradical_map_mem`, `twoTorsionRestrictionMap`, `twoTorsionRestrictionMap_comm`, `twoTorsionRestrictionMap_zmod_four_nontrivial` |
| Sec. 3, Def. 3.1 & diagrams (lines 206–250) | `Preradicals.lean` | `categoricalPreradical_comm`, `modulePreradicalRestrictionMap`, `preradicalDiagram`, `preradicalDiagramι`, `posetPreradicalDiagram_comm`, `preradicalDiagramMulIso`, `preradicalDiagramColonQuotientEquiv` |
| Sec. 3, $\alpha/\omega$ & Prop. 3.2 (lines 251–267) | `DiagramPreradicals.lean` & `Preradicals.lean` | `alphaPreradical_eq_iSup_hom`, `omegaPreradical_eq_iInf_hom`, `preradical_eq_iSup_alpha_eq_iInf_omega`, `twoIntSubmodule`, `alpha_omega_twoIntSubmodule_strict_chain`, `preradicalDirectSumIso`, `preradical_directSum_iso` |
| Sec. 4, Chambers–Letscher Lem. 3.3 & Prop. 4.1 (lines 273–317) | `DiagramPreradicals.lean` & `SingleSourcePersistence.lean` | `diagramAlpha`, `isLimitSourceCone`, `limitIsoSource`, `isColimitSinkCocone`, `colimitIsoSink`, `diagramAlpha_singleSource_singleSink_eq_range`, `persistence_singleSource_singleSink_eq_map_diagramAlpha`, `preradical_persistenceMap_le` |
| Sec. 4, Prop. 4.2(1)–(2) (lines 318–340) | `SingleSourcePersistence.lean` | `chainInterval`, `standardPersistence_eq_diagramAlpha`, `simplicialPersistenceGroup_eq_diagramAlpha`, `gridDigraph`, `gridBox`, `multidimPersistence_eq_diagramAlpha`, `multidimRankInvariant_eq_diagramAlpha` |
| Sec. 4, Factorization, $\delta$, $\underline{M}$ & Prop. 4.3 (lines 343–409) | `MultiSourcePersistence.lean` | `cone_factorizes_through_source`, `cocone_factorizes_through_sink`, `coneSourceProductMap`, `comap_cone_π_top_eq_comap_sourceProductMap`, `underlineSubmodule`, `extendedGModuleRep`, `multiSource_persistence_eq_diagramAlpha` |
| Sec. 4, Cor. 4.4 & $\omega$ (lines 411–426) | `DiagramPreradicals.lean` & `MultiSourcePersistence.lean` | `diagramAlphaRestricted`, `diagramOmega`, `sourceSubset_diagramAlphaRestricted_eq_iSup`, `corollary_sourceSubset_persistence_eq`, `sinkSubset_persistence_eq`, `exists_multiSource_empty_subset_ne_persistence`, `omegaPreradical_persistenceMap_comm` |
| Sec. 5 (lines 428–559, Fig. 1) | `InformationFlow.lean` | `quiverPathPreradical_comm`, `binarySinglePreradicalMap`, `directSumSinglePreradicalMap`, `binaryJoinPreradicalMap`, `multiPreradicalDirectSumMap`, `sourceProductFlow_iSup_eq_range`, `sourceSubsetFlow_factorized_eq`, `networkExtendedDiagram_diagramAlpha_colimSink` |
