# Defining Phylogenetic Networks Using Ancestral Profiles (`arXiv:2012.00109`)

This directory contains a Lean 4 formalization of Allan Bai, Péter L. Erdős, Charles Semple, and
Mike Steel (2020), *Defining phylogenetic networks using ancestral profiles*
([`arXiv:2012.00109`](https://arxiv.org/abs/2012.00109)), compiled from `orchard2.tex`.

All definitions, theorems, repairs, and counterexamples are formalized inside
`namespace Papers.arxiv_2012_00109` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms. Every compiled
statement (all 14 numbered/named claims in `orchard2.tex`), the Section 3 class inclusions, and
Figures 1–4 are formalized, together with explicit counterexamples and amended statements where the
literal `orchard2.tex` formulation requires refined hypotheses (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

Source preprint: Allan Bai, Péter L. Erdős, Charles Semple, and Mike Steel (2020), *Defining
phylogenetic networks using ancestral profiles* (`arXiv:2012.00109`, compiled from
`orchard2.tex`).

This document records the statement discrepancies and proof-measure adjustments encountered during
formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
together with machine-checked counterexamples and amended theorems inside
`namespace Papers.arxiv_2012_00109`.

### 1. `Theorem main1` — Non-binary uniqueness without in-degree matching (`orchard2.tex:157-161`)

- **Statement in `orchard2.tex:157-161`**: *Let $\mathcal{N}$ be a stack-free orchard network on $X$
  with vertex set $V$. Then, up to isomorphism, $\mathcal{N}$ is the unique phylogenetic network on
  $X$ realising $\Sigma_{\mathcal{N}}$.*
- **Note**: In networks whose reticulations may have in-degree $\ge 3$, an ancestral profile
  determines each non-leaf vertex's path counts to leaves up to non-leaf bijection, but need not
  determine vertex in-degrees (for instance, merging/splitting in-arcs into reticulations of
  in-degree $2$ versus $3$ while preserving path counts). Consequently, non-isomorphic stack-free
  orchard networks with vertices of in-degree $\ge 3$ can share the exact same ancestral profile.
- **Counterexample**: [`ErrataExamples.lean`](Papers/arxiv_2012_00109/ErrataExamples.lean) constructs two $19$-vertex,
  $4$-leaf stack-free orchard networks `errataNN1` and `errataNN2` (`leafParent 0` has in-degree $2$
  in `errataNN1` and $3$ in `errataNN2`, while `leafParent 1` has in-degree $3$ in `errataNN1` and
  $2$ in `errataNN2`) and proves `Papers.arxiv_2012_00109.main1_counterexample`:
  both networks are stack-free and orchard, satisfy `SameAncestralProfile errataNN1 errataNN2`, and
  satisfy `¬ Isomorphic errataNN1 errataNN2`.
- **Amended theorems**: [`Reconstruction.lean`](Papers/arxiv_2012_00109/Reconstruction.lean) proves the binary theorem
  `Papers.arxiv_2012_00109.main1_binary` (and `main1_binary_iso`, assuming `N₁.IsBinary` and
  `N₂.IsBinary`) and the arbitrary-in-degree theorem `Papers.arxiv_2012_00109.main1_inDegMatched`
  (assuming `SameAncestralProfileInDeg N₁ N₂`, matching vertex in-degrees alongside ancestral
  vectors).

### 2. `Theorem main2` — Non-binary uniqueness of stack identifications (`orchard2.tex:174-178`)

- **Statement in `orchard2.tex:174-178`**: *Let $\mathcal{N}$ and $\mathcal{N}'$ be orchard
  networks on $X$. If $\mathcal{N}$ and $\mathcal{N}'$ have the same ancestral profile, then
  $\mathrm{id}(\mathcal{N}) \cong \mathrm{id}(\mathcal{N}')$.*
- **Note**: The proof of `Theorem main2` (`orchard2.tex:373-375`) invokes `Theorem main1`
  after passing from $\Sigma_{\mathcal{N}} = \Sigma_{\mathcal{N}'}$ to
  $\Sigma_{\mathrm{id}(\mathcal{N})} = \Sigma_{\mathrm{id}(\mathcal{N}')}$ via `Lemma lemo2`.
  Because `errataNN1` and `errataNN2` are stack-free, each is isomorphic to its own stack
  identification, so their stack identifications remain non-isomorphic despite sharing the same
  ancestral profile.
- **Counterexample**: `Papers.arxiv_2012_00109.main2_counterexample` in
  [`ErrataExamples.lean`](Papers/arxiv_2012_00109/ErrataExamples.lean) proves `errataNN1.IsOrchard`, `errataNN2.IsOrchard`,
  `SameAncestralProfile errataNN1 errataNN2`, and
  `¬ Isomorphic (stackId errataNN1 errataNN1_isOrchard) (stackId errataNN2 errataNN2_isOrchard)`.
- **Amended theorems**: [`Main2.lean`](Papers/arxiv_2012_00109/Main2.lean) proves `lemo2` in full arbitrary-in-degree
  generality, upgrades it for binary networks in `lemo2_inDegMatched_of_isBinary`, and establishes
  `Papers.arxiv_2012_00109.main2_binary` (`main2_binary_iso`) and
  `Papers.arxiv_2012_00109.main2_inDegMatched`.

### 3. `Lemma tuple2` and 3-clone tuple identification (`orchard2.tex:340-353`)

- **Statement in `orchard2.tex:340-353`**: The tuple operation "identifying $j$" (`orchard2.tex:340-341`)
  hypothesizes three distinct elements $j, k, l$ with $\sigma_j(x) = \sigma_k(x) = \sigma_l(x)$ for
  all $x \in X$, and `Lemma tuple2` (`orchard2.tex:350-353`) states that for *any* phylogenetic
  network $\mathcal{N}$ with a stack arc $(v_j, v_k)$, identifying $j$ produces the ancestral profile
  of the phylogenetic network obtained by deleting $(v_j, v_k)$ and identifying $v_j$ and $v_k$.
- **Discrepancies**:
  1. Without assuming $\mathcal{N}$ is orchard, contracting a stack arc $(v_j, v_k)$ can merge
     parallel arcs from a shared parent of $v_j$ and $v_k$, yielding a vertex with `inDegree = 1`
     and `outDegree = 1` (violating the degree axioms of a `PhylogeneticNetwork`) and leaving no
     phylogenetic network matching the identified tuple.
  2. When $(v_j, v_k)$ is a maximal stack arc whose bottom vertex is a leaf parent and has no
     non-leaf tree child, only two clone columns $j, k$ exist rather than three.
- **Counterexample**: [`ErrataExamples.lean`](Papers/arxiv_2012_00109/ErrataExamples.lean) constructs the $7$-vertex,
  $2$-leaf non-orchard network `errataN7` with stack arc `(3, 4)` (where vertex `2` has arcs to both
  `3` and `4`). Theorem `Papers.arxiv_2012_00109.tuple2_counterexample_digraph` shows
  `contractStackArcDigraph errataN7 3 4` has a vertex with `inDegree = 1` and `outDegree = 1` (hence
  is not the digraph of any `PhylogeneticNetwork`), and
  `Papers.arxiv_2012_00109.tuple2_counterexample_matchesTuple` proves that no `PhylogeneticNetwork`
  on `Fin 2` satisfies `MatchesTuple N' (tupleIdentify (canonicalTuple errataN7) 3)`.
- **Amended theorems**: [`StackIdentifications.lean`](Papers/arxiv_2012_00109/StackIdentifications.lean) weakens the tuple
  hypothesis to two clones matching $u$ and $v$ and proves `Papers.arxiv_2012_00109.tuple2_repaired`
  (with variants `tuple2_of_two_clones`, `tuple2_canonical`, `tuple2_iso`) under `N.IsOrchard`.

### 4. `Lemma lem_new` and `Appendix Lemma 2` — Root grandparent case (`orchard2.tex:432-453`)

- **Statements in `orchard2.tex:432-442, 451-453`**:
  - `Lemma lem_new` (`orchard2.tex:432-442`) states that $\{a, b\}$ is a reticulated cherry with
    reticulation leaf $b$ *and all grandparents of $b$ are tree vertices* if and only if conditions
    (i)–(iii) on ancestor sets hold.
  - `Appendix Lemma 2` (`orchard2.tex:451-453`) states that in a stack-free orchard network with
    reticulated cherry $\{a, b\}$ ($b$ the reticulation leaf), *the grandparents of $b$ are tree
    vertices*.
- **Note**: In `orchard2.tex:91, 95`, the root has `inDegree = 0` and `outDegree = 2`, whereas
  tree vertices have `inDegree = 1` and `outDegree = 2`. Whenever the root is itself a grandparent
  of $b$ (a parent of $p_b$), that grandparent is not a reticulation (`outDegree = 2 ≠ 1`), yet is
  also not a tree vertex (`inDegree = 0 ≠ 1`). Thus the literal reverse (converse) implication in
  `Lemma lem_new` and the literal conclusion in `Appendix Lemma 2` fail when the root is a
  grandparent of $b$.
- **Counterexample**: [`ErrataExamples.lean`](Papers/arxiv_2012_00109/ErrataExamples.lean) constructs the $5$-vertex,
  $2$-leaf binary stack-free orchard network `errataN5` in which `(0, 1)` is a reticulated cherry
  and `errataN5.root` is adjacent to `errataN5.leafParent 1`. Theorems
  `Papers.arxiv_2012_00109.appendix_lemma2_counterexample` and
  `Papers.arxiv_2012_00109.lem_new_counterexample` verify that conditions `(i)–(iii)` hold while
  `¬ errataN5.IsTreeVertex errataN5.root`.
- **Amended theorems**: [`Profiles.lean`](Papers/arxiv_2012_00109/Profiles.lean) proves
  `Papers.arxiv_2012_00109.PhylogeneticNetwork.lem_new_repaired` replacing "all grandparents of
  $b$ are tree vertices" with "no grandparent of $b$ is a reticulation", and
  [`CherryConfluence.lean`](Papers/arxiv_2012_00109/CherryConfluence.lean) proves
  `Papers.arxiv_2012_00109.appendix_lemma2_repaired` concluding
  `¬ N.IsReticulation g ∧ (g = N.root ∨ N.IsTreeVertex g)` (for every stack-free network, even
  without `IsOrchard`).
- **Minor typo**: At `orchard2.tex:168`, Fig. 3's caption writes
  $\mathrm{id}(\mathcal{N}) \cong \mathrm{id}(\mathcal{N})$ instead of
  $\mathrm{id}(\mathcal{N}) \cong \mathrm{id}(\mathcal{N}')$ (note that `\ref{fig1}` at
  `orchard2.tex:168` and `orchard2.tex:430` compiles to Fig. 2 because  is defined
  on Fig. 2, `sameprofile.pdf_t`, at `orchard2.tex:127`).

### 5. `Lemma clones1` — Induction measure for non-binary networks (`orchard2.tex:304, 312`)

- **Proof in `orchard2.tex:304, 312`**: The proof of `Lemma clones1` proceeds by induction on $n + r$
  (number of leaves plus number of reticulations), stating at line 312 that cutting a reticulated
  cherry produces a network with the same number of leaves and one fewer reticulation.
- **Note**: For non-binary networks (`inDegree(p_b) ≥ 3`), a Type-II reticulated-cherry cut
  deletes the arc `(p_a, p_b)` and suppresses `p_a`, leaving `p_b` with `inDegree ≥ 2` and
  `outDegree = 1`, so `p_b` remains a reticulation and $n + r$ does not decrease.
- **Counterexample**: [`ErrataExamples.lean`](Papers/arxiv_2012_00109/ErrataExamples.lean) constructs the $6$-vertex,
  $2$-leaf stack-free orchard network `errataN6` with an in-degree-3 reticulation and proves
  `Papers.arxiv_2012_00109.clones1_measure_counterexample`: cutting `(0, 1)` preserves `|X| + |R| = 3`
  while strictly reducing `|V|` from $6$ to $5$.
- **Formalized proof**: `Papers.arxiv_2012_00109.clones1` in [`Clones.lean`](Papers/arxiv_2012_00109/Clones.lean) keeps
  the exact statement of `Lemma clones1` and proves it by strong induction on total vertex count
  `Fintype.card V`, which strictly decreases on every cherry reduction and every Type-I or Type-II
  reticulated-cherry cut.

### 6. Section 3 prose remark — Non-binary tree-sibling time-consistent stack-free networks (`orchard2.tex:182`)

- **Remark in `orchard2.tex:182`**: *The class of stack-free orchard networks also includes
  tree-sibling time-consistent networks with no stacks. (A proof for the binary case is given
  in [erd19]. This proof generalises to allowing reticulations with in-degree more than two.)*
- **Note**: The binary inclusion holds (`treeSibling_timeConsistent_isStackFree_isOrchard_of_isBinary`
  in [`SecondaryClasses.lean`](Papers/arxiv_2012_00109/SecondaryClasses.lean)), and every non-binary tree-sibling,
  time-consistent, stack-free network with $|V| > 1$ still admits at least one reducible pair
  (`hasReduciblePair_of_treeSibling_timeConsistent_isStackFree`). However, cutting a Type-II
  reticulated cherry in a non-binary network need not preserve tree-siblingness, so a network can
  become stuck after two cuts with no remaining reducible pair.
- **Counterexample**: [`SecondaryClasses.lean`](Papers/arxiv_2012_00109/SecondaryClasses.lean) constructs the $13$-vertex,
  $4$-leaf network `nonbinaryCounterexampleNet` (two in-degree-3 reticulations `7` and `8` sharing
  parents `3, 4` with extra tree parents `5 → (9, 7)` and `6 → (11, 8)`) and proves
  `Papers.arxiv_2012_00109.nonbinary_treeSibling_timeConsistent_isStackFree_not_isOrchard`:
  `nonbinaryCounterexampleNet` is tree-sibling, time-consistent, and stack-free, yet not orchard.

## Source & Attribution

- **Title**: *Defining phylogenetic networks using ancestral profiles*
- **Author(s)**: Allan Bai, Péter L. Erdős, Charles Semple, Mike Steel
- **Copyright**: Copyright © 2020 Allan Bai, Péter L. Erdős, Charles Semple, Mike Steel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.00109 (`arXiv:2012.00109`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Repaired vs. literal statements**: Where literal claims in `orchard2.tex` admit counterexamples
  (arbitrary in-degree `Theorem main1` and `Theorem main2` without in-degree matching or binaryness;
  non-orchard `Lemma tuple2`; `root` as a grandparent in `Lemma lem_new` and `Appendix Lemma 2`;
  the `n + r` induction measure in `Lemma clones1`; and the Section 3 non-binary prose remark), the
  formalization proves explicit counterexample theorems under standard Lean axioms alongside the
  sharp amended theorems (see [Formalization Notes](#formalization-notes)).
- **Prose sections**: The introduction (`orchard2.tex:75-81`) and concluding open questions
  (`orchard2.tex:377-382`) contain background discussion and open problems rather than compiled
  theorems.

## Module Overview

- [`Papers/arxiv_2012_00109.lean`](Papers/arxiv_2012_00109/): entry module importing all leaves.
- [`Defs.lean`](Papers/arxiv_2012_00109/Defs.lean): `PhylogeneticNetwork` on `Digraph` (`PaperLib.Combinatorics.Digraph.Acyclic`),
  vertex degrees/types (`IsTreeVertex`, `IsReticulation`), `IsBinary`, `IsStackFree`, `NetworkIso`,
  `Isomorphic`, `pathCount` via `TauCeti.ArrowWalk`, `ancestralVec`, `SameAncestralProfile`,
  `IsCherry`, `IsReticulatedCherry`, `IsTreeChild`, `IsTreeSibling`, and `IsTimeConsistent`.
- [`CherryOps.lean`](Papers/arxiv_2012_00109/CherryOps.lean): cherry reduction `reduceCherry` and structural lemmas.
- [`CutCherryOps.lean`](Papers/arxiv_2012_00109/CutCherryOps.lean): Type-I and Type-II reticulated-cherry cuts
  `cutReticulatedCherry` and structural lemmas.
- [`CherrySteps.lean`](Papers/arxiv_2012_00109/CherrySteps.lean): `CherryStep`, `CherryReductionSeq`, `HasReduciblePair`,
  and `IsOrchard`.
- [`CherryDiamond.lean`](Papers/arxiv_2012_00109/CherryDiamond.lean): one-step diamond cases (`cherry`/`cherry` and
  `cherry`/`reticulated cherry`).
- [`CherryConfluence.lean`](Papers/arxiv_2012_00109/CherryConfluence.lean): `cherryStep_diamond`, `Proposition pro:orchard`
  (`orchard_complete_of_maximal`), `Appendix Lemma 1` (`appendix_lemma1_cherry`,
  `appendix_lemma1_cut`), and repaired `Appendix Lemma 2` (`appendix_lemma2_repaired`).
- [`Profiles.lean`](Papers/arxiv_2012_00109/Profiles.lean): `Option ℕ` tuple abstraction (`MatchesTuple`, `tupleReduce`,
  `tupleCutTypeI`, `tupleCutTypeII`), `Lemma tuple1`, root-entry bounds, `ancestorSet`, and
  repaired `Lemma lem_new` (`PhylogeneticNetwork.lem_new_repaired`).
- [`Reconstruction.lean`](Papers/arxiv_2012_00109/Reconstruction.lean): isomorphism lifting across reductions/cuts,
  `SameAncestralProfileInDeg`, and repaired `Theorem main1` (`main1_binary`, `main1_binary_iso`,
  `main1_inDegMatched`).
- [`Sinks.lean`](Papers/arxiv_2012_00109/Sinks.lean): stack-arc relation `stackArcRel`, sink equivalence `sinkSetoid`,
  quotient `Sink`, and `sinkBottom`.
- [`Stacks.lean`](Papers/arxiv_2012_00109/Stacks.lean): single stack-arc contraction `contractStackArc` and `Lemma lemo1`
  (`lemo1`).
- [`StackIdentifications.lean`](Papers/arxiv_2012_00109/StackIdentifications.lean): full stack identification `stackId`,
  `Corollary stack1` (`stack1`), `tupleIdentify`, and repaired `Lemma tuple2` (`tuple2_repaired`,
  `tuple2_of_two_clones`, `tuple2_canonical`, `tuple2_iso`).
- [`Clones.lean`](Papers/arxiv_2012_00109/Clones.lean): `AreClones`, `IsMaximalClonePair`, `Lemma clones1` (`clones1`),
  `Corollary clones2` (`clones2`), and `Corollary maximal` (`maximal`).
- [`Main2.lean`](Papers/arxiv_2012_00109/Main2.lean): `Lemma lemo2` (`lemo2`, `lemo2_inDegMatched_of_isBinary`), repaired
  `Theorem main2` (`main2_binary`, `main2_binary_iso`, `main2_inDegMatched`), and Figures 2–3
  (`fig2Net`, `fig2Net'`).
- [`ErrataExamples.lean`](Papers/arxiv_2012_00109/ErrataExamples.lean): verified counterexample networks and theorems
  (`errataN5`, `errataN6`, `errataN7`, `errataNN1`, `errataNN2`).
- [`SecondaryClasses.lean`](Papers/arxiv_2012_00109/SecondaryClasses.lean): `treeChild_isStackFree_isOrchard`,
  `treeSibling_timeConsistent_isStackFree_isOrchard_of_isBinary`, and the non-binary
  counterexample (`nonbinaryCounterexampleNet`).
- [`LadderNetwork.lean`](Papers/arxiv_2012_00109/LadderNetwork.lean): Fig. 4 unbounded binary stack-free orchard family
  (`ladderNetwork`, `unboundedStackFreeOrchard`,
  `exists_binary_stackFree_orchard_three_leaves_unbounded`) and 3-leaf tree-child sharpness
  (`binary_three_leaves_le_seven_vertices_isTreeChild`).
- [`FigOrchard.lean`](Papers/arxiv_2012_00109/FigOrchard.lean): Fig. 1 orchard network (`figOrchardNet`) and properties.

## Statement Coverage

All declarations below reside in `namespace Papers.arxiv_2012_00109`.

| Source Item (`orchard2.tex`) | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Section 2 definitions | `PhylogeneticNetwork`, `IsBinary`, `IsStackFree`, `IsOrchard`, `SameAncestralProfile` | `Defs`, `CherrySteps` | Canonical `Digraph` + `TauCeti.ArrowWalk` |
| Fig. 1 (`orchard.pdf_t`, L104–109, 139, 301) | `figOrchardNet`, `figOrchardNet_isCherry_x3_x4`, `figOrchardNet_isReticulatedCherry_x6_x5`, `figOrchardNet_uvw_ancestralVec_eq`, `figOrchardNet_isOrchard` | `FigOrchard` | 20 vertices, 6 leaves |
| Figs. 2–3 (`sameprofile.pdf_t`, `stack.pdf_t`, L115–128, 163–170) | `fig2Net`, `fig2Net'`, `fig2Net_sameAncestralProfile`, `fig2Net_not_isomorphic`, `fig2Net_isOrchard`, `fig2Net'_isOrchard`, `fig2Net_stackId_isomorphic` | `Main2` | 11-vertex binary orchard pair |
| `Proposition pro:orchard` (L143–148) | `orchard_complete_of_maximal` | `CherryConfluence` | Arbitrary in-degree |
| `Theorem main1` (L157–161) | `main1_binary`, `main1_binary_iso`, `main1_inDegMatched`; counterexample `main1_counterexample` | `Reconstruction`, `ErrataExamples` | Repaired for binary / in-degree matched (see `## Formalization Notes`) |
| `Theorem main2` (L174–178) | `main2_binary`, `main2_binary_iso`, `main2_inDegMatched`; counterexample `main2_counterexample` | `Main2`, `ErrataExamples` | Repaired for binary / in-degree matched (see `## Formalization Notes`) |
| Section 3 classes & Fig. 4 (L180–189) | `treeChild_isStackFree_isOrchard`, `treeSibling_timeConsistent_isStackFree_isOrchard_of_isBinary`, `nonbinary_treeSibling_timeConsistent_isStackFree_not_isOrchard`, `unboundedStackFreeOrchard`, `exists_binary_stackFree_orchard_three_leaves_unbounded`, `binary_three_leaves_le_seven_vertices_isTreeChild` | `SecondaryClasses`, `LadderNetwork` | Non-binary TSTC prose refuted (see `## Formalization Notes`) |
| `Lemma lemo1` (L198–201) | `lemo1` | `Stacks` | Arbitrary in-degree |
| `Corollary stack1` (L221–224) | `stack1` | `StackIdentifications` | `IsStackFree ∧ IsOrchard` |
| `Lemma tuple1` (L274–287) | `tuple1_cherry*`, `tuple1_cut_typeI*`, `tuple1_cut_typeII*` | `Profiles` | Type I and Type II cuts |
| `Lemma clones1` (L291–299) | `clones1`; measure counterexample `clones1_measure_counterexample` | `Clones`, `ErrataExamples` | Proved by `Fintype.card V` induction (see `## Formalization Notes`) |
| `Corollary clones2` (L322–325) | `clones2` | `Clones` | Arbitrary in-degree |
| `Corollary maximal` (L329–332) | `maximal` | `Clones` | Arbitrary in-degree |
| `Lemma tuple2` (L350–353) | `tuple2_repaired`, `tuple2_of_two_clones`, `tuple2_canonical`, `tuple2_iso`; counterexample `tuple2_counterexample_digraph`, `tuple2_counterexample_matchesTuple` | `StackIdentifications`, `ErrataExamples` | Requires `IsOrchard` and 2 clones (see `## Formalization Notes`) |
| `Lemma lemo2` (L355–359) | `lemo2`, `lemo2_inDegMatched_of_isBinary` | `Main2` | Arbitrary in-degree + binary upgrade |
| `Lemma lem_new` (L432–442) | `PhylogeneticNetwork.lem_new_repaired`; counterexample `lem_new_counterexample` | `Profiles`, `ErrataExamples` | Repaired for non-reticulation grandparent (see `## Formalization Notes`) |
| `Appendix Lemma 1` (L447–449) | `appendix_lemma1_cherry`, `appendix_lemma1_cut` | `CherryConfluence` | Arbitrary in-degree |
| `Appendix Lemma 2` (L451–453) | `appendix_lemma2_repaired`; counterexample `appendix_lemma2_counterexample` | `CherryConfluence`, `ErrataExamples` | Repaired: `g = N.root ∨ N.IsTreeVertex g` (see `## Formalization Notes`) |
