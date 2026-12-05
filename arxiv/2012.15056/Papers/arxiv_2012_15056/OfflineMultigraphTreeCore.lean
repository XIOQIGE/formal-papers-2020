module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2012_15056.OnlineColoring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions & Local Invariants for Multi-Graph Tree Coloring (Section 4.2)

This module defines multi-graph forests and trees (`IsMultigraphForest`, `IsMultigraphTree`),
rooted BFS traversal orderings (`IsValidTreeTraversal`), the exact FIFO BFS state machines for
Algorithms 3 & 4 (`treeBFSRun`, `alg3Run`, `alg4Run`), and the local bin-packing invariants
(`VertexPackInv`, `freshColorsFor`, `ParentSplit`) bridging `vertexPackRun` to `nextFitHeadSum`
and `nextFitClosedCount`.
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

universe u v

/-! ### Multi-graph forests, trees, and rooted BFS traversals -/

/-- An undirected loopless multi-graph whose underlying simple graph is acyclic
(a multi-graph forest, possibly with multiple connected components). -/
def IsMultigraphForest {V : Type u} {E : Type v} (G : Combinatorics.Multigraph V E) : Prop :=
  G.IsLoopless ∧ G.toSimpleGraph.IsAcyclic

/-- Characterization of `IsMultigraphForest`. -/
theorem isMultigraphForest_iff {V : Type u} {E : Type v} {G : Combinatorics.Multigraph V E} :
    IsMultigraphForest G ↔ G.IsLoopless ∧ G.toSimpleGraph.IsAcyclic := Iff.rfl

/-- A multi-graph forest is loopless. -/
theorem IsMultigraphForest.isLoopless {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphForest G) : G.IsLoopless := hG.1

/-- The underlying simple graph of a multi-graph forest is acyclic. -/
theorem IsMultigraphForest.isAcyclic {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphForest G) : G.toSimpleGraph.IsAcyclic :=
  hG.2

/-- An undirected loopless multi-graph whose underlying simple graph is a tree
(Section 4.2, `main.tex:335-340`). -/
def IsMultigraphTree {V : Type u} {E : Type v} (G : Combinatorics.Multigraph V E) : Prop :=
  G.IsLoopless ∧ G.toSimpleGraph.IsTree

/-- Characterization of `IsMultigraphTree`. -/
theorem isMultigraphTree_iff {V : Type u} {E : Type v} {G : Combinatorics.Multigraph V E} :
    IsMultigraphTree G ↔ G.IsLoopless ∧ G.toSimpleGraph.IsTree := Iff.rfl

/-- A multi-graph tree is loopless. -/
theorem IsMultigraphTree.isLoopless {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphTree G) : G.IsLoopless := hG.1

/-- The underlying simple graph of a multi-graph tree is a tree. -/
theorem IsMultigraphTree.isTree {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphTree G) : G.toSimpleGraph.IsTree := hG.2

/-- Every multi-graph tree is a multi-graph forest. -/
theorem IsMultigraphTree.isMultigraphForest {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphTree G) : IsMultigraphForest G :=
  ⟨hG.1, hG.2.isAcyclic⟩

/-- The finite set of parallel edges linking vertices `u` and `v` in a finite-edge multigraph
`G`. -/
noncomputable def parallelEdges {V : Type u} {E : Type v} [Fintype E]
    (G : Combinatorics.Multigraph V E) (u v : V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e ↦ G.IsLink e u v)

/-- Membership characterization of `parallelEdges`. -/
theorem mem_parallelEdges {V : Type u} {E : Type v} [Fintype E]
    (G : Combinatorics.Multigraph V E) {u v : V} {e : E} :
    e ∈ parallelEdges G u v ↔ G.IsLink e u v := by
  classical
  simp [parallelEdges]

/-- Symmetry of `parallelEdges`. -/
theorem parallelEdges_comm {V : Type u} {E : Type v} [Fintype E]
    (G : Combinatorics.Multigraph V E) (u v : V) :
    parallelEdges G u v = parallelEdges G v u := by
  ext e
  simp only [mem_parallelEdges, Combinatorics.Multigraph.isLink_comm]

/-- A vertex `v` is a child of `u` in the tree rooted at `r` if `u` and `v` are adjacent and
`dist r v = dist r u + 1`. -/
def IsTreeChild {V : Type u} {E : Type v} (G : Combinatorics.Multigraph V E) (r u v : V) : Prop :=
  G.Adj u v ∧ G.toSimpleGraph.dist r v = G.toSimpleGraph.dist r u + 1

/-- Characterization of `IsTreeChild`. -/
theorem isTreeChild_iff {V : Type u} {E : Type v} {G : Combinatorics.Multigraph V E} {r u v : V} :
    IsTreeChild G r u v ↔ G.Adj u v ∧ G.toSimpleGraph.dist r v = G.toSimpleGraph.dist r u + 1 :=
  Iff.rfl

/-- Adjacency of parent and child in `IsTreeChild`. -/
theorem IsTreeChild.adj {V : Type u} {E : Type v} {G : Combinatorics.Multigraph V E} {r u v : V}
    (h : IsTreeChild G r u v) : G.Adj u v := h.1

/-- Distance increase from parent to child in `IsTreeChild`. -/
theorem IsTreeChild.dist_eq {V : Type u} {E : Type v} {G : Combinatorics.Multigraph V E}
    {r u v : V} (h : IsTreeChild G r u v) :
    G.toSimpleGraph.dist r v = G.toSimpleGraph.dist r u + 1 := h.2

/-- Valid child-ordering and parallel-edge-ordering data for running FIFO BFS (Algorithms 3 & 4)
on a rooted multi-graph tree `(G, r)`. -/
def IsValidTreeTraversal {V : Type u} {E : Type v} (G : Combinatorics.Multigraph V E) (r : V)
    (childrenOf : V → List V) (bundleOf : V → V → List E) : Prop :=
  (∀ u : V, (childrenOf u).Nodup ∧ ∀ v : V, v ∈ childrenOf u ↔ IsTreeChild G r u v) ∧
  (∀ u v : V, (bundleOf u v).Nodup ∧ ∀ e : E, e ∈ bundleOf u v ↔ G.IsLink e u v)

/-- Characterization of `IsValidTreeTraversal`. -/
theorem isValidTreeTraversal_iff {V : Type u} {E : Type v} {G : Combinatorics.Multigraph V E}
    {r : V} {childrenOf : V → List V} {bundleOf : V → V → List E} :
    IsValidTreeTraversal G r childrenOf bundleOf ↔
      (∀ u : V, (childrenOf u).Nodup ∧ ∀ v : V, v ∈ childrenOf u ↔ IsTreeChild G r u v) ∧
      (∀ u v : V, (bundleOf u v).Nodup ∧ ∀ e : E, e ∈ bundleOf u v ↔ G.IsLink e u v) := Iff.rfl

/-- Child lists in a valid traversal have no duplicates. -/
theorem IsValidTreeTraversal.children_nodup {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} {r : V} {childrenOf : V → List V}
    {bundleOf : V → V → List E} (h : IsValidTreeTraversal G r childrenOf bundleOf) (u : V) :
    (childrenOf u).Nodup := (h.1 u).1

/-- Membership in `childrenOf u` matches `IsTreeChild G r u v`. -/
theorem IsValidTreeTraversal.mem_children_iff {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} {r : V} {childrenOf : V → List V}
    {bundleOf : V → V → List E} (h : IsValidTreeTraversal G r childrenOf bundleOf) (u v : V) :
    v ∈ childrenOf u ↔ IsTreeChild G r u v := (h.1 u).2 v

/-- Parallel-edge bundle lists in a valid traversal have no duplicates. -/
theorem IsValidTreeTraversal.bundle_nodup {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} {r : V} {childrenOf : V → List V}
    {bundleOf : V → V → List E} (h : IsValidTreeTraversal G r childrenOf bundleOf) (u v : V) :
    (bundleOf u v).Nodup := (h.2 u v).1

/-- Membership in `bundleOf u v` matches `G.IsLink e u v`. -/
theorem IsValidTreeTraversal.mem_bundle_iff {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} {r : V} {childrenOf : V → List V}
    {bundleOf : V → V → List E} (h : IsValidTreeTraversal G r childrenOf bundleOf)
    (u v : V) (e : E) :
    e ∈ bundleOf u v ↔ G.IsLink e u v := (h.2 u v).2 e

/-- Every finite multigraph admits a valid rooted tree traversal ordering. -/
theorem exists_validTreeTraversal {V : Type u} {E : Type v} [Finite V] [Finite E]
    (G : Combinatorics.Multigraph V E) (r : V) :
    ∃ (childrenOf : V → List V) (bundleOf : V → V → List E),
      IsValidTreeTraversal G r childrenOf bundleOf := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  refine ⟨fun u ↦ (Finset.univ.filter fun v ↦ IsTreeChild G r u v).toList,
    fun u v ↦ (parallelEdges G u v).toList, ?_, ?_⟩
  · intro u
    refine ⟨Finset.nodup_toList _, fun v ↦ ?_⟩
    simp
  · intro u v
    refine ⟨Finset.nodup_toList _, fun e ↦ ?_⟩
    simp [mem_parallelEdges]

/-! ### Faithful FIFO BFS state machine for Algorithms 3 & 4 -/

/-- Local bin-packing state maintained while visiting a vertex `u` and coloring the edge bundles
to its children, parameterized by the number of item classes `M` (`M = 1` for NEXT-FIT /
Algorithm 3; `M = 12` for HARMONIC₁₂ / Algorithm 4). -/
@[ext]
structure VertexPackState (E : Type v) (M : ℕ) where
  /-- Current color assignment on edges. -/
  colorOf : E → ℕ
  /-- Set of colors already used (or currently open) at the active vertex `u`. -/
  used : Finset ℕ
  /-- Currently open color for each item class `t : Fin M`. -/
  openCol : Fin M → ℕ
  /-- Current weight load at vertex `u` in `openCol t`. -/
  openLoad : Fin M → ℝ

/-- One online bin-packing step at the current vertex for edge `e` of class `cls e`: pack `e` into
`openCol (cls e)` if it fits within unit capacity, otherwise open the least unused color
`leastNotIn st.used` for class `cls e`. -/
noncomputable def vertexPackStep {E : Type v} {M : ℕ} (w : E → ℝ) (cls : E → Fin M)
    (st : VertexPackState E M) (e : E) : VertexPackState E M := by
  classical
  let t := cls e
  let c := st.openCol t
  exact if st.openLoad t + w e ≤ 1 then
    { colorOf := Function.update st.colorOf e c
      used := insert c st.used
      openCol := st.openCol
      openLoad := Function.update st.openLoad t (st.openLoad t + w e) }
  else
    let c' := leastNotIn st.used
    { colorOf := Function.update st.colorOf e c'
      used := insert c' st.used
      openCol := Function.update st.openCol t c'
      openLoad := Function.update st.openLoad t (w e) }

/-- Run `vertexPackStep` sequentially over a list of edges `es`. -/
noncomputable def vertexPackRun {E : Type v} {M : ℕ} (w : E → ℝ) (cls : E → Fin M)
    (st : VertexPackState E M) (es : List E) : VertexPackState E M :=
  es.foldl (vertexPackStep w cls) st

/-- `vertexPackRun` on the empty list is the identity. -/
@[simp] theorem vertexPackRun_nil {E : Type v} {M : ℕ} (w : E → ℝ) (cls : E → Fin M)
    (st : VertexPackState E M) : vertexPackRun w cls st [] = st := by rfl

/-- Step law for `vertexPackRun` on `e :: es`. -/
theorem vertexPackRun_cons {E : Type v} {M : ℕ} (w : E → ℝ) (cls : E → Fin M)
    (st : VertexPackState E M) (e : E) (es : List E) :
    vertexPackRun w cls st (e :: es) = vertexPackRun w cls (vertexPackStep w cls st e) es := by
  rfl

/-- Explicit step equation for `vertexPackStep` when edge `e` fits into its open bin. -/
theorem vertexPackStep_of_le {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (cls : E → Fin M) (st : VertexPackState E M) (e : E)
    (hfit : st.openLoad (cls e) + w e ≤ 1) :
    vertexPackStep w cls st e =
      { colorOf := Function.update st.colorOf e (st.openCol (cls e))
        used := insert (st.openCol (cls e)) st.used
        openCol := st.openCol
        openLoad := Function.update st.openLoad (cls e) (st.openLoad (cls e) + w e) } := by
  simp only [vertexPackStep, hfit, ↓reduceIte]
  ext x <;> simp [Function.update]

/-- Explicit step equation for `vertexPackStep` when edge `e` overflows its open bin. -/
theorem vertexPackStep_of_gt {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (cls : E → Fin M) (st : VertexPackState E M) (e : E)
    (hover : ¬ st.openLoad (cls e) + w e ≤ 1) :
    vertexPackStep w cls st e =
      { colorOf := Function.update st.colorOf e (leastNotIn st.used)
        used := insert (leastNotIn st.used) st.used
        openCol := Function.update st.openCol (cls e) (leastNotIn st.used)
        openLoad := Function.update st.openLoad (cls e) (w e) } := by
  simp only [vertexPackStep, hover, ↓reduceIte]
  ext x <;> simp [Function.update]

/-- An entry in the FIFO BFS queue `Q` of Algorithms 3 & 4, recording the queued vertex `vertex`,
the already-colored edge bundle `parentEdges` from its parent (`[]` for the root), and the
inherited open colors `initOpen` for the `M` classes at the moment `parentEdges` finished. -/
@[ext]
structure BFSItem (V : Type u) (E : Type v) (M : ℕ) where
  /-- Queued tree vertex. -/
  vertex : V
  /-- Edge bundle between `vertex` and its parent (`[]` for the root). -/
  parentEdges : List E
  /-- Initial open color for each item class when `vertex` is dequeued. -/
  initOpen : Fin M → ℕ

/-- Global state of the FIFO BFS loop in Algorithms 3 & 4. -/
@[ext]
structure TreeBFSState (V : Type u) (E : Type v) (M : ℕ) where
  /-- Remaining FIFO queue of vertices to visit. -/
  queue : List (BFSItem V E M)
  /-- Global edge coloring built so far. -/
  colorOf : E → ℕ

/-- Process all children of `u` in order, coloring each bundle `bundleOf u v` via `vertexPackRun`
and collecting child queue entries `(v, bundleOf u v, st'.openCol)`. -/
noncomputable def processChildren {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (bundleOf : V → V → List E) (u : V)
    (st : VertexPackState E M) (children : List V) :
    VertexPackState E M × List (BFSItem V E M) :=
  children.foldl
    (fun acc v ↦
      let es := bundleOf u v
      let st' := vertexPackRun w cls acc.1 es
      (st', acc.2 ++ [⟨v, es, st'.openCol⟩]))
    (st, [])

/-- Fold expansion of `processChildren`. -/
theorem processChildren_eq_foldl {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (bundleOf : V → V → List E) (u : V)
    (st : VertexPackState E M) (children : List V) :
    processChildren w cls bundleOf u st children =
      children.foldl
        (fun acc v ↦
          let es := bundleOf u v
          let st' := vertexPackRun w cls acc.1 es
          (st', acc.2 ++ [⟨v, es, st'.openCol⟩]))
        (st, []) := by rfl

/-- Initial local packing state at a dequeued BFS item `item` under current coloring `col`. -/
noncomputable def initVertexPackState {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (col : E → ℕ) (item : BFSItem V E M) : VertexPackState E M := by
  classical
  exact
    { colorOf := col
      used := item.parentEdges.toFinset.image col ∪ Finset.univ.image item.initOpen
      openCol := item.initOpen
      openLoad := fun t ↦
        ∑ e ∈ item.parentEdges.toFinset.filter (fun e ↦ col e = item.initOpen t), w e }

/-- Initial coloring field of `initVertexPackState`. -/
@[simp] theorem initVertexPackState_colorOf {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (col : E → ℕ) (item : BFSItem V E M) :
    (initVertexPackState w col item).colorOf = col := by rfl

/-- Initial `used` set of `initVertexPackState`. -/
theorem initVertexPackState_used {V : Type u} {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (col : E → ℕ) (item : BFSItem V E M) :
    (initVertexPackState w col item).used =
      item.parentEdges.toFinset.image col ∪ Finset.univ.image item.initOpen := by
  classical
  simp only [initVertexPackState]
  congr 1; ext c; simp

/-- Initial `openCol` field of `initVertexPackState`. -/
@[simp] theorem initVertexPackState_openCol {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (col : E → ℕ) (item : BFSItem V E M) :
    (initVertexPackState w col item).openCol = item.initOpen := by rfl

/-- Initial `openLoad` field of `initVertexPackState`. -/
theorem initVertexPackState_openLoad {V : Type u} {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (col : E → ℕ) (item : BFSItem V E M) (t : Fin M) :
    (initVertexPackState w col item).openLoad t =
      ∑ e ∈ item.parentEdges.toFinset.filter (fun e ↦ col e = item.initOpen t), w e := by
  classical
  simp only [initVertexPackState]
  congr 1; ext e; simp

/-- One iteration of the FIFO BFS loop in Algorithms 3 & 4: dequeue the head item `item`, color
each child bundle of `item.vertex` sequentially using `vertexPackRun`, and enqueue all children
at the back of the FIFO queue. -/
noncomputable def treeBFSStep {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (childrenOf : V → List V) (bundleOf : V → V → List E)
    (bfs : TreeBFSState V E M) : TreeBFSState V E M :=
  match bfs.queue with
  | [] => bfs
  | item :: rest =>
    let st0 := initVertexPackState w bfs.colorOf item
    let res := processChildren w cls bundleOf item.vertex st0 (childrenOf item.vertex)
    { queue := rest ++ res.2
      colorOf := res.1.colorOf }

/-- `treeBFSStep` is a no-op on an empty queue. -/
theorem treeBFSStep_nil {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (childrenOf : V → List V) (bundleOf : V → V → List E)
    (col : E → ℕ) :
    treeBFSStep w cls childrenOf bundleOf ⟨[], col⟩ = ⟨[], col⟩ := by rfl

/-- `treeBFSStep` equation on a nonempty queue `item :: rest`. -/
theorem treeBFSStep_cons {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (childrenOf : V → List V) (bundleOf : V → V → List E)
    (item : BFSItem V E M) (rest : List (BFSItem V E M)) (col : E → ℕ) :
    treeBFSStep w cls childrenOf bundleOf ⟨item :: rest, col⟩ =
      let st0 := initVertexPackState w col item
      let res := processChildren w cls bundleOf item.vertex st0 (childrenOf item.vertex)
      { queue := rest ++ res.2, colorOf := res.1.colorOf } := by rfl

/-- Initial FIFO BFS state with only the root vertex `r` enqueued and initial open colors
`0, …, M - 1` (1-indexed: `1, …, M`). -/
def treeBFSInit {V : Type u} {E : Type v} (M : ℕ) (r : V) : TreeBFSState V E M :=
  { queue := [⟨r, [], fun t ↦ t.1⟩]
    colorOf := fun _ ↦ 0 }

/-- Initial queue of `treeBFSInit`. -/
@[simp] theorem treeBFSInit_queue {V : Type u} {E : Type v} (M : ℕ) (r : V) :
    (treeBFSInit (E := E) M r).queue = [⟨r, [], fun t ↦ t.1⟩] := by rfl

/-- Initial coloring of `treeBFSInit`. -/
@[simp] theorem treeBFSInit_colorOf {V : Type u} {E : Type v} (M : ℕ) (r : V) :
    (treeBFSInit (E := E) M r).colorOf = fun _ ↦ 0 := by rfl

/-- Execute `steps` iterations of the FIFO BFS coloring algorithm from root `r`. -/
noncomputable def treeBFSRun {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (childrenOf : V → List V) (bundleOf : V → V → List E)
    (r : V) (steps : ℕ) : TreeBFSState V E M :=
  (treeBFSStep w cls childrenOf bundleOf)^[steps] (treeBFSInit M r)

/-- Zero steps of `treeBFSRun` yields `treeBFSInit`. -/
@[simp] theorem treeBFSRun_zero {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (childrenOf : V → List V) (bundleOf : V → V → List E)
    (r : V) :
    treeBFSRun w cls childrenOf bundleOf r 0 = treeBFSInit M r := by rfl

/-- Step recurrence for `treeBFSRun`. -/
theorem treeBFSRun_succ {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (childrenOf : V → List V) (bundleOf : V → V → List E)
    (r : V) (k : ℕ) :
    treeBFSRun w cls childrenOf bundleOf r (k + 1) =
      treeBFSStep w cls childrenOf bundleOf (treeBFSRun w cls childrenOf bundleOf r k) :=
  Function.iterate_succ_apply' _ k _

/-- **Algorithm 3** (`main.tex:353-368`): FIFO BFS multi-graph tree coloring using NEXT-FIT
(`M = 1`, single item class). -/
noncomputable abbrev alg3Run {V : Type u} {E : Type v}
    (w : E → ℝ) (childrenOf : V → List V) (bundleOf : V → V → List E)
    (r : V) (steps : ℕ) : TreeBFSState V E 1 :=
  treeBFSRun w (fun _ ↦ 0) childrenOf bundleOf r steps

/-- **Algorithm 4** (`main.tex:371-385`): FIFO BFS multi-graph tree coloring using HARMONIC₁₂
(`M = 12`, classes `harmonicClass (w e)`). -/
noncomputable abbrev alg4Run {V : Type u} {E : Type v}
    (w : E → ℝ) (childrenOf : V → List V) (bundleOf : V → V → List E)
    (r : V) (steps : ℕ) : TreeBFSState V E 12 :=
  treeBFSRun w (fun e ↦ harmonicClass (w e)) childrenOf bundleOf r steps

/-! ### Elementary rooted-tree geometry -/

private theorem walk_coloring_parity {V : Type u} {T : SimpleGraph V}
    (c : T.Coloring (Fin 2)) :
    ∀ {u v : V} (p : T.Walk u v), (c u = c v) ↔ p.length % 2 = 0
  | _, _, .nil => by simp
  | u, v, .cons hadj q => by
    have hne : c u ≠ c _ := c.valid hadj
    have ih := walk_coloring_parity c q
    have hfin : ∀ a b d : Fin 2, a ≠ b → (a = d ↔ b ≠ d) := by decide
    rw [SimpleGraph.Walk.length_cons, hfin _ _ _ hne]
    constructor
    · intro h
      have h1 : q.length % 2 ≠ 0 := mt ih.2 h
      omega
    · intro h heq
      have h1 : q.length % 2 = 0 := ih.1 heq
      omega

private theorem tree_adj_dist_ne {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) (hadj : T.Adj u v) :
    T.dist r u ≠ T.dist r v := by
  have c : T.Coloring (Fin 2) := hT.coloringTwo
  rcases hT.connected.exists_walk_length_eq_dist r u with ⟨pu, hpu⟩
  rcases hT.connected.exists_walk_length_eq_dist r v with ⟨pv, hpv⟩
  have h1 := walk_coloring_parity c pu
  have h2 := walk_coloring_parity c pv
  have hne : c u ≠ c v := c.valid hadj
  have hfin : ∀ a b d : Fin 2, b ≠ d → ¬ ((a = b) ↔ (a = d)) := by decide
  intro heq
  apply hfin (c r) (c u) (c v) hne
  rw [h1, h2, hpu, hpv, heq]

/-- In any tree rooted at `r`, adjacent vertices have distances differing by exactly `1`. -/
theorem tree_adj_dist_cases {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) (hadj : T.Adj u v) :
    T.dist r v = T.dist r u + 1 ∨ T.dist r u = T.dist r v + 1 := by
  have hdiff := hadj.diff_dist_adj (u := r)
  have hne := tree_adj_dist_ne hT r u v hadj
  rcases hdiff with h | h | h
  · exact absurd h.symm hne
  · exact Or.inl h
  · right
    have hdiff2 := hadj.symm.diff_dist_adj (u := r)
    rcases hdiff2 with h2 | h2 | h2
    · exact absurd h2 hne
    · exact h2
    · omega

/-- The root vertex `r` has no parent in the rooted tree. -/
theorem tree_no_parent_of_root {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (r w : V) : ¬ IsTreeChild G r w r := by
  intro ⟨_, hdist⟩
  rw [SimpleGraph.dist_self] at hdist
  omega

/-- Every non-root vertex in a rooted multi-graph tree has a unique parent. -/
theorem tree_existsUnique_parent {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (hT : G.toSimpleGraph.IsTree) {r u : V} (hur : u ≠ r) :
    ∃! w : V, IsTreeChild G r w u := by
  classical
  have hpos : 0 < G.toSimpleGraph.dist r u := hT.connected.pos_dist_of_ne hur.symm
  rcases hT.connected.exists_path_of_dist u r with ⟨p, _, hp_len⟩
  rw [SimpleGraph.dist_comm] at hp_len
  cases p with
  | nil =>
    exact absurd rfl hur
  | @cons _ w _ hadj q =>
    have hdist_w : G.toSimpleGraph.dist r w = G.toSimpleGraph.dist r u - 1 := by
      have hle : G.toSimpleGraph.dist r w ≤ q.length := by
        rw [SimpleGraph.dist_comm]
        exact G.toSimpleGraph.dist_le q
      have hcases := tree_adj_dist_cases hT r w u hadj.symm
      simp only [SimpleGraph.Walk.length_cons] at hp_len
      omega
    have hw_child : IsTreeChild G r w u := by
      refine ⟨(G.toSimpleGraph_adj).1 hadj.symm, ?_⟩
      omega
    refine ⟨w, hw_child, ?_⟩
    intro w' ⟨hadj', hdist'⟩
    have hadj'_T : G.toSimpleGraph.Adj u w' := (G.toSimpleGraph_adj).2 hadj'.symm
    rcases hT.connected.exists_path_of_dist w r with ⟨pw, hpw_path, hpw_len⟩
    rcases hT.connected.exists_path_of_dist w' r with ⟨pw', hpw'_path, hpw'_len⟩
    rw [SimpleGraph.dist_comm] at hpw_len hpw'_len
    have hu_not_pw : u ∉ pw.support := by
      intro hmem
      have hle : G.toSimpleGraph.dist r u ≤ pw.length := by
        rw [SimpleGraph.dist_comm]
        exact (G.toSimpleGraph.dist_le (pw.dropUntil u hmem)).trans
          (SimpleGraph.Walk.length_dropUntil_le_length pw hmem)
      omega
    have hu_not_pw' : u ∉ pw'.support := by
      intro hmem
      have hle : G.toSimpleGraph.dist r u ≤ pw'.length := by
        rw [SimpleGraph.dist_comm]
        exact (G.toSimpleGraph.dist_le (pw'.dropUntil u hmem)).trans
          (SimpleGraph.Walk.length_dropUntil_le_length pw' hmem)
      omega
    have hp1 : (SimpleGraph.Walk.cons hadj pw).IsPath :=
      SimpleGraph.Walk.IsPath.cons hpw_path hu_not_pw
    have hp2 : (SimpleGraph.Walk.cons hadj'_T pw').IsPath :=
      SimpleGraph.Walk.IsPath.cons hpw'_path hu_not_pw'
    have huniq := (SimpleGraph.isTree_iff_existsUnique_path.1 hT).2 u r
    have heq : SimpleGraph.Walk.cons hadj'_T pw' = SimpleGraph.Walk.cons hadj pw :=
      huniq.unique hp2 hp1
    exact (SimpleGraph.Walk.cons.inj heq).1

/-- Parent uniqueness in a rooted multi-graph tree. -/
theorem isTreeChild_unique_parent {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (hT : G.toSimpleGraph.IsTree) {r w₁ w₂ u : V}
    (h1 : IsTreeChild G r w₁ u) (h2 : IsTreeChild G r w₂ u) : w₁ = w₂ := by
  have hur : u ≠ r := by
    intro h
    subst h
    exact tree_no_parent_of_root u w₁ h1
  exact (tree_existsUnique_parent hT hur).unique h1 h2

/-! ### Local vertex-packing invariants and exact NEXT-FIT correspondence -/

/-- Five-part invariant maintained across `vertexPackRun` at a single vertex `u` with
already-colored edge set `colored : Finset E`. -/
structure VertexPackInv {E : Type v} {M : ℕ}
    (w : E → ℝ) (colored : Finset E) (st : VertexPackState E M) : Prop where
  /-- Distinct item classes currently hold distinct open colors. -/
  openCol_inj : Function.Injective st.openCol
  /-- Every open color belongs to `st.used`. -/
  openCol_mem_used : ∀ t : Fin M, st.openCol t ∈ st.used
  /-- Every already-colored edge's color belongs to `st.used`. -/
  colorOf_mem_used : ∀ e ∈ colored, st.colorOf e ∈ st.used
  /-- `st.openLoad t` tracks the exact weight sum of `colored` edges in `st.openCol t`. -/
  openLoad_eq : ∀ t : Fin M,
    st.openLoad t = ∑ e ∈ colored.filter (fun e ↦ st.colorOf e = st.openCol t), w e
  /-- Every color class in `colored` has total weight at most `1`. -/
  proper : ∀ c : ℕ, ∑ e ∈ colored.filter (fun e ↦ st.colorOf e = c), w e ≤ 1

private theorem vertexPackInv_step {E : Type v} {M : ℕ} [DecidableEq E]
    {w : E → ℝ} {cls : E → Fin M} {colored : Finset E} {st : VertexPackState E M}
    {e : E} (hinv : VertexPackInv w colored st) (he : e ∉ colored) (hw : IsUnitWeight (w e)) :
    VertexPackInv w (insert e colored) (vertexPackStep w cls st e) := by
  classical
  let t := cls e
  let c := st.openCol t
  by_cases hfit : st.openLoad t + w e ≤ 1
  · have hst : vertexPackStep w cls st e =
        { colorOf := Function.update st.colorOf e c
          used := insert c st.used
          openCol := st.openCol
          openLoad := Function.update st.openLoad t (st.openLoad t + w e) } := by
      simp only [vertexPackStep, t, c, hfit, ↓reduceIte]
      ext x <;> simp [Function.update]
    rw [hst]
    refine ⟨hinv.openCol_inj, fun s ↦ Finset.mem_insert_of_mem (hinv.openCol_mem_used s),
      fun e' he' ↦ ?_, fun s ↦ ?_, fun col ↦ ?_⟩
    · rcases Finset.mem_insert.1 he' with rfl | he'
      · simp
      · have hne : e' ≠ e := fun h ↦ he (h ▸ he')
        simp only [Function.update_of_ne hne]
        exact Finset.mem_insert_of_mem (hinv.colorOf_mem_used e' he')
    · by_cases hst_eq : s = t
      · rw [hst_eq]
        simp only [Function.update_self]
        have hfilt : (insert e colored).filter (fun x ↦ Function.update st.colorOf e c x = c) =
            insert e (colored.filter (fun x ↦ st.colorOf x = c)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hx : x = e
          · subst hx; simp
          · simp [hx]
        rw [hfilt, Finset.sum_insert (fun h ↦ he (Finset.mem_filter.1 h).1),
          ← hinv.openLoad_eq t, add_comm]
      · simp only [Function.update_of_ne hst_eq]
        have hcne : st.openCol s ≠ c := fun h ↦ hst_eq (hinv.openCol_inj h)
        have hfilt : (insert e colored).filter
            (fun x ↦ Function.update st.colorOf e c x = st.openCol s) =
            colored.filter (fun x ↦ st.colorOf x = st.openCol s) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hx : x = e
          · subst hx; simp [hcne.symm, he]
          · simp [hx]
        rw [hfilt, hinv.openLoad_eq s]
    · by_cases hcol : col = c
      · rw [hcol]
        have hfilt : (insert e colored).filter (fun x ↦ Function.update st.colorOf e c x = c) =
            insert e (colored.filter (fun x ↦ st.colorOf x = c)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hx : x = e
          · subst hx; simp
          · simp [hx]
        rw [hfilt, Finset.sum_insert (fun h ↦ he (Finset.mem_filter.1 h).1),
          ← hinv.openLoad_eq t, add_comm]
        exact hfit
      · have hfilt : (insert e colored).filter (fun x ↦ Function.update st.colorOf e c x = col) =
            colored.filter (fun x ↦ st.colorOf x = col) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hx : x = e
          · subst hx; simp [Ne.symm hcol, he]
          · simp [hx]
        rw [hfilt]
        exact hinv.proper col
  · let c' := leastNotIn st.used
    have hc'_not : c' ∉ st.used := leastNotIn_notMem st.used
    have hst : vertexPackStep w cls st e =
        { colorOf := Function.update st.colorOf e c'
          used := insert c' st.used
          openCol := Function.update st.openCol t c'
          openLoad := Function.update st.openLoad t (w e) } := by
      simp only [vertexPackStep, t, c', hfit, ↓reduceIte]
      ext x <;> simp [Function.update]
    rw [hst]
    refine ⟨?_, fun s ↦ ?_, fun e' he' ↦ ?_, fun s ↦ ?_, fun col ↦ ?_⟩
    · intro s₁ s₂ hs
      by_cases h1 : s₁ = t <;> by_cases h2 : s₂ = t
      · exact h1.trans h2.symm
      · simp only [h1, Function.update_self, Function.update_of_ne h2] at hs
        exact absurd (hs ▸ hinv.openCol_mem_used s₂) hc'_not
      · simp only [Function.update_of_ne h1, h2, Function.update_self] at hs
        exact absurd (hs.symm ▸ hinv.openCol_mem_used s₁) hc'_not
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hs
        exact hinv.openCol_inj hs
    · by_cases hst_eq : s = t
      · rw [hst_eq]; simp
      · simp only [Function.update_of_ne hst_eq]
        exact Finset.mem_insert_of_mem (hinv.openCol_mem_used s)
    · rcases Finset.mem_insert.1 he' with rfl | he'
      · simp
      · have hne : e' ≠ e := fun h ↦ he (h ▸ he')
        simp only [Function.update_of_ne hne]
        exact Finset.mem_insert_of_mem (hinv.colorOf_mem_used e' he')
    · by_cases hst_eq : s = t
      · rw [hst_eq]
        simp only [Function.update_self]
        have hfilt : (insert e colored).filter (fun x ↦ Function.update st.colorOf e c' x = c') =
            {e} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          by_cases hx : x = e
          · subst hx; simp
          · simp only [hx, false_or, Function.update_of_ne hx, iff_false, not_and]
            intro hxc hcol
            exact hc'_not (hcol ▸ hinv.colorOf_mem_used x hxc)
        rw [hfilt, Finset.sum_singleton]
      · simp only [Function.update_of_ne hst_eq]
        have hcne : st.openCol s ≠ c' := fun h ↦ hc'_not (h ▸ hinv.openCol_mem_used s)
        have hfilt : (insert e colored).filter
            (fun x ↦ Function.update st.colorOf e c' x = st.openCol s) =
            colored.filter (fun x ↦ st.colorOf x = st.openCol s) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hx : x = e
          · subst hx; simp [hcne.symm, he]
          · simp [hx]
        rw [hfilt, hinv.openLoad_eq s]
    · by_cases hcol : col = c'
      · rw [hcol]
        have hfilt : (insert e colored).filter
            (fun x ↦ Function.update st.colorOf e c' x = c') = {e} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          by_cases hx : x = e
          · subst hx; simp
          · simp only [hx, false_or, Function.update_of_ne hx, iff_false, not_and]
            intro hxc hc
            exact hc'_not (hc ▸ hinv.colorOf_mem_used x hxc)
        rw [hfilt, Finset.sum_singleton]
        exact hw.le_one
      · have hfilt : (insert e colored).filter
            (fun x ↦ Function.update st.colorOf e c' x = col) =
            colored.filter (fun x ↦ st.colorOf x = col) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hx : x = e
          · subst hx; simp [Ne.symm hcol, he]
          · simp [hx]
        rw [hfilt]
        exact hinv.proper col

private theorem vertexPackStep_used_subset {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (st : VertexPackState E M) (e : E) :
    st.used ⊆ (vertexPackStep w cls st e).used := by
  classical
  simp only [vertexPackStep]
  split_ifs <;> exact Finset.subset_insert _ _

/-- `vertexPackRun` monotonically enlarges `st.used`. -/
theorem vertexPackRun_used_subset {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (st : VertexPackState E M) (es : List E) :
    st.used ⊆ (vertexPackRun w cls st es).used := by
  induction es generalizing st with
  | nil => exact Finset.Subset.refl _
  | cons e es ih =>
    exact (vertexPackStep_used_subset w cls st e).trans (ih _)

private theorem vertexPackStep_colorOf_of_ne {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (st : VertexPackState E M) {e e' : E} (hne : e' ≠ e) :
    (vertexPackStep w cls st e).colorOf e' = st.colorOf e' := by
  classical
  simp only [vertexPackStep]
  split_ifs <;> simp [Function.update_of_ne hne]

/-- `vertexPackRun` leaves colors of edges outside `es` unchanged. -/
theorem vertexPackRun_colorOf_of_notMem {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (st : VertexPackState E M) {es : List E} {e' : E}
    (he' : e' ∉ es) :
    (vertexPackRun w cls st es).colorOf e' = st.colorOf e' := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    have hne : e' ≠ e := fun h ↦ he' (h ▸ List.mem_cons_self)
    have hnot : e' ∉ es := fun h ↦ he' (List.mem_cons_of_mem _ h)
    rw [vertexPackRun, List.foldl_cons, ← vertexPackRun, ih _ hnot,
      vertexPackStep_colorOf_of_ne w cls st hne]

/-- `vertexPackRun` preserves `VertexPackInv` across any nodup list of fresh unit-weight edges. -/
theorem vertexPackRun_inv {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (cls : E → Fin M) :
    ∀ (es : List E) (colored : Finset E) (st : VertexPackState E M),
      VertexPackInv w colored st → es.Nodup → (∀ e ∈ es, e ∉ colored) →
      (∀ e ∈ es, IsUnitWeight (w e)) →
      VertexPackInv w (colored ∪ es.toFinset) (vertexPackRun w cls st es)
  | [], colored, st, hinv, _, _, _ => by simpa [vertexPackRun] using hinv
  | e :: es, colored, st, hinv, hnodup, hdisj, hw => by
    rw [List.nodup_cons] at hnodup
    have hstep := vertexPackInv_step (cls := cls) hinv (hdisj e List.mem_cons_self)
      (hw e List.mem_cons_self)
    have hdisj' : ∀ x ∈ es, x ∉ insert e colored := fun x hx hmem ↦ by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      · exact hnodup.1 hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hmem
    have hrun := vertexPackRun_inv w cls es (insert e colored) (vertexPackStep w cls st e)
      hstep hnodup.2 hdisj' (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))
    have hunion : insert e colored ∪ es.toFinset = colored ∪ (e :: es).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [← hunion]
    exact hrun

/-- Composition law for `vertexPackRun` over appended edge lists. -/
theorem vertexPackRun_append {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (st : VertexPackState E M) (es₁ es₂ : List E) :
    vertexPackRun w cls st (es₁ ++ es₂) =
      vertexPackRun w cls (vertexPackRun w cls st es₁) es₂ := by
  simp [vertexPackRun, List.foldl_append]

/-- Every color newly assigned or left open during `vertexPackRun` is strictly less than `B`
provided the initial open colors are `< B` and `st_final.used.card ≤ B`. -/
theorem vertexPackRun_colors_lt {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) {B : ℕ} :
    ∀ (es : List E) (st : VertexPackState E M),
      (∀ t : Fin M, st.openCol t < B) →
      (vertexPackRun w cls st es).used.card ≤ B →
      (∀ t : Fin M, (vertexPackRun w cls st es).openCol t < B) ∧
        (∀ e ∈ es, (vertexPackRun w cls st es).colorOf e < B)
  | [], st, hopen, _ => ⟨hopen, by simp⟩
  | e :: es, st, hopen, hcard => by
    classical
    have hsub : (vertexPackStep w cls st e).used ⊆
        (vertexPackRun w cls (vertexPackStep w cls st e) es).used :=
      vertexPackRun_used_subset w cls _ es
    have hstep_card : (vertexPackStep w cls st e).used.card ≤ B :=
      (Finset.card_le_card hsub).trans (by simpa [vertexPackRun] using hcard)
    have hstep_open : ∀ t : Fin M, (vertexPackStep w cls st e).openCol t < B := by
      intro t
      simp only [vertexPackStep]
      split_ifs with hfit
      · exact hopen t
      · by_cases ht : t = cls e
        · subst ht
          simp only [Function.update_self]
          have hnot : leastNotIn st.used ∉ st.used := leastNotIn_notMem st.used
          have hstep_used : (vertexPackStep w cls st e).used =
              insert (leastNotIn st.used) st.used := by
            simp [vertexPackStep, hfit]
          rw [hstep_used, Finset.card_insert_of_notMem hnot] at hstep_card
          have hle := leastNotIn_le_card st.used
          omega
        · simp only [Function.update_of_ne ht]
          exact hopen t
    have hstep_e : (vertexPackStep w cls st e).colorOf e < B := by
      simp only [vertexPackStep]
      split_ifs with hfit
      · simp only [Function.update_self]
        exact hopen (cls e)
      · simp only [Function.update_self]
        have hnot : leastNotIn st.used ∉ st.used := leastNotIn_notMem st.used
        have hstep_used : (vertexPackStep w cls st e).used =
            insert (leastNotIn st.used) st.used := by
          simp [vertexPackStep, hfit]
        rw [hstep_used, Finset.card_insert_of_notMem hnot] at hstep_card
        have hle := leastNotIn_le_card st.used
        omega
    have ih := vertexPackRun_colors_lt w cls es (vertexPackStep w cls st e) hstep_open
      (by simpa [vertexPackRun] using hcard)
    refine ⟨ih.1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · by_cases hmem : x ∈ es
      · exact ih.2 x hmem
      · rw [vertexPackRun, List.foldl_cons, ← vertexPackRun,
          vertexPackRun_colorOf_of_notMem w cls _ hmem]
        exact hstep_e
    · exact ih.2 x hx

/-- Fresh colors opened for a single class `t` during `vertexPackRun w cls st es`. -/
noncomputable def freshColorsFor {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (t : Fin M) :
    VertexPackState E M → List E → Finset ℕ
  | _, [] => ∅
  | st, e :: es => by
    classical
    let rest := freshColorsFor w cls t (vertexPackStep w cls st e) es
    exact if cls e = t ∧ ¬ st.openLoad t + w e ≤ 1 then
      insert (leastNotIn st.used) rest
    else rest

/-- Every color in `(vertexPackRun w cls st es).used` is either initially in `st.used` or was
opened as a fresh color in some class `t : Fin M`. -/
theorem used_subset_initial_union_fresh {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) :
    ∀ (es : List E) (st : VertexPackState E M),
      (∀ t : Fin M, st.openCol t ∈ st.used) →
      (vertexPackRun w cls st es).used ⊆
        st.used ∪ Finset.univ.biUnion (fun t ↦ freshColorsFor w cls t st es)
  | [], st, _ => by simp [vertexPackRun, freshColorsFor]
  | e :: es, st, hopen => by
    classical
    have hopen' : ∀ t : Fin M, (vertexPackStep w cls st e).openCol t ∈
        (vertexPackStep w cls st e).used := by
      intro t
      simp only [vertexPackStep]
      split_ifs with hfit
      · exact Finset.mem_insert_of_mem (hopen t)
      · by_cases ht : t = cls e
        · subst ht; simp
        · simp only [Function.update_of_ne ht]
          exact Finset.mem_insert_of_mem (hopen t)
    have ih := used_subset_initial_union_fresh w cls es (vertexPackStep w cls st e) hopen'
    intro c hc
    have hc' := ih hc
    rcases Finset.mem_union.1 hc' with hstep | hbi
    · simp only [vertexPackStep] at hstep
      split_ifs at hstep with hfit
      · rcases Finset.mem_insert.1 hstep with rfl | hmem
        · exact Finset.mem_union_left _ (hopen (cls e))
        · exact Finset.mem_union_left _ hmem
      · rcases Finset.mem_insert.1 hstep with rfl | hmem
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨cls e, Finset.mem_univ _, ?_⟩)
          simp [freshColorsFor, hfit]
        · exact Finset.mem_union_left _ hmem
    · rcases Finset.mem_biUnion.1 hbi with ⟨t, _, hct⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, ?_⟩)
      simp only [freshColorsFor]
      split_ifs
      · exact Finset.mem_insert_of_mem hct
      · exact hct

/-- Exact lockstep simulation between `vertexPackRun` restricted to class `t` and
`nextFitClosedCount` starting from any nonempty prefix `l₀` whose open bin load equals
`st.openLoad t`. -/
theorem freshColorsFor_card_le_nextFit {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (t : Fin M) :
    ∀ (es : List E) (st : VertexPackState E M) (l₀ : List ℝ) (s : ℝ),
      nextFitHeadSum l₀ = some s → st.openLoad t = s →
      (freshColorsFor w cls t st es).card + nextFitClosedCount l₀ ≤
        nextFitClosedCount (l₀ ++ (es.filter fun e ↦ cls e = t).map w)
  | [], _, _, _, _, _ => by simp [freshColorsFor]
  | e :: es, st, l₀, s, hhead, hload => by
    classical
    by_cases hcls : cls e = t
    · have hfilt_eq : ((e :: es).filter fun x ↦ cls x = t).map w =
          w e :: ((es.filter fun x ↦ cls x = t).map w) := by
        simp [hcls]
      rw [hfilt_eq, show l₀ ++ w e :: ((es.filter fun x ↦ cls x = t).map w) =
          (l₀ ++ [w e]) ++ ((es.filter fun x ↦ cls x = t).map w) by simp]
      by_cases hfit : st.openLoad t + w e ≤ 1
      · have hfit' : s + w e ≤ 1 := by linarith
        have hhead' : nextFitHeadSum (l₀ ++ [w e]) = some (s + w e) := by
          rw [nextFitHeadSum_append_singleton, hhead]; simp [hfit']
        have hcl' : nextFitClosedCount (l₀ ++ [w e]) = nextFitClosedCount l₀ := by
          rw [nextFitClosedCount_append_singleton, hhead]; simp [hfit']
        have hstep_load : (vertexPackStep w cls st e).openLoad t = s + w e := by
          simp [vertexPackStep, hcls, hload, hfit']
        have ih := freshColorsFor_card_le_nextFit w cls t es (vertexPackStep w cls st e)
          (l₀ ++ [w e]) (s + w e) hhead' hstep_load
        simp only [freshColorsFor, hcls, hfit, not_true_eq_false, and_false, ↓reduceIte]
        omega
      · have hfit' : ¬ s + w e ≤ 1 := by linarith
        have hhead' : nextFitHeadSum (l₀ ++ [w e]) = some (w e) := by
          rw [nextFitHeadSum_append_singleton, hhead]; simp [hfit']
        have hcl' : nextFitClosedCount (l₀ ++ [w e]) = nextFitClosedCount l₀ + 1 := by
          rw [nextFitClosedCount_append_singleton, hhead]; simp [hfit']
        have hstep_load : (vertexPackStep w cls st e).openLoad t = w e := by
          simp [vertexPackStep, hcls, hfit]
        have ih := freshColorsFor_card_le_nextFit w cls t es (vertexPackStep w cls st e)
          (l₀ ++ [w e]) (w e) hhead' hstep_load
        simp only [freshColorsFor, hcls, hfit, not_false_eq_true, and_self, ↓reduceIte]
        have hle := Finset.card_insert_le (leastNotIn st.used)
          (freshColorsFor w cls t (vertexPackStep w cls st e) es)
        omega
    · have hstep_load : (vertexPackStep w cls st e).openLoad t = s := by
        simp only [vertexPackStep]
        split_ifs <;> simp [Function.update_of_ne (Ne.symm hcls), hload]
      have hdec : (decide (cls e = t)) = false := decide_eq_false hcls
      simpa [List.filter_cons, hdec, freshColorsFor, hcls] using
        freshColorsFor_card_le_nextFit w cls t es (vertexPackStep w cls st e) l₀ s hhead hstep_load

/-- When `st.openLoad t = 0`, the first item of class `t` (if any) fits into `st.openCol t`
without opening a fresh color, and the remaining items follow `nextFitClosedCount`. -/
theorem freshColorsFor_card_le_of_zero_load {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (t : Fin M) :
    ∀ (es : List E) (st : VertexPackState E M),
      st.openLoad t = 0 → (∀ e ∈ es, IsUnitWeight (w e)) →
      (freshColorsFor w cls t st es).card ≤
        nextFitClosedCount ((es.filter fun e ↦ cls e = t).map w)
  | [], _, _, _ => by simp [freshColorsFor]
  | e :: es, st, hload, hw => by
    classical
    by_cases hcls : cls e = t
    · have hfit : st.openLoad t + w e ≤ 1 := by
        rw [hload, zero_add]
        exact (hw e List.mem_cons_self).le_one
      have hstep_load : (vertexPackStep w cls st e).openLoad t = w e := by
        simp [vertexPackStep, hcls, hload, (hw e List.mem_cons_self).le_one]
      have hsim := freshColorsFor_card_le_nextFit w cls t es (vertexPackStep w cls st e)
        [w e] (w e) (nextFitHeadSum_singleton (w e)) hstep_load
      have hfilt_eq : ((e :: es).filter fun x ↦ cls x = t).map w =
          [w e] ++ ((es.filter fun x ↦ cls x = t).map w) := by
        simp [hcls]
      simp only [freshColorsFor, hcls, hfit, not_true_eq_false, and_false, ↓reduceIte, hfilt_eq]
      simp only [nextFitClosedCount_singleton, add_zero] at hsim
      exact hsim
    · have hstep_load : (vertexPackStep w cls st e).openLoad t = 0 := by
        simp only [vertexPackStep]
        split_ifs <;> simp [Function.update_of_ne (Ne.symm hcls), hload]
      have hdec : (decide (cls e = t)) = false := decide_eq_false hcls
      simpa [List.filter_cons, hdec, freshColorsFor, hcls] using
        freshColorsFor_card_le_of_zero_load w cls t es (vertexPackStep w cls st e) hstep_load
          (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))

/-- Any nonempty nonnegative list `l` with `l.sum ≤ 1` packs into a single open NEXT-FIT bin
with `nextFitHeadSum l = some l.sum` and `nextFitClosedCount l = 0`. -/
theorem nextFit_of_sum_le_one {l : List ℝ} (hne : l ≠ [])
    (hsum : l.sum ≤ 1) (hnn : ∀ x ∈ l, 0 ≤ x) :
    nextFitHeadSum l = some l.sum ∧ nextFitClosedCount l = 0 := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton l x ih =>
    by_cases hlnil : l = []
    · subst hlnil
      simp
    · have hl_nn : ∀ y ∈ l, 0 ≤ y := fun y hy ↦ hnn y (List.mem_append_left _ hy)
      have hx_nn : 0 ≤ x := hnn x (List.mem_append_right _ List.mem_cons_self)
      have hl_sum : l.sum ≤ 1 := by
        simp only [List.sum_append, List.sum_singleton] at hsum
        linarith
      rcases ih hlnil hl_sum hl_nn with ⟨hhead, hcl⟩
      have hfit : l.sum + x ≤ 1 := by simpa using hsum
      refine ⟨?_, ?_⟩
      · rw [nextFitHeadSum_append_singleton, hhead]
        simp [hfit]
      · rw [nextFitClosedCount_append_singleton, hhead]
        simp [hfit, hcl]

/-! ### Parent-to-child split invariant (`ParentSplit`) across a single bundle -/

/-- Exact bin-packing summary of a parent edge bundle `parentEdges` and inherited open colors
`initOpen` passed from a parent vertex `w` to its child `u` in the FIFO queue. -/
def ParentSplit {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (cls : E → Fin M) (col : E → ℕ)
    (parentEdges : List E) (initOpen : Fin M → ℕ) : Prop :=
  ∀ t : Fin M, ∃ (P Q : List E) (cPre : ℕ),
    parentEdges.filter (fun e ↦ cls e = t) = P ++ Q ∧
    (∀ e ∈ P, col e = cPre) ∧
    ((Q = [] ∧ initOpen t = cPre ∧
        ∑ e ∈ parentEdges.toFinset.filter (fun e ↦ col e = initOpen t), w e = (P.map w).sum) ∨
     (Q ≠ [] ∧ ∃ s : ℝ, nextFitHeadSum (Q.map w) = some s ∧
        ∑ e ∈ parentEdges.toFinset.filter (fun e ↦ col e = initOpen t), w e = s ∧
        (insert (initOpen t) (Q.toFinset.image col)).card ≤ nextFitClosedCount (Q.map w) + 1))

/-- Unpacking characterization of `ParentSplit`. -/
theorem parentSplit_iff {E : Type v} {M : ℕ} [DecidableEq E]
    {w : E → ℝ} {cls : E → Fin M} {col : E → ℕ}
    {parentEdges : List E} {initOpen : Fin M → ℕ} :
    ParentSplit w cls col parentEdges initOpen ↔
      ∀ t : Fin M, ∃ (P Q : List E) (cPre : ℕ),
        parentEdges.filter (fun e ↦ cls e = t) = P ++ Q ∧
        (∀ e ∈ P, col e = cPre) ∧
        ((Q = [] ∧ initOpen t = cPre ∧
            ∑ e ∈ parentEdges.toFinset.filter (fun e ↦ col e = initOpen t), w e = (P.map w).sum) ∨
         (Q ≠ [] ∧ ∃ s : ℝ, nextFitHeadSum (Q.map w) = some s ∧
            ∑ e ∈ parentEdges.toFinset.filter (fun e ↦ col e = initOpen t), w e = s ∧
            (insert (initOpen t) (Q.toFinset.image col)).card ≤
              nextFitClosedCount (Q.map w) + 1)) := Iff.rfl

/-- Running `vertexPackRun` on one fresh child bundle `es` establishes `ParentSplit` for the
resulting child queue item. -/
theorem parentSplit_of_vertexPackRun {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (cls : E → Fin M) {colored : Finset E} {st₀ : VertexPackState E M}
    {es : List E} (hinv₀ : VertexPackInv w colored st₀)
    (hnodup : es.Nodup) (hdisj : ∀ e ∈ es, e ∉ colored)
    (hw : ∀ e ∈ es, IsUnitWeight (w e)) :
    ParentSplit w cls (vertexPackRun w cls st₀ es).colorOf es
      (vertexPackRun w cls st₀ es).openCol := by
  classical
  have hgen : ∀ (l : List E), l.Nodup → (∀ e ∈ l, e ∉ colored) →
      (∀ e ∈ l, IsUnitWeight (w e)) →
      ∀ t : Fin M, ∃ (P Q : List E) (cPre : ℕ),
        let st := vertexPackRun w cls st₀ l
        l.filter (fun e ↦ cls e = t) = P ++ Q ∧
        (∀ e ∈ P, st.colorOf e = cPre) ∧
        ((Q = [] ∧ st.openCol t = cPre ∧
            ∑ e ∈ l.toFinset.filter (fun e ↦ st.colorOf e = st.openCol t), w e = (P.map w).sum) ∨
         (Q ≠ [] ∧ ∃ s : ℝ, nextFitHeadSum (Q.map w) = some s ∧
            st.openLoad t = s ∧
            ∑ e ∈ l.toFinset.filter (fun e ↦ st.colorOf e = st.openCol t), w e = s ∧
            (insert (st.openCol t) (Q.toFinset.image st.colorOf)).card ≤
              nextFitClosedCount (Q.map w) + 1)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _ _ t
      exact ⟨[], [], st₀.openCol t, by simp, by simp,
        Or.inl ⟨rfl, by simp [vertexPackRun], by simp⟩⟩
    | append_singleton l e ih =>
      intro hnodup_le hdisj_le hw_le
      have hnodup_l : l.Nodup := (List.nodup_append.1 hnodup_le).1
      have he_not_l : e ∉ l := fun h ↦
        (List.nodup_append.1 hnodup_le).2.2 e h e List.mem_cons_self rfl
      have hdisj_l : ∀ x ∈ l, x ∉ colored := fun x hx ↦
        hdisj_le x (List.mem_append_left _ hx)
      have hw_l : ∀ x ∈ l, IsUnitWeight (w x) := fun x hx ↦
        hw_le x (List.mem_append_left _ hx)
      have hinv_l : VertexPackInv w (colored ∪ l.toFinset) (vertexPackRun w cls st₀ l) :=
        vertexPackRun_inv w cls l colored st₀ hinv₀ hnodup_l hdisj_l hw_l
      set st := vertexPackRun w cls st₀ l
      set st' := vertexPackStep w cls st e
      have hrun_eq : vertexPackRun w cls st₀ (l ++ [e]) = st' := by
        simp [vertexPackRun, List.foldl_append, st, st']
      simp only [hrun_eq]
      have ih_split := ih hnodup_l hdisj_l hw_l
      have hcol_old : ∀ x ∈ l, st'.colorOf x = st.colorOf x := fun x hx ↦
        vertexPackStep_colorOf_of_ne w cls st (fun h ↦ he_not_l (h ▸ hx))
      have htoFinset : (l ++ [e]).toFinset = insert e l.toFinset := by
        ext x; simp
      intro t
      rcases ih_split t with ⟨P, Q, cPre, hfilt, hP, hcases⟩
      have hP_sub : ∀ x ∈ P, x ∈ l := fun x hx ↦
        (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_left _ hx)).1
      have hQ_sub : ∀ x ∈ Q, x ∈ l := fun x hx ↦
        (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_right _ hx)).1
      have hQ_img : Q.toFinset.image st'.colorOf = Q.toFinset.image st.colorOf :=
        Finset.image_congr fun x hx ↦ hcol_old x (hQ_sub x (List.mem_toFinset.1 hx))
      by_cases hcls : cls e = t
      · have hfilt' : (l ++ [e]).filter (fun x ↦ cls x = t) = P ++ (Q ++ [e]) := by
          rw [List.filter_append, hfilt, List.append_assoc]
          simp [hcls]
        by_cases hfit : st.openLoad t + w e ≤ 1
        · have hopen' : st'.openCol t = st.openCol t := by
            simp [st', vertexPackStep, hcls, hfit]
          have hcol_e : st'.colorOf e = st.openCol t := by
            simp [st', vertexPackStep, hcls, hfit]
          have hload' : st'.openLoad t = st.openLoad t + w e := by
            simp [st', vertexPackStep, hcls, hfit]
          have hsum_add :
              ∑ x ∈ (l ++ [e]).toFinset.filter (fun x ↦ st'.colorOf x = st'.openCol t), w x =
                (∑ x ∈ l.toFinset.filter (fun x ↦ st.colorOf x = st.openCol t), w x) + w e := by
            rw [htoFinset, hopen']
            have hf : (insert e l.toFinset).filter (fun x ↦ st'.colorOf x = st.openCol t) =
                insert e (l.toFinset.filter (fun x ↦ st.colorOf x = st.openCol t)) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert]
              by_cases hx : x = e
              · subst hx; simp [hcol_e]
              · simp only [hx, false_or]
                exact and_congr_right fun hxl ↦ by rw [hcol_old x (List.mem_toFinset.1 hxl)]
            rw [hf, Finset.sum_insert (fun h ↦
              he_not_l (List.mem_toFinset.1 (Finset.mem_filter.1 h).1)), add_comm]
          rcases hcases with ⟨rfl, hinit_eq, hsum_eq⟩ |
              ⟨_, s, hhead, hload_s, hsum_eq, hcard_le⟩
          · refine ⟨P ++ [e], [], cPre, by simpa using hfilt', ?_,
              Or.inl ⟨rfl, hopen'.trans hinit_eq, ?_⟩⟩
            · intro x hx
              rcases List.mem_append.1 hx with hxP | hxe
              · rw [hcol_old x (hP_sub x hxP), hP x hxP]
              · rw [List.mem_singleton.1 hxe, hcol_e, hinit_eq]
            · rw [hsum_add, hsum_eq, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
          · have hs_fit : s + w e ≤ 1 := by linarith
            refine ⟨P, Q ++ [e], cPre, hfilt',
              fun x hx ↦ by rw [hcol_old x (hP_sub x hx), hP x hx],
              Or.inr ⟨by simp, s + w e, ?_, by linarith, by linarith, ?_⟩⟩
            · rw [List.map_append, List.map_singleton, nextFitHeadSum_append_singleton, hhead]
              simp [hs_fit]
            · rw [List.map_append, List.map_singleton, nextFitClosedCount_append_singleton, hhead]
              simp only [hs_fit, ↓reduceIte]
              have hQe_img : insert (st'.openCol t) ((Q ++ [e]).toFinset.image st'.colorOf) =
                  insert (st.openCol t) (Q.toFinset.image st.colorOf) := by
                ext c
                simp only [Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_append,
                  List.mem_singleton, hopen']
                constructor
                · rintro (rfl | ⟨x, hxQ | rfl, rfl⟩)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨x, hxQ, (hcol_old x (hQ_sub x hxQ)).symm⟩
                  · exact Or.inl hcol_e
                · rintro (rfl | ⟨x, hxQ, rfl⟩)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨x, Or.inl hxQ, hcol_old x (hQ_sub x hxQ)⟩
              rw [hQe_img]
              exact hcard_le
        · let c' := leastNotIn st.used
          have hc'_not : c' ∉ st.used := leastNotIn_notMem st.used
          have hopen' : st'.openCol t = c' := by
            simp [st', vertexPackStep, hcls, hfit, c']
          have hcol_e : st'.colorOf e = c' := by
            simp [st', vertexPackStep, hcls, hfit, c']
          have hload' : st'.openLoad t = w e := by
            simp [st', vertexPackStep, hcls, hfit]
          have hsum_fresh :
              ∑ x ∈ (l ++ [e]).toFinset.filter (fun x ↦ st'.colorOf x = st'.openCol t), w x =
                w e := by
            rw [htoFinset, hopen']
            have hf : (insert e l.toFinset).filter (fun x ↦ st'.colorOf x = c') = {e} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              by_cases hx : x = e
              · subst hx; simp [hcol_e]
              · simp only [hx, false_or, iff_false, not_and]
                intro hxl hcol
                rw [hcol_old x (List.mem_toFinset.1 hxl)] at hcol
                exact hc'_not (hcol ▸ hinv_l.colorOf_mem_used x (Finset.mem_union_right _ hxl))
            rw [hf, Finset.sum_singleton]
          rcases hcases with ⟨rfl, _, _⟩ | ⟨_, s, hhead, hload_s, _, hcard_le⟩
          · refine ⟨P, [e], cPre, by simpa using hfilt',
              fun x hx ↦ by rw [hcol_old x (hP_sub x hx), hP x hx],
              Or.inr ⟨by simp, w e, by simp, hload', hsum_fresh, ?_⟩⟩
            have hset : insert (st'.openCol t) ([e].toFinset.image st'.colorOf) = {c'} := by
              ext c; simp [hopen', hcol_e]
            rw [hset]; simp
          · have hs_over : ¬ s + w e ≤ 1 := by linarith
            refine ⟨P, Q ++ [e], cPre, hfilt',
              fun x hx ↦ by rw [hcol_old x (hP_sub x hx), hP x hx],
              Or.inr ⟨by simp, w e, ?_, hload', hsum_fresh, ?_⟩⟩
            · rw [List.map_append, List.map_singleton, nextFitHeadSum_append_singleton, hhead]
              simp [hs_over]
            · rw [List.map_append, List.map_singleton, nextFitClosedCount_append_singleton, hhead]
              simp only [hs_over, ↓reduceIte]
              have hsub_img : insert (st'.openCol t) ((Q ++ [e]).toFinset.image st'.colorOf) ⊆
                  insert c' (insert (st.openCol t) (Q.toFinset.image st.colorOf)) := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_append,
                  List.mem_singleton, hopen'] at hc ⊢
                rcases hc with rfl | ⟨x, hxQ | rfl, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨x, hxQ, (hcol_old x (hQ_sub x hxQ)).symm⟩)
                · exact Or.inl hcol_e
              calc
                (insert (st'.openCol t) ((Q ++ [e]).toFinset.image st'.colorOf)).card
                  ≤ (insert c' (insert (st.openCol t) (Q.toFinset.image st.colorOf))).card :=
                      Finset.card_le_card hsub_img
                _ ≤ (insert (st.openCol t) (Q.toFinset.image st.colorOf)).card + 1 :=
                      Finset.card_insert_le _ _
                _ ≤ nextFitClosedCount (Q.map w) + 1 + 1 := Nat.add_le_add_right hcard_le 1
      · have hfilt' : (l ++ [e]).filter (fun x ↦ cls x = t) = P ++ Q := by
          have hdec : (decide (cls e = t)) = false := decide_eq_false hcls
          rw [List.filter_append, hfilt, List.filter_cons, hdec]
          simp
        have hopen' : st'.openCol t = st.openCol t := by
          simp only [st', vertexPackStep]
          split_ifs <;> simp [Function.update_of_ne (Ne.symm hcls)]
        have hload' : st'.openLoad t = st.openLoad t := by
          simp only [st', vertexPackStep]
          split_ifs <;> simp [Function.update_of_ne (Ne.symm hcls)]
        have hcol_e_ne : st'.colorOf e ≠ st.openCol t := by
          simp only [st', vertexPackStep]
          split_ifs
          · simp only [Function.update_self]
            exact fun h ↦ hcls (hinv_l.openCol_inj h)
          · simp only [Function.update_self]
            exact fun h ↦ leastNotIn_notMem st.used (h ▸ hinv_l.openCol_mem_used t)
        have hsum_same :
            ∑ x ∈ (l ++ [e]).toFinset.filter (fun x ↦ st'.colorOf x = st'.openCol t), w x =
              ∑ x ∈ l.toFinset.filter (fun x ↦ st.colorOf x = st.openCol t), w x := by
          rw [htoFinset, hopen']
          have hf : (insert e l.toFinset).filter (fun x ↦ st'.colorOf x = st.openCol t) =
              l.toFinset.filter (fun x ↦ st.colorOf x = st.openCol t) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert]
            by_cases hx : x = e
            · subst hx; simp [hcol_e_ne, he_not_l]
            · simp only [hx, false_or]
              exact and_congr_right fun hxl ↦ by rw [hcol_old x (List.mem_toFinset.1 hxl)]
          rw [hf]
        refine ⟨P, Q, cPre, hfilt',
          fun x hx ↦ by rw [hcol_old x (hP_sub x hx), hP x hx], ?_⟩
        rcases hcases with ⟨rfl, hinit_eq, hsum_eq⟩ |
            ⟨hQne, s, hhead, hload_s, hsum_eq, hcard_le⟩
        · exact Or.inl ⟨rfl, hopen'.trans hinit_eq, hsum_same.trans hsum_eq⟩
        · exact Or.inr ⟨hQne, s, hhead, hload'.trans hload_s, hsum_same.trans hsum_eq,
            by rwa [hopen', hQ_img]⟩
  intro t
  rcases hgen es hnodup hdisj hw t with ⟨P, Q, cPre, hfilt, hP, hcases⟩
  refine ⟨P, Q, cPre, hfilt, hP, ?_⟩
  rcases hcases with h1 | ⟨hQne, s, hhead, _, hsum_eq, hcard_le⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hQne, s, hhead, hsum_eq, hcard_le⟩

end Papers.arxiv_2012_15056
