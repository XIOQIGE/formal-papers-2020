module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Dinh Thanh, Huynh Thi Thanh Binh, Do
   Dinh Dac, Nguyen Binh Long, Le Minh Hai Phong, "A Heuristic Based on Randomized Greedy
   Algorithms for the Clustered Shortest-Path Tree Problem", arXiv:2005.04095,
   https://arxiv.org/abs/2005.04095, DOI: https://doi.org/10.1109/CEC.2019.8790070. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Clustered Shortest-Path Tree Problem: Core Definitions and Shortest-Path Trees

This module formalizes Section 2 ("Notation and definitions",
`main.tex`, lines 126–170) of Pham Dinh Thanh et al.,
*A Heuristic Based on Randomized Greedy Algorithms for the Clustered Shortest-Path Tree Problem*
(`arXiv:2005.04095`), together with the existence and minimality of shortest-path trees invoked by
`Find_Shortest_Path_Tree` and `CostSPT` in Section 4 (`main.tex:206, 218, 239, 340, 352, 368,
376`).

## Main definitions

- `Papers.arxiv_2005_04095.ClusterPartition`: partition of a vertex set `V` into nonempty
  pairwise-disjoint clusters `V_i` indexed by `ι`.
- `Papers.arxiv_2005_04095.inducedWeight`: restriction of an undirected edge weight `w` to an
  induced subgraph `G.induce U`.
- `Papers.arxiv_2005_04095.IsShortestPathTree`: spanning tree of `G` preserving shortest-path
  distances from a root `r`.
- `Papers.arxiv_2005_04095.costSPT`: total shortest-path distance from a vertex `v` to all
  vertices in its cluster (`CostSPT(v)` in `main.tex:239, 352, 376`).
- `Papers.arxiv_2005_04095.IsCluSPTSolution`: feasible solution of the Clustered Shortest-Path
  Tree Problem (`main.tex:148–169`).
- `Papers.arxiv_2005_04095.cluSPTCost`: objective function `∑ v, d_T(s, v)` (`main.tex:165`).
- `Papers.arxiv_2005_04095.IsOptimalCluSPT`: globally optimal CluSPT solution.

## Main results

- `Papers.arxiv_2005_04095.vertexDist_eq_walkLength_of_isTree`: shortest-path distance in a
  finite tree equals the length of the unique simple path.
- `Papers.arxiv_2005_04095.exists_isShortestPathTree`: every finite connected nonnegatively
  weighted simple graph admits a shortest-path tree rooted at any vertex `r`.
- `Papers.arxiv_2005_04095.costSPT_eq_sum_spt` and `costSPT_le_sum_spanningTree`:
  `costSPT(v)` is achieved by any shortest-path tree of the cluster and lower-bounds every
  spanning tree of the cluster.
-/

public section

namespace Papers.arxiv_2005_04095

open SimpleGraph

section ClusterPartition

universe u v

/-- A partition of a vertex set `V` into nonempty pairwise-disjoint clusters indexed by `ι`
(`main.tex:130, 158`). -/
@[ext]
structure ClusterPartition (V : Type u) (ι : Type v) where
  /-- The cluster index to which each vertex belongs. -/
  clusterOf : V → ι
  /-- Every cluster index corresponds to a nonempty subset of vertices. -/
  surjective : Function.Surjective clusterOf

variable {V : Type u} {ι : Type v} (P : ClusterPartition V ι)

/-- The vertex set `V_i` of cluster `i` (`main.tex:130`). -/
def ClusterPartition.clusterSet (i : ι) : Set V :=
  {x : V | P.clusterOf x = i}

@[simp]
theorem ClusterPartition.mem_clusterSet_iff {i : ι} {x : V} :
    x ∈ P.clusterSet i ↔ P.clusterOf x = i :=
  Iff.rfl

/-- Every vertex belongs to its own assigned cluster. -/
theorem ClusterPartition.mem_clusterSet_self (x : V) : x ∈ P.clusterSet (P.clusterOf x) := by
  exact P.mem_clusterSet_iff.mpr rfl

/-- Decidable membership in a cluster when cluster indices have decidable equality. -/
instance ClusterPartition.instDecidableMemClusterSet [DecidableEq ι] (i : ι) :
    DecidablePred (· ∈ P.clusterSet i) :=
  fun x ↦ decidable_of_iff (P.clusterOf x = i) P.mem_clusterSet_iff.symm

/-- Distinct clusters are disjoint (`main.tex:130, 332`). -/
theorem ClusterPartition.clusterSet_disjoint {i j : ι} (hij : i ≠ j) :
    Disjoint (P.clusterSet i) (P.clusterSet j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hij (hxi.symm.trans hxj)

/-- Every cluster is nonempty. -/
theorem ClusterPartition.clusterSet_nonempty (i : ι) : (P.clusterSet i).Nonempty :=
  P.surjective i

/-- Canonical `Nonempty` instance for every cluster vertex set `P.clusterSet i`. -/
noncomputable instance ClusterPartition.instNonemptyClusterSet (i : ι) :
    Nonempty (P.clusterSet i) :=
  ⟨⟨(P.clusterSet_nonempty i).choose, (P.clusterSet_nonempty i).choose_spec⟩⟩

/-- The union of all clusters equals the full vertex set `V` (`main.tex:130, 332`). -/
theorem ClusterPartition.iUnion_clusterSet : ⋃ i : ι, P.clusterSet i = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, ClusterPartition.mem_clusterSet_iff, Set.mem_univ, iff_true]
  exact ⟨P.clusterOf x, rfl⟩

/-- The root cluster is the cluster containing the source vertex `s` (`main.tex:134`). -/
def ClusterPartition.rootCluster (s : V) : ι :=
  P.clusterOf s

/-- The source vertex `s` belongs to its root cluster. -/
theorem ClusterPartition.mem_rootCluster (s : V) : s ∈ P.clusterSet (P.rootCluster s) := by
  exact P.mem_clusterSet_iff.mpr rfl

/-- Construct a `ClusterPartition` from any pairwise-disjoint nonempty cover `U : ι → Set V`
(`main.tex:130`). -/
noncomputable def ClusterPartition.ofDisjointFamily (U : ι → Set V)
    (hne : ∀ i, (U i).Nonempty)
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (U i) (U j))
    (hcover : ⋃ i, U i = Set.univ) : ClusterPartition V ι where
  clusterOf x := (Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)).choose
  surjective i := by
    obtain ⟨x, hx⟩ := hne i
    refine ⟨x, ?_⟩
    have hmem : x ∈ U (Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)).choose :=
      (Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)).choose_spec
    by_contra hne_ij
    exact Set.disjoint_left.mp (hdisj hne_ij) hmem hx

theorem ClusterPartition.clusterSet_ofDisjointFamily (U : ι → Set V)
    (hne : ∀ i, (U i).Nonempty)
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (U i) (U j))
    (hcover : ⋃ i, U i = Set.univ) (i : ι) :
    (ClusterPartition.ofDisjointFamily U hne hdisj hcover).clusterSet i = U i := by
  ext x
  simp only [ClusterPartition.mem_clusterSet_iff, ClusterPartition.ofDisjointFamily]
  constructor
  · intro h
    have hmem : x ∈ U (Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)).choose :=
      (Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)).choose_spec
    rwa [h] at hmem
  · intro hx
    have hmem : x ∈ U (Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)).choose :=
      (Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)).choose_spec
    by_contra hne_ij
    exact Set.disjoint_left.mp (hdisj hne_ij) hmem hx

/-- Finite vertex set of cluster `i` when `V` is finite. -/
def ClusterPartition.clusterFinset [Fintype V] [DecidableEq ι] (i : ι) : Finset V :=
  Finset.univ.filter (fun x ↦ P.clusterOf x = i)

@[simp]
theorem ClusterPartition.mem_clusterFinset_iff [Fintype V] [DecidableEq ι] {i : ι} {x : V} :
    x ∈ P.clusterFinset i ↔ P.clusterOf x = i := by
  simp [ClusterPartition.clusterFinset]

theorem ClusterPartition.coe_clusterFinset [Fintype V] [DecidableEq ι] (i : ι) :
    (P.clusterFinset i : Set V) = P.clusterSet i := by
  ext x
  simp

theorem ClusterPartition.clusterFinset_nonempty [Fintype V] [DecidableEq ι] (i : ι) :
    (P.clusterFinset i).Nonempty := by
  obtain ⟨x, hx⟩ := P.clusterSet_nonempty i
  exact ⟨x, P.mem_clusterFinset_iff.mpr hx⟩

theorem ClusterPartition.card_clusterFinset_pos [Fintype V] [DecidableEq ι] (i : ι) :
    0 < (P.clusterFinset i).card :=
  Finset.card_pos.mpr (P.clusterFinset_nonempty i)

theorem ClusterPartition.clusterFinset_disjoint [Fintype V] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) : Disjoint (P.clusterFinset i) (P.clusterFinset j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij ((P.mem_clusterFinset_iff.mp hxi).symm.trans (P.mem_clusterFinset_iff.mp hxj))

/-- Summing a function over all vertices splits as a double sum over clusters (`main.tex:130`). -/
theorem ClusterPartition.sum_eq_sum_clusterFinset [Fintype V] [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ v : V, f v = ∑ i : ι, ∑ v ∈ P.clusterFinset i, f v := by
  have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := P.clusterOf) (fun _ _ ↦ Finset.mem_univ _) f
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- The cluster cardinalities sum to `|V|`. -/
theorem ClusterPartition.sum_card_clusterFinset [Fintype V] [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, (P.clusterFinset i).card = Fintype.card V := by
  have h := P.sum_eq_sum_clusterFinset (fun _ : V ↦ (1 : ℕ))
  simpa using h.symm

/-- The vertex set covered by a finite collection `S` of clusters. -/
def ClusterPartition.unionSet (S : Finset ι) : Set V :=
  {x : V | P.clusterOf x ∈ S}

@[simp]
theorem ClusterPartition.mem_unionSet_iff {S : Finset ι} {x : V} :
    x ∈ P.unionSet S ↔ P.clusterOf x ∈ S :=
  Iff.rfl

theorem ClusterPartition.clusterSet_subset_unionSet {S : Finset ι} {i : ι} (hi : i ∈ S) :
    P.clusterSet i ⊆ P.unionSet S := by
  intro x hx
  rw [ClusterPartition.mem_unionSet_iff, P.mem_clusterSet_iff.mp hx]
  exact hi

theorem ClusterPartition.unionSet_univ [Fintype ι] :
    P.unionSet Finset.univ = Set.univ := by
  ext x
  simp

end ClusterPartition

section InducedWeights

variable {V : Type*}

/-- Edge weight function restricted to an induced subgraph `G.induce U` (`main.tex:130`). -/
def inducedWeight (w : Sym2 V → ℝ) (U : Set V) : Sym2 U → ℝ :=
  fun e ↦ w (Sym2.map Subtype.val e)

@[simp]
theorem inducedWeight_mk (w : Sym2 V → ℝ) (U : Set V) (a b : U) :
    inducedWeight w U s(a, b) = w s(a.1, b.1) := by
  rfl

theorem inducedWeight_nonneg {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (U : Set V) :
    ∀ ⦃a b : U⦄, (G.induce U).Adj a b → 0 ≤ inducedWeight w U s(a, b) :=
  fun _ _ hab ↦ hw hab

/-- Mapping a walk through a graph inclusion preserves its weighted length. -/
theorem walkLength_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : Sym2 V → ℝ)
    {u v : V} (p : H.Walk u v) :
    SimpleGraph.walkLength w (p.mapLe hHG) = SimpleGraph.walkLength w p := by
  induction p with
  | nil => simp
  | cons h _ ih => simp [ih]

/-- Embedding an induced-subgraph walk into the ambient graph preserves weighted length. -/
theorem walkLength_map_induce {G : SimpleGraph V} (w : Sym2 V → ℝ) (U : Set V)
    {a b : U} (p : (G.induce U).Walk a b) :
    SimpleGraph.walkLength w (p.map (SimpleGraph.Embedding.induce U).toHom) =
      SimpleGraph.walkLength (inducedWeight w U) p := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    simp only [Walk.map_cons, SimpleGraph.walkLength_cons, inducedWeight_mk, ih]
    rfl

/-- Taking a subgraph can only increase shortest-path distances (`H ≤ G`). -/
theorem vertexDist_le_of_le [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (hr : H.Reachable u v) :
    G.vertexDist w u v ≤ H.vertexDist w u v := by
  have hwH : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ hw (hHG h)
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hwH hr
  rw [← hp, ← walkLength_mapLe hHG w p]
  exact SimpleGraph.vertexDist_le hw (p.mapLe hHG)

/-- Shortest-path distances in an induced subgraph `G[U]` are at least those in `G`. -/
theorem vertexDist_le_induce [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (U : Set V)
    {a b : U} (hr : (G.induce U).Reachable a b) :
    G.vertexDist w a.1 b.1 ≤ (G.induce U).vertexDist (inducedWeight w U) a b := by
  have hwU := inducedWeight_nonneg hw U
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hwU hr
  rw [← hp, ← walkLength_map_induce w U p]
  exact SimpleGraph.vertexDist_le hw (p.map (SimpleGraph.Embedding.induce U).toHom)

/-- Shortest-path distance in a finite tree equals the length of the unique simple path
(`main.tex:146`). -/
theorem vertexDist_eq_walkLength_of_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b))
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    T.vertexDist w u v = SimpleGraph.walkLength w p := by
  obtain ⟨q, hq, hq_len⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (hT.connected u v)
  have hqp : q = p := (hT.existsUnique_path u v).unique hq hp
  exact hq_len.symm.trans (congrArg (SimpleGraph.walkLength w) hqp)

/-- If `T ≤ G` is a spanning tree and `u, v` are adjacent in `T`, then `d_T(u, v) = w(u, v)`. -/
theorem vertexDist_eq_weight_of_adj_of_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b))
    {u v : V} (hadj : T.Adj u v) :
    T.vertexDist w u v = w s(u, v) := by
  rw [vertexDist_eq_walkLength_of_isTree hT hw hadj.toWalk (Walk.IsPath.cons Walk.IsPath.nil
    (by simp [hadj.ne]))]
  exact SimpleGraph.walkLength_toWalk w hadj

/-- On a tree, distance is additive along any edge-disjoint (or path-concatenated) simple path. -/
theorem vertexDist_eq_add_of_isTree_append [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b))
    {u m v : V} (p : T.Walk u m) (q : T.Walk m v) (hpq : (p.append q).IsPath) :
    T.vertexDist w u v = T.vertexDist w u m + T.vertexDist w m v := by
  have hp : p.IsPath := hpq.of_append_left
  have hq : q.IsPath := hpq.of_append_right
  rw [vertexDist_eq_walkLength_of_isTree hT hw (p.append q) hpq,
    vertexDist_eq_walkLength_of_isTree hT hw p hp,
    vertexDist_eq_walkLength_of_isTree hT hw q hq,
    SimpleGraph.walkLength_append]

end InducedWeights

section ShortestPathTree

variable {V : Type*}

/-- `T` is a shortest-path tree of `(G, w)` rooted at `r` if `T` is a spanning tree of `G`
preserving shortest-path distances from `r` to every vertex (`main.tex:206, 218, 340, 368`). -/
def IsShortestPathTree (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (T : SimpleGraph V) : Prop :=
  SimpleGraph.IsSpanningTree G T ∧ ∀ v : V, T.vertexDist w r v = G.vertexDist w r v

theorem isShortestPathTree_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {r : V} {T : SimpleGraph V} :
    IsShortestPathTree G w r T ↔
      SimpleGraph.IsSpanningTree G T ∧ ∀ v : V, T.vertexDist w r v = G.vertexDist w r v :=
  Iff.rfl

theorem IsShortestPathTree.isSpanningTree {G : SimpleGraph V} {w : Sym2 V → ℝ} {r : V}
    {T : SimpleGraph V} (h : IsShortestPathTree G w r T) : SimpleGraph.IsSpanningTree G T :=
  h.1

theorem IsShortestPathTree.vertexDist_eq {G : SimpleGraph V} {w : Sym2 V → ℝ} {r : V}
    {T : SimpleGraph V} (h : IsShortestPathTree G w r T) (v : V) :
    T.vertexDist w r v = G.vertexDist w r v :=
  h.2 v

/-- Helper: existence of a shortest-weight walk of some hop length from `r` to `v`. -/
private theorem exists_shortest_walk_length [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (r v : V) :
    ∃ n : ℕ, ∃ p : G.Walk r v, p.length = n ∧ SimpleGraph.walkLength w p = G.vertexDist w r v := by
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (hG r v)
  exact ⟨p.length, p, rfl, hp⟩

/-- Every finite connected nonnegatively weighted simple graph admits a shortest-path tree
rooted at any source vertex `r` (justifying `Find_Shortest_Path_Tree` in `main.tex:340, 368,
376`). -/
theorem exists_isShortestPathTree [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (r : V) :
    ∃ T : SimpleGraph V, IsShortestPathTree G w r T := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  -- For each vertex `v`, let `minHop v` be the minimum hop length of a shortest-weight walk
  -- from `r` to `v`.
  let minHop : V → ℕ := fun v ↦ Nat.find (exists_shortest_walk_length hG hw r v)
  have hminHop_spec : ∀ v, ∃ p : G.Walk r v,
      p.length = minHop v ∧ SimpleGraph.walkLength w p = G.vertexDist w r v :=
    fun v ↦ Nat.find_spec (exists_shortest_walk_length hG hw r v)
  have hminHop_le : ∀ v (p : G.Walk r v),
      SimpleGraph.walkLength w p = G.vertexDist w r v → minHop v ≤ p.length :=
    fun v p hp ↦ Nat.find_min' (exists_shortest_walk_length hG hw r v) ⟨p, rfl, hp⟩
  have hminHop_r : minHop r = 0 := by
    have h0 : minHop r ≤ (Walk.nil : G.Walk r r).length :=
      hminHop_le r Walk.nil (by simp [SimpleGraph.vertexDist_self hw])
    exact Nat.le_zero.mp h0
  -- Every vertex `v ≠ r` has a predecessor `u` adjacent to `v` in `G` with strictly smaller
  -- `minHop` and exact shortest-path additivity `d(r, v) = d(r, u) + w(u, v)`.
  have hpred : ∀ v : V, v ≠ r → ∃ u : V, G.Adj u v ∧ minHop u < minHop v ∧
      G.vertexDist w r v = G.vertexDist w r u + w s(u, v) := by
    intro v hvr
    obtain ⟨p, hplen, hpdist⟩ := hminHop_spec v
    cases hrev : p.reverse with
    | nil =>
      cases p with
      | nil => exact absurd rfl hvr
      | cons _ _ =>
        have hlen := congrArg Walk.length hrev
        simp at hlen
    | @cons _ u _ hadj q' =>
      have hp_eq : p = (Walk.cons hadj q').reverse := by
        rw [← hrev, Walk.reverse_reverse]
      let q : G.Walk r u := q'.reverse
      have hlen_p : p.length = q.length + 1 := by
        rw [hp_eq, Walk.length_reverse, Walk.length_cons, Walk.length_reverse]
      have hwt_p : SimpleGraph.walkLength w p = SimpleGraph.walkLength w q + w s(u, v) := by
        rw [hp_eq, SimpleGraph.walkLength_reverse, SimpleGraph.walkLength_cons,
          SimpleGraph.walkLength_reverse, Sym2.eq_swap, add_comm]
      have hdu_le : G.vertexDist w r u ≤ SimpleGraph.walkLength w q :=
        SimpleGraph.vertexDist_le hw q
      have hdv_le : G.vertexDist w r v ≤ G.vertexDist w r u + w s(u, v) := by
        have htri := SimpleGraph.vertexDist_triangle hw (hG r u) (hG u v)
        have hadj_le := SimpleGraph.vertexDist_adj_le hw hadj.symm
        linarith
      have hq_dist : SimpleGraph.walkLength w q = G.vertexDist w r u := by linarith
      have hadd : G.vertexDist w r v = G.vertexDist w r u + w s(u, v) := by linarith
      have hhop_lt : minHop u < minHop v := by
        have hle : minHop u ≤ q.length := hminHop_le u q hq_dist
        omega
      exact ⟨u, hadj.symm, hhop_lt, hadd⟩
  let parent : V → V := fun v ↦ if hv : v = r then r else (hpred v hv).choose
  have hparent_r : parent r = r := by simp [parent]
  have hparent_adj : ∀ {v : V}, v ≠ r → G.Adj (parent v) v := fun {v} hv ↦ by
    simp only [parent, hv, ↓reduceDIte]
    exact (hpred v hv).choose_spec.1
  have hparent_lt : ∀ {v : V}, v ≠ r → minHop (parent v) < minHop v := fun {v} hv ↦ by
    simp only [parent, hv, ↓reduceDIte]
    exact (hpred v hv).choose_spec.2.1
  have hparent_dist : ∀ {v : V}, v ≠ r →
      G.vertexDist w r v = G.vertexDist w r (parent v) + w s(parent v, v) := fun {v} hv ↦ by
    simp only [parent, hv, ↓reduceDIte]
    exact (hpred v hv).choose_spec.2.2
  let T : SimpleGraph V := SimpleGraph.parentGraph parent
  have hT_adj : ∀ {x y : V}, T.Adj x y ↔ (x ≠ r ∧ parent x = y) ∨ (y ≠ r ∧ parent y = x) := by
    intro x y
    rw [SimpleGraph.parentGraph_adj]
    constructor
    · rintro ⟨hxy, hpx | hpy⟩
      · exact Or.inl ⟨fun hxr ↦ by subst hxr; exact hxy (hpx.symm.trans hparent_r).symm, hpx⟩
      · exact Or.inr ⟨fun hyr ↦ by subst hyr; exact hxy (hpy.symm.trans hparent_r), hpy⟩
    · rintro (⟨hxr, rfl⟩ | ⟨hyr, rfl⟩)
      · exact ⟨(hparent_adj hxr).ne.symm, Or.inl rfl⟩
      · exact ⟨(hparent_adj hyr).ne, Or.inr rfl⟩
  have hTG : T ≤ G := by
    intro x y hxy
    rcases hT_adj.mp hxy with ⟨hxr, rfl⟩ | ⟨hyr, rfl⟩
    · exact (hparent_adj hxr).symm
    · exact hparent_adj hyr
  have hwalk_T : ∀ v : V, ∃ p : T.Walk r v, SimpleGraph.walkLength w p = G.vertexDist w r v := by
    intro v
    have hind : ∀ n : ℕ, ∀ v : V, minHop v = n →
        ∃ p : T.Walk r v, SimpleGraph.walkLength w p = G.vertexDist w r v := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro v hv
        by_cases hvr : v = r
        · subst hvr
          exact ⟨Walk.nil, by simp [SimpleGraph.vertexDist_self hw]⟩
        · have hlt : minHop (parent v) < n := hv ▸ hparent_lt hvr
          obtain ⟨q, hq⟩ := ih (minHop (parent v)) hlt (parent v) rfl
          have hadjT : T.Adj (parent v) v := hT_adj.mpr (Or.inr ⟨hvr, rfl⟩)
          refine ⟨q.append hadjT.toWalk, ?_⟩
          rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_toWalk, hq, hparent_dist hvr]
    exact hind (minHop v) v rfl
  have _ : Nonempty V := ⟨r⟩
  have hT_conn : T.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨px, -⟩ := hwalk_T x
    obtain ⟨py, -⟩ := hwalk_T y
    exact ⟨px.reverse.append py⟩
  have hT_tree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT_conn, ?_⟩
    have hf : Function.Bijective (fun v : {v : V // v ≠ r} ↦
        (⟨s(v.1, parent v.1), (SimpleGraph.mem_edgeSet T).mpr (hT_adj.mpr (Or.inl ⟨v.2, rfl⟩))⟩ :
          T.edgeSet)) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
        have hs : s(x, parent x) = s(y, parent y) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hs with ⟨hxy, -⟩ | ⟨hxy, hpy⟩
        · exact Subtype.ext hxy
        · have h1 := hparent_lt hx
          have h2 := hparent_lt hy
          rw [hpy, hxy] at h1
          omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          rcases hT_adj.mp ((SimpleGraph.mem_edgeSet T).mp he) with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
          · exact ⟨⟨x, hx⟩, rfl⟩
          · exact ⟨⟨y, hy⟩, Subtype.ext Sym2.eq_swap⟩
    rw [← Nat.card_eq_of_bijective _ hf, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  refine ⟨T, ⟨hTG, hT_tree⟩, fun v ↦ ?_⟩
  have hwT : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ hw (hTG h)
  obtain ⟨p, hp⟩ := hwalk_T v
  exact le_antisymm
    ((SimpleGraph.vertexDist_le hwT p).trans_eq hp)
    (vertexDist_le_of_le hTG hw (hT_conn r v))

end ShortestPathTree

section CluSPT

variable {V ι : Type*}

/-- `costSPT G w P v` is the total cost of the shortest paths inside cluster `V_{P.clusterOf v}`
from `v` to all vertices in its cluster (`CostSPT(v)` in `main.tex:239, 352, 376`). -/
noncomputable def costSPT [Fintype V] [DecidableEq ι] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (P : ClusterPartition V ι) (v : V) : ℝ :=
  ∑ u : P.clusterSet (P.clusterOf v),
    (G.induce (P.clusterSet (P.clusterOf v))).vertexDist
      (inducedWeight w (P.clusterSet (P.clusterOf v))) ⟨v, P.mem_clusterSet_self v⟩ u

theorem costSPT_eq_sum [Fintype V] [DecidableEq ι] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (P : ClusterPartition V ι) (v : V) :
    costSPT G w P v = ∑ u : P.clusterSet (P.clusterOf v),
      (G.induce (P.clusterSet (P.clusterOf v))).vertexDist
        (inducedWeight w (P.clusterSet (P.clusterOf v))) ⟨v, P.mem_clusterSet_self v⟩ u := by
  rfl

theorem costSPT_nonneg [Fintype V] [DecidableEq ι] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (P : ClusterPartition V ι) (v : V) :
    0 ≤ costSPT G w P v := by
  refine Finset.sum_nonneg fun u _ ↦ ?_
  exact SimpleGraph.vertexDist_nonneg (inducedWeight_nonneg hw _) _ _

/-- `costSPT G w P v` equals the sum of distances from `v` in any shortest-path tree `T_i` of
the cluster `G[V_i]` (`main.tex:239`). -/
theorem costSPT_eq_sum_spt [Fintype V] [DecidableEq ι] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {P : ClusterPartition V ι} {i : ι} {v : V} (hv : v ∈ P.clusterSet i)
    {Ti : SimpleGraph (P.clusterSet i)}
    (hTi : IsShortestPathTree (G.induce (P.clusterSet i))
      (inducedWeight w (P.clusterSet i)) ⟨v, hv⟩ Ti) :
    costSPT G w P v = ∑ u : P.clusterSet i,
      Ti.vertexDist (inducedWeight w (P.clusterSet i)) ⟨v, hv⟩ u := by
  have hci : P.clusterOf v = i := P.mem_clusterSet_iff.mp hv
  subst hci
  unfold costSPT
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (hTi.vertexDist_eq u).symm

/-- `costSPT G w P v` lower-bounds the sum of distances from `v` in any spanning tree `T_i` of
the cluster `G[V_i]`. -/
theorem costSPT_le_sum_spanningTree [Fintype V] [DecidableEq ι] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} {i : ι} {v : V} (hv : v ∈ P.clusterSet i)
    {Ti : SimpleGraph (P.clusterSet i)}
    (hTi : SimpleGraph.IsSpanningTree (G.induce (P.clusterSet i)) Ti) :
    costSPT G w P v ≤ ∑ u : P.clusterSet i,
      Ti.vertexDist (inducedWeight w (P.clusterSet i)) ⟨v, hv⟩ u := by
  have hci : P.clusterOf v = i := P.mem_clusterSet_iff.mp hv
  subst hci
  unfold costSPT
  refine Finset.sum_le_sum fun u _ ↦ ?_
  exact vertexDist_le_of_le hTi.1 (inducedWeight_nonneg hw _) (hTi.2.connected _ _)

/-- A feasible solution to the Clustered Shortest-Path Tree Problem (CluSPT): a spanning tree `T`
of `G` whose induced subgraph `T[V_i]` on every cluster `V_i` is connected
(`main.tex:161–163`). -/
def IsCluSPTSolution (G : SimpleGraph V) (P : ClusterPartition V ι) (T : SimpleGraph V) : Prop :=
  SimpleGraph.IsSpanningTree G T ∧ ∀ i : ι, (T.induce (P.clusterSet i)).Connected

theorem isCluSPTSolution_iff {G : SimpleGraph V} {P : ClusterPartition V ι} {T : SimpleGraph V} :
    IsCluSPTSolution G P T ↔
      SimpleGraph.IsSpanningTree G T ∧ ∀ i : ι, (T.induce (P.clusterSet i)).Connected :=
  Iff.rfl

theorem IsCluSPTSolution.isSpanningTree {G : SimpleGraph V} {P : ClusterPartition V ι}
    {T : SimpleGraph V} (h : IsCluSPTSolution G P T) : SimpleGraph.IsSpanningTree G T :=
  h.1

theorem IsCluSPTSolution.cluster_connected {G : SimpleGraph V} {P : ClusterPartition V ι}
    {T : SimpleGraph V} (h : IsCluSPTSolution G P T) (i : ι) :
    (T.induce (P.clusterSet i)).Connected :=
  h.2 i

/-- The CluSPT objective value `∑_{v ∈ V} d_T(s, v)` of a spanning tree `T` with source `s`
(`main.tex:165`). -/
noncomputable def cluSPTCost [Fintype V] (w : Sym2 V → ℝ) (s : V) (T : SimpleGraph V) : ℝ :=
  ∑ v : V, T.vertexDist w s v

theorem cluSPTCost_eq_sum [Fintype V] (w : Sym2 V → ℝ) (s : V) (T : SimpleGraph V) :
    cluSPTCost w s T = ∑ v : V, T.vertexDist w s v := by
  rfl

theorem cluSPTCost_nonneg [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b)) (s : V) :
    0 ≤ cluSPTCost w s T :=
  Finset.sum_nonneg fun v _ ↦ SimpleGraph.vertexDist_nonneg hw s v

/-- A globally optimal solution to the Clustered Shortest-Path Tree Problem
(`main.tex:148–169`). -/
def IsOptimalCluSPT [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (P : ClusterPartition V ι) (s : V) (T : SimpleGraph V) : Prop :=
  IsCluSPTSolution G P T ∧ ∀ T', IsCluSPTSolution G P T' → cluSPTCost w s T ≤ cluSPTCost w s T'

theorem isOptimalCluSPT_iff [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {P : ClusterPartition V ι} {s : V} {T : SimpleGraph V} :
    IsOptimalCluSPT G w P s T ↔
      IsCluSPTSolution G P T ∧
        ∀ T', IsCluSPTSolution G P T' → cluSPTCost w s T ≤ cluSPTCost w s T' :=
  Iff.rfl

theorem IsOptimalCluSPT.isSolution [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {P : ClusterPartition V ι} {s : V} {T : SimpleGraph V} (h : IsOptimalCluSPT G w P s T) :
    IsCluSPTSolution G P T :=
  h.1

theorem IsOptimalCluSPT.cost_le [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {P : ClusterPartition V ι} {s : V} {T : SimpleGraph V} (h : IsOptimalCluSPT G w P s T)
    {T' : SimpleGraph V} (hT' : IsCluSPTSolution G P T') :
    cluSPTCost w s T ≤ cluSPTCost w s T' :=
  h.2 T' hT'

end CluSPT

end Papers.arxiv_2005_04095
