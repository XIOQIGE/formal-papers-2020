module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cluster Extension, Induced Cluster Graphs, and Combinatorial Core for Lemma 4.1

Provides the local representation of a `(c, d)`-routable clustering (`LocalClusteringOutput` and
`RealizesRoutableClustering`), the 1-hop cluster extension `extClusterOf` and induced cluster
graphs `clusterGraph` / `clusterSubgraph` / `clusterPortNumbering`, the 1-round `CONGEST`
preprocessing protocol `prepClusterProtocol`, and the combinatorial vertex-cover & cardinality
bounds underlying **Lemma 4.1** (`approxMVC:givenclustering`) of Faour–Kuhn (`arXiv:2011.10014`).

## Main definitions

* `Papers.arxiv_2011_10014.LocalClusteringOutput`, `RealizesRoutableClustering`: local port-level
  realization of a `(c, d)`-routable clustering.
* `Papers.arxiv_2011_10014.GivenClusteringInput`, `mkGivenClusteringInput`, `matchingEdgeWeight`:
  local inputs and `0/1` matching edge weights for Lemma 4.1.
* `Papers.arxiv_2011_10014.extClusterOf`, `clusterGraph`, `clusterSubgraph`,
  `clusterPortNumbering`: 1-hop extended clusters and their `(c + 1)`-congestion cluster graphs.
* `Papers.arxiv_2011_10014.PrepClusterData`, `prepClusterProtocol`: 1-round `CONGEST` cluster
  extension and local port-table preparation.

## Main results

* `Papers.arxiv_2011_10014.clusterGraph_connected`, `clusterGraph_diam_le`,
  `clusterGraph_isBipartite`: connectivity, `≤ 2 * (d + 1)` diameter, and bipartiteness of each
  active extended cluster graph.
* `Papers.arxiv_2011_10014.outsideMatched_card_le`: `|X| ≤ 2 * η * optMVC G` for any
  `(1 - η)`-dense clustering w.r.t. maximal matching weights.
* `Papers.arxiv_2011_10014.givenClustering_cover_spec`: combining `X` with per-cluster covers
  yields a valid vertex cover of `G` bounded by `|X| + (1 + ψ) * optMVC G`.
* `Papers.arxiv_2011_10014.prepCluster_spec`: exact 1-round local computation of extended
  clusters, canonical edge cluster lists of length `≤ c + 1`, and cluster-graph subgraph inputs.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Canonical Sorted Deduplicated Lists of Natural Numbers -/

/-- Insert `a : ℕ` into a strictly increasing list, maintaining strict monotonicity and no dups. -/
@[expose] def insertNatUnique (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: xs =>
    if a < x then a :: x :: xs
    else if a = x then x :: xs
    else x :: insertNatUnique a xs

/-- Canonical strictly increasing deduplicated list of natural numbers. -/
@[expose] def sortNatUnique : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNatUnique x (sortNatUnique xs)

theorem mem_insertNatUnique {a b : ℕ} {l : List ℕ} :
    b ∈ insertNatUnique a l ↔ b = a ∨ b ∈ l := by
  induction l with
  | nil => simp [insertNatUnique]
  | cons x xs ih =>
    dsimp only [insertNatUnique]
    split_ifs with hlt heq
    · simp
    · subst heq; simp
    · simp only [List.mem_cons, ih]; tauto

theorem mem_sortNatUnique {a : ℕ} {l : List ℕ} : a ∈ sortNatUnique l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortNatUnique]
  | cons x xs ih => simp [sortNatUnique, mem_insertNatUnique, ih]

theorem pairwise_lt_insertNatUnique {a : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (insertNatUnique a l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertNatUnique]
  | cons x xs ih =>
    dsimp only [insertNatUnique]
    rcases List.pairwise_cons.1 hl with ⟨hxh, hxs⟩
    split_ifs with hlt heq
    · refine List.pairwise_cons.2 ⟨?_, hl⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact hlt
      · exact lt_trans hlt (hxh y hmem)
    · exact hl
    · refine List.pairwise_cons.2 ⟨?_, ih hxs⟩
      intro y hy
      rcases mem_insertNatUnique.1 hy with rfl | hmem
      · omega
      · exact hxh y hmem

theorem pairwise_lt_sortNatUnique (l : List ℕ) : (sortNatUnique l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortNatUnique]
  | cons x xs ih => exact pairwise_lt_insertNatUnique ih

theorem nodup_sortNatUnique (l : List ℕ) : (sortNatUnique l).Nodup :=
  (pairwise_lt_sortNatUnique l).imp fun h ↦ Nat.ne_of_lt h

theorem length_insertNatUnique_le (a : ℕ) (l : List ℕ) :
    (insertNatUnique a l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertNatUnique]
  | cons x xs ih =>
    dsimp only [insertNatUnique]
    split_ifs
    · simp
    · simp
    · simp; omega

theorem length_sortNatUnique_le (l : List ℕ) : (sortNatUnique l).length ≤ l.length := by
  induction l with
  | nil => simp [sortNatUnique]
  | cons x xs ih =>
    exact (length_insertNatUnique_le x (sortNatUnique xs)).trans (Nat.add_le_add_right ih 1)

/-- Two strictly increasing lists of natural numbers with the same elements are equal. -/
theorem eq_of_pairwise_lt_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).2 (List.mem_cons_self ..)
      simp at this
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have := (hmem x).1 (List.mem_cons_self ..)
      simp at this
    | cons y ys =>
      rcases List.pairwise_cons.1 h₁ with ⟨hxh, hxs⟩
      rcases List.pairwise_cons.1 h₂ with ⟨hyh, hys⟩
      have hx_in : x ∈ y :: ys := (hmem x).1 (List.mem_cons_self ..)
      have hy_in : y ∈ x :: xs := (hmem y).2 (List.mem_cons_self ..)
      have hxy : x = y := by
        rcases List.mem_cons.1 hx_in with h1 | h1
        · exact h1
        · rcases List.mem_cons.1 hy_in with h2 | h2
          · exact h2.symm
          · have := hxh y h2; have := hyh x h1; omega
      subst hxy
      congr 1
      refine ih hxs hys fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · have h1 : a ∈ x :: ys := (hmem a).1 (List.mem_cons_of_mem x ha)
        rcases List.mem_cons.1 h1 with rfl | h2
        · exact absurd (hxh a ha) (lt_irrefl a)
        · exact h2
      · have h1 : a ∈ x :: xs := (hmem a).2 (List.mem_cons_of_mem x ha)
        rcases List.mem_cons.1 h1 with rfl | h2
        · exact absurd (hyh a ha) (lt_irrefl a)
        · exact h2

theorem sortNatUnique_eq_of_mem_iff {l₁ l₂ : List ℕ} (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    sortNatUnique l₁ = sortNatUnique l₂ :=
  eq_of_pairwise_lt_mem_iff (pairwise_lt_sortNatUnique l₁) (pairwise_lt_sortNatUnique l₂)
    fun a ↦ by rw [mem_sortNatUnique, mem_sortNatUnique]; exact h a

/-! ### Local Representation of a Routable Clustering and Lemma 4.1 Inputs -/

/-- Local port-level output of a `(c, d)`-routable clustering algorithm at a vertex `u`. -/
structure LocalClusteringOutput where
  /-- Cluster ID assigned to `u`, or `none` if `u` is unclustered. -/
  cluster : Option ℕ
  /-- For each local port `p`, list of cluster IDs whose routing tree uses incident edge `p`. -/
  treeEdgeCids : ℕ → List ℕ

/-- `out : V → LocalClusteringOutput` realizes `RC : RoutableClustering G c d` on `(G, N)` if
every vertex holds `RC.cluster u`, and on every incident port `p` to neighbor `w`,
`(out u).treeEdgeCids p` is duplicate-free, has length at most `c`, and contains `cid` iff
`cid ∈ RC.clusterIds` and `(RC.tree cid).usesEdge s(u, w)`. -/
@[expose] def RealizesRoutableClustering {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G) {c d : ℕ}
    (RC : RoutableClustering G c d) (out : V → LocalClusteringOutput) : Prop :=
  (∀ u, (out u).cluster = RC.cluster u) ∧
  (∀ u (p : Fin (G.degree u)),
    let w := ((N.port u).symm p).1
    ((out u).treeEdgeCids p.val).Nodup ∧
    ((out u).treeEdgeCids p.val).length ≤ c ∧
    ∀ cid, cid ∈ (out u).treeEdgeCids p.val ↔
      cid ∈ RC.clusterIds ∧ (RC.tree cid).usesEdge s(u, w))

/-- Local input at each vertex for **Lemma 4.1** (`approxMVC:givenclustering`): unique ID, local
matched port of maximal matching `M`, and local clustering output. -/
@[ext] structure GivenClusteringInput where
  /-- Unique `O(log n)`-bit node identifier. -/
  uid : ℕ
  /-- Local port of the incident matching edge in `M`, or `none` if unmatched. -/
  matchedPort : Option ℕ
  /-- Local `(c, d)`-routable clustering representation at this vertex. -/
  clustering : LocalClusteringOutput

/-- Construct canonical `GivenClusteringInput` from `uid`, matching `M`, and local clustering
output `clOut`. -/
@[expose] noncomputable def mkGivenClusteringInput {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (uid : V → ℕ) (M : G.Subgraph)
    (clOut : V → LocalClusteringOutput) (u : V) : GivenClusteringInput := by
  classical
  let mport : Option ℕ :=
    if h : ∃ p : Fin (G.degree u), M.Adj u ((N.port u).symm p).1 then
      some (Classical.choose h).val
    else none
  exact { uid := uid u, matchedPort := mport, clustering := clOut u }

/-- Projection of `uid` from `mkGivenClusteringInput`. -/
theorem mkGivenClusteringInput_uid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (M : G.Subgraph)
    (clOut : V → LocalClusteringOutput) (u : V) :
    (mkGivenClusteringInput N uid M clOut u).uid = uid u := rfl

/-- Projection of `matchedPort` from `mkGivenClusteringInput`. -/
theorem mkGivenClusteringInput_matchedPort {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (M : G.Subgraph)
    (clOut : V → LocalClusteringOutput) (u : V) :
    (mkGivenClusteringInput N uid M clOut u).matchedPort =
      (by
        classical
        exact if h : ∃ p : Fin (G.degree u), M.Adj u ((N.port u).symm p).1 then
            some (Classical.choose h).val
          else none) := rfl

/-- Projection of `clustering` from `mkGivenClusteringInput`. -/
theorem mkGivenClusteringInput_clustering {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (M : G.Subgraph)
    (clOut : V → LocalClusteringOutput) (u : V) :
    (mkGivenClusteringInput N uid M clOut u).clustering = clOut u := rfl

/-- `0/1` edge weight function `w(e) = 1` iff `e ∈ M.edgeSet` (as in Lemma 4.1). -/
@[expose] noncomputable def matchingEdgeWeight {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (e : Sym2 V) : ℝ := by
  classical
  exact if e ∈ M.edgeSet then 1 else 0

/-- Indicator characterization of `matchingEdgeWeight`. -/
theorem matchingEdgeWeight_eq_ite {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (e : Sym2 V) :
    matchingEdgeWeight M e = (by classical exact if e ∈ M.edgeSet then 1 else 0) := rfl

/-- `matchingEdgeWeight` is always nonnegative. -/
theorem matchingEdgeWeight_nonneg {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (e : Sym2 V) : 0 ≤ matchingEdgeWeight M e := by
  classical
  dsimp only [matchingEdgeWeight]; split_ifs <;> norm_num

/-- `matchingEdgeWeight` takes values in `{0, 1}`. -/
theorem matchingEdgeWeight_zero_or_one {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (e : Sym2 V) :
    matchingEdgeWeight M e = 0 ∨ matchingEdgeWeight M e = 1 := by
  classical
  dsimp only [matchingEdgeWeight]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Matched vertices outside all original clusters: `X = {u ∈ M.verts | cl u = none}`. -/
@[expose] noncomputable def outsideMatchedVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : G.Subgraph) (cl : V → Option ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ cl u = none ∧ u ∈ M.verts

/-- Membership characterization for `outsideMatchedVerts`. -/
theorem mem_outsideMatchedVerts_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} {cl : V → Option ℕ} {u : V} :
    u ∈ outsideMatchedVerts M cl ↔ cl u = none ∧ u ∈ M.verts := by
  classical
  simp [outsideMatchedVerts]

/-! ### 1-Hop Cluster Extension and Induced Cluster Graphs -/

/-- Set of vertices in original cluster `cid`. -/
@[expose] def origClusterSet {V : Type*} (cl : V → Option ℕ) (cid : ℕ) : Set V :=
  {u : V | cl u = some cid}

/-- Set of vertices in 1-hop extended cluster `S'_cid`: original cluster `S_cid` together with
unclustered neighbors of `S_cid`. -/
@[expose] def extClusterSet {V : Type*} (G : SimpleGraph V) (cl : V → Option ℕ) (cid : ℕ) : Set V :=
  {u : V | cl u = some cid ∨ (cl u = none ∧ ∃ w : V, G.Adj u w ∧ cl w = some cid)}

/-- Whether an edge `{u, v}` belongs to the extended cluster subgraph `G'_cid` (either both
endpoints in `S_cid`, or one in `S_cid` and the other unclustered). -/
@[expose] def extClusterEdgePred {V : Type*} (cl : V → Option ℕ) (cid : ℕ) (u v : V) : Prop :=
  (cl u = some cid ∧ (cl v = some cid ∨ cl v = none)) ∨
  (cl u = none ∧ cl v = some cid)

theorem extClusterEdgePred_symm {V : Type*} {cl : V → Option ℕ} {cid : ℕ} {u v : V}
    (h : extClusterEdgePred cl cid u v) : extClusterEdgePred cl cid v u := by
  rcases h with ⟨hu, hv | hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨hv, Or.inl hu⟩
  · exact Or.inr ⟨hv, hu⟩
  · exact Or.inl ⟨hv, Or.inr hu⟩

/-- Under 3-hop separation, an unclustered node has neighbors in at most one cluster. -/
theorem eq_of_adj_cluster_of_three_hop {V : Type*} {G : SimpleGraph V} {cl : V → Option ℕ}
    (hsep : IsHopSeparated G 3 cl) {u w₁ w₂ : V} {c₁ c₂ : ℕ}
    (h1 : G.Adj u w₁) (hc1 : cl w₁ = some c₁) (h2 : G.Adj u w₂) (hc2 : cl w₂ = some c₂) :
    c₁ = c₂ := by
  by_contra hne
  have h3 := hsep w₁ w₂ c₁ c₂ hc1 hc2 hne
  let hw : G.Walk w₁ w₂ := SimpleGraph.Walk.cons h1.symm (SimpleGraph.Walk.cons h2 .nil)
  have hed : G.edist w₁ w₂ ≤ (2 : ℕ∞) := by
    calc G.edist w₁ w₂ ≤ (hw.length : ℕ∞) := SimpleGraph.edist_le hw
      _ = (2 : ℕ∞) := by simp [hw]
  have hle : (3 : ℕ∞) ≤ (2 : ℕ∞) := h3.trans hed
  exact absurd hle (by decide)

/-- Under 3-hop separation, the extended clusters `S'_cid` are pairwise vertex-disjoint. -/
theorem extClusterSet_disjoint {V : Type*} {G : SimpleGraph V} {cl : V → Option ℕ}
    (hsep : IsHopSeparated G 3 cl) {u : V} {c₁ c₂ : ℕ}
    (h1 : u ∈ extClusterSet G cl c₁) (h2 : u ∈ extClusterSet G cl c₂) : c₁ = c₂ := by
  rcases h1 with hu1 | ⟨hun1, w₁, hadj1, hw1⟩
  · rcases h2 with hu2 | ⟨hun2, -⟩
    · exact Option.some.inj (hu1.symm.trans hu2)
    · rw [hu1] at hun2; cases hun2
  · rcases h2 with hu2 | ⟨-, w₂, hadj2, hw2⟩
    · rw [hu2] at hun1; cases hun1
    · exact eq_of_adj_cluster_of_three_hop hsep hadj1 hw1 hadj2 hw2

/-- Unique extended cluster ID of `u` (if `u ∈ S'_cid` for some `cid`). -/
@[expose] noncomputable def extClusterOf {V : Type*} (G : SimpleGraph V) (cl : V → Option ℕ)
    (u : V) : Option ℕ := by
  classical
  exact if h : ∃ cid, u ∈ extClusterSet G cl cid then some (Classical.choose h) else none

theorem extClusterOf_eq_some_iff {V : Type*} {G : SimpleGraph V} {cl : V → Option ℕ}
    (hsep : IsHopSeparated G 3 cl) {u : V} {cid : ℕ} :
    extClusterOf G cl u = some cid ↔ u ∈ extClusterSet G cl cid := by
  classical
  unfold extClusterOf
  constructor
  · intro h
    split_ifs at h with hex
    have hc : Classical.choose hex = cid := Option.some.inj h
    exact hc ▸ Classical.choose_spec hex
  · intro hmem
    have hex : ∃ c, u ∈ extClusterSet G cl c := ⟨cid, hmem⟩
    rw [dite_eq_left hex]
    exact congrArg some (extClusterSet_disjoint hsep (Classical.choose_spec hex) hmem)

/-- Active cluster IDs of `RC`: cluster IDs in `RC.clusterIds` with at least one vertex in
`S_cid`. -/
@[expose] noncomputable def activeClusterIds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c d : ℕ} (RC : RoutableClustering G c d) : Finset ℕ := by
  classical
  exact RC.clusterIds.filter fun cid ↦ ∃ v : V, RC.cluster v = some cid

/-- There are at most `Fintype.card V` active clusters (each owns a disjoint vertex in `V`). -/
theorem card_activeClusterIds_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c d : ℕ} (RC : RoutableClustering G c d) :
    (activeClusterIds RC).card ≤ Fintype.card V := by
  classical
  rcases Finset.eq_empty_or_nonempty (activeClusterIds RC) with hemp | ⟨cid0, hcid0⟩
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨v0, _⟩ := (Finset.mem_filter.1 hcid0).2
    let g : ℕ → V := fun cid ↦
      if h : ∃ v : V, RC.cluster v = some cid then Classical.choose h else v0
    have hginj : Set.InjOn g (activeClusterIds RC : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 : ∃ v : V, RC.cluster v = some c₁ := (Finset.mem_filter.1 (Finset.mem_coe.1 hc₁)).2
      have h2 : ∃ v : V, RC.cluster v = some c₂ := (Finset.mem_filter.1 (Finset.mem_coe.1 hc₂)).2
      dsimp only [g] at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hv1 := Classical.choose_spec h1
      have hv2 := Classical.choose_spec h2
      rw [heq] at hv1
      exact Option.some.inj (hv1.symm.trans hv2)
    calc (activeClusterIds RC).card
        ≤ (Finset.univ : Finset V).card :=
          Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hginj
      _ = Fintype.card V := Finset.card_univ

/-- Vertex subtype `V_cid` of cluster graph `G_cid`: routing tree nodes `T_cid` plus extended
cluster nodes `S'_cid`. -/
@[expose] def ClusterVert {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c d : ℕ} (RC : RoutableClustering G c d) (cid : ℕ) : Type _ :=
  {u : V // u ∈ (RC.tree cid).nodes ∨ u ∈ extClusterSet G RC.cluster cid}

/-- Finite instance on `ClusterVert RC cid`. -/
noncomputable instance instFintypeClusterVert {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c d : ℕ} (RC : RoutableClustering G c d) (cid : ℕ) :
    Fintype (ClusterVert RC cid) := by
  classical exact Subtype.fintype _

theorem card_clusterVert_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c d : ℕ} (RC : RoutableClustering G c d) (cid : ℕ) :
    Fintype.card (ClusterVert RC cid) ≤ Fintype.card V :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Cluster graph `G_cid` on `ClusterVert RC cid`: edges of `G` that belong to routing tree
`RC.tree cid` or to the extended cluster subgraph `G'_cid`. -/
@[expose] def clusterGraph {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c d : ℕ} (RC : RoutableClustering G c d) (cid : ℕ) :
    SimpleGraph (ClusterVert RC cid) where
  Adj u v :=
    G.Adj u.1 v.1 ∧
      ((RC.tree cid).usesEdge s(u.1, v.1) ∨ extClusterEdgePred RC.cluster cid u.1 v.1)
  symm := ⟨fun _ _ ⟨hadj, h⟩ ↦
    ⟨hadj.symm, h.elim (fun ht ↦ Or.inl (by rwa [Sym2.eq_swap]))
      (fun he ↦ Or.inr (extClusterEdgePred_symm he))⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u.1 hadj⟩

/-- `LocallyFinite` instance on `clusterGraph RC cid`. -/
noncomputable instance instLocallyFiniteClusterGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c d : ℕ} (RC : RoutableClustering G c d) (cid : ℕ) :
    (clusterGraph RC cid).LocallyFinite := by
  classical intro u; exact Fintype.ofFinite _

/-- Subgraph `G'_cid` of `clusterGraph RC cid` consisting of extended cluster vertices `S'_cid`
and all edges of `G` with one endpoint in `S_cid` and the other in `S_cid` or unclustered. -/
@[expose] def clusterSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c d : ℕ} (RC : RoutableClustering G c d) (cid : ℕ) :
    (clusterGraph RC cid).Subgraph where
  verts := {u : ClusterVert RC cid | u.1 ∈ extClusterSet G RC.cluster cid}
  Adj u v := G.Adj u.1 v.1 ∧ extClusterEdgePred RC.cluster cid u.1 v.1
  adj_sub := fun ⟨hadj, he⟩ ↦ ⟨hadj, Or.inr he⟩
  edge_vert := fun {u v} ⟨hadj, he⟩ ↦ by
    rcases he with ⟨hu, _⟩ | ⟨hu, hv⟩
    · exact Or.inl hu
    · exact Or.inr ⟨hu, v.1, hadj, hv⟩
  symm := ⟨fun _ _ ⟨hadj, he⟩ ↦ ⟨hadj.symm, extClusterEdgePred_symm he⟩⟩

/-- Every cluster graph `clusterGraph RC cid` is bipartite whenever `G` is bipartite. -/
theorem clusterGraph_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c d : ℕ} (RC : RoutableClustering G c d) (cid : ℕ) (hbip : G.IsBipartite) :
    (clusterGraph RC cid).IsBipartite := by
  obtain ⟨col⟩ := hbip
  exact ⟨SimpleGraph.Coloring.mk (fun u ↦ col u.1) fun {u v} huv ↦ col.valid huv.1⟩

/-- Every vertex in `ClusterVert RC cid` has a walk in `clusterGraph RC cid` to the tree root of
length at most `d + 1`. -/
private theorem clusterGraph_exists_walk_to_root {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c d : ℕ} (RC : RoutableClustering G c d) {cid : ℕ}
    (hcid : cid ∈ activeClusterIds RC) (u : ClusterVert RC cid) :
    ∃ (hr : (RC.tree cid).root ∈ (RC.tree cid).nodes)
      (p : (clusterGraph RC cid).Walk u ⟨(RC.tree cid).root, Or.inl hr⟩),
      p.length ≤ d + 1 := by
  have hcid_in : cid ∈ RC.clusterIds := (Finset.mem_filter.1 hcid).1
  obtain ⟨v0, hv0⟩ := (Finset.mem_filter.1 hcid).2
  have hne : (RC.tree cid).nodes.Nonempty := ⟨v0, RC.subset_tree v0 cid hv0⟩
  have hroot : (RC.tree cid).root ∈ (RC.tree cid).nodes := (RC.tree cid).root_mem hne
  let rVert : ClusterVert RC cid := ⟨(RC.tree cid).root, Or.inl hroot⟩
  -- First prove every tree vertex `v ∈ (RC.tree cid).nodes` has a walk of length `depth v ≤ d`.
  have htree_walk : ∀ (k : ℕ) (v : V) (hv : v ∈ (RC.tree cid).nodes),
      (RC.tree cid).depth v = k →
      ∃ p : (clusterGraph RC cid).Walk ⟨v, Or.inl hv⟩ rVert, p.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro v hv hdep
      by_cases hvr : v = (RC.tree cid).root
      · subst hvr; exact ⟨.nil, le_rfl⟩
      · obtain ⟨p, _, _, _, hdp⟩ := (RC.tree cid).parent_spec v hv hvr
        omega
    | succ k ih =>
      intro v hv hdep
      have hvr : v ≠ (RC.tree cid).root := fun h ↦ by
        rw [h, (RC.tree cid).depth_root] at hdep; omega
      obtain ⟨par, hpar_mem, hpar_eq, hadj, hdp⟩ := (RC.tree cid).parent_spec v hv hvr
      obtain ⟨pw, hpw_len⟩ := ih par hpar_mem (by omega)
      let vVert : ClusterVert RC cid := ⟨v, Or.inl hv⟩
      let parVert : ClusterVert RC cid := ⟨par, Or.inl hpar_mem⟩
      have hadj_c : (clusterGraph RC cid).Adj vVert parVert :=
        ⟨hadj, Or.inl ⟨v, par, rfl, hv, hpar_mem, Or.inl hpar_eq⟩⟩
      exact ⟨SimpleGraph.Walk.cons hadj_c pw, by
        have hlen : (SimpleGraph.Walk.cons hadj_c pw).length = pw.length + 1 := rfl
        omega⟩
  refine ⟨hroot, ?_⟩
  rcases u with ⟨u, hu_tree | hu_ext⟩
  · obtain ⟨p, hp⟩ := htree_walk ((RC.tree cid).depth u) u hu_tree rfl
    have hle : (RC.tree cid).depth u ≤ d := RC.height_le cid hcid_in u hu_tree
    exact ⟨p, hp.trans (by omega)⟩
  · rcases hu_ext with hu_orig | ⟨hu_none, w, hadj, hw_orig⟩
    · have hu_t : u ∈ (RC.tree cid).nodes := RC.subset_tree u cid hu_orig
      obtain ⟨p, hp⟩ := htree_walk ((RC.tree cid).depth u) u hu_t rfl
      have hle : (RC.tree cid).depth u ≤ d := RC.height_le cid hcid_in u hu_t
      exact ⟨p, hp.trans (by omega)⟩
    · have hw_t : w ∈ (RC.tree cid).nodes := RC.subset_tree w cid hw_orig
      obtain ⟨p, hp⟩ := htree_walk ((RC.tree cid).depth w) w hw_t rfl
      have hle : (RC.tree cid).depth w ≤ d := RC.height_le cid hcid_in w hw_t
      have hu_ext' : u ∈ extClusterSet G RC.cluster cid := Or.inr ⟨hu_none, w, hadj, hw_orig⟩
      let uVert : ClusterVert RC cid := ⟨u, Or.inr hu_ext'⟩
      let wVert : ClusterVert RC cid := ⟨w, Or.inl hw_t⟩
      have hadj_c : (clusterGraph RC cid).Adj uVert wVert :=
        ⟨hadj, Or.inr (Or.inr ⟨hu_none, hw_orig⟩)⟩
      exact ⟨SimpleGraph.Walk.cons hadj_c p, by
        have hlen : (SimpleGraph.Walk.cons hadj_c p).length = p.length + 1 := rfl
        omega⟩

/-- Every active cluster graph `clusterGraph RC cid` is connected. -/
theorem clusterGraph_connected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c d : ℕ} (RC : RoutableClustering G c d) {cid : ℕ} (hcid : cid ∈ activeClusterIds RC) :
    (clusterGraph RC cid).Connected := by
  obtain ⟨v0, hv0⟩ := (Finset.mem_filter.1 hcid).2
  have hne : Nonempty (ClusterVert RC cid) := ⟨⟨v0, Or.inl (RC.subset_tree v0 cid hv0)⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨hr, pu, _⟩ := clusterGraph_exists_walk_to_root RC hcid u
  obtain ⟨_, pv, _⟩ := clusterGraph_exists_walk_to_root RC hcid v
  exact ⟨pu.append pv.reverse⟩

/-- Every active cluster graph `clusterGraph RC cid` has diameter at most `2 * (d + 1)`. -/
theorem clusterGraph_diam_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c d : ℕ} (RC : RoutableClustering G c d) {cid : ℕ} (hcid : cid ∈ activeClusterIds RC) :
    (clusterGraph RC cid).diam ≤ 2 * (d + 1) := by
  rw [SimpleGraph.diam]
  refine ENat.toNat_le_of_le_natCast ?_
  rw [SimpleGraph.ediam, iSup_le_iff]
  intro u
  rw [SimpleGraph.eccent, iSup_le_iff]
  intro v
  obtain ⟨hr, pu, hpu⟩ := clusterGraph_exists_walk_to_root RC hcid u
  obtain ⟨_, pv, hpv⟩ := clusterGraph_exists_walk_to_root RC hcid v
  let hwalk := pu.append pv.reverse
  calc (clusterGraph RC cid).edist u v
      ≤ (hwalk.length : ℕ∞) := SimpleGraph.edist_le hwalk
    _ = ((pu.length + pv.length : ℕ) : ℕ∞) := by
        exact congrArg (Nat.cast : ℕ → ℕ∞)
          ((SimpleGraph.Walk.length_append pu pv.reverse).trans
            (congrArg (pu.length + ·) (SimpleGraph.Walk.length_reverse pv)))
    _ ≤ ((2 * (d + 1) : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : pu.length + pv.length ≤ 2 * (d + 1))

/-! ### Combinatorial Bounds for Lemma 4.1 -/

/-- Sum of optimal vertex-cover sizes across all active extended cluster subgraphs is at most
`optMVC G`, because the extended clusters `S'_cid` are pairwise vertex-disjoint. -/
theorem clusterSubgraph_optMVC_sum_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c d : ℕ} (RC : RoutableClustering G c d)
    (hsep : IsHopSeparated G 3 RC.cluster) :
    ∑ cid ∈ activeClusterIds RC, optMVC (clusterSubgraph RC cid).spanningCoe ≤ optMVC G := by
  classical
  obtain ⟨Cstar, hCstar_vc, hCstar_card⟩ := exists_isVertexCover_card_eq_optMVC G
  -- Restrict `Cstar` to `S'_cid` for each cluster `cid`.
  let Cpart (cid : ℕ) : Finset V := Cstar.filter fun u ↦ u ∈ extClusterSet G RC.cluster cid
  have hopt_le : ∀ cid ∈ activeClusterIds RC,
      optMVC (clusterSubgraph RC cid).spanningCoe ≤ (Cpart cid).card := by
    intro cid _
    let Cs : Finset (ClusterVert RC cid) :=
      Finset.univ.filter fun u ↦ u.1 ∈ Cpart cid
    have hCs_vc : (clusterSubgraph RC cid).spanningCoe.IsVertexCover (Cs : Set _) := by
      intro u v huv
      have hu_ext : u.1 ∈ extClusterSet G RC.cluster cid := (clusterSubgraph RC cid).edge_vert huv
      have hv_ext : v.1 ∈ extClusterSet G RC.cluster cid :=
        (clusterSubgraph RC cid).edge_vert huv.symm
      rcases hCstar_vc huv.1 with hu | hv
      · left
        exact Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨hu, hu_ext⟩⟩)
      · right
        exact Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨hv, hv_ext⟩⟩)
    have hcard_le : Cs.card ≤ (Cpart cid).card := by
      have hinj : Set.InjOn Subtype.val (Cs : Set (ClusterVert RC cid)) :=
        fun _ _ _ _ h ↦ Subtype.ext h
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun u hu ↦ (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2) hinj
    exact (optMVC_le_card_of_isVertexCover hCs_vc).trans hcard_le
  have hdisj : Set.PairwiseDisjoint (activeClusterIds RC : Set ℕ) Cpart := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Cpart c₁) (Cpart c₂)
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hne (extClusterSet_disjoint hsep (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)
  have hsub : (activeClusterIds RC).biUnion Cpart ⊆ Cstar := by
    intro u hu
    obtain ⟨cid, _, hmem⟩ := Finset.mem_biUnion.1 hu
    exact (Finset.mem_filter.1 hmem).1
  calc ∑ cid ∈ activeClusterIds RC, optMVC (clusterSubgraph RC cid).spanningCoe
      ≤ ∑ cid ∈ activeClusterIds RC, (Cpart cid).card := Finset.sum_le_sum hopt_le
    _ = ((activeClusterIds RC).biUnion Cpart).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Cstar.card := Finset.card_le_card hsub
    _ = optMVC G := hCstar_card

/-- If `RC.cluster` is `(1 - η)`-dense with respect to `matchingEdgeWeight M`, then the set `X`
of matched vertices outside clusters satisfies `|X| ≤ 2 * η * optMVC G`. -/
theorem outsideMatched_card_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : G.Subgraph} (hM : M.IsMatching) {cl : V → Option ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hdense : IsLambdaDense G (matchingEdgeWeight M) (1 - η) cl) :
    ((outsideMatchedVerts M cl).card : ℝ) ≤ 2 * η * (optMVC G : ℝ) := by
  classical
  let _ := SimpleGraph.instFintypeEdgeSet M
  let w := matchingEdgeWeight M
  let E_M : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e ∈ M.edgeSet
  let E_in : Finset (Sym2 V) := E_M.filter fun e ↦ ∀ v ∈ e, (cl v).isSome
  let E_out : Finset (Sym2 V) := E_M.filter fun e ↦ ¬ ∀ v ∈ e, (cl v).isSome
  have hEM_eq : E_M = M.edgeFinset := by
    ext e
    simp only [E_M, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.Subgraph.mem_edgeFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨M.edgeSet_subset h, h⟩⟩
  have hW_tot : totalEdgeWeight G w = (E_M.card : ℝ) := by
    rw [totalEdgeWeight_eq_sum]
    have h1 : (E_M.card : ℝ) = ∑ e ∈ G.edgeFinset, if e ∈ M.edgeSet then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rfl
  have hW_cl : clusteredEdgeWeight G w cl = (E_in.card : ℝ) := by
    rw [clusteredEdgeWeight_eq_sum]
    have hset : (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, (cl v).isSome)).filter
        (fun e ↦ e ∈ M.edgeSet) = E_in := by
      ext e
      simp only [E_in, E_M, Finset.mem_filter]
      tauto
    have h1 : (E_in.card : ℝ) =
        ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, (cl v).isSome),
          if e ∈ M.edgeSet then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rfl
  have hpart : E_in.card + E_out.card = E_M.card :=
    Finset.card_filter_add_card_filter_not _
  -- Every vertex `u ∈ outsideMatchedVerts M cl` has a unique matching edge in `E_out`, and each
  -- edge in `E_out` has at most 2 endpoints, so `|X| ≤ 2 * |E_out|`.
  have hX_le : (outsideMatchedVerts M cl).card ≤ 2 * E_out.card := by
    have hpartner : ∀ u ∈ outsideMatchedVerts M cl, ∃ v : V, M.Adj u v := fun u hu ↦ by
      obtain ⟨v, hv, _⟩ := hM (Finset.mem_filter.1 hu).2.2
      exact ⟨v, hv⟩
    let edgeOf (u : V) : Option (Sym2 V) :=
      if h : ∃ v : V, M.Adj u v then some s(u, Classical.choose h) else none
    have hmem_Eout : ∀ u ∈ outsideMatchedVerts M cl,
        ∃ e ∈ E_out, edgeOf u = some e ∧ u ∈ e := by
      intro u hu
      have hcl_u : cl u = none := (Finset.mem_filter.1 hu).2.1
      have hex : ∃ v : V, M.Adj u v := hpartner u hu
      let v := Classical.choose hex
      have huv : M.Adj u v := Classical.choose_spec hex
      have heM : s(u, v) ∈ E_M :=
        Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (M.adj_sub huv), huv⟩
      refine ⟨s(u, v), Finset.mem_filter.2 ⟨heM, fun hall ↦ ?_⟩,
        by dsimp only [edgeOf]; rw [dite_eq_left hex], Sym2.mem_mk_left u v⟩
      have := hall u (Sym2.mem_mk_left u v)
      rw [hcl_u] at this; cases this
    have hfib : ∀ e ∈ E_out,
        ((outsideMatchedVerts M cl).filter fun u ↦ edgeOf u = some e).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        have hsub : ((outsideMatchedVerts M cl).filter fun u ↦ edgeOf u = some s(a, b)) ⊆
            {a, b} := by
          intro u hu
          have hmem_u := (Finset.mem_filter.1 hu).1
          have heq_u := (Finset.mem_filter.1 hu).2
          obtain ⟨e', _, he', hue'⟩ := hmem_Eout u hmem_u
          rw [heq_u] at he'
          have : e' = s(a, b) := Option.some.inj he'.symm
          rw [this] at hue'
          rcases Sym2.mem_iff.1 hue' with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    calc (outsideMatchedVerts M cl).card
        = ∑ e ∈ E_out, ((outsideMatchedVerts M cl).filter fun u ↦ edgeOf u = some e).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext u
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            refine ⟨fun hu ↦ ?_, fun ⟨_, _, hu, _⟩ ↦ hu⟩
            obtain ⟨e, he, heo, _⟩ := hmem_Eout u hu
            exact ⟨e, he, hu, heo⟩
          · intro e₁ _ e₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro u h1 h2
            have := ((Finset.mem_filter.1 h1).2).symm.trans (Finset.mem_filter.1 h2).2
            exact hne (Option.some.inj this)
      _ ≤ ∑ _e ∈ E_out, 2 := Finset.sum_le_sum hfib
      _ = 2 * E_out.card := by simp [Nat.mul_comm]
  have hdense_R : (1 - η) * (E_M.card : ℝ) ≤ (E_in.card : ℝ) := by
    have h := (isLambdaDense_iff G w (1 - η) cl).1 hdense
    rwa [hW_tot, hW_cl] at h
  have hEout_le : (E_out.card : ℝ) ≤ η * (E_M.card : ℝ) := by
    have hpart_R : (E_in.card : ℝ) + (E_out.card : ℝ) = (E_M.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hM_opt : (E_M.card : ℝ) ≤ (optMVC G : ℝ) := by
    rw [hEM_eq]
    exact_mod_cast card_matching_le_optMVC hM
  have hX_R : ((outsideMatchedVerts M cl).card : ℝ) ≤ 2 * (E_out.card : ℝ) := by
    exact_mod_cast hX_le
  nlinarith

/-- Combinatorial core of Lemma 4.1: combining `X = outsideMatchedVerts M RC.cluster` with per-
cluster vertex covers `C_cid` of `clusterSubgraph RC cid` always gives a valid vertex cover of `G`;
and if each active cluster's cover is `(1 + ψ)`-approximate (`0 ≤ ψ`), then
`|C| ≤ |X| + (1 + ψ) * optMVC G`. -/
theorem givenClustering_cover_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c d : ℕ} (RC : RoutableClustering G c d)
    (hsep : IsHopSeparated G 3 RC.cluster) {M : G.Subgraph} (hM : IsMaximalMatching G M)
    (clusterCover : ∀ cid, ClusterVert RC cid → Bool)
    (hvc : ∀ cid ∈ activeClusterIds RC,
      let C_cid : Finset (ClusterVert RC cid) :=
        Finset.univ.filter fun u ↦ clusterCover cid u = true
      (clusterSubgraph RC cid).spanningCoe.IsVertexCover (C_cid : Set _) ∧
        ∀ u ∈ C_cid, u ∈ (clusterSubgraph RC cid).verts) :
    let out : V → Bool := by
      classical
      exact fun u ↦
        decide (u ∈ outsideMatchedVerts M RC.cluster) ||
          match extClusterOf G RC.cluster u with
          | some cid =>
              if h : u ∈ extClusterSet G RC.cluster cid then
                clusterCover cid ⟨u, Or.inr h⟩
              else false
          | none => false
    let C : Finset V := Finset.univ.filter fun u ↦ out u = true
    G.IsVertexCover (C : Set V) ∧
    ∀ {ψ : ℝ}, 0 ≤ ψ → (∀ cid ∈ activeClusterIds RC,
      IsApproxMVC (clusterSubgraph RC cid).spanningCoe (1 + ψ)
        (Finset.univ.filter fun u ↦ clusterCover cid u = true)) →
      (C.card : ℝ) ≤ ((outsideMatchedVerts M RC.cluster).card : ℝ) +
        (1 + ψ) * (optMVC G : ℝ) := by
  classical
  intro out C
  have hout_of_cid : ∀ (cid : ℕ) (u : ClusterVert RC cid),
      u ∈ (clusterSubgraph RC cid).verts → clusterCover cid u = true → out u.1 = true := by
    intro cid u hu hcov
    have hu' : u.1 ∈ extClusterSet G RC.cluster cid := hu
    have hext : extClusterOf G RC.cluster u.1 = some cid :=
      (extClusterOf_eq_some_iff hsep).2 hu'
    dsimp only [out]
    rw [hext]
    dsimp only
    rw [dite_eq_left hu']
    have hcov' : clusterCover cid ⟨u.1, Or.inr hu'⟩ = true := by
      have heq : (⟨u.1, Or.inr hu'⟩ : ClusterVert RC cid) = u := Subtype.ext rfl
      rwa [heq]
    simp [hcov']
  constructor
  · -- Validity: every edge `G.Adj u v` is covered by `C`.
    intro u v huv
    cases hcu : RC.cluster u with
    | none =>
      cases hcv : RC.cluster v with
      | none =>
        rcases hM.2 u v huv with huM | hvM
        · left
          have huX : u ∈ outsideMatchedVerts M RC.cluster :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hcu, huM⟩
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [out, huX]⟩)
        · right
          have hvX : v ∈ outsideMatchedVerts M RC.cluster :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hcv, hvM⟩
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [out, hvX]⟩)
      | some cid =>
        have hcid_act : cid ∈ activeClusterIds RC :=
          Finset.mem_filter.2 ⟨RC.mem_clusterIds v cid hcv, v, hcv⟩
        have hu_ext : u ∈ extClusterSet G RC.cluster cid := Or.inr ⟨hcu, v, huv, hcv⟩
        have hv_ext : v ∈ extClusterSet G RC.cluster cid := Or.inl hcv
        let u' : ClusterVert RC cid := ⟨u, Or.inr hu_ext⟩
        let v' : ClusterVert RC cid := ⟨v, Or.inr hv_ext⟩
        have hadj' : (clusterSubgraph RC cid).spanningCoe.Adj u' v' := ⟨huv, Or.inr ⟨hcu, hcv⟩⟩
        rcases (hvc cid hcid_act).1 hadj' with h1 | h2
        · left
          have hc1 : clusterCover cid u' = true := (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
          exact Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, hout_of_cid cid u' hu_ext hc1⟩)
        · right
          have hc2 : clusterCover cid v' = true := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
          exact Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, hout_of_cid cid v' hv_ext hc2⟩)
    | some cid =>
      have hcid_act : cid ∈ activeClusterIds RC :=
        Finset.mem_filter.2 ⟨RC.mem_clusterIds u cid hcu, u, hcu⟩
      have hcv_cases : RC.cluster v = some cid ∨ RC.cluster v = none := by
        cases hcv : RC.cluster v with
        | none => exact Or.inr rfl
        | some cid' =>
          have hsep2 : IsHopSeparated G 2 RC.cluster := fun x y a b hx hy hne ↦
            le_trans (by decide : (2 : ℕ∞) ≤ 3) (hsep x y a b hx hy hne)
          exact Or.inl (congrArg some (eq_of_adj_of_isHopSeparated_two hsep2 huv hcu hcv).symm)
      have hu_ext : u ∈ extClusterSet G RC.cluster cid := Or.inl hcu
      have hv_ext : v ∈ extClusterSet G RC.cluster cid :=
        hcv_cases.elim Or.inl fun hvn ↦ Or.inr ⟨hvn, u, huv.symm, hcu⟩
      let u' : ClusterVert RC cid := ⟨u, Or.inr hu_ext⟩
      let v' : ClusterVert RC cid := ⟨v, Or.inr hv_ext⟩
      have hadj' : (clusterSubgraph RC cid).spanningCoe.Adj u' v' :=
        ⟨huv, Or.inl ⟨hcu, hcv_cases⟩⟩
      rcases (hvc cid hcid_act).1 hadj' with h1 | h2
      · left
        have hc1 : clusterCover cid u' = true := (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
        exact Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, hout_of_cid cid u' hu_ext hc1⟩)
      · right
        have hc2 : clusterCover cid v' = true := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
        exact Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, hout_of_cid cid v' hv_ext hc2⟩)
  · -- Cardinality bound.
    intro ψ hψ happrox
    let Y_cid (cid : ℕ) : Finset V :=
      (Finset.univ.filter fun u : ClusterVert RC cid ↦ clusterCover cid u = true).image Subtype.val
    have hC_sub : C ⊆ outsideMatchedVerts M RC.cluster ∪ (activeClusterIds RC).biUnion Y_cid := by
      intro u hu
      have hout_u : out u = true := (Finset.mem_filter.1 hu).2
      dsimp only [out] at hout_u
      rcases Bool.or_eq_true_iff.1 hout_u with hX | hY
      · exact Finset.mem_union_left _ (of_decide_eq_true hX)
      · refine Finset.mem_union_right _ ?_
        cases hext : extClusterOf G RC.cluster u with
        | none => rw [hext] at hY; cases hY
        | some cid =>
          rw [hext] at hY
          dsimp only at hY
          have hu_ext : u ∈ extClusterSet G RC.cluster cid :=
            (extClusterOf_eq_some_iff hsep).1 hext
          rw [dite_eq_left hu_ext] at hY
          have hcid_act : cid ∈ activeClusterIds RC := by
            rcases hu_ext with hu_orig | ⟨_, w, _, hw_orig⟩
            · exact Finset.mem_filter.2 ⟨RC.mem_clusterIds u cid hu_orig, u, hu_orig⟩
            · exact Finset.mem_filter.2 ⟨RC.mem_clusterIds w cid hw_orig, w, hw_orig⟩
          refine Finset.mem_biUnion.2 ⟨cid, hcid_act, ?_⟩
          let uV : ClusterVert RC cid := ⟨u, Or.inr hu_ext⟩
          exact Finset.mem_image.2 ⟨uV, (@Finset.mem_filter _ _
            (fun a : ClusterVert RC cid ↦ instDecidableEqBool (clusterCover cid a) true) _ _).2
            ⟨Finset.mem_univ uV, hY⟩, rfl⟩
    have hcard_nat : C.card ≤ (outsideMatchedVerts M RC.cluster).card +
        ∑ cid ∈ activeClusterIds RC,
          (Finset.univ.filter fun u : ClusterVert RC cid ↦ clusterCover cid u = true).card := by
      calc C.card
          ≤ (outsideMatchedVerts M RC.cluster ∪ (activeClusterIds RC).biUnion Y_cid).card :=
            Finset.card_le_card hC_sub
        _ ≤ (outsideMatchedVerts M RC.cluster).card + ((activeClusterIds RC).biUnion Y_cid).card :=
            Finset.card_union_le _ _
        _ ≤ (outsideMatchedVerts M RC.cluster).card +
              ∑ cid ∈ activeClusterIds RC, (Y_cid cid).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ (outsideMatchedVerts M RC.cluster).card +
              ∑ cid ∈ activeClusterIds RC,
                (Finset.univ.filter fun u : ClusterVert RC cid ↦ clusterCover cid u = true).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le) _
    have hcard_R : (C.card : ℝ) ≤ ((outsideMatchedVerts M RC.cluster).card : ℝ) +
        ∑ cid ∈ activeClusterIds RC,
          ((Finset.univ.filter fun u : ClusterVert RC cid ↦
            clusterCover cid u = true).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hsum_R : (∑ cid ∈ activeClusterIds RC,
          ((Finset.univ.filter fun u : ClusterVert RC cid ↦
            clusterCover cid u = true).card : ℝ)) ≤
        (1 + ψ) * (optMVC G : ℝ) := by
      calc ∑ cid ∈ activeClusterIds RC,
            ((Finset.univ.filter fun u : ClusterVert RC cid ↦
              clusterCover cid u = true).card : ℝ)
          ≤ ∑ cid ∈ activeClusterIds RC,
              (1 + ψ) * (optMVC (clusterSubgraph RC cid).spanningCoe : ℝ) :=
            Finset.sum_le_sum fun cid hcid ↦ (happrox cid hcid).2
        _ = (1 + ψ) * ∑ cid ∈ activeClusterIds RC,
              (optMVC (clusterSubgraph RC cid).spanningCoe : ℝ) := (Finset.mul_sum ..).symm
        _ ≤ (1 + ψ) * (optMVC G : ℝ) := by
            have h1 : (∑ cid ∈ activeClusterIds RC,
                (optMVC (clusterSubgraph RC cid).spanningCoe : ℝ)) ≤ (optMVC G : ℝ) := by
              exact_mod_cast clusterSubgraph_optMVC_sum_le RC hsep
            exact mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith

/-! ### Induced Cluster Port Numbering and 1-Round `prepClusterProtocol` -/

/-- Local prepared cluster state at each vertex `u` after 1 round of `prepClusterProtocol`. -/
structure PrepClusterData where
  /-- Node unique ID. -/
  uid : ℕ
  /-- Physical degree of this vertex in `G`. -/
  deg : ℕ
  /-- Whether `u ∈ X` (matched in `M` and outside all original clusters). -/
  inX : Bool
  /-- Extended cluster ID `extClusterOf G RC.cluster u`. -/
  extCluster : Option ℕ
  /-- For each physical port `p`, the unique cluster ID `cid` for which edge `p` is in `G'_cid`
  (or `none`). -/
  extEdgeCid : ℕ → Option ℕ
  /-- For each physical port `p`, the canonical sorted deduplicated list of cluster IDs whose
  cluster graph `G_cid` uses edge `p` (length `≤ c + 1`, identical at both endpoints). -/
  edgeCids : ℕ → List ℕ
  /-- Canonical sorted deduplicated list of all cluster IDs in which `u` participates (`extCluster`
  and every `cid ∈ edgeCids p` for `p < deg`). -/
  myCids : List ℕ

/-- Local physical ports at vertex `u` belonging to cluster graph `G_cid`, in ascending port
order. -/
@[expose] def cidPhysPorts (d : PrepClusterData) (cid : ℕ) : List (Fin d.deg) :=
  (List.finRange d.deg).filter fun p ↦ cid ∈ d.edgeCids p.val

/-- Local cluster-graph degree `G_cid.degree u` computed from `PrepClusterData`. -/
@[expose] def cidLocalDeg (d : PrepClusterData) (cid : ℕ) : ℕ :=
  (cidPhysPorts d cid).length

/-- Local `LocalSubgraphInput` for cluster `cid` computed from `PrepClusterData`. -/
@[expose] def cidLocalSubInput (d : PrepClusterData) (cid : ℕ) : LocalSubgraphInput :=
  let ports := cidPhysPorts d cid
  { uid := d.uid
    inV' := d.extCluster == some cid
    edgeInE' := fun q ↦
      if h : q < ports.length then d.extEdgeCid (ports[q]).val == some cid else false }

/-- Local port index `q < cidLocalDeg d cid` corresponding to physical port `p`, or `none`. -/
@[expose] def cidPortRank (d : PrepClusterData) (cid : ℕ) (p : Fin d.deg) : Option ℕ :=
  (cidPhysPorts d cid).idxOf? p

/-- Explicit list-index expression for `cidPortRank`. -/
theorem cidPortRank_eq_idxOf? (d : PrepClusterData) (cid : ℕ) (p : Fin d.deg) :
    cidPortRank d cid p = (cidPhysPorts d cid).idxOf? p := rfl

/-- Check `(n + 2) ^ c_id + 1 ≤ 2 ^ (diameterApproxBandwidth n c_id)`. -/
theorem prepCluster_id_fit (n c_id : ℕ) :
    (n + 2) ^ c_id + 1 ≤ 2 ^ diameterApproxBandwidth n c_id := by
  change (n + 2) ^ c_id + 1 ≤ 2 ^ ((c_id + 4) * Nat.clog 2 (n + 2))
  set b := Nat.clog 2 (n + 2)
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have h1 : (n + 2) ^ c_id ≤ 2 ^ (c_id * b) := pow_le_two_pow_mul_clog n c_id
  have h2 : 2 ≤ 2 ^ (4 * b) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (4 * b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ ((c_id + 4) * b) = 2 ^ (c_id * b) * 2 ^ (4 * b) := by
    rw [Nat.add_mul, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (c_id * b) := Nat.one_le_two_pow
  rw [h3]
  nlinarith

/-- Encode `Option ℕ` cluster ID (`none ↦ 0`, `some cid ↦ cid + 1`) into `Fin (2 ^ B)`. -/
@[expose] def encodeOptCid (B : ℕ) (opt : Option ℕ) : Fin (2 ^ B) :=
  match opt with
  | none => ⟨0, Nat.two_pow_pos B⟩
  | some cid => if h : cid + 1 < 2 ^ B then ⟨cid + 1, h⟩ else ⟨0, Nat.two_pow_pos B⟩

/-- Decode `Fin (2 ^ B)` back to `Option ℕ` (`0 ↦ none`, `m + 1 ↦ some m`). -/
@[expose] def decodeOptCid {B : ℕ} (m : Fin (2 ^ B)) : Option ℕ :=
  if m.val = 0 then none else some (m.val - 1)

theorem decode_encodeOptCid {B : ℕ} {opt : Option ℕ}
    (hfit : ∀ cid, opt = some cid → cid + 1 < 2 ^ B) :
    decodeOptCid (encodeOptCid B opt) = opt := by
  cases opt with
  | none => simp [encodeOptCid, decodeOptCid]
  | some cid =>
    have hlt := hfit cid rfl
    simp [encodeOptCid, decodeOptCid, dite_eq_left hlt]

/-- Local post-round-0 computation of `PrepClusterData` from own input and decoded neighbor
cluster IDs. -/
private def mkPrepClusterData (deg : ℕ) (x : GivenClusteringInput)
    (nbrCl : Fin deg → Option ℕ) : PrepClusterData :=
  let myCl := x.clustering.cluster
  let extCl : Option ℕ :=
    match myCl with
    | some cid => some cid
    | none =>
        match (List.finRange deg).find? fun p ↦ (nbrCl p).isSome with
        | some p => nbrCl p
        | none => none
  let extEdge : ℕ → Option ℕ := fun p ↦
    if hp : p < deg then
      match myCl, nbrCl ⟨p, hp⟩ with
      | some c₁, some c₂ => if c₁ = c₂ then some c₁ else none
      | some c₁, none => some c₁
      | none, some c₂ => some c₂
      | none, none => none
    else none
  let eCids : ℕ → List ℕ := fun p ↦
    if p < deg then
      sortNatUnique (x.clustering.treeEdgeCids p ++
        match extEdge p with | some cid => [cid] | none => [])
    else []
  let allPortCids : List ℕ :=
    (List.finRange deg).flatMap fun p ↦ eCids p.val
  let mCids : List ℕ :=
    sortNatUnique ((match extCl with | some cid => [cid] | none => []) ++ allPortCids)
  { uid := x.uid, deg := deg, inX := myCl.isNone && x.matchedPort.isSome,
    extCluster := extCl, extEdgeCid := extEdge, edgeCids := eCids, myCids := mCids }

/-- 1-round `B`-bit `CONGEST` protocol computing `PrepClusterData` at every vertex from
`GivenClusteringInput`. -/
def prepClusterProtocol (B : ℕ) :
    CongestProtocol B GivenClusteringInput (GivenClusteringInput × PrepClusterData)
      PrepClusterData where
  init deg x :=
    (x, { uid := x.uid, deg := deg, inX := x.clustering.cluster.isNone && x.matchedPort.isSome,
          extCluster := x.clustering.cluster, extEdgeCid := fun _ ↦ none,
          edgeCids := fun _ ↦ [], myCids := [] })
  send _ _ s _ := encodeOptCid B s.1.clustering.cluster
  recv r deg s incoming :=
    if r = 0 then (s.1, mkPrepClusterData deg s.1 fun p ↦ decodeOptCid (incoming p)) else s
  output s := s.2

/-- Physical ports at `u.1` belonging to `clusterGraph RC cid`, in ascending physical port order. -/
@[expose] noncomputable def clusterPhysPorts {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G) {c d : ℕ}
    (RC : RoutableClustering G c d) (cid : ℕ) (u : ClusterVert RC cid) :
    List (Fin (G.degree u.1)) := by
  classical
  exact (List.finRange (G.degree u.1)).filter fun p ↦
    let w := ((N.port u.1).symm p).1
    (RC.tree cid).usesEdge s(u.1, w) ∨ extClusterEdgePred RC.cluster cid u.1 w

/-- Equivalence between `clusterGraph RC cid` neighbors of `u` and indices into
`clusterPhysPorts N RC cid u`. -/
private noncomputable def clusterNeighborEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G) {c d : ℕ}
    (RC : RoutableClustering G c d) (cid : ℕ) (u : ClusterVert RC cid) :
    (clusterGraph RC cid).neighborSet u ≃ Fin (clusterPhysPorts N RC cid u).length := by
  classical
  let ports := clusterPhysPorts N RC cid u
  have hnd : ports.Nodup := (List.nodup_finRange _).filter _
  let toIdx : (clusterGraph RC cid).neighborSet u → Fin ports.length := fun nb ↦
    let p : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
    have hp_mem : p ∈ ports := by
      refine List.mem_filter.2 ⟨List.mem_finRange p, ?_⟩
      have hw : ((N.port u.1).symm p).1 = nb.1.1 := by simp [p, Equiv.symm_apply_apply]
      simpa only [hw, decide_eq_true_eq] using nb.2.2
    ⟨ports.idxOf p, List.idxOf_lt_length_of_mem hp_mem⟩
  let fromIdx : Fin ports.length → (clusterGraph RC cid).neighborSet u := fun idx ↦
    let p : Fin (G.degree u.1) := ports[idx.val]'idx.isLt
    let nbG := (N.port u.1).symm p
    have hp_prop : (RC.tree cid).usesEdge s(u.1, nbG.1) ∨
        extClusterEdgePred RC.cluster cid u.1 nbG.1 := by
      have hm := List.mem_filter.1 (List.getElem_mem idx.isLt)
      simpa only [decide_eq_true_eq] using hm.2
    have hnb_mem : nbG.1 ∈ (RC.tree cid).nodes ∨ nbG.1 ∈ extClusterSet G RC.cluster cid := by
      rcases hp_prop with ⟨a, b, hab, ha, hb, _⟩ | he
      · rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hb
        · exact Or.inl ha
      · rcases he with ⟨hu, hv | hv⟩ | ⟨_, hv⟩
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr ⟨hv, u.1, nbG.2.symm, hu⟩)
        · exact Or.inr (Or.inl hv)
    ⟨⟨nbG.1, hnb_mem⟩, ⟨nbG.2, hp_prop⟩⟩
  exact
    { toFun := toIdx
      invFun := fromIdx
      left_inv := fun nb ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [toIdx, fromIdx]
        simp [List.getElem_idxOf]
      right_inv := fun idx ↦ by
        apply Fin.ext
        dsimp only [toIdx, fromIdx]
        have h1 : N.port u.1 ⟨((N.port u.1).symm (ports[idx.val]'idx.isLt)).1,
            ((N.port u.1).symm (ports[idx.val]'idx.isLt)).2⟩ = ports[idx.val]'idx.isLt :=
          Equiv.apply_symm_apply (N.port u.1) _
        rw [h1, List.Nodup.idxOf_getElem hnd] }

/-- Induced `PortNumbering` on `clusterGraph RC cid` ordered by ascending physical port index. -/
noncomputable def clusterPortNumbering {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G) {c d : ℕ}
    (RC : RoutableClustering G c d) (cid : ℕ) :
    PortNumbering (clusterGraph RC cid) where
  port u :=
    let heq := clusterNeighborEquiv N RC cid u
    have hcard : (clusterPhysPorts N RC cid u).length = (clusterGraph RC cid).degree u := by
      have hdeg := SimpleGraph.card_neighborSet_eq_degree (G := clusterGraph RC cid) (v := u)
      exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr heq).symm.trans hdeg)
    heq.trans (finCongr hcard)

theorem clusterPhysPorts_length {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [G.LocallyFinite] (N : PortNumbering G) {c d : ℕ} (RC : RoutableClustering G c d) (cid : ℕ)
    (u : ClusterVert RC cid) :
    (clusterPhysPorts N RC cid u).length = (clusterGraph RC cid).degree u := by
  have hdeg := SimpleGraph.card_neighborSet_eq_degree (G := clusterGraph RC cid) (v := u)
  exact (Fintype.card_fin _).symm.trans
    ((Fintype.card_congr (clusterNeighborEquiv N RC cid u)).symm.trans hdeg)

theorem clusterPortNumbering_port_val {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G) {c d : ℕ}
    (RC : RoutableClustering G c d) (cid : ℕ) (u : ClusterVert RC cid)
    (nb : (clusterGraph RC cid).neighborSet u) :
    ((clusterPortNumbering N RC cid).port u nb).val =
      (clusterPhysPorts N RC cid u).idxOf (N.port u.1 ⟨nb.1.1, nb.2.1⟩) := by
  dsimp only [clusterPortNumbering, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  rfl

theorem clusterPortNumbering_symm_val {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G) {c d : ℕ}
    (RC : RoutableClustering G c d) (cid : ℕ) (u : ClusterVert RC cid)
    (q : Fin ((clusterGraph RC cid).degree u)) :
    (((clusterPortNumbering N RC cid).port u).symm q).1.1 =
      ((N.port u.1).symm ((clusterPhysPorts N RC cid u)[q.val]'(
        lt_of_lt_of_eq q.isLt (clusterPhysPorts_length N RC cid u).symm))).1 := by
  dsimp only [clusterPortNumbering, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  rfl

/-- Complete 1-round specification of `prepClusterProtocol B`: computes `inX`, `extCluster`,
canonical endpoint-identical `edgeCids` of length `≤ c + 1`, `myCids` of length `≤ n * (c + 1) + 1`,
and exact port-number & subgraph-input alignment with `clusterPortNumbering N RC cid`. -/
theorem prepCluster_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [G.LocallyFinite] (N : PortNumbering G) {n c_id c d B : ℕ}
    (hcard : Fintype.card V = n) (hB : (n + 2) ^ c_id + 1 ≤ 2 ^ B)
    (RC : RoutableClustering G c d) (hsep : IsHopSeparated G 3 RC.cluster)
    (hcid_lt : ∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id)
    {M : G.Subgraph} (hM : M.IsMatching)
    {uid : V → ℕ} {clOut : V → LocalClusteringOutput}
    (hreal : RealizesRoutableClustering N RC clOut) :
    let prep := (prepClusterProtocol B).run N (mkGivenClusteringInput N uid M clOut) 1
    (∀ u, (prep u).uid = uid u ∧ (prep u).deg = G.degree u ∧
      (prep u).inX = (by classical exact decide (u ∈ outsideMatchedVerts M RC.cluster)) ∧
      (prep u).extCluster = extClusterOf G RC.cluster u) ∧
    (∀ u (p : Fin (G.degree u)),
      let w := (N.port u).symm p
      let q := N.port w.1 ⟨u, w.2.symm⟩
      (prep u).edgeCids p.val = (prep w.1).edgeCids q.val ∧
      ((prep u).edgeCids p.val).Nodup ∧
      ((prep u).edgeCids p.val).length ≤ c + 1 ∧
      (∀ cid, cid ∈ (prep u).edgeCids p.val ↔
        cid ∈ RC.clusterIds ∧
          ((RC.tree cid).usesEdge s(u, w.1) ∨ extClusterEdgePred RC.cluster cid u w.1)) ∧
      (∀ cid, (prep u).extEdgeCid p.val = some cid ↔ extClusterEdgePred RC.cluster cid u w.1)) ∧
    (∀ u, ((prep u).myCids).Nodup ∧ ((prep u).myCids).length ≤ n * (c + 1) + 1 ∧
      ∀ cid, cid ∈ (prep u).myCids ↔
        extClusterOf G RC.cluster u = some cid ∨
          ∃ p : Fin (G.degree u), cid ∈ (prep u).edgeCids p.val) ∧
    (∀ cid ∈ RC.clusterIds, ∀ u : ClusterVert RC cid,
      cidLocalDeg (prep u.1) cid = (clusterGraph RC cid).degree u ∧
      cidLocalSubInput (prep u.1) cid =
        mkLocalSubgraphInput (clusterPortNumbering N RC cid) (fun v ↦ uid v.1)
          (clusterSubgraph RC cid) u ∧
      ∀ (q : Fin ((clusterGraph RC cid).degree u)),
        let nb := ((clusterPortNumbering N RC cid).port u).symm q
        let p_phys : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
        cid ∈ (prep u.1).edgeCids p_phys.val ∧
        cidPortRank (prep u.1) cid ⟨p_phys.val, by
          have : (prep u.1).deg = G.degree u.1 := rfl
          exact this.symm ▸ p_phys.isLt⟩ = some q.val) := by
  classical
  intro prep
  let x := mkGivenClusteringInput N uid M clOut
  have hfit_cl : ∀ u cid, (clOut u).cluster = some cid → cid + 1 < 2 ^ B := fun u cid h ↦ by
    rw [hreal.1 u] at h
    have hlt := hcid_lt cid (RC.mem_clusterIds u cid h)
    omega
  have hnbr_dec : ∀ u (p : Fin (G.degree u)),
      decodeOptCid ((prepClusterProtocol B).send 0 (G.degree ((N.port u).symm p).1)
        ((prepClusterProtocol B).init (G.degree ((N.port u).symm p).1)
          (x ((N.port u).symm p).1))
        (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) =
      RC.cluster ((N.port u).symm p).1 := fun u p ↦ by
    dsimp only [prepClusterProtocol, x, mkGivenClusteringInput]
    rw [decode_encodeOptCid (hfit_cl _), hreal.1]
  have hprep_run : ∀ u, prep u =
      mkPrepClusterData (G.degree u)
        { uid := uid u, matchedPort := (x u).matchedPort,
          clustering := { cluster := RC.cluster u, treeEdgeCids := (clOut u).treeEdgeCids } }
        (fun p ↦ RC.cluster ((N.port u).symm p).1) := by
    intro u
    have h1 : prep u = ((prepClusterProtocol B).recv 0 (G.degree u)
        ((prepClusterProtocol B).init (G.degree u) (x u))
        (fun p ↦ (prepClusterProtocol B).send 0 (G.degree ((N.port u).symm p).1)
          ((prepClusterProtocol B).init (G.degree ((N.port u).symm p).1)
            (x ((N.port u).symm p).1))
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))).2 := by
      dsimp only [prep]
      rw [PortProtocol.run, PortProtocol.state_succ]; rfl
    rw [h1]
    have hnbr_fn : (fun p : Fin (G.degree u) ↦
        decodeOptCid ((prepClusterProtocol B).send 0 (G.degree ((N.port u).symm p).1)
          ((prepClusterProtocol B).init (G.degree ((N.port u).symm p).1)
            (x ((N.port u).symm p).1))
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))) =
        fun p ↦ RC.cluster ((N.port u).symm p).1 := funext (hnbr_dec u)
    have hx_eq : x u = GivenClusteringInput.mk (uid u) (x u).matchedPort
        (LocalClusteringOutput.mk (RC.cluster u) (clOut u).treeEdgeCids) := by
      have hcl_u : (x u).clustering.cluster = RC.cluster u := hreal.1 u
      have huid_u : (x u).uid = uid u := rfl
      have htree_u : (x u).clustering.treeEdgeCids = (clOut u).treeEdgeCids := rfl
      cases hx : x u with
      | mk uid0 mp cl0 =>
        cases cl0 with
        | mk cl_v tec =>
          rw [hx] at hcl_u huid_u htree_u
          dsimp only at hcl_u huid_u htree_u
          subst hcl_u huid_u htree_u
          rfl
    dsimp only [prepClusterProtocol]
    simp only [↓reduceIte]
    rw [← hx_eq]
    exact congrArg (mkPrepClusterData (G.degree u) (x u)) hnbr_fn
  -- Part 1: vertex metadata (`uid`, `deg`, `inX`, `extCluster`).
  have hpart1 : ∀ u, (prep u).uid = uid u ∧ (prep u).deg = G.degree u ∧
      (prep u).inX = decide (u ∈ outsideMatchedVerts M RC.cluster) ∧
      (prep u).extCluster = extClusterOf G RC.cluster u := by
    intro u
    rw [hprep_run u]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · -- `inX`
      have hm_iff : (x u).matchedPort.isSome = true ↔ u ∈ M.verts := by
        dsimp only [x, mkGivenClusteringInput]
        split_ifs with hex
        · simp only [Option.isSome_some, true_iff]
          exact M.edge_vert (Classical.choose_spec hex)
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro huM
          obtain ⟨v, huv, _⟩ := hM huM
          let p := N.port u ⟨v, M.adj_sub huv⟩
          have hpv : ((N.port u).symm p).1 = v := by simp [p, Equiv.symm_apply_apply]
          exact hex ⟨p, hpv.symm ▸ huv⟩
      apply Bool.eq_iff_iff.2
      simp only [mkPrepClusterData, Bool.and_eq_true, Option.isNone_iff_eq_none, hm_iff,
        decide_eq_true_eq, outsideMatchedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    · -- `extCluster`
      dsimp only [mkPrepClusterData]
      cases hcu : RC.cluster u with
      | some cid =>
        symm
        exact (extClusterOf_eq_some_iff hsep).2 (Or.inl hcu)
      | none =>
        cases hfind : (List.finRange (G.degree u)).find?
            (fun p ↦ (RC.cluster ((N.port u).symm p).1).isSome) with
        | some p =>
          have hp_isSome : (RC.cluster ((N.port u).symm p).1).isSome = true :=
            (List.find?_eq_some_iff_append.1 hfind).1
          cases hcw : RC.cluster ((N.port u).symm p).1 with
          | none => rw [hcw] at hp_isSome; cases hp_isSome
          | some cid =>
            dsimp only
            rw [hcw]
            symm
            exact (extClusterOf_eq_some_iff hsep).2
              (Or.inr ⟨hcu, ((N.port u).symm p).1, ((N.port u).symm p).2, hcw⟩)
        | none =>
          symm
          unfold extClusterOf
          have hno : ¬ ∃ cid, u ∈ extClusterSet G RC.cluster cid := by
            rintro ⟨cid, hu_orig | ⟨_, w, hadj, hw_orig⟩⟩
            · rw [hcu] at hu_orig; cases hu_orig
            · let p := N.port u ⟨w, hadj⟩
              have hnone := List.find?_eq_none.1 hfind p (List.mem_finRange p)
              have hpw : ((N.port u).symm p).1 = w := by simp [p, Equiv.symm_apply_apply]
              rw [hpw, hw_orig] at hnone
              simp at hnone
          exact dite_eq_right hno
  -- Helper for `extEdgeCid` and `edgeCids`.
  have hextEdge_iff : ∀ u (p : Fin (G.degree u)) (cid : ℕ),
      (prep u).extEdgeCid p.val = some cid ↔
        extClusterEdgePred RC.cluster cid u ((N.port u).symm p).1 := by
    intro u p cid
    rw [hprep_run u]
    dsimp only [mkPrepClusterData]
    rw [dite_eq_left p.isLt]
    cases hcu : RC.cluster u with
    | none =>
      cases hcw : RC.cluster ((N.port u).symm p).1 with
      | none => simp [extClusterEdgePred, hcu, hcw]
      | some c₂ => simp [extClusterEdgePred, hcu, hcw, eq_comm]
    | some c₁ =>
      cases hcw : RC.cluster ((N.port u).symm p).1 with
      | none => simp [extClusterEdgePred, hcu, hcw, eq_comm]
      | some c₂ =>
        by_cases h12 : c₁ = c₂
        · subst h12; simp [extClusterEdgePred, hcu, hcw, eq_comm]
        · simp only [ite_eq_right h12, reduceCtorEq, false_iff, extClusterEdgePred, hcu, hcw]
          rintro (⟨h1, h2 | h2⟩ | ⟨h1, _⟩)
          · exact h12 (Option.some.inj h1 ▸ (Option.some.inj h2).symm)
          · cases h2
          · cases h1
  have hedge_mem_iff : ∀ u (p : Fin (G.degree u)) (cid : ℕ),
      cid ∈ (prep u).edgeCids p.val ↔
        cid ∈ RC.clusterIds ∧
          ((RC.tree cid).usesEdge s(u, ((N.port u).symm p).1) ∨
            extClusterEdgePred RC.cluster cid u ((N.port u).symm p).1) := by
    intro u p cid
    have hrun := hprep_run u
    have h1 : (prep u).edgeCids p.val =
        sortNatUnique ((clOut u).treeEdgeCids p.val ++
          match (prep u).extEdgeCid p.val with | some c' => [c'] | none => []) := by
      rw [hrun]; dsimp only [mkPrepClusterData]; rw [ite_eq_left p.isLt]
    rw [h1, mem_sortNatUnique, List.mem_append, (hreal.2 u p).2.2 cid]
    have hmatch_iff : (cid ∈ match (prep u).extEdgeCid p.val with | some c' => [c'] | none => []) ↔
        extClusterEdgePred RC.cluster cid u ((N.port u).symm p).1 := by
      rw [← hextEdge_iff u p cid]
      cases (prep u).extEdgeCid p.val <;> simp [eq_comm]
    rw [hmatch_iff]
    constructor
    · rintro (⟨hcid, ht⟩ | he)
      · exact ⟨hcid, Or.inl ht⟩
      · have hcid : cid ∈ RC.clusterIds := by
          rcases he with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact RC.mem_clusterIds u cid hu
          · exact RC.mem_clusterIds _ cid hv
        exact ⟨hcid, Or.inr he⟩
    · rintro ⟨hcid, ht | he⟩
      · exact Or.inl ⟨hcid, ht⟩
      · exact Or.inr he
  have hpart2 : ∀ u (p : Fin (G.degree u)),
      let w := (N.port u).symm p
      let q := N.port w.1 ⟨u, w.2.symm⟩
      (prep u).edgeCids p.val = (prep w.1).edgeCids q.val ∧
      ((prep u).edgeCids p.val).Nodup ∧
      ((prep u).edgeCids p.val).length ≤ c + 1 ∧
      (∀ cid, cid ∈ (prep u).edgeCids p.val ↔
        cid ∈ RC.clusterIds ∧
          ((RC.tree cid).usesEdge s(u, w.1) ∨ extClusterEdgePred RC.cluster cid u w.1)) ∧
      (∀ cid, (prep u).extEdgeCid p.val = some cid ↔ extClusterEdgePred RC.cluster cid u w.1) := by
    intro u p w q
    have hrun_u : (prep u).edgeCids p.val =
        sortNatUnique ((clOut u).treeEdgeCids p.val ++
          match (prep u).extEdgeCid p.val with | some c' => [c'] | none => []) := by
      rw [hprep_run u]; dsimp only [mkPrepClusterData]; rw [ite_eq_left p.isLt]
    have hrun_w : (prep w.1).edgeCids q.val =
        sortNatUnique ((clOut w.1).treeEdgeCids q.val ++
          match (prep w.1).extEdgeCid q.val with | some c' => [c'] | none => []) := by
      rw [hprep_run w.1]; dsimp only [mkPrepClusterData]; rw [ite_eq_left q.isLt]
    have hback : ((N.port w.1).symm q).1 = u := by simp [q, Equiv.symm_apply_apply]
    refine ⟨?_, ?_, ?_, hedge_mem_iff u p, hextEdge_iff u p⟩
    · rw [hrun_u, hrun_w]
      refine sortNatUnique_eq_of_mem_iff fun cid ↦ ?_
      rw [← mem_sortNatUnique (l := (clOut u).treeEdgeCids p.val ++ _), ← hrun_u,
        ← mem_sortNatUnique (l := (clOut w.1).treeEdgeCids q.val ++ _), ← hrun_w,
        hedge_mem_iff u p cid, hedge_mem_iff w.1 q cid, hback]
      constructor
      · rintro ⟨hcid, ht | he⟩
        · exact ⟨hcid, Or.inl (by rwa [Sym2.eq_swap])⟩
        · exact ⟨hcid, Or.inr (extClusterEdgePred_symm he)⟩
      · rintro ⟨hcid, ht | he⟩
        · exact ⟨hcid, Or.inl (by rwa [Sym2.eq_swap])⟩
        · exact ⟨hcid, Or.inr (extClusterEdgePred_symm he)⟩
    · rw [hrun_u]; exact nodup_sortNatUnique _
    · rw [hrun_u]
      have hlen1 := length_sortNatUnique_le ((clOut u).treeEdgeCids p.val ++
        match (prep u).extEdgeCid p.val with | some c' => [c'] | none => [])
      have htree_len : ((clOut u).treeEdgeCids p.val).length ≤ c := (hreal.2 u p).2.1
      have hopt_len : (match (prep u).extEdgeCid p.val with | some c' => [c'] | none => []).length ≤
          1 := by cases (prep u).extEdgeCid p.val <;> simp
      rw [List.length_append] at hlen1
      omega
  -- Part 3: `myCids` nodup, length `≤ n * (c + 1) + 1`, and membership.
  have hpart3 : ∀ u, ((prep u).myCids).Nodup ∧ ((prep u).myCids).length ≤ n * (c + 1) + 1 ∧
      ∀ cid, cid ∈ (prep u).myCids ↔
        extClusterOf G RC.cluster u = some cid ∨
          ∃ p : Fin (G.degree u), cid ∈ (prep u).edgeCids p.val := by
    intro u
    have hm_eq : (prep u).myCids =
        sortNatUnique ((match (prep u).extCluster with | some cid => [cid] | none => []) ++
          (List.finRange (G.degree u)).flatMap fun p ↦ (prep u).edgeCids p.val) := by
      rw [hprep_run u]; dsimp only [mkPrepClusterData]
    refine ⟨by rw [hm_eq]; exact nodup_sortNatUnique _, ?_, ?_⟩
    · rw [hm_eq]
      have h1 := length_sortNatUnique_le
        ((match (prep u).extCluster with | some cid => [cid] | none => []) ++
          (List.finRange (G.degree u)).flatMap fun p ↦ (prep u).edgeCids p.val)
      rw [List.length_append] at h1
      have hopt : (match (prep u).extCluster with | some cid => [cid] | none => []).length ≤ 1 := by
        cases (prep u).extCluster <;> simp
      have hflat : ((List.finRange (G.degree u)).flatMap fun p ↦ (prep u).edgeCids p.val).length ≤
          G.degree u * (c + 1) := by
        rw [List.length_flatMap]
        have hsum_le : ∀ (L : List (Fin (G.degree u))),
            (L.map fun p ↦ ((prep u).edgeCids p.val).length).sum ≤ L.length * (c + 1) := by
          intro L
          induction L with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have ha := (hpart2 u a).2.2.1
            nlinarith
        simpa [List.length_finRange] using hsum_le (List.finRange (G.degree u))
      have hdeg_le : G.degree u ≤ n := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← hcard]
        exact Fintype.card_subtype_le _
      have hmul : G.degree u * (c + 1) ≤ n * (c + 1) := Nat.mul_le_mul_right _ hdeg_le
      omega
    · intro cid
      rw [hm_eq, mem_sortNatUnique, List.mem_append, List.mem_flatMap, (hpart1 u).2.2.2]
      have hopt : (cid ∈ match extClusterOf G RC.cluster u with | some c' => [c'] | none => []) ↔
          extClusterOf G RC.cluster u = some cid := by
        cases extClusterOf G RC.cluster u <;> simp [eq_comm]
      rw [hopt]
      simp [List.mem_finRange]
  -- Part 4: alignment of `cidPhysPorts`, `cidLocalDeg`, `cidLocalSubInput`, `cidPortRank`.
  have hpart4 : ∀ cid ∈ RC.clusterIds, ∀ u : ClusterVert RC cid,
      cidLocalDeg (prep u.1) cid = (clusterGraph RC cid).degree u ∧
      cidLocalSubInput (prep u.1) cid =
        mkLocalSubgraphInput (clusterPortNumbering N RC cid) (fun v ↦ uid v.1)
          (clusterSubgraph RC cid) u ∧
      ∀ (q : Fin ((clusterGraph RC cid).degree u)),
        let nb := ((clusterPortNumbering N RC cid).port u).symm q
        let p_phys : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
        cid ∈ (prep u.1).edgeCids p_phys.val ∧
        cidPortRank (prep u.1) cid ⟨p_phys.val, by
          have : (prep u.1).deg = G.degree u.1 := (hpart1 u.1).2.1
          exact this.symm ▸ p_phys.isLt⟩ = some q.val := by
    intro cid hcid u
    have hdeg_u : (prep u.1).deg = G.degree u.1 := (hpart1 u.1).2.1
    -- `cidPhysPorts (prep u.1) cid` matches `clusterPhysPorts N RC cid u` under `Fin.cast`.
    have hports_eq : cidPhysPorts (prep u.1) cid =
        (clusterPhysPorts N RC cid u).map (Fin.cast hdeg_u.symm) := by
      have hgen : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (f₁ : Fin d₁ → Bool) (f₂ : Fin d₂ → Bool),
          (∀ p : Fin d₂, f₁ (Fin.cast hd.symm p) = f₂ p) →
          (List.finRange d₁).filter f₁ = ((List.finRange d₂).filter f₂).map (Fin.cast hd.symm) := by
        rintro d _ rfl f₁ f₂ hf
        have hfeq : f₁ = f₂ := funext fun p ↦ hf p
        rw [hfeq]
        simp [Fin.cast_refl]
      refine hgen (prep u.1).deg (G.degree u.1) hdeg_u _ _ fun p ↦ ?_
      apply Bool.eq_iff_iff.2
      simp only [Fin.val_cast, decide_eq_true_eq, hedge_mem_iff u.1 p cid, hcid, true_and]
    have hlen_eq : cidLocalDeg (prep u.1) cid = (clusterGraph RC cid).degree u := by
      dsimp only [cidLocalDeg]
      rw [hports_eq, List.length_map, clusterPhysPorts_length N RC cid u]
    refine ⟨hlen_eq, ?_, ?_⟩
    · -- `cidLocalSubInput = mkLocalSubgraphInput`
      refine LocalSubgraphInput.ext ?_ ?_ ?_
      · rw [mkLocalSubgraphInput_uid]; exact (hpart1 u.1).1
      · rw [mkLocalSubgraphInput_inV']
        change ((prep u.1).extCluster == some cid) = _
        rw [(hpart1 u.1).2.2.2]
        apply Bool.eq_iff_iff.2
        simp only [beq_iff_eq, clusterSubgraph, Set.mem_ofPred_eq, extClusterOf_eq_some_iff hsep]
        exact (@decide_eq_true_iff _ _).symm
      · funext q
        rw [mkLocalSubgraphInput_edgeInE']
        change (if h : q < (cidPhysPorts (prep u.1) cid).length then
            (prep u.1).extEdgeCid ((cidPhysPorts (prep u.1) cid)[q]).val == some cid else false) = _
        by_cases hq : q < (clusterGraph RC cid).degree u
        · have hq' : q < (cidPhysPorts (prep u.1) cid).length := hq.trans_eq hlen_eq.symm
          rw [dite_eq_left hq', dite_eq_left hq]
          have hget_val : ((cidPhysPorts (prep u.1) cid)[q]'hq').val =
              ((clusterPhysPorts N RC cid u)[q]'(
                lt_of_lt_of_eq hq (clusterPhysPorts_length N RC cid u).symm)).val := by
            have h1 : (cidPhysPorts (prep u.1) cid)[q]'hq' =
                Fin.cast hdeg_u.symm ((clusterPhysPorts N RC cid u)[q]'(
                  lt_of_lt_of_eq hq (clusterPhysPorts_length N RC cid u).symm)) := by
              simp [hports_eq]
            rw [h1]; rfl
          set p_c := (clusterPhysPorts N RC cid u)[q]'(
            lt_of_lt_of_eq hq (clusterPhysPorts_length N RC cid u).symm)
          rw [hget_val]
          have hsymm_v := clusterPortNumbering_symm_val N RC cid u ⟨q, hq⟩
          apply Bool.eq_iff_iff.2
          rw [beq_iff_eq, hextEdge_iff u.1 p_c cid, decide_eq_true_eq]
          change extClusterEdgePred RC.cluster cid u.1 ((N.port u.1).symm p_c).1 ↔
            G.Adj u.1 (((clusterPortNumbering N RC cid).port u).symm ⟨q, hq⟩).1.1 ∧
            extClusterEdgePred RC.cluster cid u.1
              (((clusterPortNumbering N RC cid).port u).symm ⟨q, hq⟩).1.1
          rw [hsymm_v]
          exact ⟨fun he ↦ ⟨((N.port u.1).symm p_c).2, he⟩, fun h ↦ h.2⟩
        · have hq' : ¬ q < (cidPhysPorts (prep u.1) cid).length := fun h ↦ hq (h.trans_eq hlen_eq)
          rw [dite_eq_right hq', dite_eq_right hq]
    · -- `cidPortRank`
      intro q nb p_phys
      have hmem_c : p_phys ∈ clusterPhysPorts N RC cid u := by
        refine List.mem_filter.2 ⟨List.mem_finRange p_phys, ?_⟩
        have hw : ((N.port u.1).symm p_phys).1 = nb.1.1 := by simp [p_phys, Equiv.symm_apply_apply]
        simpa only [hw, decide_eq_true_eq] using nb.2.2
      refine ⟨(hedge_mem_iff u.1 p_phys cid).2 ⟨hcid, by
        have hw : ((N.port u.1).symm p_phys).1 = nb.1.1 := by simp [p_phys, Equiv.symm_apply_apply]
        simpa only [hw] using nb.2.2⟩, ?_⟩
      have hidx_eq : (clusterPhysPorts N RC cid u).idxOf p_phys = q.val := by
        have h1 := clusterPortNumbering_port_val N RC cid u nb
        have h2 : (clusterPortNumbering N RC cid).port u nb = q := Equiv.apply_symm_apply _ q
        rw [h2] at h1
        exact h1.symm
      have hnd_c : (clusterPhysPorts N RC cid u).Nodup := (List.nodup_finRange _).filter _
      have hnd_p : (cidPhysPorts (prep u.1) cid).Nodup := by
        rw [hports_eq]; exact hnd_c.map (fun _ _ h ↦ Fin.ext (congrArg Fin.val h))
      have hq_lt_c : q.val < (clusterPhysPorts N RC cid u).length :=
        lt_of_lt_of_eq q.isLt (clusterPhysPorts_length N RC cid u).symm
      have hq_lt_p : q.val < (cidPhysPorts (prep u.1) cid).length := q.isLt.trans_eq hlen_eq.symm
      have hget_c : (clusterPhysPorts N RC cid u)[q.val]'hq_lt_c = p_phys := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem_c)
        simpa only [hidx_eq] using h1
      have hget_p : (cidPhysPorts (prep u.1) cid)[q.val]'hq_lt_p =
          ⟨p_phys.val, hdeg_u.symm ▸ p_phys.isLt⟩ := by
        have h1 : (cidPhysPorts (prep u.1) cid)[q.val]'hq_lt_p =
            Fin.cast hdeg_u.symm ((clusterPhysPorts N RC cid u)[q.val]'hq_lt_c) := by
          simp [hports_eq]
        rw [h1, hget_c]; rfl
      dsimp only [cidPortRank]
      rw [List.idxOf?_eq_some_iff]
      refine ⟨hq_lt_p, hget_p, fun i hi hget_i ↦ ?_⟩
      exact absurd ((List.Nodup.getElem_inj_iff hnd_p).1 (hget_i.trans hget_p.symm))
        (Nat.ne_of_lt hi)
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end Papers.arxiv_2011_10014
