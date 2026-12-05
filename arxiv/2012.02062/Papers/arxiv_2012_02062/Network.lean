module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Ricardo Gázquez, Marina
   Leal, "Reallocating and Sharing Health Equipments in Sanitary Emergency Situations: The
   COVID-19 Case in Spain", arXiv:2012.02062, https://arxiv.org/abs/2012.02062, DOI:
   https://doi.org/10.1007/s11750-022-00643-3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Tactic.Linarith

/-!
# Health-Equipment Distribution Networks and Topologies

Directed weighted distribution networks, reachability sets, shortest-path delivery times, and the
Section 5 complete (`C-graph`) and hierarchical logistic-center (`LC-graph`) topologies from Blanco,
Gázquez, and Leal, *Reallocating and Sharing Health Equipments in Sanitary Emergency Situations: The
COVID-19 Case in Spain*.

## Main declarations

* `Papers.arxiv_2012_02062.WeightedDigraph`: weighted directed distribution network `(N, A; w)`
  with nonnegative arc transfer times `weight`.
* `Papers.arxiv_2012_02062.WeightedDigraph.Node`, `Node.equiv`, `arcWeight`,
  `isConservativeWeight_arcWeight`: `Quiver` bridge from `WeightedDigraph V` via
  `Digraph.AdjHom`.
* `Papers.arxiv_2012_02062.WeightedDigraph.Reachable`, `reachablePairs`, `outReachable`,
  `inReachable`, `reachable_iff_nonempty_path`: reachability set `W` of directed walks.
* `Papers.arxiv_2012_02062.WeightedDigraph.edist`, `shortestPathLength`,
  `edist_ne_top_iff`, `coe_shortestPathLength_of_reachable`, `shortestPathLength_triangle`,
  `exists_simple_path_eq_shortestPathLength`, `shortestPathLength_pos_of_ne`,
  `shortestPathLength_mono`: shortest-path delivery times `\ell_{ij}` via shortest-path duality.
* `Papers.arxiv_2012_02062.irreflCompleteDigraph`, `completeWeightedDigraph`,
  `completeWeightedDigraph_reachable`, `completeWeightedDigraph_shortestPathLength_eq_of_triangle`,
  `completeWeightedDigraph_const_shortestPathLength`: complete bidirectional distribution network
  (`C-graph`).
* `Papers.arxiv_2012_02062.logisticCenterParent`, `logisticCenterDigraph`,
  `logisticCenterWeightedDigraph`, `logisticCenterWeightedDigraph_reachable`,
  `card_logisticCenterDigraph_arcs`, `card_logisticCenterDigraph_edgeFinset`,
  `ncard_logisticCenterDigraph_links`, `card_logisticCenterDigraph_links`: hierarchical
  provincial/regional logistic-center network (`LC-graph`), its strong connectivity, and exact
  link-count theorems (`n - 1` undirected links and `2 * (n - 1)` directed arcs, instantiated for
  Madrid `51` nodes / `50` links and Andalucía `106` nodes / `105` links).
* Concrete non-degenerate `Fin 2`, `Fin 3`, `Fin 5` multi-province, `Fin 51`, and `Fin 106`
  network witnesses.

## Source correspondence

* `Redistribution_Arxiv.tex`, Section 2 (lines 115–152): weighted directed graph
  `G = (N, A; \mathbf{w})`, reachability pairs `W`, and shortest-path delivery times `\ell_{ij}`.
* `Redistribution_Arxiv.tex`, Section 5 (lines 440–458, 491, and `grafo.tex`): Complete
  (`C-graph`) and Logistic Centers (`LC-graph`) network topologies for Madrid (51 hospitals) and
  Andalucía (106 nodes, 8 provincial centers, 105 undirected links).
-/

@[expose] public section

namespace Papers.arxiv_2012_02062

/-! ### Weighted Directed Distribution Networks -/

/-- Weighted directed distribution network `G = (N, A; w)` with nonnegative origin-destination
transfer times `weight i j` (in days) along available directed arcs `(i, j)`. -/
@[ext]
structure WeightedDigraph (V : Type*) extends Digraph V where
  /-- Origin-destination transfer time `w_{ij}` (in days) along arc `(i, j)`. -/
  weight : V → V → ℝ
  /-- Transfer times along available directed arcs are nonnegative. -/
  weight_nonneg : ∀ ⦃i j : V⦄, Adj i j → 0 ≤ weight i j

namespace WeightedDigraph

section QuiverBridge

variable {V : Type*} (G : WeightedDigraph V)

/-- Vertex wrapper for a `WeightedDigraph V` carrying a canonical `Quiver` instance determined by
`G.toDigraph`. -/
@[ext]
structure Node {V : Type*} (G : WeightedDigraph V) where
  /-- Underlying vertex in `V`. -/
  val : V

/-- Canonical equivalence between `Node G` and the underlying vertex type `V`. -/
def Node.equiv {V : Type*} (G : WeightedDigraph V) : Node G ≃ V where
  toFun := Node.val
  invFun := Node.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Node.equiv_apply {u : Node G} : Node.equiv G u = u.val := rfl

@[simp]
theorem Node.equiv_symm_apply {i : V} : (Node.equiv G).symm i = ⟨i⟩ := rfl

/-- Canonical quiver on `Node G` with arrows given by `G.toDigraph.AdjHom`. -/
instance instQuiverNode {V : Type*} (G : WeightedDigraph V) : Quiver (Node G) where
  Hom u v := G.toDigraph.AdjHom u.val v.val

/-- Each hom type `u ⟶ v` in `Node G` has at most one arrow, hence is finite. -/
instance instFiniteHom {V : Type*} (G : WeightedDigraph V) (u v : Node G) : Finite (u ⟶ v) :=
  @Finite.of_subsingleton _ ⟨fun a b ↦ PLift.ext (Subsingleton.elim a.down b.down)⟩

/-- Finite vertex enumeration on `Node G` induced from `V`. -/
instance instFintypeNode {V : Type*} [Fintype V] (G : WeightedDigraph V) : Fintype (Node G) :=
  Fintype.ofEquiv V (Node.equiv G).symm

/-- Finiteness of `Node G` induced from `V`. -/
instance instFiniteNode {V : Type*} [Finite V] (G : WeightedDigraph V) : Finite (Node G) :=
  Finite.of_equiv V (Node.equiv G).symm

/-- Decidable equality on `Node G` induced from `V`. -/
instance instDecidableEqNode {V : Type*} [DecidableEq V] (G : WeightedDigraph V) :
    DecidableEq (Node G) :=
  Function.Injective.decidableEq fun _ _ h ↦ Node.ext h

@[simp]
theorem card_node [Fintype V] : Fintype.card (Node G) = Fintype.card V :=
  Fintype.card_congr (Node.equiv G)

/-- Real-valued arc weight on `Node G` induced by `G.weight`. -/
def arcWeight {V : Type*} (G : WeightedDigraph V) {u v : Node G} : (u ⟶ v) → ℝ :=
  fun _ ↦ G.weight u.val v.val

/-- Definitional equality for `WeightedDigraph.arcWeight`. -/
lemma arcWeight_def :
    (fun {u v : Node G} (e : u ⟶ v) ↦ G.arcWeight e) =
      fun {u v : Node G} _ ↦ G.weight u.val v.val := rfl

@[simp, grind =]
theorem arcWeight_apply {u v : Node G} (e : u ⟶ v) : G.arcWeight e = G.weight u.val v.val := rfl

/-- Arc weights on `Node G` are nonnegative on every arrow. -/
theorem arcWeight_nonneg {u v : Node G} (e : u ⟶ v) : 0 ≤ G.arcWeight e :=
  G.weight_nonneg e.down

/-- Nonnegative transfer times make `G.arcWeight` a conservative quiver weight. -/
theorem isConservativeWeight_arcWeight : Quiver.IsConservativeWeight G.arcWeight :=
  Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ G.weight_nonneg e.down

end QuiverBridge

section Reachability

variable {V : Type*} (G : WeightedDigraph V)

/-- Reachability relation `W`: `(i, j) ∈ W` iff there is a directed walk from `i` to `j` in `G`. -/
def Reachable (G : WeightedDigraph V) (i j : V) : Prop :=
  Relation.ReflTransGen G.Adj i j

/-- Definitional equality for `WeightedDigraph.Reachable`. -/
lemma reachable_def (i j : V) : G.Reachable i j = Relation.ReflTransGen G.Adj i j := rfl

@[simp, grind .]
theorem reachable_refl (i : V) : G.Reachable i i :=
  Relation.ReflTransGen.refl

/-- Single-arc reachability: an available directed arc `(i, j)` makes `j` reachable from `i`. -/
theorem reachable_of_adj {G : WeightedDigraph V} {i j : V} (h : G.Adj i j) : G.Reachable i j :=
  Relation.ReflTransGen.single h

/-- Transitivity of directed reachability in `G`. -/
theorem Reachable.trans {G : WeightedDigraph V} {i j k : V}
    (hij : G.Reachable i j) (hjk : G.Reachable j k) : G.Reachable i k :=
  Relation.ReflTransGen.trans hij hjk

/-- Prepending a directed arc to a reachable pair preserves reachability. -/
theorem Reachable.head {G : WeightedDigraph V} {i j k : V}
    (hij : G.Adj i j) (hjk : G.Reachable j k) : G.Reachable i k :=
  Relation.ReflTransGen.head hij hjk

/-- Appending a directed arc to a reachable pair preserves reachability. -/
theorem Reachable.tail {G : WeightedDigraph V} {i j k : V}
    (hij : G.Reachable i j) (hjk : G.Adj j k) : G.Reachable i k :=
  Relation.ReflTransGen.tail hij hjk

/-- Subgraph monotonicity of reachability. -/
theorem Reachable.mono {G₁ G₂ : WeightedDigraph V} (hle : G₁.toDigraph ≤ G₂.toDigraph)
    {i j : V} (h : G₁.Reachable i j) : G₂.Reachable i j :=
  Relation.ReflTransGen.mono (fun _ _ hadj ↦ hle hadj) i j h

private lemma reachable_of_path {u v : Node G} (p : Quiver.Path u v) : G.Reachable u.val v.val := by
  induction p with
  | nil => exact G.reachable_refl u.val
  | cons _ e ih => exact ih.tail e.down

/-- Reachability in `G` coincides with existence of a directed quiver path in `Node G`. -/
theorem reachable_iff_nonempty_path (i j : V) :
    G.Reachable i j ↔ Nonempty (@Quiver.Path (Node G) _ ⟨i⟩ ⟨j⟩) := by
  refine ⟨fun h ↦ ?_, fun ⟨p⟩ ↦ G.reachable_of_path p⟩
  induction h with
  | refl => exact ⟨Quiver.Path.nil⟩
  | tail _ hadj ih =>
    rcases ih with ⟨p⟩
    exact ⟨p.cons ⟨hadj⟩⟩

section Finsets

variable [Fintype V]

/-- Finite set `W` of all reachable origin-destination pairs `(i, j)` in `G`. -/
noncomputable def reachablePairs (G : WeightedDigraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun p ↦ G.Reachable p.1 p.2)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional formula for `WeightedDigraph.reachablePairs`. -/
lemma reachablePairs_def :
    G.reachablePairs =
      @Finset.filter (V × V) (fun p ↦ G.Reachable p.1 p.2)
        (fun _ ↦ Classical.propDecidable _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_reachablePairs {p : V × V} : p ∈ G.reachablePairs ↔ G.Reachable p.1 p.2 := by
  classical
  rw [reachablePairs_def]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

/-- Finite set of destination units `j` reachable from origin `i`. -/
noncomputable def outReachable (G : WeightedDigraph V) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ G.Reachable i j)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional formula for `WeightedDigraph.outReachable`. -/
lemma outReachable_def (i : V) :
    G.outReachable i =
      @Finset.filter V (fun j ↦ G.Reachable i j)
        (fun _ ↦ Classical.propDecidable _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_outReachable {i j : V} : j ∈ G.outReachable i ↔ G.Reachable i j := by
  classical
  rw [outReachable_def]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))

/-- Finite set of origin units `j` from which destination `i` is reachable. -/
noncomputable def inReachable (G : WeightedDigraph V) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ G.Reachable j i)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional formula for `WeightedDigraph.inReachable`. -/
lemma inReachable_def (i : V) :
    G.inReachable i =
      @Finset.filter V (fun j ↦ G.Reachable j i)
        (fun _ ↦ Classical.propDecidable _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_inReachable {i j : V} : j ∈ G.inReachable i ↔ G.Reachable j i := by
  classical
  rw [inReachable_def]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))

/-- Adding arcs enlarges the set of reachable pairs `W`. -/
theorem reachablePairs_mono {G₁ G₂ : WeightedDigraph V} (hle : G₁.toDigraph ≤ G₂.toDigraph) :
    G₁.reachablePairs ⊆ G₂.reachablePairs := by
  intro p hp
  rw [mem_reachablePairs] at hp ⊢
  exact hp.mono hle

end Finsets

end Reachability

section ShortestPath

variable {V : Type*} (G : WeightedDigraph V)

/-- Extended shortest-path delivery time in `WithTop ℝ` from `i` to `j` (`⊤` when unreachable). -/
noncomputable def edist (G : WeightedDigraph V) (i j : V) : WithTop ℝ :=
  Quiver.shortestPathDist G.arcWeight ⟨i⟩ ⟨j⟩

/-- Definitional equality for `WeightedDigraph.edist`. -/
lemma edist_def (i j : V) :
    G.edist i j = Quiver.shortestPathDist G.arcWeight ⟨i⟩ ⟨j⟩ := rfl

/-- Real-valued shortest-path delivery time `\ell_{ij}` from `i` to `j` (meaningful for
`(i, j) ∈ W`, returning `0` on unreachable pairs). -/
noncomputable def shortestPathLength (G : WeightedDigraph V) (i j : V) : ℝ :=
  (G.edist i j).untopD 0

/-- Definitional equality for `WeightedDigraph.shortestPathLength`. -/
lemma shortestPathLength_def (i j : V) :
    G.shortestPathLength i j = (G.edist i j).untopD 0 := rfl

@[simp, grind =]
theorem shortestPathLength_self (i : V) : G.shortestPathLength i i = 0 := by
  rw [shortestPathLength_def, edist_def, G.isConservativeWeight_arcWeight.shortestPathDist_self]
  rfl

/-- Shortest-path delivery times are nonnegative everywhere (including unreachable pairs). -/
theorem shortestPathLength_nonneg (i j : V) : 0 ≤ G.shortestPathLength i j := by
  by_cases h : ∃ d : WithTop ℝ,
      IsGLB (Set.range fun p : @Quiver.Path (Node G) _ ⟨i⟩ ⟨j⟩ ↦
        ((p.addWeight G.arcWeight : ℝ) : WithTop ℝ)) d
  · have hglb := Quiver.isGLB_shortestPathDist_of_exists h
    have h0 : (0 : WithTop ℝ) ≤ G.edist i j := by
      rw [edist_def]
      exact hglb.2 <| by
        rintro _ ⟨p, rfl⟩
        exact WithTop.coe_le_coe.mpr
          (Quiver.Path.addWeight_nonneg (fun _ _ e ↦ G.arcWeight_nonneg e) p)
    cases he : G.edist i j with
    | top => simp [shortestPathLength_def, he]
    | coe x =>
      rw [shortestPathLength_def, he]
      rw [he] at h0
      exact WithTop.coe_le_coe.mp h0
  · have he : G.edist i j = ⊤ := by
      rw [edist_def, Quiver.shortestPathDist_def]
      split_ifs with h'
      · exact absurd h' h
      · rfl
    simp [shortestPathLength_def, he]

private def prefunctorOfLE {G₁ G₂ : WeightedDigraph V} (hle : G₁.toDigraph ≤ G₂.toDigraph) :
    Node G₁ ⥤q Node G₂ where
  obj u := ⟨u.val⟩
  map e := ⟨hle e.down⟩

private lemma addWeight_mapPath_le {G₁ G₂ : WeightedDigraph V} (hle : G₁.toDigraph ≤ G₂.toDigraph)
    (hw : ∀ ⦃u v : V⦄, G₁.Adj u v → G₂.weight u v ≤ G₁.weight u v)
    {u v : Node G₁} (p : Quiver.Path u v) :
    ((prefunctorOfLE hle).mapPath p).addWeight G₂.arcWeight ≤ p.addWeight G₁.arcWeight := by
  induction p with
  | nil => simp
  | cons _ e ih =>
    simp only [Prefunctor.mapPath_cons, Quiver.Path.addWeight_cons, arcWeight_apply]
    exact add_le_add ih (hw e.down)

section FintypeShortestPath

variable [Fintype V]

/-- Attaining simple walk for every reachable pair `(i, j) ∈ W` on a finite vertex type. -/
theorem exists_simple_path_eq_shortestPathLength {i j : V} (h : G.Reachable i j) :
    ∃ p : @Quiver.Path (Node G) _ ⟨i⟩ ⟨j⟩,
      p.vertices.Nodup ∧ p.length < Fintype.card V ∧
        p.addWeight G.arcWeight = G.shortestPathLength i j := by
  obtain ⟨p, hp_nd, hp_lt, hp_eq⟩ :=
    G.isConservativeWeight_arcWeight.exists_lt_card_addWeight_eq_shortestPathDist
      ((G.reachable_iff_nonempty_path i j).mp h)
  rw [G.card_node] at hp_lt
  have hcoe : (G.shortestPathLength i j : WithTop ℝ) = G.edist i j := by
    have hne : G.edist i j ≠ ⊤ := by
      rw [edist_def, G.isConservativeWeight_arcWeight.shortestPathDist_ne_top_iff,
        ← G.reachable_iff_nonempty_path]
      exact h
    cases he : G.edist i j with
    | top => exact absurd he hne
    | coe r => simp [shortestPathLength_def, he]
  rw [← G.edist_def, ← hcoe, WithTop.coe_inj] at hp_eq
  exact ⟨p, hp_nd, hp_lt, hp_eq⟩

end FintypeShortestPath

section FiniteShortestPath

variable [Finite V]

/-- `G.edist i j ≠ ⊤` if and only if `j` is reachable from `i`. -/
theorem edist_ne_top_iff {i j : V} : G.edist i j ≠ ⊤ ↔ G.Reachable i j := by
  rw [edist_def, G.isConservativeWeight_arcWeight.shortestPathDist_ne_top_iff,
    ← G.reachable_iff_nonempty_path]

/-- `G.edist i j = ⊤` if and only if `j` is not reachable from `i`. -/
theorem edist_eq_top_iff {i j : V} : G.edist i j = ⊤ ↔ ¬ G.Reachable i j :=
  not_not.symm.trans G.edist_ne_top_iff.not

/-- On reachable pairs `(i, j) ∈ W`, `shortestPathLength` embeds to `edist`. -/
theorem coe_shortestPathLength_of_reachable {i j : V} (h : G.Reachable i j) :
    (G.shortestPathLength i j : WithTop ℝ) = G.edist i j := by
  cases hx : G.edist i j with
  | top => exact absurd hx (G.edist_ne_top_iff.mpr h)
  | coe r => simp [shortestPathLength_def, hx]

/-- Lower bound on `shortestPathLength` from any feasible node potential on `Node G`. -/
theorem sub_le_shortestPathLength_of_isFeasiblePotential {π : Node G → ℝ}
    (hπ : Quiver.IsFeasiblePotential G.arcWeight π) {i j : V} (h : G.Reachable i j) :
    π ⟨j⟩ - π ⟨i⟩ ≤ G.shortestPathLength i j := by
  have hle : ((π ⟨j⟩ - π ⟨i⟩ : ℝ) : WithTop ℝ) ≤ G.edist i j := by
    rw [edist_def, G.isConservativeWeight_arcWeight.le_shortestPathDist_iff]
    intro p
    exact WithTop.coe_le_coe.mpr (hπ.sub_le_addWeight p)
  rw [← G.coe_shortestPathLength_of_reachable h, WithTop.coe_le_coe] at hle
  exact hle

/-- Every directed walk `p` from `i` to `j` bounds `G.shortestPathLength i j` from above. -/
theorem shortestPathLength_le_addWeight {i j : V} (p : @Quiver.Path (Node G) _ ⟨i⟩ ⟨j⟩) :
    G.shortestPathLength i j ≤ p.addWeight G.arcWeight := by
  have hreach : G.Reachable i j := (G.reachable_iff_nonempty_path i j).mpr ⟨p⟩
  have hle : G.edist i j ≤ ((p.addWeight G.arcWeight : ℝ) : WithTop ℝ) :=
    G.isConservativeWeight_arcWeight.shortestPathDist_le_addWeight p
  rw [← G.coe_shortestPathLength_of_reachable hreach, WithTop.coe_le_coe] at hle
  exact hle

/-- A single directed arc `(i, j)` bounds the shortest-path time by `G.weight i j`. -/
theorem shortestPathLength_le_weight_of_adj {i j : V} (h : G.Adj i j) :
    G.shortestPathLength i j ≤ G.weight i j := by
  have hp := G.shortestPathLength_le_addWeight (Quiver.Path.nil.cons (⟨h⟩ : (⟨i⟩ : Node G) ⟶ ⟨j⟩))
  simpa using hp

/-- **Triangle inequality for shortest-path delivery times**: along reachable pairs `(i, j)` and
`(j, k)`, `ℓ_{ik} ≤ ℓ_{ij} + ℓ_{jk}`. -/
theorem shortestPathLength_triangle {i j k : V}
    (hij : G.Reachable i j) (hjk : G.Reachable j k) :
    G.shortestPathLength i k ≤ G.shortestPathLength i j + G.shortestPathLength j k := by
  have hc := G.isConservativeWeight_arcWeight
  have hik : G.Reachable i k := hij.trans hjk
  have hstep1 : ∀ q : @Quiver.Path (Node G) _ ⟨j⟩ ⟨k⟩,
      G.shortestPathLength i k - q.addWeight G.arcWeight ≤ G.shortestPathLength i j := by
    intro q
    have hcoe : ((G.shortestPathLength i k - q.addWeight G.arcWeight : ℝ) : WithTop ℝ) ≤
        G.edist i j := by
      rw [edist_def, hc.le_shortestPathDist_iff]
      intro p
      have hpq : G.edist i k ≤ (((p.comp q).addWeight G.arcWeight : ℝ) : WithTop ℝ) :=
        hc.shortestPathDist_le_addWeight (p.comp q)
      rw [← G.coe_shortestPathLength_of_reachable hik, Quiver.Path.addWeight_comp,
        WithTop.coe_le_coe] at hpq
      rw [WithTop.coe_le_coe]
      linarith
    rw [← G.coe_shortestPathLength_of_reachable hij, WithTop.coe_le_coe] at hcoe
    exact hcoe
  have hcoe2 : ((G.shortestPathLength i k - G.shortestPathLength i j : ℝ) : WithTop ℝ) ≤
      G.edist j k := by
    rw [edist_def, hc.le_shortestPathDist_iff]
    intro q
    rw [WithTop.coe_le_coe]
    linarith [hstep1 q]
  rw [← G.coe_shortestPathLength_of_reachable hjk, WithTop.coe_le_coe] at hcoe2
  linarith

/-- Strictly positive arc weights yield strictly positive shortest-path times between distinct
reachable nodes. -/
theorem shortestPathLength_pos_of_ne {i j : V} (hreach : G.Reachable i j) (hne : i ≠ j)
    (hpos : ∀ ⦃u v : V⦄, G.Adj u v → 0 < G.weight u v) : 0 < G.shortestPathLength i j := by
  let _ := Fintype.ofFinite V
  obtain ⟨p, -, -, hp_eq⟩ := G.exists_simple_path_eq_shortestPathLength hreach
  cases p with
  | nil => exact absurd rfl hne
  | @cons w _ p' e =>
    have hw_nonneg : 0 ≤ p'.addWeight G.arcWeight :=
      Quiver.Path.addWeight_nonneg (fun _ _ a ↦ G.arcWeight_nonneg a) p'
    have he_pos : 0 < G.arcWeight e := hpos e.down
    rw [← hp_eq, Quiver.Path.addWeight_cons]
    linarith

/-- Monotonicity of extended shortest-path distances under subgraph inclusion and arc-weight
decrease. -/
theorem edist_mono {G₁ G₂ : WeightedDigraph V} (hle : G₁.toDigraph ≤ G₂.toDigraph)
    (hw : ∀ ⦃u v : V⦄, G₁.Adj u v → G₂.weight u v ≤ G₁.weight u v) (i j : V) :
    G₂.edist i j ≤ G₁.edist i j := by
  rw [edist_def, edist_def, G₁.isConservativeWeight_arcWeight.le_shortestPathDist_iff]
  intro p
  have hle2 := G₂.isConservativeWeight_arcWeight.shortestPathDist_le_addWeight
    ((prefunctorOfLE hle).mapPath p)
  exact hle2.trans (WithTop.coe_le_coe.mpr (addWeight_mapPath_le hle hw p))

/-- Monotonicity of shortest-path delivery times on reachable pairs under adding arcs or reducing
arc weights. -/
theorem shortestPathLength_mono {G₁ G₂ : WeightedDigraph V} (hle : G₁.toDigraph ≤ G₂.toDigraph)
    (hw : ∀ ⦃u v : V⦄, G₁.Adj u v → G₂.weight u v ≤ G₁.weight u v) {i j : V}
    (hreach : G₁.Reachable i j) :
    G₂.shortestPathLength i j ≤ G₁.shortestPathLength i j := by
  have hle_edist := edist_mono hle hw i j
  rw [← G₁.coe_shortestPathLength_of_reachable hreach,
    ← G₂.coe_shortestPathLength_of_reachable (hreach.mono hle), WithTop.coe_le_coe] at hle_edist
  exact hle_edist

end FiniteShortestPath

end ShortestPath

end WeightedDigraph

/-! ### Section 5 Topology I: Complete Network (`C-graph`) -/

section CompleteNetwork

variable {V : Type*}

/-- Complete loopless directed graph on `V` (`C-graph` adjacency). -/
def irreflCompleteDigraph (V : Type*) : Digraph V where
  Adj i j := i ≠ j

@[simp, grind =]
theorem irreflCompleteDigraph_adj (V : Type*) (i j : V) :
    (irreflCompleteDigraph V).Adj i j ↔ i ≠ j := Iff.rfl

/-- `irreflCompleteDigraph` is symmetric. -/
theorem irreflCompleteDigraph_symm {i j : V}
    (h : (irreflCompleteDigraph V).Adj i j) : (irreflCompleteDigraph V).Adj j i :=
  h.symm

/-- `irreflCompleteDigraph` is irreflexive. -/
theorem irreflCompleteDigraph_irrefl (i : V) : ¬ (irreflCompleteDigraph V).Adj i i :=
  fun h ↦ h rfl

/-- Complete bidirectional weighted distribution network (`C-graph`) on `V`. -/
def completeWeightedDigraph (V : Type*) (w : V → V → ℝ) (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j) :
    WeightedDigraph V where
  toDigraph := irreflCompleteDigraph V
  weight := w
  weight_nonneg := hw

@[simp, grind =]
theorem completeWeightedDigraph_toDigraph (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j) :
    (completeWeightedDigraph V w hw).toDigraph = irreflCompleteDigraph V := rfl

/-- Adjacency in `completeWeightedDigraph` holds precisely between distinct vertices. -/
@[grind =]
theorem completeWeightedDigraph_adj (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j) (i j : V) :
    (completeWeightedDigraph V w hw).Adj i j ↔ i ≠ j := Iff.rfl

@[simp, grind =]
theorem completeWeightedDigraph_weight (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j) (i j : V) :
    (completeWeightedDigraph V w hw).weight i j = w i j := rfl

/-- Every pair `(i, j)` is reachable in a complete bidirectional distribution network. -/
theorem completeWeightedDigraph_reachable (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j) (i j : V) :
    (completeWeightedDigraph V w hw).Reachable i j := by
  by_cases h : i = j
  · subst h
    exact WeightedDigraph.reachable_refl _ _
  · exact WeightedDigraph.reachable_of_adj h

@[simp]
theorem completeWeightedDigraph_reachablePairs [Fintype V] (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j) :
    (completeWeightedDigraph V w hw).reachablePairs = Finset.univ := by
  ext p
  simp [completeWeightedDigraph_reachable]

@[simp]
theorem completeWeightedDigraph_outReachable [Fintype V] (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j) (i : V) :
    (completeWeightedDigraph V w hw).outReachable i = Finset.univ := by
  ext j
  simp [completeWeightedDigraph_reachable]

@[simp]
theorem completeWeightedDigraph_inReachable [Fintype V] (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j) (i : V) :
    (completeWeightedDigraph V w hw).inReachable i = Finset.univ := by
  ext j
  simp [completeWeightedDigraph_reachable]

private lemma complete_path_weight_ge (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j)
    (htri : ∀ ⦃i j k : V⦄, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k)
    {u v : WeightedDigraph.Node (completeWeightedDigraph V w hw)} (p : Quiver.Path u v) :
    u ≠ v → w u.val v.val ≤ p.addWeight (completeWeightedDigraph V w hw).arcWeight := by
  classical
  suffices hgen : (if u = v then 0 else w u.val v.val) ≤
      p.addWeight (completeWeightedDigraph V w hw).arcWeight by
    intro huv
    simpa [huv] using hgen
  induction p with
  | nil => simp
  | @cons x y p' e ih =>
    have hxy : x.val ≠ y.val := e.down
    have hp'_nonneg : 0 ≤ p'.addWeight (completeWeightedDigraph V w hw).arcWeight :=
      Quiver.Path.addWeight_nonneg
        (fun _ _ a ↦ (completeWeightedDigraph V w hw).arcWeight_nonneg a) p'
    rw [Quiver.Path.addWeight_cons, WeightedDigraph.arcWeight_apply,
      completeWeightedDigraph_weight]
    by_cases huy : u = y <;> by_cases hux : u = x
    · simp [huy]
      linarith [hw hxy]
    · simp [huy]
      linarith [hw hxy]
    · subst hux
      simp only [huy, ↓reduceIte]
      linarith
    · simp only [huy, hux, ↓reduceIte] at ih ⊢
      have hux_val : u.val ≠ x.val := fun h ↦ hux (WeightedDigraph.Node.ext h)
      have huy_val : u.val ≠ y.val := fun h ↦ huy (WeightedDigraph.Node.ext h)
      linarith [htri hux_val hxy huy_val]

/-- For distinct vertices `i ≠ j` in a complete network satisfying the triangle inequality, the
shortest-path delivery time equals the direct arc weight `w i j`. -/
theorem completeWeightedDigraph_shortestPathLength_of_ne (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j)
    (htri : ∀ ⦃i j k : V⦄, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k)
    {i j : V} (hij : i ≠ j) :
    (completeWeightedDigraph V w hw).shortestPathLength i j = w i j := by
  have hne_node : (⟨i⟩ : WeightedDigraph.Node (completeWeightedDigraph V w hw)) ≠ ⟨j⟩ :=
    fun h ↦ hij (congrArg WeightedDigraph.Node.val h)
  let p0 : @Quiver.Path (WeightedDigraph.Node (completeWeightedDigraph V w hw)) _ ⟨i⟩ ⟨j⟩ :=
    Quiver.Path.nil.cons ⟨hij⟩
  have hp0_wt : p0.addWeight (completeWeightedDigraph V w hw).arcWeight = w i j := by
    rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add]
    rfl
  have hleast : IsLeast (Set.range fun p :
      @Quiver.Path (WeightedDigraph.Node (completeWeightedDigraph V w hw)) _ ⟨i⟩ ⟨j⟩ ↦
        ((p.addWeight (completeWeightedDigraph V w hw).arcWeight : ℝ) : WithTop ℝ))
      (w i j : WithTop ℝ) := by
    refine ⟨⟨p0, by simp [hp0_wt]⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact WithTop.coe_le_coe.mpr (complete_path_weight_ge w hw htri p hne_node)
  have hedist : (completeWeightedDigraph V w hw).edist i j = (w i j : WithTop ℝ) := by
    rw [WeightedDigraph.edist_def]
    exact Quiver.shortestPathDist_eq_of_isGLB hleast.isGLB
  rw [WeightedDigraph.shortestPathLength_def, hedist]
  rfl

/-- In a complete network whose direct arc weights satisfy the triangle inequality, shortest-path
delivery times equal `if i = j then 0 else w i j`. -/
theorem completeWeightedDigraph_shortestPathLength_eq_of_triangle [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w i j)
    (htri : ∀ ⦃i j k : V⦄, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k) (i j : V) :
    (completeWeightedDigraph V w hw).shortestPathLength i j = if i = j then 0 else w i j := by
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, completeWeightedDigraph_shortestPathLength_of_ne w hw htri hij]

/-- Specialization of `completeWeightedDigraph_shortestPathLength_eq_of_triangle` to a uniform
nonnegative transfer time `c`. -/
theorem completeWeightedDigraph_const_shortestPathLength [DecidableEq V] {c : ℝ} (hc : 0 ≤ c)
    (i j : V) :
    (completeWeightedDigraph V (fun _ _ ↦ c) fun _ _ _ ↦ hc).shortestPathLength i j =
      if i = j then 0 else c :=
  completeWeightedDigraph_shortestPathLength_eq_of_triangle (fun _ _ ↦ c) (fun _ _ _ ↦ hc)
    (fun _ _ _ _ _ _ ↦ by linarith) i j

end CompleteNetwork

/-! ### Section 5 Topology II: Logistic Centers Network (`LC-graph`) -/

section LogisticCenters

variable {V : Type*}

/-- Unique parent of a node `i` in the hierarchical `LC-graph` tree rooted at `regHub`: `regHub`
if `i` is a provincial hub (`provHub i = i`), and `provHub i` otherwise. -/
noncomputable def logisticCenterParent (provHub : V → V) (regHub i : V) : V := by
  classical
  exact if provHub i = i then regHub else provHub i

/-- Definitional formula for `logisticCenterParent`. -/
lemma logisticCenterParent_def (provHub : V → V) (regHub i : V) :
    logisticCenterParent provHub regHub i =
      (by classical exact if provHub i = i then regHub else provHub i) := rfl

@[simp, grind =]
theorem logisticCenterParent_apply [DecidableEq V] (provHub : V → V) (regHub i : V) :
    logisticCenterParent provHub regHub i = if provHub i = i then regHub else provHub i := by
  rw [logisticCenterParent_def]
  split_ifs <;> rfl

/-- Directed adjacency of the hierarchical logistic-center network (`LC-graph`):
non-hub hospitals (`provHub i ≠ i`) are bidirectionally linked only with their provincial hub
`provHub i`, and non-regional provincial hubs (`provHub c = c ∧ c ≠ regHub`) are bidirectionally
linked with the regional logistic center `regHub`. -/
def logisticCenterDigraph (provHub : V → V) (regHub : V) : Digraph V where
  Adj i j :=
    (provHub i ≠ i ∧ j = provHub i) ∨
    (provHub j ≠ j ∧ i = provHub j) ∨
    (provHub i = i ∧ i ≠ regHub ∧ j = regHub) ∨
    (provHub j = j ∧ j ≠ regHub ∧ i = regHub)

/-- Explicit adjacency characterization for `logisticCenterDigraph`. -/
theorem logisticCenterDigraph_adj (provHub : V → V) (regHub i j : V) :
    (logisticCenterDigraph provHub regHub).Adj i j ↔
      (provHub i ≠ i ∧ j = provHub i) ∨
      (provHub j ≠ j ∧ i = provHub j) ∨
      (provHub i = i ∧ i ≠ regHub ∧ j = regHub) ∨
      (provHub j = j ∧ j ≠ regHub ∧ i = regHub) := Iff.rfl

/-- `logisticCenterDigraph` is symmetric: every link is bidirectional. -/
theorem logisticCenterDigraph_adj_comm (provHub : V → V) (regHub i j : V) :
    (logisticCenterDigraph provHub regHub).Adj i j ↔
      (logisticCenterDigraph provHub regHub).Adj j i := by
  simp only [logisticCenterDigraph_adj]
  tauto

/-- Symmetry helper for `logisticCenterDigraph`. -/
theorem logisticCenterDigraph_adj_symm {provHub : V → V} {regHub i j : V}
    (h : (logisticCenterDigraph provHub regHub).Adj i j) :
    (logisticCenterDigraph provHub regHub).Adj j i :=
  (logisticCenterDigraph_adj_comm provHub regHub i j).mp h

/-- `logisticCenterDigraph` is irreflexive (no self-loops). -/
theorem logisticCenterDigraph_irrefl (provHub : V → V) (regHub i : V) :
    ¬ (logisticCenterDigraph provHub regHub).Adj i i := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩)
  · exact h1 h2.symm
  · exact h1 h2.symm
  · exact h1 h2
  · exact h1 h2

/-- Every `LC-graph` is a spanning subgraph of the complete loopless digraph (`C-graph`). -/
theorem logisticCenterDigraph_le_irreflCompleteDigraph (provHub : V → V) (regHub : V) :
    logisticCenterDigraph provHub regHub ≤ irreflCompleteDigraph V := by
  intro i j hadj hEq
  subst hEq
  exact logisticCenterDigraph_irrefl provHub regHub i hadj

/-- Under `provHub regHub = regHub`, adjacency in `logisticCenterDigraph` is equivalent to one node
being a non-root node and the other being its `logisticCenterParent`. -/
theorem logisticCenterDigraph_adj_iff_parent {provHub : V → V} {regHub : V}
    (h_reg : provHub regHub = regHub) (i j : V) :
    (logisticCenterDigraph provHub regHub).Adj i j ↔
      (i ≠ regHub ∧ j = logisticCenterParent provHub regHub i) ∨
      (j ≠ regHub ∧ i = logisticCenterParent provHub regHub j) := by
  classical
  simp only [logisticCenterDigraph_adj, logisticCenterParent_apply]
  constructor
  · rintro (⟨hpi, rfl⟩ | ⟨hpj, rfl⟩ | ⟨hpi, hni, rfl⟩ | ⟨hpj, hnj, rfl⟩)
    · refine Or.inl ⟨fun hEq ↦ hpi (hEq ▸ h_reg), ?_⟩
      simp [hpi]
    · refine Or.inr ⟨fun hEq ↦ hpj (hEq ▸ h_reg), ?_⟩
      simp [hpj]
    · refine Or.inl ⟨hni, ?_⟩
      simp [hpi]
    · refine Or.inr ⟨hnj, ?_⟩
      simp [hpj]
  · rintro (⟨hni, hj⟩ | ⟨hnj, hi⟩)
    · by_cases hpi : provHub i = i
      · simp only [hpi, ↓reduceIte] at hj
        exact Or.inr (Or.inr (Or.inl ⟨hpi, hni, hj⟩))
      · simp only [hpi, ↓reduceIte] at hj
        exact Or.inl ⟨hpi, hj⟩
    · by_cases hpj : provHub j = j
      · simp only [hpj, ↓reduceIte] at hi
        exact Or.inr (Or.inr (Or.inr ⟨hpj, hnj, hi⟩))
      · simp only [hpj, ↓reduceIte] at hi
        exact Or.inr (Or.inl ⟨hpj, hi⟩)

/-- Under idempotent provincial assignment `provHub` fixing `regHub`, no pair `(i, j)` can
simultaneously satisfy `j = parent i` and `i = parent j` outside the root `regHub`. -/
theorem logisticCenterDigraph_parent_disjoint {provHub : V → V} {regHub : V}
    (h_idem : ∀ i, provHub (provHub i) = provHub i) (h_reg : provHub regHub = regHub) (i j : V) :
    ¬ ((i ≠ regHub ∧ j = logisticCenterParent provHub regHub i) ∧
       (j ≠ regHub ∧ i = logisticCenterParent provHub regHub j)) := by
  classical
  rintro ⟨⟨_, hj⟩, ⟨hnj, hi⟩⟩
  simp only [logisticCenterParent_apply] at hi hj
  by_cases hpj : provHub j = j
  · simp only [hpj, ↓reduceIte] at hi
    subst hi
    simp only [h_reg, ↓reduceIte] at hj
    exact hnj hj
  · simp only [hpj, ↓reduceIte] at hi
    have hpi : provHub i = i := by
      rw [hi]
      exact h_idem j
    simp only [hpi, ↓reduceIte] at hj
    exact hnj hj

/-- Undirected `SimpleGraph` obtained by forgetting arc orientations on `logisticCenterDigraph` has
the exact same adjacency relation. -/
theorem logisticCenterDigraph_toSimpleGraphInclusive_adj (provHub : V → V) (regHub i j : V) :
    (logisticCenterDigraph provHub regHub).toSimpleGraphInclusive.Adj i j ↔
      (logisticCenterDigraph provHub regHub).Adj i j := by
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id logisticCenterDigraph_adj_symm, fun h ↦ ?_⟩
  refine ⟨fun hEq ↦ ?_, Or.inl h⟩
  subst hEq
  exact logisticCenterDigraph_irrefl provHub regHub i h

/-- Decidable adjacency relation on `logisticCenterDigraph` when `V` has decidable equality. -/
instance instDecidableRelLogisticCenterDigraph [DecidableEq V] (provHub : V → V) (regHub : V) :
    DecidableRel (logisticCenterDigraph provHub regHub).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (
    (provHub _ ≠ _ ∧ _ = provHub _) ∨
    (provHub _ ≠ _ ∧ _ = provHub _) ∨
    (provHub _ = _ ∧ _ ≠ regHub ∧ _ = regHub) ∨
    (provHub _ = _ ∧ _ ≠ regHub ∧ _ = regHub))

/-- Decidable adjacency relation on
`(logisticCenterDigraph provHub regHub).toSimpleGraphInclusive`. -/
instance instDecidableRelLogisticCenterSimpleGraph [DecidableEq V] (provHub : V → V)
    (regHub : V) :
    DecidableRel (logisticCenterDigraph provHub regHub).toSimpleGraphInclusive.Adj :=
  fun i j ↦ decidable_of_iff ((logisticCenterDigraph provHub regHub).Adj i j)
    (logisticCenterDigraph_toSimpleGraphInclusive_adj provHub regHub i j).symm

/-- Weighted hierarchical logistic-center distribution network (`LC-graph`) on `V`. -/
def logisticCenterWeightedDigraph (provHub : V → V) (regHub : V) (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, (logisticCenterDigraph provHub regHub).Adj i j → 0 ≤ w i j) :
    WeightedDigraph V where
  toDigraph := logisticCenterDigraph provHub regHub
  weight := w
  weight_nonneg := hw

@[simp, grind =]
theorem logisticCenterWeightedDigraph_toDigraph (provHub : V → V) (regHub : V) (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, (logisticCenterDigraph provHub regHub).Adj i j → 0 ≤ w i j) :
    (logisticCenterWeightedDigraph provHub regHub w hw).toDigraph =
      logisticCenterDigraph provHub regHub := rfl

@[simp, grind =]
theorem logisticCenterWeightedDigraph_adj (provHub : V → V) (regHub : V) (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, (logisticCenterDigraph provHub regHub).Adj i j → 0 ≤ w i j) (i j : V) :
    (logisticCenterWeightedDigraph provHub regHub w hw).Adj i j ↔
      (logisticCenterDigraph provHub regHub).Adj i j := Iff.rfl

@[simp, grind =]
theorem logisticCenterWeightedDigraph_weight (provHub : V → V) (regHub : V) (w : V → V → ℝ)
    (hw : ∀ ⦃i j : V⦄, (logisticCenterDigraph provHub regHub).Adj i j → 0 ≤ w i j) (i j : V) :
    (logisticCenterWeightedDigraph provHub regHub w hw).weight i j = w i j := rfl

private lemma reflTransGen_symm {r : V → V → Prop} (hsym : ∀ ⦃a b : V⦄, r a b → r b a)
    {a b : V} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head (hsym hadj) ih

private lemma lc_reachable_regHub {provHub : V → V} {regHub : V} {w : V → V → ℝ}
    {hw : ∀ ⦃i j : V⦄, (logisticCenterDigraph provHub regHub).Adj i j → 0 ≤ w i j}
    (h_idem : ∀ i, provHub (provHub i) = provHub i) (i : V) :
    (logisticCenterWeightedDigraph provHub regHub w hw).Reachable i regHub := by
  let G := logisticCenterWeightedDigraph provHub regHub w hw
  have hi_hub : G.Reachable i (provHub i) := by
    by_cases hpi : provHub i = i
    · rw [hpi]
      exact G.reachable_refl i
    · exact WeightedDigraph.reachable_of_adj (Or.inl ⟨hpi, rfl⟩)
  have hhub_reg : G.Reachable (provHub i) regHub := by
    by_cases hcr : provHub i = regHub
    · rw [hcr]
      exact G.reachable_refl regHub
    · exact WeightedDigraph.reachable_of_adj (Or.inr (Or.inr (Or.inl ⟨h_idem i, hcr, rfl⟩)))
  exact hi_hub.trans hhub_reg

/-- **Strong connectivity of `LC-graph`**: under an idempotent provincial hub assignment, every node
can reach every other node in at most four hops via `regHub`. -/
theorem logisticCenterWeightedDigraph_reachable {provHub : V → V} {regHub : V} {w : V → V → ℝ}
    {hw : ∀ ⦃i j : V⦄, (logisticCenterDigraph provHub regHub).Adj i j → 0 ≤ w i j}
    (h_idem : ∀ i, provHub (provHub i) = provHub i) (i j : V) :
    (logisticCenterWeightedDigraph provHub regHub w hw).Reachable i j :=
  (lc_reachable_regHub (w := w) (hw := hw) h_idem i).trans
    (reflTransGen_symm (fun _ _ h ↦ logisticCenterDigraph_adj_symm h)
      (lc_reachable_regHub (w := w) (hw := hw) h_idem j))

@[simp]
theorem logisticCenterWeightedDigraph_reachablePairs [Fintype V] {provHub : V → V} {regHub : V}
    {w : V → V → ℝ} {hw : ∀ ⦃i j : V⦄, (logisticCenterDigraph provHub regHub).Adj i j → 0 ≤ w i j}
    (h_idem : ∀ i, provHub (provHub i) = provHub i) :
    (logisticCenterWeightedDigraph provHub regHub w hw).reachablePairs = Finset.univ := by
  ext p
  simp [logisticCenterWeightedDigraph_reachable h_idem]

/-- Shortest-path delivery times in a `C-graph` never exceed those in a `LC-graph` whenever
direct `C-graph` transfer times are at most the `LC-graph` arc weights. -/
theorem logisticCenterWeightedDigraph_shortestPathLength_ge_complete [Finite V]
    {provHub : V → V} {regHub : V} {w₁ w₂ : V → V → ℝ}
    {hw₁ : ∀ ⦃i j : V⦄, (logisticCenterDigraph provHub regHub).Adj i j → 0 ≤ w₁ i j}
    {hw₂ : ∀ ⦃i j : V⦄, i ≠ j → 0 ≤ w₂ i j}
    (h_idem : ∀ i, provHub (provHub i) = provHub i)
    (hw_le : ∀ ⦃u v : V⦄, (logisticCenterDigraph provHub regHub).Adj u v → w₂ u v ≤ w₁ u v)
    (i j : V) :
    (completeWeightedDigraph V w₂ hw₂).shortestPathLength i j ≤
      (logisticCenterWeightedDigraph provHub regHub w₁ hw₁).shortestPathLength i j :=
  WeightedDigraph.shortestPathLength_mono
    (logisticCenterDigraph_le_irreflCompleteDigraph provHub regHub) hw_le
    (logisticCenterWeightedDigraph_reachable h_idem i j)

private noncomputable def logisticCenterEdgeEquiv (provHub : V → V) (regHub : V)
    (h_idem : ∀ i, provHub (provHub i) = provHub i) (h_reg : provHub regHub = regHub) :
    {i : V // i ≠ regHub} ≃
      (logisticCenterDigraph provHub regHub).toSimpleGraphInclusive.edgeSet :=
  Equiv.ofBijective
    (fun i ↦ ⟨s(i.1, logisticCenterParent provHub regHub i.1), by
      rw [SimpleGraph.mem_edgeSet, logisticCenterDigraph_toSimpleGraphInclusive_adj,
        logisticCenterDigraph_adj_iff_parent h_reg]
      exact Or.inl ⟨i.2, rfl⟩⟩)
    ⟨by
      rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
      have hsym : s(i₁, logisticCenterParent provHub regHub i₁) =
          s(i₂, logisticCenterParent provHub regHub i₂) := congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h12, _⟩ | ⟨h1p2, h2p1⟩
      · exact Subtype.ext h12
      · exact False.elim (logisticCenterDigraph_parent_disjoint h_idem h_reg i₁ i₂
          ⟨⟨hi₁, h2p1.symm⟩, ⟨hi₂, h1p2⟩⟩),
     by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, logisticCenterDigraph_toSimpleGraphInclusive_adj,
          logisticCenterDigraph_adj_iff_parent h_reg] at he
        rcases he with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact ⟨⟨u, hu⟩, rfl⟩
        · exact ⟨⟨v, hv⟩, Subtype.ext Sym2.eq_swap⟩⟩

section LinkCount

private lemma natCard_ne_eq_sub_one [Fintype V] (regHub : V) :
    Nat.card {i : V // i ≠ regHub} = Fintype.card V - 1 := by
  classical
  have hsum : Fintype.card {i : V // i = regHub} + Fintype.card {i : V // i ≠ regHub} =
      Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun i : V ↦ i = regHub))
  have h1 : Fintype.card {i : V // i = regHub} = 1 := Fintype.card_subtype_eq regHub
  rw [Nat.card_eq_fintype_card]
  omega

/-- **Exact directed arc count of an `LC-graph`**: on a finite node set with idempotent provincial
hubs fixing `regHub`, `logisticCenterDigraph` has `2 * (|V| - 1)` directed arcs. -/
theorem card_logisticCenterDigraph_arcs [Fintype V] [DecidableEq V] (provHub : V → V)
    (regHub : V) (h_idem : ∀ i, provHub (provHub i) = provHub i)
    (h_reg : provHub regHub = regHub) :
    (Finset.univ.filter fun p : V × V ↦ (logisticCenterDigraph provHub regHub).Adj p.1 p.2).card =
      2 * (Fintype.card V - 1) := by
  classical
  let D := logisticCenterDigraph provHub regHub
  let par := logisticCenterParent provHub regHub
  let e : {p : V × V // D.Adj p.1 p.2} ≃ {i : V // i ≠ regHub} ⊕ {i : V // i ≠ regHub} :=
    { toFun := fun ⟨p, hp⟩ ↦
        if h : p.1 ≠ regHub ∧ p.2 = par p.1 then Sum.inl ⟨p.1, h.1⟩
        else
          have hp' := (logisticCenterDigraph_adj_iff_parent h_reg p.1 p.2).mp hp
          Sum.inr ⟨p.2, (hp'.resolve_left h).1⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨i, hi⟩ =>
          ⟨(i, par i),
            (logisticCenterDigraph_adj_iff_parent h_reg i (par i)).mpr (Or.inl ⟨hi, rfl⟩)⟩
        | Sum.inr ⟨j, hj⟩ =>
          ⟨(par j, j),
            (logisticCenterDigraph_adj_iff_parent h_reg (par j) j).mpr (Or.inr ⟨hj, rfl⟩)⟩
      left_inv := by
        rintro ⟨⟨i, j⟩, hp⟩
        dsimp only
        split_ifs with h
        · exact Subtype.ext (Prod.ext rfl h.2.symm)
        · have hp' := ((logisticCenterDigraph_adj_iff_parent h_reg i j).mp hp).resolve_left h
          exact Subtype.ext (Prod.ext hp'.2.symm rfl)
      right_inv := by
        rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · dsimp only
          simp [hi]
        · dsimp only
          have hdisj : ¬ (par j ≠ regHub ∧ j = par (par j)) := fun hcontra ↦
            logisticCenterDigraph_parent_disjoint h_idem h_reg (par j) j ⟨hcontra, ⟨hj, rfl⟩⟩
          simp [hdisj] }
  rw [← Fintype.card_subtype]
  calc Fintype.card {p : V × V // D.Adj p.1 p.2}
      = Fintype.card ({i : V // i ≠ regHub} ⊕ {i : V // i ≠ regHub}) := Fintype.card_congr e
    _ = Fintype.card {i : V // i ≠ regHub} + Fintype.card {i : V // i ≠ regHub} :=
        Fintype.card_sum
    _ = 2 * (Fintype.card V - 1) := by
      simp only [← Nat.card_eq_fintype_card, natCard_ne_eq_sub_one regHub]
      omega

/-- **Exact undirected link count of an `LC-graph` (`SimpleGraph.edgeFinset` form)**: on a finite
node set with idempotent provincial hubs fixing `regHub`, the tree has `|V| - 1` links. -/
theorem card_logisticCenterDigraph_edgeFinset [Fintype V] [DecidableEq V] (provHub : V → V)
    (regHub : V) (h_idem : ∀ i, provHub (provHub i) = provHub i)
    (h_reg : provHub regHub = regHub) :
    (logisticCenterDigraph provHub regHub).toSimpleGraphInclusive.edgeFinset.card =
      Fintype.card V - 1 := by
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (logisticCenterEdgeEquiv provHub regHub h_idem h_reg).symm]
  exact natCard_ne_eq_sub_one regHub

/-- **Exact undirected link count of an `LC-graph` (`Sym2 V` set `ncard` form)**: matches the
105-link Andalucía network with 106 nodes. -/
theorem ncard_logisticCenterDigraph_links [Fintype V] (provHub : V → V) (regHub : V)
    (h_idem : ∀ i, provHub (provHub i) = provHub i) (h_reg : provHub regHub = regHub) :
    ({e : Sym2 V | ¬ e.IsDiag ∧
      Sym2.lift ⟨(logisticCenterDigraph provHub regHub).Adj,
        fun _ _ ↦ propext (logisticCenterDigraph_adj_comm provHub regHub _ _)⟩ e}).ncard =
      Fintype.card V - 1 := by
  have hset : {e : Sym2 V | ¬ e.IsDiag ∧
      Sym2.lift ⟨(logisticCenterDigraph provHub regHub).Adj,
        fun _ _ ↦ propext (logisticCenterDigraph_adj_comm provHub regHub _ _)⟩ e} =
      (logisticCenterDigraph provHub regHub).toSimpleGraphInclusive.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, Sym2.lift_mk, SimpleGraph.mem_edgeSet,
        logisticCenterDigraph_toSimpleGraphInclusive_adj]
      exact ⟨fun ⟨_, hab⟩ ↦ hab, fun hab ↦ ⟨fun heq ↦
        logisticCenterDigraph_irrefl provHub regHub a (heq ▸ hab), hab⟩⟩
  rw [hset, Set.ncard_ofPred]
  change Nat.card (logisticCenterDigraph provHub regHub).toSimpleGraphInclusive.edgeSet =
    Fintype.card V - 1
  rw [Nat.card_congr (logisticCenterEdgeEquiv provHub regHub h_idem h_reg).symm]
  exact natCard_ne_eq_sub_one regHub

/-- **Exact undirected link count of an `LC-graph` (`Sym2 V` filter form)**: for any decidable
membership predicate on unordered non-diagonal pairs adjacent in `logisticCenterDigraph`, the
filtered `Finset` has cardinality `|V| - 1`. -/
theorem card_logisticCenterDigraph_links [Fintype V] (provHub : V → V) (regHub : V)
    (h_idem : ∀ i, provHub (provHub i) = provHub i) (h_reg : provHub regHub = regHub)
    (hsym : ∀ a b : V, (logisticCenterDigraph provHub regHub).Adj a b =
      (logisticCenterDigraph provHub regHub).Adj b a)
    [DecidablePred fun e : Sym2 V ↦
      ¬ e.IsDiag ∧ Sym2.lift ⟨(logisticCenterDigraph provHub regHub).Adj, hsym⟩ e] :
    (Finset.univ.filter fun e : Sym2 V ↦
      ¬ e.IsDiag ∧ Sym2.lift ⟨(logisticCenterDigraph provHub regHub).Adj, hsym⟩ e).card =
      Fintype.card V - 1 := by
  let eSet : {e : Sym2 V //
      ¬ e.IsDiag ∧ Sym2.lift ⟨(logisticCenterDigraph provHub regHub).Adj, hsym⟩ e} ≃
      (logisticCenterDigraph provHub regHub).toSimpleGraphInclusive.edgeSet :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
        induction x using Sym2.ind with
        | _ a b =>
          simpa [SimpleGraph.mem_edgeSet, logisticCenterDigraph_toSimpleGraphInclusive_adj] using
            hx.2⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, by
        induction x using Sym2.ind with
        | _ a b =>
          have hab : (logisticCenterDigraph provHub regHub).Adj a b := by
            simpa [SimpleGraph.mem_edgeSet, logisticCenterDigraph_toSimpleGraphInclusive_adj] using
              hx
          refine ⟨fun heq ↦ ?_, hab⟩
          rw [Sym2.mk_isDiag_iff] at heq
          exact logisticCenterDigraph_irrefl provHub regHub a (heq ▸ hab)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (eSet.trans (logisticCenterEdgeEquiv provHub regHub h_idem h_reg).symm)]
  exact natCard_ne_eq_sub_one regHub

end LinkCount

end LogisticCenters

/-! ### Concrete Non-Degenerate Network Witnesses -/

section Witnesses

/-- Asymmetric positive weight function on `Fin 2` (`w 0 1 = 2`, `w 1 0 = 3`). -/
noncomputable def finTwoAsymmWeight (i j : Fin 2) : ℝ :=
  if i.1 = 0 ∧ j.1 = 1 then 2 else 3

/-- Nonnegativity of `finTwoAsymmWeight` on distinct `Fin 2` nodes. -/
theorem finTwoAsymmWeight_nonneg : ∀ ⦃i j : Fin 2⦄, i ≠ j → 0 ≤ finTwoAsymmWeight i j := by
  intro i j _
  dsimp [finTwoAsymmWeight]
  split_ifs <;> norm_num

private lemma finTwoAsymmWeight_tri :
    ∀ ⦃i j k : Fin 2⦄, i ≠ j → j ≠ k → i ≠ k →
      finTwoAsymmWeight i k ≤ finTwoAsymmWeight i j + finTwoAsymmWeight j k := by
  intro i j k hij hjk hik
  omega

/-- Concrete asymmetric `Fin 2` `completeWeightedDigraph` witness. -/
noncomputable def finTwoCompleteGraph : WeightedDigraph (Fin 2) :=
  completeWeightedDigraph (Fin 2) finTwoAsymmWeight finTwoAsymmWeight_nonneg

/-- Exact reachability and asymmetric shortest-path lengths on `finTwoCompleteGraph`. -/
theorem finTwoCompleteGraph_spec :
    finTwoCompleteGraph.reachablePairs = Finset.univ ∧
      finTwoCompleteGraph.shortestPathLength 0 1 = 2 ∧
      finTwoCompleteGraph.shortestPathLength 1 0 = 3 := by
  refine ⟨completeWeightedDigraph_reachablePairs _ _, ?_, ?_⟩
  · rw [finTwoCompleteGraph, completeWeightedDigraph_shortestPathLength_eq_of_triangle
      finTwoAsymmWeight finTwoAsymmWeight_nonneg finTwoAsymmWeight_tri 0 1]
    simp [finTwoAsymmWeight]
  · rw [finTwoCompleteGraph, completeWeightedDigraph_shortestPathLength_eq_of_triangle
      finTwoAsymmWeight finTwoAsymmWeight_nonneg finTwoAsymmWeight_tri 1 0]
    simp [finTwoAsymmWeight]

/-- Concrete single-arc `Fin 2` network `0 → 1` of weight `2` separating reachable from unreachable
pairs (`edist 1 0 = ⊤` while totalized `shortestPathLength 1 0 = 0`). -/
noncomputable def finTwoOneWayGraph : WeightedDigraph (Fin 2) where
  Adj i j := i = 0 ∧ j = 1
  weight _ _ := 2
  weight_nonneg _ _ _ := by norm_num

/-- Exact reachability separation and `edist`/`shortestPathLength` values on `finTwoOneWayGraph`. -/
theorem finTwoOneWayGraph_spec :
    finTwoOneWayGraph.Reachable 0 1 ∧
      ¬ finTwoOneWayGraph.Reachable 1 0 ∧
      finTwoOneWayGraph.edist 0 1 = (2 : WithTop ℝ) ∧
      finTwoOneWayGraph.edist 1 0 = ⊤ ∧
      finTwoOneWayGraph.shortestPathLength 0 1 = 2 ∧
      finTwoOneWayGraph.shortestPathLength 1 0 = 0 := by
  have h01 : finTwoOneWayGraph.Reachable 0 1 :=
    WeightedDigraph.reachable_of_adj ⟨rfl, rfl⟩
  have h10 : ¬ finTwoOneWayGraph.Reachable 1 0 := by
    intro hr
    have hmono : ∀ {a b : Fin 2}, finTwoOneWayGraph.Reachable a b → a ≤ b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | tail _ he ih => exact ih.trans (by rcases he with ⟨rfl, rfl⟩; decide)
    have hle := hmono hr
    omega
  have hed10 : finTwoOneWayGraph.edist 1 0 = ⊤ :=
    finTwoOneWayGraph.edist_eq_top_iff.mpr h10
  have hspl10 : finTwoOneWayGraph.shortestPathLength 1 0 = 0 := by
    rw [WeightedDigraph.shortestPathLength_def, hed10]
    rfl
  have hspl01 : finTwoOneWayGraph.shortestPathLength 0 1 = 2 := by
    have hle : finTwoOneWayGraph.shortestPathLength 0 1 ≤ 2 :=
      finTwoOneWayGraph.shortestPathLength_le_weight_of_adj ⟨rfl, rfl⟩
    let π : WeightedDigraph.Node finTwoOneWayGraph → ℝ := fun u ↦ if u.val = 0 then 0 else 2
    have hπ : Quiver.IsFeasiblePotential finTwoOneWayGraph.arcWeight π := by
      intro u v e
      rcases e.down with ⟨hu, hv⟩
      dsimp only
      rw [WeightedDigraph.arcWeight_apply]
      simp [π, hu, hv, finTwoOneWayGraph]
    have hge := finTwoOneWayGraph.sub_le_shortestPathLength_of_isFeasiblePotential hπ h01
    simp only [π] at hge
    norm_num at hge
    linarith
  have hed01 : finTwoOneWayGraph.edist 0 1 = (2 : WithTop ℝ) := by
    rw [← finTwoOneWayGraph.coe_shortestPathLength_of_reachable h01, hspl01]
    norm_num
  exact ⟨h01, h10, hed01, hed10, hspl01, hspl10⟩

/-- Metric weight matrix on `Fin 3` (`0 ↔ 1 : 2`, `1 ↔ 2 : 3`, `0 ↔ 2 : 4`). -/
noncomputable def finThreeMetricWeight (i j : Fin 3) : ℝ :=
  if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 2
  else if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then 3
  else 4

/-- Nonnegativity of `finThreeMetricWeight` on distinct `Fin 3` nodes. -/
theorem finThreeMetricWeight_nonneg :
    ∀ ⦃i j : Fin 3⦄, i ≠ j → 0 ≤ finThreeMetricWeight i j := by
  intro i j _
  dsimp [finThreeMetricWeight]
  split_ifs <;> norm_num

private lemma finThreeMetricWeight_tri :
    ∀ ⦃i j k : Fin 3⦄, i ≠ j → j ≠ k → i ≠ k →
      finThreeMetricWeight i k ≤ finThreeMetricWeight i j + finThreeMetricWeight j k := by
  intro i j k hij hjk hik
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [finThreeMetricWeight] <;> norm_num

/-- Concrete `Fin 3` `completeWeightedDigraph` satisfying the triangle inequality. -/
noncomputable def finThreeMetricCompleteGraph : WeightedDigraph (Fin 3) :=
  completeWeightedDigraph (Fin 3) finThreeMetricWeight finThreeMetricWeight_nonneg

/-- Shortest-path lengths on `finThreeMetricCompleteGraph` match direct arc weights. -/
theorem finThreeMetricCompleteGraph_spec :
    finThreeMetricCompleteGraph.reachablePairs = Finset.univ ∧
      finThreeMetricCompleteGraph.shortestPathLength 0 2 = 4 ∧
      finThreeMetricCompleteGraph.shortestPathLength 0 1 = 2 := by
  refine ⟨completeWeightedDigraph_reachablePairs _ _, ?_, ?_⟩
  · rw [finThreeMetricCompleteGraph, completeWeightedDigraph_shortestPathLength_eq_of_triangle
      finThreeMetricWeight finThreeMetricWeight_nonneg finThreeMetricWeight_tri 0 2]
    simp [finThreeMetricWeight]
  · rw [finThreeMetricCompleteGraph, completeWeightedDigraph_shortestPathLength_eq_of_triangle
      finThreeMetricWeight finThreeMetricWeight_nonneg finThreeMetricWeight_tri 0 1]
    simp [finThreeMetricWeight]

/-- Shortcut weight matrix on `Fin 3` assigning `5` to `0 → 2` and `1` elsewhere. -/
noncomputable def finThreeShortcutWeight (i j : Fin 3) : ℝ :=
  if i.1 = 0 ∧ j.1 = 2 then 5 else 1

/-- Nonnegativity of `finThreeShortcutWeight` on distinct `Fin 3` nodes. -/
theorem finThreeShortcutWeight_nonneg :
    ∀ ⦃i j : Fin 3⦄, i ≠ j → 0 ≤ finThreeShortcutWeight i j := by
  intro i j _
  dsimp [finThreeShortcutWeight]
  split_ifs <;> norm_num

/-- Concrete `Fin 3` `completeWeightedDigraph` violating the triangle inequality (`w 0 2 = 5 > 2`),
demonstrating a strict 2-hop shortcut `0 → 1 → 2` of length `2`. -/
noncomputable def finThreeShortcutCompleteGraph : WeightedDigraph (Fin 3) :=
  completeWeightedDigraph (Fin 3) finThreeShortcutWeight finThreeShortcutWeight_nonneg

/-- On `finThreeShortcutCompleteGraph`, the shortest path from `0` to `2` uses `0 → 1 → 2` of
total length `2 < 5 = w 0 2`. -/
theorem finThreeShortcutCompleteGraph_spec :
    finThreeShortcutCompleteGraph.shortestPathLength 0 2 = 2 ∧
      finThreeShortcutCompleteGraph.shortestPathLength 0 2 <
        finThreeShortcutCompleteGraph.weight 0 2 := by
  let G := finThreeShortcutCompleteGraph
  have h01 : G.Adj 0 1 := by simp [G, finThreeShortcutCompleteGraph]
  have h12 : G.Adj 1 2 := by simp [G, finThreeShortcutCompleteGraph]
  let p01 : @Quiver.Path (WeightedDigraph.Node G) _ ⟨0⟩ ⟨1⟩ := Quiver.Path.nil.cons ⟨h01⟩
  let p12 : @Quiver.Path (WeightedDigraph.Node G) _ ⟨1⟩ ⟨2⟩ := Quiver.Path.nil.cons ⟨h12⟩
  have hle : G.shortestPathLength 0 2 ≤ 2 := by
    have hp := G.shortestPathLength_le_addWeight (p01.comp p12)
    have hp_val : (p01.comp p12).addWeight G.arcWeight = 2 := by
      simp only [p01, p12, Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons,
        Quiver.Path.addWeight_nil, zero_add, WeightedDigraph.arcWeight_apply]
      norm_num [G, finThreeShortcutCompleteGraph, finThreeShortcutWeight]
    linarith
  let π : WeightedDigraph.Node G → ℝ := fun u ↦ if u.val = 0 then 0 else if u.val = 1 then 1 else 2
  have hπ : Quiver.IsFeasiblePotential G.arcWeight π := by
    intro u v e
    rcases u with ⟨u⟩
    rcases v with ⟨v⟩
    dsimp only
    rw [WeightedDigraph.arcWeight_apply]
    fin_cases u <;> fin_cases v
    all_goals
      try exact absurd rfl e.down
    all_goals
      simp [π, G, finThreeShortcutCompleteGraph]
      norm_num [finThreeShortcutWeight]
  have hge := G.sub_le_shortestPathLength_of_isFeasiblePotential hπ
    (completeWeightedDigraph_reachable finThreeShortcutWeight finThreeShortcutWeight_nonneg 0 2)
  have hval : G.shortestPathLength 0 2 = 2 := by
    simp only [π] at hge
    norm_num at hge
    linarith
  have hw02 : G.weight 0 2 = 5 := by simp [G, finThreeShortcutCompleteGraph, finThreeShortcutWeight]
  exact ⟨hval, by linarith⟩

/-- Multi-province `Fin 5` hub assignment: `0` is the regional center, `1` and `3` are provincial
hubs, `2` belongs to province `1`, and `4` belongs to province `3`. -/
def finFiveMultiProvinceHub (i : Fin 5) : Fin 5 :=
  if i = 2 then 1 else if i = 4 then 3 else i

@[simp]
theorem finFiveMultiProvinceHub_idem (i : Fin 5) :
    finFiveMultiProvinceHub (finFiveMultiProvinceHub i) = finFiveMultiProvinceHub i := by
  fin_cases i <;> rfl

@[simp]
theorem finFiveMultiProvinceHub_reg : finFiveMultiProvinceHub 0 = 0 := rfl

/-- Symmetric positive `LC-graph` weights on `Fin 5`: `1.1` on hospital–hub links and `2.1` on
provincial–regional hub links. -/
noncomputable def finFiveLCWeight (i j : Fin 5) : ℝ :=
  if (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 4 ∧ j = 3) ∨ (i = 3 ∧ j = 4) then 1.1 else 2.1

/-- Nonnegativity of `finFiveLCWeight` along `finFiveMultiProvinceHub` links. -/
theorem finFiveLCWeight_nonneg :
    ∀ ⦃i j : Fin 5⦄, (logisticCenterDigraph finFiveMultiProvinceHub 0).Adj i j →
      0 ≤ finFiveLCWeight i j := by
  intro i j _
  dsimp [finFiveLCWeight]
  split_ifs <;> norm_num

/-- Concrete 5-node two-province `LC-graph` `2 ↔ 1 ↔ 0 ↔ 3 ↔ 4` with hospital-to-hub weight
`1.1` and provincial-to-regional weight `2.1`. -/
noncomputable def finFiveLCGraph : WeightedDigraph (Fin 5) :=
  logisticCenterWeightedDigraph finFiveMultiProvinceHub 0 finFiveLCWeight finFiveLCWeight_nonneg

/-- Exact connectivity, link counts (`4` undirected links, `8` directed arcs), and 4-hop
shortest-path length `6.4` between hospitals `2` and `4` in `finFiveLCGraph`. -/
theorem finFiveLCGraph_spec :
    ¬ finFiveLCGraph.Adj 2 4 ∧
      finFiveLCGraph.Reachable 2 4 ∧
      finFiveLCGraph.reachablePairs = Finset.univ ∧
      (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
        (logisticCenterDigraph finFiveMultiProvinceHub 0).Adj p.1 p.2).card = 8 ∧
      (logisticCenterDigraph finFiveMultiProvinceHub 0).toSimpleGraphInclusive.edgeFinset.card = 4 ∧
      finFiveLCGraph.shortestPathLength 2 4 = 6.4 := by
  have hn24 : ¬ finFiveLCGraph.Adj 2 4 := by
    simp [finFiveLCGraph, logisticCenterDigraph_adj, finFiveMultiProvinceHub]
  have hr24 : finFiveLCGraph.Reachable 2 4 :=
    logisticCenterWeightedDigraph_reachable finFiveMultiProvinceHub_idem 2 4
  have hrp : finFiveLCGraph.reachablePairs = Finset.univ :=
    logisticCenterWeightedDigraph_reachablePairs finFiveMultiProvinceHub_idem
  have harcs : (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
      (logisticCenterDigraph finFiveMultiProvinceHub 0).Adj p.1 p.2).card = 8 := by
    simpa using card_logisticCenterDigraph_arcs finFiveMultiProvinceHub 0
      finFiveMultiProvinceHub_idem finFiveMultiProvinceHub_reg
  have hedges :
      (logisticCenterDigraph finFiveMultiProvinceHub 0).toSimpleGraphInclusive.edgeFinset.card =
        4 := by
    simpa using card_logisticCenterDigraph_edgeFinset finFiveMultiProvinceHub 0
      finFiveMultiProvinceHub_idem finFiveMultiProvinceHub_reg
  have h21 : finFiveLCGraph.Adj 2 1 := Or.inl ⟨by decide, rfl⟩
  have h10 : finFiveLCGraph.Adj 1 0 := Or.inr (Or.inr (Or.inl ⟨rfl, by decide, rfl⟩))
  have h03 : finFiveLCGraph.Adj 0 3 := Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩))
  have h34 : finFiveLCGraph.Adj 3 4 := Or.inr (Or.inl ⟨by decide, rfl⟩)
  let p24 : @Quiver.Path (WeightedDigraph.Node finFiveLCGraph) _ ⟨2⟩ ⟨4⟩ :=
    (((Quiver.Path.nil.cons (PLift.up h21)).cons (PLift.up h10)).cons (PLift.up h03)).cons
      (PLift.up h34)
  have hle : finFiveLCGraph.shortestPathLength 2 4 ≤ 6.4 := by
    have hp := finFiveLCGraph.shortestPathLength_le_addWeight p24
    have hp_val : p24.addWeight finFiveLCGraph.arcWeight = 6.4 := by
      simp only [p24, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add,
        WeightedDigraph.arcWeight_apply]
      norm_num [finFiveLCGraph, finFiveLCWeight]
    linarith
  let π : WeightedDigraph.Node finFiveLCGraph → ℝ := fun u ↦
    if u.val = 2 then 0 else if u.val = 1 then 1.1 else if u.val = 0 then 3.2
    else if u.val = 3 then 5.3 else 6.4
  have hπ : Quiver.IsFeasiblePotential finFiveLCGraph.arcWeight π := by
    intro u v e
    rcases u with ⟨u⟩
    rcases v with ⟨v⟩
    have hadj : (logisticCenterDigraph finFiveMultiProvinceHub 0).Adj u v := e.down
    dsimp only
    rw [WeightedDigraph.arcWeight_apply]
    fin_cases u <;> fin_cases v
    all_goals
      try
        (exfalso
         revert hadj
         decide)
    all_goals
      simp [π, finFiveLCGraph]
      norm_num [finFiveLCWeight]
  have hge := finFiveLCGraph.sub_le_shortestPathLength_of_isFeasiblePotential hπ hr24
  have hspl : finFiveLCGraph.shortestPathLength 2 4 = 6.4 := by
    simp only [π] at hge
    norm_num at hge
    linarith
  exact ⟨hn24, hr24, hrp, harcs, hedges, hspl⟩

/-- Single-province Madrid `LC-graph` specification on `Fin 51`: `50` undirected links, `100`
directed arcs, and universal reachability. -/
theorem madridSingleHubLC_spec (regHub : Fin 51) :
    (logisticCenterDigraph (fun _ ↦ regHub) regHub).toSimpleGraphInclusive.edgeFinset.card = 50 ∧
      (Finset.univ.filter fun p : Fin 51 × Fin 51 ↦
        (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj p.1 p.2).card = 100 ∧
      ∀ i j : Fin 51,
        (logisticCenterWeightedDigraph (fun _ ↦ regHub) regHub (fun _ _ ↦ 1)
          (fun _ _ _ ↦ zero_le_one)).Reachable i j := by
  refine ⟨?_, ?_, logisticCenterWeightedDigraph_reachable (fun _ ↦ rfl)⟩
  · simpa using card_logisticCenterDigraph_edgeFinset (fun _ ↦ regHub) regHub (fun _ ↦ rfl) rfl
  · simpa using card_logisticCenterDigraph_arcs (fun _ ↦ regHub) regHub (fun _ ↦ rfl) rfl

/-- Concrete 106-node, 8-province Andalucía-scale hub assignment: node `0` is the regional center,
nodes `1..8` are the 8 provincial centers, and nodes `9..105` are assigned to provinces `1..8`. -/
def andaluciaSampleHub (i : Fin 106) : Fin 106 :=
  if i.1 < 9 then i else ⟨((i.1 - 9) % 8) + 1, by omega⟩

/-- Idempotence of `andaluciaSampleHub`. -/
theorem andaluciaSampleHub_idem (i : Fin 106) :
    andaluciaSampleHub (andaluciaSampleHub i) = andaluciaSampleHub i := by
  by_cases h1 : i.1 < 9
  · simp [andaluciaSampleHub, h1]
  · have hlt : (i.1 - 9) % 8 + 1 < 9 := by omega
    simp [andaluciaSampleHub, h1, hlt]

/-- Regional center `0` is fixed by `andaluciaSampleHub`. -/
theorem andaluciaSampleHub_reg : andaluciaSampleHub 0 = 0 := by
  simp [andaluciaSampleHub]

/-- Multi-province Andalucía `LC-graph` specification on `Fin 106`: `105` undirected links (`210`
directed arcs) and universal reachability. -/
theorem andaluciaSampleLC_spec :
    (logisticCenterDigraph andaluciaSampleHub 0).toSimpleGraphInclusive.edgeFinset.card = 105 ∧
      (Finset.univ.filter fun p : Fin 106 × Fin 106 ↦
        (logisticCenterDigraph andaluciaSampleHub 0).Adj p.1 p.2).card = 210 ∧
      ∀ i j : Fin 106,
        (logisticCenterWeightedDigraph andaluciaSampleHub 0 (fun _ _ ↦ 1)
          (fun _ _ _ ↦ zero_le_one)).Reachable i j := by
  refine ⟨?_, ?_, logisticCenterWeightedDigraph_reachable andaluciaSampleHub_idem⟩
  · simpa using card_logisticCenterDigraph_edgeFinset andaluciaSampleHub 0
      andaluciaSampleHub_idem andaluciaSampleHub_reg
  · simpa using card_logisticCenterDigraph_arcs andaluciaSampleHub 0
      andaluciaSampleHub_idem andaluciaSampleHub_reg

end Witnesses

end Papers.arxiv_2012_02062
