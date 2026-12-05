module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "Minimal Prime Graphs of Finite Solvable Groups",
   arXiv:2011.10403v1, https://arxiv.org/abs/2011.10403v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Fintype.Sum

import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Core Definitions for Minimal Prime Graphs of Finite Solvable Groups

This module defines the fundamental graph classes and constructions studied in Florez, Higgins,
Huang, Keller, and Shen, *Minimal Prime Graphs of Solvable Groups* (`arXiv:2011.10403`), stated
directly on Mathlib's `SimpleGraph`:

- Solvable group prime graphs (`IsSolvablePrimeGraph`: complement is triangle-free and
  $3$-colorable, matching the graph-theoretic characterization of Gruber–Keller–Lewis–Naughton–
  Strasser, 2015).
- Minimally connected prime graphs (`IsMCPG`, $\hat{\mathcal{G}}$) and minimal prime graphs
  (`IsMPG`, $\mathcal{G}$).
- Complete bridge graphs (`completeBridgeGraph m n`, $B_{m,n}$) and the class $\mathcal{C}$ of
  MCPG complete bridge graphs (`IsMCPGBridge`).
- Single-vertex graph generation (`Generates`), vertex extension (`extendVertex`), and true-twin
  vertex duplication (`duplicateVertex`).
- Possibly disconnected minimal prime graphs (`IsPDMPG`, $\tilde{\mathcal{G}}$) and maximal
  triangle-free $3$-colorable graphs (`IsMaxTriFreeThreeColorable`, $\mathcal{H}$).

Every definition is paired with complete `_def`, `_iff`, adjacency, complement-duality, and
graph-isomorphism invariance lemmas so downstream modules never need to unfold definitions.

## Main declarations

- `IsSolvablePrimeGraph`, `IsMCPG`, `IsMPG`, `IsPDMPG`, `IsMaxTriFreeThreeColorable`
- `completeBridgeGraph`, `IsMCPGBridge`
- `Generates`, `extendVertex`, `duplicateVertex`
- Complement/edge-deletion duality lemmas (`compl_deleteEdges_singleton`, reusing
  `SimpleGraph.Iso.compl`)
- Isomorphism invariance (`iso_isSolvablePrimeGraph_iff`, `iso_isMCPG_iff`, `iso_isMPG_iff`,
  `iso_isPDMPG_iff`, `iso_isMaxTriFreeThreeColorable_iff`, `iso_isMCPGBridge_iff`)

## Source correspondence

- `Graph_Theory.tex` (`arXiv:2011.10403`):
  - Section 2 (L237–244): `IsMCPG`.
  - Section 2 (`\label{complete bridge}`, L249–252): `completeBridgeGraph`, `IsMCPGBridge` (L305).
  - Section 2 (L325–333): `IsMPG`.
  - Section 3 (L394–396): `Generates`, `extendVertex`, `duplicateVertex`.
  - Section 8 (L987–995): `IsPDMPG`.
  - Section 8 (L1026–1033): `IsMaxTriFreeThreeColorable`.
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

/-! ### 1. Edge deletion, edge addition, and complement duality -/

section EdgeDuality

variable {V W : Type*}

/-- Complementing a graph after deleting a single edge `{u, v}` yields the complement with the
edge `{u, v}` added. -/
theorem compl_deleteEdges_singleton (G : SimpleGraph V) (u v : V) :
    (G.deleteEdges {s(u, v)})ᶜ = Gᶜ ⊔ SimpleGraph.edge u v := by
  ext x y
  simp only [compl_adj, deleteEdges_adj, Set.mem_singleton_iff, sup_adj, edge_adj, Sym2.eq_iff]
  by_cases hxy : x = y
  · simp [hxy]
  · tauto

/-- Deleting a single edge `{u, v}` is strictly below `G` whenever `G.Adj u v`. -/
theorem deleteEdges_singleton_lt {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.deleteEdges {s(u, v)} < G := by
  refine lt_of_le_of_ne (deleteEdges_le _) fun heq ↦ ?_
  have h1 : (G.deleteEdges {s(u, v)}).Adj u v := heq.symm ▸ h
  exact (deleteEdges_adj.mp h1).2 rfl

/-- Adding a missing edge `{u, v}` produces a strictly larger graph whenever `u ≠ v` and
`¬ G.Adj u v`. -/
theorem lt_sup_edge {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G < G ⊔ SimpleGraph.edge u v := by
  refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
  have h1 : (G ⊔ SimpleGraph.edge u v).Adj u v :=
    Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  exact hnadj (heq ▸ h1)


/-- Transporting `deleteEdges {s(u, v)}` across a graph isomorphism `e : G ≃g H`. -/
def isoDeleteEdges {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    G.deleteEdges {s(u, v)} ≃g H.deleteEdges {s(e u, e v)} where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    simp only [deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv, e.map_rel_iff,
      Sym2.eq_iff, e.injective.eq_iff]

/-- Transporting `G ⊔ edge u v` across a graph isomorphism `e : G ≃g H`. -/
def isoSupEdge {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    G ⊔ SimpleGraph.edge u v ≃g H ⊔ SimpleGraph.edge (e u) (e v) where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    simp only [sup_adj, edge_adj, RelIso.coe_fn_toEquiv, e.map_rel_iff, ne_eq, e.injective.eq_iff]

/-- Graph isomorphisms preserve `CliqueFree n`. -/
theorem iso_cliqueFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n : ℕ} :
    G.CliqueFree n ↔ H.CliqueFree n := by
  constructor <;> intro h s hs
  · have hs' : G.IsNClique n (s.map e.symm.toEquiv.toEmbedding) := by
      refine ⟨?_, by simp [hs.card_eq]⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact e.symm.map_rel_iff.mpr (hs.isClique ha hb (fun hab ↦ hxy (congrArg e.symm hab)))
    exact h _ hs'
  · have hs' : H.IsNClique n (s.map e.toEquiv.toEmbedding) := by
      refine ⟨?_, by simp [hs.card_eq]⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact e.map_rel_iff.mpr (hs.isClique ha hb (fun hab ↦ hxy (congrArg e hab)))
    exact h _ hs'

/-- Graph isomorphisms preserve `Colorable n`. -/
theorem iso_colorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n : ℕ} :
    G.Colorable n ↔ H.Colorable n :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

/-- Triangle-freeness is equivalent to having no triple of pairwise adjacent vertices. -/
theorem cliqueFree_three_iff_no_triangle {G : SimpleGraph V} :
    G.CliqueFree 3 ↔ ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
  classical
  constructor
  · intro h u v w huv hvw huw
    have hne_uv : u ≠ v := G.ne_of_adj huv
    have hne_vw : v ≠ w := G.ne_of_adj hvw
    have hne_uw : u ≠ w := G.ne_of_adj huw
    have hcl : G.IsNClique 3 ({u, v, w} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact huv
        · exact huw
        · exact huv.symm
        · exact (hab rfl).elim
        · exact hvw
        · exact huw.symm
        · exact hvw.symm
        · exact (hab rfl).elim
      · rw [Finset.card_insert_of_notMem (by simp [hne_uv, hne_uw]),
          Finset.card_insert_of_notMem (by simp [hne_vw]), Finset.card_singleton]
    exact h _ hcl
  · intro h s hs
    obtain ⟨u, v, w, huv, huw, hvw, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
    have hu : u ∈ (s : Set V) := by simp [hs_eq]
    have hv : v ∈ (s : Set V) := by simp [hs_eq]
    have hw : w ∈ (s : Set V) := by simp [hs_eq]
    exact h u v w (hs.isClique hu hv huv) (hs.isClique hv hw hvw) (hs.isClique hu hw huw)

/-- Adding an edge `{u, v}` to a triangle-free graph `G` creates a triangle if and only if `u`
and `v` share a common neighbor in `G`. -/
theorem cliqueFree_three_sup_edge_iff {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {u v : V} (hne : u ≠ v) :
    (G ⊔ SimpleGraph.edge u v).CliqueFree 3 ↔ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w) := by
  rw [cliqueFree_three_iff_no_triangle]
  constructor
  · intro h w ⟨huw, hvw⟩
    exact h u v w (Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))
      (Or.inl hvw) (Or.inl huw)
  · intro h a b c hab hbc hac
    have hno := cliqueFree_three_iff_no_triangle.mp hG
    have aux : ∀ x y z : V, (SimpleGraph.edge u v).Adj x y →
        (G ⊔ SimpleGraph.edge u v).Adj y z → (G ⊔ SimpleGraph.edge u v).Adj x z → False := by
      intro x y z hxy hyz hxz
      rw [edge_adj] at hxy
      have hne_xz : x ≠ z := (G ⊔ SimpleGraph.edge u v).ne_of_adj hxz
      have hne_yz : y ≠ z := (G ⊔ SimpleGraph.edge u v).ne_of_adj hyz
      have hxzG : G.Adj x z := by
        rcases hxz with h1 | h2
        · exact h1
        · rw [edge_adj] at h2
          rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact (hne_yz h4.symm).elim
          · exact (hxy.2 h3).elim
          · exact (hxy.2 h3).elim
          · exact (hne_yz h4.symm).elim
      have hyzG : G.Adj y z := by
        rcases hyz with h1 | h2
        · exact h1
        · rw [edge_adj] at h2
          rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact (hxy.2 h3.symm).elim
          · exact (hne_xz h4.symm).elim
          · exact (hne_xz h4.symm).elim
          · exact (hxy.2 h3.symm).elim
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h z ⟨hxzG, hyzG⟩
      · exact h z ⟨hyzG, hxzG⟩
    rcases hab with habG | habE
    · rcases hbc with hbcG | hbcE
      · rcases hac with hacG | hacE
        · exact hno a b c habG hbcG hacG
        · exact aux a c b hacE (Or.inl hbcG.symm) (Or.inl habG)
      · exact aux b c a hbcE hac.symm (Or.inl habG.symm)
    · exact aux a b c habE hbc hac

/-- Monotonicity of `CliqueFree n` (downward closed under subgraphs). -/
theorem cliqueFree_of_le {G H : SimpleGraph V} (hle : G ≤ H) {n : ℕ} (hH : H.CliqueFree n) :
    G.CliqueFree n :=
  fun s hs ↦ hH s (hs.mono hle)

/-- Monotonicity of `Colorable n` (downward closed under subgraphs). -/
theorem colorable_of_le {G H : SimpleGraph V} (hle : G ≤ H) {n : ℕ} (hH : H.Colorable n) :
    G.Colorable n :=
  hH.elim fun c ↦ ⟨c.comp (Hom.ofLE hle)⟩

/-- Every `2`-colorable graph is triangle-free. -/
theorem cliqueFree_three_of_colorable_two {G : SimpleGraph V} (h : G.Colorable 2) :
    G.CliqueFree 3 := by
  obtain ⟨c⟩ := h
  rw [cliqueFree_three_iff_no_triangle]
  intro u v w huv hvw huw
  have h1 : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid huv)
  have h2 : (c v).val ≠ (c w).val := Fin.val_ne_of_ne (c.valid hvw)
  have h3 : (c u).val ≠ (c w).val := Fin.val_ne_of_ne (c.valid huw)
  have hu := (c u).isLt
  have hv := (c v).isLt
  have hw := (c w).isLt
  omega

/-- Every `2`-colorable graph is `3`-colorable. -/
theorem colorable_three_of_colorable_two {G : SimpleGraph V} (h : G.Colorable 2) :
    G.Colorable 3 :=
  h.mono (by omega)

end EdgeDuality

/-! ### 2. Solvable prime graphs, MCPGs, MPGs, PDMPGs, and maximal triangle-free 3-colorable -/

section GraphClasses

variable {V W : Type*}

/-- A finite simple graph `G` is a *solvable group prime graph* (in the graph-theoretic
characterization of Gruber–Keller–Lewis–Naughton–Strasser, 2015) if its complement `Gᶜ` is
triangle-free and `3`-colorable. -/
def IsSolvablePrimeGraph (G : SimpleGraph V) : Prop :=
  Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3

/-- Definitional expansion of `IsSolvablePrimeGraph`. -/
theorem isSolvablePrimeGraph_def (G : SimpleGraph V) :
    IsSolvablePrimeGraph G = (Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3) := by
  rfl

/-- Characterization of `IsSolvablePrimeGraph`. -/
@[simp]
theorem isSolvablePrimeGraph_iff (G : SimpleGraph V) :
    IsSolvablePrimeGraph G ↔ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 := by
  rfl

/-- Any supergraph of a solvable prime graph on the same vertex set is a solvable prime graph. -/
theorem IsSolvablePrimeGraph.mono {G H : SimpleGraph V} (hG : IsSolvablePrimeGraph G)
    (hle : G ≤ H) : IsSolvablePrimeGraph H := by
  rw [isSolvablePrimeGraph_iff] at hG ⊢
  have hc : Hᶜ ≤ Gᶜ := compl_le_compl hle
  exact ⟨cliqueFree_of_le hc hG.1, colorable_of_le hc hG.2⟩

/-- Graph isomorphisms preserve `IsSolvablePrimeGraph`. -/
theorem iso_isSolvablePrimeGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsSolvablePrimeGraph G ↔ IsSolvablePrimeGraph H := by
  have ec : Gᶜ ≃g Hᶜ := SimpleGraph.Iso.compl e
  rw [isSolvablePrimeGraph_iff, isSolvablePrimeGraph_iff]
  exact and_congr (iso_cliqueFree_iff ec) (iso_colorable_iff ec)

/-- A *minimally connected prime graph* (MCPG, class $\hat{\mathcal{G}}$) is a finite simple graph
on at least two vertices that is connected, has a triangle-free `3`-colorable complement, and loses
at least one of these three properties upon deleting any edge. -/
def IsMCPG [Fintype V] (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧ G.Connected ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
    ∀ u v : V, G.Adj u v →
      ¬ ((G.deleteEdges {s(u, v)}).Connected ∧
        (G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧
        (G.deleteEdges {s(u, v)})ᶜ.Colorable 3)

/-- Definitional expansion of `IsMCPG`. -/
theorem isMCPG_def [Fintype V] (G : SimpleGraph V) :
    IsMCPG G =
      (2 ≤ Fintype.card V ∧ G.Connected ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
        ∀ u v : V, G.Adj u v →
          ¬ ((G.deleteEdges {s(u, v)}).Connected ∧
            (G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧
            (G.deleteEdges {s(u, v)})ᶜ.Colorable 3)) := by
  rfl

/-- Characterization of `IsMCPG`. -/
theorem isMCPG_iff [Fintype V] (G : SimpleGraph V) :
    IsMCPG G ↔
      2 ≤ Fintype.card V ∧ G.Connected ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
        ∀ u v : V, G.Adj u v →
          ¬ ((G.deleteEdges {s(u, v)}).Connected ∧
            (G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧
            (G.deleteEdges {s(u, v)})ᶜ.Colorable 3) := by
  rfl

/-- Every MCPG is a solvable prime graph. -/
theorem IsMCPG.isSolvablePrimeGraph [Fintype V] {G : SimpleGraph V} (h : IsMCPG G) :
    IsSolvablePrimeGraph G := by
  rw [isMCPG_iff] at h
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- Every MCPG has at least two vertices. -/
theorem IsMCPG.two_le_card [Fintype V] {G : SimpleGraph V} (h : IsMCPG G) :
    2 ≤ Fintype.card V :=
  (isMCPG_iff G).mp h |>.1

/-- Every MCPG is connected. -/
theorem IsMCPG.connected [Fintype V] {G : SimpleGraph V} (h : IsMCPG G) : G.Connected :=
  (isMCPG_iff G).mp h |>.2.1

/-- Graph isomorphisms preserve `IsMCPG`. -/
theorem iso_isMCPG_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMCPG G ↔ IsMCPG H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hconn : G.Connected ↔ H.Connected := e.connected_iff
  have ec : Gᶜ ≃g Hᶜ := SimpleGraph.Iso.compl e
  have hcf : Gᶜ.CliqueFree 3 ↔ Hᶜ.CliqueFree 3 := iso_cliqueFree_iff ec
  have hcol : Gᶜ.Colorable 3 ↔ Hᶜ.Colorable 3 := iso_colorable_iff ec
  rw [isMCPG_iff, isMCPG_iff, hcard, hconn, hcf, hcol]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin x y hxy hbad
    have hxy' : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hxy
    have ed : G.deleteEdges {s(e.symm x, e.symm y)} ≃g H.deleteEdges {s(x, y)} := by
      simpa using isoDeleteEdges e (e.symm x) (e.symm y)
    exact hmin (e.symm x) (e.symm y) hxy'
      ⟨ed.connected_iff.mpr hbad.1,
        (iso_cliqueFree_iff (SimpleGraph.Iso.compl ed)).mpr hbad.2.1,
        (iso_colorable_iff (SimpleGraph.Iso.compl ed)).mpr hbad.2.2⟩
  · intro hmin u v huv hbad
    have huv' : H.Adj (e u) (e v) := e.map_rel_iff.mpr huv
    have ed : G.deleteEdges {s(u, v)} ≃g H.deleteEdges {s(e u, e v)} := isoDeleteEdges e u v
    exact hmin (e u) (e v) huv'
      ⟨ed.connected_iff.mp hbad.1,
        (iso_cliqueFree_iff (SimpleGraph.Iso.compl ed)).mp hbad.2.1,
        (iso_colorable_iff (SimpleGraph.Iso.compl ed)).mp hbad.2.2⟩

/-- A *minimal prime graph* (MPG, class $\mathcal{G}$) is a finite simple graph on at least two
vertices that is connected, has a triangle-free `3`-colorable complement, and whose complement
loses triangle-freeness or `3`-colorability upon deleting any edge. -/
def IsMPG [Fintype V] (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧ G.Connected ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
    ∀ u v : V, G.Adj u v →
      ¬ ((G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧ (G.deleteEdges {s(u, v)})ᶜ.Colorable 3)

/-- Definitional expansion of `IsMPG`. -/
theorem isMPG_def [Fintype V] (G : SimpleGraph V) :
    IsMPG G =
      (2 ≤ Fintype.card V ∧ G.Connected ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
        ∀ u v : V, G.Adj u v →
          ¬ ((G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧
            (G.deleteEdges {s(u, v)})ᶜ.Colorable 3)) := by
  rfl

/-- Characterization of `IsMPG`. -/
theorem isMPG_iff [Fintype V] (G : SimpleGraph V) :
    IsMPG G ↔
      2 ≤ Fintype.card V ∧ G.Connected ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
        ∀ u v : V, G.Adj u v →
          ¬ ((G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧
            (G.deleteEdges {s(u, v)})ᶜ.Colorable 3) := by
  rfl

/-- Every MPG is a solvable prime graph. -/
theorem IsMPG.isSolvablePrimeGraph [Fintype V] {G : SimpleGraph V} (h : IsMPG G) :
    IsSolvablePrimeGraph G := by
  rw [isMPG_iff] at h
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- Every MPG has at least two vertices. -/
theorem IsMPG.two_le_card [Fintype V] {G : SimpleGraph V} (h : IsMPG G) :
    2 ≤ Fintype.card V :=
  (isMPG_iff G).mp h |>.1

/-- Every MPG is connected. -/
theorem IsMPG.connected [Fintype V] {G : SimpleGraph V} (h : IsMPG G) : G.Connected :=
  (isMPG_iff G).mp h |>.2.1

/-- Graph isomorphisms preserve `IsMPG`. -/
theorem iso_isMPG_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMPG G ↔ IsMPG H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hconn : G.Connected ↔ H.Connected := e.connected_iff
  have ec : Gᶜ ≃g Hᶜ := SimpleGraph.Iso.compl e
  have hcf : Gᶜ.CliqueFree 3 ↔ Hᶜ.CliqueFree 3 := iso_cliqueFree_iff ec
  have hcol : Gᶜ.Colorable 3 ↔ Hᶜ.Colorable 3 := iso_colorable_iff ec
  rw [isMPG_iff, isMPG_iff, hcard, hconn, hcf, hcol]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin x y hxy hbad
    have hxy' : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hxy
    have ed : G.deleteEdges {s(e.symm x, e.symm y)} ≃g H.deleteEdges {s(x, y)} := by
      simpa using isoDeleteEdges e (e.symm x) (e.symm y)
    exact hmin (e.symm x) (e.symm y) hxy'
      ⟨(iso_cliqueFree_iff (SimpleGraph.Iso.compl ed)).mpr hbad.1,
        (iso_colorable_iff (SimpleGraph.Iso.compl ed)).mpr hbad.2⟩
  · intro hmin u v huv hbad
    have huv' : H.Adj (e u) (e v) := e.map_rel_iff.mpr huv
    have ed : G.deleteEdges {s(u, v)} ≃g H.deleteEdges {s(e u, e v)} := isoDeleteEdges e u v
    exact hmin (e u) (e v) huv'
      ⟨(iso_cliqueFree_iff (SimpleGraph.Iso.compl ed)).mp hbad.1,
        (iso_colorable_iff (SimpleGraph.Iso.compl ed)).mp hbad.2⟩

/-- A *possibly disconnected minimal prime graph* (PDMPG, class $\tilde{\mathcal{G}}$) is a finite
simple graph on at least two vertices whose complement is triangle-free and `3`-colorable, and
such that deleting any edge violates triangle-freeness or `3`-colorability of the complement. -/
def IsPDMPG [Fintype V] (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
    ∀ u v : V, G.Adj u v →
      ¬ ((G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧ (G.deleteEdges {s(u, v)})ᶜ.Colorable 3)

/-- Definitional expansion of `IsPDMPG`. -/
theorem isPDMPG_def [Fintype V] (G : SimpleGraph V) :
    IsPDMPG G =
      (2 ≤ Fintype.card V ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
        ∀ u v : V, G.Adj u v →
          ¬ ((G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧
            (G.deleteEdges {s(u, v)})ᶜ.Colorable 3)) := by
  rfl

/-- Characterization of `IsPDMPG`. -/
theorem isPDMPG_iff [Fintype V] (G : SimpleGraph V) :
    IsPDMPG G ↔
      2 ≤ Fintype.card V ∧ Gᶜ.CliqueFree 3 ∧ Gᶜ.Colorable 3 ∧
        ∀ u v : V, G.Adj u v →
          ¬ ((G.deleteEdges {s(u, v)})ᶜ.CliqueFree 3 ∧
            (G.deleteEdges {s(u, v)})ᶜ.Colorable 3) := by
  rfl

/-- An MPG is precisely a connected PDMPG. -/
theorem isMPG_iff_isPDMPG_and_connected [Fintype V] (G : SimpleGraph V) :
    IsMPG G ↔ IsPDMPG G ∧ G.Connected := by
  rw [isMPG_iff, isPDMPG_iff]; tauto

/-- Graph isomorphisms preserve `IsPDMPG`. -/
theorem iso_isPDMPG_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsPDMPG G ↔ IsPDMPG H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have ec : Gᶜ ≃g Hᶜ := SimpleGraph.Iso.compl e
  rw [isPDMPG_iff, isPDMPG_iff, hcard, iso_cliqueFree_iff ec, iso_colorable_iff ec]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin x y hxy hbad
    have ed : G.deleteEdges {s(e.symm x, e.symm y)} ≃g H.deleteEdges {s(x, y)} := by
      simpa using isoDeleteEdges e (e.symm x) (e.symm y)
    exact hmin (e.symm x) (e.symm y) (e.symm.map_rel_iff.mpr hxy)
      ⟨(iso_cliqueFree_iff (SimpleGraph.Iso.compl ed)).mpr hbad.1,
        (iso_colorable_iff (SimpleGraph.Iso.compl ed)).mpr hbad.2⟩
  · intro hmin u v huv hbad
    have ed : G.deleteEdges {s(u, v)} ≃g H.deleteEdges {s(e u, e v)} := isoDeleteEdges e u v
    exact hmin (e u) (e v) (e.map_rel_iff.mpr huv)
      ⟨(iso_cliqueFree_iff (SimpleGraph.Iso.compl ed)).mp hbad.1,
        (iso_colorable_iff (SimpleGraph.Iso.compl ed)).mp hbad.2⟩

/-- A *maximal triangle-free, `3`-colorable graph* (class $\mathcal{H}$) is a simple graph `G`
that is triangle-free and `3`-colorable, and such that adding any missing edge violates
triangle-freeness or `3`-colorability. -/
def IsMaxTriFreeThreeColorable (G : SimpleGraph V) : Prop :=
  G.CliqueFree 3 ∧ G.Colorable 3 ∧
    ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ¬ ((G ⊔ SimpleGraph.edge u v).CliqueFree 3 ∧ (G ⊔ SimpleGraph.edge u v).Colorable 3)

/-- Definitional expansion of `IsMaxTriFreeThreeColorable`. -/
theorem isMaxTriFreeThreeColorable_def (G : SimpleGraph V) :
    IsMaxTriFreeThreeColorable G =
      (G.CliqueFree 3 ∧ G.Colorable 3 ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v →
          ¬ ((G ⊔ SimpleGraph.edge u v).CliqueFree 3 ∧
            (G ⊔ SimpleGraph.edge u v).Colorable 3)) := by
  rfl

/-- Characterization of `IsMaxTriFreeThreeColorable`. -/
theorem isMaxTriFreeThreeColorable_iff (G : SimpleGraph V) :
    IsMaxTriFreeThreeColorable G ↔
      G.CliqueFree 3 ∧ G.Colorable 3 ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v →
          ¬ ((G ⊔ SimpleGraph.edge u v).CliqueFree 3 ∧
            (G ⊔ SimpleGraph.edge u v).Colorable 3) := by
  rfl

/-- Order-theoretic characterization: `IsMaxTriFreeThreeColorable G` is equivalent to maximality
among triangle-free `3`-colorable graphs on `V`. -/
theorem isMaxTriFreeThreeColorable_iff_maximal (G : SimpleGraph V) :
    IsMaxTriFreeThreeColorable G ↔
      Maximal (fun H : SimpleGraph V ↦ H.CliqueFree 3 ∧ H.Colorable 3) G := by
  rw [isMaxTriFreeThreeColorable_iff, maximal_iff]
  constructor
  · rintro ⟨hcf, hcol, hmax⟩
    refine ⟨⟨hcf, hcol⟩, fun H ⟨hHcf, hHcol⟩ hGH ↦ ?_⟩
    by_contra hne
    have hnotle : ¬ H ≤ G := fun hHG ↦ hne (le_antisymm hGH hHG)
    rw [SimpleGraph.le_iff_adj] at hnotle
    push Not at hnotle
    obtain ⟨u, v, huvH, huvG⟩ := hnotle
    have hsup : G ⊔ SimpleGraph.edge u v ≤ H := by
      refine sup_le hGH fun x y hxy ↦ ?_
      rw [edge_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huvH
      · exact huvH.symm
    exact hmax u v (H.ne_of_adj huvH) huvG
      ⟨cliqueFree_of_le hsup hHcf, colorable_of_le hsup hHcol⟩
  · rintro ⟨⟨hcf, hcol⟩, hmax⟩
    refine ⟨hcf, hcol, fun u v hne hnadj hbad ↦ ?_⟩
    have heq := hmax hbad le_sup_left
    have hadj : (G ⊔ SimpleGraph.edge u v).Adj u v :=
      Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    exact hnadj (heq ▸ hadj)

/-- Graph isomorphisms preserve `IsMaxTriFreeThreeColorable`. -/
theorem iso_isMaxTriFreeThreeColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsMaxTriFreeThreeColorable G ↔ IsMaxTriFreeThreeColorable H := by
  rw [isMaxTriFreeThreeColorable_iff, isMaxTriFreeThreeColorable_iff,
    iso_cliqueFree_iff e, iso_colorable_iff e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hmax x y hne hnadj hbad
    have es : G ⊔ SimpleGraph.edge (e.symm x) (e.symm y) ≃g H ⊔ SimpleGraph.edge x y := by
      simpa using isoSupEdge e (e.symm x) (e.symm y)
    exact hmax (e.symm x) (e.symm y) (e.symm.injective.ne hne)
      (fun hadj ↦ hnadj (by simpa using e.map_rel_iff.mpr hadj))
      ⟨(iso_cliqueFree_iff es).mpr hbad.1, (iso_colorable_iff es).mpr hbad.2⟩
  · intro hmax u v hne hnadj hbad
    have es : G ⊔ SimpleGraph.edge u v ≃g H ⊔ SimpleGraph.edge (e u) (e v) := isoSupEdge e u v
    exact hmax (e u) (e v) (e.injective.ne hne)
      (fun hadj ↦ hnadj (e.map_rel_iff.mp hadj))
      ⟨(iso_cliqueFree_iff es).mp hbad.1, (iso_colorable_iff es).mp hbad.2⟩

/-- Every triangle-free `3`-colorable graph on a finite vertex type extends to a maximal
triangle-free `3`-colorable graph. -/
theorem exists_le_isMaxTriFreeThreeColorable [Finite V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (hcol : G.Colorable 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ IsMaxTriFreeThreeColorable H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let F : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ G ≤ H ∧ H.CliqueFree 3 ∧ H.Colorable 3
  have hGmem : G ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hcf, hcol⟩
  obtain ⟨H, hHmem, hHmax⟩ := Finset.exists_max_image F (fun K ↦ K.edgeFinset.card) ⟨G, hGmem⟩
  obtain ⟨_, hGH, hHcf, hHcol⟩ := Finset.mem_filter.mp hHmem
  refine ⟨H, hGH, (isMaxTriFreeThreeColorable_iff_maximal H).mpr ⟨⟨hHcf, hHcol⟩, ?_⟩⟩
  intro K ⟨hKcf, hKcol⟩ hHK
  have hKmem : K ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGH.trans hHK, hKcf, hKcol⟩
  have hsub : H.edgeFinset ⊆ K.edgeFinset := edgeFinset_mono hHK
  have hcard : K.edgeFinset.card ≤ H.edgeFinset.card := hHmax K hKmem
  have heq : H.edgeFinset = K.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard
  intro u v huv
  have hmem : s(u, v) ∈ H.edgeFinset := heq ▸ (K.mem_edgeFinset.mpr (K.mem_edgeSet.mpr huv))
  exact H.mem_edgeSet.mp (H.mem_edgeFinset.mp hmem)

end GraphClasses

/-! ### 3. Complete bridge graphs $B_{m,n}$ and class $\mathcal{C}$ -/

section CompleteBridge

/-- The *complete bridge graph* $B_{m,n}$ on `Fin m ⊕ Fin n`: the left `m` vertices form a clique,
the right `n` vertices form a clique, and a single bridge edge joins `Sum.inl ⟨0, _⟩` to
`Sum.inr ⟨0, _⟩`. -/
def completeBridgeGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => i ≠ j
    | .inl i, .inr j => i.val = 0 ∧ j.val = 0
    | .inr j, .inl i => i.val = 0 ∧ j.val = 0
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simpa [ne_comm] using h⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

/-- Adjacency between two left vertices in `completeBridgeGraph m n`. -/
@[simp]
theorem completeBridgeGraph_adj_inl_inl (m n : ℕ) (i j : Fin m) :
    (completeBridgeGraph m n).Adj (.inl i) (.inl j) ↔ i ≠ j := by
  rfl

/-- Adjacency between two right vertices in `completeBridgeGraph m n`. -/
@[simp]
theorem completeBridgeGraph_adj_inr_inr (m n : ℕ) (i j : Fin n) :
    (completeBridgeGraph m n).Adj (.inr i) (.inr j) ↔ i ≠ j := by
  rfl

/-- Adjacency between a left vertex and a right vertex in `completeBridgeGraph m n`. -/
@[simp]
theorem completeBridgeGraph_adj_inl_inr (m n : ℕ) (i : Fin m) (j : Fin n) :
    (completeBridgeGraph m n).Adj (.inl i) (.inr j) ↔ i.val = 0 ∧ j.val = 0 := by
  rfl

/-- Adjacency between a right vertex and a left vertex in `completeBridgeGraph m n`. -/
@[simp]
theorem completeBridgeGraph_adj_inr_inl (m n : ℕ) (j : Fin n) (i : Fin m) :
    (completeBridgeGraph m n).Adj (.inr j) (.inl i) ↔ i.val = 0 ∧ j.val = 0 := by
  rfl

/-- Decidable adjacency instance for `completeBridgeGraph m n`. -/
instance instDecidableRelCompleteBridgeGraphAdj (m n : ℕ) :
    DecidableRel (completeBridgeGraph m n).Adj := fun x y ↦ by
  cases x <;> cases y <;> simp only [completeBridgeGraph_adj_inl_inl,
    completeBridgeGraph_adj_inr_inr, completeBridgeGraph_adj_inl_inr,
    completeBridgeGraph_adj_inr_inl] <;> infer_instance

/-- Symmetry isomorphism $B_{m,n} \simeq_g B_{n,m}$. -/
def completeBridgeGraphSwap (m n : ℕ) :
    completeBridgeGraph m n ≃g completeBridgeGraph n m where
  toEquiv := Equiv.sumComm (Fin m) (Fin n)
  map_rel_iff' := fun {x y} ↦ by
    cases x <;> cases y <;> simp [and_comm]

/-- A graph `G` belongs to the class $\mathcal{C}$ of MCPG complete bridge graphs if it is
isomorphic to $B_{m,n}$ for some $m \ge n > 1$ or $(m, n) \in \{(1, 1), (2, 1)\}$. -/
def IsMCPGBridge {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m n : ℕ, ((1 < n ∧ n ≤ m) ∨ (n = 1 ∧ (m = 1 ∨ m = 2))) ∧
    Nonempty (G ≃g completeBridgeGraph m n)

/-- Definitional expansion of `IsMCPGBridge`. -/
theorem isMCPGBridge_def {V : Type*} (G : SimpleGraph V) :
    IsMCPGBridge G =
      (∃ m n : ℕ, ((1 < n ∧ n ≤ m) ∨ (n = 1 ∧ (m = 1 ∨ m = 2))) ∧
        Nonempty (G ≃g completeBridgeGraph m n)) := by
  rfl

/-- Characterization of `IsMCPGBridge`. -/
theorem isMCPGBridge_iff {V : Type*} (G : SimpleGraph V) :
    IsMCPGBridge G ↔
      ∃ m n : ℕ, ((1 < n ∧ n ≤ m) ∨ (n = 1 ∧ (m = 1 ∨ m = 2))) ∧
        Nonempty (G ≃g completeBridgeGraph m n) := by
  rfl

/-- Graph isomorphisms preserve `IsMCPGBridge`. -/
theorem iso_isMCPGBridge_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMCPGBridge G ↔ IsMCPGBridge H := by
  rw [isMCPGBridge_iff, isMCPGBridge_iff]
  constructor <;> rintro ⟨m, n, hmn, ⟨φ⟩⟩
  · exact ⟨m, n, hmn, ⟨e.symm.trans φ⟩⟩
  · exact ⟨m, n, hmn, ⟨e.trans φ⟩⟩

end CompleteBridge

/-! ### 4. Single-vertex generation, vertex extension, and true-twin vertex duplication -/

section GenerationDefs

variable {V W : Type*}

/-- A finite graph `H` can be *generated* from `G` if `|V(H)| = |V(G)| + 1` and `G` embeds into `H`
as an induced subgraph (`SimpleGraph.Embedding`). -/
def Generates [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Fintype.card W = Fintype.card V + 1 ∧ Nonempty (G ↪g H)

/-- Definitional expansion of `Generates`. -/
theorem generates_def [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Generates G H = (Fintype.card W = Fintype.card V + 1 ∧ Nonempty (G ↪g H)) := by
  rfl

/-- Characterization of `Generates`. -/
@[simp]
theorem generates_iff [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Generates G H ↔ Fintype.card W = Fintype.card V + 1 ∧ Nonempty (G ↪g H) := by
  rfl

/-- Extending `G` on `Option V` by adjoining a new vertex `none` adjacent precisely to the vertices
`some v` with `v ∈ S`. -/
def extendVertex (G : SimpleGraph V) (S : Set V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some u, some v => G.Adj u v
    | none, some v => v ∈ S
    | some u, none => u ∈ S
    | none, none => False
  symm := ⟨fun x y h ↦ match x, y with
    | some _, some _ => h.symm
    | none, some _ => h
    | some _, none => h
    | none, none => h⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

/-- Adjacency between two old vertices in `extendVertex G S`. -/
@[simp]
theorem extendVertex_adj_some_some (G : SimpleGraph V) (S : Set V) (u v : V) :
    (extendVertex G S).Adj (some u) (some v) ↔ G.Adj u v := by
  rfl

/-- Adjacency between the new vertex `none` and an old vertex `some v` in `extendVertex G S`. -/
@[simp]
theorem extendVertex_adj_none_some (G : SimpleGraph V) (S : Set V) (v : V) :
    (extendVertex G S).Adj none (some v) ↔ v ∈ S := by
  rfl

/-- Adjacency between an old vertex `some u` and the new vertex `none` in `extendVertex G S`. -/
@[simp]
theorem extendVertex_adj_some_none (G : SimpleGraph V) (S : Set V) (u : V) :
    (extendVertex G S).Adj (some u) none ↔ u ∈ S := by
  rfl

/-- The new vertex `none` is not adjacent to itself in `extendVertex G S`. -/
theorem extendVertex_adj_none_none (G : SimpleGraph V) (S : Set V) :
    ¬ (extendVertex G S).Adj none none := by
  exact id

/-- Canonical induced subgraph embedding of `G` into `extendVertex G S`. -/
def extendVertexEmbedding (G : SimpleGraph V) (S : Set V) : G ↪g extendVertex G S where
  toEmbedding := ⟨Option.some, Option.some_injective V⟩
  map_rel_iff' := by simp

/-- Every `extendVertex G S` is generated from `G`. -/
theorem generates_extendVertex [Fintype V] (G : SimpleGraph V) (S : Set V) :
    Generates G (extendVertex G S) :=
  ⟨Fintype.card_option, ⟨extendVertexEmbedding G S⟩⟩

/-- `H` is generated from `G` if and only if `H` is isomorphic to `extendVertex G S` for some
neighbor set `S : Set V`. -/
theorem generates_iff_exists_iso_extendVertex [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Generates G H ↔ ∃ S : Set V, Nonempty (H ≃g extendVertex G S) := by
  classical
  constructor
  · rintro ⟨hcard, ⟨f⟩⟩
    have hnotSurj : ¬ Function.Surjective f := fun hsurj ↦ by
      have hbi := Fintype.card_of_bijective ⟨f.injective, hsurj⟩
      omega
    simp only [Function.Surjective, not_forall] at hnotSurj
    obtain ⟨w₀, hw₀⟩ := hnotSurj
    let img : Finset W := Finset.univ.image f
    have himg_card : img.card = Fintype.card V := Finset.card_image_of_injective _ f.injective
    have hw₀_notMem : w₀ ∉ img := by
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun v hv ↦ hw₀ ⟨v, hv⟩
    have huniv : insert w₀ img = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem hw₀_notMem, himg_card, hcard]
    let toOpt : W → Option V := fun w ↦
      if h : ∃ v : V, f v = w then some h.choose else none
    let ofOpt : Option V → W := fun o ↦
      match o with
      | none => w₀
      | some v => f v
    have hleft : Function.LeftInverse ofOpt toOpt := fun w ↦ by
      dsimp only [toOpt, ofOpt]
      split_ifs with h
      · exact h.choose_spec
      · have hmem : w ∈ insert w₀ img := huniv.symm ▸ Finset.mem_univ w
        rcases Finset.mem_insert.mp hmem with rfl | him
        · rfl
        · rcases Finset.mem_image.mp him with ⟨v, _, rfl⟩
          exact (h ⟨v, rfl⟩).elim
    have hright : Function.RightInverse ofOpt toOpt := fun o ↦ by
      cases o with
      | none =>
        dsimp only [toOpt, ofOpt]
        rw [dite_eq_right_of_eq_false (eq_false hw₀)]
      | some v =>
        dsimp only [toOpt, ofOpt]
        have hex : ∃ u : V, f u = f v := ⟨v, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact congrArg some (f.injective hex.choose_spec)
    let e : W ≃ Option V := ⟨toOpt, ofOpt, hleft, hright⟩
    refine ⟨{v : V | H.Adj w₀ (f v)}, ⟨⟨e, ?_⟩⟩⟩
    intro x y
    have hx : x = ofOpt (e x) := (hleft x).symm
    have hy : y = ofOpt (e y) := (hleft y).symm
    cases hex : e x with
    | none =>
      cases hey : e y with
      | none =>
        rw [hx, hy, hex, hey]
        simp [ofOpt]
      | some v =>
        rw [hx, hy, hex, hey]
        simp [ofOpt]
    | some u =>
      cases hey : e y with
      | none =>
        rw [hx, hy, hex, hey]
        simp [ofOpt, H.adj_comm]
      | some v =>
        rw [hx, hy, hex, hey]
        simp [ofOpt, f.map_rel_iff]
  · rintro ⟨S, ⟨e⟩⟩
    refine ⟨?_, ⟨e.symm.toEmbedding.comp (extendVertexEmbedding G S)⟩⟩
    rw [Fintype.card_congr e.toEquiv, Fintype.card_option]

/-- *True-twin vertex duplication*: adjoin a new vertex `none` adjacent to `some v` and to every
neighbor of `some v` in `G`. -/
def duplicateVertex (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) :=
  extendVertex G {w : V | w = v ∨ G.Adj v w}

/-- Definitional expansion of `duplicateVertex`. -/
theorem duplicateVertex_def (G : SimpleGraph V) (v : V) :
    duplicateVertex G v = extendVertex G {w : V | w = v ∨ G.Adj v w} := by
  rfl

/-- Adjacency between two old vertices in `duplicateVertex G v`. -/
@[simp]
theorem duplicateVertex_adj_some_some (G : SimpleGraph V) (v x y : V) :
    (duplicateVertex G v).Adj (some x) (some y) ↔ G.Adj x y := by
  rfl

/-- Adjacency between the duplicate `none` and `some w` in `duplicateVertex G v`. -/
@[simp]
theorem duplicateVertex_adj_none_some (G : SimpleGraph V) (v w : V) :
    (duplicateVertex G v).Adj none (some w) ↔ w = v ∨ G.Adj v w := by
  rfl

/-- Adjacency between `some w` and the duplicate `none` in `duplicateVertex G v`. -/
@[simp]
theorem duplicateVertex_adj_some_none (G : SimpleGraph V) (v w : V) :
    (duplicateVertex G v).Adj (some w) none ↔ w = v ∨ G.Adj v w := by
  rfl

/-- The duplicate vertex `none` is not adjacent to itself. -/
theorem duplicateVertex_adj_none_none (G : SimpleGraph V) (v : V) :
    ¬ (duplicateVertex G v).Adj none none := by
  exact id

/-- `duplicateVertex G v` is generated from `G`. -/
theorem generates_duplicateVertex [Fintype V] (G : SimpleGraph V) (v : V) :
    Generates G (duplicateVertex G v) :=
  generates_extendVertex G _

end GenerationDefs

end Papers.arxiv_2011_10403
