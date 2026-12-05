module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucian-Ionut Gavrila, Alexandru Popa, "A
   novel algorithm for clearing financial obligations between companies -- an application within
   the Romanian Ministry of Economy", arXiv:2012.05564, https://arxiv.org/abs/2012.05564.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Walk
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple Directed Circuits and Graph Density

This module formalizes simple directed circuits (elementary directed cycles) on `Mathlib`'s
`Digraph` and `TauCeti`'s `ArrowWalk.IsCycle`, canonical vertex-minimum circuit rotations, the
no-proper-subcircuit property, and directed graph density `|E| / (|V| (|V| - 1))`
(`main.tex:153-165`) for `arXiv:2012.05564`.

## Main definitions

- `SimpleCircuit`: a simple directed circuit `(v₁, v₂, ..., vₖ, v₁)` in a directed graph `G`.
- `SimpleCircuit.ofCycleList`: constructor from a duplicate-free vertex list forming a directed
  cycle.
- `SimpleCircuit.IsCanonical`: vertex-minimum rotation normalization.
- `graphEdgeFinset`, `graphDensity`: directed edge set and density `|E| / (|V| (|V| - 1))`.

## Main results

- `SimpleCircuit.vertices_injective`, `SimpleCircuit.eq_of_isCanonical_of_edgeFinset_eq`,
  `SimpleCircuit.exists_canonical`: uniqueness and canonical-rotation existence.
- `SimpleCircuit.edgeFinset_eq_of_subset`: no simple circuit is a proper edge-subcircuit of
  another.
- `graphDensity_nonneg`, `graphDensity_le_one_of_loopless`,
  `graphDensity_eq_one_iff_of_loopless`: density bounds for loopless directed graphs.
-/

public section

namespace Papers.arxiv_2012_05564

open TauCeti

/-! ### Simple directed circuits on `Digraph` -/

/-- A simple directed circuit `(v₁, v₂, ..., vₖ, v₁)` in a directed graph `G` (`main.tex:155, 158`):
a closed directed walk of positive length visiting no vertex twice except its shared start and end
vertex. -/
structure SimpleCircuit {V : Type*} (G : Digraph V) where
  /-- Starting (and ending) vertex `v₁` of the circuit. -/
  start : V
  /-- Underlying closed directed walk in `G`. -/
  walk : ArrowWalk G.AdjHom start start
  /-- Witness that `walk` has positive length and no repeated internal vertices. -/
  isCycle : walk.IsCycle

namespace SimpleCircuit

variable {V : Type*} {G : Digraph V}

/-- The list of vertices `(v₁, v₂, ..., vₖ, v₁)` traversed by a simple circuit. -/
@[expose] def vertices (c : SimpleCircuit G) : List V :=
  c.walk.vertices

/-- The number of edges `k` in a simple circuit. -/
@[expose] def length (c : SimpleCircuit G) : ℕ :=
  c.walk.length

/-- The list of directed edges `(v₁, v₂), ..., (vₖ, v₁)` traversed by a simple circuit. -/
@[expose] def edges (c : SimpleCircuit G) : List (V × V) :=
  c.walk.arrows.map (fun a ↦ (a.1, a.2.1))

/-- The finite set of directed edges of a simple circuit. -/
@[expose] def edgeFinset [DecidableEq V] (c : SimpleCircuit G) : Finset (V × V) :=
  c.edges.toFinset

/-- A simple circuit has positive length (`k ≥ 1`). -/
theorem length_pos (c : SimpleCircuit G) : 0 < c.length :=
  ((ArrowWalk.isCycle_def c.walk).1 c.isCycle).1

/-- The list of distinct vertices `(v₂, ..., vₖ, v₁)` of a simple circuit has no duplicates. -/
theorem nodup_vertices_tail (c : SimpleCircuit G) : c.vertices.tail.Nodup :=
  ((ArrowWalk.isCycle_def c.walk).1 c.isCycle).2

/-- The edge list of a simple circuit has length equal to `c.length`. -/
theorem length_edges (c : SimpleCircuit G) : c.edges.length = c.length := by
  simp [edges, length, ArrowWalk.length_arrows]

/-- The edge list of a simple circuit is nonempty. -/
theorem edges_ne_nil (c : SimpleCircuit G) : c.edges ≠ [] := by
  intro h
  have h0 : c.length = 0 := by
    rw [← length_edges, h]
    rfl
  exact c.length_pos.ne' h0

/-- A simple circuit traverses every directed edge at most once. -/
theorem edges_nodup (c : SimpleCircuit G) : c.edges.Nodup := by
  have harrows : c.walk.arrows.Nodup := c.isCycle.nodup_arrows
  refine harrows.map_on ?_
  intro a _ b _ hab
  rcases a with ⟨x₁, y₁, e₁⟩
  rcases b with ⟨x₂, y₂, e₂⟩
  have hx : x₁ = x₂ := congrArg Prod.fst hab
  have hy : y₁ = y₂ := congrArg Prod.snd hab
  subst hx hy
  have he : e₁ = e₂ := Subsingleton.elim _ _
  subst he
  rfl

/-- The edge finset of a simple circuit has cardinality equal to `c.length`. -/
theorem card_edgeFinset [DecidableEq V] (c : SimpleCircuit G) :
    c.edgeFinset.card = c.length := by
  rw [edgeFinset, List.toFinset_card_of_nodup c.edges_nodup, length_edges]

/-- The edge finset of a simple circuit is nonempty. -/
theorem edgeFinset_nonempty [DecidableEq V] (c : SimpleCircuit G) :
    c.edgeFinset.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc : c.edgeFinset.card = 0 := by rw [h]; rfl
  rw [card_edgeFinset] at hc
  exact c.length_pos.ne' hc

/-- Membership in `c.edgeFinset` coincides with membership in `c.edges`. -/
theorem mem_edgeFinset_iff [DecidableEq V] (c : SimpleCircuit G) (e : V × V) :
    e ∈ c.edgeFinset ↔ e ∈ c.edges :=
  List.mem_toFinset

/-- Every edge in a simple circuit is an edge of the underlying digraph `G`. -/
theorem adj_of_mem_edges {c : SimpleCircuit G} {u v : V} (h : (u, v) ∈ c.edges) :
    G.Adj u v := by
  rcases List.mem_map.1 h with ⟨⟨x, y, e⟩, _, hxy⟩
  have hx : x = u := congrArg Prod.fst hxy
  have hy : y = v := congrArg Prod.snd hxy
  subst hx hy
  exact e.down

/-- The start vertex of a simple circuit is the head of its vertex list. -/
theorem vertices_head? (c : SimpleCircuit G) : c.vertices.head? = some c.start := by
  have h := (Digraph.arrowWalkEquiv G c.start c.start c.walk).2.2.1
  rw [Digraph.arrowWalkEquiv_apply_coe] at h
  exact h

/-- The start vertex of a simple circuit is also the last entry of its vertex list. -/
theorem vertices_getLast? (c : SimpleCircuit G) : c.vertices.getLast? = some c.start :=
  ArrowWalk.vertices_getLast? c.walk

/-- The vertex list of a simple circuit is a directed chain in `G`. -/
theorem isChain_vertices (c : SimpleCircuit G) : c.vertices.IsChain G.Adj :=
  Digraph.isChain_vertices c.walk

/-- The vertex list of a simple circuit has length `c.length + 1`. -/
theorem length_vertices (c : SimpleCircuit G) : c.vertices.length = c.length + 1 := by
  have h := ArrowWalk.vertices_eq_cons_map_target_arrows c.walk
  have hlen : c.vertices.length = (c.walk.arrows.map fun a ↦ a.2.1).length + 1 := by
    change c.walk.vertices.length = _
    rw [h]
    rfl
  rw [hlen, List.length_map, ArrowWalk.length_arrows, length]

/-- The tail of the vertex list of a simple circuit has length `c.length`. -/
theorem length_vertices_tail (c : SimpleCircuit G) : c.vertices.tail.length = c.length := by
  rw [List.length_tail, length_vertices]
  omega

/-- The targets of the edges of a simple circuit form `c.vertices.tail`. -/
theorem map_snd_edges (c : SimpleCircuit G) : c.edges.map Prod.snd = c.vertices.tail := by
  rw [edges, List.map_map]
  exact ArrowWalk.map_target_arrows c.walk

/-- The source of every edge in a simple circuit lies in `c.vertices`. -/
theorem fst_mem_vertices_of_mem_edges {c : SimpleCircuit G} {u v : V}
    (h : (u, v) ∈ c.edges) : u ∈ c.vertices := by
  rcases List.mem_map.1 h with ⟨⟨x, y, e⟩, ha, hxy⟩
  have hx : x = u := congrArg Prod.fst hxy
  subst hx
  exact ArrowWalk.source_mem_vertices_of_mem_arrows c.walk ha

/-- The target of every edge in a simple circuit lies in `c.vertices.tail`. -/
theorem snd_mem_vertices_tail_of_mem_edges {c : SimpleCircuit G} {u v : V}
    (h : (u, v) ∈ c.edges) : v ∈ c.vertices.tail := by
  rw [← map_snd_edges]
  exact List.mem_map_of_mem h

/-- The target of every edge in a simple circuit lies in `c.vertices`. -/
theorem snd_mem_vertices_of_mem_edges {c : SimpleCircuit G} {u v : V}
    (h : (u, v) ∈ c.edges) : v ∈ c.vertices :=
  List.mem_of_mem_tail (snd_mem_vertices_tail_of_mem_edges h)

/-- The start vertex lies in `c.vertices.tail`. -/
theorem start_mem_vertices_tail (c : SimpleCircuit G) : c.start ∈ c.vertices.tail := by
  have hlast : c.vertices.tail.getLast? = some c.start := by
    cases hv : c.vertices with
    | nil =>
      have := c.vertices_head?
      simp [hv] at this
    | cons x xs =>
      cases xs with
      | nil =>
        have hlt := c.length_vertices_tail
        simp [hv] at hlt
        exact absurd hlt.symm c.length_pos.ne'
      | cons y ys =>
        have hgl := c.vertices_getLast?
        rw [hv] at hgl
        simpa [hv] using hgl
  exact List.mem_of_getLast? hlast

/-- Every vertex in `c.vertices` also lies in `c.vertices.tail`. -/
theorem mem_vertices_iff_mem_tail (c : SimpleCircuit G) (v : V) :
    v ∈ c.vertices ↔ v ∈ c.vertices.tail := by
  cases hv : c.vertices with
  | nil =>
    have := c.vertices_head?
    simp [hv] at this
  | cons x xs =>
    have hx : x = c.start := by
      have := c.vertices_head?
      simpa [hv] using this
    subst hx
    have hs : c.start ∈ xs := by
      have := c.start_mem_vertices_tail
      simpa [hv] using this
    simp only [List.mem_cons, List.tail_cons]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ hs) id, Or.inr⟩

/-- A simple circuit is uniquely determined by its vertex list. -/
theorem vertices_injective : Function.Injective (vertices (G := G)) := by
  intro c₁ c₂ h
  have hs : c₁.start = c₂.start := by
    have h₁ := c₁.vertices_head?
    have h₂ := c₂.vertices_head?
    rw [h] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  rcases c₁ with ⟨s₁, w₁, hc₁⟩
  rcases c₂ with ⟨s₂, w₂, hc₂⟩
  dsimp at hs
  subst hs
  have hw : w₁ = w₂ := ArrowWalk.vertices_injective h
  subst hw
  rfl

/-- Extensionality for simple circuits via their vertex lists. -/
theorem ext_vertices {c₁ c₂ : SimpleCircuit G} (h : c₁.vertices = c₂.vertices) :
    c₁ = c₂ :=
  vertices_injective h

/-- Computable decidable equality on simple circuits induced by vertex-list injectivity. -/
instance [DecidableEq V] : DecidableEq (SimpleCircuit G) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.vertices = c₂.vertices) ⟨ext_vertices, congrArg vertices⟩

/-- Every simple circuit on a finite vertex type has length at most `|V|`. -/
theorem length_le_card [Fintype V] (c : SimpleCircuit G) :
    c.length ≤ Fintype.card V := by
  rw [← length_vertices_tail]
  exact c.nodup_vertices_tail.length_le_card

/-- In a loopless digraph, every simple circuit has length at least `2`. -/
theorem two_le_length_of_loopless (hloop : ∀ v, ¬ G.Adj v v) (c : SimpleCircuit G) :
    2 ≤ c.length := by
  by_contra hlt
  have h1 : c.length = 1 := by
    have := c.length_pos
    omega
  have hlen : c.vertices.length = 2 := by
    rw [length_vertices, h1]
  cases hv : c.vertices with
  | nil => simp [hv] at hlen
  | cons x xs =>
    cases xs with
    | nil => simp [hv] at hlen
    | cons y ys =>
      cases ys with
      | cons z zs => simp [hv] at hlen
      | nil =>
        have hx : x = c.start := by
          have := c.vertices_head?
          simpa [hv] using this
        have hy : y = c.start := by
          have := c.vertices_getLast?
          simpa [hv] using this
        have hch := c.isChain_vertices
        rw [hv, hx, hy, List.isChain_pair] at hch
        exact hloop c.start hch

/-- Construct a simple circuit from a nonempty duplicate-free vertex list `s :: rest` forming a
directed path whose final vertex has an edge back to `s`. -/
noncomputable def ofCycleList {s : V} {rest : List V}
    (hnd : (s :: rest).Nodup)
    (hchain : ((s :: rest) ++ [s]).IsChain G.Adj) : SimpleCircuit G :=
  let l : {l : List V // l.IsChain G.Adj ∧ l.head? = some s ∧ l.getLast? = some s} :=
    ⟨(s :: rest) ++ [s], hchain, rfl, by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl⟩
  let w : ArrowWalk G.AdjHom s s := (Digraph.arrowWalkEquiv G s s).symm l
  have hwv : w.vertices = (s :: rest) ++ [s] := Digraph.vertices_arrowWalkEquiv_symm_apply l
  have hlen : 0 < w.length := by
    have hvl : w.vertices.length = w.length + 1 := by
      have h := ArrowWalk.vertices_eq_cons_map_target_arrows w
      have hl := congrArg List.length h
      rw [hl, List.length_cons, List.length_map, ArrowWalk.length_arrows]
    rw [hwv, List.length_append, List.length_cons, List.length_singleton] at hvl
    omega
  have htail : w.vertices.tail.Nodup := by
    rw [hwv, List.cons_append, List.tail_cons]
    rcases List.nodup_cons.1 hnd with ⟨hs, hrest⟩
    exact hrest.append (List.nodup_singleton s) (List.disjoint_singleton.2 hs)
  ⟨s, w, (ArrowWalk.isCycle_def w).2 ⟨hlen, htail⟩⟩

/-- The vertex list of `ofCycleList` is `(s :: rest) ++ [s]`. -/
theorem vertices_ofCycleList {s : V} {rest : List V}
    (hnd : (s :: rest).Nodup) (hchain : ((s :: rest) ++ [s]).IsChain G.Adj) :
    (ofCycleList hnd hchain).vertices = (s :: rest) ++ [s] := by
  exact Digraph.vertices_arrowWalkEquiv_symm_apply _

/-- The length of `ofCycleList` is `rest.length + 1`. -/
theorem length_ofCycleList {s : V} {rest : List V}
    (hnd : (s :: rest).Nodup) (hchain : ((s :: rest) ++ [s]).IsChain G.Adj) :
    (ofCycleList hnd hchain).length = rest.length + 1 := by
  have h := (ofCycleList hnd hchain).length_vertices
  rw [vertices_ofCycleList, List.length_append, List.length_cons, List.length_singleton] at h
  omega

/-- Auxiliary: zipping consecutive vertices of any `ArrowWalk` produces its edge list. -/
private theorem edges_eq_zip_aux {s : V} :
    ∀ {t : V} (p : ArrowWalk G.AdjHom s t),
      p.arrows.map (fun a ↦ (a.1, a.2.1)) = p.vertices.zip p.vertices.tail := by
  intro t p
  let _ : Quiver V := ⟨G.AdjHom⟩
  induction p with
  | nil => simp [ArrowWalk.arrows_nil]
  | @cons t' x p e ih =>
    have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ _ _ p
    have hsplit : p.vertices = p.vertices.dropLast ++ [t'] :=
      (@Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ p).symm
    have hlen_tail : p.vertices.tail.length = p.vertices.dropLast.length := by
      rw [List.length_tail, List.length_dropLast]
    have harr := @ArrowWalk.arrows_cons V G.AdjHom s t' x p e
    have hver := @ArrowWalk.vertices_cons V G.AdjHom s t' x p e
    change ((ArrowWalk.cons (Q := G.AdjHom) p e).arrows.map fun a ↦ (a.1, a.2.1)) =
      (ArrowWalk.cons (Q := G.AdjHom) p e).vertices.zip
        (ArrowWalk.cons (Q := G.AdjHom) p e).vertices.tail
    rw [harr, List.map_append, List.map_singleton, ih, hver, List.concat_eq_append,
      List.tail_append_of_ne_nil hne]
    have hzip_drop : ∀ (l₁ l₂ : List V) (a : V), l₁.length = l₂.length →
        (l₁ ++ [a]).zip l₂ = l₁.zip l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ a hl
        cases l₂ with
        | nil => rfl
        | cons _ _ => simp at hl
      | cons h t₁ ih₁ =>
        intro l₂ a hl
        cases l₂ with
        | nil => simp at hl
        | cons h₂ t₂ =>
          simp only [List.cons_append, List.zip_cons_cons]
          congr 1
          exact ih₁ t₂ a (by simpa using hl)
    have hzip_l : p.vertices.zip p.vertices.tail = p.vertices.dropLast.zip p.vertices.tail := by
      rw [show p.vertices.zip p.vertices.tail = (p.vertices.dropLast ++ [t']).zip p.vertices.tail by
        rw [← hsplit]]
      exact hzip_drop _ _ _ hlen_tail.symm
    rw [hzip_l]
    have hrhs : p.vertices ++ [x] = p.vertices.dropLast ++ [t', x] :=
      (congrArg (· ++ [x]) hsplit).trans (List.append_assoc _ _ _)
    rw [hrhs, List.zip_append hlen_tail.symm]
    simp

/-- The edge list of a simple circuit equals `c.vertices.zip c.vertices.tail`. -/
theorem edges_eq_zip (c : SimpleCircuit G) :
    c.edges = c.vertices.zip c.vertices.tail :=
  edges_eq_zip_aux c.walk

/-- The sources of the edges of a simple circuit form `c.vertices.dropLast`. -/
theorem map_fst_edges (c : SimpleCircuit G) : c.edges.map Prod.fst = c.vertices.dropLast := by
  rw [edges_eq_zip]
  have hdrop : c.vertices = c.vertices.dropLast ++ [c.start] := by
    change c.walk.vertices = c.walk.vertices.dropLast ++ [c.start]
    exact (@Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ c.walk).symm
  have hlen_d : c.vertices.dropLast.length = c.vertices.tail.length := by
    rw [List.length_dropLast, List.length_tail]
  have haux : ∀ (l₁ l₂ : List V) (a : V), l₁.length = l₂.length →
      ((l₁ ++ [a]).zip l₂).map Prod.fst = l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ a hl
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons h t₁ ih₁ =>
      intro l₂ a hl
      cases l₂ with
      | nil => simp at hl
      | cons h₂ t₂ =>
        simp only [List.cons_append, List.zip_cons_cons, List.map_cons]
        congr 1
        exact ih₁ t₂ a (by simpa using hl)
  rw [show c.vertices.zip c.vertices.tail = (c.vertices.dropLast ++ [c.start]).zip c.vertices.tail
    by rw [← hdrop]]
  exact haux _ _ _ hlen_d

/-- The sources of a simple circuit's edges are duplicate-free. -/
theorem nodup_vertices_dropLast (c : SimpleCircuit G) : c.vertices.dropLast.Nodup := by
  have hlen : c.vertices.length = c.length + 1 := c.length_vertices
  have hhead : c.vertices.head? = some c.start := c.vertices_head?
  have hlast : c.vertices.getLast? = some c.start := c.vertices_getLast?
  have htail := c.nodup_vertices_tail
  cases hv : c.vertices with
  | nil => simp [hv] at hhead
  | cons x xs =>
    have hx : x = c.start := by simpa [hv] using hhead
    subst hx
    rw [hv, List.tail_cons] at htail
    have hxs_ne : xs ≠ [] := by
      intro h0
      rw [hv, h0, List.length_singleton] at hlen
      have := c.length_pos
      omega
    have hxs_split : xs = xs.dropLast ++ [c.start] := by
      have hgl : xs.getLast? = some c.start := by
        cases xs with
        | nil => exact absurd rfl hxs_ne
        | cons y ys => simpa [hv] using hlast
      have hda := List.dropLast_append_getLast hxs_ne
      rw [List.getLast?_eq_some_getLast hxs_ne] at hgl
      have hval := Option.some.inj hgl
      rw [hval] at hda
      exact hda.symm
    have hdl : (c.start :: xs).dropLast = c.start :: xs.dropLast := by
      cases xs with
      | nil => exact absurd rfl hxs_ne
      | cons y ys => simp
    rw [hdl]
    rw [hxs_split, List.nodup_append] at htail
    refine List.nodup_cons.2 ⟨?_, htail.1⟩
    intro hs
    exact htail.2.2 c.start hs c.start (List.mem_singleton_self _) rfl

/-- The dropped-last vertex list of a simple circuit begins with `c.start`. -/
theorem cons_dropLast_tail_eq_dropLast (c : SimpleCircuit G) :
    c.start :: c.vertices.dropLast.tail = c.vertices.dropLast := by
  have hdrop : c.vertices = c.vertices.dropLast ++ [c.start] := by
    change c.walk.vertices = c.walk.vertices.dropLast ++ [c.start]
    exact (@Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ c.walk).symm
  have hlen : 0 < c.vertices.dropLast.length := by
    rw [List.length_dropLast, c.length_vertices]
    have := c.length_pos
    omega
  cases hdl : c.vertices.dropLast with
  | nil => simp [hdl] at hlen
  | cons x xs =>
    rw [hdl, List.cons_append] at hdrop
    have hx : x = c.start := by
      have hh := c.vertices_head?
      rw [hdrop] at hh
      simpa using hh
    simp [hx]

/-- The vertex list of a simple circuit decomposes as `c.vertices.dropLast ++ [c.start]`. -/
theorem vertices_eq_dropLast_append_start (c : SimpleCircuit G) :
    c.vertices = c.vertices.dropLast ++ [c.start] := by
  change c.walk.vertices = c.walk.vertices.dropLast ++ [c.start]
  exact (@Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ c.walk).symm

/-- Helper: if `(l.map Prod.fst).Nodup`, first coordinates uniquely determine pairs in `l`. -/
private theorem eq_snd_of_nodup_map_fst {α β : Type*} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ {a : α} {b₁ b₂ : β}, (a, b₁) ∈ l → (a, b₂) ∈ l → b₁ = b₂
  | [], _, _, _, _, h₁, _ => absurd h₁ (List.not_mem_nil)
  | (x, y) :: tl, hnd, a, b₁, b₂, h₁, h₂ => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h₁ with heq₁ | htl₁
    · rcases Prod.mk.inj heq₁ with ⟨rfl, rfl⟩
      rcases List.mem_cons.1 h₂ with heq₂ | htl₂
      · exact (Prod.mk.inj heq₂).2.symm
      · exact absurd (List.mem_map.2 ⟨(a, b₂), htl₂, rfl⟩) hnd.1
    · rcases List.mem_cons.1 h₂ with heq₂ | htl₂
      · rcases Prod.mk.inj heq₂ with ⟨rfl, rfl⟩
        exact absurd (List.mem_map.2 ⟨(a, b₁), htl₁, rfl⟩) hnd.1
      · exact eq_snd_of_nodup_map_fst hnd.2 htl₁ htl₂

/-- In a simple circuit, each vertex has at most one outgoing edge. -/
theorem eq_of_mem_edges_of_mem_edges {c : SimpleCircuit G} {u v₁ v₂ : V}
    (h₁ : (u, v₁) ∈ c.edges) (h₂ : (u, v₂) ∈ c.edges) : v₁ = v₂ := by
  have hnd : (c.edges.map Prod.fst).Nodup := by
    rw [map_fst_edges]
    exact c.nodup_vertices_dropLast
  exact eq_snd_of_nodup_map_fst hnd h₁ h₂

/-- Every vertex in a simple circuit has an outgoing edge in `c.edges`. -/
theorem exists_outgoing_of_mem_vertices {c : SimpleCircuit G} {u : V}
    (hu : u ∈ c.vertices) : ∃ v : V, (u, v) ∈ c.edges := by
  have hdrop : c.vertices = c.vertices.dropLast ++ [c.start] := by
    change c.walk.vertices = c.walk.vertices.dropLast ++ [c.start]
    exact (@Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ c.walk).symm
  have hmem_drop : u ∈ c.vertices.dropLast := by
    rw [hdrop, List.mem_append, List.mem_singleton] at hu
    rcases hu with h | rfl
    · exact h
    · have hhd : c.vertices.head? = some c.start := c.vertices_head?
      have hlen : 0 < c.vertices.dropLast.length := by
        rw [List.length_dropLast, length_vertices]
        have := c.length_pos
        omega
      cases hdl : c.vertices.dropLast with
      | nil => simp [hdl] at hlen
      | cons x xs =>
        rw [hdl, List.cons_append] at hdrop
        have hx : x = c.start := by
          rw [hdrop] at hhd
          simpa using hhd
        simp [hx]
  rw [← map_fst_edges, List.mem_map] at hmem_drop
  rcases hmem_drop with ⟨⟨a, b⟩, hab, ha⟩
  dsimp at ha
  subst ha
  exact ⟨b, hab⟩

/-- Helper: closure along adjacent elements of a list. -/
private theorem mem_of_index_le_of_closed {α : Type*} {P : α → Prop} {l : List α}
    (hcl : ∀ i (hi : i + 1 < l.length),
      P (l[i]'(Nat.lt_of_succ_lt hi)) → P (l[i + 1]'hi))
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) (hi : P (l[i]'(Nat.lt_of_le_of_lt hij hj))) :
    P (l[j]'hj) := by
  induction j with
  | zero =>
    have h0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst h0
    exact hi
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact hi
    · exact hcl k hj (ih (Nat.le_of_lt_succ hlt) (Nat.lt_of_succ_lt hj) hi)

/-- A simple circuit `c₁` whose edge set is contained in another simple circuit `c₂` must have the
exact same edge set (a simple circuit has no proper sub-circuit). -/
theorem edgeFinset_eq_of_subset [DecidableEq V] {c₁ c₂ : SimpleCircuit G}
    (hsub : c₁.edgeFinset ⊆ c₂.edgeFinset) : c₁.edgeFinset = c₂.edgeFinset := by
  have hclosed : ∀ u v : V, u ∈ c₁.vertices → (u, v) ∈ c₂.edges → (u, v) ∈ c₁.edges := by
    intro u v hu huv₂
    obtain ⟨w, huw₁⟩ := c₁.exists_outgoing_of_mem_vertices hu
    have huw₂ : (u, w) ∈ c₂.edges :=
      (c₂.mem_edgeFinset_iff _).1 (hsub ((c₁.mem_edgeFinset_iff _).2 huw₁))
    have hvw : v = w := c₂.eq_of_mem_edges_of_mem_edges huv₂ huw₂
    exact hvw ▸ huw₁
  have hmem_c₁_c₂ : ∀ {u v : V}, u ∈ c₁.vertices → (u, v) ∈ c₂.edges → v ∈ c₁.vertices :=
    fun hu huv ↦ c₁.snd_mem_vertices_of_mem_edges (hclosed _ _ hu huv)
  have hstep_idx : ∀ i (hi : i + 1 < c₂.vertices.length),
      c₂.vertices[i]'(Nat.lt_of_succ_lt hi) ∈ c₁.vertices →
      c₂.vertices[i + 1]'hi ∈ c₁.vertices := by
    intro i hi hu
    have hzip_len : i < (c₂.vertices.zip c₂.vertices.tail).length := by
      rw [List.length_zip, List.length_tail]; omega
    have hmem : (c₂.vertices.zip c₂.vertices.tail)[i]'hzip_len ∈
        c₂.vertices.zip c₂.vertices.tail := List.getElem_mem hzip_len
    rw [List.getElem_zip, List.getElem_tail, ← c₂.edges_eq_zip] at hmem
    exact hmem_c₁_c₂ hu hmem
  have hstart₂ : c₁.start ∈ c₂.vertices := by
    obtain ⟨w, hw⟩ := c₁.exists_outgoing_of_mem_vertices
      ((c₁.mem_vertices_iff_mem_tail _).2 c₁.start_mem_vertices_tail)
    exact c₂.fst_mem_vertices_of_mem_edges
      ((c₂.mem_edgeFinset_iff _).1 (hsub ((c₁.mem_edgeFinset_iff _).2 hw)))
  obtain ⟨i₀, hi₀, hv₀⟩ := List.mem_iff_getElem.1 hstart₂
  have hc₁_start : c₁.start ∈ c₁.vertices :=
    (c₁.mem_vertices_iff_mem_tail _).2 c₁.start_mem_vertices_tail
  have hlast_lt : c₂.vertices.length - 1 < c₂.vertices.length := by
    rw [c₂.length_vertices]; omega
  have hlast_eq : c₂.vertices[c₂.vertices.length - 1]'hlast_lt = c₂.start := by
    have hgl := c₂.vertices_getLast?
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt] at hgl
    exact Option.some.inj hgl
  have hc₂_start_mem : c₂.start ∈ c₁.vertices := by
    rw [← hlast_eq]
    exact mem_of_index_le_of_closed (P := fun v ↦ v ∈ c₁.vertices) hstep_idx
      (Nat.le_sub_one_of_lt hi₀) hlast_lt (hv₀.symm ▸ hc₁_start)
  have h0_lt : 0 < c₂.vertices.length := by rw [c₂.length_vertices]; omega
  have h0_eq : c₂.vertices[0]'h0_lt = c₂.start := by
    have hh := c₂.vertices_head?
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0_lt] at hh
    exact Option.some.inj hh
  have hverts : ∀ x ∈ c₂.vertices, x ∈ c₁.vertices := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    exact mem_of_index_le_of_closed (P := fun v ↦ v ∈ c₁.vertices) hstep_idx
      (Nat.zero_le j) hj (h0_eq.symm ▸ hc₂_start_mem)
  refine Finset.Subset.antisymm hsub ?_
  intro e he
  rw [mem_edgeFinset_iff] at he ⊢
  exact hclosed e.1 e.2 (hverts e.1 (c₂.fst_mem_vertices_of_mem_edges he)) he

/-- A simple circuit is *canonical* (with respect to a linear order on `V`) if its starting vertex
is the minimum vertex in the circuit (the representation produced by Johnson's algorithm). -/
def IsCanonical [LinearOrder V] (c : SimpleCircuit G) : Prop :=
  ∀ v ∈ c.vertices, c.start ≤ v

/-- Characterization of canonical circuits. -/
theorem isCanonical_iff [LinearOrder V] (c : SimpleCircuit G) :
    c.IsCanonical ↔ ∀ v ∈ c.vertices, c.start ≤ v :=
  Iff.rfl

/-- Two canonical simple circuits with the same edge set are identical. -/
theorem eq_of_isCanonical_of_edgeFinset_eq [LinearOrder V] {c₁ c₂ : SimpleCircuit G}
    (h₁ : c₁.IsCanonical) (h₂ : c₂.IsCanonical) (he : c₁.edgeFinset = c₂.edgeFinset) :
    c₁ = c₂ := by
  have hmem_e : ∀ u v, (u, v) ∈ c₁.edges ↔ (u, v) ∈ c₂.edges := fun u v ↦ by
    rw [← c₁.mem_edgeFinset_iff, ← c₂.mem_edgeFinset_iff, he]
  have hv_eq : ∀ v, v ∈ c₁.vertices ↔ v ∈ c₂.vertices := fun v ↦ by
    constructor
    · intro hv
      obtain ⟨w, hvw⟩ := c₁.exists_outgoing_of_mem_vertices hv
      exact c₂.fst_mem_vertices_of_mem_edges ((hmem_e v w).1 hvw)
    · intro hv
      obtain ⟨w, hvw⟩ := c₂.exists_outgoing_of_mem_vertices hv
      exact c₁.fst_mem_vertices_of_mem_edges ((hmem_e v w).2 hvw)
  have hstart : c₁.start = c₂.start := by
    apply le_antisymm
    · exact h₁ c₂.start ((hv_eq c₂.start).2
        ((c₂.mem_vertices_iff_mem_tail _).2 c₂.start_mem_vertices_tail))
    · exact h₂ c₁.start ((hv_eq c₁.start).1
        ((c₁.mem_vertices_iff_mem_tail _).2 c₁.start_mem_vertices_tail))
  have hlen : c₁.length = c₂.length := by
    rw [← c₁.card_edgeFinset, ← c₂.card_edgeFinset, he]
  have hvlen : c₁.vertices.length = c₂.vertices.length := by
    rw [c₁.length_vertices, c₂.length_vertices, hlen]
  apply ext_vertices
  apply List.ext_getElem hvlen
  intro i hi₁ hi₂
  induction i with
  | zero =>
    have h₁0 : c₁.vertices[0]'hi₁ = c₁.start := by
      have hh := c₁.vertices_head?
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi₁] at hh
      exact Option.some.inj hh
    have h₂0 : c₂.vertices[0]'hi₂ = c₂.start := by
      have hh := c₂.vertices_head?
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi₂] at hh
      exact Option.some.inj hh
    rw [h₁0, h₂0, hstart]
  | succ k ih =>
    have hk₁ : k < c₁.vertices.length := Nat.lt_of_succ_lt hi₁
    have hk₂ : k < c₂.vertices.length := Nat.lt_of_succ_lt hi₂
    have heq_k : c₁.vertices[k]'hk₁ = c₂.vertices[k]'hk₂ := ih hk₁ hk₂
    have he₁ : (c₁.vertices[k]'hk₁, c₁.vertices[k + 1]'hi₁) ∈ c₁.edges := by
      rw [c₁.edges_eq_zip]
      have hzip : k < (c₁.vertices.zip c₁.vertices.tail).length := by
        rw [List.length_zip, List.length_tail]; omega
      have hmem := List.getElem_mem hzip
      rw [List.getElem_zip, List.getElem_tail] at hmem
      exact hmem
    have he₂ : (c₂.vertices[k]'hk₂, c₂.vertices[k + 1]'hi₂) ∈ c₂.edges := by
      rw [c₂.edges_eq_zip]
      have hzip : k < (c₂.vertices.zip c₂.vertices.tail).length := by
        rw [List.length_zip, List.length_tail]; omega
      have hmem := List.getElem_mem hzip
      rw [List.getElem_zip, List.getElem_tail] at hmem
      exact hmem
    have he₁' : (c₂.vertices[k]'hk₂, c₁.vertices[k + 1]'hi₁) ∈ c₂.edges := by
      rw [← heq_k]
      exact (hmem_e _ _).1 he₁
    exact c₂.eq_of_mem_edges_of_mem_edges he₁' he₂

/-- Every simple circuit has a canonical rotation with the exact same edge set and length. -/
theorem exists_canonical [LinearOrder V] (c : SimpleCircuit G) :
    ∃ c' : SimpleCircuit G, c'.IsCanonical ∧ c'.edgeFinset = c.edgeFinset := by
  let S : Finset V := c.vertices.dropLast.toFinset
  have hS_ne : S.Nonempty := by
    refine ⟨c.start, List.mem_toFinset.2 ?_⟩
    have hlen : 0 < c.vertices.dropLast.length := by
      rw [List.length_dropLast, c.length_vertices]
      have := c.length_pos
      omega
    have hdrop : c.vertices = c.vertices.dropLast ++ [c.start] := by
      change c.walk.vertices = c.walk.vertices.dropLast ++ [c.start]
      exact (@Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ c.walk).symm
    cases hdl : c.vertices.dropLast with
    | nil => simp [hdl] at hlen
    | cons x xs =>
      rw [hdl, List.cons_append] at hdrop
      have hx : x = c.start := by
        have := c.vertices_head?
        rw [hdrop] at this
        simpa using this
      simp [hx]
  let m : V := S.min' hS_ne
  have hm_mem : m ∈ c.vertices.dropLast := List.mem_toFinset.1 (Finset.min'_mem S hS_ne)
  have hm_le : ∀ v ∈ c.vertices.dropLast, m ≤ v :=
    fun v hv ↦ Finset.min'_le S v (List.mem_toFinset.2 hv)
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hm_mem
  have hnd_dl : (p ++ m :: q).Nodup := hpq ▸ c.nodup_vertices_dropLast
  have hnd_rot : (m :: (q ++ p)).Nodup := by
    have hperm : List.Perm (m :: (q ++ p)) (p ++ m :: q) := by
      change List.Perm ((m :: q) ++ p) (p ++ m :: q)
      exact List.perm_append_comm
    exact hperm.nodup_iff.2 hnd_dl
  have hdrop : c.vertices = p ++ m :: q ++ [c.start] := by
    have hdl : c.vertices = c.vertices.dropLast ++ [c.start] := by
      change c.walk.vertices = c.walk.vertices.dropLast ++ [c.start]
      exact (@Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ c.walk).symm
    rw [hdl, hpq]
  have hch_orig : (p ++ m :: q ++ [c.start]).IsChain G.Adj := hdrop ▸ c.isChain_vertices
  have hch_rot : ((m :: (q ++ p)) ++ [m]).IsChain G.Adj := by
    cases p with
    | nil =>
      have hm_eq : m = c.start := by
        have := c.vertices_head?
        rw [hdrop] at this
        simpa using this
      simpa [hm_eq] using hch_orig
    | cons a p' =>
      have ha_eq : a = c.start := by
        have := c.vertices_head?
        rw [hdrop] at this
        simpa using this
      subst ha_eq
      have h1 : ((c.start :: p') ++ [m]).IsChain G.Adj ∧
          (m :: (q ++ [c.start])).IsChain G.Adj :=
        (List.isChain_split (R := G.Adj) (c := m) (l₁ := c.start :: p')
          (l₂ := q ++ [c.start])).1 (by simpa [List.append_assoc] using hch_orig)
      have hjoin : ((m :: q) ++ (c.start :: p') ++ [m]).IsChain G.Adj := by
        have hsplit := (List.isChain_split (R := G.Adj) (c := c.start) (l₁ := m :: q)
          (l₂ := p' ++ [m])).2 ⟨by simpa [List.append_assoc] using h1.2,
            by simpa [List.append_assoc] using h1.1⟩
        simpa [List.append_assoc] using hsplit
      simpa [List.append_assoc] using hjoin
  let c' : SimpleCircuit G := ofCycleList hnd_rot hch_rot
  refine ⟨c', ?_, ?_⟩
  · intro v hv
    rw [vertices_ofCycleList] at hv
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with (rfl | hv | hv) | (rfl | hfalse)
    · exact le_rfl
    · exact hm_le v (by rw [hpq]; simp [hv])
    · exact hm_le v (by rw [hpq]; simp [hv])
    · exact le_rfl
    · exact False.elim (List.not_mem_nil hfalse)
  · apply edgeFinset_eq_of_subset
    intro e he
    rw [mem_edgeFinset_iff, edges_eq_zip, vertices_ofCycleList] at he
    rw [mem_edgeFinset_iff, edges_eq_zip, hdrop]
    have hzip_mem : ∀ {l : List V} {x y : V}, (x, y) ∈ l.zip l.tail →
        ∃ l₁ l₂ : List V, l = l₁ ++ x :: y :: l₂ := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        intro x y hxy
        cases tl with
        | nil => simp at hxy
        | cons b tl' =>
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hxy
          rcases hxy with h | h
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨[], tl', rfl⟩
          · obtain ⟨l₁, l₂, hl⟩ := ih h
            exact ⟨a :: l₁, l₂, by simp [hl]⟩
    have hmem_zip : ∀ {l l₁ l₂ : List V} {x y : V}, l = l₁ ++ x :: y :: l₂ →
        (x, y) ∈ l.zip l.tail := by
      intro l l₁
      induction l₁ generalizing l with
      | nil =>
        intro l₂ x y hl
        subst hl
        simp
      | cons a t ih =>
        intro l₂ x y hl
        subst hl
        cases t with
        | nil => simp
        | cons b t' =>
          have := ih (l := b :: t' ++ x :: y :: l₂) rfl
          simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons]
          exact Or.inr this
    obtain ⟨l₁, l₂, hl⟩ := hzip_mem he
    cases p with
    | nil =>
      have hm_eq : m = c.start := by
        have := c.vertices_head?
        rw [hdrop] at this
        simpa using this
      rw [← hm_eq]
      exact hmem_zip (by simpa [List.append_assoc] using hl)
    | cons a p' =>
      have ha_eq : a = c.start := by
        have := c.vertices_head?
        rw [hdrop] at this
        simpa using this
      subst ha_eq
      have hpair : (∃ u₁ u₂, (m :: q ++ [c.start]) = u₁ ++ e.1 :: e.2 :: u₂) ∨
          (∃ u₁ u₂, ((c.start :: p') ++ [m]) = u₁ ++ e.1 :: e.2 :: u₂) := by
        have hlen_split : (m :: (q ++ c.start :: p')) ++ [m] =
            (m :: q) ++ (c.start :: (p' ++ [m])) := by
          simp [List.append_assoc]
        rw [hlen_split] at hl
        by_cases hlt : l₁.length < (m :: q).length
        · left
          have h1 : l₁ ++ [e.1] = (m :: q).take (l₁.length + 1) := by
            have htk := congrArg (List.take (l₁.length + 1)) hl
            rw [List.take_append_of_le_length (by omega)] at htk
            have ht : (l₁ ++ e.1 :: e.2 :: l₂).take (l₁.length + 1) = l₁ ++ [e.1] := by
              have hre : l₁ ++ e.1 :: e.2 :: l₂ = (l₁ ++ [e.1]) ++ (e.2 :: l₂) := by
                simp [List.append_assoc]
              rw [hre, List.take_left' (by simp)]
            rw [ht] at htk
            exact htk.symm
          by_cases hlt2 : l₁.length + 1 < (m :: q).length
          · refine ⟨l₁, (m :: q).drop (l₁.length + 2) ++ [c.start], ?_⟩
            have h2 : l₁ ++ e.1 :: e.2 :: ((m :: q).drop (l₁.length + 2)) = m :: q := by
              have htake := congrArg (List.take (l₁.length + 2)) hl
              rw [List.take_append_of_le_length (by omega)] at htake
              have ht : (l₁ ++ e.1 :: e.2 :: l₂).take (l₁.length + 2) = l₁ ++ [e.1, e.2] := by
                have hre : l₁ ++ e.1 :: e.2 :: l₂ = (l₁ ++ [e.1, e.2]) ++ l₂ := by
                  simp [List.append_assoc]
                rw [hre, List.take_left' (by simp)]
              rw [ht] at htake
              have hfull := List.take_append_drop (l₁.length + 2) (m :: q)
              rw [htake] at hfull
              simpa [List.append_assoc] using hfull
            rw [← h2]
            simp [List.append_assoc]
          · have heq : l₁.length + 1 = (m :: q).length := by omega
            have hmq : l₁ ++ [e.1] = m :: q := by
              rw [h1, heq, List.take_length]
            have he2 : e.2 = c.start := by
              rw [← hmq] at hl
              have hcancel : c.start = e.2 ∧ p' ++ [m] = l₂ := by
                simpa [List.append_assoc] using hl
              exact hcancel.1.symm
            exact ⟨l₁, [], by rw [← hmq, he2]; simp [List.append_assoc]⟩
        · right
          have hge : (m :: q).length ≤ l₁.length := by omega
          have hdrop_eq := congrArg (List.drop (m :: q).length) hl
          rw [List.drop_left, List.drop_append_of_le_length hge] at hdrop_eq
          exact ⟨l₁.drop (m :: q).length, l₂, by simpa [List.append_assoc] using hdrop_eq⟩
      rcases hpair with ⟨u₁, u₂, hu⟩ | ⟨u₁, u₂, hu⟩
      · refine hmem_zip (l₁ := (c.start :: p') ++ u₁) (l₂ := u₂) ?_
        have h1 : (c.start :: p') ++ (m :: q) ++ [c.start] =
            (c.start :: p') ++ (m :: q ++ [c.start]) := by simp [List.append_assoc]
        rw [h1, hu]
        simp [List.append_assoc]
      · refine hmem_zip (l₁ := u₁) (l₂ := u₂ ++ q ++ [c.start]) ?_
        have h1 : (c.start :: p') ++ (m :: q) ++ [c.start] =
            ((c.start :: p') ++ [m]) ++ (q ++ [c.start]) := by simp [List.append_assoc]
        rw [h1, hu]
        simp [List.append_assoc]

/-- The type of simple circuits on a finite vertex type is finite. -/
instance [Finite V] : Finite (SimpleCircuit G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : SimpleCircuit G → Σ k : Fin (Fintype.card V + 2), Fin k.val → V :=
    fun c ↦ ⟨⟨c.vertices.length, by rw [c.length_vertices]; have := c.length_le_card; omega⟩,
      fun i ↦ c.vertices[i.val]'i.isLt⟩
  refine Finite.of_injective f ?_
  intro c₁ c₂ h
  apply ext_vertices
  have hlen : c₁.vertices.length = c₂.vertices.length :=
    congrArg (fun x ↦ x.1.val) h
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have heq := congrArg (fun x : Σ k : Fin (Fintype.card V + 2), Fin k.val → V ↦
    if hlt : i < x.1.val then some (x.2 ⟨i, hlt⟩) else none) h
  dsimp [f] at heq
  simp only [hi₁, hi₂, ↓reduceDIte] at heq
  exact Option.some.inj heq

end SimpleCircuit

/-! ### Graph edge set and graph density (`main.tex:165`) -/

section GraphDensity

variable {V : Type*}

/-- The finite set of directed edges of a finite directed graph `G`. -/
def graphEdgeFinset [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    Finset (V × V) :=
  Finset.univ.filter (fun e ↦ G.Adj e.1 e.2)

/-- Membership in `graphEdgeFinset G` characterizes edges of `G`. -/
theorem mem_graphEdgeFinset_iff [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (e : V × V) : e ∈ graphEdgeFinset G ↔ G.Adj e.1 e.2 := by
  simp [graphEdgeFinset]

/-- Every edge of a simple circuit belongs to `graphEdgeFinset G`. -/
theorem SimpleCircuit.edgeFinset_subset_graphEdgeFinset [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (c : SimpleCircuit G) :
    c.edgeFinset ⊆ graphEdgeFinset G := by
  intro e he
  rw [mem_graphEdgeFinset_iff]
  exact c.adj_of_mem_edges ((c.mem_edgeFinset_iff e).1 he)

/-- Graph density `|E| / (|V| (|V| - 1))` for a finite directed graph (`main.tex:165`). -/
noncomputable def graphDensity [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] : ℝ :=
  ((graphEdgeFinset G).card : ℝ) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Graph density is nonnegative whenever `|V| ≥ 2`. -/
theorem graphDensity_nonneg [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) : 0 ≤ graphDensity G := by
  rw [graphDensity]
  have h1 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hden : 0 ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith
  exact div_nonneg (Nat.cast_nonneg _) hden

/-- A loopless directed graph on `|V| ≥ 2` vertices has density at most `1`. -/
theorem graphDensity_le_one_of_loopless [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v) (hV : 2 ≤ Fintype.card V) :
    graphDensity G ≤ 1 := by
  classical
  rw [graphDensity]
  have hpos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h1 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
    nlinarith
  rw [div_le_one hpos]
  have hsub : graphEdgeFinset G ⊆ Finset.offDiag (Finset.univ : Finset V) := by
    intro e he
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    intro h
    exact hloop e.1 (h ▸ (mem_graphEdgeFinset_iff G e).1 he)
  have hcard : (graphEdgeFinset G).card ≤ Fintype.card V * Fintype.card V - Fintype.card V := by
    calc (graphEdgeFinset G).card ≤ (Finset.offDiag (Finset.univ : Finset V)).card :=
          Finset.card_le_card hsub
      _ = Fintype.card V * Fintype.card V - Fintype.card V := by
          simp [Finset.offDiag_card]
  have hle_mul : Fintype.card V ≤ Fintype.card V * Fintype.card V :=
    Nat.le_mul_self _
  have hcard_r : ((graphEdgeFinset G).card : ℝ) ≤
      (Fintype.card V : ℝ) * (Fintype.card V : ℝ) - (Fintype.card V : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    rwa [Nat.cast_sub hle_mul, Nat.cast_mul] at h
  linarith

/-- A loopless directed graph on `|V| ≥ 2` vertices has density `1` if and only if it contains every
ordered pair of distinct vertices. -/
theorem graphDensity_eq_one_iff_of_loopless [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v) (hV : 2 ≤ Fintype.card V) :
    graphDensity G = 1 ↔ ∀ u v : V, u ≠ v → G.Adj u v := by
  classical
  have hpos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h1 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
    nlinarith
  have hsub : graphEdgeFinset G ⊆ Finset.offDiag (Finset.univ : Finset V) := by
    intro e he
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    intro h
    exact hloop e.1 (h ▸ (mem_graphEdgeFinset_iff G e).1 he)
  have hoff_card : ((Finset.offDiag (Finset.univ : Finset V)).card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hle : Fintype.card V ≤ Fintype.card V * Fintype.card V := Nat.le_mul_self _
    rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub hle, Nat.cast_mul]
    ring
  rw [graphDensity, div_eq_one_iff_eq hpos.ne', ← hoff_card, Nat.cast_inj]
  constructor
  · intro hcard u v huv
    have heq : graphEdgeFinset G = Finset.offDiag (Finset.univ : Finset V) :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : (u, v) ∈ graphEdgeFinset G := by
      rw [heq, Finset.mem_offDiag]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, huv⟩
    exact (mem_graphEdgeFinset_iff G (u, v)).1 hmem
  · intro hall
    have heq : graphEdgeFinset G = Finset.offDiag (Finset.univ : Finset V) := by
      refine Finset.Subset.antisymm hsub ?_
      intro e he
      rw [Finset.mem_offDiag] at he
      exact (mem_graphEdgeFinset_iff G e).2 (hall e.1 e.2 he.2.2)
    rw [heq]

end GraphDensity

end Papers.arxiv_2012_05564
