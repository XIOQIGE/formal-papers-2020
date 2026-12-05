module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Lemonnier, John van de Wetering,
   Aleks Kissinger, "Hypergraph Simplification: Linking the Path-sum Approach to the
   ZH-calculus", arXiv:2003.13564, https://arxiv.org/abs/2003.13564, DOI:
   https://doi.org/10.4204/EPTCS.340.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2003_13564.BoolPoly
public import Papers.arxiv_2003_13564.ZHDiagram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hypergraph-Like ZH-Diagrams and Underlying Hypergraphs (Definitions 2.3–2.4)

This module formalizes Definitions 2.3 and 2.4 (`main.tex:393-408`) and Equation (4)
(`eq:path-sum-eval`, `main.tex:680`) of Lemonnier, van de Wetering, and Kissinger,
*"Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus"*
(`arXiv:2003.13564`, EPTCS 340.10).

## Main definitions

* `Papers.arxiv_2003_13564.ZHDiagram.IsHypergraphLike`:
  the five structural conditions defining hypergraph-like ZH-diagrams (Definition 2.3).
* `Papers.arxiv_2003_13564.ComplexHypergraphZHData`:
  combinatorial hypergraph data for complex-labelled hypergraph-like ZH-diagrams, together with
  its canonical open-diagram realization `toZHDiagram` and underlying `Mathlib` `Hypergraph`.
* `Papers.arxiv_2003_13564.ComplexHypergraphZHData.IsSimpleHypergraph`,
  `Papers.arxiv_2003_13564.ComplexHypergraphZHData.simpleGraphToHypergraph`,
  `Papers.arxiv_2003_13564.ComplexHypergraphZHData.hypergraphToSimpleGraph`:
  bridge between simple hypergraphs and `Mathlib` `SimpleGraph` (Definition 2.4).

## Main results

* `Papers.arxiv_2003_13564.ComplexHypergraphZHData.toZHDiagram_isHypergraphLike`,
  `Papers.arxiv_2003_13564.ComplexHypergraphZHData.eval_toZHDiagram`:
  every `ComplexHypergraphZHData` yields a hypergraph-like `ZHDiagram` whose evaluation satisfies
  Eq. (4) (`eq:path-sum-eval`).
* `Papers.arxiv_2003_13564.ComplexHypergraphZHData.isSimpleHypergraph_underlyingHypergraph_iff`:
  the underlying hypergraph of a hypergraph-like ZH-diagram is a simple graph iff every
  non-scalar H-box has arity 2 (`main.tex:408`).
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators Matrix

/-- Convert a list product over `List.finRange n` into a `Finset.prod` over `Fin n`. -/
theorem prod_map_finRange {n : ℕ} {α : Type*} [CommMonoid α] (f : Fin n → α) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  rw [← List.prod_toFinset _ (List.nodup_finRange n)]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

namespace ZHDiagram

/-! ### Definition 2.3: Hypergraph-Like ZH-Diagrams (`main.tex:393-402`) -/

/-- Whether a wire `w` is attached to an input or output boundary port of `D`. -/
@[expose] def IsBoundaryWire {m n : ℕ} (D : ZHDiagram m n) (w : Fin D.numWires) : Prop :=
  (∃ i : Fin m, D.inWire i = w) ∨ (∃ j : Fin n, D.outWire j = w)

/-- Whether a node is a Z-spider. -/
@[expose] def isZSpiderNode {w : ℕ} : ZHNode w → Prop
  | .zSpider _ => True
  | _ => False

/-- Whether a node is an H-box. -/
@[expose] def isHBoxNode {w : ℕ} : ZHNode w → Prop
  | .hBox _ _ => True
  | _ => False

theorem isZSpiderNode_zSpider {w : ℕ} (legs : List (Fin w)) :
    isZSpiderNode (.zSpider legs) := trivial

theorem not_isZSpiderNode_hBox {w : ℕ} (a : ℂ) (legs : List (Fin w)) :
    ¬isZSpiderNode (.hBox a legs) := id

theorem isHBoxNode_hBox {w : ℕ} (a : ℂ) (legs : List (Fin w)) :
    isHBoxNode (.hBox a legs) := trivial

theorem not_isHBoxNode_zSpider {w : ℕ} (legs : List (Fin w)) :
    ¬isHBoxNode (.zSpider legs) := id

theorem not_isZSpiderNode_xSpider {w : ℕ} (legs : List (Fin w)) :
    ¬isZSpiderNode (.xSpider legs) := id

theorem not_isHBoxNode_xSpider {w : ℕ} (legs : List (Fin w)) :
    ¬isHBoxNode (.xSpider legs) := id

theorem not_isZSpiderNode_notGate {w : ℕ} (u v : Fin w) :
    ¬isZSpiderNode (.notGate u v) := id

theorem not_isHBoxNode_notGate {w : ℕ} (u v : Fin w) :
    ¬isHBoxNode (.notGate u v) := id

/-- Definition 2.3 (`main.tex:393-402`): a ZH-diagram `D` is *hypergraph-like* when:
1. all spiders are Z-spiders (and no derived X-spiders or NOT gates remain),
2. every input and output wire is connected only to a unique Z-spider (never to an H-box),
3. every non-boundary wire connects a unique Z-spider to a unique H-box,
4. there is at most one wire between any given H-box and Z-spider (no parallel edges),
5. no two distinct H-boxes are connected to the exact same set of Z-spiders. -/
structure IsHypergraphLike {m n : ℕ} (D : ZHDiagram m n) : Prop where
  /-- All nodes are Z-spiders or H-boxes (no X-spiders or NOT gates). -/
  allZSpiders : ∀ v ∈ D.nodes, isZSpiderNode v ∨ isHBoxNode v
  /-- Every boundary wire is attached to a unique Z-spider (with multiplicity 1) and no H-box. -/
  boundaryOnlySpiders : ∀ w : Fin D.numWires, D.IsBoundaryWire w →
    (∃! idx : Fin D.nodes.length,
      isZSpiderNode (D.nodes[idx]) ∧ (D.nodes[idx]).wires.count w = 1) ∧
    (∀ idx : Fin D.nodes.length, isZSpiderNode (D.nodes[idx]) →
      (D.nodes[idx]).wires.count w ≤ 1) ∧
    (∀ idx : Fin D.nodes.length, isHBoxNode (D.nodes[idx]) → w ∉ (D.nodes[idx]).wires)
  /-- Every non-boundary wire connects a unique Z-spider to a unique H-box (multiplicity 1). -/
  internalBipartite : ∀ w : Fin D.numWires, ¬D.IsBoundaryWire w →
    (∃! s : Fin D.nodes.length,
      isZSpiderNode (D.nodes[s]) ∧ (D.nodes[s]).wires.count w = 1) ∧
    (∀ s : Fin D.nodes.length, isZSpiderNode (D.nodes[s]) →
      (D.nodes[s]).wires.count w ≤ 1) ∧
    (∃! h : Fin D.nodes.length,
      isHBoxNode (D.nodes[h]) ∧ (D.nodes[h]).wires.count w = 1) ∧
    (∀ h : Fin D.nodes.length, isHBoxNode (D.nodes[h]) →
      (D.nodes[h]).wires.count w ≤ 1)
  /-- No parallel edges: at most one wire connects any given H-box and Z-spider. -/
  noParallelEdges : ∀ (s h : Fin D.nodes.length),
    isZSpiderNode (D.nodes[s]) → isHBoxNode (D.nodes[h]) →
    ∀ w₁ w₂ : Fin D.numWires,
      w₁ ∈ (D.nodes[s]).wires → w₁ ∈ (D.nodes[h]).wires →
      w₂ ∈ (D.nodes[s]).wires → w₂ ∈ (D.nodes[h]).wires → w₁ = w₂
  /-- No two distinct H-boxes share the exact same set of neighboring Z-spiders. -/
  distinctHBoxNeighbors : ∀ (h₁ h₂ : Fin D.nodes.length),
    isHBoxNode (D.nodes[h₁]) → isHBoxNode (D.nodes[h₂]) →
    (∀ s : Fin D.nodes.length, isZSpiderNode (D.nodes[s]) →
      ((∃ w, w ∈ (D.nodes[s]).wires ∧ w ∈ (D.nodes[h₁]).wires) ↔
       (∃ w, w ∈ (D.nodes[s]).wires ∧ w ∈ (D.nodes[h₂]).wires))) →
    h₁ = h₂

end ZHDiagram

/-! ### Combinatorial Hypergraph-Like ZH Data & Definition 2.4 -/

/-- Combinatorial hypergraph data for a general complex-labelled hypergraph-like ZH-diagram
(generalizing Definition 4.1 `def:zh-data` from unit-circle phases to arbitrary complex H-box
labels, as needed for Lemma 2.6 `lem:ZH-to-hypergraph` and Appendix A/C). -/
@[ext] structure ComplexHypergraphZHData (m n : ℕ) : Type where
  /-- Number of Z-spiders $k$. -/
  spiders : ℕ
  /-- Number of H-boxes $l$. -/
  hboxes : ℕ
  /-- Incidence function $H : [l] \to \mathcal{P}([k])$. -/
  conn : Fin hboxes → Finset (Fin spiders)
  /-- Complex label on each H-box. -/
  label : Fin hboxes → ℂ
  /-- Input attachment function $I : [m] \to [k]$. -/
  inFn : Fin m → Fin spiders
  /-- Output attachment function $O : [n] \to [k]$. -/
  outFn : Fin n → Fin spiders
  /-- Distinct H-boxes are not connected to the exact same set of spiders (Definition 2.3). -/
  conn_injective : Function.Injective conn

namespace ComplexHypergraphZHData

/-- Direct path-sum style evaluation of `ComplexHypergraphZHData` (Eq. `eq:path-sum-eval`). -/
@[expose] def eval {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    Matrix (BitString n) (BitString m) ℂ :=
  fun y x ↦
    ∑ assign : BitString D.spiders,
      if (∀ i : Fin m, assign (D.inFn i) = x i) ∧ (∀ j : Fin n, assign (D.outFn j) = y j)
      then ∏ h : Fin D.hboxes, if ∀ s ∈ D.conn h, assign s = true then D.label h else 1
      else 0

theorem eval_apply {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (y : BitString n) (x : BitString m) :
    D.eval y x =
      ∑ assign : BitString D.spiders,
        if (∀ i : Fin m, assign (D.inFn i) = x i) ∧ (∀ j : Fin n, assign (D.outFn j) = y j)
        then ∏ h : Fin D.hboxes, if ∀ s ∈ D.conn h, assign s = true then D.label h else 1
        else 0 := rfl

/-- Underlying `Mathlib` `Hypergraph` of a hypergraph-like ZH-diagram whose hyperedges are the
nonempty H-box spider sets (Definition 2.4, `main.tex:404-408`). -/
def underlyingHypergraph {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    Hypergraph (Fin D.spiders) where
  vertexSet := Set.univ
  edgeSet := { e : Set (Fin D.spiders) |
    ∃ h : Fin D.hboxes, (D.conn h).Nonempty ∧ (D.conn h : Set (Fin D.spiders)) = e }
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Every hyperedge of `underlyingHypergraph` is non-empty (Definition 2.4). -/
theorem underlyingHypergraph_nonempty_edges {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    ∀ e ∈ D.underlyingHypergraph.edgeSet, e.Nonempty := by
  rintro e ⟨h, hne, rfl⟩
  exact Finset.coe_nonempty.mpr hne

/-- Wire index type for embedding `ComplexHypergraphZHData` as an open `ZHDiagram`:
`m` input wires, `n` output wires, and one internal wire per incidence `(h, s)`. -/
abbrev WireIndex {m n : ℕ} (D : ComplexHypergraphZHData m n) : Type :=
  Fin m ⊕ Fin n ⊕ { p : Fin D.hboxes × Fin D.spiders // p.2 ∈ D.conn p.1 }

/-- Canonical enumeration of `WireIndex D`. -/
private noncomputable def wireEquiv {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    WireIndex D ≃ Fin (Fintype.card (WireIndex D)) :=
  Fintype.equivFin (WireIndex D)

/-- Wire list attached to Z-spider `s` in `D.toZHDiagram`. -/
private noncomputable def spiderWires {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (s : Fin D.spiders) : List (Fin (Fintype.card (WireIndex D))) :=
  let e := wireEquiv D
  ((List.finRange m).filter (fun i ↦ D.inFn i = s)).map (fun i ↦ e (Sum.inl i)) ++
  ((List.finRange n).filter (fun j ↦ D.outFn j = s)).map (fun j ↦ e (Sum.inr (Sum.inl j))) ++
  ((List.finRange D.hboxes).filterMap fun h ↦
    if hs : s ∈ D.conn h then some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none)

/-- Wire list attached to H-box `h` in `D.toZHDiagram`. -/
private noncomputable def hboxWires {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (h : Fin D.hboxes) : List (Fin (Fintype.card (WireIndex D))) :=
  let e := wireEquiv D
  (List.finRange D.spiders).filterMap fun s ↦
    if hs : s ∈ D.conn h then some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none

/-- Z-spider nodes in the canonical open-diagram realization of `D`. -/
private noncomputable def spiderNodes {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    List (ZHNode (Fintype.card (WireIndex D))) :=
  (List.finRange D.spiders).map fun s ↦ ZHNode.zSpider (spiderWires D s)

/-- H-box nodes in the canonical open-diagram realization of `D`. -/
private noncomputable def hboxNodes {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    List (ZHNode (Fintype.card (WireIndex D))) :=
  (List.finRange D.hboxes).map fun h ↦ ZHNode.hBox (D.label h) (hboxWires D h)

/-- Canonical open `ZHDiagram` realization of `ComplexHypergraphZHData`. -/
noncomputable def toZHDiagram {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    ZHDiagram m n where
  numWires := Fintype.card (WireIndex D)
  inWire := fun i ↦ wireEquiv D (Sum.inl i)
  outWire := fun j ↦ wireEquiv D (Sum.inr (Sum.inl j))
  nodes := spiderNodes D ++ hboxNodes D

private theorem mem_filterMap_inc_iff {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (e : WireIndex D ≃ Fin (Fintype.card (WireIndex D)))
    (s : Fin D.spiders) (w : Fin (Fintype.card (WireIndex D))) :
    w ∈ ((List.finRange D.hboxes).filterMap fun h ↦
      if hs : s ∈ D.conn h then some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none) ↔
    ∃ (h : Fin D.hboxes) (hs : s ∈ D.conn h), e (Sum.inr (Sum.inr ⟨(h, s), hs⟩)) = w := by
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨h, hh⟩
    split_ifs at hh with hs
    exact ⟨h, hs, Option.some.inj hh⟩
  · rintro ⟨h, hs, rfl⟩
    exact ⟨h, by simp [hs]⟩

private theorem mem_filterMap_hbox_iff {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (e : WireIndex D ≃ Fin (Fintype.card (WireIndex D)))
    (h : Fin D.hboxes) (w : Fin (Fintype.card (WireIndex D))) :
    w ∈ ((List.finRange D.spiders).filterMap fun s ↦
      if hs : s ∈ D.conn h then some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none) ↔
    ∃ (s : Fin D.spiders) (hs : s ∈ D.conn h), e (Sum.inr (Sum.inr ⟨(h, s), hs⟩)) = w := by
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨s, hs'⟩
    split_ifs at hs' with hs
    exact ⟨s, hs, Option.some.inj hs'⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, by simp [hs]⟩

private theorem mem_spiderWires_iff {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (s : Fin D.spiders) (w : Fin (Fintype.card (WireIndex D))) :
    w ∈ spiderWires D s ↔
      (∃ i : Fin m, D.inFn i = s ∧ wireEquiv D (Sum.inl i) = w) ∨
      (∃ j : Fin n, D.outFn j = s ∧ wireEquiv D (Sum.inr (Sum.inl j)) = w) ∨
      (∃ (h : Fin D.hboxes) (hs : s ∈ D.conn h),
        wireEquiv D (Sum.inr (Sum.inr ⟨(h, s), hs⟩)) = w) := by
  simp only [spiderWires, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, mem_filterMap_inc_iff, or_assoc]

private theorem mem_hboxWires_iff {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (h : Fin D.hboxes) (w : Fin (Fintype.card (WireIndex D))) :
    w ∈ hboxWires D h ↔
      ∃ (s : Fin D.spiders) (hs : s ∈ D.conn h),
        wireEquiv D (Sum.inr (Sum.inr ⟨(h, s), hs⟩)) = w :=
  mem_filterMap_hbox_iff D (wireEquiv D) h w

private theorem nodup_filterMap_of_inj {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → Option β) (hf : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih hl.2
    | some b =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨a', ha', hfa'⟩
      have heq := hf a a' b hfa hfa'
      exact hl.1 (heq ▸ ha')

private theorem spiderWires_nodup {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (s : Fin D.spiders) : (spiderWires D s).Nodup := by
  dsimp only [spiderWires]
  have hn1 : (((List.finRange m).filter (fun i ↦ D.inFn i = s)).map
      (fun i ↦ wireEquiv D (Sum.inl i))).Nodup :=
    ((List.nodup_finRange m).filter _).map fun _ _ h ↦ Sum.inl.inj ((wireEquiv D).injective h)
  have hn2 : (((List.finRange n).filter (fun j ↦ D.outFn j = s)).map
      (fun j ↦ wireEquiv D (Sum.inr (Sum.inl j)))).Nodup :=
    ((List.nodup_finRange n).filter _).map fun _ _ h ↦
      Sum.inl.inj (Sum.inr.inj ((wireEquiv D).injective h))
  have hn3 : ((List.finRange D.hboxes).filterMap fun h ↦
      if hs : s ∈ D.conn h then
        some (wireEquiv D (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none).Nodup :=
    nodup_filterMap_of_inj (List.nodup_finRange D.hboxes) _ fun h₁ h₂ w hw₁ hw₂ ↦ by
      split_ifs at hw₁ with hs₁
      split_ifs at hw₂ with hs₂
      have h := (wireEquiv D).injective ((Option.some.inj hw₁).trans (Option.some.inj hw₂).symm)
      exact congrArg Prod.fst (Subtype.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h)))
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hn1, hn2, fun w₁ hw1 w₂ hw2 heq ↦ ?_⟩, hn3, fun w₁ hw12 w₂ hw3 heq ↦ ?_⟩
  · subst heq
    simp only [List.mem_map] at hw1 hw2
    rcases hw1 with ⟨i, _, rfl⟩
    rcases hw2 with ⟨j, _, heq⟩
    exact Sum.inl_ne_inr ((wireEquiv D).injective heq).symm
  · subst heq
    rw [mem_filterMap_inc_iff] at hw3
    rcases hw3 with ⟨h, hs, rfl⟩
    rw [List.mem_append] at hw12
    rcases hw12 with hw1 | hw2
    · simp only [List.mem_map] at hw1
      rcases hw1 with ⟨i, _, heq⟩
      exact Sum.inl_ne_inr ((wireEquiv D).injective heq)
    · simp only [List.mem_map] at hw2
      rcases hw2 with ⟨j, _, heq⟩
      exact Sum.inl_ne_inr (Sum.inr.inj ((wireEquiv D).injective heq))

private theorem hboxWires_nodup {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (h : Fin D.hboxes) : (hboxWires D h).Nodup :=
  nodup_filterMap_of_inj (List.nodup_finRange D.spiders) _ fun s₁ s₂ w hw₁ hw₂ ↦ by
    split_ifs at hw₁ with hs₁
    split_ifs at hw₂ with hs₂
    have h' := (wireEquiv D).injective ((Option.some.inj hw₁).trans (Option.some.inj hw₂).symm)
    exact congrArg Prod.snd (Subtype.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h')))

private theorem nodes_len {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    (spiderNodes D ++ hboxNodes D).length = D.spiders + D.hboxes := by
  simp [spiderNodes, hboxNodes]

private theorem nodes_get_spider {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (idx : Fin (spiderNodes D ++ hboxNodes D).length) (hlt : idx.val < D.spiders) :
    (spiderNodes D ++ hboxNodes D)[idx] = ZHNode.zSpider (spiderWires D ⟨idx.val, hlt⟩) := by
  have hsLen : (spiderNodes D).length = D.spiders := by simp [spiderNodes]
  change (spiderNodes D ++ hboxNodes D)[idx.val] = _
  rw [List.getElem_append_left (by omega : idx.val < (spiderNodes D).length)]
  simp [spiderNodes]

private theorem nodes_get_hbox {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (idx : Fin (spiderNodes D ++ hboxNodes D).length) (hge : D.spiders ≤ idx.val) :
    (spiderNodes D ++ hboxNodes D)[idx] =
      ZHNode.hBox (D.label ⟨idx.val - D.spiders, by
        have hlt : idx.val < D.spiders + D.hboxes := nodes_len D ▸ idx.isLt; omega⟩)
        (hboxWires D ⟨idx.val - D.spiders, by
          have hlt : idx.val < D.spiders + D.hboxes := nodes_len D ▸ idx.isLt; omega⟩) := by
  have hsLen : (spiderNodes D).length = D.spiders := by simp [spiderNodes]
  have hlt : idx.val < D.spiders + D.hboxes := nodes_len D ▸ idx.isLt
  change (spiderNodes D ++ hboxNodes D)[idx.val] = _
  rw [List.getElem_append_right (by omega : (spiderNodes D).length ≤ idx.val)]
  simp [hboxNodes, hsLen]

private theorem nodes_isZ_iff {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (idx : Fin (spiderNodes D ++ hboxNodes D).length) :
    ZHDiagram.isZSpiderNode ((spiderNodes D ++ hboxNodes D)[idx]) ↔ idx.val < D.spiders := by
  by_cases hlt : idx.val < D.spiders
  · rw [nodes_get_spider D idx hlt]; simp [ZHDiagram.isZSpiderNode, hlt]
  · rw [nodes_get_hbox D idx (by omega)]; simp [ZHDiagram.isZSpiderNode, hlt]

private theorem nodes_isH_iff {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (idx : Fin (spiderNodes D ++ hboxNodes D).length) :
    ZHDiagram.isHBoxNode ((spiderNodes D ++ hboxNodes D)[idx]) ↔ D.spiders ≤ idx.val := by
  by_cases hlt : idx.val < D.spiders
  · rw [nodes_get_spider D idx hlt]; simp [ZHDiagram.isHBoxNode]; omega
  · rw [nodes_get_hbox D idx (by omega)]; simp [ZHDiagram.isHBoxNode]; omega

private theorem nodes_count_le_one_spider {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (w : Fin (Fintype.card (WireIndex D)))
    (idx : Fin (spiderNodes D ++ hboxNodes D).length)
    (hZ : ZHDiagram.isZSpiderNode ((spiderNodes D ++ hboxNodes D)[idx])) :
    ((spiderNodes D ++ hboxNodes D)[idx]).wires.count w ≤ 1 := by
  have hlt := (nodes_isZ_iff D idx).mp hZ
  rw [nodes_get_spider D idx hlt]
  exact List.nodup_iff_count_le_one.mp (spiderWires_nodup D ⟨idx.val, hlt⟩) w

private theorem nodes_count_le_one_hbox {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (w : Fin (Fintype.card (WireIndex D)))
    (idx : Fin (spiderNodes D ++ hboxNodes D).length)
    (hH : ZHDiagram.isHBoxNode ((spiderNodes D ++ hboxNodes D)[idx])) :
    ((spiderNodes D ++ hboxNodes D)[idx]).wires.count w ≤ 1 := by
  have hge := (nodes_isH_iff D idx).mp hH
  rw [nodes_get_hbox D idx hge]
  exact List.nodup_iff_count_le_one.mp (hboxWires_nodup D _) w

private theorem toZHDiagram_boundaryOnlySpiders {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (w : Fin (Fintype.card (WireIndex D)))
    (hw : (∃ i : Fin m, wireEquiv D (Sum.inl i) = w) ∨
          (∃ j : Fin n, wireEquiv D (Sum.inr (Sum.inl j)) = w)) :
    (∃! idx : Fin (spiderNodes D ++ hboxNodes D).length,
      ZHDiagram.isZSpiderNode ((spiderNodes D ++ hboxNodes D)[idx]) ∧
      ((spiderNodes D ++ hboxNodes D)[idx]).wires.count w = 1) ∧
    (∀ idx : Fin (spiderNodes D ++ hboxNodes D).length,
      ZHDiagram.isZSpiderNode ((spiderNodes D ++ hboxNodes D)[idx]) →
      ((spiderNodes D ++ hboxNodes D)[idx]).wires.count w ≤ 1) ∧
    (∀ idx : Fin (spiderNodes D ++ hboxNodes D).length,
      ZHDiagram.isHBoxNode ((spiderNodes D ++ hboxNodes D)[idx]) →
      w ∉ ((spiderNodes D ++ hboxNodes D)[idx]).wires) := by
  refine ⟨?_, nodes_count_le_one_spider D w, ?_⟩
  · rcases hw with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨⟨(D.inFn i).val, by rw [nodes_len]; omega⟩,
        ⟨(nodes_isZ_iff D _).mpr (D.inFn i).isLt, ?_⟩, ?_⟩
      · rw [nodes_get_spider D _ (D.inFn i).isLt]
        exact List.count_eq_one_of_mem (spiderWires_nodup D (D.inFn i))
          ((mem_spiderWires_iff D (D.inFn i) _).mpr (Or.inl ⟨i, rfl, rfl⟩))
      · intro idx ⟨hZ, hc⟩
        have hlt := (nodes_isZ_iff D idx).mp hZ
        have hmem : wireEquiv D (Sum.inl i) ∈ spiderWires D ⟨idx.val, hlt⟩ := by
          have := List.count_pos_iff.mp (hc.symm ▸ Nat.zero_lt_one)
          rwa [nodes_get_spider D idx hlt] at this
        rcases (mem_spiderWires_iff D _ _).mp hmem with
          ⟨i', hi', heq⟩ | ⟨j, _, heq⟩ | ⟨_, _, heq⟩
        · have hii' : i' = i := Sum.inl.inj ((wireEquiv D).injective heq)
          subst hii'
          have hval : idx.val = (D.inFn i').val := congrArg Fin.val hi'.symm
          exact Fin.ext hval
        · exact absurd ((wireEquiv D).injective heq) (Sum.inl_ne_inr).symm
        · exact absurd ((wireEquiv D).injective heq) (Sum.inl_ne_inr).symm
    · refine ⟨⟨(D.outFn j).val, by rw [nodes_len]; omega⟩,
        ⟨(nodes_isZ_iff D _).mpr (D.outFn j).isLt, ?_⟩, ?_⟩
      · rw [nodes_get_spider D _ (D.outFn j).isLt]
        exact List.count_eq_one_of_mem (spiderWires_nodup D (D.outFn j))
          ((mem_spiderWires_iff D (D.outFn j) _).mpr (Or.inr (Or.inl ⟨j, rfl, rfl⟩)))
      · intro idx ⟨hZ, hc⟩
        have hlt := (nodes_isZ_iff D idx).mp hZ
        have hmem : wireEquiv D (Sum.inr (Sum.inl j)) ∈ spiderWires D ⟨idx.val, hlt⟩ := by
          have := List.count_pos_iff.mp (hc.symm ▸ Nat.zero_lt_one)
          rwa [nodes_get_spider D idx hlt] at this
        rcases (mem_spiderWires_iff D _ _).mp hmem with
          ⟨i, _, heq⟩ | ⟨j', hj', heq⟩ | ⟨_, _, heq⟩
        · exact absurd ((wireEquiv D).injective heq) Sum.inl_ne_inr
        · have hjj' : j' = j := Sum.inl.inj (Sum.inr.inj ((wireEquiv D).injective heq))
          subst hjj'
          have hval : idx.val = (D.outFn j').val := congrArg Fin.val hj'.symm
          exact Fin.ext hval
        · exact absurd (Sum.inr.inj ((wireEquiv D).injective heq)) (Sum.inl_ne_inr).symm
  · intro idx hH hmem
    have hge := (nodes_isH_iff D idx).mp hH
    rw [nodes_get_hbox D idx hge] at hmem
    rcases (mem_hboxWires_iff D _ _).mp hmem with ⟨_, _, rfl⟩
    rcases hw with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Sum.inl_ne_inr ((wireEquiv D).injective hi)
    · exact Sum.inl_ne_inr (Sum.inr.inj ((wireEquiv D).injective hj))

private theorem toZHDiagram_internalBipartite {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (w : Fin (Fintype.card (WireIndex D)))
    (hnb : ¬((∃ i : Fin m, wireEquiv D (Sum.inl i) = w) ∨
             (∃ j : Fin n, wireEquiv D (Sum.inr (Sum.inl j)) = w))) :
    (∃! s : Fin (spiderNodes D ++ hboxNodes D).length,
      ZHDiagram.isZSpiderNode ((spiderNodes D ++ hboxNodes D)[s]) ∧
      ((spiderNodes D ++ hboxNodes D)[s]).wires.count w = 1) ∧
    (∀ s : Fin (spiderNodes D ++ hboxNodes D).length,
      ZHDiagram.isZSpiderNode ((spiderNodes D ++ hboxNodes D)[s]) →
      ((spiderNodes D ++ hboxNodes D)[s]).wires.count w ≤ 1) ∧
    (∃! h : Fin (spiderNodes D ++ hboxNodes D).length,
      ZHDiagram.isHBoxNode ((spiderNodes D ++ hboxNodes D)[h]) ∧
      ((spiderNodes D ++ hboxNodes D)[h]).wires.count w = 1) ∧
    (∀ h : Fin (spiderNodes D ++ hboxNodes D).length,
      ZHDiagram.isHBoxNode ((spiderNodes D ++ hboxNodes D)[h]) →
      ((spiderNodes D ++ hboxNodes D)[h]).wires.count w ≤ 1) := by
  rcases hew : (wireEquiv D).symm w with i | (j | ⟨⟨h, s⟩, hs⟩)
  · exfalso; exact hnb (Or.inl ⟨i, by rw [← hew, (wireEquiv D).apply_symm_apply]⟩)
  · exfalso; exact hnb (Or.inr ⟨j, by rw [← hew, (wireEquiv D).apply_symm_apply]⟩)
  · have hw_eq : w = wireEquiv D (Sum.inr (Sum.inr ⟨(h, s), hs⟩)) := by
      rw [← hew, (wireEquiv D).apply_symm_apply]
    subst hw_eq
    refine ⟨?_, nodes_count_le_one_spider D _, ?_, nodes_count_le_one_hbox D _⟩
    · refine ⟨⟨s.val, by rw [nodes_len]; omega⟩, ⟨(nodes_isZ_iff D _).mpr s.isLt, ?_⟩, ?_⟩
      · rw [nodes_get_spider D _ s.isLt]
        exact List.count_eq_one_of_mem (spiderWires_nodup D s)
          ((mem_spiderWires_iff D s _).mpr (Or.inr (Or.inr ⟨h, hs, rfl⟩)))
      · intro idx ⟨hZ, hc⟩
        have hlt := (nodes_isZ_iff D idx).mp hZ
        have hmem : wireEquiv D (Sum.inr (Sum.inr ⟨(h, s), hs⟩)) ∈
            spiderWires D ⟨idx.val, hlt⟩ := by
          have := List.count_pos_iff.mp (hc.symm ▸ Nat.zero_lt_one)
          rwa [nodes_get_spider D idx hlt] at this
        rcases (mem_spiderWires_iff D _ _).mp hmem with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · exact absurd ((wireEquiv D).injective heq) Sum.inl_ne_inr
        · exact absurd (Sum.inr.inj ((wireEquiv D).injective heq)) Sum.inl_ne_inr
        · have h' := Subtype.ext_iff.mp (Sum.inr.inj (Sum.inr.inj ((wireEquiv D).injective heq)))
          exact Fin.ext (congrArg (fun p : Fin D.hboxes × Fin D.spiders ↦ p.2.val) h')
    · refine ⟨⟨D.spiders + h.val, by rw [nodes_len]; omega⟩,
        ⟨(nodes_isH_iff D _).mpr (Nat.le_add_right _ _), ?_⟩, ?_⟩
      · rw [nodes_get_hbox D _ (Nat.le_add_right _ _)]
        have h1 : (⟨D.spiders + h.val - D.spiders, by omega⟩ : Fin D.hboxes) = h :=
          Fin.ext (by dsimp; omega)
        refine List.count_eq_one_of_mem (hboxWires_nodup D _) ?_
        simp only [ZHNode.wires_hBox, h1, mem_hboxWires_iff]
        exact ⟨s, hs, rfl⟩
      · intro idx ⟨hH, hc⟩
        have hge := (nodes_isH_iff D idx).mp hH
        have hlt : idx.val < D.spiders + D.hboxes := nodes_len D ▸ idx.isLt
        have hmem : wireEquiv D (Sum.inr (Sum.inr ⟨(h, s), hs⟩)) ∈
            hboxWires D ⟨idx.val - D.spiders, by omega⟩ := by
          have := List.count_pos_iff.mp (hc.symm ▸ Nat.zero_lt_one)
          rwa [nodes_get_hbox D idx hge] at this
        rcases (mem_hboxWires_iff D _ _).mp hmem with ⟨_, _, heq⟩
        have h' := Subtype.ext_iff.mp (Sum.inr.inj (Sum.inr.inj ((wireEquiv D).injective heq)))
        have hval : idx.val - D.spiders = h.val :=
          congrArg (fun p : Fin D.hboxes × Fin D.spiders ↦ p.1.val) h'
        ext; dsimp; omega

private theorem toZHDiagram_noParallelEdges {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (sIdx hIdx : Fin (spiderNodes D ++ hboxNodes D).length)
    (hZ : ZHDiagram.isZSpiderNode ((spiderNodes D ++ hboxNodes D)[sIdx]))
    (hH : ZHDiagram.isHBoxNode ((spiderNodes D ++ hboxNodes D)[hIdx]))
    (w₁ w₂ : Fin (Fintype.card (WireIndex D)))
    (hw1s : w₁ ∈ ((spiderNodes D ++ hboxNodes D)[sIdx]).wires)
    (hw1h : w₁ ∈ ((spiderNodes D ++ hboxNodes D)[hIdx]).wires)
    (hw2s : w₂ ∈ ((spiderNodes D ++ hboxNodes D)[sIdx]).wires)
    (hw2h : w₂ ∈ ((spiderNodes D ++ hboxNodes D)[hIdx]).wires) : w₁ = w₂ := by
  have hlt := (nodes_isZ_iff D sIdx).mp hZ
  have hge := (nodes_isH_iff D hIdx).mp hH
  rw [nodes_get_hbox D hIdx hge] at hw1h hw2h
  rcases (mem_hboxWires_iff D _ _).mp hw1h with ⟨s₁, hs₁, rfl⟩
  rcases (mem_hboxWires_iff D _ _).mp hw2h with ⟨s₂, hs₂, rfl⟩
  rw [nodes_get_spider D sIdx hlt] at hw1s hw2s
  have extS : ∀ (s' : Fin D.spiders) (h' : Fin D.hboxes) (hs' : s' ∈ D.conn h'),
      wireEquiv D (Sum.inr (Sum.inr ⟨(h', s'), hs'⟩)) ∈ spiderWires D ⟨sIdx.val, hlt⟩ →
      s' = ⟨sIdx.val, hlt⟩ := by
    intro s' h' hs' hm
    rcases (mem_spiderWires_iff D _ _).mp hm with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
    · exact absurd ((wireEquiv D).injective heq) Sum.inl_ne_inr
    · exact absurd (Sum.inr.inj ((wireEquiv D).injective heq)) Sum.inl_ne_inr
    · have h'' := Subtype.ext_iff.mp (Sum.inr.inj (Sum.inr.inj ((wireEquiv D).injective heq)))
      exact (congrArg Prod.snd h'').symm
  have hs12 : s₁ = s₂ := (extS s₁ _ hs₁ hw1s).trans (extS s₂ _ hs₂ hw2s).symm
  subst hs12
  rfl

private theorem toZHDiagram_distinctHBoxNeighbors {m n : ℕ} (D : ComplexHypergraphZHData m n)
    (hIdx₁ hIdx₂ : Fin (spiderNodes D ++ hboxNodes D).length)
    (hH₁ : ZHDiagram.isHBoxNode ((spiderNodes D ++ hboxNodes D)[hIdx₁]))
    (hH₂ : ZHDiagram.isHBoxNode ((spiderNodes D ++ hboxNodes D)[hIdx₂]))
    (hiff : ∀ s : Fin (spiderNodes D ++ hboxNodes D).length,
      ZHDiagram.isZSpiderNode ((spiderNodes D ++ hboxNodes D)[s]) →
      ((∃ w, w ∈ ((spiderNodes D ++ hboxNodes D)[s]).wires ∧
             w ∈ ((spiderNodes D ++ hboxNodes D)[hIdx₁]).wires) ↔
       (∃ w, w ∈ ((spiderNodes D ++ hboxNodes D)[s]).wires ∧
             w ∈ ((spiderNodes D ++ hboxNodes D)[hIdx₂]).wires))) :
    hIdx₁ = hIdx₂ := by
  have hge₁ := (nodes_isH_iff D hIdx₁).mp hH₁
  have hge₂ := (nodes_isH_iff D hIdx₂).mp hH₂
  have hlt₁ : hIdx₁.val < D.spiders + D.hboxes := nodes_len D ▸ hIdx₁.isLt
  have hlt₂ : hIdx₂.val < D.spiders + D.hboxes := nodes_len D ▸ hIdx₂.isLt
  have hconn : D.conn ⟨hIdx₁.val - D.spiders, by omega⟩ =
      D.conn ⟨hIdx₂.val - D.spiders, by omega⟩ := by
    ext s
    let sIdx : Fin (spiderNodes D ++ hboxNodes D).length := ⟨s.val, by rw [nodes_len]; omega⟩
    have hmem_equiv : ∀ (hIdx : Fin (spiderNodes D ++ hboxNodes D).length)
        (hge : D.spiders ≤ hIdx.val),
        (∃ w, w ∈ ((spiderNodes D ++ hboxNodes D)[sIdx]).wires ∧
              w ∈ ((spiderNodes D ++ hboxNodes D)[hIdx]).wires) ↔
        s ∈ D.conn ⟨hIdx.val - D.spiders, by
          have hlt : hIdx.val < D.spiders + D.hboxes := nodes_len D ▸ hIdx.isLt; omega⟩ := by
      intro hIdx hge
      have hlt : hIdx.val < D.spiders + D.hboxes := nodes_len D ▸ hIdx.isLt
      rw [nodes_get_spider D sIdx s.isLt, nodes_get_hbox D hIdx hge]
      constructor
      · rintro ⟨w, hws, hwh⟩
        rcases (mem_hboxWires_iff D _ _).mp hwh with ⟨s', hs', rfl⟩
        rcases (mem_spiderWires_iff D _ _).mp hws with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · exact absurd ((wireEquiv D).injective heq) Sum.inl_ne_inr
        · exact absurd (Sum.inr.inj ((wireEquiv D).injective heq)) Sum.inl_ne_inr
        · have h'' := Subtype.ext_iff.mp (Sum.inr.inj (Sum.inr.inj ((wireEquiv D).injective heq)))
          have hss' : s = s' := congrArg Prod.snd h''
          exact hss' ▸ hs'
      · intro hs
        refine ⟨wireEquiv D (Sum.inr (Sum.inr ⟨(⟨hIdx.val - D.spiders, by omega⟩, s), hs⟩)), ?_, ?_⟩
        · exact (mem_spiderWires_iff D s _).mpr (Or.inr (Or.inr ⟨_, hs, rfl⟩))
        · exact (mem_hboxWires_iff D _ _).mpr ⟨s, hs, rfl⟩
    rw [← hmem_equiv hIdx₁ hge₁, ← hmem_equiv hIdx₂ hge₂]
    exact hiff sIdx ((nodes_isZ_iff D sIdx).mpr s.isLt)
  have hval : hIdx₁.val - D.spiders = hIdx₂.val - D.spiders :=
    congrArg Fin.val (D.conn_injective hconn)
  ext; omega

/-- The canonical realization `D.toZHDiagram` satisfies all 5 conditions of Definition 2.3
(`IsHypergraphLike`). -/
theorem toZHDiagram_isHypergraphLike {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    D.toZHDiagram.IsHypergraphLike := by
  dsimp only [toZHDiagram]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · left; simp only [spiderNodes, List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; trivial
    · right; simp only [hboxNodes, List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; trivial
  · exact toZHDiagram_boundaryOnlySpiders D
  · exact toZHDiagram_internalBipartite D
  · exact toZHDiagram_noParallelEdges D
  · exact toZHDiagram_distinctHBoxNeighbors D

/-- Equation (4) (`eq:path-sum-eval`, `main.tex:680`): evaluating the open `ZHDiagram` realization
of `ComplexHypergraphZHData` yields its exact path-sum evaluation formula. -/
theorem eval_toZHDiagram {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    D.toZHDiagram.eval = D.eval := by
  classical
  ext y x
  dsimp only [toZHDiagram, spiderNodes, hboxNodes, spiderWires, hboxWires]
  rw [ZHDiagram.eval_apply, ComplexHypergraphZHData.eval_apply]
  set e := wireEquiv D
  let wireOf (sAssign : BitString D.spiders) : BitString (Fintype.card (WireIndex D)) :=
    fun w ↦
      match e.symm w with
      | Sum.inl i => sAssign (D.inFn i)
      | Sum.inr (Sum.inl j) => sAssign (D.outFn j)
      | Sum.inr (Sum.inr p) => sAssign p.1.2
  have hprod_z : ∀ assign : BitString (Fintype.card (WireIndex D)),
      (((List.finRange D.spiders).map fun s ↦
          (ZHNode.zSpider (
            ((List.finRange m).filter (fun i ↦ D.inFn i = s)).map (fun i ↦ e (Sum.inl i)) ++
            ((List.finRange n).filter (fun j ↦ D.outFn j = s)).map
              (fun j ↦ e (Sum.inr (Sum.inl j))) ++
            ((List.finRange D.hboxes).filterMap fun h ↦
              if hs : s ∈ D.conn h then some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none))
          ).weight assign)).prod =
        ∑ sAssign : BitString D.spiders, if assign = wireOf sAssign then 1 else 0 := by
    intro assign
    have hfactor : ∀ s : Fin D.spiders,
        (ZHNode.zSpider (
          ((List.finRange m).filter (fun i ↦ D.inFn i = s)).map (fun i ↦ e (Sum.inl i)) ++
          ((List.finRange n).filter (fun j ↦ D.outFn j = s)).map
            (fun j ↦ e (Sum.inr (Sum.inl j))) ++
          ((List.finRange D.hboxes).filterMap fun h ↦
            if hs : s ∈ D.conn h then some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none))
        ).weight assign =
        ∑ b : Bool,
          if (∀ i : Fin m, D.inFn i = s → assign (e (Sum.inl i)) = b) ∧
             (∀ j : Fin n, D.outFn j = s → assign (e (Sum.inr (Sum.inl j))) = b) ∧
             (∀ (h : Fin D.hboxes) (hs : s ∈ D.conn h),
               assign (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) = b)
          then 1 else 0 := by
      intro s
      simp only [ZHNode.weight_zSpider, Fintype.sum_bool]
      have hiff : ∀ b : Bool,
          (∀ u ∈ (((List.finRange m).filter (fun i ↦ D.inFn i = s)).map (fun i ↦ e (Sum.inl i)) ++
                  ((List.finRange n).filter (fun j ↦ D.outFn j = s)).map
                    (fun j ↦ e (Sum.inr (Sum.inl j))) ++
                  ((List.finRange D.hboxes).filterMap fun h ↦
                    if hs : s ∈ D.conn h then
                      some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none)),
            assign u = b) ↔
          (∀ i : Fin m, D.inFn i = s → assign (e (Sum.inl i)) = b) ∧
          (∀ j : Fin n, D.outFn j = s → assign (e (Sum.inr (Sum.inl j))) = b) ∧
          (∀ (h : Fin D.hboxes) (hs : s ∈ D.conn h),
            assign (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) = b) := by
        intro b
        simp only [List.mem_append, or_imp, forall_and, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, mem_filterMap_inc_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h2, fun h hs ↦ h3 _ h hs rfl⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, fun _ h hs heq ↦ heq ▸ h3 h hs⟩
      simp_rw [hiff false, hiff true]
      rw [add_comm]
    rw [prod_map_finRange]
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun sAssign _ ↦ ?_
    have hiff :
        (∀ s : Fin D.spiders,
          (∀ i : Fin m, D.inFn i = s → assign (e (Sum.inl i)) = sAssign s) ∧
          (∀ j : Fin n, D.outFn j = s → assign (e (Sum.inr (Sum.inl j))) = sAssign s) ∧
          (∀ (h : Fin D.hboxes) (hs : s ∈ D.conn h),
            assign (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) = sAssign s)) ↔
        assign = wireOf sAssign := by
      constructor
      · intro hall
        funext w
        have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
        conv_lhs => rw [hw]
        dsimp only [wireOf]
        cases hsw : e.symm w with
        | inl i => exact (hall (D.inFn i)).1 i rfl
        | inr r =>
          cases r with
          | inl j => exact (hall (D.outFn j)).2.1 j rfl
          | inr p => exact (hall p.1.2).2.2 p.1.1 p.2
      · rintro rfl s
        refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun h hs ↦ ?_⟩
        · simp [wireOf, hi]
        · simp [wireOf, hj]
        · simp [wireOf]
    by_cases heq : assign = wireOf sAssign
    · have hall := hiff.mpr heq
      simp only [heq, ↓reduceIte]
      refine Finset.prod_eq_one fun s _ ↦ ?_
      split_ifs with hs
      · rfl
      · exact absurd (heq ▸ hall s) hs
    · simp only [heq, ↓reduceIte]
      have hnot : ¬∀ s, (∀ i : Fin m, D.inFn i = s → assign (e (Sum.inl i)) = sAssign s) ∧
          (∀ j : Fin n, D.outFn j = s → assign (e (Sum.inr (Sum.inl j))) = sAssign s) ∧
          (∀ (h : Fin D.hboxes) (hs : s ∈ D.conn h),
            assign (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) = sAssign s) := fun h ↦ heq (hiff.mp h)
      rcases Classical.not_forall.mp hnot with ⟨s, hfalse⟩
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      split_ifs
      rfl
  have hprod_h : ∀ sAssign : BitString D.spiders,
      (((List.finRange D.hboxes).map fun h ↦
          (ZHNode.hBox (D.label h) (
            (List.finRange D.spiders).filterMap fun s ↦
              if hs : s ∈ D.conn h then
                some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none)).weight
          (wireOf sAssign))).prod =
        ∏ h : Fin D.hboxes, if ∀ s ∈ D.conn h, sAssign s = true then D.label h else 1 := by
    intro sAssign
    rw [prod_map_finRange]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    simp only [ZHNode.weight_hBox]
    have hiff :
        (∀ u ∈ ((List.finRange D.spiders).filterMap fun s ↦
            if hs : s ∈ D.conn h then
              some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none),
          wireOf sAssign u = true) ↔
        ∀ s ∈ D.conn h, sAssign s = true := by
      simp only [mem_filterMap_hbox_iff, forall_exists_index]
      constructor
      · intro hall s hs
        simpa [wireOf] using hall _ s hs rfl
      · rintro hall _ s hs rfl
        simpa [wireOf] using hall s hs
    rw [if_congr hiff rfl rfl]
  simp only [List.map_append, List.prod_append, List.map_map]
  have hrewrite : ∀ assign : BitString (Fintype.card (WireIndex D)),
      (if (∀ i : Fin m, assign (e (Sum.inl i)) = x i) ∧
          (∀ j : Fin n, assign (e (Sum.inr (Sum.inl j))) = y j)
       then
         ((List.finRange D.spiders).map ((fun v : ZHNode _ ↦ v.weight assign) ∘ fun s ↦
           ZHNode.zSpider (
             ((List.finRange m).filter (fun i ↦ D.inFn i = s)).map (fun i ↦ e (Sum.inl i)) ++
             ((List.finRange n).filter (fun j ↦ D.outFn j = s)).map
               (fun j ↦ e (Sum.inr (Sum.inl j))) ++
             ((List.finRange D.hboxes).filterMap fun h ↦
               if hs : s ∈ D.conn h then
                 some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none)))).prod *
         ((List.finRange D.hboxes).map ((fun v : ZHNode _ ↦ v.weight assign) ∘ fun h ↦
           ZHNode.hBox (D.label h) (
             (List.finRange D.spiders).filterMap fun s ↦
               if hs : s ∈ D.conn h then
                 some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none))).prod
       else 0) =
      ∑ sAssign : BitString D.spiders,
        if assign = wireOf sAssign then
          if (∀ i : Fin m, sAssign (D.inFn i) = x i) ∧ (∀ j : Fin n, sAssign (D.outFn j) = y j)
          then ∏ h : Fin D.hboxes, if ∀ s ∈ D.conn h, sAssign s = true then D.label h else 1
          else 0
        else 0 := by
    intro assign
    have hz :
        ((List.finRange D.spiders).map ((fun v : ZHNode _ ↦ v.weight assign) ∘ fun s ↦
          ZHNode.zSpider (
            ((List.finRange m).filter (fun i ↦ D.inFn i = s)).map (fun i ↦ e (Sum.inl i)) ++
            ((List.finRange n).filter (fun j ↦ D.outFn j = s)).map
              (fun j ↦ e (Sum.inr (Sum.inl j))) ++
            ((List.finRange D.hboxes).filterMap fun h ↦
              if hs : s ∈ D.conn h then
                some (e (Sum.inr (Sum.inr ⟨(h, s), hs⟩))) else none)))).prod =
        ∑ sAssign : BitString D.spiders, if assign = wireOf sAssign then 1 else 0 :=
      hprod_z assign
    rw [hz, Finset.sum_mul]
    split_ifs with hbd
    · refine Finset.sum_congr rfl fun sAssign _ ↦ ?_
      by_cases heq : assign = wireOf sAssign
      · subst heq
        have hbd' : (∀ i : Fin m, sAssign (D.inFn i) = x i) ∧
            (∀ j : Fin n, sAssign (D.outFn j) = y j) := by
          simpa [wireOf] using hbd
        simp only [↓reduceIte, one_mul, hbd', implies_true, and_self]
        exact hprod_h sAssign
      · simp [heq]
    · symm
      refine Finset.sum_eq_zero fun sAssign _ ↦ ?_
      by_cases heq : assign = wireOf sAssign
      · subst heq
        have hbd' : ¬((∀ i : Fin m, sAssign (D.inFn i) = x i) ∧
            (∀ j : Fin n, sAssign (D.outFn j) = y j)) := by
          simpa [wireOf] using hbd
        simp [hbd']
      · simp [heq]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sAssign _ ↦ ?_
  rw [Finset.sum_ite_eq' Finset.univ (wireOf sAssign)]
  simp only [Finset.mem_univ, ↓reduceIte]

/-! ### Definition 2.4: Simple Hypergraphs vs. `SimpleGraph` (`main.tex:405-408`) -/

/-- A hypergraph is *simple* when every hyperedge has cardinality 2 (Definition 2.4). -/
@[expose] def IsSimpleHypergraph {V : Type*} (G : Hypergraph V) : Prop :=
  ∀ e ∈ G.edgeSet, e.ncard = 2

/-- Convert a `Mathlib` `SimpleGraph V` into a `Hypergraph V` on `Set.univ` whose hyperedges are
the 2-element pairs `{u, v}` with `G.Adj u v` (Definition 2.4). -/
def simpleGraphToHypergraph {V : Type*} (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := { e : Set V | ∃ u v : V, G.Adj u v ∧ e = {u, v} }
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Convert a simple hypergraph on `Set.univ` into a `Mathlib` `SimpleGraph V`. -/
def hypergraphToSimpleGraph {V : Type*} (G : Hypergraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Set V) ∈ G.edgeSet
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `simpleGraphToHypergraph G` is a simple hypergraph (every edge has cardinality 2). -/
theorem isSimpleHypergraph_simpleGraphToHypergraph {V : Type*} (G : SimpleGraph V) :
    IsSimpleHypergraph (simpleGraphToHypergraph G) := by
  rintro e ⟨u, v, hadj, rfl⟩
  exact Set.ncard_pair hadj.ne

/-- Left inverse: recovering `G` from `simpleGraphToHypergraph G`. -/
theorem hypergraphToSimpleGraph_simpleGraphToHypergraph {V : Type*} (G : SimpleGraph V) :
    hypergraphToSimpleGraph (simpleGraphToHypergraph G) = G := by
  ext u v
  simp only [hypergraphToSimpleGraph, simpleGraphToHypergraph, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨huv, u', v', hadj, heq⟩
    have hmem1 : u ∈ ({u', v'} : Set V) := heq ▸ Set.mem_insert u {v}
    have hmem2 : v ∈ ({u', v'} : Set V) := heq ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
    · exact absurd rfl huv
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl huv
  · intro hadj
    exact ⟨hadj.ne, u, v, hadj, rfl⟩

/-- Right inverse: recovering a simple hypergraph on `Set.univ` from its `SimpleGraph`. -/
theorem simpleGraphToHypergraph_hypergraphToSimpleGraph {V : Type*} (G : Hypergraph V)
    (hV : G.vertexSet = Set.univ) (hS : IsSimpleHypergraph G) :
    simpleGraphToHypergraph (hypergraphToSimpleGraph G) = G := by
  ext x
  · simp [simpleGraphToHypergraph, hV]
  · simp only [simpleGraphToHypergraph, hypergraphToSimpleGraph, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, v, ⟨_, hmem⟩, rfl⟩
      exact hmem
    · intro hmem
      have hcard := hS x hmem
      rcases Set.ncard_eq_two.mp hcard with ⟨u, v, hne, rfl⟩
      exact ⟨u, v, ⟨hne, hmem⟩, rfl⟩

/-- `main.tex:408`: the underlying hypergraph of a hypergraph-like ZH-diagram is a simple graph
if and only if every non-scalar H-box has arity 2. -/
theorem isSimpleHypergraph_underlyingHypergraph_iff {m n : ℕ} (D : ComplexHypergraphZHData m n) :
    IsSimpleHypergraph D.underlyingHypergraph ↔
      ∀ h : Fin D.hboxes, (D.conn h).Nonempty → (D.conn h).card = 2 := by
  constructor
  · intro hS h hne
    have := hS (D.conn h : Set (Fin D.spiders)) ⟨h, hne, rfl⟩
    simpa [Set.ncard_coe_finset] using this
  · rintro harity e ⟨h, hne, rfl⟩
    simpa [Set.ncard_coe_finset] using harity h hne

end ComplexHypergraphZHData

end Papers.arxiv_2003_13564
