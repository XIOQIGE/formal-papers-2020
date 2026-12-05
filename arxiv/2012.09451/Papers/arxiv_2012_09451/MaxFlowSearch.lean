module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Guo, Mingyu Xiao, Yi Zhou, Dongxiang
   Zhang, Kian-Lee Tan, "Enhancing Balanced Graph Edge Partition with Effective Local Search",
   arXiv:2012.09451, https://arxiv.org/abs/2012.09451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import Papers.arxiv_2012_09451.Blocks

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Independent Block Sets and Max-Flow Local Search (`LS-F`, `arXiv:2012.09451`)

This module formalizes Section 5 (*An Algorithm Based on Max Flow: LS-F*, `main.tex:383-473`) of
Zhenyu Guo, Mingyu Xiao, Yi Zhou, Dongxiang Zhang, and Kian-Lee Tan,
*Enhancing Balanced Graph Edge Partition with Effective Local Search* (`arXiv:2012.09451`).

The max-flow subproblem `MF(C)` (`main.tex:424-458`) is instantiated directly on
`Cslib.Algorithms.Lean.MaxFlow.Network` from `CslibFrontier.Algorithms.Lean.MaxFlow.Basic`, and
solved constructively via `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` from
`CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp`.

## Main definitions

* `Papers.arxiv_2012_09451.LSFVertex`: vertex type `V_H = V_edge ∪ V_part ∪ {v_source, v_sink}`
  of the directed flow network `H` (`main.tex:424-432`).
* `Papers.arxiv_2012_09451.lsfNetwork`: the directed capacity network `H = (V_H, A_H)`
  (`main.tex:427-432`) as a `Cslib.Algorithms.Lean.MaxFlow.Network (LSFVertex G k)`.
* `Papers.arxiv_2012_09451.lsfEdmondsKarpFlow`: integral maximum flow computed via
  `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` and `Flow.ofReindex`.
* `Papers.arxiv_2012_09451.blockFlowIndicator`, `Papers.arxiv_2012_09451.acceptedBlocks`,
  `Papers.arxiv_2012_09451.flowAdjTarget`, and `Papers.arxiv_2012_09451.mfAdjust`: indicator
  `I(C)`, accepted block set `C'`, and simultaneous max-flow adjustment `MF(C)`
  (`main.tex:445-458`).
* `Papers.arxiv_2012_09451.greedyIndepBlockSet`, `Papers.arxiv_2012_09451.lsFStep`, and
  `Papers.arxiv_2012_09451.lsF`: greedy selection of an independent block set (at most one block
  per part, `main.tex:466-468`) and bounded-round `LS-F` algorithm (`main.tex:460-472`).

## Main results

* `AreIndepBlocks.disjoint_adjEdgesIncident_of_ne_part` and
  `AreIndepBlocks.not_incident_of_ne_part`: distinct-part independent blocks have disjoint incident
  adjustable edge sets and no cross-incident edges (`main.tex:408-410`).
* `same_part_indep_blocks_share_adjEdge`: concrete witness noting that two distinct blocks in the
  *same* part can share an adjustable edge (clarifying `main.tex:408`, while `LS-F` selects at most
  one block per part at `main.tex:466`).
* `exists_lsf_maxFlow` and `lsfEdmondsKarpFlow_isMaxFlow`: existence and constructive Edmonds–Karp
  optimality of an integral maximum flow on `lsfNetwork`.
* `existsUnique_flow_target`: every saturated edge vertex `v_e` routes to a unique reachable part
  `E_j ≠ E_i` (`main.tex:451-452`).
* `mfAdjust_isAlphaBalanced`: `MF(C)` preserves `α`-balance (`main.tex:450-453`).
* `mfAdjust_totalVertexCopies_le` and `mfAdjust_rf_decrease`: simultaneous movement of accepted
  independent blocks decreases `RF` by at least
  `(1 / |V|) ∑_{B ∈ C'} |V(B) ∩ V(E_{dest(B)})|` (`main.tex:409-410,450-458`).
* `lsF_isAlphaBalanced` and `lsF_rf_le`: `LS-F` preserves `α`-balance and never increases `RF`.
-/

public section

namespace Papers.arxiv_2012_09451

open SimpleGraph Cslib.Algorithms.Lean.MaxFlow

section IndepBlockProperties

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

namespace EdgePartition

/-- Two independent blocks from distinct parts have extended distance at least `2` between every
pair of their vertices (`main.tex:402-406`). -/
theorem AreIndepBlocks.edist_ge_two_of_ne_part {P : EdgePartition G k} {B₁ B₂ : LocatedBlock P}
    (hind : P.AreIndepBlocks B₁ B₂) (hne : B₁.partIdx ≠ B₂.partIdx) :
    ∀ u ∈ B₁.subgraph.verts, ∀ v ∈ B₂.subgraph.verts, 2 ≤ G.edist u v := by
  rcases (P.areIndepBlocks_iff B₁ B₂).mp hind with heq | hdist
  · exact absurd heq hne
  · exact hdist

/-- Independent blocks from distinct parts have disjoint incident adjustable edge sets
(`main.tex:408`). -/
theorem AreIndepBlocks.disjoint_adjEdgesIncident_of_ne_part {P : EdgePartition G k}
    {B₁ B₂ : LocatedBlock P} (hne : B₁.partIdx ≠ B₂.partIdx) :
    Disjoint (P.adjEdgesIncident B₁.partIdx B₁.subgraph)
      (P.adjEdgesIncident B₂.partIdx B₂.subgraph) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  have h1 := ((P.mem_adjEdgesIncident_iff).mp he₁).1
  have h2 := ((P.mem_adjEdgesIncident_iff).mp he₂).1
  exact Set.disjoint_left.mp (P.disjoint_part hne) h1 h2

/-- If `B₁` and `B₂` are independent blocks from distinct parts, then no edge of `G` incident to
`B₂` (whether in `E(B₂)` or in `A_inc(B₂)`) can be incident to any vertex of `B₁` (`main.tex:408`).
-/
theorem AreIndepBlocks.not_incident_of_ne_part {P : EdgePartition G k} {B₁ B₂ : LocatedBlock P}
    (hind : P.AreIndepBlocks B₁ B₂) (hne : B₁.partIdx ≠ B₂.partIdx)
    {e : Sym2 V} (heG : e ∈ G.edgeSet) {u v : V}
    (hu : u ∈ B₁.subgraph.verts) (hv : v ∈ B₂.subgraph.verts) (hue : u ∈ e) :
    v ∉ e := by
  intro hve
  have hdist := two_le_edist_iff.mp (hind.edist_ge_two_of_ne_part hne u hu v hv)
  rcases e with ⟨a, b⟩
  rw [SimpleGraph.mem_edgeSet] at heG
  rw [Sym2.mem_iff] at hue hve
  rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
  · exact hdist.1 rfl
  · exact hdist.2 heG
  · exact hdist.2 heG.symm
  · exact hdist.1 rfl

end EdgePartition

/-- Clarifying witness for `main.tex:408`: two distinct blocks in the *same* part are independent
under Definition 5.1 (`main.tex:403`), yet can share an incident adjustable edge. In `K_3` with
`E_0 = {{0,1}}` and `E_1 = {{0,2},{1,2}}`, vertex blocks `{0}` and `{1}` in `E_0` are independent
and both incident to the adjustable edge `{0,1}`. Algorithm `LS-F` avoids this by selecting at most
one block per part (`main.tex:466`). -/
theorem same_part_indep_blocks_share_adjEdge :
    let G : SimpleGraph (Fin 3) := ⊤
    let P : EdgePartition G 2 := ⟨fun e ↦ if (e : Sym2 (Fin 3)) = s(0, 1) then 0 else 1⟩
    ∃ B₁ B₂ : EdgePartition.LocatedBlock P,
      B₁ ≠ B₂ ∧ P.AreIndepBlocks B₁ B₂ ∧
        s((0 : Fin 3), 1) ∈ P.adjEdgesIncident B₁.partIdx B₁.subgraph ∩
          P.adjEdgesIncident B₂.partIdx B₂.subgraph := by
  intro G P
  have he01 : s((0 : Fin 3), 1) ∈ P.part 0 := (P.mem_part_iff).mpr ⟨by simp [G], by simp [P]⟩
  have he02 : s((0 : Fin 3), 2) ∈ P.part 1 := (P.mem_part_iff).mpr ⟨by simp [G], by simp [P]⟩
  have he12 : s((1 : Fin 3), 2) ∈ P.part 1 := (P.mem_part_iff).mpr ⟨by simp [G], by simp [P]⟩
  have hadj01 : P.IsAdjustable s((0 : Fin 3), 1) := by
    rw [P.isAdjustable_iff he01]
    refine ⟨1, by decide, (P.reachable_iff).mpr ?_⟩
    exact ⟨(P.mem_partVerts_iff).mpr ⟨s(0, 2), he02, Sym2.mem_mk_left 0 2⟩,
      (P.mem_partVerts_iff).mpr ⟨s(1, 2), he12, Sym2.mem_mk_left 1 2⟩⟩
  have hmk : ∀ v : Fin 3, v = 0 ∨ v = 1 → P.IsBlock 0 (G.singletonSubgraph v) := by
    intro v hv
    have hv_in : v ∈ P.partVerts 0 := by
      rcases hv with rfl | rfl
      · exact (P.mem_partVerts_iff).mpr ⟨s(0, 1), he01, Sym2.mem_mk_left 0 1⟩
      · exact (P.mem_partVerts_iff).mpr ⟨s(0, 1), he01, Sym2.mem_mk_right 0 1⟩
    have hle : G.singletonSubgraph v ≤ P.blockSubgraph 0 := by
      refine ⟨?_, fun {_ _} h ↦ by simp at h⟩
      intro x hx
      rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hx
      subst hx
      rwa [EdgePartition.blockSubgraph_verts]
    rw [EdgePartition.isBlock_iff]
    refine ⟨⟨hle, Subgraph.singletonSubgraph_connected⟩, fun K ⟨hKsub, hKconn⟩ hCK ↦ ?_⟩
    have hKv : K.verts ⊆ (G.singletonSubgraph v).verts := by
      intro w hw
      have hvK : v ∈ K.verts := hCK.1 (by simp)
      obtain ⟨p⟩ := hKconn.coe ⟨w, hw⟩ ⟨v, hvK⟩
      cases p with
      | nil => simp
      | @cons _ u _ hadj _ =>
        have hblock := hKsub.2 hadj
        rw [EdgePartition.blockSubgraph_adj] at hblock
        have hfa := P.assign_eq_of_mem_part hblock.1
        have heq : s(w, u.1) = s(0, 1) := by
          by_contra hne
          simp [P, hne] at hfa
        exact absurd (heq ▸ hadj01) hblock.2
    refine ⟨hKv, fun {a b} hab ↦ ?_⟩
    have ha := hKv (K.edge_vert hab)
    have hb := hKv (K.edge_vert hab.symm)
    rw [singletonSubgraph_verts, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) (G.ne_of_adj (K.adj_sub hab))
  let B₁ : EdgePartition.LocatedBlock P := ⟨0, G.singletonSubgraph 0, hmk 0 (Or.inl rfl)⟩
  let B₂ : EdgePartition.LocatedBlock P := ⟨0, G.singletonSubgraph 1, hmk 1 (Or.inr rfl)⟩
  refine ⟨B₁, B₂, ?_, (P.areIndepBlocks_iff B₁ B₂).mpr (Or.inl rfl), ?_, ?_⟩
  · intro heq
    have hverts := congrArg (fun B : EdgePartition.LocatedBlock P ↦ B.subgraph.verts) heq
    have h0 : (0 : Fin 3) ∈ (G.singletonSubgraph 1).verts := by
      rw [← hverts]; simp [B₁]
    simp at h0
  · exact (P.mem_adjEdgesIncident_iff).mpr ⟨he01, hadj01, 0, by simp [B₁], Sym2.mem_mk_left 0 1⟩
  · exact (P.mem_adjEdgesIncident_iff).mpr ⟨he01, hadj01, 1, by simp [B₂], Sym2.mem_mk_right 0 1⟩

end IndepBlockProperties

section MaxFlowNetwork

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Vertex type `V_H = {v_source, v_sink} ∪ V_edge ∪ V_part` of the flow network `H`
(`main.tex:424-432`). -/
inductive LSFVertex (G : SimpleGraph V) (k : ℕ) : Type _
  /-- Source vertex `v_source`. -/
  | source : LSFVertex G k
  /-- Sink vertex `v_sink`. -/
  | sink : LSFVertex G k
  /-- Edge vertex `v_e` for an edge `e ∈ E(G)`. -/
  | edge (e : G.edgeSet) : LSFVertex G k
  /-- Part vertex `v_{E_i}` for part `i : Fin k`. -/
  | part (i : Fin k) : LSFVertex G k

/-- Equivalence between `LSFVertex G k` and `Unit ⊕ Unit ⊕ G.edgeSet ⊕ Fin k`. -/
def lsfVertexEquiv (G : SimpleGraph V) (k : ℕ) :
    LSFVertex G k ≃ Unit ⊕ Unit ⊕ G.edgeSet ⊕ Fin k where
  toFun
    | .source => Sum.inl ()
    | .sink => Sum.inr (Sum.inl ())
    | .edge e => Sum.inr (Sum.inr (Sum.inl e))
    | .part i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl ()) => .sink
    | Sum.inr (Sum.inr (Sum.inl e)) => .edge e
    | Sum.inr (Sum.inr (Sum.inr i)) => .part i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | e | i <;> rfl

instance [DecidableEq V] : DecidableEq (LSFVertex G k) :=
  fun a b ↦ decidable_of_iff (lsfVertexEquiv G k a = lsfVertexEquiv G k b)
    (lsfVertexEquiv G k).injective.eq_iff

/-- The union `⋃_{C ∈ Cset} A_inc(C)` of adjustable edges incident on blocks in `Cset`
(`main.tex:417,429`). -/
def unionAdjEdges (P : EdgePartition G k) (Cset : Finset (EdgePartition.LocatedBlock P)) :
    Set (Sym2 V) :=
  ⋃ B ∈ Cset, P.adjEdgesIncident B.partIdx B.subgraph

theorem mem_unionAdjEdges_iff (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) {e : Sym2 V} :
    e ∈ unionAdjEdges P Cset ↔ ∃ B ∈ Cset, e ∈ P.adjEdgesIncident B.partIdx B.subgraph := by
  unfold unionAdjEdges
  simp

/-- The directed flow network `H = (V_H, A_H)` from Section 5 (`main.tex:424-432`), instantiated as
a `Cslib.Algorithms.Lean.MaxFlow.Network (LSFVertex G k)`:
* `cap source (edge e) = 1` for `e ∈ ⋃_{C ∈ Cset} A_inc(C)`,
* `cap (edge e) (part j) = 1` for `e ∈ ⋃_{C ∈ Cset} A_inc(C)` and each reachable `j ≠ assign e`,
* `cap (part j) sink = Δ j`,
* `0` on all other arcs. -/
noncomputable def lsfNetwork (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) :
    Network (LSFVertex G k) := by
  classical
  exact { s := LSFVertex.source
          t := LSFVertex.sink
          cap := fun u v ↦
            match u, v with
            | .source, .edge e => if (e : Sym2 V) ∈ unionAdjEdges P Cset then 1 else 0
            | .edge e, .part j =>
              if (e : Sym2 V) ∈ unionAdjEdges P Cset ∧ j ≠ P.assign e ∧ P.Reachable j e then
                1
              else
                0
            | .part j, .sink => Δ j
            | _, _ => 0 }

@[simp]
theorem lsfNetwork_s (P : EdgePartition G k) (Cset : Finset (EdgePartition.LocatedBlock P))
    (Δ : Fin k → ℕ) : (lsfNetwork P Cset Δ).s = LSFVertex.source := by
  unfold lsfNetwork
  rfl

@[simp]
theorem lsfNetwork_t (P : EdgePartition G k) (Cset : Finset (EdgePartition.LocatedBlock P))
    (Δ : Fin k → ℕ) : (lsfNetwork P Cset Δ).t = LSFVertex.sink := by
  unfold lsfNetwork
  rfl

theorem lsfNetwork_s_ne_t (P : EdgePartition G k) (Cset : Finset (EdgePartition.LocatedBlock P))
    (Δ : Fin k → ℕ) : (lsfNetwork P Cset Δ).s ≠ (lsfNetwork P Cset Δ).t := by
  rw [lsfNetwork_s, lsfNetwork_t]
  rintro ⟨⟩

theorem lsfNetwork_cap_source_edge_of_mem (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) {e : G.edgeSet}
    (he : (e : Sym2 V) ∈ unionAdjEdges P Cset) :
    (lsfNetwork P Cset Δ).cap .source (.edge e) = 1 := by
  classical
  unfold lsfNetwork
  simp [he]

theorem lsfNetwork_cap_source_edge_of_notMem (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) {e : G.edgeSet}
    (he : (e : Sym2 V) ∉ unionAdjEdges P Cset) :
    (lsfNetwork P Cset Δ).cap .source (.edge e) = 0 := by
  classical
  unfold lsfNetwork
  simp [he]

theorem lsfNetwork_cap_edge_part_of_mem (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) {e : G.edgeSet} {j : Fin k}
    (he : (e : Sym2 V) ∈ unionAdjEdges P Cset) (hne : j ≠ P.assign e) (hr : P.Reachable j e) :
    (lsfNetwork P Cset Δ).cap (.edge e) (.part j) = 1 := by
  classical
  unfold lsfNetwork
  simp [he, hne, hr]

theorem lsfNetwork_cap_edge_part_of_notMem (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) {e : G.edgeSet} {j : Fin k}
    (h : ¬ ((e : Sym2 V) ∈ unionAdjEdges P Cset ∧ j ≠ P.assign e ∧ P.Reachable j e)) :
    (lsfNetwork P Cset Δ).cap (.edge e) (.part j) = 0 := by
  classical
  unfold lsfNetwork
  simp [h]

theorem lsfNetwork_cap_part_sink (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) (j : Fin k) :
    (lsfNetwork P Cset Δ).cap (.part j) .sink = Δ j := by
  unfold lsfNetwork
  rfl

theorem lsfNetwork_cap_source_not_edge_zero (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ)
    {v : LSFVertex G k} (hv : ∀ e : G.edgeSet, v ≠ .edge e) :
    (lsfNetwork P Cset Δ).cap .source v = 0 := by
  cases v with
  | source => unfold lsfNetwork; rfl
  | sink => unfold lsfNetwork; rfl
  | edge e => exact absurd rfl (hv e)
  | part _ => unfold lsfNetwork; rfl

theorem lsfNetwork_cap_to_edge_zero (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ)
    {u : LSFVertex G k} (hu : u ≠ .source) (e : G.edgeSet) :
    (lsfNetwork P Cset Δ).cap u (.edge e) = 0 := by
  cases u with
  | source => exact absurd rfl hu
  | sink => unfold lsfNetwork; rfl
  | edge _ => unfold lsfNetwork; rfl
  | part _ => unfold lsfNetwork; rfl

theorem lsfNetwork_cap_from_edge_zero (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) (e : G.edgeSet)
    {v : LSFVertex G k} (hv : ∀ j : Fin k, v ≠ .part j) :
    (lsfNetwork P Cset Δ).cap (.edge e) v = 0 := by
  cases v with
  | source => unfold lsfNetwork; rfl
  | sink => unfold lsfNetwork; rfl
  | edge _ => unfold lsfNetwork; rfl
  | part j => exact absurd rfl (hv j)

theorem lsfNetwork_cap_to_part_zero (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ)
    {u : LSFVertex G k} (hu : ∀ e : G.edgeSet, u ≠ .edge e) (j : Fin k) :
    (lsfNetwork P Cset Δ).cap u (.part j) = 0 := by
  cases u with
  | source => unfold lsfNetwork; rfl
  | sink => unfold lsfNetwork; rfl
  | edge e => exact absurd rfl (hu e)
  | part _ => unfold lsfNetwork; rfl

theorem lsfNetwork_cap_from_part_zero (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) (j : Fin k)
    {v : LSFVertex G k} (hv : v ≠ .sink) :
    (lsfNetwork P Cset Δ).cap (.part j) v = 0 := by
  cases v with
  | source => unfold lsfNetwork; rfl
  | sink => exact absurd rfl hv
  | edge _ => unfold lsfNetwork; rfl
  | part _ => unfold lsfNetwork; rfl

end MaxFlowNetwork

section MaxFlowFinite

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

instance : Fintype (LSFVertex G k) :=
  Fintype.ofEquiv _ (lsfVertexEquiv G k).symm

/-- Existence of an integral maximum flow and minimum cut in `H` (`main.tex:445`), proved directly
via `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut`. -/
theorem exists_lsf_maxFlow [DecidableEq V] (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) :
    ∃ (f : (lsfNetwork P Cset Δ).Flow) (S : Finset (LSFVertex G k)),
      f.IsMaxFlow ∧ (lsfNetwork P Cset Δ).IsMinCut S ∧
        f.value = ((lsfNetwork P Cset Δ).cutCapacity S : ℤ) :=
  (lsfNetwork P Cset Δ).exists_maxFlow_eq_minCut (lsfNetwork_s_ne_t P Cset Δ)

/-- Integral maximum flow on `lsfNetwork P Cset Δ` computed by the Edmonds–Karp algorithm from
`CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp` (`main.tex:445`). -/
noncomputable def lsfEdmondsKarpFlow (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) :
    (lsfNetwork P Cset Δ).Flow :=
  let eqv := Fintype.equivFin (LSFVertex G k)
  let out := edmondsKarpDense ((lsfNetwork P Cset Δ).reindex eqv)
  out.flow.ofReindex eqv

/-- `lsfEdmondsKarpFlow` is an integral maximum flow on `lsfNetwork P Cset Δ` (`main.tex:445`),
proved directly via `edmondsKarpDense_correct` and `Flow.isMaxFlow_ofReindex`. -/
theorem lsfEdmondsKarpFlow_isMaxFlow (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P)) (Δ : Fin k → ℕ) :
    (lsfEdmondsKarpFlow P Cset Δ).IsMaxFlow := by
  unfold lsfEdmondsKarpFlow
  let eqv := Fintype.equivFin (LSFVertex G k)
  have hst : ((lsfNetwork P Cset Δ).reindex eqv).s ≠ ((lsfNetwork P Cset Δ).reindex eqv).t :=
    fun h ↦ lsfNetwork_s_ne_t P Cset Δ (eqv.injective h)
  exact Network.Flow.isMaxFlow_ofReindex eqv (edmondsKarpDense_correct hst).1

/-- Helper splitting a sum over `LSFVertex G k` into `source`, `sink`, `edge`, and `part`. -/
private theorem sum_lsfVertex {M : Type*} [AddCommMonoid M] (g : LSFVertex G k → M) :
    ∑ u : LSFVertex G k, g u =
      g .source + g .sink + (∑ e : G.edgeSet, g (.edge e)) + ∑ j : Fin k, g (.part j) := by
  rw [← (lsfVertexEquiv G k).symm.sum_comp g]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, lsfVertexEquiv, Equiv.coe_fn_symm_mk]
  abel

/-- Flow conservation at an edge vertex `v_e`: `f(source, v_e) = ∑_j f(v_e, v_{E_j})`. -/
theorem flow_source_edge_eq_sum_parts {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) (e : G.edgeSet) :
    f .source (.edge e) = ∑ j : Fin k, f (.edge e) (.part j) := by
  have hcons := f.conserve (.edge e)
    (by rw [lsfNetwork_s]; rintro ⟨⟩)
    (by rw [lsfNetwork_t]; rintro ⟨⟩)
  rw [sum_lsfVertex, sum_lsfVertex] at hcons
  have hzero_in : ∀ u : LSFVertex G k, u ≠ .source → f u (.edge e) = 0 := fun u hu ↦
    Nat.eq_zero_of_le_zero ((f.le_cap u (.edge e)).trans_eq
      (lsfNetwork_cap_to_edge_zero P Cset Δ hu e))
  have hzero_out : ∀ v : LSFVertex G k, (∀ j : Fin k, v ≠ .part j) → f (.edge e) v = 0 :=
    fun v hv ↦ Nat.eq_zero_of_le_zero ((f.le_cap (.edge e) v).trans_eq
      (lsfNetwork_cap_from_edge_zero P Cset Δ e hv))
  have hs_in : f .sink (.edge e) = 0 := hzero_in .sink (by rintro ⟨⟩)
  have he_in : ∑ e' : G.edgeSet, f (.edge e') (.edge e) = 0 :=
    Finset.sum_eq_zero fun e' _ ↦ hzero_in (.edge e') (by rintro ⟨⟩)
  have hp_in : ∑ j : Fin k, f (.part j) (.edge e) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hzero_in (.part j) (by rintro ⟨⟩)
  have hsrc_out : f (.edge e) .source = 0 := hzero_out .source fun _ ↦ by rintro ⟨⟩
  have hsnk_out : f (.edge e) .sink = 0 := hzero_out .sink fun _ ↦ by rintro ⟨⟩
  have he_out : ∑ e' : G.edgeSet, f (.edge e) (.edge e') = 0 :=
    Finset.sum_eq_zero fun e' _ ↦ hzero_out (.edge e') fun _ ↦ by rintro ⟨⟩
  omega

/-- Flow conservation at a part vertex `v_{E_j}`: `∑_e f(v_e, v_{E_j}) = f(v_{E_j}, sink) ≤ Δ j`. -/
theorem flow_sum_edges_to_part_le {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) (j : Fin k) :
    ∑ e : G.edgeSet, f (.edge e) (.part j) ≤ Δ j := by
  have hcons := f.conserve (.part j)
    (by rw [lsfNetwork_s]; rintro ⟨⟩)
    (by rw [lsfNetwork_t]; rintro ⟨⟩)
  rw [sum_lsfVertex, sum_lsfVertex] at hcons
  have hzero_in : ∀ u : LSFVertex G k, (∀ e : G.edgeSet, u ≠ .edge e) → f u (.part j) = 0 :=
    fun u hu ↦ Nat.eq_zero_of_le_zero ((f.le_cap u (.part j)).trans_eq
      (lsfNetwork_cap_to_part_zero P Cset Δ hu j))
  have hzero_out : ∀ v : LSFVertex G k, v ≠ .sink → f (.part j) v = 0 :=
    fun v hv ↦ Nat.eq_zero_of_le_zero ((f.le_cap (.part j) v).trans_eq
      (lsfNetwork_cap_from_part_zero P Cset Δ j hv))
  have hsrc_in : f .source (.part j) = 0 := hzero_in .source fun _ ↦ by rintro ⟨⟩
  have hsnk_in : f .sink (.part j) = 0 := hzero_in .sink fun _ ↦ by rintro ⟨⟩
  have hp_in : ∑ j' : Fin k, f (.part j') (.part j) = 0 :=
    Finset.sum_eq_zero fun j' _ ↦ hzero_in (.part j') fun _ ↦ by rintro ⟨⟩
  have hsrc_out : f (.part j) .source = 0 := hzero_out .source (by rintro ⟨⟩)
  have he_out : ∑ e : G.edgeSet, f (.part j) (.edge e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ hzero_out (.edge e) (by rintro ⟨⟩)
  have hp_out : ∑ j' : Fin k, f (.part j) (.part j') = 0 :=
    Finset.sum_eq_zero fun j' _ ↦ hzero_out (.part j') (by rintro ⟨⟩)
  have hcap : f (.part j) .sink ≤ Δ j := by
    simpa [lsfNetwork_cap_part_sink] using f.le_cap (.part j) .sink
  omega

/-- Unique target-part routing (`main.tex:451-452`): if an integral flow saturates arc
`(v_source, v_e)` (`f(source, v_e) = 1`), then there exists a unique part `j : Fin k` with
`f(v_e, v_{E_j}) = 1`, and necessarily `j ≠ P.assign e` and `P.Reachable j e`. -/
theorem existsUnique_flow_target {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) {e : G.edgeSet} (hsat : f .source (.edge e) = 1) :
    ∃! j : Fin k, f (.edge e) (.part j) = 1 ∧ j ≠ P.assign e ∧ P.Reachable j e := by
  classical
  have hsum : ∑ j : Fin k, f (.edge e) (.part j) = 1 := by
    rw [← flow_source_edge_eq_sum_parts f e, hsat]
  have hex : ∃ j : Fin k, f (.edge e) (.part j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ j : Fin k, f (.edge e) (.part j) = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
    omega
  obtain ⟨j₀, hj₀_ne⟩ := hex
  have hle1 : f (.edge e) (.part j₀) ≤ 1 := by
    have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := fun j ↦ f (.edge e) (.part j))
      (Finset.mem_univ j₀)
    omega
  have hj₀_eq : f (.edge e) (.part j₀) = 1 := by omega
  have hj₀_cap : 1 ≤ (lsfNetwork P Cset Δ).cap (.edge e) (.part j₀) := by
    have := f.le_cap (.edge e) (.part j₀)
    omega
  have hj₀_cond : (e : Sym2 V) ∈ unionAdjEdges P Cset ∧ j₀ ≠ P.assign e ∧ P.Reachable j₀ e := by
    by_contra hnot
    rw [lsfNetwork_cap_edge_part_of_notMem P Cset Δ hnot] at hj₀_cap
    omega
  refine ⟨j₀, ⟨hj₀_eq, hj₀_cond.2.1, hj₀_cond.2.2⟩, ?_⟩
  rintro j ⟨hj_eq, _, _⟩
  by_contra hne
  have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun l ↦ f (.edge e) (.part l))
    (Finset.mem_univ j₀)
  have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
  have h2 := Finset.add_sum_erase (s := Finset.univ.erase j₀) (f := fun l ↦ f (.edge e) (.part l))
    hj_mem
  omega

/-- Indicator predicate `I(C) = 1` (`main.tex:446-448`): every adjustable edge `e ∈ A_inc(C)`
receives unit flow `f(v_source, v_e) = 1`. -/
def blockFlowIndicator {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) (B : EdgePartition.LocatedBlock P) : Prop :=
  ∀ e : G.edgeSet, (e : Sym2 V) ∈ P.adjEdgesIncident B.partIdx B.subgraph →
    f .source (.edge e) = 1

theorem blockFlowIndicator_iff {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) (B : EdgePartition.LocatedBlock P) :
    blockFlowIndicator f B ↔
      ∀ e : G.edgeSet, (e : Sym2 V) ∈ P.adjEdgesIncident B.partIdx B.subgraph →
        f .source (.edge e) = 1 := by
  unfold blockFlowIndicator
  rfl

/-- The set `C' = {C ∈ Cset | I(C) = 1}` of blocks accepted by the flow `f` (`main.tex:448`). -/
noncomputable def acceptedBlocks {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) : Finset (EdgePartition.LocatedBlock P) := by
  classical
  exact Cset.filter fun B ↦ blockFlowIndicator f B

@[simp]
theorem mem_acceptedBlocks_iff {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) {B : EdgePartition.LocatedBlock P} :
    B ∈ acceptedBlocks f ↔ B ∈ Cset ∧ blockFlowIndicator f B := by
  classical
  simp [acceptedBlocks]

/-- Edge reassignment map for adjustable edges of accepted blocks `C'`, sending each
`e ∈ ⋃_{B ∈ C'} A_inc(B)` to the unique part `j` with `f(v_e, v_{E_j}) = 1` (`main.tex:451-452`).
-/
noncomputable def flowAdjTarget {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) : G.edgeSet → Option (Fin k) := by
  classical
  exact fun e ↦
    if h : (e : Sym2 V) ∈ unionAdjEdges P (acceptedBlocks f) then
      some (Classical.choose (existsUnique_flow_target f (by
        obtain ⟨B, hB, heB⟩ := (mem_unionAdjEdges_iff P (acceptedBlocks f)).mp h
        exact ((mem_acceptedBlocks_iff f).mp hB).2 e heB)).exists)
    else
      none

theorem flowAdjTarget_spec {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) {e : G.edgeSet} {j : Fin k}
    (h : flowAdjTarget f e = some j) :
    (e : Sym2 V) ∈ unionAdjEdges P (acceptedBlocks f) ∧
      f (.edge e) (.part j) = 1 ∧ j ≠ P.assign e ∧ P.Reachable j e := by
  classical
  unfold flowAdjTarget at h
  by_cases hmem : (e : Sym2 V) ∈ unionAdjEdges P (acceptedBlocks f)
  · simp only [hmem, ↓reduceDIte, Option.some.injEq] at h
    subst h
    have hsat : f .source (.edge e) = 1 := by
      obtain ⟨B, hB, heB⟩ := (mem_unionAdjEdges_iff P (acceptedBlocks f)).mp hmem
      exact ((mem_acceptedBlocks_iff f).mp hB).2 e heB
    have hspec := Classical.choose_spec (existsUnique_flow_target f hsat).exists
    exact ⟨hmem, hspec⟩
  · simp only [hmem, ↓reduceDIte, reduceCtorEq] at h

theorem flowAdjTarget_isSome_iff {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) (e : G.edgeSet) :
    (flowAdjTarget f e).isSome ↔ (e : Sym2 V) ∈ unionAdjEdges P (acceptedBlocks f) := by
  classical
  unfold flowAdjTarget
  split_ifs with h <;> simp [h]

/-- The simultaneous `MF(C)` partition update (`main.tex:450-458`): for every accepted block
`B ∈ C'`, moves all adjustable edges in `A_inc(B)` according to `flowAdjTarget f` and moves all
edges in `E(B)` to the pre-selected destination part `dest B`. -/
noncomputable def mfAdjust {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) (dest : EdgePartition.LocatedBlock P → Fin k) :
    EdgePartition G k := by
  classical
  let P₁ := P.moveEdges (flowAdjTarget f)
  exact P₁.moveEdges fun e ↦
    if h : ∃ B ∈ acceptedBlocks f, (e : Sym2 V) ∈ B.subgraph.edgeSet then
      some (dest (Classical.choose h))
    else
      none

/-- Edge count of `E^*_i` after reserving space for all blocks `B ∈ Cset` whose destination is
part `i` (`main.tex:436-439`). -/
noncomputable def reservedEdgeCount (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P))
    (dest : EdgePartition.LocatedBlock P → Fin k) (i : Fin k) : ℕ :=
  (P.partFinset i).card +
    ∑ B ∈ Cset.filter fun B ↦ dest B = i, (EdgePartition.subgraphEdgesFinset B.subgraph).card

theorem reservedEdgeCount_eq (P : EdgePartition G k)
    (Cset : Finset (EdgePartition.LocatedBlock P))
    (dest : EdgePartition.LocatedBlock P → Fin k) (i : Fin k) :
    reservedEdgeCount P Cset dest i =
      (P.partFinset i).card +
        ∑ B ∈ Cset.filter fun B ↦ dest B = i,
          (EdgePartition.subgraphEdgesFinset B.subgraph).card := by
  unfold reservedEdgeCount
  rfl

/-- Balance-preservation theorem for `MF(C)` (`main.tex:450-453`): if every part `i` has reserved
edge count `|E^*_i| ≤ ⌈α |E| / k⌉` and slack `Δ i ≤ ⌈α |E| / k⌉ - |E^*_i|`, then for every
feasible integral flow `f` on `H`, `mfAdjust f dest` is `α`-balanced. -/
theorem mfAdjust_isAlphaBalanced {P : EdgePartition G k} {α : ℝ}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (f : (lsfNetwork P Cset Δ).Flow) (dest : EdgePartition.LocatedBlock P → Fin k)
    (hslack : ∀ i : Fin k,
      reservedEdgeCount P Cset dest i + Δ i ≤ EdgePartition.balanceThreshold G k α) :
    (mfAdjust f dest).IsAlphaBalanced α := by
  classical
  rw [EdgePartition.isAlphaBalanced_iff]
  intro i
  let P₂ := mfAdjust f dest
  let incomingAdj : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ flowAdjTarget f e = some i
  let incomingBlocks : Finset (EdgePartition.LocatedBlock P) :=
    Cset.filter fun B ↦ dest B = i
  let blockEdges (B : EdgePartition.LocatedBlock P) : Finset (Sym2 V) :=
    (EdgePartition.subgraphEdgesFinset B.subgraph).image Subtype.val
  have hsub : P₂.partFinset i ⊆
      P.partFinset i ∪ (incomingAdj.image Subtype.val ∪ incomingBlocks.biUnion blockEdges) := by
    intro e he
    obtain ⟨heG, heP₂⟩ := (P₂.mem_part_iff).mp ((P₂.mem_partFinset).mp he)
    simp only [P₂, mfAdjust, EdgePartition.moveEdges_assign] at heP₂
    rw [Finset.mem_union, Finset.mem_union, EdgePartition.mem_partFinset, Finset.mem_image,
      Finset.mem_biUnion]
    split_ifs at heP₂ with hex
    · simp only [Option.getD_some] at heP₂
      right; right
      let B := Classical.choose hex
      have hB_spec := Classical.choose_spec hex
      have hB_in : B ∈ Cset := ((mem_acceptedBlocks_iff f).mp hB_spec.1).1
      refine ⟨B, Finset.mem_filter.mpr ⟨hB_in, heP₂⟩, ?_⟩
      exact Finset.mem_image.mpr
        ⟨⟨e, heG⟩, (EdgePartition.mem_subgraphEdgesFinset).mpr hB_spec.2, rfl⟩
    · simp only [Option.getD_none] at heP₂
      cases htar : flowAdjTarget f ⟨e, heG⟩ with
      | none =>
        rw [htar, Option.getD_none] at heP₂
        left
        exact (P.mem_part_iff).mpr ⟨heG, heP₂⟩
      | some j =>
        rw [htar, Option.getD_some] at heP₂
        subst heP₂
        right; left
        exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htar⟩, rfl⟩
  have hadj_le_Δ : incomingAdj.card ≤ Δ i := by
    calc
      incomingAdj.card = ∑ _e ∈ incomingAdj, 1 := by simp
      _ = ∑ e ∈ incomingAdj, f (.edge e) (.part i) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        exact ((flowAdjTarget_spec f (Finset.mem_filter.mp he).2).2.1).symm
      _ ≤ ∑ e : G.edgeSet, f (.edge e) (.part i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      _ ≤ Δ i := flow_sum_edges_to_part_le f i
  have hblocks_le : (incomingBlocks.biUnion blockEdges).card ≤
      ∑ B ∈ incomingBlocks, (EdgePartition.subgraphEdgesFinset B.subgraph).card := by
    calc
      (incomingBlocks.biUnion blockEdges).card ≤ ∑ B ∈ incomingBlocks, (blockEdges B).card :=
        Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun B _ ↦ Finset.card_image_le
  have hres_def : reservedEdgeCount P Cset dest i =
      (P.partFinset i).card +
        ∑ B ∈ incomingBlocks, (EdgePartition.subgraphEdgesFinset B.subgraph).card := by
    unfold reservedEdgeCount
    rfl
  calc
    (P₂.partFinset i).card
        ≤ (P.partFinset i ∪ (incomingAdj.image Subtype.val ∪
            incomingBlocks.biUnion blockEdges)).card := Finset.card_le_card hsub
    _ ≤ (P.partFinset i).card +
          (incomingAdj.image Subtype.val ∪ incomingBlocks.biUnion blockEdges).card :=
      Finset.card_union_le _ _
    _ ≤ (P.partFinset i).card +
          ((incomingAdj.image Subtype.val).card + (incomingBlocks.biUnion blockEdges).card) := by
      have := Finset.card_union_le (incomingAdj.image Subtype.val)
        (incomingBlocks.biUnion blockEdges)
      omega
    _ ≤ (P.partFinset i).card + (incomingAdj.card +
          ∑ B ∈ incomingBlocks, (EdgePartition.subgraphEdgesFinset B.subgraph).card) := by
      have h1 : (incomingAdj.image Subtype.val).card ≤ incomingAdj.card := Finset.card_image_le
      omega
    _ = reservedEdgeCount P Cset dest i + incomingAdj.card := by omega
    _ ≤ reservedEdgeCount P Cset dest i + Δ i := by omega
    _ ≤ EdgePartition.balanceThreshold G k α := hslack i

end MaxFlowFinite

section MaxFlowCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- Simultaneous vertex-copy reduction for `MF(C)` on an independent block set
(`main.tex:409-410,450-458`): moving all accepted blocks `B ∈ C'` and their flow-routed incident
adjustable edges reduces `totalVertexCopies` by at least
`∑_{B ∈ C'} |V(B) ∩ V(E_{dest(B)})|`. -/
theorem mfAdjust_totalVertexCopies_le {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (hind : P.IsIndepBlockSet (Cset : Set (EdgePartition.LocatedBlock P)))
    (f : (lsfNetwork P Cset Δ).Flow) (dest : EdgePartition.LocatedBlock P → Fin k)
    (hdest_ne : ∀ B ∈ Cset, dest B ≠ B.partIdx) :
    (mfAdjust f dest).totalVertexCopies +
      ∑ B ∈ acceptedBlocks f,
        (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset (dest B)).card ≤
      P.totalVertexCopies := by
  classical
  let C' := acceptedBlocks f
  let P₂ := mfAdjust f dest
  have hC'_sub : C' ⊆ Cset := fun B hB ↦ ((mem_acceptedBlocks_iff f).mp hB).1
  have hdisj_V : ∀ B₁ ∈ C', ∀ B₂ ∈ C', B₁ ≠ B₂ →
      Disjoint (EdgePartition.subgraphVertsFinset B₁.subgraph)
        (EdgePartition.subgraphVertsFinset B₂.subgraph) := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [EdgePartition.mem_subgraphVertsFinset] at hv₁ hv₂
    have ha := ((P.isIndepBlockSet_iff _).mp hind) (hC'_sub hB₁) (hC'_sub hB₂) hne
    exact Set.disjoint_left.mp (ha.disjoint_verts_of_ne hne) hv₁ hv₂
  let depart (l : Fin k) : Finset V :=
    (C'.filter fun B ↦ B.partIdx = l).biUnion fun B ↦ EdgePartition.subgraphVertsFinset B.subgraph
  let arrive (l : Fin k) : Finset V :=
    (C'.filter fun B ↦ dest B = l).biUnion fun B ↦ EdgePartition.subgraphVertsFinset B.subgraph
  have hdepart_sub : ∀ l : Fin k, depart l ⊆ P.partVertsFinset l := by
    intro l v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨B, hB, hvB⟩ := hv
    rw [Finset.mem_filter] at hB
    rw [EdgePartition.mem_subgraphVertsFinset] at hvB
    rw [← hB.2]
    exact (P.mem_partVertsFinset).mpr (B.isBlock.verts_subset hvB)
  have hdepart_disj_arrive : ∀ l : Fin k, Disjoint (depart l) (arrive l) := by
    intro l
    rw [Finset.disjoint_left]
    intro v hvD hvA
    rw [Finset.mem_biUnion] at hvD hvA
    obtain ⟨B₁, hB₁, hv₁⟩ := hvD
    obtain ⟨B₂, hB₂, hv₂⟩ := hvA
    rw [Finset.mem_filter] at hB₁ hB₂
    have hne : B₁ ≠ B₂ := fun h ↦
      hdest_ne B₁ (hC'_sub hB₁.1) (by subst h; exact hB₂.2.trans hB₁.2.symm)
    exact Finset.disjoint_left.mp (hdisj_V B₁ hB₁.1 B₂ hB₂.1 hne) hv₁ hv₂
  have hP₂_sub : ∀ l : Fin k,
      P₂.partVertsFinset l ⊆ (P.partVertsFinset l \ depart l) ∪ arrive l := by
    intro l v hv
    obtain ⟨e, he, hve⟩ := (P₂.mem_partVerts_iff).mp ((P₂.mem_partVertsFinset).mp hv)
    obtain ⟨heG, heP₂⟩ := (P₂.mem_part_iff).mp he
    simp only [P₂, mfAdjust, EdgePartition.moveEdges_assign] at heP₂
    rw [Finset.mem_union, Finset.mem_sdiff, EdgePartition.mem_partVertsFinset]
    split_ifs at heP₂ with hex
    · simp only [Option.getD_some] at heP₂
      right
      let B := Classical.choose hex
      have hB_spec := Classical.choose_spec hex
      refine Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_spec.1, heP₂⟩, ?_⟩
      rw [EdgePartition.mem_subgraphVertsFinset]
      rcases e with ⟨a, b⟩
      rw [Subgraph.mem_edgeSet] at hB_spec
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact B.subgraph.edge_vert hB_spec.2
      · exact B.subgraph.edge_vert hB_spec.2.symm
    · simp only [Option.getD_none] at heP₂
      left
      cases htar : flowAdjTarget f ⟨e, heG⟩ with
      | some j =>
        rw [htar, Option.getD_some] at heP₂
        subst heP₂
        obtain ⟨hmem_u, _, hjne, hreach⟩ := flowAdjTarget_spec f htar
        refine ⟨(P.reachable_mem_iff).mp hreach v hve, fun hvD ↦ ?_⟩
        rw [Finset.mem_biUnion] at hvD
        obtain ⟨B₀, hB₀, hvB₀⟩ := hvD
        rw [Finset.mem_filter] at hB₀
        rw [EdgePartition.mem_subgraphVertsFinset] at hvB₀
        obtain ⟨B₁, hB₁, heB₁⟩ := (mem_unionAdjEdges_iff P C').mp hmem_u
        have hB₁_src : P.assign ⟨e, heG⟩ = B₁.partIdx :=
          P.assign_eq_of_mem_part ((P.mem_adjEdgesIncident_iff).mp heB₁).1
        have hpart_ne : B₀.partIdx ≠ B₁.partIdx := by
          rw [hB₀.2, ← hB₁_src]
          exact hjne
        have hne : B₀ ≠ B₁ := fun h ↦ hpart_ne (congrArg EdgePartition.LocatedBlock.partIdx h)
        have ha := ((P.isIndepBlockSet_iff _).mp hind) (hC'_sub hB₀.1) (hC'_sub hB₁) hne
        obtain ⟨w, hwB₁, hwe⟩ := ((P.mem_adjEdgesIncident_iff).mp heB₁).2.2
        exact ha.not_incident_of_ne_part hpart_ne heG hvB₀ hwB₁ hve hwe
      | none =>
        rw [htar, Option.getD_none] at heP₂
        have heP : e ∈ P.part l := (P.mem_part_iff).mpr ⟨heG, heP₂⟩
        refine ⟨(P.mem_partVerts_iff).mpr ⟨e, heP, hve⟩, fun hvD ↦ ?_⟩
        rw [Finset.mem_biUnion] at hvD
        obtain ⟨B₀, hB₀, hvB₀⟩ := hvD
        rw [Finset.mem_filter] at hB₀
        rw [EdgePartition.mem_subgraphVertsFinset] at hvB₀
        have heP₀ : e ∈ P.part B₀.partIdx := hB₀.2.symm ▸ heP
        have hor := (P.mem_part_incident_block_iff B₀.isBlock).mp ⟨heP₀, v, hvB₀, hve⟩
        rcases hor with heC₀ | heAdj₀
        · exact hex ⟨B₀, hB₀.1, heC₀⟩
        · have hmem_u : e ∈ unionAdjEdges P C' :=
            (mem_unionAdjEdges_iff P C').mpr ⟨B₀, hB₀.1, heAdj₀⟩
          have hsome := (flowAdjTarget_isSome_iff f ⟨e, heG⟩).mpr hmem_u
          rw [htar] at hsome
          simp at hsome
  -- Bound each part's cardinality.
  have hcard_l : ∀ l : Fin k,
      (P₂.partVertsFinset l).card + (depart l).card +
        ∑ B ∈ C'.filter fun B ↦ dest B = l,
          (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset l).card ≤
      (P.partVertsFinset l).card +
        ∑ B ∈ C'.filter fun B ↦ dest B = l,
          (EdgePartition.subgraphVertsFinset B.subgraph).card := by
    intro l
    let S_arr : Finset (EdgePartition.LocatedBlock P) := C'.filter fun B ↦ dest B = l
    have hdisj_arr : (S_arr : Set (EdgePartition.LocatedBlock P)).PairwiseDisjoint
        (fun B ↦ EdgePartition.subgraphVertsFinset B.subgraph) := by
      intro B₁ hB₁ B₂ hB₂ hne
      exact hdisj_V B₁ (Finset.mem_filter.mp hB₁).1 B₂ (Finset.mem_filter.mp hB₂).1 hne
    have hcard_arr : (arrive l).card =
        ∑ B ∈ S_arr, (EdgePartition.subgraphVertsFinset B.subgraph).card :=
      Finset.card_biUnion hdisj_arr
    have hinter_eq : (arrive l ∩ (P.partVertsFinset l \ depart l)) =
        S_arr.biUnion
          (fun B ↦ EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset l) := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, arrive, S_arr]
      constructor
      · rintro ⟨⟨B, hB, hvB⟩, hvP, _⟩
        exact ⟨B, hB, hvB, hvP⟩
      · rintro ⟨B, hB, hvB, hvP⟩
        have hnotD : v ∉ depart l := fun hvD ↦
          Finset.disjoint_left.mp (hdepart_disj_arrive l) hvD
            (Finset.mem_biUnion.mpr ⟨B, hB, hvB⟩)
        exact ⟨⟨B, hB, hvB⟩, hvP, hnotD⟩
    have hdisj_inter : (S_arr : Set (EdgePartition.LocatedBlock P)).PairwiseDisjoint
        (fun B ↦ EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset l) := by
      intro B₁ hB₁ B₂ hB₂ hne
      exact (hdisj_V B₁ (Finset.mem_filter.mp hB₁).1 B₂ (Finset.mem_filter.mp hB₂).1 hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hcard_inter : (arrive l ∩ (P.partVertsFinset l \ depart l)).card =
        ∑ B ∈ S_arr,
          (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset l).card := by
      rw [hinter_eq]
      exact Finset.card_biUnion hdisj_inter
    have hle1 := Finset.card_le_card (hP₂_sub l)
    have hunion := Finset.card_union_add_card_inter (P.partVertsFinset l \ depart l) (arrive l)
    rw [Finset.inter_comm, hcard_inter, hcard_arr] at hunion
    dsimp only [S_arr] at hunion
    have hsdiff := Finset.card_sdiff_of_subset (hdepart_sub l)
    have hsub_le := Finset.card_le_card (hdepart_sub l)
    omega
  -- Sum over all parts `l : Fin k`; `∑ depart` and `∑ arrive` both equal `∑_{B ∈ C'} |V(B)|`.
  have hsum_depart : ∑ l : Fin k, (depart l).card =
      ∑ B ∈ C', (EdgePartition.subgraphVertsFinset B.subgraph).card := by
    have hpart_disj : ∀ l : Fin k,
        ((C'.filter fun B ↦ B.partIdx = l : Finset (EdgePartition.LocatedBlock P)) :
          Set (EdgePartition.LocatedBlock P)).PairwiseDisjoint
        (fun B ↦ EdgePartition.subgraphVertsFinset B.subgraph) := by
      intro l B₁ hB₁ B₂ hB₂ hne
      exact hdisj_V B₁ (Finset.mem_filter.mp hB₁).1 B₂ (Finset.mem_filter.mp hB₂).1 hne
    have h1 : ∀ l : Fin k, (depart l).card =
        ∑ B ∈ C'.filter fun B ↦ B.partIdx = l,
          (EdgePartition.subgraphVertsFinset B.subgraph).card :=
      fun l ↦ Finset.card_biUnion (hpart_disj l)
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hsum_arrive :
      ∑ l : Fin k, ∑ B ∈ C'.filter fun B ↦ dest B = l,
        (EdgePartition.subgraphVertsFinset B.subgraph).card =
      ∑ B ∈ C', (EdgePartition.subgraphVertsFinset B.subgraph).card :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hsum_gain :
      ∑ l : Fin k, ∑ B ∈ C'.filter fun B ↦ dest B = l,
        (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset l).card =
      ∑ B ∈ C',
        (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset (dest B)).card := by
    have hcongr : ∀ l : Fin k,
        ∑ B ∈ C'.filter fun B ↦ dest B = l,
          (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset l).card =
        ∑ B ∈ C'.filter fun B ↦ dest B = l,
          (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset (dest B)).card := by
      intro l
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [(Finset.mem_filter.mp hB).2]
    simp_rw [hcongr]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hsum_all := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hcard_l l
  simp only [Finset.sum_add_distrib] at hsum_all
  rw [← EdgePartition.totalVertexCopies_eq_sum P₂, ← EdgePartition.totalVertexCopies_eq_sum P,
    hsum_depart, hsum_arrive, hsum_gain] at hsum_all
  change P₂.totalVertexCopies +
    ∑ B ∈ C', (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset (dest B)).card ≤
    P.totalVertexCopies
  omega

/-- Replication-factor reduction for `MF(C)` (`main.tex:409-410,450-458`):
`RF(MF(C)(P)) ≤ RF(P) - (1 / |V|) ∑_{B ∈ C'} |V(B) ∩ V(E_{dest(B)})|`. -/
theorem mfAdjust_rf_decrease [Nonempty V] {P : EdgePartition G k}
    {Cset : Finset (EdgePartition.LocatedBlock P)} {Δ : Fin k → ℕ}
    (hind : P.IsIndepBlockSet (Cset : Set (EdgePartition.LocatedBlock P)))
    (f : (lsfNetwork P Cset Δ).Flow) (dest : EdgePartition.LocatedBlock P → Fin k)
    (hdest_ne : ∀ B ∈ Cset, dest B ≠ B.partIdx) :
    (mfAdjust f dest).replicationFactor +
      ((∑ B ∈ acceptedBlocks f,
        (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset (dest B)).card : ℕ) : ℝ) /
        (Fintype.card V : ℝ) ≤
      P.replicationFactor := by
  have hnat := mfAdjust_totalVertexCopies_le hind f dest hdest_ne
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [EdgePartition.replicationFactor_eq_div, EdgePartition.replicationFactor_eq_div, ← add_div,
    div_le_div_iff_of_pos_right hpos]
  exact_mod_cast hnat

end MaxFlowCorrectness

section AlgorithmLSF

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- Greedy construction of an independent block set containing at most one block from each part
(`main.tex:466-468`), scanning part indices in `ls` and adding a block from part `i` that is
independent of all previously selected blocks (and has a feasible destination part). -/
noncomputable def greedyIndepBlockList (P : EdgePartition G k) :
    List (Fin k) → Finset (EdgePartition.LocatedBlock P) → Finset (EdgePartition.LocatedBlock P)
  | [], acc => acc
  | i :: rest, acc => by
    classical
    let blocks_i : Finset (EdgePartition.LocatedBlock P) :=
      (P.partVertsFinset i).attach.image fun v ↦
        ⟨i, P.blockOfComponent i ((P.blockSubgraph i).coe.connectedComponentMk
          ⟨v.1, (P.blockSubgraph_verts i).symm ▸ (P.mem_partVertsFinset).mp v.2⟩),
          (P.isBlock_iff_exists_connectedComponent i _).mpr ⟨_, rfl⟩⟩
    let cands := blocks_i.filter fun B ↦ ∀ B' ∈ acc, P.AreIndepBlocks B B'
    exact match cands.toList with
      | [] => greedyIndepBlockList P rest acc
      | B :: _ => greedyIndepBlockList P rest (insert B acc)

private theorem greedyIndepBlockList_spec (P : EdgePartition G k) (ls : List (Fin k))
    (acc : Finset (EdgePartition.LocatedBlock P))
    (hnodup : ls.Nodup)
    (hdisj : ∀ B ∈ acc, B.partIdx ∉ ls)
    (hind : P.IsIndepBlockSet (acc : Set (EdgePartition.LocatedBlock P)))
    (hone : ∀ B₁ ∈ acc, ∀ B₂ ∈ acc, B₁.partIdx = B₂.partIdx → B₁ = B₂) :
    let res := greedyIndepBlockList P ls acc
    P.IsIndepBlockSet (res : Set (EdgePartition.LocatedBlock P)) ∧
    (∀ B₁ ∈ res, ∀ B₂ ∈ res, B₁.partIdx = B₂.partIdx → B₁ = B₂) := by
  classical
  induction ls generalizing acc with
  | nil => exact ⟨hind, hone⟩
  | cons i rest ih =>
    simp only [greedyIndepBlockList]
    obtain ⟨hi_not_rest, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    generalize hlist : ((Finset.filter (fun B ↦ ∀ B' ∈ acc, P.AreIndepBlocks B B')
      ((P.partVertsFinset i).attach.image fun v ↦
        ⟨i, P.blockOfComponent i ((P.blockSubgraph i).coe.connectedComponentMk
          ⟨v.1, (P.blockSubgraph_verts i).symm ▸ (P.mem_partVertsFinset).mp v.2⟩),
          (P.isBlock_iff_exists_connectedComponent i _).mpr ⟨_, rfl⟩⟩)).toList) = bs
    cases bs with
    | nil =>
      exact ih acc hnodup_rest
        (fun B hB hmem ↦ hdisj B hB (List.mem_cons_of_mem i hmem)) hind hone
    | cons B bs' =>
      have hB_mem : B ∈ Finset.filter (fun B ↦ ∀ B' ∈ acc, P.AreIndepBlocks B B')
          ((P.partVertsFinset i).attach.image fun v ↦
            ⟨i, P.blockOfComponent i ((P.blockSubgraph i).coe.connectedComponentMk
              ⟨v.1, (P.blockSubgraph_verts i).symm ▸ (P.mem_partVertsFinset).mp v.2⟩),
              (P.isBlock_iff_exists_connectedComponent i _).mpr ⟨_, rfl⟩⟩) := by
        rw [← Finset.mem_toList, hlist]
        exact List.mem_cons_self
      rw [Finset.mem_filter, Finset.mem_image] at hB_mem
      obtain ⟨⟨v, _, hvB⟩, hB_ind⟩ := hB_mem
      have hB_part : B.partIdx = i := by rw [← hvB]
      have hdisj' : ∀ B' ∈ insert B acc, B'.partIdx ∉ rest := by
        intro B' hB'
        rcases Finset.mem_insert.mp hB' with rfl | hB'_acc
        · rw [hB_part]
          exact hi_not_rest
        · exact fun hmem ↦ hdisj B' hB'_acc (List.mem_cons_of_mem i hmem)
      have hind' : P.IsIndepBlockSet ((insert B acc : Finset _) : Set _) := by
        rw [EdgePartition.isIndepBlockSet_iff]
        intro B₁ hB₁ B₂ hB₂ hne
        rw [Finset.mem_coe, Finset.mem_insert] at hB₁ hB₂
        rcases hB₁ with rfl | hB₁ <;> rcases hB₂ with rfl | hB₂
        · exact absurd rfl hne
        · exact hB_ind B₂ hB₂
        · exact EdgePartition.areIndepBlocks_symm (hB_ind B₁ hB₁)
        · exact ((P.isIndepBlockSet_iff _).mp hind) hB₁ hB₂ hne
      have hone' : ∀ B₁ ∈ insert B acc, ∀ B₂ ∈ insert B acc,
          B₁.partIdx = B₂.partIdx → B₁ = B₂ := by
        intro B₁ hB₁ B₂ hB₂ hp
        rcases Finset.mem_insert.mp hB₁ with rfl | hB₁' <;>
          rcases Finset.mem_insert.mp hB₂ with rfl | hB₂'
        · rfl
        · exact absurd (by rw [← hp, hB_part]; exact List.mem_cons_self) (hdisj B₂ hB₂')
        · exact absurd (by rw [hp, hB_part]; exact List.mem_cons_self) (hdisj B₁ hB₁')
        · exact hone B₁ hB₁' B₂ hB₂' hp
      exact ih (insert B acc) hnodup_rest hdisj' hind' hone'

/-- Greedy independent block set with at most one block per part (`main.tex:466-468`). -/
noncomputable def greedyIndepBlockSet (P : EdgePartition G k) :
    Finset (EdgePartition.LocatedBlock P) :=
  greedyIndepBlockList P (List.finRange k) ∅

theorem greedyIndepBlockSet_isIndep (P : EdgePartition G k) :
    P.IsIndepBlockSet (greedyIndepBlockSet P : Set (EdgePartition.LocatedBlock P)) :=
  (greedyIndepBlockList_spec P (List.finRange k) ∅ (List.nodup_finRange k)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    ((P.isIndepBlockSet_iff _).mpr (by simp))
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)).1

theorem greedyIndepBlockSet_atMostOnePerPart (P : EdgePartition G k) :
    ∀ B₁ ∈ greedyIndepBlockSet P, ∀ B₂ ∈ greedyIndepBlockSet P,
      B₁.partIdx = B₂.partIdx → B₁ = B₂ :=
  (greedyIndepBlockList_spec P (List.finRange k) ∅ (List.nodup_finRange k)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    ((P.isIndepBlockSet_iff _).mpr (by simp))
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)).2

/-- Filter an independent block set to a feasible subset with valid destinations
`dest B ≠ B.partIdx` whose reserved edge counts fit under `⌈α |E| / k⌉` (`main.tex:436-443`). -/
noncomputable def filterFeasibleDest (P : EdgePartition G k) (α : ℝ)
    (dest : EdgePartition.LocatedBlock P → Fin k) :
    List (EdgePartition.LocatedBlock P) → Finset (EdgePartition.LocatedBlock P) →
      Finset (EdgePartition.LocatedBlock P)
  | [], acc => acc
  | B :: rest, acc => by
    classical
    let acc' := insert B acc
    exact if dest B ≠ B.partIdx ∧
        ∀ i : Fin k, reservedEdgeCount P acc' dest i ≤ EdgePartition.balanceThreshold G k α then
      filterFeasibleDest P α dest rest acc'
    else
      filterFeasibleDest P α dest rest acc

private theorem filterFeasibleDest_spec (P : EdgePartition G k) (α : ℝ)
    (dest : EdgePartition.LocatedBlock P → Fin k)
    (ls : List (EdgePartition.LocatedBlock P))
    (acc : Finset (EdgePartition.LocatedBlock P))
    (hsub : ∀ B ∈ ls, B ∈ greedyIndepBlockSet P)
    (hacc_sub : acc ⊆ greedyIndepBlockSet P)
    (hdest : ∀ B ∈ acc, dest B ≠ B.partIdx)
    (hres : ∀ i : Fin k, reservedEdgeCount P acc dest i ≤ EdgePartition.balanceThreshold G k α) :
    let res := filterFeasibleDest P α dest ls acc
    res ⊆ greedyIndepBlockSet P ∧
    (∀ B ∈ res, dest B ≠ B.partIdx) ∧
    (∀ i : Fin k, reservedEdgeCount P res dest i ≤ EdgePartition.balanceThreshold G k α) := by
  classical
  induction ls generalizing acc with
  | nil => exact ⟨hacc_sub, hdest, hres⟩
  | cons B rest ih =>
    simp only [filterFeasibleDest]
    split_ifs with hcond
    · refine ih (insert B acc)
        (fun B' hB' ↦ hsub B' (List.mem_cons_of_mem B hB'))
        (Finset.insert_subset (hsub B List.mem_cons_self) hacc_sub)
        (fun B' hB' ↦ ?_) hcond.2
      rcases Finset.mem_insert.mp hB' with rfl | hB'_acc
      · exact hcond.1
      · exact hdest B' hB'_acc
    · exact ih acc (fun B' hB' ↦ hsub B' (List.mem_cons_of_mem B hB')) hacc_sub hdest hres

/-- Best-overlap destination part `dest B ≠ B.partIdx` for a block `B` (`main.tex:441-442`). -/
noncomputable def bestDestPart (P : EdgePartition G k)
    (B : EdgePartition.LocatedBlock P) : Fin k := by
  classical
  let others : Finset (Fin k) := Finset.univ.erase B.partIdx
  exact if h : others.Nonempty then
    Classical.choose (Finset.exists_max_image others
      (fun j ↦ (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset j).card) h)
  else
    B.partIdx

/-- One round of `LS-F` (`main.tex:460-472`): selects an independent block set greedily, filters to
feasible destinations, solves the max-flow network via Edmonds–Karp (`lsfEdmondsKarpFlow`), and
applies `mfAdjust`. -/
noncomputable def lsFStep (P : EdgePartition G k) (α : ℝ) : EdgePartition G k := by
  classical
  let dest := bestDestPart P
  let C_raw := greedyIndepBlockSet P
  let Cset := filterFeasibleDest P α dest C_raw.toList ∅
  let Δ : Fin k → ℕ := fun i ↦
    EdgePartition.balanceThreshold G k α - reservedEdgeCount P Cset dest i
  let f := lsfEdmondsKarpFlow P Cset Δ
  exact mfAdjust f dest

/-- Algorithm `LS-F` (`main.tex:460-472`) executed for a given maximum number of `rounds`
(`main.tex:471`). -/
noncomputable def lsF (rounds : ℕ) (P : EdgePartition G k) (α : ℝ) : EdgePartition G k :=
  match rounds with
  | 0 => P
  | r + 1 => lsF r (lsFStep P α) α

private theorem lsFStep_spec {P : EdgePartition G k} {α : ℝ} (hbal : P.IsAlphaBalanced α) :
    (lsFStep P α).IsAlphaBalanced α ∧ (lsFStep P α).totalVertexCopies ≤ P.totalVertexCopies := by
  classical
  unfold lsFStep
  set dest := bestDestPart P
  set C_raw := greedyIndepBlockSet P
  have hres0 : ∀ i : Fin k,
      reservedEdgeCount P ∅ dest i ≤ EdgePartition.balanceThreshold G k α := by
    intro i
    unfold reservedEdgeCount
    simpa using (P.isAlphaBalanced_iff α).mp hbal i
  obtain ⟨hsub, hdest_ne, hres⟩ := filterFeasibleDest_spec P α dest C_raw.toList ∅
    (fun B hB ↦ Finset.mem_toList.mp hB) (Finset.empty_subset _)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hres0
  set Cset := filterFeasibleDest P α dest C_raw.toList ∅
  set Δ : Fin k → ℕ := fun i ↦
    EdgePartition.balanceThreshold G k α - reservedEdgeCount P Cset dest i
  set f := lsfEdmondsKarpFlow P Cset Δ
  have hslack : ∀ i : Fin k,
      reservedEdgeCount P Cset dest i + Δ i ≤ EdgePartition.balanceThreshold G k α := by
    intro i
    have hle := hres i
    dsimp [Δ]
    omega
  have hind : P.IsIndepBlockSet (Cset : Set (EdgePartition.LocatedBlock P)) :=
    ((P.isIndepBlockSet_iff _).mpr
      (((P.isIndepBlockSet_iff _).mp (greedyIndepBlockSet_isIndep P)).mono
        (Finset.coe_subset.mpr hsub)))
  refine ⟨mfAdjust_isAlphaBalanced f dest hslack, ?_⟩
  have hdec := mfAdjust_totalVertexCopies_le hind f dest hdest_ne
  change (mfAdjust f dest).totalVertexCopies ≤ P.totalVertexCopies
  omega

/-- Algorithm `LS-F` preserves `α`-balance across any number of rounds (`main.tex:450-472`). -/
theorem lsF_isAlphaBalanced (rounds : ℕ) {P : EdgePartition G k} {α : ℝ}
    (hbal : P.IsAlphaBalanced α) :
    (lsF rounds P α).IsAlphaBalanced α := by
  induction rounds generalizing P with
  | zero => exact hbal
  | succ r ih => exact ih (lsFStep_spec hbal).1

/-- Algorithm `LS-F` never increases the replication factor across any number of rounds
(`main.tex:450-472`). -/
theorem lsF_rf_le (rounds : ℕ) {P : EdgePartition G k} {α : ℝ} (hbal : P.IsAlphaBalanced α) :
    (lsF rounds P α).replicationFactor ≤ P.replicationFactor := by
  induction rounds generalizing P with
  | zero => exact le_rfl
  | succ r ih =>
    obtain ⟨hbal', hle'⟩ := lsFStep_spec hbal
    exact le_trans (ih hbal') (EdgePartition.replicationFactor_le_of_totalVertexCopies_le hle')

end AlgorithmLSF

end Papers.arxiv_2012_09451
