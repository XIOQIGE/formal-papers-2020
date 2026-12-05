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

public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Papers.arxiv_2012_05564.Defs
public import TauCeti.Combinatorics.Digraph.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strongly Connected Component Decomposition of Circuits and Netting Optimization

This module formalizes the mathematical justification for Phase 2 of `arXiv:2012.05564`
(`main.tex:127, 134, 190, 318`): splitting the invoice digraph into strongly connected components
(SCCs) preserves all simple circuits and decomposes the global netting maximization problem
additively across SCCs.

## Main definitions

- `digraphAdjList`: canonical adjacency-list representation of a finite `Digraph` for
  `Cslib.Algorithms.Lean.DFS`.
- `DigraphStronglyConnected`: mutual directed reachability in a `Digraph`.
- `SimpleCircuit.liftInduce`, `SimpleCircuit.restrictInduce`: lifting and restricting simple
  circuits between `G` and an induced subdigraph `G.induce S`.

## Main results

- `digraphStronglyConnected_iff_cslib`, `digraphStronglyConnected_iff_quiver_scc`:
  three-way equivalence between `Digraph` mutual reachability,
  `Cslib.Algorithms.Lean.DFS.StronglyConnected`, and `Mathlib`'s
  `Quiver.StronglyConnectedComponent`.
- `isSCCCondensation_kosaraju`: direct recall of `Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs`
  for Kosaraju's algorithm (`main.tex:190`).
- `SimpleCircuit.stronglyConnected_of_mem_vertices`, `SimpleCircuit.subset_comp_of_start_mem`:
  every simple circuit lies wholly inside a single SCC.
- `totalNettedAmount_partition_of_disjoint`, `totalNettedAmount_eq_sum_sccs`,
  `totalNettedAmount_flatMap_sccs`: exact additive decoupling of `totalNettedAmount` across SCCs.
- `isOptimalNettingSeq_flatMap_sccs`, `isOptimalBoundedNettingSeq_flatMap_sccs`: concatenating
  per-SCC optimal settlement sequences yields a globally optimal netting sequence (both
  unrestricted and length-bounded).
-/

public section

namespace Papers.arxiv_2012_05564

open Cslib.Algorithms.Lean.DFS
open TauCeti

/-! ### Bridges between `Digraph`, `Quiver.StronglyConnectedComponent`, and `Cslib.DFS` -/

section SCCBridge

variable {V : Type*}

/-- Adjacency-list view of a finite directed graph `G` relative to a vertex listing `vs`. -/
def digraphAdjList (G : Digraph V) [DecidableRel G.Adj] (vs : List V) (u : V) : List V :=
  vs.filter (fun v ↦ decide (G.Adj u v))

/-- Membership in `digraphAdjList G vs u` characterizes out-neighbors of `u` in `vs`. -/
theorem mem_digraphAdjList_iff (G : Digraph V) [DecidableRel G.Adj] {vs : List V} {u v : V} :
    v ∈ digraphAdjList G vs u ↔ v ∈ vs ∧ G.Adj u v := by
  simp [digraphAdjList]

/-- If `vs` is duplicate-free, every adjacency list `digraphAdjList G vs u` is duplicate-free. -/
theorem digraphAdjList_nodup (G : Digraph V) [DecidableRel G.Adj] {vs : List V} (hnd : vs.Nodup)
    (u : V) : (digraphAdjList G vs u).Nodup :=
  hnd.filter _

/-- When `vs` covers all of `V`, `Cslib.DFS.Edge (digraphAdjList G vs)` coincides with `G.Adj`. -/
theorem edge_digraphAdjList_iff (G : Digraph V) [DecidableRel G.Adj] {vs : List V}
    (hvs : ∀ v, v ∈ vs) (u v : V) :
    Edge (digraphAdjList G vs) u v ↔ G.Adj u v := by
  simp [Edge, mem_digraphAdjList_iff, hvs]

/-- Mutual directed reachability in a `Digraph`. -/
def DigraphStronglyConnected (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u

/-- `DigraphStronglyConnected` coincides with `Cslib.Algorithms.Lean.DFS.StronglyConnected`. -/
theorem digraphStronglyConnected_iff_cslib (G : Digraph V) [DecidableRel G.Adj] {vs : List V}
    (hvs : ∀ v, v ∈ vs) (u v : V) :
    DigraphStronglyConnected G u v ↔ StronglyConnected (digraphAdjList G vs) u v := by
  have hedge : Edge (digraphAdjList G vs) = G.Adj := by
    funext x y
    exact propext (edge_digraphAdjList_iff G hvs x y)
  simp [DigraphStronglyConnected, StronglyConnected, hedge]

/-- `DigraphStronglyConnected` coincides with equality in `Quiver.StronglyConnectedComponent`. -/
theorem digraphStronglyConnected_iff_quiver_scc (G : Digraph V) (u v : V) :
    DigraphStronglyConnected G u v ↔
      @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ u =
        @Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ v := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  constructor
  · rintro ⟨huv, hvu⟩
    have hp1 : Nonempty (Quiver.Path u v) :=
      (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := G)).2 huv
    have hp2 : Nonempty (Quiver.Path v u) :=
      (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := G)).2 hvu
    exact Quiver.stronglyConnectedComponent_eq_of_path hp1 hp2
  · intro heq
    have hrel : (Quiver.stronglyConnectedSetoid (V := V)).r u v := Quotient.exact heq
    exact ⟨(Digraph.nonempty_arrowWalk_iff_reflTransGen (D := G)).1 hrel.1,
      (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := G)).1 hrel.2⟩

/-- Direct recall of Kosaraju's SCC algorithm (`main.tex:190`) from `CslibFrontier`. -/
theorem isSCCCondensation_kosaraju [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {vs : List V} (hvs : ∀ v, v ∈ vs) :
    IsSCCCondensation (digraphAdjList G vs) (sccs (digraphAdjList G vs) vs) :=
  isSCCCondensation_sccs hvs

end SCCBridge

/-! ### Simple circuits lie inside single strongly connected components -/

section CircuitInSCC

variable {V : Type*} {G : Digraph V}

/-- Reachability along indices of a directed chain. -/
private theorem reflTransGen_of_isChain_le {l : List V} (hch : l.IsChain G.Adj)
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    Relation.ReflTransGen G.Adj (l[i]'(Nat.lt_of_le_of_lt hij hj)) (l[j]'hj) := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    exact .refl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact .refl
    · have hk : k < l.length := Nat.lt_of_succ_lt hj
      have hadj : G.Adj (l[k]'hk) (l[k + 1]'hj) :=
        (List.isChain_iff_getElem.1 hch) k hj
      exact (ih (Nat.le_of_lt_succ hlt) hk).tail hadj

/-- Every two vertices on a simple circuit are mutually reachable in `G`. -/
theorem SimpleCircuit.stronglyConnected_of_mem_vertices (c : SimpleCircuit G) {u v : V}
    (hu : u ∈ c.vertices) (hv : v ∈ c.vertices) : DigraphStronglyConnected G u v := by
  have hreach_start : ∀ x ∈ c.vertices, Relation.ReflTransGen G.Adj x c.start := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hlast_lt : c.vertices.length - 1 < c.vertices.length := by
      rw [c.length_vertices]; omega
    have hlast : c.vertices[c.vertices.length - 1]'hlast_lt = c.start := by
      have hgl := c.vertices_getLast?
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt] at hgl
      exact Option.some.inj hgl
    rw [← hlast]
    exact reflTransGen_of_isChain_le c.isChain_vertices (Nat.le_sub_one_of_lt hi) hlast_lt
  have hstart_reach : ∀ x ∈ c.vertices, Relation.ReflTransGen G.Adj c.start x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have h0_lt : 0 < c.vertices.length := by rw [c.length_vertices]; omega
    have h0 : c.vertices[0]'h0_lt = c.start := by
      have hh := c.vertices_head?
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0_lt] at hh
      exact Option.some.inj hh
    rw [← h0]
    exact reflTransGen_of_isChain_le c.isChain_vertices (Nat.zero_le i) hi
  exact ⟨(hreach_start u hu).trans (hstart_reach v hv),
    (hreach_start v hv).trans (hstart_reach u hu)⟩

/-- If `c₁` and `c₂` start in different SCCs, their vertex sets are disjoint. -/
theorem SimpleCircuit.disjoint_vertices_of_not_sc {c₁ c₂ : SimpleCircuit G}
    (h : ¬ DigraphStronglyConnected G c₁.start c₂.start) :
    ∀ v, v ∈ c₁.vertices → v ∉ c₂.vertices := by
  intro v hv₁ hv₂
  have hs₁ : c₁.start ∈ c₁.vertices :=
    (c₁.mem_vertices_iff_mem_tail _).2 c₁.start_mem_vertices_tail
  have hs₂ : c₂.start ∈ c₂.vertices :=
    (c₂.mem_vertices_iff_mem_tail _).2 c₂.start_mem_vertices_tail
  have h1 := c₁.stronglyConnected_of_mem_vertices hs₁ hv₁
  have h2 := c₂.stronglyConnected_of_mem_vertices hv₂ hs₂
  exact h ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- If `c₁` and `c₂` start in different SCCs, their edge sets are disjoint. -/
theorem SimpleCircuit.disjoint_edgeFinset_of_not_sc [DecidableEq V] {c₁ c₂ : SimpleCircuit G}
    (h : ¬ DigraphStronglyConnected G c₁.start c₂.start) :
    Disjoint c₁.edgeFinset c₂.edgeFinset := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hv₁ : e.1 ∈ c₁.vertices :=
    c₁.fst_mem_vertices_of_mem_edges ((c₁.mem_edgeFinset_iff _).1 he₁)
  have hv₂ : e.1 ∈ c₂.vertices :=
    c₂.fst_mem_vertices_of_mem_edges ((c₂.mem_edgeFinset_iff _).1 he₂)
  exact SimpleCircuit.disjoint_vertices_of_not_sc h e.1 hv₁ hv₂

/-- Under any SCC condensation `comps`, every simple circuit lies wholly inside the component
containing its start vertex. -/
theorem SimpleCircuit.subset_comp_of_start_mem {adj : V → List V}
    (hadj : ∀ u v, Edge adj u v ↔ G.Adj u v) {comps : List (List V)}
    (hcond : IsSCCCondensation adj comps) {comp : List V} (hcomp : comp ∈ comps)
    (c : SimpleCircuit G) (hstart : c.start ∈ comp) :
    ∀ v ∈ c.vertices, v ∈ comp := by
  have hsc_iff : ∀ u v, DigraphStronglyConnected G u v ↔ StronglyConnected adj u v := by
    have he : Edge adj = G.Adj := by
      funext x y
      exact propext (hadj x y)
    intro u v
    simp [DigraphStronglyConnected, StronglyConnected, he]
  intro v hv
  have hs_mem : c.start ∈ c.vertices :=
    (c.mem_vertices_iff_mem_tail _).2 c.start_mem_vertices_tail
  have hsc : StronglyConnected adj c.start v :=
    (hsc_iff _ _).1 (c.stronglyConnected_of_mem_vertices hs_mem hv)
  obtain ⟨comp', hcomp', hs', hv'⟩ := (hcond.same_comp_iff c.start v).2 hsc
  have hsame : comp' = comp := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hcomp'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hcomp
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    have hpw := List.nodup_flatten.1 hcond.nodup_flatten
    have hdisj : comps[i].Disjoint comps[j] := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (List.pairwise_iff_getElem.1 hpw.2) i j hi hj hlt
      · exact ((List.pairwise_iff_getElem.1 hpw.2) j i hj hi hgt).symm
    exact hdisj hs' hstart
  exact hsame ▸ hv'

/-- Every simple circuit has its start vertex in a unique component of any SCC condensation. -/
theorem SimpleCircuit.exists_comp_mem {adj : V → List V}
    {comps : List (List V)} (hcond : IsSCCCondensation adj comps) (c : SimpleCircuit G) :
    ∃ comp ∈ comps, c.start ∈ comp :=
  List.mem_flatten.1 (hcond.mem_flatten c.start)

/-! ### Lifting and restricting simple circuits on induced subdigraphs -/

/-- Lift a simple circuit in the induced subdigraph `G.induce S` to a simple circuit in `G`. -/
noncomputable def SimpleCircuit.liftInduce (S : Set V) (c : SimpleCircuit (G.induce S)) :
    SimpleCircuit G := by
  let rest : List V := c.vertices.dropLast.tail.map Subtype.val
  have hcons := c.cons_dropLast_tail_eq_dropLast
  have hdrop := c.vertices_eq_dropLast_append_start
  have hnd : (c.start.1 :: rest).Nodup := by
    have hmap : c.start.1 :: rest = c.vertices.dropLast.map Subtype.val := by
      rw [← hcons, List.map_cons]
    rw [hmap]
    exact c.nodup_vertices_dropLast.map Subtype.val_injective
  have hch : ((c.start.1 :: rest) ++ [c.start.1]).IsChain G.Adj := by
    have hmap : (c.start.1 :: rest) ++ [c.start.1] = c.vertices.map Subtype.val := by
      rw [hdrop, List.map_append, List.map_singleton, ← hcons, List.map_cons]
    rw [hmap]
    exact (List.isChain_map Subtype.val).2 (by
      refine List.IsChain.imp (fun x y hxy ↦ ?_) c.isChain_vertices
      exact (Digraph.induce_adj (D := G) (S := S)).1 hxy)
  exact SimpleCircuit.ofCycleList hnd hch

/-- The vertices of `c.liftInduce S` are the images of `c.vertices` under `Subtype.val`. -/
theorem SimpleCircuit.vertices_liftInduce (S : Set V) (c : SimpleCircuit (G.induce S)) :
    (c.liftInduce S).vertices = c.vertices.map Subtype.val := by
  unfold liftInduce
  rw [SimpleCircuit.vertices_ofCycleList]
  have hcons := c.cons_dropLast_tail_eq_dropLast
  have hdrop := c.vertices_eq_dropLast_append_start
  conv_rhs => rw [hdrop, ← hcons]
  simp [List.map_append, List.map_cons]

/-- `liftInduce` preserves circuit length. -/
theorem SimpleCircuit.length_liftInduce (S : Set V) (c : SimpleCircuit (G.induce S)) :
    (c.liftInduce S).length = c.length := by
  have h1 := (c.liftInduce S).length_vertices
  have h2 := c.length_vertices
  rw [vertices_liftInduce, List.length_map, h2] at h1
  omega

/-- `liftInduce` preserves the start vertex (modulo subtype coercion). -/
theorem SimpleCircuit.start_liftInduce (S : Set V) (c : SimpleCircuit (G.induce S)) :
    (c.liftInduce S).start = c.start.1 := by
  have h1 := (c.liftInduce S).vertices_head?
  have h2 := c.vertices_head?
  rw [vertices_liftInduce, List.head?_map, h2] at h1
  exact Option.some.inj h1.symm

/-- `liftInduce` is injective on circuits of `G.induce S`. -/
theorem SimpleCircuit.liftInduce_injective (S : Set V) :
    Function.Injective (SimpleCircuit.liftInduce (G := G) S) := by
  intro c₁ c₂ h
  apply SimpleCircuit.ext_vertices
  have hv := congrArg SimpleCircuit.vertices h
  rw [vertices_liftInduce, vertices_liftInduce] at hv
  exact List.map_injective_iff.2 Subtype.val_injective hv

/-- Restrict a simple circuit in `G` whose vertices all belong to `S` into `G.induce S`. -/
noncomputable def SimpleCircuit.restrictInduce (S : Set V) (c : SimpleCircuit G)
    (hS : ∀ v ∈ c.vertices, v ∈ S) : SimpleCircuit (G.induce S) := by
  have hs : c.start ∈ S := hS c.start ((c.mem_vertices_iff_mem_tail _).2 c.start_mem_vertices_tail)
  let s₀ : S := ⟨c.start, hs⟩
  have hcons := c.cons_dropLast_tail_eq_dropLast
  have hdrop := c.vertices_eq_dropLast_append_start
  have htail_mem : ∀ v ∈ c.vertices.dropLast.tail, v ∈ S := by
    intro v hv
    apply hS
    rw [hdrop]
    exact List.mem_append_left _ (List.mem_of_mem_tail hv)
  let rest : List S := c.vertices.dropLast.tail.pmap (fun v hv ↦ ⟨v, hv⟩) htail_mem
  have hmap_rest : rest.map Subtype.val = c.vertices.dropLast.tail := by
    dsimp [rest]
    rw [List.map_pmap]
    simp
  have hnd : (s₀ :: rest).Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_cons, hmap_rest, hcons]
    exact c.nodup_vertices_dropLast
  have hch : ((s₀ :: rest) ++ [s₀]).IsChain (G.induce S).Adj := by
    have hmap_all : ((s₀ :: rest) ++ [s₀]).map Subtype.val = c.vertices := by
      rw [List.map_append, List.map_cons, List.map_singleton, hmap_rest, hcons, ← hdrop]
    have hch_map : (((s₀ :: rest) ++ [s₀]).map Subtype.val).IsChain G.Adj :=
      hmap_all.symm ▸ c.isChain_vertices
    rw [List.isChain_map] at hch_map
    exact List.IsChain.imp (fun _ _ h ↦ (Digraph.induce_adj (D := G) (S := S)).2 h) hch_map
  exact SimpleCircuit.ofCycleList hnd hch

/-- Lifting a restricted circuit recovers the original circuit. -/
theorem SimpleCircuit.liftInduce_restrictInduce (S : Set V) (c : SimpleCircuit G)
    (hS : ∀ v ∈ c.vertices, v ∈ S) :
    (c.restrictInduce S hS).liftInduce S = c := by
  apply SimpleCircuit.ext_vertices
  rw [vertices_liftInduce]
  unfold restrictInduce
  rw [SimpleCircuit.vertices_ofCycleList]
  have hcons := c.cons_dropLast_tail_eq_dropLast
  have hdrop := c.vertices_eq_dropLast_append_start
  rw [List.map_append, List.map_cons, List.map_singleton, List.map_pmap]
  simp only [List.pmap_eq_map, List.map_id']
  rw [hcons, ← hdrop]

end CircuitInSCC

/-! ### Additive decoupling of `totalNettedAmount` across disjoint circuit families and SCCs -/

section NettingSCCDecomposition

variable {V : Type*} {G : Digraph V}

/-- Settling a single circuit `c` does not affect the netted amount of any sequence `seq` whose
circuits are all edge-disjoint from `c`. -/
theorem totalNettedAmount_settleWeight_of_disjoint [DecidableEq V] (w : V → V → ℝ)
    {c : SimpleCircuit G} {seq : List (SimpleCircuit G)}
    (hd : ∀ d ∈ seq, Disjoint c.edgeFinset d.edgeFinset) :
    totalNettedAmount (settleWeight w c) seq = totalNettedAmount w seq := by
  induction seq generalizing w with
  | nil => simp
  | cons d ds ih =>
    have hcd : Disjoint c.edgeFinset d.edgeFinset := hd d List.mem_cons_self
    have hcomm := settleWeight_comm_of_disjoint w hcd
    have hna := nettedAmount_settleWeight_of_disjoint w hcd
    simp only [totalNettedAmount_cons, hna]
    rw [hcomm, ih (settleWeight w d) (fun d' hd' ↦ hd d' (List.mem_cons_of_mem d hd'))]

/-- Settling a sequence `s₁` leaves `totalNettedAmount` of any sequence `s₂` edge-disjoint from
`s₁` unchanged. -/
theorem totalNettedAmount_settleSeqWeight_of_disjoint [DecidableEq V] (w : V → V → ℝ)
    {s₁ s₂ : List (SimpleCircuit G)}
    (hd : ∀ c₁ ∈ s₁, ∀ c₂ ∈ s₂, Disjoint c₁.edgeFinset c₂.edgeFinset) :
    totalNettedAmount (settleSeqWeight w s₁) s₂ = totalNettedAmount w s₂ := by
  induction s₁ generalizing w with
  | nil => simp
  | cons c cs ih =>
    rw [settleSeqWeight_cons,
      ih (settleWeight w c) (fun c₁ hc₁ c₂ hc₂ ↦ hd c₁ (List.mem_cons_of_mem c hc₁) c₂ hc₂),
      totalNettedAmount_settleWeight_of_disjoint w (fun c₂ hc₂ ↦ hd c List.mem_cons_self c₂ hc₂)]

/-- **Disjoint-family partition theorem**: if a boolean predicate `p` partitions `seq` into two
mutually edge-disjoint subsequences, then `totalNettedAmount w seq` splits as the sum of the two
subsequences evaluated independently on the original weight `w`. -/
theorem totalNettedAmount_partition_of_disjoint [DecidableEq V] (w : V → V → ℝ)
    (p : SimpleCircuit G → Bool) (seq : List (SimpleCircuit G))
    (hd : ∀ c₁ ∈ seq, ∀ c₂ ∈ seq, p c₁ = true → p c₂ = false →
      Disjoint c₁.edgeFinset c₂.edgeFinset) :
    totalNettedAmount w seq =
      totalNettedAmount w (seq.filter p) +
        totalNettedAmount w (seq.filter (fun c ↦ !p c)) := by
  induction seq generalizing w with
  | nil => simp
  | cons c cs ih =>
    have hd_cs : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, p c₁ = true → p c₂ = false →
        Disjoint c₁.edgeFinset c₂.edgeFinset :=
      fun c₁ h₁ c₂ h₂ ↦ hd c₁ (List.mem_cons_of_mem c h₁) c₂ (List.mem_cons_of_mem c h₂)
    cases hpc : p c
    · have hdisj : ∀ d ∈ cs.filter p, Disjoint c.edgeFinset d.edgeFinset := by
        intro d hdmem
        have hdm := List.mem_filter.1 hdmem
        exact (hd d (List.mem_cons_of_mem c hdm.1) c List.mem_cons_self hdm.2 hpc).symm
      rw [totalNettedAmount_cons, ih (settleWeight w c) hd_cs,
        totalNettedAmount_settleWeight_of_disjoint w hdisj,
        List.filter_cons_of_neg (by simp [hpc]),
        List.filter_cons_of_pos (by simp [hpc]), totalNettedAmount_cons]
      ring
    · have hdisj : ∀ d ∈ cs.filter (fun x ↦ !p x), Disjoint c.edgeFinset d.edgeFinset := by
        intro d hdmem
        have hdm := List.mem_filter.1 hdmem
        have hpf : p d = false := Bool.eq_false_of_not_eq_true (by simpa using hdm.2)
        exact hd c List.mem_cons_self d (List.mem_cons_of_mem c hdm.1) hpc hpf
      rw [totalNettedAmount_cons, ih (settleWeight w c) hd_cs,
        totalNettedAmount_settleWeight_of_disjoint w hdisj,
        List.filter_cons_of_pos (by simp [hpc]),
        List.filter_cons_of_neg (by simp [hpc]), totalNettedAmount_cons]
      ring

/-- Helper: splitting `totalNettedAmount` over a list of pairwise-distinct-SCC vertex lists
covering every circuit in `seq`. -/
private theorem totalNettedAmount_eq_sum_comps_aux [DecidableEq V] (w : V → V → ℝ) :
    ∀ (comps : List (List V)) (seq : List (SimpleCircuit G)),
      (∀ c ∈ seq, ∃ comp ∈ comps, c.start ∈ comp) →
      (∀ {comp₁ comp₂ : List V} {u v : V},
        comp₁ ∈ comps → comp₂ ∈ comps → comp₁ ≠ comp₂ →
        u ∈ comp₁ → v ∈ comp₂ → ¬ DigraphStronglyConnected G u v) →
      comps.Nodup →
      totalNettedAmount w seq =
        (comps.map (fun comp ↦
          totalNettedAmount w (seq.filter (fun c ↦ decide (c.start ∈ comp))))).sum
  | [], seq, hcov, _, _ => by
    cases seq with
    | nil => simp
    | cons c _ =>
      obtain ⟨_, hmem, _⟩ := hcov c List.mem_cons_self
      exact absurd hmem List.not_mem_nil
  | comp :: rest, seq, hcov, hsep, hnd => by
    rcases List.nodup_cons.1 hnd with ⟨hcomp_not_rest, hrest_nd⟩
    let p : SimpleCircuit G → Bool := fun c ↦ decide (c.start ∈ comp)
    have hdisj : ∀ c₁ ∈ seq, ∀ c₂ ∈ seq, p c₁ = true → p c₂ = false →
        Disjoint c₁.edgeFinset c₂.edgeFinset := by
      intro c₁ _ c₂ hc₂ hp₁ hp₂
      have hm₁ : c₁.start ∈ comp := of_decide_eq_true hp₁
      have hnm₂ : c₂.start ∉ comp := of_decide_eq_false hp₂
      obtain ⟨comp₂, hcomp₂, hm₂⟩ := hcov c₂ hc₂
      have hne : comp ≠ comp₂ := fun heq ↦ hnm₂ (heq ▸ hm₂)
      exact SimpleCircuit.disjoint_edgeFinset_of_not_sc
        (hsep List.mem_cons_self hcomp₂ hne hm₁ hm₂)
    rw [totalNettedAmount_partition_of_disjoint w p seq hdisj]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    let seq' := seq.filter (fun c ↦ !p c)
    have hcov' : ∀ c ∈ seq', ∃ comp' ∈ rest, c.start ∈ comp' := by
      intro c hc
      have hcf := List.mem_filter.1 hc
      have hnc : c.start ∉ comp := by
        have hpf : p c = false := Bool.eq_false_of_not_eq_true (by simpa using hcf.2)
        exact of_decide_eq_false hpf
      obtain ⟨comp', hcomp', hmc'⟩ := hcov c hcf.1
      rcases List.mem_cons.1 hcomp' with rfl | hrest
      · exact absurd hmc' hnc
      · exact ⟨comp', hrest, hmc'⟩
    have hsep' : ∀ {comp₁ comp₂ : List V} {u v : V},
        comp₁ ∈ rest → comp₂ ∈ rest → comp₁ ≠ comp₂ →
        u ∈ comp₁ → v ∈ comp₂ → ¬ DigraphStronglyConnected G u v :=
      fun h1 h2 ↦ hsep (List.mem_cons_of_mem comp h1) (List.mem_cons_of_mem comp h2)
    rw [totalNettedAmount_eq_sum_comps_aux w rest seq' hcov' hsep' hrest_nd]
    congr 1
    apply List.map_congr_left
    intro comp' hcomp'
    congr 1
    have hne : comp' ≠ comp := fun h ↦ hcomp_not_rest (h ▸ hcomp')
    have hdisj_c : ∀ c ∈ seq, c.start ∈ comp' → c.start ∉ comp := by
      intro c _ hm' hm
      exact hsep (List.mem_cons_of_mem comp hcomp') List.mem_cons_self hne hm' hm
        ⟨.refl, .refl⟩
    have hfilt : seq'.filter (fun c ↦ decide (c.start ∈ comp')) =
        seq.filter (fun c ↦ decide (c.start ∈ comp')) := by
      rw [show seq' = seq.filter (fun c ↦ !p c) from rfl, List.filter_filter]
      refine List.filter_congr ?_
      intro c hc
      by_cases h' : c.start ∈ comp'
      · have hnc : c.start ∉ comp := hdisj_c c hc h'
        simp [p, h', hnc]
      · simp [h']
    rw [hfilt]

/-- Helper: extracting pairwise-SCC separation and nodup from `IsSCCCondensation`. -/
private theorem condensation_props {adj : V → List V}
    (hadj : ∀ u v, Edge adj u v ↔ G.Adj u v) {comps : List (List V)}
    (hcond : IsSCCCondensation adj comps) :
    (∀ {comp₁ comp₂ : List V} {u v : V},
      comp₁ ∈ comps → comp₂ ∈ comps → comp₁ ≠ comp₂ →
      u ∈ comp₁ → v ∈ comp₂ → ¬ DigraphStronglyConnected G u v) ∧
    comps.Nodup := by
  have hsc_iff : ∀ u v, DigraphStronglyConnected G u v ↔ StronglyConnected adj u v := by
    have he : Edge adj = G.Adj := by
      funext x y
      exact propext (hadj x y)
    intro u v
    simp [DigraphStronglyConnected, StronglyConnected, he]
  have hpw := List.nodup_flatten.1 hcond.nodup_flatten
  have hdisj_idx : ∀ {i j : ℕ} (hi : i < comps.length) (hj : j < comps.length),
      i ≠ j → comps[i].Disjoint comps[j] := by
    intro i j hi hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_getElem.1 hpw.2) i j hi hj hlt
    · exact ((List.pairwise_iff_getElem.1 hpw.2) j i hj hi hgt).symm
  have hnd : comps.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    dsimp at heq
    by_contra hij
    have hne : comps[i.val] ≠ [] := hcond.ne_nil _ (List.getElem_mem _)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hx' : x ∈ comps[j.val] := by
      rw [← heq]
      exact hx
    exact hdisj_idx i.isLt j.isLt (fun h ↦ hij (Fin.ext h)) hx hx'
  refine ⟨?_, hnd⟩
  intro comp₁ comp₂ u v hc₁ hc₂ hne hu hv hsc
  obtain ⟨comp₃, hc₃, hu₃, hv₃⟩ := (hcond.same_comp_iff u v).2 ((hsc_iff u v).1 hsc)
  have heq_of_mem : ∀ {a b : List V} {x : V}, a ∈ comps → b ∈ comps → x ∈ a → x ∈ b → a = b := by
    intro a b x ha hb hxa hxb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    by_contra hab
    exact hdisj_idx hi hj (fun h ↦ hab (by subst h; rfl)) hxa hxb
  have h13 : comp₁ = comp₃ := heq_of_mem hc₁ hc₃ hu hu₃
  have h23 : comp₂ = comp₃ := heq_of_mem hc₂ hc₃ hv hv₃
  exact hne (h13.trans h23.symm)

/-- **SCC Additive Decomposition Theorem (`main.tex:127, 190, 318`)**:
for any SCC condensation `comps` of `G`, the total netted amount of any circuit sequence `seq`
equals the sum of the total netted amounts of its per-SCC subsequences. -/
theorem totalNettedAmount_eq_sum_sccs [DecidableEq V] {adj : V → List V}
    (hadj : ∀ u v, Edge adj u v ↔ G.Adj u v) {comps : List (List V)}
    (hcond : IsSCCCondensation adj comps) (w : V → V → ℝ) (seq : List (SimpleCircuit G)) :
    totalNettedAmount w seq =
      (comps.map (fun comp ↦
        totalNettedAmount w (seq.filter (fun c ↦ decide (c.start ∈ comp))))).sum := by
  obtain ⟨hsep, hnd⟩ := condensation_props hadj hcond
  exact totalNettedAmount_eq_sum_comps_aux w comps seq
    (fun c _ ↦ c.exists_comp_mem hcond) hsep hnd

/-- Concatenating per-SCC settlement sequences evaluates additively across SCCs. -/
theorem totalNettedAmount_flatMap_sccs [DecidableEq V] {adj : V → List V}
    (hadj : ∀ u v, Edge adj u v ↔ G.Adj u v) {comps : List (List V)}
    (hcond : IsSCCCondensation adj comps) (w : V → V → ℝ)
    (perComp : List V → List (SimpleCircuit G))
    (hmem : ∀ comp ∈ comps, ∀ c ∈ perComp comp, c.start ∈ comp) :
    totalNettedAmount w (comps.flatMap perComp) =
      (comps.map (fun comp ↦ totalNettedAmount w (perComp comp))).sum := by
  obtain ⟨hsep, hnd⟩ := condensation_props hadj hcond
  have haux : ∀ (l : List (List V)),
      l.Nodup →
      (∀ comp ∈ l, ∀ c ∈ perComp comp, c.start ∈ comp) →
      (∀ {comp₁ comp₂ : List V} {u v : V},
        comp₁ ∈ l → comp₂ ∈ l → comp₁ ≠ comp₂ →
        u ∈ comp₁ → v ∈ comp₂ → ¬ DigraphStronglyConnected G u v) →
      totalNettedAmount w (l.flatMap perComp) =
        (l.map (fun comp ↦ totalNettedAmount w (perComp comp))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons comp rest ih =>
      intro hlnd hlmem hlsep
      rcases List.nodup_cons.1 hlnd with ⟨hnot, hrest_nd⟩
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, totalNettedAmount_append]
      have hdisj : ∀ c₁ ∈ perComp comp, ∀ c₂ ∈ rest.flatMap perComp,
          Disjoint c₁.edgeFinset c₂.edgeFinset := by
        intro c₁ hc₁ c₂ hc₂
        obtain ⟨comp₂, hcomp₂, hc₂'⟩ := List.mem_flatMap.1 hc₂
        have hne : comp ≠ comp₂ := fun h ↦ hnot (h ▸ hcomp₂)
        exact SimpleCircuit.disjoint_edgeFinset_of_not_sc
          (hlsep List.mem_cons_self (List.mem_cons_of_mem comp hcomp₂) hne
            (hlmem comp List.mem_cons_self c₁ hc₁)
            (hlmem comp₂ (List.mem_cons_of_mem comp hcomp₂) c₂ hc₂'))
      rw [totalNettedAmount_settleSeqWeight_of_disjoint w hdisj,
        ih hrest_nd (fun c hc ↦ hlmem c (List.mem_cons_of_mem comp hc))
          (fun h1 h2 ↦ hlsep (List.mem_cons_of_mem comp h1) (List.mem_cons_of_mem comp h2))]
  exact haux comps hnd hmem hsep

/-- Helper: list sum monotonicity for `List ℝ`. -/
private theorem list_sum_le_sum {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx)))

/-- **SCC Optimality Composition Theorem (unrestricted Netting Problem, `main.tex:127, 318`)**:
if for every SCC `comp ∈ comps`, `perComp comp` maximizes `totalNettedAmount` over all sequences
of simple circuits inside `comp`, then `comps.flatMap perComp` is globally optimal on `G`. -/
theorem isOptimalNettingSeq_flatMap_sccs [DecidableEq V] {adj : V → List V}
    (hadj : ∀ u v, Edge adj u v ↔ G.Adj u v) {comps : List (List V)}
    (hcond : IsSCCCondensation adj comps) (w : V → V → ℝ)
    (perComp : List V → List (SimpleCircuit G))
    (hmem : ∀ comp ∈ comps, ∀ c ∈ perComp comp, c.start ∈ comp)
    (hopt : ∀ comp ∈ comps, ∀ σ : List (SimpleCircuit G),
      (∀ c ∈ σ, c.start ∈ comp) →
        totalNettedAmount w σ ≤ totalNettedAmount w (perComp comp)) :
    IsOptimalNettingSeq G w (comps.flatMap perComp) := by
  rw [isOptimalNettingSeq_iff]
  intro σ
  rw [totalNettedAmount_eq_sum_sccs hadj hcond w σ,
    totalNettedAmount_flatMap_sccs hadj hcond w perComp hmem]
  refine list_sum_le_sum comps _ _ ?_
  intro comp hcomp
  exact hopt comp hcomp _ (fun c hc ↦ of_decide_eq_true (List.mem_filter.1 hc).2)

/-- **SCC Optimality Composition Theorem (length-bounded Netting Problem, `main.tex:309, 318`)**:
if for every SCC `comp ∈ comps`, `perComp comp` maximizes `totalNettedAmount` over all sequences
of simple circuits of length `≤ L` inside `comp`, then `comps.flatMap perComp` is globally optimal
for length-`≤ L` netting on `G`. -/
theorem isOptimalBoundedNettingSeq_flatMap_sccs [DecidableEq V] {adj : V → List V}
    (hadj : ∀ u v, Edge adj u v ↔ G.Adj u v) {comps : List (List V)}
    (hcond : IsSCCCondensation adj comps) (w : V → V → ℝ) (L : ℕ)
    (perComp : List V → List (SimpleCircuit G))
    (hmem : ∀ comp ∈ comps, ∀ c ∈ perComp comp, c.start ∈ comp)
    (hlen : ∀ comp ∈ comps, ∀ c ∈ perComp comp, c.length ≤ L)
    (hopt : ∀ comp ∈ comps, ∀ σ : List (SimpleCircuit G),
      (∀ c ∈ σ, c.start ∈ comp) → (∀ c ∈ σ, c.length ≤ L) →
        totalNettedAmount w σ ≤ totalNettedAmount w (perComp comp)) :
    IsOptimalBoundedNettingSeq G w L (comps.flatMap perComp) := by
  rw [isOptimalBoundedNettingSeq_iff]
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨comp, hcomp, hc'⟩ := List.mem_flatMap.1 hc
    exact hlen comp hcomp c hc'
  · intro σ hσL
    rw [totalNettedAmount_eq_sum_sccs hadj hcond w σ,
      totalNettedAmount_flatMap_sccs hadj hcond w perComp hmem]
    refine list_sum_le_sum comps _ _ ?_
    intro comp hcomp
    exact hopt comp hcomp _
      (fun c hc ↦ of_decide_eq_true (List.mem_filter.1 hc).2)
      (fun c hc ↦ hσL c (List.mem_filter.1 hc).1)

end NettingSCCDecomposition

end Papers.arxiv_2012_05564
