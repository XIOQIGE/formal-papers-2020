module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09152.LarsPostConn

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Cycle-Free Growth, Lasso Uniqueness, LARS–Dijkstra Equivalence, and `0⁺` Limit

This module assembles the headline results of Dong, Taghvaei, and Georgiou (*Lasso formulation
of the shortest path problem*, `arXiv:2005.09152v1`), proved completely under standard Lean axioms:

* `Papers.arxiv_2005_09152.activeEdgeGraph_isAcyclic_of_twoTrees`: acyclicity of the active
  graph formed by two vertex-disjoint trees.
* `Papers.arxiv_2005_09152.twoTrees_no_cycles`: Remark 5.1 ("No cycles",
  `main-ArXiv.tex:1012-1013`), ruling out intra-tree/outer-outer joins (`t^{join} = 0`) and
  simultaneous multi-edge joins to the same outside vertex under Assumption A1
  (`HasUniqueShortestPaths`).
* `Papers.arxiv_2005_09152.lasso_unique_of_hasUniqueShortestPaths`: Lemma 3.2
  (Appendix C, `main-ArXiv.tex:656-658`), proving that under Assumption A1, the
  shortest-path Lasso problem admits a unique global minimizer for every `λ > 0`.
* `Papers.arxiv_2005_09152.lars_dijkstra_correspondence`: Section 5 (`main-ArXiv.tex:925-1219`)
  equivalence between the LARS solution path and bidirectional
  Dijkstra shortest-path trees, including Step 0, strict growth, Dijkstra prefix alignment,
  absence of crossing, immediate post-connection termination (`λ_{K+2} = 0`), unique Lasso
  optimality across all `(λ_{j+1}, λ_j]` and `(0, λ_{K+1}]`, and `λ → 0⁺` shortest-path limit.
* `Papers.arxiv_2005_09152.lasso_tendsto_shortestPath`: global `λ → 0⁺` recovery
  (`main-ArXiv.tex:620`) of `W x^{(p)}` for the unique shortest path `p` from `s` to `t`, valid for
  both `s = t` and `s ≠ t`.

## Source correspondence

* Section 3.2 (`main-ArXiv.tex:620`): `lasso_tendsto_shortestPath`.
* Section 3.3, Lemma 3.2 and Appendix C (`main-ArXiv.tex:656-658`, `2402-2415`):
  `lasso_unique_of_hasUniqueShortestPaths`.
* Section 5 (`main-ArXiv.tex:925-1219`): `activeEdgeGraph_isAcyclic_of_twoTrees`,
  `twoTrees_no_cycles`, `lars_dijkstra_correspondence`.

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`) for localized upstream formula
notes.
-/

public section

namespace Papers.arxiv_2005_09152

open Filter Matrix SimpleGraph
open scoped Topology

section AcyclicityAndNoCycles

variable {V : Type*} {G : SimpleGraph V}

private lemma activeStep_mem_left [DecidableEq G.edgeSet] {o : EdgeOrientation G}
    {S T' : Finset V} {A A' : Finset G.edgeSet} (hdisj : Disjoint S T')
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hA' : ∀ e ∈ A', o.src e ∈ T' ∧ o.dst e ∈ T')
    {x y : V} (hxy : (activeEdgeGraph G (A ∪ A')).Adj x y) (hx : x ∈ S) :
    (activeEdgeGraph G A).Adj x y ∧ y ∈ S := by
  obtain ⟨e, heU, he_mk⟩ := (activeEdgeGraph_adj G (A ∪ A')).mp hxy
  rcases Finset.mem_union.mp heU with heA | heA'
  · refine ⟨(activeEdgeGraph_adj G A).mpr ⟨e, heA, he_mk⟩, ?_⟩
    rcases (eq_endpoints_iff o e).mp he_mk with ⟨_, hh⟩ | ⟨ht, _⟩
    · exact hh ▸ (hA e heA).2
    · exact ht ▸ (hA e heA).1
  · exfalso
    have hxT' : x ∈ T' := by
      rcases (eq_endpoints_iff o e).mp he_mk with ⟨ht, _⟩ | ⟨_, hh⟩
      · exact ht ▸ (hA' e heA').1
      · exact hh ▸ (hA' e heA').2
    exact Finset.disjoint_left.mp hdisj hx hxT'

private lemma activeWalk_end_mem_left [DecidableEq G.edgeSet] {o : EdgeOrientation G}
    {S T' : Finset V} {A A' : Finset G.edgeSet} (hdisj : Disjoint S T')
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hA' : ∀ e ∈ A', o.src e ∈ T' ∧ o.dst e ∈ T')
    {a b : V} (p : (activeEdgeGraph G (A ∪ A')).Walk a b) (ha : a ∈ S) : b ∈ S := by
  induction p with
  | nil => exact ha
  | cons hadj q ih => exact ih (activeStep_mem_left hdisj hA hA' hadj ha).2

private def liftActiveLeftWalk [DecidableEq G.edgeSet] {o : EdgeOrientation G}
    {S T' : Finset V} {A A' : Finset G.edgeSet} (hdisj : Disjoint S T')
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hA' : ∀ e ∈ A', o.src e ∈ T' ∧ o.dst e ∈ T')
    {a b : V} (p : (activeEdgeGraph G (A ∪ A')).Walk a b) (ha : a ∈ S) :
    ((activeEdgeGraph G A).induce (S : Set V)).Walk
      ⟨a, ha⟩ ⟨b, activeWalk_end_mem_left hdisj hA hA' p ha⟩ :=
  match p with
  | .nil => Walk.nil
  | .cons hadj q =>
    have hstep := activeStep_mem_left hdisj hA hA' hadj ha
    Walk.cons (SimpleGraph.induce_adj.mpr hstep.1)
      (liftActiveLeftWalk hdisj hA hA' q hstep.2)

private lemma liftActiveLeftWalk_edges [DecidableEq G.edgeSet] {o : EdgeOrientation G}
    {S T' : Finset V} {A A' : Finset G.edgeSet} (hdisj : Disjoint S T')
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hA' : ∀ e ∈ A', o.src e ∈ T' ∧ o.dst e ∈ T')
    {a b : V} (p : (activeEdgeGraph G (A ∪ A')).Walk a b) (ha : a ∈ S) :
    (liftActiveLeftWalk hdisj hA hA' p ha).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [liftActiveLeftWalk, Walk.edges_cons, List.map_cons, Sym2.map_mk]
    exact congrArg (_ :: ·) (ih _)

private lemma liftActiveLeftWalk_support_tail [DecidableEq G.edgeSet] {o : EdgeOrientation G}
    {S T' : Finset V} {A A' : Finset G.edgeSet} (hdisj : Disjoint S T')
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hA' : ∀ e ∈ A', o.src e ∈ T' ∧ o.dst e ∈ T')
    {a b : V} (p : (activeEdgeGraph G (A ∪ A')).Walk a b) (ha : a ∈ S) :
    (liftActiveLeftWalk hdisj hA hA' p ha).support.tail.map Subtype.val = p.support.tail := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    cases q with
    | nil => rfl
    | cons hadj' q' =>
      have hsub := ih (activeStep_mem_left hdisj hA hA' hadj ha).2
      simpa [liftActiveLeftWalk, Walk.support_cons, List.tail_cons] using hsub

private lemma liftActiveLeftWalk_ne_nil [DecidableEq G.edgeSet] {o : EdgeOrientation G}
    {S T' : Finset V} {A A' : Finset G.edgeSet} (hdisj : Disjoint S T')
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hA' : ∀ e ∈ A', o.src e ∈ T' ∧ o.dst e ∈ T')
    {v : V} {p : (activeEdgeGraph G (A ∪ A')).Walk v v} (hv : v ∈ S) (hp : p ≠ Walk.nil) :
    liftActiveLeftWalk hdisj hA hA' p hv ≠ Walk.nil := by
  cases p with
  | nil => exact absurd rfl hp
  | cons hadj q => intro h; cases h

private lemma no_cycle_through_left [DecidableEq G.edgeSet] {o : EdgeOrientation G}
    {S T' : Finset V} {A A' : Finset G.edgeSet} (hdisj : Disjoint S T')
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hA' : ∀ e ∈ A', o.src e ∈ T' ∧ o.dst e ∈ T')
    (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    {v : V} (hv : v ∈ S) (c : (activeEdgeGraph G (A ∪ A')).Walk v v) (hc : c.IsCycle) :
    False := by
  let cS := liftActiveLeftWalk hdisj hA hA' c hv
  have hcS_edges : cS.edges.Nodup :=
    List.Nodup.of_map _ ((liftActiveLeftWalk_edges hdisj hA hA' c hv).symm ▸ hc.edges_nodup)
  have hcS_ne : cS ≠ Walk.nil :=
    liftActiveLeftWalk_ne_nil hdisj hA hA' hv hc.ne_nil
  have hcS_supp : cS.support.tail.Nodup :=
    List.Nodup.of_map _
      ((liftActiveLeftWalk_support_tail hdisj hA hA' c hv).symm ▸ hc.support_nodup)
  exact hTS.isAcyclic cS ⟨⟨⟨hcS_edges⟩, hcS_ne⟩, hcS_supp⟩

/-- Two vertex-disjoint active trees `(Ts, As)` and `(Tt, At)` form an acyclic active graph
`activeEdgeGraph G (As ∪ At)`. -/
theorem activeEdgeGraph_isAcyclic_of_twoTrees [DecidableEq G.edgeSet] (o : EdgeOrientation G)
    (Ts Tt : Finset V) (hdisj : Disjoint Ts Tt) (As At : Finset G.edgeSet)
    (hAs : ∀ e ∈ As, o.src e ∈ Ts ∧ o.dst e ∈ Ts)
    (hAt : ∀ e ∈ At, o.src e ∈ Tt ∧ o.dst e ∈ Tt)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree) :
    (activeEdgeGraph G (As ∪ At)).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ u _ hadj q =>
    obtain ⟨e, heU, he_mk⟩ := (activeEdgeGraph_adj G (As ∪ At)).mp hadj
    rcases Finset.mem_union.mp heU with heAs | heAt
    · have hv : v ∈ Ts := by
        rcases (eq_endpoints_iff o e).mp he_mk with ⟨ht, _⟩ | ⟨_, hh⟩
        · exact ht ▸ (hAs e heAs).1
        · exact hh ▸ (hAs e heAs).2
      exact no_cycle_through_left hdisj hAs hAt hTs hv (Walk.cons hadj q) hc
    · have hv : v ∈ Tt := by
        rcases (eq_endpoints_iff o e).mp he_mk with ⟨ht, _⟩ | ⟨_, hh⟩
        · exact ht ▸ (hAt e heAt).1
        · exact hh ▸ (hAt e heAt).2
      let c' : (activeEdgeGraph G (At ∪ As)).Walk v v :=
        (Walk.cons hadj q).transfer (activeEdgeGraph G (At ∪ As))
          fun _ he ↦ Finset.union_comm As At ▸ Walk.edges_subset_edgeSet _ he
      have hc' : c'.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · rw [Walk.edges_transfer]; exact hc.edges_nodup
        · intro hnil
          have hlen := congrArg Walk.length hnil
          rw [Walk.length_transfer, Walk.length_cons, Walk.length_nil] at hlen
          exact Nat.succ_ne_zero _ hlen
        · rw [Walk.support_transfer]; exact hc.support_nodup
      exact no_cycle_through_left hdisj.symm hAt hAs hTt hv c' hc'

private lemma walk_concat_reverse_inj {a c u₁ u₂ : V}
    {p₁ : G.Walk a u₁} {h₁ : G.Adj u₁ c} {p₂ : G.Walk a u₂} {h₂ : G.Adj u₂ c}
    (heq : p₁.concat h₁ = p₂.concat h₂) : u₁ = u₂ := by
  have hrev := congrArg Walk.reverse heq
  rw [Walk.concat_eq_append, Walk.concat_eq_append,
    Walk.reverse_append, Walk.reverse_append] at hrev
  have hcons : Walk.cons h₁.symm p₁.reverse = Walk.cons h₂.symm p₂.reverse := by
    simpa only [Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append, Walk.cons_append] using hrev
  exact (Walk.cons.inj hcons).1

private lemma frontier_join_unique_target_left [Finite V] [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {z : V} (hz : z ∉ Ts ∪ Tt) {u₁ u₂ : V} (hu₁ : u₁ ∈ Ts) (hu₂ : u₂ ∈ Ts)
    {e₁ e₂ : G.edgeSet} (he₁ : e₁.1 = s(u₁, z)) (he₂ : e₂.1 = s(u₂, z))
    (hj₁ : twoTreesJoinVal o w s t Ts Tt e₁ = twoTreesNextJoin o w s t Ts Tt (As ∪ At))
    (hj₂ : twoTreesJoinVal o w s t Ts Tt e₂ = twoTreesNextJoin o w s t Ts Tt (As ∪ At)) :
    u₁ = u₂ ∧ e₁ = e₂ := by
  have hwn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  have hadj₁ : G.Adj u₁ z := by rw [← G.mem_edgeSet, ← he₁]; exact e₁.2
  have hadj₂ : G.Adj u₂ z := by rw [← G.mem_edgeSet, ← he₂]; exact e₂.2
  have hMs₁ := (MsNext_le_add_and_eq_iff hG o hstate hu₁ hz he₁).2.mpr hj₁
  have hMs₂ := (MsNext_le_add_and_eq_iff hG o hstate hu₂ hz he₂).2.mpr hj₂
  have hMs_le := (MsNext_le_weightedDist_of_notMem hG o hw hstate hz).1
  have htri : G.weightedDist w s z ≤ G.weightedDist w s u₁ + w u₁ z := by
    have h1 := G.weightedDist_triangle hG hwn s u₁ z
    have h2 := G.weightedDist_adj_le hwn hadj₁
    linarith
  have hdz : G.weightedDist w s z =
      (∑ x ∈ Ts, G.weightedDist w s x + (twoTreesNextJoin o w s t Ts Tt (As ∪ At))⁻¹) /
        (Ts.card : ℝ) := by
    linarith
  obtain ⟨p₁, hp₁, hp₁w⟩ := exists_shortestPath_finite hG hw s u₁
  obtain ⟨p₂, hp₂, hp₂w⟩ := exists_shortestPath_finite hG hw s u₂
  have hp₁_sub := (unique_shortestPath_subpath_mem_tree hw huniq hstate.hsSPT hu₁ hp₁ hp₁w).1
  have hp₂_sub := (unique_shortestPath_subpath_mem_tree hw huniq hstate.hsSPT hu₂ hp₂ hp₂w).1
  have hz_s : z ∉ Ts := fun h ↦ hz (Finset.mem_union_left Tt h)
  have hz₁ : z ∉ p₁.support := fun h ↦ hz_s (hp₁_sub z h)
  have hz₂ : z ∉ p₂.support := fun h ↦ hz_s (hp₂_sub z h)
  have hq₁_path : (p₁.concat hadj₁).IsPath := hp₁.concat hz₁ hadj₁
  have hq₂_path : (p₂.concat hadj₂).IsPath := hp₂.concat hz₂ hadj₂
  have hq₁_w : (p₁.concat hadj₁).weight w = G.weightedDist w s z := by
    rw [Walk.weight_concat, hp₁w, hMs₁, hdz]
  have hq₂_w : (p₂.concat hadj₂).weight w = G.weightedDist w s z := by
    rw [Walk.weight_concat, hp₂w, hMs₂, hdz]
  obtain ⟨_, _, huniq_z⟩ := (hasUniqueShortestPaths_iff.mp huniq).1 z
  have hpeq : p₁.concat hadj₁ = p₂.concat hadj₂ :=
    (huniq_z _ ⟨hq₁_path, hq₁_w⟩).trans (huniq_z _ ⟨hq₂_path, hq₂_w⟩).symm
  have hu_eq : u₁ = u₂ := walk_concat_reverse_inj hpeq
  refine ⟨hu_eq, Subtype.ext ?_⟩
  rw [he₁, he₂, hu_eq]

private lemma frontier_join_unique_target_right [Finite V] [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {z : V} (hz : z ∉ Ts ∪ Tt) {u₁ u₂ : V} (hu₁ : u₁ ∈ Tt) (hu₂ : u₂ ∈ Tt)
    {e₁ e₂ : G.edgeSet} (he₁ : e₁.1 = s(u₁, z)) (he₂ : e₂.1 = s(u₂, z))
    (hj₁ : twoTreesJoinVal o w s t Ts Tt e₁ = twoTreesNextJoin o w s t Ts Tt (As ∪ At))
    (hj₂ : twoTreesJoinVal o w s t Ts Tt e₂ = twoTreesNextJoin o w s t Ts Tt (As ∪ At)) :
    u₁ = u₂ ∧ e₁ = e₂ := by
  have hwn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  have hadj₁ : G.Adj u₁ z := by rw [← G.mem_edgeSet, ← he₁]; exact e₁.2
  have hadj₂ : G.Adj u₂ z := by rw [← G.mem_edgeSet, ← he₂]; exact e₂.2
  have hMt₁ := (MtNext_le_add_and_eq_iff hG o hw hstate hu₁ hz he₁).2.mpr hj₁
  have hMt₂ := (MtNext_le_add_and_eq_iff hG o hw hstate hu₂ hz he₂).2.mpr hj₂
  have hMt_le := (MtNext_le_weightedDist_of_notMem hG o hw hstate hz).1
  have htri : G.weightedDist w t z ≤ G.weightedDist w t u₁ + w u₁ z := by
    have h1 := G.weightedDist_triangle hG hwn t u₁ z
    have h2 := G.weightedDist_adj_le hwn hadj₁
    linarith
  have hdz : G.weightedDist w t z =
      (∑ y ∈ Tt, G.weightedDist w t y + (twoTreesNextJoin o w s t Ts Tt (As ∪ At))⁻¹) /
        (Tt.card : ℝ) := by
    linarith
  obtain ⟨p₁, hp₁, hp₁w⟩ := exists_shortestPath_finite hG hw t u₁
  obtain ⟨p₂, hp₂, hp₂w⟩ := exists_shortestPath_finite hG hw t u₂
  have hp₁_sub :=
    (unique_shortestPath_subpath_mem_tree hw huniq.symm hstate.htSPT hu₁ hp₁ hp₁w).1
  have hp₂_sub :=
    (unique_shortestPath_subpath_mem_tree hw huniq.symm hstate.htSPT hu₂ hp₂ hp₂w).1
  have hz_t : z ∉ Tt := fun h ↦ hz (Finset.mem_union_right Ts h)
  have hz₁ : z ∉ p₁.support := fun h ↦ hz_t (hp₁_sub z h)
  have hz₂ : z ∉ p₂.support := fun h ↦ hz_t (hp₂_sub z h)
  have hq₁_path : (p₁.concat hadj₁).IsPath := hp₁.concat hz₁ hadj₁
  have hq₂_path : (p₂.concat hadj₂).IsPath := hp₂.concat hz₂ hadj₂
  have hq₁_w : (p₁.concat hadj₁).weight w = G.weightedDist w t z := by
    rw [Walk.weight_concat, hp₁w, hMt₁, hdz]
  have hq₂_w : (p₂.concat hadj₂).weight w = G.weightedDist w t z := by
    rw [Walk.weight_concat, hp₂w, hMt₂, hdz]
  obtain ⟨_, _, huniq_z⟩ := (hasUniqueShortestPaths_iff.mp huniq).2 z
  have hpeq : p₁.concat hadj₁ = p₂.concat hadj₂ :=
    (huniq_z _ ⟨hq₁_path, hq₁_w⟩).trans (huniq_z _ ⟨hq₂_path, hq₂_w⟩).symm
  have hu_eq : u₁ = u₂ := walk_concat_reverse_inj hpeq
  refine ⟨hu_eq, Subtype.ext ?_⟩
  rw [he₁, he₂, hu_eq]

/-- Remark ("No cycles", `main-ArXiv.tex:1012-1013`): under `TwoTreeInv` and Assumption A1
(`HasUniqueShortestPaths`), (i) inactive edges with both endpoints in `Ts`, both in `Tt`, or
both outside `Ts ∪ Tt` have zero joining time (while `0 < twoTreesNextJoin`), (ii) no two
distinct frontier edges to the same outside vertex `z ∉ Ts ∪ Tt` can simultaneously achieve the
maximal joining time on either the `s`-side or the `t`-side, and (iii) the active edge subgraph
`activeEdgeGraph G (As ∪ At)` is acyclic. -/
theorem twoTrees_no_cycles [Fintype V] [DecidableEq V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    (0 < twoTreesNextJoin o w s t Ts Tt (As ∪ At) ∧
      ∀ e : G.edgeSet, e ∉ As ∪ At →
        ((o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
          (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)) →
        twoTreesJoinVal o w s t Ts Tt e = 0 ∧
        larsJoinTime o w s t (As ∪ At)
          (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
            hstate.hsSPT.root_mem hstate.htSPT.root_mem)
          (lamMax : WithTop ℝ) e = 0) ∧
    (∀ {z : V}, z ∉ Ts ∪ Tt →
      (∀ {u₁ u₂ : V} {e₁ e₂ : G.edgeSet}, u₁ ∈ Ts → u₂ ∈ Ts →
        e₁.1 = s(u₁, z) → e₂.1 = s(u₂, z) →
        twoTreesJoinVal o w s t Ts Tt e₁ = twoTreesNextJoin o w s t Ts Tt (As ∪ At) →
        twoTreesJoinVal o w s t Ts Tt e₂ = twoTreesNextJoin o w s t Ts Tt (As ∪ At) →
        u₁ = u₂ ∧ e₁ = e₂) ∧
      (∀ {u₁ u₂ : V} {e₁ e₂ : G.edgeSet}, u₁ ∈ Tt → u₂ ∈ Tt →
        e₁.1 = s(u₁, z) → e₂.1 = s(u₂, z) →
        twoTreesJoinVal o w s t Ts Tt e₁ = twoTreesNextJoin o w s t Ts Tt (As ∪ At) →
        twoTreesJoinVal o w s t Ts Tt e₂ = twoTreesNextJoin o w s t Ts Tt (As ∪ At) →
        u₁ = u₂ ∧ e₁ = e₂)) ∧
    (activeEdgeGraph G (As ∪ At)).IsAcyclic := by
  refine ⟨⟨twoTreesNextJoin_pos hG o hstate, fun e he hsame ↦ ?_⟩, ?_, ?_⟩
  · have h0 := twoTreesJoinVal_eq_zero_of_same_or_omega (s := s) (t := t) o w hstate.hdisj hsame
    exact ⟨h0, (twoTrees_larsJoinTime_eq_twoTreesJoinVal o hw hstate e).trans h0⟩
  · intro z hz
    exact ⟨fun hu₁ hu₂ he₁ he₂ hj₁ hj₂ ↦
        frontier_join_unique_target_left hG o hw huniq hstate hz hu₁ hu₂ he₁ he₂ hj₁ hj₂,
      fun hu₁ hu₂ he₁ he₂ hj₁ hj₂ ↦
        frontier_join_unique_target_right hG o hw huniq hstate hz hu₁ hu₂ he₁ he₂ hj₁ hj₂⟩
  · exact activeEdgeGraph_isAcyclic_of_twoTrees o Ts Tt hstate.hdisj As At
      (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
      hstate.hsSPT.isTree hstate.htSPT.isTree

end AcyclicityAndNoCycles

section MainTheorems

variable {V : Type*} {G : SimpleGraph V}

private lemma twoTreeInv_exists_unique_minimizer_of_le [Fintype V] [DecidableEq V]
    [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {lam : ℝ} (h0 : 0 < lam) :
    ∀ (n : ℕ) {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ},
      TwoTreeInv G w s t Ts Tt As At lamMax →
      Fintype.card V - (Ts.card + Tt.card) ≤ n →
      lam ≤ lamMax →
      ∃ β : G.edgeSet → ℝ, IsLassoMinimizer o w s t lam β ∧
        ∀ β' : G.edgeSet → ℝ, IsLassoMinimizer o w s t lam β' → β' = β := by
  intro n
  induction n with
  | zero =>
    intro Ts Tt As At lamMax hstate hcard hle
    by_cases hgt : twoTreesNextJoin o w s t Ts Tt (As ∪ At) < lam
    · let A := As ∪ At
      let sgn := twoTreesSign o Ts Tt As At A hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem
      exact ⟨larsBeta o w s t A sgn lam,
        (isLassoMinimizer_iff_isLassoKKT h0.le).mpr
          (twoTrees_kkt_on_Icc hG o hw huniq hstate hgt.le hle),
        twoTrees_unique_on_Ioc hG o hw huniq hstate hgt hle⟩
    · push Not at hgt
      rcases twoTreeInv_step hG o hw huniq hstate with
        ⟨_, Ts', Tt', _, _, hinv', _, _, _, _, hcard_lt, _, _, _, _⟩ |
        ⟨_, Ts', Tt', As', At', eStar, uStar, vStar, hpost, _, _, _, _, _, _, _⟩
      · exfalso
        have hle_univ : Ts'.card + Tt'.card ≤ Fintype.card V := by
          rw [← Finset.card_union_of_disjoint hinv'.hdisj]
          exact Finset.card_le_univ (Ts' ∪ Tt')
        omega
      · let A' := insert eStar (As' ∪ At')
        let sgn' := postConnSign o Ts' Tt' As' At' eStar uStar vStar hpost.hsSPT.isTree
          hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
        exact ⟨larsBeta o w s t A' sgn' lam,
          (isLassoMinimizer_iff_isLassoKKT h0.le).mpr
            (postConn_kkt_on_Icc hG o hw huniq hpost h0 hgt),
          postConn_unique_on_Ioc hG o hw huniq hpost h0 hgt⟩
  | succ n ih =>
    intro Ts Tt As At lamMax hstate hcard hle
    by_cases hgt : twoTreesNextJoin o w s t Ts Tt (As ∪ At) < lam
    · let A := As ∪ At
      let sgn := twoTreesSign o Ts Tt As At A hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem
      exact ⟨larsBeta o w s t A sgn lam,
        (isLassoMinimizer_iff_isLassoKKT h0.le).mpr
          (twoTrees_kkt_on_Icc hG o hw huniq hstate hgt.le hle),
        twoTrees_unique_on_Ioc hG o hw huniq hstate hgt hle⟩
    · push Not at hgt
      rcases twoTreeInv_step hG o hw huniq hstate with
        ⟨_, Ts', Tt', As', At', hinv', _, _, _, _, hcard_lt, _, _, _, _⟩ |
        ⟨_, Ts', Tt', As', At', eStar, uStar, vStar, hpost, _, _, _, _, _, _, _⟩
      · have hle_univ : Ts'.card + Tt'.card ≤ Fintype.card V := by
          rw [← Finset.card_union_of_disjoint hinv'.hdisj]
          exact Finset.card_le_univ (Ts' ∪ Tt')
        exact ih hinv' (by omega) hgt
      · let A' := insert eStar (As' ∪ At')
        let sgn' := postConnSign o Ts' Tt' As' At' eStar uStar vStar hpost.hsSPT.isTree
          hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
        exact ⟨larsBeta o w s t A' sgn' lam,
          (isLassoMinimizer_iff_isLassoKKT h0.le).mpr
            (postConn_kkt_on_Icc hG o hw huniq hpost h0 hgt),
          postConn_unique_on_Ioc hG o hw huniq hpost h0 hgt⟩

/-- Lemma 3.2 (`apdx:proof-lemma-3.2`, `main-ArXiv.tex:656-658`): under Assumption A1
(`HasUniqueShortestPaths G w s t`), the shortest-path Lasso problem admits a unique global
minimizer for every `λ > 0`. -/
theorem lasso_unique_of_hasUniqueShortestPaths [Fintype V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} (huniq : HasUniqueShortestPaths G w s t) {lam : ℝ} (hlam : 0 < lam) :
    ∃! β : G.edgeSet → ℝ, IsLassoMinimizer o w s t lam β := by
  classical
  by_cases hst : s = t
  · subst hst
    exact ⟨0, (isLassoMinimizer_unique_zero_of_eq o w s hlam 0).mpr rfl,
      fun β' hβ' ↦ (isLassoMinimizer_unique_zero_of_eq o w s hlam β').mp hβ'⟩
  · by_cases hgt : stepZeroFirstBreak o w s t < lam
    · exact ⟨0,
        (isLassoMinimizer_iff_isLassoKKT hlam.le).mpr (stepZero_isLassoKKT o w s t hgt.le),
        stepZero_unique_of_gt o w s t hgt⟩
    · push Not at hgt
      have hstate0 := stepZero_twoTreeInv hG o hw hst
      obtain ⟨β, hmin, huniq_β⟩ := twoTreeInv_exists_unique_minimizer_of_le hG o hw huniq hlam
        (Fintype.card V - (({s} : Finset V).card + ({t} : Finset V).card)) hstate0 le_rfl
        (by linarith)
      exact ⟨β, hmin, huniq_β⟩

private lemma singleton_eq_dijkstraVisited [Fintype V] (hG : G.Connected) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (r : V) :
    ({r} : Finset V) = dijkstraVisited G w r ({r} : Finset V).card := by
  refine finset_eq_dijkstraVisited_of_strictSep hG hw r {r} fun a ha b hb ↦ ?_
  rw [Finset.mem_singleton.mp ha, G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) r]
  obtain ⟨p, _, hpw⟩ := exists_shortestPath_finite hG hw r b
  have hne : r ≠ b := fun h ↦ hb (Finset.mem_singleton.mpr h.symm)
  rw [← hpw]
  exact Walk.weight_pos_of_ne (fun _ _ h ↦ hw.pos h) hne p

private lemma lars_dijkstra_from_state [Fintype V] [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} (huniq : HasUniqueShortestPaths G w s t) :
    ∀ (n : ℕ) {Ts₀ Tt₀ : Finset V} {As₀ At₀ : Finset G.edgeSet} {lamMax₀ : ℝ},
      TwoTreeInv G w s t Ts₀ Tt₀ As₀ At₀ lamMax₀ →
      Ts₀ = dijkstraVisited G w s Ts₀.card →
      Tt₀ = dijkstraVisited G w t Tt₀.card →
      Fintype.card V - (Ts₀.card + Tt₀.card) ≤ n →
      ∃ (K : ℕ) (Ts Tt : ℕ → Finset V) (As At : ℕ → Finset G.edgeSet) (lamMax : ℕ → ℝ)
        (TsConn TtConn : Finset V) (AsConn AtConn : Finset G.edgeSet) (eStar : G.edgeSet)
        (uStar vStar : V) (MsConn MtConn lamConn : ℝ),
        Ts 0 = Ts₀ ∧ Tt 0 = Tt₀ ∧ As 0 = As₀ ∧ At 0 = At₀ ∧ lamMax 0 = lamMax₀ ∧
        (∀ j ≤ K,
          TwoTreeInv G w s t (Ts j) (Tt j) (As j) (At j) (lamMax j) ∧
          Ts j = dijkstraVisited G w s (Ts j).card ∧
          Tt j = dijkstraVisited G w t (Tt j).card) ∧
        (∀ j < K,
          lamMax (j + 1) = twoTreesNextJoin o w s t (Ts j) (Tt j) (As j ∪ At j) ∧
          Ts j ⊆ Ts (j + 1) ∧ Tt j ⊆ Tt (j + 1) ∧ As j ⊆ As (j + 1) ∧ At j ⊆ At (j + 1) ∧
          (Ts j).card + (Tt j).card < (Ts (j + 1)).card + (Tt (j + 1)).card) ∧
        lamConn = twoTreesNextJoin o w s t (Ts K) (Tt K) (As K ∪ At K) ∧
        PostConnInv G w s t TsConn TtConn AsConn AtConn eStar uStar vStar
          lamConn MsConn MtConn ∧
        eStar ∉ AsConn ∪ AtConn ∧
        Ts K ⊆ TsConn ∧ Tt K ⊆ TtConn ∧ As K ⊆ AsConn ∧ At K ⊆ AtConn ∧
        MsConn + MtConn = G.weightedDist w s t := by
  intro n
  induction n with
  | zero =>
    intro Ts₀ Tt₀ As₀ At₀ lamMax₀ hstate hds₀ hdt₀ hcard
    rcases twoTreeInv_step hG o hw huniq hstate with
      ⟨_, Ts', Tt', _, _, hinv', _, _, _, _, hcard_lt, _, _, _, _⟩ |
      ⟨heq_d, Ts', Tt', As', At', eStar, uStar, vStar, hpost, heStar_not, hsub_s, hsub_t,
        hsub_as, hsub_at, _, _⟩
    · exfalso
      have hle_univ : Ts'.card + Tt'.card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hinv'.hdisj]
        exact Finset.card_le_univ (Ts' ∪ Tt')
      omega
    · refine ⟨0, fun _ ↦ Ts₀, fun _ ↦ Tt₀, fun _ ↦ As₀, fun _ ↦ At₀, fun _ ↦ lamMax₀,
        Ts', Tt', As', At', eStar, uStar, vStar, _, _,
        twoTreesNextJoin o w s t Ts₀ Tt₀ (As₀ ∪ At₀), rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
        hpost, heStar_not, hsub_s, hsub_t, hsub_as, hsub_at, heq_d⟩
      · intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; exact ⟨hstate, hds₀, hdt₀⟩
      · intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro Ts₀ Tt₀ As₀ At₀ lamMax₀ hstate hds₀ hdt₀ hcard
    rcases twoTreeInv_step hG o hw huniq hstate with
      ⟨_, Ts', Tt', As', At', hinv', hsub_s, hsub_t, hsub_as, hsub_at, hcard_lt, _, _,
        hds', hdt'⟩ |
      ⟨heq_d, Ts', Tt', As', At', eStar, uStar, vStar, hpost, heStar_not, hsub_s, hsub_t,
        hsub_as, hsub_at, _, _⟩
    · have hle_univ : Ts'.card + Tt'.card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hinv'.hdisj]
        exact Finset.card_le_univ (Ts' ∪ Tt')
      obtain ⟨K, Ts, Tt, As, At, lamMax, TsConn, TtConn, AsConn, AtConn, eStar, uStar, vStar,
          MsConn, MtConn, lamConn, hTs0, hTt0, hAs0, hAt0, hlam0, hinv_all, hstep_all, hlamc,
          hpost, henot, hcs, hct, hcas, hcat, hMd⟩ :=
        ih hinv' hds' hdt' (by omega)
      refine ⟨K + 1,
        fun | 0 => Ts₀ | j + 1 => Ts j,
        fun | 0 => Tt₀ | j + 1 => Tt j,
        fun | 0 => As₀ | j + 1 => As j,
        fun | 0 => At₀ | j + 1 => At j,
        fun | 0 => lamMax₀ | j + 1 => lamMax j,
        TsConn, TtConn, AsConn, AtConn, eStar, uStar, vStar, MsConn, MtConn, lamConn,
        rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, hpost, henot, hcs, hct, hcas, hcat, hMd⟩
      · intro j hj
        cases j with
        | zero => exact ⟨hstate, hds₀, hdt₀⟩
        | succ k => exact hinv_all k (Nat.succ_le_succ_iff.mp hj)
      · intro j hj
        cases j with
        | zero =>
          dsimp only
          rw [hlam0, hTs0, hTt0, hAs0, hAt0]
          exact ⟨rfl, hsub_s, hsub_t, hsub_as, hsub_at, hcard_lt⟩
        | succ k => exact hstep_all k (Nat.succ_lt_succ_iff.mp hj)
      · exact hlamc
    · refine ⟨0, fun _ ↦ Ts₀, fun _ ↦ Tt₀, fun _ ↦ As₀, fun _ ↦ At₀, fun _ ↦ lamMax₀,
        Ts', Tt', As', At', eStar, uStar, vStar, _, _,
        twoTreesNextJoin o w s t Ts₀ Tt₀ (As₀ ∪ At₀), rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
        hpost, heStar_not, hsub_s, hsub_t, hsub_as, hsub_at, heq_d⟩
      · intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; exact ⟨hstate, hds₀, hdt₀⟩
      · intro j hj; exact absurd hj (Nat.not_lt_zero j)

/-- Section 5 (`sec:relation`, `main-ArXiv.tex:925-1219`): for `s ≠ t` under Assumption A1
(`HasUniqueShortestPaths`), the LARS regularization path generates a finite decreasing sequence
of breakpoints `lam 1 > lam 2 > ... > lam (K + 1) > 0` and nested vertex-disjoint shortest-path
trees `(Ts j, As j)` and `(Tt j, At j)` coinciding with the visited sets of Dijkstra's
algorithm from `s` and `t`, with zero active-edge crossing at every step, culminating in a
merged spanning tree `(TsConn ∪ TtConn, insert eStar (AsConn ∪ AtConn))` where all joining
and crossing times vanish (`larsNextBreak = 0`), unique Lasso optimality holds on every
piecewise-linear interval `(lam (j + 1), lam j]` and `(0, lam (K + 1)]`, and the `λ → 0⁺`
limit recovers `W x^{(p)}` for the unique shortest path `p` from `s` to `t`. -/
theorem lars_dijkstra_correspondence [Fintype V] [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} (huniq : HasUniqueShortestPaths G w s t) (hst : s ≠ t) :
    ∃ (K : ℕ) (Ts Tt : ℕ → Finset V) (As At : ℕ → Finset G.edgeSet) (lam : ℕ → ℝ)
      (TsConn TtConn : Finset V) (AsConn AtConn : Finset G.edgeSet) (eStar : G.edgeSet)
      (uStar vStar : V) (MsConn MtConn : ℝ),
      Ts 0 = {s} ∧ Tt 0 = {t} ∧ As 0 = ∅ ∧ At 0 = ∅ ∧
      Ts 0 = dijkstraVisited G w s (Ts 0).card ∧
      Tt 0 = dijkstraVisited G w t (Tt 0).card ∧
      0 < lam 1 ∧ lam 1 = stepZeroFirstBreak o w s t ∧
      larsNextBreak o w s t ∅ (fun _ ↦ 0) ⊤ = lam 1 ∧
      (∀ l : ℝ, lam 1 < l →
        IsLassoMinimizer o w s t l 0 ∧
        ∀ β' : G.edgeSet → ℝ, IsLassoMinimizer o w s t l β' → β' = 0) ∧
      (∀ j < K,
        Ts j ⊆ Ts (j + 1) ∧ Tt j ⊆ Tt (j + 1) ∧ As j ⊆ As (j + 1) ∧ At j ⊆ At (j + 1) ∧
        (Ts j).card + (Tt j).card < (Ts (j + 1)).card + (Tt (j + 1)).card) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ K →
        ∃ hinv : TwoTreeInv G w s t (Ts j) (Tt j) (As j) (At j) (lam j),
          let A := As j ∪ At j
          let sgn := twoTreesSign o (Ts j) (Tt j) (As j) (At j) A
            hinv.hsSPT.isTree hinv.htSPT.isTree s t hinv.hsSPT.root_mem hinv.htSPT.root_mem
          Ts j = dijkstraVisited G w s (Ts j).card ∧
          Tt j = dijkstraVisited G w t (Tt j).card ∧
          0 < lam (j + 1) ∧ lam (j + 1) < lam j ∧
          lam (j + 1) = twoTreesNextJoin o w s t (Ts j) (Tt j) A ∧
          (activeEdgeGraph G A).IsAcyclic ∧
          larsNextCross o w s t A sgn (lam j : WithTop ℝ) = 0 ∧
          larsNextBreak o w s t A sgn (lam j : WithTop ℝ) = lam (j + 1) ∧
          (∀ l : ℝ, lam (j + 1) < l → l ≤ lam j →
            IsLassoMinimizer o w s t l (larsBeta o w s t A sgn l) ∧
            ∀ β' : G.edgeSet → ℝ, IsLassoMinimizer o w s t l β' →
              β' = larsBeta o w s t A sgn l)) ∧
      ∃ hpost : PostConnInv G w s t TsConn TtConn AsConn AtConn eStar uStar vStar
          (lam (K + 1)) MsConn MtConn,
        let AConn := insert eStar (AsConn ∪ AtConn)
        let sgnConn := postConnSign o TsConn TtConn AsConn AtConn eStar uStar vStar
          hpost.hsSPT.isTree hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
        lam (K + 1) = twoTreesNextJoin o w s t (Ts K) (Tt K) (As K ∪ At K) ∧
        eStar ∉ AsConn ∪ AtConn ∧
        Ts K ⊆ TsConn ∧ Tt K ⊆ TtConn ∧ As K ⊆ AsConn ∧ At K ⊆ AtConn ∧
        MsConn + MtConn = G.weightedDist w s t ∧
        ((activeEdgeGraph G AConn).induce ((TsConn ∪ TtConn : Finset V) : Set V)).IsTree ∧
        (activeEdgeGraph G AConn).IsAcyclic ∧
        larsNextJoin o w s t AConn sgnConn (lam (K + 1) : WithTop ℝ) = 0 ∧
        larsNextCross o w s t AConn sgnConn (lam (K + 1) : WithTop ℝ) = 0 ∧
        larsNextBreak o w s t AConn sgnConn (lam (K + 1) : WithTop ℝ) = 0 ∧
        (∀ l : ℝ, 0 < l → l ≤ lam (K + 1) →
          IsLassoMinimizer o w s t l (larsBeta o w s t AConn sgnConn l) ∧
          ∀ β' : G.edgeSet → ℝ, IsLassoMinimizer o w s t l β' →
            β' = larsBeta o w s t AConn sgnConn l) ∧
        (∀ {p : G.Walk s t}, p.IsPath → p.weight w = G.weightedDist w s t →
          larsBeta o w s t AConn sgnConn 0 =
            (fun e ↦ edgeWeight o w e * walkIncidence o p e) ∧
          Tendsto (fun l ↦ larsBeta o w s t AConn sgnConn l)
            (𝓝[>] (0 : ℝ)) (𝓝 fun e ↦ edgeWeight o w e * walkIncidence o p e)) := by
  have hstate0 := stepZero_twoTreeInv hG o hw hst
  have hds0 := singleton_eq_dijkstraVisited hG hw s
  have hdt0 := singleton_eq_dijkstraVisited hG hw t
  obtain ⟨K, Ts, Tt, As, At, lamMax, TsConn, TtConn, AsConn, AtConn, eStar, uStar, vStar,
      MsConn, MtConn, lamConn, hTs0, hTt0, hAs0, hAt0, _, hinv_all, hstep_all, hlamc, hpost,
      henot, hcs, hct, hcas, hcat, hMd⟩ :=
    lars_dijkstra_from_state hG o hw huniq
      (Fintype.card V - (({s} : Finset V).card + ({t} : Finset V).card)) hstate0 hds0 hdt0 le_rfl
  let lam : ℕ → ℝ := fun j ↦ if j = 0 then 0 else if j ≤ K then lamMax j else lamConn
  have hlam1_eq_join : lam 1 = twoTreesNextJoin o w s t (Ts 0) (Tt 0) (As 0 ∪ At 0) := by
    by_cases hK : K = 0
    · subst hK
      have hif : ¬ (1 ≤ (0 : ℕ)) := by omega
      simp only [lam, Nat.one_ne_zero, ↓reduceIte, hif]
      exact hlamc
    · have h1le : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
      simp only [lam, Nat.one_ne_zero, ↓reduceIte, h1le]
      exact (hstep_all 0 (Nat.pos_of_ne_zero hK)).1
  have hlam1_eq_step0 : lam 1 = stepZeroFirstBreak o w s t := by
    rw [hlam1_eq_join, hTs0, hTt0, hAs0, hAt0, Finset.empty_union,
      stepZeroFirstBreak_eq_joinVal o hw hst]
  have hlamK1 : lam (K + 1) = lamConn := by
    have hnot : ¬ (K + 1 ≤ K) := by omega
    simp only [lam, Nat.add_one_ne_zero, ↓reduceIte, hnot]
  refine ⟨K, Ts, Tt, As, At, lam, TsConn, TtConn, AsConn, AtConn, eStar, uStar, vStar,
    MsConn, MtConn, hTs0, hTt0, hAs0, hAt0, hTs0.symm ▸ hds0, hTt0.symm ▸ hdt0,
    hlam1_eq_step0 ▸ stepZeroFirstBreak_pos hG o hw hst, hlam1_eq_step0,
    (stepZeroFirstBreak_eq_nextBreak o w s t).symm.trans hlam1_eq_step0.symm, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [hlam1_eq_step0] at hl
    exact ⟨(isLassoMinimizer_iff_isLassoKKT
        ((stepZeroFirstBreak_pos hG o hw hst).trans hl).le).mpr (stepZero_isLassoKKT o w s t hl.le),
      stepZero_unique_of_gt o w s t hl⟩
  · intro j hj
    exact (hstep_all j hj).2
  · intro j hj1 hjK
    have hinv_raw := (hinv_all j hjK).1
    have hlamj : lam j = lamMax j := by
      have hj0 : j ≠ 0 := by omega
      simp only [lam, hj0, ↓reduceIte, hjK]
    have hinv : TwoTreeInv G w s t (Ts j) (Tt j) (As j) (At j) (lam j) := hlamj ▸ hinv_raw
    have hlam_next : lam (j + 1) = twoTreesNextJoin o w s t (Ts j) (Tt j) (As j ∪ At j) := by
      have hj0 : j + 1 ≠ 0 := Nat.add_one_ne_zero j
      by_cases hltK : j < K
      · have hle : j + 1 ≤ K := hltK
        simp only [lam, hj0, ↓reduceIte, hle]
        exact (hstep_all j hltK).1
      · have heqK : j = K := by omega
        subst heqK
        rw [hlamK1]
        exact hlamc
    let A := As j ∪ At j
    let sgn := twoTreesSign o (Ts j) (Tt j) (As j) (At j) A
      hinv.hsSPT.isTree hinv.htSPT.isTree s t hinv.hsSPT.root_mem hinv.htSPT.root_mem
    refine ⟨hinv, (hinv_all j hjK).2.1, (hinv_all j hjK).2.2,
      hlam_next ▸ twoTreesNextJoin_pos hG o hinv,
      hlam_next ▸ twoTreesNextJoin_lt_lamMax o hinv, hlam_next,
      activeEdgeGraph_isAcyclic_of_twoTrees o (Ts j) (Tt j) hinv.hdisj (As j) (At j)
        (hinv.hsSPT.src_dst_mem o) (hinv.htSPT.src_dst_mem o)
        hinv.hsSPT.isTree hinv.htSPT.isTree,
      twoTrees_larsNextCross_eq_zero o hw hinv,
      twoTrees_larsNextBreak_eq o hw hinv |>.trans hlam_next.symm, fun l hlo hhi ↦ ?_⟩
    have hlo' : twoTreesNextJoin o w s t (Ts j) (Tt j) A < l := hlam_next ▸ hlo
    have h0' : 0 < l := lt_trans (twoTreesNextJoin_pos hG o hinv) hlo'
    exact ⟨(isLassoMinimizer_iff_isLassoKKT h0'.le).mpr
        (twoTrees_kkt_on_Icc hG o hw huniq hinv hlo'.le hhi),
      twoTrees_unique_on_Ioc hG o hw huniq hinv hlo' hhi⟩
  · have hpost' : PostConnInv G w s t TsConn TtConn AsConn AtConn eStar uStar vStar
        (lam (K + 1)) MsConn MtConn := hlamK1 ▸ hpost
    let AConn := insert eStar (AsConn ∪ AtConn)
    let sgnConn := postConnSign o TsConn TtConn AsConn AtConn eStar uStar vStar
      hpost'.hsSPT.isTree hpost'.htSPT.isTree s t hpost'.hsSPT.root_mem hpost'.htSPT.root_mem
    refine ⟨hpost', hlamK1.trans hlamc, henot, hcs, hct, hcas, hcat, hMd,
      postConn_isTree hw hpost',
      activeEdgeGraph_isAcyclic_of_singleTree o (TsConn ∪ TtConn) AConn
        (hpost'.src_dst_mem o) (postConn_isTree hw hpost'),
      postConn_larsNextJoin_eq_zero o hw hpost',
      postConn_larsNextCross_eq_zero o hw hpost',
      postConn_larsNextBreak_eq_zero o hw hpost', fun l hl0 hlhi ↦ ?_,
      fun {p} hp hpw ↦ ?_⟩
    · exact ⟨(isLassoMinimizer_iff_isLassoKKT hl0.le).mpr
          (postConn_kkt_on_Icc hG o hw huniq hpost' hl0 hlhi),
        postConn_unique_on_Ioc hG o hw huniq hpost' hl0 hlhi⟩
    · refine ⟨postConn_larsA_eq_shortestPath o hw huniq hpost' hp hpw, ?_⟩
      let βMin : ℝ → G.edgeSet → ℝ := fun l ↦
        if hl : 0 < l then Classical.choose (exists_isLassoMinimizer o w s t hl) else 0
      have hβMin : ∀ l : ℝ, 0 < l → IsLassoMinimizer o w s t l (βMin l) := fun l hl ↦ by
        simp only [βMin, dite_eq_left hl]
        exact Classical.choose_spec (exists_isLassoMinimizer o w s t hl)
      have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ),
          βMin l = larsBeta o w s t AConn sgnConn l := by
        filter_upwards [Ioo_mem_nhdsGT hpost'.hlam_pos] with l ⟨hl0, hl_lt⟩
        exact postConn_unique_on_Ioc hG o hw huniq hpost' hl0 hl_lt.le (βMin l) (hβMin l hl0)
      exact (postConn_tendsto_shortestPath hG o hw huniq hpost' hp hpw hβMin).congr' hev

/-- Section 3.2 (`main-ArXiv.tex:620`): under Assumption A1 (`HasUniqueShortestPaths G w s t`),
as `λ → 0⁺`, any Lasso minimizer trajectory `β(λ)` converges to `W x^{(p)}` for the unique
shortest path `p` from `s` to `t` (covering both `s = t` and `s ≠ t`). -/
theorem lasso_tendsto_shortestPath [Fintype V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} (huniq : HasUniqueShortestPaths G w s t) {p : G.Walk s t} (hp : p.IsPath)
    (hpw : p.weight w = G.weightedDist w s t) {β : ℝ → G.edgeSet → ℝ}
    (hβ : ∀ lam : ℝ, 0 < lam → IsLassoMinimizer o w s t lam (β lam)) :
    Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 fun e ↦ edgeWeight o w e * walkIncidence o p e) := by
  classical
  by_cases hst : s = t
  · subst hst
    have hnil : p = Walk.nil := by
      have hw0 : p.weight w = 0 :=
        hpw.trans (G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) s)
      cases p with
      | nil => rfl
      | cons hadj q =>
        exfalso
        have hpos : 0 < w _ _ := hw.pos hadj
        have hnn : 0 ≤ q.weight w := q.weight_nonneg (fun _ _ h ↦ hw.nonneg h)
        rw [Walk.weight_cons] at hw0
        linarith
    have hzero_target : (fun e : G.edgeSet ↦ edgeWeight o w e * walkIncidence o p e) = 0 := by
      ext e
      rw [hnil, walkIncidence_nil o]
      simp
    have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (0 : G.edgeSet → ℝ) = β lam := by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact ((isLassoMinimizer_unique_zero_of_eq o w s hlam (β lam)).mp (hβ lam hlam)).symm
    rw [hzero_target]
    exact tendsto_const_nhds.congr' hev
  · obtain ⟨K, Ts, Tt, As, At, lam, TsConn, TtConn, AsConn, AtConn, eStar, uStar, vStar,
        MsConn, MtConn, _, _, _, _, _, _, _, _, _, _, _, _, hpost, _⟩ :=
      lars_dijkstra_correspondence hG o hw huniq hst
    exact postConn_tendsto_shortestPath hG o hw huniq hpost hp hpw hβ

end MainTheorems

end Papers.arxiv_2005_09152
