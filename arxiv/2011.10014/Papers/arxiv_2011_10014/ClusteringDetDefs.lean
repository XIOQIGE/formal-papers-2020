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

public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions & Step Invariants for Lemma 4.3: Weighted Rozhoň–Ghaffari Clustering on `G²`

Defines the local `{0, 1}`-edge-weighted clustering input (`WeightedClusterInput`), vertex
weights `ν(u)`, the deterministic Rozhoň–Ghaffari 1-color-class state machine on `G²`
(`RGNode`, `rgStep`, `rgRunPhase`, `rgRunAll`), and the core structural invariant `RGInvariant`
with its step-preservation theorem `rgStep_inv`.

## Main definitions

* `Papers.arxiv_2011_10014.WeightedClusterInput`, `mkWeightedClusterInput`, `nodeWeightOf`:
  local `{0, 1}` edge weight inputs and induced node weights `ν(u)`.
* `Papers.arxiv_2011_10014.RGNode`, `rgInitNode`, `rgStartPhase`, `rgStep`, `rgRunPhase`,
  `rgRunAll`: pure deterministic state machine matching the `CONGEST` protocol round-for-round.
* `Papers.arxiv_2011_10014.RGInvariant`: structural invariant capturing cluster/tree soundness,
  strict-monotone Steiner-tree levels, symmetric sorted `edgeTrees`, and prefix bit separation.

## Main results

* `Papers.arxiv_2011_10014.sum_nodeWeightOf_eq_two_mul_totalEdgeWeight` and
  `Papers.arxiv_2011_10014.unclustered_edgeWeight_le_sum_dead_nodeWeight`: handshaking identity
  `∑ ν(u) = 2 W` and dead-vertex upper bound on unclustered edge weight.
* `Papers.arxiv_2011_10014.rgStep_inv`: preservation of `RGInvariant` across each step.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Local `{0, 1}` Edge Weights and Induced Vertex Weights -/

/-- Local input at each vertex `u` for a `{0, 1}`-weighted deterministic clustering protocol:
unique `O(log n)`-bit identifier and `{0, 1}` weight indicators on incident ports. -/
@[ext] structure WeightedClusterInput where
  /-- Unique `O(log n)`-bit node identifier. -/
  uid : ℕ
  /-- Local `{0, 1}` edge weight indicator on each incident port `p < deg(u)`. -/
  edgeWeight : ℕ → Bool

/-- Canonical `WeightedClusterInput` constructed from unique IDs `uid` and `{0, 1}` edge weights
`w : Sym2 V → ℝ` (`edgeWeight p = true` iff `w s(u, nb(p)) = 1`). -/
@[expose] noncomputable def mkWeightedClusterInput {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (uid : V → ℕ) (w : Sym2 V → ℝ) (u : V) :
    WeightedClusterInput := by
  classical
  exact
    { uid := uid u
      edgeWeight := fun p ↦
        if hp : p < G.degree u then
          decide (w s(u, ((N.port u).symm ⟨p, hp⟩).1) = 1)
        else false }

/-- Projection of `uid` from `mkWeightedClusterInput`. -/
theorem mkWeightedClusterInput_uid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (w : Sym2 V → ℝ) (u : V) :
    (mkWeightedClusterInput N uid w u).uid = uid u := rfl

/-- Projection of `edgeWeight` from `mkWeightedClusterInput`. -/
theorem mkWeightedClusterInput_edgeWeight {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (w : Sym2 V → ℝ) (u : V) (p : ℕ) :
    (mkWeightedClusterInput N uid w u).edgeWeight p =
      if hp : p < G.degree u then
        @decide (w s(u, ((N.port u).symm ⟨p, hp⟩).1) = 1) (Classical.propDecidable _)
      else false := rfl

/-- Local node weight `ν(u) = #{p < deg | edgeWeight p = true}`. -/
@[expose] def nodeWeightOf (deg : ℕ) (edgeWeight : ℕ → Bool) : ℕ :=
  (List.range deg).countP edgeWeight

theorem nodeWeightOf_le (deg : ℕ) (ew : ℕ → Bool) : nodeWeightOf deg ew ≤ deg := by
  dsimp only [nodeWeightOf]
  exact (List.countP_le_length).trans (by simp)

theorem nodeWeightOf_eq_card_fin (deg : ℕ) (ew : ℕ → Bool) :
    nodeWeightOf deg ew = (Finset.univ.filter fun p : Fin deg ↦ ew p.val = true).card := by
  dsimp only [nodeWeightOf]
  have hmap : (List.finRange deg).map Fin.val = List.range deg := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [← hmap, List.countP_map]
  change ((List.finRange deg).countP fun p ↦ ew p.val) = _
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange deg).filter fun p ↦ ew p.val).Nodup :=
    (List.nodup_finRange deg).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext p
  simp

private def weightOneGraph {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ w s(u, v) = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

private theorem nodeWeightOf_mkWeighted_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (uid : V → ℕ) (w : Sym2 V → ℝ)
    [DecidableRel (weightOneGraph G w).Adj] (u : V) :
    nodeWeightOf (G.degree u) (mkWeightedClusterInput N uid w u).edgeWeight =
      (weightOneGraph G w).degree u := by
  classical
  rw [nodeWeightOf_eq_card_fin]
  have hcard_eq :
      (Finset.univ.filter fun p : Fin (G.degree u) ↦
        (mkWeightedClusterInput N uid w u).edgeWeight p.val = true).card =
      ((weightOneGraph G w).neighborFinset u).card := by
    refine Finset.card_bij (fun p _ ↦ ((N.port u).symm p).1) ?_ ?_ ?_
    · intro p hp
      have hmem := (Finset.mem_filter.1 hp).2
      dsimp only [mkWeightedClusterInput] at hmem
      rw [dite_eq_left p.isLt, decide_eq_true_eq] at hmem
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨((N.port u).symm p).2, hmem⟩
    · intro p₁ _ p₂ _ heq
      exact (N.port u).symm.injective (Subtype.ext heq)
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      refine ⟨N.port u ⟨v, hv.1⟩, ?_, by simp⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      dsimp only [mkWeightedClusterInput]
      rw [dite_eq_left (N.port u ⟨v, hv.1⟩).isLt, decide_eq_true_eq]
      simpa using hv.2
  exact hcard_eq

private theorem totalEdgeWeight_eq_card_weightOne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} [DecidableRel (weightOneGraph G w).Adj]
    (hw01 : ∀ e ∈ G.edgeFinset, w e = 0 ∨ w e = 1) :
    totalEdgeWeight G w = ((weightOneGraph G w).edgeFinset.card : ℝ) := by
  classical
  rw [totalEdgeWeight_eq_sum]
  have hsum : ∑ e ∈ G.edgeFinset, w e =
      ∑ e ∈ G.edgeFinset, if w e = 1 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases hw01 e he with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; simp
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 1
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    rfl

/-- Handshaking identity: for `{0, 1}` edge weights, `∑ u, ν(u) = 2 * W`. -/
theorem sum_nodeWeightOf_eq_two_mul_totalEdgeWeight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G) (uid : V → ℕ)
    {w : Sym2 V → ℝ} (hw01 : ∀ e ∈ G.edgeFinset, w e = 0 ∨ w e = 1) :
    (∑ u : V, (nodeWeightOf (G.degree u)
        (mkWeightedClusterInput N uid w u).edgeWeight : ℝ)) =
      2 * totalEdgeWeight G w := by
  classical
  let H := weightOneGraph G w
  have hdeg : ∀ u : V,
      nodeWeightOf (G.degree u) (mkWeightedClusterInput N uid w u).edgeWeight = H.degree u :=
    fun u ↦ nodeWeightOf_mkWeighted_eq_degree N uid w u
  simp_rw [hdeg]
  rw [totalEdgeWeight_eq_card_weightOne hw01]
  have hhand := H.sum_degrees_eq_twice_card_edges
  exact_mod_cast hhand

/-- Total weight of edges not inside clusters is bounded above by the sum of `ν(u)` over
unclustered vertices `u`. -/
theorem unclustered_edgeWeight_le_sum_dead_nodeWeight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G) (uid : V → ℕ)
    {w : Sym2 V → ℝ} (hw01 : ∀ e ∈ G.edgeFinset, w e = 0 ∨ w e = 1) (cl : V → Option ℕ) :
    totalEdgeWeight G w - clusteredEdgeWeight G w cl ≤
      ∑ u ∈ Finset.univ.filter fun u ↦ cl u = none,
        (nodeWeightOf (G.degree u) (mkWeightedClusterInput N uid w u).edgeWeight : ℝ) := by
  classical
  let H := weightOneGraph G w
  let S_unc := G.edgeFinset.filter fun e ↦ ¬(∀ v ∈ e, (cl v).isSome)
  have hdiff : totalEdgeWeight G w - clusteredEdgeWeight G w cl = ∑ e ∈ S_unc, w e := by
    dsimp only [S_unc]
    rw [totalEdgeWeight_eq_sum, clusteredEdgeWeight_eq_sum]
    have hpart := Finset.sum_filter_add_sum_filter_not G.edgeFinset
      (fun e ↦ ∀ v ∈ e, (cl v).isSome) w
    linarith
  rw [hdiff]
  have hsum_eq : ∑ e ∈ S_unc, w e = ((S_unc.filter fun e ↦ w e = 1).card : ℝ) := by
    have h1 : ∑ e ∈ S_unc, w e = ∑ e ∈ S_unc, if w e = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases hw01 e (Finset.mem_filter.1 he).1 with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; simp
    rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [hsum_eq]
  have hdeg : ∀ u : V,
      nodeWeightOf (G.degree u) (mkWeightedClusterInput N uid w u).edgeWeight = H.degree u :=
    fun u ↦ nodeWeightOf_mkWeighted_eq_degree N uid w u
  simp_rw [hdeg]
  let Dead := Finset.univ.filter fun u : V ↦ cl u = none
  let T : Finset (Σ u : V, V) := Dead.sigma fun u ↦ H.neighborFinset u
  have hT_card : (T.card : ℝ) = ∑ u ∈ Dead, (H.degree u : ℝ) := by
    have hnat : T.card = ∑ u ∈ Dead, H.degree u := by
      dsimp only [T]
      rw [Finset.card_sigma]
      rfl
    exact_mod_cast hnat
  rw [← hT_card]
  have hcard_le : (S_unc.filter fun e ↦ w e = 1).card ≤ T.card := by
    have hex : ∀ e ∈ S_unc.filter fun e ↦ w e = 1,
        ∃ p : Σ u : V, V, p ∈ T ∧ s(p.1, p.2) = e := by
      intro e he
      rcases Finset.mem_filter.1 he with ⟨he_unc, hw1⟩
      rcases Finset.mem_filter.1 he_unc with ⟨heG, hnot⟩
      push Not at hnot
      obtain ⟨u, hu_e, hu_none⟩ := hnot
      have hu_eq : cl u = none := Option.not_isSome_iff_eq_none.1 hu_none
      obtain ⟨v, he_eq⟩ := Sym2.mem_iff_exists.1 hu_e
      have hadjG : G.Adj u v := by
        have hmem : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 heG
        rw [he_eq] at hmem
        exact hmem
      have hadjH : H.Adj u v := ⟨hadjG, by rwa [← he_eq]⟩
      refine ⟨⟨u, v⟩, ?_, he_eq.symm⟩
      exact Finset.mem_sigma.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, hu_eq⟩,
         (H.mem_neighborFinset u v).2 hadjH⟩
    have hsub : (S_unc.filter fun e ↦ w e = 1) ⊆ T.image (fun p ↦ s(p.1, p.2)) := by
      intro e he
      obtain ⟨p, hpT, hpe⟩ := hex e he
      exact Finset.mem_image.2 ⟨p, hpT, hpe⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact_mod_cast hcard_le

/-! ### Sorted List Commutativity & Deterministic Min-Port Selection -/

/-- `insertNatUnique` is commutative on strictly increasing lists. -/
theorem insertNatUnique_comm (a b : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    insertNatUnique a (insertNatUnique b l) = insertNatUnique b (insertNatUnique a l) := by
  refine eq_of_pairwise_lt_mem_iff
    (pairwise_lt_insertNatUnique (pairwise_lt_insertNatUnique hl))
    (pairwise_lt_insertNatUnique (pairwise_lt_insertNatUnique hl)) fun x ↦ ?_
  simp only [mem_insertNatUnique]
  tauto

/-- Lexicographic strict order on `(cid, port)` pairs. -/
@[expose] def optCidPortLt (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- Merge two optional `(cid, port)` candidates keeping the lexicographically smaller one. -/
@[expose] def mergeOptCidPort (acc cand : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match acc, cand with
  | none, y => y
  | some x, none => some x
  | some x, some y => if optCidPortLt y x then some y else some x

/-- Deterministically select the lexicographically minimum `(cid, port)` advertised on incident
ports `p : Fin deg`. -/
@[expose] def minPortCid (deg : ℕ) (f : Fin deg → Option ℕ) : Option (ℕ × ℕ) :=
  (List.finRange deg).foldl
    (fun acc p ↦ mergeOptCidPort acc ((f p).map fun c ↦ (c, p.val))) none

private theorem foldl_mergeOptCidPort_mem {deg : ℕ} (f : Fin deg → Option ℕ) :
    ∀ (l : List (Fin deg)) (acc : Option (ℕ × ℕ)),
      (∀ c p, acc = some (c, p) → ∃ hp : p < deg, f ⟨p, hp⟩ = some c) →
      ∀ c p, l.foldl (fun a q ↦ mergeOptCidPort a ((f q).map fun c' ↦ (c', q.val))) acc =
          some (c, p) →
        ∃ hp : p < deg, f ⟨p, hp⟩ = some c := by
  intro l
  induction l with
  | nil => intro acc hacc c p h; exact hacc c p h
  | cons q qs ih =>
    intro acc hacc c p h
    refine ih _ (fun c' p' hm ↦ ?_) c p h
    dsimp only [mergeOptCidPort] at hm
    cases hacc_eq : acc with
    | none =>
      rw [hacc_eq] at hm
      cases hfq : f q with
      | none => simp [hfq] at hm
      | some cq =>
        simp only [hfq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨q.isLt, hfq⟩
    | some a =>
      rw [hacc_eq] at hm
      cases hfq : f q with
      | none =>
        simp only [hfq, Option.map_none] at hm
        exact hacc c' p' (hacc_eq.trans hm)
      | some cq =>
        simp only [hfq, Option.map_some] at hm
        split_ifs at hm
        · rcases Option.some.inj hm with heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨q.isLt, hfq⟩
        · exact hacc c' p' (hacc_eq.trans hm)

private theorem foldl_mergeOptCidPort_isSome {deg : ℕ} (f : Fin deg → Option ℕ) :
    ∀ (l : List (Fin deg)) (acc : Option (ℕ × ℕ)),
      (acc.isSome ∨ ∃ q ∈ l, (f q).isSome) →
      (l.foldl (fun a q ↦ mergeOptCidPort a ((f q).map fun c' ↦ (c', q.val))) acc).isSome := by
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | ⟨q, hq, _⟩
    · exact h
    · simp at hq
  | cons q qs ih =>
    intro acc h
    refine ih _ ?_
    have hstep : ∀ a b : Option (ℕ × ℕ),
        (a.isSome ∨ b.isSome) → (mergeOptCidPort a b).isSome := by
      intro a b hab
      cases a <;> cases b <;> simp [mergeOptCidPort] at hab ⊢
      split_ifs <;> simp
    rcases h with ha | ⟨r, hr, hfr⟩
    · exact Or.inl (hstep _ _ (Or.inl ha))
    · rcases List.mem_cons.1 hr with rfl | hmem
      · exact Or.inl (hstep _ _ (Or.inr (by simp [hfr])))
      · exact Or.inr ⟨r, hmem, hfr⟩

/-- Soundness of `minPortCid`: any returned `(c, p)` was advertised on port `p < deg`. -/
theorem minPortCid_spec {deg : ℕ} {f : Fin deg → Option ℕ} {c p : ℕ}
    (h : minPortCid deg f = some (c, p)) : ∃ hp : p < deg, f ⟨p, hp⟩ = some c :=
  foldl_mergeOptCidPort_mem f (List.finRange deg) none (fun _ _ h0 ↦ nomatch h0) c p h

/-- Completeness of `minPortCid`: if any port advertises a cluster, `minPortCid` returns `some`. -/
theorem minPortCid_isSome {deg : ℕ} {f : Fin deg → Option ℕ} {q : Fin deg} {c : ℕ}
    (h : f q = some c) : (minPortCid deg f).isSome :=
  foldl_mergeOptCidPort_isSome f (List.finRange deg) none
    (Or.inr ⟨q, List.mem_finRange q, by simp [h]⟩)

/-! ### Rozhoň–Ghaffari Combinatorial State Machine on `G²` -/

/-- Local combinatorial state of a vertex `u` between steps of the Rozhoň–Ghaffari
1-color-class clustering algorithm on `G²`. -/
@[ext] structure RGNode where
  /-- Unique `O(log n)`-bit node identifier. -/
  uid : ℕ
  /-- Node degree `deg(u)`. -/
  deg : ℕ
  /-- Local node weight `ν(u) ≤ deg(u)`. -/
  weight : ℕ
  /-- Current cluster ID (`none` if unclustered/dead). -/
  cluster : Option ℕ
  /-- Whether this vertex's cluster is active (blue and not yet rejected) in this phase. -/
  active : Bool
  /-- Whether this vertex belongs to Steiner tree `T_c`. -/
  treeIn : ℕ → Bool
  /-- Parent port in Steiner tree `T_c` (`none` at root or outside `T_c`). -/
  treeParent : ℕ → Option ℕ
  /-- Strict-monotone level in `T_c` (`0` at root, strictly decreasing toward parent). -/
  treeLevel : ℕ → ℕ
  /-- Strictly increasing deduplicated list of cluster IDs whose Steiner tree uses port `p`. -/
  edgeTrees : ℕ → List ℕ

/-- Initial node state before bit-phase `0`: vertices with `ν(u) > 0` start as singleton clusters
`some uid`; zero-weight vertices start dead (`none`). Every vertex `u` starts as the root of
its own singleton Steiner tree `T_{uid u}`. -/
@[expose] def rgInitNode (deg : ℕ) (x : WeightedClusterInput) : RGNode :=
  let w := nodeWeightOf deg x.edgeWeight
  { uid := x.uid
    deg := deg
    weight := w
    cluster := if 0 < w then some x.uid else none
    active := false
    treeIn := fun c ↦ decide (c = x.uid)
    treeParent := fun _ ↦ none
    treeLevel := fun _ ↦ 0
    edgeTrees := fun _ ↦ [] }

/-- Initial node weight of `rgInitNode`. -/
theorem rgInitNode_weight (deg : ℕ) (x : WeightedClusterInput) :
    (rgInitNode deg x).weight = nodeWeightOf deg x.edgeWeight := rfl

/-- Initial cluster assignment of `rgInitNode`. -/
theorem rgInitNode_cluster (deg : ℕ) (x : WeightedClusterInput) :
    (rgInitNode deg x).cluster =
      if 0 < nodeWeightOf deg x.edgeWeight then some x.uid else none := rfl

/-- Initial `edgeTrees` of `rgInitNode` is empty on every port. -/
theorem rgInitNode_edgeTrees (deg : ℕ) (x : WeightedClusterInput) (p : ℕ) :
    (rgInitNode deg x).edgeTrees p = [] := rfl

/-- Phase-start update for bit-phase `i`: living blue clusters (`bit i = false`) become active;
living red clusters (`bit i = true`) and dead vertices start inactive. -/
@[expose] def rgStartPhase (i : ℕ) (s : RGNode) : RGNode :=
  { s with
    active := match s.cluster with
      | some c => !(c.testBit i)
      | none => false }

/-- `rgStartPhase` preserves `cluster`. -/
theorem rgStartPhase_cluster (i : ℕ) (s : RGNode) : (rgStartPhase i s).cluster = s.cluster := rfl

/-- `rgStartPhase` activates living blue vertices (`bit i = false`). -/
theorem rgStartPhase_active (i : ℕ) (s : RGNode) :
    (rgStartPhase i s).active = match s.cluster with | some c => !(c.testBit i) | none => false :=
  rfl

/-- Whether vertex state `s` is a living red vertex in bit-phase `i`. -/
@[expose] def isLivingRed (i : ℕ) (s : RGNode) : Bool :=
  match s.cluster with
  | some c => c.testBit i
  | none => false

/-- Explicit characterization of `isLivingRed`. -/
theorem isLivingRed_eq (i : ℕ) (s : RGNode) :
    isLivingRed i s = match s.cluster with | some c => c.testBit i | none => false := rfl

/-- Round-1 advertisement of an active blue vertex. -/
@[expose] def rgAdv1 (s : RGNode) : Option ℕ :=
  if s.active then s.cluster else none

/-- Explicit characterization of `rgAdv1`. -/
theorem rgAdv1_eq (s : RGNode) : rgAdv1 s = if s.active then s.cluster else none := rfl

/-- Round-1 best 1-hop active blue neighbor `(cid, port)` seen by vertex `u`. -/
@[expose] def rgBest1 {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (cfg : V → RGNode) (u : V) : Option (ℕ × ℕ) :=
  minPortCid (G.degree u) fun p ↦ rgAdv1 (cfg ((N.port u).symm p).1)

/-- Explicit `minPortCid` characterization of `rgBest1`. -/
theorem rgBest1_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (cfg : V → RGNode) (u : V) :
    rgBest1 N cfg u = minPortCid (G.degree u) fun p ↦ rgAdv1 (cfg ((N.port u).symm p).1) := rfl

/-- Round-2 best 2-hop active blue cluster `(cid, middlePort)` seen by vertex `u`. -/
@[expose] def rgBest2 {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (cfg : V → RGNode) (u : V) : Option (ℕ × ℕ) :=
  minPortCid (G.degree u) fun p ↦ (rgBest1 N cfg ((N.port u).symm p).1).map Prod.fst

/-- Explicit `minPortCid` characterization of `rgBest2`. -/
theorem rgBest2_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (cfg : V → RGNode) (u : V) :
    rgBest2 N cfg u =
      minPortCid (G.degree u) fun p ↦ (rgBest1 N cfg ((N.port u).symm p).1).map Prod.fst := rfl

/-- Proposal choice of vertex `u` in phase `i`: `some (isTwoHop, targetCid, chosenPort)`,
or `none` if `u` does not propose. -/
@[expose] def rgPropChoice {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i : ℕ) (cfg : V → RGNode) (u : V) : Option (Bool × ℕ × ℕ) :=
  if isLivingRed i (cfg u) then
    match rgBest1 N cfg u with
    | some (c, p) => some (false, c, p)
    | none =>
      match rgBest2 N cfg u with
      | some (c, p) => some (true, c, p)
      | none => none
  else none

/-- Explicit branch characterization of `rgPropChoice`. -/
theorem rgPropChoice_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i : ℕ) (cfg : V → RGNode) (u : V) :
    rgPropChoice N i cfg u =
      if isLivingRed i (cfg u) then
        match rgBest1 N cfg u with
        | some (c, p) => some (false, c, p)
        | none =>
          match rgBest2 N cfg u with
          | some (c, p) => some (true, c, p)
          | none => none
      else none := rfl

/-- Total weight of all 2-hop proposals routed through middle vertex `m`. -/
@[expose] def rgMidSum {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i : ℕ) (cfg : V → RGNode) (m : V) : ℕ :=
  (List.finRange (G.degree m)).foldl
    (fun acc q ↦
      let r := ((N.port m).symm q).1
      let p_rev := (N.port r ⟨m, ((N.port m).symm q).2.symm⟩).val
      match rgPropChoice N i cfg r with
      | some (true, _, p) => if p = p_rev then acc + (cfg r).weight else acc
      | _ => acc) 0

/-- Explicit fold characterization of `rgMidSum`. -/
theorem rgMidSum_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i : ℕ) (cfg : V → RGNode) (m : V) :
    rgMidSum N i cfg m =
      (List.finRange (G.degree m)).foldl
        (fun acc q ↦
          let r := ((N.port m).symm q).1
          let p_rev := (N.port r ⟨m, ((N.port m).symm q).2.symm⟩).val
          match rgPropChoice N i cfg r with
          | some (true, _, p) => if p = p_rev then acc + (cfg r).weight else acc
          | _ => acc) 0 := rfl

/-- Total node weight currently inside cluster `c`. -/
@[expose] def rgClusterWeight {V : Type*} [Fintype V] (cfg : V → RGNode) (c : ℕ) : ℕ :=
  ∑ u : V, if (cfg u).cluster = some c then (cfg u).weight else 0

/-- Explicit sum characterization of `rgClusterWeight`. -/
theorem rgClusterWeight_eq {V : Type*} [Fintype V] (cfg : V → RGNode) (c : ℕ) :
    rgClusterWeight cfg c = ∑ u : V, if (cfg u).cluster = some c then (cfg u).weight else 0 := rfl

/-- Total node weight of living red vertices proposing to cluster `c`. -/
@[expose] def rgPropWeight {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i : ℕ) (cfg : V → RGNode) (c : ℕ) : ℕ :=
  ∑ u : V, if (rgPropChoice N i cfg u).map (fun x ↦ x.2.1) = some c then (cfg u).weight else 0

/-- Explicit sum characterization of `rgPropWeight`. -/
theorem rgPropWeight_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i : ℕ) (cfg : V → RGNode) (c : ℕ) :
    rgPropWeight N i cfg c =
      ∑ u : V, if (rgPropChoice N i cfg u).map (fun x ↦ x.2.1) = some c then (cfg u).weight
        else 0 := rfl

/-- Acceptance decision of cluster `c`: accepts iff `0 < W(c)` and `W(c) ≤ M_thr * W_prop(c)`. -/
@[expose] def rgAccept {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i M_thr : ℕ) (cfg : V → RGNode) (c : ℕ) : Bool :=
  decide (0 < rgClusterWeight cfg c ∧ rgClusterWeight cfg c ≤ M_thr * rgPropWeight N i cfg c)

/-- Explicit decision characterization of `rgAccept`. -/
theorem rgAccept_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i M_thr : ℕ) (cfg : V → RGNode) (c : ℕ) :
    rgAccept N i M_thr cfg c =
      decide (0 < rgClusterWeight cfg c ∧
        rgClusterWeight cfg c ≤ M_thr * rgPropWeight N i cfg c) := rfl

/-- Newly added Steiner-tree parent triple `some (cid, parentPort, newLevel)` at vertex `u`
during a step with base level `stepLvl`, or `none` if `u` adds no new tree edge. -/
@[expose] def rgAddedParent {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) :
    Option (ℕ × ℕ × ℕ) :=
  match rgPropChoice N i cfg u with
  | some (false, c, p) =>
    if rgAccept N i M_thr cfg c && !(cfg u).treeIn c then some (c, p, stepLvl + 1) else none
  | some (true, c, p) =>
    if rgAccept N i M_thr cfg c && !(cfg u).treeIn c then some (c, p, stepLvl + 2) else none
  | none =>
    if 0 < rgMidSum N i cfg u then
      match rgBest1 N cfg u with
      | some (c, p) =>
        if rgAccept N i M_thr cfg c && !(cfg u).treeIn c then some (c, p, stepLvl + 1) else none
      | none => none
    else none

/-- Explicit branch characterization of `rgAddedParent`. -/
theorem rgAddedParent_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) :
    rgAddedParent N i stepLvl M_thr cfg u =
      match rgPropChoice N i cfg u with
      | some (false, c, p) =>
        if rgAccept N i M_thr cfg c && !(cfg u).treeIn c then some (c, p, stepLvl + 1) else none
      | some (true, c, p) =>
        if rgAccept N i M_thr cfg c && !(cfg u).treeIn c then some (c, p, stepLvl + 2) else none
      | none =>
        if 0 < rgMidSum N i cfg u then
          match rgBest1 N cfg u with
          | some (c, p) =>
            if rgAccept N i M_thr cfg c && !(cfg u).treeIn c then some (c, p, stepLvl + 1) else none
          | none => none
        else none := rfl

/-- Insert an optional cluster ID into a sorted deduplicated list. -/
@[expose] def insertOptNatUnique (oc : Option ℕ) (l : List ℕ) : List ℕ :=
  match oc with
  | some c => insertNatUnique c l
  | none => l

/-- Pure deterministic transition `rgStep` advancing the global state by one Rozhoň–Ghaffari
proposal/accept-or-reject step in bit-phase `i` with base level `stepLvl`. -/
@[expose] def rgStep {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) : RGNode :=
  let s := cfg u
  let (cl', act') :=
    match rgPropChoice N i cfg u with
    | some (_, c, _) =>
      if rgAccept N i M_thr cfg c then (some c, true) else (none, false)
    | none =>
      if s.active then
        match s.cluster with
        | some c => (some c, rgAccept N i M_thr cfg c)
        | none => (none, false)
      else (s.cluster, s.active)
  let added := rgAddedParent N i stepLvl M_thr cfg u
  let tIn' : ℕ → Bool := fun c ↦
    match added with
    | some (c₀, _, _) => if c = c₀ then true else s.treeIn c
    | none => s.treeIn c
  let tPar' : ℕ → Option ℕ := fun c ↦
    match added with
    | some (c₀, p₀, _) => if c = c₀ then some p₀ else s.treeParent c
    | none => s.treeParent c
  let tLvl' : ℕ → ℕ := fun c ↦
    match added with
    | some (c₀, _, lvl₀) => if c = c₀ then lvl₀ else s.treeLevel c
    | none => s.treeLevel c
  let eTr' : ℕ → List ℕ := fun p ↦
    let ocSelf : Option ℕ :=
      match added with
      | some (c₀, p₀, _) => if p₀ = p then some c₀ else none
      | none => none
    let ocNbr : Option ℕ :=
      if hp : p < G.degree u then
        let v := ((N.port u).symm ⟨p, hp⟩).1
        let p_rev := (N.port v ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val
        match rgAddedParent N i stepLvl M_thr cfg v with
        | some (c₁, p₁, _) => if p₁ = p_rev then some c₁ else none
        | none => none
      else none
    insertOptNatUnique ocNbr (insertOptNatUnique ocSelf (s.edgeTrees p))
  { uid := s.uid
    deg := s.deg
    weight := s.weight
    cluster := cl'
    active := act'
    treeIn := tIn'
    treeParent := tPar'
    treeLevel := tLvl'
    edgeTrees := eTr' }

/-- Joint `(cluster, active)` transition of `rgStep`. -/
theorem rgStep_cluster_active {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) :
    ((rgStep N i stepLvl M_thr cfg u).cluster, (rgStep N i stepLvl M_thr cfg u).active) =
      match rgPropChoice N i cfg u with
      | some (_, c, _) => if rgAccept N i M_thr cfg c then (some c, true) else (none, false)
      | none =>
        if (cfg u).active then
          match (cfg u).cluster with
          | some c => (some c, rgAccept N i M_thr cfg c)
          | none => (none, false)
        else ((cfg u).cluster, (cfg u).active) := rfl

/-- `cluster` transition of `rgStep`. -/
theorem rgStep_cluster {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) :
    (rgStep N i stepLvl M_thr cfg u).cluster =
      match rgPropChoice N i cfg u with
      | some (_, c, _) => if rgAccept N i M_thr cfg c then some c else none
      | none => (cfg u).cluster := by
  have h := congrArg Prod.fst (rgStep_cluster_active N i stepLvl M_thr cfg u)
  cases hc : rgPropChoice N i cfg u with
  | some tr =>
    rcases tr with ⟨_, c, _⟩; rw [hc] at h; dsimp only at h ⊢
    split_ifs at h ⊢ <;> exact h
  | none =>
    rw [hc] at h; dsimp only at h ⊢
    by_cases ha : (cfg u).active <;> simp only [ha, ↓reduceIte, Bool.false_eq_true] at h ⊢
    · cases hcl : (cfg u).cluster <;> simpa [hcl] using h
    · exact h

/-- `active` transition of `rgStep`. -/
theorem rgStep_active {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) :
    (rgStep N i stepLvl M_thr cfg u).active =
      match rgPropChoice N i cfg u with
      | some (_, c, _) => rgAccept N i M_thr cfg c
      | none =>
        if (cfg u).active then
          match (cfg u).cluster with | some c => rgAccept N i M_thr cfg c | none => false
        else (cfg u).active := by
  have h := congrArg Prod.snd (rgStep_cluster_active N i stepLvl M_thr cfg u)
  cases hc : rgPropChoice N i cfg u with
  | some tr =>
    rcases tr with ⟨_, c, _⟩; rw [hc] at h; dsimp only at h ⊢
    cases hacc : rgAccept N i M_thr cfg c <;> simpa [hacc] using h
  | none =>
    rw [hc] at h; dsimp only at h ⊢
    by_cases ha : (cfg u).active <;> simp only [ha, ↓reduceIte, Bool.false_eq_true] at h ⊢
    · cases hcl : (cfg u).cluster <;> simpa [hcl] using h
    · exact h

/-- `treeIn` transition of `rgStep`. -/
theorem rgStep_treeIn {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) (c : ℕ) :
    (rgStep N i stepLvl M_thr cfg u).treeIn c =
      match rgAddedParent N i stepLvl M_thr cfg u with
      | some (c₀, _, _) => if c = c₀ then true else (cfg u).treeIn c
      | none => (cfg u).treeIn c := rfl

/-- `treeParent` transition of `rgStep`. -/
theorem rgStep_treeParent {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) (c : ℕ) :
    (rgStep N i stepLvl M_thr cfg u).treeParent c =
      match rgAddedParent N i stepLvl M_thr cfg u with
      | some (c₀, p₀, _) => if c = c₀ then some p₀ else (cfg u).treeParent c
      | none => (cfg u).treeParent c := rfl

/-- `treeLevel` transition of `rgStep`. -/
theorem rgStep_treeLevel {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) (c : ℕ) :
    (rgStep N i stepLvl M_thr cfg u).treeLevel c =
      match rgAddedParent N i stepLvl M_thr cfg u with
      | some (c₀, _, lvl₀) => if c = c₀ then lvl₀ else (cfg u).treeLevel c
      | none => (cfg u).treeLevel c := rfl

/-- `edgeTrees` transition of `rgStep`. -/
theorem rgStep_edgeTrees {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) (u : V) (p : ℕ) :
    (rgStep N i stepLvl M_thr cfg u).edgeTrees p =
      let ocSelf : Option ℕ :=
        match rgAddedParent N i stepLvl M_thr cfg u with
        | some (c₀, p₀, _) => if p₀ = p then some c₀ else none
        | none => none
      let ocNbr : Option ℕ :=
        if hp : p < G.degree u then
          let v := ((N.port u).symm ⟨p, hp⟩).1
          let p_rev := (N.port v ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val
          match rgAddedParent N i stepLvl M_thr cfg v with
          | some (c₁, p₁, _) => if p₁ = p_rev then some c₁ else none
          | none => none
        else none
      insertOptNatUnique ocNbr (insertOptNatUnique ocSelf ((cfg u).edgeTrees p)) := rfl

/-- Execute the first `s` steps of bit-phase `i` starting from `cfg`. -/
@[expose] def rgRunPhasePrefix {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i M_thr S_steps : ℕ) (cfg : V → RGNode) : ℕ → (V → RGNode)
  | 0 => fun u ↦ rgStartPhase i (cfg u)
  | s + 1 => rgStep N i (2 * (i * S_steps + s)) M_thr (rgRunPhasePrefix N i M_thr S_steps cfg s)

/-- Zero-step equation for `rgRunPhasePrefix`. -/
theorem rgRunPhasePrefix_zero {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i M_thr S_steps : ℕ) (cfg : V → RGNode) :
    rgRunPhasePrefix N i M_thr S_steps cfg 0 = fun u ↦ rgStartPhase i (cfg u) := rfl

/-- Successor-step equation for `rgRunPhasePrefix`. -/
theorem rgRunPhasePrefix_succ {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i M_thr S_steps : ℕ) (cfg : V → RGNode) (s : ℕ) :
    rgRunPhasePrefix N i M_thr S_steps cfg (s + 1) =
      rgStep N i (2 * (i * S_steps + s)) M_thr (rgRunPhasePrefix N i M_thr S_steps cfg s) := rfl

/-- Execute all `S_steps` steps of bit-phase `i`. -/
@[expose] def rgRunPhase {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i M_thr S_steps : ℕ) (cfg : V → RGNode) : V → RGNode :=
  rgRunPhasePrefix N i M_thr S_steps cfg S_steps

/-- Execute the first `k` bit-phases (`0, 1, ..., k - 1`) starting from local inputs `x`. -/
@[expose] def rgRunAll {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (M_thr S_steps : ℕ) (x : V → WeightedClusterInput) : ℕ → (V → RGNode)
  | 0 => fun u ↦ rgInitNode (G.degree u) (x u)
  | k + 1 => rgRunPhase N k M_thr S_steps (rgRunAll N M_thr S_steps x k)

/-- Zero-phase equation for `rgRunAll`. -/
theorem rgRunAll_zero {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (M_thr S_steps : ℕ) (x : V → WeightedClusterInput) :
    rgRunAll N M_thr S_steps x 0 = fun u ↦ rgInitNode (G.degree u) (x u) := rfl

/-! ### Step-Level Structural Invariants -/

/-- Full structural invariant maintained throughout bit-phase `i` at base level `stepLvl`. -/
structure RGInvariant {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput) (i stepLvl : ℕ)
    (cfg : V → RGNode) : Prop where
  /-- Static fields (`uid`, `deg`, `weight`) never change. -/
  static : ∀ u, (cfg u).uid = (x u).uid ∧ (cfg u).deg = G.degree u ∧
    (cfg u).weight = nodeWeightOf (G.degree u) (x u).edgeWeight
  /-- Every living vertex has strictly positive weight `ν(u) > 0`. -/
  pos_weight : ∀ u c, (cfg u).cluster = some c → 0 < (cfg u).weight
  /-- Every cluster ID is the `uid` of some vertex. -/
  cluster_uid : ∀ u c, (cfg u).cluster = some c → ∃ r : V, (x r).uid = c
  /-- Every Steiner tree ID is the `uid` of some vertex. -/
  tree_uid : ∀ u c, (cfg u).treeIn c = true → ∃ r : V, (x r).uid = c
  /-- Active vertices belong to living blue clusters (bit `i` is `false`). -/
  active_blue : ∀ u, (cfg u).active = true → ∃ c, (cfg u).cluster = some c ∧ c.testBit i = false
  /-- All vertices currently in the same cluster share the same `active` flag. -/
  active_sync : ∀ u v c, (cfg u).cluster = some c → (cfg v).cluster = some c →
    (cfg u).active = (cfg v).active
  /-- Every vertex in cluster `c` belongs to Steiner tree `T_c`. -/
  cluster_in_tree : ∀ u c, (cfg u).cluster = some c → (cfg u).treeIn c = true
  /-- Root `r` of `T_{uid r}` is always in the tree with `parent = none` and `level = 0`. -/
  tree_root : ∀ r : V, (cfg r).treeIn (x r).uid = true ∧
    (cfg r).treeParent (x r).uid = none ∧ (cfg r).treeLevel (x r).uid = 0
  /-- Vertices outside `T_c` have `treeParent c = none`. -/
  tree_out : ∀ u c, (cfg u).treeIn c = false → (cfg u).treeParent c = none
  /-- Every non-root vertex in `T_{uid r}` has a tree parent at strictly smaller level
  bounded by `stepLvl`. -/
  tree_parent : ∀ r u : V, (cfg u).treeIn (x r).uid = true → u ≠ r →
    ∃ p : Fin (G.degree u), (cfg u).treeParent (x r).uid = some p.val ∧
      let w := ((N.port u).symm p).1
      (cfg w).treeIn (x r).uid = true ∧
      (cfg w).treeLevel (x r).uid < (cfg u).treeLevel (x r).uid ∧
      (cfg u).treeLevel (x r).uid ≤ stepLvl
  /-- Every vertex in `T_c` has level `≤ stepLvl`. -/
  tree_level_le : ∀ u c, (cfg u).treeIn c = true → (cfg u).treeLevel c ≤ stepLvl
  /-- `edgeTrees` lists are strictly increasing and match exact tree-parent incidence. -/
  edge_trees : ∀ u (p : Fin (G.degree u)),
    let w := ((N.port u).symm p).1
    let p_rev := (N.port w ⟨u, ((N.port u).symm p).2.symm⟩).val
    ((cfg u).edgeTrees p.val).Pairwise (· < ·) ∧
    ∀ c, c ∈ (cfg u).edgeTrees p.val ↔
      (cfg u).treeParent c = some p.val ∨ (cfg w).treeParent c = some p_rev
  /-- Prefix `3`-hop separation on all already-processed bits `j < i`. -/
  prefix_sep : ∀ u v c₁ c₂, (cfg u).cluster = some c₁ → (cfg v).cluster = some c₂ →
    (∃ j < i, c₁.testBit j ≠ c₂.testBit j) → (3 : ℕ∞) ≤ G.edist u v

/-! ### Helper Specifications for Discovery, Proposals, and `rgStep` -/

theorem rgMidSum_pos_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i : ℕ) (cfg : V → RGNode)
    (hpos : ∀ u c, (cfg u).cluster = some c → 0 < (cfg u).weight) (m : V) :
    0 < rgMidSum N i cfg m ↔
      ∃ (q : Fin (G.degree m)) (c : ℕ),
        let r := ((N.port m).symm q).1
        rgPropChoice N i cfg r =
          some (true, c, (N.port r ⟨m, ((N.port m).symm q).2.symm⟩).val) := by
  let stepFn : ℕ → Fin (G.degree m) → ℕ := fun acc q ↦
    let r := ((N.port m).symm q).1
    let p_rev := (N.port r ⟨m, ((N.port m).symm q).2.symm⟩).val
    match rgPropChoice N i cfg r with
    | some (true, _, p) => if p = p_rev then acc + (cfg r).weight else acc
    | _ => acc
  have hfold : ∀ (l : List (Fin (G.degree m))) (acc : ℕ),
      0 < l.foldl stepFn acc ↔
      0 < acc ∨ ∃ q ∈ l, ∃ c : ℕ,
        let r := ((N.port m).symm q).1
        rgPropChoice N i cfg r =
          some (true, c, (N.port r ⟨m, ((N.port m).symm q).2.symm⟩).val) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons q qs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      dsimp only [stepFn]
      cases hch : rgPropChoice N i cfg ((N.port m).symm q).1 with
      | none =>
        constructor
        · rintro (h | ⟨q', hq', hc⟩)
          · exact Or.inl h
          · exact Or.inr ⟨q', List.mem_cons_of_mem q hq', hc⟩
        · rintro (h | ⟨q', hq', c, hc⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hq' with rfl | hmem
            · rw [hch] at hc; cases hc
            · exact Or.inr ⟨q', hmem, c, hc⟩
      | some triple =>
        rcases triple with ⟨bh, c, p⟩
        cases bh with
        | false =>
          constructor
          · rintro (h | ⟨q', hq', hc⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q', List.mem_cons_of_mem q hq', hc⟩
          · rintro (h | ⟨q', hq', c', hc⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hq' with rfl | hmem
              · rw [hch] at hc; cases hc
              · exact Or.inr ⟨q', hmem, c', hc⟩
        | true =>
          have hred : isLivingRed i (cfg ((N.port m).symm q).1) = true := by
            dsimp only [rgPropChoice] at hch
            split_ifs at hch with hr; exact hr
          have hw_pos : 0 < (cfg ((N.port m).symm q).1).weight := by
            dsimp only [isLivingRed] at hred
            cases hcl : (cfg ((N.port m).symm q).1).cluster with
            | none => simp [hcl] at hred
            | some cr => exact hpos _ cr hcl
          by_cases hpeq : p = (N.port ((N.port m).symm q).1 ⟨m, ((N.port m).symm q).2.symm⟩).val
          · dsimp only
            rw [ite_eq_left hpeq]
            constructor
            · intro _; exact Or.inr ⟨q, List.mem_cons_self .., c, hpeq ▸ hch⟩
            · intro _; exact Or.inl (by omega)
          · dsimp only
            rw [ite_eq_right hpeq]
            constructor
            · rintro (h | ⟨q', hq', hc⟩)
              · exact Or.inl h
              · exact Or.inr ⟨q', List.mem_cons_of_mem q hq', hc⟩
            · rintro (h | ⟨q', hq', c', hc⟩)
              · exact Or.inl h
              · rcases List.mem_cons.1 hq' with rfl | hmem
                · rw [hch] at hc
                  rcases Option.some.inj hc with heq
                  rcases Prod.mk.inj heq with ⟨_, heq2⟩
                  exact absurd (Prod.mk.inj heq2).2 hpeq
                · exact Or.inr ⟨q', hmem, c', hc⟩
  change 0 < (List.finRange (G.degree m)).foldl stepFn 0 ↔ _
  rw [hfold (List.finRange (G.degree m)) 0]
  simp

/-- Soundness of `rgBest1`: any returned `(c, p)` points to an active neighbor in cluster `c`. -/
theorem rgBest1_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (cfg : V → RGNode) {u : V} {c p : ℕ}
    (h : rgBest1 N cfg u = some (c, p)) :
    ∃ hp : p < G.degree u,
      let w := ((N.port u).symm ⟨p, hp⟩).1
      (cfg w).active = true ∧ (cfg w).cluster = some c := by
  obtain ⟨hp, hf⟩ := minPortCid_spec h
  refine ⟨hp, ?_⟩
  dsimp only [rgAdv1] at hf
  split_ifs at hf with hact
  exact ⟨hact, hf⟩

/-- Soundness of `rgBest2`: any returned `(c, p)` points to a middle neighbor whose `rgBest1`
is `some (c, pw)`. -/
theorem rgBest2_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (cfg : V → RGNode) {u : V} {c p : ℕ}
    (h : rgBest2 N cfg u = some (c, p)) :
    ∃ (hp : p < G.degree u) (pw : ℕ),
      rgBest1 N cfg ((N.port u).symm ⟨p, hp⟩).1 = some (c, pw) := by
  obtain ⟨hp, hf⟩ := minPortCid_spec h
  cases hb1 : rgBest1 N cfg ((N.port u).symm ⟨p, hp⟩).1 with
  | none => simp [hb1] at hf
  | some cp =>
    rcases cp with ⟨c', pw⟩
    simp only [hb1, Option.map_some, Option.some.injEq] at hf
    exact ⟨hp, pw, by rwa [← hf]⟩

/-- Every proposal target `c` belongs to an active vertex within distance `2`. -/
theorem rgPropChoice_target_active {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i : ℕ) (cfg : V → RGNode)
    {u : V} {bh : Bool} {c p : ℕ} (hch : rgPropChoice N i cfg u = some (bh, c, p)) :
    ∃ w : V, (cfg w).active = true ∧ (cfg w).cluster = some c ∧ G.edist u w ≤ 2 := by
  dsimp only [rgPropChoice] at hch
  split_ifs at hch with hred
  cases hb1 : rgBest1 N cfg u with
  | some cp =>
    rcases cp with ⟨c', p'⟩
    rw [hb1] at hch
    rcases Option.some.inj hch with heq
    rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    obtain ⟨hp, hact, hcl⟩ := rgBest1_spec N cfg hb1
    refine ⟨((N.port u).symm ⟨p', hp⟩).1, hact, hcl, ?_⟩
    have hadj : G.Adj u ((N.port u).symm ⟨p', hp⟩).1 := ((N.port u).symm ⟨p', hp⟩).2
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]
    decide
  | none =>
    rw [hb1] at hch
    cases hb2 : rgBest2 N cfg u with
    | none => simp [hb2] at hch
    | some cp =>
      rcases cp with ⟨c', p'⟩
      rw [hb2] at hch
      rcases Option.some.inj hch with heq
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      obtain ⟨hp, pw, hmb1⟩ := rgBest2_spec N cfg hb2
      obtain ⟨hpw, hact, hcl⟩ := rgBest1_spec N cfg hmb1
      let m := ((N.port u).symm ⟨p', hp⟩).1
      let w := ((N.port m).symm ⟨pw, hpw⟩).1
      refine ⟨w, hact, hcl, ?_⟩
      have hadj1 : G.Adj u m := ((N.port u).symm ⟨p', hp⟩).2
      have hadj2 : G.Adj m w := ((N.port m).symm ⟨pw, hpw⟩).2
      calc G.edist u w ≤ G.edist u m + G.edist m w := G.edist_triangle
        _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj1,
                SimpleGraph.edist_eq_one_iff_adj.2 hadj2]
        _ = 2 := by decide

/-- `rgAddedParent` never returns a cluster `c` that `u` already belongs to (`treeIn c = true`). -/
theorem rgAddedParent_not_treeIn {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) {u : V} {c p lvl : ℕ}
    (h : rgAddedParent N i stepLvl M_thr cfg u = some (c, p, lvl)) :
    (cfg u).treeIn c = false := by
  dsimp only [rgAddedParent] at h
  cases hch : rgPropChoice N i cfg u with
  | some tr =>
    rcases tr with ⟨bh, c', p'⟩
    rw [hch] at h
    cases bh <;> dsimp only at h <;> split_ifs at h with hcd
    · rcases Option.some.inj h with heq; rcases Prod.mk.inj heq with ⟨rfl, _⟩
      simpa using (Bool.and_eq_true_iff.1 hcd).2
    · rcases Option.some.inj h with heq; rcases Prod.mk.inj heq with ⟨rfl, _⟩
      simpa using (Bool.and_eq_true_iff.1 hcd).2
  | none =>
    rw [hch] at h; dsimp only at h
    split_ifs at h
    cases hb1 : rgBest1 N cfg u with
    | none => simp [hb1] at h
    | some cp =>
      rcases cp with ⟨c', p'⟩
      rw [hb1] at h; dsimp only at h
      split_ifs at h with hcd
      rcases Option.some.inj h with heq; rcases Prod.mk.inj heq with ⟨rfl, _⟩
      simpa using (Bool.and_eq_true_iff.1 hcd).2

/-- Once `u` is in `T_c`, `rgStep` preserves `treeIn c = true` and `treeLevel c`. -/
theorem rgStep_preserves_old_tree {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (i stepLvl M_thr : ℕ) (cfg : V → RGNode) {u : V} {c : ℕ}
    (hin : (cfg u).treeIn c = true) :
    (rgStep N i stepLvl M_thr cfg u).treeIn c = true ∧
    (rgStep N i stepLvl M_thr cfg u).treeParent c = (cfg u).treeParent c ∧
    (rgStep N i stepLvl M_thr cfg u).treeLevel c = (cfg u).treeLevel c := by
  dsimp only [rgStep]
  cases hadd : rgAddedParent N i stepLvl M_thr cfg u with
  | none => exact ⟨hin, rfl, rfl⟩
  | some tr =>
    rcases tr with ⟨c₀, p₀, lvl₀⟩
    have hne : c ≠ c₀ := fun heq ↦ by
      subst heq
      have hf := rgAddedParent_not_treeIn N i stepLvl M_thr cfg hadd
      rw [hin] at hf; cases hf
    simp [hne, hin]

/-- `rgStartPhase` preserves `RGInvariant` when equipped with prefix separation for `i`. -/
theorem rgStartPhase_inv {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput) {i stepLvl : ℕ}
    {cfg : V → RGNode} (hinv : RGInvariant N x i stepLvl cfg)
    (hsep_i : ∀ u v c₁ c₂, (cfg u).cluster = some c₁ → (cfg v).cluster = some c₂ →
      (∃ j < i, c₁.testBit j ≠ c₂.testBit j) → (3 : ℕ∞) ≤ G.edist u v) :
    RGInvariant N x i stepLvl (fun u ↦ rgStartPhase i (cfg u)) :=
  { static := hinv.static
    pos_weight := hinv.pos_weight
    cluster_uid := hinv.cluster_uid
    tree_uid := hinv.tree_uid
    active_blue := fun u hact ↦ by
      dsimp only [rgStartPhase] at hact
      cases hcl : (cfg u).cluster with
      | none => simp [hcl] at hact
      | some c =>
        simp only [hcl, Bool.not_eq_true'] at hact
        exact ⟨c, hcl, hact⟩
    active_sync := fun u v c hu hv ↦ by
      dsimp only [rgStartPhase] at hu hv ⊢
      rw [hu, hv]
    cluster_in_tree := hinv.cluster_in_tree
    tree_root := hinv.tree_root
    tree_out := hinv.tree_out
    tree_parent := hinv.tree_parent
    tree_level_le := hinv.tree_level_le
    edge_trees := hinv.edge_trees
    prefix_sep := hsep_i }

/-- `rgInitNode` satisfies `RGInvariant` at bit `0`, level `0`. -/
theorem rgInitNode_inv {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput)
    (hinj : Function.Injective fun u ↦ (x u).uid) :
    RGInvariant N x 0 0 (fun u ↦ rgInitNode (G.degree u) (x u)) :=
  { static := fun _ ↦ ⟨rfl, rfl, rfl⟩
    pos_weight := fun u c hcl ↦ by
      dsimp only [rgInitNode] at hcl ⊢
      split_ifs at hcl with hw
      exact hw
    cluster_uid := fun u c hcl ↦ by
      dsimp only [rgInitNode] at hcl
      split_ifs at hcl
      exact ⟨u, Option.some.inj hcl⟩
    tree_uid := fun u c ht ↦ by
      dsimp only [rgInitNode] at ht
      exact ⟨u, (of_decide_eq_true ht).symm⟩
    active_blue := fun _ h ↦ by cases h
    active_sync := fun _ _ _ _ _ ↦ rfl
    cluster_in_tree := fun u c hcl ↦ by
      dsimp only [rgInitNode] at hcl ⊢
      split_ifs at hcl
      rcases Option.some.inj hcl with rfl; simp
    tree_root := fun r ↦ ⟨by simp [rgInitNode], rfl, rfl⟩
    tree_out := fun _ _ _ ↦ rfl
    tree_parent := fun r u ht hne ↦ by
      dsimp only [rgInitNode] at ht
      exact absurd (hinj (of_decide_eq_true ht).symm) hne
    tree_level_le := fun _ _ _ ↦ le_rfl
    edge_trees := fun _ _ ↦ ⟨List.Pairwise.nil, fun _ ↦ by simp [rgInitNode]⟩
    prefix_sep := fun _ _ _ _ _ _ ⟨j, hj, _⟩ ↦ by omega }

private theorem port_symm_rev {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    let m := ((N.port u).symm p).1
    let q : Fin (G.degree m) := N.port m ⟨u, ((N.port u).symm p).2.symm⟩
    ((N.port m).symm q).1 = u ∧
    (N.port ((N.port m).symm q).1 ⟨m, ((N.port m).symm q).2.symm⟩).val = p.val := by
  intro m q
  have hsub : (N.port m).symm q = ⟨u, ((N.port u).symm p).2.symm⟩ := by simp [q]
  refine ⟨congrArg Subtype.val hsub, ?_⟩
  have h1 : ∀ (a : G.neighborSet m), a = ⟨u, ((N.port u).symm p).2.symm⟩ →
      (N.port a.1 ⟨m, a.2.symm⟩).val = p.val := by
    rintro a rfl
    have hm : (⟨m, ((N.port u).symm p).2⟩ : G.neighborSet u) = (N.port u).symm p := Subtype.ext rfl
    change (N.port u ⟨m, ((N.port u).symm p).2⟩).val = p.val
    rw [hm]; simp
  exact h1 ((N.port m).symm q) hsub

/-- Preservation of `RGInvariant` under a single deterministic step `rgStep`. -/
theorem rgStep_inv {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput)
    {i stepLvl M_thr : ℕ} {cfg : V → RGNode}
    (hinv : RGInvariant N x i stepLvl cfg) :
    RGInvariant N x i (stepLvl + 2) (rgStep N i stepLvl M_thr cfg) := by
  -- Characterize any newly added tree edge `(c, p, lvl)`.
  have hadd_spec : ∀ u c p lvl,
      rgAddedParent N i stepLvl M_thr cfg u = some (c, p, lvl) →
      (cfg u).treeIn c = false ∧ rgAccept N i M_thr cfg c = true ∧
      ∃ hp : p < G.degree u,
        let w := ((N.port u).symm ⟨p, hp⟩).1
        (∃ r : V, (x r).uid = c) ∧
        (rgStep N i stepLvl M_thr cfg w).treeIn c = true ∧
        (rgStep N i stepLvl M_thr cfg w).treeLevel c < lvl ∧
        lvl ≤ stepLvl + 2 := by
    intro u c p lvl hadd
    dsimp only [rgAddedParent] at hadd
    cases hch : rgPropChoice N i cfg u with
    | some triple =>
      rcases triple with ⟨bh, c', p'⟩
      rw [hch] at hadd
      cases bh with
      | false =>
        dsimp only at hadd
        split_ifs at hadd with hcond
        rcases Option.some.inj hadd with heq
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        rcases Bool.and_eq_true_iff.1 hcond with ⟨hacc, hnot⟩
        have hnot' : (cfg u).treeIn c' = false := by simpa using hnot
        have hb1 : rgBest1 N cfg u = some (c', p') := by
          dsimp only [rgPropChoice] at hch
          split_ifs at hch with hred
          cases hb : rgBest1 N cfg u with
          | some cp =>
            rcases cp with ⟨c1, p1⟩
            rw [hb] at hch
            rcases Option.some.inj hch with heq'
            rcases Prod.mk.inj heq' with ⟨_, heq2'⟩
            rcases Prod.mk.inj heq2' with ⟨rfl, rfl⟩
            rfl
          | none =>
            rw [hb] at hch
            cases hb2 : rgBest2 N cfg u with
            | none => simp [hb2] at hch
            | some cp => simp [hb2] at hch
        obtain ⟨hp, _, hcl_w⟩ := rgBest1_spec N cfg hb1
        let w := ((N.port u).symm ⟨p', hp⟩).1
        have hw_in : (cfg w).treeIn c' = true := hinv.cluster_in_tree w c' hcl_w
        have hw_pres := rgStep_preserves_old_tree N i stepLvl M_thr cfg hw_in
        have hw_lvl : (cfg w).treeLevel c' ≤ stepLvl := hinv.tree_level_le w c' hw_in
        exact ⟨hnot', hacc, hp, hinv.cluster_uid w c' hcl_w, hw_pres.1,
          by rw [hw_pres.2.2]; omega, by omega⟩
      | true =>
        dsimp only at hadd
        split_ifs at hadd with hcond
        rcases Option.some.inj hadd with heq
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        rcases Bool.and_eq_true_iff.1 hcond with ⟨hacc, hnot⟩
        have hnot' : (cfg u).treeIn c' = false := by simpa using hnot
        have hb2 : rgBest2 N cfg u = some (c', p') := by
          dsimp only [rgPropChoice] at hch
          split_ifs at hch with hred
          cases hb1 : rgBest1 N cfg u with
          | some cp => simp [hb1] at hch
          | none =>
            rw [hb1] at hch
            cases hb : rgBest2 N cfg u with
            | none => simp [hb] at hch
            | some cp =>
              rcases cp with ⟨c1, p1⟩
              rw [hb] at hch
              rcases Option.some.inj hch with heq'
              rcases Prod.mk.inj heq' with ⟨_, heq2'⟩
              rcases Prod.mk.inj heq2' with ⟨rfl, rfl⟩
              rfl
        obtain ⟨hp, pw, hmb1⟩ := rgBest2_spec N cfg hb2
        let m := ((N.port u).symm ⟨p', hp⟩).1
        obtain ⟨hpw, _, hcl_w⟩ := rgBest1_spec N cfg hmb1
        have hcid_uid := hinv.cluster_uid _ c' hcl_w
        have hmid_pos : 0 < rgMidSum N i cfg m := by
          rw [rgMidSum_pos_iff N i cfg hinv.pos_weight m]
          let q : Fin (G.degree m) := N.port m ⟨u, ((N.port u).symm ⟨p', hp⟩).2.symm⟩
          obtain ⟨hsym, hprev⟩ := port_symm_rev N u ⟨p', hp⟩
          refine ⟨q, c', ?_⟩
          dsimp only
          rw [hprev, hsym]
          exact hch
        have hm_step : (rgStep N i stepLvl M_thr cfg m).treeIn c' = true ∧
            (rgStep N i stepLvl M_thr cfg m).treeLevel c' ≤ stepLvl + 1 := by
          by_cases hm_in : (cfg m).treeIn c' = true
          · have hm_pres := rgStep_preserves_old_tree N i stepLvl M_thr cfg hm_in
            have hm_lvl := hinv.tree_level_le m c' hm_in
            exact ⟨hm_pres.1, by rw [hm_pres.2.2]; omega⟩
          · have hm_false : (cfg m).treeIn c' = false := Bool.eq_false_iff.2 hm_in
            have hm_add : rgAddedParent N i stepLvl M_thr cfg m = some (c', pw, stepLvl + 1) := by
              dsimp only [rgAddedParent]
              cases hcm : rgPropChoice N i cfg m with
              | some t =>
                dsimp only [rgPropChoice] at hcm
                split_ifs at hcm with hredm
                rw [hmb1] at hcm
                rcases Option.some.inj hcm with heq'
                subst heq'
                simp [hacc, hm_false]
              | none =>
                dsimp only
                rw [ite_eq_left hmid_pos, hmb1]
                simp [hacc, hm_false]
            dsimp only [rgStep]
            rw [hm_add]
            simp
        exact ⟨hnot', hacc, hp, hcid_uid, hm_step.1, by dsimp only [m] at hm_step; omega, le_rfl⟩
    | none =>
      rw [hch] at hadd; dsimp only at hadd
      split_ifs at hadd with hmid
      cases hb1 : rgBest1 N cfg u with
      | none => simp [hb1] at hadd
      | some cp =>
        rcases cp with ⟨c', p'⟩
        rw [hb1] at hadd; dsimp only at hadd
        split_ifs at hadd with hcond
        rcases Option.some.inj hadd with heq
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        rcases Bool.and_eq_true_iff.1 hcond with ⟨hacc, hnot⟩
        have hnot' : (cfg u).treeIn c' = false := by simpa using hnot
        obtain ⟨hp, _, hcl_w⟩ := rgBest1_spec N cfg hb1
        let w := ((N.port u).symm ⟨p', hp⟩).1
        have hw_in : (cfg w).treeIn c' = true := hinv.cluster_in_tree w c' hcl_w
        have hw_pres := rgStep_preserves_old_tree N i stepLvl M_thr cfg hw_in
        have hw_lvl : (cfg w).treeLevel c' ≤ stepLvl := hinv.tree_level_le w c' hw_in
        exact ⟨hnot', hacc, hp, hinv.cluster_uid w c' hcl_w, hw_pres.1,
          by rw [hw_pres.2.2]; omega, by omega⟩
  -- Helper: prefix bit preservation for any surviving vertex.
  have hbit_pres : ∀ u c', (rgStep N i stepLvl M_thr cfg u).cluster = some c' →
      ∃ c₀, (cfg u).cluster = some c₀ ∧ ∀ j < i, c'.testBit j = c₀.testBit j := by
    intro u c' hcl'
    dsimp only [rgStep] at hcl'
    cases hch : rgPropChoice N i cfg u with
    | some triple =>
      rcases triple with ⟨bh, c, p⟩
      rw [hch] at hcl'; dsimp only at hcl'
      split_ifs at hcl' with hacc
      rcases Option.some.inj hcl' with rfl
      have hred : isLivingRed i (cfg u) = true := by
        dsimp only [rgPropChoice] at hch; split_ifs at hch with h; exact h
      cases hcu : (cfg u).cluster with
      | none => simp [isLivingRed, hcu] at hred
      | some c₀ =>
        refine ⟨c₀, rfl, fun j hj ↦ ?_⟩
        obtain ⟨w, _, hcw, hed⟩ := rgPropChoice_target_active N i cfg hch
        by_contra hne
        have h3 := hinv.prefix_sep u w c₀ c hcu hcw ⟨j, hj, Ne.symm hne⟩
        have h23 : (2 : ℕ∞) < 3 := by decide
        exact not_le_of_gt (lt_of_le_of_lt hed h23) h3
    | none =>
      rw [hch] at hcl'; dsimp only at hcl'
      split_ifs at hcl'
      · cases hcu : (cfg u).cluster with
        | none => simp [hcu] at hcl'
        | some c₀ =>
          simp only [hcu, Option.some.injEq] at hcl'
          subst hcl'; exact ⟨c₀, rfl, fun _ _ ↦ rfl⟩
      · exact ⟨c', hcl', fun _ _ ↦ rfl⟩
  -- Build all 13 fields of `RGInvariant`.
  refine
    { static := hinv.static
      pos_weight := fun u c hcl' ↦ by
        obtain ⟨c₀, hcu, _⟩ := hbit_pres u c hcl'
        exact hinv.pos_weight u c₀ hcu
      cluster_uid := fun u c' hcl' ↦ by
        dsimp only [rgStep] at hcl'
        cases hch : rgPropChoice N i cfg u with
        | some triple =>
          rcases triple with ⟨bh, c, p⟩
          rw [hch] at hcl'; dsimp only at hcl'
          split_ifs at hcl'
          rcases Option.some.inj hcl' with rfl
          obtain ⟨w, _, hcw, _⟩ := rgPropChoice_target_active N i cfg hch
          exact hinv.cluster_uid w c hcw
        | none =>
          rw [hch] at hcl'; dsimp only at hcl'
          split_ifs at hcl'
          · cases hcu : (cfg u).cluster with
            | none => simp [hcu] at hcl'
            | some c₀ =>
              simp only [hcu, Option.some.injEq] at hcl'
              subst hcl'; exact hinv.cluster_uid u c₀ hcu
          · exact hinv.cluster_uid u c' hcl'
      tree_uid := fun u c ht' ↦ by
        dsimp only [rgStep] at ht'
        cases hadd : rgAddedParent N i stepLvl M_thr cfg u with
        | none => rw [hadd] at ht'; exact hinv.tree_uid u c ht'
        | some tr =>
          rcases tr with ⟨c₀, p₀, lvl₀⟩
          rw [hadd] at ht'; dsimp only at ht'
          split_ifs at ht' with heq
          · subst heq; exact (hadd_spec u c p₀ lvl₀ hadd).2.2.choose_spec.1
          · exact hinv.tree_uid u c ht'
      active_blue := fun u hact' ↦ by
        dsimp only [rgStep] at hact' ⊢
        cases hch : rgPropChoice N i cfg u with
        | some triple =>
          rcases triple with ⟨bh, c, p⟩
          rw [hch] at hact'; dsimp only at hact' ⊢
          split_ifs at hact' ⊢ with hacc
          obtain ⟨w, hact_w, hcw, _⟩ := rgPropChoice_target_active N i cfg hch
          obtain ⟨c', hcw', hblue⟩ := hinv.active_blue w hact_w
          rw [hcw] at hcw'; rcases Option.some.inj hcw' with rfl
          exact ⟨c, rfl, hblue⟩
        | none =>
          rw [hch] at hact'; dsimp only at hact' ⊢
          split_ifs at hact' ⊢ with hact0
          · cases hcu : (cfg u).cluster with
            | none => rw [hcu] at hact'; simp at hact'
            | some c₀ =>
              obtain ⟨c', hcu', hblue⟩ := hinv.active_blue u hact0
              rw [hcu] at hcu'; rcases Option.some.inj hcu' with rfl
              simp [hblue]
          · exact absurd hact' hact0
      active_sync := fun u v c hu hv ↦ by
        have hchar : ∀ z, (rgStep N i stepLvl M_thr cfg z).cluster = some c →
            (rgStep N i stepLvl M_thr cfg z).active =
              if ∃ w, (cfg w).cluster = some c ∧ (cfg w).active = true then
                rgAccept N i M_thr cfg c
              else false := by
          intro z hz
          dsimp only [rgStep] at hz ⊢
          cases hch : rgPropChoice N i cfg z with
          | some triple =>
            rcases triple with ⟨bh, c₀, p⟩
            rw [hch] at hz; dsimp only at hz ⊢
            by_cases hacc : rgAccept N i M_thr cfg c₀ = true
            · rw [ite_eq_left hacc] at hz ⊢
              rcases Option.some.inj hz with rfl
              obtain ⟨w, hact_w, hcw, _⟩ := rgPropChoice_target_active N i cfg hch
              rw [ite_eq_left ⟨w, hcw, hact_w⟩, hacc]
            · rw [ite_eq_right hacc] at hz; simp at hz
          | none =>
            rw [hch] at hz; dsimp only at hz ⊢
            by_cases hact0 : (cfg z).active = true
            · rw [ite_eq_left hact0] at hz ⊢
              cases hcz : (cfg z).cluster with
              | none => rw [hcz] at hz; simp at hz
              | some c₀ =>
                rw [hcz] at hz
                simp only [Option.some.injEq] at hz
                subst hz
                rw [ite_eq_left ⟨z, hcz, hact0⟩]
            · rw [ite_eq_right hact0] at hz ⊢
              have hno : ¬∃ w, (cfg w).cluster = some c ∧ (cfg w).active = true := by
                rintro ⟨w, hcw, hact_w⟩
                have hsync := hinv.active_sync z w c hz hcw
                rw [hact_w] at hsync; exact hact0 hsync
              rw [ite_eq_right hno]
              exact Bool.eq_false_iff.2 hact0
        rw [hchar u hu, hchar v hv]
      cluster_in_tree := fun u c' hcl' ↦ by
        dsimp only [rgStep] at hcl'
        cases hch : rgPropChoice N i cfg u with
        | some triple =>
          rcases triple with ⟨bh, c, p⟩
          rw [hch] at hcl'; dsimp only at hcl'
          split_ifs at hcl' with hacc
          rcases Option.some.inj hcl' with rfl
          by_cases hin : (cfg u).treeIn c = true
          · exact (rgStep_preserves_old_tree N i stepLvl M_thr cfg hin).1
          · have hfalse : (cfg u).treeIn c = false := Bool.eq_false_iff.2 hin
            have hadd : ∃ p' lvl', rgAddedParent N i stepLvl M_thr cfg u = some (c, p', lvl') := by
              dsimp only [rgAddedParent]; rw [hch]
              cases bh <;> simp [hacc, hfalse]
            obtain ⟨p', lvl', hadd⟩ := hadd
            dsimp only [rgStep]; rw [hadd]; simp
        | none =>
          rw [hch] at hcl'; dsimp only at hcl'
          have hcu : (cfg u).cluster = some c' := by
            split_ifs at hcl'
            · cases h0 : (cfg u).cluster with
              | none => simp [h0] at hcl'
              | some c₀ => simp only [h0, Option.some.injEq] at hcl'; exact congrArg some hcl'
            · exact hcl'
          exact (rgStep_preserves_old_tree N i stepLvl M_thr cfg
            (hinv.cluster_in_tree u c' hcu)).1
      tree_root := fun r ↦ by
        obtain ⟨hr_in, hr_par, hr_lvl⟩ := hinv.tree_root r
        have hpres := rgStep_preserves_old_tree N i stepLvl M_thr cfg hr_in
        exact ⟨hpres.1, hpres.2.1.trans hr_par, hpres.2.2.trans hr_lvl⟩
      tree_out := fun u c hout' ↦ by
        dsimp only [rgStep] at hout' ⊢
        cases hadd : rgAddedParent N i stepLvl M_thr cfg u with
        | none => rw [hadd] at hout'; exact hinv.tree_out u c hout'
        | some tr =>
          rcases tr with ⟨c₀, p₀, lvl₀⟩
          rw [hadd] at hout'; dsimp only at hout' ⊢
          split_ifs at hout' ⊢ with heq
          exact hinv.tree_out u c hout'
      tree_parent := fun r u ht' hne ↦ by
        by_cases hold : (cfg u).treeIn (x r).uid = true
        · have hu_pres := rgStep_preserves_old_tree N i stepLvl M_thr cfg hold
          obtain ⟨p, hpar, hwin, hwlvl, hulvl⟩ := hinv.tree_parent r u hold hne
          have hw_pres := rgStep_preserves_old_tree N i stepLvl M_thr cfg hwin
          refine ⟨p, hu_pres.2.1.trans hpar, hw_pres.1, ?_, ?_⟩
          · rw [hw_pres.2.2, hu_pres.2.2]; exact hwlvl
          · rw [hu_pres.2.2]; omega
        · dsimp only [rgStep] at ht'
          cases hadd : rgAddedParent N i stepLvl M_thr cfg u with
          | none => rw [hadd] at ht'; exact absurd ht' hold
          | some tr =>
            rcases tr with ⟨c₀, p₀, lvl₀⟩
            rw [hadd] at ht'; dsimp only at ht'
            split_ifs at ht' with heq
            · subst heq
              obtain ⟨_, _, hp, _, hw_in', hw_lvl', hlvl_le⟩ :=
                hadd_spec u (x r).uid p₀ lvl₀ hadd
              have hu_par : (rgStep N i stepLvl M_thr cfg u).treeParent (x r).uid = some p₀ := by
                dsimp only [rgStep]; rw [hadd]; simp
              have hu_lvl : (rgStep N i stepLvl M_thr cfg u).treeLevel (x r).uid = lvl₀ := by
                dsimp only [rgStep]; rw [hadd]; simp
              refine ⟨⟨p₀, hp⟩, hu_par, hw_in', ?_, ?_⟩
              · rw [hu_lvl]; exact hw_lvl'
              · rw [hu_lvl]; exact hlvl_le
            · exact absurd ht' hold
      tree_level_le := fun u c ht' ↦ by
        dsimp only [rgStep] at ht' ⊢
        cases hadd : rgAddedParent N i stepLvl M_thr cfg u with
        | none =>
          rw [hadd] at ht'
          exact (hinv.tree_level_le u c ht').trans (Nat.le_add_right stepLvl 2)
        | some tr =>
          rcases tr with ⟨c₀, p₀, lvl₀⟩
          rw [hadd] at ht'; dsimp only at ht' ⊢
          split_ifs at ht' ⊢ with heq
          · subst heq; exact (hadd_spec u c p₀ lvl₀ hadd).2.2.choose_spec.2.2.2
          · exact (hinv.tree_level_le u c ht').trans (Nat.le_add_right stepLvl 2)
      edge_trees := fun u p ↦ by
        let w := ((N.port u).symm p).1
        let p_rev := (N.port w ⟨u, ((N.port u).symm p).2.symm⟩).val
        obtain ⟨hpw_old, hmem_old⟩ := hinv.edge_trees u p
        have hpw_opt : ∀ oc l, l.Pairwise (· < ·) → (insertOptNatUnique oc l).Pairwise (· < ·) := by
          intro oc l hl; cases oc <;> [exact hl; exact pairwise_lt_insertNatUnique hl]
        have hmem_opt : ∀ oc l c, c ∈ insertOptNatUnique oc l ↔ oc = some c ∨ c ∈ l := by
          intro oc l c
          cases oc with
          | none => simp [insertOptNatUnique]
          | some c₀ => simp only [insertOptNatUnique, mem_insertNatUnique, Option.some.injEq]; tauto
        refine ⟨hpw_opt _ _ (hpw_opt _ _ hpw_old), fun c ↦ ?_⟩
        dsimp only [rgStep]
        rw [dite_eq_left p.isLt, hmem_opt, hmem_opt, hmem_old c]
        have hpar_iff : ∀ (z : V) (pz : ℕ),
            (match rgAddedParent N i stepLvl M_thr cfg z with
             | some (c₀, p₀, _) => if c = c₀ then some p₀ else (cfg z).treeParent c
             | none => (cfg z).treeParent c) = some pz ↔
            ((match rgAddedParent N i stepLvl M_thr cfg z with
              | some (c₀, p₀, _) => if p₀ = pz then some c₀ else none
              | none => none) = some c ∨ (cfg z).treeParent c = some pz) := by
          intro z pz
          cases hza : rgAddedParent N i stepLvl M_thr cfg z with
          | none => simp
          | some tr =>
            rcases tr with ⟨c₀, p₀, lvl₀⟩
            by_cases hc0 : c = c₀
            · subst hc0
              have hout := (hadd_spec z c p₀ lvl₀ hza).1
              have hpar0 := hinv.tree_out z c hout
              simp only [↓reduceIte, Option.some.injEq, hpar0, reduceCtorEq, or_false]
              by_cases hp0 : p₀ = pz <;> simp [hp0]
            · simp only [hc0, ↓reduceIte]
              by_cases hp0 : p₀ = pz <;> simp [hp0, Ne.symm hc0]
        rw [hpar_iff u p.val, hpar_iff w p_rev]
        tauto
      prefix_sep := fun u v c₁ c₂ hu hv hdiff ↦ by
        obtain ⟨c₁₀, hu₀, hb₁⟩ := hbit_pres u c₁ hu
        obtain ⟨c₂₀, hv₀, hb₂⟩ := hbit_pres v c₂ hv
        rcases hdiff with ⟨j, hj, hne⟩
        refine hinv.prefix_sep u v c₁₀ c₂₀ hu₀ hv₀ ⟨j, hj, ?_⟩
        rwa [← hb₁ j hj, ← hb₂ j hj] }

end Papers.arxiv_2011_10014
