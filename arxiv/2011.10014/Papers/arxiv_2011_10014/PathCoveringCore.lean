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

public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.PathCountingCore

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Foundations for Deterministic Short-Augmenting-Path Covering (Lemmas 3.3 & 3.4)

Provides the pure graph-theoretic and set-cover charging core underlying Lemmas 3.3
(`lemma:onephase`) and 3.4 (`lemma:S1bound`) of Faour–Kuhn (2020):

1. Matching-closed vertex deletion (`deleteVertsSubgraph`, `deleteVertsMatching`), proving that
   deleting both endpoints of every selected matching edge creates no new unmatched vertices,
   preserves `HasNoShorterAugPath`, restricts length-`d` augmenting paths by simple avoidance, and
   keeps every vertex on a surviving length-`d` augmenting path in the exact same alternating BFS
   layer.
2. Bridge between `IsAugPathOfLen` / `HasNoShorterAugPath` and `Berge`'s `IsAugmentingPath` /
   `HasNoShortAugmentingPath`.
3. Maximal vertex-disjoint augmenting-path packing bound: if `M` is a `(1 - δ)`-approximate
   matching of bipartite `H`, then there exists a set `S'` of at most `((d + 3) / 2) * δ * OPT_H`
   cover representatives hitting every augmenting path of length `d`.
4. Exact 2-relaxed greedy set-cover charging lemma via `harmonic_le_one_add_log`: any sequence of
   2-relaxed greedy picks over sets of size at most `s` has length at most
   `2 * (1 + Real.log s) * |S*|`.
-/

namespace Papers.arxiv_2011_10014

public section

/-! ### Matching-Closed Vertex Deletion -/

/-- Subgraph obtained from `H` by removing all vertices in `S` and all edges incident to `S`. -/
@[expose] def deleteVertsSubgraph {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (S : Set V) : G.Subgraph where
  verts := H.verts \ S
  Adj u v := H.Adj u v ∧ u ∉ S ∧ v ∉ S
  adj_sub h := H.adj_sub h.1
  edge_vert h := ⟨H.edge_vert h.1, h.2.1⟩
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Vertex set of `deleteVertsSubgraph`. -/
theorem deleteVertsSubgraph_verts {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (S : Set V) : (deleteVertsSubgraph H S).verts = H.verts \ S := rfl

/-- Adjacency of `deleteVertsSubgraph`. -/
theorem deleteVertsSubgraph_adj {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (S : Set V) (u v : V) :
    (deleteVertsSubgraph H S).Adj u v ↔ H.Adj u v ∧ u ∉ S ∧ v ∉ S := Iff.rfl

/-- Deleting the empty set leaves `H` unchanged. -/
theorem deleteVertsSubgraph_empty {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    deleteVertsSubgraph H ∅ = H := by
  ext a b <;> simp [deleteVertsSubgraph]

/-- Iterated vertex deletion equals deleting the union. -/
theorem deleteVertsSubgraph_deleteVertsSubgraph {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (S T : Set V) :
    deleteVertsSubgraph (deleteVertsSubgraph H S) T = deleteVertsSubgraph H (S ∪ T) := by
  ext a b <;> simp only [deleteVertsSubgraph, Set.mem_sdiff, Set.mem_union] <;> tauto

/-- A vertex set `S` is matching-closed for `M` if every edge of `M` has either both endpoints in
`S` or neither endpoint in `S`. -/
@[expose] def IsMatchingClosed {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (S : Set V) : Prop :=
  ∀ u v : V, M.Adj u v → (u ∈ S ↔ v ∈ S)

/-- Induced matching obtained from `M` on `H` by deleting all vertices in `S`. -/
@[expose] def deleteVertsMatching {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (M : H.spanningCoe.Subgraph) (S : Set V) :
    (deleteVertsSubgraph H S).spanningCoe.Subgraph where
  verts := M.verts \ S
  Adj u v := M.Adj u v ∧ u ∉ S ∧ v ∉ S
  adj_sub h := ⟨M.adj_sub h.1, h.2.1, h.2.2⟩
  edge_vert h := ⟨M.edge_vert h.1, h.2.1⟩
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Vertex set of `deleteVertsMatching`. -/
theorem deleteVertsMatching_verts {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (M : H.spanningCoe.Subgraph) (S : Set V) :
    (deleteVertsMatching H M S).verts = M.verts \ S := rfl

/-- Adjacency of `deleteVertsMatching`. -/
theorem deleteVertsMatching_adj {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (M : H.spanningCoe.Subgraph) (S : Set V) (u v : V) :
    (deleteVertsMatching H M S).Adj u v ↔ M.Adj u v ∧ u ∉ S ∧ v ∉ S := Iff.rfl

/-- Deleting a matching-closed vertex set preserves `IsMatching`. -/
theorem deleteVertsMatching_isMatching {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {M : H.spanningCoe.Subgraph} {S : Set V}
    (hM : M.IsMatching) (hcl : IsMatchingClosed M S) :
    (deleteVertsMatching H M S).IsMatching := by
  intro u ⟨huM, huS⟩
  obtain ⟨v, huv, huniq⟩ := hM huM
  have hvS : v ∉ S := fun hv ↦ huS ((hcl u v huv).2 hv)
  refine ⟨v, ⟨huv, huS, hvS⟩, fun w hw ↦ huniq w hw.1⟩

/-- Deleting a vertex set preserves bipartition validity. -/
theorem deleteVertsSubgraph_bip {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v) (S : Set V) :
    ∀ u v, (deleteVertsSubgraph H S).Adj u v → side u ≠ side v :=
  fun u v h ↦ hbip u v h.1

/-- Deleting a vertex set does not increase maximum degree. -/
theorem deleteVertsSubgraph_deg_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {Δ : ℕ}
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ)
    (S : Set V) :
    ∀ w : V, (by classical exact
      (Finset.univ.filter fun u ↦ (deleteVertsSubgraph H S).Adj w u).card) ≤ Δ := by
  classical
  intro w
  refine le_trans (Finset.card_le_card ?_) (hΔ w)
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.1

/-- Under vertex deletion `S`, a sequence `p : Fin (d' + 1) → V` is an augmenting path of
length `d'` in `(H \ S, M \ S)` if and only if it is an augmenting path of length `d'` in `(H, M)`
whose vertices all avoid `S`. -/
theorem isAugPathOfLen_deleteVerts_iff {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph}
    (S : Set V) {d' : ℕ} (hd' : 1 ≤ d') (p : Fin (d' + 1) → V) :
    IsAugPathOfLen (deleteVertsSubgraph H S) side (deleteVertsMatching H M S) d' p ↔
      IsAugPathOfLen H side M d' p ∧ ∀ j : Fin (d' + 1), p j ∉ S := by
  have hmem_M : ∀ x ∉ S, x ∈ (deleteVertsMatching H M S).verts ↔ x ∈ M.verts := by
    intro x hx; simp [deleteVertsMatching, hx]
  constructor
  · rintro ⟨hinj, hadj, hs0, hu0, hsd, hud, heven, hodd⟩
    have havoid : ∀ j : Fin (d' + 1), p j ∉ S := by
      intro ⟨j, hj⟩
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : (⟨0, by omega⟩ : Fin d').castSucc = ⟨0, hj⟩ := Fin.ext rfl
        rw [← h0]; exact (hadj ⟨0, by omega⟩).2.1
      · have h1 : (⟨j - 1, by omega⟩ : Fin d').succ = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
        rw [← h1]; exact (hadj ⟨j - 1, by omega⟩).2.2
    refine ⟨⟨hinj, fun i ↦ (hadj i).1, hs0, ?_, hsd, ?_, fun i hi hM ↦ ?_, fun i hi ↦ ?_⟩, havoid⟩
    · exact fun h ↦ hu0 ((hmem_M _ (havoid 0)).2 h)
    · exact fun h ↦ hud ((hmem_M _ (havoid ⟨d', Nat.lt_succ_self d'⟩)).2 h)
    · exact heven i hi ⟨hM, havoid i.castSucc, havoid i.succ⟩
    · exact (hodd i hi).1
  · rintro ⟨⟨hinj, hadj, hs0, hu0, hsd, hud, heven, hodd⟩, havoid⟩
    refine ⟨hinj, fun i ↦ ⟨hadj i, havoid i.castSucc, havoid i.succ⟩, hs0, ?_, hsd, ?_,
      fun i hi hM ↦ heven i hi hM.1, fun i hi ↦ ⟨hodd i hi, havoid i.castSucc, havoid i.succ⟩⟩
    · exact fun h ↦ hu0 ((hmem_M _ (havoid 0)).1 h)
    · exact fun h ↦ hud ((hmem_M _ (havoid ⟨d', Nat.lt_succ_self d'⟩)).1 h)

/-- Vertex deletion preserves `HasNoShorterAugPath`. -/
theorem hasNoShorterAugPath_deleteVerts {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph}
    (S : Set V) {d : ℕ}
    (hno : HasNoShorterAugPath H side M d) :
    HasNoShorterAugPath (deleteVertsSubgraph H S) side (deleteVertsMatching H M S) d := by
  intro d' hd' hodd ⟨p, hp⟩
  have h1 : 1 ≤ d' := by omega
  exact hno d' hd' hodd ⟨p, ((isAugPathOfLen_deleteVerts_iff S h1 p).1 hp).1⟩

/-- Exact formula for `augPathCount` after vertex deletion `S`. -/
theorem augPathCount_deleteVerts_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph}
    (S : Set V) {d : ℕ} (hd : 1 ≤ d) (v : V) :
    augPathCount (deleteVertsSubgraph H S) side (deleteVertsMatching H M S) d v =
      (by classical exact (Finset.univ.filter fun p : Fin (d + 1) → V ↦
        IsAugPathOfLen H side M d p ∧ (∀ j : Fin (d + 1), p j ∉ S) ∧ ∃ j, p j = v).card) := by
  classical
  rw [augPathCount_eq_card]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isAugPathOfLen_deleteVerts_iff S hd p, and_assoc]

/-- **Layer Stability**: if `v` still lies on at least one length-`d` augmenting path after
vertex deletion `S`, then `v` belongs to the exact same alternating BFS layer `k` in
`(H \ S, M \ S)` as in `(H, M)`. -/
theorem altLayer_deleteVerts_iff_of_augPathCount_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph} (S : Set V)
    {d : ℕ} (hd_odd : d % 2 = 1) (hno : HasNoShorterAugPath H side M d) {v : V}
    (hpos : 0 < augPathCount (deleteVertsSubgraph H S) side (deleteVertsMatching H M S) d v)
    {k : ℕ} :
    altLayer (deleteVertsSubgraph H S) side (deleteVertsMatching H M S) k v ↔
      altLayer H side M k v := by
  classical
  rw [augPathCount_eq_card, Finset.card_pos] at hpos
  obtain ⟨p, hp⟩ := hpos
  obtain ⟨hp_del, j, hj⟩ := (Finset.mem_filter.1 hp).2
  have hp_orig : IsAugPathOfLen H side M d p :=
    ((isAugPathOfLen_deleteVerts_iff S (by omega) p).1 hp_del).1
  have hlay_del := ((isAugPathOfLen_iff_layered (deleteVertsSubgraph_bip hbip S) hd_odd
    (hasNoShorterAugPath_deleteVerts S hno) p).1 hp_del).1 j
  have hlay_orig := ((isAugPathOfLen_iff_layered hbip hd_odd hno p).1 hp_orig).1 j
  rw [hj] at hlay_del hlay_orig
  constructor
  · intro hk_del
    have hkeq : k = j.val := by
      by_contra hne; exact altLayer_disjoint hne hk_del hlay_del
    exact hkeq ▸ hlay_orig
  · intro hk_orig
    have hkeq : k = j.val := by
      by_contra hne; exact altLayer_disjoint hne hk_orig hlay_orig
    exact hkeq ▸ hlay_del

/-! ### Bridge Between `IsAugPathOfLen` and `Berge`'s `IsAugmentingPath` -/

/-- Convert a sequence `p : Fin (k + 1) → V` with adjacent consecutive vertices into a walk
in `H.spanningCoe`. -/
@[expose] def walkOfSeq {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} :
    ∀ (k : ℕ) (p : Fin (k + 1) → V),
      (∀ i : Fin k, H.Adj (p i.castSucc) (p i.succ)) →
      H.spanningCoe.Walk (p 0) (p ⟨k, Nat.lt_succ_self k⟩)
  | 0, _, _ => SimpleGraph.Walk.nil
  | k + 1, p, hadj =>
    SimpleGraph.Walk.cons (show H.spanningCoe.Adj (p 0) (p (0 : Fin (k + 1)).succ) from hadj 0)
      (walkOfSeq k (fun i ↦ p i.succ) (fun i ↦ hadj i.succ))

private theorem walkOfSeq_support {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} :
    ∀ (k : ℕ) (p : Fin (k + 1) → V) (hadj : ∀ i : Fin k, H.Adj (p i.castSucc) (p i.succ)),
      (walkOfSeq k p hadj).support = (List.finRange (k + 1)).map p
  | 0, p, _ => by
    rw [walkOfSeq, SimpleGraph.Walk.support_nil, List.finRange_succ, List.finRange_zero]
    simp
  | k + 1, p, hadj => by
    change (SimpleGraph.Walk.cons
      (show H.spanningCoe.Adj (p 0) (p (0 : Fin (k + 1)).succ) from hadj 0)
      (walkOfSeq k (fun i ↦ p i.succ) (fun i ↦ hadj i.succ))).support = _
    rw [SimpleGraph.Walk.support_cons, walkOfSeq_support k]
    rw [List.finRange_succ (n := k + 1), List.map_cons, List.map_map]
    rfl

private theorem walkOfSeq_edges {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} :
    ∀ (k : ℕ) (p : Fin (k + 1) → V) (hadj : ∀ i : Fin k, H.Adj (p i.castSucc) (p i.succ)),
      (walkOfSeq k p hadj).edges =
        (List.finRange k).map (fun i : Fin k ↦ s(p i.castSucc, p i.succ))
  | 0, _, _ => by rw [walkOfSeq, SimpleGraph.Walk.edges_nil, List.finRange_zero]; rfl
  | k + 1, p, hadj => by
    change (SimpleGraph.Walk.cons
      (show H.spanningCoe.Adj (p 0) (p (0 : Fin (k + 1)).succ) from hadj 0)
      (walkOfSeq k (fun i ↦ p i.succ) (fun i ↦ hadj i.succ))).edges = _
    rw [SimpleGraph.Walk.edges_cons, walkOfSeq_edges k, List.finRange_succ,
      List.map_cons, List.map_map]
    rfl

/-- Every `IsAugPathOfLen H side M d p` (for odd `d`) yields a `Berge` augmenting path of length
`d` whose support is `{p i | i : Fin (d + 1)}`. -/
theorem walkOfSeq_isAugmentingPath {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {side : V → Bool} {M : H.spanningCoe.Subgraph} {d : ℕ} (hd_odd : d % 2 = 1)
    {p : Fin (d + 1) → V} (hp : IsAugPathOfLen H side M d p) :
    M.IsAugmentingPath (walkOfSeq d p hp.2.1) := by
  obtain ⟨hinj, hadj, hs0, hu0, hsd, hud, heven, hodd⟩ := hp
  have hne : p 0 ≠ p ⟨d, Nat.lt_succ_self d⟩ := by
    intro h
    have hval := congrArg Fin.val (hinj h)
    have h0 : (0 : Fin (d + 1)).val = 0 := rfl
    rw [h0] at hval
    dsimp only at hval
    omega
  refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, hne, hu0, hud, ?_⟩
  · rw [walkOfSeq_support]
    exact (List.nodup_finRange (d + 1)).map hinj
  · intro x y z hyz hxy hxz
    have hedge : ∀ a b, (walkOfSeq d p hadj).toSubgraph.Adj a b ↔
        ∃ i : Fin d, (p i.castSucc = a ∧ p i.succ = b) ∨ (p i.castSucc = b ∧ p i.succ = a) := by
      intro a b
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, walkOfSeq_edges, List.mem_map]
      simp only [List.mem_finRange, true_and, Sym2.eq_iff]
    obtain ⟨i, hi⟩ := (hedge x y).1 hxy
    obtain ⟨j, hj⟩ := (hedge x z).1 hxz
    have hM_edge : ∀ t : Fin d, M.Adj (p t.castSucc) (p t.succ) ↔ t.val % 2 = 1 := by
      intro t
      rcases Nat.mod_two_eq_zero_or_one t.val with ht | ht
      · simp [ht, heven t ht]
      · simp [ht, hodd t ht]
    have hM_xy : M.Adj x y ↔ i.val % 2 = 1 := by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hM_edge i
      · rw [M.adj_comm]; exact hM_edge i
    have hM_xz : M.Adj x z ↔ j.val % 2 = 1 := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hM_edge j
      · rw [M.adj_comm]; exact hM_edge j
    have hij_ne : i ≠ j := by
      intro h; subst h
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hyz (h2.symm.trans h4)
      · have := congrArg Fin.val (hinj (h1.trans h4.symm)); dsimp at this; omega
      · have := congrArg Fin.val (hinj (h2.trans h3.symm)); dsimp at this; omega
      · exact hyz (h1.symm.trans h3)
    have hpar_ne : i.val % 2 ≠ j.val % 2 := by
      rcases hi with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hj with ⟨h3, _⟩ | ⟨_, h4⟩
      · have := congrArg Fin.val (hinj (h1.trans h3.symm))
        exact absurd (Fin.ext (by simpa using this)) hij_ne
      · have := congrArg Fin.val (hinj (h1.trans h4.symm)); dsimp at this; omega
      · have := congrArg Fin.val (hinj (h2.trans h3.symm)); dsimp at this; omega
      · have := congrArg Fin.val (hinj (h2.trans h4.symm)); dsimp at this
        exact absurd (Fin.ext (by omega)) hij_ne
    change M.Adj x y ↔ ¬ M.Adj x z
    rw [hM_xy, hM_xz]
    rcases Nat.mod_two_eq_zero_or_one i.val with hi2 | hi2 <;>
      rcases Nat.mod_two_eq_zero_or_one j.val with hj2 | hj2 <;> simp_all

/-- Every consecutive pair along a walk is adjacent in `p.toSubgraph`. -/
private theorem walk_getVert_adj_toSubgraph {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), i < p.length →
      p.toSubgraph.Adj (p.getVert i) (p.getVert (i + 1))
  | _, _, .nil, _, hi => nomatch hi
  | _, _, .cons h q, 0, _ => by
    rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ,
      SimpleGraph.Walk.getVert_zero]
    exact List.mem_cons_self ..
  | _, _, .cons h q, i + 1, hi => by
    rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
    exact List.mem_cons_of_mem _
      (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.1
        (walk_getVert_adj_toSubgraph q i (by simpa using hi)))

/-- Bridge from `HasNoShorterAugPath H side M (2 * k + 1)` to
`HasNoShortAugmentingPath M (2 * k - 1)` on `H.spanningCoe` (for bipartite `H` and `k ≥ 1`). -/
theorem hasNoShortAugmentingPath_of_hasNoShorterAugPath {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph} {k : ℕ}
    (hno : HasNoShorterAugPath H side M (2 * k + 1)) :
    HasNoShortAugmentingPath M (2 * k - 1) := by
  intro u v p hp
  by_contra hle
  push Not at hle
  have hlen_pos : 0 < p.length := by
    by_contra h0; exact hp.not_nil (SimpleGraph.Walk.length_eq_zero_iff.1 (by omega))
  have halt : ∀ i : ℕ, i < p.length →
      (i % 2 = 0 → ¬ M.Adj (p.getVert i) (p.getVert (i + 1))) ∧
      (i % 2 = 1 → M.Adj (p.getVert i) (p.getVert (i + 1))) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun _ hM ↦ hp.start_notMem ?_, fun h ↦ by omega⟩
      have h0 : p.getVert 0 = u := p.getVert_zero
      rw [h0] at hM; exact M.edge_vert hM
    | succ i ih =>
      intro hi
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hsub1 : p.toSubgraph.Adj (p.getVert (i + 1)) (p.getVert i) :=
        (walk_getVert_adj_toSubgraph p i (by omega)).symm
      have hsub2 : p.toSubgraph.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
        walk_getVert_adj_toSubgraph p (i + 1) hi
      have hne_prev : p.getVert (i + 2) ≠ p.getVert i := by
        intro heq
        have hinj := hp.isPath.getVert_injOn
        have h1 : i + 2 ∈ Set.Iic p.length := by change i + 2 ≤ p.length; omega
        have h2 : i ∈ Set.Iic p.length := by change i ≤ p.length; omega
        have := hinj h1 h2 heq; omega
      have hiff := hp.isAlternating hne_prev hsub2 hsub1
      change M.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) ↔
        ¬ M.Adj (p.getVert (i + 1)) (p.getVert i) at hiff
      have hcomm : M.Adj (p.getVert (i + 1)) (p.getVert i) ↔
          M.Adj (p.getVert i) (p.getVert (i + 1)) := M.adj_comm _ _
      rw [hcomm] at hiff
      rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
      · refine ⟨fun h ↦ by omega, fun _ ↦ hiff.2 (ih0 hi2)⟩
      · refine ⟨fun _ ↦ fun hM ↦ (hiff.1 hM) (ih1 hi2), fun h ↦ by omega⟩
  have hlen_odd : p.length % 2 = 1 := by
    by_contra hev
    have hlast_odd : (p.length - 1) % 2 = 1 := by omega
    have hM := (halt (p.length - 1) (by omega)).2 hlast_odd
    have hget : p.getVert (p.length - 1 + 1) = v := by
      rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length]
    rw [hget] at hM
    exact hp.end_notMem (M.edge_vert hM.symm)
  have hside_parity : ∀ i ≤ p.length, side (p.getVert i) =
      if i % 2 = 0 then side u else !side u := by
    intro i hi
    induction i with
    | zero => simp [p.getVert_zero]
    | succ i ih =>
      have hprev := ih (by omega)
      have hne := hbip _ _ (p.adj_getVert_succ hi)
      rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
      · have h2' : (i + 1) % 2 ≠ 0 := by omega
        simp only [h2, ↓reduceIte] at hprev; simp only [h2', ↓reduceIte]
        cases hsu : side u <;> cases hsv : side (p.getVert (i + 1)) <;> simp_all
      · have h2' : (i + 1) % 2 = 0 := by omega
        have h2n : i % 2 ≠ 0 := by omega
        simp only [h2n, ↓reduceIte] at hprev; simp only [h2', ↓reduceIte]
        cases hsu : side u <;> cases hsv : side (p.getVert (i + 1)) <;> simp_all
  have hside_v : side v = !side u := by
    have hthis := hside_parity p.length le_rfl
    have hne0 : p.length % 2 ≠ 0 := by omega
    simp only [p.getVert_length, hne0, ↓reduceIte] at hthis
    exact hthis
  have hmk : ∀ (a b : V) (q : H.spanningCoe.Walk a b) (_hq : M.IsAugmentingPath q)
      (_hql : q.length = p.length) (_hsq : side (q.getVert 0) = false)
      (_hsqv : side (q.getVert q.length) = true)
      (_hqalt : ∀ i : ℕ, i < q.length →
        (i % 2 = 0 → ¬ M.Adj (q.getVert i) (q.getVert (i + 1))) ∧
        (i % 2 = 1 → M.Adj (q.getVert i) (q.getVert (i + 1)))),
      False := by
    intro a b q hq hql hsq hsqv hqalt
    apply hno q.length (by omega) (by omega)
    refine ⟨fun i : Fin (q.length + 1) ↦ q.getVert i.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact Fin.ext
        (hq.isPath.getVert_injOn (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 j.isLt) hij)
    · intro i; exact q.adj_getVert_succ i.isLt
    · exact hsq
    · simpa [q.getVert_zero] using hq.start_notMem
    · exact hsqv
    · simpa [q.getVert_length] using hq.end_notMem
    · intro i hi; exact (hqalt i.val i.isLt).1 hi
    · intro i hi; exact (hqalt i.val i.isLt).2 hi
  cases hsu : side u
  · exact hmk u v p hp rfl (by simpa [p.getVert_zero] using hsu)
      (by simpa [p.getVert_length, hsu] using hside_v) halt
  · have hrev_aug : M.IsAugmentingPath p.reverse :=
      ⟨hp.isPath.reverse, hp.ne.symm, hp.end_notMem, hp.start_notMem,
        by simpa [SimpleGraph.Walk.toSubgraph_reverse] using hp.isAlternating⟩
    have hrev_alt : ∀ i : ℕ, i < p.reverse.length →
        (i % 2 = 0 → ¬ M.Adj (p.reverse.getVert i) (p.reverse.getVert (i + 1))) ∧
        (i % 2 = 1 → M.Adj (p.reverse.getVert i) (p.reverse.getVert (i + 1))) := by
      intro i hi
      have hi_lt : i < p.length := by simpa using hi
      have h1 : p.reverse.getVert i = p.getVert (p.length - i) := p.getVert_reverse i
      have h2 : p.reverse.getVert (i + 1) = p.getVert (p.length - (i + 1)) :=
        p.getVert_reverse (i + 1)
      have hidx : p.length - (i + 1) + 1 = p.length - i := by omega
      rw [h1, h2, ← hidx, M.adj_comm]
      have horig := halt (p.length - (i + 1)) (by omega)
      refine ⟨fun hev ↦ horig.1 (by omega), fun hod ↦ horig.2 (by omega)⟩
    exact hmk v u p.reverse hrev_aug p.length_reverse
      (by simpa [p.reverse.getVert_zero, hsu] using hside_v)
      (by rw [p.reverse.getVert_length]; exact hsu) hrev_alt

/-! ### Matching Cardinality and Maximal Packing Bound -/

/-- For any matching `M` of a finite graph `G`, `M.verts.ncard = 2 * M.edgeFinset.card`. -/
theorem ncard_verts_eq_two_mul_card_edgeFinset {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) [Fintype M.edgeSet] :
    M.verts.ncard = 2 * M.edgeFinset.card := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg : ∀ v ∈ M.verts.toFinset, M.spanningCoe.degree v = 1 := by
    intro v hv
    obtain ⟨w, hvw, huniq⟩ := hM (Set.mem_toFinset.1 hv)
    have hset : M.spanningCoe.neighborFinset v = {w} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq x h, fun h ↦ h ▸ hvw⟩
    rw [SimpleGraph.degree, hset, Finset.card_singleton]
  have hsum_deg : ∑ v ∈ M.verts.toFinset, M.spanningCoe.degree v =
      ∑ v : V, M.spanningCoe.degree v := by
    refine Finset.sum_subset (Finset.subset_univ M.verts.toFinset) fun v _ hv ↦ ?_
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hadj : M.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    exact hv (Set.mem_toFinset.2 (M.edge_vert hadj))
  have hhand : ∑ v : V, M.spanningCoe.degree v = 2 * M.spanningCoe.edgeFinset.card :=
    M.spanningCoe.sum_degrees_eq_twice_card_edges
  have hedge : M.spanningCoe.edgeFinset.card = M.edgeFinset.card := by
    congr 1; ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.Subgraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b => rfl
  have hverts : M.verts.ncard = M.verts.toFinset.card := Set.ncard_eq_toFinset_card' M.verts
  rw [hverts, ← hedge, ← hhand, ← hsum_deg]
  calc M.verts.toFinset.card = ∑ _v ∈ M.verts.toFinset, 1 := by simp
    _ = ∑ v ∈ M.verts.toFinset, M.spanningCoe.degree v :=
        Finset.sum_congr rfl fun v hv ↦ (hdeg v hv).symm

/-- Augmenting a matching along a list of pairwise vertex-disjoint length-`d` augmenting paths
yields a matching with `|M| + L.length` edges. -/
theorem exists_augmented_matching_of_disjoint_paths {V : Type*} [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {d : ℕ} (hd_odd : d % 2 = 1) :
    ∀ (L : List (Fin (d + 1) → V)) (M : H.spanningCoe.Subgraph),
      M.IsMatching →
      (∀ p ∈ L, IsAugPathOfLen H side M d p) →
      L.Pairwise (fun p q ↦ ∀ i j : Fin (d + 1), p i ≠ q j) →
      ∃ M' : H.spanningCoe.Subgraph, M'.IsMatching ∧
        M'.verts.ncard = M.verts.ncard + 2 * L.length := by
  intro L
  induction L with
  | nil =>
    intro M hM _ _
    exact ⟨M, hM, by simp⟩
  | cons p ps ih =>
    intro M hM hall hpw
    rw [List.pairwise_cons] at hpw
    have hp : IsAugPathOfLen H side M d p := hall p (List.mem_cons_self ..)
    let w := walkOfSeq d p hp.2.1
    have hw : M.IsAugmentingPath w := walkOfSeq_isAugmentingPath hd_odd hp
    let M₁ := M.augment w
    have hM₁ : M₁.IsMatching := hw.isMatching_augment hM
    have hcard₁ : M₁.verts.ncard = M.verts.ncard + 2 := hw.ncard_verts_augment
    have hps : ∀ q ∈ ps, IsAugPathOfLen H side M₁ d q := by
      intro q hq
      have hdisj : ∀ i j : Fin (d + 1), p i ≠ q j := hpw.1 q hq
      have hnotin : ∀ j : Fin (d + 1), q j ∉ w.support := by
        intro j hmem
        rw [walkOfSeq_support, List.mem_map] at hmem
        obtain ⟨i, -, hi⟩ := hmem
        exact hdisj i j hi
      have hM₁_adj : ∀ j : Fin d, M₁.Adj (q j.castSucc) (q j.succ) ↔
          M.Adj (q j.castSucc) (q j.succ) := by
        intro j
        have hnotw : ¬ w.toSubgraph.Adj (q j.castSucc) (q j.succ) := fun h ↦
          hnotin j.castSucc (w.mem_support_of_adj_toSubgraph h)
        simp [M₁, SimpleGraph.Subgraph.augment_adj, hnotw]
      have hM₁_vert : ∀ j : Fin (d + 1), q j ∈ M₁.verts ↔ q j ∈ M.verts := by
        intro j
        simp [M₁, SimpleGraph.Subgraph.verts_augment, hnotin j]
      obtain ⟨hinj, hadj, hs0, hu0, hsd, hud, heven, hodd⟩ :=
        hall q (List.mem_cons_of_mem p hq)
      refine ⟨hinj, hadj, hs0, (hM₁_vert 0).not.2 hu0, hsd,
        (hM₁_vert ⟨d, Nat.lt_succ_self d⟩).not.2 hud,
        fun i hi ↦ (hM₁_adj i).not.2 (heven i hi),
        fun i hi ↦ (hM₁_adj i).2 (hodd i hi)⟩
    obtain ⟨M', hM', hcard'⟩ := ih M₁ hM₁ hps hpw.2
    refine ⟨M', hM', ?_⟩
    simp only [List.length_cons]
    omega

/-- Cover representatives: vertices in `H.verts` that are either unmatched (representing themselves)
or matched on the `side = true` side (representing their unique matching edge). -/
@[expose] def IsCoverRep {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (side : V → Bool) (M : H.spanningCoe.Subgraph) (v : V) : Prop :=
  v ∈ H.verts ∧ (v ∉ M.verts ∨ side v = true)

/-- The expanded vertex set deleted when choosing cover representatives `C`: every `v ∈ C` together
with its unique matching partner in `M` (if matched). -/
@[expose] def expandCoverReps {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (C : Set V) : Set V :=
  {w : V | w ∈ C ∨ ∃ u ∈ C, M.Adj u w}

/-- Membership characterization of `expandCoverReps`. -/
theorem mem_expandCoverReps_iff {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V} {w : V} :
    w ∈ expandCoverReps M C ↔ w ∈ C ∨ ∃ u ∈ C, M.Adj u w := Iff.rfl

/-- `expandCoverReps M C` is always matching-closed for any matching `M`. -/
theorem expandCoverReps_isMatchingClosed {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) (C : Set V) :
    IsMatchingClosed M (expandCoverReps M C) := by
  intro u v huv
  constructor
  · rintro (hu | ⟨x, hxC, hxu⟩)
    · exact Or.inr ⟨u, hu, huv⟩
    · have hxv : x = v := hM.eq_of_adj_left hxu.symm huv
      exact Or.inl (hxv ▸ hxC)
  · rintro (hv | ⟨x, hxC, hxv⟩)
    · exact Or.inr ⟨v, hv, huv.symm⟩
    · have hxu : x = u := hM.eq_of_adj_left hxv.symm huv.symm
      exact Or.inl (hxu ▸ hxC)

/-- Expanding a finite set `C` of cover representatives adds at most `2 * C.card` vertices. -/
theorem card_expandCoverReps_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) (C : Finset V) :
    (by classical exact (Finset.univ.filter fun w ↦ w ∈ expandCoverReps M (C : Set V)).card) ≤
      2 * C.card := by
  classical
  let partner : V → V := fun u ↦
    if h : u ∈ M.verts then (hM h).choose else u
  have hsub : (Finset.univ.filter fun w ↦ w ∈ expandCoverReps M (C : Set V)) ⊆
      C ∪ C.image partner := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, expandCoverReps,
      Set.mem_ofPred_eq, Finset.mem_coe] at hw
    rcases hw with hwC | ⟨u, huC, huw⟩
    · exact Finset.mem_union_left _ hwC
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, huC, ?_⟩)
      have huM : u ∈ M.verts := M.edge_vert huw
      dsimp only [partner]
      simp only [huM, ↓reduceDIte]
      exact ((hM huM).choose_spec.2 w huw).symm
  calc (Finset.univ.filter fun w ↦ w ∈ expandCoverReps M (C : Set V)).card
      ≤ (C ∪ C.image partner).card := Finset.card_le_card hsub
    _ ≤ C.card + (C.image partner).card := Finset.card_union_le _ _
    _ ≤ C.card + C.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * C.card := by omega

/-- Directly without `HasNoShorterAugPath`: an augmenting path `p` visits a matched vertex `u` iff
it visits its unique matching partner `v`. -/
theorem augPath_matched_edge_iff_direct {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph}
    (hM : M.IsMatching) {d : ℕ} (hd_odd : d % 2 = 1) {p : Fin (d + 1) → V}
    (hp : IsAugPathOfLen H side M d p) {u v : V} (huv : M.Adj u v) :
    (∃ j : Fin (d + 1), p j = u) ↔ (∃ j : Fin (d + 1), p j = v) := by
  have hdir : ∀ {a b : V}, M.Adj a b → (∃ j : Fin (d + 1), p j = a) →
      ∃ j : Fin (d + 1), p j = b := by
    rintro a b hab ⟨j, hj⟩
    have hjlt : j.val < d + 1 := j.isLt
    have hj0 : j.val ≠ 0 := by
      intro h0
      have : j = 0 := Fin.ext h0
      rw [this] at hj; exact hp.2.2.2.1 (hj ▸ M.edge_vert hab)
    have hjd : j.val ≠ d := by
      intro hd0
      have : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hd0
      rw [this] at hj; exact hp.2.2.2.2.2.1 (hj ▸ M.edge_vert hab)
    rcases Nat.mod_two_eq_zero_or_one j.val with h2 | h2
    · have hstep := hp.2.2.2.2.2.2.2 ⟨j.val - 1, by omega⟩ (by dsimp; omega)
      have hsucc : (⟨j.val - 1, by omega⟩ : Fin d).succ = j := Fin.ext (by dsimp; omega)
      rw [hsucc, hj] at hstep
      exact ⟨(⟨j.val - 1, by omega⟩ : Fin d).castSucc, hM.eq_of_adj_left hstep.symm hab⟩
    · have hstep := hp.2.2.2.2.2.2.2 ⟨j.val, by omega⟩ (by dsimp; omega)
      have hcs : (⟨j.val, by omega⟩ : Fin d).castSucc = j := Fin.ext rfl
      rw [hcs, hj] at hstep
      exact ⟨(⟨j.val, by omega⟩ : Fin d).succ, hM.eq_of_adj_left hstep hab⟩
  exact ⟨hdir huv, hdir huv.symm⟩

/-- An augmenting path `p` avoids `expandCoverReps M C` if and only if `p` hits no vertex in `C`. -/
theorem augPath_avoids_expandCoverReps_iff {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool}
    {M : H.spanningCoe.Subgraph} (hM : M.IsMatching) {d : ℕ} (hd_odd : d % 2 = 1)
    {p : Fin (d + 1) → V} (hp : IsAugPathOfLen H side M d p) (C : Set V) :
    (∀ j : Fin (d + 1), p j ∉ expandCoverReps M C) ↔ ∀ u ∈ C, ∀ j : Fin (d + 1), p j ≠ u := by
  constructor
  · intro hall u huC j hj
    exact hall j (Or.inl (hj.symm ▸ huC))
  · intro hall j hj
    rcases hj with hjC | ⟨u, huC, huj⟩
    · exact hall (p j) hjC j rfl
    · obtain ⟨k, hk⟩ := (augPath_matched_edge_iff_direct hM hd_odd hp huj).2 ⟨j, rfl⟩
      exact hall u huC k hk

/-- **Maximal Vertex-Disjoint Packing Bound (Parameterized)**: given an upper bound `B_pack` on
the cardinality of any pairwise vertex-disjoint collection of length-`d` augmenting paths in
`(H, M)`, there exists a set `S'` of cover representatives hitting every length-`d` augmenting path
with `(S'.card : ℝ) ≤ ((d + 3) / 2 : ℕ) * B_pack`. -/
theorem exists_coverReps_hitting_all_augPaths_of_pack_bound {V : Type*} [Finite V]
    {G : SimpleGraph V} {H : G.Subgraph} {side : V → Bool}
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph} (hM : M.IsMatching) {d : ℕ} (hd_odd : d % 2 = 1)
    {B_pack : ℝ}
    (hpack : ∀ P : Finset (Fin (d + 1) → V),
      (∀ p ∈ P, IsAugPathOfLen H side M d p) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ i j : Fin (d + 1), p i ≠ q j) →
      (P.card : ℝ) ≤ B_pack) :
    ∃ S' : Finset V,
      (∀ v ∈ S', IsCoverRep H side M v) ∧
      (∀ p : Fin (d + 1) → V, IsAugPathOfLen H side M d p → ∃ v ∈ S', ∃ j, p j = v) ∧
      (S'.card : ℝ) ≤ (((d + 3) / 2 : ℕ) : ℝ) * B_pack := by
  classical
  let _ := Fintype.ofFinite V
  let IsPacking : Finset (Fin (d + 1) → V) → Prop := fun P ↦
    (∀ p ∈ P, IsAugPathOfLen H side M d p) ∧
    ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ i j : Fin (d + 1), p i ≠ q j
  let packings : Finset (Finset (Fin (d + 1) → V)) := Finset.univ.filter IsPacking
  have hempty : (∅ : Finset (Fin (d + 1) → V)) ∈ packings :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩⟩
  obtain ⟨P, hPmem, hPmax⟩ := packings.exists_max_image Finset.card ⟨∅, hempty⟩
  obtain ⟨hPaug, hPdisj⟩ := (Finset.mem_filter.1 hPmem).2
  let repIdxs : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun j : Fin (d + 1) ↦ j.val = 0 ∨ j.val % 2 = 1
  have hrep_card : repIdxs.card = (d + 3) / 2 := by
    let f : Fin ((d + 3) / 2) → Fin (d + 1) := fun t ↦
      if ht : t.val = 0 then ⟨0, by omega⟩ else ⟨2 * t.val - 1, by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have ha : a.val < (d + 3) / 2 := a.isLt
      have hb : b.val < (d + 3) / 2 := b.isLt
      dsimp only [f] at hab
      split_ifs at hab with ha0 hb0
      · exact Fin.ext (by omega)
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
    have himg : Finset.univ.image f = repIdxs := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, repIdxs, Finset.mem_filter]
      constructor
      · rintro ⟨t, rfl⟩
        dsimp only [f]
        split_ifs with ht
        · exact Or.inl rfl
        · exact Or.inr (by dsimp; omega)
      · rintro (hj0 | hjodd)
        · refine ⟨⟨0, by omega⟩, ?_⟩; ext; simp [f, hj0]
        · have hjlt : j.val < d + 1 := j.isLt
          refine ⟨⟨(j.val + 1) / 2, by omega⟩, ?_⟩
          ext; dsimp only [f]; split_ifs with h
          · omega
          · dsimp; omega
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let S' : Finset V := P.biUnion fun p ↦ repIdxs.image p
  refine ⟨S', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hpP, hvimg⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨j, hjrep, rfl⟩ := Finset.mem_image.1 hvimg
    have hp := hPaug p hpP
    have hpV : p j ∈ H.verts := by
      have hjlt : j.val < d + 1 := j.isLt
      by_cases hj0 : j.val = 0
      · have h0 : (⟨0, by omega⟩ : Fin d).castSucc = j := Fin.ext hj0.symm
        rw [← h0]; exact H.edge_vert (hp.2.1 ⟨0, by omega⟩)
      · have h1 : (⟨j.val - 1, by omega⟩ : Fin d).succ = j := Fin.ext (by dsimp; omega)
        rw [← h1]; exact H.edge_vert (hp.2.1 ⟨j.val - 1, by omega⟩).symm
    have hside_all : ∀ t : Fin (d + 1), side (p t) = decide (t.val % 2 = 1) := by
      intro ⟨t, ht⟩
      induction t with
      | zero => exact hp.2.2.1
      | succ t ih =>
        have hprev := ih (by omega)
        have hne := hbip _ _ (hp.2.1 ⟨t, by omega⟩)
        rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
        · have h2' : (t + 1) % 2 = 1 := by omega
          simp only [h2] at hprev; simp only [h2', decide_true]
          cases h : side (p ⟨t + 1, ht⟩) <;> [exact absurd (hprev.trans h.symm) hne; rfl]
        · have h2' : (t + 1) % 2 = 0 := by omega
          simp only [h2, decide_true] at hprev; simp only [h2']
          cases h : side (p ⟨t + 1, ht⟩) <;> [rfl; exact absurd (hprev.trans h.symm) hne]
    refine ⟨hpV, ?_⟩
    rcases (Finset.mem_filter.1 hjrep).2 with hj0 | hjodd
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq]; exact Or.inl hp.2.2.2.1
    · rw [hside_all j]; exact Or.inr (by simp [hjodd])
  · intro q hq
    have hinter : ∃ p ∈ P, ∃ i j : Fin (d + 1), p i = q j := by
      by_contra hnone
      push Not at hnone
      have hqnot : q ∉ P := fun hqP ↦ hnone q hqP 0 0 rfl
      have hins : insert q P ∈ packings := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro r hr
          rcases Finset.mem_insert.1 hr with rfl | hrP
          · exact hq
          · exact hPaug r hrP
        · intro r hr s hs hrs i j
          rcases Finset.mem_insert.1 hr with rfl | hrP <;>
            rcases Finset.mem_insert.1 hs with rfl | hsP
          · exact absurd rfl hrs
          · exact fun h ↦ hnone s hsP j i h.symm
          · exact hnone r hrP i j
          · exact hPdisj r hrP s hsP hrs i j
      have hle := hPmax (insert q P) hins
      rw [Finset.card_insert_of_notMem hqnot] at hle
      omega
    obtain ⟨p, hpP, i, j, hij⟩ := hinter
    have hp := hPaug p hpP
    by_cases hirep : i ∈ repIdxs
    · exact ⟨p i, Finset.mem_biUnion.2 ⟨p, hpP, Finset.mem_image.2 ⟨i, hirep, rfl⟩⟩, j, hij.symm⟩
    · have hilt : i.val < d + 1 := i.isLt
      have hige : 1 ≤ i.val ∧ i.val % 2 = 0 := by
        simp only [repIdxs, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hirep
        omega
      let i' : Fin (d + 1) := ⟨i.val - 1, by omega⟩
      have hi'_rep : i' ∈ repIdxs :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (by dsimp [i']; omega)⟩
      have hMadj : M.Adj (p i') (p i) := by
        have hstep := hp.2.2.2.2.2.2.2 ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        have h1 : (⟨i.val - 1, by omega⟩ : Fin d).castSucc = i' := Fin.ext rfl
        have h2 : (⟨i.val - 1, by omega⟩ : Fin d).succ = i := Fin.ext (by dsimp; omega)
        rwa [h1, h2] at hstep
      obtain ⟨k, hk⟩ := (augPath_matched_edge_iff_direct hM hd_odd hq hMadj).2 ⟨j, hij.symm⟩
      exact ⟨p i', Finset.mem_biUnion.2 ⟨p, hpP, Finset.mem_image.2 ⟨i', hi'_rep, rfl⟩⟩, k, hk⟩
  · have hP_bound : (P.card : ℝ) ≤ B_pack := hpack P hPaug hPdisj
    have hS'_le : S'.card ≤ ((d + 3) / 2) * P.card := by
      calc S'.card ≤ ∑ _p ∈ P, repIdxs.card :=
            (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
        _ = P.card * ((d + 3) / 2) := by rw [Finset.sum_const, smul_eq_mul, hrep_card]
        _ = ((d + 3) / 2) * P.card := Nat.mul_comm _ _
    have hS'_le_R : (S'.card : ℝ) ≤ (((d + 3) / 2 : ℕ) : ℝ) * (P.card : ℝ) := by
      exact_mod_cast hS'_le
    exact hS'_le_R.trans (mul_le_mul_of_nonneg_left hP_bound (Nat.cast_nonneg _))

/-- Any pairwise vertex-disjoint packing `P` of length-`d` augmenting paths in `(H, M)` where `M`
is a `(1 - δ)`-approximate matching of bipartite `H` has
`(P.card : ℝ) ≤ δ * optMVC H.spanningCoe`. -/
theorem card_disjoint_augPaths_le_of_approx {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph} {δ : ℝ}
    (happrox : IsApproxMatching H.spanningCoe (1 - δ) M)
    {d : ℕ} (hd_odd : d % 2 = 1) (P : Finset (Fin (d + 1) → V))
    (hPaug : ∀ p ∈ P, IsAugPathOfLen H side M d p)
    (hPdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ i j : Fin (d + 1), p i ≠ q j) :
    (P.card : ℝ) ≤ δ * (optMVC H.spanningCoe : ℝ) := by
  classical
  have hM : M.IsMatching := happrox.1
  let L := P.toList
  have hL_len : L.length = P.card := Finset.length_toList P
  have hL_all : ∀ p ∈ L, IsAugPathOfLen H side M d p :=
    fun p hp ↦ hPaug p (Finset.mem_toList.1 hp)
  have hL_pw : L.Pairwise (fun p q ↦ ∀ i j : Fin (d + 1), p i ≠ q j) := by
    have hnd : L.Pairwise (· ≠ ·) := Finset.nodup_toList P
    exact hnd.imp_of_mem fun hp hq hne ↦
      hPdisj _ (Finset.mem_toList.1 hp) _ (Finset.mem_toList.1 hq) hne
  obtain ⟨M', hM', hcard'⟩ :=
    exists_augmented_matching_of_disjoint_paths hd_odd L M hM hL_all hL_pw
  have _ := SimpleGraph.instFintypeEdgeSet M
  have _ := SimpleGraph.instFintypeEdgeSet M'
  have hM_verts := ncard_verts_eq_two_mul_card_edgeFinset hM
  have hM'_verts := ncard_verts_eq_two_mul_card_edgeFinset hM'
  have hM'_le : M'.edgeFinset.card ≤ optMVC H.spanningCoe := card_matching_le_optMVC hM'
  have hsum_le : M.edgeFinset.card + P.card ≤ optMVC H.spanningCoe := by
    rw [hM'_verts, hM_verts, hL_len] at hcard'
    omega
  have hbipH : H.spanningCoe.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if side v then (1 : Fin 2) else 0) ?_⟩
    intro u v huv
    have hne := hbip u v huv
    cases h1 : side u <;> cases h2 : side v <;> simp_all
  have happrox' : (1 - δ) * (optMVC H.spanningCoe : ℝ) ≤ (M.edgeFinset.card : ℝ) := by
    have h1 := happrox.2
    dsimp only at h1
    rw [matchingNum_toNat_eq_optMVC_of_isBipartite hbipH] at h1
    convert h1
  have hsum_le_R : (M.edgeFinset.card : ℝ) + (P.card : ℝ) ≤ (optMVC H.spanningCoe : ℝ) := by
    exact_mod_cast hsum_le
  linarith

/-- **Maximal Vertex-Disjoint Packing Bound**: for a `(1 - δ)`-approximate matching `M` of
bipartite `H` and odd `d ≥ 1`, there exists a set `S'` of cover representatives hitting every
augmenting path of length `d` in `(H, M)` with
`(S'.card : ℝ) ≤ ((d + 3) / 2 : ℕ) * δ * (optMVC H.spanningCoe : ℝ)`. -/
theorem exists_coverReps_hitting_all_augPaths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph} {δ : ℝ}
    (happrox : IsApproxMatching H.spanningCoe (1 - δ) M)
    {d : ℕ} (hd_odd : d % 2 = 1) :
    ∃ S' : Finset V,
      (∀ v ∈ S', IsCoverRep H side M v) ∧
      (∀ p : Fin (d + 1) → V, IsAugPathOfLen H side M d p → ∃ v ∈ S', ∃ j, p j = v) ∧
      (S'.card : ℝ) ≤ (((d + 3) / 2 : ℕ) : ℝ) * δ * (optMVC H.spanningCoe : ℝ) := by
  classical
  obtain ⟨S', h1, h2, h3⟩ := exists_coverReps_hitting_all_augPaths_of_pack_bound hbip happrox.1
    hd_odd (fun P hPa hPd ↦ card_disjoint_augPaths_le_of_approx hbip happrox hd_odd P hPa hPd)
  exact ⟨S', h1, h2, by linarith⟩

/-! ### Exact 2-Relaxed Greedy Set-Cover Charging Lemma -/

/-- Remaining uncovered elements after the first `r` picks in `chosen`. -/
@[expose] def greedyRem {α ι : Type*} [DecidableEq α]
    (U : Finset α) (F : ι → Finset α) (chosen : List ι) : ℕ → Finset α
  | 0 => U
  | r + 1 =>
    match chosen[r]? with
    | some x => greedyRem U F chosen r \ F x
    | none => greedyRem U F chosen r

/-- Zero-step equation for `greedyRem`. -/
theorem greedyRem_zero {α ι : Type*} [DecidableEq α]
    (U : Finset α) (F : ι → Finset α) (chosen : List ι) :
    greedyRem U F chosen 0 = U := rfl

/-- Successor-step equation for `greedyRem`. -/
theorem greedyRem_succ {α ι : Type*} [DecidableEq α]
    (U : Finset α) (F : ι → Finset α) (chosen : List ι) (r : ℕ) :
    greedyRem U F chosen (r + 1) =
      match chosen[r]? with
      | some x => greedyRem U F chosen r \ F x
      | none => greedyRem U F chosen r := rfl

/-- Every remainder `greedyRem U F chosen r` is a subset of `U`. -/
theorem greedyRem_subset_U {α ι : Type*} [DecidableEq α]
    (U : Finset α) (F : ι → Finset α) (chosen : List ι) :
    ∀ r, greedyRem U F chosen r ⊆ U
  | 0 => Finset.Subset.rfl
  | r + 1 => by
    dsimp only [greedyRem]
    cases chosen[r]? with
    | none => exact greedyRem_subset_U U F chosen r
    | some x => exact Finset.sdiff_subset.trans (greedyRem_subset_U U F chosen r)

private theorem greedyRem_antitone {α ι : Type*} [DecidableEq α]
    (U : Finset α) (F : ι → Finset α) (chosen : List ι) :
    ∀ r₁ r₂, r₁ ≤ r₂ → greedyRem U F chosen r₂ ⊆ greedyRem U F chosen r₁ := by
  intro r₁ r₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    refine Finset.Subset.trans ?_ ih
    dsimp only [greedyRem]
    cases chosen[m]? with
    | none => exact Finset.Subset.rfl
    | some x => exact Finset.sdiff_subset

/-- Telescoping sum over `Finset.Ioc` intervals for any antitone sequence `a : ℕ → ℕ`. -/
private theorem sum_Ioc_telescope (f : ℕ → ℝ) (a : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, a (i + 1) ≤ a i) →
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.Ioc (a (i + 1)) (a i), f k =
        ∑ k ∈ Finset.Ioc (a n) (a 0), f k := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hanti
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hanti i (by omega))]
    have h1 : a (n + 1) ≤ a n := hanti n (Nat.lt_succ_self n)
    have h2 : a n ≤ a 0 := by
      clear h1 ih
      induction n with
      | zero => exact le_rfl
      | succ m ihm => exact le_trans (hanti m (by omega)) (ihm (fun i hi ↦ hanti i (by omega)))
    have hdisj : Disjoint (Finset.Ioc (a (n + 1)) (a n)) (Finset.Ioc (a n) (a 0)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ioc] at hk1 hk2
      omega
    have hunion : Finset.Ioc (a (n + 1)) (a n) ∪ Finset.Ioc (a n) (a 0) =
        Finset.Ioc (a (n + 1)) (a 0) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    rw [add_comm, ← Finset.sum_union hdisj, hunion]

/-- `(harmonic s : ℝ)` equals `∑ k ∈ Finset.Ioc 0 s, (1 / (k : ℝ))`. -/
private theorem harmonic_eq_sum_Ioc (s : ℕ) :
    (harmonic s : ℝ) = ∑ k ∈ Finset.Ioc 0 s, (1 / (k : ℝ)) := by
  induction s with
  | zero => simp [harmonic]
  | succ s ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, ih]
    have hsub : Finset.Ioc 0 (s + 1) = insert (s + 1) (Finset.Ioc 0 s) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : s + 1 ∉ Finset.Ioc 0 s := by simp
    rw [hsub, Finset.sum_insert hnot, add_comm]
    push_cast
    simp

private theorem sum_biUnion_le_nonneg {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ s.biUnion t, f e ≤ ∑ y ∈ s, ∑ e ∈ t y, f e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hadd := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ e ∈ t a ∩ s.biUnion t, f e := Finset.sum_nonneg fun e _ ↦ hf e
    linarith

/-- **2-Relaxed Greedy Set-Cover Charging Theorem**:
If `chosen : List ι` is a sequence of picks over sets `F : ι → Finset α` of size at most `s`, where
each pick `x = chosen[r]` covers at least 1 uncovered element and at least half as many uncovered
elements as every set `F y`, then for any cover `opt : Finset ι` of `U`,
`(chosen.length : ℝ) ≤ 2 * (1 + Real.log (s : ℝ)) * (opt.card : ℝ)`. -/
theorem two_relaxed_greedy_card_le {α ι : Type*} [DecidableEq α]
    (U : Finset α) (F : ι → Finset α) (s : ℕ) (hs : ∀ x : ι, (F x).card ≤ s)
    (opt : Finset ι) (hopt : U ⊆ opt.biUnion F)
    (chosen : List ι)
    (hpos : ∀ (r : Fin chosen.length),
      0 < (F (chosen[r.val]'r.isLt) ∩ greedyRem U F chosen r.val).card)
    (h2 : ∀ (r : Fin chosen.length) (y : ι),
      (F y ∩ greedyRem U F chosen r.val).card ≤
        2 * (F (chosen[r.val]'r.isLt) ∩ greedyRem U F chosen r.val).card) :
    (chosen.length : ℝ) ≤ 2 * (1 + Real.log (s : ℝ)) * (opt.card : ℝ) := by
  classical
  let C : Fin chosen.length → Finset α := fun r ↦
    F (chosen[r.val]'r.isLt) ∩ greedyRem U F chosen r.val
  have hC_sub : ∀ r, C r ⊆ U := fun r ↦
    Finset.inter_subset_right.trans (greedyRem_subset_U U F chosen r.val)
  have hC_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin chosen.length)) C := by
    intro r₁ _ r₂ _ hne
    change Disjoint (C r₁) (C r₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hlt_or : r₁.val < r₂.val ∨ r₂.val < r₁.val :=
      Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · have hnot : e ∉ greedyRem U F chosen (r₁.val + 1) := by
        dsimp only [greedyRem]
        rw [List.getElem?_eq_getElem r₁.isLt, Finset.mem_sdiff]
        exact fun h ↦ h.2 (Finset.mem_inter.1 he1).1
      exact hnot (greedyRem_antitone U F chosen (r₁.val + 1) r₂.val hlt (Finset.mem_inter.1 he2).2)
    · have hnot : e ∉ greedyRem U F chosen (r₂.val + 1) := by
        dsimp only [greedyRem]
        rw [List.getElem?_eq_getElem r₂.isLt, Finset.mem_sdiff]
        exact fun h ↦ h.2 (Finset.mem_inter.1 he2).1
      exact hnot (greedyRem_antitone U F chosen (r₂.val + 1) r₁.val hlt (Finset.mem_inter.1 he1).2)
  let price : α → ℝ := fun e ↦
    ∑ r : Fin chosen.length, if e ∈ C r then (1 : ℝ) / ((C r).card : ℝ) else 0
  have hprice_nonneg : ∀ e, 0 ≤ price e := fun e ↦
    Finset.sum_nonneg fun r _ ↦ by split_ifs <;> positivity
  -- Step 1: `chosen.length = ∑ e ∈ U, price e` (or `≤`).
  have hlen_eq : (chosen.length : ℝ) = ∑ e ∈ U, price e := by
    calc (chosen.length : ℝ)
        = ∑ _r : Fin chosen.length, (1 : ℝ) := by simp
      _ = ∑ r : Fin chosen.length, ∑ e ∈ U,
            if e ∈ C r then (1 : ℝ) / ((C r).card : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hC_sub r), Finset.sum_const,
            nsmul_eq_mul]
          have hcpos : ((C r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (hpos r))
          field_simp [hcpos]
      _ = ∑ e ∈ U, price e := Finset.sum_comm
  -- Step 2: `∑ e ∈ U, price e ≤ ∑ y ∈ opt, ∑ e ∈ F y ∩ U, price e`.
  have hsum_opt : ∑ e ∈ U, price e ≤ ∑ y ∈ opt, ∑ e ∈ F y ∩ U, price e := by
    have h1 : ∑ e ∈ U, price e ≤ ∑ e ∈ opt.biUnion (fun y ↦ F y ∩ U), price e := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ hprice_nonneg e)
      intro e he
      obtain ⟨y, hy, hey⟩ := Finset.mem_biUnion.1 (hopt he)
      exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_inter.2 ⟨hey, he⟩⟩
    exact h1.trans (sum_biUnion_le_nonneg opt (fun y ↦ F y ∩ U) price hprice_nonneg)
  -- Step 3: For every `y`, `∑ e ∈ F y ∩ U, price e ≤ 2 * (harmonic s : ℝ)`.
  have hper_y : ∀ y : ι, ∑ e ∈ F y ∩ U, price e ≤ 2 * (harmonic s : ℝ) := by
    intro y
    let a : ℕ → ℕ := fun r ↦ (F y ∩ greedyRem U F chosen r).card
    have ha_anti : ∀ r < chosen.length, a (r + 1) ≤ a r := fun r _ ↦
      Finset.card_le_card (Finset.inter_subset_inter_left (greedyRem_antitone U F chosen r (r + 1)
        (Nat.le_succ r)))
    have ha0 : a 0 ≤ s :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (hs y)
    have hdiff_eq : ∀ r : Fin chosen.length,
        (F y ∩ C r).card = a r.val - a (r.val + 1) := by
      intro r
      have hpart : F y ∩ greedyRem U F chosen r.val =
          (F y ∩ greedyRem U F chosen (r.val + 1)) ∪ (F y ∩ C r) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, C, greedyRem,
          List.getElem?_eq_getElem r.isLt, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (F y ∩ greedyRem U F chosen (r.val + 1)) (F y ∩ C r) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_inter, C, greedyRem, List.getElem?_eq_getElem r.isLt,
          Finset.mem_sdiff] at h1 h2
        exact h1.2.2 h2.2.1
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [← hpart] at hcard
      dsimp only [a]
      omega
    have hstep_le : ∀ r : Fin chosen.length,
        ((F y ∩ C r).card : ℝ) * ((1 : ℝ) / ((C r).card : ℝ)) ≤
          ∑ k ∈ Finset.Ioc (a (r.val + 1)) (a r.val), (2 : ℝ) / (k : ℝ) := by
      intro r
      rw [hdiff_eq r]
      have hcard_ioc : (Finset.Ioc (a (r.val + 1)) (a r.val)).card = a r.val - a (r.val + 1) :=
        Nat.card_Ioc _ _
      by_cases hzero : a r.val - a (r.val + 1) = 0
      · rw [hzero, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg fun k _ ↦ by positivity
      · have har_pos : (0 : ℝ) < (a r.val : ℝ) := Nat.cast_pos.2 (by omega)
        have hcr_pos : (0 : ℝ) < ((C r).card : ℝ) := Nat.cast_pos.2 (hpos r)
        have h2r : (a r.val : ℝ) ≤ 2 * ((C r).card : ℝ) := by exact_mod_cast h2 r y
        have h1 : ((a r.val - a (r.val + 1) : ℕ) : ℝ) * ((1 : ℝ) / ((C r).card : ℝ)) =
            ∑ _k ∈ Finset.Ioc (a (r.val + 1)) (a r.val), ((1 : ℝ) / ((C r).card : ℝ)) := by
          rw [Finset.sum_const, hcard_ioc, nsmul_eq_mul]
        rw [h1]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by
          have := (Finset.mem_Ioc.1 hk).1; omega)
        have hk_le : (k : ℝ) ≤ (a r.val : ℝ) := Nat.cast_le.2 (Finset.mem_Ioc.1 hk).2
        rw [div_le_div_iff₀ hcr_pos hk_pos]
        nlinarith
    calc ∑ e ∈ F y ∩ U, price e
        = ∑ r : Fin chosen.length, ∑ e ∈ F y ∩ U,
            if e ∈ C r then (1 : ℝ) / ((C r).card : ℝ) else 0 := Finset.sum_comm
      _ = ∑ r : Fin chosen.length, ((F y ∩ C r).card : ℝ) * ((1 : ℝ) / ((C r).card : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_ite_mem]
          have hinter : (F y ∩ U) ∩ C r = F y ∩ C r := by
            ext e; simp only [Finset.mem_inter]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, hC_sub r h3⟩, h3⟩⟩
          rw [hinter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r : Fin chosen.length,
            ∑ k ∈ Finset.Ioc (a (r.val + 1)) (a r.val), (2 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ hstep_le r
      _ = ∑ r ∈ Finset.range chosen.length,
            ∑ k ∈ Finset.Ioc (a (r + 1)) (a r), (2 : ℝ) / (k : ℝ) :=
          Fin.sum_univ_eq_sum_range (fun r ↦ ∑ k ∈ Finset.Ioc (a (r + 1)) (a r), (2 : ℝ) / (k : ℝ))
            chosen.length
      _ = ∑ k ∈ Finset.Ioc (a chosen.length) (a 0), (2 : ℝ) / (k : ℝ) :=
          sum_Ioc_telescope (fun k ↦ (2 : ℝ) / (k : ℝ)) a chosen.length ha_anti
      _ ≤ ∑ k ∈ Finset.Ioc 0 s, (2 : ℝ) / (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ by positivity)
          intro k hk
          simp only [Finset.mem_Ioc] at hk ⊢
          omega
      _ = 2 * (harmonic s : ℝ) := by
          rw [harmonic_eq_sum_Ioc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hharm : (harmonic s : ℝ) ≤ 1 + Real.log (s : ℝ) := harmonic_le_one_add_log s
  calc (chosen.length : ℝ)
      = ∑ e ∈ U, price e := hlen_eq
    _ ≤ ∑ y ∈ opt, ∑ e ∈ F y ∩ U, price e := hsum_opt
    _ ≤ ∑ _y ∈ opt, (2 * (harmonic s : ℝ)) := Finset.sum_le_sum fun y _ ↦ hper_y y
    _ = (opt.card : ℝ) * (2 * (harmonic s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (harmonic s : ℝ) * (opt.card : ℝ) := by ring
    _ ≤ 2 * (1 + Real.log (s : ℝ)) * (opt.card : ℝ) := by
        have hnn : (0 : ℝ) ≤ (opt.card : ℝ) := Nat.cast_nonneg _
        nlinarith

/-- Sum of `2 * (2 * i + 2) * (1 + (2 * i - 1) * log Δ)` over `i = 1 .. k` is bounded by
`4 * k * (k + 1) * (1 + 2 * k * log Δ)` (for `Δ ≥ 1`, or for all `Δ : ℕ` since `Real.log 0 = 0`). -/
theorem sum_alpha_odd_le (k Δ : ℕ) :
    ∑ i ∈ Finset.range k,
      (2 : ℝ) * ((2 * i + 1 + 3 : ℕ) : ℝ) * (1 + ((2 * i + 1 : ℕ) : ℝ) * Real.log (Δ : ℝ)) ≤
    4 * (k : ℝ) * ((k : ℝ) + 1) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) := by
  have hlog_nn : 0 ≤ Real.log (Δ : ℝ) := by
    cases Δ with
    | zero => simp
    | succ m => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
  have hterm : ∀ i ∈ Finset.range k,
      (2 : ℝ) * ((2 * i + 1 + 3 : ℕ) : ℝ) * (1 + ((2 * i + 1 : ℕ) : ℝ) * Real.log (Δ : ℝ)) ≤
      (2 : ℝ) * ((2 * i + 4 : ℕ) : ℝ) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) := by
    intro i hi
    have hik : i < k := Finset.mem_range.1 hi
    have h1 : ((2 * i + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have : 2 * i + 1 ≤ 2 * k := by omega
      exact_mod_cast this
    have hfac_nn : 0 ≤ (2 : ℝ) * ((2 * i + 4 : ℕ) : ℝ) := by positivity
    have h2 : 1 + ((2 * i + 1 : ℕ) : ℝ) * Real.log (Δ : ℝ) ≤
        1 + 2 * (k : ℝ) * Real.log (Δ : ℝ) := by nlinarith
    calc (2 : ℝ) * ((2 * i + 1 + 3 : ℕ) : ℝ) * (1 + ((2 * i + 1 : ℕ) : ℝ) * Real.log (Δ : ℝ))
        = (2 : ℝ) * ((2 * i + 4 : ℕ) : ℝ) * (1 + ((2 * i + 1 : ℕ) : ℝ) * Real.log (Δ : ℝ)) := by
          norm_cast
      _ ≤ (2 : ℝ) * ((2 * i + 4 : ℕ) : ℝ) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hfac_nn
  have hsum_lin : ∑ i ∈ Finset.range k, (2 : ℝ) * ((2 * i + 4 : ℕ) : ℝ) =
      2 * (k : ℝ) * ((k : ℝ) + 3) := by
    clear hterm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hpoly : 2 * (k : ℝ) * ((k : ℝ) + 3) ≤ 4 * (k : ℝ) * ((k : ℝ) + 1) := by
    cases k with
    | zero => simp
    | succ m =>
      push_cast
      nlinarith
  have hlog_fac : 0 ≤ 1 + 2 * (k : ℝ) * Real.log (Δ : ℝ) := by positivity
  calc ∑ i ∈ Finset.range k,
        (2 : ℝ) * ((2 * i + 1 + 3 : ℕ) : ℝ) * (1 + ((2 * i + 1 : ℕ) : ℝ) * Real.log (Δ : ℝ))
      ≤ ∑ i ∈ Finset.range k,
          (2 : ℝ) * ((2 * i + 4 : ℕ) : ℝ) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range k, (2 : ℝ) * ((2 * i + 4 : ℕ) : ℝ)) *
          (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = 2 * (k : ℝ) * ((k : ℝ) + 3) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) := by rw [hsum_lin]
    _ ≤ 4 * (k : ℝ) * ((k : ℝ) + 1) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoly hlog_fac

end

end Papers.arxiv_2011_10014
