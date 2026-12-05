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
public import Papers.arxiv_2011_10014.Primitives

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SymmDiff
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Gap Lemma, Component Additivity, and Homogeneous Protocol Combinators

Shared combinatorial lemmas and `PortProtocol` combinators used across the exact and approximate
bipartite vertex cover algorithms for `arXiv:2011.10014`.

## Main definitions

* `Papers.arxiv_2011_10014.orFloodProtocol`: 1-bit `OR`-flooding protocol over a graph.
* `Papers.arxiv_2011_10014.portRepeat`, `portAppend`: homogeneous sequential protocol
  combinators that preserve state and message types.
* `Papers.arxiv_2011_10014.IsValidBipartiteMatchingInput`, `matchingOfPorts`: port-indexed
  bipartite matching representation.

## Main results

* `Papers.arxiv_2011_10014.matching_gap_le_of_no_short_augmenting_path`: if a matching `M` has
  no augmenting path of length at most `2k - 1`, then `k * |M'| ≤ (k + 1) * |M|`.
* `Papers.arxiv_2011_10014.isVertexCover_and_card_eq_optMVC_of_components`: component-wise
  additivity of exact minimum vertex covers.
* `Papers.arxiv_2011_10014.orFloodProtocol_run_eq_true_iff`, `portRepeat_run`, `portAppend_run`,
  `matchingOfPorts_isMatching`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped symmDiff

/-! ### Combinatorial Lemma: Augmenting Path Length vs. Matching Gap -/

/-- If a matching `M` of a finite graph `G` has no augmenting path of length at most `2k - 1`
(with `k ≥ 1`), then every matching `M'` satisfies `k * |M'| ≤ (k + 1) * |M|`. -/
theorem matching_gap_le_of_no_short_augmenting_path {V : Type*} [Finite V]
    {G : SimpleGraph V} {M M' : G.Subgraph} (hM : M.IsMatching) (hM' : M'.IsMatching)
    {k : ℕ} (hk : 1 ≤ k) (hno : HasNoShortAugmentingPath M (2 * k - 1)) :
    k * M'.edgeSet.ncard ≤ (k + 1) * M.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  set H := M.spanningCoe ∆ M'.spanningCoe with hH_def
  have hHG : H ≤ G := symmDiff_le_sup.trans (sup_le M.spanningCoe_le M'.spanningCoe_le)
  let A : Finset V := Finset.univ.filter fun x ↦ x ∈ M'.verts ∧ x ∉ M.verts
  let B : Finset V := Finset.univ.filter fun x ↦ x ∈ M.verts ∧ x ∉ M'.verts
  let MV : Finset V := Finset.univ.filter fun x ↦ x ∈ M.verts
  have hdeg_le_two : ∀ x : V, (H.neighborSet x).ncard ≤ 2 := by
    intro x
    have hsub : H.neighborSet x ⊆ M.neighborSet x ∪ M'.neighborSet x := by
      intro y hy
      rw [SimpleGraph.mem_neighborSet, hH_def, SimpleGraph.symmDiff_adj] at hy
      rcases hy with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hM_le : (M.neighborSet x).ncard ≤ 1 := by
      by_cases hx : x ∈ M.verts
      · obtain ⟨y, hy, hyu⟩ := hM hx
        have heq : M.neighborSet x = {y} := Set.ext fun z ↦
          ⟨fun hz ↦ hyu z hz, fun hz ↦ hz ▸ hy⟩
        rw [heq, Set.ncard_singleton]
      · have heq : M.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
          hx (M.edge_vert hz)
        rw [heq, Set.ncard_empty]; exact Nat.zero_le 1
    have hM'_le : (M'.neighborSet x).ncard ≤ 1 := by
      by_cases hx : x ∈ M'.verts
      · obtain ⟨y, hy, hyu⟩ := hM' hx
        have heq : M'.neighborSet x = {y} := Set.ext fun z ↦
          ⟨fun hz ↦ hyu z hz, fun hz ↦ hz ▸ hy⟩
        rw [heq, Set.ncard_singleton]
      · have heq : M'.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
          hx (M'.edge_vert hz)
        rw [heq, Set.ncard_empty]; exact Nat.zero_le 1
    calc (H.neighborSet x).ncard
        ≤ (M.neighborSet x ∪ M'.neighborSet x).ncard := Set.ncard_le_ncard hsub
      _ ≤ (M.neighborSet x).ncard + (M'.neighborSet x).ncard := Set.ncard_union_le _ _
      _ ≤ 1 + 1 := add_le_add hM_le hM'_le
  -- Component-wise bound: `k * |c ∩ A| ≤ k * |c ∩ B| + |c ∩ MV|`.
  have hcomp : ∀ c : H.ConnectedComponent,
      let C := Finset.univ.filter fun x ↦ x ∈ c.supp
      k * (C ∩ A).card ≤ k * (C ∩ B).card + (C ∩ MV).card := by
    intro c
    dsimp only
    set C := Finset.univ.filter fun x ↦ x ∈ c.supp
    by_cases hA_empty : (C ∩ A).Nonempty
    · obtain ⟨a, ha⟩ := hA_empty
      have haC : a ∈ c.supp := (Finset.mem_filter.1 (Finset.mem_inter.1 ha).1).2
      have haM' : a ∈ M'.verts := (Finset.mem_filter.1 (Finset.mem_inter.1 ha).2).2.1
      have haM : a ∉ M.verts := (Finset.mem_filter.1 (Finset.mem_inter.1 ha).2).2.2
      have hc_eq : c = H.connectedComponentMk a :=
        ((ConnectedComponent.mem_supp_iff c a).1 haC).symm
      set K := c.toSimpleGraph.spanningCoe
      have hK : ∀ x, x ∈ c.supp → K.neighborSet x = H.neighborSet x := fun x hx ↦ by
        ext y
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet,
          c.adj_spanningCoe_toSimpleGraph]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
      have hK' : ∀ x, x ∉ c.supp → K.neighborSet x = ∅ := fun x hx ↦
        Set.eq_empty_of_forall_notMem fun y h ↦ hx (c.adj_spanningCoe_toSimpleGraph.1 h).1
      obtain ⟨b0, hb0⟩ := hM'.exists_neighborSet_symmDiff_eq_singleton haM haM'
      have hdeg_a : (H.neighborSet a).ncard = 1 := by rw [hb0, Set.ncard_singleton]
      have hodd_a : Odd (K.degree a) := by
        rw [← SimpleGraph.ncard_neighborSet, hK a haC, hdeg_a]; exact odd_one
      obtain ⟨b, hba, hodd_b⟩ := K.exists_ne_odd_degree_of_exists_odd_degree a hodd_a
      rw [← SimpleGraph.ncard_neighborSet] at hodd_b
      have hbC : b ∈ c.supp := by
        by_contra hnb
        simp [hK' b hnb] at hodd_b
      rw [hK b hbC] at hodd_b
      have hdeg_b : (H.neighborSet b).ncard = 1 := by
        have hle := hdeg_le_two b
        rcases hodd_b with ⟨m, hm⟩
        omega
      have hab_reach : H.Reachable a b := by
        have h1 : H.connectedComponentMk a = c := hc_eq.symm
        have h2 : H.connectedComponentMk b = c := (ConnectedComponent.mem_supp_iff c b).1 hbC
        exact ConnectedComponent.exact (h1.trans h2.symm)
      obtain ⟨q, hq_path⟩ := hab_reach.exists_isPath
      -- Every vertex of `c` lies on `q.support` because `q` uses all incident edges of its verts.
      have hq_supp_eq : ∀ x, x ∈ c.supp ↔ x ∈ q.support := by
        intro x
        constructor
        · intro hxC
          have hax : H.Reachable a x :=
            ConnectedComponent.exact
              (hc_eq.symm.trans ((ConnectedComponent.mem_supp_iff c x).1 hxC).symm)
          obtain ⟨w⟩ := hax
          suffices ∀ {y z : V} (w : H.Walk y z), y ∈ q.support → z ∈ q.support from
            this w q.start_mem_support
          intro y z w hy
          induction w with
          | nil => exact hy
          | @cons u v t huv _ ih =>
            apply ih
            by_cases hu_a : u = a
            · subst hu_a
              have hnil : ¬ q.Nil := fun h ↦ hba h.eq.symm
              obtain ⟨e, he, hae⟩ :=
                (q.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp q.start_mem_support
              induction e using Sym2.ind with
              | _ x1 x2 =>
                have hadj := q.adj_toSubgraph_iff_mem_edges.mpr he
                have hv_eq : v ∈ H.neighborSet u := huv
                rcases Sym2.mem_iff.mp hae with rfl | rfl
                · have hx2 : x2 ∈ H.neighborSet u := hadj.adj_sub
                  have hsing : H.neighborSet u = {x2} := by
                    have hsub : ({x2} : Set V) ⊆ H.neighborSet u := Set.singleton_subset_iff.2 hx2
                    have hnc : (H.neighborSet u).ncard ≤ ({x2} : Set V).ncard := by
                      rw [hdeg_a, Set.ncard_singleton]
                    exact (Set.eq_of_subset_of_ncard_le hsub hnc).symm
                  rw [hsing] at hv_eq
                  rw [Set.mem_singleton_iff.1 hv_eq]
                  exact q.mem_support_of_adj_toSubgraph hadj.symm
                · have hx1 : x1 ∈ H.neighborSet u := hadj.adj_sub.symm
                  have hsing : H.neighborSet u = {x1} := by
                    have hsub : ({x1} : Set V) ⊆ H.neighborSet u := Set.singleton_subset_iff.2 hx1
                    have hnc : (H.neighborSet u).ncard ≤ ({x1} : Set V).ncard := by
                      rw [hdeg_a, Set.ncard_singleton]
                    exact (Set.eq_of_subset_of_ncard_le hsub hnc).symm
                  rw [hsing] at hv_eq
                  rw [Set.mem_singleton_iff.1 hv_eq]
                  exact q.mem_support_of_adj_toSubgraph hadj
            · by_cases hu_b : u = b
              · subst hu_b
                have hnil : ¬ q.Nil := fun h ↦ hba h.eq.symm
                obtain ⟨e, he, hbe⟩ :=
                  (q.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp q.end_mem_support
                induction e using Sym2.ind with
                | _ x1 x2 =>
                  have hadj := q.adj_toSubgraph_iff_mem_edges.mpr he
                  have hv_eq : v ∈ H.neighborSet u := huv
                  rcases Sym2.mem_iff.mp hbe with rfl | rfl
                  · have hx2 : x2 ∈ H.neighborSet u := hadj.adj_sub
                    have hsing : H.neighborSet u = {x2} := by
                      have hsub : ({x2} : Set V) ⊆ H.neighborSet u :=
                        Set.singleton_subset_iff.2 hx2
                      have hnc : (H.neighborSet u).ncard ≤ ({x2} : Set V).ncard := by
                        rw [hdeg_b, Set.ncard_singleton]
                      exact (Set.eq_of_subset_of_ncard_le hsub hnc).symm
                    rw [hsing] at hv_eq
                    rw [Set.mem_singleton_iff.1 hv_eq]
                    exact q.mem_support_of_adj_toSubgraph hadj.symm
                  · have hx1 : x1 ∈ H.neighborSet u := hadj.adj_sub.symm
                    have hsing : H.neighborSet u = {x1} := by
                      have hsub : ({x1} : Set V) ⊆ H.neighborSet u :=
                        Set.singleton_subset_iff.2 hx1
                      have hnc : (H.neighborSet u).ncard ≤ ({x1} : Set V).ncard := by
                        rw [hdeg_b, Set.ncard_singleton]
                      exact (Set.eq_of_subset_of_ncard_le hsub hnc).symm
                    rw [hsing] at hv_eq
                    rw [Set.mem_singleton_iff.1 hv_eq]
                    exact q.mem_support_of_adj_toSubgraph hadj
              · have hnil : ¬ q.Nil := fun h ↦ hba h.eq.symm
                obtain ⟨e, he, hue⟩ :=
                  (q.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hy
                obtain ⟨y1, hy1⟩ : ∃ y1, q.toSubgraph.Adj u y1 := by
                  induction e using Sym2.ind with
                  | _ x1 x2 =>
                    have hadj := q.adj_toSubgraph_iff_mem_edges.mpr he
                    rcases Sym2.mem_iff.mp hue with rfl | rfl
                    · exact ⟨x2, hadj⟩
                    · exact ⟨x1, hadj.symm⟩
                obtain ⟨y2, hy2_ne, hy2⟩ := hq_path.exists_ne_adj_toSubgraph hu_a hu_b hy1
                have hpair : ({y1, y2} : Set V) ⊆ H.neighborSet u := by
                  intro z hz
                  rcases hz with rfl | rfl
                  · exact hy1.adj_sub
                  · exact hy2.adj_sub
                have heq : H.neighborSet u = {y1, y2} :=
                  (Set.eq_of_subset_of_ncard_le hpair
                    (by rw [Set.ncard_pair hy2_ne.symm]; exact hdeg_le_two u)).symm
                have hv_mem : v ∈ ({y1, y2} : Set V) := heq ▸ huv
                rcases hv_mem with rfl | rfl
                · exact q.mem_support_of_adj_toSubgraph hy1.symm
                · exact q.mem_support_of_adj_toSubgraph hy2.symm
        · intro hxq
          have hax : H.Reachable a x := ⟨q.takeUntil x hxq⟩
          exact (ConnectedComponent.mem_supp_iff c x).2
            ((ConnectedComponent.sound hax).symm.trans hc_eq.symm)
      -- Every internal vertex of `q` has degree 2 in `H`, hence cannot be in `A` or `B`.
      have hinternal_not_AB : ∀ x ∈ C, x ≠ a → x ≠ b → x ∉ A ∧ x ∉ B := by
        intro x hxC hxa hxb
        have hxq : x ∈ q.support := (hq_supp_eq x).1 (Finset.mem_filter.1 hxC).2
        have hnil : ¬ q.Nil := fun h ↦ hba h.eq.symm
        obtain ⟨e, he, hxe⟩ := (q.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hxq
        obtain ⟨y1, hy1⟩ : ∃ y1, q.toSubgraph.Adj x y1 := by
          induction e using Sym2.ind with
          | _ x1 x2 =>
            have hadj := q.adj_toSubgraph_iff_mem_edges.mpr he
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact ⟨x2, hadj⟩
            · exact ⟨x1, hadj.symm⟩
        obtain ⟨y2, hy2_ne, hy2⟩ := hq_path.exists_ne_adj_toSubgraph hxa hxb hy1
        have hdeg2 : 2 ≤ (H.neighborSet x).ncard := by
          rw [← Set.ncard_pair hy2_ne.symm]
          refine Set.ncard_le_ncard ?_
          intro z hz
          rcases hz with rfl | rfl
          · exact hy1.adj_sub
          · exact hy2.adj_sub
        refine ⟨fun hxA ↦ ?_, fun hxB ↦ ?_⟩
        · have hxM' := (Finset.mem_filter.1 hxA).2.1
          have hxM := (Finset.mem_filter.1 hxA).2.2
          obtain ⟨z, hz⟩ := hM'.exists_neighborSet_symmDiff_eq_singleton hxM hxM'
          rw [hz, Set.ncard_singleton] at hdeg2
          omega
        · have hxM := (Finset.mem_filter.1 hxB).2.1
          have hxM' := (Finset.mem_filter.1 hxB).2.2
          have hsym : H = M'.spanningCoe ∆ M.spanningCoe := by
            rw [hH_def, symmDiff_comm]
          obtain ⟨z, hz⟩ := hM.exists_neighborSet_symmDiff_eq_singleton hxM' hxM
          rw [hsym, hz, Set.ncard_singleton] at hdeg2
          omega
      rcases hM.xor_of_odd_ncard_neighborSet_symmDiff hM' hodd_b with ⟨hbM, hbM'⟩ | ⟨hbM', hbM⟩
      · -- Case 1: `b ∈ B`, so `C ∩ A = {a}` and `b ∈ C ∩ B`.
        have hCA : C ∩ A = {a} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxC, hxA⟩
            by_contra hxa
            by_cases hxb : x = b
            · subst hxb; exact (Finset.mem_filter.1 hxA).2.2 hbM
            · exact (hinternal_not_AB x hxC hxa hxb).1 hxA
          · rintro rfl; exact Finset.mem_inter.1 ha
        have hbCB : b ∈ C ∩ B := Finset.mem_inter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hbC⟩,
           Finset.mem_filter.2 ⟨Finset.mem_univ _, hbM, hbM'⟩⟩
        have h1 : 1 ≤ (C ∩ B).card := Finset.card_pos.2 ⟨b, hbCB⟩
        rw [hCA, Finset.card_singleton, mul_one]
        calc k = k * 1 := (mul_one k).symm
          _ ≤ k * (C ∩ B).card := Nat.mul_le_mul_left k h1
          _ ≤ k * (C ∩ B).card + (C ∩ MV).card := Nat.le_add_right _ _
      · -- Case 2: `b ∈ A`, so `q.mapLe hHG` is an `M`-augmenting path!
        have haug : M.IsAugmentingPath (q.mapLe hHG) := by
          refine ⟨hq_path.mapLe hHG, hba.symm, haM, hbM, ?_⟩
          refine (hM.isAlternating_symmDiff hM').mono fun x y hxy ↦ ?_
          rw [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_mapLe] at hxy
          exact hxy.adj_sub
        have hq_len_gt : 2 * k - 1 < q.length := by
          rw [hasNoShortAugmentingPath_iff] at hno
          have := hno a b (q.mapLe hHG) haug
          rwa [Walk.length_mapLe] at this
        have hCA_sub : C ∩ A ⊆ {a, b} := by
          intro x hx
          rcases Finset.mem_inter.1 hx with ⟨hxC, hxA⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnab
          push Not at hnab
          exact (hinternal_not_AB x hxC hnab.1 hnab.2).1 hxA
        have hCA_le : (C ∩ A).card ≤ 2 :=
          (Finset.card_le_card hCA_sub).trans (Finset.card_le_two)
        -- Every internal vertex of `q` is in `C ∩ MV`.
        have hC_eq_card : C.card = q.length + 1 := by
          have hsupp : C = q.support.toFinset := by
            ext x
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
            exact hq_supp_eq x
          rw [hsupp, List.toFinset_card_of_nodup hq_path.support_nodup, Walk.length_support]
        have hC_sub_MV : C \ {a, b} ⊆ C ∩ MV := by
          intro x hx
          rcases Finset.mem_sdiff.1 hx with ⟨hxC, hnab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnab
          refine Finset.mem_inter.2 ⟨hxC, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          have hx_map : x ∈ (q.mapLe hHG).support := by
            rw [Walk.mapLe, Walk.support_map]
            exact List.mem_map.2 ⟨x, (hq_supp_eq x).1 (Finset.mem_filter.1 hxC).2, rfl⟩
          exact haug.mem_verts_of_mem_support hx_map hnab.1 hnab.2
        have hMV_ge_odd : q.length - 1 ≤ (C ∩ MV).card := by
          have h1 : C.card - ({a, b} : Finset V).card ≤ (C \ {a, b}).card :=
            Finset.le_card_sdiff {a, b} C
          have h2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hba.symm
          have h3 : (C \ {a, b}).card ≤ (C ∩ MV).card := Finset.card_le_card hC_sub_MV
          omega
        -- `(C ∩ MV).card` is even because every `M`-edge on `C ∩ MV` stays inside `C ∩ MV`.
        have hMV_even : Even (C ∩ MV).card := by
          have hinv : ∀ x ∈ C ∩ MV, ∃ y ∈ C ∩ MV, M.Adj x y := by
            intro x hx
            have hxC : x ∈ c.supp := (Finset.mem_filter.1 (Finset.mem_inter.1 hx).1).2
            have hxM : x ∈ M.verts := (Finset.mem_filter.1 (Finset.mem_inter.1 hx).2).2
            obtain ⟨y, hy, -⟩ := hM hxM
            have hnotM' : ¬ M'.Adj x y := by
              intro hxy'
              have hdeg0 : H.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ by
                rw [SimpleGraph.mem_neighborSet, hH_def, SimpleGraph.symmDiff_adj] at hz
                rcases hz with ⟨hxz, hnz⟩ | ⟨hxz', hnz⟩
                · exact hnz ((hM.eq_of_adj_left hy hxz) ▸ hxy')
                · exact hnz ((hM'.eq_of_adj_left hxy' hxz') ▸ hy)
              have hxq : x ∈ q.support := (hq_supp_eq x).1 hxC
              have hnil : ¬ q.Nil := fun h ↦ hba h.eq.symm
              obtain ⟨e, he, hxe⟩ :=
                (q.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hxq
              induction e using Sym2.ind with
              | _ z1 z2 =>
                have hadj := q.adj_toSubgraph_iff_mem_edges.mpr he
                rcases Sym2.mem_iff.mp hxe with rfl | rfl
                · exact Set.notMem_empty z2 (hdeg0 ▸ hadj.adj_sub)
                · exact Set.notMem_empty z1 (hdeg0 ▸ hadj.adj_sub.symm)
            have hxyH : H.Adj x y := by
              rw [hH_def, SimpleGraph.symmDiff_adj]
              exact Or.inl ⟨hy, hnotM'⟩
            have hyC : y ∈ c.supp := (ConnectedComponent.mem_supp_iff c y).2
              ((ConnectedComponent.sound (Adj.reachable hxyH)).symm.trans
                ((ConnectedComponent.mem_supp_iff c x).1 hxC))
            exact ⟨y, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hyC⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, M.edge_vert hy.symm⟩⟩, hy⟩
          let Mc : G.Subgraph := {
            verts := ((C ∩ MV : Finset V) : Set V)
            Adj := fun x y ↦ x ∈ C ∩ MV ∧ y ∈ C ∩ MV ∧ M.Adj x y
            adj_sub := fun h ↦ M.adj_sub h.2.2
            edge_vert := fun h ↦ Finset.mem_coe.2 h.1
            symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
          }
          have hMc : Mc.IsMatching := by
            intro x hx
            have hx' : x ∈ C ∩ MV := Finset.mem_coe.1 hx
            obtain ⟨y, hy, hadj⟩ := hinv x hx'
            refine ⟨y, ⟨hx', hy, hadj⟩, fun z hz ↦ hM.eq_of_adj_left hz.2.2 hadj⟩
          have hcard2 := hMc.ncard_verts_eq_two_mul
          have hvcard : Mc.verts.ncard = (C ∩ MV).card := Set.ncard_coe_finset (C ∩ MV)
          rw [hvcard] at hcard2
          exact ⟨Mc.edgeSet.ncard, by omega⟩
        rcases hMV_even with ⟨m, hm⟩
        have hMV_ge : 2 * k ≤ (C ∩ MV).card := by omega
        calc k * (C ∩ A).card ≤ k * 2 := Nat.mul_le_mul_left k hCA_le
          _ = 2 * k := mul_comm k 2
          _ ≤ (C ∩ MV).card := hMV_ge
          _ ≤ k * (C ∩ B).card + (C ∩ MV).card := Nat.le_add_left _ _
    · rw [Finset.not_nonempty_iff_eq_empty.1 hA_empty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  -- Sum the component-wise inequality over all connected components of `H`.
  have hpart : ∀ S : Finset V,
      ∑ c : H.ConnectedComponent, ((Finset.univ.filter fun x ↦ x ∈ c.supp) ∩ S).card = S.card := by
    intro S
    have hdisj : ((Finset.univ : Finset H.ConnectedComponent) :
        Set H.ConnectedComponent).PairwiseDisjoint
        (fun c ↦ (Finset.univ.filter fun x ↦ x ∈ c.supp) ∩ S) := by
      intro c1 _ c2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : H.connectedComponentMk x = c1 :=
        (ConnectedComponent.mem_supp_iff c1 x).1 (Finset.mem_filter.1 (Finset.mem_inter.1 hx1).1).2
      have h2 : H.connectedComponentMk x = c2 :=
        (ConnectedComponent.mem_supp_iff c2 x).1 (Finset.mem_filter.1 (Finset.mem_inter.1 hx2).1).2
      exact hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, Finset.mem_filter,
      true_and]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨H.connectedComponentMk x, rfl, hx⟩⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset H.ConnectedComponent))
    fun c _ ↦ hcomp c
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hpart] at hsum
  have hA_ncard : A.card = (M'.verts \ M.verts).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [A]
  have hB_ncard : B.card = (M.verts \ M'.verts).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [B]
  have hMV_ncard : MV.card = M.verts.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [MV]
  rw [hA_ncard, hB_ncard, hMV_ncard] at hsum
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard M.verts M'.verts
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard M'.verts M.verts
  rw [Set.inter_comm] at h2
  have hMv := hM.ncard_verts_eq_two_mul
  have hM'v := hM'.ncard_verts_eq_two_mul
  nlinarith

/-- Component-wise additivity of `optMVC`: if a set `C` restricts to a minimum vertex cover on
every connected component of `G`, then `C` is a minimum vertex cover of `G`. -/
theorem isVertexCover_and_card_eq_optMVC_of_components {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Finset V}
    (hcomp : ∀ c : G.ConnectedComponent,
      (G.induce c.supp).IsVertexCover {v : c.supp | v.1 ∈ C} ∧
        ({v : c.supp | v.1 ∈ C} : Set c.supp).ncard = optMVC (G.induce c.supp)) :
    G.IsVertexCover (C : Set V) ∧ C.card = optMVC G := by
  classical
  let _ := Fintype.ofFinite V
  have hVC : G.IsVertexCover (C : Set V) := by
    intro u v huv
    let c := G.connectedComponentMk u
    have hu : u ∈ c.supp := rfl
    have hv : v ∈ c.supp :=
      (ConnectedComponent.mem_supp_iff c v).2 (ConnectedComponent.sound huv.reachable).symm
    rcases (hcomp c).1 (show (G.induce c.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) with h | h
    · exact Or.inl (Finset.mem_coe.2 h)
    · exact Or.inr (Finset.mem_coe.2 h)
  refine ⟨hVC, le_antisymm ?_ (optMVC_le_card_of_isVertexCover hVC)⟩
  obtain ⟨Copt, hCopt_vc, hCopt_card⟩ := exists_isVertexCover_card_eq_optMVC G
  rw [← hCopt_card]
  have hpart : ∀ S : Finset V,
      S.card = ∑ c : G.ConnectedComponent,
        (Finset.univ.filter fun v : c.supp ↦ v.1 ∈ S).card := by
    intro S
    have hcard_c : ∀ c : G.ConnectedComponent,
        (Finset.univ.filter fun v : c.supp ↦ v.1 ∈ S).card =
          (S.filter fun x ↦ x ∈ c.supp).card := by
      intro c
      refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).2, v.2⟩
      · intro v1 _ v2 _ h; exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, (Finset.mem_filter.1 hx).2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).1⟩, rfl⟩
    simp_rw [hcard_c]
    have hdisj : ((Finset.univ : Finset G.ConnectedComponent) :
        Set G.ConnectedComponent).PairwiseDisjoint (fun c ↦ S.filter fun x ↦ x ∈ c.supp) := by
      intro c1 _ c2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : G.connectedComponentMk x = c1 :=
        (ConnectedComponent.mem_supp_iff c1 x).1 (Finset.mem_filter.1 hx1).2
      have h2 : G.connectedComponentMk x = c2 :=
        (ConnectedComponent.mem_supp_iff c2 x).1 (Finset.mem_filter.1 hx2).2
      exact hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hx ↦ ⟨G.connectedComponentMk x, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hpart C, hpart Copt]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hnc : (Finset.univ.filter fun v : c.supp ↦ v.1 ∈ C).card =
      ({v : c.supp | v.1 ∈ C} : Set c.supp).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext v; simp
  rw [hnc, (hcomp c).2]
  refine optMVC_le_card_of_isVertexCover ?_
  intro u v huv
  rcases hCopt_vc huv with hu | hv
  · exact Or.inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩))
  · exact Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩))

/-! ### 1-Bit `OR`-Flooding Protocol -/

/-- Synchronous 1-bit `OR`-flooding protocol: in each round, every vertex sends its current flag
to all neighbors and sets its flag to the logical `OR` of its old flag and all received flags. -/
@[expose] def orFloodProtocol : PortProtocol Bool Bool Bool Bool where
  init _ b := b
  send _ _ s _ := s
  recv _ d s incoming := s || (List.finRange d).any incoming
  output s := s

private theorem orFloodProtocol_state_succ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → Bool) (r : ℕ) (u : V) :
    orFloodProtocol.state N x (r + 1) u =
      (orFloodProtocol.state N x r u ||
        (List.finRange (G.degree u)).any fun p ↦
          orFloodProtocol.state N x r ((N.port u).symm p).1) :=
  rfl

/-- Exact specification of `orFloodProtocol`: after `r` rounds, vertex `u` outputs `true` iff
some vertex `w` at distance at most `r` from `u` started with input `true`. -/
theorem orFloodProtocol_run_eq_true_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → Bool) (r : ℕ) (u : V) :
    orFloodProtocol.run N x r u = true ↔ ∃ w : V, G.edist w u ≤ r ∧ x w = true := by
  change orFloodProtocol.state N x r u = true ↔ _
  induction r generalizing u with
  | zero =>
    simp only [PortProtocol.state_zero, orFloodProtocol, Nat.cast_zero]
    constructor
    · intro h; exact ⟨u, by simp, h⟩
    · rintro ⟨w, hw, hxw⟩
      have h0 : G.edist w u = 0 := le_antisymm hw bot_le
      rwa [SimpleGraph.edist_eq_zero_iff.1 h0] at hxw
  | succ r ih =>
    rw [orFloodProtocol_state_succ, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (h | ⟨p, -, hp⟩)
      · obtain ⟨w, hw, hxw⟩ := (ih u).1 h
        exact ⟨w, hw.trans (by norm_cast; omega), hxw⟩
      · obtain ⟨w, hw, hxw⟩ := (ih ((N.port u).symm p).1).1 hp
        refine ⟨w, ?_, hxw⟩
        calc G.edist w u ≤ G.edist w ((N.port u).symm p).1 + G.edist ((N.port u).symm p).1 u :=
              SimpleGraph.edist_triangle
          _ ≤ ↑r + 1 :=
              add_le_add hw (by rw [SimpleGraph.edist_eq_one_iff_adj.2 ((N.port u).symm p).2.symm])
          _ = ↑(r + 1) := by norm_cast
    · rintro ⟨w, hw, hxw⟩
      by_cases hle : G.edist w u ≤ r
      · exact Or.inl ((ih u).2 ⟨w, hle, hxw⟩)
      · right
        have hreach : G.Reachable w u := by
          rw [← SimpleGraph.edist_ne_top_iff_reachable]
          intro htop; rw [htop] at hw; exact absurd hw (by simp)
        obtain ⟨q, hq_len⟩ := hreach.exists_walk_length_eq_dist
        have hwu : w ≠ u := by
          rintro rfl; exact hle (by simp)
        have hrev_not_nil : ¬ q.reverse.Nil := fun h ↦ hwu h.eq.symm
        cases hrq : q.reverse with
        | nil => exact absurd (hrq ▸ Walk.Nil.nil) hrev_not_nil
        | @cons _ nb _ hadj tail =>
          have hq_le : q.length ≤ r + 1 := by
            have : (G.dist w u : ℕ∞) ≤ ↑(r + 1) := by
              rwa [← hreach.coe_dist_eq_edist] at hw
            exact_mod_cast hq_len ▸ this
          have htail_len : tail.length ≤ r := by
            have h1 : q.reverse.length = q.length := Walk.length_reverse q
            rw [hrq, Walk.length_cons] at h1
            omega
          have hwed : G.edist w nb ≤ r := by
            have h1 := SimpleGraph.edist_le tail.reverse
            rw [Walk.length_reverse] at h1
            exact h1.trans (by exact_mod_cast htail_len)
          let p : Fin (G.degree u) := N.port u ⟨nb, hadj⟩
          refine ⟨p, List.mem_finRange p, ?_⟩
          have hp_nb : ((N.port u).symm p).1 = nb := by simp [p]
          rw [hp_nb]
          exact (ih nb).2 ⟨w, hwed, hxw⟩

/-! ### Generic Protocol Combinators for Multi-Stage Epochs -/

/-- Repeat a homogeneous `PortProtocol I S M I` in consecutive phases of `t` rounds each,
passing the output of phase `j` as the input to phase `j + 1`. -/
@[expose] def portRepeat {I S M : Type*} (t : ℕ) (P : PortProtocol I S M I) :
    PortProtocol I S M I where
  init := P.init
  send r d s p := P.send (r % t) d s p
  recv r d s incoming :=
    let s' := P.recv (r % t) d s incoming
    if (r + 1) % t = 0 then P.init d (P.output s') else s'
  output s := P.output s

private theorem portRepeat_state_succ {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (t : ℕ) (P : PortProtocol I S M I) (x : V → I) (r : ℕ) (u : V) :
    (portRepeat t P).state N x (r + 1) u =
      let s' := P.recv (r % t) (G.degree u) ((portRepeat t P).state N x r u)
        (fun p ↦ P.send (r % t) (G.degree ((N.port u).symm p).1)
          ((portRepeat t P).state N x r ((N.port u).symm p).1)
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))
      if (r + 1) % t = 0 then P.init (G.degree u) (P.output s') else s' :=
  rfl

/-- For `t > 0`, running `portRepeat t P` for `k * t` rounds equals iterating `P.run N · t` `k`
times whenever `P.output (P.init d x) = x`. -/
theorem portRepeat_run {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {t : ℕ} (ht : 0 < t) (P : PortProtocol I S M I)
    (hinit : ∀ d x, P.output (P.init d x) = x) (k : ℕ) (x : V → I) :
    (portRepeat t P).run N x (k * t) = (fun y ↦ P.run N y t)^[k] x := by
  have hstep : ∀ (q : ℕ) (y : V → I),
      (∀ u, (portRepeat t P).state N x (q * t) u = P.init (G.degree u) (y u)) →
      ∀ r < t, ∀ u, (portRepeat t P).state N x (q * t + r) u = P.state N y r u := by
    intro q y hy r
    induction r with
    | zero =>
      intro _ u
      rw [Nat.add_zero, PortProtocol.state_zero]
      exact hy u
    | succ r ih =>
      intro hr u
      rw [← Nat.add_assoc, portRepeat_state_succ, PortProtocol.state_succ]
      have hmod : (q * t + r) % t = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hmod1 : (q * t + r + 1) % t ≠ 0 := by
        have h1 : (q * t + r + 1) % t = r + 1 := by
          rw [show q * t + r + 1 = (r + 1) + q * t by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hr]
        omega
      dsimp only
      simp only [hmod, hmod1, ↓reduceIte]
      rw [ih (by omega) u]
      congr 1
      funext p
      rw [ih (by omega) ((N.port u).symm p).1]
  have hphase : ∀ q : ℕ, ∀ u,
      (portRepeat t P).state N x (q * t) u =
        P.init (G.degree u) (((fun y ↦ P.run N y t)^[q] x) u) := by
    intro q
    induction q with
    | zero => intro u; simp [PortProtocol.state_zero, portRepeat]
    | succ q ih =>
      intro u
      have h1 : (q + 1) * t = (q * t + (t - 1)) + 1 := by
        rw [Nat.add_mul, one_mul]; omega
      rw [h1, portRepeat_state_succ]
      have hmod : (q * t + (t - 1)) % t = t - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hmod1 : (q * t + (t - 1) + 1) % t = 0 := by
        rw [show q * t + (t - 1) + 1 = (q + 1) * t by omega, Nat.mul_mod_left]
      dsimp only
      simp only [hmod, hmod1, ↓reduceIte]
      set y := (fun y ↦ P.run N y t)^[q] x
      have hprev := hstep q y ih (t - 1) (by omega)
      rw [hprev u]
      have hnext : P.recv (t - 1) (G.degree u) (P.state N y (t - 1) u)
          (fun p ↦ P.send (t - 1) (G.degree ((N.port u).symm p).1)
            ((portRepeat t P).state N x (q * t + (t - 1)) ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) =
          P.state N y t u := by
        have ht1 : t = (t - 1) + 1 := by omega
        conv_rhs => rw [ht1, PortProtocol.state_succ]
        congr 1
        funext p
        rw [hprev ((N.port u).symm p).1]
      rw [hnext, Function.iterate_succ_apply']
      rfl
  funext u
  rw [PortProtocol.run, hphase k u]
  exact hinit (G.degree u) _


/-- Append two homogeneous `PortProtocol I S M I` protocols without growing the state type. -/
@[expose] def portAppend {I S M : Type*} (P₁ : PortProtocol I S M I) (t₁ : ℕ)
    (P₂ : PortProtocol I S M I) : PortProtocol I S M I where
  init d x := if t₁ = 0 then P₂.init d x else P₁.init d x
  send r d s p := if r < t₁ then P₁.send r d s p else P₂.send (r - t₁) d s p
  recv r d s inc :=
    if r < t₁ then
      let s' := P₁.recv r d s inc
      if r + 1 = t₁ then P₂.init d (P₁.output s') else s'
    else P₂.recv (r - t₁) d s inc
  output s := P₂.output s

/-- Initialization equation for `portAppend`. -/
theorem portAppend_init {I S M : Type*} (P₁ : PortProtocol I S M I) (t₁ : ℕ)
    (P₂ : PortProtocol I S M I) (d : ℕ) (x : I) :
    (portAppend P₁ t₁ P₂).init d x = if t₁ = 0 then P₂.init d x else P₁.init d x := rfl

/-- Running `portAppend P₁ t₁ P₂` for `t₁ + t₂` rounds equals running `P₁` for `t₁` rounds and
then `P₂` for `t₂` rounds on the output (assuming `P₁.output ∘ P₁.init = id` when `t₁ = 0`). -/
theorem portAppend_run {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P₁ : PortProtocol I S M I) (t₁ : ℕ)
    (hinit₁ : ∀ d x, P₁.output (P₁.init d x) = x)
    (P₂ : PortProtocol I S M I) (x : V → I) (t₂ : ℕ) :
    (portAppend P₁ t₁ P₂).run N x (t₁ + t₂) = P₂.run N (P₁.run N x t₁) t₂ := by
  have hbase : ∀ u, (portAppend P₁ t₁ P₂).state N x t₁ u =
      P₂.init (G.degree u) (P₁.run N x t₁ u) := by
    by_cases ht : t₁ = 0
    · subst ht
      intro u
      simp only [PortProtocol.state_zero, portAppend, ↓reduceIte, PortProtocol.run, hinit₁]
    · have hlt_state : ∀ r < t₁, ∀ u,
          (portAppend P₁ t₁ P₂).state N x r u = P₁.state N x r u := by
        intro r
        induction r with
        | zero => intro _ u; simp [PortProtocol.state_zero, portAppend, ht]
        | succ r ih =>
          intro hr u
          rw [PortProtocol.state_succ, PortProtocol.state_succ]
          change (if r < t₁ then
              let s' := P₁.recv r (G.degree u) ((portAppend P₁ t₁ P₂).state N x r u)
                (fun p ↦ if r < t₁ then
                    P₁.send r (G.degree ((N.port u).symm p).1)
                      ((portAppend P₁ t₁ P₂).state N x r ((N.port u).symm p).1)
                      (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)
                  else _)
              if r + 1 = t₁ then P₂.init (G.degree u) (P₁.output s') else s'
            else _) = _
          simp only [show r < t₁ by omega, show r + 1 ≠ t₁ by omega, ↓reduceIte]
          rw [ih (by omega) u]
          congr 1; funext p; rw [ih (by omega) ((N.port u).symm p).1]
      intro u
      have ht1 : (t₁ - 1) + 1 = t₁ := by omega
      have hlast : (portAppend P₁ t₁ P₂).state N x ((t₁ - 1) + 1) u =
          P₂.init (G.degree u) (P₁.run N x ((t₁ - 1) + 1) u) := by
        rw [PortProtocol.state_succ]
        change (if t₁ - 1 < t₁ then
            let s' := P₁.recv (t₁ - 1) (G.degree u) ((portAppend P₁ t₁ P₂).state N x (t₁ - 1) u)
              (fun p ↦ if t₁ - 1 < t₁ then
                  P₁.send (t₁ - 1) (G.degree ((N.port u).symm p).1)
                    ((portAppend P₁ t₁ P₂).state N x (t₁ - 1) ((N.port u).symm p).1)
                    (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)
                else _);
            if t₁ - 1 + 1 = t₁ then P₂.init (G.degree u) (P₁.output s') else s'
          else _) = _
        simp only [show t₁ - 1 < t₁ by omega, ht1, ↓reduceIte]
        congr 1
        conv_rhs => rw [PortProtocol.run, ← ht1, PortProtocol.state_succ]
        congr 1
        rw [hlt_state (t₁ - 1) (by omega) u]
        congr 1; funext p; rw [hlt_state (t₁ - 1) (by omega) ((N.port u).symm p).1]
      rwa [ht1] at hlast
  have hstep : ∀ s u, (portAppend P₁ t₁ P₂).state N x (t₁ + s) u =
      P₂.state N (P₁.run N x t₁) s u := by
    intro s
    induction s with
    | zero => intro u; simpa using hbase u
    | succ s ih =>
      intro u
      rw [← Nat.add_assoc, PortProtocol.state_succ, PortProtocol.state_succ]
      change (if t₁ + s < t₁ then _ else
          P₂.recv (t₁ + s - t₁) (G.degree u) ((portAppend P₁ t₁ P₂).state N x (t₁ + s) u)
            (fun p ↦ if t₁ + s < t₁ then _ else
              P₂.send (t₁ + s - t₁) (G.degree ((N.port u).symm p).1)
                ((portAppend P₁ t₁ P₂).state N x (t₁ + s) ((N.port u).symm p).1)
                (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))) = _
      simp only [show ¬ t₁ + s < t₁ by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [ih u]
      congr 1; funext p; rw [ih ((N.port u).symm p).1]
  funext u
  exact congrArg P₂.output (hstep t₂ u)


/-- A `LocalBipartiteMatchingInput` assignment `x` is consistent with a bipartition `side` and a
matching `M` of `G` if every vertex's `side`, `uid`, and `matchedPort` accurately reflect `side`
and `M`. -/
@[expose] def IsValidBipartiteMatchingInput {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (side : V → Bool) (M : G.Subgraph)
    (x : V → LocalBipartiteMatchingInput) : Prop :=
  M.IsMatching ∧
  (∀ u v, G.Adj u v → side u ≠ side v) ∧
  (∀ u, (x u).uid = uid u ∧ (x u).side = side u) ∧
  (∀ u, match (x u).matchedPort with
    | none => u ∉ M.verts
    | some p => ∃ hp : p < G.degree u, M.Adj u ((N.port u).symm ⟨p, hp⟩).1)

/-- Convert any valid port-indexed matching assignment into a `G.Subgraph`. -/
@[expose] def matchingOfPorts {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (mp : V → Option ℕ) : G.Subgraph where
  verts := {u : V | ∃ p : Fin (G.degree u), mp u = some p.val ∧
    let nb := (N.port u).symm p
    mp nb.1 = some (N.port nb.1 ⟨u, nb.2.symm⟩).val}
  Adj u v := ∃ h : G.Adj u v,
    mp u = some (N.port u ⟨v, h⟩).val ∧ mp v = some (N.port v ⟨u, h.symm⟩).val
  adj_sub := fun h ↦ h.1
  edge_vert := fun {u v} ⟨h, hu, hv⟩ ↦ by
    refine ⟨N.port u ⟨v, h⟩, hu, ?_⟩
    have hnb : (N.port u).symm (N.port u ⟨v, h⟩) = ⟨v, h⟩ := (N.port u).symm_apply_apply ⟨v, h⟩
    dsimp only
    rw [hnb]
    exact hv
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩⟩

/-- If `mp` is symmetric across edges (every `mp u = some p` has `p < deg u` and its neighbor
points back), then `matchingOfPorts N mp` is a matching whose `matchedPort` matches `mp`. -/
theorem matchingOfPorts_isMatching {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (mp : V → Option ℕ)
    (hsym : ∀ u p, mp u = some p → ∃ hp : p < G.degree u,
      let v := ((N.port u).symm ⟨p, hp⟩).1
      mp v = some (N.port v ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val) :
    (matchingOfPorts N mp).IsMatching ∧
    ∀ u, match mp u with
      | none => u ∉ (matchingOfPorts N mp).verts
      | some p => ∃ hp : p < G.degree u,
          (matchingOfPorts N mp).Adj u ((N.port u).symm ⟨p, hp⟩).1 := by
  constructor
  · intro u hu
    rcases hu with ⟨p, hpu, hpv⟩
    let v := ((N.port u).symm p).1
    have hadj : G.Adj u v := ((N.port u).symm p).2
    have hport_v : N.port u ⟨v, hadj⟩ = p := (N.port u).apply_symm_apply p
    refine ⟨v, ⟨hadj, by rw [hport_v]; exact hpu, hpv⟩, ?_⟩
    intro w ⟨hw_adj, hwu, _⟩
    have hpeq : N.port u ⟨w, hw_adj⟩ = p := by
      ext; exact (Option.some.inj (hwu.symm.trans hpu))
    have := congrArg (fun q ↦ ((N.port u).symm q).1) hpeq
    simpa [v] using this
  · intro u
    cases h : mp u with
    | none =>
      rintro ⟨p, hpu, -⟩
      rw [h] at hpu; exact nomatch hpu
    | some p =>
      obtain ⟨hp, hv⟩ := hsym u p h
      have hport_v : N.port u ⟨((N.port u).symm ⟨p, hp⟩).1, ((N.port u).symm ⟨p, hp⟩).2⟩ =
          ⟨p, hp⟩ := (N.port u).apply_symm_apply ⟨p, hp⟩
      refine ⟨hp, ((N.port u).symm ⟨p, hp⟩).2, ?_, hv⟩
      rw [hport_v]; exact h


end Papers.arxiv_2011_10014
