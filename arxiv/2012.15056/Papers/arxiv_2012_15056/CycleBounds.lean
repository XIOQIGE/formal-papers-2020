module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15056.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Cycle-Multiplicity Degree Bounds and Block Peeling (Section 4.1)

This module proves the structural graph-theoretic bounds underpinning Section 4.1
(`main.tex:319-333`) of Debarsho Sannyasi, *"Improved Approximation Algorithms for Weighted Edge
Coloring of Graphs"* (`arXiv:2012.15056`):

- **`HasMaxCyclesPerEdge.of_injective_hom`**: cycle-multiplicity bounds are inherited by subgraphs
  and induced subgraphs via injective graph homomorphisms.
- **`degree_le_add_one_of_isVertexConnected_two`**: in any finite 2-vertex-connected graph where
  every edge lies in at most `y` simple cycles, every vertex has degree at most `y + 1`.
- **`two_mul_degree_sub_one_le_of_isVertexConnected_two`**: in any finite 2-vertex-connected graph
  where every edge lies in at most `y` simple cycles and every vertex other than at most one
  exceptional vertex has degree at least `3`, every non-exceptional vertex `w` satisfies
  `2 * (degree w - 1) ≤ y`.
- **`block_extend_coloring`**: any pre-coloring (in `Fin K`, `K ≥ y + 2`) of edges incident to a
  root `r` in a finite 2-vertex-connected block `B` with `HasMaxCyclesPerEdge B y` extends to all
  edges of `B` so that every vertex `u ≠ r` receives pairwise distinct colors on all its incident
  edges in `B`.
-/

public section

namespace Papers.arxiv_2012_15056

universe u v

/-! ### Cycle incidence and subgraph monotonicity -/

/-- A simple cycle `c : G.Walk u u` contains at most two edges incident to its base vertex `u`. -/
theorem cycle_incident_edges_card_le_two {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    (c.edges.toFinset.filter (fun e ↦ u ∈ e)).card ≤ 2 := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hget_u : ∀ i ≤ c.length, c.getVert i = u → i = 0 ∨ i = c.length := by
    intro i hi hiu
    by_cases h0 : i = 0
    · exact Or.inl h0
    · right
      have hlen_tail : c.support.tail.length = c.length := by
        simp [SimpleGraph.Walk.length_support]
      have hidx_i : i - 1 < c.support.tail.length := by omega
      have hidx_end : c.length - 1 < c.support.tail.length := by omega
      have hget_tail : ∀ j, (hj : j < c.length) → c.support.tail[j]'(by omega) = c.getVert (j + 1)
          := fun j hj ↦ by
        rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
      have hi_eq : c.support.tail[i - 1]'hidx_i = u := by
        have := hget_tail (i - 1) (by omega)
        have h1 : i - 1 + 1 = i := by omega
        rw [h1, hiu] at this
        exact this
      have hend_eq : c.support.tail[c.length - 1]'hidx_end = u := by
        have := hget_tail (c.length - 1) (by omega)
        have h1 : c.length - 1 + 1 = c.length := by omega
        rw [h1, SimpleGraph.Walk.getVert_length] at this
        exact this
      have heq_idx := (List.Nodup.getElem_inj_iff hnodup).1 (hi_eq.trans hend_eq.symm)
      omega
  have hsub : c.edges.toFinset.filter (fun e ↦ u ∈ e) ⊆
      ({s(u, c.getVert 1), s(c.getVert (c.length - 1), u)} : Finset (Sym2 V)) := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨he_mem, hu_e⟩
    have he_list : e ∈ c.edges := List.mem_toFinset.1 he_mem
    rcases List.mem_iff_getElem.1 he_list with ⟨i, hi, rfl⟩
    have hi_len : i < c.length := by simpa [SimpleGraph.Walk.length_edges] using hi
    have hedge : c.edges[i]'hi = s(c.getVert i, c.getVert (i + 1)) :=
      SimpleGraph.Walk.getElem_edges hi
    rw [hedge] at hu_e ⊢
    rw [Sym2.mem_iff] at hu_e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hu_e with h1 | h2
    · rcases hget_u i (by omega) h1.symm with rfl | hbad
      · left; simp
      · omega
    · rcases hget_u (i + 1) (by omega) h2.symm with hbad | hlast
      · omega
      · right
        have hi_eq : i = c.length - 1 := by omega
        have hlen1 : c.length - 1 + 1 = c.length := by omega
        rw [hi_eq, hlen1, SimpleGraph.Walk.getVert_length]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- A cycle `c : G.Walk u u` cannot contain three distinct edges incident to `u`. -/
theorem cycle_not_three_incident {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {u x₀ x₁ x₂ : V} {c : G.Walk u u} (hc : c.IsCycle)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (h0 : s(u, x₀) ∈ c.edges.toFinset) (h1 : s(u, x₁) ∈ c.edges.toFinset)
    (h2 : s(u, x₂) ∈ c.edges.toFinset) : False := by
  have he01 : s(u, x₀) ≠ s(u, x₁) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨_, hx⟩ | ⟨hux, hx⟩
    · exact h01 hx
    · exact h01 (hx.trans hux)
  have he02 : s(u, x₀) ≠ s(u, x₂) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨_, hx⟩ | ⟨hux, hx⟩
    · exact h02 hx
    · exact h02 (hx.trans hux)
  have he12 : s(u, x₁) ≠ s(u, x₂) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨_, hx⟩ | ⟨hux, hx⟩
    · exact h12 hx
    · exact h12 (hx.trans hux)
  have hsub : ({s(u, x₀), s(u, x₁), s(u, x₂)} : Finset (Sym2 V)) ⊆
      c.edges.toFinset.filter (fun e ↦ u ∈ e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      exact Finset.mem_filter.2 ⟨by assumption, Sym2.mem_mk_left _ _⟩
  have hcard3 : ({s(u, x₀), s(u, x₁), s(u, x₂)} : Finset (Sym2 V)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he01, he02]),
      Finset.card_insert_of_notMem (by simp [he12]), Finset.card_singleton]
  have hle := (Finset.card_le_card hsub).trans (cycle_incident_edges_card_le_two hc)
  omega

/-- Cycle-multiplicity bounds are inherited along any injective graph homomorphism `f : H →g G`. -/
theorem HasMaxCyclesPerEdge.of_injective_hom {W : Type v} {V : Type u} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {y : ℕ}
    (hG : HasMaxCyclesPerEdge G y) (f : H →g G) (hf : Function.Injective f) :
    HasMaxCyclesPerEdge H y := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite W := Finite.of_injective f hf
  have : Fintype W := Fintype.ofFinite W
  refine HasMaxCyclesPerEdge.of_forall fun e he ↦ ?_
  have hf_sym2 : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  have heG : Sym2.map f e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | _ a b => exact f.map_rel he
  let img : Finset (Sym2 W) → Finset (Sym2 V) := fun s ↦ s.image (Sym2.map f)
  have himg_inj : Function.Injective img := fun s₁ s₂ h ↦ by
    ext x
    have hx : Sym2.map f x ∈ img s₁ ↔ Sym2.map f x ∈ img s₂ := by rw [h]
    simpa [img, Finset.mem_image, hf_sym2.eq_iff] using hx
  have hmaps : Set.MapsTo img (cyclesContaining H e) (cyclesContaining G (Sym2.map f e)) := by
    intro s hs
    rcases mem_cyclesContaining_iff.1 hs with ⟨hs_cyc, he_s⟩
    rcases mem_simpleCycleEdgeSets_iff.1 hs_cyc with ⟨v, c, hc, rfl⟩
    refine mem_cyclesContaining_iff.2
      ⟨mem_simpleCycleEdgeSets_iff.2 ⟨f v, c.map f, hc.map hf, ?_⟩, ?_⟩
    · ext x
      simp [img, SimpleGraph.Walk.edges_map, List.mem_toFinset]
    · exact Finset.mem_image_of_mem _ he_s
  have hcard : (cyclesContaining H e).ncard ≤ (cyclesContaining G (Sym2.map f e)).ncard := by
    rw [← Set.ncard_image_of_injective (cyclesContaining H e) himg_inj]
    exact Set.ncard_le_ncard (Set.image_subset_iff.2 hmaps) (Set.toFinite _)
  exact hcard.trans (hG.le_of_mem heG)

/-- Cycle-multiplicity bounds are inherited by induced subgraphs `G.induce s`. -/
theorem HasMaxCyclesPerEdge.induce {V : Type u} [Finite V] {G : SimpleGraph V} {y : ℕ}
    (hG : HasMaxCyclesPerEdge G y) (s : Set V) :
    HasMaxCyclesPerEdge (G.induce s) y :=
  hG.of_injective_hom (SimpleGraph.Embedding.induce s).toHom Subtype.val_injective

/-- Cycle-multiplicity bounds are inherited by spanning subgraphs `H ≤ G`. -/
theorem HasMaxCyclesPerEdge.mono_le {V : Type u} [Finite V] {H G : SimpleGraph V} {y : ℕ}
    (hG : HasMaxCyclesPerEdge G y) (hHG : H ≤ G) :
    HasMaxCyclesPerEdge H y :=
  hG.of_injective_hom (SimpleGraph.Hom.ofLE hHG) Function.injective_id

/-! ### Lemma B(1): Degree bound `deg(u) ≤ y + 1` in a 2-vertex-connected graph -/

/-- In any finite 2-vertex-connected simple graph where every edge lies in at most `y` simple
cycles, every vertex has degree at most `y + 1`. -/
theorem degree_le_add_one_of_isVertexConnected_two {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {y : ℕ}
    (h2 : G.IsVertexConnected 2) (hy : HasMaxCyclesPerEdge G y) (u : V) :
    G.degree u ≤ y + 1 := by
  classical
  by_cases hdeg0 : G.degree u = 0
  · omega
  have hne : (G.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  rcases hne with ⟨x₀, hx₀⟩
  have hadj₀ : G.Adj u x₀ := (G.mem_neighborFinset u x₀).1 hx₀
  let S : Finset V := (G.neighborFinset u).erase x₀
  have hchoice : ∀ x ∈ S, ∃ c : G.Walk u u,
      c.IsCycle ∧ s(u, x₀) ∈ c.edges ∧ s(u, x) ∈ c.edges := fun x hx ↦ by
    have hadj_x : G.Adj u x := (G.mem_neighborFinset u x).1 (Finset.mem_erase.1 hx).2
    exact h2.exists_isCycle_mem_edges_mem_edges hadj₀ hadj_x (Sym2.mem_mk_left u x₀)
  let f : V → Finset (Sym2 V) := fun x ↦
    if h : x ∈ S then (hchoice x h).choose.edges.toFinset else ∅
  have hf_mem : ∀ x ∈ S, f x ∈ cyclesContaining G s(u, x₀) := fun x hx ↦ by
    simp only [f, dite_eq_left hx]
    rcases (hchoice x hx).choose_spec with ⟨hcyc, h0, _⟩
    exact mem_cyclesContaining_iff.2 ⟨mem_simpleCycleEdgeSets_iff.2
      ⟨u, (hchoice x hx).choose, hcyc, rfl⟩, List.mem_toFinset.2 h0⟩
  have hf_inj : Set.InjOn f (S : Set V) := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne_x
    have hx₁' : x₁ ∈ S := hx₁
    have hx₂' : x₂ ∈ S := hx₂
    simp only [f, dite_eq_left hx₁', dite_eq_left hx₂'] at heq
    rcases (hchoice x₁ hx₁').choose_spec with ⟨hcyc₁, h0₁, h1₁⟩
    rcases (hchoice x₂ hx₂').choose_spec with ⟨_, _, h2₂⟩
    have h2₁ : s(u, x₂) ∈ (hchoice x₁ hx₁').choose.edges.toFinset := by
      rw [heq]; exact List.mem_toFinset.2 h2₂
    exact cycle_not_three_incident hcyc₁
      (Finset.mem_erase.1 hx₁').1.symm (Finset.mem_erase.1 hx₂').1.symm hne_x
      (List.mem_toFinset.2 h0₁) (List.mem_toFinset.2 h1₁) h2₁
  have hcard_le : S.card ≤ (cyclesContaining G s(u, x₀)).ncard := by
    have hsub : ((S.image f : Finset (Finset (Sym2 V))) : Set (Finset (Sym2 V))) ⊆
        cyclesContaining G s(u, x₀) := by
      intro s hs
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hs) with ⟨x, hx, rfl⟩
      exact hf_mem x hx
    rw [← Finset.card_image_of_injOn hf_inj, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hScard : S.card + 1 = G.degree u := by
    rw [Finset.card_erase_add_one hx₀, SimpleGraph.card_neighborFinset_eq_degree]
  have hy_bound := hy.le_of_mem (G.mem_edgeSet.2 hadj₀)
  omega

/-! ### Lemma B(2): Two-path cycle lower bound `2 * (deg w - 1) ≤ y` -/

private theorem walk_support_eq_cons {V : Type u} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support = u :: p.support.tail := by
  cases p <;> rfl

private theorem two_edgeDisjoint_paths_of_isVertexConnected_two {V : Type u} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) {s t : V} (hst : s ≠ t) :
    ∃ p₁ p₂ : G.Walk s t, p₁.IsPath ∧ p₂.IsPath ∧
      (∀ e ∈ p₁.edges, e ∉ p₂.edges) ∧ p₁.edges ≠ [] := by
  classical
  rcases h2.exists_isCycle_mem_support hst with ⟨c, hc, ht⟩
  let p₁ : G.Walk s t := c.takeUntil t ht
  let p₂ : G.Walk s t := (c.dropUntil t ht).reverse
  have hp₁ : p₁.IsPath := hc.isPath_takeUntil ht
  have hp₂ : p₂.IsPath := by
    have hdrop : (c.dropUntil t ht).IsPath := by
      have hspec := SimpleGraph.Walk.take_spec c ht
      have hsup_nodup : c.support.tail.Nodup := hc.support_nodup
      rw [SimpleGraph.Walk.isPath_def]
      have hsub_tail : (c.dropUntil t ht).support.Sublist c.support.tail := by
        have htake_ne : p₁.length ≠ 0 := by
          intro h0
          exact hst (SimpleGraph.Walk.eq_of_length_eq_zero h0)
        have hsup_eq : c.support = p₁.support.dropLast ++ (c.dropUntil t ht).support := by
          have h1 := congrArg SimpleGraph.Walk.support hspec
          rw [SimpleGraph.Walk.support_append] at h1
          have hne_p₁ : p₁.support ≠ [] := SimpleGraph.Walk.support_ne_nil p₁
          have hdrop_eq : p₁.support = p₁.support.dropLast ++ [t] :=
            (List.dropLast_append_getLast hne_p₁).symm.trans
              (by rw [SimpleGraph.Walk.getLast_support])
          have hdrop_cons : t :: (c.dropUntil t ht).support.tail = (c.dropUntil t ht).support :=
            (walk_support_eq_cons (c.dropUntil t ht)).symm
          calc
            c.support = p₁.support ++ (c.dropUntil t ht).support.tail := h1.symm
            _ = (p₁.support.dropLast ++ [t]) ++ (c.dropUntil t ht).support.tail :=
              congrArg (· ++ (c.dropUntil t ht).support.tail) hdrop_eq
            _ = p₁.support.dropLast ++ (t :: (c.dropUntil t ht).support.tail) := by
              rw [List.append_assoc, List.singleton_append]
            _ = p₁.support.dropLast ++ (c.dropUntil t ht).support := by rw [hdrop_cons]
        cases hdl : p₁.support.dropLast with
        | nil =>
          have hlen_dl := congrArg List.length hdl
          rw [List.length_dropLast, List.length_nil, SimpleGraph.Walk.length_support] at hlen_dl
          omega
        | cons a l =>
          rw [hdl, List.cons_append] at hsup_eq
          rw [hsup_eq, List.tail_cons]
          exact List.sublist_append_right l _
      exact hsup_nodup.sublist hsub_tail
    exact hdrop.reverse
  have hdisj : ∀ e ∈ p₁.edges, e ∉ p₂.edges := by
    intro e he₁ he₂
    have he₂' : e ∈ (c.dropUntil t ht).edges := by
      simpa [p₂, SimpleGraph.Walk.edges_reverse] using he₂
    have happ : c.edges = p₁.edges ++ (c.dropUntil t ht).edges := by
      rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec c ht]
    have hnodup : c.edges.Nodup := hc.edges_nodup
    rw [happ, List.nodup_append] at hnodup
    exact hnodup.2.2 e he₁ e he₂' rfl
  have hne : p₁.edges ≠ [] := by
    intro hemp
    have hlen : p₁.length = 0 := by
      simpa [SimpleGraph.Walk.length_edges] using congrArg List.length hemp
    exact hst (SimpleGraph.Walk.eq_of_length_eq_zero hlen)
  exact ⟨p₁, p₂, hp₁, hp₂, hdisj, hne⟩

private theorem cycle_from_vertex_path {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {w x₁ x₂ : V} (h₁ : G.Adj w x₁) (h₂ : G.Adj w x₂) (hne : x₁ ≠ x₂)
    {p : (G.induce {v : V | v ≠ w}).Walk ⟨x₁, h₁.ne'⟩ ⟨x₂, h₂.ne'⟩} (hp : p.IsPath) :
    let c : G.Walk w w := SimpleGraph.Walk.cons h₁
      ((p.map (SimpleGraph.Embedding.induce {v : V | v ≠ w}).toHom).concat h₂.symm)
    c.IsCycle ∧
      s(w, x₁) ∈ c.edges.toFinset ∧
      s(w, x₂) ∈ c.edges.toFinset ∧
      ∀ e ∈ p.edges, Sym2.map Subtype.val e ∈ c.edges.toFinset ∧ w ∉ Sym2.map Subtype.val e := by
  intro c
  let q : G.Walk x₁ x₂ := p.map (SimpleGraph.Embedding.induce {v : V | v ≠ w}).toHom
  have hq_path : q.IsPath := hp.map Subtype.val_injective
  have hw_not_q : w ∉ q.support := by
    intro hmem
    have hmap : q.support = p.support.map Subtype.val := SimpleGraph.Walk.support_map _ p
    rw [hmap, List.mem_map] at hmem
    rcases hmem with ⟨⟨v, hv⟩, _, hvw⟩
    exact hv hvw
  have hedges : c.edges = s(w, x₁) :: (q.edges ++ [s(x₂, w)]) := by
    have hcat : (q.concat h₂.symm).edges = q.edges ++ [s(x₂, w)] := by
      simp [List.concat_eq_append]
    exact (SimpleGraph.Walk.edges_cons h₁ (q.concat h₂.symm)).trans
      (congrArg (s(w, x₁) :: ·) hcat)
  have hc_cyc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, hedges, List.nodup_cons, List.nodup_append]
      have hw_not_qe : ∀ e ∈ q.edges, w ∉ e := fun e he hw ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact hw_not_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges q he)
          · exact hw_not_q (SimpleGraph.Walk.snd_mem_support_of_mem_edges q he)
      refine ⟨?_, hq_path.isTrail.edges_nodup, List.nodup_singleton _, ?_⟩
      · intro hmem
        rcases List.mem_append.1 hmem with hq_m | hlast
        · exact hw_not_qe _ hq_m (Sym2.mem_mk_left w x₁)
        · simp only [List.mem_singleton, Sym2.eq_iff] at hlast
          rcases hlast with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h₂.ne h1
          · exact hne h2
      · intro e₁ he₁ e₂ he₂ heq
        subst heq
        simp only [List.mem_singleton] at he₂
        subst he₂
        exact hw_not_qe _ he₁ (Sym2.mem_mk_right x₂ w)
    · simp [c]
    · have hsup : c.support.tail = q.support ++ [w] :=
        (congrArg List.tail (SimpleGraph.Walk.support_cons h₁ (q.concat h₂.symm))).trans
          (SimpleGraph.Walk.support_concat q h₂.symm)
      rw [hsup, List.nodup_append]
      refine ⟨hq_path.support_nodup, List.nodup_singleton w, fun v hv _ hmem heq ↦ ?_⟩
      subst heq
      rw [List.mem_singleton] at hmem
      subst hmem
      exact hw_not_q hv
  refine ⟨hc_cyc, ?_, ?_, ?_⟩
  · rw [List.mem_toFinset, hedges]; simp
  · rw [List.mem_toFinset, hedges, Sym2.eq_swap]; simp
  · intro e he
    refine ⟨?_, ?_⟩
    · rw [List.mem_toFinset, hedges]
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      have he_map : q.edges = p.edges.map (Sym2.map Subtype.val) := SimpleGraph.Walk.edges_map _ p
      rw [he_map]
      exact List.mem_map_of_mem he
    · intro hw
      induction e using Sym2.ind with
      | _ a b =>
        change w ∈ s(a.1, b.1) at hw
        rw [Sym2.mem_iff] at hw
        rcases hw with ha | hb
        · exact a.2 ha.symm
        · exact b.2 hb.symm

private def IsLeafBlockOf {V : Type u} (G : SimpleGraph V) (L : Set V) (a : V) : Prop :=
  G.IsBlock L ∧ G.IsCutVertex a ∧ a ∈ L ∧ ∀ x ∈ L, G.IsCutVertex x → x = a

private theorem isLeafBlockOf_not_adj_outside {V : Type u} {G : SimpleGraph V}
    {L : Set V} {a : V} (hL : IsLeafBlockOf G L a)
    {v u : V} (hvL : v ∈ L) (hva : v ≠ a) (hadj : G.Adj v u) : u ∈ L := by
  by_contra huL
  rcases hadj.exists_isBlock_superset_pair with ⟨B', hB', hpair⟩
  have hne : L ≠ B' := fun h ↦ huL (h ▸ hpair (Or.inr rfl))
  have hcut : G.IsCutVertex v := hL.1.isCutVertex_of_ne hB' hne hvL (hpair (Or.inl rfl))
  exact hva (hL.2.2.2 v hvL hcut)

private theorem isLeafBlockOf_two_le_ncard {V : Type u} [Finite V] {G : SimpleGraph V}
    {L : Set V} {a : V} (hL : IsLeafBlockOf G L a) : 2 ≤ L.ncard := by
  rcases hL.2.1.exists_isBlock_ne with ⟨B₁, B₂, hB₁, hB₂, h12, ha₁, ha₂⟩
  have hne : ∃ C, G.IsBlock C ∧ L ≠ C ∧ a ∈ C := by
    by_cases h : L = B₁
    · exact ⟨B₂, hB₂, h ▸ h12, ha₂⟩
    · exact ⟨B₁, hB₁, h, ha₁⟩
  rcases hne with ⟨C, hC, hLC, haC⟩
  rcases hL.1.exists_adj_of_ne hC hLC hL.2.2.1 haC with ⟨u, huL, hadj⟩
  have hsub : ({a, u} : Set V) ⊆ L := by
    rintro z (rfl | rfl)
    · exact hL.2.2.1
    · exact huL
  have h2 : ({a, u} : Set V).ncard = 2 := Set.ncard_pair hadj.ne
  exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite L)

private theorem isLeafBlockOf_mem_eq_of_isPath {V : Type u} {G : SimpleGraph V}
    {L : Set V} {a x : V} (hL : IsLeafBlockOf G L a) (hx : x ∉ L)
    {q : G.Walk a x} (hq : q.IsPath) {v : V} (hv : v ∈ q.support) (hvL : v ∈ L) :
    v = a := by
  classical
  by_contra hva
  let hdrop := q.dropUntil v hv
  have hnot_a : a ∉ hdrop.support := by
    intro ha_mem
    have hspec := SimpleGraph.Walk.take_spec q hv
    have hsup := congrArg SimpleGraph.Walk.support hspec
    rw [SimpleGraph.Walk.support_append] at hsup
    have ha_take : a ∈ (q.takeUntil v hv).support := SimpleGraph.Walk.start_mem_support _
    have ha_tail : a ∈ hdrop.support.tail := by
      have hcons : hdrop.support = v :: hdrop.support.tail := walk_support_eq_cons hdrop
      rw [hcons, List.mem_cons] at ha_mem
      rcases ha_mem with h | h
      · exact absurd h.symm hva
      · exact h
    have hnod := hq.support_nodup
    rw [← hsup, List.nodup_append] at hnod
    exact hnod.2.2 a ha_take a ha_tail rfl
  have hstay : ∀ {y z : V} (p : G.Walk y z), y ∈ L → a ∉ p.support → z ∈ L := by
    intro y z p
    induction p with
    | nil => intro hy _; exact hy
    | @cons y₁ y₂ _ hadj tl ih =>
      intro hy₁ hna
      have hy₁a : y₁ ≠ a := fun h ↦ hna (h ▸ List.mem_cons_self)
      have hy₂L : y₂ ∈ L := isLeafBlockOf_not_adj_outside hL hy₁ hy₁a hadj
      exact ih hy₂L fun h ↦ hna (List.mem_cons_of_mem _ h)
  exact hx (hstay hdrop hvL hnot_a)

private theorem exists_leafBlock_avoiding_block {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hex_cut : ∃ c : V, G.IsCutVertex c) (B₀ : G.BlockVertex) :
    ∃ (L : Set V) (a : V), IsLeafBlockOf G L a ∧ Disjoint (L \ {a}) (B₀ : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let T : SimpleGraph G.BlockCutVertex := G.blockCutGraph
  have hTree : T.IsTree := SimpleGraph.blockCutGraph_isTree_iff.2 hconn
  let pathTo : ∀ w : G.BlockCutVertex, T.Walk (.inl B₀) w := fun w ↦
    (hTree.existsUnique_path (.inl B₀) w).choose
  have hpathTo : ∀ w : G.BlockCutVertex, (pathTo w).IsPath := fun w ↦
    (hTree.existsUnique_path (.inl B₀) w).choose_spec.1
  have hpath_uniq : ∀ {w : G.BlockCutVertex} (q : T.Walk (.inl B₀) w),
      q.IsPath → q = pathTo w := fun q hq ↦
    (hTree.existsUnique_path (.inl B₀) _).choose_spec.2 q hq
  have hne_univ : (Finset.univ : Finset G.BlockCutVertex).Nonempty := ⟨.inl B₀, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun w ↦ (pathTo w).length) hne_univ with
    ⟨w, _, hw_max⟩
  have hlen_B0 : (pathTo (.inl B₀)).length = 0 := by
    have hnil : (SimpleGraph.Walk.nil : T.Walk (.inl B₀) (.inl B₀)) = pathTo (.inl B₀) :=
      hpath_uniq .nil SimpleGraph.Walk.IsPath.nil
    rw [← hnil]; rfl
  have hw_ne_B0 : w ≠ .inl B₀ := by
    rcases hex_cut with ⟨c, hc⟩
    intro heq
    have hle := hw_max (.inr ⟨c, hc⟩) (Finset.mem_univ _)
    rw [heq, hlen_B0] at hle
    have hlen_pos : 0 < (pathTo (.inr ⟨c, hc⟩)).length := by
      by_contra h0
      have hzero : (pathTo (.inr ⟨c, hc⟩)).length = 0 := by omega
      exact Sum.inl_ne_inr (SimpleGraph.Walk.eq_of_length_eq_zero hzero)
    omega
  have hrev_path : (pathTo w).reverse.IsPath := (hpathTo w).reverse
  cases hrev : (pathTo w).reverse with
  | nil => exact absurd rfl hw_ne_B0
  | @cons _ u _ hwu tl =>
    have htl_path : tl.IsPath := by
      have := hrev_path
      rw [hrev] at this
      exact (SimpleGraph.Walk.cons_isPath_iff hwu tl).1 this |>.1
    have hw_not_tl : w ∉ tl.support := by
      have := hrev_path
      rw [hrev] at this
      exact (SimpleGraph.Walk.cons_isPath_iff hwu tl).1 this |>.2
    have huniq_nbr : ∀ z : G.BlockCutVertex, T.Adj w z → z = u := by
      intro z hwz
      by_contra hzu
      have hz_not_sup : z ∉ (pathTo w).support := by
        intro hz_sup
        have hz_rev : z ∈ (pathTo w).reverse.support := by
          simpa [SimpleGraph.Walk.support_reverse] using hz_sup
        rw [hrev, SimpleGraph.Walk.support_cons, List.mem_cons] at hz_rev
        rcases hz_rev with rfl | hz_tl
        · exact T.loopless.irrefl _ hwz
        · let q := tl.takeUntil z hz_tl
          have hq_path : q.IsPath := htl_path.takeUntil hz_tl
          have hw_not_q : w ∉ q.support := fun h ↦
            hw_not_tl (SimpleGraph.Walk.support_takeUntil_subset_support tl hz_tl h)
          have hc_cyc : (SimpleGraph.Walk.cons hwu (q.concat hwz.symm)).IsCycle := by
            rw [SimpleGraph.Walk.isCycle_def]
            refine ⟨?_, by simp, ?_⟩
            · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons,
                SimpleGraph.Walk.edges_concat, List.concat_eq_append,
                List.nodup_cons, List.nodup_append]
              have hw_not_qe : ∀ e ∈ q.edges, w ∉ e := fun e he hw_e ↦ by
                induction e using Sym2.ind with
                | _ a b =>
                  rw [Sym2.mem_iff] at hw_e
                  rcases hw_e with rfl | rfl
                  · exact hw_not_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges q he)
                  · exact hw_not_q (SimpleGraph.Walk.snd_mem_support_of_mem_edges q he)
              refine ⟨?_, hq_path.isTrail.edges_nodup, List.nodup_singleton _, ?_⟩
              · intro hmem
                rcases List.mem_append.1 hmem with hqm | hlast
                · exact hw_not_qe _ hqm (Sym2.mem_mk_left w u)
                · simp only [List.mem_singleton, Sym2.eq_iff] at hlast
                  rcases hlast with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hwz.ne h1
                  · exact hzu h2.symm
              · intro e₁ he₁ e₂ he₂ heq
                subst heq
                simp only [List.mem_singleton] at he₂
                subst he₂
                exact hw_not_qe _ he₁ (Sym2.mem_mk_right z w)
            · rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_concat,
                List.nodup_append]
              refine ⟨hq_path.support_nodup, List.nodup_singleton w, fun v hv _ hmem heq ↦ ?_⟩
              subst heq
              rw [List.mem_singleton] at hmem
              subst hmem
              exact hw_not_q hv
          exact hTree.isAcyclic _ hc_cyc
      have hcat_path : ((pathTo w).concat hwz).IsPath := (hpathTo w).concat hz_not_sup hwz
      have hcat_eq := hpath_uniq ((pathTo w).concat hwz) hcat_path
      have hle := hw_max z (Finset.mem_univ z)
      rw [← hcat_eq, SimpleGraph.Walk.length_concat] at hle
      omega
    cases hw_case : w with
    | inr c =>
      rcases c.2.exists_isBlock_ne with ⟨B₁, B₂, hB₁, hB₂, h12, hc₁, hc₂⟩
      have hadj1 : T.Adj (.inr c) (.inl ⟨B₁, hB₁⟩) :=
        (G.blockCutGraph_adj_cutVertex_block c ⟨B₁, hB₁⟩).2 hc₁
      have hadj2 : T.Adj (.inr c) (.inl ⟨B₂, hB₂⟩) :=
        (G.blockCutGraph_adj_cutVertex_block c ⟨B₂, hB₂⟩).2 hc₂
      have heq1 := huniq_nbr _ (hw_case ▸ hadj1)
      have heq2 := huniq_nbr _ (hw_case ▸ hadj2)
      have hBeq : (⟨B₁, hB₁⟩ : G.BlockVertex) = ⟨B₂, hB₂⟩ := Sum.inl.inj (heq1.trans heq2.symm)
      exact absurd (congrArg Subtype.val hBeq) h12
    | inl L =>
      subst hw_case
      cases hu_case : u with
      | inl B' =>
        subst hu_case
        exact absurd hwu (G.not_blockCutGraph_adj_block_block L B')
      | inr a =>
        subst hu_case
        have haL : (a : V) ∈ (L : Set V) := (G.blockCutGraph_adj_block_cutVertex L a).1 hwu
        have hleaf : IsLeafBlockOf G (L : Set V) a.1 := by
          refine ⟨L.2, a.2, haL, fun x hxL hxcut ↦ ?_⟩
          have hadj_x : T.Adj (.inl L) (.inr ⟨x, hxcut⟩) :=
            (G.blockCutGraph_adj_block_cutVertex L ⟨x, hxcut⟩).2 hxL
          have heq := Sum.inr.inj (huniq_nbr _ hadj_x)
          exact congrArg Subtype.val heq
        refine ⟨(L : Set V), a.1, hleaf, ?_⟩
        rw [Set.disjoint_left]
        intro x ⟨hxL, hxa⟩ hxB0
        have hne_LB0 : (L : Set V) ≠ (B₀ : Set V) := fun h ↦
          hw_ne_B0 (congrArg Sum.inl (Subtype.ext h))
        exact hxa (hleaf.2.2.2 x hxL (L.2.isCutVertex_of_ne B₀.2 hne_LB0 hxL hxB0))

/-- **Lemma B(2)**: in any finite 2-vertex-connected graph `G` with `HasMaxCyclesPerEdge G y`
where every vertex other than at most one exceptional vertex `exc` has degree at least `3`, every
non-exceptional vertex `w` satisfies `2 * (G.degree w - 1) ≤ y`. -/
theorem two_mul_degree_sub_one_le_of_isVertexConnected_two {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {y : ℕ}
    (h2 : G.IsVertexConnected 2) (hy : HasMaxCyclesPerEdge G y)
    (exc : Option V) (hdeg3 : ∀ v : V, some v ≠ exc → 3 ≤ G.degree v)
    {w : V} (hw : some w ≠ exc) :
    2 * (G.degree w - 1) ≤ y := by
  classical
  let V' : Set V := {v : V | v ≠ w}
  let H' : SimpleGraph V' := G.induce V'
  have hH'_conn : H'.Connected := by
    have hpre : (G.induce ({w} : Set V)ᶜ).Preconnected :=
      (SimpleGraph.isVertexConnected_iff.1 h2).2 (by simp)
    have hcard3 : 3 ≤ Nat.card V := h2.add_one_le_natCard
    have hne : Nonempty V' := by
      have : 2 ≤ Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
      rcases Fintype.exists_ne_of_one_lt_card (by omega) w with ⟨v, hv⟩
      exact ⟨⟨v, hv⟩⟩
    exact ⟨fun a b ↦ hpre a b⟩
  have hdw3 : 3 ≤ G.degree w := hdeg3 w hw
  -- Construct `x₁ : V'` adjacent to `w` in `G` such that for every other neighbor `x : V'` of `w`,
  -- there exist two simple paths in `H'` from `x₁` to `x` with distinct edge sets.
  have hmain : ∃ (x₁ : V') (_ : G.Adj w x₁.1),
      ∀ (x : V'), G.Adj w x.1 → x ≠ x₁ →
        ∃ p₀ p₁ : H'.Walk x₁ x, p₀.IsPath ∧ p₁.IsPath ∧
          p₀.edges.toFinset ≠ p₁.edges.toFinset := by
    by_cases hH'2 : H'.IsVertexConnected 2
    · have hne : (G.neighborFinset w).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
      rcases hne with ⟨u₁, hu₁⟩
      have hadj₁ : G.Adj w u₁ := (G.mem_neighborFinset w u₁).1 hu₁
      refine ⟨⟨u₁, hadj₁.ne'⟩, hadj₁, fun x _ hne_x ↦ ?_⟩
      rcases two_edgeDisjoint_paths_of_isVertexConnected_two hH'2 hne_x.symm with
        ⟨p₀, p₁, hp₀, hp₁, hdisj, hne_e⟩
      refine ⟨p₀, p₁, hp₀, hp₁, fun heq ↦ ?_⟩
      rcases List.exists_mem_of_ne_nil p₀.edges hne_e with ⟨e, he⟩
      have he₁ : e ∈ p₁.edges := List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 he)
      exact hdisj e he he₁
    · -- `H'` has a cut vertex (since `|V'| ≥ 3` because `deg w ≥ 3`).
      have hne_w : (G.neighborFinset w).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
      rcases hne_w with ⟨u₀, hu₀⟩
      have hu₀_ne : u₀ ≠ w := ((G.mem_neighborFinset w u₀).1 hu₀).ne'
      have hcardV' : 3 ≤ Fintype.card V' := by
        have hle : (G.neighborFinset w).card ≤ (Finset.univ : Finset V').card := by
          refine Finset.card_le_card_of_injOn
            (fun u ↦ if h : u ≠ w then ⟨u, h⟩ else ⟨u₀, hu₀_ne⟩) ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u₁ hu₁ u₂ hu₂ heq
            have h1 : u₁ ≠ w := ((G.mem_neighborFinset w u₁).1 hu₁).ne'
            have h2 : u₂ ≠ w := ((G.mem_neighborFinset w u₂).1 hu₂).ne'
            simp only [dite_eq_left h1, dite_eq_left h2] at heq
            exact congrArg Subtype.val heq
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ] at hle
        omega
      have hex_cut : ∃ c : V', H'.IsCutVertex c := by
        by_contra hno
        push Not at hno
        have h3 : (3 : ℕ∞) ≤ ENat.card V' := by
          rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcardV'
        exact hH'2 (SimpleGraph.isVertexConnected_two_iff.2 ⟨h3, hH'_conn, hno⟩)
      -- Choose a block `B₀` of `H'` containing `exc` (if `exc = some c₀` with `c₀ ≠ w`), else any.
      have hex_B0 : ∃ B₀ : H'.BlockVertex, ∀ c₀ : V', some c₀.1 = exc → c₀ ∈ (B₀ : Set V') := by
        cases hexc : exc with
        | none =>
          rcases hex_cut with ⟨c, _⟩
          rcases H'.exists_isBlock_mem c with ⟨B, hB, _⟩
          exact ⟨⟨B, hB⟩, fun _ h ↦ by simp at h⟩
        | some c₀ =>
          have hc₀w : c₀ ≠ w := fun h ↦ hw (by simp [h, hexc])
          rcases H'.exists_isBlock_mem ⟨c₀, hc₀w⟩ with ⟨B, hB, hcB⟩
          refine ⟨⟨B, hB⟩, fun c' hc' ↦ ?_⟩
          have : c' = ⟨c₀, hc₀w⟩ := Subtype.ext (Option.some.inj hc')
          exact this ▸ hcB
      rcases hex_B0 with ⟨B₀, hB₀_exc⟩
      rcases exists_leafBlock_avoiding_block hH'_conn hex_cut B₀ with
        ⟨L, a, hL, hdisj_B0⟩
      have haL : a ∈ L := hL.2.2.1
      -- Every `v ∈ L \ {a}` is non-exceptional, has `deg_L(v) ≥ 2`, so `|L| ≥ 3` and `L` is 2-conn.
      have hdegL : ∀ v : V', ∀ hvL : v ∈ L, v ≠ a → 2 ≤ (H'.induce L).degree ⟨v, hvL⟩ := by
        intro v hvL hva
        have hv_exc : some v.1 ≠ exc := fun h ↦
          Set.disjoint_left.1 hdisj_B0 ⟨hvL, hva⟩ (hB₀_exc v h)
        have hdv3 : 3 ≤ G.degree v.1 := hdeg3 v.1 hv_exc
        have hsub : (G.neighborFinset v.1).erase w ⊆
            ((H'.induce L).neighborFinset ⟨v, hvL⟩).image (fun u : L ↦ u.1.1) := by
          intro u hu
          rcases Finset.mem_erase.1 hu with ⟨huw, huN⟩
          have hadj_vu : G.Adj v.1 u := (G.mem_neighborFinset v.1 u).1 huN
          have hadj_H' : H'.Adj v ⟨u, huw⟩ := hadj_vu
          have huL : (⟨u, huw⟩ : V') ∈ L := isLeafBlockOf_not_adj_outside hL hvL hva hadj_H'
          refine Finset.mem_image.2 ⟨⟨⟨u, huw⟩, huL⟩, ?_, rfl⟩
          exact ((H'.induce L).mem_neighborFinset _ _).2 hadj_H'
        have hcard1 := Finset.card_le_card hsub
        have hcard2 := Finset.card_image_le (s := (H'.induce L).neighborFinset ⟨v, hvL⟩)
          (f := fun u : L ↦ u.1.1)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard2
        have herase : G.degree v.1 - 1 ≤ ((G.neighborFinset v.1).erase w).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.pred_card_le_card_erase
        omega
      have hL_two : 2 ≤ L.ncard := isLeafBlockOf_two_le_ncard hL
      have hex_int : ∃ v₀ : V', v₀ ∈ L ∧ v₀ ≠ a := by
        rcases (Set.one_lt_ncard (Set.toFinite L)).1 (by omega : 1 < L.ncard) with
          ⟨x, hx, y, hy, hxy⟩
        by_cases hxa : x = a
        · exact ⟨y, hy, hxa ▸ hxy.symm⟩
        · exact ⟨x, hx, hxa⟩
      rcases hex_int with ⟨v₀, hv₀L, hv₀a⟩
      have hL_three : 3 ≤ L.encard := by
        have hdv₀ := hdegL v₀ hv₀L hv₀a
        have hcardL : 3 ≤ Fintype.card L := by
          have h1 : ((H'.induce L).neighborFinset ⟨v₀, hv₀L⟩).card + 1 ≤ Fintype.card L := by
            have hnot : (⟨v₀, hv₀L⟩ : L) ∉ (H'.induce L).neighborFinset ⟨v₀, hv₀L⟩ := by simp
            have hle := Finset.card_le_univ
              (insert (⟨v₀, hv₀L⟩ : L) ((H'.induce L).neighborFinset ⟨v₀, hv₀L⟩))
            rw [Finset.card_insert_of_notMem hnot] at hle
            exact hle
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
          omega
        calc
          (3 : ℕ∞) ≤ (Fintype.card L : ℕ∞) := by exact_mod_cast hcardL
          _ = ENat.card L := (ENat.card_eq_coe_fintype_card).symm
          _ = L.encard := ENat.card_coe_set_eq L
      have hL2 : (H'.induce L).IsVertexConnected 2 := hL.1.isVertexConnected_two hL_three
      -- Since `G` is 2-vertex-connected, `G - a.1` is connected, so `w` has a neighbor in `L`.
      have hex_x1 : ∃ x₁ : V', x₁ ∈ L ∧ x₁ ≠ a ∧ G.Adj w x₁.1 := by
        have hpre_a : (G.induce ({a.1} : Set V)ᶜ).Preconnected :=
          (SimpleGraph.isVertexConnected_iff.1 h2).2 (by simp)
        have hwa : w ≠ a.1 := a.2.symm
        have hv₀a' : v₀.1 ≠ a.1 := fun h ↦ hv₀a (Subtype.ext h)
        rcases (hpre_a ⟨w, hwa⟩ ⟨v₀.1, hv₀a'⟩).exists_isPath with ⟨p, _⟩
        -- Find the first vertex of `p` inside `L`: its predecessor in `p` must be `w`!
        have hstep : ∀ {u z : ↑(({a.1} : Set V)ᶜ)}
            (q : (G.induce ({a.1} : Set V)ᶜ).Walk u z),
            z = ⟨v₀.1, hv₀a'⟩ →
            (u.1 = w ∨ ∀ huw : u.1 ≠ w, (⟨u.1, huw⟩ : V') ∉ L) →
            ∃ x₁ : V', x₁ ∈ L ∧ x₁ ≠ a ∧ G.Adj w x₁.1 := by
          intro u z q
          induction q with
          | @nil u' =>
            intro hz hu
            have huv : u'.1 = v₀.1 := congrArg Subtype.val hz
            rcases hu with hvw | hnot
            · exact absurd (huv.symm.trans hvw) v₀.2
            · have hu'w : u'.1 ≠ w := huv ▸ v₀.2
              have hv₀_eq : (⟨u'.1, hu'w⟩ : V') = v₀ := Subtype.ext huv
              exact absurd (hv₀_eq ▸ hv₀L) (hnot hu'w)
          | @cons u₁ u₂ _ hadj tl ih =>
            intro hz hu₁
            by_cases hu₂w : u₂.1 = w
            · exact ih hz (Or.inl hu₂w)
            · by_cases hu₂L : (⟨u₂.1, hu₂w⟩ : V') ∈ L
              · rcases hu₁ with hu₁w | hu₁_notL
                · exact ⟨⟨u₂.1, hu₂w⟩, hu₂L, fun h ↦ u₂.2 (congrArg Subtype.val h), hu₁w ▸ hadj⟩
                · by_cases hu₁w : u₁.1 = w
                  · exact ⟨⟨u₂.1, hu₂w⟩, hu₂L, fun h ↦ u₂.2 (congrArg Subtype.val h), hu₁w ▸ hadj⟩
                  · have hu₂a : (⟨u₂.1, hu₂w⟩ : V') ≠ a := fun h ↦ u₂.2 (congrArg Subtype.val h)
                    have hu₁L : (⟨u₁.1, hu₁w⟩ : V') ∈ L :=
                      isLeafBlockOf_not_adj_outside hL hu₂L hu₂a hadj.symm
                    exact absurd hu₁L (hu₁_notL hu₁w)
              · exact ih hz (Or.inr fun _ ↦ hu₂L)
        exact hstep p rfl (Or.inl rfl)
      rcases hex_x1 with ⟨x₁, hx₁L, hx₁a, hadj₁⟩
      refine ⟨x₁, hadj₁, fun x _ hne_x ↦ ?_⟩
      by_cases hxL : x ∈ L
      · rcases two_edgeDisjoint_paths_of_isVertexConnected_two hL2
            (show (⟨x₁, hx₁L⟩ : L) ≠ ⟨x, hxL⟩ from fun h ↦ hne_x (congrArg Subtype.val h).symm) with
          ⟨p₀, p₁, hp₀, hp₁, hdisj, hne_e⟩
        refine ⟨p₀.map (SimpleGraph.Embedding.induce L).toHom,
          p₁.map (SimpleGraph.Embedding.induce L).toHom,
          hp₀.map Subtype.val_injective, hp₁.map Subtype.val_injective, fun heq ↦ ?_⟩
        rcases List.exists_mem_of_ne_nil p₀.edges hne_e with ⟨e, he⟩
        have he_in0 : Sym2.map Subtype.val e ∈
            (p₀.map (SimpleGraph.Embedding.induce L).toHom).edges.toFinset := by
          rw [List.mem_toFinset, SimpleGraph.Walk.edges_map]
          exact List.mem_map_of_mem he
        have he_img : Sym2.map Subtype.val e ∈
            (p₁.map (SimpleGraph.Embedding.induce L).toHom).edges := by
          rw [← List.mem_toFinset]
          exact heq ▸ he_in0
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at he_img
        rcases he_img with ⟨e', he', heq_e⟩
        have : e' = e := Sym2.map.injective Subtype.val_injective heq_e
        exact hdisj e he (this ▸ he')
      · -- `x ∉ L`: combine 2 edge-disjoint paths in `L` from `x₁` to `a` with a path `q : a → x`
        -- staying inside `Set.univ \ (L \ {a})`.
        rcases two_edgeDisjoint_paths_of_isVertexConnected_two hL2
            (show (⟨x₁, hx₁L⟩ : L) ≠ ⟨a, haL⟩ from fun h ↦ hx₁a (congrArg Subtype.val h)) with
          ⟨r₀, r₁, hr₀, hr₁, hdisj_r, hne_r⟩
        rcases (hH'_conn a x).exists_isPath with ⟨q, hq⟩
        have hq_out : ∀ v ∈ q.support, v ∈ L → v = a := fun v hv hvL ↦
          isLeafBlockOf_mem_eq_of_isPath hL hxL hq hv hvL
        have mkPath : ∀ (r : (H'.induce L).Walk ⟨x₁, hx₁L⟩ ⟨a, haL⟩), r.IsPath →
            ((r.map (SimpleGraph.Embedding.induce L).toHom).append q).IsPath := fun r hr ↦ by
          have hrm : (r.map (SimpleGraph.Embedding.induce L).toHom).IsPath :=
            hr.map Subtype.val_injective
          rw [SimpleGraph.Walk.isPath_def]
          have hsup_app : ((r.map (SimpleGraph.Embedding.induce L).toHom).append q).support =
              (r.map (SimpleGraph.Embedding.induce L).toHom).support ++ q.support.tail :=
            SimpleGraph.Walk.support_append (r.map (SimpleGraph.Embedding.induce L).toHom) q
          rw [hsup_app, List.nodup_append]
          refine ⟨hrm.support_nodup, hq.support_nodup.tail, ?_⟩
          intro v hv₁ _ hv₂ heq
          subst heq
          have hv_q : v ∈ q.support := List.mem_of_mem_tail hv₂
          have hv_L : v ∈ L := by
            have hmap := SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce L).toHom r
            rw [hmap, List.mem_map] at hv₁
            rcases hv₁ with ⟨⟨v', hv'L⟩, _, hvv⟩
            exact hvv ▸ hv'L
          have hva : v = a := hq_out v hv_q hv_L
          subst hva
          have hcons : q.support = v :: q.support.tail := walk_support_eq_cons q
          have hnod := hq.support_nodup
          rw [hcons, List.nodup_cons] at hnod
          exact hnod.1 hv₂
        refine ⟨(r₀.map (SimpleGraph.Embedding.induce L).toHom).append q,
          (r₁.map (SimpleGraph.Embedding.induce L).toHom).append q,
          mkPath r₀ hr₀, mkPath r₁ hr₁, fun heq ↦ ?_⟩
        rcases List.exists_mem_of_ne_nil r₀.edges hne_r with ⟨e, he⟩
        have he_in0 : Sym2.map Subtype.val e ∈
            ((r₀.map (SimpleGraph.Embedding.induce L).toHom).append q).edges.toFinset := by
          have happ₀ := SimpleGraph.Walk.edges_append
            (r₀.map (SimpleGraph.Embedding.induce L).toHom) q
          rw [List.mem_toFinset, happ₀]
          apply List.mem_append_left
          rw [SimpleGraph.Walk.edges_map]
          exact List.mem_map_of_mem he
        have he_in1 : Sym2.map Subtype.val e ∈
            ((r₁.map (SimpleGraph.Embedding.induce L).toHom).append q).edges := by
          rw [← List.mem_toFinset]
          exact heq ▸ he_in0
        have happ₁ := SimpleGraph.Walk.edges_append
          (r₁.map (SimpleGraph.Embedding.induce L).toHom) q
        rw [happ₁, List.mem_append] at he_in1
        rcases he_in1 with he_r1 | he_q
        · rw [SimpleGraph.Walk.edges_map, List.mem_map] at he_r1
          rcases he_r1 with ⟨e', he', heq_e⟩
          exact hdisj_r e he (Sym2.map.injective Subtype.val_injective heq_e ▸ he')
        · induction e using Sym2.ind with
          | _ u₁ u₂ =>
            have hu₁_q : u₁.1 ∈ q.support :=
              SimpleGraph.Walk.fst_mem_support_of_mem_edges q he_q
            have hu₂_q : u₂.1 ∈ q.support :=
              SimpleGraph.Walk.snd_mem_support_of_mem_edges q he_q
            have h1 : u₁.1 = a := hq_out u₁.1 hu₁_q u₁.2
            have h2 : u₂.1 = a := hq_out u₂.1 hu₂_q u₂.2
            have hne_u : u₁ ≠ u₂ := by
              have hadj_e := r₀.edges_subset_edgeSet he
              exact (H'.induce L).ne_of_adj hadj_e
            exact hne_u (Subtype.ext (h1.trans h2.symm))
  -- Map `(x, b) ∈ ((G.neighborFinset w).erase x₁.1) × Bool` injectively into
  -- `cyclesContaining G s(w, x₁.1)`.
  rcases hmain with ⟨x₁, hadj₁, hpaths⟩
  let S : Finset V := (G.neighborFinset w).erase x₁.1
  have hchoice : ∀ x, ∀ hx : x ∈ S, ∃ p₀ p₁ : H'.Walk x₁ ⟨x, ((G.mem_neighborFinset w x).1
      (Finset.mem_erase.1 hx).2).ne'⟩,
      p₀.IsPath ∧ p₁.IsPath ∧ p₀.edges.toFinset ≠ p₁.edges.toFinset := fun x hx ↦ by
    have hadj_x : G.Adj w x := (G.mem_neighborFinset w x).1 (Finset.mem_erase.1 hx).2
    have hne : (⟨x, hadj_x.ne'⟩ : V') ≠ x₁ := fun h ↦
      (Finset.mem_erase.1 hx).1 (congrArg Subtype.val h)
    exact hpaths ⟨x, hadj_x.ne'⟩ hadj_x hne
  let mkCyc : V × Bool → Finset (Sym2 V) := fun xb ↦
    if h : xb.1 ∈ S then
      let hadj_x : G.Adj w xb.1 := (G.mem_neighborFinset w xb.1).1 (Finset.mem_erase.1 h).2
      let p : H'.Walk x₁ ⟨xb.1, hadj_x.ne'⟩ :=
        if xb.2 then (hchoice xb.1 h).choose else (hchoice xb.1 h).choose_spec.choose
      (SimpleGraph.Walk.cons hadj₁
        ((p.map (SimpleGraph.Embedding.induce V').toHom).concat hadj_x.symm)).edges.toFinset
    else ∅
  have hmk_mem : ∀ xb ∈ S ×ˢ (Finset.univ : Finset Bool),
      mkCyc xb ∈ cyclesContaining G s(w, x₁.1) := by
    intro xb hxb
    have hx : xb.1 ∈ S := (Finset.mem_product.1 hxb).1
    have hadj_x : G.Adj w xb.1 := (G.mem_neighborFinset w xb.1).1 (Finset.mem_erase.1 hx).2
    have hne_x : x₁.1 ≠ xb.1 := (Finset.mem_erase.1 hx).1.symm
    rcases (hchoice xb.1 hx).choose_spec.choose_spec with ⟨hp₀, hp₁, _⟩
    simp only [mkCyc, dite_eq_left hx]
    cases hb : xb.2 with
    | true =>
      simp only [↓reduceIte]
      rcases cycle_from_vertex_path hadj₁ hadj_x hne_x hp₀ with ⟨hcyc, h1, _, _⟩
      exact mem_cyclesContaining_iff.2 ⟨mem_simpleCycleEdgeSets_iff.2 ⟨w, _, hcyc, rfl⟩, h1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases cycle_from_vertex_path hadj₁ hadj_x hne_x hp₁ with ⟨hcyc, h1, _, _⟩
      exact mem_cyclesContaining_iff.2 ⟨mem_simpleCycleEdgeSets_iff.2 ⟨w, _, hcyc, rfl⟩, h1⟩
  have hmk_inj : Set.InjOn mkCyc
      ((S ×ˢ (Finset.univ : Finset Bool) : Finset (V × Bool)) : Set (V × Bool)) := by
    intro xb₁ hxb₁ xb₂ hxb₂ heq
    have hx₁ : xb₁.1 ∈ S := (Finset.mem_product.1 hxb₁).1
    have hx₂ : xb₂.1 ∈ S := (Finset.mem_product.1 hxb₂).1
    have hadj_x₁ : G.Adj w xb₁.1 := (G.mem_neighborFinset w xb₁.1).1 (Finset.mem_erase.1 hx₁).2
    have hadj_x₂ : G.Adj w xb₂.1 := (G.mem_neighborFinset w xb₂.1).1 (Finset.mem_erase.1 hx₂).2
    have hne₁ : x₁.1 ≠ xb₁.1 := (Finset.mem_erase.1 hx₁).1.symm
    have hne₂ : x₁.1 ≠ xb₂.1 := (Finset.mem_erase.1 hx₂).1.symm
    have hx_eq : xb₁.1 = xb₂.1 := by
      by_contra hne_12
      simp only [mkCyc, dite_eq_left hx₁, dite_eq_left hx₂] at heq
      rcases (hchoice xb₁.1 hx₁).choose_spec.choose_spec with ⟨hp₀₁, hp₁₁, _⟩
      rcases (hchoice xb₂.1 hx₂).choose_spec.choose_spec with ⟨hp₀₂, hp₁₂, _⟩
      have hspec₁ : ∀ b : Bool,
          let p := if b then (hchoice xb₁.1 hx₁).choose else (hchoice xb₁.1 hx₁).choose_spec.choose
          let c := SimpleGraph.Walk.cons hadj₁
            ((p.map (SimpleGraph.Embedding.induce V').toHom).concat hadj_x₁.symm)
          c.IsCycle ∧ s(w, x₁.1) ∈ c.edges.toFinset ∧ s(w, xb₁.1) ∈ c.edges.toFinset := fun b ↦ by
        cases b
        · rcases cycle_from_vertex_path hadj₁ hadj_x₁ hne₁ hp₁₁ with ⟨hc, h1, h2, _⟩
          exact ⟨hc, h1, h2⟩
        · rcases cycle_from_vertex_path hadj₁ hadj_x₁ hne₁ hp₀₁ with ⟨hc, h1, h2, _⟩
          exact ⟨hc, h1, h2⟩
      have hspec₂ : ∀ b : Bool,
          let p := if b then (hchoice xb₂.1 hx₂).choose else (hchoice xb₂.1 hx₂).choose_spec.choose
          let c := SimpleGraph.Walk.cons hadj₁
            ((p.map (SimpleGraph.Embedding.induce V').toHom).concat hadj_x₂.symm)
          s(w, xb₂.1) ∈ c.edges.toFinset := fun b ↦ by
        cases b
        · exact (cycle_from_vertex_path hadj₁ hadj_x₂ hne₂ hp₁₂).2.2.1
        · exact (cycle_from_vertex_path hadj₁ hadj_x₂ hne₂ hp₀₂).2.2.1
      rcases hspec₁ xb₁.2 with ⟨hc₁, hm0, hm1⟩
      have hm2 := hspec₂ xb₂.2
      dsimp only at hm2
      rw [← heq] at hm2
      exact cycle_not_three_incident hc₁ hne₁ hne₂ hne_12 hm0 hm1 hm2
    rcases xb₁ with ⟨x, b₁⟩
    rcases xb₂ with ⟨x', b₂⟩
    dsimp only at hx_eq
    subst hx_eq
    by_cases hb : b₁ = b₂
    · rw [hb]
    · exfalso
      simp only [mkCyc, dite_eq_left hx₁] at heq
      rcases (hchoice x hx₁).choose_spec.choose_spec with ⟨hp₀, hp₁, hne_sets⟩
      have hiff : ∀ e : Sym2 V',
          e ∈ (hchoice x hx₁).choose.edges.toFinset ↔
          e ∈ (hchoice x hx₁).choose_spec.choose.edges.toFinset := fun e ↦ by
        have hmem_iff : ∀ (p : H'.Walk x₁ ⟨x, hadj_x₁.ne'⟩),
            Sym2.map Subtype.val e ∈
              (SimpleGraph.Walk.cons hadj₁
                ((p.map (SimpleGraph.Embedding.induce V').toHom).concat
                  hadj_x₁.symm)).edges.toFinset ↔
            e ∈ p.edges.toFinset := fun p ↦ by
          have hedges :
              (SimpleGraph.Walk.cons hadj₁
                ((p.map (SimpleGraph.Embedding.induce V').toHom).concat hadj_x₁.symm)).edges =
              s(w, x₁.1) :: ((p.map (SimpleGraph.Embedding.induce V').toHom).edges ++
                [s(x, w)]) := by
            have hcat :
                ((p.map (SimpleGraph.Embedding.induce V').toHom).concat hadj_x₁.symm).edges =
                (p.map (SimpleGraph.Embedding.induce V').toHom).edges ++ [s(x, w)] := by
              simpa [List.concat_eq_append] using SimpleGraph.Walk.edges_concat
                (p.map (SimpleGraph.Embedding.induce V').toHom) hadj_x₁.symm
            exact (SimpleGraph.Walk.edges_cons hadj₁ _).trans (congrArg (s(w, x₁.1) :: ·) hcat)
          have hw_not_e : w ∉ Sym2.map Subtype.val e := by
            induction e using Sym2.ind with
            | _ u₁ u₂ =>
              change w ∉ s(u₁.1, u₂.1)
              rw [Sym2.mem_iff]
              rintro (h | h)
              · exact u₁.2 h.symm
              · exact u₂.2 h.symm
          rw [List.mem_toFinset, List.mem_toFinset, hedges, List.mem_cons, List.mem_append,
            List.mem_singleton, SimpleGraph.Walk.edges_map, List.mem_map]
          constructor
          · rintro (h | ⟨e', he', heq'⟩ | h)
            · exact absurd (h ▸ Sym2.mem_mk_left w x₁.1) hw_not_e
            · exact Sym2.map.injective Subtype.val_injective heq' ▸ he'
            · exact absurd (h ▸ Sym2.mem_mk_right x w) hw_not_e
          · intro he
            exact Or.inr (Or.inl ⟨e, he, rfl⟩)
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          rw [← hmem_iff _, ← heq, hmem_iff _]
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          rw [← hmem_iff _, heq, hmem_iff _]
        · exact absurd rfl hb
      exact hne_sets (Finset.ext hiff)
  have hcard_le : 2 * S.card ≤ (cyclesContaining G s(w, x₁.1)).ncard := by
    have hprod_card : (S ×ˢ (Finset.univ : Finset Bool)).card = 2 * S.card := by
      simp [Finset.card_product, mul_comm]
    have hsub : (((S ×ˢ (Finset.univ : Finset Bool)).image mkCyc : Finset (Finset (Sym2 V))) :
          Set (Finset (Sym2 V))) ⊆ cyclesContaining G s(w, x₁.1) := by
      intro s hs
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hs) with ⟨xb, hxb, rfl⟩
      exact hmk_mem xb hxb
    rw [← hprod_card, ← Finset.card_image_of_injOn hmk_inj, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hScard : S.card = G.degree w - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w x₁.1).2 hadj₁),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hy_bound := hy.le_of_mem (G.mem_edgeSet.2 hadj₁)
  omega

/-! ### Lemma C: Peeling order and root-preserving block extension coloring -/

/-- The spanning subgraph of `G` retaining only edges belonging to `E`. -/
def restrictEdgeFinset {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private theorem restrictEdgeFinset_le {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    restrictEdgeFinset G E ≤ G := fun _ _ h ↦ h.1

/-- **Lemma C(1)**: in a finite 2-vertex-connected graph `B` with `HasMaxCyclesPerEdge B y`, root
`r`, and nonempty set `F` of edges of `B` not incident to `r`, the subgraph `H*` with edges
`F ∪ {edges at r}` contains an edge `s(a, b) ∈ F` with `H*.degree a + H*.degree b ≤ y + 3`. -/
theorem exists_edge_degree_sum_le {V : Type u} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {y : ℕ}
    (h2 : B.IsVertexConnected 2) (hy : HasMaxCyclesPerEdge B y) (r : V)
    {F : Finset (Sym2 V)} (hF_ne : F.Nonempty)
    (hF_sub : ∀ e ∈ F, e ∈ B.edgeSet ∧ r ∉ e) :
    let Hstar := restrictEdgeFinset B (F ∪ B.incidenceFinset r)
    ∃ a b : V, s(a, b) ∈ F ∧
      (by classical exact Hstar.degree a + Hstar.degree b ≤ y + 3) := by
  classical
  set E_star : Finset (Sym2 V) := F ∪ B.incidenceFinset r
  set Hstar : SimpleGraph V := restrictEdgeFinset B E_star
  have hdegB : ∀ v : V, B.degree v ≤ y + 1 :=
    degree_le_add_one_of_isVertexConnected_two h2 hy
  have hdeg_le : ∀ v : V, Hstar.degree v ≤ y + 1 := fun v ↦
    (SimpleGraph.degree_le_of_le (restrictEdgeFinset_le B E_star)).trans (hdegB v)
  by_cases hlow : ∃ a b : V, s(a, b) ∈ F ∧ (Hstar.degree a ≤ 2 ∨ Hstar.degree b ≤ 2)
  · rcases hlow with ⟨a, b, hab, h2ab⟩
    refine ⟨a, b, hab, ?_⟩
    have ha := hdeg_le a
    have hb := hdeg_le b
    rcases h2ab with h | h <;> omega
  · -- Every endpoint of every edge in `F` has `Hstar.degree ≥ 3`.
    push Not at hlow
    have hdeg3_F : ∀ v : V, (∃ u : V, s(v, u) ∈ F) → 3 ≤ Hstar.degree v := by
      rintro v ⟨u, hvu⟩
      have := (hlow v u hvu).1
      omega
    -- Restrict `Hstar` to the connected component `M` of an edge `s(a₀, b₀) ∈ F` inside the graph
    -- `H₁` whose edges are `F` plus edges of `B` between `r` and `V(F)`.
    let VF : Set V := {v : V | ∃ u : V, s(v, u) ∈ F}
    let H1 : SimpleGraph V :=
      { Adj := fun u v ↦ Hstar.Adj u v ∧ (u ∈ VF ∨ v ∈ VF)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ Hstar.loopless.irrefl _ h.1⟩ }
    have hH1_le : H1 ≤ Hstar := fun _ _ h ↦ h.1
    have hH1_deg_VF : ∀ v : V, v ∈ VF → H1.degree v = Hstar.degree v := fun v hv ↦ by
      simp only [SimpleGraph.degree]
      congr 1
      ext u
      simp [H1, hv]
    rcases hF_ne with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ a₀ b₀ =>
      have ha₀_VF : a₀ ∈ VF := ⟨b₀, he₀⟩
      have hb₀_VF : b₀ ∈ VF := ⟨a₀, by rw [Sym2.eq_swap]; exact he₀⟩
      have hab₀_H1 : H1.Adj a₀ b₀ :=
        ⟨⟨(hF_sub _ he₀).1, Finset.mem_union_left _ he₀⟩, Or.inl ha₀_VF⟩
      let C : Set V := {v : V | H1.Reachable a₀ v}
      let M : SimpleGraph C := H1.induce C
      have : Nonempty C := ⟨⟨a₀, SimpleGraph.Reachable.refl a₀⟩⟩
      have hM_conn : M.Connected := by
        refine ⟨fun u v ↦ ?_⟩
        have h1 : H1.Reachable u.1 v.1 := u.2.symm.trans v.2
        rcases h1 with ⟨p⟩
        have hp_C : ∀ x ∈ p.support, x ∈ C := fun x hx ↦
          u.2.trans ⟨p.takeUntil x hx⟩
        exact ⟨p.induce C hp_C⟩
      have hM_le_B : HasMaxCyclesPerEdge M y :=
        (hy.mono_le (hH1_le.trans (restrictEdgeFinset_le B E_star))).induce C
      have hC_sub_VF : ∀ v : C, v.1 ≠ r → v.1 ∈ VF := by
        rintro ⟨v, hv⟩ hvr
        rcases hv with ⟨p⟩
        cases p with
        | nil => exact ha₀_VF
        | cons hadj tl =>
          have hlast_adj : ∃ w, H1.Adj w v := by
            cases hrev : (SimpleGraph.Walk.cons hadj tl).reverse with
            | nil =>
              have hlen := congrArg SimpleGraph.Walk.length hrev
              simp at hlen
            | cons h' _ => exact ⟨_, h'.symm⟩
          rcases hlast_adj with ⟨w, hwv⟩
          rcases Finset.mem_union.1 hwv.1.2 with hF_m | hr_m
          · exact ⟨w, by rw [Sym2.eq_swap]; exact hF_m⟩
          · have hr_in : r ∈ s(w, v) := (B.mem_incidenceFinset.1 hr_m).2
            rw [Sym2.mem_iff] at hr_in
            rcases hr_in with rfl | rfl
            · rcases hwv.2 with hrVF | hvVF
              · rcases hrVF with ⟨z, hz⟩
                exact absurd (Sym2.mem_mk_left r z) (hF_sub _ hz).2
              · exact hvVF
            · exact absurd rfl hvr
      have hM_deg : ∀ v : C, v.1 ≠ r → M.degree v = Hstar.degree v.1 := fun v hvr ↦ by
        rw [← hH1_deg_VF v.1 (hC_sub_VF v hvr)]
        simp only [SimpleGraph.degree]
        have hbij : (M.neighborFinset v).image Subtype.val = H1.neighborFinset v.1 := by
          ext u
          simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨⟨u', _⟩, hadj, rfl⟩; exact hadj
          · intro hadj
            exact ⟨⟨u, v.2.trans hadj.reachable⟩, hadj, rfl⟩
        rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
      have hM_deg3 : ∀ v : C, v.1 ≠ r → 3 ≤ M.degree v := fun v hvr ↦
        (hM_deg v hvr).symm ▸ hdeg3_F v.1 (hC_sub_VF v hvr)
      -- Now find a 2-connected block `K` of `M` (either `M` itself or a leaf block avoiding `r`)
      -- containing an edge `s(u₁, u₂) ∈ F` with both `u₁, u₂` non-exceptional in `K`.
      have hstep_block : ∀ (K : Set C) (excK : Option K),
          (M.induce K).IsVertexConnected 2 →
          (∀ v : K, some v ≠ excK → v.1.1 ≠ r ∧ (M.induce K).degree v = Hstar.degree v.1.1) →
          (∃ u₁ u₂ : K, some u₁ ≠ excK ∧ some u₂ ≠ excK ∧ (M.induce K).Adj u₁ u₂) →
          ∃ a b : V, s(a, b) ∈ F ∧ Hstar.degree a + Hstar.degree b ≤ y + 3 := by
        intro K excK hK2 hK_spec ⟨u₁, u₂, hu₁, hu₂, hadjK⟩
        have hK_hy : HasMaxCyclesPerEdge (M.induce K) y := hM_le_B.induce K
        have hK_deg3 : ∀ v : K, some v ≠ excK → 3 ≤ (M.induce K).degree v := fun v hv ↦ by
          rcases hK_spec v hv with ⟨hvr, hdeq⟩
          rw [hdeq]
          exact hdeg3_F v.1.1 (hC_sub_VF v.1 hvr)
        have h1 := two_mul_degree_sub_one_le_of_isVertexConnected_two hK2 hK_hy excK hK_deg3 hu₁
        have h2 := two_mul_degree_sub_one_le_of_isVertexConnected_two hK2 hK_hy excK hK_deg3 hu₂
        rcases hK_spec u₁ hu₁ with ⟨hu₁r, hd₁⟩
        rcases hK_spec u₂ hu₂ with ⟨hu₂r, hd₂⟩
        have hF_edge : s(u₁.1.1, u₂.1.1) ∈ F := by
          rcases Finset.mem_union.1 hadjK.1.2 with hF_m | hr_m
          · exact hF_m
          · have hr_in : r ∈ s(u₁.1.1, u₂.1.1) := (B.mem_incidenceFinset.1 hr_m).2
            rw [Sym2.mem_iff] at hr_in
            rcases hr_in with h | h
            · exact absurd h.symm hu₁r
            · exact absurd h.symm hu₂r
        exact ⟨u₁.1.1, u₂.1.1, hF_edge, by omega⟩
      by_cases hM2 : M.IsVertexConnected 2
      · let excM : Option C := if h : r ∈ C then some ⟨r, h⟩ else none
        have hM_deg3_exc : ∀ v : C, some v ≠ excM → 3 ≤ M.degree v := fun v hv ↦ by
          have hvr : v.1 ≠ r := by
            intro heq
            simp only [excM] at hv
            have hrC : r ∈ C := heq ▸ v.2
            rw [dite_eq_left hrC] at hv
            exact hv (congrArg some (Subtype.ext heq))
          exact hM_deg3 v hvr
        have ha₀_C : a₀ ∈ C := SimpleGraph.Reachable.refl a₀
        have hb₀_C : b₀ ∈ C := hab₀_H1.reachable
        have ha₀_ne : a₀ ≠ r := fun h ↦ (hF_sub _ he₀).2 (h ▸ Sym2.mem_mk_left a₀ b₀)
        have hb₀_ne : b₀ ≠ r := fun h ↦ (hF_sub _ he₀).2 (h ▸ Sym2.mem_mk_right a₀ b₀)
        have ha₀_exc : some (⟨a₀, ha₀_C⟩ : C) ≠ excM := by
          simp only [excM]; split_ifs with h
          · intro heq; exact ha₀_ne (congrArg Subtype.val (Option.some.inj heq))
          · simp
        have hb₀_exc : some (⟨b₀, hb₀_C⟩ : C) ≠ excM := by
          simp only [excM]; split_ifs with h
          · intro heq; exact hb₀_ne (congrArg Subtype.val (Option.some.inj heq))
          · simp
        have h1 : 2 * (M.degree ⟨a₀, ha₀_C⟩ - 1) ≤ y := by
          convert two_mul_degree_sub_one_le_of_isVertexConnected_two hM2 hM_le_B excM
            (fun v hv ↦ by convert hM_deg3_exc v hv) ha₀_exc
        have h2 : 2 * (M.degree ⟨b₀, hb₀_C⟩ - 1) ≤ y := by
          convert two_mul_degree_sub_one_le_of_isVertexConnected_two hM2 hM_le_B excM
            (fun v hv ↦ by convert hM_deg3_exc v hv) hb₀_exc
        rw [hM_deg ⟨a₀, ha₀_C⟩ ha₀_ne] at h1
        rw [hM_deg ⟨b₀, hb₀_C⟩ hb₀_ne] at h2
        dsimp only at h1 h2
        exact ⟨a₀, b₀, he₀, by omega⟩
      · -- `M` has a cut vertex (since `deg_M a₀ ≥ 3` implies `|C| ≥ 4 ≥ 3`).
        have ha₀_C : a₀ ∈ C := SimpleGraph.Reachable.refl a₀
        have ha₀_ne : a₀ ≠ r := fun h ↦ (hF_sub _ he₀).2 (h ▸ Sym2.mem_mk_left a₀ b₀)
        have hcardC : 3 ≤ Fintype.card C := by
          have hd3 := hM_deg3 ⟨a₀, ha₀_C⟩ ha₀_ne
          have hle : M.degree ⟨a₀, ha₀_C⟩ + 1 ≤ Fintype.card C := by
            have hnot : (⟨a₀, ha₀_C⟩ : C) ∉ M.neighborFinset ⟨a₀, ha₀_C⟩ := by simp
            have h := Finset.card_le_univ (insert (⟨a₀, ha₀_C⟩ : C) (M.neighborFinset ⟨a₀, ha₀_C⟩))
            rw [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree] at h
            exact h
          omega
        have hex_cut : ∃ c : C, M.IsCutVertex c := by
          by_contra hno
          push Not at hno
          have h3 : (3 : ℕ∞) ≤ ENat.card C := by
            rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcardC
          exact hM2 (SimpleGraph.isVertexConnected_two_iff.2 ⟨h3, hM_conn, hno⟩)
        have hex_B0 : ∃ B₀ : M.BlockVertex, ∀ h : r ∈ C, (⟨r, h⟩ : C) ∈ (B₀ : Set C) := by
          by_cases hrC : r ∈ C
          · rcases M.exists_isBlock_mem ⟨r, hrC⟩ with ⟨B₀, hB₀, hrB₀⟩
            exact ⟨⟨B₀, hB₀⟩, fun _ ↦ hrB₀⟩
          · rcases hex_cut with ⟨c, _⟩
            rcases M.exists_isBlock_mem c with ⟨B₀, hB₀, _⟩
            exact ⟨⟨B₀, hB₀⟩, fun h ↦ absurd h hrC⟩
        rcases hex_B0 with ⟨B₀, hB₀_r⟩
        rcases exists_leafBlock_avoiding_block hM_conn hex_cut B₀ with
          ⟨K, z, hK, hdisj_B0⟩
        have hzK : z ∈ K := hK.2.2.1
        have hK_spec : ∀ v : K, some v ≠ some ⟨z, hzK⟩ →
            v.1.1 ≠ r ∧ (M.induce K).degree v = Hstar.degree v.1.1 := by
          intro v hv
          have hvz : v.1 ≠ z := fun h ↦ hv (congrArg some (Subtype.ext h))
          have hvr : v.1.1 ≠ r := fun heq ↦
            Set.disjoint_left.1 hdisj_B0 ⟨v.2, hvz⟩
              (by
                have hrC : r ∈ C := heq ▸ v.1.2
                have : v.1 = ⟨r, hrC⟩ := Subtype.ext heq
                exact this ▸ hB₀_r hrC)
          refine ⟨hvr, ?_⟩
          rw [← hM_deg v.1 hvr]
          simp only [SimpleGraph.degree]
          have hbij : ((M.induce K).neighborFinset v).image Subtype.val = M.neighborFinset v.1 := by
            ext u
            simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨⟨u', _⟩, hadj, rfl⟩; exact hadj
            · intro hadj
              exact ⟨⟨u, isLeafBlockOf_not_adj_outside hK v.2 hvz hadj⟩, hadj, rfl⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
        have hex_int : ∃ v₀ : K, v₀ ≠ ⟨z, hzK⟩ := by
          rcases (Set.one_lt_ncard (Set.toFinite K)).1
              (by have := isLeafBlockOf_two_le_ncard hK; omega : 1 < K.ncard) with
            ⟨x, hx, y, hy, hxy⟩
          by_cases hxz : x = z
          · exact ⟨⟨y, hy⟩, fun h ↦ hxy (hxz.trans (congrArg Subtype.val h).symm)⟩
          · exact ⟨⟨x, hx⟩, fun h ↦ hxz (congrArg Subtype.val h)⟩
        rcases hex_int with ⟨v₀, hv₀z⟩
        have hdv₀ : 3 ≤ (M.induce K).degree v₀ := by
          rcases hK_spec v₀ (fun h ↦ hv₀z (Option.some.inj h)) with ⟨hvr, hdeq⟩
          rw [hdeq]
          exact hdeg3_F v₀.1.1 (hC_sub_VF v₀.1 hvr)
        have hK3 : 3 ≤ K.encard := by
          have hcardK : 3 ≤ Fintype.card K := by
            have hnot : v₀ ∉ (M.induce K).neighborFinset v₀ := by simp
            have h := Finset.card_le_univ (insert v₀ ((M.induce K).neighborFinset v₀))
            rw [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree] at h
            omega
          calc
            (3 : ℕ∞) ≤ (Fintype.card K : ℕ∞) := by exact_mod_cast hcardK
            _ = ENat.card K := (ENat.card_eq_coe_fintype_card).symm
            _ = K.encard := ENat.card_coe_set_eq K
        have hK2 : (M.induce K).IsVertexConnected 2 := hK.1.isVertexConnected_two hK3
        have hex_u2 : ∃ u₂ : K, u₂ ≠ ⟨z, hzK⟩ ∧ (M.induce K).Adj v₀ u₂ := by
          have hpos : 0 < (((M.induce K).neighborFinset v₀).erase ⟨z, hzK⟩).card := by
            have h1 : ((M.induce K).neighborFinset v₀).card - 1 ≤
                (((M.induce K).neighborFinset v₀).erase ⟨z, hzK⟩).card :=
              Finset.pred_card_le_card_erase
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
            omega
          rcases Finset.card_pos.1 hpos with ⟨u₂, hu₂⟩
          rcases Finset.mem_erase.1 hu₂ with ⟨hne_z, hu₂N⟩
          exact ⟨u₂, hne_z, ((M.induce K).mem_neighborFinset v₀ u₂).1 hu₂N⟩
        rcases hex_u2 with ⟨u₂, hu₂z, hadj_v₀u₂⟩
        exact hstep_block K (some ⟨z, hzK⟩) hK2 hK_spec
          ⟨v₀, u₂, fun h ↦ hv₀z (Option.some.inj h), fun h ↦ hu₂z (Option.some.inj h), hadj_v₀u₂⟩

/-- **Lemma C(2)**: given a finite 2-vertex-connected graph `B` with `HasMaxCyclesPerEdge B y`,
root `r : V`, palette size `K ≥ y + 2`, and any pre-coloring `pre` of `B.incidenceFinset r` in
`{0, ..., K - 1}`, `pre` extends to a coloring `col` of `B` in `{0, ..., K - 1}` such that for
every `u ≠ r`, all edges of `B` incident to `u` receive pairwise distinct colors. -/
theorem block_extend_coloring {V : Type u} [Fintype V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {y K : ℕ}
    (h2 : B.IsVertexConnected 2) (hy : HasMaxCyclesPerEdge B y)
    (hK : y + 2 ≤ K) (r : V) (pre : Sym2 V → ℕ)
    (hpre : ∀ e ∈ B.incidenceFinset r, pre e < K) :
    ∃ col : Sym2 V → ℕ,
      (∀ e ∈ B.incidenceFinset r, col e = pre e) ∧
      (∀ e ∈ B.edgeSet, col e < K) ∧
      (∀ u : V, u ≠ r → Set.InjOn col (B.incidenceFinset u : Set (Sym2 V))) := by
  classical
  -- Prove by strong induction on `F.card` for any `F ⊆ B.edgeFinset \ B.incidenceFinset r`.
  have haux : ∀ n : ℕ, ∀ F : Finset (Sym2 V), F.card = n →
      (∀ e ∈ F, e ∈ B.edgeSet ∧ r ∉ e) →
      ∃ col : Sym2 V → ℕ,
        (∀ e ∈ B.incidenceFinset r, col e = pre e) ∧
        (∀ e ∈ F ∪ B.incidenceFinset r, col e < K) ∧
        (∀ u : V, u ≠ r →
          Set.InjOn col (((F ∪ B.incidenceFinset r).filter (fun e ↦ u ∈ e)) : Set (Sym2 V))) := by
    intro n
    induction n with
    | zero =>
      intro F hcard _
      have hemp : F = ∅ := Finset.card_eq_zero.1 hcard
      subst hemp
      refine ⟨pre, fun _ _ ↦ rfl, fun e he ↦ hpre e (by simpa using he), fun u hur ↦ ?_⟩
      intro e₁ he₁ e₂ he₂ _
      rcases Finset.mem_filter.1 he₁ with ⟨he₁r, hu₁⟩
      rcases Finset.mem_filter.1 he₂ with ⟨he₂r, hu₂⟩
      have h1 : e₁ = s(r, u) := by
        have hr1 : r ∈ e₁ := (B.mem_incidenceFinset.1 (by simpa using he₁r)).2
        induction e₁ using Sym2.ind with
        | _ x y =>
          rw [Sym2.mem_iff] at hr1 hu₁
          rcases hr1 with rfl | rfl <;> rcases hu₁ with rfl | rfl
          · exact absurd rfl hur
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hur
      have h2 : e₂ = s(r, u) := by
        have hr2 : r ∈ e₂ := (B.mem_incidenceFinset.1 (by simpa using he₂r)).2
        induction e₂ using Sym2.ind with
        | _ x y =>
          rw [Sym2.mem_iff] at hr2 hu₂
          rcases hr2 with rfl | rfl <;> rcases hu₂ with rfl | rfl
          · exact absurd rfl hur
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hur
      exact h1.trans h2.symm
    | succ n ih =>
      intro F hcard hF_sub
      have hF_ne : F.Nonempty := Finset.card_pos.1 (by omega)
      rcases exists_edge_degree_sum_le h2 hy r hF_ne hF_sub with ⟨a, b, hab_F, hdeg_sum⟩
      have hab_B : B.Adj a b := (hF_sub _ hab_F).1
      have ha_ne_b : a ≠ b := B.ne_of_adj hab_B
      have ha_ne_r : a ≠ r := fun h ↦ (hF_sub _ hab_F).2 (h ▸ Sym2.mem_mk_left a b)
      have hb_ne_r : b ≠ r := fun h ↦ (hF_sub _ hab_F).2 (h ▸ Sym2.mem_mk_right a b)
      let F' : Finset (Sym2 V) := F.erase s(a, b)
      have hF'_card : F'.card = n := by rw [Finset.card_erase_of_mem hab_F, hcard]; omega
      have hF'_sub : ∀ e ∈ F', e ∈ B.edgeSet ∧ r ∉ e := fun e he ↦
        hF_sub e (Finset.mem_erase.1 he).2
      rcases ih F' hF'_card hF'_sub with ⟨col', hcol'_r, hcol'_lt, hcol'_inj⟩
      -- Forbidden colors for `s(a, b)`: colors of edges in `F' ∪ B.incidenceFinset r` incident to
      -- `a` or `b`.
      let E' : Finset (Sym2 V) := F' ∪ B.incidenceFinset r
      let Hstar : SimpleGraph V := restrictEdgeFinset B (F ∪ B.incidenceFinset r)
      let Ea : Finset (Sym2 V) := E'.filter (fun e ↦ a ∈ e)
      let Eb : Finset (Sym2 V) := E'.filter (fun e ↦ b ∈ e)
      have hcard_Ea : Ea.card ≤ Hstar.degree a - 1 := by
        have hsub : Ea ⊆ (Hstar.incidenceFinset a).erase s(a, b) := by
          intro e he
          rcases Finset.mem_filter.1 he with ⟨heE', hae⟩
          have hne_ab : e ≠ s(a, b) := by
            intro h
            subst h
            rcases Finset.mem_union.1 heE' with hF'm | hrm
            · exact (Finset.mem_erase.1 hF'm).1 rfl
            · exact (hF_sub _ hab_F).2 (B.mem_incidenceFinset.1 hrm).2
          refine Finset.mem_erase.2 ⟨hne_ab, Hstar.mem_incidenceFinset.2 ⟨?_, hae⟩⟩
          induction e using Sym2.ind with
          | _ x y =>
            rcases Finset.mem_union.1 heE' with hF'm | hrm
            · exact ⟨(hF'_sub _ hF'm).1, Finset.mem_union_left _ (Finset.mem_erase.1 hF'm).2⟩
            · exact ⟨(B.mem_incidenceFinset.1 hrm).1, Finset.mem_union_right _ hrm⟩
        have hmem_ab : s(a, b) ∈ Hstar.incidenceFinset a :=
          Hstar.mem_incidenceFinset.2
            ⟨⟨hab_B, Finset.mem_union_left _ hab_F⟩, Sym2.mem_mk_left a b⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem_ab, SimpleGraph.card_incidenceFinset_eq_degree] at hle
        exact hle
      have hcard_Eb : Eb.card ≤ Hstar.degree b - 1 := by
        have hsub : Eb ⊆ (Hstar.incidenceFinset b).erase s(a, b) := by
          intro e he
          rcases Finset.mem_filter.1 he with ⟨heE', hbe⟩
          have hne_ab : e ≠ s(a, b) := by
            intro h
            subst h
            rcases Finset.mem_union.1 heE' with hF'm | hrm
            · exact (Finset.mem_erase.1 hF'm).1 rfl
            · exact (hF_sub _ hab_F).2 (B.mem_incidenceFinset.1 hrm).2
          refine Finset.mem_erase.2 ⟨hne_ab, Hstar.mem_incidenceFinset.2 ⟨?_, hbe⟩⟩
          induction e using Sym2.ind with
          | _ x y =>
            rcases Finset.mem_union.1 heE' with hF'm | hrm
            · exact ⟨(hF'_sub _ hF'm).1, Finset.mem_union_left _ (Finset.mem_erase.1 hF'm).2⟩
            · exact ⟨(B.mem_incidenceFinset.1 hrm).1, Finset.mem_union_right _ hrm⟩
        have hmem_ab : s(a, b) ∈ Hstar.incidenceFinset b :=
          Hstar.mem_incidenceFinset.2
            ⟨⟨hab_B, Finset.mem_union_left _ hab_F⟩, Sym2.mem_mk_right a b⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem_ab, SimpleGraph.card_incidenceFinset_eq_degree] at hle
        exact hle
      have hda_pos : 1 ≤ Hstar.degree a := by
        have hmem : s(a, b) ∈ Hstar.incidenceFinset a :=
          Hstar.mem_incidenceFinset.2
            ⟨⟨hab_B, Finset.mem_union_left _ hab_F⟩, Sym2.mem_mk_left a b⟩
        rw [← SimpleGraph.card_incidenceFinset_eq_degree]
        exact Finset.card_pos.2 ⟨_, hmem⟩
      have hdb_pos : 1 ≤ Hstar.degree b := by
        have hmem : s(a, b) ∈ Hstar.incidenceFinset b :=
          Hstar.mem_incidenceFinset.2
            ⟨⟨hab_B, Finset.mem_union_left _ hab_F⟩, Sym2.mem_mk_right a b⟩
        rw [← SimpleGraph.card_incidenceFinset_eq_degree]
        exact Finset.card_pos.2 ⟨_, hmem⟩
      let forb : Finset ℕ := (Ea ∪ Eb).image col'
      have hdeg_sum' : Hstar.degree a + Hstar.degree b ≤ y + 3 := hdeg_sum
      have hforb_lt : forb.card < K := by
        have h1 : forb.card ≤ (Ea ∪ Eb).card := Finset.card_image_le
        have h2 : (Ea ∪ Eb).card ≤ Ea.card + Eb.card := Finset.card_union_le Ea Eb
        omega
      have hex_c : ∃ c ∈ Finset.range K, c ∉ forb := by
        by_contra hall
        push Not at hall
        have hsub : Finset.range K ⊆ forb := fun c hc ↦ hall c hc
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        omega
      rcases hex_c with ⟨c, hc_range, hc_not_forb⟩
      have hc_lt : c < K := Finset.mem_range.1 hc_range
      let col : Sym2 V → ℕ := fun e ↦ if e = s(a, b) then c else col' e
      refine ⟨col, ?_, ?_, ?_⟩
      · intro e he
        have hne : e ≠ s(a, b) := fun h ↦
          (hF_sub _ hab_F).2 (h ▸ (B.mem_incidenceFinset.1 he).2)
        simp [col, hne, hcol'_r e he]
      · intro e he
        by_cases heab : e = s(a, b)
        · simp [col, heab, hc_lt]
        · simp only [col, heab, ↓reduceIte]
          apply hcol'_lt e
          rcases Finset.mem_union.1 he with hFm | hrm
          · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨heab, hFm⟩)
          · exact Finset.mem_union_right _ hrm
      · intro u hur e₁ he₁ e₂ he₂ hceq
        rcases Finset.mem_filter.1 he₁ with ⟨he₁U, hu₁⟩
        rcases Finset.mem_filter.1 he₂ with ⟨he₂U, hu₂⟩
        by_cases h1 : e₁ = s(a, b) <;> by_cases h2 : e₂ = s(a, b)
        · exact h1.trans h2.symm
        · subst h1
          simp only [col, ↓reduceIte, h2] at hceq
          have he₂E' : e₂ ∈ E' := by
            rcases Finset.mem_union.1 he₂U with hFm | hrm
            · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h2, hFm⟩)
            · exact Finset.mem_union_right _ hrm
          exfalso
          apply hc_not_forb
          rw [hceq]
          apply Finset.mem_image_of_mem col'
          rw [Sym2.mem_iff] at hu₁
          rcases hu₁ with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he₂E', hu₂⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he₂E', hu₂⟩)
        · subst h2
          simp only [col, ↓reduceIte, h1] at hceq
          have he₁E' : e₁ ∈ E' := by
            rcases Finset.mem_union.1 he₁U with hFm | hrm
            · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h1, hFm⟩)
            · exact Finset.mem_union_right _ hrm
          exfalso
          apply hc_not_forb
          rw [← hceq]
          apply Finset.mem_image_of_mem col'
          rw [Sym2.mem_iff] at hu₂
          rcases hu₂ with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he₁E', hu₁⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he₁E', hu₁⟩)
        · simp only [col, h1, h2, ↓reduceIte] at hceq
          have he₁E' : e₁ ∈ E' := by
            rcases Finset.mem_union.1 he₁U with hFm | hrm
            · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h1, hFm⟩)
            · exact Finset.mem_union_right _ hrm
          have he₂E' : e₂ ∈ E' := by
            rcases Finset.mem_union.1 he₂U with hFm | hrm
            · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h2, hFm⟩)
            · exact Finset.mem_union_right _ hrm
          exact hcol'_inj u hur (Finset.mem_filter.2 ⟨he₁E', hu₁⟩)
            (Finset.mem_filter.2 ⟨he₂E', hu₂⟩) hceq
  let Fall : Finset (Sym2 V) := B.edgeFinset \ B.incidenceFinset r
  have hFall_sub : ∀ e ∈ Fall, e ∈ B.edgeSet ∧ r ∉ e := fun e he ↦ by
    rcases Finset.mem_sdiff.1 he with ⟨hE, hnot⟩
    have heB : e ∈ B.edgeSet := B.mem_edgeFinset.1 hE
    exact ⟨heB, fun hr ↦ hnot (B.mem_incidenceFinset.2 ⟨heB, hr⟩)⟩
  rcases haux Fall.card Fall rfl hFall_sub with ⟨col, hcol_r, hcol_lt, hcol_inj⟩
  have hunion_eq : Fall ∪ B.incidenceFinset r = B.edgeFinset := by
    ext e
    simp only [Fall, Finset.mem_union, Finset.mem_sdiff, B.mem_edgeFinset, B.mem_incidenceFinset,
      SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
    tauto
  refine ⟨col, hcol_r, fun e he ↦ hcol_lt e (by rw [hunion_eq]; exact B.mem_edgeFinset.2 he),
    fun u hur ↦ ?_⟩
  have hfilt : (Fall ∪ B.incidenceFinset r).filter (fun e ↦ u ∈ e) = B.incidenceFinset u := by
    rw [hunion_eq]
    ext e
    simp [B.mem_edgeFinset, B.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [← hfilt]
  exact hcol_inj u hur

end Papers.arxiv_2012_15056
