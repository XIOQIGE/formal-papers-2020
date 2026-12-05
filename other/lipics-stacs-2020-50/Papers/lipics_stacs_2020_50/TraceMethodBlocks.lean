module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and Pedro
   Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.TraceMethodGelfand

/-!
# Trace Method: Stale-Block Unicyclic Bound and Linkage Block Decomposition

This module provides the prefix-graph unicyclic bound (`M ≤ 2`), block-start counting
(`≤ 4k + 3b`), fixed-length linkage skeletons, and single-segment block extraction used in
the proof of **Lemma 83** (`TraceMethodCount.lean`).
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators
open Matrix SimpleGraph Filter Topology

/-! ### Part 1: Revealed prefix graph and stale-block `M ≤ 2` bound -/

/-- Every `4ℓ`-ball around a vertex `u` that is `ℓ`-tangle-free in `G` is at most unicyclic. -/
theorem isAtMostUnicyclic_induce_ball_of_isVertexTangleFree {V : Type*} (G : SimpleGraph V)
    (ℓ : ℕ) (u : V) (htf : IsVertexTangleFree G ℓ u) :
    IsAtMostUnicyclic (G.induce {x : V | G.Reachable u x ∧ G.dist u x ≤ 4 * ℓ}) := by
  let ball : Set V := {x : V | G.Reachable u x ∧ G.dist u x ≤ 4 * ℓ}
  let B : SimpleGraph ball := G.induce ball
  have hu : u ∈ ball := ⟨.refl u, by simp⟩
  rw [isAtMostUnicyclic_iff]
  by_cases hcyc : ∃ (x : ball) (p : B.Walk x x), p.IsCycle
  · obtain ⟨x₀, p₀, hp₀⟩ := hcyc
    have hne_edges : p₀.edges ≠ [] := by
      intro hnil
      have hlen : p₀.length = 0 := by
        have := p₀.length_edges
        rw [hnil] at this
        simpa using this.symm
      have := hp₀.three_le_length
      omega
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil p₀.edges hne_edges
    refine ⟨e₀, fun y q hq ↦ ?_⟩
    let q' : B.Walk y y := q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le (G := B) _))
    have hq'_cyc : q'.IsCycle := hq.map (fun _ _ h ↦ h)
    have hiff := (isVertexTangleFree_iff G ℓ u).mp htf x₀ y p₀ q' hp₀ hq'_cyc
      (Sym2.map Subtype.val e₀)
    have hmem_p : Sym2.map Subtype.val e₀ ∈ p₀.edges.map (Sym2.map Subtype.val) :=
      List.mem_map_of_mem he₀
    have hmem_q' : Sym2.map Subtype.val e₀ ∈ q'.edges.map (Sym2.map Subtype.val) :=
      hiff.mp hmem_p
    have he₀_q' : e₀ ∈ q'.edges :=
      (List.mem_map_of_injective (Sym2.map.injective Subtype.val_injective)).mp hmem_q'
    have hq'_edges : q'.edges = q.edges := by
      rw [SimpleGraph.Walk.edges_map]
      simp [SimpleGraph.Hom.ofLE]
    rw [hq'_edges] at he₀_q'
    have hmem_del : e₀ ∈ (B.deleteEdges {e₀}).edgeSet := q.edges_subset_edgeSet he₀_q'
    rw [SimpleGraph.edgeSet_deleteEdges] at hmem_del
    exact hmem_del.2 rfl
  · push Not at hcyc
    refine ⟨s(⟨u, hu⟩, ⟨u, hu⟩), fun y q hq ↦ ?_⟩
    exact hcyc y (q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le (G := B) _)))
      (hq.map (fun _ _ h ↦ h))

/-- In any graph `G` where vertex `u` is `ℓ`-tangle-free, there are at most `2` nonbacktracking
walks of length `L ≤ 4ℓ` from `u` to any target vertex `v`. -/
theorem card_nbWalk_le_two_of_vertexTangleFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ L : ℕ) (u v : V)
    (htf : IsVertexTangleFree G ℓ u) (hL : L ≤ 4 * ℓ) :
    (Finset.univ.filter fun w : NBWalk G L ↦
      w.vert 0 = u ∧ w.vert ⟨L, Nat.lt_succ_self L⟩ = v).card ≤ 2 := by
  classical
  let ball : Set V := {x : V | G.Reachable u x ∧ G.dist u x ≤ 4 * ℓ}
  let B : SimpleGraph ball := G.induce ball
  have hu : u ∈ ball := ⟨.refl u, by simp⟩
  have hmem_ball : ∀ (w : NBWalk G L), w.vert 0 = u → ∀ i : Fin (L + 1), w.vert i ∈ ball := by
    intro w hw0 i
    let pref : NBWalk G i.1 :=
      { vert := fun t ↦ w.vert ⟨t.1, by omega⟩
        adj := fun t ↦ w.adj ⟨t.1, by omega⟩
        noBacktrack := fun t ↦ w.noBacktrack_nat t.1 (by omega) }
    have hp0 : pref.vert 0 = u := by simpa [pref] using hw0
    have hpi : pref.vert ⟨i.1, Nat.lt_succ_self i.1⟩ = w.vert i := rfl
    let hwalk : G.Walk u (w.vert i) := pref.toWalk.copy hp0 hpi
    refine ⟨⟨hwalk⟩, ?_⟩
    have hlen : hwalk.length = i.1 := by
      simp [hwalk, NBWalk.toWalk_length]
    exact (G.dist_le hwalk).trans (by omega)
  by_cases hv : v ∈ ball
  · let W := Finset.univ.filter fun w : NBWalk G L ↦
      w.vert 0 = u ∧ w.vert ⟨L, Nat.lt_succ_self L⟩ = v
    let WB := Finset.univ.filter fun w : NBWalk B L ↦
      w.vert 0 = ⟨u, hu⟩ ∧ w.vert ⟨L, Nat.lt_succ_self L⟩ = ⟨v, hv⟩
    have hcard_le : W.card ≤ WB.card := by
      let lift (w : {w // w ∈ W}) : NBWalk B L :=
        let h0 : w.1.vert 0 = u := (Finset.mem_filter.mp w.2).2.1
        { vert := fun i ↦ ⟨w.1.vert i, hmem_ball w.1 h0 i⟩
          adj := fun t ↦ w.1.adj t
          noBacktrack := fun t h ↦ w.1.noBacktrack t (congr_arg Subtype.val h) }
      have hmaps : W.attach.image lift ⊆ WB := by
        intro x hx
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hw0, hwL⟩ := (Finset.mem_filter.mp w.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hw0, Subtype.ext hwL⟩
      have hinj : Function.Injective lift := by
        intro w₁ w₂ heq
        apply Subtype.ext; ext i
        exact congr_arg (fun w : NBWalk B L ↦ (w.vert i).1) heq
      calc W.card = W.attach.card := Finset.card_attach.symm
        _ = (W.attach.image lift).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ WB.card := Finset.card_le_card hmaps
    exact hcard_le.trans (card_nbWalk_le_two_of_unicyclic B
      (isAtMostUnicyclic_induce_ball_of_isVertexTangleFree G ℓ u htf) ⟨u, hu⟩ ⟨v, hv⟩ L)
  · have hemp : (Finset.univ.filter fun w : NBWalk G L ↦
        w.vert 0 = u ∧ w.vert ⟨L, Nat.lt_succ_self L⟩ = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ ⟨hw0, hwL⟩
      exact hv (hwL ▸ hmem_ball w hw0 ⟨L, Nat.lt_succ_self L⟩)
    simp [hemp]

/-- Non-dependent prefix truncation of `C.walkVert`: agrees with `C.walkVert` on steps `≤ p`, and
repeats `C.walkVert 0` afterwards. -/
def Linkage.truncWalk {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (p : ℕ) :
    Fin (4 * k * (ℓ + 1) + 1) → ConstraintVertex r c n :=
  fun i ↦ if i.1 ≤ p then C.walkVert hk i else C.walkVert hk 0

/-- Evaluation of `C.truncWalk hk p`. -/
theorem Linkage.truncWalk_apply {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (p : ℕ) (i : Fin (4 * k * (ℓ + 1) + 1)) :
    C.truncWalk hk p i = if i.1 ≤ p then C.walkVert hk i else C.walkVert hk 0 := by rfl

/-- Graph on `ConstraintVertex r c n` revealed by the first `p` steps of a vertex sequence
`g : Fin (M + 1) → ConstraintVertex r c n`. -/
def prefixGraph {r c n M : ℕ} (g : Fin (M + 1) → ConstraintVertex r c n) (p : ℕ) :
    SimpleGraph (ConstraintVertex r c n) where
  Adj u v := u ≠ v ∧ ∃ t : Fin M, t.1 < p ∧ s(g t.castSucc, g t.succ) = s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ht ↦ ⟨ht.1, ht.2.trans Sym2.eq_swap⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `prefixGraph` of `truncWalk p` equals `prefixGraph` of `walkVert`. -/
theorem prefixGraph_truncWalk_eq {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (p : ℕ) :
    prefixGraph (C.truncWalk hk p) p = prefixGraph (C.walkVert hk) p := by
  ext u v
  simp only [prefixGraph]
  constructor <;> rintro ⟨hne, t, ht, hs⟩ <;> refine ⟨hne, t, ht, ?_⟩
  · have h1 : C.truncWalk hk p t.castSucc = C.walkVert hk t.castSucc := by
      simp only [Linkage.truncWalk, Fin.val_castSucc, show t.1 ≤ p by omega, ↓reduceIte]
    have h2 : C.truncWalk hk p t.succ = C.walkVert hk t.succ := by
      simp only [Linkage.truncWalk, Fin.val_succ, show t.1 + 1 ≤ p by omega, ↓reduceIte]
    rwa [h1, h2] at hs
  · have h1 : C.truncWalk hk p t.castSucc = C.walkVert hk t.castSucc := by
      simp only [Linkage.truncWalk, Fin.val_castSucc, show t.1 ≤ p by omega, ↓reduceIte]
    have h2 : C.truncWalk hk p t.succ = C.walkVert hk t.succ := by
      simp only [Linkage.truncWalk, Fin.val_succ, show t.1 + 1 ≤ p by omega, ↓reduceIte]
    rwa [h1, h2]

/-- Every visited vertex of an internally `ℓ`-tangle-free linkage is `ℓ`-tangle-free in its prefix
graph. -/
theorem isVertexTangleFree_prefixGraph {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (C : Linkage A n k ℓ) (hk : 1 ≤ k)
    (htf : C.isInternallyTangleFree) (p : ℕ) (u : ConstraintVertex r c n) (hu : u ∈ C.vertSet) :
    IsVertexTangleFree (prefixGraph (C.walkVert hk) p) ℓ u := by
  let Gp := prefixGraph (C.walkVert hk) p
  have hadj_C : ∀ {x y : ConstraintVertex r c n}, Gp.Adj x y →
      ∃ (hx : x ∈ C.vertSet) (hy : y ∈ C.vertSet), C.graph.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y ⟨_, t, _, hsym⟩
    have hxV : C.walkVert hk t.castSucc ∈ C.vertSet := C.walkVert_mem_vertSet hk t.castSucc
    have hyV : C.walkVert hk t.succ ∈ C.vertSet := C.walkVert_mem_vertSet hk t.succ
    have hstep_adj : C.graph.Adj ⟨C.walkVert hk t.castSucc, hxV⟩ ⟨C.walkVert hk t.succ, hyV⟩ := by
      rw [C.graph_adj_iff]
      rcases C.walkVert_step_endpoints hk t with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(C.walkEdge t).1, (C.walkEdge t).2, h1, h2, C.walkEdge_mem_edgeSet t⟩
      · exact Or.inr ⟨(C.walkEdge t).2, (C.walkEdge t).1, h1, h2, C.walkEdge_mem_edgeSet t⟩
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact ⟨hxV, hyV, hstep_adj⟩
    · subst h1; subst h2; exact ⟨hyV, hxV, hstep_adj.symm⟩
  have hreach_mem : ∀ {x : ConstraintVertex r c n}, Gp.Reachable u x → x ∈ C.vertSet := by
    have hwalk_mem : ∀ {a b : ConstraintVertex r c n},
        Gp.Walk a b → a ∈ C.vertSet → b ∈ C.vertSet := by
      intro a b w
      induction w with
      | nil => exact id
      | cons hadj _ ih => intro _; exact ih (hadj_C hadj).2.1
    intro x ⟨w⟩
    exact hwalk_mem w hu
  have hwalk_lift : ∀ {x y : ConstraintVertex r c n} (hx : x ∈ C.vertSet) (hy : y ∈ C.vertSet)
      (w : Gp.Walk x y), ∃ w' : C.graph.Walk ⟨x, hx⟩ ⟨y, hy⟩, w'.length = w.length := by
    intro x y hx hy w
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | cons hadj w' ih =>
        obtain ⟨_, hz, hcadj⟩ := hadj_C hadj
        obtain ⟨wc, hlen⟩ := ih hz hy
        exact ⟨.cons hcadj wc, by simp [hlen]⟩
  rw [isVertexTangleFree_iff]
  dsimp only
  intro u₁ u₂ p₁ p₂ hp₁ hp₂ e
  have hvC := (isVertexTangleFree_iff C.graph ℓ ⟨u, hu⟩).mp
    ((isTangleFree_iff C.graph ℓ).mp ((C.isInternallyTangleFree_iff).mp htf) ⟨u, hu⟩)
  dsimp only at hvC
  let ballP : Set (ConstraintVertex r c n) := {x | Gp.Reachable u x ∧ Gp.dist u x ≤ 4 * ℓ}
  let ballC : Set C.vertSet :=
    {x | C.graph.Reachable ⟨u, hu⟩ x ∧ C.graph.dist ⟨u, hu⟩ x ≤ 4 * ℓ}
  have hmemC : ∀ x : ballP, ⟨x.1, hreach_mem x.2.1⟩ ∈ ballC := fun x ↦ by
    obtain ⟨w, hw⟩ := x.2.1.exists_walk_length_eq_dist
    obtain ⟨wc, hlen⟩ := hwalk_lift hu (hreach_mem x.2.1) w
    have hdx : Gp.dist u x.1 ≤ 4 * ℓ := x.2.2
    exact ⟨⟨wc⟩, (C.graph.dist_le wc).trans (by omega)⟩
  let emb : Gp.induce ballP →g C.graph.induce ballC :=
    ⟨fun x ↦ ⟨⟨x.1, hreach_mem x.2.1⟩, hmemC x⟩, fun hadj ↦ (hadj_C hadj).2.2⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Subtype.ext (congr_arg (fun z : C.vertSet ↦ z.1) (congr_arg Subtype.val h))
  have hsub_val : ∀ x : ballP, (emb x).1.1 = x.1 := fun _ ↦ rfl
  by_cases heV : ∃ (a b : C.vertSet), Sym2.map Subtype.val s(a, b) = e
  · obtain ⟨a, b, rfl⟩ := heV
    have hiff := hvC (emb u₁) (emb u₂) (p₁.map emb) (p₂.map emb) (hp₁.map hemb_inj)
      (hp₂.map hemb_inj) s(a, b)
    have hmap_e : ∀ {z : ballP} (q : (Gp.induce ballP).Walk z z),
        q.edges.map (Sym2.map Subtype.val) =
          ((q.map emb).edges.map (Sym2.map Subtype.val)).map (Sym2.map Subtype.val) := by
      intro z q
      rw [SimpleGraph.Walk.edges_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      induction x using Sym2.ind with | _ x₁ x₂ => rfl
    rw [hmap_e p₁, hmap_e p₂]
    have hinj_s :
        Function.Injective (Sym2.map (Subtype.val : C.vertSet → ConstraintVertex r c n)) :=
      Sym2.map.injective Subtype.val_injective
    rw [List.mem_map_of_injective hinj_s, List.mem_map_of_injective hinj_s]
    exact hiff
  · have hnot_mem : ∀ {z : ballP} (q : (Gp.induce ballP).Walk z z),
        e ∉ q.edges.map (Sym2.map Subtype.val) := by
      intro z q hmem
      obtain ⟨e', _, rfl⟩ := List.mem_map.mp hmem
      induction e' using Sym2.ind with
      | _ x₁ x₂ => exact heV ⟨⟨x₁.1, hreach_mem x₁.2.1⟩, ⟨x₂.1, hreach_mem x₂.2.1⟩, rfl⟩
    exact iff_of_false (hnot_mem p₁) (hnot_mem p₂)

/-- Canonical `ℕ` index of a nonbacktracking walk `w : NBWalk (prefixGraph g p) L` among all such
walks from `u` to `v` (depends only on `(g, p, u, v, L, w)`). -/
noncomputable def staleWalkIndex {r c n M : ℕ}
    (g : Fin (M + 1) → ConstraintVertex r c n) (p L : ℕ) (u v : ConstraintVertex r c n)
    (w : NBWalk (prefixGraph g p) L) : ℕ := by
  classical
  exact if hw : w.vert 0 = u ∧ w.vert ⟨L, Nat.lt_succ_self L⟩ = v then
    ((Fintype.equivFin {w' : NBWalk (prefixGraph g p) L //
      w'.vert 0 = u ∧ w'.vert ⟨L, Nat.lt_succ_self L⟩ = v}) ⟨w, hw⟩).1
  else 0

/-- `staleWalkIndex` depends only on the underlying prefix graph, endpoints, and vertex sequence. -/
theorem staleWalkIndex_congr {r c n M : ℕ}
    {g₁ g₂ : Fin (M + 1) → ConstraintVertex r c n} {p L : ℕ}
    (hG : prefixGraph g₁ p = prefixGraph g₂ p)
    {u₁ u₂ v₁ v₂ : ConstraintVertex r c n} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w₁ : NBWalk (prefixGraph g₁ p) L) (w₂ : NBWalk (prefixGraph g₂ p) L)
    (hvert : ∀ t, w₁.vert t = w₂.vert t) :
    staleWalkIndex g₁ p L u₁ v₁ w₁ = staleWalkIndex g₂ p L u₂ v₂ w₂ := by
  classical
  subst hu; subst hv
  unfold staleWalkIndex
  generalize prefixGraph g₁ p = G₁ at hG w₁ ⊢
  generalize prefixGraph g₂ p = G₂ at hG w₂ ⊢
  subst hG
  have hw : w₁ = w₂ := by ext t; exact hvert t
  subst hw; rfl

/-- `staleWalkIndex` is injective on nonbacktracking walks sharing endpoints. -/
theorem staleWalkIndex_inj {r c n M : ℕ}
    (g : Fin (M + 1) → ConstraintVertex r c n) (p L : ℕ) (u v : ConstraintVertex r c n)
    {w₁ w₂ : NBWalk (prefixGraph g p) L}
    (h1 : w₁.vert 0 = u ∧ w₁.vert ⟨L, Nat.lt_succ_self L⟩ = v)
    (h2 : w₂.vert 0 = u ∧ w₂.vert ⟨L, Nat.lt_succ_self L⟩ = v)
    (heq : staleWalkIndex g p L u v w₁ = staleWalkIndex g p L u v w₂) :
    w₁ = w₂ := by
  classical
  unfold staleWalkIndex at heq
  simp only [h1, h2, and_self, ↓reduceDIte] at heq
  exact congr_arg Subtype.val ((Fintype.equivFin _).injective (Fin.ext heq))

/-- `staleWalkIndex` is `< 2` when the start vertex is `ℓ`-tangle-free and `L ≤ 4ℓ`. -/
theorem staleWalkIndex_lt_two {r c n M : ℕ}
    (g : Fin (M + 1) → ConstraintVertex r c n) (p L ℓ : ℕ) (u v : ConstraintVertex r c n)
    (htf : IsVertexTangleFree (prefixGraph g p) ℓ u) (hL : L ≤ 4 * ℓ)
    (w : NBWalk (prefixGraph g p) L) :
    staleWalkIndex g p L u v w < 2 := by
  classical
  unfold staleWalkIndex
  split_ifs with hw
  · have hlt := ((Fintype.equivFin {w' : NBWalk (prefixGraph g p) L //
      w'.vert 0 = u ∧ w'.vert ⟨L, Nat.lt_succ_self L⟩ = v}) ⟨w, hw⟩).isLt
    have hcard : Fintype.card {w' : NBWalk (prefixGraph g p) L //
        w'.vert 0 = u ∧ w'.vert ⟨L, Nat.lt_succ_self L⟩ = v} =
        (Finset.univ.filter fun w' : NBWalk (prefixGraph g p) L ↦
          w'.vert 0 = u ∧ w'.vert ⟨L, Nat.lt_succ_self L⟩ = v).card := by
      rw [Fintype.card_subtype]
    have hle2 := card_nbWalk_le_two_of_vertexTangleFree (prefixGraph g p) ℓ L u v htf hL
    omega
  · norm_num

/-! ### Part 2: Block decomposition, fixed-length skeletons, and Lemma 83 -/

/-- A step `m` starts a new block if it starts a `2(ℓ + 1)`-segment, is a `boundary` step, or has a
different `StepKind` from the preceding step `m - 1`. -/
def Linkage.isBlockStart {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1))) : Prop :=
  m.1 % (2 * (ℓ + 1)) = 0 ∨
  C.stepKind hk m = .boundary ∨
  (∃ hm : 0 < m.1, C.stepKind hk ⟨m.1 - 1, by omega⟩ ≠ C.stepKind hk m)

/-- Semantic characterization of `Linkage.isBlockStart`. -/
theorem Linkage.isBlockStart_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1))) :
    C.isBlockStart hk m ↔
      m.1 % (2 * (ℓ + 1)) = 0 ∨
      C.stepKind hk m = .boundary ∨
      (∃ hm : 0 < m.1, C.stepKind hk ⟨m.1 - 1, by omega⟩ ≠ C.stepKind hk m) := by rfl

/-- The number of block starts in `C` is at most `4k + 3b`, where `b = C.boundaryCount hk`. -/
theorem Linkage.card_isBlockStart_le {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hdiag : ∀ j i, A j i i = 0) (hk : 1 ≤ k) (C : Linkage A n k ℓ) :
    (@Finset.filter _ (fun m : Fin (4 * k * (ℓ + 1)) ↦ C.isBlockStart hk m)
      (Classical.decPred _) Finset.univ).card ≤
      4 * k + 3 * C.boundaryCount hk := by
  classical
  let M := 4 * k * (ℓ + 1)
  let segLen := 2 * (ℓ + 1)
  let S := Finset.univ.filter fun m : Fin M ↦ C.isBlockStart hk m
  let A₁ := Finset.univ.filter fun m : Fin M ↦ m.1 % segLen = 0
  let A₂ := Finset.univ.filter fun m : Fin M ↦ C.stepKind hk m = .boundary
  let A₃ := Finset.univ.filter fun m : Fin M ↦
    m.1 % segLen ≠ 0 ∧ ∃ hm : 0 < m.1, C.stepKind hk ⟨m.1 - 1, by omega⟩ = .boundary
  let A₄ := Finset.univ.filter fun m : Fin M ↦
    m.1 % segLen ≠ 0 ∧ C.stepKind hk m = .fresh ∧
    ∃ hm : 0 < m.1, C.stepKind hk ⟨m.1 - 1, by omega⟩ = .stale
  have hcov : S ⊆ A₁ ∪ (A₂ ∪ (A₃ ∪ A₄)) := by
    intro m hm
    have hms := (Finset.mem_filter.mp hm).2
    by_cases h1 : m.1 % segLen = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · by_cases h2 : C.stepKind hk m = .boundary
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      · have h3 : ∃ hm0 : 0 < m.1, C.stepKind hk ⟨m.1 - 1, by omega⟩ ≠ C.stepKind hk m :=
          hms.resolve_left h1 |>.resolve_left h2
        obtain ⟨hm0, hne⟩ := h3
        cases hprev : C.stepKind hk ⟨m.1 - 1, by omega⟩ with
        | boundary =>
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hm0, hprev⟩)))
        | fresh =>
            cases hcur : C.stepKind hk m with
            | fresh => exact absurd (hprev.trans hcur.symm) hne
            | boundary => exact absurd hcur h2
            | stale =>
                exfalso
                have hnb := C.fresh_not_followed_by_stale hdiag hk ⟨m.1 - 1, by omega⟩
                  (by dsimp; omega) (by dsimp; rwa [Nat.sub_add_cancel hm0]) hprev
                have hfin : (⟨m.1 - 1 + 1, by omega⟩ : Fin M) = m :=
                  Fin.ext (by dsimp; omega)
                rw [hfin] at hnb
                exact hnb hcur
        | stale =>
            cases hcur : C.stepKind hk m with
            | stale => exact absurd (hprev.trans hcur.symm) hne
            | boundary => exact absurd hcur h2
            | fresh =>
                exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hcur, hm0, hprev⟩)))
  have hA1 : A₁.card ≤ 2 * k := by
    have hinj : Set.InjOn (fun m : Fin M ↦ (⟨m.1 / segLen, by
        have hmul : m.1 < segLen * (2 * k) := by have := m.isLt; dsimp [M, segLen] at *; linarith
        exact Nat.div_lt_of_lt_mul hmul⟩ : Fin (2 * k))) (A₁ : Set (Fin M)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁.1 % segLen = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
      have h2 : m₂.1 % segLen = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
      have hdiv : m₁.1 / segLen = m₂.1 / segLen := congr_arg Fin.val heq
      have hd1 := Nat.div_add_mod m₁.1 segLen
      have hd2 := Nat.div_add_mod m₂.1 segLen
      exact Fin.ext (by rw [← hd1, ← hd2, h1, h2, hdiv])
    calc A₁.card = (A₁.image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_le_univ _
      _ = 2 * k := by simp
  have hA2 : A₂.card = C.boundaryCount hk := (C.boundaryCount_eq hk).symm
  have hA3 : A₃.card ≤ C.boundaryCount hk := by
    rw [← hA2]
    refine Finset.card_le_card_of_injOn (fun m : Fin M ↦ ⟨m.1 - 1, by omega⟩) ?_ ?_
    · intro m hm
      obtain ⟨_, _, hm0, hb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : 0 < m₁.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2.2.1
      have h2 : 0 < m₂.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2.2.1
      have hv := congr_arg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
  let StaleStarts := Finset.univ.filter fun m : Fin M ↦
    C.stepKind hk m = .stale ∧
    (m.1 % segLen = 0 ∨ ∃ hm : 0 < m.1, C.stepKind hk ⟨m.1 - 1, by omega⟩ = .boundary)
  have hStale_le : StaleStarts.card ≤ 2 * k + C.boundaryCount hk := by
    have hsub : StaleStarts ⊆ A₁ ∪ A₃ := by
      intro m hm
      obtain ⟨_, _, h1 | ⟨hm0, hb⟩⟩ := Finset.mem_filter.mp hm
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · by_cases hmod : m.1 % segLen = 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod, hm0, hb⟩)
    calc StaleStarts.card ≤ (A₁ ∪ A₃).card := Finset.card_le_card hsub
      _ ≤ A₁.card + A₃.card := Finset.card_union_le _ _
      _ ≤ 2 * k + C.boundaryCount hk := by omega
  have hA4 : A₄.card ≤ StaleStarts.card := by
    let runSet (m : Fin M) : Finset (Fin M) :=
      Finset.univ.filter fun j : Fin M ↦
        j.1 < m.1 ∧ ∀ t : Fin M, j.1 ≤ t.1 → t.1 < m.1 → C.stepKind hk t = .stale
    have hrun_ne : ∀ m ∈ A₄, (runSet m).Nonempty := by
      intro m hm
      obtain ⟨_, _, _, hm0, hst⟩ := Finset.mem_filter.mp hm
      refine ⟨⟨m.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
        fun t ht1 ht2 ↦ ?_⟩⟩
      have hteq : t = ⟨m.1 - 1, by omega⟩ := Fin.ext (by dsimp at ht1 ⊢; omega)
      rwa [hteq]
    let f (m : Fin M) : Fin M :=
      if h : m ∈ A₄ then (runSet m).min' (hrun_ne m h) else m
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro m hm
      have hm' : m ∈ A₄ := Finset.mem_coe.mp hm
      simp only [f, hm', ↓reduceDIte]
      set j₀ := (runSet m).min' (hrun_ne m hm')
      have hj₀_mem := (Finset.mem_filter.mp (Finset.min'_mem (runSet m) (hrun_ne m hm'))).2
      have hj₀_st : C.stepKind hk j₀ = .stale := hj₀_mem.2 j₀ le_rfl hj₀_mem.1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_st, ?_⟩)
      by_cases hmod : j₀.1 % segLen = 0
      · exact Or.inl hmod
      · right
        have hj₀_pos : 0 < j₀.1 := by
          by_contra h0; apply hmod; have hj0 : j₀.1 = 0 := by omega
          rw [hj0, Nat.zero_mod]
        refine ⟨hj₀_pos, ?_⟩
        let jpred : Fin M := ⟨j₀.1 - 1, by omega⟩
        have hnot_st : C.stepKind hk jpred ≠ .stale := by
          intro hst_p
          have hjp_in : jpred ∈ runSet m := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [jpred]; omega,
              fun t ht1 ht2 ↦ ?_⟩
            by_cases hteq : t.1 = j₀.1 - 1
            · exact (show t = jpred from Fin.ext hteq) ▸ hst_p
            · exact hj₀_mem.2 t (by dsimp [jpred] at ht1; omega) ht2
          have hle : j₀ ≤ jpred := Finset.min'_le (runSet m) jpred hjp_in
          have : j₀.1 ≤ j₀.1 - 1 := hle
          omega
        cases hpk : C.stepKind hk jpred with
        | stale => exact absurd hpk hnot_st
        | boundary => rfl
        | fresh =>
            exfalso
            have hnb := C.fresh_not_followed_by_stale hdiag hk jpred (by dsimp [jpred]; omega)
              (by dsimp [jpred]; rwa [Nat.sub_add_cancel hj₀_pos]) hpk
            have hfin : (⟨jpred.1 + 1, by dsimp [jpred]; omega⟩ : Fin M) = j₀ :=
              Fin.ext (by dsimp [jpred]; omega)
            rw [hfin] at hnb
            exact hnb hj₀_st
    · intro m₁ hm₁ m₂ hm₂ heq
      have hm₁' : m₁ ∈ A₄ := Finset.mem_coe.mp hm₁
      have hm₂' : m₂ ∈ A₄ := Finset.mem_coe.mp hm₂
      simp only [f, hm₁', hm₂', ↓reduceDIte] at heq
      have hj1 := (Finset.mem_filter.mp (Finset.min'_mem (runSet m₁) (hrun_ne m₁ hm₁'))).2
      have hj2 := (Finset.mem_filter.mp (Finset.min'_mem (runSet m₂) (hrun_ne m₂ hm₂'))).2
      have hf1 : C.stepKind hk m₁ = .fresh := (Finset.mem_filter.mp hm₁').2.2.1
      have hf2 : C.stepKind hk m₂ = .fresh := (Finset.mem_filter.mp hm₂').2.2.1
      by_contra hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · have hle : ((runSet m₂).min' (hrun_ne m₂ hm₂')).1 ≤ m₁.1 := by rw [← heq]; omega
        have hst := hj2.2 m₁ hle hlt
        rw [hf1] at hst; cases hst
      · have hle : ((runSet m₁).min' (hrun_ne m₁ hm₁')).1 ≤ m₂.1 := by rw [heq]; omega
        have hst := hj1.2 m₂ hle hgt
        rw [hf2] at hst; cases hst
  calc S.card ≤ (A₁ ∪ (A₂ ∪ (A₃ ∪ A₄))).card := Finset.card_le_card hcov
    _ ≤ A₁.card + (A₂ ∪ (A₃ ∪ A₄)).card := Finset.card_union_le _ _
    _ ≤ A₁.card + (A₂.card + (A₃ ∪ A₄).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ A₁.card + (A₂.card + (A₃.card + A₄.card)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
    _ ≤ 4 * k + 3 * C.boundaryCount hk := by omega

/-- Descriptor of one block in a linkage skeleton:
`(startPos, kind, targetFirstVisitIdx, staleBit)`. -/
abbrev BlockDesc (M : ℕ) := Fin (M + 1) × StepKind × Fin (M + 1) × Fin 2

/-- Fixed-length skeleton encoding `(initVar, numBlocks, blockDescs)` of a canonical linkage. -/
abbrev LinkageSkeleton (r M Bmax : ℕ) :=
  Fin r × Fin (Bmax + 1) × (Fin Bmax → BlockDesc M)

/-- Block boundary position `j` decoded from a linkage skeleton `S`. -/
def skelPos {r M Bmax : ℕ} (S : LinkageSkeleton r M Bmax) (j : ℕ) : ℕ :=
  if h : j < S.2.1.1 then ((S.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).1).1 else M

/-- Evaluation of `skelPos`. -/
theorem skelPos_eq {r M Bmax : ℕ} (S : LinkageSkeleton r M Bmax) (j : ℕ) :
    skelPos S j =
      if h : j < S.2.1.1 then ((S.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).1).1 else M := by rfl

/-- Cardinality upper bound for fixed-length linkage skeletons. -/
theorem card_linkageSkeleton_le (r M Bmax : ℕ) :
    Fintype.card (LinkageSkeleton r M Bmax) ≤ r * (12 * (M + 1) ^ 2) ^ Bmax := by
  have h2 : Bmax + 1 ≤ 2 ^ Bmax := by
    induction Bmax with
    | zero => norm_num
    | succ m ih =>
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [pow_succ]; omega
  have hdesc : Fintype.card (BlockDesc M) = 6 * (M + 1) ^ 2 := by
    have hsk : Fintype.card StepKind = 3 := rfl
    simp only [Fintype.card_prod, Fintype.card_fin, hsk]
    ring
  have h1 : Fintype.card (LinkageSkeleton r M Bmax) =
      r * (Bmax + 1) * (6 * (M + 1) ^ 2) ^ Bmax := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hdesc]
    ring
  rw [h1]
  calc r * (Bmax + 1) * (6 * (M + 1) ^ 2) ^ Bmax
      ≤ r * 2 ^ Bmax * (6 * (M + 1) ^ 2) ^ Bmax := by gcongr
    _ = r * (2 * (6 * (M + 1) ^ 2)) ^ Bmax := by rw [mul_assoc, ← mul_pow]
    _ = r * (12 * (M + 1) ^ 2) ^ Bmax := by ring

/-- Extract a length-`L` nonbacktracking walk in `prefixGraph (C.walkVert hk) p` from a stale block
`[p, p + L)` contained in a single `2(ℓ + 1)`-segment of `C`. -/
def staleSubwalk {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hdiag : ∀ j i, A j i i = 0) (hk : 1 ≤ k) (C : Linkage A n k ℓ)
    (p L : ℕ) (hpL : p + L ≤ 4 * k * (ℓ + 1))
    (hsame : ∀ t : ℕ, t < L → (p + t) / (2 * (ℓ + 1)) = p / (2 * (ℓ + 1)))
    (hstale : ∀ t : ℕ, (ht : t < L) → C.stepKind hk ⟨p + t, by omega⟩ = .stale) :
    NBWalk (prefixGraph (C.walkVert hk) p) L := by
  -- By induction on `t`, `visitedEdgesBefore (p + t) = visitedEdgesBefore p` for all `t ≤ L`!
  have hvis_eq : ∀ t : ℕ, t ≤ L → C.visitedEdgesBefore (p + t) = C.visitedEdgesBefore p := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have hstep := C.visitedEdgesBefore_step ⟨p + t, by omega⟩
        have hst := (C.stepKind_eq_stale_iff hk ⟨p + t, by omega⟩).mp (hstale t (by omega))
        dsimp only at hstep hst
        have hadd : p + (t + 1) = p + t + 1 := by omega
        rw [hadd, hstep, Finset.insert_eq_of_mem hst, ih (by omega)]
  refine
    { vert := fun i ↦ C.walkVert hk ⟨p + i.1, by omega⟩
      adj := fun t ↦ ?_
      noBacktrack := fun t ↦ ?_ }
  · have hst := (C.stepKind_eq_stale_iff hk ⟨p + t.1, by omega⟩).mp (hstale t.1 t.isLt)
    dsimp only at hst
    rw [hvis_eq t.1 t.isLt.le] at hst
    obtain ⟨j, hj, hjeq⟩ := (C.mem_visitedEdgesBefore_iff p _).mp hst
    have hep_t := C.walkVert_step_endpoints hk ⟨p + t.1, by omega⟩
    have hep_j := C.walkVert_step_endpoints hk j
    rw [hjeq] at hep_j
    have hne : C.walkVert hk ⟨p + t.castSucc.1, by omega⟩ ≠
        C.walkVert hk ⟨p + t.succ.1, by omega⟩ := by
      have hc : (⟨p + t.castSucc.1, by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
          (⟨p + t.1, by omega⟩ : Fin (4 * k * (ℓ + 1))).castSucc := Fin.ext rfl
      have hs : (⟨p + t.succ.1, by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
          (⟨p + t.1, by omega⟩ : Fin (4 * k * (ℓ + 1))).succ := Fin.ext (by dsimp; omega)
      rw [hc, hs]
      rcases hep_t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
    refine ⟨hne, j, hj, ?_⟩
    have hc : (⟨p + t.castSucc.1, by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
        (⟨p + t.1, by omega⟩ : Fin (4 * k * (ℓ + 1))).castSucc := Fin.ext rfl
    have hs : (⟨p + t.succ.1, by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
        (⟨p + t.1, by omega⟩ : Fin (4 * k * (ℓ + 1))).succ := Fin.ext (by dsimp; omega)
    rw [hc, hs]
    rcases hep_t with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;> rcases hep_j with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;>
      rw [ht1, ht2, hj1, hj2] <;> exact Sym2.eq_swap
  · have hseg_pos : 0 < 2 * (ℓ + 1) := by omega
    have hdiv1 := hsame t.1 (by omega)
    have hdiv2 := hsame (t.1 + 1) (by omega)
    let s : Fin (2 * k) := ⟨(p + t.1) / (2 * (ℓ + 1)), by
      have hpt : p + t.1 < 4 * k * (ℓ + 1) := by have := t.isLt; omega
      have hmul : p + t.1 < 2 * (ℓ + 1) * (2 * k) := by linarith
      exact Nat.div_lt_of_lt_mul hmul⟩
    let u := (p + t.1) % (2 * (ℓ + 1))
    have hu : u + 2 ≤ 2 * (ℓ + 1) := by
      have hmod := Nat.mod_lt (p + t.1) hseg_pos
      have hne_end : u + 1 ≠ 2 * (ℓ + 1) := by
        intro heq
        have hdm := Nat.div_add_mod (p + t.1) (2 * (ℓ + 1))
        have hm1 : p + (t.1 + 1) = (2 * (ℓ + 1)) * ((p + t.1) / (2 * (ℓ + 1)) + 1) := by
          dsimp [u] at heq; linarith
        have hd1 : (p + (t.1 + 1)) / (2 * (ℓ + 1)) = (p + t.1) / (2 * (ℓ + 1)) + 1 := by
          rw [hm1, Nat.mul_div_right _ hseg_pos]
        omega
      omega
    have hnb := C.walkVert_seg_nb hdiag hk s u hu
    have hdm := Nat.div_add_mod (p + t.1) (2 * (ℓ + 1))
    have h0 : (⟨s.1 * (2 * (ℓ + 1)) + u, by have := s.isLt; nlinarith⟩ :
        Fin (4 * k * (ℓ + 1) + 1)) = ⟨p + t.1, by omega⟩ :=
      Fin.ext (by dsimp [s, u]; linarith)
    have h2 : (⟨s.1 * (2 * (ℓ + 1)) + (u + 2), by have := s.isLt; nlinarith⟩ :
        Fin (4 * k * (ℓ + 1) + 1)) = ⟨p + (t.1 + 2), by omega⟩ :=
      Fin.ext (by dsimp [s, u]; linarith)
    rw [h0, h2] at hnb
    exact hnb

/-- Vertex evaluation of `staleSubwalk`. -/
theorem staleSubwalk_vert {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hdiag : ∀ j i, A j i i = 0) (hk : 1 ≤ k) (C : Linkage A n k ℓ)
    (p L : ℕ) (hpL : p + L ≤ 4 * k * (ℓ + 1))
    (hsame : ∀ t : ℕ, t < L → (p + t) / (2 * (ℓ + 1)) = p / (2 * (ℓ + 1)))
    (hstale : ∀ t : ℕ, (ht : t < L) → C.stepKind hk ⟨p + t, by omega⟩ = .stale)
    (i : Fin (L + 1)) :
    (staleSubwalk hdiag hk C p L hpL hsame hstale).vert i = C.walkVert hk ⟨p + i.1, by omega⟩ := by
  unfold staleSubwalk; rfl

/-- Base-coordinate sequence of a single-segment block `[p, p + L)` of `C` is a valid
`IsBaseNBWalk A L (baseCoord (C.walkVert hk ⟨p, _⟩))`. -/
theorem isBaseNBWalk_block {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hk : 1 ≤ k) (C : Linkage A n k ℓ) (p L : ℕ) (hpL : p + L ≤ 4 * k * (ℓ + 1))
    (hsame : ∀ t : ℕ, t < L → (p + t) / (2 * (ℓ + 1)) = p / (2 * (ℓ + 1))) :
    IsBaseNBWalk A L (baseCoord (C.walkVert hk ⟨p, by omega⟩))
      (fun t : Fin (L + 1) ↦ baseCoord (C.walkVert hk ⟨p + t.1, by omega⟩)) := by
  have hseg_pos : 0 < 2 * (ℓ + 1) := by omega
  rw [isBaseNBWalk_iff]
  refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hep := C.walkVert_step_endpoints hk ⟨p + t.1, by omega⟩
    have hc : (⟨p + t.castSucc.1, by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
        (⟨p + t.1, by omega⟩ : Fin (4 * k * (ℓ + 1))).castSucc := Fin.ext rfl
    have hs : (⟨p + t.succ.1, by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
        (⟨p + t.1, by omega⟩ : Fin (4 * k * (ℓ + 1))).succ := Fin.ext (by dsimp; omega)
    rw [hc, hs]
    rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [baseCoord_inl, baseCoord_inr]
  · have hdiv1 := hsame t.1 (by omega)
    have hdiv2 := hsame (t.1 + 1) (by omega)
    let s : Fin (2 * k) := ⟨(p + t.1) / (2 * (ℓ + 1)), by
      have hpt : p + t.1 < 4 * k * (ℓ + 1) := by have := t.isLt; omega
      have hmul : p + t.1 < 2 * (ℓ + 1) * (2 * k) := by linarith
      exact Nat.div_lt_of_lt_mul hmul⟩
    let u := (p + t.1) % (2 * (ℓ + 1))
    have hu : u + 2 ≤ 2 * (ℓ + 1) := by
      have hmod := Nat.mod_lt (p + t.1) hseg_pos
      have hne_end : u + 1 ≠ 2 * (ℓ + 1) := by
        intro heq
        have hdm := Nat.div_add_mod (p + t.1) (2 * (ℓ + 1))
        have hm1 : p + (t.1 + 1) = (2 * (ℓ + 1)) * ((p + t.1) / (2 * (ℓ + 1)) + 1) := by
          dsimp [u] at heq; linarith
        have hd1 : (p + (t.1 + 1)) / (2 * (ℓ + 1)) = (p + t.1) / (2 * (ℓ + 1)) + 1 := by
          rw [hm1, Nat.mul_div_right _ hseg_pos]
        omega
      omega
    have hdm := Nat.div_add_mod (p + t.1) (2 * (ℓ + 1))
    have h0 : (⟨p + t.1, by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
        ⟨s.1 * (2 * (ℓ + 1)) + u, by have := s.isLt; nlinarith⟩ :=
      Fin.ext (by dsimp [s, u]; linarith)
    have h1 : (⟨p + (t.1 + 1), by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
        ⟨s.1 * (2 * (ℓ + 1)) + (u + 1), by have := s.isLt; nlinarith⟩ :=
      Fin.ext (by dsimp [s, u]; linarith)
    have h2 : (⟨p + (t.1 + 2), by omega⟩ : Fin (4 * k * (ℓ + 1) + 1)) =
        ⟨s.1 * (2 * (ℓ + 1)) + (u + 2), by have := s.isLt; nlinarith⟩ :=
      Fin.ext (by dsimp [s, u]; linarith)
    dsimp only
    rw [h0, h1, h2, C.walkVert_seg hk s u (by omega), C.walkVert_seg hk s (u + 1) (by omega),
      C.walkVert_seg hk s (u + 2) hu]
    by_cases hev : u % 2 = 0
    · have hodd : (u + 1) % 2 ≠ 0 := by omega
      have hev2 : (u + 2) % 2 = 0 := by omega
      simp only [hev, hodd, hev2, ↓reduceDIte, baseCoord_inl, baseCoord_inr]
      have hnz := C.atom_adj s ⟨u / 2, by omega⟩
      have hcast : (⟨u / 2, by omega⟩ : Fin (ℓ + 1)).castSucc = ⟨u / 2, by omega⟩ := rfl
      have hsucc : (⟨u / 2, by omega⟩ : Fin (ℓ + 1)).succ = ⟨(u + 2) / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hmid : (⟨(u + 1) / 2, by omega⟩ : Fin (ℓ + 1)) = ⟨u / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hmid, ← hcast, ← hsucc]
      exact hnz
    · have hev1 : (u + 1) % 2 = 0 := by omega
      have hodd2 : (u + 2) % 2 ≠ 0 := by omega
      simp only [hev, hev1, hodd2, ↓reduceDIte, baseCoord_inl, baseCoord_inr]
      have hnb := C.nb_var s ⟨u / 2, by omega⟩
      have hcast : (⟨u / 2, by omega⟩ : Fin ℓ).castSucc = ⟨u / 2, by omega⟩ := rfl
      have hsucc : (⟨u / 2, by omega⟩ : Fin ℓ).succ = ⟨(u + 2) / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hcast, ← hsucc]
      exact hnb


end Papers.lipics_stacs_2020_50
