module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.AlonHooryLinial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tangle-Free Graphs, Short-Cycle Packing, and Unicyclic Walk Bounds

Graph-theoretic machinery for Section F (Definitions 63, Lemma 77, and Lemma 83 stale blocks) of
Mohanty–O'Donnell–Paredes (STACS 2020):

* `IsVertexTangleFree` and `IsTangleFree` (Definition 63): every vertex's distance-`4ℓ` ball
  induces a subgraph containing at most one cycle.
* `exists_deleteEdges_no_short_cycles_of_tangleFree` & `card_degree_ge_three_of_tangleFree`:
  short-cycle packing and the degree-`≥ 3` vertex bound of Lemma 77.
* `IsAtMostUnicyclic` & `card_nbWalk_le_two_of_unicyclic`: in any graph with at most one cycle,
  there are at most 2 nonbacktracking walks of a given length `L` between any two vertices
  (Lemma 83 stale-block multiplicity bound `M ≤ 2`).
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators
open SimpleGraph

/-! ### Tangle-free graphs and short-cycle packing (Definition 63 & Lemma 77) -/

/-- A vertex `v` is `ℓ`-tangle-free in `G` if the subgraph induced on the distance-`4ℓ` closed
ball around `v` contains at most one cycle (any two cycles inside the `4ℓ`-ball share the same
edge set). (Definition 63) -/
def IsVertexTangleFree {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (v : V) : Prop :=
  let ball : Set V := { u : V | G.Reachable v u ∧ G.dist v u ≤ 4 * ℓ }
  ∀ (u₁ u₂ : ball) (p₁ : (G.induce ball).Walk u₁ u₁) (p₂ : (G.induce ball).Walk u₂ u₂),
    p₁.IsCycle → p₂.IsCycle →
    ∀ e : Sym2 V, e ∈ p₁.edges.map (Sym2.map Subtype.val) ↔
      e ∈ p₂.edges.map (Sym2.map Subtype.val)

/-- A graph `G` is `ℓ`-tangle-free if every vertex of `G` is `ℓ`-tangle-free. -/
def IsTangleFree {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∀ v : V, IsVertexTangleFree G ℓ v

/-- Unfolding characterization of `IsVertexTangleFree`. -/
theorem isVertexTangleFree_iff {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (v : V) :
    IsVertexTangleFree G ℓ v ↔
      let ball : Set V := { u : V | G.Reachable v u ∧ G.dist v u ≤ 4 * ℓ }
      ∀ (u₁ u₂ : ball) (p₁ : (G.induce ball).Walk u₁ u₁) (p₂ : (G.induce ball).Walk u₂ u₂),
        p₁.IsCycle → p₂.IsCycle →
        ∀ e : Sym2 V, e ∈ p₁.edges.map (Sym2.map Subtype.val) ↔
          e ∈ p₂.edges.map (Sym2.map Subtype.val) :=
  Iff.rfl

/-- Unfolding characterization of `IsTangleFree`. -/
theorem isTangleFree_iff {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) :
    IsTangleFree G ℓ ↔ ∀ v : V, IsVertexTangleFree G ℓ v :=
  Iff.rfl

/-- Triangle inequality for `SimpleGraph.dist` between reachable vertices. -/
private theorem dist_triangle_of_reachable {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  calc G.dist u w ≤ (p.append q).length := G.dist_le _
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = G.dist u v + G.dist v w := by rw [hp, hq]

/-- Packing bound: in a connected graph `G`, any set `S` of vertices at pairwise distance `> 2ℓ`
has cardinality at most `|V| / (ℓ + 1) + 1`. -/
private theorem card_le_div_of_pairwise_dist_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {ℓ : ℕ} {S : Finset V}
    (hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 2 * ℓ < G.dist v w) :
    S.card ≤ Fintype.card V / (ℓ + 1) + 1 := by
  classical
  by_cases hS2 : S.card ≤ 1
  · exact hS2.trans (Nat.le_add_left 1 _)
  · have hdisj : (S : Set V).PairwiseDisjoint
        (fun v ↦ Finset.univ.filter fun x : V ↦ G.dist v x ≤ ℓ) := by
      intro v hv w hw hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxv hxw
      have h1 : G.dist v x ≤ ℓ := (Finset.mem_filter.mp hxv).2
      have h2 : G.dist w x ≤ ℓ := (Finset.mem_filter.mp hxw).2
      have htri : G.dist v w ≤ G.dist v x + G.dist x w :=
        dist_triangle_of_reachable (hconn v x) (hconn x w)
      rw [G.dist_comm (u := x) (v := w)] at htri
      have hgt := hsep v hv w hw hne
      omega
    have hball_ge : ∀ v ∈ S, ℓ + 1 ≤ (Finset.univ.filter fun x : V ↦ G.dist v x ≤ ℓ).card := by
      intro v hv
      obtain ⟨w, hw, hne⟩ : ∃ w ∈ S, v ≠ w := by
        have hcard_er : 0 < (S.erase v).card := by
          rw [Finset.card_erase_of_mem hv]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_er
        exact ⟨w, Finset.mem_of_mem_erase hw, (Finset.mem_erase.mp hw).1.symm⟩
      have hgt := hsep v hv w hw hne
      obtain ⟨p, hplen⟩ := (hconn v w).exists_walk_length_eq_dist
      have hdist_vert : ∀ j : Fin (ℓ + 1), G.dist v (p.getVert j.1) = j.1 := by
        intro j
        have hjle : j.1 ≤ p.length := by omega
        have hle1 : G.dist v (p.getVert j.1) ≤ j.1 := by
          have htake_len : (p.take j.1).length = j.1 := by
            rw [SimpleGraph.Walk.take_length]; exact Nat.min_eq_left hjle
          exact (G.dist_le (p.take j.1)).trans htake_len.le
        have hle2 : G.dist (p.getVert j.1) w ≤ p.length - j.1 := by
          calc G.dist (p.getVert j.1) w ≤ (p.drop j.1).length := G.dist_le _
            _ = p.length - j.1 := SimpleGraph.Walk.drop_length p j.1
        have htri : G.dist v w ≤ G.dist v (p.getVert j.1) + G.dist (p.getVert j.1) w :=
          dist_triangle_of_reachable (hconn v _) (hconn _ w)
        omega
      have hinj : Function.Injective (fun j : Fin (ℓ + 1) ↦ p.getVert j.1) := by
        intro j₁ j₂ heq
        dsimp only at heq
        exact Fin.ext (by rw [← hdist_vert j₁, ← hdist_vert j₂, heq])
      have hsub : (Finset.univ.image fun j : Fin (ℓ + 1) ↦ p.getVert j.1) ⊆
          Finset.univ.filter fun x : V ↦ G.dist v x ≤ ℓ := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hdist_vert j]; omega
      calc ℓ + 1 = (Finset.univ : Finset (Fin (ℓ + 1))).card := by simp
        _ = (Finset.univ.image fun j : Fin (ℓ + 1) ↦ p.getVert j.1).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter fun x : V ↦ G.dist v x ≤ ℓ).card := Finset.card_le_card hsub
    have hsum_le : S.card * (ℓ + 1) ≤ Fintype.card V := by
      calc S.card * (ℓ + 1) = ∑ _ ∈ S, (ℓ + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ S, (Finset.univ.filter fun x : V ↦ G.dist v x ≤ ℓ).card :=
            Finset.sum_le_sum hball_ge
        _ = (S.biUnion fun v ↦ Finset.univ.filter fun x : V ↦ G.dist v x ≤ ℓ).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    have hdiv : S.card ≤ Fintype.card V / (ℓ + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos ℓ)).mpr hsum_le
    omega

/-- In a connected `ℓ`-tangle-free graph `G`, there exists a set `D` of at most
`|V| / (ℓ + 1) + 1` edges such that `G.deleteEdges D` has no cycle of length `≤ ℓ`. -/
theorem exists_deleteEdges_no_short_cycles_of_tangleFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {ℓ : ℕ}
    (htf : IsTangleFree G ℓ) :
    ∃ D : Finset (Sym2 V), D.card ≤ Fintype.card V / (ℓ + 1) + 1 ∧
      ¬ HasShortCycle (G.deleteEdges (D : Set (Sym2 V))) ℓ := by
  classical
  suffices hgreedy : ∀ (k : ℕ) (D : Finset (Sym2 V)) (S : Finset V),
      D.card = S.card →
      (∀ v ∈ S, ∃ (p : G.Walk v v), p.IsCycle ∧ p.length ≤ ℓ ∧ ∃ e ∈ p.edges, e ∈ D) →
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w → 2 * ℓ < G.dist v w) →
      Fintype.card (Sym2 V) - D.card ≤ k →
      ∃ D' : Finset (Sym2 V), D'.card ≤ Fintype.card V / (ℓ + 1) + 1 ∧
        ¬ HasShortCycle (G.deleteEdges (D' : Set (Sym2 V))) ℓ by
    exact hgreedy (Fintype.card (Sym2 V)) ∅ ∅ rfl (by simp) (by simp) (by simp)
  intro k
  induction k with
  | zero =>
      intro D S hcard _ hsep hk
      have hD_le : D.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ D
      have hD_univ : D = Finset.univ := Finset.eq_univ_of_card D (by omega)
      have hcard_S := card_le_div_of_pairwise_dist_gt G hconn hsep
      refine ⟨D, by omega, ?_⟩
      intro hshort
      obtain ⟨u, p, hcyc, _⟩ := hasShortCycle_iff.mp hshort
      have hne := hcyc.ne_nil
      cases p with
      | nil => exact hne rfl
      | @cons _ u' _ hadj _ =>
          have hmem : s(u, u') ∈ (D : Set (Sym2 V)) := by simp [hD_univ]
          exact hadj.2 ⟨hmem, hadj.1.ne⟩
  | succ k ih =>
      intro D S hcard hS hsep hk
      by_cases hshort : HasShortCycle (G.deleteEdges (D : Set (Sym2 V))) ℓ
      · obtain ⟨v, p, hcyc, hlen⟩ := hasShortCycle_iff.mp hshort
        have hp_ne : p ≠ SimpleGraph.Walk.nil := hcyc.ne_nil
        obtain ⟨e, he_mem⟩ : ∃ e, e ∈ p.edges := by
          cases p with
          | nil => exact absurd rfl hp_ne
          | cons _ _ => exact ⟨_, List.mem_cons_self⟩
        have he_notD : e ∉ D := by
          have hsub : e ∈ (G.deleteEdges (D : Set (Sym2 V))).edgeSet :=
            p.edges_subset_edgeSet he_mem
          rw [SimpleGraph.edgeSet_deleteEdges] at hsub
          exact hsub.2
        let hom : G.deleteEdges (D : Set (Sym2 V)) →g G :=
          SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)
        let pG : G.Walk v v := p.map hom
        have hpG_cyc : pG.IsCycle := hcyc.map Function.injective_id
        have hpG_len : pG.length ≤ ℓ := by simpa [pG] using hlen
        have hpG_edges : pG.edges = p.edges := by simp [pG, hom]
        have hv_sep : ∀ w ∈ S, 2 * ℓ < G.dist w v := by
          intro w hw
          by_contra hle
          push Not at hle
          obtain ⟨q, hq_cyc, hq_len, e_w, hew_edges, hew_D⟩ := hS w hw
          let ball : Set V := { x : V | G.Reachable w x ∧ G.dist w x ≤ 4 * ℓ }
          have hq_ball : ∀ x ∈ q.support, x ∈ ball := by
            intro x hx
            refine ⟨hconn w x, ?_⟩
            have hdx : G.dist w x ≤ q.length :=
              (G.dist_le (q.takeUntil x hx)).trans
                (SimpleGraph.Walk.length_takeUntil_le_length q hx)
            omega
          have hp_ball : ∀ x ∈ pG.support, x ∈ ball := by
            intro x hx
            refine ⟨hconn w x, ?_⟩
            have hdvx : G.dist v x ≤ pG.length :=
              (G.dist_le (pG.takeUntil x hx)).trans
                (SimpleGraph.Walk.length_takeUntil_le_length pG hx)
            have htri : G.dist w x ≤ G.dist w v + G.dist v x :=
              dist_triangle_of_reachable (hconn w v) (hconn v x)
            omega
          let q' := q.induce ball hq_ball
          let p' := pG.induce ball hp_ball
          have hq_map_walk : q'.map (SimpleGraph.Embedding.induce ball).toHom = q :=
            SimpleGraph.Walk.map_induce q hq_ball
          have hp_map_walk : p'.map (SimpleGraph.Embedding.induce ball).toHom = pG :=
            SimpleGraph.Walk.map_induce pG hp_ball
          have hq'_cyc : q'.IsCycle := SimpleGraph.Walk.isCycle_induce.mpr hq_cyc
          have hp'_cyc : p'.IsCycle := SimpleGraph.Walk.isCycle_induce.mpr hpG_cyc
          have heq_edges := htf w _ _ q' p' hq'_cyc hp'_cyc e_w
          have hq_map : q'.edges.map (Sym2.map Subtype.val) = q.edges := by
            have h := congr_arg SimpleGraph.Walk.edges hq_map_walk
            rw [SimpleGraph.Walk.edges_map] at h
            exact h
          have hp_map : p'.edges.map (Sym2.map Subtype.val) = pG.edges := by
            have h := congr_arg SimpleGraph.Walk.edges hp_map_walk
            rw [SimpleGraph.Walk.edges_map] at h
            exact h
          rw [hq_map, hp_map, hpG_edges] at heq_edges
          have hew_in_p : e_w ∈ p.edges := heq_edges.mp hew_edges
          have hsub : e_w ∈ (G.deleteEdges (D : Set (Sym2 V))).edgeSet :=
            p.edges_subset_edgeSet hew_in_p
          rw [SimpleGraph.edgeSet_deleteEdges] at hsub
          exact hsub.2 hew_D
        have hv_notS : v ∉ S := by
          intro hmem
          have := hv_sep v hmem
          simp at this
        let D1 := insert e D
        let S1 := insert v S
        have hD1_card : D1.card = D.card + 1 := Finset.card_insert_of_notMem he_notD
        have hS1_card : S1.card = S.card + 1 := Finset.card_insert_of_notMem hv_notS
        refine ih D1 S1 (by omega) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact ⟨pG, hpG_cyc, hpG_len, e, hpG_edges.symm ▸ he_mem, Finset.mem_insert_self e D⟩
          · obtain ⟨q, hqc, hql, e', he'q, he'D⟩ := hS x hxS
            exact ⟨q, hqc, hql, e', he'q, Finset.mem_insert_of_mem he'D⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxS <;>
            rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact absurd rfl hxy
          · rw [G.dist_comm]; exact hv_sep y hyS
          · exact hv_sep x hxS
          · exact hsep x hxS y hyS hxy
        · have hD1_le : D1.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ D1
          omega
      · have hcard_S := card_le_div_of_pairwise_dist_gt G hconn hsep
        exact ⟨D, by omega, hshort⟩

/-- **Lemma 77 (Graph-theoretic degree-`≥ 3` bound)**: In a connected `ℓ`-tangle-free graph `G`
on `w = |V|` vertices with `ℓ ≥ 4` and `log w ≤ (ℓ / 2 - 1) / 2`, the number `w₃₊` of vertices
of degree `≥ 3` satisfies
`w₃₊ ≤ w₁ + 2 (w / (ℓ + 1) + 1) + 2 w log w / (ℓ / 2 - 1)`. -/
theorem card_degree_ge_three_of_tangleFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (htf : IsTangleFree G ℓ)
    (hlog : Real.log (Fintype.card V : ℝ) ≤ (((ℓ / 2) - 1 : ℕ) : ℝ) / 2) :
    ((Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).card : ℝ) ≤
      ((Finset.univ.filter fun v : V ↦ G.degree v ≤ 1).card : ℝ) +
        2 * ((Fintype.card V / (ℓ + 1) + 1 : ℕ) : ℝ) +
        2 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (((ℓ / 2) - 1 : ℕ) : ℝ) := by
  classical
  by_cases hV1 : Fintype.card V ≤ 1
  · have hdeg0 : (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      have := G.degree_lt_card_verts v
      omega
    rw [hdeg0, Finset.card_empty, Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) := by
      by_cases h0 : Fintype.card V = 0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast (show 1 ≤ Fintype.card V by omega)
        exact Real.log_nonneg h1
    positivity
  obtain ⟨D, hDcard, hD_girth⟩ := exists_deleteEdges_no_short_cycles_of_tangleFree G hconn htf
  let G' := G.deleteEdges (D : Set (Sym2 V))
  have hG'_girth : ¬ HasShortCycle G' (2 * (ℓ / 2)) := by
    intro hshort
    obtain ⟨u, p, hcyc, hlen⟩ := hasShortCycle_iff.mp hshort
    exact hD_girth (hasShortCycle_iff.mpr ⟨u, p, hcyc, hlen.trans (by omega)⟩)
  have hsumG' := sum_degree_le_of_no_short_cycles G' (by omega) hG'_girth hlog
  have hsum_diff : ∑ v : V, (G.degree v : ℝ) ≤ ∑ v : V, (G'.degree v : ℝ) + 2 * (D.card : ℝ) := by
    have hnat : ∑ v : V, G.degree v ≤ ∑ v : V, G'.degree v + 2 * D.card := by
      have h1 := G.sum_degrees_eq_twice_card_edges
      have h2 := G'.sum_degrees_eq_twice_card_edges
      rw [h1, h2]
      have hedge : G.edgeFinset.card ≤ G'.edgeFinset.card + D.card := by
        have hsub : G.edgeFinset ⊆ G'.edgeFinset ∪ D := by
          intro e he
          by_cases heD : e ∈ D
          · exact Finset.mem_union_right _ heD
          · refine Finset.mem_union_left _ ?_
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            rw [SimpleGraph.edgeSet_deleteEdges]
            exact ⟨he, heD⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    exact_mod_cast hnat
  have hdeg_lb : 2 * (Fintype.card V : ℝ) -
      ((Finset.univ.filter fun v : V ↦ G.degree v ≤ 1).card : ℝ) +
      ((Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).card : ℝ) ≤
      ∑ v : V, (G.degree v : ℝ) := by
    have hpt : ∀ v : V,
        (2 : ℝ) - (if G.degree v ≤ 1 then 1 else 0) + (if 3 ≤ G.degree v then 1 else 0) ≤
        (G.degree v : ℝ) := by
      intro v
      have hdeg_pos : 1 ≤ G.degree v := by
        obtain ⟨w, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
        obtain ⟨p⟩ := hconn v w
        cases p with
        | nil => exact absurd rfl hne
        | cons hadj _ =>
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
      by_cases h1 : G.degree v ≤ 1
      · have h3 : ¬ 3 ≤ G.degree v := by omega
        simp only [h1, h3, ite_true, ite_false]
        have : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdeg_pos
        linarith
      · by_cases h3 : 3 ≤ G.degree v
        · simp only [h1, h3, ite_true, ite_false]
          have : (3 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast h3
          linarith
        · simp only [h1, h3, ite_false]
          have : (2 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast (show 2 ≤ G.degree v by omega)
          linarith
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hpt v
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.sum_boole] at this
    linarith
  have hD_cast : (D.card : ℝ) ≤ ((Fintype.card V / (ℓ + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hDcard
  linarith

/-! ### Unicyclic nonbacktracking walk bound (`M ≤ 2` for Lemma 83 stale blocks) -/

/-- A graph `H` is at most unicyclic if deleting some single edge leaves an acyclic graph. -/
def IsAtMostUnicyclic {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ e : Sym2 V, (H.deleteEdges {e}).IsAcyclic

/-- Semantic characterization of `IsAtMostUnicyclic`. -/
theorem isAtMostUnicyclic_iff {V : Type*} (H : SimpleGraph V) :
    IsAtMostUnicyclic H ↔ ∃ e : Sym2 V, (H.deleteEdges {e}).IsAcyclic :=
  Iff.rfl

/-- **Unicyclic walk bound (Lemma 83 stale-block step)**: In any graph `H` with at most one cycle
(`H.deleteEdges {e₀}` acyclic for some `e₀`), for every pair of vertices `x, y` and every length
`L : ℕ`, there are at most **2** nonbacktracking walks of length `L` from `x` to `y`. -/
theorem card_nbWalk_le_two_of_unicyclic {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (huni : IsAtMostUnicyclic H)
    (x y : V) (L : ℕ) :
    (Finset.univ.filter fun w : NBWalk H L ↦
      w.vert 0 = x ∧ w.vert ⟨L, Nat.lt_succ_self L⟩ = y).card ≤ 2 := by
  classical
  obtain ⟨e₀, hF_acyc⟩ := huni
  obtain ⟨a, b, rfl⟩ : ∃ a b, s(a, b) = e₀ := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e₀
  let F : SimpleGraph V := H.deleteEdges {s(a, b)}
  let usesEdge (w : NBWalk H L) (s : Fin L) : Prop :=
    s(w.vert s.castSucc, w.vert s.succ) = s(a, b)
  let isFwd (w : NBWalk H L) (s : Fin L) : Prop :=
    w.vert s.castSucc = a ∧ w.vert s.succ = b
  let isBwd (w : NBWalk H L) (s : Fin L) : Prop :=
    w.vert s.castSucc = b ∧ w.vert s.succ = a
  let liftF : ∀ (w : NBWalk H L) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L),
      (∀ (s : ℕ) (hs1 : i ≤ s) (hs2 : s < j),
        s(w.vert ⟨s, by omega⟩, w.vert ⟨s + 1, by omega⟩) ≠ s(a, b)) →
      NBWalk F (j - i) := fun w i j hij hj havoid ↦
    { vert := fun r ↦ w.vert ⟨i + r.1, by omega⟩
      adj := fun s ↦ by
        refine ⟨w.adj ⟨i + s.1, by omega⟩, fun hmem ↦ ?_⟩
        exact havoid (i + s.1) (by omega) (by omega) (Set.mem_singleton_iff.mp hmem.1)
      noBacktrack := fun s ↦ w.noBacktrack_nat (i + s.1) (by omega) }
  have hsame_dir : ∀ (w : NBWalk H L) (s₁ s₂ : Fin L),
      usesEdge w s₁ → usesEdge w s₂ →
      (isFwd w s₁ ∧ isFwd w s₂) ∨ (isBwd w s₁ ∧ isBwd w s₂) := by
    intro w
    have hconsec : ∀ (s₁ s₂ : Fin L), s₁.1 < s₂.1 → usesEdge w s₁ → usesEdge w s₂ →
        (∀ s : Fin L, s₁.1 < s.1 → s.1 < s₂.1 → ¬ usesEdge w s) →
        (isFwd w s₁ ∧ isFwd w s₂) ∨ (isBwd w s₁ ∧ isBwd w s₂) := by
      intro s₁ s₂ hlt h1 h2 hmid
      have h1' := Sym2.eq_iff.mp h1
      have h2' := Sym2.eq_iff.mp h2
      rcases h1' with ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;> rcases h2' with ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
      · exact Or.inl ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      · exfalso
        by_cases hgap : s₁.1 + 1 = s₂.1
        · have hnb := w.noBacktrack_nat s₁.1 (by omega)
          have h1eq : (⟨s₁.1 + 2, by omega⟩ : Fin (L + 1)) = s₂.succ :=
            Fin.ext (by simp [Fin.val_succ]; omega)
          rw [h1eq, h2a] at hnb
          exact hnb h1a
        · let sub := liftF w (s₁.1 + 1) s₂.1 (by omega) (by omega) fun s hs1 hs2 ↦
            hmid ⟨s, by have := s₂.isLt; omega⟩ (by dsimp; omega) hs2
          have hcl : sub.vert 0 = sub.vert ⟨s₂.1 - (s₁.1 + 1), Nat.lt_succ_self _⟩ := by
            simp only [sub, liftF, Fin.val_zero]
            have hL' : (⟨s₁.1 + 1 + 0, by omega⟩ : Fin (L + 1)) = s₁.succ :=
              Fin.ext (by simp [Fin.val_succ])
            have hR' : (⟨s₁.1 + 1 + (s₂.1 - (s₁.1 + 1)), by omega⟩ : Fin (L + 1)) = s₂.castSucc :=
              Fin.ext (by simp [Fin.val_castSucc]; omega)
            rw [hL', hR', h1b, h2b]
          obtain ⟨u, p, hcyc, _⟩ := hasShortCycle_iff.mp
            (exists_cycle_of_closed_nbWalk sub (by omega) hcl)
          exact hF_acyc p hcyc
      · exfalso
        by_cases hgap : s₁.1 + 1 = s₂.1
        · have hnb := w.noBacktrack_nat s₁.1 (by omega)
          have h1eq : (⟨s₁.1 + 2, by omega⟩ : Fin (L + 1)) = s₂.succ :=
            Fin.ext (by simp [Fin.val_succ]; omega)
          rw [h1eq, h2b] at hnb
          exact hnb h1b
        · let sub := liftF w (s₁.1 + 1) s₂.1 (by omega) (by omega) fun s hs1 hs2 ↦
            hmid ⟨s, by have := s₂.isLt; omega⟩ (by dsimp; omega) hs2
          have hcl : sub.vert 0 = sub.vert ⟨s₂.1 - (s₁.1 + 1), Nat.lt_succ_self _⟩ := by
            simp only [sub, liftF, Fin.val_zero]
            have hL' : (⟨s₁.1 + 1 + 0, by omega⟩ : Fin (L + 1)) = s₁.succ :=
              Fin.ext (by simp [Fin.val_succ])
            have hR' : (⟨s₁.1 + 1 + (s₂.1 - (s₁.1 + 1)), by omega⟩ : Fin (L + 1)) = s₂.castSucc :=
              Fin.ext (by simp [Fin.val_castSucc]; omega)
            rw [hL', hR', h1a, h2a]
          obtain ⟨u, p, hcyc, _⟩ := hasShortCycle_iff.mp
            (exists_cycle_of_closed_nbWalk sub (by omega) hcl)
          exact hF_acyc p hcyc
      · exact Or.inr ⟨⟨h1b, h1a⟩, ⟨h2b, h2a⟩⟩
    have hlt_dir : ∀ (d : ℕ) (s₁ s₂ : Fin L), s₂.1 - s₁.1 = d → s₁.1 < s₂.1 →
        usesEdge w s₁ → usesEdge w s₂ →
        (isFwd w s₁ ∧ isFwd w s₂) ∨ (isBwd w s₁ ∧ isBwd w s₂) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
          intro s₁ s₂ hd hlt h1 h2
          by_cases hbet : ∃ s : Fin L, s₁.1 < s.1 ∧ s.1 < s₂.1 ∧ usesEdge w s
          · obtain ⟨s, hls, hsr, hs⟩ := hbet
            have hL1 := ih (s.1 - s₁.1) (by omega) s₁ s rfl hls h1 hs
            have hR1 := ih (s₂.1 - s.1) (by omega) s s₂ rfl hsr hs h2
            have hab_ne : a ≠ b := by
              have ha := w.adj s₁
              rcases Sym2.eq_iff.mp h1 with ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩
              · rw [h1a, h1b] at ha; exact ha.ne
              · rw [h1b, h1a] at ha; exact ha.ne.symm
            rcases hL1 with ⟨hf1, hfs⟩ | ⟨hb1, hbs⟩ <;> rcases hR1 with ⟨hfs', hf2⟩ | ⟨hbs', hb2⟩
            · exact Or.inl ⟨hf1, hf2⟩
            · exfalso; exact hab_ne (hfs.1.symm.trans hbs'.1)
            · exfalso; exact hab_ne (hfs'.1.symm.trans hbs.1)
            · exact Or.inr ⟨hb1, hb2⟩
          · push Not at hbet
            exact hconsec s₁ s₂ hlt h1 h2 hbet
    intro s₁ s₂ h1 h2
    rcases lt_trichotomy s₁.1 s₂.1 with hlt | heq | hgt
    · exact hlt_dir (s₂.1 - s₁.1) s₁ s₂ rfl hlt h1 h2
    · have hs : s₁ = s₂ := Fin.ext heq
      subst hs
      rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩
      · exact Or.inr ⟨⟨hb, ha⟩, ⟨hb, ha⟩⟩
    · rcases hlt_dir (s₁.1 - s₂.1) s₂ s₁ rfl hgt h2 h1 with ⟨h2f, h1f⟩ | ⟨h2b, h1b⟩
      · exact Or.inl ⟨h1f, h2f⟩
      · exact Or.inr ⟨h1b, h2b⟩
  let W := Finset.univ.filter fun w : NBWalk H L ↦
    w.vert 0 = x ∧ w.vert ⟨L, Nat.lt_succ_self L⟩ = y
  let W0 := W.filter fun w ↦ ∀ s : Fin L, ¬ usesEdge w s
  let Wfwd := W.filter fun w ↦ ∃ s : Fin L, isFwd w s
  let Wbwd := W.filter fun w ↦ ∃ s : Fin L, isBwd w s
  have hcover : W ⊆ W0 ∪ (Wfwd ∪ Wbwd) := by
    intro w hw
    by_cases h0 : ∀ s : Fin L, ¬ usesEdge w s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h0⟩)
    · push Not at h0
      obtain ⟨s, hs⟩ := h0
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, s, ha, hb⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, s, hb, ha⟩))
  have hW0_card : W0.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
    obtain ⟨hw₁W, h0₁⟩ := Finset.mem_filter.mp hw₁
    obtain ⟨hw₂W, h0₂⟩ := Finset.mem_filter.mp hw₂
    obtain ⟨hx₁, hy₁⟩ := (Finset.mem_filter.mp hw₁W).2
    obtain ⟨hx₂, hy₂⟩ := (Finset.mem_filter.mp hw₂W).2
    let f₁ := liftF w₁ 0 L (Nat.zero_le _) le_rfl fun s _ hs ↦ h0₁ ⟨s, hs⟩
    let f₂ := liftF w₂ 0 L (Nat.zero_le _) le_rfl fun s _ hs ↦ h0₂ ⟨s, hs⟩
    have huniq := (nbWalk_unique_of_isAcyclic hF_acyc f₁ f₂
      (by simpa [f₁, f₂, liftF] using hx₁.trans hx₂.symm)
      (by
        simp only [f₁, f₂, liftF]
        have heqL : (⟨0 + (L - 0), by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heqL]; exact hy₁.trans hy₂.symm)).2
    ext i
    have hi := huniq i.1 (by omega) (by omega)
    simpa [f₁, f₂, liftF] using hi
  have hfwd_unique : ∀ (p q : V),
      (∀ w₁ ∈ W, ∀ w₂ ∈ W,
        (∃ s : Fin L, w₁.vert s.castSucc = p ∧ w₁.vert s.succ = q) →
        (∃ s : Fin L, w₂.vert s.castSucc = p ∧ w₂.vert s.succ = q) →
        s(p, q) = s(a, b) → w₁ = w₂) := by
    intro p q w₁ hw₁ w₂ hw₂ hex₁ hex₂ hpq
    have hx₁ : w₁.vert 0 = x := (Finset.mem_filter.mp hw₁).2.1
    have hy₁ : w₁.vert ⟨L, Nat.lt_succ_self L⟩ = y := (Finset.mem_filter.mp hw₁).2.2
    have hx₂ : w₂.vert 0 = x := (Finset.mem_filter.mp hw₂).2.1
    have hy₂ : w₂.vert ⟨L, Nat.lt_succ_self L⟩ = y := (Finset.mem_filter.mp hw₂).2.2
    have hall_dir : ∀ (w : NBWalk H L),
        (∃ s : Fin L, w.vert s.castSucc = p ∧ w.vert s.succ = q) →
        ∀ s : Fin L, usesEdge w s → w.vert s.castSucc = p ∧ w.vert s.succ = q := by
      intro w ⟨s₀, hp₀, hq₀⟩ s hs
      have hs₀ : usesEdge w s₀ := by
        dsimp only [usesEdge]; rw [hp₀, hq₀, hpq]
      have hpq_ne : p ≠ q := by
        have ha := w.adj s₀; rw [hp₀, hq₀] at ha; exact ha.ne
      rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hsame_dir w s₀ s hs₀ hs with ⟨_, hsf⟩ | ⟨hb₀, _⟩
        · exact hsf
        · exact absurd (hp₀.symm.trans hb₀.1) hpq_ne
      · rcases hsame_dir w s₀ s hs₀ hs with ⟨hf₀, _⟩ | ⟨_, hsb⟩
        · exact absurd (hp₀.symm.trans hf₀.1) hpq_ne
        · exact hsb
    have hall₁ := hall_dir w₁ hex₁
    have hall₂ := hall_dir w₂ hex₂
    have hstep_match : ∀ (pos : ℕ) (hpos : pos ≤ L),
        w₁.vert ⟨pos, by omega⟩ = w₂.vert ⟨pos, by omega⟩ →
        (∃ s : Fin L, pos ≤ s.1 ∧ usesEdge w₁ s) →
        (∃ s : Fin L, pos ≤ s.1 ∧ usesEdge w₂ s) →
        ∃ (s₁ : Fin L), pos ≤ s₁.1 ∧ usesEdge w₁ s₁ ∧ usesEdge w₂ s₁ ∧
          (∀ (r : ℕ) (hr1 : pos ≤ r) (hr2 : r ≤ s₁.1 + 1),
            w₁.vert ⟨r, by omega⟩ = w₂.vert ⟨r, by omega⟩) := by
      intro pos hpos hagree h1 h2
      let P₁ : ℕ → Prop := fun j ↦ ∃ hj : j < L, pos ≤ j ∧ usesEdge w₁ ⟨j, hj⟩
      let P₂ : ℕ → Prop := fun j ↦ ∃ hj : j < L, pos ≤ j ∧ usesEdge w₂ ⟨j, hj⟩
      have hexP₁ : ∃ j, P₁ j := by obtain ⟨s, h1', h2'⟩ := h1; exact ⟨s.1, s.isLt, h1', h2'⟩
      have hexP₂ : ∃ j, P₂ j := by obtain ⟨s, h1', h2'⟩ := h2; exact ⟨s.1, s.isLt, h1', h2'⟩
      let j₁ := Nat.find hexP₁
      let j₂ := Nat.find hexP₂
      obtain ⟨hj₁L, hpos₁, hu₁⟩ := Nat.find_spec hexP₁
      obtain ⟨hj₂L, hpos₂, hu₂⟩ := Nat.find_spec hexP₂
      have havoid₁ : ∀ (s : ℕ) (_ : pos ≤ s) (_ : s < j₁),
          s(w₁.vert ⟨s, by omega⟩, w₁.vert ⟨s + 1, by omega⟩) ≠ s(a, b) := by
        intro s hs1 hs2 heq; exact Nat.find_min hexP₁ hs2 ⟨by omega, hs1, heq⟩
      have havoid₂ : ∀ (s : ℕ) (_ : pos ≤ s) (_ : s < j₂),
          s(w₂.vert ⟨s, by omega⟩, w₂.vert ⟨s + 1, by omega⟩) ≠ s(a, b) := by
        intro s hs1 hs2 heq; exact Nat.find_min hexP₂ hs2 ⟨by omega, hs1, heq⟩
      let f₁ := liftF w₁ pos j₁ hpos₁ hj₁L.le havoid₁
      let f₂ := liftF w₂ pos j₂ hpos₂ hj₂L.le havoid₂
      have hf_start : f₁.vert 0 = f₂.vert 0 := by simpa [f₁, f₂, liftF] using hagree
      have hf_end :
          f₁.vert ⟨j₁ - pos, Nat.lt_succ_self _⟩ = f₂.vert ⟨j₂ - pos, Nat.lt_succ_self _⟩ := by
        simp only [f₁, f₂, liftF]
        have h1' : (⟨pos + (j₁ - pos), by omega⟩ : Fin (L + 1)) = (⟨j₁, hj₁L⟩ : Fin L).castSucc :=
          Fin.ext (by simp; omega)
        have h2' : (⟨pos + (j₂ - pos), by omega⟩ : Fin (L + 1)) = (⟨j₂, hj₂L⟩ : Fin L).castSucc :=
          Fin.ext (by simp; omega)
        rw [h1', h2', (hall₁ ⟨j₁, hj₁L⟩ hu₁).1, (hall₂ ⟨j₂, hj₂L⟩ hu₂).1]
      obtain ⟨hlen_eq, hvert_eq⟩ := nbWalk_unique_of_isAcyclic hF_acyc f₁ f₂ hf_start hf_end
      have hj_eq : j₁ = j₂ := by omega
      refine ⟨⟨j₁, hj₁L⟩, hpos₁, hu₁, ?_, ?_⟩
      · convert hu₂ using 1; exact Fin.ext hj_eq
      · intro r hr1 hr2
        by_cases hlt : r ≤ j₁
        · have hv := hvert_eq (r - pos) (by omega) (by omega)
          simp only [f₁, f₂, liftF] at hv
          have hr' : (⟨pos + (r - pos), by omega⟩ : Fin (L + 1)) = ⟨r, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hr'] at hv; exact hv
        · have hr_eq : r = j₁ + 1 := by dsimp at hr2; omega
          have h1' : (⟨r, by omega⟩ : Fin (L + 1)) = (⟨j₁, hj₁L⟩ : Fin L).succ :=
            Fin.ext (by simp; omega)
          have h2' : (⟨j₁, hj₁L⟩ : Fin L).succ = (⟨j₂, hj₂L⟩ : Fin L).succ :=
            congr_arg Fin.succ (Fin.ext hj_eq)
          rw [h1', (hall₁ ⟨j₁, hj₁L⟩ hu₁).2, h2', (hall₂ ⟨j₂, hj₂L⟩ hu₂).2]
    suffices htail : ∀ (rem : ℕ) (pos : ℕ) (hpos : pos ≤ L), L - pos = rem →
        w₁.vert ⟨pos, by omega⟩ = w₂.vert ⟨pos, by omega⟩ →
        (pos = 0 ∨ w₁.vert ⟨pos, by omega⟩ = q) →
        ∀ (r : ℕ) (hr1 : pos ≤ r) (hr2 : r ≤ L),
          w₁.vert ⟨r, by omega⟩ = w₂.vert ⟨r, by omega⟩ by
      ext i
      exact htail L 0 (Nat.zero_le L) (Nat.sub_zero L) (hx₁.trans hx₂.symm) (Or.inl rfl)
        i.1 (Nat.zero_le _) (by omega)
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
        intro pos hpos hrem hagree hstart_q
        by_cases h1 : ∃ s : Fin L, pos ≤ s.1 ∧ usesEdge w₁ s
        · by_cases h2 : ∃ s : Fin L, pos ≤ s.1 ∧ usesEdge w₂ s
          · obtain ⟨s₁, hpos_s, hu₁, hu₂, hseg⟩ := hstep_match pos hpos hagree h1 h2
            intro r hr1 hr2
            by_cases hr : r ≤ s₁.1 + 1
            · exact hseg r hr1 hr
            · refine ih (L - (s₁.1 + 1)) (by omega) (s₁.1 + 1) (by omega) rfl
                (hseg (s₁.1 + 1) (by omega) le_rfl)
                (Or.inr (by
                  have h' : (⟨s₁.1 + 1, by omega⟩ : Fin (L + 1)) = s₁.succ := rfl
                  rw [h']; exact (hall₁ s₁ hu₁).2))
                r (by omega) hr2
          · exfalso
            rcases hstart_q with rfl | hq
            · obtain ⟨s, hp', hq'⟩ := hex₂
              exact h2 ⟨s, Nat.zero_le _, by
                dsimp only [usesEdge]; rw [hp', hq', hpq]⟩
            · push Not at h2
              let f₂ := liftF w₂ pos L hpos le_rfl fun s hs1 hs2 ↦ h2 ⟨s, hs2⟩ hs1
              have hf₂_len : L - pos = F.dist q y := by
                have h := nbWalk_length_eq_dist_of_isAcyclic hF_acyc f₂
                simp only [f₂, liftF, Fin.val_zero] at h
                have h0' : w₂.vert ⟨pos + 0, by omega⟩ = q := by
                  rw [← hq, hagree]; rfl
                have hL' : w₂.vert ⟨pos + (L - pos), by omega⟩ = y := by
                  rw [← hy₂]; congr 1; exact Fin.ext (by dsimp; omega)
                rw [h0', hL'] at h; exact h
              let S₁ := Finset.univ.filter fun s : Fin L ↦ pos ≤ s.1 ∧ usesEdge w₁ s
              have hS₁_ne : S₁.Nonempty := by
                obtain ⟨s, h1', h2'⟩ := h1
                exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩⟩
              let sLast := S₁.max' hS₁_ne
              have hsLast_mem := Finset.max'_mem S₁ hS₁_ne
              have hsLast_ge : pos ≤ sLast.1 := (Finset.mem_filter.mp hsLast_mem).2.1
              have hsLast_u : usesEdge w₁ sLast := (Finset.mem_filter.mp hsLast_mem).2.2
              have havoid_tail : ∀ (s : ℕ) (_ : sLast.1 + 1 ≤ s) (_ : s < L),
                  s(w₁.vert ⟨s, by omega⟩, w₁.vert ⟨s + 1, by omega⟩) ≠ s(a, b) := by
                intro s hs1 hs2 hu
                have hmem : (⟨s, hs2⟩ : Fin L) ∈ S₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hu⟩
                have hle := Finset.le_max' S₁ ⟨s, hs2⟩ hmem
                have : s ≤ sLast.1 := hle
                omega
              let f₁tail := liftF w₁ (sLast.1 + 1) L (by have := sLast.isLt; omega) le_rfl
                havoid_tail
              have hf₁_len : L - (sLast.1 + 1) = F.dist q y := by
                have h := nbWalk_length_eq_dist_of_isAcyclic hF_acyc f₁tail
                simp only [f₁tail, liftF, Fin.val_zero] at h
                have h0' : w₁.vert ⟨sLast.1 + 1 + 0, by omega⟩ = q := by
                  have heq : (⟨sLast.1 + 1 + 0, by omega⟩ : Fin (L + 1)) = sLast.succ :=
                    Fin.ext (by simp)
                  rw [heq]; exact (hall₁ sLast hsLast_u).2
                have hL' : w₁.vert ⟨sLast.1 + 1 + (L - (sLast.1 + 1)), by omega⟩ = y := by
                  rw [← hy₁]; congr 1; exact Fin.ext (by dsimp; omega)
                rw [h0', hL'] at h; exact h
              omega
        · by_cases h2 : ∃ s : Fin L, pos ≤ s.1 ∧ usesEdge w₂ s
          · exfalso
            rcases hstart_q with rfl | hq
            · obtain ⟨s, hp', hq'⟩ := hex₁
              exact h1 ⟨s, Nat.zero_le _, by
                dsimp only [usesEdge]; rw [hp', hq', hpq]⟩
            · push Not at h1
              let f₁ := liftF w₁ pos L hpos le_rfl fun s hs1 hs2 ↦ h1 ⟨s, hs2⟩ hs1
              have hf₁_len : L - pos = F.dist q y := by
                have h := nbWalk_length_eq_dist_of_isAcyclic hF_acyc f₁
                simp only [f₁, liftF, Fin.val_zero] at h
                have h0' : w₁.vert ⟨pos + 0, by omega⟩ = q := hq
                have hL' : w₁.vert ⟨pos + (L - pos), by omega⟩ = y := by
                  rw [← hy₁]; congr 1; exact Fin.ext (by dsimp; omega)
                rw [h0', hL'] at h; exact h
              let S₂ := Finset.univ.filter fun s : Fin L ↦ pos ≤ s.1 ∧ usesEdge w₂ s
              have hS₂_ne : S₂.Nonempty := by
                obtain ⟨s, h1', h2'⟩ := h2
                exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩⟩
              let sLast := S₂.max' hS₂_ne
              have hsLast_mem := Finset.max'_mem S₂ hS₂_ne
              have hsLast_ge : pos ≤ sLast.1 := (Finset.mem_filter.mp hsLast_mem).2.1
              have hsLast_u : usesEdge w₂ sLast := (Finset.mem_filter.mp hsLast_mem).2.2
              have havoid_tail : ∀ (s : ℕ) (_ : sLast.1 + 1 ≤ s) (_ : s < L),
                  s(w₂.vert ⟨s, by omega⟩, w₂.vert ⟨s + 1, by omega⟩) ≠ s(a, b) := by
                intro s hs1 hs2 hu
                have hmem : (⟨s, hs2⟩ : Fin L) ∈ S₂ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hu⟩
                have hle := Finset.le_max' S₂ ⟨s, hs2⟩ hmem
                have : s ≤ sLast.1 := hle
                omega
              let f₂tail := liftF w₂ (sLast.1 + 1) L (by have := sLast.isLt; omega) le_rfl
                havoid_tail
              have hf₂_len : L - (sLast.1 + 1) = F.dist q y := by
                have h := nbWalk_length_eq_dist_of_isAcyclic hF_acyc f₂tail
                simp only [f₂tail, liftF, Fin.val_zero] at h
                have h0' : w₂.vert ⟨sLast.1 + 1 + 0, by omega⟩ = q := by
                  have heq : (⟨sLast.1 + 1 + 0, by omega⟩ : Fin (L + 1)) = sLast.succ :=
                    Fin.ext (by simp)
                  rw [heq]; exact (hall₂ sLast hsLast_u).2
                have hL' : w₂.vert ⟨sLast.1 + 1 + (L - (sLast.1 + 1)), by omega⟩ = y := by
                  rw [← hy₂]; congr 1; exact Fin.ext (by dsimp; omega)
                rw [h0', hL'] at h; exact h
              omega
          · push Not at h1 h2
            let f₁ := liftF w₁ pos L hpos le_rfl fun s hs1 hs2 ↦ h1 ⟨s, hs2⟩ hs1
            let f₂ := liftF w₂ pos L hpos le_rfl fun s hs1 hs2 ↦ h2 ⟨s, hs2⟩ hs1
            have huniq := (nbWalk_unique_of_isAcyclic hF_acyc f₁ f₂
              (by simpa [f₁, f₂, liftF] using hagree)
              (by
                simp only [f₁, f₂, liftF]
                have heqL : (⟨pos + (L - pos), by omega⟩ : Fin (L + 1)) =
                    ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp; omega)
                rw [heqL]; exact hy₁.trans hy₂.symm)).2
            intro r hr1 hr2
            have hv := huniq (r - pos) (by omega) (by omega)
            simp only [f₁, f₂, liftF] at hv
            have hr' : (⟨pos + (r - pos), by omega⟩ : Fin (L + 1)) = ⟨r, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hr'] at hv; exact hv
  have hWfwd_card : Wfwd.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦
    hfwd_unique a b w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 rfl
  have hWbwd_card : Wbwd.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦
    hfwd_unique b a w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 Sym2.eq_swap
  have hnot_all3 : ¬ (W0.Nonempty ∧ Wfwd.Nonempty ∧ Wbwd.Nonempty) := by
    rintro ⟨⟨w0, hw0⟩, ⟨wf, hwf⟩, ⟨wb, hwb⟩⟩
    have hdir_lb : ∀ (w : NBWalk H L) (p q : V), w ∈ W →
        (∃ s : Fin L, w.vert s.castSucc = p ∧ w.vert s.succ = q) →
        s(p, q) = s(a, b) →
        F.Reachable x p ∧ F.Reachable q y ∧ F.dist x p + 1 + F.dist q y ≤ L := by
      intro w p q hw ⟨s₀, hp₀, hq₀⟩ hpq
      have hx : w.vert 0 = x := (Finset.mem_filter.mp hw).2.1
      have hy : w.vert ⟨L, Nat.lt_succ_self L⟩ = y := (Finset.mem_filter.mp hw).2.2
      have hall : ∀ s : Fin L, usesEdge w s → w.vert s.castSucc = p ∧ w.vert s.succ = q := by
        intro s hs
        have hs₀ : usesEdge w s₀ := by
          dsimp only [usesEdge]; rw [hp₀, hq₀, hpq]
        have hpq_ne : p ≠ q := by
          have ha := w.adj s₀; rw [hp₀, hq₀] at ha; exact ha.ne
        rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hsame_dir w s₀ s hs₀ hs with ⟨_, hsf⟩ | ⟨hb₀, _⟩
          · exact hsf
          · exact absurd (hp₀.symm.trans hb₀.1) hpq_ne
        · rcases hsame_dir w s₀ s hs₀ hs with ⟨hf₀, _⟩ | ⟨_, hsb⟩
          · exact absurd (hp₀.symm.trans hf₀.1) hpq_ne
          · exact hsb
      let S := Finset.univ.filter fun s : Fin L ↦ usesEdge w s
      have hSne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [usesEdge]; rw [hp₀, hq₀, hpq]⟩⟩
      let sFirst := S.min' hSne
      let sLast := S.max' hSne
      have hf_u : usesEdge w sFirst := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hl_u : usesEdge w sLast := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hle_fl : sFirst.1 ≤ sLast.1 := Finset.min'_le S sLast (Finset.max'_mem S hSne)
      let pref := liftF w 0 sFirst.1 (Nat.zero_le _) sFirst.isLt.le fun s _ hs hu ↦ by
        have hmem : (⟨s, by omega⟩ : Fin L) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        have hle := Finset.min'_le S ⟨s, by omega⟩ hmem
        have : sFirst.1 ≤ s := hle
        omega
      let suff := liftF w (sLast.1 + 1) L (by have := sLast.isLt; omega) le_rfl
        fun s hs1 hs2 hu ↦ by
        have hmem : (⟨s, hs2⟩ : Fin L) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        have hle := Finset.le_max' S ⟨s, hs2⟩ hmem
        have : s ≤ sLast.1 := hle
        omega
      have hp0 : pref.vert 0 = x := by simpa [pref, liftF] using hx
      have hpe : pref.vert ⟨sFirst.1 - 0, Nat.lt_succ_self _⟩ = p := by
        simp only [pref, liftF]
        have heq : (⟨0 + (sFirst.1 - 0), by omega⟩ : Fin (L + 1)) = sFirst.castSucc :=
          Fin.ext (by simp)
        rw [heq]; exact (hall sFirst hf_u).1
      have hs0 : suff.vert 0 = q := by
        simp only [suff, liftF, Fin.val_zero]
        have heq : (⟨sLast.1 + 1 + 0, by omega⟩ : Fin (L + 1)) = sLast.succ :=
          Fin.ext (by simp)
        rw [heq]; exact (hall sLast hl_u).2
      have hse : suff.vert ⟨L - (sLast.1 + 1), Nat.lt_succ_self _⟩ = y := by
        simp only [suff, liftF]
        have heq : (⟨sLast.1 + 1 + (L - (sLast.1 + 1)), by omega⟩ : Fin (L + 1)) =
            ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hy
      have hdp : F.dist x p = sFirst.1 := by
        have h : sFirst.1 - 0 =
            F.dist (pref.vert 0) (pref.vert ⟨sFirst.1 - 0, Nat.lt_succ_self _⟩) :=
          nbWalk_length_eq_dist_of_isAcyclic hF_acyc pref
        rw [hp0, hpe] at h; omega
      have hdq : F.dist q y = L - (sLast.1 + 1) := by
        have h : L - (sLast.1 + 1) =
            F.dist (suff.vert 0) (suff.vert ⟨L - (sLast.1 + 1), Nat.lt_succ_self _⟩) :=
          nbWalk_length_eq_dist_of_isAcyclic hF_acyc suff
        rw [hs0, hse] at h; omega
      refine ⟨hp0 ▸ hpe ▸ ⟨pref.toWalk⟩, hs0 ▸ hse ▸ ⟨suff.toWalk⟩, by omega⟩
    obtain ⟨hw0W, h0_av⟩ := Finset.mem_filter.mp hw0
    let f0 := liftF w0 0 L (Nat.zero_le _) le_rfl fun s _ hs ↦ h0_av ⟨s, hs⟩
    have hL0 : L = F.dist x y := by
      have h : L - 0 = F.dist (f0.vert 0) (f0.vert ⟨L - 0, Nat.lt_succ_self _⟩) :=
        nbWalk_length_eq_dist_of_isAcyclic hF_acyc f0
      simp only [f0, liftF, Fin.val_zero] at h
      have h0' : w0.vert ⟨0 + 0, by omega⟩ = x := (Finset.mem_filter.mp hw0W).2.1
      have hL' : w0.vert ⟨0 + (L - 0), by omega⟩ = y := by
        have heq : (⟨0 + (L - 0), by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact (Finset.mem_filter.mp hw0W).2.2
      rw [h0', hL'] at h; omega
    obtain ⟨hxa, hby, hfwd_ineq⟩ := hdir_lb wf a b (Finset.mem_filter.mp hwf).1
      (Finset.mem_filter.mp hwf).2 rfl
    obtain ⟨hxb, hay, hbwd_ineq⟩ := hdir_lb wb b a (Finset.mem_filter.mp hwb).1
      (Finset.mem_filter.mp hwb).2 Sym2.eq_swap
    have htri1 : F.dist x y ≤ F.dist x a + F.dist a y := dist_triangle_of_reachable hxa hay
    have htri2 : F.dist x y ≤ F.dist x b + F.dist b y := dist_triangle_of_reachable hxb hby
    omega
  have hle3 : W.card ≤ W0.card + Wfwd.card + Wbwd.card := by
    calc W.card ≤ (W0 ∪ (Wfwd ∪ Wbwd)).card := Finset.card_le_card hcover
      _ ≤ W0.card + (Wfwd ∪ Wbwd).card := Finset.card_union_le _ _
      _ ≤ W0.card + (Wfwd.card + Wbwd.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = W0.card + Wfwd.card + Wbwd.card := by omega
  change W.card ≤ 2
  by_cases h0 : W0.Nonempty
  · by_cases hf : Wfwd.Nonempty
    · have hb : Wbwd = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hb ↦ hnot_all3 ⟨h0, hf, hb⟩
      rw [hb, Finset.card_empty] at hle3; omega
    · have hf0 : Wfwd = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
      rw [hf0, Finset.card_empty] at hle3; omega
  · have h00 : W0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    rw [h00, Finset.card_empty] at hle3; omega

end Papers.lipics_stacs_2020_50
