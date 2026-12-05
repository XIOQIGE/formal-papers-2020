module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Papers.arxiv_2011_11706.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Planar Edge Bounds and the McGregor–Vorotnikova Estimator (`lem:vorotnikova`)

This module derives bipartite and induced planar edge bounds from Euler's formula
(`SimpleGraph.IsTopologicallyPlanar.euler_edge_bounds` in
`PaperLib.Combinatorics.StructuralDecomposition.EulerFormula`) and proves Lemma `lem:vorotnikova`
from Section 3.2 of Hossein Jowhari, *An Estimator for Matching Size in Low Arboricity Graphs
with Two Applications* (`arXiv:2011.11706`, `main.tex:1058-1062`).

## Main definitions

* `Papers.arxiv_2011_11706.vorotnikovaEstimator`: the degree-based planar matching estimator
  `A'(G) = ∑ u, min (deg(u) / 2) (4 - deg(u) / 2)` (`main.tex:1058-1062`).

## Main results

* `Papers.arxiv_2011_11706.bipartite_planar_edge_bound`: every bipartite subgraph of a finite
  topologically planar graph has at most `2 * (|A| + |B|)` edges.
* `Papers.arxiv_2011_11706.planar_induce_edge_bound`: every induced subgraph of a finite
  topologically planar graph on `S` has at most `3 * |S|` edges.
* `Papers.arxiv_2011_11706.vorotnikova_estimator_bounds`: Lemma `lem:vorotnikova`
  (`main.tex:1058-1062`), proving `m(G) ≤ A'(G) ≤ 12.5 * m(G)` (via `A'(G) ≤ 8 * m(G)`).
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph

section PlanarEdgeHelpers

/-- Helper: any simple graph on at most `2` vertices has at most `1` edge, hence `|E| ≤ 2 |V|`. -/
private lemma ncard_edgeSet_le_of_card_le_two {W : Type*} [Finite W] (H : SimpleGraph W)
    (hcard : Nat.card W ≤ 2) : H.edgeSet.ncard ≤ 2 * Nat.card W := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  have hle : H.edgeFinset.card ≤ Fintype.card (Sym2 W) := Finset.card_le_univ _
  rw [Sym2.card] at hle
  rw [Nat.card_eq_fintype_card]
  have hfc : Fintype.card W ≤ 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  rcases Nat.le_succ_iff.mp hfc with hle1 | h2
  · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
    · rw [Nat.le_zero.mp h0] at hle ⊢; simp at hle ⊢; omega
    · rw [h1] at hle ⊢; simp at hle ⊢; omega
  · rw [h2] at hle ⊢; simp at hle ⊢; omega

/-- Edge bound for a bipartite subgraph of a finite topologically planar graph between two
disjoint vertex sets `A` and `B` (`main.tex:468-477`, `666-669`). -/
theorem bipartite_planar_edge_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hP : G.IsTopologicallyPlanar) {A B : Finset V} (hdisj : Disjoint A B) :
    let U : Finset V := A ∪ B
    let H : SimpleGraph U :=
      { Adj := fun u v ↦ G.Adj u.1 v.1 ∧
          ((u.1 ∈ A ∧ v.1 ∈ B) ∨ (u.1 ∈ B ∧ v.1 ∈ A))
        symm := ⟨fun _ _ ⟨h, hlr⟩ ↦
          ⟨h.symm, hlr.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩ }
    H.edgeSet.ncard ≤ 2 * (A.card + B.card) := by
  intro U H
  have hU_card : Nat.card U = A.card + B.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
  have hH_le : H ≤ G.induce (U : Set V) := fun _ _ h ↦ h.1
  have hH_planar : H.IsTopologicallyPlanar := (hP.induce (U : Set V)).mono hH_le
  have hH_tf : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨hclique, hcard⟩ := hs
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
    have hxyA : H.Adj x y := hclique hx hy hxy
    have hxzA : H.Adj x z := hclique hx hz hxz
    have hyzA : H.Adj y z := hclique hy hz hyz
    rcases hxyA.2 with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · rcases hxzA.2 with ⟨_, hzB⟩ | ⟨hxB, _⟩
      · rcases hyzA.2 with ⟨hyA, _⟩ | ⟨_, hzA⟩
        · exact Finset.disjoint_left.mp hdisj hyA hyB
        · exact Finset.disjoint_left.mp hdisj hzA hzB
      · exact Finset.disjoint_left.mp hdisj hxA hxB
    · rcases hxzA.2 with ⟨hxA, _⟩ | ⟨_, hzA⟩
      · exact Finset.disjoint_left.mp hdisj hxA hxB
      · rcases hyzA.2 with ⟨_, hzB⟩ | ⟨hyB, _⟩
        · exact Finset.disjoint_left.mp hdisj hzA hzB
        · exact Finset.disjoint_left.mp hdisj hyA hyB
  rw [← hU_card]
  by_cases h3 : 3 ≤ Nat.card U
  · have hbd := hH_planar.euler_edge_bounds.2 h3 hH_tf
    omega
  · exact ncard_edgeSet_le_of_card_le_two H (by omega)

/-- Induced-subgraph edge bound `|E(G[S])| ≤ 3 |S|` for any finite topologically planar graph
`G`. -/
theorem planar_induce_edge_bound {V : Type*} {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar)
    (S : Finset V) : (G.induce (S : Set V)).edgeSet.ncard ≤ 3 * S.card := by
  have hS_planar : (G.induce (S : Set V)).IsTopologicallyPlanar := hP.induce (S : Set V)
  have hcard : Nat.card (S : Set V) = S.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [← hcard]
  by_cases h3 : 3 ≤ Nat.card (S : Set V)
  · have hbd := hS_planar.euler_edge_bounds.1 h3
    omega
  · have h2 := ncard_edgeSet_le_of_card_le_two (G.induce (S : Set V)) (by omega)
    omega

end PlanarEdgeHelpers

section VorotnikovaEstimator

variable {V : Type*} [Fintype V]

/-- The degree-based planar matching estimator `A'(G) = ∑ u, min (deg(u) / 2) (4 - deg(u) / 2)`
of McGregor and Vorotnikova (`main.tex:1058-1062`). -/
noncomputable def vorotnikovaEstimator (G : SimpleGraph V) : ℝ :=
  ∑ u : V, min (((G.neighborSet u).ncard : ℝ) / 2) (4 - ((G.neighborSet u).ncard : ℝ) / 2)

/-- Equivalent form of `vorotnikovaEstimator` using `SimpleGraph.degree`. -/
theorem vorotnikovaEstimator_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    vorotnikovaEstimator G =
      ∑ u : V, min ((G.degree u : ℝ) / 2) (4 - (G.degree u : ℝ) / 2) := by
  simp only [vorotnikovaEstimator, ← G.coe_neighborFinset, Set.ncard_coe_finset,
    G.card_neighborFinset_eq_degree]

/-- Handshaking identity on a vertex subset `S`: the sum of degrees of vertices in `S` equals
twice the number of internal edges in `S` plus the number of edges crossing between `S` and
`Sᶜ`. -/
private lemma sum_degree_subset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ∑ u ∈ S, G.degree u =
      2 * (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card +
        (G.edgeFinset.filter fun e ↦ (∃ v ∈ e, v ∈ S) ∧ (∃ v ∈ e, v ∉ S)).card := by
  classical
  have h1 : ∑ u ∈ S, G.degree u =
      ∑ u ∈ S, (G.edgeFinset.filter fun e ↦ u ∈ e).card := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree]
    let f : G.neighborFinset u → (G.edgeFinset.filter fun e ↦ u ∈ e) := fun ⟨v, hv⟩ ↦
      ⟨s(u, v), Finset.mem_filter.mpr
        ⟨mem_edgeFinset.mpr ((mem_neighborFinset G u v).mp hv), Sym2.mem_mk_left u v⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨fun ⟨v₁, _⟩ ⟨v₂, _⟩ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have hval : s(u, v₁) = s(u, v₂) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hval with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rfl
      · obtain ⟨heG, hue⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp heG
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨⟨b, (mem_neighborFinset G u b).mpr hab⟩, rfl⟩
          · refine ⟨⟨a, (mem_neighborFinset G u a).mpr hab.symm⟩, Subtype.ext ?_⟩
            exact Sym2.eq_swap
    have hcard := Fintype.card_of_bijective hf
    rw [Fintype.card_coe, Fintype.card_coe] at hcard
    exact hcard
  have h2 : ∑ u ∈ S, (G.edgeFinset.filter fun e ↦ u ∈ e).card =
      ∑ e ∈ G.edgeFinset, (S.filter fun u ↦ u ∈ e).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, h2]
  let E_in := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S
  let E_cr := G.edgeFinset.filter fun e ↦ (∃ v ∈ e, v ∈ S) ∧ (∃ v ∈ e, v ∉ S)
  have hpart : ∑ e ∈ G.edgeFinset, (S.filter fun u ↦ u ∈ e).card =
      ∑ e ∈ E_in, (S.filter fun u ↦ u ∈ e).card +
      ∑ e ∈ E_cr, (S.filter fun u ↦ u ∈ e).card := by
    have hdisj : Disjoint E_in E_cr := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨_, ⟨v, hv, hvnot⟩⟩ := (Finset.mem_filter.mp he2).2
      exact hvnot ((Finset.mem_filter.mp he1).2 v hv)
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) ?_).symm
    intro e heG henot
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u huS hue
    apply henot
    by_cases hall : ∀ v ∈ e, v ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, hall⟩)
    · push Not at hall
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heG, ⟨u, hue, huS⟩, hall⟩)
  have hEin : ∑ e ∈ E_in, (S.filter fun u ↦ u ∈ e).card = 2 * E_in.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := mem_edgeFinset.mp heG
      have hfilt : (S.filter fun u ↦ u ∈ s(a, b)) = {a, b} := by
        ext u
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun hu ↦ hu ▸ hall a (Sym2.mem_mk_left a b))
          (fun hu ↦ hu ▸ hall b (Sym2.mem_mk_right a b)), h⟩⟩
      rw [hfilt, Finset.card_pair hab.ne]
  have hEcr : ∑ e ∈ E_cr, (S.filter fun u ↦ u ∈ e).card = E_cr.card := by
    calc
      ∑ e ∈ E_cr, (S.filter fun u ↦ u ∈ e).card = ∑ _ ∈ E_cr, 1 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        obtain ⟨_, ⟨x, hx, hxS⟩, ⟨y, hy, hyS⟩⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hfilt : (S.filter fun u ↦ u ∈ s(a, b)) = {x} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨huS, hue⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hy with rfl | rfl
              · exact False.elim (hyS hxS)
              · rcases Sym2.mem_iff.mp hue with rfl | rfl
                · rfl
                · exact False.elim (hyS huS)
              · rcases Sym2.mem_iff.mp hue with rfl | rfl
                · exact False.elim (hyS huS)
                · rfl
              · exact False.elim (hyS hxS)
            · rintro rfl
              exact ⟨hxS, hx⟩
          rw [hfilt, Finset.card_singleton]
      _ = E_cr.card := by simp
  rw [hpart, hEin, hEcr]

/-- **Lemma `lem:vorotnikova`** (`main.tex:1058-1062`, citing McGregor--Vorotnikova 2016):
for every finite topologically planar graph `G`, `m(G) ≤ A'(G) ≤ 12.5 * m(G)` (in fact
`A'(G) ≤ 8 * m(G)`). -/
theorem vorotnikova_estimator_bounds {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) :
    (matchingSize G : ℝ) ≤ vorotnikovaEstimator G ∧
      vorotnikovaEstimator G ≤ 12.5 * (matchingSize G : ℝ) := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [vorotnikovaEstimator_eq_degree]
  let A : Finset V := Finset.univ.filter fun u ↦ G.degree u ≤ 4
  let B : Finset V := Finset.univ.filter fun u ↦ 4 < G.degree u
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    have h1 := (Finset.mem_filter.mp huA).2
    have h2 := (Finset.mem_filter.mp huB).2
    omega
  have hAB_univ : A ∪ B = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    omega
  let E_AA := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A
  let E_BB := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ B
  let E_AB := G.edgeFinset.filter fun e ↦ (∃ v ∈ e, v ∈ A) ∧ (∃ v ∈ e, v ∉ A)
  have hE_cr_eq : (G.edgeFinset.filter fun e ↦ (∃ v ∈ e, v ∈ B) ∧ (∃ v ∈ e, v ∉ B)) = E_AB := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, not_le, A, B, E_AB]
    tauto
  have hsumA := sum_degree_subset G A
  have hsumB := sum_degree_subset G B
  rw [hE_cr_eq] at hsumB
  have hEst_eq :
      (∑ u : V, min ((G.degree u : ℝ) / 2) (4 - (G.degree u : ℝ) / 2)) =
        (E_AA.card : ℝ) + 4 * (B.card : ℝ) - (E_BB.card : ℝ) := by
    have hsplit : (∑ u : V, min ((G.degree u : ℝ) / 2) (4 - (G.degree u : ℝ) / 2)) =
        (∑ u ∈ A, ((G.degree u : ℝ) / 2)) +
          ∑ u ∈ B, (4 - (G.degree u : ℝ) / 2) := by
      rw [← hAB_univ, Finset.sum_union hAB_disj]
      congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hle : (G.degree u : ℝ) ≤ 4 := by exact_mod_cast (Finset.mem_filter.mp hu).2
        exact min_eq_left (by linarith)
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hgt : (4 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hu).2
        exact min_eq_right (by linarith)
    rw [hsplit, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div]
    have hA_real : (∑ u ∈ A, (G.degree u : ℝ)) = 2 * (E_AA.card : ℝ) + (E_AB.card : ℝ) := by
      exact_mod_cast hsumA
    have hB_real : (∑ u ∈ B, (G.degree u : ℝ)) = 2 * (E_BB.card : ℝ) + (E_AB.card : ℝ) := by
      exact_mod_cast hsumB
    rw [hA_real, hB_real]
    linarith
  rw [hEst_eq]
  obtain ⟨M, hM, hmax⟩ := exists_max_matching G
  have hE_BB_le : E_BB.card ≤ 3 * B.card := by
    have hbij : E_BB.card = (G.induce (B : Set V)).edgeSet.ncard := by
      rw [← (G.induce (B : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
      let f : (G.induce (B : Set V)).edgeFinset → E_BB := fun ⟨e, he⟩ ↦
        ⟨Sym2.map Subtype.val e, Finset.mem_filter.mpr ⟨by
          induction e using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) ∈ G.edgeFinset
            exact mem_edgeFinset.mpr ((mem_edgeFinset (G := G.induce (B : Set V))).mp he), by
          intro v hv
          obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hv
          exact x.2⟩⟩
      have hf : Function.Bijective f := by
        refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective
          (congrArg Subtype.val h)), fun ⟨e, he⟩ ↦ ?_⟩
        obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩, ⟨b, hall b (Sym2.mem_mk_right a b)⟩),
            mem_edgeFinset.mpr (show (G.induce (B : Set V)).Adj _ _ from
              mem_edgeFinset.mp heG)⟩, rfl⟩
      have hcard := Fintype.card_of_bijective hf
      rw [Fintype.card_coe, Fintype.card_coe] at hcard
      exact hcard.symm
    rw [hbij]
    exact planar_induce_edge_bound hP B
  have hlower : matchingSize G ≤ E_AA.card + B.card := by
    have hMe : M.edgeSet.toFinset.card = M.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [← hmax, ← hMe]
    let M_AA := M.edgeSet.toFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A
    let M_B := M.edgeSet.toFinset.filter fun e ↦ ∃ v ∈ e, v ∈ B
    have hM_split : M.edgeSet.toFinset.card ≤ M_AA.card + M_B.card := by
      have hsub : M.edgeSet.toFinset ⊆ M_AA ∪ M_B := by
        intro e he
        by_cases hall : ∀ v ∈ e, v ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hall⟩)
        · push Not at hall
          obtain ⟨v, hv, hvnotA⟩ := hall
          have hvB : v ∈ B := by
            have := Finset.mem_union.mp (hAB_univ.symm ▸ Finset.mem_univ v)
            exact this.resolve_left hvnotA
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, v, hv, hvB⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hM_AA_le : M_AA.card ≤ E_AA.card :=
      Finset.card_le_card fun e he ↦ by
        obtain ⟨heM, hall⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr
          ⟨mem_edgeFinset.mpr (M.edgeSet_subset (Set.mem_toFinset.mp heM)), hall⟩
    have hM_B_le : M_B.card ≤ B.card := by
      have hex : ∀ e : M_B, ∃ v, v ∈ e.1 ∧ v ∈ B := fun e ↦ (Finset.mem_filter.mp e.2).2
      let pick : M_B → B := fun e ↦ ⟨Classical.choose (hex e), (Classical.choose_spec (hex e)).2⟩
      have hpick_inj : Function.Injective pick := by
        intro e₁ e₂ h
        have hv1 : (pick e₁).1 ∈ e₁.1 := (Classical.choose_spec (hex e₁)).1
        have hv2 : (pick e₁).1 ∈ e₂.1 := congrArg Subtype.val h ▸ (Classical.choose_spec (hex e₂)).1
        have hM1 : e₁.1 ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp e₁.2).1
        have hM2 : e₂.1 ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp e₂.2).1
        apply Subtype.ext
        rcases e₁ with ⟨e₁, _⟩
        rcases e₂ with ⟨e₂, _⟩
        dsimp only at hv1 hv2 hM1 hM2 ⊢
        induction e₁ using Sym2.ind with
        | _ a b =>
          induction e₂ using Sym2.ind with
          | _ c d =>
            have hab : M.Adj a b := hM1
            have hcd : M.Adj c d := hM2
            rcases Sym2.mem_iff.mp hv1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hv2 with h2 | h2
            · have hac : a = c := h1.symm.trans h2
              subst hac; rw [(hM (M.edge_vert hab)).unique hab hcd]
            · have had : a = d := h1.symm.trans h2
              subst had; rw [(hM (M.edge_vert hab)).unique hab hcd.symm, Sym2.eq_swap]
            · have hbc : b = c := h1.symm.trans h2
              subst hbc; rw [(hM (M.edge_vert hab.symm)).unique hab.symm hcd, Sym2.eq_swap]
            · have hbd : b = d := h1.symm.trans h2
              subst hbd; rw [(hM (M.edge_vert hab.symm)).unique hab.symm hcd.symm]
      have hcard := Fintype.card_le_of_injective pick hpick_inj
      rw [Fintype.card_coe, Fintype.card_coe] at hcard
      exact hcard
    omega
  let S : Finset V := M.verts.toFinset
  let S_A : Finset V := S ∩ A
  let S_B : Finset V := S ∩ B
  let U_B : Finset V := B \ S
  have hS_card : S_A.card + S_B.card = 2 * matchingSize G := by
    have hU : S_A ∪ S_B = S := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, S_A, S_B]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        rcases Finset.mem_union.mp (hAB_univ.symm ▸ Finset.mem_univ u) with hA | hB
        · exact Or.inl ⟨hu, hA⟩
        · exact Or.inr ⟨hu, hB⟩
    have hD : Disjoint S_A S_B := hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hD, hU, ← hmax,
      ← isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM, ← Set.ncard_coe_finset S,
      Set.coe_toFinset]
  have hB_card : B.card = S_B.card + U_B.card := by
    have hU : S_B ∪ U_B = B := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, S_B, U_B]
      tauto
    have hD : Disjoint S_B U_B := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_inter.mp hu1).1
    rw [← hU, Finset.card_union_of_disjoint hD]
  let E_U_SA := G.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ U_B) ∧ (∃ v ∈ e, v ∈ S_A)
  let E_U_SB := G.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ U_B) ∧ (∃ v ∈ e, v ∈ S_B)
  have h5UB : 5 * U_B.card ≤ E_U_SA.card + E_U_SB.card := by
    have hsum_ge : 5 * U_B.card ≤ ∑ u ∈ U_B, G.degree u := by
      calc
        5 * U_B.card = ∑ _ ∈ U_B, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ U_B, G.degree u := Finset.sum_le_sum fun u hu ↦ by
          have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
          have hgt : 4 < G.degree u := (Finset.mem_filter.mp huB).2
          omega
    have hsum_le : ∑ u ∈ U_B, G.degree u ≤ (E_U_SA ∪ E_U_SB).card := by
      let f : (Σ u : U_B, G.neighborFinset u.1) → ↥(E_U_SA ∪ E_U_SB) := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦
        have huv : G.Adj u v := (mem_neighborFinset G u v).mp hv
        have hu_unm : u ∉ M.verts := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Set.mem_toFinset.mpr h)
        have hvS : v ∈ S := by
          rw [Set.mem_toFinset]
          by_contra hnv
          exact not_adj_of_notMem_max_matching hM hmax huv hu_unm hnv
        ⟨s(u, v), by
          rcases Finset.mem_union.mp (hAB_univ.symm ▸ Finset.mem_univ v) with hvA | hvB
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨mem_edgeFinset.mpr huv, ⟨u, Sym2.mem_mk_left u v, hu⟩,
                ⟨v, Sym2.mem_mk_right u v, Finset.mem_inter.mpr ⟨hvS, hvA⟩⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨mem_edgeFinset.mpr huv, ⟨u, Sym2.mem_mk_left u v, hu⟩,
                ⟨v, Sym2.mem_mk_right u v, Finset.mem_inter.mpr ⟨hvS, hvB⟩⟩⟩)⟩
      have hf : Function.Injective f := by
        rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ h
        have hval : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · have hv₁S : v₁ ∈ S := by
            rw [Set.mem_toFinset]
            by_contra hnv
            exact not_adj_of_notMem_max_matching hM hmax ((mem_neighborFinset G u₁ v₁).mp hv₁)
              (fun hm ↦ (Finset.mem_sdiff.mp hu₁).2 (Set.mem_toFinset.mpr hm)) hnv
          exact False.elim ((Finset.mem_sdiff.mp hu₂).2 hv₁S)
      have hcard := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_sigma, Fintype.card_coe, G.card_neighborFinset_eq_degree] at hcard
      rwa [Finset.sum_coe_sort U_B (fun u ↦ G.degree u)] at hcard
    exact hsum_ge.trans (hsum_le.trans (Finset.card_union_le _ _))
  have hE_USB_le : E_U_SB.card ≤ E_BB.card := by
    refine Finset.card_le_card fun e he ↦ ?_
    obtain ⟨heG, ⟨u, hu, huUB⟩, ⟨v, hv, hvSB⟩⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨heG, fun w hw ↦ ?_⟩
    have huv : u ≠ v := fun h ↦ (Finset.mem_sdiff.mp huUB).2 (h ▸ (Finset.mem_inter.mp hvSB).1)
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact False.elim (huv rfl)
      · rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact (Finset.mem_sdiff.mp huUB).1
        · exact (Finset.mem_inter.mp hvSB).2
      · rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact (Finset.mem_inter.mp hvSB).2
        · exact (Finset.mem_sdiff.mp huUB).1
      · exact False.elim (huv rfl)
  have hdisj_AA_USA : Disjoint E_AA E_U_SA := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨_, ⟨u, hu, huUB⟩, _⟩ := Finset.mem_filter.mp he2
    have huA : u ∈ A := (Finset.mem_filter.mp he1).2 u hu
    exact Finset.disjoint_left.mp hAB_disj huA (Finset.mem_sdiff.mp huUB).1
  have hAA_USA_le : E_AA.card + E_U_SA.card ≤ 4 * S_A.card := by
    rw [← Finset.card_union_of_disjoint hdisj_AA_USA]
    have h1 : (E_AA ∪ E_U_SA).card ≤ ∑ v ∈ S_A, G.degree v := by
      have hex : ∀ e : ↥(E_AA ∪ E_U_SA), ∃ v w : V, s(v, w) = e.1 ∧ v ∈ S_A ∧ G.Adj v w := by
        rintro ⟨e, he⟩
        rcases Finset.mem_union.mp he with he1 | he2
        · obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he1
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := mem_edgeFinset.mp heG
            by_cases ha : a ∈ M.verts
            · exact ⟨a, b, rfl, Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr ha,
                hall a (Sym2.mem_mk_left a b)⟩, hab⟩
            · have hb : b ∈ M.verts := by
                by_contra hnb
                exact not_adj_of_notMem_max_matching hM hmax hab ha hnb
              exact ⟨b, a, Sym2.eq_swap, Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr hb,
                hall b (Sym2.mem_mk_right a b)⟩, hab.symm⟩
        · obtain ⟨heG, _, ⟨v, hv, hvSA⟩⟩ := Finset.mem_filter.mp he2
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := mem_edgeFinset.mp heG
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact ⟨v, b, rfl, hvSA, hab⟩
            · exact ⟨v, a, Sym2.eq_swap, hvSA, hab.symm⟩
      let pick : ↥(E_AA ∪ E_U_SA) → Σ v : S_A, G.neighborFinset v.1 := fun e ↦
        let v := Classical.choose (hex e)
        let w := Classical.choose (Classical.choose_spec (hex e))
        have hspec := Classical.choose_spec (Classical.choose_spec (hex e))
        ⟨⟨v, hspec.2.1⟩, ⟨w, (mem_neighborFinset G v w).mpr hspec.2.2⟩⟩
      have hpick_inj : Function.Injective pick := by
        intro e₁ e₂ h
        have h1 : s((pick e₁).1.1, (pick e₁).2.1) = e₁.1 :=
          (Classical.choose_spec (Classical.choose_spec (hex e₁))).1
        have h2 : s((pick e₂).1.1, (pick e₂).2.1) = e₂.1 :=
          (Classical.choose_spec (Classical.choose_spec (hex e₂))).1
        apply Subtype.ext
        rw [← h1, ← h2, h]
      have hcard := Fintype.card_le_of_injective pick hpick_inj
      simp only [Fintype.card_sigma, Fintype.card_coe, G.card_neighborFinset_eq_degree] at hcard
      rwa [Finset.sum_coe_sort S_A (fun v ↦ G.degree v)] at hcard
    have h2 : ∑ v ∈ S_A, G.degree v ≤ 4 * S_A.card := by
      calc
        ∑ v ∈ S_A, G.degree v ≤ ∑ _ ∈ S_A, 4 := Finset.sum_le_sum fun v hv ↦
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        _ = 4 * S_A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact h1.trans h2
  constructor
  · have h1 : (matchingSize G : ℝ) ≤ (E_AA.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hlower
    have h2 : (E_BB.card : ℝ) ≤ 3 * (B.card : ℝ) := by exact_mod_cast hE_BB_le
    linarith
  · have h1 : (E_AA.card : ℝ) + (E_U_SA.card : ℝ) ≤ 4 * (S_A.card : ℝ) := by
      exact_mod_cast hAA_USA_le
    have h2 : 5 * (U_B.card : ℝ) ≤ (E_U_SA.card : ℝ) + (E_U_SB.card : ℝ) := by
      exact_mod_cast h5UB
    have h3 : (E_U_SB.card : ℝ) ≤ (E_BB.card : ℝ) := by exact_mod_cast hE_USB_le
    have h4 : (B.card : ℝ) = (S_B.card : ℝ) + (U_B.card : ℝ) := by exact_mod_cast hB_card
    have h5 : (S_A.card : ℝ) + (S_B.card : ℝ) = 2 * (matchingSize G : ℝ) := by
      exact_mod_cast hS_card
    have hUB_nonneg : (0 : ℝ) ≤ (U_B.card : ℝ) := Nat.cast_nonneg _
    have hm_nonneg : (0 : ℝ) ≤ (matchingSize G : ℝ) := Nat.cast_nonneg _
    linarith

end VorotnikovaEstimator

end Papers.arxiv_2011_11706
