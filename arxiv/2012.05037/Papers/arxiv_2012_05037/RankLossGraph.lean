module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Tamás Schwarcz, "Rainbow
   and monochromatic circuits and cuts in binary matroids", arXiv:2012.05037,
   https://arxiv.org/abs/2012.05037v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.MatroidColoring.ListColoring
public import PaperLib.Optimization.Combinatorial.SpanningTree

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Bipartite Chain-Tail Cographic Construction for Rank Loss

This module develops under standard Lean axioms the binary, simple, cographic, elementary-cut,
and `2`-connected matroid infrastructure on `SimpleGraph.graphicMatroid`, together with the
explicit bipartite chain-tail graph family $G^j_q$ and its cographic matroid family used to prove
unavoidable constant-fraction rank loss in rainbow circuit-free colorings with color classes of
size at most `3`.

## Main declarations

* **Graphic and cographic matroid properties**:
  `Papers.arxiv_2012_05037.graphicMatroid_finite`, `Papers.arxiv_2012_05037.edgeCut`,
  `Papers.arxiv_2012_05037.graphicMatroid_simple`,
  `Papers.arxiv_2012_05037.graphicMatroid_loopless`,
  `Papers.arxiv_2012_05037.graphicMatroid_isBinary`,
  `Papers.arxiv_2012_05037.graphicMatroid_dual_isBinary`,
  `Papers.arxiv_2012_05037.graphicMatroid_dual_isCircuit_edgeCut`,
  `Papers.arxiv_2012_05037.graphicMatroid_connected_of_induce_ne_connected`,
  `Papers.arxiv_2012_05037.graphicMatroid_dual_connected_of_induce_ne_connected`.
* **Bipartite chain-tail graph $G^j_q$ and spanning-tree decomposition**:
  `Papers.arxiv_2012_05037.RankLossVertex`, `Papers.arxiv_2012_05037.rankLossGraph`,
  `Papers.arxiv_2012_05037.rankLossColor`, `Papers.arxiv_2012_05037.rankLossColor_ne_of_adj`,
  `Papers.arxiv_2012_05037.rankLossTreeLeft`, `Papers.arxiv_2012_05037.rankLossTreeRight`,
  `Papers.arxiv_2012_05037.isSpanningTree_rankLossTreeLeft`,
  `Papers.arxiv_2012_05037.isSpanningTree_rankLossTreeRight`,
  `Papers.arxiv_2012_05037.ncard_edgeSet_rankLossGraph`,
  `Papers.arxiv_2012_05037.rankLossGraph_induce_ne_connected`.
* **Cographic matroid and elementary-cut family**:
  `Papers.arxiv_2012_05037.rankLossMatroid`, `Papers.arxiv_2012_05037.rankLossCuts`,
  `Papers.arxiv_2012_05037.rankLossMatroid_colorable_two`,
  `Papers.arxiv_2012_05037.rankLossMatroid_connected`,
  `Papers.arxiv_2012_05037.rank_rankLossMatroid`, `Papers.arxiv_2012_05037.ncard_rankLossCuts`,
  `Papers.arxiv_2012_05037.starCut`, `Papers.arxiv_2012_05037.connCut`,
  `Papers.arxiv_2012_05037.isCircuit_of_mem_rankLossCuts`,
  `Papers.arxiv_2012_05037.ncard_inter_le_one_of_mem_rankLossCuts`,
  `Papers.arxiv_2012_05037.ncard_rankLossCuts_two_le_inter_le`,
  `Papers.arxiv_2012_05037.ncard_rankLossCuts_two_le_inter_le_eq`.

## Source correspondence

In `binary_matroids.tex`:
* Preliminaries (Section 2, lines 239--260) and Section 4.3: simple graphic
  matroids, binary representations of graphic and cographic matroids, elementary cuts as circuits
  of the cographic matroid, and `2`-vertex-connectivity.
* Proof of Corollary 8 (`\corrank`, Section 4.2, lines 468--494 and ):
  explicit construction of $G^j_q$ from $q$ copies of $K_{3,4}$ linked by `{w_i v_{i+1},
  z_i u_{i+1}}` and $j$ tail vertices attached to `{w_q, z_q}`, decomposition of $G^j_q$ into two
  edge-disjoint spanning trees, `2`-coverability, connectivity, rank $7q + j - 1$, and the circuit
  family $\mathcal{C}$ of size $8q + j - 1$ satisfying the $g = 4$ intersection bounds of
  .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_05037

open Set Function SimpleGraph
open scoped BigOperators Matroid

/-! ### 1. Binary, Simple, Cographic, and Connectivity Properties of `SimpleGraph.graphicMatroid` -/

section GraphicMatroidProperties

variable {V : Type*}

/-- On a finite vertex type, the graphic matroid `G.graphicMatroid` is finite. -/
theorem graphicMatroid_finite [Finite V] (G : SimpleGraph V) : G.graphicMatroid.Finite :=
  ⟨Set.toFinite G.edgeSet⟩

/-- For any simple graph `G`, the graphic matroid `G.graphicMatroid` is simple. -/
theorem graphicMatroid_simple (G : SimpleGraph V) : G.graphicMatroid.Simple := by
  classical
  refine ⟨fun I hIG hcard ↦ ⟨hIG, fun v c hc ↦ ?_⟩⟩
  have hsub : (c.edges.toFinset : Set (Sym2 V)) ⊆ I := fun e he ↦
    ((edgeSet_fromEdgeSet I) ▸ c.edges_subset_edgeSet (List.mem_toFinset.mp he)).1
  have hlen : 3 ≤ c.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, c.length_edges]; exact hc.three_le_length
  have hle : (c.edges.toFinset.card : ℕ∞) ≤ 2 := by
    rw [← Set.encard_coe_eq_coe_finsetCard]; exact (Set.encard_le_encard hsub).trans hcard
  norm_cast at hle; omega

/-- For any simple graph `G`, the graphic matroid `G.graphicMatroid` is loopless. -/
theorem graphicMatroid_loopless (G : SimpleGraph V) : G.graphicMatroid.Loopless := by
  have := graphicMatroid_simple G; infer_instance

private noncomputable def edgeBoundary (V : Type*) : Sym2 V → (V →₀ ZMod 2) :=
  Sym2.lift ⟨fun u v ↦ Finsupp.single u 1 + Finsupp.single v 1, fun _ _ ↦ add_comm _ _⟩

private lemma edgeBoundary_mk (u v : V) :
    edgeBoundary V s(u, v) = Finsupp.single u 1 + Finsupp.single v 1 := rfl

private lemma finsupp_single_add_self_zmod_two (v : V) :
    Finsupp.single v (1 : ZMod 2) + Finsupp.single v 1 = 0 := by
  rw [← Finsupp.single_add, show (1 : ZMod 2) + 1 = 0 by decide, Finsupp.single_zero]

private lemma edgeBoundary_apply_of_not_isDiag [DecidableEq V] {e : Sym2 V} (he : ¬ e.IsDiag)
    (w : V) : edgeBoundary V e w = if w ∈ e then 1 else 0 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    rw [edgeBoundary_mk, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Sym2.mem_iff]
    by_cases hwu : w = u
    · subst hwu; simp [huv, Ne.symm huv]
    · by_cases hwv : w = v
      · subst hwv; simp [huv, Ne.symm huv]
      · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]

private lemma sum_toFinset_of_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {l : List α} (hl : l.Nodup) (f : α → M) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hl.1), ih hl.2]

private lemma walk_edges_sum_edgeBoundary {H : SimpleGraph V} {x y : V} (p : H.Walk x y) :
    (p.edges.map (edgeBoundary V)).sum = Finsupp.single x 1 + Finsupp.single y 1 := by
  induction p with
  | nil => simp [finsupp_single_add_self_zmod_two]
  | @cons u z w _ q ih =>
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, edgeBoundary_mk, ih]
    calc (Finsupp.single u (1 : ZMod 2) + Finsupp.single z 1) +
            (Finsupp.single z 1 + Finsupp.single w 1)
        = Finsupp.single u 1 + (Finsupp.single z 1 + Finsupp.single z 1) + Finsupp.single w 1 := by
          abel
      _ = Finsupp.single u 1 + Finsupp.single w 1 := by
          rw [finsupp_single_add_self_zmod_two, add_zero]

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> [exact (hx rfl).elim; rfl]

private lemma isAcyclic_iff_linearIndependent_edgeBoundary {G : SimpleGraph V}
    {I : Set (Sym2 V)} (hIG : I ⊆ G.edgeSet) :
    (fromEdgeSet I).IsAcyclic ↔ LinearIndependent (ZMod 2) (fun x : I ↦ edgeBoundary V x.1) := by
  classical
  refine ⟨fun hA ↦ linearIndependent_iff'.mpr fun s g hsum x₀ hx₀s ↦ by_contra fun hx₀_ne ↦ ?_,
    fun hli v c hc ↦ ?_⟩
  · let s' : Finset I := s.filter fun x ↦ g x ≠ 0
    have hsum_s' : ∑ x ∈ s', edgeBoundary V x.1 = 0 := by
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun x ↦ g x ≠ 0)]
      have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ g x ≠ 0), g x • edgeBoundary V x.1 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_smul]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hx).2, one_smul]
    let S : Finset (Sym2 V) := s'.image Subtype.val
    have hsum_S : ∑ e ∈ S, edgeBoundary V e = 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]; exact hsum_s'
    have hSI : (S : Set (Sym2 V)) ⊆ I := fun e he ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); exact x.2
    have hSG : (S : Set (Sym2 V)) ⊆ G.edgeSet := hSI.trans hIG
    have he₀S : x₀.1 ∈ S :=
      Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨hx₀s, hx₀_ne⟩)
    let U : Set V := {v : V | ∃ e ∈ S, v ∈ e}
    have hU_fin : U.Finite := by
      rw [show U = ⋃ e ∈ (S : Set (Sym2 V)), {v : V | v ∈ e} by ext v; simp [U]]
      refine S.finite_toSet.biUnion fun e _ ↦ ?_
      induction e using Sym2.inductionOn with | _ u v =>
        rw [show {w : V | w ∈ s(u, v)} = ({u, v} : Set V) by ext w; simp [Sym2.mem_iff]]
        exact (Set.finite_singleton v).insert u
    have hU_ne : U.Nonempty := by
      rcases x₀ with ⟨e₀, _⟩; induction e₀ using Sym2.inductionOn with
      | _ u v => exact ⟨u, s(u, v), he₀S, Sym2.mem_mk_left u v⟩
    let _ : Fintype U := hU_fin.fintype
    have : Nonempty U := hU_ne.to_subtype
    let F := fromEdgeSet (S : Set (Sym2 V))
    let H : SimpleGraph U := F.induce U
    have hH_acyc : H.IsAcyclic :=
      (hA.anti (fromEdgeSet_mono hSI)).comap (Embedding.induce (G := F) U).toHom
        (Embedding.induce (G := F) U).injective
    obtain ⟨⟨w, hwU⟩, hdeg⟩ := hH_acyc.exists_degree_le_one
    rw [← H.card_neighborFinset_eq_degree] at hdeg
    have ⟨e₁, he₁S, hw_e₁⟩ := hwU
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hw_e₁
    have hwz_ne : w ≠ z := by
      simpa [Sym2.mk_isDiag_iff] using G.not_isDiag_of_mem_edgeSet (hSG he₁S)
    have hzU : z ∈ U := ⟨s(w, z), he₁S, Sym2.mem_mk_right w z⟩
    have hadj_wz : H.Adj ⟨w, hwU⟩ ⟨z, hzU⟩ := (fromEdgeSet_adj _).mpr ⟨he₁S, hwz_ne⟩
    have huniq : ∀ e ∈ S, e ≠ s(w, z) → w ∉ e := fun e heS hne hwe ↦ by
      obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.mp hwe
      have hwz'_ne : w ≠ z' := by
        simpa [Sym2.mk_isDiag_iff] using G.not_isDiag_of_mem_edgeSet (hSG heS)
      have hz'U : z' ∈ U := ⟨s(w, z'), heS, Sym2.mem_mk_right w z'⟩
      have hadj_wz' : H.Adj ⟨w, hwU⟩ ⟨z', hz'U⟩ := (fromEdgeSet_adj _).mpr ⟨heS, hwz'_ne⟩
      have heq_z : (⟨z', hz'U⟩ : U) = ⟨z, hzU⟩ :=
        Finset.card_le_one.mp hdeg ⟨z', hz'U⟩ ((H.mem_neighborFinset _ _).mpr hadj_wz')
          ⟨z, hzU⟩ ((H.mem_neighborFinset _ _).mpr hadj_wz)
      exact hne (congrArg (fun u : U ↦ s(w, u.1)) heq_z)
    have hsum_apply : ∀ T : Finset (Sym2 V),
        (∑ e ∈ T, edgeBoundary V e) w = ∑ e ∈ T, edgeBoundary V e w := by
      intro T; induction T using Finset.cons_induction <;> simp [*]
    have heval : (∑ e ∈ S, edgeBoundary V e) w = 1 := by
      rw [hsum_apply, Finset.sum_eq_single s(w, z)]
      · rw [edgeBoundary_apply_of_not_isDiag (G.not_isDiag_of_mem_edgeSet (hSG he₁S)),
          ite_eq_left_iff.mpr fun hnot ↦ (hnot (Sym2.mem_mk_left w z)).elim]
      · intro e heS hne
        rw [edgeBoundary_apply_of_not_isDiag (G.not_isDiag_of_mem_edgeSet (hSG heS)),
          ite_eq_right_iff.mpr fun hwe ↦ (huniq e heS hne hwe).elim]
      · exact fun hnot ↦ (hnot he₁S).elim
    rw [hsum_S, Finsupp.zero_apply] at heval
    exact zero_ne_one heval
  · have hmemI : ∀ e ∈ c.edges.toFinset, e ∈ I := fun e he ↦
      ((edgeSet_fromEdgeSet I) ▸ c.edges_subset_edgeSet (List.mem_toFinset.mp he)).1
    let f : {e // e ∈ c.edges.toFinset} → I := fun e ↦ ⟨e.1, hmemI e.1 e.2⟩
    let s : Finset I := c.edges.toFinset.attach.image f
    have hf_inj : ∀ a ∈ c.edges.toFinset.attach, ∀ b ∈ c.edges.toFinset.attach,
        f a = f b → a = b := fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hsum0 : ∑ x ∈ s, (1 : ZMod 2) • edgeBoundary V x.1 = 0 := by
      simp only [one_smul, s, Finset.sum_image hf_inj]
      change ∑ x ∈ c.edges.toFinset.attach, edgeBoundary V x.1 = 0
      rw [Finset.sum_attach c.edges.toFinset (edgeBoundary V),
        sum_toFinset_of_nodup hc.edges_nodup, walk_edges_sum_edgeBoundary,
        finsupp_single_add_self_zmod_two]
    have hne : c.edges ≠ [] := fun hemp ↦ by
      have hlen := hc.three_le_length; rw [← c.length_edges, hemp, List.length_nil] at hlen; omega
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil c.edges hne
    have he₀_tf : e₀ ∈ c.edges.toFinset := List.mem_toFinset.mpr he₀
    have hx₀s : f ⟨e₀, he₀_tf⟩ ∈ s := Finset.mem_image_of_mem f (Finset.mem_attach _ _)
    exact one_ne_zero (linearIndependent_iff'.mp hli s (fun _ ↦ 1) hsum0 _ hx₀s)

/-- The graphic matroid `G.graphicMatroid` of any simple graph `G` is binary. -/
theorem graphicMatroid_isBinary (G : SimpleGraph V) : G.graphicMatroid.IsBinary := by
  rw [Matroid.isBinary_iff]
  refine Matroid.IsRepresentableOver.of_vectorMatroid (v := edgeBoundary V) ?_
  refine Matroid.ext_indep rfl fun I hIG ↦ ?_
  rw [graphicMatroid_ground] at hIG
  rw [graphicMatroid_indep_iff, Matroid.vectorMatroid_indep_iff]
  change (I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsAcyclic) ↔
    (I ⊆ G.edgeSet ∧ LinearIndependent (ZMod 2) (fun x : I ↦ edgeBoundary V x.1))
  rw [and_iff_right hIG, and_iff_right hIG]
  exact isAcyclic_iff_linearIndependent_edgeBoundary hIG

/-- On a finite vertex type, the cographic matroid `G.graphicMatroid✶` of any simple graph `G` is
binary. -/
theorem graphicMatroid_dual_isBinary [Finite V] (G : SimpleGraph V) :
    G.graphicMatroid✶.IsBinary := by
  have := graphicMatroid_finite G; exact (graphicMatroid_isBinary G).dual

/-- The edge cut `δ_G(A)` of a vertex subset `A : Set V` in `G : SimpleGraph V`, consisting of all
edges of `G` with one endpoint in `A` and the other outside `A`. -/
def edgeCut (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)}

/-- Definitional formula for `edgeCut`. -/
theorem edgeCut_def (G : SimpleGraph V) (A : Set V) :
    edgeCut G A = {e ∈ G.edgeSet | ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)} := rfl

@[simp, grind =]
theorem mem_edgeCut_iff {G : SimpleGraph V} {A : Set V} {e : Sym2 V} :
    e ∈ edgeCut G A ↔ e ∈ G.edgeSet ∧ ∃ u ∈ A, ∃ v ∉ A, e = s(u, v) := Iff.rfl

/-- Every edge in `edgeCut G A` belongs to `G.edgeSet`. -/
theorem edgeCut_subset_edgeSet (G : SimpleGraph V) (A : Set V) :
    edgeCut G A ⊆ G.edgeSet := fun _ h ↦ h.1

private lemma graphicMatroid_spanning_iff_connected {G : SimpleGraph V} (hG : G.Connected)
    {F : Set (Sym2 V)} (hFG : F ⊆ G.edgeSet) :
    G.graphicMatroid.Spanning F ↔ (fromEdgeSet F).Connected := by
  have := hG.nonempty
  refine ⟨fun hsp ↦ ?_, fun hconn ↦ ?_⟩
  · obtain ⟨B, hB, hBF⟩ := hsp.exists_isBase_subset
    exact (hG.graphicMatroid_isBase_iff.mp hB).2.connected.mono (fromEdgeSet_mono hBF)
  · obtain ⟨B, hB⟩ := G.graphicMatroid.exists_isBasis F hFG
    have hBi := G.graphicMatroid_indep_iff.mp hB.indep
    have hBbase : G.graphicMatroid.IsBase B := by
      rw [G.graphicMatroid_isBase_iff]
      refine ⟨hBi.1, hBi.2, ?_⟩
      have hF_le_B : ∀ u v : V, (fromEdgeSet F).Adj u v → (fromEdgeSet B).Reachable u v :=
        fun u v hadj ↦ by_contra fun hnotR ↦ by
          have heF : s(u, v) ∈ F := ((fromEdgeSet_adj F).mp hadj).1
          have heB : s(u, v) ∉ B := fun hm ↦
            hnotR (Adj.reachable ((fromEdgeSet_adj B).mpr ⟨hm, hadj.ne⟩))
          have hins : G.graphicMatroid.Indep (insert s(u, v) B) := by
            rw [G.graphicMatroid_indep_iff]
            refine ⟨Set.insert_subset (hFG heF) hBi.1, ?_⟩
            rw [Set.insert_eq, fromEdgeSet_union, sup_comm]
            exact hBi.2.sup_edge_of_not_reachable hnotR
          exact heB (hB.mem_of_insert_indep heF hins)
      have hwalk : ∀ u v : V, (fromEdgeSet F).Walk u v → (fromEdgeSet B).Reachable u v := by
        intro u v w
        induction w with
        | nil => rfl
        | cons hadj _ ih => exact (hF_le_B _ _ hadj).trans ih
      have hBF_reach : (fromEdgeSet B).Reachable = (fromEdgeSet F).Reachable := by
        ext u v; exact ⟨fun hr ↦ hr.mono (fromEdgeSet_mono hB.subset), fun ⟨w⟩ ↦ hwalk u v w⟩
      rw [hBF_reach, (preconnected_iff_reachable_eq_top _).mp hconn.preconnected,
        (preconnected_iff_reachable_eq_top G).mp hG.preconnected]
    exact hBbase.spanning.superset hB.subset hFG

/-- **Elementary Cut (Bond) Criterion**: if `G` is connected and `A` and `Set.univ \ A` are both
nonempty and induce connected subgraphs of `G`, then `edgeCut G A` is a cocircuit of
`G.graphicMatroid` (equivalently, a circuit of the cographic matroid `G.graphicMatroid✶`). -/
theorem graphicMatroid_isCocircuit_edgeCut {G : SimpleGraph V} (hG : G.Connected)
    {A : Set V} (hA : A.Nonempty) (hAc : (Set.univ \ A).Nonempty)
    (hA_conn : (G.induce A).Connected) (hAc_conn : (G.induce (Set.univ \ A)).Connected) :
    G.graphicMatroid.IsCocircuit (edgeCut G A) := by
  rw [Matroid.isCocircuit_iff_minimal_compl_nonspanning', minimal_subset_iff]
  refine ⟨⟨?_, edgeCut_subset_edgeSet G A⟩, fun X ⟨hX_nosp, _⟩ hX_sub ↦ Subset.antisymm ?_ hX_sub⟩
  · rw [graphicMatroid_ground, graphicMatroid_spanning_iff_connected hG sdiff_subset]
    intro hconn_compl
    obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hAc
    obtain ⟨w⟩ := hconn_compl.preconnected a b
    obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart A ha hb.2
    have hm := edgeSet_fromEdgeSet_of_subset (G := G) sdiff_subset ▸ d.edge_mem
    exact hm.2 ⟨hm.1, d.fst, hd1, d.snd, hd2, rfl⟩
  · by_contra hnot
    obtain ⟨e₀, he₀_cut, he₀X⟩ := Set.not_subset.mp hnot
    obtain ⟨he₀G, u₀, hu₀A, v₀, hv₀A, rfl⟩ := mem_edgeCut_iff.mp he₀_cut
    apply hX_nosp
    rw [graphicMatroid_ground, graphicMatroid_spanning_iff_connected hG sdiff_subset]
    let H : SimpleGraph V := fromEdgeSet (G.edgeSet \ X)
    have hH_adj_A : ∀ {x y : A}, (G.induce A).Adj x y → H.Adj x.1 y.1 := fun {x y} hadj ↦ by
      have hGxy : G.Adj x.1 y.1 := hadj
      have hnot_cut : s(x.1, y.1) ∉ edgeCut G A := by
        rintro ⟨_, u, _, v, hvA, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvA y.2; exact hvA x.2]
      exact (fromEdgeSet_adj _).mpr
        ⟨⟨G.mem_edgeSet.mpr hGxy, fun hX ↦ hnot_cut (hX_sub hX)⟩, hGxy.ne⟩
    have hH_reach_A : ∀ x : A, H.Reachable u₀ x.1 := fun x ↦
      let ⟨w⟩ := hA_conn.preconnected ⟨u₀, hu₀A⟩ x
      (w.map ⟨Subtype.val, fun h ↦ hH_adj_A h⟩).reachable
    have hH_adj_Ac : ∀ {x y : ↑(Set.univ \ A)}, (G.induce (Set.univ \ A)).Adj x y →
        H.Adj x.1 y.1 := fun {x y} hadj ↦ by
      have hGxy : G.Adj x.1 y.1 := hadj
      have hnot_cut : s(x.1, y.1) ∉ edgeCut G A := by
        rintro ⟨_, u, huA, _, _, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact x.2.2 huA; exact y.2.2 huA]
      exact (fromEdgeSet_adj _).mpr
        ⟨⟨G.mem_edgeSet.mpr hGxy, fun hX ↦ hnot_cut (hX_sub hX)⟩, hGxy.ne⟩
    have hH_reach_Ac : ∀ y : ↑(Set.univ \ A), H.Reachable v₀ y.1 := fun y ↦
      let ⟨w⟩ := hAc_conn.preconnected ⟨v₀, ⟨trivial, hv₀A⟩⟩ y
      (w.map ⟨Subtype.val, fun h ↦ hH_adj_Ac h⟩).reachable
    have hadj_bridge : H.Adj u₀ v₀ :=
      (fromEdgeSet_adj _).mpr ⟨⟨he₀G, he₀X⟩, (G.mem_edgeSet.mp he₀G).ne⟩
    refine (connected_iff_exists_forall_reachable H).mpr ⟨u₀, fun z ↦ ?_⟩
    by_cases hzA : z ∈ A
    · exact hH_reach_A ⟨z, hzA⟩
    · exact hadj_bridge.reachable.trans (hH_reach_Ac ⟨z, ⟨trivial, hzA⟩⟩)

/-- Dual-circuit form of `graphicMatroid_isCocircuit_edgeCut`: `edgeCut G A` is a circuit of the
cographic matroid `G.graphicMatroid✶`. -/
theorem graphicMatroid_dual_isCircuit_edgeCut {G : SimpleGraph V} (hG : G.Connected)
    {A : Set V} (hA : A.Nonempty) (hAc : (Set.univ \ A).Nonempty)
    (hA_conn : (G.induce A).Connected) (hAc_conn : (G.induce (Set.univ \ A)).Connected) :
    G.graphicMatroid✶.IsCircuit (edgeCut G A) :=
  graphicMatroid_isCocircuit_edgeCut hG hA hAc hA_conn hAc_conn

private lemma isAcyclic_fromEdgeSet_edges_of_isPath {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : (fromEdgeSet {e | e ∈ p.edges}).IsAcyclic := by
  induction p with
  | nil => simp
  | @cons a b w hadj q ih =>
    rw [Walk.cons_isPath_iff] at hp
    have hset : {e | e ∈ (Walk.cons hadj q).edges} = insert s(a, b) {e | e ∈ q.edges} := by
      ext e; simp
    have hnotR : ¬ (fromEdgeSet {e | e ∈ q.edges}).Reachable a b := by
      rintro ⟨r⟩
      have hadj_a := (fromEdgeSet_adj _).mp (r.adj_snd (Walk.not_nil_of_ne hadj.ne))
      exact hp.2 (q.fst_mem_support_of_mem_edges hadj_a.1)
    rw [hset, Set.insert_eq, fromEdgeSet_union, sup_comm]
    change ((fromEdgeSet {e | e ∈ q.edges}) ⊔ SimpleGraph.edge a b).IsAcyclic
    exact (ih hp.1).sup_edge_of_not_reachable hnotR

/-- **`2`-Vertex-Connectivity Implies Graphic Matroid Connectivity**: if `G` is connected and
deleting any single vertex leaves a connected induced subgraph, then `G.graphicMatroid` is a
connected matroid. -/
theorem graphicMatroid_connected_of_induce_ne_connected {G : SimpleGraph V}
    (hG : G.Connected) (h2 : ∀ v : V, (G.induce {x : V | x ≠ v}).Connected) :
    G.graphicMatroid.Connected := by
  rw [Matroid.connected_iff, graphicMatroid_ground]; intro X hX
  by_cases hXempty : X = ∅
  · exact Or.inl hXempty
  by_cases hXfull : X = G.edgeSet
  · exact Or.inr hXfull
  exfalso
  have hXE : X ⊆ G.edgeSet := hX.subset_ground
  obtain ⟨e₀, he₀X⟩ := Set.nonempty_iff_ne_empty.mpr hXempty
  obtain ⟨f₀, hf₀G, hf₀X⟩ := Set.not_subset.mp fun hsub ↦ hXfull (Subset.antisymm hXE hsub)
  have hno_share : ∀ v : V, ∀ e ∈ X, ∀ f ∈ G.edgeSet \ X, ¬ (v ∈ e ∧ v ∈ f) := by
    rintro v e heX f ⟨hfG, hfX⟩ ⟨hve, hvf⟩
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve; obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have hadj_vu : G.Adj v u := G.mem_edgeSet.mp (hXE heX)
    have hadj_vw : G.Adj v w := G.mem_edgeSet.mp hfG
    have huw : u ≠ w := fun h ↦ hfX (h ▸ heX)
    obtain ⟨w_ind⟩ := (h2 v).preconnected ⟨u, hadj_vu.ne.symm⟩ ⟨w, hadj_vw.ne.symm⟩
    let emb := (Embedding.induce (G := G) {x : V | x ≠ v}).toHom
    have hw_avoid : ∃ W : G.Walk u w, v ∉ W.support := by
      refine ⟨w_ind.map emb, fun hv_mem ↦ ?_⟩
      have hmap := Walk.support_map emb w_ind
      obtain ⟨⟨z, hzv⟩, _, hzv_eq⟩ := List.mem_map.mp (by rwa [← hmap] : v ∈ _)
      exact hzv hzv_eq
    obtain ⟨p, hp, hv_not⟩ := exists_isPath_notMem_support_iff.mpr hw_avoid
    let P₁ : G.Walk v w := Walk.cons hadj_vu p
    let P₂ : G.Walk v u := Walk.cons hadj_vw p.reverse
    have hP₁ : P₁.IsPath := hp.cons hv_not
    have hP₂ : P₂.IsPath := hp.reverse.cons (by simpa using hv_not)
    let c : G.Walk u u := Walk.cons hadj_vu.symm P₂
    have hc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]; refine ⟨hP₂, ?_⟩
      simp only [P₂, Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, not_or]
      refine ⟨fun heq ↦ ?_, fun hmem ↦ hv_not (p.snd_mem_support_of_mem_edges hmem)⟩
      rcases Sym2.eq_iff.mp heq with ⟨huv, _⟩ | ⟨huw', _⟩ <;>
        [exact hadj_vu.ne huv.symm; exact huw huw']
    let C : Set (Sym2 V) := {z | z ∈ c.edges}
    have hCG : C ⊆ G.edgeSet := fun z hz ↦ c.edges_subset_edgeSet hz
    have hC_dep : ¬ G.graphicMatroid.Indep C := by
      rw [G.graphicMatroid_indep_iff, not_and]; intro _ hacyc
      have hmemC : ∀ z ∈ c.edges, z ∈ (fromEdgeSet C).edgeSet :=
        fun z hz ↦ (edgeSet_fromEdgeSet_of_subset hCG).symm ▸ hz
      exact hacyc (c.transfer _ hmemC) (hc.transfer hmemC)
    have hCX_sub : C ∩ X ⊆ {z | z ∈ P₁.edges} := by
      rintro z ⟨hzC, hzX⟩
      simp only [C, c, P₂, Walk.edges_cons, List.mem_cons, Walk.edges_reverse,
        List.mem_reverse, Set.mem_ofPred_eq] at hzC
      simp only [P₁, Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq]
      rcases hzC with rfl | rfl | hzp <;> [exact Or.inl Sym2.eq_swap; exact (hfX hzX).elim;
        exact Or.inr hzp]
    have hCY_sub : C \ X ⊆ {z | z ∈ P₂.edges} := fun z ⟨hzC, hzX⟩ ↦ by
      simp only [C, c, Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq] at hzC
      exact hzC.resolve_left fun h ↦ hzX (h ▸ Sym2.eq_swap ▸ heX)
    exact hC_dep (hX.indep_iff.mpr
      ⟨⟨inter_subset_left.trans hCG,
          (isAcyclic_fromEdgeSet_edges_of_isPath hP₁).anti (fromEdgeSet_mono hCX_sub)⟩,
       ⟨sdiff_subset.trans hCG,
          (isAcyclic_fromEdgeSet_edges_of_isPath hP₂).anti (fromEdgeSet_mono hCY_sub)⟩⟩)
  induction e₀ using Sym2.inductionOn with
  | _ a b =>
    induction f₀ using Sym2.inductionOn with
    | _ x y =>
      let A_X : Set V := {z : V | ∃ e ∈ X, z ∈ e}
      have ha : a ∈ A_X := ⟨s(a, b), he₀X, Sym2.mem_mk_left a b⟩
      have hx : x ∉ A_X := fun ⟨e, heX, hxe⟩ ↦
        hno_share x e heX s(x, y) ⟨hf₀G, hf₀X⟩ ⟨hxe, Sym2.mem_mk_left x y⟩
      obtain ⟨W⟩ := hG.preconnected a x
      obtain ⟨d, -, ⟨e, heX, hde⟩, hd2⟩ := W.exists_boundary_dart A_X ha hx
      have hdX : d.edge ∉ X := fun hm ↦ hd2 ⟨d.edge, hm, Sym2.mem_mk_right d.fst d.snd⟩
      exact hno_share d.fst e heX d.edge ⟨d.edge_mem, hdX⟩ ⟨hde, Sym2.mem_mk_left d.fst d.snd⟩

/-- Dual form of `graphicMatroid_connected_of_induce_ne_connected`: under `2`-vertex-connectivity,
the cographic matroid `G.graphicMatroid✶` is connected. -/
theorem graphicMatroid_dual_connected_of_induce_ne_connected {G : SimpleGraph V}
    (hG : G.Connected) (h2 : ∀ v : V, (G.induce {x : V | x ≠ v}).Connected) :
    G.graphicMatroid✶.Connected :=
  (graphicMatroid_connected_of_induce_ne_connected hG h2).dual

end GraphicMatroidProperties

/-! ### 2. Explicit Construction of the Bipartite Chain-Tail Graph $G^j_q$ and `rankLossMatroid` -/

section RankLossGraphConstruction

/-- Vertex type of the bipartite chain-tail graph $G^j_q$, consisting of `q` copies of the left
shore `Fin 3`, `q` copies of the right shore `Fin 4` (`u_i, v_i, w_i, z_i`), and `j` tail
vertices. -/
inductive RankLossVertex (q j : ℕ) : Type
  /-- Vertex `a : Fin 3` in the size-`3` shore $S_i$ of copy `i : Fin q`. -/
  | copyLeft : Fin q → Fin 3 → RankLossVertex q j
  /-- Vertex `b : Fin 4` in the size-`4` shore $T_i$ of copy `i : Fin q`. -/
  | copyRight : Fin q → Fin 4 → RankLossVertex q j
  /-- Tail vertex `t : Fin j` attached to `{w_q, z_q}` of the final copy. -/
  | tail : Fin j → RankLossVertex q j
  deriving DecidableEq

/-- Canonical equivalence decomposing `RankLossVertex q j` as `(Fin q × Fin 3) ⊕ (Fin q × Fin 4) ⊕
Fin j`. -/
def rankLossVertexEquiv (q j : ℕ) :
    RankLossVertex q j ≃ (Fin q × Fin 3) ⊕ (Fin q × Fin 4) ⊕ Fin j where
  toFun | .copyLeft i a => Sum.inl (i, a) | .copyRight i b => Sum.inr (Sum.inl (i, b))
        | .tail t => Sum.inr (Sum.inr t)
  invFun | Sum.inl (i, a) => .copyLeft i a | Sum.inr (Sum.inl (i, b)) => .copyRight i b
         | Sum.inr (Sum.inr t) => .tail t
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨_, _⟩ | ⟨⟨_, _⟩ | _⟩ <;> rfl

/-- `Fintype` instance on `RankLossVertex q j` via `rankLossVertexEquiv`. -/
instance instFintypeRankLossVertex (q j : ℕ) : Fintype (RankLossVertex q j) :=
  Fintype.ofEquiv _ (rankLossVertexEquiv q j).symm

/-- Exact vertex count `|V(G^j_q)| = 7 * q + j`. -/
@[simp]
theorem card_rankLossVertex (q j : ℕ) : Fintype.card (RankLossVertex q j) = 7 * q + j := by
  rw [Fintype.card_congr (rankLossVertexEquiv q j)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

/-- Named right-shore vertex $u_i$ (`copyRight i 0`) in copy `i : Fin q`. -/
abbrev copyU {q j : ℕ} (i : Fin q) : RankLossVertex q j := .copyRight i 0
/-- Named right-shore vertex $v_i$ (`copyRight i 1`) in copy `i : Fin q`. -/
abbrev copyV {q j : ℕ} (i : Fin q) : RankLossVertex q j := .copyRight i 1
/-- Named right-shore vertex $w_i$ (`copyRight i 2`) in copy `i : Fin q`. -/
abbrev copyW {q j : ℕ} (i : Fin q) : RankLossVertex q j := .copyRight i 2
/-- Named right-shore vertex $z_i$ (`copyRight i 3`) in copy `i : Fin q`. -/
abbrev copyZ {q j : ℕ} (i : Fin q) : RankLossVertex q j := .copyRight i 3

/-- Directed orientation of the edges of $G^j_q$, assigning a unique ordered pair `(x, y)` to each
undirected edge of $G^j_q$. -/
def rankLossStep {q j : ℕ} : RankLossVertex q j → RankLossVertex q j → Prop
  | .copyLeft i _, .copyRight i' _ => i = i'
  | .copyRight i b, .copyRight i' b' =>
      i.1 + 1 = i'.1 ∧ ((b = 2 ∧ b' = 1) ∨ (b = 3 ∧ b' = 0))
  | .tail _, .copyRight i' b' => i'.1 = q - 1 ∧ (b' = 2 ∨ b' = 3)
  | _, _ => False

/-- Decidability of `rankLossStep`. -/
instance instDecidableRelRankLossStep (q j : ℕ) : DecidableRel (@rankLossStep q j) := fun x y ↦ by
  cases x <;> cases y <;> unfold rankLossStep <;> infer_instance

private lemma rankLossStep_asymm {q j : ℕ} {x y : RankLossVertex q j}
    (h : rankLossStep x y) : ¬ rankLossStep y x := by
  intro hyx; cases x <;> cases y <;> simp only [rankLossStep] at h hyx; omega

/-- Proper `2`-coloring of `RankLossVertex q j` certifying bipartiteness of $G^j_q$. -/
def rankLossColor {q j : ℕ} : RankLossVertex q j → Bool
  | .copyLeft i _ => decide (Even i.1)
  | .copyRight i _ => !decide (Even i.1)
  | .tail _ => decide (Even (q - 1))

private lemma rankLossColor_ne_of_step {q j : ℕ} {x y : RankLossVertex q j}
    (h : rankLossStep x y) : rankLossColor x ≠ rankLossColor y := by
  rcases x with ⟨i, _⟩ | ⟨i, _⟩ | _ <;> rcases y with ⟨i', _⟩ | ⟨i', _⟩ | _ <;>
    simp only [rankLossStep] at h
  · subst h; simp [rankLossColor]
  · obtain ⟨hi, _⟩ := h
    have hev : Even i'.1 ↔ ¬ Even i.1 := by rw [← hi, Nat.even_add_one]
    by_cases he : Even i.1 <;> simp [rankLossColor, he, hev]
  · obtain ⟨hi, _⟩ := h; simp [rankLossColor, hi]

/-- The bipartite chain-tail graph $G^j_q$ on `RankLossVertex q j`, formed by `q` copies of
$K_{3,4}$, inter-copy connector pairs `{w_i v_{i+1}, z_i u_{i+1}}`, and `j` tail vertices attached
to `{w_q, z_q}`. -/
def rankLossGraph (q j : ℕ) : SimpleGraph (RankLossVertex q j) where
  Adj x y := rankLossStep x y ∨ rankLossStep y x
  symm := by exact ⟨fun _ _ h ↦ h.symm⟩
  loopless := by
    exact ⟨fun _ h ↦ h.elim (fun hs ↦ rankLossColor_ne_of_step hs rfl)
      (fun hs ↦ rankLossColor_ne_of_step hs rfl)⟩

/-- Decidable adjacency instance for `rankLossGraph q j`. -/
instance instDecidableRelRankLossGraphAdj (q j : ℕ) :
    DecidableRel (rankLossGraph q j).Adj := fun x y ↦ by
  change Decidable (rankLossStep x y ∨ rankLossStep y x); infer_instance

/-- Adjacent vertices in `rankLossGraph q j` receive opposite colors under `rankLossColor`. -/
theorem rankLossColor_ne_of_adj {q j : ℕ} {x y : RankLossVertex q j}
    (h : (rankLossGraph q j).Adj x y) : rankLossColor x ≠ rankLossColor y :=
  h.elim rankLossColor_ne_of_step fun hyx ↦ (rankLossColor_ne_of_step hyx).symm

/-- No three vertices form a triangle in `rankLossGraph q j`. -/
theorem not_adj_of_adj_of_adj_rankLossGraph {q j : ℕ} {x y z : RankLossVertex q j}
    (hxy : (rankLossGraph q j).Adj x y) (hyz : (rankLossGraph q j).Adj y z) :
    ¬ (rankLossGraph q j).Adj x z := by
  intro hxz
  have c1 := rankLossColor_ne_of_adj hxy; have c2 := rankLossColor_ne_of_adj hyz
  have c3 := rankLossColor_ne_of_adj hxz; revert c1 c2 c3
  cases rankLossColor x <;> cases rankLossColor y <;> cases rankLossColor z <;> decide

/-- `rankLossGraph q j` is triangle-free (`CliqueFree 3`). -/
theorem rankLossGraph_cliqueFree_three (q j : ℕ) : (rankLossGraph q j).CliqueFree 3 := by
  intro s ⟨hcl, hcard⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  exact not_adj_of_adj_of_adj_rankLossGraph
    (hcl (by simp) (by simp) hxy) (hcl (by simp) (by simp) hyz) (hcl (by simp) (by simp) hxz)

/-! #### Decomposition of $G^j_q$ into Two Edge-Disjoint Spanning Trees -/

/-- Directed step predicate for the first spanning tree of $G^j_q$. -/
def rankLossLeftStep {q j : ℕ} : RankLossVertex q j → RankLossVertex q j → Prop
  | .copyLeft i a, .copyRight i' b => i = i' ∧ (b.1 = a.1 ∨ b.1 = a.1 + 1)
  | .copyRight i b, .copyRight i' b' => i.1 + 1 = i'.1 ∧ b = 2 ∧ b' = 1
  | .tail _, .copyRight i' b' => i'.1 = q - 1 ∧ b' = 2
  | _, _ => False

/-- Directed step predicate for the second spanning tree of $G^j_q$. -/
def rankLossRightStep {q j : ℕ} : RankLossVertex q j → RankLossVertex q j → Prop
  | .copyLeft i a, .copyRight i' b => i = i' ∧ ¬ (b.1 = a.1 ∨ b.1 = a.1 + 1)
  | .copyRight i b, .copyRight i' b' => i.1 + 1 = i'.1 ∧ b = 3 ∧ b' = 0
  | .tail _, .copyRight i' b' => i'.1 = q - 1 ∧ b' = 3
  | _, _ => False

private lemma rankLossLeftStep_imp_step {q j : ℕ} {x y : RankLossVertex q j}
    (h : rankLossLeftStep x y) : rankLossStep x y := by
  cases x <;> cases y <;> simp only [rankLossLeftStep, rankLossStep] at h ⊢
  exacts [h.1, ⟨h.1, Or.inl ⟨h.2.1, h.2.2⟩⟩, ⟨h.1, Or.inl h.2⟩]

private lemma rankLossRightStep_imp_step {q j : ℕ} {x y : RankLossVertex q j}
    (h : rankLossRightStep x y) : rankLossStep x y := by
  cases x <;> cases y <;> simp only [rankLossRightStep, rankLossStep] at h ⊢
  exacts [h.1, ⟨h.1, Or.inr ⟨h.2.1, h.2.2⟩⟩, ⟨h.1, Or.inr h.2⟩]

private lemma rankLossStep_iff_left_or_right {q j : ℕ} (x y : RankLossVertex q j) :
    rankLossStep x y ↔ rankLossLeftStep x y ∨ rankLossRightStep x y := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim rankLossLeftStep_imp_step rankLossRightStep_imp_step⟩
  cases x <;> cases y <;> simp only [rankLossStep, rankLossLeftStep, rankLossRightStep] at h ⊢
  · tauto
  · rcases h with ⟨hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto
  · rcases h with ⟨hi, rfl | rfl⟩ <;> tauto

private lemma not_rankLossLeftStep_and_rightStep {q j : ℕ} {x y : RankLossVertex q j}
    (hL : rankLossLeftStep x y) (hR : rankLossRightStep x y) : False := by
  cases x <;> cases y <;> simp only [rankLossLeftStep, rankLossRightStep] at hL hR
  exacts [hR.2 hL.2, absurd (hL.2.1.symm.trans hR.2.1) (by decide),
    absurd (hL.2.symm.trans hR.2) (by decide)]

/-- First spanning-tree subgraph of $G^j_q$. -/
def rankLossLeftGraph (q j : ℕ) : SimpleGraph (RankLossVertex q j) where
  Adj x y := rankLossLeftStep x y ∨ rankLossLeftStep y x
  symm := by exact ⟨fun _ _ h ↦ h.symm⟩
  loopless := by
    exact ⟨fun x h ↦ (rankLossGraph q j).loopless.irrefl x
      (h.imp rankLossLeftStep_imp_step rankLossLeftStep_imp_step)⟩

@[simp]
private lemma rankLossLeftGraph_adj {q j : ℕ} {x y : RankLossVertex q j} :
    (rankLossLeftGraph q j).Adj x y ↔ rankLossLeftStep x y ∨ rankLossLeftStep y x := Iff.rfl

/-- Second spanning-tree subgraph of $G^j_q$. -/
def rankLossRightGraph (q j : ℕ) : SimpleGraph (RankLossVertex q j) where
  Adj x y := rankLossRightStep x y ∨ rankLossRightStep y x
  symm := by exact ⟨fun _ _ h ↦ h.symm⟩
  loopless := by
    exact ⟨fun x h ↦ (rankLossGraph q j).loopless.irrefl x
      (h.imp rankLossRightStep_imp_step rankLossRightStep_imp_step)⟩

@[simp]
private lemma rankLossRightGraph_adj {q j : ℕ} {x y : RankLossVertex q j} :
    (rankLossRightGraph q j).Adj x y ↔ rankLossRightStep x y ∨ rankLossRightStep y x := Iff.rfl

/-- First spanning-tree edge set of $G^j_q$, extending the $K_{3,4}$ Hamiltonian path
`u_i - a_i - v_i - b_i - w_i - c_i - z_i` via connector edges `w_i v_{i+1}` and tail edges
`(tail t) w_q`. -/
def rankLossTreeLeft (q j : ℕ) : Set (Sym2 (RankLossVertex q j)) := (rankLossLeftGraph q j).edgeSet

/-- Second spanning-tree edge set of $G^j_q$, extending the complementary $K_{3,4}$ Hamiltonian
path `v_i - c_i - u_i - b_i - z_i - a_i - w_i` via connector edges `z_i u_{i+1}` and tail edges
`(tail t) z_q`. -/
def rankLossTreeRight (q j : ℕ) : Set (Sym2 (RankLossVertex q j)) :=
  (rankLossRightGraph q j).edgeSet

/-- `rankLossTreeLeft q j` and `rankLossTreeRight q j` are disjoint. -/
theorem disjoint_rankLossTreeLeft_rankLossTreeRight (q j : ℕ) :
    Disjoint (rankLossTreeLeft q j) (rankLossTreeRight q j) := by
  rw [Set.disjoint_left]; intro e hL hR; induction e using Sym2.inductionOn with
  | _ x y =>
    rw [rankLossTreeLeft, mem_edgeSet, rankLossLeftGraph_adj] at hL
    rw [rankLossTreeRight, mem_edgeSet, rankLossRightGraph_adj] at hR
    rcases hL with hLxy | hLyx <;> rcases hR with hRxy | hRyx
    · exact not_rankLossLeftStep_and_rightStep hLxy hRxy
    · exact rankLossStep_asymm (rankLossLeftStep_imp_step hLxy) (rankLossRightStep_imp_step hRyx)
    · exact rankLossStep_asymm (rankLossLeftStep_imp_step hLyx) (rankLossRightStep_imp_step hRxy)
    · exact not_rankLossLeftStep_and_rightStep hLyx hRyx

/-- `rankLossTreeLeft q j` and `rankLossTreeRight q j` cover the entire edge set of
`rankLossGraph q j`. -/
theorem rankLossTreeLeft_union_rankLossTreeRight (q j : ℕ) :
    rankLossTreeLeft q j ∪ rankLossTreeRight q j = (rankLossGraph q j).edgeSet := by
  ext e; induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [Set.mem_union, rankLossTreeLeft, rankLossTreeRight, mem_edgeSet,
      rankLossGraph, rankLossLeftGraph_adj, rankLossRightGraph_adj, rankLossStep_iff_left_or_right]
    tauto

private lemma isTree_of_parent_height {V : Type*} {H : SimpleGraph V} (root : V)
    (f : V → ℕ) (parent : V → V) (hroot : ∀ u, ¬ (H.Adj root u ∧ f u ≤ f root))
    (hstep : ∀ v ≠ root, H.Adj v (parent v) ∧ f (parent v) < f v)
    (huniq : ∀ v u, v ≠ root → H.Adj v u → f u ≤ f v → u = parent v) : H.IsTree := by
  refine ⟨(connected_iff_exists_forall_reachable H).mpr ⟨root, fun v ↦ ?_⟩,
    isAcyclic_of_forall_adj_le_eq f fun v u w huv hvw hfu hfw ↦ ?_⟩
  · suffices ∀ n (x : V), f x = n → H.Reachable root x from this (f v) v rfl
    intro n; induction n using Nat.strongRecOn with | ind n ih =>
      intro x hx; by_cases hxr : x = root
      · subst hxr; rfl
      · obtain ⟨hadj, hlt⟩ := hstep x hxr
        exact (ih (f (parent x)) (hx ▸ hlt) (parent x) rfl).trans hadj.symm.reachable
  · by_cases hvr : v = root
    · subst hvr; exact (hroot u ⟨huv, hfu⟩).elim
    · rw [huniq v u hvr huv hfu, huniq v w hvr hvw hfw]

private def leftHeight {q j : ℕ} : RankLossVertex q j → ℕ
  | .copyLeft i a => 7 * i.1 + 2 * a.1 + 1
  | .copyRight i b =>
      7 * i.1 + (if b = 0 then 2 else if b = 1 then 0 else if b = 2 then 4 else 6)
  | .tail t => 7 * q + t.1

private def leftParent {q j : ℕ} (hq : 1 ≤ q) : RankLossVertex q j → RankLossVertex q j
  | .copyLeft i a => if a = 2 then .copyRight i 2 else .copyRight i 1
  | .copyRight i b =>
      if b = 0 then .copyLeft i 0
      else if b = 1 then
        (if hi : 0 < i.1 then .copyRight ⟨i.1 - 1, by omega⟩ 2 else .copyRight ⟨0, hq⟩ 1)
      else if b = 2 then .copyLeft i 1 else .copyLeft i 2
  | .tail _ => .copyRight ⟨q - 1, by omega⟩ 2

private lemma isTree_rankLossLeftGraph {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossLeftGraph q j).IsTree := by
  let root : RankLossVertex q j := .copyRight ⟨0, hq⟩ 1
  refine isTree_of_parent_height root leftHeight (leftParent hq) ?_ ?_ ?_
  · rintro u ⟨hadj, hle⟩
    rw [show leftHeight root = 0 by simp [root, leftHeight]] at hle
    rcases u with ⟨i, a⟩ | ⟨i, b⟩ | t
    · simp [leftHeight] at hle
    · have hurb : RankLossVertex.copyRight (j := j) i b = root := by
        fin_cases b <;> simp_all [root, leftHeight, Fin.ext_iff]
      rw [hurb] at hadj; exact (rankLossLeftGraph q j).loopless.irrefl root hadj
    · simp [leftHeight] at hle; omega
  · rintro (⟨i, a⟩ | ⟨i, b⟩ | t) hvr
    · fin_cases a <;> simp [leftParent, leftHeight, rankLossLeftStep]
    · fin_cases b <;> simp [leftParent, leftHeight, rankLossLeftStep]
      have hi_pos : 0 < i.1 := by
        by_contra hle; exact hvr (by simp [root, show i = ⟨0, hq⟩ from Fin.ext (by simp; omega)])
      simp [hi_pos]; omega
    · simp [leftParent, leftHeight, rankLossLeftStep]; omega
  · intro v u _ hadj hle; rw [rankLossLeftGraph_adj] at hadj
    rcases v with ⟨i, a⟩ | ⟨i, b⟩ | t <;> rcases u with ⟨i', a'⟩ | ⟨i', b'⟩ | t'
    all_goals try (rcases hadj with h | h <;> exact h.elim)
    · rcases hadj with ⟨rfl, hab⟩ | h <;>
        [fin_cases a <;> fin_cases b' <;> simp [leftHeight, leftParent] at hab hle ⊢; exact h.elim]
    · rcases hadj with h | ⟨rfl, hab⟩ <;>
        [exact h.elim; fin_cases b <;> fin_cases a' <;> simp [leftHeight, leftParent] at hab hle ⊢]
    · rcases hadj with ⟨hi, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
      · simp [leftHeight] at hle; omega
      · have hi_pos : 0 < i.1 := by omega
        have heq : (⟨i.1 - 1, by omega⟩ : Fin q) = i' := Fin.ext (by dsimp; omega)
        simp [leftParent, hi_pos, heq]
    · rcases hadj with h | ⟨_, rfl⟩ <;> [exact h.elim; (simp [leftHeight] at hle; omega)]
    · rcases hadj with ⟨hi, rfl⟩ | h <;>
        [(simp only [leftParent, RankLossVertex.copyRight.injEq, and_true]; exact Fin.ext hi);
         exact h.elim]

private def rightHeight {q j : ℕ} : RankLossVertex q j → ℕ
  | .copyLeft i a => 7 * i.1 + (5 - 2 * a.1)
  | .copyRight i b => 7 * i.1 + (if b = 0 then 0 else if b = 1 then 2 else if b = 2 then 6 else 4)
  | .tail t => 7 * q + t.1

private def rightParent {q j : ℕ} (hq : 1 ≤ q) : RankLossVertex q j → RankLossVertex q j
  | .copyLeft i a => if a = 0 then .copyRight i 3 else .copyRight i 0
  | .copyRight i b =>
    if b = 0 then (if hi : 0 < i.1 then .copyRight ⟨i.1 - 1, by omega⟩ 3 else .copyRight ⟨0, hq⟩ 0)
    else if b = 1 then .copyLeft i 2 else if b = 2 then .copyLeft i 0 else .copyLeft i 1
  | .tail _ => .copyRight ⟨q - 1, by omega⟩ 3

private lemma isTree_rankLossRightGraph {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossRightGraph q j).IsTree := by
  let root : RankLossVertex q j := .copyRight ⟨0, hq⟩ 0
  refine isTree_of_parent_height root rightHeight (rightParent hq) ?_ ?_ ?_
  · rintro u ⟨hadj, hle⟩
    rw [show rightHeight root = 0 by simp [root, rightHeight]] at hle
    rcases u with ⟨i, a⟩ | ⟨i, b⟩ | t
    · fin_cases a <;> simp [rightHeight] at hle
    · have hurb : RankLossVertex.copyRight (j := j) i b = root := by
        fin_cases b <;> simp_all [root, rightHeight, Fin.ext_iff]
      rw [hurb] at hadj; exact (rankLossRightGraph q j).loopless.irrefl root hadj
    · simp [rightHeight] at hle; omega
  · rintro (⟨i, a⟩ | ⟨i, b⟩ | t) hvr
    · fin_cases a <;> simp [rightParent, rightHeight, rankLossRightStep]
    · fin_cases b <;> simp [rightParent, rightHeight, rankLossRightStep]
      have hi_pos : 0 < i.1 := by
        by_contra hle; exact hvr (by simp [root, show i = ⟨0, hq⟩ from Fin.ext (by simp; omega)])
      simp [hi_pos]; omega
    · simp [rightParent, rightHeight, rankLossRightStep]; omega
  · intro v u _ hadj hle; rw [rankLossRightGraph_adj] at hadj
    rcases v with ⟨i, a⟩ | ⟨i, b⟩ | t <;> rcases u with ⟨i', a'⟩ | ⟨i', b'⟩ | t'
    all_goals try (rcases hadj with h | h <;> exact h.elim)
    · rcases hadj with ⟨rfl, hab⟩ | h
      · fin_cases a <;> fin_cases b' <;> simp [rightHeight, rightParent] at hab hle ⊢
      · exact h.elim
    · rcases hadj with h | ⟨rfl, hab⟩
      · exact h.elim
      · fin_cases b <;> fin_cases a' <;> simp [rightHeight, rightParent] at hab hle ⊢
    · rcases hadj with ⟨hi, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
      · simp [rightHeight] at hle; omega
      · have hi_pos : 0 < i.1 := by omega
        have heq : (⟨i.1 - 1, by omega⟩ : Fin q) = i' := Fin.ext (by dsimp; omega)
        simp [rightParent, hi_pos, heq]
    · rcases hadj with h | ⟨_, rfl⟩ <;> [exact h.elim; (simp [rightHeight] at hle; omega)]
    · rcases hadj with ⟨hi, rfl⟩ | h <;>
        [(simp only [rightParent, RankLossVertex.copyRight.injEq, and_true]; exact Fin.ext hi);
         exact h.elim]

/-- For `1 ≤ q`, `rankLossTreeLeft q j` is a spanning tree of `rankLossGraph q j`. -/
theorem isSpanningTree_rankLossTreeLeft {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossGraph q j).IsSpanningTree (rankLossTreeLeft q j) := by
  rw [isSpanningTree_iff, ← rankLossTreeLeft_union_rankLossTreeRight, rankLossTreeLeft,
    fromEdgeSet_edgeSet]
  exact ⟨subset_union_left, isTree_rankLossLeftGraph hq⟩

/-- For `1 ≤ q`, `rankLossTreeRight q j` is a spanning tree of `rankLossGraph q j`. -/
theorem isSpanningTree_rankLossTreeRight {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossGraph q j).IsSpanningTree (rankLossTreeRight q j) := by
  rw [isSpanningTree_iff, ← rankLossTreeLeft_union_rankLossTreeRight, rankLossTreeRight,
    fromEdgeSet_edgeSet]
  exact ⟨subset_union_right, isTree_rankLossRightGraph hq⟩

/-- For `1 ≤ q`, `rankLossGraph q j` is connected. -/
theorem rankLossGraph_connected {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossGraph q j).Connected := (isSpanningTree_rankLossTreeLeft hq).connected_graph

private lemma ncard_of_isSpanningTree {q j : ℕ} {T : Set (Sym2 (RankLossVertex q j))}
    (hst : (rankLossGraph q j).IsSpanningTree T) : T.ncard = 7 * q + j - 1 := by
  classical
  let F : Finset (Sym2 (RankLossVertex q j)) := T.toFinset
  have hF : (F : Set _) = T := Set.coe_toFinset T
  have hst' : (rankLossGraph q j).IsSpanningTree F := hF ▸ hst
  rw [← hF, Set.ncard_coe_finset, hst'.card_eq, card_rankLossVertex]

/-- For `1 ≤ q`, `rankLossTreeLeft q j` has `7 * q + j - 1` edges. -/
theorem ncard_rankLossTreeLeft {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossTreeLeft q j).ncard = 7 * q + j - 1 :=
  ncard_of_isSpanningTree (isSpanningTree_rankLossTreeLeft hq)

/-- For `1 ≤ q`, `rankLossTreeRight q j` has `7 * q + j - 1` edges. -/
theorem ncard_rankLossTreeRight {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossTreeRight q j).ncard = 7 * q + j - 1 :=
  ncard_of_isSpanningTree (isSpanningTree_rankLossTreeRight hq)

/-- For `1 ≤ q`, `rankLossGraph q j` has `14 * q + 2 * j - 2` edges. -/
theorem ncard_edgeSet_rankLossGraph {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossGraph q j).edgeSet.ncard = 14 * q + 2 * j - 2 := by
  rw [← rankLossTreeLeft_union_rankLossTreeRight,
    Set.ncard_union_eq (disjoint_rankLossTreeLeft_rankLossTreeRight q j)
      (Set.toFinite _) (Set.toFinite _),
    ncard_rankLossTreeLeft hq, ncard_rankLossTreeRight hq]; omega

/-! #### `2`-Vertex-Connectivity of $G^j_q$ -/

private lemma adj_copyLeft_copyRight {q j : ℕ} (i : Fin q) (a : Fin 3) (b : Fin 4) :
    (rankLossGraph q j).Adj (.copyLeft i a) (.copyRight i b) := Or.inl rfl

private lemma induce_ne_copy_reachable {q j : ℕ} (v : RankLossVertex q j) (i : Fin q) :
    ∃ r : {x : RankLossVertex q j | x ≠ v},
      (∀ a : Fin 3, ∀ ha : RankLossVertex.copyLeft i a ≠ v,
        ((rankLossGraph q j).induce {x | x ≠ v}).Reachable r ⟨.copyLeft i a, ha⟩) ∧
      (∀ b : Fin 4, ∀ hb : RankLossVertex.copyRight i b ≠ v,
        ((rankLossGraph q j).induce {x | x ≠ v}).Reachable r ⟨.copyRight i b, hb⟩) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 3, RankLossVertex.copyLeft i a₀ ≠ v :=
    if h0 : RankLossVertex.copyLeft i 0 ≠ v then ⟨0, h0⟩ else ⟨1, fun h1 ↦ by
      push Not at h0; injection h0.trans h1.symm with _ ha; exact absurd ha (by decide)⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin 4, RankLossVertex.copyRight i b₀ ≠ v :=
    if h0 : RankLossVertex.copyRight i 0 ≠ v then ⟨0, h0⟩ else ⟨1, fun h1 ↦ by
      push Not at h0; injection h0.trans h1.symm with _ hb; exact absurd hb (by decide)⟩
  refine ⟨⟨.copyLeft i a₀, ha₀⟩, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have h1 : ((rankLossGraph q j).induce {x | x ≠ v}).Adj
        ⟨.copyLeft i a₀, ha₀⟩ ⟨.copyRight i b₀, hb₀⟩ := adj_copyLeft_copyRight i a₀ b₀
    have h2 : ((rankLossGraph q j).induce {x | x ≠ v}).Adj
        ⟨.copyRight i b₀, hb₀⟩ ⟨.copyLeft i a, ha⟩ := (adj_copyLeft_copyRight i a b₀).symm
    exact h1.reachable.trans h2.reachable
  · have h1 : ((rankLossGraph q j).induce {x | x ≠ v}).Adj
        ⟨.copyLeft i a₀, ha₀⟩ ⟨.copyRight i b, hb⟩ := adj_copyLeft_copyRight i a₀ b
    exact h1.reachable

/-- For `1 ≤ q`, deleting any single vertex `v` from `rankLossGraph q j` leaves a connected
induced subgraph (`rankLossGraph q j` is `2`-vertex-connected). -/
theorem rankLossGraph_induce_ne_connected {q j : ℕ} (hq : 1 ≤ q) (v : RankLossVertex q j) :
    ((rankLossGraph q j).induce {x : RankLossVertex q j | x ≠ v}).Connected := by
  let H := (rankLossGraph q j).induce {x : RankLossVertex q j | x ≠ v}
  choose rep hrepL hrepR using induce_ne_copy_reachable (j := j) v
  have hrep_step : ∀ (k : ℕ) (hk : k + 1 < q),
      H.Reachable (rep ⟨k, by omega⟩) (rep ⟨k + 1, hk⟩) := fun k hk ↦ by
    let i₀ : Fin q := ⟨k, by omega⟩; let i₁ : Fin q := ⟨k + 1, hk⟩
    by_cases h1 : copyW (j := j) i₀ ≠ v ∧ copyV (j := j) i₁ ≠ v
    · have hadj : H.Adj ⟨copyW i₀, h1.1⟩ ⟨copyV i₁, h1.2⟩ := Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      exact (hrepR i₀ 2 h1.1).trans (hadj.reachable.trans (hrepR i₁ 1 h1.2).symm)
    · have h2 : copyZ (j := j) i₀ ≠ v ∧ copyU (j := j) i₁ ≠ v := by
        rcases not_and_or.mp h1 with hw | hv1
        · push Not at hw; subst hw
          refine ⟨fun h ↦ by injection h with _ hb; exact absurd hb (by decide), fun hu ↦ ?_⟩
          injection hu with hi _; have hval : k + 1 = k := congrArg Fin.val hi; omega
        · push Not at hv1; subst hv1
          refine ⟨fun hz ↦ ?_, fun h ↦ by injection h with _ hb; exact absurd hb (by decide)⟩
          injection hz with hi _; have hval : k = k + 1 := congrArg Fin.val hi; omega
      have hadj : H.Adj ⟨copyZ i₀, h2.1⟩ ⟨copyU i₁, h2.2⟩ := Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      exact (hrepR i₀ 3 h2.1).trans (hadj.reachable.trans (hrepR i₁ 0 h2.2).symm)
  have hrep_all : ∀ i : Fin q, H.Reachable (rep ⟨0, hq⟩) (rep i) := by
    rintro ⟨k, hk⟩; induction k with
    | zero => rfl | succ k ih => exact (ih (by omega)).trans (hrep_step k hk)
  refine (connected_iff_exists_forall_reachable H).mpr ⟨rep ⟨0, hq⟩, ?_⟩
  rintro ⟨⟨i, a⟩ | ⟨i, b⟩ | t, hxv⟩
  · exact (hrep_all i).trans (hrepL i a hxv)
  · exact (hrep_all i).trans (hrepR i b hxv)
  · let last : Fin q := ⟨q - 1, by omega⟩
    by_cases hw : copyW (j := j) last ≠ v
    · have hadj : H.Adj ⟨copyW last, hw⟩ ⟨.tail t, hxv⟩ := Or.inr ⟨rfl, Or.inl rfl⟩
      exact (hrep_all last).trans ((hrepR last 2 hw).trans hadj.reachable)
    · push Not at hw
      have hz : copyZ (j := j) last ≠ v := fun h ↦ by
        injection h.trans hw.symm with _ hb; exact absurd hb (by decide)
      have hadj : H.Adj ⟨copyZ last, hz⟩ ⟨.tail t, hxv⟩ := Or.inr ⟨rfl, Or.inr rfl⟩
      exact (hrep_all last).trans ((hrepR last 3 hz).trans hadj.reachable)

/-! #### The Cographic Matroid `rankLossMatroid q j` and Its Invariants -/

/-- The cographic matroid `M^*(G^j_q) = (rankLossGraph q j).graphicMatroid✶` witnessing constant
fraction rank loss in rainbow circuit-free colorings with color classes of size at most `3`. -/
def rankLossMatroid (q j : ℕ) : Matroid (Sym2 (RankLossVertex q j)) :=
  (rankLossGraph q j).graphicMatroid✶

/-- Definitional formula for `rankLossMatroid`. -/
theorem rankLossMatroid_def (q j : ℕ) :
    rankLossMatroid q j = (rankLossGraph q j).graphicMatroid✶ := rfl

@[simp, grind =]
theorem rankLossMatroid_ground (q j : ℕ) :
    (rankLossMatroid q j).E = (rankLossGraph q j).edgeSet := rfl

/-- `rankLossMatroid q j` is finite. -/
instance instFiniteRankLossMatroid (q j : ℕ) : (rankLossMatroid q j).Finite := by
  rw [rankLossMatroid_def]; have := graphicMatroid_finite (rankLossGraph q j); infer_instance

/-- Theorem form of finiteness for `rankLossMatroid q j`. -/
theorem rankLossMatroid_finite (q j : ℕ) : (rankLossMatroid q j).Finite := inferInstance

/-- `rankLossMatroid q j` is binary. -/
theorem rankLossMatroid_isBinary (q j : ℕ) : (rankLossMatroid q j).IsBinary :=
  graphicMatroid_dual_isBinary (rankLossGraph q j)

/-- For `1 ≤ q`, `rankLossTreeLeft q j` is a base of `rankLossMatroid q j`. -/
theorem rankLossMatroid_isBase_left {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossMatroid q j).IsBase (rankLossTreeLeft q j) := by
  rw [rankLossMatroid_def, Matroid.dual_isBase_iff (isSpanningTree_rankLossTreeLeft hq).1,
    graphicMatroid_ground, ← rankLossTreeLeft_union_rankLossTreeRight,
    Set.union_sdiff_cancel_left (disjoint_rankLossTreeLeft_rankLossTreeRight q j).inter_eq.le,
    (rankLossGraph_connected hq).graphicMatroid_isBase_iff_isSpanningTree]
  exact isSpanningTree_rankLossTreeRight hq

/-- For `1 ≤ q`, `rankLossTreeRight q j` is a base of `rankLossMatroid q j`. -/
theorem rankLossMatroid_isBase_right {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossMatroid q j).IsBase (rankLossTreeRight q j) := by
  rw [rankLossMatroid_def, Matroid.dual_isBase_iff (isSpanningTree_rankLossTreeRight hq).1,
    graphicMatroid_ground, ← rankLossTreeLeft_union_rankLossTreeRight, Set.union_comm,
    Set.union_sdiff_cancel_left
      (disjoint_rankLossTreeLeft_rankLossTreeRight q j).symm.inter_eq.le,
    (rankLossGraph_connected hq).graphicMatroid_isBase_iff_isSpanningTree]
  exact isSpanningTree_rankLossTreeLeft hq

/-- For `1 ≤ q`, `rankLossMatroid q j` is `2`-coverable (`Colorable 2`). -/
theorem rankLossMatroid_colorable_two {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossMatroid q j).Colorable 2 := by
  refine ⟨![rankLossTreeLeft q j, rankLossTreeRight q j], fun i ↦ ?_, ?_⟩
  · fin_cases i <;>
      [exact (rankLossMatroid_isBase_left hq).indep; exact (rankLossMatroid_isBase_right hq).indep]
  · rw [rankLossMatroid_ground, ← rankLossTreeLeft_union_rankLossTreeRight]
    ext e; simp [Fin.exists_fin_two]

/-- For `1 ≤ q`, `rankLossMatroid q j` is loopless. -/
theorem rankLossMatroid_loopless {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossMatroid q j).Loopless := (rankLossMatroid_colorable_two hq).loopless

/-- For `1 ≤ q`, the ground set of `rankLossMatroid q j` has cardinality `14 * q + 2 * j - 2`. -/
theorem ncard_ground_rankLossMatroid {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossMatroid q j).E.ncard = 14 * q + 2 * j - 2 := ncard_edgeSet_rankLossGraph hq

/-- For `1 ≤ q`, `rankLossMatroid q j` has rank `7 * q + j - 1`. -/
theorem rank_rankLossMatroid {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossMatroid q j).rank = 7 * q + j - 1 := by
  rw [← (rankLossMatroid_isBase_left hq).ncard_eq_rank, ncard_rankLossTreeLeft hq]

/-- For `1 ≤ q`, `rankLossMatroid q j` is a connected matroid. -/
theorem rankLossMatroid_connected {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossMatroid q j).Connected :=
  graphicMatroid_dual_connected_of_induce_ne_connected
    (rankLossGraph_connected hq) (rankLossGraph_induce_ne_connected hq)

end RankLossGraphConstruction

/-! ### 3. The Circuit Family `rankLossCuts q j` and Intersection Bounds -/

section RankLossCuts

/-- Vertex star cut `δ(v)` in `rankLossGraph q j`, consisting of all edges incident to `v`. -/
def starCut (q j : ℕ) (v : RankLossVertex q j) : Set (Sym2 (RankLossVertex q j)) :=
  {e ∈ (rankLossGraph q j).edgeSet | v ∈ e}

/-- Definitional formula for `starCut`. -/
theorem starCut_def (q j : ℕ) (v : RankLossVertex q j) :
    starCut q j v = {e ∈ (rankLossGraph q j).edgeSet | v ∈ e} := rfl

@[simp, grind =]
theorem mem_starCut_iff {q j : ℕ} {v : RankLossVertex q j} {e : Sym2 (RankLossVertex q j)} :
    e ∈ starCut q j v ↔ e ∈ (rankLossGraph q j).edgeSet ∧ v ∈ e := Iff.rfl

/-- Two-edge inter-copy connector cut `{s(w_i, v_{i+1}), s(z_i, u_{i+1})}` between copy `i` and
copy `i + 1` in `rankLossGraph q j`. -/
def connCut (q j : ℕ) (i : Fin q) (hi : i.1 + 1 < q) : Set (Sym2 (RankLossVertex q j)) :=
  {s(copyW i, copyV ⟨i.1 + 1, hi⟩), s(copyZ i, copyU ⟨i.1 + 1, hi⟩)}

/-- Definitional formula for `connCut`. -/
theorem connCut_def (q j : ℕ) (i : Fin q) (hi : i.1 + 1 < q) :
    connCut q j i hi = {s(copyW i, copyV ⟨i.1 + 1, hi⟩), s(copyZ i, copyU ⟨i.1 + 1, hi⟩)} := rfl

/-- The family $\mathcal{C}$ of elementary cuts (cographic circuits) of `rankLossMatroid q j`,
consisting of all vertex stars `starCut q j v` and all two-edge connector cuts
`connCut q j i hi`. -/
def rankLossCuts (q j : ℕ) : Set (Set (Sym2 (RankLossVertex q j))) :=
  {C | ∃ v : RankLossVertex q j, C = starCut q j v} ∪
    {C | ∃ (i : Fin q) (hi : i.1 + 1 < q), C = connCut q j i hi}

/-- Definitional formula for `rankLossCuts`. -/
theorem rankLossCuts_def (q j : ℕ) :
    rankLossCuts q j = {C | ∃ v : RankLossVertex q j, C = starCut q j v} ∪
      {C | ∃ (i : Fin q) (hi : i.1 + 1 < q), C = connCut q j i hi} := rfl

@[simp, grind =]
theorem mem_rankLossCuts_iff {q j : ℕ} {C : Set (Sym2 (RankLossVertex q j))} :
    C ∈ rankLossCuts q j ↔ (∃ v : RankLossVertex q j, C = starCut q j v) ∨
      ∃ (i : Fin q) (hi : i.1 + 1 < q), C = connCut q j i hi := Iff.rfl

/-- `rankLossCuts q j` is finite. -/
theorem rankLossCuts_finite (q j : ℕ) : (rankLossCuts q j).Finite := Set.toFinite _

private abbrev RankLossCutIdx (q j : ℕ) : Type := RankLossVertex q j ⊕ Fin (q - 1)

private lemma fin_pred_lt {q : ℕ} (k : Fin (q - 1)) : k.1 < q := by have := k.2; omega

private lemma fin_pred_succ_lt {q : ℕ} (k : Fin (q - 1)) :
    (⟨k.1, fin_pred_lt k⟩ : Fin q).1 + 1 < q := by dsimp; have := k.2; omega

private def rankLossCutOf {q j : ℕ} : RankLossCutIdx q j → Set (Sym2 (RankLossVertex q j))
  | Sum.inl v => starCut q j v
  | Sum.inr k => connCut q j ⟨k.1, fin_pred_lt k⟩ (fin_pred_succ_lt k)

private lemma range_rankLossCutOf_eq (q j : ℕ) :
    Set.range (@rankLossCutOf q j) = rankLossCuts q j := by
  ext C; simp only [Set.mem_range, mem_rankLossCuts_iff, Sum.exists, rankLossCutOf]
  exact ⟨fun h ↦ h.imp (fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩)
    (fun ⟨k, hk⟩ ↦ ⟨⟨k.1, fin_pred_lt k⟩, fin_pred_succ_lt k, hk.symm⟩),
    fun h ↦ h.imp (fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩) (fun ⟨i, hi, hC⟩ ↦ ⟨⟨i.1, by omega⟩, hC.symm⟩)⟩

private lemma starCut_eq_edgeCut_singleton (q j : ℕ) (v : RankLossVertex q j) :
    starCut q j v = edgeCut (rankLossGraph q j) {v} := by
  ext e; simp only [mem_starCut_iff, mem_edgeCut_iff, Set.mem_singleton_iff, exists_eq_left]
  refine ⟨fun ⟨heG, hve⟩ ↦ ⟨heG, ?_⟩, fun ⟨heG, w, _, heq⟩ ↦ ⟨heG, heq ▸ Sym2.mem_mk_left v w⟩⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact ⟨w, ((rankLossGraph q j).mem_edgeSet.mp heG).ne.symm, rfl⟩

/-- For `1 ≤ q`, every vertex star `starCut q j v` is a circuit of `rankLossMatroid q j`. -/
theorem isCircuit_starCut {q j : ℕ} (hq : 1 ≤ q) (v : RankLossVertex q j) :
    (rankLossMatroid q j).IsCircuit (starCut q j v) := by
  rw [starCut_eq_edgeCut_singleton]
  have hcompl : (Set.univ \ ({v} : Set (RankLossVertex q j))) = {x | x ≠ v} := by ext x; simp
  have hconn_compl : ((rankLossGraph q j).induce (Set.univ \ {v})).Connected := by
    rw [hcompl]; exact rankLossGraph_induce_ne_connected hq v
  have hconn_sing : ((rankLossGraph q j).induce {v}).Connected :=
    (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨v, rfl⟩, fun ⟨_, hx⟩ ↦ by subst hx; exact Walk.nil.reachable⟩
  obtain ⟨u⟩ := hconn_compl.nonempty
  exact graphicMatroid_dual_isCircuit_edgeCut (rankLossGraph_connected hq)
    (Set.singleton_nonempty v) ⟨u.1, u.2⟩ hconn_sing hconn_compl

private def prefixVertices {q j : ℕ} (k : ℕ) : Set (RankLossVertex q j) :=
  {x | match x with | .copyLeft i _ => i.1 ≤ k | .copyRight i _ => i.1 ≤ k | .tail _ => False}

private lemma mem_prefixVertices_copyLeft {q j k : ℕ} {i : Fin q} {a : Fin 3} :
    RankLossVertex.copyLeft (j := j) i a ∈ prefixVertices k ↔ i.1 ≤ k := Iff.rfl

private lemma mem_prefixVertices_copyRight {q j k : ℕ} {i : Fin q} {b : Fin 4} :
    RankLossVertex.copyRight (j := j) i b ∈ prefixVertices k ↔ i.1 ≤ k := Iff.rfl

private lemma notMem_prefixVertices_tail {q j k : ℕ} {t : Fin j} :
    RankLossVertex.tail (q := q) t ∉ prefixVertices k := id

private lemma connCut_eq_edgeCut_prefix (q j : ℕ) (i : Fin q) (hi : i.1 + 1 < q) :
    connCut q j i hi = edgeCut (rankLossGraph q j) (prefixVertices i.1) := by
  ext e; induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [connCut_def, Set.mem_insert_iff, Set.mem_singleton_iff, mem_edgeCut_iff, mem_edgeSet]
    refine ⟨fun h ↦ ?_, fun ⟨hadj, u, hu, w, hw, heq⟩ ↦ ?_⟩
    · have hiL : ∀ b, RankLossVertex.copyRight (j := j) i b ∈ prefixVertices i.1 :=
        fun _ ↦ mem_prefixVertices_copyRight.mpr le_rfl
      have hiR : ∀ b, RankLossVertex.copyRight (j := j) ⟨i.1 + 1, hi⟩ b ∉ prefixVertices i.1 :=
        fun _ ↦ by rw [mem_prefixVertices_copyRight]; simp
      rcases h with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, copyW i, hiL 2, copyV ⟨i.1 + 1, hi⟩, hiR 1, rfl⟩
      · exact ⟨Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, copyW i, hiL 2, copyV ⟨i.1 + 1, hi⟩, hiR 1,
          Sym2.eq_swap⟩
      · exact ⟨Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, copyZ i, hiL 3, copyU ⟨i.1 + 1, hi⟩, hiR 0, rfl⟩
      · exact ⟨Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, copyZ i, hiL 3, copyU ⟨i.1 + 1, hi⟩, hiR 0,
          Sym2.eq_swap⟩
    · have hcross : (x ∈ prefixVertices i.1 ∧ y ∉ prefixVertices i.1) ∨
          (y ∈ prefixVertices i.1 ∧ x ∉ prefixVertices i.1) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact Or.inl ⟨hu, hw⟩; exact Or.inr ⟨hu, hw⟩]
      have check_step : ∀ {p r : RankLossVertex q j}, rankLossStep p r →
          ((p ∈ prefixVertices i.1 ∧ r ∉ prefixVertices i.1) ∨
            (r ∈ prefixVertices i.1 ∧ p ∉ prefixVertices i.1)) →
          s(p, r) = s(copyW i, copyV ⟨i.1 + 1, hi⟩) ∨
            s(p, r) = s(copyZ i, copyU ⟨i.1 + 1, hi⟩) := by
        rintro (⟨ip, _⟩ | ⟨ip, bp⟩ | _) (⟨ir, _⟩ | ⟨ir, br⟩ | _) hst hcr <;>
          simp only [rankLossStep] at hst
        · subst hst; rw [mem_prefixVertices_copyLeft, mem_prefixVertices_copyRight] at hcr; omega
        · obtain ⟨hidx, hb⟩ := hst
          rw [mem_prefixVertices_copyRight, mem_prefixVertices_copyRight] at hcr
          have hi_eq : ip.1 = i.1 := by omega
          rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; congr 2; exacts [Fin.ext hi_eq, Fin.ext (by dsimp; omega)]
          · right; congr 2; exacts [Fin.ext hi_eq, Fin.ext (by dsimp; omega)]
        · obtain ⟨hidx, _⟩ := hst; rw [mem_prefixVertices_copyRight] at hcr
          exact hcr.elim (fun h ↦ (notMem_prefixVertices_tail h.1).elim) (by omega)
      rcases hadj with hxy | hyx
      · exact check_step hxy hcross
      · rw [Sym2.eq_swap]; exact check_step hyx hcross.symm

private lemma induce_full_copy_reachable {q j : ℕ} {P : Set (RankLossVertex q j)} (m : Fin q)
    (hL : ∀ a : Fin 3, RankLossVertex.copyLeft m a ∈ P)
    (hR : ∀ b : Fin 4, RankLossVertex.copyRight m b ∈ P) :
    (∀ a : Fin 3, ((rankLossGraph q j).induce P).Reachable
      ⟨.copyRight m 0, hR 0⟩ ⟨.copyLeft m a, hL a⟩) ∧
    (∀ b : Fin 4, ((rankLossGraph q j).induce P).Reachable
      ⟨.copyRight m 0, hR 0⟩ ⟨.copyRight m b, hR b⟩) := by
  let HP := (rankLossGraph q j).induce P
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · have hadj : HP.Adj ⟨.copyRight m 0, hR 0⟩ ⟨.copyLeft m a, hL a⟩ :=
      (adj_copyLeft_copyRight m a 0).symm
    exact hadj.reachable
  · have h1 : HP.Adj ⟨.copyRight m 0, hR 0⟩ ⟨.copyLeft m 0, hL 0⟩ :=
      (adj_copyLeft_copyRight m 0 0).symm
    have h2 : HP.Adj ⟨.copyLeft m 0, hL 0⟩ ⟨.copyRight m b, hR b⟩ := adj_copyLeft_copyRight m 0 b
    exact h1.reachable.trans h2.reachable

/-- For `1 ≤ q`, every two-edge connector cut `connCut q j i hi` is a circuit of
`rankLossMatroid q j`. -/
theorem isCircuit_connCut {q j : ℕ} (hq : 1 ≤ q) (i : Fin q) (hi : i.1 + 1 < q) :
    (rankLossMatroid q j).IsCircuit (connCut q j i hi) := by
  rw [connCut_eq_edgeCut_prefix]
  let A : Set (RankLossVertex q j) := prefixVertices i.1
  let B : Set (RankLossVertex q j) := Set.univ \ A
  have hA_ne : A.Nonempty := ⟨.copyLeft ⟨0, hq⟩ 0, Nat.zero_le _⟩
  have hB_ne : B.Nonempty :=
    ⟨.copyLeft ⟨i.1 + 1, hi⟩ 0, ⟨trivial, by rw [mem_prefixVertices_copyLeft]; simp⟩⟩
  have hA_conn : ((rankLossGraph q j).induce A).Connected := by
    let HA := (rankLossGraph q j).induce A
    have hchainA : ∀ (m : ℕ) (hm : m ≤ i.1),
        HA.Reachable ⟨.copyRight ⟨0, hq⟩ 0, Nat.zero_le _⟩ ⟨.copyRight ⟨m, by omega⟩ 0, hm⟩ := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        have hm' : m ≤ i.1 := by omega
        have hc0 := induce_full_copy_reachable (P := A) ⟨m, by omega⟩ (fun _ ↦ hm') (fun _ ↦ hm')
        have hc1 := induce_full_copy_reachable (P := A) ⟨m + 1, by omega⟩ (fun _ ↦ hm) (fun _ ↦ hm)
        have hadj : HA.Adj ⟨copyW ⟨m, by omega⟩, hm'⟩ ⟨copyV ⟨m + 1, by omega⟩, hm⟩ :=
          Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        exact (ih hm').trans ((hc0.2 2).trans (hadj.reachable.trans (hc1.2 1).symm))
    refine (connected_iff_exists_forall_reachable HA).mpr
      ⟨⟨.copyRight ⟨0, hq⟩ 0, Nat.zero_le _⟩, fun ⟨x, hxA⟩ ↦ ?_⟩
    rcases x with ⟨m, a⟩ | ⟨m, b⟩ | _
    · exact (hchainA m.1 hxA).trans
        ((induce_full_copy_reachable (P := A) m (fun _ ↦ hxA) (fun _ ↦ hxA)).1 a)
    · exact (hchainA m.1 hxA).trans
        ((induce_full_copy_reachable (P := A) m (fun _ ↦ hxA) (fun _ ↦ hxA)).2 b)
    · exact hxA.elim
  have hB_conn : ((rankLossGraph q j).induce B).Connected := by
    let HB := (rankLossGraph q j).induce B
    have hmL : ∀ (m : Fin q), i.1 < m.1 → ∀ a, RankLossVertex.copyLeft (j := j) m a ∈ B :=
      fun _ hm _ ↦ ⟨trivial, by rw [mem_prefixVertices_copyLeft]; omega⟩
    have hmR : ∀ (m : Fin q), i.1 < m.1 → ∀ b, RankLossVertex.copyRight (j := j) m b ∈ B :=
      fun _ hm _ ↦ ⟨trivial, by rw [mem_prefixVertices_copyRight]; omega⟩
    let base : Fin q := ⟨i.1 + 1, hi⟩; have hbase : i.1 < base.1 := Nat.lt_succ_self _
    have hchainB : ∀ (k : ℕ) (hk1 : i.1 < k) (hk2 : k < q),
        HB.Reachable ⟨.copyRight base 0, hmR base hbase 0⟩
          ⟨.copyRight ⟨k, hk2⟩ 0, hmR ⟨k, hk2⟩ hk1 0⟩ := by
      intro k hk1 hk2; induction k with
      | zero => omega
      | succ k ih =>
        by_cases hik : i.1 = k
        · subst hik; rfl
        · have hk1' : i.1 < k := by omega
          have hk2' : k < q := by omega
          let m₀ : Fin q := ⟨k, hk2'⟩; let m₁ : Fin q := ⟨k + 1, hk2⟩
          have hc0 := induce_full_copy_reachable (P := B) m₀ (hmL m₀ hk1') (hmR m₀ hk1')
          have hc1 := induce_full_copy_reachable (P := B) m₁ (hmL m₁ hk1) (hmR m₁ hk1)
          have hadj : HB.Adj ⟨copyW m₀, hmR m₀ hk1' 2⟩ ⟨copyV m₁, hmR m₁ hk1 1⟩ :=
            Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
          exact (ih hk1' hk2').trans ((hc0.2 2).trans (hadj.reachable.trans (hc1.2 1).symm))
    refine (connected_iff_exists_forall_reachable HB).mpr
      ⟨⟨.copyRight base 0, hmR base hbase 0⟩, fun ⟨x, hxB⟩ ↦ ?_⟩
    rcases x with ⟨m, a⟩ | ⟨m, b⟩ | t
    · have hm : i.1 < m.1 := not_le.mp (mt mem_prefixVertices_copyLeft.mpr hxB.2)
      exact (hchainB m.1 hm m.2).trans ((induce_full_copy_reachable m (hmL m hm) (hmR m hm)).1 a)
    · have hm : i.1 < m.1 := not_le.mp (mt mem_prefixVertices_copyRight.mpr hxB.2)
      exact (hchainB m.1 hm m.2).trans ((induce_full_copy_reachable m (hmL m hm) (hmR m hm)).2 b)
    · let last : Fin q := ⟨q - 1, by omega⟩; have hlast : i.1 < last.1 := by simp [last]; omega
      have hadj : HB.Adj ⟨copyW last, hmR last hlast 2⟩ ⟨.tail t, hxB⟩ := Or.inr ⟨rfl, Or.inl rfl⟩
      exact (hchainB (q - 1) hlast (by omega)).trans
        (((induce_full_copy_reachable last (hmL last hlast) (hmR last hlast)).2 2).trans
          hadj.reachable)
  exact graphicMatroid_dual_isCircuit_edgeCut (rankLossGraph_connected hq)
    hA_ne hB_ne hA_conn hB_conn

/-- Every member of `rankLossCuts q j` (`1 ≤ q`) is a circuit of `rankLossMatroid q j`. -/
theorem isCircuit_of_mem_rankLossCuts {q j : ℕ} (hq : 1 ≤ q)
    {C : Set (Sym2 (RankLossVertex q j))} (hC : C ∈ rankLossCuts q j) :
    (rankLossMatroid q j).IsCircuit C :=
  (mem_rankLossCuts_iff.mp hC).elim (fun ⟨v, hv⟩ ↦ hv ▸ isCircuit_starCut hq v)
    (fun ⟨i, hi, hc⟩ ↦ hc ▸ isCircuit_connCut hq i hi)

private lemma eq_sym2_of_mem_of_mem_of_ne {α : Type*} {v₁ v₂ : α} {e : Sym2 α}
    (hne : v₁ ≠ v₂) (h1 : v₁ ∈ e) (h2 : v₂ ∈ e) : e = s(v₁, v₂) := by
  induction e using Sym2.inductionOn with | _ x y =>
    rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with rfl | rfl <;>
      [exact (hne rfl).elim; rfl; exact Sym2.eq_swap; exact (hne rfl).elim]

private lemma starCut_inter_starCut_subsingleton {q j : ℕ}
    {v₁ v₂ : RankLossVertex q j} (hne : v₁ ≠ v₂) :
    (starCut q j v₁ ∩ starCut q j v₂).Subsingleton := fun _ h₁ _ h₂ ↦
  (eq_sym2_of_mem_of_mem_of_ne hne h₁.1.2 h₁.2.2).trans
    (eq_sym2_of_mem_of_mem_of_ne hne h₂.1.2 h₂.2.2).symm

private lemma disjoint_connCut_of_ne {q j : ℕ} {i₁ i₂ : Fin q}
    {h₁ : i₁.1 + 1 < q} {h₂ : i₂.1 + 1 < q} (hne : i₁ ≠ i₂) :
    Disjoint (connCut q j i₁ h₁) (connCut q j i₂ h₂) := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  have hmin : ∀ {m : Fin q} {hm : m.1 + 1 < q}, e ∈ connCut q j m hm →
      ∃ b b' : Fin 4, e = s(.copyRight m b, .copyRight ⟨m.1 + 1, hm⟩ b') := by
    rintro m hm (rfl | rfl) <;> [exact ⟨2, 1, rfl⟩; exact ⟨3, 0, rfl⟩]
  obtain ⟨b₁, b₁', rfl⟩ := hmin he₁; obtain ⟨b₂, b₂', heq⟩ := hmin he₂
  rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, hr⟩
  · injection hl with hi _; exact hne hi
  · injection hl with hi1 _; injection hr with hi2 _
    have hv1 : i₁.1 = i₂.1 + 1 := congrArg Fin.val hi1
    have hv2 : i₁.1 + 1 = i₂.1 := congrArg Fin.val hi2; omega

private lemma starCut_inter_connCut_subsingleton {q j : ℕ}
    (v : RankLossVertex q j) (i : Fin q) (hi : i.1 + 1 < q) :
    (starCut q j v ∩ connCut q j i hi).Subsingleton := by
  intro e₁ h₁ e₂ h₂; by_contra hne_e
  have hvA_not_B : ¬ (v ∈ (s(copyW i, copyV ⟨i.1 + 1, hi⟩) : Sym2 (RankLossVertex q j)) ∧
      v ∈ (s(copyZ i, copyU ⟨i.1 + 1, hi⟩) : Sym2 (RankLossVertex q j))) := by
    rintro ⟨hA, hB⟩
    rcases Sym2.mem_iff.mp hA with rfl | rfl <;> rcases Sym2.mem_iff.mp hB with h | h
    · injection h with _ hb; exact absurd hb (by decide)
    · injection h with hi_eq _; have hv_eq : i.1 = i.1 + 1 := congrArg Fin.val hi_eq; omega
    · injection h with hi_eq _; have hv_eq : i.1 + 1 = i.1 := congrArg Fin.val hi_eq; omega
    · injection h with _ hb; exact absurd hb (by decide)
  rcases h₁.2 with h1A | h1B <;> rcases h₂.2 with h2A | h2B
  · exact hne_e (h1A.trans h2A.symm)
  · exact hvA_not_B ⟨h1A ▸ h₁.1.2, h2B ▸ h₂.1.2⟩
  · exact hvA_not_B ⟨h2A ▸ h₂.1.2, h1B ▸ h₁.1.2⟩
  · exact hne_e (h1B.trans h2B.symm)

private lemma rankLossCutOf_inter_subsingleton_of_ne {q j : ℕ}
    {x y : RankLossCutIdx q j} (hne : x ≠ y) :
    (rankLossCutOf x ∩ rankLossCutOf y).Subsingleton := by
  rcases x with v₁ | k₁ <;> rcases y with v₂ | k₂ <;> dsimp only [rankLossCutOf]
  · exact starCut_inter_starCut_subsingleton (fun h ↦ hne (congrArg Sum.inl h))
  · exact starCut_inter_connCut_subsingleton v₁ ⟨k₂.1, fin_pred_lt k₂⟩ (fin_pred_succ_lt k₂)
  · rw [Set.inter_comm]
    exact starCut_inter_connCut_subsingleton v₂ ⟨k₁.1, fin_pred_lt k₁⟩ (fin_pred_succ_lt k₁)
  · have hk_ne : (⟨k₁.1, fin_pred_lt k₁⟩ : Fin q) ≠ ⟨k₂.1, fin_pred_lt k₂⟩ := fun h ↦
      hne (congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val h)))
    rw [(disjoint_connCut_of_ne hk_ne).inter_eq]; exact Set.subsingleton_empty

private lemma two_le_ncard_rankLossCutOf {q j : ℕ} (hq : 1 ≤ q) (x : RankLossCutIdx q j) :
    2 ≤ (rankLossCutOf x).ncard := by
  have pair_le : ∀ {e₁ e₂ : Sym2 (RankLossVertex q j)}, e₁ ≠ e₂ →
      e₁ ∈ rankLossCutOf x → e₂ ∈ rankLossCutOf x → 2 ≤ (rankLossCutOf x).ncard :=
    fun hne h₁ h₂ ↦ Set.ncard_pair hne ▸ Set.ncard_le_ncard (Set.pair_subset h₁ h₂) (Set.toFinite _)
  rcases x with (⟨i, a⟩ | ⟨i, b⟩ | t) | k
  · refine pair_le (e₁ := s(.copyLeft i a, .copyRight i 0))
      (e₂ := s(.copyLeft i a, .copyRight i 1)) (fun heq ↦ ?_)
      ⟨adj_copyLeft_copyRight (j := j) i a 0, Sym2.mem_mk_left _ _⟩
      ⟨adj_copyLeft_copyRight (j := j) i a 1, Sym2.mem_mk_left _ _⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hr⟩ | ⟨hl, _⟩ <;>
      [(injection hr with _ hb; exact absurd hb (by decide)); cases hl]
  · refine pair_le (e₁ := s(.copyLeft i 0, .copyRight i b))
      (e₂ := s(.copyLeft i 1, .copyRight i b)) (fun heq ↦ ?_)
      ⟨adj_copyLeft_copyRight (j := j) i 0 b, Sym2.mem_mk_right _ _⟩
      ⟨adj_copyLeft_copyRight (j := j) i 1 b, Sym2.mem_mk_right _ _⟩
    rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩ <;>
      [(injection hl with _ ha; exact absurd ha (by decide)); cases hl]
  · let last : Fin q := ⟨q - 1, by omega⟩
    refine pair_le (e₁ := s(.tail t, copyW last)) (e₂ := s(.tail t, copyZ last)) (fun heq ↦ ?_)
      ⟨Or.inl ⟨rfl, Or.inl rfl⟩, Sym2.mem_mk_left _ _⟩
      ⟨Or.inl ⟨rfl, Or.inr rfl⟩, Sym2.mem_mk_left _ _⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hr⟩ | ⟨hl, _⟩ <;>
      [(injection hr with _ hb; exact absurd hb (by decide)); cases hl]
  · let i : Fin q := ⟨k.1, fin_pred_lt k⟩; let i' : Fin q := ⟨k.1 + 1, fin_pred_succ_lt k⟩
    refine pair_le (e₁ := s(copyW i, copyV i')) (e₂ := s(copyZ i, copyU i')) (fun heq ↦ ?_)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
    · injection hl with _ hb; exact absurd hb (by decide)
    · injection hl with hi_eq _; have hv_eq : k.1 = k.1 + 1 := congrArg Fin.val hi_eq; omega

private lemma rankLossCutOf_injective {q j : ℕ} (hq : 1 ≤ q) :
    Function.Injective (@rankLossCutOf q j) := fun x y hxy ↦ by_contra fun hne ↦ by
  have h2 := two_le_ncard_rankLossCutOf hq x
  have h1 : (rankLossCutOf x ∩ rankLossCutOf y).ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr (rankLossCutOf_inter_subsingleton_of_ne hne)
  rw [hxy, Set.inter_self] at h1; rw [hxy] at h2; omega

/-- Any two distinct cuts in `rankLossCuts q j` intersect in at most `1` edge. -/
theorem ncard_inter_le_one_of_mem_rankLossCuts {q j : ℕ}
    {C₁ C₂ : Set (Sym2 (RankLossVertex q j))}
    (hC₁ : C₁ ∈ rankLossCuts q j) (hC₂ : C₂ ∈ rankLossCuts q j) (hne : C₁ ≠ C₂) :
    (C₁ ∩ C₂).ncard ≤ 1 := by
  rw [← range_rankLossCutOf_eq] at hC₁ hC₂; obtain ⟨x₁, rfl⟩ := hC₁; obtain ⟨x₂, rfl⟩ := hC₂
  exact (Set.ncard_le_one (Set.toFinite _)).mpr
    (rankLossCutOf_inter_subsingleton_of_ne fun h ↦ hne (congrArg rankLossCutOf h))

/-- For `1 ≤ q`, the circuit family `rankLossCuts q j` has exact cardinality `8 * q + j - 1`. -/
theorem ncard_rankLossCuts {q j : ℕ} (hq : 1 ≤ q) :
    (rankLossCuts q j).ncard = 8 * q + j - 1 := by
  rw [← range_rankLossCutOf_eq, Set.ncard_range_of_injective (rankLossCutOf_injective hq),
    Nat.card_eq_fintype_card, Fintype.card_sum, card_rankLossVertex, Fintype.card_fin]; omega

private lemma not_adj_across_connCut {q j : ℕ} (i : Fin q) (hi : i.1 + 1 < q)
    {v₁ v₂ : RankLossVertex q j}
    (hv₁ : v₁ ∈ (s(copyW i, copyV ⟨i.1 + 1, hi⟩) : Sym2 (RankLossVertex q j)))
    (hv₂ : v₂ ∈ (s(copyZ i, copyU ⟨i.1 + 1, hi⟩) : Sym2 (RankLossVertex q j))) :
    ¬ (rankLossGraph q j).Adj v₁ v₂ := by
  have no_step : ∀ {a b : RankLossVertex q j},
      (a = copyW i ∨ a = copyV ⟨i.1 + 1, hi⟩) → (b = copyZ i ∨ b = copyU ⟨i.1 + 1, hi⟩) →
      ¬ rankLossStep a b ∧ ¬ rankLossStep b a := by
    intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [rankLossStep]
    · simp only [rankLossStep]; refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨h, _⟩ ↦ by omega⟩
      rcases h with ⟨_, hb1⟩ | ⟨hb3, _⟩ <;>
        [exact absurd hb1 (by decide); exact absurd hb3 (by decide)]
    · simp only [rankLossStep]; refine ⟨fun ⟨h, _⟩ ↦ by omega, fun ⟨_, h⟩ ↦ ?_⟩
      rcases h with ⟨hb3, _⟩ | ⟨_, hb0⟩ <;>
        [exact absurd hb3 (by decide); exact absurd hb0 (by decide)]
    · simp [rankLossStep]
  have h := no_step (Sym2.mem_iff.mp hv₁) (Sym2.mem_iff.mp hv₂)
  exact fun hadj ↦ hadj.elim h.1 h.2

private lemma no_three_cuts_pairwise_edges {q j : ℕ}
    {C₁ C₂ C₃ : Set (Sym2 (RankLossVertex q j))}
    (hC₁ : C₁ ∈ rankLossCuts q j) (hC₂ : C₂ ∈ rankLossCuts q j) (hC₃ : C₃ ∈ rankLossCuts q j)
    (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃)
    {e₁₂ e₁₃ e₂₃ : Sym2 (RankLossVertex q j)}
    (hne_e12_13 : e₁₂ ≠ e₁₃) (hne_e12_23 : e₁₂ ≠ e₂₃) (hne_e13_23 : e₁₃ ≠ e₂₃)
    (he12 : e₁₂ ∈ C₁ ∩ C₂) (he13 : e₁₃ ∈ C₁ ∩ C₃) (he23 : e₂₃ ∈ C₂ ∩ C₃) : False := by
  have no_two_conn : ∀ {D₁ D₂ : Set (Sym2 (RankLossVertex q j))} {f : Sym2 (RankLossVertex q j)},
      D₁ ≠ D₂ → f ∈ D₁ ∩ D₂ →
      (∃ (i₁ : Fin q) (hi₁ : i₁.1 + 1 < q), D₁ = connCut q j i₁ hi₁) →
      (∃ (i₂ : Fin q) (hi₂ : i₂.1 + 1 < q), D₂ = connCut q j i₂ hi₂) → False := by
    rintro D₁ D₂ f hDne hf ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, rfl⟩
    exact Set.disjoint_left.mp (disjoint_connCut_of_ne fun h ↦ hDne (by subst h; rfl)) hf.1 hf.2
  have adj_of_star_inter : ∀ {u w : RankLossVertex q j} {e}, u ≠ w →
      e ∈ starCut q j u ∩ starCut q j w → (rankLossGraph q j).Adj u w := fun {u w e} huw he ↦ by
    have hm := he.1.1; rwa [eq_sym2_of_mem_of_mem_of_ne huw he.1.2 he.2.2, mem_edgeSet] at hm
  have no_star_star_conn : ∀ {v₁ v₂ : RankLossVertex q j} {i : Fin q} {hi : i.1 + 1 < q}
      {f₁₂ f₁₃ f₂₃ : Sym2 (RankLossVertex q j)},
      starCut q j v₁ ≠ starCut q j v₂ → f₁₃ ≠ f₂₃ →
      f₁₂ ∈ starCut q j v₁ ∩ starCut q j v₂ → f₁₃ ∈ starCut q j v₁ ∩ connCut q j i hi →
      f₂₃ ∈ starCut q j v₂ ∩ connCut q j i hi → False := by
    intro v₁ v₂ i hi f₁₂ f₁₃ f₂₃ hv_ne hf_ne hf12 hf13 hf23
    have hadj := adj_of_star_inter (fun h ↦ hv_ne (congrArg (starCut q j) h)) hf12
    rcases hf13.2 with rfl | rfl <;> rcases hf23.2 with h2 | h2
    · exact hf_ne h2.symm
    · rw [h2] at hf23; exact not_adj_across_connCut i hi hf13.1.2 hf23.1.2 hadj
    · rw [h2] at hf23; exact not_adj_across_connCut i hi hf23.1.2 hf13.1.2 hadj.symm
    · exact hf_ne h2.symm
  rcases mem_rankLossCuts_iff.mp hC₁ with ⟨v₁, rfl⟩ | hconn₁ <;>
    rcases mem_rankLossCuts_iff.mp hC₂ with ⟨v₂, rfl⟩ | hconn₂ <;>
    rcases mem_rankLossCuts_iff.mp hC₃ with ⟨v₃, rfl⟩ | hconn₃
  · exact not_adj_of_adj_of_adj_rankLossGraph
      (adj_of_star_inter (fun h ↦ h12 (congrArg (starCut q j) h)) he12)
      (adj_of_star_inter (fun h ↦ h23 (congrArg (starCut q j) h)) he23)
      (adj_of_star_inter (fun h ↦ h13 (congrArg (starCut q j) h)) he13)
  · obtain ⟨i, hi, rfl⟩ := hconn₃; exact no_star_star_conn h12 hne_e13_23 he12 he13 he23
  · obtain ⟨i, hi, rfl⟩ := hconn₂
    exact no_star_star_conn h13 hne_e12_23 he13 he12 (Set.inter_comm _ _ ▸ he23)
  · exact no_two_conn h23 he23 hconn₂ hconn₃
  · obtain ⟨i, hi, rfl⟩ := hconn₁
    exact no_star_star_conn h23 hne_e12_13 he23 (Set.inter_comm _ _ ▸ he12)
      (Set.inter_comm _ _ ▸ he13)
  · exact no_two_conn h13 he13 hconn₁ hconn₃
  · exact no_two_conn h12 he12 hconn₁ hconn₂
  · exact no_two_conn h12 he12 hconn₁ hconn₂

/-- **Girth-`4` Circuit-Family Bound**: for every edge subset `X` of size at most `3`, at most
`X.ncard - 1` cuts `C ∈ rankLossCuts q j` satisfy `2 ≤ (X ∩ C).ncard`. -/
theorem ncard_rankLossCuts_two_le_inter_le {q j : ℕ}
    {X : Set (Sym2 (RankLossVertex q j))} (hX : X.ncard ≤ 3) :
    {C ∈ rankLossCuts q j | 2 ≤ (X ∩ C).ncard}.ncard ≤ X.ncard - 1 := by
  have hXfin : X.Finite := Set.toFinite X
  set S := {C ∈ rankLossCuts q j | 2 ≤ (X ∩ C).ncard}
  rcases le_or_gt X.ncard 1 with hle1 | hgt1
  · have hS_empty : S = ∅ := by
      ext C; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h2
      have hle := (Set.ncard_le_ncard (Set.inter_subset_left (s := X) (t := C)) hXfin).trans hle1
      omega
    rw [hS_empty, Set.ncard_empty]; exact Nat.zero_le _
  rcases eq_or_ne X.ncard 2 with h2 | hne2
  · rw [h2]
    refine (Set.ncard_le_one (Set.toFinite S)).mpr fun C₁ hC₁ C₂ hC₂ ↦ by_contra fun hne ↦ ?_
    have hX1 : X ∩ C₁ = X := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (h2 ▸ hC₁.2) hXfin
    have hX2 : X ∩ C₂ = X := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (h2 ▸ hC₂.2) hXfin
    have hsub : X ⊆ C₁ ∩ C₂ :=
      Set.subset_inter (hX1 ▸ Set.inter_subset_right) (hX2 ▸ Set.inter_subset_right)
    have hle := (h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite (C₁ ∩ C₂))).trans
      (ncard_inter_le_one_of_mem_rankLossCuts hC₁.1 hC₂.1 hne); omega
  · have h3 : X.ncard = 3 := by omega
    rw [h3]; by_contra! hlt
    obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (by omega : 3 ≤ S.ncard)
    obtain ⟨C₁, C₂, C₃, h12, h13, h23, rfl⟩ := Set.ncard_eq_three.mp hTcard
    have hC₁S : C₁ ∈ S := hTS (Set.mem_insert _ _)
    have hC₂S : C₂ ∈ S := hTS (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hC₃S : C₃ ∈ S := hTS (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_singleton _)))
    have hex_inter : ∀ {D₁ D₂ : Set (Sym2 (RankLossVertex q j))}, D₁ ∈ S → D₂ ∈ S →
        ∃ e ∈ X, e ∈ D₁ ∩ D₂ := fun {D₁ D₂} hD₁ hD₂ ↦ by
      have hu : ((X ∩ D₁) ∪ (X ∩ D₂)).ncard ≤ 3 := h3 ▸ Set.ncard_le_ncard
        (Set.union_subset Set.inter_subset_left Set.inter_subset_left) hXfin
      have hiu := Set.ncard_union_add_ncard_inter (X ∩ D₁) (X ∩ D₂) (Set.toFinite _)
        (Set.toFinite _)
      obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp
        (by have := hD₁.2; have := hD₂.2; omega : 0 < ((X ∩ D₁) ∩ (X ∩ D₂)).ncard)
      exact ⟨e, he.1.1, he.1.2, he.2.2⟩
    have no_common : ∀ e ∈ X, ¬ (e ∈ C₁ ∧ e ∈ C₂ ∧ e ∈ C₃) := by
      rintro e heX ⟨he1, he2, he3⟩
      have hex_other : ∀ {D : Set (Sym2 (RankLossVertex q j))}, D ∈ S → e ∈ D →
          ∃ f ∈ X \ {e}, f ∈ D := fun {D} hD heD ↦ by
        have hins : X ∩ D = insert e ((X \ {e}) ∩ D) := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨hzX, hzD⟩ ↦ (eq_or_ne z e).imp_right fun hne ↦ ⟨⟨hzX, hne⟩, hzD⟩,
            fun h ↦ h.elim (fun hze ↦ hze ▸ ⟨heX, heD⟩) fun ⟨⟨hzX, _⟩, hzD⟩ ↦ ⟨hzX, hzD⟩⟩
        have hnc := hD.2; have hnotMem : e ∉ (X \ {e}) ∩ D := fun h ↦ h.1.2 rfl
        rw [hins, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)] at hnc
        obtain ⟨f, hf⟩ := (Set.ncard_pos (Set.toFinite _)).mp
          (by omega : 0 < ((X \ {e}) ∩ D).ncard)
        exact ⟨f, hf.1, hf.2⟩
      obtain ⟨f₁, hf₁X, hf₁⟩ := hex_other hC₁S he1
      obtain ⟨f₂, hf₂X, hf₂⟩ := hex_other hC₂S he2
      obtain ⟨f₃, hf₃X, hf₃⟩ := hex_other hC₃S he3
      obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.mp
        (by rw [Set.ncard_sdiff_singleton_of_mem heX, h3] : (X \ {e}).ncard = 2)
      have hpig : f₁ = f₂ ∨ f₁ = f₃ ∨ f₂ = f₃ := by
        have m1 : f₁ ∈ ({a, b} : Set _) := hab ▸ hf₁X
        have m2 : f₂ ∈ ({a, b} : Set _) := hab ▸ hf₂X
        have m3 : f₃ ∈ ({a, b} : Set _) := hab ▸ hf₃X
        rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> rcases m3 with rfl | rfl <;> tauto
      have pair_contra : ∀ {D₁ D₂ : Set _} {f : _}, D₁ ∈ S → D₂ ∈ S → D₁ ≠ D₂ →
          e ∈ D₁ → e ∈ D₂ → f ≠ e → f ∈ D₁ → f ∈ D₂ → False :=
        fun {D₁ D₂ f} hD₁ hD₂ hneD heD1 heD2 hfe hfD1 hfD2 ↦ by
          have hsub : ({e, f} : Set _) ⊆ D₁ ∩ D₂ := Set.pair_subset ⟨heD1, heD2⟩ ⟨hfD1, hfD2⟩
          have hle := (Set.ncard_pair hfe.symm ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
            |>.trans (ncard_inter_le_one_of_mem_rankLossCuts hD₁.1 hD₂.1 hneD); omega
      rcases hpig with rfl | rfl | rfl <;>
        [exact pair_contra hC₁S hC₂S h12 he1 he2 hf₁X.2 hf₁ hf₂;
         exact pair_contra hC₁S hC₃S h13 he1 he3 hf₁X.2 hf₁ hf₃;
         exact pair_contra hC₂S hC₃S h23 he2 he3 hf₂X.2 hf₂ hf₃]
    obtain ⟨e₁₂, he₁₂X, he₁₂⟩ := hex_inter hC₁S hC₂S
    obtain ⟨e₁₃, he₁₃X, he₁₃⟩ := hex_inter hC₁S hC₃S
    obtain ⟨e₂₃, _, he₂₃⟩ := hex_inter hC₂S hC₃S
    exact no_three_cuts_pairwise_edges hC₁S.1 hC₂S.1 hC₃S.1 h12 h13 h23
      (fun h ↦ no_common e₁₂ he₁₂X ⟨he₁₂.1, he₁₂.2, by rw [h]; exact he₁₃.2⟩)
      (fun h ↦ no_common e₁₂ he₁₂X ⟨he₁₂.1, he₁₂.2, by rw [h]; exact he₂₃.2⟩)
      (fun h ↦ no_common e₁₃ he₁₃X ⟨he₁₃.1, by rw [h]; exact he₂₃.1, he₁₃.2⟩)
      he₁₂ he₁₃ he₂₃

/-- Indexed form (`0 ≤ i ≤ 3`) of `ncard_rankLossCuts_two_le_inter_le`. -/
theorem ncard_rankLossCuts_two_le_inter_le_eq {q j i : ℕ} (hi : i ≤ 3)
    {X : Set (Sym2 (RankLossVertex q j))} (hX : X.ncard = i) :
    {C ∈ rankLossCuts q j | 2 ≤ (X ∩ C).ncard}.ncard ≤ i - 1 := by
  subst hX; exact ncard_rankLossCuts_two_le_inter_le hi

end RankLossCuts

end Papers.arxiv_2012_05037
