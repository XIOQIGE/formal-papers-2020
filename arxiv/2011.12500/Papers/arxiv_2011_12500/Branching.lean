module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Sheng, "Solving the r-pseudoforest
   Deletion Problem in Time Independent of r", arXiv:2011.12500 (v1),
   https://arxiv.org/abs/2011.12500. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12500.Lemma3

import TauCeti.Combinatorics.Graph.Delete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Top-Degree Vertex Selection, Repaired Lemma 4, and Exhaustive Reduction

This module formalizes top-degree vertex sets `V_q` (`IsTopDegreeSubset`, `topDegreeVerts`),
the repaired high-degree intersection theorems (`lemma5_repaired_general` for arbitrary `r ≥ 1`
when `|V(G)| ≥ 6rk`, and `lemma5_repaired_r_one` for `r = 1`), exhaustive application of
Reduction Rules 1–6 (`reduceInstance`), and bounded-size search (`decideSmallInstance`) for
Section 3 of Bin Sheng's preprint *Solving the $r$-pseudoforest Deletion Problem in Time
Independent of $r$* (`arXiv:2011.12500v1`).

## Main declarations

* `Papers.«arxiv-2011.12500».IsTopDegreeSubset`, `Papers.«arxiv-2011.12500».topDegreeVerts`,
  `Papers.«arxiv-2011.12500».isTopDegreeSubset_topDegreeVerts`,
  `Papers.«arxiv-2011.12500».eq_of_isTopDegreeSubset_of_lt`: characterization, existence, and
  strict-gap uniqueness of sets of `q` largest-degree vertices.
* `Papers.«arxiv-2011.12500».lemma5_repaired_general`: for `1 ≤ r`, `1 ≤ k`, a reduced instance
  `(G, r, k)` with `6 * r * k ≤ V(G).ncard`, and any top-`(2 * r + 1) * k` degree subset `S`,
  every `r`-pseudoforest deletion set `X` satisfies `(X ∩ S).Nonempty`.
* `Papers.«arxiv-2011.12500».lemma5_repaired_r_one`: for `r = 1` and `1 ≤ k`, every `1`-pseudoforest
  deletion set `X` of a reduced instance intersects every top-`10 * k` degree subset `S`.
* `Papers.«arxiv-2011.12500».bypassVertex_reuse_safe`,
  `Papers.«arxiv-2011.12500».reduceInstance`, `Papers.«arxiv-2011.12500».reduceInstance_spec`,
  `Papers.«arxiv-2011.12500».decideSmallInstance`: exhaustive reduction via Rules 1–6 and exact
  bounded-size decision procedure.

## Source correspondence

Source file: `r-pseudoforest_deletion.tex` (`arXiv:2011.12500v1`):

* Section 3, definition of `V_{10k}` (line 373): `IsTopDegreeSubset`, `topDegreeVerts`.
* Section 3, Lemma 4 (lines 374–423): `lemma5_repaired_general`,
  `lemma5_repaired_r_one`.
* Section 3, Algorithm 1 Steps 2–3 (lines 436–438): `reduceInstance`, `decideSmallInstance`.

## Formalization Notes

Lemma 4 (line 375) claims `X ∩ V_{10k} ≠ ∅` for every reduced instance `(G, r, k)`
and all `r ≥ 1`, and Equation `(4)` (line 391) in its proof claims
`∑_{i > 10k}^n (d(v_i) - c) ≥ ∑_{v ∈ X} (d(v) - c)` for `c = 10r`. Both are false for large `r`;
see `Papers/arxiv_2011_12500/ErrataCounterexamples.lean` and `README.md#formalization-notes`.
Here `lemma5_repaired_general` proves the sharp `(2r + 1)k` intersection property for `n ≥ 6rk`,
and `lemma5_repaired_r_one` establishes the `V_{10k}` property for `r = 1`.
-/

open Set
open scoped Graph

namespace Papers.arxiv_2011_12500

section TopDegreeVerts

variable {α β : Type*}

/-- `IsTopDegreeSubset G q S` means `S ⊆ V(G)` is a finite set of cardinality `min q V(G).ncard`
whose vertices have degree at least that of every vertex in `V(G) \ S`. -/
@[expose]
public def IsTopDegreeSubset (G : Graph α β) (q : ℕ) (S : Set α) : Prop :=
  S ⊆ V(G) ∧ S.Finite ∧ S.ncard = min q V(G).ncard ∧
    ∀ u ∈ S, ∀ v ∈ V(G) \ S, G.degree v ≤ G.degree u

/-- Unfolding characterization of `IsTopDegreeSubset`. -/
public theorem isTopDegreeSubset_def (G : Graph α β) (q : ℕ) (S : Set α) :
    IsTopDegreeSubset G q S ↔
      S ⊆ V(G) ∧ S.Finite ∧ S.ncard = min q V(G).ncard ∧
        ∀ u ∈ S, ∀ v ∈ V(G) \ S, G.degree v ≤ G.degree u :=
  Iff.rfl

private theorem exists_finset_isTopDegreeSubset (G : Graph α β) [Finite V(G)] (q : ℕ) :
    ∃ S : Finset α, IsTopDegreeSubset G q (S : Set α) := by
  classical
  induction q with
  | zero =>
    refine ⟨∅, by simp, (∅ : Finset α).finite_toSet, by simp, fun u hu ↦ by simp at hu⟩
  | succ q ih =>
    obtain ⟨S, hSV, _, hScard, hSdeg⟩ := ih
    have hRfin : (V(G) \ (S : Set α)).Finite := (Set.toFinite V(G)).subset Set.sdiff_subset
    let R : Finset α := hRfin.toFinset
    by_cases hR : R.Nonempty
    · obtain ⟨w, hwR, hwmax⟩ := Finset.exists_max_image R G.degree hR
      have hwdiff : w ∈ V(G) \ (S : Set α) := (Set.Finite.mem_toFinset hRfin).mp hwR
      have hwS : w ∉ S := hwdiff.2
      have hqlt : q < V(G).ncard := by
        have hpos : 0 < (V(G) \ (S : Set α)).ncard :=
          (Set.ncard_pos hRfin).mpr ⟨w, hwdiff⟩
        have hdiff := Set.ncard_sdiff_add_ncard_of_subset hSV (Set.toFinite V(G))
        omega
      refine ⟨insert w S, by simpa using insert_subset hwdiff.1 hSV,
        (insert w S).finite_toSet, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.ncard_insert_of_notMem hwS S.finite_toSet, hScard]
        omega
      · intro u hu v hv
        simp only [Finset.coe_insert, mem_insert_iff] at hu
        simp only [Finset.coe_insert, mem_sdiff, mem_insert_iff, not_or] at hv
        have hvR : v ∈ R := (Set.Finite.mem_toFinset hRfin).mpr ⟨hv.1, hv.2.2⟩
        have hvw : G.degree v ≤ G.degree w := hwmax v hvR
        rcases hu with rfl | huS
        · exact hvw
        · exact hvw.trans (hSdeg u huS w hwdiff)
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      have hdiff_empty : V(G) \ (S : Set α) = ∅ := by
        ext x
        simpa [R] using Finset.eq_empty_iff_forall_notMem.mp hR x
      have hVS : V(G) ⊆ (S : Set α) := Set.sdiff_eq_empty.mp hdiff_empty
      have hSV_eq : (S : Set α) = V(G) := Set.Subset.antisymm hSV hVS
      have hVle : V(G).ncard ≤ q := by
        rw [← hSV_eq]
        exact hScard.trans_le (Nat.min_le_left _ _)
      refine ⟨S, hSV, S.finite_toSet, ?_, hSdeg⟩
      rw [hScard]
      omega

/-- Canonical finite set of `min q V(G).ncard` vertices of largest degree in `G`. -/
public noncomputable def topDegreeVerts (G : Graph α β) (q : ℕ) [Finite V(G)] : Finset α :=
  (exists_finset_isTopDegreeSubset G q).choose

/-- `topDegreeVerts G q` satisfies `IsTopDegreeSubset G q`. -/
public theorem isTopDegreeSubset_topDegreeVerts (G : Graph α β) (q : ℕ) [Finite V(G)] :
    IsTopDegreeSubset G q (topDegreeVerts G q : Set α) :=
  (exists_finset_isTopDegreeSubset G q).choose_spec

/-- If `T ⊆ V(G)` is finite of cardinality `q` and every vertex in `T` has strictly larger degree
than every vertex in `V(G) \ T`, then `T` is the unique `IsTopDegreeSubset G q`. -/
public theorem eq_of_isTopDegreeSubset_of_lt {G : Graph α β} [Finite V(G)] {q : ℕ} {S T : Set α}
    (hS : IsTopDegreeSubset G q S) (hTV : T ⊆ V(G)) (hTfin : T.Finite)
    (hTcard : T.ncard = q)
    (hstrict : ∀ u ∈ T, ∀ v ∈ V(G) \ T, G.degree v < G.degree u) :
    S = T := by
  have hqle : q ≤ V(G).ncard := by
    rw [← hTcard]
    exact Set.ncard_le_ncard hTV (Set.toFinite V(G))
  have hcard_eq : S.ncard = T.ncard := by
    rw [hS.2.2.1, min_eq_left hqle, hTcard]
  by_cases hST : S ⊆ T
  · exact Set.eq_of_subset_of_ncard_le hST (by omega) hTfin
  · obtain ⟨v, hvS, hvT⟩ := Set.not_subset.mp hST
    have hTS : ¬ T ⊆ S := fun h ↦
      hvT (Set.eq_of_subset_of_ncard_le h (by omega) hS.2.1 ▸ hvS)
    obtain ⟨u, huT, huS⟩ := Set.not_subset.mp hTS
    have hlt := hstrict u huT v ⟨hS.1 hvS, hvT⟩
    have hle := hS.2.2.2 v hvS u ⟨hTV huT, huS⟩
    omega

end TopDegreeVerts

section RepairedLemma5

variable {α β : Type*} {r : ℕ} {G : Graph α β} {X S : Set α}

private theorem induce_deleteVerts_eq (G : Graph α β) (X : Set α) :
    G.induce V(G.deleteVerts X) = G.deleteVerts X := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.induce_isLink, Graph.deleteVerts_isLink, Graph.vertexSet_deleteVerts, mem_sdiff]
  exact ⟨fun ⟨hxy, hx, hy⟩ ↦ ⟨hxy, hx.2, hy.2⟩,
    fun ⟨hxy, hx, hy⟩ ↦ ⟨hxy, ⟨hxy.left_mem, hx⟩, ⟨hxy.right_mem, hy⟩⟩⟩

private theorem ncard_biUnion_incidenceSet_le [Finite E(G)] (T : Finset α) :
    (⋃ v ∈ T, G.incidenceSet v).ncard ≤ ∑ v ∈ T, G.degree v := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hs : (⋃ v ∈ s, G.incidenceSet v).Finite :=
      s.finite_toSet.biUnion fun v _ ↦ G.finite_incidenceSet v
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hu := Set.ncard_union_le (G.incidenceSet a) (⋃ v ∈ s, G.incidenceSet v)
    have hdeg : (G.incidenceSet a).ncard ≤ G.degree a := by
      rw [G.degree_eq_ncard_add_ncard (G.finite_incidenceSet a)]
      omega
    omega

private theorem ncard_edgeCut_deleteVerts_le [Finite E(G)]
    {X : Set α} (hXfin : X.Finite) :
    (G.edgeCut V(G.deleteVerts X)).ncard ≤ ∑ v ∈ hXfin.toFinset, G.degree v := by
  have hsub : G.edgeCut V(G.deleteVerts X) ⊆ ⋃ v ∈ hXfin.toFinset, G.incidenceSet v := by
    intro e he
    obtain ⟨x, y, hxy, _, hyF⟩ := (Graph.mem_edgeCut_iff).mp he
    have hyX : y ∈ X := by
      by_contra hy
      rw [Graph.vertexSet_deleteVerts] at hyF
      exact hyF ⟨hxy.right_mem, hy⟩
    exact Set.mem_biUnion ((Set.Finite.mem_toFinset hXfin).mpr hyX)
      ((G.mem_incidenceSet y e).mpr hxy.inc_right)
  have hfin : (⋃ v ∈ hXfin.toFinset, G.incidenceSet v).Finite :=
    hXfin.toFinset.finite_toSet.biUnion fun v _ ↦ G.finite_incidenceSet v
  exact (Set.ncard_le_ncard hsub hfin).trans (ncard_biUnion_incidenceSet_le hXfin.toFinset)

private theorem edgeCut_component_nonempty
    (hcomp : ∀ C : G.ConnectedComponent, ¬ IsRPseudoforest r C.1)
    (hF : IsRPseudoforest r (G.deleteVerts X))
    (C : (G.deleteVerts X).ConnectedComponent) :
    (G.edgeCut V(C.1)).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hCclosed : C.1 ≤c G := by
    refine Graph.IsClosedSubgraph.mk'
      (C.property.le.trans Graph.deleteVerts_le) fun e x hex hx ↦ ?_
    obtain ⟨y, hxy⟩ := hex
    have hy : y ∈ V(C.1) := by
      by_contra hyC
      have hcut : e ∈ G.edgeCut V(C.1) :=
        (Graph.mem_edgeCut_iff).mpr ⟨x, y, hxy, hx, hyC⟩
      rw [hempty] at hcut
      exact hcut
    have hxF := C.property.le.vertexSet_mono hx
    have hyF := C.property.le.vertexSet_mono hy
    rw [Graph.vertexSet_deleteVerts] at hxF hyF
    have hxyF : (G.deleteVerts X).IsLink e x y :=
      (G.deleteVerts_isLink X).mpr ⟨hxy, hxF.2, hyF.2⟩
    exact (C.property.isClosedSubgraph.isLink_congr hx).mpr hxyF |>.edge_mem
  have hCcomp : C.1.IsConnectedComponentOf G :=
    isConnectedComponentOf_of_isClosedSubgraph_of_connected hCclosed C.property.connected
  exact hcomp ⟨C.1, hCcomp⟩
    ((connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mpr (hF C))

private theorem componentCount_deleteVerts_le_ncard_edgeCut [Finite V(G)] [Finite E(G)]
    (hcomp : ∀ C : G.ConnectedComponent, ¬ IsRPseudoforest r C.1)
    (hF : IsRPseudoforest r (G.deleteVerts X)) :
    (G.deleteVerts X).componentCount ≤ (G.edgeCut V(G.deleteVerts X)).ncard := by
  classical
  let F := G.deleteVerts X
  have hVF : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  cases nonempty_fintype F.ConnectedComponent
  have hcut_fin : (G.edgeCut V(F)).Finite :=
    (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  have hmem_F_of_cut : ∀ (C : F.ConnectedComponent) {e : β} {x y : α},
      G.IsLink e x y → x ∈ V(C.1) → y ∉ V(C.1) → y ∉ V(F) := by
    intro C e x y hxy hxC hyC hyF
    have hxF := C.property.le.vertexSet_mono hxC
    rw [Graph.vertexSet_deleteVerts] at hxF hyF
    have hxyF : F.IsLink e x y := (G.deleteVerts_isLink X).mpr ⟨hxy, hxF.2, hyF.2⟩
    exact hyC ((C.property.isClosedSubgraph.mem_iff_of_isLink hxyF).mp hxC)
  have hsub : ∀ C : F.ConnectedComponent, G.edgeCut V(C.1) ⊆ G.edgeCut V(F) := by
    intro C e he
    obtain ⟨x, y, hxy, hxC, hyC⟩ := (Graph.mem_edgeCut_iff).mp he
    exact (Graph.mem_edgeCut_iff).mpr
      ⟨x, y, hxy, C.property.le.vertexSet_mono hxC, hmem_F_of_cut C hxy hxC hyC⟩
  have hdisj : ∀ C ∈ (Finset.univ : Finset F.ConnectedComponent),
      ∀ D ∈ (Finset.univ : Finset F.ConnectedComponent), C ≠ D →
        Disjoint (G.edgeCut V(C.1)) (G.edgeCut V(D.1)) := by
    intro C _ D _ hCD
    rw [Set.disjoint_left]
    intro e heC heD
    obtain ⟨xC, yC, hxyC, hxC, _⟩ := (Graph.mem_edgeCut_iff).mp heC
    obtain ⟨xD, yD, hxyD, hxD, hyD⟩ := (Graph.mem_edgeCut_iff).mp heD
    have hyDF : yD ∉ V(F) := hmem_F_of_cut D hxyD hxD hyD
    rcases hxyC.left_eq_or_eq hxyD with rfl | rfl
    · exact hCD (Graph.ConnectedComponent.eq_of_mem_of_mem hxC hxD)
    · exact hyDF (C.property.le.vertexSet_mono hxC)
  have hunion_sub : (⋃ C ∈ (Finset.univ : Finset F.ConnectedComponent), G.edgeCut V(C.1)) ⊆
      G.edgeCut V(F) :=
    Set.iUnion₂_subset fun C _ ↦ hsub C
  have hunion_le : (⋃ C ∈ (Finset.univ : Finset F.ConnectedComponent), G.edgeCut V(C.1)).ncard ≤
      (G.edgeCut V(F)).ncard :=
    Set.ncard_le_ncard hunion_sub hcut_fin
  have hunion_eq : (⋃ C ∈ (Finset.univ : Finset F.ConnectedComponent), G.edgeCut V(C.1)).ncard =
      ∑ C : F.ConnectedComponent, (G.edgeCut V(C.1)).ncard := by
    induction (Finset.univ : Finset F.ConnectedComponent) using Finset.induction with
    | empty => simp
    | insert C s hCs ih =>
      have hCfin : (G.edgeCut V(C.1)).Finite := hcut_fin.subset (hsub C)
      have hsfin : (⋃ D ∈ s, G.edgeCut V(D.1)).Finite :=
        s.finite_toSet.biUnion fun D _ ↦ hcut_fin.subset (hsub D)
      have hds : Disjoint (G.edgeCut V(C.1)) (⋃ D ∈ s, G.edgeCut V(D.1)) := by
        rw [Set.disjoint_iUnion₂_right]
        intro D hDs
        exact hdisj C (Finset.mem_univ C) D (Finset.mem_univ D) (fun h ↦ hCs (h ▸ hDs))
      rw [Finset.set_biUnion_insert, Finset.sum_insert hCs,
        Set.ncard_union_eq hds hCfin hsfin, ih]
  have hsum_le : ∑ _C : F.ConnectedComponent, 1 ≤
      ∑ C : F.ConnectedComponent, (G.edgeCut V(C.1)).ncard := by
    refine Finset.sum_le_sum fun C _ ↦ Nat.succ_le_of_lt ?_
    exact (Set.ncard_pos (hcut_fin.subset (hsub C))).mpr
      (edgeCut_component_nonempty hcomp hF C)
  have hcard1 : (Finset.univ : Finset F.ConnectedComponent).card =
      ∑ _C : F.ConnectedComponent, 1 := by
    simp
  rw [F.componentCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ, hcard1]
  dsimp only [F] at *
  omega

private theorem disjoint_topDegreeSubset_ineq [Finite V(G)] [Finite E(G)]
    (hr : 1 ≤ r) {k q : ℕ} (hred : IsReduced G r k)
    (hqV : q ≤ V(G).ncard) (hqpos : 1 ≤ q)
    (hS : IsTopDegreeSubset G q S) (hX : IsRPseudoforestDeletionSet G r k X)
    (hdisj : Disjoint X S) :
    ∃ dMax : ℕ, 3 ≤ dMax ∧ q ≤ V(G.deleteVerts X).ncard ∧
      (V(G.deleteVerts X).ncard : ℤ) + ((q : ℤ) - (2 * (r : ℤ) - 1) * k) * dMax ≤
        3 * (q : ℤ) := by
  classical
  let F := G.deleteVerts X
  have hVF : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  have hEF : Finite E(F) := (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
  have hScard : S.ncard = q := by rw [hS.2.2.1, min_eq_left hqV]
  have hXne : X.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hVne : V(G).Nonempty := (Set.ncard_pos (Set.toFinite V(G))).mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hVne
    let C := G.connectedComponentOf v₀ hv₀
    have hFG : F = G := by simp [F, hempty]
    have hFps : IsRPseudoforest r G := hFG ▸ hX.isRPseudoforest
    exact hred.not_isRPseudoforest_component C
      ((connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mpr (hFps C))
  obtain ⟨v₀, hv₀⟩ := hXne
  have hXfin : X.Finite := hX.finite
  obtain ⟨vMax, hvMax_mem, hvMax_max⟩ :=
    Finset.exists_max_image hXfin.toFinset G.degree ⟨v₀, (Set.Finite.mem_toFinset hXfin).mpr hv₀⟩
  have hvMax : vMax ∈ X := (Set.Finite.mem_toFinset hXfin).mp hvMax_mem
  let dMax := G.degree vMax
  have hdMax3 : 3 ≤ dMax := hred.three_le_degree (hX.vertexSet_subset hvMax)
  have hXdeg : ∑ v ∈ hXfin.toFinset, G.degree v ≤ k * dMax := by
    have h1 : ∑ v ∈ hXfin.toFinset, G.degree v ≤ ∑ _v ∈ hXfin.toFinset, dMax :=
      Finset.sum_le_sum fun v hv ↦ hvMax_max v hv
    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card X hXfin] at h1
    have hXk : X.ncard ≤ k := by
      have := hX.ncard_le
      omega
    exact h1.trans (Nat.mul_le_mul_right dMax hXk)
  have hcut_le : (G.edgeCut V(F)).ncard ≤ k * dMax :=
    (ncard_edgeCut_deleteVerts_le hXfin).trans hXdeg
  have hcomp_le : F.componentCount ≤ k * dMax :=
    (componentCount_deleteVerts_le_ncard_edgeCut hred.not_isRPseudoforest_component
      hX.isRPseudoforest).trans hcut_le
  have hEF_le : E(F).ncard ≤ V(F).ncard + (r - 1) * F.componentCount :=
    hX.isRPseudoforest.ncard_edgeSet_le_add_componentCount hr
  have hVFfin : V(F).Finite := Set.toFinite V(F)
  have hVF_sub : V(F) ⊆ V(G) := Graph.deleteVerts_le.vertexSet_mono
  have hdeg_cut := G.sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut hVF_sub hVFfin
  rw [induce_deleteVerts_eq] at hdeg_cut
  have hSVF : S ⊆ V(F) := by
    intro u hu
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨hS.1 hu, Set.disjoint_right.mp hdisj hu⟩
  have hqVF : q ≤ V(F).ncard := hScard ▸ Set.ncard_le_ncard hSVF hVFfin
  have hSfin : S.Finite := hS.2.1
  have hVFSfin : (V(F) \ S).Finite := hVFfin.subset Set.sdiff_subset
  have hVF_split_sum : ∑ v ∈ hVFfin.toFinset, G.degree v =
      (∑ v ∈ hSfin.toFinset, G.degree v) + ∑ v ∈ hVFSfin.toFinset, G.degree v := by
    have hdisj_fin : Disjoint hSfin.toFinset hVFSfin.toFinset := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Set.Finite.mem_toFinset] at hu1 hu2
      exact hu2.2 hu1
    have hunion_fin : hSfin.toFinset ∪ hVFSfin.toFinset = hVFfin.toFinset := by
      ext u
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hu ↦ hSVF hu) And.left,
        fun hu ↦ by by_cases huS : u ∈ S <;> tauto⟩
    rw [← hunion_fin, Finset.sum_union hdisj_fin]
  have hS_lower : q * dMax ≤ ∑ v ∈ hSfin.toFinset, G.degree v := by
    have hvMax_not_S : vMax ∈ V(G) \ S :=
      ⟨hX.vertexSet_subset hvMax, Set.disjoint_left.mp hdisj hvMax⟩
    have hle : ∑ _v ∈ hSfin.toFinset, dMax ≤ ∑ v ∈ hSfin.toFinset, G.degree v :=
      Finset.sum_le_sum fun u hu ↦
        hS.2.2.2 u ((Set.Finite.mem_toFinset hSfin).mp hu) vMax hvMax_not_S
    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card S hSfin, hScard] at hle
    exact hle
  have hVFS_lower : 3 * (V(F).ncard - q) ≤ ∑ v ∈ hVFSfin.toFinset, G.degree v := by
    have hle : ∑ _v ∈ hVFSfin.toFinset, 3 ≤ ∑ v ∈ hVFSfin.toFinset, G.degree v :=
      Finset.sum_le_sum fun u hu ↦
        hred.three_le_degree (hVF_sub ((Set.Finite.mem_toFinset hVFSfin).mp hu).1)
    rw [Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_eq_toFinset_card (V(F) \ S) hVFSfin] at hle
    have hdiff_card := Set.ncard_sdiff_add_ncard_of_subset hSVF hVFfin
    rw [hScard] at hdiff_card
    have hsub_eq : (V(F) \ S).ncard = V(F).ncard - q := by omega
    rwa [hsub_eq] at hle
  refine ⟨dMax, hdMax3, hqVF, ?_⟩
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub hr
  have hEF_Z : (E(F).ncard : ℤ) ≤ (V(F).ncard : ℤ) + ((r : ℤ) - 1) * (F.componentCount : ℤ) := by
    rw [← hr1]
    exact_mod_cast hEF_le
  have hcomp_Z : (F.componentCount : ℤ) ≤ (k : ℤ) * (dMax : ℤ) := by exact_mod_cast hcomp_le
  have hcut_Z : ((G.edgeCut V(F)).ncard : ℤ) ≤ (k : ℤ) * (dMax : ℤ) := by
    exact_mod_cast hcut_le
  have hVq : ((V(F).ncard - q : ℕ) : ℤ) = (V(F).ncard : ℤ) - (q : ℤ) := Int.ofNat_sub hqVF
  have hdeg_nat : q * dMax + 3 * (V(F).ncard - q) ≤
      2 * E(F).ncard + (G.edgeCut V(F)).ncard := by
    calc q * dMax + 3 * (V(F).ncard - q)
        ≤ (∑ v ∈ hSfin.toFinset, G.degree v) + ∑ v ∈ hVFSfin.toFinset, G.degree v :=
          Nat.add_le_add hS_lower hVFS_lower
      _ = ∑ v ∈ hVFfin.toFinset, G.degree v := hVF_split_sum.symm
      _ = 2 * E(F).ncard + (G.edgeCut V(F)).ncard := hdeg_cut
  have hdeg_Z : (q : ℤ) * (dMax : ℤ) + 3 * ((V(F).ncard : ℤ) - (q : ℤ)) ≤
      2 * (E(F).ncard : ℤ) + ((G.edgeCut V(F)).ncard : ℤ) := by
    rw [← hVq]
    exact_mod_cast hdeg_nat
  have hr_nonneg : (0 : ℤ) ≤ (r : ℤ) - 1 := by omega
  have hEF_Z2 : (E(F).ncard : ℤ) ≤ (V(F).ncard : ℤ) + ((r : ℤ) - 1) * ((k : ℤ) * dMax) := by
    nlinarith
  nlinarith

/-- **Repaired Lemma 4 (`arXiv:2011.12500v1`, general `r ≥ 1`)**: for `1 ≤ r`
and `1 ≤ k`, if `(G, r, k)` is a finite reduced instance with `6 * r * k ≤ V(G).ncard` and `S` is
any top-`(2 * r + 1) * k` degree subset of `V(G)`, then every `r`-pseudoforest deletion set `X`
for `(G, r, k)` intersects `S`. -/
public theorem lemma5_repaired_general [Finite V(G)] [Finite E(G)]
    (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) (hred : IsReduced G r k)
    (hn : 6 * r * k ≤ V(G).ncard)
    (hS : IsTopDegreeSubset G ((2 * r + 1) * k) S)
    (hX : IsRPseudoforestDeletionSet G r k X) :
    (X ∩ S).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
  have hqV : (2 * r + 1) * k ≤ V(G).ncard := by
    have h1 : 2 * r + 1 ≤ 6 * r := by omega
    exact (Nat.mul_le_mul_right k h1).trans hn
  have hqpos : 1 ≤ (2 * r + 1) * k := Nat.mul_pos (by omega) hk
  obtain ⟨dMax, hdMax, _, hineq⟩ :=
    disjoint_topDegreeSubset_ineq hr hred hqV hqpos hS hX hempty
  have hVFfin : V(G.deleteVerts X).Finite := by
    rw [Graph.vertexSet_deleteVerts]; exact (Set.toFinite V(G)).subset Set.sdiff_subset
  have hVnat : V(G).ncard = V(G.deleteVerts X).ncard + X.ncard := by
    have hunion : V(G.deleteVerts X) ∪ X = V(G) := by
      ext v
      simp only [Graph.vertexSet_deleteVerts, mem_union, mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left (fun hv ↦ hX.vertexSet_subset hv), fun hv ↦ by tauto⟩
    have hdisj : Disjoint V(G.deleteVerts X) X := by
      rw [Set.disjoint_left]
      intro v hvF hvX
      rw [Graph.vertexSet_deleteVerts] at hvF
      exact hvF.2 hvX
    rw [← hunion, Set.ncard_union_eq hdisj hVFfin hX.finite]
  have hV_Z : (V(G).ncard : ℤ) = (V(G.deleteVerts X).ncard : ℤ) + (X.ncard : ℤ) := by
    exact_mod_cast hVnat
  have hXk_Z : (X.ncard : ℤ) ≤ k := hX.ncard_le
  have hn_Z : 6 * (r : ℤ) * (k : ℤ) ≤ (V(G).ncard : ℤ) := by exact_mod_cast hn
  have hk_Z : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hdMax_Z : (3 : ℤ) ≤ dMax := by exact_mod_cast hdMax
  have hcoeff : (((2 * r + 1) * k : ℕ) : ℤ) - (2 * (r : ℤ) - 1) * k = 2 * (k : ℤ) := by
    push_cast
    ring
  rw [hcoeff] at hineq
  have hrhs : 3 * (((2 * r + 1) * k : ℕ) : ℤ) = 6 * (r : ℤ) * k + 3 * k := by
    push_cast
    ring
  rw [hrhs] at hineq
  have hd_prod : 6 * (k : ℤ) ≤ 2 * (k : ℤ) * dMax := by nlinarith
  omega

/-- **Repaired Lemma 4 (`arXiv:2011.12500v1`, `r = 1` nonempty case)**: for
`r = 1` and `1 ≤ k`, if `(G, 1, k)` is a nonempty finite reduced instance and `S` is any
top-`10 * k` degree subset of `V(G)`, then every `1`-pseudoforest deletion set `X` intersects `S`.
-/
public theorem lemma5_repaired_r_one_of_nonempty [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hk : 1 ≤ k) (hVne : V(G).Nonempty) (hred : IsReduced G 1 k)
    (hS : IsTopDegreeSubset G (10 * k) S)
    (hX : IsRPseudoforestDeletionSet G 1 k X) :
    (X ∩ S).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
  by_cases hVle : V(G).ncard ≤ 10 * k
  · have hScard : S.ncard = V(G).ncard := by rw [hS.2.2.1, min_eq_right hVle]
    have hSV_eq : S = V(G) := Set.eq_of_subset_of_ncard_le hS.1 (by omega) (Set.toFinite V(G))
    have hXsubS : X ⊆ S := hSV_eq ▸ hX.vertexSet_subset
    have hXempty : X = ∅ := by
      ext x
      exact ⟨fun hx ↦ Set.disjoint_left.mp hempty hx (hXsubS hx), False.elim⟩
    have hFG : G.deleteVerts X = G := by simp [hXempty]
    have hFps : IsRPseudoforest 1 G := hFG ▸ hX.isRPseudoforest
    obtain ⟨v₀, hv₀⟩ := hVne
    let C := G.connectedComponentOf v₀ hv₀
    exact hred.not_isRPseudoforest_component C
      ((connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mpr (hFps C))
  · push Not at hVle
    have hqV : 10 * k ≤ V(G).ncard := hVle.le
    have hqpos : 1 ≤ 10 * k := by omega
    obtain ⟨dMax, hdMax, hqVF, hineq⟩ :=
      disjoint_topDegreeSubset_ineq (r := 1) le_rfl hred hqV hqpos hS hX hempty
    have hk_Z : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hdMax_Z : (3 : ℤ) ≤ dMax := by exact_mod_cast hdMax
    have hqVF_Z : 10 * (k : ℤ) ≤ (V(G.deleteVerts X).ncard : ℤ) := by exact_mod_cast hqVF
    have hcoeff : (((10 * k : ℕ) : ℤ) - (2 * ((1 : ℕ) : ℤ) - 1) * (k : ℤ)) = 9 * (k : ℤ) := by
      push_cast; ring
    rw [hcoeff] at hineq
    have hrhs : 3 * (((10 * k : ℕ) : ℤ)) = 30 * (k : ℤ) := by push_cast; ring
    rw [hrhs] at hineq
    have hd_prod : 27 * (k : ℤ) ≤ 9 * (k : ℤ) * dMax := by nlinarith
    omega

/-- **Repaired Lemma 4 (`arXiv:2011.12500v1`, `r = 1` case)**: for `r = 1` and
`1 ≤ k`, if `(G, 1, k)` is a finite reduced instance with `6 * k ≤ V(G).ncard` and `S` is any
top-`10 * k` degree subset of `V(G)`, then every `1`-pseudoforest deletion set `X` intersects `S`.
-/
public theorem lemma5_repaired_r_one [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hk : 1 ≤ k) (hred : IsReduced G 1 k)
    (hn : 6 * k ≤ V(G).ncard)
    (hS : IsTopDegreeSubset G (10 * k) S)
    (hX : IsRPseudoforestDeletionSet G 1 k X) :
    (X ∩ S).Nonempty :=
  lemma5_repaired_r_one_of_nonempty hk
    ((Set.ncard_pos (Set.toFinite V(G))).mp (by omega)) hred hS hX

end RepairedLemma5

section ReductionClosure

universe u v
variable {α : Type u} {β : Type v} {r : ℕ} {k : ℤ} {G : Graph α β}

private theorem reachable_of_walk_adj {α β₁ β₂ : Type*} {G₁ : Graph α β₁} {G₂ : Graph α β₂}
    (hV : V(G₁) ⊆ V(G₂)) (hadj : ∀ x y, G₁.Adj x y → G₂.Adj x y) :
    ∀ {x y : α}, x ∈ V(G₁) → G₁.Walk x y → G₂.Reachable x y
  | x, _, hx, .nil => Graph.Reachable.refl (hV hx)
  | x, _, _, .cons _ hxy pyz => by
    obtain ⟨e, he⟩ := hadj _ _ hxy.adj
    exact he.reachable.trans (reachable_of_walk_adj hV hadj hxy.right_mem pyz)

private theorem mem_edgeSet_component_iff {α β : Type*} {G : Graph α β}
    (C : G.ConnectedComponent) (e : β) :
    e ∈ E(C.1) ↔ ∃ x y, G.IsLink e x y ∧ x ∈ V(C.1) := by
  refine ⟨fun he ↦ ?_, fun ⟨x, y, hxy, hx⟩ ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := C.1.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy.mono C.property.le, hxy.left_mem⟩
  · exact ((C.property.isClosedSubgraph.isLink_congr hx).mpr hxy).edge_mem

private theorem isRPseudoforest_of_edgeEquiv {α β₁ β₂ : Type*}
    {G₁ : Graph α β₁} {G₂ : Graph α β₂} [Finite V(G₁)] [Finite E(G₁)]
    (hV : V(G₁) = V(G₂)) (φ : E(G₁) ≃ E(G₂))
    (hlink : ∀ (e : E(G₁)) (x y : α), G₂.IsLink (φ e).1 x y ↔ G₁.IsLink e.1 x y)
    (h₁ : IsRPseudoforest r G₁) :
    IsRPseudoforest r G₂ := by
  have hVF₂ : Finite V(G₂) := hV ▸ ‹Finite V(G₁)›
  have hEF₂ : Finite E(G₂) := Finite.of_equiv E(G₁) φ
  have hadj : ∀ x y, G₁.Adj x y ↔ G₂.Adj x y := by
    intro x y
    refine ⟨fun ⟨e, h⟩ ↦ ⟨(φ ⟨e, h.edge_mem⟩).1, (hlink ⟨e, h.edge_mem⟩ x y).mpr h⟩,
      fun ⟨e', h'⟩ ↦ ⟨(φ.symm ⟨e', h'.edge_mem⟩).1, ?_⟩⟩
    have hspec := (hlink (φ.symm ⟨e', h'.edge_mem⟩) x y).mp
    rw [Equiv.apply_symm_apply] at hspec
    exact hspec h'
  have hreach : ∀ x y, G₁.Reachable x y ↔ G₂.Reachable x y := by
    intro x y
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp h
      exact reachable_of_walk_adj hV.subset (fun a b hab ↦ (hadj a b).mp hab) hx p
    · obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp h
      exact reachable_of_walk_adj hV.symm.subset (fun a b hab ↦ (hadj a b).mpr hab) hx p
  intro D
  obtain ⟨v, hvD⟩ := D.property.nonempty
  have hvG₁ : v ∈ V(G₁) := hV ▸ D.property.le.vertexSet_mono hvD
  let C := G₁.connectedComponentOf v hvG₁
  have hDeq : D = G₂.connectedComponentOf v (hV ▸ hvG₁) :=
    Graph.ConnectedComponent.eq_of_mem_of_mem hvD
      (G₂.mem_vertexSet_connectedComponentOf_self (hV ▸ hvG₁))
  have hVC : V(C.1) = V(D.1) := by
    ext w
    rw [hDeq, G₁.mem_vertexSet_connectedComponentOf_iff hvG₁,
      G₂.mem_vertexSet_connectedComponentOf_iff (hV ▸ hvG₁), hreach]
  have hEC_equiv : E(C.1) ≃ E(D.1) := by
    refine ⟨fun e ↦ ⟨(φ ⟨e.1, C.property.le.edgeSet_mono e.2⟩).1, ?_⟩,
      fun e' ↦ ⟨(φ.symm ⟨e'.1, D.property.le.edgeSet_mono e'.2⟩).1, ?_⟩,
      fun e ↦ Subtype.ext (by simp), fun e' ↦ Subtype.ext (by simp)⟩
    · obtain ⟨x, y, hxy, hxC⟩ := (mem_edgeSet_component_iff C e.1).mp e.2
      exact (mem_edgeSet_component_iff D _).mpr
        ⟨x, y, (hlink ⟨e.1, C.property.le.edgeSet_mono e.2⟩ x y).mpr hxy, hVC ▸ hxC⟩
    · obtain ⟨x, y, hxy, hxD⟩ := (mem_edgeSet_component_iff D e'.1).mp e'.2
      have hspec := (hlink (φ.symm ⟨e'.1, D.property.le.edgeSet_mono e'.2⟩) x y).mp
      rw [Equiv.apply_symm_apply] at hspec
      exact (mem_edgeSet_component_iff C _).mpr ⟨x, y, hspec hxy, hVC ▸ hxD⟩
  have hVCfin : Finite V(C.1) := (Set.toFinite V(G₁)).subset C.property.le.vertexSet_mono
  have hECfin : Finite E(C.1) := (Set.toFinite E(G₁)).subset C.property.le.edgeSet_mono
  have hVDfin : Finite V(D.1) := (Set.toFinite V(G₂)).subset D.property.le.vertexSet_mono
  have hEDfin : Finite E(D.1) := (Set.toFinite E(G₂)).subset D.property.le.edgeSet_mono
  have hEcard : E(C.1).ncard = E(D.1).ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_congr hEC_equiv
  have hCR : IsRPseudoforest r C.1 :=
    (connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mpr (h₁ C)
  have hle := (connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le C.property.connected).mp hCR
  rw [hVC, hEcard] at hle
  exact (connected_isRPseudoforest_iff_isAlmostRForest D.property.connected).mp
    ((connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le D.property.connected).mpr hle)

private theorem isYesInstance_of_edgeEquiv {α β₁ β₂ : Type*}
    {G₁ : Graph α β₁} {G₂ : Graph α β₂} [Finite V(G₁)] [Finite E(G₁)]
    (hV : V(G₁) = V(G₂)) (φ : E(G₁) ≃ E(G₂))
    (hlink : ∀ (e : E(G₁)) (x y : α), G₂.IsLink (φ e).1 x y ↔ G₁.IsLink e.1 x y)
    (h₁ : IsYesInstance G₁ r k) :
    IsYesInstance G₂ r k := by
  obtain ⟨X, hX⟩ := h₁
  have hVF₁ : Finite V(G₁.deleteVerts X) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  have hEF₁ : Finite E(G₁.deleteVerts X) :=
    (Set.toFinite E(G₁)).subset Graph.deleteVerts_le.edgeSet_mono
  have hVdel : V(G₁.deleteVerts X) = V(G₂.deleteVerts X) := by
    rw [Graph.vertexSet_deleteVerts, Graph.vertexSet_deleteVerts, hV]
  let φ_del : E(G₁.deleteVerts X) ≃ E(G₂.deleteVerts X) :=
    { toFun := fun e ↦ ⟨(φ ⟨e.1, Graph.deleteVerts_le.edgeSet_mono e.2⟩).1, by
        obtain ⟨x, y, hxy⟩ := (G₁.deleteVerts X).exists_isLink_of_mem_edgeSet e.2
        rw [Graph.deleteVerts_isLink] at hxy
        exact ((G₂.deleteVerts_isLink X).mpr
          ⟨(hlink ⟨e.1, Graph.deleteVerts_le.edgeSet_mono e.2⟩ x y).mpr hxy.1,
            hxy.2⟩).edge_mem⟩
      invFun := fun e' ↦ ⟨(φ.symm ⟨e'.1, Graph.deleteVerts_le.edgeSet_mono e'.2⟩).1, by
        obtain ⟨x, y, hxy⟩ := (G₂.deleteVerts X).exists_isLink_of_mem_edgeSet e'.2
        rw [Graph.deleteVerts_isLink] at hxy
        have hspec := (hlink (φ.symm ⟨e'.1, Graph.deleteVerts_le.edgeSet_mono e'.2⟩) x y).mp
        rw [Equiv.apply_symm_apply] at hspec
        exact ((G₁.deleteVerts_isLink X).mpr ⟨hspec hxy.1, hxy.2⟩).edge_mem⟩
      left_inv := fun e ↦ Subtype.ext (by simp)
      right_inv := fun e' ↦ Subtype.ext (by simp) }
  have hdel₂ : IsRPseudoforest r (G₂.deleteVerts X) := by
    refine isRPseudoforest_of_edgeEquiv hVdel φ_del (fun e x y ↦ ?_) hX.isRPseudoforest
    simp only [φ_del, Equiv.coe_fn_mk, Graph.deleteVerts_isLink]
    rw [hlink ⟨e.1, Graph.deleteVerts_le.edgeSet_mono e.2⟩ x y]
  exact isYesInstance_of_deletionSet
    (isRPseudoforestDeletionSet_mk (hV ▸ hX.vertexSet_subset) hX.finite hX.ncard_le hdel₂)

private def liftEdgeGraph (G : Graph α β) : Graph α (Option β) where
  vertexSet := V(G)
  IsLink e x y := match e with
    | none => False
    | some e' => G.IsLink e' x y
  isLink_symm e _ := by
    cases e with
    | none => exact ⟨fun _ _ h ↦ False.elim h⟩
    | some e' => exact ⟨fun x y h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y x' y' h h' := by
    cases e with
    | none => exact False.elim h
    | some e' => exact h.left_eq_or_eq h'
  left_mem_of_isLink e x y h := by
    cases e with
    | none => exact False.elim h
    | some e' => exact h.left_mem

@[simp]
private theorem vertexSet_liftEdgeGraph (G : Graph α β) : V(liftEdgeGraph G) = V(G) :=
  rfl

@[simp]
private theorem liftEdgeGraph_isLink (G : Graph α β) (e : Option β) (x y : α) :
    (liftEdgeGraph G).IsLink e x y ↔ match e with | none => False | some e' => G.IsLink e' x y :=
  Iff.rfl

private def mapOptEdge (e₁ : β) : Option β → β
  | none => e₁
  | some e₀ => e₀

@[simp]
private theorem mapOptEdge_none (e₁ : β) : mapOptEdge e₁ none = e₁ := rfl

@[simp]
private theorem mapOptEdge_some (e₁ e₀ : β) : mapOptEdge e₁ (some e₀) = e₀ := rfl

/-- **Reduction Rule 5 (`arXiv:2011.12500v1`, edge-reuse form)**:
bypassing a loopless degree-`2` vertex `v` by reusing one of its two incident edges `e₁` as the
replacement edge yields an equivalent instance `(bypassVertex G v u w e₁, r, k)`. -/
public theorem bypassVertex_reuse_safe [Finite V(G)] [Finite E(G)]
    {v u w : α} {e₁ e₂ : β}
    (hv : v ∈ V(G)) (hloop : G.loopSet v = ∅) (he₁₂ : e₁ ≠ e₂)
    (hinc : G.incidenceSet v = {e₁, e₂}) (h₁ : G.IsLink e₁ v u) (h₂ : G.IsLink e₂ v w)
    (k : ℤ) :
    IsYesInstance (bypassVertex G v u w e₁) r k ↔ IsYesInstance G r k := by
  classical
  let G' := liftEdgeGraph G
  have hVG' : Finite V(G') := ‹Finite V(G)›
  have hmemG' : ∀ e : Option β, e ∈ E(G') ↔ ∃ e₀ ∈ E(G), e = some e₀ := by
    intro e
    cases e with
    | none =>
      refine ⟨fun h ↦ ?_, by rintro ⟨e₀, _, h⟩; contradiction⟩
      obtain ⟨x, y, hxy⟩ := G'.exists_isLink_of_mem_edgeSet h
      exact False.elim hxy
    | some e₀ =>
      refine ⟨fun h ↦ ?_, ?_⟩
      · obtain ⟨x, y, hxy⟩ := G'.exists_isLink_of_mem_edgeSet h
        exact ⟨e₀, Graph.IsLink.edge_mem (G := G) hxy, rfl⟩
      · rintro ⟨e₁', he₁', h⟩
        obtain rfl : e₀ = e₁' := Option.some.inj h
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he₁'
        exact Graph.IsLink.edge_mem (G := G') (e := some e₀) hxy
  have hEG' : Finite E(G') := by
    have hsub : E(G') ⊆ Option.some '' E(G) := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := (hmemG' e).mp he
      exact ⟨e₀, he₀, rfl⟩
    exact Set.Finite.to_subtype ((Set.toFinite E(G)).image Option.some |>.subset hsub)
  have hvG' : v ∈ V(G') := hv
  have hloopG' : G'.loopSet v = ∅ := by
    ext e
    cases e with
    | none => simp [G', Graph.mem_loopSet, ← Graph.isLink_self_iff]
    | some e₀ =>
      simp only [G', Graph.mem_loopSet, ← Graph.isLink_self_iff, liftEdgeGraph_isLink]
      rw [Graph.isLink_self_iff, ← G.mem_loopSet v e₀, hloop]
      simp
  have hincG' : G'.incidenceSet v = {some e₁, some e₂} := by
    ext e
    cases e with
    | none => simp [G', Graph.mem_incidenceSet, Graph.Inc]
    | some e₀ =>
      simp only [G', Graph.mem_incidenceSet, Graph.Inc, liftEdgeGraph_isLink, mem_insert_iff,
        mem_singleton_iff, Option.some.injEq]
      change G.Inc e₀ v ↔ e₀ = e₁ ∨ e₀ = e₂
      rw [← G.mem_incidenceSet v e₀, hinc, mem_insert_iff, mem_singleton_iff]
  have h₁G' : G'.IsLink (some e₁) v u := h₁
  have h₂G' : G'.IsLink (some e₂) v w := h₂
  have hnoneG' : (none : Option β) ∉ E(G') := by
    intro h
    obtain ⟨e₀, _, hc⟩ := (hmemG' none).mp h
    contradiction
  have hsafe := bypassVertex_safe (r := r) hvG' hloopG' (Option.some_injective β |>.ne he₁₂)
    hincG' h₁G' h₂G' hnoneG' k
  have huv : u ≠ v := fun h ↦ by simpa [hloop] using (G.mem_loopSet v e₁).mpr (h ▸ h₁)
  have hwv : w ≠ v := fun h ↦ by simpa [hloop] using (G.mem_loopSet v e₂).mpr (h ▸ h₂)
  have hu_del : u ∈ V(G) \ {v} := ⟨h₁.right_mem, huv⟩
  have hw_del : w ∈ V(G) \ {v} := ⟨h₂.right_mem, hwv⟩
  set H₁ := bypassVertex G v u w e₁
  set H₂ := bypassVertex G' v u w none
  have hVH₁ : Finite V(H₁) := finite_vertexSet_bypassVertex G v u w e₁
  have hEH₁ : Finite E(H₁) := finite_edgeSet_bypassVertex G v u w e₁
  have hVH₂ : Finite V(H₂) := finite_vertexSet_bypassVertex G' v u w none
  have hEH₂ : Finite E(H₂) := finite_edgeSet_bypassVertex G' v u w none
  have hno_e1 : ∀ x y, x ≠ v → y ≠ v → ¬ G.IsLink e₁ x y := by
    intro x y hxv hyv hxy
    rcases h₁.left_eq_or_eq hxy with rfl | rfl
    · exact hxv rfl
    · exact hyv rfl
  have hsome_ne1 : ∀ e₀, some e₀ ∈ E(H₂) → e₀ ≠ e₁ := by
    rintro e₀ he₀ rfl
    obtain ⟨x, y, hxy⟩ := H₂.exists_isLink_of_mem_edgeSet he₀
    rw [bypassVertex_isLink] at hxy
    rcases hxy with ⟨hc, _⟩ | ⟨_, hxv, hyv, hxyG⟩
    · contradiction
    · exact hno_e1 x y hxv hyv hxyG
  let φH : E(H₂) ≃ E(H₁) :=
    { toFun := fun e ↦ ⟨mapOptEdge e₁ e.1, by
        obtain ⟨x, y, hxy⟩ := H₂.exists_isLink_of_mem_edgeSet e.2
        rw [bypassVertex_isLink] at hxy
        cases hce : e.1 with
        | none =>
          simp only [mapOptEdge_none]
          exact ((bypassVertex_isLink G v u w e₁ e₁ u w).mpr
            (Or.inl ⟨rfl, hu_del, hw_del, rfl⟩)).edge_mem
        | some e₀ =>
          simp only [mapOptEdge_some]
          have he01 : e₀ ≠ e₁ := hsome_ne1 e₀ (hce ▸ e.2)
          rw [hce] at hxy
          rcases hxy with ⟨hc, _⟩ | ⟨_, hxv, hyv, hxyG⟩
          · contradiction
          · exact ((bypassVertex_isLink G v u w e₁ e₀ x y).mpr
              (Or.inr ⟨he01, hxv, hyv, hxyG⟩)).edge_mem⟩
      invFun := fun e ↦ ⟨if e.1 = e₁ then none else some e.1, by
        obtain ⟨x, y, hxy⟩ := H₁.exists_isLink_of_mem_edgeSet e.2
        rw [bypassVertex_isLink] at hxy
        split_ifs with he1
        · exact ((bypassVertex_isLink G' v u w none none u w).mpr
            (Or.inl ⟨rfl, hu_del, hw_del, rfl⟩)).edge_mem
        · rcases hxy with ⟨h1, _⟩ | ⟨_, hxv, hyv, hxyG⟩
          · exact absurd h1 he1
          · exact ((bypassVertex_isLink G' v u w none (some e.1) x y).mpr
              (Or.inr ⟨Option.some_ne_none _, hxv, hyv, hxyG⟩)).edge_mem⟩
      left_inv := fun e ↦ by
        ext
        cases hce : e.1 with
        | none => simp [hce]
        | some e₀ =>
          have he01 : e₀ ≠ e₁ := hsome_ne1 e₀ (hce ▸ e.2)
          simp [hce, he01]
      right_inv := fun e ↦ by
        ext
        by_cases he1 : e.1 = e₁ <;> simp [he1] }
  have hH_iff : IsYesInstance H₂ r k ↔ IsYesInstance H₁ r k := by
    refine ⟨isYesInstance_of_edgeEquiv rfl φH (fun e x y ↦ ?_),
      isYesInstance_of_edgeEquiv rfl φH.symm (fun e x y ↦ ?_)⟩
    · cases hce : e.1 with
      | none =>
        simp [φH, hce, H₁, H₂, G']
      | some e₀ =>
        have he01 : e₀ ≠ e₁ := hsome_ne1 e₀ (hce ▸ e.2)
        simp [φH, hce, he01, H₁, H₂, G']
    · simp only [φH, Equiv.coe_fn_symm_mk]
      split_ifs with he1
      · simp [he1, H₁, H₂, G']
      · simp [he1, H₁, H₂, G']
  let φG : E(G') ≃ E(G) :=
    { toFun := fun e ↦ ⟨mapOptEdge e₁ e.1, by
        obtain ⟨e₀, he₀, hce⟩ := (hmemG' e.1).mp e.2
        simp [hce, he₀]⟩
      invFun := fun e ↦ ⟨some e.1, (hmemG' (some e.1)).mpr ⟨e.1, e.2, rfl⟩⟩
      left_inv := fun e ↦ by
        ext
        obtain ⟨e₀, _, hce⟩ := (hmemG' e.1).mp e.2
        simp [hce]
      right_inv := fun _ ↦ rfl }
  have hG_iff : IsYesInstance G' r k ↔ IsYesInstance G r k := by
    refine ⟨isYesInstance_of_edgeEquiv rfl φG (fun e x y ↦ ?_),
      isYesInstance_of_edgeEquiv rfl φG.symm (fun e x y ↦ ?_)⟩
    · obtain ⟨e₀, _, hce⟩ := (hmemG' e.1).mp e.2
      change G.IsLink (mapOptEdge e₁ e.1) x y ↔ G'.IsLink e.1 x y
      rw [hce]
      rfl
    · rfl
  exact hH_iff.symm.trans (hsafe.trans hG_iff)

/-- Whenever `(G, r, k)` has `0 ≤ k` and `¬ IsReduced G r k`, one application of Reduction
Rules 1–5 yields a strictly smaller finite instance `(G', r, k')` with `k' ≤ k` and equivalent
solution existence. -/
public theorem exists_reductionStep [Finite V(G)] [Finite E(G)]
    (hnot : ¬ IsReduced G r k) (hk : 0 ≤ k) :
    ∃ G' : Graph α β, ∃ k' : ℤ,
      Finite V(G') ∧ Finite E(G') ∧ k' ≤ k ∧ V(G').ncard ≤ V(G).ncard ∧
      Prod.Lex (· < ·) (· < ·) (V(G').ncard, E(G').ncard) (V(G).ncard, E(G).ncard) ∧
      (IsYesInstance G' r k' ↔ IsYesInstance G r k) := by
  by_cases h1 : ∀ C : G.ConnectedComponent, ¬ IsRPseudoforest r C.1
  · by_cases h2 : ∀ v ∈ V(G), (G.loopSet v).ncard ≤ r
    · by_cases h3 : ∀ u ∈ V(G), ∀ v ∈ V(G), G.edgeMultiplicity u v ≤ r + 2
      · by_cases h4 : ∀ v ∈ V(G), 2 ≤ G.degree v
        · by_cases h5 : ∀ v ∈ V(G), G.degree v = 2 → (G.loopSet v).Nonempty
          · exact False.elim (hnot ⟨h1, h2, h3, h4, h5, hk⟩)
          · push Not at h5
            obtain ⟨v, hv, hdeg2, hloop_empty⟩ := h5
            obtain ⟨u, w, e₁, e₂, he₁₂, hinc, h₁, h₂⟩ :=
              exists_degree_two_neighbors hloop_empty hdeg2
            have hVlt : V(bypassVertex G v u w e₁).ncard < V(G).ncard := by
              rw [vertexSet_bypassVertex]
              have hsub : V(G) \ {v} ⊂ V(G) := ⟨Set.sdiff_subset, fun h ↦ (h hv).2 rfl⟩
              exact Set.ncard_lt_ncard hsub (Set.toFinite V(G))
            exact ⟨bypassVertex G v u w e₁, k,
              finite_vertexSet_bypassVertex G v u w e₁,
              finite_edgeSet_bypassVertex G v u w e₁,
              le_rfl, hVlt.le, Prod.Lex.left _ _ hVlt,
              bypassVertex_reuse_safe hv hloop_empty he₁₂ hinc h₁ h₂ k⟩
        · push Not at h4
          obtain ⟨v, hv, hdeg⟩ := h4
          have hdeg1 : G.degree v ≤ 1 := by omega
          have hVlt : V(G.deleteVerts {v}).ncard < V(G).ncard := by
            rw [Graph.vertexSet_deleteVerts]
            have hsub : V(G) \ {v} ⊂ V(G) := ⟨Set.sdiff_subset, fun h ↦ (h hv).2 rfl⟩
            exact Set.ncard_lt_ncard hsub (Set.toFinite V(G))
          exact ⟨G.deleteVerts {v}, k,
            by rw [Graph.vertexSet_deleteVerts]; infer_instance,
            (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono,
            le_rfl, hVlt.le, Prod.Lex.left _ _ hVlt,
            reductionRule4_safe hv hdeg1 k⟩
      · push Not at h3
        obtain ⟨u, _, v, _, hmult⟩ := h3
        obtain ⟨D, hD, hcard⟩ := exists_reduceMultiplicity_subset hmult
        have hVeq : V(G.deleteEdges D).ncard = V(G).ncard := by
          rw [Graph.vertexSet_deleteEdges]
        have hElt : E(G.deleteEdges D).ncard < E(G).ncard := by
          have hDne : (E(G) ∩ D).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            have hdisj : Disjoint (G.linkEdgeSet u v) D := by
              rw [Set.disjoint_left]
              intro e heL heD
              have heG : e ∈ E(G) := ((G.mem_linkEdgeSet_iff u v e).mp heL).edge_mem
              have hmem : e ∈ E(G) ∩ D := ⟨heG, heD⟩
              rw [hempty] at hmem
              exact hmem
            rw [hdisj.sdiff_eq_left, ← Graph.edgeMultiplicity_def] at hcard
            omega
          obtain ⟨e₀, he₀G, he₀D⟩ := hDne
          have hsub : E(G) \ D ⊂ E(G) :=
            ⟨Set.sdiff_subset, fun h ↦ (h he₀G).2 he₀D⟩
          rw [Graph.edgeSet_deleteEdges]
          exact Set.ncard_lt_ncard hsub (Set.toFinite E(G))
        refine ⟨G.deleteEdges D, k,
          by rw [Graph.vertexSet_deleteEdges]; infer_instance,
          (Set.toFinite E(G)).subset Graph.deleteEdges_le.edgeSet_mono,
          le_rfl, hVeq.le, ?_,
          reductionRule3_safe hD hcard k⟩
        rw [hVeq]
        exact Prod.Lex.right _ hElt
    · push Not at h2
      obtain ⟨v, hv, hloop⟩ := h2
      have hVlt : V(G.deleteVerts {v}).ncard < V(G).ncard := by
        rw [Graph.vertexSet_deleteVerts]
        have hsub : V(G) \ {v} ⊂ V(G) := ⟨Set.sdiff_subset, fun h ↦ (h hv).2 rfl⟩
        exact Set.ncard_lt_ncard hsub (Set.toFinite V(G))
      exact ⟨G.deleteVerts {v}, k - 1,
        by rw [Graph.vertexSet_deleteVerts]; infer_instance,
        (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono,
        by omega, hVlt.le, Prod.Lex.left _ _ hVlt,
        reductionRule2_safe hv hloop k⟩
  · push Not at h1
    obtain ⟨C, hC⟩ := h1
    have hVlt : V(G.deleteVerts V(C.1)).ncard < V(G).ncard := by
      rw [Graph.vertexSet_deleteVerts]
      obtain ⟨v, hv⟩ := C.property.nonempty
      have hsub : V(G) \ V(C.1) ⊂ V(G) :=
        ⟨Set.sdiff_subset, fun h ↦ (h (C.property.le.vertexSet_mono hv)).2 hv⟩
      exact Set.ncard_lt_ncard hsub (Set.toFinite V(G))
    exact ⟨G.deleteVerts V(C.1), k,
      by rw [Graph.vertexSet_deleteVerts]; infer_instance,
      (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono,
      le_rfl, hVlt.le, Prod.Lex.left _ _ hVlt,
      reductionRule1_safe C hC k⟩

private noncomputable def reduceInstanceAux {α : Type u} {β : Type v} (r : ℕ) :
    ∀ p : ℕ × ℕ, ∀ (G : Graph α β), ℤ →
      Finite V(G) → Finite E(G) → (V(G).ncard, E(G).ncard) = p →
      Option (Graph α β × ℤ) :=
  WellFounded.fix (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
    fun _ ih G k _ _ hp ↦ by
      classical
      exact if hk : k < 0 then none
      else if _ : IsReduced G r k then some (G, k)
      else
        let hstep := exists_reductionStep (G := G) (r := r) (k := k) ‹_› (not_lt.mp hk)
        let G' := hstep.choose
        let k' := hstep.choose_spec.choose
        let hspec := hstep.choose_spec.choose_spec
        ih (V(G').ncard, E(G').ncard) (hp ▸ hspec.2.2.2.2.1)
          G' k' hspec.1 hspec.2.1 rfl

/-- Exhaustively applies Reduction Rules 1–6 to `(G, r, k)`, returning `none` if `k` drops below
`0` (Reduction Rule 6) and `some (G', k')` with `(G', r, k')` reduced otherwise. -/
public noncomputable def reduceInstance (G : Graph α β) (r : ℕ) (k : ℤ)
    [Finite V(G)] [Finite E(G)] : Option (Graph α β × ℤ) :=
  reduceInstanceAux r (V(G).ncard, E(G).ncard) G k ‹_› ‹_› rfl

private theorem reduceInstanceAux_spec {α : Type u} {β : Type v} (r : ℕ) :
    ∀ p : ℕ × ℕ, ∀ (G : Graph α β) (k : ℤ)
      (hV : Finite V(G)) (hE : Finite E(G)) (hp : (V(G).ncard, E(G).ncard) = p),
      match reduceInstanceAux r p G k hV hE hp with
      | none => ¬ IsYesInstance G r k
      | some (G', k') =>
        Finite V(G') ∧ Finite E(G') ∧ IsReduced G' r k' ∧ k' ≤ k ∧
          V(G').ncard ≤ V(G).ncard ∧ (IsYesInstance G' r k' ↔ IsYesInstance G r k) :=
  fun p ↦ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction
    (C := fun p ↦ ∀ (G : Graph α β) (k : ℤ)
      (hV : Finite V(G)) (hE : Finite E(G)) (hp : (V(G).ncard, E(G).ncard) = p),
      match reduceInstanceAux r p G k hV hE hp with
      | none => ¬ IsYesInstance G r k
      | some (G', k') =>
        Finite V(G') ∧ Finite E(G') ∧ IsReduced G' r k' ∧ k' ≤ k ∧
          V(G').ncard ≤ V(G).ncard ∧ (IsYesInstance G' r k' ↔ IsYesInstance G r k))
    p fun p ih G k hV hE hp ↦ by
      rw [reduceInstanceAux, WellFounded.fix_eq]
      split_ifs with hk hred
      · exact not_isYesInstance_of_neg hk
      · exact ⟨hV, hE, hred, le_rfl, le_rfl, Iff.rfl⟩
      · dsimp only
        set hstep := exists_reductionStep hred (not_lt.mp hk)
        set G' := hstep.choose
        set k' := hstep.choose_spec.choose
        set hspec := hstep.choose_spec.choose_spec
        have hrec := ih (V(G').ncard, E(G').ncard) (hp ▸ hspec.2.2.2.2.1)
          G' k' hspec.1 hspec.2.1 rfl
        change match reduceInstanceAux r (V(G').ncard, E(G').ncard) G' k' hspec.1 hspec.2.1 rfl with
          | none => ¬ IsYesInstance G r k
          | some (G'', k'') =>
            Finite V(G'') ∧ Finite E(G'') ∧ IsReduced G'' r k'' ∧ k'' ≤ k ∧
              V(G'').ncard ≤ V(G).ncard ∧ (IsYesInstance G'' r k'' ↔ IsYesInstance G r k)
        cases hres : reduceInstanceAux r (V(G').ncard, E(G').ncard) G' k' hspec.1 hspec.2.1 rfl with
        | none =>
          rw [hres] at hrec
          exact fun h ↦ hrec (hspec.2.2.2.2.2.mpr h)
        | some gk =>
          rcases gk with ⟨G'', k''⟩
          rw [hres] at hrec
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1.trans hspec.2.2.1,
            hrec.2.2.2.2.1.trans hspec.2.2.2.1,
            hrec.2.2.2.2.2.trans hspec.2.2.2.2.2⟩

/-- Specification of `reduceInstance`: either Reduction Rule 6 terminates on a no-instance, or
the resulting `(G', k')` is reduced, has `k' ≤ k` and `V(G').ncard ≤ V(G).ncard`, and is
solution-equivalent to `(G, r, k)`. -/
public theorem reduceInstance_spec (G : Graph α β) (r : ℕ) (k : ℤ)
    [Finite V(G)] [Finite E(G)] :
    match reduceInstance G r k with
    | none => ¬ IsYesInstance G r k
    | some (G', k') =>
      Finite V(G') ∧ Finite E(G') ∧ IsReduced G' r k' ∧ k' ≤ k ∧
        V(G').ncard ≤ V(G).ncard ∧ (IsYesInstance G' r k' ↔ IsYesInstance G r k) :=
  reduceInstanceAux_spec r (V(G).ncard, E(G).ncard) G k ‹_› ‹_› rfl

/-- On an already reduced instance `(G, r, k)`, `reduceInstance` returns `some (G, k)`. -/
public theorem reduceInstance_of_isReduced (G : Graph α β) (r : ℕ) (k : ℤ)
    [Finite V(G)] [Finite E(G)] (hred : IsReduced G r k) :
    reduceInstance G r k = some (G, k) := by
  rw [reduceInstance, reduceInstanceAux, WellFounded.fix_eq]
  have hnot : ¬ k < 0 := not_lt.mpr hred.nonneg_k
  simp [hnot, hred]

/-- On an instance `(G, r, k)` with `k < 0`, `reduceInstance` returns `none`. -/
public theorem reduceInstance_of_neg (G : Graph α β) (r : ℕ) (k : ℤ)
    [Finite V(G)] [Finite E(G)] (hk : k < 0) :
    reduceInstance G r k = none := by
  rw [reduceInstance, reduceInstanceAux, WellFounded.fix_eq]
  simp [hk]

end ReductionClosure

section SmallInstanceSearch

variable {α β : Type*}

/-- Exact bounded-size decision procedure for `r`-Pseudoforest Deletion via subset search
(Step 3 of Algorithm 1 when `|V(G')| ≤ thresh`). -/
public noncomputable def decideSmallInstance (G : Graph α β) (r k : ℕ) [Finite V(G)] : Bool := by
  classical
  exact decide (∃ X ∈ (Set.toFinite V(G)).toFinset.powerset,
    X.card ≤ k ∧ IsRPseudoforest r (G.deleteVerts (X : Set α)))

/-- `decideSmallInstance G r k = true` if and only if `(G, r, k)` is a yes-instance. -/
public theorem decideSmallInstance_iff (G : Graph α β) (r k : ℕ) [Finite V(G)] :
    decideSmallInstance G r k = true ↔ IsYesInstance G r (k : ℤ) := by
  classical
  simp only [decideSmallInstance, decide_eq_true_eq, Finset.mem_powerset]
  constructor
  · rintro ⟨X, hXV, hcard, hdel⟩
    have hsub : (X : Set α) ⊆ V(G) := fun x hx ↦
      (Set.Finite.mem_toFinset _).mp (hXV hx)
    have hcardZ : ((X : Set α).ncard : ℤ) ≤ (k : ℤ) := by
      rw [Set.ncard_coe_finset]
      exact_mod_cast hcard
    exact isYesInstance_of_deletionSet
      (isRPseudoforestDeletionSet_mk hsub X.finite_toSet hcardZ hdel)
  · rintro ⟨X, hX⟩
    refine ⟨hX.finite.toFinset, fun x hx ↦ ?_, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset] at hx ⊢
      exact hX.vertexSet_subset hx
    · have hcardZ := hX.ncard_le
      rw [← Set.ncard_eq_toFinset_card X hX.finite]
      omega
    · simpa only [Set.Finite.coe_toFinset] using hX.isRPseudoforest

end SmallInstanceSearch

end Papers.arxiv_2011_12500
