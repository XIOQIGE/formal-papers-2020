module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.OrbitStructural

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration of Orbit Forests and Orbit Pseudoforests (`thm:jk`)

This module formalizes Sections 5.3 and 5.4 of *Testing Correlation of Unlabeled Random Graphs*
(Wu, Xu, Yu, `arXiv:2008.10097v4`), proving Lemma `lmm:counting_pseudoforests` and the
generating-function upper bounds for orbit forests (`eq:jk-forest`) and orbit pseudoforests
(**Theorem `thm:jk`**, `eq:jk`):

1. **Rooted multigraph pseudoforest count (Lemma `lmm:counting_pseudoforests`,
   `eq:rooted-pseudoforest`)**: `natCard_rootedMultiPseudoforest_le` (`≤ n.choose a * (2 * n) ^ a`),
   proved by deleting one cycle edge per unicyclic component to injectively encode `(μ, R)` into a
   rooted simple forest `(F, R ∪ R_cyc)` plus an unordered endpoint map `R_cyc → U`.
2. **Orbit forest generating function (Section 5.3, `alg:f`, `eq:jk-forest`)**:
   `sum_orbitForests_ncard_le` and `sum_orbitForests_le`.
3. **Orbit pseudoforest generating function (Section 5.4, `alg:pf`, Theorem `thm:jk`, `eq:jk`)**:
   `sum_orbitPseudoforests_ncard_le` and `sum_orbitPseudoforests_le`.

## Main declarations

- `natCard_rootedMultiPseudoforest_le`.
- `sum_orbitForests_ncard_le`, `sum_orbitForests_le`.
- `sum_orbitPseudoforests_ncard_le`, `sum_orbitPseudoforests_le`.

## Source correspondence

Source file: `main.tex`:
- ,  (lines 7298–7326):
  `natCard_rootedMultiPseudoforest_le` (building on `IsRootedForest` and `natCard_rootedForest_le`
  in `OrbitClassification` and `IsRootedMultiPseudoforest` in `OrbitBackbone`).
- ,  (lines 6048, 6437–6442):
  `sum_orbitForests_ncard_le`, `sum_orbitForests_le`.
- , ,  (lines 4950–4970, 7432–7442):
  `sum_orbitPseudoforests_ncard_le`, `sum_orbitPseudoforests_le`.

## Formalization notes

- In `main.tex` line 7437 (`arXiv:2008.10097v4`), the inline proof
  expression prints `2 t a_t + t b_t + 2 t d_t + 4 t d_t` for `2 t a_t + t b_t + 2 t c_t + 4 t d_t`
  (immediately written as `2 t c_t` in the displayed multinomial sum at lines 7438–7442).
-/

public section

open Equiv Equiv.Perm SimpleGraph
open scoped Finset BigOperators Nat

namespace Papers.arxiv_2008_10097

open scoped Papers.arxiv_2008_10097

/-! ### 1. Counting Rooted Multigraph Pseudoforests (`lmm:counting_pseudoforests`) -/

section RootedMultiPseudoforests

/-- **Lemma `lmm:counting_pseudoforests` (`eq:rooted-pseudoforest`)**: on a finite vertex type `U`,
the number of `a`-edge rooted multigraph pseudoforests `(μ, R)` is at most
`(Fintype.card U).choose a * (2 * Fintype.card U) ^ a`. -/
theorem natCard_rootedMultiPseudoforest_le {U : Type*} [Fintype U] (a : ℕ) :
    Nat.card {μR : (Sym2 U → ℕ) × Finset U //
      IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e : Sym2 U, μR.1 e) = a} ≤
      (Fintype.card U).choose a * (2 * Fintype.card U) ^ a := by
  classical
  set n := Fintype.card U
  let Target := {p : (m : {m : ℕ // m ∈ Finset.range (a + 1)}) ×
      {FR : SimpleGraph U × Finset U // IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a - m.1} ×
      Finset U // p.2.2 ∈ p.2.1.1.2.powersetCard p.1.1}
  let FullTarget := (t : Target) × (t.1.2.2 → U)
  let decode : FullTarget → (Sym2 U → ℕ) × Finset U := fun ⟨⟨⟨m, FR, R_cyc⟩, _⟩, w⟩ ↦
    (fun e ↦ (if e ∈ FR.1.1.edgeSet then 1 else 0) +
      (R_cyc.attach.filter (fun r ↦ s(r.1, w r) = e)).card,
      FR.1.2 \ R_cyc)
  have hex_enc : ∀ x : {μR : (Sym2 U → ℕ) × Finset U //
      IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e : Sym2 U, μR.1 e) = a},
      ∃ y : FullTarget, decode y = x.1 := by
    rintro ⟨⟨μ, R⟩, hμR, ha_sum⟩
    dsimp only at hμR ha_sum ⊢
    obtain ⟨hμ_mpf, hμ_roots⟩ := isRootedMultiPseudoforest_iff.mp hμR
    let Uni : Finset (suppGraph μ).ConnectedComponent :=
      Finset.univ.filter (fun C ↦ compMultiEdgeCount μ C = C.supp.ncard)
    set m := Uni.card
    have hm_le : m ≤ a := by
      have h1 : m ≤ ∑ C ∈ Uni, compMultiEdgeCount μ C := by
        calc Uni.card = ∑ _ ∈ Uni, 1 := by simp
          _ ≤ ∑ C ∈ Uni, compMultiEdgeCount μ C := Finset.sum_le_sum fun C hC ↦ by
              rw [(Finset.mem_filter.mp hC).2]
              exact C.nonempty_supp.ncard_pos (Set.toFinite _)
      have h2 : ∑ C ∈ Uni, compMultiEdgeCount μ C ≤
          ∑ C : (suppGraph μ).ConnectedComponent, compMultiEdgeCount μ C :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [sum_compMultiEdgeCount_eq, ha_sum] at h2
      omega
    have hpick := fun C : Uni ↦ exists_unicyclic_comp_edge hμ_mpf C.1 (Finset.mem_filter.mp C.2).2
    let rOf : Uni → U := fun C ↦ (hpick C).choose
    let wOf : Uni → U := fun C ↦ (hpick C).choose_spec.choose
    let eOf : Uni → Sym2 U := fun C ↦ s(rOf C, wOf C)
    have hrC : ∀ C : Uni, rOf C ∈ C.1.supp := fun C ↦ (hpick C).choose_spec.choose_spec.1
    have hwC : ∀ C : Uni, wOf C ∈ C.1.supp := fun C ↦ (hpick C).choose_spec.choose_spec.2.1
    have hr_inj : Function.Injective rOf := fun C₁ C₂ heq ↦ Subtype.ext <| by
      have h1 := hrC C₁; have h2 := heq ▸ hrC C₂
      exact h1.symm.trans h2
    have he_inj : Function.Injective eOf := fun C₁ C₂ heq ↦ Subtype.ext <| by
      have hm1 : rOf C₁ ∈ eOf C₂ := heq ▸ Sym2.mem_mk_left _ _
      rw [Sym2.mem_iff] at hm1
      rcases hm1 with h | h
      · exact (hrC C₁).symm.trans (h ▸ hrC C₂)
      · exact (hrC C₁).symm.trans (h ▸ hwC C₂)
    let μ_F : Sym2 U → ℕ := fun e ↦
      if ∃ C : Uni, eOf C = e then μ e - 1 else μ e
    let F : SimpleGraph U := suppGraph μ_F
    let R_cyc : Finset U := Finset.univ.image rOf
    let R_all : Finset U := R ∪ R_cyc
    have hdisj_RR : Disjoint R R_cyc := Finset.disjoint_left.mpr fun u huR huC ↦ by
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp huC
      have h0 : (C.1.supp ∩ (R : Set U)).ncard = 0 := by
        rw [hμ_roots C.1, (Finset.mem_filter.mp C.2).2, Nat.sub_self]
      have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      exact Set.notMem_empty (rOf C) (hemp ▸ ⟨hrC C, huR⟩)
    have hμF_on_comp : ∀ (C : (suppGraph μ).ConnectedComponent) (e : Sym2 U),
        (∀ u ∈ e, u ∈ C.supp) →
        μ_F e = if hC : C ∈ Uni then
          (if e = eOf ⟨C, hC⟩ then μ e - 1 else μ e) else μ e := by
      intro C e he_supp
      dsimp only [μ_F]
      by_cases hC : C ∈ Uni
      · simp only [hC, ↓reduceDIte]
        by_cases heq : e = eOf ⟨C, hC⟩
        · simp [heq]
        · have hnex : ¬ ∃ C' : Uni, eOf C' = e := by
            rintro ⟨C', rfl⟩
            have hr_in : rOf C' ∈ C.supp := he_supp _ (Sym2.mem_mk_left _ _)
            have hCC' : C' = ⟨C, hC⟩ := Subtype.ext ((hrC C').symm.trans hr_in)
            exact heq (congrArg eOf hCC')
          simp [heq, hnex]
      · simp only [hC, ↓reduceDIte]
        have hnex : ¬ ∃ C' : Uni, eOf C' = e := by
          rintro ⟨C', rfl⟩
          have hr_in : rOf C' ∈ C.supp := he_supp _ (Sym2.mem_mk_left _ _)
          have hCC' : C'.1 = C := (hrC C').symm.trans hr_in
          exact hC (hCC' ▸ C'.2)
        simp [hnex]
    have hF_le : F ≤ suppGraph μ := fun u v h ↦ by
      obtain ⟨hne, hpos⟩ := (suppGraph_adj μ_F u v).mp h
      exact (suppGraph_adj μ u v).mpr ⟨hne, by
        dsimp only [μ_F] at hpos; split_ifs at hpos <;> omega⟩
    have hcomp_tree : ∀ C : (suppGraph μ).ConnectedComponent, (F.induce C.supp).IsTree ∧
        ∀ e : Sym2 U, (∀ u ∈ e, u ∈ C.supp) →
          μ_F e = if e ∈ F.edgeSet then 1 else 0 := by
      intro C
      set S_all := Finset.univ.filter (fun z : Sym2 U ↦ ∀ u ∈ z, u ∈ C.supp)
      have htree_and_sum : (F.induce C.supp).IsTree ∧ ∑ z ∈ S_all, μ_F z = C.supp.ncard - 1 := by
        by_cases hC : C ∈ Uni
        · set Cu : Uni := ⟨C, hC⟩
          have hsame_supp :
              (suppGraph (fun e ↦ if e = eOf Cu then μ e - 1 else μ e)).induce C.supp =
              F.induce C.supp := by
            ext ⟨u, hu⟩ ⟨v, hv⟩
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, suppGraph_adj, F]
            rw [hμF_on_comp C s(u, v) (fun w hw ↦ by
              rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)]
            simp [hC, Cu]
          have heCu_mem : eOf Cu ∈ S_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ by
            change w ∈ s(rOf Cu, wOf Cu) at hw; rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> [exact hrC Cu; exact hwC Cu]⟩
          have hsum_F : (∑ z ∈ S_all, μ_F z) + 1 = compMultiEdgeCount μ C := by
            have h1 := (Finset.add_sum_erase S_all μ_F heCu_mem).symm
            have h2 := (Finset.add_sum_erase S_all μ heCu_mem).symm
            rw [← compMultiEdgeCount_def] at h2
            have heq_er : ∑ z ∈ S_all.erase (eOf Cu), μ_F z = ∑ z ∈ S_all.erase (eOf Cu), μ z :=
              Finset.sum_congr rfl fun z hz ↦ by
                rw [hμF_on_comp C z (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2]
                simp [hC, Cu, (Finset.mem_erase.mp hz).1]
            have hCu_val : μ_F (eOf Cu) = μ (eOf Cu) - 1 := by
              rw [hμF_on_comp C (eOf Cu) (Finset.mem_filter.mp heCu_mem).2]; simp [hC, Cu]
            have hpos : 0 < μ (eOf Cu) := (hpick Cu).choose_spec.choose_spec.2.2.1
            omega
          rw [(Finset.mem_filter.mp hC).2] at hsum_F
          exact ⟨hsame_supp ▸ (hpick Cu).choose_spec.choose_spec.2.2.2, by omega⟩
        · have hlt : compMultiEdgeCount μ C < C.supp.ncard :=
            lt_of_le_of_ne (isMultiPseudoforest_iff.mp hμ_mpf C)
              (fun h ↦ hC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
          rw [← C.ncard_supp, Nat.card_coe_set_eq] at hconn
          have hle_m := comp_simpleEdges_le_multiEdgeCount μ C
          have hC_tree : C.toSimpleGraph.IsTree :=
            SimpleGraph.isTree_iff_connected_and_card.mpr ⟨C.connected_toSimpleGraph, by
              rw [Nat.card_coe_set_eq, ← C.ncard_supp]; omega⟩
          have hsame_supp : F.induce C.supp = C.toSimpleGraph := by
            ext ⟨u, hu⟩ ⟨v, hv⟩
            change F.Adj u v ↔ (suppGraph μ).Adj u v
            simp only [suppGraph_adj, F]
            rw [hμF_on_comp C s(u, v) (fun w hw ↦ by
              rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)]; simp [hC]
          have hsum_F : ∑ z ∈ S_all, μ_F z = compMultiEdgeCount μ C := by
            rw [compMultiEdgeCount_def]
            exact Finset.sum_congr rfl fun z hz ↦ by
              rw [hμF_on_comp C z (Finset.mem_filter.mp hz).2]; simp [hC]
          exact ⟨hsame_supp ▸ hC_tree, by omega⟩
      refine ⟨htree_and_sum.1, fun e he_supp ↦ mu_eq_ite_of_sum_eq_induce μ_F C.supp ?_ he_supp⟩
      change ∑ z ∈ S_all, μ_F z = (F.induce C.supp).edgeSet.ncard
      have hnc := htree_and_sum.1.ncard_edgeSet_add_one
      rw [Nat.card_coe_set_eq C.supp] at hnc
      have := htree_and_sum.2; omega
    have hreach_iff : ∀ u v : U, F.Reachable u v ↔ (suppGraph μ).Reachable u v := by
      intro u v
      refine ⟨fun h ↦ h.mono hF_le, fun h ↦ ?_⟩
      set C := (suppGraph μ).connectedComponentMk u
      have hu : u ∈ C.supp := rfl
      have hv : v ∈ C.supp := ConnectedComponent.sound h.symm
      obtain ⟨p⟩ := (hcomp_tree C).1.connected ⟨u, hu⟩ ⟨v, hv⟩
      exact (p.map (SimpleGraph.Embedding.induce C.supp).toHom).reachable
    have hF_acyc : F.IsAcyclic := by
      intro u c hc
      set C := (suppGraph μ).connectedComponentMk u
      have hsupp : ∀ w ∈ c.support, w ∈ C.supp := fun w hw ↦
        ConnectedComponent.sound ((hreach_iff u w).mp (c.takeUntil w hw).reachable).symm
      let emb := SimpleGraph.Embedding.induce (G := F) C.supp
      have hc_ind : (c.induce C.supp hsupp).IsCycle := by
        rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective (f := emb.toHom) emb.injective,
          SimpleGraph.Walk.map_induce]
        exact hc
      exact (hcomp_tree C).1.isAcyclic (c.induce C.supp hsupp) hc_ind
    have hFR_root : IsRootedForest F R_all := by
      refine isRootedForest_iff.mpr ⟨hF_acyc, fun CF ↦ ?_⟩
      obtain ⟨u₀, hu₀⟩ := CF.nonempty_supp
      set C := (suppGraph μ).connectedComponentMk u₀
      have hsupp_eq : CF.supp = C.supp := by
        ext x
        have hu₀_eq : F.connectedComponentMk u₀ = CF := hu₀
        change F.connectedComponentMk x = CF ↔ (suppGraph μ).connectedComponentMk x = C
        rw [← hu₀_eq, ConnectedComponent.eq, ConnectedComponent.eq, hreach_iff]
      rw [hsupp_eq, Finset.coe_union, Set.inter_union_distrib_left]
      by_cases hC : C ∈ Uni
      · have h0 : (C.supp ∩ (R : Set U)).ncard = 0 := by
          rw [hμ_roots C, (Finset.mem_filter.mp hC).2, Nat.sub_self]
        have hemp : C.supp ∩ (R : Set U) = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
        have hsing : C.supp ∩ (R_cyc : Set U) = {rOf ⟨C, hC⟩} := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_coe, R_cyc, Finset.mem_image, Finset.mem_univ,
            true_and, Set.mem_singleton_iff]
          refine ⟨?_, fun hx ↦ hx ▸ ⟨hrC ⟨C, hC⟩, ⟨C, hC⟩, rfl⟩⟩
          rintro ⟨hxC, C', rfl⟩
          have hCC' : C' = ⟨C, hC⟩ := Subtype.ext ((hrC C').symm.trans hxC)
          rw [hCC']
        rw [hemp, Set.empty_union, hsing, Set.ncard_singleton]
      · have hlt : compMultiEdgeCount μ C < C.supp.ncard :=
          lt_of_le_of_ne (isMultiPseudoforest_iff.mp hμ_mpf C)
            (fun h ↦ hC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
        rw [← C.ncard_supp, Nat.card_coe_set_eq] at hconn
        have hle_m := comp_simpleEdges_le_multiEdgeCount μ C
        have h1 : (C.supp ∩ (R : Set U)).ncard = 1 := by
          rw [hμ_roots C]; omega
        have hemp : C.supp ∩ (R_cyc : Set U) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_coe, R_cyc, Finset.mem_image, Finset.mem_univ,
            true_and, Set.mem_empty_iff_false, iff_false, not_and]
          rintro hxC ⟨C', rfl⟩
          have hCC' : C'.1 = C := (hrC C').symm.trans hxC
          exact hC (hCC' ▸ C'.2)
        rw [hemp, Set.union_empty, h1]
    have hμF_ind : ∀ e : Sym2 U, μ_F e = if e ∈ F.edgeSet then 1 else 0 := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        by_cases hsame : (suppGraph μ).connectedComponentMk u =
            (suppGraph μ).connectedComponentMk v
        · set C := (suppGraph μ).connectedComponentMk u
          exact (hcomp_tree C).2 s(u, v) (fun w hw ↦ by
            rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> [rfl; exact hsame.symm])
        · have hμ0 : μ s(u, v) = 0 := by
            by_contra hne0
            have huv : u ≠ v := fun h ↦ hsame (h ▸ rfl)
            have hadj_uv : (suppGraph μ).Adj u v :=
              (suppGraph_adj μ u v).mpr ⟨huv, Nat.pos_of_ne_zero hne0⟩
            exact hsame (ConnectedComponent.sound hadj_uv.reachable)
          have hμF0 : μ_F s(u, v) = 0 := by dsimp [μ_F]; split_ifs <;> simp [hμ0]
          have hnotF : s(u, v) ∉ F.edgeSet := fun h ↦ by
            have hadj_uv : (suppGraph μ).Adj u v := hF_le h
            exact hsame (ConnectedComponent.sound hadj_uv.reachable)
          simp [hμF0, hnotF]
    have hF_edges : F.edgeSet.ncard = a - m := by
      have h1 : F.edgeSet.ncard = ∑ e : Sym2 U, μ_F e := by
        simp only [hμF_ind]
        rw [Finset.sum_boole, Nat.cast_id]
        have hset : (Finset.univ.filter (fun e : Sym2 U ↦ e ∈ F.edgeSet) : Set (Sym2 U)) =
            F.edgeSet := by ext e; simp
        rw [← Set.ncard_coe_finset, hset]
      have h2 : (∑ e : Sym2 U, μ_F e) + m = ∑ e : Sym2 U, μ e := by
        set E_del := Finset.univ.image eOf
        have hE_card : E_del.card = m := by
          rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_coe]
        rw [← hE_card, Finset.card_eq_sum_ones]
        have hadd : (∑ e : Sym2 U, μ_F e) + ∑ e ∈ E_del, 1 =
            (∑ e ∈ Finset.univ \ E_del, μ_F e) + ∑ e ∈ E_del, (μ_F e + 1) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ E_del) (f := μ_F), add_assoc,
            Finset.sum_add_distrib]
        rw [hadd]
        have hs1 : ∑ e ∈ Finset.univ \ E_del, μ_F e = ∑ e ∈ Finset.univ \ E_del, μ e :=
          Finset.sum_congr rfl fun e he ↦ by
            have hne : ¬ ∃ C : Uni, eOf C = e := fun ⟨C, h⟩ ↦
              (Finset.mem_sdiff.mp he).2 (Finset.mem_image.mpr ⟨C, Finset.mem_univ _, h⟩)
            dsimp [μ_F]; simp [hne]
        have hs2 : ∑ e ∈ E_del, (μ_F e + 1) = ∑ e ∈ E_del, μ e :=
          Finset.sum_congr rfl fun e he ↦ by
            obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp he
            have hex : ∃ C' : Uni, eOf C' = eOf C := ⟨C, rfl⟩
            have hpos : 0 < μ (eOf C) := (hpick C).choose_spec.choose_spec.2.2.1
            dsimp [μ_F]; simp only [hex, ↓reduceIte]; omega
        rw [hs1, hs2, Finset.sum_sdiff (Finset.subset_univ E_del)]
      rw [ha_sum] at h2
      omega
    have hR_cyc_card : R_cyc.card = m := by
      rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_coe]
    have hR_cyc_mem : R_cyc ∈ R_all.powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, hR_cyc_card⟩
    let rEquiv : Uni ≃ R_cyc := Equiv.ofBijective
      (fun C ↦ ⟨rOf C, Finset.mem_image_of_mem rOf (Finset.mem_univ C)⟩)
      ⟨fun C₁ C₂ h ↦ hr_inj (congrArg Subtype.val h),
        fun ⟨r, hr⟩ ↦ by obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hr; exact ⟨C, rfl⟩⟩
    let w : R_cyc → U := fun r ↦ wOf (rEquiv.symm r)
    refine ⟨⟨⟨⟨⟨m, Finset.mem_range.mpr (by omega)⟩, ⟨(F, R_all), hFR_root, hF_edges⟩, R_cyc⟩,
      hR_cyc_mem⟩, w⟩, Prod.ext (funext fun e ↦ ?_) ?_⟩
    · dsimp only [decode]
      rw [← hμF_ind e]
      have hcard_filt : (R_cyc.attach.filter (fun r ↦ s(r.1, w r) = e)).card =
          if ∃ C : Uni, eOf C = e then 1 else 0 := by
        by_cases hex : ∃ C : Uni, eOf C = e
        · obtain ⟨C, rfl⟩ := hex
          simp only [exists_apply_eq_apply, ↓reduceIte]
          refine Finset.card_eq_one.mpr ⟨rEquiv C, ?_⟩
          ext r
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
          constructor
          · intro heq
            have hC_eq : rEquiv.symm r = C := he_inj (by
              change s(rOf (rEquiv.symm r), wOf (rEquiv.symm r)) = eOf C
              have hr_val : rOf (rEquiv.symm r) = r.1 :=
                congrArg Subtype.val (rEquiv.apply_symm_apply r)
              rw [hr_val]; exact heq)
            exact rEquiv.symm_apply_eq.mp hC_eq
          · rintro rfl
            change s((rEquiv C).1, wOf (rEquiv.symm (rEquiv C))) = s(rOf C, wOf C)
            rw [rEquiv.symm_apply_apply]; rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ heq ↦ hex ?_)
          refine ⟨rEquiv.symm r, ?_⟩
          change s(rOf (rEquiv.symm r), wOf (rEquiv.symm r)) = e
          have hr_val : rOf (rEquiv.symm r) = r.1 :=
            congrArg Subtype.val (rEquiv.apply_symm_apply r)
          rw [hr_val]; exact heq
      rw [hcard_filt]
      dsimp only [μ_F]
      split_ifs with hex
      · obtain ⟨C, rfl⟩ := hex
        have hpos : 0 < μ (eOf C) := (hpick C).choose_spec.choose_spec.2.2.1
        omega
      · omega
    · dsimp only [decode, R_all]
      exact Finset.union_sdiff_cancel_right hdisj_RR
  let enc : {μR : (Sym2 U → ℕ) × Finset U //
      IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e : Sym2 U, μR.1 e) = a} → FullTarget :=
    fun x ↦ (hex_enc x).choose
  have hinj : Function.Injective enc := fun x₁ x₂ h ↦ Subtype.ext <| by
    have h1 := (hex_enc x₁).choose_spec
    have h2 := (hex_enc x₂).choose_spec
    exact h1.symm.trans ((congrArg decode h).trans h2)
  have hle_full : Nat.card {μR : (Sym2 U → ℕ) × Finset U //
      IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e : Sym2 U, μR.1 e) = a} ≤
      Nat.card FullTarget :=
    Nat.card_le_card_of_injective enc hinj
  refine hle_full.trans ?_
  rw [Nat.card_sigma]
  have hTarget_sum : (∑ t : Target, Nat.card (t.1.2.2 → U)) =
      ∑ m ∈ Finset.range (a + 1),
        ∑ FR : {FR : SimpleGraph U × Finset U //
            IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a - m},
          (FR.1.2.card.choose m) * n ^ m := by
    let eT : Target ≃ (m : {m : ℕ // m ∈ Finset.range (a + 1)}) ×
        (FR : {FR : SimpleGraph U × Finset U //
          IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a - m.1}) ×
        {R_cyc : Finset U // R_cyc ∈ FR.1.2.powersetCard m.1} :=
      { toFun := fun ⟨⟨m, FR, R_cyc⟩, hmem⟩ ↦ ⟨m, FR, ⟨R_cyc, hmem⟩⟩
        invFun := fun ⟨m, FR, ⟨R_cyc, hmem⟩⟩ ↦ ⟨⟨m, FR, R_cyc⟩, hmem⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl }
    have hcard_fun : ∀ x : Target, Nat.card (x.1.2.2 → U) = n ^ x.1.1.1 := fun x ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
        (Finset.mem_powersetCard.mp x.2).2]
    rw [Finset.sum_congr rfl fun x _ ↦ hcard_fun x,
      Fintype.sum_equiv eT _ (fun x ↦ n ^ x.1.1) (fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl), Fintype.sum_sigma]
    have hinner : ∀ m : {m : ℕ // m ∈ Finset.range (a + 1)},
        (∑ y : (FR : {FR : SimpleGraph U × Finset U //
            IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a - m.1}) ×
          {R_cyc : Finset U // R_cyc ∈ FR.1.2.powersetCard m.1}, n ^ m.1) =
        ∑ FR : {FR : SimpleGraph U × Finset U //
            IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a - m.1},
          (FR.1.2.card.choose m.1) * n ^ m.1 := fun m ↦ by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun FR _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
        smul_eq_mul]
    rw [Finset.sum_congr rfl fun m _ ↦ hinner m, Finset.univ_eq_attach,
      Finset.sum_attach (Finset.range (a + 1)) (fun m ↦
        ∑ FR : {FR : SimpleGraph U × Finset U //
            IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a - m},
          (FR.1.2.card.choose m) * n ^ m)]
  rw [hTarget_sum]
  calc ∑ m ∈ Finset.range (a + 1),
        ∑ FR : {FR : SimpleGraph U × Finset U //
            IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a - m},
          (FR.1.2.card.choose m) * n ^ m
      ≤ ∑ m ∈ Finset.range (a + 1),
          (n.choose (a - m) * n ^ (a - m)) * ((n - (a - m)).choose m * n ^ m) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hFR_R : ∀ FR : {FR : SimpleGraph U × Finset U //
            IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a - m},
            FR.1.2.card = n - (a - m) := fun ⟨⟨F, R⟩, hFR, ha_eq⟩ ↦ by
          dsimp only at hFR ha_eq ⊢
          have hs := hFR.edgeSet_ncard_add_card_roots
          rw [Nat.card_eq_fintype_card, ha_eq] at hs; omega
        rw [Finset.sum_congr rfl fun FR _ ↦ by rw [hFR_R FR], Finset.sum_const,
          Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (natCard_rootedForest_le (a - m))
    _ = ∑ m ∈ Finset.range (a + 1), n.choose a * a.choose m * n ^ a := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hcm : n.choose (a - m) * (n - (a - m)).choose m = n.choose a * a.choose m := by
          have h := Nat.choose_mul (n := n) (k := a) (s := a - m) (by omega)
          rw [show a - (a - m) = m by omega, Nat.choose_symm (by omega : m ≤ a)] at h
          exact h.symm
        have hpow : n ^ (a - m) * n ^ m = n ^ a := by
          rw [← pow_add, show a - m + m = a by omega]
        calc (n.choose (a - m) * n ^ (a - m)) * ((n - (a - m)).choose m * n ^ m)
            = (n.choose (a - m) * (n - (a - m)).choose m) * (n ^ (a - m) * n ^ m) := by ring
          _ = n.choose a * a.choose m * n ^ a := by rw [hcm, hpow]
    _ = n.choose a * (2 * n) ^ a := by
        have hpull : ∑ m ∈ Finset.range (a + 1), n.choose a * a.choose m * n ^ a =
            n.choose a * n ^ a * ∑ m ∈ Finset.range (a + 1), a.choose m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hpull, Nat.sum_range_choose, mul_pow]
        ring

end RootedMultiPseudoforests

/-! ### 3. Orbit Forest & Orbit Pseudoforest Generating Functions (`eq:jk-forest`, `thm:jk`) -/

section OrbitGeneratingFunctions

private lemma natCard_sigma_le {α : Type*} {β : α → Type*} [Finite α] [∀ x, Finite (β x)]
    {K : ℕ} (h : ∀ x : α, Nat.card (β x) ≤ K) :
    Nat.card ((x : α) × β x) ≤ Nat.card α * K := by
  have _ := Fintype.ofFinite α
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  calc ∑ x : α, Nat.card (β x) ≤ ∑ _ : α, K := Finset.sum_le_sum fun x _ ↦ h x
    _ = Fintype.card α * K := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc n.choose (r + 1) ≤ n.choose (r + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = n.choose r * (n - r) := Nat.choose_succ_right_eq n r
      _ ≤ n ^ r * n := Nat.mul_le_mul ih (Nat.sub_le n r)
      _ = n ^ (r + 1) := (pow_succ n r).symm

private lemma choose_three_eq_multinomial {n : ℕ} {f : Fin 4 → ℕ}
    (hf : ∑ i : Fin 4, f i = n) :
    n.choose (f 0) * (n - f 0).choose (f 1) * (n - f 0 - f 1).choose (f 2) =
      Nat.multinomial (Finset.univ : Finset (Fin 4)) f := by
  rw [Fin.sum_univ_four] at hf
  apply Nat.mul_left_cancel (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (f i))
  rw [Nat.multinomial_spec, Fin.sum_univ_four, hf, Fin.prod_univ_four]
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : f 0 ≤ n)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : f 1 ≤ n - f 0)
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : f 2 ≤ n - f 0 - f 1)
  rw [show n - f 0 - f 1 - f 2 = f 3 by omega] at h3
  calc (f 0)! * (f 1)! * (f 2)! * (f 3)! *
        (n.choose (f 0) * (n - f 0).choose (f 1) * (n - f 0 - f 1).choose (f 2))
      = n.choose (f 0) * (f 0)! * ((n - f 0).choose (f 1) * (f 1)! *
          ((n - f 0 - f 1).choose (f 2) * (f 2)! * (f 3)!)) := by ring
    _ = n.choose (f 0) * (f 0)! * ((n - f 0).choose (f 1) * (f 1)! * (n - f 0 - f 1)!) := by
          rw [h3]
    _ = n.choose (f 0) * (f 0)! * (n - f 0)! := by rw [h2]
    _ = n ! := h1

private lemma choose_four_eq_multinomial {n : ℕ} {f : Fin 5 → ℕ}
    (hf : ∑ i : Fin 5, f i = n) :
    n.choose (f 0) * (n - f 0).choose (f 1) * (n - f 0 - f 1).choose (f 2) *
        (n - f 0 - f 1 - f 2).choose (f 3) =
      Nat.multinomial (Finset.univ : Finset (Fin 5)) f := by
  rw [Fin.sum_univ_five] at hf
  apply Nat.mul_left_cancel (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (f i))
  rw [Nat.multinomial_spec, Fin.sum_univ_five, hf, Fin.prod_univ_five]
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : f 0 ≤ n)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : f 1 ≤ n - f 0)
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : f 2 ≤ n - f 0 - f 1)
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : f 3 ≤ n - f 0 - f 1 - f 2)
  rw [show n - f 0 - f 1 - f 2 - f 3 = f 4 by omega] at h4
  calc (f 0)! * (f 1)! * (f 2)! * (f 3)! * (f 4)! *
        (n.choose (f 0) * (n - f 0).choose (f 1) * (n - f 0 - f 1).choose (f 2) *
          (n - f 0 - f 1 - f 2).choose (f 3))
      = n.choose (f 0) * (f 0)! * ((n - f 0).choose (f 1) * (f 1)! *
          ((n - f 0 - f 1).choose (f 2) * (f 2)! *
            ((n - f 0 - f 1 - f 2).choose (f 3) * (f 3)! * (f 4)!))) := by ring
    _ = n.choose (f 0) * (f 0)! * ((n - f 0).choose (f 1) * (f 1)! *
          ((n - f 0 - f 1).choose (f 2) * (f 2)! * (n - f 0 - f 1 - f 2)!)) := by rw [h4]
    _ = n.choose (f 0) * (f 0)! * ((n - f 0).choose (f 1) * (f 1)! * (n - f 0 - f 1)!) := by
          rw [h3]
    _ = n.choose (f 0) * (f 0)! * (n - f 0)! := by rw [h2]
    _ = n ! := h1

private lemma natCard_giantChoice_le {V : Type*} [Finite V] (σ : Equiv.Perm V) (t : ℕ)
    (μ : Sym2 (nodeOrbitLayer σ t) → ℕ) :
    Nat.card (∀ p : Sym2 (nodeOrbitLayer σ t),
      {S : Finset (Set (Sym2 V)) // S ∈ (giantOrbitCand σ t p).powersetCard (μ p)}) ≤
      t ^ (∑ p : Sym2 (nodeOrbitLayer σ t), μ p) := by
  classical
  rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun p _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  exact (Nat.choose_le_choose (μ p) (card_giantOrbitCand_le σ t p)).trans (choose_le_pow t (μ p))

private noncomputable def backboneMulti {V : Type*} [Finite V] (σ : Equiv.Perm V)
    (H : SimpleGraph V) (t : ℕ) (p : Sym2 (nodeOrbitLayer σ t)) : ℕ :=
  (giantSlice σ H t p).card

private lemma suppGraph_backboneMulti {V : Type*} [Finite V] (σ : Equiv.Perm V)
    (H : SimpleGraph V) (t : ℕ) :
    suppGraph (backboneMulti σ H t) = backboneSimple σ H t := by
  ext u v
  simp only [suppGraph_adj, backboneSimple_adj, backboneMulti, Finset.card_pos]
  refine and_congr_right fun huv ↦ ⟨fun ⟨O, hO⟩ ↦ ?_, fun ⟨i, hi, j, hj, hsub⟩ ↦ ?_⟩
  · obtain ⟨hOG, hp⟩ := mem_giantSlice_iff.mp hO
    obtain ⟨i, j, -, hEq, hsub⟩ := mem_edgeOrbitsOf_iff.mp (mem_layerGiantEdges_iff.mp hOG).1
    have hno := giantPair_spec hOG (hEq ▸ mem_sym2EdgeOrbit_self σ _)
    rw [hp] at hno
    change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = s(u.1, v.1) at hno
    rcases Sym2.eq_iff.mp hno with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, NodeOrbit.mem_carrier_iff.mpr h1, j, NodeOrbit.mem_carrier_iff.mpr h2, hEq ▸ hsub⟩
    · exact ⟨j, NodeOrbit.mem_carrier_iff.mpr h2, i, NodeOrbit.mem_carrier_iff.mpr h1,
        by rw [Sym2.eq_swap]; exact hEq ▸ hsub⟩
  · have hns : ¬ σ.SameCycle i j := fun hs ↦ huv <| Subtype.ext <|
      (NodeOrbit.mem_carrier_iff.mp hi).symm.trans
        ((nodeOrbitMk_eq_iff.mpr hs).trans (NodeOrbit.mem_carrier_iff.mp hj))
    have hmi : (nodeOrbit σ i).ncard = t := by
      rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi, u.2]
    have hmj : (nodeOrbit σ j).ncard = t := by
      rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hj, v.2]
    have hno : ∀ e ∈ sym2EdgeOrbit σ s(i, j), edgeNodeOrbits σ e = s(u.1, v.1) := fun e he ↦ by
      rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit he]
      change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = s(u.1, v.1)
      rw [NodeOrbit.mem_carrier_iff.mp hi, NodeOrbit.mem_carrier_iff.mp hj]
    have hOG : sym2EdgeOrbit σ s(i, j) ∈ layerGiantEdges σ H t := mem_layerGiantEdges_iff.mpr
      ⟨mem_edgeOrbitsOf_iff.mpr ⟨i, j, fun h ↦ hns (h ▸ SameCycle.rfl), rfl, hsub⟩,
        fun e he w hw ↦ by
          rw [hno e he, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> [exact u.2; exact v.2],
        by rw [ncard_sym2EdgeOrbit_of_not_sameCycle σ hns, hmi, hmj, Nat.lcm_self]⟩
    exact ⟨sym2EdgeOrbit σ s(i, j), mem_giantSlice_iff.mpr ⟨hOG,
      giantPair_eq_of_mem hOG hi hj (mem_sym2EdgeOrbit_self σ _)⟩⟩

private lemma compMultiEdgeCount_backboneMulti {V : Type*} [Finite V] (σ : Equiv.Perm V)
    (H : SimpleGraph V) (t : ℕ) (C' : (suppGraph (backboneMulti σ H t)).ConnectedComponent)
    (C : (backboneSimple σ H t).ConnectedComponent) (hsupp : C.supp = C'.supp) :
    compMultiEdgeCount (backboneMulti σ H t) C' = (compGiantEdges σ H t C).card := by
  classical
  rw [compMultiEdgeCount_def, ← sum_card_giantSlice_comp σ H t C]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p; simp [hsupp]

private lemma exists_pf_roots {V : Type*} [Finite V] {σ : Equiv.Perm V} {H : SimpleGraph V}
    (hpf : H.HasPseudoforestDensity) (k t : ℕ)
    [DecidableEq (nodeOrbitLayer σ t)] [DecidableEq (Set (Sym2 V))] :
    ∃ (R R_B R_C R_D : Finset (nodeOrbitLayer σ t))
      (partner : R_B → nodeOrbitLayer σ t)
      (fwdOrb : ∀ r : R_C, fwdBridgeCand σ t r.1)
      (bwdOrb : ∀ r : R_D, bwdBridgeCand σ t r.1),
      IsRootedMultiPseudoforest (backboneMulti σ H t) R ∧
      R_B ⊆ R ∧ (Even t ∨ R_B = ∅) ∧ R_B.card ≤ (layerSplits σ H t).card ∧
      (H.IsAcyclic → R_B = layerSplits σ H t ∧ ∀ r : R_B, partner r = r.1) ∧
      (R_B.attach.biUnion (fun r ↦ ({r.1, partner r} : Finset _))).image (splitOrbit σ) =
        (layerSplits σ H t).image (splitOrbit σ) ∧
      R_C ⊆ R \ R_B ∧ R_C.card = (layerBridgesSingle σ H t).card ∧
      Finset.univ.image (fun r : R_C ↦ (fwdOrb r).1) = layerBridgesSingle σ H t ∧
      R_D ⊆ (R \ R_B) \ R_C ∧ (2 * t ≤ k ∨ R_D = ∅) ∧
      R_D.card = (if 2 * t ≤ k then (layerBridgesDouble σ H (2 * t)).card else 0) ∧
      Finset.univ.image (fun r : R_D ↦ (bwdOrb r).1) =
        (if 2 * t ≤ k then layerBridgesDouble σ H (2 * t) else ∅) := by
  set Γ := backboneSimple σ H t
  have hP := pseudoforest_backbone_props (σ := σ) hpf t
  have hTree_of_not_plain : ∀ {C : Γ.ConnectedComponent},
      ¬ IsPlainComponent σ H t C → IsTreeComponent σ H t C := fun {C} hnp ↦
    (hP.1 C).1.resolve_right fun hU ↦ hnp ((hP.1 C).2.1 hU)
  let SplitComps : Finset Γ.ConnectedComponent :=
    (Set.toFinite {C | (compSplits σ H t C).Nonempty}).toFinset
  let rB : SplitComps → nodeOrbitLayer σ t :=
    fun C ↦ ((Set.Finite.mem_toFinset _).mp C.2).choose
  have hrB_mem : ∀ C : SplitComps, rB C ∈ compSplits σ H t C.1 :=
    fun C ↦ ((Set.Finite.mem_toFinset _).mp C.2).choose_spec
  have hrB_comp : ∀ C : SplitComps, Γ.connectedComponentMk (rB C) = C.1 :=
    fun C ↦ (mem_compSplits_iff.mp (hrB_mem C)).2
  let R_B : Finset (nodeOrbitLayer σ t) := Finset.univ.image rB
  have hRB_sub_sp : R_B ⊆ layerSplits σ H t := fun u hu ↦ by
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hu
    exact (mem_compSplits_iff.mp (hrB_mem C)).1
  have hRB_in_comp : ∀ r : R_B, r.1 ∈ compSplits σ H t (Γ.connectedComponentMk r.1) :=
    fun r ↦ mem_compSplits_iff.mpr ⟨hRB_sub_sp r.2, rfl⟩
  let partner : R_B → nodeOrbitLayer σ t := fun r ↦
    if h : ((compSplits σ H t (Γ.connectedComponentMk r.1)).erase r.1).Nonempty
    then h.choose else r.1
  have hpair_eq : ∀ r : R_B,
      ({r.1, partner r} : Finset (nodeOrbitLayer σ t)) =
        compSplits σ H t (Γ.connectedComponentMk r.1) := fun r ↦ by
    set S := compSplits σ H t (Γ.connectedComponentMk r.1)
    have hrS : r.1 ∈ S := hRB_in_comp r
    have hcard2 : S.card ≤ 2 := by
      have hle := (hP.1 (Γ.connectedComponentMk r.1)).2.2.1
      change S.card + _ ≤ 2 at hle; omega
    rw [show partner r = if h : (S.erase r.1).Nonempty then h.choose else r.1 from rfl]
    by_cases hne : (S.erase r.1).Nonempty
    · simp only [hne, ↓reduceDIte]
      conv_rhs => rw [← Finset.insert_erase hrS]
      congr 1
      have hc1 : (S.erase r.1).card = 1 := by
        have hpos := hne.card_pos; have her := Finset.card_erase_of_mem hrS; omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      have hmem : hne.choose = w := Finset.mem_singleton.mp (hw ▸ hne.choose_spec)
      conv_rhs => rw [hw]
      exact congrArg singleton hmem
    · simp only [hne, ↓reduceDIte]
      rw [Finset.pair_eq_singleton, ← Finset.insert_erase hrS,
        Finset.not_nonempty_iff_eq_empty.mp hne]; rfl
  have hbiU_B : R_B.attach.biUnion (fun r ↦ ({r.1, partner r} : Finset (nodeOrbitLayer σ t))) =
      layerSplits σ H t := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]
    refine ⟨fun ⟨r, hu⟩ ↦ ?_, fun hu ↦ ?_⟩
    · rw [hpair_eq r] at hu; exact (mem_compSplits_iff.mp hu).1
    · set C₀ := Γ.connectedComponentMk u
      have huC : u ∈ compSplits σ H t C₀ := mem_compSplits_iff.mpr ⟨hu, rfl⟩
      have hC₀ : C₀ ∈ SplitComps := (Set.Finite.mem_toFinset _).mpr ⟨u, huC⟩
      have hrB_in : rB ⟨C₀, hC₀⟩ ∈ R_B := Finset.mem_image_of_mem rB (Finset.mem_univ _)
      refine ⟨⟨rB ⟨C₀, hC₀⟩, hrB_in⟩, ?_⟩
      rw [hpair_eq ⟨rB ⟨C₀, hC₀⟩, hrB_in⟩, hrB_comp ⟨C₀, hC₀⟩]; exact huC
  let rC : layerBridgesSingle σ H t → nodeOrbitLayer σ t :=
    fun O ↦ bridgeStart (mem_layerBridgesSingle_iff.mp O.2).1
  have hrC_comp_inj : Function.Injective (fun O ↦ Γ.connectedComponentMk (rC O)) := by
    intro O₁ O₂ h; dsimp only at h
    have h₁ : compBridges σ H t (Γ.connectedComponentMk (rC O₁)) = {O₁.1} :=
      (mem_layerBridgesSingle_iff.mp O₁.2).2.2
    have h₂ : compBridges σ H t (Γ.connectedComponentMk (rC O₂)) = {O₂.1} :=
      (mem_layerBridgesSingle_iff.mp O₂.2).2.2
    exact Subtype.ext (Finset.singleton_injective (h₁.symm.trans (h ▸ h₂)))
  have hrC_inj : Function.Injective rC := fun _ _ h ↦ hrC_comp_inj (congrArg _ h)
  let R_C : Finset (nodeOrbitLayer σ t) := Finset.univ.image rC
  let eC : layerBridgesSingle σ H t ≃ R_C := Equiv.ofBijective
    (fun O ↦ ⟨rC O, Finset.mem_image_of_mem rC (Finset.mem_univ O)⟩)
    ⟨fun _ _ h ↦ hrC_inj (congrArg Subtype.val h),
      fun ⟨_, hr⟩ ↦ by obtain ⟨O, -, rfl⟩ := Finset.mem_image.mp hr; exact ⟨O, rfl⟩⟩
  let fwdOrb : ∀ r : R_C, fwdBridgeCand σ t r.1 := fun r ↦
    ⟨(eC.symm r).1, by
      have hval : rC (eC.symm r) = r.1 := congrArg Subtype.val (eC.apply_symm_apply r)
      rw [← hval]; exact bridge_mem_fwdBridgeCand (mem_layerBridgesSingle_iff.mp (eC.symm r).2).1⟩
  let D_set : Finset (Set (Sym2 V)) := if 2 * t ≤ k then layerBridgesDouble σ H (2 * t) else ∅
  have hD_mem : ∀ O : D_set, 2 * t ≤ k ∧ O.1 ∈ layerBridgesDouble σ H (2 * t) := fun O ↦ by
    have h := O.2; dsimp only [D_set] at h
    split_ifs at h with h2t
    · exact ⟨h2t, h⟩
    · simp at h
  have hP6 := fun O : D_set ↦
    (layerBridgesDouble_plain_and_distinct (σ := σ) hpf (t := t)).1
      O.1 (hD_mem O).2 (mem_layerBridgesDouble_iff.mp (hD_mem O).2).1
  let rD : D_set → nodeOrbitLayer σ t := fun O ↦ ⟨_, (hP6 O).choose⟩
  have hrD_comp_inj : Function.Injective (fun O ↦ Γ.connectedComponentMk (rD O)) :=
    fun O₁ O₂ h ↦ by
      by_contra hne
      exact (layerBridgesDouble_plain_and_distinct (σ := σ) hpf (t := t)).2
        O₁.1 (hD_mem O₁).2 O₂.1 (hD_mem O₂).2 (fun hval ↦ hne (Subtype.ext hval)) _ _ _ _ h
  have hrD_inj : Function.Injective rD := fun _ _ h ↦ hrD_comp_inj (congrArg _ h)
  let R_D : Finset (nodeOrbitLayer σ t) := Finset.univ.image rD
  let eD : D_set ≃ R_D := Equiv.ofBijective
    (fun O ↦ ⟨rD O, Finset.mem_image_of_mem rD (Finset.mem_univ O)⟩)
    ⟨fun _ _ h ↦ hrD_inj (congrArg Subtype.val h),
      fun ⟨_, hr⟩ ↦ by obtain ⟨O, -, rfl⟩ := Finset.mem_image.mp hr; exact ⟨O, rfl⟩⟩
  let bwdOrb : ∀ r : R_D, bwdBridgeCand σ t r.1 := fun r ↦
    ⟨(eD.symm r).1, by
      have hval : rD (eD.symm r) = r.1 := congrArg Subtype.val (eD.apply_symm_apply r)
      rw [← hval]
      exact doubleBridge_mem_bwdBridgeCand _ (hP6 (eD.symm r)).choose⟩
  have htagB : ∀ u ∈ R_B, compSplits σ H t (Γ.connectedComponentMk u) ≠ ∅ ∧
      IsTreeComponent σ H t (Γ.connectedComponentMk u) := fun u hu ↦ by
    have hne : compSplits σ H t (Γ.connectedComponentMk u) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨u, hRB_in_comp ⟨u, hu⟩⟩
    exact ⟨hne, hTree_of_not_plain fun hp ↦ hne hp.1⟩
  have htagC : ∀ u ∈ R_C, compSplits σ H t (Γ.connectedComponentMk u) = ∅ ∧
      compBridges σ H t (Γ.connectedComponentMk u) ≠ ∅ ∧
      IsTreeComponent σ H t (Γ.connectedComponentMk u) := fun u hu ↦ by
    obtain ⟨O, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_, h1, h2⟩ := mem_layerBridgesSingle_iff.mp O.2
    have h2' : compBridges σ H t (Γ.connectedComponentMk (rC O)) = {O.1} := h2
    have hne : compBridges σ H t (Γ.connectedComponentMk (rC O)) ≠ ∅ := by simp [h2']
    exact ⟨h1, hne, hTree_of_not_plain fun hp ↦ hne hp.2⟩
  have htagD : ∀ u ∈ R_D, IsPlainComponent σ H t (Γ.connectedComponentMk u) ∧
      IsTreeComponent σ H t (Γ.connectedComponentMk u) := fun u hu ↦ by
    obtain ⟨O, -, rfl⟩ := Finset.mem_image.mp hu; exact (hP6 O).choose_spec
  set R₀ := R_B ∪ R_C ∪ R_D
  have hinj_R₀ : Set.InjOn Γ.connectedComponentMk (R₀ : Set (nodeOrbitLayer σ t)) := by
    intro x hx y hy hEq
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxBC | hxD <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyBC | hyD
    · rcases Finset.mem_union.mp hxBC with hxB | hxC <;>
        rcases Finset.mem_union.mp hyBC with hyB | hyC
      · obtain ⟨C₁, -, rfl⟩ := Finset.mem_image.mp hxB
        obtain ⟨C₂, -, rfl⟩ := Finset.mem_image.mp hyB
        rw [hrB_comp C₁, hrB_comp C₂] at hEq; exact congrArg rB (Subtype.ext hEq)
      · exact ((htagB x hxB).1 (hEq ▸ (htagC y hyC).1)).elim
      · exact ((htagB y hyB).1 (hEq.symm ▸ (htagC x hxC).1)).elim
      · obtain ⟨O₁, -, rfl⟩ := Finset.mem_image.mp hxC
        obtain ⟨O₂, -, rfl⟩ := Finset.mem_image.mp hyC
        exact congrArg rC (hrC_comp_inj hEq)
    · rcases Finset.mem_union.mp hxBC with hxB | hxC
      · exact ((htagB x hxB).1 (hEq ▸ (htagD y hyD).1.1)).elim
      · exact ((htagC x hxC).2.1 (hEq ▸ (htagD y hyD).1.2)).elim
    · rcases Finset.mem_union.mp hyBC with hyB | hyC
      · exact ((htagB y hyB).1 (hEq.symm ▸ (htagD x hxD).1.1)).elim
      · exact ((htagC y hyC).2.1 (hEq.symm ▸ (htagD x hxD).1.2)).elim
    · obtain ⟨O₁, -, rfl⟩ := Finset.mem_image.mp hxD
      obtain ⟨O₂, -, rfl⟩ := Finset.mem_image.mp hyD
      exact congrArg rD (hrD_comp_inj hEq)
  have hdBC : Disjoint R_B R_C := Finset.disjoint_left.mpr fun u hB hC ↦
    (htagB u hB).1 (htagC u hC).1
  have hdBCD : Disjoint (R_B ∪ R_C) R_D := Finset.disjoint_left.mpr fun u hBC hD ↦ by
    rcases Finset.mem_union.mp hBC with hB | hC
    · exact (htagB u hB).1 (htagD u hD).1.1
    · exact (htagC u hC).2.1 (htagD u hD).1.2
  let RemTree : Finset Γ.ConnectedComponent := (Set.toFinite
    {C : Γ.ConnectedComponent |
      IsTreeComponent σ H t C ∧ Disjoint C.supp (R₀ : Set (nodeOrbitLayer σ t))}).toFinset
  let R_plain : Finset (nodeOrbitLayer σ t) :=
    RemTree.attach.image (fun C ↦ C.1.nonempty_supp.some)
  let R : Finset (nodeOrbitLayer σ t) := R₀ ∪ R_plain
  have hRooted : IsRootedMultiPseudoforest (backboneMulti σ H t) R := by
    have hcomp_eq : ∀ C' : (suppGraph (backboneMulti σ H t)).ConnectedComponent,
        ∃ C : Γ.ConnectedComponent, C.supp = C'.supp ∧
          compMultiEdgeCount (backboneMulti σ H t) C' = (compGiantEdges σ H t C).card := by
      intro C'
      obtain ⟨u₀, hu₀⟩ := C'.nonempty_supp
      have hsupp : (Γ.connectedComponentMk u₀).supp = C'.supp := by
        ext x
        change Γ.connectedComponentMk x = Γ.connectedComponentMk u₀ ↔
          (suppGraph (backboneMulti σ H t)).connectedComponentMk x = C'
        rw [← (show (suppGraph (backboneMulti σ H t)).connectedComponentMk u₀ = C' from hu₀),
          ConnectedComponent.eq, ConnectedComponent.eq, suppGraph_backboneMulti]
      exact ⟨Γ.connectedComponentMk u₀, hsupp, compMultiEdgeCount_backboneMulti σ H t C' _ hsupp⟩
    refine isRootedMultiPseudoforest_iff.mpr
      ⟨isMultiPseudoforest_iff.mpr fun C' ↦ ?_, fun C' ↦ ?_⟩
    · obtain ⟨C, hsupp, hmc⟩ := hcomp_eq C'
      rw [← hsupp, hmc]
      rcases (hP.1 C).1 with hT | hU <;> [rw [isTreeComponent_def] at hT;
        rw [isUnicyclicComponent_def] at hU] <;> omega
    · obtain ⟨C, hsupp, hmc⟩ := hcomp_eq C'
      rw [← hsupp, hmc]
      rcases (hP.1 C).1 with hT | hU
      · rw [show C.supp.ncard - (compGiantEdges σ H t C).card = 1 by
          rw [isTreeComponent_def] at hT; omega]
        rw [Finset.coe_union, Set.inter_union_distrib_left]
        by_cases hdis : Disjoint C.supp (R₀ : Set (nodeOrbitLayer σ t))
        · have hemp : C.supp ∩ (R₀ : Set (nodeOrbitLayer σ t)) = ∅ :=
            Set.disjoint_iff_inter_eq_empty.mp hdis
          have hCR : C ∈ RemTree := (Set.Finite.mem_toFinset _).mpr ⟨hT, hdis⟩
          have hsing : C.supp ∩ (R_plain : Set (nodeOrbitLayer σ t)) = {C.nonempty_supp.some} := by
            ext x; simp only [Set.mem_inter_iff, Finset.mem_coe, R_plain, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Set.mem_singleton_iff]
            refine ⟨fun ⟨hxC, C₁, hC₁, hEq⟩ ↦ ?_, fun hx ↦ hx ▸
              ⟨C.nonempty_supp.some_mem, C, hCR, rfl⟩⟩
            have hCC₁ : C₁ = C := (hEq ▸ C₁.nonempty_supp.some_mem).symm.trans hxC
            subst hCC₁; exact hEq.symm
          rw [hemp, Set.empty_union, hsing, Set.ncard_singleton]
        · obtain ⟨u₀, hu₀C, hu₀R⟩ := Set.not_disjoint_iff.mp hdis
          have hemp : C.supp ∩ (R_plain : Set (nodeOrbitLayer σ t)) = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxC, hxP⟩ ↦ by
              obtain ⟨⟨C₁, hC₁⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxP)
              have hCC₁ : C₁ = C := C₁.nonempty_supp.some_mem.symm.trans hxC
              subst hCC₁
              exact Set.disjoint_left.mp ((Set.Finite.mem_toFinset _).mp hC₁).2 hu₀C hu₀R
          have hsing : C.supp ∩ (R₀ : Set (nodeOrbitLayer σ t)) = {u₀} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨hxC, hxR⟩ ↦ hinj_R₀ hxR hu₀R (hxC.trans hu₀C.symm),
              fun hx ↦ hx ▸ ⟨hu₀C, hu₀R⟩⟩
          rw [hemp, Set.union_empty, hsing, Set.ncard_singleton]
      · rw [show C.supp.ncard - (compGiantEdges σ H t C).card = 0 by
          rw [isUnicyclicComponent_def] at hU; omega]
        refine (Set.ncard_eq_zero (Set.toFinite _)).mpr
          (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxC, hxR⟩ ↦ ?_)
        have hT_x : IsTreeComponent σ H t (Γ.connectedComponentMk x) := by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hxR) with hx0 | hxP
          · rcases Finset.mem_union.mp hx0 with hxBC | hxD
            · rcases Finset.mem_union.mp hxBC with hxB | hxC'
              · exact (htagB x hxB).2
              · exact (htagC x hxC').2.2
            · exact (htagD x hxD).2
          · obtain ⟨⟨C₁, hC₁⟩, -, rfl⟩ := Finset.mem_image.mp hxP
            rw [show Γ.connectedComponentMk C₁.nonempty_supp.some = C₁ from
              C₁.nonempty_supp.some_mem]
            exact ((Set.Finite.mem_toFinset _).mp hC₁).1
        rw [hxC] at hT_x
        rw [isTreeComponent_def] at hT_x
        rw [isUnicyclicComponent_def] at hU; omega
  refine ⟨R, R_B, R_C, R_D, partner, fwdOrb, bwdOrb, hRooted,
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left,
    ?_, Finset.card_le_card hRB_sub_sp, ?_, by rw [hbiU_B], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hEt : Even t
    · exact Or.inl hEt
    · right; refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        hEt (mem_layerSplits_iff.mp (hRB_sub_sp hu)).1
  · intro hF
    have hp_self : ∀ r : R_B, partner r = r.1 := fun r ↦ by
      dsimp only [partner]
      split_ifs with hne
      · exfalso
        have h1 := ((forest_backbone_props (σ := σ) hF t).1 (Γ.connectedComponentMk r.1)).2
        have hrS := hRB_in_comp r
        have hpos := hne.card_pos; have her := Finset.card_erase_of_mem hrS
        change (compSplits σ H t (Γ.connectedComponentMk r.1)).card + _ ≤ 1 at h1; omega
      · rfl
    refine ⟨?_, hp_self⟩
    rw [← hbiU_B]
    ext u; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]
    exact ⟨fun hu ↦ ⟨⟨u, hu⟩, by simp⟩, fun ⟨r, hu⟩ ↦ by
      rw [hp_self r, Finset.pair_eq_singleton, Finset.mem_singleton] at hu; exact hu ▸ r.2⟩
  · exact Finset.subset_sdiff.mpr
      ⟨(Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left,
        hdBC.symm⟩
  · rw [Finset.card_image_of_injective _ hrC_inj, Finset.card_univ, Fintype.card_coe]
  · ext O; simp only [Finset.mem_image, Finset.mem_univ, true_and, fwdOrb]
    exact ⟨fun ⟨r, hEq⟩ ↦ hEq ▸ (eC.symm r).2,
      fun hO ↦ ⟨eC ⟨O, hO⟩, by rw [eC.symm_apply_apply]⟩⟩
  · refine Finset.subset_sdiff.mpr ⟨Finset.subset_sdiff.mpr
      ⟨Finset.subset_union_right.trans Finset.subset_union_left, ?_⟩, ?_⟩
    · exact (hdBCD.mono_left Finset.subset_union_left).symm
    · exact (hdBCD.mono_left Finset.subset_union_right).symm
  · by_cases h2t : 2 * t ≤ k
    · exact Or.inl h2t
    · right; refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
      obtain ⟨O, -, rfl⟩ := Finset.mem_image.mp hu; exact h2t (hD_mem O).1
  · rw [Finset.card_image_of_injective _ hrD_inj, Finset.card_univ, Fintype.card_coe]
    dsimp only [D_set]; split_ifs <;> simp
  · ext O; simp only [Finset.mem_image, Finset.mem_univ, true_and, bwdOrb]
    exact ⟨fun ⟨r, hEq⟩ ↦ hEq ▸ (eD.symm r).2,
      fun hO ↦ ⟨eD ⟨O, hO⟩, by rw [eD.symm_apply_apply]⟩⟩

private lemma sum_orbitGraphs_le_prod {V : Type*}
    {𝒮 : Finset (SimpleGraph V)} {k : ℕ}
    {Code : ℕ → Type*} [∀ t, Fintype (Code t)] (wt : ∀ t, Code t → ℕ) (factor : ℕ → ℝ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (enc : 𝒮 → ∀ t : Finset.Icc 1 k, Code t.1) (hinj : Function.Injective enc)
    (hwt : ∀ H : 𝒮, ∑ t : Finset.Icc 1 k, wt t.1 (enc H t) ≤ 2 * H.1.edgeSet.ncard)
    (hlayer : ∀ t : ℕ, 1 ≤ t → ∑ y : Code t, s ^ (wt t y) ≤ factor t) :
    ∑ H ∈ 𝒮, s ^ (2 * H.edgeSet.ncard) ≤ ∏ m ∈ Finset.Icc 1 k, factor m := by
  classical
  calc ∑ H ∈ 𝒮, s ^ (2 * H.edgeSet.ncard)
      = ∑ H : 𝒮, s ^ (2 * H.1.edgeSet.ncard) :=
          (Finset.sum_coe_sort 𝒮 (fun H ↦ s ^ (2 * H.edgeSet.ncard))).symm
    _ ≤ ∑ H : 𝒮, s ^ (∑ t : Finset.Icc 1 k, wt t.1 (enc H t)) :=
          Finset.sum_le_sum fun H _ ↦ pow_le_pow_of_le_one hs0 hs1 (hwt H)
    _ = ∑ H : 𝒮, ∏ t : Finset.Icc 1 k, s ^ (wt t.1 (enc H t)) :=
          Finset.sum_congr rfl fun H _ ↦ (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ = ∑ y ∈ Finset.univ.image enc, ∏ t : Finset.Icc 1 k, s ^ (wt t.1 (y t)) :=
          (Finset.sum_image (f := fun y : ∀ t : Finset.Icc 1 k, Code t.1 ↦
            ∏ t : Finset.Icc 1 k, s ^ (wt t.1 (y t))) (fun _ _ _ _ h ↦ hinj h)).symm
    _ ≤ ∑ y : (∀ t : Finset.Icc 1 k, Code t.1), ∏ t : Finset.Icc 1 k, s ^ (wt t.1 (y t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hs0 _)
    _ = ∏ t : Finset.Icc 1 k, ∑ y : Code t.1, s ^ (wt t.1 y) :=
          (Fintype.prod_sum (fun (t : Finset.Icc 1 k) (y : Code t.1) ↦ s ^ (wt t.1 y))).symm
    _ = ∏ t ∈ (Finset.Icc 1 k).attach, ∑ y : Code t.1, s ^ (wt t.1 y) := by
          rw [Finset.univ_eq_attach]
    _ ≤ ∏ t ∈ (Finset.Icc 1 k).attach, factor t.1 := by
          exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs0 _)
            (fun t _ ↦ hlayer t.1 (Finset.mem_Icc.mp t.2).1)
    _ = ∏ m ∈ Finset.Icc 1 k, factor m := Finset.prod_attach (Finset.Icc 1 k) factor

private lemma card_sdiff_eq_sub {α : Type*} [DecidableEq α] {S T : Finset α} (h : T ⊆ S) :
    (S \ T).card = S.card - T.card := by
  have hu := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := T) (t := S))
  rw [Finset.union_sdiff_of_subset h] at hu; omega

private lemma ite_pow_eq_of_or {R : Type*} [Semiring R] {P : Prop} [Decidable P]
    (x : R) {m : ℕ} (h : P ∨ m = 0) : (if P then x else 0) ^ m = x ^ m := by
  rcases h with hP | rfl
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hP).elim]
  · simp

private noncomputable instance instFiniteRootedMultiPfSubtype {U : Type*} [Fintype U] (a : ℕ) :
    Finite {μR : (Sym2 U → ℕ) × Finset U //
      IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e : Sym2 U, μR.1 e) = a} := by
  classical
  let f : {μR : (Sym2 U → ℕ) × Finset U //
      IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e : Sym2 U, μR.1 e) = a} →
      (Sym2 U → Fin (a + 1)) × Finset U :=
    fun ⟨⟨μ, R⟩, _, ha⟩ ↦ (fun e ↦ ⟨μ e, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)).trans_eq ha)⟩, R)
  exact Finite.of_injective f fun ⟨⟨μ₁, R₁⟩, _⟩ ⟨⟨μ₂, R₂⟩, _⟩ h ↦ Subtype.ext <| Prod.ext
    (funext fun e ↦ congrArg Fin.val (congrFun (Prod.mk.inj h).1 e)) (Prod.mk.inj h).2

/-- **Equation `eq:jk-forest` (Section 5.3, `alg:f`)**: generating-function upper bound for
short-orbit forests `orbitForestFinset σ k` stated in terms of `H.edgeSet.ncard`. -/
theorem sum_orbitForests_ncard_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ H ∈ orbitForestFinset σ k, s ^ (2 * H.edgeSet.ncard) ≤
      ∏ m ∈ Finset.Icc 1 k,
        (1 + (if Even m then s ^ m else 0) +
          s ^ (2 * m) * ∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) ^
            (σ.cycleCount m) := by
  classical
  let Fiber (t a b c : ℕ) :=
    (x₁ : {FR : SimpleGraph (nodeOrbitLayer σ t) × Finset (nodeOrbitLayer σ t) //
      IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a}) ×
    (∀ p : Sym2 (nodeOrbitLayer σ t),
      {S : Finset (Set (Sym2 V)) //
        S ∈ (giantOrbitCand σ t p).powersetCard (if p ∈ x₁.1.1.edgeSet then 1 else 0)}) ×
    (x₃ : {S : Finset (nodeOrbitLayer σ t) // S ∈ x₁.1.2.powersetCard b}) ×
    (x₄ : {S : Finset (nodeOrbitLayer σ t) // S ∈ (x₁.1.2 \ x₃.1).powersetCard c}) ×
    (∀ r : x₄.1, fwdBridgeCand σ t r.1) ×
    PLift (Even t ∨ b = 0)
  let Code (t : ℕ) :=
    (f : Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (Fintype.card (nodeOrbitLayer σ t))) ×
    Fiber t (f.1 0) (f.1 1) (f.1 2)
  let decode (t : ℕ) : Code t → Finset (Set (Sym2 V)) :=
    fun ⟨_, _, gOrbs, R_B, R_C, fwdOrb, _⟩ ↦
      Finset.univ.biUnion (fun p ↦ (gOrbs p).1) ∪ R_B.1.image (splitOrbit σ) ∪
        Finset.univ.image (fun r : R_C.1 ↦ (fwdOrb r).1)
  let wt (t : ℕ) (y : Code t) : ℕ := 2 * t * y.1.1 0 + t * y.1.1 1 + 2 * t * y.1.1 2
  have hex : ∀ (H : orbitForestFinset σ k) (t : Finset.Icc 1 k),
      ∃ y : Code t.1, decode t.1 y = layerAssignedOrbits σ H.1 k t.1 ∧
        wt t.1 y = 2 * t.1 * (layerGiantEdges σ H.1 t.1).card +
          t.1 * (layerSplits σ H.1 t.1).card + 2 * t.1 * (layerBridges σ H.1 t.1).card := by
    intro ⟨H, hH_mem⟩ ⟨t, _⟩
    obtain ⟨hH, hF⟩ := mem_orbitForestFinset_iff.mp hH_mem
    obtain ⟨R, R_B, R_C, _, _, fwdOrb, _, hμR, hRB_sub, hRB_ev, -, hRB_acyc, -,
      hRC_sub, hRC_card, hRC_img, -⟩ := exists_pf_roots hF.hasPseudoforestDensity k t
    set F := backboneSimple σ H t
    have hF_acyc_bk := isAcyclic_backboneSimple_of_isAcyclic (σ := σ) hF t
    have hFR : IsRootedForest F R := by
      refine isRootedForest_iff.mpr ⟨hF_acyc_bk, fun C ↦ ?_⟩
      set C' := (suppGraph (backboneMulti σ H t)).connectedComponentMk C.nonempty_supp.some
      have hsupp : C.supp = C'.supp := by
        ext x; have hu := C.nonempty_supp.some_mem
        change F.connectedComponentMk x = C ↔
          (suppGraph (backboneMulti σ H t)).connectedComponentMk x = C'
        rw [← hu, ConnectedComponent.eq, ConnectedComponent.eq, suppGraph_backboneMulti]
      rw [hsupp, (isRootedMultiPseudoforest_iff.mp hμR).2 C', ← hsupp,
        compMultiEdgeCount_backboneMulti σ H t C' C hsupp]
      have hT := ((forest_backbone_props (σ := σ) hF t).1 C).1
      rw [isTreeComponent_def] at hT; omega
    have hμ_ind : ∀ p : Sym2 (nodeOrbitLayer σ t),
        (giantSlice σ H t p).card = if p ∈ F.edgeSet then 1 else 0 := fun p ↦ by
      induction p using Sym2.ind with
      | _ u v =>
        by_cases hsame : F.connectedComponentMk u = F.connectedComponentMk v
        · set C := F.connectedComponentMk u
          have hC_tree : C.toSimpleGraph.IsTree :=
            ⟨C.connected_toSimpleGraph,
              hF_acyc_bk.of_comap (SimpleGraph.Embedding.induce (G := F) C.supp).toEmbedding⟩
          have hnc := hC_tree.ncard_edgeSet_add_one
          rw [← C.ncard_supp] at hnc
          have hT := ((forest_backbone_props (σ := σ) hF t).1 C).1
          rw [isTreeComponent_def] at hT
          have hind := mu_eq_ite_of_sum_eq_induce (backboneMulti σ H t) C.supp (by
            refine ((Finset.sum_congr (by ext p; simp; rfl) fun _ _ ↦ rfl).trans
              (sum_card_giantSlice_comp σ H t C)).trans ?_
            rw [suppGraph_backboneMulti]
            change _ = C.toSimpleGraph.edgeSet.ncard; omega)
            (e := s(u, v)) (fun w hw ↦ by
              rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> [rfl; exact hsame.symm])
          dsimp only [backboneMulti] at hind
          simpa only [suppGraph_backboneMulti, F] using hind
        · have hnotF : s(u, v) ∉ F.edgeSet := fun h ↦ hsame (ConnectedComponent.sound
            (SimpleGraph.Adj.reachable h))
          have h0 : backboneMulti σ H t s(u, v) = 0 := by
            by_contra hne0
            have huv : u ≠ v := fun h ↦ hsame (h ▸ rfl)
            have hadj : (suppGraph (backboneMulti σ H t)).Adj u v :=
              (suppGraph_adj _ u v).mpr ⟨huv, Nat.pos_of_ne_zero hne0⟩
            rw [suppGraph_backboneMulti] at hadj
            exact hnotF hadj
          change backboneMulti σ H t s(u, v) = _; simp [h0, hnotF]
    set a := (layerGiantEdges σ H t).card
    set b := R_B.card
    set c := R_C.card
    have ha_F : F.edgeSet.ncard = a := by
      have h1 := sum_card_giantSlice σ H t
      simp only [hμ_ind, Finset.sum_boole, Nat.cast_id] at h1
      have hset : (Finset.univ.filter (fun p : Sym2 _ ↦ p ∈ F.edgeSet) : Set _) = F.edgeSet := by
        ext p; simp
      rw [← Set.ncard_coe_finset, hset] at h1; exact h1
    set n := Fintype.card (nodeOrbitLayer σ t)
    have hR_sum : a + R.card = n := by
      have hs := hFR.edgeSet_ncard_add_card_roots
      rwa [Nat.card_eq_fintype_card, ha_F] at hs
    have hRB_le : b ≤ R.card := Finset.card_le_card hRB_sub
    have hRC_le : c ≤ (R \ R_B).card := Finset.card_le_card hRC_sub
    rw [card_sdiff_eq_sub hRB_sub] at hRC_le
    let f : Fin 4 → ℕ
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => n - a - b - c
    have hf_mem : f ∈ Finset.piAntidiag Finset.univ n := Finset.mem_piAntidiag.mpr
      ⟨by rw [Fin.sum_univ_four]; dsimp [f]; omega, fun i _ ↦ Finset.mem_univ i⟩
    have hb_sp : b = (layerSplits σ H t).card := by dsimp [b]; rw [(hRB_acyc hF).1]
    have hc_br : c = (layerBridges σ H t).card := by
      rw [hRC_card, layerBridges_eq_single_union_double σ H t,
        layerBridgesDouble_eq_empty_of_isAcyclic hF t, Finset.union_empty]
    have hsp_img : R_B.image (splitOrbit σ) = (layerSplits σ H t).image (splitOrbit σ) := by
      rw [(hRB_acyc hF).1]
    refine ⟨⟨⟨f, hf_mem⟩, ⟨(F, R), hFR, ha_F⟩,
      fun p ↦ ⟨giantSlice σ H t p, Finset.mem_powersetCard.mpr
        ⟨giantSlice_subset_giantOrbitCand σ H t p, hμ_ind p⟩⟩,
      ⟨R_B, Finset.mem_powersetCard.mpr ⟨hRB_sub, rfl⟩⟩,
      ⟨R_C, Finset.mem_powersetCard.mpr ⟨hRC_sub, rfl⟩⟩, fwdOrb,
      ⟨hRB_ev.imp_right fun h ↦ by dsimp [f, b]; simp [h]⟩⟩, ?_,
      by dsimp [wt, f]; rw [hb_sp, hc_br]⟩
    dsimp only [decode]
    rw [biUnion_giantSlice, hsp_img, hRC_img, layerAssignedOrbits_def]
    simp only [layerBridgesDouble_eq_empty_of_isAcyclic hF (2 * t), ite_self, Finset.union_empty]
  let enc : orbitForestFinset σ k → ∀ t : Finset.Icc 1 k, Code t.1 :=
    fun H t ↦ (hex H t).choose
  have hinj : Function.Injective enc := fun H₁ H₂ h ↦ Subtype.ext <| by
    obtain ⟨hH₁, hF₁⟩ := mem_orbitForestFinset_iff.mp H₁.2
    obtain ⟨hH₂, hF₂⟩ := mem_orbitForestFinset_iff.mp H₂.2
    refine eq_of_forall_layerAssignedOrbits_eq
      hH₁ hF₁.hasPseudoforestDensity hH₂ hF₂.hasPseudoforestDensity
      fun t ht ↦ ?_
    have h1 := (hex H₁ ⟨t, ht⟩).choose_spec.1
    have h2 := (hex H₂ ⟨t, ht⟩).choose_spec.1
    exact h1.symm.trans ((congrArg (decode t) (congrFun h ⟨t, ht⟩)).trans h2)
  refine sum_orbitGraphs_le_prod wt _ hs0 hs1 enc hinj (fun H ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨hH, hF⟩ := mem_orbitForestFinset_iff.mp H.2
    rw [two_mul_ncard_edgeSet_forest hH hF, Finset.univ_eq_attach,
      ← Finset.sum_attach (Finset.Icc 1 k) (fun t ↦ 2 * t * (layerGiantEdges σ H.1 t).card +
        t * (layerSplits σ H.1 t).card + 2 * t * (layerBridges σ H.1 t).card)]
    exact le_of_eq (Finset.sum_congr rfl fun t _ ↦ (hex H t).choose_spec.2)
  · set n := Fintype.card (nodeOrbitLayer σ t)
    have hn_eq : n = σ.cycleCount t := by
      dsimp only [n]; rw [← Nat.card_eq_fintype_card, natCard_nodeOrbitLayer_eq_cycleCount]
    set L := ∑ ℓ ∈ Finset.Ico 1 t, ℓ * σ.cycleCount ℓ
    have hfib : ∀ (a b c : ℕ), (Even t ∨ b = 0) →
        Nat.card (Fiber t a b c) ≤
          (n.choose a * (n - a).choose b * (n - a - b).choose c) *
            ((t * n) ^ a * L ^ c) := fun a b c _ ↦ by
      have hFR_R : ∀ x₁ : {FR : SimpleGraph (nodeOrbitLayer σ t) × Finset (nodeOrbitLayer σ t) //
          IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a},
          x₁.1.2.card = n - a ∧
          (∑ p : Sym2 (nodeOrbitLayer σ t), if p ∈ x₁.1.1.edgeSet then 1 else 0) = a :=
        fun ⟨⟨F, R⟩, hFR, ha⟩ ↦ by
          dsimp only at hFR ha ⊢
          have hs := hFR.edgeSet_ncard_add_card_roots
          rw [Nat.card_eq_fintype_card, ha] at hs
          have hset : (Finset.univ.filter (fun p : Sym2 _ ↦ p ∈ F.edgeSet) : Set _) =
              F.edgeSet := by ext p; simp
          have hsum_e :
              (∑ p : Sym2 (nodeOrbitLayer σ t), if p ∈ F.edgeSet then 1 else 0) = a := by
            rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset, hset, ha]
          dsimp only [n]
          exact ⟨by omega, hsum_e⟩
      have hb1 : Nat.card (Fiber t a b c) ≤
          (n.choose a * n ^ a) * (t ^ a * ((n - a).choose b *
            ((n - a - b).choose c * L ^ c))) := by
        refine (natCard_sigma_le fun x₁ ↦ ?_).trans
          (Nat.mul_le_mul_right _ (natCard_rootedForest_le a))
        rw [Nat.card_prod]
        refine Nat.mul_le_mul ((natCard_giantChoice_le σ t _).trans_eq (by rw [(hFR_R x₁).2])) ?_
        refine (natCard_sigma_le fun x₃ ↦ ?_).trans (Nat.mul_le_mul_right _ (by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, (hFR_R x₁).1]))
        refine (natCard_sigma_le fun x₄ ↦ ?_).trans (Nat.mul_le_mul_right _ (by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
            card_sdiff_eq_sub (Finset.mem_powersetCard.mp x₃.2).1, (hFR_R x₁).1,
            (Finset.mem_powersetCard.mp x₃.2).2]))
        rw [Nat.card_prod]
        have hp1 : Nat.card (PLift (Even t ∨ b = 0)) ≤ 1 :=
          Finite.card_le_one_iff_subsingleton.mpr inferInstance
        refine (Nat.mul_le_mul_left _ hp1).trans ?_
        rw [mul_one, Nat.card_pi]
        calc ∏ r : x₄.1, Nat.card (fwdBridgeCand σ t r.1)
            ≤ ∏ _ : x₄.1, L := Finset.prod_le_prod fun r _ ↦ by
                rw [Nat.card_eq_finsetCard]; exact card_fwdBridgeCand_le σ t r.1
          _ = L ^ c := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                  (Finset.mem_powersetCard.mp x₄.2).2]
      calc Nat.card (Fiber t a b c)
          ≤ (n.choose a * n ^ a) * (t ^ a * ((n - a).choose b *
              ((n - a - b).choose c * L ^ c))) := hb1
        _ = (n.choose a * (n - a).choose b * (n - a - b).choose c) *
              ((n ^ a * t ^ a) * L ^ c) := by ring
        _ = (n.choose a * (n - a).choose b * (n - a - b).choose c) *
              ((t * n) ^ a * L ^ c) := by rw [← mul_pow, mul_comm n t]
    let w : Fin 4 → ℝ
      | 0 => (t * n : ℝ) * s ^ (2 * t)
      | 1 => if Even t then s ^ t else 0
      | 2 => (L : ℝ) * s ^ (2 * t)
      | 3 => 1
    have hsum_code : (∑ y : Code t, s ^ (wt t y)) ≤ (∑ i : Fin 4, w i) ^ n := by
      rw [Fintype.sum_sigma, Finset.univ_eq_attach, Finset.sum_pow_eq_sum_piAntidiag]
      dsimp only [wt]
      simp_rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rw [Finset.sum_attach _ (fun (f : Fin 4 → ℕ) ↦
        (Nat.card (Fiber t (f 0) (f 1) (f 2)) : ℝ) *
          s ^ (2 * t * f 0 + t * f 1 + 2 * t * f 2))]
      refine Finset.sum_le_sum fun f hf ↦ ?_
      by_cases hev : Even t ∨ f 1 = 0
      · have hle := hfib (f 0) (f 1) (f 2) hev
        rw [choose_three_eq_multinomial (Finset.mem_piAntidiag.mp hf).1] at hle
        calc (Nat.card (Fiber t (f 0) (f 1) (f 2)) : ℝ) *
              s ^ (2 * t * f 0 + t * f 1 + 2 * t * f 2)
            ≤ ((Nat.multinomial Finset.univ f * ((t * n) ^ f 0 * L ^ f 2) : ℕ) : ℝ) *
                s ^ (2 * t * f 0 + t * f 1 + 2 * t * f 2) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (pow_nonneg hs0 _)
          _ = (Nat.multinomial Finset.univ f : ℝ) * ∏ i : Fin 4, w i ^ f i := by
              rw [Fin.prod_univ_four]; dsimp only [w]
              rw [ite_pow_eq_of_or (s ^ t) hev, one_pow]
              simp only [mul_pow, ← pow_mul]
              push_cast; rw [pow_add, pow_add]; ring
      · have hEmp : IsEmpty (Fiber t (f 0) (f 1) (f 2)) :=
          ⟨fun x ↦ hev x.2.2.2.2.2.down⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
        refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg ?_ _)
        fin_cases i <;> dsimp [w] <;> positivity
    refine hsum_code.trans_eq ?_
    have hw_sum : ∑ i : Fin 4, w i = 1 + (if Even t then s ^ t else 0) +
        s ^ (2 * t) * ∑ ℓ ∈ Finset.Icc 1 t, (ℓ * σ.cycleCount ℓ : ℝ) := by
      rw [Fin.sum_univ_four]; dsimp only [w]
      rw [← Finset.insert_right_Ico ht, Finset.sum_insert Finset.right_notMem_Ico, hn_eq]
      dsimp only [L]; push_cast; ring
    rw [hw_sum, hn_eq]

/-- **Equation `eq:jk-forest` (Section 5.3, `alg:f`)**: generating-function upper bound for
short-orbit forests `orbitForestFinset σ k`. -/
theorem sum_orbitForests_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ H ∈ orbitForestFinset σ k,
        s ^ (2 * (have := Classical.decRel H.Adj; H.edgeFinset.card)) ≤
      ∏ m ∈ Finset.Icc 1 k,
        (1 + (if Even m then s ^ m else 0) +
          s ^ (2 * m) * ∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) ^
            (σ.cycleCount m) := by
  classical
  have hcard : ∀ H : SimpleGraph V, H.edgeFinset.card = H.edgeSet.ncard := fun H ↦ by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  simpa only [hcard] using sum_orbitForests_ncard_le σ k hs0 hs1

/-- **Theorem `thm:jk` (`eq:jk`, Section 5.4, `alg:pf`)**: generating-function upper bound for
short-orbit pseudoforests `orbitPseudoforestFinset σ k` in terms of `H.edgeSet.ncard`. -/
theorem sum_orbitPseudoforests_ncard_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ H ∈ orbitPseudoforestFinset σ k, s ^ (2 * H.edgeSet.ncard) ≤
      ∏ m ∈ Finset.Icc 1 k,
        (1 + (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) +
          2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) +
          (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0)) ^
            (σ.cycleCount m) := by
  classical
  let _ : ∀ (t a : ℕ), Fintype
      {μR : (Sym2 (nodeOrbitLayer σ t) → ℕ) × Finset (nodeOrbitLayer σ t) //
        IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e, μR.1 e) = a} :=
    fun _ _ ↦ Fintype.ofFinite _
  let Fiber (t a b c d : ℕ) :=
    (x₁ : {μR : (Sym2 (nodeOrbitLayer σ t) → ℕ) × Finset (nodeOrbitLayer σ t) //
      IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e, μR.1 e) = a}) ×
    (∀ p : Sym2 (nodeOrbitLayer σ t),
      {S : Finset (Set (Sym2 V)) // S ∈ (giantOrbitCand σ t p).powersetCard (x₁.1.1 p)}) ×
    (x₃ : {S : Finset (nodeOrbitLayer σ t) // S ∈ x₁.1.2.powersetCard b}) ×
    (x₃.1 → nodeOrbitLayer σ t) ×
    (x₄ : {S : Finset (nodeOrbitLayer σ t) // S ∈ (x₁.1.2 \ x₃.1).powersetCard c}) ×
    (∀ r : x₄.1, fwdBridgeCand σ t r.1) ×
    (x₅ : {S : Finset (nodeOrbitLayer σ t) // S ∈ ((x₁.1.2 \ x₃.1) \ x₄.1).powersetCard d}) ×
    (∀ r : x₅.1, bwdBridgeCand σ t r.1) ×
    PLift ((Even t ∨ b = 0) ∧ (2 * t ≤ k ∨ d = 0))
  let Code (t : ℕ) :=
    (f : Finset.piAntidiag (Finset.univ : Finset (Fin 5)) (Fintype.card (nodeOrbitLayer σ t))) ×
    Fiber t (f.1 0) (f.1 1) (f.1 2) (f.1 3)
  let decode (t : ℕ) : Code t → Finset (Set (Sym2 V)) :=
    fun ⟨_, _, gOrbs, R_B, partner, R_C, fwdOrb, R_D, bwdOrb, _⟩ ↦
      Finset.univ.biUnion (fun p ↦ (gOrbs p).1) ∪
        (R_B.1.attach.biUnion (fun r ↦ ({r.1, partner r} : Finset _))).image (splitOrbit σ) ∪
        Finset.univ.image (fun r : R_C.1 ↦ (fwdOrb r).1) ∪
        Finset.univ.image (fun r : R_D.1 ↦ (bwdOrb r).1)
  let wt (t : ℕ) (y : Code t) : ℕ :=
    2 * t * y.1.1 0 + t * y.1.1 1 + 2 * t * y.1.1 2 + 4 * t * y.1.1 3
  have hex : ∀ (H : orbitPseudoforestFinset σ k) (t : Finset.Icc 1 k),
      ∃ y : Code t.1, decode t.1 y = layerAssignedOrbits σ H.1 k t.1 ∧
        wt t.1 y ≤ 2 * t.1 * (layerGiantEdges σ H.1 t.1).card +
          t.1 * (layerSplits σ H.1 t.1).card + 2 * t.1 * (layerBridgesSingle σ H.1 t.1).card +
          4 * t.1 * (if 2 * t.1 ≤ k then (layerBridgesDouble σ H.1 (2 * t.1)).card else 0) := by
    intro ⟨H, hH_mem⟩ ⟨t, _⟩
    obtain ⟨_, hpf⟩ := mem_orbitPseudoforestFinset_iff.mp hH_mem
    obtain ⟨R, R_B, R_C, R_D, partner, fwdOrb, bwdOrb, hμR, hRB_sub, hRB_ev, hRB_le_sp, -,
      hRB_img, hRC_sub, hRC_card, hRC_img, hRD_sub, hRD_2t, hRD_card, hRD_img⟩ :=
      exists_pf_roots hpf k t
    set a := (layerGiantEdges σ H t).card
    set b := R_B.card
    set c := R_C.card
    set d := R_D.card
    have ha_sum : (∑ p : Sym2 (nodeOrbitLayer σ t), backboneMulti σ H t p) = a :=
      sum_card_giantSlice σ H t
    set n := Fintype.card (nodeOrbitLayer σ t)
    have hR_sum : R.card + a = n := by
      have hs := hμR.card_roots_add_sum_eq; rwa [ha_sum] at hs
    have hb_le : b ≤ R.card := Finset.card_le_card hRB_sub
    have hc_le : c ≤ (R \ R_B).card := Finset.card_le_card hRC_sub
    have hd_le : d ≤ ((R \ R_B) \ R_C).card := Finset.card_le_card hRD_sub
    rw [card_sdiff_eq_sub hRC_sub, card_sdiff_eq_sub hRB_sub] at hd_le
    rw [card_sdiff_eq_sub hRB_sub] at hc_le
    let f : Fin 5 → ℕ
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
      | 4 => n - a - b - c - d
    have hf_mem : f ∈ Finset.piAntidiag Finset.univ n := Finset.mem_piAntidiag.mpr
      ⟨by rw [Fin.sum_univ_five]; dsimp [f]; omega, fun i _ ↦ Finset.mem_univ i⟩
    refine ⟨⟨⟨f, hf_mem⟩, ⟨(backboneMulti σ H t, R), hμR, ha_sum⟩,
      fun p ↦ ⟨giantSlice σ H t p, Finset.mem_powersetCard.mpr
        ⟨giantSlice_subset_giantOrbitCand σ H t p, rfl⟩⟩,
      ⟨R_B, Finset.mem_powersetCard.mpr ⟨hRB_sub, rfl⟩⟩, partner,
      ⟨R_C, Finset.mem_powersetCard.mpr ⟨hRC_sub, rfl⟩⟩, fwdOrb,
      ⟨R_D, Finset.mem_powersetCard.mpr ⟨hRD_sub, rfl⟩⟩, bwdOrb,
      ⟨⟨hRB_ev.imp_right fun h ↦ by dsimp [f, b]; simp [h],
        hRD_2t.imp_right fun h ↦ by dsimp [f, d]; simp [h]⟩⟩⟩,
      ?_, ?_⟩
    · dsimp only [decode]
      rw [biUnion_giantSlice, hRB_img, hRC_img, hRD_img, ← layerAssignedOrbits_def]
    · dsimp only [wt, f]
      have htb : t * b ≤ t * (layerSplits σ H t).card := Nat.mul_le_mul_left t hRB_le_sp
      rw [hRC_card, hRD_card]; omega
  let enc : orbitPseudoforestFinset σ k → ∀ t : Finset.Icc 1 k, Code t.1 :=
    fun H t ↦ (hex H t).choose
  have hinj : Function.Injective enc := fun H₁ H₂ h ↦ Subtype.ext <| by
    obtain ⟨hH₁, hpf₁⟩ := mem_orbitPseudoforestFinset_iff.mp H₁.2
    obtain ⟨hH₂, hpf₂⟩ := mem_orbitPseudoforestFinset_iff.mp H₂.2
    refine eq_of_forall_layerAssignedOrbits_eq hH₁ hpf₁ hH₂ hpf₂ fun t ht ↦ ?_
    have h1 := (hex H₁ ⟨t, ht⟩).choose_spec.1
    have h2 := (hex H₂ ⟨t, ht⟩).choose_spec.1
    exact h1.symm.trans ((congrArg (decode t) (congrFun h ⟨t, ht⟩)).trans h2)
  refine sum_orbitGraphs_le_prod wt _ hs0 hs1 enc hinj (fun H ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨hH, hpf⟩ := mem_orbitPseudoforestFinset_iff.mp H.2
    rw [two_mul_ncard_edgeSet_pseudoforest hH hpf, Finset.univ_eq_attach,
      ← Finset.sum_attach (Finset.Icc 1 k) (fun t ↦ 2 * t * (layerGiantEdges σ H.1 t).card +
        t * (layerSplits σ H.1 t).card + 2 * t * (layerBridgesSingle σ H.1 t).card +
        4 * t * (if 2 * t ≤ k then (layerBridgesDouble σ H.1 (2 * t)).card else 0))]
    exact Finset.sum_le_sum fun t _ ↦ (hex H t).choose_spec.2
  · set n := Fintype.card (nodeOrbitLayer σ t)
    have hn_eq : n = σ.cycleCount t := by
      dsimp only [n]; rw [← Nat.card_eq_fintype_card, natCard_nodeOrbitLayer_eq_cycleCount]
    set L := ∑ ℓ ∈ Finset.Ico 1 t, ℓ * σ.cycleCount ℓ
    set M := t * σ.cycleCount (2 * t)
    have hfib : ∀ (a b c d : ℕ), Nat.card (Fiber t a b c d) ≤
        (n.choose a * (n - a).choose b * (n - a - b).choose c *
          (n - a - b - c).choose d) * ((2 * t * n) ^ a * n ^ b * L ^ c * M ^ d) :=
      fun a b c d ↦ by
        have hμ_R : ∀ x₁ : {μR : (Sym2 (nodeOrbitLayer σ t) → ℕ) × Finset (nodeOrbitLayer σ t) //
            IsRootedMultiPseudoforest μR.1 μR.2 ∧ (∑ e, μR.1 e) = a}, x₁.1.2.card = n - a :=
          fun ⟨⟨_, R⟩, hμR, ha⟩ ↦ by
            dsimp only at hμR ha ⊢
            have hs := hμR.card_roots_add_sum_eq
            dsimp only [n]; rw [ha] at hs; omega
        have hb1 : Nat.card (Fiber t a b c d) ≤
            (n.choose a * (2 * n) ^ a) * (t ^ a * ((n - a).choose b * (n ^ b *
              ((n - a - b).choose c * (L ^ c *
                ((n - a - b - c).choose d * M ^ d)))))) := by
          refine (natCard_sigma_le fun x₁ ↦ ?_).trans
            (Nat.mul_le_mul_right _ (natCard_rootedMultiPseudoforest_le a))
          rw [Nat.card_prod]
          refine Nat.mul_le_mul ((natCard_giantChoice_le σ t _).trans_eq (by rw [x₁.2.2])) ?_
          refine (natCard_sigma_le fun x₃ ↦ ?_).trans (Nat.mul_le_mul_right _ (by
            rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, hμ_R x₁]))
          rw [Nat.card_prod]
          refine Nat.mul_le_mul (by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
              (Finset.mem_powersetCard.mp x₃.2).2]) ?_
          refine (natCard_sigma_le fun x₄ ↦ ?_).trans (Nat.mul_le_mul_right _ (by
            rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
              card_sdiff_eq_sub (Finset.mem_powersetCard.mp x₃.2).1, hμ_R x₁,
              (Finset.mem_powersetCard.mp x₃.2).2]))
          rw [Nat.card_prod]
          refine Nat.mul_le_mul (by
            rw [Nat.card_pi]
            calc ∏ r : x₄.1, Nat.card (fwdBridgeCand σ t r.1)
                ≤ ∏ _ : x₄.1, L := Finset.prod_le_prod fun r _ ↦ by
                    rw [Nat.card_eq_finsetCard]; exact card_fwdBridgeCand_le σ t r.1
              _ = L ^ c := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                      (Finset.mem_powersetCard.mp x₄.2).2]) ?_
          refine (natCard_sigma_le fun x₅ ↦ ?_).trans (Nat.mul_le_mul_right _ (by
            rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
              card_sdiff_eq_sub (Finset.mem_powersetCard.mp x₄.2).1,
              card_sdiff_eq_sub (Finset.mem_powersetCard.mp x₃.2).1, hμ_R x₁,
              (Finset.mem_powersetCard.mp x₃.2).2, (Finset.mem_powersetCard.mp x₄.2).2]))
          rw [Nat.card_prod]
          have hp1 : Nat.card (PLift ((Even t ∨ b = 0) ∧ (2 * t ≤ k ∨ d = 0))) ≤ 1 :=
            Finite.card_le_one_iff_subsingleton.mpr inferInstance
          refine (Nat.mul_le_mul_left _ hp1).trans ?_
          rw [mul_one, Nat.card_pi]
          calc ∏ r : x₅.1, Nat.card (bwdBridgeCand σ t r.1)
              ≤ ∏ _ : x₅.1, M := Finset.prod_le_prod fun r _ ↦ by
                  rw [Nat.card_eq_finsetCard]; exact card_bwdBridgeCand_le σ ht r.1
            _ = M ^ d := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                    (Finset.mem_powersetCard.mp x₅.2).2]
        calc Nat.card (Fiber t a b c d)
            ≤ (n.choose a * (2 * n) ^ a) * (t ^ a * ((n - a).choose b * (n ^ b *
                ((n - a - b).choose c * (L ^ c *
                  ((n - a - b - c).choose d * M ^ d)))))) := hb1
          _ = (n.choose a * (n - a).choose b * (n - a - b).choose c *
                (n - a - b - c).choose d) *
                (((2 * n) ^ a * t ^ a) * n ^ b * L ^ c * M ^ d) := by ring
          _ = (n.choose a * (n - a).choose b * (n - a - b).choose c *
                (n - a - b - c).choose d) *
                ((2 * t * n) ^ a * n ^ b * L ^ c * M ^ d) := by
                rw [← mul_pow, show 2 * n * t = 2 * t * n by ring]
    let w : Fin 5 → ℝ
      | 0 => (2 * t * n : ℝ) * s ^ (2 * t)
      | 1 => if Even t then s ^ t * (n : ℝ) else 0
      | 2 => (L : ℝ) * s ^ (2 * t)
      | 3 => if 2 * t ≤ k then s ^ (4 * t) * (M : ℝ) else 0
      | 4 => 1
    have hw_nn : ∀ i : Fin 5, 0 ≤ w i := fun i ↦ by
      fin_cases i <;> dsimp [w] <;> positivity
    have hsum_code : (∑ y : Code t, s ^ (wt t y)) ≤ (∑ i : Fin 5, w i) ^ n := by
      rw [Fintype.sum_sigma, Finset.univ_eq_attach, Finset.sum_pow_eq_sum_piAntidiag]
      dsimp only [wt]
      simp_rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rw [Finset.sum_attach _ (fun (f : Fin 5 → ℕ) ↦
        (Nat.card (Fiber t (f 0) (f 1) (f 2) (f 3)) : ℝ) *
          s ^ (2 * t * f 0 + t * f 1 + 2 * t * f 2 + 4 * t * f 3))]
      refine Finset.sum_le_sum fun f hf ↦ ?_
      by_cases hcond : (Even t ∨ f 1 = 0) ∧ (2 * t ≤ k ∨ f 3 = 0)
      · have hle := hfib (f 0) (f 1) (f 2) (f 3)
        rw [choose_four_eq_multinomial (Finset.mem_piAntidiag.mp hf).1] at hle
        calc (Nat.card (Fiber t (f 0) (f 1) (f 2) (f 3)) : ℝ) *
              s ^ (2 * t * f 0 + t * f 1 + 2 * t * f 2 + 4 * t * f 3)
            ≤ ((Nat.multinomial Finset.univ f *
                ((2 * t * n) ^ f 0 * n ^ f 1 * L ^ f 2 * M ^ f 3) : ℕ) : ℝ) *
                s ^ (2 * t * f 0 + t * f 1 + 2 * t * f 2 + 4 * t * f 3) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (pow_nonneg hs0 _)
          _ = (Nat.multinomial Finset.univ f : ℝ) * ∏ i : Fin 5, w i ^ f i := by
              rw [Fin.prod_univ_five]; dsimp only [w]
              rw [ite_pow_eq_of_or _ hcond.1, ite_pow_eq_of_or _ hcond.2, one_pow]
              simp only [mul_pow, ← pow_mul]
              push_cast; rw [pow_add, pow_add, pow_add]; ring
      · have hEmp : IsEmpty (Fiber t (f 0) (f 1) (f 2) (f 3)) :=
          ⟨fun x ↦ hcond x.2.2.2.2.2.2.2.2.down⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw_nn i) _)
    refine hsum_code.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hw_nn i) ?_ _) |>.trans_eq
      (by rw [hn_eq])
    rw [Fin.sum_univ_five]; dsimp only [w]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hs2t_nn : (0 : ℝ) ≤ s ^ (2 * t) := pow_nonneg hs0 _
    have hIcc : ∑ ℓ ∈ Finset.Icc 1 t, (ℓ * σ.cycleCount ℓ : ℝ) = (t * n : ℝ) + (L : ℝ) := by
      rw [← Finset.insert_right_Ico ht, Finset.sum_insert Finset.right_notMem_Ico, hn_eq]
      dsimp only [L]; push_cast; ring
    rw [hIcc, hn_eq]; dsimp only [M]; push_cast; nlinarith

/-- **Theorem `thm:jk` (`eq:jk`, Section 5.4, `alg:pf`)**: generating-function upper bound for
short-orbit pseudoforests `orbitPseudoforestFinset σ k`. -/
theorem sum_orbitPseudoforests_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ H ∈ orbitPseudoforestFinset σ k,
        s ^ (2 * (have := Classical.decRel H.Adj; H.edgeFinset.card)) ≤
      ∏ m ∈ Finset.Icc 1 k,
        (1 + (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) +
          2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) +
          (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0)) ^
            (σ.cycleCount m) := by
  classical
  have hcard : ∀ H : SimpleGraph V, H.edgeFinset.card = H.edgeSet.ncard := fun H ↦ by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  simpa only [hcard] using sum_orbitPseudoforests_ncard_le σ k hs0 hs1

end OrbitGeneratingFunctions

end Papers.arxiv_2008_10097
