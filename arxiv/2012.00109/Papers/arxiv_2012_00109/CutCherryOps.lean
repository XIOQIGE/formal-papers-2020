module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Bai, Peter Erdos, Charles Semple,
   Mike Steel, "Defining phylogenetic networks using ancestral profiles", arXiv:2012.00109,
   https://arxiv.org/abs/2012.00109. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00109.CherryOps

/-!
# Reticulated-Cherry Cutting Operation (`cutReticulatedCherry`)

This module defines the single-step reticulated-cherry cutting operation (`cutReticulatedCherry`) on
`PhylogeneticNetwork` (`orchard2.tex`, Section 2), splitting cleanly into Type-I (where
`inDegree p_b = 2` so both `p_a` and `p_b` are suppressed) and Type-II (where `3 ≤ inDegree p_b` so
only `p_a` is suppressed), and proves its cardinality, degree, stack-arc, and path-count invariants.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

public section

section CutReticulatedCherry

variable {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) {a b : X}

private lemma degree_of_spliced_in' {P : V → Prop} [Fintype {v : V // P v}]
    {D : Digraph V} {D' : Digraph {v : V // P v}} (w : {v : V // P v})
    (e : {u : V // D.Adj u w.1} ≃ {u : {v : V // P v} // D'.Adj u w}) :
    D'.inDegree w = D.inDegree w.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun u : {v : V // P v} ↦ D'.Adj u w).card =
      Fintype.card {u : {v : V // P v} // D'.Adj u w} :=
    (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun u : V ↦ D.Adj u w.1).card =
      Fintype.card {u : V // D.Adj u w.1} :=
    (Fintype.card_subtype _).symm
  rw [h1, h2, ← Fintype.card_congr e]

private lemma degree_of_spliced_out' {P : V → Prop} [Fintype {v : V // P v}]
    {D : Digraph V} {D' : Digraph {v : V // P v}} (w : {v : V // P v})
    (e : {z : V // D.Adj w.1 z} ≃ {z : {v : V // P v} // D'.Adj w z}) :
    D'.outDegree w = D.outDegree w.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun z : {v : V // P v} ↦ D'.Adj w z).card =
      Fintype.card {z : {v : V // P v} // D'.Adj w z} :=
    (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun z : V ↦ D.Adj w.1 z).card =
      Fintype.card {z : V // D.Adj w.1 z} :=
    (Fintype.card_subtype _).symm
  rw [h1, h2, ← Fintype.card_congr e]

/-- Vertex subtype remaining after cutting a reticulated cherry `(a, b)`: always deletes `p_a`,
and deletes `p_b` as well iff `N.digraph.inDegree p_b = 2` (Type-I cut). -/
abbrev CutCherryVerts (N : PhylogeneticNetwork X V) (a b : X) : Type _ :=
  {v : V // v ≠ N.leafParent a ∧
    (N.digraph.inDegree (N.leafParent b) = 2 → v ≠ N.leafParent b)}

private lemma cutCherry_leaf_a_mem (h : N.IsReticulatedCherry a b) :
    N.leaf a ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → N.leaf a ≠ N.leafParent b) := by
  have hcard := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.1
  exact ⟨fun heq ↦ N.leafParent_notMem_range_leaf hcard a ⟨a, heq⟩,
    fun _ heq ↦ N.leafParent_notMem_range_leaf hcard b ⟨a, heq⟩⟩

private lemma cutCherry_leaf_b_mem (h : N.IsReticulatedCherry a b) :
    N.leaf b ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → N.leaf b ≠ N.leafParent b) := by
  have hcard := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.1
  exact ⟨fun heq ↦ N.leafParent_notMem_range_leaf hcard a ⟨b, heq⟩,
    fun _ heq ↦ N.leafParent_notMem_range_leaf hcard b ⟨b, heq⟩⟩

private lemma cutCherry_root_mem (h : N.IsReticulatedCherry a b) :
    N.root ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → N.root ≠ N.leafParent b) := by
  have ht := h.parent_a_isTreeVertex
  have hret := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.2.1
  exact ⟨ht.ne_root.symm, fun _ heq ↦ hret.ne_root heq.symm⟩

private lemma cutCherry_grandparent_a_mem (h : N.IsReticulatedCherry a b) :
    N.parent (N.leafParent a) ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 →
        N.parent (N.leafParent a) ≠ N.leafParent b) := by
  have ht := h.parent_a_isTreeVertex
  have hga := N.parent_adj ((N.isTreeVertex_iff).mp ht).1
  exact ⟨fun heq ↦ N.acyclic.isLoopless.not_adj_self _ (heq ▸ hga),
    fun _ heq ↦ h.grandparent_ne_parent_b heq⟩

private lemma existsUnique_otherParent_of_inDegree_eq_two (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    ∃! q : V, q ≠ N.leafParent a ∧ N.digraph.Adj q (N.leafParent b) := by
  classical
  have hab := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.2.2
  rw [Digraph.inDegree_eq_card_filter] at hin2
  have hmem : N.leafParent a ∈
      Finset.univ.filter (fun q ↦ N.digraph.Adj q (N.leafParent b)) := by simpa using hab
  have hcard1 : ((Finset.univ.filter (fun q ↦ N.digraph.Adj q (N.leafParent b))).erase
      (N.leafParent a)).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, hin2]
  rw [Finset.card_eq_one] at hcard1
  rcases hcard1 with ⟨q, hq⟩
  have hmq : q ∈ (Finset.univ.filter (fun u ↦ N.digraph.Adj u (N.leafParent b))).erase
      (N.leafParent a) := by
    rw [hq]; exact Finset.mem_singleton_self q
  rw [Finset.mem_erase, Finset.mem_filter] at hmq
  refine ⟨q, ⟨hmq.1, hmq.2.2⟩, fun z ⟨hza, hzb⟩ ↦ ?_⟩
  have hz_mem : z ∈ (Finset.univ.filter (fun u ↦ N.digraph.Adj u (N.leafParent b))).erase
      (N.leafParent a) :=
    Finset.mem_erase.mpr ⟨hza, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb⟩⟩
  rw [hq, Finset.mem_singleton] at hz_mem
  exact hz_mem

/-- The other parent `q ≠ p_a` of `p_b` when `inDegree p_b = 2` in a reticulated cherry
`(a, b)`. -/
noncomputable def cutCherryOtherParent (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) : V :=
  (existsUnique_otherParent_of_inDegree_eq_two N h hin2).choose

/-- The other parent `cutCherryOtherParent N h hin2` is distinct from `N.leafParent a`. -/
theorem cutCherryOtherParent_ne (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    cutCherryOtherParent N h hin2 ≠ N.leafParent a :=
  (existsUnique_otherParent_of_inDegree_eq_two N h hin2).choose_spec.1.1

/-- The other parent `cutCherryOtherParent N h hin2` is adjacent to `N.leafParent b`. -/
theorem cutCherryOtherParent_adj (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    N.digraph.Adj (cutCherryOtherParent N h hin2) (N.leafParent b) :=
  (existsUnique_otherParent_of_inDegree_eq_two N h hin2).choose_spec.1.2

/-- Any in-neighbor `q ≠ N.leafParent a` of `N.leafParent b` equals `cutCherryOtherParent` when
`inDegree (leafParent b) = 2`. -/
theorem eq_cutCherryOtherParent (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) {q : V}
    (hqa : q ≠ N.leafParent a) (hqb : N.digraph.Adj q (N.leafParent b)) :
    q = cutCherryOtherParent N h hin2 :=
  (existsUnique_otherParent_of_inDegree_eq_two N h hin2).choose_spec.2 q ⟨hqa, hqb⟩

/-- The other parent `cutCherryOtherParent N h hin2` is distinct from `N.leafParent b`. -/
theorem cutCherryOtherParent_ne_parent_b (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    cutCherryOtherParent N h hin2 ≠ N.leafParent b := by
  intro heq
  exact N.acyclic.isLoopless.not_adj_self _ (heq ▸ cutCherryOtherParent_adj N h hin2)

private lemma cutCherryOtherParent_mem (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    cutCherryOtherParent N h hin2 ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 →
        cutCherryOtherParent N h hin2 ≠ N.leafParent b) :=
  ⟨cutCherryOtherParent_ne N h hin2, fun _ ↦ cutCherryOtherParent_ne_parent_b N h hin2⟩

private lemma cutCherry_not_adj_grandparent_leaf (h : N.IsReticulatedCherry a b) :
    ¬ N.digraph.Adj (N.parent (N.leafParent a)) (N.leaf a) := by
  intro hadj
  have hcard := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.1
  have hpa := (N.adj_leaf_iff hcard).mp hadj
  have ht := h.parent_a_isTreeVertex
  have hga := N.parent_adj ((N.isTreeVertex_iff).mp ht).1
  exact N.acyclic.isLoopless.not_adj_self _ (hpa ▸ hga)

private lemma cutCherry_not_adj_otherParent_leaf_b (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    ¬ N.digraph.Adj (cutCherryOtherParent N h hin2) (N.leaf b) := by
  intro hadj
  have hcard := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.1
  have hpb := (N.adj_leaf_iff hcard).mp hadj
  have hadj_q := cutCherryOtherParent_adj N h hin2
  exact N.acyclic.isLoopless.not_adj_self _ (hpb ▸ hadj_q)

/-- Adjacency relation on `CutCherryVerts N a b` after cutting reticulated cherry `(a, b)`:
splices `(g_a, p_a, leaf a)` into `(g_a, leaf a)`, and when `inDegree p_b = 2`, also splices
`(q, p_b, leaf b)` into `(q, leaf b)` (`q` being the unique other parent of `p_b`). -/
def cutCherryAdj (h : N.IsReticulatedCherry a b) (u v : CutCherryVerts N a b) : Prop :=
  N.digraph.Adj u.1 v.1 ∨
    (u.1 = N.parent (N.leafParent a) ∧ v.1 = N.leaf a) ∨
    (∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
      u.1 = cutCherryOtherParent N h hin2 ∧ v.1 = N.leaf b)

/-- Digraph obtained after cutting reticulated cherry `(a, b)`. -/
def cutCherryDigraph (h : N.IsReticulatedCherry a b) : Digraph (CutCherryVerts N a b) where
  Adj := cutCherryAdj N h

theorem cutCherryDigraph_adj (h : N.IsReticulatedCherry a b) (u v : CutCherryVerts N a b) :
    (cutCherryDigraph N h).Adj u v ↔
      N.digraph.Adj u.1 v.1 ∨
        (u.1 = N.parent (N.leafParent a) ∧ v.1 = N.leaf a) ∨
        (∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
          u.1 = cutCherryOtherParent N h hin2 ∧ v.1 = N.leaf b) := .rfl

private lemma cutCherry_acyclic (h : N.IsReticulatedCherry a b) :
    (cutCherryDigraph N h).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro u hcyc
  have hcard := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.1
  have ht := h.parent_a_isTreeVertex
  have hstep : ∀ x y : CutCherryVerts N a b,
      (cutCherryDigraph N h).Adj x y → TransGen N.digraph.Adj x.1 y.1 := by
    intro x y hxy
    rcases hxy with h_old | ⟨hxg, hya⟩ | ⟨hin2, hxq, hyb⟩
    · exact TransGen.single h_old
    · rw [hxg, hya]
      exact TransGen.tail (TransGen.single (N.parent_adj ((N.isTreeVertex_iff).mp ht).1))
        (N.leafParent_adj hcard a)
    · rw [hxq, hyb]
      exact TransGen.tail (TransGen.single (cutCherryOtherParent_adj N h hin2))
        (N.leafParent_adj hcard b)
  have htrans : ∀ {w : CutCherryVerts N a b},
      TransGen (cutCherryDigraph N h).Adj u w → TransGen N.digraph.Adj u.1 w.1 := by
    intro w hw
    induction hw with
    | single hs => exact hstep _ _ hs
    | tail _ hs ih => exact TransGen.trans ih (hstep _ _ hs)
  exact N.acyclic.not_transGen_self u.1 (htrans hcyc)

private lemma retChild_of_parent_b (h : N.IsReticulatedCherry a b) :
    N.retChild (N.leafParent b) = N.leaf b := by
  have hret := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.2.1
  have hcard := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.1
  exact ((N.adj_iff_eq_retChild hret).mp (N.leafParent_adj hcard b)).symm

private lemma adj_parent_b_iff (h : N.IsReticulatedCherry a b) (w : V) :
    N.digraph.Adj (N.leafParent b) w ↔ w = N.leaf b := by
  have hret := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.2.2.1
  rw [N.adj_iff_eq_retChild hret, retChild_of_parent_b N h]

private lemma card_cutCherryVerts_gt_one (h : N.IsReticulatedCherry a b) :
    1 < @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) := by
  classical
  have hne_ab : (⟨N.leaf a, cutCherry_leaf_a_mem N h⟩ : CutCherryVerts N a b) ≠
      ⟨N.leaf b, cutCherry_leaf_b_mem N h⟩ := by
    intro heq
    have h1 := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h |>.1
    exact h1 (N.leaf.injective (congrArg Subtype.val heq))
  exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne_ab⟩

private noncomputable def cutCherryOutEquiv (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) :
    {z : V // N.digraph.Adj v.1 z} ≃
      {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj v z} := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hcard := h'.2.1
  have ht := h.parent_a_isTreeVertex
  have hga_adj : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent a) :=
    N.parent_adj ((N.isTreeVertex_iff).mp ht).1
  let toFunV : {z : V // N.digraph.Adj v.1 z} →
      {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj v z} :=
    fun z ↦
      if hwa : z.1 = N.leafParent a then
        ⟨⟨N.leaf a, cutCherry_leaf_a_mem N h⟩, (cutCherryDigraph_adj N h _ _).mpr (Or.inr (Or.inl
          ⟨N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1 (by
            have hz2 : N.digraph.Adj v.1 z.1 := z.2
            rwa [hwa] at hz2), rfl⟩))⟩
      else if hwb : z.1 = N.leafParent b ∧
          ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
            v.1 = cutCherryOtherParent N h hin2 then
        ⟨⟨N.leaf b, cutCherry_leaf_b_mem N h⟩,
          (cutCherryDigraph_adj N h _ _).mpr (Or.inr (Or.inr ⟨hwb.2.1, hwb.2.2, rfl⟩))⟩
      else
        ⟨⟨z.1, hwa, fun hin2 hwp ↦ by
            have hz2 : N.digraph.Adj v.1 z.1 := z.2
            rw [hwp] at hz2
            have hq := eq_cutCherryOtherParent N h hin2 v.2.1 hz2
            exact hwb ⟨hwp, hin2, hq⟩⟩, (cutCherryDigraph_adj N h _ _).mpr (Or.inl z.2)⟩
  let invFunV : {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj v z} →
      {z : V // N.digraph.Adj v.1 z} :=
    fun z ↦
      if hwa : z.1.1 = N.leaf a ∧ v.1 = N.parent (N.leafParent a) then
        ⟨N.leafParent a, by rw [hwa.2]; exact hga_adj⟩
      else if hwb : z.1.1 = N.leaf b ∧
          ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
            v.1 = cutCherryOtherParent N h hin2 then
        ⟨N.leafParent b, by rw [hwb.2.2]; exact cutCherryOtherParent_adj N h hwb.2.1⟩
      else
        ⟨z.1.1, by
          rcases (cutCherryDigraph_adj N h _ _).mp z.2 with h_old | ⟨hgp, ha⟩ | ⟨hin2, hq, hb⟩
          · exact h_old
          · exact absurd ⟨ha, hgp⟩ hwa
          · exact absurd ⟨hb, hin2, hq⟩ hwb⟩
  have hto_a : ∀ z : {z : V // N.digraph.Adj v.1 z},
      z.1 = N.leafParent a → (toFunV z).1.1 = N.leaf a := by
    intro z ha
    dsimp only [toFunV]
    simp [ha]
  have hto_b : ∀ z : {z : V // N.digraph.Adj v.1 z},
      z.1 ≠ N.leafParent a →
      z.1 = N.leafParent b →
      ∀ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
        v.1 = cutCherryOtherParent N h hin2 → (toFunV z).1.1 = N.leaf b := by
    intro z hna hb hin2 hq
    have hne : N.leafParent b ≠ N.leafParent a := hb ▸ hna
    dsimp only [toFunV]
    simp [hne, hb, hin2, hq]
  have hto_c : ∀ z : {z : V // N.digraph.Adj v.1 z},
      z.1 ≠ N.leafParent a →
      ¬ (z.1 = N.leafParent b ∧
          ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
            v.1 = cutCherryOtherParent N h hin2) →
      (toFunV z).1.1 = z.1 := by
    intro z hna hnb
    dsimp only [toFunV]
    simp [hna, hnb]
  have hinv_a : ∀ z : {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj v z},
      z.1.1 = N.leaf a → v.1 = N.parent (N.leafParent a) → (invFunV z).1 = N.leafParent a := by
    intro z ha hgp
    dsimp only [invFunV]
    simp [ha, hgp]
  have hinv_b : ∀ z : {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj v z},
      z.1.1 = N.leaf b →
      ∀ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
        v.1 = cutCherryOtherParent N h hin2 → (invFunV z).1 = N.leafParent b := by
    intro z hb hin2 hq
    have hne : b ≠ a := h'.1.symm
    dsimp only [invFunV]
    simp [hne, hb, hin2, hq]
  have hinv_c : ∀ z : {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj v z},
      ¬ (z.1.1 = N.leaf a ∧ v.1 = N.parent (N.leafParent a)) →
      ¬ (z.1.1 = N.leaf b ∧ ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
          v.1 = cutCherryOtherParent N h hin2) →
      (invFunV z).1 = z.1.1 := by
    intro z hna hnb
    dsimp only [invFunV]
    simp [hna, hnb]
  refine
    { toFun := toFunV
      invFun := invFunV
      left_inv := fun ⟨w, hvw⟩ ↦ Subtype.ext (by
        by_cases hwa : w = N.leafParent a
        · have hvw' : N.digraph.Adj v.1 w := hvw
          rw [hwa] at hvw'
          have hgp : v.1 = N.parent (N.leafParent a) :=
            N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1 hvw'
          exact (hinv_a (toFunV ⟨w, hvw⟩) (hto_a ⟨w, hvw⟩ hwa) hgp).trans hwa.symm
        · by_cases hwb : w = N.leafParent b ∧
              ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
                v.1 = cutCherryOtherParent N h hin2
          · exact (hinv_b (toFunV ⟨w, hvw⟩) (hto_b ⟨w, hvw⟩ hwa hwb.1 hwb.2.1 hwb.2.2)
              hwb.2.1 hwb.2.2).trans hwb.1.symm
          · have hto : (toFunV ⟨w, hvw⟩).1.1 = w := hto_c ⟨w, hvw⟩ hwa hwb
            have hna : ¬ (w = N.leaf a ∧ v.1 = N.parent (N.leafParent a)) := fun ⟨ha, _⟩ ↦ by
              have hvw' : N.digraph.Adj v.1 w := hvw
              rw [ha] at hvw'
              exact v.2.1 ((N.adj_leaf_iff hcard).mp hvw')
            have hnb : ¬ (w = N.leaf b ∧ ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
                v.1 = cutCherryOtherParent N h hin2) := fun ⟨hb, hin2, _⟩ ↦ by
              have hvw' : N.digraph.Adj v.1 w := hvw
              rw [hb] at hvw'
              exact v.2.2 hin2 ((N.adj_leaf_iff hcard).mp hvw')
            have hna' : ¬ ((toFunV ⟨w, hvw⟩).1.1 = N.leaf a ∧ v.1 = N.parent (N.leafParent a)) := by
              rwa [hto]
            have hnb' : ¬ ((toFunV ⟨w, hvw⟩).1.1 = N.leaf b ∧
                ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
                  v.1 = cutCherryOtherParent N h hin2) := by
              rwa [hto]
            exact (hinv_c (toFunV ⟨w, hvw⟩) hna' hnb').trans hto)
      right_inv := fun ⟨w, hvw⟩ ↦ Subtype.ext (Subtype.ext (by
        by_cases hwa : w.1 = N.leaf a ∧ v.1 = N.parent (N.leafParent a)
        · have hinv : (invFunV ⟨w, hvw⟩).1 = N.leafParent a := hinv_a ⟨w, hvw⟩ hwa.1 hwa.2
          exact (hto_a (invFunV ⟨w, hvw⟩) hinv).trans hwa.1.symm
        · by_cases hwb : w.1 = N.leaf b ∧
              ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
                v.1 = cutCherryOtherParent N h hin2
          · have hinv : (invFunV ⟨w, hvw⟩).1 = N.leafParent b :=
              hinv_b ⟨w, hvw⟩ hwb.1 hwb.2.1 hwb.2.2
            have hne_pa : (invFunV ⟨w, hvw⟩).1 ≠ N.leafParent a := fun hp ↦
              N.acyclic.isLoopless.not_adj_self _ ((hinv.symm.trans hp) ▸ h'.2.2.2)
            exact (hto_b (invFunV ⟨w, hvw⟩) hne_pa hinv hwb.2.1 hwb.2.2).trans hwb.1.symm
          · have hinv : (invFunV ⟨w, hvw⟩).1 = w.1 := hinv_c ⟨w, hvw⟩ hwa hwb
            have hna : (invFunV ⟨w, hvw⟩).1 ≠ N.leafParent a := fun hp ↦
              w.2.1 (hinv.symm.trans hp)
            have hnb : ¬ ((invFunV ⟨w, hvw⟩).1 = N.leafParent b ∧
                ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
                  v.1 = cutCherryOtherParent N h hin2) := fun ⟨hp, hin2, _⟩ ↦
              w.2.2 hin2 (hinv.symm.trans hp)
            exact (hto_c (invFunV ⟨w, hvw⟩) hna hnb).trans hinv)) }

/-- The phylogenetic network obtained from `N` by cutting a reticulated cherry `(a, b)`
(`orchard2.tex`, Section 2): deletes arc `(p_a, p_b)`, suppresses `p_a`, and suppresses `p_b` iff
`N.digraph.inDegree p_b = 2` (Type-I vs Type-II). -/
noncomputable def cutReticulatedCherry (h : N.IsReticulatedCherry a b) :
    @PhylogeneticNetwork X (CutCherryVerts N a b) (by classical exact inferInstance) := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hcard := h'.2.1
  have ht := h.parent_a_isTreeVertex
  have hga_adj : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent a) :=
    N.parent_adj ((N.isTreeVertex_iff).mp ht).1
  let _inst : Fintype (CutCherryVerts N a b) := inferInstance
  let newRoot : CutCherryVerts N a b := ⟨N.root, cutCherry_root_mem N h⟩
  let newLeaf : X ↪ CutCherryVerts N a b :=
    ⟨fun x ↦ ⟨N.leaf x,
        fun heq ↦ N.leafParent_notMem_range_leaf hcard a ⟨x, heq⟩,
        fun _ heq ↦ N.leafParent_notMem_range_leaf hcard b ⟨x, heq⟩⟩,
      fun x y hxy ↦ N.leaf.injective (congrArg Subtype.val hxy)⟩
  refine
    { digraph := cutCherryDigraph N h
      leaf := newLeaf
      root := newRoot
      nonempty_leaves := N.nonempty_leaves
      acyclic := cutCherry_acyclic N h
      root_inDegree := ?_
      root_outDegree := ?_
      leaf_inDegree := ?_
      leaf_outDegree := ?_
      internal_degree := ?_ }
  · -- root_inDegree
    rw [Digraph.inDegree_def, Set.ncard_eq_zero (s := _) (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    intro u hu
    change cutCherryAdj N h u newRoot at hu
    rcases hu with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
    · have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨u.1, h_old⟩
      have hr := N.root_inDegree
      omega
    · exact N.root_notMem_range_leaf_of_one_lt_card hcard ⟨a, ha.symm⟩
    · exact N.root_notMem_range_leaf_of_one_lt_card hcard ⟨b, hb.symm⟩
  · -- root_outDegree
    refine Or.inr ⟨?_, fun ⟨x, hx⟩ ↦
      N.root_notMem_range_leaf_of_one_lt_card hcard ⟨x, congrArg Subtype.val hx⟩⟩
    have hout_root : N.digraph.outDegree N.root = 2 := by
      rcases N.root_outDegree with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h1 (Nat.ne_of_gt hcard)
      · exact h2
    have heq := degree_of_spliced_out' (D := N.digraph) (D' := cutCherryDigraph N h) newRoot
      (cutCherryOutEquiv N h newRoot)
    exact heq.trans hout_root
  · -- leaf_inDegree
    intro x
    have hgt1 := card_cutCherryVerts_gt_one N h
    rw [ite_eq_right_iff.mpr (fun h1 ↦ by omega)]
    have hin1 := N.leafParent_inDegree_eq_one hcard x
    have hspliced : (cutCherryDigraph N h).inDegree (newLeaf x) =
        N.digraph.inDegree (newLeaf x).1 := by
      refine degree_of_spliced_in' (D := N.digraph) (D' := cutCherryDigraph N h) (newLeaf x) ?_
      by_cases hxa : x = a
      · have hpa : N.leafParent x = N.leafParent a := congrArg N.leafParent hxa
        refine
          { toFun := fun _ ↦
              ⟨⟨N.parent (N.leafParent a), cutCherry_grandparent_a_mem N h⟩,
                Or.inr (Or.inl ⟨rfl, congrArg N.leaf hxa⟩)⟩
            invFun := fun _ ↦
              ⟨N.leafParent a, by
                change N.digraph.Adj (N.leafParent a) (N.leaf x)
                rw [hxa]; exact N.leafParent_adj hcard a⟩
            left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by
              have hux := (N.adj_leaf_iff hcard).mp hu
              exact (hux.trans hpa).symm)
            right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Subtype.ext (by
              rcases hu with h_old | ⟨hgp, _⟩ | ⟨_, _, hb⟩
              · have hux := (N.adj_leaf_iff hcard).mp h_old
                exact absurd (hux.trans hpa) u.2.1
              · exact hgp.symm
              · exact absurd ((congrArg N.leaf hxa).symm.trans hb)
                  (fun heq ↦ h'.1 (N.leaf.injective heq)))) }
      · by_cases hxb : x = b
        · by_cases hin2 : N.digraph.inDegree (N.leafParent b) = 2
          · have hpb : N.leafParent x = N.leafParent b := congrArg N.leafParent hxb
            refine
              { toFun := fun _ ↦
                  ⟨⟨cutCherryOtherParent N h hin2, cutCherryOtherParent_mem N h hin2⟩,
                    Or.inr (Or.inr ⟨hin2, rfl, congrArg N.leaf hxb⟩)⟩
                invFun := fun _ ↦
                  ⟨N.leafParent b, by
                    change N.digraph.Adj (N.leafParent b) (N.leaf x)
                    rw [hxb]; exact N.leafParent_adj hcard b⟩
                left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by
                  have hux := (N.adj_leaf_iff hcard).mp hu
                  exact (hux.trans hpb).symm)
                right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Subtype.ext (by
                  rcases hu with h_old | ⟨_, ha⟩ | ⟨hin2', hq, _⟩
                  · have hux := (N.adj_leaf_iff hcard).mp h_old
                    exact absurd (hux.trans hpb) (u.2.2 hin2)
                  · exact absurd ((congrArg N.leaf hxb).symm.trans ha)
                      (fun heq ↦ h'.1 (N.leaf.injective heq).symm)
                  · have hpi : hin2' = hin2 := Subsingleton.elim _ _
                    subst hpi
                    exact hq.symm)) }
          · refine
              { toFun := fun ⟨u, hu⟩ ↦
                  ⟨⟨u, fun heq ↦ by
                      have hux := (N.adj_leaf_iff hcard).mp hu
                      have hpb_eq : N.leafParent a = N.leafParent b :=
                        heq.symm.trans (hux.trans (congrArg N.leafParent hxb))
                      exact N.acyclic.isLoopless.not_adj_self _ (hpb_eq ▸ h'.2.2.2),
                    fun hin2' _ ↦ absurd hin2' hin2⟩, Or.inl hu⟩
                invFun := fun ⟨u, hu⟩ ↦
                  ⟨u.1, by
                    rcases hu with h_old | ⟨_, ha⟩ | ⟨hin2', _⟩
                    · exact h_old
                    · exact absurd ((congrArg N.leaf hxb).symm.trans ha)
                        (fun heq ↦ h'.1 (N.leaf.injective heq).symm)
                    · exact absurd hin2' hin2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
        · refine
            { toFun := fun ⟨u, hu⟩ ↦
                ⟨⟨u, fun heq ↦ by
                    have hadj_a : N.digraph.Adj (N.leafParent a) (N.leaf x) := by
                      change N.digraph.Adj u (N.leaf x) at hu
                      rw [← heq]; exact hu
                    rcases (h.adj_parent_a_iff (N.leaf x)).mp hadj_a with ha | hpb
                    · exact hxa (N.leaf.injective ha)
                    · exact N.leafParent_notMem_range_leaf hcard b ⟨x, hpb⟩,
                  fun _ heq ↦ by
                    have hadj_b : N.digraph.Adj (N.leafParent b) (N.leaf x) := by
                      change N.digraph.Adj u (N.leaf x) at hu
                      rw [← heq]; exact hu
                    have hbx := (adj_parent_b_iff N h (N.leaf x)).mp hadj_b
                    exact hxb (N.leaf.injective hbx)⟩, Or.inl hu⟩
              invFun := fun ⟨u, hu⟩ ↦
                ⟨u.1, by
                  rcases hu with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
                  · exact h_old
                  · exact absurd (N.leaf.injective ha) hxa
                  · exact absurd (N.leaf.injective hb) hxb⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
    exact hspliced.trans hin1
  · -- leaf_outDegree
    intro x
    rw [Digraph.outDegree_def, Set.ncard_eq_zero (s := _) (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    intro w hw
    change cutCherryAdj N h (newLeaf x) w at hw
    rcases hw with h_old | ⟨hgp, _⟩ | ⟨hin2, hq, _⟩
    · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree x) w.1 h_old
    · have h0 := Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree x)
      have hgp' : (newLeaf x).1 = N.parent (N.leafParent a) := hgp
      change N.leaf x = N.parent (N.leafParent a) at hgp'
      exact h0 (N.leafParent a) (hgp' ▸ hga_adj)
    · have h0 := Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree x)
      have hq' : (newLeaf x).1 = cutCherryOtherParent N h hin2 := hq
      change N.leaf x = cutCherryOtherParent N h hin2 at hq'
      exact h0 (N.leafParent b) (hq' ▸ cutCherryOtherParent_adj N h hin2)
  · -- internal_degree
    intro v hv_root hv_leaf
    have hv_ne_rootN : v.1 ≠ N.root := fun hr ↦ hv_root (Subtype.ext hr)
    have hv_nonleafN : v.1 ∉ Set.range N.leaf := by
      rintro ⟨y, hy⟩
      exact hv_leaf ⟨y, Subtype.ext hy⟩
    have hout_eq : (cutCherryDigraph N h).outDegree v = N.digraph.outDegree v.1 :=
      degree_of_spliced_out' (D := N.digraph) (D' := cutCherryDigraph N h) v
        (cutCherryOutEquiv N h v)
    by_cases hvp : v.1 = N.leafParent b
    · have hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2 := fun hin2 ↦ v.2.2 hin2 hvp
      have hret_v := (N.isReticulation_iff).mp (hvp ▸ h'.2.2.1)
      have hin_eq : (cutCherryDigraph N h).inDegree v =
          N.digraph.inDegree (N.leafParent b) - 1 := by
        rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
        have hmem_pa : N.leafParent a ∈
            Finset.univ.filter (fun u : V ↦ N.digraph.Adj u (N.leafParent b)) := by
          simpa using h'.2.2.2
        have hcard_erase : ((Finset.univ.filter
              (fun u : V ↦ N.digraph.Adj u (N.leafParent b))).erase (N.leafParent a)).card =
            (Finset.univ.filter (fun u : V ↦ N.digraph.Adj u (N.leafParent b))).card - 1 :=
          Finset.card_erase_of_mem hmem_pa
        rw [← hcard_erase]
        refine Finset.card_nbij (fun u : CutCherryVerts N a b ↦ u.1) ?_
          (fun u₁ _ u₂ _ heq ↦ Subtype.ext heq) ?_
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_filter] at hu
          rcases hu.2 with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
          · rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter]
            have h_old' : N.digraph.Adj u.1 v.1 := h_old
            rw [hvp] at h_old'
            exact ⟨u.2.1, Finset.mem_univ _, h_old'⟩
          · exact absurd ⟨a, ha.symm⟩ hv_nonleafN
          · exact absurd ⟨b, hb.symm⟩ hv_nonleafN
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hu
          refine ⟨⟨u, hu.1, fun hin2' _ ↦ absurd hin2' hne2⟩, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          have hu_adj : N.digraph.Adj u (N.leafParent b) := hu.2.2
          rw [← hvp] at hu_adj
          exact ⟨Finset.mem_univ _, Or.inl hu_adj⟩
      rw [hin_eq, hout_eq]
      have h3 : 3 ≤ N.digraph.inDegree (N.leafParent b) := by
        have := hret_v.1
        rw [hvp] at this
        omega
      have hout1 : N.digraph.outDegree v.1 = 1 := hret_v.2
      exact Or.inr ⟨by omega, hout1⟩
    · have hin_eq : (cutCherryDigraph N h).inDegree v = N.digraph.inDegree v.1 := by
        refine degree_of_spliced_in' (D := N.digraph) (D' := cutCherryDigraph N h) v ?_
        refine
          { toFun := fun ⟨u, huv⟩ ↦
              ⟨⟨u, fun hua ↦ by
                  have hadj : N.digraph.Adj (N.leafParent a) v.1 := hua ▸ huv
                  rcases (h.adj_parent_a_iff v.1).mp hadj with ha | hb
                  · exact hv_nonleafN ⟨a, ha.symm⟩
                  · exact hvp hb,
                fun _ hub ↦ by
                  have hadj : N.digraph.Adj (N.leafParent b) v.1 := hub ▸ huv
                  have hvb := (adj_parent_b_iff N h v.1).mp hadj
                  exact hv_nonleafN ⟨b, hvb.symm⟩⟩, Or.inl huv⟩
            invFun := fun ⟨u, huv⟩ ↦
              ⟨u.1, by
                rcases huv with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
                · exact h_old
                · exact absurd ⟨a, ha.symm⟩ hv_nonleafN
                · exact absurd ⟨b, hb.symm⟩ hv_nonleafN⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hin_eq, hout_eq]
      exact N.internal_degree v.1 hv_ne_rootN hv_nonleafN

@[simp] theorem cutReticulatedCherry_leaf_val (h : N.IsReticulatedCherry a b) (x : X) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    ((cutReticulatedCherry N h).leaf x).1 = N.leaf x := by
  dsimp only [cutReticulatedCherry]
  rfl

@[simp] theorem cutReticulatedCherry_root_val (h : N.IsReticulatedCherry a b) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    (cutReticulatedCherry N h).root.1 = N.root := by
  dsimp only [cutReticulatedCherry]

theorem cutReticulatedCherry_card_lt :
    @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) <
      Fintype.card V := by
  classical
  have hmem : N.leafParent a ∉ Set.range (Subtype.val : CutCherryVerts N a b → V) := by
    rintro ⟨v, hv⟩
    exact v.2.1 hv
  exact @Fintype.card_lt_of_injective_of_notMem (CutCherryVerts N a b) V
    (Subtype.fintype _) _ Subtype.val Subtype.val_injective (N.leafParent a) hmem

theorem cutReticulatedCherry_card_typeI (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) + 2 =
      Fintype.card V := by
  classical
  have hne : N.leafParent a ≠ N.leafParent b :=
    fun heq ↦ N.acyclic.isLoopless.not_adj_self _
      (heq ▸ ((PhylogeneticNetwork.isReticulatedCherry_iff N).mp h).2.2.2)
  have h1 := Fintype.card_subtype_compl (fun v : V ↦
    v ∈ ({N.leafParent a, N.leafParent b} : Finset V))
  have hle : Fintype.card {v : V // v ∈ ({N.leafParent a, N.leafParent b} : Finset V)} ≤
      Fintype.card V :=
    Fintype.card_subtype_le _
  have hiff : ∀ v : V, v ∉ ({N.leafParent a, N.leafParent b} : Finset V) ↔
      v ≠ N.leafParent a ∧ (N.digraph.inDegree (N.leafParent b) = 2 → v ≠ N.leafParent b) := by
    intro v
    simp [Finset.mem_insert, Finset.mem_singleton, not_or, hin2]
  have hcard_eq : Fintype.card {v : V // v ∉ ({N.leafParent a, N.leafParent b} : Finset V)} =
      @Fintype.card (CutCherryVerts N a b) (Subtype.fintype _) :=
    Fintype.card_congr (Equiv.subtypeEquivRight hiff)
  have hpair : Fintype.card {v : V // v ∈ ({N.leafParent a, N.leafParent b} : Finset V)} = 2 := by
    rw [Fintype.card_coe]
    exact Finset.card_pair hne
  have hsub : @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) =
      @Fintype.card (CutCherryVerts N a b) (Subtype.fintype _) := by
    convert rfl
  omega

theorem cutReticulatedCherry_card_typeII
    (hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2) :
    @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) + 1 =
      Fintype.card V := by
  classical
  have h1 := Fintype.card_subtype_compl (fun v : V ↦ v = N.leafParent a)
  have hle : Fintype.card {v : V // v = N.leafParent a} ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  have hiff : ∀ v : V, ¬ (v = N.leafParent a) ↔
      v ≠ N.leafParent a ∧ (N.digraph.inDegree (N.leafParent b) = 2 → v ≠ N.leafParent b) := by
    intro v
    exact ⟨fun hv ↦ ⟨hv, fun h2 ↦ absurd h2 hne2⟩, fun hv ↦ hv.1⟩
  have hcard_eq : Fintype.card {v : V // ¬ (v = N.leafParent a)} =
      @Fintype.card (CutCherryVerts N a b) (Subtype.fintype _) :=
    Fintype.card_congr (Equiv.subtypeEquivRight hiff)
  have hsing : Fintype.card {v : V // v = N.leafParent a} = 1 :=
    Fintype.card_unique
  have hsub : @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) =
      @Fintype.card (CutCherryVerts N a b) (Subtype.fintype _) := by
    convert rfl
  omega

theorem cutReticulatedCherry_inDegree_eq_of_ne (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) (hv : v.1 ≠ N.leafParent b) (hv_nl : v.1 ∉ Set.range N.leaf) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    (cutReticulatedCherry N h).digraph.inDegree v = N.digraph.inDegree v.1 := by
  classical
  change (cutCherryDigraph N h).inDegree v = N.digraph.inDegree v.1
  refine degree_of_spliced_in' (D := N.digraph) (D' := cutCherryDigraph N h) v ?_
  refine
    { toFun := fun ⟨u, huv⟩ ↦
        ⟨⟨u, fun hua ↦ by
            have hadj : N.digraph.Adj (N.leafParent a) v.1 := hua ▸ huv
            rcases (h.adj_parent_a_iff v.1).mp hadj with ha | hpb
            · exact hv_nl ⟨a, ha.symm⟩
            · exact hv hpb,
          fun _ hub ↦ by
            have hadj : N.digraph.Adj (N.leafParent b) v.1 := hub ▸ huv
            have hvb := (adj_parent_b_iff N h v.1).mp hadj
            exact hv_nl ⟨b, hvb.symm⟩⟩, Or.inl huv⟩
      invFun := fun ⟨u, huv⟩ ↦
        ⟨u.1, by
          rcases huv with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
          · exact h_old
          · exact absurd ⟨a, ha.symm⟩ hv_nl
          · exact absurd ⟨b, hb.symm⟩ hv_nl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem cutReticulatedCherry_inDegree_parent_b (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) (hv : v.1 = N.leafParent b) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    (cutReticulatedCherry N h).digraph.inDegree v = N.digraph.inDegree (N.leafParent b) - 1 := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2 := fun hin2 ↦ v.2.2 hin2 hv
  change (cutCherryDigraph N h).inDegree v = N.digraph.inDegree (N.leafParent b) - 1
  rw [@Digraph.inDegree_eq_card_filter (CutCherryVerts N a b) _ (cutCherryDigraph N h) _ v]
  have hcard_sub :
      (Finset.univ.filter (fun u : CutCherryVerts N a b ↦ (cutCherryDigraph N h).Adj u v)).card =
        (Finset.univ.filter (fun u : V ↦ N.digraph.Adj u (N.leafParent b))).card - 1 := by
    have hmem_pa : N.leafParent a ∈
        Finset.univ.filter (fun u : V ↦ N.digraph.Adj u (N.leafParent b)) := by
      simpa using h'.2.2.2
    have hcard_erase : ((Finset.univ.filter (fun u : V ↦ N.digraph.Adj u (N.leafParent b))).erase
        (N.leafParent a)).card =
        (Finset.univ.filter (fun u : V ↦ N.digraph.Adj u (N.leafParent b))).card - 1 :=
      Finset.card_erase_of_mem hmem_pa
    rw [← hcard_erase]
    refine Finset.card_nbij (fun u : CutCherryVerts N a b ↦ u.1) ?_
      (fun u₁ _ u₂ _ heq ↦ Subtype.ext heq) ?_
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      rcases hu.2 with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
      · rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter]
        have h_old' : N.digraph.Adj u.1 v.1 := h_old
        rw [hv] at h_old'
        exact ⟨u.2.1, Finset.mem_univ _, h_old'⟩
      · exfalso
        exact N.leafParent_notMem_range_leaf h'.2.1 b ⟨a, (hv.symm.trans ha).symm⟩
      · exfalso
        exact N.leafParent_notMem_range_leaf h'.2.1 b ⟨b, (hv.symm.trans hb).symm⟩
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hu
      refine ⟨⟨u, hu.1, fun hin2' _ ↦ absurd hin2' hne2⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      have hu_adj : N.digraph.Adj u (N.leafParent b) := hu.2.2
      rw [← hv] at hu_adj
      exact ⟨Finset.mem_univ _, Or.inl hu_adj⟩
  exact hcard_sub.trans
    (congrArg (· - 1) (@Digraph.inDegree_eq_card_filter V _ N.digraph _ (N.leafParent b)).symm)

theorem cutReticulatedCherry_outDegree_eq (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    (cutReticulatedCherry N h).digraph.outDegree v = N.digraph.outDegree v.1 := by
  classical
  change (cutCherryDigraph N h).outDegree v = N.digraph.outDegree v.1
  exact degree_of_spliced_out' (D := N.digraph) (D' := cutCherryDigraph N h) v
    (cutCherryOutEquiv N h v)

theorem cutReticulatedCherry_isReticulation_iff (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    (cutReticulatedCherry N h).IsReticulation v ↔ N.IsReticulation v.1 := by
  classical
  rw [PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
    PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
    cutReticulatedCherry_outDegree_eq N h v]

private lemma pathCount_parent_b_eq_zero_of_ne (h : N.IsReticulatedCherry a b)
    {x : X} (hxb : x ≠ b) :
    pathCount N.acyclic (N.leafParent b) (N.leaf x) = 0 := by
  refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
  rcases ReflTransGen.cases_head hr with heq | ⟨c, hbc, hcx⟩
  · exact N.leafParent_notMem_range_leaf
      ((PhylogeneticNetwork.isReticulatedCherry_iff N).mp h).2.1 b ⟨x, heq.symm⟩
  · have hcb := (adj_parent_b_iff N h c).mp hbc
    subst hcb
    rcases ReflTransGen.cases_head hcx with heq | ⟨z, hbz, _⟩
    · exact hxb (N.leaf.injective heq.symm)
    · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) z hbz

private lemma pathCount_parent_a_eq (h : N.IsReticulatedCherry a b) (x : X) :
    pathCount N.acyclic (N.leafParent a) (N.leaf x) =
      pathCount N.acyclic (N.leaf a) (N.leaf x) +
        pathCount N.acyclic (N.leafParent b) (N.leaf x) := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hne_px : N.leafParent a ≠ N.leaf x := fun heq ↦
    N.leafParent_notMem_range_leaf h'.2.1 a ⟨x, heq.symm⟩
  rw [pathCount_rec N.acyclic hne_px]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent a) u) =
      {N.leaf a, N.leafParent b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact h.adj_parent_a_iff u
  rw [hchildren]
  exact Finset.sum_pair (fun heq ↦ N.leafParent_notMem_range_leaf h'.2.1 b ⟨a, heq⟩)

private lemma pathCount_parent_b_eq (h : N.IsReticulatedCherry a b) (x : X) :
    pathCount N.acyclic (N.leafParent b) (N.leaf x) =
      pathCount N.acyclic (N.leaf b) (N.leaf x) := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hne_px : N.leafParent b ≠ N.leaf x := fun heq ↦
    N.leafParent_notMem_range_leaf h'.2.1 b ⟨x, heq.symm⟩
  rw [pathCount_rec N.acyclic hne_px]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent b) u) =
      {N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact adj_parent_b_iff N h u
  rw [hchildren, Finset.sum_singleton]

private noncomputable def cutCherryOutMap (h : N.IsReticulatedCherry a b)
    (w c : CutCherryVerts N a b) : V := by
  classical
  exact
    if c.1 = N.leaf a ∧ w.1 = N.parent (N.leafParent a) then
      N.leafParent a
    else if _ : c.1 = N.leaf b ∧
        ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
          w.1 = cutCherryOtherParent N h hin2 then
      N.leafParent b
    else c.1

private lemma cutCherryOutMap_eq_a (h : N.IsReticulatedCherry a b)
    {w c : CutCherryVerts N a b} (ha : c.1 = N.leaf a ∧ w.1 = N.parent (N.leafParent a)) :
    cutCherryOutMap N h w c = N.leafParent a := by
  classical
  dsimp only [cutCherryOutMap]
  rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd ha h1)]

private lemma cutCherryOutMap_eq_b (h : N.IsReticulatedCherry a b)
    {w c : CutCherryVerts N a b}
    (hna : ¬ (c.1 = N.leaf a ∧ w.1 = N.parent (N.leafParent a)))
    (hb : ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
        c.1 = N.leaf b ∧ w.1 = cutCherryOtherParent N h hin2) :
    cutCherryOutMap N h w c = N.leafParent b := by
  classical
  dsimp only [cutCherryOutMap]
  have hb' : c.1 = N.leaf b ∧
      ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
        w.1 = cutCherryOtherParent N h hin2 := ⟨hb.2.1, hb.1, hb.2.2⟩
  rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hna),
    dite_eq_left_of_eq_true (eq_true hb')]

private lemma cutCherryOutMap_eq_self (h : N.IsReticulatedCherry a b)
    {w c : CutCherryVerts N a b}
    (hna : ¬ (c.1 = N.leaf a ∧ w.1 = N.parent (N.leafParent a)))
    (hnb : ¬ ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
        c.1 = N.leaf b ∧ w.1 = cutCherryOtherParent N h hin2) :
    cutCherryOutMap N h w c = c.1 := by
  classical
  dsimp only [cutCherryOutMap]
  have hnb' : ¬ (c.1 = N.leaf b ∧
      ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
        w.1 = cutCherryOtherParent N h hin2) := fun ⟨hc, hin2, hq⟩ ↦ hnb ⟨hin2, hc, hq⟩
  rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hna),
    dite_eq_right_iff.mpr (fun h2 ↦ absurd h2 hnb')]

private lemma cutCherryOutEquiv_apply_val_a (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) (z : {z : V // N.digraph.Adj v.1 z}) (hz : z.1 = N.leafParent a) :
    ((cutCherryOutEquiv N h v z).1).1 = N.leaf a := by
  classical
  dsimp only [cutCherryOutEquiv, Equiv.coe_fn_mk]
  simp [hz]

private lemma cutCherryOutEquiv_apply_val_b (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) (z : {z : V // N.digraph.Adj v.1 z})
    (hza : z.1 ≠ N.leafParent a)
    (hzb : z.1 = N.leafParent b ∧
      ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
        v.1 = cutCherryOtherParent N h hin2) :
    ((cutCherryOutEquiv N h v z).1).1 = N.leaf b := by
  classical
  have hne : N.leafParent b ≠ N.leafParent a := hzb.1 ▸ hza
  dsimp only [cutCherryOutEquiv, Equiv.coe_fn_mk]
  simp [hne, hzb]

private lemma cutCherryOutEquiv_apply_val_self (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) (z : {z : V // N.digraph.Adj v.1 z})
    (hza : z.1 ≠ N.leafParent a)
    (hzb : ¬ (z.1 = N.leafParent b ∧
      ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
        v.1 = cutCherryOtherParent N h hin2)) :
    ((cutCherryOutEquiv N h v z).1).1 = z.1 := by
  classical
  dsimp only [cutCherryOutEquiv, Equiv.coe_fn_mk]
  simp [hza, hzb]

private lemma cutCherryOutMap_eq_symm_val (h : N.IsReticulatedCherry a b)
    (w : CutCherryVerts N a b) {c : CutCherryVerts N a b}
    (hwc : (cutCherryDigraph N h).Adj w c) :
    cutCherryOutMap N h w c = ((cutCherryOutEquiv N h w).symm ⟨c, hwc⟩).1 := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hcard := h'.2.1
  have ht := h.parent_a_isTreeVertex
  set z := (cutCherryOutEquiv N h w).symm ⟨c, hwc⟩
  have hz_eq : (cutCherryOutEquiv N h w) z = ⟨c, hwc⟩ :=
    (cutCherryOutEquiv N h w).apply_symm_apply _
  have hcz : ((cutCherryOutEquiv N h w z).1).1 = c.1 := congrArg (fun x ↦ x.1.1) hz_eq
  have hzd : N.digraph.Adj w.1 z.1 := z.2
  by_cases hza : z.1 = N.leafParent a
  · have hca : c.1 = N.leaf a := hcz.symm.trans (cutCherryOutEquiv_apply_val_a N h w z hza)
    have hzd' : N.digraph.Adj w.1 z.1 := hzd
    rw [hza] at hzd'
    have hgp : w.1 = N.parent (N.leafParent a) :=
      N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1 hzd'
    exact (cutCherryOutMap_eq_a N h ⟨hca, hgp⟩).trans hza.symm
  · by_cases hzb : z.1 = N.leafParent b ∧
        ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
          w.1 = cutCherryOtherParent N h hin2
    · have hcb : c.1 = N.leaf b :=
        hcz.symm.trans (cutCherryOutEquiv_apply_val_b N h w z hza hzb)
      have hna : ¬ (c.1 = N.leaf a ∧ w.1 = N.parent (N.leafParent a)) := fun ⟨ha, _⟩ ↦
        h'.1 (N.leaf.injective (ha.symm.trans hcb))
      exact (cutCherryOutMap_eq_b N h hna ⟨hzb.2.1, hcb, hzb.2.2⟩).trans hzb.1.symm
    · have hcz' : c.1 = z.1 := hcz.symm.trans (cutCherryOutEquiv_apply_val_self N h w z hza hzb)
      have hna : ¬ (c.1 = N.leaf a ∧ w.1 = N.parent (N.leafParent a)) := fun ⟨ha, _⟩ ↦ by
        have hzd' : N.digraph.Adj w.1 z.1 := hzd
        rw [← hcz', ha] at hzd'
        have hwa : w.1 = N.leafParent a := (N.adj_leaf_iff hcard).mp hzd'
        exact w.2.1 hwa
      have hnb : ¬ ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
          c.1 = N.leaf b ∧ w.1 = cutCherryOtherParent N h hin2 := fun ⟨hin2, hb, _⟩ ↦ by
        have hzd' : N.digraph.Adj w.1 z.1 := hzd
        rw [← hcz', hb] at hzd'
        have hwb : w.1 = N.leafParent b := (N.adj_leaf_iff hcard).mp hzd'
        exact w.2.2 hin2 hwb
      exact (cutCherryOutMap_eq_self N h hna hnb).trans hcz'

theorem cutReticulatedCherry_pathCount_ne (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) {x : X} (hxb : x ≠ b) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    pathCount (cutReticulatedCherry N h).acyclic v ((cutReticulatedCherry N h).leaf x) =
      pathCount N.acyclic v.1 (N.leaf x) := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hcard := h'.2.1
  have ht := h.parent_a_isTreeVertex
  have hga_adj : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent a) :=
    N.parent_adj ((N.isTreeVertex_iff).mp ht).1
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let dist : V → ℕ := fun w ↦ Fintype.card V - (e w).1
  have hrec : ∀ k : ℕ, ∀ w : CutCherryVerts N a b, dist w.1 = k →
      pathCount (cutReticulatedCherry N h).acyclic w ((cutReticulatedCherry N h).leaf x) =
        pathCount N.acyclic w.1 (N.leaf x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hwk
      by_cases hw_leaf : w.1 ∈ Set.range N.leaf
      · rcases hw_leaf with ⟨y, hy⟩
        by_cases hyx : y = x
        · have hw_eq : w = (cutReticulatedCherry N h).leaf x :=
            Subtype.ext (hy.symm.trans ((congrArg N.leaf hyx).trans
              (cutReticulatedCherry_leaf_val N h x).symm))
          rw [hw_eq, pathCount_self, cutReticulatedCherry_leaf_val, pathCount_self]
        · have hnot1 : ¬ ReflTransGen (cutReticulatedCherry N h).digraph.Adj w
              ((cutReticulatedCherry N h).leaf x) := by
            intro hr
            rcases ReflTransGen.cases_head hr with heq | ⟨c, hwc, _⟩
            · have hval : N.leaf y = N.leaf x :=
                hy.trans ((congrArg Subtype.val heq).trans (cutReticulatedCherry_leaf_val N h x))
              exact hyx (N.leaf.injective hval)
            · have hw_l : w = (cutReticulatedCherry N h).leaf y :=
                Subtype.ext (hy.symm.trans (cutReticulatedCherry_leaf_val N h y).symm)
              have hw0 : (cutReticulatedCherry N h).digraph.outDegree w = 0 := by
                rw [hw_l]; exact (cutReticulatedCherry N h).leaf_outDegree y
              exact Digraph.outDegree_eq_zero_iff.mp hw0 c hwc
          have hnot2 : ¬ ReflTransGen N.digraph.Adj w.1 (N.leaf x) := by
            intro hr
            rcases ReflTransGen.cases_head hr with heq | ⟨c, hwc, _⟩
            · exact hyx (N.leaf.injective (hy.trans heq))
            · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y) c (hy ▸ hwc)
          rw [pathCount_eq_zero_of_not_reflTransGen _ hnot1,
            pathCount_eq_zero_of_not_reflTransGen _ hnot2]
      · have hne_cut : w ≠ (cutReticulatedCherry N h).leaf x := by
          intro heq
          exact hw_leaf ⟨x, (cutReticulatedCherry_leaf_val N h x).symm.trans
            (congrArg Subtype.val heq.symm)⟩
        have hne_orig : w.1 ≠ N.leaf x := fun heq ↦ hw_leaf ⟨x, heq.symm⟩
        rw [pathCount_rec (cutReticulatedCherry N h).acyclic hne_cut,
          pathCount_rec N.acyclic hne_orig]
        have hf_map : ∀ c ∈ Finset.univ.filter (fun c : CutCherryVerts N a b ↦
            (cutReticulatedCherry N h).digraph.Adj w c),
            cutCherryOutMap N h w c ∈ Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u) := by
          intro c hc_mem
          rw [Finset.mem_filter] at hc_mem ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [cutCherryOutMap_eq_symm_val N h w hc_mem.2]
          exact ((cutCherryOutEquiv N h w).symm ⟨c, hc_mem.2⟩).2
        refine Finset.sum_nbij (cutCherryOutMap N h w) hf_map ?_ ?_ ?_
        · intro c₁ hc₁ c₂ hc₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
          let z₁ : {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj w z} := ⟨c₁, hc₁.2⟩
          let z₂ : {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj w z} := ⟨c₂, hc₂.2⟩
          have heq' : ((cutCherryOutEquiv N h w).symm z₁).1 =
              ((cutCherryOutEquiv N h w).symm z₂).1 := by
            rw [← cutCherryOutMap_eq_symm_val N h w hc₁.2,
              ← cutCherryOutMap_eq_symm_val N h w hc₂.2]
            exact heq
          exact congrArg Subtype.val ((cutCherryOutEquiv N h w).symm.injective (Subtype.ext heq'))
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_filter] at hu
          let z := cutCherryOutEquiv N h w ⟨u, hu.2⟩
          refine ⟨z.1, ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, z.2⟩
          · rw [cutCherryOutMap_eq_symm_val N h w z.2]
            exact congrArg Subtype.val ((cutCherryOutEquiv N h w).left_inv ⟨u, hu.2⟩)
        · intro c hc_mem
          rw [Finset.mem_filter] at hc_mem
          have hadj : (cutCherryDigraph N h).Adj w c := hc_mem.2
          have hwc : dist c.1 < k := by
            rcases hadj with h_old | ⟨hgp, ha⟩ | ⟨hin2, hq, hb⟩
            · have he_lt : (e w.1).1 < (e c.1).1 := he h_old
              have hb' : (e c.1).1 < Fintype.card V := (e c.1).2
              dsimp only [dist] at hwk ⊢; omega
            · have he_lt : (e w.1).1 < (e c.1).1 :=
                lt_trans (he (hgp ▸ hga_adj)) (he (ha ▸ N.leafParent_adj hcard a))
              have hb' : (e c.1).1 < Fintype.card V := (e c.1).2
              dsimp only [dist] at hwk ⊢; omega
            · have he_lt : (e w.1).1 < (e c.1).1 :=
                lt_trans (he (hq ▸ cutCherryOtherParent_adj N h hin2))
                  (he (hb ▸ N.leafParent_adj hcard b))
              have hb' : (e c.1).1 < Fintype.card V := (e c.1).2
              dsimp only [dist] at hwk ⊢; omega
          rw [ih (dist c.1) hwc c rfl]
          by_cases hwa : c.1 = N.leaf a ∧ w.1 = N.parent (N.leafParent a)
          · rw [cutCherryOutMap_eq_a N h hwa, hwa.1, pathCount_parent_a_eq N h x,
              pathCount_parent_b_eq_zero_of_ne N h hxb, Nat.add_zero]
          · by_cases hwb : ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
                c.1 = N.leaf b ∧ w.1 = cutCherryOtherParent N h hin2
            · rw [cutCherryOutMap_eq_b N h hwa hwb, hwb.2.1, pathCount_parent_b_eq N h x]
            · rw [cutCherryOutMap_eq_self N h hwa hwb]
  exact hrec (dist v.1) v rfl

theorem cutReticulatedCherry_pathCount_b_of_notMem_range_leaf (h : N.IsReticulatedCherry a b)
    (v : CutCherryVerts N a b) (hv : v.1 ∉ Set.range N.leaf) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    pathCount (cutReticulatedCherry N h).acyclic v ((cutReticulatedCherry N h).leaf b) +
        pathCount N.acyclic v.1 (N.leaf a) =
      pathCount N.acyclic v.1 (N.leaf b) := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hcard := h'.2.1
  have ht := h.parent_a_isTreeVertex
  have hga_adj : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent a) :=
    N.parent_adj ((N.isTreeVertex_iff).mp ht).1
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let dist : V → ℕ := fun w ↦ Fintype.card V - (e w).1
  have hrec : ∀ k : ℕ, ∀ w : CutCherryVerts N a b, dist w.1 = k →
      pathCount (cutReticulatedCherry N h).acyclic w ((cutReticulatedCherry N h).leaf b) +
          (if w.1 = N.leaf a then 0 else pathCount N.acyclic w.1 (N.leaf a)) =
        pathCount N.acyclic w.1 (N.leaf b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hwk
      by_cases hw_leaf : w.1 ∈ Set.range N.leaf
      · rcases hw_leaf with ⟨y, hy⟩
        by_cases hyb : y = b
        · have hw_eq : w = (cutReticulatedCherry N h).leaf b :=
            Subtype.ext (hy.symm.trans ((congrArg N.leaf hyb).trans
              (cutReticulatedCherry_leaf_val N h b).symm))
          have hna : ¬ ReflTransGen N.digraph.Adj w.1 (N.leaf a) := by
            intro hr
            rcases ReflTransGen.cases_head hr with heq | ⟨c, hwc, _⟩
            · exact h'.1 (hyb ▸ N.leaf.injective (heq.symm.trans hy.symm))
            · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y) c (hy ▸ hwc)
          rw [hw_eq, pathCount_self, cutReticulatedCherry_leaf_val, pathCount_self]
          have hzero :
              (if N.leaf b = N.leaf a then 0 else pathCount N.acyclic (N.leaf b) (N.leaf a)) =
                0 := by
            have hba_ne : N.leaf b ≠ N.leaf a := fun heq ↦ h'.1 (N.leaf.injective heq).symm
            rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hba_ne)]
            rw [← hyb, hy]
            exact pathCount_eq_zero_of_not_reflTransGen _ hna
          rw [hzero]
        · have hnot1 : ¬ ReflTransGen (cutReticulatedCherry N h).digraph.Adj w
              ((cutReticulatedCherry N h).leaf b) := by
            intro hr
            rcases ReflTransGen.cases_head hr with heq | ⟨c, hwc, _⟩
            · have hval : N.leaf y = N.leaf b :=
                hy.trans ((congrArg Subtype.val heq).trans (cutReticulatedCherry_leaf_val N h b))
              exact hyb (N.leaf.injective hval)
            · have hw_l : w = (cutReticulatedCherry N h).leaf y :=
                Subtype.ext (hy.symm.trans (cutReticulatedCherry_leaf_val N h y).symm)
              have hw0 : (cutReticulatedCherry N h).digraph.outDegree w = 0 := by
                rw [hw_l]; exact (cutReticulatedCherry N h).leaf_outDegree y
              exact Digraph.outDegree_eq_zero_iff.mp hw0 c hwc
          have hnot2 : ¬ ReflTransGen N.digraph.Adj w.1 (N.leaf b) := by
            intro hr
            rcases ReflTransGen.cases_head hr with heq | ⟨c, hwc, _⟩
            · exact hyb (N.leaf.injective (hy.trans heq))
            · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y) c (hy ▸ hwc)
          rw [pathCount_eq_zero_of_not_reflTransGen _ hnot1,
            pathCount_eq_zero_of_not_reflTransGen _ hnot2]
          by_cases hya : y = a
          · have hw_a : w.1 = N.leaf a := hy.symm.trans (congrArg N.leaf hya)
            rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd hw_a h1)]
          · have hw_na : w.1 ≠ N.leaf a := fun heq ↦
              hya (N.leaf.injective (hy.trans heq))
            have hna : ¬ ReflTransGen N.digraph.Adj w.1 (N.leaf a) := by
              intro hr
              rcases ReflTransGen.cases_head hr with heq | ⟨c, hwc, _⟩
              · exact hw_na heq
              · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y) c (hy ▸ hwc)
            rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hw_na),
              pathCount_eq_zero_of_not_reflTransGen _ hna]
      · have hw_na : w.1 ≠ N.leaf a := fun heq ↦ hw_leaf ⟨a, heq.symm⟩
        rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hw_na)]
        have hne_cut : w ≠ (cutReticulatedCherry N h).leaf b := by
          intro heq
          exact hw_leaf ⟨b, (cutReticulatedCherry_leaf_val N h b).symm.trans
            (congrArg Subtype.val heq.symm)⟩
        have hne_orig_b : w.1 ≠ N.leaf b := fun heq ↦ hw_leaf ⟨b, heq.symm⟩
        have hne_orig_a : w.1 ≠ N.leaf a := hw_na
        rw [pathCount_rec (cutReticulatedCherry N h).acyclic hne_cut,
          pathCount_rec N.acyclic hne_orig_b, pathCount_rec N.acyclic hne_orig_a]
        have hf_map : ∀ c ∈ Finset.univ.filter (fun c : CutCherryVerts N a b ↦
            (cutReticulatedCherry N h).digraph.Adj w c),
            cutCherryOutMap N h w c ∈ Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u) := by
          intro c hc_mem
          rw [Finset.mem_filter] at hc_mem ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [cutCherryOutMap_eq_symm_val N h w hc_mem.2]
          exact ((cutCherryOutEquiv N h w).symm ⟨c, hc_mem.2⟩).2
        have hinj : ∀ c₁ ∈ (Finset.univ.filter (fun c : CutCherryVerts N a b ↦
              (cutReticulatedCherry N h).digraph.Adj w c) : Set (CutCherryVerts N a b)),
            ∀ c₂ ∈ (Finset.univ.filter (fun c : CutCherryVerts N a b ↦
              (cutReticulatedCherry N h).digraph.Adj w c) : Set (CutCherryVerts N a b)),
            cutCherryOutMap N h w c₁ = cutCherryOutMap N h w c₂ → c₁ = c₂ := by
          intro c₁ hc₁ c₂ hc₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
          let z₁ : {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj w z} := ⟨c₁, hc₁.2⟩
          let z₂ : {z : CutCherryVerts N a b // (cutCherryDigraph N h).Adj w z} := ⟨c₂, hc₂.2⟩
          have heq' : ((cutCherryOutEquiv N h w).symm z₁).1 =
              ((cutCherryOutEquiv N h w).symm z₂).1 := by
            rw [← cutCherryOutMap_eq_symm_val N h w hc₁.2,
              ← cutCherryOutMap_eq_symm_val N h w hc₂.2]
            exact heq
          exact congrArg Subtype.val ((cutCherryOutEquiv N h w).symm.injective (Subtype.ext heq'))
        have hsurj : ∀ u ∈ (Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u) : Set V),
            ∃ c ∈ Finset.univ.filter (fun c : CutCherryVerts N a b ↦
              (cutReticulatedCherry N h).digraph.Adj w c), cutCherryOutMap N h w c = u := by
          intro u hu
          rw [Finset.mem_coe, Finset.mem_filter] at hu
          let z := cutCherryOutEquiv N h w ⟨u, hu.2⟩
          refine ⟨z.1, ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, z.2⟩
          · rw [cutCherryOutMap_eq_symm_val N h w z.2]
            exact congrArg Subtype.val ((cutCherryOutEquiv N h w).left_inv ⟨u, hu.2⟩)
        let lhs1 := ∑ c ∈ Finset.univ.filter (fun c : CutCherryVerts N a b ↦
            (cutReticulatedCherry N h).digraph.Adj w c),
            pathCount (cutReticulatedCherry N h).acyclic c ((cutReticulatedCherry N h).leaf b)
        let lhs2 := ∑ u ∈ Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u),
            pathCount N.acyclic u (N.leaf a)
        let rhs := ∑ u ∈ Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u),
            pathCount N.acyclic u (N.leaf b)
        have hsum_cut : lhs1 = ∑ u ∈ Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u),
            (pathCount N.acyclic u (N.leaf b) - pathCount N.acyclic u (N.leaf a)) := by
          change (∑ c ∈ Finset.univ.filter (fun c : CutCherryVerts N a b ↦
              (cutReticulatedCherry N h).digraph.Adj w c),
              pathCount (cutReticulatedCherry N h).acyclic c
                ((cutReticulatedCherry N h).leaf b)) = _
          refine Finset.sum_nbij (cutCherryOutMap N h w) hf_map hinj hsurj ?_
          intro c hc_mem
          rw [Finset.mem_filter] at hc_mem
          have hadj : (cutCherryDigraph N h).Adj w c := hc_mem.2
          have hwc : dist c.1 < k := by
            rcases hadj with h_old | ⟨hgp, ha⟩ | ⟨hin2, hq, hb⟩
            · have he_lt : (e w.1).1 < (e c.1).1 := he h_old
              have hb' : (e c.1).1 < Fintype.card V := (e c.1).2
              dsimp only [dist] at hwk ⊢; omega
            · have he_lt : (e w.1).1 < (e c.1).1 :=
                lt_trans (he (hgp ▸ hga_adj)) (he (ha ▸ N.leafParent_adj hcard a))
              have hb' : (e c.1).1 < Fintype.card V := (e c.1).2
              dsimp only [dist] at hwk ⊢; omega
            · have he_lt : (e w.1).1 < (e c.1).1 :=
                lt_trans (he (hq ▸ cutCherryOtherParent_adj N h hin2))
                  (he (hb ▸ N.leafParent_adj hcard b))
              have hb' : (e c.1).1 < Fintype.card V := (e c.1).2
              dsimp only [dist] at hwk ⊢; omega
          have ih_c := ih (dist c.1) hwc c rfl
          by_cases hwa : c.1 = N.leaf a ∧ w.1 = N.parent (N.leafParent a)
          · rw [cutCherryOutMap_eq_a N h hwa]
            have h0_c : pathCount (cutReticulatedCherry N h).acyclic c
                ((cutReticulatedCherry N h).leaf b) = 0 := by
              refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
              rcases ReflTransGen.cases_head hr with heq | ⟨z, hcz, _⟩
              · have hval : N.leaf a = N.leaf b :=
                  hwa.1.symm.trans ((congrArg Subtype.val heq).trans
                    (cutReticulatedCherry_leaf_val N h b))
                exact h'.1 (N.leaf.injective hval)
              · have hc_l : c = (cutReticulatedCherry N h).leaf a :=
                  Subtype.ext (hwa.1.trans (cutReticulatedCherry_leaf_val N h a).symm)
                exact Digraph.outDegree_eq_zero_iff.mp ((cutReticulatedCherry N h).leaf_outDegree a)
                  z (hc_l ▸ hcz)
            rw [h0_c, pathCount_parent_a_eq N h b, pathCount_parent_a_eq N h a,
              pathCount_self, pathCount_parent_b_eq N h a]
            have hba_zero : pathCount N.acyclic (N.leaf b) (N.leaf a) = 0 := by
              refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
              rcases ReflTransGen.cases_head hr with heq | ⟨z, hbz, _⟩
              · exact h'.1 (N.leaf.injective heq).symm
              · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) z hbz
            have hab_zero : pathCount N.acyclic (N.leaf a) (N.leaf b) = 0 := by
              refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
              rcases ReflTransGen.cases_head hr with heq | ⟨z, haz, _⟩
              · exact h'.1 (N.leaf.injective heq)
              · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree a) z haz
            rw [hba_zero, hab_zero, pathCount_parent_b_eq N h b, pathCount_self]
          · by_cases hwb : ∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
                c.1 = N.leaf b ∧ w.1 = cutCherryOtherParent N h hin2
            · rw [cutCherryOutMap_eq_b N h hwa hwb]
              have hc_l : c = (cutReticulatedCherry N h).leaf b :=
                Subtype.ext (hwb.2.1.trans (cutReticulatedCherry_leaf_val N h b).symm)
              rw [hc_l, pathCount_self, pathCount_parent_b_eq N h b,
                pathCount_parent_b_eq N h a, pathCount_self]
              have hba_zero : pathCount N.acyclic (N.leaf b) (N.leaf a) = 0 := by
                refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
                rcases ReflTransGen.cases_head hr with heq | ⟨z, hbz, _⟩
                · exact h'.1 (N.leaf.injective heq).symm
                · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) z hbz
              rw [hba_zero]
            · rw [cutCherryOutMap_eq_self N h hwa hwb]
              by_cases hca : c.1 = N.leaf a
              · exfalso
                have hadj_orig : N.digraph.Adj w.1 (N.leaf a) := by
                  rcases hadj with h_old | ⟨hgp, _⟩ | ⟨_, _, hb⟩
                  · exact hca ▸ h_old
                  · exact absurd ⟨hca, hgp⟩ hwa
                  · exact absurd (hca.symm.trans hb) (fun heq ↦ h'.1 (N.leaf.injective heq))
                have hpa : w.1 = N.leafParent a := (N.adj_leaf_iff hcard).mp hadj_orig
                exact w.2.1 hpa
              · rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hca)] at ih_c
                omega
        have hsum_add : lhs1 + lhs2 = rhs := by
          have hin_le : ∀ u ∈ Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u),
              pathCount N.acyclic u (N.leaf a) ≤ pathCount N.acyclic u (N.leaf b) := by
            intro u hu
            rw [Finset.mem_filter] at hu
            by_cases hupa : u = N.leafParent a
            · rw [hupa, pathCount_parent_a_eq N h a, pathCount_parent_a_eq N h b,
                pathCount_self, pathCount_parent_b_eq N h a, pathCount_parent_b_eq N h b,
                pathCount_self]
              have hba0 : pathCount N.acyclic (N.leaf b) (N.leaf a) = 0 := by
                refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
                rcases ReflTransGen.cases_head hr with heq | ⟨z, hbz, _⟩
                · exact h'.1 (N.leaf.injective heq).symm
                · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) z hbz
              rw [hba0]
              omega
            · by_cases hupb : u = N.leafParent b
              · rw [hupb, pathCount_parent_b_eq N h a, pathCount_parent_b_eq N h b,
                  pathCount_self]
                have hba0 : pathCount N.acyclic (N.leaf b) (N.leaf a) = 0 := by
                  refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
                  rcases ReflTransGen.cases_head hr with heq | ⟨z, hbz, _⟩
                  · exact h'.1 (N.leaf.injective heq).symm
                  · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) z hbz
                rw [hba0]
                omega
              · have hu_mem : u ≠ N.leafParent a ∧
                    (N.digraph.inDegree (N.leafParent b) = 2 → u ≠ N.leafParent b) :=
                  ⟨hupa, fun _ ↦ hupb⟩
                have huc : dist u < k := by
                  have he_lt : (e w.1).1 < (e u).1 := he hu.2
                  have hb' : (e u).1 < Fintype.card V := (e u).2
                  dsimp only [dist] at hwk ⊢; omega
                have ih_u := ih (dist u) huc ⟨u, hu_mem⟩ rfl
                by_cases hua : u = N.leaf a
                · exfalso
                  exact w.2.1 ((N.adj_leaf_iff hcard).mp (hua ▸ hu.2))
                · rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hua)] at ih_u
                  change pathCount (cutReticulatedCherry N h).acyclic ⟨u, hu_mem⟩
                      ((cutReticulatedCherry N h).leaf b) + pathCount N.acyclic u (N.leaf a) =
                    pathCount N.acyclic u (N.leaf b) at ih_u
                  omega
          rw [hsum_cut, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          exact Nat.sub_add_cancel (hin_le u hu)
        exact hsum_add
  have h0 := hrec (dist v.1) v rfl
  have hv_na : v.1 ≠ N.leaf a := fun heq ↦ hv ⟨a, heq.symm⟩
  rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hv_na)] at h0
  exact h0

theorem cutReticulatedCherry_isStackFree (h : N.IsReticulatedCherry a b)
    (hsf : N.IsStackFree) :
    @PhylogeneticNetwork.IsStackFree X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N h) := by
  classical
  rw [PhylogeneticNetwork.isStackFree_iff]
  intro u v hst
  rw [PhylogeneticNetwork.isStackArc_iff] at hst
  rcases hst with ⟨hu, hv, huv⟩
  have huN : N.IsReticulation u.1 := (cutReticulatedCherry_isReticulation_iff N h u).mp hu
  have hvN : N.IsReticulation v.1 := (cutReticulatedCherry_isReticulation_iff N h v).mp hv
  change cutCherryAdj N h u v at huv
  rcases huv with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
  · exact ((PhylogeneticNetwork.isStackFree_iff N).mp hsf) u.1 v.1
      ((N.isStackArc_iff).mpr ⟨huN, hvN, h_old⟩)
  · exact hvN.notMem_range_leaf ⟨a, ha.symm⟩
  · exact hvN.notMem_range_leaf ⟨b, hb.symm⟩

/-- The digraph field of `cutReticulatedCherry N h` equals `cutCherryDigraph N h`. -/
theorem cutReticulatedCherry_digraph (h : N.IsReticulatedCherry a b) :
    @PhylogeneticNetwork.digraph X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N h) =
      cutCherryDigraph N h := by
  dsimp only [cutReticulatedCherry]

/-- Characterization of adjacency in `cutReticulatedCherry N h`. -/
theorem cutReticulatedCherry_adj_iff (h : N.IsReticulatedCherry a b)
    (u v : CutCherryVerts N a b) :
    (@PhylogeneticNetwork.digraph X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N h)).Adj u v ↔
      N.digraph.Adj u.1 v.1 ∨
        (u.1 = N.parent (N.leafParent a) ∧ v.1 = N.leaf a) ∨
        (∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
          u.1 = cutCherryOtherParent N h hin2 ∧ v.1 = N.leaf b) := by
  dsimp only [cutReticulatedCherry]
  exact cutCherryDigraph_adj N h u v

/-- `cutReticulatedCherry N h` always has more than `1` vertex. -/
theorem cutReticulatedCherry_card_gt_one (h : N.IsReticulatedCherry a b) :
    1 < @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) :=
  card_cutCherryVerts_gt_one N h

/-- In `cutReticulatedCherry N h`, `leafParent a` becomes `N.parent (N.leafParent a)`. -/
theorem cutReticulatedCherry_leafParent_a_val (h : N.IsReticulatedCherry a b) :
    (@PhylogeneticNetwork.leafParent X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N h) a).1 =
      N.parent (N.leafParent a) := by
  classical
  have hadj : (cutReticulatedCherry N h).digraph.Adj
      ⟨N.parent (N.leafParent a), cutCherry_grandparent_a_mem N h⟩
      ((cutReticulatedCherry N h).leaf a) := by
    rw [cutReticulatedCherry_adj_iff]
    exact Or.inr (Or.inl ⟨rfl, cutReticulatedCherry_leaf_val N h a⟩)
  exact congrArg Subtype.val ((@PhylogeneticNetwork.adj_leaf_iff X (CutCherryVerts N a b) _
    (cutReticulatedCherry N h) (card_cutCherryVerts_gt_one N h) _ a).mp hadj).symm

/-- In a Type-I cut (`inDegree (leafParent b) = 2`), `leafParent b` becomes
`cutCherryOtherParent N h hin2`. -/
theorem cutReticulatedCherry_leafParent_b_typeI_val (h : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    (@PhylogeneticNetwork.leafParent X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N h) b).1 =
      cutCherryOtherParent N h hin2 := by
  classical
  have hadj : (cutReticulatedCherry N h).digraph.Adj
      ⟨cutCherryOtherParent N h hin2, cutCherryOtherParent_mem N h hin2⟩
      ((cutReticulatedCherry N h).leaf b) := by
    rw [cutReticulatedCherry_adj_iff]
    exact Or.inr (Or.inr ⟨hin2, rfl, cutReticulatedCherry_leaf_val N h b⟩)
  exact congrArg Subtype.val ((@PhylogeneticNetwork.adj_leaf_iff X (CutCherryVerts N a b) _
    (cutReticulatedCherry N h) (card_cutCherryVerts_gt_one N h) _ b).mp hadj).symm

/-- In `cutReticulatedCherry N h`, for `x ≠ a` and (in Type-I cuts) `x ≠ b`, `leafParent x`
retains its underlying vertex `N.leafParent x`. -/
theorem cutReticulatedCherry_leafParent_ne_val (h : N.IsReticulatedCherry a b) {x : X}
    (hxa : x ≠ a) (hxb : N.digraph.inDegree (N.leafParent b) = 2 → x ≠ b) :
    (@PhylogeneticNetwork.leafParent X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N h) x).1 = N.leafParent x := by
  classical
  have h' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp h
  have hcard := h'.2.1
  have hmem : N.leafParent x ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → N.leafParent x ≠ N.leafParent b) := by
    refine ⟨fun heq ↦ ?_, fun hin2 heq ↦ ?_⟩
    · have hadj : N.digraph.Adj (N.leafParent a) (N.leaf x) :=
        heq ▸ N.leafParent_adj hcard x
      rcases (h.adj_parent_a_iff (N.leaf x)).mp hadj with ha | hpb
      · exact hxa (N.leaf.injective ha)
      · exact N.leafParent_notMem_range_leaf hcard b ⟨x, hpb⟩
    · have hbx := (adj_parent_b_iff N h (N.leaf x)).mp (heq ▸ N.leafParent_adj hcard x)
      exact hxb hin2 (N.leaf.injective hbx)
  have hadj : (cutReticulatedCherry N h).digraph.Adj ⟨N.leafParent x, hmem⟩
      ((cutReticulatedCherry N h).leaf x) := by
    rw [cutReticulatedCherry_adj_iff]
    left
    rw [cutReticulatedCherry_leaf_val]
    exact N.leafParent_adj hcard x
  exact congrArg Subtype.val ((@PhylogeneticNetwork.adj_leaf_iff X (CutCherryVerts N a b) _
    (cutReticulatedCherry N h) (card_cutCherryVerts_gt_one N h) _ x).mp hadj).symm

end CutReticulatedCherry

end

end Papers.arxiv_2012_00109
