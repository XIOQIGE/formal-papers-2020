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

public import Papers.arxiv_2012_00109.CutCherryOps

/-!
# Cherry Reduction Steps, Sequences, and Orchard Networks

This module defines cherry-reduction steps (`CherryStep`), multi-step cherry-reduction sequences
(`CherryReductionSeq`), reducible pairs (`HasReduciblePair`), and orchard networks (`IsOrchard`) on
`PhylogeneticNetwork` (`orchard2.tex`, Section 2), together with isomorphism transport and
preservation of binaryness and stack-freeness.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v u₁ v₁ u₂ v₂ u₃ v₃

public section

section IsoTransferAndPreservation

/-- Canonical equivalence on `EraseLeaf` induced by a leaf bijection `e : X₁ ≃ X₂`. -/
@[expose] def eraseLeafEquiv {X₁ X₂ : Type*} (e : X₁ ≃ X₂) (b : X₁) :
    EraseLeaf X₁ b ≃ EraseLeaf X₂ (e b) where
  toFun x := ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 (e.apply_symm_apply y.1 ▸ congrArg e h)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp] theorem eraseLeafEquiv_apply_val {X₁ X₂ : Type*} (e : X₁ ≃ X₂) (b : X₁)
    (x : EraseLeaf X₁ b) : (eraseLeafEquiv e b x).1 = e x.1 := rfl

@[simp] theorem eraseLeafEquiv_symm_apply_val {X₁ X₂ : Type*} (e : X₁ ≃ X₂) (b : X₁)
    (y : EraseLeaf X₂ (e b)) : ((eraseLeafEquiv e b).symm y).1 = e.symm y.1 := rfl

namespace NetworkIsoAlong

variable {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

theorem card_eq {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (φ : NetworkIsoAlong e N₁ N₂) : Fintype.card V₁ = Fintype.card V₂ :=
  Fintype.card_congr φ.toIso.toEquiv

theorem parent_eq {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) {v : V₁}
    (hin : N₁.digraph.inDegree v = 1) :
    φ.toIso (N₁.parent v) = N₂.parent (φ.toIso v) :=
  N₂.eq_parent_of_adj ((φ.inDegree_eq v).trans hin) (φ.toIso.map_rel_iff.mpr (N₁.parent_adj hin))

theorem leafParent_eq {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) (x : X₁) :
    φ.toIso (N₁.leafParent x) = N₂.leafParent (e x) := by
  by_cases hcard : 1 < Fintype.card V₁
  · refine (N₂.adj_leaf_iff (φ.card_eq ▸ hcard)).mp ?_
    rw [← φ.leaf_eq x]
    exact φ.toIso.map_rel_iff.mpr (N₁.leafParent_adj hcard x)
  · have hpos := N₁.card_vertices_pos
    have : Subsingleton V₂ :=
      Fintype.card_le_one_iff_subsingleton.mp (by have := φ.card_eq; omega)
    exact Subsingleton.elim _ _

theorem isCherry_iff {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) {a b : X₁} :
    N₂.IsCherry (e a) (e b) ↔ N₁.IsCherry a b := by
  rw [PhylogeneticNetwork.isCherry_iff, PhylogeneticNetwork.isCherry_iff, ← φ.card_eq,
    ← φ.leafParent_eq a, ← φ.leafParent_eq b, e.injective.ne_iff, φ.toIso.injective.eq_iff]

theorem isReticulatedCherry_iff {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) {a b : X₁} :
    N₂.IsReticulatedCherry (e a) (e b) ↔ N₁.IsReticulatedCherry a b := by
  rw [PhylogeneticNetwork.isReticulatedCherry_iff, PhylogeneticNetwork.isReticulatedCherry_iff,
    ← φ.card_eq, ← φ.leafParent_eq a, ← φ.leafParent_eq b, e.injective.ne_iff,
    φ.isReticulation_iff, φ.toIso.map_rel_iff]

theorem isBinary_iff {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) :
    N₁.IsBinary ↔ N₂.IsBinary := by
  rw [PhylogeneticNetwork.isBinary_iff, PhylogeneticNetwork.isBinary_iff]
  refine ⟨fun h w ↦ ?_, fun h v ↦ φ.inDegree_eq v ▸ h (φ.toIso v)⟩
  obtain ⟨v, rfl⟩ := φ.toIso.surjective w
  exact (φ.inDegree_eq v).symm ▸ h v

/-- Transport `reduceCherry` along a `NetworkIsoAlong` isomorphism. -/
noncomputable def reduceCherry {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) {a b : X₁}
    (hc₁ : N₁.IsCherry a b) :
    @NetworkIsoAlong (EraseLeaf X₁ b) (EraseLeaf X₂ (e b))
      (ReduceCherryVerts N₁ b) (ReduceCherryVerts N₂ (e b))
      (by classical exact inferInstance) (by classical exact inferInstance)
      (eraseLeafEquiv e b) (Papers.arxiv_2012_00109.reduceCherry N₁ hc₁)
      (Papers.arxiv_2012_00109.reduceCherry N₂ ((φ.isCherry_iff).mpr hc₁)) := by
  classical
  have hc₂ : N₂.IsCherry (e a) (e b) := (φ.isCherry_iff).mpr hc₁
  let vEquiv : ReduceCherryVerts N₁ b ≃ ReduceCherryVerts N₂ (e b) :=
    { toFun := fun v ↦ ⟨φ.toIso v.1,
        fun h ↦ v.2.1 (φ.toIso.injective (h.trans (φ.leaf_eq b).symm)),
        fun h ↦ v.2.2 (φ.toIso.injective (h.trans (φ.leafParent_eq b).symm))⟩
      invFun := fun w ↦ ⟨φ.toIso.symm w.1,
        fun h ↦ w.2.1 ((φ.toIso.toEquiv.symm_apply_eq.mp h).trans (φ.leaf_eq b)),
        fun h ↦ w.2.2 ((φ.toIso.toEquiv.symm_apply_eq.mp h).trans (φ.leafParent_eq b))⟩
      left_inv := fun v ↦ Subtype.ext (φ.toIso.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (φ.toIso.apply_symm_apply w.1) }
  refine { toIso := { toEquiv := vEquiv, map_rel_iff' := fun {u v} ↦ ?_ }, leaf_eq := fun x ↦ ?_ }
  · change (Papers.arxiv_2012_00109.reduceCherry N₂ hc₂).digraph.Adj (vEquiv u) (vEquiv v) ↔
      (Papers.arxiv_2012_00109.reduceCherry N₁ hc₁).digraph.Adj u v
    rw [reduceCherry_adj_iff, reduceCherry_adj_iff]
    dsimp only [vEquiv, Equiv.coe_fn_mk]
    have h_nr : N₂.leafParent (e a) ≠ N₂.root ↔ N₁.leafParent a ≠ N₁.root := by
      rw [← φ.leafParent_eq a, ← φ.root_eq]; exact φ.toIso.injective.ne_iff
    have h_va : φ.toIso v.1 = N₂.leaf (e a) ↔ v.1 = N₁.leaf a := by
      rw [← φ.leaf_eq a]; exact φ.toIso.injective.eq_iff
    have hgp : N₁.leafParent a ≠ N₁.root →
        (φ.toIso u.1 = N₂.parent (N₂.leafParent (e a)) ↔
          u.1 = N₁.parent (N₁.leafParent a)) := fun hne ↦ by
      have hin := ((N₁.isTreeVertex_iff).mp (hc₁.parent_root_or_tree.resolve_left hne)).1
      rw [← φ.leafParent_eq a, ← φ.parent_eq hin]; exact φ.toIso.injective.eq_iff
    rw [φ.toIso.map_rel_iff, h_nr, h_va]
    exact or_congr Iff.rfl
      ⟨fun ⟨hn, hgp2, hva⟩ ↦ ⟨hn, (hgp hn).mp hgp2, hva⟩,
       fun ⟨hn, hgp1, hva⟩ ↦ ⟨hn, (hgp hn).mpr hgp1, hva⟩⟩
  · refine Subtype.ext ?_
    dsimp only [vEquiv, Equiv.coe_fn_mk, RelIso.coe_fn_mk]
    rw [reduceCherry_leaf_val, reduceCherry_leaf_val, eraseLeafEquiv_apply_val, φ.leaf_eq]

/-- Transport `cutReticulatedCherry` along a `NetworkIsoAlong` isomorphism. -/
noncomputable def cutReticulatedCherry {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) {a b : X₁}
    (hr₁ : N₁.IsReticulatedCherry a b) :
    @NetworkIsoAlong X₁ X₂ (CutCherryVerts N₁ a b) (CutCherryVerts N₂ (e a) (e b))
      (by classical exact inferInstance) (by classical exact inferInstance)
      e (Papers.arxiv_2012_00109.cutReticulatedCherry N₁ hr₁)
      (Papers.arxiv_2012_00109.cutReticulatedCherry N₂
        ((φ.isReticulatedCherry_iff).mpr hr₁)) := by
  classical
  have hr₂ : N₂.IsReticulatedCherry (e a) (e b) := (φ.isReticulatedCherry_iff).mpr hr₁
  have hin_pb : N₂.digraph.inDegree (N₂.leafParent (e b)) =
      N₁.digraph.inDegree (N₁.leafParent b) :=
    φ.leafParent_eq b ▸ φ.inDegree_eq (N₁.leafParent b)
  let vEquiv : CutCherryVerts N₁ a b ≃ CutCherryVerts N₂ (e a) (e b) :=
    { toFun := fun v ↦ ⟨φ.toIso v.1,
        fun h ↦ v.2.1 (φ.toIso.injective (h.trans (φ.leafParent_eq a).symm)),
        fun hin2 h ↦ v.2.2 (hin_pb.symm.trans hin2)
          (φ.toIso.injective (h.trans (φ.leafParent_eq b).symm))⟩
      invFun := fun w ↦ ⟨φ.toIso.symm w.1,
        fun h ↦ w.2.1 ((φ.toIso.toEquiv.symm_apply_eq.mp h).trans (φ.leafParent_eq a)),
        fun hin2 h ↦ w.2.2 (hin_pb.trans hin2)
          ((φ.toIso.toEquiv.symm_apply_eq.mp h).trans (φ.leafParent_eq b))⟩
      left_inv := fun v ↦ Subtype.ext (φ.toIso.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (φ.toIso.apply_symm_apply w.1) }
  refine { toIso := { toEquiv := vEquiv, map_rel_iff' := fun {u v} ↦ ?_ }, leaf_eq := fun x ↦ ?_ }
  · change (Papers.arxiv_2012_00109.cutReticulatedCherry N₂ hr₂).digraph.Adj
        (vEquiv u) (vEquiv v) ↔
      (Papers.arxiv_2012_00109.cutReticulatedCherry N₁ hr₁).digraph.Adj u v
    rw [cutReticulatedCherry_adj_iff, cutReticulatedCherry_adj_iff]
    dsimp only [vEquiv, Equiv.coe_fn_mk]
    have hin1 := ((N₁.isTreeVertex_iff).mp hr₁.parent_a_isTreeVertex).1
    have h_gp : (φ.toIso u.1 = N₂.parent (N₂.leafParent (e a)) ∧ φ.toIso v.1 = N₂.leaf (e a)) ↔
        (u.1 = N₁.parent (N₁.leafParent a) ∧ v.1 = N₁.leaf a) := by
      rw [← φ.leafParent_eq a, ← φ.parent_eq hin1, ← φ.leaf_eq a,
        φ.toIso.injective.eq_iff, φ.toIso.injective.eq_iff]
    have h_other : ∀ (h1 : N₁.digraph.inDegree (N₁.leafParent b) = 2)
        (h2 : N₂.digraph.inDegree (N₂.leafParent (e b)) = 2),
        φ.toIso (cutCherryOtherParent N₁ hr₁ h1) = cutCherryOtherParent N₂ hr₂ h2 := fun h1 h2 ↦
      eq_cutCherryOtherParent N₂ hr₂ h2
        (fun heq ↦ cutCherryOtherParent_ne N₁ hr₁ h1
          (φ.toIso.injective (heq.trans (φ.leafParent_eq a).symm)))
        (φ.leafParent_eq b ▸ φ.toIso.map_rel_iff.mpr (cutCherryOtherParent_adj N₁ hr₁ h1))
    have h_q : (∃ h2 : N₂.digraph.inDegree (N₂.leafParent (e b)) = 2,
          φ.toIso u.1 = cutCherryOtherParent N₂ hr₂ h2 ∧ φ.toIso v.1 = N₂.leaf (e b)) ↔
        (∃ h1 : N₁.digraph.inDegree (N₁.leafParent b) = 2,
          u.1 = cutCherryOtherParent N₁ hr₁ h1 ∧ v.1 = N₁.leaf b) :=
      ⟨fun ⟨h2, huq, hvb⟩ ↦ ⟨hin_pb.symm.trans h2,
        φ.toIso.injective (huq.trans (h_other (hin_pb.symm.trans h2) h2).symm),
        φ.toIso.injective (hvb.trans (φ.leaf_eq b).symm)⟩,
       fun ⟨h1, huq, hvb⟩ ↦ ⟨hin_pb.trans h1,
        by rw [huq, h_other h1 (hin_pb.trans h1)], by rw [hvb, φ.leaf_eq b]⟩⟩
    rw [φ.toIso.map_rel_iff, h_gp, h_q]
  · refine Subtype.ext ?_
    dsimp only [vEquiv, Equiv.coe_fn_mk, RelIso.coe_fn_mk]
    rw [cutReticulatedCherry_leaf_val, cutReticulatedCherry_leaf_val, φ.leaf_eq]

end NetworkIsoAlong

theorem reduceCherry_one_lt_card_iff {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b) :
    1 < @Fintype.card (ReduceCherryVerts N b) (by classical exact inferInstance) ↔
      N.leafParent a ≠ N.root := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  refine ⟨fun h1 hroot ↦ ?_, fun hne ↦ ?_⟩
  · exact (reduceCherry N hc).root_notMem_range_leaf_of_one_lt_card h1
      ⟨⟨a, hc'.1⟩, Subtype.ext ((reduceCherry_leaf_val N hc ⟨a, hc'.1⟩).trans
        (reduceCherry_root_val_of_eq N hc hroot).symm)⟩
  · refine Fintype.one_lt_card_iff.mpr ⟨⟨N.root,
        fun h ↦ N.root_notMem_range_leaf_of_one_lt_card hc'.2.1 ⟨b, h.symm⟩,
        fun h ↦ hne (hc'.2.2.trans h.symm)⟩,
      ⟨N.leaf a, fun h ↦ hc'.1 (N.leaf.injective h),
        fun h ↦ N.leafParent_notMem_range_leaf hc'.2.1 b ⟨a, h⟩⟩,
      fun h ↦ N.root_notMem_range_leaf_of_one_lt_card hc'.2.1
        ⟨a, (congrArg Subtype.val h).symm⟩⟩

theorem reduceCherry_isBinary {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b) (hbin : N.IsBinary) :
    @PhylogeneticNetwork.IsBinary (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc) := by
  classical
  rw [PhylogeneticNetwork.isBinary_iff] at hbin ⊢
  rintro v
  by_cases hv : v.1 ∈ Set.range N.leaf
  · rcases hv with ⟨x, hx⟩
    have hxb : x ≠ b := fun heq ↦ v.2.1 (hx.symm.trans (congrArg N.leaf heq))
    rw [show v = (reduceCherry N hc).leaf ⟨x, hxb⟩ from
        Subtype.ext (hx.symm.trans (reduceCherry_leaf_val N hc ⟨x, hxb⟩).symm),
      (reduceCherry N hc).leaf_inDegree]
    split_ifs <;> omega
  · rw [reduceCherry_inDegree_eq_of_notMem_range_leaf N hc v hv]; exact hbin v.1

theorem cutReticulatedCherry_isBinary {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hbin : N.IsBinary) :
    @PhylogeneticNetwork.IsBinary X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N hr) := by
  classical
  rw [PhylogeneticNetwork.isBinary_iff] at hbin ⊢
  intro v
  by_cases hv_pb : v.1 = N.leafParent b
  · rw [cutReticulatedCherry_inDegree_parent_b N hr v hv_pb]; have := hbin (N.leafParent b); omega
  · by_cases hv_leaf : v.1 ∈ Set.range N.leaf
    · rcases hv_leaf with ⟨x, hx⟩
      rw [show v = (cutReticulatedCherry N hr).leaf x from
          Subtype.ext (hx.symm.trans (cutReticulatedCherry_leaf_val N hr x).symm),
        (cutReticulatedCherry N hr).leaf_inDegree]
      split_ifs <;> omega
    · rw [cutReticulatedCherry_inDegree_eq_of_ne N hr v hv_pb hv_leaf]; exact hbin v.1

theorem reduceCherry_isStackFree {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} (hsf : N.IsStackFree) {a b : X} (hc : N.IsCherry a b) :
    @PhylogeneticNetwork.IsStackFree (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc) := by
  classical
  rw [PhylogeneticNetwork.isStackFree_iff] at hsf ⊢
  intro u v hst
  rcases (PhylogeneticNetwork.isStackArc_iff _).mp hst with ⟨hu, hv, huv⟩
  rw [reduceCherry_adj_iff] at huv
  rcases huv with h_old | ⟨_, _, ha⟩
  · exact hsf u.1 v.1 ((N.isStackArc_iff).mpr
      ⟨(reduceCherry_isReticulation_iff N hc u).mp hu,
       (reduceCherry_isReticulation_iff N hc v).mp hv, h_old⟩)
  · exact ((reduceCherry_isReticulation_iff N hc v).mp hv).notMem_range_leaf ⟨a, ha.symm⟩

end IsoTransferAndPreservation

section CherryStepAndSequences

/-- A single cherry-reduction step from `N₁` to `N₂`: `N₂` is isomorphic (along some leaf
bijection) to reducing a cherry or cutting a reticulated cherry of `N₁`
(`orchard2.tex`, Section 2). -/
def CherryStep {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X₁ V₁) (N₂ : PhylogeneticNetwork X₂ V₂) : Prop :=
  (∃ (a b : X₁) (hc : N₁.IsCherry a b) (e : EraseLeaf X₁ b ≃ X₂),
    Nonempty (@NetworkIsoAlong (EraseLeaf X₁ b) X₂ (ReduceCherryVerts N₁ b) V₂
      (by classical exact inferInstance) _ e (reduceCherry N₁ hc) N₂)) ∨
  (∃ (a b : X₁) (hr : N₁.IsReticulatedCherry a b) (e : X₁ ≃ X₂),
    Nonempty (@NetworkIsoAlong X₁ X₂ (CutCherryVerts N₁ a b) V₂
      (by classical exact inferInstance) _ e (cutReticulatedCherry N₁ hr) N₂))

theorem cherryStep_iff {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X₁ V₁) (N₂ : PhylogeneticNetwork X₂ V₂) :
    CherryStep N₁ N₂ ↔
      (∃ (a b : X₁) (hc : N₁.IsCherry a b) (e : EraseLeaf X₁ b ≃ X₂),
        Nonempty (@NetworkIsoAlong (EraseLeaf X₁ b) X₂ (ReduceCherryVerts N₁ b) V₂
          (by classical exact inferInstance) _ e (reduceCherry N₁ hc) N₂)) ∨
      (∃ (a b : X₁) (hr : N₁.IsReticulatedCherry a b) (e : X₁ ≃ X₂),
        Nonempty (@NetworkIsoAlong X₁ X₂ (CutCherryVerts N₁ a b) V₂
          (by classical exact inferInstance) _ e (cutReticulatedCherry N₁ hr) N₂)) := .rfl

theorem cherryStep_cherry {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {a b : X} (hc : N.IsCherry a b) :
    @CherryStep X (EraseLeaf X b) V (ReduceCherryVerts N b) _
      (by classical exact inferInstance) N (reduceCherry N hc) :=
  Or.inl ⟨a, b, hc, Equiv.refl _,
    ⟨@NetworkIsoAlong.refl (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc)⟩⟩

theorem cherryStep_cut {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {a b : X} (hr : N.IsReticulatedCherry a b) :
    @CherryStep X X V (CutCherryVerts N a b) _
      (by classical exact inferInstance) N (cutReticulatedCherry N hr) :=
  Or.inr ⟨a, b, hr, Equiv.refl _,
    ⟨@NetworkIsoAlong.refl X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N hr)⟩⟩

theorem CherryStep.one_lt_card_left {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryStep N₁ N₂) : 1 < Fintype.card V₁ := by
  rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;>
    [exact ((N₁.isCherry_iff).mp h).2.1; exact ((N₁.isReticulatedCherry_iff).mp h).2.1]

theorem CherryStep.card_lt {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryStep N₁ N₂) : Fintype.card V₂ < Fintype.card V₁ := by
  classical
  rcases h with ⟨_, _, hc, _, ⟨φ⟩⟩ | ⟨_, _, hr, _, ⟨φ⟩⟩ <;>
    [exact φ.card_eq ▸ reduceCherry_card_lt N₁;
     exact φ.card_eq ▸ cutReticulatedCherry_card_lt N₁]

theorem CherryStep.of_iso_right {X₁ X₂ X₂' V₁ V₂ V₂' : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₂']
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    {N₂' : PhylogeneticNetwork X₂' V₂'} {e : X₂ ≃ X₂'}
    (h : CherryStep N₁ N₂) (φ : NetworkIsoAlong e N₂ N₂') : CherryStep N₁ N₂' := by
  classical
  rcases h with ⟨a, b, h, e₁, ⟨ψ⟩⟩ | ⟨a, b, h, e₁, ⟨ψ⟩⟩ <;>
    [exact .inl ⟨a, b, h, e₁.trans e, ⟨ψ.trans φ⟩⟩;
     exact .inr ⟨a, b, h, e₁.trans e, ⟨ψ.trans φ⟩⟩]

theorem CherryStep.of_iso_left {X₁' X₁ X₂ V₁' V₁ V₂ : Type*}
    [Fintype V₁'] [Fintype V₁] [Fintype V₂]
    {N₁' : PhylogeneticNetwork X₁' V₁'} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} {e : X₁' ≃ X₁}
    (φ : NetworkIsoAlong e N₁' N₁) (h : CherryStep N₁ N₂) : CherryStep N₁' N₂ := by
  classical
  rcases h with ⟨a, b, hc, e₁, ⟨ψ⟩⟩ | ⟨a, b, hr, e₁, ⟨ψ⟩⟩
  · exact .inl ⟨e.symm a, e.symm b, (φ.symm.isCherry_iff).mpr hc,
      (eraseLeafEquiv e.symm b).symm.trans e₁, ⟨(φ.symm.reduceCherry hc).symm.trans ψ⟩⟩
  · exact .inr ⟨e.symm a, e.symm b, (φ.symm.isReticulatedCherry_iff).mpr hr,
      e.trans e₁, ⟨(φ.symm.cutReticulatedCherry hr).symm.trans ψ⟩⟩

theorem CherryStep.isStackFree {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryStep N₁ N₂) (hsf : N₁.IsStackFree) : N₂.IsStackFree := by
  classical
  rcases h with ⟨_, _, hc, _, ⟨φ⟩⟩ | ⟨_, _, hr, _, ⟨φ⟩⟩ <;>
    [exact (φ.isStackFree_iff).mp (reduceCherry_isStackFree hsf hc);
     exact (φ.isStackFree_iff).mp (cutReticulatedCherry_isStackFree N₁ hr hsf)]

theorem CherryStep.isBinary {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryStep N₁ N₂) (hbin : N₁.IsBinary) : N₂.IsBinary := by
  classical
  rcases h with ⟨_, _, hc, _, ⟨φ⟩⟩ | ⟨_, _, hr, _, ⟨φ⟩⟩ <;>
    [exact (φ.isBinary_iff).mp (reduceCherry_isBinary hc hbin);
     exact (φ.isBinary_iff).mp (cutReticulatedCherry_isBinary hr hbin)]

private lemma cherryStep_lift_left
    {X₁' : Type u₁} {V₁' : Type v₁} [Fintype V₁'] {X₁ : Type u} {V₁ : Type v} [Fintype V₁]
    {X₃ : Type u₃} {V₃ : Type v₃} [Fintype V₃]
    {N₁' : PhylogeneticNetwork X₁' V₁'} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₃ : PhylogeneticNetwork X₃ V₃} {e₁ : X₁' ≃ X₁}
    (φ : NetworkIsoAlong e₁ N₁' N₁) (hstep : CherryStep N₁ N₃) :
    ∃ (X₃' : Type u₁) (V₃' : Type v₁) (_ : Fintype V₃') (N₃' : PhylogeneticNetwork X₃' V₃')
      (e' : X₃ ≃ X₃'), Nonempty (NetworkIsoAlong e' N₃ N₃') ∧ CherryStep N₁' N₃' := by
  classical
  rcases hstep with ⟨a, b, hc, e₃, ⟨ψ⟩⟩ | ⟨a, b, hr, e₃, ⟨ψ⟩⟩
  · exact ⟨_, _, _, reduceCherry N₁' ((φ.symm.isCherry_iff).mpr hc),
      e₃.symm.trans (eraseLeafEquiv e₁.symm b), ⟨ψ.symm.trans (φ.symm.reduceCherry hc)⟩,
      cherryStep_cherry N₁' _⟩
  · exact ⟨_, _, _, cutReticulatedCherry N₁' ((φ.symm.isReticulatedCherry_iff).mpr hr),
      e₃.symm.trans e₁.symm, ⟨ψ.symm.trans (φ.symm.cutReticulatedCherry hr)⟩,
      cherryStep_cut N₁' _⟩

/-- Multi-step cherry-reduction sequence `N₁ = M₀, M₁, ..., M_k = N₂` within fixed leaf and
vertex universes (`orchard2.tex`, Equation `(1)`). -/
inductive CherryReductionSeq :
    ∀ {X₁ : Type u} {V₁ : Type v} [Fintype V₁] {X₂ : Type u} {V₂ : Type v} [Fintype V₂],
      PhylogeneticNetwork X₁ V₁ → PhylogeneticNetwork X₂ V₂ → Prop
  | refl {X : Type u} {V : Type v} [Fintype V] (N : PhylogeneticNetwork X V) :
      CherryReductionSeq N N
  | tail {X₁ X₂ X₃ : Type u} {V₁ V₂ V₃ : Type v} [Fintype V₁] [Fintype V₂] [Fintype V₃]
      {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
      {N₃ : PhylogeneticNetwork X₃ V₃} :
      CherryReductionSeq N₁ N₂ → CherryStep N₂ N₃ → CherryReductionSeq N₁ N₃

theorem CherryReductionSeq.step {X₁ X₂ : Type u} {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryStep N₁ N₂) : CherryReductionSeq N₁ N₂ := .tail (.refl N₁) h

theorem CherryReductionSeq.trans {X₁ X₂ X₃ : Type u} {V₁ V₂ V₃ : Type v}
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    {N₃ : PhylogeneticNetwork X₃ V₃}
    (h₁ : CherryReductionSeq N₁ N₂) (h₂ : CherryReductionSeq N₂ N₃) :
    CherryReductionSeq N₁ N₃ := by
  induction h₂ with | refl => exact h₁ | tail _ hs ih => exact .tail (ih h₁) hs

theorem CherryReductionSeq.head {X₁ X₂ X₃ : Type u} {V₁ V₂ V₃ : Type v}
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    {N₃ : PhylogeneticNetwork X₃ V₃}
    (h₁ : CherryStep N₁ N₂) (h₂ : CherryReductionSeq N₂ N₃) : CherryReductionSeq N₁ N₃ :=
  (CherryReductionSeq.step h₁).trans h₂

theorem CherryReductionSeq.cases_head {X₁ X₂ : Type u} {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryReductionSeq N₁ N₂) :
    (∃ (e : X₁ ≃ X₂), Nonempty (NetworkIsoAlong e N₁ N₂)) ∨
      (∃ (Xm : Type u) (Vm : Type v) (_ : Fintype Vm) (Nm : PhylogeneticNetwork Xm Vm),
        CherryStep N₁ Nm ∧ CherryReductionSeq Nm N₂) := by
  induction h with
  | refl N => exact .inl ⟨Equiv.refl _, ⟨NetworkIsoAlong.refl N⟩⟩
  | tail _ hstep ih =>
    rcases ih with ⟨e, ⟨φ⟩⟩ | ⟨Xm, Vm, _, Nm, hfirst, hrest⟩
    · exact .inr ⟨_, _, inferInstance, _, hstep.of_iso_left φ, .refl _⟩
    · exact .inr ⟨Xm, Vm, inferInstance, Nm, hfirst, .tail hrest hstep⟩

theorem CherryReductionSeq.card_le {X₁ X₂ : Type u} {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryReductionSeq N₁ N₂) : Fintype.card V₂ ≤ Fintype.card V₁ := by
  induction h with | refl => exact le_rfl | tail _ hs ih => exact hs.card_lt.le.trans ih

theorem CherryReductionSeq.of_iso_left {X₁' X₁ X₂ : Type u} {V₁' V₁ V₂ : Type v}
    [Fintype V₁'] [Fintype V₁] [Fintype V₂]
    {N₁' : PhylogeneticNetwork X₁' V₁'} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} {e : X₁' ≃ X₁}
    (φ : NetworkIsoAlong e N₁' N₁) (h : CherryReductionSeq N₁ N₂) :
    (∃ e' : X₁' ≃ X₂, Nonempty (NetworkIsoAlong e' N₁' N₂)) ∨ CherryReductionSeq N₁' N₂ := by
  rcases h.cases_head with ⟨e', ⟨ψ⟩⟩ | ⟨_, _, _, _, hstep, hrest⟩
  · exact .inl ⟨e.trans e', ⟨φ.trans ψ⟩⟩
  · exact .inr (CherryReductionSeq.head (hstep.of_iso_left φ) hrest)

theorem CherryReductionSeq.of_iso_left_of_card_lt {X₁' X₁ X₂ : Type u} {V₁' V₁ V₂ : Type v}
    [Fintype V₁'] [Fintype V₁] [Fintype V₂]
    {N₁' : PhylogeneticNetwork X₁' V₁'} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} {e : X₁' ≃ X₁}
    (φ : NetworkIsoAlong e N₁' N₁) (h : CherryReductionSeq N₁ N₂)
    (hlt : Fintype.card V₂ < Fintype.card V₁) : CherryReductionSeq N₁' N₂ := by
  rcases h.of_iso_left φ with ⟨_, ⟨ψ⟩⟩ | hseq
  · have := φ.card_eq.symm.trans ψ.card_eq; omega
  · exact hseq

theorem CherryReductionSeq.of_iso_right {X₁ X₂ X₂' : Type u} {V₁ V₂ V₂' : Type v}
    [Fintype V₁] [Fintype V₂] [Fintype V₂']
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    {N₂' : PhylogeneticNetwork X₂' V₂'} {e : X₂ ≃ X₂'}
    (h : CherryReductionSeq N₁ N₂) (φ : NetworkIsoAlong e N₂ N₂') :
    (∃ e' : X₁ ≃ X₂', Nonempty (NetworkIsoAlong e' N₁ N₂')) ∨ CherryReductionSeq N₁ N₂' := by
  cases h with
  | refl => exact .inl ⟨e, ⟨φ⟩⟩
  | tail hpre hstep => exact .inr (.tail hpre (hstep.of_iso_right φ))

theorem CherryReductionSeq.of_iso_right_of_card_lt {X₁ X₂ X₂' : Type u} {V₁ V₂ V₂' : Type v}
    [Fintype V₁] [Fintype V₂] [Fintype V₂']
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    {N₂' : PhylogeneticNetwork X₂' V₂'} {e : X₂ ≃ X₂'}
    (h : CherryReductionSeq N₁ N₂) (φ : NetworkIsoAlong e N₂ N₂')
    (hlt : Fintype.card V₂ < Fintype.card V₁) : CherryReductionSeq N₁ N₂' := by
  rcases h.of_iso_right φ with ⟨_, ⟨ψ⟩⟩ | hseq
  · have := ψ.card_eq.trans φ.card_eq.symm; omega
  · exact hseq

theorem CherryReductionSeq.card_eq_one {X₁ X₂ : Type u} {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryReductionSeq N₁ N₂) (h1 : Fintype.card V₁ = 1) : Fintype.card V₂ = 1 := by
  have := h.card_le; have := N₂.card_vertices_pos; omega

theorem CherryReductionSeq.iso_of_card_one {X₁ X₂ : Type u} {V₁ V₂ : Type v}
    [Fintype V₁] [Fintype V₂] {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryReductionSeq N₁ N₂) (h1 : Fintype.card V₁ = 1) :
    ∃ e : X₁ ≃ X₂, Nonempty (NetworkIsoAlong e N₁ N₂) := by
  cases h with
  | refl => exact ⟨Equiv.refl _, ⟨NetworkIsoAlong.refl _⟩⟩
  | tail hpre hstep => have := hpre.card_le; have := hstep.one_lt_card_left; omega

theorem CherryReductionSeq.eq_of_card_one {X : Type u} {V : Type v} [Fintype V]
    {N₁ N₂ : PhylogeneticNetwork X V} (h : CherryReductionSeq N₁ N₂) (h1 : Fintype.card V = 1) :
    N₁ = N₂ := by
  cases h with
  | refl => rfl
  | tail hpre hstep => have := hpre.card_le; have := hstep.one_lt_card_left; omega

theorem CherryReductionSeq.isStackFree {X₁ X₂ : Type u} {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryReductionSeq N₁ N₂) (hsf : N₁.IsStackFree) : N₂.IsStackFree := by
  induction h with | refl => exact hsf | tail _ hs ih => exact hs.isStackFree (ih hsf)

theorem CherryReductionSeq.isBinary {X₁ X₂ : Type u} {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryReductionSeq N₁ N₂) (hbin : N₁.IsBinary) : N₂.IsBinary := by
  induction h with | refl => exact hbin | tail _ hs ih => exact hs.isBinary (ih hbin)

namespace PhylogeneticNetwork

/-- A phylogenetic network has a reducible pair if it has a cherry or a reticulated cherry. -/
def HasReduciblePair {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) : Prop :=
  (∃ a b, N.IsCherry a b) ∨ (∃ a b, N.IsReticulatedCherry a b)

theorem hasReduciblePair_iff {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) :
    N.HasReduciblePair ↔ (∃ a b, N.IsCherry a b) ∨ (∃ a b, N.IsReticulatedCherry a b) := .rfl

/-- A phylogenetic network is orchard if it admits a complete cherry-reduction sequence ending at
a single-vertex network (`orchard2.tex`, Section 2). -/
def IsOrchard {X : Type u} {V : Type v} [Fintype V] (N : PhylogeneticNetwork X V) : Prop :=
  ∃ (X' : Type u) (V' : Type v) (_ : Fintype V') (N' : PhylogeneticNetwork X' V'),
    CherryReductionSeq N N' ∧ Fintype.card V' = 1

theorem isOrchard_iff {X : Type u} {V : Type v} [Fintype V] (N : PhylogeneticNetwork X V) :
    N.IsOrchard ↔
      ∃ (X' : Type u) (V' : Type v) (_ : Fintype V') (N' : PhylogeneticNetwork X' V'),
        CherryReductionSeq N N' ∧ Fintype.card V' = 1 := .rfl

end PhylogeneticNetwork

theorem CherryStep.hasReduciblePair {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h : CherryStep N₁ N₂) : N₁.HasReduciblePair := by
  rcases h with ⟨a, b, h, _⟩ | ⟨a, b, h, _⟩ <;> [exact .inl ⟨a, b, h⟩; exact .inr ⟨a, b, h⟩]

theorem NetworkIsoAlong.hasReduciblePair_iff {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (φ : NetworkIsoAlong e N₁ N₂) : N₂.HasReduciblePair ↔ N₁.HasReduciblePair := by
  rw [PhylogeneticNetwork.hasReduciblePair_iff, PhylogeneticNetwork.hasReduciblePair_iff]
  exact ⟨by rintro (⟨a, b, h⟩ | ⟨a, b, h⟩) <;>
      [exact .inl ⟨_, _, (φ.symm.isCherry_iff).mpr h⟩;
       exact .inr ⟨_, _, (φ.symm.isReticulatedCherry_iff).mpr h⟩],
    by rintro (⟨a, b, h⟩ | ⟨a, b, h⟩) <;>
      [exact .inl ⟨_, _, (φ.isCherry_iff).mpr h⟩;
       exact .inr ⟨_, _, (φ.isReticulatedCherry_iff).mpr h⟩]⟩

theorem isOrchard_of_card_eq_one {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) (h1 : Fintype.card V = 1) : N.IsOrchard :=
  ⟨X, V, inferInstance, N, .refl N, h1⟩

theorem PhylogeneticNetwork.IsOrchard.of_networkIsoAlong
    {X₁ : Type u₁} {V₁ : Type v₁} [Fintype V₁]
    {X₂ : Type u₂} {V₂ : Type v₂} [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    {e : X₁ ≃ X₂} (ho : N₁.IsOrchard) (φ : NetworkIsoAlong e N₁ N₂) :
    N₂.IsOrchard := by
  classical
  have hgen : ∀ n : ℕ, ∀ {A B : Type u₁} {C D : Type v₁} [Fintype C] [Fintype D]
      {M₁ : PhylogeneticNetwork A C} {M_end : PhylogeneticNetwork B D},
      Fintype.card C = n → CherryReductionSeq M₁ M_end → Fintype.card D = 1 →
      ∀ {Y : Type u₂} {W : Type v₂} [Fintype W] {M₂ : PhylogeneticNetwork Y W}
        (e' : A ≃ Y), NetworkIsoAlong e' M₁ M₂ → M₂.IsOrchard := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A B C D _ _ M₁ M_end hcard hseq h1 Y W _ M₂ e' ψ
      rcases hseq.cases_head with ⟨_, ⟨ψ_end⟩⟩ | ⟨Xm, Vm, _, Nm, hstep, hrest⟩
      · exact isOrchard_of_card_eq_one M₂ (ψ.card_eq.symm.trans (ψ_end.card_eq.trans h1))
      · have hlt : Fintype.card Vm < n := hcard ▸ hstep.card_lt
        rcases hstep with ⟨a, b, hc, e_step, ⟨ψ_step⟩⟩ | ⟨a, b, hr, e_step, ⟨ψ_step⟩⟩
        · obtain ⟨Y', W', _, M_end', hseq2, h1'⟩ := ih (Fintype.card Vm) hlt rfl hrest h1
            (e_step.symm.trans (eraseLeafEquiv e' b)) (ψ_step.symm.trans (ψ.reduceCherry hc))
          exact ⟨Y', W', inferInstance, M_end',
            .head (cherryStep_cherry M₂ ((ψ.isCherry_iff).mpr hc)) hseq2, h1'⟩
        · obtain ⟨Y', W', _, M_end', hseq2, h1'⟩ := ih (Fintype.card Vm) hlt rfl hrest h1
            (e_step.symm.trans e') (ψ_step.symm.trans (ψ.cutReticulatedCherry hr))
          exact ⟨Y', W', inferInstance, M_end',
            .head (cherryStep_cut M₂ ((ψ.isReticulatedCherry_iff).mpr hr)) hseq2, h1'⟩
  rcases ho with ⟨_, _, _, _, hseq, h1⟩
  exact hgen (Fintype.card V₁) rfl hseq h1 e φ

theorem isOrchard_of_iso {X : Type u₁} {V₁ : Type v₁} {V₂ : Type v₂}
    [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (hiso : Isomorphic N₁ N₂) (ho : N₁.IsOrchard) : N₂.IsOrchard :=
  ho.of_networkIsoAlong ((isomorphic_iff N₁ N₂).mp hiso).some

theorem isOrchard_of_cherry_step {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    (ho : (@PhylogeneticNetwork.IsOrchard (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc))) : N.IsOrchard := by
  classical
  rcases ho with ⟨_, _, _, _, hseq, h1⟩
  exact ⟨_, _, inferInstance, _, .head (cherryStep_cherry N hc) hseq, h1⟩

theorem isOrchard_of_cut_step {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (ho : (@PhylogeneticNetwork.IsOrchard X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N hr))) : N.IsOrchard := by
  classical
  rcases ho with ⟨_, _, _, _, hseq, h1⟩
  exact ⟨_, _, inferInstance, _, .head (cherryStep_cut N hr) hseq, h1⟩

theorem isOrchard_of_cherryStep
    {X₁ : Type u₁} {V₁ : Type v₁} [Fintype V₁]
    {X₂ : Type u₂} {V₂ : Type v₂} [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (hstep : CherryStep N₁ N₂) (ho : N₂.IsOrchard) : N₁.IsOrchard := by
  classical
  rcases hstep with ⟨a, b, hc, _, ⟨φ⟩⟩ | ⟨a, b, hr, _, ⟨φ⟩⟩ <;>
    [exact isOrchard_of_cherry_step hc (ho.of_networkIsoAlong φ.symm);
     exact isOrchard_of_cut_step hr (ho.of_networkIsoAlong φ.symm)]

end CherryStepAndSequences

end

end Papers.arxiv_2012_00109
