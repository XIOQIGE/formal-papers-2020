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

public import Papers.arxiv_2012_00109.CherryDiamond

/-!
# Cherry Reduction Confluence, `Proposition pro:orchard`, and Appendix Lemmas

This module completes one-step diamond confluence (`cherryStep_diamond`) with the
reticulated-cherry/reticulated-cherry case (`diamond_retCherry_retCherry`), proves
`Proposition pro:orchard` (`orchard_complete_of_maximal`: every maximal cherry-reduction sequence
of an orchard network is complete), and establishes Appendix Lemmas 1 and 2 (`appendix_lemma1_*`,
`appendix_lemma2_repaired`) (`orchard2.tex`, Section 2 and Appendix).
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v u₁ v₁ u₂ v₂ u₃ v₃

public section

section DiamondConfluence

section
variable {X V : Type*} {inst : Fintype V}

private abbrev NetRCVerts (N : @PhylogeneticNetwork X V inst) (b : X) : Type _ :=
  @ReduceCherryVerts X V inst N b
private abbrev NetCutVerts (N : @PhylogeneticNetwork X V inst) (a b : X) : Type _ :=
  @CutCherryVerts X V inst N a b
private abbrev netDigraph (N : @PhylogeneticNetwork X V inst) : Digraph V :=
  @PhylogeneticNetwork.digraph X V inst N
private abbrev netLeaf (N : @PhylogeneticNetwork X V inst) : X ↪ V :=
  @PhylogeneticNetwork.leaf X V inst N
private abbrev netRoot (N : @PhylogeneticNetwork X V inst) : V :=
  @PhylogeneticNetwork.root X V inst N
private abbrev netIsRet (N : @PhylogeneticNetwork X V inst) (v : V) : Prop :=
  @PhylogeneticNetwork.IsReticulation X V inst N v
private abbrev netIsCherry (N : @PhylogeneticNetwork X V inst) (a b : X) : Prop :=
  @PhylogeneticNetwork.IsCherry X V inst N a b
private abbrev netIsRetCherry (N : @PhylogeneticNetwork X V inst) (a b : X) : Prop :=
  @PhylogeneticNetwork.IsReticulatedCherry X V inst N a b

private noncomputable def netLeafParent (N : @PhylogeneticNetwork X V inst) (x : X) : V :=
  @PhylogeneticNetwork.leafParent X V inst N x

private noncomputable def netParent (N : @PhylogeneticNetwork X V inst) (v : V) : V :=
  @PhylogeneticNetwork.parent X V inst N v

private noncomputable def netInDeg (N : @PhylogeneticNetwork X V inst) (v : V) : ℕ :=
  @Digraph.inDegree V inst (netDigraph N) v

private noncomputable def netOtherParent (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : netIsRetCherry N a b) (hin2 : netInDeg N (netLeafParent N b) = 2) : V :=
  @cutCherryOtherParent X V inst N a b hr hin2

private noncomputable def netReduce (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hc : netIsCherry N a b) :
    @PhylogeneticNetwork (EraseLeaf X b) (NetRCVerts N b) (by classical exact inferInstance) :=
  @reduceCherry X V inst N a b hc

private noncomputable def netCut (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : netIsRetCherry N a b) :
    @PhylogeneticNetwork X (NetCutVerts N a b) (by classical exact inferInstance) :=
  @cutReticulatedCherry X V inst N a b hr

private lemma netLeafParent_eq (N : @PhylogeneticNetwork X V inst) (x : X) :
    netLeafParent N x = @PhylogeneticNetwork.leafParent X V inst N x := rfl
private lemma netIsCherry_iff {N : @PhylogeneticNetwork X V inst} {a b : X} :
    netIsCherry N a b ↔ a ≠ b ∧ 1 < @Fintype.card V inst ∧
      netLeafParent N a = netLeafParent N b := @PhylogeneticNetwork.isCherry_iff X V inst N a b
private lemma netIsRetCherry_iff {N : @PhylogeneticNetwork X V inst} {a b : X} :
    netIsRetCherry N a b ↔ a ≠ b ∧ 1 < @Fintype.card V inst ∧
      netIsRet N (netLeafParent N b) ∧
      (netDigraph N).Adj (netLeafParent N a) (netLeafParent N b) :=
  @PhylogeneticNetwork.isReticulatedCherry_iff X V inst N a b
private lemma net_cherryStep_cherry (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hc : netIsCherry N a b) :
    @CherryStep X (EraseLeaf X b) V (NetRCVerts N b) inst (by classical exact inferInstance)
      N (netReduce N hc) := @cherryStep_cherry X V inst N a b hc
private lemma net_cherryStep_cut (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : netIsRetCherry N a b) :
    @CherryStep X X V (NetCutVerts N a b) inst (by classical exact inferInstance)
      N (netCut N hr) := @cherryStep_cut X V inst N a b hr
private lemma netOtherParent_ne (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : netIsRetCherry N a b) (hin2 : netInDeg N (netLeafParent N b) = 2) :
    netOtherParent N hr hin2 ≠ netLeafParent N a :=
  @cutCherryOtherParent_ne X V inst N a b hr hin2
private lemma netOtherParent_adj (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : netIsRetCherry N a b) (hin2 : netInDeg N (netLeafParent N b) = 2) :
    (netDigraph N).Adj (netOtherParent N hr hin2) (netLeafParent N b) :=
  @cutCherryOtherParent_adj X V inst N a b hr hin2
private lemma netEqOtherParent (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : netIsRetCherry N a b) (hin2 : netInDeg N (netLeafParent N b) = 2)
    {q : V} (hqa : q ≠ netLeafParent N a) (hqb : (netDigraph N).Adj q (netLeafParent N b)) :
    q = netOtherParent N hr hin2 := @eq_cutCherryOtherParent X V inst N a b hr hin2 q hqa hqb
private lemma rc_adj_iff {N : @PhylogeneticNetwork X V inst} {a b : X} (hc : netIsCherry N a b)
    (u v : NetRCVerts N b) :
    (netDigraph (netReduce N hc)).Adj u v ↔ (netDigraph N).Adj u.1 v.1 ∨
      (netLeafParent N a ≠ netRoot N ∧ u.1 = netParent N (netLeafParent N a) ∧
        v.1 = (netLeaf N) a) := @reduceCherry_adj_iff X V inst N a b hc u v
private lemma rc_leaf_val {N : @PhylogeneticNetwork X V inst} {a b : X} (hc : netIsCherry N a b)
    (x : EraseLeaf X b) : ((netLeaf (netReduce N hc)) x).1 = (netLeaf N) x.1 :=
  @reduceCherry_leaf_val X V inst N a b hc x
private lemma rc_inDeg_nonleaf {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hc : netIsCherry N a b) (v : NetRCVerts N b) (hv_nl : v.1 ∉ Set.range (netLeaf N)) :
    netInDeg (netReduce N hc) v = netInDeg N v.1 :=
  @reduceCherry_inDegree_eq_of_notMem_range_leaf X V inst N a b hc v hv_nl
private lemma rc_root_val_ne {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hc : netIsCherry N a b) (hne : netLeafParent N a ≠ netRoot N) :
    (netRoot (netReduce N hc)).1 = netRoot N := @reduceCherry_root_val_of_ne X V inst N a b hc hne
private lemma rc_leafParent_ne_val {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hc : netIsCherry N a b) {x : EraseLeaf X b} (hxa : x.1 ≠ a)
    (hcard : 1 < @Fintype.card (NetRCVerts N b) (by classical exact inferInstance)) :
    (netLeafParent (netReduce N hc) x).1 = netLeafParent N x.1 :=
  @reduceCherry_leafParent_ne_val X V inst N a b hc x hxa hcard
private lemma rc_isRet_iff {N : @PhylogeneticNetwork X V inst} {a b : X} (hc : netIsCherry N a b)
    (v : NetRCVerts N b) : netIsRet (netReduce N hc) v ↔ netIsRet N v.1 :=
  @reduceCherry_isReticulation_iff X V inst N a b hc v
private lemma cut_adj_iff {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) (u v : NetCutVerts N a b) :
    (netDigraph (netCut N hr)).Adj u v ↔ (netDigraph N).Adj u.1 v.1 ∨
      (u.1 = netParent N (netLeafParent N a) ∧ v.1 = (netLeaf N) a) ∨
      (∃ hin2 : netInDeg N (netLeafParent N b) = 2,
        u.1 = netOtherParent N hr hin2 ∧ v.1 = (netLeaf N) b) :=
  @cutReticulatedCherry_adj_iff X V inst N a b hr u v
private lemma cut_leaf_val {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) (x : X) : ((netLeaf (netCut N hr)) x).1 = (netLeaf N) x :=
  @cutReticulatedCherry_leaf_val X V inst N a b hr x
private lemma cut_root_val {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) : (netRoot (netCut N hr)).1 = netRoot N :=
  @cutReticulatedCherry_root_val X V inst N a b hr
private lemma cut_card_gt_one {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) :
    1 < @Fintype.card (NetCutVerts N a b) (by classical exact inferInstance) :=
  @cutReticulatedCherry_card_gt_one X V inst N a b hr
private lemma cut_leafParent_ne_val {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) {x : X} (hxa : x ≠ a)
    (hxb : netInDeg N (netLeafParent N b) = 2 → x ≠ b) :
    (netLeafParent (netCut N hr) x).1 = netLeafParent N x :=
  @cutReticulatedCherry_leafParent_ne_val X V inst N a b hr x hxa hxb
private lemma cut_leafParent_b_typeI_val {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) (hin2 : netInDeg N (netLeafParent N b) = 2) :
    (netLeafParent (netCut N hr) b).1 = netOtherParent N hr hin2 :=
  @cutReticulatedCherry_leafParent_b_typeI_val X V inst N a b hr hin2
private lemma cut_isRet_iff {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) (v : NetCutVerts N a b) :
    netIsRet (netCut N hr) v ↔ netIsRet N v.1 :=
  @cutReticulatedCherry_isReticulation_iff X V inst N a b hr v
private lemma cut_inDeg_ne {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) (v : NetCutVerts N a b) (hv : v.1 ≠ netLeafParent N b)
    (hv_nl : v.1 ∉ Set.range (netLeaf N)) : netInDeg (netCut N hr) v = netInDeg N v.1 :=
  @cutReticulatedCherry_inDegree_eq_of_ne X V inst N a b hr v hv hv_nl
private lemma cut_inDeg_pb {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) (v : NetCutVerts N a b) (hv : v.1 = netLeafParent N b) :
    netInDeg (netCut N hr) v = netInDeg N (netLeafParent N b) - 1 :=
  @cutReticulatedCherry_inDegree_parent_b X V inst N a b hr v hv

private lemma adj_parent_b_iff' {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) (w : V) :
    (netDigraph N).Adj (N.leafParent b) w ↔ w = (netLeaf N) b := by
  have hr' := (N.isReticulatedCherry_iff).mp hr
  rw [N.adj_iff_eq_retChild hr'.2.2.1,
    ← (N.adj_iff_eq_retChild hr'.2.2.1).mp (N.leafParent_adj hr'.2.1 b)]

private lemma cherry_parent_ne_root_of_exists_other {N : @PhylogeneticNetwork X V inst}
    {a b : X} (hc : netIsCherry N a b) {v : V} (_hv_root : v ≠ netRoot N)
    (hv_nl : v ∉ Set.range (netLeaf N)) (hv_p : v ≠ N.leafParent a) :
    N.leafParent a ≠ netRoot N := by
  intro hroot
  have hreach := N.root_reflTransGen v
  dsimp only [netRoot] at hroot; rw [← hroot] at hreach
  rcases ReflTransGen.cases_head hreach with heq | ⟨c, hpc, hcv⟩
  · exact hv_p heq.symm
  · rcases (hc.adj_parent_iff c).mp hpc with rfl | rfl <;>
      rcases ReflTransGen.cases_head hcv with rfl | ⟨d, had, _⟩
    · exact hv_nl ⟨a, rfl⟩
    · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree a) d had
    · exact hv_nl ⟨b, rfl⟩
    · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) d had

private lemma cut_parent_leafParent {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : netIsRetCherry N a b) {x : X}
    (hlp : (netLeafParent (netCut N hr) x).1 = netLeafParent N x)
    (hpb : netLeafParent N x ≠ netLeafParent N b) (hin : netInDeg N (netLeafParent N x) = 1) :
    (netParent (netCut N hr) (netLeafParent (netCut N hr) x)).1 =
      netParent N (netLeafParent N x) := by
  classical
  let v := netLeafParent (netCut N hr) x
  have hv_nl : v.1 ∉ Set.range (netLeaf N) :=
    hlp ▸ N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 x
  have hv_pb : v.1 ≠ N.leafParent b := hlp ▸ hpb
  have hin_v : N.digraph.inDegree v.1 = 1 := hlp ▸ hin
  have hgp_adj := N.parent_adj hin_v
  have hgp_mem : N.parent v.1 ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → N.parent v.1 ≠ N.leafParent b) := by
    refine ⟨fun h ↦ ?_, fun _ h ↦ ?_⟩
    · have hadj : N.digraph.Adj (N.leafParent a) v.1 := by
        have h1 : N.digraph.Adj (N.parent v.1) v.1 := hgp_adj
        rw [h] at h1
        exact h1
      rcases (hr.adj_parent_a_iff v.1).mp hadj with ha | hpb'
      · exact hv_nl ⟨a, ha.symm⟩
      · exact hv_pb hpb'
    · have hadj : N.digraph.Adj (N.leafParent b) v.1 := by
        have h1 : N.digraph.Adj (N.parent v.1) v.1 := hgp_adj
        rw [h] at h1
        exact h1
      exact hv_nl ⟨b, ((adj_parent_b_iff' hr v.1).mp hadj).symm⟩
  exact (congrArg Subtype.val (@PhylogeneticNetwork.eq_parent_of_adj _ _ _ (netCut N hr) _ _
    ((cut_inDeg_ne hr v hv_pb hv_nl).trans hin_v)
    ((cut_adj_iff hr ⟨N.parent v.1, hgp_mem⟩ v).mpr (.inl hgp_adj))).symm).trans
    (congrArg (netParent N) hlp)

private lemma cut_otherParent_val {N : @PhylogeneticNetwork X V inst} {a₁ b₁ a₂ b₂ : X}
    (hr₁ : netIsRetCherry N a₁ b₁) (hr₂ : netIsRetCherry N a₂ b₂)
    (hr₂'1 : netIsRetCherry (netCut N hr₁) a₂ b₂)
    (hlpa₂ : (netLeafParent (netCut N hr₁) a₂).1 = netLeafParent N a₂)
    (hlpb₂ : (netLeafParent (netCut N hr₁) b₂).1 = netLeafParent N b₂)
    (hin2_1 : netInDeg (netCut N hr₁) (netLeafParent (netCut N hr₁) b₂) = 2)
    (hin2 : netInDeg N (netLeafParent N b₂) = 2) :
    (netOtherParent (netCut N hr₁) hr₂'1 hin2_1).1 = netOtherParent N hr₂ hin2 := by
  classical
  have hadj := netOtherParent_adj (netCut N hr₁) hr₂'1 hin2_1; rw [cut_adj_iff hr₁, hlpb₂] at hadj
  have hcard := ((N.isReticulatedCherry_iff).mp hr₂).2.1
  refine netEqOtherParent N hr₂ hin2
    (fun h ↦ netOtherParent_ne _ hr₂'1 hin2_1 (Subtype.ext (h.trans hlpa₂.symm))) ?_
  rcases hadj with h | ⟨_, ha⟩ | ⟨_, _, hb⟩
  · exact h
  · exact absurd ⟨a₁, ha.symm⟩ (N.leafParent_notMem_range_leaf hcard b₂)
  · exact absurd ⟨b₁, hb.symm⟩ (N.leafParent_notMem_range_leaf hcard b₂)

private lemma cut_preserves_retCherry {N : @PhylogeneticNetwork X V inst} {a₁ b₁ a₂ b₂ : X}
    (hr₁ : netIsRetCherry N a₁ b₁) (hr₂ : netIsRetCherry N a₂ b₂)
    (hlpa : (netLeafParent (netCut N hr₁) a₂).1 = netLeafParent N a₂)
    (hlpb : (netLeafParent (netCut N hr₁) b₂).1 = netLeafParent N b₂) :
    netIsRetCherry (netCut N hr₁) a₂ b₂ := by
  have hr₂' := netIsRetCherry_iff.mp hr₂
  exact netIsRetCherry_iff.mpr ⟨hr₂'.1, cut_card_gt_one hr₁,
    by rw [cut_isRet_iff hr₁, hlpb]; exact hr₂'.2.2.1,
    by rw [cut_adj_iff hr₁, hlpa, hlpb]; exact .inl hr₂'.2.2.2⟩

private lemma cut_cut_adj_iff {N : @PhylogeneticNetwork X V inst} {a₁ b₁ a₂ b₂ : X}
    (hr₁ : netIsRetCherry N a₁ b₁) (hr₂'1 : netIsRetCherry (netCut N hr₁) a₂ b₂)
    (hgp₂ : (netParent (netCut N hr₁) (netLeafParent (netCut N hr₁) a₂)).1 =
      netParent N (netLeafParent N a₂)) (u v : NetCutVerts (netCut N hr₁) a₂ b₂) :
    (netDigraph (netCut (netCut N hr₁) hr₂'1)).Adj u v ↔
      (netDigraph N).Adj u.1.1 v.1.1 ∨
        (u.1.1 = netParent N (netLeafParent N a₁) ∧ v.1.1 = (netLeaf N) a₁) ∨
        (∃ h₁ : netInDeg N (netLeafParent N b₁) = 2,
          u.1.1 = netOtherParent N hr₁ h₁ ∧ v.1.1 = (netLeaf N) b₁) ∨
        (u.1.1 = netParent N (netLeafParent N a₂) ∧ v.1.1 = (netLeaf N) a₂) ∨
        (∃ h₂ : netInDeg (netCut N hr₁) (netLeafParent (netCut N hr₁) b₂) = 2,
          u.1.1 = (netOtherParent (netCut N hr₁) hr₂'1 h₂).1 ∧ v.1.1 = (netLeaf N) b₂) := by
  rw [cut_adj_iff hr₂'1, cut_adj_iff hr₁]
  simp_rw [Subtype.ext_iff, hgp₂, cut_leaf_val, or_assoc]

private lemma cut_typeI_rc_adj_iff {N : @PhylogeneticNetwork X V inst} {a₁ b₁ a₂ : X}
    (hr₁ : netIsRetCherry N a₁ b₁) (hc : netIsCherry (netCut N hr₁) a₂ b₁)
    (hnr : netLeafParent (netCut N hr₁) a₂ ≠ netRoot (netCut N hr₁))
    (hgp : (netParent (netCut N hr₁) (netLeafParent (netCut N hr₁) a₂)).1 =
      netParent N (netLeafParent N a₂)) (u v : NetRCVerts (netCut N hr₁) b₁) :
    (netDigraph (netReduce (netCut N hr₁) hc)).Adj u v ↔
      (netDigraph N).Adj u.1.1 v.1.1 ∨
        (u.1.1 = netParent N (netLeafParent N a₁) ∧ v.1.1 = (netLeaf N) a₁) ∨
        (u.1.1 = netParent N (netLeafParent N a₂) ∧ v.1.1 = (netLeaf N) a₂) := by
  rw [rc_adj_iff hc, cut_adj_iff hr₁, and_iff_right hnr]
  have hvb : ¬ (∃ h : netInDeg N (netLeafParent N b₁) = 2,
      u.1.1 = netOtherParent N hr₁ h ∧ v.1.1 = (netLeaf N) b₁) := fun ⟨_, _, h⟩ ↦
    v.2.1 (Subtype.ext (h.trans (cut_leaf_val hr₁ b₁).symm))
  simp_rw [Subtype.ext_iff, hgp, cut_leaf_val, hvb, or_false, or_assoc]

end

private def netIsoSymm {X₁ X₂ V₁ V₂ : Type*} {inst₁ : Fintype V₁} {inst₂ : Fintype V₂}
    {e : X₁ ≃ X₂} {N₁ : @PhylogeneticNetwork X₁ V₁ inst₁} {N₂ : @PhylogeneticNetwork X₂ V₂ inst₂}
    (φ : @NetworkIsoAlong X₁ X₂ V₁ V₂ inst₁ inst₂ e N₁ N₂) :
    @NetworkIsoAlong X₂ X₁ V₂ V₁ inst₂ inst₁ e.symm N₂ N₁ :=
  @NetworkIsoAlong.symm X₁ X₂ V₁ V₂ inst₁ inst₂ e N₁ N₂ φ

private lemma exists_common_step {X₁ X₂ : Type u} {V₁ V₂ : Type v}
    {inst₁ : Fintype V₁} {inst₂ : Fintype V₂}
    {N₁ : @PhylogeneticNetwork X₁ V₁ inst₁} {N₂ : @PhylogeneticNetwork X₂ V₂ inst₂}
    {X₃ : Type u} {V₃ : Type v} {inst₃ : Fintype V₃} {N₃ : @PhylogeneticNetwork X₃ V₃ inst₃}
    (h₁ : @CherryStep X₁ X₃ V₁ V₃ inst₁ inst₃ N₁ N₃)
    (h₂ : @CherryStep X₂ X₃ V₂ V₃ inst₂ inst₃ N₂ N₃) :
    ∃ (X₃ : Type u) (V₃ : Type v) (_ : Fintype V₃) (N₃ : PhylogeneticNetwork X₃ V₃),
      @CherryStep X₁ X₃ V₁ V₃ inst₁ _ N₁ N₃ ∧ @CherryStep X₂ X₃ V₂ V₃ inst₂ _ N₂ N₃ :=
  ⟨X₃, V₃, inst₃, N₃, h₁, h₂⟩

private lemma net_cherryStep_of_rc_iso {X₁ X₂ V₁ V₂ : Type*}
    {inst₁ : Fintype V₁} {inst₂ : Fintype V₂}
    {N₁ : @PhylogeneticNetwork X₁ V₁ inst₁} {N₂ : @PhylogeneticNetwork X₂ V₂ inst₂}
    {a b : X₁} (hc : netIsCherry N₁ a b) {e : EraseLeaf X₁ b ≃ X₂}
    (φ : @NetworkIsoAlong (EraseLeaf X₁ b) X₂ (NetRCVerts N₁ b) V₂
      (by classical exact inferInstance) inst₂ e (netReduce N₁ hc) N₂) :
    @CherryStep X₁ X₂ V₁ V₂ inst₁ inst₂ N₁ N₂ := by
  rw [cherryStep_iff]; exact Or.inl ⟨a, b, hc, e, ⟨φ⟩⟩

private lemma net_cherryStep_of_cut_iso {X₁ X₂ V₁ V₂ : Type*}
    {inst₁ : Fintype V₁} {inst₂ : Fintype V₂}
    {N₁ : @PhylogeneticNetwork X₁ V₁ inst₁} {N₂ : @PhylogeneticNetwork X₂ V₂ inst₂}
    {a b : X₁} (hr : netIsRetCherry N₁ a b) {e : X₁ ≃ X₂}
    (φ : @NetworkIsoAlong X₁ X₂ (NetCutVerts N₁ a b) V₂
      (by classical exact inferInstance) inst₂ e (netCut N₁ hr) N₂) :
    @CherryStep X₁ X₂ V₁ V₂ inst₁ inst₂ N₁ N₂ := by
  rw [cherryStep_iff]; exact Or.inr ⟨a, b, hr, e, ⟨φ⟩⟩

private lemma exists_inDeg_eq_two_congr {V : Type*} {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {q₁ : d₁ = 2 → V} {q₂ : d₂ = 2 → V} (hq : ∀ h₁ h₂, q₁ h₁ = q₂ h₂) {u v b : V} :
    (∃ h₁ : d₁ = 2, u = q₁ h₁ ∧ v = b) ↔ (∃ h₂ : d₂ = 2, u = q₂ h₂ ∧ v = b) :=
  ⟨fun ⟨h₁, hu, hv⟩ ↦ ⟨hd ▸ h₁, hu.trans (hq h₁ _), hv⟩,
   fun ⟨h₂, hu, hv⟩ ↦ ⟨hd.symm ▸ h₂, hu.trans (hq _ h₂).symm, hv⟩⟩

private lemma diamond_retCherry_retCherry_comm {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} {a₁ b₁ a₂ b₂ : X}
    (hr₁ : netIsRetCherry N a₁ b₁) (hr₂ : netIsRetCherry N a₂ b₂)
    (hpa : netLeafParent N a₁ ≠ netLeafParent N a₂)
    (hno : netLeafParent N b₁ = netLeafParent N b₂ → netInDeg N (netLeafParent N b₁) ≠ 2) :
    ∃ (X₃ : Type u) (V₃ : Type v) (_ : Fintype V₃) (N₃ : PhylogeneticNetwork X₃ V₃),
      @CherryStep X X₃ (NetCutVerts N a₁ b₁) V₃
        (by classical exact inferInstance) _ (netCut N hr₁) N₃ ∧
      @CherryStep X X₃ (NetCutVerts N a₂ b₂) V₃
        (by classical exact inferInstance) _ (netCut N hr₂) N₃ := by
  classical
  have hr₁' := (N.isReticulatedCherry_iff).mp hr₁
  have hr₂' := (N.isReticulatedCherry_iff).mp hr₂
  have hpa1_pb2 : N.leafParent a₁ ≠ N.leafParent b₂ :=
    fun h ↦ hr₁.parent_a_not_reticulation (h ▸ hr₂'.2.2.1)
  have hpa2_pb1 : N.leafParent a₂ ≠ N.leafParent b₁ :=
    fun h ↦ hr₂.parent_a_not_reticulation (h ▸ hr₁'.2.2.1)
  have ha1_ne_a2 : a₁ ≠ a₂ := fun h ↦ hpa (congrArg N.leafParent h)
  have ha1_ne_b2 : a₁ ≠ b₂ := fun h ↦ hpa1_pb2 (congrArg N.leafParent h)
  have ha2_ne_b1 : a₂ ≠ b₁ := fun h ↦ hpa2_pb1 (congrArg N.leafParent h)
  let N₁' := netCut N hr₁; let N₂' := netCut N hr₂
  have hlpa₂ := cut_leafParent_ne_val hr₁ ha1_ne_a2.symm (fun _ ↦ ha2_ne_b1)
  have hlpb₂ := cut_leafParent_ne_val hr₁ ha1_ne_b2.symm
    (fun h2 heq ↦ hno (congrArg (netLeafParent N) heq.symm) h2)
  have hlpa₁ := cut_leafParent_ne_val hr₂ ha1_ne_a2 (fun _ ↦ ha1_ne_b2)
  have hlpb₁ := cut_leafParent_ne_val hr₂ ha2_ne_b1.symm
    (fun h2 heq ↦ hno (congrArg (netLeafParent N) heq)
      (congrArg (netInDeg N) (congrArg (netLeafParent N) heq) ▸ h2))
  have hr₂'1 := cut_preserves_retCherry hr₁ hr₂ hlpa₂ hlpb₂
  have hr₁'2 := cut_preserves_retCherry hr₂ hr₁ hlpa₁ hlpb₁
  have hgp₂ := cut_parent_leafParent hr₁ hlpa₂ hpa2_pb1
    ((N.isTreeVertex_iff).mp hr₂.parent_a_isTreeVertex).1
  have hgp₁ := cut_parent_leafParent hr₂ hlpa₁ hpa1_pb2
    ((N.isTreeVertex_iff).mp hr₁.parent_a_isTreeVertex).1
  let E₁ : V → V → Prop := fun u v ↦
    (∃ h₁ : netInDeg N (netLeafParent N b₁) = 2,
      u = netOtherParent N hr₁ h₁ ∧ v = (netLeaf N) b₁) ∨
    (∃ h₂ : netInDeg N₁' (netLeafParent N₁' b₂) = 2,
      u = (netOtherParent N₁' hr₂'1 h₂).1 ∧ v = (netLeaf N) b₂)
  let E₂ : V → V → Prop := fun u v ↦
    (∃ h₂ : netInDeg N (netLeafParent N b₂) = 2,
      u = netOtherParent N hr₂ h₂ ∧ v = (netLeaf N) b₂) ∨
    (∃ h₁ : netInDeg N₂' (netLeafParent N₂' b₁) = 2,
      u = (netOtherParent N₂' hr₁'2 h₁).1 ∧ v = (netLeaf N) b₁)
  have hbridge :
      (∀ u : NetCutVerts N₁' a₂ b₂,
        (netInDeg N (netLeafParent N b₂) = 2 → u.1.1 ≠ netLeafParent N b₂) ∧
        (netInDeg N₂' (netLeafParent N₂' b₁) = 2 → u.1.1 ≠ netLeafParent N b₁)) ∧
      (∀ w : NetCutVerts N₂' a₁ b₁,
        (netInDeg N (netLeafParent N b₁) = 2 → w.1.1 ≠ netLeafParent N b₁) ∧
        (netInDeg N₁' (netLeafParent N₁' b₂) = 2 → w.1.1 ≠ netLeafParent N b₂)) ∧
      (∀ u v : V, E₂ u v ↔ E₁ u v) := by
    by_cases hpb : netLeafParent N b₁ = netLeafParent N b₂
    · have hb : b₂ = b₁ := N.leaf.injective ((adj_parent_b_iff' hr₁ (N.leaf b₂)).mp
        ((show N.leafParent b₁ = N.leafParent b₂ from hpb) ▸ N.leafParent_adj hr₂'.2.1 b₂))
      subst b₂
      have hin2 : netInDeg N (netLeafParent N b₁) ≠ 2 := hno hpb
      have hin_pb1 := cut_inDeg_pb hr₁ (netLeafParent N₁' b₁) hlpb₂
      have hin_pb2 := cut_inDeg_pb hr₂ (netLeafParent N₂' b₁) hlpb₁
      have hother_eq : ∀ (h_1 : netInDeg N₁' (netLeafParent N₁' b₁) = 2)
          (h_2 : netInDeg N₂' (netLeafParent N₂' b₁) = 2),
          (netOtherParent N₁' hr₂'1 h_1).1 = (netOtherParent N₂' hr₁'2 h_2).1 := fun h_1 h_2 ↦ by
        let q₁ := netOtherParent N₁' hr₂'1 h_1
        have hq₁_N : (netDigraph N).Adj q₁.1 (netLeafParent N b₁) := by
          have hadj := netOtherParent_adj N₁' hr₂'1 h_1; rw [cut_adj_iff hr₁, hlpb₂] at hadj
          rcases hadj with h | ⟨_, ha⟩ | ⟨_, _, hb⟩
          · exact h
          · exact absurd ⟨a₁, ha.symm⟩ (N.leafParent_notMem_range_leaf hr₁'.2.1 b₁)
          · exact absurd ⟨b₁, hb.symm⟩ (N.leafParent_notMem_range_leaf hr₁'.2.1 b₁)
        have hq₁_cut : (netDigraph N₂').Adj ⟨q₁.1,
              fun h ↦ netOtherParent_ne N₁' hr₂'1 h_1 (Subtype.ext (h.trans hlpa₂.symm)),
              fun h2 ↦ absurd h2 hin2⟩ (netLeafParent N₂' b₁) := by
          rw [cut_adj_iff hr₂, hlpb₁]; exact .inl hq₁_N
        exact congrArg Subtype.val (netEqOtherParent N₂' hr₁'2 h_2
          (fun h ↦ q₁.2.1 ((congrArg Subtype.val h).trans hlpa₁)) hq₁_cut)
      refine ⟨fun u ↦ ⟨fun h ↦ absurd h hin2, fun h heq ↦
          u.2.2 (hin_pb1.trans (hin_pb2.symm.trans h)) (Subtype.ext (heq.trans hlpb₂.symm))⟩,
        fun w ↦ ⟨fun h ↦ absurd h hin2, fun h heq ↦
          w.2.2 (hin_pb2.trans (hin_pb1.symm.trans h)) (Subtype.ext (heq.trans hlpb₁.symm))⟩,
        fun u v ↦ ?_⟩
      simp only [E₁, E₂, hin2, IsEmpty.exists_iff, false_or]
      exact exists_inDeg_eq_two_congr (hin_pb2.trans hin_pb1.symm)
        (fun h_2 h_1 ↦ (hother_eq h_1 h_2).symm)
    · have hin_pb2 : netInDeg N₁' (netLeafParent N₁' b₂) = netInDeg N (netLeafParent N b₂) :=
        (cut_inDeg_ne hr₁ _ (hlpb₂ ▸ Ne.symm hpb)
          (hlpb₂ ▸ N.leafParent_notMem_range_leaf hr₂'.2.1 b₂)).trans (congrArg _ hlpb₂)
      have hin_pb1 : netInDeg N₂' (netLeafParent N₂' b₁) = netInDeg N (netLeafParent N b₁) :=
        (cut_inDeg_ne hr₂ _ (hlpb₁ ▸ hpb)
          (hlpb₁ ▸ N.leafParent_notMem_range_leaf hr₁'.2.1 b₁)).trans (congrArg _ hlpb₁)
      have hother2_eq := cut_otherParent_val hr₁ hr₂ hr₂'1 hlpa₂ hlpb₂
      have hother1_eq := cut_otherParent_val hr₂ hr₁ hr₁'2 hlpa₁ hlpb₁
      refine ⟨fun u ↦ ⟨fun h heq ↦ u.2.2 (hin_pb2.trans h) (Subtype.ext (heq.trans hlpb₂.symm)),
          fun h ↦ u.1.2.2 (hin_pb1.symm.trans h)⟩,
        fun w ↦ ⟨fun h heq ↦ w.2.2 (hin_pb1.trans h) (Subtype.ext (heq.trans hlpb₁.symm)),
          fun h ↦ w.1.2.2 (hin_pb2.symm.trans h)⟩,
        fun u v ↦ ?_⟩
      have h2 := exists_inDeg_eq_two_congr hin_pb2 (fun h2' h2 ↦ hother2_eq h2' h2)
        (u := u) (v := v) (b := (netLeaf N) b₂)
      have h1 := exists_inDeg_eq_two_congr hin_pb1 (fun h1' h1 ↦ hother1_eq h1' h1)
        (u := u) (v := v) (b := (netLeaf N) b₁)
      dsimp only [E₁, E₂]; rw [← h2, h1, or_comm]
  let vEquiv : NetCutVerts N₁' a₂ b₂ ≃ NetCutVerts N₂' a₁ b₁ :=
    { toFun := fun u ↦ ⟨⟨u.1.1, fun h ↦ u.2.1 (Subtype.ext (h.trans hlpa₂.symm)),
          (hbridge.1 u).1⟩, fun h ↦ u.1.2.1 ((congrArg Subtype.val h).trans hlpa₁),
          fun h2 h ↦ (hbridge.1 u).2 h2 ((congrArg Subtype.val h).trans hlpb₁)⟩
      invFun := fun w ↦ ⟨⟨w.1.1, fun h ↦ w.2.1 (Subtype.ext (h.trans hlpa₁.symm)),
          (hbridge.2.1 w).1⟩, fun h ↦ w.1.2.1 ((congrArg Subtype.val h).trans hlpa₂),
          fun h2 h ↦ (hbridge.2.1 w).2 h2 ((congrArg Subtype.val h).trans hlpb₂)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let P : V → V → Prop := fun u v ↦ (netDigraph N).Adj u v ∨
    (u = netParent N (netLeafParent N a₁) ∧ v = (netLeaf N) a₁) ∨
    (u = netParent N (netLeafParent N a₂) ∧ v = (netLeaf N) a₂) ∨ E₁ u v
  have hM₁_adj : ∀ u v : NetCutVerts N₁' a₂ b₂,
      (netDigraph (netCut N₁' hr₂'1)).Adj u v ↔ P u.1.1 v.1.1 := fun u v ↦ by
    rw [cut_cut_adj_iff hr₁ hr₂'1 hgp₂ u v]; exact or_congr_right (or_congr_right or_left_comm)
  have hM₂_adj : ∀ u v : NetCutVerts N₂' a₁ b₁,
      (netDigraph (netCut N₂' hr₁'2)).Adj u v ↔ P u.1.1 v.1.1 := fun u v ↦ by
    rw [cut_cut_adj_iff hr₂ hr₁'2 hgp₁ u v]
    exact or_congr_right ((or_congr_right or_left_comm).trans
      (or_left_comm.trans (or_congr_right (or_congr_right (hbridge.2.2 u.1.1 v.1.1)))))
  have hiso := isoOfValEquiv (fun u : NetCutVerts N₁' a₂ b₂ ↦ u.1.1)
    (fun w : NetCutVerts N₂' a₁ b₁ ↦ w.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    (Equiv.refl _) vEquiv (fun _ ↦ rfl) P hM₁_adj hM₂_adj fun x ↦ by
      rw [cut_leaf_val hr₂'1, cut_leaf_val hr₁, cut_leaf_val hr₁'2, cut_leaf_val hr₂]; rfl
  exact exists_common_step (net_cherryStep_cut N₁' hr₂'1)
    (net_cherryStep_of_cut_iso hr₁'2 (netIsoSymm hiso))

private lemma diamond_retCherry_retCherry {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} {a₁ b₁ a₂ b₂ : X}
    (hr₁ : N.IsReticulatedCherry a₁ b₁) (hr₂ : N.IsReticulatedCherry a₂ b₂) :
    (∃ e : X ≃ X,
      Nonempty (@NetworkIsoAlong X X (CutCherryVerts N a₁ b₁) (CutCherryVerts N a₂ b₂)
        (by classical exact inferInstance) (by classical exact inferInstance)
        e (cutReticulatedCherry N hr₁) (cutReticulatedCherry N hr₂))) ∨
    (∃ (X₃ : Type u) (V₃ : Type v) (_ : Fintype V₃) (N₃ : PhylogeneticNetwork X₃ V₃),
      @CherryStep X X₃ (CutCherryVerts N a₁ b₁) V₃
        (by classical exact inferInstance) _ (cutReticulatedCherry N hr₁) N₃ ∧
      @CherryStep X X₃ (CutCherryVerts N a₂ b₂) V₃
        (by classical exact inferInstance) _ (cutReticulatedCherry N hr₂) N₃) := by
  classical
  have hr₁' := (N.isReticulatedCherry_iff).mp hr₁
  have hr₂' := (N.isReticulatedCherry_iff).mp hr₂
  by_cases hpa : N.leafParent a₁ = N.leafParent a₂
  · have hpb : N.leafParent b₁ = N.leafParent b₂ := by
      rcases (hr₁.adj_parent_a_iff (N.leafParent b₂)).mp (hpa ▸ hr₂'.2.2.2) with ha | hpb
      · exact absurd ⟨a₁, ha.symm⟩ (N.leafParent_notMem_range_leaf hr₂'.2.1 b₂)
      · exact hpb.symm
    have hb : b₂ = b₁ := N.leaf.injective ((adj_parent_b_iff' hr₁ (N.leaf b₂)).mp
      (hpb ▸ N.leafParent_adj hr₂'.2.1 b₂))
    have ha : a₂ = a₁ := by
      rcases (hr₁.adj_parent_a_iff (N.leaf a₂)).mp (hpa ▸ N.leafParent_adj hr₂'.2.1 a₂) with
          ha | hpb'
      · exact N.leaf.injective ha
      · exact absurd ⟨a₂, hpb'⟩ (N.leafParent_notMem_range_leaf hr₁'.2.1 b₁)
    subst b₂; subst a₂; exact .inl ⟨Equiv.refl _, ⟨NetworkIsoAlong.refl _⟩⟩
  · by_cases h_typeI : netLeafParent N b₁ = netLeafParent N b₂ ∧
        netInDeg N (netLeafParent N b₁) = 2
    · rcases h_typeI with ⟨hpb, hin2⟩
      have hb : b₂ = b₁ := N.leaf.injective ((adj_parent_b_iff' hr₁ (N.leaf b₂)).mp
        ((show N.leafParent b₁ = N.leafParent b₂ from hpb) ▸ N.leafParent_adj hr₂'.2.1 b₂))
      subst b₂
      have hpa1_pb : netLeafParent N a₁ ≠ netLeafParent N b₁ := fun h ↦
        hr₁.parent_a_not_reticulation ((netLeafParent_eq N a₁ ▸ h) ▸ hr₁'.2.2.1)
      have hpa2_pb : netLeafParent N a₂ ≠ netLeafParent N b₁ := fun h ↦
        hr₂.parent_a_not_reticulation ((netLeafParent_eq N a₂ ▸ h) ▸ hr₁'.2.2.1)
      have ha1_ne_a2 : a₁ ≠ a₂ := fun h ↦ hpa (congrArg N.leafParent h)
      let N₁' := netCut N hr₁; let N₂' := netCut N hr₂
      have hlpa₂ := cut_leafParent_ne_val hr₁ ha1_ne_a2.symm (fun _ ↦ hr₂'.1)
      have hlpa₁ := cut_leafParent_ne_val hr₂ ha1_ne_a2 (fun _ ↦ hr₁'.1)
      have hlpb1_eq : (netLeafParent N₁' b₁).1 = netLeafParent N a₂ :=
        (cut_leafParent_b_typeI_val hr₁ hin2).trans
          (netEqOtherParent N hr₁ hin2 (Ne.symm hpa) hr₂'.2.2.2).symm
      have hlpb2_eq : (netLeafParent N₂' b₁).1 = netLeafParent N a₁ :=
        (cut_leafParent_b_typeI_val hr₂ hin2).trans
          (netEqOtherParent N hr₂ hin2 hpa hr₁'.2.2.2).symm
      have hc₁' : netIsCherry N₁' a₂ b₁ := netIsCherry_iff.mpr
        ⟨hr₂'.1, cut_card_gt_one hr₁, Subtype.ext (hlpa₂.trans hlpb1_eq.symm)⟩
      have hc₂' : netIsCherry N₂' a₁ b₁ := netIsCherry_iff.mpr
        ⟨hr₁'.1, cut_card_gt_one hr₂, Subtype.ext (hlpa₁.trans hlpb2_eq.symm)⟩
      have hnr₁ : netLeafParent N₁' a₂ ≠ netRoot N₁' := fun h ↦ hr₂.parent_a_isTreeVertex.ne_root
        (by have hv := congrArg Subtype.val h; rwa [hlpa₂, cut_root_val hr₁] at hv)
      have hnr₂ : netLeafParent N₂' a₁ ≠ netRoot N₂' := fun h ↦ hr₁.parent_a_isTreeVertex.ne_root
        (by have hv := congrArg Subtype.val h; rwa [hlpa₁, cut_root_val hr₂] at hv)
      have hgp₂ := cut_parent_leafParent hr₁ hlpa₂ hpa2_pb
        ((N.isTreeVertex_iff).mp hr₂.parent_a_isTreeVertex).1
      have hgp₁ := cut_parent_leafParent hr₂ hlpa₁ hpa1_pb
        ((N.isTreeVertex_iff).mp hr₁.parent_a_isTreeVertex).1
      let vEquiv : NetRCVerts N₁' b₁ ≃ NetRCVerts N₂' b₁ :=
        { toFun := fun u ↦ ⟨⟨u.1.1, fun h ↦ u.2.2 (Subtype.ext (h.trans hlpb1_eq.symm)),
              fun _ h ↦ u.1.2.2 hin2 h⟩,
            fun h ↦ u.2.1 (Subtype.ext ((congrArg Subtype.val h).trans
              ((cut_leaf_val hr₂ b₁).trans (cut_leaf_val hr₁ b₁).symm))),
            fun h ↦ u.1.2.1 ((congrArg Subtype.val h).trans hlpb2_eq)⟩
          invFun := fun w ↦ ⟨⟨w.1.1, fun h ↦ w.2.2 (Subtype.ext (h.trans hlpb2_eq.symm)),
              fun _ h ↦ w.1.2.2 hin2 h⟩,
            fun h ↦ w.2.1 (Subtype.ext ((congrArg Subtype.val h).trans
              ((cut_leaf_val hr₁ b₁).trans (cut_leaf_val hr₂ b₁).symm))),
            fun h ↦ w.1.2.1 ((congrArg Subtype.val h).trans hlpb1_eq)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      let P : V → V → Prop := fun u v ↦ (netDigraph N).Adj u v ∨
        (u = netParent N (netLeafParent N a₁) ∧ v = (netLeaf N) a₁) ∨
        (u = netParent N (netLeafParent N a₂) ∧ v = (netLeaf N) a₂)
      have hiso := isoOfValEquiv (fun u : NetRCVerts N₁' b₁ ↦ u.1.1)
        (fun w : NetRCVerts N₂' b₁ ↦ w.1.1) (Subtype.val_injective.comp Subtype.val_injective)
        (Equiv.refl _) vEquiv (fun _ ↦ rfl) P (cut_typeI_rc_adj_iff hr₁ hc₁' hnr₁ hgp₂)
        (fun u v ↦ by
          rw [cut_typeI_rc_adj_iff hr₂ hc₂' hnr₂ hgp₁ u v]; exact or_congr_right or_comm)
        fun x ↦ by rw [rc_leaf_val hc₁', cut_leaf_val hr₁, rc_leaf_val hc₂', cut_leaf_val hr₂]; rfl
      exact .inr (exists_common_step (net_cherryStep_cherry N₁' hc₁')
        (net_cherryStep_of_rc_iso hc₂' (netIsoSymm hiso)))
    · exact .inr (diamond_retCherry_retCherry_comm hr₁ hr₂ hpa fun hpb hin ↦ h_typeI ⟨hpb, hin⟩)

private lemma cherryStep_lift_left
    {X₁' : Type u₁} {V₁' : Type v₁} [Fintype V₁'] {X₁ : Type u} {V₁ : Type v} [Fintype V₁]
    {X₃ : Type u₃} {V₃ : Type v₃} [Fintype V₃]
    {N₁' : PhylogeneticNetwork X₁' V₁'} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₃ : PhylogeneticNetwork X₃ V₃} {e₁ : X₁' ≃ X₁}
    (φ : NetworkIsoAlong e₁ N₁' N₁) (hstep : CherryStep N₁ N₃) :
    ∃ (X₃' : Type u₁) (V₃' : Type v₁) (_ : Fintype V₃') (N₃' : PhylogeneticNetwork X₃' V₃')
      (e' : X₃ ≃ X₃'), Nonempty (NetworkIsoAlong e' N₃ N₃') ∧ CherryStep N₁' N₃' := by
  classical
  rw [cherryStep_iff] at hstep
  rcases hstep with ⟨a, b, hc, e₃, ⟨ψ⟩⟩ | ⟨a, b, hr, e₃, ⟨ψ⟩⟩
  · exact ⟨_, _, _, reduceCherry N₁' ((φ.symm.isCherry_iff).mpr hc),
      e₃.symm.trans (eraseLeafEquiv e₁.symm b), ⟨ψ.symm.trans (φ.symm.reduceCherry hc)⟩,
      cherryStep_cherry N₁' _⟩
  · exact ⟨_, _, _, cutReticulatedCherry N₁' ((φ.symm.isReticulatedCherry_iff).mpr hr),
      e₃.symm.trans e₁.symm, ⟨ψ.symm.trans (φ.symm.cutReticulatedCherry hr)⟩,
      cherryStep_cut N₁' _⟩

/-- One-step diamond confluence for cherry reductions (`orchard2.tex`, Section 2). -/
theorem cherryStep_diamond
    {X : Type u} {V : Type v} [Fintype V]
    {X₁ : Type u₁} {V₁ : Type v₁} [Fintype V₁]
    {X₂ : Type u₂} {V₂ : Type v₂} [Fintype V₂]
    {N : PhylogeneticNetwork X V}
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (h₁ : CherryStep N N₁) (h₂ : CherryStep N N₂) :
    (∃ e : X₁ ≃ X₂, Nonempty (NetworkIsoAlong e N₁ N₂)) ∨
    (∃ (X₃ : Type u₁) (V₃ : Type v₁) (_ : Fintype V₃) (N₃ : PhylogeneticNetwork X₃ V₃),
      CherryStep N₁ N₃ ∧ CherryStep N₂ N₃) := by
  classical
  have finish : ∀ {A₁ A₂ : Type u} {B₁ B₂ : Type v} {instB₁ : Fintype B₁} {instB₂ : Fintype B₂}
      {M₁ : @PhylogeneticNetwork A₁ B₁ instB₁} {M₂ : @PhylogeneticNetwork A₂ B₂ instB₂}
      {e₁ : A₁ ≃ X₁} {e₂ : A₂ ≃ X₂}
      (φ₁ : @NetworkIsoAlong A₁ X₁ B₁ V₁ instB₁ _ e₁ M₁ N₁)
      (φ₂ : @NetworkIsoAlong A₂ X₂ B₂ V₂ instB₂ _ e₂ M₂ N₂),
      ((∃ e : A₁ ≃ A₂, Nonempty (@NetworkIsoAlong A₁ A₂ B₁ B₂ instB₁ instB₂ e M₁ M₂)) ∨
        (∃ (X₃ : Type u) (V₃ : Type v) (instV₃ : Fintype V₃)
          (N₃ : @PhylogeneticNetwork X₃ V₃ instV₃),
          @CherryStep A₁ X₃ B₁ V₃ instB₁ instV₃ M₁ N₃ ∧
          @CherryStep A₂ X₃ B₂ V₃ instB₂ instV₃ M₂ N₃)) →
      (∃ e : X₁ ≃ X₂, Nonempty (NetworkIsoAlong e N₁ N₂)) ∨
      (∃ (X₃ : Type u₁) (V₃ : Type v₁) (_ : Fintype V₃) (N₃ : PhylogeneticNetwork X₃ V₃),
        CherryStep N₁ N₃ ∧ CherryStep N₂ N₃) := by
    rintro _ _ _ _ _ _ _ _ _ _ φ₁ φ₂ (⟨e, ⟨ψ⟩⟩ | ⟨_, _, _, _, hM₁, hM₂⟩)
    · exact .inl ⟨_, ⟨φ₁.symm.trans (ψ.trans φ₂)⟩⟩
    · obtain ⟨_, _, _, _, _, ⟨ψ'⟩, hN₁⟩ := cherryStep_lift_left φ₁.symm hM₁
      exact .inr ⟨_, _, inferInstance, _, hN₁, (hM₂.of_iso_left φ₂.symm).of_iso_right ψ'⟩
  rw [cherryStep_iff] at h₁ h₂
  rcases h₁ with ⟨_, _, hc₁, _, ⟨φ₁⟩⟩ | ⟨_, _, hr₁, _, ⟨φ₁⟩⟩ <;>
    rcases h₂ with ⟨_, _, hc₂, _, ⟨φ₂⟩⟩ | ⟨_, _, hr₂, _, ⟨φ₂⟩⟩
  · exact finish φ₁ φ₂ (diamond_cherry_cherry hc₁ hc₂)
  · exact finish φ₁ φ₂ (.inr (diamond_cherry_retCherry hc₁ hr₂))
  · obtain ⟨_, _, _, _, hM₂, hM₁⟩ := diamond_cherry_retCherry hc₂ hr₁
    exact finish φ₁ φ₂ (.inr ⟨_, _, _, _, hM₁, hM₂⟩)
  · exact finish φ₁ φ₂ (diamond_retCherry_retCherry hr₁ hr₂)

end DiamondConfluence

section PropositionOrchardAndAppendix

private lemma isOrchard_of_cherryStep_same_aux :
    ∀ n : ℕ, ∀ {X : Type u} {V : Type v} [Fintype V]
      {X₁ : Type u} {V₁ : Type v} [Fintype V₁]
      {N : PhylogeneticNetwork X V} {N₁ : PhylogeneticNetwork X₁ V₁},
      Fintype.card V = n → N.IsOrchard → CherryStep N N₁ → N₁.IsOrchard := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X V _ X₁ V₁ _ N N₁ hcard ho hstep
    rw [PhylogeneticNetwork.isOrchard_iff] at ho
    rcases ho with ⟨X', V', _, N', hseq, h1⟩
    rcases hseq.cases_head with ⟨_, ⟨ψ_end⟩⟩ | ⟨X₂, V₂, _, N₂, hstep₂, hrest⟩
    · have := hstep.one_lt_card_left; have := ψ_end.card_eq.trans h1; omega
    · have hN₂ : N₂.IsOrchard :=
        (PhylogeneticNetwork.isOrchard_iff N₂).mpr ⟨X', V', inferInstance, N', hrest, h1⟩
      rcases cherryStep_diamond hstep hstep₂ with ⟨_, ⟨φ⟩⟩ | ⟨_, _, _, _, h₁₃, h₂₃⟩
      · exact hN₂.of_networkIsoAlong φ.symm
      · exact isOrchard_of_cherryStep h₁₃ (ih _ (hcard ▸ hstep₂.card_lt) rfl hN₂ h₂₃)

theorem PhylogeneticNetwork.IsOrchard.of_cherryStep
    {X₁ : Type u₁} {V₁ : Type v₁} [Fintype V₁]
    {X₂ : Type u₂} {V₂ : Type v₂} [Fintype V₂]
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (ho : N₁.IsOrchard) (hstep : CherryStep N₁ N₂) : N₂.IsOrchard := by
  classical
  rw [cherryStep_iff] at hstep
  rcases hstep with ⟨a, b, hc, _, ⟨φ⟩⟩ | ⟨a, b, hr, _, ⟨φ⟩⟩
  · exact (isOrchard_of_cherryStep_same_aux (Fintype.card V₁) rfl ho
      (cherryStep_cherry N₁ hc)).of_networkIsoAlong φ
  · exact (isOrchard_of_cherryStep_same_aux (Fintype.card V₁) rfl ho
      (cherryStep_cut N₁ hr)).of_networkIsoAlong φ

theorem PhylogeneticNetwork.IsOrchard.of_cherryReductionSeq
    {X : Type u} {V : Type v} [Fintype V] {X' : Type u} {V' : Type v} [Fintype V']
    {N : PhylogeneticNetwork X V} {N' : PhylogeneticNetwork X' V'}
    (ho : N.IsOrchard) (hseq : CherryReductionSeq N N') : N'.IsOrchard := by
  induction hseq with
  | refl => exact ho
  | tail _ hs ih => exact (ih ho).of_cherryStep hs

/-- `Proposition pro:orchard` (`orchard2.tex:143-148`): every maximal cherry-reduction sequence
of an orchard network terminates at a single-vertex network. -/
theorem orchard_complete_of_maximal
    {X : Type u} {V : Type v} [Fintype V] {X' : Type u} {V' : Type v} [Fintype V']
    {N : PhylogeneticNetwork X V} {N' : PhylogeneticNetwork X' V'}
    (ho : N.IsOrchard) (hseq : CherryReductionSeq N N')
    (hmax : ¬ N'.HasReduciblePair) : Fintype.card V' = 1 := by
  have hor := ho.of_cherryReductionSeq hseq
  rw [PhylogeneticNetwork.isOrchard_iff] at hor
  rcases hor with ⟨_, _, _, _, hseq', h1''⟩
  rcases hseq'.cases_head with ⟨_, ⟨φ⟩⟩ | ⟨_, _, _, _, hstep, _⟩
  · exact φ.card_eq.trans h1''
  · exact absurd hstep.hasReduciblePair hmax

theorem PhylogeneticNetwork.IsOrchard.exists_reduciblePair_of_one_lt_card
    {X : Type u} {V : Type v} [Fintype V] {N : PhylogeneticNetwork X V}
    (ho : N.IsOrchard) (hcard : 1 < Fintype.card V) : N.HasReduciblePair := by
  by_contra hmax
  have := orchard_complete_of_maximal ho (CherryReductionSeq.refl N) hmax; omega

theorem PhylogeneticNetwork.IsOrchard.of_reduceCherry
    {X : Type u} {V : Type v} [Fintype V] {N : PhylogeneticNetwork X V}
    (ho : N.IsOrchard) {a b : X} (hc : N.IsCherry a b) :
    (@PhylogeneticNetwork.IsOrchard (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc)) := by
  classical exact ho.of_cherryStep (cherryStep_cherry N hc)

theorem PhylogeneticNetwork.IsOrchard.of_cutReticulatedCherry
    {X : Type u} {V : Type v} [Fintype V] {N : PhylogeneticNetwork X V}
    (ho : N.IsOrchard) {a b : X} (hr : N.IsReticulatedCherry a b) :
    (@PhylogeneticNetwork.IsOrchard X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N hr)) := by
  classical exact ho.of_cherryStep (cherryStep_cut N hr)

/-- Appendix Lemma 1 (cherry reduction case, `orchard2.tex:447-449`): reducing a cherry in a
stack-free orchard network yields a stack-free orchard network. -/
theorem appendix_lemma1_cherry {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (hsf : N.IsStackFree) (ho : N.IsOrchard)
    {a b : X} (hc : N.IsCherry a b) :
    @PhylogeneticNetwork.IsStackFree (EraseLeaf X b) (ReduceCherryVerts N b)
        (by classical exact inferInstance) (reduceCherry N hc) ∧
      @PhylogeneticNetwork.IsOrchard (EraseLeaf X b) (ReduceCherryVerts N b)
        (by classical exact inferInstance) (reduceCherry N hc) :=
  ⟨reduceCherry_isStackFree hsf hc, ho.of_reduceCherry hc⟩

/-- Appendix Lemma 1 (reticulated-cherry cut case, `orchard2.tex:447-449`): cutting a reticulated
cherry in a stack-free orchard network yields a stack-free orchard network. -/
theorem appendix_lemma1_cut {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (hsf : N.IsStackFree) (ho : N.IsOrchard)
    {a b : X} (hr : N.IsReticulatedCherry a b) :
    @PhylogeneticNetwork.IsStackFree X (CutCherryVerts N a b)
        (by classical exact inferInstance) (cutReticulatedCherry N hr) ∧
      @PhylogeneticNetwork.IsOrchard X (CutCherryVerts N a b)
        (by classical exact inferInstance) (cutReticulatedCherry N hr) :=
  ⟨cutReticulatedCherry_isStackFree N hr hsf, ho.of_cutReticulatedCherry hr⟩

/-- Repaired Appendix Lemma 2 (`orchard2.tex:451-453`): in a stack-free network, every
grandparent `g` of the reticulation leaf `b` of a reticulated cherry `(a, b)` is not a
reticulation (hence is either `N.root` or a tree vertex). -/
theorem appendix_lemma2_repaired {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} (hsf : N.IsStackFree) {a b : X}
    (hr : N.IsReticulatedCherry a b) (g : V) (hg : N.digraph.Adj g (N.leafParent b)) :
    ¬ N.IsReticulation g ∧ (g = N.root ∨ N.IsTreeVertex g) := by
  have hnret : ¬ N.IsReticulation g := fun hret ↦ (N.isStackFree_iff).mp hsf g (N.leafParent b)
    ((N.isStackArc_iff).mpr ⟨hret, ((N.isReticulatedCherry_iff).mp hr).2.2.1, hg⟩)
  have hnonleaf : g ∉ Set.range N.leaf := fun ⟨x, hx⟩ ↦
    Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree x) (N.leafParent b) (hx ▸ hg)
  exact ⟨hnret, N.inDegree_le_one_of_outDegree_eq_two
    (N.outDegree_eq_two_of_nonLeaf_not_ret hnonleaf hnret)⟩

end PropositionOrchardAndAppendix

end

end Papers.arxiv_2012_00109
