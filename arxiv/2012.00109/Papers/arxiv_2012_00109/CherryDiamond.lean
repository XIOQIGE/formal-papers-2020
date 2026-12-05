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

public import Papers.arxiv_2012_00109.CherrySteps

/-!
# Diamond Confluence: Cherry/Cherry and Cherry/Reticulated-Cherry Cases

This module establishes the cherry/cherry (`diamond_cherry_cherry`) and cherry/reticulated-cherry
(`diamond_cherry_retCherry`) cases of one-step diamond confluence for `CherryStep`, along with the
helper `isoOfValEquiv` (`orchard2.tex`, Section 2).
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v u₁ v₁ u₂ v₂ u₃ v₃

public section

section DiamondCherryCases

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

private lemma rc_parent_leafParent {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hc : netIsCherry N a b) {x : EraseLeaf X b}
    (hlp : (netLeafParent (netReduce N hc) x).1 = netLeafParent N x.1)
    (hin : netInDeg N (netLeafParent N x.1) = 1) :
    (netParent (netReduce N hc) (netLeafParent (netReduce N hc) x)).1 =
      netParent N (netLeafParent N x.1) := by
  classical
  let v := netLeafParent (netReduce N hc) x
  have hv_nl : v.1 ∉ Set.range (netLeaf N) :=
    hlp ▸ N.leafParent_notMem_range_leaf ((N.isCherry_iff).mp hc).2.1 x.1
  have hin_v : N.digraph.inDegree v.1 = 1 := hlp ▸ hin
  have hgp_adj := N.parent_adj hin_v
  have hgp_mem : N.parent v.1 ≠ N.leaf b ∧ N.parent v.1 ≠ N.leafParent b := by
    refine ⟨fun h ↦ Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) v.1
        (by
          have h1 : N.digraph.Adj (N.parent v.1) v.1 := hgp_adj
          rw [h] at h1
          exact h1),
      fun h ↦ ?_⟩
    have hadj : N.digraph.Adj (N.leafParent a) v.1 := by
      let w : V := v.1
      have h1 : N.digraph.Adj (N.parent w) w := hgp_adj
      rw [h, ← ((N.isCherry_iff).mp hc).2.2] at h1
      exact h1
    rcases (hc.adj_parent_iff v.1).mp hadj with h | h <;>
      exact hv_nl ⟨_, h.symm⟩
  exact (congrArg Subtype.val (@PhylogeneticNetwork.eq_parent_of_adj _ _ _ (netReduce N hc) _ _
    ((rc_inDeg_nonleaf hc v hv_nl).trans hin_v)
    ((rc_adj_iff hc ⟨N.parent v.1, hgp_mem⟩ v).mpr (.inl hgp_adj))).symm).trans
    (congrArg (netParent N) hlp)

private lemma rc_otherParent_val {N : @PhylogeneticNetwork X V inst} {a₁ b₁ : X}
    (hc : netIsCherry N a₁ b₁) {a₂ b₂ : X} (hr : netIsRetCherry N a₂ b₂)
    {a₂' b₂' : EraseLeaf X b₁} (hr'1 : netIsRetCherry (netReduce N hc) a₂' b₂')
    (hlpa₂ : (netLeafParent (netReduce N hc) a₂').1 = netLeafParent N a₂)
    (hlpb₂ : (netLeafParent (netReduce N hc) b₂').1 = netLeafParent N b₂)
    (hin2_1 : netInDeg (netReduce N hc) (netLeafParent (netReduce N hc) b₂') = 2)
    (hin2 : netInDeg N (netLeafParent N b₂) = 2) :
    (netOtherParent (netReduce N hc) hr'1 hin2_1).1 = netOtherParent N hr hin2 := by
  classical
  have hadj := netOtherParent_adj (netReduce N hc) hr'1 hin2_1; rw [rc_adj_iff hc, hlpb₂] at hadj
  refine netEqOtherParent N hr hin2
    (fun h ↦ netOtherParent_ne _ hr'1 hin2_1 (Subtype.ext (h.trans hlpa₂.symm))) ?_
  rcases hadj with h | ⟨_, _, ha⟩
  · exact h
  · exact absurd ⟨a₁, ha.symm⟩
      (N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 b₂)

private lemma rc_rc_adj_iff {N : @PhylogeneticNetwork X V inst} {a₁ b₁ : X}
    (hc₁ : netIsCherry N a₁ b₁) {a₂ b₂ : EraseLeaf X b₁}
    (hc₂ : netIsCherry (netReduce N hc₁) a₂ b₂) (hp₁ : netLeafParent N a₁ ≠ netRoot N)
    (hp₂ : netLeafParent (netReduce N hc₁) a₂ ≠ netRoot (netReduce N hc₁))
    (hgp₂ : (netParent (netReduce N hc₁) (netLeafParent (netReduce N hc₁) a₂)).1 =
      netParent N (netLeafParent N a₂.1)) (u v : NetRCVerts (netReduce N hc₁) b₂) :
    (netDigraph (netReduce (netReduce N hc₁) hc₂)).Adj u v ↔
      (netDigraph N).Adj u.1.1 v.1.1 ∨
        (u.1.1 = netParent N (netLeafParent N a₁) ∧ v.1.1 = (netLeaf N) a₁) ∨
        (u.1.1 = netParent N (netLeafParent N a₂.1) ∧ v.1.1 = (netLeaf N) a₂.1) := by
  rw [rc_adj_iff hc₂, rc_adj_iff hc₁, and_iff_right hp₁, and_iff_right hp₂]
  simp_rw [Subtype.ext_iff, hgp₂, rc_leaf_val]; rw [or_assoc]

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

/-- Construct a `NetworkIsoAlong` from a value bijection commuting with vertex encodings. -/
noncomputable def isoOfValEquiv {X₁ X₂ V₁ V₂ W : Type*}
    {inst₁ : Fintype V₁} {inst₂ : Fintype V₂}
    {N₁ : @PhylogeneticNetwork X₁ V₁ inst₁} {N₂ : @PhylogeneticNetwork X₂ V₂ inst₂}
    (f₁ : V₁ → W) (f₂ : V₂ → W) (hf₂_inj : Function.Injective f₂)
    (e : X₁ ≃ X₂) (vEquiv : V₁ ≃ V₂) (hf : ∀ v : V₁, f₂ (vEquiv v) = f₁ v)
    (P : W → W → Prop)
    (h₁ : ∀ u v : V₁, (@PhylogeneticNetwork.digraph X₁ V₁ inst₁ N₁).Adj u v ↔ P (f₁ u) (f₁ v))
    (h₂ : ∀ u v : V₂, (@PhylogeneticNetwork.digraph X₂ V₂ inst₂ N₂).Adj u v ↔ P (f₂ u) (f₂ v))
    (hl : ∀ x : X₁, f₁ ((@PhylogeneticNetwork.leaf X₁ V₁ inst₁ N₁) x) =
      f₂ ((@PhylogeneticNetwork.leaf X₂ V₂ inst₂ N₂) (e x))) :
    @NetworkIsoAlong X₁ X₂ V₁ V₂ inst₁ inst₂ e N₁ N₂ where
  toIso :=
    { toEquiv := vEquiv
      map_rel_iff' := fun {u v} ↦ by rw [h₂, h₁, hf u, hf v] }
  leaf_eq := fun x ↦ hf₂_inj ((hf _).trans (hl x))

/-- One-step diamond property for two cherry reductions (`orchard2.tex`, Section 2). -/
theorem diamond_cherry_cherry {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} {a₁ b₁ a₂ b₂ : X}
    (hc₁ : N.IsCherry a₁ b₁) (hc₂ : N.IsCherry a₂ b₂) :
    (∃ e : EraseLeaf X b₁ ≃ EraseLeaf X b₂,
      Nonempty (@NetworkIsoAlong (EraseLeaf X b₁) (EraseLeaf X b₂)
        (ReduceCherryVerts N b₁) (ReduceCherryVerts N b₂)
        (by classical exact inferInstance) (by classical exact inferInstance)
        e (reduceCherry N hc₁) (reduceCherry N hc₂))) ∨
    (∃ (X₃ : Type u) (V₃ : Type v) (_ : Fintype V₃) (N₃ : PhylogeneticNetwork X₃ V₃),
      @CherryStep (EraseLeaf X b₁) X₃ (ReduceCherryVerts N b₁) V₃
        (by classical exact inferInstance) _ (reduceCherry N hc₁) N₃ ∧
      @CherryStep (EraseLeaf X b₂) X₃ (ReduceCherryVerts N b₂) V₃
        (by classical exact inferInstance) _ (reduceCherry N hc₂) N₃) := by
  classical
  have hc₁' := (N.isCherry_iff).mp hc₁
  have hc₂' := (N.isCherry_iff).mp hc₂
  by_cases hp : N.leafParent a₁ = N.leafParent a₂
  · rcases (hc₁.adj_parent_iff (N.leaf b₂)).mp
        ((hp.trans hc₂'.2.2) ▸ N.leafParent_adj hc₂'.2.1 b₂) with hb2 | hb2 <;>
      rcases (hc₁.adj_parent_iff (N.leaf a₂)).mp
        (hp ▸ N.leafParent_adj hc₂'.2.1 a₂) with ha2 | ha2
    · exact absurd ((N.leaf.injective ha2).trans (N.leaf.injective hb2).symm) hc₂'.1
    · have hb2_eq : b₂ = a₁ := N.leaf.injective hb2
      have ha2_eq : a₂ = b₁ := N.leaf.injective ha2
      subst b₂; subst a₂
      have hlab : N.leaf a₁ ≠ N.leaf b₁ := fun h ↦ hc₁'.1 (N.leaf.injective h)
      let e : EraseLeaf X b₁ ≃ EraseLeaf X a₁ :=
        { toFun := fun x ↦ if hx : x.1 = a₁ then ⟨b₁, hc₁'.1.symm⟩ else ⟨x.1, hx⟩
          invFun := fun y ↦ if hy : y.1 = b₁ then ⟨a₁, hc₁'.1⟩ else ⟨y.1, hy⟩
          left_inv := fun x ↦ Subtype.ext (by by_cases hx : x.1 = a₁ <;> simp [hx, x.2])
          right_inv := fun y ↦ Subtype.ext (by by_cases hy : y.1 = b₁ <;> simp [hy, y.2]) }
      let vEquiv : ReduceCherryVerts N b₁ ≃ ReduceCherryVerts N a₁ :=
        { toFun := fun v ↦ if hv : v.1 = N.leaf a₁ then
            ⟨N.leaf b₁, hlab.symm, fun h ↦ N.leafParent_notMem_range_leaf hc₁'.2.1 a₁ ⟨b₁, h⟩⟩
            else ⟨v.1, hv, fun h ↦ v.2.2 (h.trans hc₁'.2.2)⟩
          invFun := fun w ↦ if hw : w.1 = N.leaf b₁ then
            ⟨N.leaf a₁, hlab, fun h ↦ N.leafParent_notMem_range_leaf hc₁'.2.1 b₁ ⟨a₁, h⟩⟩
            else ⟨w.1, hw, fun h ↦ w.2.2 (h.trans hc₁'.2.2.symm)⟩
          left_inv := fun v ↦ Subtype.ext (by by_cases hv : v.1 = N.leaf a₁ <;> simp [hv, v.2.1])
          right_inv := fun w ↦ Subtype.ext (by by_cases hw : w.1 = N.leaf b₁ <;> simp [hw, w.2.1]) }
      let sw := Equiv.swap (N.leaf a₁) (N.leaf b₁)
      let P : V → V → Prop := fun u v ↦ (netDigraph N).Adj u v ∨
        (netLeafParent N a₁ ≠ netRoot N ∧ u = netParent N (netLeafParent N a₁) ∧
          v = (netLeaf N) a₁)
      have hsw_val : ∀ u : ReduceCherryVerts N b₁, sw (vEquiv u).1 = u.1 := fun u ↦ by
        dsimp only [vEquiv, sw]; by_cases hu : u.1 = N.leaf a₁
        · simp [hu]
        · simp [hu, Equiv.swap_apply_of_ne_of_ne hu u.2.1]
      have hno : ∀ {x} {w : V}, N.digraph.Adj (N.leaf x) w → False := fun h ↦
        Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree _) _ h
      have h2_adj : ∀ w₁ w₂ : ReduceCherryVerts N a₁,
          (netDigraph (netReduce N hc₂)).Adj w₁ w₂ ↔ P (sw w₁.1) (sw w₂.1) := fun w₁ w₂ ↦ by
        rw [rc_adj_iff hc₂]; dsimp only [P]
        by_cases hw1 : w₁.1 = N.leaf b₁
        · have hsw1 : sw w₁.1 = N.leaf a₁ := by simp [sw, hw1]
          have hgp1 : ¬ (netLeafParent N b₁ ≠ netRoot N ∧
              w₁.1 = netParent N (netLeafParent N b₁) ∧ w₂.1 = (netLeaf N) b₁) :=
            fun ⟨hn, hg, _⟩ ↦ hno (by rw [← hw1, hg]; exact hc₂.grandparent_adj hn)
          have hgp2 : ¬ (netLeafParent N a₁ ≠ netRoot N ∧
              sw w₁.1 = netParent N (netLeafParent N a₁) ∧ sw w₂.1 = (netLeaf N) a₁) :=
            fun ⟨hn, hg, _⟩ ↦ hno (by rw [← hsw1, hg]; exact hc₁.grandparent_adj hn)
          simp [show ¬ (netDigraph N).Adj w₁.1 w₂.1 from fun h ↦ hno (hw1 ▸ h),
            show ¬ (netDigraph N).Adj (sw w₁.1) (sw w₂.1) from fun h ↦ hno (hsw1 ▸ h), hgp1, hgp2]
        · have hsw1 : sw w₁.1 = w₁.1 := Equiv.swap_apply_of_ne_of_ne w₁.2.1 hw1
          by_cases hw2 : w₂.1 = N.leaf b₁
          · have hsw2 : sw w₂.1 = N.leaf a₁ := by simp [sw, hw2]
            have h1 : ¬ (netDigraph N).Adj w₁.1 w₂.1 := fun h ↦
              w₁.2.2 (((N.adj_leaf_iff hc₁'.2.1).mp (hw2 ▸ h)).trans hc₁'.2.2.symm)
            have h2 : ¬ (netDigraph N).Adj (sw w₁.1) (sw w₂.1) := fun h ↦
              w₁.2.2 ((N.adj_leaf_iff hc₁'.2.1).mp (by rwa [hsw1, hsw2] at h))
            rw [eq_false h1, eq_false h2, hsw1, hsw2, hw2,
              show netLeafParent N b₁ = netLeafParent N a₁ from hc₁'.2.2.symm]
            simp only [false_or, and_true]
          · have hsw2 : sw w₂.1 = w₂.1 := Equiv.swap_apply_of_ne_of_ne w₂.2.1 hw2
            simp [hsw1, hsw2, hw2, w₂.2.1]
      have hl_eq : ∀ x : EraseLeaf X b₁,
          (netLeaf (netReduce N hc₁) x).1 = sw (netLeaf (netReduce N hc₂) (e x)).1 := fun x ↦ by
        rw [rc_leaf_val hc₁, rc_leaf_val hc₂]; dsimp only [e, sw]; by_cases hx : x.1 = a₁
        · simp [hx]
        · exact (Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (N.leaf.injective h))
            (fun h ↦ x.2 (N.leaf.injective h))).symm.trans (by simp [hx])
      exact .inl ⟨e, ⟨isoOfValEquiv (fun u : ReduceCherryVerts N b₁ ↦ u.1)
        (fun w : ReduceCherryVerts N a₁ ↦ sw w.1) (sw.injective.comp Subtype.val_injective)
        e vEquiv hsw_val P (rc_adj_iff hc₁) h2_adj hl_eq⟩⟩
    · have hb_eq : b₂ = b₁ := N.leaf.injective hb2
      have ha_eq : a₂ = a₁ := N.leaf.injective ha2
      subst b₂; subst a₂; exact .inl ⟨Equiv.refl _, ⟨NetworkIsoAlong.refl _⟩⟩
    · exact absurd ((N.leaf.injective ha2).trans (N.leaf.injective hb2).symm) hc₂'.1
  · have ha2_ne_b1 : a₂ ≠ b₁ := fun h ↦ hp (hc₁'.2.2.trans (congrArg N.leafParent h.symm))
    have hb2_ne_b1 : b₂ ≠ b₁ :=
      fun h ↦ hp (hc₁'.2.2.trans ((congrArg N.leafParent h.symm).trans hc₂'.2.2.symm))
    have ha2_ne_a1 : a₂ ≠ a₁ := fun h ↦ hp (congrArg N.leafParent h.symm)
    have hb2_ne_a1 : b₂ ≠ a₁ := fun h ↦ hp ((congrArg N.leafParent h.symm).trans hc₂'.2.2.symm)
    have hp1_nr : netLeafParent N a₁ ≠ netRoot N := by
      by_cases h : N.leafParent a₂ = N.root
      · exact fun h' ↦ hp (h'.trans h.symm)
      · exact cherry_parent_ne_root_of_exists_other hc₁ h
          (N.leafParent_notMem_range_leaf hc₂'.2.1 a₂) (Ne.symm hp)
    have hp2_nr : netLeafParent N a₂ ≠ netRoot N :=
      cherry_parent_ne_root_of_exists_other hc₂ hp1_nr
        (N.leafParent_notMem_range_leaf hc₁'.2.1 a₁) hp
    let N₁' := netReduce N hc₁
    let N₂' := netReduce N hc₂
    have hcard1 := (reduceCherry_one_lt_card_iff hc₁).mpr hp1_nr
    have hcard2 := (reduceCherry_one_lt_card_iff hc₂).mpr hp2_nr
    let a₂' : EraseLeaf X b₁ := ⟨a₂, ha2_ne_b1⟩; let b₂' : EraseLeaf X b₁ := ⟨b₂, hb2_ne_b1⟩
    let a₁' : EraseLeaf X b₂ := ⟨a₁, hb2_ne_a1.symm⟩
    let b₁' : EraseLeaf X b₂ := ⟨b₁, hb2_ne_b1.symm⟩
    have hlpa₂ := rc_leafParent_ne_val hc₁ (x := a₂') ha2_ne_a1 hcard1
    have hlpb₂ := rc_leafParent_ne_val hc₁ (x := b₂') hb2_ne_a1 hcard1
    have hlpa₁ := rc_leafParent_ne_val hc₂ (x := a₁') ha2_ne_a1.symm hcard2
    have hlpb₁ := rc_leafParent_ne_val hc₂ (x := b₁') ha2_ne_b1.symm hcard2
    have hc₂_1 : netIsCherry N₁' a₂' b₂' := netIsCherry_iff.mpr
      ⟨fun h ↦ hc₂'.1 (congrArg Subtype.val h), hcard1,
        Subtype.ext (hlpa₂.trans (hc₂'.2.2.trans hlpb₂.symm))⟩
    have hc₁_2 : netIsCherry N₂' a₁' b₁' := netIsCherry_iff.mpr
      ⟨fun h ↦ hc₁'.1 (congrArg Subtype.val h), hcard2,
        Subtype.ext (hlpa₁.trans (hc₁'.2.2.trans hlpb₁.symm))⟩
    have hlp₂_nr : netLeafParent N₁' a₂' ≠ netRoot N₁' := fun h ↦ hp2_nr <| by
      have hv := congrArg Subtype.val h; rwa [hlpa₂, rc_root_val_ne hc₁ hp1_nr] at hv
    have hlp₁_nr : netLeafParent N₂' a₁' ≠ netRoot N₂' := fun h ↦ hp1_nr <| by
      have hv := congrArg Subtype.val h; rwa [hlpa₁, rc_root_val_ne hc₂ hp2_nr] at hv
    have hgp₂ := rc_parent_leafParent hc₁ hlpa₂
      ((N.isTreeVertex_iff).mp ((hc₂.parent_root_or_tree).resolve_left hp2_nr)).1
    have hgp₁ := rc_parent_leafParent hc₂ hlpa₁
      ((N.isTreeVertex_iff).mp ((hc₁.parent_root_or_tree).resolve_left hp1_nr)).1
    let e₃ : EraseLeaf (EraseLeaf X b₁) b₂' ≃ EraseLeaf (EraseLeaf X b₂) b₁' :=
      { toFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
          fun h ↦ x.1.2 (congrArg Subtype.val h)⟩
        invFun := fun y ↦ ⟨⟨y.1.1, fun h ↦ y.2 (Subtype.ext h)⟩,
          fun h ↦ y.1.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let vEquiv : NetRCVerts N₁' b₂' ≃ NetRCVerts N₂' b₁' :=
      { toFun := fun u ↦ ⟨⟨u.1.1, fun h ↦ u.2.1 (Subtype.ext (h.trans (rc_leaf_val hc₁ b₂').symm)),
            fun h ↦ u.2.2 (Subtype.ext (h.trans hlpb₂.symm))⟩,
          fun h ↦ u.1.2.1 ((congrArg Subtype.val h).trans (rc_leaf_val hc₂ b₁')),
          fun h ↦ u.1.2.2 ((congrArg Subtype.val h).trans hlpb₁)⟩
        invFun := fun w ↦ ⟨⟨w.1.1, fun h ↦ w.2.1 (Subtype.ext (h.trans (rc_leaf_val hc₂ b₁').symm)),
            fun h ↦ w.2.2 (Subtype.ext (h.trans hlpb₁.symm))⟩,
          fun h ↦ w.1.2.1 ((congrArg Subtype.val h).trans (rc_leaf_val hc₁ b₂')),
          fun h ↦ w.1.2.2 ((congrArg Subtype.val h).trans hlpb₂)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let P : V → V → Prop := fun u v ↦ (netDigraph N).Adj u v ∨
      (u = netParent N (netLeafParent N a₁) ∧ v = (netLeaf N) a₁) ∨
      (u = netParent N (netLeafParent N a₂) ∧ v = (netLeaf N) a₂)
    have hiso := isoOfValEquiv (fun u : NetRCVerts N₁' b₂' ↦ u.1.1)
      (fun w : NetRCVerts N₂' b₁' ↦ w.1.1) (Subtype.val_injective.comp Subtype.val_injective)
      e₃ vEquiv (fun _ ↦ rfl) P (rc_rc_adj_iff hc₁ hc₂_1 hp1_nr hlp₂_nr hgp₂)
      (fun u v ↦ by
        rw [rc_rc_adj_iff hc₂ hc₁_2 hp2_nr hlp₁_nr hgp₁ u v]; exact or_congr_right or_comm)
      fun x ↦ by rw [rc_leaf_val hc₂_1, rc_leaf_val hc₁, rc_leaf_val hc₁_2, rc_leaf_val hc₂]; rfl
    exact .inr (exists_common_step (net_cherryStep_cherry N₁' hc₂_1)
      (net_cherryStep_of_rc_iso hc₁_2 (netIsoSymm hiso)))

/-- One-step diamond property for a cherry and a reticulated cherry (`orchard2.tex`, Sec. 2). -/
theorem diamond_cherry_retCherry {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} {a₁ b₁ a₂ b₂ : X}
    (hc : N.IsCherry a₁ b₁) (hr : N.IsReticulatedCherry a₂ b₂) :
    ∃ (X₃ : Type u) (V₃ : Type v) (_ : Fintype V₃) (N₃ : PhylogeneticNetwork X₃ V₃),
      @CherryStep (EraseLeaf X b₁) X₃ (ReduceCherryVerts N b₁) V₃
        (by classical exact inferInstance) _ (reduceCherry N hc) N₃ ∧
      @CherryStep X X₃ (CutCherryVerts N a₂ b₂) V₃
        (by classical exact inferInstance) _ (cutReticulatedCherry N hr) N₃ := by
  classical
  have hc' := (N.isCherry_iff).mp hc
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hp_pa : N.leafParent a₁ ≠ N.leafParent a₂ := fun h ↦ by
    rcases (hc.adj_parent_iff (N.leafParent b₂)).mp (h ▸ hr'.2.2.2) with h | h <;>
      exact N.leafParent_notMem_range_leaf hr'.2.1 b₂ ⟨_, h.symm⟩
  have hp_pb : N.leafParent a₁ ≠ N.leafParent b₂ := fun h ↦ hc'.1 <| N.leaf.injective <|
    ((adj_parent_b_iff' hr (N.leaf a₁)).mp (h ▸ N.leafParent_adj hc'.2.1 a₁)).trans
      ((adj_parent_b_iff' hr (N.leaf b₁)).mp
        ((hc'.2.2.symm.trans h) ▸ N.leafParent_adj hc'.2.1 b₁)).symm
  have ha2_ne_b1 : a₂ ≠ b₁ := fun h ↦ hp_pa (hc'.2.2.trans (congrArg N.leafParent h.symm))
  have hb2_ne_b1 : b₂ ≠ b₁ := fun h ↦ hp_pb (hc'.2.2.trans (congrArg N.leafParent h.symm))
  have ha2_ne_a1 : a₂ ≠ a₁ := fun h ↦ hp_pa (congrArg N.leafParent h.symm)
  have hb2_ne_a1 : b₂ ≠ a₁ := fun h ↦ hp_pb (congrArg N.leafParent h.symm)
  have hp1_nr : netLeafParent N a₁ ≠ netRoot N :=
    cherry_parent_ne_root_of_exists_other hc hr'.2.2.1.ne_root
      (N.leafParent_notMem_range_leaf hr'.2.1 b₂) hp_pb.symm
  let N₁' := netReduce N hc; let N₂' := netCut N hr
  have hcard1 := (reduceCherry_one_lt_card_iff hc).mpr hp1_nr
  let a₂' : EraseLeaf X b₁ := ⟨a₂, ha2_ne_b1⟩; let b₂' : EraseLeaf X b₁ := ⟨b₂, hb2_ne_b1⟩
  have hlpa₂ := rc_leafParent_ne_val hc (x := a₂') ha2_ne_a1 hcard1
  have hlpb₂ := rc_leafParent_ne_val hc (x := b₂') hb2_ne_a1 hcard1
  have hr'1 : netIsRetCherry N₁' a₂' b₂' := netIsRetCherry_iff.mpr
    ⟨fun h ↦ hr'.1 (congrArg Subtype.val h), hcard1,
      by rw [rc_isRet_iff hc, hlpb₂]; exact hr'.2.2.1,
      by rw [rc_adj_iff hc, hlpa₂, hlpb₂]; exact .inl hr'.2.2.2⟩
  have hin_pb : netInDeg N₁' (netLeafParent N₁' b₂') = netInDeg N (netLeafParent N b₂) :=
    (rc_inDeg_nonleaf hc _ (hlpb₂ ▸ N.leafParent_notMem_range_leaf hr'.2.1 b₂)).trans
      (congrArg _ hlpb₂)
  have hlpa₁ := cut_leafParent_ne_val hr ha2_ne_a1.symm (fun _ ↦ hb2_ne_a1.symm)
  have hlpb₁ := cut_leafParent_ne_val hr ha2_ne_b1.symm (fun _ ↦ hb2_ne_b1.symm)
  have hc'2 : netIsCherry N₂' a₁ b₁ := netIsCherry_iff.mpr
    ⟨hc'.1, cut_card_gt_one hr, Subtype.ext (hlpa₁.trans (hc'.2.2.trans hlpb₁.symm))⟩
  have hlp1_nr2 : netLeafParent N₂' a₁ ≠ netRoot N₂' := fun h ↦ hp1_nr <| by
    have hv := congrArg Subtype.val h; rwa [hlpa₁, cut_root_val hr] at hv
  have hgp₂ := rc_parent_leafParent hc hlpa₂ ((N.isTreeVertex_iff).mp hr.parent_a_isTreeVertex).1
  have hgp₁ := cut_parent_leafParent hr hlpa₁ hp_pb
    ((N.isTreeVertex_iff).mp ((hc.parent_root_or_tree).resolve_left hp1_nr)).1
  have hother_eq := rc_otherParent_val hc hr hr'1 hlpa₂ hlpb₂
  let vEquiv : NetCutVerts N₁' a₂' b₂' ≃ NetRCVerts N₂' b₁ :=
    { toFun := fun u ↦ ⟨⟨u.1.1, fun h ↦ u.2.1 (Subtype.ext (h.trans hlpa₂.symm)),
          fun h2 h ↦ u.2.2 (hin_pb.trans h2) (Subtype.ext (h.trans hlpb₂.symm))⟩,
        fun h ↦ u.1.2.1 ((congrArg Subtype.val h).trans (cut_leaf_val hr b₁)),
        fun h ↦ u.1.2.2 ((congrArg Subtype.val h).trans hlpb₁)⟩
      invFun := fun w ↦ ⟨⟨w.1.1, fun h ↦ w.2.1 (Subtype.ext (h.trans (cut_leaf_val hr b₁).symm)),
          fun h ↦ w.2.2 (Subtype.ext (h.trans hlpb₁.symm))⟩,
        fun h ↦ w.1.2.1 ((congrArg Subtype.val h).trans hlpa₂),
        fun hin2 h ↦ w.1.2.2 (hin_pb.symm.trans hin2) ((congrArg Subtype.val h).trans hlpb₂)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let P : V → V → Prop := fun u v ↦ (netDigraph N).Adj u v ∨
    (u = netParent N (netLeafParent N a₁) ∧ v = (netLeaf N) a₁) ∨
    (u = netParent N (netLeafParent N a₂) ∧ v = (netLeaf N) a₂) ∨
    (∃ hin2 : netInDeg N (netLeafParent N b₂) = 2,
      u = netOtherParent N hr hin2 ∧ v = (netLeaf N) b₂)
  have hM₁_adj : ∀ u v : NetCutVerts N₁' a₂' b₂',
      (netDigraph (netCut N₁' hr'1)).Adj u v ↔ P u.1.1 v.1.1 := fun u v ↦ by
    rw [cut_adj_iff hr'1, rc_adj_iff hc, and_iff_right hp1_nr]
    have ha₂ : (u.1 = netParent N₁' (netLeafParent N₁' a₂') ∧ v.1 = (netLeaf N₁') a₂') ↔
        (u.1.1 = netParent N (netLeafParent N a₂) ∧ v.1.1 = (netLeaf N) a₂) := by
      rw [Subtype.ext_iff, Subtype.ext_iff, hgp₂, rc_leaf_val]
    have hb₂ : (∃ h2 : netInDeg N₁' (netLeafParent N₁' b₂') = 2,
          u.1 = netOtherParent N₁' hr'1 h2 ∧ v.1 = (netLeaf N₁') b₂') ↔
        (∃ hin2 : netInDeg N (netLeafParent N b₂) = 2,
          u.1.1 = netOtherParent N hr hin2 ∧ v.1.1 = (netLeaf N) b₂) := by
      have hv_b : ((netLeaf N₁') b₂').1 = (netLeaf N) b₂ := rc_leaf_val hc b₂'
      simp_rw [Subtype.ext_iff, hv_b]
      exact exists_inDeg_eq_two_congr hin_pb (fun h2 hN ↦ hother_eq h2 hN)
    rw [ha₂, hb₂]; simp only [or_assoc]; rfl
  have hM₂_adj : ∀ u v : NetRCVerts N₂' b₁,
      (netDigraph (netReduce N₂' hc'2)).Adj u v ↔ P u.1.1 v.1.1 := fun u v ↦ by
    rw [rc_adj_iff hc'2, cut_adj_iff hr, and_iff_right hlp1_nr2]
    have ha₁ : (u.1 = netParent N₂' (netLeafParent N₂' a₁) ∧ v.1 = (netLeaf N₂') a₁) ↔
        (u.1.1 = netParent N (netLeafParent N a₁) ∧ v.1.1 = (netLeaf N) a₁) := by
      rw [Subtype.ext_iff, Subtype.ext_iff, hgp₁, cut_leaf_val]
    rw [ha₁, or_assoc]; exact or_congr_right or_comm
  have hiso := isoOfValEquiv (fun u : NetCutVerts N₁' a₂' b₂' ↦ u.1.1)
    (fun w : NetRCVerts N₂' b₁ ↦ w.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    (Equiv.refl _) vEquiv (fun _ ↦ rfl) P hM₁_adj hM₂_adj fun x ↦ by
      rw [cut_leaf_val hr'1, rc_leaf_val hc, rc_leaf_val hc'2, cut_leaf_val hr]; rfl
  exact exists_common_step (net_cherryStep_cut N₁' hr'1)
    (net_cherryStep_of_rc_iso hc'2 (netIsoSymm hiso))


end DiamondCherryCases

end

end Papers.arxiv_2012_00109
