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

public import Papers.arxiv_2012_00109.CherryConfluence

/-!
# Secondary Network Classes and Non-Binary Counterexample

This module formalizes the secondary network-class inclusions and high-in-degree counterexample
of Bai, Erdős, Semple, and Steel (2020) (`arXiv:2012.00109`):

1. **Tree-child networks (`orchard2.tex`, Section 3)**:
   `treeChild_isStackFree_isOrchard` proves for arbitrary in-degree that every tree-child network
   is stack-free and orchard.
2. **Binary tree-sibling time-consistent stack-free networks (`orchard2.tex`, Section 3)**:
   `treeSibling_timeConsistent_isStackFree_isOrchard_of_isBinary` proves that every binary
   tree-sibling, time-consistent, stack-free network is orchard.
3. **High-in-degree counterexample (`orchard2.tex`, Section 3)**:
   `nonbinaryCounterexampleNet` (13 vertices, 4 leaves, two in-degree-3 reticulations) satisfies
   `IsTreeSibling`, `IsTimeConsistent`, `IsStackFree`, and `¬ IsOrchard`, refuting the prose
   generalization at `orchard2.tex:182` beyond binary reticulations.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v

public section

section
variable {X V : Type*} {inst : Fintype V}

private lemma rc_inDeg_nonleaf {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hc : N.IsCherry a b) (v : ReduceCherryVerts N b) (hv : v.1 ∉ Set.range N.leaf) :
    @Digraph.inDegree _ (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph _ _ (by classical exact inferInstance)
        (@reduceCherry X V inst N a b hc)) v = N.digraph.inDegree v.1 :=
  @reduceCherry_inDegree_eq_of_notMem_range_leaf X V inst N a b hc v hv

private lemma rc_outDeg {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hc : N.IsCherry a b) (v : ReduceCherryVerts N b) :
    @Digraph.outDegree _ (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph _ _ (by classical exact inferInstance)
        (@reduceCherry X V inst N a b hc)) v = N.digraph.outDegree v.1 :=
  @reduceCherry_outDegree_eq X V inst N a b hc v

private lemma cut_inDeg_ne {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : N.IsReticulatedCherry a b) (v : CutCherryVerts N a b)
    (hv : v.1 ≠ N.leafParent b) (hv_nl : v.1 ∉ Set.range N.leaf) :
    @Digraph.inDegree _ (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph _ _ (by classical exact inferInstance)
        (@cutReticulatedCherry X V inst N a b hr)) v = N.digraph.inDegree v.1 :=
  @cutReticulatedCherry_inDegree_eq_of_ne X V inst N a b hr v hv hv_nl

private lemma cut_outDeg {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : N.IsReticulatedCherry a b) (v : CutCherryVerts N a b) :
    @Digraph.outDegree _ (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph _ _ (by classical exact inferInstance)
        (@cutReticulatedCherry X V inst N a b hr)) v = N.digraph.outDegree v.1 :=
  @cutReticulatedCherry_outDegree_eq X V inst N a b hr v

private lemma cut_isRet_iff {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : N.IsReticulatedCherry a b) (v : CutCherryVerts N a b) :
    @PhylogeneticNetwork.IsReticulation _ _ (by classical exact inferInstance)
      (@cutReticulatedCherry X V inst N a b hr) v ↔ N.IsReticulation v.1 :=
  @cutReticulatedCherry_isReticulation_iff X V inst N a b hr v

end

section TreeChildClass

/-- Every tree-child phylogenetic network is stack-free (`orchard2.tex`, Section 3). -/
theorem PhylogeneticNetwork.IsTreeChild.isStackFree {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (htc : N.IsTreeChild) : N.IsStackFree := by
  rw [PhylogeneticNetwork.isTreeChild_iff] at htc; rw [PhylogeneticNetwork.isStackFree_iff]
  intro u v hst
  rcases (N.isStackArc_iff).mp hst with ⟨hu, hv, huv⟩
  obtain ⟨w, huw, hw⟩ := htc u hu.notMem_range_leaf
  have hvw : v = w :=
    ((N.adj_iff_eq_retChild hu).mp huv).trans ((N.adj_iff_eq_retChild hu).mp huw).symm
  subst hvw
  rcases hw with htree | hleaf
  · exact hv.not_isTreeVertex htree
  · exact hv.notMem_range_leaf hleaf

/-- Every tree-child phylogenetic network with at least two vertices has a reducible pair. -/
theorem PhylogeneticNetwork.IsTreeChild.hasReduciblePair {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (htc : N.IsTreeChild) (hcard : 1 < Fintype.card V) :
    N.HasReduciblePair := by
  classical
  rw [PhylogeneticNetwork.isTreeChild_iff] at htc
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let S : Finset V := Finset.univ.filter fun w : V ↦ N.digraph.outDegree w = 2
  have hroot_mem : N.root ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases N.root_outDegree with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd h1 (Nat.ne_of_gt hcard)
    · exact h2
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image S (fun w ↦ (σ w).1) ⟨N.root, hroot_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
  have hu_nl : u ∉ Set.range N.leaf := fun ⟨x, hx⟩ ↦ by
    have := N.leaf_outDegree x; rw [hx] at this; omega
  have hnot_tree : ∀ {y : V}, (σ u).1 < (σ y).1 → ¬ N.IsTreeVertex y := fun {y} hlt ht ↦ by
    have hy_mem : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((N.isTreeVertex_iff).mp ht).2⟩
    have := hu_max y hy_mem; omega
  obtain ⟨w, huw, hw⟩ := htc u hu_nl
  rcases hw.resolve_left (hnot_tree (hσ huw)) with ⟨a, rfl⟩
  have hpa : N.leafParent a = u := ((N.adj_leaf_iff hcard).mp huw).symm
  let c := N.otherChild u (N.leaf a)
  have hc_ne : c ≠ N.leaf a := N.otherChild_ne hu_mem huw
  have huc : N.digraph.Adj u c := N.otherChild_adj hu_mem huw
  by_cases hc_leaf : c ∈ Set.range N.leaf
  · rcases hc_leaf with ⟨b, hcb⟩
    have hba : b ≠ a := fun heq ↦ hc_ne (hcb.symm.trans (congrArg N.leaf heq))
    have hpb : N.leafParent b = u := ((N.adj_leaf_iff hcard).mp (hcb ▸ huc)).symm
    exact (N.hasReduciblePair_iff).mpr
      (.inl ⟨a, b, (N.isCherry_iff).mpr ⟨hba.symm, hcard, hpa.trans hpb.symm⟩⟩)
  · have hc_nroot : c ≠ N.root := fun hcr ↦ by
      have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨u, hcr ▸ huc⟩
      have hr := N.root_inDegree; omega
    have hc_ret : N.IsReticulation c := by
      rcases N.internal_degree c hc_nroot hc_leaf with ht | hret
      · exact absurd ((N.isTreeVertex_iff).mpr ht) (hnot_tree (hσ huc))
      · exact (N.isReticulation_iff).mpr hret
    obtain ⟨d, hcd, hd⟩ := htc c hc_leaf
    rcases hd.resolve_left (hnot_tree (Nat.lt_trans (hσ huc) (hσ hcd))) with ⟨b, rfl⟩
    have hpb : N.leafParent b = c := ((N.adj_leaf_iff hcard).mp hcd).symm
    have hab : a ≠ b := by
      rintro rfl
      have huc_eq : u = c := hpa.symm.trans hpb
      have hc_out := ((N.isReticulation_iff).mp hc_ret).2; rw [← huc_eq] at hc_out; omega
    exact (N.hasReduciblePair_iff).mpr (.inr ⟨a, b, (N.isReticulatedCherry_iff).mpr
      ⟨hab, hcard, hpb.symm ▸ hc_ret, hpa.symm ▸ hpb.symm ▸ huc⟩⟩)

/-- Reducing a cherry preserves the tree-child property (`orchard2.tex`, Section 3). -/
theorem reduceCherry_isTreeChild {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (htc : N.IsTreeChild) {a b : X} (hc : N.IsCherry a b) :
    @PhylogeneticNetwork.IsTreeChild (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc) := by
  classical
  rw [PhylogeneticNetwork.isTreeChild_iff] at htc ⊢
  have hc' := (N.isCherry_iff).mp hc
  let N' := reduceCherry N hc
  intro v hv_nl
  by_cases hpa_root : N.leafParent a = N.root
  · have hle1 : Fintype.card (ReduceCherryVerts N b) ≤ 1 := by
      by_contra hgt; exact absurd hpa_root ((reduceCherry_one_lt_card_iff hc).mp (by omega))
    have : Subsingleton (ReduceCherryVerts N b) := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact absurd ⟨⟨a, hc'.1⟩, Subsingleton.elim _ _⟩ hv_nl
  · have hv_nlN : v.1 ∉ Set.range N.leaf := fun ⟨x, hx⟩ ↦ by
      have hxb : x ≠ b := fun heq ↦ v.2.1 (hx.symm.trans (congrArg N.leaf heq))
      exact hv_nl ⟨⟨x, hxb⟩, Subtype.ext ((reduceCherry_leaf_val N hc ⟨x, hxb⟩).trans hx)⟩
    obtain ⟨w, hvw, hw⟩ := htc v.1 hv_nlN
    rcases hw with htree | ⟨x, rfl⟩
    · by_cases hwp : w = N.leafParent b
      · have hpa_eq : w = N.leafParent a := hwp.trans hc'.2.2.symm
        have hin1 : N.digraph.inDegree (N.leafParent a) = 1 :=
          ((N.isTreeVertex_iff).mp (hpa_eq ▸ htree)).1
        refine ⟨N'.leaf ⟨a, hc'.1⟩, ?_, Or.inr ⟨⟨a, hc'.1⟩, rfl⟩⟩
        rw [reduceCherry_adj_iff]
        exact Or.inr ⟨hpa_root, N.eq_parent_of_adj hin1 (hpa_eq ▸ hvw),
          reduceCherry_leaf_val N hc ⟨a, hc'.1⟩⟩
      · have hwb : w ≠ N.leaf b := fun heq ↦ htree.notMem_range_leaf ⟨b, heq.symm⟩
        let w' : ReduceCherryVerts N b := ⟨w, hwb, hwp⟩
        refine ⟨w', (reduceCherry_adj_iff N hc v w').mpr (Or.inl hvw), Or.inl ?_⟩
        rw [PhylogeneticNetwork.isTreeVertex_iff,
          rc_inDeg_nonleaf hc w' htree.notMem_range_leaf,
          rc_outDeg hc w']
        exact (N.isTreeVertex_iff).mp htree
    · have hxb : x ≠ b := fun heq ↦ v.2.2 ((N.adj_leaf_iff hc'.2.1).mp (heq ▸ hvw))
      refine ⟨N'.leaf ⟨x, hxb⟩, ?_, Or.inr ⟨⟨x, hxb⟩, rfl⟩⟩
      rw [reduceCherry_adj_iff]; exact Or.inl (by rw [reduceCherry_leaf_val]; exact hvw)

/-- Cutting a reticulated cherry preserves the tree-child property (`orchard2.tex`, Section 3). -/
theorem cutReticulatedCherry_isTreeChild {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (htc : N.IsTreeChild) {a b : X}
    (hr : N.IsReticulatedCherry a b) :
    @PhylogeneticNetwork.IsTreeChild X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N hr) := by
  classical
  rw [PhylogeneticNetwork.isTreeChild_iff] at htc ⊢
  have hr' := (N.isReticulatedCherry_iff).mp hr
  let N' := cutReticulatedCherry N hr
  intro v hv_nl
  have hv_nlN : v.1 ∉ Set.range N.leaf := fun ⟨x, hx⟩ ↦
    hv_nl ⟨x, Subtype.ext ((cutReticulatedCherry_leaf_val N hr x).trans hx)⟩
  obtain ⟨w, hvw, hw⟩ := htc v.1 hv_nlN
  rcases hw with htree | ⟨x, rfl⟩
  · have hwpb : w ≠ N.leafParent b := fun heq ↦ (heq ▸ hr'.2.2.1).not_isTreeVertex htree
    by_cases hwpa : w = N.leafParent a
    · have hin1 : N.digraph.inDegree (N.leafParent a) = 1 :=
        ((N.isTreeVertex_iff).mp (hwpa ▸ htree)).1
      refine ⟨N'.leaf a, ?_, Or.inr ⟨a, rfl⟩⟩
      rw [cutReticulatedCherry_adj_iff]
      exact Or.inr (Or.inl ⟨N.eq_parent_of_adj hin1 (hwpa ▸ hvw),
        cutReticulatedCherry_leaf_val N hr a⟩)
    · let w' : CutCherryVerts N a b := ⟨w, hwpa, fun _ ↦ hwpb⟩
      refine ⟨w', (cutReticulatedCherry_adj_iff N hr v w').mpr (Or.inl hvw), Or.inl ?_⟩
      rw [PhylogeneticNetwork.isTreeVertex_iff,
        cut_inDeg_ne hr w' hwpb htree.notMem_range_leaf, cut_outDeg hr w']
      exact (N.isTreeVertex_iff).mp htree
  · refine ⟨N'.leaf x, ?_, Or.inr ⟨x, rfl⟩⟩
    rw [cutReticulatedCherry_adj_iff]
    exact Or.inl (by rw [cutReticulatedCherry_leaf_val]; exact hvw)

/-- Every tree-child phylogenetic network (of arbitrary in-degree) is stack-free and orchard
(`orchard2.tex:182`). -/
theorem treeChild_isStackFree_isOrchard {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) (htc : N.IsTreeChild) :
    N.IsStackFree ∧ N.IsOrchard := by
  refine ⟨htc.isStackFree, ?_⟩
  have hgen : ∀ n : ℕ, ∀ {X' : Type u} {V' : Type v} [Fintype V']
      (M : PhylogeneticNetwork X' V'), Fintype.card V' = n → M.IsTreeChild → M.IsOrchard := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X' V' _ M hcard hM
      have hpos := M.card_vertices_pos
      by_cases h1 : n ≤ 1
      · exact isOrchard_of_card_eq_one M (by omega)
      · have hgt : 1 < Fintype.card V' := by omega
        rcases (M.hasReduciblePair_iff).mp (hM.hasReduciblePair hgt) with
            ⟨a, b, hc⟩ | ⟨a, b, hr⟩
        · exact isOrchard_of_cherry_step hc
            (@ih _ (hcard ▸ reduceCherry_card_lt M) (EraseLeaf X' b) (ReduceCherryVerts M b)
              (by classical exact inferInstance) (reduceCherry M hc) rfl
              (reduceCherry_isTreeChild hM hc))
        · exact isOrchard_of_cut_step hr
            (@ih _ (hcard ▸ cutReticulatedCherry_card_lt M) X' (CutCherryVerts M a b)
              (by classical exact inferInstance) (cutReticulatedCherry M hr) rfl
              (cutReticulatedCherry_isTreeChild hM hr))
  exact hgen (Fintype.card V) N rfl htc

end TreeChildClass

section TreeSiblingTimeConsistentClass

private lemma hasReduciblePair_of_max_time_reticulation {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (hts : N.IsTreeSibling) (hsf : N.IsStackFree)
    (hcard : 1 < Fintype.card V) (t : V → ℕ)
    (ht : ∀ u v : V, N.digraph.Adj u v →
      (N.IsReticulation v → t u = t v) ∧ (¬ N.IsReticulation v → t u < t v))
    (tmax : ℕ) (htmax : ∀ v : V, v ∉ Set.range N.leaf → t v ≤ tmax)
    {r : V} (hr : N.IsReticulation r) (htr : tmax ≤ t r) :
    N.HasReduciblePair := by
  rw [PhylogeneticNetwork.isTreeSibling_iff] at hts
  rw [PhylogeneticNetwork.isStackFree_iff] at hsf
  have hnot_tree : ∀ {u w : V}, u ∉ Set.range N.leaf → tmax ≤ t u → N.digraph.Adj u w →
      ¬ N.IsTreeVertex w := fun _ htu huw hwt ↦ by
    have hlt := (ht _ _ huw).2 (fun hwr ↦ hwr.not_isTreeVertex hwt)
    have hle := htmax _ hwt.notMem_range_leaf; omega
  let c := N.retChild r
  have hrc : N.digraph.Adj r c := N.retChild_adj hr
  have hc_nret : ¬ N.IsReticulation c := fun hcr ↦ hsf r c ((N.isStackArc_iff).mpr ⟨hr, hcr, hrc⟩)
  have hc_ntree : ¬ N.IsTreeVertex c := hnot_tree hr.notMem_range_leaf htr hrc
  have hc_nroot : c ≠ N.root := fun hcr ↦ by
    have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨r, hcr ▸ hrc⟩
    have h0 := N.root_inDegree; omega
  have hc_leaf : c ∈ Set.range N.leaf := by
    by_contra hnl
    rcases N.internal_degree c hc_nroot hnl with htree | hret
    · exact hc_ntree ((N.isTreeVertex_iff).mpr htree)
    · exact hc_nret ((N.isReticulation_iff).mpr hret)
  rcases hc_leaf with ⟨b, hcb⟩
  have hpb : N.leafParent b = r := ((N.adj_leaf_iff hcard).mp (hcb ▸ hrc)).symm
  obtain ⟨p, w, hpr, hpw, _, hw⟩ := hts r hr
  have hp_nl : p ∉ Set.range N.leaf := fun ⟨y, hy⟩ ↦
    Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y) r (hy ▸ hpr)
  have htp : tmax ≤ t p := by have heq := (ht p r hpr).1 hr; omega
  rcases hw.resolve_left (hnot_tree hp_nl htp hpw) with ⟨a, rfl⟩
  have hpa : N.leafParent a = p := ((N.adj_leaf_iff hcard).mp hpw).symm
  have hab : a ≠ b := by
    rintro rfl; exact N.acyclic.isLoopless.not_adj_self r ((hpa.symm.trans hpb) ▸ hpr)
  exact (N.hasReduciblePair_iff).mpr (.inr ⟨a, b, (N.isReticulatedCherry_iff).mpr
    ⟨hab, hcard, hpb.symm ▸ hr, hpa.symm ▸ hpb.symm ▸ hpr⟩⟩)

/-- Every tree-sibling, time-consistent, stack-free network with `|V| > 1` has a reducible pair
(for arbitrary in-degree). -/
theorem hasReduciblePair_of_treeSibling_timeConsistent_isStackFree
    {X : Type u} {V : Type v} [Fintype V] {N : PhylogeneticNetwork X V}
    (hts : N.IsTreeSibling) (htc : N.IsTimeConsistent) (hsf : N.IsStackFree)
    (hcard : 1 < Fintype.card V) : N.HasReduciblePair := by
  classical
  rcases (PhylogeneticNetwork.isTimeConsistent_iff N).mp htc with ⟨t, ht⟩
  let S : Finset V := Finset.univ.filter fun v : V ↦ v ∉ Set.range N.leaf
  have hroot_mem : N.root ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.root_notMem_range_leaf_of_one_lt_card hcard⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image S t ⟨N.root, hroot_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
  have htmax : ∀ v : V, v ∉ Set.range N.leaf → t v ≤ t u := fun v hv ↦
    hu_max v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  by_cases hur : N.IsReticulation u
  · exact hasReduciblePair_of_max_time_reticulation hts hsf hcard t ht (t u) htmax hur le_rfl
  · have hout2 : N.digraph.outDegree u = 2 := N.outDegree_eq_two_of_nonLeaf_not_ret hu_mem hur
    obtain ⟨c₁, hc₁⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < N.digraph.outDegree u)
    let c₂ := N.otherChild u c₁
    have hc₂_ne : c₂ ≠ c₁ := N.otherChild_ne hout2 hc₁
    have hc₂ : N.digraph.Adj u c₂ := N.otherChild_adj hout2 hc₁
    by_cases hr₁ : N.IsReticulation c₁
    · exact hasReduciblePair_of_max_time_reticulation hts hsf hcard t ht (t u) htmax
        hr₁ (le_of_eq ((ht u c₁ hc₁).1 hr₁))
    · by_cases hr₂ : N.IsReticulation c₂
      · exact hasReduciblePair_of_max_time_reticulation hts hsf hcard t ht (t u) htmax
          hr₂ (le_of_eq ((ht u c₂ hc₂).1 hr₂))
      · have hleaf_of_child : ∀ {c : V}, N.digraph.Adj u c → ¬ N.IsReticulation c →
            c ∈ Set.range N.leaf := fun {c} huc hnr ↦ by
          by_contra hnl
          have hcnr : c ≠ N.root := fun hcr ↦ by
            have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨u, hcr ▸ huc⟩
            have h0 := N.root_inDegree; omega
          rcases N.internal_degree c hcnr hnl with _ | hret
          · have hlt := (ht u c huc).2 hnr; have hle := htmax c hnl; omega
          · exact hnr ((N.isReticulation_iff).mpr hret)
        obtain ⟨a, ha⟩ := hleaf_of_child hc₁ hr₁; obtain ⟨b, hb⟩ := hleaf_of_child hc₂ hr₂
        have hab : a ≠ b := fun heq ↦ hc₂_ne (hb.symm.trans (congrArg N.leaf heq.symm |>.trans ha))
        have hpa : N.leafParent a = u := ((N.adj_leaf_iff hcard).mp (ha ▸ hc₁)).symm
        have hpb : N.leafParent b = u := ((N.adj_leaf_iff hcard).mp (hb ▸ hc₂)).symm
        exact (N.hasReduciblePair_iff).mpr
          (.inl ⟨a, b, (N.isCherry_iff).mpr ⟨hab, hcard, hpa.trans hpb.symm⟩⟩)

/-- Reducing a cherry preserves tree-siblingness (`orchard2.tex`, Section 3). -/
theorem reduceCherry_isTreeSibling {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (hts : N.IsTreeSibling) {a b : X} (hc : N.IsCherry a b) :
    @PhylogeneticNetwork.IsTreeSibling (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc) := by
  classical
  rw [PhylogeneticNetwork.isTreeSibling_iff] at hts ⊢
  have hc' := (N.isCherry_iff).mp hc
  let N' := reduceCherry N hc
  intro v hv_ret
  have hcard' : 1 < Fintype.card (ReduceCherryVerts N b) := Fintype.one_lt_card_iff.mpr
    ⟨v, N'.leaf ⟨a, hc'.1⟩, fun heq ↦ hv_ret.notMem_range_leaf ⟨⟨a, hc'.1⟩, heq.symm⟩⟩
  have hpa_nroot : N.leafParent a ≠ N.root := (reduceCherry_one_lt_card_iff hc).mp hcard'
  have hv_retN : N.IsReticulation v.1 := (reduceCherry_isReticulation_iff N hc v).mp hv_ret
  obtain ⟨p, w, hpv, hpw, hwpv, hw⟩ := hts v.1 hv_retN
  have hpb_ne : p ≠ N.leafParent b := fun heq ↦ by
    rcases (hc.adj_parent_iff v.1).mp ((heq.trans hc'.2.2.symm) ▸ hpv) with ha | hb
    · exact hv_retN.notMem_range_leaf ⟨a, ha.symm⟩
    · exact hv_retN.notMem_range_leaf ⟨b, hb.symm⟩
  have hlb_ne : p ≠ N.leaf b := fun heq ↦
    Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) v.1 (heq ▸ hpv)
  let p' : ReduceCherryVerts N b := ⟨p, hlb_ne, hpb_ne⟩
  have hp'v : N'.digraph.Adj p' v := (reduceCherry_adj_iff N hc p' v).mpr (Or.inl hpv)
  rcases hw with htree | ⟨x, rfl⟩
  · by_cases hwpa : w = N.leafParent b
    · have hpa_eq : w = N.leafParent a := hwpa.trans hc'.2.2.symm
      have hin1 : N.digraph.inDegree (N.leafParent a) = 1 :=
        ((N.isTreeVertex_iff).mp (hpa_eq ▸ htree)).1
      refine ⟨p', N'.leaf ⟨a, hc'.1⟩, hp'v, ?_,
        fun heq ↦ hv_ret.notMem_range_leaf ⟨⟨a, hc'.1⟩, heq⟩, Or.inr ⟨⟨a, hc'.1⟩, rfl⟩⟩
      rw [reduceCherry_adj_iff]
      exact Or.inr ⟨hpa_nroot, N.eq_parent_of_adj hin1 (hpa_eq ▸ hpw),
        reduceCherry_leaf_val N hc ⟨a, hc'.1⟩⟩
    · have hwb : w ≠ N.leaf b := fun heq ↦ htree.notMem_range_leaf ⟨b, heq.symm⟩
      let w' : ReduceCherryVerts N b := ⟨w, hwb, hwpa⟩
      refine ⟨p', w', hp'v, (reduceCherry_adj_iff N hc p' w').mpr (Or.inl hpw),
        fun heq ↦ hwpv (congrArg Subtype.val heq), Or.inl ?_⟩
      rw [PhylogeneticNetwork.isTreeVertex_iff,
        rc_inDeg_nonleaf hc w' htree.notMem_range_leaf,
        rc_outDeg hc w']
      exact (N.isTreeVertex_iff).mp htree
  · have hxb : x ≠ b := fun heq ↦ hpb_ne ((N.adj_leaf_iff hc'.2.1).mp (heq ▸ hpw))
    refine ⟨p', N'.leaf ⟨x, hxb⟩, hp'v, ?_, fun heq ↦ hwpv ?_, Or.inr ⟨⟨x, hxb⟩, rfl⟩⟩
    · rw [reduceCherry_adj_iff]; exact Or.inl (by rw [reduceCherry_leaf_val]; exact hpw)
    · exact (reduceCherry_leaf_val N hc ⟨x, hxb⟩).symm.trans (congrArg Subtype.val heq)

/-- Cutting a Type-I reticulated cherry in a binary network preserves tree-siblingness
(`orchard2.tex`, Section 3). -/
theorem cutReticulatedCherry_isTreeSibling_of_isBinary {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (hbin : N.IsBinary) (hts : N.IsTreeSibling)
    {a b : X} (hr : N.IsReticulatedCherry a b) :
    @PhylogeneticNetwork.IsTreeSibling X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N hr) := by
  classical
  rw [PhylogeneticNetwork.isTreeSibling_iff] at hts ⊢; rw [PhylogeneticNetwork.isBinary_iff] at hbin
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hin2 : N.digraph.inDegree (N.leafParent b) = 2 := by
    have hle := hbin (N.leafParent b); have hge := ((N.isReticulation_iff).mp hr'.2.2.1).1; omega
  let N' := cutReticulatedCherry N hr
  intro v hv_ret
  have hv_retN : N.IsReticulation v.1 := (cut_isRet_iff hr v).mp hv_ret
  obtain ⟨p, w, hpv, hpw, hwpv, hw⟩ := hts v.1 hv_retN
  have hpa_ne : p ≠ N.leafParent a := fun heq ↦ by
    rcases (hr.adj_parent_a_iff v.1).mp (heq ▸ hpv) with ha | hpb
    · exact hv_retN.notMem_range_leaf ⟨a, ha.symm⟩
    · exact v.2.2 hin2 hpb
  have hpb_ne : p ≠ N.leafParent b := fun heq ↦ by
    have h1 := (N.adj_iff_eq_retChild hr'.2.2.1).mp (heq ▸ hpv)
    have h2 := (N.adj_iff_eq_retChild hr'.2.2.1).mp (N.leafParent_adj hr'.2.1 b)
    exact hv_retN.notMem_range_leaf ⟨b, (h1.trans h2.symm).symm⟩
  let p' : CutCherryVerts N a b := ⟨p, hpa_ne, fun _ ↦ hpb_ne⟩
  have hp'v : N'.digraph.Adj p' v := (cutReticulatedCherry_adj_iff N hr p' v).mpr (Or.inl hpv)
  rcases hw with htree | ⟨x, rfl⟩
  · have hwpb : w ≠ N.leafParent b := fun heq ↦ (heq ▸ hr'.2.2.1).not_isTreeVertex htree
    by_cases hwpa : w = N.leafParent a
    · have hin1 : N.digraph.inDegree (N.leafParent a) = 1 :=
        ((N.isTreeVertex_iff).mp (hwpa ▸ htree)).1
      refine ⟨p', N'.leaf a, hp'v, ?_, fun heq ↦ hv_ret.notMem_range_leaf ⟨a, heq⟩,
        Or.inr ⟨a, rfl⟩⟩
      rw [cutReticulatedCherry_adj_iff]
      exact Or.inr (Or.inl ⟨N.eq_parent_of_adj hin1 (hwpa ▸ hpw),
        cutReticulatedCherry_leaf_val N hr a⟩)
    · let w' : CutCherryVerts N a b := ⟨w, hwpa, fun _ ↦ hwpb⟩
      refine ⟨p', w', hp'v, (cutReticulatedCherry_adj_iff N hr p' w').mpr (Or.inl hpw),
        fun heq ↦ hwpv (congrArg Subtype.val heq), Or.inl ?_⟩
      rw [PhylogeneticNetwork.isTreeVertex_iff,
        cut_inDeg_ne hr w' hwpb htree.notMem_range_leaf, cut_outDeg hr w']
      exact (N.isTreeVertex_iff).mp htree
  · refine ⟨p', N'.leaf x, hp'v, ?_, fun heq ↦ hwpv ?_, Or.inr ⟨x, rfl⟩⟩
    · rw [cutReticulatedCherry_adj_iff]
      exact Or.inl (by rw [cutReticulatedCherry_leaf_val]; exact hpw)
    · exact (cutReticulatedCherry_leaf_val N hr x).symm.trans (congrArg Subtype.val heq)

/-- Reducing a cherry preserves time-consistency (`orchard2.tex`, Section 3). -/
theorem reduceCherry_isTimeConsistent {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (htc : N.IsTimeConsistent) {a b : X} (hc : N.IsCherry a b) :
    @PhylogeneticNetwork.IsTimeConsistent (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc) := by
  classical
  rw [PhylogeneticNetwork.isTimeConsistent_iff] at htc ⊢
  rcases htc with ⟨t, ht⟩
  have hc' := (N.isCherry_iff).mp hc
  refine ⟨fun v ↦ t v.1, fun u v huv ↦ ?_⟩
  rw [reduceCherry_isReticulation_iff N hc v]; rw [reduceCherry_adj_iff N hc u v] at huv
  rcases huv with h_old | ⟨hpa_nr, hu_gp, hv_a⟩
  · exact ht u.1 v.1 h_old
  · have htree_pa := hc.parent_root_or_tree.resolve_left hpa_nr
    have hlt1 := (ht u.1 (N.leafParent a) (hu_gp ▸ N.parent_adj
      ((N.isTreeVertex_iff).mp htree_pa).1)).2 (fun hr ↦ hr.not_isTreeVertex htree_pa)
    have hna_ret : ¬ N.IsReticulation v.1 := fun hr ↦ hr.notMem_range_leaf ⟨a, hv_a.symm⟩
    have hlt2 := (ht (N.leafParent a) v.1 (hv_a ▸ N.leafParent_adj hc'.2.1 a)).2 hna_ret
    exact ⟨fun hr ↦ absurd hr hna_ret, fun _ ↦ Nat.lt_trans hlt1 hlt2⟩

/-- Cutting a reticulated cherry preserves time-consistency (`orchard2.tex`, Section 3). -/
theorem cutReticulatedCherry_isTimeConsistent {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (htc : N.IsTimeConsistent) {a b : X}
    (hr : N.IsReticulatedCherry a b) :
    @PhylogeneticNetwork.IsTimeConsistent X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N hr) := by
  classical
  rw [PhylogeneticNetwork.isTimeConsistent_iff] at htc ⊢
  rcases htc with ⟨t, ht⟩
  have hr' := (N.isReticulatedCherry_iff).mp hr
  refine ⟨fun v ↦ t v.1, fun u v huv ↦ ?_⟩
  rw [cut_isRet_iff hr v]; rw [cutReticulatedCherry_adj_iff N hr u v] at huv
  rcases huv with h_old | ⟨hu_gp, hv_a⟩ | ⟨hin2, hu_q, hv_b⟩
  · exact ht u.1 v.1 h_old
  · have htree_pa := hr.parent_a_isTreeVertex
    have hlt1 := (ht u.1 (N.leafParent a) (hu_gp ▸ N.parent_adj
      ((N.isTreeVertex_iff).mp htree_pa).1)).2 (fun hr_p ↦ hr_p.not_isTreeVertex htree_pa)
    have hna_ret : ¬ N.IsReticulation v.1 := fun hr_v ↦ hr_v.notMem_range_leaf ⟨a, hv_a.symm⟩
    have hlt2 := (ht (N.leafParent a) v.1 (hv_a ▸ N.leafParent_adj hr'.2.1 a)).2 hna_ret
    exact ⟨fun hr_v ↦ absurd hr_v hna_ret, fun _ ↦ Nat.lt_trans hlt1 hlt2⟩
  · have heq := (ht u.1 (N.leafParent b) (hu_q ▸ cutCherryOtherParent_adj N hr hin2)).1 hr'.2.2.1
    have hnb_ret : ¬ N.IsReticulation v.1 := fun hr_v ↦ hr_v.notMem_range_leaf ⟨b, hv_b.symm⟩
    have hlt := (ht (N.leafParent b) v.1 (hv_b ▸ N.leafParent_adj hr'.2.1 b)).2 hnb_ret
    exact ⟨fun hr_v ↦ absurd hr_v hnb_ret, fun _ ↦ by dsimp; omega⟩

/-- Every binary, tree-sibling, time-consistent, stack-free phylogenetic network is orchard
(`orchard2.tex:182`, `[erd19]`). -/
theorem treeSibling_timeConsistent_isStackFree_isOrchard_of_isBinary
    {X : Type u} {V : Type v} [Fintype V] (N : PhylogeneticNetwork X V)
    (hbin : N.IsBinary) (hts : N.IsTreeSibling) (htc : N.IsTimeConsistent)
    (hsf : N.IsStackFree) : N.IsOrchard := by
  have hgen : ∀ n : ℕ, ∀ {X' : Type u} {V' : Type v} [Fintype V']
      (M : PhylogeneticNetwork X' V'), Fintype.card V' = n →
      M.IsBinary → M.IsTreeSibling → M.IsTimeConsistent → M.IsStackFree → M.IsOrchard := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X' V' _ M hcard hM_bin hM_ts hM_tc hM_sf
      have hpos := M.card_vertices_pos
      by_cases h1 : n ≤ 1
      · exact isOrchard_of_card_eq_one M (by omega)
      · have hgt : 1 < Fintype.card V' := by omega
        rcases (M.hasReduciblePair_iff).mp
            (hasReduciblePair_of_treeSibling_timeConsistent_isStackFree hM_ts hM_tc hM_sf hgt)
            with ⟨a, b, hc⟩ | ⟨a, b, hr⟩
        · exact isOrchard_of_cherry_step hc (@ih _ (hcard ▸ reduceCherry_card_lt M)
            (EraseLeaf X' b) (ReduceCherryVerts M b) (by classical exact inferInstance)
            (reduceCherry M hc) rfl (reduceCherry_isBinary hc hM_bin)
            (reduceCherry_isTreeSibling hM_ts hc) (reduceCherry_isTimeConsistent hM_tc hc)
            (reduceCherry_isStackFree hM_sf hc))
        · exact isOrchard_of_cut_step hr (@ih _ (hcard ▸ cutReticulatedCherry_card_lt M)
            X' (CutCherryVerts M a b) (by classical exact inferInstance)
            (cutReticulatedCherry M hr) rfl (cutReticulatedCherry_isBinary hr hM_bin)
            (cutReticulatedCherry_isTreeSibling_of_isBinary hM_bin hM_ts hr)
            (cutReticulatedCherry_isTimeConsistent hM_tc hr)
            (cutReticulatedCherry_isStackFree M hr hM_sf))
  exact hgen (Fintype.card V) N rfl hbin hts htc hsf

end TreeSiblingTimeConsistentClass

section FiniteNetworkBuilders

private def finInDeg {N : ℕ} (adj : Fin N → Fin N → Bool) (v : Fin N) : ℕ :=
  (List.finRange N).countP (fun u ↦ adj u v)

private def finOutDeg {N : ℕ} (adj : Fin N → Fin N → Bool) (u : Fin N) : ℕ :=
  (List.finRange N).countP (fun v ↦ adj u v)

private lemma digraph_isAcyclic_of_lt {N : ℕ} {r : Fin N → Fin N → Prop}
    (hlt : ∀ u v : Fin N, r u v → u.1 < v.1) : (⟨r⟩ : Digraph (Fin N)).IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨(Equiv.refl (Fin N)).trans (finCongr (Fintype.card_fin N).symm), fun u v huv ↦ ?_⟩
  simp only [Equiv.trans_apply, Equiv.refl_apply, finCongr_apply]; exact hlt u v huv

private lemma finDigraph_isAcyclic_of_lt {N : ℕ} {adj : Fin N → Fin N → Bool}
    (hlt : ∀ u v : Fin N, adj u v = true → u.1 < v.1) :
    (⟨fun u v ↦ adj u v = true⟩ : Digraph (Fin N)).IsAcyclic :=
  digraph_isAcyclic_of_lt hlt

private lemma finDigraph_inDegree_eq {N : ℕ} (adj : Fin N → Fin N → Bool) (v : Fin N) :
    (⟨fun u w ↦ adj u w = true⟩ : Digraph (Fin N)).inDegree v = finInDeg adj v := by
  classical
  have hdec : DecidableRel (fun u w : Fin N ↦ adj u w = true) := fun u w ↦ inferInstance
  rw [@Digraph.inDegree_eq_card_filter (Fin N) _ ⟨fun u w ↦ adj u w = true⟩ hdec v, finInDeg,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_finRange]

private lemma finDigraph_outDegree_eq {N : ℕ} (adj : Fin N → Fin N → Bool) (u : Fin N) :
    (⟨fun w z ↦ adj w z = true⟩ : Digraph (Fin N)).outDegree u = finOutDeg adj u := by
  classical
  have hdec : DecidableRel (fun w z : Fin N ↦ adj w z = true) := fun w z ↦ inferInstance
  rw [@Digraph.outDegree_eq_card_filter (Fin N) _ ⟨fun w z ↦ adj w z = true⟩ hdec u, finOutDeg,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_finRange]

private def mkFinNetwork {L N : ℕ} (adj : Fin N → Fin N → Bool) (leaf : Fin L ↪ Fin N)
    (root : Fin N) (hL : 0 < L) (hlt : ∀ u v : Fin N, adj u v = true → u.1 < v.1)
    (hroot_in : finInDeg adj root = 0)
    (hroot_out : (N = 1 ∧ finOutDeg adj root = 0 ∧ ∃ x : Fin L, leaf x = root) ∨
      (finOutDeg adj root = 2 ∧ ∀ x : Fin L, leaf x ≠ root))
    (hleaf_in : ∀ x : Fin L, finInDeg adj (leaf x) = if N = 1 then 0 else 1)
    (hleaf_out : ∀ x : Fin L, finOutDeg adj (leaf x) = 0)
    (hint : ∀ v : Fin N, v ≠ root → (∀ x : Fin L, leaf x ≠ v) →
      (finInDeg adj v = 1 ∧ finOutDeg adj v = 2) ∨ (2 ≤ finInDeg adj v ∧ finOutDeg adj v = 1)) :
    PhylogeneticNetwork (Fin L) (Fin N) where
  digraph := ⟨fun u v ↦ adj u v = true⟩; leaf := leaf; root := root
  nonempty_leaves := ⟨⟨0, hL⟩⟩; acyclic := finDigraph_isAcyclic_of_lt hlt
  root_inDegree := (finDigraph_inDegree_eq adj root).trans hroot_in
  root_outDegree := by
    rw [Fintype.card_fin, finDigraph_outDegree_eq adj root]
    rcases hroot_out with ⟨h1, h0, hx⟩ | ⟨h2, hnr⟩
    · exact Or.inl ⟨h1, h0, hx⟩
    · exact Or.inr ⟨h2, fun ⟨x, hx⟩ ↦ hnr x hx⟩
  leaf_inDegree x := by rw [Fintype.card_fin, finDigraph_inDegree_eq]; exact hleaf_in x
  leaf_outDegree x := (finDigraph_outDegree_eq adj (leaf x)).trans (hleaf_out x)
  internal_degree v hvr hv_nl := by
    rw [finDigraph_inDegree_eq, finDigraph_outDegree_eq]
    exact hint v hvr (fun x hx ↦ hv_nl ⟨x, hx⟩)

end FiniteNetworkBuilders

section NonbinaryCounterexample

private def nonbinaryAdj (u v : Fin 13) : Bool :=
  match u.1 with
  | 0 => v.1 == 1 || v.1 == 2
  | 1 => v.1 == 3 || v.1 == 5
  | 2 => v.1 == 4 || v.1 == 6
  | 3 => v.1 == 7 || v.1 == 8
  | 4 => v.1 == 7 || v.1 == 8
  | 5 => v.1 == 7 || v.1 == 9
  | 6 => v.1 == 8 || v.1 == 11
  | 7 => v.1 == 10
  | 8 => v.1 == 12
  | _ => false

private def nonbinaryLeaf : Fin 4 ↪ Fin 13 where
  toFun x := ⟨x.1 + 9, by omega⟩
  inj' x y h := Fin.ext (by have hval := congrArg Fin.val h; dsimp only at hval; omega)

/-- The 13-vertex, 4-leaf non-binary network disproving the prose claim at `orchard2.tex:182`
that tree-sibling, time-consistent, stack-free networks with in-degree `> 2` are orchard:
vertices `7` and `8` are in-degree-3 reticulations sharing parents `3, 4` and having extra tree
parents `5 → (9, 7)` and `6 → (11, 8)`. -/
def nonbinaryCounterexampleNet : PhylogeneticNetwork (Fin 4) (Fin 13) :=
  mkFinNetwork nonbinaryAdj nonbinaryLeaf 0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma nonbinary_inDeg (v : Fin 13) :
    nonbinaryCounterexampleNet.digraph.inDegree v = finInDeg nonbinaryAdj v :=
  finDigraph_inDegree_eq nonbinaryAdj v

private lemma nonbinary_outDeg (u : Fin 13) :
    nonbinaryCounterexampleNet.digraph.outDegree u = finOutDeg nonbinaryAdj u :=
  finDigraph_outDegree_eq nonbinaryAdj u

private lemma nonbinary_adj {u v : Fin 13} (h : nonbinaryAdj u v = true) :
    nonbinaryCounterexampleNet.digraph.Adj u v := h

private lemma nonbinary_leaf_val (x : Fin 4) :
    nonbinaryCounterexampleNet.leaf x = ⟨x.1 + 9, by omega⟩ := rfl

/-- `nonbinaryCounterexampleNet` is not binary (`inDegree 7 = 3`). -/
theorem nonbinaryCounterexampleNet_not_isBinary : ¬ nonbinaryCounterexampleNet.IsBinary := by
  intro hbin
  have h7 := (nonbinaryCounterexampleNet.isBinary_iff.mp hbin) 7
  rw [nonbinary_inDeg] at h7; exact absurd h7 (by decide)

private def nonbinaryTime (v : Fin 13) : ℕ :=
  match v.1 with | 0 => 0 | 1 | 2 => 1 | 9 | 10 | 11 | 12 => 3 | _ => 2

/-- `nonbinaryCounterexampleNet` is tree-sibling. -/
theorem nonbinaryCounterexampleNet_isTreeSibling : nonbinaryCounterexampleNet.IsTreeSibling := by
  rw [PhylogeneticNetwork.isTreeSibling_iff]; intro v hv
  have hout : finOutDeg nonbinaryAdj v = 1 := by
    rw [← nonbinary_outDeg]; exact ((nonbinaryCounterexampleNet.isReticulation_iff).mp hv).2
  rcases (by decide : ∀ w : Fin 13, finOutDeg nonbinaryAdj w = 1 → w = 7 ∨ w = 8) v hout with
    rfl | rfl
  · exact ⟨5, 9, nonbinary_adj (by decide), nonbinary_adj (by decide), by decide, .inr ⟨0, rfl⟩⟩
  · exact ⟨6, 11, nonbinary_adj (by decide), nonbinary_adj (by decide), by decide, .inr ⟨2, rfl⟩⟩

/-- `nonbinaryCounterexampleNet` is time-consistent. -/
theorem nonbinaryCounterexampleNet_isTimeConsistent :
    nonbinaryCounterexampleNet.IsTimeConsistent := by
  rw [PhylogeneticNetwork.isTimeConsistent_iff]; refine ⟨nonbinaryTime, fun u v huv ↦ ?_⟩
  have hret : nonbinaryCounterexampleNet.IsReticulation v ↔ (v = 7 ∨ v = 8) := by
    rw [nonbinaryCounterexampleNet.isReticulation_iff_outDegree_eq_one, nonbinary_outDeg]
    exact (by decide : ∀ w : Fin 13, finOutDeg nonbinaryAdj w = 1 ↔ w = 7 ∨ w = 8) v
  rw [hret]
  exact (by decide : ∀ a b : Fin 13, nonbinaryAdj a b = true →
    ((b = 7 ∨ b = 8) → nonbinaryTime a = nonbinaryTime b) ∧
    (¬ (b = 7 ∨ b = 8) → nonbinaryTime a < nonbinaryTime b)) u v huv

/-- `nonbinaryCounterexampleNet` is stack-free. -/
theorem nonbinaryCounterexampleNet_isStackFree : nonbinaryCounterexampleNet.IsStackFree := by
  rw [PhylogeneticNetwork.isStackFree_iff]; intro u v hst
  rcases (nonbinaryCounterexampleNet.isStackArc_iff).mp hst with ⟨hu, hv, huv⟩
  have hret : ∀ w : Fin 13, nonbinaryCounterexampleNet.IsReticulation w → w = 7 ∨ w = 8 :=
    fun w hw ↦ (by decide : ∀ z : Fin 13, finOutDeg nonbinaryAdj z = 1 → z = 7 ∨ z = 8) w
      (by rw [← nonbinary_outDeg]; exact ((nonbinaryCounterexampleNet.isReticulation_iff).mp hw).2)
  change nonbinaryAdj u v = true at huv
  rcases hret u hu with rfl | rfl <;> rcases hret v hv with rfl | rfl <;>
    exact absurd huv (by decide)

private lemma nonbinary_step1_not_isOrchard {V₁ : Type} [Fintype V₁]
    (N₁ : PhylogeneticNetwork (Fin 4) V₁) (φ₁ : Fin 13 → V₁) (hcard1 : 1 < Fintype.card V₁)
    (h_inj : ∀ {a b : Fin 13}, a ≠ 5 → b ≠ 5 → a ≠ b → φ₁ a ≠ φ₁ b)
    (hlp0 : N₁.leafParent 0 = φ₁ 1) (hlp1 : N₁.leafParent 1 = φ₁ 7)
    (hlp2 : N₁.leafParent 2 = φ₁ 6) (hlp3 : N₁.leafParent 3 = φ₁ 8) (hl2 : N₁.leaf 2 = φ₁ 11)
    (hret8 : N₁.IsReticulation (φ₁ 8)) (hin8 : N₁.digraph.inDegree (φ₁ 8) ≠ 2)
    (hin6 : N₁.digraph.inDegree (φ₁ 6) = 1) (hout1 : N₁.digraph.outDegree (φ₁ 1) = 2)
    (hout2 : N₁.digraph.outDegree (φ₁ 2) = 2) (hadj26 : N₁.digraph.Adj (φ₁ 2) (φ₁ 6))
    (hadj68 : N₁.digraph.Adj (φ₁ 6) (φ₁ 8))
    (hno : ∀ u v : Fin 13, (u = 1 ∨ u = 2 ∨ u = 7 ∨ u = 8) → (v = 7 ∨ v = 8) →
      ¬ N₁.digraph.Adj (φ₁ u) (φ₁ v)) : ¬ N₁.IsOrchard := by
  classical
  have hr₂ : N₁.IsReticulatedCherry 2 3 := (N₁.isReticulatedCherry_iff).mpr
    ⟨by decide, hcard1, hlp3 ▸ hret8, by rw [hlp2, hlp3]; exact hadj68⟩
  let N₂ := cutReticulatedCherry N₁ hr₂
  have hin3 : N₁.digraph.inDegree (N₁.leafParent 3) ≠ 2 := hlp3 ▸ hin8
  have h2_lp0 : (N₂.leafParent 0).1 = φ₁ 1 := by
    rw [cutReticulatedCherry_leafParent_ne_val N₁ hr₂ (by decide) (fun h ↦ absurd h hin3), hlp0]
  have h2_lp1 : (N₂.leafParent 1).1 = φ₁ 7 := by
    rw [cutReticulatedCherry_leafParent_ne_val N₁ hr₂ (by decide) (fun h ↦ absurd h hin3), hlp1]
  have h2_lp2 : (N₂.leafParent 2).1 = φ₁ 2 := by
    rw [cutReticulatedCherry_leafParent_a_val N₁ hr₂]
    exact (N₁.eq_parent_of_adj (hlp2 ▸ hin6) (hlp2 ▸ hadj26)).symm
  have h2_lp3 : (N₂.leafParent 3).1 = φ₁ 8 := by
    rw [cutReticulatedCherry_leafParent_ne_val N₁ hr₂ (by decide) (fun h ↦ absurd h hin3), hlp3]
  let pf : Fin 4 → Fin 13 := ![1, 7, 2, 8]
  have hpf : ∀ z : Fin 4, (N₂.leafParent z).1 = φ₁ (pf z) := fun ⟨z, hz⟩ ↦ by
    interval_cases z <;> assumption
  have h2_max : ¬ N₂.HasReduciblePair := by
    rw [N₂.hasReduciblePair_iff]; rintro (⟨x, y, hc⟩ | ⟨x, y, hr⟩)
    · have hc' := (N₂.isCherry_iff).mp hc
      exact h_inj (by fin_cases x <;> decide) (by fin_cases y <;> decide)
        (by fin_cases x <;> fin_cases y <;> simp only [pf] <;>
            first | exact absurd rfl hc'.1 | decide)
        ((hpf x).symm.trans ((congrArg Subtype.val hc'.2.2).trans (hpf y)))
    · have hr' := (N₂.isReticulatedCherry_iff).mp hr
      have hxy_adj := hr'.2.2.2; rw [cutReticulatedCherry_adj_iff N₁ hr₂] at hxy_adj
      have hy_out := ((N₂.isReticulation_iff).mp hr'.2.2.1).2
      have hv78 : pf y = 7 ∨ pf y = 8 := by
        fin_cases y
        · have : N₂.digraph.outDegree (N₂.leafParent 0) = 2 := by
            rw [cut_outDeg hr₂, h2_lp0, hout1]
          change N₂.digraph.outDegree (N₂.leafParent 0) = 1 at hy_out; omega
        · exact .inl rfl
        · have : N₂.digraph.outDegree (N₂.leafParent 2) = 2 := by
            rw [cut_outDeg hr₂, h2_lp2, hout2]
          change N₂.digraph.outDegree (N₂.leafParent 2) = 1 at hy_out; omega
        · exact .inr rfl
      have hu : pf x = 1 ∨ pf x = 2 ∨ pf x = 7 ∨ pf x = 8 := by
        fin_cases x <;> decide
      rcases hxy_adj with h0 | ⟨_, ha⟩ | ⟨h2, _⟩
      · exact hno (pf x) (pf y) hu hv78 ((hpf x) ▸ (hpf y) ▸ h0)
      · rw [hl2] at ha
        exact h_inj (by fin_cases y <;> decide) (by decide)
          (by rcases hv78 with h | h <;> rw [h] <;> decide) ((hpf y).symm.trans ha)
      · exact absurd h2 hin3
  intro ho₁
  exact absurd ((ho₁.of_cutReticulatedCherry hr₂).exists_reduciblePair_of_one_lt_card
    (cutReticulatedCherry_card_gt_one N₁ hr₂)) h2_max

private lemma nonbinary_not_isOrchard_aux {V : Type} [Fintype V]
    (N₀ : PhylogeneticNetwork (Fin 4) V) (φ : NetworkIso nonbinaryCounterexampleNet N₀) :
    ¬ N₀.IsOrchard := by
  classical
  have hcard0 : 1 < Fintype.card V := by rw [← φ.card_eq]; decide
  have h_adj : ∀ u v : Fin 13, nonbinaryAdj u v = true →
      N₀.digraph.Adj (φ.toIso u) (φ.toIso v) := fun u v h ↦
    φ.toIso.map_rel_iff.mpr (nonbinary_adj h)
  have h_lp : ∀ (x : Fin 4) (u k : Fin 13), k.1 = x.1 + 9 → nonbinaryAdj u k = true →
      N₀.leafParent x = φ.toIso u := fun x u k hk h ↦
    ((N₀.adj_leaf_iff hcard0).mp (by
      have hle : N₀.leaf x = φ.toIso k :=
        (φ.leaf_eq x).symm.trans (congrArg φ.toIso (Fin.ext hk.symm))
      rw [hle]; exact h_adj u k h)).symm
  have hlp0 : N₀.leafParent 0 = φ.toIso 5 := h_lp 0 5 9 rfl (by decide)
  have hlp1 : N₀.leafParent 1 = φ.toIso 7 := h_lp 1 7 10 rfl (by decide)
  have hlp2 : N₀.leafParent 2 = φ.toIso 6 := h_lp 2 6 11 rfl (by decide)
  have hlp3 : N₀.leafParent 3 = φ.toIso 8 := h_lp 3 8 12 rfl (by decide)
  have h_in : ∀ v : Fin 13, N₀.digraph.inDegree (φ.toIso v) = finInDeg nonbinaryAdj v :=
    fun v ↦ (φ.inDegree_eq v).trans (nonbinary_inDeg v)
  have h_out : ∀ u : Fin 13, N₀.digraph.outDegree (φ.toIso u) = finOutDeg nonbinaryAdj u :=
    fun u ↦ (φ.outDegree_eq u).trans (nonbinary_outDeg u)
  have hret7 : N₀.IsReticulation (φ.toIso 7) := (N₀.isReticulation_iff).mpr
    ⟨(h_in 7).symm ▸ by decide, (h_out 7).symm ▸ by decide⟩
  have hret8 : N₀.IsReticulation (φ.toIso 8) := (N₀.isReticulation_iff).mpr
    ⟨(h_in 8).symm ▸ by decide, (h_out 8).symm ▸ by decide⟩
  have hr₁ : N₀.IsReticulatedCherry 0 1 := (N₀.isReticulatedCherry_iff).mpr
    ⟨by decide, hcard0, hlp1 ▸ hret7, by rw [hlp0, hlp1]; exact h_adj 5 7 (by decide)⟩
  let N₁ := cutReticulatedCherry N₀ hr₁
  have hin7 : N₀.digraph.inDegree (N₀.leafParent 1) ≠ 2 := by rw [hlp1, h_in 7]; decide
  have hne_iso : ∀ {a b : Fin 13}, a ≠ b → φ.toIso a ≠ φ.toIso b :=
    fun h heq ↦ h (φ.toIso.injective heq)
  let φ₁ : Fin 13 → CutCherryVerts N₀ 0 1 := fun k ↦
    if hk : k ≠ 5 then ⟨φ.toIso k, ⟨hlp0 ▸ hne_iso hk, fun h ↦ absurd h hin7⟩⟩ else N₁.root
  have hφ₁ : ∀ {k : Fin 13}, k ≠ 5 → (φ₁ k).1 = φ.toIso k := fun hk ↦ by
    dsimp only [φ₁]; rw [dite_eq_left hk]
  have hnl : ∀ k : Fin 13, k.1 ≤ 8 → φ.toIso k ∉ Set.range N₀.leaf := fun k hk ⟨y, hy⟩ ↦
    hne_iso (Fin.ne_of_val_ne (by dsimp; omega)) (hy.symm.trans
      ((φ.leaf_eq y).symm.trans (congrArg φ.toIso (nonbinary_leaf_val y))))
  have h1_lp0 : N₁.leafParent 0 = φ₁ 1 := Subtype.ext (by
    rw [cutReticulatedCherry_leafParent_a_val N₀ hr₁, hφ₁ (by decide), hlp0]
    exact (N₀.eq_parent_of_adj ((h_in 5).trans (by decide)) (h_adj 1 5 (by decide))).symm)
  have h1_lp1 : N₁.leafParent 1 = φ₁ 7 := Subtype.ext (by
    rw [cutReticulatedCherry_leafParent_ne_val N₀ hr₁ (by decide) (fun h ↦ absurd h hin7),
      hφ₁ (by decide), hlp1])
  have h1_lp2 : N₁.leafParent 2 = φ₁ 6 := Subtype.ext (by
    rw [cutReticulatedCherry_leafParent_ne_val N₀ hr₁ (by decide) (fun h ↦ absurd h hin7),
      hφ₁ (by decide), hlp2])
  have h1_lp3 : N₁.leafParent 3 = φ₁ 8 := Subtype.ext (by
    rw [cutReticulatedCherry_leafParent_ne_val N₀ hr₁ (by decide) (fun h ↦ absurd h hin7),
      hφ₁ (by decide), hlp3])
  intro ho
  refine nonbinary_step1_not_isOrchard N₁ φ₁ (cutReticulatedCherry_card_gt_one N₀ hr₁)
    (fun ha hb hab heq ↦ hne_iso hab ((hφ₁ ha).symm.trans ((congrArg Subtype.val heq).trans
      (hφ₁ hb))))
    h1_lp0 h1_lp1 h1_lp2 h1_lp3
    (Subtype.ext ((cutReticulatedCherry_leaf_val N₀ hr₁ 2).trans
      (((φ.leaf_eq 2).symm.trans (congrArg φ.toIso (nonbinary_leaf_val 2))).trans
        (hφ₁ (by decide)).symm)))
    (by rw [cut_isRet_iff hr₁, hφ₁ (by decide)]; exact hret8)
    (by rw [cut_inDeg_ne hr₁ (φ₁ 8) (by rw [hφ₁ (by decide), hlp1]; exact hne_iso (by decide))
          (by rw [hφ₁ (by decide)]; exact hnl 8 (by decide)), hφ₁ (by decide), h_in 8]; decide)
    (by rw [cut_inDeg_ne hr₁ (φ₁ 6) (by rw [hφ₁ (by decide), hlp1]; exact hne_iso (by decide))
          (by rw [hφ₁ (by decide)]; exact hnl 6 (by decide)), hφ₁ (by decide), h_in 6]; decide)
    (by rw [cut_outDeg hr₁, hφ₁ (by decide), h_out 1]; decide)
    (by rw [cut_outDeg hr₁, hφ₁ (by decide), h_out 2]; decide)
    (by rw [cutReticulatedCherry_adj_iff N₀ hr₁, hφ₁ (by decide), hφ₁ (by decide)]
        exact .inl (h_adj 2 6 (by decide)))
    (by rw [cutReticulatedCherry_adj_iff N₀ hr₁, hφ₁ (by decide), hφ₁ (by decide)]
        exact .inl (h_adj 6 8 (by decide)))
    (fun u v hu hv hadj ↦ ?_) (ho.of_cutReticulatedCherry hr₁)
  have hu5 : u ≠ 5 := by rintro rfl; simp at hu
  have hv5 : v ≠ 5 := by rintro rfl; simp at hv
  rw [cutReticulatedCherry_adj_iff N₀ hr₁, hφ₁ hu5, hφ₁ hv5] at hadj
  rcases hadj with h0 | ⟨_, ha⟩ | ⟨h2, _⟩
  · have hno : ∀ a b : Fin 13, (a = 1 ∨ a = 2 ∨ a = 7 ∨ a = 8) → (b = 7 ∨ b = 8) →
        nonbinaryAdj a b = false := by decide
    have hadj' := φ.toIso.map_rel_iff.mp h0
    change nonbinaryAdj u v = true at hadj'; rw [hno u v hu hv] at hadj'
    exact Bool.false_ne_true hadj'
  · have hleaf0 : N₀.leaf 0 = φ.toIso 9 :=
      (φ.leaf_eq 0).symm.trans (congrArg φ.toIso (nonbinary_leaf_val 0))
    rw [hleaf0] at ha; rcases hv with rfl | rfl <;> exact hne_iso (by decide) ha
  · exact absurd h2 hin7

/-- `nonbinaryCounterexampleNet` is not orchard: after cutting `(0, 1)` and `(2, 3)`, the
resulting 11-vertex network has no reducible pair. -/
theorem nonbinaryCounterexampleNet_not_isOrchard : ¬ nonbinaryCounterexampleNet.IsOrchard :=
  nonbinary_not_isOrchard_aux nonbinaryCounterexampleNet (NetworkIsoAlong.refl _)

/-- Refutation of the non-binary generalization claimed at `orchard2.tex:182`:
`nonbinaryCounterexampleNet` is tree-sibling, time-consistent, and stack-free, yet not orchard. -/
theorem nonbinary_treeSibling_timeConsistent_isStackFree_not_isOrchard :
    nonbinaryCounterexampleNet.IsTreeSibling ∧ nonbinaryCounterexampleNet.IsTimeConsistent ∧
      nonbinaryCounterexampleNet.IsStackFree ∧ ¬ nonbinaryCounterexampleNet.IsOrchard :=
  ⟨nonbinaryCounterexampleNet_isTreeSibling, nonbinaryCounterexampleNet_isTimeConsistent,
    nonbinaryCounterexampleNet_isStackFree, nonbinaryCounterexampleNet_not_isOrchard⟩

end NonbinaryCounterexample

end

end Papers.arxiv_2012_00109
