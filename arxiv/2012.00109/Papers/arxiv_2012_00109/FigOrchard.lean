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

public import Papers.arxiv_2012_00109.SecondaryClasses

/-!
# Figure 1 Orchard Network Example (`orchard2.tex`, Section 2 and Section 4)

This module constructs and verifies the 20-vertex, 6-leaf example phylogenetic network
`figOrchardNet` from Figure 1 of Bai, Erdős, Semple, and Steel (2020) (`arXiv:2012.00109`,
`orchard.pdf`, `orchard2.tex:104-109, 139, 301`) under standard Lean axioms:

- `figOrchardNet`: explicit network on `Fin 6` leaves (`14..19` for `x₁..x₆`) and `Fin 20`
  vertices (`0` root, `8, 10, 12` for `u, v, w`).
- `figOrchardNet_nonleaf_of_lt`: vertices `< 14` are non-leaf.
- `figOrchardNet_isCherry_x3_x4` and `figOrchardNet_isReticulatedCherry_x6_x5`: witnesses for the
  cherry `{x₃, x₄}` and reticulated cherry `(x₆, x₅)`.
- `figOrchardNet_uvw_ancestralVec_eq`: vertices `u = 8`, `v = 10`, and `w = 12` have identical
  ancestral vectors.
- `figOrchardNet_isOrchard`: `figOrchardNet` is orchard via reducing `{x₃, x₄}`, cutting
  `(x₆, x₅)` and `(x₅, x₃)`, and showing the resulting reduced network is tree-child.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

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
    List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_finRange]

private lemma finDigraph_outDegree_eq {N : ℕ} (adj : Fin N → Fin N → Bool) (u : Fin N) :
    (⟨fun w z ↦ adj w z = true⟩ : Digraph (Fin N)).outDegree u = finOutDeg adj u := by
  classical
  have hdec : DecidableRel (fun w z : Fin N ↦ adj w z = true) := fun w z ↦ inferInstance
  rw [@Digraph.outDegree_eq_card_filter (Fin N) _ ⟨fun w z ↦ adj w z = true⟩ hdec u, finOutDeg,
    List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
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

section FigOrchardExample

private def figOrchardAdj (u v : Fin 20) : Bool :=
  match u.1 with
  | 0 => v.1 == 1 || v.1 == 3
  | 1 => v.1 == 2 || v.1 == 4
  | 2 => v.1 == 4 || v.1 == 14
  | 3 => v.1 == 4 || v.1 == 5
  | 4 => v.1 == 6
  | 5 => v.1 == 7 || v.1 == 8
  | 6 => v.1 == 8 || v.1 == 15
  | 7 => v.1 == 9 || v.1 == 11
  | 8 => v.1 == 10
  | 9 => v.1 == 10 || v.1 == 13
  | 10 => v.1 == 12
  | 11 => v.1 == 13 || v.1 == 19
  | 12 => v.1 == 16 || v.1 == 17
  | 13 => v.1 == 18
  | _ => false

private def figOrchardLeaf : Fin 6 ↪ Fin 20 where
  toFun x := ⟨x.1 + 14, by omega⟩
  inj' x y h := Fin.ext (by have hval := congrArg Fin.val h; dsimp only at hval; omega)

/-- The 20-vertex, 6-leaf example phylogenetic network from Fig. 1 (`orchard.pdf`,
`orchard2.tex:104-109, 139, 301`), with leaves `14..19` corresponding to `x₁..x₆` and vertices
`8, 10, 12` corresponding to `u, v, w`. -/
def figOrchardNet : PhylogeneticNetwork (Fin 6) (Fin 20) :=
  mkFinNetwork figOrchardAdj figOrchardLeaf 0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma figOrchard_inDeg (v : Fin 20) :
    figOrchardNet.digraph.inDegree v = finInDeg figOrchardAdj v :=
  finDigraph_inDegree_eq figOrchardAdj v

private lemma figOrchard_outDeg (u : Fin 20) :
    figOrchardNet.digraph.outDegree u = finOutDeg figOrchardAdj u :=
  finDigraph_outDegree_eq figOrchardAdj u

private lemma figOrchard_adj {u v : Fin 20} (h : figOrchardAdj u v = true) :
    figOrchardNet.digraph.Adj u v := h

private lemma figOrchard_leaf_val (x : Fin 6) :
    figOrchardNet.leaf x = ⟨x.1 + 14, by omega⟩ := rfl

/-- Every vertex `< 14` of `figOrchardNet` is non-leaf. -/
theorem figOrchardNet_nonleaf_of_lt {v : Fin 20} (hv : v.1 < 14) :
    v ∉ Set.range figOrchardNet.leaf := fun ⟨y, hy⟩ ↦ by
  have hval := congrArg Fin.val (hy.symm.trans (figOrchard_leaf_val y)); dsimp only at hval; omega

/-- `{x₃, x₄}` (`2, 3` in `Fin 6`) is a cherry of `figOrchardNet`. -/
theorem figOrchardNet_isCherry_x3_x4 : figOrchardNet.IsCherry 2 3 := by
  have hcard : 1 < Fintype.card (Fin 20) := by decide
  have hlp2 : figOrchardNet.leafParent 2 = 12 :=
    ((figOrchardNet.adj_leaf_iff hcard).mp (figOrchard_adj (by decide))).symm
  have hlp3 : figOrchardNet.leafParent 3 = 12 :=
    ((figOrchardNet.adj_leaf_iff hcard).mp (figOrchard_adj (by decide))).symm
  exact (figOrchardNet.isCherry_iff).mpr ⟨by decide, hcard, hlp2.trans hlp3.symm⟩

/-- `(x₆, x₅)` (`5, 4` in `Fin 6`) is a reticulated cherry of `figOrchardNet`. -/
theorem figOrchardNet_isReticulatedCherry_x6_x5 : figOrchardNet.IsReticulatedCherry 5 4 := by
  have hcard : 1 < Fintype.card (Fin 20) := by decide
  have hlp5 : figOrchardNet.leafParent 5 = 11 :=
    ((figOrchardNet.adj_leaf_iff hcard).mp (figOrchard_adj (by decide))).symm
  have hlp4 : figOrchardNet.leafParent 4 = 13 :=
    ((figOrchardNet.adj_leaf_iff hcard).mp (figOrchard_adj (by decide))).symm
  have hret13 : figOrchardNet.IsReticulation 13 := (figOrchardNet.isReticulation_iff).mpr
    ⟨(figOrchard_inDeg 13).symm ▸ by decide, (figOrchard_outDeg 13).symm ▸ by decide⟩
  exact (figOrchardNet.isReticulatedCherry_iff).mpr
    ⟨by decide, hcard, hlp4 ▸ hret13, by rw [hlp5, hlp4]; exact figOrchard_adj (by decide)⟩

/-- Vertices `u = 8`, `v = 10`, and `w = 12` in `figOrchardNet` have identical ancestral vectors
(`orchard2.tex:301`). -/
theorem figOrchardNet_uvw_ancestralVec_eq (x : Fin 6) :
    figOrchardNet.ancestralVec x ⟨8, figOrchardNet_nonleaf_of_lt (by decide)⟩ =
      figOrchardNet.ancestralVec x ⟨10, figOrchardNet_nonleaf_of_lt (by decide)⟩ ∧
    figOrchardNet.ancestralVec x ⟨10, figOrchardNet_nonleaf_of_lt (by decide)⟩ =
      figOrchardNet.ancestralVec x ⟨12, figOrchardNet_nonleaf_of_lt (by decide)⟩ := by
  classical
  rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply,
    PhylogeneticNetwork.ancestralVec_apply]
  have hne8 : (8 : Fin 20) ≠ figOrchardNet.leaf x :=
    fun h ↦ figOrchardNet_nonleaf_of_lt (by decide) ⟨x, h.symm⟩
  have hne10 : (10 : Fin 20) ≠ figOrchardNet.leaf x :=
    fun h ↦ figOrchardNet_nonleaf_of_lt (by decide) ⟨x, h.symm⟩
  have h8 : Finset.univ.filter (fun w : Fin 20 ↦ figOrchardNet.digraph.Adj 8 w) = {10} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change figOrchardAdj 8 w = true ↔ w = 10; fin_cases w <;> decide
  have h10 : Finset.univ.filter (fun w : Fin 20 ↦ figOrchardNet.digraph.Adj 10 w) = {12} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change figOrchardAdj 10 w = true ↔ w = 12; fin_cases w <;> decide
  exact ⟨by rw [pathCount_rec figOrchardNet.acyclic hne8, h8, Finset.sum_singleton],
    by rw [pathCount_rec figOrchardNet.acyclic hne10, h10, Finset.sum_singleton]⟩

private abbrev figX2 : EraseLeaf (Fin 6) 3 := ⟨2, by decide⟩
private abbrev figX4 : EraseLeaf (Fin 6) 3 := ⟨4, by decide⟩
private abbrev figX5 : EraseLeaf (Fin 6) 3 := ⟨5, by decide⟩

private lemma figOrchard_step2_isOrchard {V₂ : Type} [Fintype V₂]
    (N₂ : PhylogeneticNetwork (EraseLeaf (Fin 6) 3) V₂) (φ₂ : Fin 20 → V₂)
    (hcard2 : 1 < Fintype.card V₂)
    (hsurj : ∀ v : V₂, v ∉ Set.range N₂.leaf → ∃ k : Fin 20, k.1 ≤ 10 ∧ φ₂ k = v)
    (h_inj : ∀ {a b : Fin 20}, a.1 ≠ 11 ∧ a.1 ≠ 12 ∧ a.1 ≠ 13 ∧ a.1 ≠ 17 →
      b.1 ≠ 11 ∧ b.1 ≠ 12 ∧ b.1 ≠ 13 ∧ b.1 ≠ 17 → a ≠ b → φ₂ a ≠ φ₂ b)
    (hlp2 : N₂.leafParent figX2 = φ₂ 10) (hlp4 : N₂.leafParent figX4 = φ₂ 9)
    (hret10 : N₂.IsReticulation (φ₂ 10)) (hin10 : N₂.digraph.inDegree (φ₂ 10) = 2)
    (hadj9_10 : N₂.digraph.Adj (φ₂ 9) (φ₂ 10)) (hadj8_10 : N₂.digraph.Adj (φ₂ 8) (φ₂ 10))
    (hadj7_x5 : N₂.digraph.Adj (φ₂ 7) (N₂.leaf figX5))
    (h_leaf : ∀ (y : Fin 6) (hy : y ≠ 3), N₂.leaf ⟨y, hy⟩ = φ₂ ⟨y.1 + 14, by omega⟩)
    (h_tree : ∀ j : Fin 20, j.1 ≤ 8 →
      finInDeg figOrchardAdj j = 1 ∧ finOutDeg figOrchardAdj j = 2 → N₂.IsTreeVertex (φ₂ j))
    (h_adj : ∀ k j : Fin 20, k.1 ≤ 8 → (j.1 ≤ 8 ∨ 14 ≤ j.1) → j ≠ 17 →
      figOrchardAdj k j = true → N₂.digraph.Adj (φ₂ k) (φ₂ j)) : N₂.IsOrchard := by
  classical
  have hr₃ : N₂.IsReticulatedCherry figX4 figX2 := (N₂.isReticulatedCherry_iff).mpr
    ⟨by decide, hcard2, hlp2 ▸ hret10, by rw [hlp4, hlp2]; exact hadj9_10⟩
  let N₃ := cutReticulatedCherry N₂ hr₃
  have hin2_10 : N₂.digraph.inDegree (N₂.leafParent figX2) = 2 := hlp2 ▸ hin10
  let mkV : ∀ (k : Fin 20), k.1 ≤ 8 → CutCherryVerts N₂ figX4 figX2 := fun k hk ↦
    ⟨φ₂ k, hlp4 ▸ @h_inj k 9 (by omega) (by decide) (Fin.ne_of_val_ne (by omega)),
      fun _ ↦ hlp2 ▸ @h_inj k 10 (by omega) (by decide) (Fin.ne_of_val_ne (by omega))⟩
  have h2_other8 : cutCherryOtherParent N₂ hr₃ hin2_10 = φ₂ 8 :=
    (eq_cutCherryOtherParent N₂ hr₃ hin2_10
      (hlp4 ▸ @h_inj 8 9 (by decide) (by decide) (by decide)) (hlp2 ▸ hadj8_10)).symm
  have htc : N₃.IsTreeChild := by
    rw [PhylogeneticNetwork.isTreeChild_iff]; intro v hv_nl
    have hv_nl2 : v.1 ∉ Set.range N₂.leaf := fun ⟨y, hy⟩ ↦
      hv_nl ⟨y, Subtype.ext ((cutReticulatedCherry_leaf_val N₂ hr₃ y).trans hy)⟩
    obtain ⟨k, hk10, hvk⟩ := hsurj v.1 hv_nl2
    have hne9 : k ≠ 9 := fun h ↦ v.2.1 (hvk.symm.trans (h ▸ hlp4.symm))
    have hne10 : k ≠ 10 := fun h ↦ v.2.2 hin2_10 (hvk.symm.trans (h ▸ hlp2.symm))
    have hstep_tree : ∀ (j : Fin 20) (hj : j.1 ≤ 8),
        finInDeg figOrchardAdj j = 1 ∧ finOutDeg figOrchardAdj j = 2 →
        figOrchardAdj k j = true →
        ∃ w, N₃.digraph.Adj v w ∧ (N₃.IsTreeVertex w ∨ w ∈ Set.range N₃.leaf) :=
      fun j hj hj_tree hadj ↦ by
        let w := mkV j hj; have hjt := h_tree j hj hj_tree
        have hwv : w.1 = φ₂ j := rfl
        have hwne : w.1 ≠ N₂.leafParent figX2 := by
          rw [hwv, hlp2]; exact @h_inj j 10 (by omega) (by decide) (Fin.ne_of_val_ne (by omega))
        refine ⟨w, ?_, .inl ?_⟩
        · rw [cutReticulatedCherry_adj_iff N₂ hr₃, hwv, ← hvk]
          exact .inl (h_adj k j (by omega) (.inl hj) (Fin.ne_of_val_ne (by omega)) hadj)
        · rw [PhylogeneticNetwork.isTreeVertex_iff,
            cut_inDeg_ne hr₃ w hwne hjt.notMem_range_leaf, cut_outDeg hr₃ w, hwv]
          exact (N₂.isTreeVertex_iff).mp hjt
    have hstep_leaf : ∀ (y : Fin 6) (hy : y ≠ 3), figOrchardAdj k ⟨y.1 + 14, by omega⟩ = true →
        ∃ w, N₃.digraph.Adj v w ∧ (N₃.IsTreeVertex w ∨ w ∈ Set.range N₃.leaf) :=
      fun y hy hadj ↦ ⟨N₃.leaf ⟨y, hy⟩, by
        rw [cutReticulatedCherry_adj_iff N₂ hr₃]; left
        rw [cutReticulatedCherry_leaf_val N₂ hr₃, h_leaf y hy, ← hvk]
        exact h_adj k ⟨y.1 + 14, by omega⟩ (by omega) (.inr (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega)) hadj, .inr ⟨⟨y, hy⟩, rfl⟩⟩
    rcases k with ⟨kn, hklt⟩
    have hk10' : kn ≤ 10 := hk10
    interval_cases kn
    · exact hstep_tree 1 (by decide) (by decide) rfl
    · exact hstep_tree 2 (by decide) (by decide) rfl
    · exact hstep_leaf 0 (by decide) rfl
    · exact hstep_tree 5 (by decide) (by decide) rfl
    · exact hstep_tree 6 (by decide) (by decide) rfl
    · exact hstep_tree 7 (by decide) (by decide) rfl
    · exact hstep_leaf 1 (by decide) rfl
    · refine ⟨N₃.leaf figX5, ?_, .inr ⟨figX5, rfl⟩⟩
      rw [cutReticulatedCherry_adj_iff N₂ hr₃, cutReticulatedCherry_leaf_val N₂ hr₃, ← hvk]
      exact .inl hadj7_x5
    · refine ⟨N₃.leaf figX2, ?_, .inr ⟨figX2, rfl⟩⟩
      rw [cutReticulatedCherry_adj_iff N₂ hr₃]; right; right
      exact ⟨hin2_10, hvk.symm.trans h2_other8.symm, cutReticulatedCherry_leaf_val N₂ hr₃ figX2⟩
    · exact absurd rfl hne9
    · exact absurd rfl hne10
  exact isOrchard_of_cut_step hr₃ (treeChild_isStackFree_isOrchard N₃ htc).2

private lemma figOrchard_step1_isOrchard {V₁ : Type} [Fintype V₁]
    (N₁ : PhylogeneticNetwork (EraseLeaf (Fin 6) 3) V₁) (φ₁ : Fin 20 → V₁)
    (hcard1 : 1 < Fintype.card V₁)
    (hsurj : ∀ v : V₁, v ∉ Set.range N₁.leaf → ∃ k : Fin 20, k.1 ≤ 13 ∧ k ≠ 12 ∧ φ₁ k = v)
    (h_inj : ∀ {a b : Fin 20}, a.1 ≠ 12 ∧ a.1 ≠ 17 → b.1 ≠ 12 ∧ b.1 ≠ 17 → a ≠ b →
      φ₁ a ≠ φ₁ b)
    (hlp2 : N₁.leafParent figX2 = φ₁ 10) (hlp4 : N₁.leafParent figX4 = φ₁ 13)
    (hlp5 : N₁.leafParent figX5 = φ₁ 11)
    (h_in : ∀ k : Fin 20, k.1 ≤ 13 → k ≠ 12 →
      N₁.digraph.inDegree (φ₁ k) = finInDeg figOrchardAdj k)
    (h_out : ∀ k : Fin 20, k.1 ≤ 13 → k ≠ 12 →
      N₁.digraph.outDegree (φ₁ k) = finOutDeg figOrchardAdj k)
    (h_leaf : ∀ (y : Fin 6) (hy : y ≠ 3), N₁.leaf ⟨y, hy⟩ = φ₁ ⟨y.1 + 14, by omega⟩)
    (h_adj : ∀ k j : Fin 20, k.1 ≤ 13 → k ≠ 12 → j ≠ 12 → j ≠ 17 →
      figOrchardAdj k j = true → N₁.digraph.Adj (φ₁ k) (φ₁ j)) : N₁.IsOrchard := by
  classical
  have hret13 : N₁.IsReticulation (φ₁ 13) := (N₁.isReticulation_iff).mpr
    ⟨(h_in 13 (by decide) (by decide)).symm ▸ by decide,
     (h_out 13 (by decide) (by decide)).symm ▸ by decide⟩
  have hr₂ : N₁.IsReticulatedCherry figX5 figX4 := (N₁.isReticulatedCherry_iff).mpr
    ⟨by decide, hcard1, hlp4 ▸ hret13, by
      rw [hlp5, hlp4]
      exact h_adj 11 13 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  let N₂ := cutReticulatedCherry N₁ hr₂
  have hin13 : N₁.digraph.inDegree (N₁.leafParent figX4) = 2 := by
    rw [hlp4, h_in 13 (by decide) (by decide)]; decide
  let φ₂ : Fin 20 → CutCherryVerts N₁ figX5 figX4 := fun k ↦
    if hk : k.1 ≠ 11 ∧ k.1 ≠ 12 ∧ k.1 ≠ 13 ∧ k.1 ≠ 17 then
      ⟨φ₁ k, hlp5 ▸ @h_inj k 11 ⟨hk.2.1, hk.2.2.2⟩ (by decide) (Fin.ne_of_val_ne hk.1),
        fun _ ↦ hlp4 ▸ @h_inj k 13 ⟨hk.2.1, hk.2.2.2⟩ (by decide) (Fin.ne_of_val_ne hk.2.2.1)⟩
    else N₂.root
  have hφ₂ : ∀ {k : Fin 20}, k.1 ≠ 11 ∧ k.1 ≠ 12 ∧ k.1 ≠ 13 ∧ k.1 ≠ 17 →
      (φ₂ k).1 = φ₁ k := fun hk ↦ by dsimp only [φ₂]; rw [dite_eq_left hk]
  have hnl1 : ∀ k : Fin 20, k.1 ≤ 10 → φ₁ k ∉ Set.range N₁.leaf := fun k hk ⟨⟨y, hy⟩, hy_eq⟩ ↦
    @h_inj k ⟨y.1 + 14, by omega⟩ (by omega)
      ⟨by dsimp; omega, fun h ↦ hy (Fin.ext (by dsimp at h; omega))⟩
      (Fin.ne_of_val_ne (by dsimp; omega)) (hy_eq.symm.trans (h_leaf y hy))
  have h2_lp2 : N₂.leafParent figX2 = φ₂ 10 := Subtype.ext (by
    rw [cutReticulatedCherry_leafParent_ne_val N₁ hr₂ (by decide) (fun _ ↦ by decide),
      hφ₂ (by decide), hlp2])
  have h2_lp4 : N₂.leafParent figX4 = φ₂ 9 := Subtype.ext (by
    rw [cutReticulatedCherry_leafParent_b_typeI_val N₁ hr₂ hin13, hφ₂ (by decide)]
    exact (eq_cutCherryOtherParent N₁ hr₂ hin13
      (hlp5 ▸ @h_inj 9 11 (by decide) (by decide) (by decide))
      (hlp4 ▸ h_adj 9 13 (by decide) (by decide) (by decide) (by decide) (by decide))).symm)
  have h2_ret10 : N₂.IsReticulation (φ₂ 10) := by
    rw [cut_isRet_iff hr₂, hφ₂ (by decide), N₁.isReticulation_iff]
    exact ⟨(h_in 10 (by decide) (by decide)).symm ▸ by decide,
      (h_out 10 (by decide) (by decide)).symm ▸ by decide⟩
  have h2_in10 : N₂.digraph.inDegree (φ₂ 10) = 2 := by
    rw [cut_inDeg_ne hr₂ (φ₂ 10)
        (by rw [hφ₂ (by decide), hlp4]; exact @h_inj 10 13 (by decide) (by decide) (by decide))
        (by rw [hφ₂ (by decide)]; exact hnl1 10 (by decide)),
      hφ₂ (by decide), h_in 10 (by decide) (by decide)]; decide
  have h2_adj7 : N₂.digraph.Adj (φ₂ 7) (N₂.leaf figX5) := by
    rw [cutReticulatedCherry_adj_iff N₁ hr₂]; right; left
    refine ⟨?_, cutReticulatedCherry_leaf_val N₁ hr₂ figX5⟩
    have hin11 : N₁.digraph.inDegree (N₁.leafParent figX5) = 1 := by
      rw [hlp5, h_in 11 (by decide) (by decide)]; decide
    rw [hφ₂ (by decide)]
    exact N₁.eq_parent_of_adj hin11
      (hlp5 ▸ h_adj 7 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine isOrchard_of_cut_step hr₂ (figOrchard_step2_isOrchard N₂ φ₂
    (cutReticulatedCherry_card_gt_one N₁ hr₂)
    (fun v hv_nl ↦ ?_) (fun ha hb hab heq ↦ ?_)
    h2_lp2 h2_lp4 h2_ret10 h2_in10 ?_ ?_ h2_adj7 (fun y hy ↦ ?_) (fun j hj hj_t ↦ ?_)
    (fun k j hk hj hj17 hadj ↦ ?_))
  · have hv_nl1 : v.1 ∉ Set.range N₁.leaf := fun ⟨y, hy⟩ ↦
      hv_nl ⟨y, Subtype.ext ((cutReticulatedCherry_leaf_val N₁ hr₂ y).trans hy)⟩
    obtain ⟨k, hk13, hk12, hvk⟩ := hsurj v.1 hv_nl1
    have hk11 : k.1 ≠ 11 := fun h ↦
      v.2.1 (hvk.symm.trans (congrArg φ₁ (Fin.ext h) |>.trans hlp5.symm))
    have hk13' : k.1 ≠ 13 := fun h ↦
      v.2.2 hin13 (hvk.symm.trans (congrArg φ₁ (Fin.ext h) |>.trans hlp4.symm))
    exact ⟨k, by omega, Subtype.ext
      ((hφ₂ ⟨hk11, fun h ↦ hk12 (Fin.ext h), hk13', by omega⟩).trans hvk)⟩
  · exact @h_inj _ _ ⟨ha.2.1, ha.2.2.2⟩ ⟨hb.2.1, hb.2.2.2⟩ hab
      ((hφ₂ ha).symm.trans ((congrArg Subtype.val heq).trans (hφ₂ hb)))
  · rw [cutReticulatedCherry_adj_iff N₁ hr₂, hφ₂ (by decide), hφ₂ (by decide)]
    exact .inl (h_adj 9 10 (by decide) (by decide) (by decide) (by decide) (by decide))
  · rw [cutReticulatedCherry_adj_iff N₁ hr₂, hφ₂ (by decide), hφ₂ (by decide)]
    exact .inl (h_adj 8 10 (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hm : (⟨y.1 + 14, by omega⟩ : Fin 20).1 ≠ 11 ∧ (⟨y.1 + 14, by omega⟩ : Fin 20).1 ≠ 12 ∧
        (⟨y.1 + 14, by omega⟩ : Fin 20).1 ≠ 13 ∧ (⟨y.1 + 14, by omega⟩ : Fin 20).1 ≠ 17 :=
      ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega,
        fun h ↦ hy (Fin.ext (by dsimp at h; omega))⟩
    exact Subtype.ext ((cutReticulatedCherry_leaf_val N₁ hr₂ ⟨y, hy⟩).trans
      ((h_leaf y hy).trans (hφ₂ hm).symm))
  · have hjne : (φ₂ j).1 ≠ N₁.leafParent figX4 := by
      rw [hφ₂ (by omega), hlp4]
      exact @h_inj j 13 (by omega) (by decide) (Fin.ne_of_val_ne (by omega))
    rw [PhylogeneticNetwork.isTreeVertex_iff,
      cut_inDeg_ne hr₂ (φ₂ j) hjne (by rw [hφ₂ (by omega)]; exact hnl1 j (by omega)),
      cut_outDeg hr₂ (φ₂ j), hφ₂ (by omega)]
    exact ⟨(h_in j (by omega) (Fin.ne_of_val_ne (by omega))).trans hj_t.1,
      (h_out j (by omega) (Fin.ne_of_val_ne (by omega))).trans hj_t.2⟩
  · have hj17' : j.1 ≠ 17 := fun h ↦ hj17 (Fin.ext h)
    have hj' : j.1 ≠ 11 ∧ j.1 ≠ 12 ∧ j.1 ≠ 13 ∧ j.1 ≠ 17 := by
      rcases hj with hj | hj <;> exact ⟨by omega, by omega, by omega, hj17'⟩
    rw [cutReticulatedCherry_adj_iff N₁ hr₂, hφ₂ (by omega), hφ₂ hj']
    exact .inl (h_adj k j (by omega) (Fin.ne_of_val_ne (by omega))
      (Fin.ne_of_val_ne hj'.2.1) hj17 hadj)

private lemma figOrchard_isOrchard_aux {V : Type} [Fintype V]
    (N₀ : PhylogeneticNetwork (Fin 6) V) (φ : NetworkIso figOrchardNet N₀) :
    N₀.IsOrchard := by
  classical
  have hcard0 : 1 < Fintype.card V := by rw [← φ.card_eq]; decide
  have h_adj : ∀ u v : Fin 20, figOrchardAdj u v = true →
      N₀.digraph.Adj (φ.toIso u) (φ.toIso v) := fun u v h ↦
    φ.toIso.map_rel_iff.mpr (figOrchard_adj h)
  have h_in : ∀ v : Fin 20, N₀.digraph.inDegree (φ.toIso v) = finInDeg figOrchardAdj v :=
    fun v ↦ (φ.inDegree_eq v).trans (figOrchard_inDeg v)
  have h_out : ∀ u : Fin 20, N₀.digraph.outDegree (φ.toIso u) = finOutDeg figOrchardAdj u :=
    fun u ↦ (φ.outDegree_eq u).trans (figOrchard_outDeg u)
  have h_leaf : ∀ x : Fin 6, N₀.leaf x = φ.toIso ⟨x.1 + 14, by omega⟩ := fun x ↦
    (φ.leaf_eq x).symm.trans (congrArg φ.toIso (figOrchard_leaf_val x))
  have h_lp : ∀ (x : Fin 6) (u k : Fin 20), k.1 = x.1 + 14 → figOrchardAdj u k = true →
      N₀.leafParent x = φ.toIso u := fun x u k hk h ↦
    ((N₀.adj_leaf_iff hcard0).mp (by
      have hle : N₀.leaf x = φ.toIso k :=
        (φ.leaf_eq x).symm.trans (congrArg φ.toIso (Fin.ext hk.symm))
      rw [hle]; exact h_adj u k h)).symm
  have hne_iso : ∀ {a b : Fin 20}, a ≠ b → φ.toIso a ≠ φ.toIso b :=
    fun h heq ↦ h (φ.toIso.injective heq)
  have hlp2 : N₀.leafParent 2 = φ.toIso 12 := h_lp 2 12 16 rfl (by decide)
  have hlp3 : N₀.leafParent 3 = φ.toIso 12 := h_lp 3 12 17 rfl (by decide)
  have hlp4 : N₀.leafParent 4 = φ.toIso 13 := h_lp 4 13 18 rfl (by decide)
  have hlp5 : N₀.leafParent 5 = φ.toIso 11 := h_lp 5 11 19 rfl (by decide)
  have hc₁ : N₀.IsCherry 2 3 := (N₀.isCherry_iff).mpr ⟨by decide, hcard0, hlp2.trans hlp3.symm⟩
  let N₁ := reduceCherry N₀ hc₁
  have hpa_nroot : N₀.leafParent 2 ≠ N₀.root := by
    rw [hlp2]; exact fun h ↦ hne_iso (by decide) (h.trans φ.root_eq.symm)
  have hcard1 : 1 < Fintype.card (ReduceCherryVerts N₀ 3) :=
    (reduceCherry_one_lt_card_iff hc₁).mpr hpa_nroot
  let φ₁ : Fin 20 → ReduceCherryVerts N₀ 3 := fun k ↦
    if hk : k.1 ≠ 12 ∧ k.1 ≠ 17 then ⟨φ.toIso k,
      ⟨fun h ↦ hne_iso (Fin.ne_of_val_ne hk.2) (h.trans (h_leaf 3)),
       fun h ↦ hne_iso (Fin.ne_of_val_ne hk.1) (h.trans hlp3)⟩⟩
    else N₁.root
  have hφ₁ : ∀ {k : Fin 20}, k.1 ≠ 12 ∧ k.1 ≠ 17 → (φ₁ k).1 = φ.toIso k := fun hk ↦ by
    dsimp only [φ₁]; rw [dite_eq_left hk]
  have hnl0 : ∀ k : Fin 20, k.1 ≤ 13 → φ.toIso k ∉ Set.range N₀.leaf := fun k hk ⟨y, hy⟩ ↦
    hne_iso (Fin.ne_of_val_ne (by dsimp; omega)) (hy.symm.trans (h_leaf y))
  have h1_lp2 : N₁.leafParent figX2 = φ₁ 10 := Subtype.ext (by
    rw [reduceCherry_leafParent_a_val N₀ hc₁ hpa_nroot hcard1, hφ₁ (by decide), hlp2]
    exact (N₀.eq_parent_of_adj ((h_in 12).trans (by decide)) (h_adj 10 12 (by decide))).symm)
  have h1_lp4 : N₁.leafParent figX4 = φ₁ 13 := Subtype.ext (by
    rw [reduceCherry_leafParent_ne_val N₀ hc₁ (by decide) hcard1, hφ₁ (by decide), hlp4])
  have h1_lp5 : N₁.leafParent figX5 = φ₁ 11 := Subtype.ext (by
    rw [reduceCherry_leafParent_ne_val N₀ hc₁ (by decide) hcard1, hφ₁ (by decide), hlp5])
  refine isOrchard_of_cherry_step hc₁ (figOrchard_step1_isOrchard N₁ φ₁ hcard1
    (fun v hv_nl ↦ ?_) (fun ha hb hab heq ↦ ?_)
    h1_lp2 h1_lp4 h1_lp5 (fun k hk hk12 ↦ ?_) (fun k hk hk12 ↦ ?_) (fun y hy ↦ ?_)
    (fun k j hk hk12 hj12 hj17 hadj ↦ ?_))
  · have hv_nl0 : v.1 ∉ Set.range N₀.leaf := fun ⟨y, hy⟩ ↦ by
      have hy3 : y ≠ 3 := fun h ↦ v.2.1 (hy.symm.trans (congrArg N₀.leaf h))
      exact hv_nl ⟨⟨y, hy3⟩, Subtype.ext ((reduceCherry_leaf_val N₀ hc₁ ⟨y, hy3⟩).trans hy)⟩
    let k := φ.toIso.symm v.1
    have hvk : v.1 = φ.toIso k := (φ.toIso.apply_symm_apply v.1).symm
    have hk12 : k ≠ 12 := fun h ↦ v.2.2 (hvk.trans (h ▸ hlp3.symm))
    have hk17 : k ≠ 17 := fun h ↦ v.2.1 (hvk.trans (h ▸ (h_leaf 3).symm))
    have hk14 : k.1 ≤ 13 := by
      by_contra hge
      exact hv_nl0 ⟨⟨k.1 - 14, by omega⟩, by
        rw [h_leaf, hvk]; congr 1; exact Fin.ext (by dsimp; omega)⟩
    exact ⟨k, hk14, hk12, Subtype.ext
      ((hφ₁ ⟨fun h ↦ hk12 (Fin.ext h), fun h ↦ hk17 (Fin.ext h)⟩).trans hvk.symm)⟩
  · exact hne_iso hab ((hφ₁ ha).symm.trans ((congrArg Subtype.val heq).trans (hφ₁ hb)))
  · have hk' : k.1 ≠ 12 ∧ k.1 ≠ 17 := ⟨fun h ↦ hk12 (Fin.ext h), by omega⟩
    rw [rc_inDeg_nonleaf hc₁ (φ₁ k) (by rw [hφ₁ hk']; exact hnl0 k hk), hφ₁ hk', h_in k]
  · have hk' : k.1 ≠ 12 ∧ k.1 ≠ 17 := ⟨fun h ↦ hk12 (Fin.ext h), by omega⟩
    rw [rc_outDeg hc₁ (φ₁ k), hφ₁ hk', h_out k]
  · have hm : (⟨y.1 + 14, by omega⟩ : Fin 20).1 ≠ 12 ∧
        (⟨y.1 + 14, by omega⟩ : Fin 20).1 ≠ 17 :=
      ⟨by dsimp; omega, fun h ↦ hy (Fin.ext (by dsimp at h; omega))⟩
    exact Subtype.ext ((reduceCherry_leaf_val N₀ hc₁ ⟨y, hy⟩).trans
      ((h_leaf y).trans (hφ₁ hm).symm))
  · have hk' : k.1 ≠ 12 ∧ k.1 ≠ 17 := ⟨fun h ↦ hk12 (Fin.ext h), by omega⟩
    have hj' : j.1 ≠ 12 ∧ j.1 ≠ 17 := ⟨fun h ↦ hj12 (Fin.ext h), fun h ↦ hj17 (Fin.ext h)⟩
    rw [reduceCherry_adj_iff N₀ hc₁, hφ₁ hk', hφ₁ hj']; exact .inl (h_adj k j hadj)

/-- `figOrchardNet` is orchard (`orchard2.tex:139`). -/
theorem figOrchardNet_isOrchard : figOrchardNet.IsOrchard :=
  figOrchard_isOrchard_aux figOrchardNet (NetworkIsoAlong.refl _)

end FigOrchardExample

end

end Papers.arxiv_2012_00109
