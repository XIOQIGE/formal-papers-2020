module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part1_System

/-!
# Auxiliary Size, Derivation, and Graph-Decomposition Lemmas for Splitting

Supporting lemmas for Section 6 and Appendix A of Acclavio, Horne, and Straßburger (2022),
*An Analytic Propositional Proof System on Graphs*: strict size monotonicity of `GS` steps,
context-plugging and composition derivation helpers, and modular/connected-component graph
decompositions used in the splitting and context reduction proofs. All results are proved under
standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### 1. Graph size ordering and `GS` monotonicity -/

/-- Non-strict lexicographic size comparison `|G| ≤ |H|` on finite graphs. -/
@[expose] public def GraphSizeLE (G H : Graph) : Prop :=
  G.card < H.card ∨ (G.card = H.card ∧ G.complEdgeCount ≤ H.complEdgeCount)

public theorem GraphSizeLE_def (G H : Graph) :
    GraphSizeLE G H =
      (G.card < H.card ∨ (G.card = H.card ∧ G.complEdgeCount ≤ H.complEdgeCount)) := rfl

@[simp] public theorem graphSizeLE_iff (G H : Graph) :
    GraphSizeLE G H ↔
      G.card < H.card ∨ (G.card = H.card ∧ G.complEdgeCount ≤ H.complEdgeCount) := Iff.rfl

public theorem graphSizeLE_refl (G : Graph) : GraphSizeLE G G :=
  Or.inr ⟨rfl, le_rfl⟩

public theorem GraphSizeLT.le {G H : Graph} (h : GraphSizeLT G H) : GraphSizeLE G H := by
  rw [graphSizeLT_iff] at h
  rw [graphSizeLE_iff]
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_of_lt h2⟩

public theorem GraphSizeLE.card_le {G H : Graph} (h : GraphSizeLE G H) : G.card ≤ H.card := by
  rcases h with h1 | ⟨h1, _⟩
  · exact le_of_lt h1
  · exact le_of_eq h1

public theorem GraphSizeLT.trans {A B C : Graph} (h1 : GraphSizeLT A B) (h2 : GraphSizeLT B C) :
    GraphSizeLT A C := by
  rw [graphSizeLT_iff] at h1 h2 ⊢
  rcases h1 with h1 | ⟨hc1, he1⟩ <;> rcases h2 with h2 | ⟨hc2, he2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (hc2 ▸ h1)
  · exact Or.inl (hc1.symm ▸ h2)
  · exact Or.inr ⟨hc1.trans hc2, lt_trans he1 he2⟩

public theorem GraphSizeLE.trans {A B C : Graph} (h1 : GraphSizeLE A B) (h2 : GraphSizeLE B C) :
    GraphSizeLE A C := by
  rw [graphSizeLE_iff] at h1 h2 ⊢
  rcases h1 with h1 | ⟨hc1, he1⟩ <;> rcases h2 with h2 | ⟨hc2, he2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (hc2 ▸ h1)
  · exact Or.inl (hc1.symm ▸ h2)
  · exact Or.inr ⟨hc1.trans hc2, le_trans he1 he2⟩

public theorem GraphSizeLE.trans_lt {A B C : Graph} (h1 : GraphSizeLE A B) (h2 : GraphSizeLT B C) :
    GraphSizeLT A C := by
  rw [graphSizeLE_iff] at h1
  rw [graphSizeLT_iff] at h2 ⊢
  rcases h1 with h1 | ⟨hc1, he1⟩ <;> rcases h2 with h2 | ⟨hc2, he2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (hc2 ▸ h1)
  · exact Or.inl (hc1.symm ▸ h2)
  · exact Or.inr ⟨hc1.trans hc2, lt_of_le_of_lt he1 he2⟩

public theorem GraphSizeLT.trans_le {A B C : Graph} (h1 : GraphSizeLT A B) (h2 : GraphSizeLE B C) :
    GraphSizeLT A C := by
  rw [graphSizeLT_iff] at h1 ⊢
  rw [graphSizeLE_iff] at h2
  rcases h1 with h1 | ⟨hc1, he1⟩ <;> rcases h2 with h2 | ⟨hc2, he2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (hc2 ▸ h1)
  · exact Or.inl (hc1.symm ▸ h2)
  · exact Or.inr ⟨hc1.trans hc2, lt_of_lt_of_le he1 he2⟩

public theorem graphSize_eq_of_equiv {G H : Graph} (h : GraphEquiv G H) :
    graphSize G = graphSize H := by
  rcases h with ⟨e⟩
  rw [graphSize_def, graphSize_def]
  exact Prod.ext e.card_eq (SimpleGraph.FinVertexLabeledGraph.complEdgeCount_eq_of_iso e)

public theorem graphSizeLE_of_equiv {G H : Graph} (h : GraphEquiv G H) : GraphSizeLE G H := by
  have hs := graphSize_eq_of_equiv h
  rw [graphSize_def, graphSize_def, Prod.mk.injEq] at hs
  exact Or.inr ⟨hs.1, le_of_eq hs.2⟩

public theorem graphSizeLT_of_card_lt {G H : Graph} (h : G.card < H.card) : GraphSizeLT G H :=
  (graphSizeLT_iff G H).mpr (Or.inl h)

public theorem graphSizeLE_plug_right (C : Graph) (R : Set (Fin C.card)) (M : Graph) :
    GraphSizeLE M (contextPlug C R M) := by
  by_cases hC : C.card = 0
  · have eC : GraphIso C unitGraph := isoEmptyOfCardZero hC
    have e : GraphIso (contextPlug C R M) M :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eC
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl M) (R' := ∅)
        (fun v ↦ Fin.elim0 (finCongr hC v))).trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph M).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar M))
    exact graphSizeLE_of_equiv ⟨e.symm⟩
  · have hlt : M.card < (contextPlug C R M).card := by
      have hCpos : 0 < C.card := Nat.pos_of_ne_zero hC
      change M.card < C.card + M.card
      omega
    exact Or.inl hlt

private theorem complEdgeCount_lt_of_edge_strict_drop {A B : Graph} (eqv : Fin A.card ≃ Fin B.card)
    (hmono : ∀ u v : Fin A.card, B.graph.Adj (eqv u) (eqv v) → A.graph.Adj u v)
    (hstrict : ∃ u v : Fin A.card, A.graph.Adj u v ∧ ¬ B.graph.Adj (eqv u) (eqv v)) :
    A.complEdgeCount < B.complEdgeCount := by
  let B' : Graph := ⟨A.card, ⟨B.graph.comap eqv, fun u ↦ B.label (eqv u)⟩⟩
  have eB : GraphIso B' B :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv (fun {_ _} ↦ Iff.rfl) (fun _ ↦ rfl)
  have hB' : B'.complEdgeCount = B.complEdgeCount :=
    SimpleGraph.FinVertexLabeledGraph.complEdgeCount_eq_of_iso eB
  have hle : B'.toLabeledGraph.graph ≤ A.toLabeledGraph.graph := fun u v h ↦ hmono u v h
  have hne : B'.toLabeledGraph.graph ≠ A.toLabeledGraph.graph := by
    intro heq
    rcases hstrict with ⟨u, v, huv, hnot⟩
    have : B'.toLabeledGraph.graph.Adj u v := heq.symm ▸ huv
    exact hnot this
  have hlt : B'.toLabeledGraph.graph < A.toLabeledGraph.graph := lt_of_le_of_ne hle hne
  have hcmp := SimpleGraph.FinVertexLabeledGraph.complEdgeCount_lt_of_graph_lt
    (g₁ := B'.toLabeledGraph) (g₂ := A.toLabeledGraph) hlt
  rw [← hB']
  exact hcmp

private theorem plug_complEdgeCount_lt_of_edge_strict_drop (C : Graph) (R : Set (Fin C.card))
    {A B : Graph} (eqv : Fin A.card ≃ Fin B.card)
    (hmono : ∀ u v : Fin A.card, B.graph.Adj (eqv u) (eqv v) → A.graph.Adj u v)
    (hstrict : ∃ u v : Fin A.card, A.graph.Adj u v ∧ ¬ B.graph.Adj (eqv u) (eqv v)) :
    (contextPlug C R A).complEdgeCount < (contextPlug C R B).complEdgeCount := by
  let ePA := SimpleGraph.FinVertexLabeledGraph.plugIso C R A
  let ePB := SimpleGraph.FinVertexLabeledGraph.plugIso C R B
  let eqvPlug : Fin (contextPlug C R A).card ≃ Fin (contextPlug C R B).card :=
    ePA.toSimpleGraphIso.toEquiv.trans
      ((Equiv.sumCongr (Equiv.refl _) eqv).trans ePB.toSimpleGraphIso.toEquiv.symm)
  have hAadj : ∀ u v : Fin (contextPlug C R A).card,
      (contextPlug C R A).graph.Adj u v ↔
        (C.toLabeledGraph.plug R A.toLabeledGraph).graph.Adj (ePA u) (ePA v) := fun u v ↦
    (ePA.map_adj_iff (u := u) (v := v)).symm
  have hBadj : ∀ u v : Fin (contextPlug C R A).card,
      (contextPlug C R B).graph.Adj (eqvPlug u) (eqvPlug v) ↔
        (C.toLabeledGraph.plug R B.toLabeledGraph).graph.Adj
          (Equiv.sumCongr (Equiv.refl _) eqv (ePA u))
          (Equiv.sumCongr (Equiv.refl _) eqv (ePA v)) := by
    intro u v
    have h1 := (ePB.map_adj_iff (u := eqvPlug u) (v := eqvPlug v)).symm
    have h2 : ∀ z : Fin (contextPlug C R A).card,
        ePB (eqvPlug z) = Equiv.sumCongr (Equiv.refl _) eqv (ePA z) := fun z ↦
      ePB.toSimpleGraphIso.apply_symm_apply _
    rw [h2 u, h2 v] at h1
    exact h1
  refine complEdgeCount_lt_of_edge_strict_drop eqvPlug ?_ ?_
  · intro u v huv
    rw [hAadj]
    rw [hBadj] at huv
    rcases hu : ePA u with x | x <;> rcases hv : ePA v with y | y
    · rw [hu, hv] at huv
      simpa [SimpleGraph.LabeledGraph.plug_adj_inl_inl] using huv
    · rw [hu, hv] at huv
      simpa [SimpleGraph.LabeledGraph.plug_adj_inl_inr] using huv
    · rw [hu, hv] at huv
      simpa [SimpleGraph.LabeledGraph.plug_adj_inr_inl] using huv
    · rw [hu, hv] at huv
      simp only [Equiv.sumCongr_apply, Sum.map_inr,
        SimpleGraph.LabeledGraph.plug_adj_inr_inr] at huv ⊢
      exact hmono x y huv
  · rcases hstrict with ⟨x, y, hxy, hnot⟩
    let u := ePA.symm (.inr x)
    let v := ePA.symm (.inr y)
    refine ⟨u, v, ?_, ?_⟩
    · rw [hAadj]
      have hu' : ePA u = .inr x := ePA.apply_symm_apply (.inr x)
      have hv' : ePA v = .inr y := ePA.apply_symm_apply (.inr y)
      rw [hu', hv', SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      exact hxy
    · rw [hBadj]
      have hu' : ePA u = .inr x := ePA.apply_symm_apply (.inr x)
      have hv' : ePA v = .inr y := ePA.apply_symm_apply (.inr y)
      rw [hu', hv']
      simpa [SimpleGraph.LabeledGraph.plug_adj_inr_inr] using hnot

/-- Every sequential step in `GS` strictly increases the lexicographic graph size (`obs:size`). -/
public theorem seqStep_graphSizeLT_GS {H' H : Graph} (hs : SeqStep GS H' H) :
    GraphSizeLT H' H := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, hH'A, hHB⟩
  have h1 : GraphSizeLE H' (contextPlug C R A) := graphSizeLE_of_equiv hH'A
  have h2 : GraphSizeLE (contextPlug C R B) H := graphSizeLE_of_equiv (def_equiv_symm hHB)
  suffices hmid : GraphSizeLT (contextPlug C R A) (contextPlug C R B) from
    (h1.trans_lt hmid).trans_le h2
  simp only [GS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
    apply graphSizeLT_of_card_lt
    simp [SimpleGraph.FinVertexLabeledGraph.plug_card,
      SimpleGraph.FinVertexLabeledGraph.par_card,
      SimpleGraph.FinVertexLabeledGraph.single_card,
      SimpleGraph.FinVertexLabeledGraph.empty_card]
  · rcases ssdr_iff.mp hab with ⟨B0, S, A0, ⟨s, hsS⟩, hA0, rfl, rfl⟩
    have hcard : (contextPlug C R (contextPlug B0 S A0)).card =
        (contextPlug C R (parGraph B0 A0)).card := by
      simp [SimpleGraph.FinVertexLabeledGraph.plug_card,
        SimpleGraph.FinVertexLabeledGraph.par_card]
    refine SimpleGraph.FinVertexLabeledGraph.lexLT_of_card_eq_of_complEdgeCount_lt hcard ?_
    let ePl := SimpleGraph.FinVertexLabeledGraph.plugIso B0 S A0
    let ePa := SimpleGraph.FinVertexLabeledGraph.parIso B0 A0
    let eqv : Fin (contextPlug B0 S A0).card ≃ Fin (parGraph B0 A0).card :=
      ePl.toSimpleGraphIso.toEquiv.trans ePa.toSimpleGraphIso.toEquiv.symm
    have hPaEqv : ∀ z : Fin (contextPlug B0 S A0).card, ePa (eqv z) = ePl z := fun z ↦
      ePa.toSimpleGraphIso.apply_symm_apply _
    refine plug_complEdgeCount_lt_of_edge_strict_drop C R eqv ?_ ?_
    · intro u v huv
      have hB : (B0.toLabeledGraph.par A0.toLabeledGraph).graph.Adj (ePl u) (ePl v) := by
        have hp := (ePa.map_adj_iff (u := eqv u) (v := eqv v)).mpr huv
        rw [hPaEqv u, hPaEqv v] at hp
        exact hp
      have hA : (contextPlug B0 S A0).graph.Adj u v ↔
          (B0.toLabeledGraph.plug S A0.toLabeledGraph).graph.Adj (ePl u) (ePl v) :=
        (ePl.map_adj_iff).symm
      rw [hA]
      rcases hu : ePl u with x | x <;> rcases hv : ePl v with y | y
      · rw [hu, hv] at hB
        simpa [SimpleGraph.LabeledGraph.plug_adj_inl_inl] using hB
      · rw [hu, hv] at hB; simp [SimpleGraph.LabeledGraph.par_graph] at hB
      · rw [hu, hv] at hB; simp [SimpleGraph.LabeledGraph.par_graph] at hB
      · rw [hu, hv] at hB
        simpa [SimpleGraph.LabeledGraph.plug_adj_inr_inr] using hB
    · let u := ePl.symm (.inl s)
      let v := ePl.symm (.inr ⟨0, hA0⟩)
      refine ⟨u, v, ?_, ?_⟩
      · have hA := (ePl.map_adj_iff (u := u) (v := v)).symm
        rw [hA]
        have hu' : ePl u = .inl s := ePl.apply_symm_apply (.inl s)
        have hv' : ePl v = .inr ⟨0, hA0⟩ := ePl.apply_symm_apply (.inr ⟨0, hA0⟩)
        rw [hu', hv', SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        exact hsS
      · intro huv
        have hp := (ePa.map_adj_iff (u := eqv u) (v := eqv v)).mpr huv
        have hu' : ePl u = .inl s := ePl.apply_symm_apply (.inl s)
        have hv' : ePl v = .inr ⟨0, hA0⟩ := ePl.apply_symm_apply (.inr ⟨0, hA0⟩)
        rw [hPaEqv u, hPaEqv v, hu', hv'] at hp
        simp [SimpleGraph.LabeledGraph.par_graph] at hp
  · rcases pdr_iff.mp hab with ⟨n, P, M, N, hn, hP, hM, rfl, rfl⟩
    have hcard : (contextPlug C R (bigTensGraph (fun i ↦ parGraph (M i) (N i)))).card =
        (contextPlug C R (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N))).card := by
      simp [SimpleGraph.FinVertexLabeledGraph.plug_card, LinearLogic.graphBigTens_card,
        SimpleGraph.FinVertexLabeledGraph.par_card, SimpleGraph.FinVertexLabeledGraph.compose_card,
        Finset.sum_add_distrib]
    refine SimpleGraph.FinVertexLabeledGraph.lexLT_of_card_eq_of_complEdgeCount_lt hcard ?_
    let ePrem := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin n))
      (fun i ↦ parGraph (M i) (N i))
    let ePar := SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Pᶜ M)
      (skeletonCompose P N)
    let eM := SimpleGraph.FinVertexLabeledGraph.composeIso Pᶜ M
    let eN := SimpleGraph.FinVertexLabeledGraph.composeIso P N
    let eqvMid : ((i : Fin n) × Fin (parGraph (M i) (N i)).card) ≃
        (((i : Fin n) × Fin (M i).card) ⊕ ((i : Fin n) × Fin (N i).card)) :=
      { toFun := fun ⟨i, x⟩ ↦
          match SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i) x with
          | .inl u => .inl ⟨i, u⟩
          | .inr v => .inr ⟨i, v⟩
        invFun := fun
          | .inl ⟨i, u⟩ => ⟨i, (SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)).symm (.inl u)⟩
          | .inr ⟨i, v⟩ => ⟨i, (SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)).symm (.inr v)⟩
        left_inv := fun ⟨i, x⟩ ↦ by
          dsimp only
          cases h : SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i) x
          · dsimp only
            rw [← h, (SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)).symm_apply_apply]
          · dsimp only
            rw [← h, (SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)).symm_apply_apply]
        right_inv := fun x ↦ by
          rcases x with ⟨i, u⟩ | ⟨i, v⟩
          · dsimp only
            rw [(SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)).apply_symm_apply]
          · dsimp only
            rw [(SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)).apply_symm_apply] }
    let eqv : Fin (bigTensGraph (fun i ↦ parGraph (M i) (N i))).card ≃
        Fin (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N)).card :=
      ePrem.toSimpleGraphIso.toEquiv.trans (eqvMid.trans
        ((Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm).trans
          ePar.toSimpleGraphIso.toEquiv.symm))
    have hParEqv : ∀ z, ePar (eqv z) =
        Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
          (eqvMid (ePrem z)) := fun z ↦ ePar.toSimpleGraphIso.apply_symm_apply _
    refine plug_complEdgeCount_lt_of_edge_strict_drop C R eqv ?_ ?_
    · intro u v huv
      have hp := (ePar.map_adj_iff (u := eqv u) (v := eqv v)).mpr huv
      rw [hParEqv u, hParEqv v] at hp
      have hA : (bigTensGraph (fun i ↦ parGraph (M i) (N i))).graph.Adj u v ↔
          (SimpleGraph.LabeledGraph.compose (⊤ : SimpleGraph (Fin n))
            (fun i ↦ (parGraph (M i) (N i)).toLabeledGraph)).graph.Adj (ePrem u) (ePrem v) :=
        (ePrem.map_adj_iff (u := u) (v := v)).symm
      rw [hA]
      rcases hu : ePrem u with ⟨i, x⟩
      rcases hv : ePrem v with ⟨j, y⟩
      rw [hu, hv] at hp
      rcases hx : SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i) x with x' | x' <;>
        rcases hy : SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j) y with y' | y'
      · have hp1 : (skeletonCompose Pᶜ M).graph.Adj (eM.symm ⟨i, x'⟩) (eM.symm ⟨j, y'⟩) := by
          change ((skeletonCompose Pᶜ M).toLabeledGraph.par
            (skeletonCompose P N).toLabeledGraph).graph.Adj
              (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
                (match SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i) x with
                 | .inl a => .inl ⟨i, a⟩ | .inr b => .inr ⟨i, b⟩))
              (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
                (match SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j) y with
                 | .inl a => .inl ⟨j, a⟩ | .inr b => .inr ⟨j, b⟩)) at hp
          rw [hx, hy] at hp
          exact hp
        have hm := (eM.symm.map_adj_iff (u := ⟨i, x'⟩) (v := ⟨j, y'⟩)).mp hp1
        rcases eq_or_ne i j with rfl | hij
        · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same] at hm ⊢
          have hx' := ((SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)).map_adj_iff
            (u := x) (v := y)).symm
          rw [hx', hx, hy]
          simpa [SimpleGraph.LabeledGraph.par_graph] using hm
        · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij]
          exact hij
      · change ((skeletonCompose Pᶜ M).toLabeledGraph.par
          (skeletonCompose P N).toLabeledGraph).graph.Adj
            (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
              (match SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i) x with
               | .inl a => .inl ⟨i, a⟩ | .inr b => .inr ⟨i, b⟩))
            (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
              (match SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j) y with
               | .inl a => .inl ⟨j, a⟩ | .inr b => .inr ⟨j, b⟩)) at hp
        rw [hx, hy] at hp
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          SimpleGraph.LabeledGraph.par_graph] at hp
        simp at hp
      · change ((skeletonCompose Pᶜ M).toLabeledGraph.par
          (skeletonCompose P N).toLabeledGraph).graph.Adj
            (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
              (match SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i) x with
               | .inl a => .inl ⟨i, a⟩ | .inr b => .inr ⟨i, b⟩))
            (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
              (match SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j) y with
               | .inl a => .inl ⟨j, a⟩ | .inr b => .inr ⟨j, b⟩)) at hp
        rw [hx, hy] at hp
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          SimpleGraph.LabeledGraph.par_graph] at hp
        simp at hp
      · have hp1 : (skeletonCompose P N).graph.Adj (eN.symm ⟨i, x'⟩) (eN.symm ⟨j, y'⟩) := by
          change ((skeletonCompose Pᶜ M).toLabeledGraph.par
            (skeletonCompose P N).toLabeledGraph).graph.Adj
              (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
                (match SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i) x with
                 | .inl a => .inl ⟨i, a⟩ | .inr b => .inr ⟨i, b⟩))
              (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
                (match SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j) y with
                 | .inl a => .inl ⟨j, a⟩ | .inr b => .inr ⟨j, b⟩)) at hp
          rw [hx, hy] at hp
          exact hp
        have hn' := (eN.symm.map_adj_iff (u := ⟨i, x'⟩) (v := ⟨j, y'⟩)).mp hp1
        rcases eq_or_ne i j with rfl | hij
        · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same] at hn' ⊢
          have hx' := ((SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)).map_adj_iff
            (u := x) (v := y)).symm
          rw [hx', hx, hy]
          simpa [SimpleGraph.LabeledGraph.par_graph] using hn'
        · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij]
          exact hij
    · have hcard3 : 3 ≤ Nat.card (Fin n) := by simp; omega
      obtain ⟨j, hij⟩ := hP.exists_adj_of_three_le hcard3 ⟨0, by omega⟩
      have hne : (⟨0, by omega⟩ : Fin n) ≠ j := P.ne_of_adj hij
      let i0 : Fin n := ⟨0, by omega⟩
      let x : Fin (parGraph (M i0) (N i0)).card :=
        (SimpleGraph.FinVertexLabeledGraph.parIso (M i0) (N i0)).symm (.inl ⟨0, hM i0⟩)
      let y : Fin (parGraph (M j) (N j)).card :=
        (SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j)).symm (.inl ⟨0, hM j⟩)
      let u := ePrem.symm ⟨i0, x⟩
      let v := ePrem.symm ⟨j, y⟩
      refine ⟨u, v, ?_, ?_⟩
      · exact (ePrem.map_adj_iff (u := u) (v := v)).mp (by
          have hu' : ePrem u = ⟨i0, x⟩ := ePrem.apply_symm_apply _
          have hv' : ePrem v = ⟨j, y⟩ := ePrem.apply_symm_apply _
          rw [hu', hv', SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
          exact hne)
      · intro huv
        have hp := (ePar.map_adj_iff (u := eqv u) (v := eqv v)).mpr huv
        rw [hParEqv u, hParEqv v] at hp
        have hu' : ePrem u = ⟨i0, x⟩ := ePrem.apply_symm_apply _
        have hv' : ePrem v = ⟨j, y⟩ := ePrem.apply_symm_apply _
        have hx' : SimpleGraph.FinVertexLabeledGraph.parIso (M i0) (N i0) x =
            .inl ⟨0, hM i0⟩ :=
          (SimpleGraph.FinVertexLabeledGraph.parIso (M i0) (N i0)).apply_symm_apply _
        have hy' : SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j) y =
            .inl ⟨0, hM j⟩ :=
          (SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j)).apply_symm_apply _
        rw [hu', hv'] at hp
        have hp1 : (skeletonCompose Pᶜ M).graph.Adj
            (eM.symm ⟨i0, ⟨0, hM i0⟩⟩) (eM.symm ⟨j, ⟨0, hM j⟩⟩) := by
          change ((skeletonCompose Pᶜ M).toLabeledGraph.par
            (skeletonCompose P N).toLabeledGraph).graph.Adj
              (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
                (match SimpleGraph.FinVertexLabeledGraph.parIso (M i0) (N i0) x with
                 | .inl a => .inl ⟨i0, a⟩ | .inr b => .inr ⟨i0, b⟩))
              (Equiv.sumCongr eM.toSimpleGraphIso.toEquiv.symm eN.toSimpleGraphIso.toEquiv.symm
                (match SimpleGraph.FinVertexLabeledGraph.parIso (M j) (N j) y with
                 | .inl a => .inl ⟨j, a⟩ | .inr b => .inr ⟨j, b⟩)) at hp
          rw [hx', hy'] at hp
          exact hp
        have hm := (eM.symm.map_adj_iff (u := ⟨i0, ⟨0, hM i0⟩⟩) (v := ⟨j, ⟨0, hM j⟩⟩)).mp hp1
        rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne] at hm
        exact hm.2 hij

/-- Every `GS` derivation non-strictly increases lexicographic graph size (`obs:size`). -/
public theorem derives_GS_graphSizeLE {G H : Graph} (d : Derives GS G H) :
    GraphSizeLE G H := by
  have hd : SeqDeriv GS G H := seqDeriv_iff_derives.mpr d
  clear d
  induction hd with
  | iso h => exact graphSizeLE_of_equiv h
  | snoc _ hs ih => exact ih.trans (seqStep_graphSizeLT_GS hs).le

/-- Every `GS` derivation non-strictly increases vertex count (`obs:size`). -/
public theorem derives_GS_card_le {G H : Graph} (d : Derives GS G H) :
    G.card ≤ H.card :=
  (derives_GS_graphSizeLE d).card_le

/-- Bottommost-step inversion for `Proves GS H`: either `H` is empty or there is a last `GS` step
from a strictly smaller provable graph. -/
public theorem proves_GS_inv {H : Graph} (h : Proves GS H) :
    H.card = 0 ∨ ∃ H' : Graph, Proves GS H' ∧ SeqStep GS H' H ∧ GraphSizeLT H' H := by
  have hd : SeqDeriv GS unitGraph H := seqDeriv_iff_derives.mpr h
  cases hd with
  | iso hIso =>
    exact Or.inl hIso.card_eq.symm
  | snoc d' hs =>
    exact Or.inr ⟨_, seqDeriv_iff_derives.mp d', hs, seqStep_graphSizeLT_GS hs⟩

/-! ### 2. Context-plugging, `ssdr`, and composition derivation helpers -/

/-- For any context `C[·]_R` and any graph `A`, `C[A]_R ⊢_{GS} C ⅋ A` (by isomorphism if `A` or
`R` is empty, and by `ss↓` otherwise). -/
public theorem derives_plug_par (C : Graph) (R : Set (Fin C.card)) (A : Graph) :
    Derives GS (contextPlug C R A) (parGraph C A) := by
  by_cases hA : A.card = 0
  · have eA := isoEmptyOfCardZero hA
    have e1 : GraphIso (contextPlug C R A) C :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eA (fun _ ↦ Iff.rfl)).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty C R)
    have e2 : GraphIso (parGraph C A) C :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eA).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty C)
    exact OpenDerives.of_iso (e1.trans e2.symm)
  · by_cases hR : R.Nonempty
    · exact OpenDerives.of_step (by simp [GS_eq])
        (ssdr_iff.mpr ⟨C, R, A, hR, Nat.pos_of_ne_zero hA, rfl, rfl⟩)
    · have hR0 : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
      rw [hR0]
      exact OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet C A)

/-- Associativity of plugging around a parallel composition:
`C[A ⅋ B]_R ≃ (C[B]_R)[A]_{R_C}` where `R_C` attaches to `C`-vertices in `R`. -/
public def plugParToPlugIso (C : Graph) (R : Set (Fin C.card)) (A B : Graph) :
    GraphIso (contextPlug C R (parGraph A B))
      (contextPlug (contextPlug C R B)
        {v | ∃ c : Fin C.card, finSumFinEquiv.symm v = .inl c ∧ c ∈ R} A) := by
  let R' : Set (Fin (contextPlug C R B).card) :=
    {v | ∃ c : Fin C.card, finSumFinEquiv.symm v = .inl c ∧ c ∈ R}
  let e1 := SimpleGraph.FinVertexLabeledGraph.plugIso C R (parGraph A B)
  let eAB := SimpleGraph.FinVertexLabeledGraph.parIso A B
  let eCB := SimpleGraph.FinVertexLabeledGraph.plugIso C R B
  let eOut := SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C R B) R' A
  let Rmid : Set (Fin C.card ⊕ Fin B.card) := {x | ∃ c : Fin C.card, x = .inl c ∧ c ∈ R}
  let eqv : (Fin C.card ⊕ (Fin A.card ⊕ Fin B.card)) ≃ ((Fin C.card ⊕ Fin B.card) ⊕ Fin A.card) :=
    { toFun := fun
        | .inl c => .inl (.inl c)
        | .inr (.inl a) => .inr a
        | .inr (.inr b) => .inl (.inr b)
      invFun := fun
        | .inl (.inl c) => .inl c
        | .inl (.inr b) => .inr (.inr b)
        | .inr a => .inr (.inl a)
      left_inv := fun x ↦ by rcases x with c | (a | b) <;> rfl
      right_inv := fun x ↦ by rcases x with (c | b) | a <;> rfl }
  let eMid : (C.toLabeledGraph.plug R (A.toLabeledGraph.par B.toLabeledGraph)).Iso
      ((C.toLabeledGraph.plug R B.toLabeledGraph).plug Rmid A.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with c | (a | b) <;> rcases y with c' | (a' | b') <;>
          simp [eqv, Rmid, SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.par_graph])
      (fun x ↦ by
        rcases x with c | (a | b) <;>
          simp [eqv, SimpleGraph.LabeledGraph.plug_label_inl,
            SimpleGraph.LabeledGraph.plug_label_inr,
            SimpleGraph.LabeledGraph.par_label_inl,
            SimpleGraph.LabeledGraph.par_label_inr])
  have hR : ∀ x : Fin C.card ⊕ Fin B.card, x ∈ Rmid ↔ eCB.symm x ∈ R' := by
    intro x
    change (∃ c, x = .inl c ∧ c ∈ R) ↔ ∃ c, finSumFinEquiv.symm (eCB.symm x) = .inl c ∧ c ∈ R
    rw [SimpleGraph.FinVertexLabeledGraph.plugIso_symm_apply, Equiv.symm_apply_apply]
  exact e1.trans
    ((SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _) eAB
      (fun _ ↦ Iff.rfl)).trans
      (eMid.trans
        ((SimpleGraph.LabeledGraph.Iso.plugCongr eCB.symm
          (SimpleGraph.LabeledGraph.Iso.refl _) hR).trans eOut.symm)))

/-- Pull a parallel summand out of any context: `C[A ⅋ B]_R ⊢_{GS} A ⅋ C[B]_R`. -/
public theorem derives_plug_par_left (C : Graph) (R : Set (Fin C.card)) (A B : Graph) :
    Derives GS (contextPlug C R (parGraph A B)) (parGraph A (contextPlug C R B)) := by
  let R' : Set (Fin (contextPlug C R B).card) :=
    {v | ∃ c : Fin C.card, finSumFinEquiv.symm v = .inl c ∧ c ∈ R}
  exact (OpenDerives.of_iso (plugParToPlugIso C R A B)).trans
    ((derives_plug_par (contextPlug C R B) R' A).trans
      (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm))

/-- Pull the right parallel summand out of any context: `C[A ⅋ B]_R ⊢_{GS} C[A]_R ⅋ B`. -/
public theorem derives_plug_par_right (C : Graph) (R : Set (Fin C.card)) (A B : Graph) :
    Derives GS (contextPlug C R (parGraph A B)) (parGraph (contextPlug C R A) B) := by
  have e1 : GraphIso (contextPlug C R (parGraph A B)) (contextPlug C R (parGraph B A)) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C)
      SimpleGraph.FinVertexLabeledGraph.Iso.parComm (fun _ ↦ Iff.rfl)
  exact (OpenDerives.of_iso e1).trans
    ((derives_plug_par_left C R B A).trans
      (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm))

/-- Pull a parallel summand out of a single fiber of `skeletonCompose Q`:
`Q[M_1, …, K ⅋ M_i, …, M_n] ⊢_{GS} K ⅋ Q[M_1, …, M_n]`. -/
public theorem derives_compose_update_par {n : ℕ} (Q : SimpleGraph (Fin n)) (M : Fin n → Graph)
    (i : Fin n) (K : Graph) :
    Derives GS (skeletonCompose Q (Function.update M i (parGraph K (M i))))
      (parGraph K (skeletonCompose Q M)) := by
  let C := skeletonCompose Q (Function.update M i unitGraph)
  let R : Set (Fin C.card) := {v | Q.Adj (finSigmaFinEquiv.symm v).1 i}
  have e1 : GraphIso (skeletonCompose Q (Function.update M i (parGraph K (M i))))
      (contextPlug C R (parGraph K (M i))) :=
    composeUpdateAsPlugIso Q M i (parGraph K (M i))
  have e2 : GraphIso (contextPlug C R (M i)) (skeletonCompose Q M) :=
    (composeUpdateAsPlugIso Q M i (M i)).symm.trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp))
  exact (OpenDerives.of_iso e1).trans
    ((derives_plug_par_left C R K (M i)).trans
      (OpenDerives.of_iso
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl K) e2)))

/-- Pull all parallel summands `L i` out of `skeletonCompose Q (fun i ↦ L i ⅋ N i)`:
`Q[L_1 ⅋ N_1, …, L_n ⅋ N_n] ⊢_{GS} (L_1 ⅋ ⋯ ⅋ L_n) ⅋ Q[N_1, …, N_n]`. -/
public theorem derives_compose_par {n : ℕ} (Q : SimpleGraph (Fin n)) (L N : Fin n → Graph) :
    Derives GS (skeletonCompose Q (fun i ↦ parGraph (L i) (N i)))
      (parGraph (bigParGraph L) (skeletonCompose Q N)) := by
  have haux : ∀ k : ℕ, k ≤ n →
      Derives GS (skeletonCompose Q (fun i ↦ parGraph (L i) (N i)))
        (parGraph (bigParGraph (fun i : Fin n ↦ if i.1 < k then L i else unitGraph))
          (skeletonCompose Q (fun i : Fin n ↦ if i.1 < k then N i else parGraph (L i) (N i)))) := by
    intro k hk
    induction k with
    | zero =>
      have hL0 : (bigParGraph (fun i : Fin n ↦ if i.1 < 0 then L i else unitGraph)).card = 0 := by
        simp [LinearLogic.graphBigPar_card]
      have hM0 : (fun i : Fin n ↦ if i.1 < 0 then N i else parGraph (L i) (N i)) =
          (fun i ↦ parGraph (L i) (N i)) := by funext i; simp
      rw [hM0]
      exact OpenDerives.of_iso
        ((SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar _).symm.trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr (isoEmptyOfCardZero hL0).symm
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)))
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      let Lk : Fin n → Graph := fun i ↦ if i.1 < k then L i else unitGraph
      let Lk1 : Fin n → Graph := fun i ↦ if i.1 < k + 1 then L i else unitGraph
      let Mk : Fin n → Graph := fun i ↦ if i.1 < k then N i else parGraph (L i) (N i)
      let Mk1 : Fin n → Graph := fun i ↦ if i.1 < k + 1 then N i else parGraph (L i) (N i)
      have hMk_eq : Mk = Function.update Mk1 idx (parGraph (L idx) (Mk1 idx)) := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [Mk, Mk1, idx]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          simp only [Function.update_of_ne hi, Mk, Mk1]
          by_cases hlt : i.1 < k
          · have hlt' : i.1 < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ i.1 < k + 1 := by omega
            simp [hlt, hlt']
      have hLk1_eq : Lk1 = Function.update Lk idx (L idx) := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [Lk1, idx]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          simp only [Function.update_of_ne hi, Lk, Lk1]
          by_cases hlt : i.1 < k
          · have hlt' : i.1 < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ i.1 < k + 1 := by omega
            simp [hlt, hlt']
      have hLk_upd : Function.update Lk idx unitGraph = Lk := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [Lk, idx]
        · simp [Function.update_of_ne hi]
      have hStepM : Derives GS (skeletonCompose Q Mk)
          (parGraph (L idx) (skeletonCompose Q Mk1)) :=
        (OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
          (by rw [hMk_eq]))).trans (derives_compose_update_par Q Mk1 idx (L idx))
      have eL : GraphIso (parGraph (bigParGraph Lk) (L idx)) (bigParGraph Lk1) := by
        have e1 : GraphIso (bigParGraph Lk1)
            (contextPlug (skeletonCompose (⊥ : SimpleGraph (Fin n))
              (Function.update Lk idx unitGraph))
              {v | (⊥ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 idx} (L idx)) :=
          (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
            change skeletonCompose (⊥ : SimpleGraph (Fin n)) Lk1 =
              skeletonCompose (⊥ : SimpleGraph (Fin n)) (Function.update Lk idx (L idx))
            rw [hLk1_eq])).trans
            (composeUpdateAsPlugIso (⊥ : SimpleGraph (Fin n)) Lk idx (L idx))
        have hR0 : {v : Fin (skeletonCompose (⊥ : SimpleGraph (Fin n))
            (Function.update Lk idx unitGraph)).card |
            (⊥ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 idx} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h
        have e2 : GraphIso (contextPlug (skeletonCompose (⊥ : SimpleGraph (Fin n))
            (Function.update Lk idx unitGraph))
            {v | (⊥ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 idx} (L idx))
            (parGraph (bigParGraph Lk) (L idx)) :=
          (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hR0, hLk_upd]; rfl)).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet (bigParGraph Lk) (L idx))
        exact (e1.trans e2).symm
      have dStep : Derives GS (parGraph (bigParGraph Lk) (skeletonCompose Q Mk))
          (parGraph (bigParGraph Lk1) (skeletonCompose Q Mk1)) :=
        (OpenDerives.par (OpenDerives.refl GS (bigParGraph Lk)) hStepM).trans
          (OpenDerives.of_iso
            (SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm.trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eL
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl _))))
      exact (ih (Nat.le_of_succ_le hk)).trans dStep
  have hfin := haux n le_rfl
  have hL : (fun i : Fin n ↦ if i.1 < n then L i else unitGraph) = L := by funext i; simp [i.isLt]
  have hM : (fun i : Fin n ↦ if i.1 < n then N i else parGraph (L i) (N i)) = N := by
    funext i; simp [i.isLt]
  rw [hL, hM] at hfin
  exact hfin

/-! ### 3. Switch & general `g↓` helpers -/

/-- Derived switch-pairing rule: `(X₁ ⅋ Y₁) ⊗ (X₂ ⅋ Y₂) ⊢_{GS} (X₁ ⅋ X₂) ⅋ (Y₁ ⊗ Y₂)`. -/
public theorem derives_par_tens_switch (X₁ Y₁ X₂ Y₂ : Graph) :
    Derives GS (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (parGraph (parGraph X₁ X₂) (tensGraph Y₁ Y₂)) := by
  have hsw : IsDerivable GS swir :=
    lem_switch_of_ssdr (RuleDerivable.of_mem (by simp [GS_eq]))
  have d1 : Derives GS (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (parGraph X₁ (tensGraph Y₁ (parGraph X₂ Y₂))) :=
    hsw _ _ (swir_iff.mpr ⟨X₁, Y₁, parGraph X₂ Y₂, rfl, rfl⟩)
  have d2 : Derives GS (parGraph X₁ (tensGraph Y₁ (parGraph X₂ Y₂)))
      (parGraph X₁ (tensGraph (parGraph X₂ Y₂) Y₁)) :=
    OpenDerives.par (OpenDerives.refl _ _)
      (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.tensComm)
  have d3 : Derives GS (parGraph X₁ (tensGraph (parGraph X₂ Y₂) Y₁))
      (parGraph X₁ (parGraph X₂ (tensGraph Y₂ Y₁))) :=
    OpenDerives.par (OpenDerives.refl _ _)
      (hsw _ _ (swir_iff.mpr ⟨X₂, Y₂, Y₁, rfl, rfl⟩))
  have d4 : Derives GS (parGraph X₁ (parGraph X₂ (tensGraph Y₂ Y₁)))
      (parGraph (parGraph X₁ X₂) (tensGraph Y₁ Y₂)) :=
    OpenDerives.of_iso
      (SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm.trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
          SimpleGraph.FinVertexLabeledGraph.Iso.tensComm))
  exact d1.trans (d2.trans (d3.trans d4))

/-- Key helper for Context Reduction Case (A): given `A ⊢_{GS} K i₀ ⅋ M i₀` and
`⊢_{GS} K j ⅋ M j` for all `j ≠ i₀` with `0 < (M j).card`, we can derive
`A ⊢_{GS} Qᶜ[K] ⅋ Q[M]` regardless of whether `M i₀` or some `K j` is empty. -/
public theorem derives_g_down_with_proves_other {n : ℕ} (Q : SimpleGraph (Fin n))
    (K M : Fin n → Graph) (i₀ : Fin n) {A : Graph}
    (hM : ∀ j : Fin n, j ≠ i₀ → 0 < (M j).card)
    (d0 : Derives GS A (parGraph (K i₀) (M i₀)))
    (hP : ∀ j : Fin n, j ≠ i₀ → Proves GS (parGraph (K j) (M j))) :
    Derives GS A (parGraph (skeletonCompose Qᶜ K) (skeletonCompose Q M)) := by
  by_cases hM0 : 0 < (M i₀).card
  · have hMall : ∀ i : Fin n, 0 < (M i).card := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; exact hM0
      · exact hM i hi
    let F : Fin n → Graph := fun i ↦ if i = i₀ then A else unitGraph
    have eA : GraphIso A (bigTensGraph F) := by
      have e1 : GraphIso (bigTensGraph F) (contextPlug
          (skeletonCompose (⊤ : SimpleGraph (Fin n)) (Function.update F i₀ unitGraph))
          {v | (⊤ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 i₀} A) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
          change skeletonCompose (⊤ : SimpleGraph (Fin n)) F =
            skeletonCompose (⊤ : SimpleGraph (Fin n)) (Function.update F i₀ A)
          congr 1; funext j; by_cases hj : j = i₀ <;> simp [F, hj])).trans
          (composeUpdateAsPlugIso (⊤ : SimpleGraph (Fin n)) F i₀ A)
      have hcard0 : (skeletonCompose (⊤ : SimpleGraph (Fin n))
          (Function.update F i₀ unitGraph)).card = 0 := by
        simp only [skeletonCompose_def, SimpleGraph.FinVertexLabeledGraph.compose_card]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = i₀ <;> simp [F, hj]
      have e0 := isoEmptyOfCardZero hcard0
      have e2 : GraphIso (contextPlug
          (skeletonCompose (⊤ : SimpleGraph (Fin n)) (Function.update F i₀ unitGraph))
          {v | (⊤ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 i₀} A) A :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr e0
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) (R' := ∅)
          (fun v ↦ Fin.elim0 (finCongr hcard0 v))).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph A).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar A))
      exact (e1.trans e2).symm
    have dTens : Derives GS (bigTensGraph F) (bigTensGraph (fun i ↦ parGraph (M i) (K i))) :=
      OpenDerives.compose (⊤ : SimpleGraph (Fin n)) fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          simpa [F] using
            d0.trans (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
        · simpa [F, hi] using (hP i hi).trans
            (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
    have dG : Derives GS (bigTensGraph (fun i ↦ parGraph (M i) (K i)))
        (parGraph (skeletonCompose Q M) (skeletonCompose Qᶜ K)) :=
      lem_g_down_skeleton Q M K (fun i hi ↦ absurd hi (Nat.ne_of_gt (hMall i)))
    exact (OpenDerives.of_iso eA).trans
      (dTens.trans (dG.trans (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm)))
  · have hM0eq : (M i₀).card = 0 := Nat.eq_zero_of_not_pos hM0
    let M' : Fin n → Graph := fun i ↦ if (K i).card = 0 then unitGraph else M i
    let F : Fin n → Graph := fun i ↦ if i = i₀ then A else unitGraph
    have eA : GraphIso A (bigTensGraph F) := by
      have e1 : GraphIso (bigTensGraph F) (contextPlug
          (skeletonCompose (⊤ : SimpleGraph (Fin n)) (Function.update F i₀ unitGraph))
          {v | (⊤ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 i₀} A) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
          change skeletonCompose (⊤ : SimpleGraph (Fin n)) F =
            skeletonCompose (⊤ : SimpleGraph (Fin n)) (Function.update F i₀ A)
          congr 1; funext j; by_cases hj : j = i₀ <;> simp [F, hj])).trans
          (composeUpdateAsPlugIso (⊤ : SimpleGraph (Fin n)) F i₀ A)
      have hcard0 : (skeletonCompose (⊤ : SimpleGraph (Fin n))
          (Function.update F i₀ unitGraph)).card = 0 := by
        simp only [skeletonCompose_def, SimpleGraph.FinVertexLabeledGraph.compose_card]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = i₀ <;> simp [F, hj]
      have e0 := isoEmptyOfCardZero hcard0
      have e2 : GraphIso (contextPlug
          (skeletonCompose (⊤ : SimpleGraph (Fin n)) (Function.update F i₀ unitGraph))
          {v | (⊤ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 i₀} A) A :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr e0
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) (R' := ∅)
          (fun v ↦ Fin.elim0 (finCongr hcard0 v))).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph A).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar A))
      exact (e1.trans e2).symm
    have dTens : Derives GS (bigTensGraph F) (bigTensGraph (fun i ↦ parGraph (K i) (M' i))) :=
      OpenDerives.compose (⊤ : SimpleGraph (Fin n)) fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          simp only [F, ite_true, M']
          by_cases hK : (K i).card = 0
          · simp only [hK, ite_true]
            exact d0.trans (OpenDerives.of_iso
              (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl (K i)) (isoEmptyOfCardZero hM0eq)))
          · simp only [hK, ite_false]
            exact d0
        · simp only [F, hi, ite_false, M']
          by_cases hK : (K i).card = 0
          · simp only [hK, ite_true]
            exact OpenDerives.of_iso
              ((SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty unitGraph).symm.trans
                (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                  (isoEmptyOfCardZero hK).symm
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl unitGraph)))
          · simp only [hK, ite_false]
            exact hP i hi
    have hKM' : ∀ i : Fin n, (K i).card = 0 → (M' i).card = 0 := fun i hK ↦ by
      simp [M', hK]
    have dG : Derives GS (bigTensGraph (fun i ↦ parGraph (K i) (M' i)))
        (parGraph (skeletonCompose Qᶜ K) (skeletonCompose Qᶜᶜ M')) :=
      lem_g_down_skeleton Qᶜ K M' hKM'
    have dFill : Derives GS (skeletonCompose Q M') (skeletonCompose Q M) :=
      OpenDerives.compose Q fun i ↦ by
        by_cases hK : (K i).card = 0
        · simp only [M', hK, ite_true]
          by_cases hi : i = i₀
          · subst hi
            exact OpenDerives.of_iso (isoEmptyOfCardZero hM0eq).symm
          · have hPi : Proves GS (parGraph (K i) (M i)) := hP i hi
            have eKM : GraphIso (parGraph (K i) (M i)) (M i) :=
              (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr (isoEmptyOfCardZero hK)
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl (M i))).trans
                (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar (M i))
            exact OpenProves.of_iso eKM hPi
        · simp only [M', hK, ite_false]
          exact OpenDerives.refl GS (M i)
    have hcc : skeletonCompose Qᶜᶜ M' = skeletonCompose Q M' := by rw [compl_compl]
    exact (OpenDerives.of_iso eA).trans
      (dTens.trans (dG.trans
        (OpenDerives.par (OpenDerives.refl GS _)
          ((OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hcc)).trans dFill))))

/-! ### 4. Graph-theoretic decomposition lemmas -/

/-- A prime graph on `n ≥ 2` vertices distinct from `⊥` is either `⊤` on `Fin 2` or has `4 ≤ n`. -/
public theorem prime_ne_bot_cases {n : ℕ} (hn : 2 ≤ n) (P : SimpleGraph (Fin n))
    (hne : P ≠ ⊥) (hP : P.IsPrimeGraph) :
    (∃ h : n = 2, h ▸ P = (⊤ : SimpleGraph (Fin 2))) ∨ 4 ≤ n := by
  by_cases h2 : n = 2
  · left
    refine ⟨h2, ?_⟩
    subst h2
    rcases SimpleGraph.two_vertex_eq_bot_or_top (by simp : Fintype.card (Fin 2) = 2) P with
      rfl | rfl
    · exact absurd rfl hne
    · rfl
  · right
    have h3 : 3 ≤ Nat.card (Fin n) := by simp; omega
    have h4 := hP.four_le_card_of_three_le h3
    simpa using h4

/-- Any prime graph `P ≠ ⊥` on `n ≥ 2` vertices is connected. -/
public theorem prime_ne_bot_connected {n : ℕ} (hn : 2 ≤ n) (P : SimpleGraph (Fin n))
    (hne : P ≠ ⊥) (hP : P.IsPrimeGraph) : P.Connected := by
  rcases prime_ne_bot_cases hn P hne hP with ⟨rfl, htop⟩ | h4
  · dsimp only at htop
    rw [htop]
    exact SimpleGraph.connected_top
  · exact hP.connected_of_three_le (by simp; omega)

/-- For `P ≠ ⊥` prime on `n ≥ 2` vertices and nonempty `M_i`, `P[M_1, …, M_n]` is connected. -/
public theorem prime_compose_connected {n : ℕ} (hn : 2 ≤ n) (P : SimpleGraph (Fin n))
    (hne : P ≠ ⊥) (hP : P.IsPrimeGraph) (M : Fin n → Graph) (hM : ∀ i, 0 < (M i).card) :
    (skeletonCompose P M).graph.Connected :=
  (SimpleGraph.FinVertexLabeledGraph.connected_compose_iff hn P M hM).mpr
    (prime_ne_bot_connected hn P hne hP)

/-- Every rule conclusion `B₀` in `GS` has at least `2` vertices. -/
public theorem gs_rule_two_le_card {r : Rule} (hr : r ∈ GS) {A₀ B₀ : Graph} (hab : r A₀ B₀) :
    2 ≤ B₀.card := by
  simp only [GS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
    simp [SimpleGraph.FinVertexLabeledGraph.par_card,
      SimpleGraph.FinVertexLabeledGraph.single_card]
  · rcases ssdr_iff.mp hab with ⟨B, S, A, ⟨s, _⟩, hA, rfl, rfl⟩
    have hB : 0 < B.card := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h s))
    change 2 ≤ B.card + A.card
    omega
  · rcases pdr_iff.mp hab with ⟨n, P, M, N, hn, _, hM, rfl, rfl⟩
    have hsum : n ≤ ∑ i : Fin n, (M i).card := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ (M i).card := fun i _ ↦ hM i
      simpa using Finset.sum_le_sum h1
    change 2 ≤ (∑ i : Fin n, (M i).card) + (∑ i : Fin n, (N i).card)
    omega

/-- No rule conclusion `B₀` in `GS` is isomorphic to a tensor `X ⊗ Y` of two nonempty graphs. -/
public theorem gs_rule_not_tens {r : Rule} (hr : r ∈ GS) {A₀ B₀ X Y : Graph} (hab : r A₀ B₀)
    (hX : 0 < X.card) (hY : 0 < Y.card) : IsEmpty (B₀.Iso (tensGraph X Y)) := by
  simp only [GS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
    exact SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens (by simp) (by simp) hX hY
  · rcases ssdr_iff.mp hab with ⟨B, S, A, ⟨s, _⟩, hA, rfl, rfl⟩
    have hB : 0 < B.card := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h s))
    exact SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens hB hA hX hY
  · rcases pdr_iff.mp hab with ⟨n, P, M, N, hn, hP, hM, rfl, rfl⟩
    have hMc : 0 < (skeletonCompose Pᶜ M).card := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ (M i).card := fun i _ ↦ hM i
      have hsum : n ≤ ∑ i : Fin n, (M i).card := by simpa using Finset.sum_le_sum h1
      change 0 < ∑ i : Fin n, (M i).card
      omega
    by_cases hN : 0 < (skeletonCompose P N).card
    · exact SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens hMc hN hX hY
    · have hN0 : (skeletonCompose P N).card = 0 := Nat.eq_zero_of_not_pos hN
      refine ⟨fun e ↦ ?_⟩
      have e1 : GraphIso (skeletonCompose Pᶜ M) (parGraph (skeletonCompose Pᶜ M)
          (skeletonCompose P N)) :=
        ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
          (isoEmptyOfCardZero hN0)).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _)).symm
      exact (SimpleGraph.FinVertexLabeledGraph.not_tens_iso_prime_compose hX hY hn
        (SimpleGraph.isPrimeGraph_compl.mpr hP) hM).false (e.symm.trans e1.symm)

/-- Partitioning `G` by a subset `S` with no edges crossing between `S` and `Sᶜ` yields
`G ≃ G[S] ⅋ G[Sᶜ]`. -/
public noncomputable def isoParOfNoCrossEdges (G : Graph) (S : Set (Fin G.card))
    (hno : ∀ u ∈ S, ∀ v ∉ S, ¬ G.graph.Adj u v) :
    GraphIso G (parGraph (G.induce S) (G.induce Sᶜ)) := by
  let eS := SimpleGraph.FinVertexLabeledGraph.induceIso G S
  let eSc := SimpleGraph.FinVertexLabeledGraph.induceIso G Sᶜ
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso (G.induce S) (G.induce Sᶜ)
  let eqv : Fin G.card ≃ (↥S ⊕ ↥Sᶜ) :=
    { toFun := fun v ↦
        let _ := Classical.propDecidable
        if h : v ∈ S then .inl ⟨v, h⟩ else .inr ⟨v, h⟩
      invFun := fun
        | .inl x => x.1
        | .inr y => y.1
      left_inv := fun v ↦ by
        classical
        by_cases h : v ∈ S <;> simp [h]
      right_inv := fun x ↦ by
        classical
        rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · have hv' : v ∉ S := hv
          simp [hv'] }
  let eMid : G.toLabeledGraph.Iso
      ((G.toLabeledGraph.induce S).par (G.toLabeledGraph.induce Sᶜ)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {u v} ↦ by
        classical
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp [eqv, hu, hv, SimpleGraph.LabeledGraph.par_graph,
            SimpleGraph.LabeledGraph.induce_graph]
        · simp [eqv, hu, hv, SimpleGraph.LabeledGraph.par_graph, hno u hu v hv]
        · have hvu : ¬ G.graph.Adj u v := fun h ↦ hno v hv u hu h.symm
          simp [eqv, hu, hv, SimpleGraph.LabeledGraph.par_graph, hvu]
        · simp [eqv, hu, hv, SimpleGraph.LabeledGraph.par_graph,
            SimpleGraph.LabeledGraph.induce_graph])
      (fun u ↦ by
        classical
        by_cases hu : u ∈ S <;>
          simp [eqv, hu, SimpleGraph.LabeledGraph.par_label_inl,
            SimpleGraph.LabeledGraph.par_label_inr])
  exact eMid.trans ((SimpleGraph.LabeledGraph.Iso.parCongr eS.symm eSc.symm).trans ePar.symm)

/-- Action of `isoParOfNoCrossEdges` composed with `parIso` on a vertex `v ∈ S`. -/
public theorem parIso_isoParOfNoCrossEdges_of_mem {G : Graph} {S : Set (Fin G.card)}
    (hno : ∀ u ∈ S, ∀ v ∉ S, ¬ G.graph.Adj u v) {v : Fin G.card} (hv : v ∈ S) :
    SimpleGraph.FinVertexLabeledGraph.parIso (G.induce S) (G.induce Sᶜ)
      (isoParOfNoCrossEdges G S hno v) =
      .inl ((SimpleGraph.FinVertexLabeledGraph.induceIso G S).symm ⟨v, hv⟩) := by
  simp only [isoParOfNoCrossEdges, SimpleGraph.LabeledGraph.Iso.trans_apply]
  rw [(SimpleGraph.FinVertexLabeledGraph.parIso (G.induce S) (G.induce Sᶜ)).apply_symm_apply]
  change (SimpleGraph.LabeledGraph.Iso.parCongr
    (SimpleGraph.FinVertexLabeledGraph.induceIso G S).symm
    (SimpleGraph.FinVertexLabeledGraph.induceIso G Sᶜ).symm)
    (@dite _ (v ∈ S) (Classical.propDecidable _) (fun h ↦ .inl ⟨v, h⟩) (fun h ↦ .inr ⟨v, h⟩)) = _
  simp only [hv, dite_true]
  rfl

/-- Action of `isoParOfNoCrossEdges` composed with `parIso` on a vertex `v ∉ S`. -/
public theorem parIso_isoParOfNoCrossEdges_of_not_mem {G : Graph} {S : Set (Fin G.card)}
    (hno : ∀ u ∈ S, ∀ v ∉ S, ¬ G.graph.Adj u v) {v : Fin G.card} (hv : v ∉ S) :
    SimpleGraph.FinVertexLabeledGraph.parIso (G.induce S) (G.induce Sᶜ)
      (isoParOfNoCrossEdges G S hno v) =
      .inr ((SimpleGraph.FinVertexLabeledGraph.induceIso G Sᶜ).symm ⟨v, hv⟩) := by
  simp only [isoParOfNoCrossEdges, SimpleGraph.LabeledGraph.Iso.trans_apply]
  rw [(SimpleGraph.FinVertexLabeledGraph.parIso (G.induce S) (G.induce Sᶜ)).apply_symm_apply]
  change (SimpleGraph.LabeledGraph.Iso.parCongr
    (SimpleGraph.FinVertexLabeledGraph.induceIso G S).symm
    (SimpleGraph.FinVertexLabeledGraph.induceIso G Sᶜ).symm)
    (@dite _ (v ∈ S) (Classical.propDecidable _) (fun h ↦ .inl ⟨v, h⟩) (fun h ↦ .inr ⟨v, h⟩)) = _
  simp only [hv, dite_false]
  rfl

/-- Partitioning `G` by a subset `S` with all edges present between `S` and `Sᶜ` yields
`G ≃ G[S] ⊗ G[Sᶜ]`. -/
public noncomputable def isoTensOfAllCrossEdges (G : Graph) (S : Set (Fin G.card))
    (hall : ∀ u ∈ S, ∀ v ∉ S, G.graph.Adj u v) :
    GraphIso G (tensGraph (G.induce S) (G.induce Sᶜ)) := by
  let eS := SimpleGraph.FinVertexLabeledGraph.induceIso G S
  let eSc := SimpleGraph.FinVertexLabeledGraph.induceIso G Sᶜ
  let eTens := SimpleGraph.FinVertexLabeledGraph.tensIso (G.induce S) (G.induce Sᶜ)
  let eqv : Fin G.card ≃ (↥S ⊕ ↥Sᶜ) :=
    { toFun := fun v ↦
        let _ := Classical.propDecidable
        if h : v ∈ S then .inl ⟨v, h⟩ else .inr ⟨v, h⟩
      invFun := fun
        | .inl x => x.1
        | .inr y => y.1
      left_inv := fun v ↦ by
        classical
        by_cases h : v ∈ S <;> simp [h]
      right_inv := fun x ↦ by
        classical
        rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · have hv' : v ∉ S := hv
          simp [hv'] }
  let eMid : G.toLabeledGraph.Iso
      ((G.toLabeledGraph.induce S).tens (G.toLabeledGraph.induce Sᶜ)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {u v} ↦ by
        classical
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp [eqv, hu, hv, SimpleGraph.LabeledGraph.tens_graph,
            SimpleGraph.LabeledGraph.induce_graph]
        · simp [eqv, hu, hv, SimpleGraph.LabeledGraph.tens_graph, hall u hu v hv]
        · simp [eqv, hu, hv, SimpleGraph.LabeledGraph.tens_graph, (hall v hv u hu).symm]
        · simp [eqv, hu, hv, SimpleGraph.LabeledGraph.tens_graph,
            SimpleGraph.LabeledGraph.induce_graph])
      (fun u ↦ by
        classical
        by_cases hu : u ∈ S <;>
          simp [eqv, hu, SimpleGraph.LabeledGraph.tens_label_inl,
            SimpleGraph.LabeledGraph.tens_label_inr])
  exact eMid.trans ((SimpleGraph.LabeledGraph.Iso.tensCongr eS.symm eSc.symm).trans eTens.symm)

/-- Action of `isoTensOfAllCrossEdges` composed with `tensIso` on a vertex `v ∈ S`. -/
public theorem tensIso_isoTensOfAllCrossEdges_of_mem {G : Graph} {S : Set (Fin G.card)}
    (hall : ∀ u ∈ S, ∀ v ∉ S, G.graph.Adj u v) {v : Fin G.card} (hv : v ∈ S) :
    SimpleGraph.FinVertexLabeledGraph.tensIso (G.induce S) (G.induce Sᶜ)
      (isoTensOfAllCrossEdges G S hall v) =
      .inl ((SimpleGraph.FinVertexLabeledGraph.induceIso G S).symm ⟨v, hv⟩) := by
  simp only [isoTensOfAllCrossEdges, SimpleGraph.LabeledGraph.Iso.trans_apply]
  rw [(SimpleGraph.FinVertexLabeledGraph.tensIso (G.induce S) (G.induce Sᶜ)).apply_symm_apply]
  change (SimpleGraph.LabeledGraph.Iso.tensCongr
    (SimpleGraph.FinVertexLabeledGraph.induceIso G S).symm
    (SimpleGraph.FinVertexLabeledGraph.induceIso G Sᶜ).symm)
    (@dite _ (v ∈ S) (Classical.propDecidable _) (fun h ↦ .inl ⟨v, h⟩) (fun h ↦ .inr ⟨v, h⟩)) = _
  simp only [hv, dite_true]
  rfl

/-- Action of `isoTensOfAllCrossEdges` composed with `tensIso` on a vertex `v ∉ S`. -/
public theorem tensIso_isoTensOfAllCrossEdges_of_not_mem {G : Graph} {S : Set (Fin G.card)}
    (hall : ∀ u ∈ S, ∀ v ∉ S, G.graph.Adj u v) {v : Fin G.card} (hv : v ∉ S) :
    SimpleGraph.FinVertexLabeledGraph.tensIso (G.induce S) (G.induce Sᶜ)
      (isoTensOfAllCrossEdges G S hall v) =
      .inr ((SimpleGraph.FinVertexLabeledGraph.induceIso G Sᶜ).symm ⟨v, hv⟩) := by
  simp only [isoTensOfAllCrossEdges, SimpleGraph.LabeledGraph.Iso.trans_apply]
  rw [(SimpleGraph.FinVertexLabeledGraph.tensIso (G.induce S) (G.induce Sᶜ)).apply_symm_apply]
  change (SimpleGraph.LabeledGraph.Iso.tensCongr
    (SimpleGraph.FinVertexLabeledGraph.induceIso G S).symm
    (SimpleGraph.FinVertexLabeledGraph.induceIso G Sᶜ).symm)
    (@dite _ (v ∈ S) (Classical.propDecidable _) (fun h ↦ .inl ⟨v, h⟩) (fun h ↦ .inr ⟨v, h⟩)) = _
  simp only [hv, dite_false]
  rfl

/-- Every proper nonempty module of `P[M_1, …, M_n]` (with `4 ≤ n`, `P` prime, `M_i` nonempty)
is contained in a single fiber `M_i`. -/
public theorem proper_module_subset_fiber {n : ℕ} (hn : 4 ≤ n) (P : SimpleGraph (Fin n))
    (hP : P.IsPrimeGraph) (M : Fin n → Graph) (hM : ∀ i, 0 < (M i).card)
    (U : Set (Fin (skeletonCompose P M).card)) (hUmod : IsModule (skeletonCompose P M) U)
    (hUne : U.Nonempty) (hUprop : U ≠ Set.univ) :
    ∃ i : Fin n, ∀ v ∈ U,
      (SimpleGraph.FinVertexLabeledGraph.composeIso P M v).1 = i := by
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso P M
  let Sidx : Set (Fin n) := {i | ∃ v ∈ U, (eC v).1 = i}
  have hSmod : P.IsModule Sidx := by
    intro j hj i₁ i₂ hi₁ hi₂
    rcases hi₁ with ⟨v₁, hv₁U, hv₁i⟩
    rcases hi₂ with ⟨v₂, hv₂U, hv₂i⟩
    let w : Fin (skeletonCompose P M).card := eC.symm ⟨j, ⟨0, hM j⟩⟩
    have hw' : eC w = ⟨j, ⟨0, hM j⟩⟩ := eC.apply_symm_apply _
    have hwU : w ∉ U := fun hw ↦ hj ⟨w, hw, congrArg Sigma.fst hw'⟩
    have hadj := hUmod hwU hv₁U hv₂U
    have h1 : (skeletonCompose P M).graph.Adj w v₁ ↔ P.Adj j i₁ := by
      have hne : j ≠ i₁ := fun heq ↦ hj (heq ▸ ⟨v₁, hv₁U, hv₁i⟩)
      rw [(eC.map_adj_iff (u := w) (v := v₁)).symm, hw']
      rcases hv1 : eC v₁ with ⟨i₁', u₁⟩
      have hi1' : i₁' = i₁ := by rw [← hv₁i, hv1]
      subst hi1'
      rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
    have h2 : (skeletonCompose P M).graph.Adj w v₂ ↔ P.Adj j i₂ := by
      have hne : j ≠ i₂ := fun heq ↦ hj (heq ▸ ⟨v₂, hv₂U, hv₂i⟩)
      rw [(eC.map_adj_iff (u := w) (v := v₂)).symm, hw']
      rcases hv2 : eC v₂ with ⟨i₂', u₂⟩
      have hi2' : i₂' = i₂ := by rw [← hv₂i, hv2]
      subst hi2'
      rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
    exact h1.symm.trans (hadj.trans h2)
  have htriv := hP hSmod
  rw [SimpleGraph.isTrivialModule_iff] at htriv
  rcases htriv with huniv | hsub
  · obtain ⟨w, hwU⟩ : ∃ w, w ∉ U := by
      by_contra hall
      push Not at hall
      exact hUprop (Set.eq_univ_iff_forall.mpr hall)
    let j := (eC w).1
    have hcard3 : 3 ≤ Nat.card (Fin n) := by simp; omega
    obtain ⟨i₁, hji₁⟩ := hP.exists_adj_of_three_le hcard3 j
    obtain ⟨i₂, hne₂, hnji₂⟩ := hP.exists_not_adj_of_three_le hcard3 j
    have hi₁ : i₁ ∈ Sidx := huniv ▸ Set.mem_univ i₁
    have hi₂ : i₂ ∈ Sidx := huniv ▸ Set.mem_univ i₂
    rcases hi₁ with ⟨v₁, hv₁U, hv₁i⟩
    rcases hi₂ with ⟨v₂, hv₂U, hv₂i⟩
    have hadj := hUmod hwU hv₁U hv₂U
    have h1 : (skeletonCompose P M).graph.Adj w v₁ := by
      rw [(eC.map_adj_iff (u := w) (v := v₁)).symm]
      rcases hw' : eC w with ⟨j', u₀⟩
      rcases hv1 : eC v₁ with ⟨i₁', u₁⟩
      have hj' : j' = j := congrArg Sigma.fst hw'.symm
      have hi1' : i₁' = i₁ := by rw [← hv₁i, hv1]
      subst hj'; subst hi1'
      rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne (P.ne_of_adj hji₁)]
      exact hji₁
    have h2 : ¬ (skeletonCompose P M).graph.Adj w v₂ := by
      rw [(eC.map_adj_iff (u := w) (v := v₂)).symm]
      rcases hw' : eC w with ⟨j', u₀⟩
      rcases hv2 : eC v₂ with ⟨i₂', u₂⟩
      have hj' : j' = j := congrArg Sigma.fst hw'.symm
      have hi2' : i₂' = i₂ := by rw [← hv₂i, hv2]
      subst hj'; subst hi2'
      rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne₂]
      exact hnji₂
    exact absurd (hadj.mp h1) h2
  · rcases hUne with ⟨v₀, hv₀U⟩
    refine ⟨(eC v₀).1, fun v hvU ↦ ?_⟩
    exact hsub ⟨v, hvU, rfl⟩ ⟨v₀, hv₀U, rfl⟩

end

end Papers.arxiv_2012_01102
