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

public import Papers.arxiv_2012_01102.Part1_AnalyticityComm

/-!
# Section 8: Inner `ss↓` Commutation

This module proves `step_ssdr_inner`: commuting a prime module backward across an inner `ss↓`
step without increasing `ssdrBadIntro`.
-/

namespace Papers.arxiv_2012_01102

public section

private noncomputable def isoPlugUnitEmpty (X : Graph) : GraphIso X (contextPlug unitGraph ∅ X) :=
  (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty X).symm.trans
    (SimpleGraph.FinVertexLabeledGraph.Iso.parComm.trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph X).symm)

/-! ### Case C2: Inner `ss↓` commutation -/

/-- Deleting edges strictly inside a nonempty module `U` on which `S` is uniform preserves
`ssdrBadIntro`. -/
private theorem ssdrBadIntro_delEdges_uniform (G B : Graph) (S U A₁ A₂ : Set (Fin B.card))
    (hU : IsModule B U) (hUne : U.Nonempty) (hA₁ : A₁ ⊆ U) (hA₂ : A₂ ⊆ U)
    (hSunif : Disjoint S U ∨ U ⊆ S) :
    ssdrBadIntro G (delEdgesBetween B A₁ A₂) S = ssdrBadIntro G B S := by
  classical
  let B' := delEdgesBetween B A₁ A₂
  have hU' : IsModule B' U := by
    intro z hz u v hu hv
    have hno : ∀ w ∈ U, ¬ ((z ∈ A₁ ∧ w ∈ A₂) ∨ (z ∈ A₂ ∧ w ∈ A₁)) := fun w _ h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hz (hA₁ h1)
      · exact hz (hA₂ h2)
    have hu' := delEdgesBetween_adj B A₁ A₂ z u
    have hv' := delEdgesBetween_adj B A₁ A₂ z v
    change (delEdgesBetween B A₁ A₂).graph.Adj z u ↔ (delEdgesBetween B A₁ A₂).graph.Adj z v
    rw [hu', hv']
    exact ⟨fun h ↦ ⟨(hU hz hu hv).mp h.1, hno v hv⟩, fun h ↦ ⟨(hU hz hu hv).mpr h.1, hno u hu⟩⟩
  have hB_iso : GraphEquiv B (contextPlug (B.induce Uᶜ) (moduleDecompR B U) (B.induce U)) :=
    ⟨induceModulePlugIso hU⟩
  have hB'_iso : GraphEquiv B' (contextPlug (B'.induce Uᶜ) (moduleDecompR B' U) (B'.induce U)) :=
    ⟨induceModulePlugIso hU'⟩
  let e1C := SimpleGraph.FinVertexLabeledGraph.induceIso B' Uᶜ
  let e2C := SimpleGraph.FinVertexLabeledGraph.induceIso B Uᶜ
  let eIdC : ↑(Uᶜ : Set (Fin B'.card)) ≃ ↑(Uᶜ : Set (Fin B.card)) := Equiv.refl _
  let hC_eq : (B'.induce Uᶜ).graph ≃g (B.induce Uᶜ).graph :=
    { toEquiv := e1C.toEquiv.trans (eIdC.trans e2C.toEquiv.symm)
      map_rel_iff' := fun {a b} ↦ by
        change (B.induce Uᶜ).graph.Adj (e2C.symm (eIdC (e1C a))) (e2C.symm (eIdC (e1C b))) ↔
          (B'.induce Uᶜ).graph.Adj a b
        rw [← e2C.map_adj_iff, e2C.apply_symm_apply, e2C.apply_symm_apply, ← e1C.map_adj_iff]
        suffices ∀ x y : Fin B.card, x ∉ U →
            (B.graph.Adj x y ↔ (delEdgesBetween B A₁ A₂).graph.Adj x y) from
          this (e1C a).1 (e1C b).1 (e1C a).2
        intro x y hx
        rw [delEdgesBetween_adj]
        have hno : ¬ ((x ∈ A₁ ∧ y ∈ A₂) ∨ (x ∈ A₂ ∧ y ∈ A₁)) := by
          rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact hx (hA₁ h1)
          · exact hx (hA₂ h2)
        simp only [hno, not_false_eq_true, and_true] }
  have hR_iff : ∀ a : Fin (B'.induce Uᶜ).card,
      a ∈ moduleDecompR B' U ↔ hC_eq a ∈ moduleDecompR B U := fun a ↦ by
    have ha' : (e2C (hC_eq a)).1 = (e1C a).1 := by
      change (e2C (e2C.symm (eIdC (e1C a)))).1 = (e1C a).1; rw [e2C.apply_symm_apply]; rfl
    change (∀ u ∈ U, B'.graph.Adj (e1C a).1 u) ↔ ∀ u ∈ U, B.graph.Adj (e2C (hC_eq a)).1 u
    rw [ha']
    refine forall₂_congr fun u _ ↦ ?_
    suffices ∀ x y : Fin B.card, x ∉ U →
        ((delEdgesBetween B A₁ A₂).graph.Adj x y ↔ B.graph.Adj x y) from this (e1C a).1 u (e1C a).2
    intro x y hx
    rw [delEdgesBetween_adj]
    have hno : ¬ ((x ∈ A₁ ∧ y ∈ A₂) ∨ (x ∈ A₂ ∧ y ∈ A₁)) := by
      rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact hx (hA₁ h1)
      · exact hx (hA₂ h2)
    simp only [hno, not_false_eq_true, and_true]
  let C := B.induce Uᶜ
  let R := moduleDecompR B U
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso B Uᶜ
  let S_C : Set (Fin C.card) := {c | (eC c).1 ∈ S}
  let C_S := contextPlug C S_C (atomGraph litA)
  let eCS := SimpleGraph.FinVertexLabeledGraph.plugIso C S_C (atomGraph litA)
  let R_S : Set (Fin C_S.card) := {w | match eCS w with
    | .inl c => c ∈ R
    | .inr _ => U ⊆ S}
  have hU_pos : 0 < (B.induce U).card := by
    obtain ⟨u, hu⟩ := hUne
    exact Fin.pos ((SimpleGraph.FinVertexLabeledGraph.induceIso B U).symm ⟨u, hu⟩)
  have hU'_pos : 0 < (B'.induce U).card := by
    obtain ⟨u, hu⟩ := hUne
    exact Fin.pos ((SimpleGraph.FinVertexLabeledGraph.induceIso B' U).symm ⟨u, hu⟩)
  have hPlugS : ∀ (g : SimpleGraph (Fin B.card))
      (hXout : ∀ z ∉ U, ∀ w : Fin B.card, g.Adj z w ↔ B.graph.Adj z w),
      let X : Graph := ⟨B.card, g, B.label⟩
      (contextPlug X S (atomGraph litA)).graph ≃g
        (contextPlug C_S R_S (X.induce U)).graph := by
    intro g hXout X
    let eX := SimpleGraph.FinVertexLabeledGraph.plugIso X S (atomGraph litA)
    let eT := SimpleGraph.FinVertexLabeledGraph.plugIso C_S R_S (X.induce U)
    let eXU := SimpleGraph.FinVertexLabeledGraph.induceIso X U
    let mid : Fin B.card ⊕ Fin (atomGraph litA).card ≃
        Fin C_S.card ⊕ Fin (X.induce U).card :=
      { toFun := fun s ↦ match s with
          | .inl b =>
            if hb : b ∈ U then .inr (eXU.symm ⟨b, hb⟩) else .inl (eCS.symm (.inl (eC.symm ⟨b, hb⟩)))
          | .inr a => .inl (eCS.symm (.inr a))
        invFun := fun t ↦ match t with
          | .inr g' => .inl (eXU g').1
          | .inl w => match eCS w with | .inl c => .inl (eC c).1 | .inr a => .inr a
        left_inv := fun s ↦ by
          rcases s with b | a
          · by_cases hb : b ∈ U
            · simp only [hb, ↓reduceDIte, eXU.apply_symm_apply]
            · simp only [hb, ↓reduceDIte, eCS.apply_symm_apply, eC.apply_symm_apply]
          · simp only [eCS.apply_symm_apply]
        right_inv := fun t ↦ by
          rcases t with w | g'
          · cases hw : eCS w with
            | inl c =>
              have hc : (eC c).1 ∉ U := (eC c).2
              dsimp only
              rw [hw]
              simp only [hc, ↓reduceDIte, Subtype.coe_eta, eC.symm_apply_apply]
              exact congrArg Sum.inl (eCS.injective ((eCS.apply_symm_apply _).trans hw.symm))
            | inr a =>
              dsimp only
              rw [hw]
              exact congrArg Sum.inl (eCS.injective ((eCS.apply_symm_apply _).trans hw.symm))
          · have hg : (eXU g').1 ∈ U := (eXU g').2
            simp only [hg, ↓reduceDIte, Subtype.coe_eta, eXU.symm_apply_apply] }
    refine SimpleGraph.Iso.symm
      { toEquiv := eT.toEquiv.trans (mid.symm.trans eX.toEquiv.symm)
        map_rel_iff' := fun {x y} ↦ by
          change (contextPlug X S (atomGraph litA)).graph.Adj
            (eX.symm (mid.symm (eT x))) (eX.symm (mid.symm (eT y))) ↔
            (contextPlug C_S R_S (X.induce U)).graph.Adj x y
          rw [← eX.map_adj_iff, eX.apply_symm_apply, eX.apply_symm_apply, ← eT.map_adj_iff]
          have hSubS : ∀ g' : Fin (X.induce U).card, (eXU g').1 ∈ S ↔ U ⊆ S := fun g' ↦ by
            rcases hSunif with hdisj | hsub
            · exact iff_of_false (Set.disjoint_right.mp hdisj (eXU g').2)
                (fun hs ↦ Set.disjoint_right.mp hdisj (eXU g').2 (hs (eXU g').2))
            · exact iff_of_true (hsub (eXU g').2) hsub
          cases hx : eT x with
          | inl wx =>
            cases hy : eT y with
            | inl wy =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eCS.map_adj_iff]
              cases hwx : eCS wx <;> cases hwy : eCS wy <;>
                simp only [mid, Equiv.coe_fn_symm_mk, hwx, hwy]
              · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                  SimpleGraph.LabeledGraph.plug_adj_inl_inl, hXout _ (eC _).2]
                exact (eC.map_adj_iff (u := _) (v := _)).symm
              · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr,
                  SimpleGraph.LabeledGraph.plug_adj_inl_inr]; rfl
              · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl,
                  SimpleGraph.LabeledGraph.plug_adj_inr_inl]; rfl
              · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                  SimpleGraph.LabeledGraph.plug_adj_inr_inr]
            | inr gy =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
              change _ ↔ wx ∈ R_S
              simp only [mid, Equiv.coe_fn_symm_mk, R_S, Set.mem_ofPred_eq]
              cases hwx : eCS wx with
              | inl cx =>
                dsimp only
                rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, hXout _ (eC cx).2]
                exact ⟨fun h u hu ↦ (hU (eC cx).2 (eXU gy).2 hu).mp h, fun h ↦ h _ (eXU gy).2⟩
              | inr ax =>
                dsimp only
                rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]; exact hSubS gy
          | inr gx =>
            cases hy : eT y with
            | inl wy =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
              change _ ↔ wy ∈ R_S
              simp only [mid, Equiv.coe_fn_symm_mk, R_S, Set.mem_ofPred_eq]
              cases hwy : eCS wy with
              | inl cy =>
                dsimp only
                rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                have hsym : X.graph.Adj (eXU gx).1 (eC cy).1 ↔ X.graph.Adj (eC cy).1 (eXU gx).1 :=
                  X.graph.adj_comm _ _
                rw [hsym, hXout _ (eC cy).2]
                exact ⟨fun h u hu ↦ (hU (eC cy).2 (eXU gx).2 hu).mp h, fun h ↦ h _ (eXU gx).2⟩
              | inr ay =>
                dsimp only
                rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]; exact hSubS gx
            | inr gy =>
              simp only [mid, Equiv.coe_fn_symm_mk]
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inr_inr]
              exact (eXU.map_adj_iff (u := gx) (v := gy)).symm }
  have hB_S : (contextPlug B S (atomGraph litA)).graph ≃g
      (contextPlug C_S R_S (B.induce U)).graph := hPlugS B.graph (fun _ _ _ ↦ Iff.rfl)
  have hB'_S : (contextPlug B' S (atomGraph litA)).graph ≃g
      (contextPlug C_S R_S (B'.induce U)).graph :=
    hPlugS B'.graph (fun z hz w ↦ by
      have hadj := delEdgesBetween_adj B A₁ A₂ z w
      change (delEdgesBetween B A₁ A₂).graph.Adj z w ↔ B.graph.Adj z w
      rw [hadj]
      have hno : ¬ ((z ∈ A₁ ∧ w ∈ A₂) ∨ (z ∈ A₂ ∧ w ∈ A₁)) := by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hz (hA₁ h1)
        · exact hz (hA₂ h2)
      simp only [hno, not_false_eq_true, and_true])
  have hC_plug_iso : (contextPlug (B'.induce Uᶜ) (moduleDecompR B' U) (atomGraph litA)).graph ≃g
      (contextPlug C R (atomGraph litA)).graph := by
    let p1 := SimpleGraph.FinVertexLabeledGraph.plugIso (B'.induce Uᶜ) (moduleDecompR B' U)
      (atomGraph litA)
    let p2 := SimpleGraph.FinVertexLabeledGraph.plugIso C R (atomGraph litA)
    refine { toEquiv :=
      p1.toEquiv.trans ((Equiv.sumCongr hC_eq.toEquiv (Equiv.refl _)).trans p2.toEquiv.symm)
             map_rel_iff' := fun {u v} ↦ by
               change (contextPlug C R _).graph.Adj (p2.symm (Sum.map hC_eq id (p1 u)))
                 (p2.symm (Sum.map hC_eq id (p1 v))) ↔ _
               rw [← p2.map_adj_iff, p2.apply_symm_apply, p2.apply_symm_apply, ← p1.map_adj_iff]
               cases p1 u <;> cases p1 v
               · simp only [Sum.map_inl, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                 exact hC_eq.map_rel_iff
               · simp only [Sum.map_inl, Sum.map_inr, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                 exact (hR_iff _).symm
               · simp only [Sum.map_inr, Sum.map_inl, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                 exact (hR_iff _).symm
               · simp only [Sum.map_inr, id_eq, SimpleGraph.LabeledGraph.plug_adj_inr_inr] }
  have h1 : ssdrBadIntro G B' S =
      badMultiset G (contextPlug B' S (atomGraph litA)) - badMultiset G B' :=
    ssdrBadIntro_def G B' S
  have h2 : ssdrBadIntro G B S =
      badMultiset G (contextPlug B S (atomGraph litA)) - badMultiset G B :=
    ssdrBadIntro_def G B S
  have hbm1 := badMultiset_eq_of_simpleGraphIso G hB'_S
  have hbm2 := badMultiset_eq_of_simpleGraphIso G hB_S
  change ssdrBadIntro G B' S = ssdrBadIntro G B S
  rw [h1, h2, hbm1, hbm2, badMultiset_iso G hB'_iso, badMultiset_iso G hB_iso,
    badMultiset_plug G C_S R_S _ hU'_pos, badMultiset_plug G C_S R_S _ hU_pos,
    badMultiset_plug G (B'.induce Uᶜ) (moduleDecompR B' U) _ hU'_pos,
    badMultiset_plug G C R _ hU_pos, badMultiset_eq_of_simpleGraphIso G hC_plug_iso]
  exact (add_tsub_add_eq_tsub_right _ _ _).trans (add_tsub_add_eq_tsub_right _ _ _).symm

/-- If a nonempty module `F` of `X` absorbs the plugged vertex `•` (i.e. every `x ∉ F` satisfies
`x ∈ S ↔ ∀ u ∈ F, X.graph.Adj x u`), then `ssdrBadIntro G X S` depends only on `(X.induce F,
  S|_F)`. -/
private theorem ssdrBadIntro_eq_of_fiber_module (G X : Graph) (S F : Set (Fin X.card))
    (hF : IsModule X F) (hFne : F.Nonempty)
    (habs : ∀ x, x ∉ F → (x ∈ S ↔ ∀ u ∈ F, X.graph.Adj x u)) :
    ssdrBadIntro G X S =
      ssdrBadIntro G (X.induce F)
        {u | (SimpleGraph.FinVertexLabeledGraph.induceIso X F u).1 ∈ S} := by
  classical
  let eF := SimpleGraph.FinVertexLabeledGraph.induceIso X F
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso X Fᶜ
  let SF : Set (Fin (X.induce F).card) := {u | (eF u).1 ∈ S}
  let C := X.induce Fᶜ
  let R := moduleDecompR X F
  have hFpos : 0 < (X.induce F).card := by
    obtain ⟨u, hu⟩ := hFne; exact Fin.pos (eF.symm ⟨u, hu⟩)
  have hFSpos : 0 < (contextPlug (X.induce F) SF (atomGraph litA)).card := by
    change 0 < (SimpleGraph.FinVertexLabeledGraph.plug _ _ _).card
    rw [SimpleGraph.FinVertexLabeledGraph.plug_card]; exact Nat.add_pos_left hFpos _
  have hX_iso : GraphEquiv X (contextPlug C R (X.induce F)) := ⟨induceModulePlugIso hF⟩
  have hXS_iso : (contextPlug X S (atomGraph litA)).graph ≃g
      (contextPlug C R (contextPlug (X.induce F) SF (atomGraph litA))).graph := by
    let eXS := SimpleGraph.FinVertexLabeledGraph.plugIso X S (atomGraph litA)
    let eT := SimpleGraph.FinVertexLabeledGraph.plugIso C R
      (contextPlug (X.induce F) SF (atomGraph litA))
    let eFS := SimpleGraph.FinVertexLabeledGraph.plugIso (X.induce F) SF (atomGraph litA)
    let mid : Fin X.card ⊕ Fin (atomGraph litA).card ≃
        Fin C.card ⊕ (Fin (X.induce F).card ⊕ Fin (atomGraph litA).card) :=
      { toFun := fun s ↦ match s with
          | .inl b => if hb : b ∈ F then .inr (.inl (eF.symm ⟨b, hb⟩)) else .inl (eC.symm ⟨b, hb⟩)
          | .inr a => .inr (.inr a)
        invFun := fun t ↦ match t with
          | .inl c => .inl (eC c).1 | .inr (.inl g) => .inl (eF g).1 | .inr (.inr a) => .inr a
        left_inv := fun s ↦ by
          rcases s with b | a
          · by_cases hb : b ∈ F
            · simp only [hb, ↓reduceDIte, eF.apply_symm_apply]
            · simp only [hb, ↓reduceDIte, eC.apply_symm_apply]
          · rfl
        right_inv := fun t ↦ by
          rcases t with c | g | a
          · have hc : (eC c).1 ∉ F := (eC c).2
            simp only [hc, ↓reduceDIte, Subtype.coe_eta, eC.symm_apply_apply]
          · have hg : (eF g).1 ∈ F := (eF g).2
            simp only [hg, ↓reduceDIte, Subtype.coe_eta, eF.symm_apply_apply]
          · rfl }
    let eqv := eT.toEquiv.trans
      ((Equiv.sumCongr (Equiv.refl _) eFS.toEquiv).trans (mid.symm.trans eXS.toEquiv.symm))
    have hmap : ∀ x, eXS (eqv x) = match eT x with
        | .inl c => .inl (eC c).1
        | .inr z => match eFS z with | .inl g => .inl (eF g).1 | .inr a => .inr a := fun x ↦ by
      change eXS (eXS.symm (mid.symm (Sum.map id eFS (eT x)))) = _
      rw [eXS.apply_symm_apply]
      cases eT x with
      | inl c => rfl
      | inr z => rw [Sum.map_inr]; cases hz : eFS z <;> (dsimp only [mid]; rw [hz]; rfl)
    refine SimpleGraph.Iso.symm
      { toEquiv := eqv
        map_rel_iff' := fun {x y} ↦ by
          change (contextPlug X S (atomGraph litA)).graph.Adj (eqv x) (eqv y) ↔
            (contextPlug C R (contextPlug (X.induce F) SF (atomGraph litA))).graph.Adj x y
          rw [← eXS.map_adj_iff, hmap x, hmap y, ← eT.map_adj_iff]
          cases eT x with
          | inl c₁ =>
            cases eT y with
            | inl c₂ =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl]
              exact (eC.map_adj_iff (u := c₁) (v := c₂)).symm
            | inr z₂ =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
              cases hz₂ : eFS z₂ with
              | inl g₂ =>
                dsimp only; rw [hz₂, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                exact ⟨fun h u hu ↦ (hF (eC c₁).2 (eF g₂).2 hu).mp h, fun h ↦ h _ (eF g₂).2⟩
              | inr a₂ =>
                dsimp only; rw [hz₂, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                exact habs (eC c₁).1 (eC c₁).2
          | inr z₁ =>
            cases eT y with
            | inl c₂ =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
              cases hz₁ : eFS z₁ with
              | inl g₁ =>
                dsimp only; rw [hz₁, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                exact ⟨fun h u hu ↦ (hF (eC c₂).2 (eF g₁).2 hu).mp h.symm,
                  fun h ↦ (h _ (eF g₁).2).symm⟩
              | inr a₁ =>
                dsimp only; rw [hz₁, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                exact habs (eC c₂).1 (eC c₂).2
            | inr z₂ =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, ← eFS.map_adj_iff]
              cases hz₁ : eFS z₁ <;> cases hz₂ : eFS z₂ <;> dsimp only <;> rw [hz₁, hz₂]
              · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                  SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                exact (eF.map_adj_iff (u := _) (v := _)).symm
              · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr,
                  SimpleGraph.LabeledGraph.plug_adj_inl_inr]; rfl
              · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl,
                  SimpleGraph.LabeledGraph.plug_adj_inr_inl]; rfl
              · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                  SimpleGraph.LabeledGraph.plug_adj_inr_inr] }
  rw [ssdrBadIntro_def, ssdrBadIntro_def, badMultiset_eq_of_simpleGraphIso G hXS_iso,
    badMultiset_iso G hX_iso, badMultiset_plug G C R _ hFSpos, badMultiset_plug G C R _ hFpos]
  exact add_tsub_add_eq_tsub_left _ _ _

/-- Inner `ss↓` commutation: a prime module `pmY` inside `parGraph B A` commutes backward across
`contextPlug B S A ⟶ parGraph B A` without increasing the `ssdrBadIntro` measure. -/
public theorem step_ssdr_inner {G B A : Graph} {S : Set (Fin B.card)} (hS : S.Nonempty)
    (hA : 0 < A.card) {M : ℕ} {P : SimpleGraph (Fin M)} (pmY : PrimeModule (parGraph B A) M P)
    (i₀ : Fin M) (hns : ¬ IsSubconnector P G)
    (hmaxY : ∀ x ∈ badMultiset G (parGraph B A), x ≤ M)
    (hmaxI : ∀ x ∈ ssdrBadIntro G B S, x ≤ M) :
    ∃ (pmX : PrimeModule (contextPlug B S A) M P)
      (c : GSplusChain
        (delEdgesBetween (contextPlug B S A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (delEdgesBetween (parGraph B A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
      c.measure G ≤ ssdrBadIntro G B S := by
  classical
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso B A
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso B S A
  rcases primeModule_subset_par pmY with hLeft | hRight
  · -- `pmY.support ⊆ V_B`
    let fibB : Fin M → Set (Fin B.card) := fun k ↦ {b | ePar.symm (.inl b) ∈ pmY.fiber k}
    have hfibB_ne : ∀ k, (fibB k).Nonempty := fun k ↦ by
      obtain ⟨v, hv⟩ := pmY.nonempty k
      obtain ⟨b, hb⟩ := hLeft v (Set.mem_iUnion.mpr ⟨k, hv⟩)
      exact ⟨b, by
        change ePar.symm (.inl b) ∈ pmY.fiber k
        rwa [ePar.injective ((ePar.apply_symm_apply _).trans hb.symm)]⟩
    let pmB : PrimeModule B M P :=
      { hn := pmY.hn, hP := pmY.hP, fiber := fibB, nonempty := hfibB_ne
        disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun b hi hj ↦
          (pmY.disjoint i j hij).le_bot ⟨hi, hj⟩
        cross_adj := fun i j hij u hu v hv ↦ by
          have := pmY.cross_adj i j hij _ hu _ hv
          rwa [← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply,
            SimpleGraph.LabeledGraph.par_adj_inl] at this
        isModule := fun {z} hz {u v} hu hv ↦ by
          rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
          have hzout : ePar.symm (.inl z) ∉ pmY.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
          have hm := pmY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩) (Set.mem_iUnion.mpr ⟨kv,
            hkv⟩)
          rwa [← ePar.map_adj_iff, ← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply,
            ePar.apply_symm_apply, SimpleGraph.LabeledGraph.par_adj_inl,
            SimpleGraph.LabeledGraph.par_adj_inl] at hm }
    have hmaxB : ∀ x ∈ badMultiset G B, x ≤ M := fun x hx ↦
      hmaxY x (by rw [badMultiset_par]; exact Multiset.mem_add.mpr (Or.inl hx))
    have hmaxBS := badMultiset_plug_bound_of_ssdrBadIntro G B S hmaxB hmaxI
    let B' := delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
    have hPar_del : GraphIso
        (delEdgesBetween (parGraph B A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
        (parGraph B' A) := by
      let ePar' := SimpleGraph.FinVertexLabeledGraph.parIso B' A
      let eId : Fin B.card ⊕ Fin A.card ≃ Fin B'.card ⊕ Fin A.card := Equiv.refl _
      refine SimpleGraph.LabeledGraph.Iso.ofEquiv
        (ePar.toEquiv.trans (eId.trans ePar'.toEquiv.symm)) ?_ ?_
      · intro u₀ v₀
        suffices ∀ u v : Fin (parGraph B A).card,
            (parGraph B' A).graph.Adj (ePar'.symm (eId (ePar u))) (ePar'.symm (eId (ePar v))) ↔
            (parGraph B A).graph.Adj u v ∧
              ¬ ((u ∈ pmY.fiber i₀ ∧ v ∈ pmY.support \ pmY.fiber i₀) ∨
                (u ∈ pmY.support \ pmY.fiber i₀ ∧ v ∈ pmY.fiber i₀)) from this u₀ v₀
        intro u v
        rw [← ePar'.map_adj_iff, ePar'.apply_symm_apply, ePar'.apply_symm_apply, ← ePar.map_adj_iff]
        have hli : ∀ w b, ePar w = .inl b → (w ∈ pmY.fiber i₀ ↔ b ∈ pmB.fiber i₀) ∧
            (w ∈ pmY.support \ pmY.fiber i₀ ↔ b ∈ pmB.support \ pmB.fiber i₀) := fun w b hw ↦ by
          have hw' : w = ePar.symm (.inl b) :=
            ePar.injective (hw.trans (ePar.apply_symm_apply _).symm)
          have hf : w ∈ pmY.fiber i₀ ↔ b ∈ pmB.fiber i₀ :=
            ⟨(fun h ↦ by change ePar.symm (.inl b) ∈ pmY.fiber i₀; rwa [← hw']),
              fun h ↦ by rwa [hw']⟩
          have hs : w ∈ pmY.support ↔ b ∈ pmB.support :=
            ⟨(fun hm ↦ by
                rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
                exact Set.mem_iUnion.mpr ⟨k,
                  by change ePar.symm (.inl b) ∈ pmY.fiber k; rwa [← hw']⟩),
              (fun hb ↦ by
                rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
                exact Set.mem_iUnion.mpr ⟨k, by rwa [hw']⟩)⟩
          exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩
        have hri : ∀ w a, ePar w = .inr a → w ∉ pmY.fiber i₀ ∧ w ∉ pmY.support \ pmY.fiber i₀ :=
          fun w a hw ↦
            ⟨(fun h ↦ by
                obtain ⟨_, hb⟩ := hLeft w (Set.mem_iUnion.mpr ⟨i₀, h⟩)
                rw [hw] at hb; cases hb),
              (fun h ↦ by
                obtain ⟨_, hb⟩ := hLeft w h.1
                rw [hw] at hb; cases hb)⟩
        cases hu : ePar u with
        | inl bu =>
          obtain ⟨huf, hur⟩ := hli u bu hu
          cases hv : ePar v with
          | inl bv =>
            obtain ⟨hvf, hvr⟩ := hli v bv hv
            change B'.graph.Adj bu bv ↔ _
            rw [delEdgesBetween_adj, SimpleGraph.LabeledGraph.par_adj_inl, huf, hur, hvf, hvr]
          | inr av =>
            change (B'.toLabeledGraph.par A.toLabeledGraph).graph.Adj (.inl bu) (.inr av) ↔ _
            simp
        | inr au =>
          obtain ⟨huf, hur⟩ := hri u au hu
          cases hv : ePar v with
          | inl bv =>
            change (B'.toLabeledGraph.par A.toLabeledGraph).graph.Adj (.inr au) (.inl bv) ↔ _
            simp
          | inr av =>
            obtain ⟨hvf, hvr⟩ := hri v av hv
            change A.graph.Adj au av ↔ _
            rw [SimpleGraph.LabeledGraph.par_adj_inr]; tauto
      · intro u₀
        suffices ∀ u : Fin (parGraph B A).card,
            (parGraph B' A).toLabeledGraph.label (ePar'.symm (eId (ePar u))) =
            (parGraph B A).toLabeledGraph.label u from this u₀
        intro u; rw [← ePar'.map_label, ePar'.apply_symm_apply,
          ← ePar.map_label]; cases ePar u <;> rfl
    have hUniformCase : Disjoint S pmB.support ∨ pmB.support ⊆ S →
        ∃ (pmX : PrimeModule (contextPlug B S A) M P)
          (c : GSplusChain
            (delEdgesBetween (contextPlug B S A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
            (delEdgesBetween (parGraph B A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
          c.measure G ≤ ssdrBadIntro G B S := by
      intro hSunif
      have hUnif : ∀ u ∈ pmB.support, ∀ v ∈ pmB.support, u ∈ S ↔ v ∈ S := fun u hu v hv ↦ by
        rcases hSunif with hDisj | hSub
        · exact iff_of_false (Set.disjoint_right.mp hDisj hu) (Set.disjoint_right.mp hDisj hv)
        · exact iff_of_true (hSub hu) (hSub hv)
      let pmX : PrimeModule (contextPlug B S A) M P :=
        { hn := pmB.hn, hP := pmB.hP
          fiber := fun k ↦ {v | ∃ b ∈ pmB.fiber k, ePlug v = .inl b}
          nonempty := fun k ↦ by
            obtain ⟨b, hb⟩ := pmB.nonempty k
            exact ⟨ePlug.symm (.inl b), b, hb, ePlug.apply_symm_apply _⟩
          disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun v ⟨b₁, hb₁, hv₁⟩ ⟨b₂, hb₂, hv₂⟩ ↦ by
            rw [hv₁] at hv₂; cases Sum.inl.inj hv₂; exact (pmB.disjoint i j hij).le_bot ⟨hb₁, hb₂⟩
          cross_adj := fun i j hij u ⟨bu, hbu, hu⟩ v ⟨bv, hbv, hv⟩ ↦ by
            rw [← ePlug.map_adj_iff, hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
            exact pmB.cross_adj i j hij bu hbu bv hbv
          isModule := fun {z} hz {u v} hu hv ↦ by
            rcases Set.mem_iUnion.mp hu with ⟨ku, bu, hbu, hzu⟩
            rcases Set.mem_iUnion.mp hv with ⟨kv, bv, hbv, hzv⟩
            rw [← ePlug.map_adj_iff, ← ePlug.map_adj_iff, hzu, hzv]
            cases hz' : ePlug z with
            | inr az =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl,
                SimpleGraph.LabeledGraph.plug_adj_inr_inl]
              exact hUnif bu (Set.mem_iUnion.mpr ⟨ku, hbu⟩) bv (Set.mem_iUnion.mpr ⟨kv, hbv⟩)
            | inl bz =>
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl]
              have hbz : bz ∉ pmB.support := fun hm ↦ by
                rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
                exact hz (Set.mem_iUnion.mpr ⟨k, bz, hk, hz'⟩)
              exact pmB.isModule hbz (Set.mem_iUnion.mpr ⟨ku, hbu⟩) (Set.mem_iUnion.mpr ⟨kv, hbv⟩) }
      have hX_del : GraphIso
          (delEdgesBetween (contextPlug B S A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
          (contextPlug B' S A) :=
        delEdges_plug_context_iso B A S S (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
          (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀)
          (fun w b hw ↦
            ⟨⟨(fun hm ↦ by
                rcases hm with ⟨b', hb', he⟩
                rw [hw] at he; cases Sum.inl.inj he; exact hb'),
              fun hb ↦ ⟨b, hb, hw⟩⟩,
            ⟨(fun ⟨hm, hn⟩ ↦ by
                rcases Set.mem_iUnion.mp hm with ⟨k, b', hb', he⟩
                rw [hw] at he; cases Sum.inl.inj he
                exact ⟨Set.mem_iUnion.mpr ⟨k, hb'⟩, fun hi ↦ hn ⟨b, hi, hw⟩⟩),
              (fun ⟨hbu, hbn⟩ ↦ by
                rcases Set.mem_iUnion.mp hbu with ⟨k, hk⟩
                refine ⟨Set.mem_iUnion.mpr ⟨k, b, hk, hw⟩, fun hm ↦ ?_⟩
                rcases hm with ⟨b', hb', he⟩
                rw [hw] at he; cases Sum.inl.inj he; exact hbn hb')⟩⟩)
          (fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
            rcases h with ⟨⟨_, _, he⟩, _⟩ | ⟨_, ⟨_, _, he⟩⟩
            · rw [h₁] at he; cases he
            · rw [h₂] at he; cases he)
          (fun b w z hw ↦ by
            have h1 : w ∉ pmX.fiber i₀ := fun hm ↦ by
              rcases hm with ⟨_, _, he⟩; rw [hw] at he; cases he
            have h2 : w ∉ pmX.support \ pmX.fiber i₀ := fun ⟨hm, _⟩ ↦ by
              rcases Set.mem_iUnion.mp hm with ⟨_, _, _, he⟩; rw [hw] at he; cases he
            tauto)
      let e1 : GraphIso
          (delEdgesBetween (contextPlug B S A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
          (contextPlug unitGraph ∅ (contextPlug B' S A)) :=
        hX_del.trans (isoPlugUnitEmpty _)
      let e2 : GraphIso
          (delEdgesBetween (parGraph B A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
          (contextPlug unitGraph ∅ (parGraph B' A)) :=
        hPar_del.trans (isoPlugUnitEmpty _)
      refine ⟨pmX, .single (.ssdrStep unitGraph ∅ B' S A hS hA e1 e2), ?_⟩
      have hStepIntro := GSplusStep.intro_ssdrStep G unitGraph ∅ B' S A hS hA e1 e2
      rw [GSplusChain.measure_single, hStepIntro]
      have hU_ne : pmB.support.Nonempty := by
        obtain ⟨b, hb⟩ := pmB.nonempty i₀; exact ⟨b, Set.mem_iUnion.mpr ⟨i₀, hb⟩⟩
      exact le_of_eq (ssdrBadIntro_delEdges_uniform G B S pmB.support (pmB.fiber i₀)
        (pmB.support \ pmB.fiber i₀)
        pmB.isModule hU_ne (pmB.fiber_subset_support i₀) Set.sdiff_subset hSunif)
    rcases global_prime_extension pmB hns S hmaxBS with hDisj | hSub | ⟨j₀, hcross, hout⟩
    · exact hUniformCase (Or.inl hDisj)
    · exact hUniformCase (Or.inr hSub)
    · -- Absorbed into fiber `j₀`
      let fibX : Fin M → Set (Fin (contextPlug B S A).card) := fun k ↦
        if k = j₀ then {v | (∃ b ∈ pmB.fiber j₀, ePlug v = .inl b) ∨ (∃ a, ePlug v = .inr a)}
        else {v | ∃ b ∈ pmB.fiber k, ePlug v = .inl b}
      let pmX : PrimeModule (contextPlug B S A) M P :=
        { hn := pmB.hn, hP := pmB.hP, fiber := fibX
          nonempty := fun k ↦ by
            obtain ⟨b, hb⟩ := pmB.nonempty k
            by_cases hkj : k = j₀
            · subst hkj
              exact ⟨ePlug.symm (.inl b), by
                simp only [fibX, ↓reduceIte]; exact Or.inl ⟨b, hb, ePlug.apply_symm_apply _⟩⟩
            · exact ⟨ePlug.symm (.inl b), by
                simp only [fibX, hkj, ↓reduceIte]; exact ⟨b, hb, ePlug.apply_symm_apply _⟩⟩
          disjoint := fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
            by_cases h1 : k₁ = j₀
            · subst h1; have h2 : k₂ ≠ k₁ := hne.symm
              simp only [fibX, ↓reduceIte, h2] at hv₁ hv₂
              rcases hv₂ with ⟨b₂, hb₂, hv₂⟩
              rcases hv₁ with ⟨b₁, hb₁, hv₁⟩ | ⟨_, hv₁⟩
              · rw [hv₁] at hv₂; cases Sum.inl.inj hv₂; exact (pmB.disjoint k₁ k₂ hne).le_bot ⟨hb₁,
                hb₂⟩
              · rw [hv₁] at hv₂; cases hv₂
            · by_cases h2 : k₂ = j₀
              · subst h2; simp only [fibX, ↓reduceIte, h1] at hv₁ hv₂
                rcases hv₁ with ⟨b₁, hb₁, hv₁⟩
                rcases hv₂ with ⟨b₂, hb₂, hv₂⟩ | ⟨_, hv₂⟩
                · rw [hv₁] at hv₂; cases Sum.inl.inj hv₂
                  exact (pmB.disjoint k₁ k₂ hne).le_bot ⟨hb₁, hb₂⟩
                · rw [hv₁] at hv₂; cases hv₂
              · simp only [fibX, h1, h2, ↓reduceIte] at hv₁ hv₂
                rcases hv₁ with ⟨b₁, hb₁, hv₁⟩; rcases hv₂ with ⟨b₂, hb₂, hv₂⟩
                rw [hv₁] at hv₂; cases Sum.inl.inj hv₂; exact (pmB.disjoint k₁ k₂ hne).le_bot ⟨hb₁,
                  hb₂⟩
          cross_adj := fun k₁ k₂ hne u hu v hv ↦ by
            rw [← ePlug.map_adj_iff]
            by_cases h1 : k₁ = j₀
            · subst h1; have h2 : k₂ ≠ k₁ := hne.symm
              simp only [fibX, ↓reduceIte, h2] at hu hv; rcases hv with ⟨b₂, hb₂, hv⟩
              rcases hu with ⟨b₁, hb₁, hu⟩ | ⟨a, hu⟩
              · rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                exact pmB.cross_adj k₁ k₂ hne b₁ hb₁ b₂ hb₂
              · rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                exact (hcross k₂ h2 b₂ hb₂).trans (P.adj_comm _ _)
            · by_cases h2 : k₂ = j₀
              · subst h2; simp only [fibX, ↓reduceIte, h1] at hu hv; rcases hu with ⟨b₁, hb₁, hu⟩
                rcases hv with ⟨b₂, hb₂, hv⟩ | ⟨a, hv⟩
                · rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                  exact pmB.cross_adj k₁ k₂ hne b₁ hb₁ b₂ hb₂
                · rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                  exact hcross k₁ h1 b₁ hb₁
              · simp only [fibX, h1, h2, ↓reduceIte] at hu hv
                rcases hu with ⟨b₁, hb₁, hu⟩; rcases hv with ⟨b₂, hb₂, hv⟩
                rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                exact pmB.cross_adj k₁ k₂ hne b₁ hb₁ b₂ hb₂
          isModule := fun {z} hz {u v} hu hv ↦ by
            cases hz' : ePlug z with
            | inr az =>
              exact False.elim (hz (Set.mem_iUnion.mpr
                ⟨j₀, by simp only [fibX, ↓reduceIte]; exact Or.inr ⟨az, hz'⟩⟩))
            | inl bz =>
              have hbz : bz ∉ pmB.support := fun hm ↦ by
                rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
                refine hz (Set.mem_iUnion.mpr ⟨k, ?_⟩)
                by_cases hkj : k = j₀
                · subst hkj; simp only [fibX, ↓reduceIte]; exact Or.inl ⟨bz, hk, hz'⟩
                · simp only [fibX, hkj, ↓reduceIte]; exact ⟨bz, hk, hz'⟩
              have hadj_z : ∀ w ∈ ⋃ k, fibX k, (contextPlug B S A).graph.Adj z w ↔ bz ∈ S :=
                fun w hw ↦ by
                rcases Set.mem_iUnion.mp hw with ⟨k, hk⟩; rw [← ePlug.map_adj_iff, hz']
                by_cases hkj : k = j₀
                · subst hkj; simp only [fibX, ↓reduceIte] at hk
                  rcases hk with ⟨bw, hbw, hwe⟩ | ⟨aw, hwe⟩
                  · rw [hwe, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                    exact (hout bz hbz bw (Set.mem_iUnion.mpr ⟨k, hbw⟩)).symm
                  · rw [hwe, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                · simp only [fibX, hkj, ↓reduceIte] at hk; rcases hk with ⟨bw, hbw, hwe⟩
                  rw [hwe, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                  exact (hout bz hbz bw (Set.mem_iUnion.mpr ⟨k, hbw⟩)).symm
              rw [hadj_z u hu, hadj_z v hv] }
      let S' : Set (Fin B.card) :=
        if j₀ = i₀ then S \ (pmB.support \ pmB.fiber i₀) else S \ pmB.fiber i₀
      have hX_del : GraphIso
          (delEdgesBetween (contextPlug B S A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
          (contextPlug B' S' A) :=
        delEdges_plug_context_iso B A S S' (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
          (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀)
          (fun w b hw ↦ by
            have hf : w ∈ pmX.fiber i₀ ↔ b ∈ pmB.fiber i₀ := by
              change w ∈ fibX i₀ ↔ b ∈ pmB.fiber i₀
              by_cases h : i₀ = j₀
              · subst h; simp only [fibX, ↓reduceIte, Set.mem_ofPred_eq]
                exact ⟨(fun h1 ↦ by
                    rcases h1 with ⟨b', hb', he⟩ | ⟨_, he⟩
                    · rw [hw] at he; cases Sum.inl.inj he; exact hb'
                    · rw [hw] at he; cases he),
                  fun hb ↦ Or.inl ⟨b, hb, hw⟩⟩
              · simp only [fibX, h, ↓reduceIte, Set.mem_ofPred_eq]
                exact ⟨(fun hm ↦ by
                    rcases hm with ⟨b', hb', he⟩
                    rw [hw] at he; cases Sum.inl.inj he; exact hb'),
                  fun hb ↦ ⟨b, hb, hw⟩⟩
            have hs : w ∈ pmX.support ↔ b ∈ pmB.support := by
              refine ⟨fun hm ↦ ?_, fun hbu ↦ ?_⟩
              · rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
                by_cases hkj : k = j₀
                · subst hkj; simp only [pmX, fibX, ↓reduceIte] at hk
                  rcases hk with ⟨b', hb', he⟩ | ⟨_, he⟩
                  · rw [hw] at he; cases Sum.inl.inj he; exact Set.mem_iUnion.mpr ⟨k, hb'⟩
                  · rw [hw] at he; cases he
                · simp only [pmX, fibX, hkj, ↓reduceIte] at hk; rcases hk with ⟨b', hb', he⟩
                  rw [hw] at he; cases Sum.inl.inj he; exact Set.mem_iUnion.mpr ⟨k, hb'⟩
              · rcases Set.mem_iUnion.mp hbu with ⟨k, hk⟩; refine Set.mem_iUnion.mpr ⟨k, ?_⟩
                by_cases hkj : k = j₀
                · subst hkj; simp only [pmX, fibX, ↓reduceIte]; exact Or.inl ⟨b, hk, hw⟩
                · simp only [pmX, fibX, hkj, ↓reduceIte]; exact ⟨b, hk, hw⟩
            exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩)
          (fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
            have hmem : ∀ w z, ePlug w = .inr z → w ∈ pmX.fiber j₀ := fun w z hw ↦ by
              change w ∈ fibX j₀; simp only [fibX, ↓reduceIte]; exact Or.inr ⟨z, hw⟩
            have h1 := hmem w₁ z₁ h₁; have h2 := hmem w₂ z₂ h₂
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · by_cases hji : j₀ = i₀
              · subst hji; exact hb.2 h2
              · exact (pmX.disjoint j₀ i₀ hji).le_bot ⟨h1, ha⟩
            · by_cases hji : j₀ = i₀
              · subst hji; exact ha.2 h1
              · exact (pmX.disjoint j₀ i₀ hji).le_bot ⟨h2, hb⟩)
          (fun b w z hw ↦ by
            have hmem : w ∈ pmX.fiber j₀ := by
              change w ∈ fibX j₀; simp only [fibX, ↓reduceIte]; exact Or.inr ⟨z, hw⟩
            by_cases hji : j₀ = i₀
            · subst hji; simp only [S', ↓reduceIte, Set.mem_sdiff]
              have hwn : w ∉ pmX.support \ pmX.fiber j₀ := fun h ↦ h.2 hmem
              tauto
            · simp only [S', hji, ↓reduceIte, Set.mem_sdiff]
              have hwn : w ∉ pmX.fiber i₀ := fun h ↦ (pmX.disjoint j₀ i₀ hji).le_bot ⟨hmem, h⟩
              have hwr : w ∈ pmX.support \ pmX.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j₀, hmem⟩, hwn⟩
              tauto)
      by_cases hS'ne : S'.Nonempty
      · let e1 : GraphIso
            (delEdgesBetween (contextPlug B S A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
            (contextPlug unitGraph ∅ (contextPlug B' S' A)) :=
          hX_del.trans (isoPlugUnitEmpty _)
        let e2 : GraphIso
            (delEdgesBetween (parGraph B A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
            (contextPlug unitGraph ∅ (parGraph B' A)) :=
          hPar_del.trans (isoPlugUnitEmpty _)
        refine ⟨pmX, .single (.ssdrStep unitGraph ∅ B' S' A hS'ne hA e1 e2), ?_⟩
        have hStepIntro := GSplusStep.intro_ssdrStep G unitGraph ∅ B' S' A hS'ne hA e1 e2
        rw [GSplusChain.measure_single, hStepIntro]
        have hF_modB' : IsModule B' (pmB.fiber j₀) := by
          intro z hz u v hu hv
          have hu' := delEdgesBetween_adj B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀) z u
          have hv' := delEdgesBetween_adj B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀) z v
          change (delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)).graph.Adj z u ↔
            (delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)).graph.Adj z v
          rw [hu', hv']
          have h1 := pmB.fiber_isModule j₀ hz hu hv
          by_cases hji : j₀ = i₀
          · subst hji
            have hno : ∀ w ∈ pmB.fiber j₀, (z ∈ pmB.fiber j₀ ∧ w ∈ pmB.support \ pmB.fiber j₀) ∨
                (z ∈ pmB.support \ pmB.fiber j₀ ∧ w ∈ pmB.fiber j₀) ↔
                  z ∈ pmB.support \ pmB.fiber j₀ := fun w hw ↦
              ⟨fun h ↦ h.elim (fun h ↦ False.elim (h.2.2 hw)) (fun h ↦ h.1), fun h ↦ Or.inr ⟨h, hw⟩⟩
            exact and_congr h1 (not_congr ((hno u hu).trans (hno v hv).symm))
          · have hun : u ∉ pmB.fiber i₀ := fun hi ↦ (pmB.disjoint j₀ i₀ hji).le_bot ⟨hu, hi⟩
            have hvn : v ∉ pmB.fiber i₀ := fun hi ↦ (pmB.disjoint j₀ i₀ hji).le_bot ⟨hv, hi⟩
            have hur : u ∈ pmB.support \ pmB.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j₀, hu⟩, hun⟩
            have hvr : v ∈ pmB.support \ pmB.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j₀, hv⟩, hvn⟩
            have hno : ∀ w, w ∉ pmB.fiber i₀ → w ∈ pmB.support \ pmB.fiber i₀ →
                ((z ∈ pmB.fiber i₀ ∧ w ∈ pmB.support \ pmB.fiber i₀) ∨
                  (z ∈ pmB.support \ pmB.fiber i₀ ∧ w ∈ pmB.fiber i₀) ↔ z ∈ pmB.fiber i₀) :=
              fun w hwn hwr ↦
                ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ False.elim (hwn h.2)),
                  fun h ↦ Or.inl ⟨h, hwr⟩⟩
            exact and_congr h1 (not_congr ((hno u hun hur).trans (hno v hvn hvr).symm))
        have habsB : ∀ x, x ∉ pmB.fiber j₀ → (x ∈ S ↔ ∀ u ∈ pmB.fiber j₀, B.graph.Adj x u) := by
          intro x hx; obtain ⟨u₀, hu₀⟩ := pmB.nonempty j₀
          by_cases hxU : x ∈ pmB.support
          · rcases Set.mem_iUnion.mp hxU with ⟨k, hk⟩
            have hkj : k ≠ j₀ := fun h ↦ hx (h ▸ hk)
            rw [hcross k hkj x hk]
            exact ⟨fun h u hu ↦ (pmB.cross_adj k j₀ hkj x hk u hu).mpr h,
              fun hall ↦ (pmB.cross_adj k j₀ hkj x hk u₀ hu₀).mp (hall u₀ hu₀)⟩
          · exact ⟨fun h u hu ↦ (hout x hxU u (Set.mem_iUnion.mpr ⟨j₀, hu⟩)).mp h,
              fun hall ↦ (hout x hxU u₀ (Set.mem_iUnion.mpr ⟨j₀, hu₀⟩)).mpr (hall u₀ hu₀)⟩
        have habsB' : ∀ x, x ∉ pmB.fiber j₀ → (x ∈ S' ↔ ∀ u ∈ pmB.fiber j₀, B'.graph.Adj x u) := by
          intro x hx; obtain ⟨u₀, hu₀⟩ := pmB.nonempty j₀
          by_cases hji : j₀ = i₀
          · subst hji; simp only [S', ↓reduceIte, Set.mem_sdiff]
            constructor
            · rintro ⟨hxS, hxr⟩ u hu
              have hadj := delEdgesBetween_adj B (pmB.fiber j₀) (pmB.support \ pmB.fiber j₀) x u
              change (delEdgesBetween B (pmB.fiber j₀) (pmB.support \ pmB.fiber j₀)).graph.Adj x u
              rw [hadj]
              refine ⟨(habsB x hx).mp hxS u hu, ?_⟩
              rintro (⟨hx1, _⟩ | ⟨hx2, _⟩)
              · exact hx hx1
              · exact hxr hx2
            · intro hall
              have h0 := (delEdgesBetween_adj B (pmB.fiber j₀)
                (pmB.support \ pmB.fiber j₀) x u₀).mp (hall u₀ hu₀)
              have hxr : x ∉ pmB.support \ pmB.fiber j₀ := fun hr ↦ h0.2 (Or.inr ⟨hr, hu₀⟩)
              refine ⟨(habsB x hx).mpr
                (fun u hu ↦ (delEdgesBetween_adj _ _ _ _ _).mp (hall u hu) |>.1), hxr⟩
          · simp only [S', hji, ↓reduceIte, Set.mem_sdiff]
            have hu₀n : u₀ ∉ pmB.fiber i₀ := fun hi ↦ (pmB.disjoint j₀ i₀ hji).le_bot ⟨hu₀, hi⟩
            have hu₀r : u₀ ∈ pmB.support \ pmB.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j₀, hu₀⟩, hu₀n⟩
            constructor
            · rintro ⟨hxS, hxi⟩ u hu
              have hun : u ∉ pmB.fiber i₀ := fun hi ↦ (pmB.disjoint j₀ i₀ hji).le_bot ⟨hu, hi⟩
              have hadj := delEdgesBetween_adj B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀) x u
              change (delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)).graph.Adj x u
              rw [hadj]
              refine ⟨(habsB x hx).mp hxS u hu, ?_⟩
              rintro (⟨hx1, _⟩ | ⟨_, hu2⟩)
              · exact hxi hx1
              · exact hun hu2
            · intro hall
              have h0 := (delEdgesBetween_adj B (pmB.fiber i₀)
                (pmB.support \ pmB.fiber i₀) x u₀).mp (hall u₀ hu₀)
              have hxi : x ∉ pmB.fiber i₀ := fun hi ↦ h0.2 (Or.inl ⟨hi, hu₀r⟩)
              refine ⟨(habsB x hx).mpr
                (fun u hu ↦ (delEdgesBetween_adj _ _ _ _ _).mp (hall u hu) |>.1), hxi⟩
        have hEqB' := ssdrBadIntro_eq_of_fiber_module G B' S' (pmB.fiber j₀) hF_modB'
          (pmB.nonempty j₀) habsB'
        have hEqB := ssdrBadIntro_eq_of_fiber_module G B S (pmB.fiber j₀) (pmB.fiber_isModule j₀)
          (pmB.nonempty j₀) habsB
        rw [hEqB', hEqB]
        let eF' := SimpleGraph.FinVertexLabeledGraph.induceIso B' (pmB.fiber j₀)
        let eF := SimpleGraph.FinVertexLabeledGraph.induceIso B (pmB.fiber j₀)
        let eIdF : ↑(pmB.fiber j₀ : Set (Fin B'.card)) ≃ ↑(pmB.fiber j₀ : Set (Fin B.card)) :=
          Equiv.refl _
        let eqvF : Fin (B'.induce (pmB.fiber j₀)).card ≃ Fin (B.induce (pmB.fiber j₀)).card :=
          eF'.toEquiv.trans (eIdF.trans eF.toEquiv.symm)
        have hF_no : ∀ u ∈ pmB.fiber j₀, ∀ v ∈ pmB.fiber j₀,
            ¬ ((u ∈ pmB.fiber i₀ ∧ v ∈ pmB.support \ pmB.fiber i₀) ∨
              (u ∈ pmB.support \ pmB.fiber i₀ ∧ v ∈ pmB.fiber i₀)) := fun u hu v hv h ↦ by
          by_cases hji : j₀ = i₀
          · subst hji; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.2 hv
            · exact h1.2 hu
          · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (pmB.disjoint j₀ i₀ hji).le_bot ⟨hu, h1⟩
            · exact (pmB.disjoint j₀ i₀ hji).le_bot ⟨hv, h2⟩
        let isoF : (B'.induce (pmB.fiber j₀)).graph ≃g (B.induce (pmB.fiber j₀)).graph :=
          { toEquiv := eqvF
            map_rel_iff' := fun {a b} ↦ by
              change (B.induce (pmB.fiber j₀)).graph.Adj (eF.symm (eIdF (eF' a)))
                (eF.symm (eIdF (eF' b))) ↔ (B'.induce (pmB.fiber j₀)).graph.Adj a b
              rw [← eF.map_adj_iff, eF.apply_symm_apply, eF.apply_symm_apply, ← eF'.map_adj_iff]
              have hadj := delEdgesBetween_adj B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
                (eF' a).1 (eF' b).1
              change B.graph.Adj (eF' a).1 (eF' b).1 ↔
                (delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)).graph.Adj
                  (eF' a).1 (eF' b).1
              rw [hadj]
              exact ⟨fun h ↦ ⟨h, hF_no _ (eF' a).2 _ (eF' b).2⟩, fun h ↦ h.1⟩ }
        have hSF_iff : ∀ a, (eF' a).1 ∈ S' ↔ (eF (eqvF a)).1 ∈ S := fun a ↦ by
          have ha' : (eF (eqvF a)).1 = (eF' a).1 := by
            change (eF (eF.symm (eIdF (eF' a)))).1 = (eF' a).1
            rw [eF.apply_symm_apply]; rfl
          rw [ha']
          by_cases hji : j₀ = i₀
          · subst hji; simp only [S', ↓reduceIte]
            have hnot : (eF' a).1 ∉ pmB.support \ pmB.fiber j₀ := fun h ↦ h.2 (eF' a).2
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnot⟩⟩
          · simp only [S', hji, ↓reduceIte]
            have hnot : (eF' a).1 ∉ pmB.fiber i₀ :=
              fun h ↦ (pmB.disjoint j₀ i₀ hji).le_bot ⟨(eF' a).2, h⟩
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnot⟩⟩
        let p1 := SimpleGraph.FinVertexLabeledGraph.plugIso (B'.induce (pmB.fiber j₀))
          {u | (eF' u).1 ∈ S'} (atomGraph litA)
        let p2 := SimpleGraph.FinVertexLabeledGraph.plugIso (B.induce (pmB.fiber j₀))
          {u | (eF u).1 ∈ S} (atomGraph litA)
        let isoFS :
            (contextPlug (B'.induce (pmB.fiber j₀)) {u | (eF' u).1 ∈ S'} (atomGraph litA)).graph ≃g
            (contextPlug (B.induce (pmB.fiber j₀)) {u | (eF u).1 ∈ S} (atomGraph litA)).graph :=
          { toEquiv := p1.toEquiv.trans ((Equiv.sumCongr eqvF (Equiv.refl _)).trans p2.toEquiv.symm)
            map_rel_iff' := fun {u v} ↦ by
              change (contextPlug _ _ _).graph.Adj (p2.symm (Sum.map eqvF id (p1 u)))
                (p2.symm (Sum.map eqvF id (p1 v))) ↔ _
              rw [← p2.map_adj_iff, p2.apply_symm_apply, p2.apply_symm_apply, ← p1.map_adj_iff]
              cases p1 u <;> cases p1 v
              · simp only [Sum.map_inl, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                exact isoF.map_rel_iff
              · simp only [Sum.map_inl, Sum.map_inr, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                exact (hSF_iff _).symm
              · simp only [Sum.map_inr, Sum.map_inl, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                exact (hSF_iff _).symm
              · simp only [Sum.map_inr, id_eq, SimpleGraph.LabeledGraph.plug_adj_inr_inr] }
        have h1 := ssdrBadIntro_def G (B'.induce (pmB.fiber j₀)) {u | (eF' u).1 ∈ S'}
        have h2 := ssdrBadIntro_def G (B.induce (pmB.fiber j₀)) {u | (eF u).1 ∈ S}
        have hbm1 := badMultiset_eq_of_simpleGraphIso G isoFS
        have hbm2 := badMultiset_eq_of_simpleGraphIso G isoF
        change ssdrBadIntro G (B'.induce (pmB.fiber j₀)) {u | (eF' u).1 ∈ S'} ≤
          ssdrBadIntro G (B.induce (pmB.fiber j₀)) {u | (eF u).1 ∈ S}
        rw [h1, h2, hbm1, hbm2]
      · have hS'emp : S' = ∅ := Set.not_nonempty_iff_eq_empty.mp hS'ne
        have eParS' : GraphIso (contextPlug B' S' A) (parGraph B' A) := by
          rw [hS'emp]; exact SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet B' A
        refine ⟨pmX, .iso ((hX_del.trans eParS').trans hPar_del.symm), ?_⟩
        rw [GSplusChain.measure_iso]; exact Multiset.zero_le _
  · -- `pmY.support ⊆ V_A`
    let fibA : Fin M → Set (Fin A.card) := fun k ↦ {a | ePar.symm (.inr a) ∈ pmY.fiber k}
    have hfibA_ne : ∀ k, (fibA k).Nonempty := fun k ↦ by
      obtain ⟨v, hv⟩ := pmY.nonempty k
      obtain ⟨a, ha⟩ := hRight v (Set.mem_iUnion.mpr ⟨k, hv⟩)
      exact ⟨a, by
        change ePar.symm (.inr a) ∈ pmY.fiber k
        rwa [ePar.injective ((ePar.apply_symm_apply _).trans ha.symm)]⟩
    let pmA : PrimeModule A M P :=
      { hn := pmY.hn, hP := pmY.hP, fiber := fibA, nonempty := hfibA_ne
        disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun a hi hj ↦
          (pmY.disjoint i j hij).le_bot ⟨hi, hj⟩
        cross_adj := fun i j hij u hu v hv ↦ by
          have := pmY.cross_adj i j hij _ hu _ hv
          rwa [← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply,
            SimpleGraph.LabeledGraph.par_adj_inr] at this
        isModule := fun {z} hz {u v} hu hv ↦ by
          rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
          have hzout : ePar.symm (.inr z) ∉ pmY.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
          have hm := pmY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩) (Set.mem_iUnion.mpr ⟨kv,
            hkv⟩)
          rwa [← ePar.map_adj_iff, ← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply,
            ePar.apply_symm_apply, SimpleGraph.LabeledGraph.par_adj_inr,
            SimpleGraph.LabeledGraph.par_adj_inr] at hm }
    let pmX := primeModulePlugRight B S pmA
    let A' := delEdgesBetween A (pmA.fiber i₀) (pmA.support \ pmA.fiber i₀)
    have hA'_pos : 0 < A'.card := by rw [delEdgesBetween_card]; exact hA
    have hPar_del : GraphIso
        (delEdgesBetween (parGraph B A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
        (parGraph B A') := by
      let ePar' := SimpleGraph.FinVertexLabeledGraph.parIso B A'
      let eId : Fin B.card ⊕ Fin A.card ≃ Fin B.card ⊕ Fin A'.card := Equiv.refl _
      refine SimpleGraph.LabeledGraph.Iso.ofEquiv
        (ePar.toEquiv.trans (eId.trans ePar'.toEquiv.symm)) ?_ ?_
      · intro u₀ v₀
        suffices ∀ u v : Fin (parGraph B A).card,
            (parGraph B A').graph.Adj (ePar'.symm (eId (ePar u))) (ePar'.symm (eId (ePar v))) ↔
            (parGraph B A).graph.Adj u v ∧
              ¬ ((u ∈ pmY.fiber i₀ ∧ v ∈ pmY.support \ pmY.fiber i₀) ∨
                (u ∈ pmY.support \ pmY.fiber i₀ ∧ v ∈ pmY.fiber i₀)) from this u₀ v₀
        intro u v
        rw [← ePar'.map_adj_iff, ePar'.apply_symm_apply, ePar'.apply_symm_apply, ← ePar.map_adj_iff]
        have hri : ∀ w a, ePar w = .inr a → (w ∈ pmY.fiber i₀ ↔ a ∈ pmA.fiber i₀) ∧
            (w ∈ pmY.support \ pmY.fiber i₀ ↔ a ∈ pmA.support \ pmA.fiber i₀) := fun w a hw ↦ by
          have hw' : w = ePar.symm (.inr a) :=
            ePar.injective (hw.trans (ePar.apply_symm_apply _).symm)
          have hf : w ∈ pmY.fiber i₀ ↔ a ∈ pmA.fiber i₀ :=
            ⟨(fun h ↦ by change ePar.symm (.inr a) ∈ pmY.fiber i₀; rwa [← hw']),
              fun h ↦ by rwa [hw']⟩
          have hs : w ∈ pmY.support ↔ a ∈ pmA.support :=
            ⟨(fun hm ↦ by
                rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
                exact Set.mem_iUnion.mpr ⟨k,
                  by change ePar.symm (.inr a) ∈ pmY.fiber k; rwa [← hw']⟩),
              (fun ha ↦ by
                rcases Set.mem_iUnion.mp ha with ⟨k, hk⟩
                exact Set.mem_iUnion.mpr ⟨k, by rwa [hw']⟩)⟩
          exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩
        have hli : ∀ w b, ePar w = .inl b → w ∉ pmY.fiber i₀ ∧ w ∉ pmY.support \ pmY.fiber i₀ :=
          fun w b hw ↦
            ⟨(fun h ↦ by
                obtain ⟨_, ha⟩ := hRight w (Set.mem_iUnion.mpr ⟨i₀, h⟩)
                rw [hw] at ha; cases ha),
              (fun h ↦ by
                obtain ⟨_, ha⟩ := hRight w h.1
                rw [hw] at ha; cases ha)⟩
        cases hu : ePar u with
        | inl bu =>
          obtain ⟨huf, hur⟩ := hli u bu hu
          cases hv : ePar v with
          | inl bv =>
            obtain ⟨hvf, hvr⟩ := hli v bv hv
            change B.graph.Adj bu bv ↔ _
            rw [SimpleGraph.LabeledGraph.par_adj_inl]; tauto
          | inr av =>
            change (B.toLabeledGraph.par A'.toLabeledGraph).graph.Adj (.inl bu) (.inr av) ↔ _
            simp
        | inr au =>
          obtain ⟨huf, hur⟩ := hri u au hu
          cases hv : ePar v with
          | inl bv =>
            change (B.toLabeledGraph.par A'.toLabeledGraph).graph.Adj (.inr au) (.inl bv) ↔ _
            simp
          | inr av =>
            obtain ⟨hvf, hvr⟩ := hri v av hv
            change A'.graph.Adj au av ↔ _
            rw [delEdgesBetween_adj, SimpleGraph.LabeledGraph.par_adj_inr, huf, hur, hvf, hvr]
      · intro u₀
        suffices ∀ u : Fin (parGraph B A).card,
            (parGraph B A').toLabeledGraph.label (ePar'.symm (eId (ePar u))) =
            (parGraph B A).toLabeledGraph.label u from this u₀
        intro u; rw [← ePar'.map_label, ePar'.apply_symm_apply,
          ← ePar.map_label]; cases ePar u <;> rfl
    let e1 : GraphIso
        (delEdgesBetween (contextPlug B S A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (contextPlug unitGraph ∅ (contextPlug B S A')) :=
      (delEdgesBetween_plugRight_iso B S pmA i₀).trans (isoPlugUnitEmpty _)
    let e2 : GraphIso
        (delEdgesBetween (parGraph B A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
        (contextPlug unitGraph ∅ (parGraph B A')) :=
      hPar_del.trans (isoPlugUnitEmpty _)
    refine ⟨pmX, .single (.ssdrStep unitGraph ∅ B S A' hS hA'_pos e1 e2), ?_⟩
    rw [GSplusChain.measure_single, GSplusStep.intro_ssdrStep]

end

end Papers.arxiv_2012_01102
