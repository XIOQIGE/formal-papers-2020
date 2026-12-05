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

public import Papers.arxiv_2012_01102.Part1_AnalyticityInner

/-!
# Section 8: Switch Derivability on Cographs (`lem:switch-deri`)

This module proves Lemma `lem:switch-deri` (L4070) of Acclavio–Horne–Straßburger
(arXiv:2012.01102): between cographs, both `ss↓` and `ss↑` are derivable in `{sw}`.
-/

namespace Papers.arxiv_2012_01102

public section

/-! ### 5. Switch derivability of `ss↓` and `ss↑` on cographs (`lem_switch_deri`) -/

private theorem derives_swir_tens_to_par (A B : Graph) :
    Derives {swir} (tensGraph A B) (parGraph A B) := by
  let e1 : GraphIso (tensGraph A B) (tensGraph (parGraph A unitGraph) B) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty A).symm
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl B)
  let e2 : GraphIso (parGraph A (tensGraph unitGraph B)) (parGraph A B) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl A)
      ((SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty B))
  exact ⟨((LinearLogic.OpenDeriv.iso e1).comp
    (LinearLogic.OpenDeriv.step swir rfl (swir_iff.mpr ⟨A, unitGraph, B, rfl, rfl⟩))).comp
    (LinearLogic.OpenDeriv.iso e2)⟩

private theorem derives_swir_of_iso {X Y : Graph} (e : GraphIso X Y) : Derives {swir} X Y :=
  ⟨LinearLogic.OpenDeriv.iso e⟩

private theorem derives_swir_trans {X Y Z : Graph}
    (h1 : Derives {swir} X Y) (h2 : Derives {swir} Y Z) : Derives {swir} X Z := by
  obtain ⟨d1⟩ := h1; obtain ⟨d2⟩ := h2; exact ⟨d1.comp d2⟩

private theorem derives_swir_parCongr {A₁ A₂ B₁ B₂ : Graph}
    (hA : Derives {swir} A₁ A₂) (hB : Derives {swir} B₁ B₂) :
    Derives {swir} (parGraph A₁ B₁) (parGraph A₂ B₂) := by
  rw [← seqDeriv_iff_derives] at hA hB ⊢
  have h1 := hA.plug B₁ ∅
  have h2 := hB.plug A₂ ∅
  refine (SeqDeriv.iso ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
    (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet B₁ A₁).symm⟩).trans ?_
  refine h1.trans ?_
  refine (SeqDeriv.iso ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet B₁ A₂).trans
    ((SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet A₂ B₁).symm)⟩).trans ?_
  exact h2.trans (SeqDeriv.iso ⟨SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet A₂ B₂⟩)

private theorem derives_swir_tensCongr {A₁ A₂ B₁ B₂ : Graph}
    (hA : Derives {swir} A₁ A₂) (hB : Derives {swir} B₁ B₂) :
    Derives {swir} (tensGraph A₁ B₁) (tensGraph A₂ B₂) := by
  rw [← seqDeriv_iff_derives] at hA hB ⊢
  have h1 := hA.plug B₁ Set.univ
  have h2 := hB.plug A₂ Set.univ
  refine (SeqDeriv.iso ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans
    (tensGraph_eq_plug_univ B₁ A₁)⟩).trans ?_
  refine h1.trans ?_
  refine (SeqDeriv.iso ⟨(tensGraph_eq_plug_univ B₁ A₂).symm.trans
    ((SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans
      (tensGraph_eq_plug_univ A₂ B₁))⟩).trans ?_
  exact h2.trans (SeqDeriv.iso ⟨(tensGraph_eq_plug_univ A₂ B₂).symm⟩)

private theorem isCograph_of_graphEquiv {X Y : Graph} (h : GraphEquiv X Y) (hX : IsCograph X) :
    IsCograph Y := by
  obtain ⟨e⟩ := h
  rw [isCograph_iff_connectors_card_two] at hX ⊢
  intro n P hPY
  exact hX n P (hPY.of_iso ⟨e.symm⟩)

private theorem isCograph_of_embedding {X Y : Graph} (f : X.graph ↪g Y.graph) (hY : IsCograph Y) :
    IsCograph X := by
  rw [isCograph_iff_connectors_card_two] at hY ⊢
  intro n P hPX
  rcases hPX.isPrime.2.2 with h2 | h4
  · exact h2
  · exfalso
    have hsub : IsSubconnector P Y :=
      IsSubconnector.of_embedding f
        ⟨hPX.isPrime.1, hPX.isPrime.2.1, n, P, hPX, ⟨SimpleGraph.Iso.refl.toEmbedding⟩⟩
    obtain ⟨_, _, m, Q, hQY, ⟨g⟩⟩ := hsub
    have hm2 := hY m Q hQY
    have hle : n ≤ m := by simpa using Fintype.card_le_of_injective g g.injective
    omega

private theorem isCograph_par_left {G₁ G₂ : Graph} (h : IsCograph (parGraph G₁ G₂)) :
    IsCograph G₁ := by
  let eP := SimpleGraph.FinVertexLabeledGraph.parIso G₁ G₂
  refine isCograph_of_embedding
    { toFun := fun x ↦ eP.symm (.inl x)
      inj' := fun _ _ huv ↦ Sum.inl.inj (eP.symm.injective huv)
      map_rel_iff' := fun {u v} ↦ by
        change (parGraph G₁ G₂).graph.Adj (eP.symm (.inl u)) (eP.symm (.inl v)) ↔ _
        rw [← eP.map_adj_iff, eP.apply_symm_apply, eP.apply_symm_apply,
          SimpleGraph.LabeledGraph.par_adj_inl] } h

private theorem isCograph_tens_left {G₁ G₂ : Graph} (h : IsCograph (tensGraph G₁ G₂)) :
    IsCograph G₁ := by
  let eT := SimpleGraph.FinVertexLabeledGraph.tensIso G₁ G₂
  refine isCograph_of_embedding
    { toFun := fun x ↦ eT.symm (.inl x)
      inj' := fun _ _ huv ↦ Sum.inl.inj (eT.symm.injective huv)
      map_rel_iff' := fun {u v} ↦ by
        change (tensGraph G₁ G₂).graph.Adj (eT.symm (.inl u)) (eT.symm (.inl v)) ↔ _
        rw [← eT.map_adj_iff, eT.apply_symm_apply, eT.apply_symm_apply,
          SimpleGraph.LabeledGraph.tens_adj_inl] } h

private noncomputable def partitionEquiv (C : Graph) (U : Set (Fin C.card))
    [DecidablePred (· ∈ U)] :
    Fin C.card ≃ Fin (C.induce U).card ⊕ Fin (C.induce Uᶜ).card :=
  { toFun := fun c ↦
      if h : c ∈ U then .inl ((SimpleGraph.FinVertexLabeledGraph.induceIso C U).symm ⟨c, h⟩)
      else .inr ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ).symm ⟨c, h⟩)
    invFun := fun s ↦ match s with
      | .inl u => ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) u).1
      | .inr v => ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ) v).1
    left_inv := fun c ↦ by
      dsimp only
      split_ifs with h
      · exact congrArg Subtype.val
          ((SimpleGraph.FinVertexLabeledGraph.induceIso C U).apply_symm_apply ⟨c, h⟩)
      · exact congrArg Subtype.val
          ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ).apply_symm_apply ⟨c, h⟩)
    right_inv := fun s ↦ by
      rcases s with u | v
      · dsimp only
        split_ifs with h
        · exact congrArg Sum.inl (by
            rw [Subtype.coe_eta,
              (SimpleGraph.FinVertexLabeledGraph.induceIso C U).symm_apply_apply])
        · exact absurd ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) u).2 h
      · dsimp only
        split_ifs with h
        · exact absurd h ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ) v).2
        · exact congrArg Sum.inr (by
            rw [Subtype.coe_eta,
              (SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ).symm_apply_apply]) }

private theorem partitionEquiv_symm_inl (C : Graph) (U : Set (Fin C.card))
    [DecidablePred (· ∈ U)] (u : Fin (C.induce U).card) :
    (partitionEquiv C U).symm (.inl u) =
      ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) u).1 := rfl

private theorem partitionEquiv_symm_inr (C : Graph) (U : Set (Fin C.card))
    [DecidablePred (· ∈ U)] (v : Fin (C.induce Uᶜ).card) :
    (partitionEquiv C U).symm (.inr v) =
      ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ) v).1 := rfl

private noncomputable def iso_par_induce_partition (C : Graph) (U : Set (Fin C.card))
    [DecidablePred (· ∈ U)]
    (hNoEdge : ∀ (c₁ : Fin (C.induce U).card) (c₂ : Fin (C.induce Uᶜ).card),
      ¬ C.graph.Adj ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) c₁).1
        ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ) c₂).1) :
    GraphIso C (parGraph (C.induce U) (C.induce Uᶜ)) := by
  let eC₁ := SimpleGraph.FinVertexLabeledGraph.induceIso C U
  let eC₂ := SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ
  let eP' := SimpleGraph.FinVertexLabeledGraph.parIso (C.induce U) (C.induce Uᶜ)
  let mid := partitionEquiv C U
  refine SimpleGraph.LabeledGraph.Iso.symm (SimpleGraph.LabeledGraph.Iso.ofEquiv
    (eP'.toEquiv.trans mid.symm) ?_ ?_)
  · intro u v
    change C.graph.Adj (mid.symm (eP' u)) (mid.symm (eP' v)) ↔ _
    rw [← eP'.map_adj_iff]
    cases eP' u <;> cases eP' v
    · rw [partitionEquiv_symm_inl, partitionEquiv_symm_inl,
        SimpleGraph.LabeledGraph.par_adj_inl, ← eC₁.map_adj_iff]; rfl
    · rw [partitionEquiv_symm_inl, partitionEquiv_symm_inr]
      exact iff_of_false (hNoEdge _ _) (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
    · rw [partitionEquiv_symm_inr, partitionEquiv_symm_inl]
      exact iff_of_false (fun h ↦ hNoEdge _ _ h.symm)
        (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
    · rw [partitionEquiv_symm_inr, partitionEquiv_symm_inr,
        SimpleGraph.LabeledGraph.par_adj_inr, ← eC₂.map_adj_iff]; rfl
  · intro u
    change C.toLabeledGraph.label (mid.symm (eP' u)) = _
    rw [← eP'.map_label]
    cases eP' u
    · rw [partitionEquiv_symm_inl, SimpleGraph.LabeledGraph.par_label_inl, ← eC₁.map_label]; rfl
    · rw [partitionEquiv_symm_inr, SimpleGraph.LabeledGraph.par_label_inr, ← eC₂.map_label]; rfl

private noncomputable def iso_tens_induce_partition (C : Graph) (U : Set (Fin C.card))
    [DecidablePred (· ∈ U)]
    (hAllEdge : ∀ (c₁ : Fin (C.induce U).card) (c₂ : Fin (C.induce Uᶜ).card),
      C.graph.Adj ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) c₁).1
        ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ) c₂).1) :
    GraphIso C (tensGraph (C.induce U) (C.induce Uᶜ)) := by
  let eC₁ := SimpleGraph.FinVertexLabeledGraph.induceIso C U
  let eC₂ := SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ
  let eT' := SimpleGraph.FinVertexLabeledGraph.tensIso (C.induce U) (C.induce Uᶜ)
  let mid := partitionEquiv C U
  refine SimpleGraph.LabeledGraph.Iso.symm (SimpleGraph.LabeledGraph.Iso.ofEquiv
    (eT'.toEquiv.trans mid.symm) ?_ ?_)
  · intro u v
    change C.graph.Adj (mid.symm (eT' u)) (mid.symm (eT' v)) ↔ _
    rw [← eT'.map_adj_iff]
    cases eT' u <;> cases eT' v
    · rw [partitionEquiv_symm_inl, partitionEquiv_symm_inl,
        SimpleGraph.LabeledGraph.tens_adj_inl, ← eC₁.map_adj_iff]; rfl
    · rw [partitionEquiv_symm_inl, partitionEquiv_symm_inr]
      exact iff_of_true (hAllEdge _ _) (SimpleGraph.LabeledGraph.tens_adj_inl_inr _ _ _ _)
    · rw [partitionEquiv_symm_inr, partitionEquiv_symm_inl]
      exact iff_of_true (hAllEdge _ _).symm (SimpleGraph.LabeledGraph.tens_adj_inr_inl _ _ _ _)
    · rw [partitionEquiv_symm_inr, partitionEquiv_symm_inr,
        SimpleGraph.LabeledGraph.tens_adj_inr, ← eC₂.map_adj_iff]; rfl
  · intro u
    change C.toLabeledGraph.label (mid.symm (eT' u)) = _
    rw [← eT'.map_label]
    cases eT' u
    · rw [partitionEquiv_symm_inl, SimpleGraph.LabeledGraph.tens_label_inl, ← eC₁.map_label]; rfl
    · rw [partitionEquiv_symm_inr, SimpleGraph.LabeledGraph.tens_label_inr, ← eC₂.map_label]; rfl

private noncomputable def iso_plug_par_partition (C A : Graph)
    (S U : Set (Fin C.card)) [DecidablePred (· ∈ U)]
    (hNoEdge : ∀ (c₁ : Fin (C.induce U).card) (c₂ : Fin (C.induce Uᶜ).card),
      ¬ C.graph.Adj ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) c₁).1
        ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ) c₂).1)
    (hS_sub : S ⊆ U) :
    GraphIso (contextPlug C S A)
      (parGraph (contextPlug (C.induce U)
        {u | ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) u).1 ∈ S} A) (C.induce Uᶜ)) := by
  let C₁ := C.induce U
  let C₂ := C.induce Uᶜ
  let eC₁ := SimpleGraph.FinVertexLabeledGraph.induceIso C U
  let eC₂ := SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ
  let S₁ : Set (Fin C₁.card) := {u | (eC₁ u).1 ∈ S}
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso C S A
  let ePl1 := SimpleGraph.FinVertexLabeledGraph.plugIso C₁ S₁ A
  let ePar1 := SimpleGraph.FinVertexLabeledGraph.parIso (contextPlug C₁ S₁ A) C₂
  let mid : Fin C.card ⊕ Fin A.card ≃ (Fin C₁.card ⊕ Fin A.card) ⊕ Fin C₂.card :=
    ((partitionEquiv C U).sumCongr (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))
  let eqv := ePlug.toEquiv.trans
    (mid.trans ((Equiv.sumCongr ePl1.toEquiv.symm (Equiv.refl _)).trans ePar1.toEquiv.symm))
  have hback : ∀ u, ePlug (eqv.symm u) = match ePar1 u with
      | .inl w => match ePl1 w with
        | .inl c₁ => .inl (eC₁ c₁).1
        | .inr a => .inr a
      | .inr c₂ => .inl (eC₂ c₂).1 := fun u ↦ by
    change ePlug (ePlug.symm (mid.symm (Sum.map ePl1 id (ePar1 u)))) = _
    rw [ePlug.apply_symm_apply]
    cases ePar1 u with
    | inl w => dsimp only; rw [Sum.map_inl]; cases ePl1 w <;> rfl
    | inr c₂ => rfl
  refine SimpleGraph.LabeledGraph.Iso.symm (SimpleGraph.LabeledGraph.Iso.ofEquiv eqv.symm ?_ ?_)
  · intro u v
    rw [← ePlug.map_adj_iff, hback u, hback v, ← ePar1.map_adj_iff]
    cases ePar1 u with
    | inl wu =>
      cases ePar1 v with
      | inl wv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.par_adj_inl, ← ePl1.map_adj_iff]
        cases ePl1 wu <;> cases ePl1 wv <;> dsimp only
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eC₁.map_adj_iff]; rfl
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr]; rfl
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl]; rfl
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      | inr c₂v =>
        dsimp only
        refine iff_of_false ?_ (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
        cases ePl1 wu with
        | inl c₁u =>
          dsimp only; rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact hNoEdge c₁u c₂v
        | inr au =>
          dsimp only; rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          exact fun hmem ↦ (eC₂ c₂v).2 (hS_sub hmem)
    | inr c₂u =>
      cases ePar1 v with
      | inl wv =>
        dsimp only
        refine iff_of_false ?_ (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
        cases ePl1 wv with
        | inl c₁v =>
          dsimp only; rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          exact fun h ↦ hNoEdge c₁v c₂u h.symm
        | inr av =>
          dsimp only; rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          exact fun hmem ↦ (eC₂ c₂u).2 (hS_sub hmem)
      | inr c₂v =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.par_adj_inr,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eC₂.map_adj_iff]; rfl
  · intro u
    rw [← ePlug.map_label, hback u, ← ePar1.map_label]
    cases ePar1 u with
    | inl w =>
      dsimp only
      rw [SimpleGraph.LabeledGraph.par_label_inl, ← ePl1.map_label]
      cases ePl1 w with
      | inl c₁ =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.plug_label_inl,
          SimpleGraph.LabeledGraph.plug_label_inl, ← eC₁.map_label]; rfl
      | inr a => rfl
    | inr c₂ =>
      dsimp only
      rw [SimpleGraph.LabeledGraph.par_label_inr,
        SimpleGraph.LabeledGraph.plug_label_inl, ← eC₂.map_label]; rfl

private noncomputable def iso_plug_tens_partition (C A : Graph)
    (S U : Set (Fin C.card)) [DecidablePred (· ∈ U)]
    (hAllEdge : ∀ (c₁ : Fin (C.induce U).card) (c₂ : Fin (C.induce Uᶜ).card),
      C.graph.Adj ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) c₁).1
        ((SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ) c₂).1)
    (hU₂_sub_S : Uᶜ ⊆ S) :
    GraphIso (contextPlug C S A)
      (tensGraph (contextPlug (C.induce U)
        {u | ((SimpleGraph.FinVertexLabeledGraph.induceIso C U) u).1 ∈ S} A) (C.induce Uᶜ)) := by
  let C₁ := C.induce U
  let C₂ := C.induce Uᶜ
  let eC₁ := SimpleGraph.FinVertexLabeledGraph.induceIso C U
  let eC₂ := SimpleGraph.FinVertexLabeledGraph.induceIso C Uᶜ
  let S₁ : Set (Fin C₁.card) := {u | (eC₁ u).1 ∈ S}
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso C S A
  let ePl1 := SimpleGraph.FinVertexLabeledGraph.plugIso C₁ S₁ A
  let eTen1 := SimpleGraph.FinVertexLabeledGraph.tensIso (contextPlug C₁ S₁ A) C₂
  let mid : Fin C.card ⊕ Fin A.card ≃ (Fin C₁.card ⊕ Fin A.card) ⊕ Fin C₂.card :=
    ((partitionEquiv C U).sumCongr (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))
  let eqv := ePlug.toEquiv.trans
    (mid.trans ((Equiv.sumCongr ePl1.toEquiv.symm (Equiv.refl _)).trans eTen1.toEquiv.symm))
  have hback : ∀ u, ePlug (eqv.symm u) = match eTen1 u with
      | .inl w => match ePl1 w with
        | .inl c₁ => .inl (eC₁ c₁).1
        | .inr a => .inr a
      | .inr c₂ => .inl (eC₂ c₂).1 := fun u ↦ by
    change ePlug (ePlug.symm (mid.symm (Sum.map ePl1 id (eTen1 u)))) = _
    rw [ePlug.apply_symm_apply]
    cases eTen1 u with
    | inl w => dsimp only; rw [Sum.map_inl]; cases ePl1 w <;> rfl
    | inr c₂ => rfl
  refine SimpleGraph.LabeledGraph.Iso.symm (SimpleGraph.LabeledGraph.Iso.ofEquiv eqv.symm ?_ ?_)
  · intro u v
    rw [← ePlug.map_adj_iff, hback u, hback v, ← eTen1.map_adj_iff]
    cases eTen1 u with
    | inl wu =>
      cases eTen1 v with
      | inl wv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.tens_adj_inl, ← ePl1.map_adj_iff]
        cases ePl1 wu <;> cases ePl1 wv <;> dsimp only
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eC₁.map_adj_iff]; rfl
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr]; rfl
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl]; rfl
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      | inr c₂v =>
        dsimp only
        refine iff_of_true ?_ (SimpleGraph.LabeledGraph.tens_adj_inl_inr _ _ _ _)
        cases ePl1 wu with
        | inl c₁u =>
          dsimp only; rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact hAllEdge c₁u c₂v
        | inr au =>
          dsimp only; rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          exact hU₂_sub_S (eC₂ c₂v).2
    | inr c₂u =>
      cases eTen1 v with
      | inl wv =>
        dsimp only
        refine iff_of_true ?_ (SimpleGraph.LabeledGraph.tens_adj_inr_inl _ _ _ _)
        cases ePl1 wv with
        | inl c₁v =>
          dsimp only; rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact (hAllEdge c₁v c₂u).symm
        | inr av =>
          dsimp only; rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          exact hU₂_sub_S (eC₂ c₂u).2
      | inr c₂v =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.tens_adj_inr,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eC₂.map_adj_iff]; rfl
  · intro u
    rw [← ePlug.map_label, hback u, ← eTen1.map_label]
    cases eTen1 u with
    | inl w =>
      dsimp only
      rw [SimpleGraph.LabeledGraph.tens_label_inl, ← ePl1.map_label]
      cases ePl1 w with
      | inl c₁ =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.plug_label_inl,
          SimpleGraph.LabeledGraph.plug_label_inl, ← eC₁.map_label]; rfl
      | inr a => rfl
    | inr c₂ =>
      dsimp only
      rw [SimpleGraph.LabeledGraph.tens_label_inr,
        SimpleGraph.LabeledGraph.plug_label_inl, ← eC₂.map_label]; rfl

private theorem lem_switch_deri_plug_par_step {k : ℕ} {C : Graph} {S : Set (Fin C.card)} {A : Graph}
    (hk : C.card = k) (hA : 0 < A.card) (hCog : IsCograph (contextPlug C S A))
    (ih : ∀ m < k, ∀ (C' : Graph) (S' : Set (Fin C'.card)) (A' : Graph),
      C'.card = m → 0 < A'.card → IsCograph (contextPlug C' S' A') →
      Derives {swir} (contextPlug C' S' A') (parGraph C' A'))
    {G₁ G₂ : Graph} (hG₂pos : 0 < G₂.card)
    (eG : GraphIso (contextPlug C S A) (parGraph G₁ G₂))
    (hInL : ∀ a : Fin A.card,
      ∃ x, SimpleGraph.FinVertexLabeledGraph.parIso G₁ G₂
        (eG ((SimpleGraph.FinVertexLabeledGraph.plugIso C S A).symm (.inr a))) = .inl x) :
    Derives {swir} (contextPlug C S A) (parGraph C A) := by
  classical
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso C S A
  let eP := SimpleGraph.FinVertexLabeledGraph.parIso G₁ G₂
  let U₁ : Set (Fin C.card) := {c | ∃ x, eP (eG (ePlug.symm (.inl c))) = .inl x}
  let C₁ := C.induce U₁
  let C₂ := C.induce U₁ᶜ
  let eC₁ := SimpleGraph.FinVertexLabeledGraph.induceIso C U₁
  let eC₂ := SimpleGraph.FinVertexLabeledGraph.induceIso C U₁ᶜ
  let S₁ : Set (Fin C₁.card) := {u | (eC₁ u).1 ∈ S}
  have hC₂_pos : 0 < C₂.card := by
    let v := eG.symm (eP.symm (.inr ⟨0, hG₂pos⟩))
    cases hv : ePlug v with
    | inr a =>
      obtain ⟨x, hx⟩ := hInL a
      have hv' : v = ePlug.symm (.inr a) :=
        ePlug.injective (hv.trans (ePlug.apply_symm_apply _).symm)
      rw [← hv', eG.apply_symm_apply, eP.apply_symm_apply] at hx; cases hx
    | inl c =>
      have hcU : c ∈ U₁ᶜ := by
        rintro ⟨x, hx⟩
        have hv' : v = ePlug.symm (.inl c) :=
          ePlug.injective (hv.trans (ePlug.apply_symm_apply _).symm)
        rw [← hv', eG.apply_symm_apply, eP.apply_symm_apply] at hx; cases hx
      exact Fin.pos (eC₂.symm ⟨c, hcU⟩)
  have hNoEdge : ∀ (c₁ : Fin C₁.card) (c₂ : Fin C₂.card),
      ¬ C.graph.Adj (eC₁ c₁).1 (eC₂ c₂).1 := fun c₁ c₂ hadj ↦ by
    obtain ⟨x, hx⟩ := (eC₁ c₁).2
    cases h2 : eP (eG (ePlug.symm (.inl (eC₂ c₂).1))) with
    | inl x' => exact (eC₂ c₂).2 ⟨x', h2⟩
    | inr y' =>
      have hp : (parGraph G₁ G₂).graph.Adj (eG (ePlug.symm (.inl (eC₁ c₁).1)))
          (eG (ePlug.symm (.inl (eC₂ c₂).1))) := by
        rw [eG.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
          ePlug.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
        exact hadj
      rw [← eP.map_adj_iff, hx, h2] at hp; simp at hp
  have hC_iso : GraphIso C (parGraph C₁ C₂) := iso_par_induce_partition C U₁ hNoEdge
  have hC₁_lt : C₁.card < k := by
    have hc : C.card = C₁.card + C₂.card := by
      have := Fintype.card_congr hC_iso.toEquiv
      simp only [Fintype.card_fin] at this
      exact this.trans (SimpleGraph.FinVertexLabeledGraph.par_card C₁ C₂)
    omega
  have hS_sub : S ⊆ U₁ := fun c hc ↦ by
    cases h2 : eP (eG (ePlug.symm (.inl c))) with
    | inl x => exact ⟨x, h2⟩
    | inr y =>
      obtain ⟨x, hx⟩ := hInL ⟨0, hA⟩
      have hadj : (parGraph G₁ G₂).graph.Adj (eG (ePlug.symm (.inl c)))
          (eG (ePlug.symm (.inr ⟨0, hA⟩))) := by
        rw [eG.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
          ePlug.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        exact hc
      rw [← eP.map_adj_iff, h2, hx] at hadj; simp at hadj
  have hPlug_iso : GraphIso (contextPlug C S A) (parGraph (contextPlug C₁ S₁ A) C₂) :=
    iso_plug_par_partition C A S U₁ hNoEdge hS_sub
  have hCog1 : IsCograph (contextPlug C₁ S₁ A) :=
    isCograph_par_left (isCograph_of_graphEquiv ⟨hPlug_iso⟩ hCog)
  have hIH := ih C₁.card hC₁_lt C₁ S₁ A rfl hA hCog1
  refine derives_swir_trans (derives_swir_of_iso hPlug_iso) ?_
  refine derives_swir_trans
    (derives_swir_parCongr hIH
      (derives_swir_of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.refl C₂))) ?_
  exact derives_swir_of_iso
    ((SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc).trans
      ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl C₁)
          (SimpleGraph.FinVertexLabeledGraph.Iso.parComm)).trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc).symm.trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr hC_iso.symm
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl A)))))

private theorem lem_switch_deri_plug_tens_step {k : ℕ} {C : Graph} {S : Set (Fin C.card)}
    {A : Graph} (hk : C.card = k) (hA : 0 < A.card) (hCog : IsCograph (contextPlug C S A))
    (ih : ∀ m < k, ∀ (C' : Graph) (S' : Set (Fin C'.card)) (A' : Graph),
      C'.card = m → 0 < A'.card → IsCograph (contextPlug C' S' A') →
      Derives {swir} (contextPlug C' S' A') (parGraph C' A'))
    {G₁ G₂ : Graph} (hG₂pos : 0 < G₂.card)
    (eG : GraphIso (contextPlug C S A) (tensGraph G₁ G₂))
    (hInL : ∀ a : Fin A.card,
      ∃ x, SimpleGraph.FinVertexLabeledGraph.tensIso G₁ G₂
        (eG ((SimpleGraph.FinVertexLabeledGraph.plugIso C S A).symm (.inr a))) = .inl x) :
    Derives {swir} (contextPlug C S A) (parGraph C A) := by
  classical
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso C S A
  let eT := SimpleGraph.FinVertexLabeledGraph.tensIso G₁ G₂
  let U₁ : Set (Fin C.card) := {c | ∃ x, eT (eG (ePlug.symm (.inl c))) = .inl x}
  let C₁ := C.induce U₁
  let C₂ := C.induce U₁ᶜ
  let eC₁ := SimpleGraph.FinVertexLabeledGraph.induceIso C U₁
  let eC₂ := SimpleGraph.FinVertexLabeledGraph.induceIso C U₁ᶜ
  let S₁ : Set (Fin C₁.card) := {u | (eC₁ u).1 ∈ S}
  have hC₂_pos : 0 < C₂.card := by
    let v := eG.symm (eT.symm (.inr ⟨0, hG₂pos⟩))
    cases hv : ePlug v with
    | inr a =>
      obtain ⟨x, hx⟩ := hInL a
      have hv' : v = ePlug.symm (.inr a) :=
        ePlug.injective (hv.trans (ePlug.apply_symm_apply _).symm)
      rw [← hv', eG.apply_symm_apply, eT.apply_symm_apply] at hx; cases hx
    | inl c =>
      have hcU : c ∈ U₁ᶜ := by
        rintro ⟨x, hx⟩
        have hv' : v = ePlug.symm (.inl c) :=
          ePlug.injective (hv.trans (ePlug.apply_symm_apply _).symm)
        rw [← hv', eG.apply_symm_apply, eT.apply_symm_apply] at hx; cases hx
      exact Fin.pos (eC₂.symm ⟨c, hcU⟩)
  have hU₂_sub_S : U₁ᶜ ⊆ S := fun c hc ↦ by
    cases h2 : eT (eG (ePlug.symm (.inl c))) with
    | inl x => exact False.elim (hc ⟨x, h2⟩)
    | inr y =>
      obtain ⟨x, hx⟩ := hInL ⟨0, hA⟩
      have hadj : (tensGraph G₁ G₂).graph.Adj (eG (ePlug.symm (.inl c)))
          (eG (ePlug.symm (.inr ⟨0, hA⟩))) := by
        rw [← eT.map_adj_iff, h2, hx]; simp
      rwa [eG.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
        ePlug.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inr] at hadj
  have hAllEdge : ∀ (c₁ : Fin C₁.card) (c₂ : Fin C₂.card),
      C.graph.Adj (eC₁ c₁).1 (eC₂ c₂).1 := fun c₁ c₂ ↦ by
    obtain ⟨x, hx⟩ := (eC₁ c₁).2
    cases h2 : eT (eG (ePlug.symm (.inl (eC₂ c₂).1))) with
    | inl x' => exact False.elim ((eC₂ c₂).2 ⟨x', h2⟩)
    | inr y' =>
      have ht : (tensGraph G₁ G₂).graph.Adj (eG (ePlug.symm (.inl (eC₁ c₁).1)))
          (eG (ePlug.symm (.inl (eC₂ c₂).1))) := by
        rw [← eT.map_adj_iff, hx, h2]; simp
      rwa [eG.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
        ePlug.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inl] at ht
  have hC_iso : GraphIso C (tensGraph C₁ C₂) := iso_tens_induce_partition C U₁ hAllEdge
  have hC₁_lt : C₁.card < k := by
    have hc : C.card = C₁.card + C₂.card := by
      have := Fintype.card_congr hC_iso.toEquiv
      simp only [Fintype.card_fin] at this
      exact this.trans (SimpleGraph.FinVertexLabeledGraph.tens_card C₁ C₂)
    omega
  have hPlug_iso : GraphIso (contextPlug C S A) (tensGraph (contextPlug C₁ S₁ A) C₂) :=
    iso_plug_tens_partition C A S U₁ hAllEdge hU₂_sub_S
  have hCog1 : IsCograph (contextPlug C₁ S₁ A) :=
    isCograph_tens_left (isCograph_of_graphEquiv ⟨hPlug_iso⟩ hCog)
  have hIH := ih C₁.card hC₁_lt C₁ S₁ A rfl hA hCog1
  refine derives_swir_trans (derives_swir_of_iso hPlug_iso) ?_
  refine derives_swir_trans
    (derives_swir_tensCongr hIH
      (derives_swir_of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.refl C₂))) ?_
  refine derives_swir_trans (derives_swir_of_iso
    (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C₂))) ?_
  refine derives_swir_trans
    ⟨LinearLogic.OpenDeriv.step swir rfl (swir_iff.mpr ⟨A, C₁, C₂, rfl, rfl⟩)⟩ ?_
  exact derives_swir_of_iso
    ((SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr hC_iso.symm
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl A)))

private theorem lem_switch_deri_plug :
    ∀ (k : ℕ) (C : Graph) (S : Set (Fin C.card)) (A : Graph),
      C.card = k → 0 < A.card → IsCograph (contextPlug C S A) →
      Derives {swir} (contextPlug C S A) (parGraph C A) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C S A hk hA hCog
    by_cases hS : S.Nonempty
    · by_cases hSuniv : S = Set.univ
      · subst hSuniv
        exact derives_swir_trans
          (derives_swir_of_iso (tensGraph_eq_plug_univ C A).symm)
          (derives_swir_tens_to_par C A)
      · have hHpos : 0 < (contextPlug C S A).card := by
          change 0 < (SimpleGraph.FinVertexLabeledGraph.plug C S A).card
          rw [SimpleGraph.FinVertexLabeledGraph.plug_card]
          exact Nat.add_pos_right C.card hA
        let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso C S A
        have hCpos : 0 < C.card := by
          obtain ⟨c, _⟩ := hS; exact Fin.pos c
        have hHge2 : 2 ≤ (contextPlug C S A).card := by
          change 2 ≤ (SimpleGraph.FinVertexLabeledGraph.plug C S A).card
          rw [SimpleGraph.FinVertexLabeledGraph.plug_card]
          exact Nat.add_le_add hCpos hA
        rcases lem_newhope_exists (contextPlug C S A) hHpos with h1 | h2 | h3 | h4
        · rw [gallaiCase1_iff] at h1; omega
        · -- `contextPlug C S A ≅ parGraph H₁ H₂`: `c₀ ∈ S` forces `VA` into one side!
          obtain ⟨H₁, H₂, hH₁pos, hH₂pos, _, _, ⟨eH⟩⟩ := h2
          let ePar := SimpleGraph.FinVertexLabeledGraph.parIso H₁ H₂
          obtain ⟨c₀, hc₀⟩ := hS
          have hVA_side :
              (∀ a : Fin A.card, ∃ x, ePar (eH (ePlug.symm (.inr a))) = .inl x) ∨
              (∀ a : Fin A.card, ∃ y, ePar (eH (ePlug.symm (.inr a))) = .inr y) := by
            cases hc : ePar (eH (ePlug.symm (.inl c₀))) with
            | inl x₀ =>
              left; intro a
              have hadj : (parGraph H₁ H₂).graph.Adj (eH (ePlug.symm (.inl c₀)))
                  (eH (ePlug.symm (.inr a))) := by
                rw [eH.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
                  ePlug.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                exact hc₀
              rw [← ePar.map_adj_iff, hc] at hadj
              cases ha : ePar (eH (ePlug.symm (.inr a))) with
              | inl x => exact ⟨x, rfl⟩
              | inr y => rw [ha] at hadj; simp at hadj
            | inr y₀ =>
              right; intro a
              have hadj : (parGraph H₁ H₂).graph.Adj (eH (ePlug.symm (.inl c₀)))
                  (eH (ePlug.symm (.inr a))) := by
                rw [eH.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
                  ePlug.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                exact hc₀
              rw [← ePar.map_adj_iff, hc] at hadj
              cases ha : ePar (eH (ePlug.symm (.inr a))) with
              | inl x => rw [ha] at hadj; simp at hadj
              | inr y => exact ⟨y, rfl⟩
          rcases hVA_side with hL | hR
          · exact lem_switch_deri_plug_par_step hk hA hCog ih hH₂pos eH hL
          · exact lem_switch_deri_plug_par_step hk hA hCog ih hH₁pos
              (eH.trans SimpleGraph.FinVertexLabeledGraph.Iso.parComm) fun a ↦ by
                obtain ⟨y, hy⟩ := hR a
                refine ⟨y, ?_⟩
                change SimpleGraph.FinVertexLabeledGraph.parIso H₂ H₁
                  (SimpleGraph.FinVertexLabeledGraph.Iso.parComm (eH (ePlug.symm (.inr a)))) = _
                have hcomm : ∀ w, SimpleGraph.FinVertexLabeledGraph.parIso H₂ H₁
                    (SimpleGraph.FinVertexLabeledGraph.Iso.parComm w) =
                    (SimpleGraph.FinVertexLabeledGraph.parIso H₁ H₂ w).swap := fun w ↦ by
                  change (SimpleGraph.FinVertexLabeledGraph.parIso H₂ H₁)
                    ((SimpleGraph.FinVertexLabeledGraph.parIso H₂ H₁).symm
                      ((SimpleGraph.FinVertexLabeledGraph.parIso H₁ H₂ w).swap)) = _
                  rw [(SimpleGraph.FinVertexLabeledGraph.parIso H₂ H₁).apply_symm_apply]
                rw [hcomm, hy]; rfl
        · -- `contextPlug C S A ≅ tensGraph H₁ H₂`: `c₀ ∉ S` forces `VA` into one side!
          obtain ⟨H₁, H₂, hH₁pos, hH₂pos, _, _, ⟨eH⟩⟩ := h3
          let eTen := SimpleGraph.FinVertexLabeledGraph.tensIso H₁ H₂
          obtain ⟨c₀, hc₀⟩ : ∃ c : Fin C.card, c ∉ S := by
            by_contra hall; push Not at hall
            exact hSuniv (Set.eq_univ_iff_forall.mpr hall)
          have hVA_side :
              (∀ a : Fin A.card, ∃ x, eTen (eH (ePlug.symm (.inr a))) = .inl x) ∨
              (∀ a : Fin A.card, ∃ y, eTen (eH (ePlug.symm (.inr a))) = .inr y) := by
            cases hc : eTen (eH (ePlug.symm (.inl c₀))) with
            | inl x₀ =>
              left; intro a
              have hnot : ¬ (tensGraph H₁ H₂).graph.Adj (eH (ePlug.symm (.inl c₀)))
                  (eH (ePlug.symm (.inr a))) := by
                rw [eH.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
                  ePlug.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                exact hc₀
              rw [← eTen.map_adj_iff, hc] at hnot
              cases ha : eTen (eH (ePlug.symm (.inr a))) with
              | inl x => exact ⟨x, rfl⟩
              | inr y => rw [ha] at hnot; exact False.elim (hnot (by simp))
            | inr y₀ =>
              right; intro a
              have hnot : ¬ (tensGraph H₁ H₂).graph.Adj (eH (ePlug.symm (.inl c₀)))
                  (eH (ePlug.symm (.inr a))) := by
                rw [eH.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
                  ePlug.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                exact hc₀
              rw [← eTen.map_adj_iff, hc] at hnot
              cases ha : eTen (eH (ePlug.symm (.inr a))) with
              | inl x => rw [ha] at hnot; exact False.elim (hnot (by simp))
              | inr y => exact ⟨y, rfl⟩
          rcases hVA_side with hL | hR
          · exact lem_switch_deri_plug_tens_step hk hA hCog ih hH₂pos eH hL
          · exact lem_switch_deri_plug_tens_step hk hA hCog ih hH₁pos
              (eH.trans SimpleGraph.FinVertexLabeledGraph.Iso.tensComm) fun a ↦ by
                obtain ⟨y, hy⟩ := hR a
                refine ⟨y, ?_⟩
                change SimpleGraph.FinVertexLabeledGraph.tensIso H₂ H₁
                  (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm (eH (ePlug.symm (.inr a)))) = _
                have hcomm : ∀ w, SimpleGraph.FinVertexLabeledGraph.tensIso H₂ H₁
                    (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm w) =
                    (SimpleGraph.FinVertexLabeledGraph.tensIso H₁ H₂ w).swap := fun w ↦ by
                  change (SimpleGraph.FinVertexLabeledGraph.tensIso H₂ H₁)
                    ((SimpleGraph.FinVertexLabeledGraph.tensIso H₂ H₁).symm
                      ((SimpleGraph.FinVertexLabeledGraph.tensIso H₁ H₂ w).swap)) = _
                  rw [(SimpleGraph.FinVertexLabeledGraph.tensIso H₂ H₁).apply_symm_apply]
                rw [hcomm, hy]; rfl
        · -- `GallaiCase4` impossible on a cograph!
          exfalso
          obtain ⟨m, Q, F, hm4, hQ, hF, ⟨eQ⟩⟩ := h4
          have hconn : IsConnector Q (contextPlug C S A) :=
            IsConnector.prime_root hm4 hQ (fun i ↦ (hF i).1) ⟨eQ⟩ ⟨SimpleGraph.Iso.refl⟩
          have hm2 := (isCograph_iff_connectors_card_two _).mp hCog m Q hconn
          omega
    · have hSemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      subst hSemp
      exact derives_swir_of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet C A)

/-- Lemma `lem:switch-deri` (down direction, L4070): for cographs `A` and `B`, `ss↓` is derivable
using `sw` alone. -/
theorem lem_switch_deri_down {A B : Graph} (hA : IsCograph A) (_hB : IsCograph B)
    (h : ssdr A B) : Derives {swir} A B := by
  obtain ⟨C, S, X, _, hX, rfl, rfl⟩ := ssdr_iff.mp h
  exact lem_switch_deri_plug C.card C S X rfl hX hA

private theorem isCograph_dualGraph {A : Graph} (hA : IsCograph A) : IsCograph (dualGraph A) := by
  classical
  obtain ⟨φ, ⟨e⟩⟩ := (thm_cograph A).mpr hA
  have hdu : GraphIso (dualGraph φ.toGraph) (dualGraph A) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.dual atomDual e
  rw [← obs_deMorgan_formula φ] at hdu
  exact isCograph_of_graphEquiv ⟨hdu⟩ (LinearLogic.CographFormula.toGraph_isCograph φ.neg)

private theorem derives_swir_dual {X Y : Graph} (h : Derives {swir} X Y) :
    Derives {swir} (dualGraph Y) (dualGraph X) := by
  obtain ⟨d⟩ := h
  have hd := LinearLogic.OpenDeriv.dual atomDual_involutive d
  have hsub : ∀ {U V : Graph}, LinearLogic.OpenDeriv (LinearLogic.GraphRule.dual atomDual '' {swir})
      U V → Derives {swir} U V := by
    intro U V d'
    induction d' with
    | id G => exact ⟨LinearLogic.OpenDeriv.id G⟩
    | iso e => exact ⟨LinearLogic.OpenDeriv.iso e⟩
    | comp _ _ ih1 ih2 => exact derives_swir_trans ih1 ih2
    | compose Q _ ih => exact ⟨LinearLogic.OpenDeriv.compose Q (fun i ↦ Classical.choice (ih i))⟩
    | step r hr hab =>
      rcases hr with ⟨r0, hr0, rfl⟩
      rw [Set.mem_singleton_iff] at hr0; subst hr0
      obtain ⟨A, B, C, h1, h2⟩ := swir_iff.mp hab
      have he1 : GraphIso (dualGraph (parGraph A (tensGraph B C)))
          (tensGraph (parGraph (dualGraph C) (dualGraph B)) (dualGraph A)) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
          (SimpleGraph.FinVertexLabeledGraph.dual_par atomDual A (tensGraph B C))).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
              ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
                (SimpleGraph.FinVertexLabeledGraph.dual_tens atomDual B C)).trans
                SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)))
      have he2 : GraphIso (parGraph (dualGraph C) (tensGraph (dualGraph B) (dualGraph A)))
          (dualGraph (tensGraph (parGraph A B) C)) :=
        ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
            ((SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
                (SimpleGraph.FinVertexLabeledGraph.dual_par atomDual A B)).symm)).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
              (SimpleGraph.FinVertexLabeledGraph.dual_tens atomDual (parGraph A B) C)).symm))
      have hU : GraphIso _ (dualGraph (parGraph A (tensGraph B C))) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
          (SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive _)).symm.trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (congrArg dualGraph h2))
      have hV : GraphIso (dualGraph (tensGraph (parGraph A B) C)) _ :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (congrArg dualGraph h1.symm)).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
            (SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive _))
      exact derives_swir_trans (derives_swir_of_iso (hU.trans he1))
        (derives_swir_trans
          ⟨LinearLogic.OpenDeriv.step swir rfl
            (swir_iff.mpr ⟨dualGraph C, dualGraph B, dualGraph A, rfl, rfl⟩)⟩
          (derives_swir_of_iso (he2.trans hV)))
  exact hsub hd

/-- Lemma `lem:switch-deri` (up direction, L4070): for cographs `A` and `B`, `ss↑` is derivable
using `sw` alone. -/
theorem lem_switch_deri_up {A B : Graph} (hA : IsCograph A) (hB : IsCograph B)
    (h : ssur A B) : Derives {swir} A B := by
  have hdual : ssdr (dualGraph B) (dualGraph A) := by
    rw [← Rule.dual_ssdr] at h; exact h
  have hder := derives_swir_dual (lem_switch_deri_down (isCograph_dualGraph hB)
    (isCograph_dualGraph hA) hdual)
  exact derives_swir_trans
    (derives_swir_of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
      (SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive A)).symm)
    (derives_swir_trans hder (derives_swir_of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
      (SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive B))))

/-- Lemma `lem:switch-deri` (L4070): for cographs `A` and `B`, both `ss↓` and `ss↑` are derivable
in `{sw}`. -/
theorem lem_switch_deri {A B : Graph} (hA : IsCograph A) (hB : IsCograph B) :
    (ssdr A B → Derives {swir} A B) ∧ (ssur A B → Derives {swir} A B) :=
  ⟨lem_switch_deri_down hA hB, lem_switch_deri_up hA hB⟩


end

end Papers.arxiv_2012_01102
