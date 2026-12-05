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

public import Papers.arxiv_2012_01102.Part1_SplittingCore

/-!
# Connected-Par Decomposition, `ssdr` Context Absorption, and Atom-Splitting Classification

Decomposes `parGraph X Y ≃ parGraph B_G Z` when `Z` is nonempty and connected, provides the
two `ssdr` Case (c) context-absorption helpers (`ssdr_right_to_plug` and `ssdr_left_univ_to_plug`),
and proves the exhaustive bottommost-step classification `atom_step_classify` for
`lem:splitting:atom` (Section 6 / Appendix A of Acclavio, Horne, and Straßburger 2022). All
results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

public section

private theorem par_connected_subset_left {X Y B_G Z : Graph}
    (hZpos : 0 < Z.card) (hZconn : Z.graph.Connected)
    (e : GraphIso (parGraph X Y) (parGraph B_G Z))
    {x0 : Fin X.card}
    (h0 : SimpleGraph.FinVertexLabeledGraph.parIso X Y
      (e.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm (.inr ⟨0, hZpos⟩))) =
      .inl x0) :
    ∃ (X' : Graph) (eX : GraphIso X (parGraph X' Z)),
      GraphEquiv B_G (parGraph X' Y) ∧
      ∀ x : Fin X.card,
        (∃ z : Fin Z.card, SimpleGraph.FinVertexLabeledGraph.parIso X' Z (eX x) = .inr z) ↔
        (∃ z : Fin Z.card, SimpleGraph.FinVertexLabeledGraph.parIso B_G Z
          (e ((SimpleGraph.FinVertexLabeledGraph.parIso X Y).symm (.inl x))) = .inr z) := by
  classical
  let eXY := SimpleGraph.FinVertexLabeledGraph.parIso X Y
  let eBZ := SimpleGraph.FinVertexLabeledGraph.parIso B_G Z
  let z0 : Fin Z.card := ⟨0, hZpos⟩
  have hReachZ : ∀ z₁ z₂ : Fin Z.card,
      (parGraph X Y).graph.Reachable
        (e.symm (eBZ.symm (.inr z₁))) (e.symm (eBZ.symm (.inr z₂))) := by
    intro z₁ z₂
    obtain ⟨p⟩ := hZconn z₁ z₂
    have hp : (B_G.toLabeledGraph.par Z.toLabeledGraph).graph.Reachable (.inr z₁) (.inr z₂) :=
      ⟨p.map ⟨Sum.inr, fun hab ↦ hab⟩⟩
    exact (e.symm.toSimpleGraphIso.reachable_iff).mpr
      ((eBZ.symm.toSimpleGraphIso.reachable_iff).mpr hp)
  have hAllX : ∀ z : Fin Z.card, ∃ x : Fin X.card, eXY (e.symm (eBZ.symm (.inr z))) = .inl x := by
    intro z
    rcases hz : eXY (e.symm (eBZ.symm (.inr z))) with x | y
    · exact ⟨x, rfl⟩
    · exfalso
      have hr := hReachZ z0 z
      rw [show e.symm (eBZ.symm (.inr z0)) = eXY.symm (.inl x0) by rw [← h0, eXY.symm_apply_apply],
        show e.symm (eBZ.symm (.inr z)) =
          eXY.symm (.inr y) by rw [← hz, eXY.symm_apply_apply]] at hr
      exact not_par_reachable_inl_inr X Y x0 y hr
  let U_Z : Set (Fin X.card) := {x | ∃ z : Fin Z.card, eBZ (e (eXY.symm (.inl x))) = .inr z}
  have hUZ_noCross : ∀ x₁ ∈ U_Z, ∀ x₂ ∉ U_Z, ¬X.graph.Adj x₁ x₂ := by
    intro x₁ ⟨z₁, hz₁⟩ x₂ hx₂ hadj
    have h' : (B_G.toLabeledGraph.par Z.toLabeledGraph).graph.Adj
        (eBZ (e (eXY.symm (.inl x₁)))) (eBZ (e (eXY.symm (.inl x₂)))) := by
      rw [eBZ.map_adj_iff, e.map_adj_iff, eXY.symm.map_adj_iff]; exact hadj
    rw [hz₁] at h'
    rcases hx₂' : eBZ (e (eXY.symm (.inl x₂))) with bg | z₂
    · rw [hx₂'] at h'; simp [SimpleGraph.LabeledGraph.par_graph] at h'
    · exact hx₂ ⟨z₂, hx₂'⟩
  let X' : Graph := X.induce U_Zᶜ
  let XZ : Graph := X.induce U_Z
  let eX' := SimpleGraph.FinVertexLabeledGraph.induceIso X U_Zᶜ
  let eXZ := SimpleGraph.FinVertexLabeledGraph.induceIso X U_Z
  let fZ : Fin Z.card → {x : Fin X.card // x ∈ U_Z} := fun z ↦
    match h : eXY (e.symm (eBZ.symm (.inr z))) with
    | .inl x => ⟨x, ⟨z, by rw [← h, eXY.symm_apply_apply, e.apply_symm_apply,
      eBZ.apply_symm_apply]⟩⟩
    | .inr y => absurd (by rcases hAllX z with ⟨x, hx⟩; rw [h] at hx; cases hx) False.elim
  let gZ : {x : Fin X.card // x ∈ U_Z} → Fin Z.card := fun x ↦
    match h : eBZ (e (eXY.symm (.inl x.1))) with
    | .inl bg => absurd (by rcases x.2 with ⟨z, hz⟩; rw [h] at hz; cases hz) False.elim
    | .inr z => z
  have hfZ_eq : ∀ z : Fin Z.card, eXY.symm (.inl (fZ z).1) = e.symm (eBZ.symm (.inr z)) := by
    intro z; dsimp only [fZ]
    split
    · rename_i x hx; rw [← hx, eXY.symm_apply_apply]
    · rename_i y hy; rcases hAllX z with ⟨x, hx⟩; rw [hy] at hx; cases hx
  have hLeftZ : Function.LeftInverse gZ fZ := by
    intro z; dsimp only [gZ]
    split
    · rename_i bg hbg; rw [hfZ_eq z, e.apply_symm_apply, eBZ.apply_symm_apply] at hbg; cases hbg
    · rename_i z' hz'
      rw [hfZ_eq z, e.apply_symm_apply, eBZ.apply_symm_apply] at hz'; exact (Sum.inr.inj hz').symm
  have hRightZ : Function.RightInverse gZ fZ := by
    rintro ⟨x, hx⟩; apply Subtype.ext; dsimp only [gZ]
    split
    · rename_i bg hbg; rcases hx with ⟨z, hz⟩; rw [hbg] at hz; cases hz
    · rename_i z hz
      have hEq : e.symm (eBZ.symm (.inr z)) = eXY.symm (.inl x) := by
        rw [← hz, eBZ.symm_apply_apply, e.symm_apply_apply]
      have h2 := hfZ_eq z
      rw [hEq] at h2
      exact Sum.inl.inj (eXY.symm.injective h2)
  let eXZ_Z : GraphIso XZ Z :=
    eXZ.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fZ, gZ, hLeftZ, hRightZ⟩
      (fun {z₁ z₂} ↦ by
        change X.graph.Adj (fZ z₁).1 (fZ z₂).1 ↔ Z.graph.Adj z₁ z₂
        have h1 : X.graph.Adj (fZ z₁).1 (fZ z₂).1 ↔
            (X.toLabeledGraph.par Y.toLabeledGraph).graph.Adj
              (.inl (fZ z₁).1) (.inl (fZ z₂).1) := Iff.rfl
        rw [h1, ← eXY.symm.map_adj_iff, hfZ_eq z₁, hfZ_eq z₂,
          e.symm.map_adj_iff, eBZ.symm.map_adj_iff]
        rfl)
      (fun z ↦ by
        change X.label (fZ z).1 = Z.label z
        have hl1 : X.label (fZ z).1 = (parGraph X Y).label (eXY.symm (.inl (fZ z).1)) :=
          (eXY.symm.map_label (.inl (fZ z).1)).symm
        have hl2 : (parGraph X Y).label (e.symm (eBZ.symm (.inr z))) =
            (parGraph B_G Z).label (eBZ.symm (.inr z)) :=
          graphIso_map_label e.symm (eBZ.symm (.inr z))
        have hl3 : (parGraph B_G Z).label (eBZ.symm (.inr z)) = Z.label z :=
          eBZ.symm.map_label (.inr z)
        rw [hl1, hfZ_eq z, hl2, hl3])).symm
  let eX : GraphIso X (parGraph X' Z) :=
    (isoParOfNoCrossEdges X U_Z hUZ_noCross).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.parComm.trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl X') eXZ_Z))
  let fBG : Fin B_G.card → Fin X'.card ⊕ Fin Y.card := fun bg ↦
    match h : eXY (e.symm (eBZ.symm (.inl bg))) with
    | .inl x => .inl (eX'.symm ⟨x, by
        rintro ⟨z, hz⟩
        have hEq : eXY.symm (.inl x) = e.symm (eBZ.symm (.inl bg)) := by
          rw [← h, eXY.symm_apply_apply]
        rw [hEq, e.apply_symm_apply, eBZ.apply_symm_apply] at hz; cases hz⟩)
    | .inr y => .inr y
  let gBG : Fin X'.card ⊕ Fin Y.card → Fin B_G.card := fun u ↦
    match u with
    | .inl x' =>
        match h : eBZ (e (eXY.symm (.inl (eX' x').1))) with
        | .inl bg => bg
        | .inr z => absurd ⟨z, h⟩ (eX' x').2
    | .inr y =>
        match h : eBZ (e (eXY.symm (.inr y))) with
        | .inl bg => bg
        | .inr z => absurd (by
            obtain ⟨x, hx⟩ := hAllX z
            have hEq : eXY.symm (.inr y) = e.symm (eBZ.symm (.inr z)) := by
              rw [← h, eBZ.symm_apply_apply, e.symm_apply_apply]
            rw [← hEq, eXY.apply_symm_apply] at hx; cases hx) False.elim
  have hfBG_eq : ∀ bg : Fin B_G.card,
      eXY (e.symm (eBZ.symm (.inl bg))) = Sum.map (fun u ↦ (eX' u).1) id (fBG bg) := by
    intro bg; dsimp only [fBG]
    split
    · rename_i x hx; simp only [Sum.map_inl, eX'.apply_symm_apply]; exact hx
    · rename_i y hy; exact hy
  have hLeftBG : Function.LeftInverse gBG fBG := by
    intro bg; dsimp only [fBG]
    split
    · rename_i x hx
      dsimp only [gBG]
      have hEq : ∀ (hmem : x ∈ U_Zᶜ),
          eXY.symm (.inl (eX' (eX'.symm ⟨x, hmem⟩)).1) = e.symm (eBZ.symm (.inl bg)) := by
        intro _; rw [eX'.apply_symm_apply, ← hx, eXY.symm_apply_apply]
      split
      · rename_i bg' hbg'
        rw [hEq, e.apply_symm_apply, eBZ.apply_symm_apply] at hbg'; exact (Sum.inl.inj hbg').symm
      · rename_i z hz; rw [hEq, e.apply_symm_apply, eBZ.apply_symm_apply] at hz; cases hz
    · rename_i y hy
      dsimp only [gBG]
      have hEq : eXY.symm (.inr y) = e.symm (eBZ.symm (.inl bg)) := by
        rw [← hy, eXY.symm_apply_apply]
      split
      · rename_i bg' hbg'
        rw [hEq, e.apply_symm_apply, eBZ.apply_symm_apply] at hbg'; exact (Sum.inl.inj hbg').symm
      · rename_i z hz; rw [hEq, e.apply_symm_apply, eBZ.apply_symm_apply] at hz; cases hz
  have hRightBG : Function.RightInverse gBG fBG := by
    rintro (x' | y)
    · dsimp only [gBG]
      split
      · rename_i bg hbg
        have hEq : e.symm (eBZ.symm (.inl bg)) = eXY.symm (.inl (eX' x').1) := by
          rw [← hbg, eBZ.symm_apply_apply, e.symm_apply_apply]
        dsimp only [fBG]
        split
        · rename_i x hx
          rw [hEq, eXY.apply_symm_apply] at hx
          congr 1; apply eX'.injective; rw [eX'.apply_symm_apply]
          exact Subtype.ext (Sum.inl.inj hx).symm
        · rename_i y hy; rw [hEq, eXY.apply_symm_apply] at hy; cases hy
      · rename_i z hz; exact absurd ⟨z, hz⟩ (eX' x').2
    · dsimp only [gBG]
      split
      · rename_i bg hbg
        have hEq : e.symm (eBZ.symm (.inl bg)) = eXY.symm (.inr y) := by
          rw [← hbg, eBZ.symm_apply_apply, e.symm_apply_apply]
        dsimp only [fBG]
        split
        · rename_i x hx; rw [hEq, eXY.apply_symm_apply] at hx; cases hx
        · rename_i y' hy'
          rw [hEq, eXY.apply_symm_apply] at hy'
          exact congrArg Sum.inr (Sum.inr.inj hy').symm
      · rename_i z hz
        obtain ⟨x, hx⟩ := hAllX z
        have hEq : eXY.symm (.inr y) = e.symm (eBZ.symm (.inr z)) := by
          rw [← hz, eBZ.symm_apply_apply, e.symm_apply_apply]
        rw [← hEq, eXY.apply_symm_apply] at hx; cases hx
  let eBG_iso : GraphIso B_G (parGraph X' Y) :=
    (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fBG, gBG, hLeftBG, hRightBG⟩
      (fun {b₁ b₂} ↦ by
        change (X'.toLabeledGraph.par Y.toLabeledGraph).graph.Adj (fBG b₁) (fBG b₂) ↔
          B_G.graph.Adj b₁ b₂
        have hBadj : B_G.graph.Adj b₁ b₂ ↔
            (X.toLabeledGraph.par Y.toLabeledGraph).graph.Adj
              (eXY (e.symm (eBZ.symm (.inl b₁)))) (eXY (e.symm (eBZ.symm (.inl b₂)))) := by
          rw [eXY.map_adj_iff, e.symm.map_adj_iff, eBZ.symm.map_adj_iff]; rfl
        rw [hBadj, hfBG_eq b₁, hfBG_eq b₂]
        rcases fBG b₁ with u₁ | y₁ <;> rcases fBG b₂ with u₂ | y₂
        · change X'.graph.Adj u₁ u₂ ↔ X.graph.Adj (eX' u₁).1 (eX' u₂).1
          rw [← eX'.map_adj_iff]; rfl
        · rfl
        · rfl
        · rfl)
      (fun bg ↦ by
        change (X'.toLabeledGraph.par Y.toLabeledGraph).label (fBG bg) = B_G.label bg
        have hl : B_G.label bg =
            (X.toLabeledGraph.par Y.toLabeledGraph).label (eXY (e.symm (eBZ.symm (.inl bg)))) := by
          rw [eXY.map_label, e.symm.map_label, eBZ.symm.map_label]; rfl
        rw [hl, hfBG_eq bg]
        rcases fBG bg with u | y
        · exact (eX'.map_label u).symm
        · rfl)).trans (SimpleGraph.FinVertexLabeledGraph.parIso X' Y).symm
  refine ⟨X', eX, ⟨eBG_iso⟩, fun x ↦ ?_⟩
  have hParX : SimpleGraph.FinVertexLabeledGraph.parIso X' Z (eX x) =
      Sum.map id eXZ_Z.toSimpleGraphIso
        (SimpleGraph.FinVertexLabeledGraph.parIso XZ X'
          (isoParOfNoCrossEdges X U_Z hUZ_noCross x)).swap := by
    simp only [eX, SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply,
      parIso_parCongr_apply, parIso_parComm_apply]; rfl
  rw [hParX]
  by_cases hx : x ∈ U_Z
  · rw [parIso_isoParOfNoCrossEdges_of_mem hUZ_noCross hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ ⟨_, rfl⟩⟩
  · rw [parIso_isoParOfNoCrossEdges_of_not_mem hUZ_noCross hx]
    exact ⟨fun ⟨_, h⟩ ↦ (by cases h), fun h ↦ absurd h hx⟩

/-- Given `e : GraphIso (parGraph X Y) (parGraph B_G Z)` where `Z` is nonempty and connected,
`Z` lies entirely inside `X` or entirely inside `Y`, giving a decomposition of `X` or `Y`
preserving all vertices of the other side. -/
theorem par_connected_subset_of_par_iso {X Y B_G Z : Graph}
    (hZpos : 0 < Z.card) (hZconn : Z.graph.Connected)
    (e : GraphIso (parGraph X Y) (parGraph B_G Z)) :
    (∃ (X' : Graph) (eX : GraphIso X (parGraph X' Z)),
      GraphEquiv B_G (parGraph X' Y) ∧
      ∀ x : Fin X.card,
        (∃ z : Fin Z.card, SimpleGraph.FinVertexLabeledGraph.parIso X' Z (eX x) = .inr z) ↔
        (∃ z : Fin Z.card, SimpleGraph.FinVertexLabeledGraph.parIso B_G Z
          (e ((SimpleGraph.FinVertexLabeledGraph.parIso X Y).symm (.inl x))) = .inr z)) ∨
    (∃ (Y' : Graph) (eY : GraphIso Y (parGraph Y' Z)),
      GraphEquiv B_G (parGraph X Y') ∧
      ∀ y : Fin Y.card,
        (∃ z : Fin Z.card, SimpleGraph.FinVertexLabeledGraph.parIso Y' Z (eY y) = .inr z) ↔
        (∃ z : Fin Z.card, SimpleGraph.FinVertexLabeledGraph.parIso B_G Z
          (e ((SimpleGraph.FinVertexLabeledGraph.parIso X Y).symm (.inr y))) = .inr z)) := by
  classical
  rcases h0 : SimpleGraph.FinVertexLabeledGraph.parIso X Y
      (e.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm (.inr ⟨0, hZpos⟩))) with
    x0 | y0
  · exact Or.inl (par_connected_subset_left hZpos hZconn e h0)
  · right
    let e' : GraphIso (parGraph Y X) (parGraph B_G Z) :=
      SimpleGraph.FinVertexLabeledGraph.Iso.parComm.trans e
    have h0' : SimpleGraph.FinVertexLabeledGraph.parIso Y X
        (e'.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm (.inr ⟨0, hZpos⟩))) =
        .inl y0 := by
      have hsym : e'.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm (.inr ⟨0,
        hZpos⟩)) =
          SimpleGraph.FinVertexLabeledGraph.Iso.parComm
            (e.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm (.inr ⟨0, hZpos⟩))) := by
        apply e'.injective
        rw [e'.apply_symm_apply]
        symm
        change e (SimpleGraph.FinVertexLabeledGraph.Iso.parComm
          (SimpleGraph.FinVertexLabeledGraph.Iso.parComm
            (e.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm (.inr ⟨0, hZpos⟩))))) = _
        have hinv : SimpleGraph.FinVertexLabeledGraph.Iso.parComm
            (SimpleGraph.FinVertexLabeledGraph.Iso.parComm
              (e.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm (.inr ⟨0, hZpos⟩)))) =
            e.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm (.inr ⟨0, hZpos⟩)) := by
          apply (SimpleGraph.FinVertexLabeledGraph.parIso X Y).injective
          rw [parIso_parComm_apply, parIso_parComm_apply, Sum.swap_swap]
        rw [hinv, e.apply_symm_apply]
      rw [hsym, parIso_parComm_apply, h0]; rfl
    obtain ⟨Y', eY, ⟨eBG⟩, hTr⟩ := par_connected_subset_left hZpos hZconn e' h0'
    refine ⟨Y', eY, ⟨eBG.trans SimpleGraph.FinVertexLabeledGraph.Iso.parComm⟩, fun y ↦ ?_⟩
    rw [hTr y]
    have hEq : e' ((SimpleGraph.FinVertexLabeledGraph.parIso Y X).symm (.inl y)) =
        e ((SimpleGraph.FinVertexLabeledGraph.parIso X Y).symm (.inr y)) := by
      change e (SimpleGraph.FinVertexLabeledGraph.Iso.parComm
        ((SimpleGraph.FinVertexLabeledGraph.parIso Y X).symm (.inl y))) = _
      congr 1
      apply (SimpleGraph.FinVertexLabeledGraph.parIso X Y).injective
      rw [parIso_parComm_apply,
        (SimpleGraph.FinVertexLabeledGraph.parIso Y X).apply_symm_apply,
        (SimpleGraph.FinVertexLabeledGraph.parIso X Y).apply_symm_apply]
      rfl
    rw [hEq]

/-- Helper for `ssdr` Case (c) when `Z` lies in the right side `A` of `B[A]_S → B ⅋ A`:
repackages `C ⅋ B[A' ⅋ Z]_S` as `G'[Z]_{R'}` with `Derives GS G' (C ⅋ B ⅋ A')`. -/
theorem ssdr_right_to_plug {C B A' Z : Graph} {S : Set (Fin B.card)} (hS : S.Nonempty) :
    ∃ (G' : Graph) (R' : Set (Fin G'.card)),
      Derives GS G' (parGraph C (parGraph B A')) ∧
      GraphEquiv (parGraph C (contextPlug B S (parGraph A' Z))) (contextPlug G' R' Z) := by
  classical
  let G' : Graph := parGraph C (contextPlug B S A')
  let e1 : GraphIso (contextPlug B S (parGraph A' Z))
      (contextPlug (contextPlug B S A') {v | ∃ b : Fin B.card,
        SimpleGraph.FinVertexLabeledGraph.plugIso B S A' v = .inl b ∧ b ∈ S} Z) :=
    (SimpleGraph.FinVertexLabeledGraph.plugIso B S (parGraph A' Z)).trans
      (((SimpleGraph.LabeledGraph.Iso.refl B.toLabeledGraph).plugCongr
          (R := S) (R' := S) (SimpleGraph.FinVertexLabeledGraph.parIso A' Z)
          (fun _ ↦ Iff.rfl)).trans
        ((SimpleGraph.LabeledGraph.Iso.ofEquiv
          (Equiv.sumAssoc (Fin B.card) (Fin A'.card) (Fin Z.card)).symm
          (fun {u v} ↦ by
            rcases u with b₁ | (a₁ | z₁) <;> rcases v with b₂ | (a₂ | z₂) <;>
              simp [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inr,
                SimpleGraph.LabeledGraph.plug_adj_inr_inl,
                SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                SimpleGraph.LabeledGraph.par_graph])
          (fun u ↦ by rcases u with b | (a | z) <;> rfl)).trans
          (((SimpleGraph.FinVertexLabeledGraph.plugIso B S A').symm.plugCongr
            (R := {u | u.elim (· ∈ S) (fun _ ↦ False)})
            (R' := {v | ∃ b, SimpleGraph.FinVertexLabeledGraph.plugIso B S A' v = .inl b ∧ b ∈ S})
            (SimpleGraph.LabeledGraph.Iso.refl Z.toLabeledGraph)
            (fun u ↦ by
              rcases u with b | a
              · simp only [Set.mem_ofPred_eq, Sum.elim_inl,
                  (SimpleGraph.FinVertexLabeledGraph.plugIso B S A').apply_symm_apply,
                  Sum.inl.injEq, exists_eq_left']
              · simp only [Set.mem_ofPred_eq, Sum.elim_inr,
                  (SimpleGraph.FinVertexLabeledGraph.plugIso B S A').apply_symm_apply,
                  reduceCtorEq, false_and, exists_false])).trans
            (SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug B S A') _ Z).symm)))
  let R' : Set (Fin G'.card) :=
    {v | ∃ u : Fin (contextPlug B S A').card,
      finSumFinEquiv.symm v = .inr u ∧
      ∃ b : Fin B.card, SimpleGraph.FinVertexLabeledGraph.plugIso B S A' u = .inl b ∧ b ∈ S}
  have e2 : GraphIso (parGraph C (contextPlug B S (parGraph A' Z))) (contextPlug G' R' Z) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) e1).trans
      (parPlugRightIso C (contextPlug B S A') _ Z)
  have hDer : Derives GS G' (parGraph C (parGraph B A')) := by
    by_cases hA' : A'.card = 0
    · have eA' : GraphIso A' unitGraph := isoEmptyOfCardZero hA'
      have eLeft : GraphIso (contextPlug B S A') B :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl B) eA' (fun _ ↦ Iff.rfl)).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty B S)
      have eRight : GraphIso (parGraph B A') B :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl B) eA').trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty B)
      exact LinearLogic.OpenDerives.of_iso
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) (eLeft.trans eRight.symm))
    · have hA'pos : 0 < A'.card := Nat.pos_of_ne_zero hA'
      have hStep : Derives GS (contextPlug B S A') (parGraph B A') :=
        LinearLogic.OpenDerives.of_step (r := ssdr) (by rw [GS_eq]; simp)
          ⟨B, S, A', hS, hA'pos, rfl, rfl⟩
      exact LinearLogic.OpenDerives.par (LinearLogic.OpenDerives.refl GS C) hStep
  exact ⟨G', R', hDer, ⟨e2⟩⟩

/-- Helper for `ssdr` Case (c) when `Z` lies in the left side `B ≃ B' ⅋ Z` with `S_Z = Set.univ`:
repackages `C ⅋ (B' ⅋ Z)[A]_S` as `G'[Z]_{R'}` with `Derives GS G' (C ⅋ B' ⅋ A)`. -/
theorem ssdr_left_univ_to_plug {C B' A Z : Graph} {S_B' : Set (Fin B'.card)} (hA : 0 < A.card) :
    ∃ (G' : Graph) (R' : Set (Fin G'.card)),
      Derives GS G' (parGraph C (parGraph B' A)) ∧
      GraphEquiv
        (parGraph C (contextPlug (parGraph B' Z)
          {v | (finSumFinEquiv.symm v).elim (· ∈ S_B') (fun _ ↦ True)} A))
        (contextPlug G' R' Z) := by
  classical
  let G' : Graph := parGraph C (contextPlug B' S_B' A)
  let S_par : Set (Fin (parGraph B' Z).card) :=
    {v | (finSumFinEquiv.symm v).elim (· ∈ S_B') (fun _ ↦ True)}
  let R_A : Set (Fin (contextPlug B' S_B' A).card) :=
    {v | ∃ a : Fin A.card, SimpleGraph.FinVertexLabeledGraph.plugIso B' S_B' A v = .inr a}
  let eqSwap : (Fin B'.card ⊕ Fin Z.card) ⊕ Fin A.card ≃
      (Fin B'.card ⊕ Fin A.card) ⊕ Fin Z.card :=
    { toFun := fun x ↦ match x with
        | .inl (.inl b) => .inl (.inl b)
        | .inl (.inr z) => .inr z
        | .inr a => .inl (.inr a)
      invFun := fun y ↦ match y with
        | .inl (.inl b) => .inl (.inl b)
        | .inl (.inr a) => .inr a
        | .inr z => .inl (.inr z)
      left_inv := fun x ↦ by rcases x with (b | z) | a <;> rfl
      right_inv := fun y ↦ by rcases y with (b | a) | z <;> rfl }
  let e1 : GraphIso (contextPlug (parGraph B' Z) S_par A)
    (contextPlug (contextPlug B' S_B' A) R_A Z) :=
    (SimpleGraph.FinVertexLabeledGraph.plugIso (parGraph B' Z) S_par A).trans
      (((SimpleGraph.FinVertexLabeledGraph.parIso B' Z).plugCongr
          (R := S_par) (R' := {u | u.elim (· ∈ S_B') (fun _ ↦ True)})
          (SimpleGraph.LabeledGraph.Iso.refl A.toLabeledGraph)
          (fun _ ↦ Iff.rfl)).trans
        ((SimpleGraph.LabeledGraph.Iso.ofEquiv eqSwap
          (fun {u v} ↦ by
            rcases u with (b₁ | z₁) | a₁ <;> rcases v with (b₂ | z₂) | a₂ <;>
              simp [eqSwap, SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inr,
                SimpleGraph.LabeledGraph.plug_adj_inr_inl,
                SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                SimpleGraph.LabeledGraph.par_graph])
          (fun u ↦ by rcases u with (b | z) | a <;> rfl)).trans
          (((SimpleGraph.FinVertexLabeledGraph.plugIso B' S_B' A).symm.plugCongr
            (R := {u | u.elim (fun _ ↦ False) (fun _ ↦ True)}) (R' := R_A)
            (SimpleGraph.LabeledGraph.Iso.refl Z.toLabeledGraph)
            (fun u ↦ by
              rcases u with b | a
              · simp only [R_A, Set.mem_ofPred_eq, Sum.elim_inl,
                  (SimpleGraph.FinVertexLabeledGraph.plugIso B' S_B' A).apply_symm_apply,
                  reduceCtorEq, exists_false]
              · simp only [R_A, Set.mem_ofPred_eq, Sum.elim_inr,
                  (SimpleGraph.FinVertexLabeledGraph.plugIso B' S_B' A).apply_symm_apply,
                  Sum.inr.injEq, exists_eq'])).trans
            (SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug B' S_B' A) R_A Z).symm)))
  let R' : Set (Fin G'.card) :=
    {v | ∃ u : Fin (contextPlug B' S_B' A).card, finSumFinEquiv.symm v = .inr u ∧ u ∈ R_A}
  have e2 : GraphIso (parGraph C (contextPlug (parGraph B' Z) S_par A)) (contextPlug G' R' Z) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) e1).trans
      (parPlugRightIso C (contextPlug B' S_B' A) R_A Z)
  have hDer : Derives GS G' (parGraph C (parGraph B' A)) := by
    by_cases hSB' : S_B'.Nonempty
    · have hStep : Derives GS (contextPlug B' S_B' A) (parGraph B' A) :=
        LinearLogic.OpenDerives.of_step (r := ssdr) (by rw [GS_eq]; simp)
          ⟨B', S_B', A, hSB', hA, rfl, rfl⟩
      exact LinearLogic.OpenDerives.par (LinearLogic.OpenDerives.refl GS C) hStep
    · have hEmpty : S_B' = ∅ := Set.not_nonempty_iff_eq_empty.mp hSB'
      have eIso : GraphIso (contextPlug B' S_B' A) (parGraph B' A) := by
        rw [hEmpty]; exact SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet B' A
      exact LinearLogic.OpenDerives.of_iso
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eIso)
  exact ⟨G', R', hDer, ⟨e2⟩⟩

/-- Exhaustive bottommost-step classification for `lem:splitting:atom` (`SeqStep GS H' (G ⅋ a)`):
returns Case (a) rule inside `G`, Case (c) `ssdr` context absorption, Case (d) `aidr` producing
`a`, or Case (e) `pdr` with `Q(N) ≃ R_rest ⅋ a` and some empty `(N i₀).card = 0`. -/
theorem atom_step_classify {H' G : Graph} {a : Atom}
    (hstep : SeqStep GS H' (parGraph G (atomGraph a))) :
    (∃ G', SeqStep GS G' G ∧ GraphEquiv H' (parGraph G' (atomGraph a))) ∨
    (∃ (G' : Graph) (S' : Set (Fin G'.card)),
      Derives GS G' G ∧ GraphEquiv H' (contextPlug G' S' (atomGraph a))) ∨
    (∃ C₀, GraphEquiv H' C₀ ∧ GraphEquiv G (parGraph C₀ (atomGraph (atomDual a)))) ∨
    (∃ (C R_rest : Graph) (k : ℕ) (Q : SimpleGraph (Fin k)) (A N : Fin k → Graph) (i₀ : Fin k),
      4 ≤ k ∧ Q.IsPrimeGraph ∧ (∀ j, 0 < (A j).card) ∧ (N i₀).card = 0 ∧
      GraphEquiv G (parGraph C (parGraph (skeletonCompose Qᶜ A) R_rest)) ∧
      GraphEquiv (skeletonCompose Q N) (parGraph R_rest (atomGraph a)) ∧
      GraphEquiv H' (parGraph C (bigTensGraph fun j ↦ parGraph (A j) (N j)))) := by
  classical
  have hAtomSub : ∀ (c : Atom) (u v : Fin (atomGraph c).card), u = v := fun _ u v ↦
    Subsingleton.elim (α := Fin 1) u v
  have hAcard1 : (atomGraph a).card = 1 := rfl
  have hApos : 0 < (atomGraph a).card := by omega
  have hAconn : (atomGraph a).graph.Connected := by
    have : Nonempty (Fin (atomGraph a).card) := ⟨⟨0, hApos⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    rw [hAtomSub a x y]
  rcases plug_eq_par_connected_classify hAconn hstep with hInsideG | hInsideA | hTop
  · exact Or.inl hInsideG
  · rcases hInsideA with ⟨C', R', A₀, B₀, r, hr, hab, ⟨eZ⟩, _⟩
    have hB0 : 2 ≤ B₀.card := gs_rule_two_le_card hr hab
    have hcard : (atomGraph a).card = C'.card + B₀.card := by
      have h := Fintype.card_congr eZ.toSimpleGraphIso.toEquiv
      simp only [Fintype.card_fin] at h; exact h
    omega
  · rcases hTop with ⟨C, B_G, A₀, B₀, r, hr, hab, hBGpos, ⟨eG⟩, ⟨eB0⟩, ⟨eH'⟩⟩
    rw [GS_eq] at hr
    rcases hr with rfl | rfl | rfl
    · -- Rule `aidr`: `A₀ = ∅`, `B₀ = atomDual b ⅋ b`.
      rcases hab with ⟨b, rfl, rfl⟩
      right; right; left
      have hCard : 2 = B_G.card + 1 := by
        have h := Fintype.card_congr eB0.toSimpleGraphIso.toEquiv
        simp only [Fintype.card_fin] at h; exact h
      have hBG1 : B_G.card = 1 := by omega
      have hBGSub : ∀ u v : Fin B_G.card, u = v := fun u v ↦
        Fin.ext (by have := u.isLt; have := v.isLt; omega)
      have hLab : B_G.label ⟨0, hBGpos⟩ = atomDual a := by
        let ePar1 := SimpleGraph.FinVertexLabeledGraph.parIso (atomGraph (atomDual b)) (atomGraph b)
        let ePar2 := SimpleGraph.FinVertexLabeledGraph.parIso B_G (atomGraph a)
        let vA := eB0.symm (ePar2.symm (.inr ⟨0, hApos⟩))
        let vBG := eB0.symm (ePar2.symm (.inl ⟨0, hBGpos⟩))
        have hne : vA ≠ vBG := by
          intro h; have := ePar2.symm.injective (eB0.symm.injective h); cases this
        have hLabA : (parGraph (atomGraph (atomDual b)) (atomGraph b)).label vA = a := by
          have h1 : (parGraph (atomGraph (atomDual b)) (atomGraph b)).label vA =
              (parGraph B_G (atomGraph a)).label (ePar2.symm (.inr ⟨0, hApos⟩)) :=
            graphIso_map_label eB0.symm (ePar2.symm (.inr ⟨0, hApos⟩))
          have h2 : (parGraph B_G (atomGraph a)).label (ePar2.symm (.inr ⟨0, hApos⟩)) = a :=
            ePar2.symm.map_label (.inr ⟨0, hApos⟩)
          rw [h1, h2]
        have hLabBG : (parGraph (atomGraph (atomDual b)) (atomGraph b)).label vBG =
            B_G.label ⟨0, hBGpos⟩ := by
          have h1 : (parGraph (atomGraph (atomDual b)) (atomGraph b)).label vBG =
              (parGraph B_G (atomGraph a)).label (ePar2.symm (.inl ⟨0, hBGpos⟩)) :=
            graphIso_map_label eB0.symm (ePar2.symm (.inl ⟨0, hBGpos⟩))
          have h2 : (parGraph B_G (atomGraph a)).label (ePar2.symm (.inl ⟨0, hBGpos⟩)) =
              B_G.label ⟨0, hBGpos⟩ :=
            ePar2.symm.map_label (.inl ⟨0, hBGpos⟩)
          rw [h1, h2]
        rcases h1 : ePar1 vA with u1 | u1
        · have hba : atomDual b = a := by
            have hL : ((atomGraph (atomDual b)).toLabeledGraph.par
                (atomGraph b).toLabeledGraph).label (ePar1 vA) =
                (parGraph (atomGraph (atomDual b)) (atomGraph b)).label vA :=
              ePar1.map_label vA
            rw [h1, hLabA] at hL; exact hL
          rcases h2 : ePar1 vBG with u2 | u2
          · exfalso; rw [hAtomSub (atomDual b) u1 u2] at h1
            exact hne (ePar1.injective (h1.trans h2.symm))
          · have hL : ((atomGraph (atomDual b)).toLabeledGraph.par
                (atomGraph b).toLabeledGraph).label (ePar1 vBG) =
                (parGraph (atomGraph (atomDual b)) (atomGraph b)).label vBG :=
              ePar1.map_label vBG
            rw [h2, hLabBG] at hL
            rw [← hL, ← hba, atomDual_involutive]; rfl
        · have hba : b = a := by
            have hL : ((atomGraph (atomDual b)).toLabeledGraph.par
                (atomGraph b).toLabeledGraph).label (ePar1 vA) =
                (parGraph (atomGraph (atomDual b)) (atomGraph b)).label vA :=
              ePar1.map_label vA
            rw [h1, hLabA] at hL; exact hL
          rcases h2 : ePar1 vBG with u2 | u2
          · have hL : ((atomGraph (atomDual b)).toLabeledGraph.par
                (atomGraph b).toLabeledGraph).label (ePar1 vBG) =
                (parGraph (atomGraph (atomDual b)) (atomGraph b)).label vBG :=
              ePar1.map_label vBG
            rw [h2, hLabBG] at hL
            rw [← hL, hba]; rfl
          · exfalso; rw [hAtomSub b u1 u2] at h1
            exact hne (ePar1.injective (h1.trans h2.symm))
      let eBG_a : GraphIso B_G (atomGraph (atomDual a)) :=
        SimpleGraph.LabeledGraph.Iso.ofEquiv (finCongr hBG1)
          (fun {u v} ↦ by rw [hBGSub u v]; simp)
          (fun u ↦ by rw [hBGSub u ⟨0, hBGpos⟩]; exact hLab.symm)
      refine ⟨C, ⟨eH'.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty C)⟩,
        ⟨eG.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eBG_a)⟩⟩
    · -- Rule `ssdr`: `A₀ = B[A]_S`, `B₀ = B ⅋ A`.
      rcases hab with ⟨B, S, A, hS, hA, rfl, rfl⟩
      rcases par_connected_subset_of_par_iso hApos hAconn eB0 with
        ⟨B', eB, ⟨eBG_iso⟩, _⟩ | ⟨A', eA, ⟨eBG_iso⟩, _⟩
      · -- `a` lies inside `B`: `B ≃ B' ⅋ a`.
        let S_B' : Set (Fin B'.card) :=
          {b' | eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
            (.inl b')) ∈ S}
        by_cases hZa : eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
            (.inr ⟨0, hApos⟩)) ∈ S
        · -- `S_Z = Set.univ` → Case (c)!
          right; left
          have hSmatch : ∀ v : Fin B.card, v ∈ S ↔
              eB v ∈ {w | (finSumFinEquiv.symm w).elim (· ∈ S_B') (fun _ ↦ True)} := by
            intro v
            change v ∈ S ↔
              (SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a) (eB v)).elim
                (· ∈ S_B') (fun _ ↦ True)
            rcases h : SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a) (eB v) with
              b' | z
            · have hEq : eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
                  (.inl b')) = v := by
                rw [← h,
                  (SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm_apply_apply,
                  eB.symm_apply_apply]
              simp only [Sum.elim_inl, S_B', Set.mem_ofPred_eq, hEq]
            · rw [hAtomSub a z ⟨0, hApos⟩] at h
              have hEq : eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
                  (.inr ⟨0, hApos⟩)) = v := by
                rw [← h,
                  (SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm_apply_apply,
                  eB.symm_apply_apply]
              rw [hEq] at hZa
              simp only [hZa, Sum.elim_inr]
          obtain ⟨G', R', hDer, ⟨ePlug⟩⟩ :=
            ssdr_left_univ_to_plug (C := C) (B' := B') (A := A) (Z := atomGraph a) (S_B' := S_B') hA
          have eG_tot : GraphIso G (parGraph C (parGraph B' A)) :=
            eG.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eBG_iso)
          have eH'_tot : GraphIso H' (contextPlug G' R' (atomGraph a)) :=
            eH'.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl C)
              (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eB
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) hSmatch)).trans ePlug)
          exact ⟨G', R', hDer.trans (LinearLogic.OpenDerives.of_iso eG_tot.symm), ⟨eH'_tot⟩⟩
        · -- `S_Z = ∅`, so `S_B'.Nonempty` → Case (a1) inside `G`!
          left
          have hSB'ne : S_B'.Nonempty := by
            rcases hS with ⟨s, hs⟩
            rcases h : SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a) (eB s) with
              b' | z
            · refine ⟨b', ?_⟩
              have hEq : eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
                  (.inl b')) = s := by
                rw [← h,
                  (SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm_apply_apply,
                  eB.symm_apply_apply]
              change eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
                (.inl b')) ∈ S
              rwa [hEq]
            · exfalso
              rw [hAtomSub a z ⟨0, hApos⟩] at h
              have hEq : eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
                  (.inr ⟨0, hApos⟩)) = s := by
                rw [← h,
                  (SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm_apply_apply,
                  eB.symm_apply_apply]
              exact hZa (hEq ▸ hs)
          have hSmatch : ∀ v : Fin B.card, v ∈ S ↔
              SimpleGraph.FinVertexLabeledGraph.Iso.parComm (eB v) ∈
                {w | ∃ b' : Fin B'.card, finSumFinEquiv.symm w = .inr b' ∧ b' ∈ S_B'} := by
            intro v
            change v ∈ S ↔ ∃ b' : Fin B'.card,
              SimpleGraph.FinVertexLabeledGraph.parIso (atomGraph a) B'
                (SimpleGraph.FinVertexLabeledGraph.Iso.parComm (eB v)) = .inr b' ∧ b' ∈ S_B'
            rw [parIso_parComm_apply]
            rcases h : SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a) (eB v) with
              b' | z
            · have hEq : eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
                  (.inl b')) = v := by
                rw [← h,
                  (SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm_apply_apply,
                  eB.symm_apply_apply]
              simp only [Sum.swap_inl, Sum.inr.injEq, exists_eq_left']
              change v ∈ S ↔
                eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
                (.inl b')) ∈ S
              rw [hEq]
            · rw [hAtomSub a z ⟨0, hApos⟩] at h
              have hEq : eB.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm
                  (.inr ⟨0, hApos⟩)) = v := by
                rw [← h,
                  (SimpleGraph.FinVertexLabeledGraph.parIso B' (atomGraph a)).symm_apply_apply,
                  eB.symm_apply_apply]
              rw [hEq] at hZa
              simp only [hZa, Sum.swap_inr, reduceCtorEq, false_and, exists_false]
          let ePlugPar : GraphIso (contextPlug B S A)
              (parGraph (contextPlug B' S_B' A) (atomGraph a)) :=
            (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
              (eB.trans SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) hSmatch).trans
              ((parPlugRightIso (atomGraph a) B' S_B' A).symm.trans
                SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
          let G' : Graph := parGraph C (contextPlug B' S_B' A)
          have hStepG : SeqStep GS G' G := by
            refine ⟨C, ∅, contextPlug B' S_B' A, parGraph B' A, ssdr,
              by rw [GS_eq]; simp, ⟨B', S_B', A, hSB'ne, hA, rfl, rfl⟩,
              ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet C _).symm⟩,
              ⟨eG.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eBG_iso).trans
                (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet C _).symm)⟩⟩
          have eH'G' : GraphIso H' (parGraph G' (atomGraph a)) :=
            eH'.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) ePlugPar).trans
              SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm)
          exact ⟨G', hStepG, ⟨eH'G'⟩⟩
      · -- `a` lies inside `A`: `A ≃ A' ⅋ a` → Case (c)!
        right; left
        obtain ⟨G', R', hDer, ⟨ePlug⟩⟩ := ssdr_right_to_plug (C := C) (A' := A') (Z :=
          atomGraph a) hS
        have eG_tot : GraphIso G (parGraph C (parGraph B A')) :=
          eG.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eBG_iso)
        have eH'_tot : GraphIso H' (contextPlug G' R' (atomGraph a)) :=
          eH'.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl C)
            (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl B) eA (fun _ ↦ Iff.rfl))).trans ePlug)
        exact ⟨G', R', hDer.trans (LinearLogic.OpenDerives.of_iso eG_tot.symm), ⟨eH'_tot⟩⟩
    · -- Rule `pdr`: `A₀ = bigTens (A j ⅋ N j)`, `B₀ = Qᶜ(A) ⅋ Q(N)`.
      rcases hab with ⟨k, Q, A, N, hk4, hQ, hApos', rfl, rfl⟩
      rcases par_connected_subset_of_par_iso hApos hAconn eB0 with
        ⟨X', eX, _, _⟩ | ⟨R_rest, eQN, ⟨eBG_iso⟩, _⟩
      · -- `a` inside `Qᶜ(A)`: impossible since `Qᶜ(A)` is connected of card `≥ 4 > 1`.
        exfalso
        have hQc : Qᶜ.IsPrimeGraph := SimpleGraph.isPrimeGraph_compl.mpr hQ
        have hQc_ne : Qᶜ ≠ ⊥ := by
          intro hbot
          obtain ⟨j, hij⟩ := hQc.exists_adj_of_three_le (by simp; omega) ⟨0, by omega⟩
          rw [hbot] at hij; exact hij
        have hConn := prime_compose_connected (by omega) Qᶜ hQc_ne hQc A hApos'
        have hX'card : X'.card = 0 := by
          by_contra hne
          exact SimpleGraph.FinVertexLabeledGraph.par_not_connected (Nat.pos_of_ne_zero hne) hApos
            (eX.toSimpleGraphIso.connected_iff.mp hConn)
        have hCard : (skeletonCompose Qᶜ A).card = X'.card + 1 := by
          have h := Fintype.card_congr eX.toSimpleGraphIso.toEquiv
          simp only [Fintype.card_fin] at h; exact h
        have hGe : k ≤ (skeletonCompose Qᶜ A).card := by
          change k ≤ ∑ j : Fin k, (A j).card
          calc k = ∑ _ : Fin k, 1 := by simp
            _ ≤ ∑ j : Fin k, (A j).card := Finset.sum_le_sum (fun j _ ↦ hApos' j)
        omega
      · -- `a` inside `Q(N)`: `Q(N) ≃ R_rest ⅋ a`, must have `∃ i₀, (N i₀).card = 0`.
        have hZero : ∃ i₀ : Fin k, (N i₀).card = 0 := by
          by_contra hall
          push Not at hall
          have hNpos : ∀ j, 0 < (N j).card := fun j ↦ Nat.pos_of_ne_zero (hall j)
          have hQne : Q ≠ ⊥ := by
            intro hbot
            obtain ⟨j, hij⟩ := hQ.exists_adj_of_three_le (by simp; omega) ⟨0, by omega⟩
            rw [hbot] at hij; exact hij
          have hConn := prime_compose_connected (by omega) Q hQne hQ N hNpos
          have hRcard : R_rest.card = 0 := by
            by_contra hne
            exact SimpleGraph.FinVertexLabeledGraph.par_not_connected (Nat.pos_of_ne_zero hne) hApos
              (eQN.toSimpleGraphIso.connected_iff.mp hConn)
          have hCard : (skeletonCompose Q N).card = R_rest.card + 1 := by
            have h := Fintype.card_congr eQN.toSimpleGraphIso.toEquiv
            simp only [Fintype.card_fin] at h; exact h
          have hGe : k ≤ (skeletonCompose Q N).card := by
            change k ≤ ∑ j : Fin k, (N j).card
            calc k = ∑ _ : Fin k, 1 := by simp
              _ ≤ ∑ j : Fin k, (N j).card := Finset.sum_le_sum (fun j _ ↦ hNpos j)
          omega
        rcases hZero with ⟨i₀, hi₀⟩
        right; right; right
        exact ⟨C, R_rest, k, Q, A, N, i₀, hk4, hQ, hApos', hi₀,
          ⟨eG.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eBG_iso)⟩,
          ⟨eQN⟩, ⟨eH'⟩⟩

end

end Papers.arxiv_2012_01102
