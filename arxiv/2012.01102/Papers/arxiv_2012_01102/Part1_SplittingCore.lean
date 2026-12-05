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

public import Papers.arxiv_2012_01102.Part1_SplittingConRedAux

/-!
# Bottommost-Step Classification Infrastructure

Shared structural classification `plug_eq_par_connected_classify` for a bottommost rule step in
`GS` deriving `G ⅋ Z` where `Z` is nonempty and connected, plus `bigTensGraph` reindexing and
small `parIso` evaluation lemmas used across atom and prime splitting. All results are proved
under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

public section

/-- Given a bijection `e : Fin n ≃ Fin k` and pointwise graph isomorphisms `M i ≃ N (e i)`,
the iterated tensors `bigTensGraph M` and `bigTensGraph N` are isomorphic. -/
theorem bigTensGraph_equiv_of_equiv {n k : ℕ} (e : Fin n ≃ Fin k)
    (M : Fin n → Graph) (N : Fin k → Graph) (hMN : ∀ i, GraphEquiv (M i) (N (e i))) :
    GraphEquiv (bigTensGraph M) (bigTensGraph N) := by
  classical
  let eTop : (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin k)) :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp }
  let eFam : ∀ i : Fin n, GraphIso (M i) (N (eTop i)) := fun i ↦ Classical.choice (hMN i)
  exact ⟨SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr eTop eFam⟩

/-- Action of `parIso` on `Iso.parComm`. -/
theorem parIso_parComm_apply (A B : Graph) (v : Fin (parGraph A B).card) :
    SimpleGraph.FinVertexLabeledGraph.parIso B A
      (SimpleGraph.FinVertexLabeledGraph.Iso.parComm v) =
    (SimpleGraph.FinVertexLabeledGraph.parIso A B v).swap := by
  simp only [SimpleGraph.FinVertexLabeledGraph.Iso.parComm_def,
    SimpleGraph.LabeledGraph.Iso.trans_apply]
  rw [(SimpleGraph.FinVertexLabeledGraph.parIso B A).apply_symm_apply]
  rcases SimpleGraph.FinVertexLabeledGraph.parIso A B v with a | b <;> rfl

/-- Action of `parIso` on `Iso.parCongr`. -/
theorem parIso_parCongr_apply {A B A' B' : Graph}
    (eA : GraphIso A A') (eB : GraphIso B B') (v : Fin (parGraph A B).card) :
    SimpleGraph.FinVertexLabeledGraph.parIso A' B'
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eA eB v) =
    Sum.map eA.toSimpleGraphIso eB.toSimpleGraphIso
      (SimpleGraph.FinVertexLabeledGraph.parIso A B v) := by
  simp only [SimpleGraph.FinVertexLabeledGraph.Iso.parCongr_def,
    SimpleGraph.LabeledGraph.Iso.trans_apply]
  rw [(SimpleGraph.FinVertexLabeledGraph.parIso A' B').apply_symm_apply]
  rcases SimpleGraph.FinVertexLabeledGraph.parIso A B v with a | b <;> rfl

/-- In `parGraph X Y`, no vertex from `X` can reach any vertex from `Y`. -/
theorem not_par_reachable_inl_inr (X Y : Graph) (x : Fin X.card) (y : Fin Y.card) :
    ¬(parGraph X Y).graph.Reachable
      ((SimpleGraph.FinVertexLabeledGraph.parIso X Y).symm (.inl x))
      ((SimpleGraph.FinVertexLabeledGraph.parIso X Y).symm (.inr y)) := by
  let eXY := SimpleGraph.FinVertexLabeledGraph.parIso X Y
  intro ⟨p⟩
  have hp := p.map eXY.toSimpleGraphIso.toHom
  have hst : ∀ {u v : Fin X.card ⊕ Fin Y.card},
      (X.toLabeledGraph.par Y.toLabeledGraph).graph.Reachable u v →
      (∃ x', u = .inl x') → (∃ x', v = .inl x') := by
    intro u v ⟨q⟩ hu
    induction q with
    | nil => exact hu
    | @cons a b c hab _ ih =>
      apply ih
      rcases hu with ⟨x', rfl⟩
      rcases b with xb | yb
      · exact ⟨xb, rfl⟩
      · simp [SimpleGraph.LabeledGraph.par_graph] at hab
  have h0 : eXY.toSimpleGraphIso.toHom (eXY.symm (.inl x)) = .inl x := eXY.apply_symm_apply (.inl x)
  have h1 : eXY.toSimpleGraphIso.toHom (eXY.symm (.inr y)) = .inr y := eXY.apply_symm_apply (.inr y)
  have h2 := hst ⟨hp⟩ ⟨x, h0⟩
  rw [h1] at h2
  rcases h2 with ⟨_, hc⟩; cases hc

/-- Label preservation along a `GraphIso`, stated directly on `FinVertexLabeledGraph.label`. -/
theorem graphIso_map_label {G H : Graph} (e : GraphIso G H) (v : Fin G.card) :
    H.label (e v) = G.label v :=
  e.map_label v

/-- Given a connected nonempty graph `Z` and a single `GS`-step `H' ⊢ G ⅋ Z`, the redex `B₀`
either lies entirely in `G`, lies entirely in `Z`, or sits at the top level (`R = ∅`) containing
all of `Z` together with a nonempty subgraph `B_G` of `G`. -/
theorem plug_eq_par_connected_classify {H' G Z : Graph}
    (hZconn : Z.graph.Connected) (hstep : SeqStep GS H' (parGraph G Z)) :
    (∃ G', SeqStep GS G' G ∧ GraphEquiv H' (parGraph G' Z)) ∨
    (∃ (C' : Graph) (R' : Set (Fin C'.card)) (A₀ B₀ : Graph) (r : Rule),
      r ∈ GS ∧ r A₀ B₀ ∧ GraphEquiv Z (contextPlug C' R' B₀) ∧
      GraphEquiv H' (parGraph G (contextPlug C' R' A₀))) ∨
    (∃ (C B_G A₀ B₀ : Graph) (r : Rule),
      r ∈ GS ∧ r A₀ B₀ ∧ 0 < B_G.card ∧ GraphEquiv G (parGraph C B_G) ∧
      GraphEquiv B₀ (parGraph B_G Z) ∧ GraphEquiv H' (parGraph C A₀)) := by
  classical
  rcases hstep with ⟨C, R, A₀, B₀, r, hr, hab, ⟨eH'⟩, ⟨eOut⟩⟩
  have hB0card : 2 ≤ B₀.card := gs_rule_two_le_card hr hab
  have hB0pos : 0 < B₀.card := by omega
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso G Z
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso C R B₀
  let V_Z : Set (Fin (parGraph G Z).card) := {v | ∃ z : Fin Z.card, ePar v = .inr z}
  let U_B : Set (Fin (parGraph G Z).card) := {v | ∃ b : Fin B₀.card, ePlug (eOut v) = .inr b}
  have hNoZG : ∀ u ∈ V_Z, ∀ v ∉ V_Z, ¬(parGraph G Z).graph.Adj u v := by
    intro u ⟨z, hz⟩ v hv hadj
    rcases hv' : ePar v with g | z'
    · have h' := (ePar.map_adj_iff (u := u) (v := v)).mpr hadj
      rw [hz, hv'] at h'
      simp [SimpleGraph.LabeledGraph.par_graph] at h'
    · exact hv ⟨z', hv'⟩
  have hVZ_reach : ∀ u ∈ V_Z, ∀ v ∈ V_Z, (parGraph G Z).graph.Reachable u v := by
    rintro u ⟨zu, hzu⟩ v ⟨zv, hzv⟩
    obtain ⟨p⟩ := hZconn zu zv
    have hp : (G.toLabeledGraph.par Z.toLabeledGraph).graph.Reachable (.inr zu) (.inr zv) :=
      ⟨p.map ⟨Sum.inr, fun hab' ↦ hab'⟩⟩
    have hback := (ePar.symm.toSimpleGraphIso.reachable_iff).mpr hp
    have huEq : ePar.symm (.inr zu) = u := by rw [← hzu, ePar.symm_apply_apply]
    have hvEq : ePar.symm (.inr zv) = v := by rw [← hzv, ePar.symm_apply_apply]
    rwa [huEq, hvEq] at hback
  by_cases hDisjZ : Disjoint V_Z U_B
  · -- Case 1: `U_B ⊆ V_G` (rule strictly inside `G`).
    left
    let W_Z : Set (Fin C.card) := {c | eOut.symm (ePlug.symm (.inl c)) ∈ V_Z}
    have hWZ_noCross : ∀ c₁ ∈ W_Z, ∀ c₂ ∉ W_Z, ¬C.graph.Adj c₁ c₂ := by
      intro c₁ hc₁ c₂ hc₂ hadj
      have hadjPlug : (contextPlug C R B₀).graph.Adj
          (ePlug.symm (.inl c₁)) (ePlug.symm (.inl c₂)) := by
        rw [ePlug.symm.map_adj_iff]; exact hadj
      have hadjPar : (parGraph G Z).graph.Adj
          (eOut.symm (ePlug.symm (.inl c₁))) (eOut.symm (ePlug.symm (.inl c₂))) := by
        rw [eOut.symm.map_adj_iff]; exact hadjPlug
      exact hNoZG _ hc₁ _ hc₂ hadjPar
    have hWZ_disj_R : ∀ c ∈ W_Z, c ∉ R := by
      intro c hc hcR
      let b0 : Fin B₀.card := ⟨0, hB0pos⟩
      have hadjPlug : (contextPlug C R B₀).graph.Adj
          (ePlug.symm (.inl c)) (ePlug.symm (.inr b0)) := by
        rw [ePlug.symm.map_adj_iff]; exact hcR
      have hadjPar : (parGraph G Z).graph.Adj
          (eOut.symm (ePlug.symm (.inl c))) (eOut.symm (ePlug.symm (.inr b0))) := by
        rw [eOut.symm.map_adj_iff]; exact hadjPlug
      have hb0U : eOut.symm (ePlug.symm (.inr b0)) ∈ U_B :=
        ⟨b0, by rw [eOut.apply_symm_apply, ePlug.apply_symm_apply]⟩
      exact hNoZG _ hc _ (Set.disjoint_right.mp hDisjZ hb0U) hadjPar
    let C' : Graph := C.induce W_Zᶜ
    let CZ : Graph := C.induce W_Z
    let eC' := SimpleGraph.FinVertexLabeledGraph.induceIso C W_Zᶜ
    let eCZ := SimpleGraph.FinVertexLabeledGraph.induceIso C W_Z
    let R' : Set (Fin C'.card) := {u | (eC' u).1 ∈ R}
    let fZ : Fin Z.card → {c : Fin C.card // c ∈ W_Z} := fun z ↦
      match h : ePlug (eOut (ePar.symm (.inr z))) with
      | .inl c => ⟨c, by
          change eOut.symm (ePlug.symm (.inl c)) ∈ V_Z
          rw [← h, ePlug.symm_apply_apply, eOut.symm_apply_apply]
          exact ⟨z, ePar.apply_symm_apply (.inr z)⟩⟩
      | .inr b => absurd (Set.disjoint_left.mp hDisjZ ⟨z, ePar.apply_symm_apply (.inr z)⟩ ⟨b, h⟩)
          False.elim
    let gZ : {c : Fin C.card // c ∈ W_Z} → Fin Z.card := fun c ↦
      match h : ePar (eOut.symm (ePlug.symm (.inl c.1))) with
      | .inl g => absurd (by
          rcases c.2 with ⟨z, hz⟩; rw [h] at hz; cases hz) False.elim
      | .inr z => z
    have hfZ_eq : ∀ z : Fin Z.card,
        eOut.symm (ePlug.symm (.inl (fZ z).1)) = ePar.symm (.inr z) := by
      intro z; dsimp only [fZ]
      split
      · rename_i c hc; rw [← hc, ePlug.symm_apply_apply, eOut.symm_apply_apply]
      · rename_i b hb
        exact (Set.disjoint_left.mp hDisjZ ⟨z, ePar.apply_symm_apply (.inr z)⟩ ⟨b, hb⟩).elim
    have hfZgZ : Function.LeftInverse gZ fZ := by
      intro z; dsimp only [gZ]
      split
      · rename_i g hg; rw [hfZ_eq z, ePar.apply_symm_apply] at hg; cases hg
      · rename_i z' hz'; rw [hfZ_eq z, ePar.apply_symm_apply] at hz'; exact (Sum.inr.inj hz').symm
    have hgZfZ : Function.RightInverse gZ fZ := by
      rintro ⟨c, hc⟩; apply Subtype.ext; dsimp only [gZ]
      split
      · rename_i g hg; rcases hc with ⟨z, hz⟩; rw [hg] at hz; cases hz
      · rename_i z hz
        have hEq : ePar.symm (.inr z) = eOut.symm (ePlug.symm (.inl c)) := by
          rw [← hz, ePar.symm_apply_apply]
        have h2 := hfZ_eq z
        rw [hEq] at h2
        exact Sum.inl.inj (ePlug.symm.injective (eOut.symm.injective h2))
    let eCZ_Z : GraphIso CZ Z :=
      eCZ.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fZ, gZ, hfZgZ, hgZfZ⟩
        (fun {z₁ z₂} ↦ by
          change C.graph.Adj (fZ z₁).1 (fZ z₂).1 ↔ Z.graph.Adj z₁ z₂
          have h1 : C.graph.Adj (fZ z₁).1 (fZ z₂).1 ↔
              (C.toLabeledGraph.plug R B₀.toLabeledGraph).graph.Adj
                (.inl (fZ z₁).1) (.inl (fZ z₂).1) := Iff.rfl
          rw [h1, ← ePlug.symm.map_adj_iff, ← eOut.symm.map_adj_iff,
            hfZ_eq z₁, hfZ_eq z₂, ePar.symm.map_adj_iff]
          rfl)
        (fun z ↦ by
          change C.label (fZ z).1 = Z.label z
          have hl1 : C.label (fZ z).1 = (contextPlug C R B₀).label (ePlug.symm (.inl (fZ z).1)) :=
            (ePlug.symm.map_label (.inl (fZ z).1)).symm
          have hl2 : (contextPlug C R B₀).label (ePlug.symm (.inl (fZ z).1)) =
              (parGraph G Z).label (eOut.symm (ePlug.symm (.inl (fZ z).1))) :=
            (graphIso_map_label eOut.symm (ePlug.symm (.inl (fZ z).1))).symm
          have hl3 : (parGraph G Z).label (ePar.symm (.inr z)) = Z.label z :=
            ePar.symm.map_label (.inr z)
          rw [hl1, hl2, hfZ_eq z, hl3])).symm
    let eSplitC : GraphIso C (parGraph C' Z) :=
      (isoParOfNoCrossEdges C W_Z hWZ_noCross).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parComm.trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl C') eCZ_Z))
    let Rpar : Set (Fin (parGraph C' Z).card) :=
      {v | ∃ c' : Fin C'.card, finSumFinEquiv.symm v = .inl c' ∧ c' ∈ R'}
    have hRpar : ∀ c : Fin C.card, c ∈ R ↔ eSplitC c ∈ Rpar := by
      intro c
      change c ∈ R ↔ ∃ c' : Fin C'.card,
        SimpleGraph.FinVertexLabeledGraph.parIso C' Z (eSplitC c) = .inl c' ∧ c' ∈ R'
      have hParC : SimpleGraph.FinVertexLabeledGraph.parIso C' Z (eSplitC c) =
          Sum.map id eCZ_Z.toSimpleGraphIso
            (SimpleGraph.FinVertexLabeledGraph.parIso CZ C'
              (isoParOfNoCrossEdges C W_Z hWZ_noCross c)).swap := by
        simp only [eSplitC, SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply,
          parIso_parCongr_apply, parIso_parComm_apply]; rfl
      rw [hParC]
      by_cases hc : c ∈ W_Z
      · rw [parIso_isoParOfNoCrossEdges_of_mem hWZ_noCross hc]
        simp [hWZ_disj_R c hc]
      · rw [parIso_isoParOfNoCrossEdges_of_not_mem hWZ_noCross hc]
        simp only [Sum.swap_inr, Sum.map_inl, id_eq, Sum.inl.injEq, exists_eq_left']
        change c ∈ R ↔ (eC' (eC'.symm ⟨c, hc⟩)).1 ∈ R
        rw [eC'.apply_symm_apply]
    let RparSw : Set (Fin (parGraph Z C').card) :=
      {v | ∃ c' : Fin C'.card, finSumFinEquiv.symm v = .inr c' ∧ c' ∈ R'}
    have hRparSw : ∀ v : Fin (parGraph C' Z).card,
        v ∈ Rpar ↔ SimpleGraph.FinVertexLabeledGraph.Iso.parComm v ∈ RparSw := by
      intro v
      change (∃ c', SimpleGraph.FinVertexLabeledGraph.parIso C' Z v = .inl c' ∧ c' ∈ R') ↔
        (∃ c', SimpleGraph.FinVertexLabeledGraph.parIso Z C'
          (SimpleGraph.FinVertexLabeledGraph.Iso.parComm v) = .inr c' ∧ c' ∈ R')
      rw [parIso_parComm_apply]
      rcases SimpleGraph.FinVertexLabeledGraph.parIso C' Z v with c' | z <;> simp
    have eH'Split : GraphIso H' (parGraph (contextPlug C' R' A₀) Z) :=
      eH'.trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eSplitC
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl A₀) hRpar).trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
          SimpleGraph.FinVertexLabeledGraph.Iso.parComm
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl A₀) hRparSw).trans
        ((parPlugRightIso Z C' R' A₀).symm.trans SimpleGraph.FinVertexLabeledGraph.Iso.parComm)))
    let fG : Fin G.card → Fin C'.card ⊕ Fin B₀.card := fun g ↦
      match h : ePlug (eOut (ePar.symm (.inl g))) with
      | .inl c => .inl (eC'.symm ⟨c, fun hcW ↦ by
          change eOut.symm (ePlug.symm (.inl c)) ∈ V_Z at hcW
          have hEq : eOut.symm (ePlug.symm (.inl c)) = ePar.symm (.inl g) := by
            rw [← h, ePlug.symm_apply_apply, eOut.symm_apply_apply]
          rw [hEq] at hcW; rcases hcW with ⟨z, hz⟩
          rw [ePar.apply_symm_apply] at hz; cases hz⟩)
      | .inr b => .inr b
    let gG : Fin C'.card ⊕ Fin B₀.card → Fin G.card := fun x ↦
      match x with
      | .inl c' =>
          match h : ePar (eOut.symm (ePlug.symm (.inl (eC' c').1))) with
          | .inl g => g
          | .inr z => absurd ⟨z, h⟩ (eC' c').2
      | .inr b =>
          match h : ePar (eOut.symm (ePlug.symm (.inr b))) with
          | .inl g => g
          | .inr z => absurd (Set.disjoint_left.mp hDisjZ ⟨z, h⟩
              ⟨b, by rw [eOut.apply_symm_apply, ePlug.apply_symm_apply]⟩) False.elim
    have hfG_eq : ∀ g : Fin G.card,
        ePlug (eOut (ePar.symm (.inl g))) = Sum.map (fun u ↦ (eC' u).1) id (fG g) := by
      intro g; dsimp only [fG]
      split
      · rename_i c hc; simp only [Sum.map_inl, eC'.apply_symm_apply]; exact hc
      · rename_i b hb; rw [hb]; rfl
    have hLeftG : Function.LeftInverse gG fG := by
      intro g; dsimp only [fG]
      split
      · rename_i c hc
        dsimp only [gG]
        have hEq : ∀ (hmem : c ∈ W_Zᶜ),
            eOut.symm (ePlug.symm (.inl (eC' (eC'.symm ⟨c, hmem⟩)).1)) = ePar.symm (.inl g) := by
          intro _; rw [eC'.apply_symm_apply, ← hc, ePlug.symm_apply_apply, eOut.symm_apply_apply]
        split
        · rename_i g' hg'; rw [hEq, ePar.apply_symm_apply] at hg'; exact (Sum.inl.inj hg').symm
        · rename_i z hz; rw [hEq, ePar.apply_symm_apply] at hz; cases hz
      · rename_i b hb
        dsimp only [gG]
        have hEq : eOut.symm (ePlug.symm (.inr b)) = ePar.symm (.inl g) := by
          rw [← hb, ePlug.symm_apply_apply, eOut.symm_apply_apply]
        split
        · rename_i g' hg'; rw [hEq, ePar.apply_symm_apply] at hg'; exact (Sum.inl.inj hg').symm
        · rename_i z hz; rw [hEq, ePar.apply_symm_apply] at hz; cases hz
    have hRightG : Function.RightInverse gG fG := by
      rintro (c' | b)
      · dsimp only [gG]
        split
        · rename_i g hg
          have hEq : ePar.symm (.inl g) = eOut.symm (ePlug.symm (.inl (eC' c').1)) := by
            rw [← hg, ePar.symm_apply_apply]
          dsimp only [fG]
          split
          · rename_i c hc
            rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hc
            congr 1; apply eC'.injective; rw [eC'.apply_symm_apply]
            exact Subtype.ext (Sum.inl.inj hc).symm
          · rename_i b hb
            rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb; cases hb
        · rename_i z hz; exact absurd ⟨z, hz⟩ (eC' c').2
      · dsimp only [gG]
        split
        · rename_i g hg
          have hEq : ePar.symm (.inl g) = eOut.symm (ePlug.symm (.inr b)) := by
            rw [← hg, ePar.symm_apply_apply]
          dsimp only [fG]
          split
          · rename_i c hc
            rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hc; cases hc
          · rename_i b' hb'
            rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb'
            exact congrArg Sum.inr (Sum.inr.inj hb').symm
        · rename_i z hz
          exact (Set.disjoint_left.mp hDisjZ ⟨z, hz⟩
            ⟨b, by rw [eOut.apply_symm_apply, ePlug.apply_symm_apply]⟩).elim
    let eG_CB : GraphIso G (contextPlug C' R' B₀) :=
      (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fG, gG, hLeftG, hRightG⟩
        (fun {g₁ g₂} ↦ by
          change (C'.toLabeledGraph.plug R' B₀.toLabeledGraph).graph.Adj (fG g₁) (fG g₂) ↔
            G.graph.Adj g₁ g₂
          have hGadj : G.graph.Adj g₁ g₂ ↔
              (C.toLabeledGraph.plug R B₀.toLabeledGraph).graph.Adj
                (ePlug (eOut (ePar.symm (.inl g₁)))) (ePlug (eOut (ePar.symm (.inl g₂)))) := by
            rw [ePlug.map_adj_iff, eOut.map_adj_iff, ePar.symm.map_adj_iff]; rfl
          rw [hGadj, hfG_eq g₁, hfG_eq g₂]
          rcases fG g₁ with u₁ | b₁ <;> rcases fG g₂ with u₂ | b₂
          · change C'.graph.Adj u₁ u₂ ↔ C.graph.Adj (eC' u₁).1 (eC' u₂).1
            rw [← eC'.map_adj_iff]; rfl
          · rfl
          · rfl
          · rfl)
        (fun g ↦ by
          change (C'.toLabeledGraph.plug R' B₀.toLabeledGraph).label (fG g) = G.label g
          have hl : G.label g = (C.toLabeledGraph.plug R B₀.toLabeledGraph).label
              (ePlug (eOut (ePar.symm (.inl g)))) := by
            rw [ePlug.map_label, eOut.map_label, ePar.symm.map_label]; rfl
          rw [hl, hfG_eq g]
          rcases fG g with u | b
          · exact (eC'.map_label u).symm
          · rfl)).trans (SimpleGraph.FinVertexLabeledGraph.plugIso C' R' B₀).symm
    exact ⟨contextPlug C' R' A₀,
      ⟨C', R', A₀, B₀, r, hr, hab, def_equiv_refl _, ⟨eG_CB⟩⟩, ⟨eH'Split⟩⟩
  · -- `V_Z ∩ U_B` is nonempty.
    obtain ⟨vZ, hvZ_Z, hvZ_B⟩ : ∃ v, v ∈ V_Z ∧ v ∈ U_B := by
      by_contra hnone; push Not at hnone
      exact hDisjZ (Set.disjoint_left.mpr hnone)
    by_cases hSub : U_B ⊆ V_Z
    · -- Case 2: `U_B ⊆ V_Z` (rule strictly inside `Z`).
      right; left
      let W_G : Set (Fin C.card) := {c | eOut.symm (ePlug.symm (.inl c)) ∉ V_Z}
      have hWG_noCross : ∀ c₁ ∈ W_G, ∀ c₂ ∉ W_G, ¬C.graph.Adj c₁ c₂ := by
        intro c₁ hc₁ c₂ hc₂ hadj
        have hc₂Z : eOut.symm (ePlug.symm (.inl c₂)) ∈ V_Z := by by_contra h; exact hc₂ h
        have hadjPlug : (contextPlug C R B₀).graph.Adj
            (ePlug.symm (.inl c₁)) (ePlug.symm (.inl c₂)) := by
          rw [ePlug.symm.map_adj_iff]; exact hadj
        have hadjPar : (parGraph G Z).graph.Adj
            (eOut.symm (ePlug.symm (.inl c₂))) (eOut.symm (ePlug.symm (.inl c₁))) := by
          rw [eOut.symm.map_adj_iff]; exact hadjPlug.symm
        exact hNoZG _ hc₂Z _ hc₁ hadjPar
      have hWG_disj_R : ∀ c ∈ W_G, c ∉ R := by
        intro c hc hcR
        let b0 : Fin B₀.card := ⟨0, hB0pos⟩
        have hadjPlug : (contextPlug C R B₀).graph.Adj
            (ePlug.symm (.inl c)) (ePlug.symm (.inr b0)) := by
          rw [ePlug.symm.map_adj_iff]; exact hcR
        have hadjPar : (parGraph G Z).graph.Adj
            (eOut.symm (ePlug.symm (.inr b0))) (eOut.symm (ePlug.symm (.inl c))) := by
          rw [eOut.symm.map_adj_iff]; exact hadjPlug.symm
        have hb0U : eOut.symm (ePlug.symm (.inr b0)) ∈ U_B :=
          ⟨b0, by rw [eOut.apply_symm_apply, ePlug.apply_symm_apply]⟩
        exact hNoZG _ (hSub hb0U) _ hc hadjPar
      let C' : Graph := C.induce W_Gᶜ
      let CG : Graph := C.induce W_G
      let eC' := SimpleGraph.FinVertexLabeledGraph.induceIso C W_Gᶜ
      let eCG := SimpleGraph.FinVertexLabeledGraph.induceIso C W_G
      let R' : Set (Fin C'.card) := {u | (eC' u).1 ∈ R}
      let fG : Fin G.card → {c : Fin C.card // c ∈ W_G} := fun g ↦
        match h : ePlug (eOut (ePar.symm (.inl g))) with
        | .inl c => ⟨c, by
            change eOut.symm (ePlug.symm (.inl c)) ∉ V_Z
            rw [← h, ePlug.symm_apply_apply, eOut.symm_apply_apply]
            rintro ⟨z, hz⟩; rw [ePar.apply_symm_apply] at hz; cases hz⟩
        | .inr b => absurd (by
            have hmem := hSub ⟨b, h⟩
            rcases hmem with ⟨z, hz⟩; rw [ePar.apply_symm_apply] at hz; cases hz) False.elim
      let gG : {c : Fin C.card // c ∈ W_G} → Fin G.card := fun c ↦
        match h : ePar (eOut.symm (ePlug.symm (.inl c.1))) with
        | .inl g => g
        | .inr z => absurd ⟨z, h⟩ c.2
      have hfG_eq : ∀ g : Fin G.card,
          eOut.symm (ePlug.symm (.inl (fG g).1)) = ePar.symm (.inl g) := by
        intro g; dsimp only [fG]
        split
        · rename_i c hc; rw [← hc, ePlug.symm_apply_apply, eOut.symm_apply_apply]
        · rename_i b hb
          rcases hSub ⟨b, hb⟩ with ⟨z, hz⟩; rw [ePar.apply_symm_apply] at hz; cases hz
      have hLeftG : Function.LeftInverse gG fG := by
        intro g; dsimp only [gG]
        split
        · rename_i g' hg'; rw [hfG_eq g, ePar.apply_symm_apply] at hg'; exact (Sum.inl.inj hg').symm
        · rename_i z hz; rw [hfG_eq g, ePar.apply_symm_apply] at hz; cases hz
      have hRightG : Function.RightInverse gG fG := by
        rintro ⟨c, hc⟩; apply Subtype.ext; dsimp only [gG]
        split
        · rename_i g hg
          have hEq : ePar.symm (.inl g) = eOut.symm (ePlug.symm (.inl c)) := by
            rw [← hg, ePar.symm_apply_apply]
          have h2 := hfG_eq g
          rw [hEq] at h2
          exact Sum.inl.inj (ePlug.symm.injective (eOut.symm.injective h2))
        · rename_i z hz; exact absurd ⟨z, hz⟩ hc
      let eCG_G : GraphIso CG G :=
        eCG.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fG, gG, hLeftG, hRightG⟩
          (fun {g₁ g₂} ↦ by
            change C.graph.Adj (fG g₁).1 (fG g₂).1 ↔ G.graph.Adj g₁ g₂
            have h1 : C.graph.Adj (fG g₁).1 (fG g₂).1 ↔
                (C.toLabeledGraph.plug R B₀.toLabeledGraph).graph.Adj
                  (.inl (fG g₁).1) (.inl (fG g₂).1) := Iff.rfl
            rw [h1, ← ePlug.symm.map_adj_iff, ← eOut.symm.map_adj_iff,
              hfG_eq g₁, hfG_eq g₂, ePar.symm.map_adj_iff]
            rfl)
          (fun g ↦ by
            change C.label (fG g).1 = G.label g
            have hl1 : C.label (fG g).1 = (contextPlug C R B₀).label (ePlug.symm (.inl (fG g).1)) :=
              (ePlug.symm.map_label (.inl (fG g).1)).symm
            have hl2 : (contextPlug C R B₀).label (ePlug.symm (.inl (fG g).1)) =
                (parGraph G Z).label (eOut.symm (ePlug.symm (.inl (fG g).1))) :=
              (graphIso_map_label eOut.symm (ePlug.symm (.inl (fG g).1))).symm
            have hl3 : (parGraph G Z).label (ePar.symm (.inl g)) = G.label g :=
              ePar.symm.map_label (.inl g)
            rw [hl1, hl2, hfG_eq g, hl3])).symm
      let eSplitC : GraphIso C (parGraph G C') :=
        (isoParOfNoCrossEdges C W_G hWG_noCross).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eCG_G
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl C'))
      let Rpar : Set (Fin (parGraph G C').card) :=
        {v | ∃ c' : Fin C'.card, finSumFinEquiv.symm v = .inr c' ∧ c' ∈ R'}
      have hRpar : ∀ c : Fin C.card, c ∈ R ↔ eSplitC c ∈ Rpar := by
        intro c
        change c ∈ R ↔ ∃ c' : Fin C'.card,
          SimpleGraph.FinVertexLabeledGraph.parIso G C' (eSplitC c) = .inr c' ∧ c' ∈ R'
        have hParC : SimpleGraph.FinVertexLabeledGraph.parIso G C' (eSplitC c) =
            Sum.map eCG_G.toSimpleGraphIso id
              (SimpleGraph.FinVertexLabeledGraph.parIso CG C'
                (isoParOfNoCrossEdges C W_G hWG_noCross c)) := by
          simp only [eSplitC, SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply,
            parIso_parCongr_apply]; rfl
        rw [hParC]
        by_cases hc : c ∈ W_G
        · rw [parIso_isoParOfNoCrossEdges_of_mem hWG_noCross hc]
          simp [hWG_disj_R c hc]
        · rw [parIso_isoParOfNoCrossEdges_of_not_mem hWG_noCross hc]
          simp only [Sum.map_inr, id_eq, Sum.inr.injEq, exists_eq_left']
          change c ∈ R ↔ (eC' (eC'.symm ⟨c, hc⟩)).1 ∈ R
          rw [eC'.apply_symm_apply]
      have eH'Split : GraphIso H' (parGraph G (contextPlug C' R' A₀)) :=
        eH'.trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eSplitC
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl A₀) hRpar).trans
          (parPlugRightIso G C' R' A₀).symm)
      let fZ : Fin Z.card → Fin C'.card ⊕ Fin B₀.card := fun z ↦
        match h : ePlug (eOut (ePar.symm (.inr z))) with
        | .inl c => .inl (eC'.symm ⟨c, fun hcW ↦ by
            have hEq : eOut.symm (ePlug.symm (.inl c)) = ePar.symm (.inr z) := by
              rw [← h, ePlug.symm_apply_apply, eOut.symm_apply_apply]
            exact hcW (hEq ▸ ⟨z, ePar.apply_symm_apply (.inr z)⟩)⟩)
        | .inr b => .inr b
      let gZ : Fin C'.card ⊕ Fin B₀.card → Fin Z.card := fun x ↦
        match x with
        | .inl c' =>
            match h : ePar (eOut.symm (ePlug.symm (.inl (eC' c').1))) with
            | .inl g => absurd (by
                have hc'Z : eOut.symm (ePlug.symm (.inl (eC' c').1)) ∈ V_Z := by
                  by_contra hnot; exact (eC' c').2 hnot
                rcases hc'Z with ⟨z, hz⟩; rw [h] at hz; cases hz) False.elim
            | .inr z => z
        | .inr b =>
            match h : ePar (eOut.symm (ePlug.symm (.inr b))) with
            | .inl g => absurd (by
                have hbZ := hSub ⟨b, by rw [eOut.apply_symm_apply, ePlug.apply_symm_apply]⟩
                rcases hbZ with ⟨z, hz⟩; rw [h] at hz; cases hz) False.elim
            | .inr z => z
      have hfZ_eq : ∀ z : Fin Z.card,
          ePlug (eOut (ePar.symm (.inr z))) = Sum.map (fun u ↦ (eC' u).1) id (fZ z) := by
        intro z; dsimp only [fZ]
        split
        · rename_i c hc; simp only [Sum.map_inl, eC'.apply_symm_apply]; exact hc
        · rename_i b hb; rw [hb]; rfl
      have hLeftZ : Function.LeftInverse gZ fZ := by
        intro z; dsimp only [fZ]
        split
        · rename_i c hc
          dsimp only [gZ]
          have hEq : ∀ (hmem : c ∈ W_Gᶜ),
              eOut.symm (ePlug.symm (.inl (eC' (eC'.symm ⟨c, hmem⟩)).1)) =
              ePar.symm (.inr z) := by
            intro _; rw [eC'.apply_symm_apply, ← hc, ePlug.symm_apply_apply, eOut.symm_apply_apply]
          split
          · rename_i g hg; rw [hEq, ePar.apply_symm_apply] at hg; cases hg
          · rename_i z' hz'; rw [hEq, ePar.apply_symm_apply] at hz'; exact (Sum.inr.inj hz').symm
        · rename_i b hb
          dsimp only [gZ]
          have hEq : eOut.symm (ePlug.symm (.inr b)) = ePar.symm (.inr z) := by
            rw [← hb, ePlug.symm_apply_apply, eOut.symm_apply_apply]
          split
          · rename_i g hg; rw [hEq, ePar.apply_symm_apply] at hg; cases hg
          · rename_i z' hz'; rw [hEq, ePar.apply_symm_apply] at hz'; exact (Sum.inr.inj hz').symm
      have hRightZ : Function.RightInverse gZ fZ := by
        rintro (c' | b)
        · dsimp only [gZ]
          split
          · rename_i g hg
            have hc'Z : eOut.symm (ePlug.symm (.inl (eC' c').1)) ∈ V_Z := by
              by_contra hnot; exact (eC' c').2 hnot
            rcases hc'Z with ⟨z, hz⟩; rw [hg] at hz; cases hz
          · rename_i z hz
            have hEq : ePar.symm (.inr z) = eOut.symm (ePlug.symm (.inl (eC' c').1)) := by
              rw [← hz, ePar.symm_apply_apply]
            dsimp only [fZ]
            split
            · rename_i c hc
              rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hc
              congr 1; apply eC'.injective; rw [eC'.apply_symm_apply]
              exact Subtype.ext (Sum.inl.inj hc).symm
            · rename_i b hb
              rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb; cases hb
        · dsimp only [gZ]
          split
          · rename_i g hg
            have hbZ := hSub ⟨b, by rw [eOut.apply_symm_apply, ePlug.apply_symm_apply]⟩
            rcases hbZ with ⟨z, hz⟩; rw [hg] at hz; cases hz
          · rename_i z hz
            have hEq : ePar.symm (.inr z) = eOut.symm (ePlug.symm (.inr b)) := by
              rw [← hz, ePar.symm_apply_apply]
            dsimp only [fZ]
            split
            · rename_i c hc
              rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hc; cases hc
            · rename_i b' hb'
              rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb'
              exact congrArg Sum.inr (Sum.inr.inj hb').symm
      let eZ_CB : GraphIso Z (contextPlug C' R' B₀) :=
        (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fZ, gZ, hLeftZ, hRightZ⟩
          (fun {z₁ z₂} ↦ by
            change (C'.toLabeledGraph.plug R' B₀.toLabeledGraph).graph.Adj (fZ z₁) (fZ z₂) ↔
              Z.graph.Adj z₁ z₂
            have hZadj : Z.graph.Adj z₁ z₂ ↔
                (C.toLabeledGraph.plug R B₀.toLabeledGraph).graph.Adj
                  (ePlug (eOut (ePar.symm (.inr z₁)))) (ePlug (eOut (ePar.symm (.inr z₂)))) := by
              rw [ePlug.map_adj_iff, eOut.map_adj_iff, ePar.symm.map_adj_iff]; rfl
            rw [hZadj, hfZ_eq z₁, hfZ_eq z₂]
            rcases fZ z₁ with u₁ | b₁ <;> rcases fZ z₂ with u₂ | b₂
            · change C'.graph.Adj u₁ u₂ ↔ C.graph.Adj (eC' u₁).1 (eC' u₂).1
              rw [← eC'.map_adj_iff]; rfl
            · rfl
            · rfl
            · rfl)
          (fun z ↦ by
            change (C'.toLabeledGraph.plug R' B₀.toLabeledGraph).label (fZ z) = Z.label z
            have hl : Z.label z = (C.toLabeledGraph.plug R B₀.toLabeledGraph).label
                (ePlug (eOut (ePar.symm (.inr z)))) := by
              rw [ePlug.map_label, eOut.map_label, ePar.symm.map_label]; rfl
            rw [hl, hfZ_eq z]
            rcases fZ z with u | b
            · exact (eC'.map_label u).symm
            · rfl)).trans (SimpleGraph.FinVertexLabeledGraph.plugIso C' R' B₀).symm
      exact ⟨C', R', A₀, B₀, r, hr, hab, ⟨eZ_CB⟩, ⟨eH'Split⟩⟩
    · -- Case 3: `U_B` intersects both `V_Z` and `V_Zᶜ` → `R = ∅`, `V_Z ⊆ U_B`, `U_C ⊆ V_G`.
      right; right
      obtain ⟨vG, hvG_B, hvG_notZ⟩ : ∃ v, v ∈ U_B ∧ v ∉ V_Z := by
        by_contra hnone; push Not at hnone; exact hSub hnone
      have hR_empty : R = ∅ := by
        ext c; simp only [Set.mem_empty_iff_false, iff_false]
        intro hcR
        let x := eOut.symm (ePlug.symm (.inl c))
        rcases hvZ_B with ⟨bZ, hbZ⟩
        rcases hvG_B with ⟨bG, hbG⟩
        have hadjZ : (parGraph G Z).graph.Adj x vZ := by
          have h1 : (contextPlug C R B₀).graph.Adj (ePlug.symm (.inl c)) (eOut vZ) := by
            rw [show eOut vZ = ePlug.symm (.inr bZ) by rw [← hbZ, ePlug.symm_apply_apply],
              ePlug.symm.map_adj_iff]; exact hcR
          have h2 := (eOut.symm.map_adj_iff (u := ePlug.symm (.inl c)) (v := eOut vZ)).mpr h1
          rwa [eOut.symm_apply_apply] at h2
        have hadjG : (parGraph G Z).graph.Adj x vG := by
          have h1 : (contextPlug C R B₀).graph.Adj (ePlug.symm (.inl c)) (eOut vG) := by
            rw [show eOut vG = ePlug.symm (.inr bG) by rw [← hbG, ePlug.symm_apply_apply],
              ePlug.symm.map_adj_iff]; exact hcR
          have h2 := (eOut.symm.map_adj_iff (u := ePlug.symm (.inl c)) (v := eOut vG)).mpr h1
          rwa [eOut.symm_apply_apply] at h2
        by_cases hxZ : x ∈ V_Z
        · exact hNoZG x hxZ vG hvG_notZ hadjG
        · exact hNoZG vZ hvZ_Z x hxZ hadjZ.symm
      have hNoBC : ∀ u ∈ U_B, ∀ v ∉ U_B, ¬(parGraph G Z).graph.Adj u v := by
        intro u ⟨bu, hbu⟩ v hv hadj
        rcases hv' : ePlug (eOut v) with cv | bv
        · have h' := (ePlug.map_adj_iff (u := eOut u) (v := eOut v)).mpr
            ((eOut.map_adj_iff).mpr hadj)
          rw [hbu, hv', SimpleGraph.LabeledGraph.plug_adj_inr_inl, hR_empty] at h'
          exact h'
        · exact hv ⟨bv, hv'⟩
      have hVZ_sub_UB : V_Z ⊆ U_B := by
        intro v hvZ
        obtain ⟨p⟩ := hVZ_reach vZ hvZ_Z v hvZ
        clear hvZ hvZ_Z
        induction p with
        | nil => exact hvZ_B
        | @cons a b c hab _ ih =>
          apply ih; by_contra hbnot; exact hNoBC a hvZ_B b hbnot hab
      let U_BG : Set (Fin G.card) := {g | ePar.symm (.inl g) ∈ U_B}
      let B_G : Graph := G.induce U_BG
      let G_C : Graph := G.induce U_BGᶜ
      let eBG := SimpleGraph.FinVertexLabeledGraph.induceIso G U_BG
      let eGC := SimpleGraph.FinVertexLabeledGraph.induceIso G U_BGᶜ
      have hBGpos : 0 < B_G.card := by
        rcases hvg : ePar vG with g | z
        · have hg : g ∈ U_BG := by
            change ePar.symm (.inl g) ∈ U_B
            rw [← hvg, ePar.symm_apply_apply]; exact hvG_B
          have u : Fin B_G.card := eBG.symm ⟨g, hg⟩
          exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h u))
        · exact absurd ⟨z, hvg⟩ hvG_notZ
      have hUBG_noCross : ∀ g₁ ∈ U_BG, ∀ g₂ ∉ U_BG, ¬G.graph.Adj g₁ g₂ := by
        intro g₁ hg₁ g₂ hg₂ hadj
        have hadjPar : (parGraph G Z).graph.Adj (ePar.symm (.inl g₁)) (ePar.symm (.inl g₂)) := by
          rw [ePar.symm.map_adj_iff]; exact hadj
        exact hNoBC _ hg₁ _ hg₂ hadjPar
      let fC : Fin C.card → {g : Fin G.card // g ∈ U_BGᶜ} := fun c ↦
        match h : ePar (eOut.symm (ePlug.symm (.inl c))) with
        | .inl g => ⟨g, by
            change ePar.symm (.inl g) ∉ U_B
            rw [← h, ePar.symm_apply_apply]
            rintro ⟨b, hb⟩; rw [eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb; cases hb⟩
        | .inr z => absurd (by
            rcases hVZ_sub_UB ⟨z, h⟩ with ⟨b, hb⟩
            rw [eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb; cases hb) False.elim
      let gC : {g : Fin G.card // g ∈ U_BGᶜ} → Fin C.card := fun g ↦
        match h : ePlug (eOut (ePar.symm (.inl g.1))) with
        | .inl c => c
        | .inr b => absurd ⟨b, h⟩ g.2
      have hfC_eq : ∀ c : Fin C.card,
          ePar.symm (.inl (fC c).1) = eOut.symm (ePlug.symm (.inl c)) := by
        intro c; dsimp only [fC]
        split
        · rename_i g hg; rw [← hg, ePar.symm_apply_apply]
        · rename_i z hz
          rcases hVZ_sub_UB ⟨z, hz⟩ with ⟨b, hb⟩
          rw [eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb; cases hb
      have hLeftC : Function.LeftInverse gC fC := by
        intro c; dsimp only [gC]
        split
        · rename_i c' hc'
          rw [hfC_eq c, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hc'
          exact (Sum.inl.inj hc').symm
        · rename_i b hb
          rw [hfC_eq c, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb; cases hb
      have hRightC : Function.RightInverse gC fC := by
        rintro ⟨g, hg⟩; apply Subtype.ext; dsimp only [gC]
        split
        · rename_i c hc
          have hEq : eOut.symm (ePlug.symm (.inl c)) = ePar.symm (.inl g) := by
            rw [← hc, ePlug.symm_apply_apply, eOut.symm_apply_apply]
          have h2 := hfC_eq c
          rw [hEq] at h2
          exact Sum.inl.inj (ePar.symm.injective h2)
        · rename_i b hb; exact absurd ⟨b, hb⟩ hg
      let eGC_C : GraphIso G_C C :=
        eGC.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fC, gC, hLeftC, hRightC⟩
          (fun {c₁ c₂} ↦ by
            change G.graph.Adj (fC c₁).1 (fC c₂).1 ↔ C.graph.Adj c₁ c₂
            have h1 : G.graph.Adj (fC c₁).1 (fC c₂).1 ↔
                (G.toLabeledGraph.par Z.toLabeledGraph).graph.Adj
                  (.inl (fC c₁).1) (.inl (fC c₂).1) := Iff.rfl
            rw [h1, ← ePar.symm.map_adj_iff, hfC_eq c₁, hfC_eq c₂,
              eOut.symm.map_adj_iff, ePlug.symm.map_adj_iff]
            rfl)
          (fun c ↦ by
            change G.label (fC c).1 = C.label c
            have hl1 : G.label (fC c).1 = (parGraph G Z).label (ePar.symm (.inl (fC c).1)) :=
              (ePar.symm.map_label (.inl (fC c).1)).symm
            have hl2 : (parGraph G Z).label (eOut.symm (ePlug.symm (.inl c))) =
                (contextPlug C R B₀).label (ePlug.symm (.inl c)) :=
              graphIso_map_label eOut.symm (ePlug.symm (.inl c))
            have hl3 : (contextPlug C R B₀).label (ePlug.symm (.inl c)) = C.label c :=
              ePlug.symm.map_label (.inl c)
            rw [hl1, hfC_eq c, hl2, hl3])).symm
      let eG_CBG : GraphIso G (parGraph C B_G) :=
        (isoParOfNoCrossEdges G U_BG hUBG_noCross).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parComm.trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eGC_C
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl B_G)))
      let fB : Fin B₀.card → Fin B_G.card ⊕ Fin Z.card := fun b ↦
        match h : ePar (eOut.symm (ePlug.symm (.inr b))) with
        | .inl g => .inl (eBG.symm ⟨g, by
            change ePar.symm (.inl g) ∈ U_B
            rw [← h, ePar.symm_apply_apply]
            exact ⟨b, by rw [eOut.apply_symm_apply, ePlug.apply_symm_apply]⟩⟩)
        | .inr z => .inr z
      let gB : Fin B_G.card ⊕ Fin Z.card → Fin B₀.card := fun x ↦
        match x with
        | .inl u =>
            match h : ePlug (eOut (ePar.symm (.inl (eBG u).1))) with
            | .inl c => absurd (by
                rcases (eBG u).2 with ⟨b, hb⟩; rw [h] at hb; cases hb) False.elim
            | .inr b => b
        | .inr z =>
            match h : ePlug (eOut (ePar.symm (.inr z))) with
            | .inl c => absurd (by
                rcases hVZ_sub_UB ⟨z, ePar.apply_symm_apply (.inr z)⟩ with ⟨b, hb⟩
                rw [h] at hb; cases hb) False.elim
            | .inr b => b
      have hfB_eq : ∀ b : Fin B₀.card,
          ePar (eOut.symm (ePlug.symm (.inr b))) = Sum.map (fun u ↦ (eBG u).1) id (fB b) := by
        intro b; dsimp only [fB]
        split
        · rename_i g hg; simp only [Sum.map_inl, eBG.apply_symm_apply]; exact hg
        · rename_i z hz; rw [hz]; rfl
      have hLeftB : Function.LeftInverse gB fB := by
        intro b; dsimp only [fB]
        split
        · rename_i g hg
          dsimp only [gB]
          have hEq : ∀ (hmem : g ∈ U_BG),
              ePar.symm (.inl (eBG (eBG.symm ⟨g, hmem⟩)).1) =
              eOut.symm (ePlug.symm (.inr b)) := by
            intro _; rw [eBG.apply_symm_apply, ← hg, ePar.symm_apply_apply]
          split
          · rename_i c hc; rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hc; cases hc
          · rename_i b' hb'
            rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb'
            exact (Sum.inr.inj hb').symm
        · rename_i z hz
          dsimp only [gB]
          have hEq : ePar.symm (.inr z) = eOut.symm (ePlug.symm (.inr b)) := by
            rw [← hz, ePar.symm_apply_apply]
          split
          · rename_i c hc; rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hc; cases hc
          · rename_i b' hb'
            rw [hEq, eOut.apply_symm_apply, ePlug.apply_symm_apply] at hb'
            exact (Sum.inr.inj hb').symm
      have hRightB : Function.RightInverse gB fB := by
        rintro (u | z)
        · dsimp only [gB]
          split
          · rename_i c hc; rcases (eBG u).2 with ⟨b, hb⟩; rw [hc] at hb; cases hb
          · rename_i b hb
            have hEq : eOut.symm (ePlug.symm (.inr b)) = ePar.symm (.inl (eBG u).1) := by
              rw [← hb, ePlug.symm_apply_apply, eOut.symm_apply_apply]
            dsimp only [fB]
            split
            · rename_i g hg
              rw [hEq, ePar.apply_symm_apply] at hg
              congr 1; apply eBG.injective; rw [eBG.apply_symm_apply]
              exact Subtype.ext (Sum.inl.inj hg).symm
            · rename_i z hz; rw [hEq, ePar.apply_symm_apply] at hz; cases hz
        · dsimp only [gB]
          split
          · rename_i c hc
            rcases hVZ_sub_UB ⟨z, ePar.apply_symm_apply (.inr z)⟩ with ⟨b, hb⟩
            rw [hc] at hb; cases hb
          · rename_i b hb
            have hEq : eOut.symm (ePlug.symm (.inr b)) = ePar.symm (.inr z) := by
              rw [← hb, ePlug.symm_apply_apply, eOut.symm_apply_apply]
            dsimp only [fB]
            split
            · rename_i g hg; rw [hEq, ePar.apply_symm_apply] at hg; cases hg
            · rename_i z' hz'
              rw [hEq, ePar.apply_symm_apply] at hz'
              exact congrArg Sum.inr (Sum.inr.inj hz').symm
      let eB0_par : GraphIso B₀ (parGraph B_G Z) :=
        (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fB, gB, hLeftB, hRightB⟩
          (fun {b₁ b₂} ↦ by
            change (B_G.toLabeledGraph.par Z.toLabeledGraph).graph.Adj (fB b₁) (fB b₂) ↔
              B₀.graph.Adj b₁ b₂
            have hBadj : B₀.graph.Adj b₁ b₂ ↔
                (G.toLabeledGraph.par Z.toLabeledGraph).graph.Adj
                  (ePar (eOut.symm (ePlug.symm (.inr b₁))))
                  (ePar (eOut.symm (ePlug.symm (.inr b₂)))) := by
              rw [ePar.map_adj_iff, eOut.symm.map_adj_iff, ePlug.symm.map_adj_iff]; rfl
            rw [hBadj, hfB_eq b₁, hfB_eq b₂]
            rcases fB b₁ with u₁ | z₁ <;> rcases fB b₂ with u₂ | z₂
            · change B_G.graph.Adj u₁ u₂ ↔ G.graph.Adj (eBG u₁).1 (eBG u₂).1
              rw [← eBG.map_adj_iff]; rfl
            · rfl
            · rfl
            · rfl)
          (fun b ↦ by
            change (B_G.toLabeledGraph.par Z.toLabeledGraph).label (fB b) = B₀.label b
            have hl : B₀.label b =
                (G.toLabeledGraph.par Z.toLabeledGraph).label
                  (ePar (eOut.symm (ePlug.symm (.inr b)))) := by
              rw [ePar.map_label, eOut.symm.map_label, ePlug.symm.map_label]; rfl
            rw [hl, hfB_eq b]
            rcases fB b with u | z
            · exact (eBG.map_label u).symm
            · rfl)).trans (SimpleGraph.FinVertexLabeledGraph.parIso B_G Z).symm
      have eH'par : GraphIso H' (parGraph C A₀) :=
        eH'.trans (by rw [hR_empty]; exact SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet C A₀)
      exact ⟨C, B_G, A₀, B₀, r, hr, hab, hBGpos, ⟨eG_CBG⟩, ⟨eB0_par⟩, ⟨eH'par⟩⟩

end

end Papers.arxiv_2012_01102
