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

public import Papers.arxiv_2012_01102.Part1_Size

/-!
# Tensor and Prime Inversion Corollaries (`cor:tensor`, `cor:prime`)

Formalization of Corollaries `cor:tensor` and `cor:prime` of Acclavio, Horne, and Straßburger
(2022), *An Analytic Propositional Proof System on Graphs*:
- `cor_tensor`: `⊢_{GS} A ⊗ B` iff `⊢_{GS} A` and `⊢_{GS} B`;
- `cor_prime`: for a prime skeleton `P` on `n ≥ 4` vertices with nonempty fibers `Mᵢ`,
  `⊢_{GS} P[M₁, …, Mₙ]` iff some `Mᵢ` is `GS`-provable and the punctured composition
  `P[M₁, …, ◦, …, Mₙ]` is `GS`-provable.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

private theorem gs_rule_concl_pos {r : Rule} (hr : r ∈ GS) {A B : Graph} (hab : r A B) :
    0 < B.card := by
  rw [GS_eq] at hr
  rcases hr with rfl | rfl | rfl
  · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
    have hc : (parGraph (atomGraph (atomDual a)) (atomGraph a)).card =
        (atomGraph (atomDual a)).card + (atomGraph a).card :=
      SimpleGraph.FinVertexLabeledGraph.par_card _ _
    have h1 : (atomGraph a).card = 1 := SimpleGraph.FinVertexLabeledGraph.single_card a
    omega
  · rcases ssdr_iff.mp hab with ⟨B₀, S, A₀, _, hA₀, rfl, rfl⟩
    have : (parGraph B₀ A₀).card = B₀.card + A₀.card :=
      SimpleGraph.FinVertexLabeledGraph.par_card B₀ A₀
    omega
  · rcases pdr_iff.mp hab with ⟨n, P, M, N, hn, _, hM, rfl, rfl⟩
    have hc : (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N)).card =
        (∑ i : Fin n, (M i).card) + (∑ i : Fin n, (N i).card) := by
      change (SimpleGraph.FinVertexLabeledGraph.par (SimpleGraph.FinVertexLabeledGraph.compose Pᶜ M)
        (SimpleGraph.FinVertexLabeledGraph.compose P N)).card = _
      rw [SimpleGraph.FinVertexLabeledGraph.par_card,
        SimpleGraph.FinVertexLabeledGraph.compose_card,
        SimpleGraph.FinVertexLabeledGraph.compose_card]
    have h0 : 0 < ∑ i : Fin n, (M i).card :=
      lt_of_lt_of_le (hM ⟨0, by omega⟩)
        (Finset.single_le_sum (f := fun i : Fin n ↦ (M i).card) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
    omega

private theorem gs_rule_concl_not_iso_tens {r : Rule} (hr : r ∈ GS) {A B X Y : Graph}
    (hab : r A B) (hX : 0 < X.card) (hY : 0 < Y.card) :
    ¬ GraphEquiv B (tensGraph X Y) := by
  intro ⟨e⟩
  rw [GS_eq] at hr
  rcases hr with rfl | rfl | rfl
  · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
    exact (SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens (by simp) (by simp) hX hY).false e
  · rcases ssdr_iff.mp hab with ⟨B₀, S, A₀, ⟨s, _⟩, hA₀, rfl, rfl⟩
    have hB₀ : 0 < B₀.card := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ s)
    exact (SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens hB₀ hA₀ hX hY).false e
  · rcases pdr_iff.mp hab with ⟨n, P, M, N, hn, hP, hM, rfl, rfl⟩
    have hMpos : 0 < (skeletonCompose Pᶜ M).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.compose Pᶜ M).card
      rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
      exact lt_of_lt_of_le (hM ⟨0, by omega⟩)
        (Finset.single_le_sum (f := fun i : Fin n ↦ (M i).card) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
    by_cases hN0 : (skeletonCompose P N).card = 0
    · have e1 : (skeletonCompose Pᶜ M).Iso (tensGraph X Y) :=
        ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (isoEmptyOfCardZero hN0)).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _)).symm.trans e
      exact (SimpleGraph.FinVertexLabeledGraph.not_tens_iso_prime_compose hX hY hn
        (SimpleGraph.isPrimeGraph_compl.mpr hP) hM).false e1.symm
    · exact (SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens hMpos
        (Nat.pos_of_ne_zero hN0) hX hY).false e

/-- Unified module restriction lemma: if a `GS` step on `D[Z]_S` acts strictly inside the module
`Z` (every vertex of `D` stays in the context `C`), then it restricts to a `GS` step `Z' ⊢ Z`
with premise isomorphic to `D[Z']_S`. -/
private theorem seqStep_GS_plug_right_decomp {H D Z C A B : Graph}
    {S : Set (Fin D.card)} {R : Set (Fin C.card)} {r : Rule}
    (hr : r ∈ GS) (hab : r A B) (hHA : GraphEquiv H (contextPlug C R A))
    (eGB : GraphIso (contextPlug D S Z) (contextPlug C R B))
    (hDout : ∀ d : Fin D.card,
      ((SimpleGraph.FinVertexLabeledGraph.plugIso C R B)
        (eGB ((SimpleGraph.FinVertexLabeledGraph.plugIso D S Z).symm (.inl d)))).isLeft) :
    ∃ Z' : Graph, SeqStep GS Z' Z ∧ GraphEquiv H (contextPlug D S Z') := by
  let eDZ := SimpleGraph.FinVertexLabeledGraph.plugIso D S Z
  let eCB := SimpleGraph.FinVertexLabeledGraph.plugIso C R B
  let φ : (Fin D.card ⊕ Fin Z.card) ≃ (Fin C.card ⊕ Fin B.card) :=
    eDZ.toEquiv.symm.trans (eGB.toEquiv.trans eCB.toEquiv)
  have hφ_adj : ∀ u v : Fin D.card ⊕ Fin Z.card,
      (C.toLabeledGraph.plug R B.toLabeledGraph).graph.Adj (φ u) (φ v) ↔
      (D.toLabeledGraph.plug S Z.toLabeledGraph).graph.Adj u v := fun u v ↦ by
    change (C.toLabeledGraph.plug R B.toLabeledGraph).graph.Adj
      (eCB (eGB (eDZ.symm u))) (eCB (eGB (eDZ.symm v))) ↔ _
    rw [eCB.map_adj_iff, eGB.map_adj_iff, eDZ.symm.map_adj_iff]
  have hφ_lbl : ∀ u : Fin D.card ⊕ Fin Z.card,
      (C.toLabeledGraph.plug R B.toLabeledGraph).label (φ u) =
      (D.toLabeledGraph.plug S Z.toLabeledGraph).label u := fun u ↦ by
    change (C.toLabeledGraph.plug R B.toLabeledGraph).label (eCB (eGB (eDZ.symm u))) = _
    rw [eCB.map_label, eGB.map_label, eDZ.symm.map_label]
  have hBinZ : ∀ b : Fin B.card, (φ.symm (.inr b)).isRight := fun b ↦ by
    rcases h : φ.symm (.inr b) with d | z
    · have h1 : φ (.inl d) = .inr b := by rw [← h, Equiv.apply_symm_apply]
      have h2 : (φ (.inl d)).isLeft = true := hDout d
      rw [h1] at h2; cases h2
    · rfl
  let C_Z : Set (Fin C.card) := {c | (φ.symm (.inl c)).isRight}
  let C' : Graph := C.induce C_Z
  let eInd := SimpleGraph.FinVertexLabeledGraph.induceIso C C_Z
  let R' : Set (Fin C'.card) := {u | (eInd u).1 ∈ R}
  let Z' : Graph := contextPlug C' R' A
  have hBpos : 0 < B.card := gs_rule_concl_pos hr hab
  have hCout_R : ∀ (c : Fin C.card) (d : Fin D.card), φ.symm (.inl c) = .inl d →
      (c ∈ R ↔ d ∈ S) := fun c d hcd ↦ by
    let b0 : Fin B.card := ⟨0, hBpos⟩
    rcases hbz : φ.symm (.inr b0) with d' | z
    · have := hBinZ b0; rw [hbz] at this; cases this
    · have hadj := hφ_adj (.inl d) (.inr z)
      rw [show φ (.inl d) = .inl c from by rw [← hcd, Equiv.apply_symm_apply],
        show φ (.inr z) = .inr b0 from by rw [← hbz, Equiv.apply_symm_apply],
        SimpleGraph.LabeledGraph.plug_adj_inl_inr,
        SimpleGraph.LabeledGraph.plug_adj_inl_inr] at hadj
      exact hadj
  have eZB : GraphIso Z (contextPlug C' R' B) := by
    let f : Fin Z.card → Fin C'.card ⊕ Fin B.card := fun z ↦
      match h : φ (.inr z) with
      | .inl c =>
        .inl (eInd.symm ⟨c, by
          change (φ.symm (.inl c)).isRight = true
          rw [← h, Equiv.symm_apply_apply]; rfl⟩)
      | .inr b => .inr b
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro z₁ z₂ h
        dsimp only [f] at h
        split at h <;> split at h
        · rename_i c₁ hc₁ c₂ hc₂
          have hc : c₁ = c₂ := congrArg Subtype.val (eInd.symm.injective (Sum.inl.inj h))
          subst hc; exact Sum.inr.inj (φ.injective (hc₁.trans hc₂.symm))
        · cases h
        · cases h
        · rename_i b₁ hb₁ b₂ hb₂
          have hb : b₁ = b₂ := Sum.inr.inj h
          subst hb; exact Sum.inr.inj (φ.injective (hb₁.trans hb₂.symm))
      · rintro (u | b)
        · rcases h : φ.symm (.inl (eInd u).1) with d | z
          · have hm : (φ.symm (.inl (eInd u).1)).isRight = true := (eInd u).2
            rw [h] at hm; cases hm
          · refine ⟨z, ?_⟩
            have hz : φ (.inr z) = .inl (eInd u).1 := by rw [← h, Equiv.apply_symm_apply]
            dsimp only [f]; split
            · rename_i c hc
              have hval : c = (eInd u).1 := Sum.inl.inj (hc.symm.trans hz)
              have hsub : (⟨c, by
                  change (φ.symm (.inl c)).isRight = true
                  rw [← hc, Equiv.symm_apply_apply]; rfl⟩ : C_Z) = eInd u := Subtype.ext hval
              rw [hsub, eInd.symm_apply_apply]
            · rename_i b hb; rw [hz] at hb; cases hb
        · rcases h : φ.symm (.inr b) with d | z
          · have := hBinZ b; rw [h] at this; cases this
          · refine ⟨z, ?_⟩
            have hz : φ (.inr z) = .inr b := by rw [← h, Equiv.apply_symm_apply]
            dsimp only [f]; split
            · rename_i c hc; rw [hz] at hc; cases hc
            · rename_i b' hb'; exact congrArg Sum.inr (Sum.inr.inj (hb'.symm.trans hz))
    let eMid : Z.toLabeledGraph.Iso (C'.toLabeledGraph.plug R' B.toLabeledGraph) :=
      SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.ofBijective f hf)
        (fun {z₁ z₂} ↦ by
          change (C'.toLabeledGraph.plug R' B.toLabeledGraph).graph.Adj (f z₁) (f z₂) ↔ _
          have hT := (hφ_adj (.inr z₁) (.inr z₂)).symm
          rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr] at hT
          dsimp only [f]
          split <;> split
          · rename_i c₁ hc₁ c₂ hc₂
            rw [hc₁, hc₂, SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hT
            rw [hT, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
            exact eInd.symm.map_adj_iff (u := ⟨c₁, _⟩) (v := ⟨c₂, _⟩)
          · rename_i c₁ hc₁ b₂ hb₂
            rw [hc₁, hb₂, SimpleGraph.LabeledGraph.plug_adj_inl_inr] at hT
            rw [hT, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
            change (eInd (eInd.symm ⟨c₁, _⟩)).1 ∈ R ↔ c₁ ∈ R
            rw [eInd.apply_symm_apply]
          · rename_i b₁ hb₁ c₂ hc₂
            rw [hb₁, hc₂, SimpleGraph.LabeledGraph.plug_adj_inr_inl] at hT
            rw [hT, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
            change (eInd (eInd.symm ⟨c₂, _⟩)).1 ∈ R ↔ c₂ ∈ R
            rw [eInd.apply_symm_apply]
          · rename_i b₁ hb₁ b₂ hb₂
            rw [hb₁, hb₂, SimpleGraph.LabeledGraph.plug_adj_inr_inr] at hT
            rw [hT, SimpleGraph.LabeledGraph.plug_adj_inr_inr])
        (fun z ↦ by
          change (C'.toLabeledGraph.plug R' B.toLabeledGraph).label (f z) = Z.toLabeledGraph.label z
          have hL := hφ_lbl (.inr z)
          rw [SimpleGraph.LabeledGraph.plug_label_inr] at hL
          dsimp only [f]; split
          · rename_i c hc
            rw [hc, SimpleGraph.LabeledGraph.plug_label_inl] at hL
            rw [← hL, SimpleGraph.LabeledGraph.plug_label_inl]
            exact eInd.symm.map_label ⟨c, _⟩
          · rename_i b hb
            rw [hb, SimpleGraph.LabeledGraph.plug_label_inr] at hL
            rw [← hL]; rfl)
    exact eMid.trans (SimpleGraph.FinVertexLabeledGraph.plugIso C' R' B).symm
  have eHiso : GraphIso (contextPlug C R A) (contextPlug D S Z') := by
    let eCA := SimpleGraph.FinVertexLabeledGraph.plugIso C R A
    let ePZ' := SimpleGraph.FinVertexLabeledGraph.plugIso C' R' A
    let eDZ' := SimpleGraph.FinVertexLabeledGraph.plugIso D S Z'
    let g : (Fin C.card ⊕ Fin A.card) → Fin D.card ⊕ (Fin C'.card ⊕ Fin A.card) := fun
      | .inl c =>
        match h : φ.symm (.inl c) with
        | .inl d => .inl d
        | .inr _ =>
          .inr (.inl (eInd.symm ⟨c, by
            change (φ.symm (.inl c)).isRight = true
            rw [h]; rfl⟩))
      | .inr a => .inr (.inr a)
    have hg : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro (c₁ | a₁) (c₂ | a₂) h
        · dsimp only [g] at h
          split at h <;> split at h
          · rename_i d₁ hd₁ d₂ hd₂
            have hd : d₁ = d₂ := Sum.inl.inj h
            subst hd; exact congrArg Sum.inl (Sum.inl.inj (φ.symm.injective (hd₁.trans hd₂.symm)))
          · cases h
          · cases h
          · exact congrArg Sum.inl (congrArg Subtype.val
              (eInd.symm.injective (Sum.inl.inj (Sum.inr.inj h))))
        · dsimp only [g] at h; split at h <;> cases h
        · dsimp only [g] at h; split at h <;> cases h
        · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))
      · rintro (d | (u | a))
        · rcases h : φ (.inl d) with c | b
          · refine ⟨.inl c, ?_⟩
            have hc : φ.symm (.inl c) = .inl d := by rw [← h, Equiv.symm_apply_apply]
            dsimp only [g]; split
            · rename_i d' hd'; exact congrArg Sum.inl (Sum.inl.inj (hd'.symm.trans hc))
            · rename_i z hz; rw [hc] at hz; cases hz
          · have h2 : (φ (.inl d)).isLeft = true := hDout d
            rw [h] at h2; cases h2
        · refine ⟨.inl (eInd u).1, ?_⟩
          dsimp only [g]; split
          · rename_i d hd
            have hm : (φ.symm (.inl (eInd u).1)).isRight = true := (eInd u).2
            rw [hd] at hm; cases hm
          · rename_i z hz
            have hsub : (⟨(eInd u).1, _⟩ : C_Z) = eInd u := Subtype.ext rfl
            rw [hsub, eInd.symm_apply_apply]
        · exact ⟨.inr a, rfl⟩
    let eMid : (C.toLabeledGraph.plug R A.toLabeledGraph).Iso
        (D.toLabeledGraph.plug S (C'.toLabeledGraph.plug R' A.toLabeledGraph)) :=
      SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.ofBijective g hg)
        (fun {u v} ↦ by
          change (D.toLabeledGraph.plug S (C'.toLabeledGraph.plug R' A.toLabeledGraph)).graph.Adj
            (g u) (g v) ↔ _
          rcases u with c₁ | a₁ <;> rcases v with c₂ | a₂
          · dsimp only [g]; split <;> split
            · rename_i d₁ hd₁ d₂ hd₂
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl]
              have hadj := (hφ_adj (.inl d₁) (.inl d₂)).symm
              rw [show φ (.inl d₁) = .inl c₁ from by rw [← hd₁, Equiv.apply_symm_apply],
                show φ (.inl d₂) = .inl c₂ from by rw [← hd₂, Equiv.apply_symm_apply],
                SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hadj
              exact hadj
            · rename_i d₁ hd₁ z₂ hz₂
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl]
              have hadj := (hφ_adj (.inl d₁) (.inr z₂)).symm
              rw [show φ (.inl d₁) = .inl c₁ from by rw [← hd₁, Equiv.apply_symm_apply],
                show φ (.inr z₂) = .inl c₂ from by rw [← hz₂, Equiv.apply_symm_apply],
                SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inr] at hadj
              exact hadj
            · rename_i z₁ hz₁ d₂ hd₂
              rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl]
              have hadj := (hφ_adj (.inr z₁) (.inl d₂)).symm
              rw [show φ (.inr z₁) = .inl c₁ from by rw [← hz₁, Equiv.apply_symm_apply],
                show φ (.inl d₂) = .inl c₂ from by rw [← hd₂, Equiv.apply_symm_apply],
                SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inr_inl] at hadj
              exact hadj
            · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl]
              exact eInd.symm.map_adj_iff (u := ⟨c₁, _⟩) (v := ⟨c₂, _⟩)
          · dsimp only [g]; split
            · rename_i d₁ hd₁
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr,
                SimpleGraph.LabeledGraph.plug_adj_inl_inr]
              exact (hCout_R c₁ d₁ hd₁).symm
            · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                SimpleGraph.LabeledGraph.plug_adj_inl_inr,
                SimpleGraph.LabeledGraph.plug_adj_inl_inr]
              change (eInd (eInd.symm ⟨c₁, _⟩)).1 ∈ R ↔ c₁ ∈ R
              rw [eInd.apply_symm_apply]
          · dsimp only [g]; split
            · rename_i d₂ hd₂
              rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl,
                SimpleGraph.LabeledGraph.plug_adj_inr_inl]
              exact (hCout_R c₂ d₂ hd₂).symm
            · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                SimpleGraph.LabeledGraph.plug_adj_inr_inl,
                SimpleGraph.LabeledGraph.plug_adj_inr_inl]
              change (eInd (eInd.symm ⟨c₂, _⟩)).1 ∈ R ↔ c₂ ∈ R
              rw [eInd.apply_symm_apply]
          · simp only [g, SimpleGraph.LabeledGraph.plug_adj_inr_inr])
        (fun u ↦ by
          change (D.toLabeledGraph.plug S (C'.toLabeledGraph.plug R' A.toLabeledGraph)).label
            (g u) = _
          rcases u with c | a
          · dsimp only [g]; split
            · rename_i d hd
              rw [SimpleGraph.LabeledGraph.plug_label_inl, SimpleGraph.LabeledGraph.plug_label_inl]
              have hL := hφ_lbl (.inl d)
              rw [show φ (.inl d) = .inl c from by rw [← hd, Equiv.apply_symm_apply],
                SimpleGraph.LabeledGraph.plug_label_inl,
                SimpleGraph.LabeledGraph.plug_label_inl] at hL
              exact hL.symm
            · rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.plug_label_inl,
                SimpleGraph.LabeledGraph.plug_label_inl]
              exact eInd.symm.map_label ⟨c, _⟩
          · simp only [g, SimpleGraph.LabeledGraph.plug_label_inr])
    let eStep := SimpleGraph.LabeledGraph.Iso.plugCongr
      (SimpleGraph.LabeledGraph.Iso.refl D.toLabeledGraph) ePZ'.symm (R := S) (R' := S)
      (fun _ ↦ Iff.rfl)
    exact eCA.trans (eMid.trans (eStep.trans eDZ'.symm))
  exact ⟨Z', ⟨C', R', A, B, r, hr, hab, def_equiv_refl Z', ⟨eZB⟩⟩,
    def_equiv_trans hHA ⟨eHiso⟩⟩

private theorem cor_tensor_mp_aux (G : Graph) :
    ∀ X Y : Graph, GraphEquiv G (tensGraph X Y) → Proves GS G →
      Proves GS X ∧ Proves GS Y := by
  induction G using graphSizeLT_wf.induction with
  | h G ih =>
    intro X Y hEq hG
    by_cases hX : X.card = 0
    · have hPX : Proves GS X := OpenProves.of_iso (isoEmptyOfCardZero hX).symm
        (OpenDerives.refl GS unitGraph)
      have eGY : GraphIso G Y :=
        (Classical.choice hEq).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr (isoEmptyOfCardZero hX)
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl Y)).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.emptyTens Y))
      exact ⟨hPX, OpenProves.of_iso eGY hG⟩
    · by_cases hY : Y.card = 0
      · have hPY : Proves GS Y := OpenProves.of_iso (isoEmptyOfCardZero hY).symm
          (OpenDerives.refl GS unitGraph)
        have eGX : GraphIso G X :=
          (Classical.choice hEq).trans
            ((SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl X) (isoEmptyOfCardZero hY)).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty X))
        exact ⟨OpenProves.of_iso eGX hG, hPY⟩
      · have hd : SeqDeriv GS unitGraph G := seqDeriv_iff_derives.mpr hG
        cases hd with
        | iso hU =>
          have hc : (tensGraph X Y).card = 0 := ((def_equiv_trans hU hEq).card_eq).symm
          have hc' : X.card + Y.card = 0 := by
            rw [← SimpleGraph.FinVertexLabeledGraph.tens_card X Y]
            exact hc
          omega
        | snoc dH hs =>
          rename_i H
          have hlt : GraphSizeLT H G := hs.graphSizeLT_GS
          have hPH : Proves GS H := seqDeriv_iff_derives.mp dH
          rcases hs.iso_right hEq with ⟨C, R, A, B, r, hr, hab, hHA, ⟨eGB⟩⟩
          let eT := SimpleGraph.FinVertexLabeledGraph.tensIso X Y
          let eP := SimpleGraph.FinVertexLabeledGraph.plugIso C R B
          let φ : (Fin X.card ⊕ Fin Y.card) ≃ (Fin C.card ⊕ Fin B.card) :=
            eT.toEquiv.symm.trans (eGB.toEquiv.trans eP.toEquiv)
          by_cases hYout : ∀ y : Fin Y.card, (φ (.inr y)).isLeft
          · let eYX : GraphIso (contextPlug Y Set.univ X) (contextPlug C R B) :=
              ((SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet Y X).trans
                SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans eGB
            have hDout : ∀ y : Fin Y.card,
                (eP (eYX ((SimpleGraph.FinVertexLabeledGraph.plugIso Y Set.univ X).symm
                  (.inl y)))).isLeft := fun y ↦ by
              have hpt : ((SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet Y X).trans
                  SimpleGraph.FinVertexLabeledGraph.Iso.tensComm)
                  ((SimpleGraph.FinVertexLabeledGraph.plugIso Y Set.univ X).symm (.inl y)) =
                  eT.symm (.inr y) := by
                change (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm :
                    (tensGraph Y X).Iso (tensGraph X Y))
                    ((SimpleGraph.FinVertexLabeledGraph.tensIso Y X).symm (.inl y)) =
                  eT.symm (.inr y)
                rw [SimpleGraph.FinVertexLabeledGraph.Iso.tensComm_def]
                change eT.symm ((SimpleGraph.LabeledGraph.Iso.tensComm
                    (G := Y.toLabeledGraph) (H := X.toLabeledGraph))
                    ((SimpleGraph.FinVertexLabeledGraph.tensIso Y X)
                      ((SimpleGraph.FinVertexLabeledGraph.tensIso Y X).symm (.inl y)))) =
                  eT.symm (.inr y)
                rw [(SimpleGraph.FinVertexLabeledGraph.tensIso Y X).apply_symm_apply,
                  SimpleGraph.LabeledGraph.Iso.tensComm_apply_inl]
              have hval : eP (eYX ((SimpleGraph.FinVertexLabeledGraph.plugIso Y Set.univ X).symm
                  (.inl y))) = φ (.inr y) := by
                change eP (eGB (((SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet Y X).trans
                  SimpleGraph.FinVertexLabeledGraph.Iso.tensComm)
                    ((SimpleGraph.FinVertexLabeledGraph.plugIso Y Set.univ X).symm (.inl y)))) = _
                rw [hpt]; rfl
              rw [hval]
              exact hYout y
            obtain ⟨X', hsX, hH'⟩ := seqStep_GS_plug_right_decomp hr hab hHA eYX hDout
            have hH'' : GraphEquiv H (tensGraph X' Y) :=
              def_equiv_trans hH' ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet Y X').trans
                SimpleGraph.FinVertexLabeledGraph.Iso.tensComm⟩
            obtain ⟨hPX', hPY⟩ := ih H hlt X' Y hH'' hPH
            exact ⟨hPX'.trans hsX.to_derives, hPY⟩
          · push Not at hYout
            rcases hYout with ⟨y0, hy0⟩
            by_cases hXout : ∀ x : Fin X.card, (φ (.inl x)).isLeft
            · let eXY : GraphIso (contextPlug X Set.univ Y) (contextPlug C R B) :=
                (SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet X Y).trans eGB
              have hDout : ∀ x : Fin X.card,
                  (eP (eXY ((SimpleGraph.FinVertexLabeledGraph.plugIso X Set.univ Y).symm
                    (.inl x)))).isLeft := fun x ↦ by
                have hpt : (SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet X Y)
                    ((SimpleGraph.FinVertexLabeledGraph.plugIso X Set.univ Y).symm (.inl x)) =
                    eT.symm (.inl x) := rfl
                have hval : eP (eXY ((SimpleGraph.FinVertexLabeledGraph.plugIso X Set.univ Y).symm
                    (.inl x))) = φ (.inl x) := by
                  change eP (eGB ((SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet X Y)
                    ((SimpleGraph.FinVertexLabeledGraph.plugIso X Set.univ Y).symm (.inl x)))) = _
                  rw [hpt]; rfl
                rw [hval]
                exact hXout x
              obtain ⟨Y', hsY, hH'⟩ := seqStep_GS_plug_right_decomp hr hab hHA eXY hDout
              have hH'' : GraphEquiv H (tensGraph X Y') :=
                def_equiv_trans hH' ⟨SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet X Y'⟩
              obtain ⟨hPX, hPY'⟩ := ih H hlt X Y' hH'' hPH
              exact ⟨hPX, hPY'.trans hsY.to_derives⟩
            · push Not at hXout
              rcases hXout with ⟨x0, hx0⟩
              let UX : Set (Fin X.card) := {x | (φ (.inl x)).isRight}
              let UY : Set (Fin Y.card) := {y | (φ (.inr y)).isRight}
              let X1 := X.induce UX
              let Y1 := Y.induce UY
              let eX1 := SimpleGraph.FinVertexLabeledGraph.induceIso X UX
              let eY1 := SimpleGraph.FinVertexLabeledGraph.induceIso Y UY
              have hX1pos : 0 < X1.card := by
                have hx0' : x0 ∈ UX := by
                  cases h : φ (.inl x0) <;> simp [UX, h] at hx0 ⊢
                change 0 < (SimpleGraph.FinVertexLabeledGraph.induce X UX).card
                have := (eX1.symm ⟨x0, hx0'⟩).isLt
                omega
              have hY1pos : 0 < Y1.card := by
                have hy0' : y0 ∈ UY := by
                  cases h : φ (.inr y0) <;> simp [UY, h] at hy0 ⊢
                change 0 < (SimpleGraph.FinVertexLabeledGraph.induce Y UY).card
                have := (eY1.symm ⟨y0, hy0'⟩).isLt
                omega
              let g : Fin B.card → Fin X1.card ⊕ Fin Y1.card := fun b ↦
                match h : φ.symm (.inr b) with
                | .inl x =>
                  .inl (eX1.symm ⟨x, by
                    change (φ (.inl x)).isRight = true
                    rw [← h, Equiv.apply_symm_apply]; rfl⟩)
                | .inr y =>
                  .inr (eY1.symm ⟨y, by
                    change (φ (.inr y)).isRight = true
                    rw [← h, Equiv.apply_symm_apply]; rfl⟩)
              have hg : Function.Bijective g := by
                refine ⟨?_, ?_⟩
                · intro b₁ b₂ h
                  dsimp only [g] at h; split at h <;> split at h
                  · rename_i x₁ hx₁ x₂ hx₂
                    have hx : x₁ = x₂ := congrArg Subtype.val (eX1.symm.injective (Sum.inl.inj h))
                    subst hx; exact Sum.inr.inj (φ.symm.injective (hx₁.trans hx₂.symm))
                  · cases h
                  · cases h
                  · rename_i y₁ hy₁ y₂ hy₂
                    have hy : y₁ = y₂ := congrArg Subtype.val (eY1.symm.injective (Sum.inr.inj h))
                    subst hy; exact Sum.inr.inj (φ.symm.injective (hy₁.trans hy₂.symm))
                · rintro (u | v)
                  · rcases h : φ (.inl (eX1 u).1) with c | b
                    · have hm : (φ (.inl (eX1 u).1)).isRight = true := (eX1 u).2
                      rw [h] at hm; cases hm
                    · refine ⟨b, ?_⟩
                      have hb : φ.symm (.inr b) = .inl (eX1 u).1 := by
                        rw [← h, Equiv.symm_apply_apply]
                      dsimp only [g]; split
                      · rename_i x hx
                        have hsub : (⟨x, by
                            change (φ (.inl x)).isRight = true
                            rw [← hx, Equiv.apply_symm_apply]; rfl⟩ : UX) = eX1 u :=
                          Subtype.ext (Sum.inl.inj (hx.symm.trans hb))
                        rw [hsub, eX1.symm_apply_apply]
                      · rename_i y hy; rw [hb] at hy; cases hy
                  · rcases h : φ (.inr (eY1 v).1) with c | b
                    · have hm : (φ (.inr (eY1 v).1)).isRight = true := (eY1 v).2
                      rw [h] at hm; cases hm
                    · refine ⟨b, ?_⟩
                      have hb : φ.symm (.inr b) = .inr (eY1 v).1 := by
                        rw [← h, Equiv.symm_apply_apply]
                      dsimp only [g]; split
                      · rename_i x hx; rw [hb] at hx; cases hx
                      · rename_i y hy
                        have hsub : (⟨y, by
                            change (φ (.inr y)).isRight = true
                            rw [← hy, Equiv.apply_symm_apply]; rfl⟩ : UY) = eY1 v :=
                          Subtype.ext (Sum.inr.inj (hy.symm.trans hb))
                        rw [hsub, eY1.symm_apply_apply]
              have hφ_adj : ∀ u v : Fin X.card ⊕ Fin Y.card,
                  (C.toLabeledGraph.plug R B.toLabeledGraph).graph.Adj (φ u) (φ v) ↔
                  (X.toLabeledGraph.tens Y.toLabeledGraph).graph.Adj u v := fun u v ↦ by
                change (C.toLabeledGraph.plug R B.toLabeledGraph).graph.Adj
                  (eP (eGB (eT.symm u))) (eP (eGB (eT.symm v))) ↔ _
                rw [eP.map_adj_iff, eGB.map_adj_iff, eT.symm.map_adj_iff]
              have hφ_lbl : ∀ u : Fin X.card ⊕ Fin Y.card,
                  (C.toLabeledGraph.plug R B.toLabeledGraph).label (φ u) =
                  (X.toLabeledGraph.tens Y.toLabeledGraph).label u := fun u ↦ by
                change (C.toLabeledGraph.plug R B.toLabeledGraph).label (eP (eGB (eT.symm u))) = _
                rw [eP.map_label, eGB.map_label, eT.symm.map_label]
              let eMid : B.toLabeledGraph.Iso (X1.toLabeledGraph.tens Y1.toLabeledGraph) :=
                SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.ofBijective g hg)
                  (fun {b₁ b₂} ↦ by
                    change (X1.toLabeledGraph.tens Y1.toLabeledGraph).graph.Adj (g b₁) (g b₂) ↔ _
                    have h1 := hφ_adj (φ.symm (.inr b₁)) (φ.symm (.inr b₂))
                    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
                      SimpleGraph.LabeledGraph.plug_adj_inr_inr] at h1
                    dsimp only [g]
                    split <;> split
                    · rename_i x₁ hx₁ x₂ hx₂
                      rw [hx₁, hx₂, SimpleGraph.LabeledGraph.tens_adj_inl] at h1
                      rw [h1, SimpleGraph.LabeledGraph.tens_adj_inl]
                      exact eX1.symm.map_adj_iff (u := ⟨x₁, _⟩) (v := ⟨x₂, _⟩)
                    · rename_i x₁ hx₁ y₂ hy₂
                      rw [hx₁, hy₂] at h1
                      rw [h1]; simp
                    · rename_i y₁ hy₁ x₂ hx₂
                      rw [hy₁, hx₂] at h1
                      rw [h1]; simp
                    · rename_i y₁ hy₁ y₂ hy₂
                      rw [hy₁, hy₂, SimpleGraph.LabeledGraph.tens_adj_inr] at h1
                      rw [h1, SimpleGraph.LabeledGraph.tens_adj_inr]
                      exact eY1.symm.map_adj_iff (u := ⟨y₁, _⟩) (v := ⟨y₂, _⟩))
                  (fun b ↦ by
                    change (X1.toLabeledGraph.tens Y1.toLabeledGraph).label (g b) =
                      B.toLabeledGraph.label b
                    have hL := hφ_lbl (φ.symm (.inr b))
                    rw [Equiv.apply_symm_apply, SimpleGraph.LabeledGraph.plug_label_inr] at hL
                    dsimp only [g]; split
                    · rename_i x hx
                      rw [hx, SimpleGraph.LabeledGraph.tens_label_inl] at hL
                      rw [hL, SimpleGraph.LabeledGraph.tens_label_inl]
                      exact eX1.symm.map_label ⟨x, _⟩
                    · rename_i y hy
                      rw [hy, SimpleGraph.LabeledGraph.tens_label_inr] at hL
                      rw [hL, SimpleGraph.LabeledGraph.tens_label_inr]
                      exact eY1.symm.map_label ⟨y, _⟩)
              exact absurd ⟨eMid.trans (SimpleGraph.FinVertexLabeledGraph.tensIso X1 Y1).symm⟩
                (gs_rule_concl_not_iso_tens hr hab hX1pos hY1pos)

/-- Corollary `cor:tensor`: `A ⊗ B` is provable in `GS` iff both `A` and `B` are provable in
`GS`. -/
public theorem cor_tensor (A B : Graph) :
    Proves GS (tensGraph A B) ↔ Proves GS A ∧ Proves GS B := by
  constructor
  · exact cor_tensor_mp_aux (tensGraph A B) A B (def_equiv_refl _)
  · rintro ⟨hA, hB⟩
    exact (OpenDerives.of_iso
      (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty unitGraph).symm).trans
        (OpenDerives.tens hA hB)

private theorem proves_bigTensGraph_iff {n : ℕ} (M : Fin n → Graph) :
    Proves GS (bigTensGraph M) ↔ ∀ i : Fin n, Proves GS (M i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      exact OpenProves.of_iso (LinearLogic.graphBigTensZeroIso M).symm
        (OpenDerives.refl GS unitGraph)
  | succ n ih =>
    constructor
    · intro h i
      have h' : Proves GS (tensGraph (M 0) (bigTensGraph (fun k ↦ M k.succ))) :=
        OpenProves.of_iso (LinearLogic.graphBigTensSuccIso M) h
      obtain ⟨h0, hrest⟩ := (cor_tensor _ _).mp h'
      exact Fin.cases h0 (fun k ↦ (ih _).mp hrest k) i
    · intro h
      have h0 : Proves GS (M 0) := h 0
      have hrest : Proves GS (bigTensGraph (fun k ↦ M k.succ)) := (ih _).mpr fun k ↦ h k.succ
      exact OpenProves.of_iso (LinearLogic.graphBigTensSuccIso M).symm
        ((cor_tensor _ _).mpr ⟨h0, hrest⟩)

private theorem fin_cast_adj_iff' {G H : Graph} (h : G = H) (u v : Fin G.card) :
    H.graph.Adj (Fin.cast (congrArg Graph.card h) u) (Fin.cast (congrArg Graph.card h) v) ↔
      G.graph.Adj u v := by
  subst h; rfl

private theorem fin_cast_label_eq' {G H : Graph} (h : G = H) (u : Fin G.card) :
    H.label (Fin.cast (congrArg Graph.card h) u) = G.label u := by
  subst h; rfl

private theorem exists_compose_as_plug_iso {n : ℕ} (P : SimpleGraph (Fin n)) (M : Fin n → Graph)
    (i : Fin n) :
    let D := skeletonCompose P (Function.update M i unitGraph)
    let S : Set (Fin D.card) := {v | P.Adj (finSigmaFinEquiv.symm v).1 i}
    ∃ e : GraphIso (skeletonCompose P M) (contextPlug D S (M i)),
      ∀ d : Fin D.card,
        ((SimpleGraph.FinVertexLabeledGraph.composeIso P M)
          (e.symm ((SimpleGraph.FinVertexLabeledGraph.plugIso D S (M i)).symm
            (.inl d)))).1 ≠ i := by
  intro D S
  let M0 := Function.update M i unitGraph
  let eM := SimpleGraph.FinVertexLabeledGraph.composeIso P M
  let eD := SimpleGraph.FinVertexLabeledGraph.composeIso P M0
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso D S (M i)
  let f : ((j : Fin n) × Fin (M j).card) → ((j : Fin n) × Fin (M0 j).card) ⊕ Fin (M i).card :=
    fun ⟨j, u⟩ ↦
      if h : j = i then
        Sum.inr (Fin.cast (congrArg (fun k ↦ (M k).card) h) u)
      else
        Sum.inl ⟨j, Fin.cast (congrArg Graph.card (Function.update_of_ne h unitGraph M).symm) u⟩
  let g : ((j : Fin n) × Fin (M0 j).card) ⊕ Fin (M i).card → ((j : Fin n) × Fin (M j).card) :=
    fun
    | Sum.inl ⟨j, u⟩ =>
      if h : j = i then
        False.elim (Fin.elim0 (Fin.cast (by subst h; simp [M0]) u))
      else
        ⟨j, Fin.cast (congrArg Graph.card (Function.update_of_ne h unitGraph M)) u⟩
    | Sum.inr u => ⟨i, u⟩
  let eqv : ((j : Fin n) × Fin (M j).card) ≃ (((j : Fin n) × Fin (M0 j).card) ⊕ Fin (M i).card) :=
    { toFun := f
      invFun := g
      left_inv := fun ⟨j, u⟩ ↦ by
        by_cases h : j = i
        · subst h; simp [f, g]
        · simp [f, g, h]
      right_inv := fun x ↦ by
        rcases x with ⟨j, u⟩ | u
        · by_cases h : j = i
          · subst h; exact Fin.elim0 (Fin.cast (by simp [M0]) u)
          · simp [f, g, h]
        · simp [f, g] }
  let R' : Set ((j : Fin n) × Fin (M0 j).card) := {p | P.Adj p.1 i}
  let eMid : (SimpleGraph.LabeledGraph.compose P (fun j ↦ (M j).toLabeledGraph)).Iso
      ((SimpleGraph.LabeledGraph.compose P (fun j ↦ (M0 j).toLabeledGraph)).plug R'
        (M i).toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨j₁, u₁⟩; rcases y with ⟨j₂, u₂⟩
        by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
        · subst h1; subst h2
          simp only [eqv, Equiv.coe_fn_mk, f, dite_true,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.compose_adj_mk_same]
          rfl
        · subst h1
          have hne : j₁ ≠ j₂ := fun he ↦ h2 he.symm
          simp only [eqv, Equiv.coe_fn_mk, f, dite_true, h2, dite_false,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl, Set.mem_ofPred_eq, R',
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
          exact P.adj_comm j₂ j₁
        · subst h2
          simp only [eqv, Equiv.coe_fn_mk, f, h1, dite_false, dite_true,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr, Set.mem_ofPred_eq, R',
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne h1]
        · simp only [eqv, Equiv.coe_fn_mk, f, h1, h2, dite_false,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          rcases eq_or_ne j₁ j₂ with rfl | hne
          · simp only [SimpleGraph.LabeledGraph.compose_adj_mk_same]
            exact fin_cast_adj_iff' (Function.update_of_ne h1 unitGraph M).symm u₁ u₂
          · simp only [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne])
      (fun ⟨j, u⟩ ↦ by
        by_cases h : j = i
        · subst h
          simp only [eqv, Equiv.coe_fn_mk, f, dite_true,
            SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.compose_label_mk]
          rfl
        · simp only [eqv, Equiv.coe_fn_mk, f, h, dite_false,
            SimpleGraph.LabeledGraph.plug_label_inl, SimpleGraph.LabeledGraph.compose_label_mk]
          exact fin_cast_label_eq' (Function.update_of_ne h unitGraph M).symm u)
  have hR : ∀ p : (j : Fin n) × Fin (M0 j).card, p ∈ R' ↔ eD.symm p ∈ S := by
    intro p
    change P.Adj p.1 i ↔ P.Adj (finSigmaFinEquiv.symm (eD.symm p)).1 i
    rw [SimpleGraph.FinVertexLabeledGraph.composeIso_symm_apply, Equiv.symm_apply_apply]
  let eBack := SimpleGraph.LabeledGraph.Iso.plugCongr eD.symm
    (SimpleGraph.LabeledGraph.Iso.refl (M i).toLabeledGraph) hR
  refine ⟨eM.trans (eMid.trans (eBack.trans ePlug.symm)), fun d ↦ ?_⟩
  have hpD : (eD d).1 ≠ i := by
    intro heq
    have h0 : (M0 (eD d).1).card = 0 := by rw [heq]; simp [M0]
    exact Fin.elim0 (Fin.cast h0 (eD d).2)
  have hstep : eM ((eM.trans (eMid.trans (eBack.trans ePlug.symm))).symm (ePlug.symm (.inl d))) =
      g (.inl (eD d)) := by
    change eM (eM.symm (eMid.symm (eBack.symm (ePlug (ePlug.symm (.inl d)))))) = g (.inl (eD d))
    rw [eM.apply_symm_apply, ePlug.apply_symm_apply]
    have hb : eBack.symm (.inl d) = .inl (eD d) :=
      eBack.injective (by
        rw [eBack.apply_symm_apply]
        change Sum.inl d = Sum.inl (eD.symm (eD d))
        rw [eD.symm_apply_apply])
    rw [hb]; rfl
  change (eM ((eM.trans (eMid.trans (eBack.trans ePlug.symm))).symm
    (ePlug.symm (.inl d)))).1 ≠ i
  rw [hstep]
  rcases hpd : eD d with ⟨j, u⟩
  have hj : j ≠ i := by rw [hpd] at hpD; exact hpD
  simp only [g, hj, dite_false]
  exact hj

private theorem cor_prime_mp_aux (G : Graph) :
    ∀ {n : ℕ} (_hn : 4 ≤ n) (P : SimpleGraph (Fin n)) (_hP : P.IsPrimeGraph)
      (M : Fin n → Graph) (_hM : ∀ i, 0 < (M i).card),
      GraphEquiv G (skeletonCompose P M) → Proves GS G →
      ∃ i : Fin n, Proves GS (M i) ∧
        Proves GS (skeletonCompose P (Function.update M i unitGraph)) := by
  induction G using graphSizeLT_wf.induction with
  | h G ih =>
    intro n hn P hP M hM hEq hG
    have hd : SeqDeriv GS unitGraph G := seqDeriv_iff_derives.mpr hG
    cases hd with
    | iso hU =>
      have hc : (skeletonCompose P M).card = 0 := ((def_equiv_trans hU hEq).card_eq).symm
      have hc' : (skeletonCompose P M).card = ∑ i : Fin n, (M i).card :=
        SimpleGraph.FinVertexLabeledGraph.compose_card P M
      have h0 := hM ⟨0, by omega⟩
      have hle := Finset.single_le_sum (f := fun i : Fin n ↦ (M i).card) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      omega
    | snoc dH hs =>
      rename_i H
      have hlt : GraphSizeLT H G := hs.graphSizeLT_GS
      have hPH : Proves GS H := seqDeriv_iff_derives.mp dH
      rcases hs.iso_right hEq with ⟨C, R, A, B, r, hr, hab, hHA, ⟨eGB⟩⟩
      let eComp := SimpleGraph.FinVertexLabeledGraph.composeIso P M
      let eP := SimpleGraph.FinVertexLabeledGraph.plugIso C R B
      let φ : ((j : Fin n) × Fin (M j).card) ≃ (Fin C.card ⊕ Fin B.card) :=
        eComp.toEquiv.symm.trans (eGB.toEquiv.trans eP.toEquiv)
      have hφ_adj : ∀ u v : (j : Fin n) × Fin (M j).card,
          (C.toLabeledGraph.plug R B.toLabeledGraph).graph.Adj (φ u) (φ v) ↔
          (SimpleGraph.LabeledGraph.compose P (fun j ↦ (M j).toLabeledGraph)).graph.Adj u v :=
        fun u v ↦ by
          change (C.toLabeledGraph.plug R B.toLabeledGraph).graph.Adj
            (eP (eGB (eComp.symm u))) (eP (eGB (eComp.symm v))) ↔ _
          rw [eP.map_adj_iff, eGB.map_adj_iff, eComp.symm.map_adj_iff]
      let U : Set ((j : Fin n) × Fin (M j).card) := {p | (φ p).isRight}
      have hUmod :
          (SimpleGraph.LabeledGraph.compose P (fun j ↦ (M j).toLabeledGraph)).graph.IsModule U := by
        intro v hv x y hx hy
        rcases hv' : φ v with c | b
        · rcases hx' : φ x with c₁ | b₁
          · simp [U, hx'] at hx
          · rcases hy' : φ y with c₂ | b₂
            · simp [U, hy'] at hy
            · rw [← hφ_adj v x, ← hφ_adj v y, hv', hx', hy',
                SimpleGraph.LabeledGraph.plug_adj_inl_inr,
                SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        · exact absurd (by simp [U, hv']) hv
      let I_U : Set (Fin n) := {i | ∃ u : Fin (M i).card, ⟨i, u⟩ ∈ U}
      have hIUmod : P.IsModule I_U := by
        intro j hj i₁ i₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        have hj1 : j ≠ i₁ := fun heq ↦ hj (heq ▸ ⟨u₁, hu₁⟩)
        have hj2 : j ≠ i₂ := fun heq ↦ hj (heq ▸ ⟨u₂, hu₂⟩)
        let w : Fin (M j).card := ⟨0, hM j⟩
        have hwnot : (⟨j, w⟩ : (k : Fin n) × Fin (M k).card) ∉ U := fun hm ↦ hj ⟨w, hm⟩
        have hm := hUmod hwnot hu₁ hu₂
        rwa [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hj1,
          SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hj2] at hm
      have hBpos : 0 < B.card := gs_rule_concl_pos hr hab
      have hIU_ne : I_U.Nonempty := by
        let p := φ.symm (.inr ⟨0, hBpos⟩)
        exact ⟨p.1, p.2, by simp [U, p]⟩
      have htriv := hP hIUmod
      rw [SimpleGraph.isTrivialModule_iff] at htriv
      rcases htriv with hIU_univ | hIU_sub
      · -- Case B: `I_U = Set.univ`, so `U = Set.univ` and `C.card = 0`
        have hU_univ : U = Set.univ := by
          ext ⟨i, u⟩
          simp only [Set.mem_univ, iff_true]
          by_contra hnot
          obtain ⟨j₁, hj₁⟩ := hP.exists_adj_of_three_le (by simp; omega) i
          obtain ⟨j₂, hne₂, hj₂⟩ := hP.exists_not_adj_of_three_le (by simp; omega) i
          have hne₁ : i ≠ j₁ := P.ne_of_adj hj₁
          obtain ⟨w₁, hw₁⟩ : j₁ ∈ I_U := hIU_univ ▸ Set.mem_univ j₁
          obtain ⟨w₂, hw₂⟩ : j₂ ∈ I_U := hIU_univ ▸ Set.mem_univ j₂
          have hm := hUmod hnot hw₁ hw₂
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne₁,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne₂] at hm
          exact hj₂ (hm.mp hj₁)
        have hC0 : C.card = 0 := by
          by_contra hCne
          let c0 : Fin C.card := ⟨0, Nat.pos_of_ne_zero hCne⟩
          have hmem : φ.symm (.inl c0) ∈ U := hU_univ ▸ Set.mem_univ _
          simp [U] at hmem
        have eC0 := isoEmptyOfCardZero hC0
        have ePM_B : GraphIso (skeletonCompose P M) B :=
          eGB.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eC0
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl B) (fun v ↦ Fin.elim0 (hC0 ▸ v))).trans
            ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph B).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar B)))
        have eH_A : GraphIso H A :=
          (Classical.choice hHA).trans ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eC0
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) (fun v ↦ Fin.elim0 (hC0 ▸ v))).trans
            ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph A).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar A)))
        rw [GS_eq] at hr
        rcases hr with rfl | rfl | rfl
        · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
          exact False.elim ((SimpleGraph.FinVertexLabeledGraph.not_par_iso_prime_compose
            (by simp) (by simp) hn hP hM).false ePM_B.symm)
        · rcases ssdr_iff.mp hab with ⟨B₀, S, A₀, ⟨s, _⟩, hA₀, rfl, rfl⟩
          have hB₀ : 0 < B₀.card := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ s)
          exact False.elim ((SimpleGraph.FinVertexLabeledGraph.not_par_iso_prime_compose
            hB₀ hA₀ hn hP hM).false ePM_B.symm)
        · rcases pdr_iff.mp hab with ⟨m, P', M', N', hm, hP', hM', rfl, rfl⟩
          have hM'pos : 0 < (skeletonCompose P'ᶜ M').card := by
            change 0 < (SimpleGraph.FinVertexLabeledGraph.compose P'ᶜ M').card
            rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
            exact lt_of_lt_of_le (hM' ⟨0, by omega⟩)
              (Finset.single_le_sum (f := fun j : Fin m ↦ (M' j).card) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
          by_cases hN'0 : (skeletonCompose P' N').card = 0
          · have hN'each : ∀ j : Fin m, (N' j).card = 0 := fun j ↦ by
              have hN'sum : ∑ k : Fin m, (N' k).card = 0 :=
                (SimpleGraph.FinVertexLabeledGraph.compose_card P' N').symm.trans hN'0
              exact Nat.eq_zero_of_le_zero (hN'sum ▸ Finset.single_le_sum
                (f := fun k ↦ (N' k).card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
            have eB_comp : GraphIso (skeletonCompose P M) (skeletonCompose P'ᶜ M') :=
              ePM_B.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (isoEmptyOfCardZero hN'0)).trans
                (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _))
            have eA_tens : GraphIso (bigTensGraph (fun j ↦ parGraph (M' j) (N' j)))
                (bigTensGraph M') :=
              SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr
                (SimpleGraph.Iso.refl (G := (⊤ : SimpleGraph (Fin m))))
                (fun j ↦ (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                  (isoEmptyOfCardZero (hN'each j))).trans
                  (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _))
            have hPM' : ∀ j : Fin m, Proves GS (M' j) :=
              (proves_bigTensGraph_iff M').mp (OpenProves.of_iso (eH_A.trans eA_tens) hPH)
            obtain ⟨_, huniq⟩ := gallai_prime_uniqueness (by omega) hP hM
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (by omega)
              (SimpleGraph.isPrimeGraph_compl.mpr hP') hM' eB_comp
            obtain ⟨ePP', hMeq⟩ := huniq hn
            have hPM : ∀ i : Fin n, Proves GS (M i) := fun i ↦
              OpenProves.of_iso (Classical.choice (hMeq i)).symm (hPM' (ePP' i))
            let i0 : Fin n := ⟨0, by omega⟩
            let M'' := Function.update M i0 unitGraph
            have hPM'' : ∀ i : Fin n, Proves GS (M'' i) := fun i ↦ by
              by_cases hi : i = i0
              · subst hi
                simp only [M'', Function.update_self]
                exact OpenDerives.refl GS unitGraph
              · simp only [M'', Function.update_of_ne hi]
                exact hPM i
            have hTens : Proves GS (bigTensGraph M'') := (proves_bigTensGraph_iff M'').mpr hPM''
            have dG : Derives GS (bigTensGraph M'') (skeletonCompose P M'') := by
              have ePrem : GraphIso (bigTensGraph M'')
                  (bigTensGraph (fun i ↦ parGraph (M'' i) unitGraph)) :=
                SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr
                  (SimpleGraph.Iso.refl (G := (⊤ : SimpleGraph (Fin n))))
                  (fun i ↦ (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty (M'' i)).symm)
              have d1 : Derives GS (bigTensGraph (fun i ↦ parGraph (M'' i) unitGraph))
                  (parGraph (skeletonCompose P M'') (skeletonCompose Pᶜ (fun _ ↦ unitGraph))) :=
                lem_g_down_skeleton P M'' (fun _ ↦ unitGraph) (fun _ _ ↦ rfl)
              have hEmptyCard : (skeletonCompose Pᶜ (fun _ ↦ unitGraph)).card = 0 := by
                change (SimpleGraph.FinVertexLabeledGraph.compose Pᶜ (fun _ ↦ unitGraph)).card = 0
                rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
                simp
              have eConcl : GraphIso
                  (parGraph (skeletonCompose P M'') (skeletonCompose Pᶜ (fun _ ↦ unitGraph)))
                  (skeletonCompose P M'') :=
                (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                  (isoEmptyOfCardZero hEmptyCard)).trans
                  (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _)
              exact (OpenDerives.of_iso ePrem).trans (d1.trans (OpenDerives.of_iso eConcl))
            exact ⟨i0, hPM i0, hTens.trans dG⟩
          · exact False.elim ((SimpleGraph.FinVertexLabeledGraph.not_par_iso_prime_compose
              hM'pos (Nat.pos_of_ne_zero hN'0) hn hP hM).false ePM_B.symm)
      · -- Case A: `I_U` is a singleton `{i}`, so `B` lies inside fiber `M i`
        rcases hIU_ne with ⟨i, hi⟩
        have hBinI : ∀ b : Fin B.card, (φ.symm (.inr b)).1 = i := fun b ↦
          hIU_sub ⟨(φ.symm (.inr b)).2, by simp [U]⟩ hi
        let D := skeletonCompose P (Function.update M i unitGraph)
        let S : Set (Fin D.card) := {v | P.Adj (finSigmaFinEquiv.symm v).1 i}
        obtain ⟨eAsPlug, hAsPlugFst⟩ := exists_compose_as_plug_iso P M i
        let eDZ_CB : GraphIso (contextPlug D S (M i)) (contextPlug C R B) :=
          eAsPlug.symm.trans eGB
        have hDout : ∀ d : Fin D.card,
            (eP (eDZ_CB ((SimpleGraph.FinVertexLabeledGraph.plugIso D S (M i)).symm
              (.inl d)))).isLeft := fun d ↦ by
          by_contra hnot
          have hright : ∃ b : Fin B.card,
              eP (eDZ_CB ((SimpleGraph.FinVertexLabeledGraph.plugIso D S (M i)).symm (.inl d))) =
                .inr b := by
            cases h : eP (eDZ_CB ((SimpleGraph.FinVertexLabeledGraph.plugIso D S (M i)).symm
              (.inl d))) with
            | inl c => rw [h] at hnot; simp at hnot
            | inr b => exact ⟨b, rfl⟩
          rcases hright with ⟨b, hb⟩
          have hpt : eComp (eAsPlug.symm ((SimpleGraph.FinVertexLabeledGraph.plugIso D S (M i)).symm
              (.inl d))) = φ.symm (.inr b) := by
            have h1 : φ (eComp (eAsPlug.symm
                ((SimpleGraph.FinVertexLabeledGraph.plugIso D S (M i)).symm (.inl d)))) =
                  .inr b := by
              change eP (eGB (eComp.symm (eComp (eAsPlug.symm
                ((SimpleGraph.FinVertexLabeledGraph.plugIso D S (M i)).symm (.inl d)))))) = .inr b
              rw [eComp.symm_apply_apply]
              exact hb
            rw [← h1, Equiv.symm_apply_apply]
          exact hAsPlugFst d ((congrArg Sigma.fst hpt).trans (hBinI b))
        obtain ⟨Mi', hsMi, hH'⟩ := seqStep_GS_plug_right_decomp hr hab hHA eDZ_CB hDout
        have hH'' : GraphEquiv H (skeletonCompose P (Function.update M i Mi')) :=
          def_equiv_trans hH' ⟨(composeUpdateAsPlugIso P M i Mi').symm⟩
        by_cases hMi0 : Mi'.card = 0
        · have hPMi' : Proves GS Mi' :=
            OpenProves.of_iso (isoEmptyOfCardZero hMi0).symm (OpenDerives.refl GS unitGraph)
          have hPMi : Proves GS (M i) := hPMi'.trans hsMi.to_derives
          have eU : GraphIso (skeletonCompose P (Function.update M i Mi'))
              (skeletonCompose P (Function.update M i unitGraph)) :=
            SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := P))
              fun j ↦ by
                by_cases hj : j = i
                · subst hj; simpa using isoEmptyOfCardZero hMi0
                · simp only [Function.update_of_ne hj, RelIso.refl_apply]
                  exact SimpleGraph.FinVertexLabeledGraph.Iso.refl _
          exact ⟨i, hPMi, OpenProves.of_iso ((Classical.choice hH'').trans eU) hPH⟩
        · have hM'pos : ∀ j : Fin n, 0 < (Function.update M i Mi' j).card := fun j ↦ by
            by_cases hj : j = i
            · subst hj; simp [Nat.pos_of_ne_zero hMi0]
            · simp [hj, hM j]
          obtain ⟨j, hPj, hPrest⟩ := ih H hlt hn P hP (Function.update M i Mi') hM'pos hH'' hPH
          by_cases hji : j = i
          · subst hji
            have hPj' : Proves GS Mi' := by simpa using hPj
            have hupd : Function.update (Function.update M j Mi') j unitGraph =
                Function.update M j unitGraph := Function.update_idem _ _ _
            rw [hupd] at hPrest
            exact ⟨j, hPj'.trans hsMi.to_derives, hPrest⟩
          · have hPj' : Proves GS (M j) := by simpa [hji] using hPj
            have hupd1 : Function.update (Function.update M i Mi') j unitGraph =
                Function.update (Function.update M j unitGraph) i Mi' :=
              Function.update_comm (Ne.symm hji) _ _ _
            have hsUpd : SeqStep GS
                (skeletonCompose P (Function.update (Function.update M j unitGraph) i Mi'))
                (skeletonCompose P (Function.update M j unitGraph)) := by
              have hMi_step : SeqStep GS
                  (Function.update (Function.update M j unitGraph) i Mi' i) (M i) := by
                rw [Function.update_self]
                exact hsMi
              have hstep := SeqStep.compose_update P
                (Function.update (Function.update M j unitGraph) i Mi') i hMi_step
              have hupd2 : Function.update
                  (Function.update (Function.update M j unitGraph) i Mi') i (M i) =
                  Function.update M j unitGraph := by
                rw [Function.update_idem]
                have hMi_eq : Function.update M j unitGraph i = M i :=
                  Function.update_of_ne (Ne.symm hji) _ _
                rw [← hMi_eq, Function.update_eq_self]
              rwa [hupd2] at hstep
            rw [hupd1] at hPrest
            exact ⟨j, hPj', hPrest.trans hsUpd.to_derives⟩

/-- Corollary `cor:prime`: a prime composition `P[M₁, …, Mₙ]` (`P` prime, `n ≥ 4`, all `Mᵢ`
nonempty) is provable in `GS` iff some `Mᵢ` is provable and the punctured composition
`P[M₁, …, ◦, …, Mₙ]` is provable. -/
public theorem cor_prime {n : ℕ} (hn : 4 ≤ n) (P : SimpleGraph (Fin n)) (hP : P.IsPrimeGraph)
    (M : Fin n → Graph) (hM : ∀ i, 0 < (M i).card) :
    Proves GS (skeletonCompose P M) ↔
      ∃ i : Fin n, Proves GS (M i) ∧
        Proves GS (skeletonCompose P (Function.update M i unitGraph)) := by
  constructor
  · exact cor_prime_mp_aux (skeletonCompose P M) hn P hP M hM (def_equiv_refl _)
  · rintro ⟨i, hMi, hRest⟩
    let C := skeletonCompose P (Function.update M i unitGraph)
    let R : Set (Fin C.card) := {v | P.Adj (finSigmaFinEquiv.symm v).1 i}
    have hPlug : Proves GS (contextPlug C R (M i)) := lem_context_two C (M i) R hRest hMi
    have e : GraphIso (contextPlug C R (M i)) (skeletonCompose P M) :=
      (composeUpdateAsPlugIso P M i (M i)).symm.trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp))
    exact OpenProves.of_iso e hPlug

end

end Papers.arxiv_2012_01102
