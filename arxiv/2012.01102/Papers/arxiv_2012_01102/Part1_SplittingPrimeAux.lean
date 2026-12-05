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

public import Papers.arxiv_2012_01102.Part1_SplittingAtom

/-!
# Prime-Splitting Induced-Subgraph Isomorphism Helpers

Provides `derives_compose_pull_fiber` and induced-subgraph isomorphisms under `skeletonCompose`,
`parGraph`, and `tensGraph` used in the prime-splitting case analysis (Section 6 / Appendix A of
Acclavio, Horne, and Straßburger 2022). All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

public section

/-- Pulls any single fiber `N j` out of a skeleton composition `Q(N)` to a top-level `⅋` in `GS`. -/
theorem derives_compose_pull_fiber {k : ℕ} (Q : SimpleGraph (Fin k))
    (N : Fin k → Graph) (j : Fin k) :
    Derives GS (skeletonCompose Q N)
      (parGraph (N j) (skeletonCompose Q (Function.update N j unitGraph))) := by
  classical
  have hEq : Function.update N j (N j) = N := Function.update_eq_self j N
  have e0 : GraphIso (skeletonCompose Q N)
      (skeletonCompose Q (Function.update N j (N j))) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hEq])
  have e1 := composeUpdateAsPlugIso Q N j (N j)
  let C₁ : Graph := skeletonCompose Q (Function.update N j unitGraph)
  let R₁ : Set (Fin C₁.card) := {v | Q.Adj (finSigmaFinEquiv.symm v).1 j}
  have hStep : Derives GS (contextPlug C₁ R₁ (N j)) (parGraph C₁ (N j)) := by
    by_cases hR : R₁.Nonempty
    · by_cases hNj : (N j).card = 0
      · have eZ : GraphIso (N j) unitGraph := isoEmptyOfCardZero hNj
        have eL : GraphIso (contextPlug C₁ R₁ (N j)) C₁ :=
          (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl C₁) eZ (fun _ ↦ Iff.rfl)).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty C₁ R₁)
        have eR : GraphIso (parGraph C₁ (N j)) C₁ :=
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl C₁) eZ).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty C₁)
        exact LinearLogic.OpenDerives.of_iso (eL.trans eR.symm)
      · exact LinearLogic.OpenDerives.of_step (r := ssdr) (by rw [GS_eq]; simp)
          ⟨C₁, R₁, N j, hR, Nat.pos_of_ne_zero hNj, rfl, rfl⟩
    · have hEmpty : R₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
      exact LinearLogic.OpenDerives.of_iso
        (by rw [hEmpty]; exact SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet C₁ (N j))
  exact (LinearLogic.OpenDerives.of_iso (e0.trans e1)).trans
    (hStep.trans (LinearLogic.OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm))

/-- Transport of `induce` across a `GraphIso`. -/
noncomputable def induce_iso_of_iso {G H : Graph} (e : GraphIso G H) (U : Set (Fin G.card)) :
    GraphIso (G.induce U) (H.induce {w | e.symm w ∈ U}) := by
  classical
  let eG := SimpleGraph.FinVertexLabeledGraph.induceIso G U
  let eH := SimpleGraph.FinVertexLabeledGraph.induceIso H {w | e.symm w ∈ U}
  let f : {v : Fin G.card // v ∈ U} ≃ {w : Fin H.card // e.symm w ∈ U} :=
    { toFun := fun v ↦ ⟨e v.1, by simp only [e.symm_apply_apply]; exact v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, w.2⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  exact eG.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv f
    (fun {u v} ↦ e.map_adj_iff (u := u.1) (v := v.1))
    (fun v ↦ graphIso_map_label e v.1)).trans eH.symm)

/-- Replacing fiber `ℓ` of `skeletonCompose Q F` with `unitGraph` yields the induced subgraph on
the complement of fiber `ℓ`. -/
noncomputable def compose_update_unit_iso_induce {k : ℕ} (Q : SimpleGraph (Fin k))
    (F : Fin k → Graph) (ℓ : Fin k) :
    GraphIso (skeletonCompose Q (Function.update F ℓ unitGraph))
      ((skeletonCompose Q F).induce
        {v | (SimpleGraph.FinVertexLabeledGraph.composeIso Q F v).1 ≠ ℓ}) := by
  classical
  let F' : Fin k → Graph := Function.update F ℓ unitGraph
  have hF'ℓ : F' ℓ = unitGraph := Function.update_self ℓ unitGraph F
  have hF'ne : ∀ {i : Fin k}, i ≠ ℓ → F' i = F i := fun hi ↦ Function.update_of_ne hi unitGraph F
  let eU := SimpleGraph.FinVertexLabeledGraph.composeIso Q F'
  let eF := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let U : Set (Fin (skeletonCompose Q F).card) := {v | (eF v).1 ≠ ℓ}
  let eInd := SimpleGraph.FinVertexLabeledGraph.induceIso (skeletonCompose Q F) U
  let f : (Σ i : Fin k, Fin (F' i).card) →
      {v : Fin (skeletonCompose Q F).card // v ∈ U} := fun x ↦
    if hx : x.1 = ℓ then
      Fin.elim0 (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
        (show F' x.1 = unitGraph by rw [hx]; exact hF'ℓ)) x.2)
    else
      ⟨eF.symm ⟨x.1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hx)) x.2⟩,
        by change (eF (eF.symm _)).1 ≠ ℓ; rw [eF.apply_symm_apply]; exact hx⟩
  let g : {v : Fin (skeletonCompose Q F).card // v ∈ U} →
      (Σ i : Fin k, Fin (F' i).card) := fun v ↦
    ⟨(eF v.1).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne v.2).symm)
      (eF v.1).2⟩
  have hLeft : Function.LeftInverse g f := by
    rintro ⟨i, u⟩
    by_cases hi : i = ℓ
    · exact Fin.elim0 (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
        (show F' i = unitGraph by rw [hi]; exact hF'ℓ)) u)
    · have hf : f ⟨i, u⟩ =
          ⟨eF.symm ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hi)) u⟩,
            by change (eF (eF.symm _)).1 ≠ ℓ; rw [eF.apply_symm_apply]; exact hi⟩ := by
        simp only [f, hi, dite_false]
      rw [hf]; dsimp only [g]
      have h1 : eF (eF.symm ⟨i,
        Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hi))
          u⟩) = ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hi)) u⟩ :=
        eF.apply_symm_apply _
      have h2 : ∀ (p : Σ j : Fin k, Fin (F j).card) (hp : p.1 ≠ ℓ)
          (heq : p = ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hi)) u⟩),
          (⟨p.1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hp).symm) p.2⟩ :
            Σ j : Fin k, Fin (F' j).card) = ⟨i, u⟩ := by
        intro p hp heq; subst heq; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
      exact h2 _ (by rw [h1]; exact hi) h1
  have hRight : Function.RightInverse g f := by
    rintro ⟨v, hv⟩
    apply Subtype.ext
    dsimp only [g, f]
    have hne : (eF v).1 ≠ ℓ := hv
    simp only [hne, dite_false]
    have hEq : (⟨(eF v).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hne))
        (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hv).symm) (eF v).2)⟩ :
        Σ i : Fin k, Fin (F i).card) = eF v :=
      Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    rw [hEq, eF.symm_apply_apply]
  have hf_eq : ∀ x : Σ i : Fin k, Fin (F' i).card,
      ∃ hx : x.1 ≠ ℓ,
        eF (f x).1 = ⟨x.1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hx))
          x.2⟩ := by
    rintro ⟨i, u⟩
    by_cases hi : i = ℓ
    · exact Fin.elim0 (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
        (show F' i = unitGraph by rw [hi]; exact hF'ℓ)) u)
    · refine ⟨hi, ?_⟩
      have hf : f ⟨i, u⟩ =
          ⟨eF.symm ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF'ne hi)) u⟩,
            by change (eF (eF.symm _)).1 ≠ ℓ; rw [eF.apply_symm_apply]; exact hi⟩ := by
        simp only [f, hi, dite_false]
      rw [hf]; exact eF.apply_symm_apply _
  have hAdjCast : ∀ {G₁ G₂ : Graph} (heq : G₁ = G₂) (a b : Fin G₁.card),
      G₂.graph.Adj (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card heq) a)
        (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card heq) b) ↔ G₁.graph.Adj a b := by
    rintro G₁ _ rfl a b; rfl
  have hLabCast : ∀ {G₁ G₂ : Graph} (heq : G₁ = G₂) (a : Fin G₁.card),
      G₂.label (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card heq) a) =
        G₁.label a := by
    rintro G₁ _ rfl a; rfl
  exact eU.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hLeft, hRight⟩
    (fun {x y} ↦ by
      obtain ⟨hx, hfx⟩ := hf_eq x
      obtain ⟨hy, hfy⟩ := hf_eq y
      change (skeletonCompose Q F).graph.Adj (f x).1 (f y).1 ↔
        (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F' i).toLabeledGraph)).graph.Adj x y
      rw [← eF.map_adj_iff, hfx, hfy]
      rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      dsimp only at hx hy
      by_cases hij : i = j
      · subst hij
        simp only [SimpleGraph.LabeledGraph.compose_adj, ne_eq, not_true_eq_false, false_and,
          or_false, exists_true_left]
        exact hAdjCast (hF'ne hx) u v
      · simp only [SimpleGraph.LabeledGraph.compose_adj, hij, IsEmpty.exists_iff, false_or, ne_eq,
          not_false_eq_true, true_and])
    (fun x ↦ by
      obtain ⟨hx, hfx⟩ := hf_eq x
      change (skeletonCompose Q F).label (f x).1 = (F' x.1).label x.2
      have hl : (skeletonCompose Q F).label (f x).1 = (F (eF (f x).1).1).label (eF (f x).1).2 :=
        (eF.map_label (f x).1).symm
      rw [hl, hfx]
      exact hLabCast (hF'ne hx) x.2)).trans eInd.symm)

/-- Inducing `skeletonCompose P M` on the complement of a subset `U` contained in fiber `m`
yields `skeletonCompose P (Function.update M m ((M m).induce U_mᶜ))`. -/
noncomputable def compose_induce_fiber_iso {n : ℕ} (P : SimpleGraph (Fin n)) (M : Fin n → Graph)
    (m : Fin n) (U_m : Set (Fin (M m).card)) :
    GraphIso
      ((skeletonCompose P M).induce
        {v | ∀ h : (SimpleGraph.FinVertexLabeledGraph.composeIso P M v).1 = m,
          Fin.cast (by rw [h]) (SimpleGraph.FinVertexLabeledGraph.composeIso P M v).2 ∉ U_m})
      (skeletonCompose P (Function.update M m ((M m).induce U_mᶜ))) := by
  classical
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso P M
  let U : Set (Fin (skeletonCompose P M).card) :=
    {v | ∀ h : (eC v).1 = m, Fin.cast (by rw [h]) (eC v).2 ∉ U_m}
  let eInd := SimpleGraph.FinVertexLabeledGraph.induceIso (skeletonCompose P M) U
  let eIndM := SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_mᶜ
  let M' : Fin n → Graph := Function.update M m ((M m).induce U_mᶜ)
  have hM'm : M' m = (M m).induce U_mᶜ := Function.update_self m ((M m).induce U_mᶜ) M
  have hM'ne : ∀ {i : Fin n}, i ≠ m → M' i = M i := fun hi ↦ Function.update_of_ne hi _ M
  let eC' := SimpleGraph.FinVertexLabeledGraph.composeIso P M'
  let f : {v : Fin (skeletonCompose P M).card // v ∈ U} → Σ i : Fin n, Fin (M' i).card := fun v ↦
    if h : (eC v.1).1 = m then
      ⟨m, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
        (eIndM.symm ⟨Fin.cast (by rw [h]) (eC v.1).2, v.2 h⟩)⟩
    else
      ⟨(eC v.1).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h).symm)
        (eC v.1).2⟩
  let g : (Σ i : Fin n, Fin (M' i).card) → {v : Fin (skeletonCompose P M).card // v ∈ U} := fun x ↦
    if h : x.1 = m then
      ⟨eC.symm ⟨m, (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
          (by rw [h]; exact hM'm)) x.2)).1⟩, by
        intro h1
        have hEq : eC (eC.symm ⟨m, (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
            (by rw [h]; exact hM'm)) x.2)).1⟩) =
            ⟨m, (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
              (by rw [h]; exact hM'm)) x.2)).1⟩ :=
          eC.apply_symm_apply _
        have h2 : Fin.cast (by rw [h1])
            (eC (eC.symm ⟨m, (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
              (by rw [h]; exact hM'm)) x.2)).1⟩)).2 =
            (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
              (by rw [h]; exact hM'm)) x.2)).1 := by
          revert h1; rw [hEq]; intro _; rfl
        rw [h2]; exact (eIndM _).2⟩
    else
      ⟨eC.symm ⟨x.1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h)) x.2⟩, by
        intro h1; rw [eC.apply_symm_apply] at h1; exact absurd h1 h⟩
  have hSigMk : ∀ (p : Σ i : Fin n, Fin (M i).card) (hp : p.1 = m),
      (⟨m, Fin.cast (by rw [hp]) p.2⟩ : Σ i : Fin n, Fin (M i).card) = p := by
    rintro ⟨i, u⟩ rfl; rfl
  have hLeft : Function.LeftInverse g f := by
    rintro ⟨v, hv⟩; apply Subtype.ext
    by_cases h : (eC v).1 = m
    · have hf : f ⟨v, hv⟩ =
          ⟨m, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
            (eIndM.symm ⟨Fin.cast (by rw [h]) (eC v).2, hv h⟩)⟩ := by
        simp only [f, h, dite_true]
      rw [hf]; dsimp only [g]; simp only [dite_true]
      have hCast : Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm)
          (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
            (eIndM.symm ⟨Fin.cast (by rw [h]) (eC v).2, hv h⟩)) =
          eIndM.symm ⟨Fin.cast (by rw [h]) (eC v).2, hv h⟩ := Fin.ext rfl
      rw [hCast, eIndM.apply_symm_apply, hSigMk (eC v) h, eC.symm_apply_apply]
    · have hf : f ⟨v, hv⟩ =
          ⟨(eC v).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h).symm)
            (eC v).2⟩ := by
        simp only [f, h, dite_false]
      rw [hf]; dsimp only [g]; simp only [h, dite_false]
      have hSig : (⟨(eC v).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h))
          (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h).symm) (eC v).2)⟩ :
          Σ i, Fin (M i).card) = eC v := Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
      rw [hSig, eC.symm_apply_apply]
  have hRight : Function.RightInverse g f := by
    rintro ⟨i, u⟩
    by_cases h : i = m
    · subst h
      have hg : g ⟨i, u⟩ =
          ⟨eC.symm ⟨i, (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm)
            u)).1⟩, by
            intro h1
            have hEq : eC (eC.symm ⟨i, (eIndM (Fin.cast (congrArg
                SimpleGraph.FinVertexLabeledGraph.card hM'm) u)).1⟩) =
                ⟨i, (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm) u)).1⟩
              := eC.apply_symm_apply _
            have h2 : Fin.cast (by rw [h1]) (eC (eC.symm ⟨i, (eIndM (Fin.cast (congrArg
                SimpleGraph.FinVertexLabeledGraph.card hM'm) u)).1⟩)).2 =
                (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm) u)).1 := by
              revert h1; rw [hEq]; intro _; rfl
            rw [h2]; exact (eIndM _).2⟩ := by
        simp only [g, dite_true]
      rw [hg]; dsimp only [f]
      set w := (eIndM (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm) u)).1
      have hEqC : eC (eC.symm ⟨i, w⟩) = ⟨i, w⟩ := eC.apply_symm_apply _
      have hStep : ∀ (p : Σ j : Fin n, Fin (M j).card) (hp : p = ⟨i, w⟩)
          (hmem : ∀ h : p.1 = i, Fin.cast (by rw [h]) p.2 ∉ U_m),
          (if h : p.1 = i then
            ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
              (eIndM.symm ⟨Fin.cast (by rw [h]) p.2, hmem h⟩)⟩
          else
            ⟨p.1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h).symm) p.2⟩ :
            Σ j : Fin n, Fin (M' j).card) = ⟨i, u⟩ := by
        intro p hp hmem; subst hp
        simp only [dite_true]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        change (eIndM.symm ⟨w, hmem rfl⟩).1 = u.1
        have hEq : eIndM.symm ⟨w, (eIndM (Fin.cast
            (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm) u)).2⟩ =
            Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm) u :=
          eIndM.symm_apply_apply _
        rw [hEq]; rfl
      exact hStep _ hEqC _
    · have hg : g ⟨i, u⟩ =
          ⟨eC.symm ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h)) u⟩, by
            intro h1; rw [eC.apply_symm_apply] at h1; exact absurd h1 h⟩ := by
        simp only [g, h, dite_false]
      rw [hg]; dsimp only [f]
      have hEqC : eC (eC.symm ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
          (hM'ne h)) u⟩) =
          ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h)) u⟩ :=
        eC.apply_symm_apply _
      have hStep : ∀ (p : Σ j : Fin n, Fin (M j).card)
          (hp : p = ⟨i, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h)) u⟩)
          (hmem : ∀ h1 : p.1 = m, Fin.cast (by rw [h1]) p.2 ∉ U_m),
          (if h1 : p.1 = m then
            ⟨m, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
              (eIndM.symm ⟨Fin.cast (by rw [h1]) p.2, hmem h1⟩)⟩
          else
            ⟨p.1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne h1).symm) p.2⟩ :
            Σ j : Fin n, Fin (M' j).card) = ⟨i, u⟩ := by
        intro p hp _; subst hp
        simp only [h, dite_false]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
      exact hStep _ hEqC _
  have hAdjCast : ∀ {G₁ G₂ : Graph} (heq : G₁ = G₂) (a b : Fin G₂.card),
      G₁.graph.Adj (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card heq.symm) a)
        (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card heq.symm) b) ↔
          G₂.graph.Adj a b := by
    rintro G₁ _ rfl a b; rfl
  have hLabCast : ∀ {G₁ G₂ : Graph} (heq : G₁ = G₂) (a : Fin G₂.card),
      G₁.label (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card heq.symm) a) =
        G₂.label a := by
    rintro G₁ _ rfl a; rfl
  have hAdjEqM : ∀ (p q : Σ i : Fin n, Fin (M i).card) (hp : p.1 = m) (hq : q.1 = m),
      (M m).graph.Adj (Fin.cast (by rw [hp]) p.2) (Fin.cast (by rw [hq]) q.2) ↔
        (M p.1).graph.Adj p.2 (hp.trans hq.symm ▸ q.2) := by
    rintro ⟨i, u⟩ ⟨j, w⟩ hp hq; dsimp only at hp hq; subst hp; subst hq; rfl
  have hAdjEqNe : ∀ (p q : Σ i : Fin n, Fin (M i).card) (hp : p.1 ≠ m) (hq : q.1 ≠ m)
      (hpq : p.1 = q.1),
      (M' p.1).graph.Adj (Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
          (hM'ne hp).symm) p.2)
        (hpq ▸ Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card (hM'ne hq).symm) q.2) ↔
        (M p.1).graph.Adj p.2 (hpq ▸ q.2) := by
    rintro ⟨i, u⟩ ⟨j, w⟩ hp hq hpq; dsimp only at hp hq hpq; subst hpq
    exact hAdjCast (hM'ne hp) u w
  have hLabEqM : ∀ (p : Σ i : Fin n, Fin (M i).card) (hp : p.1 = m),
      (M m).label (Fin.cast (by rw [hp]) p.2) = (M p.1).label p.2 := by
    rintro ⟨i, u⟩ hp; dsimp only at hp; subst hp; rfl
  exact eInd.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hLeft, hRight⟩
    (fun {v₁ v₂} ↦ by
      change (SimpleGraph.LabeledGraph.compose P (fun i ↦ (M' i).toLabeledGraph)).graph.Adj
        (f v₁) (f v₂) ↔ (skeletonCompose P M).graph.Adj v₁.1 v₂.1
      rw [← eC.map_adj_iff]
      by_cases h1 : (eC v₁.1).1 = m <;> by_cases h2 : (eC v₂.1).1 = m
      · have hf1 : f v₁ = ⟨m, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
            (eIndM.symm ⟨Fin.cast (by rw [h1]) (eC v₁.1).2, v₁.2 h1⟩)⟩ := by
          simp only [f, h1, dite_true]
        have hf2 : f v₂ = ⟨m, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
            (eIndM.symm ⟨Fin.cast (by rw [h2]) (eC v₂.1).2, v₂.2 h2⟩)⟩ := by
          simp only [f, h2, dite_true]
        rw [hf1, hf2]
        simp only [SimpleGraph.LabeledGraph.compose_adj, ne_eq, not_true_eq_false, false_and,
          or_false, exists_true_left, h1.trans h2.symm]
        rw [hAdjCast hM'm, eIndM.symm.map_adj_iff]
        exact hAdjEqM (eC v₁.1) (eC v₂.1) h1 h2
      · have hf1 : f v₁ = ⟨m, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
            (eIndM.symm ⟨Fin.cast (by rw [h1]) (eC v₁.1).2, v₁.2 h1⟩)⟩ := by
          simp only [f, h1, dite_true]
        have hf2 : f v₂ = ⟨(eC v₂.1).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
            (hM'ne h2).symm) (eC v₂.1).2⟩ := by
          simp only [f, h2, dite_false]
        rw [hf1, hf2]
        have hne : m ≠ (eC v₂.1).1 := Ne.symm h2
        simp only [SimpleGraph.LabeledGraph.compose_adj, h1, hne, IsEmpty.exists_iff, false_or,
          ne_eq, not_false_eq_true, true_and]
      · have hf1 : f v₁ = ⟨(eC v₁.1).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
            (hM'ne h1).symm) (eC v₁.1).2⟩ := by
          simp only [f, h1, dite_false]
        have hf2 : f v₂ = ⟨m, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
            (eIndM.symm ⟨Fin.cast (by rw [h2]) (eC v₂.1).2, v₂.2 h2⟩)⟩ := by
          simp only [f, h2, dite_true]
        rw [hf1, hf2]
        simp only [SimpleGraph.LabeledGraph.compose_adj, h1, h2, IsEmpty.exists_iff, false_or,
          ne_eq, not_false_eq_true, true_and]
      · have hf1 : f v₁ = ⟨(eC v₁.1).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
            (hM'ne h1).symm) (eC v₁.1).2⟩ := by
          simp only [f, h1, dite_false]
        have hf2 : f v₂ = ⟨(eC v₂.1).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
            (hM'ne h2).symm) (eC v₂.1).2⟩ := by
          simp only [f, h2, dite_false]
        rw [hf1, hf2]
        by_cases hij : (eC v₁.1).1 = (eC v₂.1).1
        · simp only [SimpleGraph.LabeledGraph.compose_adj, hij, ne_eq, not_true_eq_false,
            false_and, or_false, exists_true_left]
          exact hAdjEqNe (eC v₁.1) (eC v₂.1) h1 h2 hij
        · simp only [SimpleGraph.LabeledGraph.compose_adj, hij, IsEmpty.exists_iff, false_or, ne_eq,
            not_false_eq_true, true_and])
    (fun v ↦ by
      change (M' (f v).1).label (f v).2 = (skeletonCompose P M).label v.1
      have hl : (skeletonCompose P M).label v.1 = (M (eC v.1).1).label (eC v.1).2 :=
        (eC.map_label v.1).symm
      rw [hl]
      by_cases h1 : (eC v.1).1 = m
      · have hf : f v = ⟨m, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card hM'm.symm)
            (eIndM.symm ⟨Fin.cast (by rw [h1]) (eC v.1).2, v.2 h1⟩)⟩ := by
          simp only [f, h1, dite_true]
        rw [hf, hLabCast hM'm]
        have hL1 : ((M m).induce U_mᶜ).label
            (eIndM.symm ⟨Fin.cast (by rw [h1]) (eC v.1).2, v.2 h1⟩) =
            (M m).label (Fin.cast (by rw [h1]) (eC v.1).2) :=
          eIndM.symm.map_label ⟨Fin.cast (by rw [h1]) (eC v.1).2, v.2 h1⟩
        rw [hL1]
        exact hLabEqM (eC v.1) h1
      · have hf : f v = ⟨(eC v.1).1, Fin.cast (congrArg SimpleGraph.FinVertexLabeledGraph.card
            (hM'ne h1).symm) (eC v.1).2⟩ := by
          simp only [f, h1, dite_false]
        rw [hf]
        exact hLabCast (hM'ne h1) (eC v.1).2)).trans eC'.symm)

/-- Inducing `parGraph B₁ Z` on a subset containing all of `Z` gives `parGraph (B₁.induce U_B) Z`.
-/
noncomputable def par_induce_left_iso (B₁ Z : Graph) (U_B : Set (Fin B₁.card)) :
    GraphIso
      ((parGraph B₁ Z).induce
        {v | (SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z v).elim (· ∈ U_B) (fun _ ↦ True)})
      (parGraph (B₁.induce U_B) Z) := by
  classical
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z
  let U : Set (Fin (parGraph B₁ Z).card) := {v | (ePar v).elim (· ∈ U_B) (fun _ ↦ True)}
  let eInd := SimpleGraph.FinVertexLabeledGraph.induceIso (parGraph B₁ Z) U
  let eIndB := SimpleGraph.FinVertexLabeledGraph.induceIso B₁ U_B
  let f : {v : Fin (parGraph B₁ Z).card // v ∈ U} → Fin (B₁.induce U_B).card ⊕ Fin Z.card :=
    fun v ↦
      match h : ePar v.1 with
      | .inl b =>
        .inl (eIndB.symm ⟨b, by
          have hv := v.2; simp only [U, Set.mem_ofPred_eq, h, Sum.elim_inl] at hv; exact hv⟩)
      | .inr z => .inr z
  let g : Fin (B₁.induce U_B).card ⊕ Fin Z.card → {v : Fin (parGraph B₁ Z).card // v ∈ U} :=
    fun x ↦
      match x with
      | .inl u => ⟨ePar.symm (.inl (eIndB u).1), by
          simp only [U, Set.mem_ofPred_eq, ePar.apply_symm_apply, Sum.elim_inl]; exact (eIndB u).2⟩
      | .inr z => ⟨ePar.symm (.inr z), by
          simp only [U, Set.mem_ofPred_eq, ePar.apply_symm_apply, Sum.elim_inr]⟩
  have hf_eq : ∀ v : {v : Fin (parGraph B₁ Z).card // v ∈ U},
      ePar v.1 = Sum.map (fun u ↦ (eIndB u).1) id (f v) := by
    intro v; dsimp only [f]
    split
    · rename_i b hb; simp only [Sum.map_inl, eIndB.apply_symm_apply]; exact hb
    · rename_i z hz; exact hz
  have hLeft : Function.LeftInverse g f := by
    intro v; apply Subtype.ext; dsimp only [f]
    split
    · rename_i b hb; dsimp only [g]; rw [eIndB.apply_symm_apply, ← hb, ePar.symm_apply_apply]
    · rename_i z hz; dsimp only [g]; rw [← hz, ePar.symm_apply_apply]
  have hRight : Function.RightInverse g f := by
    rintro (u | z)
    · dsimp only [g, f]
      split
      · rename_i b hb
        rw [ePar.apply_symm_apply] at hb
        congr 1; apply eIndB.injective; rw [eIndB.apply_symm_apply]
        exact Subtype.ext (Sum.inl.inj hb).symm
      · rename_i z hz; rw [ePar.apply_symm_apply] at hz; cases hz
    · dsimp only [g, f]
      split
      · rename_i b hb; rw [ePar.apply_symm_apply] at hb; cases hb
      · rename_i z' hz'; rw [ePar.apply_symm_apply] at hz'
        exact congrArg Sum.inr (Sum.inr.inj hz').symm
  exact eInd.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hLeft, hRight⟩
    (fun {v₁ v₂} ↦ by
      change ((B₁.induce U_B).toLabeledGraph.par Z.toLabeledGraph).graph.Adj (f v₁) (f v₂) ↔
        (parGraph B₁ Z).graph.Adj v₁.1 v₂.1
      rw [← ePar.map_adj_iff, hf_eq v₁, hf_eq v₂]
      rcases f v₁ with u₁ | z₁ <;> rcases f v₂ with u₂ | z₂
      · exact (eIndB.map_adj_iff (u := u₁) (v := u₂)).symm
      · rfl
      · rfl
      · rfl)
    (fun v ↦ by
      change ((B₁.induce U_B).toLabeledGraph.par Z.toLabeledGraph).label (f v) =
        (parGraph B₁ Z).label v.1
      have hl : (parGraph B₁ Z).label v.1 =
          (B₁.toLabeledGraph.par Z.toLabeledGraph).label (ePar v.1) := (ePar.map_label v.1).symm
      rw [hl, hf_eq v]
      rcases f v with u | z
      · exact (eIndB.map_label u).symm
      · rfl)).trans (SimpleGraph.FinVertexLabeledGraph.parIso (B₁.induce U_B) Z).symm)

/-- Inducing `parGraph B₁ Z` on a subset containing all of `B₁` gives
`parGraph B₁ (Z.induce U_Z)`. -/
noncomputable def par_induce_right_iso (B₁ Z : Graph) (U_Z : Set (Fin Z.card)) :
    GraphIso
      ((parGraph B₁ Z).induce
        {v | (SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z v).elim (fun _ ↦ True) (· ∈ U_Z)})
      (parGraph B₁ (Z.induce U_Z)) := by
  classical
  let e1 : GraphIso
      ((parGraph B₁ Z).induce
        {v | (SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z v).elim (fun _ ↦ True) (· ∈ U_Z)})
      ((parGraph Z B₁).induce
        {w | (SimpleGraph.FinVertexLabeledGraph.parIso Z B₁ w).elim (· ∈ U_Z) (fun _ ↦ True)}) :=
    (induce_iso_of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm _).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
        (fun w ↦ by
          change ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z
            (SimpleGraph.FinVertexLabeledGraph.Iso.parComm.symm w)).elim
              (fun _ ↦ True) (· ∈ U_Z)) ↔
            (SimpleGraph.FinVertexLabeledGraph.parIso Z B₁ w).elim (· ∈ U_Z) (fun _ ↦ True)
          have hsym : SimpleGraph.FinVertexLabeledGraph.Iso.parComm.symm w =
              SimpleGraph.FinVertexLabeledGraph.Iso.parComm w := by
            apply (SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).injective
            have h1 : SimpleGraph.FinVertexLabeledGraph.Iso.parComm
                (SimpleGraph.FinVertexLabeledGraph.Iso.parComm.symm w) = w :=
              SimpleGraph.FinVertexLabeledGraph.Iso.parComm.apply_symm_apply w
            have h2 := congrArg (SimpleGraph.FinVertexLabeledGraph.parIso Z B₁) h1
            rw [parIso_parComm_apply] at h2
            rw [parIso_parComm_apply, ← h2, Sum.swap_swap]
          rw [hsym, parIso_parComm_apply]
          rcases SimpleGraph.FinVertexLabeledGraph.parIso Z B₁ w with z | b <;> rfl))
  exact e1.trans ((par_induce_left_iso Z B₁ U_Z).trans
    SimpleGraph.FinVertexLabeledGraph.Iso.parComm)

/-- Inducing `tensGraph M₀ M₁` on `U₀ ⊕ U₁` gives `tensGraph (M₀.induce U₀) (M₁.induce U₁)`. -/
noncomputable def tens_induce_split_iso (M₀ M₁ : Graph) (U₀ : Set (Fin M₀.card))
    (U₁ : Set (Fin M₁.card)) :
    GraphIso
      ((tensGraph M₀ M₁).induce
        {v | (SimpleGraph.FinVertexLabeledGraph.tensIso M₀ M₁ v).elim (· ∈ U₀) (· ∈ U₁)})
      (tensGraph (M₀.induce U₀) (M₁.induce U₁)) := by
  classical
  let eT := SimpleGraph.FinVertexLabeledGraph.tensIso M₀ M₁
  let U : Set (Fin (tensGraph M₀ M₁).card) := {v | (eT v).elim (· ∈ U₀) (· ∈ U₁)}
  let eInd := SimpleGraph.FinVertexLabeledGraph.induceIso (tensGraph M₀ M₁) U
  let eI0 := SimpleGraph.FinVertexLabeledGraph.induceIso M₀ U₀
  let eI1 := SimpleGraph.FinVertexLabeledGraph.induceIso M₁ U₁
  let f : {v : Fin (tensGraph M₀ M₁).card // v ∈ U} →
      Fin (M₀.induce U₀).card ⊕ Fin (M₁.induce U₁).card := fun v ↦
    match h : eT v.1 with
    | .inl x =>
      .inl (eI0.symm ⟨x, by
        have hv := v.2; simp only [U, Set.mem_ofPred_eq, h, Sum.elim_inl] at hv; exact hv⟩)
    | .inr y =>
      .inr (eI1.symm ⟨y, by
        have hv := v.2; simp only [U, Set.mem_ofPred_eq, h, Sum.elim_inr] at hv; exact hv⟩)
  let g : Fin (M₀.induce U₀).card ⊕ Fin (M₁.induce U₁).card →
      {v : Fin (tensGraph M₀ M₁).card // v ∈ U} := fun x ↦
    match x with
    | .inl u => ⟨eT.symm (.inl (eI0 u).1), by
        simp only [U, Set.mem_ofPred_eq, eT.apply_symm_apply, Sum.elim_inl]; exact (eI0 u).2⟩
    | .inr w => ⟨eT.symm (.inr (eI1 w).1), by
        simp only [U, Set.mem_ofPred_eq, eT.apply_symm_apply, Sum.elim_inr]; exact (eI1 w).2⟩
  have hf_eq : ∀ v : {v : Fin (tensGraph M₀ M₁).card // v ∈ U},
      eT v.1 = Sum.map (fun u ↦ (eI0 u).1) (fun w ↦ (eI1 w).1) (f v) := by
    intro v; dsimp only [f]
    split
    · rename_i x hx; simp only [Sum.map_inl, eI0.apply_symm_apply]; exact hx
    · rename_i y hy; simp only [Sum.map_inr, eI1.apply_symm_apply]; exact hy
  have hLeft : Function.LeftInverse g f := by
    intro v; apply Subtype.ext; dsimp only [f]
    split
    · rename_i x hx; dsimp only [g]; rw [eI0.apply_symm_apply, ← hx, eT.symm_apply_apply]
    · rename_i y hy; dsimp only [g]; rw [eI1.apply_symm_apply, ← hy, eT.symm_apply_apply]
  have hRight : Function.RightInverse g f := by
    rintro (u | w)
    · dsimp only [g, f]
      split
      · rename_i x hx; rw [eT.apply_symm_apply] at hx
        congr 1; apply eI0.injective; rw [eI0.apply_symm_apply]
        exact Subtype.ext (Sum.inl.inj hx).symm
      · rename_i y hy; rw [eT.apply_symm_apply] at hy; cases hy
    · dsimp only [g, f]
      split
      · rename_i x hx; rw [eT.apply_symm_apply] at hx; cases hx
      · rename_i y hy; rw [eT.apply_symm_apply] at hy
        congr 1; apply eI1.injective; rw [eI1.apply_symm_apply]
        exact Subtype.ext (Sum.inr.inj hy).symm
  exact eInd.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hLeft, hRight⟩
    (fun {v₁ v₂} ↦ by
      change ((M₀.induce U₀).toLabeledGraph.tens (M₁.induce U₁).toLabeledGraph).graph.Adj
        (f v₁) (f v₂) ↔ (tensGraph M₀ M₁).graph.Adj v₁.1 v₂.1
      rw [← eT.map_adj_iff, hf_eq v₁, hf_eq v₂]
      rcases f v₁ with u₁ | w₁ <;> rcases f v₂ with u₂ | w₂
      · exact (eI0.map_adj_iff (u := u₁) (v := u₂)).symm
      · rfl
      · rfl
      · exact (eI1.map_adj_iff (u := w₁) (v := w₂)).symm)
    (fun v ↦ by
      change ((M₀.induce U₀).toLabeledGraph.tens (M₁.induce U₁).toLabeledGraph).label (f v) =
        (tensGraph M₀ M₁).label v.1
      have hl : (tensGraph M₀ M₁).label v.1 =
          (M₀.toLabeledGraph.tens M₁.toLabeledGraph).label (eT v.1) := (eT.map_label v.1).symm
      rw [hl, hf_eq v]
      rcases f v with u | w
      · exact (eI0.map_label u).symm
      · exact (eI1.map_label w).symm)).trans
    (SimpleGraph.FinVertexLabeledGraph.tensIso (M₀.induce U₀) (M₁.induce U₁)).symm)

/-- Derives `parGraph B A` from `contextPlug B S A` in `GS` (0 steps if `S = ∅` or `A = ∅`,
otherwise 1 `ssdr` step). -/
theorem derives_plug_to_par (B A : Graph) (S : Set (Fin B.card)) :
    Derives GS (contextPlug B S A) (parGraph B A) := by
  by_cases hA : A.card = 0
  · have eA : GraphIso A unitGraph := isoEmptyOfCardZero hA
    exact LinearLogic.OpenDerives.of_iso
      (((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl B) eA
          (fun _ ↦ Iff.rfl)).trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty B S)).trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty B).symm.trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl B) eA.symm)))
  · by_cases hS : S.Nonempty
    · exact LinearLogic.OpenDerives.of_step (r := ssdr) (by rw [GS_eq]; simp)
        ⟨B, S, A, hS, Nat.pos_of_ne_zero hA, rfl, rfl⟩
    · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      subst hSe
      exact LinearLogic.OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet B A)

/-- Combines proofs of `K₀ ⅋ M₀` and `K₁ ⅋ M₁` into a proof of `(K₀ ⅋ K₁) ⅋ (M₀ ⊗ M₁)`. -/
theorem proves_par_tens_combine {K₀ K₁ M₀ M₁ : Graph}
    (h0 : Proves GS (parGraph K₀ M₀)) (h1 : Proves GS (parGraph K₁ M₁)) :
    Proves GS (parGraph (parGraph K₀ K₁) (tensGraph M₀ M₁)) :=
  ((LinearLogic.OpenDerives.of_iso
    (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty unitGraph).symm).trans
    (LinearLogic.OpenDerives.tens h0 h1)).trans (derives_par_tens_switch K₀ M₀ K₁ M₁)

/-- Inducing `contextPlug X S A` on the left vertices (`X`) recovers `X`. -/
noncomputable def plug_induce_left_iso (X A : Graph) (S : Set (Fin X.card)) :
    GraphIso ((contextPlug X S A).induce
      {w | ∃ x : Fin X.card, SimpleGraph.FinVertexLabeledGraph.plugIso X S A w = .inl x}) X := by
  classical
  let eP := SimpleGraph.FinVertexLabeledGraph.plugIso X S A
  let U : Set (Fin (contextPlug X S A).card) := {w | ∃ x : Fin X.card, eP w = .inl x}
  let eI := SimpleGraph.FinVertexLabeledGraph.induceIso (contextPlug X S A) U
  let f : {w : Fin (contextPlug X S A).card // w ∈ U} → Fin X.card := fun w ↦
    match h : eP w.1 with
    | .inl x => x
    | .inr a => absurd (by rcases w.2 with ⟨x, hx⟩; rw [h] at hx; cases hx) False.elim
  let g : Fin X.card → {w : Fin (contextPlug X S A).card // w ∈ U} := fun x ↦
    ⟨eP.symm (.inl x), x, eP.apply_symm_apply (.inl x)⟩
  have hf_eq : ∀ w : {w // w ∈ U}, eP.symm (.inl (f w)) = w.1 := by
    intro w; dsimp only [f]
    split
    · rename_i x hx; rw [← hx, eP.symm_apply_apply]
    · rename_i a ha; rcases w.2 with ⟨x, hx⟩; rw [ha] at hx; cases hx
  have hL : Function.LeftInverse g f := fun w ↦ Subtype.ext (hf_eq w)
  have hR : Function.RightInverse g f := fun x ↦ by
    dsimp only [g, f]
    split
    · rename_i x' hx'; rw [eP.apply_symm_apply] at hx'; exact (Sum.inl.inj hx').symm
    · rename_i a ha; rw [eP.apply_symm_apply] at ha; cases ha
  exact eI.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
    (fun {w₁ w₂} ↦ by
      change X.graph.Adj (f w₁) (f w₂) ↔ (contextPlug X S A).graph.Adj w₁.1 w₂.1
      rw [← hf_eq w₁, ← hf_eq w₂, eP.symm.map_adj_iff]; rfl)
    (fun w ↦ by
      change X.label (f w) = (contextPlug X S A).toLabeledGraph.label w.1
      rw [← hf_eq w, eP.symm.map_label]; rfl))

/-- Inducing `contextPlug X S A` on the right vertices (`A`) recovers `A`. -/
noncomputable def plug_induce_right_iso (X A : Graph) (S : Set (Fin X.card)) :
    GraphIso ((contextPlug X S A).induce
      {w | ∃ a : Fin A.card, SimpleGraph.FinVertexLabeledGraph.plugIso X S A w = .inr a}) A := by
  classical
  let eP := SimpleGraph.FinVertexLabeledGraph.plugIso X S A
  let U : Set (Fin (contextPlug X S A).card) := {w | ∃ a : Fin A.card, eP w = .inr a}
  let eI := SimpleGraph.FinVertexLabeledGraph.induceIso (contextPlug X S A) U
  let f : {w : Fin (contextPlug X S A).card // w ∈ U} → Fin A.card := fun w ↦
    match h : eP w.1 with
    | .inl x => absurd (by rcases w.2 with ⟨a, ha⟩; rw [h] at ha; cases ha) False.elim
    | .inr a => a
  let g : Fin A.card → {w : Fin (contextPlug X S A).card // w ∈ U} := fun a ↦
    ⟨eP.symm (.inr a), a, eP.apply_symm_apply (.inr a)⟩
  have hf_eq : ∀ w : {w // w ∈ U}, eP.symm (.inr (f w)) = w.1 := by
    intro w; dsimp only [f]
    split
    · rename_i x hx; rcases w.2 with ⟨a, ha⟩; rw [hx] at ha; cases ha
    · rename_i a ha; rw [← ha, eP.symm_apply_apply]
  have hL : Function.LeftInverse g f := fun w ↦ Subtype.ext (hf_eq w)
  have hR : Function.RightInverse g f := fun a ↦ by
    dsimp only [g, f]
    split
    · rename_i x hx; rw [eP.apply_symm_apply] at hx; cases hx
    · rename_i a' ha'; rw [eP.apply_symm_apply] at ha'; exact (Sum.inr.inj ha').symm
  exact eI.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
    (fun {w₁ w₂} ↦ by
      change A.graph.Adj (f w₁) (f w₂) ↔ (contextPlug X S A).graph.Adj w₁.1 w₂.1
      rw [← hf_eq w₁, ← hf_eq w₂, eP.symm.map_adj_iff]; rfl)
    (fun w ↦ by
      change A.label (f w) = (contextPlug X S A).toLabeledGraph.label w.1
      rw [← hf_eq w, eP.symm.map_label]; rfl))

/-- When `S_Z` matches adjacency to fiber `m` on all other fibers `j ≠ m`, plugging `A` into
`skeletonCompose P M` at `S_Z` is isomorphic to updating fiber `m` with
`contextPlug (M m) S_m A`. -/
theorem plug_prime_fiber_iso {n : ℕ} (P : SimpleGraph (Fin n)) (M : Fin n → Graph)
    (A : Graph) (m : Fin n) (S_Z : Set (Fin (skeletonCompose P M).card))
    (hAdj : ∀ (j : Fin n), j ≠ m → ∀ u : Fin (M j).card,
      (SimpleGraph.FinVertexLabeledGraph.composeIso P M).symm ⟨j, u⟩ ∈ S_Z ↔ P.Adj j m) :
    GraphEquiv (contextPlug (skeletonCompose P M) S_Z A)
      (skeletonCompose P (Function.update M m
        (contextPlug (M m)
          {x | (SimpleGraph.FinVertexLabeledGraph.composeIso P M).symm ⟨m, x⟩ ∈ S_Z} A))) := by
  classical
  let Z := skeletonCompose P M
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso P M
  let S_m : Set (Fin (M m).card) := {x | eC.symm ⟨m, x⟩ ∈ S_Z}
  let M' : Fin n → Graph := Function.update M m (contextPlug (M m) S_m A)
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso Z S_Z A
  let ePlugM := SimpleGraph.FinVertexLabeledGraph.plugIso (M m) S_m A
  let eC' := SimpleGraph.FinVertexLabeledGraph.composeIso P M'
  have hmCard : (contextPlug (M m) S_m A).card = (M' m).card := by
    simp only [M', Function.update_self]
  have hneCard : ∀ {i : Fin n}, i ≠ m → (M i).card = (M' i).card := fun h ↦ by
    simp only [M', Function.update_of_ne h]
  let f : Fin Z.card ⊕ Fin A.card → Σ i : Fin n, Fin (M' i).card := fun x ↦
    match x with
    | .inl z =>
      let p := eC z
      if h : p.1 = m then
        ⟨m, finCongr hmCard (ePlugM.symm (.inl (finCongr (by rw [h]) p.2)))⟩
      else
        ⟨p.1, finCongr (hneCard h) p.2⟩
    | .inr a =>
      ⟨m, finCongr hmCard (ePlugM.symm (.inr a))⟩
  let g : (Σ i : Fin n, Fin (M' i).card) → Fin Z.card ⊕ Fin A.card := fun y ↦
    if h : y.1 = m then
      match ePlugM (finCongr (by simp only [M', h, Function.update_self]) y.2) with
      | .inl u => .inl (eC.symm ⟨m, u⟩)
      | .inr a => .inr a
    else
      .inl (eC.symm ⟨y.1, finCongr (hneCard h).symm y.2⟩)
  have hfc : ∀ {a b : ℕ} (h1 : a = b) (h2 : b = a) (x : Fin a),
      finCongr h2 (finCongr h1 x) = x := fun h1 h2 x ↦ by subst h1; rfl
  have hAdjEq : ∀ {G₁ G₂ : Graph} (h : G₁ = G₂) (hcard : G₁.card = G₂.card)
      (u v : Fin G₁.card),
      G₂.graph.Adj (finCongr hcard u) (finCongr hcard v) ↔ G₁.graph.Adj u v :=
    fun h _ _ _ ↦ by subst h; rfl
  have hLabEq : ∀ {G₁ G₂ : Graph} (h : G₁ = G₂) (hcard : G₁.card = G₂.card) (u : Fin G₁.card),
      G₂.label (finCongr hcard u) = G₁.label u :=
    fun h _ _ ↦ by subst h; rfl
  have hL : Function.LeftInverse g f := by
    rintro (z | a)
    · dsimp only [f]
      rcases hz : eC z with ⟨i, u⟩
      by_cases hi : i = m
      · rcases hi with rfl
        simp only [↓reduceDIte, finCongr_refl, Equiv.refl_apply]
        dsimp only [g]
        simp only [↓reduceDIte]
        rw [hfc, ePlugM.apply_symm_apply]
        dsimp only; congr 1; rw [← hz, eC.symm_apply_apply]
      · simp only [hi, ↓reduceDIte]
        dsimp only [g]
        simp only [hi, ↓reduceDIte]
        rw [hfc]
        congr 1; rw [← hz, eC.symm_apply_apply]
    · dsimp only [f, g]
      simp only [↓reduceDIte]
      rw [hfc, ePlugM.apply_symm_apply]
  have hR : Function.RightInverse g f := by
    rintro ⟨i, u⟩
    dsimp only [g, f]
    by_cases hi : i = m
    · rcases hi with rfl
      simp only [↓reduceDIte]
      rcases hu : ePlugM (finCongr (by simp only [M', Function.update_self]) u) with x | a
      · dsimp only
        rw [eC.apply_symm_apply]
        simp only [↓reduceDIte, finCongr_refl, Equiv.refl_apply]
        rw [← hu, ePlugM.symm_apply_apply]
        exact Sigma.ext rfl (heq_of_eq (hfc _ _ u))
      · dsimp only
        rw [← hu, ePlugM.symm_apply_apply]
        exact Sigma.ext rfl (heq_of_eq (hfc _ _ u))
    · simp only [hi, ↓reduceDIte]
      rw [eC.apply_symm_apply]
      simp only [hi, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (hfc _ _ u))
  have hAdjIso : ∀ {x y : Fin Z.card ⊕ Fin A.card},
      (SimpleGraph.LabeledGraph.compose P (fun i ↦ (M' i).toLabeledGraph)).graph.Adj (f x) (f y) ↔
      (Z.toLabeledGraph.plug S_Z A.toLabeledGraph).graph.Adj x y := by
    intro x y
    rcases x with z₁ | a₁ <;> rcases y with z₂ | a₂
    · dsimp only [f]
      rcases h1 : eC z₁ with ⟨i₁, u₁⟩
      rcases h2 : eC z₂ with ⟨i₂, u₂⟩
      have hz₁ : z₁ = eC.symm ⟨i₁, u₁⟩ := by rw [← h1, eC.symm_apply_apply]
      have hz₂ : z₂ = eC.symm ⟨i₂, u₂⟩ := by rw [← h2, eC.symm_apply_apply]
      by_cases hi1 : i₁ = m <;> by_cases hi2 : i₂ = m
      · rcases hi1 with rfl; rcases hi2 with rfl
        simp only [↓reduceDIte, SimpleGraph.LabeledGraph.compose_adj, ne_eq, not_true_eq_false,
          false_and, or_false, exists_true_left]
        change (M' i₂).graph.Adj _ _ ↔ Z.graph.Adj z₁ z₂
        rw [hz₁, hz₂, eC.symm.map_adj_iff]
        rw [hAdjEq (Function.update_self i₂ (contextPlug (M i₂) S_m A) M).symm]
        rw [ePlugM.symm.map_adj_iff]; simp
      · rcases hi1 with rfl
        simp only [↓reduceDIte, hi2, SimpleGraph.LabeledGraph.compose_adj, ne_eq, Ne.symm hi2,
          not_false_eq_true, true_and, IsEmpty.exists_iff, false_or]
        change P.Adj i₁ i₂ ↔ Z.graph.Adj z₁ z₂
        rw [hz₁, hz₂, eC.symm.map_adj_iff]
        simp [Ne.symm hi2]
      · rcases hi2 with rfl
        simp only [↓reduceDIte, hi1, SimpleGraph.LabeledGraph.compose_adj, ne_eq, not_false_eq_true,
          true_and, IsEmpty.exists_iff, false_or]
        change P.Adj i₁ i₂ ↔ Z.graph.Adj z₁ z₂
        rw [hz₁, hz₂, eC.symm.map_adj_iff]
        simp [hi1]
      · simp only [hi1, hi2, ↓reduceDIte, SimpleGraph.LabeledGraph.compose_adj]
        change ((∃ h : i₁ = i₂, (M' i₁).graph.Adj _ _) ∨ i₁ ≠ i₂ ∧ P.Adj i₁ i₂) ↔
          Z.graph.Adj z₁ z₂
        rw [hz₁, hz₂, eC.symm.map_adj_iff]
        simp only [SimpleGraph.LabeledGraph.compose_adj]
        constructor
        · rintro (⟨rfl, hadj⟩ | hp)
          · left; refine ⟨rfl, ?_⟩
            exact (hAdjEq (Function.update_of_ne hi1 _ M).symm _ u₁ u₂).mp hadj
          · exact Or.inr hp
        · rintro (⟨rfl, hadj⟩ | hp)
          · left; refine ⟨rfl, ?_⟩
            exact (hAdjEq (Function.update_of_ne hi1 _ M).symm _ u₁ u₂).mpr hadj
          · exact Or.inr hp
    · dsimp only [f]
      rcases h1 : eC z₁ with ⟨i₁, u₁⟩
      have hz₁ : z₁ = eC.symm ⟨i₁, u₁⟩ := by rw [← h1, eC.symm_apply_apply]
      by_cases hi1 : i₁ = m
      · rcases hi1 with rfl
        simp only [↓reduceDIte, SimpleGraph.LabeledGraph.compose_adj, ne_eq, not_true_eq_false,
          false_and, or_false, exists_true_left]
        change (M' i₁).graph.Adj _ _ ↔ z₁ ∈ S_Z
        rw [hAdjEq (Function.update_self i₁ (contextPlug (M i₁) S_m A) M).symm]
        rw [ePlugM.symm.map_adj_iff]
        change u₁ ∈ S_m ↔ z₁ ∈ S_Z
        rw [hz₁]; rfl
      · simp only [↓reduceDIte, hi1, SimpleGraph.LabeledGraph.compose_adj, ne_eq, not_false_eq_true,
          true_and, IsEmpty.exists_iff, false_or]
        change P.Adj i₁ m ↔ z₁ ∈ S_Z
        rw [hz₁, hAdj i₁ hi1 u₁]
    · dsimp only [f]
      rcases h2 : eC z₂ with ⟨i₂, u₂⟩
      have hz₂ : z₂ = eC.symm ⟨i₂, u₂⟩ := by rw [← h2, eC.symm_apply_apply]
      by_cases hi2 : i₂ = m
      · rcases hi2 with rfl
        simp only [↓reduceDIte, SimpleGraph.LabeledGraph.compose_adj, ne_eq, not_true_eq_false,
          false_and, or_false, exists_true_left]
        change (M' i₂).graph.Adj _ _ ↔ z₂ ∈ S_Z
        rw [hAdjEq (Function.update_self i₂ (contextPlug (M i₂) S_m A) M).symm]
        rw [ePlugM.symm.map_adj_iff]
        change u₂ ∈ S_m ↔ z₂ ∈ S_Z
        rw [hz₂]; rfl
      · simp only [hi2, ↓reduceDIte, SimpleGraph.LabeledGraph.compose_adj, ne_eq, Ne.symm hi2,
          not_false_eq_true, true_and, IsEmpty.exists_iff, false_or]
        change P.Adj m i₂ ↔ z₂ ∈ S_Z
        rw [hz₂, hAdj i₂ hi2 u₂, P.adj_comm]
    · dsimp only [f]
      simp only [SimpleGraph.LabeledGraph.compose_adj, ne_eq, not_true_eq_false, false_and,
        or_false, exists_true_left]
      change (M' m).graph.Adj _ _ ↔ A.graph.Adj a₁ a₂
      rw [hAdjEq (Function.update_self m (contextPlug (M m) S_m A) M).symm]
      rw [ePlugM.symm.map_adj_iff]; rfl
  have hLabIso : ∀ x : Fin Z.card ⊕ Fin A.card,
      (SimpleGraph.LabeledGraph.compose P (fun i ↦ (M' i).toLabeledGraph)).label (f x) =
      (Z.toLabeledGraph.plug S_Z A.toLabeledGraph).label x := by
    rintro (z | a)
    · dsimp only [f]
      rcases h1 : eC z with ⟨i, u⟩
      have hz : z = eC.symm ⟨i, u⟩ := by rw [← h1, eC.symm_apply_apply]
      by_cases hi : i = m
      · rcases hi with rfl
        simp only [dite_true]
        change (M' i).label _ = Z.label z
        rw [hLabEq (Function.update_self i (contextPlug (M i) S_m A) M).symm]
        change (contextPlug (M i) S_m A).toLabeledGraph.label (ePlugM.symm (.inl u)) =
          Z.toLabeledGraph.label z
        rw [ePlugM.symm.map_label, hz, eC.symm.map_label]; rfl
      · simp only [hi, dite_false]
        change (M' i).label _ = Z.label z
        rw [hLabEq (Function.update_of_ne hi _ M).symm, hz]
        change (M i).label u = Z.toLabeledGraph.label (eC.symm ⟨i, u⟩)
        rw [eC.symm.map_label]; rfl
    · dsimp only [f]
      change (M' m).label _ = A.label a
      rw [hLabEq (Function.update_self m (contextPlug (M m) S_m A) M).symm]
      change (contextPlug (M m) S_m A).toLabeledGraph.label (ePlugM.symm (.inr a)) = A.label a
      rw [ePlugM.symm.map_label]; rfl
  exact ⟨ePlug.trans
    ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩ hAdjIso hLabIso).trans eC'.symm)⟩

/-- Helper for `ssdr` Case (b.I)/(b.II): given a nonempty proper module `U_Z` of `Z = P(M)` whose
external neighborhood agrees with `S_Z`, `contextPlug Z S_Z A` either inserts `A` into a single
fiber `M m` (Case b.I) or splits a `⊤(M₀, M₁)` tensor four ways (Case b.II). -/
theorem prime_ssdr_left_nonempty_module {n : ℕ} {P : SimpleGraph (Fin n)} {M : Fin n → Graph}
    (hn : 2 ≤ n) (hPne : P ≠ ⊥) (hP : P.IsPrimeGraph) (hM : ∀ i, 0 < (M i).card)
    {A : Graph} {S_Z U_Z : Set (Fin (skeletonCompose P M).card)}
    (hUZ_mod : IsModule (skeletonCompose P M) U_Z)
    (hUZ_ne : U_Z.Nonempty) (hUZ_prop : U_Z ≠ Set.univ)
    (hSZ_out : ∀ z ∉ U_Z, ∀ u ∈ U_Z, z ∈ S_Z ↔ (skeletonCompose P M).graph.Adj z u) :
    (∃ (m : Fin n) (S_m : Set (Fin (M m).card)),
      GraphEquiv (contextPlug (skeletonCompose P M) S_Z A)
        (skeletonCompose P (Function.update M m (contextPlug (M m) S_m A)))) ∨
    (∃ (h2 : n = 2), P = ⊤ ∧
      ∃ (M₀'' M₀' M₁'' M₁' : Graph) (S_U : Set (Fin (tensGraph M₀' M₁').card)),
        GraphEquiv (M ⟨0, by omega⟩) (tensGraph M₀'' M₀') ∧
        GraphEquiv (M ⟨1, by omega⟩) (tensGraph M₁'' M₁') ∧
        0 < (tensGraph M₀'' M₁'').card ∧
        0 < (tensGraph M₀' M₁').card ∧
        GraphEquiv (contextPlug (skeletonCompose P M) S_Z A)
          (tensGraph (tensGraph M₀'' M₁'') (contextPlug (tensGraph M₀' M₁') S_U A))) := by
  classical
  let Z := skeletonCompose P M
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso P M
  by_cases hInFib : ∃ m : Fin n, ∀ z ∈ U_Z, (eC z).1 = m
  · rcases hInFib with ⟨m, hm⟩
    rcases hUZ_ne with ⟨u₀, hu₀⟩
    have hAdjOut : ∀ j : Fin n, j ≠ m → ∀ u : Fin (M j).card,
        eC.symm ⟨j, u⟩ ∈ S_Z ↔ P.Adj j m := by
      intro j hj u
      have hNotIn : eC.symm ⟨j, u⟩ ∉ U_Z := by
        intro h; have := hm _ h; rw [eC.apply_symm_apply] at this; exact hj this
      rw [hSZ_out _ hNotIn u₀ hu₀]
      have hu₀_eq : u₀ = eC.symm
          ⟨m, finCongr (congrArg (fun k ↦ (M k).card) (hm u₀ hu₀)) (eC u₀).2⟩ := by
        apply eC.injective; rw [eC.apply_symm_apply]
        have h1 : (eC u₀).1 = m := hm u₀ hu₀
        cases h1; rfl
      rw [hu₀_eq, eC.symm.map_adj_iff]
      simp [hj]
    exact Or.inl ⟨m, _, plug_prime_fiber_iso P M A m S_Z hAdjOut⟩
  · rcases prime_ne_bot_cases hn P hPne hP with ⟨rfl, rfl⟩ | hn4
    · right; refine ⟨rfl, rfl, ?_⟩
      let eTop : GraphIso Z (tensGraph (M 0) (M 1)) :=
        SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso M
      let eT := SimpleGraph.FinVertexLabeledGraph.tensIso (M 0) (M 1)
      let U₀ : Set (Fin (M 0).card) := {x | eTop.symm (eT.symm (.inl x)) ∈ U_Z}
      let U₁ : Set (Fin (M 1).card) := {y | eTop.symm (eT.symm (.inr y)) ∈ U_Z}
      have h0_ne : U₀.Nonempty := by
        by_contra h0
        apply hInFib; refine ⟨1, fun z hz ↦ ?_⟩
        rcases hc : eC z with ⟨i, u⟩
        fin_cases i
        · exfalso; apply h0; refine ⟨u, ?_⟩
          change eTop.symm (eT.symm (.inl u)) ∈ U_Z
          have hEq : eTop.symm (eT.symm (.inl u)) = z := by
            have h2 : eT (eTop z) = .inl u := by
              change eT (eT.symm _) = .inl u
              rw [eT.apply_symm_apply, RelIso.coe_fn_toEquiv, RelIso.coe_fn_toEquiv]
              have hc' : SimpleGraph.FinVertexLabeledGraph.composeIso
                  (⊤ : SimpleGraph (Fin 2)) M z = ⟨0, u⟩ := hc
              rw [hc']; rfl
            rw [← h2, eT.symm_apply_apply, eTop.symm_apply_apply]
          rwa [hEq]
        · rfl
      have h1_ne : U₁.Nonempty := by
        by_contra h1
        apply hInFib; refine ⟨0, fun z hz ↦ ?_⟩
        rcases hc : eC z with ⟨i, u⟩
        fin_cases i
        · rfl
        · exfalso; apply h1; refine ⟨u, ?_⟩
          change eTop.symm (eT.symm (.inr u)) ∈ U_Z
          have hEq : eTop.symm (eT.symm (.inr u)) = z := by
            have h2 : eT (eTop z) = .inr u := by
              change eT (eT.symm _) = .inr u
              rw [eT.apply_symm_apply, RelIso.coe_fn_toEquiv, RelIso.coe_fn_toEquiv]
              have hc' : SimpleGraph.FinVertexLabeledGraph.composeIso
                  (⊤ : SimpleGraph (Fin 2)) M z = ⟨1, u⟩ := hc
              rw [hc']; rfl
            rw [← h2, eT.symm_apply_apply, eTop.symm_apply_apply]
          rwa [hEq]
      have hAll0 : ∀ x ∈ U₀, ∀ x' ∉ U₀, (M 0).graph.Adj x x' := by
        intro x hx x' hx'
        rcases h1_ne with ⟨y, hy⟩
        have hadj1 : Z.graph.Adj (eTop.symm (eT.symm (.inl x'))) (eTop.symm (eT.symm (.inr y))) :=
          by rw [eTop.symm.map_adj_iff, eT.symm.map_adj_iff]; trivial
        have hadj2 := (hUZ_mod hx' hy hx).mp hadj1
        rw [eTop.symm.map_adj_iff, eT.symm.map_adj_iff] at hadj2
        exact hadj2.symm
      have hAll1 : ∀ y ∈ U₁, ∀ y' ∉ U₁, (M 1).graph.Adj y y' := by
        intro y hy y' hy'
        rcases h0_ne with ⟨x, hx⟩
        have hadj1 : Z.graph.Adj (eTop.symm (eT.symm (.inr y'))) (eTop.symm (eT.symm (.inl x))) :=
          by rw [eTop.symm.map_adj_iff, eT.symm.map_adj_iff]; trivial
        have hadj2 := (hUZ_mod hy' hx hy).mp hadj1
        rw [eTop.symm.map_adj_iff, eT.symm.map_adj_iff] at hadj2
        exact hadj2.symm
      let M₀'' := (M 0).induce U₀ᶜ
      let M₀' := (M 0).induce U₀
      let M₁'' := (M 1).induce U₁ᶜ
      let M₁' := (M 1).induce U₁
      have eM0 : GraphIso (M 0) (tensGraph M₀'' M₀') :=
        (isoTensOfAllCrossEdges (M 0) U₀ hAll0).trans SimpleGraph.FinVertexLabeledGraph.Iso.tensComm
      have eM1 : GraphIso (M 1) (tensGraph M₁'' M₁') :=
        (isoTensOfAllCrossEdges (M 1) U₁ hAll1).trans SimpleGraph.FinVertexLabeledGraph.Iso.tensComm
      have hSetUZ : ∀ v, eTop.symm v ∈ U_Z ↔ (eT v).elim (· ∈ U₀) (· ∈ U₁) := by
        intro v; rcases hv : eT v with x | y
        · have hv' : v = eT.symm (.inl x) := by rw [← hv, eT.symm_apply_apply]
          rw [hv']; rfl
        · have hv' : v = eT.symm (.inr y) := by rw [← hv, eT.symm_apply_apply]
          rw [hv']; rfl
      have eUZ_tens : GraphIso (Z.induce U_Z) (tensGraph M₀' M₁') :=
        (induce_iso_of_iso eTop U_Z).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
            (fun v ↦ hSetUZ v)).trans (tens_induce_split_iso (M 0) (M 1) U₀ U₁))
      have eUZc_tens : GraphIso (Z.induce U_Zᶜ) (tensGraph M₀'' M₁'') :=
        (induce_iso_of_iso eTop U_Zᶜ).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
            (fun v ↦ by
              change eTop.symm v ∉ U_Z ↔ (eT v).elim (· ∉ U₀) (· ∉ U₁)
              rw [hSetUZ v]; rcases eT v with x | y <;> rfl)).trans
            (tens_induce_split_iso (M 0) (M 1) U₀ᶜ U₁ᶜ))
      have hOutAdj : ∀ z ∉ U_Z, ∀ u ∈ U_Z, Z.graph.Adj z u := by
        intro z hz u hu
        rcases h0_ne with ⟨x0, hx0⟩
        rcases h1_ne with ⟨y0, hy0⟩
        rcases hzv : eT (eTop z) with x | y
        · have hz_eq : z = eTop.symm (eT.symm (.inl x)) := by
            rw [← hzv, eT.symm_apply_apply, eTop.symm_apply_apply]
          have hadjY : Z.graph.Adj z (eTop.symm (eT.symm (.inr y0))) := by
            rw [hz_eq, eTop.symm.map_adj_iff, eT.symm.map_adj_iff]; trivial
          exact (hUZ_mod hz hy0 hu).mp hadjY
        · have hz_eq : z = eTop.symm (eT.symm (.inr y)) := by
            rw [← hzv, eT.symm_apply_apply, eTop.symm_apply_apply]
          have hadjX : Z.graph.Adj z (eTop.symm (eT.symm (.inl x0))) := by
            rw [hz_eq, eTop.symm.map_adj_iff, eT.symm.map_adj_iff]; trivial
          exact (hUZ_mod hz hx0 hu).mp hadjX
      have hOutInSZ : ∀ z ∉ U_Z, z ∈ S_Z := fun z hz ↦ by
        rcases hUZ_ne with ⟨u, hu⟩
        exact (hSZ_out z hz u hu).mpr (hOutAdj z hz u hu)
      let ePlugZ := SimpleGraph.FinVertexLabeledGraph.plugIso Z S_Z A
      let W_out : Set (Fin (contextPlug Z S_Z A).card) :=
        {w | ∃ z : Fin Z.card, ePlugZ w = .inl z ∧ z ∉ U_Z}
      have hAllCross : ∀ w₁ ∈ W_out, ∀ w₂ ∉ W_out, (contextPlug Z S_Z A).graph.Adj w₁ w₂ := by
        rintro w₁ ⟨z₁, hz₁, hz₁_out⟩ w₂ hw₂
        rw [← ePlugZ.map_adj_iff, hz₁]
        rcases hw₂' : ePlugZ w₂ with z₂ | a
        · have hz₂_in : z₂ ∈ U_Z := by
            by_contra h; exact hw₂ ⟨z₂, hw₂', h⟩
          exact hOutAdj z₁ hz₁_out z₂ hz₂_in
        · exact hOutInSZ z₁ hz₁_out
      have eOutIso : GraphIso ((contextPlug Z S_Z A).induce W_out) (Z.induce U_Zᶜ) := by
        let eI1 := SimpleGraph.FinVertexLabeledGraph.induceIso (contextPlug Z S_Z A) W_out
        let eI2 := SimpleGraph.FinVertexLabeledGraph.induceIso Z U_Zᶜ
        let f : {w // w ∈ W_out} → {z // z ∈ U_Zᶜ} := fun w ↦
          match h : ePlugZ w.1 with
          | .inl z => ⟨z, by rcases w.2 with ⟨z', hz', hout⟩; rw [h] at hz'; cases hz'; exact hout⟩
          | .inr a => absurd (by rcases w.2 with ⟨z, hz, _⟩; rw [h] at hz; cases hz) False.elim
        let g : {z // z ∈ U_Zᶜ} → {w // w ∈ W_out} := fun z ↦
          ⟨ePlugZ.symm (.inl z.1), z.1, ePlugZ.apply_symm_apply (.inl z.1), z.2⟩
        have hf_eq : ∀ w : {w // w ∈ W_out}, ePlugZ.symm (.inl (f w).1) = w.1 := by
          intro w; dsimp only [f]
          split
          · rename_i z hz; rw [← hz, ePlugZ.symm_apply_apply]
          · rename_i a ha; rcases w.2 with ⟨z, hz, _⟩; rw [ha] at hz; cases hz
        have hL : Function.LeftInverse g f := fun w ↦ Subtype.ext (hf_eq w)
        have hR : Function.RightInverse g f := fun z ↦ by
          apply Subtype.ext; dsimp only [g, f]
          split
          · rename_i z' hz'; rw [ePlugZ.apply_symm_apply] at hz'; exact (Sum.inl.inj hz').symm
          · rename_i a ha; rw [ePlugZ.apply_symm_apply] at ha; cases ha
        exact eI1.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
          (fun {w₁ w₂} ↦ by
            change Z.graph.Adj (f w₁).1 (f w₂).1 ↔ (contextPlug Z S_Z A).graph.Adj w₁.1 w₂.1
            rw [← hf_eq w₁, ← hf_eq w₂, ePlugZ.symm.map_adj_iff]; rfl)
          (fun w ↦ by
            change Z.label (f w).1 = (contextPlug Z S_Z A).toLabeledGraph.label w.1
            rw [← hf_eq w, ePlugZ.symm.map_label]; rfl)).trans eI2.symm)
      let S_UZ : Set (Fin (Z.induce U_Z).card) :=
        {u | (SimpleGraph.FinVertexLabeledGraph.induceIso Z U_Z u).1 ∈ S_Z}
      have eInIso : GraphIso ((contextPlug Z S_Z A).induce W_outᶜ)
          (contextPlug (Z.induce U_Z) S_UZ A) := by
        let eI1 := SimpleGraph.FinVertexLabeledGraph.induceIso (contextPlug Z S_Z A) W_outᶜ
        let eIZ := SimpleGraph.FinVertexLabeledGraph.induceIso Z U_Z
        let eP2 := SimpleGraph.FinVertexLabeledGraph.plugIso (Z.induce U_Z) S_UZ A
        let f : {w // w ∈ W_outᶜ} → Fin (Z.induce U_Z).card ⊕ Fin A.card := fun w ↦
          match h : ePlugZ w.1 with
          | .inl z => .inl (eIZ.symm ⟨z, by by_contra hout; exact w.2 ⟨z, h, hout⟩⟩)
          | .inr a => .inr a
        let g : Fin (Z.induce U_Z).card ⊕ Fin A.card → {w // w ∈ W_outᶜ} := fun x ↦
          match x with
          | .inl u => ⟨ePlugZ.symm (.inl (eIZ u).1), fun ⟨z, hz, hout⟩ ↦ by
              rw [ePlugZ.apply_symm_apply] at hz; cases Sum.inl.inj hz; exact hout (eIZ u).2⟩
          | .inr a => ⟨ePlugZ.symm (.inr a), fun ⟨z, hz, _⟩ ↦ by
              rw [ePlugZ.apply_symm_apply] at hz; cases hz⟩
        have hL : Function.LeftInverse g f := by
          intro w; apply Subtype.ext; dsimp only [f]
          split
          · rename_i z hz; dsimp only [g]; rw [eIZ.apply_symm_apply, ← hz, ePlugZ.symm_apply_apply]
          · rename_i a ha; dsimp only [g]; rw [← ha, ePlugZ.symm_apply_apply]
        have hR : Function.RightInverse g f := by
          rintro (u | a)
          · dsimp only [g, f]
            split
            · rename_i z hz
              rw [ePlugZ.apply_symm_apply] at hz
              have hEq : z = (eIZ u).1 := (Sum.inl.inj hz).symm
              congr 1; apply eIZ.injective; rw [eIZ.apply_symm_apply]; exact Subtype.ext hEq
            · rename_i a ha; rw [ePlugZ.apply_symm_apply] at ha; cases ha
          · dsimp only [g, f]
            split
            · rename_i z hz; rw [ePlugZ.apply_symm_apply] at hz; cases hz
            · rename_i a' ha'; rw [ePlugZ.apply_symm_apply] at ha'
              exact congrArg Sum.inr (Sum.inr.inj ha').symm
        exact eI1.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
          (fun {w₁ w₂} ↦ by
            change ((Z.induce U_Z).toLabeledGraph.plug S_UZ A.toLabeledGraph).graph.Adj
              (f w₁) (f w₂) ↔ (contextPlug Z S_Z A).graph.Adj w₁.1 w₂.1
            rw [← ePlugZ.map_adj_iff]; dsimp only [f]
            split <;> split
            · rename_i z₁ h1 z₂ h2; conv_rhs => rw [h1, h2]
              change (Z.induce U_Z).graph.Adj _ _ ↔ Z.graph.Adj z₁ z₂
              rw [eIZ.symm.map_adj_iff]; rfl
            · rename_i z₁ h1 a₂ h2; conv_rhs => rw [h1, h2]
              change (eIZ (eIZ.symm _)).1 ∈ S_Z ↔ z₁ ∈ S_Z
              rw [eIZ.apply_symm_apply]
            · rename_i a₁ h1 z₂ h2; conv_rhs => rw [h1, h2]
              change (eIZ (eIZ.symm _)).1 ∈ S_Z ↔ z₂ ∈ S_Z
              rw [eIZ.apply_symm_apply]
            · rename_i a₁ h1 a₂ h2
              conv_rhs => rw [h1, h2]
              rfl)
          (fun w ↦ by
            change ((Z.induce U_Z).toLabeledGraph.plug S_UZ A.toLabeledGraph).label (f w) =
              (contextPlug Z S_Z A).toLabeledGraph.label w.1
            have hl : (contextPlug Z S_Z A).toLabeledGraph.label w.1 =
                (Z.toLabeledGraph.plug S_Z A.toLabeledGraph).label (ePlugZ w.1) :=
              (ePlugZ.map_label w.1).symm
            rw [hl]; dsimp only [f]
            split
            · rename_i z h1; conv_rhs => rw [h1]
              change (Z.induce U_Z).toLabeledGraph.label (eIZ.symm _) = Z.label z
              rw [eIZ.symm.map_label]; rfl
            · rename_i a h1
              conv_rhs => rw [h1]
              rfl)).trans eP2.symm)
      let S_U : Set (Fin (tensGraph M₀' M₁').card) := {v | eUZ_tens.symm v ∈ S_UZ}
      have eZA_tens : GraphIso (contextPlug Z S_Z A)
          (tensGraph (tensGraph M₀'' M₁'') (contextPlug (tensGraph M₀' M₁') S_U A)) :=
        (isoTensOfAllCrossEdges (contextPlug Z S_Z A) W_out hAllCross).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr (eOutIso.trans eUZc_tens)
            (eInIso.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eUZ_tens
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl A)
              (fun u ↦ by change u ∈ S_UZ ↔ eUZ_tens.symm (eUZ_tens u) ∈ S_UZ
                          rw [eUZ_tens.symm_apply_apply]))))
      have hPosOut : 0 < (tensGraph M₀'' M₁'').card := by
        have hc : (Z.induce U_Zᶜ).card = (tensGraph M₀'' M₁'').card := eUZc_tens.card_eq
        rw [← hc]
        have hOutNe : U_Zᶜ.Nonempty := by
          by_contra hE; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hE
          exact hUZ_prop hE
        rcases hOutNe with ⟨z, hz⟩
        have v := (SimpleGraph.FinVertexLabeledGraph.induceIso Z U_Zᶜ).symm ⟨z, hz⟩
        exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h v))
      have hPosIn : 0 < (tensGraph M₀' M₁').card := by
        have hc : (Z.induce U_Z).card = (tensGraph M₀' M₁').card := eUZ_tens.card_eq
        rw [← hc]
        rcases hUZ_ne with ⟨z, hz⟩
        have v := (SimpleGraph.FinVertexLabeledGraph.induceIso Z U_Z).symm ⟨z, hz⟩
        exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h v))
      exact ⟨M₀'', M₀', M₁'', M₁', S_U, ⟨eM0⟩, ⟨eM1⟩, hPosOut, hPosIn, ⟨eZA_tens⟩⟩
    · exact absurd (proper_module_subset_fiber hn4 P hP M hM U_Z hUZ_mod hUZ_ne hUZ_prop) hInFib

/-- Splits `B'` into `B₀` (vertices not reaching `S_B'`) and `B₁` (vertices reaching `S_B'`),
showing `contextPlug (parGraph B' Z) S_par A ≃ parGraph B₀ (contextPlug (parGraph B₁ Z) S₁ A)`
where the right component is connected and every vertex of `B₁` reaches `S_B1`. -/
theorem prime_ssdr_left_split_B {B' Z A : Graph}
    (hZconn : Z.graph.Connected) (hApos : 0 < A.card)
    {S_B' : Set (Fin B'.card)} {S_Z : Set (Fin Z.card)} (hSZ_ne : S_Z.Nonempty) :
    ∃ (B₀ B₁ : Graph) (S_B1 : Set (Fin B₁.card)),
      GraphEquiv B' (parGraph B₀ B₁) ∧
      (∀ b : Fin B₁.card, ∃ s ∈ S_B1, B₁.graph.Reachable b s) ∧
      GraphEquiv
        (contextPlug (parGraph B' Z)
          {v | (finSumFinEquiv.symm v).elim (· ∈ S_B') (· ∈ S_Z)} A)
        (parGraph B₀
          (contextPlug (parGraph B₁ Z)
            {v | (finSumFinEquiv.symm v).elim (· ∈ S_B1) (· ∈ S_Z)} A)) ∧
      (contextPlug (parGraph B₁ Z)
        {v | (finSumFinEquiv.symm v).elim (· ∈ S_B1) (· ∈ S_Z)} A).graph.Connected := by
  classical
  let S_par : Set (Fin (parGraph B' Z).card) :=
    {v | (finSumFinEquiv.symm v).elim (· ∈ S_B') (· ∈ S_Z)}
  let U_B1 : Set (Fin B'.card) := {b | ∃ s ∈ S_B', B'.graph.Reachable b s}
  have hNoCrossB : ∀ b₁ ∈ U_B1, ∀ b₂ ∉ U_B1, ¬B'.graph.Adj b₁ b₂ := by
    intro b₁ ⟨s, hs, hr⟩ b₂ hb₂ hadj
    exact hb₂ ⟨s, hs, (SimpleGraph.Adj.reachable hadj.symm).trans hr⟩
  let B₁ : Graph := B'.induce U_B1
  let B₀ : Graph := B'.induce U_B1ᶜ
  let eB1 := SimpleGraph.FinVertexLabeledGraph.induceIso B' U_B1
  let eB_split : GraphIso B' (parGraph B₀ B₁) :=
    (isoParOfNoCrossEdges B' U_B1 hNoCrossB).trans SimpleGraph.FinVertexLabeledGraph.Iso.parComm
  let S_B1 : Set (Fin B₁.card) := {b | (eB1 b).1 ∈ S_B'}
  let S₁ : Set (Fin (parGraph B₁ Z).card) :=
    {v | (finSumFinEquiv.symm v).elim (· ∈ S_B1) (· ∈ S_Z)}
  let W₁ : Graph := contextPlug (parGraph B₁ Z) S₁ A
  have hB1_reach : ∀ b : Fin B₁.card, ∃ s ∈ S_B1, B₁.graph.Reachable b s := by
    intro b
    rcases (eB1 b).2 with ⟨s, hs, ⟨p⟩⟩
    have hsIn : s ∈ U_B1 := ⟨s, hs, SimpleGraph.Reachable.refl s⟩
    let s' : Fin B₁.card := eB1.symm ⟨s, hsIn⟩
    refine ⟨s', ?_, ?_⟩
    · change (eB1 (eB1.symm ⟨s, hsIn⟩)).1 ∈ S_B'
      rw [eB1.apply_symm_apply]; exact hs
    · have hWalk : ∀ {x y : Fin B'.card} (q : B'.graph.Walk x y) (hx : x ∈ U_B1) (hy : y ∈ U_B1),
          B₁.graph.Reachable (eB1.symm ⟨x, hx⟩) (eB1.symm ⟨y, hy⟩) := by
        intro x y q hx hy
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v w huv _ ih =>
          have hv : v ∈ U_B1 := by
            by_contra hv'; exact hNoCrossB u hx v hv' huv
          have hadj1 : B₁.graph.Adj (eB1.symm ⟨u, hx⟩) (eB1.symm ⟨v, hv⟩) := by
            rw [eB1.symm.map_adj_iff]; exact huv
          exact hadj1.reachable.trans (ih hv hy)
      have h0 := hWalk p (eB1 b).2 hsIn
      simpa only [Subtype.coe_eta, eB1.symm_apply_apply] using h0
  have eW_split : GraphIso (contextPlug (parGraph B' Z) S_par A) (parGraph B₀ W₁) := by
    let eParB'Z : GraphIso (parGraph B' Z) (parGraph B₀ (parGraph B₁ Z)) :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eB_split
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl Z)).trans
        SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc
    let S_par2 : Set (Fin (parGraph B₀ (parGraph B₁ Z)).card) :=
      {v | ∃ u : Fin (parGraph B₁ Z).card, finSumFinEquiv.symm v = .inr u ∧ u ∈ S₁}
    have hS_iff : ∀ v : Fin (parGraph B' Z).card, v ∈ S_par ↔ eParB'Z v ∈ S_par2 := by
      intro v
      change (finSumFinEquiv.symm v).elim (· ∈ S_B') (· ∈ S_Z) ↔
        ∃ u : Fin (parGraph B₁ Z).card,
          SimpleGraph.FinVertexLabeledGraph.parIso B₀ (parGraph B₁ Z) (eParB'Z v) = .inr u ∧ u ∈ S₁
      have hParV : SimpleGraph.FinVertexLabeledGraph.parIso B₀ (parGraph B₁ Z) (eParB'Z v) =
          match SimpleGraph.FinVertexLabeledGraph.parIso B' Z v with
          | .inl b =>
            match SimpleGraph.FinVertexLabeledGraph.parIso B₀ B₁ (eB_split b) with
            | .inl b0 => .inl b0
            | .inr b1 => .inr ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm (.inl b1))
          | .inr z => .inr ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm (.inr z)) := by
        have hA' : ∀ x, SimpleGraph.FinVertexLabeledGraph.parIso B₀ (parGraph B₁ Z)
            (SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc x) =
            match SimpleGraph.FinVertexLabeledGraph.parIso (parGraph B₀ B₁) Z x with
            | .inl b01 =>
              match SimpleGraph.FinVertexLabeledGraph.parIso B₀ B₁ b01 with
              | .inl b0 => .inl b0
              | .inr b1 => .inr ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm (.inl b1))
            | .inr z => .inr ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm (.inr z)) := by
          intro x
          rw [SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc_def]
          simp only [SimpleGraph.LabeledGraph.Iso.trans_apply,
            (SimpleGraph.FinVertexLabeledGraph.parIso B₀ (parGraph B₁ Z)).apply_symm_apply]
          rcases SimpleGraph.FinVertexLabeledGraph.parIso (parGraph B₀ B₁) Z x with b01 | z
          · dsimp only
            change Sum.map id (SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm.toSimpleGraphIso
              (Equiv.sumAssoc _ _ _ (Sum.inl (SimpleGraph.FinVertexLabeledGraph.parIso B₀ B₁ b01)))
              = _
            rcases h : SimpleGraph.FinVertexLabeledGraph.parIso B₀ B₁ b01 with b0 | b1 <;> rfl
          · rfl
        dsimp only [eParB'Z]
        rw [SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply, hA', parIso_parCongr_apply]
        rcases SimpleGraph.FinVertexLabeledGraph.parIso B' Z v with b | z <;> rfl
      rw [hParV]
      rcases hv : SimpleGraph.FinVertexLabeledGraph.parIso B' Z v with b | z
      · have hv' : finSumFinEquiv.symm v = .inl b := hv
        rw [hv']; dsimp only [Sum.elim_inl]
        have hSplitB : SimpleGraph.FinVertexLabeledGraph.parIso B₀ B₁ (eB_split b) =
            (SimpleGraph.FinVertexLabeledGraph.parIso B₁ B₀
              (isoParOfNoCrossEdges B' U_B1 hNoCrossB b)).swap := by
          dsimp only [eB_split]
          rw [SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply, parIso_parComm_apply]
        rw [hSplitB]
        by_cases hb : b ∈ U_B1
        · rw [parIso_isoParOfNoCrossEdges_of_mem hNoCrossB hb]
          simp only [Sum.swap_inl, Sum.inr.injEq, exists_eq_left']
          change b ∈ S_B' ↔
            (finSumFinEquiv.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm (.inl
              (eB1.symm ⟨b, hb⟩)))).elim (· ∈ S_B1) (· ∈ S_Z)
          have hInv : finSumFinEquiv.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm
              (.inl (eB1.symm ⟨b, hb⟩))) = .inl (eB1.symm ⟨b, hb⟩) :=
            (SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).apply_symm_apply _
          rw [hInv]; dsimp only [Sum.elim_inl]
          change b ∈ S_B' ↔ (eB1 (eB1.symm ⟨b, hb⟩)).1 ∈ S_B'
          rw [eB1.apply_symm_apply]
        · rw [parIso_isoParOfNoCrossEdges_of_not_mem hNoCrossB hb]
          simp only [Sum.swap_inr, reduceCtorEq, false_and, exists_false, iff_false]
          intro hbs; exact hb ⟨b, hbs, SimpleGraph.Reachable.refl b⟩
      · have hv' : finSumFinEquiv.symm v = .inr z := hv
        rw [hv']; dsimp only [Sum.elim_inr]
        simp only [Sum.inr.injEq, exists_eq_left']
        change z ∈ S_Z ↔
          (finSumFinEquiv.symm ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm (.inr z))).elim
            (· ∈ S_B1) (· ∈ S_Z)
        have hInv : finSumFinEquiv.symm
            ((SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).symm (.inr z)) = .inr z :=
          (SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z).apply_symm_apply _
        rw [hInv]; rfl
    exact (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eParB'Z
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) hS_iff).trans
      (parPlugRightIso B₀ (parGraph B₁ Z) S₁ A).symm
  let ePlug1 := SimpleGraph.FinVertexLabeledGraph.plugIso (parGraph B₁ Z) S₁ A
  let ePar1 := SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z
  have hW1_conn : W₁.graph.Connected := by
    rcases hSZ_ne with ⟨z0, hz0⟩
    let vA0 : Fin W₁.card := ePlug1.symm (.inr ⟨0, hApos⟩)
    have hZ_to_a0 : ∀ z : Fin Z.card,
        W₁.graph.Reachable (ePlug1.symm (.inl (ePar1.symm (.inr z)))) vA0 := by
      intro z
      obtain ⟨p⟩ := hZconn z z0
      have hp : W₁.graph.Reachable (ePlug1.symm (.inl (ePar1.symm (.inr z))))
          (ePlug1.symm (.inl (ePar1.symm (.inr z0)))) :=
        ⟨p.map ⟨fun u ↦ ePlug1.symm (.inl (ePar1.symm (.inr u))), fun hab ↦ by
          rw [ePlug1.symm.map_adj_iff]
          change (parGraph B₁ Z).graph.Adj (ePar1.symm (.inr _)) (ePar1.symm (.inr _))
          rw [ePar1.symm.map_adj_iff]; exact hab⟩⟩
      have hadj : W₁.graph.Adj (ePlug1.symm (.inl (ePar1.symm (.inr z0)))) vA0 := by
        rw [ePlug1.symm.map_adj_iff]
        change (finSumFinEquiv.symm (ePar1.symm (.inr z0))).elim (· ∈ S_B1) (· ∈ S_Z)
        have hInv : finSumFinEquiv.symm (ePar1.symm (.inr z0)) = .inr z0 :=
          ePar1.apply_symm_apply (.inr z0)
        rw [hInv]; exact hz0
      exact hp.trans hadj.reachable
    have hAll : ∀ w : Fin W₁.card, W₁.graph.Reachable w vA0 := by
      intro w
      rcases hw : ePlug1 w with v | a
      · have hw' : w = ePlug1.symm (.inl v) := by rw [← hw, ePlug1.symm_apply_apply]
        rw [hw']
        rcases hv : ePar1 v with b | z
        · have hv' : v = ePar1.symm (.inl b) := by rw [← hv, ePar1.symm_apply_apply]
          rw [hv']
          rcases hB1_reach b with ⟨s, hs, ⟨p⟩⟩
          have hp : W₁.graph.Reachable (ePlug1.symm (.inl (ePar1.symm (.inl b))))
              (ePlug1.symm (.inl (ePar1.symm (.inl s)))) :=
            ⟨p.map ⟨fun u ↦ ePlug1.symm (.inl (ePar1.symm (.inl u))), fun hab ↦ by
              rw [ePlug1.symm.map_adj_iff]
              change (parGraph B₁ Z).graph.Adj (ePar1.symm (.inl _)) (ePar1.symm (.inl _))
              rw [ePar1.symm.map_adj_iff]; exact hab⟩⟩
          have hadj : W₁.graph.Adj (ePlug1.symm (.inl (ePar1.symm (.inl s)))) vA0 := by
            rw [ePlug1.symm.map_adj_iff]
            change (finSumFinEquiv.symm (ePar1.symm (.inl s))).elim (· ∈ S_B1) (· ∈ S_Z)
            have hInv : finSumFinEquiv.symm (ePar1.symm (.inl s)) = .inl s :=
              ePar1.apply_symm_apply (.inl s)
            rw [hInv]; exact hs
          exact hp.trans hadj.reachable
        · have hv' : v = ePar1.symm (.inr z) := by rw [← hv, ePar1.symm_apply_apply]
          rw [hv']; exact hZ_to_a0 z
      · have hw' : w = ePlug1.symm (.inr a) := by rw [← hw, ePlug1.symm_apply_apply]
        rw [hw']
        have hadj1 : W₁.graph.Adj (ePlug1.symm (.inr a))
            (ePlug1.symm (.inl (ePar1.symm (.inr z0)))) := by
          rw [ePlug1.symm.map_adj_iff]
          change (finSumFinEquiv.symm (ePar1.symm (.inr z0))).elim (· ∈ S_B1) (· ∈ S_Z)
          have hInv : finSumFinEquiv.symm (ePar1.symm (.inr z0)) = .inr z0 :=
            ePar1.apply_symm_apply (.inr z0)
          rw [hInv]; exact hz0
        exact hadj1.reachable.trans (hZ_to_a0 z0)
    have : Nonempty (Fin W₁.card) := ⟨vA0⟩
    exact ⟨fun u v ↦ (hAll u).trans (hAll v).symm⟩
  exact ⟨B₀, B₁, S_B1, ⟨eB_split⟩, hB1_reach, ⟨eW_split⟩, hW1_conn⟩

end

end Papers.arxiv_2012_01102
